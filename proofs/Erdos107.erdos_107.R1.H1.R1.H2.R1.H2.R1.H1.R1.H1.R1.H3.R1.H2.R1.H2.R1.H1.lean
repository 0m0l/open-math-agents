import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2474 original clauses, 488
learned clauses, 15689 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [P K O Q], [P M Q R], [P J K M]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m3F A B D F, .m1F A B D G, .m3F A B D G, .m1F A B D I, .m3F A B D I, .m3T A B D I,
  .m3F A B D L, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m2F A B E G, .m3T A B E G, .m3F A B F L, .m3F A B F O,
  .m3F A B G L, .m3F A B G O, .m3F A B I O, .m3F A B L O, .m1F A D E F, .m3F A D E F, .m1F A D E G, .m3F A D E G,
  .m3F A D E I, .m3F A D E L, .m1F A D F G, .m3F A D F G, .m1F A D F I, .m1T A D F I, .m1F A D G I, .m3F A D G O
]
private def sp1 : List (OrigSpec) := [
  .m1F A D I L, .m3F A D I L, .m2F A D L O, .m3F A D L O, .m1T A E F G, .m3T A E F I, .m3T A E F K, .m3T A E F M,
  .m3T A E G J, .m3F A E G L, .m3T A E G M, .m1F A F G I, .m3T A F G J, .m2F A I J K, .m3F A I J K, .m3T A J K M,
  .m3F A L M O, .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m2F B D E G, .m2T B D E G,
  .m3T B D E G, .m1T B D E I, .m2F B D E I, .m3T B D E I, .m3T B D E J, .m1T B D E L, .m3T B D E L, .m1F B D F G
]
private def sp2 : List (OrigSpec) := [
  .m1T B D F G, .m2T B D F G, .m3F B D F G, .m1F B D F I, .m1T B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F J,
  .m3F B D F K, .m1F B D F L, .m1T B D F L, .m2F B D F L, .m3F B D F L, .m1F B D G I, .m1T B D G I, .m3F B D G I,
  .m1T B D G J, .m3T B D G J, .m1F B D G L, .m2F B D G L, .m3F B D G L, .m3F B D G O, .m1T B D I J, .m3T B D I J,
  .m1F B D I K, .m1F B D I L, .m2F B D I L, .m3F B D I L, .m1F B D L O, .m3F B D L O, .m2F B E F G, .m2T B E F G
]
private def sp3 : List (OrigSpec) := [
  .m3T B E F G, .m1T B E F I, .m2F B E F I, .m3T B E F I, .m3T B E F K, .m3F B E G L, .m1F B E I L, .m2F B E L O,
  .m3F B E L O, .m1F B F G I, .m2T B F G I, .m3F B F G I, .m2T B F G J, .m2F B F G L, .m3F B F G L, .m1T B F G M,
  .m1T B F I J, .m3T B F I J, .m1T B F I K, .m1F B F I L, .m1F B F I Q, .m2F B F L O, .m3F B F L O, .m2T B F O Q,
  .m3T B F O Q, .m2T B G I J, .m3T B G I J, .m1F B G I K, .m3T B G J M, .m2T B G O Q, .m3T B G O Q, .m2T B I L O
]
private def sp4 : List (OrigSpec) := [
  .m2T B I O Q, .m3T B I O Q, .m3T B J K M, .m2T B L O Q, .m3T B L O Q, .m1F D E F G, .m2F D E F G, .m2T D E F G,
  .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m3T D E F I, .m1F D E F J, .m2F D E F J, .m2T D E F J,
  .m3F D E F J, .m3T D E F J, .m1F D E F K, .m1T D E F K, .m2F D E F K, .m3F D E F K, .m2F D E F L, .m2F D E F O,
  .m1F D E G I, .m1T D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m2F D E G J, .m1F D E G K
]
private def sp5 : List (OrigSpec) := [
  .m2F D E G K, .m3F D E G K, .m3T D E G K, .m2F D E G L, .m2F D E G O, .m1F D E I K, .m2F D E I K, .m3F D E I K,
  .m1F D E I L, .m2F D E I L, .m3F D E I L, .m1F D E I O, .m2F D E I O, .m3F D E I O, .m2F D E J O, .m1F D E K O,
  .m1F D E L O, .m2F D E L O, .m3F D E L O, .m2F D E L Q, .m3F D E L Q, .m1F D F G I, .m1T D F G I, .m2F D F G I,
  .m2T D F G I, .m3F D F G I, .m3T D F G I, .m1F D F G J, .m1F D F G K, .m1T D F G K, .m2F D F G K, .m3T D F G K
]
private def sp6 : List (OrigSpec) := [
  .m1T D F G L, .m2F D F G L, .m3F D F G L, .m2T D F G M, .m3T D F G M, .m1F D F G O, .m3T D F I J, .m1F D F I K,
  .m3F D F I K, .m1T D F I L, .m2F D F I L, .m3F D F I L, .m2T D F I M, .m1F D F I O, .m2F D F I O, .m3F D F I O,
  .m1F D F I Q, .m1F D F J K, .m2F D F J K, .m3F D F K O, .m2F D F L O, .m3F D F L O, .m2F D F L Q, .m3F D F L Q,
  .m1F D G I J, .m2T D G I J, .m3T D G I J, .m1F D G I K, .m2F D G I K, .m2T D G I K, .m3F D G I K, .m3T D G I K
]
private def sp7 : List (OrigSpec) := [
  .m1F D G I L, .m2F D G I L, .m3F D G I L, .m1F D G I O, .m2F D G I O, .m3F D G I O, .m1F D G J K, .m3F D G J K,
  .m3F D G J L, .m3T D G J Q, .m2F D G K O, .m3F D G K O, .m1F D G L O, .m2F D G L O, .m1F D G L Q, .m2F D I J K,
  .m3F D I J K, .m2T D I J M, .m2F D I J O, .m2F D I K O, .m3F D I K O, .m2T D I L O, .m3T D I L O, .m2F D I L S,
  .m3F D I L S, .m1T D J K M, .m2F D J K O, .m2T D J L M, .m3F D L M O, .m2T D L O Q, .m3F D L O Q, .m2F D L O S
]
private def sp8 : List (OrigSpec) := [
  .m3F D L O S, .m1F E F G I, .m1T E F G I, .m3F E F G I, .m1F E F G J, .m1T E F G J, .m2T E F G J, .m3T E F G J,
  .m1F E F G L, .m3F E F G L, .m2T E F G Q, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m1F E F I K, .m1T E F I K,
  .m2F E F I K, .m3F E F I K, .m1F E F I L, .m3F E F I L, .m1T E F I M, .m3F E F I O, .m2F E F J K, .m3T E F J K,
  .m2T E F J M, .m3T E F J M, .m2T E F K M, .m3T E F K M, .m2F E F L O, .m3F E F L O, .m2T E F O Q, .m1T E G I J
]
private def sp9 : List (OrigSpec) := [
  .m2T E G I J, .m3T E G I J, .m1F E G I K, .m2F E G I K, .m3F E G I K, .m3T E G I K, .m1F E G I L, .m1F E G I M,
  .m1F E G J K, .m2F E G J K, .m3F E G J K, .m1F E G J M, .m1T E G J M, .m2T E G J M, .m3T E G J M, .m2T E G K M,
  .m1F E G L O, .m3T E G M Q, .m2T E G O Q, .m3T E G Q R, .m1T E I J K, .m2F E I J K, .m3F E I J K, .m2T E I J M,
  .m3T E I J M, .m3F E I K L, .m1T E I K M, .m2T E I K M, .m3T E I K M, .m2F E I K O, .m3F E I K O, .m2T E I K Q
]
private def sp10 : List (OrigSpec) := [
  .m3T E I K Q, .m2T E I O Q, .m1T E J K M, .m3T E J K M, .m1T E J K Q, .m3T E J O Q, .m3F E K M Q, .m3T E K O Q,
  .m3T E K Q R, .m2T E L O Q, .m3T E M O R, .m3T E M Q R, .m1F F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K,
  .m2F F G I K, .m2T F G I K, .m3F F G I K, .m3T F G I K, .m1F F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L,
  .m2T F G I M, .m1F F G I O, .m3F F G I O, .m1F F G J K, .m2F F G J K, .m2T F G J K, .m3F F G J K, .m1T F G J M
]
private def sp11 : List (OrigSpec) := [
  .m2T F G J M, .m3T F G J M, .m3F F G J O, .m1F F G J Q, .m1F F G K L, .m2F F G K L, .m3T F G K L, .m2T F G K M,
  .m3T F G K M, .m2F F G L O, .m3F F G L O, .m2T F G M R, .m2T F G O Q, .m3T F G O R, .m2T F G Q R, .m2F F I J K,
  .m3F F I J K, .m1T F I J L, .m2F F I J L, .m2T F I J M, .m1T F I J Q, .m3F F I J Q, .m2F F I K L, .m1T F I K M,
  .m2T F I K M, .m3T F I K M, .m1T F I K O, .m3F F I K O, .m2F F I K Q, .m2T F I K Q, .m2T F I L O, .m3T F I L O
]
private def sp12 : List (OrigSpec) := [
  .m2F F I L S, .m3F F I L S, .m2F F I L T, .m3F F I L T, .m3F F I M O, .m2T F I O Q, .m2F F I O T, .m2F F J K L,
  .m3F F J K L, .m1T F J K M, .m2T F J K M, .m3T F J K M, .m2F F J K O, .m3F F J K O, .m3T F J K Q, .m3T F J L M,
  .m3F F J M Q, .m2T F J O Q, .m3T F J O Q, .m3T F J Q R, .m2F F K M O, .m3F F K M Q, .m2F F K O S, .m3F F K O S,
  .m3F F L M O, .m3F F L M Q, .m1T F L O Q, .m3T F L O Q, .m2T F L Q R, .m3T F L Q R, .m3T F M O Q, .m3T F M O R
]
private def sp13 : List (OrigSpec) := [
  .m3T F M Q R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m3T G I J M, .m1T G I J Q,
  .m1T G I K L, .m2F G I K L, .m3F G I K L, .m3T G I K L, .m1T G I K M, .m2T G I K M, .m3T G I K M, .m1F G I K O,
  .m1T G I K O, .m2F G I K O, .m3F G I K O, .m3F G I K Q, .m3T G I K Q, .m1F G I K S, .m3F G I K S, .m2T G I L M,
  .m1T G I L Q, .m3T G I L Q, .m2F G I L S, .m3F G I L S, .m2F G I L T, .m3F G I L T, .m3F G I M Q, .m2T G I O Q
]
private def sp14 : List (OrigSpec) := [
  .m3F G I O S, .m2T G I Q R, .m3T G I Q R, .m3T G I Q S, .m2T G I R S, .m2F G J K L, .m3F G J K L, .m1F G J K M,
  .m1T G J K M, .m2T G J K M, .m3T G J K M, .m2F G J K O, .m3F G J K O, .m3T G J L M, .m2F G J M O, .m3T G J M O,
  .m1T G J M Q, .m3F G J M Q, .m3T G J M Q, .m2T G J O Q, .m3T G J O R, .m1T G J Q R, .m2T G J Q R, .m3T G J Q R,
  .m1F G K L M, .m3T G K L O, .m2F G K L S, .m2F G K M O, .m1F G K M Q, .m3F G K M Q, .m2T G K M R, .m3T G K M R
]
private def sp15 : List (OrigSpec) := [
  .m3T G K O Q, .m3T G K O R, .m2T G K Q R, .m3T G K Q R, .m3F G L O S, .m3T G L Q R, .m2F G L S T, .m3F G L S T,
  .m3T G M O Q, .m3T G M O R, .m2T G M Q R, .m3T G M Q R, .m2F G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M,
  .m1F I J K O, .m2F I J K O, .m3F I J K O, .m1F I J K Q, .m2T I J K Q, .m1F I J K R, .m1F I J K S, .m2F I J L O,
  .m2F I J L S, .m2F I J M O, .m1F I J M Q, .m2T I J M Q, .m1T I J M R, .m2F I J M R, .m2F I J O Q, .m2F I J Q R
]
private def sp16 : List (OrigSpec) := [
  .m2T I K L M, .m1T I K L O, .m1F I K L S, .m1T I K M O, .m2F I K M O, .m3T I K M O, .m1F I K M Q, .m1T I K M Q,
  .m2F I K M Q, .m3F I K M Q, .m1T I K M R, .m3T I K M R, .m1F I K O Q, .m2T I K O Q, .m3T I K O Q, .m2T I K O R,
  .m2F I K O S, .m3F I K O S, .m1F I K Q R, .m1T I K Q R, .m2F I K Q R, .m2T I K Q R, .m3F I K Q R, .m3T I K Q R,
  .m2F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m3F I L M S, .m2T I L O Q, .m3T I L O Q, .m3T I L O R
]
private def sp17 : List (OrigSpec) := [
  .m1T I L O S, .m1T I L O T, .m3T I L O T, .m2T I L Q R, .m3F I L R S, .m3T I M O R, .m2T I M Q R, .m3T I M Q R,
  .m2F I Q R S, .m3F I Q R S, .m1F J K L M, .m3F J K L O, .m1T J K M O, .m3T J K M O, .m1T J K M R, .m2T J K M R,
  .m1T J K O Q, .m2T J K O Q, .m3T J K O Q, .m1T J K O R, .m3T J K O R, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R,
  .m2T J L Q R, .m1T J M O Q, .m2F J M O Q, .m3T J M O Q, .m1T J M O R, .m3T J M O R, .m1T J M Q R, .m2T J M Q R
]
private def sp18 : List (OrigSpec) := [
  .m3T J M Q R, .m2F J O Q R, .m2T K L M O, .m1T K L O Q, .m2F K L O Q, .m2T K L O S, .m2T K L Q R, .m3T K L Q R,
  .m2T K L Q S, .m2T K L S T, .m1T K M O Q, .m2F K M O Q, .m1F K M Q R, .m1T K M Q R, .m2T K M Q R, .m3T K M Q R,
  .m2F K M R S, .m3F K M R S, .m1T K O Q R, .m1T K O Q S, .m3T K O Q S, .m1F K O R S, .m2F K O R S, .m3F K O R S,
  .m2F K Q R S, .m3F K Q R S, .m2F L O Q R, .m3F L O Q R, .m1T L O Q S, .m3F L O Q T, .m2F L O R S, .m3F L O R S
]
private def sp19 : List (OrigSpec) := [
  .m3F L O R T, .m1F L O S T, .m2F L O S T, .m3F L O S T, .m2F L Q R S, .m2F M O Q R, .m1F O Q R T, .m2F O Q S T,
  .m2T O R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M,
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G L,
  .k5 A B D G M, .k5 A B D I J, .k5 A B D I K, .k5 A B D I M, .k5 A B D J M, .k5 A B D L O, .k5 A B D O Q, .k5 A B E F G
]
private def sp20 : List (OrigSpec) := [
  .k5 A B E F I, .k5 A B E F J, .k5 A B E F M, .k5 A B E G J, .k5 A B E G M, .k5 A B E I J, .k5 A B E J M, .k5 A B F G I,
  .k5 A B F G J, .k5 A B F G M, .k5 A B F I J, .k5 A B F I M, .k5 A B F J M, .k5 A B F K M, .k5 A B G I J, .k5 A B G J M,
  .k5 A B G J Q, .k5 A B I J M, .k5 A B I K M, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E G J, .k5 A D E G M,
  .k5 A D E I M, .k5 A D E J M, .k5 A D F G J, .k5 A D F G M, .k5 A D F I J, .k5 A D F I K, .k5 A D F J M, .k5 A D F K M
]
private def sp21 : List (OrigSpec) := [
  .k5 A D G I J, .k5 A D G I K, .k5 A D G K M, .k5 A D G K Q, .k5 A D G M R, .k5 A D G Q R, .k5 A D I J M, .k5 A D I L M,
  .k5 A D I L O, .k5 A D J M R, .k5 A E F G J, .k5 A E F G M, .k5 A E F I J, .k5 A E F I K, .k5 A E F J M, .k5 A E G I J,
  .k5 A E G J M, .k5 A E G M Q, .k5 A E G Q R, .k5 A E I J M, .k5 A E I K M, .k5 A E J K M, .k5 A E J Q R, .k5 A E K O Q,
  .k5 A E M Q R, .k5 A F G I J, .k5 A F G J M, .k5 A F G K M, .k5 A F G M Q, .k5 A F I J M, .k5 A F I K M, .k5 A F I L M
]
private def sp22 : List (OrigSpec) := [
  .k5 A F J K M, .k5 A F J Q R, .k5 A G I J M, .k5 A G I K M, .k5 A G I K Q, .k5 A G I L O, .k5 A I K O Q, .k5 A I L O Q,
  .k5 A J K M R, .k5 A J K O Q, .k5 A J K Q R, .k5 A J K R S, .k5 A J M Q R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J,
  .k5 B D E F K, .k5 B D E F M, .k5 B D E F O, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G Q,
  .k5 B D E I J, .k5 B D E I K, .k5 B D E I M, .k5 B D E J M, .k5 B D E K M, .k5 B D E L O, .k5 B D E O Q, .k5 B D F G J
]
private def sp23 : List (OrigSpec) := [
  .k5 B D F G K, .k5 B D F G M, .k5 B D F G O, .k5 B D F G Q, .k5 B D F G R, .k5 B D F I J, .k5 B D F I K, .k5 B D F I M,
  .k5 B D F I Q, .k5 B D F I R, .k5 B D F J K, .k5 B D F J M, .k5 B D F J R, .k5 B D F K M, .k5 B D F K Q, .k5 B D F L M,
  .k5 B D F L O, .k5 B D F M R, .k5 B D F O Q, .k5 B D G I J, .k5 B D G I K, .k5 B D G J M, .k5 B D G J Q, .k5 B D G J R,
  .k5 B D G K M, .k5 B D G K Q, .k5 B D G M R, .k5 B D I J M, .k5 B D I J R, .k5 B D I K M, .k5 B D I K O, .k5 B D I K Q
]
private def sp24 : List (OrigSpec) := [
  .k5 B D I L O, .k5 B D I L S, .k5 B D I M R, .k5 B D I O Q, .k5 B D I O R, .k5 B D I Q R, .k5 B D J K M, .k5 B D J M R,
  .k5 B D J O Q, .k5 B D K M R, .k5 B D L O Q, .k5 B E F G J, .k5 B E F G M, .k5 B E F I J, .k5 B E F I K, .k5 B E F J M,
  .k5 B E F K M, .k5 B E F L M, .k5 B E F M R, .k5 B E F Q R, .k5 B E G I J, .k5 B E G I K, .k5 B E G J M, .k5 B E G K M,
  .k5 B E G M R, .k5 B E I J M, .k5 B E I K M, .k5 B E I L O, .k5 B E I Q R, .k5 B E I R S, .k5 B E J K M, .k5 B E J Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 B E J R S, .k5 B E K M R, .k5 B E K O Q, .k5 B F G I J, .k5 B F G I K, .k5 B F G J M, .k5 B F G J Q, .k5 B F G J R,
  .k5 B F G K M, .k5 B F G K Q, .k5 B F G M R, .k5 B F G O Q, .k5 B F G Q R, .k5 B F I J M, .k5 B F I J R, .k5 B F I K M,
  .k5 B F I K O, .k5 B F I K Q, .k5 B F I L O, .k5 B F I O Q, .k5 B F I Q R, .k5 B F I R S, .k5 B F J K M, .k5 B F J K R,
  .k5 B F J M O, .k5 B F J M R, .k5 B F J Q R, .k5 B F K M R, .k5 B F L O Q, .k5 B F M Q R, .k5 B G I J M, .k5 B G I J R
]
private def sp26 : List (OrigSpec) := [
  .k5 B G I K M, .k5 B G I K Q, .k5 B G I L M, .k5 B G I L O, .k5 B G I M R, .k5 B G I O Q, .k5 B G I Q R, .k5 B G J M Q,
  .k5 B G J O Q, .k5 B G J Q R, .k5 B G J R S, .k5 B G K M R, .k5 B G K O Q, .k5 B G L O Q, .k5 B G M Q R, .k5 B I K M R,
  .k5 B I K O Q, .k5 B I L O Q, .k5 B J K O Q, .k5 B J K O S, .k5 B J K Q R, .k5 B J M Q R, .k5 D E G I J, .k5 D E G I K,
  .k5 D F G I J, .k5 D F G J M, .k5 D F G K M, .k5 D F G L M, .k5 D F G M R, .k5 D F G O Q, .k5 D F I J L, .k5 D F I J M
]
private def sp27 : List (OrigSpec) := [
  .k5 D F I J R, .k5 D F I K M, .k5 D F I K R, .k5 D F I L M, .k5 D F I L O, .k5 D F I M R, .k5 D F I O Q, .k5 D F I Q R,
  .k5 D F J K M, .k5 D F J M R, .k5 D F J Q R, .k5 D F K M R, .k5 D F K O Q, .k5 D F K Q R, .k5 D F L O Q, .k5 D F M O Q,
  .k5 D F M Q R, .k5 D G I J M, .k5 D G I J O, .k5 D G I J Q, .k5 D G I J R, .k5 D G I K M, .k5 D G I K Q, .k5 D G I L O,
  .k5 D G J K M, .k5 D G J M R, .k5 D G J O R, .k5 D G J Q R, .k5 D G K M R, .k5 D G K O Q, .k5 D G K Q R, .k5 D G L O Q
]
private def sp28 : List (OrigSpec) := [
  .k5 D G O Q T, .k5 D I K M R, .k5 D I K O Q, .k5 D I K Q R, .k5 D I L O Q, .k5 D I L O S, .k5 D I O Q T, .k5 D J K O Q,
  .k5 D J K O S, .k5 D J K Q R, .k5 D J M Q R, .k5 E F G I J, .k5 E F G I K, .k5 E F G J M, .k5 E F G J R, .k5 E F G K M,
  .k5 E F G L M, .k5 E F G L O, .k5 E F G M R, .k5 E F G O Q, .k5 E F G O R, .k5 E F G Q R, .k5 E F G R S, .k5 E F I J L,
  .k5 E F I J M, .k5 E F I J R, .k5 E F I K M, .k5 E F I K Q, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M R, .k5 E F I O Q
]
private def sp29 : List (OrigSpec) := [
  .k5 E F I Q R, .k5 E F I R S, .k5 E F J K M, .k5 E F J M R, .k5 E F J M T, .k5 E F J O Q, .k5 E F J Q R, .k5 E F J R S,
  .k5 E F K M R, .k5 E F K O Q, .k5 E F K Q R, .k5 E F L O Q, .k5 E F L Q R, .k5 E F M O Q, .k5 E F M Q R, .k5 E G I J M,
  .k5 E G I J O, .k5 E G I J Q, .k5 E G I J R, .k5 E G I K M, .k5 E G I K O, .k5 E G I K Q, .k5 E G I K R, .k5 E G I L M,
  .k5 E G I L O, .k5 E G I L S, .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G I Q S, .k5 E G I R S
]
private def sp30 : List (OrigSpec) := [
  .k5 E G J K M, .k5 E G J L M, .k5 E G J M R, .k5 E G J O Q, .k5 E G J O S, .k5 E G J Q R, .k5 E G J R S, .k5 E G K M O,
  .k5 E G K M R, .k5 E G K M T, .k5 E G K O Q, .k5 E G K Q R, .k5 E G L O Q, .k5 E G M O Q, .k5 E G M O R, .k5 E G M Q R,
  .k5 E G Q R T, .k5 E G R S T, .k5 E I J M R, .k5 E I J O Q, .k5 E I J Q R, .k5 E I K L M, .k5 E I K M R, .k5 E I K O Q,
  .k5 E I K O S, .k5 E I K Q R, .k5 E I K R S, .k5 E I L O Q, .k5 E I L O R, .k5 E I M O Q, .k5 E I M Q R, .k5 E I Q S T
]
private def sp31 : List (OrigSpec) := [
  .k5 E J K M R, .k5 E J K M T, .k5 E J K O Q, .k5 E J K Q R, .k5 E J K R S, .k5 E J M O Q, .k5 E J M Q R, .k5 E J M R S,
  .k5 E J Q R T, .k5 E J R S T, .k5 E K L O S, .k5 E K M Q R, .k5 E K M R S, .k5 E K Q R T, .k5 E K Q S T, .k5 E K R S T,
  .k5 E M Q R T, .k5 E M R S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K Q,
  .k5 F G I K R, .k5 F G I L M, .k5 F G I L O, .k5 F G I M R, .k5 F G I O Q, .k5 F G I Q R, .k5 F G I R S, .k5 F G J K M
]
private def sp32 : List (OrigSpec) := [
  .k5 F G J K O, .k5 F G J L M, .k5 F G J M O, .k5 F G J M R, .k5 F G J O Q, .k5 F G J Q R, .k5 F G J R S, .k5 F G K L M,
  .k5 F G K M R, .k5 F G K O Q, .k5 F G K Q R, .k5 F G K S T, .k5 F G L M R, .k5 F G L O Q, .k5 F G L Q R, .k5 F G L S T,
  .k5 F G M O Q, .k5 F G M Q R, .k5 F G M R T, .k5 F G O S T, .k5 F I J O R, .k5 F I J Q R, .k5 F I J R S, .k5 F I K L M,
  .k5 F I K M R, .k5 F I K O Q, .k5 F I K Q R, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I M O Q
]
private def sp33 : List (OrigSpec) := [
  .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F I Q S T, .k5 F J K M R, .k5 F J K M T, .k5 F J K O Q, .k5 F J K O S,
  .k5 F J K Q R, .k5 F J K R S, .k5 F J M Q R, .k5 F J M R S, .k5 F J R S T, .k5 F K L O Q, .k5 F K M Q R, .k5 F L O Q R,
  .k5 F L O S T, .k5 F M Q R T, .k5 F M Q S T, .k5 F M R S T, .k5 G I J M R, .k5 G I J O Q, .k5 G I J Q R, .k5 G I J R S,
  .k5 G I K L M, .k5 G I K M O, .k5 G I K M R, .k5 G I K O Q, .k5 G I K O R, .k5 G I K O S, .k5 G I K Q R, .k5 G I K Q S
]
private def sp34 : List (OrigSpec) := [
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O T, .k5 G I M O R, .k5 G I M Q R, .k5 G I M R S, .k5 G I O S T, .k5 G I Q R T,
  .k5 G I Q S T, .k5 G I R S T, .k5 G J K M R, .k5 G J K M T, .k5 G J K O Q, .k5 G J K O S, .k5 G J K Q R, .k5 G J K R S,
  .k5 G J M O R, .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q T, .k5 G J O S T, .k5 G J Q R T, .k5 G J R S T, .k5 G K L M O,
  .k5 G K L O Q, .k5 G K L O R, .k5 G K L O S, .k5 G K L O T, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O S T, .k5 G K Q R T
]
private def sp35 : List (OrigSpec) := [
  .k5 G K Q S T, .k5 G K R S T, .k5 G L R S T, .k5 G M Q R T, .k5 G M Q S T, .k5 G M R S T, .k5 I K M Q R, .k5 I K O Q R,
  .k5 I K O S T, .k5 I K Q S T, .k5 I K R S T, .k5 I L O Q R, .k5 I L O Q T, .k5 I L O S T, .k5 I M R S T, .k5 J K M O S,
  .k5 J K M Q R, .k5 J K O Q R, .k5 J K O Q T, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T,
  .k5 J L M O R, .k5 J M O S T, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 K L M Q R, .k5 K L Q R T, .k5 K L R S T
]
private def sp36 : List (OrigSpec) := [
  .k5 K M Q R T, .k5 K O Q R T, .k6 A B D F G I, .k6 A B D F G J, .k6 A B D F G L, .k6 A B D F G O, .k6 A B D F G S, .k6 A B D F G T,
  .k6 A B D F I L, .k6 A B D F I M, .k6 A B D F I O, .k6 A B D F I S, .k6 A B D F J K, .k6 A B D F J L, .k6 A B D F K L, .k6 A B D F L O,
  .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F M O, .k6 A B D F O S, .k6 A B D F O T, .k6 A B D G I K, .k6 A B D G I L, .k6 A B D G I O,
  .k6 A B D G K L, .k6 A B D G L O, .k6 A B D G L S, .k6 A B D G L T, .k6 A B D G O S, .k6 A B D G S T, .k6 A B D I J K, .k6 A B D I K L
]
private def sp37 : List (OrigSpec) := [
  .k6 A B D I K O, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I O S, .k6 A B D I R S, .k6 A B D J K L, .k6 A B D K O S, .k6 A B D L O Q,
  .k6 A B D L O S, .k6 A B D L O T, .k6 A B D L Q S, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D O Q R, .k6 A B D O S T, .k6 A B E F I L,
  .k6 A B E F K L, .k6 A B E F L O, .k6 A B E F L S, .k6 A B E F O S, .k6 A B E G K L, .k6 A B E G L T, .k6 A B E I K L, .k6 A B E I L T,
  .k6 A B E J K L, .k6 A B E J O S, .k6 A B E L O S, .k6 A B E L O T, .k6 A B F G K L, .k6 A B F G L S, .k6 A B F I K L, .k6 A B F I L S
]
private def sp38 : List (OrigSpec) := [
  .k6 A B F J K L, .k6 A B F L O S, .k6 A B F L S T, .k6 A B G I K L, .k6 A B G L O S, .k6 A B G L O T, .k6 A B G L S T, .k6 A B G Q R S,
  .k6 A B I L S T, .k6 A B L O R S, .k6 A B L O S T, .k6 A B O Q R S, .k6 A D E F L O, .k6 A D E F L S, .k6 A D E G I L, .k6 A D E I K L,
  .k6 A D E I L S, .k6 A D E I L T, .k6 A D E J K L, .k6 A D E L O S, .k6 A D E L O T, .k6 A D E L S T, .k6 A D F I K L, .k6 A D F I L S,
  .k6 A D F J K L, .k6 A D F K O S, .k6 A D F L O S, .k6 A D F L O T, .k6 A D F L S T, .k6 A D G I K L, .k6 A D G I L S, .k6 A D G L O S
]
private def sp39 : List (OrigSpec) := [
  .k6 A D G L O T, .k6 A D G L S T, .k6 A D I K O S, .k6 A D I K Q S, .k6 A D I L S T, .k6 A D L O S T, .k6 A D O Q R S, .k6 A E F G K L,
  .k6 A E F G L O, .k6 A E F G L S, .k6 A E F I L S, .k6 A E F J K L, .k6 A E F L O S, .k6 A E F L O T, .k6 A E F L S T, .k6 A E F O S T,
  .k6 A E G I L S, .k6 A E G J K L, .k6 A E G L O S, .k6 A E G L S T, .k6 A E I K O S, .k6 A E L O S T, .k6 A F G I L S, .k6 A F G J K L,
  .k6 A F G L S T, .k6 A F I J K L, .k6 A F I K O S, .k6 A F I L S T, .k6 A F L O S T, .k6 A G I K O S, .k6 A G I L S T, .k6 A G L O S T
]
private def sp40 : List (OrigSpec) := [
  .k6 A I K Q R S, .k6 A L O Q R S, .k6 A O Q R S T, .k6 B D F G K L, .k6 B D F G L S, .k6 B D F I K L, .k6 B D F I L S, .k6 B D F J K L,
  .k6 B D F L O S, .k6 B D F L O T, .k6 B D F L S T, .k6 B D G I K L, .k6 B D G I L S, .k6 B D G J K L, .k6 B D G K O S, .k6 B D G L O S,
  .k6 B D G L O T, .k6 B D G L S T, .k6 B D I J K L, .k6 B D I K O S, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I O R S, .k6 B D I Q R S,
  .k6 B D J K O S, .k6 B D L O R S, .k6 B D L O S T, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B D O Q R S, .k6 B D O R S T, .k6 B E F G I L
]
private def sp41 : List (OrigSpec) := [
  .k6 B E F G K L, .k6 B E F G L S, .k6 B E F I K L, .k6 B E F I L S, .k6 B E F I L T, .k6 B E F J K L, .k6 B E F L O S, .k6 B E F L S T,
  .k6 B E G I K L, .k6 B E G I L T, .k6 B E G J K L, .k6 B E G L O S, .k6 B E I J K L, .k6 B E I K O S, .k6 B E I L S T, .k6 B E J K L S,
  .k6 B E L O S T, .k6 B F G J K L, .k6 B F I J K L, .k6 B F I M R S, .k6 B F L O Q S, .k6 B F L O S T, .k6 B G I K O S, .k6 B I J K O S,
  .k6 B I K Q R S, .k6 B L O Q R S, .k6 B O Q R S T, .k6 D E F G I L, .k6 D E F G K L, .k6 D E F G L S, .k6 D E F I K L, .k6 D E F I K O
]
private def sp42 : List (OrigSpec) := [
  .k6 D E F I L S, .k6 D E F I L T, .k6 D E F I O S, .k6 D E F J K L, .k6 D E F J M Q, .k6 D E F K O S, .k6 D E F L O Q, .k6 D E F L O S,
  .k6 D E F L O T, .k6 D E F L R S, .k6 D E F L S T, .k6 D E G I K L, .k6 D E G I K O, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I R S,
  .k6 D E G J K L, .k6 D E G K Q S, .k6 D E G K R S, .k6 D E G L O S, .k6 D E G L O T, .k6 D E G L S T, .k6 D E I J K L, .k6 D E I K L R,
  .k6 D E I K L T, .k6 D E I K O S, .k6 D E I K Q S, .k6 D E I L Q S, .k6 D E I L R S, .k6 D E I L S T, .k6 D E I O S T, .k6 D E I Q R S
]
private def sp43 : List (OrigSpec) := [
  .k6 D E J K L R, .k6 D E J K L S, .k6 D E J K L T, .k6 D E J K O S, .k6 D E K M R S, .k6 D E K Q R S, .k6 D E L O Q R, .k6 D E L O R S,
  .k6 D E L O S T, .k6 D E L Q R S, .k6 D E O Q R S, .k6 D F G I K L, .k6 D F G I L S, .k6 D F G J K L, .k6 D F G K R S, .k6 D F I J K L,
  .k6 D F I K L T, .k6 D F I K O S, .k6 D F I K Q S, .k6 D F I L S T, .k6 D F I M R S, .k6 D F I O S T, .k6 D F I Q R S, .k6 D F K L S T,
  .k6 D F K M Q S, .k6 D F K O S T, .k6 D F K Q R S, .k6 D F L M Q S, .k6 D F L O Q S, .k6 D F L O S T, .k6 D F L Q R S, .k6 D F O Q R S
]
private def sp44 : List (OrigSpec) := [
  .k6 D F Q R S T, .k6 D G I K L S, .k6 D G I K L T, .k6 D G I K M Q, .k6 D G I K O S, .k6 D G I K Q S, .k6 D G I K R S, .k6 D G I L S T,
  .k6 D G I M R S, .k6 D G I Q R S, .k6 D G J O R S, .k6 D G K M O S, .k6 D G K M Q S, .k6 D G K Q R S, .k6 D G L O Q R, .k6 D G L O Q T,
  .k6 D G L O S T, .k6 D G O Q R S, .k6 D G Q R S T, .k6 D I J K L T, .k6 D I J K O S, .k6 D I K M R S, .k6 D I K O R S, .k6 D I K Q R S,
  .k6 D I L Q R S, .k6 D L O Q R S, .k6 D O Q R S T, .k6 E F G I K L, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G J K L, .k6 E F G L O T
]
private def sp45 : List (OrigSpec) := [
  .k6 E F I J K L, .k6 E F I K O S, .k6 E F I K Q S, .k6 E F J K L R, .k6 E F J K L S, .k6 E F J K O S, .k6 E F L O R S, .k6 E F L O S T,
  .k6 E F O Q R S, .k6 E G I K L S, .k6 E G I K O S, .k6 E G I K Q S, .k6 E G J K L R, .k6 E G J K L S, .k6 E G J K L T, .k6 E G J K R S,
  .k6 E G J M R S, .k6 E G J Q R S, .k6 E I J K L T, .k6 E I J K O S, .k6 E I J O Q R, .k6 E I J Q R S, .k6 E I K Q R S, .k6 E L O Q R S,
  .k6 E O Q R S T, .k6 F G I K L T, .k6 F G I K O S, .k6 F G I K Q S, .k6 F G I L M Q, .k6 F G I L S T, .k6 F G I Q R S, .k6 F G J Q R S
]
private def sp46 : List (OrigSpec) := [
  .k6 F G L O S T, .k6 F G L Q R S, .k6 F G O Q R S, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K O S, .k6 F I J O R S, .k6 F I J R S T,
  .k6 F I K O R S, .k6 F I K Q R S, .k6 F I L Q R S, .k6 F I O Q R S, .k6 F J K L O Q, .k6 F J K L S T, .k6 F L O Q R S, .k6 F O Q R S T,
  .k6 G I K Q R S, .k6 G I L Q R S, .k6 G I O Q R S, .k6 G J K L R S, .k6 G L O Q R S, .k6 G O Q R S T, .k6 I J K L O S, .k6 I J K L O T,
  .k6 I J K L R S, .k6 I J K L S T, .k6 I J K O R S, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J O Q R S, .k6 I K Q R S T, .k6 I M O Q R S
]
private def sp47 : List (OrigSpec) := [
  .k6 J M O Q R S, .k6 J O Q R S T, .k6 L O Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E, .j35 A G D B E F, .j35 A G E B D F,
  .j44 A I B D E F, .j44 A I B D E G, .j44 A I B F E G, .j44 A I D E B F, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j35 A I B E F G,
  .j35 A I D B E F, .j35 A I D B E G, .j35 A I D B F G, .j35 A I D E F G, .j35 A I F B D G, .j35 A I G B D F, .j44 A J B D E F, .j44 A J B I E F,
  .j44 A J B I E G, .j44 A J D E B F, .j44 A J D F B E, .j44 A J D G B E, .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I F G, .j44 A J F G B D
]
private def sp48 : List (OrigSpec) := [
  .j44 A J F I B D, .j44 A J F I D E, .j44 A J G I B D, .j35 A J D E F G, .j35 A J I B D F, .j35 A J I B D G, .j44 A K B D E F, .j44 A K B D E G,
  .j44 A K B F E G, .j44 A K B G D F, .j44 A K B I E F, .j44 A K D E B F, .j44 A K D E B G, .j44 A K D F B E, .j44 A K D G B E, .j44 A K E F B G,
  .j44 A K F G B D, .j35 A K I B D F, .j44 A L B D F I, .j44 A L B D G I, .j44 A L B D I K, .j44 A L B D J K, .j44 A L E F J K, .j35 A L B D G K,
  .j35 A L B E F G, .j35 A L B E F I, .j35 A L B E G I, .j35 A L B E G K, .j35 A L B E J K, .j35 A L D B E F, .j35 A L D B E G, .j35 A L D B E I
]
private def sp49 : List (OrigSpec) := [
  .j35 A L D B E K, .j35 A L D B F I, .j35 A L D B G I, .j35 A L D B G K, .j35 A L D E F K, .j35 A L D E G I, .j35 A L D E G K, .j35 A L D F G K,
  .j35 A L D G I K, .j35 A L F B D G, .j35 A L F B D I, .j35 A L G B D F, .j35 A M L B D F, .j35 A O B D G K, .j35 A O B D G L, .j35 A O B E G K,
  .j35 A O D B D L, .j35 A O D B E G, .j35 A O D E F L, .j35 A O D E I K, .j35 A O D G I K, .j35 A O L B D F, .j35 A O L B D G, .j35 A O L B D I,
  .j35 A O L B D J, .j35 A O L B D K, .j35 A O L B E G, .j35 A O L B F G, .j35 A O L B F I, .j35 A O L B F K, .j35 A O L B G K, .j35 A O L D E F
]
private def sp50 : List (OrigSpec) := [
  .j35 A O L D E I, .j35 A O L D E K, .j35 A O L D F G, .j35 A O L D F I, .j35 A O L D F K, .j35 A O L D G I, .j35 A O L D G K, .j35 A O L D I K,
  .j35 A O L D J K, .j35 A O L E F I, .j35 A O L E F K, .j35 A O L E F M, .j35 A O L F G I, .j35 A O L F G K, .j35 A O L F I K, .j35 A O L F J K,
  .j35 A O L G I K, .j35 A O L I J K, .j35 A O L I K M, .j35 A Q O B D F, .j35 A Q O B D L, .j35 A Q O B E G, .j35 A Q O B E I, .j35 A Q O B E L,
  .j35 A Q O B G L, .j35 A Q O D E L, .j35 A Q O D F L, .j35 A Q O D G I, .j35 A Q O D G L, .j35 A Q O E F K, .j44 B I D E F G, .j44 B I D F E G
]
private def sp51 : List (OrigSpec) := [
  .j35 B I D E F G, .j44 B J D E F G, .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B K D E F G, .j44 B K D E F I,
  .j44 B K D E G I, .j44 B K D F E G, .j44 B K D F E I, .j44 B K D F G I, .j44 B K D F G J, .j44 B K D G E F, .j44 B K D G E I, .j44 B K D G E J,
  .j44 B K D I E F, .j44 B K D I E J, .j44 B K D I F G, .j44 B K D I F J, .j44 B K D I G J, .j44 B L D E G I, .j44 B L D E J K, .j44 B L D F J K,
  .j44 B L D G J K, .j35 B L D E F G, .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K
]
private def sp52 : List (OrigSpec) := [
  .j35 B L D F G I, .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j35 B L E F I K,
  .j35 B L F D J K, .j35 B L F I J K, .j35 B L G E J K, .j35 B L I F G K, .j35 B L I G J K, .j44 B M D K E F, .j44 B M D K E G, .j44 B M D K E I,
  .j44 B M D K F I, .j44 B M D L E F, .j44 B M E F F I, .j44 B M F K E I, .j44 B M G J E F, .j44 B O D E G I, .j44 B O D E J M, .j44 B O D F J M,
  .j44 B O D L E F, .j44 B O D L E G, .j44 B O D L E I, .j44 B O D L F K, .j44 B O D L J M, .j44 B O G L I K, .j44 B O I L F G, .j35 B O D E F K
]
private def sp53 : List (OrigSpec) := [
  .j35 B O D E G L, .j35 B O D E I K, .j35 B O D G I K, .j35 B O G D I K, .j35 B O L D F G, .j35 B O L D F I, .j35 B O L D F K, .j35 B O L D G I,
  .j35 B O L D G J, .j35 B O L D G K, .j35 B O L D I K, .j35 B O L D I M, .j35 B O L D J K, .j35 B O L D K M, .j35 B O L E F G, .j35 B O L E F I,
  .j35 B O L E F J, .j35 B O L E F M, .j35 B O L E G I, .j35 B O L E I K, .j35 B O L F G I, .j35 B O L F G J, .j35 B O L F G M, .j35 B O L F I K,
  .j35 B O L F J K, .j35 B O L F K M, .j35 B O L G I K, .j35 B O L G K M, .j35 B O L I J K, .j35 B O L I K M, .j44 B Q G O F I, .j44 B Q L O F G
]
private def sp54 : List (OrigSpec) := [
  .j44 B Q L O G M, .j35 B Q O D F L, .j35 B Q O D F M, .j35 B Q O D G K, .j35 B Q O D G L, .j35 B Q O D I K, .j35 B Q O D I M, .j35 B Q O D K M,
  .j35 B Q O E F I, .j35 B Q O E G I, .j35 B Q O E G L, .j35 B Q O E I K, .j35 B Q O E I M, .j35 B Q O G I K, .j44 B R G O O Q, .j44 B R L O O Q,
  .j44 D J F I E G, .j44 D J G I E F, .j35 D J I E F G, .j44 D K F G E I, .j44 D K F G G I, .j44 D K F I E G, .j44 D K F I E J, .j44 D K F I G I,
  .j44 D K F I G J, .j44 D K G I E F, .j44 D K G I E J, .j44 D K G I F J, .j44 D K G I I J, .j35 D K F E G I, .j35 D K G E F G, .j35 D K G E F J
]
private def sp55 : List (OrigSpec) := [
  .j35 D K I E F G, .j44 D L F G J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L F E G I, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K,
  .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G E F G, .j35 D L G E F I, .j35 D L G E F K, .j35 D L G E I K, .j35 D L G E J K,
  .j35 D L G F G K, .j35 D L G F I K, .j35 D L G G I K, .j35 D L I E F I, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G I, .j35 D L I E G K,
  .j35 D L I E J K, .j35 D L I F G I, .j35 D L I F I K, .j35 D L I F J K, .j35 D L I I J K, .j44 D M F I E G, .j44 D M F I E J, .j44 D M F K E G
]
private def sp56 : List (OrigSpec) := [
  .j44 D M F K E I, .j44 D M F K E J, .j44 D M F K G I, .j44 D M F K G J, .j44 D M G I E J, .j44 D M G J E F, .j44 D M G K E F, .j44 D M G K E G,
  .j44 D M G K E I, .j44 D M G K E J, .j44 D M I J E F, .j44 D M I J E G, .j44 D M I K E F, .j44 D M I K E G, .j44 D M I K E J, .j44 D M I K F G,
  .j44 D M I K F J, .j44 D M I L E F, .j44 D M I L E G, .j44 D M J K E F, .j44 D M J K E G, .j35 D M I E G J, .j35 D M L E F G, .j44 D O F L E J,
  .j44 D O F L E K, .j44 D O F L E M, .j44 D O F L G I, .j44 D O F L G K, .j44 D O F L G M, .j44 D O F L I K, .j44 D O F L J K, .j44 D O G L E K
]
private def sp57 : List (OrigSpec) := [
  .j44 D O G L E M, .j44 D O G L F I, .j44 D O G L F K, .j44 D O G L F M, .j44 D O G L J K, .j44 D O I L E F, .j44 D O I L E I, .j44 D O I L E J,
  .j44 D O I L E K, .j44 D O I L E M, .j44 D O I L F G, .j44 D O I L F K, .j44 D O I L F M, .j44 D O I L G K, .j44 D O I L G M, .j44 D O I L J K,
  .j44 D O I L J M, .j35 D O E F I K, .j35 D O E G I K, .j35 D O F E G I, .j35 D O F G I K, .j35 D O G E F I, .j35 D O G E I K, .j35 D O G E I M,
  .j35 D O G E J K, .j35 D O G F I K, .j35 D O I E F J, .j35 D O I E G I, .j35 D O I E G J, .j35 D O I F G K, .j35 D O I F J K, .j35 D O I G J K
]
private def sp58 : List (OrigSpec) := [
  .j35 D O L E F G, .j35 D O L E F I, .j35 D O L E F J, .j35 D O L E F K, .j35 D O L E F M, .j35 D O L E G I, .j35 D O L E G J, .j35 D O L E G K,
  .j35 D O L E G L, .j35 D O L E G M, .j35 D O L E I K, .j35 D O L E I M, .j35 D O L E J K, .j35 D O L E J M, .j35 D O L E K M, .j35 D O L F G I,
  .j35 D O L F G J, .j35 D O L F G K, .j35 D O L F G M, .j35 D O L F I K, .j35 D O L F I M, .j35 D O L F J K, .j35 D O L F K M, .j35 D O L G I K,
  .j35 D O L G I M, .j35 D O L G J K, .j35 D O L G J M, .j35 D O L G K M, .j35 D O L I J K, .j35 D O L I J M, .j35 D O L I K M, .j44 D Q F K E J
]
private def sp59 : List (OrigSpec) := [
  .j44 D Q F K E M, .j44 D Q F K G J, .j44 D Q F K G M, .j44 D Q F K J M, .j44 D Q F O E F, .j44 D Q F O E I, .j44 D Q F O E J, .j44 D Q F O E K,
  .j44 D Q F O G I, .j44 D Q F O G J, .j44 D Q F O G K, .j44 D Q F O G M, .j44 D Q F O I J, .j44 D Q F O I K, .j44 D Q F O I M, .j44 D Q F O J K,
  .j44 D Q F O J M, .j44 D Q F O K M, .j44 D Q G I E K, .j44 D Q G I E M, .j44 D Q G K E M, .j44 D Q G K J M, .j44 D Q G O E G, .j44 D Q G O E I,
  .j44 D Q G O E K, .j44 D Q G O F G, .j44 D Q G O F I, .j44 D Q G O F J, .j44 D Q G O F K, .j44 D Q G O F M, .j44 D Q G O I K, .j44 D Q G O J K
]
private def sp60 : List (OrigSpec) := [
  .j44 D Q G O J M, .j44 D Q G O K M, .j44 D Q I J E M, .j44 D Q I K E F, .j44 D Q I K E G, .j44 D Q I K E J, .j44 D Q I K E M, .j44 D Q I K F G,
  .j44 D Q I K F I, .j44 D Q I K F J, .j44 D Q I K F M, .j44 D Q I K G J, .j44 D Q I K G M, .j44 D Q I K J M, .j44 D Q I O E I, .j44 D Q I O E J,
  .j44 D Q I O F G, .j44 D Q I O F I, .j44 D Q I O F J, .j44 D Q I O F K, .j44 D Q I O F M, .j44 D Q I O G J, .j44 D Q I O G K, .j44 D Q I O G M,
  .j44 D Q I O J K, .j44 D Q J K E M, .j44 D Q J O G J, .j44 D Q K O F G, .j44 D Q K O F I, .j44 D Q K O G I, .j44 D Q K O I K, .j44 D Q L O E G
]
private def sp61 : List (OrigSpec) := [
  .j44 D Q L O E J, .j44 D Q L O E L, .j44 D Q L O E M, .j44 D Q L O F G, .j44 D Q L O F I, .j44 D Q L O F J, .j44 D Q L O F M, .j44 D Q L O G I,
  .j44 D Q L O G J, .j44 D Q L O G K, .j44 D Q L O G M, .j44 D Q L O I J, .j44 D Q L O I M, .j44 D Q L O K M, .j35 D Q I F J M, .j35 D Q L E F I,
  .j35 D Q L E G J, .j35 D Q L E G K, .j35 D Q L E G M, .j35 D Q L E J K, .j35 D Q L F G M, .j35 D Q L F I K, .j35 D Q L F I M, .j35 D Q L F J M,
  .j35 D Q L F K M, .j35 D Q L G I M, .j35 D Q L G J K, .j35 D Q L G J M, .j35 D Q L G K M, .j35 D Q L G L M, .j35 D Q O E F I, .j35 D Q O E F K
]
private def sp62 : List (OrigSpec) := [
  .j35 D Q O E F L, .j35 D Q O E G I, .j35 D Q O E G J, .j35 D Q O E G L, .j35 D Q O E G M, .j35 D Q O E I K, .j35 D Q O E I M, .j35 D Q O E J M,
  .j35 D Q O E K M, .j35 D Q O F I K, .j35 D Q O F I M, .j35 D Q O F K M, .j35 D Q O G I K, .j35 D Q O G I M, .j35 D Q O G K M, .j35 D Q O G L M,
  .j44 D R F I E M, .j44 D R F Q G I, .j44 D R G I E M, .j44 D R G J E M, .j44 D R G K E M, .j44 D R I K E M, .j44 D R J K E M, .j44 D R K M E J,
  .j44 D R L Q E I, .j44 D R L Q E J, .j44 D R L Q E M, .j44 D R L Q F G, .j44 D R L Q F I, .j44 D R L Q F J, .j44 D R L Q G I, .j44 D R L Q G J
]
private def sp63 : List (OrigSpec) := [
  .j35 D R I E F G, .j35 D R L E G I, .j35 D R O E I K, .j44 D S G I I L, .j35 D S G F K O, .j35 D S L E K O, .j35 D S L E K R, .j35 D S L F G O,
  .j35 D S L F I O, .j35 D S L F I Q, .j35 D S L F I R, .j35 D S L F J O, .j35 D S L F K O, .j35 D S L F K R, .j35 D S L G I Q, .j35 D S L G I R,
  .j35 D S L G J O, .j35 D S L G K O, .j35 D S L G L O, .j35 D S L I K O, .j35 D S L I K Q, .j35 D S L I K R, .j35 D S L K M O, .j35 D S L K M R,
  .j35 D S L O Q R, .j35 D S O E G L, .j35 D S O F K R, .j44 E J G I F G, .j44 E K F G G I, .j44 E K F I G J, .j44 E K G I F G, .j44 E K G I F J
]
private def sp64 : List (OrigSpec) := [
  .j44 E K G I I J, .j44 E L F G J K, .j44 E L G J J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K,
  .j35 E L G I J K, .j35 E L I F J K, .j35 E L I G J K, .j44 E M F I G J, .j44 E M F K G J, .j44 E M F L G J, .j44 E M G I F J, .j44 E M G K F J,
  .j44 E M I J F G, .j44 E M I K F G, .j44 E M I K F J, .j44 E M I K G J, .j44 E M I L F G, .j44 E M J K F G, .j35 E M K F G J, .j44 E O F L G M,
  .j44 E O F L I K, .j44 E O F L J M, .j44 E O F L K M, .j44 E O G L F M, .j44 E O G L K M, .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L F M
]
private def sp65 : List (OrigSpec) := [
  .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L J M, .j44 E O I L K M, .j35 E O G F J K, .j35 E O G F J M, .j35 E O L F G I, .j35 E O L F G J,
  .j35 E O L F G K, .j35 E O L F I K, .j35 E O L F J K, .j35 E O L F J M, .j35 E O L F K M, .j35 E O L G I K, .j35 E O L G J K, .j35 E O L G J M,
  .j35 E O L G K M, .j35 E O L I J K, .j35 E O L I J M, .j35 E O L I K M, .j44 E Q F I G M, .j44 E Q F I J M, .j44 E Q F K G M, .j44 E Q F K I M,
  .j44 E Q F K J M, .j44 E Q F L G M, .j44 E Q F O G I, .j44 E Q F O G J, .j44 E Q F O G M, .j44 E Q F O I J, .j44 E Q F O I M, .j44 E Q F O J M
]
private def sp66 : List (OrigSpec) := [
  .j44 E Q G I F M, .j44 E Q G I J M, .j44 E Q G K F M, .j44 E Q G O F J, .j44 E Q G O F M, .j44 E Q G O J M, .j44 E Q G O K M, .j44 E Q I K F M,
  .j44 E Q I K G M, .j44 E Q I K J M, .j44 E Q I L J M, .j44 E Q I O F G, .j44 E Q I O F M, .j44 E Q I O G J, .j44 E Q I O G M, .j44 E Q I O J M,
  .j44 E Q J O F M, .j44 E Q K O F I, .j44 E Q K O F J, .j44 E Q K O G J, .j44 E Q K O I J, .j44 E Q K O J M, .j44 E Q L O F I, .j44 E Q L O F J,
  .j44 E Q L O G I, .j44 E Q L O G J, .j44 E Q L O G M, .j44 E Q L O I K, .j44 E Q L O I M, .j44 E Q L O J M, .j44 E Q L O K M, .j35 E Q I F J K
]
private def sp67 : List (OrigSpec) := [
  .j35 E Q L F G M, .j35 E Q L F J K, .j35 E Q L G J M, .j35 E Q O F G J, .j35 E Q O F K M, .j35 E Q O G I K, .j35 E Q O G K M, .j35 E Q O I K M,
  .j44 E R F I G M, .j44 E R F K G M, .j44 E R F K I M, .j44 E R G I F M, .j44 E R G I J M, .j44 E R G Q F I, .j44 E R G Q F M, .j44 E R I K F M,
  .j44 E R I K G M, .j44 E R I K J M, .j44 E R I L G M, .j44 E R I Q F J, .j44 E R I Q G J, .j44 E R J K F M, .j44 E R J K G M, .j44 E R J O F M,
  .j44 E R J O G M, .j44 E R J Q F M, .j44 E R J Q G M, .j44 E R K M F J, .j44 E R K M G I, .j44 E R K M G J, .j44 E R K O F M, .j44 E R K Q J M
]
private def sp68 : List (OrigSpec) := [
  .j44 E R L Q G J, .j44 E R L Q I J, .j35 E R K F J M, .j35 E S L F K O, .j35 E S L G K O, .j35 E S L K M R, .j44 F K G I I J, .j44 F L G I J K,
  .j35 F L G I J K, .j35 F L I G J K, .j35 F L K G I K, .j44 F M I K G J, .j44 F M J K G J, .j44 F M J K I J, .j44 F O G L I K, .j44 F O G L J K,
  .j44 F O G L J M, .j44 F O G L K M, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J K, .j44 F O I L J M, .j44 F O I L K M, .j44 F O K L J K,
  .j35 F O G I K M, .j35 F O L G I K, .j35 F O L G I M, .j35 F O L G J K, .j35 F O L G J M, .j35 F O L G K M, .j35 F O L I J K, .j35 F O L I J M
]
private def sp69 : List (OrigSpec) := [
  .j35 F O L I K M, .j44 F Q G K K M, .j44 F Q G O I K, .j44 F Q G O I M, .j44 F Q G O J K, .j44 F Q G O J M, .j44 F Q G O K M, .j44 F Q I K G J,
  .j44 F Q I K G M, .j44 F Q I K J M, .j44 F Q I K K M, .j44 F Q I O G J, .j44 F Q I O G K, .j44 F Q I O G M, .j44 F Q I O J K, .j44 F Q I O J M,
  .j44 F Q I O K M, .j44 F Q J K G M, .j44 F Q J O G M, .j44 F Q K O G I, .j44 F Q K O G J, .j44 F Q K O G M, .j44 F Q K O I J, .j44 F Q K O I M,
  .j44 F Q K O J M, .j44 F Q L O G I, .j44 F Q L O G J, .j44 F Q L O G K, .j44 F Q L O G M, .j44 F Q L O I J, .j44 F Q L O I K, .j44 F Q L O I M
]
private def sp70 : List (OrigSpec) := [
  .j44 F Q L O J M, .j44 F Q L O K M, .j44 F Q M O G J, .j35 F Q L G I M, .j35 F Q L G J M, .j35 F Q L G K M, .j35 F Q L I J K, .j35 F Q O G I K,
  .j35 F Q O G K M, .j35 F Q O I J K, .j35 F Q O I J M, .j35 F Q O I K M, .j44 F R G K J M, .j44 F R I K G M, .j44 F R I K J M, .j44 F R I L G M,
  .j44 F R I O G M, .j44 F R I O J M, .j44 F R I Q G I, .j44 F R I Q G J, .j44 F R I Q G M, .j44 F R J K G M, .j44 F R J K G Q, .j44 F R J O G K,
  .j44 F R K M G J, .j44 F R K O G J, .j44 F R K O G M, .j44 F R K Q G M, .j44 F R K Q I M, .j44 F R L O G J, .j44 F R L O I J, .j44 F R L Q G I
]
private def sp71 : List (OrigSpec) := [
  .j44 F R L Q G J, .j44 F R L Q I J, .j44 F R L Q I K, .j35 F R L I J K, .j35 F R L I J M, .j44 F S G I I L, .j44 F S G L M Q, .j44 F S I L K O,
  .j44 F S I L M R, .j44 F S I O M R, .j44 F S J O G R, .j44 F S J O M R, .j44 F S K L M R, .j44 F S K O J R, .j44 F S K O M R, .j44 F S K Q I R,
  .j44 F S K Q M R, .j44 F S L Q I R, .j35 F S G I K L, .j35 F S G I K O, .j35 F S G I K Q, .j35 F S G J K O, .j35 F S G O Q R, .j35 F S I J K L,
  .j35 F S I O Q R, .j35 F S L G I L, .j35 F S L G I O, .j35 F S L G I Q, .j35 F S L G I R, .j35 F S L G J O, .j35 F S L G K O, .j35 F S L G Q R
]
private def sp72 : List (OrigSpec) := [
  .j35 F S L I J O, .j35 F S L I J R, .j35 F S L I K O, .j35 F S L I K Q, .j35 F S L I K R, .j35 F S L I M R, .j35 F S L I Q R, .j35 F S L J K R,
  .j35 F S L J M R, .j35 F S L J Q R, .j35 F S L K M O, .j35 F S L K M Q, .j35 F S L K M R, .j35 F S L K Q R, .j35 F S L O Q R, .j44 F T K L I L,
  .j35 F T G I L S, .j35 F T G J K L, .j35 F T G L O S, .j35 F T L I O S, .j35 F T L K O S, .j44 G L I K J K, .j44 G O I L I K, .j44 G O I L J K,
  .j44 G O I L J M, .j44 G O I L K M, .j44 G O K L I K, .j35 G O L I K M, .j44 G Q I K J M, .j44 G Q I K K M, .j44 G Q I K L M, .j44 G Q I L J M
]
private def sp73 : List (OrigSpec) := [
  .j44 G Q I O J K, .j44 G Q I O J M, .j44 G Q I O K M, .j44 G Q J K K M, .j44 G Q K O J M, .j44 G Q L O I K, .j44 G Q L O I M, .j44 G Q L O J M,
  .j44 G Q L O K M, .j44 G R I K J M, .j44 G R I L J M, .j44 G R I L K M, .j44 G R I L K Q, .j44 G R I Q J M, .j44 G R J O O Q, .j44 G R K O J M,
  .j44 G R L Q I K, .j44 G R L Q J M, .j44 G R L Q K M, .j44 G S I L J O, .j44 G S I L K O, .j44 G S I L K R, .j44 G S I L M Q, .j44 G S I L M R,
  .j44 G S I L O R, .j44 G S I L Q R, .j44 G S I O M R, .j44 G S J O M R, .j44 G S J O Q R, .j44 G S K L M R, .j44 G S K L O R, .j44 G S K O J R
]
private def sp74 : List (OrigSpec) := [
  .j44 G S K O M R, .j44 G S K O Q R, .j44 G S K Q M R, .j44 G S K Q Q R, .j44 G S M Q J R, .j35 G S L I K O, .j35 G S L I K Q, .j35 G S L I K R,
  .j35 G S L I M R, .j35 G S L J K L, .j35 G S L J Q R, .j35 G S L K M O, .j35 G S L K M Q, .j35 G S L K M R, .j35 G S L K Q R, .j35 G S L O Q R,
  .j44 G T K L I L, .j44 G T O S Q R, .j35 G T L I L S, .j35 G T L I O S, .j35 G T L K O S, .j35 G T L K Q S, .j35 I O K J K L, .j35 I O L J K L,
  .j44 I Q K O J M, .j44 I Q L O J K, .j44 I Q L O J M, .j44 I Q L O J O, .j44 I Q L O K M, .j44 I R K O J M, .j44 I R K Q J M, .j44 I R L O J K
]
private def sp75 : List (OrigSpec) := [
  .j44 I R L O J L, .j44 I R L O J M, .j44 I R L O J Q, .j44 I R L O K M, .j35 I R L J K L, .j44 I S K O J R, .j44 I S K O M R, .j44 I S K O Q R,
  .j44 I S L O J R, .j44 I S L O K Q, .j44 I S L O K R, .j44 I S L O Q R, .j44 I S M O J R, .j44 I S M Q J R, .j35 I S L J K L, .j35 I S L J K O,
  .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M O, .j35 I S L K M Q,
  .j35 I S L K M R, .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L O Q R, .j35 I S O K M R, .j44 I T L O J K, .j44 I T L O Q R, .j44 I T L O R S
]
private def sp76 : List (OrigSpec) := [
  .j44 I T L S J M, .j44 I T L S K M, .j44 I T L S Q R, .j44 I T O S Q R, .j44 I T Q R K M, .j44 I T R S K M, .j35 I T L J K L, .j35 I T L J O S,
  .j35 I T L K O S, .j35 I T L M R S, .j35 I T L Q R S, .j44 J S K O M R, .j44 J S K O Q R, .j44 J S K Q M R, .j44 J S L O M R, .j44 J T L O R S,
  .j44 J T L S Q R, .j44 J T O S M R, .j44 J T O S Q R, .j35 J T K O R S, .j44 K S L O M Q, .j44 K S L O M R, .j44 K S L O Q R, .j44 K S O Q Q R,
  .j35 K S L M O R, .j44 K T L O Q R, .j44 K T L O Q S, .j44 K T L O R S, .j44 K T L S Q R, .j44 K T O S Q R, .j35 K T L M Q S, .j35 K T L M R S
]
private def sp77 : List (OrigSpec) := [
  .j35 K T L Q R S, .j35 L S M O Q R, .j35 L S O O Q R, .j35 L S Q O Q R, .j35 L S R O Q R, .j35 L T O M R S, .j35 L T O O R S, .j35 L T O Q R S,
  .j35 L T S O Q R, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))))) (.node (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))))))) (.node (.node (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.node (.leaf sp56) (.leaf sp57)))))) (.node (.node (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62)))) (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67))))) (.node (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))) (.node (.node (.leaf sp73) (.leaf sp74)) (.node (.leaf sp75) (.node (.leaf sp76) (.leaf sp77)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P K L T,P A B D,N L O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k B T O,k G M A,k G O T,k G R B,k L L E,k E L B,k E S K,k F D K,k F F R,k F J R,k B T M,k D S G,k F M T,k L I L,k G I G,k E A K,k E D J,k L I J,k F Q F,k F E J,k F G S,k B L K,k K B T,k K D A,k L B S,k D K S,k D L A,k G E B,k G E I,k E M J,k E Q A,k G J R,k G Q I,k D T D,k E I G,k F L F]), ([P I K Q,P F I K,P A B D,P F O T,N D O Q,N F I J,N F O Q,P D I K],[k J R I,k J J M,k D T D,k F M B]),
  ([N E F I,N F I J,N D O Q,P A B D,N L O Q,P I L T,N K Q R,N F O Q],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k B B M,k E B M,k E M F,k E M G,k L O J,k D D S,k D D T,k E L B,k E M L,k E S K,k F F R,k F J R,k B B L,k B T M,k L I J,k F M T,k B L A,k L B Q,k B Q M,k L I L,k D S G,k F G S,k B K T,k B L E,k B Q L,k E A M,k E M J,k F R S,k L O K,k D D F,k E S I,k F F O,k D D D,k I T E,k I T O,k E M R,k F L S,k F M K,k D T D,k E A A,k A R F,k F S E,k J O B,k F S M,k J R K,k F O I,k I K K,k I K O,k K B L,k D L D,k D M E,k G T E,k G G K,k E L K,k E D B,k G J K,k G T D]), ([N F I J,P I L T,N K Q R,P A B D,N D O Q,N L O Q,N F O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k L O J,k L O L,k B T O,k D D T,k E L B,k F D K,k F F R,k L I I,k F J R,k B T M,k F M T,k G F S,k B Q M,k L G R,k E I B,k F E G,k L I L,k D R M,k D R Q,k B Q L,k I K E,k E A M,k G M M,k K B F,k E E A,k E T T,k F A E,k A O A,k L I J,k F M K,k F E J,k E A A,k A S K,k J R L,k J R O,k D D F,k F D J,k K B Q,k D D D,k F A M,k J O F,k F O I,k I K M,k I K T,k E D B,k D L J,k G G K,k K I G,k G T B,k F S B]),
  ([P L O T,P E I K,N E I J,N D F G,P B E G,P A B D,P F L O],[k A A A,k A A B,k A A K,k B T O,k D S G,k B T M,k I T E,k A S D,k F S K,k A S B,k G T D,k F O I,k D L D,k I K O]), ([N I K Q,P D E G,P F I J,P R S T,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k B T O,k G J Q,k G R B,k B G M,k A A L,k B T M,k L M R,k B G O,k G A T,k G S T,k E S I,k F F O,k A Q I,k B M S,k G G K,k G G R,k E D B,k E O S,k E O T,k B D R,k K Q M,k G R F,k D S G,k L O O,k E R E,k I T E,k L O F,k K S R,k A S F,k I I J,k A S E,k G T D,k I I B,k D L D,k I K O]),
  ([P D E G,P F I J,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k L O Q,k B J R,k G E T,k G J Q,k B G M,k A A L,k F J R,k D A A,k G S O,k B G O,k G A T,k G M J,k G R Q,k G S T,k K R F,k K R I,k K R K,k F F R,k K Q M,k F G O,k E K D,k E Q A,k G G R,k A M G,k I T B,k J R D,k F L Q,k E D J,k I I Q,k A I S,k D L A,k F O S,k G T M,k F S K,k I I J,k L O F,k E O L]), ([P F I J,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k L O R,k G M R,k G R B,k A A L,k D S B,k D R O,k L M R,k G M J,k G R Q,k G S S,k G S T,k K R I,k F F D,k D F F,k F G O,k D A F,k D F E,k K B B,k F F E,k J Q R,k K Q M,k G G G,k L L Q,k L O F,k F F F,k K S S]),
  ([P A B E,P D E J,N A O Q,P A B D,N J R S,P G J K,N L Q R,P E G J,N I Q R,P B E I,P E J K],[k A A B,k I I E,k F Q G,k K K B,k E D R,k E G J,k J S I,k I L D,k I I B]), ([N E I K,N B D F,P F J K,N J R S,N L Q R,N A O Q,P A B D,P E J K,P E G J,N I Q R,P G J K,N L O Q,N D O Q,P D F I,N B D G],[k A A B,k A A I,k A A K,k A A O,k A A Q,k G O L,k F J R,k D G E,k L I L,k E S I,k B F L,k E D J,k K D A,k D B F,k E A D,k F G S,k J R J,k L I J,k B F F,k B K A,k D S K,k D T K,k L O T,k D L E,k I K Q,k I I B,k J S M,k J S Q,k E O F,k F B E,k G E D,k G M O,k D K Q]),
  ([P B E I,N A B E,N I R S,P D G I,N L Q R,P D F I,N A O Q,P A B D,N K Q R,P E I K,N B O Q],[k A A A,k A A B,k I R K,k B T O,k F D J,k F F O,k B T M,k I K O,k I I B,k J S L,k J S O,k E M S,k F A O,k G D T,k G M K,k D K Q]), ([N A B E,P D F I,P G I L,N A O Q,P A B D,P G J K,P D E L,P F J K,P I J R,N L Q R,N F I J,N I R S,P D G I,N I K M,N K Q R,P E I K,N B O Q,N B E G],[k A A A,k A A B,k A A D,k A A K,k L Q B,k A B M,k B T O,k D L D,k D L O,k B T M,k B B L,k G I E,k K K S,k F T K,k G E D,k A Q B,k A B I,k D K Q,k A Q A,k G M O,k I I B,k D L G,k I L B,k I I O,k F A E]),
  ([N G I K,N A D E,P G J K,P D F I,N I K M,N D O Q,P E I K,N B D L,P G I L,N K Q R],[k A A B,k F A E,k F F O,k I K R,k J R D,k J R I,k A L I,k E E Q,k D M A,k G T K,k G M O,k D L G]), ([N B D L,P E F I,N D E G,N F I J,N E O Q,N I Q R,N K Q R,N D O Q,P G J K,P D F I,N I K M,P E I K,P G I L,N A O Q,P D E L,N L Q R,N J R S],[k A A A,k A A B,k A A D,k A A K,k B T O,k I L D,k A F G,k D S B,k B T M,k E G J,k E A A,k K K R,k I I I,k L Q E,k J R L,k F D J,k G F O,k I K T,k D M A,k D L J,k G M K,k G T B,k E E A]),
  ([P F L O,N D E G,N A O Q,P A B D,N L Q R,N F I J,N E O Q,N I Q R,N K Q R,N D O Q,N J R S,N I R S,N B O Q,N L O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k F D E,k B T O,k F F R,k L I I,k A F G,k D S B,k F J R,k B T M,k E I B,k E T A,k F E G,k F G O,k A F F,k E A A,k L I L,k I K E,k K B B,k A M E,k F L Q,k D T D,k L Q A,k L Q D,k F O S,k F Q E,k E B M,k E D M,k L Q F,k A F M,k I I B,k I I F,k J S G,k K K S,k D S G]), ([N E I K,P E G J,N L Q R,N A O Q,P A B D,N J R S,N I Q R,N L O Q,N D O Q,N B D G,N F L O,N K Q R],[k A A A,k A A I,k A A O,k A A Q,k E S I,k F D K,k L I I,k F J R,k K Q O,k E T A,k F E G,k F G O,k L I L,k E I S,k F L G,k L Q A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N B D L,P D F I,N L O Q,N F I J,N D E G,N E O Q,N I Q R,N K Q R,N D O Q,N F L O,P E I K,N A O Q,N L Q R,N J R S],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k F D E,k F F R,k L I I,k D S B,k F J R,k D A Q,k E I B,k F G O,k K J F,k I K E,k I L D,k L Q F,k E G I,k B B M,k K Q J,k B B E]), ([P D F I,N D E G,N A O Q,P A B D,N L O Q,N F I J,N L Q R,N E O Q,N I Q R,N K Q R,N D O Q,N J R S,N I R S,N B O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k F D E,k L Q G,k B T O,k F F R,k L I I,k A F G,k D S B,k F J R,k B T M,k E I B,k F E G,k F G O,k A F F,k E A A,k L Q I,k L I L,k I K E,k L Q J,k L Q D,k A F M,k I I B,k F Q E,k I I F,k E D M,k K K S,k J S G,k D S G]),
  ([N D E G,N L Q R,N L O Q,N A O Q,P A B D,N F I J,N K Q R,N E O Q,N I Q R,N D O Q,N J R S,N I R S,N B O Q],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k L Q G,k L Q K,k L I F,k D S B,k F J R,k D M L,k D T D,k E I Q,k F E M,k K Q S,k A A S,k A E S,k L I J,k F L O,k A B J,k F G S,k E J M,k K B L,k I I M]), ([N F L O,P B D F,P A B D,N L O Q,N L Q R,N I R S,N I Q R,P D E G,N K Q R,N D F Q,P F I K,N F O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k B M K,k K Q O,k B T O,k L I I,k B M M,k E S I,k F F O,k B T M,k F G O,k B M L,k G G K,k G G R,k E Q M,k E Q Q,k B D R,k K Q I,k J R S,k D S G,k E I G,k E A A,k I T O,k F L B,k F M I,k F B M]),
  ([N D F I,P D E G,N G O Q,N F O Q,N K Q R,P A B D,N L O Q,N L Q R,N I R S,N I Q R,N A O Q,N F I J],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k D T D,k E I O,k I R R,k F F R,k F J R,k I I A,k B T M,k B D R,k L I L,k D S G,k E I S,k L Q M,k F L Q,k I T B,k I T E,k E Q A,k E S I,k K M T,k K R F,k F L D,k E I G]), ([P G I K,P E F I,P F I L,P F J K,N A O Q,N D O Q,P D E G,P I K R,N L Q R,P I K Q],[k A A B,k A A D,k A A K,k L E R,k J R L,k J R A,k D M R,k K B F,k I I L,k D R Q,k I T L]),
  ([P D E F,P E F I,P A B D,N L Q R,N A O Q,P F I L,N B D F,N G R S,P G J R,N I Q R,P F G I,P G I L,N D O Q],[k G F K,k J Q O,k E M E,k K S A,k D S Q,k E B K,k J S K,k I K J,k I I B]), ([N E I K,P G J R,P A B D,N L Q R,N I R S,N I Q S,P D E G,P R S T,N K R S],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k L O R,k E S J,k D E I,k A A L,k F J R,k D A D,k D D A,k D D B,k D I J,k G A T,k G M J,k G R Q,k G S D,k G S T,k D A Q,k F D L,k F F S,k L I Q,k L I L,k L O M,k L Q O,k B S F,k F E I,k D B J,k F L G,k J R I,k J Q T,k L L I,k E M J,k L Q Q,k E K D,k E Q A,k F A E,k F M E,k F R O,k J Q S,k B R A,k B R B,k L Q R,k D M D,k K B T,k F E K,k L E M,k E A D,k E D E,k J S Q,k I K L,k I I B]),
  ([P F G I,N E I J,N I R S,P E I K,N L Q R,N A O Q,P A B D,N K Q R,P D F I,N B O Q,N A D F,P B E G,P G I K],[k A A A,k A A B,k A Q F,k B T O,k B T M,k G J K,k G T D,k D L D,k L Q B]), ([P D G I,P B E G,P E F G,N I R S,N E I J,P E I K,P A B D,P R S T,P G I R,N L Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k L O S,k J S O,k B T O,k D E G,k D S G,k A A L,k B T M,k D E I,k G A T,k G M J,k G I F,k I T O,k B Q T,k I I B,k J R D,k D G E,k A T O,k I I K,k I K O,k F D J,k G L T,k D L D,k I K T,k G T E,k I I D,k E F D,k E B M,k K J M]),
  ([N L O T,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L O S,k B T O,k D J I,k L O F,k L I F,k L K M,k L K Q,k A A J,k A A L,k F J R,k B T M,k L K O,k F I K,k L M I,k L M K,k D E G,k L M A,k L O E,k G A T,k G F J,k G M J,k G Q G,k G R Q,k G S D,k G S T,k F D B,k L I Q,k D A F,k F G Q,k L L Q,k L Q L,k G G R,k L Q O,k B D R,k E R E,k D S G,k L Q S,k A O F,k F R Q,k I T O,k J R D,k F D J,k F F O,k F S E,k G G K,k E D B,k E O Q,k E Q Q,k L Q T,k L I J,k E L K,k F E J,k L R A,k E A A,k A I B,k F M G,k F M I,k I I B,k A M R,k L E G,k J S L,k K B Q,k E M S,k D M D,k G F O]), ([N D G I,P D F I,N I Q R,P F I K,N L O Q,P F J M,P A B D,P L O T,P D E K,P D G L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k B T O,k G S F,k D M R,k E A A,k F J R,k B T M,k F I G,k F S R,k A I B,k F M G,k L E G,k F O I,k A M R,k J O B,k K B Q,k E M R,k D R Q,k G F O]),
  ([P F G I,N E I J,P E I K,P L O T,P A B D,P B E G,P G I K,P G I Q,N L O Q],[k A A A,k A A B,k K Q I,k B T O,k L O O,k B T M,k G J K]), ([N D F I,P E G J,N K Q R,N L O Q,N A O Q,P A B D,P L O T,P D F L,N F I J],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k D M L,k D T D,k E I Q,k G S F,k F J R,k F S K,k A F B,k L I J,k F E M,k K Q S,k F G S,k F L O,k K B L,k A M B,k A M D]),
  ([N D F I,P I K Q,N F O Q,P G J K,P L O T,P A B D,N G O Q,N L O Q,P D E I,N F I J],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A L K,k D T D,k F F R,k F J R,k D O L,k L I L,k E I S,k K M T,k K Q O,k F L D,k F L Q,k F T M,k E I G,k K B B,k K R F,k D S B,k E Q A,k I T B]), ([N F G J,P F G Q,P L O T,P E F I,P A B D,N L O Q,N E F G,N B D F],[k A A I,k E B K,k D S Q,k F D K,k J O A,k I K J,k F O I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D E F,P F G I,N B D F,P A B D,P L O T,P G J K,N J Q R,N F I K,N I Q R,N L O Q,N D O Q,P F J K],[k A A B,k A A I,k A A O,k A A Q,k G G A,k E S K,k F F R,k F J R,k E O E,k G F K,k L I L,k E M J,k B B T,k J Q O,k G G G,k K R T,k B Q S,k E M D,k L R I,k K L K,k K Q J,k F G S,k E G I,k K Q R,k I L D,k D T K,k F O I,k J O D]), ([N G I K,N E I K,P L O T,N L O Q,N J Q R,P A B D,P G J K,N B D F,N F I K,N I Q R,N D O Q,P F J K],[k A A B,k A A I,k A A K,k A A O,k A A Q,k F D K,k F F R,k F J R,k L I L,k E K D,k F A E,k F M E,k B I B,k L R J,k D R M,k D R Q,k G M O,k G M Q,k K B T,k F B D,k F E J,k L E F,k E A D,k E E D,k J O G,k I K R,k F O I]),
  ([N E I K,P L O T,N L O Q,N D O Q,P A B D,N I Q R,N F O Q,N G O Q,N F I J,N K Q R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k E S I,k F D K,k L I I,k D S I,k F J R,k D F F,k F E G,k F G O,k D B G,k L I L,k D F E,k L R G,k J R E,k F L G,k J R I,k B F K,k E M J,k L R K,k D S L,k B E A,k J R L,k L E D,k A M T,k D M R,k G I B,k F S R,k K B F,k I T L,k D R Q]), ([P I K Q,P D F I,P E I K,N D O Q,N E O Q,N K Q R,P A B D,P L O T,N L O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k J R D,k K I K,k F F R,k L I I,k D S O,k F J R,k D S G,k E I B,k F G O,k A O S,k K J F,k B D R,k I K E,k F O I,k B D S,k F S B,k K J D,k L Q E]),
  ([N D E F,P A B F,P G I K,N B D L,P D E L,P L O T,N G K M,P F I Q,N L O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k B T O,k L I I,k A F B,k D R M,k D R O,k D R Q,k B T M,k A F A,k G M R,k K I E,k G M K,k A B K,k B K B,k F S B,k E E A,k F Q K,k B L O,k G T B,k K B F,k G G K,k A J D,k E D B]), ([N B D L,P G I K,P A B D,N F Q R,P F I K,P R S T,P D G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k L O S,k L R B,k A I B,k B J Q,k B M T,k B T O,k A A L,k F J R,k E A A,k B L G,k I L D,k B T M,k G M J,k G S T,k A S O,k B L F,k F S M,k G K T,k I K T,k I L B,k I S T,k I T G,k J R L,k A S L,k J R O,k L M R,k D L J,k E E M,k A G L,k D D F,k E S I,k L I J,k D T D,k D D D,k I K O,k E G F,k A R F,k F S E,k E F B,k E G E,k J R K,k L R O,k A D D,k A L I,k G F O,k G I E,k E B M,k D L D,k I K K,k G T E,k K B L,k E L K,k D M E,k L R E,k G G K,k E D B]),
  ([P D F I,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L O S,k L R B,k B T O,k A A L,k F J R,k B T M,k G M J,k G Q G,k G R Q,k G S D,k G S T,k D S O,k L I I,k L O J,k L M R,k D F F,k L O M,k D F E,k L L J,k F D D,k L R L,k L R M,k E L A,k F D J,k F F O,k F M Q,k I T S,k E B D,k A R R,k G K R,k L R Q,k F O I,k A O S,k J I A,k J O B,k J O K,k K I O,k E M R,k E A K,k D S L,k G F O,k L I G,k D R M,k F E J,k G M K,k L R D,k F A M,k J O F]), ([P A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L O S,k L R B,k L R R,k B T O,k A A L,k A R E,k D T D,k E I Q,k B T M,k G A T,k G M J,k G R Q,k G S D,k G S T,k E J G,k A E S,k L I J,k L O J,k G E D,k F G S,k L M R,k B B L,k B R J,k L O M,k D S G,k L L J,k L R G,k L R L,k F F O,k F R Q,k I T E,k I T O,k A G L,k F L Q,k L R F,k F O I,k D M E,k G G K,k E Q M,k J O F,k K Q I,k D M R,k E I G,k F S R,k F L B,k F B M]),
  ([N F G I,N E F I,P E J M,P D G L,P L O T,N B O Q,N A B D,N K Q R,N L O Q,P B E F],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k G S F,k B G O,k E L K,k D J M,k F J R,k F I G,k B G M,k G D R,k D O L,k F B J,k G T A,k G B R,k I R A,k L E G,k J B I]), ([P E I K,P G I K,N A B D,N L O Q,P L O T,N B O Q,N K Q R,N D O R,N D O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k B F D,k B T O,k L I I,k A A R,k D J J,k D J K,k D J L,k D J M,k B T M,k F E G,k J R D,k J S T,k I T F,k I T Q,k G G K,k G G A,k F D J,k D D D,k E O Q,k D K S,k G F O,k E Q M,k L I J,k E T E,k L R T,k G J K,k K Q I,k D J R,k G B I]),
  ([P G I K,P L O T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L R S,k B T O,k A A J,k A A L,k F J R,k D J K,k D J M,k D J O,k B T M,k G F J,k G M J,k G S T,k G G K,k D K O,k J R G,k E O Q,k G D O,k L I J,k D R L,k E T E,k A E Q,k B F T,k I D D,k G I T,k I T Q,k L M R,k A I A,k L S A,k E S I,k I R M,k L E D,k D L O,k F R D]), ([P E F I,N M R S,N B O Q,P I K Q,N G I Q,N I Q R,N A B D,N E F G,P G J Q,N L O Q,P L O T],[k A A I,k A A K,k A A O,k A A Q,k E Q M,k E S K,k D J J,k D J K,k D J M,k F J R,k B B T,k B E E,k L I L,k G G G,k G I B,k K Q J,k D O J,k E L M,k G T G,k L E F,k I R D,k E T E,k J B O]),
  ([P L O T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L R S,k L S B,k A A L,k F J R,k D J J,k D J K,k G F J,k G M J,k G S T,k F F R,k L I I,k L I L,k E Q A,k F A E,k F F J,k G G O,k I T B,k J Q S,k G F K,k L L E,k L L J,k L M Q,k L M R,k D F F,k F F O,k F G O,k D F E,k G G R,k E R D,k L S D,k E M J,k J R I,k K Q O,k D J S,k G B I]), ([P F I K,P E G I,P D F L,P B E G,N B O Q,N L Q R,P I K R,N D O Q,P I K Q],[k K S T,k J R I,k I Q S,k I I Q]),
  ([N G I K,N M R S,N I K M,N B O Q,P I K Q,N I Q R,N A B D,P G J R,N D O Q,P D F L,P B E G,N L Q R,P I K R,P G I L],[k A A K,k E Q A,k F A E,k D J J,k D J M,k I R I,k L S F,k G F K,k E M J,k J Q O,k K S A,k D O J,k E L M,k G T G,k L E M,k I R D,k E T F,k J B O]), ([P I K Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L R S,k L S E,k D J I,k L I F,k A A J,k D B O,k A A L,k F J R,k A A R,k D J K,k D J L,k D J M,k F F T,k L O F,k L K O,k L M K,k L O E,k B T R,k G A T,k G F J,k G M J,k G S T,k L O I,k L I Q,k D A F,k J R D,k L I L,k D J A,k D R K,k E T B,k F G Q,k L L Q,k E S J,k E S E,k I D D,k I T F,k I T Q,k G G R,k L M D,k A I A,k D L A,k E R E,k L S G,k I R M,k L E R,k D L O,k I I G])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N F G I,P K M R,N L Q R,P E J M,N B O Q,P D G L,N A B D,N K Q R,N E F I,P B E F,P G K L],[k A A D,k A A K,k B G O,k E L K,k D J M,k B G M,k G D R,k D O L,k F B J,k G T A,k I R A,k I R B,k J B I,k L E T]), ([P F G I,N B O Q,P D F L,N A B D,N L Q R,P G I R,P G I K],[k A A A,k A A B,k K S Q,k B T O,k I Q S,k B T M,k D J R,k G J K]),
  ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L R S,k L S E,k L S I,k B T O,k D J I,k L I F,k A A L,k F K M,k F J R,k A A R,k D J J,k D J K,k D J L,k D J O,k L K Q,k L O F,k B T M,k F I K,k L M I,k G F J,k G M J,k G S T,k G I E,k E S I,k F D J,k F F O,k J R G,k D L D,k I T E,k I T O,k G F O,k G G K,k J R Q,k A J A,k E O Q,k E Q Q,k L I J,k L S K,k E T E,k B G O,k E L K,k L S J,k B G M,k G D R,k E T L,k D O L,k F B G,k L O D,k L E G,k F B L,k F T G]), ([N E F I,N F G I,N B O Q,N A B D,P E J M,N L Q R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k B T O,k B G O,k E L K,k F A J,k A A R,k D J M,k A A L,k B G A,k F J R,k B T M,k B G M,k D K R,k D I J,k G I R,k I T Q,k B O I,k D O L,k D I K,k D G E,k G D R,k G T A,k L S J,k I R B,k F B G,k F B O,k L E G,k F T G]),
  ([N F I K,P G I K,P B G L,N L O Q,N B O Q,P M R S,N K Q R],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A Q,k F D J,k L I F,k F J R,k I R M,k L E D,k L I L,k D L O,k F D G,k F R B,k L M D]), ([P G I K,N L Q R,N A B D,N B O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k B T O,k L I F,k A A R,k D J J,k D J K,k D J M,k A A L,k F J R,k B T M,k D G A,k D I J,k G G K,k D G F,k D D Q,k D I K,k D O Q,k E O Q,k E O T,k D G E,k D E A,k L I I,k L I J,k L I S,k E Q M,k D R J,k E T A,k F E G,k E T E,k F K L,k I D D,k I T F,k I T Q,k G G A,k A I A,k D K S,k L S O,k G D T,k L S M,k B G Q,k G J K,k K Q I,k D J R,k G B G,k I Q S,k L J G,k L M D,k K R D,k E T I,k E R G,k J S F,k I B F,k I R F]),
  ([N E F I,N L Q R,P D E M,P D F L,P I K Q,P K M R,N B O Q,P B E G,P E G I,P B D L],[k A A A,k A A B,k A A G,k A A I,k A A M,k L S L,k I R I,k A G K,k L I F,k A A L,k D I J,k D D Q,k D I K,k L J A,k D E A,k L I I,k E M J,k B Q T,k K Q O,k F G I,k A K E,k A K D,k A I L,k G D M,k J R I,k I I Q,k G B G,k I Q S,k L J I,k L M D,k F K E,k E T S,k J R R,k J S J,k K T S,k G D L]), ([N M R S,P E F L,N A B D,P E G I,N F I Q,N E F G,N G L Q,N L Q R],[k A A A,k A A B,k A A I,k A A K,k A A M,k L S L,k B T D,k D J Q,k A A L,k E T S,k F J D,k F K L,k F I T,k D I J,k L E S,k G S G,k D D Q,k D I K,k E L M,k D G E,k D E A,k L I I,k K S A,k K S B,k F G O,k J S A,k G J M,k G B M,k A R B,k D K G,k A R A]),
  ([N L Q R,N B O Q,N A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S Q,k B T O,k L I F,k A A R,k D J J,k D J K,k D J M,k D J Q,k A A L,k F J R,k D G A,k D I J,k D G F,k D I K,k E S L,k F F S,k L I R,k D G E,k L I I,k L I L,k D F G,k F F O,k D R J,k E T A,k F E G,k F G O,k E Q A,k F A E,k F F J,k I D D,k I T F,k G G A,k G G R,k B E E,k G F K,k D K S,k D L A,k E R D,k I R J,k L S R,k B B T,k I R G,k L S S,k L M D,k G E E,k G E K,k K Q J,k D O J,k E L M,k G T G,k L E F,k I R D,k E T E,k J B O]), ([N K Q R,P E F I,N A B D,N B O Q,N G L O,N L O Q,N F L O,N G I K,N J K R],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k F F O,k D F E,k F F R,k L I I,k D J J,k D J K,k D J M,k F J R,k F G O,k L I L,k G G R,k F A E,k E R D,k G F K,k K Q J,k D O J,k E L M,k G T G,k L E F,k I R D,k E T E,k J B O]),
  ([P E J M,P K Q R,P L O S,P I K O,N A B D,P E F I,P F I L,N E F G,N I K M,N D O Q],[k A A I,k A A K,k A A O,k D A S,k D J J,k D J M,k G F O,k J B O,k J R F,k F G S,k F K J,k K L K,k D O J,k G T G,k I D I,k G D A,k I O J,k L M M,k F R J]), ([P D I K,P A B L,N G J Q,P K Q R,P L O S,P D E M,P B D I,P I K O],[k A A A,k A A B,k A A I,k A A K,k A A O,k G D A,k I O J,k G B T,k A A J,k F R J,k F R I,k L M M,k E T R,k F I D,k J K T,k L I T]),
  ([N O S T,P J Q R,N J O Q,P F G J,N F L S,N I L S,P Q R T,P D E G,P K Q R],[k A A A,k A A B,k A A M,k L L T,k L M M,k L A M,k L J Q,k E R A,k F G L,k G G R]), ([P O S T,P B D G,N F L O,P F G J,P M R S,P J M R,P G M R,P L O S,P A B L,N I L T,P I K O,P I J O],[k A A Q,k F R J,k L L G,k L L F,k L L K,k L F K,k K M K,k I O G,k E K G]),
  ([P B D I,P F G J,N J O Q,N I L S,P K Q R,P M R S,P L O S,N I L T,P I K O,N A B D,P E F I,N E F G,N L O Q,N I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k B T R,k G B T,k L J O,k F F B,k L K J,k D A S,k E S K,k F D K,k D J J,k D J K,k D J Q,k B B T,k G F O,k J B K,k G G F,k K O F,k E R Q,k K O G,k D O K,k E L T,k I D I,k L T D,k J L E,k J L L,k E T R,k D K G,k L M L,k L T F,k F T O,k L M M,k L T E,k L J Q,k E K K,k F G L,k G B M]), ([P E F I,N I L S,N A B D,N L O Q,P L O S,P M R S,N I L T,N G I K,N B O Q,N G L O,N J K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S T,k F F G,k E S K,k F D K,k F F R,k L I I,k D J J,k F F K,k F J R,k B B T,k D E S,k G F O,k L E G,k L I L,k G G F,k B O L,k D Q O,k E E Q,k F A E,k L T A,k F G B,k I B T,k G F K,k L K J,k G D K,k B A M,k L T B,k E T E,k L D L,k L I J,k E L M,k L T G,k A B F,k A G A,k D K K,k G T G,k D L S,k D J R,k J O L,k D O K,k G J M,k G D J,k J Q B,k F G L,k F J A,k G F F,k L M M])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N K O S,N O S T,P E G I,N E F I,N A B E,N L O Q,N D O Q,P D E G,P L O S,P K Q R],[k A A A,k A A B,k A A I,k A A O,k F K B,k L M M,k F F R,k F J A,k F K J,k I T B,k J R B,k L I J,k D L B,k E M G,k G J Q,k K M O,k I I Q,k G B G]), ([P K O S,N I K Q,P I K O,N A B D,N K L S,P K Q R,P I M Q,N L O Q,P D F L,N B O Q,P F M Q,P L O S,P F I K],[k A A K,k A A O,k G J S,k L A T,k D J Q,k D J S,k G B G,k G B J,k I Q T,k K Q Q,k L M L,k A R L,k E T R,k D K K,k J L E,k G D A]),
  ([P K Q R,N E F I,P M R S,N L O Q,N A B D,P L O S,P E G I,N B O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S T,k B T O,k G S L,k F F R,k A A R,k D J K,k D J L,k D J M,k D J Q,k F J R,k B T M,k D E S,k G G M,k G G O,k I T B,k A M J,k G I E,k L I L,k G G K,k F F D,k L J O,k L K J,k B B K,k D L D,k E M J,k B O O,k D R A,k F F K,k E M T,k F G B,k I D A,k I R L,k A G K,k G D K,k B D B,k B A M,k E O O,k L T K,k L T J,k G D J,k G F D,k J I A,k J M T,k K Q Q,k A Q D,k D J S,k D Q G,k J A M,k J A O,k G B F,k A E J,k E R Q,k E T E,k I D J,k J O J,k K Q L,k K Q R,k L D L,k D K G,k E I L,k E J I,k E I I,k L T F]), ([P E G I,P L O S,N A B D,N L O Q,P M R S,N B O Q,P K R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k L S T,k B T O,k E S K,k F F R,k D J K,k F J R,k B T M,k B E E,k G G M,k G G O,k I T B,k L I L,k G G K,k G I A,k L J S,k D R A,k L T I,k I D A,k E M J,k L T L,k G D K,k F F O,k J Q D,k K Q O,k D J S,k G B G]),
  ([P F L O,P D G L,P L O S,N L O Q,N A B D,P G I K,P A J K,P D F L],[k A A A,k A A B,k A A D,k A A K,k G B G,k B T O,k D J J,k D J R,k B T M,k G G F,k G J K,k I D E,k E L K,k B B G,k G T A,k E R L,k G B Q]), ([N K Q R,P D G L,N B O Q,N L O Q,P L O S,N A B D,N F L O,N E G I,P M R S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k B T O,k G S E,k E O Q,k E O S,k L I I,k A A R,k D J J,k D J M,k F J R,k B T M,k F I G,k L I J,k K Q M,k D R J,k F E G,k L I L,k E T E,k I D D,k G G A,k E Q A,k A I A,k D K S,k L S O,k G D T,k K Q O,k D O L,k D D F,k D D D,k E Q M,k K Q I,k E L K,k F T F,k G T A,k F B J,k G B Q,k I R A,k L E G,k J B I]),
  ([P E F G,P D G K,P K Q R,P L O S,P Q R T,P F G L,P A E F,N A B D,P B E F,P G K L],[k A A M,k I D G,k G T A,k F T F,k F B I,k G B O,k I O I,k L M M,k F R J]), ([P F G I,P F I K,N F L S,P M R S,N E G I,N A B D,N F L O,N L O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k K Q I,k K Q O,k B T O,k E O Q,k D J M,k E Q M,k E Q D,k B T M,k L I J,k D E E,k G J K,k E T E,k L B D,k D J R,k J A O,k G B D]),
  ([P F I K,P K Q R,P L O S,N A B D,N L O Q,P D G L,N F L S,P M R S,N E G I,N F L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k L T S,k B J Q,k B T O,k G S E,k E O Q,k E O S,k A A R,k D J J,k D J M,k F J R,k E L K,k B T M,k F I G,k L I J,k K Q M,k G G A,k G F O,k E T E,k F K J,k D K S,k D O L,k G T A,k G B Q,k F B M,k L E G,k L T R,k J B I]), ([N D G K,P D G L,N L O Q,P L O S,P E J M,N A B D],[k A A K,k A A O,k A A Q,k D K E,k D J M,k F J R,k G B Q,k J B I,k L E G]),
  ([P B D G,P I M Q,N L O Q,P D E J,P E J M,P D G L,P L O S,P G I K],[k A A A,k A A B,k G B Q,k B T O,k L E E,k B T M,k J B B,k G B K]), ([P K M R,P M R S,N L O Q,N A B D,N B O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k D G S,k L I F,k A A R,k D J J,k D J M,k D J O,k D G Q,k D G R,k L M D,k G J B,k L I L,k L T M,k E O Q,k E Q A,k L I J,k D R L,k E T E,k F E J,k F K J,k A E Q,k B F T,k B L K,k I D D,k G I S,k I T F,k I T Q,k G G A,k L T O,k D K S,k E O K,k K Q S,k L T Q,k L M L,k G E F,k L T T,k B K F,k F D I,k F D S,k M A B,k D K B,k G L B,k J I F,k L M M,k G D J]),
  ([N B D G,N K M R,N A B D,N L O Q,N B O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k L S L,k D K E,k D K F,k L S T,k B T O,k L I F,k A A R,k D J J,k D J K,k D J M,k D G O,k D R G,k E S R,k F E B,k F G J,k F J R,k B T M,k F I G,k I D D,k I T F,k G G A,k G G R,k L I L,k G D K,k D K S,k D L A,k D B K,k F F J,k J Q L,k D D D,k G E G,k E R G,k F B G,k D O Q,k E O T,k E Q M,k G D R,k I B F,k E L K,k I R F,k K Q I,k J S F,k L T O,k E T I,k L J G]), ([P M R S,N L O Q,N A B D,N B O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k L S L,k M A D,k B T O,k D J M,k F J R,k D G O,k D R G,k E S R,k F G J,k M A E,k B T M,k L I L,k I T F,k I T Q,k A F D,k G B M,k E G Q,k F F J,k A S I,k G B K,k G E G,k D K I,k E K B,k A I G,k I R F,k J S F,k E T I,k L J G,k L T O,k L T Q]),
  ([P L O S,P F L O,P A D I,P E I L,N I J M,P D F L,P D E F],[k A A A,k A A B,k F S J,k G G F,k A D M,k B B T,k G A I,k E M G]), ([N L O S,P B D I,N B O Q,P D E M,P E M R,N G I K,P K R S],[k A A A,k A A B,k A A G,k A A I,k L I F,k L J J,k L M E,k J S D,k F F O,k I R D])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P B D I,N L O Q,N B O Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k L S L,k L S T,k M A F,k B T O,k G B T,k D R F,k E G S,k E S K,k F F R,k L I I,k A A R,k D J J,k D J K,k D J Q,k A A J,k E T S,k F J D,k F J O,k F K L,k B T M,k A I I,k B G K,k B T K,k D E F,k D F R,k G D K,k J K T,k J M I,k J M T,k I R E,k L I J,k J O T,k G D I,k A T S,k B O E,k D O E,k E O Q,k E T T,k D L B,k L I Q,k L I T,k D K L,k B O D,k A D R,k B E E,k G G K,k I T B,k G F K,k F K F,k E L M,k M A I,k F T D,k G E K,k M A G,k K Q J,k K Q M,k E R D,k F I D,k E M G,k G E J,k L T A,k F G L,k L M M,k G D G]), ([N L O Q,N B O Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M A F,k M A J,k B T O,k F F R,k F J K,k L I F,k L I I,k A A R,k D J J,k D J K,k D J Q,k F J R,k E T S,k F J D,k F K L,k A B F,k B T M,k L I L,k B G K,k B T K,k D F R,k D L T,k J M T,k L I J,k B O E,k D L S,k E O Q,k E T T,k B O D,k I L E,k G T I,k G F K,k A I M,k D O R,k D K Q,k G D M,k G G R,k F G L,k F G O,k G F F,k G F G,k L M E,k G D J,k L T J,k G D T,k G T G,k K O G,k D O K]),
  ([N B D I,P E F I,N A B D,N D L O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k D K I,k D K J,k G T G,k B T O,k A A R,k D J J,k D J L,k F J R,k A S I,k J I L,k B T M,k A L K,k D G J,k A S J,k F E E,k F G L,k G F O,k A G D,k J I O,k G G A,k F D I,k D J R,k D K S,k J I F,k G J M,k F A E,k D O J,k I I R]), ([N I J M,N G I L,P G K O,P B D I,N J K O,P K Q R,N G K Q,N B L O,N A B D,P E F G,N F I M],[k A A B,k A A D,k A A K,k A A M,k A A O,k L S L,k B K A,k E T T,k F F B,k D J J,k D J M,k D J Q,k D R I,k E S T,k F E E,k I D D,k G I S,k J A G,k G G A,k A I J,k D O O,k G T A,k G T Q,k I O I,k J K B,k B G K,k E T R,k E T S,k L M L,k L L K,k F R G,k L F B]),
  ([N D G K,P I J M,P D I L,P B D I,N F G J,N K L S,P K Q R,N G I L,P D E M,N G K Q,P D E J],[k A A I,k A A M,k A A O,k A A Q,k L S L,k D O A,k J K B,k D R D,k F A Q,k F J R,k B G K,k E T R,k A D O,k A T F,k B S M,k D G K,k E T S,k L M L,k J B I,k F T B,k E T D,k L J T,k L D G,k E K I]), ([N G I L,N F G K,P B D I,P L O Q,P K Q R,N D I K,N A B D,P E F G,N F G J,N J K O,N F I M,N I L R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E L,k L J B,k D J J,k D J M,k D J Q,k D R I,k E S T,k F B I,k F E E,k F J S,k D G O,k E E I,k D G E,k I D D,k G I S,k J A G,k G G A,k G F I,k L E K,k G D K,k M A M,k B J G,k M A O,k F B S,k I O I,k A F Q,k D K G,k G T A,k D J T,k J L L,k D O O,k L K J,k J Q F,k G D D,k F K J,k L M L]),
  ([P E F G,N J K O,P L O Q,P B D I,P K Q R,N G I K,N D I K,N A B D,N F I M,N I L R,P G J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k G M O,k A A R,k D J J,k D J K,k D J M,k E S T,k F E E,k I S R,k G G R,k G I S,k I S J,k J A G,k G G A,k M A Q,k D L A,k G F K,k A I O,k F A F,k F A G,k L K J,k D D B,k G B L,k G D D,k G D F,k A F Q,k G T A,k L M L,k D J T,k D O O,k F K J,k J O O]), ([P G I L,N E F G,N F L O,P L O S,N A B D,N E G J,P E F I,N D I K,N G I K,N K L S,P K Q R,P I M Q,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k B B D,k B O K,k B I D,k G S L,k D J J,k D J K,k D J M,k D J Q,k E K T,k E Q R,k B D A,k D E S,k G F O,k G F R,k G F S,k B T R,k E R A,k L K J,k D B E,k J L E,k J B L,k J B M,k J B O,k B G K,k D Q G,k E T R,k E R Q,k E T E,k E T S,k A E F,k L M L,k J L L,k K O G,k K O I,k L D L,k I D I,k F T O,k D K G,k E L T,k E O A,k E L M,k G B M,k K O F,k L A M,k L T F,k E K K,k L L T]),
  ([N I L S,N E F G,N G I L,N F I K,P D E G,N D I K,P D E M,P I M Q,P K Q R],[k A A G,k A A O,k L S L,k L F I,k L K J,k E M D,k D B E,k J L E,k J L F,k J B M,k B G K,k E R Q,k E T S,k K O G,k L F F,k E I L]), ([N J K O,P G J K,P L O Q,P E F I,P K Q R,P L O S,N A B D,N G I K,P L R S],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k G S A,k L D D,k A A R,k D J J,k D J K,k D J L,k D J M,k D J O,k D J Q,k D R I,k E S T,k F E E,k F F K,k F J S,k F K M,k F J R,k D G E,k G F O,k G G R,k G J D,k I D D,k G I S,k I T Q,k J A G,k G G A,k G F I,k G M I,k G R O,k D G J,k B G E,k G D K,k G M G,k D K S,k J F S,k J G J,k M A L,k D B B,k J Q M,k B F J,k G D B,k I O J,k B L B,k E S O,k M A R,k E L R,k M A S,k M A T,k G D D,k G E A,k L M L,k K L I,k F K J,k E L M,k L D Q]),
  ([P I L S,P J K O,P D E F,P G I L,P B D G,P E F I],[k A A D,k A A I,k A A Q,k G B L,k G F R,k I R S,k K M B,k E M T]), ([P G J K,P K Q R,N G I K,P E F I,N A B D,P L O Q,P L O S,P L R S],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M B A,k D J J,k D J M,k A A L,k D E L,k L D F,k G M I,k G R O,k J G M,k J I I,k K M K,k E T E,k D K D,k M B B,k L K J,k F A F,k L D L,k G F K,k E L M]),
  ([N I L S,N G J O,N E F G,N F I O,P K Q R,P D E G,N D I K,P E G I,P D E M,P I M Q,N F I K,P J K O],[k A A A,k A A G,k A A O,k L S L,k M A T,k B T T,k L J Q,k L K J,k G G O,k D B E,k J L E,k J B M,k B G K,k E T R,k E R Q,k E T S,k L M M,k K O G,k L L F,k E L T,k L F K]), ([P L S T,N E F G,N F I L,P D E M,P D E G,P E G K,P I L S,P B D I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k G D D,k G S I,k A A J,k A A L,k F J R,k J A F,k J E I,k D J D,k D G K,k F I F,k L F O,k B G J,k D D K,k E M B,k E T S,k J B T,k J E J,k L F M,k E R M,k E I L,k K M A]),
  ([P K Q R,N G I K,P L O Q,P E F I,N A B D,P L O S,P L R S],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M B D,k F F G,k G S L,k A A R,k D J J,k D J K,k D J Q,k F F K,k A A L,k F J R,k B R J,k E Q R,k F A Q,k F G L,k D E S,k G F O,k G F I,k G M I,k L E A,k B O B,k B D S,k J F S,k J G E,k J I L,k M A L,k F G B,k F I A,k I R T,k I O J,k D I M,k D K Q,k E L Q,k M B E,k G E A,k K L T,k K M B,k E R J,k E M T,k M B F,k D I T,k L O G,k F I O,k E T R,k F J A,k J M I,k K O S,k G D G,k D O K,k I A E]), ([N E F G,N F I L,P L O Q,P D E M,P D E G,P I L S,P B D I,N K Q R],[k A A I,k A A M,k A A O,k A A Q,k E M L,k A A L,k F J R,k B A T,k D G J,k G G M,k L D I,k E L Q,k K L T,k B S R,k E R J,k F I Q,k M B F,k L O G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J K Q,P I L S,P E F I,N A B D,P G J K,N D L Q],[k A A I,k A A K,k A A M,k J Q J,k D J J,k D E T,k D K D,k L D F,k M B B]), ([P I L S,N K Q R,P L O Q,P E F I,N A B D,N D L Q],[k A A A,k A A B,k A A K,k A A M,k A A Q,k B A O,k D J J,k D J K,k D J M,k D J Q,k A A L,k M A L,k G F R,k G B T,k M B I,k I R T,k F A Q,k M B J,k E T A,k F K D,k J A G,k L O G,k G D D]),
  ([P D G K,N E F J,N F I O,N D I K,N I L S,P B D I,N A B D,P E F G,P G K Q,N B L O,N D L Q],[k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k D J K,k A A J,k B S R,k A A L,k F J R,k A L E,k J O S,k I O I,k L K K,k J Q L,k A F T,k G T A,k J M E,k E R G,k D J T,k D O O,k G D E,k J B R,k K R S,k L K G,k F K L]), ([N J K Q,P E F G,N I L S,N B L O,N A B D,N F I O,N D I K,P B D I,N D L Q,N G I K,N K Q R],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k D F F,k E L I,k E T A,k F E G,k F G O,k A A R,k D J J,k D J M,k D J Q,k A A L,k F J R,k F K F,k G G A,k I S R,k I S J,k L K K,k D G K,k D K S,k F B I,k F B J,k M B L,k A T E,k D K E,k I O F,k F A L,k L D T,k G D Q,k J B I,k L D F,k L F B,k L F D,k E T D,k J S B,k L D G,k E T S,k E K I,k L L K]),
  ([P E F G,N I L S,N A B D,N F I O,N D L Q,N B L O,N D I K,P B D I,N G I K,N K Q R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k M B M,k A T R,k D J J,k A A L,k D E T,k L I I,k I R T,k L K K,k B A O,k F A Q,k K O O,k J I I,k L D R,k E M T,k D K D,k I R S,k I O F]), ([N D J K,N K O S,N G K O,N E F G,N F J O,N J O Q,P D E M,N J K R,P D E G],[k A A O,k A A Q,k L S L,k J S E,k J D B,k E T S,k E R Q,k L F R,k K O T,k E L T]),
  ([P E F J,N I L S,N D I K,N K Q R,N B O Q,N A B D,N E F G,N F K M,N G K O,N J O Q,N J K R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L S L,k D K J,k M A K,k A A R,k D J J,k D J K,k D J L,k D J Q,k A A J,k F I M,k D K Q,k G G A,k G I E,k G F I,k L K K,k E F E,k F E B,k F E E,k F E G,k B B K,k I O R,k L J Q,k I O Q,k M B Q,k I O L,k J M G,k A G F,k I A E,k G D E,k D J R,k D O K,k J B Q,k K R R,k L K G,k F J D]), ([N G I K,P E F I,N A B D,N B O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k L S T,k M A K,k D J J,k D J K,k D J L,k D J M,k F F K,k A A L,k F J R,k B T R,k G F I,k G M I,k L M T,k L O B,k D G J,k G S M,k D K M,k J F S,k J G J,k M A L,k M B G,k G D K,k I O J,k D G T,k E S I,k M B K,k D A A,k L K K,k M B O,k L K D,k K O R,k B A T,k J G D,k L D T,k E L Q,k K O L,k B T A,k E R K,k F I S,k J G F,k L J S,k M B R,k E M T,k K O O,k F G O,k G G R,k E R D,k K O K,k D O J,k E L M,k E L O,k L D S,k L E Q,k E T E,k F K L,k J B O,k L K F,k L K G,k B S O,k E O G,k E L T,k I B E,k K O M,k I O M,k L G B,k J S F,k E T I]),
  ([N I L S,P A D G,P D E M,N G L O,P G I K,N D I K,N J K Q,P J M T,P I J M,P J M R,P I J Q],[k A A G,k A A M,k A A O,k L S L,k L K R,k L J T,k L K D,k A A L,k E T S,k D F D,k D J D,k J S D,k F K F,k B G J,k L G F,k J D R,k F S S]), ([P E F I,N B O Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S T,k M A K,k M B S,k B T O,k A A R,k D J J,k D J K,k D J M,k D J Q,k A A L,k F J R,k B T M,k G F I,k G M I,k G S B,k D G J,k B O J,k G F O,k G G K,k D K M,k J F S,k M A L,k L D K,k F D I,k E O Q,k E O S,k G D K,k B O T,k I O J,k I Q J,k J I F,k G R T,k J B O,k A G O,k D L O,k D M R,k I R S,k D L E,k E T E,k E M T,k K O Q,k K O O,k E O A,k E O B,k M B T,k B Q K,k M B B,k M B K,k B Q J,k E S T,k G R R,k G E Q,k I L J,k J L E,k F R E,k E T R,k L M L]),
  ([P G I K,P I K O,N G L O,N E F I,P I L S,N E I K,N F L O],[k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k B O T,k K M I,k D D R,k D R O,k F J R,k E L K,k B Q R,k D G J,k B Q J,k L D K,k G F M,k E M J,k K L O]), ([P E F G,N G I K,N G L O,P I L S,N A B D,N E F I,N D I J],[k A A A,k A A I,k A A K,k A A M,k A A Q,k B A S,k B B A,k E M L,k D J M,k E Q G,k K A R,k K L E,k K T D,k B B K,k D O L,k B Q J,k E M T,k G T A,k F T I,k G B L,k K L Q,k I S J,k E S T]),
  ([N J K O,N E F G,N I L Q,P I L S,N A B D,P F I L,N D I K,N J K Q,P L O Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k D K J,k E L K,k D J M,k D J Q,k D E S,k E S T,k F G L,k F J S,k J A G,k G D D,k L O G,k E T R,k F K D,k F K J,k J L E,k D F I,k G R I,k I S E,k G B E,k D J R,k G J L,k G J M,k L D G,k E L M]), ([N D I K,N J K Q,P I L S,N A B D,N I L Q,P L O Q,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k E M M,k A T R,k D J K,k D J L,k D J M,k D J O,k D J Q,k E K T,k A A L,k G I E,k A O E,k G M I,k G R O,k G S B,k B B K,k M D B,k E M T,k M D D,k E L K,k M D E,k J G L,k J I D,k K M O,k D Q D,k E T A,k D J T,k G B E,k I R R,k A E G,k E Q R,k J I I,k L D F,k D K D,k F T R,k G Q M,k G B L,k E Q E,k L O G,k D D B,k E T R,k G Q O,k J K A]),
  ([N G I K,P F I K,P F L S,N A B D,P L O Q,P D I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A S M,k D J K,k F F K,k A A L,k F J R,k A S Q,k D I K,k G F I,k G M I,k G R O,k D G J,k D I J,k I O J,k D K M,k J I A,k J D M,k J I O,k A G Q,k D K I,k G D K,k D J S,k E Q A,k D K D,k J I L,k G B J,k G T I,k F G L,k L O G,k G G R,k F K J,k D O R,k J Q K]), ([P F G I,P I J M,P L O Q,P I L S,P G I K],[k A A A,k A A B,k A A G,k A A M,k A A O,k B T O,k A A L,k B T M,k G R O,k B O J,k K M I,k G Q M,k L I G,k L O G,k F K J])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P D I K,P I L S,P L O Q,N A B D,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B T O,k E M L,k A A R,k D J K,k D J L,k A A L,k F J R,k B T M,k B K S,k D K R,k G I E,k G M I,k G S B,k D G J,k D A T,k B K R,k D L D,k J I O,k E M J,k M D G,k B Q E,k G G K,k B Q J,k E O Q,k M D I,k E L K,k G D S,k K L O,k E S F,k L I G,k B F I,k F K J,k G E O,k L O G]), ([P I L S,P L O Q,N A B D,N I L Q,N D L Q,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k B A O,k E M M,k M D J,k D J K,k D J L,k D J M,k D J O,k A A L,k A T R,k E K T,k M D F,k G I E,k A O E,k G R O,k G S B,k D E T,k G S L,k J Q A,k B B K,k M D B,k K M O,k D Q D,k E S S,k E M T,k M D D,k J I D,k E L K,k D J T,k G B E,k I R R,k A E G,k E Q R,k J I I,k L D F,k D K D,k F T R,k G Q M,k G B L,k E Q A,k L O G,k E T M,k L L B,k J J T,k G Q O]),
  ([N D I K,N L S T,N G I K,N I L S,N D L O,N Q R T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D K M,k A T R,k L I F,k A A R,k D J K,k D J M,k D J Q,k F K S,k E T R,k F J A,k F K R,k D G A,k L K K,k J K T,k J L E,k J M T,k D G K,k F K O,k L K D,k L K J,k G F I,k B T G,k G D K,k F I D,k F K D,k J G I,k J O R,k J Q A,k D L B,k E Q R,k E S S,k L D R,k L K S,k I O T,k E Q A]), ([N L S T,N G I K,N A B D,P L O Q,N D L Q,N E F I,N I L S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B A O,k A A R,k D J K,k F F K,k A A L,k F J R,k B T R,k G F I,k L O G,k D G J,k G S M,k F J A,k F K J,k M D L,k J O T,k D F I,k A S M,k I O J,k J I O,k D L B,k A S Q,k D K I,k E Q A,k A S G,k J I L,k G T I,k J I J,k F G L,k D O R,k G E J]),
  ([N D F I,P G I O,P F J K,P L S T,N F L O,P L Q R,N B L O,N G L O,P I K M,N I L S,N A B D,N K Q R,P G J K],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k D J M,k D J Q,k A A L,k F J R,k D J D,k D G J,k L I L,k K M R,k G A S,k D M M,k I S E,k I S G,k E S R,k E S S,k E T A,k D K D,k L K G,k L L D,k I O F,k E T S,k D M R,k B G J,k J R T,k J D I,k J D R,k F S L,k F S S,k L A L,k L G Q,k E I G,k K O B,k I F T]), ([N E G I,P A E F,N A B D,N B L O,P F J K,N G I K,N D L O,P F I O,P L S T,N F L O,P L Q R,N G L O,P I K M,N I L S],[k A A D,k A A G,k A A M,k A A Q,k E Q D,k B D S,k A A L,k L K J,k E Q R,k G R K,k E Q K,k M D O,k I O D,k D J R,k D J T,k J G Q,k I S K,k E L K,k I O F,k G T A]),
  ([N B D F,N E F G,N K O R,N I L S,P I K M,N E F K,N D L Q,N D L O,P F J K,P F G K,N A B D],[k A A B,k A A M,k A A O,k A A Q,k L S L,k D J R,k D J T,k D K A,k F J R,k J G S,k J I D,k J Q G,k F G L,k E O G,k G J M,k L K G,k E L M,k F K L,k L E Q]), ([P I K M,N G I K,N I L S,N D L O,N A B D,N E F I,N B L O,P L S T,N F L O,P L Q R,N G L O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k D K M,k D J K,k D J L,k D J M,k A A J,k F F K,k A A L,k F J R,k G D K,k G I E,k J G J,k L K I,k L K K,k D B I,k D G J,k B B K,k B B Q,k E M Q,k L K J,k K M R,k E M T,k B J R,k D O M,k M D Q,k B A S,k J G D,k L D T,k E L Q,k M D R,k I O D,k I R R,k I S E,k E Q R,k E T A,k L D R]),
  ([N D I K,N K Q S,N J K Q,N E G J,N I O Q,N G I O,P D E M,N I K R,P D E J,N I K M],[k A A O,k L S L,k J S D,k J B O,k E T S,k E T E,k L L M,k L D S,k E Q T]), ([N K Q R,N E G J,N D L O,N D F K,N K O R,N A B D,N B L O,N J K Q,N I O Q,N I K M,P F I K,P L S T,N G I K],[k A A B,k A A K,k L S L,k D K A,k D F F,k E T A,k E F R,k E Q A,k F F J,k F F L,k F F O,k D J K,k D J M,k D J Q,k F K F,k J G D,k I T F,k G B J,k L B A,k L B B,k M D T,k I O J,k A G M,k G T I,k D K D,k D O R,k J B A,k L E I,k L B L,k F K L]),
  ([P D I K,P K Q R,N D F K,N A B D,P F I K,P L O Q,N G I K],[k A A G,k A A K,k A A M,k A A O,k A A Q,k M D G,k G M F,k D J K,k D J Q,k F F K,k A A L,k F J R,k L B M,k E Q D,k G F I,k B M D,k J I R,k I O J,k J A Q,k D Q G,k G T I,k A E J]), ([P G J K,P L S T,P F I K,N A B D,N E F G,N I K M,N D F K,P L O Q,N G I K,N I L S],[k A A B,k A A G,k A A K,k A A M,k A A O,k L S L,k D R A,k E Q A,k D J K,k D J M,k D J Q,k A A J,k F F K,k A A L,k G G R,k G R G,k G A S,k G F I,k G M I,k G R O,k L K K,k I G O,k I Q F,k J G D,k A E K,k L D R,k M E A,k G R I,k M E B,k J B M,k J B O,k J L E,k E T E,k B G K,k D Q G,k J L M,k L D L,k E T S,k A E J,k D K L,k D Q J,k E Q T,k G T J,k K M K,k E L F,k L L K,k I L G,k L A T,k F Q T]),
  ([N G I K,P L O Q,N A B D,N E F I,P L Q R],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k E M L,k D J K,k D J L,k F F K,k A A L,k G R J,k G F I,k G M I,k G R O,k G S B,k D K M,k J G J,k G D K,k B B Q,k M D K,k E O I,k M D M,k M D S,k E M J,k E Q A,k J I A,k B A S,k D J S,k I O E,k M E D,k E Q R,k F G L,k I R R,k K M O]), ([P I K O,P L S T,N E F J,N B L O,P F I K,N A B D,N D L O,N I L S,N G L O,P G I K,N F L O],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k I Q F,k J I A,k K L O,k I Q J,k J I F,k K M I,k D J M,k D J Q,k A A L,k F J R,k D J S,k A K J,k E F O,k A S J,k D Q I,k E I G,k D G J,k A K I,k A S I,k G A G,k I O B,k K M R,k A J R,k D K I,k L G Q,k I O J,k K M T,k J B O,k J L E,k E T E,k B G K,k K O D,k E T S,k E F I,k L J T]),
  ([P E F G,P L S T,N A B D,N B O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k L S T,k M A K,k M D A,k B T O,k A A R,k D J L,k D J M,k A A L,k F J R,k B A S,k E M L,k M E E,k B T M,k D K R,k G I E,k G F I,k G M I,k G R O,k G S B,k D G J,k E O Q,k E O S,k E O T,k E Q G,k K A K,k G R J,k B M S,k B B K,k I O O,k D K M,k L D K,k B O I,k B G M,k G D K,k E M J,k G D R,k D O L,k M D K,k F B I,k G T A,k L K D,k M E F,k G B K,k G B M,k I O I,k E G R,k E S F,k L I G,k D M R,k A S I,k I T O,k D F O,k E T E,k D K I,k F S S,k F K L,k J B B,k J B I,k A I G,k L G Q,k L G G,k L G L,k L G M,k I O M,k E M O,k J S F,k K O A,k E T I,k L J M]), ([P L S T,N B O Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k L S T,k M A K,k M D A,k M E G,k B T O,k D J K,k D J L,k D J M,k A A L,k F J R,k M E E,k E L K,k B T M,k G F I,k G R O,k D G J,k D G K,k B G T,k G G K,k G J K,k K M I,k B G R,k K M M,k D O Q,k E O Q,k E O T,k D J R,k E S F,k L I G,k G B D,k I T E,k D F R,k E T E,k G B J,k F K L,k J A O,k L B D,k D E E,k E Q J,k E Q M,k K M J,k K Q A,k E S M,k I O E,k J A R,k L B J,k L B L,k L J L,k E R G,k E T I,k I B F,k J S F,k I O M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N B O Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S T,k M A K,k M D A,k M E I,k B T O,k D J K,k D J L,k A A L,k F J R,k E M L,k M E E,k B T M,k G I E,k G A S,k G F I,k G M I,k G R O,k G S B,k L O G,k D G J,k D G K,k G R J,k G G K,k B B K,k D K M,k F K J,k L D K,k E O Q,k G D K,k D F K,k E M J,k L I G,k M D K,k K M Q,k I Q F,k K L O,k K M I,k L K R,k D L J,k E E A,k E O B,k F Q M,k I F K,k L G Q,k K O D]), ([P I K O,P F I K,P G I K,N B L O,N A B D,N D L O],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B K K,k I Q J,k M E J,k J I A,k J I F,k D J M,k A A L,k F J R,k D L O,k E F O,k D J S,k A S J,k F R K,k D G J,k A S I,k A B S,k D K I,k I R O,k I O A,k B T L,k F R F,k A K M,k G Q T,k L G Q,k B I I,k K M G,k E I G,k J B O,k G B B,k E T E,k K L O,k L I J,k G S B]),
  ([N L O Q,N B L O,P B O Q],[k A L B,k A L A]), ([N F G I,P F I Q,N B L O,P M R S,N A B O,P D E J,P E J M,P F I K,P L S T,P D G L,N A B F,N E F I,P G K L,P B D F,N D F I],[k A A D,k A A G,k A A M,k A A O,k A A Q,k D L F,k A Q G,k B G O,k E I G,k A A L,k F J R,k A F Q,k D M R,k B G M,k G B A,k I O B,k D G J,k G B S,k D L J,k D M L,k F B I,k L G Q,k I E M,k I Q O,k K O E,k J B I,k A B S,k J A S,k I Q K,k I B I]),
  ([N D F I,P F I K,P G I K,N B L O,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k D J S,k M E J,k B M T,k B T O,k D J K,k D J L,k D J M,k A A L,k F J R,k M E L,k B R E,k B T M,k A L K,k F R K,k D G J,k D G K,k G M I,k G R O,k B R D,k G G K,k M E K,k D O Q,k E O Q,k E S F,k L I G,k I T E,k I T O,k D F R,k E T E,k F K J,k F K L,k J A O,k L O G,k G B J,k L B D,k L B O,k D E E,k E Q J,k A K F,k E J F,k E Q M,k A K G,k A B Q,k M E M,k B G Q,k K M J,k K Q A,k K M M,k E S M,k I O E,k J A R,k I Q I,k L B L,k I B G,k E R G]), ([P F I K,P G I K,N A B D,N B L O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M E J,k M E O,k B M T,k B T O,k D J J,k D J M,k A A L,k F J R,k M E L,k G J Q,k B R E,k B T M,k F R K,k D G J,k G M I,k B R D,k G B D,k G F O,k I T S,k J I A,k D J R,k D O L,k E M G,k E G R,k G J K,k L I G,k E L K,k E T E,k F K J,k F T F,k G T A,k L O G,k F B I,k G B S,k I O I,k L G Q,k J B I,k A K M,k I Q K,k A K O,k A K K,k A B S,k D L O]),
  ([P G I K,N B L O,N A B D],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M E J,k M E Q,k D J J,k D J M,k D J Q,k A A L,k F J R,k M E L,k B G R,k F D I,k F R K,k I R Q,k D G J,k G M I,k G S B,k B G T,k B O T,k I Q J,k D I J,k D K M,k J I F,k L D K,k E T T,k F A B,k G R T,k D L O,k G D K,k D M R,k I R S,k E M J,k A K R,k A B S,k E M T,k J F S,k M A L,k A K S,k I R O,k K O O,k I O A,k A B T,k B T L,k J B O,k D L T,k F R F,k E T E,k I M M,k A K M,k K O Q,k L G Q,k E O A,k E O B,k F R E,k M B T,k L O G,k M B K,k E T R,k G F G,k J L E]), ([P J M Q,N D I K,P D E G,N I L S,N J Q R,N E F G,N A B I,P D E F,N D L Q,N B L O,N F I O,N A B F,N G K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L S L,k A A J,k E K T,k F I M,k L E B,k L K I,k L K K,k E L M,k B S S,k K O Q,k K O K,k F I S,k D L L,k B S F,k E R D,k L J S,k B S E,k G G R,k F G J,k F G L,k I Q G,k I Q L,k E M T,k I A G,k I A F,k D O T,k D O K,k K O M,k K S D,k B E S,k F J D,k J B M,k L K G]),
  ([N B L O,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M E J,k M E R,k A A R,k D J J,k D J K,k D J L,k D J M,k A A L,k F J R,k M E L,k F F K,k G I E,k F R K,k I R Q,k D G J,k G M I,k L M T,k L O B,k D L D,k D I J,k D B B,k D K M,k J G J,k M E E,k G D K,k A I T,k J F S,k M A L,k M B G,k J O Q,k I O J,k I O K,k E S I,k M B K,k D A A,k L K K,k M B O,k L K D,k A K R,k B L D,k K O R,k B A T,k A K B,k A K S,k J G D,k A K G,k A B T,k L D T,k A B Q,k E L Q,k K O L,k E R K,k J G F,k M E S,k D F O,k E T E,k F G S,k F K L,k J B O,k J D D,k I Q M,k L K G,k E R D,k E O G,k K O K,k I B J,k D O J]), ([N J M Q,N F I K,P D G L,N A B D,N A E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M E J,k M E T,k L I F,k A A R,k D J J,k D J M,k F D I,k A A L,k D F R,k D R L,k E T E,k F E J,k F G S,k F K J,k F J R,k F R K,k G F I,k D F Q,k F K L,k A E Q,k B G A,k B L K,k A D A,k F F R,k F I G,k L I L,k I D D,k G G A,k I D L,k F D G,k K L K,k A I A,k A I L,k D K S,k D Q E,k L M D,k D O J,k A B R,k G D M,k J M R,k M A A,k G D Q,k D L O,k G D J,k I D F,k F A E,k D M R,k G F E,k J R L,k L M M,k F D J]),
  ([P E F I,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M D A,k M E T,k B T O,k L I F,k D J J,k D J K,k A A L,k F J R,k A K Q,k B T M,k F R K,k G F I,k G F O,k A B T,k A D A,k F D K,k F F R,k L I I,k L I L,k I D I,k I T L,k B K I,k D Q O,k M F A,k I B T,k L I J,k B K A,k D L S,k E O Q,k E T T,k D O O,k I D J,k G F K,k G G A,k D O K,k F E E,k F E G,k K O S,k G F F,k L M E,k D O S,k F J A,k J B K,k L M M,k J I L,k G D J]), ([N I J M,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M E J,k M E T,k M F B,k B O E,k E O Q,k L I F,k D J K,k A A L,k A K Q,k E M G,k B O D,k F G B,k F R K,k G F I,k G E T,k G J Q,k A B T,k A D A,k F F R,k L I I,k D J S,k D L S,k I D J,k I T B,k I L I,k D O R,k A B O,k G G R,k D L K,k F G O,k K Q Q,k L M E,k G B G]),
  ([P I K O,P L S T,N A B D,P K O S],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M E T,k M F B,k M F D,k D J M,k A A L,k F J R,k G F I,k L I J,k L I L,k E T E,k E M J,k B G A,k G J S,k L A T,k I T F,k D J S,k G B J]), ([P K Q R,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M E J,k M E T,k M F B,k M F D,k B T O,k L I F,k A A R,k D J K,k D J M,k D J O,k A A L,k F J R,k B T M,k L M E,k D K R,k G J D,k F R K,k G F I,k B G E,k A D A,k L I J,k L I L,k D F R,k D R L,k E T E,k F G S,k F K J,k E M J,k D F Q,k F K L,k A E Q,k B F T,k B R J,k I D D,k G I S,k I D L,k I T F,k I T Q,k G G R,k L M L,k D Q E,k D L A,k J M R,k G D J,k L M M,k M F E,k F F K,k G E G,k L T O,k E O K,k L T T,k G E F]),
  ([P L O S,N I K O,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k M E J,k M E T,k M F B,k M F D,k M F F,k B T O,k G S E,k D J K,k D J L,k D B O,k D R E,k E S F,k F F K,k F J F,k L I G,k B T M,k D D F,k A E M,k F R K,k G F I,k E T E,k G G K,k I T E,k I T O,k D D D,k A D A,k F I G,k E O S,k L T O,k M A A,k E Q M,k K Q M,k I D F,k K Q I,k D O L,k D M R,k E L K,k G B K,k G T A]), ([P G K M,P D I K,N A B O,P D G L,N D O Q,N L O Q],[k A A D,k A A O,k A A Q,k F J R,k J R O,k L E G,k A S K,k I E O,k D M R])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N I K O,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k L S L,k M E J,k M E T,k M F D,k M F F,k M F G,k B T O,k L I E,k D J K,k D J L,k D B O,k D R E,k E K T,k E S F,k F F K,k F J F,k B T M,k F I J,k L I O,k F R K,k G F I,k G G K,k I D B,k I T O,k F K L,k A D A,k D O Q,k A I L,k L M D,k I D K,k G D M,k E R G,k M F I]), ([P G I K,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M E J,k M E R,k M F B,k M F D,k M F F,k M F J,k L I F,k D J K,k D J M,k A A L,k F J R,k B O T,k D A S,k L D J,k G G L,k F R K,k G F I,k B O S,k D O Q,k E O S,k A D A,k L I I,k L I J,k L I L,k I E Q,k D R J,k E T A,k D F R,k E T E,k I D D,k I T F,k I T Q,k F K L,k J B O,k A I L,k G D M,k M F I,k E R G,k J B I,k L M D,k I D F,k L T O,k D M R,k K M I,k K Q M,k G B K,k E L K,k D O L,k G T A]),
  ([N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M E T,k M F B,k M F D,k M F F,k M F K,k L I F,k D J M,k A A L,k F J R,k F F O,k G F I,k L I I,k L I J,k L I L,k D R J,k E T A,k D F R,k E M J,k F F J,k I D D,k I T F,k F K L,k K Q O,k A I L,k L M D,k G D M,k G B G,k J R I,k D J S]), ([N K Q R,P F L O,N I K M,P K Q S,P L O S,N A D F,P B I L,N B E G,P D E G,N G I K,N J K Q],[k A A B,k A A I,k E D D,k F F O,k F G O,k B K O,k A M L,k G G R,k G I J,k D L A,k E D J,k A J E,k G T M,k F Q J,k G J T,k B D L,k E M J,k B D D]),
  ([N A B F,P E F G,N E I J,N L O Q,N E K M,N B F G],[k A A I,k A A O,k D L G,k D L I,k K D E,k K B R,k F G S,k L I J]), ([P E F I,P K Q R,N O S T,N L O Q,P I K O,P F L O,P L O S,N E K M,N B F G,P D E I],[k A A A,k A A B,k A A I,k A A K,k A A O,k A L K,k G I E,k G M R,k E G S,k E S K,k E T K,k B B T,k L I L,k G G F,k D R M,k M F O,k F Q S,k A K A,k E E M,k E E Q,k L I J,k G J S,k F K J,k L M M]),
  ([N J M Q,N A D F,N I K M,P D E I,P I K O,P F I K,N B E G,P K Q R,N O S T,N F L M,N E F L],[k A A O,k F G S,k F K J,k K B M,k L M M,k D L A,k G I I,k G J S,k E D J,k G T M]), ([P F L O,P D E G,N L O Q,P L O S,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k M F L,k D I L,k F F G,k E G S,k F F R,k F J L,k L I I,k F F K,k F K M,k F J R,k D J B,k L I L,k G S G,k B O O,k E K D,k E Q A,k F A E,k B O M,k A M G,k F M E,k I T B,k G I E,k E A G,k A S D,k F S J,k G K M,k A M Q,k A S B,k D J F,k F O G,k F K E,k A I I,k I K L,k I K R,k E A M,k M F M,k D G E,k G J D,k G M F,k G K O,k B G E,k B M I,k M F Q,k A L L,k E M J,k G G F,k I K T,k M F R,k L D L,k L I J,k E D E,k E A K,k E D I,k E E M,k G G R,k G J Q,k F G L,k G T M,k G M B,k D L B,k L M M,k K F I,k F J A]),
  ([N D F I,P F I K,N E I J,P I K O,N F L O,N L O Q,P D F L,N I J M,N F I M],[k A A A,k A A G,k M F L,k E I Q,k D T F,k K M O,k K Q M,k F L R,k E S B,k L A T,k L L L]), ([P F I K,N I J M,P L O S,P I K O,N E I J,N F L O,N L O Q,P D F L,N F I M],[k A A A,k A A B,k A A I,k M F L,k M F T,k D A S,k G J Q,k J I A,k E E M,k F O G,k I K T]),
  ([N Q R T,N B E F,P G I L,P F G I,N F I K,N I K Q,N E I K],[k A A K,k A A O,k F E S,k F J A,k K G F,k K O G,k D R S,k E B L,k G F K]), ([N B D L,P K Q R,N L O Q,N E K M,P B E I,P L O S,N E I J,N K O S,P F G I,N F I K,N I K Q],[k A A E,k A A I,k E B J,k E E S,k E M K,k F D F,k E S K,k F D K,k F F R,k I K O,k I K J,k I K R,k M G B,k L M M,k F T D,k I D Q,k I D S,k D K Q,k M F O]),
  ([P E F G,N B L O,N D L O,P D G J,N K O S,N J O S,N B D G,N L O Q,N I K Q,N E I K,N E I J,N I J M,P F G I],[k A A I,k A A K,k A A O,k A A Q,k L S L,k E R T,k K B R,k F F R,k F B S,k G F K,k I Q R,k J O J,k D R S,k E A J,k K G F,k B M R,k E F M,k F F A,k A J Q,k L F K,k L L K,k I Q D,k J I I,k F A Q]), ([P B F G,N E F G,N J O S,N L O Q,N B L O,P F G J],[k A A G,k I Q Q,k I Q D,k E M D,k L F L]),
  ([N G J O,P D E F,N D L O,N J O S,N B D F,P D F J,N L O Q,N B F G,P D E G,N J O Q],[k A A B,k A A G,k A A M,k A A Q,k L S L,k E R B,k J M Q,k L F L,k G G R,k B F A,k E E L,k F G L,k E R S,k J O A,k J I D,k D T B,k E M T,k K T J,k J F T]), ([P O S T,N D L O,N F L O,P D E G,N K O S,N B D F,P D F J,N L O Q,N G J M,N B D G,N I K Q,N E I K,N E I J,N I J M,P F G I,P I J O,N I L T,P A B L,P L O S],[k A A G,k A A I,k A A Q,k E A D,k L L F,k F R J,k L I K,k J O G,k M G E,k A L G,k E L M,k M G F,k M G G,k J G E,k E Q R,k E R D,k J I I,k L L L])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P K Q R,N K O S,P F G I,N F I K,N I J M,N G K M,N F L O,P D E G,P D F J,N L O Q,N G J M,N B D G,P L O S,P E G I,P I K O],[k A A A,k A A B,k A A G,k A A I,k A A O,k M F L,k E A G,k A M L,k B J R,k B T R,k D I I,k F D K,k F F R,k F I L,k A M Q,k G I E,k A R E,k D I G,k G G M,k G G O,k G J D,k E D I,k F L G,k L J S,k L K J,k B G E,k M G D,k A B G,k F O G,k J G D,k J G J,k J M Q,k M G I,k F G E,k F I O,k F K B,k L M M,k J I D,k J I L,k E R R,k M G B,k E A K,k K S E,k G D Q,k F O A,k D T A,k E L Q,k J F M]), ([N K Q R,P D G J,N L O Q,P L O S,P E G I,N G J M,P D E G],[k A A A,k A A B,k A A I,k M F L,k F F R,k L I I,k D F F,k F G O,k D F E,k G G R,k E D E,k E R D,k I K L,k J O G,k F O G]),
  ([P J M Q,P D E G,N L O Q,P L O S,P E G I,P F G I,P I K O,N G K M,N F L O,N B D G,N F I M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k M F L,k A M L,k G G L,k E J O,k F E Q,k K Q R,k B T R,k F D K,k F F R,k L I J,k G I E,k B O L,k G S M,k G G M,k G G O,k B T Q,k B F G,k D Q A,k M G A,k B O D,k B F F,k E I S,k E A D,k F L G,k M G K,k D T K,k L K J,k M G J,k D B S,k G A B,k L J Q,k L L G,k D A E,k F E E,k F G L,k D A G,k F S G,k G G R,k B E L,k E D E,k E R A,k E R Q,k I K L,k K O G,k F O G,k D M K,k J O G,k G J M,k E R D,k E L M,k G D Q,k M G B,k L L R,k L L T,k F O L,k J T R]), ([N K Q R,N D L O,N L O Q,N F G J,N E F G,N F L O,N G I K],[k A A A,k A A I,k A A O,k A A Q,k L S L,k M F L,k E L L,k F F O,k F D K,k L I I,k F J R,k K Q I,k K Q O,k D F F,k D B G,k L I L,k F K F,k B Q O,k E I S,k B O M,k F L G,k E L Q,k D S Q,k G J O,k J O A,k B S T,k E M D]),
  ([P D F G,N E F G,P I K O,P Q R T,N I L T,N D L S,P F G O,N D L O,P F G K,N L O Q],[k A A G,k J T F,k J G S,k J O A,k E M D,k L F S,k L G S,k L L G]), ([N D L O,P M R S,N L O Q,P Q R T,P D E G,N F G J,N F L O,N G I K,N G O Q,P F J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k E B J,k E J O,k E O K,k F F G,k D D O,k F D K,k F F R,k F F K,k F A Q,k F J R,k D D M,k B K E,k G G R,k L I L,k B D R,k B O O,k E K D,k E Q A,k F A E,k D S G,k B O M,k F G B,k F M E,k F R O,k G G M,k G G O,k J G D,k J G J,k K Q Q,k L J O,k K B T,k D M D,k G F K,k D O J,k E L Q,k E M A,k M G M,k L M L,k F O L,k F T O,k M G O,k L B M,k D S Q,k F L G,k F L O,k F L S,k E I S,k E J E,k J A M,k L A T,k E R Q,k L M M,k J I T,k L D A,k E A J,k L F J]),
  ([P B E F,P Q R T,N G I K,P D F I,N L O Q,N F L O,P L O S,P D L O,P A B E],[k A A I,k A A M,k A A O,k A A Q,k E O K,k F D K,k F F K,k F J R,k I D M,k F O Q,k L I L,k F T D,k E M J,k G J S,k K Q O,k L M M,k F F O]), ([P D E G,P L O S,N G I K,N L O Q],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M F S,k D D O,k F F R,k F J L,k F F K,k F J R,k E F L,k D D M,k K Q S,k L I L,k B O O,k E F R,k E K D,k E Q A,k F A E,k B O M,k F G B,k I K D,k A M G,k F M E,k F R O,k G G M,k K Q I,k K Q Q,k B Q Q,k M G L,k D A K,k D F R,k F E J,k F G S,k F K J,k K Q M,k L K D,k F K L,k B L I,k B R G,k G G R,k E R D,k K Q J,k M G Q,k F O G,k A G I,k I K L,k I K R,k I L A,k D T D,k D L A,k E E G,k E F J,k M G R,k K Q K,k E B K,k G F K,k D M D,k K B T,k K I F,k G I I,k G J G,k D J F,k L M M,k F I R,k F F O,k G I J]),
  ([P E F G,P K Q S,P I K Q,N A D E,P E G J,N I K M,N B F G,N E O Q,P G J Q,P E G I],[k K J A,k B A S,k D L G,k E E D,k G M T,k K D A,k E E Q,k G I J,k G T K]), ([N O S T,N K O S,N D E G,N I K M,N B F G,N E O Q,N B D L,P D E L,N G I K,N J K Q,P Q R T,P L O S,P O Q T],[k A A B,k A A K,k F K B,k E I F,k L M M,k D J F,k D S B,k D F F,k F F O,k F G O,k F K E,k D F E,k I L D,k K B B,k K E O,k E G I,k A M E,k F S A,k A G L,k M G T,k A L F,k D M A,k D S Q,k G G F,k K M K]),
  ([N K O S,P Q R T,N L O Q,P D L O,N G I K,P L O S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k M F L,k F F M,k M G S,k D R F,k E G S,k F F R,k F J K,k F J L,k L I I,k F J R,k F O G,k D S B,k L I L,k A I I,k B O O,k E F R,k F A E,k E A M,k B O M,k F G B,k I K D,k I K R,k A O R,k G J J,k M I A,k F T D,k G J G,k A D I,k A D R,k I D T,k K I I,k K I L,k K I O,k D L R,k D M G,k I L D,k G I E,k B R G,k F G O,k F G S,k G M F,k L I J,k D O E,k E D I,k I T J,k M G D,k G K M,k K Q Q,k M G A]), ([N F L O,N D F I,N B D L,P I M Q,N L O Q],[k E F L,k K Q Q,k A G I,k D T F]),
  ([P F I K,P D E F,P K O S,P E G J,P L O S,N L O Q,N B D L,P I M Q,P I K O],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A Q,k G J S,k E G S,k F J R,k M I D,k A I I,k L I L,k G G F,k E A M,k K B B,k F S T,k B R J,k F G L,k F G S,k G M B,k L I J,k D O E]), ([N E F G,P K O S,N B D L,P E G J,P L O S,N L O Q,P I M Q,P I K O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k D B S,k B D S,k D D O,k E G S,k F D K,k D R M,k F J R,k D B R,k G O J,k D D M,k A I I,k M I E,k L I L,k M G S,k E E Q,k E M J,k A L D,k A G A,k G F R,k G F T,k D S Q,k D S S,k L J Q,k K L K,k K O M,k F G L,k E G O,k I L D,k A K L]),
  ([P K O S,N B D L,P L O S,P I K O,N L O Q,P E G J,P E G I,P F G I,P D E L,P I M Q],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A Q,k M I F,k F F R,k F J R,k B A S,k G M L,k I K R,k L I L,k G M S,k L J Q,k E E Q,k F G L,k G M O,k D L G,k E E D,k E E E,k K D A,k K I I,k G I I,k F S A,k G T K]), ([N F I K,N B F G,N A D E,N D E I,P G M Q,N I K Q,N I K M],[k E E S,k K O G,k G T K,k D L I])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P D L O,P L O S,N L O Q,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M G S,k F F G,k E G S,k F F R,k L I I,k F F K,k F J R,k F O G,k D S A,k D S B,k D S E,k L I L,k A I I,k B O O,k E F R,k F A E,k E A M,k F G B,k I K D,k I K R,k M I G,k M I B,k F J A,k F K D,k F K J,k K I J,k G M F,k L I J,k F S A,k G J G,k K G G,k F K B,k I K O,k E D I,k G I E,k K B D,k M I I,k I K T,k E E M,k G M R,k K M O,k D M B,k G G F]), ([N K O S,P F I J,P D I L,P Q R T,N I J M,N J K Q,P L O S,N D L O,P D G J,P M R S,P J M R],[k A A A,k M F L,k L L K,k J I I,k J I L,k K M O,k F G O,k E A K,k L M M,k I E J,k G A L]),
  ([P F I K,N D L O,N L O Q,P I M Q,P D E F,P E G J,P I K O,P Q R T,P L O S,P D G J,P M R S,N E L O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k G F Q,k J I A,k K I L,k E L B,k L I I,k F J R,k D S J,k L I L,k G I E,k J G J,k D Q B,k K D A,k A E D,k F G S,k K I M,k L I J,k D S K,k E I Q,k E R T,k M I K,k G R D,k L A T,k E S T,k F G L,k I T F,k K B B,k F L R,k F T L,k D T F,k K Q Q]), ([P K O S,P D F J,P B D L,P Q R T,N F J Q,P D E F,N I L S,N I L T,P I K O],[k A A A,k A A B,k A A M,k M F L,k D B S,k L L G,k B T R,k L J Q,k D I B,k D A E,k F E E,k L K A,k D A G,k G G A,k E O D,k E O E,k L L R,k L L T,k F O L,k J T K]),
  ([P L O S,N L O Q,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M G S,k M I J,k F F G,k F D K,k L I I,k F F K,k F J R,k A F G,k D S B,k D S E,k E B J,k B T R,k L I L,k A F O,k B O O,k J M S,k F G B,k B G I,k D S O,k A O S,k K I I,k K I J,k K I L,k E A E,k B T K,k F B S,k F J A,k D S J,k F J D,k G I E,k J G J,k K B S,k K D A,k D R M,k F G S,k M I L,k K I M,k L I J,k B K I,k E I S,k E M J,k D S K,k E R T,k B K A,k F L G,k G F R,k G F S,k D T K,k J O D,k M I M,k L L K,k J G L,k J I D,k J I L,k E T A,k E M T,k E A K,k J B J,k L K J,k L M M,k J F T,k F M Q,k E O O,k L L F,k J L J,k K T K,k D T S]), ([P B D O,N B D F,P G J K,P K R S,N G J M,P G M R,P E G M,P B G I,N A D E,P D E F,P F K Q,P I K Q,P E I K,P O S T],[k A A M,k M F L,k A A L,k F O O,k F O M,k J Q Q,k J R D,k K J I,k G T L,k K A J,k D L Q,k I J L]),
  ([P E I K,P A E I,P I K O,P I K Q,P D E I],[k A A G,k A A M,k I F A,k J R D,k A A L,k F T E]), ([N E G J,N D F G,P G M R,N I K R,P E G I,P I K Q,P D F L,N L O Q,P F G J,P D G J,N G J M,N J Q R],[k A A G,k A A I,k M F L,k D O R,k E D E,k E R D,k F F R,k F J K,k J O G,k K Q J,k I E D,k F L Q,k A E A,k D S S,k I I Q,k F T E,k K R M,k J R I]),
  ([P D E I,P E I K,P I K O,P I K Q,N I J M],[k A A A,k A A B,k M I R,k G I E,k D Q A]), ([P D E F,P G J K,N G J M,P B G I,P G M R,P I K Q,P O S T,N L O Q,P I K O,N I J M,N I K R,N L O R,P E G I,P D G J,N J Q R,P F J K,P F G I],[k A A A,k A A B,k A A I,k A A K,k A A O,k L S L,k M F L,k D B T,k D A A,k I T A,k I T I,k F F R,k B T K,k F J J,k G F K,k E L M,k G J M,k M I S,k G G R,k K B B,k D S E,k K I J,k K J R,k A O T,k M I T,k A O S,k A L I,k E I Q,k E J F,k K Q M,k B K L,k F L Q,k F R L,k G T L,k M I Q,k D L Q,k A I M,k I L D]),
  ([N L O Q,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M I O,k F F R,k L I F,k L I I,k A A J,k F F K,k F J R,k F J M,k L M E,k D I Q,k L I L,k D F F,k F E G,k F F O,k F G O,k E F R,k E K D,k E Q A,k F A E,k F F J,k D F E,k F K F,k F M E,k L M D,k L J J,k F F A,k F J D,k F K L,k L E I,k L I S,k E A D,k M J A,k D R M,k D R S,k G M O,k K J Q,k E E D,k M I T,k I I O]), ([N G J M,P K R S,P L S T,P B G I,N D E I,P E G M,N A L O,N D L O,N J K Q,P I K Q,N E L O,N B F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k D A B,k E E D,k B O B,k A F K,k D S G,k D S I,k D S J,k D B O,k D E S,k A A L,k F G S,k F J R,k K B D,k K E S,k D F I,k D G J,k F G L,k K E T,k K F A,k G M O,k E A K,k F F B,k D R M,k A L I,k G G J,k E I Q,k E I S,k L B O,k K Q E,k L A T,k J J L,k K F M,k J G A,k L L K,k I F D,k I F Q,k F G D,k G T L,k K J J,k D L Q,k I J L,k I L D,k J T M,k F O L]),
  ([P D E F,P G J M,N D L O,P I J Q,P K M R,P M R S,P E I J,P L S T,P F J K],[k A A A,k A A B,k A A D,k A A M,k G G A,k K B D,k B D R,k B B L,k G G J,k K Q E,k L B L,k J G A,k K B L]), ([N D E I,P I K Q,N G I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M J B,k D A A,k D S G,k D S I,k D S J,k D B O,k A A L,k F J R,k B D R,k G Q D,k K A R,k K I B,k G Q E,k B T R,k G A S,k G M I,k G Q F,k D G J,k D F S,k B E F,k G Q B,k D S M,k K E S,k K F A,k D E R,k D F A,k F E E,k F G L,k E F R,k F A E,k F F J,k F K D,k F K F,k I I O,k L O G,k M J D,k K E Q,k D F L,k F K L,k M J E,k D R M,k D R O,k G M O,k K E I,k D L G,k E E Q,k G T K,k F S D,k I F S,k K L D,k D S L]),
  ([P E G J,P M R S,P D E I,N F K M,N F G J,P E I L,P L O Q,P G J M,N E I K,P E J K],[k A A A,k A A G,k A A M,k A A O,k M F L,k A O J,k G O R,k K D A,k B E G,k E S F,k A A L,k F E O,k D F Q,k B T R,k G A S,k G J E,k G M I,k D G J,k F B D,k G S M,k K E Q,k J I O,k K E R,k D F I,k F K J,k L O G,k G I M,k L K G,k L K K,k E F K,k F B G,k K G M,k A O M,k I F R,k A O L,k I F F,k I J T,k D L G,k E E F,k I B K,k K K M,k J G O]), ([N B F G,N I O Q,P J R S,N M Q S,N A L O,P B F I,N G M R,N F G J],[k E E J,k D L G,k E E F,k I F L,k L G B,k K O M])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N I L S,P D E G,N A L O,P D I L,N F G J,P E F J,P G K L,N F I K,N D L O,N F K M,P I K Q,P M R S,N E I K,N J K O,N G I O,P G J M,P I J O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L S L,k M F L,k F A R,k D A A,k L K J,k D S I,k D B O,k D E T,k F J S,k F E O,k G G R,k L K D,k A O G,k B O T,k D F F,k L K K,k D G J,k E R D,k M J B,k F K F,k L D S,k L D T,k G F I,k G J E,k F E J,k K B Q,k K B T,k K E K,k A M S,k G G T,k J G F,k I Q M,k J I O,k L K E,k L K F,k L K G,k A M R,k J G O,k F B I,k F K I,k B S O,k E F K,k F M G,k K K K,k A J T,k F E L,k M J I,k I J T,k F M T,k I F F,k L L G,k J M D,k L F Q,k E A F]), ([P M R S,P E I L,P G J M,P D E I,P L O Q,P E G I,N F G J,P E F J,N F I K,N F K M,P I K Q,N E I K,N J K O,P I J O,P E J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k A O J,k F A R,k M J G,k F J S,k A O I,k B R E,k D S B,k G A S,k G M I,k L O A,k B R D,k J G D,k G I K,k M J J,k G G M,k G I M,k L D Q,k L O G,k F K J]),
  ([P F J K,N F G J,P G J M,P E F J,N F I K,P I K Q,P E F K,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k B D E,k K A Q,k M J B,k M J F,k G O A,k K B I,k D B O,k A A L,k F J R,k F K Q,k B T R,k D J D,k G M I,k G Q F,k D G J,k G I L,k J G J,k K E J,k K E L,k M J K,k F K L,k D F M,k D F R,k L E J,k K E Q,k D S B,k G G M,k J G D,k L K K,k L D S]), ([N I L S,P F M R,P E F M,N G I K,N F J K,P G J M,P J M Q,P I K Q],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M J F,k D A A,k L K J,k F E E,k A A L,k B M R,k B R J,k D Q R,k F E D,k K L L,k L K D,k F E G,k D J D,k G A S,k G M I,k G Q F,k G S B,k L K K,k A E L,k D F S,k B M Q,k K E O,k K G L,k L D R,k K K F,k K D K,k D S B,k A O M,k I G L,k J G D,k A O O,k F A E,k D O Q,k E D B,k K J K,k I F G,k L K S,k L L D,k E B E,k G A A,k L G Q,k J K Q,k K G B,k I F E,k I M I,k E A A,k F O L,k J T Q]),
  ([P F M R,P E F M,N G I K,N F J K,P G J M,P J M Q,P I K Q],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M J M,k F E E,k A A L,k B M R,k B R J,k D Q R,k F E D,k K L L,k D J D,k G Q F,k G S B,k L D F,k A E L,k B M Q,k D S M,k K E O,k B Q K,k G A E,k K D K,k K D Q,k D S B,k B Q J,k F A E,k A O A,k G I M,k G G M,k F M J,k L O G,k K F R,k E A A,k L L B,k G L I]), ([N Q R T,P G L S,N G L O,P D F M,P E F M,N E G I,P I K M,P K M T],[k A A D,k A A G,k A A M,k A A O,k M F L,k L L B,k F E S,k F K R,k K F R,k D G K,k G L I,k B M O,k E A A,k J E A,k F M J]),
  ([P I L S,P J K O,P G I L,P D F M,P E F M,P K M T,N G I K,P D E G],[k A A D,k A A G,k A A M,k A A Q,k M F L,k B Q K,k M J B,k G G M,k A A L,k B Q J,k E Q A,k G S B,k M J Q,k L O G,k G A O,k G L F,k I A T,k D M R,k E B E,k F S S,k J E B]), ([N D E F,P G J M,N G I K,P I K Q],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M J B,k M J F,k A F B,k D R M,k D R Q,k D R R,k D R S,k D B O,k A A L,k B R J,k F J R,k A L J,k G M I,k G Q F,k G M O,k D G J,k J I A,k K E L,k M J L,k B L I,k F E B,k F E D,k F E E,k F E J,k K E O,k L D F,k M J O,k D S B,k D T S,k F F A,k M J R,k L K G,k L K K,k E Q A,k L D S,k J G D]),
  ([P B E F,P E F M,P M R S,P L S T,P K M R,N B D K,N D L M],[k M F L,k I L M,k I L S,k K A F,k F O L]), ([P E F M,N G K M,N I O Q,N K Q R,P D E F,P G K L,N A L O,P B E I,P E G I,N E F J,P M R S,P L S T,P K M R,P G J Q,P I K O,P I K Q,N D L O,N I K M],[k A A A,k A A B,k A A I,k A A K,k A A M,k M F L,k D G M,k J G B,k D B A,k J B L,k G E L,k D G K,k D D J,k I G F,k J M O,k D S G,k K Q T,k B A L,k I F I,k A D G,k B B E,k M J T,k D M E,k D K S,k E B K,k G T S,k G F L,k E D F,k F B I,k J G F]),
  ([N B E F,P M R S,N I L S,P D E F,P G K L,P F G I,N D L O,N I K M,P G J M,P K M R,N E L O,P I K O,P L S T,N E F M,P B E I,N F L M],[k A A M,k E B T,k A I S,k A J A,k I L T,k G F Q,k B K G,k K L K,k E B R,k E B K,k J G A,k G F K,k G F L,k K T O,k F B I,k L F B]), ([P E F G,P F M Q,P F G I,N A L O,N I L S,P M R S,P D E G,P B E F,N B L O,P D E F],[k A A G,k A A K,k A A M,k M F L,k A L E,k G D Q,k I I R,k I O O,k A A J,k A A L,k F K T,k L F F,k I F F,k L F G,k L K K,k B J M,k J M B,k B J K,k D T S]),
  ([P B D F,N F O Q,P I K O,P D G I,N I K M,N G M R,N A L O,P F G M,P D E G,N F K M,P F K L],[k A A G,k A A I,k A A M,k A A O,k M F L,k D B A,k A A L,k F L O,k I F D,k G S Q,k J A Q,k E R M,k E R Q,k K M A,k J J K,k F L G,k E A J,k E I S,k I A B,k I G O]), ([N B D F,N F G J,P M R S,P L S T,N E G J,P B E F,N I K M,N A L O,P I K O,N D L O,P F G Q,P F G M,P K M R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A Q,k M F L,k D S Q,k D B D,k B I S,k G S I,k B G M,k A A J,k D E J,k J B Q,k J G T,k J M K,k D T D,k L M G,k B R M,k I G F,k B S K,k I F I,k J I A,k E R O,k B R D,k E R J,k E M J,k G T R,k D L A,k I K M,k I L O,k F O L,k K A F]),
  ([N F I K,P B D F,P D G I,N I K M,N G M R,N A L O,P F G M,P D E G,P I K O,P F K L,N I L S],[k A A G,k A A M,k M F L,k B K I,k E I S,k A A L,k B K G,k F L K,k M K E,k L A G]), ([N F K M,P D G M,N F L O,P L S T,P D E G,P I K O,P D G I,N I K M,N G M R,N A L O,P F G M,P B D F,P F K L],[k A A G,k A A M,k M F L,k D B A,k M K E,k A A L,k F L O,k G S Q,k L B O,k J A Q,k F L R,k E R M,k J D L])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P B D F,N G M R,P G K L,N F L O,P L S T,P K M R,P M R S,P I K O,P D G I,N I K M,P D E G,N A L O,P F G M,P F K L,N G K M,N I L S],[k A A M,k M F L,k M K G,k I G O,k I A B,k E A G,k E A J,k M K I,k L B L,k F L R,k I T D,k J D K,k E R J]), ([N G I L,P K M R,N A L O,P L S T,P B E I,N E G J,P E G I,N D L O,P I K O,P G J Q,N I K M,P G J M,P B E F,P G K L,N F L O,P D G I,N G K M,N I L S,N E F G],[k A A A,k A A G,k A A I,k A A K,k A A M,k L S L,k D B A,k B S G,k B T R,k L F I,k L D G,k D S B,k A A J,k D D J,k E L R,k E M D,k L K B,k B M G,k B J D,k D F L,k F K L,k L F F,k E L T,k M K J,k D T Q,k M K F,k K L K,k K Q B,k J I A,k I I Q,k D L A,k G T M,k F S L,k I G B,k L B L,k D T M]),
  ([P F G J,P D F K,P B E I,N B D F,P E G I,N A L O,N E G J,N D L O,P I K O,P G J Q,N I K M,P G J M],[k A A M,k K L K,k K Q B,k J I A,k I G B,k I I Q,k G T M,k D L A]), ([N F G J,N B D F,N I K M,P M R S,N A L O,N E F G,P L S T,N I O Q,N E G J,P B E F,N D L O,P I K O,P K M R,P F I L,N K Q R,P F G K,P K R S],[k A A D,k M F L,k D S Q,k B G M,k G J O,k J G S,k D T D,k B S T,k J I A,k E M D,k E M J,k J L R,k M K F,k I K J,k I F F,k E L T,k F O L,k E A M,k L F R,k K A A]),
  ([N B D F,P B E I,P L S T,P D F L,N E G J,P K M R,P E G I,N D L O,P I K O,N A L O,P G J Q,N I K M,P G J M,N E F G,N I O Q,P B E F,P F I L,N K Q R,P F G K],[k A A K,k A A O,k A A Q,k L S L,k D S B,k B R J,k J G D,k L D R,k L D S,k D F F,k D F R,k F K F,k F K L,k M K M,k K L K,k M K L,k J I A,k D T M,k I I Q,k L B L,k D L A,k F S L,k G T M]), ([N I K M,P E G I,P I K Q,N I L S,P G J M,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k B O O,k E K D,k F A E,k F F I,k F F J,k M J B,k M J F,k M J S,k D A A,k D A R,k L K J,k L I F,k D B O,k A A L,k B R J,k B O M,k L K D,k B Q F,k D F T,k G A S,k G F I,k G M I,k G Q F,k G R O,k L K K,k B R E,k J G J,k B M G,k B R D,k E D J,k K D A,k D S B,k E R D,k J G D,k L D R,k L D S,k F E G,k F K D,k D F O,k B L G,k G G A,k L O G,k F K L,k B L F,k M K A,k E O O,k M K B,k M K D,k E L Q,k E L R,k M K K,k B I D,k F M E,k I T B,k E A G,k M K O,k F L G,k F L O,k F L R,k I F D,k E I S,k L B L,k L B O,k L B A,k J A Q,k J J J,k E R Q,k L F T,k J J K,k E A J]),
  ([P F G J,P B D F,P I K M,P D E I,N J O R,N F L O,N I L S,P G J M,P F J K],[k A A B,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k K M L,k B I K,k B R J,k F J R,k D F L,k K L I,k D G J,k F K L,k F L G,k K M M,k K M R,k L K G,k A L K,k E R G,k K A M,k I S D,k D S B]), ([P B D F,P I K M,N I L S,P G J M,N D L O,P E G I,P D E I,N J O R,N F L O,P D E F,N A I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k A E T,k A E O,k A A L,k F J R,k A A T,k I B S,k I B B,k L K K,k D B I,k D G J,k L I L,k A B J,k E J L,k E J G,k D A A,k K M R,k G A S,k F T K,k M K R,k L K D,k I F D,k I F M,k B B E,k D S B,k J F A,k L D S,k L D T,k D F O,k F K L,k L K G,k E F K,k E R G,k K M E,k I S D,k F L G]),
  ([N F G J,P I K M,N D L O,N K Q R,P D E F,P G K L,N I L S,N A L O,P G J M,P E G I,N B D F],[k A A G,k A A M,k A A O,k A A Q,k L S L,k M F L,k D S Q,k A A L,k F J R,k A L D,k L K K,k D G J,k J G D,k J I O,k L D S,k L D T,k D F R,k F K L,k L K G,k B S Q,k E K L,k F B G,k B S T,k A Q L,k G F L,k J I E,k E B K,k E M D,k E O G,k J L R,k I J R,k I F F]), ([P D E G,N B D F,P E G K,N D L O,N K M R,N A L O,P D F I,P D E F,P F G J,N I O Q,N J Q R,P D G K,P G J K],[k A A B,k A A M,k A A O,k A A Q,k A M S,k G G R,k F J R,k E R D,k D G J,k K O K,k K Q B,k J G O,k I G A,k J G A,k E D S,k E O G,k J I E,k I B M,k I J I,k D L A]),
  ([P E G I,N I L S,P G J M,P I K Q,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M J F,k M J S,k M K Q,k D A A,k L K J,k D B O,k A A L,k B R J,k F J R,k L K D,k G A S,k G M I,k G R O,k L K K,k B R E,k D G J,k D F S,k B R D,k I G T,k J I O,k K M R,k L K E,k M K S,k D T E,k M K T,k B I O,k G E S,k K L I,k K L L,k K M L,k K M M,k A F R,k G G A,k D F L,k F K I,k E A G,k E O E,k F K L,k L K G,k B S Q,k E R G,k B S T,k M L A,k D S B,k K A M,k G F S,k J F S,k L L G,k K O K,k K O R,k B S D,k E G I,k E O G,k F I E,k I K B,k J G A,k I F F,k K T M,k J L T,k D T L]), ([P F G J,P D F I,N E G K,P I K M,N M O S,N J O R,N F L O,P G J Q,N I O Q,P G J M],[k A A Q,k L S L,k K O K,k K M L,k B R J,k F J Q,k D F L,k F K I,k B I O,k F K L,k G K D,k K M M,k L K L,k E R G]),
  ([P D G K,N B D I,N D I K,N K Q R,N E F M,N F G O,P F J K,P J M Q,P E F G,P B E F,P G K O,N A L O],[k A A G,k A A M,k A T K,k I G E,k A A L,k G T E,k G L S,k K O B,k K O D,k E T A,k B D G,k I J S,k D L E]), ([P F I O,P D F K,N A L O,P L S T,N G K M,N D I K,N K Q R,N E F M,P J M Q,P E F G,P G K O,N F I K,N D L O,P D E F,N G L O,P D F I,P I K O],[k A A A,k A A G,k A A M,k A A Q,k M F L,k B K J,k J F R,k J F S,k A R Q,k J D S,k B J R,k A A L,k J G A,k E B O,k A R O,k B B M,k E O J,k I F F,k E M T,k M L E,k D M T,k E A G,k F S S,k I F E,k L G Q,k J K L]),
  ([N D G I,P D F J,N G I K,P D E F],[k A A D,k A A Q,k I S K,k I R S,k E M T]), ([N F J K,N A D G,N D G J,N E F M,N D L O,P D E J,N D I J,N B D I],[k A A M,k A A Q,k F E E,k E M T,k J G L,k I J A,k E D O,k D K T,k I A K])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N G K M,N E F M,N K Q R,P J M Q,P E F G,N G I K,N E G I,N D G J,P D E F,N B D F,N I L S,N F G M],[k A A B,k A A D,k A A G,k A A K,k A A M,k M F L,k B O L,k M J B,k B E D,k E Q A,k E Q B,k K A O,k E Q I,k B J F,k A S I,k A A L,k B I G,k E R F,k E R I,k E R J,k B G S,k D T M,k G A S,k G M I,k G S B,k L K K,k D T F,k L K S,k J F R,k J I O,k E Q K,k M L F,k K O Q,k B D G,k D T K,k D S K,k M L G,k A T D,k F M E,k I G D,k A T B,k E A G,k I F F,k M L I,k G G A,k M L E,k E B Q]), ([N B E F,N E F J,N I O Q,N D L O,P D E F,P J M Q,N F I J],[k E B Q,k E B M,k K O Q,k J F S]),
  ([N F I O,P B E F,P E F G,N D G K,P G I O,P G I L,N G I K,P D E F,N K Q R,N E F M,N B D F,P F J K,N I O Q,P J M Q],[k A A G,k M F L,k M J B,k F D T,k K O O,k K O Q,k G A S,k E T A,k B D G,k D T K,k I S K,k F M E,k I G D,k I J Q,k G T E,k D L E]), ([P D G I,N B D I,N D I K,N K Q R,N E F M,N F G O,P F J K,P J M Q,P E F G,P B E F,N A L O,P G I O],[k A A G,k A A M,k A G Q,k E A O,k A T D,k I G D,k A A L,k B O S,k G T E,k G L S,k M L E,k K O B,k K O D,k E T A,k B D G,k I J Q,k D L E]),
  ([P F J K,P J M Q,N B D F,N G I K,N K Q R,N E F M,P E F G,N D G K,P D E F,N I O Q,N E G I],[k A A D,k A A G,k A A I,k A A M,k M F L,k M J B,k A S M,k I S O,k I S Q,k E Q K,k K A K,k E Q G,k A A L,k B G S,k B G M,k G A S,k G M I,k G S B,k D T E,k J F R,k M L K,k M L L,k A R Q,k I G A,k J D S,k A R O,k I F F,k M L M,k E A A,k I S K,k F M J,k D M O,k L G Q,k K O D]), ([N M R S,N B D F,P D E F,N G I K,N K Q R,P E F G,N E G I,N I L S,N F G M,P G J M],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k E O Q,k E O R,k A A J,k A A L,k F J R,k F F A,k F K L,k L K B,k D J D,k G A S,k G M I,k L K K,k D G J,k D F R,k D F L,k B M Q,k E Q K,k J I J,k J I M,k J G B,k M L J,k J I K,k M L O,k D T J,k A L M,k M L G,k A T D,k I G D,k A T B,k M L I,k I F F]),
  ([P D G I,N D G K,N K M R,N E F J,N D L O,N D I K,P D E F,N B D F,N A L O,N F G O,P G I O],[k A A G,k A A M,k A A O,k A A Q,k M F L,k D S T,k A T D,k I G D,k A A L,k F J R,k F M F,k A D K,k G L S,k D G J,k K O E,k D M Q,k E O G,k A L T,k I J M,k J G O,k D K S,k E D S,k I B O]), ([N B D F,N E G I,N G I K,P D E F,N I L S,N K Q R,P G J M,P G M O,P G J Q],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k B E D,k E Q A,k M J B,k E O R,k A A J,k A A L,k F J R,k L K B,k G A S,k G M I,k G R O,k G S B,k L K K,k D G J,k E Q K,k J I O,k K M R,k L K E,k D T E,k M L D,k D S Q,k J G Q,k J G T,k E L K,k J F R,k M L Q,k L K G,k E R G,k F E B,k J I K,k G G A,k M L R,k I S I,k E O G,k K L S,k K O E,k G F M,k L G Q]),
  ([P D F G,N D G I,N G I K,N K Q R,N I L S,P I K M,N E F M,P B D F],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k A F B,k A A L,k F J R,k F L B,k F L E,k I R S,k I S I,k G A S,k G S B,k D G J,k L A E,k E M T,k I F D,k K L S,k K L Q,k B D J,k E O G,k E S T,k D S L,k L K G,k I S J,k J J F,k F K L,k D S K,k K K Q]), ([N D G I,N E G K,N I L S,P I K M,N G I K,N K Q R,P D E G,N F G J,P G I O,N E F M,P B D F],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k D M S,k E A B,k M J B,k B O R,k M L T,k E K A,k A A L,k F J R,k A B A,k A Q E,k E I G,k L K D,k G A S,k G R O,k D G J,k B I J,k I F E,k I F O,k I G L,k K M R,k G Q T,k I A Q,k J K E,k J K S,k E B E,k B E T,k J K Q,k D S O,k E T A,k A O B,k I S E,k D S K,k K G D,k D F O,k F K L,k L K G,k E B I,k E G K,k I B R,k K M M]),
  ([N I L S,P G J M,N G I K,P I K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M J F,k M J S,k M L B,k D A A,k L K J,k A A J,k A A L,k D E J,k F J R,k A M M,k B D S,k B E D,k D O Q,k E O R,k E Q A,k E Q G,k L K D,k D J D,k G A S,k G R O,k L K K,k D G J,k D G K,k E R J,k L K B,k E R D,k F K G,k E Q K,k I G T,k K M R,k B S K,k A E R,k A E O,k M L S,k A A T,k A E S,k I B B,k I E L,k I F D,k A B J,k E J G,k E J Q,k F Q R,k M K R,k I G K,k A J L,k M M A,k A T D,k F M E,k I G D,k J D J,k A R D,k A T B,k A T J,k A G R,k A D E,k F L R,k E I G,k A R M,k I F I,k E B E,k L B O,k J J G,k J J Q,k J J S,k E Q O,k E T A,k E B I,k D E G,k I S E,k L K G,k L A L,k D M I,k F K L,k K J L]), ([P F I L,N K Q R,P I L S,P L O Q,P D G I,P G K L,P G J K,P B D F],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k B K S,k A A L,k F J R,k B K R,k G Q F,k G R O,k D G J,k F L R,k D S M,k A M E,k K B B,k K D J,k D S B,k D S L,k I T D,k J D G,k E R J,k B G F,k J D K,k E T M,k L O G,k G A K,k G L F,k I A B,k L D I,k E A G]),
  ([N K Q R,P B D F,P I L S,P D G I,P G K L,P L O Q,P G J K,N E F M],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M M D,k A A L,k D E J,k F J R,k E E T,k E J B,k D J D,k G A S,k G Q F,k D G J,k A G A,k F L K,k I A D,k F K G,k I F D,k D S M,k K M E,k F M S,k L A G,k D D K,k B D J,k A O I,k D S L,k K B J,k J J F,k D S B,k E T M,k J A F,k L O G,k E R J,k G A O,k K L T,k F A I,k L D I,k F K T,k E I J]), ([P D F I,P G K O,P I L S,P D G I,P L O Q,P D E F,P B D F,P F J K],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k A G D,k G B E,k B L G,k G R L,k A A L,k F J R,k F L I,k F L K,k I A D,k F M S,k K L T,k K M B,k B L F,k B S I,k D J D,k D G J,k L A F,k L A G,k J E D,k B I M,k E S T,k J A D,k F D R,k K M E,k J A G,k D D I,k B D K,k D S K,k M M E,k K F Q,k F K J,k L M L,k G A O,k F A I,k L D I,k F K T,k E I J]),
  ([P B D G,P F I L,P I L S,P L O Q,P G J M,P D G I],[k A A I,k A A M,k A A O,k A A Q,k M F L,k G B L,k A A L,k F J R,k I A B,k L D G,k D G K,k G A K,k D F K,k L O G,k F K J]), ([P G K O,N F I K,P L O Q,P I L S,P D G I,P G J M,P B D F,P D E F,P F J K],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k A E T,k M M F,k G R L,k A A L,k B R J,k F J R,k E I T,k E J B,k B S I,k G R O,k I S G,k D G J,k B K S,k G E A,k M M G,k M M D,k B K R,k K A M,k A G S,k D D B,k F L R,k D S B,k E B E,k G L I,k J D K,k J D O,k E A G,k E S T,k L D I,k I S E,k G G M,k G L F,k D S K,k L O G,k K F S,k F K J])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P B D F,P D G I,P D E I,P L O Q,P G J M,P I L S,P D E F,P I K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k A E T,k A A L,k B R J,k D E J,k F J R,k A A T,k D J D,k G A S,k B R E,k D G K,k A B J,k F K G,k B R D,k A E R,k I E L,k E J Q,k I G K,k M M E,k G A R,k G R I,k A E O,k I B B,k E J G,k M M I,k E R J,k L E B,k F K J,k L O G,k G I M,k K B J,k D S B,k I S D,k J A F,k A G D,k F M S]), ([N F I L,N E F G,N A D I,P A B E,P G J K],[k A A B,k A A I,k K L I,k E M L,k E B K,k G T R]),
  ([N G K O,P L S T,P D F L,P I L S,P B E I,P G J K,N E G J,P G K L,P D E F],[k A A K,k A A M,k M F L,k D S B,k E R J,k F B I,k J A F,k G F L,k B A G,k F T B,k B A F,k F O L,k I K M,k D L A,k M M K,k B K S,k G K A,k B K R,k G T M,k F S L]), ([N A D I,P F G I,P E F G,N E F J,P I L S,P B E G,P E G I],[k A A I,k M F L,k G T S,k D O G,k D K S,k F M S,k I I R]),
  ([P L S T,N B D F,P I L S,P D E F,P D F L,P G J K,P G K L,P D G I,P D E I],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k G L F,k G I M,k A A L,k F J R,k E Q G,k F A J,k F F R,k L D F,k E D K,k K B J,k D G J,k G M I,k F E E,k D S B,k M M L,k L D I,k B L G,k G G A,k J G F,k B L F,k E D F,k I I Q,k G K A,k K L T,k K M E,k E L Q,k D T M,k M M M,k F T B,k J A D,k J E K,k E O I]), ([P D G I,P G J M,N G I K,P I K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M J S,k M M B,k D B O,k A A L,k B R J,k F J R,k M M J,k B T R,k D I K,k G M I,k G Q F,k G R O,k G S B,k B R E,k D G J,k D G K,k G S M,k D I J,k D S M,k D T R,k B R D,k D B B,k G J I,k G K O,k M M O,k J I G,k L O G,k B O D,k F E S,k F K J,k B M O,k D F I,k K I T,k K R B,k J G B,k J I J,k J I M,k L D G,k D S B,k D S Q,k A S T,k B Q K,k F S O,k G G M,k G J L,k A S S,k B Q J,k A D F,k A D K,k E Q A,k E L K,k F M S,k J I O,k G F M,k K L R,k B D G,k D M O,k D M I,k M L I,k G G A,k J I D,k E B Q,k E S T,k G T E,k I J S,k D L E]),
  ([P D I L,P I L S,N D F K,P B E F,N G I K,N D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k E A B,k E K E,k J T A,k I S L,k E K F,k A A L,k D E J,k F J R,k F M S,k M J F,k B Q J,k D J D,k G S B,k D G J,k A I F,k A O G,k F M J,k F K G,k E B E,k A O A,k D D K,k J E B,k K D L,k E S T,k D S L,k I S J,k J D Q,k D S K,k K I D,k F K J,k L O G,k F T B,k G Q M,k D Q I,k E I G,k G A G,k K L S,k D M Q,k D T M,k A D L,k F L F,k D Q Q,k L B R]), ([P L S T,P I L S,N D F K,N G L O,P B E F,P G I L],[k A A B,k A A D,k A A I,k A A M,k A A O,k A A Q,k M F L,k B Q K,k G A O,k G Q M,k A A L,k D E J,k F J R,k B Q J,k D Q I,k E I G,k D J D,k D G J,k G A G,k F K G,k K L S,k D D K,k D T M,k F L F,k I A D,k L B R,k E J A]),
  ([P G J M,P I K Q,N G I K],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J S,k M M B,k M M Q,k A A L,k F J R,k E A A,k E J T,k E K F,k I R S,k I S I,k D I K,k G Q F,k G R O,k G S B,k D G J,k G S M,k B Q K,k E M T,k E O I,k D I J,k D S M,k B Q J,k G R S,k F M J,k A O A,k J D T,k K D L,k D S L,k J D Q,k D Q F,k E D T,k A E E,k A J B,k M M R,k M M S,k A O I,k L O G,k F K J,k D F I,k K G J,k K M L,k D S K,k I S J,k E S T,k J E B,k K L Q,k E B E,k F T I,k I A Q,k E L K,k G A E]), ([N D I L,P G I L,N G I K,P F G J,P J M O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A S S,k M J B,k B G O,k B O A,k E A R,k A A L,k F K M,k F J R,k A S T,k A T G,k A F K,k G R O,k G Q L,k D G J,k A Q F,k E K D,k E K G,k A M I,k K M L,k K M R,k K M K,k J B T,k E S T,k B E M,k I S E,k D S K]),
  ([N D G I,P D I L,P I L S,N G I K,N E F G,P F G K],[k A A K,k A S Q,k E A B,k A Q O,k A F D,k M M R,k A I R]), ([N J K O,N D F G,N G J M,P I L S,P F I L,N B D I,P D G J,N E F I,P I K Q,N Q R T,N J O Q],[k A A G,k A A M,k A A O,k D E R,k E S T,k F G L,k F G S,k F K D,k D D E,k G M F,k G R I,k D D B,k I J S,k I S G,k K A M,k F S F,k G K E,k E D E,k K F D,k G T D,k D L E]),
  ([P G I L,N E F G,P I L S,P I K Q,N G I K,N Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k E L L,k M J B,k M J F,k M M T,k D R M,k D B O,k F K S,k F J A,k B I F,k G A E,k G J L,k L A I,k G I E,k B R I,k E L M,k B T R,k D J D,k G F I,k G M I,k G R O,k B I D,k D Q K,k G S M,k F G R,k G F R,k M O A,k F M S,k M O B,k A G Q,k E A D,k M O D,k I Q L,k J I I,k K M O,k A I E,k E Q R,k F G K,k E B E,k B D Q,k J D O,k G G M,k F L R,k D S E,k D T D,k K F B,k J I A,k G K E,k E M J,k L L B]), ([P F I L,P J K O,N D L O,N B E G,P J M Q,P G M Q,P I Q R,P I L S,N F I J,P D F L,N E I J,P D E F],[k A A G,k A A Q,k M F L,k B K S,k G F R,k B K R,k B B K,k D O L,k F L R,k E M T,k D T D,k J I D,k F S F,k G K E,k A D B,k K F B,k K F D,k D L B,k D M I,k I A J,k J G L,k E D O]),
  ([P J K O,N B D I,N E F G,N D L O,P J M Q,P G M Q,P I Q R,P I L S,N E I J,N F L O,N B L O,N G I L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I Q L,k J I L,k K M O,k L D F,k D R M,k A A L,k D E L,k A I E,k E Q R,k G S R,k E B E,k I J B,k B T G,k J D O,k M O F,k K M A,k K M B,k E B L,k E M T,k I J A]), ([N B D I,N E F G,P I L S,P I K Q,N Q R T,N J O Q,N G J M,N D L O,P I Q R,N E I J,N F L O,N B L O,N G I L],[k A A B,k A A I,k A A K,k A A M,k A A O,k E L M,k E G A,k D R M,k F G S,k F J A,k A G M,k M O G,k E A D,k F G L,k G J M,k K L I,k G F R,k M O D])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P F I L,P D F I,N D I L],[k A R K,k A R J]), ([N E F G,N Q R T,P I L S,P I K Q,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M M T,k M O E,k D B O,k F K S,k F J A,k F K R,k D G B,k G I E,k E L M,k B T R,k D J D,k G A S,k G F I,k G M I,k G Q F,k G R O,k G S B,k D G K,k F K O,k G S M,k F G R,k D S M,k E L S,k B T G,k G Q S,k B Q G,k F G F,k M O I,k F M S,k A O I,k K D R,k K D T,k D S E,k D S K,k J A G,k J E F,k E S T,k B G D,k I G S,k K M K,k K M O,k E T G,k E Q R,k G Q Q,k I R R,k B S A,k M O J,k E M A,k K M A,k K M B,k J E J,k E J G,k D S S,k I B B]),
  ([N D I L,P J K O,P I L S,N L S T,P E F G,N G I K,P D F K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M J B,k B T T,k J A L,k J E K,k J E Q,k A A L,k E O I,k A R T,k E B E,k G S M,k L O G,k B D F,k A F L,k F E S,k J E F,k K G R,k D R S,k I R S,k I R T,k F A Q,k L D F,k A S S,k A S T]), ([P G I L,P J K O,N D L O,N G J M,P D G L,P I L S,P D F G],[k A A D,k A A Q,k M F L,k B Q K,k G J L,k B Q J,k B G O,k F M J,k F A Q,k E A D,k J I I]),
  ([P J K O,N F I L,P D E I,P E F G,N G J M,N L S T,N G I K,P I L S],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k B T T,k F D L,k F D O,k K M B,k A A L,k B R I,k D E L,k D E M,k D I T,k E F E,k E J G,k D I J,k G A S,k G F I,k G M I,k G Q F,k G S B,k G S M,k L O G,k G S R,k K M E,k I G S,k I Q L,k J I L,k D S M,k F E S,k F J A,k I B B,k G J I,k B M O,k D T M,k K I R,k M O L,k D S S,k F M S,k A I E,k E B E,k I G G,k J E B,k M O M,k L D F,k F A Q,k I B A,k I J D,k I R T,k J G R,k D L I,k E E G,k D R S,k F I B,k A B I,k J G S,k K D Q,k K G R,k F I O,k F R R,k F Q I,k I A I,k E D O,k G J A]), ([N G I L,P B F G,N D L O,P F M Q,P I L S,P D E I,P K Q R,N F J M,N G K M,N J O Q,P E F G,N D I K,P F J K,P D F G],[k A A B,k A A G,k A A I,k A A K,k A A M,k M F L,k K L F,k E G A,k F K T,k D T K,k J A K,k F M S,k A G M,k I I R,k I J T,k I K A,k E A G,k E B Q,k F B I,k D L L,k G L M,k G G A,k K B I,k D R S,k F R R,k K F T,k G T B,k J G F]),
  ([P E F J,P A B F,P B F G,P I L S,P D E I,P G I L,P F J K,N G I K],[k A A B,k K A Q,k K B I,k G G M,k F R R,k G T B]), ([N B D I,P B F G,N F J M,P E F G,P I L S,P D E I,P G I L,P F J K,N G I K,N D I K,P E J K,P D F I],[k A A G,k A A M,k M J B,k I K A,k I J S,k A G D,k A A L,k D L L,k E F G,k D T K,k G M I,k M O R,k I S K,k A L Q,k E B Q,k F S O,k J G M,k G T E,k D L E]),
  ([N F I L,N L S T,N G I K,P I K Q,P I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M M T,k E J B,k D B O,k A A L,k B R I,k B T R,k D J D,k G M I,k G Q F,k L O G,k G S M,k F G R,k D S M,k F E S,k M O K,k K M D,k M O O,k D E R,k E S T,k F E E,k F G L,k F K D,k G M O,k G M F,k E E D,k E I I,k M O Q,k M O S,k F M S,k A O I,k J A G,k K D T,k D S K]), ([N D I L,P F J K,N G I K,P D F G,P G I L,P J M O,P F I L],[k A A B,k A A G,k A A I,k A A K,k A A M,k M J B,k A S S,k B O G,k J A I,k A R J,k M O J,k J A K,k E A R,k A A L,k I T R,k F A F,k A Q T,k A Q K,k A F K,k G S B,k B G S,k M M T,k A L J,k K L Q,k K L R,k J B D,k E S T,k B D G,k I S E,k D S K]),
  ([P F J K,P G I L,P E F G,P I L S,P D E I,N F J M,N G I K,P J M O,P F I L],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k B Q K,k G M L,k M J B,k A A L,k F J R,k B Q J,k B I A,k E E A,k E I G,k F A E,k G M I,k G S B,k D G J,k B G S,k M Q A,k J I O,k F M S,k I K A,k D L L,k F Q M,k M O R,k K L Q,k B D I,k E S T,k B D G,k M O S,k D S K,k I S E]), ([P G I L,P F M O,P F I L,P I L S,N G J M,P E F G,P D E I,N F J M,N G I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k G M L,k M J B,k G I E,k A A L,k B G O,k E I G,k G M I,k G Q F,k G S B,k F A T,k D S M,k M Q B,k E M T,k F E E,k B B K,k M O M,k G F R,k A O A,k D R S,k K D K]),
  ([N F J K,N B D I,N F G M,P F I L,P I L S,N D L O,P D G J,N F I J],[k A A A,k A A M,k A A Q,k F E E,k E F E,k J I I,k J I L,k A J S,k F A Q,k F Q Q,k I J D,k D L I]), ([N L S T,P I L S,P I K Q,N G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M M T,k M O T,k D B O,k A A L,k F J R,k B O B,k B R I,k B K S,k B T R,k D I K,k D J D,k G M I,k G Q F,k L O G,k D G K,k B K R,k G S M,k D I J,k F G A,k D S M,k F E S,k F J A,k M O K,k G R J,k D D I,k G J I,k B M O,k K I R,k B I R,k M Q D,k B I E,k B Q I,k E F T,k E Q F,k B B I,k F G F,k B A S,k A M E,k G I Q,k F T J,k G M R,k A R J,k F L R,k D O O,k F M S,k D S S,k D T K,k A G M,k E A D,k M Q E,k J I D,k K I Q,k F G L,k F K D,k G J M,k G M F,k E E D,k M O Q]),
  ([N J K O,P D E F,P I L S,P L S T,P D E I,P D E J,N G I K],[k A A B,k A A M,k M F L,k E S T,k F G L,k I S J,k I T F,k J A G,k B R E,k B A G,k B R D,k B A F,k M M O,k F O L,k A G L]), ([P F J K,P I L S,P L S T,P D E I,P D E J,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k M F L,k G I M,k M J B,k A A L,k K B I,k G R O,k A L S,k M Q G,k K M B,k K M O,k B K S,k G A K,k G K A,k B K R,k I A R,k D M L,k E B E,k F S L,k J D O])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P D I L,P J K O,N D L O,N G J M,N E I L,N G L O,N F O Q,P L S T,P B F J,P E F J,N B I J,P I L S],[k A A A,k A A I,k A A Q,k M F L,k B A G,k F T B,k G D D,k B T T,k J I L,k K D S,k D E L,k B A F,k A I E,k I A M,k I J A,k E D O,k D A I,k F O L,k E B E,k I A L,k D D I,k J E B,k D K Q,k A I B,k K D B,k E A D,k D L I,k J I I,k I J D,k F A Q]), ([P B F G,N E K O,N K O R,N K L S,N B D G,P F G J,N D I J,N D I L,N G O Q,N B I L,P F G K],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k I L K,k I M O,k I I S,k F J R,k E M A,k J A G,k D G K,k I R T,k K D D,k D R S,k F B R,k K K O,k J E O,k F F A,k E A J,k L F M]),
  ([P I L S,P I K Q,N G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M J F,k M M T,k M Q F,k A A J,k D B O,k A A L,k F J R,k B O B,k B R I,k G I M,k G S I,k B T R,k D J D,k G A S,k G F I,k G M I,k G S B,k D G J,k D G K,k G S M,k F G A,k F G R,k K E A,k D D I,k K D T,k D S L,k D S K,k M Q I,k B L K,k E F E,k E J G,k E M T,k F E E,k B L J,k K D O,k G S J,k I G S,k I Q L,k J I L,k B L T,k I B B,k B L S,k D T M,k M Q J,k D O F,k J E G,k J E K,k J E Q,k A B D,k E O I,k E B E,k F R G,k I A T,k I F G,k G A O,k L D F,k E K G,k F A Q,k I B D,k J M J,k E A G,k B S A,k J E M,k F B I,k M Q K,k E E K,k J E J,k K D M,k D S S,k D R M,k K S J,k J A D,k J B S,k F J D,k E O M,k K T L,k J E L,k D T S]), ([P E F J,N D I L,N K O R,N I L S,N D F G,N A I J,P D E F,P D E J,N D L M,N F I J],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k J A B,k A L O,k G G A,k E L D,k A A J,k F J R,k B J S,k I B B,k F E E,k D I O,k D G K,k D S S,k J E Q,k D E B,k J D A,k K R Q,k E O M,k F J D,k J E L,k K T G,k D T S]),
  ([N D I L,P F G J,N G K M,N I L S,N K Q R,N B F G,P J M O,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k E A S,k M J B,k M O A,k B A E,k E L D,k J E R,k A A J,k D G T,k F F K,k A A L,k D E J,k A F K,k L F I,k E L J,k D I O,k G A S,k G Q F,k G R O,k L K K,k B A K,k J E E,k E E L,k D E B,k D S M,k K G Q,k J L R,k K G K,k A O I,k D S K,k D R M,k J A G,k E S R,k E S T,k I G S,k J E Q,k K M K,k K M O,k E B E,k E Q R,k M Q M,k I A R,k E M T,k I G O,k K M B,k J A A,k M O J,k E M J,k I R R,k L K G,k D S E,k F J D,k K J T]), ([P G M R,P D E J,N D F O,P B D F,N F L O,P E G M,N J Q R,N J O R],[k A A G,k A A M,k M F L,k K K J,k K K G,k A A L,k J J E,k J D F,k L B O,k F L R]),
  ([P D J K,P J K Q,P B D F,N D F O,N F L O,P J K O],[k A A G,k A A M,k M F L,k J J Q,k J D O,k A A L,k F L R,k L B O]), ([P J K O,P B D F,N A L O,P I K O,N I L S,N F L O,N J Q R,N K Q R,P F J K,P F G J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k L S L,k M F L,k K M K,k B T R,k K M O,k K M B,k A A J,k A A L,k A A T,k I F D,k E Q R,k F G J,k F G O,k F L G,k L K B,k L K K,k M Q R,k I R R,k E J E,k E B E,k D S E,k I F L,k A F L,k I A R,k M Q Q,k I G O,k F J D,k E E Q,k L K G]),
  ([P D E J,P M R S,N J K O,P J M Q,N D F O,P I K O,P Q R T,P B D F,N D F I],[k A A B,k A A G,k A A M,k M F L,k E L F,k E S T,k F J S,k F O D,k I S E,k I T F,k F L R,k L A T,k L B O,k L L K,k J J R,k E B F]), ([P M R S,N D F O,P J M Q,P L S T,P D E F,N I L S,N F L O,P J M O,N E I M,N J K O,P I K O,P Q R T,P B D F,N D F I],[k A A G,k A A K,k A A M,k M F L,k A E T,k M Q T,k F J S,k A A T,k A F L,k D S K,k A B J,k B F F,k K D I,k L J T,k F T O,k E B F,k L B O,k J J R]),
  ([P E J M,P K R S,P G J K,N E F I,P L S T,P D E F,N G J M,N E I K,P J M R,N F L O],[k A A B,k B E M,k K J S,k B E O,k K A M,k K B B,k L B B,k G G J]), ([P B D F,P F J K,N G J M,N G I K,P D E F,N I L S,P D E I,P F G J,N K Q R,N J Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k L S L,k M F L,k M J B,k B O B,k F F K,k A A L,k F G S,k B T R,k D F S,k D J D,k G A S,k G M I,k G R O,k G S M,k F G A,k F G R,k I F D,k J G J,k M Q S,k J G K,k D E R,k D F A,k E S T,k F G L,k F K D,k F K F,k K L I,k L O G,k F L G,k A L K,k M R A,k F G T,k F J D,k M R B,k D S K,k F R T,k I S E,k I S J,k I T F,k M Q Q,k I G O,k F L R,k D M F,k I A B,k L B O,k G G R,k E A D,k E R D,k J J I]),
  ([N D F I,P B E G,N F L O,N B D F,P J M O],[k A A D,k D T D,k I I Q,k K M Q,k E O Q]), ([N J K O,P D E G,N D L O,N A L O,P I K O,N F L O,N B D F,P D E F,N I O Q,P D G J,P G M Q,N J Q R,N G J M,N E J M,P F G J],[k A A B,k A A D,k A A M,k A A O,k A A Q,k M F L,k F F E,k E S T,k F G L,k E T E,k F J R,k D A O,k G A F,k G G R,k G J M,k D G J,k D F I,k D O R,k E D E,k E R D,k A E B,k M R E,k J M D,k K O K,k J I A,k I F F,k I G A,k I G I,k G T D,k E M J,k D L E,k J I O,k I J S]),
  ([N E G M,N E J M,P F J K,N I O Q,N B D F,N K Q R,N D L O,N F L O,P F G J,P I K O,P D E F,P D G J,P G M Q,N J Q R,N G J M,N A L O],[k A A A,k A A K,k A A Q,k D S E,k D S K,k M R F,k J G L,k J I D,k J I I,k K M O,k E D O,k E T A,k E Q R,k D T D,k K O O,k I I T,k I G A,k D L B,k I A J]), ([P D F I,P F I R,N D L O,P G M Q,P E G M,N I L S,P E G J,P J M Q,P D E F,N E F J,P F I O,P I K O],[k A A G,k A A M,k A A Q,k L S L,k M F L,k A R Q,k J F S,k J I A,k A A L,k E B O,k E M J,k K A M,k G K Q,k F G K,k K F L,k L K S,k L L D,k I M G,k J T J,k F O L])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P E G M,P G M R,P L O Q,N K Q R,N B D F,N I L S,N E F J,P I K O,P D E F,N E I K,N G J M],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k K J R,k B E O,k B F E,k D S I,k A A L,k B T K,k F G S,k F J R,k D I K,k D J D,k G A S,k G M I,k G R O,k L K K,k L O B,k D G J,k D I J,k B T I,k F G R,k D T R,k K G O,k J G I,k K D F,k G K O,k A O M,k A L D,k G G I,k A O L,k D S S,k I F F,k K O M,k J F S,k K J G,k M R I,k D T D,k D T E,k K M Q,k K R E,k K T A,k K M R,k E D I,k F K D,k F K F,k E A M,k I M J,k L O G,k K A D,k F O L]), ([P G M R,N B D F,N K Q R,P F G J,P I K O,P D E F,P D G J,N J Q R,N G J M,P L O Q,N I L S,N E F J,N E I K],[k A A G,k A A M,k A A O,k A A Q,k M R J,k A A L,k B T K,k E M T,k B E M,k G A S,k G M I,k G R O,k L K K,k M R G]),
  ([N E G M,P F J K,N I O Q,N B D F,N K Q R,N D L O,N F L O,P F G J,P I K O,P D E F,P D G J,N J Q R,N G J M,N A L O],[k A A O,k B E M,k E R Q,k M R G]), ([N D F I,P E F L,P I K O,P D E F,P D I L,P M R S,P D G J,P L O Q,N K Q R,P J M O,N B D F],[k A A A,k A A D,k A A M,k G G E,k D T D,k D T E,k A A L,k K M O,k K M Q,k D E T,k F F B,k F K D,k L L K,k L O G,k L A T,k G G J]),
  ([P G M Q,P M R S,N I L S,P E G J,P I K O,P D E F,P D I L,P D G J,P L O Q,N K Q R,P J M O,N B D F,P E G M,P F G M],[k A A G,k A A M,k A A Q,k A A L,k G M I,k G R O,k G S R,k L K K,k B T G,k K O M,k K D F,k J F S,k M R M,k J I A,k E M J,k K A M,k L K G,k F G J]), ([N E F I,N F I K,P M R S,N I L S,P E G J],[k A A Q,k E M J,k K A M,k L K G,k F G J]),
  ([N F I O,P L S T,P I K O,P M R S,N A L O,P B G J,N D L O,P F J Q,N I L S,N K Q R,N B D F,N E F J,P J M Q],[k A A B,k A A G,k A A M,k A A Q,k M F L,k B K K,k A A L,k E M T,k F D J,k L K K,k K O O,k K O Q,k F G O,k D T K,k E O A,k I L D,k J L T,k L L M,k F O L,k I F F,k K A B,k I K B]), ([N E F J,P D E F,N K Q R,N I L S,N J Q R,N G J M,N B F G,N G I K,P D E I],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k L S L,k E O E,k E E D,k M J B,k F F K,k A A L,k F G S,k B R I,k E M T,k D J D,k G A S,k G M I,k G R O,k L K K,k M R D,k F G R,k J G J,k A F R,k M Q O,k E A D,k M R K,k M R L,k E E J,k F J D,k B E O,k M R O,k B R R,k F J A,k E G I,k L O G,k M R R,k J F S,k M R Q,k J I A,k D T D,k M R M,k K M O,k K B B,k F G L]),
  ([P B D I,P M R S,N I O Q,N K Q S,N B D F,P D F K,P D E F,N I K M,N A L O],[k A A A,k A A B,k A A O,k M F L,k B T O,k I F F,k B T M,k J M A,k F M Q,k K T R,k J B L,k D T S,k E O O,k J M B]), ([P M R S,N D I J,P B E J,N A L O,P I K O,N E F G,P E F J,N K Q S,N B D F,P D F K,P D E F,N I L S],[k A A B,k A A G,k A A M,k A A Q,k G G A,k A A L,k F E B,k L K K,k L K G,k M R T,k E A M,k I J A,k I G F,k D K Q,k I A L]),
  ([P D E F,N B F G,N I L S,N K Q R,N J Q R,N G J M,N G I K,P D E I],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k L S L,k M F L,k E E D,k M J B,k M R S,k G I E,k F F K,k A A L,k F G S,k B R I,k A L R,k G G A,k B B K,k D F S,k G A S,k G M I,k L K K,k G G B,k E E G,k A L O,k F E E,k F E G,k J F S,k J F T,k B L J,k I G S,k J G L,k J I L,k L J R,k K O L,k K S F,k I B B,k E D O,k I R T,k L G A,k F I S,k D T M,k E E L,k L J S,k M S A,k F J D,k K S D,k D S S,k E B L,k J L R,k I J A,k I F F]), ([N M R S,N A D E,N B F G,N D L O,P J K O,N F J K,N J K R,P E F M],[k L S L,k E F F,k F F A,k F J D,k K K D,k K S D,k J G L,k D L I,k I A I]),
  ([N B F G,N I L S,P D E I,N K Q R,N J Q R,N G J M,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L S L,k E E D,k E E B,k M J B,k M S B,k D G T,k F F K,k A A L,k B R I,k D R M,k D R Q,k D R S,k D F S,k G A S,k G M I,k G Q F,k L K K,k E E G,k G M O,k J G J,k K E E,k K E F,k K E G,k F G J,k F G L,k B S B,k B S S,k K E J,k L J Q,k B S E,k F I S,k F I O,k E E L,k L J S,k K G K,k G I O,k I F R,k M S D,k L F J,k L K G,k E E J,k K B S]), ([N F J K,P E F G,N G K M,P B F G,N E I K,P M R S,N G I K,N I L S,N K Q R],[k A A A,k A A G,k A A M,k A A O,k A A Q,k M F L,k M J B,k F E G,k F E E,k A A L,k F E B,k L J R,k G A S,k G F I,k G M I,k L K K,k L K G,k I G S,k J I L,k F A E,k K B S,k I Q B,k F B S,k L D R,k E K G,k F A Q,k I B D,k I J D,k E A G,k I F F,k J M E,k J M F,k L F T,k E A J]),
  ([P B D I,P M R T,P G J O,P D G I,N I L S,P J M R,N G J M,P K O S,P I K O,P G J Q,P D I L,N A L O],[k A A G,k A A M,k M F L,k A A L,k F M T,k I F F,k L K K,k L L G,k J M D,k L L S,k E A D,k L F A,k F M E]), ([N B D I,P F J K,N F J M,P L S T,P B F G,P K Q S,P I K Q,N I K M,N I J M],[k A A B,k A A D,k M F L,k E A M,k E T T,k F T A,k K A B,k G T T,k F O L,k D L L,k I L A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N D E F,N B D F,P I K Q,N G I K,P M R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M J S,k M Q L,k D A A,k D R M,k D R Q,k D B O,k A A L,k B R I,k L K J,k L K D,k B T R,k D I K,k D J D,k G A S,k G M I,k G Q F,k L K K,k D F S,k M S E,k G S M,k D I J,k F G R,k J G J,k D S M,k K E K,k M S F,k G J I,k D T K,k K E J,k K I S,k I S K,k J A K,k D F A,k F G L,k F K D,k G E S,k L O G,k B I Q,k F B A,k F B B,k F B D,k D E Q,k L J T,k L L K,k L L M,k L K G,k M S I,k I F F,k M S G,k J M D,k F B T,k E A D,k L F F,k F M E]), ([P B D I,N B D F,P M R S,P D E F,N I L S,N G K M,P B F G,N G I K,N K Q R,N J Q R,P J M Q,P D E I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M F L,k A G E,k M J B,k A F J,k G B T,k F F K,k A A L,k F I L,k G A S,k G F I,k L K K,k I F F,k I Q A,k J L O,k J L S,k B F S,k B L D,k D S O,k D T T,k A O L,k A R O,k K G Q,k K O Q,k K O R,k D S K,k D T K,k D T M,k J L Q,k J L T,k E D Q,k E O E,k G G A,k F E G,k M S F,k L J R,k M S A]),
  ([N F J K,N B D I,P B F G,N G J M,N E I K,P M R S,N G I K,N I L S,N K Q R],[k A A A,k A A G,k A A M,k A A Q,k M J B,k F E E,k A A L,k B R I,k E M T,k G M I,k M S F,k J I L,k B B F,k I J D]), ([P F G J,N B D I,P B F G,N D L O],[k A A A,k A A B,k A A M,k I J D,k G E S,k J I L,k F G L]),
  ([N B D F,P M R S,N G I K,P I K Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k M J B,k M J F,k M M T,k M Q L,k M S J,k D A A,k D B O,k A A L,k B R I,k F G S,k L K J,k L K D,k G M I,k L K K,k M S B,k J G J,k M S K,k M S L,k M S M,k G G A,k B G M,k E L M,k F B A,k M L K,k L J T,k I I R,k E T T]), ([N B D I,P B D F,N G I K,N K Q R,N I L S,P B F G],[k A A D,k A A K,k A G A,k F F O,k A F Q,k A E S,k A J I,k A J K,k M M B,k A G Q,k A K J,k E F R,k E I G,k I M B,k M L T]),
  ([N F G J,P M R S,N I L S,N A L O,P F M Q,P D E G,P B E F,N B L O,P D E F,N G J M],[k A A D,k E L M,k F B A,k M K D,k L J T,k E T T]), ([P M R S,P I K Q,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M J F,k M M T,k M Q L,k M S O,k D A A,k A A L,k D E J,k L K J,k A A T,k A E S,k A F B,k L K D,k D J D,k G A S,k G F I,k D F S,k M S B,k F K G,k A F Q,k I F K,k A E R,k A F G,k I E L,k E J R,k M S R,k B I T,k F L A,k L E O,k E I M]),
  ([P F G J,N I O Q,P B F G,N J Q R,P F M R,N A L O,N J O R,N D L O,N B L O],[k A A A,k A A B,k A A K,k A A M,k M F L,k M S M,k I Q D,k G E S,k I I S,k F M O,k I F F,k B S B,k E K J,k F G L,k J L Q,k B S E,k I G S,k K K I,k I B D,k D R S,k A F S,k I R T,k J L R,k E M D]), ([N B D F,P D E G,P G J K,N J Q R,N K Q R,N D I O,P J M Q,N G K M,N G I K,N D G J,N E F M,P E F G,N I L S,N F G M,N F J M],[k A A B,k A A G,k A A K,k A A M,k D T K,k D R S,k A A L,k M L J,k L K K,k J F K,k J L T,k L D R,k E O E,k F E G,k G G A]),
  ([N D I O,N I L S,N G I K,N K Q R,P D F G,P G J K,N J Q R,P E F G,N F G M,P F M Q,N G J M,P G J Q,P D E I],[k A A G,k A A K,k A A M,k M F L,k M J B,k B I R,k B R F,k B R T,k A A L,k L K K,k L M S,k J L O,k J M D,k D D L,k B F S,k E A D,k D S O,k A F G,k A O L,k K G L,k M T A,k F K T,k F A E,k F A I,k M L T,k F M E]), ([N E F M,N K Q R,N G I K,P E F G,N B D I,N F J M,P G J K,N G J M,P D F J,P G K L],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k M J B,k B R F,k D R S,k A A L,k F E J,k F J R,k G F L,k M L G,k G A S,k G M I,k D G J,k F B I,k A G Q,k J F R,k E A D,k E A G,k J I I,k F E E,k G G A,k E B Q,k I I R,k M L E,k F A E,k J I O]),
  ([P B F J,P L S T,P I K R,P K R S,P F J K,N B D I],[k A A B,k M F L,k I K A,k I L A,k K A D,k F O L]), ([N B D G,P B F G,N A D E,P G K L,N B E F,N F J M,P I K R,P L O Q,N K Q R,P F M Q,P E F M,N K O R,N J O Q,P G J K,P D I O,N G J M],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k L S L,k M F L,k E A D,k G E S,k E A A,k A A J,k A A L,k F E J,k F B B,k A T A,k G A S,k G M I,k D F J,k G L J,k G L S,k I F F,k J I I,k B M O,k K G B,k D E R,k D F A,k F E E,k I G K,k F K D,k F K F,k L O G,k M T E,k D L L,k A B I,k G T B,k I F J,k G G R,k E D E]),
  ([P I K Q,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M J F,k M M T,k M Q L,k M S S,k D A A,k A A J,k D B O,k A A L,k D E J,k L K J,k F F A,k F J D,k L K D,k B T R,k L K I,k D J D,k G A S,k G F I,k G M I,k G Q F,k G S B,k L K K,k B M R,k D F S,k M S E,k G S M,k B M Q,k B T I,k J G J,k D S M,k M S T,k I Q E,k E I I,k E L M,k F A Q,k F A S,k F B D,k B I R,k B R D,k M T B,k A T T,k I F F,k I F G,k M S Q,k E B E,k D T K,k M T D,k I O S,k K D K,k K G L,k K J Q,k A O A,k I F R,k M T F,k A G Q,k F M J,k I F E,k I S K,k L G Q,k F E G,k J K Q]), ([P E F M,N J K O,P I K O,P D I K,P L O Q,N I K Q,N F J M,P F G I,N G J M,P G J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k L S L,k M F L,k B D I,k F E E,k F J S,k G G A,k G O B,k G A S,k G M I,k G R O,k D R M,k I G F,k K M I,k G M O,k F F O,k E E D,k F B A,k G T T,k I I O,k D L L,k J G J,k I L A,k K G F,k B M R,k F E S,k F F A,k L M L,k L L K,k F O L,k K A A])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P G M Q,N A B E,N B D F,P E G I,N F K Q,N D L O,P I K O,P D E F,N I K Q,P F G M],[k A A M,k K O G,k K Q D,k J I A,k J G A,k I I Q,k K F E,k D L B]), ([N B D L,N A D F,P B G I,N D L O,P I K O,N G J M,N I K Q,P G J K,P F I L,P B E F],[k A A B,k I K J,k I L D,k E M K,k D L Q,k J I A,k G T O]),
  ([P K O S,N A D F,P B E F,P I K O,N B D F,P E G I,N F K Q,P D E F,N I K Q,P F G M,P L O Q,P B D L,P D I K],[k A A M,k A A O,k A A Q,k M F L,k A G J,k K A A,k D I B,k A A L,k F J R,k F O F,k F O L,k G F B,k D B I,k L O G,k F J A,k K O G,k M T J,k G J S,k L A T,k G T M,k F O T,k E D J,k K D G]), ([N B D F,P D E F,P I K O,P F G J,N G J M,N E J M,P D G J,P E G I,N I K Q,P L O Q,P D I K,P B G I,P G J K,P K Q R,N F J M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L S L,k D B L,k B I O,k D T K,k A T Q,k G J M,k I T I,k K L I,k A A J,k L M F,k A A L,k B I L,k A R S,k D S S,k G M E,k G K L,k G A S,k G M I,k F S G,k G G A,k G K J,k K M K,k A D D,k D O O,k E B Q,k E O A,k M T K,k M T L,k L L K,k L L L,k F J D,k B T K,k K S J,k M R F,k I G J,k D M F,k K F E]),
  ([P G J K,N G J M,P I M Q,P K R S,N I K Q,N B D I,P I K O,P E G I,P L O Q,P B G I,P K Q R,N F J M,P F G I],[k A A B,k A A G,k A A K,k A A M,k L S L,k M F L,k D B E,k E A Q,k A G M,k A A L,k B A B,k E A D,k G A S,k G M I,k B A A,k I T I,k I G F,k J I I,k I F I,k E S T,k F E E,k M T I,k B D G,k D R S,k D S K,k G G A,k F R T,k D O O,k E O A,k I A A,k E L M,k M T M,k A G A,k A G G,k F L R,k E E Q,k L B M,k L A T,k J I Q,k J I S,k L L K,k L L L,k F J D,k E R D,k K K J,k G G R,k D M F]), ([N F J M,N B D I,N G I K],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M J B,k M T G,k F F K,k A A L,k F E J,k F J R,k E A Q,k E F S,k E Q D,k F A F,k F F O,k F F Q,k G A S,k G M I,k G Q F,k L D L,k D B I,k D I G,k I G F,k B O B,k F G B,k M T O,k E Q R,k F A Q,k F G L,k J I L,k K E S,k D O E,k I A O,k I J B,k D S G,k A D G,k J G J,k K G I,k D M I,k J G L,k E D O,k I A L,k D L B,k K G G,k B T K,k D Q L,k F J A,k F J D,k K B S,k L O G,k D K Q,k I J A,k E M T,k E O A,k M Q I,k L J T]),
  ([N G J K,P F J M,N B D J,P K R S,P D F L,N A L O,P I K O,N D L O,N I K Q,N F L O,N E L O],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k B M T,k F G L,k B L K,k B R J,k E B E,k E Q R,k F F O,k K E S,k K M O,k B L M,k F G S,k I G G,k D S G,k B L L,k K O I,k J G J,k J I A,k D M L,k D T D,k I R R,k I G B,k F L R,k D S E,k L B B,k L B M,k K J R,k J J A,k F J D,k D O I,k L B G]), ([P F L S,N G J M,P B G I,P G J K,P I K O,P K Q R,N I K Q,N E F K,P L O Q,P D E F,N D F I,P E G I,P D F L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M F L,k L M F,k F L R,k G K L,k D T D,k I I Q,k G R A,k K M O,k E D E,k F J T,k G G R,k K B B,k D I M,k D S E,k F R M,k G G J,k D I T,k L M L,k F K B,k F J A,k K F E,k K G G,k G K J,k G I I,k I J L,k G T L,k D L Q]),
  ([N B D F,N I K R,N E I K,P F J M,N F L S,P G J K,N F L O,N G J M,N D F I,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L S L,k D T D,k I I Q,k B F E,k A A L,k F G S,k E D E,k L B O,k G G R,k K R J,k D S E,k E R T,k K J R,k L B G,k F J D]), ([N G J M,N B D I,P F J M,P E G I,P I K O,P I M Q,P K R S,P K Q R,P B G I,N I K Q,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L S L,k M F L,k A G M,k D B L,k E A Q,k A A L,k F G S,k E A D,k E B A,k A T Q,k G A S,k G M I,k G Q F,k G R O,k B L R,k K O I,k K Q G,k B A A,k F O D,k J D M,k J I A,k K E I,k I F I,k M T R,k D R O,k J I I,k J G A,k E S T,k M T S,k L B B,k L B I,k L B M,k K F F,k K F G,k D S J,k D S K,k J G J,k M T T,k A G G,k I F D,k J I Q,k J I S,k E D Q,k E T G,k E R D,k F Q G,k M Q T,k G E J,k F J D,k D L B,k K J R]),
  ([P B D F,P G K L,N F L O,P K M R,P M R S,P I K O,P D G I,P L S T,N A L O,P F K L,N G K M,P E G I,P G J M,P K Q R,P Q R T,N D L O,N I K Q,N B D I,N B D G],[k A A G,k A A K,k A A M,k A A O,k M F L,k J I F,k D B L,k A G A,k E A Q,k A E S,k A A T,k F L O,k I F D,k D R B,k E E S,k E F A,k I G F,k J D M,k A B J,k E J L,k A D O,k F L R,k F L S,k I G J,k L A T,k L B L,k L B M,k L M M,k K B L,k L D A,k D S B,k J A Q,k J F A,k E R Q,k L F J,k J I T,k D O B]), ([N E G M,P D F G,N B D I,N E F J,N G M R,N A D I,P E G I,N D L O,P F G I],[k A A M,k A A O,k E D G,k A A L,k G T S,k D J D,k D K S,k E R O,k I I R,k J G T,k E L T]),
  ([N F G J,N G M R,N B D F,N E G J,P M R S,N A L O,P I K O,N D L O,P K M R,N E I K,N I K Q,N B D I,N E F J,P L S T,P E G I,P F G I],[k A A B,k A A K,k A A M,k A A O,k A A Q,k D S Q,k E A Q,k D R Q,k D S B,k A A L,k B T J,k D G Q,k D E J,k G M D,k I G F,k D J D,k D G K,k O A D,k F K G,k J G I,k B A L,k F B R,k J D E,k E B K,k E M D,k M K F]), ([P F G J,P B E I,P D F L,P L S T,N E G J,P M R S,P K M R,N B D F,P E G I,N D L O,P I K O,N I K M,N A L O,P G J Q,P G J M],[k K L K,k M K L,k J I A,k D T M,k I I Q,k L B L,k D L A,k F S L,k G T M]),
  ([P D E G,P M R S,P I K O,P L S T,N D L O,N G K M,N I K Q,P F G I,N B D F,N A L O,P K M R,N B D I,P E G I,P D F L,P G J M,P G J K,P D G I,P F J M,N J Q R],[k A A B,k M F L,k E A Q,k A M L,k B R E,k G G R,k G M D,k I G F,k J G J,k B R D,k E R D,k A D G,k E D J,k K B T,k O A F,k D M D,k B G L,k D S Q,k O A E,k M M O,k D T D,k L F F,k J I A,k B I F,k G F K,k E M J,k B I D,k E B K,k E L Q,k I K J,k J G S,k F O L,k L F R,k K A A]), ([N B D I,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M T G,k M T Q,k F F K,k A A L,k D E J,k F J R,k E A Q,k E F S,k E K E,k E Q D,k F A F,k F F O,k F F Q,k B L K,k G A S,k G M I,k G Q F,k G R O,k B L Q,k D B I,k L D M,k A T Q,k A G M,k D G L,k D I G,k D S M,k J D M,k B L F,k B O O,k F O D,k F G B,k M T R,k O A A,k B R E,k B O D,k L D L,k B R D,k D A J,k D F R,k F K J,k D F Q,k F K L,k L O G,k O A B,k O A G,k D S B,k K D A,k B F O,k J G J,k B F M,k D S G,k I I O,k M J E,k D R M,k D R O,k G M O,k K E I,k D L G,k E E Q,k G T K,k F S D,k I F S,k K L D,k D S L])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P G J K,P Q R T,P D F J,P D E F,P L S T,N G I K,P B G J,P E G J,P F G K],[k A A B,k A A G,k A A M,k M F L,k A L M,k M J B,k M T G,k O A I,k B E J,k B I L,k I L D,k I L L,k L D D,k F F K,k A B E,k B E I,k G G A,k J A K,k F O F,k F M Q,k F R G,k F M T,k J G L,k J L I,k E O E,k M I M,k L L L]), ([N K O S,P J O S,P I J O,P B D I,P D F K,P K Q R,P Q R T,P M R S,P F M R],[k A A I,k M F L,k L M M,k K T O,k L L F,k J E K,k F M T]),
  ([N G M Q,P L S T,P M R S,N G I K,P E G J,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M S S,k O A I,k G S I,k F F G,k F F K,k A A L,k E G O,k F B S,k F J A,k F J R,k F F O,k A F I,k A G B,k A G E,k F M Q,k B T R,k G A S,k G F I,k D B I,k L D M,k J L G,k I F F,k I Q A,k I Q F,k B J G,k B K M,k K B S,k K D A,k D T O,k D R M,k A K L,k F G S,k J B L,k K O I,k E O O,k D T K,k J L J,k O A J,k D T S,k F G L,k K T L,k J F O,k E M T,k J F J,k K T K,k O A K,k L J Q,k F M S,k J A D,k J E K,k E O I]), ([N D I L,P D E G,P G K L,P D G K],[k A A I,k A A M,k J A F,k J E M,k E R J]),
  ([P L S T,P M R S,P E G J,N B D F,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M S O,k O A I,k O A L,k G S I,k F F G,k F F K,k A A L,k F J R,k F A F,k F F O,k A F I,k A G B,k F M Q,k B T R,k G A S,k G F I,k L D M,k J L L,k I F F,k I Q A,k I Q F,k K G G,k K O G,k B E K,k D S E,k D S S,k D S K,k G G R,k J F L,k A M O,k F G L,k I G S,k I B D,k E A G,k E A J,k L F K,k L F M,k O A M,k F M S,k F M T,k L F F,k L J Q,k L L F,k L F R,k L M M,k J F M,k M G B,k E L Q,k G D Q]), ([P M R S,P E G J,N B D F,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M S O,k O A I,k O A O,k F F K,k A A L,k F J R,k B Q B,k D B M,k A F I,k A G B,k F M O,k G A S,k G F I,k L O G,k L D M,k B Q Q,k I F F,k I Q A,k I Q F,k F E S,k F J A,k E L E,k K G F,k K G G,k K O G,k D I M,k D R S,k D S E,k D S S,k D I T,k G G R,k F A Q,k F G L,k I R T,k E L Q,k E M A,k J F M,k J E J,k F I O,k F M S,k L J Q]),
  ([P E G J,N B D F,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M T G,k O A I,k O A Q,k F F G,k F F K,k A A L,k F J R,k B Q B,k D B M,k A F I,k A G B,k F M O,k F F A,k F J D,k F M Q,k G A S,k G F I,k L D M,k B Q Q,k B M R,k B T K,k I F F,k I Q A,k I Q F,k K G F,k K G G,k K O G,k D R S,k D S E,k D S S,k G G R,k J L F,k F A Q,k F G L,k I R T,k E L Q,k E M A,k E M D,k J F M,k J E J,k L F S,k F M S,k L J Q]), ([N M Q S,P K O S,N I L S,N F G J,N G I K,N Q S T],[k A A B,k A A K,k A A M,k A A Q,k M T G,k O A I,k F E T,k F K K,k F F K,k D E J,k F A F,k A F I,k L D L,k F A S,k G E M,k E L M,k B R D,k K G F,k D R S,k G F K,k G F L,k L F B,k F B I]),
  ([P E F G,N O S T,N E G J,N G I K,P B D L,N F I K,P G I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M T G,k O A I,k B O K,k D S B,k F D I,k A A L,k F J R,k F O F,k E K E,k E Q D,k F A F,k F D J,k A F K,k F M Q,k B T R,k D B I,k F M E,k F R O,k G G M,k G D Q,k G F K,k J G J,k G S M,k L J O,k D M D,k M G B,k E R A,k K B T,k L M L,k F E J,k F O L,k L D L,k E A D,k J L K,k J T R,k E R D,k L L T]), ([P K O S,P B D L,P D F G,N G I K,N E G J,N F I K,N I L S,N I L T],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A Q,k M F L,k M T G,k O A I,k L J Q,k F D F,k D S B,k A A J,k F D I,k E Q R,k F J R,k B Q B,k D B M,k E Q D,k F J T,k F M Q,k D I E,k D B S,k L L G,k G J M,k D B I,k B Q Q,k J L F,k D D G,k D J F,k J B M,k G G Q,k O A S,k E R Q,k L F E,k O A T,k E L M,k E M A,k E M D,k L D L,k B Q S,k F K J,k L G S,k L K T,k J T F,k F O L]),
  ([N E F G,N K O S,N D L O,P D F G,N F G Q,N G K M],[k A A G,k E M D,k E L Q,k L F S,k J G S]), ([P F G K,N K O S,N E G Q,N D G M,P G K L,P E F G,N D I K,N D L O,P D F G,P D F K],[k A A G,k A A K,k L S L,k M F L,k G F L,k J G S,k A Q O,k D R S,k L F S,k F M G,k K J O,k E A J,k F F A,k L F R]),
  ([N D E F,N K O S,N E G J,N G I K],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k F F M,k M J B,k M T G,k O A I,k D R Q,k D R S,k A A L,k E Q R,k F J R,k E K E,k A F I,k G A S,k G F I,k D B I,k I F F,k I Q A,k K B T,k K G F,k F E J,k B M R,k L D L,k F F A,k E Q T,k L L K,k J F Q,k L D F,k E A D,k F M E]), ([P D I L,N B D F,N G I K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M T G,k O A I,k O A R,k F F G,k F F K,k A A L,k D E J,k F J R,k E Q D,k F A F,k F F Q,k A G B,k A G E,k A I K,k F M S,k F M T,k D S B,k E Q R,k F M Q,k G A S,k G F I,k G M I,k L O B,k E Q S,k D B I,k L D M,k D I G,k J L B,k J L G,k I Q F,k F O K,k B R D,k J B M,k B K M,k J S S,k E R Q,k D T O,k F G I,k J L L,k K O G,k F O B,k D S S,k J L F,k O B A,k O B B,k O B E,k O B D,k G F K,k J B L,k J L A,k J S R,k L D F,k L F D,k L F I,k E O O,k F E E,k L L L,k B J O,k G G A,k E D A,k E O E,k M K D,k J L I,k F K L,k D T K,k K R L]),
  ([N B D F,N G I K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M J B,k M T G,k O A I,k O A R,k O B F,k F F G,k A A L,k F J R,k E Q D,k A G E,k D S B,k E Q R,k G Q F,k J A J,k J A E,k D S M,k K O J,k L D F,k A O I,k D T M,k F E E,k J E K,k B L G,k K B I,k E O I,k B L F,k D R Q,k J A D]), ([N G J M,P G J Q,P I K O,P D G I,N I K Q,N A L O,N D G J,N B F G],[k M F L,k E A D,k E E D,k I A B,k K O F,k I G O])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N G I L,N K O S,P L O Q,P F G K,N G K M,P B D I,N E F G,P K M R,P I K O,N E G J,P E G I,P B E F,N I K Q,N B F G,P D G I],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k F F T,k A F I,k D S B,k A A L,k D G Q,k D E J,k E Q R,k F M R,k G A S,k G M I,k G R O,k D B I,k E Q S,k L D F,k B R D,k F K B,k L L L,k D I T,k E R D,k J L K,k O B I,k M K K,k F M S,k J A F,k O A M,k E R J,k E A G,k K L T,k M M G]), ([P G J M,N F L T,P F I O,P G M R,N G I O,N K O S,N G I K,N I K R],[k A A O,k L S L,k M M T,k L E I,k F F O,k L D L,k F K L,k F K J,k L F J,k L M M,k L D A]),
  ([N K O S,N E G J,N G I K],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k F F M,k M J B,k M T G,k O A I,k O B G,k D S B,k A A L,k F K M,k D E J,k E Q R,k F J R,k D B L,k D R B,k E K E,k E Q D,k F A F,k F F O,k F F Q,k F M R,k A A T,k A E S,k G A S,k G M I,k G R O,k L D O,k E Q S,k D B I,k L D M,k F K T,k D G L,k D I G,k J G D,k B R D,k J B M,k A L E,k E I J,k E I K,k E R Q,k F Q L,k B J D,k J L L,k O B J,k F L O,k B I D,k F M E,k I T B,k F L G,k E A J,k F L R,k F L S,k E I S,k E J E,k L B M,k I G O,k L B B,k A E K,k O B K,k D Q J,k E A D,k K M K,k J I S,k L L L,k E R D]), ([P F I K,P G K L,N F L O,P D E G,N G K M,P B D F,P D G I,P K O S,P I K O,N A L O],[k A A M,k M F L,k G A J,k L A T,k I A B,k F L R,k E A G,k I T D,k J D K,k E R J]),
  ([N E G J,N G I K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k M J B,k M T G,k O A I,k O B G,k O B L,k D S B,k F F K,k A A L,k F K M,k D E J,k F J R,k E K E,k F A F,k G A S,k G R O,k L D O,k E Q S,k D B I,k L D M,k F K T,k B R D,k E I J,k E I K,k O B M,k B J D,k E I S,k F L O,k F L G,k E J L,k K L T,k K T F,k E K M,k F M S,k O A M]), ([N F I L,P B D F,N A L O,P F G J],[k A A A,k A A B,k A A I,k A A M,k A A Q,k M F L,k K L I,k F G L,k I G S,k K M B,k I B B,k E J G]),
  ([N D F L,N A F I,N F L O,P D E J],[k A A A,k A A B,k A A M,k A A Q,k M F L,k I T F,k E S T,k J D O,k K M O,k E B E,k I A R]), ([P J K O,N I L S,N J K R,N D J M,N A F I,N D F I,P E G J,N D L O,P D E J,N F L O],[k A A A,k L S L,k M F L,k J G L,k K M O,k D Q M,k I A R,k I A S,k I R R,k E B F,k D M F,k L J T,k K K E,k F J D]),
  ([N G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k M J B,k M T G,k O A I,k O B G,k O B O,k B T O,k F F G,k F F K,k A A L,k F J R,k F A F,k F F Q,k A F I,k F M Q,k G A S,k G F I,k G M I,k G R O,k D B I,k F K T,k D I G,k I F D,k I Q A,k K D A,k E I I,k F G S,k O B Q,k J L M,k K G I,k B J T,k F L G,k D S K,k F L M,k E I S,k J L D,k E J G,k I G O,k O B R,k A R I,k F L R,k F M S,k L A T,k L B B,k L B F,k O B S,k E S T,k F G L,k L L L,k F R T,k G G R,k E T G,k D M F,k M Q T,k K J R,k F J D]), ([N L O Q,N K O S,N I K O,N D F I,N J Q R,N F L O,P F G J],[k A A D,k L S L,k K Q J,k F F E,k B S F,k K Q M,k F I E,k E I R,k L J D]),
  ([N K O S,N F O Q,P E G J,N I K O,N B D I,P B D F,N F L O,N J K O],[k A A B,k A A D,k A A G,k A A K,k A A M,k L S L,k M F L,k A G D,k E I A,k F E F,k F G M,k L L L,k A E S,k A F B,k F J F,k I K E,k F L L,k K B B,k F F E,k G E D,k E J J,k A M E,k B B E,k F L R,k B J A,k O D A,k L A Q,k G A S,k I F D,k J J B,k J J L,k B D O,k E A L,k D S O,k L J D,k A M F,k F I E,k K F K,k B S D]), ([P B D F,N B D G,P E G M,P E G J,N F L O,N J K O,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k A F Q,k A F T,k B T O,k E A A,k A F B,k D E T,k F G L,k F J S,k F J T,k F J R,k A A T,k F L R,k F L S,k E E A,k B T M,k A S O,k I S B,k D E S,k G G R,k L B O,k K M I,k F S M,k K L J,k A S L,k B G R,k F F D,k D S F,k F L O,k F M Q,k F Q O,k E J L,k O D B,k B M F,k L D B,k B M E,k D J F,k F M A,k J J B,k B B J,k B D O,k L A Q,k D S O,k D O D,k A M F,k K F K,k K F L,k A T I,k F J A,k F J B,k L B K,k J A T,k J B A,k F G B,k F G S,k K F O,k L I G,k D S J,k E A K,k E E M,k G I E,k J J L,k L A R,k E S B,k L L T]),
  ([N D F O,P L O Q,N I K O,P E F L,P D E F,N B D F,P F K O],[k A A D,k A A G,k A A M,k A A O,k O B T,k D T T,k A S A,k F J F,k I J K,k L B O,k E F O,k G G J,k L I G,k L O G,k F K J]), ([N Q R T,N E F K,N I K O,P E G M,N B D F,N J K Q],[k A A D,k A A G,k A A M,k A A O,k O B T,k F K D,k F J A,k F K J,k K F E,k L I G,k G K J,k E F O,k I J K]),
  ([P B G I,P F K O,P K O S,P L S T,N B D F],[k A A A,k A A B,k M F L,k O B T,k B T O,k I J K,k B T M,k J T L,k I L B,k F O L]), ([N D F I,P I J Q,N F L O,N B E G,P K O S,N B D F,P E G M,N J K Q,P E G I,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k O B T,k D T D,k D T G,k A Q D,k B T O,k D E S,k A A L,k F J R,k G L B,k G M R,k K Q E,k K Q M,k D S R,k B T M,k D G J,k D R O,k B M F,k G G K,k K B A,k G G D,k B M E,k D S B,k O D E,k O D F,k G K Q,k L O G,k G G J,k O D G,k L A O,k L B E,k A K J,k D L O,k E F O,k E G L,k E G E,k E G G,k K M Q,k I B Q,k K F J,k B R Q,k F T Q,k K B L,k F K I,k L B J])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P L O Q,N F K M,N D E G,P B F G,P F K O,P D E L,P E L S,P D L S,P Q R T],[k A A G,k A A M,k M F L,k A A L,k G M I,k L O G,k F O L,k F S D,k I M K,k G T B,k D L M]), ([P F K O,P A B E,N D E G,P D E L,N F I J,P G J Q,P K O S,P D F K,N J M Q,P E F O,P O Q T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B T,k B M F,k G K I,k J T L,k B T O,k E I E,k D S B,k D S D,k F K J,k F J R,k B M E,k D J F,k F J M,k B T M,k G O J,k B E A,k F Q A,k F K K,k F D I,k E B M,k G K G,k B B O,k G F O,k K L A,k D R M,k G M K,k E E A,k O D J,k K I I,k F Q J,k F S A,k I L F,k G T B,k D L J]),
  ([P E L O,P B F G,N D E G,N F I J,P F I K,P L O S,P D E L,P A B E],[k A A A,k A A B,k A A K,k F S A,k F Q J,k B T O,k G T B,k A F M,k B T M,k D L J,k I K T]), ([P B F I,P E K O,P K O S,P L S T,P F I K],[k A A A,k A A B,k A A K,k M F L,k B T O,k I J F,k B T M,k J T D,k I K T,k F O L]),
  ([N B G I,N F I J,P D E L,N D E G,P K O S,N B D F,P D F K,P O Q T,N F O Q,N J Q R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k O B T,k D T D,k B T O,k A K J,k D L O,k E F O,k E I E,k E G A,k A F G,k D S B,k D S D,k A A L,k B M S,k B T M,k E G I,k G O J,k A F F,k G O M,k B O I,k K F K,k K I A,k F D I,k L I G,k A B M,k D G D,k F S E,k F K J,k O D K,k K Q B,k D M J,k G J K,k E E A,k O D L,k K I I,k L O G,k O D M,k D L J,k F Q L,k G T B,k F B I,k F S D,k K L B]), ([N B F I,P D F I,P K O S,N D L O,N J Q R,N D L Q,P E G J,P F J K,N B D F,N I K O,P B G I],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k E E R,k A J J,k B L G,k B T O,k G J Q,k F J F,k F J R,k I J K,k B L F,k B T M,k E E M,k E E O,k D G J,k D G K,k J Q G,k F S E,k G J K,k G M K,k I L B,k L I G,k D M J,k D R M,k D F O,k F G S,k F K J,k A L I,k G F O,k F K L,k K B L,k G I E,k E B M,k K B K,k G G D,k F O R,k G K B,k J I B,k K Q B,k D L D,k D E E,k E S M,k B S F,k E F B,k F I E,k J M L,k J O B,k L J L,k F O E,k L O G,k I L Q,k F O L,k K A E]),
  ([N I J M,N F I J,P F I K],[k A A A,k A A B,k A A D,k A A K,k O B T,k E M G,k B T O,k E T T,k B T M,k G F O,k G M K,k D R M]), ([P E F G,P Q R T,P E G J,P K O S,P B F I,P F I K,N D L O,P B G I,N J Q R,N I O Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k O B T,k B T O,k A A L,k B M S,k B T M,k G M O,k G M K,k F B D,k F A L,k K I A,k I M D,k O D M,k A O S,k L O G,k K I I]),
  ([N J Q R,P K O S,N B D F,N D E G,P F J K,P D E L,P O Q T,N F L O,N J K Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k B T O,k E I E,k F F E,k A F G,k D S B,k D S E,k D I A,k A A L,k F J R,k B M S,k B T M,k G O J,k A F F,k E A A,k G O K,k D G J,k G O M,k G O O,k E K T,k F D I,k O D I,k D B M,k D G D,k D G G,k F M Q,k A R F,k G J Q,k E B A,k O D R,k A R M,k L I G,k G K Q,k D F O,k F G S,k F K J,k O D O,k F K L,k I L B,k F O G,k F O J,k J I E,k O D Q,k K B L,k F Q O,k O D S,k A I Q,k D R M,k E L K,k D L G,k G F O,k G G D,k E M I,k K B K,k K Q A,k K Q B,k G F A,k J Q E,k B S F,k D E E,k F I E,k E M R,k L J M,k J O B,k L M O,k L O G,k F G G,k F O L,k J T I]), ([P K O S,N B D F,N J K Q,N F L O,N D E G,P F J K,P D E L,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O B T,k O D T,k B T O,k E I E,k D S B,k D S E,k A A J,k B M S,k D F Q,k B T M,k G O J,k G O S,k D I E,k G O M,k D F R,k F D I,k G O Q,k B R S,k L I G,k D F E,k B O B,k E F O,k E T T,k O D R,k F G B,k G M K,k G J Q,k D R M,k D T F,k K Q F,k G G D,k O D G,k O D F,k L M L]),
  ([N E F G,N F I J,N K O S,N F L O,N L O R,N B D F,N D E G],[k A A A,k A A B,k A A D,k A A K,k L S L,k O B T,k A L F,k B T O,k E L K,k D R M,k D S Q,k D S R,k B T M,k K M I,k K S M,k B G R,k F I E,k G F O,k L J D,k E M I]), ([N L O T,N K O S,P D E L,N F L O,N B D F,N D E G,P I J Q,P O S T,P O R T,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k O B T,k D J A,k D I R,k D I M,k B T O,k L I F,k A F G,k D S B,k D S D,k A A L,k F J R,k L J K,k K Q M,k B T M,k F I G,k E A A,k O E B,k B B B,k G M K,k D Q I,k E E A,k E T T,k F A D,k F A M,k L I S,k L J G,k J O F,k F K L,k F E L,k A O R,k L M D,k G J J,k K K K,k K J E,k F B G,k I E F,k I J E,k A E A,k J R G,k F T E]),
  ([P E L O,P F I K,N F I J,N D E G,P B F G,P L O T,P D E L],[k A A A,k A A B,k M F L,k A O T,k F S B,k B T O,k A O S,k G T B,k B T M,k F O I,k D L J,k I K T]), ([P A B F,P M R S,P E K O,N A L O,P D E L,P L S T,N G K M,N D E G,P B F G],[k A A K,k G T B,k F S D,k I F S,k D S L,k I J E,k K L D,k F B G]),
  ([P F I K,N F G I,N F I J,P D E L,N D E G,P L S T,N K O S,P G J Q,P L O T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O D R,k B T O,k E E A,k E I E,k E L K,k F A D,k A F G,k D S B,k D S D,k A A J,k A A L,k F J R,k B T M,k O E E,k E A A,k B B B,k K I A,k D I F,k D G J,k D G K,k K E M,k K I I,k K E R,k L I M,k L J D,k L J F,k G A S,k G M I,k F K L,k F E L,k F A M,k L J E,k O E F,k J M M,k F A K,k D L J,k I F I,k J I G,k I J F,k I K T,k F D Q,k J G O,k F O L,k I L R,k K K K,k K A F]), ([P E F G,N F I J,P O S T,P D E L,N D E G,N K O S,P L O T,N J Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k O B T,k D I T,k B T O,k G S F,k E I E,k A F G,k A A L,k B M S,k B T M,k E A A,k G M O,k G M K,k F B D,k O E G,k F D I,k J E T,k K E M,k G J J,k G J G,k K J D,k L M E,k F D J])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N F I J,N J Q R,N F L O,N K O S,N B D F,N D E G,P O S T,P D E L,P L O T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k O B T,k D T D,k D I T,k O E I,k B T O,k E I E,k D S B,k A A J,k A A L,k F J R,k B M S,k A L F,k D R M,k E L K,k O E B,k B T M,k K A L,k D I F,k D G J,k K B B,k D S Q,k D T A,k K M I,k G J F,k B G R,k G G J,k A R G,k G F O,k O D R,k L A Q,k D O L,k E M I,k L I G,k L J D,k F G S,k F I E,k B S D,k K S I,k K I I,k G A S,k G M I,k I G J,k J I E,k K B L]), ([P I J M,P D F O,N B E G,P E G J,N J Q R,N B D F,N F L S,P F I J,N F L O,N F L R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k O B T,k K M Q,k K T B,k G J Q,k G M R,k B D S,k B G M,k F F E,k A A L,k F J R,k K L M,k B M S,k F K L,k D T G,k D R O,k K Q E,k K Q M,k D J D,k G K Q,k D G J,k B I K,k L B E,k G A S,k G M I,k F G R,k K M M,k J G A,k K B L,k J I E,k L B L,k I J K,k I J L,k E G K,k D L O,k E F Q,k E G E,k L A S,k K F J,k E G J,k I F Q,k K K M,k I B L,k J G O]),
  ([N D E G,N F L O,N J K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k L S L,k M F L,k O B T,k B T O,k A F G,k D S B,k D S E,k A A J,k D E T,k E G T,k F E E,k F G L,k F J S,k F J T,k B T M,k A F F,k E A A,k I K E,k G O L,k K B B,k I T G,k F K Q,k O D D,k O E A,k D I F,k F K B,k L L L,k D F B,k F K A,k F F E,k F K F,k O E D,k D I T,k O E J,k B G M,k G M R,k K Q E,k K Q M,k B G O,k D R O,k G M I,k K M I,k G G I,k G G J,k J G A,k O D E,k O E K,k E F O,k F F B,k I J K,k I L B,k L L K,k F O L,k F J D,k J T M,k K J I]), ([P D F K,N B D K,P L S T,P M R S,P E I M,P E I K,N E I J,P F G J,P G J R,P B E G,N D L O,P F K O,N A L O],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A Q,k M F L,k O B T,k I G B,k B T O,k F J R,k B M S,k B T M,k D G J,k G J M,k J I E,k G T D,k K S G,k D L D,k I K O,k I L Q,k F O L,k K A F]),
  ([P F L S,N D F K,P B E G,N D F G,P E I K,N E I J,P L S T],[k A A A,k A A B,k A A K,k M F L,k B T O,k D S G,k B T M,k I T E,k F L R,k F S L,k I J J,k G T D,k D L D]), ([N K O S,N A L O,N G K M,P M R S,N E I J,P L S T,P F G J,N D L O,P F K O,N F L Q,N E G I,N I K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M F L,k O B T,k B D Q,k E S G,k L J E,k B T O,k B G O,k E D B,k E O T,k L J F,k E Q G,k D S G,k F J F,k B M S,k E Q J,k B T M,k L J D,k E Q M,k G J M,k K R A,k B O I,k E R E,k E S O,k J B G,k F M G,k E A A,k J M M,k I F I,k O E M,k J A R,k O E O,k L B L,k L B O,k E R G,k J J G,k I J I,k I F D]),
  ([N D F K,N A L O,N E G I,P K O S,P F G K,P F I Q,N D F G,P E I K,N E I J,P L S T],[k A A B,k A A D,k A A G,k A A M,k M F L,k B D Q,k B F B,k E D B,k E J L,k A A L,k K A T,k O E O,k B M F,k B R D,k L A O,k L B E,k L B O,k B M E,k E K M,k E R J,k E Q M,k F M G,k I J I,k E A A,k F M A,k J J G]), ([P F I J,N E I J,N E G I,N F L O,N J O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k E S A,k B T O,k B G M,k E D B,k E O Q,k E O S,k E O T,k D S G,k A A J,k A A L,k F J R,k B M S,k B T M,k B G O,k K M Q,k B K D,k K Q E,k K Q M,k K S O,k G R E,k D G J,k B I O,k G J M,k K M I,k D F I,k G A S,k G M I,k D I J,k D F L,k K M M,k E S F,k F K J,k F K L,k I T E,k L O G,k G K O,k O E Q,k O E R,k F S I,k J T L,k G T D,k F O L,k D L D,k I K O]),
  ([N D F G,P D F K,P L S T,N E G I,N F L O,P D F I,N E G J,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k A Q M,k A Q Q,k A Q E,k A Q J,k D S Q,k B T O,k B D R,k E D B,k E O Q,k E O S,k E Q G,k A A L,k F J R,k A S L,k B G R,k K M I,k B T M,k G L F,k D G J,k E S F,k L I G,k F M Q,k F S E,k L K D,k L K K,k K M M,k D F R,k G T D,k E R D,k E B A,k F K L,k D L D,k K Q B,k K Q J,k A R M,k I K O,k G A S,k G M I,k G K Q,k F O L,k B M J,k J T L,k O E Q]), ([P F K O,N D L O,P F J M,P E F G,N E I J,N F I J,P B J M,P E I K,P B E G,P L S T,P D F K,P K O S],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k G K I,k J T L,k B T O,k D S G,k F J R,k B M S,k F O L,k B T M,k A O F,k G I I,k D G J,k B R E,k I M L,k F R Q,k I K O,k I T O,k A O E,k F D I,k B R D,k F K I,k D L D,k A I B,k I K M,k E A A,k A S K,k F S M,k G L K,k G T E,k K B Q,k E B M,k D M D,k G F O]),
  ([P A B E,P E F K,P F J M,P D E G,P L S T,P F I K,N F I J,P K O S,P F K L,N A L O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k O B T,k F O R,k B T O,k F J R,k B M S,k E B M,k B T M,k D G J,k B R E,k G F O,k G G K,k K B E,k B R D,k D R Q,k E D B,k G I D,k F Q B,k F Q D,k I F J,k E R J,k K B Q,k K E D,k L I B,k L G K,k F K I]), ([P G K M,P B E I,P K Q S,P D G L,N J M Q,P E I K,N D L O],[k A A M,k A A O,k A A Q,k M F L,k F J R,k B S M,k D G J,k J I K,k I J O,k F M J,k F M K,k L G L,k L I D,k F K K]),
  ([P B D G,N D L S,P D F I,P Q R T,N I O Q,P F I K,P F J M,N G K M,P K O S,P D E K,P D G L,N A L O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k M F L,k O B T,k G J S,k B T O,k A F D,k A A L,k F M J,k F M K,k I F E,k B M S,k E S F,k B T M,k L G Q,k B R E,k G E J,k J K J,k B R D,k B D R,k F M G,k D S G,k A M R,k E K M,k F R Q,k K B Q,k L I B,k D M D,k G F O,k E M Q,k E M R,k J T G,k L L A]), ([N D L O,P E I K,P L S T,P E F G,P K O S,P D E G,N A L O,N F I J,P F K L,P D F K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k G K F,k B T O,k D I A,k F J R,k F L O,k B M S,k B T M,k D G G,k D T D,k B R E,k G G R,k B F I,k G G K,k B R D,k B D R,k E D B,k E O Q,k E O S,k E O T,k D S G,k A O F,k G I G,k G I I,k G I J,k G I M,k I T O,k F D I,k L I G,k D B M,k L K D,k D F R,k E I D,k F E J,k F K J,k F K L,k O F A,k E O I,k O F B,k D L D,k I K O,k O F D,k F O J,k F O L,k J T D,k O F E,k E A A,k E A G,k J T S,k F B I,k F T F,k G D R,k D O L,k D K S,k K G S,k K B O,k K G T,k G L G,k J Q I,k B M A,k D E E,k F E L,k E Q M,k L J M,k J T O,k L M O,k F E A]),
  ([P E I K,N A L O,P L S T,N F I J,P K O S,P F K L,P D E G,N F L O,P D F K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k G K F,k B T O,k A A L,k F J R,k F L O,k B M S,k D G D,k B T M,k D T D,k G G R,k G G K,k B D R,k E O Q,k O E T,k D S G,k G J K,k G I I,k I T O,k E L K,k F D I,k L I G,k O F F,k F E J,k A D T,k A T L,k F O G,k G M I,k A D Q,k I K O,k K Q S,k D L D,k G T E,k O F B,k E B R]), ([P I K O,P K O S,P D F K,P L S T,P F J K,P D E G],[k A A B,k A A D,k A A K,k A A M,k M F L,k O B T,k B L G,k G L B,k L G D,k B L F,k D M R,k E A A,k B T F,k G I D,k F S S,k B T E,k K B F,k F M M,k D R Q,k J T B,k I T M,k E O I])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P B D G,P F I K,N I O Q,P D F I,P F J M,P Q R T,P L S T,N L O Q,P K O S,P D E K,P D G L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k A I B,k B T O,k G S I,k L I F,k F J R,k F M I,k F M K,k F M D,k F O L,k B T M,k D G D,k F I G,k L E G,k D I S,k F M G,k L R D,k A M R,k E K M,k K B Q,k L I B,k D R Q,k L L A,k G F O,k J T G,k E M Q]), ([P D E F,P E I K,N E I J,P L S T,P E F G,N A D G,P K O S,P D G K,N F I J,P F I K],[k A A A,k A A B,k A A D,k A A M,k M F L,k O B T,k B T O,k B M S,k B T M,k B R E,k G F O,k B R D,k E B M,k G F L,k G T E,k F B I,k D L D,k J T S,k I K O,k F O L]),
  ([P K O S,P D F K,P L S T,N F I J,N F L O,P D E G,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O F I,k B L G,k B T O,k G R M,k A A L,k F J R,k B M S,k D B O,k E K T,k E S F,k F D I,k B L F,k B T M,k D G D,k B R E,k G G R,k D B M,k O D R,k F L O,k O F G,k G G K,k B R D,k B D R,k L I G,k D T D,k G A S,k D O Q,k E D B,k D S G,k D F R,k F E J,k F K J,k I T S,k O E T,k A O D,k F R Q,k F K L,k G J K,k O F J,k E L K,k E A A,k A S K,k F S M,k O F K,k A L L,k D M D,k K B E,k K B O,k F T T,k G L G,k L E G,k D E E,k K B Q,k E Q M,k I K M,k J O F,k F O G]), ([N L O S,P M R S,P E F J,N E K M,P I J R],[k A A A,k A A B,k A A I,k L S L,k L I F,k L J G,k L M D,k F E L,k K K K]),
  ([P F J M,P G I Q,N E K M,P E F J,N K O S,N D L S,P D G I,P F I K,P E F I,P O S T,P B D L,P D E L,N E I J,N E G I,N E K R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k L S L,k M F L,k O B T,k B B S,k A M K,k K B O,k K K T,k B T O,k E D B,k E O T,k E Q G,k J M M,k A A L,k E T K,k A S O,k B B R,k F K L,k B T M,k K A G,k O F M,k B O I,k J R M,k J R O,k B A R,k E S O,k K B Q,k J G J,k J O F,k F Q B,k L J D,k G A S,k D L D,k F E L,k I F I,k K K K,k I L Q,k K A F]), ([P J M Q,P E I K,P D E I,P I J M],[k A A G,k A A I,k A A M,k L I J,k L I G,k A A L,k J G J,k G M I]),
  ([N E L O,P M R S,P L S T,P E F J,N E I J,P B E G,P D E K,P D K O,N G O Q,N I M R,N J Q R,P I J R,N K O S,P F I K,P E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k D A L,k D A M,k K E I,k B T O,k D S G,k D S M,k A A L,k D E E,k F J R,k D E O,k F J G,k L I G,k L J D,k B T M,k D G J,k F K F,k F E J,k F E L,k G E G,k B M A,k K K A,k E Q M,k K G A,k K I F,k J K F,k G A S,k G M I,k I F E,k I M I,k J G O,k E A A,k F O L,k J T E,k O F O]), ([P F I K,P B E L,N E I J,P D E K,P E F J,P D E O,P D E L,P O S T,P L S T,N J Q R,N K O S,P E F I,P D G I,N E G I,N G L S,P E F K],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k L S L,k M F L,k A M K,k B B R,k B J Q,k B T O,k D O Q,k E D B,k E O Q,k E O T,k A A L,k F J R,k K B F,k B T M,k O F Q,k L G Q,k A E I,k D F O,k F E J,k F K L,k K B O,k G L G,k D E E,k E Q M,k J M M,k O F R,k A J G,k B E R,k G A D,k A J F,k O F M,k J R G,k F O M,k F T E,k A I L,k I E S,k I K O,k D L D]),
  ([N D E F,P D G I,P O S T,P D E O,P D E L,P L S T,N J Q R,N K O S,P D E G,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k O B T,k A M G,k B T O,k L I F,k D R O,k D R Q,k D R R,k A A L,k F J R,k A S O,k G I E,k B T M,k K B F,k G J J,k G L A,k A M Q,k G G K,k G I D,k K J B,k E D B,k E O Q,k A J D,k O F S,k B K F,k F D G,k F D I,k F D S,k J I F,k G M I,k L I J,k D F O,k F E J,k F K L,k K B O,k L M D,k L E E,k B T B]), ([P L O S,P D L O,P B E G,P E F G,P O S T,N E F J,P D G L],[k A A G,k A A M,k F T D,k G D J,k G L R,k A A L,k G M I,k E R L,k F B M,k I D O,k I K I,k D K S]),
  ([P D L O,P D G K,N F I J,P F K L,P D E F,N I K M,P B E G,P E F G,P O S T,N E F J,P D G L,P I J M,N F L O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k L S L,k O G A,k B T O,k L I F,k A A J,k A A L,k F J E,k B T M,k F I J,k D I Q,k G M I,k G F L,k L I S,k K Q S,k F K L,k L M D,k E O G,k F B G,k F D G,k J R O,k G F O,k F T E,k D O L,k A E A,k I E B]), ([N B D G,P E F G,P L S T,N K O S,N F I J,P O S T,N F L O,P F J K,N J Q R,P D E G,P K R S,P B J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k A L E,k D I D,k B L G,k B T O,k I K G,k E A A,k I K E,k A A L,k F J R,k B M S,k B L F,k B T M,k A M G,k A Q D,k A S O,k G L E,k D G J,k D G K,k G L A,k B R E,k F S M,k G G K,k G I E,k A S L,k D B Q,k B R D,k E D B,k E O Q,k F M Q,k E Q L,k E B B,k A T D,k A O K,k O F T,k G F L,k G G A,k F B I,k O G B,k A T J,k J G F,k J I F,k J I K,k E S F,k F D I,k L I M,k L J F,k E R G,k G F O,k F K L,k E Q M,k E B M,k L J E,k J O F,k G T E,k E M O,k G A S,k D L D,k J I B,k I F I,k I K O,k E S M,k F O L,k I L Q,k K A F]),
  ([P F I K,N D G O,P D F I,N K O S,P B D G,N D L O,P D E F],[k A A A,k A A B,k A A G,k A A M,k M F L,k J F I,k A L I,k B T O,k A A L,k E S F,k L J F,k B T M,k G F O,k I T O,k E M R,k F M J,k J K J,k L G Q]), ([P D G L,N D G O,N B D F,P D E F,N F I O,P K M R,N F I K,P F J Q,P O S T,P K R S,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k L S L,k M F L,k O B T,k L I F,k F D I,k A A L,k F M J,k F M K,k B O T,k L D J,k L G F,k L G Q,k L I A,k F M G,k J K K,k D T K,k K R O,k F K L,k K T I,k L G M,k D T S,k J B E,k J K M,k E O O]),
  ([P L O Q,P D E F,P F K L,P D F K,P F J Q,P O S T,P K R S,P B D G,N D L O,P D F I,N K O S],[k A A G,k A A M,k A A O,k A A Q,k M F L,k O B T,k A A L,k F J R,k F L O,k G A S,k G S B,k D G J,k I F E,k L D K,k O G E,k E M J,k F D G,k J F D,k O G F,k I T M,k J D T,k E O I]), ([N D G L,N I K M,P D E F,P F I L,P D F I],[k A A A,k A A B,k I T L,k B T O,k E M J,k B T M,k I T S])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N E F J,N D L O,P D F I,N K O S,N F G I,P D E I,P O S T,P B D G,P I J M,P F K L,P D F K,P K R S,N J Q R],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k L S L,k M F L,k O B T,k E O E,k B T O,k F A J,k D R Q,k F J R,k A B B,k F L O,k B T M,k O G G,k B O I,k F R A,k D D O,k F D K,k L I J,k L I L,k F M G,k D D M,k D F O,k O G I,k E G D,k F K L,k F M I,k F M K,k L E G,k L I A,k J B E,k J B G,k E O O,k E S O,k J O E,k L E E,k D T S,k E G B,k K T I,k L J E,k J F S,k J I A,k E M J]), ([N E I K,N G O Q,P B D G,N K O S,N J K O,P I J M,N I K R,P E F J,N I K M],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k L S L,k M F L,k E L G,k F E F,k K B T,k F J S,k F O D,k G G A,k F E J,k D R S,k L I J,k K J Q,k G A S,k F F A,k I F E,k L L K,k J K R,k E B F]),
  ([N D L O,N K O S,P B D G,N J K O,P D E G,P L S T,P D F I,N F G I,P D F K],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k F E F,k F G M,k F K B,k A F E,k E T T,k F A D,k L L L,k A A J,k D E T,k F J S,k F J R,k A B B,k B L G,k B R E,k G G R,k D I F,k D F D,k D G J,k A B L,k B L F,k B R D,k B D R,k F K F,k F M G,k D S G,k E K M,k O G J,k J G F,k K B F,k G A A,k J G G,k L G F,k L G Q,k L D K,k O G K,k A O F,k J G J,k O F Q,k J G O,k L I M,k L J D,k F E J,k F K L,k F E L,k K B Q,k K K K,k L G M]), ([P D G L,P M R S,N F G K,P O S T,P D L O,P B D G],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k M F L,k A I B,k F B F,k L I F,k F J R,k F M I,k F O F,k F O G,k F M G,k L E G,k L M D,k E K L]),
  ([P D F K,P L S T,N J K O,N F L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O E L,k B T O,k A A J,k D E T,k E G T,k F E E,k F G L,k F J S,k F J R,k B T M,k D E S,k I K E,k B L G,k B R E,k G G R,k G G K,k B L F,k B R D,k B D R,k E O Q,k F L O,k O E S,k D T D,k O F L,k O E T,k D I F,k F K B,k L L L,k G J K,k D F B,k E L K,k F K F,k O G D,k F M G,k O G L,k A Q O,k G M I,k F D K,k L I J,k L I L,k D F O,k F K L,k O G M,k A O A,k O G I,k K B F,k D R Q]), ([N L O Q,P M R S,N J K O,P L S T,N D G L,N F L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k E K Q,k E J O,k O E L,k O G O,k B T O,k D E K,k F D K,k F G L,k F J R,k A Q R,k B T M,k G G R,k K Q S,k L I L,k B D R,k D T M,k E J K,k D S G,k F L E,k F L G,k I E K,k L M D,k I T O,k E I S,k G A Q,k E S F,k F K B,k L A A]),
  ([P L O Q,N F G L,N D F K,P I K O],[k A A G,k A A M,k A A O,k A A Q,k M F L,k O B T,k A A L,k F J R,k G A S,k G S B,k D G J,k I G R,k K L O,k K L S,k L D K,k D T M,k E I S,k I A D]), ([N D G L,P L S T,N J K O,N F L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k L S L,k O B T,k O E L,k O G O,k B T O,k E G T,k F E E,k F G L,k I S M,k B T M,k I K E,k G G R,k E O Q,k A O A,k B D R,k K B F,k D S G,k D R Q,k I T O,k E S F,k K M I,k E L K,k I T K,k O G R,k L I J,k O G Q,k D F R,k F K L]),
  ([N L O Q,P D G L,N F L O,N E G I,P D E I,P L S T,N D F K],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k E F L,k E J O,k E O Q,k D D O,k F D K,k L I F,k E J L,k F J R,k L I J,k D D M,k K Q S,k D F R,k F K J,k E Q K,k D M Q,k D T M,k E J K,k J A R,k F K L,k F S L,k A G I,k F L G,k F L S,k E S O,k L M D,k F O L,k K Q Q,k J T T,k E J D,k F B M,k F L B,k E I G,k K M I,k K Q I,k L A J,k L J E,k E Q M,k L D B,k L L A]), ([P F G I,N O S T,N E G I,P Q R T,P I Q S,N F L S,P G I O],[k L A K,k L A J,k E Q M,k L L A]),
  ([N O S T,P F M Q,P D G L,P L S T,P B D F,P A D F,N E G I,N F L S,P G I O,N E I Q,N J M Q,P O Q T],[k A A D,k A A O,k M F L,k D J F,k F K J,k E S Q,k F K K,k O I A,k D Q I,k E I G,k A D J,k F L B,k F S S,k K T E]), ([N I K O,P M R S,N F L O,N E G I,P D E I,P D G L,P L S T,P O Q T,N F I J,N D F K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k M F L,k O G T,k B T O,k E O Q,k E Q G,k D B O,k E J L,k E K T,k E S F,k F J F,k F J R,k G L Q,k B T M,k L I G,k D B M,k A R F,k G A S,k D G J,k B O I,k F M Q,k I T E,k E Q K,k D M L,k D T D,k B M B,k A A S,k F S L,k F L S,k I F D,k F L T,k I F M,k L B O,k E J R,k J J D,k O I B,k L D B,k L J E,k L J F,k E A T,k E D L,k E Q M,k J J O,k J J G,k E S O,k E A A,k I M A,k F M G,k K L S,k J B G,k F L B,k K M M,k I S A]),
  ([P M R S,N D F K,P L S T,P D E I,N F L O,N E G I,P D G L,P O Q T,N F I J],[k A A D,k A A G,k A A M,k A A O,k A A Q,k M F L,k O B T,k O G T,k O I D,k A A L,k F J R,k G L Q,k K M I,k O G R,k G M I,k D G J,k D Q I,k E I G,k E L K,k J G J,k L D K,k G A G,k F L B,k E S E,k K B S,k D T M,k L G M,k B J F]), ([P L S T,N F L O,N J K O],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O E L,k O G O,k O G S,k D E T,k E L F,k F G L,k F J S,k F J T,k F J R,k I S M,k D E S,k A R S,k G G R,k D J D,k D G J,k E O Q,k B D R,k D S G,k O E S,k O G T,k O I E,k G L O,k G M I,k F J O,k F K L,k L D K,k D E D,k D F R,k J G K,k L I G,k B F K,k J I F,k K M I,k O G R,k D S L,k D M R,k E I G,k E L K,k A M A,k F S S,k F L B,k J F R,k L G Q,k D T K,k K O D]),
  ([P L O Q,P D G L,P I J M,N J K O,N L S T],[k A A D,k A A G,k A A M,k A A O,k M F L,k O B T,k F J S,k F J T,k G M I,k L O G,k D I M,k F K J,k D I T,k L I G,k F K B,k J I F,k L G D,k E A A,k F M J]), ([P K O S,P I K O,P D G L],[k A A D,k M F L,k O B T,k G L B,k L G D,k E A A,k F M J])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P B D G,P O S T,P D G L,P M R S,P D F K,P D L O],[k A A A,k A A B,k A A I,k M F L,k A I B,k O G M,k L I F,k F O F,k A Q O,k F I G,k F M G]), ([P G L O,P F G L,N F L O],[k B J J,k B J I]),
  ([P E K M,P K M R,N G K M,P D E G,P M R S,N I K M],[k B E Q,k G J B,k J B F,k A M Q]), ([P D G K,P L O S,N G K M,P F J M,P F G L,P B E G,N F I J,N L O Q,N F G K,N I K Q,N L S T,P Q R T],[k A A A,k A A B,k A A D,k M F L,k O B T,k B J E,k E L Q,k B T O,k F M G,k B T M,k A F F,k E A A,k F S M,k G K S,k A D F,k L M L,k F B J,k F D J,k J O I,k F O G,k I K I,k I K M,k E B M,k K B Q,k G F O,k D M D]),
  ([N F G K,N I K Q,N L O Q,N L S T,P D G L,N G K M,P F G L,N F I J,P D E G,N I K M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k L S L,k M F L,k O B T,k E E G,k E I J,k F B G,k B T O,k L I F,k L O J,k B G T,k A J O,k F L B,k B T M,k D G I,k E T T,k A J M,k D T D,k G G K,k F B K,k L I J,k E D B,k B Q D,k D F R,k F E J,k F K J,k F K L,k L M D,k O I L,k O I M,k D S L,k E A G,k A M R,k A G T,k F M J,k K B Q,k F O G,k B Q J,k B S J,k D R Q,k J O B,k L K T,k L M L,k E M R,k F D J,k G F O]), ([N D G K,P Q R T,N L S T,P D G L,N G K Q,N G K M],[k A A B,k A A D,k M F L,k O B T,k E A I,k E K O,k B M S,k F M J,k L M L,k L G I]),
  ([P D G L,P F G L,N F L O,N J K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O I K,k O E L,k O I F,k B T O,k D E T,k F G L,k F J S,k F J R,k B T M,k D E S,k B R E,k G G R,k D G J,k G G K,k B R D,k B D R,k L D K,k D O Q,k E D B,k E O Q,k E O T,k O E S,k O I G,k L E D,k L E G,k L I J,k O I O,k D F R,k F K J,k K Q K,k D E O,k F K L,k O I Q,k F K F,k A M Q,k F M G,k E A A,k G K S,k G L E,k L M L,k D D D,k E R K,k E Q M,k F Q B,k I E E,k I K M,k J O F,k K Q I,k A E A,k F O G,k E L K,k F T E,k G D R,k J R G,k D K S,k O F M]), ([P F G L,N F L O,N J K O],[k A A B,k A A K,k A A M,k A A O,k O I K,k O I F,k O I R,k D E T,k E G T,k E S T,k F J S,k A Q S,k E K Q,k D E S,k I K E,k I T Q,k L O G,k A M E,k D S K,k F K J,k K D I,k D F I]),
  ([N Q R T,P E J M,N E I K,N J K Q],[k A A G,k A A O,k O B T,k F K D,k F K J,k G R R,k K G I]), ([N D G L,N L S T,P D F G,N F L O,N F I J,N J K Q,P F J K,P E J K,P D E I,P D E L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k A O A,k B T O,k I T Q,k A A L,k F J R,k K B F,k B T M,k D S K,k D R Q,k I T O,k O I T,k L O G,k F D K,k L I L,k I T L,k O G I,k E M J,k D T D,k K Q O,k F L E,k E S I,k K T T,k L M L]),
  ([P D E F,P E I K,N E I J,P E F G,N A D G,P D L O,N F I J,P F I K,N I K M,P B E G,P D G K,P D G L,P I J M,N F L O,P F J K],[k A A A,k A A B,k M F L,k B L G,k B T O,k G G A,k B L F,k B T M,k O G B,k G F O,k F E R,k E B M,k F O G,k G T E,k I K O,k D L D]), ([P E G L,P D E G,P G L O,P G L S],[k A A A,k A A B,k A A D,k A A I,k M F L,k O B T,k G I A,k K A I,k B T O,k F J M,k B T M,k F O O,k G G K,k I M R,k E D B]),
  ([N F L O,N J K O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k O E L,k O I F,k O I S,k B T O,k D E T,k E G T,k E L F,k E S T,k F E E,k F G L,k F J R,k F B Q,k K L G,k B T M,k I K E,k I S S,k K A S,k B L G,k G G R,k G G K,k B L F,k B D R,k D O Q,k E D B,k E O Q,k B J B,k D S G,k F B I,k O J A,k B O Q,k F M J,k O I G,k E A A,k F B M,k L I L,k A S O,k A T D,k F S M,k O J D,k A T M,k A D E,k K B F,k D M D,k O G B,k F K B,k G L B,k E S F,k F D I,k O J B]), ([P B E G,P L O S,P F L O,P E I K,P D G L,N Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k B T O,k G S E,k A A L,k F K M,k F J R,k B M S,k B T M,k G R O,k G E J,k G E G,k F I G,k B D R,k E O Q,k D S G,k L I J,k A O F,k F R Q,k I T E,k F E J,k F K K,k A O E,k A S D,k F S J,k G K K,k A S B,k F O G,k A I B,k I K M,k I K O,k E A A,k D L D,k A S K,k F S M,k G T D,k G L L,k G J K,k K B Q,k E L K,k D M D,k G T E,k G G F,k E B S]),
  ([N O S T,P D G L,N J K O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k M F L,k O B T,k F K B,k O J E,k B T O,k F J M,k E G T,k F J T,k O I I,k B T M,k I K E,k D J F,k E S F,k F D I,k O J F,k A F D,k E D B,k E A A,k G G K,k K B A,k I T G,k B D M,k G G F,k A S D,k B D L,k D R M,k D R O,k A S B,k F S A,k G M K,k G M R,k F O G,k E E A,k I K T,k G T B,k D L J]), ([N D E F,P D L O,N G K M,N L O S,N L O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k L S L,k O B T,k B T O,k L I F,k D R M,k D R Q,k A A L,k F I L,k B T M,k F I I,k G M K,k D Q I,k E E A,k E T T,k F A D,k L I S,k F K L,k L M D,k O F M,k F B G,k I E F,k I J E,k A E A,k J R G,k F T E])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N F I J,N K M R,P E G J,P D E F,P F L O,P E F L,P F I K,N L O S,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k L S L,k D T D,k B T O,k A A L,k F J R,k A R G,k B T M,k A L T,k G F O,k D O L,k E M I,k I E T,k L J G,k F T E,k F I E,k J R G,k K K M]), ([N A D O,P B G K,P D L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k M F L,k O B T,k A E A,k B T O,k L I F,k A A L,k I E R,k B T M,k G M I,k I L B,k F I G,k D L O,k I E A]),
  ([N B G I,N K M R,P E G J,N D O Q,N L O S,N A D E,P B G K],[k A A D,k A A I,k A A O,k A A Q,k A K J,k D L O,k E F Q,k F J R,k I B L,k L J G,k J R G,k E G J,k K K M]), ([P I J M,P E G I,N B D F,N L O S,P D L O,P F L O,P F I K,N G K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k L S L,k O B T,k B T O,k L I F,k A A J,k A A L,k F I L,k B T M,k D I Q,k G M I,k L M B,k G G K,k K B A,k L I S,k O J I,k L I J,k D S B,k F K L,k F R L,k G G G,k F K K,k L M D,k L M J,k E G K,k O J J,k O J K,k G J Q,k F T E,k D T I,k O J L,k I J G,k I J K,k J R G,k J R K,k K K L,k E O G,k F G I,k J Q Q,k K T Q]),
  ([P E G I,P O S T,N J K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O J E,k B T O,k D E K,k A A J,k E G T,k F J S,k F J R,k B E B,k B T M,k I K E,k G G K,k G O I,k K B A,k D S E,k A M E,k B D M,k G O E,k G O F,k A S D,k F L Q,k B D L,k L I Q,k D G D,k L M E,k A S B,k A O T,k F K F,k G J J,k K J D,k K J E,k F D J,k O J I,k O J M,k A L D,k D Q T,k E F O,k F F B,k D S S,k I E G,k I J K,k I L B,k L L K,k A E A,k A I M,k F J D,k F T E,k F O O,k K S K,k K A J,k J Q Q,k K J I]), ([P D F K,N D O Q,N K M R,P D E F,N B D F,P G J R,P D G L,P O S T,P M R S,P D L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k O B T,k O I J,k B T O,k L I F,k A A L,k F J R,k E A A,k B T M,k G M I,k J R K,k A S O,k F I G,k K S G,k J R O,k D S Q,k F B G,k G J K,k G F L,k E L K]),
  ([N D F K,N F O Q,N K M R,N B D F,P B E G,P F I K],[k A A A,k A A D,k A A O,k A A Q,k I J I,k A R G,k B J Q,k F J R,k E R G,k D T D,k K R G,k B G M,k B I K]), ([N L O S,P D E F,P E K L,N E I J,P B E G,P D G L,P O S T,P M R S,P F L O,P I J R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k B T O,k L I F,k L J G,k D S G,k A A L,k F J R,k B T M,k L M D,k F I E,k G R O,k L I L,k E S E,k F D G,k I T E,k A S D,k F L Q,k A S B,k G K Q,k A T L,k O J R,k G L S,k O J Q,k F O M,k F T E,k A I M,k A E A,k I K O,k D L D,k I D R,k I E S,k E D S,k K G E]),
  ([P L O S,P D G L,P F L O,P O S T],[k A A A,k A A B,k A A D,k M F L,k O B T,k G A L,k G K M,k B T O,k I E I,k B T M,k E A A,k I T G]), ([P D G L,N J K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O J E,k O J G,k B T O,k D E K,k A A J,k F J S,k F J R,k B K O,k O J O,k O J T,k B T M,k G R O,k B D S,k E D B,k E O Q,k E O T,k D I Q,k E T J,k L I L,k B D R,k L J G,k L I S,k D S G,k F E L,k F K L,k L M D,k O J S,k E K S,k F D G,k A L J,k A L L,k D R Q,k A O D,k A R Q,k K B E,k K K K,k A S B,k J R G,k O J I,k F O M,k L E G,k I M R]),
  ([P O S T,P D J K,P B J K,P G L O,P L O S,P F L O],[k A A B,k M F L,k G Q R,k G K M,k L B T,k I S S,k I K F,k F L F]), ([N J K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O J E,k O K A,k B T O,k D E K,k E G T,k E L F,k F E E,k F J S,k F J R,k B K O,k B T M,k I K E,k G R O,k B K Q,k I T T,k A O A,k E K Q,k L I L,k E J S,k K B F,k K B G,k L I J,k D R Q,k D S G,k D F R,k I T L,k O G I,k I T O,k F K L,k E M J,k E S E,k E S F,k L M D,k O K B,k F K B,k G Q J,k L A A,k B G O,k E I G,k B G M,k F L E,k D T D]),
  ([N D G L,P D F L,N B D F,P F I L,P D E F,N I K M],[k A A A,k A A B,k A Q S,k O G I,k K L G,k D T D]), ([P D E F,N B D F,P F L O,P L O S,N O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k M F L,k O B T,k O K D,k G G F,k B T O,k B K O,k A A L,k F J R,k B T T,k D E L,k B T M,k B K Q,k G R O,k B T S,k K B A,k F J L,k L I I,k L I L,k E D B,k E O Q,k D J F,k L I J,k F K E,k E I D,k F K J,k A K T,k I M F,k I K F,k A S B,k O K E,k F O G,k O I I,k O J F,k A I B,k L M M,k E A A,k E S I,k G L D]),
  ([N B D F,P F L O,P L O S,N O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k O K D,k O K F,k B T O,k A A L,k F J R,k D R M,k D R O,k D R Q,k D R T,k B T M,k G R O,k G M R,k B D L,k G O G,k G M K,k F J L,k L I I,k L I L,k D T T,k E E A,k E T T,k D J F,k A S B,k L I J,k F K E,k F O G,k E I D,k F E J,k F K J,k I L B,k A K T,k B L K,k K B T,k D L O,k I K E,k G O D,k K B F,k L M M,k A O A,k A I B,k O J F,k E A A,k A B M,k E D B,k G L D,k G G K,k F D J,k O D L]), ([P I K Q,P B D F,P F I K,P K Q S],[k A A D,k M F L,k O B T,k L A B,k G Q K,k F L E,k E I G])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P F L O,N O S T,P L O S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k O K D,k O K G,k B T O,k B K O,k A A L,k F J R,k B T T,k A E S,k F L Q,k B T M,k F L J,k G R O,k B T S,k G E E,k I T G,k F J L,k L I I,k L I L,k K B D,k E J S,k D J F,k E I S,k D S G,k L I J,k F K E,k I T E,k F K J,k O K I,k E S I,k L M M,k G Q J,k L A A,k E I G,k F L E]), ([P B D F,N I K Q,N O S T,P I J M,P D F G,P B F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k O K D,k A F T,k A F B,k A A L,k F L B,k F L D,k F L E,k G T F,k B M S,k B T T,k F M D,k F D A,k F T S,k B T S,k I R S,k F M L,k B D R,k E M T,k D S G,k K L Q,k L A D,k J F E,k G S B,k E S I,k L I J,k L M M,k F K J]),
  ([N K O S,N E I K,N I K Q,P D F I,P I J M,N B D F,N O S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B T,k O K D,k E S G,k B F R,k E S I,k A A L,k F J R,k B E A,k L D E,k B F Q,k G S L,k L M M,k D B I,k B E B,k F E S,k F K J,k O I T,k E O S,k K G F,k L I J,k D S K,k D R S,k G M I,k J G L,k J I A,k J I F,k B G B,k E M J,k E A A,k E T G,k M B B,k L K D]), ([N E I K,P D F I,P I J M,N I K Q,N B D F,N O S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k O K D,k O K L,k E S D,k E S F,k A A L,k F J R,k L J Q,k B O J,k G A M,k G J S,k G L B,k O I I,k D B I,k I A T,k E M K,k E A A,k E B E,k M B B,k J E B,k D R Q,k G S B,k K B T,k L I J,k F E J]),
  ([P K O S,P E I K],[k A A A,k A A K,k O K D,k B T T,k G Q A,k B T S,k D S G,k G I I]), ([N L O Q,P E F J,P L O S,N I K Q,N O S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k M F L,k O B T,k O K D,k O K J,k B T O,k G S E,k F J L,k F J R,k B T T,k D E L,k K M O,k B T M,k F I G,k D J F,k K Q S,k B T S,k F J I,k K M I,k E E A,k E T T,k L I J,k E I D,k F E J,k F K J,k F K K,k A K T,k I M E,k B L I,k K E K,k I K E,k G O D,k K B F,k A O S,k F S A,k L M M,k A O A,k F O G,k E L A,k F D J,k A I B,k I K S,k I K T,k E A A,k F B J,k D L J,k A S K,k G T B,k G L L,k G G S,k K B Q]),
  ([P L O Q,P E I K],[k A A A,k A A G,k A A K,k A A M,k O K D,k A A L,k B T T,k G M I,k G Q F,k B T S,k K E S,k J G J,k D S G]), ([N I K Q,N O S T,P L O S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k M F L,k O B T,k O K D,k O K J,k B T O,k F J R,k B T T,k K M O,k B T M,k D B I,k B T S,k K M I,k E E A,k E I G,k E L K,k E T T,k O K K,k D T D,k O K M,k O K O,k O K R,k F D K,k L I J,k O K Q,k F K J,k B B L,k D R Q,k L M M,k D S G,k O G I,k F D J,k J G J,k G F O,k F O G,k E B M,k A I B,k I K O,k E A A,k D L D,k F S M,k G T E]),
  ([N L O Q,N O S T,P L O S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k O B T,k O K J,k O K S,k F D K,k F J L,k L I I,k F J R,k G R R,k K Q O,k L E D,k D J F,k L I L,k F E G,k F K E,k E M J,k G L D,k G O K,k D M R,k D O Q,k F S Q,k F T T,k I T L,k K B F,k D R Q]), ([N O S T,P L O S],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A Q,k M F L,k O B T,k O K D,k O K S,k O K T,k A A L,k B T T,k D E L,k D E M,k D B O,k O K R,k G A S,k G M I,k G S B,k D A I,k D S I,k I G R,k J I F,k L D K,k J G K,k I A T,k E A A,k B F K,k E B E,k I F E,k D S L,k J E B,k F M J,k L G E,k L G Q,k E K R,k J K G,k D J F,k E T O]),
  ([P I K Q,P K M R,P O S T,N F O Q,N F I J,P D F G,N A L O,N G L O,N E L O,N D L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k L S L,k M F L,k O B T,k O K D,k L I F,k D B O,k A A L,k D J G,k B Q A,k G R R,k L E D,k B T T,k D E M,k G S K,k K E S,k I G R,k J I F,k K E M,k D J E,k B O F,k G R O,k O K R,k G S M,k L D K,k D S G,k I A T,k E A A,k D I M,k B F L,k E B E,k E B G,k I F E,k D I T,k B F K,k J E B,k B A J,k D S L,k F M J,k A O Q,k L G J,k L G Q,k A O B,k J K G,k J K O,k J K Q,k B G G,k E A M,k E T A,k F E G,k E T Q,k J F G,k I G Q,k K E B,k K L Q,k K M F,k L G F,k D S K,k D Q S,k D R Q,k F L B,k K J S,k A G E,k F K L,k O G G,k O I E]), ([N E F J,N D L O,P O S T,P D E I,N F G I,P I J M,P K R S,N J Q R,N F K M,N F I J,N G L O],[k A A A,k A A B,k A A D,k A A I,k A A Q,k M F L,k O B T,k O K D,k E I G,k F A A,k L I F,k E M T,k G S K,k B T S,k K L Q,k K M F,k J I F,k F L B,k E A A,k D T D,k D T M,k O G J]),
  ([P L O Q,P O S T,P L S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O K D,k O K R,k A A L,k F J R,k B M S,k D E L,k D E M,k B E A,k D S I,k E S F,k G A S,k G M I,k G Q F,k G R O,k G S B,k B R L,k L D F,k B E B,k D S D,k E R J,k I G R,k J I F,k K M I,k K M O,k L D K,k B R O,k E O Q,k E O S,k I A T,k D M R,k E A A,k D Q I,k E I G,k E S E,k J G I,k E B E,k I G E,k I F E,k I G M,k E R Q,k I G G,k J E B,k F M J,k F M K,k L G Q,k L G T,k J K I,k J K Q,k L K D,k B J L,k D F D,k O L B,k F K F,k E S I,k L G F,k L G O,k B S L,k K M S,k O L D,k I R S,k K B Q,k D R S,k F E J,k K J Q,k J K D,k F F A,k D O I,k L J T]), ([P D G L,N D L O,P L O S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k L S L,k M F L,k O B T,k O K D,k O L A,k G S E,k F J R,k B M S,k B T T,k D J A,k G L R,k G S K,k O J T,k B R L,k L D F,k B T S,k D I T,k K M O,k B R K,k J I F,k K M I,k O L E,k E A A,k E J S,k E K A,k E I G,k F B M,k F E M,k K Q S,k L E G,k A F D,k A F G,k F M K,k L I J,k F L B,k G E J,k J G F,k L G T,k D F R,k F E J,k D T D,k D T M,k B D R,k L K D,k D E O,k K B Q,k D S G,k F K F,k O G J]),
  ([N D L O,P L O S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k M F L,k O B T,k O K D,k O L A,k O L F,k B T O,k F J R,k D E L,k D J A,k B T M,k D I T,k I T T,k O L E,k E J S,k E B J,k E K Q,k F D K,k J O M,k L I L,k L I J,k A F M,k G A Q,k E I D,k E L J,k F E J,k G E R,k A K T,k B A I,k K E K,k O K B,k D R Q,k E J O,k I E K,k O K E]), ([P B D G,P L O S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F L,k O B T,k O K D,k O L A,k O L G,k B T O,k A F D,k A A L,k F J R,k B M S,k F M D,k B T T,k D E L,k B A D,k B A R,k F O G,k F T D,k B T M,k G M I,k G E J,k E J S,k D A I,k B A E,k B A Q,k A G T,k A I B,k I E G,k F D K,k L I L,k B D R,k L I J,k A D S,k F O O,k E G M,k I A T,k D S G,k E I D,k F E J,k A I D,k E B E,k A D G,k I T O,k A K T,k J F F,k K B T,k O K B,k E S O,k D M D,k M I D,k O G I])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P L O S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k O B T,k O K D,k O L A,k O L G,k O L I,k B T O,k A A L,k B T T,k D E L,k F T D,k E A A,k B T M,k G M I,k B T S,k I E G,k I S T,k I T G,k I T T,k D Q T,k G J G,k G K M,k L I J,k K E M,k K M I,k F E J,k E D B,k E L K,k K E K,k O G A]), ([P I J M,P D E F,P D G L,P F L O,N B D F,P D L O,P F I K,N G K M],[k A A A,k A A B,k A A D,k A A I,k A A K,k L S L,k O L J,k L I F,k A A J,k F J M,k O J M,k E T J,k D I Q,k B D S,k E D B,k E O T,k L I S,k B D R,k F K L,k O J S]),
  ([N D F I,P D G L,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O K D,k O L J,k A Q D,k A Q G,k B T O,k L I F,k A A J,k A A L,k F J R,k I S F,k B T T,k F J M,k I S B,k B T M,k L M E,k D I Q,k B T S,k D A F,k G M K,k I T G,k L I Q,k J F B,k J I F,k K M I,k D R M,k F K F,k G K Q,k F L Q,k K R G,k D T F,k O L K,k B O E,k D Q T,k E F O,k E O Q,k F F B,k I F B,k I J K,k I M T,k G G K,k L L O,k F T E,k F O O,k D S E,k F G D,k F J D,k K A J,k K S L,k K J I,k J Q Q]), ([N I J M,N F I J],[k A A D,k O B T,k O D R,k E T T,k B G R,k B G T]),
  ([P F G I,P F L O,P I J M,N B D F,P D L O,P D G L,N F O Q],[k A A K,k A A O,k A A Q,k O B T,k O L J,k A A J,k F J R,k B G T,k D I Q,k B G R,k K R G,k O J I,k O L K]), ([N D E F,P D G K,P F I K,P D L O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k M F L,k O K D,k O L J,k B J Q,k A F B,k D R O,k D R Q,k D R R,k A A J,k A A L,k F J R,k B T T,k G M R,k K B F,k B B R,k D I Q,k G M I,k B T S,k D T D,k O J I,k J E S,k J R O,k L E G,k G J J,k F O M,k K J E,k I M R,k B D T,k E D B]),
  ([N B D G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O K D,k O L J,k B T O,k E A A,k L I F,k A A J,k A A L,k F J R,k B T T,k E L D,k F D M,k F J M,k B T M,k A S O,k L M E,k D I Q,k L M T,k G L A,k B T S,k A S R,k F S M,k A S L,k L I I,k J F B,k J I F,k O L L,k F E G,k G K Q,k A R F,k F L G,k G J Q,k B L M,k O L M,k B L L,k L I S,k F K L,k L M D,k E S E,k F D G,k O L Q,k A L I,k G F O,k G I E,k E B M,k E M I,k L J G,k F I E,k O J Q,k F O M,k I M Q,k I M S,k E O G,k D L D,k K Q S,k G T E,k O L O,k E L K]), ([],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k L S L,k M F L,k O B T,k O L J,k O L R,k B T O,k L I F,k A A J,k A A L,k F J R,k B M S,k A F D,k F M D,k B T M,k F I J,k D I Q,k L M T,k G E J,k E J S,k F M G,k L I L,k B D R,k L I S,k D S G,k F K L,k L M D,k E K L,k E S E,k L E G,k I T O,k F M I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))) (.node (.node (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.leaf rs18))) (.node (.node (.leaf rs19) (.leaf rs20)) (.node (.leaf rs21) (.leaf rs22)))) (.node (.node (.node (.leaf rs23) (.leaf rs24)) (.node (.leaf rs25) (.leaf rs26))) (.node (.node (.leaf rs27) (.leaf rs28)) (.node (.leaf rs29) (.leaf rs30)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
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
  have he10 : EvalCl fn [P K O Q] := ⟨P K O Q, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [P M Q R] := ⟨P M Q R, List.Mem.head _, p11.1⟩
  have he12 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p11.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1.main
