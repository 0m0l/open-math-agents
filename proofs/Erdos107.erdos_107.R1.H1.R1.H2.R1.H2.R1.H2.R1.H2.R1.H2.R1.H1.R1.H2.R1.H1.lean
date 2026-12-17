import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2096 original clauses, 341
learned clauses, 12329 unit-propagation hints, max 94 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [P D J K], [P B D F]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1T A B D F, .m3T A B D F, .m3F A B D I, .m1F A B D J, .m3F A B D M, .m2F A B E I, .m2F A B E J,
  .m2F A B E M, .m2F A B F J, .m1F A B J M, .m1F A B J Q, .m3F A D E F, .m2F A D E J, .m2F A D F J, .m1F A D J M,
  .m2F A D J M, .m3F A D J M, .m2F A D J Q, .m3F A D J Q, .m2F A E J M, .m3F A E J M, .m2F A F J M, .m3F A F J M,
  .m3F A J M O, .m3F A J M Q, .m3F A J O Q, .m3F A M O Q, .m2T B D E F, .m3T B D E G, .m1T B D E I, .m2F B D E I
]
private def sp1 : List (OrigSpec) := [
  .m3T B D E I, .m1T B D E J, .m3T B D E J, .m1T B D E M, .m3T B D E M, .m1T B D F G, .m3T B D F G, .m3T B D F I,
  .m1T B D F J, .m3T B D F J, .m3T B D F M, .m3T B D G L, .m3F B D I O, .m1F B D J M, .m2F B D J M, .m3F B D J M,
  .m1F B D J Q, .m2F B D J Q, .m3F B D J Q, .m2F B D J R, .m3F B D J R, .m3F B D K M, .m3T B F G K, .m2F B F J M,
  .m3F B F J M, .m2F B F J Q, .m3F B F J Q, .m1F B J K M, .m3F B J M Q, .m3T B J Q R, .m3T B K M O, .m3F B M O Q
]
private def sp2 : List (OrigSpec) := [
  .m1F D E F G, .m2T D E F G, .m1F D E F I, .m3F D E F I, .m3T D E F K, .m1F D E F M, .m3F D E F M, .m3T D E F R,
  .m1F D E G I, .m2F D E I K, .m3F D E I K, .m2F D E I M, .m2F D E I Q, .m2F D E J K, .m3F D E J K, .m2F D E J M,
  .m3F D E J M, .m2F D E J O, .m2F D E J Q, .m1F D E K M, .m1F D E K O, .m1F D E K Q, .m1F D E K R, .m2F D E M O,
  .m2F D E Q S, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m1T D F G J, .m2F D F G J, .m1F D F G K, .m3T D F G K
]
private def sp3 : List (OrigSpec) := [
  .m3T D F G L, .m3F D F G O, .m1F D F I K, .m2F D F I K, .m3T D F I M, .m3T D F I O, .m2F D F J K, .m3F D F J K,
  .m1T D F J M, .m2F D F J M, .m3F D F J M, .m1F D F J Q, .m2F D F J Q, .m3F D F J Q, .m2F D F J S, .m1T D F K L,
  .m1F D F K M, .m2F D F K M, .m3F D F K M, .m1F D F K O, .m2F D F K Q, .m3F D F K Q, .m2F D F K R, .m3F D F K R,
  .m2F D F M O, .m3F D F M O, .m2F D F M Q, .m2F D G I K, .m2T D G I K, .m3T D G I L, .m3T D G K L, .m2F D G K M
]
private def sp4 : List (OrigSpec) := [
  .m3F D G K M, .m2F D G K O, .m3F D G K O, .m1F D I J Q, .m3T D I K L, .m1F D I K M, .m2F D I K M, .m3F D I K M,
  .m2F D I K O, .m3F D I K O, .m2F D I M O, .m2T D J K L, .m3T D J K L, .m3T D J K M, .m3T D J K Q, .m1T D J K R,
  .m3T D J K S, .m2F D J M O, .m3F D J M O, .m1T D J M Q, .m2F D J M Q, .m3F D J M Q, .m3T D J M Q, .m3F D J M R,
  .m3F D J O Q, .m3F D J Q R, .m3F D J Q S, .m3T D K M O, .m3T D K O R, .m3F D M O Q, .m3F D M R S, .m1F E F G I
]
private def sp5 : List (OrigSpec) := [
  .m1T E F G I, .m2F E F G I, .m3F E F G I, .m2T E F G L, .m1F E F I J, .m1F E F I K, .m1T E F I K, .m3T E F I K,
  .m2T E F I L, .m3F E F I M, .m3F E F J K, .m3F E F J L, .m1F E F J M, .m1T E F J M, .m2F E F J M, .m3F E F J M,
  .m3F E F J Q, .m2T E F J R, .m2T E F K L, .m1F E F K M, .m3F E F K M, .m2F E F K R, .m2F E F M Q, .m1F E G I J,
  .m3T E G I L, .m2T E G L R, .m3T E G L R, .m2T E I J K, .m2T E I K L, .m1T E I K O, .m3F E I K S, .m1T E I R S
]
private def sp6 : List (OrigSpec) := [
  .m2T E J K L, .m3T E J K L, .m3F E J K M, .m1T E J K O, .m3F E J L M, .m2T E J M O, .m3F E J M Q, .m2T E J O R,
  .m2T E J Q R, .m3T E K M O, .m2T E K M R, .m2T E K R S, .m3T E K R S, .m3F E M O Q, .m2T E M O R, .m1F F G I J,
  .m1F F G I K, .m3F F G I K, .m1F F G I L, .m3F F G I L, .m2F F G I M, .m1F F G I O, .m3F F G I O, .m2F F G J M,
  .m1T F G K M, .m1T F G K O, .m3T F G K O, .m2F F G K Q, .m1F F G L O, .m2F F G L O, .m2T F G L O, .m3F F G L O
]
private def sp7 : List (OrigSpec) := [
  .m3T F G L O, .m2T F I J K, .m2T F I K L, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m1T F I K O, .m2F F I K O,
  .m3F F I K O, .m2F F I K Q, .m1T F I K R, .m2T F I L O, .m3T F I L O, .m2T F I L R, .m1T F I M O, .m2F F I M O,
  .m2T F I O R, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m2T F J K M, .m3F F J K M, .m1F F J K Q, .m1F F J L M,
  .m3F F J L M, .m2T F J L O, .m2F F J M Q, .m3F F J M Q, .m3T F J O R, .m2T F J Q R, .m3F F J R S, .m2T F J S T
]
private def sp8 : List (OrigSpec) := [
  .m3T F J S T, .m2F F K L M, .m2F F K L O, .m3F F K L O, .m1F F K M O, .m2T F K M O, .m3T F K M O, .m3F F K M Q,
  .m3T F K O Q, .m3F F K O R, .m3T F K O R, .m2T F K R S, .m3T F K R S, .m3T F L M O, .m3T F L O Q, .m3T F L O R,
  .m3F F M O Q, .m2T F M O R, .m3T F M O S, .m3T F O Q R, .m1F G I J K, .m2T G I J K, .m1F G I J M, .m3F G I J M,
  .m1F G I J O, .m2T G I K L, .m3T G I K L, .m1T G I K M, .m2F G I K M, .m3F G I K M, .m1T G I K O, .m2T G I K O
]
private def sp9 : List (OrigSpec) := [
  .m3T G I K O, .m1T G I K Q, .m1T G I K R, .m1T G I K S, .m1F G I L O, .m1T G I L O, .m2T G I L O, .m1T G I L R,
  .m2T G I L R, .m1T G I M O, .m2T G I M O, .m3T G I M O, .m1T G I M R, .m1T G I M S, .m3T G I M S, .m1F G I O Q,
  .m2T G I O R, .m2T G I O S, .m3T G I O S, .m2T G I Q R, .m3T G I Q R, .m2T G I R S, .m2T G J K L, .m3T G J K L,
  .m2F G J K M, .m1T G J L O, .m2F G J L O, .m2T G J L O, .m2F G K L O, .m1T G K M O, .m2T G K M O, .m3T G K M O
]
private def sp10 : List (OrigSpec) := [
  .m3T G K M Q, .m2T G K M R, .m3T G K M R, .m2T G K O R, .m3T G K O R, .m2T G L M O, .m3T G L M O, .m1F G L O R,
  .m3T G L O R, .m2T G L O S, .m3T G L O S, .m3F G M O Q, .m1T G M O R, .m1T G O Q R, .m3T G O Q R, .m2T I J K L,
  .m3T I J K L, .m2T I J K M, .m1T I J K O, .m1F I J L O, .m2T I J L O, .m2T I J M O, .m2T I J O R, .m2T I J O S,
  .m1T I K L M, .m2F I K L M, .m2F I K L O, .m1F I K M O, .m2T I K M O, .m3F I K M O, .m1F I K M Q, .m2F I K M Q
]
private def sp11 : List (OrigSpec) := [
  .m3F I K M Q, .m1F I K M R, .m2F I K M S, .m3F I K M S, .m2F I K M T, .m3F I K M T, .m1F I K O Q, .m3F I K O Q,
  .m1F I K O R, .m3T I K O R, .m3T I K O S, .m1F I K Q R, .m2T I K Q R, .m2F I K Q S, .m2F I K R S, .m2T I K R S,
  .m2T I L M O, .m1F I L O Q, .m2F I L O Q, .m1F I L O R, .m2F I L O T, .m1F I L Q R, .m2F I M O Q, .m3F I M O Q,
  .m3F I M O R, .m1F I M Q R, .m2F I M R S, .m3T I O Q R, .m3F I O Q T, .m1T I O R T, .m1T J K L M, .m1T J K L O
]
private def sp12 : List (OrigSpec) := [
  .m1F J K M O, .m2T J K M O, .m1F J K M Q, .m2F J K M Q, .m1F J K M R, .m2F J K M R, .m2F J K M S, .m2F J K M T,
  .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m1F J K O R, .m2F J K O T, .m1F J K Q R, .m1T J K Q R, .m2F J K Q R,
  .m2F J K Q S, .m3F J K Q S, .m2F J K Q T, .m2F J K R S, .m2T J L M O, .m1F J M O Q, .m2F J M O Q, .m2T J M O Q,
  .m3F J M O Q, .m1F J M O R, .m3F J M O T, .m1F J M Q R, .m2F J M Q R, .m2T J M Q R, .m3T J M Q R, .m1F J M Q S
]
private def sp13 : List (OrigSpec) := [
  .m1T J M Q S, .m2F J M Q S, .m2F J M Q T, .m3F J M Q T, .m3F J M R T, .m2F J M S T, .m2T J M S T, .m3F J M S T,
  .m1T J O Q R, .m2F J O R S, .m2F J Q R S, .m3F J Q R S, .m2F J Q S T, .m3F J Q S T, .m2T J R S T, .m3T J R S T,
  .m2F K L M S, .m2F K L O Q, .m2F K L O R, .m2F K L O T, .m2F K L Q R, .m2F K L Q T, .m2F K L R S, .m1F K M O Q,
  .m2F K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m2T K M Q R, .m3T K M Q R, .m1F K O Q R, .m2T K O Q R
]
private def sp14 : List (OrigSpec) := [
  .m3T K O Q R, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m3T K O R S, .m2T K O R T, .m3T K O R T, .m2F K O S T,
  .m2T K O S T, .m2T K Q R S, .m3F K Q S T, .m3T K Q S T, .m3T K R S T, .m1T L M O R, .m1T L O Q R, .m3T L O Q R,
  .m1T L O Q T, .m3T L O Q T, .m3T L O R S, .m1T L O R T, .m2T L O R T, .m3F L O R T, .m3T L O R T, .m3T L O S T,
  .m2F L Q R T, .m3T L R S T, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O Q T, .m3F M O Q T, .m2F M O R T
]
private def sp15 : List (OrigSpec) := [
  .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m1F M Q R T, .m2F M Q S T, .m2T M Q S T,
  .m3F M Q S T, .m1T O Q R S, .m2T O Q R S, .m3T O Q R S, .m1T O Q R T, .m2T O Q R T, .m3T O Q R T, .m2F O Q S T,
  .m2T O Q S T, .m3F O Q S T, .m1F O R S T, .m1T O R S T, .m2F O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T,
  .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E L
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F K, .k5 A B D F L, .k5 A B D J K, .k5 A B D K L, .k5 A B E G K, .k5 A B E G L,
  .k5 A B E G O, .k5 A B E I L, .k5 A B E K L, .k5 A B E L R, .k5 A B F G L, .k5 A B F I L, .k5 A B F K L, .k5 A B J K L,
  .k5 A D E F G, .k5 A D E F L, .k5 A D E G L, .k5 A D E G O, .k5 A D F G L, .k5 A D F I L, .k5 A D F K L, .k5 A D F L O,
  .k5 A D F L R, .k5 A D J K L, .k5 A E F G L, .k5 A E F K L, .k5 A E F L O, .k5 A E F R S, .k5 A E G K L, .k5 A E G L O
]
private def sp17 : List (OrigSpec) := [
  .k5 A E G O R, .k5 A E G R S, .k5 A F G K L, .k5 A F G K O, .k5 A F G L O, .k5 A F G R S, .k5 A F J K L, .k5 A G I K L,
  .k5 A I J K L, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F O, .k5 B D E F R,
  .k5 B D E G I, .k5 B D E G L, .k5 B D E G O, .k5 B D E I L, .k5 B D E J M, .k5 B D E K L, .k5 B D E M O, .k5 B D E M Q,
  .k5 B D E M R, .k5 B D E O R, .k5 B D E Q R, .k5 B D F G K, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F G Q
]
private def sp18 : List (OrigSpec) := [
  .k5 B D F I K, .k5 B D F I L, .k5 B D F I M, .k5 B D F I O, .k5 B D F I Q, .k5 B D F I R, .k5 B D F J Q, .k5 B D F J S,
  .k5 B D F K L, .k5 B D F K M, .k5 B D F K O, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L O, .k5 B D F L R, .k5 B D F M O,
  .k5 B D F M Q, .k5 B D F O R, .k5 B D F Q R, .k5 B D F S T, .k5 B D G I K, .k5 B D G I L, .k5 B D G I R, .k5 B D G K L,
  .k5 B D G L O, .k5 B D G L R, .k5 B D G O S, .k5 B D I K L, .k5 B D I L R, .k5 B D J K L, .k5 B D J M O, .k5 B D J Q R
]
private def sp19 : List (OrigSpec) := [
  .k5 B D K Q R, .k5 B D L O R, .k5 B D M Q R, .k5 B E F G L, .k5 B E F K L, .k5 B E F K R, .k5 B E F L O, .k5 B E G K L,
  .k5 B E G L O, .k5 B E G L R, .k5 B E G O S, .k5 B E I K L, .k5 B E I L O, .k5 B F G K L, .k5 B F G K O, .k5 B F G L O,
  .k5 B F I K L, .k5 B F K R S, .k5 B G I K O, .k5 B I J K L, .k5 B J M Q R, .k5 B J Q R T, .k5 B K O R S, .k5 D G I K L,
  .k5 D G I K O, .k5 D G L O S, .k5 D I J K L, .k5 D I L O T, .k5 D I M O R, .k5 D J K M O, .k5 D J K M Q, .k5 D J K M T
]
private def sp20 : List (OrigSpec) := [
  .k5 D J K O R, .k5 D J K Q R, .k5 D J K R S, .k5 D J L O R, .k5 D J M O R, .k5 D J M O T, .k5 D J M Q R, .k5 D J M R S,
  .k5 D J O Q R, .k5 D J O R S, .k5 D J O R T, .k5 D J Q R S, .k5 D J Q R T, .k5 D J Q S T, .k5 D J R S T, .k5 D K M O R,
  .k5 D K M O S, .k5 D K M Q R, .k5 D K O Q R, .k5 D K O R S, .k5 D K O R T, .k5 D K R S T, .k5 D M Q R S, .k5 E F G K L,
  .k5 E F G K O, .k5 E F G L O, .k5 E F G L R, .k5 E F G M O, .k5 E F G O R, .k5 E F G O S, .k5 E F G Q R, .k5 E F G R S
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I K L, .k5 E F I K R, .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F I O S, .k5 E F I Q R,
  .k5 E F I R S, .k5 E F J K L, .k5 E F J M O, .k5 E F J O R, .k5 E F K M O, .k5 E F K M R, .k5 E F K O R, .k5 E F K O S,
  .k5 E F K O T, .k5 E F K Q R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L M O, .k5 E F L O R, .k5 E F L O S, .k5 E F L O T,
  .k5 E F L Q R, .k5 E F L R S, .k5 E F M O R, .k5 E F O Q R, .k5 E F O R S, .k5 E G I K L, .k5 E G I K O, .k5 E G I K R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G I L O, .k5 E G I M O, .k5 E G J K L, .k5 E G K M O, .k5 E G K O R, .k5 E G K R S, .k5 E G L M O, .k5 E G L O R,
  .k5 E G L O S, .k5 E G L O T, .k5 E G L Q R, .k5 E G L R S, .k5 E G M O R, .k5 E G O Q R, .k5 E G O R T, .k5 E I J K L,
  .k5 E I K M R, .k5 E I K Q R, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L R T, .k5 E I O Q R, .k5 E J O Q R,
  .k5 E K M O R, .k5 E K M Q R, .k5 E K M R S, .k5 E K O Q R, .k5 E K O Q T, .k5 E K O R S, .k5 E K O R T, .k5 E L O Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 E L O R S, .k5 E L O R T, .k5 E L O S T, .k5 E L R S T, .k5 E M O Q R, .k5 F G K M O, .k5 F G K O R, .k5 F G K O S,
  .k5 F G K Q R, .k5 F G K Q S, .k5 F G K R S, .k5 F G L M O, .k5 F G L O R, .k5 F G L O S, .k5 F G L O T, .k5 F G L Q R,
  .k5 F G L Q S, .k5 F G L R S, .k5 F G O Q R, .k5 F G O R S, .k5 F I J K L, .k5 F I J M S, .k5 F I K O R, .k5 F I K Q S,
  .k5 F I L O S, .k5 F I L O T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F I O R S, .k5 F J M O R, .k5 F J M O S
]
private def sp24 : List (OrigSpec) := [
  .k5 F J M O T, .k5 F J M Q R, .k5 F J O Q R, .k5 F J Q S T, .k5 F J R S T, .k5 F K M O R, .k5 F K M O S, .k5 F K M Q R,
  .k5 F K M R S, .k5 F K O Q R, .k5 F K O Q T, .k5 F K O R S, .k5 F K O R T, .k5 F K Q R S, .k5 F L M O R, .k5 F L O Q R,
  .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q S T, .k5 F L R S T, .k5 F O Q R S, .k5 F O Q R T, .k5 F O R S T,
  .k5 G I J K L, .k5 G I J Q R, .k5 G I J Q S, .k5 G I K M O, .k5 G I K M S, .k5 G I K O R, .k5 G I K O S, .k5 G I K O T
]
private def sp25 : List (OrigSpec) := [
  .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I K R T, .k5 G I K S T, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T,
  .k5 G I L Q R, .k5 G I L R S, .k5 G I L R T, .k5 G I L S T, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R,
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T, .k5 G I Q R S, .k5 G I R S T, .k5 G J O Q R,
  .k5 G K M O R, .k5 G K M O S, .k5 G K M O T, .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S, .k5 G K M S T, .k5 G K O Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 G K O R S, .k5 G K O R T, .k5 G K O S T, .k5 G K Q R S, .k5 G K Q R T, .k5 G K R S T, .k5 G L M O R, .k5 G L M R S,
  .k5 G L M S T, .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L R S T, .k5 G M O Q R, .k5 G M Q R S,
  .k5 G M R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R,
  .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R
]
private def sp27 : List (OrigSpec) := [
  .k5 I J K Q R, .k5 I J L M O, .k5 I J L O S, .k5 I J L O T, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M R S,
  .k5 I J O Q R, .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R,
  .k5 I K O Q R, .k5 I K O R S, .k5 I K O R T, .k5 I K Q R S, .k5 I K R S T, .k5 I L M O R, .k5 I L O Q R, .k5 I L O R S,
  .k5 I L O R T, .k5 I M O Q R, .k5 I O Q R S, .k5 I O Q R T, .k5 J L O Q R, .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T
]
private def sp28 : List (OrigSpec) := [
  .k5 J M R S T, .k5 J O Q R S, .k5 J O Q R T, .k5 J Q R S T, .k5 K M O Q R, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S,
  .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T,
  .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T,
  .k5 M O Q R S, .k5 M O Q R T, .k5 O Q R S T, .k6 A B D G I J, .k6 A B D G J M, .k6 A B D I J M, .k6 A B D I J O, .k6 A B D I J Q
]
private def sp29 : List (OrigSpec) := [
  .k6 A B D I J R, .k6 A B D I J S, .k6 A B D I J T, .k6 A B D I K M, .k6 A B D I K O, .k6 A B D I M Q, .k6 A B D I M S, .k6 A B D I M T,
  .k6 A B D I O Q, .k6 A B D I Q R, .k6 A B D I Q T, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T,
  .k6 A B D J O Q, .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T,
  .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D Q R S
]
private def sp30 : List (OrigSpec) := [
  .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F I J, .k6 A B E F J M, .k6 A B E F J Q, .k6 A B E F J S, .k6 A B E F J T, .k6 A B E F M Q,
  .k6 A B E G I J, .k6 A B F G I J, .k6 A B J M O Q, .k6 A B J M Q R, .k6 A B J M Q T, .k6 A B J M R S, .k6 A B J Q R S, .k6 A B J Q S T,
  .k6 A B M Q R S, .k6 A B M R S T, .k6 A B Q R S T, .k6 A D E F J M, .k6 A D E G I J, .k6 A D E K M Q, .k6 A D F G I J, .k6 A D F K M Q,
  .k6 A D F K O Q, .k6 A D F M O Q, .k6 A D J M O Q, .k6 A D J M Q R, .k6 A D J M Q S, .k6 A D J M Q T, .k6 A D J M R S, .k6 A D J M R T
]
private def sp31 : List (OrigSpec) := [
  .k6 A D J M S T, .k6 A D J O Q T, .k6 A D J O R T, .k6 A D J Q R S, .k6 A D J Q R T, .k6 A D J Q S T, .k6 A D J R S T, .k6 A D M O Q T,
  .k6 A D M O R S, .k6 A D M O R T, .k6 A D M O S T, .k6 A D M R S T, .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F I J M, .k6 A E F I J Q,
  .k6 A E F I J T, .k6 A E F I K M, .k6 A E F I M Q, .k6 A E F I O Q, .k6 A E F J M Q, .k6 A E F J M S, .k6 A E F J M T, .k6 A E F J O Q,
  .k6 A E F J Q R, .k6 A E F M O Q, .k6 A E F M Q T, .k6 A E F Q R S, .k6 A E F Q R T, .k6 A E F Q S T, .k6 A E G I J S, .k6 A E I M O Q
]
private def sp32 : List (OrigSpec) := [
  .k6 A E J M O Q, .k6 A E J M Q T, .k6 A E J O Q T, .k6 A E J Q R S, .k6 A E M O Q T, .k6 A E M O R S, .k6 A E M Q S T, .k6 A F G I J M,
  .k6 A F G I J Q, .k6 A F G I J R, .k6 A F G I J T, .k6 A F J O Q T, .k6 A F J Q R S, .k6 A F J Q S T, .k6 A F J R S T, .k6 A F M Q R S,
  .k6 A F Q R S T, .k6 A G I J O Q, .k6 A I J Q R S, .k6 A J M O Q T, .k6 A J M O R S, .k6 A J M O R T, .k6 A J M Q R S, .k6 A J M Q S T,
  .k6 A J M R S T, .k6 A J O R S T, .k6 A J Q R S T, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I K M T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D I K O Q, .k6 B D I K Q T, .k6 B D J M O Q, .k6 B D J Q R T, .k6 B D J Q S T, .k6 B D K M Q R, .k6 B D K M Q S, .k6 B D M Q S T,
  .k6 B E F I J Q, .k6 B E G I J S, .k6 B E I M O Q, .k6 B E J K M Q, .k6 B E J L O Q, .k6 B E J M O Q, .k6 B E J Q R S, .k6 B F G I J S,
  .k6 B F G K M Q, .k6 B F G K O Q, .k6 B F I K M Q, .k6 B F I K M S, .k6 B F J K O Q, .k6 B F J L O Q, .k6 B F J L O T, .k6 B F J Q R S,
  .k6 B J K O R S, .k6 B J K O R T, .k6 B J M O R T, .k6 B J Q R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E F G I J, .k6 D E F I J M
]
private def sp34 : List (OrigSpec) := [
  .k6 D E F I J Q, .k6 D E F I J R, .k6 D E F I J S, .k6 D E F I J T, .k6 D E F I K M, .k6 D E F I M T, .k6 D E F J M Q, .k6 D E F J M T,
  .k6 D E F J O Q, .k6 D E F J Q R, .k6 D E F J Q S, .k6 D E F J Q T, .k6 D E F J R S, .k6 D E F J S T, .k6 D E F K M Q, .k6 D E F K M S,
  .k6 D E F K M T, .k6 D E F K O Q, .k6 D E F K O T, .k6 D E F M O Q, .k6 D E F M Q S, .k6 D E F M R S, .k6 D E G I J M, .k6 D E G I J O,
  .k6 D E G I J Q, .k6 D E G I J S, .k6 D E G I J T, .k6 D E G I R T, .k6 D E G J M T, .k6 D E G J Q T, .k6 D E I M O Q, .k6 D E I M Q T
]
private def sp35 : List (OrigSpec) := [
  .k6 D E J Q S T, .k6 D E K O Q T, .k6 D E K O R T, .k6 D E M Q R S, .k6 D E Q R S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q,
  .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K M, .k6 D F G I K O, .k6 D F G I L M, .k6 D F G I L O, .k6 D F G I M Q,
  .k6 D F G I O Q, .k6 D F G I O T, .k6 D F G J K M, .k6 D F G J M T, .k6 D F G J Q R, .k6 D F G K M Q, .k6 D F G K O Q, .k6 D F G K O T,
  .k6 D F G K S T, .k6 D F G L O Q, .k6 D F G L O T, .k6 D F G M O R, .k6 D F G M S T, .k6 D F I K M Q, .k6 D F I K M S, .k6 D F I K M T
]
private def sp36 : List (OrigSpec) := [
  .k6 D F I K O Q, .k6 D F I K R S, .k6 D F I L O Q, .k6 D F I L O T, .k6 D F K M O Q, .k6 D F K O Q T, .k6 D F K O R S, .k6 D F K O R T,
  .k6 D F K Q R S, .k6 D F K R S T, .k6 D F M O Q S, .k6 D F M O Q T, .k6 D F M O R S, .k6 D F M O R T, .k6 D F Q R S T, .k6 D G I K O Q,
  .k6 D G K M O Q, .k6 D I K M O Q, .k6 D I K M O S, .k6 D I K O Q T, .k6 D I K O R S, .k6 D I M O R S, .k6 D I Q R S T, .k6 D J M Q R T,
  .k6 D J M R S T, .k6 D J Q R S T, .k6 D M O Q S T, .k6 D M Q R S T, .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R
]
private def sp37 : List (OrigSpec) := [
  .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K M, .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I O Q, .k6 E F G J L M, .k6 E F G J L O,
  .k6 E F G L O Q, .k6 E F G L O T, .k6 E F K O R T, .k6 E J M O R S, .k6 E J M Q R T, .k6 E M O Q S T, .k6 E M Q R S T, .k6 F G I J M O,
  .k6 F G I J M Q, .k6 F G I J M R, .k6 F G I J M T, .k6 F G I J O Q, .k6 F G I J Q R, .k6 F G I J Q S, .k6 F G I J Q T, .k6 F G I J S T,
  .k6 F G I K M S, .k6 F G I K M T, .k6 F G I K O Q, .k6 F G I L O Q, .k6 F G I L O T, .k6 F G J L O Q, .k6 F G J Q R S, .k6 F G K O Q T
]
private def sp38 : List (OrigSpec) := [
  .k6 F G K O R T, .k6 F I K M O Q, .k6 F I K R S T, .k6 F I L O Q T, .k6 F J K Q S T, .k6 F J M O R S, .k6 F K O R S T, .k6 F L O R S T,
  .k6 F M O Q S T, .k6 F M Q R S T, .k6 G M Q R S T, .k6 I K M O Q T, .k6 I K M O R S, .k6 I K M O R T, .k6 I K M Q R S, .k6 I K M R S T,
  .k6 I K O R S T, .k6 I M Q R S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J M O Q S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L O Q S T,
  .k6 K L O R S T, .k6 K L Q R S T, .j44 A I B D E F, .j44 A I D E B F, .j44 A I D E F G, .j44 A I D F B E, .j44 A I D F E G, .j35 A J B E F I
]
private def sp39 : List (OrigSpec) := [
  .j35 A J B F G I, .j35 A M B B D J, .j35 A M E B D J, .j35 A M F B D J, .j35 A M J B D I, .j35 A M J B D K, .j35 A M J B E F, .j35 A M J D E K,
  .j35 A M J D F K, .j35 A M J E F I, .j35 A O M B D J, .j35 A O M E G K, .j35 A O M F G K, .j35 A Q B B D J, .j35 A Q B D J M, .j35 A Q F B D J,
  .j35 A Q J B D I, .j35 A Q J B D O, .j35 A Q J E F I, .j35 A Q M B D J, .j35 A Q M D J M, .j35 A Q M D J O, .j44 B I D E F G, .j44 B I D F E G,
  .j44 B J D E F I, .j44 B J D E G I, .j44 B L D F E G, .j44 B L D F E J, .j44 B L D F F J, .j44 B L D G E J, .j44 B M D E E J, .j44 B M D F D J
]
private def sp40 : List (OrigSpec) := [
  .j44 B M D F E J, .j44 B M D I E F, .j44 B M D I E K, .j44 B M D I F K, .j35 B M D E F I, .j35 B M D F J K, .j35 B M D F J L, .j35 B M J D I K,
  .j35 B M J E F I, .j44 B O D E F K, .j44 B O D K E G, .j44 B O D K E L, .j35 B O M F G K, .j35 B O M F J L, .j44 B Q D E E J, .j44 B Q D F D J,
  .j44 B Q D F F J, .j44 B Q D F I J, .j44 B Q J M F J, .j35 B Q D E F M, .j35 B Q D E K M, .j35 B Q J D K M, .j35 B Q J D K O, .j35 B Q J E F M,
  .j35 B Q J E G I, .j35 B Q J E G K, .j35 B Q M D I K, .j35 B Q M E I K, .j35 B Q M E I O, .j35 B Q M F I K, .j35 B R M E I K, .j35 B R Q D I K
]
private def sp41 : List (OrigSpec) := [
  .j35 B R Q E I K, .j35 B R Q F J O, .j44 B S D E I J, .j35 D J E F G I, .j35 D J F E G I, .j35 D J G E F I, .j44 D K I J E F, .j35 D K J E F I,
  .j35 D K J E F J, .j35 D K J E G I, .j35 D K J F G I, .j44 D L I K E F, .j44 D L I K E J, .j44 D L I K F J, .j44 D L I K G J, .j44 D L J K E F,
  .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K F J, .j44 D L J K F K, .j44 D L J K G I,
  .j44 D L J K G J, .j44 D L J K G K, .j44 D L J K I K, .j35 D L J E F I, .j35 D L J E F J, .j35 D L J E G I, .j35 D L J F G I, .j44 D M J K I K
]
private def sp42 : List (OrigSpec) := [
  .j35 D M I E F K, .j35 D M I F G K, .j35 D M J E F G, .j35 D M J E F I, .j35 D M J E F K, .j35 D M J E G I, .j35 D M J E G K, .j35 D M J E I K,
  .j35 D M J E J K, .j35 D M J F G I, .j35 D M J F G K, .j35 D M J F I K, .j35 D M J F J K, .j35 D M J G I J, .j35 D M J G I K, .j44 D O I K E L,
  .j44 D O I K F G, .j44 D O I K F I, .j44 D O I K F L, .j44 D O I K G L, .j44 D O I M E K, .j44 D O I M F G, .j44 D O I M F L, .j44 D O I M G K,
  .j44 D O I M G L, .j44 D O J K E F, .j44 D O J K E L, .j44 D O J K F G, .j44 D O J K F L, .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M E F
]
private def sp43 : List (OrigSpec) := [
  .j44 D O J M E K, .j44 D O J M F G, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M G K, .j44 D O J M G L, .j44 D O J M I J, .j44 D O J M I K,
  .j44 D O K M E L, .j44 D O K M F L, .j35 D O J E F I, .j35 D O J E F K, .j35 D O J E G I, .j35 D O J E G K, .j35 D O J E I K, .j35 D O J F G I,
  .j35 D O J F G K, .j35 D O J F G L, .j35 D O J F I K, .j35 D O M E F J, .j35 D O M E F K, .j35 D O M E F M, .j35 D O M E G I, .j35 D O M E I J,
  .j35 D O M E J K, .j35 D O M F G I, .j35 D O M F G K, .j35 D O M F I K, .j35 D O M F J K, .j35 D O M G I J, .j35 D O M G I K, .j44 D Q I K L O
]
private def sp44 : List (OrigSpec) := [
  .j44 D Q I M E K, .j44 D Q I M F G, .j44 D Q I M F L, .j44 D Q I M G L, .j44 D Q J K F G, .j44 D Q J K F J, .j44 D Q J K F L, .j44 D Q J K G L,
  .j44 D Q J K G O, .j44 D Q J M F G, .j44 D Q J M F L, .j44 D Q J M F O, .j44 D Q J M G K, .j44 D Q J M G L, .j35 D Q I F G M, .j35 D Q I F L M,
  .j35 D Q I G L M, .j35 D Q J E F I, .j35 D Q J E F J, .j35 D Q J E F K, .j35 D Q J E F M, .j35 D Q J E F O, .j35 D Q J E G K, .j35 D Q J E G M,
  .j35 D Q J E I K, .j35 D Q J E I M, .j35 D Q J E I O, .j35 D Q J E J K, .j35 D Q J E J O, .j35 D Q J E K M, .j35 D Q J E K O, .j35 D Q J E M O
]
private def sp45 : List (OrigSpec) := [
  .j35 D Q J F G I, .j35 D Q J F G K, .j35 D Q J F G M, .j35 D Q J F G O, .j35 D Q J F I K, .j35 D Q J F I M, .j35 D Q J F I O, .j35 D Q J F J K,
  .j35 D Q J F J O, .j35 D Q J F K M, .j35 D Q J F K O, .j35 D Q J F L M, .j35 D Q J F L O, .j35 D Q J F M O, .j35 D Q J G I J, .j35 D Q J G I K,
  .j35 D Q J G I O, .j35 D Q J G K M, .j35 D Q J G K O, .j35 D Q J G L M, .j35 D Q J G L O, .j35 D Q J I K M, .j35 D Q J I K O, .j35 D Q J I M O,
  .j35 D Q M E F J, .j35 D Q M E F K, .j35 D Q M E F O, .j35 D Q M E J O, .j35 D Q M E M O, .j35 D Q M F G I, .j35 D Q M F I O, .j35 D Q M F J K
]
private def sp46 : List (OrigSpec) := [
  .j35 D Q M F K O, .j35 D Q M G I J, .j35 D Q M I J M, .j44 D R I K F L, .j44 D R I M F O, .j44 D R I M G L, .j44 D R I O F K, .j44 D R I O G K,
  .j44 D R I Q F G, .j44 D R I Q F K, .j44 D R I Q F L, .j44 D R I Q G K, .j44 D R I Q G L, .j44 D R J K F I, .j44 D R J K F K, .j44 D R J K G I,
  .j44 D R J M E K, .j44 D R J M F G, .j44 D R J M F K, .j44 D R J M F L, .j44 D R J M G L, .j44 D R J O E F, .j44 D R J O E I, .j44 D R J O E K,
  .j44 D R J O F I, .j44 D R J O F K, .j44 D R J O G K, .j44 D R J O I J, .j44 D R J Q E G, .j44 D R J Q E J, .j44 D R J Q F G, .j44 D R J Q F I
]
private def sp47 : List (OrigSpec) := [
  .j44 D R J Q F J, .j44 D R J Q F K, .j44 D R J Q F L, .j44 D R J Q G K, .j44 D R J Q G L, .j44 D R K O E L, .j44 D R M O E M, .j44 D R M O F M,
  .j44 D R M Q F K, .j44 D R M Q J O, .j44 D R O Q F K, .j35 D R J E F I, .j35 D R J E F K, .j35 D R J E G I, .j35 D R J E G K, .j35 D R J E K M,
  .j35 D R J E K O, .j35 D R J E M O, .j35 D R J F G I, .j35 D R J F G O, .j35 D R J F K M, .j35 D R J F K O, .j35 D R J F K Q, .j35 D R J F L M,
  .j35 D R J G K Q, .j35 D R J G L M, .j35 D R J I K M, .j35 D R J I K O, .j35 D R J I K Q, .j35 D R M E F J, .j35 D R M E F K, .j35 D R M F I K
]
private def sp48 : List (OrigSpec) := [
  .j35 D R M F I Q, .j35 D R M F K Q, .j35 D R M I K O, .j35 D R M I K Q, .j35 D R Q E F J, .j35 D R Q E F K, .j35 D R Q E F M, .j35 D R Q E I M,
  .j35 D R Q E J K, .j35 D R Q E J O, .j35 D R Q F I K, .j35 D R Q F J K, .j35 D R Q F K M, .j35 D R Q F K O, .j35 D R Q F M O, .j35 D R Q I K O,
  .j44 D S J K K R, .j35 D S J E J R, .j35 D S J E K M, .j35 D S J E K R, .j35 D S J F G M, .j35 D S J F I Q, .j35 D S J F J R, .j35 D S J F K M,
  .j35 D S J F K O, .j35 D S J F K Q, .j35 D S J F K R, .j35 D S J F L M, .j35 D S J F M O, .j35 D S J F O R, .j35 D S J G I J, .j35 D S J G K Q
]
private def sp49 : List (OrigSpec) := [
  .j35 D S J G K R, .j35 D S J G L M, .j35 D S J G L Q, .j35 D S J I K M, .j35 D S J I K O, .j35 D S J I K Q, .j35 D S J I K R, .j35 D S J I M O,
  .j35 D S J I M Q, .j35 D S J I M R, .j35 D S J I O Q, .j35 D S J I O R, .j35 D S J K O R, .j35 D S M E F J, .j35 D S M F G I, .j35 D S M F I K,
  .j35 D S M F I Q, .j35 D S M F J R, .j35 D S M F K R, .j35 D S M F O R, .j35 D S M G I J, .j35 D S M I K Q, .j35 D S M I K R, .j35 D S Q E F J,
  .j35 D S Q F M O, .j35 D S Q F M R, .j35 D S Q I K O, .j35 D S R F K Q, .j44 D T J K F J, .j44 D T J S F J, .j44 D T J S I J, .j44 E L I K F G
]
private def sp50 : List (OrigSpec) := [
  .j44 E L I K G I, .j44 E L J K F G, .j44 E L J K G I, .j35 E L J F G I, .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L, .j35 E M J F I J,
  .j35 E M J F I K, .j35 E M J G I K, .j35 E M J G I L, .j35 E M J G J L, .j44 E O F K G L, .j44 E O F K I L, .j44 E O F M G K, .j44 E O F M G L,
  .j44 E O G K F L, .j44 E O I K F L, .j44 E O I K G L, .j44 E O I M F K, .j44 E O I M F L, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J M F G,
  .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G L, .j44 E O J M K L, .j44 E O K M F L, .j35 E O J F G K, .j35 E O J F G L, .j35 E O M F G I
]
private def sp51 : List (OrigSpec) := [
  .j35 E O M F G L, .j35 E O M G I J, .j44 E Q F I G O, .j44 E Q F K G O, .j44 E Q G K F O, .j44 E Q I K F L, .j44 E Q I K F O, .j44 E Q I K G O,
  .j44 E Q I L F O, .j44 E Q J K F O, .j44 E Q J M F O, .j44 E Q J M K L, .j44 E Q K M F L, .j44 E Q K M F O, .j35 E Q F G I J, .j35 E Q J F G I,
  .j35 E Q J F G O, .j35 E Q J F L O, .j35 E Q J G L O, .j35 E Q J I L O, .j35 E Q J K L O, .j35 E Q M F G O, .j35 E Q M G I J, .j44 E R F K G L,
  .j44 E R F K G O, .j44 E R F M G L, .j44 E R F O G K, .j44 E R G K F O, .j44 E R I K F L, .j44 E R I K F O, .j44 E R I M F L, .j44 E R I O F L
]
private def sp52 : List (OrigSpec) := [
  .j44 E R I Q G L, .j44 E R J M F K, .j44 E R J O F G, .j44 E R J O G L, .j44 E R J O I L, .j44 E R J Q F K, .j44 E R J Q G L, .j44 E R J Q I L,
  .j44 E R K M F O, .j44 E R K M G O, .j44 E R K O F L, .j44 E R K O G L, .j44 E R K Q F O, .j44 E R M O F L, .j44 E R M O G I, .j44 E R M O G L,
  .j35 E R J G L O, .j35 E R Q F L O, .j44 E S J M M Q, .j44 E S K O F R, .j35 E S Q G I J, .j44 E T J M K L, .j44 F L J K G I, .j44 F L J K G K,
  .j35 F M J G I J, .j35 F M J G I K, .j35 F M J G I L, .j35 F M J G J L, .j35 F M J G K L, .j35 F M K G I J, .j44 F O G K G I, .j44 F O I K G L
]
private def sp53 : List (OrigSpec) := [
  .j44 F O I L K L, .j44 F O I M G K, .j44 F O I M G L, .j44 F O J K G L, .j44 F O J K I L, .j44 F O J L G L, .j44 F O J M G I, .j44 F O J M G K,
  .j44 F O J M G L, .j44 F O J M I L, .j44 F O J M K L, .j44 F O K M G L, .j44 F O K M I L, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K,
  .j35 F O M G I L, .j35 F O M G K L, .j44 F Q I K G O, .j44 F Q I K L O, .j44 F Q I M G O, .j44 F Q I M L O, .j44 F Q J K G O, .j44 F Q J K I L,
  .j44 F Q J K L O, .j44 F Q J M G K, .j44 F Q J M G O, .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q J M L O, .j44 F Q K M G O
]
private def sp54 : List (OrigSpec) := [
  .j44 F Q K M L O, .j35 F Q I G L O, .j35 F Q J G I O, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q J G L O, .j35 F Q J I K M, .j35 F Q J I L O,
  .j35 F Q J K L O, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q M G I J, .j35 F Q M I K O, .j35 F Q M I L O, .j44 F R I K G L, .j44 F R I K G O,
  .j44 F R I M G I, .j44 F R I M G K, .j44 F R I M G L, .j44 F R I M G O, .j44 F R I M L O, .j44 F R I O G L, .j44 F R I Q G L, .j44 F R J K G L,
  .j44 F R J K I L, .j44 F R J M G I, .j44 F R J M G K, .j44 F R J M G O, .j44 F R J M I O, .j44 F R J M L O, .j44 F R J O G L, .j44 F R J O I L
]
private def sp55 : List (OrigSpec) := [
  .j44 F R J O K L, .j44 F R J Q G L, .j44 F R J Q G O, .j44 F R J Q I K, .j44 F R J Q I L, .j44 F R J Q I O, .j44 F R J Q L O, .j44 F R K M G L,
  .j44 F R K M G O, .j44 F R K M L O, .j44 F R K O G I, .j44 F R K O G L, .j44 F R K Q G O, .j44 F R K Q I O, .j44 F R K Q L O, .j44 F R M O G K,
  .j44 F R M O G L, .j44 F R M O I K, .j44 F R M O I L, .j44 F R M Q G K, .j44 F R M Q G L, .j44 F R M Q G O, .j44 F R M Q I K, .j44 F R M Q I L,
  .j44 F R M Q K O, .j44 F R O Q G K, .j44 F R O Q I K, .j35 F R J G L M, .j35 F R J G L O, .j35 F R J I K M, .j35 F R J I K O, .j35 F R J I L O
]
private def sp56 : List (OrigSpec) := [
  .j35 F R K G I J, .j35 F R K G I L, .j35 F R M G L O, .j35 F R Q G I J, .j35 F R Q G K O, .j35 F R Q I K M, .j35 F R Q I K O, .j35 F R Q I L O,
  .j44 F S J K I O, .j44 F S J K I R, .j44 F S J O I L, .j44 F S J Q I R, .j44 F S J R I K, .j44 F S K Q I O, .j44 F S K Q I R, .j44 F S K Q L O,
  .j44 F S K Q L R, .j44 F S K R I O, .j44 F S K R L O, .j44 F S M O I L, .j44 F S M O I R, .j44 F S M R I K, .j44 F S Q R I L, .j35 F S J G I J,
  .j35 F S J G L M, .j35 F S J G L O, .j35 F S J G L R, .j35 F S J G Q R, .j35 F S J I K M, .j35 F S J I L O, .j35 F S J I L R, .j35 F S J J M O
]
private def sp57 : List (OrigSpec) := [
  .j35 F S J K L R, .j35 F S J L O R, .j35 F S M G I J, .j35 F S Q G I J, .j44 F T I Q O R, .j44 F T J K O R, .j44 F T J S L O, .j44 F T R S L O,
  .j35 F T J G L O, .j44 G O I M K L, .j44 G O J M K L, .j44 G Q I K L O, .j44 G Q I M L O, .j44 G Q J M L O, .j44 G Q K M L O, .j35 G Q I K L O,
  .j35 G Q J K L O, .j44 G R I M L O, .j44 G R I Q K L, .j44 G R I Q K O, .j44 G R I Q L O, .j44 G R I Q M O, .j44 G R J M L O, .j44 G R J Q L O,
  .j44 G R K M J O, .j44 G R K M L O, .j44 G R K Q L O, .j44 G R L O I J, .j44 G R M Q L O, .j44 G S I K K R, .j44 G S I M O R, .j44 G S J M Q R
]
private def sp58 : List (OrigSpec) := [
  .j44 G S J Q L O, .j44 G S J Q L R, .j44 G S K M L R, .j44 G S K M O R, .j44 G S K M Q R, .j44 G S K Q L O, .j44 G S K Q L R, .j44 G S K R L O,
  .j44 G S L O I J, .j44 G S L O K L, .j44 G S M Q L R, .j44 G S M Q O R, .j44 G T I L L O, .j44 G T I M L O, .j44 G T J M R S, .j44 G T K M L O,
  .j44 G T K Q L O, .j44 G T L O I J, .j44 G T L O Q R, .j44 G T L R I J, .j44 G T M Q L O, .j44 G T M Q O R, .j44 G T M Q O S, .j44 G T M Q R S,
  .j44 G T M S L O, .j44 G T M S Q R, .j44 I Q J K L O, .j44 I Q J M K M, .j44 I Q J M K O, .j44 I Q J M L O, .j35 I Q J K M O, .j44 I R J M K O
]
private def sp59 : List (OrigSpec) := [
  .j44 I R J M K Q, .j44 I R J M L O, .j44 I R J O K M, .j44 I R J Q K M, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O,
  .j35 I R J K M O, .j35 I R J K M Q, .j35 I R Q K M O, .j44 I S J M K M, .j44 I S J M K R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J Q K M,
  .j44 I S J Q K O, .j44 I S J Q K R, .j44 I S J Q L O, .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R K M,
  .j44 I S J R K Q, .j44 I S J R L O, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S Q R L O, .j35 I S J K M Q
]
private def sp60 : List (OrigSpec) := [
  .j35 I S J K M R, .j35 I S J K O Q, .j35 I S J K O R, .j35 I S J K Q R, .j35 I S J L O R, .j35 I S J L Q R, .j35 I S J M O Q, .j35 I S J M O R,
  .j35 I S J M Q R, .j44 I T J K K M, .j44 I T J K O R, .j44 I T J M K M, .j44 I T J M L O, .j44 I T J M O Q, .j44 I T J M O R, .j44 I T J M O S,
  .j44 I T J M R S, .j44 I T J Q K M, .j44 I T J Q L O, .j44 I T J Q M O, .j44 I T J Q O R, .j44 I T J Q O S, .j44 I T J Q R S, .j44 I T J R M Q,
  .j44 I T J S K M, .j44 I T J S K O, .j44 I T J S K Q, .j44 I T J S L O, .j44 I T J S M Q, .j44 I T J S M R, .j44 I T J S Q R, .j44 I T J S Q S
]
private def sp61 : List (OrigSpec) := [
  .j44 I T O Q R S, .j44 I T Q R O S, .j44 I T Q S L O, .j44 I T Q S O R, .j35 I T J K M Q, .j35 I T J K M R, .j35 I T J K M S, .j35 I T J K O Q,
  .j35 I T J K O R, .j35 I T J K O S, .j35 I T J K Q R, .j35 I T J K Q S, .j35 I T J K R S, .j35 I T J L O Q, .j35 I T J L O R, .j35 I T J L O S,
  .j35 I T J L Q S, .j35 I T J L R S, .j35 I T J M O Q, .j35 I T J M O R, .j35 I T J M O S, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S,
  .j35 I T J O Q S, .j35 I T J O R S, .j35 I T J Q R S, .j44 J R M Q K M, .j44 J R M Q K O, .j35 J R M K M Q, .j35 J R Q K M O, .j44 J S M Q K R
]
private def sp62 : List (OrigSpec) := [
  .j44 J S M Q O R, .j44 J S M R L O, .j44 J S O Q Q R, .j44 J S Q R K O, .j44 J S Q R K Q, .j44 J S Q R M O, .j44 J S Q R M Q, .j35 J S M K O Q,
  .j35 J S M K O R, .j35 J S M K Q R, .j35 J S Q K O R, .j35 J S Q M O R, .j44 J T M Q L O, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S,
  .j44 J T M R O S, .j44 J T M S L O, .j44 J T M S O R, .j44 J T M S Q R, .j44 J T Q R K O, .j44 J T Q R O S, .j44 J T Q S K O, .j44 J T Q S L O,
  .j44 J T Q S M O, .j44 J T Q S M R, .j44 J T Q S O R, .j44 J T R S K O, .j44 J T R S Q R, .j35 J T M K M Q, .j35 J T M K O Q, .j35 J T M K O R
]
private def sp63 : List (OrigSpec) := [
  .j35 J T M K O S, .j35 J T M K Q R, .j35 J T M K Q S, .j35 J T M K R S, .j35 J T M L O Q, .j35 J T M M O Q, .j35 J T M O Q S, .j35 J T M O R S,
  .j35 J T M Q R S, .j35 J T Q K O S, .j35 J T Q K R S, .j35 J T Q M O R, .j35 J T Q M O S, .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T R M Q S,
  .j35 J T S K O Q, .j35 J T S K Q R, .j35 J T S M O Q, .j35 J T S M O R, .j35 J T S M O S, .j35 J T S M Q R, .j44 K R M Q L O, .j44 K R O Q L M,
  .j44 K R O Q L O, .j44 K S M O L R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S Q R L O
]
private def sp64 : List (OrigSpec) := [
  .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M O L R, .j44 K T M O R S, .j44 K T M Q L O, .j44 K T M Q O R, .j44 K T M Q O S,
  .j44 K T M Q R S, .j44 K T M R L O, .j44 K T M S L O, .j44 K T M S L R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q R S, .j44 K T O R L S,
  .j44 K T O R R S, .j44 K T O S L R, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R,
  .j44 K T R S L O, .j35 K T M L O Q, .j35 K T M L O R, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L R S, .j35 K T M O R S, .j35 K T M Q R S
]
private def sp65 : List (OrigSpec) := [
  .j35 K T Q L O R, .j35 K T Q L R S, .j35 K T R L Q R, .j44 L S M Q O R, .j44 L T M Q O R, .j44 L T M Q O S, .j44 L T M Q R S, .j44 L T M S Q R,
  .j44 L T O Q R S, .j44 L T O R R S, .j44 M T Q R O S, .j44 M T Q S O R, .j35 M T Q O R S, .j35 M T S O R S, .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))) (.node (.node (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56)))) (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E G L,P J M T,P D E M,P G L O,N J M O],[k A A B,k A A I,k A A L,k I I G,k D I K,k G E O,k A G M,k D A K,k E O M]), ([P E J M,N D M O,P J M T,P O Q S,P D E M,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A G M,k E D E,k D D F,k D I K,k F O R,k E S O,k E O M,k J J K,k D A O,k E E Q,k G K F]),
  ([P O Q S,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k E D E,k E I A,k A A F,k D I K,k A A K,k B G M,k F S D,k E L K,k A E F,k E B M,k E G F,k F M G,k F O K,k F R E,k F R T,k G F A,k D F B,k I O L,k A T Q,k E J E,k D G E,k J T B,k A J B,k K E O,k K E Q,k D O F,k D E Q,k I I E,k D E J,k F G D,k I M F,k I O B,k D Q K,k E E Q,k F I G,k J Q E]), ([P E G I,P I R T,P R S T,P O Q T,N J M O,P G L O,P J M T,N E J M,P D E G,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I I F,k F I I,k B G O,k E D E,k G E F,k B D T,k B E B,k B G M,k E R T,k F I G,k G D T,k B D F,k J O K,k J Q F,k G F A,k E B M,k B E O,k A T Q,k I I E,k D G E,k D B Q,k A J B,k F F L,k D O F,k D M D,k D M J,k F G D,k I O D,k I O E,k E F M,k D F J,k J O D,k G I I,k E D K,k F R R]),
  ([N E G I,P J M T],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G O,k D I K,k A A K,k B G M,k A E F,k D Q K,k F J I,k I M F,k D A O,k A J G,k E O M,k A J F]), ([P J M T,N D J O,P O R S,P R S T,P O Q T,P G L O,N E J M,P O R T,P D E G],[k A A A,k A A B,k A A G,k A A J,k K E T,k E D E,k A A F,k G J J,k F I G,k E L K,k E E Q,k J Q F,k J O R,k B K J,k B K K,k K E S,k A L R,k F S A,k G G A,k E E J]),
  ([P F J M,N E J M],[k A A B,k A A L,k A A M,k A O L,k D I K,k A O M,k A E F,k D O F,k A J B,k A J D]), ([N E J M,P D E G,P O Q T,P O R S,P R S T,P G L O,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k K F B,k B G O,k E D E,k D D F,k A A K,k B G M,k I M E,k I M F,k D Q K,k F I D,k E J E,k E S Q,k G J J,k K F A,k E E Q,k J L K]),
  ([N F J M,N J M O,P O Q T,P O R S,P R S T,P D J M,P D E G,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E A L,k B G O,k D T T,k E D E,k E I A,k I O B,k A A F,k D D F,k D I K,k G E O,k A A K,k F F J,k K E K,k A R M,k I M E,k F S E,k E E Q,k E I Q,k E S O,k D R D,k I Q K,k J L K,k I M I,k J J L,k B E B,k I O E,k E O M,k B F B,k D O A,k J I K,k A A R,k D A J,k D A M,k D S M,k D B J,k F F L,k F F T,k G I G,k D M D,k F R R,k G B J,k E A B,k E F M,k J I J]), ([P J M T,P D J M,P F J M],[k A A B,k A A I,k A A L,k A A M,k D I K,k E O M,k D A J,k D A R,k F G D,k A J B,k D O F]),
  ([P E G I,N J M T,P O Q T,N D M O,P D E G],[k A A A,k A A B,k A A J,k G K B,k E D E,k E E Q,k F I B,k J L K]), ([N E G L,P O Q T,P O R S,P R S T,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k E D E,k E I A,k E I D,k A A F,k D E Q,k D D F,k D I K,k A A K,k B G M,k F S E,k E L K,k A D Q,k A D R,k A E F,k D R D,k B S L,k A B K,k A B L,k K F D,k B S K,k A D A,k A G O,k F A O,k G A O,k F A Q,k A B T,k A G M,k F L I,k A B M,k K F E,k I O L,k E T D,k K F F,k E J E,k J T D,k K F G,k F B I,k D Q K,k F J I,k F Q F,k D F J,k K D K,k I S L,k D R I]),
  ([N J M T,P O Q T,P E G L,N O Q S,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T D,k B G O,k D T T,k E D E,k E I A,k E I D,k A A F,k A L J,k D D F,k D I K,k G E O,k B G M,k F S E,k E L K,k A D R,k A E F,k D A K,k D E O,k D K S,k J T A,k A B K,k G E R,k A B L,k J S T,k A Q O,k E G F,k D F A,k I I G,k A G K,k A D A,k I F R,k I I B,k F A T,k J S L,k I I Q,k E J O,k K A L,k E J E,k E E F,k E O O,k F A R,k F B I,k I K S,k I S M,k D T Q,k D F Q,k I F Q,k G J R,k D E F,k D M O,k F F M,k G J G,k J L K,k E A J]), ([P E J M,N D J M],[k A A B,k A A I,k A A L,k A G M,k D I K,k G A L,k A D Q]),
  ([N J M O,N D J M,P O Q T,N L O R,P E G L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K F K,k B G O,k D T T,k E G T,k E I A,k G E O,k A A K,k I I G,k B G M,k I I I,k D E O,k B I F,k D T J,k E G F,k D F A,k I G G,k K D F,k A G K,k E E A,k I F Q,k F Q S,k J O K,k D E F,k D F Q,k F F S,k F K M,k D M O]), ([P D E F,N M O R,P O Q T,N D J M,N O Q S,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D K T,k K F K,k B G O,k D T T,k E I D,k A A F,k A A K,k K F B,k B G M,k E B L,k E K A,k E L K,k B A D,k I M G,k F B S,k F R I,k A T Q,k D L M,k E B A,k D G E,k G F T,k A J O,k F T E,k D D I,k D O L,k F L I,k F L A,k K A L,k E E F,k I T R,k D D A,k G G I,k D M O,k E T O,k F T F,k J O R,k E A G])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P O Q T,P O R S,P R S T,P O R T,P Q S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K F I,k E D E,k E I A,k A A F,k D I K,k A A K,k G E O,k F S E,k E L K,k D A K,k B S L,k F R I,k B S Q,k D K K,k K E R,k K F J,k E O M,k K F K,k K F L,k B K O,k F S A,k F R R,k K F M,k D E F,k F M Q,k I F T,k J O R,k E E J]), ([P E G L,P D E M,P O R S,P R S T,P A B D,P G L R,N E J O,N M O R],[k A A B,k A A G,k A A J,k A A L,k I K S,k I L M,k A A F,k D I K,k J T L,k E L K,k E O T,k G M M]),
  ([P G K R,P I M O,P B E K,P E K M,P A B D,P I O Q,P O R S,P R S T,P D G K,N I O R,N D J O],[k A A B,k A A G,k A A J,k A A L,k G R D,k G S G,k A A F,k D I K,k E O E,k J T L,k E L K,k G A R,k E O T,k G Q D]), ([P J M O,N D J M,N O Q T,P R S T,P O R S,P E G I,P A B D,P O S T,P E F G,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k F S A,k B G O,k D T T,k E D E,k E I D,k I F T,k A A F,k D E T,k D I K,k A A K,k B S I,k B G M,k A R M,k F M K,k F M L,k F M Q,k E E J,k B L T,k E G B,k E L K,k G E R,k B D K,k E E M,k E J E,k J Q F,k B I I,k J O T,k F O D,k I G B,k J I L,k A Q O,k D K D,k B K B,k E O O,k F R O,k B F B,k D F J,k D L M,k D S E,k E F E,k K A F,k D F A,k E M I,k G G G,k D T Q,k A G S,k D I D,k D T B,k A K R,k A K Q,k A G T,k A G Q,k K F Q,k D E Q,k G G B,k D J D,k E R E,k D B G,k K F R,k D R A,k K A T,k K B L,k J L S,k G O R,k E O T]),
  ([N D J M,N E J M,P E F G,P O R S,P Q S T,P R S T,P E F L,N O Q T,P E G I,P A B D,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F S,k B G O,k E D E,k E I A,k I F T,k A A K,k D K T,k I I D,k I I E,k B G M,k F M Q,k F S E,k B D B,k B D K,k K E J,k D F L,k E B M,k J E G,k D K D,k J M T,k G E S,k E M I,k D T J,k D I D,k J E J,k J E L,k G I T,k J Q B,k G G G,k K A J,k D T B]), ([N E J M,P E F L,P A B D,P E F G,P O R S,P Q S T,P R S T,N O Q T,P E G I,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A M M,k K F T,k D T T,k E I A,k D E T,k D I K,k I G D,k F S E,k G E R,k E O I,k E O J,k I F S,k I I E,k E E A,k E B M,k J I K]),
  ([N D E F,N O Q T,P R S T,P O R S,P Q R S,P O S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B G O,k D T T,k E D E,k A A F,k D A J,k D E F,k D E G,k D E J,k D D F,k D I K,k A A K,k B G M,k A R M,k E I Q,k E L K,k F M J,k F M K,k A M Q,k A A T,k A D Q,k A D R,k F M R,k F O B,k E J E,k K G A,k A B D,k D K D,k B F B,k E O O,k F E K,k K F K,k A D A,k E M I,k E I T,k A E M,k E O J,k E O M,k D I D,k F B A,k F D I,k K E J,k J L I,k J L M,k J L O,k J T D,k I I M,k E Q I,k K D L,k G S G,k B E R,k G Q I,k E D K,k B F A,k I K R,k J I J,k D E A,k E F M,k K B L,k F T J,k D T G]), ([N K O Q,N F K R,P D E F,N D M O,N O Q T,P R S T],[k E B G,k K B L,k G J T,k D O S]),
  ([N I J M,N F I R,N K O R,P D E F,N J M Q,P K O Q,N J M T,P R S T],[k A A L,k J I J,k J L O,k A A K,k E A B,k D O E,k F F T]), ([N K R S,N K O R,P D E F,N J M Q,P K O Q,N J M T,P R S T,N J O R,N D J O,N F J O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k G S A,k B A J,k D O I,k D T T,k E I D,k E I E,k G E M,k A O Q,k G E E,k I S O,k B Q B,k A R D,k I M B,k A O R,k D G E,k D F F,k E E F,k D F A,k G S F,k A G Q,k I S M,k G S D,k B B J,k D O S,k I K T,k D F Q,k A R J,k B B I,k D E S,k G S E,k A R I,k D D K,k G S B,k K G E,k A Q M,k E T L,k A O B,k D O E,k A Q L,k B J M]),
  ([P I J M,N D M Q,P R S T,N O Q T,N J O R,N D J O,N F J O,P E F K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D L F,k D O I,k G J I,k G E B,k D T T,k E D E,k E I D,k G E E,k E B F,k G Q R,k G S I,k F F M,k F O R,k I M K,k I M B,k B I B,k F G O,k D O A,k K D K,k K D L,k E E F,k K G F,k I S M,k J S S,k D F Q,k G Q L,k G R K,k J M O,k D O E]), ([N K O R,N J O R,N O Q T,P R S T,P D E F,N J M Q,N J M T,P I L O,P A B D,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E I M,k A A F,k B Q M,k D I K,k E L K,k D K Q,k A E F,k E Q E,k B K S,k G F A,k G K J,k A T Q,k D O F,k I M B,k D G E,k G J S,k E A R,k E O O,k G S F,k K G D,k K G F,k J S S,k K B E,k E Q I,k G Q O,k D O L,k K G G,k J I K,k K G E,k K E E,k G R K,k E E F,k D F Q,k I S E]),
  ([P A B D,P D J M,P R S T,N O Q T,P D E F,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k E I A,k A L K,k D I K,k F S E,k A E F,k A E M,k E O J,k E O M,k G F A,k J T D,k A T Q,k D G E,k A J B,k I M B,k E E A,k K G I,k K D L,k B L D,k B L E]), ([P D J M,P O R S,P R S T,N O Q T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K G J,k B G O,k E D E,k E I A,k A A F,k A L J,k D D F,k G E M,k A A K,k D A O,k D A S,k B G M,k F F L,k F S E,k E L K,k A B Q,k F J A,k F J I,k G F L,k D Q A,k E S G,k B D F,k G I J,k E I T,k D M D,k F R R,k E T E,k K E J,k E D K,k G K G,k E S K,k E F M,k J I J]),
  ([N J M Q,P I K O,N I J M,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k J I J,k K F K,k E I B,k A A F,k D S I,k I J I,k E L K,k D F A,k B M E,k G I O]), ([N K O Q,P J O Q,P R S T,P D E F,P O R S,N M Q R,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D S J,k K B L,k K G K,k B G O,k E D E,k E G T,k E I D,k A A F,k E L G,k D I K,k A A K,k K F K,k B G M,k F F L,k K B K,k E I Q,k E L K,k A E F,k B I F,k K F B,k A Q T,k B Q E,k G F A,k I M F,k I M G,k A Q O,k D L Q,k E B D,k E F I,k A T Q,k E D R,k B D F,k D F A,k G F T,k D G E,k D M D,k G I O,k D D I,k D I T,k D O S,k A J O,k G G G,k F S A,k G T G,k D A O,k D F J,k E O O,k G S F,k F D F,k J T L,k A D E,k E O T,k G O K,k G S Q,k D Q G,k I T O,k I T Q,k F D G,k J G S,k D M O,k F T Q,k J Q F,k F T F,k G R B,k E A G,k A E J,k G Q D,k G A Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P J Q T,N M O R,N D J M,N K O R,P D E F,P K O Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k E D E,k A A F,k D I K,k A A K,k K F B,k F Q B,k E B L,k E L K,k E O T,k B A D,k J I L,k A T Q,k E B A,k D G E,k G F T,k G O G,k D O L]), ([P E F K,N I O R,P D E F,N M O R,P I K O,N D J M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k G F T,k F G Q,k D T T,k A A F,k A A K,k E B A,k A T D,k E L K,k D O A,k J I L,k F F O]),
  ([P J M O,P A B D,N D J M,P R S T,P K O Q,P O R S,P O S T,N K O R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k F S A,k B Q L,k E I M,k B G O,k D K G,k D T T,k E D E,k E I D,k A A F,k D I K,k A A K,k K F B,k K G O,k D K Q,k B G M,k E B L,k E K A,k E L K,k A E E,k I M F,k J T J,k J T L,k B L G,k B A D,k I M G,k F E T,k E D K,k E D O,k E O O,k F O S,k A T Q,k G S I,k J I R,k D G E,k B I B,k G S F,k K G Q,k D D I,k D O K,k D O L,k D O S,k F K T,k E S E,k J T G,k K A F,k K A T,k E E F,k B M G,k I S E,k B M R,k D D A,k K B E,k F K O,k B I M,k D M O,k E T M,k E T R,k J L S,k E A G]), ([N J M O,N M Q R,P D E F,N D J M,P O R S,P R S T,N K O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k D K T,k K F K,k B G O,k D K G,k E I A,k G E M,k A A K,k K E J,k K F B,k B G M,k F S E,k I M F,k I O G,k D Q A,k E D K,k D G E,k G I S,k G J D,k G I R,k D A S,k D I I,k D O L,k E M R,k G F T,k J M T,k E B D]),
  ([N K O R,P O R S,P R S T,P O S T,P D E F,N O Q T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K G K,k B G O,k E D E,k E G T,k A A F,k A A K,k K F K,k B G M,k F F L,k E L K,k B I F,k K F B,k I M E,k I M F,k I M G,k D Q K,k E D K,k B D F,k K G L,k D M D,k B M B,k F S B,k K G M,k K G S,k F S A,k K G R,k D A K,k D A O,k F I E,k G G G,k J I L,k E F E]), ([P O R S,P O R T,P R S T,P Q S T,P O S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F O,k B G O,k D T T,k E G T,k E I A,k A A K,k K G B,k B G M,k F S E,k B I F,k K G K,k K G T,k K F K,k B Q S,k F R B,k F R O,k F R R,k K D L,k K F B,k B Q Q,k D G G,k B I K,k G I F,k B J A,k I M G,k A J B,k F L F,k B K Q,k D Q I,k B I T,k E E A,k D K T,k I M T,k K E J,k D F Q,k F K M,k A T G,k D M O,k F F S,k F G A,k J M T,k J Q F,k K A J,k A T O,k J Q B,k D G Q,k E A I,k G L I,k F S B]),
  ([P D F G,N M Q T,P O R T,N E F G,P F G M,N D J Q,N D F O],[k G M R,k A I Q,k J I A,k D M J]), ([N F K M,N D J Q,P F L M,P O R T,N O R S,N F J M,N J M O,N E F G,P F G M,P F O R,P A B D,P I M T,N I J T,P R S T,N M Q R],[k A A A,k A A B,k A A I,k A A L,k A A M,k D O G,k E A L,k E A O,k A S E,k E B D,k B G O,k D E F,k A A K,k J O S,k B S M,k I O D,k B G M,k G L R,k A S S,k G Q A,k J M T,k J O A,k E F O,k I R B,k D M T,k E A I,k D I I,k E B E,k J O E,k G L Q,k E O A,k J Q D,k J D T,k G Q T,k E O G,k K I B,k D F J,k I M M,k E G G,k I R T,k K D T,k D G K,k G L M]),
  ([N K M Q,N M Q R,P F G K,N D J M,N O R S,N J M O],[k A A A,k A A B,k A A M,k E F I,k K F K,k E I A,k G G G,k K F B,k K A B,k D F J,k E G G,k I O E]), ([N D F G,N M Q R,P O R T,N O R S,N F J M,N J M O,P F G M,P F O R,P R S T,P D E F,P K M Q,P J K T],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G O,k D K G,k E D E,k E I A,k A A F,k D I K,k G E M,k A A K,k D A O,k D F J,k B G M,k F F L,k I O G,k D O T,k I O E,k D G E,k E G G,k K D G,k K D O,k B J A,k B L R,k B I T,k E O T,k G O F,k G Q A,k K I D,k D I I,k E M R]),
  ([N M Q R,N J M O,N D J M,P F G M,N O R S,P O R T,P I O R,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k D I L,k D L A,k K F K,k G F R,k G I M,k J L G,k E D E,k E I A,k G E M,k A A K,k B S M,k K F B,k D Q J,k A S D,k J E G,k D M D,k K I E,k K I F,k F J D,k F J G,k F K A,k G E S,k G I Q,k J L T,k J M T,k J O A,k D M F,k D M J,k J F F,k J I A,k D Q A,k G M R,k G I S,k E O T,k D A S]), ([N J M O,P D E F,P Q R S,P R S T,N D J M,P F G M,N O R S,P O R T,P I O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k G F R,k K I G,k B G O,k D T T,k E D E,k E I B,k B K I,k G E M,k A A K,k K F B,k B S T,k F S B,k B G M,k F S F,k I M E,k B S R,k I Q K,k D Q E,k K G L,k D F S,k G L G,k G G I,k D G K,k D M O,k I Q L,k F F S,k G F S,k E G F,k J Q D,k J Q G,k I M M,k I R O,k D F J,k B E S,k G L F,k D M L]),
  ([N D J Q,P D F G,N E F G,N I K O,P O R T,P K M Q,P F G M],[k A A A,k A A B,k A A G,k A A L,k G M R,k E D E,k A A K,k F J G,k G Q A,k J M T,k G G O,k J I A,k D M J]), ([P D F G,N B J M,P J Q T,N E F G,P O R T,P F G M,N O R S,N M Q R,P K O R,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k B G O,k E D E,k A I I,k A L J,k D I K,k G E G,k G E S,k A A K,k B G M,k F J G,k G F L,k D D G,k D M F,k G G I,k J O E,k B D F,k D M O,k B D O,k D M D,k B E B,k G G G,k J O L,k E F I,k D S O,k K I J,k E O T,k D A M,k F S G,k G G M,k F D K]),
  ([P K M Q,N D J Q,P O R T,N K Q R,N O R S,P D E F,P F G L,N F J Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k D A B,k B G O,k D K G,k A A F,k G E M,k G E S,k A A K,k B G M,k E L L,k D O T,k D A O,k D F I,k B I O,k G Q A,k I R B,k B S O,k I Q S,k B I M,k D I I,k D F O,k B S M,k E M R,k G O A,k J M T,k J O A,k J O S,k E F K,k I M R,k J Q D,k E G G,k I R T,k K D T,k D G K,k G O I]), ([P D E F,P K O R,N D J M,N O R S,P O S T,P O R T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k B G O,k D T T,k E D E,k E I A,k A A F,k D I K,k A A K,k D E T,k K F B,k B G M,k A R M,k F F L,k E I Q,k E L L,k G E R,k I M E,k I M F,k B A E,k I M I,k F R K,k A Q O,k B G Q,k D Q K,k A T Q,k B F B,k D F A,k A Q R,k B A A,k D G E,k D M D,k F I R,k D O F,k F L D,k F Q O,k A Q S,k B D L,k B F L,k D S D,k E E R,k D M I,k K I I,k B K O,k B M A,k F D A,k F F G,k J T I,k B L F,k F S B,k F G I,k F R S,k K I K,k D A O,k D F J,k E O T,k K I L,k D S F,k E B D,k E F I,k K A B,k F T D,k F T E,k G F T,k E G G,k I G J,k D B R,k F I G,k G G B,k J O E,k D D L,k I M M,k F S L,k G G I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J M O,P M Q T,P E F L,N I M O,P D F G,N D J M,N O R S,N K M Q,N G I M,P Q R S,P R S T,P O R T,P J O Q],[k A A A,k A A B,k A A G,k A A I,k B M A,k E I A,k F S B,k J E F,k E E M,k E F I,k K A B,k G G G,k E B O,k D J K,k I G T,k G A B,k F I M]), ([N K M Q,P G L Q,N D J M,N B D G,P Q R S,P R S T,N G I Q,N I Q R,N O R S,P E F L,N I M O,P D F G,N G I M,P O R T,P K O R],[k A A A,k A A B,k A A J,k K F K,k B E I,k K B B,k E D E,k E I A,k B D E,k E F D,k K I O,k I I E,k E B O,k J E T,k K A B,k D I E,k F S B,k G L K]),
  ([P K O R,N D J M,N O R S,P R S T,P O R T,P Q R S,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k K I M,k B G O,k E D E,k E I B,k A A F,k D I K,k A A K,k D E T,k K F B,k D A J,k D E F,k D E G,k D E I,k D E J,k B G M,k F S F,k E L L,k G E R,k I M E,k I M F,k F M L,k F M Q,k I F T,k I G E,k F O G,k B S O,k F R K,k A Q O,k B G Q,k D K D,k J O S,k J Q G,k A T B,k B S M,k D F A,k A Q R,k E M I,k E A K,k J O A,k I F Q,k J L T,k D F J,k D T I,k D T M,k E O T,k G M O,k K I Q,k G M K,k J M T,k D S G,k I I J,k J Q D,k E B O,k J E Q,k K D T,k D I E,k G O S]), ([P D F G,P J Q T,P F K O,N A D E,N M Q R,P M O R,P O R T,P G K M,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k G G G,k B G O,k E D E,k A I I,k G G F,k A L J,k D I K,k B G M,k F J G,k G E T,k E E M,k G F L,k J O S,k A S R,k B D F,k D D R,k D M D,k F S J,k E T K,k F F L,k D D I,k D A J,k I G S,k E O T,k G M F]),
  ([P F I K,P G K O,N F M O,P E G I,N B J Q,P B E F,P I K O,N D J O,P I K R,N M Q R],[k A A A,k A A B,k A A G,k A A M,k G J R,k J A B,k E I A,k A R O,k G A D,k G D D,k I O Q,k I G L,k D J D]), ([N D J M,P O R T,P Q R S,P R S T,N O R S,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k K I R,k B G O,k D T T,k E D E,k A A F,k D D F,k D I K,k A A K,k D E T,k K F B,k B Q T,k D K B,k D L S,k D S K,k E B I,k E F O,k E J Q,k B G M,k E I Q,k E L K,k E L L,k G E R,k I M E,k I M F,k B Q R,k B A E,k F R K,k A Q O,k K G L,k D E D,k D Q K,k E D R,k A T Q,k A F L,k A M I,k A R F,k B B B,k B F M,k D F A,k B M B,k F S B,k D G E,k G I O,k F B Q,k A J O,k F D A,k F F G,k J T I,k E J F,k F L K,k F T D,k A F I,k E S R,k K I S,k D B M,k A I M,k D A O,k I G A,k E O T,k D B O,k G F T,k D D I,k D I T,k D O S,k G S Q,k E R L,k K I T,k D M O,k E T O,k F T F,k J O S,k I M Q]),
  ([N M Q R,N J M T,N O R S,P R S T,P O R T,P J O R,P F G L,N D M Q,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T S,k D I R,k D M B,k G T F,k B Q K,k E I A,k A A F,k D I K,k G E S,k A D T,k K J A,k B Q J,k K A B,k E L K,k A E F,k D A O,k D K Q,k E G G,k G Q J,k G F A,k E O J,k G Q M,k I I O,k A T Q,k I M S,k D E F,k D G E,k B L I,k J Q J,k G T E,k J S S,k E B I,k D O S,k G J I]), ([N K O R,N F K R,N O R S,P D E F,N D J O],[k B Q T,k E B I,k B Q R,k G J I,k D O S]),
  ([N D F G,P O R T,N O R S,P Q R S,P R S T,P D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D E,k E I A,k A A F,k A L K,k D I K,k A E B,k D A O,k D F J,k E L L,k A D R,k A E F,k A E M,k G A M,k E O J,k E O M,k G E R,k G F A,k F L K,k J T E,k A Q O,k A T Q,k I O L,k D F A,k D G E,k E J E,k E J F,k A G K,k A J B,k E O O,k J R K,k I F Q,k D O F,k E Q I,k J S K,k D E F,k K J B,k G Q E,k F D J,k I S Q,k F T S,k D I F,k G S Q,k K J D,k J S M,k G I F,k G I K,k D Q J,k E G G,k J E A,k K D G,k B L D]), ([N B M Q,N A B D,P A E F,P I K Q,P D I K,P B F I],[k A A B,k A A L,k G D G,k G D K,k G F G,k F S G,k D M O]),
  ([P O R T,P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K I A,k B G O,k D T T,k E D E,k E G T,k A A F,k D D F,k D I K,k A A K,k K J A,k B G M,k A R M,k E L L,k B I F,k A B Q,k A E M,k K J E,k B S O,k E T F,k A E L,k A I I,k E S B,k F J A,k F J B,k F J I,k F J K,k G E S,k B S M,k B S Q,k G K F,k G E T,k E J F,k B D F,k E S M,k E S O,k E E R,k E S R,k J L L,k E O M,k F J S,k K F F,k A A Q,k D A J,k D A M,k D A S,k J F M,k D B K,k F F L,k G E M,k D D G,k D M D,k D M F,k D M L,k G J O,k J F B,k G K T,k E F O,k D Q A,k D S O,k F R S,k J I M,k G I J,k E D O,k G G M,k F F F,k K J F,k D B M,k F F K,k E A Q,k E R J,k K B B,k F D K,k F E R,k F S G,k D M O]), ([P K M Q,N A B D,P K O R,N I J Q,P F L O,P A E F,P Q R S,P R S T,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B G O,k D T T,k A A F,k A L J,k A A K,k D A S,k B G M,k E L K,k A L I,k F K K,k J I L,k D B A,k D M O,k G J F,k F S G,k F S M,k G D A,k F D K,k E R L,k G G R,k J I T]),
  ([N M Q R,N K M Q,P Q R S,P K O R,P O S T,P D F G,P F G K],[k A A A,k A A B,k A A G,k A A L,k E F I,k E D E,k D D F,k G E G,k G G G,k F J A,k F J D,k E J B,k A M A,k E S K,k E S S,k K B D,k J I T,k E D L]), ([N A B D,P F L O,P A E F,P Q R S,P R S T,P K O R,P O S T,P D F G,P F G K,P F L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E D E,k A I I,k B Q O,k G E G,k A A R,k D A S,k F J A,k F J D,k G E T,k G L B,k K J I,k D B K,k F R S,k K J J,k E D O,k F F K,k F S B,k K J F,k J I J,k G G R]),
  ([P M Q R,N E F G,P D F G,P R S T,P Q R S,P A B D,P O S T,P K O Q],[k A A A,k A A B,k A A G,k A A L,k F M I,k F S B,k B G O,k E D E,k A L J,k D I K,k G E G,k G Q K,k B G M,k F J A,k F J G,k G F L,k J I J,k J Q G,k B D F,k E D L,k E D M,k B E T,k D M D,k B R D,k B E S,k F K E,k D M L,k B D S,k G L F,k E O M,k J L M,k J S O,k B E Q,k G I I,k D M K]), ([P G O S,P A B D,P D F G,P F G M,P O S T,N M Q T,N G I S],[k A A A,k A A B,k A A G,k A A L,k J I B,k B E Q,k E D E,k D I K,k G M R,k F J D,k E O T,k J M A])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D E F,P K O R,P D F G,P Q R S,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A F O,k B G O,k E D E,k E I B,k A A F,k B Q O,k A L J,k D I K,k G E G,k G E M,k G E S,k A A K,k B G M,k F F L,k F J A,k F J D,k F J G,k F S F,k E L K,k G F L,k D Q K,k D D G,k D M F,k D Q E,k J I L,k B D F,k D M D,k F K B,k B D L,k B F L,k B E B,k D M I,k J O M,k D Q B,k K J K,k K J L,k E J B,k K J J,k E O J,k B I O,k F K A,k J M T,k G G A,k B I M,k E F F,k E F G,k J O T,k B S Q,k F K J,k B E K,k K J M,k D M K,k G I A,k G I Q,k E O A,k J T J,k D I I,k E O T,k G Q A]), ([N D J Q,P K M Q,N B D G,N I Q R,N O R S,P E F L,P D F G,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E D E,k G M O,k A A F,k G E S,k A A K,k F J D,k F J G,k G D S,k E L K,k D T I,k J M T,k G E R,k J I L,k A Q O,k D F A,k G M K,k I I J,k E B O,k J E T,k D I E,k D T K,k G O S,k K E A]),
  ([P K M Q,P E F L,N O R S,P O S T,P M O R,P A B D,P Q R S,N I Q R,P D F G],[k A A A,k A A B,k A A G,k A A L,k E D E,k E I A,k A I I,k D I K,k A A K,k F J A,k F J D,k A I G,k G E T,k B I O,k J I I,k E M I,k B I M,k E O J,k K J Q,k F J M,k K F K,k E O R,k E O T,k J J B,k J L Q,k E E K,k K D I,k J T J,k E A E,k I I E,k J J A,k E B O]), ([P D J Q,N K M Q,P O S T,N I J M,N G I K,P Q R S,P R S T,P K O R,N I J Q,P A B D],[k A A B,k A A L,k F M F,k D I K,k J I T,k E O T,k F T S,k E D L,k F D J,k K B D,k E J B,k B M R,k B M S]),
  ([P J M Q,N K M Q,N O R S,P Q R S,P R S T,P O S T,P K O R,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k F S B,k K J O,k B G O,k E D E,k E I A,k A L J,k D I K,k G E G,k A A K,k K J J,k D A J,k D E J,k B G M,k F J A,k F J D,k F J G,k K A B,k G F L,k E O J,k K J S,k J Q G,k E B O,k B D F,k G M O,k D J K,k J E S,k G A B,k D T D,k G G D,k J O F,k I G Q]), ([P F L O,P D E I,P K O S,P O S T,P A B D,P E F L,N I K O],[k A A B,k A A L,k I G Q,k D I K,k A A K,k A G G,k G G D,k A G K,k E O M,k I I A,k J S O]),
  ([P D E I,P A B D,N J M Q,P G L Q,P O S T,N B D G,N G I Q,N I Q R,N I J M,N O R S,P K O S,P E F L,N I K O],[k A A A,k A A B,k A A J,k A A L,k K K A,k E I A,k D I K,k G E Q,k A A K,k E B M,k E B O,k J I K,k J E T,k D R S,k D I E,k K D I,k G L K,k J L I,k E O M]), ([P K O R,P D F G,N O R S,P Q R S,P R S T,P O S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K J O,k E D E,k E I B,k A I I,k B Q O,k G E G,k G E S,k D A J,k D E J,k F J A,k F J B,k F J D,k F J G,k G D S,k F S F,k A I G,k E J E,k J Q G,k G E R,k D T M,k E M I,k K J R,k A Q O,k K J S,k K J T,k D F A,k G M J,k G M O,k B M A,k J I J,k A G K,k A R A,k E D L,k D F B,k K K B,k A G E,k G A B,k D E Q,k D J M,k I I B,k K E O,k J S O]),
  ([N D J M,N J M T,N I M O,P E K O,P D F G],[k A A A,k A A B,k A A G,k A A I,k K F K,k E I F,k G G F,k I M A,k E E L,k D F A,k B M G,k G I O]), ([N J M T,N K R S,P R S T,P Q R S,P G K O,P D F G,P O S T,P E K O,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J T E,k B G O,k E D E,k A I I,k B S J,k A L J,k D D F,k D I K,k B G M,k F J A,k F J D,k A I G,k G F L,k J J B,k B D F,k K K E,k A B Q,k E S G,k E J A,k E T G,k G K G,k D M D,k D T G,k F F L,k D A J,k E M I,k E O J,k D I D,k E J B,k G S S,k F D J,k F T S]),
  ([P D J M,P G K O,P J M T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K F F,k B G O,k D T T,k E D E,k A A F,k D D F,k D I K,k A R M,k E I Q,k E L K,k E O M,k I M I,k E S G,k D A J,k B F B,k I O D,k F F L,k D M D]), ([P D J Q,N G I M,P J M O,P O S T,N I J Q,P M O R,P A B D,P Q R S],[k A A B,k A A L,k D D F,k D I K,k E S S,k E O T,k J J B,k J T J,k E E K]),
  ([P D F G,P O S T,P R S T,P Q R S,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B T R,k B G O,k E D E,k A I I,k A A F,k A L J,k G E G,k A A K,k B G M,k F J A,k F J D,k F J G,k G D S,k A I G,k G E T,k E L K,k E L L,k G F L,k J Q G,k G E R,k A S R,k J I L,k K K D,k B D F,k A Q O,k D S K,k E B I,k E D K,k E F O,k K B O,k D F A,k B B B,k B F M,k K K F,k K K G,k G G F,k G G G,k G I O,k K G L,k D J K,k D M D,k D T G,k F S B,k E R F,k G A B,k E T K,k F F L,k E E M,k D B L,k D D I,k D A J,k E M I,k K K I,k D I D,k G M F,k G R I,k G S S,k I G S,k F D G,k G Q D,k F T O,k G A S]), ([P I M O,N D J Q,N D J M,P R S T,P O S T,P Q R S,P A B D,P M O R,P D E F,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k B K E,k J J B,k B G O,k D K G,k A A F,k B S J,k A A K,k K F B,k F D G,k B G M,k E I Q,k G Q D,k B I Q,k J I L,k B A E,k A L D,k A T Q,k D I I,k D G E,k E M R,k F T O,k J O J,k J O T,k J Q G,k E B B,k G R F,k G F O,k D O S]),
  ([P F K M,P I K R,P E G I,N B J Q,N D J Q,P I K Q,N D J M,N M Q R,P F G L,N I M O,N O R S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K F K,k D L B,k B G O,k E G T,k E I A,k E K F,k G E S,k A A K,k K F B,k A F J,k B G M,k B A Q,k D F I,k A T T,k B A D,k I M J,k A Q R,k A T Q,k I F Q,k D G E,k D E F,k A J R,k G O F,k G F T,k G O K,k E F I,k K A B,k D I T,k E G G,k I M R,k G B E,k D M O,k G G I,k J A B,k G A D,k G D D,k D J D,k I G M,k G G B,k D E Q]), ([N F K M,N D J Q,P O S T,N K Q R,N O R S,N I M O,P F G L,N K M O,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D O J,k I O I,k E B D,k E I G,k B G O,k D K G,k A A F,k D I K,k G E S,k A A K,k E G G,k B G M,k A D Q,k D A O,k G Q A,k F E I,k D I I,k I F Q,k E M R,k D E F,k J M T,k G E I,k G L S,k D O T,k I T L,k D G K,k D Q B,k G O I,k K E A])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D J Q,N M Q R,P Q R S,P R S T,N D J M,N O R T,P O S T,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k D A A,k K K J,k E I O,k B G O,k E D E,k E G T,k E I A,k A A F,k D D F,k A A K,k D E T,k K F B,k A E B,k D A O,k D F I,k D F J,k B G M,k E I Q,k E L K,k E L L,k B I F,k G M I,k I M F,k A A T,k I M J,k B A E,k I M G,k I F Q,k D G T,k D Q K,k A T Q,k D E F,k G O L,k D G E,k J I L,k K K K,k K K M,k A J R,k G F T,k G O F,k G O K,k D I T,k E F I,k K A B,k K I E,k E G G,k K E F,k E R G,k I M R,k E E F,k G B E,k D M O,k G G I,k D F Q,k G A D,k J A D,k D J D,k G L T,k G G B,k I G M,k D E Q]), ([P J M O,N D J M,P Q R S,P O S T,N O R T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k B T R,k K K J,k B G O,k D T T,k E D E,k E G T,k E I E,k A A F,k D D F,k D I K,k A A K,k K F B,k D A O,k D F J,k D F K,k B G M,k F O M,k E I Q,k E L K,k E L L,k B I F,k A A T,k B G Q,k B A E,k B M E,k I M G,k E R G,k A Q R,k B K O,k A T Q,k B K R,k F S B,k I F Q,k D G E,k F R S,k D E F,k K K O,k A B S,k E O R,k E O T,k E T J,k J Q L,k J T F,k J T J,k D L O,k E B B,k A J O,k G F T,k I B L,k D D I,k D I T,k D O M,k I B K,k K B M,k E E I,k J B S,k D F Q,k G G I,k D M O,k E T M,k G B E,k K K I,k A R T]),
  ([P E F I,N J Q R,P L O R,P O S T,N J Q T,P D E F],[k A A A,k A A B,k A A L,k A F S,k D T T,k E I A,k A A K,k G E Q,k F F O,k J J A,k J L Q,k D R S,k K D I]), ([P D J Q,P F K M,P I O R,P L O R,P O S T,P D E F,P F G K,N J M O,N O R S,N D J M,P R S T,P Q R S,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k A L S,k D I L,k K F K,k F M F,k B G O,k E G T,k E I A,k A A K,k F M I,k E O T,k F T M,k K F B,k B G M,k B I F,k K A B,k K K R,k F B O,k I M G,k D M O,k F K K,k J B A,k D F Q,k D F S,k I O F,k I S J,k E E B,k J T K,k K A K]),
  ([N J M Q,N D J M,P F L Q,P L O Q,N F J M],[k A A M,k G L G,k I Q L,k D G K]), ([N D J M,P O S T,P R S T,P Q R S,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k B T R,k K K J,k K K Q,k D K G,k E D E,k E I B,k D I K,k A A K,k K F B,k D A O,k D F I,k D F J,k D F L,k G J B,k F S F,k I M E,k I O B,k I O E,k I I D,k B I A,k B G Q,k E E R,k E G F,k E G G,k D E F,k G E M,k D Q E,k K K T,k B K R,k F S B,k F R S,k K K O,k E O R,k E O T,k K K S,k K K R,k A S S,k D M T]),
  ([P D J Q,P F I K,P O S T,N O R T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T R,k K K J,k K L A,k E D E,k E I A,k E I E,k A A F,k A L L,k D D F,k D I K,k D A O,k D F J,k E L L,k A B S,k A E E,k A E F,k A E M,k G A M,k E O J,k F T K,k F T S,k E T J,k G F A,k B K S,k E R R,k F D J,k I B L,k A T Q,k E J B,k K A B,k I O L,k D G E,k F M J,k E G G,k E K D,k E J E,k E J F,k A J B,k D E F,k I O O,k E O O,k G D Q,k I M S,k J Q J,k E J Q,k K B M,k K J D,k G J R,k E E I,k G T E,k D F Q,k E Q I,k J B G,k J R L]), ([N M Q R,P K O R,N O R S,N J M Q,P F G L,N K M Q],[k A A A,k A A B,k A A L,k A A M,k J Q J,k E I A,k D I K,k K A B,k A E F,k E G G,k I M S,k A J B,k A J D]),
  ([N L O R,N E F I,N J Q R,N D J Q,N F K O,N J M T,P R S T,P O S T,P J O R,P F G L,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D I M,k E B J,k E G I,k E K E,k K E F,k B G O,k D E G,k D G G,k A E F,k I O K,k B G M,k A J B,k G S O,k E E F,k D M O,k D O F,k I M S,k J A L,k G L R,k B L I,k J S O,k I S T,k J S S,k B J G,k D F Q,k B J M,k G S M,k D O E]), ([P K M T,N J M T],[k A A A,k A A L,k B L D,k A A K,k J L F]),
  ([P M Q R,P O S T,P R S T,N O R T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T R,k F D J,k F M I,k F R F,k K K J,k K L A,k E D E,k E I A,k A A F,k B T J,k D I K,k A A K,k D A O,k D F J,k I R I,k E L K,k A D R,k A E F,k E O M,k F T S,k A D I,k A M K,k G E R,k G F A,k J T E,k K L F,k F T G,k A Q O,k A T Q,k K D I,k D L F,k D F A,k D G E,k A G K,k A J B,k G S Q,k I F Q,k I M B,k D E F,k E E B,k K G D,k K J D,k J J A,k G O G,k J I T,k E G G,k K L E,k I M M,k F F T]), ([P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k B G O,k D T T,k E D E,k A A F,k D I K,k B T R,k K K J,k K L A,k K L G,k B G M,k E L K,k A E F,k D A O,k D F J,k A E M,k A L K,k G F A,k E O J,k E O K,k E Q E,k A T Q,k E J B,k J Q I,k B M K,k D G E,k F M J,k B Q J,k A J B,k D E F,k D K Q,k D O F,k F F M,k B K S,k G J S,k D M O,k K L D,k E A R,k K L B,k E O O,k G S Q,k K J D]),
  ([N E F I,P I K S,P R S T,P F K R,P G K O,N F M O,P E G I,N D Q R,P I K R,N J Q R,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k E I A,k D E G,k D I K,k B G M,k I B A,k A E F,k D M O,k G F A,k A R O,k F Q R,k I B G,k I S S,k J A B,k A T Q,k I O Q,k D K R,k D A Q,k G A D,k A J K,k D D I,k D G E,k I B I,k D J D,k A J J,k D O F,k I G L,k E O T,k I A T,k F A G,k I B B,k J B J,k J D A,k J R M,k J T K,k E O J,k G R R]), ([P D E F,P G K O,P E F I,N J Q R,P M O R,N M Q R,P F K R,N D Q R],[k A A A,k A A B,k A A G,k A A L,k B S G,k I B A,k B G O,k D R M,k D T T,k E D E,k A M Q,k A L J,k A O A,k B G M,k A M T,k F F M,k F F O,k F F L,k G F I,k I F O,k E J B,k J J B,k A S R,k B D F,k F G B,k D D I,k D I T,k D M D,k F S M,k I M Q,k I O D,k G B E,k E R G]),
  ([N K O R,N D Q R,P R S T,N J Q R,N M Q R,P F K R,N K M O,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B B G,k B T T,k B G O,k D T T,k E D E,k D I K,k B R B,k D A A,k D L T,k E F Q,k E J R,k E L A,k K B O,k B G M,k A R M,k A D R,k A E F,k B R E,k A M I,k D K R,k G E R,k A I K,k G F A,k I B E,k A Q O,k G F E,k A T Q,k D F A,k B F B,k D G E,k A J O,k A K D,k G S Q,k I B L,k A K B,k I O L,k I O M,k A I B,k E J F,k D Q K,k E D R,k E D T,k I B F,k K L J,k K L K,k A F T,k A G D,k D A J,k D E F,k A Q A,k E O T,k F M J,k F M L,k I F Q,k I I K,k E J B,k J J B,k D F J,k D J K,k E O J,k I G S,k G A B,k G G F,k G R O,k I B D,k J T K,k E E O]), ([N D E F,P K O R,P F L O,P R S T,N J Q R,N M Q R,P F K R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k D T T,k E D E,k A A F,k D A J,k D E F,k D E I,k D E J,k D I K,k A A K,k A R M,k E I Q,k F M J,k F M L,k I L A,k A D Q,k A D R,k F O B,k B G Q,k E J B,k J I S,k J I T,k G B L,k B F B,k E O J,k I G Q,k A G R,k G G E,k K F K,k G G D,k E O T,k I F Q,k I K Q,k G A B,k D F J,k J T K,k D J K,k E F K,k G G G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P A B D,P E G I,N D Q R,P G L O,N I M O,P D E G,P F G K,N K M R,P R S T,P F K R,P J M Q,P D J Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k B G O,k E D E,k E K F,k A L J,k D I K,k A A K,k B G M,k F I E,k G D T,k G F K,k E O J,k E O R,k E O S,k E O T,k F T S,k J I L,k G F A,k B D F,k E J I,k E J K,k A T Q,k F D J,k K L I,k D G E,k K L L,k G R R,k J I T,k J T K,k E F K,k G G B,k G G G,k D J D,k D F J,k G A D,k I M M,k G G I]), ([P J M Q,P K O R,P R S T,N M Q R,P E L O,P Q R S,P F L O,P G L O,P F K R,N J Q R,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K L M,k B G O,k D T T,k E D E,k D D F,k D I K,k A A K,k B G M,k A R M,k F F L,k F O O,k A E F,k B G Q,k A I K,k G F A,k J Q L,k G F E,k A T Q,k B F B,k D G E,k D M D,k A J B,k F L F,k G S Q,k D O F,k A B S,k F G B,k A B R,k E T J,k I M F,k I B A,k I B K,k D Q K,k E D R,k D D I,k D O J,k I G J,k I B J,k D E Q,k F I E,k J I T,k J J B,k K L O,k D A M,k D A Q,k G G M,k I B G,k D M O,k F S G,k F S M,k G D M,k A B I,k E R R]),
  ([P F K R,N J Q R,N M Q R,P R S T,P E L O,P Q R S,P F L O,P G L O,N O S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k B T T,k D K G,k E D E,k A A F,k D D F,k D I K,k A A K,k D A A,k E L M,k A E F,k G F A,k A T Q,k D G E,k G R L,k G S Q,k B L L,k A B S,k A K S,k E T J,k F M B,k J J G,k K L L,k K L Q,k B K S,k E J B,k K L D,k F J A,k D F J]), ([N J M Q,N F K R,N O R S,N M Q R,P G L O,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D J T,k E J B,k B S G,k E D E,k D I K,k D G J,k F J A,k F M J,k A E K,k A J B,k D A O,k D F J,k D E F,k D O F,k E Q E,k I M S,k G J S,k J Q J,k E A R,k K J D,k E O O]),
  ([N K O R,P A B D,P R S T,P Q R S,N D J M,N J Q R,N F K R,N D J O,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k D A A,k D L G,k E B J,k E F Q,k K B O,k B G O,k D T T,k E D E,k A A F,k D D F,k D I K,k A A K,k D G J,k K F B,k K J D,k D J Q,k D O S,k B G M,k A R M,k E I Q,k E L L,k G I R,k I M F,k D E F,k G B F,k I M I,k B M F,k D K D,k F M L,k I F T,k A G Q,k B F B,k E M I,k J J B,k I I K,k D I D,k I G S,k A F B,k D T G,k G A B,k G S S,k A B S,k E O T,k E T J,k J T K,k I B D,k E E O]), ([N D E F,N D J M,N M Q R,P F L O,P K O R,N J Q R,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k E I G,k B G O,k D T T,k E D E,k D E F,k D E G,k D E J,k A A K,k D E T,k A Q R,k B K L,k B G M,k A R M,k F M L,k I I J,k I G E,k G E R,k I F Q,k F O B,k J I T,k D J O,k A Q O,k D F J,k B F B,k I G Q,k D F A,k G G D,k G A B,k D B J,k D J K,k F S I,k G G G,k E S A,k E F I]),
  ([N J Q T,P D F G,N D J M,N E F G,P R S T,P M R S,N I J Q],[k A A G,k J T K,k J M B,k G G F,k G R Q,k B K G,k D M M,k B E L,k B F A]), ([P D F G,N I J Q,N E F G,P F G M,N J Q R,P A B D,N D J M,P R S T,N M Q R],[k A A A,k A A B,k A A G,k A A L,k E D F,k B G O,k A L J,k D I K,k A A K,k F J G,k B G M,k G F L,k J I S,k B D F,k D M D,k G G G,k E F I,k E F K,k J M T,k K M B,k E O T,k G M R,k G S L,k J I D,k D M M]),
  ([N I J Q,P D E F,N J Q R,P I L R,P R S T,N F K R,N D J M,P J O R,P G L O,N K M O,P A B D,N M Q R,P K O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k E D F,k K F K,k B B F,k J I T,k B G O,k E I A,k A A K,k D G J,k F F L,k K F B,k B I J,k B G M,k B A S,k A J B,k I M F,k D O F,k B D O,k D Q K,k B E G,k D M I,k K M D,k D F J,k I M M,k I O I,k G G I,k G F T,k D F Q,k G A D,k D I T,k I G J,k I S T,k D B D,k E Q T]), ([P A B D,N J Q R,P G L O,P I L R,P R S T,N F K R,N M Q R,P F L O,P Q R S,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D A A,k B G O,k E D E,k A A F,k D I K,k A A K,k B G M,k J A O,k E L K,k E L L,k J J E,k K L S,k B M B,k E O J,k E O O,k K F K,k D L F,k K L T,k K F B,k B B F,k K M A,k I M F,k K M E,k D Q K,k F J D,k F I E,k D F J,k D E Q,k I O I,k I G J,k G F T]),
  ([P K O R,N A B D,N F K R,P Q R S,P R S T,P J M Q,P E L O,N M Q R,N J Q R,P F L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k E D E,k A A O,k D A J,k D A L,k D A M,k A L J,k D D F,k A A K,k D A O,k D A Q,k B G M,k F F L,k G E Q,k F J D,k F J I,k G E S,k G F L,k D B F,k J I T,k D D G,k B D F,k G G M,k K J I,k D M D,k E F I,k G G G,k E S K,k F T L,k K B E,k E R R,k D O S,k E D R,k G D M,k G D O,k F S G,k A O B]), ([N J Q R,N M Q R,P R S T,P E L O,P Q R S,P F L O,P G L O,P I L R,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T T,k K L R,k B G O,k E D E,k A A F,k D D F,k A A K,k D A A,k D G J,k J A Q,k K M F,k B G M,k J A O,k E L K,k E L M,k A J B,k D A J,k D A O,k B D F,k J J E,k K L S,k D O F,k F F L,k K M G,k F G B,k D M D,k E F O,k B F M,k I O D,k G G G,k E S G]),
  ([N A B D,P G K M,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k E D E,k D A J,k A L J,k D A O,k B G M,k F F L,k G F L,k G G G,k B D F,k D M D]), ([P D F G,P F K M,N D J Q,P F K O,N A J Q,P D G K,N A D E,N K R S,N M Q R,P Q R S,P R S T,N D J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A I L,k G G G,k K M J,k E D E,k G G F,k A A F,k G F F,k G F B,k D T G,k F J G,k E E M,k E L K,k D D R,k D J K,k D M D,k J Q G,k F S J,k E R F,k E T K,k G R I,k G M F,k D B L,k D D I,k F T O,k I G S,k G A S,k G Q D]),
  ([N K O R,N A J Q,P R S T,P Q R S,N D J O,N D J Q,N B J Q,P E G I,P I K Q,N D J M,N M Q R,N G I K,N K M O,N A J O,N O R T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K F K,k D L B,k D A A,k D L T,k D S L,k E B J,k E F Q,k K B O,k B D A,k E I G,k B G O,k D T T,k E D E,k E K T,k D E T,k K F B,k A D F,k A M I,k A R F,k B B B,k B F M,k E D R,k B F D,k B K L,k B G M,k G E R,k K M J,k B F B,k B A E,k D K D,k A Q O,k A T Q,k E M I,k D F A,k D G E,k D I D,k F T D,k A J O,k F T E,k K M K,k G O K,k A I M,k D B T,k I G A,k K K L,k D B O,k A T M,k G Q D,k G F T,k K J D,k A T A,k A L A,k D D I,k D M O,k D I I,k E T O,k F T O,k J Q G,k G R F]), ([P F G L,N D J Q,P I K Q,P E G I,P Q R S,P R S T,N D J M,N L R S,P G L O,N F K O,N M Q R,N A J M,N K M O],[k A A A,k A A B,k A A I,k A A L,k A A M,k D A G,k K F K,k A S M,k I O I,k E I G,k B G O,k E D E,k E G T,k E I A,k A A K,k D G G,k D A E,k K F B,k A S F,k A S K,k A Q R,k B G M,k B A S,k F T E,k G O F,k K L I,k I M J,k I F Q,k I F R,k E F I,k K A B,k B T T,k D E F,k E E F,k D S Q,k A B J,k G F T,k K M I,k D D I,k I G J,k F D G,k D B R,k D R I,k F I G,k G G B,k J Q G,k D D L,k I S B,k F S L,k F T R,k G G I,k D M O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P G K M,P A B D,N A J Q,N I Q R,P R S T,N D J M,P K O R,N D J Q,P F L O,P I K Q,N O S T,N A J M,N F K O,N M Q R,P D F G,P D G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K F K,k B T T,k G G G,k A K O,k G O Q,k B G O,k E D E,k G M O,k B Q O,k G F F,k A A K,k D E T,k D A A,k A S F,k A K M,k B Q K,k D S F,k B G M,k J E S,k D J K,k D M D,k G E R,k A S L,k D T S,k F T A,k B Q J,k G A B,k F F L,k A Q O,k B G D,k D I O,k G G D,k D E J,k D F A,k I G O,k I G Q,k A I A,k F T D,k G G B,k G Q B,k D B R,k D I I,k I K O,k F T O,k A G J]), ([P A B D,N D J Q,P R S T,P D F G,N I Q R,N A J Q,P F L O,N K M O,N M Q R,N D J M,P K O R,P I K Q,N O S T,N A J M,N F K O,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A L,k K F K,k B T T,k B G O,k E D E,k E I D,k G M O,k A A K,k D E T,k E L A,k B G M,k E M I,k F J G,k J E R,k G E R,k J F A,k D I D,k A Q O,k K M O,k D F A,k E F I,k G M K,k G Q A,k J M T,k I I J,k D I I,k D E J,k F T O,k F F L,k G R E,k D M I,k D M M,k G L L,k J I D]),
  ([N M Q R,P E L O,P R S T,P F L O,N O S T,P Q R S,N L R S,P G L O,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T T,k B G O,k D E E,k E D E,k A A F,k A L J,k D D F,k D I K,k A A K,k B G M,k E L K,k A L I,k A D R,k A E F,k A B K,k G F A,k A T Q,k D G E,k A J B,k I M B,k E E F,k K M I,k B M K,k B O I,k E S S,k F A S,k F B R,k F D G,k F F I,k J Q R,k J T E,k B M L,k F O Q,k B O G,k J I L,k A D G,k A M E,k K E T,k A D F,k A M A,k A R B,k B G Q,k E T B,k I G F,k B K R,k D K D,k F R S,k E D O,k K M L,k I A A,k K M M,k D F J,k F J G,k J Q G,k K M Q,k D A M,k D B A,k K M J,k G J E,k E F I,k G D A]), ([N D J M,N G I R,P Q R S,P R S T,N J M Q,P E G I,P G L O,P F L O,P D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K F K,k A J F,k E D E,k A A F,k E L K,k B M E,k I I E,k I I G,k I O E,k D E J,k D E Q,k D F J,k F F L,k F I G,k G L F,k J Q G,k D M L,k B E S]),
  ([P A B D,N E F G,P D F G,N G J M,P R S T,P Q R S,P D J M,N A M Q],[k A A B,k A A L,k D I K,k E O M,k F T S,k J G L,k J T E,k D M M,k G S L]), ([N E F G,P D F G,N I K O,N B M Q,P E L O,N G J M,P R S T,P Q R S,P D J M,N A M Q,N D M Q,N G I K,N G Q R],[k A A B,k A A G,k A A I,k A A L,k A A M,k K M T,k D M L,k A I I,k G E S,k A A R,k D A M,k G K T,k G E T,k D D G,k G G M,k F R S,k D B K,k E D O,k K J F]),
  ([N D E F,N G I K,P R S T,P Q R S,P J O R,P D J M,N A M Q,P F L O,N I K O],[k A A A,k A A B,k A A G,k A A I,k A A L,k D J R,k D K E,k E D E,k E I D,k D A J,k D E F,k D E J,k D I K,k A A K,k G F D,k G A F,k F M J,k I G Q,k E O M,k F T S,k J L I,k J T E,k K D K,k K D M,k G S K,k E E F,k E D O,k A R E,k G M E,k D F G,k D E S,k A G R,k I L D]), ([N G K M,P J O R,P Q R S,P R S T,N A M Q,P G L O,N B M Q,P E L O,N D M Q,P F L O,P M S T,N J M Q,P D F M,N I M O,N K M R,N G M O,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B F R,k J F E,k B F K,k B F E,k E D E,k E G L,k D D F,k D I K,k A A K,k B F Q,k B F I,k E F M,k A F M,k A E E,k B D J,k G B K,k B D D,k B D K,k B E J,k D Q Q,k A T Q,k J I J,k K M S,k D G E,k E S O,k K O B,k A J B,k J F M,k F F L,k D O F,k K O A,k G Q E,k D A O,k D F J,k E O M,k I M M,k I M S,k J T E,k B L I,k I S S,k J S S,k E D R]),
  ([P F G L,N D J Q,P G L O,N O R S,N J Q R,N I J Q,N J M T,P R S T,N D J O,N L R S,P J O R,N J M O],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A S M,k D I M,k D L I,k D L J,k K L F,k G J Q,k B O E,k I O E,k B T F,k A A K,k A S K,k A D R,k A E F,k D A E,k K D M,k D A O,k K F B,k G M J,k G F A,k G S O,k K L I,k D K Q,k K F K,k I I L,k A T Q,k B A K,k J A J,k G O D,k A E M,k D E F,k D G E,k D G R,k D S O,k I M B,k I M S,k G S Q,k A J J,k K M R,k E E F,k B L I,k K J D,k K E L,k I S T,k J S S,k J I T,k E Q L,k D F Q,k I M M,k G S M,k F F T,k I E M,k D O E,k B J M]), ([P A B D,N J M R,N O R T,P R S T,N E M O,P Q R S,P J O R,P D J M,N A M Q,P F L O,P G L O,N I J Q,N D J O,N L R S,N J M O,P M S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D A A,k D T T,k E D E,k D S T,k D D F,k D I K,k A A K,k A R M,k A D I,k E S O,k F T T,k A D R,k A E F,k A E M,k E O M,k F T S,k A I K,k E Q L,k J T E,k G F E,k G S K,k K O E,k B F B,k A R E,k A R R,k D F J,k D T Q,k D F G,k D F Q,k F J A,k F J I,k G J M,k G S L,k I E L,k A G R,k A I G,k J L O,k E E R,k I L B,k E M I,k B F A,k D E Q,k D I D,k D M M,k G S J,k G S S,k F F L,k D D Q,k K O B,k B J E,k J I J,k J J J,k E F M,k D R A,k F T I]),
  ([N A B D,P F L O,N B M Q,N J M Q,P Q R S,P R S T,N D M O,P J O Q,P E L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B M D,k B G O,k E D E,k D A J,k D A M,k A L J,k A A K,k A A R,k D A O,k D A Q,k A F M,k B G M,k F F L,k G I G,k F J A,k F J I,k G E S,k G F L,k G E T,k B L F,k D B J,k D D G,k B D F,k D B K,k F R S,k D M D,k E D O,k G B J,k K J F,k E F M,k G G M,k J I J]), ([P D J M,N E M O,P R S T,N O R T,P Q R S,P J O R,P A B D,N A M Q,P F L O,P G L O,N I J Q,N D J O,N L R S,N J M O,P M S T,P M R S],[k K O F,k F M E]),
  ([N L O R,P Q R S,P R S T,N O S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T T,k D T T,k E D E,k A A F,k D D F,k D I K,k A A K,k D A A,k D S Q,k E B Q,k E G I,k K E F,k A R M,k E L K,k A E F,k K M R,k A I K,k B S T,k F D J,k F F K,k F M I,k F O L,k F R F,k F R G,k F R L,k F R Q,k F S B,k K E L,k G F E,k B S R,k A M K,k A R K,k D F D,k B B O,k D G O,k I R I,k B G I,k D K L,k B K D,k B M E,k B F B,k F R M,k I O L,k E J E,k E J F,k G A A,k K O G,k K O D,k K O I,k A G M,k A J F,k I I E,k I O E,k D E J,k D F J,k F F L,k G G G,k D M D]), ([N F G L,N D J M,P R S T,P L O R,N K Q R,P F G M,P Q R S,N E F G,P A B D,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k D M F,k E D E,k D I K,k D F J,k J F J,k F J D,k G M R,k K M D,k E O R]),
  ([N D J Q,P K M Q,N K M O,P F K Q,P D E F],[k A A B,k A A L,k A A M,k G L S,k D I K,k D O J,k A E F,k G O F,k G F A,k D G E,k A T Q]), ([N D J M,P F L O,P R S T,P Q R S,P A B D,N O S T,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k F R D,k B G O,k D T T,k E D E,k E I A,k E I D,k A A F,k B R M,k D D F,k D I K,k A A K,k D E T,k K F B,k A R M,k B O R,k B B K,k E I Q,k E L L,k G E R,k I M E,k I Q L,k I S K,k B A D,k I M I,k A Q O,k B G Q,k F S B,k A T Q,k B F B,k D F A,k B A A,k B K R,k B K T,k K A B,k D G E,k D O F,k F R S,k I T L,k A K A,k A J T,k F L L,k A I A,k J A S,k F I T,k J J E,k I L Q,k D E J,k F F L,k K O L,k D M D,k A B S,k E O T,k J A T,k E T J,k J T G,k J T K,k B F L,k I A T,k D M I,k K O K,k J A J,k E G J,k J B R,k K A K,k I B A,k I B J,k D O J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F L O,P A B D,P R S T,P L O R,P Q R S,N O S T],[k A A A,k A A B,k A A L,k A A M,k K O M,k E I A,k D I K,k A E F,k E O J,k E O M,k J T E,k I T B,k A J K,k G L A,k A J J,k B K S,k F T S,k K A B,k F D J]), ([P D J M,N E F L,P D F L,P Q R S,P R S T,P A B D,P L O R],[k A A A,k A A B,k A A L,k E I A,k E I B,k E I D,k D I K,k F S F,k E O J,k E O M,k D Q E,k J T E,k K L F,k G L B,k K D K,k B K S,k D Q F,k K A B,k G S R,k F D J,k F T S]),
  ([P K M R,N F J R,P D E F,N J Q R],[k A A A,k A A B,k A A L,k B G O,k D T T,k A A K,k B G M,k J A K,k J I S,k D M O,k F F O]), ([P D J Q,N D J M,P D F L,P R S T,P L O S,P D E F,P Q R S,P A B D],[k A A A,k A A B,k A A G,k A A L,k A M B,k K F K,k F M F,k E D E,k E I A,k E I D,k D D F,k D I K,k G E M,k A A K,k K F B,k F O O,k A B S,k E O T,k B G Q,k E T J,k B A A,k D O F,k I A T,k K O R,k K A K,k J T K,k G R S,k D Q F,k K D K,k K D Q,k B L E,k B L R]),
  ([P D E F,P A B D,P R S T,P Q R S,P D F L,P L O S,P L O R],[k A A A,k A A B,k A A G,k A A L,k B G O,k D K G,k E I A,k E I B,k A A F,k G E M,k A A K,k B G M,k F S F,k D O T,k K O Q,k D Q E,k K O S,k G L G,k G O I,k F S B,k K A B,k G Q A,k D I I,k E M R,k J M T,k J Q G,k K E B,k D Q F,k G R G,k G S R,k F T O,k F D G]), ([P J Q R,N D J M,N F G L,P R S T,N I J T,P L O R,P Q R S,P A B D,N B D G],[k A A A,k A A B,k A A G,k A A L,k A A M,k F D G,k F M F,k J Q G,k B G O,k E I A,k E I B,k A A F,k A A K,k D F J,k B G M,k F S F,k D T I,k G M O,k D T M,k J E T,k D I E,k G L K,k G O S,k F S B,k K A B,k G Q A,k J M T,k D I I,k K E B,k F T O,k D T Q,k G R J]),
  ([N D J Q,N M Q T,N F G L,P R S T,N J Q R,P D G L],[k A A G,k G S T,k A A F,k D T Q,k D T I,k K E B,k G O S]), ([N D J M,N F G L,P R S T,N I J Q,P A B D,N I J T,P L O R,P Q R S,N B D G,N G I O,P L O S],[k A A A,k A A B,k A A L,k K Q A,k E I A,k E I B,k E I D,k D I K,k A A K,k J J A,k F S F,k J I S,k B E B,k D T M,k K A K,k D I E,k G L K,k F S B,k K A B,k J M T,k K Q B,k E O T,k J L Q,k J T K,k K D K,k G R T,k D T Q]),
  ([P A B D,P Q R S,P R S T,P L O R,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K O O,k B G O,k E D E,k E G T,k E I B,k E I D,k B R M,k D I K,k A A K,k D G K,k E B R,k B G M,k F S F,k A D R,k B I F,k K O T,k G E R,k D E F,k A Q O,k F M J,k F M L,k F M Q,k F M R,k F M S,k D F A,k D K D,k E E E,k A G K,k E M I,k B J R,k I F Q,k F O A,k K Q D,k E O J,k E O M,k E J B,k J I K,k J L I,k J T E,k F D J,k B E B,k K D K,k F T S,k D I E,k D T Q,k G S T]), ([P Q R S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K L I,k B G O,k D T T,k E D E,k E I A,k D I K,k A A K,k B T M,k B G M,k A R M,k A E F,k B T Q,k A I K,k K O J,k G F E,k K A E,k K Q E,k B F B,k A A O,k D A J,k D A K,k D A O,k F F L,k G E O,k F J D,k F J G,k F J I,k G E S,k D M D,k D B D,k J Q G,k D Q K,k D M F,k F K B,k J E T,k B D L,k G D E,k B E B,k F F I,k J J A]),
  ([P D J M,N J Q S,N I J Q,N A B D,P L O R,N L O S,N G K O,N Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D G,k B G O,k D A J,k D A L,k D A M,k B R M,k E M E,k D A T,k D D F,k A A K,k A A R,k D A O,k D A Q,k B G M,k F F L,k G E Q,k F D R,k F J A,k G E S,k G E T,k D R S,k E J A,k D D G,k D B K,k J I K,k E S I,k E L D,k K E G,k F E R,k D S R,k E F R,k D M O,k J J O,k F S G,k G G M,k F D K]), ([P D J Q,P L O R,N A B D,N Q R S,P Q S T,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k D T T,k E D E,k D A J,k B R M,k E L G,k E M E,k A L J,k D A T,k A A K,k A A R,k D A O,k D A Q,k D A S,k B G M,k A R M,k F O T,k F F L,k G E M,k A L I,k F D S,k F D T,k G E S,k G F L,k F J T,k J I L,k D B A,k D B J,k D D G,k D M F,k B D F,k J F O,k D M D,k D Q B,k F E Q,k G J F,k K Q G,k G G G,k G G I,k E F F,k J E L,k D M O,k F E A,k F S G,k K E G,k F D K,k E F R,k G G R,k J J O]),
  ([N D J Q,P G L O,N K Q S,N E F L,P D F G,P F G K,P L O Q,P D F L],[k G M Q,k G O J,k J G A,k D Q B]), ([N D J M,N J Q S,N I J Q,P F L O,N G K O,N Q R T,N A B D,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D G,k E J K,k E J J,k K M J,k B G O,k D A J,k D A M,k E L T,k E M F,k A A K,k D A O,k D A Q,k D A S,k D A D,k D A F,k E F J,k B G M,k F F L,k J I L,k F J E,k G E S,k G G I,k G O J,k K E M,k E F F,k J J F,k D D G,k D M O,k K Q I,k K E G,k F S G,k D S O,k E F R,k F D K,k J J O,k G G M]),
  ([N A B D,P J Q R,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k E D E,k D A J,k D A M,k B T I,k E K G,k E L G,k E L S,k E M E,k E M G,k A L J,k D D F,k A A K,k A A R,k D A O,k D A Q,k D A R,k D A S,k B G M,k F O T,k F F L,k G E M,k B T G,k A L I,k F J A,k F J G,k F J I,k F J O,k G E S,k G F L,k G E T,k A J B,k J I L,k D B A,k E E R,k D B J,k D D G,k D M F,k B D F,k D B K,k D O F,k B E B,k J E I,k D M D,k F A E,k B J S,k J I K,k J O I,k F E Q,k J O Q,k B A I,k K Q J,k D Q F,k A L T,k E S T,k E T A,k K Q I,k B B M,k D S O,k G J F,k A F A,k F E D,k K Q K,k E S G,k E S I,k E A M,k E L D,k K E G,k F E R,k E F R,k D M O,k J J O,k F S G,k G G M,k F D K]), ([P G L O,N J M Q,P L O Q,P J Q R,P I O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J E K,k D T T,k E D E,k D I K,k A R M,k A E F,k E O R,k A I K,k G F A,k E M J,k A T Q,k D G E,k A J B,k D O F,k I M B,k D I A,k G O O,k B E B,k J I K,k F J A,k F M J,k D F J,k D E F,k I R A,k F G F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P L O S,P F L O,P R S T,P A D M,N K Q S,P J L O,N J M R,N Q R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k J B M,k J Q Q,k E I A,k E L S,k D I K,k E T I,k K A M,k A E E,k I A Q,k F F A,k D G E,k A T Q]), ([N D F L,P B D M,N J M R,N J M T,N J M Q,P R S T,P A D M,P J Q R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T E,k B G O,k D T T,k E D E,k D I K,k D A S,k D G K,k E G Q,k E K G,k E K Q,k E L S,k B G M,k A D Q,k A E E,k A E F,k E O R,k K Q M,k G A I,k G A J,k G O E,k A S L,k A Q O,k A T Q,k B A F,k A S O,k D F A,k D G E,k A G K,k A J B,k I F Q,k D O F,k I M B,k I Q B,k D E F,k J S R,k F G F,k K Q O,k B G G,k D R E,k E E B,k E G J,k J G E,k B G F,k G A G,k I R D,k J I K,k D J G,k D F Q,k F F M,k G O B,k D M O,k I I R,k D O B,k G M T,k B I D,k E J S,k J R O,k J S Q,k E Q K,k J M Q,k I A O]),
  ([N L O S,N G L O,N F L O],[k A A B,k A A I,k A A L,k D T K,k D Q B,k D I K,k G E M,k A D R,k D E F,k I F Q,k A G K,k A G L]), ([P I L O,N D M R,P K Q R,P A B D,P L O S,N K Q S,P L O Q,N J M Q],[k A A A,k A A B,k J K G,k J I K,k B G O,k D K G,k I A S,k B G M,k E M K,k D I I]),
  ([P F G L,N J M R,P K Q R,P A B D,P L O S,P L O Q,N J M Q,P I O S,P B D M,N F L O,N J M T,P Q S T,P J Q R,P G O Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k A B A,k K L F,k B M K,k D T T,k E I A,k A D S,k G E S,k A A K,k D K M,k B A R,k A B E,k D F L,k J Q K,k D G G,k K A G,k A J B,k B T E,k F B B,k I Q B,k B T B,k I K A,k B L K,k J S R,k E Q L,k D E F,k B L A,k G E M,k K A K,k D D J,k A M L,k I A Q,k K Q S,k J B K,k D F S,k G E T,k D M R,k E T L,k E T Q,k J I O,k E A D]), ([P D J M,P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K Q F,k E D E,k E I A,k A L J,k D D F,k D I K,k A A K,k E D A,k E G Q,k E K G,k E L S,k K Q L,k A L I,k A B Q,k A D R,k A E M,k E O J,k E O K,k E O M,k E O R,k G E R,k K Q M,k K L F,k K Q Q,k A Q O,k A J M,k G O J,k D F A,k A J B,k K Q R,k A G K,k I M B,k K A M,k K D I,k B E A,k E E T,k K Q T,k A I O,k D M F,k F J A,k F J I,k F F L,k J I O,k D E L,k E D Q,k I J F,k J S R]),
  ([N J M Q,N D J M,P G O Q,N F J M,P F O Q,P L O Q,P J Q R,P I O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k I Q G,k K Q M,k E D E,k I J G,k D F L,k D E L,k G E S,k F F L,k D M F]), ([N E F G,N F G L,P L O S,P L O Q,N G I K,N D J Q,P Q S T],[k A A A,k A A B,k A A G,k A A M,k D M F,k B D A,k E D E,k D F J,k J E I,k B F D,k F J G,k B F B,k J O I,k D M D,k J G A,k G M Q]),
  ([P G L O,N I J T,P L O S,P R S T,P D G K,P Q S T,N I J R,N G I K,N G I O],[k A A A,k A A B,k A A J,k A A L,k K Q F,k B E B,k E I A,k D D F,k E L S,k J K F,k K A M,k J E I,k E T B,k J O I,k I A E,k J G A]), ([N F G L,P L O S,P J M Q,P Q S T,P A B D,N D J M,N D J Q,P R S T,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q F,k B D A,k B G O,k E D E,k E I A,k A A F,k D I K,k A A K,k D F J,k E D A,k E K G,k E L S,k B F D,k B G M,k K A M,k D T I,k F J E,k F J G,k F J O,k K R D,k B F B,k D K D,k F F L,k E M I,k D E L,k D I D,k K R E,k D I E,k D J M,k G O S,k G A B,k E L O,k G E Q,k G G D,k J J F,k I J E,k I J B,k K A G,k J O O,k F D D,k J Q B,k J T M,k D T O,k E Q B,k G K S,k I A J,k F S T,k D I I]),
  ([N F K Q,N I J R,N Q R S,P F G O,N D J Q,N D J M,P D E F,N K Q S,P L O S],[k A A B,k A A G,k A A J,k A A L,k A A M,k D O R,k J B M,k A A F,k E G Q,k G E M,k A A K,k G F T,k D G K,k D O T,k I Q M,k G O I,k J J F,k E L O]), ([P F K Q,P L O S,P Q S T,P J M Q,P A B D,N D J Q,N K M O,P D E F,P K Q R],[k A A A,k A A B,k A A L,k A A M,k K O L,k E I A,k D I K,k K A G,k A E F,k J T M,k G F A,k E Q B,k A T Q,k I A B,k D G E]),
  ([N E F K,P F G O,P G O Q,N D J M,P E G I,P Q S T,N G L O,N F K Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k D O R,k I I S,k E D E,k A A K,k D E R,k F I G,k G E O,k J O I,k D J E,k I O R,k G A D,k G G I]), ([P L O S,P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q F,k K R A,k B G O,k D T T,k E D E,k E I A,k D I K,k A A K,k E D A,k E G Q,k E K G,k E L S,k E M E,k K Q L,k K F K,k B G M,k F O T,k K A M,k E O R,k K F B,k J I L,k I M F,k K R B,k D K K,k D Q K,k K R F,k A Q R,k B A A,k G E S,k I F Q,k D O F,k D F L,k D E F,k F G F,k K R I,k I R A,k K R J,k G F T,k A S S,k I Q M,k A S T,k B I O,k A O D,k F F Q,k F F S,k K R G,k J O I]),
  ([P F L O,P K Q S,P Q S T,P L O Q,N F I K,N E J Q],[k A A A,k A A B,k A A I,k I O S,k I J Q,k B G O,k D T T,k J O I,k D E J,k B G M,k F F S,k D M O]), ([P K Q S,N G I K,P L O Q,P Q S T,N L O S,N D J M,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k B L Q,k F Q T,k E D E,k A A K,k D E T,k B L O,k D E B,k I M B,k F I O,k F B K,k E E B,k I R D,k D F Q,k G G I,k K R L,k D Q B,k K Q R,k G E M,k J E I,k D E F,k J O I,k F M Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P K M Q,N Q R T,P O S T,N K M O,N I J R,N D J Q,P D G K],[k A A L,k G O Q,k A A K,k E F F,k J J F,k K E G]), ([P K Q R,P O S T,P I M Q,N I J R,P D G K,P A B D,N K Q S,N G K O,N D J M,P D F G,N M Q S,N K M O,N D J Q,N I J T,P I K Q],[k A A B,k A A L,k J O G,k D I K,k K R O,k E F J,k G G G,k D T D,k D T F,k K B D,k I A E,k J M D,k E Q B]),
  ([N F L O,N I J T,P I M Q,N D J Q,N K M O,P D F G,N Q R S,N I J R,P A B D,N K Q S,N D J M,N M Q S,N L O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k E B R,k E D E,k E I A,k A I I,k G M O,k E B M,k E L G,k G E G,k A I G,k J E M,k E D Q,k E M I,k D I D,k G O R,k K R Q,k E F S,k G M Q,k D T A,k D T D,k G O Q,k K B T,k E L D,k J Q A]), ([P E J Q,N D J Q],[k A A B,k A A I,k A A L,k A G R,k D I K,k G B L,k A D Q]),
  ([N F L O,N I J R,N D J Q,N K M O,N Q R S,N I J T,P A B D,N K Q S,N D J M,N L O S,P Q S T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k D Q B,k K Q R,k E B M,k G E M,k A S K,k D E F,k D F L,k I F T,k J E J,k J Q B,k K R R]), ([N I J R,N K M Q,N L O S,N D J M,N I J T,P Q S T,P J Q R,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k E L D,k K Q L,k E I I,k B G O,k D T T,k E D E,k E G T,k E D A,k E G Q,k E K G,k E L G,k E L S,k D D F,k D I K,k A A K,k K F B,k B K L,k B G M,k E I R,k A R M,k B Q D,k A A T,k E O R,k B I F,k B A A,k I M F,k K R B,k B A E,k F Q K,k K R S,k I M G,k D O F,k B K R,k E R I,k A T Q,k B F B,k E E B,k K R M,k D G E,k K R T,k G O G,k I J Q,k I Q O,k D E J,k F F L,k F G F,k G F T,k D M D,k I R D,k D I T,k D O M,k D O R,k D F Q,k G G I,k D M O,k G B E,k G L Q,k I Q A,k J Q A,k J Q B,k E F J,k G G G,k D F J,k I Q Q,k E G J,k K B D,k K B T,k J M D,k I A B,k E Q B]),
  ([P I J R,N D J M,P L O Q,P I L O,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k B G O,k D T T,k E D E,k A A K,k K F B,k B G M,k F M M,k I M E,k D E F,k B G Q,k F F Q,k B A A,k D M O,k D O F,k G G I,k F G F,k D F Q,k I R D]), ([N G L O,N L O S,N Q R S,N D J M,P Q S T,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G G,k D K F,k D R E,k D T K,k E G J,k K Q R,k K F K,k K Q L,k B G O,k D T T,k E D E,k E G T,k E I E,k E G F,k E G Q,k E M E,k D I K,k A A K,k B G F,k G E O,k A S J,k K F B,k B G M,k F O T,k J G F,k E O R,k B I F,k A D K,k I M E,k I M F,k J I L,k A K L,k K R S,k I M G,k D I G,k B G Q,k I J O,k E E B,k G L E,k B A A,k D E F,k K S B,k K R M,k D O F,k E D Q,k F G F,k I R D,k D F Q,k G G I,k D M O,k F F S,k K S A,k K O L,k K R O,k E B K,k J O G]),
  ([P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q F,k K R A,k K R K,k B G O,k D T T,k E D E,k E G T,k D I K,k A A K,k E K G,k E L G,k E L S,k E M E,k K Q L,k K F K,k K S D,k B G M,k E I R,k A R M,k F O T,k A E E,k B I F,k E O R,k K F B,k K Q M,k F Q K,k J I L,k F F A,k K R S,k I M F,k I M G,k B F B,k D K K,k A T Q,k I J R,k D K D,k D Q K,k E E B,k B K R,k D G E,k D E Q,k E M I,k K S B,k K R M,k E R T,k F I G,k D I D,k K R T,k K S A,k G O R,k I J Q,k G O F,k J J F,k B F L,k D B Q,k I O I,k E G M,k F F L,k D F J,k D M I,k G M R]), ([N F Q R,N O R T,P F I K,P I K O,N Q R S,P F I L],[k A A A,k A A B,k A A G,k A A J,k J B B,k J D B,k E I A,k E I E,k E L S,k B I G,k K B M,k F Q I,k E E I]),
  ([N D J M,N J Q R,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k D L I,k E J I,k B G O,k D T T,k E D E,k E G T,k E I A,k E I E,k A A F,k B T I,k E K Q,k A A K,k K F B,k A L L,k A M B,k B G M,k F M L,k F Q B,k E I Q,k B T G,k B I F,k I M E,k I M F,k J Q T,k J R B,k D E F,k B A E,k E L L,k I M G,k B G Q,k D Q K,k B R F,k B S S,k F F O,k A T Q,k B A A,k J Q L,k I J L,k D K R,k D L D,k D M O,k D O F,k B L M,k B M J,k A S T,k G G I,k F G E,k K A M,k E L D,k A S S,k D F Q,k E E B,k F G L,k I M T,k I O F,k D D I,k J Q S,k J R A,k J T I,k E D L,k E L B,k K S F,k F A J,k J S A,k K B S,k J B G,k E E I]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k K Q F,k K S E,k E D E,k D I K,k D L I,k E J I,k K S G,k G B M,k F J D,k I R I,k A E M,k D A O,k A K G,k E O J,k E Q F,k E K K]),
  ([N J Q R,P D J M,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k E J I,k D J S,k E D E,k D I K,k G B Q,k F J D,k I R I,k A E M,k D A O,k A K G,k E O J,k E Q F,k E K K]), ([P D J Q,P D J M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K S I,k D T T,k E D E,k D D F,k D I K,k A A K,k D A E,k A R M,k A E F,k D A G,k E K I,k E L T,k A I K,k K S J,k G F E,k A M F,k E O R,k F O T,k B F B,k E T B,k A A R,k D A J,k D A O,k E J K,k F F L,k F J A,k F J E,k F J O,k G E S,k D M D,k J K D,k D B J,k D M F,k B E B,k J I K,k B M M,k E S I,k E S O,k E L D,k E F L,k F E O]),
  ([P D F G,P D J M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K S I,k K S K,k E D E,k E I A,k A I I,k D D F,k D I K,k G E G,k G E S,k D A E,k A M A,k G M O,k K R S,k F J A,k G E T,k A B Q,k D A G,k D L J,k E D B,k E G R,k E L T,k A B O,k B E M,k I J T,k J I K,k D F A,k B E B,k E A E,k A G K,k D D T,k D J M,k D M F,k K A M,k F S O,k G A B,k F F L,k A B G,k G E Q,k D A J,k D E L,k D J J,k E O K,k E O M,k I J F,k E J D,k J I O,k B L K,k E R Q,k I J B,k J S S,k G D L,k E D R]), ([N D F I,P E G I,P G O Q,P D E F,N D M R,N G L O,P I O S,N K R S,N F K Q],[k A A B,k A A I,k A A L,k A A M,k D F S,k G A D,k J B Q,k D J E,k I A L,k G E O,k I I S,k D E R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P E F I,P F G O,P G O Q,N J M R,P K Q R,P D E F],[k A A A,k A A B,k A A L,k D T T,k G E D,k F F M,k I O R,k J I O]), ([N I L O,P D E F,P G O Q,N D M R,N G L O,P I O S,N K R S,N F K Q,N E F I],[k A A B,k A A G,k A A L,k A A M,k D M R,k D G I,k G E T,k A J B,k K S M,k I M B,k D Q O]),
  ([P D J M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K S I,k K S K,k K S L,k B G O,k E I A,k D I K,k D A E,k A M A,k K R S,k D A O,k D F L,k B G M,k A E F,k A E M,k B T L,k D A G,k D L J,k E G R,k E K I,k E L T,k E O K,k E O M,k G F A,k B T O,k I J O,k K Q M,k A T Q,k D E F,k E G J,k D G E,k K A M,k A J B,k K S O,k D O F,k I M B,k I Q B,k D M O,k F G F,k B E A,k B L K,k E E T,k B L A,k J S S,k K A K,k E Q J,k I A Q,k K S Q,k I R D,k J K K,k D F Q,k I A M]), ([P I L O,N D J Q,P L O S,P D E F,P F G O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S I,k K S R,k B G O,k D T T,k E D E,k E I A,k A A F,k D D F,k D I K,k G E M,k A A K,k D A E,k D L K,k B G M,k E L K,k A E F,k D O T,k D A G,k D L J,k E G R,k E L T,k K E M,k F Q A,k A B L,k G F A,k J K L,k K A M,k G M S,k K S B,k B R R,k J I L,k A T Q,k D A O,k J K F,k D G E,k E Q A,k F B L,k J A M,k D F Q,k G G I,k D M O,k I O R,k F F S,k G F S,k B J I,k I A J,k I O T,k J O J,k D I I,k B K F,k E O F,k J Q D,k K A K,k G T T,k D O J,k I Q M,k G T J,k J J F,k J B R,k E L O,k D G K,k G L M]),
  ([P D F I,P I Q R,P L O S,P R S T,P F G O,N D J Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S I,k K S R,k K S S,k D T T,k E I A,k A A F,k D I K,k G E M,k G E T,k A A K,k D A E,k D O T,k A T J,k D M R,k E A F,k I M O,k G G I,k D A G,k E G R,k A T I,k F F Q,k F F S,k G F S,k K D A,k D G E,k G M S,k I O R,k D G K,k I O T,k D A O,k J K E,k G O I,k B K F,k E Q A,k E L O,k J Q D,k J J F,k K A K,k I Q M,k G T T]), ([P F K Q,P A B D,P R S T,P K Q S,P K Q R],[k A A B,k A A L,k A A M,k D I K,k A E F,k G F A,k A T Q,k D G E,k I A B,k I F I,k A E T,k E Q Q]),
  ([N G L O,P D E F,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K S I,k K S R,k B G O,k E D E,k E G T,k E I A,k E I B,k A A F,k E G F,k D I K,k A A K,k D A E,k K F K,k B G M,k F F L,k E L K,k B O Q,k A E F,k B I F,k B T L,k D A G,k E G R,k K F B,k D M F,k G F A,k B T O,k K S G,k I M F,k I M G,k G E S,k A T Q,k E G J,k F O T,k D Q K,k D A O,k D F L,k D F M,k D G E,k K A M,k J I L,k E O R,k G O G,k K S S,k B B A,k E E D,k D G M,k K D A,k K T A,k A S I,k B D Q,k E F A,k K S T,k A I T,k G A D,k A S S,k D J E,k G F T,k G E O,k I I S,k D E R]), ([P D E F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S I,k K S R,k K T B,k B G O,k E D E,k E G T,k A A F,k D D F,k A A K,k D A E,k K F K,k B G M,k F F L,k E L K,k B I F,k D A G,k E K I,k E L I,k E L T,k K F B,k K S G,k I M E,k I M G,k F O T,k B G Q,k B D F,k J I L,k B A A,k D M D,k D O F,k F G F,k I Q R,k I Q T,k I R A,k B E B,k B F L,k D F J,k K S B,k D M I,k F J G,k G G G,k J E L,k J J F,k J M T,k E G M,k B T D,k G M R,k E F L,k A M F,k J K D,k E T B]),
  ([P G L O,N D J R,P E G K,P L O S,N K R S,P L O Q,N E J Q],[k A A I,k J G D,k I J R,k G T L,k D E Q]), ([P I L O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K S I,k K S R,k K T D,k B G O,k E D E,k E I A,k A A F,k D I K,k A A K,k D A E,k K F K,k D A J,k D E F,k D E J,k D E L,k B G M,k E I Q,k B T L,k D A G,k E D B,k E K I,k E L T,k K E M,k F M J,k F M M,k F M Q,k F M R,k F M T,k A Q T,k B T O,k K S G,k I J G,k F O A,k B G Q,k D K D,k B D F,k A Q O,k E O R,k B M I,k E E R,k A Q R,k E M I,k D F A,k K R S,k B J S,k I F Q,k D I D,k I J M,k I J Q,k I J S,k J O Q,k D T I,k E F A,k E B R,k D E S,k D T Q,k J K F,k K A M,k G G D,k E Q A,k I J B,k I A E,k B J I,k I A J,k I I T,k J O J,k D I I,k K T E,k E O F,k D I E,k G L O,k E L O,k J J F,k I J K,k G T M,k K A K,k F D E,k J Q D,k F S T,k G R A]),
  ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K S I,k K S R,k K T D,k K T F,k B G O,k E D E,k E G T,k E I A,k A A F,k D I K,k A A K,k D A E,k K F K,k D A J,k D E F,k D E L,k B G M,k E I Q,k B I F,k D A G,k E D B,k E K I,k F M J,k F M M,k F M Q,k F M R,k A Q T,k F M S,k K S G,k I J G,k F O A,k B G Q,k D K D,k A Q O,k E E B,k E E D,k E O R,k B M I,k B E B,k A Q R,k E M I,k D F A,k K A M,k K D A,k K R S,k I F Q,k D I E,k I J M,k D J M,k D T I,k E F A,k G A B,k G O S,k G E Q,k G G D,k E L O,k I J E,k I J B,k J J F,k B K A,k J K E,k I J K,k J O Q,k E Q A,k D T Q,k G T M,k I A J,k K A K,k D I I,k F D E,k J Q D,k F S T,k G R A]), ([N D J S,N E G L,N M S T,P Q R T,P D G L,P L Q S,P G L M],[k I D R,k I D Q,k D R G,k K E D]),
  ([P K Q R,P D G L,N D J M,N I J S,P A B D,P G L M,N I J T,P L O R,P M R T,P G O Q,N E I K,P E F L,P E F O,N K M R],[k A A A,k A A B,k A A I,k A A J,k A A L,k K T G,k B Q J,k D R O,k E I A,k E I B,k D I K,k E M G,k B T A,k J K S,k I J A,k I J B,k I J D,k B B S,k E D B,k D E R,k E D D,k G E O,k K A O,k J O B,k B T B,k E B S,k K T I,k E Q D,k J M E,k J T Q,k K D J,k G L D,k D R G]), ([N Q S T,N M Q S,P D G L,P A B D,P G L M,N I J Q],[k A A B,k A A L,k E L Q,k E J K,k D I K,k G O S,k E O S]),
  ([N J S T,P E F O,N E I K,P K R S,N I J Q,P L O R,P D G L,P A B D,P G L M,N I J S,P Q R T,P J M Q,P I K Q],[k A A A,k A A B,k A A L,k K T G,k K A A,k J M G,k E I A,k A A K,k K A B,k J K M,k K T K,k B O J,k B R G,k B O K,k K A R,k J J Q,k E D D,k I K K]), ([P F O R,P A B D,P G L Q,P D G L,P J M Q,N I J S,P L O R,P K R S,N I J Q,N D J S,N K M R,P E F O,N E I K],[k A A A,k A A B,k A A I,k A A J,k K T G,k I L E,k I K K,k A Q I,k B G O,k E I A,k B B S,k E M G,k I E B,k J J Q,k A Q Q,k B G M,k I J B,k A M G,k A Q O,k D I I,k J K S,k D F A,k I L J,k G M K,k K A B,k F D B,k J L E,k F S T,k G K O])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D E F,N D J R,P L O S,N D J M,P L O T,P L O R,N G L O,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k K F K,k E D E,k E I A,k E I D,k A A F,k D A J,k D E F,k D E J,k D E L,k D I K,k A A K,k D E T,k G G K,k K D E,k E M I,k F M L,k F M O,k F M Q,k G E R,k B G Q,k D I E,k A Q O,k A Q R,k D F A,k I F Q,k A S O,k D J M,k D T I,k D T R,k G A B,k I A F,k G G D,k E L R,k J K O,k K B F,k K T J,k B O T,k D R Q,k K B R,k D T M,k G L K,k K T L,k E Q D,k I D R,k K T M,k E D D,k K A O,k K A R,k I B R,k J O I,k E B S,k K T K,k I J J,k J K M]), ([P O R S,P M Q T,N D J S,N L M S,N E F L,P F G L,N K M Q,N I J T,N F J S,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k J D Q,k B G O,k E D E,k E I A,k G E S,k A A K,k E M G,k D G K,k B G M,k J D D,k B A R,k K A B,k K A O,k D A O,k D F L,k D G G,k J L E,k B I S,k I D S,k J O B,k I D D,k B I R,k D I I,k I Q M,k E O B,k E G R,k G K R,k K E D,k D Q E]),
  ([N K M Q,N K M R,P E G I,N D J M,P D E F,N G L O,N D J S,N L M S,N I J T,N F J S,P L O R,N I J S,P L O T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k B G O,k E D E,k E I A,k G E M,k A A K,k D G D,k E M G,k K F B,k B G M,k F F L,k K A B,k K B A,k K D E,k G F A,k D M F,k J L E,k A T Q,k G E S,k K T Q,k D G E,k D F L,k E G S,k I D G,k B G L,k I T E,k I O T,k I Q G,k G F T,k G F S,k F D B,k I K E,k D M O,k F T E,k D E R,k G G I,k G E O,k F S L,k D D M]), ([P G O R,P K M Q,P F G O,P E G I,P K R S,N F K R,P A B D,P D E F,N D J M,N K M R],[k A A A,k A A B,k A A I,k A A L,k A A M,k I T E,k E D E,k D I K,k A A K,k D G J,k F G L,k A J B,k G O F,k D J A,k I K E,k D O F,k E O R,k E O S,k D E R,k I S R,k F I E,k G E O,k E Q T,k J J Q,k D B D,k I R M,k G A D,k F K K]),
  ([P G L M,N I J T,P L O R,P E G I,P D E F,N D J M,N I J S,N G L O,N D J S,N F J S,P L O T,N D J R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k E D E,k E I A,k A A K,k D G D,k D L L,k F F L,k K D E,k G F A,k B A L,k D M F,k A T Q,k G E S,k J A I,k J D E,k D G E,k D A O,k D F L,k E L R,k I D G,k J K O,k K T R,k J K M,k K T S,k E G S,k K A R,k K D S,k I D F,k I R F]), ([P O R S,N G L M,N D J S,P F L M,N I J T,N F J S,P L O R],[k A A A,k A A B,k A A L,k A A M,k J D Q,k E I A,k A A K,k D G K,k K A O,k I D I,k J O B,k E G E]),
  ([N I J T,N I J S,N I L O,N D J R,N D J M,N D J S,N F J S,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k K F K,k B G O,k E D E,k E G T,k E I A,k A A F,k A A K,k D G D,k K F B,k B G M,k B I G,k B I F,k G F A,k I M F,k B I K,k I M G,k A T Q,k D K D,k D Q K,k E D K,k E E A,k E E B,k E E D,k D G E,k K D E,k K T O,k I A A,k I D G,k F F L,k G E M,k K T T,k B B A,k D M F,k D O T,k D R B,k G E S,k L A A,k G E O,k D F L,k E G S,k D E R,k I K E,k G F T,k A S S,k I T E,k A T L,k J K O,k A T I,k E G D,k D G K,k I A D]), ([P J S T,N D J R,N I L O,N D J M,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k K F K,k B G O,k D K G,k D T T,k E D E,k E G T,k E I A,k A A F,k D I K,k A A K,k K F B,k B G M,k F Q D,k B J O,k E I Q,k B I F,k I M E,k I M F,k B A E,k I M G,k B G Q,k D K D,k D Q K,k A T Q,k E E A,k E E B,k E E D,k B A A,k D G E,k K D E,k K T O,k D O F,k F F L,k F G K,k D M F,k G E S,k D A O,k E Q D,k I D G,k L A B,k E M R,k F F S,k F I G,k D I I,k D M T,k D E R,k I D S,k A S S,k K A O,k G F T,k E G S,k I K E]),
  ([N D J S,N D J R,N I L O,N D J M,N G L O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K F K,k L A D,k B G O,k D K G,k E D E,k D I K,k A A K,k K F B,k B G M,k I F L,k A E F,k I M F,k I F K,k D K D,k B A M,k I D L,k D G S,k L A B,k A J L]), ([N F J S,P G O R,P D E F,P L O T,P F G O,N D J M,N J S T,N D J R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k K F K,k J E B,k G T S,k B G O,k E D E,k E I A,k A A F,k D D F,k G E M,k A A K,k K F B,k D G K,k D A O,k B G M,k J D D,k D J B,k D O T,k I S I,k A A T,k I A D,k E L R,k E R K,k J K O,k K B F,k B M T,k J M K,k B O A,k I R S,k K B G,k G B E,k J D J,k D M O]),
  ([N K M R,N I J S,P L O R,N J S T,P L O T,P G O R,P E G I,N D J M,P F J S,P D E F,P F G O,P A B D],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k I T E,k E I J,k B G O,k E I A,k B G L,k D I K,k A A K,k E M G,k D E T,k K F B,k G F T,k B K L,k B G M,k K B F,k G E R,k A T S,k I Q G,k I S I,k B A E,k J M K,k A Q O,k D O F,k B M T,k A T Q,k I R S,k D F A,k I F D,k B O A,k D G E,k D I T,k G F S,k K B G,k E R A,k D M O,k D B G,k F K L,k G A D,k D B E,k I I S,k I L F,k F L E,k K B R,k K A A,k K A B,k G B T,k G M K,k E Q O,k E O S,k J S F]), ([N I J S,P G O R,P L O T,P L O R,N J S T,N D J R,P E G I,N D J M,P D E F,P F G O,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k J M I,k L A F,k B G O,k E I A,k A A F,k G E M,k A A K,k L A G,k B G M,k B I G,k D O T,k I A G,k J K O,k D I I,k E L R,k A E D,k I A D,k G G Q,k D G K,k A T I]),
  ([P G O R,P A B D,N K M O,P D E F,P L O R,N J S T,P L O T,N D J M,N I M O,P E G I,N D J R,P F G O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k L A F,k L A I,k E I G,k B G O,k D J S,k D K G,k D T T,k E D E,k E I A,k B G L,k D I K,k A A K,k E M G,k D E T,k K F B,k B K L,k B G M,k G D R,k E M Q,k F F R,k F I F,k I L T,k G E R,k B A A,k I Q G,k I S I,k B A E,k D I I,k D M T,k D E R,k A I E,k A Q O,k D O F,k A T Q,k I A G,k A S S,k D F A,k D G E,k I L F,k K B F,k G F T,k D I T,k I I S,k E R A,k F L E,k D B G,k K B R,k K A A,k K A B,k G B T,k G M K,k E Q O,k E O S,k J S F]), ([P I J S,N J S T,P L O T,P I O Q,N D J M,P D E F,P L O R,N F J Q,N I M O,N G O R,P E G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k K F K,k B G O,k D T T,k E D E,k E I A,k B R M,k A A K,k E G S,k E M G,k K F B,k B G M,k F F R,k F A L,k I R E,k K A O,k D M O,k D M T,k D D O,k D G E,k F K L,k I R B,k A S S,k D F S,k K A B,k F G M,k I Q K,k K A A,k E G R,k K B R,k I I S,k F L E]),
  ([N Q R T,N E F K,P E G O,P L O T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k E I A,k E G R,k D I K,k E M G,k K B R,k I I S,k A E F,k F L E,k G F A,k D G E,k A T Q]), ([P F K M,N K M T,N D J M,P L O Q,N J S T,P E G O,P L O T,P L O R,N D J Q,P D E F],[k A A A,k A A B,k A A L,k A A M,k K F K,k G F T,k E I K,k E I A,k E I B,k G E M,k K F B,k L A L,k B K L,k K D J,k B A E,k D Q E,k A T Q,k K K T,k D G E,k K A A,k G O F,k K A B])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D J R,N D J M,N I L O,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k K F K,k L A D,k L A E,k B G O,k E D E,k E G T,k E I A,k E I B,k A A F,k E G F,k D I K,k A A K,k K F B,k A L O,k B G M,k B F J,k B I G,k B G A,k B J O,k B I F,k I M E,k I M F,k B I K,k I M G,k B G Q,k B D L,k D K D,k D Q K,k E E A,k E E B,k E E D,k B A A,k E E Q,k K T O,k D O F,k F F L,k G E M,k D M F,k D O T,k G E S,k D A O,k D F L,k L A J,k B G J,k E G S,k E G O,k K A O,k K A R,k B I S,k B L O,k B J K,k E O S,k F G G,k L A K,k J K O,k J M E,k J M M,k K D G,k D R L,k L A M,k I T F,k D G K,k G O I,k E L Q,k J K M,k E B D,k I Q M,k E G R,k K A A,k K D J,k G L G,k D Q E]), ([N A B D,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E D E,k D A J,k D A O,k F F L,k G E S,k D M F]),
  ([P E F I,N J S T,N G L O,P L O T,N D J M,P D E F],[k A A A,k A A B,k A A L,k K T G,k L A Q,k D T T,k D I K,k F F Q,k F F R,k E J L,k J M I,k E Q A,k L A O]), ([P D J R,P K R S,P A B D],[k A A B,k A A L,k A L M,k D I K,k I B O,k E Q A,k B L S]),
  ([N J S T,N D J M,P D E F,P L O T,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k K F K,k L A Q,k L A R,k B G O,k E D E,k E I A,k E I F,k A A F,k E G F,k A A K,k K F B,k B G M,k K D E,k B O S,k E I Q,k I M E,k D M O,k L A S,k B A E,k B G Q,k A S T,k G G I,k L A O,k A T Q,k B A A,k A S S,k D F Q,k J M I,k D O F,k G F T,k I M T,k I R D,k J D S,k D D I,k A O O,k F G G,k F A K,k J S B]), ([P F I L,N K M O,N G L O,P D E F,N F J M,P I L O,N F J S,N F J R],[k A A A,k A A B,k A A J,k K T G,k I O F,k I O J,k J D K,k J A M,k E I D,k E G F,k A T S,k E G J,k B G E,k I R D,k D O F,k E G K,k F G I,k K A F,k J T J]),
  ([P F K M,N D J M,P L O T,P D E F,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k K F K,k G F T,k L A Q,k L A T,k B G O,k D T T,k E D E,k E G T,k E I A,k E I B,k E I E,k A A F,k E G F,k D I K,k G E M,k A A K,k E M G,k K F B,k B O L,k B G M,k F Q D,k B A Q,k E L K,k B O Q,k A E F,k E Q D,k A T S,k I M F,k B O M,k E Q B,k B A D,k D O F,k D Q K,k I D B,k L A D,k A T Q,k F G K,k D D I,k D G E,k F K T,k G T T,k I D D,k L B A,k B O O,k D F Q,k G G I,k D M O,k E T M,k E T O,k G F S,k J L R,k E O T,k G O F,k G O G,k K T R,k D O L,k D Q A,k E G G,k I O S,k I Q A,k K A J,k J K S,k J Q B,k D O Q,k K D A,k I D F]), ([N L O R,N I J T,P M O R,N F K Q,N I J S,N F K M,N D J Q,N G L O,P L O T,N E F L],[k A A J,k A A L,k A A M,k K T G,k B G E,k E G I,k D Q A,k E G F,k A A K,k E G K,k G O J,k I Q O,k D G L,k B I O,k J K M,k J B O,k K E I,k J O I]),
  ([N D J M,P L O T,N G L O,P Q R T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L A T,k L B B,k B G O,k D T T,k E D E,k A A F,k D I K,k G E M,k A A K,k D A I,k B O L,k D G F,k B G M,k F F L,k F Q D,k E L K,k A S S,k E Q B,k A J B,k D M F,k A S T,k L A D,k D O F,k G E S,k D M O,k F G K,k D F L,k D F M,k F F O,k F F S,k J D I,k J I L,k J L R,k D O J,k E B A,k E O T,k G L S,k L B D,k J K T,k E G S,k B G K,k I T J,k I O R,k J K S]), ([P I L O,N J M T,P L O T,P I O Q,P A B D,P L O Q,P D G I,P D E F,P B D M,P Q R T,N J M S,N J M Q,N I J O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k J L J,k B G S,k B G T,k J I G,k D K G,k D T T,k E D E,k E I A,k D I K,k B G M,k J R J,k J R Q,k J S Q,k E M K,k F F M,k F J A,k K D E,k A E F,k E Q I,k E Q L,k D I I,k D M O,k D F J,k G Q M,k G Q Q,k I E T,k I F B,k D O F,k J L R,k J M I,k B J J,k G Q E,k E O T,k E Q D,k D O D,k I R A,k I R D,k D F Q,k G M T,k G O B,k I D A,k J J D,k D O A,k J M R,k E G G,k J S R,k J K J]),
  ([P F I L,P L O T,P D E F,N G L O,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B E,k E D E,k E I A,k E I B,k A R R,k E G F,k D I K,k G E T,k D A I,k K D E,k G E S,k A E F,k A E M,k E O J,k E O L,k E O M,k D F S,k A E B,k A I J,k G F A,k K L F,k D I E,k G F E,k A T Q,k K D J,k B F F,k D G E,k E F D,k A J B,k F O S,k D O F,k I M B,k A K K,k B E A,k E E E,k E E Q,k I Q D,k I Q J,k L B F,k B K S,k J R F,k E R S,k D Q O,k E E A,k E E B,k K B A,k G A D,k K D G,k K D I,k E Q I,k D J E,k E E S,k E E T,k G Q E,k G E O,k I T K,k J B E,k I T A,k D B S,k G Q F,k B L B,k J R S,k K A O,k E Q L,k E G S,k I E R,k I K E]), ([P L O T,P Q R T,N G L O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B E,k L B G,k D R M,k D T T,k E D E,k E I A,k A A F,k E G F,k D I K,k G E M,k A A K,k D F Q,k F F L,k K D E,k E L K,k A E M,k E O J,k E O L,k E O M,k A O E,k A F R,k A I G,k D M F,k E Q E,k G F D,k G E S,k G K D,k B E A,k D F L,k E E Q,k L B F,k D M R,k D R R,k F F M,k F F T,k J J I,k J J J,k K A O,k I R M,k E G S]),
  ([N F I K,P G O Q,P F G O,P L O R,P D E F,P A B D,P F L O,P I L O,P L O Q,P M O R],[k A A A,k A A B,k A A J,k A A L,k K T G,k I O R,k B G O,k D T T,k E I A,k B S J,k D I K,k A A K,k E M G,k B G M,k D M O,k F F M,k F F O,k F F R,k J I K,k J I L,k J J A,k J K S,k E O J,k E O R,k I T L,k G F S,k K O L,k I O T,k K A B,k J L E]), ([P M Q R,P F I K,P I L O,P L O R,P A B D,P L O Q,P E G I,P D E M],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k J I G,k E D E,k D D F,k D I K,k A A K,k E M G,k A A T,k A E E,k F I S,k A B F,k I K B,k J J A,k E O R,k F B J,k I R D,k D F Q,k G G I,k G M T,k E O L,k J J D,k J R F]),
  ([P F I K,P L O R,P I L O,P D E F,P A B D,P L O Q,P E G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k E I A,k D I K,k A A K,k E M G,k A E F,k A S T,k G F A,k A S S,k A T Q,k D G E,k A J B,k A J R,k D O F,k A G A,k L B K,k K A B,k E S D,k F G L,k F K K,k I R B,k D D I,k D D A,k A O O,k J B D,k F A I]), ([P L O R,N G Q R,P D E F,P F G O,P A B D,P L O Q,P E G I,N L O T],[k A A A,k A A B,k A A G,k A A I,k A A L,k K T G,k B S A,k B G O,k D T T,k A A F,k D I K,k G E M,k B G M,k E I S,k E L M,k A D Q,k D Q D,k F E J,k A Q O,k D F A,k A G K,k I F R,k E E D,k L B L,k D M O,k L B J,k F F R,k B G K,k J K T,k E G S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P D J Q,N D J M,P F L O,N F I R,N G L O,P L R S,N I J Q,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A Q,k E I D,k A A F,k D I K,k A A K,k E L K,k E O S,k E O T,k J I L,k J J R,k J J S,k K A F,k E G J,k A T K,k J T J,k D G L,k G I S]), ([P K M Q,P I K Q,N I J T,P O R T,P F L R,P L R S,N K M O,N D J Q,P D E F,N I J S],[k A A L,k K O L,k A A K,k B B D,k J B O,k J K M,k E B A,k J O I,k K E I]),
  ([N F I K,P Q R T,N G L O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B I,k A S Q,k B G O,k D T T,k E D E,k E I B,k E I D,k A A F,k E G F,k D I K,k G E M,k A A K,k D A I,k D R F,k D T L,k J G R,k A T R,k I M B,k B G M,k J G Q,k E L K,k B O Q,k D Q D,k A T Q,k A Q E,k E E D,k D M O,k A S J,k I O S,k D G E,k F F M,k F F O,k F F Q,k F F R,k L B M,k J O G,k J I K,k J I L,k E J L,k B G E,k E G I,k E O J,k E Q A,k E G K,k G F S,k G T I,k I Q A,k L B O,k J L E,k G O G,k G O J,k D G L,k L B Q,k E B D,k K A I,k G F T,k J Q B,k D O L,k D O Q,k K B B,k K D D,k J M J,k I D F,k E Q D]), ([N D J Q,P E G O,P A B D,P O R T,N I J R,P L R S,P L O Q,P I O Q,P F I K,P I L O,P D E F],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k J I G,k E I E,k D I K,k G E D,k A A K,k E M G,k B Q B,k A E F,k G O D,k D O F,k G L R,k I R D,k D F Q,k D M S,k F K Q,k G G I,k G M T,k G O B,k A E M,k E O L,k E O M,k J K I,k D O A,k J R F,k J S R,k B I B,k B J J,k J M S,k J R R,k D O D,k E Q L,k I E O]),
  ([N F M Q,N E F I,P L R S,N J Q S,P L O Q,P I L O],[k A A A,k A A B,k A A G,k I R K,k E D E,k D M S,k I R I,k J J S]), ([P D F I,P D M Q,P A B D,P L R S,P F I K],[k A A A,k A A B,k A A L,k E I D,k D I K,k A A K,k F K K,k G G I,k K A I,k A E M,k E Q G]),
  ([P M Q S,P E M Q,P D E F,P F M Q,N J Q S],[k A A B,k A A L,k A A M,k F G T,k B M Q,k D I K,k I L R,k A E F,k A O J,k D O F,k A J B,k A J D]), ([P Q R T,P D E F,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B I,k L B R,k B G O,k E D E,k E I D,k A A F,k E G F,k D I K,k G E M,k A A K,k D R F,k D T L,k J G R,k G E D,k E I S,k E L K,k A D Q,k A E E,k A E F,k D Q D,k G E O,k B F G,k F Q Q,k F E J,k F F A,k A S J,k D E O,k D E R,k E F D,k A Q O,k A T Q,k L B M,k D F A,k D G E,k B G E,k E G I,k J F I,k A G K,k A J B,k E G K,k E J L,k I F R,k D O F,k I Q E,k B E A,k B E D,k E E A,k F G E,k F G J,k E E Q,k E F B,k L B S,k A E R,k A J I,k E O S,k L B T,k A K G,k L D A,k D F Q,k D G A,k I R D,k J B F,k A O O,k B L O,k A Q B,k L D B,k K A I,k B K S,k F G B,k L B A,k I F D,k E Q O,k J S G,k K D B,k I S M,k E E G]),
  ([N F I K,P F G O,P D E F,P A B D,P L O R,P L O Q,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k B G O,k D T T,k E I A,k A A F,k B T L,k E G R,k G E M,k D F O,k E M G,k B G M,k B T K,k I O R,k A F R,k D M O,k E L M,k G E Q,k F F R,k J K S,k K B R,k D Q D,k D R T,k L B J]), ([N E G I,P J K Q,N Q R T,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k K E T,k B G O,k E I A,k D E O,k A A K,k E M G,k B G M,k G E O,k D Q K,k D R F,k F Q E,k K B R,k K B G,k J R F,k B O D]),
  ([P D E F,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L D D,k E D E,k E I A,k E G F,k D I K,k A A K,k E M G,k B T L,k E G R,k F F L,k A E F,k B T K,k D M F,k G F A,k E G I,k G E S,k A T Q,k D F L,k D G E,k L D E,k A J B,k A S T,k I M B,k I Q B,k A S S,k L D F,k L B L,k E E D,k K B R,k L B B,k J R F,k E O L]), ([N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L A Q,k L D G,k B G O,k E D E,k E I A,k E I B,k D I K,k A A K,k E M G,k D E F,k D E L,k B G M,k A D R,k F M J,k F M M,k F M R,k G E R,k E J L,k D K D,k A Q O,k E Q A,k E M I,k D F A,k D I E,k A G K,k I F Q,k D J M,k D T J,k D T K,k D T L,k G A B,k K D E,k K T O,k G E Q,k A M D,k E O J,k E O L,k F S Q,k J I Q,k E J B,k J J I,k J J J,k D J J,k E R O,k K A O,k K A Q,k E D D,k D T M,k I K K,k G L D,k G D I,k J R F,k E D O]),
  ([P L O R,N K Q R,N G K R,N D J Q,N I J S,P I L O,P E F O,N E J R],[k A A I,k K T G,k L D I,k J K T,k I L O,k J F G,k E D D,k D E Q,k I K I,k G M B]), ([P M Q S,P L O Q,P D G K,N D J S,P D F G,P L O T,N K Q R,P I M Q,N I J T,N I J S],[k A A A,k A A B,k A A L,k L D I,k I E E,k J Q B,k E I A,k A A K,k K D A,k J K M,k I D M,k J E L,k D T E,k G F Q]),
  ([P L O Q,P L R S,P E F G,P O R T,N D J Q,N D J S,P L O T,N K Q R,N B D G,N G I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L D I,k K R S,k E D E,k E I A,k E I B,k E I D,k A A F,k A A K,k F O E,k G O T,k J E J,k I J M,k I J R,k F M L,k F M O,k F M Q,k B O Q,k E L K,k D F J,k D I F,k B I L,k J E M,k D E Q,k J I L,k D I D,k G O R,k L D K,k B F L,k J G G,k K A I,k G M D,k G O Q,k D R J,k D Q S,k K E I,k G M B,k J O I,k J G B]), ([N K Q R,P B F I,P E F L,P A B D,P E F R,P L O T,P E F G,P E F O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B G O,k D T T,k E D E,k E I A,k E I D,k E I F,k A A F,k D I K,k A A K,k F O F,k B G M,k G A E,k F M J,k F M K,k F M L,k F M M,k F M O,k F M Q,k K D E,k E L K,k F M R,k A R S,k D F J,k G E R,k E J E,k E J L,k J I L,k D K D,k E D O,k B D F,k A Q O,k E O O,k E M I,k D F A,k G J M,k D I D,k B E B,k J L J,k J L R,k J M I,k E O M,k E O T,k E Q D,k G G F,k K F K,k I B Q,k I B S,k I D O,k J G K,k L D J,k B R K,k B R S,k B S B,k E L R,k B S F,k J K O,k L D L,k A R G,k B R O,k B R Q,k E B M,k D F E,k B Q A,k J O R,k I I E,k I I J,k J E D,k I G T,k F B S,k A G I,k F T D,k E O D,k D I I,k I E A,k B R I,k B T M,k F R T,k K A L,k F I Q,k F L S,k I L S,k K K A,k F S I,k G A B,k D B J])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D E F,P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B G O,k E D E,k A A F,k D A J,k D E F,k D E J,k D E L,k D E M,k D I K,k A A K,k D A I,k B G M,k E L K,k F M J,k F M K,k F M L,k F M O,k F O F,k A D R,k F M R,k E J E,k J I L,k A R R,k D F J,k G E R,k E O O,k D F Q,k A Q O,k G J M,k D F A,k B E B,k E E Q,k J L J,k E O M,k G G I,k K F K,k D J O,k L D M,k J K S,k B J B,k J E I,k B R Q,k E B M,k I G Q,k I I E,k I I J,k G G D,k F B S,k G A B,k F T D,k D B J,k F S I]), ([N J M T,P O Q T,P K O Q,P I L O,P L O T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L D I,k J S L,k J L J,k E D E,k D I K,k F J A,k A E F,k D F J,k I M S,k A J B,k A J D]),
  ([N F G L,P A B D,P F G M,P L O T,P L R S,P I L O,N D J M,N E F G],[k A A A,k A A B,k A A G,k A A L,k A A M,k L D I,k D M G,k B G O,k E D E,k A R S,k D I K,k A A K,k D F J,k B G M,k F J F,k F J G,k B D F,k J M I,k D M D,k E Q D,k G G G,k I B T,k J F R,k J I E,k J O B]), ([P A B D,P E L O,P L R S,P O R S,P K O R,N F K O,P D E F,P O Q T,P O R T,P L O T,N K M O,P F G M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D I,k B B A,k E D E,k E I A,k B Q O,k E K T,k D I K,k D G G,k D G M,k F F L,k B A S,k L D Q,k A J B,k E O M,k D O F,k A J F,k L D R,k I M S,k I O E,k I O I,k J E E,k J T O,k F B S,k A J Q,k G F T,k E Q D,k F G K,k F T A,k D I T,k I G J,k I E J,k J D G,k E R B,k G B I,k A Q G,k D B I,k A Q F]),
  ([N D J M,N A B D,P A E F,P D I K,P L O T],[k A A B,k A A L,k A A M,k L D I,k K M J,k G F G,k A A K,k D A Q,k J G M,k G G I,k F D M,k D M O,k F S G]), ([N L O Q,P K Q R,P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B R O,k B R Q,k L D O,k B G O,k E D E,k E I A,k A A F,k B Q M,k B R M,k D S M,k E K B,k E K J,k D D F,k D I K,k A A K,k B S E,k B T J,k B G M,k F F L,k E L K,k B Q O,k E M B,k F Q J,k A E E,k B S F,k F R I,k L D Q,k B D F,k F F B,k K E T,k D M D,k A T Q,k F Q M,k D G E,k B F L,k F L A,k D M I,k L D S,k A A R,k D A K,k D A M,k D A O,k D A Q,k F I F,k G I G,k F K G,k F K S,k J K R,k J R E,k D D G,k D B K,k G G M,k L D T,k E S O,k K B G,k F D L,k F E S,k F S G,k D M O]),
  ([P K Q R,P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k L D I,k L E A,k E D E,k D I K,k A A K,k D A I,k A E F,k G F A,k A T Q,k D G E,k F L E,k I R G,k D F J,k F J F,k F J I,k J K S,k J E I]), ([P J M Q,P G L R,N G J Q,P M O R,P A E F,P L O T,P D F I,P D J M],[k A A B,k A A J,k A A L,k K T G,k L D I,k A M A,k D D F,k E M G,k E S J,k E S S,k J F D,k B R S,k B S B,k B S F,k K E I,k J F Q,k E T A]),
  ([N F G L,P D J M,P L O T,P D E F,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D I,k B G O,k D T T,k E D E,k E I D,k E I F,k A R R,k A R S,k A A F,k A L K,k D D F,k D I K,k G E M,k A A K,k D F J,k B G M,k A R M,k F F L,k B O T,k B O S,k D F Q,k J G J,k E L K,k A F O,k E S B,k F J A,k F J D,k F J I,k A S R,k B D F,k F J R,k D D G,k D M G,k D Q E,k B J T,k E S G,k E D O,k D D B,k D M D,k D Q R,k F J Q,k E I T,k A J B,k F K D,k B E B,k D O F,k E F M,k J L J,k J L R,k E O M,k F A B,k F I J,k F I K,k D A S,k L E D,k I Q F,k I Q I,k J E K,k J I J,k J G O,k D M O,k B B L,k F S G,k G G R,k F D Q]), ([P D J M,P L O T,N K Q R,P D E F],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k L D I,k L E E,k E I A,k E I D,k E I F,k D I K,k F K G,k J E E,k K D E,k B O S,k A E F,k A E M,k D A O,k G F A,k I F J,k E O J,k E O L,k E O M,k L A S,k A T Q,k I O A,k B L J,k D L L,k D G E,k J R J,k J R Q,k E O Q,k A J B,k E Q I,k E Q L,k D L E,k D O F,k I M S,k I E Q,k G Q E,k I E K,k J A J,k I R A,k B A O,k B R S,k B R O,k B R Q,k E Q D,k B S F,k B Q A,k J S L,k E B F,k K A L,k F G R,k J T B,k D O Q,k B R I,k I D F]),
  ([N L O Q,P F G L,P L O T,N K Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L D I,k B R O,k B R Q,k L E F,k E I D,k E I F,k A A F,k B R M,k D S M,k E K B,k E K J,k D I K,k G E S,k A A K,k B T J,k K F K,k B Q A,k E L K,k B R S,k E M B,k A E E,k D A O,k D F K,k K F B,k F R I,k B S F,k F F B,k I O E,k I O I,k A T Q,k J T R,k G F T,k D G E,k E Q D,k D O Q,k I D F,k B R I,k F R T,k K A L,k F L A,k D O L,k L D S]), ([P F G L,P L O T,P D E F,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L D I,k L E F,k L E G,k B G O,k D K G,k E D E,k E G T,k E I A,k E I D,k A A F,k D I K,k G E S,k A A K,k K F K,k I R A,k B G M,k K D E,k E L K,k A E E,k A E F,k D A O,k B I F,k K F B,k A F G,k G B O,k G F A,k L A S,k I M E,k I M G,k I O E,k A F F,k A J J,k I O A,k D L L,k B G Q,k A E O,k E O S,k E O T,k B A A,k J S D,k D O F,k E Q O,k F G J,k I F D,k J A J,k J D F,k B R S,k E E A,k B S D,k B S F,k J L R,k J T J,k E M M,k K A F,k D I I,k F L Q]),
  ([P K M Q,P A B J,P M O R,N D J M,N E F L,P L O T,P D F G,P F G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k F K I,k E D E,k G G F,k D E J,k D D F,k D I K,k G E G,k G E S,k A A K,k E M G,k F J D,k F J F,k F J G,k B E F,k A F O,k F F L,k B B T,k J K M,k J M T,k B E B,k D M G,k D Q R,k J G T,k J L R,k G M R,k F I K,k A E R,k E S S,k A E Q,k J F D,k B R S,k B S B,k B S F,k K E I,k J F Q,k E R M]), ([P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L D O,k L E B,k B G O,k D T T,k E D E,k E I F,k A A F,k A A K,k G E M,k L E F,k L E I,k B G M,k F F L,k B O S,k E L K,k A R R,k A R S,k D F J,k D D G,k D F Q,k B D F,k J G J,k F J D,k F J G,k G G I,k D M D,k B J T,k J I L,k D M O,k F K D,k G G G,k F J Q,k F S M,k B F L,k E F M,k E F E,k B E B,k D M I,k L E J,k B F O,k J E L,k J F G,k B R Q,k D S M,k B R S,k J O D,k B S F,k L D R,k D A M,k L D T,k G G M]),
  ([N L O Q,P K O Q,P G L R,P B D K,P D E L,P B E G,P E G K,P A B J,P I K O,N I J S,P M O R,P J M O,N I J T],[k A A J,k K T G,k B J D,k J K Q,k B R M,k E M A,k E M B,k J O I,k J K R,k J R I,k E R M,k G D B,k G D F,k G T A,k J G B,k D S S]), ([N D J M,P F L O,P I L O,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k K M J,k B G O,k D T T,k E D E,k A A F,k A A O,k D A J,k D A K,k D A M,k A L J,k D D F,k A A K,k D A O,k D A Q,k D A S,k E M G,k B G M,k E L K,k F F L,k G E O,k A L I,k F J D,k F J F,k F J G,k G E S,k G G I,k G I S,k D B D,k D B A,k J I L,k D D G,k D M G,k D M O,k B F M,k D Q S,k E F E,k G J F,k F S G,k F S M,k E F M,k E R G,k G B D,k G G R,k L E L,k G O J,k J E L,k E S S,k F E B,k G D A,k J I T,k E F O,k E F Q,k J R I,k K E I,k E R M])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N J Q S,P K O Q,N A B D,N D M O,P I L R,P K R S,P J K O,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J R G,k B G O,k E D E,k D A J,k A A K,k D A O,k D A Q,k D A S,k B G M,k F F L,k G E M,k F J D,k F J I,k G E S,k J J Q,k J J S,k E D K,k D D G,k D Q F,k F K O,k G Q S,k D M O,k F D O,k F S G]), ([P L O Q,N A B D,P F L O,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E M,k B G O,k E D E,k E I B,k F Q I,k A A F,k D A J,k D A M,k D D F,k A A K,k A A R,k D A O,k D A Q,k D A R,k D A S,k E M G,k B G M,k B O Q,k E L K,k F F L,k A B Q,k F J A,k F J D,k F K F,k F K R,k A J B,k G I J,k G O J,k B D F,k E S G,k J I K,k D B J,k D D G,k D M G,k D B K,k D O F,k E S S,k D M D,k E I T,k E S J,k E T T,k J I S,k J J A,k F E Q,k E L F,k E M B,k E S L,k E T E,k I S F,k I S G,k B E E,k E G A,k L E O,k E T A,k E L E,k K E I,k F E R,k D S Q,k E F Q,k D M O,k J I M,k F S G,k G G M,k F D K]),
  ([P B D I,P K O R,N A B D,P D I K,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k L E K,k E D E,k E I B,k A D O,k D A J,k D D F,k A A K,k D A O,k D A R,k D A S,k D A I,k G E Q,k F F L,k G E M,k F D K,k F D L,k F J I,k G E S,k A J B,k D R T,k D Q D,k K A Q,k D D G,k D O F,k G I J,k L E M,k L E Q,k A B Q,k B R L,k A B O,k E M B,k F F E,k J R E,k K A J,k D B M,k E S O,k F A A,k E S J,k A B G,k K B J,k E A Q,k E D O,k E R O,k G D G]), ([P K O R,P D I K,N A B D,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L E K,k L E R,k E D E,k D A J,k D A L,k D D F,k G F G,k A A K,k A A R,k D A O,k D A Q,k D A R,k D A S,k F F L,k G E M,k G E Q,k F J I,k G E S,k G E T,k A J B,k D Q D,k D R T,k D D G,k D B K,k D O F,k G I J,k L E M,k L E Q,k F S G,k B R M,k D M O,k E M B,k F E R,k F E S,k J R E,k K A J,k E S O,k F A A,k E S J,k K B J,k I Q I,k E D O]),
  ([P D I K,N A B D,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L E S,k E D E,k E I D,k A A F,k D A J,k D A L,k A L J,k D D F,k G F G,k A A K,k D A O,k D A Q,k E L J,k B O R,k E L K,k F F L,k G E M,k G E Q,k F J A,k F J I,k G E S,k G F L,k D Q A,k D R R,k E D K,k D D G,k B D F,k L E M,k D M D,k A B Q,k E S G,k E I T,k E T E,k G K G,k G K I,k E F M,k D M O,k F D O,k F S G]), ([N A B D,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L E K,k L E T,k B G O,k D T T,k E D E,k A A F,k D A J,k D A L,k A L J,k D A T,k D D F,k A A K,k D A O,k D A R,k D A S,k B G M,k E L K,k F F L,k G E M,k G E Q,k F J A,k F J F,k F J I,k G E S,k G F L,k A I S,k D Q D,k D R T,k D D G,k D M G,k B D F,k D M O,k G G R,k G I J,k L E M,k L E Q,k D M D,k F S M,k A B Q,k A E M,k E S G,k B R M,k A E L,k E I T,k E M B,k E T E,k J K R,k G K G,k B F T,k E F M,k B D R,k E G A,k J I J,k J K Q,k B E E,k A F J,k E M A,k L E O,k E R M]),
  ([N E F G,N K O Q,N I J M,N J M S,N I O R,P E F I,N D J O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k E A A,k E I D,k D E F,k E F M,k G E A,k G J G,k G F E,k E A J,k B F B,k J J K,k D M D,k K A L,k G J O,k E G K,k D F J,k I S A]), ([P D J M,P I K O,N I J M,P E F I,P J O Q,P D E I,P O R S,N D J R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B G O,k E D E,k E I D,k D I K,k E M G,k B G M,k E O I,k E O J,k E O L,k E O O,k F S Q,k F S R,k E I T,k E J B,k J I J,k J J L,k G J L,k F B A,k E R O,k L F B,k D J I,k F F L,k I I M,k D E J,k E E Q,k G D J,k J J K,k I K M,k K A L,k E B T]),
  ([P M O R,P E K O,P B D I,P A B D,P J M O,P O R S],[k A A A,k A A B,k A A I,k A A L,k F B T,k B G O,k D K G,k A D O,k F S T,k B G M,k E M Q,k G E Q,k J L D,k A Q J,k G G T,k D F A]), ([P E F G,N M O R,P O R S,N K O Q,P A B D,P B D I,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B G O,k D K G,k E D E,k E G T,k E I D,k I F T,k A A F,k A D L,k A D O,k B S I,k D I K,k B G M,k E M M,k E M Q,k F F L,k K A D,k E E J,k E L K,k G E Q,k D E J,k E L R,k B Q E,k F E G,k J L B,k A Q J,k D L Q,k K A L,k D F A,k E B T,k A G S,k I K L,k I L K,k J K A,k G M M,k E O S]),
  ([N K O Q,P M R S,N D J M,P E F I,P O R S,P A B D,P B D I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k B G O,k D K G,k D R M,k E I D,k A M Q,k A A F,k A D O,k D L R,k D S I,k E F M,k D I K,k A A K,k A E D,k B G M,k E M M,k E M Q,k A Q D,k E I Q,k E L K,k G E Q,k G E T,k I G I,k J I L,k A Q J,k A S R,k B F B,k A M I,k B F M,k D F A,k D G E,k G I O,k A J O,k L F E,k L F F,k D E F,k D M D,k G F S,k G G G,k E A G,k D F J,k J L B,k K A L,k E G K,k I R R,k I T O,k J K A,k G O K,k E O S]), ([N M O R,N F I O,P A B D,P K O Q,N I J Q,P I K O,N D J M,P D E F,P F G K,N F I M,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k E A G,k K G O,k B G O,k E I D,k A A F,k D I K,k A A K,k D F R,k J L S,k B G M,k E L K,k E L M,k A F R,k G E T,k J I L,k J L T,k G E Q,k A S R,k E F E,k K A S,k K G Q,k D G E,k G G G,k D S A,k D O L,k D F J,k G O G,k I S A,k E O S,k E G K,k J J S]),
  ([N E F G,N D J M,P B D I,P A B D,N K O R,P I K O,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k K F K,k A M O,k B G O,k D K G,k D R M,k E I D,k A A F,k D E F,k D I K,k E L J,k E M L,k E M M,k E M Q,k A Q D,k B O R,k E I Q,k G F S,k E J E,k B R K,k I G I,k E O O,k E L R,k B F B,k G J G,k L F G,k D M D,k L F I,k J L D,k I M Q,k I M R,k B F T,k D F J,k B F S,k D M J,k G I A,k G I Q,k F S T,k F B T]), ([N D I M,N G K Q,P M O R,N I J S,N I J T,P I K Q,N G K M,P L R S,P O R T,N B D G,P D F L,N I M O],[k A A J,k A A L,k L D I,k G I B,k A A K,k G I E,k E B M,k D I F,k J E L,k J G B,k J K M,k J O I,k K E I]),
  ([P D I M,N G I M,P J M Q,P A B D,P B D I],[k A A J,k K T G,k E O A,k F S T,k E M G,k E E M,k F D B]), ([P M O R,N D I M,N I J Q,P A B D,N I J S,N I J T,P I K Q,N B D G,N G I R,P E F G,N E J M,N K O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k L D I,k D I B,k B G O,k E D E,k A A F,k D E T,k D I K,k E L J,k G F D,k B G M,k F F L,k B G B,k G E R,k J L D,k B D F,k D E J,k I G B,k A Q O,k G I E,k D I D,k D F J,k D F A,k D I F,k G I D,k E S B,k G G T,k B E E,k D Q T,k D T B,k E F Q,k I L G,k I L I,k G F Q,k D D E,k E B T,k D E Q,k J J S,k L F K,k E O S,k G M B])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N K O R,P D E I,P A B D,N B D G,P B D I,P E F I,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k A A S,k A D M,k E D K,k B D A,k B G O,k D K G,k E D E,k E I D,k A A F,k B Q M,k D I K,k G E Q,k A A K,k E L J,k A B B,k E M T,k B F D,k B G M,k E M K,k E M L,k E M M,k E M O,k E M Q,k E M R,k B O R,k E L K,k E D O,k B F B,k A Q J,k E J E,k E J L,k B R K,k J I L,k D I D,k D F A,k E Q A,k E L R,k A G F,k L F D,k K F K,k K G L,k L F G,k L F J,k F F L,k I F M,k I F T,k D E J,k D F J,k L F L,k G T R,k L F M,k D K J,k E F E,k F A M,k G F Q,k D T B,k G O R,k E O S,k J J T,k J K A,k K A F,k I K L,k E B T]), ([N M O R,N K M O,P K O R],[k B Q I,k B Q G]),
  ([P I M O,P D G K,N L Q R,N I J S,P K O Q,P M O R,N I J Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k K T G,k L D I,k J L D,k J J B,k E I A,k B S J,k D D F,k D I K,k A A K,k E M D,k E M B,k B K D,k A D Q,k J I L,k E S S,k B R L,k B I L,k J L E,k F E L,k J K S,k K A B,k I J R,k J F G,k G O Q,k D E Q,k D Q S,k G M B]), ([P L O R,P D G K,N I J S,P E G I,P A B D,N G I K,N I J Q,P I L O,N I J M,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k J J A,k J I Q,k B R L,k E I A,k A A F,k D I K,k A A K,k E M D,k J E I,k E L K,k A D Q,k E O K,k E O R,k J K S,k J I L,k F E L,k J F G,k I J R,k D E Q,k G G A,k G M B,k J E J,k D Q S,k J L E,k G O Q,k K A B]),
  ([P G K Q,N K M Q,P A B D,P K O R,N I J S,N I J T,P E G I,P D G K,P I L O,N I J M,N L O R,N E I K,P D F G,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k G M Q,k E D E,k D I K,k G F F,k E M B,k D M D,k J K R,k K A J,k F F L,k I G R,k D E J,k D E Q,k I G Q,k E B M,k E B Q,k J I K,k K B B,k A M A,k G G A,k J E J,k J M J,k J Q B,k E Q D,k K D D,k I D M]), ([P L O Q,P G K M,P D F G,N G K Q,P A B D,N I J S,P I L O,N I J M,N G I K],[k A A B,k A A J,k A A L,k K T G,k L D I,k J I K,k D I K,k E M G,k J E I,k E O J,k J K S,k G G G,k D T E]),
  ([P G K M,N D J Q,P A B D,N G I R,P D F G,N F G O,N E I K,N I J S,P I L O,N G I K,P K O R,N I J T,P E G I,P D G K,N L O R,N I J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k G O Q,k E D E,k D I K,k G F F,k E M B,k L F T,k J K R,k L G A,k E B M,k I G Q,k D E J,k F F L,k D M D,k D M J,k G G G,k B E O,k E O L,k J J L]), ([N E F G,N G K M,P Q R T,N G I R,P D F G,P B D I,P O R S,N D J Q,N F G O,N G M O],[k A A A,k A A B,k A A G,k A A L,k K T G,k L F A,k D M J,k D M I,k D K G,k D I K,k G E G,k A A K,k D A I,k J F S,k G M R,k E M Q,k E M R,k B D I,k J G I,k J O B,k J F L,k J K M,k E O B,k E F I,k J L E,k G K Q,k D M L,k B E S,k J I F,k J M L,k I B T,k E Q D]),
  ([N D J Q,N B D G,P B D I,N G I K,N E I K,P Q R T,P D F G,N F G O,P K O R,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k L F A,k B D A,k D K G,k E D E,k A S A,k A S B,k A A F,k B Q O,k D I K,k A A K,k D A I,k B F D,k E M K,k E M M,k E M O,k E M Q,k E M R,k E S B,k E A J,k B E B,k E L K,k E M S,k B F B,k E J L,k B J Q,k J I L,k D I D,k E Q A,k J L A,k L F Q,k G O R,k G T R,k L F S,k L F R,k B F L,k E M B,k L G B,k J K R,k B D I,k D T A,k L G D,k G G S,k G M Q,k F F L,k A E I,k D E J,k D I Q,k I G Q,k B B M,k D D D,k E B M,k E B Q,k E B T,k G K M,k J E J,k L F K,k E O A]), ([N D I K,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E K,k L F A,k B G O,k D K G,k D T T,k E D E,k D I K,k D A I,k B G M,k A R M,k A D R,k A E F,k A K T,k D I I,k G E J,k A I K,k G E K,k D K I,k A D O,k A E D,k E M K,k E M M,k E M O,k E M Q,k A Q O,k G E L,k A T Q,k A I G,k E J L,k D F A,k B F B,k D G E,k E M I,k E Q A,k A G F,k A I S,k D I D,k D M O,k A K I,k A M Q,k L F O,k G T O,k A Q K,k D S B,k B J Q,k J L A,k L F S,k E M B,k B Q S,k J K R,k B Q Q,k G G S,k I G R,k I M M,k D I F,k D E Q,k D F J,k E R T,k G T K,k G G O,k B E E,k L G E,k E O S,k J J Q,k J J S,k J K B,k E B T,k B E O,k I K J,k D M J,k D B Q,k F F L]),
  ([N J K O,N G K M,N K M S,N L O R,N B D G,P E F L],[k A A B,k A A I,k A A L,k K T G,k L D I,k D I K,k G I K,k A D Q,k D I F,k G A K,k J F R,k A Q O,k E B T,k D F A,k B B M,k A G K,k I I A]), ([N G K M,P E F L,P D I K,N I J M,N G I K,N J Q S,N K M S,N L O R,N B D G,P A B D],[k A A B,k A A G,k A A J,k A A L,k K T G,k E D J,k L G G,k A A F,k D I K,k E M B,k E L K,k J R G,k F L Q,k E D K,k B F M,k E F E,k E F M,k J R I,k J I J,k G J D,k E O J]),
  ([N D J M,P E I M,N D J O,N J Q S,P O R S,P D I K,P I K O,P G K M,P D F G],[k A A B,k A A G,k A A I,k A A J,k A A L,k G J D,k G G G,k F J J,k G G F,k A A F,k J R I,k A K J,k E L K,k E E J,k G F F,k F I L,k D J K,k G A B]), ([P D J M,P I K O,P D F G,P E F I,P O R S,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B G O,k E D E,k A L J,k D I K,k B G M,k F J A,k F J B,k F J E,k G F L,k E O J,k E J E,k E J L,k B D F,k J I J,k E O O,k E Q A,k E F M,k L F D,k G J O,k G A B,k D J K]),
  ([P I K O,P E F L,N J Q S,P O R S,P D I K,P G K M,P D F G,P E F I,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k K T G,k F L T,k L G K,k E D E,k E I D,k F J J,k A A F,k D I K,k G G F,k G J D,k F J B,k F J D,k B O R,k A K J,k E L K,k J R I,k E J E,k B R K,k F L O,k E E J,k E O O,k E L R,k J J T,k L G J,k J K A,k K A F,k I K L,k E B T]), ([P E F G,N J Q S,N L O R,P I L O,P D I K,P D F G,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k K T G,k E D E,k A I I,k A M R,k G E G,k A A K,k E M B,k F F L,k F J A,k F J D,k G D S,k A I G,k E M S,k D E J,k J J M,k G E R,k E M I,k A Q O,k L G I,k D F A,k L G L,k A G K,k E D K,k J R G,k G I L,k I I A,k D I J,k B B M,k J J S,k E B T])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N J Q S,P D F G,P D I K,P A B D,N L O R,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L G M,k E D E,k A I I,k F J L,k D I K,k G E G,k G E S,k G F G,k E M B,k A F Q,k D E F,k F J A,k F J B,k F J D,k F J E,k D D G,k B D F,k D Q K,k E J E,k J K B,k E J L,k D M D,k E O O,k E Q A,k G J J,k G J O,k G T K,k E E Q,k E F M,k B E O,k D M J,k G I I,k J R G,k E D K,k F K O,k J I J,k D M O,k E O J,k E T S,k G F S,k G I Q,k L F I,k J R I]), ([P I K O,P O R S,P Q R T,N D J Q,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L F A,k L G F,k E D E,k E I D,k A I I,k F J J,k A A F,k D I K,k A A K,k A L F,k F L T,k G F G,k G Q B,k F J B,k A I R,k A K J,k E L K,k A L D,k B Q M,k E B F,k E F M,k E J E,k G F B,k G F F,k G Q D,k E D O,k A M E,k G M T,k G J M,k G J O,k D M O,k E E Q,k D J K,k D M D,k D T E,k L G K,k G A B,k E T K,k F F L,k G G F,k G L J,k G M G,k D D I,k D E J,k I G S,k G M F,k E E M,k K A A,k E Q D,k I E G,k I E I,k K A L,k I K M,k E B T]),
  ([N F G K,N D J M,P A B D,P D F G,N D J Q,P K O R,N I J S,P I L O,P D G K,N G K O,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k A S G,k D D S,k D J L,k D M E,k D T A,k E D E,k A R Q,k I M L,k D I K,k A A K,k E M G,k G A B,k A M R,k F B D,k F B E,k F B F,k F B G,k E E Q,k G G D,k A M Q,k E J L,k B J Q,k E Q A,k J L A,k G T R,k L F S,k L G B]), ([P G Q R,N G K M,N I J S,N G I R,P Q R T],[k A A B,k A A L,k K T G,k B E S,k L F A,k L G F,k D I K,k A A K,k D A I,k J M L,k J F T,k E Q D,k I D S]),
  ([N J M Q,N G Q R,P F L O,N D J M,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k K F K,k G L F,k E D E,k A A F,k D M L,k E L K,k F F L,k B M E,k D E J,k I I E]), ([P E F L,P B F I,N F G L,N A J M,N D J M,P F L O,N K M O,N I K O],[k A A B,k A A G,k A A I,k A A L,k K F K,k I I J,k I G Q,k A A K,k D E T,k G G D,k G E R,k G A B,k A Q O,k D B J,k D F A,k F S I,k F T D]),
  ([N D J M,P D F G,P Q R T,N I J S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k L E K,k L F A,k L G F,k D T T,k E D E,k A I I,k A A F,k D I K,k G E G,k G E S,k A A K,k D A I,k G F G,k F J A,k F J B,k F J D,k F J E,k G E T,k E L K,k A K J,k A L D,k G G I,k D Q K,k E J E,k E J L,k E A F,k F L Q,k A L B,k D J O,k D M O,k E O O,k E Q A,k G J M,k G T R,k E E Q,k B J Q,k J L A,k L F S,k E M B,k L G O,k E O S,k G Q A,k L G Q,k B D M,k E A B,k L G R,k G G G,k E F I,k J E L,k L G S,k E B M,k L G T,k F D B,k K A A,k F T A,k L I A,k E Q D,k A M S,k D E J,k I D S,k I E J,k F F L,k J F S,k D I S,k D M J,k E Q R,k G M S,k D B D,k D R K,k G B G]), ([P D F G,N I J S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L E K,k L F A,k L G F,k L I B,k E D E,k A I I,k D I K,k G E G,k F J A,k F J E,k G D S,k G E T,k E O J,k E O K,k E O L,k E J L,k G E R,k E A F,k E Q A,k A Q O,k J I K,k J I Q,k G T R,k D F A,k E B M,k E M B,k L G O,k A G K,k J J L,k E O S,k B E O,k L G Q,k E D K,k J R E,k G I I,k I I A,k D M J,k D E J,k F F L]),
  ([N D J Q,P I R S,N E F I,N J M T,P J K Q,N O Q S,N K O R,P F G L,P G I K,P D G I,P K O Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k K T G,k L D I,k G O M,k E I M,k D E G,k D I K,k A E E,k A E F,k F E T,k G F A,k D O F,k A T Q,k G L R,k D G E,k I R A,k G O G,k E M A,k D O L,k I T I,k J S R,k G L S,k E G K,k J B L,k J K I,k D G A,k D M S,k G E T]), ([P G L R,P Q S T,P A D M,N J M Q,P K R S,P F G L,N J Q R],[k A A B,k A A I,k A A L,k A A M,k I S Q,k D I K,k G E S,k A D R,k A E E,k A E F,k D A O,k G E R,k G B R,k G F A,k A Q O,k A E K,k A T Q,k D F A,k D G E,k A G K,k A J B,k I F Q,k D O F,k I S D,k D E F,k J Q M,k G Q E,k E Q G]),
  ([P Q S T,N J Q S,N E F I,P I R S,P A D M,N J M Q,P K R S,P F G L,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B M O,k L I F,k E D E,k E I D,k A A F,k D E G,k D I K,k G E S,k B G D,k E G K,k E L K,k A E F,k A E B,k D A O,k E G S,k B M E,k G F A,k D I F,k A T Q,k G I K,k G J A,k D G E,k J R E,k A E M,k A J B,k B Q M,k D O F,k I M B,k D K Q,k A K K,k B K S,k K A I,k E Q G,k G Q E,k G Q Q,k J B I,k J J S,k D G A,k D M S,k G E T]), ([P I R S,N E F I,P A D M,N J M Q,P K R S,P F G L,P A B D,P G I K,P D G I,P K O Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L A S,k F L M,k D E G,k D I K,k A A K,k D L L,k B G R,k A E F,k G G L,k E J E,k G F A,k A E M,k E O L,k E O M,k A T Q,k D G E,k A J B,k D O F,k I M S,k F G J,k B L F,k J R D,k J A J,k E M B,k J R E,k L I E,k A M F,k E O S,k L I G,k E A S,k E K M,k G Q E,k E Q G]),
  ([N I K O,P B D M,P A B D,N J M Q,P A D M,P F G L,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B G R,k E J O,k D I K,k A A K,k A E G,k I M M,k E J E,k A D R,k A E F,k B M A,k G E R,k G F A,k I O E,k A Q O,k A T Q,k A J F,k D F A,k D G E,k E O K,k E O L,k A G K,k A J B,k E K O,k I F Q,k D O F,k I M S,k E Q J,k D E F,k F F T,k I A K,k J A J,k E M B,k J R E,k B J F,k E D K,k E J T,k L I I,k E F B,k G R M,k I T G,k J Q M,k G Q O,k E Q G]), ([N I R S,P K R S,N G I K],[k K T G,k B J L,k E F B,k J F K,k B D R]),
  ([P M S T,P K R S,N K O Q,P E G L,P F K Q,P F I L,P D E F,P E F M,P A B D,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k B B E,k E Q L,k E I L,k E I A,k E I D,k A A F,k B Q O,k E J O,k E L I,k D I K,k E L K,k B Q M,k B I G,k L G F,k A E F,k E Q E,k F G S,k G F A,k G J T,k G K J,k I O M,k I O O,k A T Q,k D O F,k E D O,k D G E,k I E K,k I F A,k I E R,k I K D,k E G K,k J D L,k K A L,k E E G,k K E R,k K D B]), ([P K R S,P F I L,N F J Q,P Q R T,N J M S,N K O Q,P E G L,P F K Q,P D E F,P E F M,P B D M,P F I R,N G I K],[k A A A,k A A B,k A A G,k L F A,k B A B,k L I K,k E I D,k L I L,k I M B,k J B F,k J R S,k B L B,k I S T,k K B I,k E E G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N D F I,N D M Q,P D F O,P B D M,P O R S,P D E F,P Q R T,N J M S,P F G K,N K O Q,P F K Q,P E F M,N G I K,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L F A,k L G F,k E I L,k A A F,k D I K,k D F O,k D F Q,k D G A,k G F G,k E L K,k A E F,k D Q K,k A M K,k G A D,k G K J,k D B B,k D B D,k D O F,k G Q E,k L I M,k E D R,k E G A,k I S S,k J A G,k J R S,k G Q G,k E Q L,k I K G,k I E S]), ([P D F I,P I K O,P D J M,P J O Q,P O R S,N D J R,P A B D,P D E F],[k A A A,k A A B,k A A L,k A F R,k B G O,k D T T,k D I K,k B G M,k E O O,k G J R,k D M O,k F F M,k L F D]),
  ([P M Q S,P B D M,P O R S,P D E F,P Q R T,N J M S,P F G K,N D F I,P F K Q,P E F M,N A B E,P I K O],[k A A B,k A A G,k A A J,k A A L,k A A M,k L F A,k L G F,k F G T,k A A F,k D I K,k D F O,k E Q G,k A L F,k E L K,k A E F,k I R J,k A L E,k B B O,k G F A,k I O M,k A T Q,k L I O,k D G E,k A J S]), ([N J M Q,P F G K,P Q R T,P F G L,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k E D E,k E I D,k A A F,k D D F,k D I K,k G F D,k E L K,k A A T,k A D R,k A E E,k A E F,k B M E,k G E R,k A B F,k G F A,k I O E,k A Q O,k A T Q,k A D D,k A F E,k A J G,k K F B,k D F A,k D G E,k A D B,k A F D,k A J F,k A G K,k A J B,k A B M,k A E K,k E O K,k E O L,k I F Q,k D O F,k I M S,k E Q E,k L I J,k E K O,k D E F,k A O J,k G K K,k A L F,k G K L,k E Q J,k G J S,k E J E,k A L E,k I A K,k I A R,k B L F,k E O O,k A J S,k E A T,k B Q M,k E L J,k B K S,k E Q A,k E D O,k L I Q,k A J A,k D F Q,k D F T,k A T D,k A T F,k G J I,k D I T,k E Q S,k L I R,k J Q O,k K A I,k I S M,k E E F]),
  ([P O R S,P M O R,P Q R T,P F G K,N B E G,P D E F,P E F M,N E F K,P J M O,P J M Q,N K R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k L F A,k F O I,k F R A,k J R I,k B Q Q,k E G T,k D I K,k G E M,k D M A,k E G A,k A O K,k B Q S,k I M J,k E O S,k J A F,k A O I,k A M J,k D J D,k G L T,k G M A,k A T Q,k I T S,k I K G,k D G E,k K A A,k A J S,k E Q D,k I D K]), ([N K R S,P F I K,P E G I,P D E F,P Q R T,P F G K,N B E G,P E F M,N E F K,P J M O,P J M Q,N D M O],[k A A A,k A A B,k A A L,k K T G,k L E K,k L F A,k A G B,k A L Q,k G K A,k E G T,k E I B,k A A K,k B R J,k E G A,k A L R,k B I F,k K D R,k I T M,k A G M,k L I T,k I G G,k E M B,k E E D,k B R L,k L B L]),
  ([P G L R,N F M Q,P Q R T,P K R S,P F G L,P J M Q,P E G L],[k A A B,k A A G,k A A I,k A A L,k A A M,k L D I,k L F A,k L G F,k I T T,k B A G,k A A F,k D I K,k A A K,k L A S,k F M D,k F O J,k K A A,k D G B,k B G B,k I A G,k E Q D,k G F A,k I G B,k I T D,k A T Q,k D E F,k D G E,k G F T,k I D G,k I K D]), ([P J S T,N M S T,P F I L,P L R S,P D I K,P D E F,P A B D],[k A A A,k A A B,k A A L,k A A M,k B O B,k E I D,k D I K,k G F G,k A A K,k K E T,k A E F,k E O M,k E Q D,k B I E,k G F M,k K F K,k I D S,k G G J,k I G G,k K B I,k D O F,k E E G,k F G K,k J D L]),
  ([P M O R,P E G L,P Q R T,P F I L,P K R S,N I J S,P B D M,P E F M,P F I R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k L I D,k E I D,k A R R,k A D T,k B S J,k D I K,k G E O,k G E T,k A A K,k L A S,k A E B,k D F I,k A D R,k A E F,k D E O,k D F R,k G T Q,k I A G,k G E R,k G F A,k A S S,k I I O,k E L F,k A Q O,k A T Q,k D E F,k D F A,k D G E,k F I A,k A G K,k A J B,k J A R,k I F R,k D O F,k E M B,k D I A,k L I S,k E O J,k F G B,k G F T,k I O E,k I G J,k J R I,k F L B,k E O S,k B Q M,k G L T,k G O G,k D O Q,k L J B,k L I L,k E G K,k L J D,k J T R,k K A A,k K B K,k J A D,k E E G]), ([N J S T,P I K O,P A B D,P D I K,P J M O,P F K O,P L R T,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k J T T,k E I D,k A A F,k D I K,k A A K,k K B Q,k E L K,k F L R,k I F G,k J T R,k K A S,k K B K,k G Q B,k A E R,k E O S,k E Q O,k J S E]),
  ([P E G L,P K R S,P F I L,P E F M,P B D M,P Q R T,N I J S,P F I R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L F A,k L G F,k L I D,k L J E,k E I D,k A R R,k A A F,k A D T,k D I K,k G E O,k G E T,k A A K,k A E G,k L A S,k A E B,k D F I,k B S I,k E L K,k A D R,k A E F,k D E O,k D F R,k I A G,k E Q E,k G F A,k A S S,k B Q G,k B Q J,k G T B,k G T D,k A T Q,k D K O,k A R L,k B B Q,k D G E,k G K E,k D F F,k D G Q,k I F Q,k I F R,k A I D,k A K E,k D E F,k D I A,k I L L,k I L M,k I T R,k L I S,k E F B,k E G K,k E E G,k E O J,k J B T,k D K T,k G F T,k G G L,k D O L,k D O Q,k E D K,k L J F,k E Q D,k L J D,k I D E,k L I L,k K B Q,k K G O,k J T J]), ([N D F I,P B D M,P E F M,P Q R T,N I J S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k L I D,k A A F,k D I K,k A A K,k D F O,k D F Q,k D F R,k D G A,k D A I,k G F G,k A E B,k D F I,k D F J,k E L K,k A D R,k A E F,k A S S,k E Q E,k G E R,k G F A,k A Q O,k A T Q,k D F A,k D G E,k A G K,k A J B,k I F Q,k D O F,k I M B,k D E F,k D I A,k L I S,k E O J,k F G B,k G F T,k G G L,k I O E,k D I T,k D Q K,k G A D,k L J A,k L J G,k D B D,k D J F,k E R D,k F T B,k I T T,k F D B]),
  ([P B D M,P E F M,P Q R T,N I J S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L D I,k L F A,k L G F,k L I D,k L J I,k A A F,k A D T,k D I K,k A A K,k G F G,k D F I,k D F J,k A I F,k B G B,k E L K,k L I S,k E Q E,k E O J,k A G M,k G G I,k I G B,k D M O,k I M M,k D E F,k A L F,k G F S,k A L G,k I M R]), ([N F I K,N I K R,N D J S,N K M O,P F G L,N B D M,P B E F,P D I M],[k A A A,k A A B,k K T G,k L D I,k D M Q,k I R L,k E I D,k G A T,k E G K,k I M R,k K A F,k I E D]),
  ([P L R S,P F I K,P I K O,P D E F,P J M O,P M O S,N K Q S,N K O S,P F I L,N F J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A T E,k J D L,k J D M,k E G T,k E I D,k A A F,k D I K,k G E T,k A A K,k A T D,k J D O,k E L K,k D A Q,k B I F,k D G E,k I M G,k E E G,k K B Q,k K D B,k J T J,k F R T,k E O T,k K A L,k G O G]), ([P K R S,P I K O,P J M O,P O R S,P E F M,N K Q S,N F J S,N D J M,N D J S,P F G L,N B D M,P D I K,N G I K],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k K F K,k I D T,k I E B,k L I K,k A A F,k G F G,k A A K,k D G D,k D Q M,k B G B,k E L K,k B D G,k A L D,k G F A,k I G B,k F L Q,k A T Q,k D E F,k I O I,k D G E,k F G S,k G F T,k I D G,k D I T,k L J K,k G G I,k D F Q,k D G A,k G A D,k J B T,k L J L,k E E F,k E G K,k I T R,k I K D,k F B T,k D B D,k F T B])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P I K O,N D J S,N B D M,P O R S,P Q R T,P F G K,P E F M,P J M Q,N F J S,P F G L,N G I K,N D J R],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L G F,k A A F,k D I K,k A A K,k D G D,k F L T,k G F G,k B G B,k E L K,k A E M,k A L D,k I A G,k G F A,k B Q M,k D Q K,k F L Q,k G J D,k K F K,k E L F,k A T Q,k E D O,k I O I,k I G B,k I E F,k I E A,k D E F,k L J M,k F G S,k G F T,k E G A,k D I T,k I R Q,k I T M,k G A T,k L I T,k D M O,k G A D,k G G I]), ([P J S T,P E F M,P F G L,N G I K,N B D M,P Q R T,P F G K,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k B G O,k A A F,k D I K,k A A K,k B O L,k G F G,k B G B,k E I Q,k E L K,k A E E,k A E F,k A E M,k E Q D,k B O M,k E Q B,k D Q K,k F L Q,k G B B,k K F K,k I D B,k I A G,k I O I,k A T Q,k A O K,k A O L,k I G B,k J A J,k D G E,k I O E,k D E F,k E M B,k F G K,k G F T,k L J O,k D I T,k E D K,k I M M,k B Q G,k F L B,k G G I,k F B T,k I G J,k G A D,k F T B,k D B D]),
  ([N I K O,P I L R,P E F M,N M Q R,N E F K,P A B D,N D J M,N G I K,P F G L],[k A A B,k A A I,k A A L,k A A M,k K T G,k L D I,k K F K,k D Q L,k E D K,k E D M,k D E I,k A L J,k D I K,k A A K,k I M M,k A O K,k G G I,k A O G,k G F J,k D F Q,k G A D,k I M S,k A T Q,k J A D,k J S I,k D G E,k D I T,k E Q A,k E R D,k I A A,k D B D,k I G J]), ([P F M Q,P M O R,P J M O,P D I K,P I K O,P A B D,P E F M,P D E F,P B E F],[k A A B,k A A J,k A A L,k K T G,k G L T,k G B S,k D I K,k E M G,k E O S,k E Q M,k J R I,k I B M,k E L J]),
  ([P M O R,N B D M,P F G K,N I J S,N M Q R,P F L O,P J M O,P D I K,P A B D,P E F M,N G I K,N J S T,N D J M,P F G L,N L O T],[k A A B,k A A G,k A A I,k A A L,k K T G,k L D I,k B S G,k J T S,k K F K,k A S J,k A A F,k G F G,k A A K,k B R T,k A O L,k B B K,k B G B,k B D G,k A L D,k F L Q,k B A D,k I G B,k E E G,k I O I,k A T Q,k D E F,k G F T,k D D I,k D I T,k L J R,k J M F,k L J S,k B R A,k D O O,k J A A,k E D S,k J A E,k E G S,k J A B,k E F Q,k F B T,k F M A,k D M O,k I M Q,k F T F]), ([P E F M,N I J S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E K,k L F A,k L G F,k L I D,k L J J,k B G O,k D T T,k E I D,k A A F,k D I K,k A A K,k G F G,k D F I,k D F J,k D F L,k B G B,k E I Q,k E L K,k A E E,k A E M,k A L D,k G F M,k A S K,k F L Q,k G B B,k K F K,k G B A,k I O I,k A T Q,k A O L,k I G B,k I M B,k I M F,k I O E,k D E F,k B M E,k F G S,k G F T,k L J Q,k D D I,k D I T,k K A A,k L J T,k I T O,k L F Q,k E G K,k D O L,k E D K,k K A F,k L J F,k E E G,k I T R,k D F Q,k G G I,k D M O,k E T M,k G A T,k J J S,k E A G,k E O S,k G Q D]),
  ([P E F I,N O Q S,P F G L,P O R T,N J Q T,P A B D,N M O R,N D J M,P I K O,P F G K,N K O R,N B D M,P B E F,N D J O],[k A A A,k A A B,k A A M,k K T G,k G A T,k D T T,k E I D,k A D J,k F E E,k G J G,k J L T,k L F I,k I S A,k K A L,k E G K]), ([N L R S,P B D Q,P A B D,P D F M,P M R S,P O R T,N J Q S,N E F M,P E G L,N F J O,P F I L],[k A A G,k K T G,k A R R,k E G K,k I K F,k I S L,k I F F,k J S G,k E Q O]),
  ([N M O R,N K O R,P A B D,P D F M,N K M O,N E F M,N D J M,P J K M,N F J M,N G I K,P F G L,P F G K,N F J O,N D J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B Q F,k D S E,k E B A,k E F E,k E J M,k E L A,k D Q G,k A J E,k D K T,k B A A,k E D K,k B G O,k E I D,k D E K,k E K T,k D I K,k E L F,k A O S,k A K F,k B A T,k G F A,k I M B,k I M D,k B G M,k E S F,k F L G,k F L I,k G O K,k A K E,k A T Q,k D Q K,k A B J,k B T K,k A E R,k E O S,k E O T,k E Q E,k D I T,k L G F,k L K B,k D M O,k G G I,k D D A,k F S L,k D D L,k G G B,k D B R,k L K D,k K A F,k I D J,k I F E,k E Q D,k E Q O,k L J F,k J S G,k E E G,k I S M]), ([N K O R,N E F M,N D J M,P A B D,P F G L,N I J S,P D F M,N K M O,P J K M,N F J M,N G I K,P F G K,N F J O,N D J O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k A J E,k B A A,k E D I,k L K E,k B G O,k D I K,k E L J,k I O E,k I O I,k G F A,k I M D,k B G M,k F L J,k J L D,k F B T,k J R I,k A O T,k A T Q,k D Q K,k I G M,k I M R,k E O S,k D O L,k D G E,k D E Q,k A O F,k F T E,k G O G,k D M O,k E F M,k G G I,k G J K,k F S L,k D D L]),
  ([N D J R,P E G I,N D J M,P J M O,P F G L,P I L O,P D I K,P K O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k L D I,k K F K,k I A I,k B G O,k A A F,k G F G,k A A K,k D L L,k K F B,k I M M,k E I Q,k B I K,k G F M,k G G I,k I G E,k B A E,k I O I,k L F Q,k B A A,k G A D,k D E G,k A T Q,k D O F,k G F T,k D G E,k F G J,k I A A,k J A J,k I G J,k I G K,k E M B,k D B D,k D E S,k F B T,k G G D,k F T E,k D J I,k F S K]), ([N I J S,P Q R T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E K,k L F A,k L G F,k L I D,k L K A,k A A F,k D I K,k A A K,k D A I,k G F G,k A E B,k D F I,k D F J,k D E K,k E L K,k A E F,k A L D,k G F M,k F L Q,k G F A,k A L B,k I O I,k A T Q,k A O T,k D G E,k D D I,k A J B,k A J O,k D O F,k I M B,k A O M,k D I A,k E E D,k I M F,k I O E,k L I S,k D Q K,k E O I,k B M B,k E O O,k F A D,k L K F,k L K G,k A E T,k E Q A,k A E S,k E A T,k J S J,k I A T,k A F K,k E Q M,k A E O]),
  ([P K O R,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k L K I,k E D E,k A A F,k B Q O,k D I K,k A A K,k D A I,k G F G,k F E M,k F J F,k F M O,k J D D,k E L K,k A E F,k A E A,k D F I,k D F J,k D E F,k F L Q,k G F A,k I O I,k A T Q,k D G E,k A J B,k D O F,k I M B,k D I A,k L I S,k E O J,k G F T,k G G L,k D I T,k D Q K,k E R A,k F E F,k D B D,k I G J,k G O G,k I B K,k A E R,k E Q M]), ([N E F M,P D F M,P A B D,N K M O,N K O R,N D J M,P J K M,N F J M,N G I K,P F G L,P F G K,N F J O,N D J O,P E G L],[k K T G,k L D I,k L K E,k E L J,k I G M,k F L J]),
  ([P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L D I,k L F A,k L G F,k L K I,k L K J,k D T T,k E D E,k A A F,k D I K,k A A K,k G F G,k F E M,k F J F,k F M O,k F Q D,k J D D,k J D R,k E L K,k A E F,k A L D,k G F M,k A E A,k D F I,k D F J,k D E F,k F L Q,k G F A,k A L B,k F F R,k I O I,k A T Q,k D M O,k D G E,k A J B,k A J O,k D O F,k I M B,k D I A,k L I S,k B M B,k E O J,k F G B,k K A A,k E O O,k F G E,k G F T,k G G I,k G G L,k I O E,k D D I,k D I T,k D O L,k D F Q,k D Q K,k E D K,k E R A,k F E F,k D B D,k L K K,k F A F,k B B R,k L J F,k E E G,k I T R,k J A D,k L J S]), ([N K O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L K L,k E I M,k B G O,k E D E,k E I D,k A A F,k D I K,k A A K,k E L J,k E M G,k B T L,k D A F,k E K R,k E L I,k E L T,k B K M,k B G M,k B O R,k A D Q,k B T K,k B T O,k F O S,k F E J,k D L T,k D S L,k E B Q,k E J R,k E K E,k E L M,k E J G,k A Q O,k F Q G,k L E Q,k F R J,k B O F,k D F A,k D Q K,k A M I,k E Q A,k G M L,k A G S,k A M F,k E O S,k E J J,k J R I,k I K B,k G I O,k F I S,k E O J,k E K L])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P D J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k K T G,k L D I,k L K L,k E D E,k D I K,k E M G,k E K I,k E L T,k E O J,k F S S,k E K L,k K Q M,k F B M,k E J J,k I R I]), ([N J M Q,P A B D],[k A A J,k L D I,k L K L,k L K O,k E K I,k E L T,k A M B,k K Q M,k D L J]),
  ([N J Q R,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k L D I,k L K L,k L K M,k L K O,k L K Q,k B G O,k D K G,k E D E,k D I K,k A A K,k E K S,k D K A,k E J J,k K F K,k B G M,k F O O,k A E O,k E M M,k F J D,k K F B,k B G Q,k E Q M,k D I I,k D F J,k I M F,k B A A,k I B M,k I M S,k E D M,k J R T]), ([P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L K L,k L K M,k L K O,k L K R,k B G O,k D T T,k E D E,k E I A,k D I K,k A A K,k E M G,k E K I,k E L I,k E L T,k E M F,k K F K,k B G M,k A R M,k F O T,k A D Q,k A E E,k E O R,k K F B,k F Q L,k J I L,k F E L,k F F D,k I M F,k J E O,k I J R,k I Q R,k I R A,k D K D,k D Q K,k J E I,k D E Q,k B E B,k D F J,k E M I,k F I F,k D I D,k J K S,k G O R,k E F T,k L G R,k G M Q]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L K L,k L K S,k E D E,k E I A,k A A K,k E M G,k E K I,k E L T,k D A J,k D A O,k G E M,k F J F,k F J I,k F J O,k J E I,k B E B,k J K S,k L E Q,k K B R,k D Q D])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [N D J K,N I K M] := by by_contra hne; exact p7 ⟨(by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne), (by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p8⟩
  have he10 : EvalCl fn [P B D F] := ⟨P B D F, List.Mem.head _, p9⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.main
