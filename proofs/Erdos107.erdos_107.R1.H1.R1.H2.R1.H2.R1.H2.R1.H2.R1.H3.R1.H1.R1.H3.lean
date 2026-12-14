import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (2343 original clauses, 413
learned clauses, 14600 unit-propagation hints, max 109 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [P B D E], [P D J K], [N G K M,N L O R], [N G K M], [P O Q R]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m3F A B D F, .m1F A B D G, .m3T A B D G, .m1F A B D J, .m1T A B D J, .m2F A B E J,
  .m3F A B J M, .m1F A B J Q, .m1F A D E G, .m3F A D E G, .m2F A D E J, .m3T A D E M, .m1F A D F G, .m2F A D F M,
  .m1F A D J M, .m3F A D J M, .m1F A D J Q, .m3F A D J Q, .m3T A E F G, .m3T A E F I, .m3T A E G I, .m2F A E G M,
  .m3F A E J M, .m2F A G J M, .m3F A G J M, .m2F A G J Q, .m3F A G J Q, .m3F A G M Q, .m3F A J K M, .m3F A J K Q
]
private def sp1 : List (OrigSpec) := [
  .m3T A J M O, .m3F A J M Q, .m3T B D E F, .m1T B D E G, .m2F B D E G, .m3T B D E G, .m1T B D E J, .m3T B D E J,
  .m3T B D E K, .m1F B D F G, .m1T B D F G, .m3F B D F G, .m3T B D F G, .m3T B D F J, .m3T B D F K, .m3F B D F M,
  .m2F B D F Q, .m3T B D G I, .m3T B D G L, .m1F B D J M, .m2F B D J M, .m3F B D J M, .m1F B D J Q, .m3F B D J Q,
  .m3F B D J R, .m1T B D K L, .m2F B D K M, .m3F B D K M, .m2F B D O Q, .m2F B E F G, .m3F B E F G, .m3T B E G I
]
private def sp2 : List (OrigSpec) := [
  .m2F B E J M, .m3F B E J M, .m2F B G J M, .m3F B G J M, .m2F B G J Q, .m3F B G J Q, .m2T B J K L, .m3T B J K L,
  .m1F B J K M, .m3F B J K M, .m3T B J M O, .m3F B J M Q, .m2F D E F G, .m3F D E F G, .m1F D E F I, .m1T D E F I,
  .m3F D E F I, .m2F D E F J, .m2F D E F M, .m3T D E G I, .m1F D E G K, .m2F D E G K, .m3F D E G K, .m1F D E G M,
  .m2F D E G M, .m3F D E G M, .m1F D E G O, .m2F D E G Q, .m2F D E I M, .m2F D E J K, .m1T D E J M, .m2F D E J M
]
private def sp3 : List (OrigSpec) := [
  .m3F D E J M, .m2F D E J O, .m2F D E J Q, .m3F D E J Q, .m1F D E K M, .m3F D E K M, .m1F D E K O, .m2F D E K Q,
  .m3F D E K Q, .m2F D E M Q, .m2T D F G I, .m3T D F G I, .m1F D F G K, .m2F D F G K, .m3F D F G K, .m1F D F G L,
  .m2T D F G L, .m3F D F G M, .m2F D F I K, .m1F D F I R, .m2F D F J K, .m1T D F J Q, .m2F D F J Q, .m1F D F K M,
  .m3T D F L R, .m1T D G I K, .m3F D G I K, .m2T D G I L, .m3T D G I L, .m2F D G J M, .m3F D G J M, .m2F D G J Q
]
private def sp4 : List (OrigSpec) := [
  .m3F D G J Q, .m1T D G K L, .m3T D G K L, .m1F D G K M, .m2F D G K M, .m3F D G K M, .m1F D G K O, .m2F D G K O,
  .m3F D G K O, .m3T D G K O, .m3F D G M Q, .m1T D I K L, .m2T D J K L, .m3T D J K L, .m3T D J K M, .m3T D J K O,
  .m3F D J M O, .m2T D J M Q, .m3F D J M Q, .m3F D J M R, .m3F D J O Q, .m3F D J Q R, .m3F D M O Q, .m3F D M Q R,
  .m2F D M Q S, .m3F D M Q S, .m3F D M R S, .m3F D Q R S, .m1T E F G I, .m2T E F G I, .m3T E F G I, .m1F E F G J
]
private def sp5 : List (OrigSpec) := [
  .m2F E F G K, .m3F E F G K, .m1F E F G L, .m2F E F G M, .m3F E F G M, .m1F E F G O, .m1T E F G O, .m1F E F I J,
  .m2F E F I K, .m3F E F I K, .m1F E F I L, .m2T E F I L, .m3F E F I L, .m2F E F K M, .m3T E F L O, .m1F E G I K,
  .m3F E G I K, .m2F E G I L, .m2T E G I L, .m3T E G I L, .m2F E G I O, .m2T E G I O, .m2T E G J K, .m1F E G J M,
  .m3F E G J M, .m1F E G J Q, .m3F E G J Q, .m3F E G J R, .m2T E G K L, .m2F E G K M, .m3F E G K M, .m1T E G K O
]
private def sp6 : List (OrigSpec) := [
  .m3F E G L M, .m2T E G M O, .m2F E G Q R, .m2T E G Q R, .m1T E I K L, .m3T E I L O, .m3T E I L R, .m2T E J K L,
  .m3T E J K L, .m1F E J K M, .m3F E J K M, .m3F E J K Q, .m2T E J M O, .m3F E J M Q, .m2T E J Q R, .m1T E K L O,
  .m2T E K M O, .m2T E K M R, .m3T E L M O, .m3T E L O R, .m3T E O Q R, .m1T F G I K, .m2T F G I K, .m3T F G I K,
  .m2T F G I L, .m3T F G I L, .m1T F G I M, .m3T F G I M, .m1T F G I O, .m2T F G I O, .m3T F G I O, .m2T F G I Q
]
private def sp7 : List (OrigSpec) := [
  .m2T F G J K, .m3T F G J K, .m2T F G J L, .m1F F G J M, .m2F F G J M, .m3F F G J M, .m2F F G J Q, .m3F F G J Q,
  .m2T F G K L, .m3T F G K L, .m2F F G K M, .m3F F G K M, .m3F F G K O, .m3T F G K O, .m3F F G K Q, .m3F F G L M,
  .m2T F G L O, .m2T F G L R, .m2F F G M Q, .m3F F G M Q, .m2T F G Q R, .m3F F I J O, .m2T F I K L, .m3F F I K L,
  .m3T F I K L, .m2F F I K M, .m3T F I K O, .m2F F I L O, .m2T F I L O, .m3T F I L O, .m2T F J K L, .m3T F J K L
]
private def sp8 : List (OrigSpec) := [
  .m1F F J K M, .m3F F J K M, .m1F F J K O, .m1F F J K Q, .m3F F J K Q, .m1F F J L M, .m3F F J L M, .m3F F J L O,
  .m3F F J L Q, .m3F F J M Q, .m3F F J M S, .m3F F J O Q, .m1F F K L O, .m2F F K L O, .m3F F K L O, .m1F F K M R,
  .m2F F K Q R, .m2F F L O Q, .m2T F L O R, .m3T F L O R, .m3F F M O Q, .m3T F O Q R, .m2F G I J M, .m2F G I J Q,
  .m2F G I J S, .m3T G I K L, .m1F G I K M, .m2T G I K M, .m1F G I K O, .m2T G I K O, .m1F G I K Q, .m2F G I K Q
]
private def sp9 : List (OrigSpec) := [
  .m1F G I K S, .m1F G I L M, .m1F G I L O, .m3T G I L O, .m1F G I L Q, .m3F G I L Q, .m1F G I L R, .m1F G I M Q,
  .m2T G J K L, .m3T G J K L, .m2T G J K M, .m2T G J K O, .m3T G J K Q, .m2T G J K S, .m3T G J K S, .m2T G J L O,
  .m1F G J M O, .m1T G J M O, .m2T G J M O, .m3F G J M O, .m1F G J M Q, .m1T G J M Q, .m2T G J M Q, .m3F G J M Q,
  .m2T G J M R, .m3T G J O Q, .m2T G J O R, .m3T G J O R, .m2T G J Q R, .m3T G J Q R, .m3T G J Q S, .m3T G J Q T
]
private def sp10 : List (OrigSpec) := [
  .m2T G J R S, .m3T G J R S, .m2F G K L M, .m2T G K L O, .m2F G K L Q, .m1T G K L R, .m3F G K L R, .m1F G K M O,
  .m2F G K M O, .m3F G K M O, .m1F G K M Q, .m2F G K M Q, .m3F G K M Q, .m1F G K M R, .m3F G K M R, .m3F G K M S,
  .m2F G K M T, .m3F G K M T, .m1F G K O Q, .m2F G K O Q, .m3F G K O Q, .m1F G K O R, .m3F G K O R, .m2T G K Q R,
  .m3F G K Q R, .m3F G K R S, .m2F G L O Q, .m2T G L O R, .m3T G L O R, .m1F G L Q R, .m3T G L Q R, .m2F G M O Q
]
private def sp11 : List (OrigSpec) := [
  .m3F G M O Q, .m3F G M O R, .m1F G M Q R, .m2F G M Q T, .m3F G M Q T, .m3T G O Q R, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m1T I J K O, .m1T I J K Q, .m1T I J K S, .m2T I J L O, .m1T I J L R, .m2T I J M O, .m3T I J M O,
  .m1T I J M Q, .m1T I J M R, .m1T I J M S, .m2T I J O R, .m2T I J O S, .m2T I J R S, .m1T I K L M, .m2F I K L O,
  .m2T I K L O, .m2F I K L Q, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m3F I K M Q, .m3T I K M Q, .m3T I K M S
]
private def sp12 : List (OrigSpec) := [
  .m1T I K O Q, .m2T I K O R, .m2T I K O S, .m2T I K Q R, .m3T I K Q R, .m2T I K Q S, .m3T I K Q S, .m2T I K R S,
  .m3T I L M O, .m3T I L O Q, .m1T I L O R, .m3T I L O R, .m2T I L O S, .m3F I L O S, .m3T I L O S, .m1T I L Q R,
  .m1T I L R S, .m3T I L R S, .m1T I O Q R, .m3T I O Q R, .m2T I O R S, .m3T I O R S, .m1T J K L M, .m3T J K L M,
  .m3T J K L O, .m1F J K M O, .m1F J K M Q, .m2F J K M Q, .m2T J K M Q, .m1F J K M R, .m2F J K M R, .m2T J K M R
]
private def sp13 : List (OrigSpec) := [
  .m1F J K M S, .m2F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m1F J K O R, .m1F J K Q R,
  .m2F J K Q R, .m3F J K Q R, .m1F J K Q S, .m2F J K Q S, .m1F J K R S, .m2F J K R S, .m3F J K R S, .m2T J L M O,
  .m2F J L M Q, .m1F J L M R, .m1F J L O Q, .m1F J M O Q, .m1T J M O Q, .m2F J M O Q, .m3F J M O Q, .m1F J M O R,
  .m2F J M O R, .m3F J M O R, .m2F J M O S, .m3F J M O S, .m3F J M O T, .m1F J M Q R, .m1T J M Q R, .m2F J M Q R
]
private def sp14 : List (OrigSpec) := [
  .m2T J M Q R, .m3F J M Q R, .m3T J M Q R, .m2F J M Q S, .m3F J M Q S, .m3T J M Q S, .m2F J M Q T, .m1F J M R S,
  .m2F J M R S, .m3F J M R S, .m2F J M S T, .m3F J M S T, .m2T J O Q R, .m2F J O S T, .m3F J O S T, .m2F J Q R S,
  .m3F J Q R S, .m3F J Q R T, .m2F J Q S T, .m2F K L O Q, .m2F K L O R, .m2F K L Q S, .m2F K L R S, .m1F K M O Q,
  .m2F K M O Q, .m3F K M O Q, .m1T K M O R, .m2F K M O R, .m2T K M O R, .m3T K M O R, .m2T K M Q R, .m3F K M Q R
]
private def sp15 : List (OrigSpec) := [
  .m3T K M Q R, .m2T K M Q S, .m3T K M Q S, .m2T K M R S, .m1F K O Q R, .m2T K O Q R, .m3T K O Q R, .m2F K O Q S,
  .m3T K O Q S, .m2T K O R S, .m3T K O R S, .m2F K Q R S, .m2T K Q R S, .m3F K Q R S, .m2T K Q S T, .m2T K R S T,
  .m3T K R S T, .m1T L M O Q, .m1T L M O R, .m2T L M O R, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m1T L O R S,
  .m2T L O R S, .m3T L O R S, .m2T L O S T, .m3T L O S T, .m2F L Q R S, .m2F L R S T, .m1T M O Q R, .m2T M O Q R
]
private def sp16 : List (OrigSpec) := [
  .m3T M O Q R, .m1F M O Q S, .m2T M O Q S, .m1F M O R S, .m1F M Q R S, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S,
  .m3T M Q R S, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m2F M R S T, .m2T M R S T, .m3F M R S T, .m3T M R S T,
  .m1T O Q R S, .m2T O Q R S, .m3T O Q R T, .m1T O Q S T, .m2T O Q S T, .m2F O R S T, .m3F O R S T, .m1F Q R S T,
  .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E K
]
private def sp17 : List (OrigSpec) := [
  .k5 A B D E L, .k5 A B D E O, .k5 A B D E Q, .k5 A B D F I, .k5 A B D G I, .k5 A B D G K, .k5 A B D G L, .k5 A B D I L,
  .k5 A B D J K, .k5 A B D K L, .k5 A B E F I, .k5 A B E F L, .k5 A B E G I, .k5 A B E G L, .k5 A B E I L, .k5 A B F G I,
  .k5 A B F I L, .k5 A B G I L, .k5 A B J K L, .k5 A D E F I, .k5 A D E F L, .k5 A D E I L, .k5 A D E I O, .k5 A D E K L,
  .k5 A D F G I, .k5 A D F I L, .k5 A D F I O, .k5 A D G I L, .k5 A D G I O, .k5 A D G K L, .k5 A D G L O, .k5 A D G L R
]
private def sp18 : List (OrigSpec) := [
  .k5 A D J K L, .k5 A E F G I, .k5 A E F I L, .k5 A E F K L, .k5 A E F L O, .k5 A E F L Q, .k5 A E G I L, .k5 A E G K L,
  .k5 A E I L O, .k5 A E I L R, .k5 A E K R S, .k5 A F G I L, .k5 A F G K L, .k5 A F G K R, .k5 A F J K L, .k5 A F K R S,
  .k5 A G J K L, .k5 A J O Q R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F L, .k5 B D E F M, .k5 B D E F O, .k5 B D E G I,
  .k5 B D E G K, .k5 B D E G L, .k5 B D E G M, .k5 B D E G O, .k5 B D E I L, .k5 B D E I O, .k5 B D E K L, .k5 B D E K M
]
private def sp19 : List (OrigSpec) := [
  .k5 B D E L O, .k5 B D E M O, .k5 B D E M R, .k5 B D E Q R, .k5 B D F G I, .k5 B D F I L, .k5 B D F I O, .k5 B D F I Q,
  .k5 B D F K L, .k5 B D F L O, .k5 B D F L R, .k5 B D F O R, .k5 B D F Q R, .k5 B D G I L, .k5 B D G I O, .k5 B D G I R,
  .k5 B D G K L, .k5 B D G K R, .k5 B D G L O, .k5 B D G L R, .k5 B D G M O, .k5 B D G M Q, .k5 B D I K L, .k5 B D I L O,
  .k5 B D I L R, .k5 B D I O R, .k5 B D I O S, .k5 B D I R S, .k5 B D J K L, .k5 B D J M O, .k5 B D J M Q, .k5 B D J Q R
]
private def sp20 : List (OrigSpec) := [
  .k5 B D K M O, .k5 B D L O R, .k5 B D L O T, .k5 B E F G I, .k5 B E F I L, .k5 B E F K L, .k5 B E F L O, .k5 B E G K L,
  .k5 B E I K L, .k5 B E I L O, .k5 B E K R S, .k5 B F G I L, .k5 B F G K L, .k5 B F G L O, .k5 B F I L O, .k5 B F I O R,
  .k5 B F J K L, .k5 B G J K L, .k5 B G K O R, .k5 B G M O R, .k5 B G M Q S, .k5 B G O R S, .k5 B J K L O, .k5 B J K L R,
  .k5 B J K M O, .k5 B J O Q R, .k5 D E F G I, .k5 D E F I L, .k5 D E I L O, .k5 D F G I L, .k5 D F G I O, .k5 D F G K L
]
private def sp21 : List (OrigSpec) := [
  .k5 D F G K O, .k5 D F I K L, .k5 D F I K Q, .k5 D F I L O, .k5 D F I M Q, .k5 D F J K L, .k5 D F J M O, .k5 D F J M R,
  .k5 D F K Q R, .k5 D F M O R, .k5 D F M R S, .k5 D G I L O, .k5 D G I L R, .k5 D G I M S, .k5 D G I O R, .k5 D G J K L,
  .k5 D G J M Q, .k5 D G J Q R, .k5 D G K O S, .k5 D G K Q R, .k5 D G M O R, .k5 D G O Q R, .k5 D I J K L, .k5 D I K M O,
  .k5 D I K M Q, .k5 D I K O R, .k5 D I K Q R, .k5 D I L O R, .k5 D I L R S, .k5 D I M O R, .k5 D I M Q R, .k5 D J K M O
]
private def sp22 : List (OrigSpec) := [
  .k5 D J K M Q, .k5 D J K M R, .k5 D J K M S, .k5 D J K O R, .k5 D J K O S, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K R S,
  .k5 D J K S T, .k5 D J L O R, .k5 D J M O Q, .k5 D J M Q R, .k5 D J M Q S, .k5 D J O Q R, .k5 D J O R S, .k5 D J O R T,
  .k5 D K M O R, .k5 D K M Q R, .k5 D K M R S, .k5 D K O Q R, .k5 E F G I K, .k5 E F G I L, .k5 E F G I O, .k5 E F G I R,
  .k5 E F G J K, .k5 E F G K L, .k5 E F G K O, .k5 E F G L O, .k5 E F G L Q, .k5 E F G L R, .k5 E F G O R, .k5 E F G O S
]
private def sp23 : List (OrigSpec) := [
  .k5 E F G Q R, .k5 E F G R S, .k5 E F I K L, .k5 E F I K Q, .k5 E F I L M, .k5 E F I L O, .k5 E F I L R, .k5 E F I L S,
  .k5 E F I M O, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K L, .k5 E F K M O, .k5 E F K O R, .k5 E F K O S,
  .k5 E F K Q R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L M O, .k5 E F L O R, .k5 E F L O S, .k5 E F L O T, .k5 E F L Q R,
  .k5 E F L Q S, .k5 E F L R S, .k5 E F O Q R, .k5 E F O R S, .k5 E G I K L, .k5 E G I L O, .k5 E G I L R, .k5 E G I O R
]
private def sp24 : List (OrigSpec) := [
  .k5 E G I Q R, .k5 E G J K L, .k5 E G J M O, .k5 E G K O R, .k5 E G K O S, .k5 E G K Q R, .k5 E G K Q S, .k5 E G K R S,
  .k5 E G L O Q, .k5 E G L O R, .k5 E G L O S, .k5 E G L Q R, .k5 E G L R S, .k5 E G M O R, .k5 E G M Q S, .k5 E G M R S,
  .k5 E I J K L, .k5 E I K M O, .k5 E I K O R, .k5 E I K O S, .k5 E I K Q R, .k5 E I K Q S, .k5 E I K R S, .k5 E I L M O,
  .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L R S, .k5 E I L R T, .k5 E I L S T
]
private def sp25 : List (OrigSpec) := [
  .k5 E I O Q R, .k5 E I O R S, .k5 E I O S T, .k5 E I R S T, .k5 E J M R S, .k5 E K M O R, .k5 E K M Q R, .k5 E K M R S,
  .k5 E K O Q R, .k5 E K O R T, .k5 E K O S T, .k5 E K Q R S, .k5 E K Q S T, .k5 E K R S T, .k5 E L M S T, .k5 E L O Q R,
  .k5 E L O R S, .k5 E L O R T, .k5 E L O S T, .k5 E L R S T, .k5 E O Q R S, .k5 E O Q R T, .k5 E O Q S T, .k5 E O R S T,
  .k5 F G I K L, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L O, .k5 F G I L R, .k5 F G I M Q
]
private def sp26 : List (OrigSpec) := [
  .k5 F G I O R, .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G J K L, .k5 F G J M Q, .k5 F G J Q R,
  .k5 F G K O R, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L O R, .k5 F G L O S, .k5 F G L Q R, .k5 F G M O R,
  .k5 F G M O S, .k5 F G M Q R, .k5 F G M Q S, .k5 F G M Q T, .k5 F G O Q R, .k5 F G Q R S, .k5 F I J K L, .k5 F I K M O,
  .k5 F I K M Q, .k5 F I K M R, .k5 F I K M S, .k5 F I K O R, .k5 F I K O S, .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S
]
private def sp27 : List (OrigSpec) := [
  .k5 F I L M O, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L R S,
  .k5 F I L R T, .k5 F I L S T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F I O R S, .k5 F I O S T, .k5 F I R S T,
  .k5 F J M Q R, .k5 F J M Q S, .k5 F K M O R, .k5 F K M Q R, .k5 F K M Q S, .k5 F K M R S, .k5 F K O Q R, .k5 F K Q R S,
  .k5 F K Q S T, .k5 F L O Q R, .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q S T, .k5 F L R S T, .k5 F M Q R S
]
private def sp28 : List (OrigSpec) := [
  .k5 F O Q R S, .k5 F O Q R T, .k5 F O Q S T, .k5 F O R S T, .k5 G I J K L, .k5 G J M O R, .k5 G J M O S, .k5 G J M Q R,
  .k5 G J M Q S, .k5 G J M R S, .k5 G J M S T, .k5 G J O Q R, .k5 G J O R S, .k5 G J O R T, .k5 G J Q R S, .k5 G J Q R T,
  .k5 G J Q S T, .k5 G J R S T, .k5 G K O Q R, .k5 G K O R S, .k5 G K Q R S, .k5 G L M O R, .k5 G M O R T, .k5 G M Q R S,
  .k5 G M Q S T, .k5 G M R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q
]
private def sp29 : List (OrigSpec) := [
  .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M S, .k5 I J K O R, .k5 I J K Q S,
  .k5 I J K R S, .k5 I J L M O, .k5 I J M Q R, .k5 I J O Q R, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R, .k5 I K M O S,
  .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O R S, .k5 I K O R T,
  .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O R, .k5 I L M O S, .k5 I L O Q R
]
private def sp30 : List (OrigSpec) := [
  .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R, .k5 I M Q R S, .k5 I O Q R S,
  .k5 I O Q R T, .k5 I O R S T, .k5 J M O Q R, .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T, .k5 J O Q R S, .k5 J Q R S T,
  .k5 K M O Q S, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S,
  .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S
]
private def sp31 : List (OrigSpec) := [
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T,
  .k5 L O R S T, .k5 O Q R S T, .k6 A B D F G J, .k6 A B D F G K, .k6 A B D F I J, .k6 A B D F J M, .k6 A B D F J Q, .k6 A B D F J R,
  .k6 A B D F J S, .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F M Q, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F Q R,
  .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G I J, .k6 A B D G J M, .k6 A B D G J O
]
private def sp32 : List (OrigSpec) := [
  .k6 A B D G J Q, .k6 A B D G J R, .k6 A B D G J S, .k6 A B D G J T, .k6 A B D G K M, .k6 A B D G K O, .k6 A B D G M Q, .k6 A B D G M S,
  .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T, .k6 A B D J O Q, .k6 A B D J O S, .k6 A B D J Q R,
  .k6 A B D J Q S, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T, .k6 A B D K M Q, .k6 A B D M O Q, .k6 A B D M Q R,
  .k6 A B D M Q S, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q R T, .k6 A B D Q S T
]
private def sp33 : List (OrigSpec) := [
  .k6 A B D R S T, .k6 A B E F G J, .k6 A B E F J M, .k6 A B E G J Q, .k6 A B F G K M, .k6 A B F J M Q, .k6 A B F J S T, .k6 A B F M Q T,
  .k6 A B F Q R S, .k6 A B F Q R T, .k6 A B F Q S T, .k6 A B F R S T, .k6 A B J K M Q, .k6 A B J K M S, .k6 A B J K Q R, .k6 A B J M O Q,
  .k6 A B J M Q R, .k6 A B J M Q S, .k6 A B J M Q T, .k6 A B J M R S, .k6 A B J M S T, .k6 A B J O Q S, .k6 A B J O R S, .k6 A B J Q R S,
  .k6 A B J Q R T, .k6 A B J Q S T, .k6 A B J R S T, .k6 A B M O Q S, .k6 A B M Q R S, .k6 A B M Q S T, .k6 A B M R S T, .k6 A B Q R S T
]
private def sp34 : List (OrigSpec) := [
  .k6 A D E F G J, .k6 A D E G J M, .k6 A D E G J Q, .k6 A D E G K M, .k6 A D F G K M, .k6 A D F G Q T, .k6 A D F J Q R, .k6 A D F J R T,
  .k6 A D F J S T, .k6 A D F M Q R, .k6 A D F M Q S, .k6 A D F M R S, .k6 A D F M S T, .k6 A D F Q S T, .k6 A D G I K M, .k6 A D G J Q R,
  .k6 A D G J Q S, .k6 A D G J Q T, .k6 A D G K M Q, .k6 A D G K M T, .k6 A D G M O Q, .k6 A D G M Q S, .k6 A D G M Q T, .k6 A D J M O Q,
  .k6 A D J M O R, .k6 A D J M Q R, .k6 A D J M Q S, .k6 A D J M Q T, .k6 A D J M R S, .k6 A D J M S T, .k6 A D J Q R S, .k6 A D J Q R T
]
private def sp35 : List (OrigSpec) := [
  .k6 A D J Q S T, .k6 A D J R S T, .k6 A D M O Q T, .k6 A D M O R S, .k6 A D M Q R S, .k6 A D M Q S T, .k6 A D M R S T, .k6 A D Q R S T,
  .k6 A E F G J M, .k6 A E F G J O, .k6 A E F G J Q, .k6 A E F G J R, .k6 A E F G J S, .k6 A E F G K M, .k6 A E F J O Q, .k6 A E F J Q S,
  .k6 A E G J M Q, .k6 A E G J M T, .k6 A E G J O Q, .k6 A E G J Q R, .k6 A E G J Q T, .k6 A E G J R S, .k6 A E G J R T, .k6 A E G J S T,
  .k6 A E G K M Q, .k6 A E G M O Q, .k6 A E G M Q S, .k6 A E G M S T, .k6 A E G Q R T, .k6 A E J K M Q, .k6 A E J M O Q, .k6 A E J M Q T
]
private def sp36 : List (OrigSpec) := [
  .k6 A E J M R S, .k6 A E J Q R S, .k6 A F G J M Q, .k6 A F G J M T, .k6 A F G J O Q, .k6 A F G J Q R, .k6 A F G J Q T, .k6 A F G J S T,
  .k6 A F G K O Q, .k6 A F G M Q S, .k6 A F G M R S, .k6 A F G M S T, .k6 A F J K M Q, .k6 A F J K M R, .k6 A F J K M S, .k6 A F J K M T,
  .k6 A F J K O Q, .k6 A F J M O Q, .k6 A F J M Q R, .k6 A F J M Q S, .k6 A F J R S T, .k6 A F M Q R S, .k6 A F M R S T, .k6 A F Q R S T,
  .k6 A G J M O Q, .k6 A G J M O R, .k6 A G J M S T, .k6 A G J Q R S, .k6 A G M Q S T, .k6 A G M R S T, .k6 A J M O Q S, .k6 A J M O Q T
]
private def sp37 : List (OrigSpec) := [
  .k6 A J M O R S, .k6 A J M Q R S, .k6 A J M Q R T, .k6 A J M Q S T, .k6 A J M R S T, .k6 A J Q R S T, .k6 A M Q R S T, .k6 B D F G J M,
  .k6 B D F G J S, .k6 B D F G J T, .k6 B D F G K M, .k6 B D F J M S, .k6 B D F M Q S, .k6 B D F M S T, .k6 B D F Q S T, .k6 B D G I K M,
  .k6 B D G J M Q, .k6 B D G J M R, .k6 B D G J M S, .k6 B D G J M T, .k6 B D G J O Q, .k6 B D G J O R, .k6 B D G J Q R, .k6 B D G J S T,
  .k6 B D G K M Q, .k6 B D G K M R, .k6 B D G K M S, .k6 B D G K M T, .k6 B D G K O Q, .k6 B D G M O Q, .k6 B D G M Q S, .k6 B D G M Q T
]
private def sp38 : List (OrigSpec) := [
  .k6 B D G M S T, .k6 B D G Q S T, .k6 B D I K Q R, .k6 B D J M Q S, .k6 B D M Q R S, .k6 B D M Q S T, .k6 B D M R S T, .k6 B D Q R S T,
  .k6 B E F G J M, .k6 B E F G J O, .k6 B E F G J Q, .k6 B E F G J R, .k6 B E F G J S, .k6 B E F G J T, .k6 B E F I K M, .k6 B E F J R T,
  .k6 B E F J S T, .k6 B E G J Q R, .k6 B E G J Q T, .k6 B E G Q R S, .k6 B E I J Q S, .k6 B E J K M Q, .k6 B E J K O Q, .k6 B E J L O Q,
  .k6 B E J M O Q, .k6 B E J Q R S, .k6 B F G K M Q, .k6 B F G K M S, .k6 B F G K O Q, .k6 B F G K Q S, .k6 B F J M O Q, .k6 B F J Q S T
]
private def sp39 : List (OrigSpec) := [
  .k6 B G I K M Q, .k6 B G I K M S, .k6 B J K O R S, .k6 B J M O Q S, .k6 B J M O R S, .k6 B J M Q R S, .k6 B J M Q S T, .k6 B J M R S T,
  .k6 B J Q R S T, .k6 B M Q R S T, .k6 D E F G J M, .k6 D E F G J O, .k6 D E F G J Q, .k6 D E F G J R, .k6 D E F G J S, .k6 D E F G J T,
  .k6 D E F G K M, .k6 D E F G M Q, .k6 D E F G M R, .k6 D E F G M T, .k6 D E F G O Q, .k6 D E F I J M, .k6 D E F I K M, .k6 D E F J M Q,
  .k6 D E F J Q S, .k6 D E F J R S, .k6 D E G I K M, .k6 D E G J M O, .k6 D E G J M Q, .k6 D E G J M R, .k6 D E G J M S, .k6 D E G J M T
]
private def sp40 : List (OrigSpec) := [
  .k6 D E G J O Q, .k6 D E G J Q R, .k6 D E G J Q S, .k6 D E G J Q T, .k6 D E G J R S, .k6 D E G J S T, .k6 D E G K M Q, .k6 D E G M O Q,
  .k6 D E G M Q R, .k6 D E G M Q T, .k6 D E G Q R S, .k6 D E G Q R T, .k6 D E I J M R, .k6 D E I J Q R, .k6 D E I L O Q, .k6 D E L O Q S,
  .k6 D E M Q S T, .k6 D E Q R S T, .k6 D F G J M Q, .k6 D F G J O Q, .k6 D F G J Q R, .k6 D F G K M Q, .k6 D F G K M T, .k6 D F G K O Q,
  .k6 D F G L O Q, .k6 D F M Q S T, .k6 D F M R S T, .k6 D F Q R S T, .k6 D G I J Q T, .k6 D G I K M Q, .k6 D G I K M S, .k6 D G I K M T
]
private def sp41 : List (OrigSpec) := [
  .k6 D G K M O Q, .k6 D G K M Q R, .k6 D G K M Q S, .k6 D G K M Q T, .k6 D G K M R S, .k6 D G K O R S, .k6 D G K Q R S, .k6 D G M O R S,
  .k6 D G M O S T, .k6 D J M Q S T, .k6 D J Q R S T, .k6 D M O Q S T, .k6 D M Q R S T, .k6 E F G J M O, .k6 E F G J M Q, .k6 E F G J M R,
  .k6 E F G J M S, .k6 E F G J M T, .k6 E F G J O Q, .k6 E F G J Q R, .k6 E F G J Q S, .k6 E F G J Q T, .k6 E F G J R S, .k6 E F G K M Q,
  .k6 E F G K M T, .k6 E F G M O Q, .k6 E F I K M S, .k6 E F I L M Q, .k6 E F J L O Q, .k6 E G I L M Q, .k6 E G I L O Q, .k6 E J Q R S T
]
private def sp42 : List (OrigSpec) := [
  .k6 E M O Q S T, .k6 F G K L M Q, .k6 F G K L O Q, .k6 F G K L O R, .k6 F G K L R S, .k6 F G K M O Q, .k6 F G K M Q R, .k6 F G K M Q S,
  .k6 F G K M Q T, .k6 F G K M R S, .k6 F G K O Q S, .k6 F G K O R S, .k6 F G K O S T, .k6 F G K Q R S, .k6 F G K Q S T, .k6 F G K R S T,
  .k6 F G M O Q S, .k6 F G M Q S T, .k6 F G M R S T, .k6 F I K O Q S, .k6 F J K O S T, .k6 F J K Q R S, .k6 F J K Q S T, .k6 F J M O Q S,
  .k6 F J M O Q T, .k6 F J M O R S, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J M R S T, .k6 F J O R S T, .k6 F J Q R S T
]
private def sp43 : List (OrigSpec) := [
  .k6 G I K M R S, .k6 G I K Q R S, .k6 G I K R S T, .k6 G I L M Q R, .k6 G I L Q R S, .k6 G I M Q S T, .k6 G I Q R S T, .k6 G J Q R S T,
  .k6 G K L R S T, .k6 G K M R S T, .k6 I M Q R S T, .k6 J K O Q S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J M O Q S T, .k6 J M O R S T,
  .k6 J M Q R S T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K L Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A I B D E F, .j44 A I D G B E,
  .j44 A I D G E F, .j44 A I F G B D, .j44 A J B F E G, .j35 A J B E F G, .j35 A J F B D G, .j35 A K G B D I, .j35 A K J B D F, .j35 A K J B D I
]
private def sp44 : List (OrigSpec) := [
  .j35 A K J E F I, .j44 A L J K B D, .j44 A L J K D E, .j44 A M B D G J, .j44 A M B J D G, .j44 A M F J D G, .j35 A M B E G J, .j35 A M F B D J,
  .j35 A M G B D J, .j35 A M G B E K, .j35 A M J B D F, .j35 A M J B D G, .j35 A M J B D I, .j35 A M J B D K, .j35 A M J B E K, .j35 A M J B G K,
  .j35 A M J D E K, .j35 A M J D F K, .j35 A M J D F L, .j35 A M J D G K, .j35 A M J F G K, .j44 A Q B D G J, .j35 A Q B D J M, .j35 A Q B D J O,
  .j35 A Q B D M O, .j35 A Q B E G J, .j35 A Q D F G J, .j35 A Q F B D J, .j35 A Q F D G J, .j35 A Q F E G J, .j35 A Q J B D F, .j35 A Q J B D G
]
private def sp45 : List (OrigSpec) := [
  .j35 A Q J B D K, .j35 A Q J B F M, .j35 A Q J B G M, .j35 A Q J B G O, .j35 A Q J D G K, .j35 A Q J D G M, .j35 A Q J D G O, .j35 A Q J E G M,
  .j35 A Q J E K M, .j35 A Q J F G K, .j35 A Q J F K M, .j35 A Q J G K M, .j35 A Q J G M O, .j35 A Q M B D F, .j35 A Q M B D G, .j35 A Q M B D J,
  .j35 A Q M E G J, .j35 A Q M F J K, .j35 A Q M J K O, .j44 B I D G E F, .j44 B J D E F G, .j44 B J D E F I, .j35 B K J E F I, .j44 B L J K D F,
  .j44 B L J K E F, .j44 B M D E F G, .j44 B M D G G J, .j44 B M F J D G, .j44 B M F J D K, .j35 B M D D G J, .j35 B M D F G J, .j35 B M F D G J
]
private def sp46 : List (OrigSpec) := [
  .j35 B M F E I K, .j35 B M G E F K, .j35 B M G E I K, .j35 B M J D F G, .j35 B M J D G K, .j35 B M J D G L, .j35 B M J D I K, .j35 B M J E F G,
  .j35 B M J F G K, .j44 B O D K E I, .j44 B O D K F I, .j44 B O K M D G, .j35 B O J E F I, .j35 B O J E F K, .j35 B O J E I K, .j35 B O M D G K,
  .j44 B Q D E G J, .j35 B Q D E G J, .j35 B Q D F G J, .j35 B Q F D G J, .j35 B Q F D K M, .j35 B Q F D M O, .j35 B Q J D G K, .j35 B Q J D G M,
  .j35 B Q J D G O, .j35 B Q J D I K, .j35 B Q J D I M, .j35 B Q J D I O, .j35 B Q J D K M, .j35 B Q J D K O, .j35 B Q J D M O, .j35 B Q J E F G
]
private def sp47 : List (OrigSpec) := [
  .j35 B Q J F G K, .j35 B Q J F I K, .j35 B Q J G M O, .j35 B Q M D G J, .j35 B Q M D G K, .j35 B Q M D G O, .j35 B R F D K M, .j35 B R J D K M,
  .j35 B R M D G K, .j35 B R Q D G J, .j35 B R Q D G K, .j35 B R Q D G M, .j35 B R Q D J M, .j35 B R Q D J O, .j35 B R Q E G M, .j35 B R Q G J Q,
  .j44 D I F G E F, .j35 D K G E F I, .j35 D K J E F G, .j35 D K J E F I, .j35 D K J E G I, .j44 D L F K E I, .j44 D L G I E F, .j44 D L G I E G,
  .j44 D L G K E F, .j44 D L G K E I, .j44 D L G K E J, .j44 D L G K F I, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J
]
private def sp48 : List (OrigSpec) := [
  .j44 D L J K E K, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K F J, .j44 D L J K G I, .j44 D L J K G K, .j44 D L J K I K, .j35 D L J E F G,
  .j35 D L J E G I, .j44 D M F G G K, .j44 D M F J E G, .j44 D M F J E K, .j44 D M F J E L, .j44 D M F J G K, .j44 D M G J E L, .j44 D M J K E G,
  .j44 D M J K G K, .j35 D M F E G J, .j35 D M G E F I, .j35 D M G E F K, .j35 D M G E I K, .j35 D M G F I K, .j35 D M J E F G, .j35 D M J E F I,
  .j35 D M J E F K, .j35 D M J E G J, .j35 D M J E G K, .j35 D M J E I K, .j35 D M J E J K, .j35 D M J F G J, .j35 D M J F G K, .j35 D M J F I J
]
private def sp49 : List (OrigSpec) := [
  .j35 D M J F I K, .j35 D M J G I K, .j44 D O F G E I, .j44 D O F G E L, .j44 D O F J E K, .j44 D O F M E I, .j44 D O F M E K, .j44 D O F M G K,
  .j44 D O F M I L, .j44 D O G I E F, .j44 D O G I E L, .j44 D O G K E F, .j44 D O G K E I, .j44 D O G K E L, .j44 D O G K F L, .j44 D O G K I J,
  .j44 D O G K I L, .j44 D O G M E F, .j44 D O G M E G, .j44 D O G M E K, .j44 D O G M E L, .j44 D O G M F I, .j44 D O G M F L, .j44 D O G M I L,
  .j44 D O I K E L, .j44 D O I M E L, .j44 D O J K E L, .j44 D O J K F G, .j44 D O J K F I, .j44 D O J K G I, .j44 D O J M E F, .j44 D O J M E G
]
private def sp50 : List (OrigSpec) := [
  .j44 D O J M E J, .j44 D O J M E K, .j44 D O J M E L, .j44 D O J M F G, .j44 D O J M F I, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M G I,
  .j44 D O J M G K, .j44 D O J M G L, .j44 D O K M E L, .j35 D O J E F G, .j35 D O J E G K, .j35 D O J E G M, .j35 D O J F G K, .j35 D O M E G J,
  .j35 D O M E G K, .j35 D O M F G J, .j35 D O M F G K, .j35 D O M F I K, .j35 D O M G I K, .j44 D Q F J G K, .j44 D Q F J I O, .j44 D Q F J L O,
  .j44 D Q F K I L, .j44 D Q F K L O, .j44 D Q F L E O, .j44 D Q F M E K, .j44 D Q F M E L, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q F M L O
]
private def sp51 : List (OrigSpec) := [
  .j44 D Q G K E O, .j44 D Q G K F L, .j44 D Q G L E O, .j44 D Q G M E K, .j44 D Q G M E O, .j44 D Q G M F I, .j44 D Q G M F K, .j44 D Q G M F L,
  .j44 D Q G M F O, .j44 D Q G M I O, .j44 D Q G M L O, .j44 D Q I K E O, .j44 D Q J K E O, .j44 D Q J K F L, .j44 D Q J L E O, .j44 D Q J M F I,
  .j44 D Q J M F L, .j44 D Q J M F O, .j44 D Q J M G I, .j44 D Q J M G L, .j44 D Q K M E O, .j35 D Q F E G J, .j35 D Q F E K M, .j35 D Q F G K M,
  .j35 D Q F G K O, .j35 D Q G F K O, .j35 D Q G F L M, .j35 D Q G I K M, .j35 D Q J E F G, .j35 D Q J E F K, .j35 D Q J E F O, .j35 D Q J E G J
]
private def sp52 : List (OrigSpec) := [
  .j35 D Q J E G K, .j35 D Q J E G M, .j35 D Q J E G O, .j35 D Q J E I K, .j35 D Q J E J M, .j35 D Q J E K M, .j35 D Q J E K O, .j35 D Q J E L M,
  .j35 D Q J E L O, .j35 D Q J E M O, .j35 D Q J F G K, .j35 D Q J F G O, .j35 D Q J F I K, .j35 D Q J F I M, .j35 D Q J F I O, .j35 D Q J F K M,
  .j35 D Q J F K O, .j35 D Q J F L M, .j35 D Q J F M O, .j35 D Q J G I K, .j35 D Q J G I O, .j35 D Q J G J M, .j35 D Q J G K M, .j35 D Q J G K O,
  .j35 D Q J G M O, .j35 D Q J J M O, .j35 D Q M E F O, .j35 D Q M E G J, .j35 D Q M E G K, .j35 D Q M E G O, .j35 D Q M E K O, .j35 D Q M E L O
]
private def sp53 : List (OrigSpec) := [
  .j35 D Q M F G J, .j35 D Q M F G K, .j35 D Q M F G O, .j35 D Q M F I J, .j35 D Q M F I K, .j35 D Q M F I O, .j35 D Q M F L O, .j35 D Q M G I K,
  .j35 D Q M G I O, .j35 D Q M G K O, .j35 D Q M G L O, .j35 D Q M G M O, .j35 D Q M I L O, .j35 D Q O E G J, .j44 D R F M G L, .j44 D R F M I L,
  .j44 D R F Q E K, .j44 D R F Q E L, .j44 D R F Q G K, .j44 D R F Q G L, .j44 D R F Q I K, .j44 D R G I E O, .j44 D R G K E L, .j44 D R G K E O,
  .j44 D R G K F I, .j44 D R G M E L, .j44 D R G M F L, .j44 D R G M I L, .j44 D R G O E K, .j44 D R G O E L, .j44 D R G O F K, .j44 D R G O I K
]
private def sp54 : List (OrigSpec) := [
  .j44 D R G Q E G, .j44 D R G Q E K, .j44 D R G Q F I, .j44 D R G Q F K, .j44 D R G Q F L, .j44 D R G Q I K, .j44 D R G Q I L, .j44 D R G Q K M,
  .j44 D R I K E O, .j44 D R I O E L, .j44 D R J K I L, .j44 D R J M F I, .j44 D R J M G K, .j44 D R J M G L, .j44 D R J M L O, .j44 D R J O E K,
  .j44 D R J O F G, .j44 D R J O F K, .j44 D R J O G I, .j44 D R J O G K, .j44 D R J Q E G, .j44 D R J Q E J, .j44 D R J Q E K, .j44 D R J Q E L,
  .j44 D R J Q F G, .j44 D R J Q F I, .j44 D R J Q F K, .j44 D R J Q F L, .j44 D R J Q G I, .j44 D R J Q G J, .j44 D R J Q G K, .j44 D R J Q G L
]
private def sp55 : List (OrigSpec) := [
  .j44 D R K M E O, .j44 D R K O E L, .j44 D R M O E L, .j35 D R F G K M, .j35 D R F G K Q, .j35 D R J E F G, .j35 D R J E F K, .j35 D R J E G J,
  .j35 D R J E G K, .j35 D R J E I K, .j35 D R J E K M, .j35 D R J E K O, .j35 D R J F G K, .j35 D R J F K M, .j35 D R J F K Q, .j35 D R J G K M,
  .j35 D R J G K Q, .j35 D R M E G J, .j35 D R M E I K, .j35 D R M E J K, .j35 D R M E J Q, .j35 D R M F G J, .j35 D R M F G K, .j35 D R M F G Q,
  .j35 D R M F I K, .j35 D R M G I L, .j35 D R M G I Q, .j35 D R M G K Q, .j35 D R Q E F O, .j35 D R Q E G J, .j35 D R Q F G J, .j35 D R Q F I J
]
private def sp56 : List (OrigSpec) := [
  .j35 D R Q G K M, .j35 D R Q G K O, .j35 D R Q G M O, .j35 D R Q J M O, .j44 D S J M M Q, .j35 D S F G K M, .j35 D S F G K Q, .j35 D S F I K Q,
  .j35 D S J E K O, .j35 D S J F I M, .j35 D S J F K Q, .j35 D S J F L M, .j35 D S J F L Q, .j35 D S J G K M, .j35 D S J G K Q, .j35 D S J G K R,
  .j35 D S J G O R, .j35 D S J K O R, .j35 D S M E G J, .j35 D S M F G Q, .j35 D S M F I K, .j35 D S M G I Q, .j35 D S M G K R, .j35 D S M G O Q,
  .j35 D S M G O R, .j35 D S Q F G J, .j35 D S Q G I J, .j35 D S Q G K M, .j35 D S Q G K R, .j35 D S Q G M O, .j35 D S Q G M R, .j35 D S Q J M O
]
private def sp57 : List (OrigSpec) := [
  .j35 D S R G K Q, .j44 E L F I G I, .j44 E L G K F I, .j44 E L J K F I, .j44 E L J K G I, .j44 E M F G I K, .j44 E M F J I L, .j35 E M G F G K,
  .j35 E M G F I K, .j35 E M J F G K, .j35 E M J F I K, .j35 E M J G I K, .j35 E M J G I L, .j44 E O F G I L, .j44 E O F L F G, .j44 E O F M I L,
  .j44 E O G I F L, .j44 E O G K F L, .j44 E O G K I L, .j44 E O G K K L, .j44 E O G M F I, .j44 E O G M F L, .j44 E O G M I L, .j44 E O I K F L,
  .j44 E O I L F G, .j44 E O I L G I, .j44 E O I M F L, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J M F I, .j44 E O J M F L, .j44 E O K M F L
]
private def sp58 : List (OrigSpec) := [
  .j44 E O K M I L, .j35 E O J F I K, .j35 E O M F G J, .j44 E Q F G G M, .j44 E Q F G I O, .j44 E Q F M I O, .j44 E Q F M L O, .j44 E Q G K F O,
  .j44 E Q G K I O, .j44 E Q G M F O, .j44 E Q I K F O, .j44 E Q I M F O, .j44 E Q J K F O, .j44 E Q J K G L, .j44 E Q J L F O, .j44 E Q J M F O,
  .j44 E Q K M F O, .j44 E Q K M I L, .j35 E Q J F G M, .j35 E Q J F I K, .j35 E Q J F L O, .j35 E Q J G I K, .j35 E Q J G I L, .j35 E Q J I L O,
  .j35 E Q J J M O, .j35 E Q M F G J, .j35 E Q M F L O, .j44 E R G K F L, .j44 E R G K F O, .j44 E R G K I O, .j44 E R G M F L, .j44 E R G O F L
]
private def sp59 : List (OrigSpec) := [
  .j44 E R G Q M O, .j44 E R J K F I, .j44 E R J K F L, .j44 E R J K F O, .j44 E R J M I O, .j44 E R J O I L, .j44 E R J Q F L, .j44 E R J Q I O,
  .j44 E R K M F O, .j44 E R K M I O, .j44 E R K O F I, .j44 E R K O F L, .j44 E R K Q I O, .j44 E R L Q I O, .j44 E R M O F L, .j35 E R Q F G J,
  .j44 E S J Q Q R, .j44 F M G I I K, .j44 F M J K I L, .j44 F O G K I L, .j44 F O G M I K, .j44 F O G M I L, .j44 F O J M G K, .j44 F O J M I L,
  .j44 F O J M K L, .j44 F O K M I L, .j44 F Q G I L O, .j44 F Q G K I O, .j44 F Q G K L O, .j44 F Q G M I K, .j44 F Q G M I L, .j44 F Q G M I O
]
private def sp60 : List (OrigSpec) := [
  .j44 F Q G M K L, .j44 F Q G M L O, .j44 F Q I K L O, .j44 F Q I M L O, .j44 F Q J M G L, .j44 F Q J M I L, .j44 F Q J M L O, .j44 F Q K M I O,
  .j44 F Q K M L O, .j35 F Q G I K O, .j35 F Q J G K L, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q J G M O, .j35 F Q J I L O, .j35 F Q J I M O,
  .j35 F Q J K L O, .j35 F Q J K M O, .j35 F Q M G K M, .j35 F Q M G K O, .j35 F Q M G L O, .j35 F Q M J K O, .j44 F R G K K L, .j44 F R G K L O,
  .j44 F R G M I L, .j44 F R G M L O, .j44 F R G Q I K, .j44 F R G Q I L, .j44 F R G Q L O, .j44 F R J M L Q, .j44 F R J O G K, .j44 F R J Q G K
]
private def sp61 : List (OrigSpec) := [
  .j44 F R K Q I O, .j44 F R M O I L, .j44 F R M Q G K, .j44 F R M Q G L, .j44 F R M Q J K, .j35 F R J G K M, .j35 F R J G K Q, .j35 F R J I L M,
  .j35 F R J I L O, .j35 F R M G K Q, .j35 F R M J K Q, .j35 F R Q G K M, .j35 F R Q G K O, .j35 F R Q G M O, .j35 F R Q J M O, .j44 F S G I O Q,
  .j44 F S G M O Q, .j44 F S I M O Q, .j44 F S I M O R, .j44 F S J M L R, .j44 F S K Q L O, .j44 F S K Q L R, .j44 F S K R L O, .j44 F S Q R I L,
  .j35 F S J G K M, .j35 F S J G K Q, .j35 F S J G K R, .j35 F S J G M Q, .j35 F S J G O Q, .j35 F S J G O R, .j35 F S J K Q R, .j35 F S J M O Q
]
private def sp62 : List (OrigSpec) := [
  .j35 F S J M O R, .j35 F S J M Q R, .j35 F S M G K Q, .j35 F S M G K R, .j35 F S M G O R, .j35 F S M J K Q, .j35 F S M J O Q, .j35 F S M J Q R,
  .j35 F S Q G K M, .j35 F S Q G K O, .j35 F S Q G K R, .j35 F S Q G M O, .j35 F S Q G M R, .j35 F S Q J M O, .j35 F S Q J M R, .j35 F S R G K Q,
  .j35 F S R J M Q, .j35 F T J G K L, .j35 F T J G K M, .j35 F T J G M Q, .j35 F T J K Q S, .j35 F T J L R S, .j35 F T J M O Q, .j35 F T J M Q R,
  .j35 F T J M Q S, .j35 F T J M R S, .j35 F T J Q R S, .j35 F T M G K M, .j35 F T M J O Q, .j35 F T M J Q R, .j35 F T M J Q S, .j35 F T M Q R S
]
private def sp63 : List (OrigSpec) := [
  .j35 F T Q G K M, .j35 F T Q J M O, .j35 F T Q J M R, .j35 F T Q J M S, .j35 F T Q M R S, .j35 F T R J M Q, .j35 F T S G K M, .j35 F T S J M Q,
  .j44 G M J K I L, .j44 G O J K I L, .j44 G O J L I L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O J M K L, .j44 G O J M K M, .j44 G Q J K I L,
  .j44 G Q J K I O, .j44 G Q J K K M, .j44 G Q J K K O, .j44 G Q J K L O, .j44 G Q J L I O, .j44 G Q J M I K, .j44 G Q J M I L, .j44 G Q J M I O,
  .j44 G Q J M K L, .j44 G Q J M K O, .j44 G Q J M L O, .j35 G Q J I J M, .j35 G Q J I K M, .j35 G Q J I K O, .j35 G Q J I L M, .j35 G Q J I L O
]
private def sp64 : List (OrigSpec) := [
  .j35 G Q J I M O, .j35 G Q J K M O, .j35 G Q M I K O, .j35 G Q M I L O, .j44 G R J K I O, .j44 G R J L I O, .j44 G R J M I K, .j44 G R J M I L,
  .j44 G R J M I O, .j44 G R J M K O, .j44 G R J M K Q, .j44 G R J M L O, .j44 G R J O I L, .j44 G R J Q I K, .j44 G R J Q I L, .j44 G R J Q I O,
  .j44 G R J Q K L, .j44 G R J Q K M, .j44 G R J Q K O, .j44 G R J Q L O, .j44 G R J Q M O, .j44 G R K O I L, .j44 G R K Q I L, .j44 G R K Q I O,
  .j44 G R M O I L, .j44 G R M O K L, .j44 G R M Q I K, .j44 G R M Q I L, .j44 G R M Q K M, .j44 G R O Q I L, .j35 G R J I K M, .j35 G R J I K Q
]
private def sp65 : List (OrigSpec) := [
  .j35 G R J I L M, .j35 G R J I L O, .j35 G R J I M Q, .j35 G R J K M O, .j35 G R J K M Q, .j35 G R K J M O, .j35 G R K K M O, .j35 G R M I K Q,
  .j35 G R M I L O, .j35 G R M I L Q, .j35 G R Q I L M, .j35 G R Q I L O, .j44 G S J K I R, .j44 G S J K K L, .j44 G S J K K M, .j44 G S J K L Q,
  .j44 G S J K L R, .j44 G S J M I R, .j44 G S J M K L, .j44 G S J M K O, .j44 G S J M K R, .j44 G S J M L R, .j44 G S J M O Q, .j44 G S J O I L,
  .j44 G S J O I R, .j44 G S J Q I R, .j44 G S J Q K M, .j44 G S J Q K O, .j44 G S J Q K R, .j44 G S J Q L O, .j44 G S J Q L R, .j44 G S J Q M R
]
private def sp66 : List (OrigSpec) := [
  .j44 G S J R I L, .j44 G S J R I O, .j44 G S J R K M, .j44 G S J R K Q, .j44 G S J R L O, .j44 G S K O I R, .j44 G S K Q I O, .j44 G S K Q I R,
  .j44 G S K Q L O, .j44 G S K Q L R, .j44 G S K Q O R, .j44 G S K R I O, .j44 G S K R L O, .j44 G S M O I L, .j44 G S M Q K M, .j44 G S M Q K R,
  .j44 G S M R I L, .j44 G S Q R I L, .j44 G S Q R I O, .j44 G S Q R K Q, .j35 G S J I K M, .j35 G S J I K O, .j35 G S J I K Q, .j35 G S J I K R,
  .j35 G S J I L M, .j35 G S J I L O, .j35 G S J I L Q, .j35 G S J I L R, .j35 G S J I M Q, .j35 G S J I M R, .j35 G S J I O Q, .j35 G S J I O R
]
private def sp67 : List (OrigSpec) := [
  .j35 G S J I Q R, .j35 G S J K M Q, .j35 G S J K M R, .j35 G S J K O Q, .j35 G S J K O R, .j35 G S J K Q R, .j35 G S J L O R, .j35 G S J L Q R,
  .j35 G S J M O Q, .j35 G S J M O R, .j35 G S J M Q R, .j35 G S M I K Q, .j35 G S M I L O, .j35 G S M I L R, .j35 G S Q I L O, .j44 G T J K K M,
  .j44 G T J M K M, .j44 G T J Q K M, .j44 G T J Q M O, .j44 G T J R M Q, .j44 G T J S K M, .j44 G T J S M Q, .j44 G T K Q O S, .j44 G T M Q R S,
  .j44 G T O Q R S, .j44 G T Q R O S, .j44 G T Q S O R, .j35 G T J I K M, .j35 G T J I K Q, .j35 G T J I M Q, .j35 G T J I M S, .j35 G T J I O R
]
private def sp68 : List (OrigSpec) := [
  .j35 G T J I R S, .j35 G T J K M Q, .j35 G T J K M S, .j35 G T J K Q R, .j35 G T J K Q S, .j35 G T J K R S, .j35 G T J L Q S, .j35 G T J L R S,
  .j35 G T J M O Q, .j35 G T J M Q R, .j35 G T J M Q S, .j35 G T J M R S, .j35 G T J O Q S, .j35 G T J O R S, .j35 G T J Q R S, .j44 I Q J K L O,
  .j44 I Q J M L O, .j44 I Q J M M O, .j44 I Q K M L O, .j44 I R J M L O, .j44 I R J Q L O, .j44 I R K M L O, .j44 I R K Q L O, .j44 I R M Q L O,
  .j44 I S J K O R, .j44 I S J M L R, .j44 I S J M O R, .j44 I S J Q L O, .j44 I S J Q L R, .j44 I S J Q O R, .j44 I S K M L O, .j44 I S K M L R
]
private def sp69 : List (OrigSpec) := [
  .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q O R, .j44 I S K R L M, .j44 I S K R L O, .j44 I S M Q L O,
  .j44 I S M Q O R, .j44 I S O Q L R, .j35 I S J L O R, .j44 I T J M R S, .j44 I T J Q R S, .j44 I T J S Q R, .j44 I T M Q R S, .j44 I T M S Q R,
  .j44 I T O Q R S, .j44 I T Q R O S, .j44 I T Q S O R, .j35 J Q M K M O, .j44 J R M Q K M, .j44 J R M Q K O, .j44 J R M Q L O, .j44 J R O Q K O,
  .j35 J R Q K M O, .j44 J S M Q K M, .j44 J S M Q K R, .j44 J S M Q O R, .j44 J S M R K Q, .j44 J S Q R K O, .j44 J S Q R K Q, .j44 J S Q R L O
]
private def sp70 : List (OrigSpec) := [
  .j44 J S Q R M O, .j35 J S M K O Q, .j35 J S M K O R, .j35 J S M K Q R, .j35 J S Q K O R, .j35 J S Q M O R, .j44 J T M Q O S, .j44 J T M Q R S,
  .j44 J T M R K Q, .j44 J T M S O Q, .j44 J T M S O R, .j44 J T M S Q R, .j44 J T O Q R S, .j44 J T Q R M Q, .j44 J T Q R O S, .j44 J T Q S K Q,
  .j44 J T Q S L R, .j44 J T Q S O R, .j44 J T R S M R, .j35 J T M K O Q, .j35 J T M K Q R, .j35 J T M K Q S, .j35 J T M K R S, .j35 J T M L Q S,
  .j35 J T M L R S, .j35 J T M O Q S, .j35 J T M O R S, .j35 J T M Q R S, .j35 J T Q K M Q, .j35 J T Q K O S, .j35 J T Q K R S, .j35 J T Q M O Q
]
private def sp71 : List (OrigSpec) := [
  .j35 J T Q M O R, .j35 J T Q M O S, .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T R M Q S, .j35 J T R M R S, .j35 J T R Q R S, .j35 J T S M O Q,
  .j35 J T S M Q R, .j35 J T S M Q S, .j35 J T S Q R S, .j44 K R M O L O, .j44 K R M Q L O, .j44 K R O Q L M, .j44 K R O Q L O, .j44 K S M O L R,
  .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S Q R L O, .j35 K S M L O Q, .j35 K S M L O R,
  .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M O R S, .j44 K T M Q L O, .j44 K T M Q L S, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S
]
private def sp72 : List (OrigSpec) := [
  .j44 K T M R O S, .j44 K T M S L O, .j44 K T M S L R, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q L S, .j44 K T O Q R S,
  .j44 K T O R L S, .j44 K T O S L R, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R,
  .j44 K T R S L O, .j35 K T M L O Q, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O R S, .j35 K T M Q R S,
  .j35 K T Q O R S, .j44 L S M Q O R, .j44 L T M Q R S, .j44 L T M S Q R, .j44 L T O Q R S, .j44 L T O R R S, .j44 L T Q R O S, .j44 M T Q R O S
]
private def sp73 : List (OrigSpec) := [
  .j44 M T Q R R S, .j44 M T Q S O Q, .j44 M T Q S O R, .j44 M T Q S R S, .j35 M T Q O R S, .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))))) (.node (.node (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))) (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.node (.leaf sp53) (.leaf sp54)))))) (.node (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.node (.leaf sp62) (.leaf sp63))))) (.node (.node (.node (.leaf sp64) (.leaf sp65)) (.node (.leaf sp66) (.node (.leaf sp67) (.leaf sp68)))) (.node (.node (.leaf sp69) (.leaf sp70)) (.node (.leaf sp71) (.node (.leaf sp72) (.leaf sp73)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E F G,P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k B J F,k E M O,k E G D,k D K L,k E S L,k B J E,k G J S,k A E F,k G F R,k G J O,k E F G,k E K I,k E Q Q,k I A Q,k J F T,k A R F,k E L K,k D I O,k K S I,k A I M,k G E S,k J T K,k J T L,k E Q D,k D M M,k G J K,k I F K,k J F K,k E I B,k D I B,k K L L,k F T Q]), ([P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A Q,k L E F,k E M O,k E A S,k E S L,k A M O,k D S D,k G J S,k G E K,k G J O,k A M M,k E Q Q,k D I F,k J T L,k I G Q,k G A Q,k E L K,k K S I]),
  ([N J O Q,P G I L,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k E M S,k D O Q,k E A S,k D F R,k D K L,k I B B,k D G S,k D M I,k D R M,k E L K,k E R O,k E S L,k A E F,k A L Q,k B Q D,k I A Q,k K Q F,k B Q E,k A R F,k B T D,k A D R,k A G J,k D I O,k D R D,k A B R,k A F A,k A I M,k B O D,k J E B,k D I F,k I G Q,k F D E,k F I T,k G M G,k D D O,k D E B,k K R L,k L B E,k F F Q,k I A O,k G T I,k E D Q,k K F R]), ([N Q R S,P E G M,P G I L,P I L O,N L M Q],[k A A K,k A A Q,k E S T,k E T D,k G F O,k K B A,k D I F,k G B G]),
  ([P L O Q,N J M Q,P D F M,N E F G,P I L O,P G I L,P R S T,P A D M,P E G M,P F G M,P A G M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k G F O,k K A Q,k K B A,k L E I,k K L Q,k E M Q,k E M S,k B E I,k E A S,k J T I,k D F R,k D K L,k D I F,k B A A,k F M L,k B M K,k B S A,k B E G,k G B G,k G B I,k I K Q,k A T T,k D S I,k E R K,k K Q D,k K R F,k L A L,k A D A,k F J F,k J A M,k B F S,k K F R,k B F R,k E D Q,k D S S,k G B O,k D D O,k F A A,k F B M,k D J B,k G D F,k I R R,k E M A,k K Q K]), ([P G M Q,N K O R,N J M Q,P K O Q,P D F M,N E F G,P G I L,P Q R S,P R S T,P A D M,N K M Q,P E G M,P F G M,P A G M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B F E,k L E I,k J G A,k A D M,k F M L,k E M S,k A M O,k B E I,k E A S,k D F R,k D K L,k A T T,k A D K,k A M M,k B E G,k A B T,k D I F,k D S I,k F J F,k G B I,k J A M,k K R F,k L A L,k B F S,k K F R,k B F R,k E D Q,k D S S,k I A O,k D D O,k F A A,k F B M,k D J B,k G D F,k I R R,k E M A,k K Q K]),
  ([P D F G,P F G O,P B D M,P A B D,N O Q T,P R S T,N G M Q,N E F G,N J O R,N D J O],[k I R R,k D S S,k K K F,k K K G,k F D I,k I M T]), ([N M Q R,P K O Q,P D F M,P F J M,P B D M,P R S T,N E F G,P I L O,N J M T,P G I L,N J M Q,P A D M,P E G M,P F G M,P A G M,P Q S T],[k A A B,k A A G,k A A J,k A A K,k A A L,k L E I,k E R K,k L E K,k D S B,k J T I,k D K L,k B O B,k K Q D,k K S A,k B M K,k L D L,k L E L,k K A T,k K D K,k E Q E,k E D M,k K S J,k I A O,k J E M,k D D O,k F B M,k L E M,k D J B,k E T M,k F A A,k D O D,k J M D]),
  ([P K O Q,P F J M,P R S T,N E F G,P I L O,P G I L,P D F M,P B D M,N J M T,N J M Q,P A D M,P E G M,P F G M,P A G M,P Q S T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k A B Q,k L E K,k L E O,k A M O,k E A S,k J T I,k D K L,k E T D,k A M M,k K S A,k F J B,k F M D,k F O E,k K S K,k D I F,k L D L,k J M D,k I M K,k D O D,k K B O,k E D M,k I A O,k J E M,k D D O,k E T M,k G O Q,k D J B,k I L K,k I S G,k K K G,k D S S]), ([P D F G,N L R S,N G M O,P G I L,P B D M,P Q R S,P R S T,P G K O,P F G K],[k A A B,k A A J,k A A K,k A A L,k L E I,k I G O,k A S S,k D F R,k D K L,k G D A,k G M F,k F B M,k F F Q,k D D O,k G T M,k I A O,k K B L,k E D M]),
  ([N A B D,N J M Q,P G I L,P R S T,N K M Q,P E G M,P Q R S,P A D M,N J Q R,N L R S,N A D E],[k A A A,k A A B,k A A J,k A A K,k A A L,k A B M,k E M S,k D G R,k D O Q,k E A S,k D D M,k D D O,k I B B,k A I G,k I A O,k D E B,k E D M,k K B O,k G M D,k G T A,k F R F,k F T I,k J A M,k K D K,k F Q Q,k K R F,k L A L,k K F R,k E D Q]), ([P I L O,N E F G,P G I L,P R S T,P Q S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k L E I,k L E G,k J T L,k E M R,k A M O,k B E I,k D G R,k D L S,k D O Q,k D S G,k E A S,k J T I,k D F R,k D K L,k E R J,k A M M,k B E G,k J T J,k A D J,k A G A,k A T D,k A Q G,k B O B,k A E F,k D I F,k D S I,k B O T,k A D I,k A F T,k A T B,k I A Q,k F F S,k G A L,k G A Q,k G B F,k I B S,k A B R,k A F A,k A R F,k B M K,k B O R,k L E Q,k D F F,k L E J,k E E G,k E L T,k L A B,k K S K,k L E R,k L E S,k D J B,k F A O,k F B M,k E T M,k F A A,k F A E,k D J R,k I G L,k D O D,k I E B,k J S Q,k J S L,k L B F,k D R F,k E B F,k J O B,k I O T,k F O E,k G O M]),
  ([N E I L,N G J Q,P R S T,P G I L,P Q R S,N J M Q,N L R S],[k A A B,k A A J,k A A K,k A O S,k D A L,k E D M,k E A S,k D I I,k E D L,k K B O,k K A E,k K S K,k G A Q]), ([P I L R,N G J Q,P R S T,P G I L,N J M Q,P Q R S,N I Q R],[k A A B,k A A J,k A A K,k K B O,k B L Q,k E A S,k G F Q,k K S K,k K A E,k J I E,k G A Q,k D I F]),
  ([P J Q R,N J M Q,P R S T,N D F K,P J K M,P A D F,P Q R S,P A B D,N B F G,P L O Q,P D E G],[k A A A,k A A B,k A A J,k A A L,k G I Q,k K S K,k E M O,k E M Q,k D O Q,k E A S,k D K L,k I A M,k J L R,k G K A,k G A Q,k F B L,k D J G,k E B K,k K A J,k I K A,k D L M,k D J T,k J L B,k G K L,k E T M,k D O D,k B B A,k F L Q,k D O G,k L D F]), ([P J M T,N J M Q,P R S T,P J K M,P A D F,P Q R S,P A B D,N B F G,P L O Q,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E M Q,k B E I,k D O Q,k E A S,k D K L,k I A M,k G K A,k B E G,k G A Q,k F B L,k E B K,k D L L,k E L F,k K A J,k I K A,k F G B,k F O E,k D L M,k D J T,k D J B,k J L B,k G K L,k E T M,k D O D,k F L Q,k G O S,k L D F,k D R D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N G J M,N J Q R,P G L R,P A B D,P B D F,P G L Q,N J M Q,P Q R S,P R S T,N B F G,N J M T,P L O Q],[k A A B,k A A L,k A A O,k D O R,k E L F,k K A J,k D K L,k K J R,k F O E,k D L M,k L D F,k G O Q,k J L B,k D R D,k I S Q,k E T M,k D J T,k D O D,k G K L,k G O S]), ([N J M Q,P G L R,P D E G,P B D F,P A B D,P Q R S,P R S T,N I L O,P F G K,P F G M,P A D F],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k A A T,k E M O,k E M Q,k D O Q,k E A S,k A T J,k E Q Q,k E S L,k F E B,k G K A,k E T T,k B S A,k G G D,k B I O,k D Q Q,k L F D,k L F E,k L F F,k A T B,k F A O,k I B S,k E T M,k A E Q,k F A A,k F A E,k D O D,k J L T,k J S K,k J S Q,k J M D,k D R A,k L D E,k E Q R,k K T L,k F D F,k F O E,k I M K,k G O M,k K D A,k I Q A,k D J T]),
  ([P K M Q,P F J M,P K O S,N I L O,P R S T,N G J M,P G L O,P F G K,P A B D,P B D F,P Q R S,P M O R,P E K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k E T K,k E M O,k E A S,k A D T,k G G G,k J L K,k G T R,k L E B,k G I Q,k A M M,k E Q R,k D I F,k K B K,k K D A,k G I M,k I K D,k F A F,k F A I,k J O K,k J S T,k L A A,k L A R,k E Q T]), ([P F J M,P K O R,N I L O,P K O S,P R S T,N G J M,P G L O,P F G K,P A B D,P B D F,P Q R S,P M O R,P E K M,P J M Q,P Q S T],[k A A A,k A A B,k L F I,k G I J,k G I L,k E M O,k K T T,k K T L,k E Q R]),
  ([N G K O,P G L O,P R S T,P F G K,P A B D,P B D F,N J M O,N G J M,N I L O,P Q R S,P E K M,P J M Q,P Q S T,N E G K],[k A A O,k B G A,k E L D,k G J R,k E B A,k E B B,k L F J,k D O E,k E T O,k E T S,k J L K,k J R T,k K T L,k L D E,k E Q R]), ([P G K O,P J M Q,P A B D,P A D F,P K O Q,N J M O,P F G K,N G J O],[k A A B,k A A J,k A A L,k A A S,k J K E,k B E K,k B E I,k D O Q,k D K L,k F E D,k B E G,k F B I,k D L R,k I G G,k F L R,k D J R,k G K L]),
  ([P G L R,P D G M,P F G K,P A B D,P B D F,P Q R S,P R S T,P E K M,N J M O,N I L O,P Q S T,P A D F,N G J O,P D E G,P F G M],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k A A T,k L F G,k E M O,k E M Q,k B E I,k E A S,k D K L,k I A M,k E Q Q,k F E B,k G J R,k B E G,k G A L,k F B I,k B S A,k A Q L,k B E J,k I D J,k L F L,k D I O,k B M J,k L F K,k G J M,k B I L,k D L M,k E B J,k E B D,k K T L,k J O A,k B G K,k I K E,k F A A,k F B E,k F A F,k F A I,k D J T,k J O K,k I O O,k L A A,k J T B]), ([P E G M,P A D F,N J M O,P R S T,P Q S T,P Q R S,P A B D,P D E G,P B D F,P F G K,N I L O,N G J O,P F G M],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k A A S,k A I I,k E M R,k B E I,k I A M,k I B Q,k A Q M,k E Q Q,k F E B,k A I G,k B E G,k L F M,k A Q L,k E B L,k D I O,k L D D,k B O A,k J R T,k J S R,k B M T,k E T S,k F A I,k L F E,k D O E,k I K E,k G I L,k K T S]),
  ([N G L O,N D J M,N E G L,P R S T,P F G K,P A B D,P B D F,P Q R S,N J M O,N M Q R],[k A A A,k A A B,k A A J,k A A L,k A A O,k E B G,k E B I,k E B J,k D R J,k E M O,k E M R,k D O Q,k G G D,k G F T,k K T L,k D Q Q,k J L K,k E T O,k D O D,k D O E,k F L L,k G K L,k D J R,k D J T,k I K F,k F A F,k F A I,k J O K,k J S R,k L A A,k L D D,k G I M,k E B L,k I R M]), ([P J M Q,N G J M,P Q R S,P R S T,P D E G,P F G K,N J M O,N I L O,P A B D,P B D F,P M O R,P Q S T,N E G K,P A D F,N G J O],[k A A A,k A A B,k A A L,k A A O,k A A Q,k G J R,k E A T,k E M O,k E M Q,k D K L,k I A M,k E Q Q,k J T M,k F B I,k B S A,k D G F,k L F Q,k L F L,k L F K,k E E E,k G G G,k J L K,k L E B,k E T O,k G I Q,k E Q R,k D O E,k K B K,k K D A,k G I M,k G M M,k E E F,k F M F,k J O K]),
  ([N D F G,P Q R S,P D E G,P A B D,P R S T,N I L O,P F G K,P F G M,N J M O,P Q S T,N G J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k B E T,k E M R,k D F G,k D J B,k E A S,k I A M,k E Q Q,k E R J,k A A S,k L F O,k G G D,k F E B,k A Q G,k A Q O,k E B M,k D Q Q,k L F R,k L F E,k L F G,k K J R,k E B L,k L D D]), ([P M Q R,N K Q S,N I L O,N E F G,N J Q R,P G O Q,P D F G,P B E G,P Q R S,P R S T],[k A A B,k A A J,k A A L,k G E L,k B E I,k D S G,k I A S,k I M T,k B E G,k I M R,k D S K,k D S O,k D S I,k K D A,k I M S,k E Q R,k K G J]),
  ([P Q R S,P A B D,P R S T,N E F G,P G I L,P Q S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L E T,k E M O,k E M Q,k A M O,k D L A,k B E I,k E A S,k D F R,k D K L,k E Q Q,k G K A,k A M M,k B E G,k F B M,k B S A,k D I F,k D S I,k G A R,k I A M,k A T K,k E B K,k L F S,k B I J,k A J O,k A J S,k G D D,k G D E,k I A S,k I D O,k A K B,k L B S,k L D F,k D S K,k A B S,k A F D,k F B I,k F B L,k G L G,k D T L,k D R D,k B E Q,k K A J,k K S K,k K S D,k A Q G,k A T B,k F D T,k D E L,k L F T,k K Q E,k E Q R,k K S J,k L D E,k B F K,k L E L,k B F J,k L E M,k D S O]), ([N M Q R,P A B D,P F G K,N I L O,N J M O,N G J O,P D E G,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k D B G,k E K Q,k E R K,k E S B,k E S T,k E M M,k E M O,k D O Q,k E A S,k A T K,k E S F,k D B E,k G B E,k G D D,k J L K,k G F S,k G A L,k A T J,k D F G,k D J B,k B E J,k E L I,k L F L,k E T O,k F A A,k E B B,k D O D,k D O E,k D O J,k F L L,k B B Q,k G K L,k D J R,k I K F,k F A F,k F A I,k B B R,k J O K,k J S T,k L A D,k L A R,k E Q T]),
  ([P F J M,P B D F,P A B D,P J M Q,N K M Q,P K O S,N E G K,N I L O,P M Q R,P Q S T],[k A A A,k A A B,k A A J,k E T M,k B M L,k F L T,k G I K,k G I L,k E M O,k B E I,k D O Q,k D O D,k K T R,k B E G,k G K L,k G I E,k E Q T,k D J R,k E B E,k L A O,k L B L,k J T D,k I T B,k F A K]), ([N L O S,N F J T,P M Q R,P A B D,P J M Q,P K O S,N Q R S,P F G K,N F J R,N E G K,N I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k E D I,k E Q T,k E M O,k D F R,k E R F,k I A O,k G G L,k F I I,k D I M,k J F A,k I D O,k J G G,k D I O,k D J B,k J O E,k E E K,k L B L,k F M T,k J S F,k G L J,k I I K])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P J M Q,P A B D,P Q S T,N I L O,P F G K,P R S T,N Q R S,N J M O,P F K M,N G J O,P D E G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k L G B,k E M O,k E M Q,k D F R,k E R F,k E S F,k G G E,k F I I,k I D J,k I D O,k D F G,k D J B,k L F L,k E T T,k E B B,k L G D,k D O E,k J K G,k E T Q,k E T S,k J R T,k L G E,k L D B,k K T R,k L A D,k F O A,k J O E,k G M B,k E B E,k J G G,k G K I,k J S B,k D I M,k D K F,k I A D,k I I G,k E D L]), ([P L O S,P A B D,P F J M,N E F G,N K Q S,P D F M,P R S T,N Q R S,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k E O F,k E M O,k B E I,k L A A,k L A D,k B E G,k G D J,k D S I,k J O J,k J O I,k D O D,k K G G,k E T M,k D S K,k D J B,k I A S]),
  ([P D F G,P B D M,P A B D,P F G Q,P O S T,N K M R,N J M T,N E F G,N K Q S,N Q R S,N D J Q],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k E O F,k B E I,k D K L,k E M J,k B E G,k I L K,k D S I,k D S Q,k I D O,k I L J,k F B J,k E M B,k K K E,k K S B,k K R G,k K K I,k F D K,k J A F]), ([P A B D,N E F G,P R S T,P Q S T,N J M O,P G I L],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L E T,k L G A,k A M O,k D S E,k B E I,k D O Q,k E A S,k D K L,k I B B,k E R F,k E S F,k A M M,k B E G,k J T R,k D I F,k D S I,k G A R,k A T K,k L G B,k A T J,k L G F,k K A F,k A T B,k F A O,k F F S,k G A M,k G A Q,k I B S,k I D I,k A E S,k K S D,k A F D,k B T L,k F D F,k D R F,k I M K,k B M O,k E L O,k L G G,k F B Q,k B L O,k E D I,k E Q T,k B L L,k I A O,k D K J,k D F E,k J G B,k L G I,k D F G,k D J B,k F G I,k E T M,k F A B,k F A E,k D O D,k I I E,k J M D,k J O J,k J S M,k D R B,k L B L]),
  ([P G J M,P K Q R,P G I O,P L O S,P F G K,N E I O,P G I L,P R S T,P F G M,N E I L,P Q S T,P J K R],[k A A A,k A A B,k A A J,k A A K,k A A Q,k A Q B,k E M O,k B E I,k D G R,k E A S,k E D R,k D I K,k A D J,k J T R,k K A B,k G A M,k G A Q,k I B S,k B M O,k K S B,k K S D,k K S F,k L A A,k E D L,k F M M,k G D J,k K E I,k J O I,k L D O,k K G E,k E D T]), ([N Q R S,P F G K,P D E O,P A E F,P B D G,N J M O,P Q S T,P G I O,P L O S,N E I O,P G I L,P R S T,P F G M,N E I L,P J K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E M O,k E D F,k D O Q,k F J M,k E D R,k E F B,k L A D,k A M O,k L E T,k L G J,k B O G,k L G K,k D T D,k F Q E,k K A F,k I A T,k K A O,k D E A,k E S T,k F O J,k G G E,k D F G,k K T R,k F T E,k G I L,k K T B,k G R B,k D O E,k I I R,k F G F,k J O E]),
  ([P M Q R,P J L R,P R S T,P G I L,N E I L,P Q R S,P G I O,P I O Q,P A E G],[k A A B,k A A J,k F O E,k G J R,k E A S,k K A F,k G O R,k F J S,k L F A,k K S G]), ([N E F G,N J M O,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E T,k L G J,k E M O,k A M O,k D F S,k D S E,k B E I,k D O Q,k E A S,k I B B,k D D O,k D D S,k A M M,k B E G,k D E B,k I A O,k D S I,k A R D,k D G G,k E D G,k E D I,k A T K,k E D R,k A D E,k G J T,k J T R,k E D S,k K B B,k K B D,k L G L,k L G M,k K T L,k B M K,k F Q G,k J L K,k F J R,k D F M,k G I Q,k K B G,k K B Q,k F G S,k G M L,k K S T,k F M F,k L A A,k J O K]),
  ([P F G K,P L O S,P R S T,N M Q R,P E F G],[k A A A,k A A B,k A A O,k E M O,k E M R,k G F F,k G F G,k K T L,k L D D,k D A F]), ([P G J Q,P J M R,P Q R S,P R S T,P L O S,P B E G,P E F G,P D E G],[k A A A,k A A B,k A A J,k A A K,k A A O,k E M O,k B E I,k D O Q,k E A S,k E G D,k B E G,k F R T,k G R S,k F T L,k K S T,k F R F,k D D L,k L A A,k F A R,k J A R,k D J R]),
  ([P A B D,N L M Q,N E I L,P R S T,P K M Q,P Q R S,N I L O,P B D G,P D I K,N A J K,N A J Q],[k A A B,k A A J,k A A O,k G K Q,k G M Q,k D O Q,k D K F,k F B A,k K K S,k K L O,k L D J,k I R E,k E D M]), ([P G I O,N E I L,P R S T,P K M Q,P Q R S,N I L O,P E F G,P J K Q,N K M O,P G I L,P L O S,N G J M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A R D,k D L I,k D M L,k E D G,k J F I,k B J F,k E M O,k E D F,k B E I,k E G D,k D F R,k A F Q,k A I A,k B J E,k G J T,k B E G,k B D I,k E D S,k K B G,k L G R,k K A L,k K A O,k K B Q,k D Q F,k E I F,k F I O,k F O D,k I M E,k A D Q,k D J R,k L G S,k D D L,k F T Q,k G T S,k I K L,k K K S,k K L O,k D T D,k L D J,k J M K,k E D M]),
  ([P D E F,N E I L,P Q R S,P R S T,N I L O,P G I L,P E F G,N K M O,P K M Q,N F L O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k E O A,k B J F,k E D F,k E G D,k I A L,k B J E,k F T L,k F T Q,k D G B,k D L E,k B D I,k K A O,k K K S,k K L O,k G K K,k K A L,k L D J,k F E L,k E I F,k E D M,k G Q E,k K B O,k D T D,k F F F,k J M K,k G S Q]), ([N E I L,N I L O,P Q R S,P R S T,P J K Q,P G I L,N K M O,P E F G,P L O S,N G J M,N M Q R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k E D G,k J F G,k B J F,k E M O,k E D F,k D O Q,k I B B,k B J E,k K T L,k B D I,k L G T,k A S M,k D J O,k B A L,k L I A,k D D L,k F A R,k F B A,k K A L,k K A O,k K K S,k D Q F,k L D J,k E D M,k K B O,k F O D,k A D Q,k L G S]),
  ([P I O R,P K M Q,P R S T,P A B D,P E I O,N K M O,P Q R S,P G I O,P L O S,P B E G,P E F G,P D E G,N E J M,N K Q R],[k A A B,k A A J,k A A K,k A A L,k A A O,k J J B,k J J L,k B E I,k D O Q,k D K L,k I A M,k L G R,k B E G,k K B Q,k A Q L,k F B Q,k F O D,k D I O,k I M E,k A J G,k I L D,k D J R,k A J F,k J J I,k F B A,k G M Q,k G M R,k K L O,k D K R,k I R F]), ([P J Q R,N M Q T,P R S T,N B D F,P L O R,P E F G,P D E F,P A B D,P B D G,P Q R S],[k A A B,k A A I,k A A J,k A A L,k F O D,k G E J,k D O Q,k I A L,k G M Q,k I K L,k F B A,k E A A,k K L O,k J M L,k D J I,k I K J,k I R B,k L D J,k E A I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P B D G,N G J Q,P A B D,P R S T,N B D F,N F G O,P L O S,P E F G,P Q R S,N G M O,N I O R,N I L O,P M O R,P K M Q,P D E M,P G M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k F B E,k B J F,k E M R,k E F M,k B E I,k D O Q,k D K L,k F B B,k A I G,k B J E,k B E G,k F B A,k B D I,k K K S,k K A L,k L E B,k D A I,k E J M,k J F B,k D I A,k I A G,k L I E,k E A A,k K B S,k K D A,k E Q A,k A T R,k K L K,k D J I,k I Q J,k E A I,k L D D,k L D J,k K J S,k I L S,k F B S]), ([N G J Q,P K M Q,P R S T,N E G L,P L O S,P A B D,P Q S T,N D J M,N B D F,N F G O,P E F G,P Q R S,N G M O,N I O R,N I L O,P M O R,P D E M,P G M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L I F,k B J F,k E M R,k E F M,k B E I,k D K L,k B J E,k B E G,k B D I,k D J R,k K A L,k F G T,k I M E,k F B Q,k F B R,k F B S,k K B S,k K F M,k K J S,k E Q A,k D F O,k L D D,k K S T,k E B L,k I R M]),
  ([P K M Q,P M O R,N J M O,P R S T,P J K M,P E F G,P D E G,P L O S,P A B D,P Q S T,N D J M,P Q R S,N G M O,N I L O,P E I O,N K M O,N K Q R,P G K Q],[k A A B,k A A J,k A A K,k A A L,k A A O,k A G L,k I F Q,k B G K,k B E I,k E A S,k E G D,k I A M,k G B E,k I G A,k A Q D,k A Q S,k B E G,k E T J,k D I S,k D G F,k D L F,k A I Q,k L I D,k L I G,k F E A,k F K B,k F R J,k K S L,k D E J,k L E B,k J F M,k E J M]), ([P J M Q,P L O S,P R S T,N M Q R,N J M O,P Q S T,P Q R S,P G I L],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k B Q B,k L G O,k B J F,k E M O,k E M R,k B E I,k E G D,k D K L,k L G Q,k B J E,k B E G,k G E O,k G E T,k A E F,k B D I,k B E J,k E L D,k J T L,k J T O,k B E T,k I A Q,k B M J,k A R F,k G J M,k L I B,k D I O,k E G I,k I A O,k A I M,k D D O,k D I M,k J E B,k F B I,k D I F,k I D J,k L I I,k E O R,k K T L,k D A F,k E I T,k L D D,k J D T,k K K K,k D I A,k F T Q]),
  ([P L O S,P Q R S,N M Q R,P R S T,N J M O,P Q S T,P G I L],[k A A A,k A A B,k A A J,k A A K,k A A L,k L G O,k L I J,k E M O,k B E I,k E G D,k D K L,k L G Q,k D R K,k E J R,k E L F,k B E G,k A E F,k A L O,k A T A,k F T J,k D G L,k I A Q,k K Q B,k D I A,k A R F,k B S O,k L A A,k D I O,k D R D,k D B O,k A I M,k B M K,k D B L,k J E A,k K T L,k F L K,k E I T,k K J L]), ([P K M T,N J M T],[k A A J,k A A O,k B M T,k K J Q]),
  ([P G J M,N K M Q,P E F G,P R S T,P G I L,P Q R S,N M Q R],[k A A A,k A A B,k A A J,k A A K,k A A L,k E M R,k E M S,k D L S,k E A S,k E G D,k D K L,k A Q G,k F T J,k G E O,k G E Q,k G E S,k A E F,k D I A,k B Q R,k L I L,k I A Q,k L D D,k A R F,k D I O,k A I M,k J E A,k J E B,k E J F,k D I F,k K B O,k K D K,k G R R,k G B I,k G B S,k K R F,k L A L,k J J Q,k E J I,k K F R]), ([N K M Q,P Q R S,P R S T,P E F G,N M Q R,P G I L,N J M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k E K A,k E O R,k L I M,k B J F,k E M O,k E A S,k E G D,k A L M,k D F R,k D K L,k E L D,k E L F,k J T L,k B J E,k J T M,k K T L,k A M Q,k A E F,k E Q Q,k B D I,k D R I,k E D G,k E I T,k E Q R,k A B L,k G F L,k I A O,k B A G,k L E B,k B A O,k D D O,k F I K,k F K Q,k J E I,k J E J,k D M Q,k D I A,k E T J,k F T Q,k I D G,k D J G,k K K K,k I G D,k L D E,k D T O]),
  ([P Q R S,N M Q R,P G I L,N J M O,P R S T,P Q S T],[k A A B,k A A J,k A A K,k A A L,k A A O,k L G O,k L I K,k B E I,k E G D,k D K L,k L I O,k B E G,k A E F,k G F F,k J T S,k I A Q,k A T I,k D G L,k B M K,k A R F,k E G M,k F K T,k D I O,k E L D,k J T L,k A I M,k E D I,k E J A,k I A O,k J E A,k D D O,k D I A,k F T L,k F T Q,k I A L,k K K S,k K L O,k E A D,k L E B,k E Q R,k J M L,k K D A,k I K L,k F B Q]), ([P D E F,N M Q R,P M O S,N I L O,N Q R S,N K M O,P G I L,P Q S T,P E F G],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k E M F,k E S B,k E S T,k A G M,k B E I,k E G D,k A L M,k D K L,k I A L,k B G J,k A G L,k B E G,k F T L,k F T Q,k I B F,k E A A,k E L O,k K A O,k K L B,k A T G,k E D F,k I A O,k D D O,k E T J,k F B Q,k D J G,k I L S,k I L Q,k D J I,k D T M,k I K M,k E K F,k J Q B,k K L A,k E Q T,k L D Q]),
  ([N M Q R,N J M O,P Q S T,P G I L,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k L G O,k L I Q,k E M O,k B E I,k E A S,k E G D,k D F R,k D K L,k D B G,k E R K,k E S B,k E S T,k B E G,k A E F,k D B E,k G E O,k A B L,k B E J,k E L E,k E L I,k J T L,k J T O,k F K M,k B M M,k L I R,k J E B,k D I A,k D I F,k J E A,k G B E,k E I R,k E J A,k D G F,k K A O,k L A D,k F K A,k B O G]), ([P K M Q,P E F G,P M Q R],[k A A B,k A A J,k A A K,k A A O,k B E I,k D O Q,k E G D,k G D S,k K E B,k B E G,k F T M,k D J R,k D D L,k F A S]),
  ([P J M Q,P M Q S,P E F O,P F O Q,P Q S T,P D E M,P A B D,P K Q R,P D E G,P M Q R],[k A A B,k A A J,k A A L,k A A O,k F O A,k G E I,k K T B,k B E I,k D O Q,k D K L,k I D J,k B E G,k F D A,k J G F,k I T R,k D J R,k F B A,k G L K,k K L J,k A I G,k J G I]), ([N I L O,N Q R S,P R S T,P G I L,N F I L,P Q S T,P E F O,P M Q R,P A B D,N K M Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k B A M,k D L O,k E J A,k E J B,k E I E,k E M O,k B E I,k D O Q,k D K L,k I B B,k E K R,k G Q D,k K T R,k L A D,k L A K,k B E G,k J G R,k I A Q,k D B I,k A R F,k J G O,k D I O,k A I M,k A J D,k J E B,k J G L,k D I F,k B O I,k L J A,k J G Q,k A I Q,k A F D,k F B J,k F B L,k F D L,k B M O,k K S D,k K S F,k L I L,k L A A,k E J E,k L B T,k A M J,k K A E,k E J O,k F A O,k D J O,k D J R,k K G E,k J A K]),
  ([N Q R S,N F I L,N J M O,P R S T,P G I L,P Q S T,P E F O,P A B D],[k A A B,k A A I,k A A J,k L G O,k L I S,k E I R,k E A S,k L I T,k G J A,k L J B,k J T L,k L E J,k A Q G]), ([N D E F,N J M O,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k L I S,k E M Q,k E M R,k E A S,k A D T,k D D L,k D I A,k D I E,k D K L,k D J B,k A E F,k I A S,k I A Q,k A R F,k D I O,k A I M,k J E A,k J E B,k L J D,k D I F,k G E L,k G J R,k G K A,k I M K,k E G O,k E J D,k B E B,k K A E,k G J E,k G A Q,k L F B,k L I L,k E J F,k L D D])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P Q R S,P F L R,P A B D,P R S T,P F L Q,N B D F,N F G O,N G J M,P L O Q,P M Q R],[k A A B,k A A L,k F O E,k G J R,k D K L,k K A J,k G O Q,k A T R,k D J I,k I J R,k I S K,k F B L,k K S K]), ([N J M Q,N L Q S,N F G O,N B D F,N G J M,P I O Q,P G I L],[k A A B,k A A L,k K A F,k K A E,k A S M,k E J E,k D J E,k I A T]),
  ([P F I O,N F K O,N G J R,P D F K,N I L O,N K M Q,P A B D,P M Q R,N G J T,P Q S T,P D E F,N D J M,P I O Q,N F G M,N F G K],[k A A A,k A A B,k A A L,k J L F,k J K Q,k J K K,k E M O,k D K L,k I D G,k K L I,k K L J,k K L B,k D T Q,k K T R,k D T S,k E Q T,k L A O,k L B L,k K K A,k I T O,k F D A]), ([N K M T,P A B D,P Q S T,N I L O,P M Q R,P D E F,P E F G,P G I L,P K O Q,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A Q,k A G M,k L I T,k L E I,k E M O,k E M Q,k E M R,k B E I,k E G D,k A L M,k D K L,k G T T,k I A L,k I B B,k E Q Q,k A G L,k L D B,k L D D,k B E G,k F T J,k F T L,k F T M,k F T Q,k I B F,k F B M,k E T J,k E A G,k E A I,k A T G,k I G K,k D J G,k L J F,k E L O,k E R F,k F B Q,k L J G,k I L R,k A L T,k I D E,k L J I,k B A L,k D J E,k D J I,k D L E,k E A D,k I A T,k K T R,k D T D,k F O A,k K L J,k G Q A,k I J F,k G L K]),
  ([P A B D,P M Q R,P R S T,N I L O,P D E F,P Q S T,P E F G,P G I L,P K O Q],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k A G M,k L I T,k L J J,k B J F,k E M Q,k E G D,k D K L,k I A L,k E Q Q,k A G L,k B S F,k B G S,k L I L,k B J E,k F T Q,k E T J,k B G R,k F B L,k B D I,k G A A,k K K K,k E I F,k E O S,k I A A,k K L J,k D T D,k J K S,k I A T,k D J I,k D J E,k J K Q,k E R F,k G J R,k G K A,k I J R,k E A F]), ([N J M Q,P D E O,N G J T,P Q S T,P R S T,N E I L,N G J M,P I O Q,P G I L],[k A A A,k A A B,k A A L,k A A O,k A A Q,k K A F,k K A E,k E M Q,k E M S,k I B B,k E D K,k E D L,k D F L,k G K A,k B S D,k L D B,k E F B,k K L B,k F I A,k I I R]),
  ([N J M O,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k L G O,k L I S,k L J E,k B J F,k E M M,k E M O,k E G D,k D F R,k I B B,k L I T,k I A L,k B J E,k B F T,k F T J,k F T M,k F T Q,k D Q R,k B D I,k J T L,k J T K,k E Q Q,k E Q D,k L J K,k D D O,k D D S,k D E B,k I A O,k A R D,k E D I,k E D R,k K T R,k L J L,k K L J,k F I I,k F O A,k F T E,k G J R,k I D E,k A D O,k G R B,k G R D,k E F B,k L A D,k J K S,k I I R,k I I T,k K D Q,k D G B,k K L B,k K L E,k E I O,k E D L,k G K R,k J K O,k D T D]), ([N A B D,N I L O,P Q S T,N D J M,P D E G,P J K M,P J M Q,N Q R S,N K M Q,N D G I],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k D E B,k D O K,k B J F,k B M F,k E M O,k B E I,k E A S,k E G D,k A A R,k D D L,k D D O,k D D S,k I D J,k E F B,k B J E,k B F T,k B E G,k I A L,k I A O,k B D I,k D G F,k D E K,k E D I,k K T R,k L A D,k F T E,k G I L,k K T B,k A G I,k G R B,k G R D,k B A S,k F K E,k I I R,k I I T,k D T L,k K D Q,k F R Q,k J O E,k D S I,k F R M,k G R F,k K L B,k K L E,k K L J,k E I O,k E D L,k G Q E,k J K O,k D T D]),
  ([N F I L,N K M Q,P Q S T,P G I L,N Q R S,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k E S B,k L E I,k L J M,k E O B,k E A S,k D F R,k D K L,k I B B,k E S F,k E S L,k E T D,k D A Q,k B Q A,k B M I,k A E E,k F I F,k B Q I,k F S E,k B Q Q,k J E B,k D I F,k G A S,k K A Q,k D T D,k L J O,k A M L,k L J B,k L J K,k D I E]), ([P M Q S,P F G K,P Q S T,P I O Q,N I L O,P B D F,P A B D,P D E M,P J K M,P J M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k F O A,k G I L,k B M E,k E M Q,k A D O,k G L J,k G M B,k B A S,k B B E,k G K O,k A G T,k G K I,k D O D,k B A O,k D K F,k E T S,k J R T,k J S G,k L D B,k I I M,k J G D,k E D L,k D I M,k I A D]),
  ([P D F J,P M Q R,N E G K,P A B D,P J M Q,P F G K,N Q R S,N L O S,N I L O,P B D F],[k A A Q,k E T O,k E T Q,k E T S,k E S F,k L G E,k J L L,k E B B]), ([N K M Q,N Q R S,P Q S T,P R S T,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k E S B,k L E I,k L J M,k L J Q,k E O B,k E M O,k B E I,k D O Q,k E A S,k D F R,k D K L,k I B B,k E R F,k E S F,k E S L,k E T D,k D A Q,k B O Q,k B Q A,k B M I,k B E G,k A E E,k B S F,k F I F,k B Q I,k F S E,k F S F,k B Q Q,k J E A,k J E B,k A R F,k D I A,k D I F,k D I O,k G A S,k I D J,k K A Q,k L J O,k F B Q,k L J K,k I L E,k D S I,k A R R,k I D O,k D I S,k D J B,k L J R,k K T R,k E Q T,k L J S,k A K D,k D O D,k F L R,k G I B,k G K L,k E B B,k D J R,k I K G]),
  ([N D F J,P A B D,P K M Q,P J M O,P M O R],[k A A B,k A A J,k A A L,k A A O,k D O D,k B E I,k D G R,k D O Q,k D K L,k B E G,k F M I,k A E M,k B E J,k B A S,k F L L,k J O O,k G K L,k F A F,k D J R,k I K F]), ([P B D F,P A B D,P K M Q,P D F J],[k A A B,k A A J,k A A O,k E T O,k B E I,k E G D,k J L K,k B E G,k E T J,k D M Q]),
  ([N J Q R,N I L O,P L M Q,P E F G,N Q R S,P J M O],[k A A B,k A A I,k A A J,k A A K,k E L O,k K Q R,k B O Q,k E G D,k E Q O,k K Q Q,k F T L,k E J A,k D I A,k G F K]), ([N I L O,N M Q R,N Q R S,P G I L,P Q S T,P E F G,P J M O],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k E S B,k E S T,k E G D,k D K L,k E S L,k L K D,k G E M,k A E E,k G F A,k B E J,k K A O,k K A S,k F S D,k E I R,k E Q O,k J E A,k L I R,k D I A])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N Q R T,N F I L,P G I L,N G J O,N K Q R,N J Q R,P O S T],[k A A A,k A A B,k K R O,k E M S,k K F F,k L B K,k E J I]), ([P E F G,N Q R S,P G I L,N G J O,P K M Q,P J M O,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k L I T,k B F A,k L E F,k E M S,k B E I,k D O Q,k E A S,k E G D,k G F F,k E T D,k E S T,k L K E,k B E J,k D B S,k B E G,k B L G,k G F O,k J T I,k K A Q,k E L L,k E S Q,k D L L,k D I F,k A Q J,k F T L,k G F A,k G F D,k B O E,k G R T,k G B E,k D D L,k D I A,k K Q G,k K Q M,k K Q R,k K S R,k B O G,k D G F,k F A R,k G F K,k E B B,k E S A,k D J R,k L K F,k F D O,k F K L,k J A S,k K G S,k L B G,k E J I]),
  ([N F I L,N K M O,P J M O,N Q R S,P G I L,N G J O,P L M Q,N E F I],[k A A B,k A A J,k A A K,k D T B,k D T F,k J D S,k E A S,k K A O,k K F F,k K G S,k D I F,k A Q J,k G A S,k G B K,k K Q R,k K R O,k E S A]), ([P A B D,P K M Q,P B D F,P J M O,P M O R],[k L K B,k L K A]),
  ([N Q R T,N E I L,P G I L,N G J O,N K Q R,N J Q R,P O S T],[k A A A,k A A B,k K R O,k E M S,k K F F,k L B K,k E D Q]), ([N Q R S,P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E G,k L E I,k L J M,k L J T,k E M S,k B E I,k D G R,k D O Q,k E A S,k D K L,k I B B,k E S L,k D B S,k B E G,k A E E,k F M G,k E S Q,k F S G,k B E J,k B Q I,k A R J,k B M I,k B M M,k J E B,k D I F,k G A R,k L K G,k A M L,k D S I,k F S J,k G D D,k G G D,k G G E,k D E Q,k D J B,k E S T,k L K J,k L K I,k D D O,k D E B,k I A O,k F Q G,k E D F,k D F M,k K A O,k F G Q,k F G S,k G S A,k B O G,k K Q M,k K Q R,k K S R,k D O T,k E S A,k L K K,k F E I,k J O L,k J Q F,k L B G,k E D Q]),
  ([P G J Q,P L S T,P G I L,P J M O,N E I L,P R S T,P Q R S,P O S T,P D E F],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A O S,k L E I,k E M R,k E M S,k E D F,k B E I,k E A S,k E G D,k D F R,k E S L,k D I I,k J T G,k B E G,k F T L,k F I F,k G A R,k G B A,k I K D,k B M I,k D S I,k I D J,k K S S,k G D K,k K S M,k G G D,k E B B,k K T Q,k J O L,k E D M,k L B G,k K B L,k K S R,k K T A,k E R S]), ([N M O R,N I K O,P D E I,N D J M,N K M R,N K M O],[k B S L,k E O O,k E B T,k I D K]),
  ([N I L S,P O S T,P D E F,P G I L,P Q R S,N J Q R,P J M O,P D E I,P B E F,P R S T,N O Q S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k L E I,k B J F,k E M O,k E M Q,k E M R,k E S M,k B E I,k D G R,k D F R,k I A O,k B Q A,k B J E,k G K A,k B E G,k F M G,k F I F,k E D F,k E D Q,k G J R,k B D I,k E D K,k L K M,k J T Q,k K A O,k K A S,k K B O,k K B S,k E D M,k L A B,k L D J,k K A M,k L K O,k G J Q,k D A G,k B L M,k D A I,k L I B,k K T L,k D S I,k G G G]), ([N G J Q,N K M O,P J K Q,P R S T,P Q R S,P G I L,N E I L,N J Q R,N G J M,N M Q R,N O R S,N G J S,P I L S],[k A A G,k K B O,k B L R,k B L S,k B M B,k D A G,k B M D,k K I I,k K B Q,k L I B,k D S E]),
  ([P M O R,P I L S,P G I L,P Q R S,P R S T,P J M O,P O S T,P D E F,N E I L,N J Q R],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k L E I,k B Q I,k G J Q,k A O S,k E D F,k B E I,k D G R,k E A S,k E G D,k D F R,k B Q A,k B Q Q,k D I I,k J T G,k B E G,k F M I,k F I G,k G A R,k B M J,k K Q G,k I D J,k K F F,k D G F,k B R O,k B R M,k F K F,k L K R,k F K B,k F T L,k G M M,k K S S,k D S I,k F M F,k K G M,k A T K,k J O M]), ([P G J Q,P O R S,P G I L,P R S T,N E I L,P J M O,P Q R S,P O S T,P D E F],[k A A B,k A A J,k A A K,k L E I,k A O S,k L K M,k E A S,k D I I,k D A M,k G A R,k G B A,k E D O,k K T A,k K B L]),
  ([P O S T,P D E I,N O Q S,P G I L,N J Q R,P R S T,P J M O,P Q R S,P D E F,P B E F],[k A A A,k A A B,k A A I,k A A L,k A A O,k L K Q,k B J F,k E M R,k E S M,k D F R,k I A O,k B J E,k F I F,k L K S,k B D I,k E S Q,k L K T,k K A S,k K B O,k K B S,k B L S,k L K O,k L A B,k K A M]), ([N G J Q,N E I L,P R S T,P Q R S,P G I L,P J K Q,N G J M,N M Q R,N O Q T,N O S T,N J Q R],[k A A A,k A A B,k A A I,k A A O,k D D D,k K B O,k E M O,k E M R,k E D F,k E S O,k D D E,k E D M,k K B R,k K A O,k K A S,k D A G,k L D L,k L D M,k L D J,k K A Q,k K T L,k L I B,k G G G,k D S I]),
  ([N A B D,N J Q R,P R S T,P G I L,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L E G,k L J M,k L K L,k E M O,k B E I,k E A S,k E G D,k A A R,k D D L,k D D M,k D D O,k D D R,k D F R,k I B B,k E S L,k B Q A,k B E G,k I A L,k G A K,k G A R,k I A O,k D E B,k F I F,k G J R,k D E K,k B E J,k I D J,k L L A,k B M J,k D G F,k D D A,k D D D,k L L B,k E L M,k E S R,k F K B,k F R J,k G M I,k G M M,k B Q F,k D S I,k F F Q,k F M F,k K S T,k A T K,k J O K,k J O M,k L A A,k D A K,k E E T,k D A J,k I F B,k E D Q,k G T K,k K G R]), ([N O S T,N E I L,P G J Q,P G I L,N B Q R,P A B D,N K M R,P R S T,P J M O,N F Q R,N D Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A O S,k D D D,k E M O,k E S S,k B E I,k D L S,k D O Q,k E A S,k E G D,k D I I,k E S R,k J D Q,k B E G,k G T Q,k F A R,k A T F,k G B A,k B Q I,k J O O,k I D J,k K Q R,k D J R,k A T E,k K S T,k D L F,k A M K,k A L D,k I B M,k L A A,k F E A,k J A T,k E T O,k D A K,k E K L,k D J B,k D A J,k I D O,k E D Q,k D S I,k K G R,k F R J,k G T O,k D E K,k J F D])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N E I L,N D Q R,P G I L,P J M O,P R S T,P G J Q,N B Q R,P A B D,N F Q R,N D Q S],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A O S,k L E I,k E M R,k E M S,k E D F,k B E I,k D O Q,k E A S,k D K L,k E S L,k D I I,k J T G,k B E G,k F A R,k F B G,k G A R,k G B A,k B M I,k D J R,k I D J,k A L D,k G D R,k J A R,k L L E,k K S M,k K S S,k E B B,k K T Q,k J A S,k E D M,k K B L,k K T A,k E R S,k J A T,k K S R,k K G M,k L B G,k E D Q]), ([P M O R,N M O S,P A B D,P G J Q,P G I L,N K O R,N D Q R,P J M O,N F Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k D B A,k B S K,k J B A,k J O O,k B J F,k E M S,k B E I,k D O Q,k E A S,k E G D,k D K L,k D A R,k D Q S,k D R T,k E Q A,k B J E,k B E G,k A K R,k F A R,k A T F,k A E E,k B A S,k B D I,k A K Q,k D J R,k A T E,k F S G,k D O D,k F B S,k A L A,k J E K,k E T O,k K S R,k J A T,k D I F,k D J B,k L B G,k K G M,k F F T,k I D J,k I D O,k E J I,k D S I,k J D T,k F T L,k D F A]),
  ([P O S T,P G J Q,P A B D,P J M O,P R S T,N K M S,P G I L,N D Q R,N F Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k E O D,k E M R,k B E I,k D G R,k D L S,k D O Q,k E A S,k E G D,k D F R,k D K L,k E S L,k B M I,k B E G,k A D L,k A G D,k A K R,k F A R,k A T F,k A B D,k A E F,k F B G,k F B M,k A D K,k A G B,k A K Q,k D J R,k A T E,k I D L,k A B I,k A F E,k F B S,k G D R,k J E B,k K S M,k K S Q,k K S S,k D I F,k D D B,k K T Q,k I D J,k I K D,k F D Q,k L K L,k D L F,k E B B,k F F Q,k F E A,k A L G,k J A S,k L L F,k A I J,k L L G,k A I S,k E R S,k K T A,k I S A,k J J D,k E B F,k E J F,k B T A,k L A J,k J D T,k K S T,k B Q L,k D E J,k B R E,k F R J,k L A Q,k D S I,k G D D,k D J B,k E T O,k F A I,k D O F,k J S S]), ([P G J Q,P A B D,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L J M,k L K L,k E M O,k B E I,k D G R,k D L S,k D O Q,k E A S,k E G D,k D F R,k D K L,k E S L,k B E G,k A D L,k A G D,k A K R,k F A R,k A T F,k A B D,k A E E,k F B G,k F B M,k F M G,k A D K,k A G B,k A K Q,k D J R,k A T E,k F S G,k B E J,k A B I,k A B T,k A F E,k F B S,k G M K,k A L D,k G D R,k A R J,k F F Q,k F J F,k F D Q,k F M F,k J E B,k J A R,k J D K,k L L F,k D I F,k L L I,k I D J,k D D D,k E S A,k D L F,k D R Q,k E R T,k J D M,k F E A,k B Q F,k J O O,k K S T,k I B M,k L A A,k E T O,k D A K,k E Q T,k D J B,k D A J,k J F E,k I D O,k G T O,k D S I,k K G R,k F R J,k E J I,k D E J,k J D T]),
  ([N J Q T,P M O R,P A B D,P Q R S,P R S T,P J M O,N J Q R,P D E G,N M Q R,N G J Q,N I L R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k B Q I,k G J Q,k D A O,k D O S,k K D B,k E M O,k E M R,k D F R,k D K L,k I A M,k K B S,k K J S,k K S T,k K B R,k F I F,k B M Q,k L D D,k L A A,k I D J,k K S O,k E D M,k E J F,k E B J,k E B F,k J D T,k K D A,k D I A,k E Q R,k J F E,k J K D,k I D E,k D S I,k I D O,k J M Q,k D J B,k E T O,k I B J,k F L S,k J O O,k G K L,k F M F,k D J R,k G M K,k I S O]), ([N E F G,P J Q T,P A B D,P J M O,N J Q R,N E G K,N O R S,N G J Q,N I L R,N M Q R,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k D O S,k D A O,k K D B,k E M O,k E M R,k D I G,k D F R,k D K L,k K B R,k F I F,k F B S,k D S I,k I D O,k D J B,k L K J,k K T L,k D A I,k E Q R,k D A G,k E D M,k J E T,k J F E,k K B T,k B T J,k B T I,k E B F,k I S O,k J M Q,k D J R,k E T O,k G K L,k I B J,k F L S]),
  ([N L R S,N F J Q,N J Q R,N B D F,N O R S,N D J Q,N G M O,N D J M,P E F G,N I L R],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D K Q,k E J F,k D J B,k D O Q,k E G D,k A E F,k I S M,k I D M,k B F L,k B E J,k I D L,k J E A,k D I A,k I A L,k I D E,k I K L,k E A I,k J K D,k I S K,k E Q R,k D J I,k J M L]), ([P M O R,N J Q R,P R S T,P Q S T,P G I L],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E G,k L E I,k L J M,k L K L,k L L D,k E M O,k E M R,k B E I,k D G R,k E A S,k E G D,k D F R,k D K L,k D A R,k B Q A,k G J Q,k L L J,k B E G,k F M I,k F I G,k A E F,k G J R,k B F M,k K A S,k K B O,k K B S,k K D B,k B E J,k I A Q,k B F L,k B S O,k B M J,k I D L,k A R F,k J E B,k D I O,k D I F,k I A M,k I D J,k L L K,k D G F,k E B D,k B R T,k F B S,k L L L,k F K F,k I S B,k I S E,k A G L,k A R A,k A R S,k E T J,k I S G,k D J A,k D I T,k B A B,k A I T,k D J L,k A K E,k L L M,k D A G,k L A B,k D A I,k K I I,k B I A,k K T L,k L I B,k I L K,k B G K,k I A O,k L I G,k D I M,k J J F]),
  ([P L R S,P G K O,P A B D,P I K M,P J M O,P O S T,N O Q S,P R S T,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k B J F,k E M R,k D O Q,k D K L,k B J E,k G J G,k K T Q,k L A B,k L D D,k E F G,k K S S,k K K K,k F B S,k F B A,k I M F,k D J R]), ([N D J Q,N O Q T,P R S T,N E F K,P F K O,P D F K,N J Q R],[k I L R,k I S J,k L B F,k D T T]),
  ([P E F G,N D J O,P R S T,N G J Q,P A B D,N J Q R,N M O R,P D E F,N D J M,P D E G],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k E G F,k I D E,k A G L,k E M R,k E S Q,k D K L,k K B S,k E S L,k F T Q,k E G Q,k E T J,k I A S,k K B R,k B S L,k K A S,k K L G,k A T G,k E J T,k D J G,k I D G,k D T O,k L L R,k F B S,k K J T,k K T A,k L A J,k I R S,k D T T]), ([P G K R,N J O R,P E I L,P I L M,P A B D,P J O Q,P A E F,P F G K,P J M O],[k A A B,k A A I,k A A J,k A A L,k A A Q,k J M O,k B E I,k D O Q,k D K L,k E S L,k F J O,k B E G,k F B M,k J E E,k I S A,k F L S,k D J R,k G K L]),
  ([N J Q T,N K M Q,P J M O,P R S T,N K M O,N E G K,P E I L,P I L M,P A B D,P J O Q,P A E F,P F G K,P O R S],[k K T A,k L L T,k E B F,k L A J,k L A Q,k B Q L,k B R E]), ([P B D G,P K R S,P A B D,P J M O,P R S T,N M O R,P G K O,P F G K,P F G M,P E K M],[k A A B,k A A I,k A A J,k A A O,k A A Q,k F B D,k D O Q,k A T J,k E S L,k A J M,k G K L,k A J O,k F L S,k A E L,k B A R,k D O D,k E T O,k J L L,k J L M,k L B F,k D Q B,k F M Q,k G L K]),
  ([P K R S,P A B D,P D I L,P J M O,P R S T,P G K O,N D J Q,N M O R,P F G K,P F G M,P E K M],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k G G Q,k L M B,k D K L,k E S L,k D J S,k F B G,k I M F,k I D O,k L B F,k D J B,k F M Q,k G I G,k G L J,k I B M,k D O I,k E T S,k J S E]), ([N J Q R,P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E G,k L E I,k L J M,k L L D,k L L O,k B J F,k B E I,k D K L,k E S L,k L L J,k E Q M,k E S Q,k E S R,k B J E,k B E G,k A E E,k A E F,k F B G,k F B M,k K A S,k K B O,k K B S,k D D D,k B D I,k F S G,k I A Q,k E E D,k E J T,k E O O,k B S L,k J E L,k A R F,k K A L,k D I F,k I D J,k D G F,k E B A,k L L Q,k D Q L,k E D M,k E J F,k A R B,k J D T,k D I A,k I D G,k L L S,k D T O,k A D B,k D S I,k J E D,k I D O,k L M A,k D J B,k F B S,k L M D,k E B F,k J M Q,k L L T,k E T O,k G I O,k D O D,k B A T])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F G K,P G K R,P R S T,N A J M,P A B D,P J M O,P Q R S,P D F J,N A J Q,N M Q R,N F J Q,P G K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k G G Q,k J M T,k J M Q,k G O I,k B J F,k E M O,k E M Q,k D K L,k A T K,k J L K,k E S L,k F T G,k G E J,k G K I,k B J E,k J L J,k A E F,k D R S,k E E E,k E O R,k K T L,k J L M,k G S R,k I L J,k D K E,k I A Q,k D E Q,k D J B,k A R F,k G M S,k E T S,k G M O,k D I O,k J S J,k A J B,k I O R,k I O T,k I Q B,k D L J,k D J R,k E D E,k G L O,k G L K,k G Q R,k A I G,k D Q B,k D E O,k G J Q,k J F E,k E Q R]), ([P F G M,N L R S,P G I L,N M Q R,N E J Q,P E F G,N D J M],[k A A B,k A A K,k A A O,k A O B,k J G T,k D R K,k I D E,k A T J,k K D K,k A R M,k D I A,k A O M,k E J F,k A R I,k J E A]),
  ([P D G K,N O R S,N F K L,N D J M,N F G M,N E G M,N D G I,P A F G,N M Q R,P Q S T,P M O R,N D J R,P G K Q,N A J Q,N D J Q],[k A A A,k A A B,k A A K,k A A L,k A A O,k A K I,k D A O,k G O B,k E M O,k D I J,k A L D,k I M E,k I B E,k A B O,k A B K,k I M G,k E K A,k E O R,k K T L,k E K J,k E Q R,k J F D,k J K D,k D F B,k D F I,k I D G,k I D R,k D G A,k D S T,k G K G]), ([N K M Q,N G Q R,P A B D,N A J M,N D G Q,P D E M,N K R S,N I M O,N E G M,N O R S,P E F K,N D J M,N M Q R,N M Q S],[k A A A,k A A B,k A A K,k E K A,k E O R,k B J F,k E M O,k I D G,k B J E,k K T L,k D I A,k D I B,k E K J,k J E G,k J F J,k E I Q,k A I L,k I R D,k G L L,k D K E]),
  ([N D E F,N B D I,P G I L,N G J Q,N D G Q,N G Q R,N L R S,N E K M],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k D I A,k D I B,k D I Q,k E S L,k A I M,k K A S,k J E A,k J F Q,k E J F,k E K I,k I R E,k K A Q,k D K F]), ([P M O R,N K R S,P A B D,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L J M,k L K L,k L L J,k L L O,k B J F,k E M M,k E M S,k B E I,k D O Q,k E G D,k D F R,k D K L,k I B B,k D A R,k B O Q,k B Q A,k G J Q,k B T K,k F O D,k G E J,k G F Q,k G I Q,k K T E,k B J E,k B F T,k B S E,k B E G,k F I G,k A E F,k K A S,k B O T,k G J R,k B T M,k D R E,k A D S,k F D A,k B D I,k B D S,k I A Q,k B B G,k A R K,k B B B,k K A R,k A R F,k B A O,k J E B,k D O D,k D I O,k D I F,k I A M,k I D J,k E B L,k D G F,k E B D,k E B F,k B E E,k L M F,k D G L,k D M Q,k D S I,k E T J,k L M G,k D J G,k E G S,k G O F,k L M I,k D J R,k F B A,k G M Q,k K K R,k K L J,k K L O,k I Q R,k I Q S,k I R A,k A R A,k D G J,k D G Q,k D T T,k D J A,k A I K,k J I R,k D I S,k L M J,k G O G,k G O J,k G O K,k K A L,k K K S,k D Q F,k E I F,k G K M,k L M K,k G T S,k L I E,k D T K,k E Q R,k I Q T,k J K I,k D J D]),
  ([N K R S,P A B D,P R S T,P G I L,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L J M,k L K L,k L L J,k L M E,k L M L,k B J F,k E M S,k B E I,k D O Q,k E G D,k D K L,k E S L,k B O Q,k B Q A,k B T K,k F O D,k F T G,k G E J,k G F Q,k G I Q,k D A Q,k E M D,k E Q M,k E S Q,k B J E,k B S E,k B E G,k A E F,k F B G,k K A S,k B O T,k B T M,k D R E,k A D S,k A R M,k B D S,k I A Q,k D R R,k E E D,k E J T,k E O O,k B B G,k B B B,k J E L,k K A R,k A R F,k B A O,k D O D,k D I F,k D Q M,k D I O,k I D J,k G L L,k D G F,k E B D,k E B F,k D K E,k L M F,k D M Q,k D S I,k E T J,k L M G,k D J G,k E G Q,k E G S,k F K I,k G O L,k G S T,k I M G,k B I Q,k A L A,k D F M,k D J R,k G O E,k F B A,k K L M,k I Q L,k I Q O,k I Q Q,k D L J,k D T T,k E I Q,k G L I,k G Q S,k J E G,k D E J]), ([N M O R,N E F K,P R S T,N D G Q,P D F K,N G J T,P K R S,N E G M],[k A A I,k A A O,k A A Q,k K L D,k E B M,k E S L,k B G O,k K L G,k B S L,k L B F,k D T O,k I K I]),
  ([P I K M,N B G M,P J M O,P R S T,N D G Q,P D F K,P K R S,N E G M,N F G M,N B D F,N M Q S,N M Q R,P D E F,P F I K,N G J Q,P F I M],[k A A A,k A A B,k A A J,k A A O,k D M B,k A J T,k B A I,k E M O,k B E I,k E G D,k A T K,k A L J,k I K K,k B E G,k I D A,k I D D,k B S T,k K T L,k D S I,k D J D,k B T A,k F T Q,k K L K,k L M O,k B I S,k G J Q,k J K D,k E Q R]), ([N D G K,N E F I,P R S T,P G I L,P Q R S,P J Q R,P A B D,N D J Q,P J M O,P K R S,N F G M,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k L E I,k F O D,k G I Q,k G J F,k D B F,k E G T,k B J F,k E M M,k A M M,k B O Q,k B E I,k D O Q,k E G D,k D I A,k A T K,k E S L,k B B K,k B J E,k B F T,k D I F,k B E G,k B I Q,k K A S,k B B F,k D S T,k B D S,k I K S,k D F M,k D J R,k D M Q,k D S I,k B A O,k K A R,k A B A,k F B A,k G M Q,k E T J,k D T G,k G M T,k G O A,k K L D,k D J G,k L M Q,k E O O,k E O R,k G J Q,k K K S,k D M D,k L I E,k B I D,k B I K,k E Q R,k B E E,k J K A,k K K R,k D J D,k D T K,k I Q G]),
  ([P D G K,N F G M,N F K L,N E G M,N D G I,N M Q R,P Q S T,N D J R,P G K Q,N A J Q,N D J Q,P J M O,P R S T],[k A A B,k A A I,k A A L,k A A O,k A A Q,k D F R,k I B D,k A L D,k A T K,k E S L,k D G L,k F I F,k I M G,k E B M,k G J Q,k L M I]), ([P D E F,N G J T,P R S T,P K R S,N G J Q,N M Q R,P E F I,N D J M],[k A A A,k A A B,k A A G,k A A L,k A A O,k K L D,k I D F,k B J F,k I A A,k B G O,k E J K,k B J E,k E I I,k E F G,k B D J,k K A L,k K K M,k L A Q]),
  ([P M O R,P E F G,P Q R S,P G I L,P R S T,N G J Q,N G K R,N E G M,P E F L,P E F I,P J M O],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k D D J,k L E I,k B Q I,k G J Q,k K E D,k E M R,k D F R,k D K L,k I A L,k I B B,k A Q O,k B G M,k B G O,k J E F,k K E E,k D D G,k B Q A,k B E J,k B G E,k F I G,k D D L,k D I D,k B I S,k E B Q,k D G M,k J M E,k L L O,k G J R,k B M J,k J D T,k A O A,k J F B,k J F D,k K T D,k F B Q,k F O D,k B S O,k E J M,k E K I,k F D A,k E B D,k J I M,k K A Q,k L M I,k D I M,k E J A,k I A I,k L I B]), ([N F G M,P A B D,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L J M,k L K L,k L L J,k L M E,k L M M,k B J F,k E M M,k B E I,k D O Q,k E G D,k D K L,k I B B,k A T K,k E S L,k B Q A,k F O D,k G E J,k G F Q,k K T E,k B J E,k B F T,k B E G,k A T D,k F B G,k K A S,k G J R,k A R M,k F D A,k B D I,k A T Q,k D M Q,k D S I,k B E J,k E G S,k A T G,k E T J,k A R J,k B G J,k J E B,k D I F,k I D J,k I K S,k L M S,k D F M,k D J R,k A B A,k G O D,k F B A,k G M T,k K L D,k K L J,k B G O,k L M R,k J D T,k L M T,k D J D,k D I B,k L O A,k B S L,k D M A,k E O O,k K L G,k I D D,k L B F,k E I K,k K A M]),
  ([N M O R,P F G M,N M Q R,N E J Q,P G I L,P A B D,P J M O,P R S T,P K R S,N D J Q,N O Q S,N K M O,N A J M,N G M O,N I M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k B S M,k E E D,k E O O,k E R R,k E R T,k K D G,k D Q M,k E M R,k E Q M,k B S L,k I M I,k J I G,k D D D,k G L L,k K D I,k J E L,k D K G,k D I F,k I D J,k E B A,k L L Q,k L M D,k L M G,k D S I]), ([N E F G,P F G M,N M Q R,P R S T,P G I L,N O R S,P D F J,P A B D,P K R S,N F J R,N F J Q,N D J M,N E G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B T I,k A O E,k E M O,k B E I,k D I K,k D B R,k E A K,k B E G,k I D J,k B T G,k D S I,k I D O,k J L K,k J L L,k D J B,k K T L,k L A Q,k E T S,k B B T,k E Q R,k J S A,k J S D,k J E T,k K D K,k E D M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P A B D,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L E G,k L J M,k L K L,k L L J,k L M E,k L M M,k L O B,k E M O,k D G R,k D K L,k E S L,k B Q A,k B R R,k F O D,k G E J,k G F Q,k G I Q,k K T J,k A S J,k A T J,k A E F,k F B G,k F M G,k K A S,k G J R,k B R Q,k A D S,k A R M,k B B I,k J L M,k F D B,k J L Q,k I A Q,k B E J,k B A R,k L O D,k A R F,k A R J,k B M J,k D G O,k D O D,k G J Q,k D I O,k J E B,k G J M,k F M B,k B T I,k D I F,k J B G,k I D J,k A Q Q,k E B D,k L O E,k J G T,k L M G,k B G K,k D A G,k K T L,k D A I]), ([N I L O,P E F G,P R S T,P Q R S,P G I L,N E I L,N K M O,P J K Q,N G J M,N M Q R],[k E D I,k L I B]),
  ([P E F I,P D I M,N B J Q,N M Q R,N A B D,P A E F,N D J M],[k A A K,k G K E,k D D L,k G S J,k I D F,k E J K]), ([P E F G,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E I,k L J M,k L K L,k L M E,k L O F,k B J F,k E M M,k B E I,k E G D,k A L M,k D F R,k I B B,k E S L,k B Q A,k F T G,k G E J,k G J F,k A A R,k D D L,k D D O,k D D R,k B J E,k B F T,k B E G,k G E M,k A L L,k D E B,k F I F,k G J R,k A G K,k K A S,k F T Q,k I A L,k I B F,k I K L,k I A O,k B D S,k B E J,k D E I,k I D E,k G R B,k K L O,k D E K,k A T G,k D E O,k K A R,k B M J,k E G S,k L O G,k G S F,k K A Q,k E E Q,k I E M,k I F B,k I F I,k I G J,k G S T,k K L G,k G S L,k E K A,k E O R,k G Q S,k G Q T,k D G A,k L O I,k D S T,k J M J,k E D E,k K L D,k L B F,k B I E,k J L I,k E B T]),
  ([P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L E G,k L E I,k L J M,k L K L,k L M E,k L O F,k L O J,k E M O,k E M R,k B E I,k I B B,k E S L,k B Q A,k F O D,k F T G,k G I Q,k G J F,k D D O,k D D R,k B E G,k D E B,k G J R,k A G K,k I A O,k D S I,k G R B,k A T K,k J L K,k D F M,k J L M,k K T L,k E D G,k K A Q,k E E Q,k I E M,k I F B,k J L L,k G O D,k L A B,k K D K,k E D M]), ([P F G M,N A B D,P E F G,N F I L,P R S T,P I L O,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B J F,k A S K,k E G D,k A A R,k D D L,k D D R,k D E G,k D F R,k E S L,k B J E,k F T J,k F T R,k F T S,k I A L,k I D E,k E F G,k B D E,k E L F,k E M F,k K D L,k D E K,k F I F,k K D J,k F I K,k G M E,k B S O,k E L D,k J T K,k F F Q,k E G I,k L E B,k G T L,k B G K,k E Q E,k K M A,k E O R,k L A Q,k K B I,k E E R,k E G J,k E I Q,k I E M,k F R O,k G T J,k D F T,k G K B]),
  ([N K M Q,P K O R,P D E L,P B D G,N G J Q,N F G K,N O R S,P A B Q,P R S T,P D J Q,N M Q T,N M Q R],[k A A A,k A A B,k L A Q,k E S B,k E M O,k E G J,k F F Q,k G E J,k K T L,k G T J,k K B T,k E E R,k I E M]), ([N J Q R,N D G K,P D E L,N O R S,P K O R,N G J Q,P I L O,N I J Q],[k K B T,k K M B,k I E M,k E E R]),
  ([P D J M,P B D G,P D E L,N M Q R,N I J Q,N G J Q,N F G K,P R S T,P Q S T,N G J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k L O K,k E L F,k B J F,k D F R,k E S L,k E F M,k A L T,k B J E,k F I K,k G M E,k F I F,k F I R,k E F G,k E L D,k E L E,k K F J,k K M K,k J T K,k L E B,k E Q E,k L O M,k F Q G,k K A L,k L O O,k E Q B,k F I Q,k F I M,k L D Q,k E E T,k E Q G,k I E M,k K F A]), ([N I K O,N B J M,N G J Q,P G K O,P A B J,P J Q R,P Q S T,P B D K,P B D I,N M Q R,P E L O,P D E L],[k A A I,k A A O,k A A Q,k I F G,k E S L,k G R E,k K A S,k E O R,k E O Q,k I G J,k G S L,k F F G,k F F I,k L D Q,k K F K,k E Q G]),
  ([P I K O,P J Q R,P F I K,P D F G,P A B J,N G J T,P R S T,N F I L,N D J M,P D E I,N G J Q,N F G M],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B A F,k J K B,k B E I,k D F R,k A T K,k E S L,k E F G,k B E G,k K A S,k K L G,k K A M,k D S I,k B K L,k E S F,k L B F,k I D K,k I D R,k F I O,k K L O,k E D E,k A G Q,k J M J,k I K L]), ([P E L O,P G K O,N G J Q,N I K O,P J Q R,P Q S T,P B D K,P A B J,N M Q R,P B D I,P D E L,N D J M],[k A A I,k A A Q,k L O R,k I F T,k E S L,k F E Q]),
  ([N K M Q,P J K O,N I K O,P R S T,P D E I,N D J M,N E L O,N M Q R],[k A A B,k E O R,k B M G,k I D K,k K T L,k E B T,k E E R,k G J L]), ([P Q R S,P E I K,P D E I,P I L O,P L O R,P J Q R,P J K Q,P R S T],[k G E J,k G J M,k I L A,k K M E]),
  ([N I K Q,P M O S,N M Q R,N E L O,P G K Q,N G J T,P I L O,N K Q S,N Q R S],[k K M T,k E Q I,k E E T,k K L A,k L D Q]), ([P G K O,P J Q R,N M Q R,P R S T,N I K O,P Q S T,P A B J,N A B D,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B Q R,k B D M,k L O K,k E B R,k E M O,k E F J,k D O Q,k E G D,k D D L,k D D O,k D D R,k A L M,k B R L,k E Q D,k E S L,k B E A,k D G K,k D S D,k F O S,k F Q E,k G B M,k A L L,k F Q D,k B I B,k F Q L,k J T T,k F L G,k F T Q,k K A S,k D E I,k B E K,k A K S,k L O Q,k K L B,k A K K,k D E F,k L O T,k L Q A,k K A L,k K K S,k D Q F,k E B S,k E O O,k E O Q,k L E B,k E E R,k L Q B,k L Q D,k F Q T,k G S I,k L A D,k F F G,k E E T,k L D Q])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N Q R S,P M O S,N M Q R,P J Q R,P D E I,N G J R,P G K Q,N G J T,P I L O,N K Q S,P D E L,N G K O,P B D G,N G J Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k E S B,k B J F,k E M O,k D F R,k B G I,k F Q G,k B J E,k D O T,k I E M,k E F G,k L Q D,k K A L,k K D Q,k E B S,k L A D,k I L A,k E E T,k F I Q,k L B L]), ([P I K Q,N E L O,N M Q R,N G J Q,P K O R,P R S T,N G J T,P D E I,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k I L A,k B J F,k E M O,k E S L,k B J E,k K A S,k E F G,k E B S,k K K L,k K A L,k L D G,k K T L,k E E R]),
  ([P J Q R,P B D G,N M Q R,N A B D,P R S T,P A B J,P Q S T,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k B Q R,k A B E,k L O K,k E B R,k D O Q,k E G D,k A E D,k D D L,k D D O,k D D R,k B Q T,k A S I,k D M M,k D S D,k E F M,k F O S,k F Q E,k G B M,k A S G,k F T M,k F T Q,k F T R,k L O L,k L O Q,k E G S,k I D J,k L O S,k B G J,k L Q E,k K L B,k B G F,k E B A,k E G Q,k E G R,k L Q F,k B T M,k F F F,k F I O,k A G K,k G S E,k I E M,k I E R,k L Q G,k D E F,k D Q J,k K M E,k G R E,k E E R,k E O R,k L E B,k K K S]), ([N I K M,N J Q R,P D E L,N G J Q,P I L O,N I J Q,P R S T,P B D G,N G J T,N M Q R],[k A A G,k A A I,k A A O,k A A Q,k E O R,k E F I,k E S L,k F Q G,k K K S,k B S G,k K A S,k K A M,k E O O,k L E B,k E Q E,k L O O]),
  ([P E L O,P K R S,P R S T,N G J T,N G J Q,P D E L,N D G M,N D I K],[k A A A,k A A B,k A A G,k A A I,k A A Q,k I F B,k I F G,k B J F,k E S L,k B J E,k K L G,k E F G,k L B F,k K A M]), ([N E F I,N A B D,P R S T,N M Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O K,k B J F,k A M M,k E G D,k D D L,k D D O,k D D Q,k D D R,k A S I,k D M M,k D S D,k E F M,k B J E,k I A R,k A S G,k F T J,k F T L,k F T Q,k F T R,k D S T,k E A L,k D F T,k L O L,k E L F,k B D J,k G K B,k G K K,k E G S,k L Q I,k B E F,k K L J,k K B M,k B D F,k K M B,k L O Q,k L Q J,k F O Q,k I D K,k I D R,k K A L,k A K L,k D F K,k E D E,k D F I,k A K K,k L A Q,k D E F,k B J B,k F E T,k F I E,k B J A,k G R E,k F G D,k L Q K,k A R Q,k E E R,k E E G,k K T T,k J L I,k D Q I]),
  ([N E L O,N F I K,N G J Q,N K M T,P R S T,N L O R],[k A A A,k A A B,k A A G,k A A Q,k E E R,k B J F,k E M Q,k E E Q,k L D E,k B J E,k B S A,k E I K,k E F G,k K A M]), ([P K R S,P J M Q,P R S T,P D E F,N G J Q,N M Q R,N G J T,P E F I],[k A A A,k A A B,k A A G,k A A L,k A A O,k K L D,k L M T,k B J F,k D F R,k I A A,k B G O,k B J E,k F I K,k E I I,k E F G,k L A Q,k K A L]),
  ([N A B D,N M Q R,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O K,k L Q L,k B J F,k E I E,k E M O,k B E I,k E G D,k D D L,k D D R,k D F R,k E S L,k A S I,k D S D,k B J E,k B E G,k G A D,k I A A,k F T L,k F T Q,k E F G,k A T G,k E O J,k K A S,k B D J,k L Q O,k E I F,k K A R,k E I Q,k K A L,k K K K,k K B M,k E K A,k E S B,k K T L,k F I O,k F T G,k L Q M,k A L T,k I F I,k I D G,k L O I,k D G A]), ([P I K R,P B D G,P A B D,P D I M,N G Q R,P J M Q,P Q R S,P R S T,N G J Q],[k A A A,k A A B,k A A G,k B J F,k B J E,k E F G,k K B M,k F O D,k A D S,k G M Q,k G L L,k I R D,k D K E]),
  ([P O R S,P D G I,P A B D,P R S T,N I J Q,P K O Q,N J M T,N D J O,N I K R,N K M T],[k A A B,k A A G,k A A L,k K S J,k L D E,k D K L,k I R T,k B K S,k D R A,k E G B,k E F R,k K S A,k K O L,k K O R,k F B S,k I M B]), ([N J M Q,N I J Q,N L O R,P A B D,P R S T,N M Q R,N I K R,N K M T,N G I L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k E L F,k D G K,k D L K,k D M M,k D S D,k E F L,k D O Q,k E G D,k D K L,k E S L,k F A O,k F L A,k F T J,k G Q B,k G Q O,k D J M,k D I B,k I A Q,k F D E,k A R F,k I G S,k I I B,k D I O,k E L K,k E Q D,k A I M,k F B M,k L Q S,k E K J,k E Q E,k J F K,k K Q D]),
  ([N O R S,N G J S,P E F L,N E I K,P K R S,N L O R],[k A A A,k A A B,k A A G,k B T I,k E K J,k B J F,k J F F,k B J E,k K I D,k E F G]), ([N I K R,N L O R,N G J T,P R S T,N G J Q,P A B D,P I K M,N G I L,N M Q R,P D E M,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k B L A,k B J F,k A S I,k D M M,k E F L,k D O Q,k E G D,k D K L,k E S L,k E F T,k B J E,k A S G,k K K K,k E T J,k B D F,k D J D,k L Q T,k B F F,k F B I,k A I Q,k I D R,k I D S,k J E K,k D S T,k E I Q,k D J M,k A Q A,k L M T,k F A T,k A O T,k D I B,k D I L,k I D K,k L R A,k L D E,k E B T,k J T K,k K A M,k G J Q,k L B F,k F M Q,k K L G,k G L K,k D Q B]),
  ([N K M Q,N G J T,P R S T,N M Q R,N G J Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B S R,k D R S,k E O R,k E S B,k L O K,k L Q Q,k B J F,k E M O,k B E I,k E G D,k D F R,k D K L,k E S L,k B S O,k K L O,k A S I,k D M M,k B J E,k K T L,k B E G,k A B D,k A E E,k A E F,k E T J,k E F G,k A T G,k A B F,k I A Q,k B D J,k D J G,k A R F,k K A R,k D I O,k A J B,k L R B,k B L B,k G I T,k K B M,k K D J,k B Q R,k F B Q,k F K S,k F O D,k B F E,k K L J,k F B J,k I M A,k J I D,k A D S,k D J M,k D G E,k G M Q,k L Q R,k G O F,k I R A,k D Q M,k D Q O,k D T T,k K K M,k L M J,k L E B]), ([P F L O,P E F L,N G J Q,P R S T,P A B D,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B J F,k D K L,k J T S,k E S L,k B J E,k A E F,k B M K,k K A S,k E F G,k I A Q,k F B I,k J F Q,k K A L,k A R F,k E O O,k D I O,k A J D,k I L D,k A I Q,k F B Q,k F B S,k J F O,k K B S,k B Q I,k E Q A,k K S T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F L O,P M O S,N M Q R,P G K Q,N G J T,P I L O,N K Q S,P D F I,P F I K,P A B D,N I J Q,N O R S],[k A A B,k A A L,k E K J,k D K L,k K M B,k F B Q,k I L L,k K M E,k K M T,k K L A,k E K L,k L D Q]), ([N D J Q,N E F I,P A B D,P D F I,P R S T,N G J T,N M Q R,P F I M,P K M Q],[k A A B,k A A J,k A A O,k I L M,k B E I,k I M E,k K K S,k E R E,k B E G,k K O O,k K L O,k D J R,k D T K,k I Q T,k I S I,k G M Q,k F O D]),
  ([N G J T,N G J Q,P R S T,N M Q R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O K,k L Q Q,k L R D,k B J F,k E G D,k D K L,k E S L,k A S I,k D M M,k E F M,k B G L,k J T S,k K K S,k B J E,k K A S,k A S G,k E T J,k K L B,k B M K,k E F G,k D J D,k F B I,k B D J,k B D O,k K A L,k K A R,k B D F,k E I F,k E O O,k E O Q,k L E B,k L R F,k L R E,k D I B,k I A A,k D T G,k L R G,k F B Q,k F B S,k K B S,k K O L,k E Q A,k D T K,k K S T,k I R K]), ([N G J Q,N M Q R,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L O K,k L Q Q,k L R I,k B J F,k E L B,k E M O,k B E I,k D O Q,k D K L,k B F Q,k B J E,k B E G,k F B A,k F B S,k E F G,k D J M,k D J R,k G D L,k I M A,k I M E,k B S R,k E O R,k K T L,k B S O,k G D Q,k I D S,k B L B,k A L T,k L Q T]),
  ([P J M O,N I K M,P D G K,P A D Q,P R S T,N J Q T,N J Q R],[k A A I,k A A O,k A A Q,k E S L,k G D R,k E O O,k E O Q,k B Q I,k K Q R,k K S T,k F J F,k E Q A,k J A R]), ([P K M Q,P B D Q,P A B D,P D G K,N M Q R,P I L O,P E F L,P A D Q,P R S T,N J Q T,N J Q R,N K M S,P D G I,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k B M K,k B J F,k D K L,k A L D,k G E A,k E S L,k B J E,k A E F,k F B I,k A L B,k G D R,k E F G,k I A Q,k G D M,k A R F,k B K Q,k E O O,k K M O,k L R K,k D I O,k B J K,k L E B,k I G F,k A J B,k E F S,k A I Q,k B K B,k J F O,k E K J,k E K L,k K M D,k K R O,k J A R,k F D O]),
  ([N M Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O K,k L Q Q,k L R J,k B J F,k E L B,k E M O,k B E I,k D O Q,k E G D,k D K L,k E S L,k D G K,k D L K,k D M M,k D S D,k E F M,k B E L,k B J E,k B E G,k F A R,k A E F,k F L D,k F L E,k G M J,k G R T,k I M R,k F T L,k J I I,k E F G,k D J M,k D J R,k I A Q,k F D Q,k D I B,k A L D,k A R F,k J D J,k J D K,k A L B,k D I O,k L R L,k A I M,k A J B,k E O R,k K T L,k G B R,k I D S,k A F D,k F B I,k F D E,k F D I,k I G S,k I I B,k K R F,k B F I,k B K D,k F B M,k E G B,k I R T,k K Q K,k E K J,k E Q E,k J F K,k K Q D]), ([P D G I,N J Q R,P R S T,P E F G,P A B D,P M Q R,P I L O,P D F I,P D F G,P I K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B J F,k E I E,k E G D,k D K L,k E S L,k B J E,k A E F,k E F G,k I A Q,k B D J,k G D Q,k I D S,k A R F,k A F D,k F B L,k D I O,k F D E,k F D F,k A I M,k I G S,k I I B,k I M R,k I O A,k I O F,k E L K,k E Q D,k E L O,k K B M,k K M B,k F B M,k F O E,k L D F,k L E D,k L Q S,k G O Q,k E I M,k F D L,k D R O,k E K J,k I S L,k J D B,k E G B,k B L F,k K O K,k K S E,k B D E,k B O E,k F T J,k J F K,k D I B]),
  ([N J Q R,P A B D,P R S T,P I K M,P M Q R,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k B Q Q,k B J F,k A S I,k D L K,k D M M,k D S D,k E F M,k D O Q,k E G D,k D K L,k D A Q,k B Q S,k B J E,k A S G,k E T J,k G Q B,k B Q I,k E F G,k D J D,k I A Q,k B D J,k L R O,k A R F,k D J M,k D I O,k A E D,k F A O,k F A R,k F A S,k F B A,k F B B,k I A F,k B D E,k J T K,k K A D,k E L O,k B F L,k K K K,k A I D,k A O T,k K L R,k E Q D,k F O E,k L D F,k D I L,k E K I,k K A I,k G O O,k E D B,k E I M,k J E S,k I Q T,k I D K,k D I B,k F B L,k G A E,k K O K,k D T K]), ([P F L O,N D M Q,P L O Q,P E F L],[k A A B,k A A K,k A A L,k J I B,k J I J,k D K L,k A J I,k A E F,k A J A]),
  ([P D J M,P A B D,P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O F,k L R M,k B J F,k D O Q,k E G D,k D F R,k D K L,k D S D,k E F M,k B J E,k F I I,k A F D,k F B J,k F B L,k F B Q,k E F G,k F D F,k K S K,k B D J,k E R F,k E T D,k K L Q,k K L R,k B O F,k K S D,k B D E,k B M O,k F A O,k F T J,k D J M,k D I B,k I M A,k I M B,k L R R,k B L E,k E Q I,k K M T,k E F S,k B L D,k K S B,k E K L,k B K T,k E G A,k K O S,k L A R,k J A J,k F D K]), ([N K Q R,P J M Q,P B D G,P M Q R,P A B D,N B D F,P K O S,N F L O,N Q R S],[k A A A,k A A B,k A A J,k A A K,k A A L,k E E K,k E M O,k B E I,k D O Q,k A E D,k L A D,k B E G,k F B A,k I A M,k E K L,k A Q L,k L B L,k D I O,k F M T,k K L I,k G L K,k I J A]),
  ([N F L O,N L Q S,P Q S T,N E I K,P B D G,P A B D,N F I K,P R S T,N G J Q,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k L O F,k L R M,k B J F,k E L B,k E M Q,k D O Q,k E G D,k F B B,k E K I,k D M M,k E F M,k B J E,k F A M,k F A S,k F B A,k B S A,k E T J,k K L R,k E F G,k D J I,k G J R,k K A M,k E K R,k E D A,k L R T,k K D Q,k E D D,k J G J,k K L B,k D I E,k I I S,k I A E,k E A G]), ([P Q R S,N E I K,N G J M,N K M T,P R S T,P M Q R],[k A A A,k A A B,k A A G,k L D F,k G J R,k B J F,k E D B,k B J E,k K A D,k E F G]),
  ([P A B D,P I K M,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k L O F,k L R M,k B J F,k E I E,k E M Q,k D O Q,k E G D,k A S I,k D G K,k D M M,k L R Q,k B J E,k A S G,k E T J,k F L D,k L R S,k E F G,k D J D,k I D M,k B D J,k I D S,k I D Q,k I D R,k D J M,k D S T,k A E D,k F A S,k F B A,k I A F,k K D T,k K K K,k A O T,k L D B,k D I L,k I D K,k L S A,k L S B,k E S F,k E T D,k K A M,k J L A,k J F F,k I D F,k D I B]), ([N Q R S,P F L O,N A B D,P M Q R,N G I L,P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k B J F,k A S I,k D S D,k E F M,k E G D,k D D L,k D D O,k D D R,k D F R,k E M J,k E S F,k E T D,k B J E,k A S G,k L I T,k F T J,k F T L,k F T M,k F T Q,k F T R,k G A B,k E F G,k B A E,k J L G,k J K L,k A T R,k B D J,k K A M,k K L B,k K A J,k K D T,k F I I,k I D E,k I D G,k I D K,k I D S,k J K S,k D G A,k E D A,k E D D,k A K L,k K L I,k K L J,k G K K,k K D Q,k A K K,k K O F,k F E R,k L B L,k D E F,k E E T,k G R E,k I F G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P Q R S,N A B D,P E F G,N F I L,P I L O,N K M T,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L D F,k F T I,k G J J,k G J R,k B J F,k E G D,k D D L,k D D R,k E S L,k E F Q,k B J E,k F T J,k F T R,k B Q E,k E F G,k B D E,k E G I,k J T K,k K A D,k K L R,k E Q D,k E I M,k E E Q,k K A I,k I A A,k I E M,k D F T,k G T B,k G K B]), ([P I K M,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O K,k L R M,k L S D,k B J F,k E M O,k E G D,k D F R,k A S I,k D S D,k E F M,k D D L,k D D O,k D D S,k B J E,k A S G,k F T J,k F T M,k F T Q,k I A L,k E F G,k B D J,k K K K,k B D E,k L S F,k E F B,k E T D,k L S E,k K L R,k D G B,k E A D,k F I I,k G K B,k G K K,k L A D,k I D K,k F E R,k K D Q,k G R B,k E D D,k I I R,k K L B]),
  ([N A B D,P E F G,P E L O,N F I L,P K O Q,P F I K,P I L O,P Q R S,P R S T,P M Q R],[k A A B,k A A J,k A A K,k A A L,k A A O,k G J R,k L S F,k E G D,k D D L,k D D R,k F T J,k I A A,k K A I,k D F T,k I E M,k G K B,k F Q K]), ([P D E F,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L O K,k L R M,k L S G,k E G D,k D K L,k E S L,k A S I,k D M M,k D S D,k E F M,k B D K,k B J G,k A S G,k F T L,k F T Q,k L I T,k K A R,k E I G,k E O T,k K L T,k B K J,k I A A,k D B I,k E E Q,k E T D,k E Q D,k K K T,k F O E,k G J R,k L S I,k K M S,k E T J,k G O Q,k D T J,k D J D,k I J Q,k F B L,k L R S,k K O K,k I S I,k D T K]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L O K,k L R M,k L S G,k L S J,k D O Q,k D K L,k E S L,k A S I,k D S D,k E F M,k B J G,k A D T,k D D L,k D I B,k A E F,k A S G,k L I T,k I A Q,k D J D,k B S I,k D Q G,k K L T,k A R F,k B K L,k E K I,k E T D,k D I O,k E Q D,k J F Q,k F O E,k G J R,k A I M,k A J D,k G O Q,k B Q E,k J F K,k J F O,k G O T,k A I Q,k G K Q,k F B L,k L R S,k K O K,k I S D,k D K K,k E G B,k A R O,k A K A,k I S L,k D J A,k D J M,k A I T,k F A O,k F B B,k J J E,k K A I,k A K G,k I E O]), ([P G I L,P E F O,P R S T,N K R S,P I O S,N G J R,P K Q R,N D M R,P A B D,N J M R,P I L R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k L O K,k J A I,k K B F,k E O G,k B E I,k D O Q,k D K L,k D D G,k B E G,k F A O,k A E F,k E K S,k D J O,k D J R,k J A A,k K F S,k K G K,k J A K,k J E B,k F B T,k J G F,k D I F,k I T G]),
  ([N D E F,N J M Q,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k L S K,k B J F,k E M O,k E M R,k E A S,k E G D,k A D T,k D I A,k D I B,k D I E,k D F R,k D K L,k D D G,k B J E,k D J B,k A B D,k A E E,k A E F,k D B T,k D D J,k E K S,k E R G,k E R L,k E T E,k E F G,k A B F,k I A Q,k D D B,k J G Q,k A R F,k A D G,k A F S,k A I R,k A Q F,k D I O,k A F R,k A I Q,k A D F,k A I M,k A F A,k F B J,k F B L,k J E A,k J G L,k F D F,k L I L,k D J D,k I M R,k L R R,k L D D,k I O D,k E L O,k E K L,k E J F,k E J O,k B O F,k L A D,k B M O,k K S E,k L A A,k F D J,k F M M,k J A B,k J A D,k K E F,k L S L,k J G J,k E F M,k J I F,k K O E,k D I L,k I T T]), ([P E F G,N F L O,P R S T,N J M Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L S K,k L S M,k B J F,k E M O,k E M R,k E G D,k E K I,k E S L,k D D G,k A G M,k I A L,k B J E,k F F R,k F T J,k F T L,k F T M,k F T Q,k E R G,k A G L,k A O O,k E A D,k J E O,k E F G,k K A S,k K A F,k E T J,k A O D,k B D J,k I A B,k A S M,k D J I,k A Q D,k B D E,k D J E,k D F E,k K L R,k I A T,k I A O,k E A M,k D T D,k I B B,k I A A,k D J O,k E I F,k K D O,k K K K,k L A A,k L D D,k K L K,k E A I,k E D M,k I Q J,k K B F,k G L K,k F O B]),
  ([N F L O,N J M Q,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L S M,k L S O,k E M O,k B E I,k E A S,k D F R,k D D G,k I A L,k A M O,k D S E,k B E G,k D D J,k E R G,k E A D,k E A E,k A M M,k D S I,k J T R,k K A F,k L A D,k L B M,k D I F,k A T K,k B O I,k G A M,k G A Q,k I B S,k I D I,k A T B,k K Q L,k K S E,k A B S,k G D J,k F J E,k J O J,k D O D,k E T M,k D J B,k I A S,k J A E,k D S K,k K G L]), ([N E F G,N J M Q,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k L S K,k L S Q,k E M O,k A M O,k D S D,k D S E,k B E I,k D O Q,k E A S,k D K L,k D D G,k A M M,k B E G,k D B T,k D D J,k E R G,k E R L,k E T E,k D I F,k D S I,k D D B,k J T R,k K A B,k K A F,k J L E,k B O R,k A Q G,k F A O,k G A M,k G A Q,k I D I,k L E J,k A F D,k G L F,k E Q T,k F D F,k L A D,k I O E,k B O I,k B M O,k K S E,k L A A,k F D J,k F M E,k J O J,k D O D,k E T M,k D J B,k A J Q,k J A E,k D J T,k K G L]),
  ([N J M Q,P A B D,P R S T],[k A A B,k A A J,k A A Q,k L S K,k L S M,k L S Q,k L S R,k E G D,k D D G,k F T J,k E M K,k E T E,k G A B,k K A J,k A T R]), ([N I L O,P F L O,P R S T,P E F G,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k B A L,k L S K,k L S S,k E M O,k E F M,k E A S,k E G D,k D K L,k E S L,k B A M,k D D G,k A M Q,k G E O,k A E F,k F B I,k D B T,k E M K,k L E E,k B E J,k A G S,k D D B,k E Q R,k I D L,k I B A,k E Q T,k J E A,k J E B,k B A O,k D I A,k D I F,k F T L,k F T M,k F T Q,k F T R,k G A B,k I D E,k A G L,k K A S,k J M F,k A T R,k J M I,k E T J,k K L D,k K G B,k K L K,k D J G,k J Q E,k F B T,k L A A,k I T E,k I T M,k D T M]),
  ([P F I K,P D E F,P R S T,P E F G,P I L O,P A B D],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k L S J,k A G M,k L S S,k E G D,k A L M,k D K L,k G T T,k I A A,k E S L,k D D G,k A G L,k F T L,k F T M,k I B F,k F B I,k A S E,k D D J,k E T E,k E T J,k E L Q,k B D J,k K A Q,k F B Q,k K A R,k A S G,k D T G,k D J D,k I D R,k I L M,k K L T,k E R E,k K E B]), ([P D E F,P F L O,P R S T,P E F G,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L S J,k L S S,k L S T,k B J F,k E G D,k D K L,k E S L,k D D G,k L T A,k B J E,k F T L,k F T M,k F B I,k D D J,k E T E,k D S T,k E F G,k K A S,k I D F,k B D J,k E I F,k J L A,k K A L,k K D T,k E S B]),
  ([P F L O,P E F G,P R S T,P A B D],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L S S,k L T B,k E G D,k D K L,k D D G,k D I B,k G E O,k A E F,k F B I,k D B T,k D D J,k E T E,k B E J,k I A Q,k D D B,k J I B,k I D L,k A R F,k E S S,k A J A,k J F K,k D I O,k A I T,k F B Q,k K Q M,k K Q R,k E E J,k I F S]), ([P I K M,N G I L,P E F O,P F O Q,P K Q R,N D J M,P A B D,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k B J F,k D O Q,k B J E,k E F G,k I D S,k J E K,k D J M,k A Q A,k F A S,k A O T,k K D Q,k D I L,k J G J,k I D K])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P I L O,P I L M,P R S T,P A B D,P E F G,P E F O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L S S,k L T D,k E I E,k E M O,k B E I,k D O Q,k E G D,k D K L,k E S L,k D D G,k A O O,k B A K,k E K I,k B E G,k A E F,k F B I,k D B T,k D D J,k E K S,k L E E,k I A L,k B A D,k I A Q,k D D B,k E K J,k A D T,k B J L,k A R F,k E K L,k D J B,k D I O,k K Q Q,k L A D,k F B Q,k G D B,k I L B,k K A Q,k K A S,k L T E,k E B S,k K L T,k K M D,k K M O,k I L D,k I M E,k B G O,k J F R,k D J R,k D I L,k F A S,k F B A,k K F T,k K L D,k F B T,k K O E,k I T I]), ([N D J R,P D I M,N F I L,P A B D,N I L O,P R S T,P J M R,P L O S,P E K M,P G K Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k D L O,k E J B,k L S K,k E I E,k E M O,k E M Q,k B E I,k D O Q,k D D G,k G Q D,k L B M,k B G B,k B E G,k D D J,k L B J,k I A Q,k K I A,k I T R,k A R F,k B I M,k D J R,k D I O,k F B A,k I T J,k K L F,k L A A,k E J F,k F O B,k K L K,k G L K,k G L L,k I Q K,k D K F]),
  ([P D J R,P G K Q,P K Q S,P A B D,P R S T],[k A A B,k A A J,k A A L,k B E I,k D O Q,k D F R,k D K L,k B E G,k F I S,k A F G,k K G A,k F D R,k F A S,k J D R,k D J R]), ([N D E F,P E F G,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L S M,k L T D,k B J F,k E M O,k B E I,k E A S,k E G D,k A D T,k D I A,k D I E,k D K L,k E S L,k D D G,k B J E,k B E G,k G E O,k D J B,k A E F,k F B I,k D B T,k D D J,k E K S,k E S G,k E F G,k B E J,k I A Q,k I D O,k D D B,k B D J,k B M J,k I D L,k A R F,k D G L,k E K L,k J E A,k D I O,k L A D,k E I R,k B O I,k L T F,k B O G,k E F M,k E J B,k B Q M,k F B Q,k F L D,k J E B,k L B M,k I L E,k K A O,k K A S,k D I F,k E S T,k A R R,k I D J,k L I T,k D I S,k J G F,k J G R,k L T I,k I T F,k L T G,k K D T,k A I L,k J G K]),
  ([P M R S,P F L R,P D F L,P A B D,P B D G,N G J T,P R S T,P J M R],[k K L K,k F O B,k I Q J,k G L K]), ([P K M R,N D J R,N B D F,P D E F,N K M Q,P I O Q,N K M O,P D F K,N I L O,N G J R],[k A A A,k A A B,k A A G,k A A J,k A A O,k I T M,k B J F,k E F M,k B E I,k I T Q,k J L F,k B J E,k B E G,k D J E,k B D I,k I A K,k K D O,k D T D,k E I F,k G T S]),
  ([P M R S,N I L O,N E F L,N G J T,P D F L,P A B D,P J M R,N K M O,P B E F,N B J K,P R S T,N B D F,N F G M,P G Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k D M G,k F O B,k K L K,k K L O,k B J F,k D M F,k E F M,k E A A,k E Q Q,k A D O,k B I T,k E R F,k B J E,k I B B,k G L T,k J K S,k J K Q,k B D I,k D G B,k D F J,k I A T,k D T D,k G K R,k G Q A,k E I F,k L T K,k K K K,k E A I,k L D D]), ([N I L O,N F G K,P D E F,P K Q S,P A B D,P R S T,N K M O,N K M Q,P D F K,N G J R,P L O S,N G J T,P D F L,P J M R,P B E F,N B J K,N F G M,P G Q R],[k A A A,k A A B,k A A G,k A A L,k A A Q,k K L O,k B J F,k D M E,k G Q F,k G Q G,k E F M,k E R F,k B J E,k L T M,k B D I,k L A A,k K D O,k L T L,k E I F,k L T I,k G Q E,k J K K,k D T D,k D J E,k I A T]),
  ([P E F G,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L S K,k L S S,k L T D,k L T J,k B J F,k E M O,k E M R,k E G D,k D F R,k D K L,k E S L,k D D G,k E K I,k A G M,k F T R,k I A L,k B J E,k B B M,k F T J,k F T L,k F T M,k F T Q,k A B D,k F B I,k D D J,k A G L,k D L E,k E A A,k E A D,k E A E,k E F G,k B B O,k B E J,k E L Q,k K A S,k I D E,k E T J,k L A D,k L B M,k B M J,k B Q M,k F B Q,k D J G,k D J I,k F E O,k I K L,k I L S,k E I D,k E S T,k K E B,k L T O,k K A Q,k K L T,k I D S,k K D O,k K K K,k D J M,k L A A,k L D D,k L T K,k E A I]), ([P I L O,P A E G,P M O S,N Q R S,P G I L,N G J M,P L O Q],[k A A B,k A A J,k J T L,k K A Q,k E A S,k K Q R,k F K A]),
  ([P M R S,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k D B O,k L S K,k L S S,k L T Q,k E M O,k E M R,k B E I,k E A S,k D K L,k G J I,k D B L,k D D G,k L E A,k A M O,k D G T,k D S D,k B E G,k F B I,k D Q S,k D B J,k D B T,k D D J,k E R G,k E T E,k L D R,k B R B,k A M M,k I A L,k D S I,k K R M,k D D B,k B Q S,k B R G,k D I F,k E A A,k A T K,k I D O,k F O B,k G I M,k G A S,k I D J,k A T J,k D F G,k D J B,k G M B,k B A S,k B B D,k K A Q,k G L S,k G L J,k G K I,k D G O,k D O D,k B A O,k E Q T,k D K F,k F M B,k E T S,k L A D,k J R T,k J S I,k J O E,k L D D,k I O Q,k J G G,k E D M,k D I M,k I A D]), ([P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L S S,k L T Q,k L T S,k E M O,k B E I,k D O Q,k E A S,k D K L,k E S L,k D D G,k A M O,k D S D,k B E G,k F B I,k D B T,k D D J,k E T E,k A M M,k D S I,k D D B,k D I F,k A T K,k G G D,k I D O,k E S S,k G A L,k I D J,k A T J,k D Q Q,k D J B,k D G F,k L T R,k E Q T,k L A A,k J O D,k J O K,k E T Q,k F A F,k D O D,k B A R,k F L M,k G K L,k D J R,k I K F,k I T A,k E S D,k F A J,k J R R]),
  ([P F G K,P K M R,P R S T,P G K Q,P K Q S,P M Q S],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T T,k F S M,k J R Q,k A L M,k G G F,k D D G,k D D S,k D E Q,k A L L,k E F D,k F E K,k D E I,k I K B,k G T E]), ([P K M R,P A E I,P R S T,N K M O,P K Q S,P M Q R,P M Q S,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T T,k B J F,k B E I,k E G D,k A L M,k F Q I,k D D G,k A A R,k D D L,k D D S,k B J E,k B E G,k A L L,k E F D,k I A L,k E F G,k D E I,k I I R,k D E K,k M A A,k D S I,k F R K,k L I T,k K D O,k K G A,k I K B,k E I F,k G T F,k G T S,k F F J,k A D D,k G K K]),
  ([P G K Q,P E F G,N I L O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T Q,k B J F,k E M O,k E F M,k B E I,k E G D,k D F R,k E S L,k D D G,k A A R,k D D L,k D D O,k D D S,k B J E,k I B B,k B E G,k D D J,k E F D,k L E E,k F T J,k F T L,k F T M,k F T Q,k I A L,k I A O,k B D I,k D E B,k E Q R,k B E J,k K A S,k D E K,k D G G,k E D F,k E D I,k E D J,k K A O,k L A D,k L B M,k E S T,k E T A,k B I G,k K B J,k K D Q,k K G A,k M A B,k B G D,k I J K,k F I S,k L A A,k K L F,k A M A,k F T F,k K L K,k E D M,k I D E,k A G I,k J M G,k J M I,k D T D,k D G B,k G Q E,k G K E,k E I F,k G R E]), ([P E F G,N I L O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T Q,k M A D,k E M O,k E M R,k E F M,k E G D,k D D G,k D D L,k D D O,k D D S,k I B B,k E F D,k F T J,k I A O,k D E B,k I I R,k E D I,k F Q I,k F Q K,k G R B,k L A A,k L D D,k F T F,k E D M,k K B F])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P D G K,P B D G,P I O S,P G I O,P M R S,P R S T,P J K R,P A E G,P I O R],[k A A B,k A A J,k A A O,k E A S,k G R B,k F T F,k K B G,k F J S,k G L E,k K S E,k F F O,k K G K,k G T G]), ([N I L O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T T,k M A E,k E M O,k E F M,k B E I,k E A S,k A L M,k E S L,k D D G,k D D M,k D D O,k D D S,k A M O,k D S E,k I B B,k B E G,k A L L,k D B T,k D D J,k E F D,k L E E,k I B G,k I A O,k D T D,k D E B,k D S I,k D E I,k D D B,k I J L,k A R D,k D G G,k E D F,k E D I,k E D J,k I A T,k A T K,k G G D,k E D S,k E D T,k A D E,k L A D,k L B M,k D E A,k K B B,k K G T,k K Q O,k F O J,k F K A,k D F G,k K A O,k E S T,k E T A,k G G E,k M A B,k I K B,k L A A,k A F K,k G G T,k M A F,k F R E,k B I T,k D F M,k I I R,k I T S,k I J B,k J O E,k J O I,k K F S,k F G K,k F M B,k I B S,k G L D,k K B G,k G I M]),
  ([P M R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T S,k M A G,k B J F,k E M O,k E A S,k E G D,k A L M,k G J I,k D D G,k A A R,k D D L,k D D M,k D D R,k D D S,k B J E,k A L L,k D B T,k D D J,k E F D,k E T E,k L D R,k L E E,k I A L,k E F G,k D E I,k D D B,k B S Q,k D E K,k B D J,k I K B,k K L T,k A F K,k F R E,k A M F,k I T S,k I M K,k I M Q,k I O L,k K A Q,k E E R,k E E T,k D E F,k D S D,k L A D,k F R G,k K D Q,k B D E,k I J K,k K M A,k G R E,k F T F]), ([N K M Q,P E F G,N A B D,N I K O,N O S T,N M R S,P J M Q,P L O Q,P I L O,N Q S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k B K G,k K L T,k E S D,k E F J,k B E I,k E G D,k D D L,k D D R,k A L M,k D E G,k E S L,k B E G,k F T L,k F T M,k I B F,k F R A,k K A Q,k K D O,k A T G,k I D S,k E K D,k L A A,k A K L,k I D G,k E E T,k A K K,k D G A,k I F G,k I F T,k D E F,k G K K,k G R E,k F E Q]),
  ([P E F G,P J M Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k L S K,k L T Q,k M A E,k M A I,k B J F,k E G D,k D F R,k E S L,k D D G,k D D L,k D D O,k D D R,k B L G,k B J E,k D B T,k D D J,k E S G,k E T E,k F T L,k F T M,k F T Q,k E F G,k D D B,k E L O,k K A S,k K A M,k M A J,k K A L,k K E B,k K K S,k E B S,k E Q A,k E S T,k D B J,k B G O,k E Q B,k K L D,k K F T,k F I S,k A M D,k I T I,k I L F,k K O D,k E E O]), ([P J M R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k L S K,k L T T,k M A G,k E B R,k E A S,k D D G,k A A R,k D D M,k D D O,k D B T,k D D J,k E T E,k G A M,k I A M,k G B L,k D D B,k D E M,k K L R,k E S S,k M A K,k D S D,k J T L,k K A Q,k K Q R,k F R S]),
  ([P R S T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k L S K,k L T T,k M A G,k M A I,k M A L,k E A S,k E G D,k A L M,k D D G,k D D L,k D D M,k D D S,k E E B,k E L I,k D D J,k E F D,k A Q F,k F T J,k G A L,k I J O,k D S D,k B O R,k L E J]), ([N M R S,P D E G,P I L M,P G I L,P F G K],[k A A B,k A A J,k A A Q,k M A M,k E A S,k E T B,k E T I,k K D R,k K E J,k A Q K,k G B B,k G B J,k A Q T,k B R Q,k A Q I,k J J R]),
  ([N Q S T,N G J O,P G I L,N E I L,N J Q S,P O R T,P J L R],[k K R S,k K R R,k K B L,k E D O]), ([N O S T,N M O R,P G I L,N E I L,P F G M,N F Q S,N K O S],[k A A A,k A A B,k A A I,k E M R,k E S S,k L B I,k J R K,k E D O,k K D G]),
  ([P J M R,P B D G,P D E L,P G I L,N J Q T,P D F Q,P D E G,P E G Q,N J Q S,P D E I,P F G K,P I L O,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k A E B,k B Q O,k B J F,k E M R,k B L G,k D O Q,k J T I,k D F R,k I A O,k A T K,k E S L,k E R Q,k E O I,k M A O,k F O R,k B Q D,k G G D,k F S A,k B O S,k F I L,k J T L,k F Q B,k K E K,k I D J,k I D O,k E T G,k D F G,k K R B,k K R D,k E B A,k E R T,k M A Q,k F G M,k J R I,k J R L,k M A R,k K S S,k K T Q,k E D M,k E F A,k K D G,k I Q I,k F Q M]), ([P I L R,P Q S T,P G I L,P O R S,P D M Q,P D E G,P B D G,P B E G,N J M R],[k A A B,k A A I,k A A J,k A A L,k A A Q,k K B F,k D O Q,k E A S,k D F R,k E S L,k A K O,k F O R,k G Q M,k I D I,k F Q M,k F R D,k A B S,k K D G,k K Q K,k F J A,k K B L,k I G Q]),
  ([P Q S T,P O S T,P F G K,P I L O,P G I L,P G I R,N A B D,P J K Q,N J Q T,N E F I,P O R S,P D M Q,N J M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k L E G,k E M R,k A M M,k D O Q,k E A S,k J T I,k A A R,k D D M,k D D O,k I B B,k E S L,k K S M,k D E L,k I A O,k D E B,k G G D,k M A T,k A R E,k D G I,k E D M,k E E A,k A D E,k K T Q,k L A B,k K G D,k K S S,k B O D,k F S L,k J M A,k J T L,k F J T,k D E Q,k F J R,k G Q Q,k K F G,k F E F,k K R E]), ([N Q S T,P B D G,P G I L,P D M Q,P B E G,P D E G,N J M R,N E I L,N J Q S,P J K Q],[k A A A,k A A B,k A A J,k A A L,k A A Q,k M A M,k E L R,k K R Q,k E M R,k D G R,k D O Q,k E T I,k B T O,k F A R,k D R G,k B O K,k L B O,k E D O,k K B F,k A K O,k F O R,k G L A,k E R M,k F R B,k F Q O,k K D K]),
  ([N A B D,P D M Q,P F G K,P D F Q,N E F I,P I L O,P G I L,P E G Q,N J Q S,P J K Q,P B O Q,P G I R,N J Q T,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k E M R,k A M M,k J T I,k A A R,k D D M,k D D O,k D D R,k D D T,k A L M,k I B B,k E S L,k E R Q,k D E L,k I A O,k A I K,k A L L,k D E B,k G G D,k G B J,k D E I,k M A S,k K E K,k M B B,k E T G,k F Q S,k K R B,k M A T,k M B A,k K J O,k D G I,k D T E,k E D M,k E D O,k E E T,k A D E,k I A T,k L B I,k I G J,k D E A,k A F K,k F O O,k F R D,k J R I,k K T S,k E B A,k F K G]), ([P K M Q,P Q S T,P M O S,P F J Q,P A B D,P B F Q,P D G K,P I L O,P G I L,P D E G,P F G K,P J K Q],[k A A B,k A A G,k A A J,k A A O,k B M K,k E A S,k F S J,k G D D,k G A L,k D E Q,k D J B,k J T L,k F E J,k E T O,k J R M,k I B M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P Q S T,P L R S,P D M Q,P F J Q,P A B D,P B F Q,P D G K,P I L O,P G I L,P D E G,P F G K,P J K Q,P B D Q],[k A A A,k A A B,k A A I,k A A O,k A A Q,k F D Q,k E M R,k E S L,k G D R,k K T Q,k M B E,k K T S,k A M G,k A M I]), ([P M Q S,P D M Q,N J Q S,P A B D],[k A A B,k A A L,k B R A,k F D G,k D K L,k J B B,k A F D]),
  ([N Q S T,P D G K,P F J Q,P A B D,P D F Q,P I L O,P G I L,P D E G,P F G K,N M Q S],[k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k E R M,k E S D,k E A S,k E S L,k G D D,k G A L,k G D R,k L D S,k D J B,k J T L,k D D B,k E T O,k F A G,k E S A,k I B M,k J R M]), ([N G J M,P D G K,P M R S,P F J Q,P A B D,P D F Q,P Q S T,P F G K,P G I L,P I L R,P I L O],[k A A B,k A A G,k A A L,k A A O,k K B F,k D F R,k F I L,k I D O,k D F G,k D J B,k F G M,k E T O,k J R O,k I B M]),
  ([P G J Q,P F G K,P G I L,P I L O,N E F I,P G I R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k A M M,k B L G,k A S S,k B E I,k B E L,k D G R,k D O Q,k E A S,k D K L,k E S L,k E T I,k D I F,k A T F,k B E G,k A Q J,k F M K,k G A T,k G B A,k I K D,k I K Q,k I M K,k I O M,k M A O,k A T E,k G B J,k A F F,k K E K,k A E R,k A F L,k E T G,k M B D,k F A R,k M B G,k D J R,k A L D,k M B I,k M B F,k E R B,k M B J,k A K M,k G A L,k A F D,k K Q K,k F D E,k K B L,k I G Q]), ([P G J M,N M Q S,P G I L,P J K Q,N G J Q,P D E G],[k A A A,k A A B,k A A Q,k M A M,k B F B,k B F F,k E M R,k E T I,k B M K,k D B F,k K T S,k K D K,k E R B]),
  ([P K M Q,P J M O,P A B D,N K M O,P B D F,N G J Q],[k A A A,k A A B,k A A G,k L K J,k B J F,k E O O,k B J E,k K A L,k E F G]), ([N M Q S,P D G K,P Q S T,P A B D,P G I L,N G J Q,P F G K,P D E G,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k M A M,k A I B,k K A Q,k E M R,k B L G,k D K L,k A L D,k E S L,k E T I,k D A E,k M A O,k G D R,k D B F,k E T G,k G E B,k B S O,k D R D,k M B L,k E L F,k J T L,k F B I,k I D J,k I D O,k E B D,k D J B,k A T O,k M B M,k E E E,k K T S,k K T T,k E R B,k E B A,k K B O,k K D K,k F B Q,k A T T,k I K S,k I M G,k F A A,k E B M,k I E F,k G I I,k J Q R,k I B K,k E T R]),
  ([P J M O,N B D I,P I L O,P Q S T,P M Q S,P A B D,P G I O,P O R S,P D E G,P D G K,P F G K],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E A S,k D K L,k I B D,k A L D,k E S L,k F B G,k A I F,k B Q E,k I D J,k I D O,k F O A,k G I L,k K T I,k D G F,k D J B,k G M A,k I B M,k G B D,k G L J,k A B J,k E T S,k K I Q,k A G T,k J S G,k D K I,k B D B,k I I O,k J E Q,k E D R,k D F D,k I E D]), ([P B D F,N F M Q,N G J Q,N O Q S,P J K O,P G I L,P J K Q,P A B D,P F J M,P D F M],[k A A A,k A A B,k A A Q,k M A M,k E T M,k F A D,k E M R,k E T I,k D O D,k B B B,k J M D,k J R F,k L A B,k K B O,k E R B]),
  ([P D G K,P Q S T,P A B D,N E F G,P I L O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k L E G,k A M O,k D S D,k D S E,k D S F,k D G R,k E A S,k D F R,k D K L,k I B D,k A L D,k F B B,k E S L,k A M M,k I B B,k J T I,k D S I,k D I F,k A E S,k A T K,k M B K,k K A Q,k M B O,k D A E,k D B K,k E T G,k D B I,k M B Q,k J T L,k A K M,k A T B,k F M J,k G A Q,k I B S,k A B S,k A F D,k K Q T,k G D I,k F J D,k F D E,k B T D,k I G Q,k D R D,k E L K,k K S D,k M B R,k F B M,k D J B,k I A S,k I G O,k I M S,k D S M,k K D D,k K G I,k E R B]), ([N I L R,N D G K,P I L O,P A B D,P F G K,P Q S T,N F J T,P J M Q,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k M A M,k E M R,k E M T,k A T K,k E S L,k E R B,k J R S,k K T S,k D J R,k F O A,k G G S,k G L K,k G M B,k B I R,k G K I,k I F F,k D K G]),
  ([P Q S T,P A B D,P I L O,N E F G],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M B S,k A M O,k D S D,k D S E,k B E I,k D O Q,k D K L,k E S L,k A M M,k B E G,k A E F,k D I F,k D F M,k D J R,k D S I,k I A J,k A B A,k F A O,k F A R,k F A S,k F A T,k G K L,k A J M,k A T K,k G G D,k A R F,k J T L,k E L S,k K D S,k A J O,k A T J,k D I O,k B Q E,k F L S,k F B T,k E T G,k A E L,k B A R,k K I Q,k M B M,k D O D,k E T O,k E T R,k E T S,k J L M,k M B T,k K B O,k K D G,k K D M,k A M D,k F M R,k J Q R,k I K T,k G L J,k G L K,k G L Q,k G M B,k A Q S,k I E E,k G K I,k D I S,k E E G,k D K I,k A G T,k J L L,k J E Q,k D L T,k D I L,k K T T,k I E D,k G G S,k E D R,k I J I]), ([N G J M,P I L R,P I L O,N E F G,P A B D],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M D A,k A M O,k D S D,k D S E,k D S F,k B L G,k B E I,k E A S,k D K L,k E S L,k A M M,k J T L,k K D M,k B E G,k D I F,k B Q E,k F B G,k D S I,k I D J,k A T K,k I D O,k M B K,k D G F,k A T J,k D J B,k K A O,k K A Q,k E T A,k E T E,k E T F,k G I F,k B A R,k D O D,k E T R,k J Q K,k J Q L,k K D K,k J E M,k K T G,k D I L,k F K F,k I D T,k K I O,k E D R]),
  ([P I L R,P A B D,P I L O,N E F G],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k M D A,k M D B,k A M O,k D S D,k D S F,k B E I,k D L S,k D O Q,k E A S,k D K L,k A M M,k J T I,k K D M,k B E G,k A G A,k F A O,k D I F,k D S I,k A F T,k D J R,k G A O,k M B K,k A F A,k K A Q,k K B O,k E T E,k E T F,k K R K,k K Q S,k F D L,k D S A,k J D F,k A L E]), ([P G J M,P O Q S,P A B D,P F G K,P D E G,P J K O,N D J Q],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B E I,k D O Q,k E A S,k I A M,k A T K,k E S L,k B E G,k I M D,k F F S,k G A O,k I B S,k A T B,k A Q L,k A L S,k K Q S,k D F F,k A M E,k E E G,k E L T,k I G Q,k I G T,k E L K,k D J B,k E T M,k F A D,k I E B,k J R E])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P A B D,N E F G,P I L O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M D A,k M D D,k A M O,k D S D,k D S F,k B E I,k D K L,k E S L,k A M M,k J T I,k B E G,k D I F,k D S I,k A T K,k M B K,k A T J,k E L R,k K A Q,k F B R,k E T F,k M D E,k J T L,k F B G,k F M O,k G I F,k I D O,k G M B,k B A R,k D J B,k G K I,k D O D,k G L J,k D K G,k E T R,k I E G,k J Q Q]), ([P L R T,P I K Q,P D E G,P J M O,N Q S T,N K O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A Q,k B J F,k E M R,k E A S,k E S L,k B J E,k L B D,k L B O,k E F G,k K T F,k K I E,k G B D]),
  ([P O Q S,P J M Q,P D E F,P Q R T,P G I L,P D E G,P J M O,P D E I,P F G K,P O R S,P D E L,P E L O,P B D G,P J K M,P B D M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k L E G,k G B Q,k D F R,k G T T,k I A O,k A T K,k E S L,k B T S,k E Q Q,k B Q D,k F I F,k F T A,k G G R,k G I F,k E T A,k M D F,k I D O,k A G I,k G R B,k G R G,k I F B,k A A R,k I E A,k D E T,k I E M,k D E Q,k F Q O,k G Q K,k D E O,k F F D,k G G J,k G G K,k E Q D,k B T D,k G R O,k E D B,k M D G,k E D O,k K D K,k K D M,k K T G,k J Q L,k F E E]), ([P D F J,P J Q R,P J K M,P B D G,P O R S,P J M O,P D E L,P E L R,P G I L,P I L R,P F G O,P F G M,P A D F,P J S T],[k A A B,k A A I,k A A O,k A A Q,k M A M,k F G E,k F G G,k A T J,k E S L,k K D M,k E T I,k J Q M,k J L M,k J L S,k I Q M,k K D G,k G R K,k G S G,k F T B,k F F F,k A G G,k D E T]),
  ([P I L R,P J M O,P D E L,P O R S,P B D M,P M R S,P E L M,P J K M,P B D G,P G I L,P F G O,P F G M,P A D F,P D E G,P Q S T,P Q R T,N G J M,N G J Q],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k I B O,k K B F,k K B O,k B E I,k E A S,k D F R,k E S L,k D D K,k B R S,k B E G,k F I L,k F I Q,k B R T,k I D J,k F Q F,k D G F,k K I K,k E F A,k M D J,k A K D,k I B L,k I O S,k F S O,k G I I,k G K J,k I S T,k F E G,k G S D]), ([N G J M,P F G K,P D E L,P B D G,P D E I,P G I R,N G J Q,P B D M,P G I L,P D E G,P D E F,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k M A M,k J T L,k K A Q,k E M R,k A S F,k B L G,k A L M,k D F R,k G T T,k I A O,k A T K,k B E J,k E S L,k D A E,k E E Q,k E T E,k M A O,k A L L,k M D F,k B Q E,k F I F,k G G D,k E T G,k A R T,k G G I,k D E I,k I D O,k I G J,k M D I,k D F G,k I E A,k E T F,k M D K,k A R E,k E D M,k E E A,k L A B,k K F I,k K A M,k L K O,k F T B,k G I I,k G R B,k G Q L,k I E M,k F S Q,k J L L]),
  ([P Q S T,N F M Q,P E L O,P D E L,P F G K,P B D G,P G I R,P I R S,P L R S,P M Q S,P A B M,P J K Q,N J M T],[k A A A,k A A B,k L E G,k F F M,k K S D,k E M R,k K G F,k L A B,k G T B,k J M A,k I E M]), ([N I L R,P B D G,P F G K,P J K O,N L O Q,P G I R,P M Q S,P J K Q,P G J M,N A B D,N E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k D T E,k E M R,k A M M,k A S S,k D O Q,k E A S,k A E D,k D D O,k D D R,k E E Q,k E S L,k E T D,k E R B,k I A T,k F O T,k F Q A,k I B S,k I A O,k D E A,k K R A,k A R E,k D G I,k E D O,k F O F,k F O L,k E E A,k A D E,k D F G,k K E L,k G L E,k B M S,k M D M,k L A T,k E T F,k L B O,k F G L,k F F K,k K Q S,k J Q T,k E L T,k D Q A,k G R Q]),
  ([N E F G,P I L O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D F,k A M O,k D M J,k D S D,k D S F,k B E I,k D O Q,k E A S,k A L M,k D F R,k E S L,k E T I,k D D M,k D D O,k D D R,k I B B,k J T I,k B E G,k A L L,k I A O,k D E B,k D S I,k D E I,k G G D,k M B K,k K A Q,k D A E,k E E Q,k E T E,k D A D,k E T G,k I G J,k E D K,k A F K,k J T Q,k M D L,k A K O,k B F B,k F O T,k I B S,k M B L,k K Q T,k K R A,k M D O,k K B O,k K D D,k K D E,k K D K,k K D M,k F I O,k K R K,k A T L,k I K R,k I L J,k F Q R,k D G F,k A E L,k K J M,k G L E,k F O M,k E F A,k F F L,k J R B,k G T D,k I Q M]), ([P F G K,P B D G,P E F G],[k A A K,k A A L,k A A O,k A M S,k A E D,k G T T,k A M R,k D D L,k A I E,k F B B,k A I D]),
  ([N K O Q,P B J M,P M Q S,N G J M],[k A A A,k A A B,k A A G,k A A I,k A A Q,k B J F,k E Q D,k E S L,k B J E,k E F G,k J T K,k B Q E,k F T A,k F T E,k E S I]), ([P J M Q,N G M Q,P E F G,P D E F,P B J M,P M Q S],[k A A B,k A A L,k A A Q,k M A M,k D F R,k E T I,k F I J,k F T D,k I D E,k E G S]),
  ([P D G K,P M Q S,P I L O,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k B J F,k E M Q,k E G D,k D F R,k A L D,k F B B,k F Q J,k G R B,k E S L,k E T I,k M D R,k B J E,k F Q O,k D D L,k D D R,k L A G,k E F G,k F T J,k M D T,k B D J,k M D S,k B Q E,k E L F,k B D E,k F Q L,k K L R,k E G G,k D A B,k E E Q,k E T E,k E T G,k I F J,k I F T,k F S T,k K Q T,k D E T,k F I M,k A B G,k L B B,k F F L,k E G I,k G T B]), ([N E F I,P D F I,P Q R T,P A B D,N G J T,N I J S,N D J M,N F I Q,N I M O],[k A A A,k A A B,k A A L,k A A O,k M A M,k D T J,k D T G,k B J F,k D K L,k D D K,k K O M,k B J E,k F D B,k D S T,k J B I,k I D R,k K O Q,k K M S,k K K T]),
  ([N J M Q,P D E F,P D F G,N G J M,N D G K,N Q S T,P I L O,N F G K,P K O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k E G E,k M D Q,k K A I,k B J F,k D Q E,k D K L,k I A L,k E S L,k F F R,k F T O,k F T Q,k A L I,k B G I,k I E K,k J K A,k B J E,k I E Q,k B Q E,k D Q D,k E A J,k A O K,k E F G,k B J O,k D F D,k A K J,k B D J,k K A D,k I E L,k B D E,k E D R,k K L R,k K A F,k E E Q,k E T E,k E T F,k I E J,k J O Q,k K F E,k D D R,k B D G,k E T J,k F B K,k D J D,k I J Q,k M E B,k G T S,k I D F,k E I F,k E I M,k J O S,k K I B,k K K O,k L B B]), ([P A B D,N F I M,N G J T,N K M S,N F I K,N Q S T,N G J S,N I M Q,P D E F,N F K L,P B D G,N A J M,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k M A M,k E I J,k D O B,k E J K,k G L K,k B J F,k E I E,k E M Q,k A S J,k E F Q,k I A L,k E S L,k E T I,k A G O,k B J E,k E T L,k K J J,k L A G,k I D B,k E F G,k D J G,k B I R,k E A F,k I J E,k I E S,k I J F,k E K G,k E A J,k D J I,k K I E,k J K S,k E D B,k E T E,k E T F,k L B B,k J O S,k K K O])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N K Q S,N F I M,N I M Q,N Q S T,N E F L,P K O S],[k A A A,k A A B,k B T F,k E M O,k E T F,k L B M,k J L A,k E A E]), ([P E F I,N G J S,N D G K,N Q S T,N I M Q,N G J T,P D E F,N F K L,P B D G,P D F G,P J M Q,N I K O,N K M O,N D J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k M A M,k A G R,k G T S,k I D F,k E M O,k E F J,k I A L,k E T I,k B A J,k E I F,k E I L,k E J K,k A S L,k I D K,k K I B,k M E F,k F M S,k E I B,k K I E,k M E E,k E D B,k D D R,k D D S,k K J D,k B G T,k I I R,k I E M,k E F E,k E E Q,k L A E]),
  ([P L O Q,N I K Q,N G J S,N D G K,P D F G,N Q S T,N D J M,P F I K,N E G L,N F J Q,P I L O,N K M Q,N G J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k M A M,k J L O,k K L T,k K A Q,k E M O,k E F K,k E G D,k E T I,k I D R,k A O T,k K I B,k D J D,k D I L,k L A E,k E T J,k I D K,k E F E,k D D S,k E D B,k I I R,k K J D]), ([N L O Q,N K M Q,N D J M,N E F I,P B D G,N D G K,P D E F,P I L O,P K O Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k M D Q,k B S F,k E T F,k B J F,k E G D,k A E D,k E E Q,k E T D,k E T E,k F T R,k I D E,k B J E,k F T O,k F T Q,k A G L,k D S T,k K J A,k G I A,k I E K,k I E M,k J K A,k B K K,k E A J,k D D R,k J O Q,k J O R,k E T J,k B D G,k F B F,k D J D,k I D D,k M E B,k E O R,k I J D,k K J J]),
  ([P D E F,N G J M,P M Q S,P I L O,P B D G,P K O Q,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M E A,k B J F,k B E I,k E A S,k E G D,k A E D,k A L M,k D F R,k I A L,k E S L,k E T I,k F T R,k B J E,k B E G,k A M Q,k F F R,k F T L,k F T O,k F T Q,k A G L,k I A M,k I B F,k E F G,k A K T,k E L R,k K A S,k K I S,k M E D,k A T G,k B D J,k K A M,k G A G,k F I J,k K I L,k I D E,k M E G,k D S T,k M E J,k J L O,k K A Q,k K L T,k M E I,k A O K,k D F T,k A K K,k I D R,k J K M,k K I E,k D F D,k G K K,k D J D,k K J J,k I D K,k F E S,k E T J,k K M F,k E B T,k D D R,k D E F,k L B Q,k G R E,k E E S,k I F G]), ([P L O Q,P A B D,P B D G,N B D F,N Q S T,P E F O,P E F L,N I K O,P D F I,P M Q S,N I J M,P I L O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k B K G,k K L R,k E F J,k B E I,k D O Q,k A E D,k D F R,k E T I,k B D J,k B E G,k F A R,k F A T,k I A M,k F I J,k K A Q,k K I L,k K I S,k A Q L,k A O T,k K L T,k D I O,k D I L,k I D R,k K I B,k I D K,k E I K,k L A E,k J F F,k E K T,k J G J,k K I E,k E E L,k L B Q,k E K K,k K M F,k F M S,k K J J,k G L K,k I J A]),
  ([N G J M,N Q S T,P K O Q,P B D G,P M Q S,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M E A,k M E K,k B J F,k B E I,k D O Q,k A E D,k A D T,k D D L,k D I A,k D I B,k D I E,k B J E,k B E G,k I A M,k F A R,k F A T,k E F G,k A Q L,k B D J,k K A M,k D I O,k B D E,k A I D,k J D T,k D J D,k M E L,k E K I,k E T F,k J E S,k K J A]), ([P G J M,P B D G,P E F G],[k A A B,k A A J,k A A K,k D O Q,k E G D,k F A O,k F T J,k D D L]),
  ([N L O Q,N Q S T,P B E F,P D E L,P I L O,P B D G,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A Q,k E T F,k M D Q,k B J F,k B T S,k B E I,k E G D,k E E Q,k E S L,k M E O,k B J E,k E T A,k B E G,k F R I,k F R L,k E F G,k M E A,k M E K,k E L K,k K J G,k A K J,k D F M,k E Q D,k M D S,k I F B,k I E J,k G R F,k G L B,k K I O,k J K B,k F F D,k E J L,k D S T,k G R L]), ([P L O R,P E I K,P D E I,N K Q R,P I L O,N I J Q],[k A A B,k A A L,k M A M,k K M E,k K M B,k D F R,k E S K,k I L A,k F I O]),
  ([N Q S T,P D E L,P D E I,P I L O,P B D G,P B E F,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M E Q,k B J F,k E B R,k E M Q,k E G D,k I A O,k E S L,k E T I,k M E O,k B J E,k B S A,k F D S,k F R J,k F R L,k E F G,k M E K,k D E O,k E L R,k K A S,k K A M,k E M G,k E S D,k F S B,k B G J,k F Q G,k K A L,k K J D,k E B S,k E O O,k M E R,k L D T,k E T G,k E E S,k E Q F,k I E M,k K J B]), ([P D J Q,P I L R,P D E L,N G J Q,N I J Q,N D G K,P Q S T],[k A A A,k A A B,k A A G,k A A L,k M A M,k B J F,k D F R,k D D I,k B J E,k F I R,k F I Q,k E F G,k K M L,k K B M,k E F A,k E Q L,k I Q E,k K F L]),
  ([P L O Q,N D G K,P D E I,N M Q S,N K Q S,N L O R,P D E L,N I J Q,N G J Q,P Q S T,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k M A M,k K A Q,k B J F,k E M R,k E S L,k E F O,k B J E,k K A S,k M E T,k E F G,k I L G,k A S A,k E F A,k K O A,k K T S,k I L A,k K A L,k E B S]), ([N K M Q,N D J Q,P D E L,P E L O,P B D M,P B D G,P Q S T,P E F G,P O R S,P D E F,N M Q S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k M A M,k M E O,k E K B,k E M R,k B E I,k E G D,k A L M,k E S L,k E T I,k E L G,k K T S,k B E G,k F T O,k I B F,k D B F,k A L T,k E F A,k A T G,k I D E,k I D G,k I S F,k E G S,k D G A,k G K K,k F F F,k G S F,k G S O,k I F B,k I S T,k K J I]),
  ([N D J Q,P A D G,P Q S T,P E L O,P D E L,P O R S,P B D K,P B D G,P E F G,P D E F,N M Q S],[k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k M E O,k A G M,k E A S,k A E G,k E S L,k E L G,k I K Q,k A L T,k K A S,k I F T,k I G J,k A F K,k A F J,k M F B,k G S L,k I L D,k E E D,k F T B,k K R D,k A G G,k F F I,k D E T]), ([N D G K,N M Q S,P I L O,P D E L,P Q S T,P B D K,P B D G,P D E F,P D E I,N L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k M D Q,k B J F,k E M R,k B T T,k B E I,k E G D,k D F R,k I A O,k E S L,k E T G,k E T I,k M E O,k B J E,k E T B,k B E G,k F T L,k F T O,k F T Q,k D B F,k E F G,k D F M,k K A S,k K I T,k A K J,k B S O,k D Q A,k B D O,k K L B,k B D F,k M F A,k E E Q,k M F D,k F I R,k M E T,k D O L,k E D M,k J T L,k K T S,k K R D,k K A L,k E O O])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N M Q S,N L O R,P Q S T,P D E L,P B D G,P D E F,P I L O,P B D K,P D E I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M F E,k B J F,k D F R,k E S L,k E T G,k F T R,k M E O,k A L D,k F Q G,k G R B,k B J E,k F Q M,k K T T,k E F G,k E G G,k F Q L,k E Q D,k J T K,k F I F,k F T B,k I D E,k E G Q]), ([P D J Q,P M Q S,N G J M,P I L O,P D E L,N G J Q,N D G K,N I J Q,P Q S T],[k A A B,k A A G,k A A L,k L E G,k M E T,k D F R,k D A T,k E F O,k F I R,k J T L,k B R A,k B Q K]),
  ([N I L R,P O R S,P I L O,P D E F,P D E L,N D G K,N G J M,N G M Q,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M A M,k M D Q,k B F D,k B J F,k E M R,k E F O,k E S M,k E G D,k D F R,k E R B,k B J E,k J T L,k K A Q,k B I R,k F T O,k L A B,k B D I,k F I F,k E E Q,k K A M,k I D E,k I E M,k J K D,k K J B,k D T E,k E I K,k G T S]), ([P L R S,N D J M,P D E I,N K O R,N G J Q,N K M S,P I L R,N O Q S],[k A A A,k A A B,k A A G,k K M Q,k B J F,k E M R,k I D K,k B J E,k L A B,k E B T,k E F G,k K A M]),
  ([P J M O,N I O R,N D J O,N A B D,N K O R,P I L R,P Q S T,P A D G,P D G M,P M Q S,P E F G],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k A L R,k L E G,k D B K,k F I D,k B J F,k E M Q,k E G D,k A A R,k D D L,k D D O,k D D R,k A L M,k D R M,k E S L,k E R I,k D A T,k D B I,k B J E,k F T L,k F T Q,k I A L,k I D E,k A L L,k B Q A,k B I R,k B Q K,k K K T,k D E K,k E G S,k J K R,k D E I,k F T E,k E G Q,k B R A,k M F J,k B Q S,k G L B,k E F A,k B Q G,k F F I,k I R I,k I S S,k F F E,k G S M,k E K E,k E Q D,k G R M,k J K B,k D G A,k D S T,k G K E,k G R L,k G S K,k E J L]), ([P E L O,P M Q S,P Q S T,N G J M,N D J O,N A B D,P I L R,P E F G,P O R S,N D G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k B J F,k B E I,k E G D,k D D L,k D D R,k E S L,k B J E,k B E G,k F T L,k F T O,k F T Q,k I E M,k E F G,k D F M,k K L J,k K J B,k B D J,k B D L,k B I R,k B D E,k G J D,k K I Q,k I F B,k B J R,k M F K,k M E T,k I F T,k J T K,k A L T,k E Q D,k K A I]),
  ([N L O R,N A B D,P I L O,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k B J F,k E G D,k A A R,k A E D,k D D L,k D D O,k D D R,k A L M,k E T G,k M E O,k B J E,k I A M,k F T K,k F T L,k F T Q,k I A L,k A L L,k E F G,k E B I,k E L K,k D E K,k E A B,k D E I,k B D J,k M E S,k B D E,k L E F,k M F F,k G J D,k K L J,k M E A,k B J R,k M F I,k M F G,k A M B,k M F L,k E E Q,k J K S,k K A J,k I D E,k A L T]), ([P M Q S,N F G M,P I L O,N A B D,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M E A,k M F M,k B J F,k E M O,k B E I,k E G D,k D D L,k D D S,k E T I,k M E O,k D A E,k B J E,k K T O,k B E G,k F T L,k F T O,k F T Q,k I A L,k E F G,k M E K,k A K T,k K A Q,k K I S,k B D J,k K L J,k A K K,k K L T,k K T L,k B D E,k J K S,k D E F,k K I B,k K L R,k E A E,k L A F,k F T D,k L B R,k E F F,k G R E,k K I F,k I R G]),
  ([N F G M,N A B D,P I L O,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k M A M,k M D Q,k M F M,k M F O,k B J F,k E M O,k E G D,k D D L,k D D O,k E S L,k E T I,k E G T,k B J E,k F T L,k F T O,k D B F,k B G J,k E F G,k K A S,k K T L,k K J D,k B D O,k K A L,k B D F,k E B S,k M E R]), ([N A B D,P B D G,P I L O],[k A A B,k A A G,k A A K,k A A L,k M A M,k M D Q,k M F M,k M F Q,k D D L,k D F R,k M E O,k A S K,k F T T,k I D E,k B D E,k E M I,k K M A,k F I L]),
  ([N M Q S,N G M Q,N E G K,P E F G,P F G M,N F G K,P A B D,N K M R,N G J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k M A M,k E L G,k B J F,k E M R,k D K L,k K G O,k E S E,k B J E,k F B I,k B S S,k D B B,k E F G,k I D E,k E B E,k K D J,k D I B,k B G K,k E Q L,k K T S,k K G Q,k E K O,k J I K]), ([N Q S T,N D J M,P A J M,P B D G,P M Q S,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A Q,k M D Q,k B J F,k E S L,k M E O,k B J E,k M E M,k E F G,k E Q D,k E S I,k J T K,k F M O]),
  ([N D J M,P F G M,P B D G,P I L O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M F R,k A S K,k B E I,k D O Q,k A E A,k A E D,k D K L,k A T J,k A O B,k I D E,k M D R,k M E O,k B E G,k F A Q,k F A S,k A F M,k I A M,k I D J,k A O A,k A O M,k D I B,k B D E,k E L K,k E L S,k G Q I,k A Q L,k F B T,k A I G,k A I Q,k D I O,k F B E,k G L K,k I T J,k M F S,k M F T,k F O A,k B Q A,k K L R,k J F O,k E K I]), ([P F G M,P B D G,P I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M F R,k M G A,k E L B,k A S K,k A E D,k D K L,k M E O,k F B B,k F A M,k I A M,k A F D,k F B G,k F B I,k F B J,k F B K,k B D E,k A F B,k J T L,k E L G,k K M A,k A O T,k M D S,k E T G,k D I L,k K A I,k K M J,k I E L,k D O O,k E D R,k K A F]),
  ([P D J M,P M Q S,N D G K,N E G L,P I L O,N G J M,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M A M,k B J F,k D F R,k D K L,k B J E,k F I J,k A F D,k F B G,k F B J,k F B K,k E F G,k A F B,k J T L,k A K J,k B D J,k M D S,k A O T,k B D E,k K A I,k D I L,k K M A,k I E L,k E T G,k E D R,k K M J,k K A F,k D O O]), ([N J M Q,N I M S,N D J M,N B D F,N D G I,N G J M,N E G K,P D F I,P Q R T,N G J T,P A B D,N I M O,P K O Q,P I L O],[k A A K,k A A Q,k M A M,k D O M,k I J Q,k K A I,k E R D,k B D E,k B Q E,k B J T,k K L R,k I G B,k M E B,k D A E,k E K I,k E J L,k E T G,k J E S,k K A F,k D I B,k I D F,k I E I,k J O T,k E A J,k D J K,k I J S])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P L O R,N L Q R,N G M Q,N E G M,N D G M,N B D F,N F G M,P I L O,N I J S],[k A A A,k A A B,k A A K,k A A Q,k M A M,k D A B,k E B O,k D K D,k K O J,k E L B,k J K S,k K B A,k M F O,k E L A,k D J I,k F A M,k B D D,k I J F,k J G I,k E A F,k D I E,k I A E]), ([P K O Q,P M Q S,P B D G,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M E A,k M F R,k M G B,k B J F,k E L B,k E M Q,k D O Q,k E G D,k A E D,k E S L,k E T I,k M E O,k B J E,k F A M,k F A R,k F B A,k A G L,k I A M,k B E J,k M E M,k E F G,k E T J,k M G D,k D B K,k D D F,k K L J,k B D J,k I D J,k D B I,k B I R,k E G S,k B D E,k K A R,k K K O,k K K T,k J K D,k B J T,k L A G,k D J D,k M G E,k F M S,k A D O,k G L K,k G K S,k I E T,k I J D,k A Q S,k M E B,k D I S,k A I G,k M G F,k D K S,k E T G,k I J J,k E K I,k J F D,k D I B,k I B T,k I E S,k J O T,k E A J,k D J K,k I J G]),
  ([N G M Q,P J M Q,P A B D,P B D G,P E K O,N F G M],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k E G S,k B E I,k A E D,k E S L,k E T I,k B E G,k I A M,k B I R,k F M S,k A Q L,k G L K,k D I O,k I F A]), ([P M Q S,P B D G,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M D Q,k M F R,k M G B,k M G G,k B J F,k B E I,k D O Q,k A E D,k E S L,k M E O,k E E G,k E Q D,k B J E,k B E G,k F A Q,k F A T,k F B A,k I A M,k E F G,k E L K,k A Q L,k J T K,k D I O,k B Q A,k M G I,k F B E,k K L J,k I F A,k E S I,k K J G]),
  ([P E F L,P D E M,P A B D,N G J Q,P M R S,P F L R,N M O R,N E G M],[k A A B,k A A I,k A A L,k A A Q,k J J O,k J I O,k D K L,k E S L,k K F Q,k I L I,k F B R]), ([N K O Q,N E G M,N F G L,N B D F,N D J O,N D J M,P A B D,N G J Q,N G J S,P G M O,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k D R L,k B J F,k E L B,k E M M,k E M R,k E G K,k B E I,k D K L,k B T E,k E S F,k E S L,k B J E,k K A K,k K T M,k A Q R,k A S T,k B E G,k E S J,k D B F,k B S G,k E F G,k E T B,k B A O,k A Q L,k K J I,k D R S,k E O R,k K T S,k B D J,k D J G,k D I O,k E K O,k E R B,k K A R,k K I M,k A K F,k A J B,k E J J,k B J S,k M G K,k E O M,k D I B,k F B T,k I D F,k D S T,k I D R,k D J D,k A S G,k J M S,k K B O,k I L T,k A M D]),
  ([P O R S,P D E F,P D F K,P K O Q,N E G L,N M Q S,N D J M,N G J Q,N G J S,P G M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k K J I,k B J F,k E M R,k D K L,k B G F,k E S L,k B J E,k K J B,k K A S,k E F G,k B S J,k E J T,k E O O,k K A M,k I D G,k K A L,k L K O,k D T O,k K T S,k D D O,k D I L,k I L R,k E R B,k A O T,k F B Q,k K B O]), ([P D E F,P K O Q,N B D F,N K Q R,P I L O,N G J Q,N E G L,N M Q S,N D J M,N G J S,P G M O,P J R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k M D Q,k B J F,k E M O,k D J B,k B E I,k E A S,k D F R,k B G F,k E S L,k E S K,k B J E,k I A S,k B E G,k A M Q,k K A S,k D B F,k E F G,k A T G,k G A I,k K A M,k D J G,k M G M,k E Q E,k E T G,k K B T,k J O G,k K M E,k K T L,k F I O,k D J D,k K A L,k I L L,k E I F]),
  ([N O R S,P E F I,N G J Q,N K Q R,P I L O,N M Q R,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k B J F,k E M O,k D K L,k E S L,k E S J,k E S K,k E T G,k B J E,k A E E,k K A S,k K B T,k K M E,k K T L,k E F G,k F S I,k K A L,k J I A,k E I F]), ([P G M O,N D J M,N G J S,N G J Q,N K Q R,P I L O,N M Q S,P J R S,N D J O,P A B D,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k I G M,k B J F,k B E I,k E G D,k I A M,k B G F,k I D J,k E S L,k E S K,k A G L,k B J E,k B E G,k K A S,k D B F,k E T J,k I A S,k E F G,k M G L,k K A M,k M G O,k D I A,k J D T,k M G Q,k D J D,k K J B,k K J I,k E I K,k E O O,k I D R]),
  ([N K O R,N I J Q,N G J Q,P I L O,N G M O,N E G M,N E K O,P G K Q,N G J T,N F I O,N M Q S,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M A M,k E E I,k B J F,k D F R,k A Q O,k E E G,k L D T,k B J E,k E B A,k K L B,k E F G,k A O R,k B D L,k K A M,k K K Q,k E I K,k D L Q,k D T I,k I A A,k D D L,k D I B,k A B D,k J F D,k J J K,k E K I,k E K O,k K A Q,k E A O,k K M L,k K O A,k F F I,k G S S]), ([P F I K,P E F I,P I L R,N I J Q,P G K Q,N G J T,N M Q S,P M O R,N F L O,N K Q R,P D E I,P I L O,P E F K],[k A A B,k A A K,k A A L,k M A M,k A O G,k D K L,k I A A,k M E R,k D D L,k B D A,k E K K,k E K O,k L D T,k K M L,k K L B,k F B R,k K O A,k I L A]),
  ([N K M Q,N M Q S,P K O R],[k A A A,k A A B,k A A Q,k M A M,k K T T,k E M O,k E T I,k E T G,k D B F,k K T L]), ([P E F I,N G J Q,P I L O,P F I K,N I J Q,P G K Q,N G J T,N M Q S,P M O R,N K Q R,N G M O,N E G M,P E I K],[k A A K,k A A L,k A A O,k A A Q,k A O I,k J F E,k I A A,k A Q O,k D I L,k D I B,k A O Q,k J F D,k E K I,k M G T,k K A Q,k E A O]),
  ([P B D G,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M F R,k M G B,k M G J,k B J F,k B E I,k D O Q,k E G D,k A E D,k D K L,k E S L,k E T I,k M E O,k E G T,k B J E,k B E G,k F A Q,k F A R,k F A S,k F A T,k F B A,k A G L,k I A M,k E L G,k B G J,k F B E,k E F G,k E L K,k K A S,k E L S,k E T J,k A Q L,k F B I,k K J D,k B D J,k B D O,k F B M,k D I O,k K A R,k B D F,k M G R,k D Q B,k I E T,k I F A,k J K D,k A Q S,k D J D,k D I S,k I F D,k A I G,k J F E,k M G S,k D I L,k M I A,k K A L,k E B S,k E I F,k M E R,k M I B,k E T G,k D T G,k D T I,k K M M,k K O G,k F B R,k I L M]), ([P K M Q,P G K Q,P J M Q,N E F I,P I L O,N G M O,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k B G K,k M D Q,k M I D,k B J F,k A M M,k B E I,k E G D,k D I A,k D F R,k D K L,k E T I,k B J E,k D I F,k B E G,k F T L,k F T S,k E A L,k A G L,k D J R,k J K D,k B D O,k A E K,k I M E,k D F T,k B D F,k D J D,k F I O,k G K B,k K M B,k F B I,k F B R,k E T G,k K M M,k K R D,k D T I,k I G B])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N D J M,P I K M,N G M O,N B D F,P D E F,P F I K,P I L O],[k I D R,k M D Q,k D J D,k I D E,k J K D]), ([P D J M,N E F I,P I L O,P J M Q],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k M D Q,k M I D,k E A S,k D I A,k D F R,k D K L,k E S L,k A M Q,k F B I,k F I F,k G A F,k G K B,k J K F,k D F T]),
  ([N F I L,N E F I,N M Q S,P I L O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k D F T,k D L B,k D M K,k M D Q,k M I D,k B J F,k B E I,k E G D,k D K L,k E S L,k E T I,k A F O,k A G M,k G K B,k B J E,k B E G,k F J G,k F J I,k F J J,k F J K,k F J L,k D B F,k A F M,k D S T,k D J R,k E L G,k E L K,k K A S,k E L S,k A E I,k F B I,k F B M,k F B T,k D J D,k I D E,k I T Q,k I D R,k E G S,k B S O,k E O O,k E O R,k B G J,k M G R,k M I E]), ([N E F I,N M Q S,P I L O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M I D,k M I I,k A M M,k B E I,k E G D,k D I A,k D K L,k E S L,k E T I,k I A T,k D I F,k B E G,k F T J,k F T K,k F T L,k F T M,k F T O,k D B F,k A J J,k A G L,k D J R,k E L G,k E L K,k K A S,k E L S,k D E B,k A J L,k M I G,k J K I,k F B M,k F B T,k I D E,k I T M,k J K D,k B S O,k M G R]),
  ([N G J Q,P A B D,P I L O,N M Q S,P G M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M I D,k M I J,k B J F,k B E I,k D F R,k D K L,k B G F,k E S L,k E T I,k B J E,k B E G,k A B D,k A E E,k B I R,k K A S,k D B F,k E F G,k D J R,k A B F,k B F E,k B G J,k A L D,k B Q D,k F B I,k G E E,k I M G,k F B M,k I G G,k M G Q,k F B Q,k F B R,k F K O,k G E F,k B F M,k B F O,k E O O,k E L S,k J E K,k M G R,k D I F]), ([P G J S,P G I L,N G J O,N F I L,N J Q S,P O R T,P A B D,P B D Q,P D F G],[k A A A,k A A B,k A A J,k E M R,k B E O,k E G D,k B O K,k J D I,k F D Q,k K R S,k L B O,k K B L,k E J G]),
  ([N I L R,N K O S,P D G M,P G M O,N K M O,N F I L],[k A A A,k A A B,k E J F,k E J G,k E M R,k K T Q,k L B I,k G E G]), ([P A B D,N G J O,P G M O,P D F G,N F K L,N B D G,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k B E R,k B E T,k A E K,k B J F,k E M R,k A M O,k B E I,k E G D,k D K L,k B G F,k E S L,k E T I,k B E J,k B J E,k B E G,k A E E,k A E F,k F B G,k E F G,k D J R,k F S G,k I D L,k A L D,k G D R,k J E A,k F I B,k I M G,k I O K,k D J D,k A F F,k F B R,k F D M,k M B G,k J A R,k J A S,k J A T,k E S E,k B S B,k E O O,k E R T,k E I T,k I D R,k I D S,k J E K,k M I K,k E I K,k D F K,k D I F,k F T L,k M I L,k G B F,k D I B,k K I D,k M I M,k K B L,k K I K,k K R S,k E K O,k F D Q,k J I O,k J D O]),
  ([P G M O,P E F I,N B D G,P E F G,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k B J F,k E M M,k B E I,k E G D,k D F R,k E S L,k E T I,k B J E,k B F T,k B E G,k G F I,k D B F,k E F G,k D J R,k A T A,k A T K,k A T Q,k G D R,k I B I,k E J R,k D G L,k A T G,k B Q D,k F L B,k B E T,k M I O,k F I F,k D D L,k D E B,k I A A,k I D S,k E I F]), ([N A B D,N M Q S,P E F I,P E F G,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A B B,k D E B,k D E D,k B J F,k E G D,k D D L,k D F R,k E S L,k I B B,k B J E,k F T J,k I A A,k G D R,k D E S,k E F G,k E I F,k F S R,k I D S,k M I A,k F I F,k E I K,k J T K]),
  ([P D J M,N M Q S,P A B D,P E F G,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k E M O,k E M R,k E A S,k E G D,k D K L,k E S L,k E T I,k A M Q,k A E F,k A F D,k F B I,k D B F,k A G S,k I A Q,k F D E,k E J S,k E L G,k K Q I,k A R F,k E T M,k F T J,k B S S,k D I O,k D J B,k D I B,k D R E,k A I M,k I G S,k B M K,k E L K,k K T L,k K T S,k F B M,k E T G,k E K O,k K Q K,k J I T,k I R Q,k K Q J,k E E M]), ([N L R S,P D E G,P O R S,P J M O,P A B D,N G M O,P E F L,P G I L,N M Q R,N L O R],[k A A B,k A A L,k M A M,k D K L,k E K O,k E R B,k B D A,k K D G,k K D K,k J F D,k K R D,k I K S,k F B R]),
  ([N F I K,P E F L,P A B D,P D F G,N G M O,N M Q S,N F I L,P G K O,N B D G,N D J M,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k B G G,k D K B,k E I K,k B J F,k E M R,k B E I,k D K L,k E S J,k E T I,k D Q Q,k E I F,k A K M,k B J E,k B S B,k B E G,k A E F,k D B F,k B E S,k E F G,k D J R,k I D L,k I D S,k J T K,k D J M,k J E B,k D I F,k M I T,k K T Q,k K T S,k I M E,k A F F,k F B R,k F B S,k K R D,k K S S,k E M E,k K D G,k M I L,k E J G,k K I D,k L B I]), ([P F I K,P O R S,P A B D,P J M O,P D G K,P G K O,P E F I,N E J M,N E J O],[k A A B,k A A I,k A A L,k A A O,k A A Q,k J E J,k J F S,k D K L,k E S L,k E Q D,k G D R,k I M F,k E O O,k F B R,k K R D]),
  ([N K O R,N M Q S,P E F G,N B D G,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M I Q,k M I R,k B J F,k E B R,k B E I,k E G D,k D K L,k E S L,k E S J,k E T I,k D K B,k B J E,k A O F,k B E G,k A E F,k D B F,k A L B,k E F G,k D J R,k A G S,k I A Q,k G D R,k I B R,k I B A,k A R F,k M I S,k B A O,k D I O,k D R K,k I D L,k A J B,k B Q D,k J E A,k A I Q,k F B M,k J E I,k D M Q,k E G G,k A L G,k I G G,k A L F,k A J E,k A I S,k M J B,k E I F,k M J A,k I D S,k D I B,k G Q A,k F T L,k D L D,k K A L,k I D G,k E K A]), ([P L O R,N D J M,P I L O,N K M R,N G J R],[k A A A,k A A B,k A A G,k M I D,k K M D,k K D S,k B J F,k D J M,k B J E,k I D S,k E F G])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N M Q S,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M I D,k M I J,k B J F,k E I E,k B E I,k E G D,k D F R,k D K L,k E S L,k E T I,k M I R,k M J D,k B J E,k B E G,k A E F,k M I A,k E F G,k D J R,k A B L,k G F F,k F G T,k G D R,k I B R,k I M E,k A T I,k D G L,k D M Q,k F K M,k M I S,k A F F,k F B R,k A B O,k J E A,k F D M,k D F I,k J A O,k J A R,k J A Q,k M J E,k E G L,k E T G,k K R B,k J F L,k J T I,k D I I,k D F K,k A B K,k I A B,k G D M,k I F M,k E I F,k E A Q,k I A A,k B K A,k K M R,k D F B,k J D K,k J E R,k F D Q,k E K K,k K R S]), ([N J M O,P D G I,N D J M,P M Q R,P Q R T,P A B D,P D G K,N I K M,P O R S,P E F G,P F L O],[k A A B,k A A G,k A A J,k A A K,k A A O,k D K M,k I G F,k E F I,k E G D,k A E F,k E F R,k I F R,k K M R,k A R L,k B G Q,k J B M,k D I S,k B D R,k F D B,k A I Q,k K T G,k J F O,k I J T,k D I B,k E F T,k F T O,k K O M,k B D G]),
  ([N E F L,N F I L,P E F G,N B E I,P F I K],[k A A B,k A A J,k A A K,k A A L,k A O K,k E G D,k D I B,k D E O,k I A A,k F D S,k D L B]), ([P D G I,N D J M,N K M Q,P F L O,P E F G,N L Q R,P O R S,N I K M,P D G K,P A B D,P Q R T],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k E I G,k E O R,k A J J,k D K L,k I B B,k A L D,k E S L,k D A Q,k M J G,k A J K,k I A T,k A E F,k D L K,k A L B,k B S I,k B Q E,k F M R,k K R D,k I D O,k I A Q,k B K L,k K T G,k G L M,k F B R,k A R F,k E Q D,k F D B,k D I O,k I M F,k J B M,k E G G,k K M R,k J B S,k E F R,k I M B,k E D R,k E J L,k G R I,k G R J,k M J I,k D E R,k J E S,k J F Q,k I D J,k G L R,k G K D]),
  ([N D J M,N I K M,P A B D,P I L O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D F,k M I D,k M J F,k B E I,k E G D,k D K L,k E S L,k E T I,k B E G,k A E F,k D B D,k D J R,k I A Q,k A L D,k G D R,k G D T,k G E B,k I B R,k A R F,k A K M,k A L B,k B K L,k E I F,k E O O,k E O R,k K L T,k K M D,k I D L,k D I O,k B J I,k E Q D,k E K I,k E T E,k D A D,k E T G,k A J B,k E O K,k M J J,k A I Q,k D J M,k D J O,k J E I,k J E B,k J T L,k D G L,k D I F,k B Q A,k F M R,k K R D,k I D J,k K T G,k G L M,k G M A,k F B R,k F D B,k F L F,k A B K,k A B O,k I M F,k K I Q,k E B A,k J E S,k J K A,k J B S,k D F B,k D F I,k M J I,k I A A,k G R I,k D T I,k E D R,k I L O]), ([P D E F,N J M S,P O R S,N I O R,P I L O,N G K O,P F I K],[k A A L,k A A O,k M D Q,k M I D,k I A A,k A G M,k F T R,k D T I,k A G L,k E G G,k J K A,k A E K,k K Q T,k D J D,k I F L]),
  ([N I K M,P A B D,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k M I D,k M J F,k M J K,k B J G,k B E I,k D F R,k D K L,k E S L,k A L O,k B E G,k F I J,k A E F,k A F D,k F B G,k F B J,k F B K,k F B L,k D J R,k K L R,k K L S,k K Q A,k I A Q,k F D G,k B J Q,k K M A,k E K I,k B K J,k E I F,k A R F,k E O K,k E T G,k E Q D,k D I O,k K M J,k I O I,k A I M,k I M O,k M J L,k A D T,k D I A,k D I B,k D J B,k J F K,k B O B,k K Q S,k K Q T,k E T F,k E G G,k J J J,k J J K,k K S D,k I M S,k E J Q,k E K O,k K G F,k K M I,k D J Q,k E F O,k I B B]), ([P D G I,N O Q S,P L R S,P G I O,N D M Q],[k A A B,k A A G,k A A L,k I O G,k I B B,k K O I,k E F O]),
  ([N K O R,N J M T,P I L O,N D M Q,N J M S,P K O Q,N I K R,P E F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k M A M,k M I D,k B T B,k B K S,k E O E,k B E I,k E G D,k D K L,k I A L,k D R D,k E F R,k K Q S,k B E G,k A E F,k A D T,k D I A,k D J R,k I A Q,k D J B,k I O I,k A R F,k I M R,k E G G,k D I O,k I M S,k I M O,k J J J,k J J K,k E J Q,k E K O,k M J O,k D J M,k D J Q,k K A Q,k K G F,k E T F,k K S D]), ([P G I L,N J M S,P K O R,P I L O,N G M R],[k A A J,k M A M,k K E G,k J T I,k E T G,k K Q T]),
  ([P L O R,N J M S,P I L O,N I K Q],[k A A A,k A A Q,k M A M,k K M E,k D A E,k E T I,k K L Q,k K R A]), ([P E F L,P F I K,P I L O,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k M I D,k M J F,k M J M,k B J F,k E G D,k D F R,k D K L,k I A L,k E S L,k E T I,k B J E,k A B D,k A E E,k A E F,k A D T,k D I A,k D B D,k E F G,k A B F,k I A Q,k D J B,k G F J,k J E J,k A R F,k I A S,k A F S,k A I R,k F K R,k D I O,k A F R,k A I Q,k A I M,k A F A,k F B K,k F B L,k J E A,k F D E,k F D G,k F D J,k D J D,k J A D,k I I A,k I O B,k J A G,k B F G,k E Q D,k M J S,k M J Q,k E G L,k E T G,k M J R,k K Q T,k D J M,k J F K,k J F L,k I F M,k E K I,k E K K,k D I I,k E F R,k K A A,k L B A,k G A J,k K O B,k K R A,k F D L,k K S D,k B L A,k K O T,k E A R,k J D D]),
  ([P D G I,P F I K,P I L O,P A B D],[k A A B,k A A G,k A A J,k A A K,k A A L,k M A M,k M D Q,k M I D,k M J F,k M J M,k M J T,k A J J,k B E I,k E G D,k D K L,k J J S,k D I B,k I D R,k B E G,k F T J,k A F D,k F B J,k F B K,k D J R,k B D E,k A F B,k F D G,k K M A,k M D S,k E T G,k I O I,k K M J,k M J L]), ([P F I K,P A B D,P I L O],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M D F,k M I D,k M J F,k M J M,k M J T,k M K A,k B E I,k E G D,k D K L,k E S L,k A M T,k D I B,k D J M,k B E G,k D A S,k D I I,k F T J,k D J R,k A G L,k J T L,k A L D,k A E K,k B Q K,k F B G,k B R A,k M I F,k F B R,k I M G]),
  ([P D E F,P J M O,P D G K,P O R S,P I K M,N D J M,N I M O,N B E F,P D F I,P E F I],[k A A A,k A A B,k A A G,k A A L,k A A O,k A G O,k I D F,k B J F,k I A L,k I D K,k E J J,k B J E,k D E K,k F M R,k D L G,k E F G,k G M A,k I D S,k G K F]), ([N J S T,P G I L,N F I L,N G M Q,P D E G,P J M O,N K O Q,P I K Q,P J M Q,P Q R T,P M Q S],[k K T G,k K T I,k K D K,k M D G,k E J G])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P I L R,P E F L,N G O R,N D J Q,P D E G,P G I L,N G J S],[k A A Q,k M A M,k K I K,k K D M,k E K O,k I K T,k J I Q]), ([P J M S,P A B D,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D F,k M I D,k M J F,k M J M,k M K B,k B J F,k E M R,k B E I,k E A S,k E G D,k D K L,k E S L,k E T I,k B R A,k B J E,k B E G,k G E R,k A E F,k F B K,k D A S,k D B D,k B R Q,k F B R,k G F B,k B A G,k D M S,k D S T,k E F G,k D J R,k B E J,k B Q J,k G F E,k B D J,k G I R,k I D S,k A L D,k I D L,k F B O,k K A R,k M J E,k D J M,k G Q A,k I M G,k D R M,k E T G,k J E B,k J T L,k K A Q,k D I F,k B Q A,k M K D,k E K I,k E T E,k I D J,k D I B,k D G F,k J E S,k J F D,k A L G,k G E D,k I M F,k F K J,k B T D,k E B D,k E I M,k M K E,k F D B,k F K F,k J B O,k J B R,k M K F,k E J F,k E J G,k L A B,k L B O,k G J O]),
  ([N I L R,P I K Q,P A E G,P E G M,N J M S,P J O Q,N K O Q,N F I L],[k A A A,k A A B,k A A G,k D T E,k E J F,k E J G,k B J F,k E M R,k E F O,k A M O,k B J E,k L A B,k L B D,k B D I,k L E F,k K R I,k L B O,k F K K,k K J K]), ([P G I L,P A B D,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k M D F,k M I D,k M J F,k M K B,k M K G,k B J F,k B E I,k E A S,k E G D,k D K L,k E S L,k E T I,k A S D,k B R B,k B J E,k B E G,k A E F,k D B D,k B Q E,k B A G,k D G L,k D J R,k D L L,k D M Q,k I A Q,k J T L,k A R F,k A Q G,k A T D,k F T J,k G Q O,k D I O,k F L I,k F L J,k D I B,k F D E,k F D G,k F D J,k A I M,k K B A,k K E G,k M J R,k I G S,k I M R,k J A D,k J E B,k E T E,k E T G,k B T D,k E G G,k E L K,k E L S,k D I F,k E I M,k A L G,k I O I,k F B T,k I G R,k D G F,k M K I,k K B O,k A M D,k K R K,k F D L,k J B T,k J D G,k M K F]),
  ([P A B D,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k M I D,k M J F,k M J M,k M K B,k M K G,k M K J,k B J F,k E I E,k E M Q,k E G D,k D K L,k E S L,k E T I,k A S I,k D J M,k D M M,k B J E,k A E F,k D S T,k E F G,k I A Q,k F G O,k G D O,k I D S,k A R F,k L A G,k A F D,k D I O,k E G O,k F D E,k F D G,k A I M,k I G S,k I I B,k I O F,k E L K,k B A J,k E I M,k M J S,k E J L,k K R A,k E T G,k I O G,k B O B,k J G M,k K L Q,k E F R,k D I I,k E K I,k K M J,k A B K,k J F K,k G A D,k D F B]), ([P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M D Q,k M I D,k M J F,k M K K,k B J F,k E G D,k A L M,k D F R,k E S L,k E T I,k A B B,k D D L,k D E B,k D E D,k D E E,k G K B,k B J E,k F T J,k I A L,k I B F,k A J J,k I B B,k G D R,k E F G,k D G D,k A J R,k I A T,k D E S,k B D J,k I J M,k D F T,k B D E,k I A A,k E I F,k F S S,k I D S,k F I J,k K A D,k K L R,k E I M,k E T E,k K R A,k L B B,k F I M]),
  ([N F I K,N K M O,N E F L,N I K Q,P J M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k E I F,k D M T,k D T A,k E I M,k E M O,k E M Q,k E F K,k E G D,k D I B,k E T I,k E F M,k E Q Q,k A J K,k I A T,k A M O,k I B B,k J K T,k E I T,k E J B,k F T O,k D G B,k D L E,k K I B,k K J D,k G K K,k G Q A,k L A F,k L A G,k L A S,k E F F,k E A F,k F F B,k A S B,k G R B,k I I R,k I I S,k D D S,k D J I,k E T J]), ([P F G K,P D F J,P D E L,P L O R,P M Q R,N I L Q,P A B D,N A J M,N D J M],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k M A M,k E M O,k E M Q,k I B A,k A T K,k G G E,k I D O,k E T I,k B A O,k A T J,k D Q R,k D F G,k D J B,k A D O,k G L S,k E T R,k G L J,k G K T,k J Q G,k J Q S,k L A F,k L A G,k I I L,k E R I,k E D K,k J J M,k I A D,k D F E]),
  ([P B D F,P M Q R,P I L Q,P D I L,P D F J,P A B D,N A J M],[k A A Q,k M A M,k E T R,k G L J,k E T I,k I I M,k J Q S]), ([N F G K,N J M Q,N E F L,N D J M,P A B D,N G M Q,N D F I,N G L O,N G K O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k M A M,k D K O,k A T M,k D M R,k D S J,k E M Q,k E A A,k E G D,k D I B,k E T I,k A T R,k E T J,k F T O,k F T Q,k I D E,k D J E,k D J I,k J K Q,k I J R,k E R G,k E A F,k L A G,k L D A,k K K T,k K K B,k L D K,k F D B,k J B K]),
  ([N J M Q,P A B D,N D J M,N G J M,N E F L,N D F I,N G J Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k D O R,k B F E,k E M O,k E M Q,k D I B,k B E J,k D O A,k E Q Q,k K A G,k A O L,k B S A,k K A J,k A M M,k K A I,k D I F,k M K R,k I A M,k F T R,k I D O,k E B I,k D S E,k D J B,k K A F,k B M A,k E R G,k E R I,k L A F,k J Q G,k E T R,k D O D,k F L O,k G K L,k D J R,k D J T,k J B D,k I K A,k F A L,k E B K,k J T E,k L D A]), ([P L O R,P F G K,P A B D,N D J M,P D E M,P J K M,P J M Q,N K M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k M A M,k M K L,k E M O,k A T K,k I D O,k D A E,k E T I,k K T L,k A T J,k D J B,k F M S,k G I J,k G L J,k G M B,k B A R,k A G T,k G K I,k D O D,k D K F,k E T R,k M K Q,k J Q S,k M K O,k J G E,k D I R]),
  ([N A J M,N F J S,P F G K,N I K Q,N E G K,N F J T,P M Q S,N L O R,P A B D,P B D F,P J K M],[k A A B,k A A Q,k M A M,k M K L,k G L J,k A D O,k E T I,k E Q Q,k G K O,k G K S,k D K S,k I I I,k I I Q,k J Q O,k J S G,k E B D,k E Q K,k J Q I]), ([P D F J,P F G K,N E G K,N I K Q,P M Q S,P J M Q,N L O R,P A B D,P B D F,P J K M,P F L O],[k A A O,k A A Q,k M A M,k E T Q,k E T R,k E T S,k E T I,k J O D,k M L A,k F M S,k F O A,k B S O,k E Q K,k E B D,k J Q I]),
  ([P F G K,P J M Q,P A B D,N D J Q,N I K Q,P M Q S,P J K M,N E F L,N D J M,P D E M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k M A M,k M K L,k B M J,k A I O,k E M Q,k B E I,k D O Q,k A T K,k G G F,k I D O,k E T I,k E F M,k E Q Q,k I D L,k B E G,k A T J,k M K T,k D J B,k B S A,k J E B,k E A B,k E Q S,k D I F,k I D J,k M L B,k A K D,k D O D,k B A R,k G I D,k F M A,k G I L,k E B D,k G K L,k E Q K,k D J R,k I K G,k J B E,k E B A,k F A L,k L A M,k J T F]), ([N L O R,P A B D,N I K Q,N F K O,P M Q S,N D J M,N F G K,N E F L],[k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k E A B,k B E I,k E G D,k D I B,k D K L,k E T I,k E Q Q,k E Q S,k B B L,k B E G,k J K L,k D M Q,k D S I,k E T J,k F T O,k F T Q,k I D E,k D J G,k K I S,k K J D,k J K S,k J L G,k K L J,k I D G,k E Q K,k D T O,k D T R,k L A M,k J B J,k K K D,k F D B])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P A B D,P M Q S,N I K Q,N E F L,P J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k B R A,k E M O,k E M Q,k E A A,k B E I,k E A S,k E G D,k D I B,k D K L,k E S L,k E T I,k E F M,k E Q Q,k B E G,k A E F,k F B K,k F B R,k B S A,k I A Q,k A R F,k D I O,k A I M,k I L E,k J E B,k D I F,k G A O,k G A T,k B E J,k K A S,k A R R,k M K M,k D I S,k I A A,k D T D,k I A T,k M K S,k M L D,k A T I,k D M Q,k D S I,k A T G,k E T J,k F T O,k F T Q,k I D E,k I K L,k D J E,k D J F,k D J G,k K I S,k A S Q,k I L R,k K I R,k M L E,k K T L,k K J J,k E I A,k J K O,k J K Q,k J K S,k B L T,k E R G,k D J I,k E R I,k K T G,k L A F,k F D B,k K K T,k J B K,k D B I,k L D K,k E R A,k E A F,k J B L]), ([N B J M,N G M Q,N E I L,P F I L,P D E O,P B D F,P D F G,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k M A M,k M K L,k G R A,k E M M,k E M Q,k E D F,k E G D,k E T I,k E F M,k J K O,k B F T,k F O G,k F O I,k E D K,k G R D,k K I G,k K J F,k L A G,k I I T,k K K T,k E F D,k L D K]),
  ([N F G K,P D E O,P B D G,N E I L,P J M S,P M Q S,P F I L,P B D F,P A E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k M A M,k M K L,k E M O,k E D F,k A S R,k B E I,k E G D,k E T I,k E D G,k E D J,k E F M,k D O D,k J J T,k B E G,k D B D,k F O K,k D M Q,k D S I,k F O G,k G K K,k K I G,k K I S,k K T L,k K J J,k M L G,k F E R,k F F A,k F F B,k J L D,k L A S,k E D K,k F E M,k J M M,k L D K,k G Q F,k E F D,k I I J]), ([N F J S,P D E O,N D G K,P L O R,P F G K,P K R S],[k A A A,k A A B,k A A O,k M A M,k J Q J,k E M O,k J Q G,k I Q F,k L A F,k E F F]),
  ([P M Q S,N I K Q,P J M S,N E F L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k B R A,k M L F,k E M O,k E A S,k D I B,k E S L,k E T I,k E F M,k D D M,k D D O,k D D S,k I B B,k G A O,k G A T,k I A O,k D E B,k K A S,k A R D,k D G G,k E D G,k E D J,k M K M,k E D R,k L B R,k I A A,k A D D,k D T D,k I A T,k D E A,k M L I,k A T K,k F J M,k G G F,k A T J,k D S E,k K T L,k K A F,k F T D,k G I J,k G R B,k G R G,k B A R,k M L J,k D E Q,k D L R,k F E E,k K T G,k E F D,k E Q J,k I I R,k G G M]), ([N Q S T,P I L M,N I J Q,N M Q S],[k A A B,k A A G,k A A J,k A A K,k M K L,k E O L,k E T A,k E A S,k E F M,k G F M,k K A O,k D I F,k G A T]),
  ([N A B D,P F Q S,P L O R,P D E O,P F G K,N I J Q,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k M A M,k M K L,k E M O,k E M R,k D D M,k D D O,k A L M,k E F M,k B S B,k I A O,k A L L,k M I A,k E D F,k D E I,k B G L,k F S J,k M A O,k M L L,k D E Q,k G G I,k G G O,k F E J,k L A I,k G S B,k E F F,k I S R]), ([P K M S,P B D G,P J K M,P L O R,P D E O,P F G K,N I J Q,N M Q S],[k A A B,k A A J,k A A O,k B S T,k D O Q,k F S K,k J R G,k J L K,k A E J,k M L M,k E T O,k G K L,k D O D,k F L L]),
  ([N D G K,P D E O,P L O R,P F G K,N I J Q,N M Q S,P K R S,P F J S,P D E F,P J M S,N I K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k E O S,k E M O,k D O Q,k E S L,k F S J,k G G A,k G G D,k D E Q,k D J R,k D Q Q,k M L O,k E Q B,k L A F,k B R K,k E F F,k B R J,k I Q F,k F E E,k J R J,k D L R,k M L M,k F L L,k G K L]), ([P D G K,N I K M,P J M S,P F G K,P K M Q,P M O R],[k A A B,k A A G,k A A L,k A A O,k M K L,k F Q G,k G D D,k I K F,k J L K,k E F M,k D J B,k I B B,k D E B,k E T O,k F A G,k F A I,k I B M,k J R G,k J T A,k E Q B]),
  ([P L O R,P F J S,N M Q S,P F G K,P D E F,P J M S,N I K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k B J J,k E M O,k E M R,k D O Q,k E S L,k E T I,k G G A,k B S B,k G G D,k M I A,k D Q Q,k K T K,k B G L,k B K M,k G D D,k J L K,k G G M,k M L R,k D J B,k B L B,k D J R,k E Q L,k M L Q,k D D S,k E T O,k G K L,k D O D,k F L L]), ([N L O R,P F G K,P J M S,N I K Q,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k E M R,k B E I,k D O Q,k E S L,k B L K,k E D G,k B E G,k G G D,k E R B,k I A O,k D Q Q,k K T S,k D D O,k B K M,k G D D,k J L K,k E O O,k D J B,k M L R,k E T O,k D J R,k D O D,k G K L,k F L L]),
  ([P F G K,N I K Q,P J M S,N M Q S,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k M A M,k M L T,k E M O,k E M R,k A T K,k E S L,k E T I,k M L S,k B S B,k A T J,k G G D,k B B J,k J Q G,k M I A,k K T K,k B A R,k B S S,k B K M,k G D D,k J L K,k D O D,k B T M,k M L R,k D J B,k B L B,k E T O,k E Q L,k D D S,k M L J]), ([N A B D,N D G K,N G J Q,N G J S,P E F G,N M Q S,N E F I,N I J Q,N G J R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k E M O,k E A S,k E G D,k D D L,k D D O,k D D S,k A L M,k E L S,k E T I,k D T D,k E F M,k A M Q,k I A O,k A L L,k D B F,k G A I,k D G G,k E D F,k E D G,k E D J,k D E I,k A D D,k J O F,k K A O,k M L L,k K T L,k L B R,k G K K,k E T B,k L D I,k K I T,k E F F,k I Q F,k I S R,k K F L,k G S L,k F F I]),
  ([P O R S,P L O R,N B D F,P A B D,N F G O,P J K S,P F L M,N G J S,N M Q S],[k A A A,k A A B,k A A L,k K J E,k L D I,k E M O,k D K L,k A T R,k L A I,k D J I,k B O K,k I L S,k F B R]), ([P L O R,P D F K,P D E F,P F I O,N K Q R,N G J Q,N B D F,P A B D,N F G O,P J K S,P F L M,N G J S,N M Q S],[k A A B,k A A I,k A A L,k A A O,k A A Q,k M A M,k A S M,k M M D,k D K L,k E S L,k E R I,k E S J,k K A S,k J M R,k K B Q,k M I A,k F B Q,k I K M,k I L Q,k D T M])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N D G K,N M Q S,N E F L,N F K L,P E F G,P D F G,P J M S,N E F I,N I J Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k A M T,k B R D,k E M Q,k E M R,k E A A,k B E I,k E G D,k D I A,k D K L,k E S L,k E T I,k D T D,k E Q Q,k B E G,k G B T,k F T L,k F T M,k F T O,k F T Q,k B Q D,k D B F,k I A T,k B S A,k D J R,k B E J,k K A S,k E L S,k M M B,k B M R,k E T J,k F B I,k F B M,k F B T,k D J E,k D J G,k I D E,k I G K,k I T D,k E G S,k B G J,k F B E,k K J D,k M M E,k B L K,k E A B,k E Q R,k E Q S,k E R B,k M G M,k K T S,k D Q B,k I F E,k L D T,k D J J,k K L B,k A T S,k J Q D,k K F O,k F B R,k I K M,k I L Q,k D T M]), ([P A B D,P D G K,N M Q S,P D E F,P D F K,P F L M,N D F I,P E F G,P D F G,P J M S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A M,k M K L,k A G M,k B R D,k E M Q,k E M R,k E G D,k D K L,k I B R,k E S L,k E T I,k E Q Q,k I A M,k E T J,k F T L,k F T M,k F T O,k F B I,k B M R,k B Q D,k D B F,k B S A,k D J E,k E L S,k I D E,k F B M,k F B T,k I G K,k I T Q,k B S O,k M M E,k B L K,k E B I,k E Q R,k E R B,k M G M,k K T S,k E G Q,k F G T,k I M E,k F B R,k K F O,k K R D,k D F Q,k I G I]),
  ([N I K Q,N E F L,P J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M L K,k B J J,k E M O,k E A A,k B E I,k E G D,k D I B,k E S L,k E T I,k E F M,k B E G,k M M A,k D B F,k I B B,k A T I,k D M Q,k D S I,k A T G,k F T L,k K A S,k M K M,k I A A,k D T D,k M M F,k I A T,k A J L,k M M G,k D D O,k D E B,k I A O,k F Q G,k E D G,k K T L]), ([N G J Q,N D G K,P D E O,P I K Q,P D E I,N K M O,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A L,k M A M,k M K L,k B J F,k E M O,k D F R,k I A O,k E F M,k B J E,k E D F,k E D G,k E D I,k E D J,k B D I,k K A O,k K T R,k L B R,k E T A,k L D I,k K A L,k E F F,k E B S,k I Q F,k I L A,k K F L,k F I R]),
  ([N M Q S,P D E O,P J K S,P D E F,P I K Q,P D E I,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k M A M,k M K L,k E M O,k B E I,k D O Q,k E A S,k E G D,k A E D,k A L M,k I A O,k E F M,k B E G,k A L L,k D G G,k E D F,k E D G,k E D I,k E D J,k I B G,k K T R,k L B R,k A D E,k F Q G,k B O M,k D F M,k F K D,k K D R,k D A A,k K E A,k M M J,k F A R,k F G R,k F T L,k I K D,k D E I,k B O K,k D S I,k L A I,k L B M,k A J M,k E F F,k A E O,k I Q F,k F O O,k J R J]), ([P K M Q,P M Q S,P D E F],[k A A B,k A A J,k A A O,k B E I,k E G D,k G G F,k K I S,k B E G,k F T O,k D S I]),
  ([N A B D,N E F L,P I K Q,P J K M,P J M Q,P J K S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k B J F,k E M O,k B E I,k E A S,k A A R,k D D L,k D D M,k D D O,k D D S,k A L M,k E T I,k E F M,k E Q Q,k B J E,k B E G,k D E K,k I A O,k I B B,k I B G,k B D I,k D G G,k E D G,k E D J,k D E B,k G I S,k A D E,k L B R,k M M K,k L B J,k M M L,k B K O,k K T L,k F T D,k G I J,k K T G,k G R B,k B A S,k F K F,k D T L,k K I B,k K I F,k K J J,k F R R,k L A F,k M L J,k E F F,k D S I,k I R G,k G R F,k G R E,k J K M,k J K S,k D S T,k D G B,k G K E]), ([P M Q R,N B D F,P A B D,N E F L,N F G M,P I L Q,N G J S,P J M Q],[k A A B,k A A G,k A A L,k A A Q,k M A M,k M K L,k E T I,k B L I,k E F M,k F M S,k K J J,k G J B,k I B B,k J K O,k J K S,k E A F,k D T D,k D J I,k D L E,k I J F,k G Q A,k G L K]),
  ([N F G K,P M Q S,N D J M,P A B D,N E F L,P J M Q,N D J Q,P I K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k M K L,k B J F,k E M O,k E M Q,k A S R,k B E I,k E G D,k D I B,k E F M,k E Q Q,k B J E,k B K I,k B A Q,k B E G,k M M L,k B S A,k B D I,k B A O,k D M Q,k D S I,k E T J,k F T O,k F T Q,k I D E,k D J G,k K I E,k M M O,k I L R,k E G S,k E K A,k K T L,k K L J,k I D G,k E Q S,k D T O,k L B Q]), ([N K O R,P J Q S,P A B D,P D E F,P F G K,N E G K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K L,k E B A,k E O E,k E M Q,k B E I,k D O Q,k D K L,k G T T,k E Q Q,k B E G,k F B R,k D F S,k B S A,k I M F,k J L L,k D J R,k F J Q,k G K L,k D T L,k F L R]),
  ([P M Q S,N E F L,P J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M K L,k B R A,k M L K,k B J F,k E M O,k E M Q,k E A S,k D I B,k A L M,k D F R,k D K L,k E S L,k E F M,k E Q Q,k B J E,k B K F,k B K I,k M M L,k A L L,k A E F,k B S A,k B D I,k B K R,k B E D,k J T Q,k B S I,k D Q R,k I A Q,k B D Q,k B O J,k A R F,k D I O,k A I M,k J E B,k D I F,k G A O,k K A D,k F I J,k M M M,k I D J,k F B R,k I L E,k M M Q,k A R R,k I D O,k M M R,k D I S,k D J B,k M K T,k L J R,k D Q K,k E D G,k E Q S,k A L K,k J G S,k L A M,k L B Q,k J B F,k J Q I,k F A L,k E T R,k J T F,k I B K]), ([N K M Q,N M Q S],[k A A A,k A A B,k M A M,k M K L,k M I A,k E M R,k B S B,k K T S,k B L K,k E R B]),
  ([P F G K,P O R T,P J M S,P A B D,P K M Q,P L R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k E M R,k D O Q,k D K L,k A T K,k G D D,k G F F,k J L K,k E S L,k G G B,k F B K,k A T J,k D J B,k A M O,k G G D,k E T O,k A M M,k D Q Q,k K T Q,k D O D,k D I F,k B A R,k F L L,k G B E,k G K L,k D J R,k I K F,k F A G,k F A I,k J R G,k J R M,k J T A,k I G G,k L B A,k E B A]), ([N L O R,N E F L,P J M S],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k M A M,k M K L,k E A B,k M M S,k E A A,k B E I,k E G D,k D I B,k B L K,k E D G,k E I T,k E Q Q,k E Q S,k M M T,k B E G,k E R B,k A O J,k I A O,k I A T,k J K J,k D D O,k M O A,k A T I,k D M Q,k D S I,k A T G,k E T J,k F T L,k D J G,k B D F,k M M G,k M M F]),
  ([N F G K,P D E F,N M Q S,N K Q R,P L O R,P A B D,P J K S,P F L M,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M K L,k M M T,k B J F,k A S R,k B E I,k E G D,k E S L,k E F M,k B J E,k B A Q,k D O D,k B E G,k B D I,k B A O,k L K B,k D S I,k D J G,k F T L,k F T O,k G A B,k K A L,k K A S,k M M E,k E I F,k D J E,k I A A,k I A T,k D T D]), ([N E F L,P J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M M I,k M M S,k M O B,k B J F,k E M O,k E A A,k B E I,k D O Q,k E A S,k D I B,k D F R,k D K L,k E S L,k E T I,k E F M,k B R D,k M M T,k B J E,k K T O,k B E G,k A E F,k B Q D,k B G L,k B D I,k I A Q,k B I A,k G I S,k A R F,k D I O,k A I M,k J E B,k D I F,k G A L,k G A R,k B E J,k B M R,k M M M,k A B D,k F B I,k M O D,k F E L,k G D D,k G G D,k J L K,k A G F,k D J B,k K T K,k A G E,k E T O,k L K J,k D O D,k B E T,k D O E,k F L L,k G K L,k D J R,k D K B,k I K F,k M L R,k A L B,k F A G,k F A I,k B K E,k F D D,k J R G,k J T A,k M A O,k A F I,k L A S,k J R O,k D K T,k I R O])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P D G K,P K M Q,N E G K,P A B D,P L O T,P L O R,P J K S,P E F O],[k A A A,k A A B,k A A L,k A A O,k M A M,k E M O,k D K L,k I M E,k L B R,k A F F,k F B R,k B O K,k L A I,k L B M,k E L A,k F D Q,k J I L,k J D L]), ([P K M Q,P A B D,P E F O,N E G K,P L O R,P I L M,P L O T,P J K S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k M A M,k M K L,k M O F,k E M O,k A Q E,k B E I,k D O Q,k E A S,k D I G,k D K L,k E F M,k L B R,k A R G,k B E G,k B O M,k A R F,k D J R,k G B B,k D I O,k F A R,k F A T,k K D R,k K A O,k K I S,k E T B,k L D I,k K I T,k E L A,k J I L,k J J G,k K F L,k I L D,k F B R]),
  ([P F O Q,P B D G,P A B D,P D E M,P M Q R,P E F O,N E J M],[k A A B,k A A J,k A A Q,k M A M,k J G Q,k D O Q,k E T I,k F A T,k F M S,k K J J,k G L K,k J G I,k A I G]), ([P B D G,N F I L,P M Q T,P A B D,P D E M,P M Q R,P E F O,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k M A M,k M K L,k M O I,k E M O,k E I R,k D O Q,k E F M,k E I S,k E I T,k B D D,k E K S,k F A T,k F B A,k B B S,k E L A,k K I G,k L A F,k K K T,k D B I,k L D K,k E K M,k E J D,k K I J]),
  ([N Q R T,P D G K,P E F O,N E G K,P L O T],[k A A A,k A A B,k A A Q,k M A M,k E M O,k E K S,k E T I,k L B J,k J G F,k G E E]), ([P J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O E,k E M O,k E M Q,k E M R,k B E I,k E G D,k D K L,k E F M,k E Q Q,k I A L,k B E G,k A E F,k I B B,k B S A,k D D L,k D G T,k D I A,k D I E,k I A Q,k F B K,k G E R,k A R F,k B E J,k D I O,k B M R,k I D L,k J E A,k J E B,k B A M,k E I R,k E I T,k E J B,k D I F,k E J L,k B S B,k L B R,k I D J,k B O M,k M O G,k F B T,k B S F,k K T L,k L A K,k I T K,k A R R,k D I S,k A I Q,k M O J,k D J O,k D J R,k K A F,k M O K,k K T G,k F D B,k J B M,k J B Q,k L A F,k J I L,k E L A]),
  ([N O R S,N E G K,P D G K,P E F O,P M R S,P M Q R,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O L,k D B B,k E M O,k A Q E,k E A S,k D I G,k D F R,k D K L,k I B D,k F B B,k E L A,k E R I,k E T I,k E F M,k B R I,k B R B,k B D D,k J I L,k J J A,k B M A,k I B B,k I R L,k D J O,k A B S,k A F D,k K A F,k F J B,k F D J,k F F S,k I M J,k I T S,k D F A,k E L S,k J D T,k B O L,k E J B,k B M S,k L B R,k L A S,k J D E,k F D L]), ([P K M S],[k A A J,k A A O,k M O L,k K E O,k B M S]),
  ([P O R S,N E G K,P A B D,P E F O,N K M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k M A M,k M K L,k M O L,k M O O,k E M O,k E M Q,k E M R,k B E I,k D I G,k D K L,k E T I,k E Q Q,k L A F,k B E G,k I A M,k L A G,k B L K,k E I T,k E B I,k E R B,k J D T,k K A A,k K T Q,k D I A,k B Q K,k I A L,k I F O,k E A F,k A F D,k F B I,k B B S,k B M K,k I M J,k K T S,k F D G]), ([P D E F,P F O R,P E F O,P A B D],[k A A B,k A A L,k A A Q,k M A M,k J A L,k D K L,k B D D,k E T I,k I K O,k F D M,k A F F]),
  ([N E G K,P D G K,P E F O,P A B D,P J K S],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O O,k E M O,k I B D,k E S L,k G D R,k M O Q,k E L A,k E Q R,k M O R,k D I A,k J D T,k E J B,k L B R,k M O F,k B T A,k K T L,k M O M]), ([N F I L,P G I O,N G K Q],[k A A A,k A A B,k A A J,k A A Q,k M A M,k M K L,k M O L,k M O O,k E M O,k E T I,k B A M,k E I T,k E J L,k L A F,k J T R,k E J M,k K R A,k K D F]),
  ([P D G K,P E F O,P A B D,P J K S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O O,k M O S,k E M Q,k D K L,k F B B,k E T I,k E F M,k E Q Q,k A E F,k L A G,k I B B,k I A Q,k D J O,k A R F,k D I O,k A I M,k J E B,k D I F,k F G A,k G B E,k I A M,k I D J,k M M T,k E B K,k A F D,k B I J,k F D G,k I M L,k I M M,k M O T,k A O E,k J E A,k D F A,k F T R,k I A L,k J K L,k A O O]), ([P E F O,P J K S,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O L,k M Q A,k B J F,k B E I,k D O Q,k D K L,k E S L,k E F M,k B J E,k B E G,k A E F,k B D I,k D J R,k I A J,k F A O,k F A R,k F A S,k A R F,k K A S,k E L S,k D I O,k B R F,k A I D,k K B E,k M O Q,k E Q L,k E L A,k K F B,k J I L]),
  ([N G I O,N D F I,P A B D],[k A A B,k A A G,k A A J,k A S O,k D M O,k E G D,k A S M,k E T J,k D J E]), ([P B D G,P G I O,P I O R,P A B D],[k A A B,k A A J,k M A M,k M O L,k D O Q,k F A O,k F A S,k K B G,k E L S,k B R F])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N G J M,P G I O,P I O R],[k M A M,k M O L,k K B G,k E L J,k B R F,k D B M,k K R T]), ([P G I O,P I O R,P A B D,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k M A M,k M O L,k M Q F,k M Q E,k B E I,k D L S,k E A S,k E G D,k D K L,k B M A,k E T I,k B E G,k A G A,k G Q J,k A T D,k F T J,k J T R,k D J R,k A F T,k A K M,k A T B,k A M O,k D S I,k K R A,k A F A,k F B I,k A M M,k K D F,k B M K,k D I F,k M M T,k I B S,k F D G,k I M K,k I M S,k K B Q,k D J B,k E T M,k F A D,k I I D,k J R F]),
  ([N O R S,P J K S,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O L,k M O O,k M Q B,k E M Q,k D O Q,k E G D,k E M L,k E R I,k E T G,k E T I,k E F M,k D I E,k B J D,k L A G,k I B B,k I A L,k M Q G,k E A A,k E A F,k A S O,k B D T,k D J O,k D M O,k D S E,k M Q D,k A T R,k F A O,k F A S,k F B B,k E T J,k F T R,k I A T,k E L S,k D J I,k E J D,k B R F,k I I S,k K A E,k K B J,k B R B,k M O D]), ([P B D G,P J M Q,P F L O,P L R S,P D E F,P A B D],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M O L,k M O O,k E M R,k D O Q,k D K L,k E S L,k B R B,k D Q T,k F A R,k G K L,k F B I,k K T S,k K A S,k F L L,k K T Q,k D O D,k D T L,k B Q K,k L K B,k G A F,k I G E,k J Q A,k D J J]),
  ([N G J M,P L R S,P G L O,P F L O,P D E F,P A B D],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k M K L,k M O L,k E M R,k E M S,k D K L,k E S L,k E Q Q,k K F D,k K E T,k K A J,k F B I,k M Q J,k D J R,k D K A,k G D R,k I G I,k K T Q,k B Q K]), ([P D F G,P B D M,P A B D,N J M T,N E F G,N G J R,P O R S,N D J Q,N D M Q],[k A A A,k A A B,k A A J,k A A L,k A A Q,k M A M,k M K L,k M O L,k M O O,k E M O,k B E I,k D K L,k I A S,k E L S,k E T I,k E Q Q,k L A F,k B E G,k D S K,k D S L,k D S M,k F B T,k B L K,k E Q S,k D S I,k K A A,k B I J,k E R B,k I L J,k I T L,k K R A,k I L K,k K G I,k B I F,k D S O,k K S D,k D S R,k B F J,k K K J,k K R J,k J D A,k F D L]),
  ([P J K S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k M A M,k M K L,k M O O,k M Q B,k M Q I,k B J F,k E M O,k E M R,k D O Q,k E A S,k E G D,k D K L,k E F M,k E Q Q,k D I E,k L A F,k L A E,k I A L,k B L K,k E D G,k E Q S,k E A B,k B J M,k E R B,k A O J,k E O M,k A M M,k D I F,k G B B,k I A M,k E B I,k K A A,k M Q K,k A T D,k F A O,k F T J,k G A L,k G A Q,k I B S,k I D I,k A T B,k B M K,k A F D,k K T S,k F D G,k I M K,k I O J,k A E T,k D K A,k D K S,k K F O,k F B R,k M Q L,k D F G,k D J B,k F G J,k E T M,k F A D,k F A E,k M B R,k D O D,k I I F,k D R A,k J R D,k J S O,k L B Q]), ([P G J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k M A M,k M K L,k M O O,k M Q M,k E M O,k D O Q,k E A S,k E G D,k D K L,k E F M,k E Q Q,k D R G,k F A O,k A E F,k I B B,k B T Q,k I A Q,k A E S,k D J O,k D J Q,k B T R,k A R F,k D K F,k K E L,k B O O,k D I O,k E J Q,k I R J,k K B B,k A I M,k E R B,k E R I,k J E B,k J I S,k K E R,k L A F,k D I F,k D I A,k I A M,k I B S,k F T J,k E B I,k D S M,k G D G,k J M B,k D J B,k F A A]),
  ([N B D G,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k M A M,k M K L,k M O O,k M Q M,k M Q O,k E M O,k D K L,k E F M,k D R G,k A E F,k I B B,k B T Q,k I A Q,k D J O,k D J Q,k B T R,k A R F,k M Q F,k K E L,k B O O,k D I O,k B L J,k E R I,k E J Q,k A I M,k E R B,k L A F,k J E B,k J I S,k D I F,k D I A,k I A M,k I A L,k E B I,k E A B,k M Q K]), ([P O R S,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O O,k M Q M,k M Q O,k M Q Q,k E M O,k E M S,k E Q Q,k K M G,k A E D,k F B B,k L A F,k K E M,k B L J,k I A M,k E I T,k E R B,k A Q L,k E B I,k D I O,k K A J,k A I D,k J D T,k D I A,k I A G,k M Q J,k E A B]),
  ([P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k M A M,k M K L,k M O L,k M O O,k M Q M,k M Q O,k M Q Q,k M Q R,k B J F,k E M O,k E M Q,k E M S,k D O Q,k E G D,k E S L,k E T I,k E F M,k B E O,k D R G,k A E D,k F B B,k E L A,k E Q R,k E R I,k B J E,k K E M,k F A R,k F A S,k L A G,k B E M,k B T Q,k I A M,k B M A,k M Q E,k B D I,k K A S,k E L S,k B T R,k A Q L,k E B K,k A S O,k D M O,k M Q D,k B R F,k B I I,k D I O,k K E Q,k E T J,k I A K,k A I D,k L J G,k D T D,k J I L,k B Q S,k D I E,k K T L,k G T S,k K A L,k E I F]), ([N G J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k M A M,k M K L,k M O L,k M O O,k M Q S,k E M O,k E F M,k E L J,k D D O,k D D S,k I B B,k D B M,k I A O,k D B Q,k E D G,k B R I,k L A F,k K B F,k E F F,k A R E,k I Q D,k E E A,k K E S]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k M A M,k M K L,k M O L,k M O O,k M Q S,k M Q T,k E M O,k E M Q,k B E I,k E A S,k E G D,k A L M,k E T I,k E F M,k D D L,k D D M,k D D O,k D D S,k B E G,k L A G,k I B B,k F T J,k G A L,k I B G,k I B S,k I A O,k D E B,k A M O,k D S E,k D S I,k A R D,k D G G,k E D G,k E D J,k E D K,k D T D,k A D E,k L A F,k L A S,k L B R,k J T Q,k I A T,k G L E,k E D S,k E F F,k B M K,k K R A,k D E A,k K T L,k K D F,k F O M,k F F L,k J R A,k G T B,k I Q F])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 9 10 11 <;> first | rfl | exact absurd hv p6⟩
  have he7 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p8.1⟩
  have he9 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p8.2⟩
  have he10 : EvalCl fn [N G K M,N L O R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 5 8 10 <;> first | rfl | exact absurd ⟨N G K M, by simp, hv⟩ hne), (by cases hv : fn 9 11 13 <;> first | rfl | exact absurd ⟨N L O R, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N G K M] := ⟨N G K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 8 10 <;> first | rfl | exact absurd hv p10⟩
  have he12 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3.main
