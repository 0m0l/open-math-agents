import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1785 original clauses, 354
learned clauses, 11253 unit-propagation hints, max 95 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [N I L Q], [P E F G], [P F I L]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D I, .m3T A B D I, .m1T A B D J, .m1F A B E F,
  .m2T A B E F, .m3T A B E F, .m1F A B F J, .m2T A B F J, .m3F A B F M, .m3F A B L Q, .m1F A D E F, .m2F A D E F,
  .m3F A D E F, .m3T A D E K, .m1F A D F G, .m1F A D F I, .m1F A D G I, .m1F A D I K, .m3F A D I M, .m3F A D I Q,
  .m3F A D L Q, .m3T A E F G, .m1F A E F I, .m1T A E F J, .m3T A E F J, .m3T A E G J, .m3T A E G K, .m3T A E G M
]
private def sp1 : List (OrigSpec) := [
  .m2F A F G I, .m3F A I J K, .m3F A I J L, .m3F A I J Q, .m3F A I L M, .m3F A I L Q, .m3F A I M Q, .m1T B D E F,
  .m3T B D E F, .m3T B D E G, .m3T B D E J, .m2F B D F G, .m3T B D F G, .m1F B D F I, .m1F B D F J, .m3F B D F J,
  .m3T B D F J, .m2F B D F L, .m3F B D F L, .m1F B D G J, .m1F B D G K, .m3F B D I L, .m3F B D I Q, .m3F B D L M,
  .m3F B D L Q, .m3T B E F G, .m1F B E F I, .m3T B E G M, .m3F B F G L, .m3T B F J L, .m1F D E F G, .m2T D E F G
]
private def sp2 : List (OrigSpec) := [
  .m3T D E F G, .m1F D E F I, .m3F D E F I, .m1F D E F J, .m2F D E F K, .m2F D E F L, .m2F D E F M, .m2F D E F Q,
  .m2F D E G J, .m3F D E G J, .m2F D E I L, .m1T D F G I, .m2F D F G I, .m1F D F G J, .m1T D F G J, .m2T D F G J,
  .m3F D F G J, .m3T D F G J, .m3F D F G K, .m3T D F G K, .m1T D F G L, .m2F D F G L, .m3T D F G L, .m3T D F G M,
  .m2T D F G O, .m3T D F G O, .m3T D F G Q, .m2T D F I L, .m1F D F I Q, .m3F D F I Q, .m1T D F J K, .m2T D F J K
]
private def sp3 : List (OrigSpec) := [
  .m3T D F J K, .m2F D F J L, .m3T D F J L, .m2F D F J M, .m2T D F J M, .m3T D F J M, .m2T D F J O, .m3F D F K L,
  .m3T D F K M, .m1F D G I Q, .m3T D G J K, .m3T D G K O, .m2F D I J L, .m2F D I L M, .m3F D I L M, .m2T D I L O,
  .m3T D I L O, .m2F D I L Q, .m3F D I L Q, .m2F D I L R, .m3F D I L R, .m2T D I M O, .m2F D I Q R, .m3F D I Q R,
  .m3F D L M O, .m3F D M O Q, .m1T E F G I, .m1T E F G J, .m2T E F G J, .m3T E F G J, .m1T E F G K, .m2T E F G K
]
private def sp4 : List (OrigSpec) := [
  .m3T E F G K, .m1T E F G M, .m2T E F G M, .m3T E F G M, .m2T E F G O, .m3T E F G O, .m1F E F I K, .m2T E F I L,
  .m3T E F I L, .m2F E F I Q, .m3F E F I Q, .m2T E F J K, .m1F E F J L, .m3T E F J L, .m2T E F J M, .m2T E F J O,
  .m2T E F K M, .m3T E F K O, .m2T E F L M, .m2T E F L O, .m3F E F L Q, .m2T E F Q R, .m1T E G J K, .m2T E G J K,
  .m3F E G J K, .m3T E G J K, .m2T E G J O, .m3F E G J Q, .m2T E G K O, .m3T E G K O, .m2T E I L O, .m3T E I L O
]
private def sp5 : List (OrigSpec) := [
  .m2T E I M O, .m1T E J K M, .m2T E J K M, .m3T E J K M, .m2T E J K O, .m2T E J M O, .m3F E K M O, .m3T E O Q R,
  .m3T F G I J, .m3F F G I K, .m2F F G I L, .m2F F G I M, .m3F F G I O, .m2F F G I Q, .m3F F G I Q, .m2T F G J K,
  .m3T F G J K, .m1T F G J L, .m2F F G J L, .m3T F G J L, .m1F F G J M, .m3F F G J M, .m1F F G J O, .m2T F G J O,
  .m3F F G J O, .m1F F G K L, .m2F F G K L, .m3F F G K L, .m3F F G K M, .m3T F G K O, .m1F F G K Q, .m2F F G L M
]
private def sp6 : List (OrigSpec) := [
  .m1F F G L Q, .m2F F G L Q, .m1F F G M O, .m2F F G M Q, .m3F F G M Q, .m1F F I K L, .m3F F I K L, .m2T F I K O,
  .m1T F I L M, .m2T F I L M, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m2T F I M O, .m2T F I M Q, .m3F F I Q S,
  .m2F F J K L, .m3F F J K L, .m1T F J K O, .m2T F J K O, .m3T F J K O, .m2F F J L M, .m1T F J L O, .m1F F J L Q,
  .m3F F J L Q, .m2T F J M O, .m2T F K L M, .m2T F K M O, .m1F F K M R, .m3F F L M O, .m1F F L M Q, .m2F F L M Q
]
private def sp7 : List (OrigSpec) := [
  .m1F F L M R, .m3T F L Q R, .m2F G I J K, .m1T G I J L, .m1T G I J O, .m2T G I K M, .m2T G I K O, .m2T G I L M,
  .m2T G I L O, .m3T G I L O, .m3F G I L Q, .m2F G I L R, .m2T G I M O, .m3F G I O Q, .m2T G I Q R, .m1T G J K L,
  .m2F G J K L, .m3F G J K L, .m2F G J K M, .m2T G J K M, .m3F G J K M, .m1T G J K O, .m2T G J K O, .m3T G J K O,
  .m2T G J L O, .m3T G J L O, .m2T G J M O, .m2T G J O S, .m2T G J Q R, .m2T G J R S, .m2T G K L M, .m3T G K L M
]
private def sp8 : List (OrigSpec) := [
  .m2T G K L O, .m3T G K L R, .m2T G K M O, .m3F G K M O, .m2T G L M O, .m3F G L O R, .m2T G L Q R, .m2F G M Q R,
  .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m3F I J K M, .m1F I J K O, .m3F I J K O, .m3F I J K Q,
  .m1F I J L M, .m2F I J L M, .m2F I J L O, .m1F I J L Q, .m2F I J M O, .m1F I J O R, .m2F I J Q R, .m1F I K L M,
  .m1F I K L Q, .m2T I K L Q, .m1F I K L R, .m3T I K M O, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q
]
private def sp9 : List (OrigSpec) := [
  .m2F I L M Q, .m3T I L M Q, .m1T I L M R, .m3F I L M R, .m3T I L M R, .m2F I L M S, .m3F I L M S, .m2F I L M T,
  .m3F I L M T, .m1T I L O Q, .m3T I L O Q, .m1F I L Q R, .m2F I L Q R, .m2F I L Q T, .m3F I L Q T, .m2F I L R S,
  .m3F I L R S, .m3F I L R T, .m2F I L S T, .m2F I M Q R, .m3F I M R T, .m2F I M S T, .m2F I Q R S, .m3F I Q R S,
  .m3F I Q R T, .m1F J K L M, .m1F J K L O, .m3F J K L O, .m1F J K L Q, .m2F J K L Q, .m3F J K L Q, .m3F J K L R
]
private def sp10 : List (OrigSpec) := [
  .m1F J K M O, .m1T J K M O, .m2T J K M O, .m3F J K M O, .m3T J K M O, .m1T J K M Q, .m3F J K M Q, .m1F J K M R,
  .m1F J K O Q, .m1F J K O R, .m3F J K O R, .m2T J L M O, .m2F J L M Q, .m3F J L M Q, .m1F J L O Q, .m1T J L O Q,
  .m3F J L O Q, .m3T J L Q R, .m2F J L Q T, .m3F J L Q T, .m1F J M O Q, .m3F J M O R, .m2T J M O S, .m3T J O Q R,
  .m2T K L M O, .m3T K L M O, .m1T K L M Q, .m3T K L M Q, .m1T K L M R, .m3T K L M R, .m1T K L Q R, .m2T K L Q R
]
private def sp11 : List (OrigSpec) := [
  .m3T K L Q R, .m1F K M O R, .m3F K M O R, .m2F K M Q R, .m2T K M Q R, .m3F K M Q R, .m3T K M Q R, .m2T K M R S,
  .m3T K M R S, .m1T K O Q R, .m3T K O Q R, .m2F K Q R S, .m3F K Q R S, .m1F L M O Q, .m2T L M O Q, .m1F L M O R,
  .m1T L M Q R, .m2F L M Q R, .m3T L M Q R, .m1T L M Q T, .m2F L M R S, .m2F L O Q R, .m2F L O S T, .m2F L Q R S,
  .m3F L Q R S, .m1T L Q R T, .m1T M O Q R, .m3T M O Q R, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M R S T
]
private def sp12 : List (OrigSpec) := [
  .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m1T O R S T, .m2T O R S T, .m3T O R S T, .m2F Q R S T, .m3F Q R S T,
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G, .k5 A B D F J,
  .k5 A B D F K, .k5 A B D F M, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I K,
  .k5 A B D I L, .k5 A B D I M, .k5 A B D J K, .k5 A B D J M, .k5 A B D J O, .k5 A B D K M, .k5 A B D L O, .k5 A B D M O
]
private def sp13 : List (OrigSpec) := [
  .k5 A B E F G, .k5 A B E G J, .k5 A B E G K, .k5 A B E G M, .k5 A B E G O, .k5 A B E J K, .k5 A B E J O, .k5 A B E K O,
  .k5 A B E L O, .k5 A B F G J, .k5 A B F G K, .k5 A B F G O, .k5 A B I L O, .k5 A D E G O, .k5 A D E J O, .k5 A D F G J,
  .k5 A D F G K, .k5 A D F G M, .k5 A D F G O, .k5 A D F J K, .k5 A D F J M, .k5 A D F J O, .k5 A D F K M, .k5 A D F K O,
  .k5 A D G J K, .k5 A D I L M, .k5 A D I L O, .k5 A D I M O, .k5 A D J K M, .k5 A D J L O, .k5 A E F G J, .k5 A E F G K
]
private def sp14 : List (OrigSpec) := [
  .k5 A E F G L, .k5 A E F G M, .k5 A E F G O, .k5 A E F G R, .k5 A E F I L, .k5 A E F J K, .k5 A E F J O, .k5 A E F K O,
  .k5 A E F L O, .k5 A E F M O, .k5 A E G J K, .k5 A E G K O, .k5 A E G M O, .k5 A E J K M, .k5 A E J K O, .k5 A E K M O,
  .k5 A E M O S, .k5 A F I L M, .k5 A F I L O, .k5 A F J K O, .k5 A G J K O, .k5 A G L M O, .k5 B D E F G, .k5 B D E G J,
  .k5 B D E G K, .k5 B D E G M, .k5 B D E G O, .k5 B D E I M, .k5 B D E J K, .k5 B D E J M, .k5 B D E J O, .k5 B D E K M
]
private def sp15 : List (OrigSpec) := [
  .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E M O, .k5 B D E Q R, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M,
  .k5 B D F G O, .k5 B D F I L, .k5 B D F J K, .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K O, .k5 B D F K Q,
  .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D F M Q, .k5 B D G J K, .k5 B D G K M, .k5 B D G K O, .k5 B D G L O,
  .k5 B D G M O, .k5 B D G O S, .k5 B D I J M, .k5 B D I K M, .k5 B D I L M, .k5 B D I L O, .k5 B D I Q R, .k5 B D J K M
]
private def sp16 : List (OrigSpec) := [
  .k5 B D J K O, .k5 B D J L O, .k5 B D J M O, .k5 B D K M O, .k5 B D K O S, .k5 B D L Q R, .k5 B E F G J, .k5 B E F G K,
  .k5 B E F G M, .k5 B E F G O, .k5 B E F I L, .k5 B E F J K, .k5 B E F J O, .k5 B E F K M, .k5 B E F K O, .k5 B E F L M,
  .k5 B E F L O, .k5 B E F M O, .k5 B E G K O, .k5 B E G M O, .k5 B E I L O, .k5 B E J K M, .k5 B E J K O, .k5 B E J L M,
  .k5 B E J L O, .k5 B E K R S, .k5 B E M Q R, .k5 B F G J K, .k5 B F G J L, .k5 B F G J M, .k5 B F G J O, .k5 B F G J Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B F G K O, .k5 B F G M O, .k5 B F I L M, .k5 B F I L O, .k5 B F J K M, .k5 B F J K O, .k5 B F J L O, .k5 B G J K O,
  .k5 B G J M O, .k5 B G K M O, .k5 B J K M O, .k5 D F G I J, .k5 D F G J K, .k5 D F G J M, .k5 D F G J O, .k5 D F G K M,
  .k5 D F G K O, .k5 D F G K Q, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F G O S, .k5 D F G Q R, .k5 D F I L M,
  .k5 D F I L O, .k5 D F J K M, .k5 D F J K O, .k5 D F J K Q, .k5 D F J L M, .k5 D F J L O, .k5 D F J M O, .k5 D F J Q R
]
private def sp18 : List (OrigSpec) := [
  .k5 D F K L M, .k5 D F K M O, .k5 D F K O S, .k5 D F L M O, .k5 D F L Q R, .k5 D F M O S, .k5 D F M R S, .k5 D G J K M,
  .k5 D G J K O, .k5 D G J K Q, .k5 D G J L M, .k5 D G J L O, .k5 D G J M Q, .k5 D G K L M, .k5 D G L M O, .k5 D I L M O,
  .k5 D I L M R, .k5 D I L O Q, .k5 D I L O R, .k5 D I L O S, .k5 D J L M O, .k5 D K L Q R, .k5 E F G I J, .k5 E F G J K,
  .k5 E F G J L, .k5 E F G J M, .k5 E F G J O, .k5 E F G K M, .k5 E F G K O, .k5 E F G L M, .k5 E F G L O, .k5 E F G L R
]
private def sp19 : List (OrigSpec) := [
  .k5 E F G M O, .k5 E F G M R, .k5 E F G O S, .k5 E F G Q R, .k5 E F G R S, .k5 E F I L M, .k5 E F I L O, .k5 E F J K M,
  .k5 E F J K O, .k5 E F J L M, .k5 E F J L O, .k5 E F J M O, .k5 E F J M Q, .k5 E F J O S, .k5 E F K L M, .k5 E F K M O,
  .k5 E F K O S, .k5 E F K Q R, .k5 E F K R S, .k5 E F L M O, .k5 E F M O S, .k5 E F M O T, .k5 E F M R S, .k5 E G J K M,
  .k5 E G J K O, .k5 E G J K Q, .k5 E G J L M, .k5 E G J L O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J M Q, .k5 E G J O S
]
private def sp20 : List (OrigSpec) := [
  .k5 E G J Q R, .k5 E G J R S, .k5 E G K L M, .k5 E G K M O, .k5 E G K M Q, .k5 E G K O Q, .k5 E G K O S, .k5 E G K Q R,
  .k5 E G K R S, .k5 E G L M O, .k5 E G L Q R, .k5 E G M O S, .k5 E G M O T, .k5 E G M Q R, .k5 E G M R S, .k5 E G O R S,
  .k5 E I K M O, .k5 E I L M O, .k5 E J K M O, .k5 E J K M Q, .k5 E J K O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J L M O,
  .k5 E J L M R, .k5 E J L Q R, .k5 E J M O S, .k5 E J M O T, .k5 E J M Q R, .k5 E J M R S, .k5 E J O Q S, .k5 E J O R S
]
private def sp21 : List (OrigSpec) := [
  .k5 E J O S T, .k5 E K L M O, .k5 E K L M R, .k5 E K M O T, .k5 E K M Q R, .k5 E K M R S, .k5 E K O R S, .k5 E K O S T,
  .k5 E M O R S, .k5 E M O S T, .k5 E O R S T, .k5 F I K M O, .k5 F I K O S, .k5 F I L M O, .k5 F I L M R, .k5 F I L O S,
  .k5 F I L O T, .k5 F I L R S, .k5 F I O R S, .k5 F I R S T, .k5 F J K M O, .k5 F J K Q R, .k5 F J K R S, .k5 F J L M O,
  .k5 F J L M R, .k5 F J L Q R, .k5 F J M Q R, .k5 F J M R S, .k5 F J O R S, .k5 F K L M O, .k5 F K L M Q, .k5 F K L M R
]
private def sp22 : List (OrigSpec) := [
  .k5 F K L Q R, .k5 F K O R S, .k5 F L M Q R, .k5 F L R S T, .k5 F M O R S, .k5 G I K L M, .k5 G J K M O, .k5 G J K M Q,
  .k5 G J K M R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K R S, .k5 G J L M O, .k5 G J L M R, .k5 G J L Q R, .k5 G J L Q T,
  .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q R, .k5 G J O Q S, .k5 G J O R S, .k5 G J O S T,
  .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R, .k5 G K L Q R, .k5 G K L R S, .k5 G K M O S, .k5 G K M O T, .k5 G K M Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G K O S T, .k5 G K R S T, .k5 G L M Q R, .k5 G M O Q R,
  .k5 G M O Q S, .k5 G M O R S, .k5 G M O S T, .k5 G M R S T, .k5 G O R S T, .k5 I K L M O, .k5 I K O R S, .k5 I L O R S,
  .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R, .k5 J K M R S, .k5 J K O Q R, .k5 J K O R S, .k5 J K O S T, .k5 J L M Q R,
  .k5 J L M R S, .k5 J L R S T, .k5 J M O R S, .k5 J M R S T, .k5 J O R S T, .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q S
]
private def sp24 : List (OrigSpec) := [
  .k5 K L M R S, .k5 K L M R T, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S,
  .k5 K M O R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D F G I, .k6 A B D F I M,
  .k6 A B D F I Q, .k6 A B D F I R, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F J M, .k6 A B D F J Q, .k6 A B D F K L,
  .k6 A B D G J L, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I M Q, .k6 A B D I M S, .k6 A B D I M T, .k6 A B D I Q R, .k6 A B D I Q S
]
private def sp25 : List (OrigSpec) := [
  .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D I R T, .k6 A B D I S T, .k6 A B D J L Q, .k6 A B D J M Q, .k6 A B D L M Q, .k6 A B D L M T,
  .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F I M,
  .k6 A B E F I Q, .k6 A B E F K L, .k6 A B E I L Q, .k6 A B F G J L, .k6 A B F G K M, .k6 A B F I M S, .k6 A B F I S T, .k6 A B F J M Q,
  .k6 A B F M S T, .k6 A B I K L Q, .k6 A B I L M Q, .k6 A B I L R S, .k6 A B I Q R S, .k6 A B I Q S T, .k6 A B J K L Q, .k6 A B M Q R S
]
private def sp26 : List (OrigSpec) := [
  .k6 A B Q R S T, .k6 A D E F I Q, .k6 A D F I M Q, .k6 A D F I M S, .k6 A D F I M T, .k6 A D F I Q R, .k6 A D F I Q T, .k6 A D F I R S,
  .k6 A D F I S T, .k6 A D F K L Q, .k6 A D F L M S, .k6 A D F Q S T, .k6 A D G J O Q, .k6 A D I J K L, .k6 A D I J O R, .k6 A D I K L Q,
  .k6 A D I L M Q, .k6 A D I L Q T, .k6 A D I L R S, .k6 A D I M Q R, .k6 A D I Q R S, .k6 A D I Q S T, .k6 A D J K L Q, .k6 A D M Q R S,
  .k6 A D Q R S T, .k6 A E F I M Q, .k6 A E F I M S, .k6 A E F I M T, .k6 A E F I Q R, .k6 A E F I Q S, .k6 A E F I Q T, .k6 A E F I S T
]
private def sp27 : List (OrigSpec) := [
  .k6 A E F J K L, .k6 A E F L M Q, .k6 A E F L Q T, .k6 A E G I M Q, .k6 A E G I Q S, .k6 A E G L Q T, .k6 A E I L M Q, .k6 A E I L Q T,
  .k6 A F I Q R S, .k6 A G I L R S, .k6 A G I Q R S, .k6 A G J L Q T, .k6 A I J K L Q, .k6 A I J K M Q, .k6 A I J K O Q, .k6 A I J K O R,
  .k6 A I J L M Q, .k6 A I J L O Q, .k6 A I J L Q T, .k6 A I J M O R, .k6 A I K Q R S, .k6 A I L M Q T, .k6 A I L M R S, .k6 A I L Q R S,
  .k6 A I M Q R S, .k6 A I M R S T, .k6 A I Q R S T, .k6 A L M R S T, .k6 A M Q R S T, .k6 B D F G I Q, .k6 B D F G K L, .k6 B D F G L Q
]
private def sp28 : List (OrigSpec) := [
  .k6 B D F G M Q, .k6 B D F I M T, .k6 B D F I Q S, .k6 B D F K L Q, .k6 B D G I L Q, .k6 B D G I Q S, .k6 B D G I Q T, .k6 B D G K L Q,
  .k6 B D G L M Q, .k6 B D G L M S, .k6 B D I J K L, .k6 B D I K L Q, .k6 B D I L M Q, .k6 B D I L M S, .k6 B D I L Q S, .k6 B D I L Q T,
  .k6 B D I L R S, .k6 B D I L R T, .k6 B D I Q R S, .k6 B D I Q S T, .k6 B D J K L Q, .k6 B D J K M Q, .k6 B D J L M Q, .k6 B D L O S T,
  .k6 B D M Q R S, .k6 B D Q R S T, .k6 B E F I M Q, .k6 B E F I M S, .k6 B E F I M T, .k6 B E F I Q S, .k6 B E F I Q T, .k6 B E F J K L
]
private def sp29 : List (OrigSpec) := [
  .k6 B E F J L Q, .k6 B E F K L Q, .k6 B E F L M Q, .k6 B E G I L Q, .k6 B E G K L Q, .k6 B E G L M T, .k6 B E I L M Q, .k6 B E I L R S,
  .k6 B F G J K L, .k6 B F G L M Q, .k6 B F G L R S, .k6 B I J K L Q, .k6 B I J K M Q, .k6 B I J K O Q, .k6 B I J L M Q, .k6 B I J L Q T,
  .k6 B I L M Q T, .k6 B I L M R S, .k6 B I L Q R S, .k6 B I M Q R S, .k6 B I Q R S T, .k6 B M Q R S T, .k6 D E F I M Q, .k6 D E F I M T,
  .k6 D E F I Q S, .k6 D E F I Q T, .k6 D E F J K L, .k6 D E F J L Q, .k6 D E F K L Q, .k6 D E F L M Q, .k6 D E F L M S, .k6 D E F L M T
]
private def sp30 : List (OrigSpec) := [
  .k6 D E F L Q T, .k6 D E F Q R S, .k6 D E G I L M, .k6 D E G I L Q, .k6 D E G I M Q, .k6 D E G I M T, .k6 D E G I Q T, .k6 D E G J K L,
  .k6 D E G J L Q, .k6 D E G J M Q, .k6 D E G J O R, .k6 D E G J Q T, .k6 D E G K O R, .k6 D E G L Q S, .k6 D E G L Q T, .k6 D E I L M Q,
  .k6 D E I L Q S, .k6 D E I L Q T, .k6 D E I L R S, .k6 D E J K L Q, .k6 D E J K M Q, .k6 D E J L M Q, .k6 D E J L Q T, .k6 D E J L R S,
  .k6 D F G I L M, .k6 D F G I L Q, .k6 D F G I M Q, .k6 D F G I O Q, .k6 D F G I Q T, .k6 D F G J K L, .k6 D F G J L Q, .k6 D F G J M Q
]
private def sp31 : List (OrigSpec) := [
  .k6 D F G J O Q, .k6 D F G K L Q, .k6 D F G K L R, .k6 D F G K M Q, .k6 D F G K O R, .k6 D F G L M Q, .k6 D F G L Q S, .k6 D F G L Q T,
  .k6 D F G L R S, .k6 D F G L R T, .k6 D F G Q R S, .k6 D F J K L Q, .k6 D F J K M Q, .k6 D F J L M Q, .k6 D F J L R S, .k6 D F J M Q T,
  .k6 D F J M S T, .k6 D F K O S T, .k6 D F K Q R S, .k6 D F L M Q T, .k6 D F L Q R S, .k6 D G J L M Q, .k6 D G Q R S T, .k6 D I J K L Q,
  .k6 D I J K L R, .k6 D I J K L T, .k6 D I J K M Q, .k6 D I J K O Q, .k6 D I J K O R, .k6 D I J L M Q, .k6 D I J L O R, .k6 D I J L Q T
]
private def sp32 : List (OrigSpec) := [
  .k6 D I J O S T, .k6 D I K Q R S, .k6 D I L M Q R, .k6 D I L M Q S, .k6 D I L M Q T, .k6 D I L M R S, .k6 D I L M R T, .k6 D I L Q R S,
  .k6 D I L R S T, .k6 D I M Q R S, .k6 D I M R S T, .k6 D I Q R S T, .k6 D L M O S T, .k6 D L M R S T, .k6 D M Q R S T, .k6 E G J L M T,
  .k6 E I L Q R S, .k6 E I M Q R S, .k6 F G I L M Q, .k6 F G I L M T, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I Q R S, .k6 F G J K L Q,
  .k6 F G J L Q T, .k6 F G K Q R S, .k6 F G L Q R S, .k6 F I M Q R S, .k6 F I Q R S T, .k6 F J K L Q T, .k6 F J K M R S, .k6 F J K Q R S
]
private def sp33 : List (OrigSpec) := [
  .k6 F J L Q R S, .k6 F K M Q R S, .k6 G I Q R S T, .k6 G J K L Q T, .k6 G J M Q R S, .k6 G J Q R S T, .k6 G K M Q R S, .k6 G K M R S T,
  .k6 G K Q R S T, .k6 G L M Q R S, .k6 I J K L Q R, .k6 I J K L Q S, .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K M O Q, .k6 I J K M O R,
  .k6 I J K M Q R, .k6 I J K M R S, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L M O R, .k6 I J L M Q S, .k6 I J L M Q T,
  .k6 I J L M R S, .k6 I J L O S T, .k6 I J L Q R S, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J Q R S T, .k6 I K Q R S T, .k6 I L M Q R S
]
private def sp34 : List (OrigSpec) := [
  .k6 I L M R S T, .k6 I L Q R S T, .k6 I M Q R S T, .k6 J L Q R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G D F B E,
  .j44 A I B D E F, .j35 A I D B E F, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B F E G, .j44 A J B I E F, .j44 A J B I E G, .j44 A J D F E G,
  .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I E F, .j44 A J D I E G, .j44 A J F G B D, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B F G,
  .j44 A K B D E F, .j44 A K B D E G, .j44 A K D I E F, .j44 A K F G B D, .j44 A K F G I J, .j44 A K F J B D, .j35 A K I B D F, .j35 A L B E F K
]
private def sp35 : List (OrigSpec) := [
  .j35 A L D B E J, .j35 A L F B D G, .j35 A L F B D J, .j35 A L F B E K, .j35 A L F E G J, .j35 A L I B D F, .j35 A L I B D G, .j35 A L I B D J,
  .j35 A L I B D K, .j35 A L I B E F, .j35 A L I B F J, .j35 A L I D F G, .j35 A L I D F K, .j35 A L I E F J, .j35 A L I F G J, .j35 A L I F G K,
  .j35 A L I I J K, .j35 A M B D F I, .j35 A M B D I L, .j35 A M B E F I, .j35 A M D B E I, .j35 A M I B D F, .j35 A M I B D I, .j35 A M I B D J,
  .j35 A M I D F L, .j35 A M I E F J, .j35 A M I F G L, .j35 A M I I J K, .j35 A M L I J K, .j44 A Q B D F I, .j44 A Q B D G L, .j35 A Q B B D I
]
private def sp36 : List (OrigSpec) := [
  .j35 A Q B D F I, .j35 A Q B D I L, .j35 A Q B D J L, .j35 A Q B E F I, .j35 A Q D B D L, .j35 A Q D B E I, .j35 A Q D B F I, .j35 A Q D B I L,
  .j35 A Q D D I L, .j35 A Q D E F I, .j35 A Q I B D F, .j35 A Q I B D J, .j35 A Q I B F J, .j35 A Q I B F L, .j35 A Q I D J M, .j35 A Q I E F J,
  .j35 A Q I E F L, .j35 A Q I E G J, .j35 A Q I E G L, .j35 A Q I F G L, .j35 A Q I F J L, .j35 A Q I F L M, .j35 A Q I I J L, .j35 A Q M B D I,
  .j35 A Q M B D L, .j35 A Q M D F I, .j35 A Q M D I L, .j35 A Q M I J K, .j35 A Q M I J L, .j35 B I D D F G, .j44 B J D E D F, .j44 B J D F E G
]
private def sp37 : List (OrigSpec) := [
  .j44 B J D I E F, .j44 B J D I E G, .j35 B J I D F G, .j44 B K D F E G, .j44 B K D I E G, .j44 B K D J E F, .j44 B K D J E G, .j44 B K F J E G,
  .j44 B L D J E K, .j44 B L F J E K, .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G J, .j35 B L D E G K, .j35 B L D E J K, .j35 B L D F G K,
  .j35 B L D G J K, .j35 B L D I J K, .j35 B L F E G J, .j35 B L F E G K, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K,
  .j35 B L I D J K, .j35 B L I E F J, .j35 B L I E G J, .j35 B L I E G K, .j35 B L I F G J, .j35 B L I F J K, .j44 B M I K D G, .j44 B M I L D J
]
private def sp38 : List (OrigSpec) := [
  .j44 B M I L E G, .j35 B M D D I L, .j35 B M D E F I, .j35 B M D E G I, .j35 B M D E G J, .j35 B M F D I L, .j35 B M I D F J, .j35 B M I D G L,
  .j35 B M I D J L, .j44 B O I L E F, .j44 B Q F M D L, .j35 B Q D E F I, .j35 B Q D E F L, .j35 B Q D E G I, .j35 B Q D E G L, .j35 B Q D E J L,
  .j35 B Q D E L M, .j35 B Q D F G L, .j35 B Q D I L M, .j35 B Q I D F J, .j35 B Q I D G J, .j35 B Q I D G L, .j35 B Q I D G M, .j35 B Q I D K L,
  .j35 B Q I D L M, .j35 B Q I E F J, .j35 B Q I E F L, .j35 B Q I E G J, .j35 B Q I E J L, .j35 B Q I F G L, .j35 B Q L D I L, .j35 B Q M D G L
]
private def sp39 : List (OrigSpec) := [
  .j35 B Q M D I L, .j35 B Q M D J L, .j35 B R Q D F I, .j35 B R Q D G L, .j35 B R Q D I L, .j35 B R Q D J K, .j35 B R Q D J M, .j35 B R Q D K M,
  .j35 B R Q E F L, .j35 B R Q E G L, .j35 B R Q F L M, .j44 D J G I E G, .j44 D K E G I J, .j44 D K F G E J, .j44 D K F J E F, .j44 D K F J E G,
  .j44 D L F J E K, .j44 D L F J J K, .j35 D L F E G J, .j35 D L F E G K, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K,
  .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L I G J K, .j35 D L I I J K, .j44 D M F K E G, .j44 D M F L E G
]
private def sp40 : List (OrigSpec) := [
  .j44 D M F L E K, .j44 D M F L G K, .j44 D M I J F G, .j44 D M I K E G, .j44 D M I K F G, .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E J,
  .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L F K, .j44 D M I L G K, .j44 D M I L J K, .j44 D M I L J L, .j44 D M J K E F,
  .j44 D M J K E G, .j44 D M J K F G, .j35 D M I E F J, .j35 D M I E F L, .j35 D M I E G J, .j35 D M I E G L, .j35 D M I F G J, .j35 D M I F G L,
  .j35 D M I F J K, .j35 D M I F J L, .j35 D M I G J L, .j35 D M L E G J, .j35 D M L I J K, .j44 D O F J E M, .j44 D O I L E F, .j44 D O I L E G
]
private def sp41 : List (OrigSpec) := [
  .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I L E M, .j44 D O I L F G, .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L F M,
  .j44 D O I L G I, .j44 D O I L G J, .j44 D O I L G K, .j44 D O I L G M, .j44 D O I L J K, .j44 D O I L J L, .j44 D O I L K M, .j44 D O J K E M,
  .j44 D O J M E K, .j44 D O K M E J, .j44 D O K M F J, .j35 D O I E F M, .j35 D O I E G J, .j35 D O L I J K, .j35 D O M E G K, .j35 D O M I J K,
  .j44 D Q F K G M, .j44 D Q F L E G, .j44 D Q F L E M, .j44 D Q F L G K, .j44 D Q F L G M, .j44 D Q F L J M, .j44 D Q F L K M, .j44 D Q F M E G
]
private def sp42 : List (OrigSpec) := [
  .j44 D Q F M E L, .j44 D Q F M G K, .j44 D Q F M J K, .j44 D Q G K E O, .j44 D Q G L E O, .j44 D Q I M F G, .j44 D Q I M F K, .j44 D Q J K E O,
  .j44 D Q J L E O, .j44 D Q J L F M, .j44 D Q J M E O, .j35 D Q F E G L, .j35 D Q F G L M, .j35 D Q I E F I, .j35 D Q I E F J, .j35 D Q I E F K,
  .j35 D Q I E F L, .j35 D Q I E F M, .j35 D Q I E G J, .j35 D Q I E G K, .j35 D Q I E G L, .j35 D Q I E G M, .j35 D Q I E I L, .j35 D Q I E J L,
  .j35 D Q I E K L, .j35 D Q I E L M, .j35 D Q I F G J, .j35 D Q I F G L, .j35 D Q I F G M, .j35 D Q I F J L, .j35 D Q I F J M, .j35 D Q I F K L
]
private def sp43 : List (OrigSpec) := [
  .j35 D Q I F K M, .j35 D Q I F L M, .j35 D Q I J K L, .j35 D Q I J K M, .j35 D Q I J L M, .j35 D Q M E F I, .j35 D Q M E F L, .j35 D Q M E G I,
  .j35 D Q M E J K, .j35 D Q M F G J, .j35 D Q M F G K, .j35 D Q M F G L, .j35 D Q M F J K, .j35 D Q M F J L, .j35 D Q M F K O, .j35 D Q M I J K,
  .j35 D Q M I K O, .j44 D R F M G K, .j44 D R F Q E F, .j44 D R F Q E K, .j44 D R F Q G J, .j44 D R F Q G K, .j44 D R F Q G M, .j44 D R F Q G O,
  .j44 D R F Q J K, .j44 D R F Q J L, .j44 D R F Q K M, .j44 D R F Q K O, .j44 D R G J E O, .j44 D R G K E O, .j44 D R G L E O, .j44 D R G M E O
]
private def sp44 : List (OrigSpec) := [
  .j44 D R I L E O, .j44 D R I L F G, .j44 D R I L F M, .j44 D R I M F G, .j44 D R I M F K, .j44 D R I Q E O, .j44 D R I Q F G, .j44 D R I Q F K,
  .j44 D R I Q F M, .j44 D R I Q G J, .j44 D R J K E O, .j44 D R J L E O, .j44 D R J M F K, .j44 D R J Q F G, .j44 D R J Q F K, .j44 D R J Q F M,
  .j44 D R K L E O, .j44 D R L M E O, .j44 D R L Q E O, .j44 D R L Q F G, .j35 D R I F G J, .j35 D R I F G M, .j35 D R I J K M, .j35 D R Q E F I,
  .j35 D R Q E F L, .j35 D R Q E G I, .j35 D R Q E G L, .j35 D R Q E J K, .j35 D R Q E K O, .j35 D R Q F G J, .j35 D R Q F G K, .j35 D R Q F G L
]
private def sp45 : List (OrigSpec) := [
  .j35 D R Q F G M, .j35 D R Q F J K, .j35 D R Q F J M, .j35 D R Q F J O, .j35 D R Q F K M, .j35 D R Q F K O, .j35 D R Q F L M, .j35 D R Q I J K,
  .j35 D R Q I K M, .j35 D R Q I L M, .j35 D S I F G J, .j35 D S I F G R, .j35 D S I F J R, .j35 D S I F K R, .j35 D S I F L R, .j35 D S I F M R,
  .j35 D S I M Q R, .j35 D S M F L R, .j35 D S M I L R, .j35 D S Q E G J, .j35 D S Q F G R, .j35 D S Q F K R, .j35 D S Q F L R, .j35 D S Q I L R,
  .j35 E L F G J K, .j35 E L I G J K, .j44 E M F L G K, .j44 E M I L G K, .j44 E M I L J K, .j44 E M J L G K, .j44 E O F G G J, .j44 E O F G J K
]
private def sp46 : List (OrigSpec) := [
  .j44 E O I L G K, .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L K M, .j44 E O I L L M, .j44 E Q F G J O, .j44 E Q F K G O, .j44 E Q F L G O,
  .j44 E Q F L J K, .j44 E Q F L K O, .j44 E Q F L M O, .j44 E Q F M J O, .j44 E Q F M K O, .j44 E Q I M F L, .j44 E Q J M G O, .j44 E R F G J O,
  .j44 E R F J G O, .j44 E R F K G O, .j44 E R F L G O, .j44 E R F M G O, .j44 E R F Q K O, .j44 E R G L J O, .j44 E R G Q J O, .j44 E R I L G O,
  .j44 E R I Q J K, .j44 E R J L G O, .j44 E R L M G O, .j44 E R L Q G O, .j35 F L I G J K, .j44 F M I L G I, .j44 F M I L G J, .j44 F M I L G K
]
private def sp47 : List (OrigSpec) := [
  .j44 F M I L J K, .j44 F M J L G K, .j44 F M K L J K, .j35 F M I G J L, .j44 F O I L G I, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M,
  .j44 F O I L J K, .j44 F O I L J L, .j44 F O I L J M, .j44 F O I L K M, .j44 F O I L L M, .j44 F Q I M G J, .j44 F Q I M G K, .j44 F Q I M G L,
  .j44 F Q I M G O, .j44 F Q I M J K, .j44 F Q I M J L, .j44 F Q I M J O, .j44 F Q I M K O, .j44 F Q J K G O, .j44 F Q J L G M, .j44 F Q J L G O,
  .j44 F Q J M G K, .j44 F Q J M G O, .j44 F Q K L G O, .j44 F Q L M G O, .j44 F Q L M J K, .j35 F Q I G I L, .j35 F Q I G J L, .j35 F Q I G J M
]
private def sp48 : List (OrigSpec) := [
  .j35 F Q I G K L, .j35 F Q I G K M, .j35 F Q I G L M, .j35 F Q I J K L, .j35 F Q I J K M, .j35 F Q I J L M, .j35 F Q M G I L, .j35 F Q M G J L,
  .j44 F R I K J O, .j44 F R I L G K, .j44 F R I L G M, .j44 F R I L G O, .j44 F R I L J K, .j44 F R I L J M, .j44 F R I L J O, .j44 F R I L M O,
  .j44 F R I L M Q, .j44 F R I M G K, .j44 F R I M G O, .j44 F R I M J K, .j44 F R I M J O, .j44 F R I M K O, .j44 F R I Q G I, .j44 F R I Q G J,
  .j44 F R I Q G K, .j44 F R I Q G M, .j44 F R I Q G O, .j44 F R I Q J K, .j44 F R I Q J M, .j44 F R I Q J O, .j44 F R I Q K M, .j44 F R I Q K O
]
private def sp49 : List (OrigSpec) := [
  .j44 F R I Q L M, .j44 F R I Q M O, .j44 F R J L G K, .j44 F R J L G O, .j44 F R J L M O, .j44 F R J M K O, .j44 F R J Q G K, .j44 F R J Q G M,
  .j44 F R J Q G O, .j44 F R J Q K O, .j44 F R J Q M O, .j44 F R K L G O, .j44 F R K Q G O, .j44 F R L M G K, .j44 F R L M G O, .j44 F R L M J K,
  .j44 F R L M J O, .j44 F R L Q G L, .j44 F R L Q G O, .j44 F R L Q J M, .j44 F R L Q J O, .j44 F R L Q K O, .j44 F R M Q G O, .j35 F R I G K M,
  .j35 F R I G L M, .j35 F R I J K M, .j35 F R I J L M, .j35 F R M G K L, .j35 F R Q J K M, .j44 F S L R J O, .j44 F S M R J O, .j35 F S I G I R
]
private def sp50 : List (OrigSpec) := [
  .j35 F S I G J R, .j35 F S I G K R, .j35 F S I G L M, .j35 F S I G L R, .j35 F S I G M R, .j35 F S I G Q R, .j35 F S I J K L, .j35 F S I J K R,
  .j35 F S I J L M, .j35 F S I J L R, .j35 F S I J Q R, .j35 F S I K Q R, .j35 F S I L M R, .j35 F S I L Q R, .j35 F S I M Q R, .j35 F S M G L R,
  .j35 F S Q G L M, .j35 F T I G L M, .j35 F T I G L Q, .j35 F T I G O S, .j35 F T I J L Q, .j35 F T I K R S, .j35 F T I L M Q, .j35 F T I L R S,
  .j35 F T I M R S, .j35 F T I Q R S, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M, .j44 G O J K K M, .j44 G Q I M I L
]
private def sp51 : List (OrigSpec) := [
  .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q J K K O, .j44 G Q J K M O, .j44 G Q J L K M, .j44 G Q J L K O, .j44 G Q J L M O, .j44 G Q J M K O,
  .j44 G Q J M M O, .j44 G Q L M J O, .j35 G Q I J K L, .j35 G Q I J K M, .j35 G Q I K M O, .j35 G Q I L M O, .j44 G R I K K O, .j44 G R I L J O,
  .j44 G R I L K O, .j44 G R I L M O, .j44 G R I M J O, .j44 G R I Q J O, .j44 G R I Q K O, .j44 G R J L K O, .j44 G R J L M O, .j44 G R J Q K O,
  .j44 G R J Q M O, .j44 G R K L M O, .j44 G R K Q M O, .j44 G R L M J O, .j44 G R L M K O, .j44 G R L Q J K, .j44 G R L Q J M, .j44 G R L Q J O
]
private def sp52 : List (OrigSpec) := [
  .j44 G R L Q K M, .j44 G R L Q K O, .j44 G R L Q M O, .j44 G R M Q J O, .j44 G R M Q K O, .j35 G R I J K L, .j35 G R I J K M, .j44 G S I L J O,
  .j44 G S I Q J O, .j44 G S K R J O, .j44 G S L R J O, .j44 G S L R K O, .j44 G S M R J O, .j44 G T I L O S, .j44 G T I Q O S, .j44 G T I R O S,
  .j44 G T K L O S, .j44 G T K L R S, .j44 G T L Q O S, .j44 G T L Q R S, .j44 G T M Q O S, .j44 G T M Q R S, .j44 G T M R O S, .j44 G T Q R M O,
  .j44 G T R S M O, .j44 I M K L J K, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j35 I Q J J K L, .j35 I Q M J K L, .j35 I Q M J K O
]
private def sp53 : List (OrigSpec) := [
  .j44 I R L O M Q, .j44 I R M Q J K, .j35 I R L J K M, .j35 I R L J K O, .j35 I R L K M O, .j35 I R M J K O, .j35 I R Q J K L, .j35 I R Q J K M,
  .j35 I R Q J K O, .j35 I R Q J L M, .j35 I R Q J L O, .j35 I R Q J M O, .j35 I R Q K M O, .j35 I S M J L R, .j35 I S M L Q R, .j35 I S Q J K L,
  .j35 I S Q J K Q, .j35 I S Q J K R, .j35 I S Q J L R, .j35 I S Q L M R, .j35 I S Q M Q R, .j35 I S R J K O, .j44 I T M S Q R, .j44 I T Q S M R,
  .j35 I T M J L M, .j35 I T M J L Q, .j35 I T M J O S, .j35 I T M Q R S, .j35 I T Q J K L, .j35 I T Q J L M, .j35 I T Q J L Q, .j35 I T Q J L R
]
private def sp54 : List (OrigSpec) := [
  .j35 I T Q J O S, .j35 I T Q J R S, .j35 I T Q K O S, .j35 I T Q K R S, .j35 I T Q L M R, .j35 I T Q L R S, .j35 I T Q M R S, .j35 I T R Q R S,
  .j35 I T S J M O, .j35 I T S J Q R, .j35 I T S L Q R, .j35 I T S M Q R, .j44 J Q L M K O, .j44 J R L M K O, .j44 J R L Q K M, .j44 J R L Q K O,
  .j44 J R L Q M O, .j44 J R M Q K O, .j44 J S L R K O, .j44 J T L Q O S, .j44 J T M O O S, .j44 J T M Q O S, .j44 J T M Q R S, .j44 J T R S M O,
  .j44 K R L M M O, .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S L Q Q R, .j44 K S L R M O, .j44 K S O Q Q R, .j35 K S L M Q R, .j44 K T L M O S
]
private def sp55 : List (OrigSpec) := [
  .j44 K T L M R S, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L R M O, .j44 K T L R O S, .j44 K T L S M O, .j44 K T M Q O S, .j44 K T M Q R S,
  .j44 K T M R O S, .j44 K T M R R S, .j44 K T O R R S, .j44 K T Q R M O, .j44 K T Q S M O, .j44 K T R S M O, .j35 K T L Q R S, .j35 L S Q M Q R,
  .j44 L T Q R M O, .j44 L T Q S M O, .j44 L T R S M O, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T Q Q R S, .j44 M S O Q Q R, .j44 M S O R Q R,
  .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23))) (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27)))))) (.node (.node (.node (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30))) (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.leaf sp34)))) (.node (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37))) (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))))) (.node (.node (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48)))) (.node (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P D E G,N B F G,N G I M,N I M Q,N F I M,N K Q R,N J Q R,N D I L,P G K L,P G J L],[k A A G,k A A I,k A A K,k A A M,k G A F,k G A E,k B K S,k I I Q,k D L F,k D K R,k B K T,k G T O,k G T M,k D D R,k D D K,k I I S,k I I K,k E A B]), ([P D I L,P M Q T,N M Q R,N J M O,N F J K,P F G J,P A E F,N D I J,P L Q T],[k A A E,k A A I,k A A M,k A A Q,k E A O,k E G S,k B R T,k F B B,k F G T,k A D A,k G S O,k D J K,k B Q A,k D R T,k E T Q]),
  ([N I L M,N K M Q,P R S T,P F G K],[k A A G,k A A M,k A A Q,k B D Q,k G S Q,k F F T,k D S Q]), ([N A B D,N K M O,P K M Q,N B D I],[k A A A,k A A B,k A A I,k A A O,k A A Q,k B M E,k D J E,k F A J,k F G G,k D R E,k B Q O,k G S L]),
  ([N A B D,P K L Q,N J K O,P A E F,P E M O,N F J O],[k A A B,k A A J,k B L L,k G D M,k G E Q,k E T K,k E M B,k D J G,k F G J]), ([P L Q T,P K M Q,N J K O,P J K M,N A E F,N L Q R,P D I L],[k A A A,k A A J,k A A M,k A A O,k A A Q,k F A J,k B E O,k E G S,k E L Q,k B S E,k B R B,k B E M,k A B Q,k E Q I,k I B B,k B Q A,k B R D,k A G A,k F M R,k E S B,k B M R,k D D E,k F G R]),
  ([N A E F,N A D I,N J K O,N D M Q,N B D I,N L Q R,N K Q R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k B Q O,k B S E,k A R L,k G S L,k G T D,k A B Q,k A R K,k D R J,k D S E,k B R G,k G J Q,k G J E,k I F B,k B Q D,k B R E,k A G A,k F M R,k G J G,k B M R,k D D E,k F G R]), ([P E F J,N D M Q,N K Q R,P A E F,N A D I],[k A A A,k A A B,k F G T,k E I R,k G J Q,k D Q D]),
  ([N F G K,N D F G,N F I Q,P R S T,P L Q T,N F I M,P K O R,N D I L,P F J K,N E F K],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k B T E,k D E Q,k D E R,k A K Q,k D E K,k F F S,k D F G,k B S G,k F D D,k G T B,k I K S,k I I M,k A T G,k E R O,k D F A,k G T Q,k I G T,k F F T,k E D A,k E A O,k B L J,k I A T,k F T M,k D L I,k D L T,k B D O,k G S R]), ([N A B D,P F G K,P L Q T,N D I L,P F J L,N F I Q,N J K O,P R S T,N F I M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A R R,k F E L,k B L G,k B L I,k B L J,k B L L,k F F S,k G T E,k A Q I,k B D I,k G A B,k G A G,k G D S,k G E A,k D S K,k F F O,k D J G,k D M Q,k D O G,k G A F,k G A J,k D M D,k I S I,k B R K,k G T S,k D L A,k F F T,k G S Q,k E A O,k B D O,k I A T,k I B D,k D L I,k D R L,k E J D,k G A E,k I K Q,k D K G,k D E O,k G S L]),
  ([P B D F,P D G K,P G K M,P L M Q,P M Q T,P A B D,N A I L],[k A A I,k A A Q,k F J D,k D F G,k G A S,k E D A,k I I E]), ([N G J K,P K O R,P G J L,P R S T,N E G J],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k B R J,k D K G,k F F S,k D I F,k D J E,k A D I,k I O G,k I R Q,k E I L,k I A O]),
  ([N L M O,P K O S,P O S T,N F I R,N I Q T,P L M R,N E G K],[k A A D,k A A E,k A A I,k A A O,k A A Q,k I Q T,k B I I,k D I E,k D O M,k B I G,k G T B,k I R B,k D L A,k A T E,k I T G,k D I L,k I F F]), ([N A B D,N L Q T,N D I L,P O S T,N E G K,P R S T,P B D F,N E G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B J,k D I A,k A A R,k A E G,k B L J,k B L K,k A K K,k B R T,k D J E,k F F I,k B M S,k G A G,k G D S,k G D T,k A K J,k D K K,k D M Q,k D O E,k E O A,k J B B,k G S L,k I I K,k B Q O,k D I I,k D I J,k B R O,k D J G,k D M B,k I I L,k A D M,k I S Q,k I S S,k I B A,k I M O,k E I O,k F K M,k E J A,k I Q M,k E M I,k I J T,k G M F,k I R E,k E A G,k J B D,k B D O,k J A A,k G B F,k D M J]),
  ([P G J K,P A B D,P B D F,P R S T,N E F K,N L Q T,P O S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D J O,k J A D,k D I E,k D F G,k G S L,k E D F,k E B O,k E B R,k E D A,k A G S,k I A M,k I I I,k I I K,k D F J,k E A D,k I B A,k D I D,k I S S,k D F T,k I D Q,k E K J,k A E D,k F L J,k F J G,k G K K,k D B B]), ([N L Q T,N E G J,P O S T,P B D F,P R S T,N D I L,N E G K],[k A A A,k A A B,k A A I,k A A O,k A A Q,k J B E,k B B J,k D I A,k A K O,k D F G,k F F I,k J B F,k E B R,k D K K,k D I F,k G T D,k I A O,k D K Q,k I S A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N G J K,N E G J,P B D F,P O S T,P R S T,P D E G,N D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A M I,k B R J,k D K F,k D K G,k D K I,k B B J,k D I A,k F F S,k D I F,k D F G,k D J E,k J B G,k A D I,k I M K,k B B O,k B B Q,k F F I,k G T D,k B E O,k E B G,k F F M,k D K K,k D K Q,k B E M,k D K R,k F D G,k J B B,k I Q J,k E I O,k I R R,k D O E,k E I K,k D K M,k G D T,k G T A,k G T M,k G S O,k I A Q,k B L K,k F F T,k B D O,k I S D,k E D A,k E A F,k E K D,k I I E,k F J D,k D G A]), ([P A B D,P G K M,P B D F,P O S T,P R S T,N E G K,P K O R,N D F G,P L Q T,N D I L,P F J K,N E F K],[k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k F D M,k D F G,k B D I,k E B Q,k E B R,k E D A,k F F O,k J A S,k D L F,k G S Q,k G T E,k I A S,k G T O,k B D O,k D L E,k F F T,k I T E,k E A O,k E K D,k I I E,k F J D,k D G A]),
  ([N E G J,N D I L,P R S T,N D F G,P O S T,P B D F,P D E G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J B I,k B B J,k D I A,k F F S,k A K K,k D F G,k D J E,k A T S,k G A L,k G S L,k F F I,k A K J,k A T R,k A G O,k B O Q,k D E M,k D J J,k E R A,k G A F,k I I K,k I I L,k A K O,k J B G,k D F J,k E A D,k E A J,k B E O,k F E A,k B E M,k I S I,k E G E,k D L A,k J B J,k B L J,k G A G,k D M B,k I S Q,k B E F,k E G B,k J A S,k J A T]), ([N A B D,P K O S,P O S T,P F G K,N E G K,N D I L,P L Q T,N F I M,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k F E T,k B B J,k F E L,k A A R,k B L L,k B E O,k F F S,k D J E,k B D I,k B M R,k G E A,k B E M,k F F O,k D O G,k E M O,k D L F,k I S I,k J A T,k G T O,k D L A,k F F T,k G S S,k I A S,k E A O,k I T E,k F F F]),
  ([P A B D,P L Q T,P J L Q,N J L O,P B D F],[k A A A,k A A B,k A A I,k A A Q,k B B J,k D F G,k E J T,k E D A,k F I D,k I I B,k D F M]), ([P L Q T,N D I L,P O S T,P R S T,P B D F,P D E G,P E G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k G A E,k B B J,k F E L,k D I A,k F F S,k D F G,k D I G,k B D A,k F F I,k D R O,k D S K,k F F M,k B I A,k E O Q,k I Q I,k J B M,k G A F,k B G T,k F M T,k E K S,k B L K,k E R K,k G D T,k D O E,k I K F,k D E R,k D L E,k J B L]),
  ([N E G K,P F G K,P D E G,N G J L,P M O R,N L Q T,P O S T,N D I L],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k B B J,k D K T,k D J E,k G T E,k B R K,k D L E,k A D I,k I S Q,k I S S,k I A R,k E I L,k E I O,k I O E,k I Q M,k I T B,k D R L,k I Q Q,k B D O,k J A A,k I K E,k G B E,k D L K]), ([P E G K,N E M O,N D I L,P D E G,P R S T,N L Q T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k G A F,k B B J,k D I A,k D O G,k A T R,k D S G,k B D A,k F F I,k B D O,k J A A,k F F M,k D K K,k G B E,k B R R,k D L K,k A D Q,k I K G,k I K I,k F L S,k I O E,k E K J]),
  ([N A B D,P E G J,P R S T,P D E G,N L Q T,P O S T,N D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k G A E,k B B J,k A J R,k B Q J,k B L K,k B L L,k B D A,k G F B,k G D T,k G E A,k F F M,k D O E,k D O G,k J B R,k J B Q,k D I L,k B A E,k I K F,k I O G,k G G T,k E I B]), ([P K O R,P G K O,P D E G,P E G J,N G I Q,P R S T],[k A A A,k A A B,k A A G,k A A M,k I K B,k B B J,k F B K,k B D A,k G G T,k F F M,k I K F]),
  ([P I Q R,N F G K,P R S T,P D E G,P E G J,P B D F,N D I L,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A G I,k G A E,k J B O,k B B J,k F T K,k E K J,k F B K,k I Q K,k D I A,k G D Q,k D I K,k D F G,k A G G,k A T A,k D I G,k D R Q,k J B S,k B D A,k G E G,k G G T,k F F I,k D L Q,k E K S,k I I M,k F M E,k A A T,k E D A,k F L J,k F F M,k A T G,k E B G,k F I D,k F I E,k F I F,k I I I,k I K G,k D F M,k D A F,k G K F,k D D S,k G T T,k D A I,k A E E,k F F T,k I I A,k I L T,k F K D,k E A O,k A Q T,k G G K,k G G L,k D G D,k D L I,k J A A]), ([N F G K,P E G J,P R S T,P B D F,P D E G,P O S T,N D I L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k G A E,k J B O,k J D A,k F T K,k D A M,k G D Q,k A K R,k D I E,k D I K,k D F G,k D J E,k A T A,k J B S,k G E G,k D L Q,k A L E,k I I M,k E B O,k E B Q,k E B R,k A T G,k D L R,k E B G,k I D E,k I D J,k D F A,k B B K,k A T O,k D F D,k I O K,k D F E,k I L T,k A O M,k G T Q,k I L O,k E D K,k F F T,k E D R,k G D B,k E A O,k G I B,k D R R,k I A T,k J A A,k D L I]),
  ([N J K O,P A B D,P B D F,N L Q T,P O S T,N G J K],[k A A A,k A A B,k A A I,k A A Q,k D R I,k D F G,k I S S,k E B R,k E J L,k I B A,k F I D,k D F J]), ([N D I L,P D E G,P B D F,P O S T,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A I,k A A Q,k J B K,k D G S,k E R F,k J B O,k J D B,k F G D,k J B S,k G T E,k J D D,k D S S,k F E T,k G T G,k E J O,k D L E,k F I D,k F T Q]),
  ([N D F J,N G J K,N M O S,N I L R,N F J M,P D E G,P D E M,N F J O,N J K O],[k A A K,k A A Q,k A J D,k G D M,k D G D,k D O G,k I B Q]), ([P E G J,N J K M,N M O S,N J K O,P B D F,P D E G,P D I L,N K L R,P O S T,N D L M],[k A A B,k A A I,k A A J,k A A K,k A A M,k A A Q,k G D K,k E R F,k A E G,k D E A,k D R R,k B A F,k D R I,k A E M,k G T J,k D S E,k I T B,k E D J,k E L Q,k E L S,k B L L,k I S S,k I B O,k J D F,k A E Q,k E M B,k G B Q,k G E Q,k D K B,k D O G,k I B Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P F G K,P D E G,P B D F,N L Q R,P D I L,P O S T,N D Q R,N I Q R,N I L M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k I O E,k A I K,k D D T,k D J D,k D O M,k D O Q,k G S Q,k G T E,k A E T,k A E M,k A K J,k D T A,k E M F,k E D J,k E L Q,k E R A,k I O G,k A K G,k B L J,k B L K,k J A A,k G M L,k D S M,k A O E,k B G A,k J D G,k D K F,k G S L,k D I I,k I I L,k D M J,k E A J,k A M S,k I S I,k E S A]), ([P D E G,P B D F,N D F G,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J D E,k F F S,k D E A,k D J E,k A J T,k A E M,k A K J,k F B K,k A F E,k E D J,k E L Q,k F S R,k E R A,k E M I,k B L J,k E Q D,k E A O,k B D R,k E L L,k E R B,k D O M,k J D I,k J A A,k D E Q,k F T M,k A T D,k I I M,k B B K,k D L T,k E B G,k I I J,k I O K,k D E L,k D R R,k G S O]),
  ([N M O S,P B D F,P A B D,N J Q R,P M O R,N L Q R,P E G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k E A M,k A E G,k B K S,k D E A,k D F G,k B D O,k G T L,k B K T,k A E M,k E B R,k B K K,k E D J,k G B D,k A L T,k D K B,k B S S,k I E J,k A G J,k E D E,k G Q K,k D S M,k F E O,k I S I,k D F I,k I B A]), ([N J K M,N D F J,N L Q R,P M O R,N F I Q,N G J K],[k A A B,k D F I,k D R E,k I B A,k I S I]),
  ([P K L Q,P M O S,P O S T,N F I Q,P F G K],[k A A A,k A A B,k A A E,k I A R,k F E L,k D S G,k J A A]), ([N L Q T,P F J L,P R S T,P K O R,P K O Q,P M O S,P O S T,P B D F,P A B D,N G J K],[k A A A,k A A E,k A A G,k A A I,k A A O,k A A Q,k J A A,k J D D,k J A D,k D I F,k D F G,k I M Q,k I R Q,k E B R,k F F T,k I A O,k E A O,k D R L,k I B D]),
  ([P F J L,P D G K,P B D F,P A B D,P O S T,P R S T,P J K M,N G J K,P K O R,P K O Q,P M O S],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k E D B,k J D O,k I M I,k F F S,k D I F,k D F G,k G T I,k B D G,k E B Q,k E B R,k J B M,k F F O,k D R O,k I R Q,k D R J,k G T A,k D F J,k D R I,k G S R,k G T S,k I B B,k F F T,k I T E,k D S Q,k E A F,k E K D,k J B A]), ([P B D F,N D F G,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J D J,k B B J,k A E G,k B K S,k F F S,k A R L,k D E A,k D F G,k D O Q,k A E I,k B L I,k B S F,k B S G,k B S I,k B S J,k B D A,k B K T,k A R K,k A E M,k F F I,k E B R,k E D A,k F F M,k E D J,k G D O,k A L B,k A M A,k I I A,k B S T,k D A I,k A G J,k G Q I,k G Q R,k G Q S,k A J K,k A Q M,k D S S,k D T A,k D T I,k J D K,k J D M,k I S I,k D R E,k J D Q,k D F M,k D Q I,k F I D,k J B M,k E J O,k J D D]),
  ([N K O S,P F K L,N J L O,P K O R,P R S T,N B D F,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k D R I,k B B J,k F F S,k B S E,k G T G,k I O G,k B D A,k I R Q,k B T J,k F B K,k F F M,k A J T,k G I M,k G A D,k D J J,k D J R,k G G O,k I E I]), ([N L Q T,P M O S,P R S T,N B D F,P O S T,P F G K,N G J K,P J O R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J A A,k B B J,k I M J,k B S E,k A R L,k B R T,k D J E,k D O Q,k G T E,k D O M,k D Q M,k D S G,k D T M,k B I G,k F F I,k D T A,k B D G,k D R E,k J D S,k F F O,k F E T,k I S Q,k I S S,k D R J,k I A R,k I M O,k B F M,k E J G,k E Q I,k E Q E,k I O F,k I Q M,k I Q T,k I T G,k D Q F,k A R F,k I R B,k E Q K,k B T O,k E A G,k D J G,k E G I,k I R E,k E T K,k I D B,k B Q D]),
  ([P F J L,N G J L,N F I Q,P J K M,P R S T,N J K O,P J L Q,N F I M],[k A A E,k A A G,k A A I,k A A J,k A A O,k A A Q,k G T T,k B S E,k F F T,k E Q K,k E A O,k D J G,k I B D,k G S R,k D R L,k B D O]), ([N D I L,P K M Q,P D F K,N K M O,P I Q T,P A B D,P F K L],[k A A I,k A A J,k A A O,k D A M,k B S E,k E D R,k G A D,k G I R,k D J Q]),
  ([P K M Q,N D I J,P E F J,P L Q T,N J K O,P J K M,N L Q R,P D F K,N K M O,P A B D],[k A A A,k A A B,k A A M,k F E L,k B E O,k D Q R,k B E M,k J E B,k E G S,k J A O,k F G T]), ([P D I L,N D I J,P E F J,N J K O,N D M Q,N L Q R,N K Q R,P L Q T],[k A A M,k E G S,k E L Q,k F G T,k J A Q]),
  ([P J L Q,P L Q T,P A B D,P R S T,P F G K,P K O S,P O S T,P J K M,N K M O,N B D F,P A G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A O,k A A Q,k E J K,k F E T,k B B J,k B F L,k F E L,k F G A,k B S E,k A R L,k D J E,k B F J,k F A Q,k I Q I,k I Q O,k F F A,k D Q R,k A R K,k E Q F,k E Q I,k B T S,k J E A,k A I T,k A S E,k D J J,k A G A,k A S A,k E S E,k B T O,k J E D,k I T E,k J A K,k B D O,k D M F,k F F F,k E A O,k F B O,k F F T,k J E E,k D A M,k G A D,k E D M,k D J S,k G G E]), ([N D I L,P L Q T,P J O R,P K O S,P O S T,P R S T,N B D F,P J K M,P J K Q,P A B D,P E G J,P G J L,P F J L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k F E T,k I S Q,k B E O,k F F S,k B S E,k A R L,k D J E,k F B Q,k B E F,k B E M,k G A B,k A R K,k E Q F,k E Q I,k D J G,k B T S,k G A K,k G S R,k G T S,k I B B,k B T L,k B D O,k F F T,k I T E,k I F B,k E A F,k E Q R,k F A A,k D K A])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P F J K,P D I L,P K O S,P O S T,P Q S T,N F I Q,P J K M,N F I M,P J K Q,P D F J],[k A A E,k A A G,k A A Q,k I B B,k G T S,k G D G,k G S R,k I T E,k F B I,k F B B,k E A O]), ([N D M Q,N A D I,N K Q R,P E F J,N J K O,N B D I,N L Q R],[k J A R,k J A Q]),
  ([N K M Q,P D I L,P L M Q,P R S T,P F G K,P K O S,P O S T],[k J A K,k I T E,k F B B]), ([P L Q T,P A B D,P R S T,P F G K,P O S T,N B D F,P J O R,N G J K,P M O R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B J,k F E L,k B L F,k B E O,k F F S,k B S E,k B R T,k D J E,k D O Q,k G T E,k B D I,k B L E,k B E M,k D Q R,k I S I,k F F I,k D T A,k F F O,k E Q I,k D R E,k J D S,k D R J,k F E T,k I S Q,k B S B,k D K G,k B E F,k J E F,k E Q F,k D M I,k D Q I,k D R O,k J E G,k A J T,k E D J,k E G S,k F B K,k A D A,k I D M,k I D Q,k B Q D,k B Q F,k J E I,k D J G,k A L L,k J E J,k E Q Q,k F B O,k D Q T,k J E K,k F A J,k J E D]),
  ([P D I L,P J M O,P M O R,N D I J,P R S T,P A B D],[k A A G,k A A M,k A J T,k E D J,k F B K,k D A J,k I O K]), ([N D F G,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J D R,k B B J,k B K S,k F F S,k B S E,k B L O,k B T D,k B T E,k B T F,k B D A,k B K T,k G S L,k G T D,k G T E,k G T F,k F F M,k D S E,k D T A,k D T F,k D T I,k J E L,k J D T,k E A M,k B D O,k G S O,k G S Q,k D R R,k D S M,k G T J,k I R R,k F E O,k I S I,k B T K,k F A F,k A G A,k E T K,k J E M,k E S A,k D J F,k D A L,k G B D,k E Q K,k D K B,k I E B,k I E J,k G G O,k E D O,k E D R,k I O E,k I O G,k I Q Q,k D M B,k I T B]),
  ([N G K L,P A B D,P B D I,P D F G,P G O S,P O S T,N L Q R],[k A A A,k A A B,k A A E,k A A O,k I L R,k D S K,k B A Q,k I Q L,k F E L,k B A O,k E D R,k I L T,k D I M,k G I K]), ([N I L M,N L Q T,N K M O,P O S T,P G J K],[k A A D,k A A O,k A A Q,k D I E,k D O M,k G S M,k J A A,k A T F,k D T R,k D I M,k I I J,k A O J]),
  ([N L Q T,N K M O,P O S T,P G O S,P G K O,P R S T,P A D I,P B D I,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k I L T,k J E O,k B E I,k D I E,k D J E,k D O R,k A F Q,k E S I,k E S K,k A K J,k B K E,k I L M,k A T E,k A T G,k B E T,k B B M,k D I O,k E E A,k G I K,k G J K,k A D F,k E D R,k F B O,k E I G,k I Q R,k E A O,k G M I,k B A K,k E T D,k I L Q,k G O J,k E D T,k D I F,k I I K,k J E R,k E A D,k B D L,k I K L,k A T L,k I R B,k D I R,k I M E,k G M D]), ([P A B D,N D I L,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k J E O,k B B J,k B Q J,k D A M,k B E I,k F F S,k D I E,k G E B,k E S I,k E S K,k D I T,k A T G,k I L M,k J E Q,k D I O,k G A J,k D I K,k D I L,k I I M,k E B G,k J E S,k B E M,k B K I,k E T F,k E D R,k E T I,k I K S,k I K T,k B B E,k E A D,k D I R,k D J A,k I I K,k G B I,k G I L,k D I F,k B D O,k I M B,k G A I,k D R L,k D R O,k F F F,k I Q I,k E A O,k E D M,k F F T,k G G D]),
  ([P G L Q,N D I L,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k J E O,k J E T,k B Q J,k B E I,k D I E,k A F Q,k B L K,k E S K,k G D T,k A T G,k D O E,k D I O,k E K Q,k E T F,k G I K,k B L Q,k J B S,k E I B,k G A K,k A K K,k I O G,k D J G]), ([N D I L,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k J E O,k J E T,k J F A,k F F S,k G E B,k B L K,k D I T,k G D T,k I L T,k D O E,k F E L,k I K S,k D S K,k D I L,k G A J]),
  ([N A B D,N B D I,P O S T,P R S T,N K L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B M E,k B M F,k B M G,k J E O,k B B J,k D T Q,k B D I,k F F S,k D I E,k D J E,k F A O,k F A S,k D Q R,k F M M,k F G G,k B Q O,k B Q Q,k B Q S,k E S M,k G T E,k G T F,k D R J,k D T A,k D T I,k G J Q,k J D S,k I S I,k F B O,k J A L,k E A O,k J E K]), ([N G J K,P M O R,P O S T,P F G K,P L Q T,P R S T,N J K O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A Q,k J F B,k B A F,k F E L,k D E A,k E L Q,k D S E,k A E M,k J F D,k J E L]),
  ([N K M O,P F G K,P R S T,P O S T,N F K O,P L Q T,N J K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k F E L,k E B G,k F F S,k D J E,k A F Q,k A J T,k E G S,k E L Q,k B D I,k J F E,k D Q R,k D S K,k A J S,k J F D,k F F O,k E R F,k E S M,k A Q I,k E E G,k D B E,k E T F,k F G I,k F O K,k D L J,k B M S,k D J R,k F O M,k I S Q,k D L A,k D L F,k E O D,k E T A,k G J J,k J E K,k F B O,k D T E]), ([P K O R,P L Q T,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k B B J,k F E L,k B E O,k F F S,k B S E,k D I E,k D F G,k D J E,k A J T,k E G S,k E L Q,k B E M,k D S K,k E S I,k A F S,k A J S,k F B K,k J F D,k E Q I,k E S L,k E R S,k I O G,k E E G,k I D Q,k I K B,k D I L,k F O Q,k J F F,k B G A,k I S I,k D T I,k E A J,k G Q S,k G T F,k I I L,k D B G,k D D M,k F G I,k E S M,k B O A,k D K F,k F M S,k F O L,k F A Q,k D R O])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E G J,P L Q T,N L Q R,N B D I,P B E G,N B D L],[k A A A,k A A B,k F M S,k F O L,k B B J,k D R O,k F A Q]), ([P L Q T,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k J F G,k B B J,k F E L,k F F S,k B S E,k D I E,k D F G,k D J E,k A J T,k E G S,k E L Q,k D T A,k D T O,k E A D,k B D A,k E S I,k A F S,k A J S,k F B K,k J F D,k G T E,k B B M,k G T G,k F F M,k I I K,k E R S,k E E G,k B Q Q,k D B F,k D I K,k D I F,k G Q R,k F G I,k I I M,k G T D,k B M T,k B D K,k E B G,k J F I,k B B K,k D K Q,k D K R,k I O K,k F A R,k G J I,k D K M,k F B O,k E S Q,k J A J,k I S D]),
  ([N E G J,P F G J,P O S T,P D F G,N L Q T],[k A A A,k A A B,k A A I,k A A Q,k B B J,k D O Q,k G T D,k F F I,k D K Q,k D K K,k I S A,k E S O]), ([N D I J,N J O S,P J O R,P B E F,N I Q R,N E G K,N B D I,P E G J],[k A A I,k A A Q,k F M R,k F M S,k D J E,k D J M,k B M T,k I D M,k E E R]),
  ([N J L Q,N B D I,N E G K,P O S T,P B E F,P J K O,P J O R,N I Q R,P E G J,N L Q T,N L Q R],[k A A A,k A A B,k A A I,k A A Q,k D R Q,k I S A,k D J E,k D O Q,k J F L,k E G M,k G F D,k F G I,k E M F,k B M T,k F O L]), ([P D I J,P J L Q,N J M O,P O S T,P E G J,N E J K,N E G K,P M O Q,P A B D,P R S T,P B E F,P J K O,P I J O,P J O R,P J K Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A Q,k B F S,k E G O,k F T L,k G F F,k G J Q,k B B J,k D J E,k G D L,k E R G,k E E J,k F B O,k F G I,k E A O,k B M T,k F A M,k F R B,k D R L,k D R R,k F B L]),
  ([N B D I,P D F J,P R S T,P O S T,P B E F,N J M O,N E G K,P J O R,P E G J,N E J K,P M O Q,P J K O,P I J O,P J K Q,P A E F],[k A A E,k A A G,k A A I,k A A M,k A A Q,k J F B,k J F J,k B B T,k F F S,k D E A,k D J E,k A J T,k A F J,k F G G,k F B K,k J F M,k J F O,k F M R,k F M S,k J F L,k D J J,k D J K,k B M T,k I S B,k G J M,k E E T,k F G I,k B K L,k F B O,k E T R,k E A O,k B I E,k E G R,k J A A,k D L S]), ([N G J K,N J M O,P O S T,P R S T,P B E F,N E G K,P M O Q,P A E F,P G K O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k J F J,k A M F,k F G E,k B E I,k D I E,k D I F,k E S K,k A G R,k G T D,k J F K,k A T E,k B A E,k D S B,k D S E,k B B M,k B G G,k J F Q,k F S R,k E Q D,k E A O,k E L L,k D O M,k G S O,k J A A,k D R R]),
  ([N F G K,P O S T,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k J F J,k B K S,k B E I,k A K R,k B Q Q,k D B F,k D I E,k D I K,k D I L,k D F G,k D J E,k A F Q,k A J T,k B K T,k A K Q,k E S I,k E S K,k A G L,k A K J,k A L E,k F B K,k I I M,k A T G,k A J I,k D L R,k E B E,k E B G,k D I O,k F A E,k B B K,k D J A,k I O K,k J F R,k I I K,k J E R,k E A D,k I K B,k A O M,k G J F,k F L I,k F B O,k E I G,k E A O,k G O I,k E T D,k I K L]), ([P L M Q,P E G K,P G K L,N E G J,P B E F,P A E F,P D I L,P I L M],[k A A I,k A A Q,k A J O,k E G R,k E L L,k D J E,k A J M,k F G G,k F G I,k E E E,k B M S,k F O M]),
  ([N E G J,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k J F J,k J F S,k B B J,k B K S,k F F S,k D I E,k J F K,k A G T,k G T E,k B B I,k E S I,k A O R,k B Q O,k D B E,k D I G,k D I I,k D S T,k A R E,k A T R,k I I L,k E S S,k E A J,k I S S,k I S I,k D L E,k D O L,k J E R,k J F T,k E A O,k E K L,k F B O,k F M J,k G J O,k G J R,k D J R,k F I J]), ([P A E F,N A B D,N G K L,P D F G,N J K M,P K L Q,N K L R,N J K O,N F J O,P E F J],[k A A B,k A A K,k A A O,k J A M,k F G J,k D O G,k E M B,k I K I,k G B S,k D I R]),
  ([P F G M,N I Q R,P J M O,P D F G,N D I J],[k A A I,k A A K,k A A Q,k G A T,k G T F,k I O K,k D T I]), ([P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J E O,k J F B,k J F J,k J F S,k J G A,k B B J,k A F Q,k A J T,k A G T,k G T E,k B B I,k A G I,k E R F,k F B K,k D T A,k B D G,k A G G,k A O R,k B A D,k I O E,k I O G,k F F O,k A G M,k D S E,k D R I,k D R J,k E T S,k I S Q,k I S S,k B K A,k B F M,k E O K,k E S S,k E T K,k F A F,k B G L,k F M T,k A R T,k D J G,k E R I,k J D T,k D R R,k B F R,k J G D,k B Q S,k D B G,k J G B,k F M R,k E D J]),
  ([P K L Q,N B D I,P B E F,N J K O,P D F J],[k A A A,k A A B,k E T K,k F A F,k D J G,k F M R]), ([N D I J,P J K R,P B E F,N I Q R,N E G M,N J K O,P E G J,N B D I],[k A A I,k A A Q,k F M R,k F M S,k D J E,k D J G,k B O A,k I D K,k E E R])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D I L,N L Q T,P A B D,P R S T,P B E F,N J K O,N G J K,P K M O,P A E F,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D K G,k I I O,k J A D,k A J T,k E D J,k D J E,k D I K,k A J S,k F B K,k J G F,k D S K,k I S I,k I S T,k D T I,k D R K,k G T F,k A L A,k A K T,k J G G,k E G M,k G O F,k F G I,k E E M,k B O A,k A F G,k F R K,k F O M,k I D G,k D L G]), ([P F G R,P L R S,P R S T,P A B D,P D F G,N D I L,N I Q R],[k A A I,k G K S,k G L E,k D A M,k I R D,k E D R]),
  ([P G R S,P B D I,P A B D,P D F G,N L Q T,P R S T,N G K L],[k A A A,k A A B,k A A E,k A A O,k I M A,k I L S,k B A Q,k I Q L,k B A O,k E D R,k D I M,k G I K]), ([N I Q R,N G K L,P R S T,P A B D,P D F G,N D I L,P F G R],[k A A A,k A A B,k J G J,k I O E,k D S L]),
  ([N L Q T,P B E F,P A B D,P R S T,P D F G,N J K O,N G J K,P K M O,P A E F,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k B G A,k I I O,k J G I,k B B J,k J A D,k D I K,k D A M,k B D A,k G A J,k F F M,k D S K,k J G K,k D J B,k G L M,k J G L,k E D O,k E K J,k G I T,k F L K,k D A Q]), ([P B E F,P K M O,P D F G,P A B D,P R S T,N J K O,N G J K,P A E F,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D K G,k I I O,k J G M,k F F S,k B R T,k D J E,k D I K,k F E L,k A D J,k D S K,k I S I,k E J F,k G A J,k D T I,k A J T,k E D J,k E G S,k G Q S,k A J S,k F G I,k E E G,k B O A,k J F I]),
  ([P J M O,P A E F,P R S T,P D F G,N J K O,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B F T,k B F J,k F F S,k D I E,k G T J,k B G K,k E B O,k E S I,k B D O,k B T K,k I I L,k D I I,k E S M,k J G O,k D B G,k G B I,k G T F,k D T I,k I S I,k J E M,k F A F]), ([P K L Q,N B E F,N I Q R,P R S T,P A B F,N J M O,N J K O,P D F G],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A B I,k B B J,k F A F,k F E L,k I O E,k B I J,k E A J,k D B E,k D B F,k D B I,k A A R,k B B I,k A G R,k E S S,k E T A,k G E B,k E T K,k D S J,k D S L,k E D J,k B S A,k D E D,k J A B,k F B G,k A B J,k F G S,k D S R,k E F O,k E G Q,k I M T,k D A K,k D E J,k I O B]),
  ([N I L M,N L Q T,N K M R,P R S T,P F G K],[k A A Q,k D O O,k G S Q,k J A B,k D S R]), ([P A D I,P I L M,P D I L,P R S T],[k A A E,k A A G,k A A M,k E G R,k F M J,k E A O,k E K L]),
  ([N L Q T,N D I J,P R S T,P D E J,N J K O,P A E F,P A B E,P D I L,N K M R,P F G K,N G J K,N K L Q],[k A A G,k A A I,k A A M,k A A Q,k A B F,k J G S,k I S T,k A J T,k D E A,k J G T,k D R K,k F B K,k F G R,k F G S,k D D E,k D E D,k G M K,k I D K,k E I G,k F L E]), ([N D I J,N B E F,P A E F,P D I L,P R S T,P D E J,N J K O,N K M R,N K L Q],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k F B F,k B M R,k D B E,k D B F,k A R L,k G S L,k G T D,k A R K,k J I A,k D S E,k D B R,k E G S,k E I T,k F G T,k I F B,k D B L]),
  ([N B E F,P D I L,P R S T,N J K O,P A E F,N J M O,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A B G,k B B J,k E A J,k A J T,k F B F,k B M R,k B S E,k D B E,k D B F,k B R T,k B B I,k A J S,k F B K,k A G R,k E S M,k A D J,k B D G,k J G R,k A G A,k F F O,k I S I,k D R J,k D R E,k I O F,k J I B,k F A J,k G J Q,k J A K,k F B O,k B D O,k E A O,k E J E,k F A M,k F B B,k D D B,k D M F,k I T F,k D R K,k G O F,k E I G,k A D G,k F L D,k F I R,k G S G,k D D E]), ([N G J K,P D I J,P R S T,P A E F,N J K O,P B E F,P F G K,P A B D,P I L M,P D I L,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k A J O,k D R E,k B B J,k F A I,k B D O,k A J T,k D J E,k A J M,k F A J,k I T O,k F B K,k D R J,k G J Q,k F B O,k E A O,k E E E,k F A M,k F B B,k D Q F,k I T F,k F O J,k D R K,k D J G,k G O F,k I D K,k E I G,k F L I]),
  ([N A D Q,P B E G,P D I L,P R S T,P D F G,P F G K,N K M O,P I L M,P A E F,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k B B J,k B D O,k A J T,k D J E,k B B I,k D S G,k A J S,k F B K,k F L I,k B D G,k F L B,k I D G,k F F O,k F O M,k D L A,k D L F,k D L G,k E T A,k G J J,k I T F,k F B O,k F B B,k E A O]), ([P K R S,N K M Q,P F G K,P B E G,P I L M,P D I L,P A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k A J O,k I T F,k F F B,k I S R,k B D O,k F B F,k A F I,k D J E,k A J M,k F B B,k B F Q,k B E G,k D S G,k E E F,k E A O,k B I Q,k B E F,k F O M,k F B I,k E M L,k D L F,k G T O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E G K,N E G J,P A B D,P R S T,P B E F,P A E F,P D I L,P I L M],[k A A E,k A A G,k A A I,k A A M,k A A Q,k J G T,k B D O,k A J T,k D J E,k D S G,k A J S,k F G I,k J F T,k B M S,k E A O,k F O M,k E K L,k F M G]), ([N E G J,P F G K,P I L M,P D I L,P A B D,P R S T,P D F G,N K M O,P B E F,P A E F],[k A A G,k A A I,k A A Q,k J I I,k G T E,k D L A,k D B T,k E T A,k J I F,k J I G,k E I G,k D L G,k G M O]),
  ([P F G K,P I L M,P R S T,P A E F,P D I L,N J K O,P D F G,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k J G T,k J G Q,k B B J,k B F K,k B D O,k A J T,k A F Q,k D J E,k J I D,k B B I,k B I G,k F B K,k B D G,k J I J,k F F O,k A G I,k E R F,k A G G,k D R E,k D R J,k J I E,k A G M,k F G T,k D J G,k E T L,k G J L,k F B O,k E A O,k F B B,k I T F,k D R K,k G M S,k I D K,k E I G,k F L I]), ([P I L M,P D I L,P R S T,P D F G,P A E F,N J K O,P A B D],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J G E,k J G T,k J G Q,k J I K,k E A D,k A J T,k B E I,k D I E,k D J E,k E A E,k J I D,k A K R,k D I L,k F B K,k E S G,k E S K,k A K J,k F G I,k A K Q,k I K B,k I J R,k A T G,k B M T,k F B G,k D I O,k F R M,k I L K,k E E M,k G M Q]),
  ([P G K O,P D I L,P R S T,P K O S,P A E F,P D F G,P K O R],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A J T,k B E I,k D I E,k D J E,k F B K,k E S I,k E S K,k I K B,k I J R,k A T G,k A O O,k F B G,k D I O,k A O M,k I L K,k F L I,k G M Q,k E I G]), ([N E G K,P F G K,P M O R,P D F G,N L Q R,N G K M],[k A A E,k D L A,k D K T,k I S I,k E S S]),
  ([P K L Q,N B D I,P D F G,N J K O,P B E F,P F G K],[k A A B,k J G F,k E S S,k B F J,k A G M,k A T R,k D G K]), ([P B E G,N D Q R,P R S T,P F G K,P D L Q,P A B D,P I K M,N I L M,P E G K,P G K L,N B D I],[k F O M,k F O B,k E E G,k G O G,k J G S]),
  ([N D Q R,N E G J,P R S T,P F G K,P D F K,P D I L,N K M O,P B E F,P F K L,N I L M,P A B D,P E G K,P G K L],[k A A M,k A A Q,k A J T,k E D J,k A R D,k D J D,k A J S,k D O K,k J I R,k B M S,k E E S,k F G I,k D J Q,k E G S,k G O B,k J G S]), ([N E G J,P E G K,P G K L,P B E F,P A B D,P R S T,P F G K,P D F K,P D I L,N K M O,P F K L,N I L M],[k A A G,k A A M,k A A Q,k J I S,k A J T,k D J D,k E E M,k E I G,k A J S,k A D F,k A F G,k F G I,k F O M,k B M S]),
  ([P D I L,P A E F,P A B D,P R S T,P D F G,N J K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J G E,k J G Q,k J I L,k E A D,k E D J,k F B F,k A F Q,k E A E,k E A J,k J I D,k J I M,k D I L,k A G T,k G S Q,k J A K,k J I Q,k J I O,k D Q R,k D S K,k I S I,k J I T,k E R F,k D R E,k F A J,k G S R,k F M R,k D J G]), ([N G K L,N D I L,P D F G,N J M O],[k A A B,k A A E,k A A I,k A A O,k A T R,k D S G,k G E B,k D I G,k B D O,k A Q G,k G B I,k B A J,k D I R]),
  ([P A E F,N J K O,P R S T,P A B D,P D F G],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k J G E,k J G Q,k J J A,k E A D,k B E I,k F F S,k D I E,k E A E,k B Q J,k D A M,k J J B,k E S I,k E S K,k G A J,k A T G,k D I L,k D I O,k I J R,k I K S,k G I K,k A D F,k E D R,k E I G,k I R D,k G M Q,k I L K]), ([N I L M,P J K M,N A E F,N J K O,P D I L,P R S T],[k A A A,k A A G,k A A M,k A A O,k A J T,k F B F,k B Q Q,k F B K,k J A K,k I O F,k J A O,k J G S]),
  ([P K M Q,N A D I,N B D I,N J K O,P J K M,P D F J],[k A A A,k A A J,k A A O,k E T L,k F A J,k B S E,k D J G,k A G A,k F M R,k E S B,k B M R,k D D E,k F G R]), ([N D Q R,P A B E,N J K O,N A D I,P D E J,P J K R],[k A A A,k G M K,k G O F,k D D E,k F G R])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P A B E,P G K M,P E G K,P L M Q,N A D I,N J K O,N I Q R,P J K R,P B E I,P D L Q,P R S T,P D E J],[k A A A,k A A B,k A A G,k A A I,k A A M,k J J G,k B B J,k E E T,k E I G,k G Q K,k A D G,k F L D,k B D O,k G S G,k D D E,k F G R,k F I R,k F A M,k D M F]), ([P G K L,N J K O,P R S T,P A B D,P D F G],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J J D,k E A D,k F F S,k B S E,k D F G,k D J E,k A D I,k B Q O,k B Q Q,k B Q R,k B Q S,k B R A,k A F S,k A G R,k E S M,k A G T,k E S S,k E S T,k E T B,k G A J,k A Q J,k G T F,k G M A,k A G A,k B I Q,k B R K,k A J T,k E D J,k D T I,k F B K,k I S I,k D R E,k J J E,k A J O,k J G T,k A J M,k J A Q,k J J F,k F B O,k D S Q,k E A O,k E E E,k E R Q,k F B B,k D D B,k I T F,k D R K,k J J I,k B M R,k F O K,k B R F,k G O D,k I D Q,k E E M,k F R K]),
  ([N J K O,P A B D,P D F G,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J J D,k J J J,k B B J,k F F S,k B S E,k B Q O,k B Q S,k B Q T,k D S G,k B B I,k D S K,k A G R,k G T F,k G E B,k B D O,k F A F,k A G A,k E T K,k D T I,k A J T,k E D J,k J J E,k E S A,k F B K,k J G F,k D Q B,k D D D,k B M R,k I O L,k F G R,k D A K,k E G Q]), ([N B E F,P J K O,P R S T,P D F G],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D B F,k D B I,k G T E,k G E B,k D T A,k A J T,k I O G,k F B K]),
  ([P D I L,P A D I,P R S T,P D F J,N F J K,P F G J,P B E F,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k J G T,k E G M,k A J T,k E D J,k E G S,k F L G,k D O O,k G S O,k E I B,k D A J,k F M R,k E I G,k J A B,k D J F,k D S A,k I M K,k G M T,k E B G,k D J K,k I O K]), ([P J K M,P G M O,P F G J,P R S T,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k B B L,k B B J,k I M K,k G T D,k B D A,k E B G,k B A J,k F F M,k I O K,k I K G,k F B K,k G I J]),
  ([N I L M,N D I L,P A B D,P R S T,P D F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D A L,k G B I,k J J K,k B B J,k G E B,k F F S,k D I E,k D I R,k G E L,k B D A,k G Q Q,k E S I,k F F M,k B S L,k I I K,k G B F,k D I F,k A Q D,k J J O,k A M T,k B A A,k D A Q,k B S Q,k D I K,k G D T,k G A J,k D O E,k D S K,k I O G,k F E L,k E K J,k J G K,k F L K,k D J B,k G L M]), ([P I Q R,N D I L,P A B D,P R S T,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k J J K,k J J Q,k B B J,k E K J,k F B K,k F D T,k I Q K,k I R F,k D A M,k B E I,k B B O,k B D L,k B D O,k B D A,k A T J,k E D M,k E D T,k A T M,k B B T,k F F M,k I I K,k A T G,k A T L,k D I F,k D I O,k D I R,k G A I,k G M B,k G D F,k G I L,k D R L,k B A L,k D J A,k G G D,k F F T,k D T E,k F F F,k G J B,k I M D,k D A S,k D J B,k F L K,k G L M]),
  ([N D I Q,P E K O,P R S T,N D I L,N J L O,N F G K,P J L M,P I J R,N G J L,P D F G,N I Q R,P F G M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k B A I,k D G K,k B D E,k D A O,k G L E,k G I L,k B B J,k G D T,k F F S,k B A G,k G L I,k D J B,k B L K,k D R O,k D I O,k B A L,k I M D,k G I K,k D J A,k F F F,k I M A,k E A O,k I Q I,k F F T,k E D M,k G G D]), ([P A D I,P A B D,P D F G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J J K,k B B J,k B L F,k B E I,k A F Q,k D I E,k A R L,k B B O,k G T G,k J J L,k B L E,k E B O,k E S I,k E S K,k D O T,k B B T,k B T J,k I I K,k B D D,k D I F,k G T D,k J J M,k D S E,k D A M,k G A I,k J J Q,k J J R,k B G I,k D K K,k B D L,k B D O,k I O G,k A T L,k D R L,k D S G,k D O E,k D I R,k I O I,k G A J,k E A R,k J J S,k A F E,k E D R,k F M F,k E E O,k I Q S,k I R E,k E K L,k G Q A,k I M S,k B A M,k E D K,k D J B,k G L A]),
  ([P J L M,P L M Q,N B D I,P B E G,P D G J,N J L O],[k A A A,k A A B,k F A D,k B B J,k D K K,k F A M,k F M S]), ([P G J R,P A E F,P R S T,P D F G,P F G J,N I Q R],[k A A G,k A A I,k A A Q,k G M M,k I D F,k D J E,k E I G,k F L I]),
  ([N E G J,P L M Q,P D I L,P R S T,P D F G,P F G J,N G J R,N J M O],[k A A Q,k D K S,k D K M,k E S Q,k G S O,k I S E,k F B B]), ([P L M Q,P A B D,P R S T,P D F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J G E,k J J K,k J J T,k B D R,k D I E,k B R T,k D J E,k B L A,k J A G,k B B O,k G T G,k J J L,k B Q J,k E S I,k E S J,k A D R,k B B T,k F G I,k A J T,k E D J,k I I K,k A D B,k F B K,k D I F,k B Q G,k I O G,k D T A,k I T J,k G T E,k D Q E,k A K R,k B Q Q,k D I K,k A K Q,k J K B,k A T D,k I I M,k B M T,k B B K,k B G B,k E B E,k E B G,k J K A,k J J O,k I O K,k D I R,k J K D,k F M S,k G D L,k G F F,k G O F,k E E E,k E E J,k E E M,k E I G,k F O L,k F O S,k F R B,k F R K,k D R L,k D R M,k I D I,k B D O,k F B M,k D L O,k D S A,k F Q R,k I D L,k F L F,k D J K,k F G M]),
  ([P A B D,P D F G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k J G E,k J J K,k J J T,k J K E,k B B J,k B E J,k A F Q,k D I E,k D J E,k J A G,k J J L,k B Q J,k E A O,k B D A,k B J O,k E S I,k F G I,k E D J,k F B O,k F F T,k F F M,k I I K,k A K I,k I M Q,k D I F,k G F F,k D S S,k G J I,k G F E,k D K R,k B M T,k F M S]), ([P M Q R,P J K Q,N A B D,P D I L,P R S T],[k A A A,k A A G,k A A M,k E Q D,k F B O,k F S R,k G J Q,k B M E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N B D I,N G J K,P R S T,P D I L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J G E,k A B D,k B M E,k F B F,k D J E,k J A G,k B O L,k F A F,k F A G,k F G G,k B I Q,k B Q Q,k B Q S,k D R J,k G T E,k G T F,k J K G,k D S S,k D T I,k E A O,k F A K,k I S I,k D R E,k J A L,k J J E,k E O R,k F R T,k I T F,k E M I,k D R K,k G O F]), ([P F G M,P K M O,P B D I,P D F G,N I Q R,N L Q R],[k A A A,k A A B,k A A I,k A A K,k A A Q,k B B J,k G T F,k B B I,k D T I,k I O L,k I S I,k G B B,k E L K]),
  ([P M O R,P F G K,P D F G,N K L R,P G M O,N L Q R,P K M O],[k I K I,k I S I,k E S S]), ([N J K O,P D F J,P D I L,P R S T,N G J K,P D F G,N G J O],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k J J K,k B A E,k D S E,k A J T,k F B F,k B L L,k J K I,k D I L,k F B K,k A F E,k E L J,k E L Q,k F S R,k I O E,k E M I,k E Q D,k G O A,k E A O,k E L L,k J G S,k I O F,k D R E,k J K J,k B Q S,k D I R,k J K K,k D O G,k G E Q,k J A M,k I S T,k D R K,k G M S,k D J F,k F G J,k F G T,k F T D,k F K S,k E F R]),
  ([P F G J,P D I L,P R S T,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k A G R,k J K F,k E S M,k A O G,k A J T,k A F Q,k D J E,k G T D,k B L K,k J K I,k E S I,k F B K,k A K J,k D S E,k J K L,k A F E,k E L J,k E L Q,k F S R,k B G I,k I O G,k E M I,k E Q D,k D O E,k D T A,k E A O,k I M S,k G T E,k E L L,k E R B,k B Q Q,k D I K,k D O O,k G S O,k A T D,k I I M,k J A B,k B B K,k E B G,k D S A,k I O K,k G M T,k G E R,k D J K,k F G J,k F G T,k F T E,k F K S,k E F R]), ([P D I L,P D F G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J G E,k J K F,k J K M,k B B J,k D T Q,k A J T,k F B F,k D I E,k D J E,k A K M,k B Q O,k D I F,k D I G,k D I I,k D I J,k F B K,k E S I,k F G G,k A T R,k I O J,k I I K,k I I L,k A F E,k E L Q,k F S O,k F S R,k D J J,k E A D,k E A E,k E A J,k E M I,k E Q D,k A R R,k J I M,k E A O,k D I L,k E L L,k A G T,k E K O,k E S S,k G M O,k J G S,k B L Q,k I S I,k I S T,k G O B,k I L I,k D J Q,k D J M,k F I G,k F I Q,k G E T,k A B M,k F T F,k E F R]),
  ([P F G K,N K M O,N D I L,P D F G],[k A A E,k A A I,k A A O,k A A Q,k G A J,k G T E,k D S G,k B A T,k B D O,k D I R,k G B I]), ([P G K O,P D F G,P R S T],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G E,k J K F,k J K O,k B E I,k F F S,k D I E,k D F G,k B L K,k G E J,k E S I,k E S K,k A G L,k G D T,k B M A,k A T G,k D O E,k D O F,k A E K,k D I O,k I J R,k I K S,k F R S,k F S M,k E M I,k E Q B,k G M Q,k I K B,k I L K,k E L E,k I R D]),
  ([P D F G,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k J K F,k J K O,k J K R,k B B J,k I M J,k F F S,k A F Q,k A A R,k B L J,k B L L,k G E B,k D I L,k B D A,k B A R,k G D Q,k G A G,k G E A,k B Q T,k G A J,k J K Q,k F F M,k D I O,k B O B,k D O G,k A T R,k D K T,k D S G,k D S K,k I M K,k A Q A,k A M E,k B D O,k E O K,k A G R,k G B I,k E T K,k D I R,k D J F,k I K G,k I K I,k F G M,k F S K,k I O E,k E F L]), ([N G K L,P B D G,P R S T,P M O R,P G M O],[k A A A,k A A B,k A A E,k A A G,k A A M,k I K I,k A T R,k B B J,k D G M,k I O E,k A T S,k B D A,k E Q B,k A J J,k F F M,k F S B,k I K G]),
  ([P G M O,N A B D,P R S T,P M O R,P K M O,N D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k J G E,k J K S,k G E K,k B L L,k F F S,k D F G,k G T F,k B M B,k G E A,k I S I,k A G K,k B O S,k J K T,k D O I,k E L B,k I I M,k I J S,k D E Q,k I A R,k E G D,k E G E,k I O E,k I R D,k I S L]), ([P F I Q,P M O S,P K M O,P I L R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k F D L,k B S E,k D J E,k I O E,k E Q I,k I S L,k I R D]),
  ([N A B D,P M O R,P K M O,P R S T,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k J G E,k J K S,k J L A,k F E Q,k B B J,k I S G,k I M J,k B L I,k F F S,k B L O,k D F B,k D T J,k B D A,k B I G,k I S I,k F F M,k B D O,k F E L,k G B E,k J A B,k D L O,k I B J,k I E F,k J L B,k I B A,k I D I,k D F I,k E Q B,k F S A]), ([P I Q R,P M O R,P F M R,P A B D,N J K M,P K L Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A O,k E J L,k I M M,k E K J,k F B K,k F D L,k B S E,k F F M,k G I T,k I B A,k D A Q,k D F I,k D J F,k F L K,k F I D,k G G O,k G L Q,k I E J,k B T T]),
  ([N F I Q,P A B D,P R S T,P F M R,N D I L,N J K M,P M O R,P F G K,P K L Q],[k A A A,k A A B,k A A I,k I A R,k J L E,k E J L,k I B A,k D A M,k I D S,k I O E,k D F I,k D S L,k F I D,k B T T,k G K T,k G L G,k I R D,k E D R]), ([P M O R,N D I L,P K M O,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J F B,k J K S,k J L D,k F E Q,k I S G,k I M J,k F F S,k B S E,k D I E,k D F G,k B I G,k I S I,k G T B,k B D O,k F E L,k A T G,k G B D,k J A B,k D F A,k D K E,k A O J,k I I M,k D E Q,k J L F,k E B R,k B T F,k G T F,k D T J,k J L B,k G K T,k I B Q,k B T T])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P K L Q,P A B D,N J K M,P B D F],[k A A A,k A A B,k A A I,k A A Q,k E J L,k D F G,k F I D,k E B R,k D F I,k I B A]), ([N D F J,P D G J,N G K O,P A B D,P B D F,P R S T,N E G K,N E J K,P J L Q,N J K M,P D E K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k D F I,k D L T,k J L I,k B B J,k D I L,k D F G,k A R S,k B B A,k B D A,k E B R,k E D A,k I I B,k I I I,k I S T,k D L G,k I D G,k E K J,k A E A,k F L J,k F I E,k G K D,k D A D]),
  ([N D I L,P K M O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J L G,k B B J,k A J R,k I M K,k F F S,k B S E,k D I E,k G T K,k D O G,k D R B,k D T I,k E A J,k B D A,k G T B,k G E A,k G F A,k G T F,k G T J,k F F M,k A T G,k B L L,k A L R,k A K T,k B T F,k A L O,k D F A,k B S Q,k B S I,k J L I,k B S M,k A O J,k D S K,k G A G,k I I L,k I I M,k G A F,k D E M,k D E Q,k G S L,k G T E,k D G F,k D K F,k G A E,k D R O,k J L J,k E D E,k F I D,k I E E,k E J T,k D L G,k I S T]), ([N B D I,P K M O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G E,k J K S,k J L K,k B B J,k I M K,k F F S,k B S E,k D E A,k A J T,k B B I,k A E M,k F B K,k B T D,k B T E,k B T F,k I O E,k G T D,k G T E,k G T F,k D S E,k D T A,k D T I,k D T J,k I O G,k I O L,k I S I,k I S L,k D A K,k F A F,k F B G,k E G Q,k I B O,k B T L,k A G A,k J G F,k E S A,k B M R,k D D D,k F G R]),
  ([N D J K,P J L Q,P B D I,P R S T,N M R S,P D I L,N J K M,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J K S,k B Q L,k B B J,k E D J,k A I K,k A J L,k B L I,k B L L,k A I E,k F K T,k G B R,k G E Q,k A O J,k E F R,k D L O,k D O G,k F T B,k I B J,k I J S,k D F B]), ([P K L Q,P D I L,P B D I,P R S T,N F K M,N J K O,N J L M,N M R S,N J K M],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k A F D,k J K O,k B F O,k E D J,k A I K,k D J E,k B F M,k B L J,k B L O,k A E S,k J L M,k E S A,k E I E,k E M B,k A O A,k B R M,k A B E,k A E O,k B M K,k D M M,k A B K,k A F M,k D E B,k A D K,k A R R,k I B A,k E L A,k F L A,k A J G,k E F R,k A J B,k F T B,k I B M]),
  ([P K M O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J K S,k J L K,k J L L,k I M J,k I M K,k D T Q,k F F S,k B R T,k G T K,k A I K,k A J T,k E D J,k E L Q,k B I G,k B F I,k A I E,k E L T,k B L L,k B J Q,k A O J,k J A B,k I I M,k D E Q,k G T E,k D T A,k I O G,k J L O,k I S I,k I S T,k D O G,k D T I,k E A J,k G E Q,k G T F,k G T J,k I I L,k A I F,k B O S,k D E M,k A J B,k A D A,k G S L,k B M K,k F K S,k D R K,k E F R,k F T D]), ([P D I L,N J K M,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J K O,k J L Q,k A I K,k B R T,k D E A,k D L T,k D R E,k A I E,k G S L,k A O J,k A G S,k B O Q,k B T D,k D E O,k A G Q,k A D A,k A E M,k E G S,k F K S,k J G T,k E D J,k E F R,k D O O,k B L J,k B L T,k F T B,k J A B,k F T M,k I J Q,k E A A,k G S Q,k D M Q,k D E I,k G E S,k A F B,k F T F]),
  ([P K M R,P A B D,P B D F,P R S T,P G K M,P F K M],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k J K F,k J L Q,k F F S,k D I E,k D F G,k I K R,k G T B,k E B R,k E B S,k E D A,k A T G,k I D O,k I F F,k I I I,k D F A,k E K J,k F L J,k F M A,k G K J,k F I K,k D B A]), ([N F G K,N F I Q,P R S T,P K O R,N F I M,P M R S,P F J K,N D I L],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k J K S,k F F S,k A K R,k D I E,k D I L,k J A S,k G T B,k I K S,k J A B,k A T G,k I K L,k D F A,k G T Q,k I A T,k F F T,k E A O]),
  ([N J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J L Q,k J L R,k B B J,k B S E,k D F G,k B G B,k D L T,k D Q B,k D R E,k B B I,k E A D,k G A G,k A R S,k E Q J,k A T S,k G S L,k B D G,k B L J,k A R R,k A T R,k A K L,k B T D,k F F O,k G A D,k B S F,k E B Q,k E B R,k D J Q,k G A F,k D L A,k D L F,k J L S,k E A A,k J L T,k G T O,k I A S,k F F T,k D T T]), ([N F G J,N K R S,P A B D,N F I Q,P B D F,P M S T,P R S T,P F G K,N L M R,N F M R,N B F G,N D I L,P G K L,N E F J],[k A A E,k A A G,k A A I,k A A J,k A A Q,k J M A,k D D L,k D D M,k D D Q,k D G R,k A Q K,k A K L,k E A R,k B J K,k D F G,k G T E,k A T T,k F E D,k B D O,k B S F,k B J L,k E B Q,k A Q L,k G A F,k A O K,k D L G,k J A I,k I B S,k I D G,k I E M,k F F T,k E K I,k E K J,k E A O,k F K D,k F M D,k I A T,k G J S,k D G O,k D A E,k F I S]),
  ([P J K R,P D J K,P B D F,P R S T,P A B D,N F I Q,P F J K],[k A A G,k A A I,k A A Q,k I D K,k D F G,k E K J,k E D A,k F L J,k I I I,k G K G]), ([P G J O,N E F J,P B D F,P I L M,P R S T,N B F G,N D I L,P G K L,N K M Q,N F I Q,P M S T,P F G K,N L M R,N F M R,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k J L Q,k A Q K,k I F K,k B B J,k B D O,k F F S,k D F G,k G T D,k G T E,k B D A,k B I Q,k E B Q,k E D A,k A K L,k A Q A,k J M B,k B A T,k F F M,k B S F,k I S R,k I T F,k D D S,k I G S,k A O K,k J A I,k F F T,k D T E,k E K D,k I I E,k F J D,k D G A]),
  ([P M Q T,P D G K,P G K M,P B D F,P A B D,P L M Q,P I L M],[k J B A,k E K D]), ([P F J K,P G K M,P M R S,P R S T,P B D F,N F I Q,P A B D,N D I L,P F G K],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k B K R,k F E F,k A A T,k I A S,k A R S,k B A Q,k A E F,k F F S,k D F G,k G S Q,k G T E,k G T G,k B K Q,k B I L,k E F B,k E M Q,k E B Q,k E D A,k B D O,k F F R,k B I Q,k I I G,k J M E,k D D O,k G S L,k D G G,k D R J,k G T S,k F F T,k E A O,k I B D,k D I B,k D R L,k E D G,k D A E,k J M F,k I T F,k D R K,k I D K,k I E Q,k J M D,k E K J,k D A R,k F M D,k F I T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N A I L,P L M Q,N F I Q,N L M R,P G K L,N F J K,N G K O,P A B D,P B D F],[k A A A,k A A B,k A A I,k A A K,k F J R,k D T A,k F I D,k D F J,k B B O,k I R M,k B B T,k I B D,k D F M]), ([P L M Q,N F J K,P A B D,P B D F,P R S T,N F I Q,N L M R,P G K L,N G K O,P I L M,P A B I],[k A A A,k A A B,k A A E,k A A I,k A A K,k J M I,k B B J,k E A R,k B D O,k D T A,k A E B,k E K I,k I O D,k D F J,k E D B,k F I D,k D Q F,k E J R]),
  ([P G K M,P B D F,P A B D,P R S T,N F I Q,P M R S,N D I L,P F G K],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k F E F,k J M G,k B A Q,k B Q J,k B K S,k F F S,k G S Q,k G T E,k B I L,k A B B,k F F R,k D S T,k B I Q,k J M J,k D Q D,k E A O,k E K L,k F F T,k F M K,k I M Q,k F I D,k D F J]), ([P M Q R,P B D F,P A B D,P K O Q,P J K Q,P R S T],[k A A A,k A A G,k A A I,k A A Q,k E K L,k F F T,k D F G,k F M K,k I M Q,k E B Q,k F I D,k G T S,k D F J]),
  ([P B D F,N F I Q,P A B D,P M R S,P R S T,N D I L,P F G K],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A T,k J L Q,k J M A,k J M K,k D A M,k A E G,k B K S,k F F S,k A R L,k G T E,k E B G,k B B L,k F E S,k A T T,k B A O,k G D O,k A R K,k D S T,k D T A,k F F L,k B I L,k B A B,k A M A,k B I D,k B I Q,k B S T,k D R J,k A G J,k J M L,k D R T,k D S Q,k D T E,k E J M,k I B B,k F I D,k D F J,k D F O,k B B O,k G Q T,k I O G,k I R Q,k E F F,k B B T,k B S L,k E D O,k D E E,k J B M,k G I F,k I B D,k J A B,k D M G]), ([N L M R,P J M Q,N A I Q,P D F K,N J M R,N K R S,P L M Q,N D I Q,N D I L,P K O R,P J K O],[k A A A,k A A E,k A A I,k A A J,k A A O,k I R M,k B B O,k D Q Q,k B S E,k G J B,k B B T,k G A D,k B Q M,k D J T,k F L O,k G L L]),
  ([P J K O,P D F J,P A B D,P R S T,P F G K,P M R S,N B D F,N D I L,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k J L Q,k J M A,k E A O,k D A M,k G E D,k F F S,k G T E,k B B L,k D Q L,k D T A,k F F L,k B G I,k I O D,k I O G,k I R S,k F F B,k I R E,k E D O,k E K J,k G I O,k I E D,k B T O,k J M O,k F F R,k J A B,k J A K,k F E L,k J E B,k D Q R]), ([P L M R,N J K O,N D I J,P E F J,P D F K,P A B D,P R S T,P F G K,P M R S],[k A A G,k A A M,k J L Q,k J M A,k F F R,k J A B,k F F S,k J A K,k J E D]),
  ([P K M Q,P D F K,N D I M,N K L Q,P R S T,P M R S,N J K O,P E F J,P A B D,N D I L,P F K L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J L Q,k J M A,k G A M,k F F S,k B S E,k J E B,k J E D,k G A D,k I R E,k I S T,k G L B,k D J T]), ([N F J K,N M Q R,P M R S,P R S T,N D I L,N F I Q,P F G K,P A B D],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A M,k A A O,k J M A,k J M M,k B B J,k G A M,k E A O,k D A M,k B S E,k B B L,k B T J,k B D R,k F F L,k G E D,k J M Q,k E D K,k A S A,k B F J,k D J G,k B T O,k G A B,k G B T,k J M R,k D Q J,k D Q G,k D Q Q,k D S J,k F F F,k G A D,k I A R,k J M S,k I T F,k D J T,k G L B,k G L L,k I R E,k E E D,k E D R,k D A S,k G J B]),
  ([N M Q R,N F I Q,P R S T,P M R S,N D I L,P F G K,P A B D],[k A A B,k A A E,k A A I,k A A K,k A A Q,k J K S,k J M A,k J M M,k J M T,k E A O,k D A M,k A R L,k B T D,k G A K,k G S R,k A R K,k G T D,k B T L,k F F R,k B T S,k D S E,k I D M,k I E R,k E D O,k G I S]), ([N D F J,N F I Q,P R S T,N I M Q,N B D F,N J K O],[k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J G E,k J K S,k B T L,k B S E,k D J E,k J A G,k B T D,k G T D,k D S B,k D S E,k I A A,k I D M,k E Q F,k I Q K]),
  ([N F I Q,P M R S,P A B D,N D I L,P R S T,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J M A,k J M M,k J O A,k B B J,k D A M,k D G S,k B K S,k F F S,k B S E,k G T E,k F E S,k E K L,k F F T,k F G B,k D S T,k B I L,k F M F,k B J M,k D Q O,k I M Q,k B I Q,k G A D,k J O B,k D J S,k G A K,k G E D,k D J G,k A S A,k G A B,k B T O,k D Q F,k G G E,k E D M,k I Q G,k I Q K,k I S R,k G L F,k D J T]), ([P M R S,P A B D,N D I L,P R S T,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K F,k J O D,k B B J,k G A M,k D A M,k B S E,k D F G,k D J E,k G T E,k F D L,k E B R,k E Q I,k G J D,k D T A,k B T D,k I R E,k F B O,k I O G,k G T D,k E A O,k D S E,k B D R,k E D K,k E Q E,k I D B,k I D D,k B T L,k B T O,k G A K,k G L B,k D J G,k G A B,k J M R,k D Q G,k D Q Q,k I Q M,k G A D,k I S R,k D J T]),
  ([N I Q R,N F J L,P F G K,N M R S,P J K M],[k A A A,k A A B,k A A E,k I O F,k B B J,k E A R,k D S R,k I O I,k G S S]), ([P F K L,N J L O,P L M R,N D I R,N A I Q,P A B D,N E J L,P E G K,P D F K,N J Q R,N M Q R,N K R S,N K M O,N D I L,P I Q T],[k A A I,k A A J,k A A O,k B J T,k J E B,k D A M,k B S E,k D S Q,k E D R,k G A D,k G Q M,k D J T,k G J B,k G L O,k D A S,k F L K])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N J K O,P D F J,N D I L,P F G K,P A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k J L K,k J M A,k J O E,k B B J,k B F J,k G A K,k B L F,k D A M,k G E D,k F F S,k B S E,k B F T,k B K M,k E A R,k B D A,k D J G,k A S A,k A G A,k A S I,k B K O,k E A Q,k F F M,k G A B,k B D R,k D Q I,k J O F,k E D K,k B F G,k E D O,k E K J,k I R F,k G B T,k G G O,k G I F,k A E A,k E D T,k D Q K,k I E E,k F I D,k B G F,k B T O,k B T T,k F F B,k D L G,k J O G,k D Q M,k D Q R,k B D O,k G I T,k G B D,k D A R,k D K E,k F L K,k G L Q]), ([P D F J,P A B D,N D I L,P F G K,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J E T,k J L K,k J O E,k J O I,k B B J,k B L F,k D A M,k G E D,k B K S,k F F S,k B S E,k G T E,k E B G,k B K M,k E A R,k B B O,k G E L,k B D A,k D Q L,k A G A,k D S T,k D T A,k D T B,k B K O,k B B T,k F F M,k B G I,k E J O,k I O G,k I R Q,k I Q D,k F F B,k F I D,k B F G,k E D O,k E K J,k E D S,k G I F,k G I M,k D J J,k G G O,k I E E,k I E I,k I E J,k D L G,k B T O,k B T T,k J O G,k D J O,k D Q M,k B D O,k G B D,k D B S,k D K E,k F O D,k G L Q,k F L K]),
  ([N F K L,N D F J],[k A A B,k A A E,k A R R,k D F R,k F T S,k A I O]), ([P I Q R,N L M O,P D F L,P L M Q,P F L Q,P A E F,P R S T],[k A A G,k E K J,k F B K,k F L R,k G I S,k D K A]),
  ([P D F K,N M R S,P R S T,N D F J,N D I L,P A B D],[k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G E,k J K S,k J L Q,k J M A,k A I O,k J O K,k E A R,k B K M,k B Q J,k D A M,k G E E,k F F S,k B S E,k G B M,k A J F,k E D F,k E A Q,k A S K,k G A D,k B D O,k B E A,k B T D,k B T L,k B T T,k B R F,k D B O,k G T D,k D S E,k D S F,k I F B,k I F O,k J O L,k G L G,k A D F,k E D R,k F K Q,k E I G,k I R D,k E F R,k G O E,k I F M,k D K A,k F T G]), ([N B D F,P E F L,P R S T,P I L R,P A D I,N I Q R,N K R S,P K O R,N D F K,N D F J],[k A A G,k A A I,k A A J,k A A O,k A A Q,k J G E,k J K S,k B T O,k B T L,k B S E,k A L G,k B T D,k I D Q,k G T D,k E Q I,k G G M,k D S F,k I R D,k A D F,k I F M,k E I G,k G M G]),
  ([N F L M,P G K M,N E I L,N K R S,P L M Q,P A B D,N I Q R,P F G K,P R S T,P I L R,P A D I,N D F K,N D F J],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A Q,k B A Q,k D F G,k G S Q,k G T E,k B D O,k E G R,k D T A,k D K A,k I O G,k J O O,k D F J,k E B R,k I D G,k I D K,k D L G,k D R K,k G A F,k G Q I,k B S F]), ([N I Q R,P A B D,P A D I,P R S T,N E I L,P F G K,N D F K,N D F J,N M R S],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A O,k A A Q,k J M A,k E A R,k B K M,k B S E,k A R L,k D F G,k D J E,k I O F,k E A Q,k A R K,k B J G,k D S R,k B J F,k G S Q,k B E A,k J O Q,k E Q M,k I D R,k B R G,k E B R,k F L I,k B T S,k E I G,k G O E]),
  ([N B D F,N D I Q,P K O R,N L Q R,P J K M,P L M Q,N D F K,N D F J],[k A A I,k A A J,k A A O,k A A Q,k B T O,k B T J,k B S E,k A R L,k I F D,k G S R,k A R K,k G G R,k B D O,k B T S,k D K A,k G I S]), ([N F L M,P A B D,N K M O,N A I Q,N D F Q,N F Q R,P J K M,N L Q R,N D F J,N M R S,N D F L,P D E K],[k A A A,k A A B,k A A I,k A A Q,k D G A,k G A R,k B B J,k B D O,k D O D,k I M L,k G S R,k G K J,k I R O,k D F L,k D B A,k F M B,k F I M]),
  ([P A B D,P F G K,P R S T,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G E,k J L Q,k J M A,k J O E,k J O J,k B B J,k B Q J,k D A M,k F F S,k B S E,k A R L,k B R T,k D F G,k G T E,k B K M,k J O K,k J O M,k B D A,k G D O,k A R K,k D T A,k D T B,k E A Q,k A Q I,k D F S,k F F M,k A M A,k B D R,k D F Q,k B S T,k A G J,k J O R,k E D O,k E J G,k E K J,k J O S,k I A T,k A E D,k A E E,k A A T,k E D A,k F L J,k F J D,k F K D,k F L L,k I I I,k A G D,k D G B,k D G E,k G J T,k F L M,k A S L,k A M D,k I I D,k B T B,k A G F,k G S B,k B S R,k G K A,k J O T,k D D I,k A S M,k A S R,k F M D,k D G O,k D M S,k D S G,k I I F,k F I S,k F J A,k F O I,k D A E,k I B D,k G K D,k D I B,k D L G,k F I T,k G K I,k F Q A,k I R T,k B M S,k D A R,k G Q G,k G K G,k D R K]), ([P I Q R,N J K O,P F L M,P F J L,P R S T,P F G K,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J M A,k J Q A,k A R R,k E K J,k F B K,k F D L,k I Q K,k F F S,k B S E,k D J E,k G T E,k G T L,k I M I,k B L I,k B L J,k B L K,k A Q I,k E Q F,k D M S,k D S G,k B D G,k G A G,k J A T,k G I G,k G A F,k F F O,k I S T,k B R K,k D L F,k D M E,k G T O,k F F T,k E A O,k F M D,k I A T,k I B D,k D L I,k D R L,k F L T,k F J B,k I K M,k D K G]),
  ([P J K R,P F J K,P D E G,P B E G,P F L M,P F J L,P R S T,P J O S,P A D F,P B D F,N I Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k J K S,k I D K,k D I E,k D F G,k G T G,k G T L,k I B L,k G T B,k E G E,k F K R,k F M I,k A T G,k I R D,k E F R,k E K L,k D F A,k F S T,k I M S,k E F T,k I D A,k I R E,k E A R,k F T J,k I F G,k I F J,k A F L,k D L I,k D R L,k F T I,k F O T,k I L J,k D K G,k D D O,k G S L]), ([N I Q T,N J K O,P D E G,N D I L,N L M O,P J O R,P K R S,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A O,k D G Q,k I R A,k J K S,k B B J,k D T M,k I S R,k D I E,k B D J,k B E G,k I Q M,k F D A,k B E M,k D R L,k I J Q,k I S T,k G A E,k D E O,k D K G,k F D F]),
  ([P F J K,P A D F,P F J L,N D I L,P F G K,P F L M,P R S T],[k A A B,k A A E,k A A I,k A A J,k A A K,k A A Q,k J F B,k J K S,k J M A,k J Q A,k D F G,k G T G,k G T L,k G S R,k A A R,k B L I,k B L J,k B L O,k J Q B,k D S G,k G D Q,k G A G,k G D S,k B O B,k D M Q,k D M R,k J Q D,k D M E,k I S R,k J Q E,k B E G,k E G E,k B E F,k I A R,k E G B,k I S T,k J A T]), ([P J K O,P F J L,N L M O,P B E J,P R S T,P K O R,P K O Q],[k A A A,k A A E,k A A G,k A A M,k I M Q,k I O G,k F F S,k F F T,k E Q B,k F D L,k I R Q,k E A O,k F S L,k I B D,k D M F])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D F J,P F L M,P F G K,N D I L,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A Q,k J K S,k J Q A,k B K S,k G T E,k G T L,k A A R,k B L I,k B L J,k B L K,k D S T,k D T A,k D M S,k D S G,k G A G,k F T R,k G A F,k B O D,k B R K,k J Q G,k D F J,k J Q F,k B O Q,k F G Q,k G S L,k D K G]), ([P F I Q,P M R S,P R S T,N D I L,N L M O,N J K O,P F G K],[k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O E,k D S G,k B S E,k D J E,k G T E,k B L I,k B L J,k E Q I,k G J D,k G A F,k G D S,k I R E,k F B O,k B R K,k D M Q,k E A O,k A D I,k J Q E,k B D R,k D L G,k E I I,k I B S]),
  ([N I Q R,N J K O,P F G K,N D I L,N L M O,P R S T,N F J L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J K S,k J L K,k J M A,k J Q A,k D Q F,k B B J,k I O E,k D S G,k F F S,k D F G,k J O F,k B L I,k B I Q,k J Q J,k G A F,k G D Q,k I D G,k D L A,k D L F,k D L Q,k D L G,k I A S,k I D J,k I S R,k I T F,k B O T,k I Q G,k F F F,k E G B,k E A O,k G T O,k F F T]), ([N J K O,N L M O,P F G K,N D I L,P R S T,N F J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J L K,k J Q A,k A S B,k D J G,k B B J,k D Q M,k D S G,k D T M,k B Q J,k B S E,k B R T,k D J E,k B L I,k A S A,k B D A,k B D G,k G A B,k G A D,k G A F,k F F M,k F F O,k D Q F,k J Q K,k B R F,k D L A,k D L F,k E I B,k E J G,k I Q K,k G G O,k I A S,k E I K,k I E E,k G T O,k D L G,k F F T,k I T F,k E A O,k F F F]),
  ([P F L M,P F G K,P R S T,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J K S,k J Q A,k J Q I,k B B J,k G T E,k G T L,k B L I,k B L O,k G A K,k B D A,k D T A,k D S G,k J Q L,k F F M,k G A F,k B G J,k I O G,k F F B,k E Q B,k D L G,k F S A,k I E E]), ([N L M O,N F J L,P R S T,P F G K,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J Q A,k J Q M,k A R S,k B B J,k D S G,k B Q J,k B S E,k G T E,k B L I,k D K A,k J Q L,k B D A,k D T A,k G A F,k A L M,k F F M,k B G J,k I O G,k F F B,k E I B,k D L G,k G G O,k I E E]),
  ([N F J L,P F G K,P R S T,N D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J K S,k J L Q,k J M A,k J Q A,k J Q O,k B B J,k D G T,k F F S,k G T E,k B L I,k B D O,k B D A,k I M L,k B J Q,k B A T,k G B E,k G S Q,k F F M,k D J I,k D F B,k B R L,k D L A,k A D I,k G A F,k D S K,k F E L,k J A B,k D L O,k J O F,k I E F,k E K J,k F L Q]), ([N I L M,P F J L,P D E G,N L Q R,N K M O,N D I L,P F G K,P J K M],[k A A A,k A A G,k A A I,k A A K,k A A O,k A A Q,k B Q I,k A F R,k G S Q,k G S R,k G T E,k G A B,k D L A,k D T A,k D J G,k F T Q,k I O G,k I R Q,k E I B,k G I M]),
  ([P F G K,N D I L,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J F B,k J K S,k J L K,k J M A,k J Q A,k J Q M,k J Q Q,k B K S,k F F S,k B S E,k D F G,k D J E,k G T E,k I M I,k A A R,k B L I,k B L J,k A R R,k G T I,k G A B,k A K J,k B A T,k D S T,k D T A,k B D G,k J Q R,k G A G,k G D S,k G A D,k E R A,k D F B,k F F O,k B D O,k B O D,k D M Q,k D M R,k A Q Q,k D J S,k D M D,k B G K,k D G A,k J Q G,k B S D,k D L I,k A Q O,k D J K,k B R O,k D J G,k A S D,k A D L,k I A L,k D R L,k G A E,k D K G,k G S L,k B O Q,k D E O,k I J Q,k I K K,k I K Q,k F F R,k A Q S,k F K O,k I L L,k J O L,k E M I,k I D I,k G M J,k E G E,k I L J,k I R D]), ([N J K O,N I Q R,P R S T,P F J L,N D I L],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G E,k J K S,k J M A,k J Q S,k A J R,k E A D,k B S E,k D I E,k D F G,k D J E,k E A E,k A K R,k B O R,k B T E,k D B F,k D E R,k G A B,k A O I,k A K J,k A K Q,k B A E,k I K B,k D J G,k I J O,k B S G,k G E I,k A O O,k G S R,k E R A,k E R E,k G F B,k A O M,k B D O,k I J R,k I R A,k E B R,k E E R,k F K R,k I R D,k B L J,k B L T,k B M S,k E F R,k I L K,k F T M,k G D S,k F T A,k D M E,k D M R,k A I B,k J Q D,k D G A]),
  ([N G J L,N L M O,P F J L,N F I Q,N F I M,P R S T],[k A A E,k A A G,k A A M,k D R L,k F F S,k I B D,k D R O,k E A O,k G T T,k F F T]), ([N L M O,P A B D,P R S T,P F G J,N G J R,N J M O,N D I L,P F J L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J K F,k D G Q,k J Q A,k B B J,k D S G,k D F G,k G T D,k A K R,k B O R,k B T E,k D E S,k B D A,k B A J,k A K Q,k A A S,k E B Q,k E B R,k E D A,k F E G,k F F M,k D F B,k B S G,k J R A,k A O K,k E F A,k G A E,k G T A,k J A I,k D K M,k D K S,k F F T,k I A Q,k E A F,k I S E,k E K D,k I I E,k F J D,k D G A]),
  ([N I Q R,P F J L,P R S T,N D I L],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J L Q,k J M A,k J Q S,k J Q T,k D G T,k F F S,k B S E,k D F G,k D J E,k E B G,k B B L,k A K R,k B T E,k I O G,k G A B,k A K J,k I O K,k A K Q,k D O E,k D J K,k B S G,k G D T,k E R A,k B L K,k I I K,k E B R,k E D A,k D E L,k A Q B,k I D F,k I D I,k J R B,k B D O,k B J Q,k G B E,k G S O,k D L O,k D K M,k J A B,k G A E,k I I B,k D R O]), ([N J L Q,N G J M,P D E G,N D I L,N L Q R,P M O R],[k D R O,k I R R,k G A E,k D K M]),
  ([P L M O,N A I Q,P R S T,N D I L,N D I Q,N G I Q,N F I Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J L Q,k J M A,k J Q S,k B B J,k B D O,k A E D,k A T J,k F F S,k D F G,k E B G,k A K R,k B T E,k D E R,k B D A,k I M L,k D G R,k A D T,k A T I,k I I J,k A K Q,k F F M,k A T E,k D E L,k B S G,k B B M,k G S O,k G B E,k B B T,k J R E,k I A O,k D G J,k D K J,k G G T,k J B T,k I K G,k D O E,k G D T,k B L K,k E D A,k F I E,k F L J,k J B M,k I I I,k D A G,k J A B,k G K E,k D L O]), ([N G L M,P F J L,N D I L,P R S T],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J Q S,k J R D,k F F S,k D I M,k D F G,k G T I,k A K R,k B T E,k D E R,k E K J,k F B K,k F D L,k F D T,k A O J,k A K Q,k A E D,k J R F,k B S G,k B G K,k D G O,k D L I,k G I B,k I K S,k D O E,k E A D,k G D T,k I I K,k B L K,k D E L,k E D A,k F J E,k F L J,k J R B,k I I I,k D A B,k G K B])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F J L,N D I L,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J F B,k J K S,k J Q S,k J R D,k J R G,k B B J,k D I E,k D F G,k D J E,k J A G,k A K R,k B O R,k D E R,k E K J,k F B K,k F D L,k F D T,k I Q K,k B D A,k G T B,k A K J,k A K Q,k I A M,k J R F,k E G B,k F F M,k A T G,k B S G,k J R A,k D F A,k E R D,k G A E,k I A T,k D K R,k E A O,k F F T,k G T M,k I I S,k D E L,k E A B,k I I K]), ([P A I J,P J L M,P R S T,P J K Q],[k A A A,k A A B,k A A E,k A A G,k F M K,k B B J,k E K L,k E J R,k E A O]),
  ([N A I J,N D I L,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J Q S,k J R I,k B B J,k B Q J,k D I E,k A K R,k B T E,k D E R,k B D A,k G T B,k A K Q,k F F M,k A T E,k A T G,k B S G,k B B M,k D F A,k B B T,k A O S,k A O T,k D F M,k G T D,k D K K,k F I D,k B A E,k B L K,k G D T,k D O E,k I K F,k I O G,k G G T,k E I B]), ([N D I L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J L K,k J M A,k J Q S,k J R I,k J R K,k B B J,k B Q J,k D G S,k F F S,k B S E,k D J E,k E B G,k B B L,k A K R,k B O R,k A D S,k E J M,k F I L,k F J R,k F K L,k E J S,k D Q I,k E K A,k A K Q,k A D D,k A B T,k A E D,k D F M,k B F L,k B G Q,k F M L,k B S G,k E K J,k A G O,k J R J,k E K L,k E G L,k D Q F,k D Q G,k D O B,k B A J,k B D O,k E K K,k D F B,k G B E,k G B G,k D L O,k A B S,k I D I,k E F S]),
  ([N K O R,N G J M,P R S T,P L M R,N F J K],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J K S,k J L Q,k J M A,k J R L,k D O E,k D T A,k B R T,k D E A,k E B G,k B B L,k A J T,k G T E,k F B K,k A I A,k B O R,k B T E,k I O K,k A I Q,k A D A,k A E M,k E G S,k F K S,k E D J,k J A B,k E F R,k B L K,k B M J,k D S A,k G E R,k F T E]), ([P L M O,P R S T],[k A A A,k A A G,k A A I,k A A M,k A A Q,k J K S,k J M A,k J R L,k B D O,k A I K,k A J T,k D O O,k G S R,k A I E,k F B K,k A O J,k I O F,k I I J,k D E L,k G S O,k G T D,k J R M,k I O G,k B A E,k D J G,k J J E,k D E R,k J A K,k J G S,k F A J,k E G S,k F G T]),
  ([P L M R,P L Q T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J M A,k J R L,k J R O,k B B J,k B E O,k F F S,k B S E,k B R T,k D E A,k D F G,k D J E,k A J T,k E G S,k E L Q,k D O M,k B E M,k B J R,k A F S,k A J S,k F B K,k A D A,k A E M,k F B D,k F B E,k E Q I,k E R Q,k I O F,k I O I,k B O Q,k B O R,k B L O,k D D B,k D S R,k I T I,k D Q F,k G S L,k G T E,k I D G,k E E G,k D R K,k D T A,k D L G,k I D K,k I O G,k B Q A,k D J G,k A G A,k F O J,k J J I,k B M R]), ([P E F J,N F K O,P R S T,N B D L,N B D I,P E G K,P B E I,P D E J,N K M Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R L,k J R O,k B B J,k B I J,k D Q S,k F F S,k B S E,k A J T,k D O M,k B D I,k D B D,k E Q J,k F B K,k J G T,k F F O,k I O G,k J E J,k F B O,k D S Q,k E A O,k F B B,k I T F,k D Q E,k J J I,k B M R,k F M R,k F O J,k F A M,k D Q F]),
  ([P L Q T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J M A,k J R L,k J R O,k J R Q,k B E O,k F F S,k B S E,k B R T,k D E A,k D F G,k D J E,k A J T,k E G S,k E L Q,k B D M,k D O M,k B I M,k E A R,k B E M,k A F S,k A J S,k F B K,k A D A,k A E M,k B Q K,k B I Q,k E Q I,k E R S,k B O Q,k B O R,k B O T,k B L O,k F B J,k D D B,k G S L,k G T D,k G T E,k I D J,k E E G,k D R J,k D S E,k D T A,k D L Q,k I D M,k I D Q,k I O D,k A M M,k B Q D,k A G A,k J J F,k J R R,k D J G,k G J L,k I D K,k F B O,k D R K,k E A O,k I T F,k F B B]), ([P J K R,P B E I,P R S T,P F J K,N F I M],[k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k J M A,k J R L,k I D A,k D J E,k G S R,k A J T,k A J O,k F B K,k F B J,k I D K,k E A R,k A L J,k G O I,k A L I,k E I G,k E M I,k F L D,k F R K,k B M R]),
  ([P L M Q,N B D F,P R S T,P F J K],[k A A B,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J M A,k J R L,k J R O,k J R S,k B D R,k B S E,k B R T,k B T I,k D J E,k B T D,k B T E,k G S R,k G S T,k D S G,k A F S,k E Q E,k G S L,k G T D,k E G R,k A R D,k E R Q,k D S E,k A D A,k D D B,k J R T,k D R K,k I S T,k E T K,k I A R,k B Q D,k E Q I,k I B G,k I R A]), ([N B D F,P F J K,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J K S,k J R L,k J R S,k J S A,k B S E,k D J E,k B T D,k A J T,k B I K,k E A O,k G S L,k F B K,k I S T,k F B O,k D R K,k G J D,k I D K]),
  ([P B D F,P R S T],[k A A E,k A A G,k A A I,k A A M,k A A Q,k J R L,k J R O,k D E A,k D O M,k A E M,k E L L,k F S R,k E A O,k E Q D]), ([P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K S,k J L Q,k J M A,k J R L,k J R O,k J S D,k F F S,k B S E,k D F G,k I M I,k A J T,k D O M,k B L O,k B T D,k B T E,k J S B,k A F S,k B D G,k F B K,k A J O,k J G T,k E D I,k G S L,k G T E,k B T J,k F F O,k A J M,k D T A,k A G A,k I O G,k A S B,k D J G,k D K G,k J J F,k A S A,k J E J,k F B O,k E A O,k E E E,k E R Q,k D D B,k J R R,k A K O,k B R K,k B R F,k D B O,k F I A,k J I E]),
  ([P B E F,N B D L,P G K M,P F G K,N B D I,P E F J,P L M Q],[k A A A,k A A B,k F M R,k F O J,k B B J,k G S S,k F A M]), ([N B E F,N L M R,P L M Q],[k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k B S E,k D B I,k A R L,k D T L,k A R K,k I E O,k D B R,k E Q M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N J K O,N F J K,P I L M,P D I L,P L M Q],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k J S E,k D F J,k D J G,k A J O,k E G R,k E L L,k F A T,k B B J,k B F K,k B D O,k D J E,k D T L,k A K M,k A J M,k B I G,k G T D,k D Q B,k B A E,k J J F,k D I L,k B J E,k D S Q,k E B K,k F B D,k J S G,k F M R,k J S F,k F A M,k E E E,k D M F,k F G G,k A L L,k B Q T,k E M T,k I E O]), ([N F J K,P I L M,P L M Q,P D I L],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k E G R,k E L L,k J S I,k B D O,k F B F,k B S E,k D I E,k B R T,k E B L,k B B O,k F B T,k A D A,k F A L,k I O G,k I R Q,k B B T,k I I K,k B Q A,k E J G,k D I F,k A G A,k I A O,k D R L,k E S D,k E T M,k D D G,k D J J,k F G R,k F M R,k B M R]),
  ([N B E F,P I L M,P D I L,P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k J S G,k J S J,k B D O,k I M J,k F B F,k B S E,k D B E,k D B I,k A R L,k D T L,k F B D,k B I G,k G S L,k A R K,k I E T,k E B K,k D R E,k D B R,k I F L,k A M B,k E Q S]), ([P L M R,P I L M,P L M Q,P D I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k J S E,k A J O,k E G R,k E L L,k F A T,k F B D,k G O I,k J S J,k J S K,k B D O,k I M J,k F B F,k D I E,k D J E,k A J M,k E A K,k E B K,k G T G,k E M Q,k B I G,k G T B,k F G I,k B J E,k B F T,k A T G,k J A L,k D J K,k D I O,k E E E,k E E M,k I F A,k F R K,k F R L,k I A T,k I B B,k D L I,k D R E,k F O R,k G Q G,k D E G,k B M S,k I K O,k F R O]),
  ([N F G J,N L M R,P L M Q,N A D F],[k A A D,k A A I,k A A K,k A A M,k A A O,k J S E,k B O Q,k B E I,k D I E,k D I J,k E A L,k E S K,k I K K,k A T G,k E T D,k D I O]), ([P K M Q,P A B D,P L R S,P D I L,P M R T,N F I M,P B E F,N A D F,P F J K,P J K M],[k A A I,k A A K,k A A Q,k J S E,k E T L,k I B B,k D J E,k E A L,k B Q D,k E M M,k F R K,k I B O,k I D B,k G Q F,k I Q F,k E E O]),
  ([N I L R,N B D L,P E G J,N L M O,P F J L,P L M Q,N A B E,N A D F,N E I L],[k A A K,k A A Q,k J S E,k D T L,k E A L,k G S F,k I B O,k B O B,k B Q D,k F O L,k E T M,k D R L]), ([N B D Q,P E G J,N A B E,N L M R,P F J L,P L M Q,P B E F,P I L M],[k A A I,k A A K,k A A Q,k J S E,k F R T,k B D O,k A R L,k D J E,k D T L,k F R I,k A R K,k F R K,k A M A,k I B D,k B O G,k D R L,k F R R,k F Q J,k G S J,k B O B]),
  ([N A E F,N L M R,P L M Q],[k A A I,k A A K,k A A O,k A A Q,k J S E,k J S G,k B Q T,k A R L,k D T L,k A R K,k I E O,k B R G,k E M T]), ([P I L M,P L M Q,P D I L],[k A A A,k A A B,k A A E,k A A I,k A A M,k A A Q,k J S E,k A J O,k E G R,k E L L,k F B A,k J S J,k J S K,k J S L,k B D O,k I M J,k B D R,k B R T,k D E A,k D J E,k A J M,k A R S,k G T G,k B I M,k E A S,k J S S,k B I G,k A D A,k A F J,k E M J,k F G I,k E B D,k F G G,k J S M,k E O E,k E E E,k G S L,k D K G,k D R E,k J S Q,k J S R,k J S O,k G Q F,k E B J,k E E O]),
  ([P F J K,N A D F,P I L R,P B E F,P D I L,P F K L,N I L M,P E G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k J S E,k E M Q,k F B F,k B R S,k D J D,k G S R,k E B M,k A K L,k G S L,k G S O,k D R E,k G T K,k I S I,k B Q E,k B F O,k E T K,k I B A,k E L A,k B Q B,k E J G,k E M M,k F R K,k B L Q,k G T J,k I O E,k I O R,k D R S,k E B D,k I T L,k G Q F,k E E O]), ([N B D I,N A B D,N I L M,N L Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J S E,k B M E,k B M I,k B D Q,k D J D,k E B M,k F A F,k F B I,k F G G,k I S I,k B Q Q,k J A L,k G S Q,k D S Q]),
  ([P B D I,P I L R,P D I L],[k A A A,k A A B,k A A G,k A A M,k J S E,k E L R,k A J T,k E B D,k E L T,k I O E]), ([N L R S,N B D I,P B E F,P D I Q,N M Q R,N L Q R,P L M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k J S E,k B B J,k B D O,k D A M,k D I E,k B R T,k D J E,k D O S,k G T L,k D R A,k E A I,k E B D,k E B M,k I T T,k I M L,k J T B,k A D R,k A K B,k A S S,k B G S,k B I R,k F A G,k I O E,k B K J,k F M R,k A K E,k E I B,k E J G,k E J J,k E E M,k F G I,k I B A,k I J J,k F R L,k D J F,k D I F,k F E O,k I A O,k D S O,k D K J,k G Q J,k F M S,k B M T]),
  ([P J K M,P D F J,P L R S,N B D I,N B D Q,N F I Q,N L Q R,P B E F,P K M Q,N A D I,N I L M,N E I L,N G I Q],[k A A A,k A A K,k A A O,k A A Q,k J S E,k J J F,k G Q L,k I J K,k B B L,k F A J,k D J D,k D T L,k E B L,k D I F,k B B S,k F M R,k F G I,k I R Q,k D J I,k B O D,k I A O,k E T O,k F R Q,k D K J,k G S I,k F M S,k B O B]), ([N F J K,N B D Q,N B D I,N L Q R,P L R S,P B E F,N F I Q,P K M Q,N A D I,N I L M,N E I L,N G I Q],[k A A A,k A A B,k A A K,k A A Q,k J S E,k B R S,k E B M,k A D A,k B Q A,k J T F,k D J F,k D Q B,k F M R,k I S I,k F A F])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I Q R,P K M Q,P B E F,P D I L,N I L M,P I L R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k J S E,k A K B,k B E B,k J T D,k A J T,k F B F,k D I E,k B R S,k D D T,k D J D,k D O M,k E A L,k E B M,k A K A,k A K E,k E I B,k B J S,k J T B,k F D E,k G S M,k E J G,k A F J,k A D A,k F G I,k J T E,k E E M,k A T F,k E E I,k E O F,k D I M,k J T G,k A R S,k G S R,k I B A,k A R R,k I S I,k J T A,k D L T,k D R E,k B M S,k F O O,k G S L,k B O E,k B O Q,k D I J,k E T G,k I K Q,k G S D,k F R O]), ([N E G J,N I Q R,P B E F,P D Q S,N B D I,N L Q R,N A D F,N I L M,N A B E],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k J S E,k J T B,k B M S,k B B J,k D T Q,k A K K,k D I E,k D J D,k D O M,k E A L,k E B L,k I O J,k G S M,k A K J,k I O G,k D K K,k A T F,k E O A,k D J G,k D K G,k A T R,k D I M,k G S R,k G S L,k B O Q,k D I J,k I K A,k I K Q,k F R M,k E T E,k E E O,k E B B,k I T S,k E S S,k D T S,k D I K,k I I M]),
  ([P K M O,P E G J,P B E F,P D I L,N I L M,P I L R,N J K O],[k A A G,k A A I,k A A K,k A A M,k A A Q,k J S E,k B E B,k J T D,k A J T,k F B F,k B R S,k D D T,k D O M,k G T K,k E B M,k B J S,k A E M,k I S I,k J T E,k B T M,k J G F,k E G T,k A I R,k J O K,k A D A,k J T A]), ([P K M Q,P I L R,P B E F,P D I L,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k J S E,k J T D,k B D T,k J T I,k A J T,k F B F,k B R S,k D D T,k D J D,k D O M,k E B L,k B F A,k A F J,k I O G,k J T E,k E G T,k E O F,k G Q F,k A D A,k F G I,k J T J,k G Q I,k J T K,k D R E,k G S R,k J J F,k B Q A]),
  ([P I L R,P B E F,N I L M,P D I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J S E,k B E B,k J T D,k J T L,k B B J,k B K S,k A J T,k F B F,k D I E,k B R S,k D D T,k D J D,k D O M,k E A L,k E B L,k B K T,k B J S,k A D R,k A E M,k A F J,k I M L,k B I F,k B J J,k D S Q,k D T T,k J T E,k G S Q,k E G T,k E J I,k E O F,k B T E,k D I L,k F G I,k I I J,k G Q K,k D I F,k B M T,k E S R,k B A E,k F A K,k I R Q,k F M S,k E S O,k D K J]), ([N B D I,P B E F,N J K O,N I L M,N G J K,N L Q R,P F G K,N F G O],[k A A A,k A A K,k A A Q,k J S E,k B A F,k D D T,k D O O,k G S Q,k E B M,k A Q F,k A E M,k B J S,k B T G,k B T L,k D S Q,k J I Q,k I S I,k D R E,k E T L,k F A J,k D J G,k F M R]),
  ([P J K M,P K R S,P K M Q,P D I Q,P B D I,P A E F,N A B D,N L Q S,N J K O,N G K M,N I L M],[k A A A,k A A J,k A A K,k A A Q,k J S E,k B G A,k B L M,k D O M,k G S R,k D O J,k D S O,k D J G,k I T S,k F G J,k E M A,k E M D,k I O S,k G L J]), ([P B E F,N I L M,P D I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k J T M,k B B J,k A J T,k F B F,k D I E,k D O O,k D O J,k D T L,k E A L,k E B L,k E B M,k B E K,k B B I,k G S M,k B J S,k I B K,k I O A,k A T F,k A L D,k B Q T,k D I M,k A L B,k A O J,k B S J,k I J Q,k I J R,k I J S,k D I J,k D I L,k D I R,k G S L,k G S Q,k I B I,k I B J,k D K G,k J T O,k D S Q,k D T D,k E D J,k E L O,k B L M,k J T Q,k G K Q,k D R E,k I O B,k I S I,k J K J,k E L K,k E O K,k A I I,k G B A,k A I G,k B R L,k B M D,k F G O,k F Q O,k E F I]),
  ([N J K M,N B E F,P D I Q,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k B M R,k B S E,k D B E,k D B I,k D T L,k E B M,k G S L,k D R E,k G T K,k I S I,k D B M,k F A F,k E Q L,k I E K,k J O K,k I O E,k A G A,k E I B,k E S A,k F G R,k D D D]), ([N I L M,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k J T R,k B B J,k A J T,k F B F,k B S E,k D O M,k D O O,k D T L,k E B L,k E B M,k A E F,k B M R,k D B F,k D B I,k J T S,k I M L,k B J S,k A A R,k G S Q,k I B K,k F E Q,k G S R,k E D J,k D S Q,k D S O,k B T J,k D B K,k F A J,k I T T,k A G A,k E G T,k F G R,k J J F,k D D F,k I R Q,k E S F,k E Q K,k I E A]),
  ([N B E F,P M Q R,N I M Q,P L R S,N L Q R],[k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k B M R,k B S E,k D B I,k A R L,k D B J,k D T L,k A R K,k A F T,k I B K,k I E T,k D B R,k E R T,k G J E,k G R M,k D D B,k E I F,k F K B]), ([P A B E,N B D I,P D I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J S E,k J T T,k B K S,k F B F,k D I E,k D E A,k D J E,k D T L,k E A L,k E B L,k A J O,k B D L,k J S T,k B K T,k G T B,k A E M,k B I K,k E A O,k B B G,k B I F,k B J J,k A T L,k B I R,k F B I,k D I R,k B I Q,k E B D,k I M Q,k K A A,k E E Q,k F G I,k A O K,k G T R,k I A A,k A D E,k E G M,k I I R,k B T G,k B T L,k E I F,k F M R,k D I J,k D J G,k E S M,k G J L,k D R J]),
  ([N I L R,N B D I,P G K L,N I M Q,P D L M,P B E F,P M Q R,N K Q R,N A B E],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k J S E,k D I E,k D E A,k D J E,k I B R,k D T L,k E A L,k E B L,k A E M,k I B E,k I B K,k I O A,k I J Q,k I J R,k A L D,k B Q T,k B T G,k D I J,k D I L,k A L B,k F G G,k E S M,k B O B,k D K G,k D R J,k F M S,k G J Q,k E E K,k A F F,k F Q T,k F O M,k G T O,k D L F]), ([N B D M,P F G K,N A B E,N K Q R,N I M Q,P G K L,P D L M,P B E F],[k A A G,k A A I,k A A K,k A A Q,k J S E,k A Q K,k A F F,k B K S,k D J E,k G T E,k D T L,k A Q J,k B K T,k F Q T,k D S T,k F O K,k B B G,k G T O,k I A B,k G T R,k D L F,k A L S,k F O M,k A L B,k B O B]),
  ([N G J K,P I L S,N I M Q,P D M S,N B D I,N K Q R,N A D I,N L Q R,P M Q R,N A B E,P G K L,P D L M,P B E F],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k J S E,k D R J,k D I F,k D J E,k E B L,k G T D,k B J I,k I M Q,k B A E,k D I L,k K A E,k E M G,k G J Q,k J A Q,k J E J,k B M E,k D J G,k E E L,k G T S,k E A T,k E I J,k B E D]), ([N B D I,P D I L],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J S E,k J T T,k K A B,k B K S,k F B F,k D I E,k B R T,k D E A,k D J E,k E A L,k A J O,k B D O,k J S T,k B M R,k B K T,k G T B,k A K J,k A J M,k D S G,k B I K,k E A O,k A F J,k B I F,k A T G,k B I R,k F B I,k D I O,k B I Q,k E B D,k K A D,k B E R,k E G T,k E O F,k G O T,k A D A,k K A F,k G Q I,k G S L,k B M S,k B O Q,k B Q O,k D I J,k F G G,k I I R,k I K Q,k F R A,k G J K,k E E K])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k J T T,k K A G,k B R T,k D J E,k D T L,k E A L,k E B L,k J S T,k E D I,k E L J,k E L M,k F Q S,k F R D,k F S R,k J T D,k A K J,k E A O,k B L I,k I S J,k I B K,k I B O,k I O A,k E F Q,k E M G,k E Q T,k B Q T,k A B L,k F J T,k I J Q,k B O K,k A D A,k F G T,k D I J,k B Q D,k D J G,k E O G,k G J L,k D R J]), ([N F G O,P E G J,P M Q R,N I M Q,N G K O,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k B J A,k B B J,k D T A,k B D R,k A L D,k D I L,k G Q O,k D F G,k D O J,k B I L,k B I S,k D S I,k A L B,k A Q F,k E B D,k J K Q,k B S J,k A I I,k B O T,k B T G,k G A E,k G A F,k A J E,k D L F,k G T O,k E B Q,k E G A,k F J S,k B L M,k B M L,k I O M,k I O O,k E F Q,k G L K,k D R O,k F S S]),
  ([N A B D,P E G J,N B M Q,N G K O,N L Q R,N J L R,P G K L],[k A A J,k A A K,k J S E,k K A I,k B L I,k B L M,k D O J,k G A E,k G A F,k G L K,k D R O,k B R K,k F S S,k F G K]), ([N I M Q,N K Q R,P B E F,P M Q R,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k B J A,k B B J,k B K S,k B D R,k B S E,k D I F,k A R L,k D F G,k D J E,k D T L,k E B L,k B I L,k B K T,k D S I,k G T D,k A R K,k B J I,k E B D,k B B G,k I M Q,k B A E,k D K G,k K A J,k G T R,k I B K,k E E Q,k E M K,k F Q T,k B E R,k I O M,k I O O,k E M G,k B E D,k I E A,k I E T,k E A T,k G A B,k G J E,k D J G,k B R G,k G A K,k F K A,k E F Q,k K A K,k E B Q,k E E L,k B T S,k F M Q,k G O S,k B O B,k G R T]),
  ([P E G O,N D I S,P A B D,N A I M,P L R S,N F M Q,N E F L,N L Q R],[k A A I,k A A J,k A A K,k A A Q,k J S E,k A L F,k A R L,k D T L,k A M Q,k A R K,k G R T,k G S K,k A M O,k G O O,k B S T,k B T S,k G F R,k F K D]), ([P E G J,P F J L,N D M Q,N L Q R,N B D F,P B E G,P D E G],[k K A I,k F M Q,k G A E,k G J M,k D R O]),
  ([N B D F,N L Q R,N F M Q,N G J K,N D M Q,N E F J,P E K L,N D F G,N E G K,N E F L,N A I M,P A B D,N D I S,P L R S,N J M Q,P F L Q,P F L M],[k A A I,k A A J,k A A Q,k K A I,k D A A,k A E L,k B T E,k K A M,k D J L,k A S Q,k B S G,k A R L,k D A M,k D A B,k G T E,k A J A,k A R K,k F K E,k A M L,k D B T,k D L D,k F K F,k B T S,k F K G,k F G F,k B O F,k F O G,k G E M,k D J J,k K A O,k D K G,k D K K,k I R L,k G D J]), ([N E G J,N L Q R,N F M Q,N G J K,N J L O],[k A A K,k A A O,k J S E,k D K G,k D K K,k D I F,k E B L,k I B F,k I R Q]),
  ([N L Q R,P G K L,N G J K,N K Q R,P A B D,P M Q R,P I M Q,P F G O],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k B J A,k B J S,k E K G,k F B I,k F B S,k I M R,k B S E,k D I F,k A R L,k D J E,k D T L,k E B L,k D A M,k G E B,k B I L,k B J D,k D R G,k D G R,k D M T,k B S K,k B K D,k G T D,k A R K,k I E O,k I E T,k B J I,k E B D,k B I J,k B B L,k F K K,k B D L,k G D R,k B B G,k G D A,k E B A,k F F K,k A M R,k B R G,k I R K,k I A I,k B T A,k E E A,k E I Q,k F K I,k G O R,k I G O,k K A M,k A M J,k B S J,k B S O,k G A F,k D L F,k K A Q,k E D D,k F K D,k A G E,k G F Q,k G F S,k G R L,k B S R,k F T R,k A S F,k G T I,k I G J,k K A R,k A G G,k A M K,k F I E,k I K F,k D A E]), ([P B D F,P E G J,N K Q R,P A B D,P G K L,P J K Q,P F J L,P L Q R,P M Q R,N A I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J S E,k B B J,k F D R,k B K S,k E K F,k F B R,k D F G,k D T L,k E B L,k B K T,k A D T,k F J D,k A M Q,k E B T,k B J I,k B B G,k A M O,k I G M,k B S T,k A G D,k G R F,k G R G,k B S J,k B S L,k F T T,k G A A,k A G G,k I J D,k D L F,k F I E,k G F K,k D A E]),
  ([N E G K,N G J L,N D I M,P F J L,P E G J,N B D F,P F G K,N K M Q],[k A A I,k A A Q,k D L B,k G T E,k G S Q,k D B T,k B D O,k F M Q,k D R L,k G D I]), ([N I L M,N B D F,P F J M,P J K M],[k A A Q,k K A I,k G S R,k G B J,k B T J]),
  ([P E G J,P G K L,N D I M,P F G O,P M Q R,P J K M,P L Q R,N K Q R,P A B D,P J K Q,N A I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k B B L,k F E R,k B B J,k B K S,k B S E,k A R L,k D T L,k G E B,k F F K,k F F J,k B K T,k A R K,k B B G,k I A F,k I A I,k K A T,k B T E,k B T S,k K B B,k F A B,k F F Q,k I A K,k F K G,k G D A,k A B R,k G R F,k B O M,k G A E,k G A F,k K B A]), ([P G K L,P F G O,N G J K,P M Q R,N K Q R,P A B D,P I M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k J S E,k B J A,k D R J,k K A S,k B B J,k E K G,k F B I,k F D K,k D I F,k E B L,k D R G,k F F J,k B J I,k B B L,k K B D,k F F K,k D K G,k D K L,k D K O,k G T A,k G S O,k I R L,k F F Q]),
  ([P F G O,P A B D,P M Q R,N K Q R,N G J K,P I M Q],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J S E,k K A I,k B J A,k K B E,k F B S,k I Q B,k B K S,k D T L,k D A M,k D R G,k D K T,k D S G,k B S K,k B K T,k E D Q,k B B L,k B D O,k B B G,k G I E,k F F K,k G S R,k G Q L,k I A I,k B S L,k G B J,k G B F,k F T Q,k G R O,k B S J]), ([N I L M,P A B D,N A I J,N K M O,N F G O,N J M Q,P F G J,P J K M],[k A A G,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k B K S,k A L D,k G S O,k G S R,k E B L,k B K T,k E B F,k A L B,k D G L,k B J J,k I J G,k B S J,k F I E,k I J F,k D I R,k D A E,k G B I,k G B L,k B T G,k D L A,k F I D,k F T Q])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P E G J,N D G K,N A I J,P A B D,N J L R,P D E J,P D E G],[k A A K,k J S E,k K A I,k A G G,k E B L,k G A E,k F I E,k I K D,k D A E]), ([P B D F,N L M Q,N F I M,N G J K,N A I J,P A B D,P D E J,P D E G,P L R S,P E K L,P G K Q,P D E M,P M Q R,N A I M],[k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k F I D,k F K D,k B K S,k D I F,k D F G,k E B L,k A G E,k B K T,k E B T,k B J J,k I G O,k G F S,k G R L,k B S R,k F T R,k G T I,k I G I,k K B I,k D K G,k D K K,k I R L,k G T A]),
  ([P A B D,N K Q R,P M Q R,N G J K,P I M Q],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k J S E,k K A I,k B J A,k K B F,k E K G,k F B I,k F D K,k B K S,k J A F,k D I F,k E A L,k E B L,k B I L,k D R G,k A L D,k B K T,k B I T,k A Q E,k B J I,k E B D,k B B L,k F K K,k A L B,k B I F,k A L Q,k F F K,k B S J,k B S O,k B I B,k K B G,k A O D,k B D O,k F F Q,k B T A,k D M S,k D S G,k G A F,k D L F,k K B J,k B T G,k G A J,k G D E,k D I L,k I J F]), ([N E G J,N F I M,P M Q R,N J M O,N G J K],[k A A A,k A A G,k A A I,k A A K,k A A O,k A A Q,k J S E,k D K M,k D K G,k D K I,k D I F,k E B L,k B B O,k F F A,k G S O,k B B T,k B J I,k F F Q,k D K K,k I R L,k G T A]),
  ([N L M O,P I M Q,P M Q R,N A B D,P E G J,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k B J A,k B B J,k D M S,k D S G,k E Q A,k F B I,k B L I,k B L K,k B L M,k B K S,k D F G,k D O M,k D O J,k E B L,k B I L,k B J D,k G A E,k G A F,k G D B,k B K T,k B B R,k B J I,k E B D,k B I J,k D R L,k D L F,k A O F,k F F K,k I J F,k B R K,k D I L,k F G K,k G A J,k I A G,k F R G,k B L O,k G G G,k G L K,k F R E,k F F J,k F G Q,k F T R,k E B A,k I G I,k I R K,k E G G]), ([N K Q R,N G J K,P M Q R,P B E F],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k J S E,k K A I,k B J A,k K A L,k B K S,k D T Q,k D O J,k E A L,k D R G,k F D K,k K B K,k B K T,k B B L,k B L M,k A O F,k B I F,k F F K,k B I B,k G G J,k K B L,k K B M,k B D O,k B J Q,k G B M,k B J S,k B M J,k E O T,k F Q Q]),
  ([N A B D,N G M O,N G K O,P E G J,N B I L,N J K Q],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k J S E,k K A I,k A A R,k B L I,k B L M,k B K S,k D O J,k G D Q,k B K T,k B O B,k A O F,k G G F,k F Q G,k F G K,k B R K,k B R L,k F Q K,k F Q R,k D S G,k B D O]), ([P B D F,N I L M,N G J K,P M Q R,N J K Q,N A I J,P A B D],[k A A B,k A A G,k A A Q,k F I D,k D F F,k D F K,k E B T,k G S R,k I G E,k D R F,k I S O]),
  ([N I L M,P K Q R,P M Q R,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k B B J,k F F A,k B K S,k B S E,k D O O,k D T L,k B F O,k D K I,k B K T,k I S M,k J A E,k B J S,k B B G,k I I T,k I J A,k E K F,k E O T,k D I R,k A D T,k K B Q,k G B I,k K B R,k B T G,k I A D,k I A J,k G A K,k G S R,k G A D,k F M Q,k D R E,k D D A,k G T K,k G B E,k B T M,k B S J,k E T T,k G R E]), ([N B D F,P G K L,N G K O,P E G J,N D I M,N L M Q,N J K Q,P L Q R],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k B K S,k F B R,k B S E,k D I L,k A R L,k D T L,k B K T,k G Q I,k G A J,k A R K,k B B G,k D R J,k B T G,k B T S,k I S J,k I A D,k I A K,k F A B,k G A K,k E G J,k E Q O,k F M Q,k A B R,k G R F,k D B T,k B O M,k G A F]),
  ([N G J K,P B E F,P M Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K B O,k A S T,k B K O,k B K S,k B E J,k B S E,k D F G,k D T L,k D A M,k F F A,k I S J,k K B S,k D R D,k B K M,k B K T,k I S M,k J A E,k B F L,k D K I,k B D O,k B E E,k F F Q,k B D G,k B K B,k B B G,k I I T,k I J A,k B G R,k D Q M,k D S G,k B E D,k E K B,k F E M,k G A D,k A D S,k B I Q,k E K F,k E O T,k K B Q,k E D L,k K B T,k E B T,k F I D,k F J D,k I G K,k D F M,k G R E,k I G G,k B S J,k D R L,k F T T]), ([P I L M,N J K Q,P D E G,P M Q R,N G L R,P G J O,N F I M,N F I S],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k J S E,k K A I,k F F Q,k B D O,k B K S,k D T Q,k D I Q,k E A L,k B Q J,k B K T,k B B D,k B I F,k B B B,k I J I,k D I R,k I F T,k A O K,k I S J,k I I R,k D M D,k E I A,k G A G,k G D D,k B S O,k G S D]),
  ([N I L M,N D F G,N F M Q,N K M Q,P G J K],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k J S E,k K A I,k D E K,k B K S,k B S E,k E A L,k I B E,k B K T,k G B D,k I I J,k B I F,k D M A,k G R K,k G A G,k B S O]), ([P A B D,P B D F,P M Q R,P G J K],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k B K S,k D I E,k D F G,k G S L,k E A L,k G A L,k B K T,k E B O,k G T B,k E B Q,k E B R,k E B S,k E B T,k A K M,k D I J,k B I F,k A G O,k A T G,k I A M,k D Q A,k I G O,k A K L,k D F A,k I I K,k I F Q,k B S F,k D F J,k I L D,k I G E,k E B D,k I S O,k I G A,k K D D,k F F Q,k K D B,k I J I,k G T S,k E K G,k F K D,k F K J,k G F T,k F I B,k D A R]),
  ([P D G L,P J K Q,P G J O,P M Q R,P A E F,P B D G,P F J K,P G L M],[k A A G,k A A I,k A A K,k A A M,k A A Q,k J S E,k F R F,k D J E,k E A L,k E Q A,k G T S,k E I J,k F K A,k I O O,k E F Q,k I K Q,k F S Q]), ([P J K Q,P I Q R,P F J K,P M Q R,N F G J,N K L Q,P D E O,P B D G,P G L M],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k J S E,k K A I,k F D Q,k B K S,k B Q O,k D I E,k D I J,k A R L,k B R T,k D E A,k D F G,k D J E,k D O J,k A J R,k B I O,k B K T,k G T B,k K D F,k A R K,k E J G,k A J Q,k E B D,k A O F,k A T G,k G K O,k G G B,k D I O,k A I D,k E O J,k F D J,k I G A,k I G Q,k B T S,k B O I,k E B A,k G L T,k E I Q,k E B T,k I R K,k B M O,k A R O,k G T Q,k F R J,k E F D,k E F G,k I Q E])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P I L M,P B D G,P F J K,P M Q R,N F G J,P D E G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k B K O,k F F Q,k B D L,k B D O,k I M J,k B L J,k B L M,k B K S,k D I E,k D I J,k D J E,k D O J,k E A L,k A J R,k B K M,k B I K,k B I G,k G A G,k G D S,k B K T,k G T B,k A K J,k A K D,k D L T,k D M O,k A O F,k A T G,k B M Q,k F D O,k I J I,k D I O,k E M G,k B I L,k G J F,k I K A,k K D G,k D M D,k B I Q,k I S J,k F D J,k E L I,k G G B]), ([N A B D,P G J K,P M Q R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k A T S,k B L I,k B L J,k B L M,k B K S,k D J E,k G S L,k D O J,k G A L,k A T R,k G A G,k B K T,k A K J,k A K M,k D I I,k G K R,k B L T,k A O F,k E R A,k F E B,k I I K,k D J G,k K D I,k B E B,k G S R,k B J S,k B G D,k D L T,k E O T,k D M D,k I I M,k F Q F,k D I K,k G G A,k F D I]),
  ([N I L M,P G J K,P M Q R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D J,k A T S,k B K S,k B D S,k D I E,k D O O,k G S L,k E A L,k K D E,k A T R,k B K T,k F E I,k I T Q,k B J S,k B Q O,k B T D,k B I F,k D I M,k F D B,k E K F,k G A J,k G B I,k I I J,k F J K,k D I K,k D I S,k A B O,k F E E,k B B F,k D M A,k E T J,k G A G,k G R D,k B O O]), ([P G J K,P M Q R],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D J,k K D K,k B K S,k D I E,k G S L,k E A L,k B Q J,k D A M,k K D E,k F F Q,k B K T,k G T B,k D I J,k B T D,k B I F,k A T G,k I J I,k D I O,k G D F,k A D E,k E D L,k E I F,k I O O,k G J K,k I K Q]),
  ([P F L M,P M Q R],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D L,k A S J,k B K O,k B S E,k A R L,k D A M,k K D A,k F D S,k B K M,k A R K,k B M R,k D R F,k D B R,k A A R,k F E S,k G D A,k B I L,k E D K,k E D L,k E B D,k I O O,k K A A]), ([P M Q R],[k A A G,k A A J,k A A K,k A A O,k A A Q,k J S E,k K D L,k K D M,k B K S,k D T L,k K D A,k A R G,k B K T,k B M R,k D B I,k B B G,k A A R,k G T R,k I A K,k K B F,k F F Q,k K B S]),
  ([P F K Q,N F K M,P A B D,P K Q R],[k A A G,k A A I,k A A Q,k E T T,k I G K,k D F G,k B T M,k E B T]), ([N B D F,N G M O,N I L M,N F K Q,P E G J,N A I L,N J K Q,N K L Q,N F K M],[k A A B,k A A G,k A A J,k A A K,k A A O,k J S E,k K A I,k B T Q,k B K S,k B S E,k D I R,k D T L,k B K T,k G B I,k B B G,k B T G,k I A D,k I A J,k G A K,k F J L,k G A D,k F M Q,k A B R,k G R E,k D D A,k B O M,k G B E]),
  ([P K Q R,N A I L,P A B D,N I L M,N K L Q,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K D O,k F J R,k F F A,k I S K,k B K S,k B D I,k B S E,k D F F,k D T L,k E B M,k B J B,k D G I,k D K I,k B K T,k E K B,k A F S,k B K J,k B J E,k F I E,k B B G,k E R R,k I J A,k B G E,k D A G,k D R E,k G R A,k G T K,k B S Q,k K D Q,k K D R,k F I O,k A G B,k G F G,k G R E,k D L M,k B S J,k G A O]), ([N J K M,N D G M,N J L R,P A B D,N A I J,P D E G,N G J K],[k A A K,k J S E,k K A I,k D G F,k D K F,k E B M,k F I E,k G A E,k D A G,k I K E]),
  ([P B D F,P L Q R,N I L M,N G J K,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K D O,k A A T,k B B J,k B K G,k B K S,k E K F,k F B R,k D I F,k A R J,k D F F,k D O M,k D T L,k E B L,k E B M,k F F J,k B K F,k B K T,k A D T,k F J D,k A R I,k E B T,k G R B,k I M L,k B K J,k B B G,k B J J,k F I D,k I G M,k B S S,k D F L,k A G D,k F J J,k I G I,k G R F,k G R I,k G R J,k B S J,k B S R,k B T A,k G A Q,k G A R,k G F J,k D L M,k D O B,k D D J,k G F L,k G F O,k A F K,k K D T,k F E O,k G S R,k D B A,k F O F,k D L A,k G S Q,k I J B,k F I K,k F J O]), ([P G M O,N B D F,P F G J,N J L Q],[k A A I,k A A K,k A A Q,k J S E,k K A I,k K D O,k G T F,k E B M,k B T F,k B K J,k G A I,k I J E]),
  ([P G J L,P D E G,N G J K,N G K M],[k A A A,k A A K,k J S E,k K A I,k K D O,k A T Q,k E B M,k G A E,k G A F,k B K J,k D K F,k D L A,k F E O]), ([P D E G,N B D J,N I L M,N E F J,N B D F,N J L O,N G J K,N G M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K A I,k D A S,k B K S,k D I R,k G B E,k G B O,k D T G,k G B I,k D D A,k B T E,k G S Q,k K E D,k D K J,k F M Q,k G A K,k D J F,k F E O,k G B M,k D L A,k F O E]),
  ([P J K M,P J R S,P F J R,P A B D,N E F J,N B D F,N G K M,N I L M],[k A A A,k A A I,k K A I,k K B B,k B B L,k I M K,k D A L,k B T K,k D J K,k D S O,k G O L,k I R G,k E E A]), ([N J K M,P L Q R,P A B D,P F K R,N K Q R,N G J M,N B D F,N E F J,N G J K],[k A A B,k A A I,k A A M,k A A Q,k J S E,k K A I,k D J F,k D R E,k D A M,k G A K,k G T K,k B T K,k B T M,k G T J,k D R S,k I T K,k I T M,k I R J,k G O M,k E E A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P L Q R,N G J K,N I L M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K E A,k B B J,k F E J,k B K S,k B E J,k E K F,k B S E,k D I F,k A R J,k D T L,k E B M,k F F J,k B K T,k K D S,k G S O,k A R I,k B K J,k B G R,k K E B,k B B G,k B T R,k D I R,k G B I,k B T E,k B T G,k G S Q,k I A F,k I A J,k A I S,k G A B,k G A D,k F J F,k K E E,k B S J,k G R R,k G R S,k K E G,k F E O,k K B B,k K E F,k D S O,k D J K,k I S F]), ([N G M O,P D F J,P A B D,N I L M,N L Q R,N B D F,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k B B J,k D T I,k B S E,k D I R,k A R J,k D O M,k D T L,k E B L,k B Q I,k D A L,k G E D,k B D A,k G B I,k A R I,k F F D,k A B B,k B T E,k B T G,k B T R,k G S Q,k I B K,k I E T,k D L A,k D S O,k I T R,k I T T,k B E R,k F E M,k B E Q,k I E K,k E D S,k G A D,k D J Q,k G B K,k B T O,k F O A,k A S A,k D D A,k I O G,k I R Q,k G B E,k A K F,k E F L,k B S J,k G G R,k G I M,k D B Q,k G R T,k D J I,k G O O,k F S I,k E E A,k I E G,k I R I]),
  ([P J K M,N B D F,N L Q R,N G J O,P A B D,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A O,k A A Q,k J S E,k K A I,k K B B,k B B L,k A T B,k I M K,k E B M,k D A L,k B T K,k A T G,k K E J,k D I O,k B A J,k G T F,k I K T,k I O K,k B T F,k E D O,k G I K]), ([P G M O,P K M O,N L Q R,P F G K,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k J S E,k K A I,k I M J,k G T E,k G T F,k E B M,k B Q J,k B A R,k B T F,k I K T,k D I O,k J K K,k G I K,k I O E,k E I B]),
  ([N I Q R,P J L R,P F G O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k B B J,k I O E,k B S E,k D J E,k D T L,k E B D,k I D J,k I O T,k E Q G]), ([N D I Q,P K L Q,P D F K,P F K Q],[k A A E,k A A J,k A A O,k G I Q,k B S E,k D J O,k G G Q]),
  ([N B D F,N G J K,N I L M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K E I,k B B J,k D T Q,k B S E,k D I F,k A R J,k D J D,k D T L,k E B M,k D A L,k G S O,k G T D,k A R I,k K E K,k B T R,k B A A,k D R E,k D I K,k G T K,k I S I,k K E L,k B T M,k B F O,k D I R,k B F M,k F F A,k G B I,k B T G,k I E L,k K E O,k A F E,k E D O,k E D Q,k J T S,k I D J,k I O E,k I O J,k K E M,k I O R,k E F S,k I E K,k I E A,k E G I,k E M S,k A I S,k E M R,k E E B,k D J F,k K E E,k E T K,k B O M,k B Q B,k G R S,k G T J,k D R S,k I T L,k I T M,k E E O,k G Q D]), ([P K M O,P B D F,P A B D,N L Q R],[k A A A,k A A I,k A A K,k J S E,k I M K,k E B M,k J L I,k I S I]),
  ([P D F J,P F G Q,P J K M,N I L M,P B D F,P A B D],[k A A A,k A A I,k A A J,k A A K,k J S E,k K A I,k K D O,k F I D,k F M O,k E B L,k E J M,k G D S,k E J Q,k D O B,k A O B,k G B G,k B S R]), ([P F G K,P F J L,N F I S,N E J L,N K M O,N I L M,N L Q R,P J K M],[k A A J,k A A K,k A A Q,k J S E,k K A I,k D O M,k G S Q,k D T L,k J Q R,k D S O,k B S J,k I T T,k G S I,k I G I]),
  ([P F G Q,N L Q R,N I L M,P J K M,P F G J,P B D F,P A B D],[k A A A,k A A G,k A A J,k A A K,k A A Q,k J S E,k K A I,k A A T,k K E R,k K E S,k B B L,k A E G,k D F F,k G S R,k E B L,k D A L,k B B S,k E B R,k E B T,k D F J,k F T O,k D F L,k E J Q,k I O G,k I R Q,k A L K,k F I F,k E D O,k A S G,k I A O,k B S L,k I G J,k D K J,k G I F,k K E T,k A K Q,k D D R,k B S G,k I K F,k G G T]), ([N G J K,N I L M,P A B D],[k A A D,k A A O,k A A Q,k K E I,k K E Q,k D I E,k D I F,k K E R,k E B O,k G S M,k D R E,k A T F,k K F A,k D E T,k D F E,k A Q R,k B B E,k I E S]),
  ([P E J O,P B D F,P A B D,P D E G,P G J O,N G L R],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k A E G,k B K S,k D F G,k E A L,k D A M,k G D O,k B K T,k E B R,k E B T,k G S D,k A L Q,k B I F,k I D M,k G R D,k E D O,k I G D,k G I B,k G S E,k I K Q,k E K F,k I G M,k F J D,k G F I]), ([P B D F,N I L M,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F B,k D I E,k D F F,k E B M,k A T S,k G S L,k E B O,k G S M,k E B R,k E B S,k E B T,k A T R,k A K M,k D I I,k D I J,k A T F,k I A M,k D Q A,k A K L,k D E T,k I I J,k I I L,k I F Q,k B S F,k J L I,k I L D,k E B D,k I G A,k K F D,k B S O,k G A G,k G B F,k D L T,k D M L,k I I M,k I S I,k D E Q,k E K F,k I G M,k F J D,k F J Q,k G F M,k F I B,k D A T]),
  ([N I L M,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K F B,k K F E,k B K S,k B S E,k D I E,k D O M,k E A L,k D A L,k A T S,k G S L,k B K T,k G S M,k A T R,k B T D,k D I J,k B I F,k A T F,k A F O,k E S I,k G A J,k G B I,k D I M,k I I J,k D I K,k D I R,k I I M,k D L T,k D T S,k G A G,k I M G,k I T T,k B S O,k E T G,k G R D,k G R Q,k G S D,k E T J,k G O K,k G Q B,k I M F,k E E A,k I R J,k I K Q,k E R M,k G I B,k I T S,k A F E,k E E O]), ([N F G J,N B D F,P A B D],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k J S E,k K A I,k K D O,k B T D,k K F F,k B E I,k D I E,k D I J,k E A L,k D A M,k E A O,k B D L,k E S K,k I L A,k A T G,k A T L,k D I O,k D I R,k E T D,k G I L,k I K K,k A F E,k E D Q,k E E M,k I Q A,k G M R,k D T K])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P D I Q,N B D F,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F F,k K F G,k B B J,k I M J,k B S E,k A R L,k D J E,k D T L,k E B L,k B Q J,k D A M,k E A O,k B D O,k G S L,k G T D,k A R K,k A B B,k E I B,k A F E,k E D Q,k B D R,k B I G,k D S G,k B T S,k E F J,k I O E,k I O G,k E Q E,k D R E,k E B D,k B A E,k D K G,k I O F,k I O T,k D I L,k E B K,k G A J,k I Q A,k B T G,k E A S,k J S G,k J S S,k I B T,k I D J,k I E A,k I E O,k I Q F,k E E R,k F Q I,k E I S,k E E O,k D J G,k G Q E,k G A K,k G R T,k F M Q,k B O B]), ([N E G J,N J M O,N F I Q,P F G J],[k A A B,k A A K,k A A Q,k J S E,k K D O,k D K M,k G S L,k E B L,k I A Q,k D K G,k I R S]),
  ([P J K O,P F J M,N D I Q,N B D F],[k A A I,k A A K,k A A Q,k J S E,k K D O,k G T G,k E B L,k B T J,k I R S,k G I O]), ([P F G O,N B D F,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F F,k K F G,k K F I,k B B J,k I M J,k B K S,k B S E,k A R L,k D J E,k D T L,k B Q J,k D A M,k E A O,k B D L,k B D O,k G S L,k G T D,k B K T,k A R K,k G G M,k I F E,k A B B,k A R M,k B I G,k D S D,k B B G,k B T S,k I D J,k G G S,k E F J,k B T T,k D R E,k G I S,k B F F,k E F L,k B R I,k D B S,k D K A,k B F E,k F S J,k E D S,k I E T,k E K F,k F F J,k F J I,k B G M,k B G O,k G G I,k I A F,k D R L,k B G K,k F J F,k F J M,k K F J,k D J K,k F Q J,k K F K,k B O B,k D A R,k G S A,k G J A,k G M E,k E B I,k E B K,k I R J,k G O Q,k E E A]),
  ([N B D F,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k J S E,k K A I,k K D O,k K F F,k K F I,k K F L,k I M J,k D I E,k E B L,k B D L,k B D O,k B T G,k A O L,k B I G,k A T L,k J K Q,k D I R,k D I L,k G I L,k I L B]), ([P J L M,N J L O,P A B D],[k A A A,k A A B,k A A E,k A A I,k A A Q,k K D O,k K F M,k B B J,k D F G,k E A O,k E B R,k E J R,k I B D,k F I D,k D F M]),
  ([P F G J,P F J K,N E L M,P A B D,P G J L,N J M O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A Q,k J S E,k K A I,k K F F,k K F M,k I M J,k D F G,k G S L,k G T G,k D T L,k B D O,k E B S,k E B T,k D K G,k B I G,k G A E,k D R E,k B S J,k I F I,k G S J,k E B K,k E K E,k I G L,k F J D,k D G A]), ([N J K O,N D I Q,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F F,k K F M,k B F J,k B S E,k D I E,k A R L,k D F G,k E A L,k E A O,k B D L,k B D O,k K F O,k G D O,k E B O,k G T B,k A R K,k E B R,k E B T,k B G K,k D Q F,k D R L,k A T G,k A T L,k A M A,k E D B,k G A B,k D F A,k D F B,k B S T,k D F J,k I A T,k G I I,k D L I,k K F Q,k A K L,k D E O,k B S F,k I L A,k G I B,k A R B,k I K Q,k A R A,k E K F,k I G M,k F J D,k A S O,k D G A]),
  ([P J K O,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F F,k K F M,k B B O,k B K S,k B S E,k D I E,k A R L,k D F G,k D T L,k E B L,k E A O,k B D L,k B D O,k B B T,k B K T,k G D O,k E B O,k A R K,k E B R,k E B T,k F B T,k B D B,k K F O,k B B G,k A M A,k I I K,k D R L,k B S T,k D E L,k I A O,k K F J,k I R Q,k G A E,k E K F,k I G M,k B S J,k F J D,k G R F,k A G D]), ([P A B D],[k A A B,k A A D,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K F F,k K F M,k K F S,k B S E,k D I E,k D F G,k D T L,k E A L,k D A M,k B D O,k B F J,k K F R,k G D O,k E B O,k E B R,k B G K,k K F O,k A I L,k E D O,k D R L,k A I J,k I D J,k A O M,k A L B,k I K A,k B S J,k D E O,k G A E,k K F J]),
  ([P F G J,N E G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K F T,k D E A,k D J E,k G S L,k D O J,k E B L,k E B M,k B L K,k B L M,k A M I,k B R J,k D K F,k D K G,k A D I,k B B L,k F E Q,k B B O,k I O G,k D L A,k B B T,k E I L,k D K K,k K F J,k I A O,k B D B,k I R Q,k B D L,k E O T,k G B G,k G B L,k G S Q,k F Q L,k D O A,k B M A,k B O J,k I R G,k I S F,k F Q E,k E F E,k G K L,k I F R]), ([N I L M,N K L Q,P G K L,P B D G,N J M O,P F J K],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K F T,k A R S,k B K S,k E A J,k D I E,k D F F,k G S R,k D O J,k G A K,k B L J,k B L M,k A R R,k B K T,k A G L,k B L Q,k G A G,k G B F,k A O F,k E L B,k D L T,k D M K,k G T K,k I I M,k I S I,k I T M,k D I K,k E O T,k F Q D,k F Q F,k B Q E,k G G A,k G K M,k F D I,k I F S,k I T K,k E G G,k I R J]),
  ([N F I Q,P B D G,P G J O,P F J K,P G K L,N J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k I B A,k I M J,k A E I,k D I E,k D F G,k G T D,k D O J,k E A L,k B Q J,k G A K,k E A O,k B L J,k B L M,k K G B,k G T B,k I L A,k B L Q,k G A G,k B D L,k B D O,k A T G,k A T L,k B I G,k D I O,k D I R,k D L T,k I A T,k A R B,k E K R,k I B B,k D L I,k I K K,k A O M,k B O Q,k B J E,k E B I,k I K A,k E B K,k E I B,k E O S,k G I B,k B O L,k I K Q,k E F L,k I R J,k F S E,k E G G,k G K Q,k I G B]), ([P I L M,N G L R,P G J K,N I Q R,N I Q S,P L M R],[k A A A,k A A B,k A A I,k A A J,k J S E,k K A I,k K F T,k B E A,k I Q A,k B D O,k I M J,k B L J,k A T K,k E B K,k B I G,k G A G,k I L E,k D L T]),
  ([N F I S,P G K L,N J M O,P F J K,P G J K,P G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k D I E,k D J E,k G S L,k B L D,k D O J,k E A L,k G A K,k G A L,k E A O,k B L I,k B L J,k B L M,k G T B,k A K J,k B Q O,k B L B,k B L Q,k B L T,k G A G,k G D S,k A T G,k E R A,k K G D,k D M R,k D I O,k A R Q,k E I L,k I L G,k I O E,k E K M,k E B D,k I G A,k G K O,k E L G,k I K K,k K G E,k G B F,k G S R,k K G B,k D M K,k D L T,k E L F,k I I M,k I T M,k G K M,k D E Q,k I F S]), ([N I L M,N I S T,N K L S,N K L R,N J M O,P F J K],[k A A B,k A A J,k A A K,k A A Q,k J S E,k K A I,k K F T,k G S R,k D O J,k B L J,k B L M,k G A G,k G B F,k G K R,k D L T,k D M K,k I T A,k I T D,k B E S,k B E T])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N E G J,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k K G A,k B B J,k B S F,k A K K,k D I E,k D F G,k D J E,k B L D,k E A L,k E B M,k E A O,k B L J,k B Q O,k D I F,k D I G,k D I I,k D I J,k B B I,k G T B,k A K J,k B L B,k B D R,k G A G,k G D S,k G A L,k A T R,k A T G,k E R A,k E R B,k D M R,k B L T,k D I O,k I I K,k I I L,k I J T,k I L F,k D J G,k K G D,k K G F,k A I M,k E I L,k E I M,k E I Q,k I K A,k I O E,k I O Q,k E K M,k E B D,k K G G,k B O Q,k B E Q,k B D F,k E G F,k I O L,k D L T,k I F I,k E B K,k I Q A,k E A S,k I K K,k B F B,k I Q F,k B F D,k E G K,k E A T,k I G R]), ([P F J K,P J L M,P E G J,N E G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A Q,k J S E,k K A I,k K D O,k K F T,k A M G,k A R S,k B B J,k B R T,k D F G,k D O J,k G A K,k E A O,k B L M,k A O Q,k B L Q,k I B D,k G T E,k E J G,k E K T,k B R K,k I O E,k F G K,k E B D,k E M E,k I O T,k G L K]),
  ([N I Q R,P G K M,P J L M,P B D F,N F J K],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k K G I,k B B J,k I O E,k D J E,k D O J,k E A L,k E B L,k A J R,k E A O,k B L I,k B L M,k I O I,k E B D,k I O G,k A J Q,k E O O,k F F E,k E R J,k G L S,k J S S,k D E D,k D J G,k B M O,k B A E,k A E O,k F G M,k F S G,k D I L,k E M E,k G L K,k I O T,k E F M,k E I M,k E B J,k I A S]), ([N L M O,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k K G I,k B B J,k B I I,k D S G,k D I E,k B R T,k D O J,k E B L,k A J R,k B Q J,k E A O,k B L I,k B L M,k B I G,k G T B,k A J Q,k G A E,k G A F,k A T G,k B M O,k D R L,k D L A,k D I O,k B G M,k E O O,k K G J,k F F J,k K G K,k E I B,k E J G,k I A T,k D L I,k G I B,k I K R,k I K S,k E B K,k B R K,k F F G,k F G O,k G L S,k E F L,k F S G]),
  ([N G K O,N K M O,P I Q R,N F J K,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k B A T,k D Q B,k K G I,k K G L,k B B J,k B E K,k D I L,k D O J,k B L I,k B L K,k B L M,k D I R,k B D O,k G B E,k G B G,k G S Q,k B R L,k D L L,k D L M,k D O B,k D L A,k I T T,k E O L,k F I I,k F T Q,k G A F,k F E M,k F G O,k G L R,k E F K,k E F L,k F Q B,k F S F,k I A E,k D S K,k F F J]), ([N K M O,P I Q R,N F J K,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A Q,k J S E,k K A I,k K F T,k K G I,k K G L,k K G M,k B B J,k B K S,k D I E,k D F G,k D O J,k E A L,k E B L,k B Q J,k B L I,k B L K,k B L M,k B D O,k G E J,k G T E,k B D A,k B K T,k E B F,k F D E,k E I B,k E R F,k E R J,k E R L,k G A E,k G B G,k B M A,k B J J,k I J M,k G G T,k D I F,k B A E,k B R Q,k D O A,k I J D,k D I M,k I K F,k E O M,k A D O,k I T T,k F F J,k F M T,k F G O,k I K S,k I T R,k B O R,k E F L,k I R I,k F S D,k E G G,k G K O,k I G A]),
  ([N J L Q,N F J L,N G J L,P G M Q],[k A A K,k A A O,k J S E,k K D O,k I A E,k E B M,k D I R,k B K J,k I J E]), ([P I Q R,N F J K,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k K G I,k K G L,k K G O,k B B J,k A E G,k D I E,k B R T,k D O J,k E B M,k B Q J,k B L I,k B L M,k B D O,k G E O,k I M K,k F D E,k E J G,k B K J,k E I B,k G A E,k G B E,k B M M,k D J F,k I J L,k D L M,k G A B,k D I K,k K G Q,k B F L,k F F J,k F F A,k I S I,k E O K,k I A R,k D K T,k G I A,k I K J,k B R L,k D L L,k F G O,k I T T,k E F L,k F E M,k F S F,k G L R]),
  ([N G K L,P J K R,P D I Q,P L M O,N L Q S,N K L R],[k A A A,k A A I,k A A J,k A A K,k J S E,k K A I,k K F T,k B A S,k B D O,k E B M,k B Q J,k B L I,k D T D,k I K I,k G B E,k I O S,k D L L,k E I D,k I T S]), ([P K L Q,N F J L,P F G K,P D I Q,P L M O,N K L R,P B D J],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K F T,k B B J,k E M B,k F E K,k B D O,k D J E,k D O J,k E B D,k A A R,k B L I,k B L M,k B M R,k G B E,k G L J,k B O A,k K G S,k E O B,k I A R,k E M M,k I O S,k I O T,k D L G,k I D T]),
  ([N F J K,P B D F],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K F T,k K G I,k K G L,k K G R,k A E G,k D O J,k E A L,k E B L,k E B M,k B L I,k B L M,k B D O,k I O E,k I O G,k E R J,k G K R,k G L D,k D E D,k D J G,k B A E,k B E L,k A E O,k G A B,k D I L,k G S Q,k K G T,k D S K,k I S I,k G A F,k D L A]), ([N L Q R,P L R S,N G J L,N E G M,P B D J,N G J K,N J K M,N D F J],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A Q,k J S E,k K F T,k D R E,k A E R,k B B J,k D F G,k D O J,k E B M,k B L M,k I S I,k J D L,k E M B,k E K T,k G L J,k I O T,k I O S,k I K E,k I T M,k D L L]),
  ([P L Q R,P B D J,P K M O,N E G M,P F J K,P E G J],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k J S E,k K A I,k K D O,k K F T,k A R S,k B S I,k B K S,k E O T,k D E A,k D O J,k E B M,k B L M,k F D R,k G A E,k B K T,k F Q G,k F Q M,k B K J,k A O F,k G L J,k I J E,k G G F,k B R L,k D L L,k F D Q,k F G L,k I T M,k I T K,k I G F,k I R J,k E F E]), ([P B D J,N E G M,N J K M,P F J K,P E G J],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k A E J,k B S I,k B S E,k D J E,k E B M,k G A K,k G A G,k E R F,k G A E,k E Q J,k B R M,k D L T,k A D L,k K I D,k J D L,k K I B,k E I L,k E B D,k I O E]),
  ([P B D F],[k A A B,k A A I,k A A J,k A A Q,k K A I,k K F T,k K G I,k K G L,k K I A,k B L I,k B D O,k G T G,k E R F,k G B E,k G S R,k D E F,k K I E,k A F A,k F G K,k B M B,k B R L,k G E K]), ([P K M O,P M O T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k J S E,k K A I,k K F T,k K I F,k I M J,k D I E,k E B M,k B L O,k B I G,k E S I,k B D O,k I T T,k I I M,k G B I,k F E M,k D I K,k D I R,k G A J,k I K I])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N E G M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k K I F,k A K S,k D I E,k D J E,k E B L,k B Q J,k D L M,k E A O,k B L J,k A B A,k B L O,k B L R,k B L S,k G T B,k A K J,k G A G,k G E B,k G E F,k A T G,k B O K,k D K D,k D I O,k K I G,k E O I,k D L T,k J K Q,k A K R,k D I L,k D J Q,k I K L,k G B K,k B D L,k A T L,k B R L,k D I R,k G I L,k E I B,k I K B,k I O F,k E J B,k E B K,k I Q A]), ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k J S E,k K A I,k K D O,k K F T,k K I F,k K I I,k I M J,k D I E,k D F G,k E B L,k B Q J,k E A O,k B L I,k B L J,k A B A,k B L O,k G T B,k A G L,k G B E,k G A G,k G E B,k A T G,k B D O,k B O K,k D I O,k B I G,k E O I,k D L T,k J K Q,k D I L,k G E J,k I K L,k I L B,k B M A,k G I D,k E I B,k I K B,k I O F,k E L D,k E B K,k I Q A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13))) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))) (.node (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19))) (.node (.leaf rs20) (.node (.leaf rs21) (.leaf rs22)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have he11 : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, p10⟩
  have he12 : EvalCl fn [P F I L] := ⟨P F I L, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1.main
