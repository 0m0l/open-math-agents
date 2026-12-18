import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1901 original clauses, 338
learned clauses, 11028 unit-propagation hints, max 103 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [P K O Q], [P O Q R], [P G J K], [P M O R]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m2F A B D F, .m3F A B D F, .m1F A B D G, .m1T A B D G, .m3T A B D G, .m2F A B D I, .m2T A B D I,
  .m3F A B D I, .m3T A B D I, .m3F A B D L, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m3T A B E G, .m2F A B E I,
  .m2F A B E L, .m3T A B E M, .m1T A B F G, .m1F A B F L, .m1F A B G I, .m3F A B G I, .m3F A B G L, .m3F A B G M,
  .m3F A B I L, .m1F A D E F, .m3F A D E F, .m3F A D E I, .m1F A D F I, .m1T A D F I, .m2T A D F I, .m3F A D F L
]
private def sp1 : List (OrigSpec) := [
  .m3F A D G I, .m1F A D I L, .m3F A D I L, .m3T A E F G, .m1F A E I L, .m3F A E I L, .m3T A G I J, .m3T A G I M,
  .m3F A L M O, .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I,
  .m3T B D E I, .m1T B D E L, .m2F B D E L, .m3T B D E L, .m1F B D F I, .m2F B D F I, .m2T B D F I, .m3F B D F I,
  .m3T B D F I, .m1F B D F L, .m1T B D F L, .m3F B D F L, .m3T B D F L, .m1F B D F O, .m3F B D F Q, .m1F B D G I
]
private def sp2 : List (OrigSpec) := [
  .m3F B D G I, .m3F B D G L, .m1T B D I J, .m3T B D I J, .m1F B D I L, .m1T B D I L, .m3F B D I L, .m3F B D I M,
  .m1F B D J L, .m1F B D J M, .m1F B D L Q, .m1T B D L Q, .m3F B D L Q, .m1T B E F I, .m3T B E F I, .m3T B E F J,
  .m3T B E F M, .m3F B E F Q, .m1F B E G I, .m2T B E G J, .m3F B E G J, .m1T B E I J, .m2F B E I L, .m3F B E I L,
  .m2T B F G J, .m1T B F I J, .m2T B F I J, .m3T B F I J, .m1T B F I M, .m3T B F I M, .m3T B F I O, .m3T B F L O
]
private def sp3 : List (OrigSpec) := [
  .m3T B G I J, .m1T B G I M, .m3T B G I M, .m3T B G J K, .m1F B G J M, .m1T B G L M, .m3T B G L M, .m2F B I J L,
  .m2T B I L M, .m2F B I L Q, .m3F B I L Q, .m3F B L M O, .m1F D E F G, .m2F D E F G, .m3F D E F G, .m1F D E F I,
  .m2F D E F I, .m2T D E F I, .m3F D E F I, .m1F D E F J, .m2F D E F J, .m1F D E F L, .m2F D E F L, .m1F D E F M,
  .m2F D E G I, .m3F D E G I, .m2F D E G L, .m1F D E I L, .m2F D E I L, .m3F D E I L, .m2F D E I O, .m3F D E I O
]
private def sp4 : List (OrigSpec) := [
  .m1F D E J M, .m2F D E L O, .m2F D F G I, .m3F D F G I, .m2F D F G J, .m2T D F G J, .m2T D F G K, .m1T D F I J,
  .m2T D F I J, .m3T D F I J, .m1F D F I L, .m1T D F I L, .m2F D F I L, .m3F D F I L, .m1T D F I M, .m2F D F I O,
  .m3F D F I O, .m3T D F I O, .m2T D F J K, .m3T D F J K, .m1F D F J L, .m1F D F J M, .m2F D F J M, .m3F D F J M,
  .m2F D F L O, .m3F D F L O, .m2F D F L Q, .m3T D G I J, .m2T D G I L, .m2T D G I O, .m3T D G I O, .m2T D G J K
]
private def sp5 : List (OrigSpec) := [
  .m1F D G J M, .m1F D G J O, .m1F D G K M, .m2F D I J L, .m3F D I J M, .m1F D I L M, .m2T D I L M, .m1F D I L O,
  .m2T D I L O, .m2F D I L Q, .m3F D I L Q, .m1F D I L R, .m3F D I L R, .m3F D I M O, .m1F D J K O, .m3T D J M O,
  .m2F D J O Q, .m3F D J O Q, .m3T D K M O, .m2F D L M O, .m3F D L M O, .m3F D L M R, .m1F D L O Q, .m3F D L O Q,
  .m2F D L O R, .m3F D L O S, .m3F D L Q R, .m2F D L Q S, .m1F E F G I, .m1T E F G I, .m2F E F G I, .m3F E F G I
]
private def sp6 : List (OrigSpec) := [
  .m1T E F G J, .m3F E F G J, .m3T E F G J, .m2T E F G K, .m3T E F G K, .m1F E F G M, .m1T E F I J, .m2T E F I J,
  .m3T E F I J, .m1F E F I K, .m2F E F I L, .m3F E F I L, .m1T E F I M, .m1T E F I O, .m3T E F I O, .m1F E F J K,
  .m2T E F J K, .m1T E F J M, .m3T E F J O, .m3T E F K M, .m2F E F L O, .m1T E G I J, .m2T E G I J, .m3T E G I J,
  .m2T E G I K, .m3T E G I K, .m2F E G I L, .m3F E G I L, .m1T E G I M, .m2F E G I M, .m3T E G I M, .m1F E G J K
]
private def sp7 : List (OrigSpec) := [
  .m2T E G J K, .m3T E G J K, .m1F E G J M, .m2T E G J M, .m3F E G J M, .m1F E G K M, .m3F E G K M, .m3T E G K M,
  .m3T E I J L, .m2T E I K M, .m2T E I K R, .m3T E I K R, .m2T E I L M, .m2T E I L O, .m3T E I L O, .m3F E I L Q,
  .m3F E I M O, .m2T E I O R, .m2T E J K M, .m3T E J L M, .m3T E J O R, .m3T E K M O, .m3F E L M O, .m3F E L M R,
  .m3F E L O Q, .m2F E L Q R, .m3F E L Q R, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m3T F G I K, .m1F F G I L
]
private def sp8 : List (OrigSpec) := [
  .m2F F G I L, .m3F F G I L, .m1T F G I M, .m3T F G I M, .m2F F G I O, .m2T F G J K, .m3T F G J K, .m1F F G J M,
  .m2F F G J M, .m3F F G J M, .m3T F G J M, .m2F F G J O, .m2T F G J O, .m3F F G J O, .m3T F G J O, .m1F F G K L,
  .m1F F G K M, .m3T F G K M, .m1F F G K O, .m2F F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L, .m3T F I J L,
  .m2T F I J M, .m2F F I J O, .m2T F I J R, .m3T F I J R, .m2T F I K M, .m2T F I L O, .m3T F I L O, .m1F F I L Q
]
private def sp9 : List (OrigSpec) := [
  .m2F F I L Q, .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m2F F I L T, .m3F F I L T, .m2F F I M O, .m3F F I M O,
  .m2F F I O Q, .m3F F I O Q, .m2T F I O R, .m2F F J K L, .m2F F J K M, .m2T F J K M, .m3T F J K M, .m1F F J K O,
  .m3F F J K Q, .m3T F J L M, .m2F F J L Q, .m3F F J L Q, .m3F F J M O, .m3T F J M O, .m2F F J O Q, .m3F F J O Q,
  .m2T F J O R, .m3T F J O R, .m2F F K M O, .m3T F K M O, .m3F F L M O, .m1F F L O Q, .m2F F L O Q, .m3F F L O Q
]
private def sp10 : List (OrigSpec) := [
  .m2F F L Q R, .m3F F L Q R, .m2F F M O Q, .m1T G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m1T G I J O,
  .m3T G I J O, .m1T G I J R, .m3T G I J R, .m2T G I K M, .m3T G I L M, .m1T G I L O, .m2T G I L O, .m3T G I L O,
  .m1F G I L Q, .m2F G I L Q, .m3F G I L Q, .m3F G I L S, .m1F G I M O, .m3F G I M O, .m2T G I M R, .m1F G I O Q,
  .m1T G I O R, .m2T G I O R, .m2F G I Q S, .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3T G J K M, .m2T G J K R
]
private def sp11 : List (OrigSpec) := [
  .m3T G J K R, .m1T G J L M, .m3F G J L M, .m3T G J L M, .m1T G J L O, .m3T G J L O, .m2F G J L Q, .m1F G J M O,
  .m3F G J M O, .m3T G J M O, .m1F G J M R, .m2T G J M R, .m1F G J O Q, .m1T G J O R, .m2T G J O R, .m3T G J O R,
  .m3T G K L O, .m3T G K M O, .m2F G L M O, .m3F G L M O, .m3F G L Q R, .m2T G M O R, .m3T G M O R, .m2F I J K L,
  .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m1F I J K Q, .m3F I J K Q, .m3F I J K R
]
private def sp12 : List (OrigSpec) := [
  .m2F I J L O, .m1F I J L Q, .m2F I J M O, .m3F I J M O, .m1F I J M R, .m2F I J O R, .m2T I K O Q, .m1F I L M O,
  .m2T I L M O, .m3F I L M O, .m2F I L M Q, .m1T I L O Q, .m3T I L O Q, .m2T I L O R, .m3T I L O R, .m1T I L Q S,
  .m1F I L Q T, .m3F I L Q T, .m3F I M O Q, .m2T I M O R, .m3T I M O R, .m2T I M Q R, .m2F I O Q S, .m3F I O Q S,
  .m3F I Q S T, .m1T J K M R, .m2T J K O Q, .m2T J K O R, .m3F J L Q T, .m1T J L R T, .m2F J M O Q, .m3F J M O Q
]
private def sp13 : List (OrigSpec) := [
  .m2T J M O R, .m3T J M O R, .m2F J M R S, .m3F J M R S, .m1F J O Q R, .m1T K L O Q, .m2F K L O Q, .m1T K L O R,
  .m2F K M O Q, .m1T K M O R, .m3T K M O R, .m3T K M Q R, .m2T K O Q R, .m3T K O Q R, .m2F K R S T, .m3F K R S T,
  .m1F L M O R, .m2T L O Q R, .m3T L O Q R, .m2F L O R S, .m3F L O R S, .m2F L O S T, .m3F L Q R S, .m3F L Q R T,
  .m2F L Q S T, .m3F L Q S T, .m1F M O Q R, .m2T M O Q R, .m3F O Q S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T
]
private def sp14 : List (OrigSpec) := [
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F G, .k5 A B D F I,
  .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D G K, .k5 A B D G M, .k5 A B D I J, .k5 A B D J K, .k5 A B D L M,
  .k5 A B D L O, .k5 A B E F G, .k5 A B E F K, .k5 A B E F M, .k5 A B E G K, .k5 A B E G M, .k5 A B E I J, .k5 A B E J K,
  .k5 A B F G K, .k5 A B F G M, .k5 A B F G R, .k5 A B F J K, .k5 A B G I J, .k5 A B G I M, .k5 A B G J K, .k5 A B G K M
]
private def sp15 : List (OrigSpec) := [
  .k5 A B I L O, .k5 A D E F G, .k5 A D E F K, .k5 A D E G K, .k5 A D E G M, .k5 A D E J K, .k5 A D F G K, .k5 A D F G M,
  .k5 A D F I J, .k5 A D F J K, .k5 A D G I J, .k5 A D G J K, .k5 A D I J M, .k5 A D I J R, .k5 A D I L O, .k5 A E F G K,
  .k5 A E F G M, .k5 A E F I J, .k5 A E F J K, .k5 A E F K M, .k5 A E F O R, .k5 A E G J K, .k5 A E G K M, .k5 A E G K R,
  .k5 A E I J M, .k5 A E K R S, .k5 A F G J K, .k5 A F G K M, .k5 A F I J R, .k5 A F I Q R, .k5 A G I L M, .k5 A G I L O
]
private def sp16 : List (OrigSpec) := [
  .k5 A G J K M, .k5 A G J K R, .k5 A G J O R, .k5 A G M O R, .k5 A I L O R, .k5 A L M O R, .k5 B D E F G, .k5 B D E F I,
  .k5 B D E F J, .k5 B D E F K, .k5 B D E F M, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J, .k5 B D E I K,
  .k5 B D E I M, .k5 B D E J K, .k5 B D E J M, .k5 B D E K M, .k5 B D E K R, .k5 B D E L M, .k5 B D E L O, .k5 B D E O R,
  .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F I J, .k5 B D F I K, .k5 B D F I M, .k5 B D F I O
]
private def sp17 : List (OrigSpec) := [
  .k5 B D F J K, .k5 B D F J M, .k5 B D F J R, .k5 B D F K M, .k5 B D F L O, .k5 B D F M R, .k5 B D F O R, .k5 B D G I J,
  .k5 B D G J K, .k5 B D G K M, .k5 B D G K R, .k5 B D G L M, .k5 B D I J M, .k5 B D I J O, .k5 B D I J R, .k5 B D I L M,
  .k5 B D I L O, .k5 B D I L Q, .k5 B D I M O, .k5 B D I M R, .k5 B D I O R, .k5 B D J K M, .k5 B D J K R, .k5 B D J M R,
  .k5 B D J O R, .k5 B D L O R, .k5 B D M O R, .k5 B E F G K, .k5 B E F G M, .k5 B E F I J, .k5 B E F J K, .k5 B E F M R
]
private def sp18 : List (OrigSpec) := [
  .k5 B E G I J, .k5 B E G J K, .k5 B E G J O, .k5 B E G K M, .k5 B E G M R, .k5 B E I J M, .k5 B E I J R, .k5 B E J K M,
  .k5 B E J M R, .k5 B E J O R, .k5 B E M O R, .k5 B F G I J, .k5 B F G I M, .k5 B F G J K, .k5 B F G K M, .k5 B F G K R,
  .k5 B F G O R, .k5 B F I J M, .k5 B F I J R, .k5 B F J K M, .k5 B F J M R, .k5 B F K R S, .k5 B F K R T, .k5 B F M O R,
  .k5 B F O Q R, .k5 B G I L O, .k5 B G J K M, .k5 B G J K R, .k5 B G J M R, .k5 B G J O R, .k5 B G K R S, .k5 B G K R T
]
private def sp19 : List (OrigSpec) := [
  .k5 B G M O R, .k5 B I M O R, .k5 B J M O R, .k5 B L M O R, .k5 D F G I J, .k5 D F G J K, .k5 D F G J O, .k5 D F G K M,
  .k5 D F I J M, .k5 D F I J R, .k5 D F I L M, .k5 D F I L O, .k5 D F I O R, .k5 D F J K M, .k5 D F J K R, .k5 D F J L M,
  .k5 D F J Q R, .k5 D F M O R, .k5 D F M Q R, .k5 D F O Q R, .k5 D G I L M, .k5 D G J K M, .k5 D G J K R, .k5 D G J L M,
  .k5 D G J O R, .k5 D G M O R, .k5 D I K M R, .k5 D I L O S, .k5 D I M O R, .k5 D J M O R, .k5 D K O Q R, .k5 D L M O R
]
private def sp20 : List (OrigSpec) := [
  .k5 E F G I J, .k5 E F G J K, .k5 E F G K M, .k5 E F G K R, .k5 E F G L O, .k5 E F G M R, .k5 E F G O R, .k5 E F I J M,
  .k5 E F I J R, .k5 E F I K M, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M R, .k5 E F I O Q,
  .k5 E F I O R, .k5 E F I Q R, .k5 E F J K M, .k5 E F J K R, .k5 E F J L M, .k5 E F J M O, .k5 E F J M R, .k5 E F J O R,
  .k5 E F J R S, .k5 E F K R S, .k5 E F M O R, .k5 E F M Q R, .k5 E F O Q R, .k5 E G I L M, .k5 E G I L O, .k5 E G I L Q
]
private def sp21 : List (OrigSpec) := [
  .k5 E G I M R, .k5 E G J K M, .k5 E G J K R, .k5 E G J K T, .k5 E G J L M, .k5 E G J L R, .k5 E G J M O, .k5 E G J M R,
  .k5 E G J O R, .k5 E G J Q R, .k5 E G J R S, .k5 E G K R S, .k5 E G M O R, .k5 E G O Q R, .k5 E I J M R, .k5 E I K M R,
  .k5 E I L O R, .k5 E I M O R, .k5 E I O Q R, .k5 E J K M R, .k5 E J K O Q, .k5 E J M O R, .k5 E J O Q R, .k5 E J R S T,
  .k5 E K M O R, .k5 E K M Q R, .k5 E K O Q R, .k5 E K O Q T, .k5 E K R S T, .k5 E L M O R, .k5 E M R S T, .k5 F G I L M
]
private def sp22 : List (OrigSpec) := [
  .k5 F G I L O, .k5 F G I M R, .k5 F G I O R, .k5 F G J K M, .k5 F G J K R, .k5 F G J K T, .k5 F G J L M, .k5 F G J M R,
  .k5 F G J O R, .k5 F G K M R, .k5 F G K R S, .k5 F G M O R, .k5 F G M R T, .k5 F G O Q R, .k5 F I L O R, .k5 F I L O T,
  .k5 F I L Q R, .k5 F I L Q T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F J K O Q, .k5 F J K R S, .k5 F J L O R,
  .k5 F J M O R, .k5 F J O Q R, .k5 F K M O R, .k5 F K M Q R, .k5 F K O Q R, .k5 F K O Q T, .k5 F K R S T, .k5 F L O Q S
]
private def sp23 : List (OrigSpec) := [
  .k5 F M R S T, .k5 G I K M Q, .k5 G I K M R, .k5 G I K Q R, .k5 G I L M R, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T,
  .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I M O R, .k5 G I M Q R, .k5 G I O Q R, .k5 G I O Q S, .k5 G I O S T,
  .k5 G I R S T, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S, .k5 G J K M T, .k5 G J K Q R, .k5 G J K Q S,
  .k5 G J K R S, .k5 G J K R T, .k5 G J L O R, .k5 G J L Q R, .k5 G J M O R, .k5 G J M Q R, .k5 G J M R S, .k5 G J M R T
]
private def sp24 : List (OrigSpec) := [
  .k5 G J M S T, .k5 G J O Q R, .k5 G J R S T, .k5 G K M O R, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O Q T,
  .k5 G K R S T, .k5 G L M O R, .k5 G M O Q R, .k5 G M R S T, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O Q T, .k5 I L O Q R,
  .k5 I L O Q S, .k5 I L R S T, .k5 I M O Q R, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O Q T, .k5 J L M Q R, .k5 J L R S T,
  .k5 J M O Q R, .k5 J M O Q S, .k5 J M R S T, .k5 J O Q S T, .k5 K L M O R, .k5 K L M Q R, .k5 K L M Q S, .k5 K L Q S T
]
private def sp25 : List (OrigSpec) := [
  .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O R T, .k5 K M O S T, .k5 K M R S T, .k5 K O Q R T, .k5 K O Q S T,
  .k6 A B D F G I, .k6 A B D F G Q, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F I O, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F L O,
  .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F O Q, .k6 A B D F Q R, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F S T,
  .k6 A B D G I L, .k6 A B D G L Q, .k6 A B D G Q S, .k6 A B D G S T, .k6 A B D I J K, .k6 A B D I K O, .k6 A B D I L Q, .k6 A B D I L R
]
private def sp26 : List (OrigSpec) := [
  .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I M O, .k6 A B D I O Q, .k6 A B D I Q S, .k6 A B D I R S, .k6 A B D L M O, .k6 A B D L O Q,
  .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M O Q, .k6 A B D Q R S, .k6 A B D Q S T,
  .k6 A B E F I L, .k6 A B E F L Q, .k6 A B E I L Q, .k6 A B E L O Q, .k6 A B E Q S T, .k6 A B F G I L, .k6 A B F I L Q, .k6 A B F I O Q,
  .k6 A B F L O Q, .k6 A B F O Q T, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B G I L S, .k6 A B G J O Q, .k6 A B G M O Q, .k6 A B G Q S T
]
private def sp27 : List (OrigSpec) := [
  .k6 A B I M O Q, .k6 A B I Q S T, .k6 A B L O Q T, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A D E F I L, .k6 A D E F L Q, .k6 A D E I L Q,
  .k6 A D E I L T, .k6 A D E L O Q, .k6 A D E Q R S, .k6 A D E Q S T, .k6 A D F I L Q, .k6 A D F I L T, .k6 A D F I O Q, .k6 A D F L O Q,
  .k6 A D F Q R S, .k6 A D F Q S T, .k6 A D G I L Q, .k6 A D G I L S, .k6 A D G I L T, .k6 A D G L Q T, .k6 A D G Q S T, .k6 A D I J K L,
  .k6 A D I L Q S, .k6 A D I L Q T, .k6 A D I L S T, .k6 A D I M O Q, .k6 A D I O Q S, .k6 A D I Q S T, .k6 A D L M O Q, .k6 A D L O Q S
]
private def sp28 : List (OrigSpec) := [
  .k6 A D L O Q T, .k6 A D L O R S, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A E F G I T, .k6 A E F G J L, .k6 A E F I L Q, .k6 A E F I L T,
  .k6 A E F I Q S, .k6 A E F L M O, .k6 A E F L O Q, .k6 A E F L S T, .k6 A E G I L Q, .k6 A E I L R S, .k6 A E I M O Q, .k6 A E I M R S,
  .k6 A E L M O Q, .k6 A E L O R S, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A F G I L Q, .k6 A F G J L R, .k6 A F I J K L, .k6 A F I L Q T,
  .k6 A F I O Q T, .k6 A F I O R S, .k6 A F I Q S T, .k6 A F L M O Q, .k6 A F L O Q S, .k6 A F L O Q T, .k6 A F L O R S, .k6 A F L Q R S
]
private def sp29 : List (OrigSpec) := [
  .k6 A F L Q S T, .k6 A G I L Q T, .k6 A G I Q S T, .k6 A G L Q R S, .k6 A I J M O Q, .k6 A I J M R S, .k6 A I J O Q S, .k6 A I J O R S,
  .k6 A I L Q S T, .k6 A I M O Q T, .k6 A L M O Q S, .k6 A L M O Q T, .k6 A L M Q S T, .k6 A L O Q S T, .k6 A L O R S T, .k6 A L Q R S T,
  .k6 B D F I J K, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I O Q, .k6 B D F J K L, .k6 B D F L O Q, .k6 B D F L Q R,
  .k6 B D F L Q T, .k6 B D F M O Q, .k6 B D F O Q S, .k6 B D F O Q T, .k6 B D F Q S T, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G J R S
]
private def sp30 : List (OrigSpec) := [
  .k6 B D G M O Q, .k6 B D I J K L, .k6 B D I L Q R, .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I M O Q,
  .k6 B D I Q S T, .k6 B D J M O Q, .k6 B D L M O Q, .k6 B D L M R S, .k6 B D L O Q S, .k6 B D L O Q T, .k6 B D L O R S, .k6 B D L Q R S,
  .k6 B D L Q S T, .k6 B D L R S T, .k6 B D M O Q S, .k6 B D O R S T, .k6 B E F G I Q, .k6 B E F G I T, .k6 B E F I L Q, .k6 B E F O Q T,
  .k6 B E G I L Q, .k6 B E G M O Q, .k6 B E I J K L, .k6 B E I L S T, .k6 B E I M O Q, .k6 B E L M O Q, .k6 B E L O R S, .k6 B E L Q R S
]
private def sp31 : List (OrigSpec) := [
  .k6 B E L Q S T, .k6 B F I J K L, .k6 B F I M O Q, .k6 B F L M O Q, .k6 B F L O Q T, .k6 B F L Q R S, .k6 B G I M O Q, .k6 B G I M R S,
  .k6 B G J M O Q, .k6 B G L R S T, .k6 B I J M O Q, .k6 B I J O Q S, .k6 B I M O Q S, .k6 B I M O Q T, .k6 B L O R S T, .k6 B L Q R S T,
  .k6 D E F G I L, .k6 D E F G I T, .k6 D E F G J L, .k6 D E F G J M, .k6 D E F G J O, .k6 D E F G J Q, .k6 D E F G K O, .k6 D E F I L Q,
  .k6 D E F I L S, .k6 D E F I L T, .k6 D E F I M Q, .k6 D E F I O Q, .k6 D E F I Q S, .k6 D E F I R S, .k6 D E F J L Q, .k6 D E F J M O
]
private def sp32 : List (OrigSpec) := [
  .k6 D E F J O Q, .k6 D E F L O Q, .k6 D E F M O Q, .k6 D E F O Q T, .k6 D E F Q R S, .k6 D E G I L Q, .k6 D E G I L T, .k6 D E G I M O,
  .k6 D E G I M Q, .k6 D E G J L M, .k6 D E G J L Q, .k6 D E G J O Q, .k6 D E G M O Q, .k6 D E I J K L, .k6 D E I L Q S, .k6 D E I L Q T,
  .k6 D E I L S T, .k6 D E I M O Q, .k6 D E I O Q S, .k6 D E I O Q T, .k6 D E I O R S, .k6 D E I Q S T, .k6 D E J M O Q, .k6 D E L M O Q,
  .k6 D E L O Q S, .k6 D E L O Q T, .k6 D E L O R S, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E L R S T, .k6 D E M O Q T, .k6 D F G I L Q
]
private def sp33 : List (OrigSpec) := [
  .k6 D F G I M Q, .k6 D F G J L Q, .k6 D F G J R T, .k6 D F G M O Q, .k6 D F I J K L, .k6 D F I K L T, .k6 D F I K Q S, .k6 D F I L Q S,
  .k6 D F I L Q T, .k6 D F I M O Q, .k6 D F I O Q S, .k6 D F I O Q T, .k6 D F I O R S, .k6 D F I Q S T, .k6 D F J M O Q, .k6 D F J O Q T,
  .k6 D F L M O Q, .k6 D F L O Q S, .k6 D F L O Q T, .k6 D F L O R S, .k6 D F L Q R S, .k6 D F L Q S T, .k6 D F M O Q T, .k6 D F O Q S T,
  .k6 D G I L Q S, .k6 D G I L Q T, .k6 D G I M O Q, .k6 D G I O Q T, .k6 D G I Q S T, .k6 D G J L Q S, .k6 D G J M O Q, .k6 D G J M R S
]
private def sp34 : List (OrigSpec) := [
  .k6 D G L R S T, .k6 D G M O Q S, .k6 D G M O Q T, .k6 D G O R S T, .k6 D I J K M O, .k6 D I J K Q S, .k6 D I J L O Q, .k6 D I J L R S,
  .k6 D I J M O Q, .k6 D I J O Q S, .k6 D I J O Q T, .k6 D I J O R S, .k6 D I J Q S T, .k6 D I L Q R S, .k6 D I L Q S T, .k6 D I M O Q S,
  .k6 D I M O Q T, .k6 D I M Q S T, .k6 D I O R S T, .k6 D J M O Q T, .k6 D L M O Q S, .k6 D L M O Q T, .k6 D L M Q S T, .k6 D L O Q S T,
  .k6 D L O R S T, .k6 D L Q R S T, .k6 E F G I L Q, .k6 E F G J M O, .k6 E F G J O Q, .k6 E F G L M O, .k6 E F G O R S, .k6 E F I J K L
]
private def sp35 : List (OrigSpec) := [
  .k6 E F I L Q S, .k6 E F I M O Q, .k6 E F I O Q S, .k6 E F J L O Q, .k6 E F L Q R S, .k6 E G I L Q R, .k6 E G I L Q S, .k6 E G I L Q T,
  .k6 E G I L S T, .k6 E G I M O Q, .k6 E G I Q S T, .k6 E G J L M O, .k6 E G J M O Q, .k6 E G M O Q S, .k6 E I J K M O, .k6 E I J M O Q,
  .k6 E I J O Q S, .k6 E I J O Q T, .k6 E I J O R S, .k6 E I M O Q S, .k6 E I M O Q T, .k6 E I O R S T, .k6 E L M O Q T, .k6 E L O Q S T,
  .k6 E L O R S T, .k6 E L Q R S T, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I M O Q, .k6 F G I Q S T, .k6 F G J L M O, .k6 F G J M O Q
]
private def sp36 : List (OrigSpec) := [
  .k6 F G L O Q S, .k6 F G L O Q T, .k6 F G M O Q T, .k6 F I J K L O, .k6 F I J K L R, .k6 F I J K M O, .k6 F I J L O R, .k6 F I J M O Q,
  .k6 F I J O Q S, .k6 F I J O Q T, .k6 F I J O R S, .k6 F I L Q R S, .k6 F I L Q S T, .k6 F I M O Q S, .k6 F I M O Q T, .k6 F I M Q S T,
  .k6 F I O R S T, .k6 F K M R S T, .k6 F L M O Q S, .k6 F L M O Q T, .k6 F L M Q S T, .k6 F L O Q S T, .k6 F L O R S T, .k6 F L Q R S T,
  .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I M O Q S, .k6 G I M O Q T, .k6 G I O R S T, .k6 G J M O Q S, .k6 G J O R S T, .k6 G L O R S T
]
private def sp37 : List (OrigSpec) := [
  .k6 G L Q R S T, .k6 I J K L O R, .k6 I J K R S T, .k6 I J L M O Q, .k6 I J L O Q S, .k6 I J L O Q T, .k6 I J L O R S, .k6 I J L Q S T,
  .k6 I J L R S T, .k6 I J M O Q S, .k6 I J M O Q T, .k6 I J O Q S T, .k6 I J O R S T, .k6 I J Q R S T, .k6 I K M R S T, .k6 I L Q R S T,
  .k6 I M O Q S T, .k6 J M O Q S T, .k6 L M O Q S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E, .j35 A G D B E F, .j44 A I B D E F,
  .j44 A I B D E G, .j44 A I B D F G, .j44 A I B F E G, .j44 A I D E B F, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I E F B D
]
private def sp38 : List (OrigSpec) := [
  .j35 A I D B E F, .j35 A I D B E G, .j35 A I D B F G, .j35 A I D E F G, .j35 A I F B D G, .j35 A I G B D F, .j44 A J B D E F, .j44 A J B D E G,
  .j44 A J B E F G, .j44 A J B F E G, .j44 A J D E B F, .j44 A J D E B G, .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F E G, .j44 A J D I B E,
  .j44 A J D I B G, .j44 A J D I E F, .j44 A J E F B G, .j44 A J F I B D, .j44 A J F I B G, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E G,
  .j35 A J I E F G, .j44 A L B D E F, .j44 A L B D G I, .j44 A L B D G J, .j44 A L B F G J, .j44 A L D F G J, .j35 A L B B D I, .j35 A L B D F I
]
private def sp39 : List (OrigSpec) := [
  .j35 A L B D G I, .j35 A L B E F J, .j35 A L D B E F, .j35 A L D B E I, .j35 A L D B F I, .j35 A L D B G I, .j35 A L D E F I, .j35 A L D E G I,
  .j35 A L D F G I, .j35 A L D F G J, .j35 A L D I J K, .j35 A L E D F I, .j35 A L F B D I, .j35 A L F B G I, .j35 A L F D E I, .j35 A L F E G I,
  .j35 A L G B D I, .j35 A L I B D F, .j44 A M B D E F, .j44 A M B D E G, .j44 A M B E F G, .j44 A M B F E G, .j44 A M B I D F, .j44 A M B I E K,
  .j44 A M B L F G, .j44 A M D E B G, .j44 A M D F B E, .j44 A M D F B G, .j44 A M D F E G, .j44 A M D I B G, .j44 A M D I E G, .j44 A M E F B G
]
private def sp40 : List (OrigSpec) := [
  .j44 A M E L G J, .j44 A M F L G J, .j44 A M I L B D, .j44 A M I L G J, .j35 A M I B F G, .j35 A M I D F G, .j35 A M L B D F, .j35 A M L B D G,
  .j35 A M L B D I, .j44 A O F I G J, .j35 A O L B D F, .j35 A O L D E K, .j35 A O L F G J, .j35 A O L I J K, .j44 A Q F L L O, .j35 A Q L B I O,
  .j35 A Q L D I O, .j35 A Q L F I O, .j35 A Q L I M O, .j44 B I D E F G, .j44 B I D F E G, .j35 B I D E F G, .j44 B J D E E G, .j44 B J D E F G,
  .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J E I F G, .j44 B J F I E G, .j35 B J I D F G, .j44 B K F G I J
]
private def sp41 : List (OrigSpec) := [
  .j44 B L D E D I, .j44 B L D E E I, .j44 B L D E F I, .j44 B L D E F J, .j44 B L D E G I, .j44 B L D E G J, .j44 B L D E G K, .j44 B L D F E J,
  .j44 B L D F G I, .j44 B L D F G J, .j44 B L D F G K, .j35 B L D D F I, .j35 B L D E F I, .j35 B L D E G I, .j35 B L D E G J, .j35 B L D E G K,
  .j35 B L D F G I, .j35 B L D F G J, .j35 B L D F J K, .j35 B L F D G I, .j35 B L F E G I, .j44 B M D E F G, .j44 B M D E F J, .j44 B M D E G J,
  .j44 B M D F E G, .j44 B M D F E J, .j44 B M D F G J, .j44 B M D G E F, .j44 B M D I E F, .j44 B M D I E G, .j44 B M D I E J, .j44 B M D I F G
]
private def sp42 : List (OrigSpec) := [
  .j44 B M D I F J, .j44 B M D I F K, .j44 B M D I G J, .j44 B M D I G K, .j44 B M D L F J, .j44 B M D L G J, .j44 B M E I F G, .j44 B M E I F J,
  .j44 B M E I G J, .j44 B M F I E G, .j44 B M F I E J, .j44 B M F I G J, .j44 B M F L G J, .j44 B M G I D F, .j44 B M G I E J, .j44 B M G I F J,
  .j44 B M I L G J, .j35 B M D E F I, .j35 B M I D F J, .j35 B M I D G J, .j35 B M I E F G, .j35 B M L D F J, .j35 B M L E F I, .j35 B M L E F J,
  .j35 B M L E G J, .j44 B O D E G J, .j44 B O D F G J, .j44 B O D F G K, .j44 B O D I G J, .j44 B O D I G K, .j44 B O D L G J, .j44 B O D L G K
]
private def sp43 : List (OrigSpec) := [
  .j44 B O E I G J, .j44 B O E I G K, .j44 B O E L G J, .j44 B O G L D F, .j35 B O F G J M, .j35 B O L D F K, .j35 B O L G J M, .j35 B O L I J K,
  .j44 B Q D E I L, .j44 B Q D I I L, .j44 B Q F I D F, .j35 B Q D E F L, .j35 B Q D E I L, .j35 B Q D E I O, .j35 B Q D E J O, .j35 B Q D E M O,
  .j35 B Q D F I L, .j35 B Q D F M O, .j35 B Q D G I L, .j35 B Q D G M O, .j35 B Q D L M O, .j35 B Q F D I L, .j35 B Q F D J O, .j35 B Q F D M O,
  .j35 B Q G D I L, .j35 B Q G D M O, .j35 B Q L D G J, .j35 B Q L D I O, .j35 B Q L D J O, .j35 B Q L D M O, .j35 B Q L F I O, .j35 B Q L G I O
]
private def sp44 : List (OrigSpec) := [
  .j35 B Q L I M O, .j44 B R I O F J, .j35 D I E E F G, .j44 D J F I E F, .j44 D J F I E G, .j44 D J G I E F, .j35 D J E E F G, .j35 D J I E F G,
  .j44 D K G I I J, .j35 D L E F J K, .j35 D L E I J K, .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E G K, .j35 D L F I J K, .j35 D L I E F G,
  .j35 D L I E F J, .j35 D L I E G J, .j35 D L I F G J, .j44 D M F I E J, .j44 D M F I E K, .j44 D M F I G J, .j44 D M F L E I, .j44 D M F L E J,
  .j44 D M F L E K, .j44 D M F L G I, .j44 D M F L G J, .j44 D M F L J K, .j44 D M G I E F, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G I F J
]
private def sp45 : List (OrigSpec) := [
  .j44 D M G L E J, .j44 D M I J E F, .j44 D M I J E K, .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E I, .j44 D M I L E J, .j44 D M I L F J,
  .j44 D M I L G J, .j35 D M F E G J, .j35 D M I E F G, .j35 D M I E F J, .j35 D M I E F K, .j35 D M I E G J, .j35 D M I F G J, .j35 D M I F G K,
  .j35 D M I F J K, .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L F G J,
  .j35 D M L F I K, .j35 D M L F J K, .j35 D M L I J K, .j44 D O F I E K, .j44 D O F I G J, .j44 D O F I G K, .j44 D O F L E K, .j44 D O F L G J
]
private def sp46 : List (OrigSpec) := [
  .j44 D O F L G K, .j44 D O G I F J, .j44 D O G J E K, .j44 D O G L E K, .j44 D O G L F J, .j44 D O I J E K, .j44 D O I L E F, .j44 D O I L E G,
  .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I L F G, .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L F M, .j44 D O I L G J,
  .j44 D O I L G K, .j44 D O J L G K, .j44 D O L M F I, .j35 D O F E F K, .j35 D O F E G J, .j35 D O F E I K, .j35 D O F E J M, .j35 D O F I J K,
  .j35 D O F J K M, .j35 D O I E F K, .j35 D O I E G J, .j35 D O I E G K, .j35 D O I F G J, .j35 D O I F J K, .j35 D O I F K M, .j35 D O I I J K
]
private def sp47 : List (OrigSpec) := [
  .j35 D O L E F I, .j35 D O L E F J, .j35 D O L E F K, .j35 D O L E G J, .j35 D O L E G K, .j35 D O L E G M, .j35 D O L E J K, .j35 D O L E L M,
  .j35 D O L F G J, .j35 D O L F G K, .j35 D O L F I K, .j35 D O L F I M, .j35 D O L F J K, .j35 D O L G J M, .j35 D O L I J K, .j35 D O L J K M,
  .j44 D Q F I I L, .j44 D Q F J G L, .j44 D Q F L E O, .j44 D Q F L I L, .j44 D Q F L I O, .j44 D Q F L J K, .j44 D Q F L M O, .j44 D Q G I I L,
  .j44 D Q I L J O, .j35 D Q E F I L, .j35 D Q E F M O, .j35 D Q E G I L, .j35 D Q E G M O, .j35 D Q F E I L, .j35 D Q F E I M, .j35 D Q F E M O
]
private def sp48 : List (OrigSpec) := [
  .j35 D Q F G I L, .j35 D Q F G J L, .j35 D Q F G J O, .j35 D Q F G M O, .j35 D Q F I M O, .j35 D Q F L M O, .j35 D Q G E I L, .j35 D Q G F J L,
  .j35 D Q G F M O, .j35 D Q G I M O, .j35 D Q I E F J, .j35 D Q I E G J, .j35 D Q I F G L, .j35 D Q I F J L, .j35 D Q I G J L, .j35 D Q L E F G,
  .j35 D Q L E F I, .j35 D Q L E F M, .j35 D Q L E F O, .j35 D Q L E I L, .j35 D Q L E I M, .j35 D Q L E I O, .j35 D Q L E J M, .j35 D Q L E J O,
  .j35 D Q L E L O, .j35 D Q L E M O, .j35 D Q L F I O, .j35 D Q L F J O, .j35 D Q L F M O, .j35 D Q L G J O, .j35 D Q L G M O, .j35 D Q L I J K
]
private def sp49 : List (OrigSpec) := [
  .j35 D Q L I M O, .j35 D Q L J M O, .j35 D Q L L M O, .j44 D R F L E M, .j44 D R F O J K, .j44 D R G M E K, .j44 D R I J E M, .j44 D R I M E J,
  .j44 D R I M E K, .j44 D R I O E I, .j44 D R I O F I, .j44 D R I O F J, .j44 D R I O F K, .j44 D R I O G I, .j44 D R I O G J, .j44 D R I O G K,
  .j44 D R J M E K, .j44 D R J O E M, .j44 D R L Q E J, .j44 D R L Q E M, .j44 D R M O E J, .j44 D R M O E K, .j44 D R M O F K, .j44 D R O Q E M,
  .j35 D R L F G J, .j35 D R O I J K, .j35 D R Q I J M, .j35 D S F E I L, .j35 D S F E O Q, .j35 D S F I L Q, .j35 D S F I O Q, .j35 D S F I O R
]
private def sp50 : List (OrigSpec) := [
  .j35 D S F J O Q, .j35 D S F L O Q, .j35 D S F L O R, .j35 D S G I Q R, .j35 D S G L Q R, .j35 D S L F I Q, .j35 D S L F O Q, .j35 D S L F O R,
  .j35 D S L I O Q, .j35 D S L I O R, .j35 D S Q E I L, .j35 D S Q E Q R, .j35 D S Q F I L, .j35 D S Q F I O, .j35 D S Q F I R, .j35 D S Q F L O,
  .j35 D S Q F L R, .j35 D S Q G M R, .j35 D S Q I J R, .j35 D S Q I M O, .j35 D S Q I M R, .j35 D S Q L M O, .j35 D S Q L M R, .j35 D S Q L O R,
  .j35 D S Q L Q R, .j44 E K G J F G, .j35 E L F I J K, .j35 E L I I J K, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G J
]
private def sp51 : List (OrigSpec) := [
  .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G L F K, .j44 E M I L F G, .j44 E M I L F J,
  .j44 E M I L F K, .j44 E M I L G J, .j44 E M I L G K, .j35 E M F I J K, .j35 E M I F G J, .j35 E M I F G K, .j35 E M L F G J, .j35 E M L F G K,
  .j35 E M L F J K, .j35 E M L I J K, .j44 E O F I G J, .j44 E O F I G K, .j44 E O F L G J, .j44 E O F L G K, .j44 E O G J F K, .j44 E O I L F G,
  .j44 E O I L F K, .j44 E O I L F M, .j44 E O I L G J, .j44 E O I L G K, .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L K M, .j35 E O F I J K
]
private def sp52 : List (OrigSpec) := [
  .j35 E O I F G K, .j35 E O L F G J, .j35 E O L F G K, .j35 E O L F J K, .j35 E O L I J K, .j35 E O M I J K, .j44 E Q G I F J, .j44 E Q I L L O,
  .j35 E Q F G I L, .j35 E Q F G M O, .j35 E Q I G J L, .j35 E Q L F M O, .j35 E Q L G I M, .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I M O,
  .j44 E R F I G J, .j44 E R F I G K, .j44 E R F I G M, .j44 E R F L G M, .j44 E R F O G M, .j44 E R G M F K, .j44 E R I J F G, .j44 E R I J F M,
  .j44 E R I J G M, .j44 E R I M F K, .j44 E R I O G K, .j44 E R I O G M, .j44 E R I O J K, .j44 E R I O K M, .j44 E R J O F M, .j44 E R J O G M
]
private def sp53 : List (OrigSpec) := [
  .j44 E R L O G M, .j44 E R L Q G M, .j44 E R M O F K, .j44 E R M O G J, .j44 E R M O G K, .j44 E R M O J K, .j44 E R O Q G M, .j44 E R O Q K M,
  .j35 E R Q I J K, .j35 E S Q L M R, .j35 E S Q L Q R, .j44 F M G I J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M J I J K,
  .j35 F M L I J K, .j44 F O G J J K, .j44 F O I J G K, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J K, .j44 F O I L J M,
  .j44 F O I L K M, .j35 F O I G J M, .j35 F O L G K M, .j35 F O L I J K, .j35 F O L J K M, .j44 F Q G I J L, .j44 F Q G I M O, .j44 F Q G J M O
]
private def sp54 : List (OrigSpec) := [
  .j44 F Q G L M O, .j44 F Q I L M O, .j44 F Q J L M O, .j35 F Q G I M O, .j35 F Q G J M O, .j35 F Q I G J L, .j35 F Q L G I L, .j35 F Q L G M O,
  .j35 F Q L I J K, .j35 F Q L I M O, .j35 F Q L L M O, .j44 F R I J G M, .j44 F R I K J M, .j44 F R I O G J, .j44 F R I O G K, .j44 F R I O G M,
  .j44 F R I O J K, .j44 F R I O K M, .j44 F R I Q G M, .j44 F R J O G K, .j44 F R J O G M, .j44 F R J O K M, .j44 F R L O G K, .j44 F R L O G M,
  .j44 F R L Q J K, .j44 F R M O G J, .j44 F R M O G K, .j44 F R M O J K, .j44 F R O Q G K, .j44 F R O Q G M, .j44 F R O Q I J, .j44 F R O Q J K
]
private def sp55 : List (OrigSpec) := [
  .j44 F R O Q J M, .j35 F R Q I J K, .j44 F S J Q M R, .j44 F S M Q J R, .j35 F S L I O Q, .j35 F S L I O R, .j35 F S L J K Q, .j35 F S L M O Q,
  .j35 F S Q I J R, .j35 F S Q I M R, .j35 F S Q L M O, .j35 F S Q L M R, .j35 F S Q L O R, .j35 F S Q L Q R, .j44 F T I L O Q, .j35 F T G I L Q,
  .j35 F T G I Q S, .j35 F T I J L Q, .j35 F T I J Q S, .j35 F T I L Q S, .j35 F T L G K O, .j35 F T L I O Q, .j35 F T L M O Q, .j35 F T L M Q S,
  .j35 F T L O Q S, .j35 F T L O R S, .j35 F T Q I Q S, .j35 F T Q L O S, .j35 F T S I L Q, .j35 F T S I O Q, .j35 F T S J O Q, .j35 F T S L O Q
]
private def sp56 : List (OrigSpec) := [
  .j35 F T S L Q R, .j35 F T S L Q S, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L L O,
  .j44 G Q I L M O, .j44 G Q J L M O, .j35 G Q L I M O, .j44 G R J L K M, .j44 G R J O K M, .j44 G R M O J M, .j44 G S I L J R, .j44 G S I L K R,
  .j44 G S I L M R, .j44 G S I Q M R, .j44 G S J Q M R, .j44 G S L Q M R, .j35 G S Q I M R, .j35 G S Q J M R, .j35 G S Q L M R, .j35 G T I J L Q,
  .j35 G T I J Q S, .j35 G T I L Q S, .j35 G T I M O Q, .j35 G T S I Q S, .j35 G T S L Q R, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M
]
private def sp57 : List (OrigSpec) := [
  .j35 I Q L J L M, .j35 I Q L J L O, .j35 I Q L J M O, .j44 I R L M J K, .j44 I R L O J K, .j44 I R L O J M, .j44 I R L Q J K, .j44 I R L Q J M,
  .j44 I R M O J K, .j44 I R M Q J K, .j44 I R O Q J K, .j44 I R O Q J M, .j44 I R O Q K M, .j35 I R L J K M, .j44 I S L O J R, .j44 I S L Q J R,
  .j44 I S M O J R, .j44 I S M Q J R, .j44 I S O Q J R, .j44 I S O Q K R, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J O Q,
  .j35 I S L J O R, .j35 I S L K M R, .j35 I S L M O Q, .j35 I S Q J K R, .j35 I S Q J M O, .j35 I S Q J M R, .j35 I S Q J O R, .j44 I T L O J K
]
private def sp58 : List (OrigSpec) := [
  .j44 I T L Q J K, .j44 I T L Q Q S, .j44 I T L S O Q, .j44 I T L S Q R, .j44 I T O Q K R, .j44 I T O S K R, .j44 I T Q S K R, .j44 I T R S J K,
  .j44 I T R S K M, .j35 I T L J K L, .j35 I T L J O Q, .j35 I T L J O R, .j35 I T L J R S, .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M Q S,
  .j35 I T L O Q S, .j35 I T L O R S, .j35 I T Q J O R, .j44 J R M O K L, .j44 J R O Q L O, .j44 J S L Q M R, .j44 J S L Q O R, .j44 J S M O K R,
  .j44 J S M Q K R, .j44 J S O Q K R, .j44 J S O Q Q R, .j44 J T L Q O R, .j44 J T O Q K R, .j44 J T O Q R S, .j44 K S L O M R, .j44 K S L Q M R
]
private def sp59 : List (OrigSpec) := [
  .j44 K S O Q M R, .j44 K S O Q Q R, .j44 K T O Q M R, .j44 K T O Q M S, .j44 K T O Q Q S, .j44 K T O Q R S, .j44 K T Q S M R, .j35 K T L M R S,
  .j35 K T O M R S, .j35 L T Q M O Q, .j35 L T Q M O S, .j35 L T Q O R S, .j35 L T S M O Q
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M R S,N F I J,P D F L,P A B D,P F I L,P F G K,N E F K,P K M R,P R S T],[k A A A,k A A B,k A A L,k A A M,k B D F,k F L S,k F O O,k J J F,k J J G,k E B D,k B K F,k D A A,k J G I,k J A B,k E L F,k E E T,k D L I,k D D L,k F E D]), ([N B D F,P O Q S,P Q S T,P J M R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E B L,k E B Q,k E D A,k B M S,k B K L,k F I F,k F K F,k F O S,k F O K,k E D S,k D S I,k E A S,k J D O,k D I J,k D R A,k G I J,k I K S,k F F F,k D B E,k I S R,k G S S,k D D S,k D L T,k G T L]),
  ([P O Q S,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B Q Q,k D S L,k E B L,k E B Q,k E D A,k E D L,k B Q O,k B K L,k E O M,k F I F,k F K F,k F M D,k F O T,k F O K,k I Q K,k E D S,k E A S,k J D O,k B I O,k D K D,k D M S,k D R A,k E A A,k B I M,k G Q Q,k G T A,k G B L,k I K S,k I Q A,k B Q S,k D A K,k D B E,k G S T,k J J M,k E A O,k J J O,k E E T,k G B J,k J A G,k D K A]), ([P A B D,P J M R,P B D F,N F I J,P R S T,P D F O],[k A A I,k A A K,k G B J,k A A J,k E O O,k D R O,k J E D,k E E K,k D J G]),
  ([N J K R,P D E G,P B D L,P G J O,P R S T],[k A A I,k A A L,k A A M,k A A O,k E B Q,k D M T,k E A G,k G T A,k J J D,k E R M]), ([P J M R,P G J O,P D I L,P R S T,N D O R,P B D L,P B D F,N F I J,P D F O],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A Q,k J J R,k A A J,k B M S,k B Q S,k J J S,k I F I,k J E B,k B R M,k E R O,k J J K,k G T A,k E R B,k D M S,k B K K,k J D O,k J D T,k E D S]),
  ([N I L T,P M O Q,N I L Q,N A L M,N F J K,N F I O,N B I O,N G I O,N E G J,N E F J,P R S T,P I J R],[k A A A,k A A G,k A A K,k A A O,k A A Q,k D M A,k J G L,k A A J,k J E E,k J E G,k D M G,k D O J,k J G S,k E O Q,k D Q T,k G K S,k I R M,k G B T,k B S K,k D G M,k E I D,k G B B,k J B G,k D R K]), ([N A B D,P G J O,P B D F,N F O Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J J Q,k A E I,k A E L,k B Q S,k B Q T,k A A J,k D I G,k D K A,k D M L,k D S L,k E B D,k E B Q,k B Q K,k E D L,k J I S,k F B M,k A F M,k G R E,k B F O,k B L I,k E A E,k E S A,k B F Q,k I R G,k A I Q,k A F I,k J J S,k J J T,k B K Q,k F M T,k I F I,k I S Q,k J E B,k J E G,k J E J,k B M I,k D O O,k B R M,k B Q B,k E O O,k E R O,k E T O,k F M Q,k J J K,k B E G,k J D O,k B Q A,k A E G,k G T A,k G T B,k A J K,k G J D,k G J A,k E R B,k B E I,k E D S,k D O F,k D O K,k E T I,k J E E,k A L S,k B F T,k J D T,k I S L,k B K B,k E O Q,k E T Q,k D J T,k D M K,k D S G,k A L E,k J B J,k G B T,k G K R,k G I D,k G I F,k B R K,k G G M,k G M L,k B T I,k G I A,k G K Q,k G A E,k B T K,k G B Q,k J K A,k E J M,k E K B,k I O L,k J B G,k D J D,k D R K,k G B D]),
  ([P M O Q,P A B D,P B D F,N F O Q,P O Q T],[k A A E,k A A Q,k B F T,k B Q J,k E D L,k D J T,k E O K,k G B E]), ([P G J O,N F O Q,P B D F,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J J Q,k J K B,k A A J,k D K A,k E B L,k E B Q,k J I S,k A A T,k G B J,k B K L,k B F O,k E A E,k E O O,k B K R,k B F Q,k G B O,k I R G,k J E B,k D S F,k A D A,k J J R,k D I K,k E A G,k E E O,k J J D,k D J O,k E I T,k J K D,k E D G,k E D S,k G J E,k I Q L,k E A O,k E A A,k J I R]),
  ([P F G K,P J O Q,P R S T,P B D F,P D F I,N F J O],[k A A A,k A A I,k A A K,k A A L,k A A M,k E O R,k A A J,k D S L,k E B D,k B E Q,k I O T,k I Q B,k F O L,k E E K,k E Q A,k G E K,k I S A,k B Q S,k J G J,k J J D,k D O K,k D S E,k G T B,k J E B,k E R O]), ([N F O Q,P B D F,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J K E,k A E L,k A A J,k D I G,k D K A,k D M L,k E B L,k E D L,k B G F,k E A S,k A F M,k G R E,k B K L,k B L I,k D T M,k B F E,k E S A,k F O L,k B E G,k B F F,k B J Q,k D R G,k B E I,k A R T,k A I O,k A L S,k A R O,k A F B,k J K F,k E Q S,k G L F,k A R B,k B T Q,k D K T,k D L A,k A R I,k A R Q,k F R S,k J B L,k B I Q,k D O Q,k D Q A,k J E A,k J E B,k B K I,k J D O,k A Q G,k J J K,k E D S,k A Q D,k E K I,k G Q A,k J D T,k D S G]),
  ([N F G K,N I L Q,P M O Q,N A L M,P D G I,P D F I,N F I O,N G I O,N E G J,N E F J,P R S T,P I J R,N A L Q,P I O Q,N B I M,N K R S,N B L Q,N A B D,N D F J,N D F K],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A L E,k B R B,k B L E,k B O G,k B B D,k D M S,k B Q J,k D B D,k D I S,k A M Q,k B R K,k B K M,k B T I,k B K K,k D Q I,k B L I,k G B T,k B R O,k F O M,k J D T,k D O I,k D I T,k D O E,k G K J,k A G I,k B T K,k G K M,k I F D,k D A I,k G A F,k G B Q,k J K A,k E J M,k E K B,k I O L,k J B G,k D J D,k D R K,k G B D]), ([N A B D,P M O Q,P B D F,P R S T,P J K R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B K Q,k F M T,k J E B,k A A R,k A E I,k B Q S,k B R A,k B R B,k A A J,k B O G,k D Q J,k D S L,k E B D,k E D A,k J E J,k B Q J,k E D L,k J E G,k B Q B,k E O O,k E T O,k F I G,k F M E,k F M Q,k J J K,k D T T,k G R J,k D Q I,k E B B,k B L I,k B Q A,k A E G,k A J K,k G J D,k G T B,k G T E,k G T O,k G Q O,k G R A,k B K K,k B S B,k D O K,k B S F,k B R M,k E Q G,k F F R,k E R B,k I R I,k J D T,k J E E,k G M B,k D Q D,k D S G,k E A L,k B K B,k E O Q,k E T Q,k E Q B,k G I D,k G I F,k G I G,k J B J,k G K R,k G G O,k G M M,k G K Q,k J K I,k I O M,k I R O,k E Q A,k J G S]),
  ([N I L T,P M O Q,P J K R,P B D F,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K J,k J E B,k A A J,k B O G,k E D A,k J E J,k E D L,k J E G,k E O O,k F K G,k J G S,k J J K,k D T T,k A E G,k I L B,k B L S,k B K K,k G B E,k D B O,k J E E,k J D T,k D J S,k F I I,k F M F,k D Q D,k I Q S,k I D D,k I R I,k E E K,k I M L,k G M A,k D B S]), ([N D F I,P A B D,P B D F,P L Q T,P M O Q,N F L O,N J O R,P D E L,P I L T],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D J K,k B O G,k E D A,k B Q J,k E D L,k B E D,k D T T,k I Q K,k E B B,k B F L,k B L I,k B E B,k B K K,k E E T,k A K E,k I I R,k I I S,k D B L,k D B S,k G L B,k G M F,k D O G,k D Q D,k G Q Q,k J D T,k D E G,k E M F,k I T Q,k F R B,k E E J,k D K B,k D J B,k F K K])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P M O Q,P J K R,P R S T,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K G,k J K J,k J K K,k B K G,k J E B,k A E L,k A A J,k B O G,k D S L,k E B L,k E D A,k B Q J,k E D L,k E F A,k E O O,k F K G,k F M E,k J J K,k B K L,k E B B,k B L I,k F O A,k G S A,k A E G,k G B M,k D D E,k F O L,k G B E,k F S D,k J K L,k D J S,k D J Q,k A F F,k E E K,k E E M,k F R D,k E F S,k I O M,k I Q S,k I T S,k A R A,k E M S,k F O Q,k D B L,k D Q Q,k E A K,k E E G,k G L S,k D J D,k D O G,k I Q A]), ([P I L T,P D E L,N F L O,P B D F,P E G J,P F I L],[k A A A,k A A K,k A A L,k A A M,k B E D,k E Q A,k E B D,k E D A,k B E B,k I Q K,k G L B,k B Q S,k D B L,k E E T,k I K D,k A K E]),
  ([P A B D,P J K R,P R S T,P B D F],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J K G,k J K M,k J E B,k A A J,k E B D,k E D A,k J E J,k E F A,k E D S,k E O O,k F M E,k J D O,k G B M,k I Q K,k B I O,k D K D,k F S D,k B I M,k F S E,k D J M,k D E I,k I Q E,k G Q R,k E E K,k E E R,k E E T,k G Q M,k I S G,k J A I,k E O Q,k I E B,k G B S,k D F D,k F S A]), ([P J K R,P B D F,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J K M,k J K Q,k F M T,k J E B,k A A J,k E B D,k E D A,k J E J,k E D S,k B Q S,k E T O,k F I G,k F M E,k J D O,k G J F,k G T B,k I Q K,k B I O,k D M S,k D R A,k D O K,k B I M,k G L B,k G D O,k E Q B,k D J F,k I Q B,k I R O,k E Q A,k J G S]),
  ([P D E G,P B D F,P F I L,P E G J,P O Q T,N D F O],[k A A A,k A A L,k A A M,k G S B,k E B L,k E A S,k B K L,k F L I,k J G J,k G L B,k E Q A]), ([N M O Q,N J M R,N O Q S,P B G J,N B F O],[k A A A,k A A I,k A A L,k A A O,k E D I,k E D T,k G J B,k J D O,k E A O,k E A A,k J I R]),
  ([P I L T,P B D F,P R S T],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J J Q,k J K G,k J K R,k A E L,k A A J,k E B D,k E B Q,k E D A,k E D L,k B I R,k D A S,k D I K,k D M T,k D R B,k E A G,k B I Q,k J J D,k E Q K,k G S F,k G L F,k D L A,k I Q B,k B E D,k J K S,k B E B,k A E O,k B Q S,k D E J,k A A T,k E E T,k G R R,k E I I,k G Q R,k E F S,k E M M,k F M E,k A G A,k D E L,k J E D,k D F F,k J K T,k F I A,k F M A,k E A L,k G A S]), ([P M O Q,P O Q T,P B D F,P A B D,P D E K],[k A A E,k A A L,k A A Q,k B O G,k B Q J,k E D L,k D Q I,k E O K,k F M A,k G B E,k G M G,k D J S,k E E T,k J A E]),
  ([P D F L,P J M R,N D F I,P O Q T,P F I O,P B D F,P A B D],[k A A A,k A A L,k A A M,k E E Q,k E E T,k E D A,k J A D,k I Q K,k J E K,k D J G]), ([P B D F,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J J Q,k J K G,k J K R,k J L A,k A E I,k A A J,k D Q J,k E B L,k E B Q,k E D A,k D I K,k D K E,k D M T,k E A G,k J G S,k B K L,k J G M,k J J D,k E Q K,k E S F,k I T O,k J G J,k G S F,k I K Q,k J K S,k E A S,k D B O,k B Q S,k G R Q,k G S D,k A A T,k E E K,k A T K,k E I I,k D J L,k A T J,k D D B,k J L B,k J K T,k J L D,k G Q O,k E M M,k F M E,k F T L,k J E D,k D E L]),
  ([N D F L,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J L E,k A A J,k E B L,k D E B,k B K L,k F M E,k B K R,k J E B,k E A J,k D I K,k G E I]), ([P F L O,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J L F,k A A J,k E B Q,k F F A,k F E T,k J E B,k J J D,k E A G]),
  ([N D I O,N I O R,N A L O,N B L O,N K R S,P D G K,N E L O,P D E K,P D F K],[k A A L,k A A M,k I E Q,k I E L,k D Q J,k D S L,k E B D,k D R J,k D M I,k G B K,k I K T,k G S I,k B S S]), ([N I O R,N A L Q,N D I J,N E L O,P A B D,N A L O,N B L O,N K R S,N J K M,N B D F,N F I O,N E I O],[k A A A,k A A K,k A A L,k A A M,k A A O,k D O T,k E B D,k E D A,k B I O,k D K D,k D R A,k E A A,k E A G,k G B M,k B I M,k I M M,k I R S,k I M L,k I R R,k F S E,k D D A,k D E A,k D G F,k D L T,k D E I,k J L I,k E G A,k G B R,k G D I,k G D K,k F R Q,k D G O,k B R S,k I K R]),
  ([P F I L,N J K M,P R S T,N K R S,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J L E,k J L F,k J L G,k A A J,k E B D,k E D A,k B I O,k D M S,k D R A,k E A G,k A L L,k I Q K,k B I M,k J E B,k J E J,k D D L,k E O O,k E T O,k F I G,k F K G,k J J K,k G T O,k I L B,k F E G,k D B O,k J E E,k E O Q,k F I I,k I D D,k I D J,k J L J,k J G S,k E F S,k G D J,k G D K,k D G A,k D G O,k I K A,k I K R,k F A I,k D B E]), ([N J K M,P A B D,N K R S,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J L E,k J L K,k A A J,k D S L,k E B D,k E D A,k B I O,k D K D,k D R A,k D T S,k E A G,k D R O,k I Q B,k B I M,k I Q G,k J E J,k E O O,k F I G,k D R J,k D G O,k D E A,k G B M,k G T O,k G R M,k F S E,k G D K,k D E I,k E F S,k E G A,k J G S,k I E Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P F G J,N F G O,N J O R,N D I J,P D E F,P D F G,P J R T],[k G L F,k F D T,k D L E,k B J O]), ([N D I L,P D F G,N D I J,P L Q T,P R S T,P M O Q,P I J M,P F K M,P D F J,P D E L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A K L,k B K G,k D K K,k G R K,k G R L,k A A J,k D S L,k E B L,k E D L,k B Q A,k I K G,k B K L,k B L I,k F O A,k F O G,k D B I,k F O L,k G O F,k G O A,k G R E,k B F I,k D M F,k D S G,k D M J,k B F G,k G L D,k G L R,k J D T,k D A B,k I Q T,k F F I,k B M L,k D Q Q,k B M M,k J L M,k A Q T,k D R E,k E L B,k J D F]),
  ([P E F J,N A D I,P B E G,N E F K,P I L Q,P L Q T,N D I J,N B D I,P D E F],[k A A D,k A A I,k G D I,k G L D,k B R T,k F F I,k F Q S,k D M O]), ([P I L Q,P B E G,N B D I,P E F G,P D F J,N G I O,N F J K,N J O R,P L Q T,N E F K,N D I J,P D E F,P D I L],[k A A E,k A A I,k A A Q,k E K I,k E D L,k J L Q,k B L I,k B T T,k D M F,k F R A,k G Q S,k D Q Q,k F F I]),
  ([P D E F,P G M O,P M O Q,P I L T,P R S T,P I J M,P J K R,N B D I,P E F G,N G I O,N F J K,P D I L,P G J O,P D F G],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L A,k A J O,k B I B,k J E B,k A A J,k D S D,k D S L,k D D R,k E T O,k F I G,k F M O,k J J K,k A K A,k G J F,k G S T,k G T A,k G T O,k A F T,k D F S,k D F G,k J L R,k J D T,k J E E,k A O Q,k D Q D,k F I I,k G M M,k I D O,k A F R,k A M R,k D E G]), ([N F G J,N B D I,P R S T,P I J M,P J K R,P M O Q,P F K M,P I L T,N G I O,N F J K,P D F G,N D I M],[k A A A,k A A I,k A A K,k A A L,k A A O,k A A Q,k A O B,k D E T,k D E R,k J E B,k A A J,k D S D,k D G M,k D K S,k D E M,k B I D,k B L F,k B Q B,k F K G,k J J K,k G F Q,k F O L,k B Q A,k D D E,k I L B,k D R K,k D R G,k F D M,k D B O,k J L S,k D B I,k I J A,k I J G,k E J G,k F B Q,k J B G,k J E E,k F B E,k B A J,k B T B,k I L M]),
  ([N F G K,N D I O,P M O Q,P I J M,P G K M,P R S T,P J K R,P F K M,P I L T,N G I O,P A B D],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L E,k J L G,k J E B,k A A J,k E B L,k E D A,k B B D,k E D L,k J E G,k D D J,k E T O,k F K G,k J J K,k B K L,k G S Q,k I Q K,k D D R,k B L I,k A O M,k G J F,k D D E,k I L B,k F O L,k D D L,k J L O,k D B O,k E F S,k A F T,k J L T,k D F G,k A L B,k G D K,k G O O,k G S L,k A M S,k E A L,k D O G,k F G A,k J D T,k G D J,k D G R,k E K I,k F B Q,k F E G,k I J J,k I K F,k D L K,k B S B,k D F K,k F Q R]), ([P I O R,P J K M,P A B D,P R S T,P J K R],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k J L E,k J L F,k B K K,k J D O,k J E B,k A A J,k E D L,k J E G,k D S J,k E B A,k E D S,k F G T,k F K D,k F L R,k F M L,k J G S,k J J K,k B L I,k A O M,k A T R,k B E F,k D D Q,k J M A,k G O Q,k I J M,k I O M,k D B E,k A L L,k E J M,k F E G,k F A I,k E F S,k J D T,k I I O,k D Q D,k E A L,k G F O,k I I L,k B S F,k D F S,k F Q D]),
  ([N I L Q,N B D I,P J K R,P F G J,P D E F,N I O R,P M O Q,P R S T,P I J M],[k A A A,k A A G,k A A M,k A A O,k A A Q,k D F B,k J L F,k J D T,k J E E,k J E J,k J E G,k D S G,k E A L,k E O Q,k F F B,k F I I,k B B F,k G B R,k I D R,k I R F,k G F T,k D I R,k B S O,k G A M]), ([N B D I,N E F G,P G K M,P J K R,N I O R,P M O Q,P R S T,P I J M],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K M,k J L G,k B K Q,k D E R,k J E B,k D B E,k A A J,k E D A,k D K S,k E D L,k B L D,k F I G,k F K G,k J J K,k I Q K,k J M D,k B L I,k G T O,k I L B,k D D L,k E K I,k D B O,k F E G,k F B Q,k D L K,k I O M,k I Q A,k I J J,k D F K,k D O G,k F Q R,k G D J,k B S B]),
  ([P I L Q,N D I O,P I J M,P G K M,P R S T,P J K R,P F K M,P M O Q,N G I O,P A B D],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J L E,k J L G,k J E B,k A A J,k E D A,k E D L,k J J K,k I Q K,k B L I,k B L S,k D D L,k J M A,k F E G,k I O M]), ([N E F G,P A B D,P R S T,P M O Q,P I J M,P G K M,P J K R,P F K M,N I O R],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A Q,k J L E,k J M E,k B K Q,k D K R,k D B E,k J E J,k E D L,k J E G,k A E R,k A F G,k E G A,k B L I,k E F T,k A K T,k I E I,k I E J,k I E M,k A T S,k B E J,k B I I,k D D F,k D E E,k D L E,k A K O,k A L Q,k I M L,k B B B,k I R R,k D B S,k J M F,k D D R,k J D T,k I E K,k D Q D,k D S G,k G O E,k G O K,k E F S,k D M G,k J G L]),
  ([P B D G,N I L Q,P M O Q,P D G I,P A B D,N A L M],[k A A Q,k E F G,k G B F,k J B G,k D K I]), ([N I L Q,P A B D,N O Q T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L E,k J L G,k A A J,k D S M,k E B F,k E B O,k E D D,k J J D,k E D L,k B K L,k I Q K,k E A G,k J L L,k F O L,k D D L,k J E B,k J E E,k J E G,k J E J,k B K K,k J D O,k J M B,k E O O,k F K G,k E O Q,k F I I,k F K I,k F M R,k B F K,k B J S,k E D S,k A E G,k I L B,k I D J,k I D R,k I L Q,k J B J,k J D T,k J M G,k D B O,k I R R,k D K M,k D S G,k E A L,k I J M,k I D D,k D D R,k I J L,k D R J,k G M Q,k D R G,k I M J,k J M I,k D B L,k D E G,k G O M,k A M R,k I D M,k D A D,k I D O,k J I M,k D O L,k D O J,k G A O,k I E O,k G B R]),
  ([P A B D,N O Q T,P R S T],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L E,k J L G,k J M J,k A A J,k D S M,k E B F,k E B O,k E D D,k J J D,k E D L,k B K L,k I Q K,k E A G,k J L L,k B L I,k F O L,k D D L,k J E B,k B K K,k J D O,k J M B,k F I G,k F K G,k F M Q,k J J K,k B F K,k B J S,k E D S,k G T O,k D D E,k I L B,k B L S,k F E G,k J M G,k D B O,k I O M,k I O O,k F B Q,k D D J,k D D R,k I J E,k I J G,k I J J,k I K F,k J L O,k D R K,k D B I,k D B L,k D R M,k E F O,k E K I,k G L F,k D R G,k G T A,k J L S,k D F S,k B G M,k B I F,k J L Q,k F F I,k B G S,k D M F,k B T J,k G R B,k E K D]), ([P M O Q,N D L M,N F J K,N I L Q,N A B D,N D I J,P D M O,N B L Q,P D F M,N D L Q],[k A A K,k A A Q,k B R M,k G K M,k I D L,k B Q R,k A G F,k D M J,k F T T,k G M S,k B T T,k J D T,k G O K,k D S G])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N O Q T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L E,k J M K,k A A J,k D Q K,k D S M,k E B F,k E D D,k J J D,k E D L,k B Q R,k B R B,k B R E,k B R G,k B R I,k B R J,k E A G,k G R J,k J E B,k J E J,k B Q B,k E O O,k F I G,k J J K,k B Q A,k G B M,k A Q B,k B R R,k G S T,k G T I,k G T L,k G T O,k E R S,k D M I,k B R M,k I F E,k E R B,k J E E,k A Q J,k E T Q,k G K K,k J M L,k E D S,k G S O,k J D O,k D A A,k B I O,k D R A,k B I M,k F S G,k D K T]), ([N D L O,P D E F,P F G J,N G K M,P D F G],[k A A A,k A A L,k A A M,k E B D,k E D A,k G T I,k G T O,k D K T,k G L F]),
  ([N A B D,P A G I,P R S T,P F G J,N G K M],[k A A I,k A A K,k A A M,k J L E,k J M M,k B Q R,k A A J,k E B Q,k B R E,k J M O,k E R M,k F I G,k F S J,k D T D]), ([P D L O,P D E F,P F G I,P J M R,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k J L F,k J L G,k J M M,k A A J,k E B Q,k E D A,k A K D,k F I G,k E K R,k E R M,k I Q K,k F D I,k D O R,k D R O,k D T D,k J E D,k I L B,k E T R,k D L F,k D G D,k G E L,k F T A,k B R S]),
  ([N I J M,P D E F,N D L O,P O Q T,P K S T,N B D F,P F I L,N F I M,N F I J],[k A A A,k A A L,k A A M,k B D G,k D L F,k B K K,k E B L,k E D A,k D D S,k F A I,k B K L,k G T L,k J G J,k D L T,k D S I,k G S S]), ([P E F J,P D E F,P O Q T,P F I L,N D L O,N F I J],[k A A A,k A A L,k A A M,k G S S,k A R G,k E B L,k D S I,k F A I,k B K L,k J G J]),
  ([P D E F,N J K M,P R S T,P I M O],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A O,k J J Q,k J L E,k J L G,k J M M,k E B D,k E B L,k E D A,k B I O,k D A R,k D M S,k D R A,k E A A,k I Q K,k B I M,k A E E,k B A M,k J I R,k D D L,k J M Q,k E A O,k J L L,k J M R,k B O Q,k G T J,k G T K,k J M O,k B O O,k D D J,k I Q B,k J M S,k J M T,k J E K,k D L T,k F E K,k G T L,k D D S,k G D G,k I R L,k D G A,k J G M,k I K A,k F A I]), ([N E L O,N D I J,P D I L,P O Q T,P F G J,P A B D,N G K R,P E F G],[k A A A,k A A L,k A A M,k I K S,k E B D,k E B L,k E A S,k I K T,k B K L,k D G Q,k J G J,k G D K,k E F S]),
  ([P E L O,P B G I,P R S T],[k A A I,k A A K,k A A M,k J M M,k A A J,k E B Q,k F K G,k F D I,k D T D,k G E B]), ([N M O Q,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J M M,k A A J,k D S L,k E B L,k E B T,k E D S,k B K L,k J D O,k F O L,k D I J,k D R A,k J O A,k A I R,k B Q R,k D B E,k D B I,k J O D,k J L L,k I K G,k D D E,k I K S,k F M T,k A K L,k B J Q,k E A S,k B I Q,k F G J,k J O B]),
  ([N D E F,P R S T],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L E,k J M M,k J O E,k B Q R,k D B E,k D B G,k D B I,k D S L,k B G A,k B Q K,k E D L,k B O G,k I K G,k F I D,k F K E,k D S K,k D S S,k D T T,k E B B,k D D D,k B K I,k I J R,k I J Q,k A K L,k F O J,k D D R,k D D J,k D S G,k E A L,k G Q F,k D R B,k J E G,k J E J,k F G R,k F M K,k J G O,k G M Q,k E F S,k F F K,k J L T]), ([N F G J,P O Q T,P M O Q,N B D F,P D E F],[k A A A,k A A E,k A A I,k A A O,k A A Q,k B B E,k D K S,k D R A,k D R B,k E D L,k B B D,k B K K,k J E G,k B L I,k F I D,k D D R,k F O J,k F M K,k J G O,k G O S,k A K A,k D K M,k D Q D,k D R K,k G M M,k F F T,k J D J,k A M R,k E T S,k B T K,k D Q Q,k E K B]),
  ([P I M O,N B D I,P E G M,N E F I,P O Q T,P M O Q],[k A A A,k A A L,k A A O,k A A Q,k F G R,k F L O,k B O G,k G F M,k D T T,k D F S,k B K K,k I I L,k F O J,k E A L]), ([P I L T,P D F I,P O Q T,N O Q S,P E G M,P M O Q,P A B D,P D I L,P D E F,P F I L],[k A A A,k A A D,k A A E,k A A L,k A A O,k A A Q,k E F S,k F A I,k B O G,k B G A,k E D L,k J O I,k D S S,k F I D,k B M B,k J E G,k G Q G,k B M A,k E A G,k D L J,k D L R,k J F A,k F E K]),
  ([P R S T],[k A A A,k A A D,k A A E,k A A I,k A A L,k A A M,k A A O,k A A Q,k J J Q,k J L E,k J L F,k J L G,k J M M,k J O E,k J O F,k E D A,k B G A,k E D L,k B O G,k J O G,k I Q K,k B L I,k F I D,k D S S,k D D L,k B K I,k G Q G,k F O J,k D S G,k E A L,k B B F,k G Q F,k I O L,k F K T,k B R E,k A L L,k D O L,k J O J,k J G O,k D R T,k J E G,k G O T,k E A G,k D L J,k J G M]), ([P D F I,P K R T,P M O Q,P J R S,P I J R,N E F I,N D L S,P F I Q,N D L Q,P F I O,N D L M],[k A A I,k A A L,k A A M,k I G D,k I D J,k G R T,k J E O,k E B L,k J E T,k A Q I,k F O T,k G T J,k J G E,k D L J])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N I M O,P M O Q,P O Q T],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k J O K,k B O G,k B M B,k B Q J,k D K L,k D R T,k D T K,k E D L,k J E G,k D T T,k B M A,k B M D,k B G D,k E O K,k F I D,k F K E,k F M A,k J J I,k J J L,k B I R,k D I K,k D K E,k D M T,k D R B,k E A I,k G Q J,k I O R,k E A T,k G G D,k G M J,k G Q D,k I J O,k B Q S,k D B E,k E G J,k E G L,k G B G,k G O T,k D E O,k D L R,k D L S,k J O L,k D D L,k E E T,k G B E,k J A E,k D J S]), ([N E F I,P M O Q,P O Q T],[k A A A,k A A I,k A A K,k A A L,k A A O,k A A Q,k J O M,k D L L,k B O G,k F K B,k F L O,k J G O,k D T T,k A R L,k B K K,k I I O,k D M J,k F O J,k D B S,k F F E,k D K M,k D Q D,k A K R,k G M A,k F D O,k E J M,k E Q A,k D G J,k G F I,k G A J,k B S F]),
  ([P D E F,N B D F,P M O Q,P O Q T],[k A A A,k A A I,k A A L,k A A O,k A A Q,k J O G,k J O M,k J O O,k B O G,k B L F,k J G O,k D T T,k F A I,k B K K,k I O L,k F O J,k E A L]), ([N D E F,P M O Q,P O Q T],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O M,k A E L,k B Q R,k D B E,k D B I,k B O G,k D S L,k B Q J,k E D L,k F G R,k F K B,k F M K,k J G O,k D T T,k I K G,k D S K,k E B B,k E O K,k F K E,k J J I,k D B R,k B K K,k I J A,k I J M,k D D D,k F B Q,k F O J,k A K G,k D D J,k A K L,k D K M,k E A L,k J M I,k E F S,k G O O,k D E G,k D G M,k A M R,k G F Q,k F F T,k D R K]),
  ([P M O Q,P O Q T],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k J O M,k J O O,k J O R,k B O G,k B Q J,k E D L,k B L F,k E O I,k E T M,k F G R,k F M K,k J G O,k A J T,k J O Q,k D T T,k D S K,k J J I,k F A I,k A J R,k B K K,k G O L,k I O O,k A F F,k F O J,k A R R,k D Q D,k D S G,k E A L,k D B S,k G G T,k I O L,k G M M,k G O E,k B T I,k A L D,k D J D,k E R B,k B T K,k G B D,k E K B,k D R K,k J B G]), ([N F I L,P D E F,P O Q T],[k A A A,k A A I,k A A L,k A A M,k A A O,k J O S,k E B D,k E B L,k E D S,k I Q B,k B K L,k J D O,k B I O,k D R A,k B I M,k I Q A,k D K T,k E A S,k G L F,k F G J]),
  ([P E F G,P D E F,P O Q T],[k A A A,k A A I,k A A L,k A A M,k A A O,k J O S,k E B L,k E D S,k B K L,k J D O,k D R A,k F A B,k G L F,k E A S,k F G J]), ([P D I J,N E F I,P O Q T,P F I L,P I L T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k J O O,k G L O,k B O M,k E B L,k E B Q,k E D A,k E D S,k B O L,k B K L,k F E T,k G T O,k F G B,k E A E,k F G J,k I Q K,k B I O,k D M S,k E A A,k F G D,k E A S,k A L G,k D L F,k I J T,k A L I,k F E K,k J E K,k E A O,k E A Q,k J I R,k J J E,k F I F]),
  ([P G J O,N B D F,P O Q T,N E F I],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A O,k J O S,k B K G,k B O M,k E B L,k E B Q,k E D A,k B G A,k E D S,k B O L,k F O D,k J D O,k D T A,k B J D,k B I O,k D I J,k D M S,k E A A,k G E I,k I J T,k F E T,k I Q K,k D D L,k D L F,k F E K,k J E K,k J E L,k E A O,k E A Q,k D L I,k J I R,k F E E,k G T J,k J J E,k F I F]), ([N B D F,N E F I,P O Q T],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A O,k J O O,k J Q D,k D L L,k D S L,k E B D,k E B L,k E B J,k E D S,k B G F,k E A S,k B K L,k B J F,k J D O,k D T M,k F J S,k F L I,k J G J,k B I M,k D M S,k A R E,k D D L,k D L T,k E J M,k F E K,k B E Q,k I K A,k F E Q,k D A E,k F R O]),
  ([N G J O,P I L T,P O Q T,N E F I,N D F I,P F J O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J O S,k J Q E,k B G F,k A A J,k E A S,k E B D,k E B L,k E B J,k E D S,k D T M,k J A O,k B K L,k B J F,k J D O,k F J S,k F L I,k B I M,k D I J,k D M S,k E A A,k D B O,k G L B,k F D A,k A E O,k B Q S,k D B L,k D B M,k D E I,k E F F,k I K A,k I K K,k G R R,k E M G,k I F K,k E F S,k F S B,k J F F,k B S Q,k J I R,k G I M,k E B K,k I F Q,k I M K]), ([P I O Q,P E G M,P D I O,N D F S,P O Q T,P D E I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k I F O,k J O S,k F D A,k A A J,k E D S,k I F Q,k J D O,k I M K,k E A A,k E B K,k J I R]),
  ([P I L T,P D E F,P O Q T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O S,k J O T,k J Q A,k B O M,k D S L,k E B Q,k E D A,k E D S,k F A I,k D K R,k B O L,k J D O,k J Q B,k J Q E,k B A Q,k E A E,k B I O,k D A R,k D I J,k D K D,k D M S,k E A A,k E Q A,k F K S,k A L F,k D J M,k B E Q,k J Q F,k B J B,k G R Q,k I K J,k G E D,k F D I,k J K O,k I L B,k A S B,k E Q E,k E T B,k J A Q,k D B O,k D M L,k G L L,k F S L,k B Q S,k D B M,k E I I,k E F F,k E F S,k I F K,k D E L,k G I L,k J F B,k J Q G,k J E K,k E A Q,k J K T,k J J E,k F M D]), ([P Q S T,P A B D,P B D F,P O Q S,P D G J,P G J O],[k A A I,k A A M,k E B Q,k E O M,k F M D,k G B J,k G Q Q,k D K A,k E E T,k J A G]),
  ([N D F S,P E G M,N D F I,P F I O,P B D F,P O Q S,P G J O,P O Q T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J O S,k B K G,k B O M,k D Q J,k E B Q,k E D A,k E B J,k E D S,k B O L,k F O B,k I F S,k I K L,k J D O,k E A E,k B J D,k G T D,k G T O,k B I O,k D I J,k D K D,k E A A,k B Q S,k G E D,k G I I,k G R Q,k J Q J,k F D G,k I F L,k I L B,k I O E,k I O F,k D B O,k E B K,k D D A,k I F K,k J F B,k J J E,k E A Q,k J F E,k J L D,k D E L,k G Q O,k F T L,k E M L]), ([N D F L,P D F S,P B D F,P O Q T,P G J O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k J O S,k B K G,k E B Q,k E D S,k F O D,k J D O,k B J D,k D K D,k D M S,k G Q Q,k G L L,k J A Q,k B Q S,k E F F])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D F L,N E F I,P O Q S,P G J O,N I O Q,P B D F,P O Q T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k D L Q,k A F K,k J O O,k A E L,k B O M,k D T M,k E B Q,k E D A,k J E J,k E D G,k E D S,k B O L,k B G G,k E Q E,k E R L,k D K E,k D M T,k J D O,k E A E,k B D I,k I Q K,k G T M,k G T A,k E A A,k G S S,k D L F,k B Q S,k D L T,k J E K,k E E S,k J Q J,k E A Q,k I T E,k J J E]), ([N E F I,P B D F,P O Q S,P G J O,P O Q T,N I O Q],[k A A A,k A A I,k A A K,k A A M,k A A O,k D L Q,k J Q M,k D L L,k E B Q,k J E J,k J Q L,k A L M,k D M T,k I F S,k J Q K,k G T A,k D B M]),
  ([P B D F,N I O Q,P D E F,P O Q S,P O Q T],[k A A D,k A A I,k A A M,k A E J,k J O T,k D S B,k D T M,k E B Q,k B G F,k J Q O,k G E L,k G S R,k E R L]), ([N I O Q,P O Q S,P O Q T,P D E F],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k J O S,k J O T,k J Q A,k J Q Q,k B O M,k D O T,k D S B,k E B Q,k E D S,k J Q E,k B O L,k A T O,k J D O,k A J T,k F A G,k G S R,k E A E,k B I O,k E A A,k F B M,k E K Q,k E R L,k F I F,k J F B,k G E L,k J J E,k B R S,k E A Q,k F T A,k J E K,k D G D]),
  ([P D L O,P E F I,P B E I,P E I L,P F I L,N E F G,P O Q T],[k A A I,k A A M,k E B Q,k E K R,k E R M,k F T A,k G E L,k B R S]), ([N B D F,P O Q S,P D E F,P O Q T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J O Q,k J O T,k J Q A,k J Q E,k J Q I,k J Q R,k B O M,k E B L,k E D A,k E D G,k E D S,k D K S,k A J T,k A R K,k F A G,k F A K,k J G R,k B O L,k B K L,k J D O,k F B T,k A R J,k J F T,k I Q I,k E A E,k J F F,k D I J,k D M S,k E A A,k J F B,k D S I,k E A S,k J J E,k G I J,k G I R,k E A Q,k J Q S,k G I O,k G S S,k G T A,k D L T,k B Q S,k G T L,k E G L,k D D S,k I G E,k I S R]),
  ([P E F I,P B D F,P F I L,P G J O,P B E I,N E F G,P O Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A R K,k J O S,k E S J,k A R J,k E D S,k D B O,k J Q S,k J D O,k A J R,k D M S,k E E K,k G T A,k B Q S]), ([P O Q S,P D E F,P O Q T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O S,k J O T,k J Q A,k J Q I,k J Q R,k J Q T,k E B L,k E B Q,k E D A,k E D S,k D K R,k B K L,k J D O,k B A Q,k J G J,k D I J,k D M S,k F K R,k E A S,k B J B,k G E D,k F D G,k I L B,k D B O,k F B T,k G I R,k J R A,k A R M,k I J T,k D M L,k E Q B,k J A M,k E Q J,k G S B,k B Q S,k D B M,k E F F,k J Q K]),
  ([P A B D,P B D F,P O Q T,P G J O,P J M R,P F I O,P F I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k J O S,k E E L,k B K G,k E B Q,k E D S,k J L D,k F O D,k J D O,k G L O,k J Q L,k B J D,k D I J,k D K D,k D M S,k G E D,k G Q Q,k G R Q,k G L L,k A K E,k E M M,k D B M,k I I J,k F T L,k D B O,k D E L,k G I L,k J E K,k J Q G]), ([N A B D,P G J O,P O Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k J O S,k B K G,k B Q S,k E B Q,k E D S,k F O D,k J D O,k B J D,k D A R,k D M S,k F S K,k G T A,k E R M]),
  ([N I O Q,P D E F,P O Q T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J O S,k J O T,k J Q A,k J Q R,k D O T,k D S B,k D T M,k E B Q,k E D A,k J E J,k E D S,k A T O,k B G F,k B G Q,k B I R,k D I K,k J D O,k J R E,k B G B,k E A T,k B I O,k E A A,k G E D,k J E T,k J I R,k F D I,k E A O,k I L B,k J R D,k D G E,k J Q D,k G S R,k J Q S]), ([N B D F,P D E F,P O Q T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J O Q,k J O T,k J Q A,k J Q E,k J Q I,k J Q T,k J R F,k A A J,k E B L,k E D S,k D K S,k A J T,k A R K,k E J D,k F A G,k B K L,k J D O,k F D A,k A R J,k J F T,k J G J,k D I J,k D M S,k E A A,k E A S,k J I R,k G I J,k G I R,k J R E,k E B K,k J Q S,k G I O,k G T A,k G T G,k E G L,k B T B,k D D K,k I G F,k I S M,k I M B,k F B A]),
  ([P D E F,P O Q T],[k A A A,k A A I,k A A L,k A A M,k A A O,k J O S,k J O T,k J Q I,k J R B,k J R G,k E B L,k E D S,k B K L,k J D O,k J G J,k B I O,k D K D,k E A A,k E A S,k J I R,k J R E,k E A O,k E E K,k J R D,k G Q L]), ([P G J O,P O Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k J O S,k J R I,k B K G,k E B Q,k E D S,k D B E,k F O D,k J D O,k B J D,k D I J,k D R A,k G E D,k I K S,k F D I]),
  ([P O Q T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O S,k J R I,k J R J,k D S L,k E B D,k E B L,k E B J,k E D S,k B Q R,k D B E,k D B I,k B G F,k E A S,k B K L,k B J F,k J D O,k I K G,k D T M,k F G J,k F J S,k J G J,k B I M,k D R A,k D B O,k A K M,k F D A,k A K L,k I K R,k E F S,k D G O,k G D K]), ([N G K M,N D L O,P E F M,P A B D,P D I L,P J O Q,P F G J,P G J L,N F G K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k J O K,k D A K,k D G O,k D J F,k D R I,k B A M,k A A J,k E B L,k E D A,k E M D,k G D F,k G E S,k G D A,k B K L,k G T O,k E D F,k F B M,k G D K,k E G K,k E F O,k E F R,k I F G,k J F F,k J F G,k E A T,k J I R,k D S R,k I M F,k I M O,k J E Q,k I D F,k E G I])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D L O,N F G K,P F G J,P A B D,P D I L,P F I L,P B F I,N G J M,P E F M,P J O Q,P G J L],[k A A A,k A A I,k A A L,k A A M,k A A Q,k J R L,k E D A,k E A L,k B I M,k G T O,k B K K,k J D O,k E D S,k J D T,k E F O,k E I E,k G D K,k B S G]), ([N F G K,N G J M,P B F I,P F I L,P F G J,P G J L,P A B D,P D I L,P E F M,P J O Q],[k A A A,k A A D,k A A I,k A A M,k A A Q,k J R M,k B G D,k E B Q,k E A L,k E G F,k G E S,k B S G,k D G O,k E I E,k B G K,k B I M,k B K I,k J D O,k J D T,k E D S]),
  ([P F G K,P G J L,P E F G,P F G J,N E I J,P A B D,P B E L,N B E F,N G J O,P D E L],[k A A D,k A A I,k A A K,k A A L,k A A M,k J O K,k E L D,k B A M,k B G F,k D B O,k A A J,k D S L,k E B D,k E B Q,k D T M,k B B T,k I K R,k I K T,k F I O,k A K Q,k F B T,k B A G,k E I A,k E S O,k B J M,k A K S,k E E F,k A B K,k D T D,k E A T,k E G F,k E S R,k F I J,k G E R,k J E Q,k B S J,k I M E]), ([P G J M,P B E L,P F G J,P E F G,N G J O],[k A A E,k A A M,k A A Q,k F I K,k I J O,k E D L,k E D G,k E S M]),
  ([P G J L,P B F I,P F I L,P F G J,P A B D,P D I L,P E F M,P E F G,N E I J,P B E L,N B E F,N G J O,P D E L],[k A A M,k J R R,k J R Q,k E A S,k J R O]), ([P G K M,N I L Q,P J M O,N G J L,N G I M],[k A A A,k A A D,k A A I,k A A M,k B G K,k B G B,k B K I,k J B A,k J D T,k E D S]),
  ([P D L O,N F G K,P J O Q,P F G J,P E F M,P J M O,N G J L,N G I M,P E I L,P B E I,P A B D,P B F I,P F I L,P I O Q],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k J O K,k B G B,k A O G,k A A J,k E B L,k D T D,k E G A,k B K L,k E K S,k I I F,k F T A,k F T B,k B S G,k G D K,k F G I,k F G K,k E E F,k E G Q,k G J L,k J R T,k D A K,k D R I,k F R G,k J I R,k G J O,k D S R,k I M O]), ([N G K M,N G I L,P J O Q,P E F M,P A B D,P D I L,N D L O,P F G J,N F G K],[k A A A,k A A I,k A A K,k A A L,k A A M,k J O K,k J R K,k B B S,k D G O,k D R I,k D T E,k A A J,k E B L,k E D A,k G D F,k J I T,k B Q A,k B K L,k G T O,k D R L,k G D K,k A G E,k E F O,k E F R,k E G K,k D T G,k J B R,k J F G,k A Q J,k D S R,k I D F,k I M O]),
  ([P B E I,P D E L,P A B D,P D I L,P F I L,P E F M,P E I L,P E F G,P F G J,N E I J,N B E F,N G J O,P E F I],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A I F,k A Q S,k A T G,k A G M,k B G F,k A A J,k E A S,k E B D,k E B Q,k E D A,k J R R,k B D E,k J R S,k D T M,k B G D,k E A L,k F J A,k B G B,k E A J,k E S O,k I K T,k J S A,k G T O,k J S B,k J R T,k E F O,k E I E,k G D K,k B S G]), ([P I L Q,P G K M,P F I L,N B F G,P F G J,P E F G,P I J M,P D E L,P E F J,P E F I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k B D S,k E S E,k F I R,k F I Q,k B A M,k B L L,k A A J,k B O M,k E B D,k E D A,k E D L,k A E I,k F I J,k B O E,k D D L,k D T D,k J B A,k E D Q,k E J L,k F D J,k B O I,k E D S,k F E M,k B A E,k I K T,k I L A,k E E D,k I J O,k B S G,k G D Q,k B T I,k J F M,k E A L,k E I E,k F E O,k A I I,k D I B]),
  ([N G J M,N I L Q,P I J M,P G K M],[k A A A,k A A I,k A A M,k A A Q,k B I M,k E A L,k J D O,k J D T,k E D S]), ([P G J M,P D E L,P F G J,P E F G,N G J O],[k A A E,k A A M,k A A Q,k F I K,k I J O,k E D L,k E D G,k F D F]),
  ([P G K M,P I J M,N G J M,P F I L,N B F G,P F G J,P E F G,P D E L,P E F J,P E F I],[k J S F,k J S E]), ([P D E I,P F G J,P F I L,P E F G,P E F J,P E F I,N G J O,P A B D,P D I L,P E F M,P E I L,N B E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J R K,k A K K,k F B M,k A A J,k E B D,k J S G,k J S D,k D G D,k G D L,k J S I,k B J S,k D G O,k J D O,k I K T,k E A A,k F D J,k J I T,k J E D,k E A Q]),
  ([P D E L,P G M R,N F I J,N D E I,P J R S,P F G I,P E F G,P J M R,P Q S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k D B O,k G D A,k A A J,k E B Q,k E D A,k I L B,k B A G,k E J I,k F D J,k F D L,k D T D,k J E D,k F I J,k D G S,k J E Q,k F Q K,k I R K,k B S I]), ([N G K M,N G J M,P D F I,P F I L,N F I J,N D E I,P J R S,P F G I,P E F G,P B G J,N O Q S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k J O K,k B D D,k A I R,k J D M,k D B O,k A A J,k E B E,k E D B,k E E F,k E B A,k B J R,k I L B,k F J O,k E A A,k J I R,k E A O,k E B K,k J S K,k G E A,k G E B,k G E E,k D I A,k D T D,k B S Q,k G L I,k E L S,k F R M,k F T K])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N G J M,N D E I,P F I L,N F I J,P D F I,P J R S,P F G I,P E F G,P B G J,N O Q S],[k A A A,k A A K,k A A M,k A A Q,k J S L,k D B O,k E A L,k B I M,k B K K,k F J O,k F J Q,k E D S]), ([P F G J,P B G J,P E F G,N G J O,P F I L,P D F I,P E F J,P E F I,P A B D,P E F M,P E I L,N B E F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A Q,k J O K,k A L M,k F E B,k B A M,k A A J,k E A S,k E B L,k E D L,k A L L,k B A Q,k B K L,k J S J,k F I M,k D B O,k F J R,k F J T,k B J Q,k E A T,k J S M,k B I S,k J S G,k G E D]),
  ([P B G J,P F I L,P E F I,N G J O,P E F G,P D F I,P E F J,P A B D,P E F M,P E I L,N B E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J S O,k F E B,k A A J,k E B L,k A I G,k D R A,k D R G,k B K L,k A I K,k B K K,k J D O,k B M R,k J F G,k E D S,k B M S,k I G L,k F O I,k J D T,k E E F,k G J R,k E G Q]), ([P F I L,P E F I,P E G J,N G J O,P E F G,P D F I,P E F J,P A B D,P E F M,P E I L,N B E F],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J S Q,k A A J,k E B L,k D I J,k D I M,k B K L,k B K K,k J D O,k B M R,k F J T,k J F O,k E D S,k B M S,k D B O,k F O I,k J D T,k E E F,k A T Q,k F D D]),
  ([P J K M,P I L Q,P J M O,N F G K,P E F K,P E F G,P L O T,N F J M,N G J O,P A B D],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k B J G,k B K K,k J D O,k D S L,k B O J,k E D S,k I K G,k E E D,k E O B,k E T J,k F G G,k F J Q,k F O I,k A T Q,k D B O,k E E F,k A K M,k E J F,k F D D,k A K L,k J F M,k E F O,k D I B,k D R F,k F S G,k G D K,k B S G,k A B K,k F R J,k E G T,k F D E,k A I D,k D G G]), ([P I L Q,N F J M,P L O R,P E F M,N F G K,P E F G,N B D F,P A B D,N G J M,P E F K,P L O T,N G J O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F M S,k A A J,k D S L,k E A S,k B B D,k D S G,k B O D,k I K G,k B D A,k J S S,k B D B,k B E M,k B I M,k D R A,k D E A,k D A K,k D G O,k B A K,k G R M,k E M B,k G D A,k J S B,k F B M,k F B O,k I I F,k G D L,k E D Q,k G J L,k E G Q]),
  ([P Q S T,P F G J,P J O Q,P A F G,P A B D,P B E I,P E I L,P L Q R,P D E J,P E F M,P D E I,P K M R,P L Q T],[k A A A,k A A G,k A A K,k A A L,k A A M,k J O K,k J R K,k B Q G,k A A J,k E B L,k B Q L,k E S K,k B K L,k J I R,k J F G,k D S R,k I M O,k I D F,k E K T,k I I G,k F T A,k E G Q,k F R G,k G J O]), ([N J K M,P L Q R,P J O Q,P E I L,P A B D,P E F M,P L Q T,N B D F,N F G K,N F J M,N G J M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k B E M,k B I M,k D S L,k E B L,k D R A,k E A A,k D E A,k D A K,k D G O,k B K L,k B A M,k G R M,k G D F,k G D A,k F B M,k G D L,k J T A,k E E F,k F G I,k J F F,k G D K,k E F R]),
  ([N G J M,P E F M,P A B D,N B D F,N F I L,P E F G,P E F K,N G J O],[k A A A,k A A I,k A A L,k A A M,k A A Q,k D R O,k D R Q,k D S L,k E A S,k E B D,k E A L,k I K G,k I Q B,k I Q F,k J S T,k D R R,k D R S,k J T B,k B K K,k J D O,k J S F,k B J S]), ([N D E F,P A B D,N G J O,P E F G],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A E L,k D B F,k D B G,k D B I,k D B J,k D S L,k E D L,k A E K,k F I Q,k I K E,k I K G,k B L I,k D D L,k J S R,k J T D,k B J F,k I O L,k J B M,k D R G,k B M R]),
  ([P G J M,P D E F,P E F G,N G J O],[k A A Q,k F A A,k B J F,k D R G,k J B M,k B M R]), ([P E F M,N E I Q,P G J L,N E F K,P I L Q,P M R S,P J M R,P I Q S,P Q S T,N D I J,P A B D,P I L S,P D E F,N G I M,N E J M],[k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A T Q,k G M L,k A R S,k E B D,k D T K,k F F L,k I K K,k B L F,k B G T,k D B L,k G O A,k D M M,k A O J,k E F O,k F G O,k E K M,k G D I,k J I D,k B R T,k F B J,k F Q S,k D F S]),
  ([N B E F,P E F J,P G J L,P M R S,P J M R,P I L Q,P Q S T,P I Q S,P A B D,P D E F,P D E G,N J Q S,N E F M,N E F K],[k A A D,k A A E,k A A I,k A A O,k A A Q,k B S A,k D F Q,k G L D,k E D L,k I S T,k F F L,k B L I,k I B J,k I L E,k E G B,k E K M,k D E Q,k F Q S,k F G O,k D F S,k J I D,k F B J]), ([P E F J,P M R S,P D E F,P A B D,P I Q T,P I L T,P E F G,P G J L,P J M R,P I L Q,P Q S T,P I Q S,N E F M,N E F K,P G J Q,P M O Q,N A I J,P D E J],[k A A D,k A A I,k A A Q,k A J O,k A K B,k G L D,k D M J,k F S D,k F F L,k I Q O,k E T S,k J D G,k J T I,k G D D,k E F O,k E G B,k G R O,k I B J,k D E D,k I S T]),
  ([P L Q S,P G L Q,P E F G,P B E F,P Q S T,P I L Q],[k A A I,k J D I,k F M I,k E S D,k D Q R]), ([N D I L,P I L Q,P A B D,P I Q S,P Q S T,P F J L,P M R S,P J M R,P E F G,P B E F,P M O Q,P F M O,P D E F],[k A A B,k A A E,k A A I,k A A O,k A A Q,k A J O,k G L Q,k B E K,k B T O,k E D L,k A J M,k I Q R,k B B Q,k E K M,k B L I,k J T K,k B B D,k J I D,k B F A,k I B M,k B E T,k D D R,k E E G,k E E J,k I Q M,k I T R,k E M T,k B D Q,k F R D,k D J J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F G J,P A B D,P E F G,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k B B O,k D J E,k D R G,k J T E,k B K G,k A A J,k B O M,k E B D,k E B L,k E D A,k B B E,k D R A,k D R D,k E D L,k B B L,k B M R,k A J L,k J T F,k B K L,k I O S,k B K K,k J D O,k J F Q,k B L I,k J D Q,k B M S,k B B J,k B G D,k E O F,k F G K,k F J T,k J F G,k J F O,k B J S,k B O I,k E D S,k E E A,k D R E,k B F B,k D R K,k D B O,k J S F,k E E D,k F O I,k J G K,k J G T,k F B L,k J S S,k E E F,k A T A,k F D D,k D B T,k J T G,k D M J,k I Q Q,k J T J,k D F O,k D M B,k J T L,k A O J,k E F O,k F G O,k E K M,k G D D,k J I D,k D Q Q,k I Q O,k B I A,k F F L,k J D K,k B I J,k B T J,k D E F,k E K E,k E F K,k I B F,k I G A,k B T I,k D D R,k A D L,k E E J,k D A M,k I T R]), ([N E F M,N A D L,P F G J,N E I J,N F G K,N J L R,N G J L,N G J Q,N J Q S,N A D I,N B E F,P E F G],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k J O K,k D O D,k B S A,k A Q S,k A R D,k F T J,k D B J,k A A J,k D S L,k E B L,k F S F,k F S G,k F A B,k G L F,k B K L,k D G B,k E A S,k F G K,k J B T,k F A R,k E E D,k I S D,k J B K,k D A A,k D G O,k I K G,k G D L,k F T A]),
  ([P I L Q,P A B D,P E F G,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k J T E,k J T M,k B K G,k J D M,k A A J,k B O M,k E A S,k E B D,k E B L,k E D A,k B Q K,k A J O,k J T F,k A Q S,k B A M,k E T T,k F A D,k G L F,k B K S,k B O F,k F A E,k B K L,k E D M,k A J M,k E A L,k A Q Q,k E T R,k G K T,k E F L,k E K F,k G T O,k E D R,k F G I,k B L J,k E E G,k F A Q,k F A F,k D T D,k D T F,k F B M,k G D D,k F G F,k E E F,k F A J,k E K S,k F G L,k J T O,k J S T,k A S A,k B D L,k I Q G,k B K I,k E D S,k F G G]), ([P A B D,P E F G,N G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k J T E,k J T M,k J T Q,k B K G,k J D M,k A A J,k B O M,k D S L,k E A S,k E B D,k E B L,k E B Q,k E D A,k J T F,k B A M,k E T T,k F A D,k G L E,k G L F,k B O F,k B M J,k F A E,k B K L,k J D S,k B G D,k E A L,k E T R,k G K T,k E F L,k E K F,k G T O,k E D R,k B K O,k F G I,k E A J,k J R T,k D T G,k D T J,k F B M,k G D D,k F G F,k E E F,k E K S,k B J S,k D A K,k D G O,k D R I,k F G L,k B F J,k G D L,k J T O,k I K I,k J T A]),
  ([N G K M,N A B D,P E F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B Q R,k E B D,k E B A,k F A E,k J D O,k D A K,k D R A,k B A M,k G L F,k F Q I,k E Q S]), ([P E F G,N G J O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k J T R,k B O M,k D Q J,k B Q R,k B R B,k J T S,k J T F,k G R J,k B I M,k E A L,k B K K,k J D O,k J S F,k B O I,k E D S,k A O J,k E E D,k F G G,k F O I,k B R M,k G L F,k E E F,k D R F,k E R G,k J F M]),
  ([N F G K,N D L O,P J M O,N J M R,N A B D,P M O Q,N I L S,N G I L,N E F G],[k A A K,k A A O,k J O K,k B T Q,k D L A,k B R B,k B B D,k J B Q,k D Q L,k I E R,k E R I,k B R O,k F R E,k A L T,k D M E,k A M A,k F E O]), ([P B D I,P G K M,P I L Q,N A B D,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T T,k E Q S,k B L L,k A E Q,k B Q S,k B R B,k A A J,k D Q J,k B G A,k B Q K,k E D L,k B O E,k E S J,k G R D,k G R J,k E D M,k B L I,k A G E,k A O J,k E R A,k B L J,k E D Q,k E R G,k J F O,k D O G,k J B L,k A S D,k D S T,k E A A,k E E D,k F B D,k F B G,k B K I,k J D O,k D T B,k D T D,k D T F,k D T K,k J F M,k E D S,k E R K,k E R O,k E R F,k G Q D,k E A L,k F L F,k J F L,k G L B,k E E B,k B Q D,k E R E,k K A A,k G O Q,k I O M,k B R E,k E O S]),
  ([P G K M,N A B D,P I L Q,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K A B,k B G F,k B Q S,k B Q T,k A A J,k E B L,k B G A,k E D L,k B R M,k B G O,k F B M,k B K L,k B L I,k B K A,k F G K,k D A T,k D O G,k J B L,k A S D,k D S T,k E A A,k E E D,k F B D,k B K I,k F G B,k G Q J,k D T B,k E D S,k E R K,k F G G,k F S K,k E A L,k B I S]), ([N B D I,N E F I,N A B D,P L O R,N G K M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A B I,k B R M,k B K G,k A A J,k E B D,k E D A,k E B A,k B S R,k G L O,k G T O,k F G B,k A J F,k F F A,k E R O,k D M S,k I Q K,k A G G,k B T S,k F R F,k F S I,k D A E,k I K D]),
  ([N A B D,P I L Q,N G J O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T T,k K A D,k B L L,k A A R,k B Q S,k B Q T,k B R B,k B R D,k A A J,k D Q J,k E B D,k E B L,k D K T,k E B A,k B O E,k B R S,k F B M,k G R J,k B K L,k I Q B,k J D O,k A O J,k E S E,k D M S,k E A A,k A S D,k F B D,k D T D,k K A E,k A G E,k E Q S,k E R A,k G K D,k E R O,k E D Q,k J I Q,k G T B,k G T I,k E R G,k D Q O,k D A E,k B R E,k J F O,k I E E,k E O S,k B J Q,k G L B,k E A T,k E S S,k I T G,k F Q J,k E I K]), ([P F I L,P Q S T,P I L Q,N G J O,N F I J,P D E G,N D I L],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B D S,k F L L,k J T T,k K A F,k B D F,k A L L,k D E R,k A A J,k E B L,k E D L,k D K R,k A L M,k B K L,k B L I,k J D Q,k G L B,k D O B,k D O G,k J F O,k J I E,k E G B,k E M J,k F K M,k I B O,k B G T,k D E G,k D K B,k F R B]),
  ([P G J L,P J M R,P A B D,P Q S T,P I L Q,P D F I,P M R S,P M O Q,N F G K,P F G J,N F I Q,N D I L],[k A A E,k A A I,k A A Q,k I R D,k G L T,k E D L,k J I D,k D D J,k B L I,k E O G,k E E M,k F T S,k G A T,k J A A,k D F J,k I A E]), ([P J O R,P Q S T,P A B D,P D F I,N A I J,N F G K,P F G L,P M R S,P G M R,N G L M,P D E G,P M O Q,P I L Q,P F G J,N D I L,P D E F,P E F I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k G L Q,k B K G,k D E R,k A A J,k E B L,k B K E,k B M R,k E B I,k B T Q,k B K L,k F O A,k J F O,k E G B,k E L G,k K A I,k D K F,k D O B,k J B I,k F S E,k I B K,k F O F,k D E K,k J B T,k J D A,k I B L,k D D J,k E E M,k F S D,k I T T,k G T S]),
  ([P B D I,P I L Q,N G J O],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T T,k K A F,k B G F,k A E R,k B O M,k D Q J,k E A S,k E B D,k E D A,k E D L,k D B E,k D K S,k E F O,k B G O,k B L I,k G R G,k G R J,k B K A,k D L B,k G O D,k A T M,k D D A,k D D E,k A T I,k A K L,k B K I,k I K K,k I K M,k I K O,k D B L,k D B S,k B J S,k B O I,k E D S,k G O B,k G O E,k E E D,k D O L,k D Q D,k E O B,k F L F,k F O I,k E E F,k K A G,k D J J,k D L K,k I O M,k I Q D,k D L D,k K A J,k B J Q,k B O B,k D O G,k B J K,k B J O,k J F M,k D L E,k E G B,k G R K,k I B K,k D D J,k J B T,k E E M,k F S D,k I T T,k D J R]), ([N G J L,P D F I,P I L Q,P Q S T,P B E F,P I J M,P M R S,N E G K,N B D I,P D F J,P M O Q,N G L M],[k A A A,k A A B,k A A G,k A A I,k A A Q,k B I S,k B K G,k D E R,k E B I,k E A L,k A O J,k F G M,k B L I,k F O A,k F E O,k F G G,k E A K,k D O B,k G D I,k G D J,k D M B,k D M E,k B S B,k B F A,k J F M,k B E T,k E K M,k F E M,k F Q R,k B D Q,k D L K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P J M O,N J M R,N B D I,P B E F,P D F J,P M O Q,P I J M],[k F E O,k F G G,k D M E,k G D I]), ([P D F I,N F G K,N G J O,P Q S T,P I L Q],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T T,k K A K,k B G F,k A A J,k B O M,k B B D,k B Q K,k E D L,k A R B,k B T Q,k D F K,k D K R,k D K S,k D K T,k A F F,k D E R,k B G O,k E D M,k B L I,k A R A,k D D J,k D D R,k F G O,k B K A,k B L J,k F D Q,k F D R,k J B A,k B G K,k D T K,k B O I,k E D S,k B K I,k E E D,k F E I,k K A L,k F D S,k J I D,k J I E,k K A M,k D O G,k E A L,k I I L,k I O L,k E L E]),
  ([N F G K,P Q S T,P I L Q,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J T T,k K A F,k K A K,k K A O,k B K G,k A A J,k E B L,k B B D,k E D L,k A R B,k D K R,k D E R,k B K L,k B D A,k J D Q,k A R A,k A O J,k F G O,k G T R,k B D B,k D D M,k D B L,k G L B,k D O B,k D O G,k J F O,k J I E,k E K M,k F K M,k J A J,k I A F,k E F E,k A D R,k I A S,k B T K]), ([P J O R,P G J L,N B D I,P A B D,P I L Q,P F I Q,P Q S T,P F G I,N D F I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k D E R,k A A J,k E B L,k A O J,k F G O,k B K L,k J I E,k F L J,k J F O,k D D L,k E K M,k F K M,k J A J,k I A F,k E F E,k A D R,k I A S,k B T K]),
  ([P D E G,P E G J,P I L Q,P G J L,N D F I],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k G L L,k G L B,k A S F,k A A J,k E D A,k F B D,k I Q K,k D T D,k F F A]), ([P D F L,P F I J,N O Q S,P E G M,N E F L,P A B D,P Q S T,P B G I,P I L Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k E M E,k F L A,k F L B,k B L L,k A A J,k E D B,k E D L,k E D R,k I Q K,k E J Q,k F F A,k A D M,k D T D,k J E B,k G J T,k B I R,k E G Q,k E A T,k I G Q,k I G R,k J E O,k I M A,k B T M,k E B K,k J I O,k E A A,k F G B,k I O R,k E D S,k F E R]),
  ([P F I J,P J R S,P Q S T,N B D I,P A G J,P G J L,N O Q S,P E G M,P A B D,P B G I,P I L Q,P E I L,P D E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k B L L,k E D B,k I Q K,k F A S,k I I J,k K A T,k D B O,k F S M,k G L O,k I A M,k D E O,k E J S,k I T G]), ([P G J L,N D F I,P I L Q,P Q S T,N G J O],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J R K,k J T T,k K A F,k K A K,k B L K,k B L L,k D J K,k A A J,k E A S,k E B D,k E B L,k E D L,k B Q L,k D B E,k D K R,k A F E,k B O E,k B D S,k F L L,k B K L,k F A F,k B D R,k B E G,k K A R,k B J Q,k D A T,k D I M,k D O G,k E A T,k A I R,k G E D,k K A S,k D B L,k D B M,k I K A,k I K K,k B D I,k K B A,k F A R,k A I K,k D D L,k D G S,k D G T,k A R F,k A I J,k E E R,k E F A,k J E O,k D B O,k A F T,k A K E,k I A M,k I K D,k E F D,k E F E,k I T L,k J A K,k J E B,k J E D,k D F E,k E D J,k J I Q,k E A A,k G M K,k G S G,k I T J,k E E B]),
  ([N F I J,P L O R,P Q S T,P I L Q,P D I L,P A B D,P F L Q,N E F J,N D F I,P E G J],[k A A I,k A A K,k A A L,k A A M,k A R F,k D D L,k G L B,k A A J,k E B D,k D B O,k E E R,k D B L,k A K K,k I K K,k A K E,k I A M,k I K D,k E F D,k I T L]), ([N D F I,P Q S T,P I L Q,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J T T,k K A F,k K A K,k K B B,k B K G,k B L L,k D J K,k J D M,k A A J,k E B D,k E D A,k E D L,k D B E,k D E R,k B G B,k B D E,k B D S,k F L K,k B J R,k J D Q,k D I I,k D T D,k B D R,k E A K,k B J A,k D O B,k F A O,k E A L,k K B D,k I Q K,k F A S,k F F A,k I T L,k I I J,k G L O,k D B O,k D E L,k G D J,k F L F,k E D S,k J B A,k D G A,k I K K,k I A M,k E F D,k E J S,k G E J,k F Q O,k B S Q]),
  ([P F L O,P B G I,P I L Q,P A B D,P Q S T,P D F L,P L O S],[k A A I,k A A K,k I G Q,k A A J,k E G Q,k F F A,k G J T,k D T D]), ([N L O R,P D F I,N E F I,P J R S,N G I O,N O Q S,P A B D,P Q S T,P B G I,P I L Q,P E G I,P F G K,N F L O],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A Q,k J O K,k D S Q,k I S E,k F E B,k B L O,k D B B,k D L L,k D T D,k J E B,k E B E,k E D L,k B O E,k A R G,k D L F,k D L G,k B L M,k E O G,k F E G,k E L L,k G J T,k D M A,k J E D,k D L R,k D A F,k E G Q,k E D J,k I G M,k J I Q,k D T Q,k E A A,k J J J,k I Q L,k J E R,k B J S,k E D S,k I I M,k F E I]),
  ([P E G K,N E F I,N O Q S,P D F I,N L Q T,N G I O,P I R S,P L O R,P A B D,P Q S T,P F L Q,N F L O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k J O K,k A J S,k D T O,k F E B,k D B F,k A A J,k E B E,k E B M,k E D B,k A S S,k E D L,k D F M,k D L G,k I K A,k I K D,k I K K,k A L R,k E J E,k G J K,k A L Q,k E G Q,k E G A,k I G J,k I G M,k I G O,k I I F,k D T Q,k I L R,k I L S,k G T B,k G T J,k G T O,k J J J,k E A T,k E B G,k B T B,k D L I,k A G A,k J E R,k J F D,k I L T,k G T K,k D F E,k E B K,k I I M,k J F I,k B J S,k E A A,k G T Q]), ([P B E G,P Q S T,P A B D,P I L Q,P F I L,P I J R,P J R S,N F I J,P E G J,N B D I],[k G D M,k G D J,k G J R,k I G T,k E G Q]),
  ([P Q S T,P I L Q,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k J R K,k J T T,k K A F,k K A K,k K A Q,k K B E,k B G F,k A A J,k E B D,k E B L,k E D L,k B Q L,k D B E,k D E R,k F E B,k I Q B,k B K L,k A J Q,k A L J,k B D S,k E J L,k F A F,k F E G,k F B M,k B D R,k F E M,k A D J,k D F M,k D L F,k D L G,k J F O,k B J Q,k D I M,k D O G,k B G I,k E A T,k A I R,k A S D,k D T R,k J E O,k K B J,k K B F,k B F L,k K B G,k K B I,k A S Q,k B S B,k D G A,k B T D,k E G S,k I Q J,k J B L,k I I Q,k E D S,k E E D,k E A L,k J F M,k F D E,k K A M,k D G G,k F R L]), ([N F I L,P O Q S,P I J M,N G I L,N E F G],[k A A E,k A A I,k A A L,k A A M,k A A O,k A A Q,k E B D,k D K S,k E D L,k I Q B,k B L I,k D K T,k I O L,k J B A,k E A L,k E D S,k F O I])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P I L Q,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J T T,k K A F,k K A K,k K B K,k B K G,k B L L,k E A S,k E B D,k E B L,k E D L,k D K R,k D E R,k E E F,k B O E,k B K L,k J D Q,k A O J,k E D Q,k F G I,k F J R,k F L G,k A O I,k E K G,k F K J,k I F M,k D E L,k D B O,k E G I,k A M L,k K B L,k A D K,k F B O,k A F S,k F E F,k I K K,k D E G,k D D L,k B T A,k E F F,k G L B,k J A L,k D M S,k D O B,k D O G,k J D O,k F F M,k E E A,k J I K]), ([N K M O,P A B D,P O Q S,N G J O],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J T R,k K B M,k B G F,k E A S,k E B D,k E B L,k E D S,k D T S,k E B A,k E D L,k D B E,k D K S,k D T M,k B K L,k B K K,k B L I,k F I B,k F L T,k F L G,k J F F,k F O I,k J S F,k B M S,k I O L,k B M R,k B E A,k F A G,k D K G,k D O G,k B D T,k G M J,k G Q D,k E E S,k D B L,k D D L,k I K A,k F E J]),
  ([P A B D,P O Q S,N G J O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J R K,k J T R,k K B M,k K B O,k B G F,k D K O,k E A S,k E B D,k E B L,k E E E,k D B E,k J D O,k D T M,k B M J,k B K L,k B I O,k D K D,k D M S,k E A A,k E O E,k E T K,k F G I,k F L G,k J F F,k B I M,k J I T,k F S E,k D K T,k E A Q,k D E I,k I Q B,k G R R,k B E A,k F A G,k E F R,k B D T,k D L F,k A F T,k G D J,k J E F,k D F D,k D G A,k A O O,k I K A,k I F R,k F E J,k D D L,k E E S,k E F F,k I A D,k J A R]), ([N J K M,P I L S,N A B D,N D L O,N E F G,N F I J],[k A A I,k A A K,k A A L,k A A M,k A A O,k B Q R,k B Q S,k E B D,k B I O,k D K S,k D M S,k B I M,k G L B,k D K T,k J M O,k I Q B,k B R E,k E O T]),
  ([P O Q S,N G J O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k J T T,k K B M,k K B Q,k J D M,k B O M,k D Q J,k E A S,k E B D,k E B L,k E B Q,k E D L,k B Q S,k B R B,k B O F,k B K L,k G Q T,k G R J,k E D R,k F G I,k F L G,k J F F,k B R M,k A G E,k E R D,k E R L,k A Q B,k K B R,k B K K,k J D O,k J E M,k B J S,k E E D,k J S F,k F F Q,k G Q D,k B M R,k D O G]), ([N A B D,P M O Q,P G J M,P E G J,P G J L,P A G J],[k A A E,k A A K,k A A Q,k F S K,k B Q S,k E D L,k G Q D,k E R J]),
  ([P I L S,P E I L,N I L Q,P Q S T,P D E I],[k B L Q,k F B R,k J F S,k B Q G]), ([P I M O,N B D L,N E F G,N A D L,P G J M,P E G J,P B G J,P M O Q,P D F I,P D E I],[k A A I,k A A O,k F E I,k F B S,k B L F,k D K S,k I I L,k G G G,k I J I,k I O L,k F T A,k G E L,k B R S]),
  ([P D E G,P J R S,N E F G,P G J M,P E G J,P B G J,P M O Q,P A B D,P Q S T,P G J L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A O,k A A Q,k G Q D,k F B I,k G L L,k A S F,k B I O,k D K S,k B Q J,k E D L,k A K I,k E D E,k B L I,k E G E,k E K O,k F E R,k F B M,k F I E,k I J I,k I O L,k A D Q,k I O R,k B T G,k K D B,k D T K,k F B G,k J E S,k D G E,k D L G,k F T A,k G E L,k B R S]), ([P E F I,N A D L,P E I L,N E I J,N E F G,P J R S,N M Q S,P F I M,N B D M],[k A A K,k G G S,k D B E,k B R S,k F A J,k F T A,k J E S,k D G E]),
  ([N B D L,P D F L,P Q S T,P J R S,N I L Q,N E I J,N E F G,P M O Q,P A B D,P G J M,P E G J,P B G J,P D F I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A S D,k G G D,k F E B,k D B E,k D B O,k B Q J,k E D L,k A K D,k E D M,k A Q B,k B L I,k E K O,k F D F,k F I E,k A Q A,k I J I,k K D B,k E G M,k D R T,k D T K,k J E G,k K D E,k D A S,k D L G,k G A R,k J E Q,k J E S,k E M A,k I L L]), ([N E F I,P B D L,P Q S T,P I O Q,P D F I,N I L Q,P J R S,P E G K],[k A A A,k A A B,k A A L,k A A M,k F E B,k E B D,k D L G,k I K A,k J E Q,k I D J,k E R R]),
  ([N D L Q,N M Q S,P J R S,P D E F,N B D F,P M O Q,P D F M,P J O Q,P F J O],[k A A Q,k I D L,k I D K,k D M J,k D D T,k I B S,k I T A]), ([P D F I,P J R S,N I L Q,P Q S T,P M O Q,P J O Q,P I R S,P I O Q,P E G K,N J O R,N E I J,N E F G,P A B D,P G J M,P E G J,P B G J,P D I L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k J O K,k F J L,k A L J,k D B E,k B I O,k D K S,k B Q J,k E D L,k D S G,k J I A,k K D F,k B L I,k E D R,k E G E,k K D G,k I O L,k E G K,k G Q A,k F A M,k G O T,k E E K,k F A I,k D M F,k D S A,k G F J,k J G Q,k K D I,k A Q J,k E G I,k J E E,k J E Q,k D M A,k B D J,k G Q I,k D D T]),
  ([N I J R,N D I J,P J K M,P A B D,P D I L,N D F I,P M O Q],[k A A A,k A A E,k A A Q,k D E O,k D J I,k E D L,k F T L,k I O R,k E M K]), ([P F I J,N D L Q,P M O Q,P E G I,N E L Q,P G J M,P B G J,P J R S,P I J R,P A B D,P D I L,P Q S T,P L Q S],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A O,k A A Q,k G F F,k E D A,k I S O,k B I O,k B Q J,k E D L,k I D I,k I Q K,k I O R,k E D M,k I L D,k B F M,k E M K,k F M B,k D B O,k A M J,k F T L,k J E S,k G F T,k I A O,k I B B,k D O S])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I M O,P L Q S,P D I L,P G J M,P B G J,P Q S T,P A B D,N D L Q,P M O Q,P F I M],[k I D R,k I R I,k G F T,k E M R,k F T L]), ([P B D L,P A B D,P Q S T,P D G J,P G J M,P J R S,P B G J,P M O Q,N D F I,P E G I,P D E L,N I L Q],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A B J,k G M D,k A E T,k E B Q,k E D A,k B I O,k B Q J,k E D L,k A B R,k E G F,k E D M,k B L I,k E S M,k G T O,k G O G,k I J S,k K D K,k D B O,k J E Q,k E G I,k E M A,k K D M,k K D L,k D O S,k D D L,k I D B,k J E S,k E O L,k F M B,k G B E,k G M E,k D J T,k E E T,k J A F]),
  ([P I J R,P E I L,P Q S T,P G J M,P B G J,P D F Q,P M O Q,P F I M,P A B D,P E G I,P D E L,P D L O,P J R S,N M Q S,N I L Q],[k A A A,k A A B,k A A E,k A A I,k A A Q,k J E S,k J E Q,k B K G,k E D O,k J E O,k F D L,k J D R,k A Q I,k I L L,k B J A,k A Q K,k D T K,k E G Q,k I R I,k A F O,k F F D,k G E I]), ([P G J M,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k B J F,k J T T,k K B M,k K B S,k B K G,k B G F,k E A S,k B I O,k B Q K,k E D L,k B K E,k E B J,k J B M,k E E F,k D T M,k E D M,k B L I,k J D Q,k B K D,k B M R,k B J A,k B I G,k B J M,k D A T,k D I M,k D K G,k D O G,k D T R,k E A T,k G B A,k G E D,k G G R,k G O G,k A S F,k I J I,k K B T,k F D F,k K D D,k I J S,k D B L,k K D J,k G M D,k K D O,k A G B,k G G D,k A F E,k A Q B,k E K O,k F I E,k I B D,k A D S,k K D Q,k B T M,k D G T,k G L O,k I O R,k F E R]),
  ([P M O Q,N I L Q,P J M O],[k A A A,k A A L,k A A O,k J D T,k B O G,k B K K,k D T T]), ([P D F L,N E G M,N D F I,P E G I,P B E I,P F L O],[k A A I,k A A M,k E B Q,k E J Q,k E Q E,k F Q M,k G D B,k B S D]),
  ([P F I J,N I J R,P A B D,P E G J,P G M R,N G K M,P D E F,P D G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k E M E,k F E B,k A S F,k B G J,k A A J,k E B D,k E B Q,k E D A,k F R B,k B I E,k I Q K,k D E I,k B L B,k F A S,k G R R,k I I J,k D G D,k I M G,k D B M,k K D T,k G L K,k G L O,k D T D,k D E L,k E M O,k F T L]), ([N I J R,P A B D,N E F G,P G M R,P E G J,N G K M,P D G I],[k A A I,k A A K,k A A L,k A A M,k D K T,k D B E,k E B D,k E B Q,k K E A,k I Q B,k D J I,k D L G,k I R K,k E E K,k D F L,k D D K,k G E L,k G T I,k E G F]),
  ([P B D I,P B D L,P D F I,P A B D,N G J O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T R,k K A K,k K B Q,k K D R,k B G F,k A A J,k E A S,k E B D,k E B L,k E B Q,k E D A,k D B E,k D K R,k D K S,k E E F,k E A L,k D T M,k B K L,k E G F,k A K T,k K D S,k E G A,k E D S,k J D O,k B I M,k D I J,k D M S,k E A A,k D K T,k J M O,k J I R,k I Q B,k E B K,k A L M,k E E K,k K E B,k A L L,k D D K,k E F R,k I S M,k J F G,k B J Q,k I S B,k E A T,k F A R,k J E Q,k D L T,k B Q I,k E G I,k G S M,k B Q G,k I B T,k I D J,k G D G,k E G L,k D G A,k G S K,k I K A,k D B M,k E J D,k I M B,k I M Q,k I G F,k I D F,k G I K,k F R K,k B S Q]), ([P B D L,P D F I,P A B D,N G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T R,k K B M,k K B Q,k K D R,k K E D,k B G F,k J D M,k A A J,k B O M,k E A S,k E B D,k E B L,k E B Q,k E D A,k E E E,k D B E,k D K S,k E E F,k E A L,k A F F,k D T M,k B O F,k B K L,k E G F,k A J Q,k K D S,k E D R,k G T O,k E D S,k E G K,k D E L,k G D K,k J D O,k J S F,k D I J,k D M S,k E A A,k D G O,k J M O,k G D J,k J I R,k I Q B,k D D K,k D G A,k E A O,k E B K,k G T B,k I K K,k J E F,k I S M,k D B M,k K D A,k A Q J,k B Q F,k J F G,k I B T,k I D J,k B Q G,k I M Q,k I M B,k I K A,k E G L,k I D F,k E J D,k I G F,k F R K,k G I K,k B S Q]),
  ([N D L O,N A D E,P B G J,N G K M,P E J K,N B D L],[k A A L,k A A M,k E B D,k E D A,k G I Q,k G T E,k B S Q,k F R K]), ([P E F I,N B D L,N G K M,N J K M,P D E I,P J O Q,P G M R,N E F G,P I O Q],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k D K T,k F I Q,k D B E,k A A J,k E B D,k D I J,k F A K,k I O T,k I Q B,k B D M,k A R K,k E J D,k F A G,k G E L,k A R J,k J F G,k B R S,k D F L,k I R Q,k I S B,k I S F,k F D B,k F A R,k A G Q,k D G F,k K E F,k E K S,k F T A,k F T E,k G I S,k F R T,k B S Q]),
  ([N B E G,N B D Q,P I O Q,P G M R,N E I J,P D F I,N A D L,N E F I,N F L O,N G K M],[k A A A,k A A B,k A A K,k A A L,k A A M,k D G A,k F E B,k A A J,k E B D,k D F M,k I K A,k I K D,k F E L,k F S T,k B S D,k B S E,k I M K,k G J M]), ([P D L O,N B F J,P E G J,P F I L,N G K M,N B D L,P I O Q,P G M R,N E I J,P D F I,N E F I,P Q S T,P A B D,P L O R],[k A A A,k A A B,k A A K,k A A L,k A A M,k A L M,k F E B,k F M S,k A A J,k E B D,k E K S,k F F A,k I I F,k B J R,k E G Q,k K E I,k G D M,k G E Q,k F T B,k D A E,k F R I]),
  ([P D F I,P A B D,N G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J T R,k K B M,k K B Q,k K D R,k K E E,k F E B,k B G F,k E A S,k E B D,k E D A,k D B E,k E E F,k E A L,k D T M,k A J Q,k K D S,k F B M,k E D S,k J D O,k B I M,k D I J,k D M S,k E A A,k D K T,k J I R,k I Q B,k E A O,k E B K,k E E K,k K E G,k A R E,k D L F,k D L T,k J E D,k G E T,k K E J,k G I Q,k G T L,k B S Q,k G D G,k F R M,k D G A,k E J O,k I K A]), ([N D L O,N B D L,P F I O,P G M R,P I O Q,P J O Q,P D E F,P D I L,P Q S T,N I L Q,P J M S,P J M R,N G K M,P E G K,P B G J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k D F I,k B E I,k A G E,k B Q M,k A A J,k E B D,k E B L,k E D A,k B E G,k G I Q,k G T B,k I K K,k B K L,k G T O,k B S Q,k D B M,k D E L,k F R R,k J E F,k A D T,k B Q F,k E K T,k B Q G,k I B T,k E K J,k I K Q,k J F G,k D B O,k I M Q,k I D D,k I D F,k I M K,k F R K,k E M I,k F T O,k F S B,k E M O,k I Q K])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P F I J,P D L O,P A B D,P D I L,N G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k A O F,k J T R,k K B M,k K B Q,k K D R,k F L A,k B G F,k A A J,k E A S,k E B D,k E B L,k E B Q,k D B E,k E E F,k E A L,k A M M,k B M J,k B J R,k B K L,k A Q F,k K D S,k A M O,k I R G,k F L J,k E D S,k B J Q,k D I M,k D O G,k F L D,k E A T,k B I M,k E A A,k J I R,k E A O,k E B K,k K E A,k J E Q,k E L A,k F F D,k J A S,k A D T,k G L O,k B T L,k F R R,k J E D,k B S Q,k I F T,k G E J,k E F F]), ([N B D L,P D I L,P A B D,N G J O,P F I O,P E G K,P D J L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J R K,k A G E,k J T R,k K B M,k K B Q,k K D R,k K E K,k B G F,k A A J,k E A S,k E E E,k D B E,k E E F,k E A L,k A F E,k D T M,k K D S,k E D S,k J D O,k B I M,k D I J,k E A A,k E A B,k J I R,k J J A,k E A O,k E B K,k E A R,k K E L,k A O F,k K E M,k D D L,k D G S,k A F K,k J E D,k J E F,k I A B,k I F T,k J A R,k E F F]),
  ([N F I J,P D I L,P A B D,P J M Q,N G K M,P D E F,P B G J,P J O Q,P F I O,P E G M,P G M R,P B D L,P I O Q,P Q S T,N I L Q,P E I L,P J M R,N D F I],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A T F,k D D L,k D J G,k G L A,k B Q M,k A A J,k E B D,k A S S,k J E D,k J E F,k A R F,k G L B,k B Q F,k E G G,k D B O,k A E O,k B Q G,k I D D,k D E I,k E G L,k I M K,k E M I,k I G I,k I T D,k F S B,k E E S,k B S Q,k G Q R,k G I M,k E M O,k F T L]), ([N B E G,N E F I,N G J O,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k D F T,k J T T,k K B M,k K B S,k K D R,k K E K,k B K G,k B G F,k A E M,k D B F,k A A J,k E A S,k E B D,k E B L,k E B Q,k E D A,k B Q K,k E E F,k E A L,k D T M,k D E F,k B M J,k B K L,k J D S,k E A M,k K D S,k E D S,k J D O,k B I M,k D I J,k E A A,k D E I,k D G A,k J I R,k G Q M,k G R R,k G R S,k I K K,k E A O,k E B K,k K E O,k K E B,k E G F,k G T B,k D B M,k K E Q,k F L J,k I Q K,k I R G,k B J Q,k I M Q,k A M G,k F A S,k E A T,k A M I,k I I J,k J E Q,k A F L,k D B O,k E G I,k E M R,k J A S,k I D D,k I D F,k F T L,k F T O,k E F F,k I M K,k F R K,k I F Q,k B S Q,k G I M]),
  ([P B E G,P A B D,N G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K B M,k K D R,k K E K,k B K G,k B G F,k A A J,k D Q J,k E A S,k E B Q,k E D A,k E A L,k D J K,k D T M,k B M J,k K D S,k B D E,k E D S,k J D O,k D M S,k A S F,k G D E,k G D B,k A A T,k E E O,k D J M,k B E R,k B F E,k E F A,k G S E,k G S F,k A T T,k G D J,k D D A,k G Q K,k G R J,k E I F,k F T L,k G D M,k I Q K,k E I G,k E M O,k G F B,k D T D]), ([P A B D,N G J O],[k A A K,k J T R,k K E K,k K E S,k D B E,k K E R,k A J R,k A J T]),
  ([N D F I,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K B M,k K B S,k K D R,k K E T,k J D M,k A A J,k E A S,k E B D,k E B L,k E B Q,k E D A,k E A L,k B Q S,k B Q T,k B R D,k B R F,k B J R,k B K L,k K D S,k F B M,k E D S,k J D O,k B I M,k D M S,k E A A,k A S D,k G L B,k J I R,k E S S,k F L J,k I Q K,k D Q O,k E Q E,k I E S,k G L K,k G L M,k I E A,k D T G,k D A E,k B F R,k F Q J,k F R F,k E I J,k G K E]), ([P B D F,P D J O,P D F I,N J K M,P J O Q,N A B D,N E F G,N G K M,P E M R,P Q S T,N I L Q,P J R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A F F,k A O S,k D K T,k I A G,k E O R,k B Q S,k B R D,k E B D,k D M S,k E Q S,k A O R,k A G E,k I Q B,k I E E,k B D D,k J E Q,k E R R,k A Q E,k I F A,k G T B,k D A E,k A E A,k F R F,k G K L,k E J A,k F S Q,k F S S,k F R O,k D L T,k E Q D]),
  ([P B D I,P J R S,N I L Q,P Q S T,P D L Q,P E M R,P D E M,P D I L],[k A A A,k A A B,k A G E,k E Q S,k E R R,k I E E,k J E Q]), ([N B D L,N B D I,N A B D,N G K M,N J K M,P J O Q,P G M R,N E F G,P I O Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B R M,k B K G,k B Q T,k E B Q,k D A R,k K E G,k F G E,k F S K,k K A E,k E A J]),
  ([N J O R,N G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k B J Q,k D O G,k J T T,k K B M,k K B S,k K D R,k K E T,k K F A,k B G F,k D Q J,k E A S,k E B D,k E A T,k A S F,k E E F,k E A L,k B R B,k B R D,k F E B,k D T M,k K D S,k G R J,k E D S,k J D O,k B I M,k E A A,k D K T,k J I R,k D Q O,k E B K,k I E S,k I F F,k K F B,k B R E,k G T I,k A Q E,k K F D,k F Q G,k K F E,k D A E,k E R R,k K D G,k J E Q,k F Q F,k I R K,k B T R]), ([N G J O],[k A A A,k A A I,k A A K,k A A L,k A A M,k K B M,k K B S,k K E T,k K F F,k A A J,k B O M,k D Q J,k E B L,k E E E,k E E F,k B R B,k B M K,k B K L,k G R J,k J E E,k F G K,k J F G,k B Q F,k B R M,k B Q G,k E R E]),
  ([N J K M,N I L Q,P B D I,P D E M,P D I L,P D E G],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k K F G,k A G E,k A A J,k E B Q,k D M S,k E A A,k F B K,k G T A,k A Q F,k E R L,k E R O,k E D K,k J I R,k J E B,k D Q O,k B I R,k K F D,k E A T]), ([P F G J,P D M O,P D F I,P M O Q,P L Q R,N A B D,P G J R,P G J M,N D L M],[k A A G,k A A I,k A A K,k A A O,k A A Q,k K F G,k B B I,k B R Q,k G Q F,k B Q S,k I S I,k I Q A,k E R Q,k B R E,k G Q D,k A L M,k I D L,k D A D,k E Q F,k I R F,k D O L,k G A A,k G A L,k G K M,k F S Q,k E J A]),
  ([N J R S,P M R S,P M O Q,P E K M,P B J M,N A B D,P D K M,P D J M,N D L Q,N I L Q,N D I M,P D F I,P G J M,N D L M],[k A A D,k A A G,k A A K,k A A O,k A A Q,k J O K,k B M T,k I D S,k B Q R,k B R A,k D K L,k D Q F,k E A T,k B O A,k D Q D,k I E F,k I E T,k I F B,k B M R,k K F J,k B A B,k D K S,k I D F,k G O J,k D R K,k I D O,k J B G,k A M R,k A M T,k B T K,k A M Q,k B R O,k A G I,k E R T,k G K I,k G K M,k E D K,k E J A,k F S R,k G M M,k E T E,k J D B,k B S L,k E I Q]), ([P Q S T,P G J R,P M O Q,P E K M,P L Q R,P B J M,N A B D,P D K M,P J R S,P M R S,N E F J,P D F I,P G J M,P B D I,P L Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k B Q G,k E Q S,k B Q R,k B R A,k B R B,k D Q J,k B I R,k E D L,k G M T,k G R J,k J E G,k A G E,k E Q T,k E R E,k E R F,k E R J,k E R Q,k J D T,k J B O,k J F D,k D Q D,k D Q L,k I E G,k I F D,k K F J,k B B E,k D K S,k B B D,k G O J,k B T T,k D R K,k F Q A,k I D O,k E Q Q,k A M T,k B T K,k A M Q,k B R O,k A G I,k G K I,k G K M,k E J A,k F S R,k G M M,k E T E,k J D B,k B S L,k E I Q])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F G J,P I L S,P D G I,N I L Q,P M O Q,N A B D,N E F J,N D I M],[k A A K,k A A O,k A A Q,k B Q R,k B B E,k D K S,k B B D,k G O J,k B T T,k D R K,k F Q A,k J B G,k E Q O]), ([P O Q S,P G J M,P D F I,N A B D,N D L M,N I L Q,P M O Q,N E F J,N D I M,P E K M],[k A A I,k A A K,k A A Q,k F M M,k B R A,k D K L,k D Q D,k B L F,k F M J,k J F J,k G M M,k K F M,k G O O,k I O L,k B R E,k E O T]),
  ([N I L Q,P D F I,N A B D,P B D I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k J D M,k B Q R,k B Q S,k B R B,k B R D,k B O M,k D K O,k D Q J,k E B D,k E D L,k B O F,k G R J,k B L I,k E D R,k A G E,k K F I,k E R D,k B K K,k J D O,k J E M,k A O T,k B A D,k B J S,k E D S,k E E D,k J S F,k E R J,k J D T,k G Q D,k G Q E,k D I T,k D K M,k D S G,k D A D,k D M T,k D O A,k G Q A,k J E E,k J E G,k J F R,k E R Q,k E R F,k K F K,k K F O,k E E F,k B Q G,k K F L,k E R E,k B J J,k J F D,k D O K,k D Q L,k I E D,k I F D,k I D O,k D O L,k D R K,k G A A,k G O J,k G K M,k D K S,k E J A,k G O O,k I O L,k B R E,k F S Q,k B T E,k G A L,k I S J,k E Q I]), ([P F G J,P G J M,P D F I,P I L Q,N A B D,N D L M],[k A A I,k K F G,k G Q F,k I Q A,k B R E,k E O S]),
  ([P G I M,P I M R,P Q S T,P B G Q,P M R S,P I M O,P M O Q],[k A A D,k E T F,k J D B,k B S L,k E I Q]), ([N B D G,N D I M,N F J K,P G J M,P E F G,N A B D],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A Q,k A B D,k F Q A,k B Q R,k B I O,k B S O,k B T T,k J D O,k G O K,k E D S,k D S G,k E T G]),
  ([P G J M,P D F I,N A B D,P B D I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F Q,k J D M,k A A R,k B Q R,k B Q S,k B R B,k B O M,k D Q J,k D S L,k B I O,k E D L,k B O D,k G R J,k J D O,k B L I,k A G E,k A O J,k E R A,k G K G,k B A D,k B F K,k B O I,k E D S,k E D Q,k E E D,k E R J,k E R G,k G Q B,k G Q D,k K F R,k B R T,k D M T,k B B E,k D K S,k J E G,k J F K,k B B D,k G O S,k E R F,k D Q L,k D R K,k K F T,k I E G,k E Q R,k K F S,k I E D,k G M O,k J B S,k E Q M,k E S B,k D Q Q]), ([P M O Q,N I Q S,N G J M,P D E K,N D I J,P D E G],[k A A A,k A A L,k A A O,k A A Q,k J O K,k K F G,k B O G,k B Q J,k D T T,k B O K,k E A M,k B K K,k E E D,k B M O,k J F M,k F B K,k D O F]),
  ([P D F I,P B D I,N A B D],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k K F G,k K F Q,k K G A,k E Q S,k J D M,k A E Q,k B Q S,k B R B,k A A J,k D Q J,k B O D,k E S J,k G R J,k A G E,k A O J,k E R A,k E D Q,k E R G,k K G B,k E D S,k J D O,k D M S,k A S D,k G T A,k F B D,k E R O,k D T D]), ([N J K M,N D F I,P D E G,P B D I,P D E M,P D I L],[k A A A,k A A I,k A A L,k A A M,k A A O,k K F G,k K F I,k E B L,k D M S,k B K L,k K A S,k B K R,k B J D]),
  ([P I L Q,P B D F,P D E K,P E K M,P M R S,P M O Q,P B D I,N D F I,P D E G],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k G M B,k E Q S,k B L L,k D Q J,k E D L,k B O E,k G R D,k G R J,k B L I,k B K R,k A O J,k E R A,k G K D,k G K G,k B J D,k E D Q,k K A S,k E R G,k D A D,k D M T,k J E G,k J F K,k E R F,k E S T,k D Q L,k I E G,k I T I,k K F S,k E I K,k E Q L,k G M O,k F Q J,k I A R,k D M M]), ([N G I L,P M O Q,P D M O,N A B D,P A E G,P F Q R,N B F I,N I L Q],[k A A G,k A A Q,k D M Q,k J B G,k F Q J,k D O L,k E I J,k G A A,k G K F]),
  ([P B D I,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K G D,k J D M,k A E Q,k B Q R,k B Q S,k B R A,k B R B,k B R D,k B O M,k D Q J,k E B D,k B Q K,k E D L,k A F G,k B O F,k G R J,k E D R,k A G E,k K G E,k E R D,k B K K,k J D O,k J E M,k B A D,k B J S,k E D S,k E E D,k G M B,k E R J,k K G F,k J D T,k J S F,k D Q D,k G Q D,k D A D,k D M T,k J E E,k J E G,k J E I,k E R Q,k E S L,k E S T,k F L M,k I R A,k I R I,k I D E,k E E F,k I B Q,k A M J,k B F S,k E M Q,k E T D,k F L Q,k D K R,k B F R,k J I G,k F K L,k D Q L,k G M M,k I F D,k K G G,k F T Q,k G F A,k A S L,k B R L,k D O L,k I B A]), ([P G I L,P F J M,N A B D,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k K G I,k B G B,k A A R,k B Q S,k B O G,k B G A,k B Q J,k E D L,k A B I,k B R M,k D T T,k D S K,k A B F,k G L G,k G L O,k G Q J,k A D R,k A F R,k E R J,k A B B,k A F K,k F S J,k F S K,k B S L,k B R E,k D A S,k J E G,k E T E,k A E F,k D B A,k F B L,k F E A,k B S D,k B B F,k B B R,k G E M,k D K S,k B B D,k I I T,k F Q A,k B T T]),
  ([P M O Q,N I L Q,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K F G,k K D S,k K G I,k B K G,k B Q R,k B Q T,k B O G,k E B Q,k E D L,k B J I,k D S G,k A B I,k B R M,k D T T,k J D S,k B L I,k K G J,k G L O,k G Q J,k B J D,k B G L,k D A O,k D M M,k D Q Q,k F E R,k E K O,k E R J,k D T K,k A D B,k F Q G,k F Q I,k I O R,k A D Q,k B S O,k D A D,k D A J,k B T G,k E T T,k K D B]), ([N F I J,N E F G,N A B D,P G M R,N I J R,N I J M],[k K G I,k D L G,k I R K,k F Q F,k B T R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N I L Q,N A B D],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K F G,k K G I,k K G K,k B K G,k A A R,k B Q R,k B Q S,k B Q T,k A A J,k E B Q,k E D A,k B R M,k E D S,k F B M,k J D S,k G L O,k G T O,k F G B,k B S E,k B J D,k A Q F,k B I O,k D A R,k D M S,k D R A,k E A A,k F S K,k A S D,k F B K,k E T T,k J I T,k E R L,k E R O,k E A Q,k E D K,k J I R,k J E B,k J E D,k E R R,k E B K,k B I R,k E A T,k J E Q,k I M G,k K G L,k F E B,k I Q K,k K D T]), ([N J K M,N E F I,N A B D],[k A A D,k A A I,k A A K,k A A O,k K G I,k K G M,k B Q S,k B I O,k D M S,k B I M,k A S F,k K A E,k F B D,k D T D]),
  ([N E F I,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F G,k K G I,k K G O,k B K G,k B Q T,k E B Q,k B G A,k E D L,k A B I,k B R M,k B K K,k J D O,k F B M,k B L I,k A B F,k F G E,k G L G,k G L O,k G Q J,k E D S,k A R E,k B J D,k A D R,k A F R,k E K O,k E R J,k F E R,k F G G,k A B B,k A F K,k F S K,k I O R,k B J I,k D M D,k B S O,k B R F,k D A S,k B T S,k K G J,k J E G,k F Q A,k D M M,k K D B,k F Q G,k D A D]), ([N A B D],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F G,k K G I,k K G M,k K G Q,k B Q R,k E D L,k B R M,k F A F,k B L I,k I Q A,k D A J,k D R A,k F Q I,k B K K,k F G B,k D Q Q,k E D S,k F G G,k K G J,k D S G]),
  ([N G I M,P E J M,P I L Q,P M R S,P G I L,N B D I,P E F G,N F J K,N E G I,P F J M,N F G I,P D F J],[k A A I,k A A L,k K G R,k D M R,k B E O,k I I T,k G M Q,k B L L,k I J B,k D F O,k E J T,k F F G,k B O E,k F Q E,k E D Q,k B S F,k G F O,k G G O,k I I B,k G J T,k E G Q]), ([N J M O,N F J K,N B D I,P M O Q,P I L Q,P M R S,P G I L,P E F G,N E G I,N F G I,P D F J],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k K G R,k B G T,k A S F,k D K M,k D Q D,k D S G,k E D L,k B G S,k A S E,k A S S,k D M T,k A M D,k K G S,k B L I,k D B O,k A S R,k J E G,k J E A,k D B S,k F F J,k D E F,k E F I,k G M R,k J D E,k E F J,k I B E,k I B G,k I B I,k I J F,k D M J,k D F O,k G F L]),
  ([N E F J,P D F J,P B D G,P M R S,N L Q S,P G J M,N F J M],[k A A A,k A A B,k A A E,k A A I,k A A Q,k K G R,k D M E,k B K G,k E D L,k J D D,k J I D,k J D Q,k E F J,k D M B,k I B F]), ([P E F I,P G J M,P M R S,P I L Q,P G I L,P M O Q,P I J M,N B D I,N E G I,P I K M],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k K G R,k B G T,k A Q M,k A Q O,k A S F,k D E R,k B O G,k B Q J,k E D L,k B G S,k A S E,k D M T,k I I I,k D S K,k B L I,k D B O,k B B D,k J E A,k A J R,k A K K,k A F F,k D D R,k K G T,k F E O,k F F O,k F M M,k B T K,k D E G,k E E F,k E J T,k E F I,k F G O,k A K J,k K I A,k G L D,k D B I,k I J D,k I J G,k J D E,k I B E,k E F J]),
  ([N F J M,P F I Q,P G J M,N E F J,P J K M],[k A A A,k A A I,k A A L,k A A M,k A A O,k A A Q,k J O K,k K G R,k B B G,k D M D,k D M E,k B K K,k I O Q,k J D O,k B B I,k B O J,k E D S,k D J D,k E E D,k F M M,k J F M,k E E F,k F E M,k I T R,k D D L,k E E J]), ([P J M O,P F J M,P M O Q,P G J M],[k A A O,k K G R,k F E O,k I R B,k F K Q,k B B E,k D J D,k B B D,k E E I,k D D R]),
  ([P B D F,P E J M,P D E J,P I M O,P M O Q,P G I L,P I L Q,P L M R,P M R S,P F L Q,N B D I],[k A A D,k K G R,k A F F,k E E R,k G M A,k G M F,k I R A,k I T K,k E E I,k E F D,k D J B,k I A R,k F K L,k G M M]), ([P F I J,N D F G,N E J K,P B E G,P E J L,N B D F,P D F Q,P J K R],[k A A A,k A A G,k A A I,k A A K,k A A L,k I S S,k J E B,k A A J,k D Q B,k E J R,k I Q K,k F Q D,k F F A,k B S F,k G E F]),
  ([N D F G,P Q S T,P I L Q,P F I L,P M R S,P E J M,N B D I,P M O Q,P G I L,N E G I],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k K G R,k B D S,k A S F,k B G B,k D F R,k D J B,k D J D,k E D L,k B D R,k A S S,k D M T,k B L I,k F K O,k A S R,k J E G,k J E A,k B A A,k D B S,k F K L,k K I F,k D M R,k G M M,k I A R,k K I G,k D D L,k E J L,k F E I,k F Q D,k B S F,k G F O,k G G J,k I I B,k G J R,k E G Q]), ([N F G I,N J M O,P M O Q,P I L Q,P M R S,P G I L,N B D I,N E G I,N B D F],[k A A D,k A A O,k B A M,k D K R,k B B E,k B B D,k D D R,k K G T]),
  ([P G J M,N E G I,N B D I,P G I L,P I L Q,P J K M],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k B K K,k A S F,k B L L,k J D O,k E D L,k B K J,k A S E,k A S S,k D M T,k B O E,k B O J,k E D S,k B L I,k A S R,k J E G,k E E D,k J E A,k D B S,k K I B,k A R E,k D L K,k B D S,k B D R,k K I D,k K I E,k D Q D,k K I F,k K I J,k F D Q,k F K J,k K I I,k E D Q]), ([N E G I,P I L Q,P J K M,N B D I,P G I L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J O K,k K F G,k K G R,k B G T,k K I K,k B K K,k A S F,k B G B,k D E R,k J D O,k B G D,k B J I,k D O F,k B I T,k A O J,k B O J,k D S J,k E D S,k E E D,k I J A,k F O I,k J F E,k J F M,k D B I,k E E F,k B I A,k E K M,k F F L,k F G O,k F K M,k J D K,k B I J,k B T J,k D E F,k G L D,k J I D,k D J B,k I O K,k E K E,k E F K,k D M B,k I G A,k I B F,k B T I,k D D R,k A D L,k E E J,k D A M,k I T R])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P B D F,P E G K,N K M O,N B D I,P D G J,P I L Q,P D F Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k J O K,k K F G,k K G R,k A F B,k B L L,k A E I,k A A J,k E B A,k E D L,k A A T,k E F D,k E F E,k G J J,k A B L,k B D R,k E E R,k G L O,k G Q Q,k D E O,k E L J,k I T L,k I I R,k J E B,k I T J,k B I R,k E E B,k E A T,k J A K,k J E O]), ([P J M O,P I L Q,P E G K,P G K M,P M O Q,N J M R,N B D F,P E G J,P I J M],[k A A I,k A A K,k K F G,k B M Q,k F J L,k B L A,k F L F,k B M O,k D R F,k B K T,k D D L,k F I L,k I Q A,k F E I,k D B E,k I I M,k F A F]),
  ([P D F I,N E F I,P I K M,N L Q T,P Q S T,P F L Q,P G K M,P E G K,P M O Q,P D I L],[k A A A,k A A B,k A A E,k A A L,k A A M,k A A O,k A A Q,k J O K,k K G R,k I I M,k A L J,k F E B,k E B D,k E D L,k F E I,k D F M,k D L G,k I K A,k F E R,k J E G,k I I R,k B I R,k E A I,k G J K,k E A T,k E G Q,k J E R,k I G M,k I I D,k J J J,k G Q G,k J G D,k D L J]), ([P D E F,N B D F,P J K M,N L Q T,P Q S T,P D I L,P I L Q,P G I L,P E F Q,N D E G],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F G,k A J L,k B K K,k B G B,k F B B,k J D O,k D B L,k E D L,k D D G,k D D I,k B K J,k E B A,k E D S,k I R E,k I Q A,k F A F,k K I Q,k D D L,k I O R,k I S S,k F E R,k D I K,k G E I]),
  ([N D Q S,N D E G,P B F G,P I L Q,P E I L,N F J K,N B D I,P F J M,P J K R,P I M R,P M R S,P D E Q],[k A A A,k A A G,k A A K,k I I B,k I G K,k G F R,k I O G,k B S K,k D B O,k F Q B,k E J F]), ([P I L Q,P G I L,N B D I,P J K M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K G R,k B G T,k K I L,k B K K,k B L L,k D E R,k J D O,k B G A,k A S K,k E L L,k E S G,k F B D,k F J E,k F J F,k I L G,k B O E,k B O J,k E B A,k E D S,k A S J,k D A D,k A E M,k D B L,k E D Q,k E E D,k D E F,k D E G,k F J J,k I A K,k I A R,k J F M,k K I M,k K I O,k K I R,k D S G,k D B E,k F I J,k B A M,k B A O,k D G K,k D R B,k B B D,k J E G,k F F J,k D Q S,k K I S,k E G Q,k G J T,k G G Q,k B S K,k F Q B,k E J F,k E J J,k D B O,k I O G]),
  ([N F G I,P E G M,P G J M,P F J L,P L Q R,P Q S T,N G I M,P J K M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A S O,k B B A,k B G E,k D G L,k I O K,k D Q R,k J D O,k D R K,k F J D,k E D S,k E S I,k F B L,k I L M,k J D T,k A E M,k B A J,k F D K,k D K M,k D E G,k B A I,k G E A,k A M R,k B S K,k I A L,k F Q B,k E J J]), ([P F G J,P D F I,P E G J,P G J M,P G I L,P I M O,P L Q R,P E M O,P D F M,P J K M,N G I M,N F L Q,P F J M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G R,k B B I,k B L G,k J D O,k E D S,k I R F,k D I R,k A I T,k G E B,k F D F,k I J O,k I J S,k D B E,k D B O,k A K F,k I D I,k E G G,k E K T,k F T D,k K D B,k B S O]),
  ([N F J K,P E M O,P F J M,P L Q R,P G I L,P F G I,P E G J,P G J M,P I M O,P J K M,N G I M,P D J L,N B D F],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k D D R,k B D A,k J D O,k A M B,k A M F,k D D M,k E D S,k F F B,k K J B,k D A J,k D G M,k F T G,k E I D,k E K T,k B S K,k I D I,k G F E]), ([P D F I,P F I L,P E M O,P G J M,P F G J,P L Q R,P G I L,N B D F,P I M O,P J K M,P F J M,P F G M,P E G K,P D I L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A L M,k B A M,k B L G,k J D O,k A S S,k F F B,k A K T,k E D S,k F E I,k F F J,k I R F,k I I L,k K J B,k D I R,k G F J,k A I T,k B S O,k G E B,k F T D,k F D F,k E K T,k I J O,k I D I,k D B E,k G A I,k E J D]),
  ([P E G K,P Q S T,N B D F,P J K R,P G J M,P L Q R,P J K M,P F J M,P D I L,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J O K,k B I L,k B E L,k B K G,k B G B,k B Q E,k J D O,k A S S,k E D L,k J E G,k A T E,k A O A,k B Q I,k E D S,k A S F,k F J K,k B Q G,k F J I,k B E S,k F J G,k K J A,k J F D,k B A S,k E B G,k B A R,k I O B,k K J D,k B B D,k B B E,k B B R,k K J E,k D D L,k F I Q,k I O R,k I S S,k D B F,k F E R,k F B B,k G E G,k I L I,k A I T,k D I R]), ([N D F I,P D G M,P M O Q,N E J K,P E J L,N B D F,P J K R,P D E G,P G I L,P F G I],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A Q,k D D L,k A L A,k J E B,k A A J,k D Q B,k J E G,k I Q K,k F K L,k F F A,k G E G,k G L K,k A I T,k D F R,k D I R,k K I G,k I B A]),
  ([N E G J,P E G M,P I M O,P L Q R,N B D I,P M O Q,P E G I,P G I L],[k A A G,k A A O,k D A D,k D F S,k F T F,k G F M,k E K T,k I D R]), ([P F G J,P D E I,P G J M,P M O Q,P G I L,P D E G,P L Q R,N B D I,N E J K,N B D F,P J K R,P E J M,P F J M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k K G R,k B B I,k F K Q,k B A M,k B G B,k D E R,k D B S,k E D L,k J E G,k D K M,k F K O,k F B S,k F K L,k B A A,k I J L,k G M M,k A F R,k D E G,k A M R,k K J G,k A L J,k F F B,k I R F,k D I R,k D O L,k A I T,k A S L,k K J I,k G Q D,k E G E,k E K O,k F T D,k K D B,k B S O]),
  ([P E G J,P A F G,P G I L,P L O R,P G J M,P F J L,P L Q R,P Q S T,P J K M,P I M O,P D E G,P E J M],[k A A D,k A A K,k K F G,k A T B,k A S F,k A A J,k G T A,k F B F,k E K S,k K J A,k F T G]), ([P F G I,N F J K,P F J M,P M O Q,P I M O,N B D I,P L Q R,P G I L,P B F G,P A F G],[k K G R,k E I D,k G E R,k B S K,k E G G,k G F R,k I D R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D L Q,N F J K,P J K R,P F J M,P D F J,N B D I,N J O R,P F K M,P G M O,P M O Q,P D E M],[k A A A,k A A D,k A A K,k A A O,k A A Q,k J R K,k A M F,k F E O,k I D O,k I D I,k J E G,k A M E,k I D L,k D Q D,k I O D,k I D R,k A M R,k D M J,k D B S,k G F O,k G F S,k D E G,k G F L,k D G I,k A F R,k D F O,k I D F,k G L D,k J I L,k D B I,k D I E,k I M T]), ([P G I M,P D G S,P L Q R,P M O Q,P I M O],[k A A D,k A A L,k A A M,k K G R,k F F J,k J B J,k E E E,k D E F,k J D L,k E F K]),
  ([P Q S T,N B D F,P J K R,N B D I,P J K M,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K G R,k K I T,k B K K,k B K G,k D E R,k J D O,k J E B,k B G A,k E D L,k J E G,k J E E,k D S J,k E B A,k E D S,k J D Q,k J S F,k J D T,k B M S,k D I T,k D K M,k D Q D,k D S G,k B M R,k B E S,k K J F,k A S G,k A S R,k D B L,k D B Q,k D B S,k K J J,k A K R,k B A L,k B B E,k D A J,k D G M,k D K S,k D D L,k B B D,k K J K,k F E I,k D D R,k K J L,k D F S,k B A T,k D R K,k K J M,k E G G,k E K T,k I G B,k I I G,k G E M,k A D T,k K J O,k E G Q,k G M M,k I I T,k G K A,k A D R,k D F O,k A J B,k F Q E,k B S O,k B S F,k F T D,k G G O]), ([P O Q S,P L Q R,P D J M,P E K M,P M O Q,P G I L,P E J M,N B D I,P G J M,P I M O],[k A A K,k A A O,k A A Q,k E T L,k F G Q,k F M J,k J F J,k G F T,k B S O,k E I L,k A I S,k D I R,k F F S,k F J M,k A M R,k A T D,k B T K,k A S R,k E K A,k D B S,k G M M]),
  ([N E G J,N G I M,P M O Q,P B D F,P G I L,P G J M,P L Q R,P I M O,N B D I,P E J M],[k A A D,k A A G,k A A K,k A A O,k A A Q,k K G R,k B G E,k A F F,k A S E,k F M G,k D B K,k A S S,k D B O,k J D T,k A S R,k F B S,k D K M,k D B S,k G M A,k G M M,k I R I,k A F R,k E E R,k I T M,k D E G,k G L K,k E F D,k A M R,k A S L,k I B A,k D O L]), ([P B G I,P I M O,P G J M,P Q S T,P M O Q,P L Q R,P B D F,P G I L,N B D I],[k A A G,k A A O,k K G R,k A F F,k A F Q,k D E G,k G M D,k I R I,k E M Q,k I T M,k F T M,k E F D,k B S O,k I B B,k G F T]),
  ([N G I M,P L Q R,P M O Q,N B G I,P E J M,P B D F,P G I L,P G J M,P I M O,N B D I],[k A A G,k A A K,k A A L,k A A Q,k A I T,k B S M,k G G O,k K J S,k A E I,k D I R,k A I B,k A S T,k A B O,k F J M,k I L I,k I L M,k E E F,k A G S,k I O J,k E I B]), ([P J K R,P G I L,N B D I,P J K M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K G R,k K I T,k B K K,k J D O,k B G A,k J E G,k J E E,k D Q G,k E B A,k E D S,k J S F,k J D T,k D K M,k D Q D,k K J R,k E E F,k K J Q,k A F F,k K J T,k K K A,k F J I,k F K L,k A S I,k D J B,k A S R,k E E I,k D B S,k I R A,k G M A]),
  ([P B D L,P D L Q,N I L Q,P J R S,P J K M,N B D I,P Q S T],[k A A A,k A A I,k A A L,k A A M,k K G R,k E R R,k E B Q,k E D A,k J E Q,k E G F,k D E O,k G T O]), ([P I M O,N I L Q,N B D I,P J K M,P J R S,P B G J,P D G J,P E G J,N E F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K F G,k K G R,k B K K,k B K G,k A S F,k B L G,k J D O,k E B Q,k I K J,k E B A,k E D S,k J D S,k J S F,k B L T,k B J D,k G F T,k G E D,k E K K,k F G Q,k I B B,k I D R,k F D F,k E E F,k I J S,k F G S,k K K D,k D B O,k G G D,k G I O,k E K O,k K D B,k A D O,k G M D,k K D Q,k B T M,k D A L,k G L O,k I O R,k F E R]),
  ([P D F L,N D F I,P D G J,P B G J,P J R S,P E G I,N I L Q,P J K M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K F G,k K G R,k B K K,k B K G,k J D O,k E B Q,k E D L,k E B A,k E D S,k J D S,k J S F,k F E R,k B J D,k G G L,k I O R,k G E D,k D D L,k A F I,k E E S,k K D O,k E E F,k E O J,k I T F,k G B E,k D J S]), ([N D F I,P B G J,P D G J,P J R S,P E G I,N I L Q,P J K M,N I M O,N B D I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K F G,k K K F,k B K G,k A M K,k E B Q,k E B T,k B Q K,k D T K,k E D L,k G L O,k J D S,k E D M,k G M I,k D E O,k B J D,k F L T,k J E Q,k G E D,k E E F,k F D L,k F M B,k I L L,k J E S]),
  ([N B D L,N I L Q,P M O Q,P B G J,P J R S,N E I J,P D F I,P G J M,P E G J,N E F G,P D F L],[k A A E,k A A L,k A A Q,k K G R,k G G D,k E D L,k K D F,k F I B,k E E F]), ([P G I L,P J K M,N B D I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k J O K,k J R K,k K G R,k K I T,k K K B,k B K K,k B G B,k D E R,k J D O,k E D L,k B I R,k D I K,k D K E,k D M T,k D R B,k E A I,k B K J,k E B A,k E D S,k E A T,k G E D,k A S F,k J S F,k F D F,k I J O,k I J S,k D B E,k K K E,k B M B,k D R T,k K K G,k B M A,k A L J,k F E B,k K K I,k E G E,k G O T,k G Q G,k D L G,k D L R,k D L J,k J E Q,k J G B,k E G I,k I D J]),
  ([P F G J,P I L Q,P E F I,P G J M,N E L M],[k A A I,k A A K,k K F G,k I J O,k I Q A,k D B E,k F A F]), ([P D I M,N F I M,N B D I,P G J M,N E I M,P M R S,N G I L,P B D L,P M O Q],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k J O K,k K G R,k D I I,k D Q R,k J A T,k A E S,k D B R,k B I O,k D O S,k E D L,k A F Q,k D S G,k E K K,k F G Q,k I D R,k E G E,k E S M,k D E G,k A D K,k E E F,k A G L,k E G G,k E G Q,k D T G,k I I A,k I I B,k D L O,k K K K,k A L D,k D K S,k D R B,k G Q I,k F R A,k J I F,k B T T,k D S O,k G Q A,k I M I,k B S T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F G J,N G M R,P F K R,P M O Q,P I L Q,N D Q S,N B D I,P F J M,P J K R,P M R S,P D E Q,N D I M,P F G I],[k A A I,k A A K,k A A O,k A A Q,k D E T,k D F A,k B B E,k D G M,k D K S,k B L F,k B B D,k G F Q,k G D D,k D R K,k D F O,k G O K,k I J F,k D B I,k K I S,k I M D,k F B L]), ([P I L Q,P D F I,P G J M,P J K M,N B D I,P B D L],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K G R,k K I T,k A G D,k B L L,k J D O,k A E S,k A F A,k A A J,k E D A,k E D L,k D A Q,k D I I,k D Q R,k D T D,k J A T,k A J J,k G J G,k G J I,k B O E,k E G F,k B O J,k D S J,k E D S,k B L I,k A F Q,k E S O,k D K M,k D Q D,k D S G,k A J I,k A O I,k G T F,k E E D,k B G L,k D E G,k I L B,k A G J,k E G I,k D T K,k A M R,k D B O,k E D Q,k F E I,k F B S,k E G Q,k K K L,k I G S,k G F O,k G F S,k G F T,k B S O,k D I K,k A D B,k E I S,k J F K,k D I D,k K K M,k G O O,k I O L,k K K K,k E J L,k I I L,k I I O,k D F S,k B S F,k F Q D]),
  ([P D F I,P B D L,N B D I,P G J M,P J K M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J R K,k K F G,k K G R,k B I L,k K K J,k K K O,k J D O,k A E S,k E D L,k B G Q,k D T G,k J B E,k E D S,k B L I,k D T M,k E G G,k E S Q,k J B G,k B G L,k I D J,k D I R,k D O L,k D R K,k D T K,k B E F,k I D R,k I L Q,k G F M,k G F Q,k G F T,k G G A,k D F S,k D G M,k B S O,k D I K,k G O M,k I I L,k I J L,k I O L,k J I L,k D B L,k D B E,k D I Q,k E J D,k I O B,k G A I,k I D I]), ([N I L Q,P D E I,P M O Q,P G J M,N B D I,P F I M,P B D L,N G I L],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k K F G,k K G R,k D T G,k J B D,k J B G,k B G Q,k B I K,k B Q J,k E D L,k J B E,k E G G,k D I R,k D O L,k B G O,k B L I,k B J B,k B G L,k D T K,k D T L,k F L M,k I D R,k I R I,k E D K,k G F M,k G F T,k G G A,k A M J,k E M Q,k F F B,k F L Q,k D F S,k B S O,k D I K,k G L L,k I J I,k J I G,k D B L,k F T O,k D I O,k G A I,k I O B,k I A Q]),
  ([N D I M,P A D F,P D E I,P I L Q,P D G M,P M O Q,N B D I,P Q S T,P M R S,P F I M],[k A A I,k A A O,k A A Q,k K F G,k D F A,k I T I,k E J S,k I A M,k I B A,k I K J,k D O L,k D F S,k G F M]), ([N B G J,N D F I,P L O R,P M O Q,P I M O,P D E I,P I L Q,P D G M,N B D I,P M R S,P F I M,P B G I],[k A A A,k A A G,k A A K,k A A L,k A A O,k K F G,k K G R,k F L M,k I R I,k A F Q,k A A J,k B S O,k D I K,k E E F,k D E G,k F Q O,k K K S,k I B B,k E J R,k E J S,k I S S,k I T L,k D D L,k G Q Q,k E E R]),
  ([P B D F,P D F Q,P D G J,P L O R,P Q S T,P F L Q],[k A A K,k K F G,k K G R,k E Q L,k A A J,k E E R,k I T L,k G Q Q]), ([P B D L,P G J M,N B D I,P J K M],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K K J,k K K Q,k J D O,k A E S,k A A J,k E D A,k E D L,k D I I,k D T D,k J A T,k B O J,k E D S,k B L I,k A F Q,k E S O,k D K M,k E E D,k B G L,k D E G,k I L B,k D T K,k A M R,k G M D,k D B O,k F L M,k I R I,k K K R,k E E F,k K K T,k G F T,k I B B,k K L A,k A F J,k D D L,k E T A,k I O R]),
  ([P F I M,N B D F,P D G M,N B D I,P I L Q,P J K M],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A Q,k J O K,k K F G,k K I T,k J D O,k E D L,k B G Q,k D I I,k D T D,k B O J,k E D S,k B L I,k B G O,k E E D,k B G L,k B J B,k D T K,k B E F,k F E I,k F I S,k B E E,k D D L,k D B F,k I O R,k F A T,k F E R,k I J K,k G E I,k D B O,k K K T]), ([N E F I,N A D I,N F I M,P I L Q,P Q S T,P E G I,P E J M,P D I M,P J K M,P G J M],[k A A A,k A A I,k A A O,k A A Q,k J O K,k K G R,k D L O,k I I O,k I I L,k D L L,k J D O,k D F S,k B O J,k F Q S,k E E D,k B S F,k I I B,k G G J,k E G Q,k G J R]),
  ([P D I M,N E I M,P I L Q,P Q S T,N B D I,P G J M,N E L M,N F I M,P J K M],[k A A A,k A A I,k A A M,k A A O,k A A Q,k J O K,k K G R,k K I T,k K L B,k J D O,k D O S,k D Q M,k D M O,k D Q R,k D T D,k J A T,k B O J,k E D S,k B L F,k B O R,k D Q D,k D S G,k E E D,k E K K,k K L E,k K K K,k B B E,k D G M,k D K S,k B B D,k F Q T,k F R A,k B S K,k B T T,k G G B,k G G F,k I J F,k I I E,k G J L,k E G Q]), ([N F G J,N D L M,P G J M,P B G I,P D E I,P I L Q,P F J M,N B F J,N B D I,P F G I],[k A A A,k A A I,k A A M,k A A O,k A A Q,k B B E,k B I O,k D G M,k D K S,k D R B,k D K Q,k B B D,k J D O,k G D D,k J E G,k B L I,k B S K,k E D S,k D F O,k A B M,k F Q T,k I J F,k E K K,k E G T,k E J F,k A G T,k F Q B,k D F S,k G O M]),
  ([P D E I,N F I M,P J K M,P G J M,P I L Q,P D F I,N B D I,P Q S T],[k A A A,k A A E,k A A I,k A A M,k A A O,k A A Q,k K I T,k D E R,k J D O,k D R T,k E D L,k D I I,k D Q R,k J A T,k A K K,k E D S,k B L F,k D Q D,k D S G,k F B S,k F D F,k K L F,k A O D,k G F O,k G F R,k K L G,k G O O,k I O L,k K K K,k E J L,k I I L,k I I O,k D F S,k B S F,k F Q D]), ([N B D F,P I L Q,P Q S T,P J K M,P G J M,N B D I],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k J O K,k K I T,k J D O,k E D L,k D I I,k D Q R,k D T D,k J A T,k B O J,k E D S,k B L I,k J B B,k A F Q,k B O R,k D K M,k E E D,k B I S,k D E G,k A M R,k K L D,k D D O,k K L I,k D B O,k G D A,k I J S,k D G M,k F D F,k I O I,k I O L,k G E D,k I A I,k B S O,k E J K,k F Q L]),
  ([P I L Q,P Q S T,N B D I,P G J M,P J K M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k J O K,k K G R,k K I T,k K L B,k K L J,k D E R,k J D O,k E D L,k D I I,k D T D,k J A T,k A A T,k A E I,k A F F,k A F K,k B O J,k E D S,k B L I,k A F Q,k D K M,k A A S,k A B L,k I A A,k E E D,k B G L,k D E G,k D T K,k A M R,k G M D,k G M J,k K L A,k E L I,k I B B,k I I J,k K K S,k D B O]), ([N D I M,N A F L,P B G M,P M O Q,P D E I,P F Q S,P Q S T,N D F L,N J O Q,N D F I,P B G I,N B D I,P E G M,P G J M],[k A A I,k A A K,k A A O,k A A Q,k J R K,k A L O,k D E T,k G F M,k G F T,k B Q L,k B L F,k D F S,k A J A,k B S O,k D I K,k G O I,k I J I,k F Q O,k J I I,k D B L,k F T O,k E J S,k D I O,k G A I,k I O B,k I A Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P F I M,P B G L,P L O R,P Q S T,P M O Q,P I M O,P B G M,N J O Q,P B G I,N B D I,P E G M,P G J M,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K F G,k K G R,k F E I,k I R I,k J I B,k B F S,k E M Q,k F F B,k F J B,k I T M,k B J D,k B F R,k I I J,k D B O,k K L L,k I B B,k E F B,k E J R,k G E I,k F Q O,k B S O]), ([P F G J,P A B G,P B G M,N A D L,P M O Q,N F I M,P G J M,P E G M,N E I M,N B D L],[k A A E,k A A I,k A A K,k A A O,k A A Q,k K F G,k E I O,k A S M,k I J L,k D O S,k E D L,k I Q A,k A I T,k D B E,k B J T,k A D D,k B J B,k E I R,k F T I,k A B T,k F T B,k A I L,k G G I,k D I F,k D F S,k F A T,k I I L,k G A Q,k F T E]),
  ([N B G J,N A D L,P E G M,P M O Q,P F G M,N B D I,P F G I,N E I M,P B G M,N F I M,P G J M,N B D L,P L Q R,N O Q S,N J O Q,N B L M],[k A A G,k A A I,k A A O,k A A Q,k J O K,k A J D,k B S O,k D I K,k D J A,k A D E,k A D F,k K L O,k J I I,k B L I,k E J A,k D G M,k D K S,k D S O,k A G K,k G G E,k G D D,k I J E,k F T A,k A B S,k B R T,k G J Q,k I M T]), ([N F G J,N A D L,P F G M,P M O Q,P B E I,P L Q R,N O Q S,N J O Q,N B D I,P F G I,N B L M],[k A A G,k A A I,k A A O,k A A Q,k J O K,k B B J,k D A J,k D K S,k D R A,k D R B,k D J A,k G A G,k G D D,k K L B,k J I I,k B L I,k E J A,k D S O,k I J E,k A G K,k F T A,k B R T,k G A B,k I M T,k G J Q]),
  ([P D L Q,P D E I,P M O Q,P E G M,P I M O,P G J M,P D F I,N B D L,N F I M,P F G M,P L Q R,N J O Q,N B D I,P F G I,P B G M,P Q S T,P L Q S],[k A A G,k A A I,k A A O,k A A Q,k K G R,k F B S,k F O R,k E L A,k I I G,k B L F,k B L G,k E G Q,k G K B,k K L Q,k G G G,k G G K,k K L R,k I J L,k I O L,k K D B,k F T B,k A I A,k A Q R,k D A D,k A G Q,k G A D,k G E L,k G J S,k A R L,k D M J]), ([P D E I,P B G M,P M O Q,P G J M,N F I M,N J O Q,N J Q R,N B D L,P F G M,P E G M,P I M O,P D F I,P L Q R,N B D I,P F G I,P Q S T,P L Q S],[k A A I,k A A K,k A A O,k A A Q,k F B S,k F O R,k K L S,k B L F,k B I K,k I D R,k G F M,k G F Q,k G F T,k G G A,k D F S,k D G M,k B S O,k D I K,k G O M,k I I L,k I J L,k I O L,k J I I,k D B L,k D B E,k D I O,k E J D,k I O B,k G A I,k I D I]),
  ([P Q S T,P G J M,N B D I,P J K M],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J R K,k K F G,k K K J,k K L B,k K L K,k J D O,k E B Q,k E D L,k B Q L,k D I I,k D Q R,k D T D,k D T G,k D T I,k J B E,k E D S,k J B F,k B L I,k J B B,k A F Q,k B O R,k J I J,k J B G,k B J B,k B G L,k D E G,k D I R,k D O L,k D R K,k D T K,k A J E,k K L M,k G M D,k K L T,k D B O,k G D A,k I J S,k D G M,k B A F,k E L R,k F D F,k I O L,k B A I,k G E D,k F T K,k G D T,k B S O,k A I M,k F Q L,k G A K,k D I F,k E J J,k I A J]), ([P G J M,P J K M,N B D I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K K J,k K M A,k J D O,k E D L,k D I I,k J A T,k E E F,k E D S,k B L I,k A F Q,k D K M,k B G L,k D E G,k D T K,k A M R,k F G Q,k F K A,k F L M,k J F J,k F F S,k D O L,k D R K,k G F M,k G F Q,k D F S,k D G M,k I I L,k I J L,k I O L,k D B E,k F A G]),
  ([P F G J,N G J M,P M R S,P I J M,P I K M,P G K M,P M O Q,P D I L,P D G J,P L O R],[k A A I,k A A K,k A A L,k A A Q,k K F G,k J S F,k B Q J,k E A L,k I Q A,k E A M,k F L F,k F O I,k B D S,k B M O,k E E F,k B D R,k F I L,k I A T,k D B E,k K L A,k F A F,k D D L,k B T S,k E J L,k F E G,k F E M,k A D I,k K I Q,k J F M,k B T A,k D O F,k F B K]), ([P J K M,N B D I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K K J,k K M B,k B K K,k D E R,k J D O,k E D L,k B G Q,k D I I,k D M O,k D Q R,k D T D,k B J I,k B K J,k B O J,k D S J,k E B A,k E D S,k B L I,k B G O,k A F Q,k E E D,k J S F,k F J Q,k F O I,k B J B,k D E G,k A O J,k D B O,k E E F,k K M D,k F G O,k D K S,k D R F,k G D D,k J F M,k J I D,k E K M,k F D D,k A T Q,k I L J,k I J G,k D F S,k B R T,k F Q S]),
  ([P E F G,P F M R,P G M R,P D E L,P J M R,P Q S T,P F G J,P E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k J O K,k K F G,k A Q L,k B A M,k A A J,k E B Q,k F A B,k I K S,k F I Q,k D B J,k B A G,k F D J,k F D L,k D T D,k J E B,k F I J,k B I R,k E A T,k J E Q,k J S K,k I M F,k F B M]), ([N L O R,N E I J,N I L Q,P Q S T,N B D I],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K G R,k D E S,k K M E,k D B B,k D O R,k D T D,k J E B,k D B O,k B O S,k E B Q,k E D A,k B Q L,k J J B,k B I O,k D K D,k D M S,k D R A,k E A A,k B I R,k A K K,k E A F,k B I M,k A M K,k A S D,k J I R,k E A T,k D S R,k E A O,k E B K,k J E D,k K M F,k D A G,k D E L,k D G D,k K E B,k A E B,k G T O,k I D Q,k J E Q,k E G F,k E L A,k E M A,k G E M,k F T A,k I M S,k B S D]),
  ([N E G M,P L S T,P J M R,N E F G,P B G J,N E I J,P G M R,P E G J,P L O R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K F G,k K G R,k B K G,k D B E,k D B M,k D B O,k A A J,k B O T,k E D A,k I K J,k G T A,k F O E,k E G F,k E K S,k B J D,k G E O,k G L L,k B S D,k F F A,k F T A,k I K B,k I Q K,k D G D,k G I R,k F S T,k J E K,k F D B,k D F L,k D F M,k I R Q,k F A K]), ([P E F I,N A D L,P J M R,P B G J,N E I J,P B E L,P L S T,P E I L,P G M R,N E F G,N B D L,P F I L],[k A A K,k A A M,k K F G,k F T E,k G E L,k D B E,k D B O,k A A J,k B T R,k B R S,k F T A,k D G D,k G I R,k J E K,k F D B,k F A K,k I R Q]),
  ([N B D F,N D F I,P B G J,P L O R],[k A A A,k A A B,k A A K,k A A L,k A A M,k K F G,k D D L,k B K G,k A A J,k E D A,k F L E,k I Q K,k B J D,k F F A,k G E I]), ([P B D F,P D F S,P D E O,P E O Q,P L Q R,N B D L],[k A A L,k A A M,k K G R,k A F K,k E E E,k E F F,k G T T,k J A R])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N B D L,P L Q R,P Q S T,P L O R,N E I J,N J K M,P L S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K F G,k K G R,k D B O,k A A J,k B I O,k D I J,k D K D,k D M S,k D R A,k E A A,k B Q L,k B I M,k G I I,k G I O,k G R Q,k A S D,k I K J,k I Q A,k J I T,k J I R,k E K S,k I F T,k A K K,k E A Q,k D S R,k E B K,k F D J,k K M F,k G I T,k K M I,k K M J,k I O E,k A R E,k K M L,k D L T,k K M K,k G E T,k F E B,k K E J,k D L F,k J E K]), ([P L Q S,P D E I,N B D I,P Q S T,P L O R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K F G,k K G R,k K M E,k B Q I,k F B M,k D E R,k A A J,k B O T,k E D A,k B Q L,k B I O,k D I J,k D M S,k D R A,k E A A,k B Q G,k A K K,k G I L,k J I R,k F D J,k F D L,k E A O,k E B K,k I K S,k K M I,k I M S,k K M M,k E G F,k E G G,k E G L,k G T O,k I G I,k D E L,k I M K,k J E K,k I D D]),
  ([N L Q S,N I L Q,P I J R],[k A A A,k A A G,k A A O,k J O K,k J E Q,k B Q E,k E A T,k J E E,k B I R]), ([N I L Q,P Q S T,N B D I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K F G,k K G R,k K M E,k B K G,k E B Q,k B Q L,k J J B,k B I O,k D I J,k D K D,k D M S,k D R A,k E A A,k J D S,k E A F,k B I M,k A M K,k A S F,k J I R,k B J D,k D S R,k E A O,k E B K,k G E D,k K M F,k K E B,k K M Q,k F D L,k I L O,k D B O,k K M G,k K M O]),
  ([P L O R,P Q S T,N B D I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K F G,k K G R,k K M E,k K M R,k B K G,k A A J,k E B L,k E D A,k B Q L,k B I O,k D I J,k D K D,k D M S,k D R A,k E A A,k E A D,k F O E,k A S F,k I K J,k I Q A,k J I R,k B J D,k B D S,k D S R,k E A O,k E B K,k G E D,k B D R,k F D J,k K M F,k I L B,k D B E,k D B O,k F A F,k I A M,k K L A,k G E I,k K M K,k F F A,k F E B,k I K B,k D F M,k D L F,k E G S,k G J K,k E G O,k E G Q,k I F J,k I I F,k G D J,k G T J,k B S D,k D L I,k I L T,k J G G,k I G O]), ([P Q S T,N B D I],[k A A A,k A A D,k A A I,k A A L,k A A O,k J O K,k J R K,k K G R,k K M E,k K M R,k K M S,k B Q L,k B I O,k D I J,k D K D,k D M S,k D R A,k E A A,k D T D,k J E B,k B I M,k A I R,k A M K,k B A M,k J I R,k B I R,k G J T,k F I J,k E A O,k E B K,k E A T,k E G Q,k J E D,k K E B,k D E L,k I G T]),
  ([N I J M,N B D I],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k K F G,k K G R,k D E L,k K M E,k K M T,k E B Q,k E D A,k G L J,k G L O,k D M S,k D R A,k E E F,k G T O,k I K J,k I Q A,k F D G,k F E S,k E G F,k E K Q,k I K S,k I L B,k I Q K,k D G D,k D L F,k F T A,k G E L,k B R S]), ([P D L O,P E F I,P E I L,P B E I,N E F G,P F I L,P O Q S],[k A A I,k A A M,k K G R,k E B Q,k E G F,k E K Q,k G E L,k F T A,k B R S]),
  ([P E F I,N B D I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k J R K,k K F G,k K G R,k K M E,k K M T,k K O A,k B K G,k E B Q,k E D A,k E E E,k B I O,k D A R,k D I J,k D M S,k D R A,k E A A,k E E F,k G I L,k I K J,k I Q A,k J I T,k F O B,k E A Q,k B J D,k J E K,k G E D,k B M F,k E K L,k F I T,k I G G,k F D G,k B M E,k G B I,k I K S,k I L B,k A D L,k D B E,k D B O,k F A G,k F A L,k F B T,k J F E,k G I R,k E B K,k K O B,k G I O,k G T G,k E G L,k B T F,k J G A,k I R T]), ([N B D I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J R K,k K F G,k K G R,k K M E,k K M T,k K O A,k K O D,k B K G,k J D M,k E B Q,k E D A,k E E E,k B I O,k D I J,k D M S,k E A A,k E E F,k B O D,k G I L,k I J T,k I K J,k J I T,k F O B,k E D Q,k E A Q,k B J D,k J E D,k J E K,k G E D,k F E J,k I F O,k I T B,k F D G,k K M K,k I L B,k E E S,k E F F,k D B O,k I A B,k F B O,k J A R,k J E F]),
  ([P J M R,P O Q S,N E F I,N F L O,N I L R,P I J M,N I L S],[k A A A,k A A M,k A A O,k J O K,k K F G,k K G R,k K O E,k J F E,k J E K,k E E D,k E G A,k J E M,k D I J,k D K D,k D M S,k G Q Q,k I J T,k A L Q,k I T B,k G I J,k E E S]), ([N J K M,N J M R],[k A A L,k A A O,k J R K,k B I O,k E A A,k E A Q,k J I T]),
  ([P O Q S,P I J M,N E F I,N I L R,N I L S,P A F L],[k A A A,k A A E,k A A I,k A A M,k A A Q,k K G R,k K O E,k E B Q,k E D L,k E M L,k K O F,k K O G,k J D O,k E D S,k E O J,k J F J,k G B G,k D K L]), ([P E G J,P D F L,N I L Q,N D F I,P J K M,N F L Q,N E F I,P G J M,N D L O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k A L K,k I I L,k B K K,k A S F,k J D O,k G T A,k A G E,k E F Q,k E F R,k F T L,k G D R,k E D S,k A E O,k K O I,k I R I,k D E G,k E E F,k J E G,k B I R,k D I K,k E A T,k K D O]),
  ([N E G J,N D F I,P E J M,P M O Q,N F L Q],[k A A A,k A A K,k A A O,k A A Q,k A S S,k D M T,k A S R,k J E G,k D B S,k I R I,k G M A]), ([N D F I,P J K M,N I L Q,P D E L,N F L Q,N E F I,P G J M,N D L O],[k A A A,k A A E,k A A I,k A A M,k A A Q,k B K K,k J D O,k E D L,k E D S,k I R J,k J D T,k D Q D,k K O K,k I I Q,k K O J,k A K E])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N I O Q,P I K R,N O Q S],[k A A A,k A A M,k A A O,k J F A,k J E J,k E A G]), ([P J K M,N O Q S,N E F I,N I L Q,P D E L,P A B L,P A F L,P B D L,P I J M],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k D L M,k B K J,k E B R,k J D O,k E E F,k E D L,k A B G,k A E Q,k E G F,k B O J,k D S J,k E B A,k E D S,k E G E,k A B Q,k E E D,k J S F,k E M K,k J D T,k I O R,k D K M,k D L G,k K M Q,k E G I,k E J B,k E M R,k K O L,k A F D,k E E K,k G Q G,k D L J,k K O M,k G K O,k D L R,k I J T,k B M A,k D F S,k E L Q,k A R L,k D M J,k I D L,k A M D,k G F G,k D D R,k D O L,k B B D,k I R F,k B B R]),
  ([P I J M,P A F L,N E F I,N I L Q,N I L S,P D E L,P A B L,P B D L,N I L R],[k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k K F G,k K G R,k K O E,k K O I,k A A J,k E B Q,k E E E,k E B S,k A E R,k F Q Q,k E E F,k K O O,k E G F,k E G K,k D M S,k E A A,k K O G,k G T A,k I J T,k J I R,k J E D,k J E F,k J E K,k D B M,k E B K,k E M O,k A Q J,k B Q F,k I K B,k I D D,k B Q G,k I M K,k E L K,k I T D]), ([P E I L,N E F I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k K F G,k K G R,k K O E,k J D M,k A A J,k B O M,k E B L,k E B Q,k E D A,k A B G,k A E Q,k B O F,k E F M,k A B Q,k A I F,k G D S,k E D R,k A I E,k A K L,k E L M,k A D G,k A G B,k E F O,k E F R,k F T L,k E G F,k K O Q,k B K I,k B K K,k D L F,k D K J,k D I J,k D M S,k I Q K,k G I I,k G T A,k E M L,k E M O,k A K S,k D B M,k J I R,k I M R,k E B K]),
  ([N I L Q,N E F I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k K O R,k E B Q,k E D A,k E D L,k I K J,k I L F,k I K M,k B L I,k D M S,k D O A,k D D E,k D B S,k B K K,k J D O,k J G F,k E D S,k E G D,k J D T,k D Q D,k G O E,k A G E,k A O L,k E F R,k F S O,k F T L,k K O Q]), ([N J M R,P J M O,N E G J,N E F J],[k A A A,k A A I,k A A M,k K O G,k D O F,k D M E,k J D O,k K I E,k E D S]),
  ([N E F I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k K O R,k K O S,k B K G,k D L L,k D B F,k B O M,k E D A,k E D L,k A E Q,k I I K,k I K J,k E F O,k B D E,k B D S,k I K M,k B L I,k A G O,k A R E,k D B K,k D M S,k G R Q,k D B S,k G O A,k G R F,k B K K,k J D O,k D E G,k G O E,k D M J,k D O M,k B O I,k E D S,k D Q D,k B J L,k E E D,k F O I,k K O T,k E E F,k J F M,k F L L,k E M J,k J T L,k J I D,k F R B,k D K R,k B J E,k D K B,k F K M,k B G R]), ([P J M R,P I L Q,P M R S,P M O Q,N E F K,P G J Q,P D E J,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k K F G,k K G R,k K O E,k K Q A,k E O D,k J F M,k B K G,k J E D,k D B I,k A A J,k E D A,k B M S,k E D L,k E F O,k F A F,k F O E,k F O I,k B L I,k F O A,k I Q A,k I Q E,k B J D,k E E F,k G O A,k D K S,k B M G,k D M J,k B L R,k J T J,k D F O,k D M B,k J T L]),
  ([P I L Q,N E G J],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k D B K,k B O M,k D S L,k A S S,k D M S,k E D L,k A E R,k E F O,k A S R,k B K K,k J D O,k B L I,k G R F,k G R G,k G R Q,k D B S,k B F K,k B O I,k E D S,k D O M,k A T M,k B T K,k D E G,k G O E,k G R I,k E E D,k B J L,k D D E,k A B A,k D Q D,k D Q E,k A K L,k E I M,k I J G,k D B I,k K Q B,k D I L,k K O T,k J A T,k G L D,k E F G]), ([N E F M,N E J K,P M O Q,N D L Q,N I L Q],[k A A K,k A A Q,k K G R,k K O E,k K Q A,k K D S,k D B S,k D M J,k A E R,k D K M,k D Q D,k I D L,k I Q S,k A J R,k A K R,k E E K,k I D I,k G F I,k D G J,k B S F,k A G R,k E G R]),
  ([P F I L,P D G I,P M O Q,N I L Q,N D L Q,P B E F,N B L M,P G J M,N D L M,N E J K,N F G K],[k A A K,k A A O,k A A Q,k K G R,k K O E,k K Q A,k K Q E,k A B G,k A E R,k G I E,k A J R,k D R T,k E E K,k E F T,k E I R,k D D J,k G O O,k D K S,k G I B,k D R K,k I D O,k J B G,k G F K,k E F G]), ([N E G J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K G R,k K O E,k K Q D,k E B D,k A S S,k D M S,k D M T,k E D L,k A B G,k A E Q,k A S R,k B K K,k J D O,k J E E,k J E G,k B L I,k A B E,k A B Q,k D B S,k B J S,k E D S,k E F T,k J S F,k E I R,k E L O,k J D T,k A O E,k A J G,k A T L,k D K M,k D Q D,k D S G,k D D D,k A K R,k G O E,k F D K,k A D T,k E F R,k F T R,k E K T,k J F D,k E O A,k I D I,k K Q E,k D O K,k D S O,k J B J,k I L K,k I M T,k G M M,k I S J,k I S K,k D B I,k G O K,k D F O,k K Q F,k I O L,k D K S,k G I B,k D R K,k I D O,k J B G,k G F K,k E F G]),
  ([N F I L,P M O Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k K Q G,k B D O,k E B D,k I Q A,k A B G,k A E Q,k A E R,k I K J,k D S B,k I Q B,k D G M,k D R B,k D R D,k A B Q,k A K M,k E G A,k J G F,k A E D,k A K L,k G S J,k E G D,k E F O,k E F R,k D B L,k D B M,k A O K,k D R R,k J F D,k A Q J,k E L T,k D R J,k I L M,k I O B,k D R K,k I D I,k G F D]), ([N F G J,N D L Q,P M O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k K F G,k K G R,k K O E,k K Q G,k E B Q,k B B E,k D G M,k D R B,k A B G,k A E Q,k A E R,k I K J,k A Q F,k A B Q,k A K M,k I D A,k G T A,k A E D,k A K L,k J E E,k D B L,k D B M,k E F R,k E L T,k J F D,k I L M,k D R J,k D R K,k I O B,k G F D,k I D I]),
  ([N D E M,P B G M,N A D E,P G J M],[k A A K,k A A O,k G A I,k G F F,k B S O]), ([N D L Q,P M O Q],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J O K,k K F G,k K G R,k K O E,k K Q A,k K Q G,k K Q I,k K Q J,k B O G,k E B Q,k B Q J,k E D L,k A E R,k I K J,k B B M,k D T T,k A Q F,k E B B,k I D T,k A J R,k A K M,k I D A,k B B K,k B K K,k G T A,k E E K,k A K L,k I D G,k K D S,k J S F,k A E O,k D B L,k E F R,k E F S,k I K S,k B F D,k D K M,k D E G,k D B E,k A M R,k I D M,k E J D,k G O T,k G Q A,k I D O,k D R T,k D S A,k D I R,k E F T,k J F J,k K Q K,k E D K,k I D I,k J G Q,k I O A,k I O B,k E A T,k E B G,k J F D,k D I K,k D M A,k G F J,k G O R,k I D L,k D D T,k D M J,k I T A,k I B S])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P M O Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k K F G,k K G R,k K O E,k K Q A,k K Q G,k K Q I,k K Q L,k B O G,k B Q J,k E D L,k A E Q,k A E R,k F I Q,k I K J,k D T T,k E B B,k A J R,k A I F,k A K M,k B K K,k E E K,k A I E,k E S M,k A K L,k A G B,k E F O,k E G E,k E G G,k E G I,k J D T,k J S F,k J E E,k K M Q,k D S G,k D R B,k B D K,k I J O,k B D J,k D B E,k D D T,k G Q A,k G Q I,k D M A]), ([],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k J O K,k K F G,k K G R,k K O E,k K Q A,k K Q G,k K Q M,k J D M,k A A J,k B O M,k E B Q,k E D A,k E E E,k A E Q,k A E R,k I K J,k E B T,k E D S,k B O F,k A J R,k A I F,k A K M,k J D O,k E D R,k A I E,k A K L,k D I J,k D R A,k K O G,k A G B,k E F O,k E F R,k G I I,k B B M,k I Q A,k E G F,k E G K,k B B K,k E E K,k A K S,k G T A,k G T G,k G T K,k G I J,k I K S,k D B M,k D D K,k D B E,k G S S,k D L T,k G T L,k D D S,k B D G,k I S R,k J E F,k J F E,k A Q J,k E B K,k I B R,k I B T,k I R T,k I M B,k J G A,k I G F,k E G L])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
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
  have he11 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p10.1⟩
  have he12 : EvalCl fn [P M O R] := ⟨P M O R, List.Mem.head _, p10.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1.main
