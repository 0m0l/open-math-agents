import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (1573 original clauses, 225
learned clauses, 7947 unit-propagation hints, max 80 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [N Q R S], [P K M O], [N G L O,N B D F], [N G L O], [N F G L]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m3F A B D J, .m1F A B E J, .m1T A B E J, .m3F A B E J, .m3F A B E M, .m3F A B E O,
  .m1F A B F J, .m2F A B J M, .m3F A B J M, .m1F A B M O, .m3F A B M Q, .m1T A D E F, .m3T A D E F, .m2F A D E J,
  .m3F A D E J, .m3F A D E M, .m1T A D F G, .m2F A D F M, .m1F A E F J, .m3F A E F K, .m3F A E J Q, .m3F A F J M,
  .m3F A F J O, .m2F A F M O, .m3F A J K M, .m3F A J M O, .m3F A J M Q, .m3F A J O Q, .m3F A M O Q, .m1F B D E F
]
private def sp1 : List (OrigSpec) := [
  .m2T B D E F, .m3F B D E F, .m1F B D E J, .m2F B D E J, .m3F B D E J, .m2F B D E M, .m3F B D E M, .m1T B D F G,
  .m3F B D F G, .m3T B D F G, .m2F B D F I, .m3F B D F I, .m1F B D F J, .m1F B D F M, .m3T B D G K, .m1F B D J O,
  .m1F B D K M, .m2T B E F G, .m3T B E F G, .m1F B E F I, .m1F B E F J, .m3F B E F K, .m1F B E F O, .m3F B E F O,
  .m2T B E J M, .m3F B E J M, .m3T B E J M, .m3F B E J Q, .m1F B F J M, .m2F B F J M, .m3F B F J M, .m1F B J K M
]
private def sp2 : List (OrigSpec) := [
  .m3F B J K M, .m3F B J K O, .m3F B J K Q, .m1F B J M O, .m3F B J M O, .m3F B J M Q, .m3F B J O Q, .m3F B M O Q,
  .m3F B M O R, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I, .m1F D E F J, .m1T D E F J, .m1F D E F K,
  .m1T D E F K, .m2F D E F K, .m1T D E F M, .m1T D E F Q, .m1F D E G J, .m3F D E G K, .m2T D E G L, .m3F D E G O,
  .m2T D E I L, .m1F D E J M, .m3F D E J M, .m1F D E J O, .m2F D E J O, .m3F D E J O, .m3F D E J Q, .m2T D E K L
]
private def sp3 : List (OrigSpec) := [
  .m1F D E K M, .m1F D F G I, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m2F D F G J, .m3T D F G K, .m1T D F I K,
  .m3F D F I K, .m3T D F I K, .m2F D F I M, .m3F D F I M, .m3T D F I R, .m1F D F J M, .m2F D F J M, .m3F D F J M,
  .m3F D F J Q, .m2T D F K L, .m1F D F K M, .m2F D F K M, .m3F D F K M, .m2F D F K O, .m3F D F K O, .m3T D F K O,
  .m1F D F L M, .m3F D F L M, .m2T D F M O, .m2T D G I L, .m3T D G I L, .m1T D G I O, .m3T D I J K, .m2T D J K L
]
private def sp4 : List (OrigSpec) := [
  .m3T D J K L, .m1F D J K M, .m1F D J K O, .m3F D J K O, .m3F D J L M, .m3F D J M O, .m3T D J M O, .m1T E F G I,
  .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m1T E F G K, .m2F E F G K, .m3T E F G K, .m2F E F G M,
  .m1T E F I K, .m2F E F I K, .m3T E F I K, .m1T E F I M, .m2F E F I M, .m2T E F J K, .m2F E F J M, .m3F E F J M,
  .m2F E F J O, .m2F E F J Q, .m3F E F J R, .m2F E F J S, .m3F E F J S, .m2T E F K L, .m1F E F K M, .m2F E F K M
]
private def sp5 : List (OrigSpec) := [
  .m3F E F K M, .m1F E F K O, .m2F E F K O, .m2T E F K O, .m3F E F K O, .m1F E F K Q, .m2F E F K Q, .m3F E F K Q,
  .m3F E F L M, .m2F E F M O, .m3F E F M O, .m2F E F M Q, .m2F E F Q R, .m2T E G I K, .m2T E G I L, .m2T E G K O,
  .m3T E G L Q, .m2T E I J K, .m2F E I K M, .m3F E I K M, .m1F E I K O, .m2F E I K O, .m2T E I K O, .m3F E I K O,
  .m3T E I K O, .m2F E I K Q, .m3F E I K Q, .m2F E I M Q, .m2T E J K L, .m3T E J K L, .m3F E J K M, .m1F E J K O
]
private def sp6 : List (OrigSpec) := [
  .m2T E J K O, .m3F E J K O, .m3F E J K Q, .m3F E J L O, .m1F E J M O, .m2F E J M O, .m3F E J M O, .m3F E J M S,
  .m2F E J O Q, .m3F E J O Q, .m3T E J Q S, .m3T E K M O, .m2F E K O Q, .m3F E K O Q, .m3F E K O R, .m1F E M O Q,
  .m3F E M O Q, .m3F E M O R, .m2F E O S T, .m3F E O S T, .m1F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K,
  .m1F F G I M, .m1T F G K L, .m2F F G K O, .m2F F G L O, .m3F F G L O, .m1F F G L Q, .m3T F I J K, .m1F F I J M
]
private def sp7 : List (OrigSpec) := [
  .m2F F I J M, .m3T F I K L, .m1F F I K M, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m2F F I K O, .m3F F I K O,
  .m2F F I K Q, .m2F F I K R, .m3F F I L O, .m2T F I L R, .m2F F I M O, .m2F F I O Q, .m3F F I O Q, .m2F F I O R,
  .m3T F I O R, .m2T F J K L, .m3T F J K L, .m3T F J K M, .m3T F J K S, .m1F F J M O, .m2F F J M O, .m3F F J M O,
  .m1F F J M Q, .m3F F J M Q, .m1T F J M S, .m3F F J O Q, .m2T F J Q R, .m3F F J Q S, .m1T F K M O, .m2T F K M O
]
private def sp8 : List (OrigSpec) := [
  .m1F F K M Q, .m2F F K M Q, .m3F F K M Q, .m3F F K M R, .m2F F K O Q, .m1F F K O R, .m2F F K O R, .m3F F K O R,
  .m3T F K O S, .m2T F K R S, .m3F F M O Q, .m2F F M O S, .m3F F M O S, .m3T F M O S, .m2T G I J K, .m3T G I J K,
  .m1F G I J R, .m2T G I K L, .m1T G I K M, .m3T G I K M, .m1T G I K O, .m3T G I K O, .m1T G I L R, .m2T G I L R,
  .m3T G I L R, .m3T G I M O, .m3T G I O R, .m2T G J K L, .m3T G J K L, .m1T G K L Q, .m2F G K L Q, .m3T G L M O
]
private def sp9 : List (OrigSpec) := [
  .m1T G L Q R, .m3T G L Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m1T I J K O, .m2T I J L R, .m3T I J M O,
  .m1T I J M R, .m2T I J O Q, .m2T I J Q R, .m2F I K L O, .m2F I K L R, .m2T I K M O, .m3T I K M O, .m3T I K O Q,
  .m2F I K O R, .m2T I K O R, .m3F I K O R, .m2T I K Q R, .m2T I K R S, .m3T I L Q R, .m3T I M O R, .m2F I M O S,
  .m2T I M Q R, .m2T I O Q R, .m2T J K M O, .m2F J K M Q, .m1F J K M R, .m1F J K M S, .m2F J K M S, .m1F J K M T
]
private def sp10 : List (OrigSpec) := [
  .m1F J K O Q, .m2F J K O Q, .m3F J K O Q, .m3F J K O R, .m2F J K Q S, .m2F J K Q T, .m1F J M O Q, .m2F J M O Q,
  .m3F J M O Q, .m3F J M O R, .m2F J M O S, .m3F J M O S, .m3F J M O T, .m2F J M Q R, .m3F J M Q R, .m2F J M Q S,
  .m3F J O R T, .m2F J O S T, .m1F J Q R S, .m3F J Q R T, .m2F J Q S T, .m3F J Q S T, .m2F K L M Q, .m2F K L R S,
  .m1T K M O Q, .m2F K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m2F K M O S
]
private def sp11 : List (OrigSpec) := [
  .m2T K M O S, .m3T K M O S, .m2T K M R S, .m3F K M R S, .m2F K O Q R, .m2T K O Q R, .m3F K O Q R, .m3T K O Q R,
  .m3T K O Q S, .m3T K O Q T, .m2T K O R S, .m2T K O R T, .m2F K Q R S, .m3F K Q R S, .m2F L M O Q, .m3T L M O Q,
  .m1T L M O R, .m2F L O Q R, .m2T L O Q R, .m3T L O Q R, .m2T L O R S, .m3T L O R S, .m2F L Q R S, .m3F L Q R S,
  .m2T M O Q R, .m2F M O R S, .m3F M O R S, .m2F M R S T, .m2F O Q R S, .m3F O Q R S, .m2F O Q R T, .m2F O Q S T
]
private def sp12 : List (OrigSpec) := [
  .m2T O Q S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D G L,
  .k5 A B D I L, .k5 A B D K L, .k5 A B E F G, .k5 A B E I L, .k5 A B E K L, .k5 A B F I L, .k5 A B G K L, .k5 A B J K L,
  .k5 A D E F G, .k5 A D E G L, .k5 A D E I L, .k5 A D E K L, .k5 A D F K L, .k5 A D G I L, .k5 A D G K L, .k5 A D G L R,
  .k5 A D J K L, .k5 A E F I K, .k5 A E F I L, .k5 A E F I O, .k5 A E F K L, .k5 A E I Q R, .k5 A E J K L, .k5 A F I K L
]
private def sp13 : List (OrigSpec) := [
  .k5 A F J K L, .k5 A G I K L, .k5 A G I O R, .k5 B D F I L, .k5 B D F J K, .k5 B D F K L, .k5 B D F K O, .k5 B D G I K,
  .k5 B D G I L, .k5 B D G K L, .k5 B D G L Q, .k5 B D G L R, .k5 B D I K L, .k5 B D I L Q, .k5 B D I L R, .k5 B D I O R,
  .k5 B D J K L, .k5 B E F G K, .k5 B E F I L, .k5 B E F I R, .k5 B E F K L, .k5 B E F L R, .k5 B E I K L, .k5 B E I L R,
  .k5 B E J K L, .k5 B F J K L, .k5 B F O R S, .k5 B G I K L, .k5 B G I L R, .k5 B J M O Q, .k5 B K M O R, .k5 B K M O S
]
private def sp14 : List (OrigSpec) := [
  .k5 B M O Q R, .k5 D E F G K, .k5 D E F G O, .k5 D E F I K, .k5 D E F I L, .k5 D E F I O, .k5 D E F I Q, .k5 D E F I R,
  .k5 D E F J K, .k5 D E F K L, .k5 D E F L R, .k5 D E F M O, .k5 D E F Q R, .k5 D E G I L, .k5 D E G K L, .k5 D E G L R,
  .k5 D E G O R, .k5 D E G Q R, .k5 D E I K L, .k5 D E I O R, .k5 D E J K L, .k5 D E J O Q, .k5 D E J Q R, .k5 D E K M O,
  .k5 D E K O R, .k5 D E K Q R, .k5 D E M O Q, .k5 D E M O R, .k5 D E M Q R, .k5 D F G K Q, .k5 D F I K L, .k5 D F I K O
]
private def sp15 : List (OrigSpec) := [
  .k5 D F I L R, .k5 D F I O Q, .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K L, .k5 D F K O Q, .k5 D F K O R,
  .k5 D F K O S, .k5 D F K Q R, .k5 D F K R S, .k5 D F K R T, .k5 D F L Q R, .k5 D F M O R, .k5 D G I K L, .k5 D G I L O,
  .k5 D G I L R, .k5 D G I M O, .k5 D G I O R, .k5 D G I R S, .k5 D G K Q R, .k5 D G K R S, .k5 D G L Q R, .k5 D G L R S,
  .k5 D G O Q R, .k5 D G O R T, .k5 D I J K L, .k5 D I K M O, .k5 D I K O R, .k5 D I O Q R, .k5 D J K R S, .k5 D J M Q R
]
private def sp16 : List (OrigSpec) := [
  .k5 D K M O Q, .k5 D K M O R, .k5 D K M Q R, .k5 D L M O R, .k5 D M O R T, .k5 E F I K L, .k5 E F I O R, .k5 E F J K L,
  .k5 E F K M O, .k5 E F K O R, .k5 E F L Q R, .k5 E F M O Q, .k5 E F M O R, .k5 E G I K L, .k5 E G I L R, .k5 E G I O R,
  .k5 E G K M O, .k5 E G K O R, .k5 E G L R S, .k5 E I J K L, .k5 E I K M O, .k5 E J M Q R, .k5 E J O Q R, .k5 E K M O Q,
  .k5 E K M O S, .k5 E K M Q R, .k5 E K O Q R, .k5 E L M O Q, .k5 E M O Q R, .k5 F I J K L, .k5 F I K M O, .k5 F I K O R
]
private def sp17 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S, .k5 F I L R T, .k5 F I M O Q, .k5 F I M O R, .k5 F I O Q R, .k5 F J K M O,
  .k5 F J K R S, .k5 F J M Q R, .k5 F J R S T, .k5 F K M O Q, .k5 F K M O S, .k5 F K O Q R, .k5 F K O R S, .k5 F K O R T,
  .k5 F K Q S T, .k5 F M O Q R, .k5 G I J K L, .k5 G I K M O, .k5 G I K O Q, .k5 G I K O R, .k5 G I K Q R, .k5 G I K R S,
  .k5 G I K R T, .k5 G I L O R, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L R S, .k5 G I L R T, .k5 G I L S T, .k5 G I M O Q
]
private def sp18 : List (OrigSpec) := [
  .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R, .k5 G I O Q R, .k5 G I O R S, .k5 G I Q S T, .k5 G I R S T, .k5 G J R S T,
  .k5 G K M O Q, .k5 G K M O R, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O R S, .k5 G K Q R T, .k5 G K Q S T, .k5 G L M Q R,
  .k5 G L Q R T, .k5 G L R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M Q,
  .k5 I J K O R, .k5 I J K Q R, .k5 I J L M O, .k5 I J M O Q, .k5 I J M O R, .k5 I J M Q R, .k5 I J M R S, .k5 I J O Q R
]
private def sp19 : List (OrigSpec) := [
  .k5 I J O Q T, .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M R S, .k5 I K O Q R,
  .k5 I K O R S, .k5 I K R S T, .k5 I L R S T, .k5 J M O Q R, .k5 J M Q R T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T,
  .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T, .k5 K O Q S T,
  .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k6 A B D E F J, .k6 A B D E G J, .k6 A B D E I J
]
private def sp20 : List (OrigSpec) := [
  .k6 A B D E J M, .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E K M, .k6 A B D E M O, .k6 A B D E M Q,
  .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E O S, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T,
  .k6 A B D F I J, .k6 A B D F I K, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J S, .k6 A B D G I J, .k6 A B D I J M, .k6 A B D J M Q,
  .k6 A B D J M S, .k6 A B D J O Q, .k6 A B D J O S, .k6 A B D M O S, .k6 A B E F J M, .k6 A B E F J T, .k6 A B E F M S, .k6 A B E I J M
]
private def sp21 : List (OrigSpec) := [
  .k6 A B E I K M, .k6 A B E J K M, .k6 A B E J Q R, .k6 A B E J Q S, .k6 A B E J Q T, .k6 A B E J S T, .k6 A B E M O Q, .k6 A B E M O S,
  .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M Q T, .k6 A B E M R S, .k6 A B E M S T, .k6 A B E O S T, .k6 A B E Q S T, .k6 A B J M O Q,
  .k6 A B J M O S, .k6 A B J M R S, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B M O Q R,
  .k6 A B M O Q S, .k6 A B M O Q T, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M Q S T, .k6 A B M R S T, .k6 A B O Q R S, .k6 A B Q R S T
]
private def sp22 : List (OrigSpec) := [
  .k6 A D E F I J, .k6 A D E F J M, .k6 A D E F J Q, .k6 A D E F J T, .k6 A D E F K M, .k6 A D E F K R, .k6 A D E F O Q, .k6 A D E G I J,
  .k6 A D E I J M, .k6 A D E I J Q, .k6 A D E I J T, .k6 A D E J K M, .k6 A D E J M Q, .k6 A D E J M T, .k6 A D E J O Q, .k6 A D E J O S,
  .k6 A D E J Q R, .k6 A D E J Q T, .k6 A D E J S T, .k6 A D E K O Q, .k6 A D E M Q S, .k6 A D E M Q T, .k6 A D E O S T, .k6 A D E Q R S,
  .k6 A D F I J M, .k6 A D F I J O, .k6 A D F I J Q, .k6 A D F I J S, .k6 A D F I O S, .k6 A D F J M O, .k6 A D F J O Q, .k6 A D F J O S
]
private def sp23 : List (OrigSpec) := [
  .k6 A D F J Q S, .k6 A D F M O Q, .k6 A D F M Q S, .k6 A D F M S T, .k6 A D F Q R S, .k6 A D G I J M, .k6 A D J M O Q, .k6 A D J O S T,
  .k6 A E F J O Q, .k6 A E F K M Q, .k6 A E F K O Q, .k6 A E F M O Q, .k6 A E F M O S, .k6 A E J K O Q, .k6 A E J M O Q, .k6 A E J M O S,
  .k6 A E J M R S, .k6 A E J Q R S, .k6 A E M O R S, .k6 A E O Q R S, .k6 A E Q R S T, .k6 A F G I J M, .k6 A F G I J O, .k6 A F G I K M,
  .k6 A F I J M S, .k6 A F J M O Q, .k6 A F J M O S, .k6 A F J M R S, .k6 A F J Q R S, .k6 A J M O Q S, .k6 A J M O Q T, .k6 A J M O R S
]
private def sp24 : List (OrigSpec) := [
  .k6 A J M O S T, .k6 A J M R S T, .k6 A J O Q R S, .k6 A J Q R S T, .k6 A M O Q R S, .k6 A M Q R S T, .k6 B D E F I J, .k6 B D E F J M,
  .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T, .k6 B D E F K M, .k6 B D E F K O, .k6 B D E F M O,
  .k6 B D E F M Q, .k6 B D E F O Q, .k6 B D E F O S, .k6 B D E G I J, .k6 B D E I K M, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J M O,
  .k6 B D E J M Q, .k6 B D E J M T, .k6 B D E J O Q, .k6 B D E J O R, .k6 B D E J O S, .k6 B D E J Q R, .k6 B D E J Q S, .k6 B D E J Q T
]
private def sp25 : List (OrigSpec) := [
  .k6 B D E J S T, .k6 B D E K O Q, .k6 B D E M O Q, .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D F G I M, .k6 B D F G L O, .k6 B D F I J M,
  .k6 B D F I J Q, .k6 B D F I J S, .k6 B D F I J T, .k6 B D F I K M, .k6 B D F I K O, .k6 B D F I R S, .k6 B D F J M O, .k6 B D F J M Q,
  .k6 B D F J M S, .k6 B D F J M T, .k6 B D F J O Q, .k6 B D F J O S, .k6 B D F J Q S, .k6 B D F J R S, .k6 B D F J S T, .k6 B D F K M Q,
  .k6 B D F K M S, .k6 B D F K M T, .k6 B D F K O Q, .k6 B D F M O Q, .k6 B D F M O S, .k6 B D F M Q S, .k6 B D F M Q T, .k6 B D F M R S
]
private def sp26 : List (OrigSpec) := [
  .k6 B D F M S T, .k6 B D F Q S T, .k6 B D G I J S, .k6 B D I O R S, .k6 B D J K O Q, .k6 B D J M O Q, .k6 B D M O R S, .k6 B D O Q R S,
  .k6 B E F G L O, .k6 B E F I J M, .k6 B E F I K O, .k6 B E F J O S, .k6 B E F K M Q, .k6 B E F K M S, .k6 B E F K O Q, .k6 B E F K Q S,
  .k6 B E F M O Q, .k6 B E F M O S, .k6 B E I K O Q, .k6 B E I K O S, .k6 B E J K O Q, .k6 B E J M O Q, .k6 B E J M O S, .k6 B E J M R S,
  .k6 B E J O Q S, .k6 B E J O R S, .k6 B E M O R S, .k6 B E M Q R S, .k6 B E M Q S T, .k6 B E O Q R S, .k6 B E Q R S T, .k6 B F I K O Q
]
private def sp27 : List (OrigSpec) := [
  .k6 B F I K O S, .k6 B F M O Q T, .k6 B F M O S T, .k6 B J K O Q S, .k6 B J K O R S, .k6 B J K R S T, .k6 B J M O Q S, .k6 B J M O Q T,
  .k6 B J M O R S, .k6 B J M O S T, .k6 B J M R S T, .k6 B J O Q R S, .k6 B J O Q S T, .k6 B J Q R S T, .k6 B M O Q R S, .k6 B M Q R S T,
  .k6 D E J M O S, .k6 D F G I J M, .k6 D F G I J O, .k6 D G L O R S, .k6 D G L O R T, .k6 D J M O R S, .k6 D J M Q R S, .k6 D M O Q R S,
  .k6 E F G I J M, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K O Q, .k6 E F I K O S, .k6 E F K M R S, .k6 E F K M S T, .k6 E F K O R S
]
private def sp28 : List (OrigSpec) := [
  .k6 E F K O S T, .k6 E F K R S T, .k6 E F M O Q S, .k6 E F M O Q T, .k6 E F M O R S, .k6 E F M O S T, .k6 E F M Q R S, .k6 E F M Q S T,
  .k6 E F O Q R S, .k6 E F Q R S T, .k6 E I K Q R S, .k6 E I O R S T, .k6 E J K O Q S, .k6 E J K O R S, .k6 E J K Q R S, .k6 E J K R S T,
  .k6 E J M O Q R, .k6 E J M O Q S, .k6 E J M O Q T, .k6 E J M O R S, .k6 E J M O S T, .k6 E J M R S T, .k6 E J O Q R S, .k6 E J O Q S T,
  .k6 E J O R S T, .k6 E J Q R S T, .k6 E K Q R S T, .k6 E M O Q R S, .k6 E M Q R S T, .k6 F G I J M O, .k6 F G I J M Q, .k6 F G I J O Q
]
private def sp29 : List (OrigSpec) := [
  .k6 F G I K M Q, .k6 F G I K O Q, .k6 F G K O S T, .k6 F G L O R S, .k6 F I K R S T, .k6 F I M O Q T, .k6 F J Q R S T, .k6 F K O Q R S,
  .k6 F M O Q S T, .k6 F M Q R S T, .k6 J K O Q R S, .k6 J K O Q S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J M O Q R S, .k6 J M O Q S T,
  .k6 J M O R S T, .k6 J M Q R S T, .k6 J O Q R S T, .k6 K O Q R S T, .j44 A G B F D E, .j44 A G E F B D, .j44 A I B F D E, .j44 A I E F B D,
  .j44 A I E F D G, .j44 A J B D G I, .j44 A J B E F I, .j44 A J B E G I, .j35 A J B B D E, .j35 A J B B D F, .j35 A J B D E F, .j35 A J B D E G
]
private def sp30 : List (OrigSpec) := [
  .j35 A J B D E I, .j35 A J B D G I, .j35 A J B E F I, .j35 A J E B D F, .j35 A J E B D I, .j35 A J E B G I, .j35 A J E D F I, .j35 A J E D G I,
  .j35 A K J B D I, .j44 A M B D F J, .j44 A M B D G I, .j44 A M B E F J, .j44 A M B J G I, .j44 A M D E G I, .j35 A M B D E J, .j35 A M B G I J,
  .j35 A M E B D J, .j35 A M J B D E, .j35 A M J B D I, .j35 A M J B E F, .j35 A M J B E K, .j35 A M J B F K, .j35 A M J D E F, .j35 A M J D E I,
  .j35 A M J D E K, .j35 A M J D E L, .j35 A M J D F I, .j35 A M J D G I, .j35 A M J E F K, .j35 A M J E I K, .j35 A O B B E J, .j35 A O B D E J
]
private def sp31 : List (OrigSpec) := [
  .j35 A O B F J M, .j35 A O E B D J, .j35 A O J B D E, .j35 A O J B D F, .j35 A O M B D E, .j35 A O M B E J, .j35 A O M B J K, .j35 A O M E F K,
  .j35 A O M E J K, .j35 A Q B B E J, .j35 A Q B D E J, .j35 A Q B D E M, .j35 A Q B D F J, .j35 A Q B F J M, .j35 A Q E B D J, .j35 A Q J B D E,
  .j35 A Q J B D F, .j35 A Q J B E I, .j35 A Q J B E M, .j35 A Q J B E O, .j35 A Q J D E K, .j35 A Q J D E O, .j35 A Q J D F M, .j35 A Q J E F K,
  .j35 A Q J E F M, .j35 A Q M B D E, .j35 A Q M B E J, .j35 A Q M D E J, .j35 A Q M D F J, .j35 A Q M E J K, .j35 A Q M E K O, .j35 A Q M G I J
]
private def sp32 : List (OrigSpec) := [
  .j44 B G E F D E, .j44 B I E F D G, .j35 B J E D F I, .j35 B J E D G I, .j35 B K E D F I, .j35 B K F D E G, .j35 B K F D G I, .j35 B K J D E G,
  .j35 B K J D E I, .j35 B K J D F I, .j35 B K J D G I, .j44 B L J K D E, .j44 B M D J G K, .j44 B M D J J K, .j44 B M E I D K, .j44 B M E J D F,
  .j44 B M E J G I, .j44 B M E J J K, .j35 B M E D F I, .j35 B M E D F J, .j35 B M E D F K, .j35 B M E F I K, .j35 B M E G I J, .j35 B M F D E K,
  .j35 B M J D E F, .j35 B M J D E G, .j35 B M J D E I, .j35 B M J D E J, .j35 B M J D E K, .j35 B M J D F I, .j35 B M J D F K, .j35 B M J D G I
]
private def sp33 : List (OrigSpec) := [
  .j35 B M J D G K, .j35 B M J D I K, .j35 B M J D J K, .j35 B M J E F K, .j35 B M J E J K, .j35 B M J F G I, .j35 B M J F G L, .j35 B M J F I K,
  .j44 B O E K D I, .j44 B O F I D G, .j44 B O F K D G, .j44 B O F K D I, .j35 B O E D F J, .j35 B O E F J M, .j35 B O J D E F, .j35 B O J D E K,
  .j35 B O J D F I, .j35 B O J D F M, .j35 B O J E F K, .j35 B O M D F I, .j35 B O M D F J, .j35 B O M D F K, .j35 B O M D F L, .j35 B O M E F K,
  .j35 B O M E F L, .j35 B O M E J K, .j35 B O M F G L, .j35 B Q E D F J, .j35 B Q E D M O, .j35 B Q E F M O, .j35 B Q E J M O, .j35 B Q J D E F
]
private def sp34 : List (OrigSpec) := [
  .j35 B Q J D E M, .j35 B Q J D F M, .j35 B Q J D F O, .j35 B Q J D K M, .j35 B Q J D M O, .j35 B Q J E F K, .j35 B Q J E K O, .j35 B Q J F K M,
  .j35 B Q M D E J, .j35 B Q M D F I, .j35 B Q M D F J, .j35 B Q M D F K, .j35 B Q M D F O, .j35 B Q M E F I, .j35 B Q M E K O, .j35 B Q M J K O,
  .j35 B Q O D F J, .j35 B Q O D F M, .j35 B Q O E F K, .j35 B Q O F J M, .j35 B R Q D F J, .j35 B R Q D F K, .j35 B R Q D F M, .j35 B R Q E F K,
  .j35 B R Q E I K, .j35 B R Q F J M, .j35 D J E F G I, .j44 D L J K F G, .j44 D M E F F K, .j44 D M E F G I, .j44 D M E I F K, .j44 D M E J F K
]
private def sp35 : List (OrigSpec) := [
  .j44 D M E J G I, .j44 D M E J G K, .j44 D M E J G L, .j35 D M E F G K, .j35 D M E F G L, .j35 D M E F I J, .j35 D M E G I J, .j35 D M E G I K,
  .j35 D M J F G L, .j35 D M J F I K, .j35 D M J G I K, .j44 D O E F F K, .j44 D O E F G L, .j44 D O E I G L, .j44 D O E J G L, .j44 D O E K G L,
  .j44 D O E M F I, .j44 D O E M F K, .j44 D O E M G I, .j44 D O E M G K, .j44 D O E M G L, .j44 D O E M J K, .j44 D O F I G L, .j44 D O F K G L,
  .j44 D O F M G K, .j44 D O F M G L, .j44 D O I M G K, .j44 D O K M G L, .j35 D O E G I K, .j35 D O M F G L, .j35 D O M F I K, .j44 D Q E M F K
]
private def sp36 : List (OrigSpec) := [
  .j44 D Q E M I O, .j44 D Q E O F K, .j44 D Q E O G L, .j44 D Q E O I K, .j44 D Q E O I L, .j44 D Q F M G L, .j44 D Q F O I K, .j44 D Q J O F K,
  .j44 D Q J O I K, .j44 D Q M O G L, .j44 D Q M O I K, .j35 D Q E F J M, .j35 D Q E F J O, .j35 D Q E F K M, .j35 D Q E F K O, .j35 D Q E F M O,
  .j35 D Q E G K M, .j35 D Q E G L O, .j35 D Q E I K O, .j35 D Q E J K O, .j35 D Q E J M O, .j35 D Q F G L O, .j35 D Q O F G L, .j44 D R E O I K,
  .j44 D R E Q F K, .j44 D R E Q I K, .j44 D R F K G L, .j44 D R F M G L, .j44 D R F O G L, .j44 D R F Q I K, .j44 D R J O G L, .j44 D R J O I K
]
private def sp37 : List (OrigSpec) := [
  .j44 D R J Q I K, .j44 D R M O G L, .j44 D S E F F J, .j44 D S F R I K, .j35 D S E F J M, .j35 D S E I K O, .j35 D S E J M O, .j35 D S E J M R,
  .j35 D S E J O Q, .j35 D S E J O R, .j35 E K J F G I, .j44 E L J K F G, .j44 E M F I G K, .j35 E M F G I K, .j35 E M J F G I, .j35 E M J F G K,
  .j35 E M J F G L, .j35 E M J F I K, .j35 E M J F K L, .j35 E M J G I K, .j44 E O F K G I, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L,
  .j44 E O F M I L, .j44 E O I M F K, .j44 E O I M G K, .j44 E O J M F K, .j44 E O J M G K, .j35 E O J F G L, .j35 E O J F I K, .j35 E O J G I K
]
private def sp38 : List (OrigSpec) := [
  .j35 E O M F G L, .j35 E O M F I J, .j35 E O M F I K, .j35 E O M F I L, .j35 E O M F K L, .j35 E O M G I J, .j35 E O M G I K, .j44 E Q F M G O,
  .j44 E Q F M I O, .j44 E Q F O G K, .j44 E Q F O G L, .j44 E Q J K K O, .j44 E Q J M K O, .j44 E Q J O F K, .j44 E Q J O F L, .j44 E Q J O I K,
  .j44 E Q J O I L, .j44 E Q J O K O, .j44 E Q K O I K, .j44 E Q M O F I, .j44 E Q M O F K, .j44 E Q M O I K, .j44 E Q M O I L, .j35 E Q F G I M,
  .j35 E Q J F I M, .j35 E Q J F I O, .j35 E Q J F J M, .j35 E Q J F K M, .j35 E Q J F K O, .j35 E Q J F M O, .j35 E Q J G I O, .j35 E Q J G K O
]
private def sp39 : List (OrigSpec) := [
  .j35 E Q J I K O, .j35 E Q J I M O, .j35 E Q J J M O, .j35 E Q M F I K, .j35 E Q M F I O, .j35 E Q M F J M, .j35 E Q M F J O, .j35 E Q M F K O,
  .j35 E Q M G I J, .j35 E Q M G L O, .j35 E Q M J K O, .j35 E Q O F G L, .j44 E R F I I K, .j44 E R F I K O, .j44 E R F K K O, .j44 E R F Q G I,
  .j44 E R F Q G K, .j44 E R F Q I K, .j44 E R F Q K O, .j44 E R I Q F K, .j44 E R J M K O, .j44 E R J O F I, .j44 E R J O F K, .j44 E R J Q F I,
  .j44 E R J Q F J, .j44 E R J Q F K, .j44 E R J Q I K, .j44 E R J Q K O, .j44 E R K O I K, .j44 E R M O G L, .j44 E R M O J K, .j44 E R M Q F K
]
private def sp40 : List (OrigSpec) := [
  .j44 E R M Q I K, .j44 E R M Q J K, .j44 E R M Q K O, .j44 E R O Q I K, .j35 E R M G I K, .j35 E R Q F K M, .j35 E R Q F K O, .j35 E R Q F M O,
  .j35 E R Q G I K, .j35 E R Q J M O, .j44 E S J M F M, .j35 E S J F K M, .j35 E S J F K O, .j35 E S J F K Q, .j35 E S J F M O, .j35 E S J F M Q,
  .j35 E S J F M R, .j35 E S J F O R, .j35 E S J I K O, .j35 E S J I K Q, .j35 E S J I O Q, .j35 E S J J M O, .j35 E S J K O R, .j35 E S J M O Q,
  .j35 E S J M O R, .j35 E S J M Q R, .j35 E S J O Q R, .j35 E S M F I O, .j35 E S M F I Q, .j35 E S M F J M, .j35 E S M F K M, .j35 E S M F K Q
]
private def sp41 : List (OrigSpec) := [
  .j35 E S M F O R, .j35 E S M I K O, .j35 E S M I K R, .j35 E S M J K O, .j35 E S M J K R, .j35 E S M J O Q, .j35 E S M J O R, .j35 E S M O Q R,
  .j35 E S O F M R, .j35 E S O J M O, .j35 E S O J M R, .j35 E S O M Q R, .j35 E S Q F K M, .j35 E S Q F M O, .j35 E S Q F M R, .j35 E S Q J M O,
  .j35 E S Q J M R, .j35 E S Q M O R, .j35 E T J F M Q, .j35 E T J K R S, .j35 E T J M O Q, .j35 E T J M O S, .j35 E T J Q R S, .j35 E T M J O Q,
  .j35 E T M J O S, .j35 E T M Q R S, .j35 E T Q J M O, .j35 E T Q M R S, .j35 E T Q O R S, .j35 E T S J M O, .j35 E T S M O R, .j35 E T S M Q R
]
private def sp42 : List (OrigSpec) := [
  .j35 E T S O Q R, .j44 F L J K G I, .j44 F L J K G K, .j44 F L J K I K, .j44 F M J K G I, .j35 F M J G I K, .j44 F O I K G L, .j44 F O I M G K,
  .j44 F O I M G L, .j44 F O J K G L, .j44 F O J L G L, .j44 F O J M G L, .j44 F O K M G L, .j44 F O L M G L, .j35 F O J G I K, .j35 F O M G I J,
  .j35 F O M G I K, .j44 F Q I M G L, .j44 F Q I O G L, .j44 F Q J K G L, .j44 F Q J K I L, .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J M M O,
  .j44 F Q J O G I, .j44 F Q J O G L, .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q J O M O, .j44 F Q K O G L, .j44 F Q K O I L, .j44 F Q M O G L
]
private def sp43 : List (OrigSpec) := [
  .j44 F Q M O I L, .j44 F Q M O K L, .j35 F Q J G I K, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J I K M,
  .j35 F Q J I K O, .j35 F Q J I M O, .j35 F Q M G I O, .j35 F Q M G L O, .j44 F R I K G L, .j44 F R I M G L, .j44 F R I O G L, .j44 F R J K G L,
  .j44 F R J K I L, .j44 F R J M G L, .j44 F R J M I L, .j44 F R J O G L, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J Q G L, .j44 F R J Q I K,
  .j44 F R J Q I L, .j44 F R J Q I O, .j44 F R J Q K M, .j44 F R J Q K O, .j44 F R J Q M O, .j44 F R K O G I, .j44 F R K O G L, .j44 F R K O I K
]
private def sp44 : List (OrigSpec) := [
  .j44 F R K O I L, .j44 F R K Q G L, .j44 F R K Q I K, .j44 F R M O G L, .j44 F R M O I L, .j44 F R M Q G L, .j44 F R M Q I K, .j44 F R M Q I L,
  .j44 F R M Q I O, .j44 F R O Q G L, .j44 F R O Q I L, .j35 F R J G I K, .j35 F R J G L O, .j35 F R M G I J, .j35 F R Q G K O, .j35 F R Q G L O,
  .j35 F R Q I K M, .j44 F S I M M O, .j44 F S I Q Q R, .j44 F S J K I R, .j44 F S J R I L, .j44 F S K Q I R, .j44 F S M R I L, .j35 F S J G I J,
  .j35 F S J G I M, .j35 F S J G K M, .j35 F S J G O R, .j35 F S J G Q R, .j35 F S J I K O, .j35 F S J I K Q, .j35 F S J I L R, .j35 F S J I M O
]
private def sp45 : List (OrigSpec) := [
  .j35 F S J I M Q, .j35 F S J I M R, .j35 F S J I O Q, .j35 F S J I O R, .j35 F S J K M Q, .j35 F S J K O R, .j35 F S J M O Q, .j35 F S J M O R,
  .j35 F S J M Q R, .j35 F S J O Q R, .j35 F S M I L R, .j35 F S Q I L R, .j35 F T J I K M, .j35 F T J I M Q, .j35 F T J K M Q, .j35 F T J K M S,
  .j35 F T J K O S, .j35 F T J K Q S, .j35 F T J K R S, .j35 F T J M O Q, .j35 F T J M O S, .j35 F T J M Q S, .j35 F T J Q R S, .j44 G O I M K L,
  .j44 G R I O K L, .j44 I Q J M K O, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R J Q K O, .j44 I R J Q M O, .j44 I S J K L R, .j44 I S J M K M
]
private def sp46 : List (OrigSpec) := [
  .j44 I S J M K O, .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J O L R, .j44 I S J O M R, .j44 I S J Q L R, .j44 I S J Q M O,
  .j44 I S J Q M R, .j44 I S K M O R, .j44 I S K O L R, .j44 I S K Q O R, .j44 I S O Q L R, .j35 I S J K O R, .j35 I S J L Q R, .j35 I S J M O Q,
  .j35 I S J M O R, .j35 I S J M Q R, .j35 I S J O Q R, .j44 I T J M O Q, .j44 I T J M Q S, .j44 I T J Q M O, .j44 I T J S M O, .j44 I T M Q R S,
  .j44 I T M S O R, .j44 I T O Q R S, .j44 I T O S Q R, .j35 I T J K R S, .j35 I T J M O Q, .j35 I T J M O S, .j35 I T J Q R S, .j44 J R M Q K O
]
private def sp47 : List (OrigSpec) := [
  .j44 J R O Q M O, .j44 J S M O K R, .j44 J S M O Q R, .j44 J S M Q K R, .j44 J S M Q L R, .j44 J S M Q O R, .j44 J S O Q M O, .j44 J S O Q Q R,
  .j35 J S M K O Q, .j35 J S M K O R, .j35 J S M K Q R, .j35 J S M O Q R, .j35 J S O M Q R, .j35 J S Q M O R, .j44 J T M Q R S, .j44 J T M S Q R,
  .j44 J T Q S M O, .j44 J T Q S O R, .j35 J T M K O Q, .j35 J T M K O S, .j35 J T M K Q S, .j35 J T M K R S, .j35 J T M O Q S, .j35 J T M O R S,
  .j35 J T M Q R S, .j35 J T Q K R S, .j35 J T Q M O Q, .j35 J T Q M O R, .j35 J T Q M O S, .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T S K O R
]
private def sp48 : List (OrigSpec) := [
  .j35 J T S M O Q, .j35 J T S M O R, .j35 J T S M Q R, .j35 J T S O Q R, .j44 K Q M O L M, .j44 K R M O L Q, .j44 K R M Q L O, .j44 K S M O L R,
  .j44 K S M O O R, .j44 K S M O Q R, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S O Q L R, .j35 K S M L Q R, .j44 K T M O L R, .j44 K T M O Q R,
  .j44 K T M O R S, .j44 K T M Q L S, .j44 K T M Q R S, .j44 K T M R R S, .j44 K T M S L R, .j44 K T O Q L R, .j44 K T O Q L S, .j44 K T O Q R S,
  .j44 K T O R L Q, .j44 K T O R L R, .j44 K T O R L S, .j44 K T O R R S, .j44 K T O S L R, .j44 K T O S Q R, .j44 K T Q S L R, .j35 K T M L R S
]
private def sp49 : List (OrigSpec) := [
  .j35 K T Q L R S, .j44 L S M O Q R, .j44 L T O Q R S, .j35 M T Q O R S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))))) (.node (.node (.node (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))) (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30)))) (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))) (.node (.node (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39))) (.node (.leaf sp40) (.node (.leaf sp41) (.leaf sp42)))) (.node (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k D F B,k D B I,k D J Q,k G G K,k E O J,k E O S,k E O M,k G G S,k G G M,k D D L,k D I S,k A M I,k E M I,k I A G,k A M G,k A Q S,k E D K,k B S E]), ([P D F I,N K O Q,P E F K,N D F K,P R S T,P B E J,P A B E,N J M T,N J M Q,P B D F,N B M O],[k A A A,k A A B,k A A M,k F F D,k D D Q,k I A J,k A A E,k E E I,k D E G,k D I Q,k G S D,k E B F,k I D I,k F A L,k B T L,k G A K]),
  ([N K O Q,N B E F,P R S T,N K M Q,P D F M,P B D F,P A B M,N J M T,N J M Q,N E M O,P E F K,N D F K,P B E J,P A B E,N B M O,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k B T G,k I E G,k B E D,k D I D,k D I F,k D I G,k B T F,k G G A,k B L F,k I A J,k A A E,k B E B,k F R E,k B L E,k B Q T,k D J I,k B S R,k B M E,k I E F,k B G J,k F R B,k I B O,k F Q M,k B Q B,k D F O,k A F K,k G J T,k G K J,k I A F,k E T O,k F A O,k B T L,k D Q S,k E B F,k F I E,k G A S,k D O L,k G T R,k I D A,k G M E,k D F R]), ([P G K O,N B M O,P R S T,N D E F,N E M O,P B D F,N J M Q,P D F M,P A F M,P A B M,N J M T,P B E J,N E J O,N E F G,N F Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k A G M,k B R A,k B R B,k B E D,k D D Q,k D I G,k B A B,k B T F,k G G A,k A A E,k G G K,k G L R,k A S L,k B E B,k B A A,k B R Q,k B Q T,k D D G,k F F F,k B R K,k B G J,k B F T,k B M E,k F F I,k F Q M,k B F M,k B L L,k A F K,k I E I,k D T L,k F S O,k F T I,k E T K,k D O J,k D O K,k D O L,k D Q S,k D I Q,k G T R,k I D A,k I D B,k F I E,k D S J,k D F R,k B T L,k B S R,k G M E,k G A G,k B M L,k G T F,k E K M,k D J J]),
  ([N K O R,N D F K,P R S T,N K M Q,P D E M,N E J O,P E F K,N J M T,N G K O],[k A A J,k A A M,k A A R,k A A S,k B T I,k D G O,k A A E,k F Q Q,k E B R,k I A I,k D G M,k B L T,k G A G,k F T I,k B T L,k D S F,k I D B]), ([P K O R,N J Q R,P R S T,P E K O,P D E J,N J M Q],[k A A J,k A A K,k A A M,k A A R,k A A S,k G A M,k G G K,k F G J,k G S S,k E J S]),
  ([N D F I,N K R S,N F K O,N K O S,N F I R],[k B B J,k B T J,k A J O,k B T E,k B B K,k A J I,k B F E,k F O D]), ([P D F I,N B E K,P K O Q,N J M Q,P B D F,N K O R],[k A A A,k A A B,k F B E,k D D Q,k D D S,k E E I,k G Q K]),
  ([P M Q R,N O Q T,P R S T,P K O Q,N J M Q,P B D F,N J Q R,N D E F,N K Q R,P E K O,P D E J,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k F R O,k A G R,k I E L,k D I K,k B A B,k G G A,k E B F,k E J S,k E O K,k D R Q,k B G A,k B A A,k F A M,k F A R,k F G L,k F G R,k G J M,k D R R,k A S K,k B R K,k G K G,k I E O,k I E B,k G J E,k A D F,k D A I,k D F O,k D G O,k F K G,k G K J,k I A I,k B M L,k F S K,k G A F,k G S K,k B T E]), ([N F K O,N O Q T,N K M Q,P R S T,P D E M,N D F I,N E J O,N D E F,N F J O,N J M T,P E I O,P B D F,N K O R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k B T I,k D E R,k D E S,k D I J,k D I F,k G G A,k F Q Q,k G G O,k E L M,k I A I,k B L A,k B L T,k E F K,k B T B,k I A D,k I D S,k D F O,k G K F,k B R E,k G A F,k B T E,k I E M,k G S K,k I D B,k F T E,k D S F]),
  ([P K O Q,N D E F,P R S T,N E J O,N E M O,P B D F,N J M Q,P D E M,P D E J,P A D E,N J M T,P E K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k A I B,k A G R,k A B T,k A D A,k A Q S,k A Q T,k A R Q,k F R O,k F S A,k B E D,k D D D,k D D Q,k D I G,k B A B,k G G A,k I A J,k F Q Q,k A B S,k A D D,k B Q J,k F R M,k I A B,k E M L,k E R R,k F D M,k E F B,k B E B,k B A A,k I E L,k B F M,k I E Q,k B R K,k D I Q,k A O F,k D R J,k E E I,k E L K,k B S B,k B S R,k A Q E,k I E R,k D T L,k E F L,k E G R,k F S O,k F T I,k I E K,k B L L,k E T L,k D S F,k I E J,k A B D,k D Q S,k G T R,k I D A,k I D B,k A G D,k F I E,k D F R,k B T L,k G M E,k G A G,k B M L,k D Q D,k E K M,k D J J]), ([P F I K,P D F M,P B D F,P A B M,P R S T,N K O Q,N D E F,N E M O,N J M Q,P A F M,N J M T,P B E J,N E J O,N E F G,N F M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A G M,k D I F,k D I G,k B A B,k B T F,k G G A,k B L F,k I A J,k A A E,k B A A,k B R Q,k B L E,k B J I,k D D O,k D G M,k D J I,k B R K,k I E F,k B J F,k F Q R,k F Q S,k I B O,k B R E,k B R G,k D F G,k D F O,k A T J,k G K J,k G L E,k A O I,k F G L,k E L K,k A B O,k I E J,k D Q S,k A G J,k D Q K,k F I G,k D Q Q,k I D G,k G M G,k D F R]),
  ([P E J M,P E K O,P B E J,N E J O,N E F G,P D E J,P R S T,P A E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k A R E,k A R G,k A I L,k B E D,k D D Q,k D K T,k E D J,k E D K,k B A B,k B M T,k B T F,k D B I,k B L F,k A A E,k G G M,k B E B,k B A A,k B L E,k D D O,k A D I,k A J S,k E B I,k A G M,k B L T,k B R K,k A G L,k E R R,k A O A,k B L G,k A O K,k I E S,k D G M,k I E T,k B S R,k E E I,k D I Q,k G S E,k D Q M,k A G I,k F G K,k I E J,k G M B]), ([N A B J,N J Q R,P D E J,P A D E,P I K R,P R S T,P B F I,N E F G,P A E J],[k A A A,k A A B,k A A M,k A B D,k B E D,k D D D,k B L L,k B E B,k E Q T,k A F D,k B S B,k F I J,k G A L,k D Q S,k E T L]),
  ([N J Q R,N K R S,P D E J,P E F K,N E J O,P R S T,P G K O,P B D F,P D F I,P J M O,P A D E,P I K R,N E F G,P A E J],[k A A A,k A A B,k A A M,k A A O,k A A R,k A A S,k A E M,k A L R,k D D Q,k A A E,k G G O,k A E L,k E E J,k F B B,k D J Q,k I F B,k D O S,k F D Q,k F D R,k F E D,k G G I,k B T L,k B L L,k G Q Q,k G A G,k G A K,k D J T,k D O E,k I A R]), ([N K R S,N L R S,N E F G,P G K O,P B D F,P D F I,P R S T,P D E J,N E J O,P J M O,P A E J,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D E B,k B E D,k D D Q,k A A F,k A E E,k B A B,k A A E,k G G O,k B E B,k D L T,k E E L,k D I L,k B A A,k D D G,k D J Q,k D B F,k G S R,k A S K,k B G G,k E G F,k E B G,k E Q A,k A L E,k B L T,k B R K,k A K S,k I F D,k B L K,k D R T,k E B D,k E J Q,k F S M,k A G F,k D B B,k F D Q,k F D R,k F E D,k G G I,k B T L,k B L L,k F T A,k G A D,k F B R,k F A A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N K O Q,P B D F,P D F I,P R S T,N E F G,P D E J,N E J O,P A E J,N E J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B E D,k D D Q,k D I F,k B A B,k B L F,k A A E,k B E B,k E E L,k B A A,k B L E,k D E Q,k D G M,k D J I,k D J Q,k I E F,k E E O,k B J J,k I B O,k D B F,k E B G,k B R K,k F Q M,k I F E,k B J L,k I D I,k E O T,k E J I,k G S O,k F D Q,k D E F]), ([N B J M,N I K R,P D E J,P K O Q,P M O T,P D F I,P B D F],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k F D Q,k B E D,k D D Q,k B A B,k G G O,k G G J,k B E B,k E E J,k B A A,k A T B,k F D R,k B E Q,k G S F,k D B F,k B F B,k E D S,k E B G,k B T I,k B R K,k F S O]),
  ([P K R S,P B D F,P D F I,N M Q R,P K O Q,P R S T,N E F G,P A D E,P A E J,P J M O,P D E J],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k A E M,k B E D,k D D D,k D D Q,k B A B,k D B I,k E Q D,k B F L,k I B T,k G G O,k A E L,k B E B,k E E L,k B A A,k D J Q,k G S M,k I F G,k D O S,k A B D,k B L S,k E Q R,k E Q T,k B L L,k E J F,k B R K,k B S B,k A F D,k B G D,k E G O,k E I B,k D J F,k D D S,k E E M]), ([P B J M,N F J M,N M Q R,N K R S,P D E J,P A D E,P R S T,P B F I,N E F G,P A E J],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k D E K,k B A B,k D B I,k G G A,k A A E,k G G M,k G G O,k A G F,k D R O,k B A A,k A L L,k D J Q,k E J Q,k D O S,k A B D,k E Q R,k E Q S,k I F B,k B L L,k B R K,k B R Q,k D F I,k E G O,k F Q D,k D J F]),
  ([N J Q R,P J O R,P R S T,P D E J,P F K R,P E F K,N I J Q,P I M O],[k A A J,k A A O,k G A K,k G Q Q,k E D S,k D J T,k I A R]), ([P B D F,P D F I,P D E J,N E F G,N E J O,P R S T,P A E J,N E K L,P E K O,N E J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A E M,k A Q S,k I F F,k B E D,k D D Q,k B A B,k B T F,k D E I,k G G O,k A E L,k B Q J,k E E A,k F R O,k B E B,k E E J,k E E L,k B A A,k B M D,k E E S,k E Q A,k G S R,k G G M,k I F I,k I F J,k A F T,k F D Q,k F D R,k F B K,k G G J,k B T L,k D B F,k G G G,k D Q T,k B R K,k F E D,k G A D,k G A G,k B L L,k I F K,k D O B,k E B D,k F S T,k F A A,k B Q G]),
  ([N A J Q,N G I K,N K O Q,P R S T,N E J T,P D F K,P A B D,P D I M,P J M Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A D O,k B E D,k E T S,k G F G,k A A E,k E S A,k E S B,k B E B,k D E Q,k D J Q,k B O O,k F K A,k F M K,k G F E,k D F I,k I D I]), ([P D F I,N E J M,P B D J,P D E J,P R S T,N E F G,N E J O,P A E J,N E K L,P E K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I F L,k B E D,k D D D,k A J D,k B A B,k A A E,k G G O,k A D S,k A E A,k B E B,k B A A,k D D G,k D J Q,k F A T,k B O F,k B Q E,k A G L,k A K E,k F I O,k B L G,k A M G,k D K S,k D L B,k D L D,k D L E,k D M K,k G G M,k B S B,k F I R,k F S M,k A L F,k B G G,k F T A,k E Q A,k G G J,k D J F,k A J L,k F J K,k F J L,k G G G,k F S T,k G D B,k I F M,k E B D,k G A L,k D E B,k B J L,k I D I,k E O T,k E A R,k G F E,k E S A,k B S M]),
  ([N K O Q,P J M O,P R S T,N D E F,P E F M,P K R S,N E J O,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k I D I,k D I F,k B A B,k G G A,k B L F,k A A E,k B A A,k B K R,k B L E,k D E Q,k D J I,k D J Q,k B R K,k B L A,k I E F,k F Q R,k E L D,k E K T,k I B O,k B R E,k B J L,k D F O,k E O T,k G L E]), ([P I K O,N F J M,P R S T,P M R S,P J K T,P D E J,N D E F,P K O Q,P E I K,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k F S T,k E K M,k D I F,k G G A,k E D S,k B R E,k B G F,k I A Q,k I D T,k G K B,k D F O]),
  ([N J M R,N F J M,N I K O,P E K O,N E J M],[k A A G,k A A O,k A A R,k A A S,k G A E,k G G M,k D F F,k B G K,k G G F,k D J D]), ([P E F K,N J Q R,P E K O,P D E J,P R S T,N E J M,P F I K,P K R S,N E J O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A M A,k E L A,k G G A,k A A E,k A R M,k D E I,k I B T,k F Q Q,k G G O,k D D G,k A M R,k B B D,k E B Q,k A M G,k I D D,k A G M,k B L T,k G G M,k B K M,k B R Q,k B G G,k B G O,k I F Q,k E K R,k E Q A,k B F S,k B J B,k I F R,k I F S,k I A Q,k D S A,k F S M,k G A M,k D J F,k D F F,k F Q D]),
  ([N J Q R,P K R S,P R S T,N E K L,P F I K,P E K O,P D E J,N E J M,N E J O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I F T,k B A B,k D B I,k A A E,k B A A,k D J Q,k B R K,k E B I,k E B K,k E B O,k G G M,k G Q B,k F T R,k D B K,k I D M,k B L A,k G O T,k B J L,k E O T,k D J D,k G G F,k D F F,k G J J,k I D I,k E J I,k G Q D,k F D J,k D B O]), ([P D E F,N M O R,P M O Q,P O Q T,P A D E,N A J M],[k A A B,k A A K,k E S G,k D B I,k D B O,k D R D,k G Q D]),
  ([P I K O,P K R S,P R S T,N E J O,P F I K,P A D E,N A J Q,N E J M,N F J Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k G J J,k D F B,k A S F,k G G D,k B L F,k A A E,k B E R,k I D I,k G G B,k B L E,k D D G,k D G M,k D J Q,k A T E,k B K S,k A D Q,k B A M,k E O F,k E O B,k G G R,k B J L,k B T R,k D B Q,k D R I,k B R R,k F Q O,k A D M,k E O T,k D F T,k I G B,k F I Q,k I F Q]), ([P E F K,N B J Q,N D F G,P D E J,P K R S,P R S T,P E K O,P F I Q,N I K O,N K Q R,N E J M,P F I K,N F J M,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k B E F,k D I K,k A S F,k G G A,k G G D,k A A E,k G G M,k G G O,k A G B,k A R B,k A L Q,k D I S,k D J I,k F S M,k A Q Q,k F B I,k B G G,k F G G,k F S O,k I D B,k A Q O,k B R Q,k E Q A,k A F F,k B L O,k D J F,k F Q A,k F Q D,k B T R,k D F F,k F B A,k A R R,k G B B,k G F D,k D O L,k D L E,k B L G,k B L I,k F D E,k F K I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P K R S,P E K O,P R S T,P D E J,N E J M,N E K L,N E J O,N D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A Q S,k A Q T,k B E D,k A J E,k B A B,k B M T,k D B I,k G G A,k A A E,k B M R,k B E B,k B A A,k D D G,k B S R,k A S K,k B F T,k E O E,k I G A,k E O Q,k E A A,k E A O,k E B D,k E J Q,k B F D,k A G G,k B T D,k F E S,k B M D,k B S K,k I G D,k D J I,k A R O,k F G G,k F R O,k G J E,k F A F,k B L O,k A D O,k B A K,k A O S,k F A D,k G G M,k I G E,k A I I,k B Q E,k B R Q,k A F G,k A F I,k D M Q,k E S D,k A O D,k G Q B,k B B F,k B B I,k B Q L,k D F F,k E O T,k F O Q,k D J D]), ([P D E F,P G I K,P R S T,P E K O,P K O Q,P A D E,N K Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D S D,k A S I,k D B I,k A G S,k D R A,k D R B,k D R D,k E Q R,k B T K,k G G F,k G G M,k G J E,k G Q G,k B B E,k D J D,k D R G,k E O T,k A O D,k D G O,k G A B,k G K M,k F F S,k D Q F]),
  ([P G I K,N I K O,P A E J,P D E J,P R S T,P E K O,N E J M,N E F G,P A D E,N K Q R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B A B,k G G A,k A A E,k A R M,k G G O,k B A A,k D J I,k F R O,k I G G,k E Q A,k A G M,k B R K,k B R Q,k A M R,k F Q D,k A M G,k D J F,k I F S,k F S M,k A D G,k D S A,k E A E,k I A Q,k G B F,k D J G]), ([P E J Q,P E F O,P D G I,P F K R,N E F I,P F O R,P E F K,P K O R,P R S T,N D F G,P D E J,P A D E,P A E J],[k A A J,k A A M,k A A R,k A I R,k E T L,k D L B,k D S I,k D Q S,k B L G,k G B G,k F I I,k F I F,k F B A,k F K I,k B L I]),
  ([N D F K,N F Q R,P I K R,N A J Q,N A E F,N E F I,N B D G,N F K O],[k A A B,k A A K,k A A R,k B M K,k B O G,k F K I,k G G D,k B L I,k E Q I,k E T T,k B O O,k F M Q]), ([P E F K,P I K R,P D E J,N D F I,P R S T,N E F I,P D G I,P J M Q,P K O Q,P K O R,P A D E,P A E J,P E K O],[k A A G,k A A J,k A A M,k A A O,k A A R,k A A S,k A L T,k A M B,k A J A,k B E T,k A O A,k A R Q,k F T Q,k A L K,k E Q A,k G G O,k A O F,k E M L,k A T K,k A T S,k G A T,k E L K,k G L B,k I G J,k F S O,k G A K,k E B D,k E J Q,k F A I,k F G F,k B L L,k F B A,k F A B,k I G K,k F D E,k B L G,k D L E,k E T S,k G F G,k F M J]),
  ([N I K O,P E K O,P R S T,P D E J,N D F I,P A E J,N E J M,N K R S,N E F G,N K Q R,N E K L],[k A A B,k A A J,k A A K,k A A M,k A A O,k A Q G,k B S S,k B A B,k D B I,k A A E,k A Q J,k G G D,k B A A,k D J I,k E E A,k F R O,k B M D,k I G I,k B T R,k D F D,k D F F,k D F I,k F Q A,k I G L,k B R K,k D R B,k D R D,k E Q R,k G K I,k G Q G,k D Q F,k G A A,k F F S]), ([N E F K,P F I K,P R S T,P J O Q,N K R S,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D F B,k A S F,k B A B,k D B I,k G G D,k E Q B,k B E R,k G G B,k B A A,k D J Q,k A T E,k B M O,k B R K,k D T J,k E B I,k E B K,k E B O,k G G R,k G G M,k G J J,k G J K,k G Q G,k D B Q,k D F I,k B G G,k D G M,k E D D,k G K I,k B R R,k E J Q,k F Q L,k A G F,k F F S,k F D L,k G A A,k B S B]),
  ([P J Q R,N K O Q,P R S T,N G I K,P J M Q,P D E J,N D F I,P F M Q,N E F I,P E F M,P E F O,P F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A M D,k B B R,k B E D,k A J E,k E D Q,k B A B,k E B D,k E J Q,k E L J,k B D O,k B E B,k B A A,k F A J,k D G M,k D J Q,k B D M,k B T R,k F S Q,k F T A,k E Q J,k B M G,k F K J,k F K L,k F A G,k F G A,k B M E,k B L G,k D L E,k I F M]), ([N K O Q,N E F I,P E F K,P E F M,P R S T,P J O R,P J M R,P J M O,P D E J,P A D E,P A E J,P I K R,N G I K,P J M Q,N D F I,P E F O,P F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A L T,k A M B,k A B T,k D R G,k B E D,k D I G,k A J E,k A A F,k G G A,k E L J,k E Q A,k F T O,k G G D,k B R E,k D I L,k D G M,k D J Q,k G L G,k A T K,k B T R,k D T G,k I G Q,k A L E,k G A K,k A K S,k A D G,k D L B,k D S A,k E T L,k E A E,k B L G,k B L K,k I A L,k I A Q,k I A R,k D Q S,k I D G,k D J T,k F I I,k D F R,k G B I,k F B A,k G M G,k A E R,k F I G,k F K J]),
  ([P E K O,N E J O,P D E J,P A E J,N E F G,P R S T,N E K L,P B E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A Q T,k I F A,k B E D,k D I G,k A E B,k G G A,k A A E,k A R M,k G G O,k B E B,k I F O,k D D G,k B D A,k A J E,k B S R,k I G F,k B F T,k B I I,k E O Q,k D F O,k I G M,k A T I,k B E R,k F Q R,k I G O,k A T G,k A M R,k A O A,k E B Q,k F Q M,k A M G,k A M J,k B L T,k B R E,k B G G,k G G F,k G K B,k G K F,k G L L,k B T R,k D F I,k I G R,k D T L,k F S O,k I G L,k E Q J,k A D G,k D L B,k D S A,k E T L,k B M G,k E A E,k B L G,k I A Q,k I A R,k D Q S,k D G O,k D J T,k G B I,k I A M,k F K J,k I D L,k F I G,k D F R,k G M G]), ([P E J Q,P F K R,P D G I,P E F K,N E F I,P R S T,P K O R,N D F G,P D E J,P A D E,P A E J],[k A A J,k A A M,k A A R,k B B G,k D R F,k E T L,k D L B,k I G J,k D Q S,k F J O,k F I I,k B L I,k F B A]),
  ([P I K R,N F Q R,P D E J,P R S T,N E F I,P D G I,P A D E,P E F K,N D F G,P A E J,N M Q R,N E K O],[k A A J,k A A M,k A A O,k A A R,k A A S,k A L T,k A M B,k A A E,k G G O,k F T O,k G A A,k G A O,k G L G,k D D L,k A T K,k B A T,k I G T,k A O G,k F S O,k G A K,k E B D,k E J Q,k F A E,k F A I,k F G F,k F J S,k F B A,k B L I,k I G K,k D L E,k E T S,k G F G,k F M J]), ([N E F I,N M Q R,N E K O,P R S T,P E F K,P A D E,P D E J,N G I K,N F J M,N D F G,P A E J,P I K Q],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A L T,k A M B,k D E I,k D F D,k G G K,k G G M,k G G O,k A Q L,k F S B,k G G D,k A Q D,k A M T,k D R E,k A Q K,k B T R,k A Q B,k B R F,k A O F,k E L K,k G L T,k I I A,k D F I,k I B T,k I D D,k B G O,k B K M,k B F S,k E K R,k B J B,k I F R,k B D F,k D F F,k B G D,k B I Q,k E O O,k I A K,k B G K,k D G E,k D S A,k E B A,k E J L,k G L J,k F S M,k E S J,k F E D,k I D B,k F J S,k F B A,k G F B,k B L I,k D L E]),
  ([P J M Q,P E F K,P R S T,N E K O,N E F G,P A E J,P D E J,N D F G,N G I K,P I K Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A R,k A A S,k B E D,k D D D,k E D J,k E Q A,k A A E,k D F D,k G G O,k B E B,k D D L,k D J Q,k A M T,k E B Q,k A M G,k A M S,k B L T,k G G M,k I I B,k F Q A,k B S R,k G G G,k A Q F,k A Q I,k B Q G,k B S B,k D K S,k D R K,k D R L,k E Q T,k B L G,k G S R,k D O S,k I F I,k F D O,k F D R,k F E D,k B S J,k B T L,k B L L,k G Q O,k G A D,k E B D,k F A A]), ([P K O R,P E F I,N J Q R,P I K Q,P A G I,P R S T,N J M Q],[k A A A,k A A B,k A A K,k A A M,k A A R,k A A S,k D F B,k G G K,k G S S,k E B F,k E M O,k F A S,k F T D,k G Q O,k G G G])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E F I,P B D F,P K O Q,N J M Q,N E J O,N G I K,N J Q R,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k B E D,k D D Q,k B A B,k F Q Q,k G G K,k B E B,k E B G,k G G L,k A R A,k B G B,k B O A,k A R D,k B M R,k B Q J,k B S E,k E O Q,k A Q O,k D F G,k I G S,k I I E,k B S J,k D F F,k A G T,k E K M,k G Q K,k A J K,k E E I]), ([P I K O,P E I K,N E K O],[k A Q I,k A Q F]),
  ([P E F K,N G I K,P R S T,N E K O,N E J O,N D F G,P D E J,N E F G,P A E J],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k B T F,k A A E,k G G K,k G G O,k D D G,k D D L,k A M T,k E B Q,k B F T,k B L T,k E O Q,k D F G,k I I D,k B G G,k G G M,k A M G,k D K T,k D R Q,k E R R,k B L G,k I A J,k I I F,k A L T,k B R F,k I I G,k B D F,k D F F,k E O O,k G S S,k D G E,k D Q M,k G K K,k F G L]), ([N J Q R,N L R S,N D F I,N F J Q,P I O R],[k A A R,k A A S,k G K K,k G K G,k F K G,k D A I]),
  ([N G I K,N E K O,P R S T,N E J O,N D F G,P D E J,N E F G,P A E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I I I,k B B R,k B E D,k D D Q,k D F B,k D I F,k B A B,k D B I,k A A E,k D F D,k G G K,k G G O,k B D O,k B E B,k B A A,k D D G,k D D L,k B D M,k B T R,k D B Q,k A S K,k B Q E,k B R K,k E D D,k A D S,k D K Q,k E B G,k E B I,k E B K,k E B O,k B R R,k D B F,k G G M,k G J E,k G Q G,k A T B,k E E M,k G J I,k G J J,k G O O,k B G G,k B D E,k D F F,k I D S,k E Q A,k E O O,k D D K,k D G L,k D G E,k I I J,k E J Q,k A G F,k F F S,k F D O,k F T T,k F J S,k B L I,k F D S,k F D T,k D G B,k D A F,k G O Q,k I D B]), ([P K M Q,N F J Q,P R S T,N I M O,P G I K,N B J K,N B J Q,N D K L,N E J Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A S I,k B A B,k D B I,k G G A,k G G O,k G J D,k B A A,k F G I,k F S M,k D B T,k B R K,k F B F,k D K Q,k E B O,k F F S,k B R Q,k B L K,k G O R,k G Q G,k F G D,k F T S,k F K M,k B L I,k F B G,k D A A,k D A D,k F S I,k G S I]),
  ([N F J M,N K M Q,P R S T,P J O Q,P G I K],[k A A G,k A A M,k A A R,k A A S,k G G F,k G G M,k D J F,k B G G,k E Q A]), ([P J Q R,P J O Q,P R S T,P G I K,N I M O,N D K L,P D E J],[k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k E D Q,k D B I,k E J Q,k E O G,k I A J,k G G K,k A G G,k E D K,k A G A,k I I L,k I I M,k A M G,k A M I]),
  ([N D F I,N E J Q,P R S T,P E F I,N O Q T,N F I R,P D G L],[k A A R,k B T E,k F K G,k G S K,k F S K]), ([P D F I,P A B M,N K M Q,P K O Q,P F I K,P B D F],[k A A K,k A A M,k A A R,k A A S,k E E M,k F B K,k G G K,k D J F,k F G S,k D Q M]),
  ([N E J Q,N D F I,P R S T,N J Q R,N O Q T,N D E F,N K Q R],[k A A B,k A A G,k A A K,k A A R,k A A S,k B R J,k G G A,k G A J,k B A O,k B R O,k A M K,k G J G,k G K G,k I E B,k D A I,k D F O,k G K J,k B R E,k G A I,k I I Q]), ([N K M Q,N E J O,P R S T,N E K O,P G I K,P D E J,N J Q R,N D F G,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k D I I,k A S I,k B T F,k D B I,k G G A,k A A E,k G G K,k E D F,k A S G,k D D G,k D D L,k B M R,k B F T,k I I M,k E O Q,k A J S,k A M I,k E B I,k A J R,k A M G,k A G K,k B L T,k A I K,k D K T,k E D J,k E D K,k B R Q,k E R R,k B L G,k I A B,k E F B,k I I R,k A G O,k I I S,k A D G,k F A M,k E A E,k E B F,k G B J,k G S S,k B F A,k B S J,k B S D,k A G T,k I E R,k E F L]),
  ([P E J Q,N J Q R,N I K M,P R S T,N I J O,P J M Q,N D F G,P K M Q,P D E J,P A E J],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k A I R,k D L B,k E D S,k B A B,k B T F,k D B I,k D J D,k G G O,k E E D,k B L G,k B A A,k E E S,k G G M,k B G K,k I A Q,k D J G,k G B F,k G K L,k B R K,k E B K]), ([N E J O,P D E J,P R S T,P A E J,N E F G,N E K L,P B E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I G S,k D F B,k A E B,k B A B,k D B I,k A A E,k G G K,k G G O,k B A A,k D D G,k D D L,k B F T,k E M S,k E G E,k A K T,k F I M,k A K S,k I I K,k E O A,k B E Q,k I I O,k I I T,k B B B,k B F M,k E M T,k B B A,k D J D,k I J A,k F S L,k F S M,k G A J,k G G M,k B R K,k G L O,k E O T,k E B K,k E B T,k B K F,k G K G,k G K O,k B K E,k F Q I,k D D B]),
  ([N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k A Q Q,k B M R,k B Q J,k B S E,k D F B,k B T F,k A A E,k F O M,k A Q O,k D J Q,k I J B,k A I Q,k D L A,k E D L,k A I O,k B G I,k D I S,k B G J,k E K B,k G G S,k A L G,k B L G,k A J Q,k E F M]), ([N E J Q,N O Q S,N D E J,P E J O],[k A A M,k B S G,k A R K,k G T I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N J O Q,N D F G,P E G I,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D I S,k D F B,k B T F,k G G A,k D J Q,k E A G,k F R F,k G G S,k B G I,k E E B,k B G J,k G I I,k B E I,k A J S,k F J G,k D T A,k B M F,k A D B]), ([N D E M,P D F K,P R S T,N J M Q,P D G I],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k D F B,k A A E,k G G K,k F J G,k D J Q,k D I Q,k E M O,k A R T,k F T L,k F K A,k D E Q]),
  ([N B D F,N J M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k B E D,k D A L,k D D Q,k D F B,k B A B,k B O E,k G G A,k B L F,k A A E,k D E I,k G G K,k B E B,k A S E,k B A A,k B L E,k E D F,k A R A,k A J F,k B O F,k I E F,k F I L,k A I E,k I J E,k A E K,k B L G,k B R Q,k B O J,k I J F,k I J G,k A R J,k B F T,k D L I,k D L K,k D L L,k F T L,k G F I,k G F K,k D J I,k I D I,k F K O,k D E J,k D F I,k G B A,k E B F,k F A K,k F A Q,k F M K,k E R E,k B O O]), ([P M Q R,N E M O,P B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k B E D,k D D Q,k D I F,k B T F,k G G A,k B L F,k E B F,k E J S,k E M O,k A A E,k D E I,k G G K,k A M F,k B E B,k B L E,k F G L,k D D O,k E D F,k A R A,k F T L,k I E F,k A D R,k A G I,k D E Q,k D J I,k I B O,k I J E,k F F K,k E T I,k D F O,k E M K,k F B B,k G K J,k B S R,k B M L,k F R B]),
  ([N K O Q,N E M O,N J M Q,P D F M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J I,k B E D,k D D Q,k D F B,k D I F,k D I G,k B T F,k G G A,k B L F,k A A E,k B I J,k F Q T,k G G O,k A M F,k I J J,k B E B,k B L E,k D D O,k D J I,k E B Q,k D I Q,k I E F,k E F M,k B L T,k E E I,k I B O,k G G T,k B S R,k D F O,k B T R,k F R B,k F J G,k B R E,k G J T,k G L I,k G B A,k E F R,k E T M,k G T R,k I D A,k D Q S,k D F R,k F I E,k G M E]), ([P D E M,N J M Q,P R S T,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J I,k B E D,k D D Q,k D I G,k B M T,k B Q K,k B T F,k G G A,k A A E,k G G K,k G G O,k A M F,k B E B,k A E O,k D J Q,k E B Q,k E E B,k F Q T,k I J J,k I J K,k B L T,k D I Q,k G S S,k B G B,k D T Q,k E G E,k F T L,k E E I,k B F M,k A D E,k D S F,k E T M,k B S R,k G T R,k I D A,k I D B,k D Q S,k D F R,k D A R,k F I E,k G A R,k G M E,k I E D,k B M L,k D J J,k E K M]),
  ([N M Q R,P B E M,P R S T,N D E M,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k B S O,k D A S,k D E K,k D I Q,k D J O,k I J I,k B E D,k D F B,k D I F,k B T F,k D B I,k G G A,k A A E,k G G K,k B E E,k B L E,k E E G,k B E B,k E A F,k F J G,k A J Q,k E B I,k D J Q,k A R A,k G S S,k E I O,k A K O,k B M F,k B T R,k A G K,k E F M,k A D B,k E M T,k B R Q,k G G T,k I B L,k I J F,k D J J,k D A I,k D S R,k E M J,k G K D]), ([N J M Q,P F J M,P R S T],[k A A B,k A A K,k A A M,k A A O,k I J I,k B T F,k A A E,k A J S,k F D D,k D J Q,k I J L,k I J M,k E I M,k I J J,k A R T]),
  ([P F J M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J O,k D F B,k B A D,k B M T,k B Q K,k B T F,k D B I,k A A E,k G G K,k E M R,k E D F,k E T Q,k A J S,k E E S,k F L M,k F T F,k D J Q,k F I L,k D Q S,k A J R,k E A K,k B L G,k F I K,k D I O,k D L I,k D L R,k D M I,k D I R,k B O T,k G F M,k F K F,k A S A]), ([N O R S,P A B D,P R S T,P D F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k B E D,k D A L,k B K O,k A A E,k D E I,k D J T,k G G O,k G G M,k B E B,k D J R,k A Q R,k A K E,k B G K,k G S T,k D T R,k F T B,k G B K,k A K D,k B F O,k E R E,k E M K,k D L O,k E A E,k E L S,k B O O,k F L Q,k F M E,k I I M,k A L A,k D F I,k B O T,k F M T,k E T R]),
  ([P I K R,P A B D,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k B E D,k D A L,k D F B,k G G A,k A A E,k D E I,k G G K,k A Q A,k G G M,k B E B,k D J Q,k A Q R,k A R A,k G B D,k E O T,k B D A,k B G J,k D T R,k E M J,k D L L,k D G K,k D J D,k B G I,k E R E,k G G F,k B O O,k B Q M,k F M I,k F M S,k E R F,k G F O,k D M K,k B L R,k D L R,k F B O,k F M E]), ([N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k B E D,k D A L,k D F B,k B A B,k G G A,k A A E,k D E I,k G G K,k G G M,k B E B,k B A A,k D J Q,k A Q R,k E D F,k A R A,k B O F,k D T R,k E M B,k F I L,k A R F,k A E K,k B L G,k E E B,k B O J,k E R E,k I J R,k B O O,k E L Q,k E M D,k I J S,k D J D,k F J I,k D F F,k D F I,k I B T,k I D I,k G F L,k F M B,k D L R]),
  ([P O R S,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B L D,k I J D,k I J Q,k I J T,k B E D,k D D Q,k D I F,k B M T,k B T F,k G G A,k A A E,k D E I,k G G K,k B L A,k G G M,k B E B,k D J Q,k A Q R,k A R A,k E L Q,k E O T,k B G J,k D T R,k E I F,k E M B,k E M E,k E M J,k D J D,k B G I,k A D E,k F B B,k I B I,k G G F,k E F B,k B S R,k D F O,k D F F,k G K E,k G K F,k D F I,k B M L,k I D I,k E K M]), ([P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I J D,k I J Q,k I J T,k I K A,k B E D,k D D Q,k B T F,k A A E,k D E I,k G G O,k G G M,k D J T,k B E B,k D J Q,k A Q R,k B G K,k E I F,k F T B,k G B K,k B F O,k E M F,k F B B,k E M K,k E I R,k E L S,k B S R,k F F M,k G K I,k G K L,k D F I,k D J G,k G G F]),
  ([N O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k D I D,k B A B,k B T F,k D B I,k B K O,k G G O,k D K O,k B A A,k B K Q,k G L O,k G L S,k B K D,k A M L,k E B L,k G J G,k G J M,k A O O,k B R K,k A J T,k E E D,k A M T,k D T E,k E L G,k B M E,k I B G,k F L Q]), ([P E J K,P G I K,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k I K D,k B B S,k B T F,k G G A,k B F L,k D E I,k A R A,k E D G,k A Q R,k A R F,k F I L,k E M D,k D J D,k E A I,k G G F,k D S Q,k E E R,k A D B,k B L G,k B M F,k D L G,k F J I])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P F J M,N E J M],[k A A B,k A A K,k A M G,k D B I,k A M I]), ([N B D F,N O Q R,N I K M,N E J Q,N A J M,P D E J,N D F G],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k A E K,k B L G,k A D S,k B A B,k G G A,k D A M,k D E I,k D J D,k G G O,k D L D,k E S A,k B A A,k B O J,k A D L,k G D J,k B Q E,k E R J,k F K B,k F S M,k G B M,k D G D,k D J F,k G R K,k G D K,k B O S,k F K T]),
  ([P A B D,N O Q R,N I K M,N E F G,N E J Q,N A J M,P B D F,P D E J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k D L D,k E S A,k A A D,k B A B,k G G A,k D A M,k D E I,k D J D,k G G O,k B A A,k A D L,k G D J,k B R K,k E R J,k E S O,k F S M,k G B M,k E Q F,k D J F,k G R K,k B O J,k G D K,k B O S,k F K B,k F K T,k D G D]), ([P D G L,N E M Q,P K O Q,N B J M,N F M O,N D F K],[k A A B,k A A J,k A A K,k A A O,k A A R,k B A B,k D E I,k F K I,k B A A,k A F T,k F T I,k F B M,k B R K,k A I G,k F D J,k F Q I]),
  ([P F K O,N E F M,N F M O,N B J K,N D G I,N G K O,N F J S,P F I K],[k A A B,k A A G,k A A J,k A A K,k I K D,k A T F,k G G A,k G O F,k G O D,k D D A,k D A B,k F B I,k F Q F,k B R Q]), ([N I O R,P A D E,N B F G,N A J M,P B D I,N F K O,N O Q R,N E F K,N F M Q,N E F M,N D G I,N D E I],[k A A B,k A A G,k A A K,k A A O,k D A B,k G G A,k D B J,k F Q E,k G J L,k B R Q,k D A Q,k E Q E,k F E M,k E S F]),
  ([N E F K,N D G I,N I K M,N A J M,P B D I,N O Q R,N F M Q,N G K O,N F J S,P F I K,N B J M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k A A F,k B A B,k D B I,k G G A,k B E R,k D B J,k D D E,k D E I,k D J B,k A S O,k B D S,k B A A,k B T S,k B E Q,k A F T,k B B L,k G M L,k F E G,k B R K,k D A A,k F B J,k E B O,k F D J,k G M J,k F Q J,k I K K,k B M B,k I K L,k E G D,k G R K,k A K Q,k G O S,k D A K,k G S J]), ([P M Q R,N O Q R,N A J M,N I K M,N E F G,N E J Q,N B J M,N G K O,P G I K,P B D F,P D E J,P J M Q,P Q R T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k B K J,k D G M,k I K I,k I B B,k B T F,k G G A,k D D R,k D E I,k G G O,k E D T,k E F G,k A F T,k F D R,k G D K,k G O I,k G O J,k I K J,k A K M,k B L I,k B L J,k F B L,k I K M,k A I A,k A L O,k F E D,k F S O,k G B M,k B S I,k A I F,k B L L,k B T I,k G R K,k B R Q,k E S E,k G D G,k D A B,k F E J,k F S R,k D A Q]),
  ([P G I K,P J M O],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K E,k A S I,k A A F,k B A B,k B T F,k D B I,k G G A,k D E I,k G G O,k B Q J,k B S E,k F O L,k B D S,k B A A,k A E B,k E D I,k I K F,k G G F,k B E R,k D J B,k D J D,k B G J,k E G F,k E O R,k E A S,k E J J,k G T Q,k F J J,k D J I,k A F T,k E D R,k B L S,k F B M,k I K G,k E F E,k I K I,k G J B,k G J E,k G J F,k G J G,k D K L,k I K O,k D J F,k B B B,k F S M,k G J D,k B B A,k B R K,k D B T,k E B M,k E B O,k E B T,k F B I,k G O E,k G O I,k B R Q,k D K J,k F Q I,k F Q F,k D Q G,k G Q A,k A I G,k F G I,k G R M,k B L I,k D A B,k F B G]), ([N F M O,N A J M,N I O R,N O Q R,N E F M,P I O Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B R M,k D B O,k I K Q,k B E D,k D D Q,k D F B,k D B I,k G G A,k D E I,k F Q I,k A S O,k G G O,k A A D,k E J J,k D F D,k B E B,k E B G,k E B K,k E B M,k E B O,k A O R,k A F T,k B D A,k D B Q,k D B F,k D B G,k G J G,k G M L,k F B M,k E D D,k F E I,k G J I,k G O B,k A I G,k A I J,k B M A,k B R R,k B R T,k D K M,k B L I,k B L J,k F Q G,k F E A,k D G M,k G J J,k D A O,k G O F,k I B M,k G Q F,k F R I,k F R J,k D A J,k B S D,k F E L,k E Q G,k E S F]),
  ([N B J M,P B D M,P M O Q,N M O R,P G L R,P Q S T,P J Q S,N A B D,P G I M,P A G I,P D G K],[k A A O,k E R O,k D G K,k D Q G,k F D T,k F G E,k B L I,k F O A]), ([N A J M,N O Q R,N I O R,P J M O,N E F M,P I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I K R,k B E D,k D D Q,k D F B,k D I F,k A A F,k B A B,k D B I,k G G A,k D J Q,k G G O,k B A S,k B E B,k G G Q,k B A A,k A M T,k B D A,k B O A,k B T R,k D B Q,k B Q E,k B R K,k E D D,k A D S,k D K Q,k E B G,k E B K,k E B L,k E B M,k E F M,k D B F,k G J G,k D E L,k G O F,k G O G,k G O I,k A K K,k A T B,k D F F,k D K M,k B Q R,k A K A,k G J K,k G J J,k B L K,k D F T,k I B O,k A E T,k E S M,k D I A,k B M G,k G K G,k B I B,k I K S,k D O S,k E Q R,k B M A,k E R Q,k G A Q,k E E B]),
  ([N A D E,P M O Q,N M O R,P G L R,P A G I,P G I M,N D E G],[k A A J,k E R Q,k B M A,k E E B,k G A Q]), ([N O Q R,N G I O,N I O R,N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k D G D,k B D L,k B O B,k D A B,k D B S,k I K Q,k B E D,k D D Q,k D F B,k D I F,k A A F,k B A B,k D B I,k D J Q,k G G O,k I K T,k B E B,k B B T,k E D D,k G Q J,k B A A,k A M T,k E A Q,k E A S,k D G I,k B R R,k B Q E,k B R K,k B I R,k D B D,k D B O,k D G K,k A D S,k D K Q,k E B G,k E B K,k B I Q,k E F M,k D B F,k F O O,k G J G,k D F F,k A K J,k G J K,k D K M,k G J J,k A K A,k D F T,k I B O,k B L K,k E R L,k D I A,k G K G,k I L A,k B I B,k E Q R,k D O S,k F D S,k I K S,k A E R]),
  ([P A J M,N K O S,P J M O,N L Q R,P F I K,N F J O,P O Q R],[k A A M,k A A O,k A A S,k A D M,k I K Q,k E B B,k G I K,k G I L,k D G T,k D F G,k I B K,k I D Q,k E A T]), ([P M O S,P E G L,N G I K,N F O Q,N K O S,P D E F,N B J M,N M O Q,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B I S,k B B O,k B B R,k B E D,k D D Q,k D I E,k D B I,k D J S,k B B M,k B D O,k B E B,k E B G,k I B Q,k E B M,k E B O,k E D B,k B D M,k D B F,k G Q E,k F R L,k B K S,k B D Q,k D G T,k D G R,k I D Q,k G M Q,k D F G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E G L,N B J M,P A B J,N F O Q,N G Q R,N G I K,N K O S,P D E F,N M O Q,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k I K B,k I L E,k B E D,k D D Q,k D I F,k D B I,k D J Q,k I B K,k B E B,k E B G,k I B I,k E B J,k D F G,k D B F,k D I A,k G I L,k B D T,k D Q B,k F R L,k F E R]), ([N B J M,N D E L,P B E F,P O Q R,N M O Q,P A B J,N G Q R,N G I K,P D E F,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A S,k B B R,k B E D,k D D Q,k D F B,k A A D,k D B I,k B A S,k D E M,k D G J,k B D O,k B E B,k E B G,k E B J,k E B M,k E O I,k B D M,k B T R,k D B Q,k D B F,k G O K,k D F E,k E D D,k A T B,k G M O,k B R R,k B S A,k I L F,k A I G,k A O T,k B L I,k G I K,k F D S,k F D T,k D Q B,k D F S,k F E R,k G M S,k F R K,k I B K,k D A E]),
  ([P A D E,N A J M,P B E F,P O Q R,N M O Q,N G Q R,N G I K,P D E F,P F M O],[k A A B,k A A G,k A A K,k A A F,k D B I,k D D M,k E Q R,k E S K,k I L G,k A B K,k A B L]), ([P O Q R,N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K Q,k B E D,k D D Q,k D I E,k A A F,k B A B,k D B I,k E O R,k B F L,k G G O,k B E B,k G G Q,k B A A,k D B M,k D D I,k D G J,k E O L,k A M T,k A O J,k A S K,k D F E,k B Q E,k B R K,k A M Q,k E B G,k E B J,k E B M,k D B F,k G M K,k G M O,k I B Q,k D B L,k I L D,k A S Q,k G M M,k I L I,k B M D,k F D I,k F D O,k A G E,k E J M,k G I K,k G I L,k D G T,k D F G,k I B K,k I D Q,k E J B]),
  ([P B J M,N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L J,k B E D,k D D Q,k D F B,k D I F,k A A F,k B A B,k D B I,k G G O,k E J J,k D J Q,k B E B,k G G Q,k B A A,k A M T,k B I R,k D B A,k D O S,k E J G,k D B Q,k A O J,k B M O,k B R K,k B I Q,k E D D,k A M Q,k E R B,k E B K,k E Q R,k D F F,k D B F,k B M A,k B M D,k G J J,k A I T,k I B O,k E E B,k D I A,k G A Q]), ([P F M O,P M O Q,N B J M,N A B D,P A G I,N F J Q,N K M Q,P D G I,P B D K,N F J T,N I M O,N F J S],[k A A A,k A A B,k A A O,k A A R,k A A S,k I K B,k I K D,k B B L,k G O G,k D I F,k G G J,k G J G,k G O I,k B A J,k D K M,k B F G,k B Q R,k D F T,k A S T,k G Q F,k A E T,k F D S,k B E J,k I B L,k A E R,k D J A,k D I A,k G K G,k I K S,k B I B]),
  ([N E F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K Q,k I L J,k I L K,k B E D,k D D Q,k D F B,k A A F,k B A B,k D B I,k G G A,k D E I,k A S O,k G G O,k D F D,k D J Q,k B E B,k G G Q,k B A A,k A F T,k A M T,k B D A,k B O A,k B T R,k D B Q,k A O J,k F B M,k B R K,k E D D,k A M Q,k D K Q,k E B G,k E B K,k E B M,k E B O,k B R R,k A I S,k D B F,k G M L,k B L K,k A T B,k F E I,k G J I,k B R T,k G J K,k I L L,k F Q F,k F Q G,k F Q I,k I L B,k D G M,k A I G,k G O D,k G J J,k B L I,k D F F,k F D S,k F E K,k I B M,k D A J,k G M T,k F R I,k D G B,k G O J]), ([N A B D,N D G L,N E J M,P D G I,N B E F,N B J M,P F I M,P I K M,N D F G],[k A A A,k A A B,k B L I,k B L G,k B E D,k F B A,k F D Q,k B E B,k F Q A,k B S R]),
  ([P A B D,N E M O,N D E F,P I K M,N E J M,N E J Q,P E I K,N O Q R,N F J S,P I O Q,N E M Q,N A J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k I K F,k B E D,k D F B,k E S A,k B A B,k G G A,k G G O,k G G F,k B E B,k F K T,k B A A,k B D A,k B T R,k B R K,k D M F,k E S O,k B O K,k F K D,k D G M,k F S T,k G G G,k F Q A,k B M M,k E Q I,k G O D,k B O S]), ([P M Q R,P I O Q,N F J S,N B J M,N F M O,N D E F,P F I M,N E J M,P D G I,P I K M,N D F G,N E J Q,P E I K,N O Q R,N A J M,P M O R,P J M R,P J M Q,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k I K B,k I K D,k A T D,k B G Q,k I B B,k D I F,k E D E,k B A B,k D E I,k B A A,k A F T,k A Q R,k B R K,k B L S,k B S E,k F E D,k D Q F,k E D T,k G D J,k G D K,k I L Q,k B L G,k I L O,k F D Q,k F D R,k F J O,k F J Q,k F K G,k I K J,k G D A,k G D E,k A T R,k I B O,k A T Q,k D I A,k F G B,k F M O]),
  ([N G I M,N I M O,N F J S,N B J M,N F M O,P J M Q,P J M O,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B D K,k D A A,k D F T,k D G A,k I K Q,k I L M,k B E D,k D I D,k A A F,k B A B,k D E I,k G G J,k G G O,k D G D,k B G K,k E A S,k E K F,k E M D,k G T Q,k B K K,k D F D,k F D J,k B E B,k G Q I,k B D S,k B A A,k A F T,k A M E,k A Q R,k B A Q,k G O A,k F J J,k F O T,k B R K,k B L S,k F D L,k B Q J,k B S E,k G J G,k E S O,k F E D,k B S B,k E D R,k D K L,k B L L,k E S Q,k F S M,k I L R,k B F J,k D G B,k B M Q,k F S J,k G M T,k A Q M,k E Q J,k D K E,k I B M,k B M G,k B I F,k D Q G,k D F F,k B I E,k F F T,k F S T,k D O F,k D G M,k G D J,k F K D]), ([N F M Q,N M Q R,P M O Q,N K Q S,N K O Q,P F I L,P J M O],[k A A A,k A A B,k A A G,k A A K,k I K B,k G L I,k D I F,k G G A,k D J L,k D F Q,k I B O,k I D R,k E O S]),
  ([P F M Q,P F I L,N F M O,P J M O,P A B J,N L M Q,N K M Q,P D F M,P B D F,P A D F],[k A A A,k A A B,k A A G,k A A K,k I K D,k E F Q,k F G A,k D I F,k G G A,k D K E,k I B L,k D Q G,k D F O,k G T Q,k G L E]), ([N L R S,N B J Q,P B D F,P D G L,N F O R,N O Q R,P F I L],[k A A S,k I K B,k D I A,k F M O,k G L K,k F G B]),
  ([N E J M,P B D F,P M O Q,N F J S,N K O Q,P J M O,P D G L,P A B J,N F M O,P D F M,P A D F,N D E F,P F I K,P G I M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k B I K,k B G J,k I K Q,k D O S,k F B S,k D I E,k D I F,k F O R,k B A B,k G G A,k E O R,k F J O,k G G O,k B D D,k B I G,k B A A,k B J I,k D K G,k F Q A,k B R K,k B J F,k B R E,k F E D,k D F G,k I M A,k B L L,k G M Q,k I L T,k B G R,k I B B,k B G Q,k D O F,k D Q F,k G D A,k I M B,k G M R,k I B O,k D F Q,k E O S,k I D R]), ([P E J M,N K O Q,N F M O,P J M O,P M O Q],[k A A A,k A A B,k A A S,k I K B,k I K D,k E M A,k D I F,k E M D,k I B O,k G L D,k D I A])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F M Q,P M O R,P D E J,P F K O,N B J Q,N D F G,P E F Q,P D F M],[k A A B,k A A J,k A A K,k I K D,k A O M,k F G A,k B A B,k F F T,k B L G,k B A A,k D L D,k B O F,k G D J,k F K A]), ([P G L R,N D F G,N B D G,P G K O,P E F O,P D E J,P J M Q,P Q R T,P F K O,P E F Q,P A B J,N F J S,P J M O,N O Q R,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K Q,k B A R,k D F A,k B E D,k D F B,k A A F,k A E E,k E D I,k B A B,k G G A,k G L D,k G L K,k B O I,k D F D,k D O S,k B E B,k G M I,k B D S,k A E D,k B A A,k B G K,k E A S,k G T Q,k E D A,k B D A,k G R T,k F O T,k B A Q,k E D R,k B R K,k B O K,k G G J,k B L T,k G K G,k F E D,k F Q K,k F K J,k D Q F,k B L L,k E S I,k I M F,k B S B,k G L F,k I B B,k I L R,k D O F,k D G D,k G D A,k G D J,k F K B,k E S A,k B L G,k B L I,k F G B,k F M O]),
  ([P B D F,N K O Q,N F J S,P M O Q,P J M O,N F M O,P G I M,N B J M,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k B G J,k I K Q,k I L M,k I M E,k F D Q,k B E D,k E E F,k B A B,k G G A,k G G E,k E O R,k G G O,k F D J,k B E B,k B A A,k A F T,k A Q R,k B J I,k D D L,k D E Q,k D G M,k D K G,k F D R,k B D A,k B S R,k B T R,k B R K,k B L S,k B S E,k B J F,k B M E,k F D S,k A O A,k B T K,k B O K,k A O I,k F K J,k I M G,k I M D,k B O M]), ([N K O Q,P G I M,N F J S,P J M O,N F M O,P M O Q,N B J M,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I L M,k B G J,k I M E,k I M I,k D I F,k F E F,k B A B,k G G E,k E O R,k G G O,k F D J,k F O R,k A D S,k A E I,k B A A,k A F T,k A Q R,k B J I,k D E Q,k D G M,k D K G,k A M S,k A G M,k B O F,k B Q E,k B L S,k B S E,k B J F,k F D O,k A G L,k F J M,k B S K,k B L G,k A O F,k D L D,k I M G,k D I A,k I B O,k E A Q,k G D I,k E S A,k F K A]),
  ([N E J M,N B D F,P E I K,N F J S,P J M O,N D E F,P K O Q,P M O Q,P G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k A D T,k F O R,k A A F,k B A B,k G G E,k E O R,k G G O,k E O D,k A O Q,k B D B,k B D D,k A F B,k A G M,k B Q A,k B A A,k A Q R,k A M S,k B J T,k A F A,k A G L,k G M K,k B Q E,k B S E,k D K K,k A E I,k B L G,k B J D,k D L B,k D L D,k D L F,k F S M,k F S S,k F S T,k B D E,k D F F,k D G D,k B I Q,k G D G,k I B M,k E A S,k G D J,k F J S,k G B S,k I L Q,k B O M,k G D K,k G L F]), ([N B D F,P K O Q,P J M O,N F M O,P M O Q,P E I K,N F J S,N D E F,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A S,k I K B,k I K D,k I K Q,k I M K,k B E D,k D A L,k D F B,k D I F,k B F L,k D T R,k E D I,k E M D,k B E B,k B M R,k F I L,k G L D,k E L Q,k B L G,k D I A,k D F F,k E R E,k I B I,k B O O,k G E S,k F M B,k D L Q]),
  ([P E J M,P F I K,N D E F,N F J S,P J M O,P K O Q,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K B,k I K D,k I K Q,k D I F,k E D I,k B M T,k G G A,k B F L,k E M D,k B S E,k G L D,k D T Q,k E L Q,k D I A,k A D E,k D F F,k I B I,k E K M,k G M O,k E M E,k B M L,k I D O,k G L E,k D F Q]), ([N M O R,P B E J,P J M O,P A B E,N F J S,P F I K,P K O Q,P E I K,N F M O,P F I L,N K M R],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K B,k I K Q,k G L E,k B I Q,k D I F,k G G A,k D J L,k D F F,k D F Q,k I B I,k F S T,k G M O,k D O E,k I D O,k I A O]),
  ([N I M O,N F J S,N B J M,N F M O,P J M O,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k B G J,k B E D,k A A F,k B A B,k E O R,k G G J,k G G O,k E O D,k D F D,k F D J,k B E B,k B A A,k I L S,k A M E,k B J T,k B Q M,k B T R,k A S K,k B R K,k B D B,k I M J,k F D L,k D K K,k F D S,k F E D,k B S B,k E K Q,k I M L,k A E J,k F D Q,k F D R,k B S R,k I M M,k F B T,k F I T,k F O R,k F Q A,k B L L,k B Q B,k I M O,k B G K,k E A S,k G T Q,k E S M,k B A Q,k D O D,k G J D,k G J E,k G J G,k G J J,k F S O,k B D E,k D K L,k D F F,k F K I,k D G D,k I B M,k B L I,k B M I,k I L R,k D L D,k G L F,k G B S]), ([P A B D,P D E J,P K O Q,P I K O],[k A A A,k A A B,k A A J,k B E D,k D D D,k D L B,k B E B,k D K S,k F S T,k B S B]),
  ([N E J M,P K O Q,P E F K,P I M O,P M O S,N K O R,P D F I,N B J M,N D E G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k D D Q,k A A F,k B E Q,k D E I,k G G O,k B D S,k A Q R,k F E D,k F O T,k B Q J,k B S E,k A G L,k B L L,k I M R,k B L G,k E E J,k F D R,k G R I,k B T I,k D O D,k F S O]), ([N F J S,N F M O,P J M O,N B J M,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K B,k I K D,k I K Q,k I L M,k I M Q,k B E D,k D A L,k D D Q,k D F B,k D I F,k B A B,k F D J,k A T O,k B E Q,k B E B,k G M I,k B A A,k A T I,k D B Q,k G R Q,k G R S,k G R T,k B R K,k B S R,k E D D,k G L D,k D I A,k I B I,k I B O,k I M S,k D T R,k E D I,k E I F,k G E S,k F I L,k F B B,k B L G,k D L Q,k E R E,k F M B,k B O O]),
  ([P A B D,N F M O,P J M O,P M O Q,P F J S],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B A G,k I K Q,k B E D,k D A L,k A A D,k B A B,k B T F,k B F L,k G G O,k B A I,k B E B,k B A A,k D M E,k F O B,k B A L,k B O F,k A M M,k B B Q,k D L D,k B S E,k F I S,k E L Q,k D T R,k G E S,k I M E,k D F F,k E R E,k D L Q,k B O O,k F M B]), ([P E J M,P J K S,N F M O,P B D F,N D E F,P A D F,P A B J,P M O S,P J M O,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K D,k D T S,k G E S,k I K Q,k I M E,k B E D,k D D Q,k D I F,k B M T,k B T F,k G G A,k B F L,k E M D,k A B E,k B M R,k B E B,k E R G,k A D E,k E L Q,k B S R,k D F F,k E K M,k G J J,k B M L,k D S T,k F F M,k G L E,k B G E,k D O R,k D F Q,k I D R]),
  ([P L R T,P D E Q,P E F K,N K Q S,N M S T],[k A A A,k A A B,k A A J,k A A O,k A A R,k A A S,k D I F,k G G O,k I D E,k I D R,k G E O,k E E E]), ([P E J Q,N E J M,N D E F,P B D F,N F M O,P F M S,P J M O,P J K S,P A B E],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k B R M,k B B Q,k I K Q,k B E D,k D D Q,k D I F,k B A B,k G G A,k D E I,k G G O,k D M R,k G B L,k D F D,k B E B,k B A A,k A Q R,k B Q E,k B M R,k B Q J,k B S E,k A B D,k D O D,k A I R,k D O T,k B G E,k B G S,k G T Q,k F D R,k B T Q,k G L D,k B M E,k E F T,k D I A,k I O D,k I B L,k D F Q,k D T K,k G L E,k G R G,k B M L,k D S L,k E K K,k B S R])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F K O,N L O Q,P M O Q,P D G I,P J M Q,N J S T,N A B D,N E J M,N B E F,N B J M,P I K M,N D F G,N K M Q],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k I K D,k B L G,k D F B,k B A S,k G G K,k G G O,k F D R,k A K I,k B T I,k F K I,k A K L,k I A S,k B L I,k I L O,k D B E,k E G B,k G G J,k G R T]), ([N F I M,P O Q S,P M O Q,P B D F],[k A A A,k A A B,k A A O,k A A R,k A A S,k B E D,k D D Q,k G G J,k G G O,k B E B,k G R S,k A T B,k E E K,k B S R]),
  ([N K R T,N M Q R,N F M O,N E J M,N B J M,N A B D,P M O Q,N L O Q,N J S T,P Q R T,N E J Q,P E F K,N G I K],[k A A A,k A A B,k A A J,k A A O,k A A R,k A A S,k D D F,k I K F,k B J R,k D F J,k B E D,k D I B,k D F D,k G G O,k G G M,k D G S,k B E B,k F Q B,k E B Q,k F E D,k F S M,k F O T,k B T R,k A G M,k A G L,k B L G,k I O F,k F D R,k F S O,k B M E,k B T M,k G A K,k B I D,k B I E,k D K E,k D K I,k E A Q,k I O G,k E S L,k I L O,k B S R,k F K K,k G L G,k D T B]), ([N F M O,P M O Q,N B J M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k B A G,k B G J,k I K Q,k I L M,k I M T,k B E D,k D F B,k D I F,k A A F,k B A B,k B T F,k D B I,k G G A,k E O R,k D E I,k G G O,k B A I,k D F D,k F D J,k B A E,k I O A,k B E B,k B D S,k B A A,k A M O,k A F T,k B A L,k B O A,k B T R,k B R K,k A M M,k B L S,k B B Q,k E Q K,k F E D,k E G F,k F J J,k B L G,k E F G,k F D R,k I A T,k B M E,k I O B,k F O T,k B L L,k I O E,k A R L,k F S M,k D S T,k G J G,k D K L,k I O F,k I B B,k F S O,k I O I,k B J K,k I D F,k B J M,k D F Q,k I B A,k G L D,k G L E,k D I A,k B Q B,k I B O,k F Q A,k E A Q,k I O G,k B S R,k E S L]),
  ([P I L R,N D F M,P D G L,P F I L,P E F M,P B D F,P D F Q,P D E Q,N J Q S,P O R T,N F J O],[k A A G,k A A J,k A A R,k I K B,k G K F,k A A F,k E K E,k I A A,k B J T,k E E E,k E G A,k D K K,k G O M,k G E R,k D I A,k F M M]), ([N E J M,P F I M,P M O Q,P J M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B G J,k I K Q,k I L M,k I O J,k B E D,k D I F,k A S J,k A A F,k G G A,k D E I,k B G I,k D F D,k F D J,k A O L,k D T M,k E G T,k E L E,k F S Q,k B E B,k A L S,k B D S,k A Q R,k A O K,k D K A,k B T R,k F D K,k F O T,k B Q J,k B S E,k A G L,k B L L,k A F M,k A I R,k D L B,k E D L,k E D R,k D O G,k A I D,k B L G,k I L O,k A M J,k E F M,k F D B,k B S R,k F Q A,k B M L,k I O K,k D F O,k D F Q,k I B I,k I B R,k G E Q,k G T T,k D O R]),
  ([N I L R,P B D F,P J M O,P A B E,P F I K,P I K O,P F M O,N O Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k I K B,k I L M,k D I F,k B T F,k G G A,k D J L,k D F Q,k I B I,k I B O,k I B R,k G E Q,k G J J,k E F E,k F F M,k G T T,k D O R]), ([P L R S,P Q S T,P D G K,P E F M,P F M O,N M Q S],[k A A A,k A A B,k A A J,k A A O,k I K D,k D I F,k E L E,k I B I,k I B L,k D G K,k G E Q,k F L T,k E E E]),
  ([P Q S T,P B D M,P M O Q,P A B E,P E J O,P D G L,N F J O,P D G K,P E F M,P F M O],[k A A G,k A A J,k A A R,k A A S,k I K B,k I K D,k B A F,k B B L,k G I O,k A A F,k E K D,k E L E,k E L I,k E D L,k B D S,k B J T,k I O O,k F J B,k D K K,k D I A,k F O A,k G K A,k F F O,k G E T,k D O R]), ([P B D F,P F I M,P J M O,N B J M,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k I K D,k I K Q,k I L M,k F D Q,k B G J,k I O J,k I O L,k B E D,k D F B,k A A F,k B A B,k B T F,k G G A,k G G O,k B G I,k D T M,k E F M,k E L B,k E L E,k A R G,k D T R,k E I F,k B E B,k G G Q,k B A A,k F D R,k E F B,k B I R,k B Q R,k D K A,k E R D,k B D A,k B O A,k B S R,k B T R,k A K K,k B M E,k B I Q,k E Q M,k E R I,k F B D,k A K A,k D F F,k B M G,k B L I,k B L K,k I O M,k A E T,k I O Q,k D K I,k D K M,k E K M,k G J J,k F M A,k F M F,k B M L,k D S T,k I O K]),
  ([P F I M,P M O Q,P J M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I L M,k I O J,k I O L,k I O R,k D F B,k D I F,k A A F,k B A B,k B M T,k E O D,k E L E,k E D I,k B A A,k E A K,k B J T,k D B A,k F I L,k B O F,k D K K,k B L G,k A K B,k F L S,k D L Q,k G E Q,k G E T,k I B I,k G K A,k D I A]), ([N B D F,N F J M,P I M O,P G K M,P M O Q,P F M O,P E J Q,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k B L G,k D I F,k A A F,k B A B,k D E I,k G G M,k G G O,k E O D,k D L B,k B A A,k I L M,k B J T,k B S E,k B O F,k D K K,k A Q R,k A K E,k F L S,k D L Q,k G E Q,k G E T,k I B I,k G K A,k D I A]),
  ([P M O Q,N B J M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I L M,k I O J,k I O S,k B E D,k D D Q,k D I F,k A A F,k B A B,k D E I,k G G O,k E O D,k A O L,k E L E,k F S Q,k G G J,k B E B,k A S S,k B A A,k A T B,k B J T,k A O K,k D G K,k A S K,k B S R,k D K K,k E E B,k F J D,k I O T,k E E J,k F B B,k F E E,k B S E,k E D R,k G R I,k G R J,k I B I,k G J Q,k D I A]), ([N F I M,P O S T,P G L Q,P B D F,P A B J,P O Q R,P A D F,P G L R],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k B E D,k D D Q,k A A F,k G G O,k G J Q,k E O D,k B E B,k A T B,k B J T,k B S R,k D K K,k D S K,k D S M,k G R F,k G S B,k D Q E,k G I B,k F E T]),
  ([P A B D,P I K Q,N F O Q,P B D F,P E F K,P O Q R,P F I K,P J M O,N L Q R,N K O S,P G L Q,P J M R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K Q,k B K A,k A A F,k B T F,k G G D,k G G O,k D F D,k B J T,k D M D,k E R D,k D K K,k G I K,k I L D,k D T T,k E B B,k E S O,k F Q A,k E T D,k E Q I,k F L G,k B O O]), ([P J O R,P D E J,P E F M,P G L R,P D G L,P O S T,P B D F,P F M O,P A B J],[k A A G,k A A J,k A A R,k A A S,k I K B,k I K D,k A A F,k E B S,k E D M,k B L B,k D Q D,k E K D,k F Q Q,k B G T,k F F A,k B J T,k B L T,k B I A,k F M M,k D K K,k D S B,k G B T])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N E J M,P O S T,P G L R,P E F M,P J M Q,P O Q R,P B D F,P F M O,P D G I,N B J M,N A B D,P I K M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k E L F,k A A F,k E B S,k B A B,k B Q K,k D E I,k E E G,k G G O,k E L E,k B D S,k I E A,k B A A,k A E O,k A F T,k A Q R,k F D R,k B I R,k F O T,k B E A,k B R K,k F E B,k B L S,k B Q J,k B S E,k B M E,k D K F,k B L T,k F E D,k B M J,k I Q B,k B L L,k I L O,k F M L,k I Q E,k F M R,k G A G,k A I M,k D T I,k E S R,k D S G,k G T O,k D Q R,k G E J,k G L F,k F M M,k F I A]), ([N M O S,P G L R,P J M O,P B D F,P F M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I K B,k I K D,k I K Q,k I L M,k I Q A,k B E D,k A A F,k B A B,k B T F,k B J A,k B Q S,k D E O,k D J E,k D K B,k I B K,k B K L,k A O L,k E B S,k D J Q,k B E B,k I E A,k B A A,k E E R,k B I T,k A F S,k F D R,k D F G,k B I R,k A O K,k E L J,k B T R,k B E A,k B R K,k G K A,k B L S,k B M E,k D K F,k G I G,k I Q B,k F D Q,k B S R,k I Q D,k I Q F,k A R E,k D T T,k G E L,k E M G,k A B E,k G I K,k D O Q,k F E O]),
  ([P G L R,P F M O,P J M O,P B D F,N B J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I K Q,k I L M,k I Q A,k I Q G,k B E D,k D F B,k D I E,k B A B,k B T F,k B A S,k E E G,k G G O,k D F D,k A O L,k E L E,k B I M,k D J Q,k B G M,k D T O,k E F O,k E I A,k G B R,k B E B,k B A A,k F D R,k A O B,k A O K,k I B F,k B G L,k B T R,k B M E,k B E A,k E F D,k A B Q,k G I K,k E M G,k A Q S,k A R E,k B S E,k D L D,k D S B,k I B D,k D K D,k E L G,k F L F,k B L I,k I L O,k E G B,k G I A,k G S A]), ([N F I M,N L Q R,P E F K,P E J S,P A D E,P J O S,N B J M,P B D F,P M O S,P F M O,N M O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A S,k E F O,k G M A,k D E E,k B E D,k D D Q,k B A B,k D A T,k D E I,k D E M,k D J Q,k B F I,k B E B,k B A A,k A K B,k A T B,k B M E,k B S R,k D S M,k D S O,k F B B,k G S B,k F E E,k G I B,k B S E,k D G T,k D R S,k D S B,k G S G,k I B D,k I B S,k F R Q,k B T K]),
  ([N J O Q,P Q R T,N O S T,P F I K,P I K O,N G I K,N D E F,N F J O,P I L Q],[k G I L,k G I M,k D F G,k B R E,k I D Q,k E K O]), ([N G L Q,P E J S,P O Q R,N O S T,P F I K,P I K O,N G I K,N D E F,N F J O,N L Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k D A G,k D G T,k G G A,k D F L,k I Q K,k E M G,k I B D,k F J R,k E D T]),
  ([P F M O,P B D F,N B J M,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k I Q A,k I Q I,k B E D,k D I E,k D I F,k B A B,k B T F,k B A S,k G G O,k A O L,k E B S,k E L E,k B I M,k D J Q,k D I A,k B E B,k B A A,k F D R,k A O B,k I B F,k B I L,k I B I,k B T R,k B R K,k B M E,k D F E,k B G M,k D T O,k E F O,k E L F,k G B R,k A B R,k B G L,k D S S,k I Q J,k A J M,k B S R,k I Q L,k G I K,k E M G,k A Q S,k F Q R,k B S E,k E Q J,k D S B,k B M I,k I B D,k F L F,k D K D,k E L G]), ([N I L Q,P B D F,P J M O,P G K M,N K O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k D I E,k B A B,k B T F,k G G A,k B A A,k D F L,k D F M,k A S K,k I B F,k I B Q,k I D J,k G M K,k I B A,k E F G]),
  ([P L Q R,P B D F,P E F I,P I K M,P I L Q],[k A A A,k A A B,k A A M,k B E D,k D D Q,k D I E,k G R R,k B E B,k I B Q,k E E K,k E K L,k B S R]), ([N J S T,N E J O,P Q R T,N D F K,P E F K,P I M O,N I J S,P O Q R],[k A A O,k G S G,k I B D,k I B S,k F R Q,k B T K]),
  ([P D F I,P Q R T,P E F K,N G K Q,P J O S,P M O S,N B J M,N M O Q,P B D F],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k B Q Q,k F D Q,k D D Q,k B I M,k D E I,k D E M,k D G J,k D J Q,k D J S,k E E G,k D E E,k E E K,k E E L,k F B B,k B I L,k F D R,k F E D,k B S Q,k G S Q,k E I G,k F E E,k B T G,k B K S,k F O S,k B S E,k D G R,k B L L,k E D O,k I Q R,k D O F,k G B O,k G B Q,k I D Q,k B T K]), ([P B D F,N B J M,P J M O],[k A A A,k A A B,k A A J,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k I Q A,k I Q M,k B E D,k D I E,k D I F,k G G O,k D F D,k F D J,k B I M,k D G J,k D J Q,k B A G,k G I S,k B E B,k G J A,k F D R,k B I L,k B D R,k B R K,k B T G,k D F E,k F E D,k E K S,k I Q O,k G I T,k B Q B,k I Q Q,k B E A,k D G T,k D I A,k I B I,k B G M,k B G L,k I Q S,k B S R,k F Q A,k A R I,k E M E,k I Q L]),
  ([N A B D,N B J M,N B D F,P A G I],[k A A A,k A A B,k A A K,k A A O,k A A S,k B L G,k D F B,k D E I,k F I M,k E Q K,k F E B]), ([P D E J,P E M O,P O Q T,N K Q S,P D F K,P A B D,P O Q R,P I K Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A S,k I K B,k B E D,k D D D,k D I F,k D L A,k D L D,k D L E,k B J Q,k B E B,k D K S,k G D L,k B S B,k F R S,k E B B,k E T B,k F L A,k D E T,k G L A,k B K S,k D I A,k G F F,k I B I]),
  ([P F J M,N B J M],[k A A B,k A A K,k A F Q,k B Q K,k A F R]), ([N M O S,N K Q R,P A B D,P O Q R,P D F K,P B G I,P E J M,N J O Q,N F J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I K B,k B J E,k B E D,k D F B,k D I F,k G G A,k D K B,k B I O,k B E B,k I B I,k D K F,k B D A,k D I A,k G K A,k G L A,k D T T,k G E L,k F L I,k E R F,k A S D,k D L M,k B L R,k A S B,k F L A,k D L S,k E A D,k F O I,k E T A,k F B O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P I K Q,N J O Q,N L M Q,P O Q R,P A B D,P J M O,P G K M,N F J M,P E J M,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I K Q,k E L T,k B E D,k D A L,k D D D,k D F B,k D K T,k G G A,k B I M,k B E B,k D K S,k F I L,k B D A,k B Q M,k B S B,k A J G,k E L L,k I R E,k B G M,k D T S,k G E K,k B G L,k E R E,k E R F,k D L M,k B O O,k B L R,k F L D,k F L J,k D M L,k F B O,k F O G,k D L S,k G F T,k D G Q,k D K D,k G I F,k E K G]), ([N D E J,P A B D,P I K O,P J M O,N L M Q,P O Q R,P G K M,N F J M,P D F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A S,k I K D,k I K Q,k B E D,k B S E,k D A L,k D I E,k B F L,k D E I,k B E B,k A R A,k A Q R,k E M G,k E M D,k I R F,k I B F,k D F G,k E L R,k I B K,k G I D,k D T S,k E M E,k D G T,k E R E,k I B S,k I D Q,k B O O,k G F Q,k F O F,k D L S]),
  ([P O S T,P M O S,N M O Q,P J M O,P A B D,N E J T],[k A A J,k E A T,k G F F,k E S A,k B S L]), ([P M O S,P A B D,N M O Q,P J M O,N E J T,N L Q R,N E J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K Q,k I L M,k I R I,k G D F,k B E D,k D D D,k D I E,k A A D,k G G A,k B I M,k D J B,k D J S,k G B R,k B E B,k D K S,k D F L,k B I L,k B K S,k G I S,k B S B,k G I T,k D F E,k B D R,k D G T,k B R E,k G D B,k D G R,k F Q A,k I D Q,k G D D,k D D T]),
  ([N B J M,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I R D,k I K Q,k I Q A,k I Q T,k B E D,k D D D,k D I B,k D I E,k B A B,k G G O,k B I M,k D G J,k D J Q,k D J S,k A D S,k B E B,k I B E,k B A A,k B I L,k B O A,k B O F,k B Q E,k D F E,k I R A,k D K S,k I R G,k B S B,k D L D,k D L E,k G B M,k I B Q,k I R J,k I B K,k D F G,k F S F,k G D D,k I R B]), ([P O Q R,P O S T,P J M O,N D E M,P F K Q,P A B D,P I K Q,P G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I R K,k B E D,k D D D,k D F B,k A A F,k A B A,k B A B,k B M T,k B Q K,k B T F,k E O R,k B F L,k A G E,k B E B,k D K S,k E M Q,k B A A,k B J S,k D G J,k E O L,k E J M,k B S B,k B E S,k G I K,k F R S,k D M D,k D L A,k B O F,k F K S,k I R G,k E S T,k F E Q,k D Q R,k D O Q,k F I D,k G E M,k D I Q]),
  ([N M O S,P A B D,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k I K B,k I K D,k I K Q,k I R K,k D I F,k A A F,k A B A,k A A D,k B A B,k B M T,k B Q K,k D D J,k D K B,k I B K,k B K L,k I B J,k I B I,k I E A,k B A A,k A F O,k D L F,k D F G,k B I R,k D I A,k B R K,k B S J,k D K F,k B E A,k G L A,k G L D,k A O A,k A O K,k D L G,k I R L,k D J Q,k D O G,k E A K,k E J A,k F F Q,k A F J,k G K A,k B K T,k G E T,k D O R]), ([P A B D,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k I K Q,k I R K,k I R M,k D I E,k A B A,k B A B,k B M T,k B T F,k D E I,k G G O,k E J J,k D O T,k B A A,k E A L,k B I R,k D G K,k A B B,k A B F,k B L S,k E Q O,k E Q Q,k B I Q,k F B Q,k F D A,k B O F,k D F F,k G E S,k D L Q,k F L Q,k F M E,k B I G,k D J Q,k I R G]),
  ([P E J M,P M O S,P J M O,N J O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k I K D,k B G M,k D T S,k E I G,k E J T,k E M E,k G D F,k I K Q,k I R K,k I R O,k G T G,k B E D,k D D Q,k D F B,k D I E,k B T F,k B F L,k E M D,k B G L,k B M R,k E J G,k B E B,k F I L,k A G Q,k I B F,k E L O,k D J Q,k B L G,k D F E,k E F D,k F B B,k G I K,k B S R,k I Q L]), ([P I K Q,N E F G,N A B J,N J O Q,N F J O,N E J O],[k A A A,k A A B,k A A J,k G I L,k F R S,k B E D,k D D D,k D D Q,k B E B,k B S B,k D B F,k E Q T,k E B G,k B L T]),
  ([P M O S,N J O Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k B G M,k G T G,k I K Q,k I R K,k I R Q,k B E D,k D D D,k D D Q,k D I E,k A A F,k B M T,k D B I,k G G A,k B F L,k D E I,k B G L,k D O T,k E J J,k E J K,k A F J,k B E B,k B D S,k A Q R,k A B J,k B L S,k I B F,k A F L,k F O T,k B S E,k E J D,k D F L,k A B F,k E D O,k D F E,k B L L,k F R T,k E G M,k B L M,k G I K,k G I M,k I R R,k D G T,k B L Q,k D F G,k I D Q,k E I D,k E I T,k B S B,k D B F,k E Q T,k E B G,k B L T]), ([N E J M,P E F K,P F K Q,P O Q R,N E F G,P E J O,P A D E,N A B J,P D G K,P G K M],[k A A B,k A A K,k A A M,k A A O,k F J A,k B L S,k D E I,k E S S,k F D A,k D Q R,k A B F,k F I B,k B L L]),
  ([P O Q R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L J,k I R K,k I R O,k B E D,k D F B,k D I E,k D I F,k A A F,k B A B,k B T F,k G G A,k E O R,k E O D,k A G E,k E J J,k B E B,k B A A,k D G J,k B J T,k E J M,k I B F,k B D A,k B O A,k B T R,k D K K,k I R S,k E Q K,k D K B,k I B I,k I B K,k A E S,k D I A,k E G I,k B E A,k G L A,k G L D,k F M G,k G I K,k A O L,k E B S,k B L G,k A M J,k B R K,k E E R,k F E O,k G K A,k E I Q,k D Q A,k F T M,k E R A,k B L T,k B M G,k I R T,k E I I,k G E L,k E Q M,k D O Q]), ([N M O S,P F I L,N M O R,P M O Q,P E J O,P B D M,P D G L,N F J O,P D G K,P E F M,P A B E,N O Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k D I F,k G G A,k D K B,k I B I,k B K T,k D F O,k I O Q,k G L E]),
  ([P E J M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K D,k A R G,k I K Q,k I L M,k I R K,k I R O,k I S A,k B E D,k D D Q,k D F B,k D I F,k E D I,k B A B,k B M T,k B Q K,k B T F,k G G A,k B F L,k D E I,k G G O,k E M D,k A R F,k D F D,k D J Q,k B E B,k B S E,k F I L,k B A A,k A F O,k D K A,k B G J,k D O S,k E I F,k E J G,k E J I,k F F R,k B D A,k B O A,k B T R,k E L Q,k B L G,k B G I,k A B J,k E Q M,k E R A,k F B D,k D F F,k A E Q,k F B B,k E F B,k D O G,k B M G,k B L I,k B S R,k F D E,k F D F,k B M E,k B L Q,k I S B,k B G M,k G E S,k B F Q,k D O R,k D K I,k G J J,k D S T,k B G E,k I A A,k I D R,k G K F,k D F Q]), ([P F I L,P B E F,P K O Q,P I K O],[k A A A,k A A B,k A A J,k A A K,k B E D,k D I D,k B A B,k D B I,k B E B,k B E M,k B A A,k A T A,k A T L,k G J J,k A T G,k E B K,k E G R,k B R K])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I K Q,k I L M,k I R K,k I S A,k I S D,k B E D,k D D D,k D D Q,k D I F,k A A F,k B M T,k E J J,k D J Q,k A F J,k B E B,k B D S,k B I R,k D O S,k E J G,k A F L,k F O T,k B I Q,k A B J,k A B F,k D F F,k B L L,k E G T,k G L D,k D I A,k I B O,k I S E,k B L Q,k A F D,k E I S,k E I B,k D B F,k B S B,k E B G,k E Q T,k B L T]), ([P I J M,P D F I,N A B D],[k A A A,k A A B,k A A G,k D D Q,k D F B,k E E I,k E K A,k B L G]),
  ([N B M O,N K O S,N I O R,P B E F,P D F I,P B D F],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K B,k I S F,k F F D,k D D Q,k B T F,k D B I,k A S O,k G G M,k A T T,k G J R,k E E I,k A S M,k E B I,k E E T,k D I A,k F F J,k G R A,k B R L,k A T M]), ([N F I K,N A B E],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I K B,k I K D,k I S F,k B E D,k D D Q,k D I F,k A B A,k B M T,k B T F,k D B I,k G G G,k G G M,k B E B,k E B I,k E R K,k E R M,k I K F,k B M S,k B S R,k E Q L,k I S G,k B E I,k D I M,k D I O,k E G G,k E I L,k F K Q,k F Q T,k B L G,k B L L,k B L T,k E E S,k E E T,k G Q K,k G Q T,k G R D,k I S I,k D Q L,k E J R,k E R R,k D D L,k D I S,k B S E,k E F B,k A Q S,k E I J,k E I K,k I B O,k G K D,k D I A]),
  ([P F K O,P M O Q,N I K O,P B E F],[k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k B A B,k D B I,k G G M,k B A A,k E B I,k B R K,k E G R,k F F I,k D J I,k E J R]), ([P D F I,P B E F,P F I K,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k D M A,k E E M,k E E O,k F B K,k A S R,k B T F,k D B I,k A S O,k E G J,k G G K,k G G M,k I S G,k D J B,k D J D,k F B B,k A S M,k E J E,k E B I,k E E T,k I K F,k I S K,k B L T,k G K Q,k G K R,k D G G,k D I A,k E E Q,k G R A,k A T M,k B R L,k F F J,k D Q L,k E J R,k E R R,k D E Q,k B S E,k E I E]),
  ([N O Q R,N F K O,N J M T,N J M S,N D F I,P B E F,N I O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k D E Q,k B F K,k D I F,k A J E,k A D S,k B Q K,k B T F,k D B I,k E G J,k G G K,k G G M,k B T D,k A F E,k B G B,k G T J,k G T K,k A J S,k E B I,k E E S,k I K F,k E I E,k B T I,k G K Q,k G K R,k A J R,k A G K,k B L T,k B F M,k B S E,k D G G,k D I A,k B R S,k A I K,k E R R,k I B L,k D S E,k F T K,k D K M,k D Q O,k I A E,k F G M,k F G Q,k G M F,k B R I]), ([N F K O,P B E F,N J M S,N D F I,N J M T,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k A S R,k D I E,k A D S,k D B I,k G G A,k G G K,k G G O,k G G M,k G T K,k E B I,k B T I,k G K R,k G K S,k E F J,k D I A,k B F A,k I B Q,k I S M,k D F L,k B J G,k G I R,k B R E,k B S T,k E G K,k G R A]),
  ([P O Q R,P B E F,P F I K,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I S L,k A S R,k D F B,k D I E,k D I F,k A A F,k B A B,k B M T,k B T F,k D B I,k G G A,k G G D,k G G O,k E O D,k G G M,k B A A,k B J T,k A J S,k E B I,k E E T,k E F A,k D K K,k B R K,k G T M,k I S O,k E F S,k E G Q,k F F I,k G L Q,k I B Q,k E J R,k D J A,k D F L,k D I M,k E F F,k E G K,k B R E,k G I M,k G I T,k A D J,k E F O,k A D K,k G T B,k I B I,k D F O,k G J T,k G K J,k G T A,k F G T,k D J K,k D Q R,k G L M,k A B M,k B O A,k E R S]), ([P I L R,P A D E,P B E J,P B M O,N F J O,P F I L,N F M O],[k A A B,k A A K,k A A R,k A A S,k I K D,k I S F,k G K F,k G L E,k G G K,k G G M,k E I K,k D Q L,k I K F,k A R A,k E R R,k B S E]),
  ([P B E F,P B D F,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K D,k I S F,k I S L,k I S Q,k D F B,k D I F,k B A B,k B Q K,k B T F,k D B I,k G G A,k E G J,k G G K,k G G M,k D J M,k B A A,k A F E,k A J S,k E B I,k E E T,k E F A,k E F M,k B L T,k B R K,k G T K,k I S O,k G G S,k B J F,k E G R,k F F B,k F F I,k I S K,k D I S,k E G L,k G G T,k E F B,k B R E,k B R G,k D F G,k I S R,k A T J,k D F O,k D F Q,k E G S,k I B O,k I D R,k E J O]), ([P E F G,P B E M],[k A A A,k A A B,k A A G,k A A R,k A A S,k I K D,k I S F,k D F B,k F Q T,k E K J,k E I L,k D I O]),
  ([N A B E],[k A A B,k A A J,k A A K,k A A R,k A A S,k I S F,k I S J,k B M T,k G G M,k E R M,k I S T,k B L L,k A D S,k I S S]), ([N O Q S,P F I R,P I R S,P B D F,P J K Q,P L R S],[k A A A,k A A B,k A A K,k A A R,k A A S,k I K D,k I S F,k I T A,k D I F,k B A B,k B T F,k D B I,k G G K,k G G M,k I B O,k B A A,k A J S,k D M O,k E E S,k E E T,k E F A,k F D D,k B Q E,k B F M,k G T K,k A B G,k I B L,k D O K,k E F Q,k F T I,k G J M,k B T I,k D K M,k D Q O,k I A E,k F G M,k G M F]),
  ([P F I L,P B D F,P L R T,P I R S,P L R S,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K D,k I S F,k I T A,k D I E,k D I F,k B A B,k B T F,k D B I,k G G A,k G G K,k E O D,k G G M,k I B I,k B A A,k D F K,k A J S,k D M O,k E E T,k E F A,k F D D,k E F O,k B Q E,k A B G,k D O I,k F R D,k B Q D,k G M D,k B F R,k I B Q,k I D E,k D F L,k D O O,k G I E,k G I T,k G T L,k I T B,k D Q J,k G T J,k F F E,k G I R,k G I M,k F F F,k I A G,k B T K,k I D R,k G D S]), ([P B D F,N I L R,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I S F,k I T A,k I S S,k A S R,k D I F,k B T F,k G G A,k G G K,k G G O,k D J L,k G G M,k B D J,k B T T,k D F Q,k I B I,k F D D,k D G G,k A B G,k D O I,k I T D,k B Q B,k B S T,k F R B,k A J J,k E E I,k F B B,k F B K,k E F I,k D I M,k A B F,k I I R,k E T G,k D J I,k E B E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P O Q R,P D I L,N B D F,P D G L,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k D I E,k A D S,k B A B,k G G A,k E B E,k E K I,k E M M,k G G O,k B A A,k F K Q,k F K E,k B Q E,k B L G,k D L J,k E T E,k G D R,k G E I,k I B Q,k F L E,k D F L]), ([N M O Q,N B D F,N I L R,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I K B,k I S F,k I T A,k D F B,k D I E,k D I F,k A D S,k B A B,k G G A,k D E M,k D J B,k D J L,k D I M,k B A A,k B Q O,k B T T,k D M T,k I B I,k E K A,k B Q E,k F D G,k F J G,k B Q I,k B L G,k D O I,k D L J,k F S G,k G D R,k D F L,k I B Q]),
  ([P O Q R,N I L R,N B D F,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k D A L,k G G A,k E B E,k E J R,k E K I,k G G K,k G G M,k B D J,k F F L,k F K Q,k I K F,k B D I,k A E I,k B L G,k B O M,k D K T,k I T F,k B S E,k B O R,k E T J,k E R E]), ([P D E M,P E J O,P L R S,P J O Q,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k D I F,k D L A,k D L I,k D L J,k G G K,k B S E,k G E F,k F T L,k I B O]),
  ([P A B D,P L R S,P D G I,P L R T,P E G I,N O Q R,N G L R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K D,k I S F,k D F B,k D I F,k B T F,k G G K,k G G M,k D M F,k A J S,k I K F,k B O M,k A J R,k D K T,k B S E,k F I L,k F J R,k E L Q,k I J F,k I D K,k I T J,k F J G,k F K E,k D I O,k E A B,k G F A,k G F R,k E R T,k D L Q,k D L S,k B O T,k A L D,k F M D,k F O J,k I B O]), ([N I L R,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k I K B,k I T A,k I T E,k D F B,k B A B,k G G A,k D E I,k D J L,k A A T,k A D S,k B A A,k B D J,k B T T,k D B R,k D F Q,k B Q E,k B D I,k D R I,k A M A,k I T G,k I T I,k I T K,k B L G,k A G L,k F I L,k F O M,k D R M]),
  ([P D F G,P B D M],[k A A A,k A A B,k A A G,k A A R,k A A S,k I K D,k I S F,k D F B,k F K Q,k E K A,k E G G,k D I O]), ([N K O Q,N F J Q,P L R S,P B D F,P F I K,N O Q R],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k I S F,k I T A,k I S S,k I T E,k D E Q,k D J I,k D K G,k D I F,k B A B,k B T F,k D J Q,k G G M,k I B O,k B A A,k A J S,k E E T,k F D D,k A B G,k D O G,k D Q J,k F R B,k F F F,k B Q B,k B M E,k G K J,k G O L,k G T S,k D T D]),
  ([P L R S,P D E M,P B D F,N O Q R,P E G I,P F I K],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K D,k I S F,k I T A,k I S S,k I T E,k A S R,k D F B,k D I F,k A E G,k B A B,k B T F,k E E G,k G G K,k G G M,k A E F,k B A A,k I J F,k E E S,k E E T,k B Q E,k B F T,k G R A,k G T K,k B F M,k E E I,k I B L,k D O K,k F T J,k G R G,k E F E,k I T O,k F T I,k G T J,k G K S,k G K T,k G R O,k B F A,k B Q B,k B T B,k F T E]), ([P D E M,N O Q R,P F I K,N A B D],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k A E G,k B A B,k B T F,k D B I,k G G A,k G G D,k D J Q,k G G K,k G G M,k A E F,k I T M,k B A A,k E E B,k A J S,k D M O,k E B I,k A B G,k B L G,k B Q E,k A G K,k E E S,k E E T,k B R Q,k G T K,k I J F,k I T Q,k E F B,k D I A,k G K D,k G K R,k G L K,k G T F,k A O E,k D O K,k E F Q,k F T I,k G L F,k D J I,k D K G,k D Q M,k F R B,k F R G,k F G L,k F G O,k B T R,k G K G,k F B A,k G T S,k B L I,k D O O,k F M O,k G D T]),
  ([N O Q R,N A B D,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k I T L,k I T R,k D F B,k A A F,k B T F,k D B I,k G G A,k G G D,k D E I,k D J Q,k G G K,k E O D,k G G M,k B D S,k B J T,k A J S,k E B I,k I K F,k F J E,k D K K,k A I L,k A G K,k B L G,k B S E,k B R Q,k E E S,k E F S,k F D D,k D O A,k G L Q,k D O G,k D O M,k B E G,k F K E,k B L I,k F B D,k B T R,k F R G,k G B E,k D J I,k D J K,k F T L,k D O K,k G T D,k G T E,k G J S,k D A I]), ([N L R S,P B D F,P O Q R],[k A A B,k A A K,k A A M,k A A R,k A A S,k I K B,k I S F,k I T A,k B A B,k B T F,k D B I,k B K G,k D I A,k G G M,k B A A,k B K I,k D M O,k E E T,k F D D,k B E A,k B Q E,k G T M,k A B G,k G I D,k G I K,k G T L,k F E O,k F F E,k G L A,k A B I,k D Q I,k D Q R,k F S E,k F G T,k D O I,k G K G,k G T B]),
  ([P I Q R,P B E M,P F I O,P E F I,N J M S,P Q R T,N O S T,N I J R],[k I T A,k G S L,k B E L,k G D M,k G T S,k D O O]), ([N A B D,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k I T L,k I T S,k A S R,k D F B,k D I E,k D I F,k A A F,k B M T,k B T F,k D B I,k G G A,k G G K,k E O D,k G G M,k E O L,k B J T,k A J S,k D M O,k E B I,k E R K,k B I J,k D K K,k I T M,k A G K,k B L G,k B R Q,k E E T,k E F A,k E F S,k F D D,k I T T,k G T M,k G L Q,k G Q R,k G R A,k I B I,k I B L,k B F R,k E E I,k D O I,k D O K,k I B Q,k F R F,k F T J,k B F F,k D I T,k G R E,k B E K,k E F D,k B T A,k G I J,k G I K,k G I M,k D G T,k B Q B,k F R B,k G R L,k I A D,k B K S,k J A A,k D G F,k B T D,k F S D,k G D O,k I E E,k D O O]),
  ([P D E M,P L R S,P F I K],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k A A S,k I S F,k I T L,k J A B,k D I F,k D I G,k A E G,k B T F,k G G K,k G G M,k D L J,k I B I,k B I I,k D M B,k I K F,k D M M,k D K T,k B S E,k G E D,k G E E,k G R L,k G J T,k F K R,k B O D]), ([P L R S,P O Q R,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k I S F,k I T L,k J A B,k J A D,k D F B,k A A F,k B T F,k G G A,k G G K,k G G M,k B D S,k A J S,k D M B,k F J E,k A J R,k A E K,k B O J,k F J G,k D I M,k G R A,k E M M,k D M J,k F K F,k B O T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D E M,P O Q R,P D F K,P F K O,P D G I],[k A A A,k A A B,k A A M,k I S F,k F K A,k D F B,k E M M,k F J G,k D I M]), ([P O Q R,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k I K B,k I S F,k J A B,k J A E,k D F B,k B A B,k G G A,k G G K,k G G M,k A A D,k B K G,k D I A,k I T T,k B A A,k E O L,k I K F,k B K I,k B O F,k B R K,k D K T,k B E A,k B S E,k F I L,k G I D,k G I Q,k A E K,k E L R,k B O J,k G L A,k J A F,k D L G,k D L J,k F S E,k G E I,k E B E,k F L A,k E T E]),
  ([P D E M,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k J A B,k J A D,k J A G,k A E G,k D B I,k G G A,k G G K,k G G M,k D L I,k D L J,k A A D,k D I A,k I T M,k I K F,k A G K,k D K T,k B R Q,k B S E,k I J F,k A R A,k F T G,k G E G,k G K D]), ([P G L R,P A B D,N O Q R,N D E M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k I K D,k I S F,k D D Q,k D F B,k A A F,k B A B,k B T F,k D B I,k G G A,k G G K,k E O D,k G G M,k A S E,k B D S,k B A A,k B K B,k A J S,k D M B,k I K F,k A L M,k F J E,k B E A,k A J R,k B O F,k A I L,k D K R,k A E K,k G I D,k B S E,k B R Q,k B O J,k E L Q,k E L R,k I J F,k F J G,k G K R,k G L A,k D I O,k A K G,k F K A,k F K S,k A K F,k E A B,k G F A,k E R T,k D L Q,k B O T,k F L M,k F L O,k F L R,k A L B,k D I Q,k G K D,k D K G,k F O K,k G F S,k D L S]),
  ([P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k I T L,k J A B,k J A G,k J A I,k D F B,k A A F,k B T F,k G G A,k G G M,k D J M,k J A J,k B D S,k D M B,k D I A,k F J E,k A E K,k B O J,k B O M,k F J G,k F K E,k D I O,k G R A,k A R T,k G F A,k F O E,k D L Q,k D L S,k F L M,k F M A,k D I Q,k D K L,k G F S]), ([N O Q R,N D E M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k J A K,k B E D,k D D Q,k D F B,k A A F,k B T F,k D E I,k G G K,k G G M,k B E B,k B D S,k I K F,k A T A,k B S R,k D B F,k F J E,k A I L,k A J D,k F J F,k A L J,k B S E,k D I O,k I J F,k A R A,k D O A,k A R K,k F B B,k F B D,k A R J,k B L G,k J A J,k B O M,k D I A,k F K E,k I T K,k A R S,k G F A,k D E D,k D L Q,k G R A,k F L M,k F M A,k F O E,k D I Q,k D K L,k D L S,k G F S]),
  ([N D E M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k J A K,k J A L,k B E D,k D D Q,k D F B,k A A F,k B M T,k D E I,k E O D,k G G M,k B E B,k B J T,k I K F,k B S R,k D K K,k A I L,k A J D,k F J F,k E A M,k B S E,k D I M,k G Q L,k D O A,k E M M,k F B D,k F J T,k F K E,k G I B,k B O L]), ([P A B D,N I J M,P L R S,P O Q R],[k A A B,k A A J,k A A K,k A A R,k A A S,k I S F,k J A M,k B T F,k D B I,k D I M,k G G M,k D L J,k D M B,k G D Q,k I T I,k G R A]),
  ([N I J M,P L R S,P O Q R,P I R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I S F,k I T A,k J A K,k J A M,k J A O,k B E D,k D D Q,k D I E,k B T F,k D B I,k A S O,k D I M,k G G M,k D D R,k A E G,k B E B,k A S M,k E B E,k E J R,k D M O,k I T M,k B S R,k B L G,k E E Q,k E E T,k F B B,k F F G,k G Q S,k G R A,k G T M,k E T F,k I B Q,k A T M,k B T O,k B Q F,k F R R]), ([P M O Q,P E J O,P D I K,P D G L,P L R S,N I J O,P A B D,P O Q R,N B D F],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I K D,k J A K,k J A M,k J A O,k I T F,k I T I,k A K R,k D L A,k E B E,k G G K,k D L J,k D L K,k G R E,k D M G,k B S E,k E T E,k G E G,k G E I,k G F J,k B O Q,k G E D,k F L B,k F L D,k G Q M,k D D T,k D G T,k I D Q]),
  ([N G L R,N E M O,P O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k I K B,k I S F,k I T A,k J A K,k J A M,k B E D,k D A L,k D D D,k D D Q,k D F B,k D I E,k D I F,k B A B,k D B I,k G G A,k G G O,k D I A,k G G M,k G G G,k A E G,k B E B,k B A A,k B D G,k I B I,k D M O,k I K F,k I T M,k B M S,k B S R,k D B F,k D G G,k B Q E,k A J B,k F R A,k J A Q,k D M S,k D T F,k E A J,k E E I,k I S G,k B Q G,k B M I,k G T M,k D K T,k D L J,k D L K,k D M G,k D M M,k B S F,k G D R,k G E A,k B O O,k I B Q,k J A R,k F L K,k F L L,k I T G,k D G T,k D D T,k G R E,k I D Q,k G F J]), ([N M O Q,P G L R,N E M O],[k A A A,k A A B,k A A J,k A A M,k A A S,k I S F,k I T A,k J A K,k J A M,k B E D,k D D D,k D I M,k G J O,k B E B,k D M S,k B S R,k B Q G,k I S G,k F S F,k D L J,k D E A,k G E B,k B J O]),
  ([P A B D,P G L R,P O Q R,N A M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k J A K,k J A M,k B E D,k D D D,k E T E,k B A B,k B T F,k G G M,k G J O,k D L J,k B E B,k D K S,k B A A,k D M B,k G E I,k B S B,k B O F,k G E B,k F L A,k B J O,k G L A,k B J Q]), ([N E M O,P O Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k I S F,k J A K,k J A M,k J A S,k B E D,k D I F,k B T F,k G G M,k A E G,k G J O,k J A T,k B E B,k I T M,k B E O,k E B E,k B S R,k J B A,k B L G,k I S G,k E E T,k I T T,k G R A]),
  ([P O Q R],[k A A A,k A A B,k A A J,k I S F,k J A K,k J A M,k J B B,k B E D,k D L G,k E E B,k B E B,k D I M,k B S R,k I S G]), ([N A B D],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k I T A,k J A K,k J A M,k J B D,k B E D,k D I F,k B T F,k G G M,k G G G,k A E G,k B E B,k A E F,k I T M,k B S R,k A B G,k B L G,k I S G,k E E S,k E E T,k D I O,k G Q K,k G R D,k D Q L,k F F D,k D E G,k G J R,k G R B,k D I A,k I B O])
]
private def rs14 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A J,k A A K,k A A R,k A A S,k I K B,k I K D,k I S F,k J A K,k J A M,k J B D,k J B E,k B E D,k D D D,k D B I,k G G M,k G G G,k A E G,k D L G,k D L I,k D L J,k A A D,k B E B,k D K S,k I K F,k I T M,k F Q T,k B R D,k B S B,k D K T,k A L I,k I I G,k B S E,k I J F,k A Q S,k F T G,k G E G,k I T J,k G K D,k D I A])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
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
  have he10 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N G L O,N B D F] := by by_contra hne; exact p12 ⟨(by cases hv : fn 5 9 11 <;> first | rfl | exact absurd ⟨N G L O, by simp, hv⟩ hne), (by cases hv : fn 1 2 4 <;> first | rfl | exact absurd ⟨N B D F, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N G L O] := ⟨N G L O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 9 11 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [N F G L] := ⟨N F G L, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 9 <;> first | rfl | exact absurd hv p14⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4.main
