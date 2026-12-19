import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2233 original clauses, 430
learned clauses, 13635 unit-propagation hints, max 93 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [N K M O,N F J M], [P K M O], [N E G I]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2T A B D E, .m3T A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D G, .m3F A B D M,
  .m1T A B E F, .m2F A B E F, .m1T A B E G, .m3F A B E G, .m3T A B E G, .m3T A B E I, .m1T A B F G, .m3T A B F G,
  .m3F A B G I, .m1F A B G J, .m1F A B J K, .m2F A B J M, .m2F A D E F, .m3F A D E M, .m3F A D F I, .m2F A D F J,
  .m3F A D F K, .m3F A D F M, .m3F A D F O, .m1F A D G I, .m3F A D J K, .m1F A D J M, .m3F A D J M, .m3F A D J O
]
private def sp1 : List (OrigSpec) := [
  .m1F A D M O, .m3F A D M O, .m3T A E F I, .m1F A E F J, .m2F A E F J, .m1F A F I J, .m3F A F I M, .m2F A F J M,
  .m3F A F J M, .m3F A F J O, .m2F A F M O, .m3T A G I L, .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3T B D E F,
  .m1T B D E G, .m2T B D E G, .m3T B D E G, .m1T B D E I, .m2T B D E I, .m3T B D E I, .m3T B D E J, .m1T B D F G,
  .m1F B D F I, .m2F B D F J, .m2T B D F J, .m3F B D F J, .m3T B D F J, .m1F B D F M, .m3F B D F M, .m1F B D F O
]
private def sp2 : List (OrigSpec) := [
  .m3F B D F R, .m2T B D G I, .m1F B D I J, .m3F B D J K, .m1F B D J M, .m3F B D J M, .m1F B D J O, .m3F B D J O,
  .m2T B D M O, .m3F B D M O, .m3T B D M O, .m1F B E F J, .m1T B E F J, .m3T B E F J, .m2F B E F M, .m3F B E F M,
  .m1F B E G I, .m2F B E G I, .m3F B E G I, .m1F B E I J, .m2F B E J O, .m3F B E J O, .m3F B E K M, .m2F B F G I,
  .m3F B F G I, .m2F B F G J, .m3T B F G K, .m1T B F G L, .m2F B F G M, .m1F B F I J, .m2F B F J M, .m3F B F J M
]
private def sp3 : List (OrigSpec) := [
  .m3T B G I L, .m3T B G I M, .m3T B G J L, .m3F B M O R, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m2F D E F I,
  .m3F D E F I, .m1F D E F J, .m1T D E F J, .m2F D E F J, .m3F D E F J, .m1F D E F K, .m2F D E F K, .m1F D E F M,
  .m1T D E F M, .m2F D E F M, .m3F D E F M, .m1F D E F O, .m2F D E F O, .m3F D E F O, .m2F D E F R, .m3F D E F R,
  .m2F D E F S, .m3F D E F S, .m2F D E G I, .m3F D E G I, .m2F D E G J, .m1F D E G O, .m1F D E I J, .m1F D E I M
]
private def sp4 : List (OrigSpec) := [
  .m1F D E J K, .m2F D E J K, .m1F D E J M, .m2F D E J M, .m3F D E J M, .m1F D E J O, .m2F D E J O, .m3F D E J O,
  .m1F D E K M, .m3F D E K M, .m1F D E K O, .m1F D E M O, .m2F D E M O, .m3F D E M O, .m1F D F G I, .m2F D F G I,
  .m3F D F G I, .m2T D F G L, .m1F D F I J, .m2F D F I O, .m3T D F I O, .m1F D F J K, .m2F D F J K, .m3F D F J K,
  .m3T D F J K, .m2F D F J M, .m3F D F J M, .m3T D F J M, .m1F D F J O, .m2F D F J O, .m3T D F J R, .m2F D F J T
]
private def sp5 : List (OrigSpec) := [
  .m1F D F K M, .m2F D F K M, .m3F D F K M, .m1F D F K O, .m3T D F K R, .m2F D F K T, .m3F D F K T, .m1F D F M O,
  .m2F D F M O, .m3F D F M O, .m3T D F M R, .m3T D F O R, .m3F D F O S, .m2F D G I K, .m1F D G I L, .m3T D G I L,
  .m2F D I K O, .m1F D J K M, .m3F D J K O, .m1F D J M O, .m2T D J M O, .m3F D J M O, .m3T D J M O, .m3T D J O T,
  .m2T D K M O, .m3T D K O T, .m3T D M O Q, .m3F D M Q R, .m2F D M R S, .m3F D M R S, .m3F E F G I, .m1F E F G L
]
private def sp6 : List (OrigSpec) := [
  .m2T E F G L, .m3T E F G L, .m1F E F I J, .m1T E F I L, .m2T E F I L, .m3F E F I L, .m3T E F I L, .m3T E F I O,
  .m2F E F J K, .m3F E F J K, .m1T E F J L, .m2T E F J L, .m3T E F J L, .m1F E F J M, .m1T E F J M, .m2F E F J M,
  .m3F E F J M, .m3T E F J M, .m2F E F K M, .m3F E F K M, .m2T E F M O, .m3F E F M O, .m3F E F M R, .m2T E F O Q,
  .m1F E G I J, .m3F E G I J, .m1F E G I K, .m1F E G I L, .m2F E G I L, .m3F E G I L, .m3F E G I Q, .m1F E G J K
]
private def sp7 : List (OrigSpec) := [
  .m1T E G K L, .m1F E G K Q, .m3T E G L Q, .m2T E I J K, .m3F E I J M, .m2T E I L Q, .m2T E J K L, .m3T E J K L,
  .m2F E J K M, .m3F E J K M, .m3F E J K O, .m2F E J M O, .m3F E J M O, .m2T E J O Q, .m3F E K L Q, .m2T E M O Q,
  .m3F E M O Q, .m3F E M O R, .m3F E M Q R, .m3F E O Q R, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K,
  .m1F F G I L, .m1F F G J K, .m2T F G J K, .m1F F G J L, .m1F F G J M, .m1T F G K L, .m3F F G K L, .m1F F G L Q
]
private def sp8 : List (OrigSpec) := [
  .m3T F G L R, .m2T F G Q R, .m1F F I J K, .m2T F I J K, .m1F F I J L, .m2T F I J L, .m1F F I J M, .m1F F I J O,
  .m3T F I J O, .m1F F I J Q, .m2F F I K O, .m2F F I L O, .m3F F I L O, .m2T F I L Q, .m3T F I L Q, .m2T F I L R,
  .m3T F I L R, .m3T F I O R, .m2T F J K L, .m3T F J K L, .m1T F J K M, .m2F F J K M, .m1F F J K O, .m2F F J K O,
  .m2T F J K O, .m3F F J K O, .m3T F J K O, .m1F F J K Q, .m3F F J K Q, .m2F F J K R, .m3F F J K R, .m3T F J K T
]
private def sp9 : List (OrigSpec) := [
  .m2F F J L M, .m2F F J L O, .m1T F J L T, .m1F F J M O, .m2F F J M O, .m3F F J M O, .m2F F J M R, .m3F F J M R,
  .m1F F J M T, .m2F F J O R, .m3T F J O T, .m2F F J Q R, .m3F F J Q R, .m2F F J R S, .m3F F J R S, .m3F F K L O,
  .m2T F K M O, .m3T F K M O, .m1F F K M Q, .m1F F K M S, .m1F F K M T, .m3T F K O R, .m3T F K O S, .m3T F K O T,
  .m2F F K R S, .m3T F L O Q, .m3T F L O R, .m3T F L O T, .m2F F L Q T, .m3T F L Q T, .m2F F M O Q, .m3F F M O Q
]
private def sp10 : List (OrigSpec) := [
  .m1F F M O R, .m2F F M O R, .m3F F M O R, .m2F F M O S, .m3F F M O S, .m1F F M O T, .m1T F M O T, .m3F F M O T,
  .m3T F M O T, .m3F F M Q R, .m3F F M Q T, .m1F F M R S, .m2F F M R S, .m2F F M R T, .m3F F M R T, .m1T F M S T,
  .m2F F M S T, .m3F F M S T, .m3T F M S T, .m3F F O Q R, .m3F F O Q T, .m2F F O R S, .m3F F O R S, .m2F F O R T,
  .m3F F O R T, .m2F F O S T, .m3F F O S T, .m3T F Q R T, .m3T F R S T, .m2T G I J K, .m3T G I J K, .m1F G I J L
]
private def sp11 : List (OrigSpec) := [
  .m2T G I J L, .m2F G I J M, .m3F G I J M, .m3F G I J Q, .m1T G I K L, .m2T G I K L, .m3T G I K L, .m2F G I K M,
  .m1T G I L O, .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m1T G I L R, .m2T G I L R, .m2T G I O Q, .m3T G I O Q,
  .m2T G I O R, .m3T G I O R, .m2T G I Q R, .m3T G I Q R, .m2T G I R S, .m3T G I R S, .m2T G J K L, .m3T G J K L,
  .m3F G J K M, .m1F G J L M, .m3T G J L Q, .m3F G K L O, .m2F G K L Q, .m3T G K O R, .m1T G K Q R, .m3T G K Q S
]
private def sp12 : List (OrigSpec) := [
  .m1T G L O Q, .m3T G L O Q, .m1T G L O R, .m3T G L O R, .m1T G L Q R, .m3T G L Q R, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m2T I J K M, .m3T I J K M, .m3T I J K O, .m1T I J K R, .m3T I J K R, .m1T I J L M, .m2T I J L O,
  .m2T I J L Q, .m1F I J M O, .m3T I J M O, .m1T I J M Q, .m2T I J M Q, .m3T I J M Q, .m2T I J M R, .m3T I J M R,
  .m3T I J M S, .m1T I J O Q, .m2T I J O Q, .m3T I J O Q, .m2T I J Q R, .m1T I K L M, .m1T I K L O, .m2F I K L O
]
private def sp13 : List (OrigSpec) := [
  .m2F I K L Q, .m2F I K L R, .m2T I K M O, .m3T I K M O, .m3T I K M R, .m2T I K O Q, .m2T I K O R, .m3T I L M O,
  .m1F I L O Q, .m2F I L O Q, .m2T I L O Q, .m3T I L O Q, .m1T I L O R, .m3T I L O R, .m2T I L Q R, .m3T I L Q R,
  .m2T I M O Q, .m3F I M Q R, .m2F I O Q R, .m3F I O Q R, .m1T J K L M, .m1T J K L O, .m3T J K L O, .m1T J K L R,
  .m1F J K M O, .m2T J K M O, .m3T J K M O, .m1F J K M R, .m2F J K M R, .m3F J K M R, .m2F J K M S, .m3F J K M S
]
private def sp14 : List (OrigSpec) := [
  .m2F J K M T, .m3F J K M T, .m1F J K O R, .m2T J M O Q, .m1F J M O R, .m2F J M O R, .m2T J M O R, .m3F J M O R,
  .m2F J M O S, .m3F J M O S, .m2F J M Q R, .m2T J M Q R, .m3F J M Q R, .m3F J M R S, .m1F J O Q R, .m1T J O Q R,
  .m2F J O Q R, .m3F J O Q R, .m2F J O R T, .m3F J O R T, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L Q S,
  .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2F K M O R, .m2T K M O R, .m3T K M O R, .m3T K M O S
]
private def sp15 : List (OrigSpec) := [
  .m1F K M Q R, .m2T K M R S, .m3F K M R S, .m2T K M R T, .m3F K M S T, .m2F K O Q R, .m3F K O Q R, .m2F K O R S,
  .m3F K O R S, .m2F K Q R S, .m2T K Q R S, .m3T K Q R S, .m2T K R S T, .m3T K R S T, .m1T L M O Q, .m2F L M O Q,
  .m1T L M O R, .m1T L M Q R, .m1F L O Q R, .m2F L O Q R, .m2T L O Q R, .m3F L O Q R, .m2T L O Q S, .m2T L Q R S,
  .m3T L Q R S, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m2F M O Q S, .m3F M O Q T, .m2F M O R S, .m3F M O R S
]
private def sp16 : List (OrigSpec) := [
  .m2F M O R T, .m3F M O R T, .m2F M O S T, .m1F M Q R S, .m2T M Q R S, .m2F M Q R T, .m2T M Q R T, .m3F M Q R T,
  .m1F M R S T, .m2F M R S T, .m2T M R S T, .m3F M R S T, .m3T M R S T, .m1F O Q R S, .m2F O Q R S, .m3F O Q R S,
  .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2T Q R S T,
  .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E L, .k5 A B D E Q
]
private def sp17 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F I, .k5 A B D I L, .k5 A B D M O, .k5 A B E F G, .k5 A B E F I, .k5 A B E G L, .k5 A B E G Q,
  .k5 A B E I L, .k5 A B E K L, .k5 A B F G L, .k5 A B F G Q, .k5 A B F I L, .k5 A B F I O, .k5 A B F K L, .k5 A B F M O,
  .k5 A B G I L, .k5 A B G I O, .k5 A B G I Q, .k5 A B G I T, .k5 A B G J L, .k5 A B G K L, .k5 A B G L Q, .k5 A B I L Q,
  .k5 A D E F G, .k5 A D E F J, .k5 A D E F L, .k5 A D E G L, .k5 A D E G Q, .k5 A D E I L, .k5 A D E K L, .k5 A D E L Q
]
private def sp18 : List (OrigSpec) := [
  .k5 A D F G L, .k5 A D F I L, .k5 A D F M O, .k5 A D G L Q, .k5 A D G L T, .k5 A D I L O, .k5 A D J K L, .k5 A E F G L,
  .k5 A E F G Q, .k5 A E F I L, .k5 A E F J L, .k5 A E F K L, .k5 A E F L Q, .k5 A E F L R, .k5 A E G K L, .k5 A E G L Q,
  .k5 A E I L Q, .k5 A E I O Q, .k5 A E J K L, .k5 A F G K L, .k5 A F G L Q, .k5 A F I L O, .k5 A F I O Q, .k5 A F J K L,
  .k5 A F J K O, .k5 A G I K L, .k5 A G I L Q, .k5 A G I O Q, .k5 A G J O Q, .k5 A G L O Q, .k5 A G L Q R, .k5 A G L Q S
]
private def sp19 : List (OrigSpec) := [
  .k5 A I J K L, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F O,
  .k5 B D E F Q, .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E G O, .k5 B D E G Q, .k5 B D E I L, .k5 B D E I O,
  .k5 B D E J K, .k5 B D E J L, .k5 B D E J Q, .k5 B D E K L, .k5 B D E K O, .k5 B D E M O, .k5 B D E M R, .k5 B D E O Q,
  .k5 B D F G L, .k5 B D F G Q, .k5 B D F I L, .k5 B D F I O, .k5 B D F I Q, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M
]
private def sp20 : List (OrigSpec) := [
  .k5 B D F J O, .k5 B D F J Q, .k5 B D F J R, .k5 B D F K L, .k5 B D F K O, .k5 B D F L Q, .k5 B D F L R, .k5 B D F M O,
  .k5 B D F M T, .k5 B D F O R, .k5 B D G I K, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q, .k5 B D G J L, .k5 B D G K L,
  .k5 B D G L O, .k5 B D G L Q, .k5 B D G L R, .k5 B D G L T, .k5 B D G O Q, .k5 B D G Q T, .k5 B D I J K, .k5 B D I K L,
  .k5 B D I L O, .k5 B D I L Q, .k5 B D I L R, .k5 B D I M O, .k5 B D J K L, .k5 B D M O Q, .k5 B E F G L, .k5 B E F G Q
]
private def sp21 : List (OrigSpec) := [
  .k5 B E F I L, .k5 B E F I O, .k5 B E F J K, .k5 B E F J L, .k5 B E F J O, .k5 B E F K L, .k5 B E F K O, .k5 B E F L Q,
  .k5 B E F L R, .k5 B E G J L, .k5 B E G K L, .k5 B E G L Q, .k5 B E I K L, .k5 B E I L Q, .k5 B E I L R, .k5 B E I O Q,
  .k5 B E J K L, .k5 B E J L Q, .k5 B E J O Q, .k5 B F G K L, .k5 B F G L Q, .k5 B F G Q R, .k5 B F I K L, .k5 B F I L Q,
  .k5 B F I L R, .k5 B F I O Q, .k5 B F J K L, .k5 B F J K O, .k5 B F L O Q, .k5 B G I J K, .k5 B G I J O, .k5 B G I K L
]
private def sp22 : List (OrigSpec) := [
  .k5 B G I K O, .k5 B G I K Q, .k5 B G I L O, .k5 B G I L Q, .k5 B G I L R, .k5 B G I L S, .k5 B G I M O, .k5 B G I O Q,
  .k5 B G I Q R, .k5 B G I R S, .k5 B G J K L, .k5 B G J L Q, .k5 B G J M Q, .k5 B G J O Q, .k5 B G L O Q, .k5 B G L Q R,
  .k5 B G L Q S, .k5 B G L Q T, .k5 B G L R S, .k5 B I J K L, .k5 B I J K O, .k5 B I L Q R, .k5 B J K O Q, .k5 B L O Q T,
  .k5 D E J K L, .k5 D F G L O, .k5 D F G L Q, .k5 D F G L R, .k5 D F I J K, .k5 D F I L Q, .k5 D F J K L, .k5 D F J K O
]
private def sp23 : List (OrigSpec) := [
  .k5 D F J M R, .k5 D F J O Q, .k5 D F J O R, .k5 D F K O R, .k5 D F K S T, .k5 D F L O Q, .k5 D F M O Q, .k5 D F M O R,
  .k5 D F M S T, .k5 D F O R S, .k5 D G I K L, .k5 D G I L Q, .k5 D G I O Q, .k5 D G I O R, .k5 D I J K L, .k5 D I J K O,
  .k5 D I L Q R, .k5 D J K L O, .k5 D J K M O, .k5 D J K O R, .k5 D K M O Q, .k5 D K O R S, .k5 D M O Q T, .k5 D M O R S,
  .k5 D M O R T, .k5 E F G K L, .k5 E F G L Q, .k5 E F G L R, .k5 E F G O Q, .k5 E F G Q R, .k5 E F G R S, .k5 E F I K L
]
private def sp24 : List (OrigSpec) := [
  .k5 E F I K Q, .k5 E F I L Q, .k5 E F I L R, .k5 E F I O Q, .k5 E F I O R, .k5 E F I Q R, .k5 E F I Q S, .k5 E F J K L,
  .k5 E F J K O, .k5 E F J M R, .k5 E F J O Q, .k5 E F K O Q, .k5 E F K O S, .k5 E F L O Q, .k5 E F L Q R, .k5 E F L R S,
  .k5 E G L O Q, .k5 E G L Q T, .k5 E G L R S, .k5 E I J K L, .k5 E I J K O, .k5 E I J M O, .k5 E I J M R, .k5 E I K M O,
  .k5 E I K O Q, .k5 E I K Q R, .k5 E I L O Q, .k5 E I L O R, .k5 E I L O T, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L Q T
]
private def sp25 : List (OrigSpec) := [
  .k5 E J K L O, .k5 E J K L Q, .k5 E J K M O, .k5 E J K O S, .k5 E J K Q R, .k5 E J K Q S, .k5 E J K R S, .k5 E J M O Q,
  .k5 E J O R S, .k5 E K Q R S, .k5 E L O R S, .k5 E L Q R S, .k5 E L R S T, .k5 E M O Q R, .k5 E M Q R S, .k5 E Q R S T,
  .k5 F G K S T, .k5 F G L Q R, .k5 F G L Q S, .k5 F G L R S, .k5 F I J K L, .k5 F I J K O, .k5 F I J M R, .k5 F I L O Q,
  .k5 F I L Q T, .k5 F I O R S, .k5 F J K L M, .k5 F J K L O, .k5 F J K L Q, .k5 F J K L R, .k5 F J K L S, .k5 F J K M O
]
private def sp26 : List (OrigSpec) := [
  .k5 F J K O Q, .k5 F J K O R, .k5 F J K O S, .k5 F J K R S, .k5 F J O Q T, .k5 F J O R S, .k5 F K M O Q, .k5 F K O Q S,
  .k5 F K O Q T, .k5 F K O R S, .k5 F K Q R S, .k5 F L O R S, .k5 F L Q R S, .k5 F L Q R T, .k5 F L R S T, .k5 F M O R S,
  .k5 F M R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G I J K O, .k5 G I J K R, .k5 G I J M O, .k5 G I J M R, .k5 G I J M S,
  .k5 G I K M O, .k5 G I K O Q, .k5 G I K O R, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K Q T, .k5 G I K R S, .k5 G I L M O
]
private def sp27 : List (OrigSpec) := [
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I L R S,
  .k5 G I L S T, .k5 G I O Q S, .k5 G I O Q T, .k5 G I O R S, .k5 G I Q R S, .k5 G I Q R T, .k5 G I Q S T, .k5 G I R S T,
  .k5 G J K O Q, .k5 G J K O R, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S, .k5 G J L O Q, .k5 G J L O R, .k5 G J L Q R,
  .k5 G J L Q T, .k5 G J L R S, .k5 G J M O Q, .k5 G J O Q S, .k5 G J Q R S, .k5 G K M O Q, .k5 G K O Q T, .k5 G K O R S
]
private def sp28 : List (OrigSpec) := [
  .k5 G K Q R S, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O R T,
  .k5 G L O S T, .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G L R S T, .k5 G O Q S T, .k5 G O R S T, .k5 G Q R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M R,
  .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S
]
private def sp29 : List (OrigSpec) := [
  .k5 I J K R T, .k5 I J L M O, .k5 I J L O Q, .k5 I J L O R, .k5 I J L Q R, .k5 I J L Q T, .k5 I J M O Q, .k5 I J M O S,
  .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M Q T, .k5 I J M R S, .k5 I J M R T, .k5 I J M S T, .k5 I J O Q S,
  .k5 I J O Q T, .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O Q,
  .k5 I K M O R, .k5 I K M O T, .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S, .k5 I K M R T, .k5 I K M S T, .k5 I K O Q S
]
private def sp30 : List (OrigSpec) := [
  .k5 I K O Q T, .k5 I K O R S, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M R S T,
  .k5 I O Q R T, .k5 I O R S T, .k5 I Q R S T, .k5 J M Q R S, .k5 J M R S T, .k5 J Q R S T, .k5 K M O Q S, .k5 K M O Q T,
  .k5 K M O R S, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 L M Q R S
]
private def sp31 : List (OrigSpec) := [
  .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M Q R S T, .k6 A B D F I J,
  .k6 A B D F J K, .k6 A B D F J M, .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F K T, .k6 A B D F L M, .k6 A B D F M O, .k6 A B D F M R,
  .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O R, .k6 A B D F O S, .k6 A B D F O T, .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T,
  .k6 A B D G I J, .k6 A B D I J M, .k6 A B D I K M, .k6 A B D J K M, .k6 A B D J M O, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T
]
private def sp32 : List (OrigSpec) := [
  .k6 A B D J O R, .k6 A B D J O S, .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D M O Q, .k6 A B D M O R, .k6 A B D M O S, .k6 A B D M O T,
  .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D O Q R, .k6 A B D O R S, .k6 A B D O S T, .k6 A B D R S T,
  .k6 A B E F J M, .k6 A B E F K M, .k6 A B E F M O, .k6 A B E F M R, .k6 A B E F M S, .k6 A B E F M T, .k6 A B E F Q R, .k6 A B E I J M,
  .k6 A B E J K M, .k6 A B E J O S, .k6 A B E J O T, .k6 A B E M R S, .k6 A B F J K M, .k6 A B F J M O, .k6 A B F J M R, .k6 A B F J M S
]
private def sp33 : List (OrigSpec) := [
  .k6 A B F J M T, .k6 A B F M O S, .k6 A B F M R S, .k6 A B G I J M, .k6 A B G J K M, .k6 A B K O Q R, .k6 A B M O Q R, .k6 A B M O R S,
  .k6 A B M R S T, .k6 A B O R S T, .k6 A D E F I J, .k6 A D E F J M, .k6 A D E F K M, .k6 A D E F M O, .k6 A D E F M R, .k6 A D E F M S,
  .k6 A D E F M T, .k6 A D E F R S, .k6 A D E F R T, .k6 A D E G I J, .k6 A D E J K M, .k6 A D E J M O, .k6 A D E K M S, .k6 A D E M O R,
  .k6 A D E M R S, .k6 A D F J K M, .k6 A D F K L M, .k6 A D F M Q R, .k6 A D I K M R, .k6 A D J K O R, .k6 A D K O Q R, .k6 A D M O Q R
]
private def sp34 : List (OrigSpec) := [
  .k6 A D M O R S, .k6 A D M O R T, .k6 A D M R S T, .k6 A D O Q R S, .k6 A D O R S T, .k6 A E F G I J, .k6 A E F M R S, .k6 A E F M R T,
  .k6 A E F M S T, .k6 A E F O R S, .k6 A E F R S T, .k6 A E G I J M, .k6 A E J K R S, .k6 A E J M O S, .k6 A E J M Q R, .k6 A E M O Q R,
  .k6 A F G I J M, .k6 A F J K M R, .k6 A F J K M S, .k6 A F J K M T, .k6 A F J K O R, .k6 A F J K Q R, .k6 A F J K R S, .k6 A F J L O R,
  .k6 A F J M O Q, .k6 A F J M O R, .k6 A F J M O S, .k6 A F J M O T, .k6 A F J M Q R, .k6 A F J M R S, .k6 A F J M R T, .k6 A F J M S T
]
private def sp35 : List (OrigSpec) := [
  .k6 A F J Q R S, .k6 A F M O Q R, .k6 A F M R S T, .k6 A F O Q R S, .k6 A F O R S T, .k6 A G I J M S, .k6 A G I J M T, .k6 A G I K M R,
  .k6 A J M R S T, .k6 A M O Q R S, .k6 A M O Q R T, .k6 A M O R S T, .k6 B D F G I J, .k6 B D F J K M, .k6 B D F J K O, .k6 B D F J M O,
  .k6 B D F J M R, .k6 B D F J M S, .k6 B D F J M T, .k6 B D F K M R, .k6 B D F M O Q, .k6 B D F R S T, .k6 B D I O S T, .k6 B D J K O R,
  .k6 B D J K O T, .k6 B D J O S T, .k6 B D K O Q R, .k6 B D M O Q R, .k6 B D M O R S, .k6 B D M Q R T, .k6 B D M R S T, .k6 B D O Q R S
]
private def sp36 : List (OrigSpec) := [
  .k6 B D O R S T, .k6 B E F G I J, .k6 B E F I J M, .k6 B E F I O R, .k6 B E F J K M, .k6 B E F J M R, .k6 B E F J M S, .k6 B E F J M T,
  .k6 B E F K M R, .k6 B E F L M R, .k6 B E F M Q R, .k6 B E F M R S, .k6 B E F R S T, .k6 B E G I J M, .k6 B E I J M S, .k6 B E I K M S,
  .k6 B E J K M S, .k6 B E J M O S, .k6 B E M O Q R, .k6 B E M O R S, .k6 B E M R S T, .k6 B E O Q R S, .k6 B F J K M R, .k6 B F J K M S,
  .k6 B F J K M T, .k6 B F J M O R, .k6 B F J M O S, .k6 B G I J M O, .k6 B G I J M Q, .k6 B G I J M R, .k6 B G I J M S, .k6 B G I J M T
]
private def sp37 : List (OrigSpec) := [
  .k6 B G I K M S, .k6 B J K M R S, .k6 B M O Q R S, .k6 B M O R S T, .k6 D E F G I J, .k6 D E F G I K, .k6 D E F I J M, .k6 D E F J K M,
  .k6 D E F J K Q, .k6 D E F J K R, .k6 D E F J M O, .k6 D E F J M R, .k6 D E F J M S, .k6 D E F J M T, .k6 D E F J O R, .k6 D E F J Q R,
  .k6 D E F J R S, .k6 D E F J R T, .k6 D E F K M R, .k6 D E F K M S, .k6 D E F K M T, .k6 D E F K O R, .k6 D E F K O S, .k6 D E F K R S,
  .k6 D E F M O Q, .k6 D E F M O R, .k6 D E F M O S, .k6 D E F M O T, .k6 D E F M Q R, .k6 D E F M R S, .k6 D E F M R T, .k6 D E F M S T
]
private def sp38 : List (OrigSpec) := [
  .k6 D E F O Q R, .k6 D E F O R S, .k6 D E F O S T, .k6 D E F Q R T, .k6 D E F R S T, .k6 D E G I J M, .k6 D E G I J O, .k6 D E G I J R,
  .k6 D E G I K M, .k6 D E G I L M, .k6 D E G J K M, .k6 D E G J L M, .k6 D E G J M R, .k6 D E I K M T, .k6 D E I K Q R, .k6 D E J K M R,
  .k6 D E J K M S, .k6 D E J K M T, .k6 D E J K O R, .k6 D E J K O S, .k6 D E J K Q R, .k6 D E J K R S, .k6 D E J L O R, .k6 D E J M O Q,
  .k6 D E J M O R, .k6 D E J M R S, .k6 D E J O R T, .k6 D E K L Q R, .k6 D E K M Q R, .k6 D E K M R T, .k6 D E K M S T, .k6 D E K O Q R
]
private def sp39 : List (OrigSpec) := [
  .k6 D E M O Q R, .k6 D E M O R S, .k6 D E M O R T, .k6 D E M Q R T, .k6 D E M R S T, .k6 D E O Q R S, .k6 D E O Q R T, .k6 D E O R S T,
  .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I K M, .k6 D F G J K M, .k6 D F I K M R, .k6 D F I K O R, .k6 D F J K M Q, .k6 D F J K M R,
  .k6 D F J K M S, .k6 D F J K M T, .k6 D F J K O R, .k6 D F J K O S, .k6 D F J K Q R, .k6 D F J K R S, .k6 D F J L O R, .k6 D F J L Q R,
  .k6 D F J M O Q, .k6 D F J M O R, .k6 D F J M O S, .k6 D F J M O T, .k6 D F J M Q R, .k6 D F J M R S, .k6 D F J M R T, .k6 D F J M S T
]
private def sp40 : List (OrigSpec) := [
  .k6 D F J O Q R, .k6 D F J O R S, .k6 D F J O R T, .k6 D F J O S T, .k6 D F J Q R T, .k6 D F K L Q R, .k6 D F K M Q R, .k6 D F K M R S,
  .k6 D F K O Q R, .k6 D F K O R S, .k6 D F K R S T, .k6 D F M O Q R, .k6 D F M O R S, .k6 D F M O R T, .k6 D F M O S T, .k6 D F M Q R T,
  .k6 D F M R S T, .k6 D F O Q R S, .k6 D F O R S T, .k6 D G J K M R, .k6 D G J K M T, .k6 D I K M R T, .k6 D J K M R S, .k6 D J K M R T,
  .k6 D J K O Q R, .k6 D J O Q R S, .k6 D K O Q R S, .k6 D M O Q R S, .k6 D M O Q R T, .k6 D M O R S T, .k6 E F G I J M, .k6 E F G I J Q
]
private def sp41 : List (OrigSpec) := [
  .k6 E F G I J R, .k6 E F G I K M, .k6 E F G I K R, .k6 E F G I L M, .k6 E F G I M R, .k6 E F G I O R, .k6 E F G I Q R, .k6 E F G J K M,
  .k6 E F I J M S, .k6 E F I O Q R, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T, .k6 E F J K O R, .k6 E F J K R S,
  .k6 E F J L O R, .k6 E F J L Q R, .k6 E F J M O R, .k6 E F J M R S, .k6 E F J Q R S, .k6 E F J Q R T, .k6 E F K L Q R, .k6 E F K O Q R,
  .k6 E F M O Q R, .k6 E F M O R S, .k6 E F O Q R S, .k6 E F O R S T, .k6 E G I J M O, .k6 E G I J M Q, .k6 E G I J M R, .k6 E G I J M S
]
private def sp42 : List (OrigSpec) := [
  .k6 E G I J M T, .k6 E G I J O R, .k6 E G I J Q R, .k6 E G I K M R, .k6 E G I K M S, .k6 E G I K M T, .k6 E G I K O R, .k6 E G I L O R,
  .k6 E G I L Q R, .k6 E G I O R S, .k6 E G J K M R, .k6 E G J K M T, .k6 E G J M O R, .k6 E G K M R S, .k6 E G L O Q R, .k6 E G L Q R T,
  .k6 E G O Q R S, .k6 E G O Q R T, .k6 E I L O Q R, .k6 E I L Q R T, .k6 E J K M Q R, .k6 E J K M Q S, .k6 E K L O Q R, .k6 E K L Q R T,
  .k6 E K O Q R S, .k6 E M O Q R S, .k6 E M O Q R T, .k6 E M O R S T, .k6 F G I K M R, .k6 F G I K R S, .k6 F G I L Q R, .k6 F G K L O R
]
private def sp43 : List (OrigSpec) := [
  .k6 F G K L Q R, .k6 F G K O Q R, .k6 F I K M Q R, .k6 F I K O R S, .k6 F I L O Q R, .k6 F I L Q R T, .k6 F I L R S T, .k6 F I M O Q R,
  .k6 F I M O R S, .k6 F I M Q R T, .k6 F I O R S T, .k6 F J K M Q R, .k6 F J K M Q S, .k6 F J K M Q T, .k6 F J K M R S, .k6 F J K M R T,
  .k6 F J K M S T, .k6 F J K O Q R, .k6 F J K O R S, .k6 F J K R S T, .k6 F J L O R S, .k6 F J M O Q R, .k6 F J M O R S, .k6 F J M O R T,
  .k6 F J M O S T, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J M R S T, .k6 F J O Q R S, .k6 F J O Q R T, .k6 F J O Q S T, .k6 F J O R S T
]
private def sp44 : List (OrigSpec) := [
  .k6 F K L O Q R, .k6 F K L Q R S, .k6 F K L Q R T, .k6 F K L R S T, .k6 F K O Q R S, .k6 F K O R S T, .k6 F M O Q R S, .k6 F M O Q R T,
  .k6 F M O Q S T, .k6 F M O R S T, .k6 I J M R S T, .k6 I K M R S T, .k6 J K M R S T, .k6 J L O Q R S, .k6 J L O R S T, .k6 J M O Q R T,
  .k6 J M O R S T, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K L O R S T, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B F, .j44 A I D F B E,
  .j44 A J B D G I, .j44 A J B E G I, .j44 A J D E B G, .j44 A J D F B G, .j44 A J D F G I, .j44 A J E F B G, .j44 A J E F G I, .j35 A J B E F I
]
private def sp45 : List (OrigSpec) := [
  .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I, .j35 A J D F G I, .j35 A J F B D I, .j35 A J F B E I, .j35 A J F B G I, .j35 A J F E G I,
  .j44 A L J K E F, .j44 A M B D F J, .j35 A M B E F I, .j35 A M B E F J, .j35 A M D B D F, .j35 A M D B D J, .j35 A M D B E F, .j35 A M D B E J,
  .j35 A M D B F I, .j35 A M D B F J, .j35 A M D B G J, .j35 A M D B J K, .j35 A M D E F J, .j35 A M D E F K, .j35 A M D F J K, .j35 A M D G I J,
  .j35 A M D G J K, .j35 A M E B F J, .j35 A M E D F K, .j35 A M F B D J, .j35 A M F B G J, .j35 A M F D E K, .j44 A O D M G L, .j35 A O B F J M
]
private def sp46 : List (OrigSpec) := [
  .j35 A O D B E F, .j35 A O D D F M, .j35 A O D E F M, .j35 A O D E J M, .j35 A O D F J M, .j35 A O F B D J, .j35 A O M B D F, .j35 A O M B D I,
  .j35 A O M B D J, .j35 A O M B E J, .j35 A O M B F I, .j35 A O M D E F, .j35 A O M D F I, .j35 A O M D I K, .j35 A O M D J K, .j35 A O M E F K,
  .j35 A O M E G L, .j35 A O M F J K, .j35 A O M F J L, .j35 A O M G I K, .j44 B I D E F G, .j44 B I D F E G, .j44 B J D E E I, .j44 B J D E F I,
  .j44 B J D E G I, .j44 B J D F E I, .j44 B J D F G I, .j44 B J E F G I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B J F E G I
]
private def sp47 : List (OrigSpec) := [
  .j44 B K D E F J, .j44 B K D E G I, .j44 B K I J E J, .j44 B L E J G I, .j44 B L G I E G, .j44 B L J K E I, .j44 B M D E E F, .j44 B M D E F J,
  .j44 B M D E G J, .j44 B M D E G K, .j44 B M D E I J, .j44 B M D E J K, .j44 B M D F E J, .j44 B M D F G J, .j44 B M D F G K, .j44 B M D J G K,
  .j35 B M D D F J, .j35 B M D E F J, .j35 B M D E F K, .j35 B M D E G K, .j35 B M D E J K, .j35 B M D F J K, .j35 B M D G I J, .j35 B M D G I K,
  .j35 B M E F J K, .j35 B M E G I J, .j35 B M F E J K, .j35 B M J F J K, .j44 B O D E F J, .j44 B O D M G L, .j44 B O D M I L, .j35 B O D E F M
]
private def sp48 : List (OrigSpec) := [
  .j35 B O D E J M, .j35 B O D F J K, .j35 B O D F J M, .j35 B O E F J M, .j35 B O K D I L, .j35 B O M D F L, .j35 B O M D I K, .j35 B O M D I L,
  .j35 B O M D J K, .j35 B O M E F I, .j35 B O M E F J, .j35 B O M E F L, .j35 B O M E J K, .j44 B R D E L O, .j35 B R D E F M, .j35 B R D E J O,
  .j35 B R D F J M, .j35 B R M D I O, .j35 B R M D J K, .j35 B R O F J M, .j44 B T F O D F, .j35 D J E E G I, .j35 D J E F G I, .j35 D J F E F I,
  .j35 D J F E G I, .j35 D J F F G I, .j35 D K J E F I, .j35 D K J E G I, .j35 D K J F G I, .j44 D L F K E F, .j44 D L F K E I, .j44 D L F K G I
]
private def sp49 : List (OrigSpec) := [
  .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I, .j44 D M F J I K, .j35 D M E F J K, .j35 D M F E F K,
  .j35 D M F E I J, .j35 D M F E I K, .j35 D M F E I L, .j35 D M F E J K, .j35 D M F E J L, .j35 D M F E K L, .j35 D M F F J K, .j35 D M F G I J,
  .j35 D M F G I K, .j35 D M J E F J, .j35 D M J F J K, .j44 D O F K E J, .j44 D O F K G I, .j44 D O F K I L, .j44 D O F M E F, .j44 D O F M E J,
  .j44 D O F M E K, .j44 D O F M F J, .j44 D O F M G I, .j44 D O F M G L, .j44 D O F M I K, .j44 D O F M I L, .j44 D O F M J K, .j44 D O J K E L
]
private def sp50 : List (OrigSpec) := [
  .j44 D O J K F G, .j44 D O J K F L, .j44 D O J M E K, .j44 D O J M I L, .j44 D O K M J K, .j35 D O E E F M, .j35 D O E F J K, .j35 D O E F J M,
  .j35 D O F E F M, .j35 D O F E J K, .j35 D O F E J L, .j35 D O F E J M, .j35 D O J E I K, .j35 D O J F I K, .j35 D O J F J K, .j35 D O K E J L,
  .j35 D O K F I L, .j35 D O M E F I, .j35 D O M E F J, .j35 D O M E F K, .j35 D O M E F L, .j35 D O M E F M, .j35 D O M E G I, .j35 D O M E G K,
  .j35 D O M E G L, .j35 D O M E I J, .j35 D O M E I K, .j35 D O M E I L, .j35 D O M E J K, .j35 D O M E J L, .j35 D O M E K L, .j35 D O M F G I
]
private def sp51 : List (OrigSpec) := [
  .j35 D O M F G K, .j35 D O M F G L, .j35 D O M F I K, .j35 D O M F I L, .j35 D O M F J K, .j35 D O M F J L, .j35 D O M F J M, .j35 D O M G I J,
  .j35 D O M G I K, .j35 D O M G I L, .j35 D O M G J K, .j35 D O M G J L, .j44 D Q F I E L, .j44 D Q F M G K, .j44 D Q F M I L, .j44 D Q F M J K,
  .j44 D Q F O E F, .j44 D Q F O E K, .j44 D Q F O G K, .j44 D Q F O G L, .j44 D Q F O I K, .j44 D Q F O I L, .j44 D Q I K E L, .j44 D Q I O E L,
  .j44 D Q J O E K, .j44 D Q J O F G, .j44 D Q J O F L, .j44 D Q J O G K, .j44 D Q J O G L, .j44 D Q J O I K, .j44 D Q M O E M, .j44 D Q M O F I
]
private def sp52 : List (OrigSpec) := [
  .j44 D Q M O G I, .j44 D Q M O I J, .j44 D Q M O I L, .j35 D Q J E G I, .j35 D Q M E G I, .j35 D Q M F I K, .j35 D Q M F J K, .j35 D Q M F J M,
  .j35 D Q O E F J, .j35 D Q O E J K, .j35 D Q O E J M, .j35 D Q O F J K, .j44 D R F L E Q, .j44 D R F M G Q, .j44 D R F O G L, .j44 D R F O I L,
  .j44 D R I K E L, .j44 D R I K E Q, .j44 D R I L E Q, .j44 D R I O E Q, .j44 D R J O F G, .j44 D R J O F L, .j44 D R J O G L, .j44 D R J O I K,
  .j44 D R M O F G, .j35 D R F E F O, .j35 D R F E F Q, .j35 D R F E I K, .j35 D R F E J M, .j35 D R F E J O, .j35 D R F E J Q, .j35 D R F E K M
]
private def sp53 : List (OrigSpec) := [
  .j35 D R F E M O, .j35 D R F I K M, .j35 D R F I K O, .j35 D R F I L M, .j35 D R F I L O, .j35 D R F I L Q, .j35 D R F J K M, .j35 D R F J K O,
  .j35 D R F J M O, .j35 D R F J M Q, .j35 D R F J O Q, .j35 D R F M O Q, .j35 D R M E F I, .j35 D R M E F J, .j35 D R M E F K, .j35 D R M E F O,
  .j35 D R M E I K, .j35 D R M E I O, .j35 D R M E I Q, .j35 D R M E J K, .j35 D R M E J O, .j35 D R M E J Q, .j35 D R M E K O, .j35 D R M F I K,
  .j35 D R M F I O, .j35 D R M F I Q, .j35 D R M F J K, .j35 D R M F J O, .j35 D R M F K O, .j35 D R M F K Q, .j35 D R M F O Q, .j35 D R M G I J
]
private def sp54 : List (OrigSpec) := [
  .j35 D R M G I K, .j35 D R M J K O, .j35 D R M J O Q, .j35 D R O E F J, .j35 D R O E F M, .j35 D R O E J K, .j35 D R O E J M, .j35 D R O F J K,
  .j35 D R O F J M, .j35 D R O F J Q, .j35 D R O J M Q, .j35 D S F E F R, .j35 D S F E M O, .j35 D S F I K M, .j35 D S F I K O, .j35 D S F I K R,
  .j35 D S F I L O, .j35 D S F J K R, .j35 D S F J M O, .j35 D S F J M R, .j35 D S F O Q R, .j35 D S M F I O, .j35 D S M F I Q, .j35 D S M F I R,
  .j35 D S M F J R, .j35 D S M F K R, .j35 D S M J K R, .j35 D S O E J M, .j35 D S O E M R, .j35 D S R E M Q, .j35 D S R I K Q, .j35 D S R I L Q
]
private def sp55 : List (OrigSpec) := [
  .j35 D S R M O Q, .j44 D T F M M O, .j35 D T F O R S, .j35 E K J F G I, .j44 E L F J G I, .j44 E L F K G I, .j44 E L J K F G, .j44 E L J K G I,
  .j35 E L J F G I, .j35 E L K F G I, .j35 E M F F J K, .j35 E M F G I J, .j35 E M F G I K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M F G J L,
  .j35 E M J F J K, .j44 E O F I G L, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K G L, .j44 E O F K I L,
  .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M I L, .j44 E O F M J K, .j44 E O F M J L, .j44 E O J K F L, .j44 E O J K G L
]
private def sp56 : List (OrigSpec) := [
  .j44 E O J K I L, .j44 E O J M G K, .j44 E O J M G L, .j44 E O K M G I, .j44 E O K M J K, .j35 E O F G I K, .j35 E O F G I L, .j35 E O J G I K,
  .j35 E O K F G L, .j35 E O K F I L, .j35 E O K G J L, .j35 E O M F G I, .j35 E O M F G J, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F I K,
  .j35 E O M F I L, .j35 E O M F J K, .j35 E O M F J L, .j35 E O M F J M, .j35 E O M G I J, .j35 E O M G I K, .j35 E O M G I L, .j35 E O M G J K,
  .j35 E O M G J L, .j44 E Q F J G L, .j44 E Q F K G L, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M I L, .j44 E Q F O G I, .j44 E Q F O G L
]
private def sp57 : List (OrigSpec) := [
  .j44 E Q F O I K, .j44 E Q F O J K, .j44 E Q I K G L, .j44 E Q I L G O, .j44 E Q I O F L, .j44 E Q I O G L, .j44 E Q J K G L, .j44 E Q J K I L,
  .j44 E Q J K I O, .j44 E Q J M G K, .j44 E Q J M G L, .j44 E Q J O F L, .j44 E Q J O G K, .j44 E Q J O G L, .j44 E Q K M I L, .j44 E Q K M I O,
  .j44 E Q K O G L, .j44 E Q M O G I, .j44 E Q M O G K, .j44 E Q M O G L, .j44 E Q M O I L, .j44 E Q M O I M, .j35 E Q F G I K, .j35 E Q F G I L,
  .j35 E Q F G K L, .j35 E Q M F G I, .j35 E Q M F G L, .j35 E Q M G I J, .j35 E Q M G I L, .j35 E Q O F G L, .j35 E Q O F I K, .j35 E Q O F J K
]
private def sp58 : List (OrigSpec) := [
  .j35 E Q O G I J, .j35 E Q O G I K, .j35 E Q O G I L, .j35 E Q O G J K, .j44 E R F I G O, .j44 E R F I G Q, .j44 E R F I J Q, .j44 E R F J G O,
  .j44 E R F J G Q, .j44 E R F J J Q, .j44 E R F K G Q, .j44 E R F K I O, .j44 E R F M G L, .j44 E R F M I K, .j44 E R F M I O, .j44 E R F M J K,
  .j44 E R F O G L, .j44 E R F O I K, .j44 E R I K F L, .j44 E R I K F Q, .j44 E R I K G O, .j44 E R I K G Q, .j44 E R I L F Q, .j44 E R I L G Q,
  .j44 E R J K G L, .j44 E R J K G Q, .j44 E R J K I O, .j44 E R J L G Q, .j44 E R J M G L, .j44 E R J O G L, .j44 E R J O G Q, .j44 E R K M G O
]
private def sp59 : List (OrigSpec) := [
  .j44 E R K M G Q, .j44 E R K O G L, .j44 E R K O G Q, .j44 E R K Q G L, .j35 E R F G I M, .j35 E R F G I Q, .j35 E R F G K M, .j35 E R F G L O,
  .j35 E R F I L O, .j35 E R F I L Q, .j35 E R F I O Q, .j35 E R F J K O, .j35 E R F J L O, .j35 E R F K L Q, .j35 E R F K O Q, .j35 E R M F G L,
  .j35 E R M F I O, .j35 E R M F J K, .j35 E R M G I O, .j35 E R M G J K, .j35 E R M G J O, .j35 E R M G L O, .j35 E R M I L Q, .j35 E R M J O Q,
  .j35 E R M K L Q, .j35 E R O F J M, .j35 E R O G J K, .j35 E R O G J M, .j35 E R O M O Q, .j35 E S F J K M, .j44 E T F M G I, .j44 E T F M G L
]
private def sp60 : List (OrigSpec) := [
  .j44 E T F M G Q, .j44 E T Q R F J, .j44 F L J K G I, .j35 F M K G I J, .j44 F O I K G L, .j44 F O J K G I, .j44 F O J K G L, .j44 F O J K I L,
  .j44 F O J K K L, .j44 F O K M G I, .j44 F O K M J K, .j44 F O K M J L, .j35 F O J G I L, .j35 F O K G I L, .j35 F O K G J L, .j35 F O K G K L,
  .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L, .j35 F O M G K L, .j44 F Q I L M O, .j44 F Q I O G L,
  .j44 F Q J K G L, .j44 F Q J O G I, .j44 F Q J O G K, .j44 F Q J O G L, .j44 F Q J O I L, .j44 F Q K O G L, .j44 F Q K O I L, .j44 F Q K O J L
]
private def sp61 : List (OrigSpec) := [
  .j44 F Q M O G I, .j44 F Q M O G L, .j44 F Q M O I L, .j44 F Q M O J K, .j44 F Q M O J L, .j44 F Q M O K L, .j35 F Q M G I J, .j35 F Q M G I K,
  .j35 F Q M G I L, .j35 F Q M G J K, .j35 F Q M G K L, .j35 F Q O G I L, .j35 F Q O G J K, .j44 F R I K G L, .j44 F R I K G Q, .j44 F R I L G Q,
  .j44 F R I O G I, .j44 F R I O G K, .j44 F R I O G L, .j44 F R I O G Q, .j44 F R I O L Q, .j44 F R J K G Q, .j44 F R J K I L, .j44 F R J K I O,
  .j44 F R J O G I, .j44 F R J O G L, .j44 F R J O I L, .j44 F R J O I Q, .j44 F R J O L Q, .j44 F R J Q G L, .j44 F R K O G L, .j44 F R K O G Q
]
private def sp62 : List (OrigSpec) := [
  .j44 F R K O J L, .j44 F R K O L Q, .j44 F R L O G Q, .j44 F R M O I Q, .j44 F R M O J M, .j35 F R J G L O, .j35 F R J I L Q, .j35 F R K G I Q,
  .j35 F R K J L Q, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I L, .j35 F R M G I Q, .j35 F R M G J K, .j35 F R M G J L, .j35 F R M G J O,
  .j35 F R M G L O, .j35 F R M G L Q, .j35 F R M I J Q, .j35 F R M I K O, .j35 F R M I K Q, .j35 F R M I L O, .j35 F R M I L Q, .j35 F R M I O Q,
  .j35 F R M J K M, .j35 F R M J K O, .j35 F R M J K Q, .j35 F R M J L O, .j35 F R M J L Q, .j35 F R M J O Q, .j35 F R M K L Q, .j35 F R M K O Q
]
private def sp63 : List (OrigSpec) := [
  .j35 F R M M O Q, .j35 F R O G J M, .j35 F R O J K Q, .j35 F R O J M Q, .j35 F R O K L Q, .j35 F R O M O Q, .j44 F S I O L R, .j44 F S J K I Q,
  .j44 F S J O L R, .j44 F S J Q I L, .j44 F S J R I L, .j44 F S K M J R, .j44 F S K O L R, .j44 F S K R I Q, .j44 F S M R I L, .j44 F S M R J Q,
  .j44 F S O R I L, .j44 F S Q R I L, .j35 F S M G Q R, .j35 F S M J K M, .j35 F S M J K O, .j35 F S M J K R, .j35 F S M J L R, .j35 F S M J M R,
  .j35 F S M J O R, .j35 F S M J Q R, .j35 F S M K L R, .j35 F S O J K R, .j35 F S O J M O, .j35 F S O J M R, .j35 F S O J Q R, .j35 F S O M Q R
]
private def sp64 : List (OrigSpec) := [
  .j35 F S R G J M, .j35 F S R I K M, .j35 F S R I L O, .j35 F S R I L Q, .j35 F S R J K M, .j35 F S R J K Q, .j35 F S R J M O, .j35 F S R J M Q,
  .j35 F S R J M R, .j35 F S R K L Q, .j35 F S R M O Q, .j44 F T R S G L, .j44 F T R S K L, .j35 F T M G J M, .j35 F T M G K M, .j35 F T M G Q R,
  .j35 F T M I R S, .j35 F T M J K M, .j35 F T M J K R, .j35 F T M J M R, .j35 F T M J M S, .j35 F T M J O R, .j35 F T M J O S, .j35 F T M J Q R,
  .j35 F T M J R S, .j35 F T M K R S, .j35 F T M M O R, .j35 F T M O Q R, .j35 F T M O Q S, .j35 F T M O R S, .j35 F T O J K Q, .j35 F T O J Q R
]
private def sp65 : List (OrigSpec) := [
  .j35 F T O M Q S, .j35 F T O M R S, .j35 F T R J K M, .j35 F T R J M O, .j35 F T R J M Q, .j35 F T R J M S, .j35 F T R K Q S, .j35 F T R M O S,
  .j35 F T R M Q S, .j35 F T R M R S, .j35 F T R O Q S, .j35 F T S J M O, .j35 F T S J M R, .j35 F T S K O Q, .j35 F T S M O Q, .j35 F T S O Q R,
  .j44 G O J M I K, .j44 G R I K L Q, .j44 G R I O L Q, .j44 G R J K I O, .j44 G R J K L Q, .j44 G R J O L Q, .j44 G R K M I Q, .j44 G R K O L Q,
  .j44 G R L O I Q, .j44 G S K O L R, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I Q M O J M, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K O Q
]
private def sp66 : List (OrigSpec) := [
  .j44 I R J M K O, .j44 I R J M K Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R K M L O, .j44 I R K M L Q,
  .j44 I R K M O Q, .j44 I R K O L Q, .j44 I R K O O Q, .j44 I S J M K M, .j44 I S J M K O, .j44 I S J M K R, .j44 I S J M L O, .j44 I S J M L Q,
  .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J M Q R, .j44 I S J O L R, .j44 I S J O Q R, .j44 I S J R L Q, .j44 I S K M L Q,
  .j44 I S K M L R, .j44 I S K O L R, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S O R L Q, .j35 I S J O Q R, .j44 I T J M K O, .j44 I T J M L O
]
private def sp67 : List (OrigSpec) := [
  .j44 I T J M L Q, .j44 I T J M Q R, .j44 I T J M R S, .j44 I T K O Q S, .j44 I T O R Q S, .j44 I T O S Q R, .j44 I T R S O Q, .j44 J R M O K Q,
  .j35 J R M K M Q, .j35 J R M K O Q, .j35 J R M L O Q, .j44 J S M O K R, .j44 J S M O Q R, .j44 J S M R K M, .j44 J S M R K Q, .j44 J S M R L Q,
  .j44 J S M R O Q, .j44 J S M R O R, .j35 J S M K O R, .j35 J S M L O R, .j35 J S M O Q R, .j44 J T M O Q R, .j44 J T M O R S, .j44 J T M R K O,
  .j44 J T M R Q S, .j44 J T M S O Q, .j44 J T M S O R, .j44 J T M S Q R, .j35 J T M K O R, .j35 J T M K O S, .j35 J T M K R S, .j35 J T M O Q R
]
private def sp68 : List (OrigSpec) := [
  .j35 J T M O R S, .j44 K Q M O L M, .j44 K Q M O L O, .j44 K R M O L Q, .j44 K R M O O Q, .j35 K R M L O Q, .j35 K R O L O Q, .j35 K R Q L O Q,
  .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O O R, .j44 K S M O Q R, .j44 K S M Q L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S M R O R,
  .j44 K S O R L Q, .j35 K S M L O Q, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S R L O Q, .j44 K T M O L S,
  .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q O S, .j44 K T M R L S, .j44 K T M R O Q, .j44 K T M R Q S, .j44 K T M S L Q
]
private def sp69 : List (OrigSpec) := [
  .j44 K T M S O Q, .j44 K T O Q L Q, .j44 K T O R L Q, .j44 K T O R Q S, .j44 K T O S Q R, .j44 K T Q R L S, .j44 K T Q S L O, .j44 K T R S L O,
  .j44 K T R S L Q, .j44 K T R S O Q, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M M R S, .j35 K T M O Q R, .j35 K T M O Q S,
  .j35 K T M O R S, .j44 L T M R Q S, .j35 M S R O Q R, .j44 M T Q R R S, .j44 M T R S O Q, .j35 M T R O Q S, .j35 M T R O R S, .j35 M T S O Q R,
  .j35 M T S O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))))) (.node (.node (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.node (.leaf sp24) (.leaf sp25))))) (.node (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29))) (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))))))) (.node (.node (.node (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38))) (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42)))) (.node (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51)))))) (.node (.node (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.node (.leaf sp59) (.leaf sp60))))) (.node (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.leaf sp64))) (.node (.node (.leaf sp65) (.leaf sp66)) (.node (.leaf sp67) (.node (.leaf sp68) (.leaf sp69)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N A F J,N I L Q,N L O Q,N F M O,N F K L,P K M T],[k A A A,k A A B,k A A J,k A A L,k A A M,k D I D,k D T L,k E G R,k E M B,k A A K,k F T Q,k G E K,k K B Q,k B D A,k I D E,k D I S,k D D I,k F O T,k G M T,k I T A,k D M F,k D Q S,k E I O,k G S G,k I F K,k E T Q]), ([P L R S,N F M O,N L O Q,P M S T,N J M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G R,k E L S,k A A I,k E M B,k A A K,k G K S,k K O J,k A A E,k B Q Q,k D A D,k B Q O,k D A E,k G F O,k K F S,k K Q F,k F G S,k D Q G,k D S L,k E B D,k J K R,k F D O,k A M G,k F O K,k D Q S,k A M F,k D D G,k D I Q,k G S E,k F A M,k F R Q,k G S L,k I T B,k D E G]),
  ([P K M T,P A F J,N J M R,N E M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G R,k A A I,k E M B,k A A K,k B Q Q,k F G S,k B Q O,k D Q G,k D S L,k E B D,k G F O,k F D O,k A M G,k F O K,k K F T,k A M F,k D D G,k D I Q,k F A M,k J B I,k G S L,k D R D,k D E G,k G S E,k I T B,k F R Q]), ([P E F G,P A B D,P D J M,P B F J,P Q R T,N Q R S,N E M Q,P G L Q],[k A A A,k A A B,k A A G,k A A L,k J F G,k E G R,k J F F,k A A K,k G D L,k E J J,k K I Q,k F A M,k F D O,k G S L,k D E G]),
  ([P A B D,P G L Q,N Q R S,P Q R T,N D M O,P E F J,P B F J,N E M Q,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G R,k A A I,k A A K,k A M G,k E T F,k A M F,k K Q J,k D I Q,k F O K,k I G R,k K K M,k J M F,k J M I,k E J J,k D K E,k K I Q,k F T E]), ([P A F J,N D M O,P Q R T,N Q R S,N A M O,N J M R,N E M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q I,k E G R,k E L Q,k E L R,k A A F,k D K A,k A A I,k A A K,k K O G,k G L R,k K O L,k E L F,k B T L,k E M G,k E S M,k G R Q,k F S S,k D Q G,k D S L,k E B D,k K Q K,k D D G,k D D I,k D D S,k F O K,k F R A,k F K K,k K I Q,k I K T,k E J J]),
  ([P D E G,N D M O,P Q R T,P F J K],[k A A A,k A A B,k A A J,k A A L,k A A M,k E B S,k E G R,k A A I,k E M B,k A S E,k I D E,k F R G,k F T Q,k I I T,k K O L,k E J O]), ([N K M T,N D M O,N A M O,N A E G,P Q R T,N F M O,P F J K,N E M O,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K Q M,k E G R,k E L Q,k E L R,k A A F,k D K A,k A A I,k D D I,k D J F,k D J I,k D J J,k K O G,k G L R,k K O L,k G G Q,k E L F,k E R I,k B T L,k E M G,k B K O,k B O I,k E S M,k B D F,k I I T,k J B Q,k J D D,k J A G,k J D B,k F S S,k G K K,k D I S,k J D F,k D R G,k A J Q,k J F I,k J E K,k E O S,k K D D,k E T Q,k F E O,k G S G,k D E O,k A B G,k G M G,k G R F,k I I J,k D O O]),
  ([P G L Q,N D M O,N A M O,P B G J,N A E G,N D F J,P A B D,P F M T,P E G L,P Q R T,P D E M,N Q R S,N E F K,N F M O,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k G G M,k D S L,k E G R,k E L Q,k A A F,k D I S,k A A I,k E M B,k E G J,k E R I,k G L R,k B F F,k B K Q,k B O I,k B T L,k I G T,k I T S,k J A G,k J L R,k E S M,k A Q O,k G K K,k A J Q,k F E O,k F S S,k J M Q,k J E K,k E T Q,k A T O,k G S G,k K Q O,k D E O,k A B G,k G M G,k G R F,k F R Q,k D O O]), ([P M O R,N J M R,P Q R T,P O R S,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k F J I,k G D K,k G I I,k G L F,k E B S,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k D K A,k A S E,k G L R,k A A E,k B D A,k K Q L,k D I D,k G O D,k K Q M,k K Q O,k D D I,k D J I,k B Q Q,k F T Q,k G E K,k G G I,k K B Q,k B Q O,k D I S,k D R G,k G F O,k F O T,k K Q Q,k E L F,k G K R,k K F S,k K Q F]),
  ([P B G I,P F O T,P E J M,P J M O,N D F J],[k A A A,k A A B,k A A J,k A A M,k E G R,k G S E,k G S G,k I D E,k I G I,k D D I,k E T T]), ([N E F J,P F M O,N Q R S,P Q R T,P I K M,P J M O,N D F J,P J Q R,P G L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k B L D,k E G R,k D I S,k A A I,k A A K,k B L B,k I D E,k G L D,k D J I,k B S G,k J D F,k E S G,k B E J,k K D M,k G K G,k B E I,k J E G,k F Q S,k K Q S,k D Q M,k I T J,k J F B,k F Q I,k E Q S,k K M E]),
  ([P J M O,N E M Q,P Q R T,N Q R S,P I K M,N D F J,P G L Q,P F J O],[k A A A,k A A B,k A A J,k A A L,k A A M,k B D T,k D S L,k E G R,k E M B,k J F I,k E O S,k K Q T,k F K T,k G F A,k A E J,k D K Q]), ([N E M Q,N D F J,N M O R,P Q R T,N Q R S,P F J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E E L,k E G R,k E L R,k E Q E,k D A F,k I D E,k I D F,k J F I,k K K S,k A T M,k A E R,k D D I,k D J I,k E O S,k E L F,k E R I,k D K D,k J E S,k K R A,k J F J,k A L J,k E O B,k K K A,k D L I,k G D L,k I T I,k F B D,k I E M,k D I Q,k A F L,k F Q I,k D K E,k J M Q]),
  ([N D F J,N M O R,P Q R T,N Q R S,N J O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D S R,k B L D,k D R S,k E E T,k E G R,k E L R,k A A I,k E Q E,k A A K,k K R B,k B L B,k I D E,k K K S,k D A I,k B B B,k D J I,k E L F,k B S G,k E S G,k F S S,k G J F,k G K G,k G T G,k J E G,k B L S,k E O B,k A K T,k E O S,k B D T,k G S E,k K Q T,k D Q M,k A J J,k G D Q,k D I Q]), ([P J M O,P G L Q,N Q R S,P Q R T,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k B L D,k E G R,k A A I,k A A K,k B L B,k G L M,k A M G,k G A I,k I G D,k B S G,k A M F,k K M E,k F T B,k E S G,k E G G,k E Q S,k J F O,k J F Q,k E O S,k D Q M,k G A T,k G S E,k B D I,k A K R,k D Q G,k E B D,k F S S,k F O G,k D D G,k D I Q,k K Q J])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N J M R,P O R S,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q R,k E G R,k E L R,k A A I,k A A K,k B R B,k K K S,k D A I,k A A E,k B S G,k E L F,k K R D,k E S G,k A M G,k K R E,k G B M,k E O B,k J O B,k F R A,k F T E,k G D L,k I T I,k E O S,k D D I,k D I Q,k K K A,k E T F,k F Q I,k D K E,k J M Q]), ([P O R S,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R F,k E G R,k E L Q,k A A F,k A A I,k A A K,k G F L,k G L R,k A A E,k G K I,k B T L,k D A L,k E S M,k D A M,k E O D,k D B D,k B E A,k D B A,k G K M,k G A L,k K R D]),
  ([P M O Q,P G L Q,N D F J,P Q R T,N Q R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k D S L,k E B S,k E G R,k E L Q,k A A I,k E M B,k A A K,k A S E,k I D E,k F J G,k G D J,k G I G,k G L D,k G L R,k B D A,k D D I,k D J I,k D K A,k B K Q,k G R O,k K Q O,k G E K,k G G I,k K B Q,k D I S,k D R G,k F O T,k K Q Q]), ([P G L Q,N D F J,P M O R,P Q R T,N Q R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R I,k D R S,k E G R,k A A K,k E S D,k I D E,k D B O,k D J I,k G K D,k J E S,k E O B,k F S R,k G T G]),
  ([N D F J,P Q R T,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R G,k B L D,k D S L,k D T L,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k E S E,k B L B,k A L R,k I D E,k D B Q,k G L R,k A A E,k D A G,k A E R,k D D I,k D B O,k K R J,k D B D,k G K D,k D L Q,k E L F,k D B A,k G K R,k K O G,k G J M,k B Q Q,k F G S,k K B Q,k B Q O,k G M T,k G F O,k D M D,k E O B,k G L D,k K Q F,k G G S,k G J A,k K F S,k K G D,k D J L,k D K G,k G K I,k F R K,k E T Q,k I F I,k I F J,k E K T,k E D E,k K L L]), ([P L Q R,N J M R,P M O R,P D F J,P Q R T],[k A A A,k A A B,k A A J,k A A L,k E L R,k A A I,k E M B,k A A K,k G I D,k K O G,k D B Q,k A M G,k B D A,k D J S,k F T Q,k D B O,k A M Q,k D I D,k A L E,k K Q I,k F S R]),
  ([P K M T,P Q R T,N J M R,N J M O,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k E G R,k A A I,k E M B,k B Q Q,k F T Q,k B Q O,k D I D,k G F O,k K Q I,k E O B,k G I G]), ([P M O Q,P Q R T,N Q R S,N J M R,P A F J,N E M O],[k A A J,k A A I,k F J G,k G D J,k K Q L]),
  ([P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R G,k K R K,k E G R,k A A I,k A A K,k E S E,k D B Q,k A A E,k A M G,k D A G,k G A F,k D B O,k D B D,k G B K,k D B A,k J L O,k G A L,k E O Q,k K R L,k K R M,k G A R,k E L F,k K O L,k E M G,k B D F,k D I D,k D Q G,k G T D,k F S R,k K R O,k E O B,k J E S,k F R A,k D J I]), ([P J O R,P O R T,P I J M,P L Q R,N G I L,P E F J,P R S T,N B D F,P D E J,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B R S,k F S G,k B L D,k E E T,k E G R,k E L R,k B R R,k B L B,k G D L,k G F O,k K K S,k D I Q,k K K J,k K K O,k F O B,k F O Q,k E Q Q,k K L O,k E A M,k J B D,k E J A,k D I F,k J R B,k G Q D,k D K G,k F F Q,k I I R]),
  ([N J O R,P I L R,P E F J,P D E F,N E F I,P R S T,P L Q R,N I J O],[k A A A,k A A B,k A A L,k E O Q,k K G A,k E L R,k E A Q,k K K S,k J Q G,k G D K,k I G R]), ([N I L Q,N K R S,N B D F,N K O Q,P I L O,P D F K,N G I Q,P M O R,N K M R,N O R S,N K M T,P I J M,N G I L],[k A A A,k A A B,k A A G,k A A J,k D I G,k E J A,k E J B,k E M G,k E E T,k E G R,k E L R,k G D L,k G Q D,k K L K,k K L O,k K O E,k K O I,k D I Q,k F F R,k E J L,k F O B,k I Q J,k I Q Q,k E A Q,k E B I,k I D T,k I O L,k D K J,k J T K]),
  ([P M R T,N O R T,N G L Q,P I Q S,N K R S,P I L Q,P F I O,P D F I,P G I K,P A B D,P B D M,P E F M,P D E F],[k A A G,k F B G,k F Q L,k I Q E,k J R G,k K I T,k K I G,k E L I]), ([N F J K,N G L Q,N J M R,P R S T,P F I O,N M O Q,N B D F,N G I Q,N K M T,P I J M,P D E J,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k B B E,k B L Q,k B B S,k B L D,k E B D,k E F I,k E F J,k E F K,k E G R,k J K R,k B S G,k A A K,k E L G,k K F J,k B B R,k B L B,k K K R,k K O J,k B I S,k F R A,k G D L,k G F O,k I T I,k B S F,k K K S,k B Q S,k D K S,k E I O,k E J D,k D D I,k D I Q,k E F O,k F O B,k E A M,k K R S,k B Q R,k F O L,k K K O,k K R R,k B Q J,k K K L,k K R T,k B L O,k J M J,k D K G,k D M O,k G T Q,k F B A,k I I R,k I K M,k E I F,k E B B,k K S A,k D B I,k K K D,k K J M,k K I S,k E L I]),
  ([P I J M,P A F J,P D F J,P R S T,N J M R,N M O Q,N E M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k K Q I,k B L G,k E B S,k E E T,k E G R,k E L R,k B S G,k A A K,k J E Q,k D D E,k A S E,k A S T,k F R A,k G D L,k J B T,k B S F,k J F A,k D D I,k D J G,k D J I,k D I Q,k E M G,k B O O,k E T F,k J E R,k J E S,k A J F,k F O B,k J D D,k E K O,k E L F,k E A S,k K K S,k K S B,k F G T,k F I A,k G Q B,k G R Q,k I I T,k E J S,k F J I,k F F Q,k K L O,k K M S,k E L I]), ([P A F J,N E M O,P R S T,P D F J,N J M R,N M O Q],[k A A A,k A A B,k A A L,k K S D,k E M B,k A A K,k E O B,k A T I,k B Q E,k B Q T,k F I I,k G Q T,k J B S,k A T G,k E E E,k K M G,k E B D,k F F T,k E E B,k I R D])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N E G L,N E M O,P D F J,P R S T,N J M R,N M O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k K S E,k B L D,k E B S,k E G R,k D J I,k B S G,k E K K,k E Q D,k A A K,k A S K,k A D D,k D I D,k B L B,k G O D,k F R A,k B S F,k F R E,k A M G,k B J A,k E O B,k E O J,k E M G,k D G L,k A T I,k G A I,k J B S,k G B O,k A T G,k A T J,k K M G,k A R L,k E E B,k E I L,k I Q G,k J G K,k F K L,k D O J,k G T S,k G M O,k D E B]), ([N E M O,N M O Q,P R S T,P D F J,N J M R],[k A A A,k A A B,k A A L,k A A M,k E E K,k K S E,k K S F,k E B S,k E G R,k E L R,k B S G,k A A E,k D I D,k J E S,k A S E,k J B T,k B S F,k B K J,k E L F,k E M G,k E K O,k K K S,k B D F,k F T R,k I I T,k J D D,k F T T,k G D K,k E J S,k E O Q,k K L O,k G A R,k E L I,k K M S]),
  ([P M O R,P D M O,N B D F,N K O R,N M O Q,P R S T,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k G D K,k B R D,k B L D,k E G R,k E Q Q,k E O B,k B L B,k F R A,k G D L,k I T I,k D D I,k D I Q,k F B A,k F Q F,k I A B,k J L Q,k D Q M]), ([P I J M,N G I L,P O R S,P R S T,P D F J,P G L Q,P F J K,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R G,k B L G,k E B S,k E G R,k B S G,k D D E,k F F F,k I E B,k A S E,k B I R,k F R A,k F T E,k G D L,k G F L,k I T I,k B S F,k E S I,k B I Q,k D D I,k D J I,k D F O,k D I Q,k K S G,k E M G,k J M Q,k F O D,k F Q J,k A L K,k I I T,k F Q I,k J D F,k J O B,k F T D,k K M G,k E O S,k E M M,k I R F,k J K G,k F B K,k F F T,k D R G,k A G F,k A D Q,k I A B,k G O R,k D E O]),
  ([P E F M,N G I L,N E F J,P B G J,N B D O,P F M O,N A D O],[k A A A,k A A B,k I A M,k G Q R,k E G R,k G M K,k G S I,k D E O]), ([P F J K,N M O Q,P D F J,N J M R,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k A M D,k K R Q,k K S G,k B L D,k E B S,k E G R,k E L R,k A A I,k B S G,k D T T,k E M B,k E Q D,k A A K,k D D E,k B L B,k A S E,k B S F,k E S I,k A M O,k F J K,k I E B,k I E R,k E M G,k A L K,k B D F,k F T R,k I I T,k K S I,k E S E,k K K S,k F T D,k E L F,k E R I,k A T S,k J F R,k K S J,k E O B,k E O J,k B D T,k G A I,k F S T,k G B O,k K M G,k B G F,k E M M,k I Q G,k I R D,k J J Q,k J J S,k F F R,k F K L,k F F T,k F K O,k D R G,k A D L,k A G A,k K S K,k G S K,k I T J,k J D J,k E I L,k D E B,k J G K,k G M O,k D O J]),
  ([N I J M,P G L Q,P D J M,P R S T,P E F J,P B F J,N J M R,N M O Q],[k A A G,k A A J,k A A L,k K R Q,k E I B,k E O J,k E O B,k A A K,k K O S,k F D K,k F O G,k G T D,k D D G,k D I Q,k F S T,k F A J,k A T R,k G S L,k J F G,k D E G]), ([P O R S,P F M O,P D F J,P R S T,N J M R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G L F,k K R G,k K S L,k B L D,k E E T,k E G R,k E L R,k E L T,k A A I,k B S G,k A A K,k D D E,k D I D,k D Q G,k E B D,k J K R,k B L B,k K K S,k E S I,k A M G,k B D S,k A R O,k E L F,k A M F,k A E F,k I A J,k K S M,k A E G,k F T D,k F R A,k F T E,k G D L,k G F J,k A T S,k D D I,k D I Q,k E T F,k F O B,k F Q I,k D K E,k E A M,k K K B,k K M D,k J M E,k E J E,k K J D,k E Q S,k J F Q,k D I F,k D Q M,k G Q D,k I A B,k A D O,k F B E,k F F T,k I L A,k I Q S,k D K G,k J T G]),
  ([P F M O,N M O Q,N J M R,P D F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k K S G,k K S L,k K S O,k E G R,k A A K,k D Q G,k E B D,k E S E,k G T D,k A R O,k B R D,k F F D,k F Q F,k E O B,k D F E,k G D L]), ([P I J M,N M O Q,P R S T,N J M R,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S G,k K S L,k K S Q,k B L G,k E E T,k E G R,k A A K,k A R T,k J M O,k F R A,k F T E,k G D L,k G F O,k J L O,k D D I,k D I Q,k E T F,k A J F,k F O B,k D K E,k A R D,k J M Q,k K S B,k B Q O,k B Q Q]),
  ([N M O Q,N J M R,P R S T,P D F J],[k A A L,k K S Q,k K S R,k A A K,k E O B,k B D T,k B E A]), ([P D M O,P B E J,P E F J,P E J M,N E F G,P M O Q,P A B D],[k A A J,k A A L,k F A T,k A A I,k A A K,k F F M,k G T Q,k G O M,k D D T]),
  ([N B D M,P K O R,P B G I,P J K O,N G L Q,P G L O,N D M O,P D J M],[k A A A,k A A B,k I A K,k A G A,k E G R,k D F B,k D M J,k G M R,k F F K]), ([N O R S,N B D F,P I Q S,P A B D,P D E F,P D F K,P R S T,N G L Q,P D J M,P E J M,P M O Q,N E M R,N J M R,N F J K,N I J M,N I J O],[k A A B,k A A G,k A A J,k A A L,k K R Q,k A M E,k E I B,k E O J,k E O Q,k E B D,k E F I,k E F J,k J K R,k A A I,k E F M,k A A K,k E L G,k A J F,k F M T,k G L J,k F O K,k K F S,k E A G,k K L A,k D Q S,k E J A,k E I O,k K L O,k K F R,k K F O,k E L B,k J K T,k J L B,k B Q R,k F R R,k K J F,k K K L,k D O O,k K S T,k K T A,k F B F,k I Q J,k I Q Q,k E B I,k I D G,k I O L,k E A Q,k J T K,k I D T,k D K J]),
  ([P B D J,N J O R,N L R S,P D F L,P D E F,N A M O,P A B D],[k A A A,k A A B,k A A L,k G R E,k E M B,k I M A,k F A I,k E B M,k I D O]), ([P A B D,N F J K,P R S T,N G L Q,P E J M,N J M R,P D E F,N I J M,P D F J],[k A A B,k A A G,k A A J,k A A L,k K R Q,k E D B,k E F B,k E I B,k E O J,k E O K,k A J F,k K S S,k B B S,k D I D,k E B D,k E F I,k E F J,k J K R,k A A I,k E F M,k A A K,k E L G,k F M T,k D B F,k A K T,k F S D,k B B R,k A R K,k B J F,k D A I,k G L J,k E T F,k F O K,k I E Q,k K F S,k F S O,k F S T,k B L R,k F Q E,k K L A,k D K S,k E J A,k K Q I,k E I O,k K Q G,k K O I,k E J D,k E J L,k K T B,k F J I,k G D K,k K K O,k K O O,k I G R,k K R S,k E F Q,k J Q J,k A J E,k D L A,k I I I,k K T D,k D O K,k D M J,k G S J,k G R L,k D D T,k G M O])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P O R S,P D J K,P B D J,P M O R,P R S T,N K M T],[k A A A,k F M S,k K O O,k I B E,k E M I]), ([P D J K,N F J K,P F G L,N D M R,N L O R,P L Q S,P B D J,P M O R,P R S T,N K M T],[k A A B,k K T F,k E F J,k E L B,k K L O,k J L B,k F K D]),
  ([N F J K,N G L Q,N I J M,P R S T,P D E F,N J M R,P E J M,P D F J],[k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k E I B,k E O J,k E O K,k A J F,k K S S,k K T E,k D I D,k E B D,k E F I,k E F J,k J K R,k A A I,k E F M,k A A K,k E L G,k F M T,k D B F,k A K T,k D D I,k A R K,k D A I,k G L J,k F O K,k G O F,k K F S,k E A G,k F S O,k F Q E,k K L A,k F K I,k F K L,k D I G,k E J A,k K Q I,k E I O,k K Q G,k I G R,k G M E,k K F R,k K T G,k I D I,k I D Q,k E B O,k E B R,k J L B,k J Q F,k K J F,k K K O,k E I F,k K L O,k K F O]), ([P B D J,P F I O,N B D F,P M R S,P R S T,P M O Q,P D J K,N K M T,P D J M],[k A A A,k A A J,k A A M,k A G A,k E M F,k A A I,k F K L,k F A I,k D A I,k F K I,k D D I,k D D Q,k K T F,k I I B,k I Q E,k E J I]),
  ([P G L O,N F K O,N E F J,N F M O,N A D M,N O R S,N I L Q,P E G L,N E M R],[k A A A,k A A B,k A A L,k A A M,k E G M,k J A B,k J K A,k E G R,k E M B,k A A K,k A T Q,k E R F,k B D A,k J D B,k G Q A,k D I G,k G M L]), ([P L O R,N E F J,N L O Q,P D F J,N J M R,N I J M],[k A A A,k A A B,k A A M,k K F R,k B L D,k E I O,k E M R,k I S T,k G A B]),
  ([N O R S,P F J K,P D F J,N F M R,N E F J,N I L Q,P E G L,N E M R,P M O Q,N B D J,N J M R,N I J M,N L O Q],[k A A A,k A A B,k A A J,k A A M,k A M D,k E B F,k E O J,k K T L,k E L R,k D K B,k A A I,k G A E,k E L B,k E R F,k E S T,k F S O,k J S O,k B L R,k I T S,k J D B,k E O Q,k E J A,k I Q I,k K L O,k F F R,k F T R,k K T K,k E M G,k G B E]), ([N G L Q,P E J M,P R S T,N J M R,N I J M,P D E F,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k E D B,k E I B,k E O J,k A J F,k K S S,k K T I,k E L Q,k A A I,k E M B,k E L G,k A K T,k A M D,k D A I,k K F T,k F J K,k F O D,k F T M,k F T Q,k I E L,k I E R,k K F S,k F S T,k A M B,k A Q R,k K L A,k G B O,k E A S,k K T J,k G S K,k D O I,k K T M,k G D K,k K O O,k I I T,k E M I]),
  ([P F J K,P O R S,P R S T,P D F J,N D M O],[k A A A,k A A L,k I I T,k E M B,k E M I,k F T Q,k K O O]), ([N B D F,N B M R,N I K Q,P E L Q,P A E F,N G I K,P B D J,N A M O,N J M T,P R S T,P F G R,N J O R,N D J K,P I K O,N D M O,N F G L,N F I L],[k A A J,k D K E,k D K G,k I L T,k I M E,k I I R,k G R E,k A I S,k E A O,k D D L,k G L T,k I K B,k I B B]),
  ([P O R S,P G L Q,P R S T,N J M R,N I J M,P D F J,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R G,k B M D,k E D B,k E I B,k E O J,k E O K,k K S S,k A J F,k B L D,k E L Q,k A A I,k A A K,k D D E,k B M B,k A S E,k F M T,k K O S,k D B F,k G L S,k D A I,k A K J,k B O Q,k D A A,k E M S,k F J I,k F M S,k G D K,k G I I,k G L F,k B L S,k I J I,k K T Q,k K Q G,k E O S,k B K B,k D I D,k E B D,k J K R,k E A F,k K Q I,k F E I,k F O K,k I G R,k E J D,k K O O,k K I R,k K K O,k B T B,k E F Q,k B R L,k J Q E,k J Q G,k J M F,k J M G,k J M I,k B K A,k B J G,k E J J,k E K O,k A Q Q,k D G D,k D M L,k B J T,k K F S,k J Q I,k K F Q,k A Q O,k G O I,k F B O,k E A L,k E E I,k D F I,k F E E,k D E B,k G S K,k I B E,k I D I,k E I F,k K T R,k E T F,k F J J,k D D L,k D F O,k I J J,k I K B,k A D B,k G R K]), ([N A B D,N D J K,P E F J,N G K L,N F K L,N D M O,P D E F,N O R S,N J M R,N I J M,P G L Q,P E L O,P R S T,N D M Q],[k A A J,k A A L,k A A M,k E O J,k K R Q,k D D I,k D D L,k A A I,k A A K,k D D E,k I D I,k I I B,k I K T,k I F M,k K F T,k E J I,k B J G,k K J F,k K F S,k E I F,k E E I,k K F O,k I K D,k E G F,k E K M,k I G S,k I I D,k D G I,k D G L,k G O I,k G M A,k F E E,k I B Q]),
  ([N K O R,N B D F,N Q R T,N O R S,N D M R,P D E F,P G L Q,N G I L,N D M O,N I O Q,P E F J,N F K L,P F G K],[k A A A,k A A B,k A A L,k A A M,k E A A,k E G F,k E K M,k E Q Q,k E R O,k I G R,k D K S,k B L D,k E L T,k A A K,k I G S,k I I O,k A M S,k B L B,k D O A,k D K E,k I Q L,k F B O,k J M D,k J M I,k I G Q,k I Q R,k E A M,k I G K,k D K G,k G S A,k D E B,k J D G,k J D M,k I Q K,k I O M,k K O A,k J T O,k E J E]), ([P E G L,N E J K,N J M R,P G L O,P G L Q,N E K O],[k A A J,k J A M,k J E O,k A A I,k K J F]),
  ([N D J K,N F J K,N J M R,P G L Q,N D M R,N I J M,P D E F,N D M O,P D F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E I B,k E O J,k A J F,k K R Q,k K T S,k B B S,k B L D,k D M J,k D T Q,k E B D,k J K R,k A A I,k D T R,k A A K,k F M T,k I D R,k K O S,k B B R,k B L B,k I G R,k K F T,k G L J,k F E I,k A T B,k A Q I,k B J A,k E G A,k K L A,k D F L,k E A F,k B R O,k B K Q,k E I O,k A K Q,k K F R,k E E G,k K T T,k E T F,k F A S,k L A A,k I Q B,k K F O,k L A B,k D F I,k I D I,k I K S,k E I F,k B J L,k K J F,k E A J,k J L B,k I F O,k D K E]), ([P A E F,P I O R,N I O Q,N F J K,P D I O,P D J K,P B D J,P M R S,P R S T],[k A A B,k A A L,k E B D,k E F M,k A A K,k F A I,k G O I,k F E E,k I B Q,k I B R,k G L T,k J Q D,k E A S])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F J K,P B D J,P G L Q,P D E F,P R S T,N J M R,N I J M,P D F J],[k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k E I B,k E O J,k K S S,k K T S,k E B D,k A A I,k E F M,k A A K,k D D E,k F M T,k K O S,k K F T,k F E I,k I E Q,k A G A,k F K I,k F K L,k A Q I,k L A D,k F A I,k A A Q,k D D I,k D D J,k D D L,k D D T,k I I B,k I K T,k E J I,k B J G,k I O Q,k K F S,k D G Q,k E E I,k I K D,k L A E,k A D R,k D G D,k F K S,k J M D]), ([P B D J,P G L Q,P D E F,P D F J,P R S T,N J M R,N I J M],[k A A A,k A A J,k A A L,k A F F,k K S S,k E D B,k E O J,k L A F,k A A I,k E M B,k A M D,k K F T,k F J K,k F M E,k F O D,k I E R,k A M B,k A Q R,k K T J,k E A S]),
  ([N F I O,N B D J,N E F G,P G L Q,N I O Q],[k A A A,k A A B,k E A S,k J M D,k E E T,k D M L,k G S J]), ([P F G L,N F J O,P E J M,P M R S,P R S T,N E M R,P D J K,P G L Q,N E F G,N F J K],[k A A B,k A A J,k A A L,k J M I,k E B D,k E F I,k A A I,k E F M,k A A K,k J K D,k G D B,k K L A,k B K Q,k J L B,k A O R,k A T G,k I Q R,k D O O,k F F R,k F K L,k G O M,k G T Q,k D D T]),
  ([N F J K,N B E G,P E J M,P M R S,P R S T,N E M R,P D J K,P G L Q,P J O R,P D E F],[k A A A,k A A B,k A A G,k A A L,k E B D,k E G R,k A A K,k F O L,k F M T,k L A J,k A Q Q,k D M L,k A Q O,k F B O,k D E B]), ([N F G L,N O R S,P F I O,P M O Q,P M R S,P R S T,P E F M,N B E G,N B D F,N E F G],[k A A G,k A A J,k A A M,k D K E,k A Q Q,k D M L,k A A I,k A I T,k A L O,k A Q O,k D E B,k G O L,k F F M,k F F R,k I I B,k I Q E,k E J I]),
  ([P A B E,P B E F,N I O Q,P F I O,N O R S,N E F J,P I L Q,P D F J,P J O R,P J Q R,P M R S,P R S T,P E F M,N A D F],[k A A A,k A A B,k A A L,k A A M,k A R Q,k G O L,k E B D,k E M B,k F F R,k A M D,k B D A,k I Q G,k I Q I,k F B Q,k E M M,k I T R,k G B G,k E J I,k I Q E,k J G I,k G M D,k D O M]), ([P B E F,N B D J,P R S T,N F M O,N O R S,P F J K,P D F J,P M R S,P G L Q,P J Q R,N E F J,N I O Q,P F I O,P I L Q,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G M,k A M D,k B O F,k A G M,k A R Q,k B L D,k E B S,k E G R,k A A I,k E M B,k B K Q,k F L T,k B L B,k A S E,k G S K,k J L O,k B D A,k F F F,k A T Q,k E O Q,k J J T,k L A M,k D E B,k I T S,k G A O,k I Q I,k D I J,k J E K,k A Q K,k F F R,k F K L,k A Q J,k G Q E,k G T R,k J A B,k G B E,k E J O,k F T R,k E Q Q,k J D A,k D I F,k G M E,k G M F,k F B M,k I B M]),
  ([P E F M,P D E F,P R S T,N J M R,N I J M,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A J R,k K R Q,k E D B,k E I B,k E O J,k A J F,k K S S,k B L D,k E L Q,k A A I,k E M B,k A A K,k D D E,k A S E,k F M T,k F Q K,k F S T,k K O S,k F Q E,k B L B,k F S O,k K F T,k G L J,k A R M,k B D A,k A T R,k J L O,k K L A,k K T O,k J F I,k E M R,k B K Q,k K T S,k L A G,k E O S,k E O Q,k A F I,k D M J,k G S K,k L A I,k J J T,k A M A,k L A K,k L A L,k F O D,k J R O,k J R Q,k E R F,k E R I,k J D B,k L A O,k A G K,k D M S,k D M T,k G S I,k D O O,k I J A,k G A O,k D E O,k D Q M,k F F M,k D I J,k D R K,k J D A,k A B Q,k G M K,k E Q Q,k G O S,k G Q A,k F R R,k D O B,k D S B,k G B E]), ([N O R S,N A D F,P R S T,P D J M,P M R S,N I O Q,N B E G,N F M R,N E F M,N F M O,N L O R],[k A A A,k A A B,k A A L,k A A M,k E L B,k E B S,k A A K,k J A E,k J A G,k A R O,k E J I,k D E B,k A Q R,k J G L,k E A S,k D O M,k G M D,k G M O,k I Q E,k A D L,k F F R]),
  ([N E F M,N I J M,P D F J,N J M R,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k E D B,k E I B,k E O J,k K S S,k E L Q,k A A I,k E M B,k A A K,k D A I,k K F T,k G L J,k A M G,k A R O,k K L A,k A M F,k G B I,k G B O,k A Q R,k E B D,k K T L,k E A S,k A M D,k F F F,k F J K,k F T Q,k A M B,k K T J,k G S K,k L A R,k G D K,k K T Q]), ([P O R S,P F I O,P J Q R,P R S T,P A B D,P E F L,P E F I,N L R S,P E F G,P J L O,N J M R,N I O Q,N B D F,P D F J,P E F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k K R G,k G L L,k B R I,k K S S,k G F I,k B L D,k E G R,k A A I,k A A K,k D D E,k D A F,k D L F,k B L B,k D A A,k A M G,k F J I,k G D K,k G I I,k A L S,k A M F,k K T Q,k J B I,k G R D,k D I D,k J K R,k D I I,k D R D,k D M D,k K Q I,k E I O,k G S E,k K O O,k J B O,k I I K,k B T B,k E F Q,k D K G,k A T B,k I I J,k D J S,k I S S,k I T B,k E I F,k E E S,k A O O,k G R K,k I I R,k A L G,k A D I,k D Q B,k G R G,k D E G,k G S L,k F A M,k G R E,k K K O,k A L B,k B R L,k I M B,k I M D,k J E I,k D F S,k E G J,k K E Q]),
  ([P D E M,N O R S,P E F I,P F I O,P E F G,P M R S,P R S T,P M O Q],[k A A G,k A A J,k F S T,k A A I,k J J O,k F S O,k E J I,k J B I]), ([N D E M,P D F J],[k A A A,k A A B,k A A J,k A A L,k E M B,k A A K,k I E B,k G T D,k D Q G]),
  ([P E F G,P M R S,P F I O,N O R S,P D E M,P R S T,P M O Q],[k A A G,k L B A,k A Q L]), ([N G I O,P D E F,N O R S,N B D F,P F G K,N F M R,P I J M,N K M T,N F J K,P F I O,P R S T,P M O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E J I,k K R Q,k G L G,k K O K,k B B S,k E B D,k E F I,k E G R,k J K R,k A A I,k E S E,k J Q D,k D D E,k B B R,k G F O,k B O R,k J S D,k K L A,k D K S,k K K L,k J R J,k D I I,k E I O,k G Q D,k F F M,k F F R,k I O K,k I Q E,k D K G,k J L D,k K J F,k K R T,k J M L,k J R B,k I Q J,k E L F,k L A A])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P G L Q,N D M O,N B D F,N O R S,N I O Q,P M R S,P R S T,P D J M,N F J K,N E M R,N F J O,N E F G,P F G L,N K O Q],[k A A B,k A A G,k A A J,k A A L,k K R Q,k J M K,k B B S,k E B D,k J K R,k D I Q,k A A K,k B B R,k I G S,k B A K,k D K S,k D G I,k G O T,k F F R,k I Q J,k L A A]), ([N D M O,P I L Q,P R S T,N I O R,N B D F,P G L O,P I J M,P D E J,P J K O,P M R S,N F M R,N O R S,N I O Q,P D J M,N F J K,N E M R,N E F G],[k A A A,k A A B,k A A G,k A A J,k K R Q,k G L G,k E J I,k K I J,k E B D,k E E T,k J K R,k D I Q,k A A I,k D D E,k I I M,k F O B,k I G R,k K J F,k D K E,k E G A,k L B F,k B J F,k D I M,k E L F,k E L I,k E J J,k G Q L,k J S B,k K R R,k F F R,k D K G,k K I T,k I Q F,k E B B]),
  ([P D M O,P I J M,N G I L,P B G J,P M O Q],[k A A A,k A A B,k A A J,k E G R,k A A I,k B I R,k F F M,k F K I,k B I Q,k I A B,k G O R,k D E O]), ([P M R S,N O R S,P R S T,N F J K,P F I O,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L B B,k B B S,k B L D,k D I D,k D Q G,k E B D,k E E T,k E F I,k E G R,k J K R,k A A I,k E F M,k E S E,k A A K,k F S T,k B B R,k B L B,k A T T,k G L J,k A E E,k A M G,k A R O,k F I K,k A T Q,k B J A,k A I F,k K L A,k F I R,k A M F,k K S S,k J B T,k K Q I,k E I O,k J S D,k L B D,k E O Q,k D I Q,k E A F,k A J F,k F O K,k L A Q,k F R A,k L B I,k D D I,k E T F,k D K S,k L B E,k B J E,k J J R,k J L A,k B Q R,k K J F,k L B G,k K K L,k B J I,k K R T]),
  ([P D F I,P F I Q,P Q S T,N K O Q,P B D M,P A B D,P F I K,N D M O,P I Q R,P M O Q],[k I I R,k I Q F,k E Q M,k F B G,k K Q A]), ([P D F I,N O R T,N K R S,P I L Q,N G L Q,P F I O,P A B D,P B D M,P E F M,P D E F,P M O Q,P Q S T,N K O Q,N D M O,P I Q R],[k A A A,k A A B,k I G Q,k B L D,k B L B,k E A M,k I I R,k L B K,k E I F,k E Q M,k E B B,k K Q A,k K S A]),
  ([P F I L,P Q S T,N G I L,N J M R,N F J Q,N K M R,P E F M,P D E F,P I L Q,P L Q R],[k A A A,k A A B,k J S B,k E L T,k F Q L,k K K E,k K M J,k J T F,k E J E]), ([N O Q S,N I K O,N F J K,P F G L,N J M R,N L O Q],[k A A J,k E Q M,k E K T,k A A I,k J L B,k K J F]),
  ([N G L Q,P J O R,P I J M,P R S T,N B D F,P D E J,P F I O,P M O Q,N D M O,N M R S,N F J K,N F J Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R Q,k B L G,k B L D,k E E T,k E F I,k E F J,k E G R,k J K R,k A A I,k D D E,k E L G,k B L B,k F G O,k F R A,k G D L,k G F L,k G F O,k I T I,k B J F,k D G T,k D D I,k D I Q,k K J K,k K J Q,k E J J,k F O B,k B S Q,k E A M,k E F S,k B Q J,k K L A,k K L K,k D R O,k E J A,k E L I,k A I O,k L B M,k I A B,k D K G,k I I R,k E Q Q,k L B O,k K L L,k E F O,k L B L,k K K J]), ([N F M R,P F I L,N Q R T,N M R S,N G I L,P I K Q,P F I K],[k A A A,k A A B,k J T L,k J R T,k E L T,k E J E,k K O A]),
  ([P I J M,N D M O,N F J K,P R S T,P F I O,N O R S,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k E A D,k L B J,k B L G,k B B S,k B L D,k E B D,k E E T,k E F I,k E F L,k E G R,k J K R,k A A I,k A A K,k D D E,k B B R,k B L B,k F L K,k F R A,k F T E,k G D L,k G F L,k I T I,k D A G,k A E O,k D D I,k D I Q,k K J K,k K S R,k D L I,k E T F,k A J F,k F O B,k F Q J,k I G R,k B S Q,k D K E,k E A M,k J O B,k E G A,k E F S,k E O S,k B Q J,k F O M,k K L A,k L B Q,k B K Q,k J M E,k J M I,k J L B,k K J L,k K J O,k K J F,k E S S,k L B O,k E G D,k I I R,k I J E,k I G S,k D K G,k E I J,k D G I,k L B R,k F G D,k K K E,k K M J,k J T F,k E J E]), ([N I J M,N M R S,P D E M,P R S T,P D J M,P F I O,P E F J,P B F J,P A F J,N J M O,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k E O J,k E I A,k E O B,k E O G,k E L R,k A A I,k E M B,k A A K,k F S O,k F D L,k F I L,k F O I,k I B O,k D D G,k D I Q,k D I R,k F A K,k F B M,k J B I,k G E F,k G S L,k I S K,k D R D,k E J F,k D E G,k G S E,k K Q A,k I T B,k J F G,k F R M,k E L I,k K L K]),
  ([N O R S,P F I O,P R S T,N F J K,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L B B,k L B J,k D I D,k D Q G,k E B D,k E E T,k E G R,k J K R,k A A I,k E S E,k A A K,k A T T,k D A G,k A M G,k F I F,k A I F,k F I J,k A M F,k L B T,k G F L,k L B S,k K S R,k L B I]), ([P I J M,P I L R,P E F J,P R S T,N I J O,N D M O,P F L O,P F I O,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R Q,k B B E,k E G R,k A A I,k D D E,k F R A,k G D L,k G F O,k D J I,k D I Q,k K K O,k F O B,k I G R,k I G T,k B R Q,k K R S,k A Q O,k E L F,k J M I]),
  ([P M O Q,P F I O,P R S T,P O R S,P D F J,P E F J,N G I L],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k G J G,k L B B,k B L D,k E G R,k E L Q,k A A I,k A A K,k D D E,k B I O,k G L S,k B O S,k D A I,k F S O,k A R O,k D A A,k E I Q,k E K B,k G D K,k G L F,k K Q B,k K Q E,k J B T,k B B I,k G A L,k B M F,k K Q G,k E O S,k E J D,k L D B,k L A Q,k A E M,k D D G,k D I Q,k D I R,k D J A,k D J D,k L A T]), ([P F I O,N F J K,P D F J,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L D A,k D I D,k D Q G,k E B D,k E G R,k J K R,k A A K,k L D D,k K S S,k G F L,k I B S,k E O B,k F E F,k G Q M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N M O Q,N J M O,P R S T,P D F J],[k A A A,k A A B,k A A M,k E O B,k K S S,k E G R,k G F L]), ([P I J M,P E F J,P R S T,N F I O,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k B L E,k B L D,k E E T,k E G R,k E L Q,k A A I,k A A K,k D D E,k B L B,k F R A,k G D L,k G F K,k G F L,k G F O,k I T I,k D D I,k D J I,k D I Q,k E R S,k E T F,k F O B,k F Q J,k D K I,k D M Q,k E A M,k E A S,k I T Q,k J O B,k G T Q,k F T J,k K F M,k B M G,k K L A,k K K L,k E K T,k K I I,k K J O,k I Q D,k F B F]),
  ([P E J K,P E G L,P R S T,P I O R,P B F I,P B F J,N I O Q,P M R S,N F G L,P A B D,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A K Q,k E E T,k E G R,k E M B,k A A K,k G S D,k F A I,k B B B,k F E T,k G S L,k D E G,k D O T,k G M B,k G O O,k J E A,k F F R,k I O Q]), ([P E G L,P D E K,P D J M,P I O R,N G K L,N F G L,P E F G,N E M O,N O R S,N I J M,N J M R,P E F L,P F L O,P B F I,P B F J,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k E F B,k E I B,k E O J,k E L R,k A Q L,k D K A,k A A I,k A A K,k F S T,k K F T,k B B B,k J J O,k L D I,k D I B,k I S S,k J A L,k A E B,k K J F,k A E D,k E I F,k K F O,k E K M,k K L O,k J B K,k E E R,k D G S,k D O S,k J E A,k G M S,k G R T,k A D K,k I O Q,k F F R]),
  ([N A D M,N F G L,P B F J,P A B D,P D J M],[k A A A,k A A B,k A A G,k A A L,k G O K,k E G R,k A A K,k G S L,k G O Q,k D E G]), ([N O R S,N J M R,P A B D,N I J M,N G I L,P E F L,P D J M,P E F G,N E M O,P B F J,P R S T,P M O Q,N B D F,N F I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E F B,k E I B,k E O J,k K R Q,k E F F,k E L Q,k E L R,k A A I,k E M B,k B I M,k D D E,k B O R,k K F T,k G L J,k B K B,k G E B,k D Q F,k K L A,k G S D,k E I O,k E K A,k K F R,k E E G,k E G I,k E L B,k J B L,k L D K,k F F M,k F F R,k I I K,k A T B,k D J S,k L D J,k A S I,k D J I,k D J L,k F E S,k I O Q,k I O R,k J D T,k E G J,k K F S,k A T A,k B J G,k E D L,k D F M,k D O I,k K L O,k G S K,k K F O,k F A I,k I D I,k I F M,k E I F,k K J F]),
  ([P B D J,P E F L,N G J O,N B D G,N E J Q,P G L R,P J Q R,P O R S,P R S T,N A M O,P A B D,P D J M],[k A A J,k K R G,k G R E,k F A M,k D D E,k K K O,k B R L,k I M B,k A T K,k D L Q,k D K D,k K F A,k A L B,k E G J,k J E I]), ([N J M R,P B F J,P R S T,N I J M,N G I L,N F I O,P E F M,P D F J,P A F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k K R Q,k E F B,k E I B,k E O J,k K S S,k L A Q,k L B B,k E L S,k A A I,k E M B,k A A K,k D D E,k A T T,k A E M,k D D G,k D I Q,k D J A,k A J O,k D A I,k F S O,k K F T,k D K I,k G D M,k G E D,k A M F,k J B J,k K Q I,k D Q F,k A L M,k E O S,k L D L,k K O J,k G S D,k F A E,k F J I,k G D K,k K O O,k E J Q,k I I J,k I T B,k E E S,k L D K,k F F R,k I Q A,k L D M,k D M J,k G S L,k G R L,k D E G,k G M Q]),
  ([N F J K,P D F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k L B B,k L D E,k B B S,k D I D,k D Q G,k E B D,k E E T,k E F I,k E G R,k J K R,k A A I,k E F M,k A A K,k B B R,k L D G,k B B D,k A M G,k A R O,k B E A,k A M F,k L D O,k E O B,k E O D,k F D L,k F I K,k F O I,k F S O,k D E K,k D E L,k D A L,k D D G,k D I Q,k G S D,k F A K,k G S L,k A I G,k D E G,k J B K,k I T B,k J B L,k E K M,k F R M,k F R R,k K L A,k E F O,k E K T,k K L L]), ([N M R S,P B D M,P A B D,P K Q S,P D F J,P F J K,P K O Q],[k A A A,k A A B,k A A J,k A A L,k E L Q,k A A I,k E M B,k F T M,k F T O,k K L A,k K L L,k B S Q,k E S S,k E M M,k K M L,k I Q G,k F B G]),
  ([N I J M,P B F J,N O R S,P A B D,P R S T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k L B B,k L D Q,k E L Q,k A A I,k E M B,k E S E,k A A K,k E T E,k G S O,k I A A,k I A E,k I A I,k I E R,k D A G,k F M F,k A B D,k F B A,k F B E,k E O B,k A B S,k I I L,k I I T,k I L B,k F L R,k E M G,k E M L,k L D R,k F J E,k L A S,k L A Q,k D I Q,k D J A,k I T F,k L B D,k L D L]), ([P B F J,N O R S,P A B D,P R S T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D Q,k L D S,k B L D,k E G R,k E L Q,k A A I,k E M B,k E S E,k F R A,k G D L,k I T I,k F M B,k I A A,k D A G,k D J I,k D I Q,k K L A,k F B A,k F B E,k F O D,k F Q F,k E M R,k I I T,k I L B,k J L O,k I J A,k E M G,k E M L,k E O Q,k I S T,k L D R,k E I O,k F B F,k I Q G,k I Q I,k K F K,k I T S,k E L B]),
  ([N D M R,P I L O,N O R S,N E F J,P E G L,P D F J,P F J K,P J O R],[k A A A,k I Q G,k I Q I,k K F K,k I T S,k E L B]), ([N G I L,P I J M,N E F J,P D F J,P M R S,P R S T,N O R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k L B B,k L D Q,k B L E,k E B S,k E G R,k E L Q,k A A I,k E S E,k F S T,k G L I,k A S E,k B I R,k F R A,k A T Q,k K L A,k B I Q,k D D I,k D J I,k J B T,k E I O,k E O Q,k J J T,k L E A,k F B F,k F F R,k I A B,k A I O,k D E O,k D R L,k G O R,k I T S,k D R K,k G A O]),
  ([P G I L,N E F J,P D F J,N O R S,P J L O,N F M O],[k A A G,k A A M,k J L R,k I S T,k E R F,k G A B]), ([P D E F,P M R S,P D F J,P R S T,N O R S],[k A A A,k A A B,k A A J,k A A L,k L D Q,k B L D,k E L Q,k A A I,k E M B,k E S E,k A A K,k F O D,k F T M,k I E L,k G A K,k K L A,k G B O,k E M R,k B F R,k L E D,k L E B,k L A Q,k L A S])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P M R S,N B F I,N O R S,P R S T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k L B B,k L E E,k E G R,k A A I,k E S E,k A A K,k D I Q,k D I R,k G A F,k G A K,k G D L,k L D F,k K F T,k L B A,k D Q F]), ([N G L O,N M R T,P M O Q,N L Q S,N L O Q],[k B K Q,k E K T,k E L I,k K Q A]),
  ([N O Q S,N M R T,P J K R,P D F J,P F J K,N I J O],[k A A A,k A A B,k A A J,k A A L,k B D L,k E O M,k E L Q,k A A I,k E M B,k B D K,k G A O,k F T M,k B D B,k K L A,k B F A,k E S S,k B T A,k K M L,k F T T,k E M L]), ([P J M R,N O R S,P R S T,P A B D,P D F J,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L B B,k L D Q,k L D T,k B L D,k E G R,k E L Q,k A A I,k E M B,k E S E,k A A K,k B A S,k B L B,k G F L,k G S M,k B Q I,k F T M,k I E L,k B R A,k B E D,k G A F,k G A K,k G A L,k B A B,k G F Q,k B E B,k E O B,k L E I,k F S O,k G B I,k K L L,k J M A,k E M G,k D O G,k F T R,k I I T,k J B Q,k E K M,k E Q Q,k I S O,k J A F,k J D A,k F B M,k D Q M,k I B L,k G S I]),
  ([P J K O,P I J M,N G I L,P M O Q,P D F J,P F J K],[k A A A,k A A B,k A A J,k A A M,k L B B,k I I T,k E B S,k A A I,k L B I,k A S E,k F S O,k D R G,k J D D]), ([N O R S,P F G L,P R S T,P A B D,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L B B,k L D Q,k L D T,k L E J,k B L D,k D R S,k E G R,k E L Q,k A A I,k E M B,k K S L,k A I K,k F T M,k I E L,k F S O,k L E F,k K L A,k G B I,k J B T,k E O J,k E M R,k F R A,k G D L,k D J I,k D I Q,k F O D,k L E D,k L E K,k E M G,k K L L,k E K T,k E O M,k I T S,k G A O]),
  ([P E G L,P A G I,N A D O,P B E F,P J M O,N B D O,N F O Q,P G L Q,N J M Q],[k A A A,k A A B,k J D M,k J E G,k E G R,k G Q O,k I A O,k G M F]), ([P O R S,N B E G,P R S T,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R G,k L B B,k L D Q,k B L D,k E B S,k E G R,k E L R,k A A I,k E M B,k A A K,k D D E,k K T Q,k B L B,k A S E,k F T L,k I E L,k I E R,k A L I,k G D K,k E S G,k A O D,k A O S,k F T D,k D A I,k E Q E,k K K S,k G A J,k G B R,k A T S,k K S L,k L D F,k E L F,k E R I,k B G S,k B Q I,k I R E,k J K F,k J K I,k J Q T,k J F R,k G A A,k F F T,k F K O,k D R J,k A D M,k K S K,k I T J,k D I F,k D Q M,k E I L,k G S I,k L E M,k D E B,k G M O,k G Q O,k D O J,k J G Q]),
  ([P A B D,P D F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L B B,k L D Q,k D R S,k E E T,k E G R,k A A I,k E M B,k A A K,k A M D,k B A S,k A T T,k F F F,k F T M,k F T O,k I E L,k A M B,k B A B,k F A I,k G S K,k L E O,k E S E,k L D T,k L E L,k G A F,k A I K,k B A E,k B A L,k D F O,k L D F,k L E F,k D F Q,k D O G,k F T E,k F T F,k F T I,k F S O,k G B I,k B S Q,k E Q J,k E O J,k E J T,k F T G,k B E D,k G A L,k B E B,k L E I,k K L L,k E I F,k F T K,k I I R,k J B M,k E K M,k I S O,k D M O,k J A F,k F B M,k I B L]), ([N M R S,P M O Q,P F J K,P D F J,N A B F,N I J O,P D F G,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k E O J,k B A S,k B L D,k E G R,k A L O,k A A I,k E M B,k A A K,k B L B,k B Q I,k F T M,k I E L,k G A L,k E Q J,k E S K,k G B I,k L E I,k F T G,k L E Q,k D E M,k K L L,k D I F,k A I L,k E I F,k G M E,k I I R,k A F T,k F K I]),
  ([N J M R,P D F J,P R S T],[k A A A,k A A B,k A A J,k A A M,k L E Q,k E G R,k D D G,k D D I,k F R A,k L A Q,k L A S]), ([P D F J,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k L D Q,k L E Q,k L E S,k B L D,k E B S,k E G R,k E M B,k A A K,k D D I,k B L B,k A S E,k G F L,k F F F,k F J K,k F T M,k I E R,k G A K,k I R E,k F R B,k F R J,k A A T,k D D O,k E Q J,k L E R,k F R E,k E K G,k D I F,k A Q A,k G A F,k G M E,k E S E,k A G D,k F K O]),
  ([P B G I,P E F M,P F M R,N D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k E G R,k A A K,k G S E,k G S G,k I D E,k A R M,k D D I,k A K T,k E T M,k A J Q]), ([P E F M,P O R S,P R S T,P F M O,P I K M,P J M R,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R G,k L E T,k A S A,k G F F,k B L D,k E E T,k E G R,k E L R,k A A I,k A A K,k D D E,k G F I,k B L B,k A T T,k I D E,k K K S,k B E D,k B G S,k J S S,k J S Q,k A E R,k E R I,k B E B,k D R J,k J O I,k L F A,k D L I,k D E O,k D Q M,k G M I,k G D Q,k I E O,k D I Q,k G Q Q,k I Q T,k F F T]),
  ([P D O R,P B D F,P M Q R,P D K M,P R S T,P G L Q,P O R S,P J M O,P B E J,P B J O],[k A A A,k A A B,k A A J,k A A M,k L E T,k D B T,k F K O,k I S R,k E G R,k A F M,k A G B,k I A O,k I D E,k I B T,k D M J,k D D I,k D J I,k B I D,k A O Q,k J E G,k F A B,k I O F]), ([P O R S,P J M R,P R S T,P M Q R,P D K M,P J M O,P I K M,P F J O],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R G,k L E T,k B R G,k G L O,k B D T,k G K M,k B L D,k E G R,k E L R,k E M B,k A A K,k D D E,k L F B,k B R L,k B L B,k I D E,k K K S,k I T J,k D D I,k D J I,k E L F,k D I F,k D Q M,k J D J,k J E K,k G M J,k G S E,k G S G,k F F I,k A L D,k I E I,k A L B,k D O O,k A I A,k A G T,k L F D,k I R B,k J E G,k I R G,k J S S,k A O Q,k F I T,k D M J,k G R A])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P Q S T,P K Q S,P B D F,P J M O,P I K O,P D I K,P A B D,N O R T],[k A A L,k K M S,k K M F,k A A K,k I M R,k K D S,k F A B]), ([P L Q S,P D E F,P R S T,P G K M,P J M O,N M R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k E G R,k E L R,k A A K,k I D E,k K L E,k K L K,k D J G,k K B B,k J J B,k F Q T]),
  ([N Q S T,P B D F,P R S T,P M O R,P D E M,N E J M,N M O Q,N L Q S],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k E L I,k E G R,k B S G,k A A K,k I D E,k E S J,k D D I,k D J I,k J E G,k J E S,k K B D,k I M O,k F A A]), ([P J M R,N M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k B L D,k D T L,k E B S,k E G R,k A A F,k B S G,k D T T,k E K K,k E Q D,k E S B,k A A K,k B L B,k A S E,k G F L,k I D E,k E K S,k B S F,k E S I,k B E D,k G K I,k E O B,k D D I,k B E B,k B E A,k B D T,k L F E,k E S E,k B F Q,k B R A,k F I F,k G E R,k G G J,k G K D,k G M T,k D I S,k B K F,k D M D,k F Q F,k L F G,k B K B,k I T J,k D Q M,k E I F,k G O B,k G S E,k G S G,k D F A,k F S E,k E T R,k G T F,k L F I,k G K L,k L F F,k E I J,k I J T,k I K K,k K E G,k F A O,k F A B,k G T M,k I O E]),
  ([P J M O,N D F R,N Q R S,P Q S T,N J M R,N D F J,N K Q S,P I K M,P D E F,N D F M,N J M Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k B R D,k B T G,k B L D,k D S L,k E G R,k E L R,k E M M,k B L B,k G F J,k I D E,k K K S,k B D L,k B M A,k E O G,k A E R,k D J G,k D J I,k E L F,k E R I,k E O S,k J E G,k B E I,k I M G,k J F D,k J F E,k D L I,k D L M,k I E O,k D Q M,k E I J,k K Q S,k K F Q,k K D O,k E K O,k I J K]), ([P I J M,N D F M],[k A A A,k A A B,k A A J,k A A M,k D R S,k E G R,k G T G,k I T I,k A J Q]),
  ([P B D F,P Q S T,P R S T,N K Q S,N M O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L F J,k E M L,k E G R,k A E M,k B S G,k E Q D,k D D B,k D S L,k I D E,k E S I,k J M S,k D D I,k B R J,k E T L,k L F L,k E O B,k E O J,k L F K,k A O G,k F A B,k K E F]), ([P Q S T,N K Q S,P R S T,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L F M,k E M L,k B L D,k E G R,k B S G,k E Q D,k E S D,k D D B,k D S L,k B L B,k G S G,k E S I,k D B R,k J M S,k D Q M,k G D Q,k I T J,k D I Q,k A S A,k F Q F,k F Q J,k F Q R,k E S E,k J O D,k B I B,k E Q S,k J S R]),
  ([P G I K,P D E F,P M Q R,P I K Q,P I K M],[k A A G,k A A M,k J O D,k I T J,k F Q J]), ([N G I K,P M R S,P G K Q,P M Q R,P R S T,P F M O,P J M O,P E J M],[k A A A,k A A B,k A A J,k A A M,k L E T,k B I K,k B L D,k E G R,k B K D,k B L B,k I D E,k B K B,k D Q M,k A E R,k D D I,k G S G,k K Q S,k D L M,k E T L,k K D Q,k I J K,k B G F]),
  ([P G I K,P I K Q,P M Q R,P I K M],[k A A G,k A A J,k L F Q,k G D Q,k D I Q]), ([N K Q S,N M O Q,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L F J,k L F O,k E M L,k B L D,k E G R,k B S G,k E Q D,k D S L,k E K Q,k E Q T,k B L B,k I D E,k E S I,k J M S,k A E R,k D D I,k D J G,k B R J,k L F S,k J E F,k D L G,k D Q M,k G S G,k E T L,k I E M,k E O B,k E O J,k L F R]),
  ([N I J M,N G I K,N Q R S,N D F J,N J M R,P K Q R,N M O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k D S O,k E I B,k K F Q,k E O B,k D S L,k E L R,k B S G,k E M B,k I D E,k D Q Q,k E I K,k B E A,k B R D,k E S G,k D D I,k D J I,k G S E,k G S G,k B D T,k K K S,k B R J,k E T L,k E L F,k I E I,k J E G,k J E B,k K Q S,k K D L]), ([P O R S,P I L R,N B D I,P B D F,P L Q R,N I J O,P R S T,N F M T,P F J O],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k K D K,k G K M,k E G R,k E L R,k K G A,k I D E,k K K S,k D M F,k D D I,k F J I,k I L M,k G R B]),
  ([N G I K,N M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L F J,k L F T,k B I K,k B L D,k D T L,k E E T,k E G R,k E L R,k E L S,k B S G,k E G B,k E K K,k D D E,k D S L,k B L B,k I D E,k B S F,k B T I,k B A G,k B A R,k B J B,k D Q M,k D T G,k D D I,k D J I,k E I F,k E J O,k L G A,k G S E,k G S G,k B D F,k F A F,k I E M,k A J G,k E T I,k E T L,k E T M,k E T Q,k J L O,k J O A,k J R S,k K B L,k I D K,k K O J,k A Q O,k E J D,k J M Q,k E L F,k L G B,k E O Q,k K L O,k K D A,k E L I,k K M S]), ([P B D F,N M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G D,k E G R,k E L R,k E L S,k A E J,k A E M,k B S G,k E G B,k E Q D,k D D E,k D S L,k B A D,k I D E,k B S F,k E S I,k G G A,k I T J,k A E R,k D D I,k D J I,k E M G,k K O J,k A J R,k F L G,k E T I,k B D F,k A J Q,k J O G,k E T L,k E T M,k E T Q,k D L M,k J L O,k J L Q,k J M O,k J O A,k J S F,k A O K,k D L K,k I D K,k E Q Q,k F A G,k I D M,k A Q O,k E J D,k J M Q,k L G B,k E L F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N F M O,N M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L F J,k L G D,k L G E,k E E T,k E G R,k E L R,k J M O,k B S G,k E Q D,k D K L,k D K O,k D K Q,k G S G,k J O A,k E J K,k B S F,k G D Q,k B A T,k B B F,k E M G,k D I Q,k J M R,k J Q S,k B D D,k D Q S,k I T A,k F Q A,k I G S,k K S I]), ([N M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L F T,k L G D,k L G E,k L G F,k E B S,k E G R,k E L R,k B S G,k E Q D,k D D E,k D S L,k A S E,k G S G,k I D E,k E S I,k G D Q,k I T J,k B T I,k D J I,k D I Q,k A S A,k F E K,k F Q F,k F Q I,k F Q J,k I G A,k I G E,k E S E,k K K S,k K M G,k F Q Q,k F T D,k E L F,k E R I,k E M M,k J S R,k J O E,k J K G,k J E B,k D E O,k D R G,k G M G,k G M I,k I R A,k A D G,k F F T]),
  ([N E F R,P E K O,P K O R,P E J K],[k A A A,k A A J,k J J I,k A A I,k E M G,k J J L]), ([P A D E,P E J K,P M Q S,P M O Q,P F M O,P K O R,N L O Q,P E K M],[k A A J,k B F M,k A A I,k F I Q,k G F E,k G Q K,k D J B,k D J T,k L G I,k F E Q,k F E R,k K B G,k K E E,k E S S]),
  ([P E J K,P F M O,P R S T,N L O Q,N G J M,N B G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L G G,k B L D,k A A I,k E M B,k A A K,k D D E,k B F M,k B T M,k B L B,k E M R,k D A I,k G B I,k G F E,k A T F,k B K E,k G K A,k B F L,k E S M,k D Q M,k G L F,k I E I,k D J B,k A T E,k D R G,k G G T,k I T J,k K E O,k D J Q,k F Q O,k E Q G,k E Q Q,k L G J,k G M G,k D E O,k J B B,k E R D,k E R F,k K B G,k J J J,k F Q T]), ([P F M O,N B D F,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k E B S,k E G R,k E L Q,k A A I,k B E O,k E M B,k A A K,k A S E,k G S G,k I D E,k G B I,k G F E,k B E Q,k G K A,k D J I,k I T L,k A M R,k D R G,k D K S,k G T K,k G K O,k L G K,k D O O,k I T D,k G T J,k A I O,k J A R,k D R L]),
  ([N E J K,P F I L,P F J K,N Q R S,P E G L,N F M O,N B E G,N B G I,N B F J],[k A A A,k A A B,k A A J,k A A M,k B L D,k D O O,k A A I,k I T D,k B L B,k A G J,k A I O,k D E O,k D Q R,k D Q S,k D R A,k D Q M,k A B J,k G I T,k J T Q,k D R L,k F D B,k J A G,k J F B,k F B S,k E Q S,k J S B,k J S G,k D R M,k J E B]), ([N K O R,P B G J,P E F M,P A B G,P R S T,P E J K,N D M O,P G L R,N I K O],[k A A A,k A A B,k A A J,k A A M,k L E T,k L G G,k E Q Q,k E M I,k E G R,k A A I,k D S L,k I I J,k I D E,k D A I,k G M G,k D J I,k F J I,k G I I,k J B Q,k D I S,k F E O,k G R I,k K D K,k J G O]),
  ([P O R S,P D E F,P G L O,P K O R,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k G L A,k K O O,k L E T,k E G R,k E M B,k A A K,k I D E,k B D A,k D J I,k F O T,k J A B]), ([P A D E,P D E F,P G L O,P F J K,P K O R,P E G L,P E F M],[k A A A,k A A J,k A A L,k F E L,k A A I,k E M B,k A A K,k J S F,k B D A,k E M G,k F E J,k J S M,k J A B]),
  ([P F M R,P K Q S,N L O Q,N K M R,P K O Q,P E F M,P D E F,P R S T],[k F Q K,k F Q L,k K L L,k K M L,k E S S]), ([P D E F,P A D M,P R S T,P F I L,P I L S,P F J O,N L O Q,P E F M,P E J K,P K Q R,P A B G,P B G J,P G L O,P K O R,N I J O],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G Q,k E G R,k A A I,k E M B,k D S L,k E O Q,k I D E,k F D T,k A E R,k D J I,k A E Q,k L G R,k A B J,k G M G,k F D E,k F R M,k F R R,k F R T,k E J O,k E J S,k L G S,k J S K,k J T L,k D O R,k F F R,k I O T]),
  ([P B G J,P G L O,N B D F,P R S T,P I L S,N L O Q,P A B G,P G L R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L G L,k B L D,k E E T,k E G R,k A A I,k E M B,k A A K,k D D E,k A F J,k D K K,k D K L,k D K O,k G M I,k B T M,k D L D,k B L B,k A T T,k G S G,k I D E,k J L O,k F D T,k B D A,k A F G,k G S K,k B A T,k E S M,k A D F,k B A I,k D Q M,k D J I,k F F I,k F F M,k J L Q,k J A G,k L G M,k J O D,k L G O,k E Q S,k L G T,k D I Q,k D I S,k D I T,k J B L,k G E L,k F G M,k E J O,k G Q G,k G F D,k D K T]), ([N G I L,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L G G,k L G L,k B L D,k E E T,k E G R,k A A I,k E M B,k D K L,k D K O,k B I O,k A T T,k G S G,k I D E,k J L O,k D A I,k B A T,k A I O,k D E O,k D Q R,k D Q T,k D R A,k A E R,k D J I,k D A G,k G I T,k G J B,k D L L,k D R L,k D R R,k J A G,k L I A,k D R G,k G B S,k G B T,k G E D,k J L S,k D I Q,k E M G,k E M I,k F Q J,k K O O,k J O F,k E O Q,k E M L,k L G S,k J R M,k J S K,k D R K]),
  ([N F M R,P F J L,P R S T,N F M O,P G I L,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L G G,k B E B,k B B S,k B L D,k E E T,k E L Q,k E L R,k J L R,k A A I,k E M B,k D D E,k A T T,k D A I,k J S E,k K L A,k B O I,k E M R,k E R I,k J L T,k J S I,k J S L,k E R F,k I T A,k F J I,k G D K,k G I I,k K Q E,k G R R,k J B R,k K Q G,k K Q F,k D I S,k E K F,k K O O,k I G S,k J Q O]), ([P O R S,N M R S,P M O R],[k D A L,k D A M])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N L O Q,P D E F,P G I L,N M R S,P R S T,P F M R,N F M O,N B G I],[k A A A,k A A B,k A A G,k A A L,k A A M,k L G G,k E L R,k J L R,k E M B,k A A K,k B O I,k E R D,k B D A,k B O G,k D R D,k J A E,k A S B,k F Q L,k F Q T,k K Q A,k E R K,k K B F,k K L K,k I T A,k F O R]), ([P D E F,P G I L,N M R S,P R S T,P F M R,N F M O,N B G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k L I F,k E L Q,k A A I,k E M B,k A A K,k G K O,k K L A,k B D A,k I T A,k F O R]),
  ([N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k L E T,k L G L,k L I B,k B L D,k E G R,k E M B,k D K K,k D K L,k D K R,k D L D,k B L B,k G S G,k L I D,k B J B,k G B O,k L I G,k D I Q,k D I S,k G D Q,k G E I,k E Q J]), ([P G I L,N F M O,N E F M,N D F M,N D F K,P D G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k I D M,k B L D,k E L Q,k A A I,k E M B,k I T D,k G K O,k I E I,k E M R,k D J Q,k J A K]),
  ([P M R S,N D I L,P L Q R,P F M R,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k F I R,k G B O,k L E T,k D T L,k E G R,k A A K,k L F L,k I D E,k A E E,k G K I,k D D I,k K F S,k G M T,k D M F]), ([N K M R,N I K O,N D F M,P D E I,N M R S,P O Q S],[k E Q J,k K L L,k I E F,k E D E]),
  ([P F K L,N L O Q,P R S T,N D F M,N M R S,N F M O],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k L F L,k D F R,k D T D,k B B R,k B L D,k D T L,k E G R,k E L O,k E M B,k D S L,k A E M,k E O J,k L I E,k B B A,k B L B,k E M R,k I D E,k F F G,k I F B,k B Q I,k A E R,k D D I,k D J I,k A R T,k G J S,k D K A,k A J Q,k J A E,k J A G,k D L J,k E K T,k E L B,k L I J,k F I D,k E I O,k G M T,k I F K,k J A I,k D M D,k D M F,k D J L,k I F J,k L I L,k G J M,k L E G,k K A S,k K I G,k F A A,k I M I,k I M Q,k E D D]), ([N I K M,P I K R,P D E I,P R S T,P I L Q,P L Q S],[k A A A,k A A B,k A A L,k L E T,k L I I,k K I D,k E D D,k E M B,k D S L,k I M I,k K A T,k F K A]),
  ([P K M R,N K R S,P R S T,N D F M,N F M O,N L O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k L F L,k B L D,k D T L,k E E T,k E G R,k E M B,k A A K,k D S L,k A E J,k A E M,k B L B,k I D E,k G L J,k B D A,k B A R,k F G Q,k G J M,k I F B,k D D I,k D J I,k L I M,k F L E,k A R T,k G M T,k I T A,k D K A,k D M D,k E I O,k A J Q,k I F J,k I F K,k J A G,k J A I,k D M F,k D I K,k E L A,k L E G,k D J L,k A E I,k K G M,k K I G,k L I O,k F J D,k I M Q,k E I F,k F A A,k F A B,k K A Q,k K E A,k K M O]), ([N L O Q,N F M O,P R S T,P F M R],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G F,k L I I,k B L D,k D T L,k E G R,k E L R,k E M B,k A A K,k D D E,k D S L,k A E M,k B L B,k I D E,k B D A,k A E R,k D D I,k D J I,k E T I,k E T M,k I F B,k L F L,k A R T,k D K A,k A J Q,k J A E,k J A G,k D L J,k B K Q,k E K T,k L I J,k E L F,k E I O,k I F K,k J A I,k L I K,k D J L,k E O J,k B Q I,k G J S,k L I Q,k K L K,k L I L,k L E G,k I F J,k F I L,k D M D,k G M T]),
  ([P J M Q,N F R T,N K M Q,P K O S,N G L O,N F R S],[k A A A,k A A B,k A A L,k E L Q,k A A K,k K B D,k K D T,k K L J,k K M I,k E L E]), ([P I K M,N E I L,P I L Q,N D F M,P L O Q,N G L O,P R S T,P D E I],[k A A A,k A A B,k A A J,k A A L,k A A M,k L F L,k L E T,k L G G,k L I I,k I E F,k B L D,k D T L,k E E T,k E G R,k E L Q,k E L R,k A A I,k E M B,k D S L,k A S S,k B L B,k I D E,k B R T,k D A I,k K L A,k B A R,k D D I,k D J I,k G J Q,k D A G,k F G Q,k E D S,k G I R,k G M T,k D M D,k F F J,k I M Q,k A F O,k F A A,k F A B,k F B M,k L I S,k E O G,k K F G,k D G A,k E D J,k I J L,k I S M,k K E E,k E L I,k K O B,k J D R,k I S L]),
  ([P D E I,P I L Q,N D F M,P R S T,P L O Q,N G L O,P I L M],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k I E G,k D I O,k D T L,k E G R,k E L Q,k A A I,k E M B,k D S L,k L I T,k A K L,k I D E,k D A A,k D A I,k K L A,k K L D,k E D D,k I E I,k D D I,k D J I,k B T S,k D A G,k F G Q,k F R L,k G J I,k A E A,k G M T,k E Q G,k K F I,k D I A,k D M E,k I J L,k I O A,k F A A,k F A B,k K A S,k K E E,k E L I,k E Q T,k J E B,k K B A]), ([P I L Q,N F M O,P R S T,N D F M,P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L I I,k D F R,k D T D,k E G R,k E L Q,k A A F,k A A I,k E M B,k D S L,k A E M,k I D E,k D A A,k D A G,k G I B,k K L A,k A B T,k I F B,k D D I,k D J I,k B T S,k G J I,k D J S,k A R T,k G G L,k G G E,k D K A,k E I M,k A J Q,k L J A,k D J L,k G G R,k J D K,k J E L,k J J F,k D Q R,k E I R,k E I S,k I M M,k F G G,k G S E,k K L J,k F A B,k F R M,k K E E,k J E D,k K O B,k K B A]),
  ([P E I O,P K Q S,P R S T,P I O Q,N E J K],[k A A B,k A A J,k L E T,k L I I,k J E E,k A A I,k D S L,k A E J,k J J G,k K B A,k F L J]), ([N F M O,P F M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L I I,k L I R,k D T L,k E G R,k E L Q,k E L R,k E L T,k A A F,k A A I,k E M B,k A A K,k D S L,k A E J,k I D E,k G K O,k K L A,k B D A,k D D I,k D J I,k D J J,k B Q K,k F G Q,k G J M,k F J S,k F L E,k E T M,k G G L,k G J S,k G M T,k I T A,k L J B,k K M B,k B J E,k E I M,k D M F,k D Q S,k E J A,k E J F,k G S E,k B S D,k F R M,k L J D,k D J M,k I D L,k J D S,k E L K,k K O I,k K O Q,k K D R,k I M S,k F A B])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P L O Q,P D E I,P R S T,N B D I,N D F M,P F M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L I I,k D M B,k E G R,k E L Q,k E L T,k A A F,k A A I,k E M B,k A A K,k D S L,k A K L,k I D E,k G K O,k K L A,k B D A,k I E I,k D D I,k D J I,k D J J,k B Q K,k G J M,k A M R,k B E R,k I T D,k G G L,k G J S,k I D L,k E I M,k K M B,k L J A,k D M F,k E D L,k J D S,k B S D,k E L K,k K E B,k K O Q,k F A B,k I M S]), ([N D F R,P D I L,N E J K,P E G L,P I L O,N O R S,P K O R,P D J K],[k I M T,k I O D,k E L B,k J A M]),
  ([N I L Q,P I L O,P F M O,P R S T,N E J K],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k L G L,k D T L,k E D Q,k E G R,k A A I,k A A K,k I T D,k J M B,k I D E,k D A I,k F I Q,k G K A,k E J A,k D D I,k D J I,k G L F,k A E E,k K L O,k G M T,k D M F,k I F S,k G Q I,k D M J,k L J G,k F A A,k K A R,k K B G,k D A B]), ([P D F R,P D E J,N I J M,N L O Q,P F M O,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L G L,k E G R,k A A I,k E M B,k A A K,k D D E,k B F M,k B T M,k F J T,k F K A,k I D E,k G K A,k E S M,k I E I,k K B G,k D D I,k D J I,k D G R,k E K T,k E S S,k F A B,k J A R,k K E E,k F G L,k E O G]),
  ([N O Q S,P D E M,N A F M,P A B D,N D F R,N E J K,P E G L,N J M O,N I J O,N L O Q],[k A A B,k A A J,k E O M,k E K T,k A A I,k J A M,k J A R,k I O G,k A K S,k A O R,k G Q I,k D M J]), ([P G L O,N D F R,P E G L,N E J O,N Q R S,N I J M,P I L Q,P A B D,N A F M,P F J K,P D E J,P D E M,N E J K,N J M O],[k A A B,k A A J,k J A M,k J A R,k A A I,k A K S,k I M J,k G Q I,k K F S,k D M J,k E L F,k A O R,k J E K,k I O G]),
  ([P D E I,P F M R,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L I I,k L J E,k B L D,k D T L,k E B S,k E E T,k E G R,k E L R,k A A I,k E M B,k A A K,k D D E,k D S L,k B F M,k F J T,k B L B,k A K L,k I D E,k D A I,k F I Q,k B B B,k G K A,k I E E,k I E I,k D D I,k D J I,k G L F,k A E E,k G J D,k B L R,k I T D,k G M T,k E O Q,k D M D,k D M I,k L J F,k A K M,k E I O,k L J J,k L J I,k I M K,k L J K,k L J L,k G L E,k B K Q,k E L B,k E L F,k E L I,k I M T,k K F K,k L I K,k G J S,k K L K,k K I G,k I M Q,k L I O]), ([P O Q S,N G I L,P L O R,P R S T,P E I L,P F M O,N K R S],[k A A A,k A A B,k A A J,k L G G,k L I B,k E L Q,k K B G,k A E J,k K M B,k F L J,k E I O,k J J E]),
  ([N E J K,N G L O,P E I O,N D F R,P R S T,P E I L,P F M O],[k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k A T D,k E D O,k A A I,k E D R,k I T D,k D S L,k A T B,k D A I,k B J E,k D J S,k D A G,k G L F,k G J I,k E J I,k E L B,k J I G,k G J S,k L J O,k E J F,k E K T,k J E M,k K L A,k I M M]), ([N G L O,N D F R,P R S T,N D F M,P E I O,P E I L,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k L F L,k L J Q,k B L D,k E B S,k E G R,k E L Q,k A A F,k A A I,k E M B,k A A K,k A E J,k B L B,k A S E,k I D E,k E M Q,k D A I,k G F E,k I E I,k G K A,k D D I,k G L F,k I T M,k A F B,k D J Q,k G S E,k E O D,k A B A,k E L B,k D M J,k D Q M,k B F T,k A B F,k I O B,k I T J,k K L A,k E Q J,k E K A,k B G J,k J J J,k F G G]),
  ([P E J K,P J L O,P R S T,N D F R,P F M O,N L O Q,N D F M],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k B L D,k E B S,k E G R,k A A I,k E M B,k A E M,k B L B,k A S E,k I D E,k D A I,k F I Q,k G F E,k J S O,k J T A,k I E I,k D J I,k G L F,k I T L,k L J M,k I M F,k A F B,k G S E,k D R G,k D J L,k D J M,k D M J,k D Q M,k L G K,k L J R,k I O B,k I T J,k G Q J,k G T E,k E Q J,k D E O,k F S T,k J B B,k J K A,k E R F]), ([N D F R,P F M O,P R S T,N D F M,P E I O,P E I L],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L F L,k L J R,k B L D,k E G R,k A A I,k A A K,k A S I,k D D E,k D S L,k I D E,k D A I,k F I Q,k G K A,k G G L,k D D I,k G L F,k B L R,k J A R,k E M R,k E O Q,k L J S,k D J O,k I T D,k A K T,k I M K,k E I O,k L J L,k L J I]),
  ([N L O Q,N I J M,P D F R,P F M O,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L G G,k L G L,k L J J,k B L D,k E G R,k A A I,k E M B,k D D E,k B F M,k B T M,k F K A,k D D K,k D J O,k B L B,k G S E,k G F E,k E S M,k K B G,k F A B,k D Q M,k G G T,k E S S,k I T J,k K E E,k E Q G]), ([P F M R,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k L J E,k L J M,k E G R,k E L Q,k A A I,k E M B,k A A K,k D S L,k B F M,k F J T,k A K I,k D D J,k D J L,k D J M,k D A I,k G F E,k B D A,k G K A,k L F L,k D J I,k L J T,k D A G,k A R S,k E O D,k F A A,k F A B,k L K A,k G J I,k K B G,k K E D,k G G L,k G G R,k G K O,k K L A,k E L E,k I T A,k K L J,k B J E,k D Q R,k E I S,k K E E,k E J F,k G S E,k K O B,k F R M,k L J D]),
  ([P O R S,P D F R,P R S T],[k A A A,k A A B,k A A J,k A A M,k L E T,k L G G,k L I I,k E G R,k A A I,k F K A,k I D E,k D A I,k B I A,k D D I,k F J I,k B I B,k G R B,k A O I]), ([N G L O,P I L O,N J R S,N D F I,P F J K,N F M R,N K M T,N O R S],[k A A A,k A A B,k A A G,k A A J,k E L B,k D S J,k E M F,k E G R,k E L Q,k E L S,k A L O,k A A I,k J S A,k K F K,k A T T,k J S E,k J R F,k B S A,k D S F,k B T S,k D S K,k J R K,k K L A,k J S F,k J R Q,k K I B,k E K T,k E J O,k E L I,k K O M])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N Q S T,N J O Q,P R S T,P J O R,P D E J,P B D M,N L Q S],[k A A A,k A A B,k A A J,k A A M,k L E T,k L K B,k B R M,k E L I,k E E T,k E G R,k A J I,k J R R,k I D E,k E Q A,k D D I,k D J I,k J D F,k J E K,k J T M,k I O T,k F B F]), ([N E J K,P D E J,P R S T,N F R T,P B D M,N D F O,P D E K,N O R S,N F M T,N J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L K B,k D T F,k D T L,k E D O,k E D Q,k E E T,k E G R,k A A I,k E D R,k I T D,k D D E,k A J I,k D S L,k B F O,k A L R,k A T T,k I D E,k J S E,k K B Q,k J L O,k D J I,k K L A,k E O Q,k E I O,k J R M,k L K E,k I T S,k J A M,k J S K,k K D A,k J S F,k E K I,k K L O,k L K F,k K D J,k K M S,k I J Q,k E E A,k E E F,k J S G]),
  ([P D E J,P B D M,P A D M,P R S T,P J K R,N D F O,N F R T,N O R S,N F M T,N J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k L K B,k B Q D,k E E T,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k D S L,k A T T,k I D E,k B D A,k J S E,k J R K,k J R L,k D D I,k D J I,k K L A,k E T I,k E K A,k I G G,k A T B,k D J S,k A J L,k L K G,k I G F,k I O S,k E J O,k F B F,k F B G,k J S M,k K L K,k J A B,k L E G]), ([P D F R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L G G,k L I I,k L K B,k L K D,k B L D,k E E T,k E G R,k E L Q,k A A F,k A A I,k E M B,k A A K,k A M L,k D S L,k A E J,k A E M,k A O G,k B L B,k A T T,k I D E,k E M Q,k J S O,k B D A,k J S E,k A F L,k A J M,k D D I,k D J I,k B D O,k J L O,k K L A,k F S O,k A B D,k E T I,k E T Q,k F A B,k G O J,k E T K,k E O Q,k E M R,k F E B,k A M T,k K D E,k D T A,k B E F,k K D F,k I B I,k E T R,k E M M,k J R K,k L K I,k D R G,k D J O,k D J Q,k G S E,k J G M,k A R I,k D Q M,k J S I,k L I D,k J D A,k E L B,k D E O,k E Q Q,k G M G,k L G R]),
  ([N D E J,P E F M,P R S T,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L I I,k L K B,k L K J,k B L D,k D S E,k E B S,k E E T,k E G R,k E L Q,k A A F,k A F B,k D D K,k D J Q,k D J R,k A A I,k E M B,k A A K,k D D E,k D S L,k A E J,k A E M,k B L B,k A S E,k G S E,k I D A,k E M Q,k D M J,k G F E,k I O I,k B D A,k J S E,k A G M,k F K T,k G S J,k G T B,k D Q M,k D R D,k A E R,k B D O,k J L O,k E T I,k K L A,k F L R,k A J Q,k J L Q,k E T K,k B M F,k E M R,k E T Q,k D T A,k E O S,k J D E,k I G T,k J G B,k J G F,k D L L,k A R I,k K B O,k L I D,k D R F,k D E O,k D L I,k B J J,k I E T,k J S M,k E M G,k I J G,k I O D,k D R G,k L G O]), ([P O R S,P F J O,P R S T,N F M T,P I L R,P D E O,P J K O],[k A A A,k A A B,k A A J,k A A M,k K R G,k L E T,k L G G,k L I I,k K D K,k F T D,k D T L,k E G R,k A A I,k D D E,k D S L,k I D E,k B G S,k D A I,k J K J,k D D I,k D J I,k F J I,k J B T,k G R B,k G R Q,k A J T,k G M T,k J D M,k L G B,k E L F]),
  ([P G L O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L I I,k L K B,k L K J,k B L D,k E E T,k E G R,k E L Q,k E L R,k E L S,k A A I,k E M B,k A A K,k D D E,k D S L,k A E J,k A E M,k I D E,k D A I,k I O I,k J S O,k B D A,k B A R,k J S E,k F K T,k I D D,k A E R,k D D I,k D J G,k D J I,k D A G,k J L O,k K L A,k E T I,k I T Q,k I T S,k J A G,k B G F,k E M R,k J S D,k J S K,k A G M,k A J R,k J O B,k L K K,k A G L,k A J Q,k E O S,k I I K,k A F K,k E T Q,k I M L,k A T B,k K B Q,k A T K,k D J S,k K O J,k D K D,k A J L,k J A B,k J S M,k E M G,k I I J,k J S F,k I T D,k D L I,k E J D,k L K L,k E O Q,k E Q Q,k K L O,k I M K,k K D A,k I J E,k L K F,k J E J,k K M S,k E K O,k E I J,k J R T]), ([N O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L E T,k L I I,k L K B,k L K M,k B L D,k D T L,k E E T,k E G R,k E L Q,k E L S,k A A I,k E M B,k A A K,k D S L,k A E J,k E L B,k A L R,k A T T,k I D E,k J S E,k F K T,k B S A,k B A F,k A E R,k D D I,k K L A,k J S F,k D L O,k E K T,k E M R,k E M G,k J S I,k K L L,k I S T,k G K I,k A O M,k E I O,k K F K,k K F R,k K G B,k B D L,k B I R,k I E M,k B J D,k E T Q,k K B L,k K D E,k L K E]),
  ([N F M T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L I I,k L K B,k L K M,k L K O,k D T L,k E G R,k E L Q,k E L R,k E L S,k A A I,k E M B,k A A K,k D D E,k D S L,k A E J,k I D E,k G L S,k D A I,k J S O,k B D A,k K B Q,k D D I,k D A A,k F J I,k J L O,k K O J,k K O O,k A B A,k E T I,k B K Q,k E M I,k A B F,k D S S,k E L F,k B D F,k G R Q,k G R M,k J S L,k G M T,k I T A,k L G B,k E J D]), ([P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K R Q,k L E T,k L G G,k L I I,k L K B,k L K M,k L K O,k L K Q,k D R S,k D T L,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k D D E,k D S L,k A E M,k I D E,k G L S,k D A I,k J S O,k B D A,k D D I,k D A A,k F J I,k L I E,k E T Q,k B K Q,k G K I,k I E D,k L F L,k E L F,k J S L,k K F S,k I T A,k E I O,k I F K,k D M F,k A F R,k G M T,k F A I,k F G S,k G R Q,k K O O,k D T S]),
  ([N F I L,N D E I,N A D E,N B F G,P G Q R,N I L R],[k D Q E,k J O M,k G M B,k D E I]), ([N E F J,P E F K,P A B D,P J R S,P D F J,P M S T,P G Q R,P E G Q,P B G I],[k A A A,k A A B,k A A L,k J G E,k E G R,k E M B,k A A K,k I S E,k G S I,k B D A,k F B I,k G T R]),
  ([N F I L,P G Q R,N B F G,P F J K,N I L R],[k A A A,k A A B,k A A L,k D Q E,k J O M,k D R S,k E M B,k D E I,k A I K,k F D J]), ([P E G Q,P I L O,N F K O,P A B D,P J R S,P D F J,P M S T,P G Q R,N E F J,P B G I,N I L R],[k L K T,k J I D,k J A D]),
  ([N G I L,N I J M,N F K O,P A B D,P J R S,P F J K,N G L O,P L Q R,P O R S,P K O Q,P M R T,P D J M,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k D K T,k E B S,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k A M B,k B T B,k G J M,k B D A,k F A I,k B T E,k K L A,k G S K,k G S L,k B T D,k D R L,k E I O,k E L A,k A I O,k G S E,k G S G,k A K O,k F F F,k F T O,k G A A,k F S M,k K L R,k K L S,k K M O,k K F L,k B K S,k E L M,k G A M,k E L J,k K G O,k L L A,k J B F,k D I R,k F O D,k G S I,k L L B,k D E D,k F B Q,k J A D,k D O K,k G M D,k G M O,k I G O,k A D J,k F F L]), ([N E G Q,P E F K,P M O Q,P B G J,P J L O,P F J K,P G I L,N B E G,P E G K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D E D,k A S Q,k E G R,k E L R,k D J K,k A A I,k E M B,k A A K,k A S L,k A T L,k I D E,k B D A,k I T F,k F B Q,k A J A,k F O D,k D M S,k G S I,k I J A,k D E R,k F F M,k G M K,k G Q A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N E F J,N G I Q,P B G J,P M O Q,P E F K,P D F J,P J L O,P A B D,P J R S,P E G Q,P M S T,P G Q R,P G I L],[k A A A,k A A J,k A A L,k A A M,k L K T,k A A I,k E M B,k A A K,k I S T,k D E R,k B D A,k I J A,k G M K,k F F M,k G Q A]), ([P D F J,P G I L,P L Q R,P F J K,P B G J,P E F K,P A B D,P J R S,P E G Q,N G L O,P O R S,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k L B B,k B L D,k E L Q,k E L R,k G I L,k A A I,k E M B,k B L B,k K K S,k F T L,k F T M,k F T O,k B J B,k F S Q,k B S F,k K L A,k K L R,k K L S,k B O G,k E L A,k E M R,k E L M,k E R R,k K M O,k K F E,k L L F,k F O D,k D I Q,k I T F,k J B I,k F S I,k D R D,k G S Q]),
  ([P E F J,N D F J,P B G J,N B G I,P D F K,P M O Q,P J Q R,P F J Q,P J L O,P F J L,P F J K],[k A A G,k A A J,k A A L,k L K R,k F O M,k G E T,k J B R,k A A I,k J L I,k D I Q,k E R R,k F G M,k G E B,k G Q G,k D E R,k G M I]), ([P G I L,P L Q R,N F M R,P K O Q,P J Q R,P F J K,N B D F,P A B D,N G L O,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k B L D,k E B S,k E E T,k E G R,k E L Q,k E L R,k E L S,k J R I,k A A I,k E M B,k A A K,k I T D,k A S E,k A T T,k J R F,k J S L,k B S B,k B M Q,k E R L,k J S M,k J S E,k B D A,k A S M,k E Q B,k D K S,k I T A,k E R A,k B S O,k K L A,k A M B,k A R S,k B S F,k D R L,k E M R,k F A I,k J L L,k G S K,k A I R,k L L E,k L L G,k D K L,k D K Q,k G S G,k J S J,k L L I,k E K E,k D I S,k F E J,k F O S,k F Q D,k K L S,k K M M,k E L M,k E R R,k F Q M,k J R D,k K A B,k D E R,k J I I,k G M G,k G M I,k I G M,k A D E,k F F L]),
  ([P Q R T,P K O Q,P F J K],[k A A A,k A A J,k A A L,k L K R,k A A I,k E M B,k D D F,k K K T,k K L T,k D A G,k G J O,k G J I,k K Q D,k B S F]), ([P A B D,N G I L,N F K O,P J R S,P F J K,P O R S,P K O Q,P B G I,P E G L,P M S T,N E F J,P E G Q,P D F J],[k A A A,k A A B,k A A J,k A A L,k L K R,k E T E,k E G R,k A A I,k E M B,k D B G,k F T O,k I E R,k K L T,k E L M,k E T A,k J G E,k L K T,k I S E,k J A B,k F B I,k L L D,k I A B]),
  ([P I L O,P D J K,P O R S,N F K O,P J R S,P F J K,P K O Q,P B G I,P M S T,N E F J,P E G Q,P D F J,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k E B S,k E G R,k J L K,k A A I,k E M B,k A Q R,k B J I,k D I G,k F J K,k E A Q,k B J G,k A S R,k L L L,k D D Q,k G M E,k I G O,k A F S,k F K G]), ([P D F J,P M S T,P O R S,P F J K,P K O Q,P B G I,N E F J,P E G Q,P K O R,P K R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k A M D,k G A A,k B L D,k E G R,k E L Q,k A A I,k E M B,k A A K,k A M B,k G B F,k B L K,k G S I,k B Q K,k F T L,k F T O,k B D A,k B E M,k E Q B,k K L A,k B S F,k K L T,k E M R,k E T A,k K F L,k L L M,k E I O,k I S T,k I T A,k I J A,k G T R,k F K I]),
  ([P M S T,P B G I,N J K O,P F J K,P F M T,P E G Q,P O R S,N E F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B G O,k D T M,k E G S,k E M G,k E M I,k E M J,k B L D,k E L Q,k A A I,k E M B,k G S E,k B T D,k B L B,k D B K,k G J O,k L L O,k K L Q,k K L R,k K L T,k G S G,k I D E,k E L M,k D D I,k D J I,k E T Q,k F A D,k I E I,k I T D,k J A M,k J I F,k E I O,k B K S,k F I B,k J A O,k E L J,k G M T,k D J L,k J I D,k D M D,k K I E,k I R M,k I E F,k J I A]), ([P I L Q,P A B D,P B D F,P M R T,P K M S,P D I K,P L Q R,N I J M,N K M R],[k A A L,k K F S,k K G D,k A A K,k I R K,k K E J,k F A D]),
  ([N D F J,N M S T,P F J K,N K M R,N J K O,P F M T,P B G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k B G R,k D T M,k E G S,k E M D,k E M G,k B L D,k E L Q,k A A I,k B Q F,k A A K,k G S E,k G S G,k I D E,k L L K,k B L B,k K L A,k B D A,k D D I,k D J I,k E T I,k E T O,k I E I,k L F L,k I T D,k J A M,k E O E,k E I O,k B K Q,k E L A,k D A R,k E L G,k K M K,k K M O,k E L E,k F G R,k G M T,k D M D,k L L R,k D M F,k I F A,k I R O,k K E K,k F A D]), ([P B G I,P E G Q,P F J K,N J K O,P F M T,N E F J,P O R S],[k A A A,k A A J,k A A L,k A A M,k L L Q,k B L I,k E M G,k E M I,k E M J,k A A I,k E M B,k K L G,k B T D,k D A L,k G J L,k L L S,k F T O,k G A A,k K M O,k K F M,k E O O,k E J G,k G A O,k I T R]),
  ([P D F J,P E G Q,N E F J,P K O Q,N B G I,N I J O,P K O R,P O R S,P F J K,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k D Q L,k A M D,k G A A,k B L D,k E L Q,k A I D,k D I S,k A A I,k E M B,k A S F,k G B F,k B L K,k A I E,k A J K,k K F M,k B Q K,k F J K,k F T L,k F T O,k E Q B,k F S M,k D R D,k K L A,k A F D,k B S F,k K L T,k I T R,k J A A,k E M R,k E L M,k E R R,k E T A,k G A O,k F Q D,k J B G,k K F L,k E O O,k J R D,k D Q S,k K M O,k D E R,k I S T,k A B B,k G A D,k L L F,k D R I]), ([P D F M,P F J L,P J L O,N D F J,P E G Q,P G Q R,N B G I,P M O Q,P L Q R,P I Q R,P M S T,P D E F,P F M T,P M R S,N L O R,P G I O,P G I L],[k A A A,k A A G,k A A M,k L K R,k A J M,k B T T,k D Q K,k E S T,k F S O,k G B I,k A S F,k G G F,k J D B,k J A E,k J D E,k B O J,k F E O,k F Q K,k F Q M,k E R L,k J R J,k J S J,k K A B,k D E R,k D R I,k J I I,k G M G,k G M I,k I I K,k A D F,k F F M]),
  ([N I L Q,P I Q R,N K M R,N B G I,N G K L,P M O Q,P K O R,P M Q S,P M R S,P K O Q,N D F J,P E G Q,P G Q R,P L Q R,P M S T,P F M T,N L O R,N E F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k D Q S,k J I O,k D B E,k B G O,k B T R,k D Q K,k E M D,k B L D,k E L R,k D I S,k A A K,k I S T,k I T D,k B G K,k B O G,k A S F,k I D E,k E M R,k B D A,k B I J,k D R D,k D D I,k L M B,k I E D,k I E I,k I T A,k J S L,k F Q K,k I T L,k J A E,k D R G,k L G J,k G M G,k D E R,k D F A,k J J A,k K F B,k I R I,k G T L,k F A D]), ([P M S T,N B G I,P K R S,P F J K,P K O R,P K O Q,N D F J,P E G Q,P F M T,N E F J,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L L K,k B A S,k E L Q,k D I S,k A A I,k E M B,k K L G,k D B G,k B A B,k G I S,k D B K,k G J O,k D A L,k D B B,k G J M,k G I Q,k D Q O,k D A J,k K L R,k K L T,k G J K,k B K I,k E L M,k E R R,k E T A,k B S F,k L M D,k K F L,k K G D,k K A A,k I T J,k F Q M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P L Q R,P I L Q,P E G L,P M R S,P D E F,P K R S,P F J K,N B G I,P K O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k K F L,k B L D,k E B S,k G I L,k E M B,k F O F,k K A A,k B L B,k D E O,k G S T,k G J L,k A Q R,k D Q M,k A B J,k K G D,k I T J,k F B T,k F Q K,k D M O,k J S B]), ([N L Q R,P E G L,P D E F,P K O Q,N L O Q,N Q R T],[k A A A,k A A L,k L K R,k E L G,k E S R,k E M B,k A A K,k E T A,k B K Q,k B D A,k G K T,k K L T,k J A B,k F O S]),
  ([N E F K,P A B D,N K M R,N B G I,N G K L,P K O Q,N M S T,P M O Q,P K O R,P G I L,P G I O,P O R S,P D E F,P L Q R],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B S K,k B I T,k K L M,k D Q K,k E M D,k E L Q,k E L R,k A A I,k I T A,k I T D,k J A A,k J A S,k A S F,k D A G,k K L A,k G K Q,k J S L,k J S T,k D A S,k E R R,k F Q K,k F Q Q,k I T J,k I T L,k J A E,k J B B,k E Q L,k D R G,k G B I,k L G J,k E R E,k F R O,k J K K,k K E K,k G M G,k A K F,k D E R,k D F A,k A K E,k K F B,k F A D,k G T L]), ([P E G Q,N E F J,P F J K,P F M T,P O R S,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L L T,k B A S,k B L I,k E G S,k E M G,k E M I,k E M J,k B L D,k E L Q,k E L R,k D I S,k A A I,k E M B,k A A K,k B A B,k L L K,k K L G,k B T D,k D B K,k B D A,k G I Q,k D A L,k L M A,k D A J,k B K I,k G J L,k I D E,k L M E,k G J J,k K L A,k D D I,k D J I,k B S F,k L M G,k L M F,k B O G,k D Q S,k D R D,k I S T,k L M I,k F O S,k F Q D,k K M M,k J R E,k E O A]),
  ([N B G I,P E F K,N E G Q,P J L O,P F J K,P M O Q,N I L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k A R E,k D Q S,k D Q K,k D J K,k E M B,k A G Q,k A S S,k A S F,k A G R,k A S G,k F R G,k L L E,k D R G]), ([P E F K,N L O R,N E F J,P J L O,P M O Q,N E G Q,P F M T,P F J K,N I L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k L M K,k E B S,k E G R,k D J K,k A A I,k E M B,k A A K,k A Q R,k G S I,k I D E,k D A A,k B D A,k E A Q,k F J K,k F B Q,k G T R,k D E D,k F K I,k G S A,k I J A,k I I S,k I S T,k E I O]),
  ([P B E G,P F I L,P K O Q,P I L O,P D J K,N B D F],[k A A A,k A A B,k A A J,k A A M,k E G R,k A A I,k G S A,k G S K,k I G O,k A F S,k F K G]), ([N E F J,N J K O,P O R S,P F M T,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L M J,k E B T,k E G S,k E M G,k E M I,k E M J,k B L D,k E L Q,k A A F,k A A I,k B Q F,k E M B,k A A K,k D J K,k A Q R,k A S E,k K L G,k B T D,k E M Q,k F E S,k F R A,k F R D,k I D E,k F R G,k D A L,k F R I,k E O B,k E Q B,k A M D,k F J K,k F T M,k F T O,k G A A,k I E R,k G A K,k A M B,k G B E,k K L A,k K L R,k K L T,k E O K,k B E M,k E K A,k E T A,k K E T,k K F L,k E A Q,k L M L,k I T A,k E I O,k L M M,k D E D,k D O I,k A A Q,k J A B,k L L D]),
  ([N G I L,P E J M,P E F G,P F G L,P A B D,N F K O,P D J M,P F J K,P L Q R,P O R S,P K O Q,P M R T,P J R S,N B D F,N I L Q],[k A A A,k A A B,k A A G,k A A J,k D K T,k D Q S,k E G R,k A A I,k A M B,k G D L,k G S E,k L L D,k A K O,k J B E,k F S M]), ([N J K O,P F J K,P O R S,P F M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k L M O,k B A S,k E F A,k E G S,k E M G,k E M I,k E M J,k E L Q,k E L R,k A A I,k E M B,k A A K,k A R F,k B A B,k A T T,k K L G,k B T D,k K K T,k F K T,k F O D,k G E G,k G E J,k G E K,k I T G,k I T O,k B D A,k G F D,k D A L,k G E M,k A E J,k D D G,k D I Q,k B S F,k K L T,k G F F,k J L M,k B L K,k E M O,k K F M,k D K T,k G E D,k E R R,k E T A,k D L D,k E Q B,k B S S,k A M B,k D R G,k G E B,k K E T,k K F L,k A M F,k F A I,k G S L,k D O T,k L M Q,k B I T,k I T F,k F S I,k J K E,k A K O,k G S Q,k D E R,k D R D,k G M G,k J B I,k F F E,k F G M,k I E B,k G Q G,k G M I]),
  ([P E F J,N G J K,P L Q R,P F J L,P F J Q,P D F K,P M O Q,N B G I,P J L O,N D F J,P F J K],[k A A B,k A A J,k G E Q,k J B R,k B K D,k D R G,k A A I,k B K G,k L L I,k G I F,k E K J]), ([P E F K,P G I O,P L Q R,N D F J,P F M T,P M R S,N L O R,P M O Q,P G I L,P F J K,P J K O,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k B T T,k B D F,k A F J,k D K L,k D K Q,k B L D,k B Q A,k E E T,k E G R,k E L R,k G I L,k J L F,k B D D,k D M J,k B L B,k A T T,k G S G,k G F B,k A R S,k I F T,k B J B,k L M K,k D K S,k G F E,k A M O,k B G E,k J L Q,k J L S,k L M S,k D I S,k F O S,k F Q B,k K L S,k E Q R,k E L M,k E R R,k D A R,k L M B]),
  ([N A B G,P I Q R,N K M R,N B D F,N D F M,N B G I,N G K L],[k D E R,k D F A,k K F B,k G T L]), ([N B D F,N D F J,N K M R,P F M T,P M O Q,P G I L,P L Q R,N L O R,P F J K,P J K O,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k B T T,k B A S,k E M D,k E B S,k E G R,k E L R,k E M A,k I T D,k E S K,k B A B,k A S E,k G S G,k J A T,k G I O,k D R D,k L M T,k D I T,k I T A,k G K Q,k J S L,k K B J,k E R R,k F Q K,k I T L,k J A E,k D R G,k F I Q,k G B I,k I E I,k L O A,k G M G,k F E Q,k G Q K,k J J K,k D J S]),
  ([N D F J,P L Q R,P M O Q,P G I L,P O R S,P F M T,P F J K,N I O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k L M R,k B L D,k E B S,k E G R,k E L R,k E L S,k E M A,k A A I,k E M B,k I T D,k G J R,k J L G,k B L B,k A S E,k I D E,k K K S,k G J Q,k J A T,k B S A,k B S I,k B J B,k D D I,k L I E,k L O B,k A B A,k A E J,k A E M,k E T Q,k A B F,k I E D,k I E I,k I T A,k A F B,k G S E,k G K Q,k J S L,k J S T,k K B J,k D M J,k E R R,k F G B,k F G F,k I F L,k I T L,k J B A,k F I Q,k D R G,k E Q O,k K E L,k F A D,k I R I,k J J A,k J J K,k D E R,k D J S,k G M G,k G Q K]), ([P L Q R,P M O Q,P F J K,P G I L,P O R S,P F M T,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L M R,k L O D,k E B S,k E G R,k E L R,k A A I,k E M B,k I T D,k J L G,k A M D,k F T S,k I I T,k L B B,k A S E,k K K S,k I E L,k G B A,k K M A,k F F M,k F K I,k F S O,k L I E,k G B I,k I T A,k E R R,k A D A,k J B Q,k J D D,k J A J,k G Q A,k G T R,k D F F,k D R G,k G S I,k F Q K,k G M K,k J R J,k D E R])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P M O Q,P G I L,P F J K,N I L Q,P O R S,P F M T],[k A A A,k A A B,k A A J,k A A M,k L K R,k L M R,k E L R,k E L S,k A A I,k I T D,k B D F,k B M O,k G J Q,k B D D,k B O A,k L O E,k B O M,k E R I,k E R J,k E R L,k G D I,k G I F,k G L B,k K Q D,k J B Q,k J A J,k D I S,k F Q M,k I G S,k K A G,k I T A]), ([P G I L,N I L Q,P F J K,P O R S,P F M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L M R,k L O F,k E E T,k E G R,k E L R,k E L S,k A A F,k E M B,k B D F,k B Q A,k G J R,k A T T,k E R B,k B D D,k B S I,k F R F,k G D S,k I T K,k E S K,k D D I,k D I Q,k F O D,k F Q K,k I S T,k J R I,k E R L,k K L F,k F Q G,k B D T,k J L S,k J L T,k J M O,k J M T,k J O A,k E K G,k E O B,k D R G,k E K D,k I T A,k K K S,k I G S,k F B A,k F F O,k I A B,k G O R,k D E R]),
  ([N D F J,P D F M,P F M T,P B G I],[k A A A,k A A B,k A A J,k A A M,k E G R,k G S G,k I D E,k E T Q,k D D I]), ([N A B E,P G Q R,N J K R,N B D M,N B E G,P A G I],[k A A A,k A A L,k D E D,k E G T,k E M B,k J I F,k G M F,k G T T]),
  ([P D F M,N I L Q,P F M T,P F J K,P O R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k L M R,k L O G,k E B S,k E G R,k E L R,k E L S,k E M B,k A A K,k G J R,k D I G,k D Q S,k E I T,k E J B,k A M F,k B S A,k G S E,k L O I,k K K S,k K O E,k E I Q,k A K R,k F T O,k I I T,k G B J,k G A A,k F S Q,k K L S,k F F O,k F K J,k J B Q,k E L M,k A D L,k A G A,k G S I,k G S K,k L O J,k F D A,k G M O,k J A I,k D O K]), ([N F M O,P M O Q,P F J K,P J K O,N K O R,N I L Q,N D F M,P D E K,P I L O],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B D F,k I F E,k I F K,k D T L,k E G R,k E L R,k B Q G,k I F F,k D M F,k D T O,k I D E,k D D I,k D J K,k G M T,k J I R,k F G R,k E L M,k K L S]),
  ([N I L Q,P F J K,P F M T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L M R,k L O G,k L O K,k B L D,k E G R,k E L R,k E L S,k A A F,k A A I,k E M B,k A A K,k G J R,k D Q S,k E I T,k E J B,k L F L,k E M Q,k G J Q,k I E L,k B S A,k G S E,k K K S,k K O E,k K M Q,k G S G,k I D E,k E I Q,k I E I,k I E J,k G K B,k D D I,k D J K,k A T B,k E O B,k D J S,k L O L,k F I Q,k G L B,k K E L,k E L M,k F A D,k J I F,k J I R,k I R Q,k I F R,k D M J,k G Q I]), ([N Q R S,P B D F,P F M O,P A B D,N L O Q,P E G L,P D E K,N I J M,P D E J,P O R S,P I L Q,N K O R,P E G Q],[k A A A,k A A B,k A A L,k L K R,k E T L,k E S Q,k E L O,k E L R,k B S I,k A A K,k E L M,k E T A,k B T B,k I E K,k E S K,k J I R,k K F S,k K K S,k A S O,k F S F,k G K B,k E E D,k I F R,k J A Q,k I R S,k E K L,k F A D,k K E L]),
  ([N Q R T,N E J M,P E G L,P Q R S,N L Q R,N K M Q],[k A A L,k E L G,k E S I,k A A K,k J E G,k G K F]), ([P E J M,P J M S,P B E J,P J M O,P D E J,P A B D],[k A A L,k F L Q,k I A O,k I S I,k E S F,k F B L]),
  ([N M O S,N E J M,P M R S,P E G L,N F S T],[k A A A,k A A B,k A A L,k L K R,k E L S,k E S F,k A A K,k K L F,k B I F,k E L J,k B I G,k J I J,k K A K]), ([N F S T,P B D F,P A B D,P J M O,P M R S,P E G L,N G I K,P Q R S,N L Q R,N K M Q,P B E J,P D E J,N I J M,P F M T],[k A A A,k A A B,k A A J,k A A L,k B G M,k B G O,k B L D,k D T L,k A A I,k A A K,k E O L,k B L B,k K E I,k L O R,k L O Q,k L O S,k K E M,k K M E,k B F S,k F I G,k E I I,k E T S,k G M T,k I J T,k D M D]),
  ([P M O S,P Q R T,N D F S,N D F M,P I K O,N M O Q,P I L Q,P D E M],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k L F L,k D T B,k I R J,k B L D,k D T L,k E G R,k A A I,k B M S,k D T T,k A A K,k D D F,k E O B,k J E T,k B L B,k A M G,k B D S,k B R F,k F I G,k G K E,k I R R,k D J L,k I D E,k G K J,k B R E,k A O Q,k I E F,k D D I,k D M J,k G M T,k F A Q,k D M D,k I K K,k I R L,k E D F,k K M T]), ([N E J M,P Q R S,P B D F,P D E K,N J O Q,P M R S,N D F S,N G I K,N D F M,P I K O,N M O Q,P I L Q,N L Q R,N K M Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k E G R,k E L S,k A A I,k D T T,k A A K,k A L E,k A M G,k I D E,k D D I,k D J I,k L O Q,k L Q A,k K L F,k K L I,k E L J,k J I J,k J I S,k I R S,k K A K,k I K E,k A O Q,k A O J,k D M J,k I J Q,k G R A,k F I S]),
  ([P B G I,N D F M,P I L Q,P F M T,N K O Q,P O R S,P F J O,P F M O,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L F L,k B L D,k E G R,k E L R,k A A F,k A A I,k B S E,k B S I,k E M B,k A A K,k G S E,k B R T,k E M Q,k E S K,k A M G,k I E I,k I E J,k G S G,k I D E,k D G R,k D O O,k I T D,k A T B,k A E R,k D D I,k D J I,k D J K,k D J S,k D L I,k L O O,k G K J,k G L B,k D T T,k E O B,k E Q D,k A L E,k G K B,k I E O,k K K S,k E I F,k L O T,k F A D,k I R T,k L Q B,k A K S,k F G K,k I G I,k I L G,k F A J,k K L I,k A O J,k E O F,k D M J,k E D T,k K A M,k I J M]), ([P I K M,N D F M,P G I K],[k A A G,k A A J,k A A M,k G D Q,k I T J,k D I Q,k A J Q,k A J R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N I K M,P F M O,N K M R,P I L Q],[k A A J,k A A L,k L K R,k K G D,k A A I,k E Q D,k E T A,k G L B]), ([P M O R,P F M O,P F M T,N K O Q,P O R S,P F J O,P I L Q,N K O R],[k A A A,k A A B,k A A M,k G B J,k G F F,k B S J,k B L D,k L Q D,k L Q F,k B L B,k I T J,k D Q M]),
  ([N D F M,P F M O,P F M T,N K O Q,P O R S,P F J O,P I L Q,N K O R],[k A A A,k A A B,k A A L,k L Q D,k L Q G,k B L D,k E Q E,k B L B,k L Q E,k D Q M]), ([P M O S,P D F J,N M O R,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G R,k A A I,k A A K,k D A I,k G A G,k E O B,k G D L,k I T I,k D I Q,k F Q G]),
  ([P E J M,P B E F,N A D O,N F O Q,P J K Q,P A G I,N B D O,P J M O],[k A A A,k A A B,k G Q S,k I A O,k E G R,k D G R,k G M F,k J D Q,k G Q O]), ([N G I K,P F M O,P J K O,P F J K,N M O R,P M R S,P F M T,P D F M],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B D F,k A O F,k B I K,k B L D,k E B S,k E G R,k E L R,k E L S,k A A I,k A A K,k A M K,k A O E,k B L B,k K K S,k D A I,k D I F,k D Q M,k E T A,k G S E,k L O I,k G B Q,k A L A,k G A K,k L Q J,k F T A,k K L F,k K L I,k E L J,k E I I,k E J R,k I L I,k J F M,k F F S,k F K M,k G S I,k A D M,k A D Q,k A G D,k G Q D,k G S K,k E O B,k L Q K,k J I J,k D E B,k G M O,k G Q O,k D O J,k J D O]),
  ([P B G I,P Q R S,P D M O,P J K Q,P E J K,P G I K,P I K M],[k A A A,k A A J,k I A D,k B I L,k A A I,k A G F,k G S E,k F K M,k I L F]), ([P F M O,P F J K,P F M T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L M R,k L O M,k E B S,k E L R,k E L S,k A A I,k E M B,k B D F,k G J R,k A S E,k G J Q,k B S I,k L Q G,k L Q I,k E S K,k L Q F,k K K S,k A O F,k L Q L,k E T A,k A O E,k F R E,k G D Q,k I T J,k G B Q,k D J I,k D I Q,k A S A,k J O I,k A J S,k F E K,k F O D,k F Q G,k F Q K,k F T A,k E S F,k K L F,k K L I,k J R G,k F Q R,k E L J,k E M K,k E R A,k J F S,k K A I,k D R G,k J I E,k L Q M,k D E O,k G M G,k G M K,k I L F,k G Q R,k F F S]),
  ([P I K M,P E J K,P J K O,P A B G,P Q R S,P F M T,P E F M,N F M O,P G L Q,N B D F,P G I K],[k A A A,k A A B,k A A G,k A A J,k B I L,k F T G,k G D Q,k A A I,k B A A,k D K E,k D I Q,k J L S,k J M Q,k F E O,k D R G,k G D I,k G M G,k I I J]), ([N B G I,P F J K,P F M T,P J K O,N F M O,N K O R,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k D Q K,k B L D,k B Q B,k A I D,k A A I,k B Q G,k A G Q,k B A A,k B L B,k A I E,k K L B,k A G R,k J L S,k D Q M,k B O I,k A E O,k D R G,k J L Q,k J L R,k K G F,k K G G,k A I O,k D E O,k D L I,k E T A,k D R D,k D R M,k A B B,k A B J,k A B M,k I F G,k J A E,k F D J,k E T Q,k F D A,k A G J,k D O O,k L Q Q,k E Q D,k G D I,k G I F,k I I J,k J B I,k G M G,k D I Q,k F E O]),
  ([N I K M,P F J K,N K O R,N F M O,P F M T,P J K O,P I L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B D F,k L Q R,k B Q B,k D T L,k E G R,k A A I,k B M S,k B Q G,k E I E,k E Q D,k G S E,k K L B,k K G F,k G S Q,k B O I,k E T A,k F J F,k G D I,k G K J,k G R Q,k I I T,k I D E,k L O I,k D D I,k D J I,k I F D,k I F E,k I F K,k G M T,k J E K,k J I Q,k D M G,k E L G,k E L J,k K Q D,k K I E,k G J O]), ([P G I K,P J K O,P F J K,P M O T,P F M T,P B G I,P I K M],[k A A J,k A A M,k I A D,k L Q E,k F R E,k L O I,k D D I,k I I T,k F B D]),
  ([P D F J,P M O T,P B G I,N J M O,P I L Q,N I J O,P O R S,P J K O,P F J K],[k A A A,k A A B,k A A J,k A A M,k L K R,k B D F,k I I T,k E G R,k A A I,k G A Q,k K G A,k E T A,k G D I,k E O B,k F R A,k I A B,k D D I,k F B D]), ([P F J K,P F M T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k L K R,k L M R,k L O M,k L Q O,k B L D,k D T L,k E G R,k A A F,k A A I,k B D F,k G J R,k B G E,k B L B,k J L O,k E M Q,k G J Q,k B D T,k L Q R,k L Q S,k G S E,k L R A,k L Q T,k I D E,k L O I,k E I F,k D D I,k D J K,k D T B,k I E J,k I F J,k A T B,k D M D,k D J S,k G M T,k I F E,k G R Q,k J I R,k F J F,k E L M]),
  ([N G L Q,N I J M,N D M O,P F L T,P I L Q,P A B D,P I L O,P F J T,P E F J,P D F J,N E J K,P M O Q,N L Q R],[k A A A,k A A B,k A A J,k A A L,k L K R,k E T G,k B L A,k E E Q,k E L F,k E L G,k D G R,k E E T,k A A I,k A A K,k E L J,k I T B,k A D T,k K Q D,k D I Q,k F I M,k F O K,k I G R,k K G O,k K J T,k K I M,k K I O,k B E G,k J M J,k B F I,k B F K,k B B O,k E A R,k I G T,k B B M,k D L B,k D O E,k I K G,k G S J,k F A R]), ([N D E G,N F G L,P A B D,P J O T,P B E J,N A M O,P D E K,N B D F,P G L Q,N J O Q,N K O Q],[k A A A,k A A B,k A A G,k A A J,k D K E,k E G R,k D J I,k A I T,k I D B,k J E K,k F G A,k A L D,k F D G,k A L B,k A B E,k F A R,k D E G,k G S L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N B D J,P B F I,N F G L,P J K O,N A M O],[k A A A,k A A B,k A A G,k D M J,k E E T,k E G R,k G R L,k G S L,k G M Q,k D E G]), ([N J M S,P J O T,P I L Q,N I J M,N A M O,P A B D,P D J M,P J K O,P F L T,P B E J,P D E K,N B D F,P G L Q,N K O Q,N D M O,P I K O,N B D G,N F J O,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k B M E,k E I D,k K G S,k B L D,k A A I,k B L B,k K I K,k K J T,k J M F,k J M I,k J M J,k B J L,k B J S,k D K E,k L R E,k D K G,k D L T,k B J R,k F E S,k I I R,k A K K,k D Q B,k L R F,k F A M,k F A R,k K I O,k A L B,k I K F,k B F K,k E A K,k J E I,k F M T,k D F G]),
  ([P J M S,N E J K,P D J M,P A B D,P E F J,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k F A L,k E G R,k A A K,k G S L,k F D M,k F O J,k D E G,k D I Q,k I T B]), ([N F G L,N B D J,P J K O,P M O Q,N D M O,P I K O,N K O R,P F G K,N B D F],[k A A A,k A A B,k A A G,k A A J,k L K R,k D K E,k B L D,k E G R,k A A I,k A L O,k I I O,k B L B,k G S L,k I I R,k D O T,k D Q B,k K F D,k L R F,k E T A,k F J F]),
  ([P G L Q,P D J O,N F M R,P F G L,N F J O],[k A A J,k L K R,k J R Q,k J M I,k A A I,k E T A,k G D F]), ([P L Q R,P D E F,P I K O,N B D F,N D M O,P I L Q,N F M R,N J M R],[k A A A,k A A B,k J S B,k K F S,k B L D,k E E T,k D K G,k B L B,k F O B,k I I R,k E A M]),
  ([N B D J,N D M O,P I K O,P I L Q,N J M S,P F L T,P A B D,P I L O,P F J T,P E F J,P D F J,N E J K,P M O Q,N J M R,P M R S,P J K O,N K O R,N G K L],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k A F I,k B L D,k D M J,k E E T,k E G R,k A A I,k A A K,k B L B,k A O R,k G S L,k A R O,k D O S,k L R J,k I T B,k D I Q,k F Q K,k I G R,k L R L,k L R K,k E T A,k L R D,k G D F,k F O B,k J M J,k E A M,k D K G,k I I R]), ([P F G L,N D M O,P I K O,P F L T,P I L Q,P A B D,P I L O,P F J T,P E F J,P D F J,N E J K,P M O Q,N J M S,N J M R,P M R S],[k A A A,k A A B,k A A J,k A A L,k L K R,k E T G,k B L D,k E E T,k I T B,k A A I,k A A K,k B L B,k D I Q,k A R O,k I G R,k F Q K,k L R L,k E T A,k K J T,k J M I,k J M J,k L R D,k D K G,k F O B,k I I R,k E A M]),
  ([N D M O,P I L Q,P A B D,P J K O,P F L T,P I K O,N B D G,P F O T,P D F K,P M O Q,P F K T,P I L O,P F J T,P E F J,P D F J,N J M R,N G K L,P O R S,P B F J,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k A O B,k E T J,k I I J,k E G R,k A A I,k A A K,k E R T,k A M M,k A O A,k A T D,k D O O,k K J F,k A M G,k A T B,k A M F,k D J S,k L R I,k K J R,k L R O,k L R M,k D K E,k F A M,k F T E,k K F S,k K I L,k E E Q,k E T A,k A Q F,k F J F,k A M S,k G R E,k A M K,k A Q D,k L R G]), ([P I L Q,N J M R,N G I L,P M O Q,P A B D,P J K O,P F L T,P I K O,N B D G,P F O T,P D F K,P F K T,P F J T,P E F J,P D F J,P O R S,P B F J,P D E J],[k A A A,k A A B,k A A G,k A A J,k L K R,k B L D,k B Q B,k E E T,k A A I,k B I O,k B M M,k A T T,k B K B,k A I F,k L R Q,k G D I,k L B I,k E T A,k K F S]),
  ([P D M O,P F G L,P A B D,P M O Q,P D E J,P K R S,N F J K,P M O T],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k F A T,k D Q G,k E B D,k E G R,k A A I,k A A K,k F F M,k G D I,k A I M,k A R O,k G O Q,k E L M,k A I L,k A R M,k A F T,k G S L,k D E I,k J Q A,k F S A,k D O O,k I T B,k K S T]), ([P F G L,N I J M,P A B D,P K R S,P F K T,P I K O,P I Q R,P J K O,P D E J,P M O Q,N F J K,P M O T],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k L R S,k B B S,k D Q G,k D S L,k E B D,k E G R,k B Q G,k A A K,k I I J,k B B R,k A M G,k E T F,k I T B,k A M F,k D K S,k D I Q,k L R I,k F O K,k E O L,k K G K,k K G S,k K I L,k E L M,k B F D,k I G S,k D O A,k F B O,k G T Q,k F B I,k I S F,k J G G,k D E D,k G S A,k G S K,k I I R,k F A I,k J O L,k I D S,k D K F]),
  ([N I J M,P F Q R,P K R S,P A B D,P I K O,P M O Q,N G L Q,P F K T,P I Q R,P J K O,P D E J,N F J K,P M O T],[k A A A,k A A B,k A A G,k A A J,k A A L,k L R T,k D I D,k D S L,k E G R,k A A I,k A A K,k D G T,k D O T,k E A G,k A E E,k A M G,k G M S,k G R T,k G S L,k F M T,k A E D,k A M F,k D J E,k A D K,k F A L,k F F M,k K G K,k I I G,k J G S]), ([P M O Q,P A B D,P O R S,P J K O,P B G I,N G I K,P F M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L R B,k B I K,k B L D,k B Q A,k E E T,k E G R,k E L R,k A A I,k A A K,k B B S,k D I D,k D Q G,k D S L,k E B D,k J K R,k D R G,k B L B,k G S E,k D A I,k B B T,k B E E,k B B R,k A E E,k G T D,k E T F,k D I F,k D T G,k L I E,k B E T,k B D R,k F I Q,k F S O,k D K S,k F A E,k F I K,k B G B,k B G E,k K J F,k K J G,k K Q I,k E I F,k E I O,k L R R,k B J I,k B O E,k E I T,k E J A,k E J B,k B J G,k K O G,k K O I,k B F J,k K O E,k E J K,k E J L,k B I I,k L S A,k F J A,k F R A,k G D L,k I A B,k L B I,k K J R,k D J K,k D I Q,k K M R,k F O B,k I G R,k E A M,k E A S,k I I R,k B B G,k D K J,k I G S,k J Q I,k J T D,k K K G,k B Q L,k F B I,k K L S,k I S F,k E L M,k J G G]),
  ([N D M O,P A B D,N F J K,N M O Q,P I K O,P J K T,P O R S,P J K O,P D G I,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k A Q G,k D M K,k I J E,k I K O,k I I J,k B B S,k B L D,k D Q G,k D S L,k D T L,k E B D,k E E T,k E F J,k E G R,k J K R,k A A K,k B B R,k B L B,k I K Q,k A M G,k E T F,k I J B,k I L D,k D I F,k A M F,k D K S,k E O B,k B L T,k B Q S,k L R I,k F J B,k F R A,k G D L,k B O O,k K J R,k B Q O,k D J K,k D I Q,k F O B,k I G R,k E A M,k E A S,k I I R,k B B G,k D K G,k D K J,k I G S,k J M J,k E I T,k E J A,k E J B,k K O G,k K O I,k K M R,k K O E,k E J K,k E J L,k J Q I,k J T D,k K K G,k B Q L,k F B I,k K L S,k I S F,k E L M,k J G G]), ([P I J M,P A B D,P E F J,P D M O,P O R S,N B D F,P B G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k E G R,k E L R,k E L S,k A A I,k F M I,k F T E,k G D L,k I A B,k D K E,k D I Q,k A G F,k F B A,k F B B,k F B J,k K K S,k K L F,k I L E,k E T A,k E L J,k K J J,k J Q K])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P A B D,N G I K,P B G I,P J K O,P O R S,P F M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k L R B,k L S B,k B L D,k E G R,k E L S,k A A K,k D I D,k D Q G,k D S L,k E B D,k B S G,k B L B,k G S E,k B E E,k G T D,k A M G,k E T F,k A R O,k B S F,k D T G,k B D M,k A M F,k A R M,k E I F,k L S D,k L S E,k E O B,k F A J,k F D K,k F F A,k F I F,k F I G,k F O G,k I A R,k G S L,k B S L,k E S F,k K L F,k D F E,k D E G,k E S K,k F B L,k E L J,k I S J,k J J M]), ([N B D F,P I K O,N B M O,N J M S,N A B D,P A E F,N K O R,N D M O,P F G K,P G L O],[k A A A,k A A B,k A A G,k A A J,k L K R,k D D O,k D D Q,k B L D,k E G R,k D D L,k I I O,k I I Q,k I I R,k B L B,k F G A,k F T E,k B K K,k E A M,k E A I,k K G J,k E K R,k G L T,k K F F,k K G K,k I B B,k E E J,k I L O]),
  ([N F G L,N J M S,N F J O,P F G K,P I K O,N B M O,N A B D,N G I O,N I O R,N D F L,N D F G],[k A A A,k A A B,k A A J,k A A M,k L K R,k B J Q,k D T K,k A L Q,k D S G,k D S I,k E G R,k D D I,k D D L,k A A I,k A O L,k K E R,k B J K,k F R A,k D D R,k E T A,k K G O,k I B B,k K G S,k K J T,k E E J,k B J R,k J M G,k I L O,k B K L,k K G K,k E K R]), ([N L Q T,N J M S,N F J O,P F G L,N I J M,N J M R,N E G L,N G I L],[k A A J,k L K R,k E B Q,k E J B,k A A I,k J M I,k K F S,k K J T,k E T A]),
  ([N G I K,P J K O,P O R S,P B G I,P F M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L R B,k L S F,k B I K,k B L D,k B Q A,k E G R,k E L R,k A A I,k E I E,k A A K,k B B S,k D I D,k E B D,k J K R,k D D G,k D D I,k D D J,k D D M,k B K D,k B L B,k B B T,k B E E,k B B R,k G O F,k F M T,k F O G,k F O I,k F O J,k F O K,k F R A,k B K B,k D I F,k B E T,k B D R,k K J F,k K J G,k K J R,k E O B,k K F T,k K G I,k K G R,k E A F,k G M E,k E I F,k E I O,k F K I,k K I L,k K I M,k I G R,k I I B,k I I I,k B F D,k B F I,k B J M,k I G S,k D G I,k G O I,k F E B,k I B E,k I D Q,k E B O,k L S G,k F J J,k I B A,k L S I,k L S J,k K I O,k K O E,k B J G,k E D K,k K G K,k D G M,k K L S,k G M A,k E E M,k I B B,k I L Q]), ([P B D F,N I O Q,P E F J,P G I K,P F K T,P J K O,P O R S,N I J M,P D F J],[k A A B,k A A J,k A A L,k A A M,k A F I,k F J L,k A E M,k A A I,k A A K,k B B S,k E T F,k F J M,k G T O,k B B R,k D D I,k E O B,k I D I,k F K I,k F K E,k I B E,k B F D,k F E B,k I G S,k G O I,k D G I]),
  ([N A B D,N L O S,P J K O,P E F J,N L O R,N I O Q,P F G L,P F L T,P O R S,N I J M,P I L O,P G I K,N B D F,P A F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k L K R,k D D O,k B I L,k D D G,k D D I,k A A I,k A A K,k F T G,k I D J,k F O K,k G O F,k E Q D,k A O R,k K I M,k F K I,k B F I,k I G R,k I I B,k I I Q,k I G T,k D I I,k B K S,k E L E,k G M E,k E L J,k F K F,k I B E,k J T E,k F E B,k D G K,k G O I]), ([P B M O,N D M O,P A B D,P M O Q],[k A A J,k A G E,k A A I,k A G G,k F E B,k A B D]),
  ([N B D M,N D M O,N I J M,P F L T,P A B D,N G I L,P I L O,P F J T,P E F J,P D F J,N E J K,P M O Q,N K O R,P F G L,N F M R,P J K O,N F K L],[k A A B,k A A J,k A A L,k L K R,k I A L,k I I T,k E D Q,k I T B,k A A I,k A A K,k D I Q,k B T B,k B B T,k G T Q,k D M M,k D O A,k F O S,k I G S,k J M K,k J Q M,k E L M,k K L S,k D S A,k L R D]), ([N B D J,P G Q R,N E J K,N E F L,N F J K,P L Q R,P K R S,N D M S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D M J,k E B D,k E G R,k D J A,k A A K,k I S G,k G S K,k F M T,k J I F,k J Q A,k D E D,k D M M,k F B O]),
  ([P L Q R,N D M O,P D E F,N K O R,N B D F,P G I K,P J K O,N B M O,N E J K,N E F L,N F J K,P K R S,N D M S,N K M S],[k A A B,k A A G,k A A L,k A A M,k L K R,k B B S,k E B D,k E D Q,k A A K,k B B R,k K L S,k F E I,k D K S,k E L M,k I S F,k L S R,k I B E,k I D I,k I D J,k D F J,k D K F,k J G G,k J Q M,k I G S]), ([N D M O,N J M S,N I J M,P F L T,P F J T,P F G L,N B D F,P G I K,P J K O,N F J K,N K M S,P O R S,P D E J],[k A A B,k A A G,k A A J,k A A L,k L K R,k E O L,k D K K,k K G R,k K J R,k I I J,k B B S,k B Q A,k D I D,k E B D,k J K R,k A A I,k A A K,k D B G,k I S S,k B B R,k K J S,k B O S,k A R O,k I J B,k D B J,k D I Q,k E I Q,k E O B,k F O K,k F Q K,k I G R,k K G L,k K I M,k J R G,k L S M,k B F I,k E R A,k L S O,k L S Q,k I G T,k F B I,k L S S,k E I T,k E T A,k L R D,k K J T,k J M I]),
  ([N M O Q,N I J M,P G I K,P E F J],[k A A G,k A A J,k A A L,k E O B,k E Q D,k A A K,k G D Q,k F O G,k D I Q]), ([P Q R S,N B D F,P G I K,P J K O,N I J M,P F L T,P F J T,N F J K,P O R S,P D E J,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D K K,k B I L,k B Q A,k D I D,k E B D,k J K R,k A A I,k A A K,k L B B,k L T A,k G L K,k F M R,k F S O,k G D I,k K O R,k E I O,k I I J,k F I K,k I S S,k K Q I,k D I Q,k F O J,k F O K,k E O L,k K I M,k B S T,k B F I,k L S T,k I G T,k D K E,k D M L,k A Q O,k I D J,k F B O,k I B E,k D E B,k G S K]),
  ([P D E F,N I J M,P F L T,P F J T,N B D F,P G I K,P J K O,N F J K,P O R S,P D E J,P D E K],[k A A B,k A A G,k A A J,k A A L,k L K R,k L T B,k B Q A,k D I D,k E B D,k E F J,k F O A,k J K R,k A A I,k A A K,k E T A,k L T A,k A R O,k B B T,k F O G,k F O I,k F O J,k A R R,k E O E,k K F S,k K F T,k K J G,k E O L,k K J S,k B J I,k E J B,k E I O,k F S L,k B J G,k K O E,k K G L,k E A G,k L S M,k L S T,k L R S]), ([N I J M,P J K O,N F J K,P D E J,P G I K,P F L T,P F J T,P O R S,P D E K,P F K T],[k A A B,k A A G,k A A J,k A A L,k L K R,k D I D,k D Q G,k D S L,k E B D,k A A I,k A A K,k L T A,k A M G,k D A I,k F I E,k A M F,k L I E,k E O E,k F I K,k K F T,k L S L,k L T D,k D D G,k D I Q,k G D R,k I S S,k E R A,k I I J,k F F M,k L R S,k L D K])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P L Q R,N B M O,P A B D,P B D M,N D M O,P D E F,P G I K,P J K O,N K O R,N E J K,N E F L,N F J K,P K R S,N K M S,N I K O],[k A A B,k A A G,k A A L,k K G F,k D S L,k E D Q,k J K R,k A A K,k E J B,k E T F,k K M M,k L S S,k F B I]), ([P M O Q,N E F I,P O Q T,P J K O,N J M T,P F I O,N I K O,P A B D,P B D M,P F G L,N J M S,N D M O,P D E F,P G I K,N K O R,N E J K,N E F L,N F J K,P K R S,N K M S],[k A A B,k A A G,k A A J,k A A L,k L K R,k L S O,k D S L,k E B D,k J K R,k A A I,k A A K,k L T F,k I G R,k E T F,k E I T,k E T A,k K J T,k J M F,k J M I,k J M J,k B L A,k E L G,k D K G,k E A R,k E L J,k K Q D,k K I F,k F B I,k K K K,k I S A,k D B R,k K J A,k E J L,k E B A,k I S B]),
  ([N L Q R,P A B D,P B D M,P F I O,N J M S,N I J R,N E F I,P J K O,N J M T,N M O Q,N D M O,N I K O,N B D F,N F J O,N J O Q,N G L Q,N G I L],[k L K R,k B L A,k E L G,k E I T,k E L J,k J M J,k D K G,k E A R,k I K M,k K I F,k E B A,k K K K,k B M J,k K J A,k K K I,k I S A,k F B I]), ([P J K O,P B G I,P O R S,P F M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L R B,k L S K,k B Q A,k E E T,k E G R,k E L R,k A A I,k A A K,k B B S,k D S L,k E B D,k J K R,k G S Q,k G S E,k B B T,k B E E,k A R O,k B E T,k B D R,k L T E,k B L E,k F L K,k F M J,k F M K,k F M L,k F M M,k F R A,k F T E,k G D L,k I A B,k F M O,k A E O,k E R T,k K J F,k K J G,k K J R,k D D I,k D I Q,k D L I,k E I O,k A B D,k E T F,k F B F,k F O B,k D K E,k L S E,k I Q M,k I Q O,k I G R,k I I A,k I I J,k I J E,k B O B,k E R A,k E Q O,k E A T,k B B I,k I G T,k L T G,k B Q S,k J M Q,k L T I,k K K S,k L T F,k F E D]),
  ([P K M S,N J M S],[k A A A,k A A L,k B Q L,k E M B,k B Q M]), ([P E F L,N J M T,P I L O,P F L T,P D E F,N D M O,N E I L],[k A A A,k A A B,k I G T,k A Q S,k E E T,k B F I,k F O B,k K I M]),
  ([P E F I,P F L O,N J K O,P A B D,N E F L,N B D F,P L Q R,P O R S,N J M S,P D E F,N D M O],[k A A A,k A A L,k I G Q,k E F A,k E M B,k F O B,k K G R,k J O T,k D L A,k D O D,k I F Q,k G S J,k F A I]), ([P D E F,P A B D,N L O Q,N J K O,P D E J,P E F J,P L Q R,N J M R,N F I L,N B D F,P O R S,N D M O,P I L O,P F L T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L K R,k D K G,k I G R,k B L I,k E G S,k E M G,k E M J,k E L R,k E M B,k A A K,k A J B,k J L J,k B L M,k B T D,k F O D,k F O J,k F O K,k I I I,k D I D,k K J S,k L T K,k L T L,k K L S,k E B K,k E L M,k L T M,k D G F,k D M O,k E A Q,k A D S,k F B O,k G T Q,k K F L,k K F S,k F G J,k F L K,k D E B,k D E D,k J A M,k J G A,k B K S,k E L A,k B J J,k K M O,k E J M,k F B I,k I S D]),
  ([P F L O,P G Q R,P I L O,N D M O,N B E F,N F J K,N I L Q,P A B D,P D E J,P K R S,N J K O,P D F L,P E F L],[k A A A,k A A G,k A A J,k A A L,k J L D,k I F Q,k I G T,k J A L,k D R T,k E G S,k E F M,k D Q D,k D I Q,k F S A,k F A I,k F E T,k F G A,k J Q A,k G S L,k D E I,k A B E,k G M B,k F D E,k I I I,k A G S,k D O K]), ([P G Q R,P A B D,N I J M,P I L O,N L O R,P F L T,N D M O,N B E F,N F J K,N I L Q,P D E J,P K R S,N J K O,P D F L,P E F L],[k A A A,k A A G,k A A L,k D Q I,k D S M,k L T Q,k E G S,k A A K,k B F I,k J Q R,k A M G,k K I M,k A M F,k F D O,k F A M,k D E I,k G S L]),
  ([P A B D,N B D F,P F L T,N D M O,N F J K,N J K O,P D E J,P L Q R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k D K K,k B D G,k D I E,k E B E,k E F Q,k E F R,k E G S,k E F I,k E F J,k J K R,k A A I,k E F M,k A A K,k B D E,k K L G,k B T D,k K K S,k B B T,k D K T,k D A L,k F I K,k G B D,k K R L,k K L A,k E I O,k J L D,k L T O,k A E L,k D I Q,k D J A,k G D L,k K F R,k K F S,k B B L,k B J I,k E F E,k B B K,k B J G,k B F J,k D L A,k B I I,k L T R,k B A Q,k B K T,k E L M,k B A O,k K L S,k I T B,k F R O]), ([N B D F,N D M O,P L Q R,P F M T,P O R S,N J K O,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L R B,k E F A,k E G S,k E M G,k E M I,k E L Q,k E L R,k A A I,k A A K,k B B S,k D I D,k D K K,k E B D,k J K R,k J L A,k K L G,k J L E,k K K S,k B B B,k B B T,k B E E,k D A L,k D K S,k D A G,k B D R,k F I K,k G B D,k G B B,k L T S,k K R L,k K L A,k B S F,k D D G,k D D I,k D D J,k D D M,k D D Q,k J K Q,k E I O,k F M T,k F O J,k F O K,k F R A,k I I I,k I I S,k K F S,k K G R,k L T L,k B B L,k E A Q,k K E R,k B B K,k I G Q,k E A G,k D G J,k J O R,k G L T,k G O G,k E L J,k F E B,k K G O,k I B D,k I L R]),
  ([N D M O,P L Q R,N J K O,P O R S,P F M T,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L M R,k L T T,k E F A,k E G S,k E M G,k E L Q,k E L R,k A A I,k E M B,k A A K,k B B S,k D S L,k E B D,k J K R,k J L A,k A E M,k F J J,k K K S,k D B K,k B B B,k B E E,k E T F,k F J O,k F J Q,k F J R,k D A G,k B D R,k D D I,k D D J,k D D M,k K R L,k L T K,k K J E,k F R A,k J K Q,k K L Q,k B S F,k K F S,k K G R,k E I O,k B J Q,k I L S,k K E R,k I I I,k J L D,k K G L,k K I M,k B J O,k D S G,k L T L,k B B L,k D Q D,k E A Q,k B F I,k J L B,k B B K,k A F E,k I G Q,k B K R,k E L E,k D G J,k E L J,k F K B,k G O G,k J T B,k F E B,k I L J,k I B A]), ([P D M O,P M O Q,P K R S,P D E J,N F J K,P M O T],[k A A B,k A A J,k A A L,k D I D,k D Q G,k D S L,k A A I,k A A K,k F F M,k F K I,k A M G,k G O F,k A M F,k L R S,k L D K]),
  ([P B G I,P F M T,P O R S],[k A A A,k A A B,k A A J,k A A L,k L K R,k L R B,k L T J,k E G R,k A A I,k E M B,k A A K,k D I D,k D Q G,k E B D,k B D G,k E F O,k E F R,k G S E,k B B T,k G T D,k A R O,k B D S,k K K T,k B T D,k A R R,k B G E,k D A G,k F S Q,k L I E,k F I K,k K J E,k K Q I,k B S F,k K O L,k M A B,k M A A,k B T S,k E G K,k E T A,k D A A,k G I E,k K L T,k B F F,k D J T,k F R O,k L T K,k F F B,k J A L,k F O J,k D F G]), ([P D E F,P A D M,N J M O,P K R S,N B G L,N F J K,P I L R,P I L Q,N B E F,N J M R,P G I K,P F L T,P F J T,P O R S,P F K T,P G L O,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k A E K,k D M R,k A J K,k B B S,k E E T,k F O A,k G I K,k A A I,k A A K,k A J J,k B B R,k D M L,k B L J,k A R O,k D O A,k J L B,k E Q B,k K J F,k L T D,k F O O,k F O B,k D M O,k J M L,k J Q B,k J R B,k I G S,k K J I,k D R M,k F F M,k F Q G,k J M Q])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P F M T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L R B,k M A D,k B L D,k E G R,k E L Q,k A A I,k A A K,k B B S,k D Q G,k D S L,k E B D,k J K R,k A G Q,k A I D,k B L B,k D B K,k B B T,k B E E,k B B R,k A I M,k A I O,k D E O,k D Q S,k D Q T,k A G R,k A I E,k D Q M,k B E T,k B D R,k A B J,k A B M,k A A S,k F B O,k F D K,k F D L,k F D M,k G O Q,k G Q F,k E T F,k E R T,k L T K,k D K S,k F D R,k K L Q,k J R G,k D R L,k E R A,k M A E,k D I Q,k G D L,k E O B,k K F T,k F G M,k D R D,k J B I]), ([N L Q R,N I K R,P E F L,N J M S,N B D G,P A B D,P E F I,N E M O,N B D F,P E F G,N D M O,P D E J,P O R S,P M O Q],[k A A A,k A A B,k A A G,k A A J,k L K R,k L T K,k B L D,k E G R,k J B I,k A A I,k E T A,k B L B,k G D L,k F J F,k K J T,k K L T,k K G R,k K G S,k E M G,k B J Q,k I I J,k B J R,k I S S,k I T B,k E I F,k D K E,k E E Q,k J B M,k D Q B,k L R F,k G R E,k I K F,k I K J,k D Q A,k D L R,k G R T,k B J K,k I G J,k K G O,k J G R,k E G L]),
  ([P J K O,P E I K,N D M O,N G L Q,P E F G,P D E J,P O R S,N J M S],[k A A B,k A A G,k A A J,k I I J,k K J R,k I S S,k I T B,k E I G,k D O T,k I I G,k G R T]), ([N J M S,P K R S,P E F Q,N F J K,N B E F,P A B D,P I L O,P E F L,P E F G,P O R S,N B D F,P E F I,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k L T K,k D K K,k D I D,k E F I,k E F J,k E G R,k A A I,k E F M,k A A K,k B S Q,k L B B,k K L R,k G D L,k D B K,k F I E,k B R K,k F S O,k K G K,k K G R,k K G Q,k E O E,k J B I,k J B O,k D R D,k D T J,k G S E,k F A E,k M A B,k M A G,k K E R,k K F S,k K L S,k B B L,k E G Q,k E L M,k B B K,k J G S,k D L A,k M A I,k L T Q,k B F G,k E G L,k K G O,k J I B,k I I I,k J A O,k G R T,k F E T,k L K S]),
  ([P K R S,P A B D,P E F Q,N F J K,N B E F,P I L O,P E F L,P E F G,P O R S,N B D F,P E F I,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k D M R,k M A F,k D K K,k M A J,k D I D,k D Q G,k E E T,k E G R,k A A I,k E F M,k A A K,k D L E,k L B B,k G E E,k D A I,k F D M,k F I E,k F I M,k A M F,k F S O,k L I E,k E O E,k F A L,k L R I,k J B I,k J B O,k F I K,k G S L,k D E J,k K F T,k D E G,k G S D,k E J G,k F R O,k L R S,k K M O,k I I J,k E F O]), ([N D E F,P M O Q,P O R S,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M A F,k B B S,k B L D,k D I D,k D S L,k E F I,k E F J,k E G R,k J K R,k A E M,k D D G,k D I Q,k D I R,k D J A,k D J E,k A A I,k A A K,k B B R,k B L B,k L B B,k A E L,k D L E,k G D L,k D A I,k B B T,k D K S,k B J A,k F S O,k A M F,k L I E,k J B I,k F I K,k G B D,k K F T,k K L A,k D T J,k E I O,k F A E,k J B O,k M A K,k D L M,k B T D,k B T K,k E K R,k K O E,k B T E,k B T J,k E F E,k B K K,k K F S,k J B K,k E T A,k D O S,k E E O,k B T F,k F J F,k G S L,k B K M,k F A L,k G R E,k K J T,k I K I]),
  ([N B E F,P D J K,P J K O,P M O Q,N F I L,N I L R,P B E I,N E F G],[k A A A,k A A B,k A A J,k L K R,k D D T,k D M M,k E B S,k A A I,k J O M,k G M O,k E L M,k G R L,k F J F]), ([P E F L,P J K O,P M O Q,N F J K,P D E F,N D M O,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k I G T,k D S L,k E B D,k E E T,k E G R,k I D O,k J K R,k A A I,k A A K,k B F G,k F M T,k A O R,k E I Q,k B B B,k F O J,k E G L,k A M J,k B B I,k A L T,k B B J,k A J B,k A R B,k I I I,k F O B,k K G O,k D O L,k M A M,k G S J,k I B E,k F E B,k F M R,k G O G,k E L M,k D G E,k J O M]),
  ([P E F I,P E Q R,P D F J,P J K O,P M O Q,P E F J,N E F L,N G I Q,P G Q R,P L Q R,N J M R,P O R S,P B E F,P D E F,N D M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k A J E,k I G Q,k B Q A,k E E T,k E G R,k A A I,k A A K,k A J D,k F K R,k G S J,k F K Q,k K J G,k B B B,k F L B,k K F S,k E B K,k K G R,k B J G,k B B Q,k J O S,k E A G,k D G E,k J O R,k G O G,k E L J,k F E B,k K G O,k I B E,k B B M,k I D S,k D K F,k E T D,k I B A,k D D M,k I L J]), ([P A B D,P K R S,P D E F,N D M O,N A B E,N K O R,P G Q R,N D F I,N D F G,N F K L,P M S T,P B D M,P D F J],[k A A L,k A A M,k F B I,k A A K,k E T F,k D K F,k D K S,k G S A,k J Q M,k I S F,k D E D,k I G S,k J G G]),
  ([N I J M,N E F I,P J K O,P M O Q,P E F J,N K O R,P E Q R,P I L O,N D M O,P D E F,N A B E,P G Q R,N F K L,P B D M,P D F J,N G I Q,N G I L,P L Q R,N J M R],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k D E A,k E I B,k K F S,k E L R,k A A I,k A A K,k B J G,k D I G,k D T I,k E A Q,k E J B,k B T B,k F L B,k I I S,k K O E,k E O L,k A L L,k K G K,k M A R,k D D I,k D D J,k D D M,k G M E,k I I I,k I L Q,k D G O,k A D R,k G O I,k F E B,k I B E,k I D I,k I D Q,k E I F,k D G M,k I B B,k G M A]), ([N I L Q,P G Q R,N D M O,N A B E,N K O R,P D E F,P A B D,N D F G,N F K L,P B D M,P D F J,P I L O,N K M S,N E F I,N G I L],[k A A A,k A A B,k L K R,k E A Q,k E J B,k E L R,k I I S,k K M M,k K O E,k M A R]),
  ([N Q R S,P B E F,N D M O,N J M R,N F K L,P D F J,N G I L,P J K O,P M O Q,P E F J,N E F L,P O R S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k B Q A,k E G R,k A A I,k A A K,k E E M,k E L M,k E R R,k E R T,k E T A,k K J G,k A R O,k F B O,k F L B,k G T Q,k E I O,k F L I,k K J R,k L T K,k J R J,k M A Q,k M A S,k F R A,k F T E,k D D I,k E T F,k M A T,k K G F,k L R L]), ([N E F I,P A B D,N A B E,N E F L,P M O Q,P J K O,P O Q T,P B D M,N D M O,P D E F,N K O R,N F J K,N K O Q,P D F I,N D M R,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k D E A,k L S O,k E A S,k B B S,k B L D,k D Q G,k D S L,k E B D,k E G R,k J K R,k A A I,k B Q G,k A A K,k E S L,k B B R,k B L B,k A G I,k F L A,k F L B,k F L D,k E A M,k I B J,k M B A,k L T K,k I I R,k I Q D,k F J F,k E I F,k E R A,k G R J,k L T G,k A Q O,k D F O,k D E B,k I D J,k G S K,k F A I]),
  ([P A B D,P B E F,P O R S,N D M O,P M O Q,P J K O,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k L S O,k M A L,k B B S,k B L D,k B Q A,k D S L,k E B D,k E E T,k E F J,k E G R,k J K R,k A A I,k B Q G,k A A K,k B B R,k B L B,k I B G,k F K Q,k D A I,k A R O,k E T F,k F B O,k F L A,k F L B,k G T Q,k B J A,k D A G,k L I E,k K J F,k K J R,k K J S,k L T K,k E A F,k F L G,k F B F,k M A O,k J O B,k M B A,k F J F,k K J T,k K L S,k B M G,k E F T,k E B L,k E I T,k J M J,k D K G,k M B B,k F K R,k G S J,k I B F,k I O J,k K G R,k K G S,k F A I,k G R E,k J O O,k J O Q,k I D G,k I K G,k B J R,k E K R,k D L B,k E A K,k K G K,k B B M,k I K F,k K G O,k D K E,k E L J,k J O K]), ([P B E F,P J K O,N D M O,P O R S,P M O Q,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M A L,k M B D,k B B S,k B L D,k B Q A,k D S L,k E B D,k E F J,k E G R,k J K R,k A A I,k A A K,k D D I,k D D J,k B B R,k B L B,k I G R,k F K Q,k F L A,k F L B,k F L D,k F R A,k I I B,k B J A,k K J F,k K J G,k K J R,k K J S,k L T K,k K F T,k K G R,k E A F,k E I O,k M A O,k D I I,k I I I,k E B K,k M B A,k G M E,k F M R,k K L S,k I B E,k E D K,k I D I,k I D Q,k K I O,k E I F,k E B O,k L S J,k D G D,k L S G,k F J J,k I B A,k L S I])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P J K O,N D M O,P O R S,P M O Q,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M A L,k M B E,k B B S,k B Q A,k E B D,k E E T,k E G R,k J K R,k A A I,k A A K,k B B R,k I G R,k F M T,k F O I,k F O J,k F O K,k D O A,k D M L,k D M M,k K J F,k K J R,k K J S,k I G S,k M A O,k E G E,k J M K,k J Q L,k J Q M,k D O D,k D O E,k E L J,k E L M,k J Q Q,k J T J,k K J T,k E I T,k K K K,k J M J,k D B R,k D M O,k E L I,k F O B,k K G M]), ([P E F I,N E F L,P E Q R,P M O Q,P E G L,P E F J,P I L O,P G Q R,N E I L,P L Q R,P L R S,P O R S,P D E F,N D M O],[k A A A,k A A B,k A A J,k A A L,k A R A,k A Q M,k E E T,k A A I,k E M B,k A A K,k F E G,k F O B,k B B B,k F O J,k K G O,k J I D,k J O M,k D F J,k D G E,k D M M,k I D Q,k G O G,k G S J,k F E B,k F A I,k D D M,k G L T,k I L R,k I B D]),
  ([N E F I,P I R S,N F I L,P M S T,P D F J,P G Q R,P L R S,N J M S,P E F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k D M O,k E A R,k E G R,k A A K,k K G O,k F B O,k G T Q,k F L K,k F R A,k D E D,k D D I,k J G A,k E T F,k F B I,k D K G,k I S D]), ([N G L O,N D M O,P D E F,P E F J,P O R S,P M O Q,N F I L,P D F J,N G I L,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k E E T,k E G R,k E L Q,k A A I,k E M B,k A A K,k F M T,k D B K,k F O J,k L T K,k K L Q,k K L R,k K L T,k E B O,k E F D,k E L A,k B K S,k E E M,k E L M,k E T A,k K M O,k B J J,k E L J,k E J M,k M B I,k A J E,k F O B,k I I I,k K G O,k M B G,k J O M,k I D O,k D G E,k D M M,k G M M,k G O E,k G S J,k A B R,k F A I,k F E A,k D D M,k G L T,k I L R,k I A T]),
  ([N D M O,P M O Q,P O R S,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M A L,k M B F,k D S L,k E B D,k E F I,k E G R,k J K R,k A A I,k A A K,k E F O,k F M T,k D A I,k D B K,k A R O,k F E I,k F O I,k F O J,k L I E,k L T K,k F Q K,k K L Q,k K L T,k E I O,k E R R,k E T A,k J L D,k J R J,k M B J,k J L B,k A Q Q,k E A G,k A Q O,k B J G,k D F I,k K F S,k F R A]), ([P M O Q,N F J K,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M A L,k M B K,k D I D,k D Q G,k D S L,k E B D,k E E T,k E F J,k E G R,k J K R,k A A I,k A A K,k A J F,k A T T,k F M T,k F F M,k F K I,k G D I,k F I E,k F O I,k A I F,k G O T,k G O F,k E T A,k L B I,k D G D,k E O E,k K F S,k L R S,k E J B,k K O E]),
  ([P J M O,P E F J,P B F J,P D F J,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k E G R,k E L R,k E L S,k A A I,k A A K,k A M G,k F D K,k F M F,k F M G,k F O G,k I A S,k A M F,k K K S,k K L F,k D D G,k D I Q,k E T A,k E L J,k F A J,k F M A,k B L A,k G S L,k J F K,k D E G]), ([P D M O,N L Q R,N F J K,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M B L,k B L D,k D Q G,k D S L,k E B D,k E E T,k E F G,k E G R,k J K R,k A A K,k B L B,k M B M,k K K Q,k A I M,k A R O,k E O B,k B T Q,k F G I,k F G O,k F R A,k F T E,k G D L,k E S O,k D D I,k D I Q,k E T F,k F O B,k F Q K,k D K E,k L S E,k A I O,k D E O,k D Q M,k D Q T,k D R M,k A B G,k A B L,k J R G,k J M Q,k F B O,k E R A,k F D Q,k D M O,k K J I,k J Q B]),
  ([N L Q R,N F J K,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M A F,k M B L,k M B O,k B L D,k D Q G,k D S L,k D T L,k E B D,k E E T,k E F G,k E G R,k J K R,k A A K,k B S G,k A Q G,k D M K,k B L B,k L B B,k I K Q,k M B M,k A T T,k K K Q,k E I T,k B S F,k I L D,k I K L,k E K G,k E O B,k B T Q,k E F O,k B L T,k B Q S,k A T M,k K B K,k F L K,k F R A,k G D L,k G F M,k E S O,k B O O,k D K D,k A E O,k D D I,k D J I,k D I Q,k A L J,k D L I,k E T F,k F B F,k F O B,k I G R,k J E S,k I Q M,k E A M,k E A S,k J M J,k L T I,k D K G,k I I R]), ([N D M O,N K O R,P L Q R,P D E F,N J M R,P A B D,N D F G,N F K L,P D F J,N K M S,N E F I,N G I L,P E F J,N M O Q],[k A A A,k A A B,k A A L,k L K R,k D M K,k E L Q,k E L R,k A A K,k E R T,k K K R,k K L S,k A R O,k E T F,k E I O,k E L M,k F Q K,k D K F,k J Q M,k I G S,k D O A,k F B O,k M A T,k K G F,k L R L]),
  ([N F J K,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M B L,k M B Q,k B B S,k D Q G,k D S L,k E B D,k E E T,k E F J,k E G R,k J K R,k A A K,k B S G,k B B R,k M B M,k A T T,k K K S,k B S F,k E K G,k E O B,k A I F,k E F O,k F R A,k F T E,k G D L,k G F L,k G F M,k D D I,k D I Q,k K J R,k L T K,k E T F,k F O B,k M B R,k F F O,k L S E,k G O R,k D E O]), ([N M O Q,N A D M,P O R S,P M O R,N B D M],[k A A A,k A A B,k A A J,k A A L,k A A M,k D R S,k E B S,k E G R,k B S G,k A A K,k A S E,k B S F,k G K B,k E M G,k E K G,k E O B,k G T G,k I A B,k F S Q,k J D D,k J E Q,k D R G,k D E R,k G O R]),
  ([P I J M,N A D M,P L Q R,P I Q R,P D E F,P O R S,N B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L F L,k M B S,k B L G,k B L D,k E B S,k E G R,k E L Q,k E L R,k A A I,k A J M,k F O D,k A S E,k B I R,k F G I,k G F L,k G F M,k I A B,k I T I,k K K S,k D B K,k B I Q,k E R T,k L T K,k F S Q,k F Q K,k K L Q,k J R J,k E M R,k D E R,k J D E,k A B G,k G O R,k G O L,k D R I,k D M S,k J S J]), ([N B G J,N A D M,N E F J,P D E F,P M R S,P L Q R,N B E G,N G J L],[k A A A,k A A B,k A A L,k D E T,k D O F,k D R I,k D R G,k E M B,k A B J,k I T L,k F Q K,k G O L,k J S J,k D M S]),
  ([P A B G,N I J M,P L Q R,P M R S,P F J K,N A D M,N A D F,P B G J,N E F J,N A D J],[k A A A,k A A B,k A A L,k A A M,k G M I,k G M K,k E G R,k E L R,k E M B,k A A K,k A M D,k G M R,k B D A,k G A K,k G B A,k G Q A,k K F S,k I T A,k D Q S]), ([N B G I,N F M O,P M R S,P D E F,P I Q R,N A B G],[k A A G,k A A M,k D E Q,k D E R,k J A E,k J R J,k F Q K])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P D M O,P L Q R,P D E F,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M A F,k M B S,k B L D,k E B S,k E E T,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k A T T,k K K S,k F O D,k B D A,k F F O,k F K J,k G K B,k L I E,k I A A,k M B T,k A O T,k G J L,k G S M,k G D I,k A Q B,k K L A,k E L M,k E R R,k A D L,k E M R,k M D A,k D G B,k E O E,k B G D,k I S Q,k J L T,k A D F,k A F L,k M D B,k M D D,k M D E,k G S G,k G S I,k A M A,k G A K,k G T R,k G B A,k K F S,k I T A,k D I G,k E I O,k E J B,k K O E,k G A A,k L O J,k G M O,k G O L,k D O K,k J A I]), ([N E I L,N I J M,P B G I,P M R S,P L Q R,N K M R,P A B D,N B E I],[k A A A,k A A B,k A A J,k A A L,k D O K,k B L D,k E G R,k D J L,k A A K,k K F S,k K G D,k B L B,k B E D,k G A K,k D O J,k B E B,k G S G,k I E F,k E T M]),
  ([P G I L,P A B E,P B G I,N E J L],[k A A A,k A A B,k A A L,k A A M,k G S S,k E M B,k I T D,k F D E]), ([N D F J,P D F M,P B G I,P M R S,P L Q R,N I J M,P A B E,N D M O,P F J K,N E F K],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k A M I,k D R S,k E G R,k E L Q,k E L R,k A A S,k A A I,k E M B,k G S E,k G S G,k I D E,k G J L,k E T M,k E T O,k D J K,k K L A,k J S L,k J T S,k K A D,k I T A,k K L S,k K F S,k E I O,k E L M,k E J B,k K O E,k K A A,k J I F,k F D E,k I I J,k A G S,k E M G,k D O K,k J S M,k J A D]),
  ([P D F J,N I J M,N D M O,P I L O,N E F K,N E F I,P L Q R,P A B E,P M R S,P F J K],[k A A A,k A A J,k A A L,k A M D,k I I T,k A A I,k E M B,k A A K,k E M G,k F F F,k G A K,k G B E,k K F S,k J A D,k E A Q,k D O K,k I I S,k G M D]), ([N I J M,P A B E,P L Q R,P M R S,P F J K,N F M T,N B D G,P B G I,P D E F,N D M O,N J M O],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k E D A,k E I A,k E O E,k B L D,k E L Q,k E L R,k A A S,k A A I,k E M B,k A A K,k G S E,k B G D,k F O D,k G J L,k B D A,k A Q R,k G S I,k K L A,k F B Q,k E M R,k I I K,k M D I,k E I O,k M D K,k I D E,k M D J,k D J K,k I F B,k A R T,k D K A,k A J Q,k J A I,k J K O,k M D G,k D M A,k G O A,k F G R,k F I K,k K L S,k E O K,k E L M,k B G L,k I L K]),
  ([N E I L,N F M S,P F J K,P L Q R,N D M R,N B E I],[k A A A,k A A B,k A A J,k L K R,k D O K,k B L D,k D J L,k K F L,k B L B,k K A A,k D O J,k E R A,k I O O]), ([P A B E,P B G I,N D M O,P L Q R,P M R S,P D E F,P F J K,N F M T,N J M O,N A B G],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k A B I,k B L D,k E B S,k E G R,k E L Q,k E L R,k A A S,k A A I,k E M B,k A A K,k A E O,k G S E,k F O D,k G J L,k B D A,k M D L,k G S I,k K L A,k F D D,k F M L,k F R A,k I A B,k I A F,k I T I,k F B Q,k E M R,k L T K,k D J K,k F B F,k F D I,k F B S,k F B T,k I I K,k K L S,k M D M,k M D I,k E L M,k J K B,k E I O,k E J B,k J A D,k K O E,k J S M,k K A A,k E M G,k J I F,k I I J]),
  ([N G I L,P A B D,N I J O,N D M O,P B G I,P E G Q,P G Q R,P J R S,P O R S,P B D M,N K M S,N E F J,P E I L,N I L Q,N L O Q],[k A A A,k A A B,k A A J,k L K R,k M A D,k M B S,k J G E,k E J B,k E I O,k E G R,k E L R,k A A I,k B E L,k J T I,k I T T,k G S E,k K M M,k K O E,k B E K,k B G Q,k F B I,k B G I,k K A A,k K A E,k I S E,k J I F,k J I L,k G S G,k I I J,k E T I,k E M G,k I E S,k J S M]), ([P I J M,P D G I,P B G I,P E G Q,P O R S,P E I L,P L Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k L K R,k M B S,k M D F,k B L G,k B L D,k E G R,k E L Q,k E L R,k A A I,k F O D,k F M K,k F M L,k F R A,k G S E,k I A B,k I J D,k I T I,k J K S,k D B K,k G S I,k E R T,k L T K,k D D I,k F L I,k K L Q,k K L S,k J R F,k J S L,k E M R,k E L M,k E Q B,k I I K,k A R G,k A Q T,k J S B,k M D Q,k I D M,k I S T,k E T I,k I J A,k G S G]),
  ([P G I L,P J L R,P B G I,N D M O,P J L O,N L O R,N E F J,N E M O],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k E G R,k E M B,k I S T,k I T D,k J D B,k G S E,k I J A,k B O K,k I E I,k G S G,k I D E,k E R L,k D D I,k K A B,k E T O]), ([N K M S,N I J O,P B G I,P E G Q,P O R S,P E I L,N A B I,P L Q R,P D E F,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M A D,k M B S,k A B O,k M D F,k E M E,k B L D,k E G R,k E L Q,k E L R,k A A K,k F O D,k G S E,k K L R,k K K S,k K L S,k G S I,k B T R,k E M S,k G K B,k L I E,k E L M,k I I K,k B S R,k M D O,k A R G,k A T B,k J I I,k J I O,k A Q T,k D E F,k A I B,k F L S,k M D S,k E I O,k I I I,k J A I,k D D J,k F L I,k J R F,k J S B,k E Q B,k D F D,k M D Q,k I A L]),
  ([N B E I,P E I L,P D E F,P B G I,P O R S,P L Q R,N A B E],[k A A A,k A A B,k A A J,k A A L,k A A M,k A G O,k M A D,k M B S,k M D F,k A B K,k E G R,k E L Q,k E L R,k A E S,k A A I,k E M B,k A A K,k D E D,k G S E,k K K S,k A F Q,k G K B,k L I E,k I J D,k M D R,k G J L,k E O E,k K L A,k B G D,k M D T,k F R O,k F T O,k J T S,k I T D,k G S G,k I D E,k E I O,k D D I,k J A I,k E T O,k A J R,k A J Q]), ([N D E I,P B E I],[k A A J,k A E T,k A F A]),
  ([P E I L,P B G I,P L Q R,P O R S,P D E F,N A B E],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k M B S,k M D F,k M E A,k B L D,k D R S,k E B S,k E G R,k E L Q,k E L R,k A A R,k A A I,k E M B,k G T A,k M E B,k A G S,k G S B,k K K S,k F O D,k G T I,k I I I,k L I E,k F S Q,k F M Q,k K L A,k E I O,k E M R,k I S T,k I T D,k I I K,k G J T,k I J A,k F L O,k M D S,k I D E,k K L S,k D F J,k E L M,k J I I]), ([P E J K,P B D F,P I L O,P D E J,P A B D,P M R S,P L Q R,P B E J,P D E K,N D M O],[k A A A,k A A J,k A A L,k A B A,k A K Q,k I I J,k G S R,k A A I,k E M B,k A A K,k E M G,k F A I,k G T T,k I A G,k B D A,k A F R,k F B F,k F D R,k E T I,k I O S,k J S M,k K F L,k I F A,k D M F])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P L Q T,P J K R,P F J K,N F M T,N K M S],[k A A A,k A A B,k L K R,k E L R,k K M M,k K O E,k B G Q,k K A A]), ([N D F M,P E G L,N L O R,N F M T,P L Q R,P I L Q,N J M O,P D E M],[k A A L,k L F L,k A J Q,k A A K,k E O E,k K F S,k B G D,k K B S,k J A G,k D A O,k E L D]),
  ([N D F J,P E G Q,P O R S,P A B D,P L Q R,N I J O,N G I L,N K M S,N E F J,P I L O,P B E J,N D M O,P B G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k M A F,k M B S,k B L M,k E M E,k E G R,k E L Q,k E L R,k A A K,k G S E,k G S G,k I D E,k K L R,k K K S,k K L S,k B D A,k I I K,k D J I,k G K B,k L I E,k E L M,k E T I,k A T B,k B S R,k D J S,k J I O,k M E E,k A L F,k J I F,k K B R,k M E F,k B T J,k E J B,k D S T,k K G A,k M E G,k E T O,k K A A,k K A E,k B T D,k B D B,k B F B]), ([P E G Q,P A B D,N K M S,P L Q R,P O R S,N E F J,P B G I,N D M O,N E I L,P B E J],[k A A A,k A A B,k A A J,k A A M,k M B S,k E B S,k E L Q,k E L R,k D J L,k K L R,k A K G,k I I F,k E D I,k I J F,k M E I,k I I T,k E M G,k E M I,k E M J,k B T D,k G A A,k L L O,k K F L,k K M M,k E D M]),
  ([P A B D,N K M S,N A B E,P L Q R,P O R S,N E F J,P B G I,N D M O,N E I L],[k A A A,k A A B,k A A M,k A A O,k M B S,k D E E,k E M E,k D R S,k E G R,k A G S,k M E J,k D E D,k D F J,k G S K,k I D E,k F A I,k A M D,k A M B]), ([N A B D,P I L O,N D M O,N E F I,P L Q R,P M R S,P F J K],[k A A A,k A A B,k A A J,k A A L,k A A M,k E G R,k D D I,k E M B,k A A K,k F R A,k I D E,k F J K,k G A K,k D D Q,k K F S,k I I S,k E A Q]),
  ([P B G I,N A B G,P L Q R,P D E F,P O R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k M A D,k M B S,k M D F,k B L D,k D T L,k E B S,k E E T,k E G R,k E L Q,k E L R,k A A I,k E M B,k A A K,k B L B,k K K S,k F O D,k B B B,k G K B,k L I E,k A Q R,k G J E,k G J L,k M D O,k K L A,k A A R,k M E D,k D E E,k D F K,k E D G,k M E L,k M E K,k F G R,k F M D,k F T O,k J T S,k L T K,k G M T,k G S M,k G S F,k F L L,k D M D,k D M I,k D E B,k E T O,k E O E,k A K M,k B G D,k A J Q,k I F J,k I F K,k J A G,k D M F,k E L A,k K G D,k L L R,k F L M,k K M K,k E D E]), ([N A B G,P L Q R,P D E F,P O R S],[k A A A,k A A B,k A A L,k A A M,k L K R,k M A F,k M E M,k E L R,k E M B,k A A K,k D E O,k D E S,k K K S,k B D A,k J K L,k L I E,k F Q F,k F Q K,k M D E,k J S L,k E R R,k I T A,k K L S,k F O S]),
  ([P O R T,N B E J,P J L O,N D M O,P D E F,P A B G,P G I L,P L Q R,P F J L,N F M T],[k A A A,k A A B,k A A G,k A A L,k A A M,k E E T,k E L R,k J L I,k A T T,k K K S,k D A Q,k K D G,k D A O,k J L T,k B G L,k J S J,k J S L,k D O Q,k D R I,k I T A,k I I K,k F E J,k G M G]), ([P G I L,P A B E,P D E F,N L O R,P J L O,P A B G,P L Q R,N F M T,N D M O,N E F J],[k A A A,k A A B,k A A L,k A A M,k E M B,k I S T,k I T D,k F D E,k M E Q,k E R G,k J B B,k J D B,k A K A,k A L J]),
  ([N B G I,N K M S,P D E F,N D M O,P M R S,P F J K,N F M T,P L Q R,N L O R,P A B G],[k A A A,k A A B,k A A G,k A A J,k A A M,k B S R,k B T R,k E M E,k B L D,k A I D,k A G Q,k F O D,k B L B,k E M R,k A I E,k A G R,k D Q M,k A B J,k M E R,k A I O,k D Q S,k A I I,k K F L,k K G D,k D Q J,k M E F,k F R E,k I T J,k I G T,k D R Q,k D J I,k F Q K,k A Q O,k J R Q]), ([N G I L,N K M S,P O R S,P D E F,P L Q R],[k A A A,k A A B,k A A L,k M A F,k M B S,k M D F,k M E O,k E M E,k E B S,k E G R,k E L Q,k E L R,k A A K,k F O D,k K L R,k K K S,k A Q R,k E I Q,k G K B,k L I E,k M E L,k M E S,k F D S,k G O B,k F I K,k K F S,k D T I,k F A E,k M D L,k M E D,k M E K]),
  ([N K M S,P L Q R,P O R S,P D E F],[k A A A,k A A B,k A A L,k A A M,k M A F,k M B S,k M D F,k M E O,k M E T,k E M E,k B L D,k E L Q,k E L R,k A S K,k F O D,k K L R,k K K S,k A S J,k E M S,k L I E,k M E R,k M E S,k M E D]), ([P L Q R,P D E F,P O R S],[k A A A,k A A B,k A A L,k A A M,k M A F,k M B S,k M E O,k M F A,k B L D,k E G R,k E L R,k E M B,k A A K,k B S M,k B L B,k F G R,k B D A,k D A L,k G O B,k F O S,k G J L,k D Q M,k G F T,k E Q K,k K G D,k B G L,k D Q S,k J S L,k I T A]),
  ([P K M S,P G I L,N L Q R,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k B L D,k A A I,k B S M,k E M B,k I T D,k E T A,k B L B,k B T S,k G J O,k D B M,k B J B,k E S T,k D A J,k G F T,k L R B,k G I A,k E Q D,k E Q I,k K Q D,k B G G,k E R J,k J O E]), ([P I L Q,P G I L,P Q R S,N L O Q],[k A A G,k A A J,k A A M,k B O I,k J O I,k A A I,k J B B,k G F G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P I L O,P M O S,P D E F,P G I L],[k A A G,k A A M,k J L R,k A A F,k F Q G,k B O D,k I T K]), ([N D M O,P G I Q,P Q R T,P L R S,N F M T,P G I L,P D E F,P F K O],[k A A A,k A A B,k A A J,k A A M,k I G S,k E L S,k A A I,k I T A,k K D I,k K A G,k J D L,k B G Q,k A K A,k K Q D,k A L J,k J E Q]),
  ([P G I Q,P G I L,P D E F,P Q R S,P Q R T,P L R S,N F M T,P F K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M F G,k B L D,k E L S,k A A I,k B L B,k K L F,k G D I,k B J B,k E Q D,k J M O,k I T J,k F Q G]), ([P G I L,P D E F,N F M T,N L Q R,P F J K],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k M F D,k B L D,k E G R,k E L Q,k E L S,k A A I,k E M B,k I T D,k E T A,k B L B,k E M T,k F O D,k G L Q,k K L T,k I S T,k M F E,k E M G,k J M M,k B O M,k E R J,k B O L,k E R L,k K L F,k M F I,k M F F,k D R E,k B M L,k G S E,k F R S,k I E I,k I I J,k E Q R,k G D I,k G B L,k J M T]),
  ([N F M O,P Q R T,N G I L,P D M O,N L Q R,N E F J,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k E I T,k L L K,k E B S,k E E T,k E G R,k A A I,k D D F,k E M G,k A Q R,k A T T,k G D J,k B D F,k J L S,k J M R,k J M S,k B D T,k A R B,k E J R,k E O B,k K L I,k F R A,k D D I,k D J I,k F B B,k A Q O,k I A B,k J M Q,k A I O,k D R M]), ([N B G I,P J K Q,P Q R S,P B G J,P F J K,P F M O,P D E F,P I K M,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k F O E,k D E O,k B L D,k A I D,k A A I,k E M B,k A G Q,k G M K,k B L B,k A I E,k A G R,k D Q M,k A B M,k A B J,k I T J,k F D J,k F B R,k F E K,k G Q R,k A G J,k G M G,k F F S,k D O O,k I L F]),
  ([P E F M,P F M O,P B G I,P F J K,P J K Q,P Q R S,P D E F],[k A A A,k A A B,k A A J,k A A M,k A J R,k F O E,k E G R,k A A I,k A J Q,k G S I,k I A M,k F K M,k I L I,k G S G,k I D E,k E T L,k D D I]), ([P G L R,P B D F,P M R S,P A B D,N F M T,N F O R,P D G L,N E F M,P E G L],[k A A A,k A A B,k A A L,k A A M,k I L L,k J G J,k E G R,k A A K,k E T S,k B G L,k I T I,k K A K,k E O K]),
  ([N D F J,P A B D,P I K Q,N F O Q,P J M O,P M R S,N F M T,N F O R,N E F M,N B D G,P B G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B L D,k D T L,k E G R,k E L S,k A A K,k B L B,k G S G,k I D E,k D J I,k J K M,k D L S,k M F O,k E L J,k K L F,k F I G,k K A J,k G M T,k E T S,k D M D,k I J T]), ([P A B D,P I K Q,P B E F,N E F M,P F J K,P J K O,N F M T,P Q R T,P J M O,P J K Q,P M R S,N F O R,P B G I,P D G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k B L D,k E B S,k E G R,k E L S,k A A I,k B Q G,k A A K,k D D F,k B L B,k F A E,k F M I,k B G S,k M F Q,k G A G,k G A K,k I E R,k I G L,k I L I,k K L F,k E O K,k F A J,k F F S,k E L J,k B G L,k G S K,k A D M,k J G J,k D E B,k G M O,k G Q O,k D O J,k J D O]),
  ([P Q R T,P D M O,N F M T,P D E F,P F J K,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L L K,k M F J,k B L D,k E E T,k E G R,k A A F,k A A I,k E M B,k D D F,k E M G,k B L B,k A T T,k B T S,k D B Q,k G D J,k K D I,k F O D,k B T O,k D B O,k E Q D,k M F K,k E S O,k B G A,k B G D,k B I E,k K M E,k E M K,k J O J,k D R G,k M F L,k G S I,k M F M,k I T I,k I T J,k E O B,k D I F,k D T G,k E I I,k M F R,k D D I,k G M E,k I D E,k A F F,k I L I,k I A Q,k F K M]), ([N E F M,P F J O,N F M T,P Q R S,N Q R T,P G L Q,N M O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k E G R,k B S G,k A A K,k I T I,k E S I,k E O B,k G K F,k E O I,k B G G,k J D I,k J D J,k E J K,k D J I,k F R B,k I D E,k K I A,k G A G,k G A S,k E S F]),
  ([P F M O,P J Q R,P Q R S,P F J K,P E F M,P D E F,N F M T],[k A A A,k A A L,k F Q G,k B G A,k E S F,k K L I,k B I G,k E M K,k K A L,k B D J]), ([P D M O,P D E F,P F J K,N F M T,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M F S,k E G R,k A A I,k A Q E,k E T A,k E L G,k F M T,k G D G,k G D I,k B S E,k E M G,k E S I,k B D F,k M F T,k F Q J,k J O B,k E O T,k M G A,k B D T,k J M Q,k E O B,k A Q Q,k F R A,k A Q O,k D J I]),
  ([N Q R T,P J K O,N D M O,N B E G,N G I L,N D F J,P E F M,P D E F,P A B D,N F M T,N E F J,P E G L,N J O Q,N L Q R],[k A A A,k A A B,k A A G,k A A M,k L K R,k A J R,k I I A,k D S Q,k E L G,k B Q A,k E E T,k E G R,k E T A,k A J Q,k J D F,k J E K,k B D Q,k A T T,k J L O,k I G T,k J L S,k B M I,k E O O,k A Q O,k D R G,k E O T,k J M Q,k F I O,k K A F,k D A K,k G O D,k B G Q,k E T O,k F E M,k D A R,k G S G,k E O R,k D E O,k A B G,k G M G,k F D F,k I I J,k D O O]), ([N B G I,N A M O,P E G L,P D E F,P B G J,N F M T,P Q R T,P F J K,N F M S,N E F K,P M Q R,N K O S,N L Q R,P G J M,N F M O,N F M R],[k A A A,k A A B,k A A J,k L K R,k E B J,k M F J,k M F S,k E M J,k A A I,k D D F,k B D B,k A I O,k D E O,k G S T,k K D I,k G K J,k D R M,k A B J,k J D M,k J E K,k G R I,k G R F,k G M G,k D O O,k I I J])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P M O Q,P Q R T,N F M T,P F J O,N F M O,P E G L,P F J K,N B D I,P D G K,P A B D,P J K O,P D E F,P B G J,N L Q R,P G J M,N F M R],[k A A A,k A A B,k A A G,k A A J,k L K R,k B D D,k M F J,k M F S,k B L D,k B Q A,k E G R,k A A I,k D D F,k E I T,k I G S,k I I T,k B L B,k B D Q,k J L O,k D A I,k F J G,k K D I,k K Q D,k D M D,k I G T,k D A G,k B G Q,k A Q O,k E B L,k J T T,k B A M,k M G E,k J T R,k G S E,k G S G,k I I J,k G R B,k I J O,k I J R,k I J T,k I K A,k A S D,k B K L,k D M G,k D K D,k E K R,k A J T,k K A A,k J D M,k J I E,k D I L,k E L J,k A E I,k K G T,k K I F,k K D B,k G R S,k K M T,k E I I]), ([P I J M,P E F M,P F J K,N L Q R,P D E F,N F M T],[k A A A,k A A B,k A A G,k A A J,k A A M,k L K R,k L F L,k M F J,k M G B,k B A S,k B L G,k B L D,k D T L,k E G R,k E L Q,k A A I,k E T A,k E I T,k I I A,k B A B,k F O D,k B I O,k B I R,k F L K,k F R A,k G F L,k G F M,k B T S,k J L O,k J M A,k B I Q,k A E O,k D D I,k D J I,k E R T,k K J T,k L T K,k E K B,k D L L,k D L M,k F A F,k F Q K,k E B G,k K L T,k B D Q,k E M G,k I G T,k I I T,k I J G,k A Q O,k E B L,k A L R,k M G D,k D R G,k B A M,k M G F,k K B M,k I K R,k J M Q,k J M R,k J M S,k D M G,k B K T,k D K G,k E J R,k E L J,k E T O,k K G T,k J T T,k K D B,k K M T]),
  ([N I L R,N A M O,P A B D,P I L Q,N F O Q,N D F J,N B D I,N G I L],[k A A A,k A A B,k D M G,k D Q T,k E G R,k I K A,k G S G,k G R B]), ([P Q R T,P E G L,P D E F,N L Q R,N I J M,N F M T,P F J K,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k L L K,k M F J,k M F S,k D T L,k E E T,k E G R,k A A I,k A A K,k D D F,k E M G,k E I T,k K Q M,k A T T,k D B Q,k K D I,k B D F,k B Q A,k I I T,k D D I,k J L S,k D B O,k B D T,k B D Q,k D R G,k K D A,k E O B,k I G T,k F J F,k K Q D,k A Q O,k E B L,k G R Q,k B G Q,k K B T,k B A M,k G M T,k G O D,k J T R,k M G I,k K G O,k E L J,k B K T,k J I K,k J D M,k A K A,k G R I,k A J T,k G R B,k G S G,k D E O,k A B G,k G M G,k G R F,k I I J,k D O O]),
  ([P E G L,P E F M,P D E F,N F M T,N L Q R,P F J K],[k A A A,k A A B,k A A J,k A A L,k L K R,k M F J,k M G B,k M G G,k E L Q,k A A I,k E M B,k E T A,k I I A,k F O D,k G L Q,k M G J,k E L G,k L M G,k B K Q,k E M G,k I I E,k I T S,k I I T,k A E R,k D D I,k G K J,k A E Q,k M G D]), ([P D F J,P Q R S,P F J K,N D M O],[k A A A,k A A J,k A A L,k I I T,k A A I,k E M B,k E M G,k F T O,k K L T]),
  ([N F M O,N L Q R,P D E F,N F M T,P F J K],[k A A A,k A A B,k A A J,k A A M,k L K R,k M G B,k E G R,k A A I,k E T A,k M G L,k I D E,k D J I,k D J J,k M G K,k G G O,k I T I,k J A G,k M G J,k B K O,k E L G]), ([P D E F,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M A F,k M B S,k M F B,k B L D,k E G R,k A A F,k A A I,k A A K,k E T A,k M G B,k M G M,k B L B,k B T S,k M G L,k A O E,k B G A,k B G D,k G L B,k I I A,k B T O,k I D E,k E Q F,k E A B,k I T I,k E S O,k A E R,k D D I,k D J I,k I T J,k B G T,k E O B,k J K M,k D Q M,k G K B,k D L S,k E A E,k I J S,k B I E,k E L G,k M F Q,k K M E,k E I I]),
  ([N D F J,N B D F,N F M R,P E F J,P B G J,P F J K,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k D K L,k D K Q,k D K R,k A J I,k A R F,k B L D,k E G R,k E L Q,k E L R,k A A I,k E M B,k B E B,k A J J,k B L B,k G S E,k G E I,k K F T,k D I Q,k D Q M,k K L A,k D R D,k G D M,k L T A,k E M R,k J B I,k G I F,k E O S,k E T A,k L L I,k G F B,k D K S]), ([P L Q R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M A F,k M B S,k M F B,k E E T,k E G R,k E L R,k A A I,k E M B,k A A K,k A E M,k D D G,k D I Q,k D I S,k D I T,k A T T,k K K S,k K B Q,k D L E,k G D L,k G D M,k G D O,k G E J,k G F B,k G E D,k G E R,k L I E,k K O G,k A M F,k E Q B,k K L S,k D K S,k D R G,k E O B,k G E S,k E O T,k E R R,k A M B,k E O K,k K F S,k G E B,k F A I,k B G L,k B J G,k G S L,k M G Q,k D O T,k I E B,k F S O,k J B L,k J B Q,k E J O,k G B E,k L L J,k L L D]),
  ([P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M A F,k M B S,k M G O,k M G R,k E E T,k E G R,k A A I,k E M B,k A A K,k B A S,k A E M,k D I Q,k D I R,k D I S,k E T A,k A T T,k G D L,k G E I,k G E J,k G E D,k E S K,k K L T,k D R G,k G E S,k E J O,k E O K,k J B Q,k B G L,k G I F,k M G Q,k E O B,k L T A,k I G B,k G A G,k F T A,k K L I,k J F L,k E I I]), ([P Q R S],[k A A J,k M G S,k A A I,k D B L,k D B M]),
  ([P D F J,N I J M,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M G S,k B L D,k E G R,k E L Q,k A A I,k E M B,k A A K,k E R Q,k E S T,k F T M,k E S K,k K L A,k G A K,k E M R,k K F R,k K F T,k K T L,k E I O,k F O D,k D I Q,k G E A,k I T E,k D R D,k F S B,k G S E]), ([P E F J,N D F J,P F J K],[k A A A,k A A B,k A A J,k A A L,k L K R,k M G S,k A J I,k B L D,k E L Q,k A A I,k E M B,k E S T,k A J J,k G E I,k A E M,k K L A,k D K L,k E M R,k G E O]),
  ([N K M R,N B D F,N B G I,N G K L,P D E F,P F J L],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k M G S,k M G T,k D Q K,k E M D,k B L D,k E L Q,k A A I,k E S K,k E L L,k E R Q,k E S L,k E S T,k E R R,k A S F,k B L B,k K L A,k D A T,k D Q M,k E M R,k G A B,k J S I,k I D E,k F Q K,k D J J,k I T J,k I T L,k J I M,k B M T,k E Q D,k K G B,k K G E,k D R G,k E R A,k D Q R,k D R D,k I T D,k J A E,k K E S,k G B I,k L G J,k F S A,k L O A,k G M G]), ([N L O Q,N A D E,N B G I,P K M R,N J K O,P E G L,N O Q T],[k A A A,k A A B,k A A L,k A A M,k L K R,k M G S,k E L A,k E R E,k D Q K,k E M B,k E S T,k J A M,k A S F,k G G D,k F R M,k G G G,k D E O,k D R G,k G M G])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N B D F,N D F J,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M G S,k A F J,k D K L,k D K M,k M I B,k B A S,k B L D,k E G R,k E L Q,k A A I,k E M B,k E S L,k E S T,k D M J,k D I S,k B A B,k B B A,k B L B,k G S G,k I D E,k B D A,k G I M,k D Q M,k D J I,k M I D,k G G B,k F O R,k G D B,k G D D,k G F S,k B M R,k E R M,k D B G,k E Q D,k D R B,k E Q L,k K O T,k J I T,k K A T,k E Q O,k F E Q,k G D E,k M I E,k G I T,k G K O,k D Q R,k I T A]), ([N B G I,P L O Q,N K M Q,P K M R,N G I L],[k A A A,k A A B,k A A M,k D Q R,k B L D,k K F I,k B L B,k G F S,k D Q M]),
  ([N I K M,P I L M,P L M R,P B D F,P A B D,N B D I,P F J K,P L O Q,N M S T],[k A A A,k A A L,k L K R,k M G T,k E Q L,k E M B,k E T B,k K A T,k G J I,k F A A,k K F I,k I M S,k D M E]), ([P L O Q,P K M R,P F J K,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M G T,k M I A,k B L D,k D T L,k E G R,k E L Q,k A A F,k A A I,k E M B,k A A K,k D D F,k E T B,k M I B,k M I F,k B L B,k I D E,k G K O,k F G Q,k G J L,k G J M,k J S E,k B D A,k D D D,k G J I,k D I S,k D D I,k E S O,k D B G,k E S J,k F O R,k E T M,k G M T,k I T A,k D T E,k D M D,k E I M,k B E S,k M I I,k I M Q,k F A A,k B F E,k K B D,k K O D,k K F G,k E I S]),
  ([P I K M,N L O Q,N M R S,N I J M,N D F J,P F M R,P B D F,P K M R,P D I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M G S,k M G T,k B L F,k F F J,k G D A,k I E A,k I M Q,k B L D,k E E T,k E G R,k G I J,k A E J,k E S O,k D D A,k D D F,k B O T,k D B G,k B L B,k A T T,k I D E,k D B S,k D D D,k B D O,k E O L,k D I F,k D D I,k D J I,k E S F,k E S S,k F L F,k A D I,k E T M,k F A A,k A Q O,k K A O,k K B B,k K B I,k E K G,k D F T,k K B G,k K O T,k I F I,k E L A]), ([P K M R,N I J M,P F J K],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k M G S,k M I A,k M I J,k B L D,k D T L,k E G R,k E M B,k E S T,k M I F,k B L B,k I D E,k F G Q,k G J L,k G J M,k J S E,k D D I,k D J I,k D B G,k G M T,k D M D,k M I K,k E Q D,k E Q L,k K O T,k K A T,k D S D,k E L A,k F A A,k I B K,k J J D,k A K B]),
  ([N I K M,P B D F,P A B D,P F J R,N E F J,N K M R],[k A A A,k A A B,k A A J,k A A M,k L K R,k M G S,k B M T,k E M D,k B L D,k E L Q,k A E M,k A A I,k E S T,k B L J,k K L A,k K G B,k E Q B,k E M R,k E I O,k B E L,k I S T,k I T D,k B E K,k J S I,k F A A,k E T M,k I E I,k D J Q,k J J J,k A K B,k A K D]), ([P G I L,P M R S,P J L O,P I L M,N E F J],[k A A J,k A A M,k L K R,k M G S,k D I S,k I S T,k I T K,k E S T,k F Q K,k J S I]),
  ([N I J M,P F J K],[k A A A,k A A B,k A A J,k A A L,k A A M,k L K R,k M G S,k M I A,k M I L,k B L D,k D T L,k E G R,k E L Q,k A A I,k E M B,k A A K,k E L L,k E S L,k E S T,k M I B,k M I F,k E S K,k B L B,k I D E,k K L A,k A E R,k D D I,k D J I,k D J J,k E M R,k J G D,k M I M,k B M K,k M I O,k D L I,k E I O,k K F R,k B E B,k F I K,k K B E,k E T M,k G M T,k F A A,k I E O,k D M D,k D Q M,k I M R,k G S E,k E I F,k I E I,k G J Q,k J A M,k J A O,k E L A,k D J L,k K M K,k K O F,k I E F,k K E J,k J G T,k F A D,k I R M]), ([P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M G S,k M I Q,k B L D,k E G R,k E L Q,k A A I,k E M B,k E S L,k E S T,k B L E,k B L L,k B I R,k F R A,k G D L,k G F L,k G F M,k I T I,k B J D,k D J G,k D J I,k D I Q,k E R T,k L T K,k F O D,k F Q K,k G G K,k J S F,k K L A,k E M G,k E M R,k J S I,k M I O,k A R J,k D G G,k E I O,k A Q O,k K F K,k J R O,k E L A,k K M O,k K O F,k F G E,k K A A]),
  ([N F M R,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M G S,k M G T,k M I R,k E E T,k E G R,k A A K,k E G O,k E L L,k E R Q,k E S T,k E S A,k D I D,k D S L,k E B D,k J K R,k J R F,k G F R,k F I K,k E I O,k E Q B,k J S A,k K F R,k F R A,k F T E,k G D L,k G F M,k D D I,k D J J,k D I Q,k E T F,k F O B,k F O O,k D K E,k D K G,k D M O,k J F T,k J R A,k G T Q,k E L A,k F B F,k I Q E,k E A S,k B M G,k K J B,k K K F,k I S D,k F B I]), ([P M R S,P I L O,P F M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k L K R,k M G S,k M I R,k E G R,k A A K,k E S T,k D I D,k E B D,k F I K,k A R O,k K F R,k F Q K,k G D L,k D I Q]),
  ([N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M I R,k M I S,k E E T,k E G R,k E M B,k A A K,k D Q G,k D S L,k E B D,k J K R,k A T T,k A I M,k A M G,k E I O,k B A J,k A M F,k M I T,k A I J,k D B J,k E R M,k E R T,k E S K,k D B G,k F O I,k G F L,k D D G,k D I Q,k E O L,k G D T,k L R I,k A I Q,k F R M,k G S E]), ([],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K R,k M G T,k M I R,k M J A,k E G R,k E L Q,k A A I,k E M B,k A A K,k E T B,k D Q G,k D S L,k E B D,k J K R,k G I B,k K L A,k B B T,k A M G,k A R O,k D J S,k B Q K,k A M F,k A R R,k B Q J,k F S J,k F S K,k F O I,k G F L,k M I G,k D B G,k D D G,k G S E,k E O L,k F R M,k L R I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.node (.leaf rs16) (.leaf rs17)) (.node (.leaf rs18) (.leaf rs19)))) (.node (.node (.leaf rs20) (.node (.leaf rs21) (.leaf rs22))) (.node (.node (.leaf rs23) (.leaf rs24)) (.node (.leaf rs25) (.leaf rs26)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [N K M O,N F J M] := by by_contra hne; exact p8 ⟨(by cases hv : fn 8 10 11 <;> first | rfl | exact absurd ⟨N K M O, by simp, hv⟩ hne), (by cases hv : fn 4 7 10 <;> first | rfl | exact absurd ⟨N F J M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [N E G I] := ⟨N E G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 3 5 6 <;> first | rfl | exact absurd hv p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.main
