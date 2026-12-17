import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2079 original clauses, 445
learned clauses, 13493 unit-propagation hints, max 81 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [P K O R], [N I L Q,N F G I], [N I L Q], [N J K O]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m2F A B D F, .m3F A B D F, .m1F A B D G, .m3F A B D G, .m1F A B D I, .m3F A B D J, .m1T A B E F,
  .m2F A B E F, .m1F A B E J, .m1F A D E F, .m2T A D E F, .m3F A D E F, .m3T A D E F, .m1F A D E I, .m2F A D E I,
  .m3F A D E I, .m3T A D E Q, .m3F A D F G, .m1F A D F I, .m2F A D F I, .m3F A D F I, .m3T A D F J, .m1F A D G I,
  .m3F A D G I, .m3T A D G I, .m1T A D I J, .m3F A D I L, .m1F A D I Q, .m3T A E F G, .m1F A E F I, .m2F A E F I
]
private def sp1 : List (OrigSpec) := [
  .m3T A E F K, .m3T A E G K, .m3T A E G M, .m3F A E I L, .m2F A F G I, .m3T A F G K, .m1T A F I J, .m3F A F I L,
  .m3F A G I L, .m3T A G J K, .m3F A I L M, .m3F A I L Q, .m1T B D E F, .m2F B D E F, .m3T B D E F, .m1T B D E G,
  .m2T B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I, .m3T B D E J, .m1F B D F G, .m1T B D F G, .m1F B D F I,
  .m1T B D F I, .m3F B D F I, .m3T B D F I, .m1T B D F J, .m3F B D F J, .m3T B D F J, .m3T B D F K, .m3F B D F L
]
private def sp2 : List (OrigSpec) := [
  .m1F B D G I, .m1T B D G I, .m3F B D G I, .m3T B D G I, .m3F B D G L, .m1T B D I J, .m3F B D I L, .m3T B D J K,
  .m1F B D K M, .m3T B E F K, .m1F B E G I, .m1T B E I J, .m3T B F G K, .m3F B F G L, .m1T B F I J, .m1T B F J K,
  .m1T B G I J, .m3F B G I L, .m2T B I L M, .m3F B I M Q, .m1F D E F G, .m2F D E F G, .m3F D E F G, .m1F D E F I,
  .m1T D E F I, .m2F D E F I, .m1F D E F J, .m3F D E F J, .m1F D E F K, .m3T D E F K, .m1T D E F L, .m2F D E F L
]
private def sp3 : List (OrigSpec) := [
  .m2F D E F Q, .m1F D E G I, .m2F D E G I, .m1F D E G J, .m2F D E G J, .m3F D E G J, .m2F D E G L, .m2F D E G Q,
  .m1T D E I J, .m1F D E I L, .m2F D E I L, .m3F D E I L, .m2F D E I Q, .m1T D E J K, .m2T D E J K, .m1F D E J L,
  .m2F D E J L, .m1F D E J Q, .m2F D F G I, .m2T D F G I, .m3T D F G I, .m2F D F G J, .m3T D F G J, .m1T D F G S,
  .m1T D F I J, .m1F D F I L, .m2F D F I L, .m2T D F I L, .m3F D F I L, .m1F D F I Q, .m1T D F I Q, .m3F D F J K
]
private def sp4 : List (OrigSpec) := [
  .m3F D F J L, .m1F D F L Q, .m3F D F Q S, .m1T D G I J, .m3T D G I J, .m1F D G I L, .m2F D G I L, .m3F D G I L,
  .m1T D G I Q, .m1F D G I S, .m3F D G I S, .m2F D G J K, .m2T D G J K, .m3T D G J K, .m2F D G J L, .m3F D G J L,
  .m3F D G Q S, .m2F D I J L, .m2F D I L M, .m3F D I L M, .m2F D I L Q, .m3F D I L Q, .m3F D I M Q, .m3F D J L R,
  .m3T D K O R, .m3F D L M O, .m1F E F G I, .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m2T E F G J
]
private def sp5 : List (OrigSpec) := [
  .m3F E F G J, .m3T E F G J, .m1F E F G K, .m2F E F G K, .m2T E F G K, .m3T E F G K, .m2T E F G M, .m3T E F G M,
  .m2T E F G R, .m1T E F I J, .m3T E F I J, .m1T E F I K, .m1T E F J K, .m2F E F J K, .m2T E F J K, .m3F E F J K,
  .m1F E F K O, .m2T E F K O, .m2T E F L O, .m3T E F O R, .m1T E G I J, .m3T E G I J, .m2F E G I L, .m3F E G I L,
  .m2F E G I Q, .m3F E G I Q, .m1F E G J K, .m1T E G J K, .m2T E G J K, .m3T E G J K, .m3F E G J L, .m3F E G J R
]
private def sp6 : List (OrigSpec) := [
  .m3T E G K O, .m1T E I J K, .m1T E I J M, .m2F E I J M, .m2T E I L M, .m3F E I L M, .m3T E I L M, .m2T E I L O,
  .m3T E I L O, .m2F E I L Q, .m3F E I L Q, .m2T E J K M, .m3T E J K M, .m3T E J L M, .m2T E J L O, .m2T E J O R,
  .m3T E J O R, .m3T E K M O, .m3T E K M R, .m1T E K O R, .m3T E K O R, .m2T E L M O, .m3F E L M O, .m1T E M O R,
  .m3T E M O R, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m2F F G I L, .m2T F G I L, .m3F F G I L, .m3T F G I L
]
private def sp7 : List (OrigSpec) := [
  .m1F F G I Q, .m2F F G I Q, .m3F F G I Q, .m2F F G I S, .m3F F G I S, .m1F F G J K, .m1T F G J K, .m2F F G J K,
  .m2T F G J K, .m3F F G J K, .m3T F G J K, .m2F F G J L, .m3F F G J L, .m3T F G J L, .m1F F G J M, .m1T F G J M,
  .m1F F G J O, .m3F F G K L, .m1F F G K M, .m1F F G L Q, .m1T F G O R, .m2T F G O R, .m2F F G Q S, .m2F F I J K,
  .m1T F I J L, .m1T F I J O, .m2F F I K O, .m2F F I L M, .m2T F I L M, .m3F F I L M, .m2T F I L O, .m3T F I L O
]
private def sp8 : List (OrigSpec) := [
  .m2F F I L Q, .m3F F I L Q, .m3F F I L S, .m2F F I M Q, .m3F F I M Q, .m2F F I O Q, .m2F F I Q S, .m3F F I Q S,
  .m2F F J K L, .m2T F J K M, .m3F F J K M, .m3T F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m2T F J K R,
  .m3T F J K R, .m2F F J L Q, .m3F F J L Q, .m2T F J M O, .m2F F J O Q, .m2T F J O R, .m3T F J O R, .m2T F K M O,
  .m3T F K M O, .m2F F K O Q, .m3F F K O Q, .m2T F K O R, .m3T F K O R, .m3F F L M O, .m1T F M O R, .m3T F M O R
]
private def sp9 : List (OrigSpec) := [
  .m2F G I J K, .m1T G I J L, .m1T G I J O, .m1T G I J Q, .m2T G I K M, .m2F G I L M, .m2T G I L M, .m3F G I L M,
  .m3T G I L M, .m2T G I L O, .m3T G I L O, .m1T G I L Q, .m2F G I L Q, .m3F G I L Q, .m3T G I L R, .m3F G I L T,
  .m2T G I M O, .m2F G I M Q, .m3F G I M Q, .m2F G I O Q, .m3T G I Q R, .m1T G I Q S, .m3T G I Q S, .m2F G I S T,
  .m2F G J K L, .m3F G J K L, .m1F G J K M, .m2T G J K M, .m3T G J K M, .m2F G J K O, .m3F G J K O, .m2T G J K R
]
private def sp10 : List (OrigSpec) := [
  .m3T G J K R, .m1T G J L M, .m3T G J L O, .m1F G J L Q, .m2F G J L Q, .m3F G J L Q, .m3T G J L Q, .m1T G J L R,
  .m3T G J L R, .m2T G J M O, .m2T G J M R, .m2T G J O R, .m3T G J O R, .m3T G K L M, .m3T G K M O, .m1T G K O R,
  .m2T G K O R, .m3T G K O R, .m3F G L M O, .m1F G L M Q, .m2T G L Q R, .m2T G L Q T, .m3F G L Q T, .m2F G L S T,
  .m3T G M O Q, .m3F G M O R, .m3T G M O R, .m2F G M Q R, .m2F G M Q S, .m3F G M Q S, .m2T G O Q R, .m2T G Q S T
]
private def sp11 : List (OrigSpec) := [
  .m3T G Q S T, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m3F I J K M, .m2F I J K O, .m3F I J K O, .m3F I J K R,
  .m1F I J L M, .m2F I J L O, .m2F I J M O, .m1F I K L R, .m1T I K M O, .m3T I K M O, .m3T I K M R, .m1F I L M O,
  .m2T I L M O, .m3F I L M O, .m3T I L M Q, .m2T I L M R, .m3T I L M R, .m1T I L O Q, .m2T I L O R, .m3T I L O R,
  .m3F I L Q R, .m1F I L Q S, .m2F I L Q S, .m3F I L Q S, .m2F I L Q T, .m3F I L Q T, .m2F I L R T, .m2F I L S T
]
private def sp12 : List (OrigSpec) := [
  .m2T I M O R, .m3T I M O R, .m3T I M O S, .m2F I M Q R, .m3F I M Q R, .m2T I M R S, .m1F I Q R S, .m3F I Q R S,
  .m2F I Q S T, .m3F I Q S T, .m1F J K L M, .m1F J K L Q, .m2F J K L Q, .m2F J K L T, .m1T J K M O, .m2F J K M O,
  .m3T J K M O, .m1T J K M Q, .m2T J K M R, .m3T J K M R, .m2F J K O Q, .m3F J K O Q, .m1F J K O T, .m1F J L M O,
  .m3F J L M O, .m1T J L M Q, .m2F J L M Q, .m3F J L M Q, .m2T J L Q R, .m2F J L Q T, .m3F J L Q T, .m2T J M O R
]
private def sp13 : List (OrigSpec) := [
  .m2F J M O S, .m2F J M O T, .m3F J M O T, .m2T J M Q R, .m2F J M Q S, .m3F J M Q S, .m2F J M Q T, .m2F J Q R S,
  .m2F K L M O, .m2T K L M O, .m2T K L M R, .m3T K L M R, .m1T K L O R, .m2F K L O R, .m1T K M O R, .m2F K M O R,
  .m3F K M O R, .m3T K M O R, .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m2T K M R S, .m3T K M R S, .m1F K O Q R,
  .m3F K O Q R, .m1F L M O R, .m1T L M O R, .m2T L M O R, .m1F L M O T, .m2F L M Q R, .m3F L M Q R, .m1F L M Q S
]
private def sp14 : List (OrigSpec) := [
  .m2F L M Q S, .m3F L M Q S, .m2F L M Q T, .m3F L M Q T, .m2F L M R S, .m2F L O R S, .m2F L O R T, .m2F L O S T,
  .m2F L Q R S, .m3F L Q R S, .m1F L Q R T, .m3F L Q R T, .m1F L Q S T, .m1T L Q S T, .m2T L Q S T, .m3F L Q S T,
  .m3T L Q S T, .m2T M O Q R, .m2T M O Q S, .m2T M O Q T, .m2F M O R S, .m3F M O R S, .m2T M O S T, .m2F M Q R S,
  .m3F M Q R S, .m2T O Q R T, .m2T O Q S T, .m2F O R S T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G, .k5 A B D F J,
  .k5 A B D F K, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D I J, .k5 A B D J K, .k5 A B E F G, .k5 A B E F J,
  .k5 A B E F K, .k5 A B E F M, .k5 A B E F O, .k5 A B E G J, .k5 A B E G K, .k5 A B E G M, .k5 A B E I J, .k5 A B E J K,
  .k5 A B E K O, .k5 A B F G J, .k5 A B F G K, .k5 A B F G M, .k5 A B F I J, .k5 A B F J K, .k5 A B F K M, .k5 A B F O R
]
private def sp16 : List (OrigSpec) := [
  .k5 A B G I J, .k5 A B G J K, .k5 A D E F G, .k5 A D E F J, .k5 A D E F K, .k5 A D E G J, .k5 A D E G K, .k5 A D E G M,
  .k5 A D E J K, .k5 A D E J M, .k5 A D E L O, .k5 A D E M O, .k5 A D F G J, .k5 A D F G K, .k5 A D F G M, .k5 A D F I J,
  .k5 A D F J K, .k5 A D F J M, .k5 A D F K M, .k5 A D G I J, .k5 A D G J K, .k5 A D I J M, .k5 A D I L M, .k5 A D I L O,
  .k5 A D I M O, .k5 A D J K M, .k5 A D J K R, .k5 A D K O R, .k5 A E F G K, .k5 A E F G M, .k5 A E F I J, .k5 A E F I M
]
private def sp17 : List (OrigSpec) := [
  .k5 A E F J K, .k5 A E F J O, .k5 A E F M O, .k5 A E F O R, .k5 A E G I J, .k5 A E G J K, .k5 A E G K M, .k5 A E I L O,
  .k5 A E J K R, .k5 A E K O R, .k5 A E M O R, .k5 A F G I J, .k5 A F G M O, .k5 A F I L M, .k5 A F I L O, .k5 A F I Q R,
  .k5 A F J M R, .k5 A F K O R, .k5 A G I J M, .k5 A G I J R, .k5 A G I L M, .k5 A G I L O, .k5 A G J K M, .k5 A G J K R,
  .k5 A G K O R, .k5 A I L M O, .k5 A I L O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L
]
private def sp18 : List (OrigSpec) := [
  .k5 B D E F M, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J, .k5 B D E J K, .k5 B D E J M,
  .k5 B D E J O, .k5 B D E K M, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K,
  .k5 B D F G L, .k5 B D F G M, .k5 B D F G R, .k5 B D F I J, .k5 B D F J K, .k5 B D F K M, .k5 B D F K O, .k5 B D F K R,
  .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D F M R, .k5 B D F O R, .k5 B D G I J, .k5 B D G J K, .k5 B D G K M
]
private def sp19 : List (OrigSpec) := [
  .k5 B D G K O, .k5 B D G K R, .k5 B D G L M, .k5 B D G L O, .k5 B D G M R, .k5 B D G O R, .k5 B D G S T, .k5 B D I J M,
  .k5 B D I J R, .k5 B D I K M, .k5 B D I K R, .k5 B D I L M, .k5 B D I L O, .k5 B D J K M, .k5 B D J K R, .k5 B D J L M,
  .k5 B D J L O, .k5 B D J M O, .k5 B D J M R, .k5 B D J Q R, .k5 B D K L M, .k5 B D K O R, .k5 B D M O R, .k5 B E F G K,
  .k5 B E F G M, .k5 B E F I J, .k5 B E F I M, .k5 B E F J K, .k5 B E F K M, .k5 B E F K R, .k5 B E F L O, .k5 B E F M O
]
private def sp20 : List (OrigSpec) := [
  .k5 B E F O R, .k5 B E G I J, .k5 B E G J K, .k5 B E G K M, .k5 B E G O R, .k5 B E I K M, .k5 B E I L O, .k5 B E I M R,
  .k5 B E J K M, .k5 B E J K R, .k5 B E J L M, .k5 B E J L O, .k5 B E J M O, .k5 B E J M R, .k5 B E J O R, .k5 B E K O R,
  .k5 B F G I J, .k5 B F G J K, .k5 B F G K M, .k5 B F G O R, .k5 B F I K M, .k5 B F I L O, .k5 B F I Q R, .k5 B F J K M,
  .k5 B F J K R, .k5 B F J M R, .k5 B F K O R, .k5 B G I K M, .k5 B G I L M, .k5 B G I L O, .k5 B G I M O, .k5 B G J K M
]
private def sp21 : List (OrigSpec) := [
  .k5 B G J K R, .k5 B G J M R, .k5 B G J O R, .k5 B G K O R, .k5 B G L M O, .k5 B I K M R, .k5 B I L M O, .k5 B I L M R,
  .k5 B I L O R, .k5 B J K M R, .k5 B J K R S, .k5 B J L M O, .k5 B K M Q R, .k5 B K O R T, .k5 D E G I J, .k5 D E G J K,
  .k5 D E I L O, .k5 D F G I J, .k5 D F G I K, .k5 D F G J K, .k5 D F G K M, .k5 D F G K R, .k5 D F G L O, .k5 D F G M R,
  .k5 D F I J M, .k5 D F I K R, .k5 D F I L M, .k5 D F I L O, .k5 D F I M O, .k5 D F J K M, .k5 D F J K R, .k5 D F J L M
]
private def sp22 : List (OrigSpec) := [
  .k5 D F J L O, .k5 D F J M O, .k5 D F J M R, .k5 D F K O R, .k5 D F L M O, .k5 D F L M R, .k5 D F L O R, .k5 D F L Q R,
  .k5 D G I J M, .k5 D G I K M, .k5 D G I K R, .k5 D G I L M, .k5 D G I L O, .k5 D G I M O, .k5 D G J K M, .k5 D G J K R,
  .k5 D G J L M, .k5 D G J L O, .k5 D G J M O, .k5 D G J M R, .k5 D G J O R, .k5 D G K M R, .k5 D G K O R, .k5 D G L M O,
  .k5 D G L M R, .k5 D G L O R, .k5 D I L M O, .k5 D I L M R, .k5 D I L O R, .k5 D I L O S, .k5 D I L O T, .k5 D I M O R
]
private def sp23 : List (OrigSpec) := [
  .k5 D J K M O, .k5 D J K M R, .k5 D J L M O, .k5 D J L O R, .k5 D J L Q R, .k5 D J L Q S, .k5 D J M O R, .k5 D J O R T,
  .k5 D K L M O, .k5 D K L M Q, .k5 D K O R T, .k5 D K R S T, .k5 E F G I J, .k5 E F G J K, .k5 E F G J M, .k5 E F G J O,
  .k5 E F G K M, .k5 E F G K R, .k5 E F G L O, .k5 E F G M O, .k5 E F G M R, .k5 E F G M S, .k5 E F G O R, .k5 E F G Q R,
  .k5 E F G Q T, .k5 E F I J M, .k5 E F I J R, .k5 E F I K M, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I M O
]
private def sp24 : List (OrigSpec) := [
  .k5 E F I M R, .k5 E F I O R, .k5 E F I Q S, .k5 E F I R S, .k5 E F J K M, .k5 E F J K Q, .k5 E F J K R, .k5 E F J L M,
  .k5 E F J L O, .k5 E F J M O, .k5 E F J M R, .k5 E F J M S, .k5 E F J O R, .k5 E F J Q R, .k5 E F K M O, .k5 E F K O R,
  .k5 E F K R S, .k5 E F L M O, .k5 E F L M R, .k5 E F M O R, .k5 E F M Q R, .k5 E F O Q R, .k5 E G I J M, .k5 E G I J O,
  .k5 E G I J R, .k5 E G I K M, .k5 E G I K R, .k5 E G I L M, .k5 E G I L O, .k5 E G I M R, .k5 E G I O R, .k5 E G I R S
]
private def sp25 : List (OrigSpec) := [
  .k5 E G J K M, .k5 E G J K Q, .k5 E G J K R, .k5 E G J K T, .k5 E G J L O, .k5 E G J M O, .k5 E G J M R, .k5 E G J O R,
  .k5 E G J Q R, .k5 E G K O R, .k5 E G L M O, .k5 E G M O R, .k5 E G M Q R, .k5 E G O Q R, .k5 E G O R T, .k5 E G R S T,
  .k5 E I K M R, .k5 E I K M S, .k5 E I L M O, .k5 E I L M R, .k5 E I L O R, .k5 E I M O R, .k5 E I M O S, .k5 E I M S T,
  .k5 E J K M O, .k5 E J K M R, .k5 E J K M T, .k5 E J K R S, .k5 E J K R T, .k5 E J L M O, .k5 E J L Q R, .k5 E J M O R
]
private def sp26 : List (OrigSpec) := [
  .k5 E J M Q R, .k5 E J M R S, .k5 E J M R T, .k5 E J O R T, .k5 E J O S T, .k5 E J R S T, .k5 E K M O R, .k5 E K M Q R,
  .k5 E K O R T, .k5 E K O S T, .k5 E K R S T, .k5 E M O Q R, .k5 E M R S T, .k5 E O Q S T, .k5 F G I J M, .k5 F G I J O,
  .k5 F G I J R, .k5 F G I K M, .k5 F G I K R, .k5 F G I L M, .k5 F G I L O, .k5 F G I M O, .k5 F G I M R, .k5 F G I O R,
  .k5 F G J K M, .k5 F G J K Q, .k5 F G J K R, .k5 F G J L M, .k5 F G J L O, .k5 F G J L Q, .k5 F G J M O, .k5 F G J M R
]
private def sp27 : List (OrigSpec) := [
  .k5 F G J O R, .k5 F G K O R, .k5 F G L M O, .k5 F G L M R, .k5 F G L Q R, .k5 F G L Q T, .k5 F G M O R, .k5 F G M Q R,
  .k5 F G O Q R, .k5 F I K L M, .k5 F I K O R, .k5 F I L M O, .k5 F I L M R, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T,
  .k5 F I M O R, .k5 F I M O S, .k5 F J K M O, .k5 F J K M R, .k5 F J K M T, .k5 F J K R S, .k5 F J K R T, .k5 F J L M O,
  .k5 F J L O R, .k5 F J L Q R, .k5 F J L Q S, .k5 F J M O R, .k5 F J M Q R, .k5 F J M R S, .k5 F J M R T, .k5 F J O R T
]
private def sp28 : List (OrigSpec) := [
  .k5 F J R S T, .k5 F K L M O, .k5 F K L M Q, .k5 F K L Q R, .k5 F K L Q S, .k5 F K L Q T, .k5 F K M O R, .k5 F K M Q R,
  .k5 F K O R T, .k5 F K R S T, .k5 F M O Q R, .k5 F M Q S T, .k5 F M R S T, .k5 F O Q S T, .k5 G I J M O, .k5 G I J O R,
  .k5 G I K O R, .k5 G I K O S, .k5 G I L M O, .k5 G I L M R, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L S T,
  .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R, .k5 G I M R S, .k5 G I O R T, .k5 G I Q S T, .k5 G I R S T, .k5 G J K M R
]
private def sp29 : List (OrigSpec) := [
  .k5 G J K M T, .k5 G J K R S, .k5 G J K R T, .k5 G J L M O, .k5 G J L Q R, .k5 G J L Q S, .k5 G J L Q T, .k5 G J M O R,
  .k5 G J M Q R, .k5 G J M R S, .k5 G J M R T, .k5 G J O R T, .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L Q R,
  .k5 G K L Q T, .k5 G K M O R, .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S, .k5 G K O R T, .k5 G K O S T, .k5 G K R S T,
  .k5 G L M O R, .k5 G L O R T, .k5 G M O Q R, .k5 G M O R T, .k5 G M O S T, .k5 G M Q S T, .k5 G M R S T, .k5 I K M R S
]
private def sp30 : List (OrigSpec) := [
  .k5 I K O R T, .k5 I L M O R, .k5 I L O R S, .k5 I L O R T, .k5 J K M O R, .k5 J K M R S, .k5 J K M R T, .k5 J K R S T,
  .k5 J L M O R, .k5 J L Q S T, .k5 J L R S T, .k5 J M Q S T, .k5 J M R S T, .k5 K L M O R, .k5 K L M O S, .k5 K L M Q R,
  .k5 K L M R S, .k5 K L M S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O R T, .k5 K M O S T, .k5 K M Q S T, .k5 K M R S T,
  .k5 M O Q S T, .k6 A B D F G I, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F I Q, .k6 A B D F I S
]
private def sp31 : List (OrigSpec) := [
  .k6 A B D F I T, .k6 A B D F K L, .k6 A B D F L Q, .k6 A B D F M Q, .k6 A B D F O Q, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F S T,
  .k6 A B D G I Q, .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G J L, .k6 A B D G L Q, .k6 A B D G O Q, .k6 A B D G Q S, .k6 A B D G Q T,
  .k6 A B D G S T, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I M Q, .k6 A B D I Q S, .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D I S T,
  .k6 A B D J L Q, .k6 A B D J O Q, .k6 A B D J R S, .k6 A B D L M Q, .k6 A B D L Q T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F G Q
]
private def sp32 : List (OrigSpec) := [
  .k6 A B E F I Q, .k6 A B E F L Q, .k6 A B E I L Q, .k6 A B F G I T, .k6 A B F G L Q, .k6 A B F G Q T, .k6 A B F I L Q, .k6 A B F J L Q,
  .k6 A B F L Q T, .k6 A B F Q S T, .k6 A B G I L Q, .k6 A B G I R S, .k6 A B G I S T, .k6 A B G J L Q, .k6 A B G L Q S, .k6 A B G L Q T,
  .k6 A B G Q S T, .k6 A B I J K L, .k6 A B I K O Q, .k6 A B I L M Q, .k6 A B I L Q S, .k6 A B I L Q T, .k6 A B I M O Q, .k6 A B I M Q S,
  .k6 A B I Q S T, .k6 A B J K O Q, .k6 A B J L Q T, .k6 A D E F I Q, .k6 A D E I L Q, .k6 A D E I M Q, .k6 A D F G Q S, .k6 A D F G Q T
]
private def sp33 : List (OrigSpec) := [
  .k6 A D F I L Q, .k6 A D F I Q S, .k6 A D F J L T, .k6 A D F J O Q, .k6 A D F L M Q, .k6 A D F Q S T, .k6 A D G I L Q, .k6 A D G L M Q,
  .k6 A D G L Q S, .k6 A D G L Q T, .k6 A D G M O Q, .k6 A D I J K L, .k6 A D I K O Q, .k6 A D I L M Q, .k6 A D I L Q S, .k6 A D I L Q T,
  .k6 A D I L S T, .k6 A D I M O Q, .k6 A D I Q R S, .k6 A D I Q S T, .k6 A D J L M Q, .k6 A D L O R S, .k6 A E F G L Q, .k6 A E F G M Q,
  .k6 A E F G Q T, .k6 A E F I L Q, .k6 A E F I Q S, .k6 A E F I S T, .k6 A E F Q S T, .k6 A E G I L Q, .k6 A E G L M Q, .k6 A E G L Q T
]
private def sp34 : List (OrigSpec) := [
  .k6 A E I L Q S, .k6 A E I Q S T, .k6 A E L O R S, .k6 A F G I L Q, .k6 A F G I Q S, .k6 A F G I S T, .k6 A F G L M Q, .k6 A F G L Q S,
  .k6 A F G L Q T, .k6 A F I K O Q, .k6 A F I L M Q, .k6 A F I L Q S, .k6 A F I L Q T, .k6 A F I M O Q, .k6 A F I Q S T, .k6 A F L M O Q,
  .k6 A F L O R S, .k6 A G I K O Q, .k6 A G I L M Q, .k6 A G I L Q S, .k6 A G I L Q T, .k6 A G I L R S, .k6 A G I Q R S, .k6 A G I Q S T,
  .k6 A G J L Q T, .k6 A G L O R S, .k6 A I J K O Q, .k6 A I L M Q S, .k6 A I L M Q T, .k6 A I L Q R S, .k6 A I L Q S T, .k6 A I M Q R S
]
private def sp35 : List (OrigSpec) := [
  .k6 B D F G I L, .k6 B D F G I S, .k6 B D F G L Q, .k6 B D F G Q S, .k6 B D F G Q T, .k6 B D F G S T, .k6 B D F I L M, .k6 B D F I L Q,
  .k6 B D F I M Q, .k6 B D F I Q T, .k6 B D F J O Q, .k6 B D G I L Q, .k6 B D G I M Q, .k6 B D G I S T, .k6 B D G L Q S, .k6 B D G L Q T,
  .k6 B D G M O Q, .k6 B D G Q S T, .k6 B D I J K L, .k6 B D I K O Q, .k6 B D I L M Q, .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I L R S,
  .k6 B D I L S T, .k6 B D I M O Q, .k6 B D I M Q R, .k6 B D I Q S T, .k6 B D J K O Q, .k6 B D J L Q S, .k6 B D J L Q T, .k6 B D J M O Q
]
private def sp36 : List (OrigSpec) := [
  .k6 B D L M O Q, .k6 B D L O R S, .k6 B E F G I S, .k6 B E F G I T, .k6 B E F G J L, .k6 B E F I L Q, .k6 B E F I Q S, .k6 B E F J L Q,
  .k6 B E G I L Q, .k6 B E G J L Q, .k6 B E G K O Q, .k6 B E I L M Q, .k6 B E I L Q S, .k6 B E I L Q T, .k6 B E I Q S T, .k6 B F G I L Q,
  .k6 B F G J O Q, .k6 B F I K L Q, .k6 B F I L Q S, .k6 B F I L Q T, .k6 B F I M O Q, .k6 B F I Q S T, .k6 B F J K O Q, .k6 B F J M O Q,
  .k6 B G I L M Q, .k6 B G I L Q S, .k6 B G I L Q T, .k6 B G I M O Q, .k6 B G J K O Q, .k6 B G J L Q T, .k6 B I J K O Q, .k6 B I L M Q S
]
private def sp37 : List (OrigSpec) := [
  .k6 B I L M Q T, .k6 B I L Q R S, .k6 B I L Q S T, .k6 D E F G I L, .k6 D E F G I Q, .k6 D E F G I R, .k6 D E F G I S, .k6 D E F G I T,
  .k6 D E F G K L, .k6 D E F G L Q, .k6 D E F G Q S, .k6 D E F G Q T, .k6 D E F I L M, .k6 D E F I L Q, .k6 D E F I M Q, .k6 D E F I Q S,
  .k6 D E F I Q T, .k6 D E F I S T, .k6 D E F J L M, .k6 D E F J L Q, .k6 D E F J L R, .k6 D E F J O Q, .k6 D E F J R S, .k6 D E F K O Q,
  .k6 D E F Q S T, .k6 D E G I L Q, .k6 D E G I M Q, .k6 D E G I Q S, .k6 D E G I S T, .k6 D E G J K L, .k6 D E G J L Q, .k6 D E G J M Q
]
private def sp38 : List (OrigSpec) := [
  .k6 D E G J O Q, .k6 D E G J Q S, .k6 D E G K O Q, .k6 D E G L Q T, .k6 D E I K O Q, .k6 D E I L M Q, .k6 D E I L Q S, .k6 D E I L Q T,
  .k6 D E I M O Q, .k6 D E I Q S T, .k6 D E J K O Q, .k6 D E J L M Q, .k6 D E J L Q S, .k6 D E J L Q T, .k6 D E J M O Q, .k6 D E J M Q T,
  .k6 D E L O R S, .k6 D E M Q R S, .k6 D F G I L Q, .k6 D F G J L Q, .k6 D F G J M Q, .k6 D F G J O Q, .k6 D F G J Q S, .k6 D F G K O Q,
  .k6 D F G L M Q, .k6 D F G L Q T, .k6 D F I J K L, .k6 D F I K O Q, .k6 D F I L M Q, .k6 D F I L Q S, .k6 D F I L Q T, .k6 D F I L R S
]
private def sp39 : List (OrigSpec) := [
  .k6 D F I L S T, .k6 D F I M O Q, .k6 D F I M Q R, .k6 D F I O R S, .k6 D F I Q S T, .k6 D F J K L Q, .k6 D F J K O Q, .k6 D F J L M Q,
  .k6 D F J L Q S, .k6 D F J L Q T, .k6 D F J L R S, .k6 D F J M O Q, .k6 D F J M Q T, .k6 D F J O R T, .k6 D F L M O Q, .k6 D F L O R S,
  .k6 D G I K O Q, .k6 D G I L M Q, .k6 D G I L Q S, .k6 D G I L Q T, .k6 D G I M O Q, .k6 D G I M R S, .k6 D G I O R S, .k6 D G I Q R S,
  .k6 D G I Q S T, .k6 D G J K L Q, .k6 D G J K O Q, .k6 D G J L M Q, .k6 D G J L Q S, .k6 D G J L Q T, .k6 D G J M O Q, .k6 D G J M Q S
]
private def sp40 : List (OrigSpec) := [
  .k6 D G J M Q T, .k6 D G J M R S, .k6 D G L M O Q, .k6 D G L M Q S, .k6 D G L O R S, .k6 D I J K O Q, .k6 D I L M O Q, .k6 D I L M O R,
  .k6 D I L M Q S, .k6 D I L M Q T, .k6 D I L Q R S, .k6 D I L Q S T, .k6 D I M Q R S, .k6 D I Q R S T, .k6 D J K M O Q, .k6 D L M O R S,
  .k6 D L M R S T, .k6 D L O R S T, .k6 E F G I L Q, .k6 E F G I O Q, .k6 E F G K O Q, .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F J K O Q,
  .k6 E F J M O Q, .k6 E G I L Q S, .k6 E G I L Q T, .k6 E G I Q S T, .k6 E G J K O Q, .k6 E G J L Q T, .k6 E G J M O Q, .k6 E G L O R S
]
private def sp41 : List (OrigSpec) := [
  .k6 E G L O R T, .k6 E G M Q R S, .k6 E I J K O Q, .k6 E I L M Q S, .k6 E I L Q R S, .k6 E I L Q S T, .k6 E I M Q R S, .k6 F G I K L Q,
  .k6 F G I K O Q, .k6 F G I L M O, .k6 F G I L M Q, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I L R S, .k6 F G I M O Q, .k6 F G I M R S,
  .k6 F G I O R S, .k6 F G I Q S T, .k6 F G J K O Q, .k6 F G J L M Q, .k6 F G J L Q S, .k6 F G J L Q T, .k6 F G J L R S, .k6 F G J M O Q,
  .k6 F G J M Q S, .k6 F G J M Q T, .k6 F G J M R S, .k6 F G L M O Q, .k6 F I J K O Q, .k6 F I L M Q S, .k6 F I L M Q T, .k6 F I L Q R S
]
private def sp42 : List (OrigSpec) := [
  .k6 F I L Q S T, .k6 F I M Q R S, .k6 F J K M O Q, .k6 F J L M O Q, .k6 F K M R S T, .k6 F K O Q R S, .k6 F L M O R S, .k6 F L M R S T,
  .k6 F L O R S T, .k6 G I L M Q S, .k6 G I L M Q T, .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I M Q R S, .k6 G J K L Q T, .k6 G J L M Q T,
  .k6 G J L Q R S, .k6 G J M R S T, .k6 G L M O R S, .k6 G L O R S T, .k6 I J K L Q S, .k6 I J K L Q T, .k6 I J K M O Q, .k6 I J K M Q S,
  .k6 I J K O Q S, .k6 I J K O Q T, .k6 I J K Q S T, .k6 I J L M O Q, .k6 I J L M Q S, .k6 I J L M Q T, .k6 I J L M R S, .k6 I J L O R S
]
private def sp43 : List (OrigSpec) := [
  .k6 I J L O R T, .k6 I J L Q R S, .k6 I J L Q S T, .k6 I J L R S T, .k6 I J M O R S, .k6 I J M O S T, .k6 I J M Q R S, .k6 I J M Q S T,
  .k6 I J M R S T, .k6 I J O R S T, .k6 I L M Q R S, .k6 I L M Q S T, .k6 I L M R S T, .k6 I L Q R S T, .k6 I M O R S T, .k6 I M Q R S T,
  .k6 J M O R S T, .k6 K O Q R S T, .k6 L M O R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E, .j35 A G D B E F, .j35 A I B E F G,
  .j35 A I D B E F, .j35 A I D B E G, .j35 A I D E F G, .j35 A I E B D F, .j35 A I F B D G, .j35 A I F B E G, .j35 A I G B D F, .j44 A J B D E F
]
private def sp44 : List (OrigSpec) := [
  .j44 A J B G B D, .j44 A J B I E F, .j44 A J B I E G, .j44 A J D E B F, .j44 A J D F B E, .j44 A J D F E G, .j44 A J D G B E, .j44 A J D I B E,
  .j44 A J D I E F, .j44 A J D I E G, .j44 A J D I F G, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I D E, .j44 A J F I E G, .j44 A J G I B D,
  .j44 A J G I D E, .j44 A J G I E F, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E F, .j35 A J I B F G, .j35 A J I E F G, .j44 A K D G E F,
  .j44 A K D J E F, .j44 A K D J F G, .j44 A K F G B D, .j44 A K F J B D, .j44 A K G J B D, .j44 A L D G E F, .j35 A L F B D G, .j35 A L F B D J
]
private def sp45 : List (OrigSpec) := [
  .j35 A L I B D F, .j35 A L I B D G, .j35 A L I B D J, .j35 A L I B D K, .j35 A L I B E G, .j35 A L I B E J, .j35 A L I B F G, .j35 A L I B F K,
  .j35 A L I D E J, .j35 A L I D F J, .j35 A L I D G J, .j35 A L I E F G, .j35 A L I E F J, .j35 A L I F G J, .j35 A L I I J K, .j44 A M I L B D,
  .j44 A M I L D J, .j44 A M I L D K, .j44 A M I L E K, .j44 A M I L F J, .j44 A M I L G J, .j44 A M I L G K, .j35 A M I B D F, .j35 A M I B D G,
  .j35 A M I B D J, .j35 A M I E F G, .j35 A M I F G J, .j44 A O I L F I, .j35 B I D D F G, .j35 B I D E F G, .j44 B J D F E G, .j44 B J D G E F
]
private def sp46 : List (OrigSpec) := [
  .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J G I D F, .j35 B J I D F G, .j35 B J I E F G, .j44 B K D J E F, .j44 B K D J E G,
  .j44 B K D J F G, .j44 B L D G E F, .j44 B L D G E I, .j44 B L D G F K, .j35 B L D E F K, .j35 B L I D F J, .j35 B L I E F G, .j35 B L I E F J,
  .j44 B M D I E J, .j44 B M D I F J, .j44 B M D I G K, .j44 B M D I J K, .j44 B M D J E K, .j44 B M D L E J, .j44 B M E I F J, .j44 B M F I E J,
  .j44 B M F I G J, .j44 B M G I E J, .j44 B M I L D J, .j44 B M I L E J, .j44 B M I L E K, .j44 B M I L F K, .j44 B M J L E K, .j35 B M I D G J
]
private def sp47 : List (OrigSpec) := [
  .j35 B M L E G K, .j44 B O I L F J, .j44 B O I L F K, .j44 B O I L J K, .j44 B Q D E I L, .j44 B Q D E K O, .j44 B Q D G F O, .j35 B Q D E F G,
  .j35 B Q D E F L, .j35 B Q D E G L, .j35 B Q D E I L, .j35 B Q D F I L, .j35 B Q D G I L, .j35 B Q D G J L, .j35 B Q D J K O, .j35 B Q F D I L,
  .j35 B Q F D J L, .j35 B Q F G J L, .j35 B Q G D I L, .j35 B Q I D G K, .j35 B Q I D G L, .j35 B Q I E G L, .j35 B Q I F J M, .j35 B Q I G J L,
  .j44 D J F I E G, .j44 D J G I E F, .j35 D J I E F G, .j44 D K F J E G, .j44 D K G J E F, .j44 D L F G E I, .j44 D L G I F I, .j35 D L F E G J
]
private def sp48 : List (OrigSpec) := [
  .j35 D L G E F J, .j35 D L I E F G, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K, .j35 D L I F G J, .j35 D L I I J K,
  .j44 D M F G E K, .j44 D M F I E J, .j44 D M F I E K, .j44 D M F I J K, .j44 D M F J E G, .j44 D M F J E K, .j44 D M F L E I, .j44 D M F L E J,
  .j44 D M F L G J, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G J E K, .j44 D M G L E I, .j44 D M G L E J, .j44 D M G L E K,
  .j44 D M G L F J, .j44 D M G L J K, .j44 D M I K E G, .j44 D M I K F G, .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E I, .j44 D M I L E J
]
private def sp49 : List (OrigSpec) := [
  .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L F K, .j44 D M I L G I, .j44 D M I L G J, .j44 D M J K E G, .j44 D M J L E F,
  .j44 D M J L E K, .j44 D M J L F G, .j35 D M F E I L, .j35 D M I E F G, .j35 D M I E F J, .j35 D M I E F K, .j35 D M I E G J, .j35 D M I E I L,
  .j35 D M I F G J, .j35 D M I F I L, .j35 D M I F J L, .j35 D M I G J L, .j35 D M L E F G, .j35 D M L E G J, .j44 D O F I J K, .j44 D O F L E F,
  .j44 D O F L E K, .j44 D O F L G J, .j44 D O F L G K, .j44 D O F L G M, .j44 D O F L J K, .j44 D O F L J M, .j44 D O G I E K, .j44 D O G L F J
]
private def sp50 : List (OrigSpec) := [
  .j44 D O G L J K, .j44 D O I L E F, .j44 D O I L E G, .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I L E M, .j44 D O I L F G,
  .j44 D O I L F I, .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L F M, .j44 D O I L G J, .j44 D O I L G K, .j44 D O I L G M, .j44 D O I L J K,
  .j44 D O I L J M, .j35 D O F E I M, .j35 D O F G I M, .j35 D O F I K M, .j35 D O G F I M, .j35 D O L E K M, .j35 D O L F J M, .j44 D Q F I I L,
  .j44 D Q F I J L, .j44 D Q F I K O, .j44 D Q F J E L, .j44 D Q F L J M, .j44 D Q F L K O, .j44 D Q F M K O, .j44 D Q G I F G, .j44 D Q G I I L
]
private def sp51 : List (OrigSpec) := [
  .j44 D Q G L K O, .j44 D Q G M K O, .j44 D Q J L F M, .j44 D Q J L G O, .j44 D Q J L K O, .j44 D Q J L M O, .j44 D Q J M E O, .j44 D Q J M G O,
  .j44 D Q J M K O, .j44 D Q K M F O, .j35 D Q F E G I, .j35 D Q F E I L, .j35 D Q F E I M, .j35 D Q F E J O, .j35 D Q F E K O, .j35 D Q F G I L,
  .j35 D Q F G J L, .j35 D Q F G J M, .j35 D Q F G J O, .j35 D Q F G K M, .j35 D Q F I L M, .j35 D Q F I M O, .j35 D Q F J K O, .j35 D Q F J M O,
  .j35 D Q G E I L, .j35 D Q G E J L, .j35 D Q G E J O, .j35 D Q G F I L, .j35 D Q G F J L, .j35 D Q G F J O, .j35 D Q G F K O, .j35 D Q G I L M
]
private def sp52 : List (OrigSpec) := [
  .j35 D Q G I M O, .j35 D Q G J K O, .j35 D Q G J L M, .j35 D Q G J M O, .j35 D Q I E F G, .j35 D Q I E F J, .j35 D Q I E F K, .j35 D Q I E F L,
  .j35 D Q I E F M, .j35 D Q I E G J, .j35 D Q I E G K, .j35 D Q I E G L, .j35 D Q I E I L, .j35 D Q I E J L, .j35 D Q I E K O, .j35 D Q I F G L,
  .j35 D Q I F G M, .j35 D Q I F I L, .j35 D Q I F J L, .j35 D Q I F J M, .j35 D Q I F L M, .j35 D Q I G I M, .j35 D Q I G J M, .j35 D Q I G K M,
  .j35 D Q I G L M, .j35 D Q I J K O, .j35 D Q I J L M, .j44 D R F M G I, .j44 D R F O G I, .j44 D R F O I M, .j44 D R G I E M, .j44 D R G M E K
]
private def sp53 : List (OrigSpec) := [
  .j44 D R G M F I, .j44 D R G O F I, .j44 D R I L E K, .j44 D R I L E M, .j44 D R I M E K, .j44 D R I M F K, .j44 D R J K E G, .j44 D R J K E M,
  .j44 D R J M E K, .j44 D R L M E J, .j35 D R I E F G, .j35 D R Q F I O, .j44 D S F I I Q, .j35 D S F G J Q, .j35 D S F I L Q, .j35 D S F J L R,
  .j35 D S G E F I, .j35 D S G E G Q, .j35 D S G F G Q, .j35 D S G F J Q, .j35 D S G I L Q, .j35 D S G I Q R, .j35 D S G J L Q, .j35 D S G J L R,
  .j35 D S G J M Q, .j35 D S I E J L, .j35 D S I F G Q, .j35 D S I F J Q, .j35 D S I G J Q, .j35 D S I G L Q, .j35 D S I G L R, .j35 D S I J L Q
]
private def sp54 : List (OrigSpec) := [
  .j35 D S I J M R, .j35 D S Q F I M, .j35 D S Q F I O, .j35 D S Q F I R, .j35 D S Q G I O, .j35 D S Q G I R, .j35 D S Q G L O, .j35 D S Q I M R,
  .j35 E L F I J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I I J K, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F K G J,
  .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G J F K, .j44 E M G L F K, .j44 E M I K F G,
  .j44 E M I K F J, .j44 E M I K G J, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K
]
private def sp55 : List (OrigSpec) := [
  .j44 E M J K F G, .j44 E M J L F K, .j44 E M J L G K, .j35 E M L F G J, .j35 E M L F G K, .j44 E O F I G K, .j44 E O F L G M, .j44 E O F L J K,
  .j44 E O G I F K, .j44 E O G L F K, .j44 E O G L F M, .j44 E O I L F G, .j44 E O I L F K, .j44 E O I L F M, .j44 E O I L G J, .j44 E O I L G K,
  .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L J M, .j44 E O I L K M, .j44 E O I M G K, .j35 E O L G J M, .j35 E O L J K M, .j44 E Q F G K O,
  .j44 E Q F I G J, .j44 E Q F J K M, .j44 E Q F J K O, .j44 E Q G J K M, .j44 E Q G J K O, .j44 E Q J M K O, .j35 E Q F G J L, .j35 E Q F G K O
]
private def sp56 : List (OrigSpec) := [
  .j35 E Q F J K O, .j35 E Q G F I L, .j35 E Q G J K O, .j35 E Q I F J L, .j35 E Q I G J L, .j35 E Q I G K M, .j35 E Q I J K O, .j35 E Q M F K O,
  .j44 E R F I G M, .j44 E R F I J M, .j44 E R G I F M, .j44 E R I K G J, .j44 E R I L F M, .j44 E R I L G M, .j44 E R I M F K, .j44 E R I Q F M,
  .j44 E R J K G M, .j44 E R J O F K, .j44 E S K O F I, .j44 F M G J J K, .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K,
  .j35 F M I G J L, .j44 F O G L J K, .j44 F O G L J M, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G L, .j44 F O I L G M, .j44 F O I L J K
]
private def sp57 : List (OrigSpec) := [
  .j44 F O I L J M, .j44 F O I L K M, .j44 F O I M G J, .j44 F O I M J K, .j44 F O L M J K, .j35 F O L G J M, .j35 F O L G K M, .j35 F O L J K M,
  .j44 F Q G J K O, .j44 F Q G L K O, .j44 F Q G M K O, .j44 F Q J K I L, .j44 F Q J L G O, .j44 F Q J L K M, .j44 F Q J L K O, .j44 F Q J M K O,
  .j35 F Q G I L M, .j35 F Q G J K L, .j35 F Q G J K O, .j35 F Q G J L M, .j35 F Q G J M O, .j35 F Q G L M O, .j35 F Q I G J L, .j35 F Q I G J M,
  .j35 F Q I G J O, .j35 F Q I G K M, .j35 F Q I G L M, .j35 F Q I J K O, .j35 F Q I J L M, .j35 F Q L G I L, .j35 F Q L G J L, .j35 F Q L G J O
]
private def sp58 : List (OrigSpec) := [
  .j35 F Q L J K O, .j44 F R I L G J, .j44 F R I L G K, .j44 F R I L G M, .j44 F R J K G M, .j44 F R J L G K, .j44 F R J O G K, .j44 F R J O G M,
  .j44 F S I Q O R, .j44 F S J O G R, .j44 F S J Q M R, .j44 F S K O M R, .j44 F S K Q M R, .j44 F S L Q K R, .j35 F S G I L Q, .j35 F S G J L Q,
  .j35 F S G J M Q, .j35 F S I G J Q, .j35 F S I G L Q, .j35 F S I I L Q, .j35 F S I J L Q, .j35 F S I J M Q, .j35 F S I K M Q, .j35 F S I L M Q,
  .j35 F S I M O R, .j35 F S I M Q R, .j35 F S Q G I M, .j35 F S Q G I O, .j35 F S Q G I Q, .j35 F S Q G I R, .j35 F S Q G J O, .j35 F S Q I L M
]
private def sp59 : List (OrigSpec) := [
  .j35 F S Q I L Q, .j35 F S Q I L R, .j35 F S Q I M O, .j35 F S Q I M R, .j35 F S Q I O R, .j35 F S Q I Q R, .j35 F S Q J K O, .j35 F S Q J O R,
  .j35 F S Q K M R, .j35 F S Q L M O, .j35 F S Q L M R, .j35 F S Q L O R, .j44 F T L Q G L, .j44 F T L Q O R, .j35 F T G I L Q, .j35 F T G I Q S,
  .j35 F T G J L Q, .j35 F T I J L Q, .j35 F T I J M Q, .j35 F T I J Q S, .j35 F T I L M Q, .j35 F T I L Q S, .j35 F T Q G I L, .j35 F T Q I L Q,
  .j35 F T Q I M O, .j35 F T Q I Q S, .j35 F T Q J L Q, .j35 F T Q L M O, .j35 F T Q L O S, .j35 F T Q M R S, .j35 F T Q O R S, .j35 F T S I L Q
]
private def sp60 : List (OrigSpec) := [
  .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I M J K, .j44 G Q J L K M, .j44 G Q J L K O, .j44 G Q J M K O,
  .j35 G Q I J K O, .j35 G Q I J L M, .j35 G Q L J K O, .j44 G R I L K M, .j44 G R I L M Q, .j44 G R I Q K M, .j44 G R L Q M O, .j44 G S I L K R,
  .j44 G S I Q K R, .j44 G S I Q L R, .j44 G S I Q M R, .j44 G S I Q O R, .j44 G S J O K R, .j44 G S J O M R, .j44 G S J Q M R, .j44 G S K O M R,
  .j44 G S K Q M R, .j44 G S L Q K R, .j44 G S L Q O R, .j35 G S I J L Q, .j35 G S I J M Q, .j35 G S I J M R, .j35 G S I J Q R, .j35 G S I L M Q
]
private def sp61 : List (OrigSpec) := [
  .j35 G S I L Q R, .j35 G S I M O R, .j35 G S I M Q R, .j35 G S Q I L M, .j35 G S Q I L Q, .j35 G S Q I L R, .j35 G S Q I M O, .j35 G S Q I M R,
  .j35 G S Q I Q R, .j35 G S Q J K O, .j35 G S Q J M R, .j35 G S Q L M O, .j35 G S Q L M R, .j35 G S Q L O R, .j44 G T I Q Q S, .j44 G T I R L Q,
  .j44 G T I S L Q, .j44 G T L Q O R, .j44 G T Q S O R, .j35 G T I J L Q, .j35 G T I J M Q, .j35 G T I J Q S, .j35 G T I L M Q, .j35 G T I L Q S,
  .j35 G T Q I L Q, .j35 G T Q I M O, .j35 G T Q I M S, .j35 G T Q I Q S, .j35 G T Q J L Q, .j35 G T Q L M O, .j35 G T Q L O S, .j35 G T Q M R S
]
private def sp62 : List (OrigSpec) := [
  .j35 G T Q O R S, .j35 G T S I L Q, .j35 G T S I Q S, .j35 G T S J L Q, .j35 G T S L O R, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M,
  .j35 I O L J L M, .j35 I Q J J K O, .j35 I Q M J K O, .j44 I R K M M Q, .j44 I R L M J K, .j44 I R L O J K, .j44 I R L O J M, .j44 I R L O K M,
  .j44 I R L O M Q, .j44 I R M O J K, .j44 I R M O L M, .j35 I R L J K L, .j35 I R L J K M, .j35 I R Q J K L, .j35 I R Q J K M, .j44 I S L M M R,
  .j44 I S L O J R, .j44 I S L O K R, .j44 I S L O M R, .j44 I S M O J R, .j44 I S M O K M, .j44 I S M O K R, .j35 I S L K M R, .j35 I S M J K R
]
private def sp63 : List (OrigSpec) := [
  .j35 I S Q J K M, .j35 I S Q J K O, .j35 I S Q J K R, .j35 I S Q J L R, .j35 I S Q J M R, .j35 I S Q J O R, .j35 I S Q K M R, .j35 I S Q M Q R,
  .j44 I T L O M Q, .j44 I T M O K R, .j44 I T M O R S, .j44 I T O R K M, .j44 I T O S K R, .j44 I T O S M R, .j44 I T Q S J K, .j44 I T R S K M,
  .j44 I T R S L Q, .j35 I T L J M O, .j35 I T L J O R, .j35 I T Q J L Q, .j35 I T Q J O S, .j35 I T S J L Q, .j35 I T S J O R, .j35 I T S J Q R,
  .j35 I T S L Q R, .j35 I T S M Q R, .j44 J Q L M K O, .j44 J R L Q K M, .j44 J S L M O R, .j44 J S L Q K O, .j44 J S L Q K R, .j44 J S L Q M O
]
private def sp64 : List (OrigSpec) := [
  .j44 J S L Q M R, .j44 J S L Q O R, .j44 J S M O K R, .j44 J S M Q K R, .j44 J S M Q O R, .j44 J T L Q O R, .j44 J T L S O R, .j44 J T Q S O R,
  .j35 J T Q M R S, .j44 K R M O O Q, .j44 K S L O M R, .j44 K S L Q M R, .j44 K T L Q R S, .j44 K T M O R S, .j44 K T O S M R, .j35 K T L M R S,
  .j35 L S Q M O R, .j35 L S Q M Q R, .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T Q S O R, .j44 L T R S O R, .j35 L T Q M O R, .j35 L T Q M O S,
  .j35 L T Q M R S, .j35 L T Q O R S, .j35 L T R O R S, .j44 M T O Q R S, .j44 M T Q S O R, .j44 M T Q S R S, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.leaf sp31)))))) (.node (.node (.node (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35))) (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55)))) (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))) (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.node (.leaf sp63) (.leaf sp64)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M Q S,N E I L,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k I R M,k B S R,k A A J,k B M F,k G I J,k J A A,k J R L,k B S Q,k B S O,k B S B,k A R A,k D G G,k G J S,k G I L,k B S M,k E R S,k B Q E,k B R A,k G J M,k E F A,k B Q T,k E F B,k B J D,k G B M,k G K B,k G J F,k I D S,k E F S]), ([N A B D,P F G I,N G J K,P J M Q,P M Q T,N J M O,N D I L,P G J L],[k A A I,k A A K,k A A T,k B S S,k B S T,k I G A,k I B E,k D A B,k E E F,k G F K,k J Q E,k D T Q,k F L D]),
  ([P G J M,P D G I,P A B D,N G J K,P J M Q,P M Q T],[k G A T,k J Q E,k D I R,k E T L]), ([N J M O,N E J M,P R S T,P M Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k D L O,k E F S,k B J B,k E L R,k A A J,k J R L,k A R D,k G K B,k G J S,k J R F,k E F T,k E R S,k A R F,k F I O,k F M T,k G B K,k G F R,k G G L,k G I Q,k D Q M,k J D S,k D R O,k E I E,k J L A,k E F Q,k E K I,k E O D,k G O F,k K D T,k K E A,k E I R,k I R K,k B T R,k G R S,k E B K,k F T O,k J K B,k D I E,k E S T]),
  ([N J K M,P D J L,P A B D,P Q S T,N K L Q,P M R S,N D J K,N B J K],[k A A R,k D J Q,k D T A,k G O B,k K B M,k F I R]), ([P J K M,P G J L,N D I L,N G J M,N E I L,N I L M,P M R S,P R S T,N M O R],[k A A A,k A A I,k A A K,k B J E,k J R I,k G J J,k E Q A,k E E G,k I S R,k I B E,k D G D]),
  ([P G J L,N B J K,N K L Q,P M R S,P A B D,N G J K,N D I L,N G J M,N E I L,N I L M,P R S T,N M O R],[k A A I,k A A S,k K D S,k K E E,k I G S,k K D Q,k D R R,k K E D,k A L S,k A L R]), ([N D I L,N G J K,P A B D,P J Q T,P L Q T,P M R S,P R S T,N J L M,N G J M,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B D T,k B J B,k G I F,k B S R,k D D I,k D J O,k D S Q,k A A J,k G J Q,k B J G,k F I L,k G I K,k E L T,k B S Q,k A B F,k A F B,k B R F,k G J T,k B J L,k K D M,k F D B,k F D F,k F L Q,k G J D,k B J S,k G T D,k K E F,k B G J,k D R T,k E O E,k G M D,k G J B,k K B M,k D O F,k D O K,k B J D,k G I G,k G J J,k E Q A,k B G L,k I S R,k D J E,k D G D,k I G R,k I D Q,k E E M]),
  ([P D I L,N G J M,N M O R,N I L M,N E J M,P M R S,P R S T,P L Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k G I F,k B S R,k D G I,k F E S,k F K G,k G B F,k G I K,k B S Q,k F R L,k A J J,k D D F,k K D M,k G B M,k F R I,k G J J,k K B M,k D L Q,k E E G,k E F K,k G L I,k G R A,k G I G,k D A E,k E Q A,k I S R]), ([N G J M,P A B D,P M R S,P J Q T,P L Q T,P R S T,N J L M,P J M O,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k A A S,k G I F,k B S R,k A A J,k B J G,k B S Q,k G J T,k B J L,k B J S,k K E I,k I G S,k K E G,k A L M,k B F L,k J L A,k D S F,k G G O,k K B M]),
  ([P A B D,P J M O,P L Q T,P M R S,P R S T,P J Q T,N J L M,N E J M],[k A A A,k A A D,k A A I,k A A M,k A A R,k A A S,k K E J,k G I K,k G I A,k J L B,k K D M,k F I E,k G A D,k J Q J,k G L S,k D I Q,k D K B,k E T S,k I L D]), ([N E J M,P M Q T,P M R S,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K E B,k B J B,k B S R,k A A J,k G J Q,k B J G,k G B F,k G I K,k J R L,k B S Q,k G J T,k B J K,k B J L,k B S D,k K D M,k J T J,k E R Q,k B M I,k B J S,k B O B,k B Q O,k B O A,k B O G,k B R B,k B M G,k G I F,k K E K,k E L D,k B S S,k B T D,k B T O,k F K G,k I B D,k I D T,k I G S,k E B S,k E G G,k I G L,k G I G,k D T A,k G G E,k K B M,k K B S,k D D B,k G F T,k G J B,k B L Q,k J D S,k E K K,k D Q Q,k F E B]),
  ([N A B D,P M Q T,P L M Q,N J O R,P G J L,P F J L,P E J M],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k B R D,k B S S,k B S T,k B T B,k G B F,k B R B,k B T O,k F K G,k I B B,k I B E,k I D S,k E B O,k E E I,k B K A,k F I O,k F M T,k G F R,k G G L,k G T A,k J D M,k J D S,k E I E,k J L A,k D A Q,k D M A,k F B D,k G O G,k J Q G,k E J B]), ([P B D F,N L M O,P L M Q,P M Q T,N A I L,P A B D,P D F I],[k G M T,k E S T,k D R E,k J K E]),
  ([N D I L,P M Q T,P L M Q,N J O R,P G J L,P F J L,P E J M],[k A A I,k A A K,k A A R,k A A S,k B R D,k G G S,k K E M,k D D I,k D J O,k B R B,k A R Q,k A B F,k A F B,k F D F,k F L Q,k J A A,k D G G,k I D S,k I G E,k B K A,k F I O,k G F R,k G G L,k D L R,k D Q M,k J D S,k D R O,k J L A,k G O F,k K E O,k D I E,k I G K,k E B O,k G R S,k B T R,k I R K,k E I T,k I G O,k D I R,k E T L,k G O A,k J Q G,k D S I]), ([P M Q T,P M R S,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K E L,k B J B,k A A J,k G J Q,k B J G,k G E B,k G F O,k J R L,k G J K,k D G F,k G J S,k E R S,k B R D,k G I Q,k B R B,k A R Q,k F R I,k E F E,k J A A,k G D A,k G G J,k A R O,k D G G,k F R Q,k F R S,k E K K,k E O E,k E K O,k K E M,k K E Q,k A M F,k F E S,k G B K,k A M E,k E F B,k I S M,k F A O,k A M K,k B D Q,k G S F,k I B S,k D A I,k A F S,k D I D,k F S R,k E A Q,k J D I,k G K J,k D K M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P L Q T,P D F I,P M R S,P R S T,P E J M,P A B D,P D I L],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k K E R,k A A J,k A M F,k F E S,k F S R,k G E B,k K D R,k A M E,k E A R,k E J Q,k J D S,k D G F,k E R Q,k F A O,k B Q M,k F R I,k B K A,k G B T,k J A A,k J A B,k G S F,k E K M,k D A I,k I S M,k G K J,k D K M]), ([P D G I,P K R S,N M O S,N F G I,P G I M,P M O Q],[k A A D,k A A M,k A A S,k G A E,k E G S,k J S Q,k B J F,k E I B,k F T T]),
  ([N F J K,N L M R,P L M O,P A B D,N M O S,P M O Q,P R S T],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k B Q K,k B O M,k G E B,k B K I,k E F E,k E J Q,k E M E,k J R Q,k B O L,k D G F,k B K D,k B E Q,k E B G,k E K F,k E K D,k F D O,k I K J,k B E O,k A O K,k G I G,k F O Q,k K B Q,k D B B,k G D B,k E I G,k K E T,k D I Q,k E T O,k E T S,k D S J,k J Q Q]), ([N B D F,P E J M,P R S T,P M R S,P A B D,P D I L],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k K E R,k A A J,k B J G,k G E B,k G F O,k G I K,k J R L,k B S O,k K D R,k B J F,k D G F,k D I D,k K D M,k B S M,k E R Q,k A K K,k F S M,k K E S,k B K A,k F T R,k K D I,k K D J,k B K E,k E D B,k E F D,k E J O,k E M D,k J R O,k K F A,k B K D,k F D O,k F D T,k B E Q,k G D I,k J F B,k B E O,k B F A,k D B D,k F O Q,k D D R,k E A O,k E A T,k F T A,k J S Q,k E O A,k G F B,k D B O,k F S B,k D T O,k F F G,k F F I,k F F J,k E J D,k E J G,k J Q S,k G B B,k J Q Q,k G M Q,k J T L,k F E L,k E B D,k I M T]),
  ([N E G I,N M O T,P R S T,N D F O,P D G I,N G I R,N I M R],[k E D S,k E D Q,k J T L,k I I B]), ([N L M R,N G L M,N D F O,N D F M,P M R S,P A B D,P B D F,P R S T,N E F L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k D S J,k K E R,k E D B,k I R J,k B O M,k A A J,k B J G,k G I K,k D G F,k B O L,k K D R,k B J K,k K D M,k B Q M,k E Q J,k B K I,k D T D,k E F E,k E M E,k J R Q,k F G S,k B K D,k F D O,k I J M,k G M R,k G M S,k E T G,k D I Q,k D J R,k J K M,k J K Q,k I M M,k K F D,k F Q K,k D B F,k G D O,k E M S,k E O A,k G B R,k K B Q]),
  ([P L M R,N D F L,P E J M,P M R S,P R S T],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k G G I,k K D J,k G E B,k I B S,k D G F,k D G G,k F R I,k J A A]), ([P E J M,P D I L,P M R S,P R S T,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K E R,k K F B,k A A J,k A M F,k B K F,k F A B,k G E B,k G I K,k J R L,k K D R,k G B Q,k A F I,k D G F,k K D M,k E R Q,k D M G,k A J K,k B K A,k B A T,k B B D,k B B F,k E T B,k E T D,k E T E,k A I S,k K F F,k D R F,k E F D,k K F E,k J F F,k G F M,k E S L,k I A Q]),
  ([N L M R,P I M O,P M O Q,P A B D,P D F Q,P J M O,P R S T,N E J K,P B E I,P L M O,N M O S],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k B Q K,k K F A,k B O M,k G F O,k B K I,k E J Q,k J R Q,k A O Q,k B O L,k B K D,k E F M,k D F R,k E F K,k F O Q,k G G B,k E A T,k K B Q,k F T A,k J K J,k D I D,k E T G]), ([P D I L,P A B D,P R S T,P M R S],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k K E R,k K F G,k A A J,k F A B,k F M R,k G B F,k G E B,k G I K,k D G I,k B S O,k K D R,k A G F,k D J I,k A R B,k K D M,k F R L,k B S M,k E F S,k E R Q,k G J J,k E F F,k G J F,k B K A,k D K B,k D L Q,k I K I,k I L D,k A G M,k K F I,k K D J,k K E I,k J L B,k G A D,k J Q J,k D I Q,k E T S]),
  ([P A B D,P M R S,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A R,k A A S,k K E R,k K F J,k B J B,k B S R,k A A J,k G J Q,k D D I,k D J O,k D S O,k I G S,k B S Q,k K D R,k A B F,k A F B,k K D K,k B Q M,k F D F,k F L Q,k G I F,k G I R,k G J O,k G T D,k J A A,k D G G,k I D S,k E F S,k I G T,k K E K,k B M Q,k K B J,k B M R,k D K B,k D T E,k E O E,k G L S,k K E D,k F I E,k K E E,k J L B]), ([P L Q T,P M R S,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K E R,k K F K,k B J B,k G I F,k B S R,k A A J,k G J Q,k G B F,k G I K,k B S S,k B T D,k B S Q,k K D R,k E L D,k B T O,k K D M,k E R Q,k F K G,k B K A,k I B D,k I G S,k I D T,k E B S,k E G G,k I G L,k G I G,k D T A,k G G E,k K B M,k D D B,k F I R,k G F T,k G J B,k J D S,k E K K,k D Q Q,k G O K]),
  ([P I M O,P B D F,P F G Q,P G I M,P M O Q,P M O T],[k A A D,k G E R,k J Q K,k D Q A,k F J E]), ([P M R S,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K E R,k K F K,k K F L,k B J B,k J R G,k A A J,k G E B,k G F O,k G I K,k B S S,k B S T,k B T B,k K D J,k B J A,k B O O,k B S O,k K D K,k K D R,k K D M,k F R L,k B O L,k B S M,k B K I,k E J Q,k E M E,k J R Q,k E R Q,k E F K,k B K D,k F O Q,k B E Q,k F Q K,k E F M,k K D I,k G I G,k A O K,k B E O,k A Q E,k E D Q,k K B O,k K B Q,k E B G,k E E B,k F T F,k J F A,k G A K,k B T I,k B T K,k F J I,k K F M,k F J M,k J S Q,k D Q K,k D R L,k F M A,k G E I,k D A O,k D L T,k F B E,k F B F,k E J D,k J Q Q]),
  ([N I M O,P B D F,P R S T,P M O Q],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k A A S,k K F O,k A A J,k B K F,k B J G,k G B F,k G E B,k J R L,k E R T,k B S E,k B J F,k D G F,k B L B,k B S F,k E F G,k E K A,k E M K,k E R R,k B J O,k B L F,k J S A,k J S B,k F D Q,k I J O,k B B E,k F J J,k B F B,k J S O,k A R G,k B E J,k B B F,k A K J,k B E O,k B Q F,k D Q R,k E F M,k E O A,k J F B,k F R L,k G D O,k B T B,k D B F,k E S L,k E T E,k E T G,k F Q K,k I A Q,k J K R,k E D S,k G F M,k I M O,k I D F,k D I Q,k E T O]), ([P E I L,P J K M,P I M R,N K R S,P R S T,P A B D,P B D F,P D E L],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k A J L,k A A J,k A R L,k B M F,k F I L,k G E B,k F A B,k A R K,k B M E,k G M B,k D G F,k I I L,k F R I,k I J M,k B D E,k K D K,k E T G,k E T E,k J R Q,k J K R,k D O L,k I M Q,k G S D])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N F Q T,P D E G,P L Q T,N J O R,P A D F,N L Q R,P F G J,P F J L],[k A A I,k A A R,k J K L,k J K I,k E O E,k D E R,k J D M,k A D D,k E E I,k F E S,k I B E]), ([P E G J,N D I L,P F J L,P B D F,P A B D,N L Q R,P D E G,P L Q T],[k A A A,k A A M,k A A S,k I B E,k G F O,k E O E,k I A J,k J K A,k E S T]),
  ([N D I L,P D G I,P A B D,P L Q T,P F G J,N J O R,P F J L,P B D F,N L Q R,P D E G,P M O Q,N M O R,N I L M,P D E J],[k A A I,k A A M,k A A R,k A A S,k K F T,k G F B,k E E I,k I G O,k J D M,k D I R,k F G O,k G K O]), ([P J K M,N D F G,P B D F,P M O Q,P R S T,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K F O,k K F Q,k A B B,k G I G,k D Q A,k A A J,k G J Q,k B J G,k F I L,k G E B,k G F O,k B J S,k A B A,k B O R,k G E R,k G J R,k B J K,k G J K,k G M B,k D G F,k B Q G,k E Q E,k E M M,k D Q T,k F R J,k B Q F,k A R E,k D G M,k K F R,k E F E,k I S R,k I S S,k G G J,k K D K,k D G D,k D G G,k G E O,k D M O,k D R M,k J K T,k D Q D,k K F S,k K G A,k E T G,k A M F,k F A B,k A K Q,k A M E,k A F T,k I A J,k A L A,k D I R,k E E I,k I F K]),
  ([P L Q T,N J K M,P B D F,P A B D,P F I L],[k A A A,k A A M,k A A R,k A A S,k F G O,k J K I,k G F O,k E T G,k G L O,k I K G,k D J Q]), ([N D F G,P A B D,P B D F,P R S T,P M O Q],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k K F K,k K G B,k D Q A,k A A J,k B J G,k F I L,k G E B,k G F O,k B L R,k E R F,k B J F,k G M B,k D G F,k G E J,k D Q Q,k J D S,k E S Q,k K G D,k D Q J,k K D K,k E F E,k E M E,k J R R,k J R S,k F D O,k E O K,k E D K,k G D R,k F Q K,k D B F]),
  ([P A B D,P B D F,P R S T,P M O Q],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K F Q,k K G E,k A A J,k F I L,k B J S,k E S K,k E S L,k E S O,k G M B,k E I D,k J F B,k D Q R,k J R Q,k K D K,k F I E,k J J R,k G K R,k D Q L]), ([N F I L,N J K M,P F K O,P K M O,P L Q T,P A E F,P B E F,P G K O],[k A A A,k A A D,k A A I,k A A M,k A A R,k A A S,k J D O,k J E A,k F I L,k F M R,k J D S,k E B E,k G L A,k G M A,k F D F,k F I E,k G T B,k J L A,k J L D,k D A R,k E I J,k D M B,k G M F]),
  ([P L Q T,P B D F,P M O Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K F Q,k K G F,k G I F,k A E O,k A E R,k A A J,k G J Q,k G B F,k G F O,k B J S,k B S T,k B T A,k B T D,k G J R,k E L D,k E O S,k B T O,k F R I,k F K G,k E F E,k I B D,k I B F,k I D T,k I G F,k G I D,k E B S,k E E K,k E G G,k D E K,k G I G,k A D T,k A E A,k K G G,k A K L,k B A J,k F G O,k F M D,k D R I,k A K T,k G L R,k D A O,k D Q Q,k E D T,k F B J,k J D K,k J L A,k A G Q,k G E O,k D L T]), ([P B D F,P M O Q,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K F O,k K G F,k K G I,k B S R,k A A J,k G B F,k G F O,k B T B,k B S Q,k K D K,k B T O,k F R L,k D S O,k E J Q,k J R Q,k A M F,k F J I,k E F M,k F K M,k D Q J,k B Q F,k J R R,k J S T,k E G A,k A R O]),
  ([N J K M,N L O R,N M R S,P M O Q,N F I K],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k E R F,k D S O,k E F E,k E J Q,k B L R,k G B F,k G E B,k J R S,k D G F,k E A M,k F D O,k F O Q,k B S S,k D B D,k F A B,k G D J,k D J I,k E K Q,k J R R]), ([N L O R,P M O Q,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K F O,k K G J,k B S R,k D S O,k E F E,k E J Q,k E M E,k E R B,k J R Q,k B K F,k B J G,k G E B,k G F O,k E R T,k B S Q,k A R L,k B E Q,k B J F,k D G F,k D I D,k B Q L,k B E O,k B F D,k F D O,k F R K,k A K K,k F D T,k F S M,k F T R,k K G K,k J S T,k B Q F,k D O L,k E F M,k E K F,k E O A,k G T R,k F R L,k I S B,k G D I,k J F B,k G F B,k B T B,k D B D,k D B O,k F A R,k F O Q,k F S B,k D D R,k D K K,k I R R,k D T O,k I R A,k F F G,k F F J,k B L F,k J D E,k J Q T,k E B D,k G B B,k I O A,k G R K,k E T Q]),
  ([P G I L,P D E F,P D F J,N J O R,P L Q T,N G L O],[k A A D,k A A R,k B E Q,k G A D,k B E O,k D D D,k I A K,k F E K,k E B O,k I F S]), ([N E F J,P D F G,N J O R,N E G K,N G J K,P L Q T,P E F I,P F G I,N L Q R,P D F J,N F J K,N J L M],[k A A A,k A A I,k A A M,k A A R,k A A S,k E B O,k D D T,k D K M,k E B F,k G B F,k I G K,k B M E,k F E S,k F K G,k G K J,k G K L,k D A E,k D T Q,k G R A,k F S F,k E E I]),
  ([P D I L,N G J K,N J O R,P E G I,N F G K,N E F K,P E F J,P L Q T],[k A A A,k A A K,k A A M,k A A R,k A A S,k A O E,k D F R,k F E S,k F K G,k B M F,k G B F,k D G D,k B M E,k G L J,k G Q T,k D D O,k B T T,k I A L,k G K K,k E I T,k D L B,k F Q T]), ([P E F G,P J L Q,P L Q T,N J L M,P D E F,P F G I],[k A A A,k A A M,k A A S,k F O I,k G B F,k J Q D,k I A L,k E I M])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N K M O,P L Q T,N J O R,N J L M,P I R T,N L Q R,N I L M,N G L O,N B D F,N M O R],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k E L G,k E Q A,k E R E,k B M F,k G E B,k G F O,k B M E,k D G F,k D I D,k F R I,k F S R,k I S O,k I S R,k E A Q,k J D G,k J D I,k D F R,k D G S,k D I E,k K G M,k E D M,k E I D,k J K T,k K G O,k F Q F,k K G Q,k B D G,k I B B,k I G A,k I G I,k B D F,k E K K,k A Q D,k B A E,k K G R,k A O J,k A M Q,k E A G,k A Q S,k B G M]), ([N D I L,P D E F,P D F K,P F K L],[k A A I,k A A O,k I B D,k I G L,k E B S]),
  ([P D E F,P E F J,P L Q T,P D F K,P F K L,N J K M,P D F J,N J O R,N G L O],[k A A A,k A A I,k A A M,k A A R,k A A S,k A I M,k K G T,k K G M,k G B F,k F R L,k F E S,k F K G,k J L A,k D L J,k G Q T,k E I J,k G L I,k I A L,k B T R]), ([P D I L,P L Q T,N G L O,N J K M,P A B D,P B F G],[k A A A,k A A D,k A A I,k A A M,k A A R,k A A S,k A M F,k F A B,k F E S,k F I L,k G B F,k A M E,k A D L,k G R B,k F A O,k D D K,k E I J,k I F T,k J L A,k A G E,k G A D,k D I Q]),
  ([P M O Q,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K F O,k K G J,k K G L,k B J B,k A A J,k G J Q,k B J G,k F I L,k G E B,k G F O,k B S E,k G I D,k G I S,k K D K,k K D L,k G J K,k D G F,k D I D,k B S F,k E R R,k B K Q,k G I F,k F R I,k F S R,k B K A,k B M J,k B K R,k E L D,k E O S,k J D S,k K G S,k D I E,k G I G,k J A D,k J E A,k E B E,k D G K,k D I F,k K I A,k A I Q,k B S S,k D F M,k I T O,k I R L,k D M L,k E J A,k A G O,k K I B,k I G Q,k I G S,k D J Q,k G L S,k F I E,k J L A,k J L D,k D R R,k D I S,k G M D]), ([N D I L,P L Q T,P K M O,P D E F,P F K L,P E M O,P D E G,P G K L],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K G T,k I G G,k J R I,k F I L,k G F O,k I G S,k B T E,k D J Q,k G L O,k F G O,k J D S,k J E A,k D Q Q,k D I F,k G M B]),
  ([P L Q T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K I D,k G I F,k A A J,k G K A,k G J Q,k G B F,k G E B,k E G M,k E L L,k E Q L,k E S D,k E L D,k E O S,k D G F,k J R I,k F R I,k E F E,k I T Q,k I T T,k J A A,k G I D,k D F T,k D G E,k D L J,k K I E,k F E S,k F K G,k G L I,k B T O,k D A F,k K I B,k G R A,k D L T,k E D T,k G E O,k J L A]), ([N E F I,N I K M,N M R S,N L O R],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k E A M,k E Q S,k B K I,k E F E,k E M E,k B J G,k G E B,k G F O,k B A I,k J S E,k B J F,k D G F,k E A K,k J F B,k F S M,k F R E,k J R R,k D I D,k D L F,k E G A,k E O K,k F B B,k A R O,k I S K,k F R L,k D A D,k B T B,k F L J,k E S L,k E D K,k D Q A,k G E J]),
  ([P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K F O,k K I D,k K I F,k A A J,k G K A,k B J G,k G E B,k K D K,k E S D,k B J F,k D G F,k E F E,k E J Q,k E M E,k J R I,k F R E,k E R F,k J R S,k D L F,k K I G,k F B B,k F L F,k B T R,k B T S,k G D B,k I S J,k E G R,k E K Q,k J R R]), ([N L O R,P K M R,P G L Q,P A B D,N J K M,N F J M,N F G I,P E F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k E G R,k E G S,k B K I,k D O J,k E J Q,k J R G,k J R S,k F I L,k J R R,k B J F,k J S D,k G T E,k B B A,k G D F,k J B A,k E I A,k D E T,k E K Q,k E K R,k B O L,k A J I,k F T T,k A E G,k K B L,k K D D,k D I Q,k F G R,k E T O,k E T S,k J T A,k D S K,k K B R,k J Q R]),
  ([N O R T,P D G I,P E F K,N E G I,P K M T],[k A A K,k A A M,k A A O,k A A J,k E L J,k E Q T,k I T J,k F T T,k G A G,k E D K,k J T M]), ([N G L O,P I R S,P G L Q,P A B D,P E F M,N E G I,N M O R,P K M R,P E I Q,N L Q S,P L O R,P E F K,P K M T,P D J K],[k A A A,k A A D,k A A K,k A A M,k A A S,k K I I,k D L A,k E D I,k G E B,k I F T,k B J F,k D G F,k E T O,k D I Q,k F T T,k K I K,k E D K,k K D E,k F R K,k J T G,k E L O,k B D S,k J B L,k I T L,k I R F,k G T K,k F A R]),
  ([P G L O,P D G Q,P A B D,P D I L,P L O R],[k A A D,k A A K,k A A J,k G B E,k J O Q,k A L F,k E T R,k D I Q]), ([P D I L,P K M R,P E F M,P A B D,N E G I,N M O R,P L O R,P E F K,P K M T,P G I L,N J K M],[k A A A,k A A D,k A A G,k A A M,k A A R,k A A S,k K I I,k E D I,k B E Q,k F A B,k F M R,k B J F,k B E O,k A G F,k D J Q,k I L A,k K I M,k I F T,k E T O,k D I Q,k F T T,k G A B,k G A I,k K I K,k E D K,k K D E,k J T S,k G A J,k K I L,k J T G,k J B S,k E L O]),
  ([N J K M,P E F M,P G I L,P A B D,P E F K,N F G I,P E F I,N B D F,N F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k B B M,k E K B,k E K D,k E K E,k B A I,k A S M,k J R G,k B E Q,k G E B,k B B K,k B O S,k E J L,k E I J,k B O K,k B O O,k B E O,k D G F,k D I F,k F M O,k G D O,k B K A,k E S B,k K I J,k D G B,k F Q K,k K I O,k I D R,k I G L,k I G S,k A R E,k E L J,k D J Q,k D G M,k G K T,k G L S,k A J L,k F B L,k F I A,k F I D,k F I F,k D M M,k K D E,k J B O,k F I I,k E L O,k J T G]), ([N L M O,P D J L,N D G Q,N F G I,N E J L],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A S,k E F Q,k B J T,k J R L,k I L B,k E I F,k E R S,k G G Q])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P L M O,N E I L,P E F K,N K M O,N L Q T,P O R T],[k A A I,k K D G,k B K A,k E L G,k I S O]), ([N D I L,N D J K,P A B D,N L Q T,N F G I,P O R T,P G I L,P E F K,N K M O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A L G,k E G S,k D D I,k D J O,k J R L,k A L I,k B J K,k A F D,k A D K,k I G D,k A B D,k A R I,k F B L,k D G O,k A J L,k I T O,k J A A,k K I S,k B D O,k D G G,k B J T,k D S L,k E R Q,k E L K,k D M R,k G G Q,k E R S,k F I B,k G G K,k G L S,k K D O,k D J R,k D J T,k B R S,k J T B,k K A R,k F A E,k A L J,k I L Q,k K I R]),
  ([N L M O,P J K R,P A B D,P O R T,P E F K,N G L O,P D I L,P G I L,P D E G,N F G I],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k E R Q,k B J T,k B E Q,k F Q K,k J R F,k J R L,k E I F,k D E E,k B E F,k G G Q,k E R S,k F F R,k G A A,k G B J,k I K S,k I T K,k D I Q,k K D O,k B D O,k E T S,k E L K,k J Q M,k J T B]), ([N D J K,N E G I,P E F K,P A B D,N K M O,N G L O,N L Q T,P O R T,P G I L,N F G I],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k K I T,k D O R,k B Q J,k B E Q,k F M R,k G E B,k F A B,k E S D,k B E O,k D G F,k A G F,k A J K,k D J R,k K J A,k B I B,k K D G,k E L G,k J S A,k I S E,k I S G,k G A E,k A J G,k D I Q,k E T O]),
  ([N E G I,N G L O,N F G I,N F J K,P A B D,P E F K,N K M O,N L Q T,P O R T,P G I L,P L O R],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K J B,k B A I,k D L A,k A A J,k B O R,k B Q J,k B E Q,k J R L,k I F T,k E J L,k E S I,k E S D,k B E O,k E T O,k D I Q,k F T T,k G A B,k E D L,k K D E,k G A J,k J T I,k E R S,k G A A,k J R F,k B I B,k K B T,k E L G,k I S E,k I S G,k G A E,k G A F,k G T K,k J S A,k B K T,k F A R,k E K F,k E K G,k E D R,k J S Q,k I R E,k K D I,k J T O]), ([P E G I,P O R T,P M R S,P E F K,P M O Q,N L Q T,P A B D,N F G J,N F J K,P G I L,P I J M,P B F G,P L O R],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A R,k A A S,k K I I,k A Q I,k A A J,k B E Q,k F L J,k F Q K,k G D K,k G E B,k J R L,k A Q G,k G D T,k A E S,k D G B,k D G E,k K D E,k D G F,k B F A,k D J D,k G D O,k G D M,k F D O,k G E A,k A L G,k D I R,k E I L,k J T E,k G K E,k E R S,k F A B,k J T B,k E I S,k D A Q,k F R F,k E L K,k G A R,k J R F,k K B T,k E K M,k J S A,k G S A,k F R J,k G S G,k J B R,k G T L,k I R I,k F A R]),
  ([P O R T,P L O R,P A B D,N L Q T,P G I L,P E F K,N K M O,N F G I,N F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k B J B,k A S M,k D L T,k E G R,k A A J,k B O R,k B Q J,k G E B,k G I T,k E S I,k E S D,k D G F,k K J E,k K J D,k F I K,k G B E,k J O Q,k J R E,k A E J,k A L I,k G L S,k D I Q,k D J T,k E T R,k E T T,k I K J,k I L A,k I T O,k J A A,k K I S,k D J R,k K I T,k B D O,k D G G,k K I R,k I Q E,k E L K,k I K K,k K A R]), ([N O R T,P A B D,P E F K,N K M O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k E S E,k E R D,k A A J,k E L J,k G E B,k I T O,k J B I,k D G F,k A J M,k F D O,k F R G,k F R T,k K B T,k A S F,k J R F,k D B M,k F R F,k F S A,k E R S]),
  ([P B D G,P L M O,P L O S,P J K M,P D J K,P D G Q,P A B D,P G L Q],[k A A A,k A A I,k A A S,k E T R,k E T S,k E T O,k J R I,k I D K,k I F T,k J O M,k J Q R,k E S F]), ([N D E F,P G I L,N L Q T],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A E R,k B S S,k D F M,k D F O,k D F Q,k D F R,k D F T,k A A J,k B Q J,k B E Q,k B J G,k F M R,k G E B,k G F O,k J R L,k G D B,k G D I,k B E O,k B J F,k D G F,k A S K,k E G T,k K I Q,k J R I,k E S D,k K J G,k K J F,k B K I,k D S O,k E F E,k E J Q,k J R Q,k J R T,k B K G,k F A B,k F D O,k F R G,k I K J,k B B T,k D M J,k E I L,k E K F,k E K G,k E R S,k E I I,k A G F,k E K T,k A G R,k G D O,k F R F,k D J R,k J S J,k G T M,k D B F,k J R F,k F Q K,k K B T,k K J I,k E L G,k D I Q,k I S E,k F T T,k G A E,k K E T,k E D L,k K D I,k J T K,k J T O,k K D B,k I R E,k F A R]),
  ([P E F K,N K M O,N L Q T,P G I L,P A B D,P O R T,P L M O],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K J J,k B J G,k G E B,k F Q I,k B J F,k D G F,k B B Q,k F R E,k B B R,k A O M,k F O Q,k A S O,k E J Q,k A S R,k K J F]), ([N I M O,N F J K,P D E F,N M O R],[k A A A,k A A M,k A A S,k E J T,k J S A,k G E B,k J R L,k E B G,k F O R,k A O K]),
  ([N J K R,N F J K,N B D I,N E F K],[k A A A,k A A M,k A A S,k B B T,k E B G,k G B F,k B B S,k G Q T,k D K Q]), ([P E F J,P D E J,N F G J,P M O Q,P M R S,N M O R,N E G I,P O R T,P L O R,P I M O,P G I L,N E F K,P D E F,N B D I],[k A A A,k A A D,k A A M,k A A R,k A A S,k A Q F,k E D G,k I A K,k B E Q,k G B F,k F E G,k G A B,k G A E,k G Q T,k K D E,k I S D,k B T T,k G A J,k E K M,k J T E,k F R R,k E E G,k D L Q,k G A R,k G L G]),
  ([P D G I,N E F J,P G I L,P M R S,N B D I,N M O R,P M O Q,P A B D,N E J K,N F J K,N E G I,P O R T,P L O R,P I M O,N F G I],[k A A D,k A A R,k D K M,k G A E,k A K D,k D T O,k E D G,k B E Q,k F E G,k G A B,k E D Q,k A F K,k G K G,k K D E,k D I E,k D A I,k G A J,k J T E,k E B L,k F T M,k E F S,k G R T,k G S K,k I R I,k G T O,k F A R]), ([P F J M,P J M O,P D F G,N F J K,P A B D,P M O Q],[k F T M,k J F E,k D I E,k E S L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P J M R,P Q S T,P D F G,P A B D,N F J K,P D I Q,P F J L,P B D G,P G I Q,P M R S,N L Q S,P I J M],[k A A G,k K A T,k J T E,k F F D,k J Q M,k J R B,k E T S,k E T T,k I K O,k I Q F,k D B T,k D I E,k A D D,k E S O,k D E S,k J J S]), ([N J M R,P D E J,P I M O,P M O Q,P A B D,P D I L,P L O R,P L M O,N D G L,N M O R,P D F G,N F J K,N E F J],[k A A M,k A A R,k B M S,k E B F,k E B L,k F A B,k B M E,k K J R,k E F S,k I D G,k B I B,k K I M,k I K L,k I K T,k D L R,k G R T]),
  ([P Q S T,N F J K,P A B D,P D F G,P D I Q,P F J L,P B D G,P G I Q,P M R S,P J M R,P I J M,N L Q T],[k K J S,k B R S]), ([P J O R,N G S T,P G I L,P O R T],[k A A A,k A A S,k B J G,k K A B,k K A G,k B E S,k B F I]),
  ([N F J K,P L O R,P G I L,P O R T,P D I L,P A B D,P M R S,N L Q T,P M O Q,P L M O,N F G I,N E F K],[k A A A,k A A B,k A A D,k A A K,k A A R,k K J J,k G B G,k K D G,k A O R,k B J B,k A S M,k D Q A,k E G R,k A M F,k B E Q,k F A B,k K J L,k D G G,k G I M,k A I E,k B E O,k F Q K,k K J O,k E B I,k K J Q,k D I Q,k E T O,k K J T,k K K A,k K D E,k F E R,k I Q E,k E T T,k J R E,k K K B,k E B O,k I F S,k D B T,k D I E,k A D D,k E S M,k D E Q,k J G R]), ([P L O R,N F G I,P J K M,P G I L,P O R T,P D I L,P A B D,N L Q T,P M O Q,P L M O,P M R S,N E F K],[k A A D,k A A M,k A A R,k A A S,k K J J,k B Q K,k K K D,k D T O,k B E Q,k J F B,k B E O,k F O L,k F O K,k J O O,k J D E]),
  ([N F G I,P M O Q,P L M O,P M R S,P A B D,P J K M,N E F K,P G I L,P O R T,P D I L,N L Q T],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k K J J,k K K E,k D Q A,k D T O,k E G S,k B E Q,k F A B,k F M R,k G E B,k G F O,k E F E,k E J Q,k J R Q,k B J F,k B E O,k A G F,k D G F,k F O Q,k E R I,k K J M,k F O K,k D J R,k I K J,k D K K,k J F B,k J D E,k E S L,k F A S,k G B B,k D I D,k D A G,k F S M,k G R L,k E A O,k K J I,k J S K]), ([N B D F,P Q S T,P A B D,P F I O,P G I L,N L Q T,P L M O,N I M O,N J K R,N E F I,N D F G],[k A A A,k A A M,k A A R,k A A S,k K I I,k D G R,k B J G,k F M R,k G F O,k G F B,k B J F,k D I D,k E A L,k B F T,k D M T,k E O B,k F S M,k E O O,k A G T,k E A O,k J S M,k G T O,k K D I,k F A R,k J T O,k I R B]),
  ([N M O S,N I M O,N G I K,P K R S,P G I L,P I J R],[k A A A,k A A K,k A A M,k A A R,k A A S,k K I I,k B L B,k J S Q,k J S M,k J S S,k E D L,k E O O,k F Q K,k B F T,k D G B,k G D O]), ([P B D F,P M O S,P L M O,P E I M,P D F Q,P A B D,P F L Q],[k A A A,k A A K,k A A M,k A A S,k E T F,k E T B,k G E B,k J J K,k D G F,k I B R]),
  ([N I M O,N J K R,N E F I,N L Q S,P L M O,P A B D,P F I O,P G I L,N L Q T,N D F G,P D F Q,P F L Q,N G I K,P I J R,N M O R],[k A A A,k A A M,k A A O,k A A S,k K I I,k E F F,k E L T,k G F O,k E R I,k K K I,k K K J,k D G R,k D I D,k K K G,k G F B,k F S M,k K D B,k E O B,k E A O,k J T K]), ([N B D F,N J K R,P G I L,N E F I,P G K M,P I M O,P M O Q,N D F G],[k A A A,k A A I,k A A M,k A A R,k A A S,k D G R,k E A R,k G E B,k G F O,k G F B,k D D R,k D I D,k E E B,k F D T,k F T A,k A Q E,k A B L,k I R Q,k F Q K,k D B G]),
  ([N L O R,N K M O,P G I L,P A B D,P F L Q,N B D I,N E F I,N D F G,N L Q S,P L M O,N L Q T,N G I K,N M O R,N G L M,N I L R],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k D Q B,k B Q A,k E Q A,k E R E,k B K G,k E F E,k J R Q,k K B K,k E L T,k F M R,k G B F,k G E B,k E S I,k E B A,k E R I,k E S D,k A G F,k D J J,k D G F,k D J R,k F R E,k I J M,k K K K,k F R J,k G E R,k K K L,k A F K,k E T B,k E T F,k E T G,k I B M,k D R G,k J J B,k J J D,k E S F,k D L I,k E D Q,k J K O,k F B B,k F L J,k J S J,k J S K,k D A D,k E O O,k J B M]), ([P D J K,P A D F,P L M R,P Q S T,P M R S,P J K M,N D F L],[k A A M,k A A S,k I D A,k I K G,k J J L,k F E F]),
  ([N F Q S,N D F L,N M O R,N E F L,P D J M,P M R S,P L M R,P L O R],[k A A K,k A A S,k J J L,k A A J,k J J M,k I F Q,k I T I,k E F S,k D G G,k I B S]), ([P B D F,P M O Q,N M O R,P G I L,P Q S T,P D E F,P M R S,P L M R,P L O R,P F G I,P J K M,P D E L,P A B D,N B D I],[k A A A,k A A K,k A A M,k A A R,k A A S,k A E Q,k A B B,k B J E,k B E Q,k J F Q,k F M R,k A B A,k A B J,k G F A,k E T B,k A G F,k J T E,k A I S,k K K O,k D K B,k D J R,k K K Q,k J S A,k E T F,k F F O,k G E R,k I J S,k I K I,k J A T,k E F S,k D G G,k I D B])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P I M O,P Q S T,P A B D,P M R S,P G I L,N B D I,N M O R,P M O Q,P F G J,N E F I,P G K M,P J K M,P D F I,P F G I],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k F T A,k A K B,k B J E,k E A R,k B E Q,k F S B,k G E B,k G F B,k E A T,k I R Q,k I R R,k A G B,k F D T,k G A J,k D G D,k D I R,k J T E,k F Q K,k A Q E,k D L A,k E E G,k G K F,k G A R,k D A I,k E F S,k G R T,k G S I,k I R I,k G T M,k F A R]), ([N K M O,P D I L,P G I L,N L Q T,P L M O,P O R T,P A B D],[k A A A,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K J J,k B O J,k K D G,k K J K,k B O R,k B Q J,k F A B,k B J G,k B L T,k G E B,k G F O,k B O O,k E Q A,k E S I,k E S D,k B J F,k D G F,k E S B,k K K F,k A J K,k A S R,k F S B,k G E J,k G E M,k G E Q,k J F Q,k A S O,k G F M,k F O Q,k K K M,k B Q K,k K D E,k K K R,k D G R,k D I D,k K K S,k B L A,k J S A,k B K T,k K K G,k E B A]),
  ([N D F G,P M R S,N J K M,P D E F,P G I L,P Q S T,N B D F,P D F L],[k A A A,k A A M,k A A R,k A A S,k D G Q,k D G R,k D G T,k B E Q,k B J G,k G F O,k G F B,k A S O,k G F A,k B J F,k D I D,k E M S,k F O Q,k F S M,k J T G,k E A M]), ([N E F I,P M R S,N J K M,P A B D,P Q S T,P D F I,P D E F,P D F G,N F G L,N F G I,N F I M,N I L M],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A R,k A A S,k D D S,k D K L,k E A T,k E A Q,k F S L,k D T O,k E G S,k J S I,k J S L,k A K O,k B B A,k I K M,k A O L,k B J F,k B R E,k A K L,k F T E,k E B E,k F S M,k F S S,k J D K,k J F B,k E A M,k K I M,k F F J,k G T I,k J T G,k B K G,k J Q R,k F A R,k E R G,k E B A,k J T Q,k I R B]),
  ([N F G I,N A D G,N J K M,N E F M,N B D I,P D E F,N B D F,N G L O,P G L Q],[k A A D,k A A M,k A A S,k D G Q,k A S M,k D D D,k D T O,k A D B,k E I J,k A G B,k F O K,k G A L,k J D K,k D B T,k E B E,k A I L,k G Q S,k F R L,k D A A,k D L J,k G L G]), ([P F G I,P Q S T,P A B D,P G I L,N J K M,P D E F,N B D F,P D F L],[k A A A,k A A M,k A A R,k A A S,k K I I,k A S R,k F S B,k B J G,k F M R,k G E B,k G F O,k A S O,k D G R,k K L A,k B J F,k D I D,k F O Q,k G F B,k E Q R,k F D T,k F S M,k D M S,k E D T,k E M T,k A B O,k E A M,k A G T,k A Q E,k J T S,k G T O,k F Q K,k F A R,k D B I,k I R D,k J B J]),
  ([N E F I,P Q S T,P G O Q,P I M O,P D F I,N J K M,P A B D,P D E F,N F G L,N F G I,N I L M,P D I L],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A R,k A A S,k K I I,k A K E,k E A Q,k F S L,k D T O,k E G R,k E G S,k G E B,k I K M,k A O L,k D K K,k B J F,k E B E,k F S M,k J D K,k J F B,k E A O,k K I M,k F A S,k G T I,k E F E,k J R Q,k J R R,k D A G,k F A R,k E R I,k E R O,k J S K,k K L B,k I R G,k I I E,k G R L,k E T Q]), ([P Q S T,N B D F,P D E F,P G I L,P A B D,P D I L,P K M O,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k J R I,k A A J,k B E Q,k B K F,k F A B,k G B M,k B J G,k B L S,k F M R,k G B F,k G F O,k J R F,k B E O,k B F D,k B J L,k A G F,k D I D,k K B T,k D J Q,k A K K,k I L A,k K L E,k A K E,k D T O,k A I E,k F O K,k F Q K,k K L F,k F O Q,k E J Q,k J D S,k J E A,k K I M,k E B E,k E K D,k E K E,k G Q T,k I A K,k D K O,k F E G,k K I O,k K L D]),
  ([N F I L,N Q S T,P G I L,N J K M,P O R T,P D E F],[k A A D,k A A I,k A A R,k A A S,k E J Q,k J D S,k K D E,k E B E,k G A B,k I A K]), ([N B D F,P D I L,P D E F,P G I L,P A B D,P O R T,P K M O,N I L M],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k K L G,k J R G,k J R I,k B J G,k B L S,k G F O,k G I J,k B O O,k K L I,k B J F,k B J L,k D I D,k E S J,k E S B,k F O Q,k F S M,k F S Q,k F T A,k F S S,k E A M,k K D E,k E A T,k J R S,k B K D,k E R G,k K D D]),
  ([P K M R,N E F L,N J M R,N K O S,P G I L,N F Q T,P F L O,N G I K,N F Q S],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A R,k K I I,k E M A,k I R J,k B A R,k J R G,k D F S,k A A J,k E R O,k D G F,k B A L,k J J M,k J J J,k K B L,k F R E,k F Q I,k E F E,k J R S,k J K O,k D L F,k E D K,k K B R,k F B B,k F L J,k E O L,k D A D,k I R S]), ([P D I L,P A B D,P G I L,P O R T,N L Q T,P L M O],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k K J J,k K K T,k B K A,k A A J,k B K F,k F A B,k B J G,k F I L,k F M R,k G B F,k G E B,k B L S,k J R I,k K L J,k B J F,k A G F,k D J I,k D G F,k B J L,k A F K,k G M B,k D J Q,k A J K,k F R E,k I I I,k D Q Q,k I F G,k I K G,k B A T,k B B F,k J F B,k E T F,k E T G,k E T B,k E T E,k E S L,k J J E,k J J G,k A I S,k I F O,k I I A,k D Q A,k J J M,k G E J,k J K G,k E F E,k J R Q,k J R R,k K A A,k F D O,k E R I,k K L K,k E E T,k E M S,k E R G,k I I D,k G D O,k D J L,k D B F,k J S K,k F Q K,k J K O,k E D R,k B S G,k J I M,k E F I,k J T Q,k J I L,k E D Q]),
  ([P F G I,P Q S T,P M O Q,P A B D,N D G J,N D J M,P I J M,P M R S,P J M O,P G I L],[k A A R,k B E Q,k F G D,k G F A,k J T E,k D K B,k D S D,k G L M,k G F I]), ([N J M R,P D F G,P A B D,P J M O,P M O Q,N D I L,N I L M,N E F J],[k A A I,k E B L,k I G T,k F M I,k J F E,k D K B,k E S L,k A F M]),
  ([P Q S T,P M R S,P F J L,P A B D,P J M O,P M O Q,N D I L,N I L M,P G I L,N L Q T],[k A A D,k A A I,k A A M,k A A R,k A A S,k D J M,k D S L,k A L G,k B R S,k K J J,k B E A,k I G T,k B E Q,k G G D,k A L I,k I A T,k A L S,k D R J,k K L M,k D Q A,k D T O,k K L O,k J T E,k K A T,k F A E,k F I I,k I L E,k I M B,k G L S,k J F B,k D J S,k D I E,k E S O,k G K R,k J J S,k I I J]), ([P B D F,P L Q S,N I L M,P D F G,P A B D,N A G I],[k A A R,k E S M,k G K R,k J G R,k D Q L])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N K M R,P F J L,P O R T,N L Q T,N I L M,P A B D,P J M O,P G I L,N D I L],[k A A A,k A A D,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k K J J,k D S O,k B Q J,k I G S,k E S I,k I B B,k D T A,k J R I,k E S D,k K L Q,k K D E,k F I D,k G E M,k J O E,k D Q A,k D T O,k K L R,k F O L,k J F B,k D I E,k F T J,k I G K,k K B F,k E B O]), ([P A B D,P O R T,P G I L,N L Q T,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K J J,k K D G,k K L L,k B J B,k B K A,k F M R,k G E B,k A L G,k D D I,k I G S,k J R J,k D G F,k A L I,k I D R,k A D K,k I A K,k A R E,k A B D,k E B I,k D G M,k F B L,k B B J,k A J L,k A G T,k K G T,k J A A,k D G G,k I D S,k E F S,k K L S,k B O R,k J R I,k D J Q,k D M S,k E B E,k G F B,k A K S,k J F B,k G L M,k A F Q,k F G D,k E S L,k D Q A]),
  ([N D I L,P D F G,P B D F,N F G L,N E F J,N M O R,N I L M,P D E K],[k A A A,k A A I,k A A K,k A A M,k A A S,k I D T,k D S O,k A A J,k E G G,k J R I,k E B E,k J D K,k J F B,k J O Q,k F J D]), ([N J K M,N G Q T,P I J M,N G Q S,N F G L,N E J K,N E F J,N D G J],[k A A A,k A A B,k A A I,k A A K,k A A S,k A R O,k E F K,k E B E,k D R R,k J R G,k A A J,k J D K,k J O K,k J O Q,k J R R,k E G A,k E G B,k K B L,k K B R,k J Q R]),
  ([P F J K,N G Q T,P I J R,P D E J,N D L M,P L M O,N G Q S,P M R S,P J K M,N F G L],[k A A A,k A A I,k A A S,k K I I,k J D E,k J R I,k J D K,k J O M,k J O O,k E S F,k I O K,k J Q R,k E G F,k J S J]), ([P F G Q,N F G L,P D E K,P B D I,P D E F,N M O R,P I J R,P D E J,P L M O,P O R T,N D G I,P I J M,P B D F,P D F G],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k F J D,k F J E,k I I R,k A L E,k I A K,k B K A,k A A J,k B Q J,k F R L,k J O J,k K M A,k K M B,k A G G,k J R I,k J S G,k E G G,k E S D,k E S I,k I D D,k I D E,k F K T,k J O I,k J O L,k K M D,k E B L,k E B G,k K J L,k J R Q,k F K K,k J O G,k J O Q,k I O E,k J D L,k E G L,k K B B]),
  ([N F G I,P B D F,P B D I,P O R T,N M O R,P D E F,P I J R,P D E J,P L M O,P I J M,P D E K,P G I L],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k D L T,k D Q A,k B K A,k J R G,k B Q J,k B E Q,k A F F,k B O O,k B E O,k F J M,k E S B,k F J B,k I A K,k K M E,k K M A,k J F B,k A M F,k F K F,k F K I,k I A B,k E B E,k E B G,k K J L,k J R I,k J S E,k J R Q,k E G G,k E S D,k E S I,k K D E,k I D D,k F K K,k F K M,k F M M,k J T B,k D A T,k E G L,k F B T,k I O E,k J O I]), ([N G I M,P M R S,P O R T,N A B D,P A D F,P G I L,N L Q S,P F I M,P E K M],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k B S T,k B T D,k G E B,k F Q K,k I D D,k A Q E,k E D Q,k F J M,k I J S,k J J D,k B T K,k F E F,k G A L,k K D E,k E E B,k J R Q]),
  ([P J K M,P F G I,P L M O,N L Q T,P O R T,P G I L,N D F I],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K D G,k G E K,k K L T,k J R I,k B Q J,k F L S,k G E M,k B J G,k G B F,k G F O,k B S T,k B T B,k B T D,k B O R,k E G G,k E S D,k B J F,k B T O,k D B S,k F Q K,k I A J,k F R L,k E S I,k I B L,k I D T,k G E J,k K M G,k G T S,k E D L,k G E R,k G E S,k J S A,k B K T,k E E B,k E F M,k E F O,k E D R,k G F B,k J S Q,k J T K,k D A K,k K D I,k K D B,k J T O,k F B K,k J I M]), ([P B D F,P O R T,P G I L,P L M O,N L Q T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K D G,k K J J,k K L T,k B K A,k J R G,k B E Q,k B J G,k G B F,k G E B,k B S T,k B T B,k B T D,k B T E,k B O O,k B J F,k B T O,k F Q K,k F R L,k E S B,k A Q E,k E D G,k E D J,k K M F,k A M M,k F L S,k G E J,k G E M,k G E Q,k E A Q,k E D K,k F J I,k K M I,k E D T,k E F K,k E F L,k G A L,k G F B,k J R S,k J T S,k B T K,k D A K,k K D E,k F J M,k G F A,k J T G,k E G O,k I M R,k I O D,k J I Q,k G T S,k F B K]),
  ([N J K M,N A B D,P G I L,P D E F,N F J K],[k A A A,k A A D,k A A K,k A A M,k A A R,k A A S,k E B E,k B S T,k G E B,k I A K,k F Q K,k F J M,k A Q E,k B T K,k E D T,k G A L]), ([P D G I,P G J M,N F J K,N M O R,P M O Q,N A B D,P E F G,P I M O,P G I L],[k A A K,k A A R,k G A E,k B S T,k F J M,k F Q K,k B T K,k G K D,k G A R,k D D T,k E K M,k I S D]),
  ([P Q S T,N F J K,P D F K,P D E F,N M O R,N A B D,P E F G,P G I L,P D I Q],[k A A A,k A A D,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k A I O,k K J L,k A I G,k F O D,k K M K,k B Q J,k G B F,k G E B,k F Q K,k E G R,k J R I,k B T O,k A Q E,k B O R,k E G G,k E L G,k E S D,k F K M,k E S I,k F K K,k J T E,k I E Q,k E E G,k E B S,k K M L,k I K R,k A G D,k I A K,k I D D,k F K A,k E B G,k J O I,k J T B,k I O F,k E B T]), ([P O R T,P L M O,P G I L,N L Q T],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K D G,k K J J,k K L T,k K M J,k B K A,k B Q J,k B J G,k G B F,k A A T,k B T D,k B T G,k B T I,k B T J,k B J K,k B T O,k F S B,k F T G,k D T O,k K J L,k K M K,k J R I,k E G G,k E L G,k E S D,k I D T,k F K K,k A M F,k F K F,k I E Q,k K M M,k B T T,k E R K,k K D E,k E K J,k J R Q,k F L I,k E B G]),
  ([P D F G,P I J M,N J K M,N E J K,N E F J,N D G J,P B D F,P G L Q,P F G Q,P A D F],[k F J B,k F J D,k F J E,k K M B]), ([N A B D,N O R T,P G I L,P D E F,P L M O],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B S T,k B T B,k B T D,k A A J,k E G J,k E L J,k E Q T,k B E Q,k G B F,k G E B,k G F O,k F Q K,k F R L,k I G F,k F Q I,k B E O,k B T O,k A Q E,k E D G,k F K F,k K B T,k E S E,k J R I,k E D T,k E F L,k K M K,k G A L,k A O S,k F T G,k J D S,k J F B,k B T K,k B T I,k F J M,k F J I,k I F R,k D B S,k K M Q,k D Q A,k G E J,k G E T,k D R K,k J T M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P B D F,N F G J,P A B D,N J K M,P L O R,P G I L,P F L Q,P F G Q],[k A A D,k A A K,k A A M,k A A R,k A A S,k E T B,k E S L,k A A J,k D Q A,k F G D,k G L M,k D J Q,k I F O,k I K G,k J J M,k E T F]), ([N F G J,P F J K,P D E F,P A B D,P L O R,P G I L,N J K M],[k A A D,k A A I,k A A M,k A A R,k A A S,k E I J,k A S L,k F M G,k J D S,k J F B,k J F T,k J L L,k F O Q,k K M S,k D D R,k A F M,k D G R,k D I D,k D J Q,k F S B,k I K M,k I G S,k D T O,k K I M,k F F G,k J D K]),
  ([P D F I,P K M T,N O R T,N E F I,P F I O,N D Q R],[k A A M,k A A O,k I O M,k E Q T,k J T M,k F S M,k E A M]), ([P F J K,N J K M,N O R T,P A B D,P G I L,P D E F],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B E A,k E R D,k A A J,k E Q F,k F M R,k G B F,k G E B,k G F O,k J D S,k J F T,k K M T,k F O Q,k G F B,k B F O,k D M S,k D R R,k E D T,k E M T,k B F M,k A G T,k A L D,k E T M,k A Q E,k G T O,k I J S,k D I S,k F F Q,k F A Q,k D E G,k I T F,k K O A,k D I D,k E T B,k E T F,k I F L,k J J M]),
  ([N J K M,P A B D,P G I L,N O R T,P D E F],[k A A A,k A A I,k A A M,k A A O,k A A R,k A A S,k K O B,k E L J,k F I L,k G B F,k B B M,k D Q Q,k E B E,k F Q I,k B B K,k G M B,k D K O,k D I F,k G Q T,k I G L,k F A B]), ([P L M O,P G I L,N L Q T],[k A A A,k A A D,k A A I,k A A K,k A A R,k K J J,k K M O,k B K A,k A A J,k B E Q,k K M R,k B E O,k K O D,k B J E,k J R I,k E S E,k G I B,k G J E,k K B T,k F I D,k G A B,k G E M,k D D D,k I A K,k D E M,k D Q A,k F E J,k E B K,k F G I,k K L R,k I D J,k J D E,k D I E]),
  ([P B D I,N O R T,P F J M,P D F J,N M Q S,P A B D,P I L M,P L M Q],[k A A A,k A A I,k A A K,k A A S,k F A A,k A A J,k B J G,k I G K,k E K S,k J T F,k K B E,k F A E,k I M D]), ([P D I L,P A B D,P D F J,P G I L,P I L M,N E F J],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k A M D,k B E I,k A A J,k B J G,k F T G,k J R L,k B E F,k B J K,k E B G,k G B O,k E B J,k J R Q,k E R S,k F T I,k G A A,k I K S,k D D D,k D I Q,k K I M,k F E I,k E T R,k I F S,k J O D,k E B O,k K A O]),
  ([P A B D,P D F J,P F J M,N E F J,P G I L,P I L M,P M O R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k B E I,k K O G,k A A J,k B J G,k J R L,k D J O,k I G K,k G G Q,k E B O,k E R S,k J T F,k G G K,k F A E,k K B E,k I M D]), ([N B D F,P I L M,P F J M,N E F J,P G I L,P M O R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k B E I,k G B F,k G E B,k G F O,k J R L,k D G F,k D I D,k G G Q,k E R S,k F R F,k F S O,k J A A,k J D S,k A O O,k D I E,k E B S,k K O I,k B T J,k B T O,k I G L,k F K E]),
  ([P J O R,P Q S T,P F J L,P L M Q,P D E F,P E F G,N L M O,P B D I,N L Q S],[k A A A,k A A I,k A A K,k A A S,k A F B,k A A J,k B J G,k J R F,k K B A,k J T F,k F L M,k F K M,k J A A,k I L E,k D G G,k J F D,k I L Q,k E F Q]), ([N D I Q,P E J L,P K R S,N L Q S,N E F J,P D E J,P D E F,P E F G],[k A A M,k A A S,k I L Q,k I L E,k K A R,k J F B,k E B G]),
  ([P F J K,P L O R,P D E F,P E F G,N F G L],[k A A K,k A A M,k A A S,k A A J,k J D K,k J F B,k J O Q,k F O L]), ([P F G Q,P G I L,P I L M,P B D F,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k B E I,k J R G,k G B F,k G E B,k J R L,k B E F,k B O O,k D G F,k G G Q,k E S B,k E R S,k F M J,k F R F,k G E L,k G R D,k E F E,k D E M,k D Q A,k D T O,k F G G,k E S L,k F J D,k F J E,k K O M,k B T D,k B T O,k J O D,k J O F,k D Q R,k F K E,k E S A,k I O B,k J Q L,k E G L,k J S S]),
  ([P G I L,N L Q T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k K J J,k K O E,k B J G,k G E B,k J R L,k B J T,k E R Q,k J R F,k B J K,k D G F,k B J L,k B E I,k B E F,k G G Q,k E R S,k F I B,k F M J,k F R F,k G A A,k G E L,k G G K,k E F E,k J A A,k I A K,k D E M,k D T O,k D G G,k E B J,k E B K,k F G G,k K O J,k K O M,k G R D,k K O O,k E B G,k D B T,k J E T,k J F D,k D E R,k D Q M,k E F Q,k A D D,k G K R,k F E Q,k B T D,k I G F,k A S E,k E G J,k E G L,k K D O,k J T B,k B R S,k F F D,k K O L]), ([N D I Q,N E F J,P D E F,P E F G,N L Q T,N L M O,P M O R,N G I Q,P D E K],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k I L E,k K O Q,k E L A,k I L R,k A M F,k B J G,k I M K,k J R L,k E I E,k A S E,k E G J,k I B A,k I B D,k B J K,k A J Q,k A M G,k F O G,k E G L,k E J B,k E B S,k E B J,k I E M,k J E L,k J O B,k E R S,k J F D,k J M S,k E F Q,k K D O,k K O L,k B R S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P D I L,P I L M,P B D I],[k A A A,k A A E,k A A M,k A A S,k A M D,k F K E,k J R L,k E R S,k F K L]), ([P M Q R,P F K O,P E F G,P A E F,N G I S],[k A A A,k A A G,k A A M,k A A S,k J O B,k J R L,k J E L,k F I S,k G Q K]),
  ([P I L M,P D E K,N G I Q,P E F G,P D E F,N L Q T,P B D I],[k A A A,k A A B,k A A E,k A A I,k A A M,k A A O,k A A S,k K I I,k K O Q,k K O S,k F K B,k B K A,k B J G,k J L J,k E I E,k D D I,k I B A,k I G F,k I A L,k E L A,k E R Q,k B J K,k F O G,k E J B,k A S E,k D E K,k D L S,k E G J,k E I L,k I B D,k E I O,k E G L,k A D T,k A G K,k E B S,k J T B,k G K I,k K O T,k E R S,k F D D,k J L K,k J M S,k E K I,k K D O,k G R S,k F F D,k K O R]), ([N D I L,P D E K,N K M O,N L Q T,N I L M],[k A A I,k A A O,k D S L,k I D T,k I G F,k E G G,k E G J,k K D G]),
  ([N A B D,P E F G,N F J K,P D E F,N G I Q,N L Q T],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K O Q,k B T D,k A A J,k B Q J,k G B F,k J L J,k J R L,k E D O,k E M E,k B T O,k I A L,k A M L,k K Q A,k E I J,k E I L,k F O R,k E M B,k B J E,k J R I,k B O R,k E S D,k K Q B,k E S I,k A G G,k A M F,k F K F,k F K T,k K B T,k I F E,k E J T,k E S E,k E J G,k F K K,k K D E,k F K M,k J M B,k J T B,k J T E,k E G L,k E I S,k I M S,k J L B,k F J T,k E K M,k G K D,k I E O,k D D T]), ([N I Q S,P A B E,P E F J,N I L M,N M O R,N G I L,P D E G,N F G J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k D M O,k B L I,k A A J,k B J G,k B M F,k J L A,k J T F,k B M E,k E I J,k E I T,k B J E,k J S G,k F Q T,k E S I,k D L B,k J T E,k A G L,k E E G,k F B B,k J L B,k I S M,k E K M]),
  ([P A B E,P Q S T,P O R T,N F G J,P D E G,N L Q T,P D I Q,P E F J,N I L M],[k A A A,k A A I,k A A K,k A A M,k A A S,k B R S,k K O Q,k A A J,k B J G,k B M F,k J R F,k E D M,k J L A,k B J K,k B M E,k K B T,k E I O,k K Q E,k F F D,k G K K,k D L B,k F Q R,k F Q T,k K B A,k E I T]), ([P Q S T,P O R T,P L M R,N L Q T,P A B D,P D E F,N B E F,N F G J,P D E G,P D I Q,P E F J,N I L M],[k A A A,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k K O Q,k K Q F,k G E B,k J R F,k J L A,k B T T,k D A G,k E I J,k E I L,k F Q I,k J R I,k B D O,k K I S,k E L K,k A R L,k J T B,k F L R]),
  ([P O R T,P L M R,N F G J,N B E F,N L Q T,P D I L,N G I S,P D E G,P A B D,P D E F,P E F J,N I L M],[k A A A,k A A D,k A A I,k A A M,k A A R,k A A S,k K O Q,k I A K,k A M F,k F A B,k B J G,k B M F,k J R F,k E D M,k E M E,k J L A,k A J A,k K Q G,k A G B,k B J K,k B M E,k E I J,k K D E,k D I R,k E I O,k J R I,k F E R,k F R G,k G A O,k K I S,k K B F,k B T T,k E I T,k G K K,k F Q T,k D L B]), ([N I L M,P D I L,N F G J,N B E F,P A B D,N L Q T,N G I S,P D E G,P D E F,P E F J,N F I L],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K O Q,k E J M,k E J O,k A A J,k F A B,k G B F,k E D M,k J L A,k K Q I,k D J I,k E I J,k E L J,k J R I,k F Q I,k E S E,k B T T,k G B S,k G J E,k K B T,k E I R,k F E R,k I F F,k G K K,k D L B]),
  ([P A B E,N M Q S,N F G J,P D E G,N I M O,N G J K,P B E I,P E G I,N A D I],[k A A A,k A A K,k A A M,k A A S,k E I K,k G K K,k A A J,k B J G,k B M E,k D L B,k B J L,k F Q T,k E I R,k E I T,k F Q S,k K B E]), ([P D I L,P E F G,P D E F,N G I Q,N F I L,N F J K,N L Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A I G,k K O Q,k K Q D,k B J B,k D Q M,k E A R,k E J Q,k A A J,k G B F,k J L J,k J R L,k D M Q,k E D O,k E I E,k F A B,k A I I,k G I S,k I A L,k F O R,k F O G,k A F T,k G Q Q,k E I J,k E I L,k E I O,k D I R,k D K M,k J R I,k K Q J,k A M D,k B J S,k B K A,k G B O,k E J T,k E R S,k F E Q,k F R F,k G A M,k G B J,k D L G,k E K I,k K Q K,k F Q D,k B T T,k F Q I,k K J G,k B D O,k K D O,k E L K,k B R S,k K A R]),
  ([P I L M,P O R T,P E F G,P B D I,N L Q T,N F J O,P D E F,P B E F,P A B I,N G I Q,N F G M,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A S,k K O Q,k K Q A,k F D A,k B K A,k B J G,k E I E,k A I O,k G R F,k E J B,k E R Q,k B J K,k F L B,k D R D,k E I O,k J E L,k J O B,k E R S,k F D D,k J L K,k J M S,k E K I,k K D O,k G R S,k B R S,k E B O,k K O K]), ([N E F J,P O R T,N L Q T,P D F J,N D I Q,N F J O],[k A A A,k A A I,k A A S,k E B O,k B J G,k K B F,k B J K,k I M B,k E B J]),
  ([P O R T,P B E F,N D I L,N L Q T,P D F J,P A B D,P E F G,P D E F,N G I Q],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A S,k K I I,k K O Q,k A I G,k A I L,k I B A,k B J B,k I B I,k D D I,k D J O,k D S O,k D S R,k I G K,k F I L,k J L J,k J R L,k E I E,k E J F,k I A L,k A B F,k G I T,k B R G,k G M B,k F A D,k F L B,k F L D,k E I J,k E I O,k B R L,k I E M,k B J E,k J R I,k B G D,k I B E,k K Q M,k B O R,k D S L,k I D O,k I D S,k E S I,k K D G,k E D D,k E F S,k I G M,k J L B,k D I M,k E E G,k J T E,k F A E,k K Q O,k I B B,k I L F,k E K K,k J G L,k J M M,k J Q F,k K D E]), ([N F J L,P M O R,N G I S,P G J L,N J L M,N L Q R],[k A A K,k E K I,k E K K,k A A J,k J M M,k K B T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N O R T,N F G L,N G I S,P A B D,P D F J,N D I L,P D E F,P G J L,N L Q R,N G I Q,P I J M,N F G M,N K M O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A T O,k E J E,k E S E,k D J O,k I G K,k A A J,k E L J,k B J G,k A K G,k E K S,k G J E,k J E L,k A I E,k J T F,k J O B,k F A E,k E R S,k I L M,k J L K,k K Q R,k I B B,k E B K,k I E B,k B K A,k K O F,k E E L,k J M S]), ([P E F G,N F I Q,N L Q T,P D E F,N G I Q,N F J K],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k A I G,k K Q D,k A A J,k B B A,k B J G,k G B F,k J L J,k J R L,k E I E,k A I F,k B A S,k K Q L,k B J K,k I A L,k F O G,k E S K,k B A R,k D J O,k I B A,k I G A,k E I J,k E I O,k D I E,k F A D,k E J F,k B J E,k J R I,k I E M,k J M T,k K Q S,k K Q Q,k D K R,k D K T,k J G J,k J J Q,k F A E,k I L I]),
  ([N F G Q,P D E F,N L Q T],[k A A I,k A A M,k A A S,k K O Q,k J F B,k B E L,k E I E,k B E K,k A S T,k A T B,k K Q T,k E A B,k E A J,k B A D,k B I F,k J J O]), ([N L M O,N J L Q,N E J K,N F J O,N L Q T,N E F G,P O R T,P E F J,P D I L,P L M Q],[k A A A,k A A E,k A A M,k A A S,k K I I,k K B F,k E R Q,k G B F,k J R F,k F E Q,k F K E,k G B J,k G L J,k G Q T,k K D O,k D D O,k B T R,k B R S,k J G G,k G L I,k E Q I,k D L K,k K A R]),
  ([N B E F,P D I L,N K L Q,N E J K,N G J K,N M O R,N F J O,N J O R,N F I L,N I L M,N E F G],[k A A A,k A A I,k A A M,k A A R,k A A S,k K I I,k B T R,k D K I,k D K J,k G B F,k J D G,k J G I,k E Q A,k E Q R,k J R I,k D L J,k E F K,k G L I,k K B M,k F E R]), ([P F G M,P J M O,P E F J,N A B D,N E F G,N F I L,N I L M,N M O R,N E J K,N L Q S,N J L Q,N F J O,N J O R],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A M Q,k E K L,k K A S,k J G I,k E J S,k J D R,k B S S,k B S T,k B T D,k B Q J,k B M F,k G B F,k A Q F,k E Q R,k E Q O,k I B B,k E Q L,k B L O,k B T O,k F Q K,k K A T,k B R I,k K B M,k F K J,k E F K,k G I G,k E Q A,k J D G,k D D O,k E A A,k G K S,k J L S,k F K S,k E G L,k I O J]),
  ([P E F J,N E F G,N G I Q,P O R T,N L Q T,P D E F,P F J L],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k A O A,k K O Q,k A I M,k F Q B,k F Q D,k F Q E,k I B B,k B M F,k G B F,k G E B,k J L J,k F R L,k K A L,k K B F,k E R L,k A M F,k B L O,k B M E,k A O K,k F Q F,k F O Q,k K R B,k B K A,k K D G,k J D F,k K R D,k E O I,k G Q T,k F A B,k F K F,k F K I,k B T E,k E R K,k K R E,k F K M,k D D Q,k E A E,k G K S,k J M B,k F K O,k E G O,k E S I,k I O I,k J L M,k J T B,k D T T,k E Q I,k J G B]), ([N F J O,P Q S T,P G J L,N F G M,N M O R,P F G J,N L Q T,P O R T,N E F J,P F K O],[k A A A,k A A I,k A A K,k A A M,k A A S,k K O Q,k E B O,k B B O,k A A J,k B J G,k G F B,k D R O,k K B F,k E B E,k J T F,k F S D,k J F G,k J R I,k D B R,k B B I,k F G R,k E G G,k B B G,k I B J,k F E F,k B T D,k I J T,k G K O,k D I R]),
  ([P J O R,P Q S T,N M O R,P G J L,N F G M,P F G J,P D E G,N L Q T,P O R T,P F J O],[k A A A,k A A I,k A A K,k A A M,k A A S,k A T R,k K O Q,k K B F,k F T Q,k A A J,k B J G,k G F B,k D R O,k F Q R,k F S D,k J F G,k D D A,k J J I,k J T F,k E D T,k F E F,k F G R,k J R I,k I J T,k E G G,k D I R,k I B J,k G K O,k B T D]), ([P J L Q,P Q S T,P D G I,N G J K,N G I Q,P G M R,N F G M,N M O R,N J O R,P G J L,P F G J,P D E G],[k A A A,k A A I,k A A K,k A A O,k K I I,k F S D,k J F G,k F Q R,k D I A,k E D T,k J R I,k B O R,k E G G,k E S I,k I B J,k J M B,k B T D,k F G R,k J K K,k G K O,k E T G,k D I R,k I J T]),
  ([N J K M,N F J M,P D E G,N G J K,N E F J],[k A A A,k A A I,k A A M,k A A R,k A A S,k E D T,k E B E,k G F O,k F T G,k J D S,k I A J,k D D A,k F D T]), ([P E G J,P B D F,P A B D,P D E G,P G J L],[k A A A,k A A M,k A A R,k A A S,k I B E,k G F O,k F A B,k I A J,k A F K]),
  ([P B D F,P A B D,P D G I,N G J K,P L Q S,P F G J,P J O S,N J O R,P D E G,P G J L],[k A A I,k A A M,k A A R,k A A S,k K R L,k B M F,k E E I,k B M E,k J D M,k J I R,k F G M,k E T F,k G K O,k I K B,k D I R]), ([P A B D,P L Q S,P B E F,N J O R,N E G M,P F G J,P F J O,N F G K,N F J K,P D G I,N G J K,P J O S,P G J L],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D G E,k E J A,k B M F,k G B F,k G F O,k K R M,k F R B,k B M E,k D G S,k D I D,k F S F,k I B G,k F S Q,k E E I,k F A B,k F E R,k E A R,k G R A,k G K J,k D A E]),
  ([P L Q S,N J O R,N L Q T,N K M O,P B E F,N I L M,N E G M,P F G J,P F J O,N F G K,N F J K,P G J L,P J M S],[k A A A,k A A K,k A A M,k A A R,k A A S,k B R S,k K O Q,k A T K,k G B F,k G I K,k D R M,k B S L,k E S F,k B M T,k K R O,k B T D,k B T O,k K Q B,k F K F]), ([N J O R,P G M R,N G I Q,N F G M,N M O R,P G J L,P F G J,P O R T,N L Q T,P B E F,N I L M,N E G M,N E F J],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k A T R,k K O Q,k E B O,k D G E,k G F B,k E B L,k E B M,k D R M,k E M E,k B B Q,k K R K,k B B L,k J R I,k B D J,k B O R,k B A B,k E S I,k K R Q,k K A T,k K D E,k K R J])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N F G M,N E F J,N L Q T,P O R T,P G J L,N G I Q,N G I S,N E F G],[k A A A,k A A I,k A A K,k A A M,k A A S,k K O Q,k A O I,k D K J,k E A D,k E A E,k A A J,k J L J,k B E L,k E M E,k A O G,k J O A,k D T Q,k B E T,k D G E,k E D D,k A T R,k B J S,k K R K,k K R R,k J R I,k K B F,k B D I,k G F E,k K D E,k K R G,k K R I]), ([P J O R,P Q S T,P F G J,N L Q T,P G J L,P D E F,P F J O,P O R T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k K B F,k A A J,k B J G,k G F B,k G F O,k J R L,k D M Q,k D R O,k J F G,k J J I,k J T F,k F Q J,k F G R,k F M F,k F T E,k J A R,k D E R,k D A O,k D B S,k E D T,k F B K,k F E F,k J R I,k I J T,k I K G,k D I R,k A F T,k G K O,k G T S,k B T D,k B T Q,k K Q B,k G T T,k B A Q,k B K A,k G G A,k D T B,k E R S,k G F D]),
  ([N A B D,P I L M,P G J L,P Q S T,N L Q S,P F G J,N J O R,N G J K,N G I Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k B J S,k B K A,k B S T,k B T B,k B T D,k G B F,k J R L,k B T O,k K O S,k D D I,k I B E,k I G F,k E E B,k E E I,k A S E,k J E B,k E G L,k G G A,k J T B,k K A R,k E R S,k F F D,k G F D,k I L Q,k E F Q]), ([P G J O,N D I L,P D G I,P A B D,N G J K,P I L M,P F G J],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A S,k B J S,k I G O,k J D M,k J R L,k J E B,k D I R,k G G A,k G K O,k E R S,k F G L]),
  ([P J L Q,P K R S,N D J K,P Q S T,P A B I,P A B D,P D J L,P G J L,P B G J],[k A A A,k F A J,k I A I,k D J R,k F D J,k J T B]), ([N D I L,P I L M,P A B D,N E F J,N L Q S,P Q S T,P G J L,N J O R,P D G I,N G J K,P F G J],[k A A A,k A A I,k A A K,k A A M,k A A S,k K I I,k E B O,k K S B,k D D I,k D J O,k G F O,k I G S,k J R L,k B G O,k D O B,k D S E,k E E I,k A B F,k A F D,k F A D,k B G M,k A L S,k I B E,k I E S,k I F D,k A L R,k D G D,k K A L,k I T S,k F D D,k B G S,k G T A,k E Q I,k K S D,k K A R,k D J R,k D M J,k G L O,k J D S,k F G L]),
  ([N J K R,P L M Q,P L O R,P Q S T,P D F Q,P I L M,N A D J,N B D I,N E F K],[k A A A,k A A I,k A A K,k A A M,k A A S,k D D L,k K J M,k B K A,k A A J,k G F O,k J D S,k J E E,k F S O,k D B S,k F E E,k F E F,k I F O,k J J M]), ([P F J K,P D E G,P L O R,N J O R,P L M Q,P Q S T,P D F Q,P D G J,P I L M],[k A A A,k A A I,k A A K,k A A M,k A A S,k B K A,k A A J,k G F O,k J D S,k J E E,k F S O,k D B S,k I A J,k F E E,k F E F,k E E I,k J J M,k I F K]),
  ([P F I L,P D E G,P L O R,N J O R,P L M Q,P Q S T,P D F Q,P D G J,P I L M],[k A A A,k A A K,k A A M,k A A S,k B A Q,k F S O,k A A J,k G F O,k B A M,k D B S,k I A J,k F E E,k F E F,k E E I,k J J M,k I F K]), ([N E G K,N B D I,N J O R,N A D I,P F G J,P L O R,P L M Q,P Q S T,P D F Q,P D G J,P I L M,N E F J],[k A A A,k A A I,k A A K,k A A M,k A A S,k D G D,k G B F,k K S G,k K S I,k D K M,k E A R,k J D M,k G K J,k E E I,k D A E,k G R A]),
  ([P I L M,P Q S T,P G J L,N L Q S,N J O R,P F G J,P L O R,N E F J,N E F K,N G J K,P B G I,P D G I,N G I Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k K S A,k F I L,k G E B,k J R L,k K S E,k D G F,k A M D,k F A A,k G B O,k A F T,k E R S,k D I R,k F E Q,k F R F,k I K E,k A D L,k D E I,k J A A,k K S J,k K S F,k A Q M,k I T S,k B I A,k E Q I,k J T B,k K A R,k F G A,k J B E]), ([N F I L,P E G J,P G J L,N L Q S,N E F J,N M O R,N I L M,P F G J,P F G M],[k A A A,k A A I,k A A S,k K I I,k D E Q,k J D F,k E J Q,k J D R,k J D S,k E O I,k B I L,k E Q M,k D D T,k E B E,k J D T,k E Q R,k K D E,k A D R,k B J E,k E B L,k J T E,k K A T,k F G A,k J B E]),
  ([N F J K,N J L Q,N E F J,P E G J,N E F I,N L Q S,N M O R,P I M O,P D F I,N L Q R,N A D F],[k A A A,k A A I,k A A M,k A A O,k K I I,k E B E,k D B T,k B Q J,k J R I,k K A M,k E S D,k E S I,k F T A,k K A T,k I R O,k E B L,k E O I,k F T M]), ([N E G K,P E G J,N L Q S,N M O R,N G I L,N J O R,N E F J,N E F I,P I M O,N L Q R,P L M O,P F I L,P G J L],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A Q L,k A M S,k E M E,k E M F,k D G D,k A A J,k B Q J,k B B A,k G F O,k D G G,k F Q R,k I A S,k B R F,k B A T,k D K K,k E A K,k I A J,k E R K,k F T S,k F D T,k F J I,k F S S,k F T E,k B D Q,k K S M,k A T F,k F T G,k G L F,k G Q R,k D E G,k D A E,k J E G,k J L M,k F B A,k G L E,k E S D,k E S I,k I R T,k J T E,k E O I,k D L Q,k F R R]),
  ([P D E G,N J L Q,N E F I,P I M O,N M O R,N L Q S,N D F J,P E G K,P E G J,P F I L],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k E O F,k I A M,k A J F,k A Q F,k A A J,k F R B,k B Q J,k B J G,k G F O,k K A Q,k I A S,k F R L,k F Q K,k B I A,k B J F,k I A J,k E Q G,k E M E,k E M G,k E Q I,k F D T,k F J I,k F S M,k F T S,k B R I,k K A R,k G Q R,k E A M,k F S T,k D L K,k G L E,k D A F,k J B T,k E Q R,k J S R,k E F K,k J E I,k E Q A,k E S D,k I R Q,k F T A]), ([N K M O,P D F I,N E F I,P I M O,P E G K,N M O R],[k A A M,k E Q A,k K B K,k I R Q,k E S D,k F T A])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D F I,P A B D,P Q S T,P E G M,N E F I,N M O R,N K L Q,N L Q S,P I M O,P E G K,N G I L,P F I L],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k K I I,k K S R,k A K O,k F S L,k E M E,k E M F,k A A J,k B B A,k J L A,k J R I,k D K K,k B R F,k F T S,k B A T,k E M S,k F S S,k K B M,k B E R,k E Q R,k E M R,k B I L,k J B J,k I T G,k I R D,k G T J,k F A R]), ([P G M O,P A D F,P Q S T,P L O R,N E F L,P E G M],[k A A A,k A A B,k A A I,k A A K,k A A R,k I T G,k I R J,k I T T,k A A J,k D G F,k J J M,k I J M,k F E F]),
  ([N J L Q,N D F J,N I L M,P E G K,N M O R,N L Q S,P I M O,P F O Q,N E F I,N G I L,P F I L,P Q S T,P E G J],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k E M D,k K S Q,k E M E,k B Q J,k B B A,k B M F,k G D O,k G E B,k G F O,k B S T,k D G E,k B A T,k B L O,k D G F,k K S S,k D B S,k D I D,k E T B,k E T E,k I I A,k A R E,k D G M,k A I S,k K S T,k B I L,k E Q L,k E Q R,k K B M,k E M S,k G I G,k E Q A,k I S A,k I S R,k J J L,k I J M,k E T F]), ([P B D F,N B D J,N M O R,P E G K,N I L M,N F L O,P I M O,P A B D,P F L Q,P F O Q],[k A A A,k A A I,k A A K,k A A S,k E R A,k E T B,k A E R,k B D Q,k I F O,k I F I,k D J Q,k A Q B,k J R I,k D G O,k E Q A,k A I S,k I S A]),
  ([P J L Q,N E F I,P Q S T,P G J L,N G J K,P E G K,N M O R,N I L M,P F L Q,P F O Q,P L O R,N G I Q,P E G J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k B G F,k A Q R,k F L K,k F Q R,k J A R,k J B E,k B D T,k D F O,k A A J,k B E Q,k G E B,k G F O,k J A J,k A E S,k B S T,k D G E,k E L T,k F Q J,k G D S,k B E J,k D G F,k J J F,k J J M,k D J D,k E M J,k F R K,k B F E,k A L R,k E M R,k F A J,k K T B,k D I D,k F S M,k K S R,k E A M,k J R I,k D M S,k E M S,k G T Q,k J T G,k F A R,k E Q R,k I R D,k J B J]), ([P E G J,N L Q S,N E F J,N M O R,N L Q R,P F J O,P F O Q,N G I L,P Q S T,P G J L,N G I Q,N J O R,P D E F,P F G J,P F G M],[k A A A,k A A E,k A A I,k A A M,k A A R,k A A S,k E R Q,k E M E,k B M F,k G B F,k G D O,k J R L,k B K A,k B M E,k B F B,k K S L,k E M J,k B B A,k F O Q,k B A T,k K S O,k K T D,k K T A,k A K J,k F E D,k F T G,k K S M]),
  ([P D F I,P E J M,P M R S,P F I L,P Q S T,P D I L,N E J K,N E F I,N D F G,P B E G,P I M O,P M O Q],[k A A R,k F T A,k F D T,k F J I,k E A T,k G K F,k B T G,k D A I,k F A B,k G S I,k G R T,k G T M,k I R I,k F A R]), ([P A B D,P A D F,P Q S T,N M O R,P L O R,P L M R,P D J M,P M R S,P I M O,P M O Q,P D E L,P E J M,P B E J,P B D F,P F L Q,P D I L],[k A A R,k E T B,k F A B,k A I S,k G R T,k K K Q,k I K F,k E T F]),
  ([N J L Q,P Q S T,P I M O,N M O R,P F L Q,P F I L,N E F I,N D F G,N I L M,N G I L,N E G J,N L Q S],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k E D M,k E M D,k D T F,k B R K,k E M E,k B Q J,k G B F,k G F O,k J L A,k A Q Q,k D L B,k D Q D,k E D T,k E E B,k A Q O,k J R I,k K A M,k K A R,k D G G,k E S D,k E S I,k E G L,k A J S,k K A T,k A S E,k E E G,k G F I,k D T G,k E F S,k I D S,k K T F,k D B S,k D I D,k I B K,k F G Q,k G K Q,k D A I,k K T G,k B T D,k B T O,k I J R,k F K K,k F E F,k I O E,k J J D]), ([N A B D,N D F I,P J K R,P I M O,P Q S T,P E K M,N I L M,N L Q T,N K M O],[k A A A,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k B T D,k B O R,k B Q J,k G B F,k G F O,k I B L,k I D T,k E S I,k E S D,k B T O,k A M F,k F M E,k F K K,k G T S,k F K M,k D A O,k J T B,k F B K,k E G L,k J J D,k I O E]),
  ([P D G J,P A D F,P Q S T,P L O R,P G J O,N D F L,P G J L,P J L Q],[k A A K,k I F K,k I J T,k A A J,k F E F,k J J M]), ([P B D F,N M O R,P F G J,P I J M,P G J L,P J L Q,N G L M,P D E J,P Q S T,P G L Q,P G J O,P J K R,P I M O,N I L M,N L Q T,N K M O],[k A A A,k A A I,k A A M,k A A R,k A A S,k K I I,k J F G,k J F R,k K O Q,k B Q A,k E G G,k J D M,k J R Q,k K B K,k G F B,k G F O,k D R M,k E S I,k F J I,k E S D,k D B S,k K T J,k E T B,k K T K,k D D E,k D I R,k A B D,k E T O,k G K O,k F B Q,k I D G,k F G R,k E F S,k J T E,k G F I,k D O A]),
  ([N L Q S,P F J O,P G J L,N L Q T,P D E F,N J Q R,N E F J,P F G J,N G I Q,P F G M,P O R T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K O Q,k A M T,k B R K,k A A J,k B Q J,k B B Q,k B M F,k G F B,k G F O,k J R L,k D M Q,k D R O,k E M E,k B D L,k F Q I,k B M E,k B F B,k K D E,k B D K,k K R T,k K S K,k B E G,k E M B,k K B T,k E M J,k K T E,k A Q Q,k D E F,k D L B,k E D T,k E E B,k E E I,k E E J,k A Q O,k A D Q,k B J E,k J R I,k F L T,k F S F,k J D M,k J F J,k J F S,k D G G,k B O R,k E S D,k F F K,k E S I,k K T I,k B G E,k K T L,k A F G,k D I D,k D I R,k F T E,k I G O,k J T E,k K T F,k E E G,k E F S,k G A R]), ([N I L M,N K M O,N L Q T,P O R T,N E I L,P E G K],[k E F B,k I S R,k K D G,k E Q A]),
  ([N B D F,P L Q S,N G I M,N L Q T,P O R T,P F J O,P G J L,P F G J,N J O R,N E F J,P D E F],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k B R S,k G B F,k G E B,k G F O,k G I J,k J R L,k D G F,k D I D,k E S J,k F R G,k F S Q,k E A R,k J D M,k J D S,k F O R,k E E I,k D I E,k D K M,k E B E,k J D J,k I G K,k G I G,k K A L,k F E R,k F K F,k G K J,k G R A,k D A E,k K T O,k B J S,k G B J,k E J T,k K D O]), ([P D F I,P M Q S,P B D F,P I L M,P G J L,N J O R,P F G J,P L Q S],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k A F K,k F J G,k B K A,k J R L,k F K F,k J D M,k F J J,k E E I,k J D J,k I B E,k K A L,k B S T,k F I M,k E S S,k G M T,k J I I,k D R E])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P I L M,P B D F,P G J L,N J O R,P F G J,P L Q S,P O R T,N Q S T,N G I M],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A S,k B J S,k J R L,k E M J,k K D O,k K T R,k D Q M,k D Q O,k G F Q,k G G A,k E R S]), ([N D E G,N D J K,N A F I,N L Q T,P O R T,N E I L,N I L M],[k A A A,k A A I,k A A K,k A A M,k A A S,k B S T,k D G D,k G F O,k K T O,k G L O,k J R I,k D J Q]),
  ([N D I L,N A F I,N L Q T,P L Q S,P F G J,P B D F,N J O R,P G J L,N I L M,P O R T],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k B R O,k B R S,k D D G,k D J M,k D S R,k G F B,k G F O,k G I J,k I G S,k D R M,k A D E,k A F B,k B R I,k E S J,k F L O,k J A A,k K T T,k D G G,k I A J,k I G E,k E D T,k E G E,k G I G,k K R M,k K Q B,k B T D]), ([N D F I,N J O R,P G J L,N L Q T,P O R T,N I L M,P B D F,P L Q S,P F G J],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k D Q L,k B R S,k B M F,k G B F,k G E B,k G F B,k G I K,k D R M,k F G M,k J I T,k B M E,k D G F,k B S L,k L A A,k F R G,k F K F,k J A A,k B T O,k D G G,k E T F,k I J Q,k I K G,k E G E,k K T T,k K R M]),
  ([P F J O,N E F J,P O R T,P G J L,N L Q T,P F G J,P D E F,N G I S,N G I Q,P F G M],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k K O Q,k B M F,k G E B,k G I J,k G I K,k J R L,k E M E,k B M E,k D G F,k B S K,k B F B,k K D F,k B R M,k G F G,k B M O,k K T M,k B R S,k F R G,k G F E,k E S J,k K B F,k K T Q,k F J L,k K T S,k L A B,k A F K,k F J I,k F K F,k J D M,k J D S,k E E I,k D Q Q,k I B E,k G I G,k D G D,k K T O]), ([N E F G,P G J L,N L Q T,P O R T,P D E F,N G I S,N G I Q,P F J L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k K R F,k A A J,k B J G,k G F O,k J L J,k J R L,k D M Q,k D R O,k E M E,k K R S,k D T Q,k L A D,k B A K,k B B R,k D E A,k E B O,k E B E,k J T F,k K B F,k J R I,k G F E,k J F G,k K D E,k B B I,k F F L,k F G R,k F M F,k F T E,k B B G,k E A R,k D A O,k D B S,k I F G,k F B K,k F E F,k I J T,k D I R,k A F T,k G K O,k G T S,k B T D,k B T Q,k K Q B,k G T T,k B A Q,k B K A,k G G A,k D T B,k E R S,k G F D]),
  ([P G J L,N G I S,N G I Q,N L Q T,P F G L,P O R T,P D E F],[k A A B,k A A I,k A A M,k A A R,k A A S,k K O Q,k A T M,k B F J,k J L J,k E D O,k L A E,k A M L,k F O J,k I B A,k F O Q,k A T J,k K Q L]), ([P D I L,P J L M,P L O R,P I L M,N E F G,P O R T,P M O R,P E G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k A M D,k K O S,k G B I,k B J B,k G B F,k G E B,k G F O,k J R L,k A M B,k E L A,k A M A,k G I T,k B T O,k G R A,k D G F,k G B O,k E R S,k F A M,k F E Q,k F F E,k F R F,k G B J,k I K E,k A B T,k J A A,k K D O,k D B J,k F R M,k D L M,k G L I,k B T R,k D A E,k G Q T,k G R O,k I T S,k E B J,k K S F,k B I A,k J F O,k E Q I,k J T B,k F T E,k J K K,k D I D,k E T G]),
  ([N D F I,P A D I,P J L M,N D J K,P O R T,P M O R,P I L M,N E I L,P E G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k B J B,k A Q F,k B J S,k D O T,k D Q M,k E F E,k G F O,k J R L,k D Q O,k A I K,k G I T,k I A J,k G G A,k A M L,k B S T,k D G D,k E R S,k L A G,k I T S,k F G L,k D J O,k B I A,k G L O,k E Q I,k D J R,k D J T,k J T B,k I M L,k F A E]), ([P L M Q,N D I Q,P D E F,N L M O,N L Q S,P K R S,N F L O,N D F K,P A B D,P J L M,N F I Q],[k A A A,k A A I,k A A M,k A A S,k J F O,k B J G,k F I L,k B J K,k D Q T,k G M B,k D I I,k D I K,k J G Q,k I M E,k I L I,k E D A]),
  ([P I Q S,P K R S,P J L M,P D E F,P I L M,N L Q S,P A B D,N F L O,N D F K,P Q S T,P B D I,P D F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k B L K,k F A E,k F T E,k B J B,k B K A,k D R D,k B J G,k J R L,k B L J,k I M A,k J F M,k B J J,k D T J,k L A J,k B J K,k A M G,k E A R,k E R S,k F Q A,k F I S,k G J G,k J I K,k A E L,k J E S,k G O D,k I E O,k D K F,k E B J,k I I Q,k I F B,k G Q G,k D I E]), ([N J K R,P A B D,N D F K,N F J K],[k A A A,k A A M,k A A S,k B B T,k D Q R,k F I L,k B B S,k G M B,k D I I]),
  ([P K R S,N L Q S,P D E F,P I L M,P J L M,P A B D,N F L O,N D F K,P Q S T,P B D I,P D F I],[k A A A,k A A I,k A A M,k A A S,k L A K,k J R L,k J T B,k F A D,k L A L,k I F A,k J D S]), ([N B D F,P A B D,P O R T,N G I Q,N E F G,N D I L,P F G L,P D E F,P I L M,P J L M,N L Q T,P D F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k A I I,k B J B,k B K A,k D D I,k D J O,k D S O,k I G J,k A A J,k F I L,k J R L,k B J J,k E L A,k E R Q,k A B F,k G I T,k B A R,k F A D,k I B D,k K G T,k I E S,k I F A,k E B S,k J D S,k D I E,k I F B,k E B J,k I E O,k J E S,k G J G,k E R S,k G I O,k K D O,k B R S,k L A M,k E Q I,k B I A,k I T S,k J D O,k D G S,k D K I,k F S J,k I G I,k G M E,k E E L,k E A G,k D A E,k J M D,k J M L,k F D J,k I A F]),
  ([P A B D,P I L M,P D E F,P J L M,P D F I,P O R T,P J L Q,N G I Q,N E F G,N D I L,P F G L,N L Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A S,k K I I,k L A O,k B J B,k B K A,k D J O,k D S O,k I G J,k F I L,k J R L,k E S R,k E S S,k E L A,k G I T,k B A R,k G M B,k E T A,k D Q T,k J F O,k J I E,k E R S,k K D E,k F I S,k J I K,k L A M,k G Q G,k D T M,k I I Q,k A M J]), ([P Q S T,P I J M,N F I Q,P F G L,P G K O,N L M O,P E G J,P D E G,P B D G,P G K R,P K R S,P A B I,P I Q S,P A D I,N L Q T],[k A A A,k A A E,k A A G,k A A M,k A A S,k A J F,k F D J,k B R S,k J R L,k A J E,k J M K,k A I D,k I A E,k G S S,k D S I,k J L I,k J F L,k G J G,k E R S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P I L M,N G J L,P F G L,N L Q T,N G I Q,P D E F,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k A T Q,k E O G,k K O Q,k B J B,k B K A,k B J G,k F M R,k G B F,k G E B,k J R L,k E M E,k B J J,k E L A,k E O D,k E O Q,k E R Q,k B J K,k I A L,k D G F,k D S A,k E E E,k L A G,k D D I,k I G D,k I G S,k K G T,k A R I,k D G O,k A J L,k L A I,k L A Q,k B S T,k B T D,k B T J,k I B F,k I G F,k F J G,k G R E,k E E K,k A S E,k D E K,k I G Q,k J D O,k E G L,k A E A,k B T L,k D B Q,k D Q F,k G L B,k J L T,k F E A,k L A R,k K D O,k F D I,k G I O,k G S S,k E R S,k J L I,k G J G]), ([N A B D,N F I L,N E F G,N I L M,N L Q T,P G K L,P L Q S],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K O Q,k B S T,k B T D,k G B F,k B T O,k F K F,k I B F,k K Q B,k E E K,k J L D,k J D O,k D T T]),
  ([P B D F,P D F I,P L Q S,P J L Q,P A B D],[k A A A,k A A I,k A A M,k A A S,k E S S,k B J G,k F I L,k J I E,k B J K,k G M B,k D Q T]), ([N D I L,N B D F,P O R T,N E F G,P F G L,N L Q T,N J L M,N F J L,N M O R,N F I Q,P M O Q,P A B D,P I Q S,P D E F,P F K L],[k A A I,k A A R,k E K I,k K G T,k D J O,k B B A,k B K A,k D I F,k F A E,k J E A,k E Q A,k J D G,k D G S,k I G I,k I L S,k E A G,k J Q A]),
  ([P D F I,P L Q S,N E F G,P O R T,P F G L,N L Q T,P M O Q,P I Q S,P D E F,P J L Q,N I L M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A R,k A A S,k A I I,k B J B,k G I E,k F S Q,k G B F,k J R F,k F R G,k E L F,k E O T,k E A Q,k J D S,k G I M,k K D G,k J A A,k L A T,k F O S,k D G G,k L B A,k F R O,k D I E,k D L L,k F T J,k E B I,k L B B,k F A B,k F E R,k G Q T,k G L I,k B T R]), ([N Q S T,N I L M,N L Q T,P O R T,P E G J,N E F G,P F G L,P D E F,P J L Q,N G I Q],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k E M Q,k G E B,k G F O,k G I J,k E M E,k D G F,k E S J,k K D E,k F R G,k L B D,k D I D,k D Q L,k I A J,k F G M,k J I T,k B S T,k K T T,k E T F,k I K G]),
  ([P I Q S,N D E G,P A B D,N I L M,N L Q T,P O R T,P B D F,P Q S T,P F I Q],[k A A A,k A A K,k A A M,k A A R,k A A S,k F G R,k J K K,k G E B,k E T G,k D G F,k I K G,k I J M,k K T T]), ([P D J K,P A D F,P L O R,P Q S T,N D F L],[k A A K,k A A M,k A A S,k A A J,k I F O,k I K G,k J J M,k F E F]),
  ([N D F I,N F L O,N G J K,N M O R,P A B D,P B D F,N I L M,N I Q S,P I M O,P F L Q,P F O Q,P E G J],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A B B,k D Q L,k E R A,k E T B,k B D T,k A E R,k G F O,k F B G,k B D Q,k E L T,k I F I,k I A J,k A Q B,k D G D,k D G E,k D G O,k K T B,k A I S,k A B G,k G L O,k I S A,k I T G,k F D K,k F G K,k E Q A,k B I L,k D M E,k J R I,k E Q R,k D O K,k J T G]), ([N F I L,N I Q S,N D F J,P J M O],[k A A A,k A A G,k A A I,k A A S,k K I I,k B L I,k J D T,k J D S,k D R B,k D Q Q,k B J E,k J S G,k J T E,k E S I]),
  ([N I Q S,N D J K,N L Q T,P O R T,N I L M,P B D F,P A B D,P I M O,P F L Q,P F O Q,P E G J,P J M O],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k E T B,k B J T,k A A J,k F I L,k G D O,k G E B,k G F O,k E M E,k K D G,k G M B,k D G F,k L B J,k A K O,k I A J,k L B I,k F G T,k J J M,k A E I,k E T F,k K T T,k I J M]), ([P F I L,P B D F,P A B D,N I L M,N L Q T,P O R T,P E G J,P Q S T,P I Q S],[k A A A,k A A M,k A A R,k A A S,k E S Q,k B B A,k G F O,k L B F,k I A J]),
  ([P B D F,P A B D,P E G J,N I L M,N L Q T,P O R T,P Q S T,N E F G,P I M O,P J M O,P J L Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A B B,k K O Q,k B J B,k B L M,k B J T,k F I L,k G E B,k A B A,k E M E,k B M E,k J R J,k K D G,k G M B,k D G F,k D Q S,k B D B,k F B I,k B D A,k B D E,k E T B,k L B G,k L B K,k F R K,k L B L,k A R L,k J B E,k A K M,k B A S,k D Q L,k J D S,k J D T,k D R T,k D D G,k B A R,k E S T,k D M I,k G M D,k F F D,k J K D,k J R I,k B O R,k K T O,k E S I,k D G D,k I B O,k I L K,k E E M,k J M G,k I F M,k D J E]), ([N D I L,P D E G,P O R T,N E F G,P F G L,N B D F,P Q S T,P I Q S,N I L M,N L Q T],[k A A I,k A A K,k A A R,k D D G,k D J M,k D S L,k I D Q,k B R S,k A A J,k F F D,k A F L,k K D G,k I M A,k E E M,k J D R,k D I A,k I G I,k I L S,k E A G,k J M L]),
  ([N D I L,P I Q S,P O R T,N E F G,P F G L,N L Q T,N B D F,P A B D,P D E F,P J L Q,P Q S T,N I L M],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k K I I,k D D G,k D J M,k D S L,k I D O,k L B O,k B L M,k F F D,k A F D,k A F L,k K D G,k D G D,k D G E,k G I L,k I L O,k I M A,k E D D,k I T T,k K T O,k I G M,k B I L,k J E A,k D I M,k E Q R,k D I F,k J G O,k I G L,k I L G,k E B S]), ([N J K M,N A D I,N E F G,N B D I,N E J K,N F J K],[k A A A,k A A M,k A A S,k D L J,k E B E,k G B F,k G L I,k G Q T,k B T R])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I Q S,P A B D,N I L M,N L Q T,P O R T,P E G J,P Q S T,N E F G,P F G L,N B D F,P D E F,P J L Q],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k B R S,k L B Q,k A A J,k G B F,k G E B,k G F O,k J R F,k A M F,k F A B,k D G F,k D I D,k K B T,k F F D,k G R A,k F R K,k F T E,k A R L,k J B G,k B B A,k J F M,k E A Q,k L B R,k J R I,k E Q A,k K T O,k J D G,k D A E,k D K I,k G K J]), ([N E G K,N J M R,P J M O,P M O Q,N A D I,P D G J,N B E G],[k A A A,k A A K,k A A M,k A A S,k D A E,k D G D,k G B F,k A J D,k G L I,k F R R,k D L Q]),
  ([P J K M,N A D I,N I L M,P D E F,P I M O,P D F I,N M O R,P J M O,N E F G,P D G J,N B E G,N I Q S],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A R,k K I I,k B J E,k B L I,k J R I,k B Q J,k J S G,k E Q A,k E S D,k E S I,k F T A,k J T E,k L B T,k I R Q,k F O Q,k J D G,k A O E,k A O F]), ([N F I L,N A D I,N E F G,P D E F,N B D I,N J K M,N I Q S,P J M O],[k A A I,k A A M,k A A S,k L B J,k J D S,k A I L,k L B R,k F R L]),
  ([P E J K,P J M R,P I R S,P Q S T,P A B D,P D F I,N E F I,P F L Q,N A D E,N F L O],[k A A A,k A A B,k A A M,k A A S,k F S L,k F R L,k I T I,k D K K,k D B K,k G T J,k J B K,k F A R,k I R D]), ([N A D I,P A B D,P Q S T,P D F I,P I R S,N I Q S,P D E F,N E F G,P J M O,N G J K,N I L M,P I M O,N M O R,P D G J,P L O R,P E G J],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A D F,k A I I,k D D G,k B D T,k F S L,k A A J,k G B F,k G E B,k A B O,k A J K,k A K K,k F A B,k E L T,k F R T,k F T S,k G R A,k F S M,k J A F,k L D A,k E M S,k L D B,k B B A,k F O Q,k B A T,k A O K,k D K K,k E A M,k E B E,k J T G,k F T G,k E O K,k E Q R,k L D D,k B I L,k D L J,k G L E,k D A F,k I T G,k J B J,k G T J,k I R D,k F A R]),
  ([N E F I,N E K M,P A B D,P I R S,P Q S T,P E G J,N B D F,P B E J,N I Q S,P K M R,N J K M],[k A A A,k A A B,k A A I,k A A M,k A A R,k A A S,k K I I,k B L G,k E A R,k B J G,k F M R,k G E B,k G F O,k J S F,k B J F,k A G M,k A O K,k D I D,k E S B,k E B E,k F D T,k F S M,k F S S,k F T G,k E A M,k G L E,k G Q R,k J T G,k D A F,k E Q R,k J B J,k J B Q,k I R D,k G T L,k F A R]), ([N A B E,N B E G,N K O S,N M O R,P D F K,P D E F,N I L M,P A B D,N J K R,N E J K,P E F J,N B D F,N E F G],[k A A A,k A A I,k A A M,k A A R,k A A S,k K I I,k D A F,k B T R,k G B F,k J B T,k G Q T,k E Q R,k F A B,k I D O,k I G L,k E D D,k J G M,k I G M,k D I M]),
  ([N B E F,P K M R,P A D I,P L S T,P A B D,N J O R,N F J O,P D E F,N E F G,N F O R],[k A A D,k A A I,k A A M,k A A R,k A A S,k K I I,k D K J,k D K T,k E L S,k J G I,k I G A,k B J F,k E Q R,k F A B,k F E T,k F E O,k J S R,k D J K]), ([N J K M,N E J K,N B D F,N B D G,P F G O,P D E F,N I L M,P A B D,N M O R,N E F G,P A D I,N I Q S,P L O T,P J R S,P I R S,P Q S T,P E G J,N G J M,N G J K],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A R O,k D L J,k E F J,k E F K,k B F M,k F E M,k A A J,k B J G,k B M F,k F I L,k J T A,k A R M,k D T T,k J T F,k B M E,k L D F,k F O Q,k J D O,k J D S,k J E A,k B I A,k E Q G,k E B E,k D I F,k E Q I,k B R I,k F Q F,k F Q G,k J T B,k B D F,k L D I,k G M E,k G Q T,k L D G,k F A B,k A E T,k I G I,k I D Q,k D I A,k E E M,k J D R]),
  ([P B E G,P D F L,N B D F,P F G O,P A B D,P G K M,N B L M,P E G J],[k A A A,k A A I,k A A M,k A A O,k A A R,k A A S,k G S T,k G B F,k E E K,k G R A,k F A B,k A K L,k I G I,k J D O,k D G S]), ([N D I L,P D F L,N B D F,P F G O,N I L M,P G K M],[k A A I,k A K L,k I G I,k J D G,k D G S]),
  ([N F I L,N B D I,N E F G,N J M R,P G K O,P J M O],[k A A A,k A A I,k A A M,k A A S,k J D O,k J D T,k G B F,k D K I,k E B L,k G Q T]), ([N E J K,P A B D,N M O R,P D E F,P J L Q,N E F G,P I M O,N B D F,P F G O,N I L M,P E G J,N I Q S,P A D I,N B D G,P L O T,P J R S,P I R S,P Q S T,N G J M,N G J K],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A B F,k B L G,k E O I,k L D J,k D G G,k B Q J,k G F O,k B J E,k J R I,k J S G,k D I D,k E Q A,k E S D,k E S I,k F D G,k F F A,k F R R,k F T A,k J T E,k A I B,k B A O,k D L Q,k D I J,k L D K,k L D L,k F A B,k G S B,k D O D,k L D M,k B A J,k F D T,k F O Q,k F Q D,k I R Q,k E B L,k D A E,k F T M,k G L E]),
  ([P A B D,N G J L,P D E F,N G I Q,N L Q T,P O R T,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k E O G,k K O Q,k A T Q,k L A S,k B F K,k A A J,k B J G,k F I L,k G B F,k G E B,k G F O,k E M E,k E M G,k B E J,k E M B,k B J F,k B J K,k I A L,k D G F,k K D F,k B E G,k K D G,k D S A,k E E E,k B G A,k E M J,k G M D,k L B E,k E O I,k L B M,k D I D,k L B S,k F S M,k B L I,k J M A,k J M D,k B F E,k B G I,k E A G,k E M R,k E O O,k L D E,k A B S,k L D O,k A Q L,k F R L,k J A A,k J A T,k A I L,k A E D,k F D O,k F Q J,k D I E,k L B J,k F G B,k J J M,k J F T,k F O Q,k E A M,k K S R,k L D D,k J A G,k E O K,k E M S,k J T G]), ([P F I L,P J M O,P L O R,N A B D,P Q S T,P D F I,P D E F,P J L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A K O,k F S L,k A A J,k B O Q,k B B A,k F J I,k F O Q,k G B F,k A K L,k E S B,k F T E,k B T I,k A O L,k E A K,k B T O,k F S S,k F T G,k A G G,k E B E,k F L A,k J S E,k I I G,k E S I,k E B L,k J T E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N K M R,P J M R,N I Q S],[k A A A,k K I I,k B M B,k E S I,k B M D,k J T E,k B J E]), ([P M R S,P K M R,N D I K,N E F G,N I Q S,P D F G,N G I Q],[k J T G,k J M B,k I D M,k E A E]),
  ([P K M R,P D F G,N E F G,N I Q S,N A B D,N G I Q,N F I L,N I L R,P D E F,N G J O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A S,k K I I,k J S E,k B L I,k B T E,k B J G,k G B F,k J D S,k J L Q,k B J F,k B T O,k E B E,k D T T,k F K D,k J G B,k L D T,k E Q I,k E G O,k E Q R,k J T B,k J G D,k I O I,k D D Q,k F K O,k G K S]), ([P D F G,N I Q S,N A B D,N G I Q,P J M O,N E F G,N M O R,N G J K,N F I L,N I L R,P D E F,N G J O],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k K I I,k L E A,k E R Q,k J D T,k B T D,k B Q J,k E M S,k L D S,k B K A,k J R I,k E B L,k E Q A,k E S D,k J D G,k D D O,k E A A,k G K S,k J L T,k F K S,k E G L,k I O J]),
  ([N K M R,N I Q S,N G I Q,N E F G,P D E K,N I L M,N F I L,P J M O,P B D J,N M O R,N G J K],[k A A A,k A A I,k A A M,k A A O,k K I I,k L D S,k E M S,k B Q J,k J R I,k E Q A,k E S D,k J D G,k F K S,k E A A,k I O J,k J L T,k E G L]), ([P D I L,N E F G,N G I Q,N F I L,N M O R,N G J O,N I L M,P J M O,N G J K,P J L Q,N A B D,P D E F,P Q S T],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k E J R,k B S T,k B T D,k B T E,k A A J,k A M F,k B E Q,k G B F,k B R F,k B T O,k F K I,k F K M,k L B J,k L E B,k B T G,k A F O,k F K O,k L E D,k J L M,k J S E,k D Q E,k I E G,k J G B,k E E M,k E Q I,k J D R,k J T B,k D Q I,k I O I,k J M B,k E G O]),
  ([N G J L,P F G L,N L Q T,P D E F,P O R T,N G I Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k A T Q,k E O G,k K O Q,k L A S,k L D Q,k B F K,k B J G,k B M F,k F M R,k G B F,k G F O,k E M E,k B E J,k E M B,k B S T,k B T D,k B T E,k B J K,k I A L,k B E G,k K D G,k B G B,k E E E,k B G A,k I A J,k L B E,k E O I,k G I L,k L D R,k L E E,k I D Q,k I G G,k K Q B,k E E M,k A S J,k D E L,k J L D,k I G R,k J D R,k E G O,k A E B,k D T T,k B T M,k E A E,k G L B,k J D O,k J M B,k J M J,k D S G,k F D J,k I A D]), ([N D I L,P D F I,P F I S,N F J K,P F J O,P G J L,P E G J],[k A A I,k A A K,k I B E,k I G K,k B S T,k D I E,k E S S]),
  ([P Q S T,N I S T,N G I Q,P G Q S],[k B L J,k J O R]), ([N F I L,P G J L,P O R T,N L Q T,P F G J,N E F J,P D E F,N G I Q,P G Q S,P F I S],[k A A A,k A A I,k A A M,k A A R,k A A S,k D M F,k D Q M,k E A R,k E J Q,k J D M,k B J G,k J D S,k J R L,k F Q A,k B F B,k K A G,k L E I,k E B O,k E E I,k K D E,k L E G,k K T Q,k F K F,k A F I]),
  ([N Q S T,P G J L,P F G J,P O R T,N G I M,N L Q T,P F I L],[k A A A,k A A I,k A A M,k A A R,k A A S,k K O Q,k G F O,k E M E,k K D E,k F S Q,k G F E,k D I D,k K B F,k K T S,k L A B]), ([P F G L,N G I Q,N L Q T,P O R T,P D E F],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k L E F,k A A J,k B J G,k G E B,k G F O,k J L J,k J R L,k A S S,k D M Q,k D R O,k E D O,k E M E,k A T M,k L A F,k B J F,k D G F,k B F B,k A T E,k B F F,k B F G,k F O G,k F R E,k A T D,k B A G,k D T Q,k K R F,k L E J,k B B A,k F O Q,k L E K,k A O M,k B R S,k F M F,k F T E,k L E I,k D A O,k D I D,k F B O,k F Q O,k F B K,k D B A,k B S T,k I A A,k L B F,k K B A,k K S K]),
  ([N G I Q,P O R T,N L Q T,P D E F],[k A A I,k A A K,k A A S,k K I I,k K O Q,k L E L,k A A J,k B E L,k E I E,k A S Q,k B E K,k E A R,k J D S,k D Q G,k E A B,k F O F,k K Q D,k K Q L,k K Q T,k E M R,k E S K,k D J O,k I G A,k F O S,k D I E,k F A G,k J M D,k K Q Q,k I O L,k D K T,k B A F]), ([P A B D,P Q S T,N L Q T,P O R T,N D I L,N F I L,P D E F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A S,k K I I,k B R S,k K O Q,k K R A,k L E M,k B J B,k D Q M,k D S O,k E A R,k I G A,k A A J,k B J G,k I G S,k J D S,k D F F,k D R O,k E I E,k J L A,k A T A,k K D F,k F I I,k E T J,k F O E,k E S R,k F O T,k J T A,k J T D,k J T F,k D I R,k D I E,k I G O,k A I L,k I G K,k B G O,k F R L,k B D G,k E B O,k B G M,k B D F,k I B B,k E A G,k D K T,k I G I,k F A T,k D G S,k D I B,k J D O,k J G F,k E Q G,k E Q I,k K A E,k J T B,k J G K,k L A L,k E E S,k K G T,k I O G,k E L A,k A E T,k B K A,k K B T,k L D G]),
  ([N A B D,N D I L,N L Q T,P O R T,N F I L,N E F G,N I Q T,N E O R,N K O S],[k A A A,k A A E,k A A I,k A A K,k A A O,k A A S,k K I I,k K O Q,k E A R,k B S S,k B S T,k B T D,k B T E,k A A J,k B J G,k B E L,k J L A,k L E M,k I G F,k I G G,k B E K,k D T Q,k B E M,k A S D,k E G K,k J D B,k A S I,k E A B,k J D M,k E G L,k K A E,k E G O,k J I B,k J M E,k J M F,k E A A,k E A E,k J D O,k J D R,k E E K,k I B F,k E O Q,k B K A,k K B T,k I D Q,k E E M]), ([N D I L,N F I L,N L Q T,P O R T,P D E F],[k A A A,k A A I,k A A K,k A A M,k A A S,k K O Q,k K R A,k L E M,k B A S,k D Q M,k E A R,k I G A,k A A J,k B J G,k G I K,k E I E,k J L A,k A T A,k B A R,k F O E,k F D M,k F O S,k F O T,k A Q B,k D T Q,k J T A,k J T F,k D B L,k J D M,k A J L,k B G O,k J A A,k B G M,k D B J,k E A G,k I G E,k I G I,k A R T,k A R S,k L E Q,k E S R,k L E O,k D G S,k B S L,k J D O,k E Q G])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N Q S T,N I Q S,P O R T,N L Q T],[k A A I,k B R R,k K O Q,k E M E,k E M I,k K D E,k B K L]), ([N F G K,N B E G,P F I Q,P E F I,N E F G],[k A O F,k D K I,k A O E,k F A T,k D A E]),
  ([P A B D,N F I L,P O R T,P D E F,N L Q T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k K O Q,k K R A,k L E M,k L E R,k D Q M,k E A R,k E J S,k A A J,k B J G,k B M F,k F M R,k G B F,k J D S,k J R L,k E I E,k J L A,k A T A,k F A B,k B M E,k B F A,k F O E,k E S R,k F O S,k A G F,k D T Q,k D I E,k J T A,k J T F,k J T I,k J D M,k A I L,k E R S,k B G O,k E E I,k F R L,k B G M,k G R A,k D L E,k L E T,k J D O,k A Q T,k B G S,k E Q G,k E Q I,k B R I,k J T B,k B B T,k D E J,k D J R,k D L K,k E B G,k B D F,k A G M,k F Q F,k G Q T,k B T R,k D K J,k A B K,k F B B,k G L I,k J D R,k F D K,k F E Q,k L D I,k B I J,k K T O,k D O K,k G B R]), ([P E G M,P K M R,N I Q S,P D E G,N D I K,N J K R,N E J K],[k K I I,k I D L,k J B T,k J T G,k E Q R]),
  ([P F G K,N A B D,N E F G,N F I L,N M O R,N I Q S,N G J K,N I L R,N I L M],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k J G B,k J D G,k B D T,k J D O,k B S T,k B T B,k B T E,k G B F,k J D S,k J T A,k E Q I,k E Q A,k E L T,k F R L,k B T O,k J T B,k J R I,k F K D,k E B G,k E F K,k L F B,k E E M,k J D R,k D D Q,k E A E,k G K S,k J M I,k F K O,k E G O,k I O I]), ([N F I L,P O R T,N L Q T,P D E F],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K O Q,k K R A,k L E M,k L E R,k L F A,k E A R,k E J Q,k A A J,k B Q J,k G B F,k E I E,k J L A,k A T A,k B T D,k K D F,k B T O,k F O E,k F O S,k F K F,k F K I,k K O S,k D T Q,k E J M,k J D F,k J G A,k K B T,k E O I,k L F D,k J D T,k D D O,k D T T,k E A A,k J L D,k J L M,k B F S,k E S D,k L D S,k J T B,k E B L,k E G L,k G K S,k I O J,k F K S]),
  ([N A B D,N M O R,P F G J,P F J M,N F G K,P F I L,N K M O,N L Q T,N I L M,P E K M,P Q S T,P J K R,P I M O],[k A A A,k A A M,k A A R,k A A S,k A T F,k K T J,k K B K,k G B F,k F D T,k E S D,k B T O,k D B Q,k D B T,k F K K,k F T M,k I E T,k E O I]), ([P D F I,N B F I,N J O R,N M O R,P F G J,P M O Q,P F J M,N F G K,N F J K,P I M O,P F I L],[k A A M,k A A R,k F T A,k F D T,k J E M,k D B Q,k D B T,k B M E,k F T M,k F S F,k E O I,k D O B,k G S J]),
  ([N D F I,P D G J,P L O R,N J O R,P A B D,P F L Q,P D F Q,P Q S T,P D E G],[k A A A,k A A K,k A A M,k A A S,k A A J,k G F O,k D B S,k D I D,k I A J,k F E F,k E T B,k E E I,k J J M,k I F K]), ([N I L M,N F G K,P F G J,P F I L,P F J M,P F L Q,P D E G,P G I Q,N K M O,N L Q T,P E K M,P J K R,P O R T],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k A T F,k A T K,k K O Q,k J R Q,k A A J,k B Q J,k B J G,k G B F,k J R F,k B E J,k D R M,k E D M,k E S D,k K D G,k F Q M,k I J L,k E M J,k J T F,k L E S,k L F F,k E T J,k D I R,k L F I,k A K O,k L F G,k A K L,k F B G,k F A B,k D A L,k G R B]),
  ([N F G K,P G I Q,P F I L,P F L Q,N L Q T,P O R T,N E F J,N E F K,N E F G],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k K O Q,k A O E,k D T T,k A A J,k B J G,k G F O,k J R L,k D R O,k E D O,k E M E,k J L A,k D G D,k J L D,k A T J,k D T Q,k F Q M,k I J L,k B O R,k E B G,k J T F,k J T I,k L E S,k L D S,k J T B,k E R S,k E B L,k E G L,k A S B,k A S E,k L F J,k B A Q,k F S O,k K S I,k B A M,k D B S,k D I R,k F E E,k F E F,k E T J,k J J M,k B T D,k I F J]), ([N A B D,N D F I,P O R T,N L Q T,P F I L,P G I Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k K I I,k K O Q,k B S T,k B T D,k A A J,k G B F,k G F O,k J R L,k D F F,k E D O,k E M E,k J L A,k B T O,k D B S,k I A J,k F I G,k F Q L,k F Q M,k I J L,k K D F,k E D T,k E E B,k J T I,k L E S,k J R I,k J S G,k J T B,k E R S,k B R S,k F E F,k E G L,k J J A,k A S B,k I O B,k F K E,k E M B,k K T J,k K B T,k E M J]),
  ([P D E G,P Q S T,N D F I,P A B D,P F L Q,P D G J,P L O R,N J O R,P E G I,P G I Q],[k L F I,k I J L]), ([P Q S T,N I L M,P F O Q,N E F I,P F I L,N L Q T,P O R T,P F L Q,N D F I,P G I Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A S,k B R S,k K O Q,k L F L,k B J B,k A A J,k B J G,k G B F,k G F O,k J R F,k B E J,k D F E,k D R M,k E D M,k E M E,k J L A,k A K J,k D B S,k D I D,k J R J,k K B T,k F I I,k E T J,k E T B,k E M J,k J T F,k D I R,k L B G,k L F M,k D G B,k D G D,k L B I,k L B K,k K T A,k J J M,k E O I,k B M K,k E T F,k I K A]),
  ([N I L M,N D F I,P O R T,P G I Q,P F I L,P F O Q,N E F I,P F L Q,N L Q T],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k L F L,k L F O,k G E B,k G F O,k E D M,k E I D,k E M E,k L E S,k D G F,k D I D,k K D E,k F Q M,k J I O,k F G M,k F R G,k E T F,k K T T,k I K G]), ([N D F I,P F L Q,P G I Q,P O R T,P F I L,P F O Q,N E F I,N L Q T,P F M Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k K O Q,k L F L,k L F Q,k A A J,k B J G,k G E B,k G F O,k J R L,k D R O,k E D O,k E M E,k J L A,k B A Q,k B K A,k D G F,k D B S,k D I D,k E T J,k A Q K,k G G A,k E R Q,k E T B,k E T D,k D I R,k A Q J,k E R S,k I E L,k F G L,k G F Q,k D E I,k J A A,k G L O,k K D O,k D G G,k F G A,k L B G,k G L Q,k J T F,k D J R,k L F M,k J T B,k D B G,k E Q I,k I T S,k B I A])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N D E G,P A B D,P Q S T,P F L Q,P D F I,P I R S,N F L O,N E F I,N M O R,N I Q S,N G J K,P I M O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k E B B,k D O S,k B D T,k F S L,k D O R,k E R Q,k B J S,k E A R,k A F A,k D F O,k D G D,k A A J,k F M R,k E S R,k E L T,k A O L,k D D R,k A M L,k A K O,k F D T,k F S R,k D I R,k K S R,k F S M,k A M S,k A K L,k A B L,k K O E,k B L S,k J R I,k E A M,k F A B,k E M E,k J E F,k E M S,k A G F,k L D E,k J T G,k D J Q,k A D M,k E O K,k F F F,k L D D,k A J R,k D L J,k I I F,k L D F]), ([N J K M,P A B D,P Q S T,P I R S,N B D F,N E F I,N I Q S,N E J K,N G J K],[k A R O,k D L J,k E F K,k E D T,k A R M,k L D F]),
  ([P E G J,P A B D,N E F G,N M O R,P D E F,P F G O,N I L M,N I Q S,N B D G,P Q S T,P D F I,N L Q R,N G I L,P F I L,P D E G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k E R A,k B E J,k A K O,k A S Q,k E S Q,k A J F,k F Q Q,k F S L,k E M F,k E M G,k A A J,k B Q J,k F O Q,k F S Q,k F S R,k B J G,k B M F,k G B F,k E M J,k A K L,k A J E,k F R L,k B R F,k A O L,k J T F,k B M E,k F A B,k F S S,k F Q T,k G R A,k B E R,k B G O,k E O M,k E M R,k E O O,k L E L,k L F T,k B E D,k J R I,k J S E,k E S D,k K S R,k L D S,k F T A,k K S O,k I R O,k B G G,k E O I,k L D O,k L B T]), ([P A B D,N M O R,N G I L,P F I L,P D F I,P Q S T,P D E F,N L Q R,P F G K,P F L Q,P G I Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k A S Q,k A K O,k I A R,k B E M,k F S L,k E R Q,k E M E,k E M F,k A A J,k B Q J,k F O Q,k B J G,k B M F,k J L A,k A K L,k E T J,k G A J,k F O K,k B K A,k B R F,k F T S,k A O L,k B M E,k A T L,k D I R,k J T F,k B E J,k F S S,k E B O,k E M J,k B E R,k A T T,k E M R,k L F S,k A J D,k L G A,k F R L,k D L B,k E D T,k E E I,k J R I,k J S E,k F S F,k E S D,k E S I,k L D S,k K T F,k E E G,k E F S,k G A R]),
  ([P O R T,P D E F,N L Q T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K O Q,k K R A,k L E M,k L F E,k A A J,k B K F,k B J G,k G E B,k J R L,k E I E,k E M E,k A T A,k F O Q,k G F S,k B J F,k D G F,k B F A,k F O E,k K D F,k B A T,k B B D,k B B F,k A O K,k F R E,k L F R,k A O M,k F J I,k F S Q,k F S S,k L F K,k K D E,k J L O,k E R S,k F S O,k B E J,k E M B,k K B T,k E M J,k L G B,k B T G,k B T I,k F S I,k F T G,k E E K,k E B E,k K S R,k J R I]), ([N A B D,N O R T,P D E F,N G I L],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k A A T,k B S T,k B T D,k A A J,k E G J,k E L J,k E Q F,k F M R,k G B F,k G F O,k J L A,k I G F,k F Q I,k B T O,k B T T,k F K F,k K O S,k E M B,k K B T,k E S E,k J L D,k J R I,k E D T,k E I J,k I A J,k G R F,k D T T,k F S I,k J D O,k B T G,k F J I]),
  ([P K M O,N F I O,P G K O,P D E F,P A B D,N G I L],[k A A A,k A A I,k A A M,k A A R,k A A S,k J L D,k J R I,k F I L,k G B F,k J L A,k D R R,k E D T,k E I J,k G M D,k I A L,k D I S,k D T T,k I G Q,k J D O,k F A B,k F O Q,k G R A,k I T F,k D L D]), ([P D I L,N E G K,P E F I,P B E F,P E G J,P L Q S,P A B D],[k A A A,k A A M,k A A R,k A A S,k F A B,k F E R,k G B F,k G K J,k G R A,k D A E]),
  ([P D F I,P I Q S,N I L M,P D E F,N L Q T],[k A A A,k A A I,k A A K,k A A O,k A A R,k A A S,k A I I,k K O Q,k L G D,k A A J,k J R F,k B E L,k E D M,k J L A,k E Q F,k E Q T,k L G E,k E M O,k F T D,k L G F,k B G R,k B J Q,k B L T,k E S E,k B J D,k K B T,k G J E,k F R G,k F S Q,k I S R,k E A Q,k J D G,k J D I,k D G D,k F O S,k F Q M,k K Q T,k D K I,k D T Q,k J D F,k J D M,k E E F,k B G K,k L G G,k E A D,k I B E,k I E A,k E O G,k D G S,k L B A]), ([P I Q S,N I L M,P D E F,N L Q T],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K O Q,k L G D,k L G I,k A A J,k B K K,k G E B,k G F O,k J R F,k D R M,k J L A,k D O Q,k D T L,k E G J,k E Q F,k L G E,k D Q L,k D G F,k D I D,k D Q J,k G T F,k I I K,k B B B,k B A T,k B B G,k E T B,k E T F,k A I T,k I J M,k I J R,k J A S,k D G K,k D G D,k J A D,k I A J,k E S E,k G G G,k G J E,k K B T,k E E F,k F G M,k I B T,k G K O,k D I R]),
  ([P L Q S,N I Q S],[k A A R,k B K L,k B K M]), ([N I L M,P D E F,N L Q T],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A S,k K O Q,k L G D,k L G J,k A A J,k B J G,k B M F,k G F O,k J R F,k B E L,k E Q F,k L G E,k L G K,k J T F,k B M E,k E M O,k K B T,k D T I,k E S E,k F A K,k J R I,k L G F,k D J Q,k F T D,k J J E,k I K G,k D I D,k E T F]),
  ([N I Q S,P I L M,P F G I,N G J K,P L O R,P E G I,P B G I,P A B D,P D E F,N O R T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A A J,k E Q F,k B J G,k B M F,k G E B,k J R L,k J T F,k B M E,k D G F,k J T I,k E G D,k E K S,k E O M,k E R S,k F Q F,k F R F,k I T R,k I T S,k J A A,k D L B,k E E D,k D G G,k J T R,k I G E,k I J Q,k F A A,k F E Q,k A F T,k G K K,k D I R,k B T S,k K S J,k G Q Q,k D T Q]), ([N D F I,P D F Q,P I Q S,P A B D,P D I M],[k A A A,k A A M,k A A S,k A K R,k G F O,k I O O,k D I D,k B B G,k E T F]),
  ([P D I L,P G J L,N L Q S,N O R T,P D E F,P I Q S,P I L M,P A B D,N G J K,P F G I,P E G I,P B E G],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A M D,k K O S,k A A J,k E L J,k G B F,k J R L,k F Q I,k G R A,k G B O,k E R S,k F E Q,k I K E,k G K K,k L G O,k B T T,k F S O,k G Q Q,k E A R,k D T Q,k F L G,k J D M,k J F G,k E E I,k K B A]), ([N E G J,N L Q S,P I Q S,N G J K,P D E F,P F G Q,N O R T,P A B D,P I L M,P F G I,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k A Q Q,k D L B,k B J B,k B K A,k E R D,k A A J,k J R L,k A Q O,k G I S,k D G G,k E E E,k L G Q,k D J O,k I G E,k F A E,k E G D,k I L E,k K B A,k D T Q,k I L Q,k E F Q,k G F D,k J D J,k E R S,k G G A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N D F I,P E G J,P G K O,P A B D,P I L M,P D K O],[k A A A,k A A I,k A A K,k A A M,k A A S,k I I K,k G E B,k G F O,k J R L,k D G F,k D I D,k I A J,k B B D,k D G D,k E T D,k I T S,k I E L]), ([P E G K,N F I O,P G K O,P D E F,N E F K],[k A A I,k A A R,k I T F,k A O E,k F O Q,k J D O]),
  ([P D I L,N F J K,P J L M,P B E F,P B F I,P I L M,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A S,k A M D,k K O S,k B J G,k G B F,k J R L,k A F I,k B J K,k G Q T,k G B O,k D I E,k E B J,k E R S,k F T I]), ([P E F I,P F G L,P D E G,N L Q S,P E G J,N O R T,P A B D,P I Q S,P I L M,P D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A J F,k F O O,k B J B,k B K A,k A A J,k E Q F,k B M F,k F I L,k G B F,k J R L,k A J E,k D M F,k J D Q,k J D S,k B J J,k J D O,k B M E,k G M D,k F Q T,k D J D,k E O M,k K B A,k F Q R,k A T Q,k E O D,k I A L,k D K I,k L I A,k D J O,k I G B,k F A D,k F A E,k E E R,k I E R,k J M L,k J L I,k I L M,k G J G,k E E L,k E R S,k I M J]),
  ([N L Q S,P I L M,N O R T,P A B D,P I Q S,P D E F,N G L O,P I O R,N G J K,P F G Q,P F G I,P E G I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k E Q K,k L G R,k B J B,k B J S,k A A J,k D T L,k E L J,k E Q F,k B M F,k G B F,k J R L,k G I S,k F Q I,k L G S,k B M E,k F T D,k L G T,k D G D,k F Q T,k E O M,k K B A,k F Q R,k E I O,k I A L,k E A B,k L I B,k E A R,k E A S,k F S O,k F T B,k E R S]), ([N L M Q,P D E F,N L Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K O Q,k K R A,k L G D,k L G L,k B J B,k E R S,k B J G,k J R L,k K A L,k J L A,k E Q F,k B J S,k B J J,k B J K,k B L E,k G B O,k G E G,k G G A,k G J G,k B L D,k D D J,k J A E,k J L I,k F F B,k D G D,k I L E,k I E R,k D T Q,k E E E,k J D J]),
  ([N B D F,P G J M,P G J L,N L Q T,P D E F],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A S,k K O Q,k K R A,k L G D,k L G L,k L I E,k G E B,k G F O,k B E L,k D M Q,k E D O,k E I E,k E M E,k J L A,k E Q F,k L G E,k D G F,k D I D,k B E K,k E M O,k L G M,k F R F,k F S O,k L I D,k I T S,k E A R,k J D O,k J D S,k B R S,k D G D,k F O S,k D G S,k F Q M,k K Q T,k D T Q,k F S E,k I B G,k E R M,k G B J]), ([P D F I,P B D F,P A B D,P L M Q,P I L M,N O R T,P G J M,P F G J,P L Q S],[k A A I,k A A K,k E S Q,k E S R,k E S S,k B K A,k A A J,k J D M,k J F I,k E O M,k K B E,k F I M,k J I I,k G M T,k D R E]),
  ([N E G J,P D E F,N L Q T],[k A A A,k A A I,k A A S,k K O Q,k K R A,k L G D,k L G L,k L I E,k B J G,k D M Q,k D R O,k E D O,k E I E,k E M E,k J L A,k L G E,k B J S,k B J K,k L G M,k B J L,k E E E,k L G R,k E E F,k B Q S,k B R S,k L I F,k E S K,k D Q D,k L I G,k D Q M,k F G L,k G F Q,k J I S,k G K O,k E R M,k E T F,k D I R,k I K A]), ([P D E F,N L Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A S,k K O Q,k K R A,k L G D,k L G L,k L I E,k L I I,k B J B,k G E B,k B E L,k D M Q,k E D O,k E I E,k E M E,k J L A,k D T L,k E Q F,k L G E,k B J S,k B K A,k D G F,k B E K,k E M O,k L G M,k L G S,k B E T,k F R F,k L I D,k F S O,k I T S,k B R S,k E A R,k J D O,k J D S,k D G D,k F O S,k F Q M,k K Q T,k D K I,k E A D,k L G G,k D J O,k I B E,k F A E,k E O D,k E O G,k G I O,k L B A,k E Q Q,k D G S,k I L T]),
  ([P I L M,P L Q S,N L Q T,P L M Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A S,k B R S,k K O Q,k L I J,k B J B,k G I E,k B K A,k J R G,k G E B,k D R O,k J L A,k A E R,k B S S,k D F M,k D F R,k E O T,k E R Q,k B O K,k D G F,k K J G,k F R F,k K D O,k I R L,k J A A,k F I M,k G B J,k G I O,k D G S,k D G G,k E F Q,k E O D,k F R O,k I B G,k K B F,k E I T,k I G O,k D I R,k E T K,k G O A,k J M S,k D S I]), ([P L Q S,P L M Q,N L Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B R S,k K O Q,k L I J,k L I K,k G I E,k F I L,k G B F,k G E B,k G I J,k J L A,k B S S,k D F M,k D F R,k E M B,k E O T,k D G F,k E S J,k F R G,k I R L,k I T O,k E J A,k D F A,k E L J,k A E F,k K I S,k G I G,k J L D,k D R R,k E I J,k G M D,k G L L,k D I S,k F E R,k I G Q]),
  ([N D I L,N K Q S,N M O R,N L Q T,P O R T,N I L M],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k K O Q,k L I J,k D J M,k D S L,k F I L,k J L A,k B S S,k D F M,k D F R,k D F T,k A F D,k I D R,k A R E,k D G M,k A J L,k I S L,k I T Q,k K I S,k E J G,k B D S,k J L D,k J R I,k I G R,k I T T,k E L O,k D R R,k D G E,k G M D,k D I S,k D J E,k I G Q,k J M J,k E E K,k J M I,k I L L,k J T A,k F A E]), ([N E J K,N A E F,P E I L,N B F G,P E F G,N J K M],[k A A A,k A A M,k A A R,k A A S,k D L J,k I S T,k F M R,k D A M,k A G M,k A B I,k F B B]),
  ([N G K O,P Q S T,P E F G,P L O T,N F J K,N G J K,N B D I,N M O R,N E L M],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k B A I,k B I A,k E J A,k F I L,k G B F,k G E B,k E J L,k B G T,k E Q I,k A T G,k I T E,k D G F,k G M G,k G R B,k E Q A,k F R E,k D M D,k J R I,k I T M,k D M I,k E K D,k A R L,k F D O,k L I O,k F R K,k F R L,k J T B,k G L D,k D A M,k I S I,k J G E,k J T G,k E Q R]), ([N J K M,N F G K,N B D I,N G I L],[k A A A,k A A I,k A A M,k A A S,k B L T,k G B F,k J L A,k J L D,k E I J,k D M B,k G R B])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P F G J,N J M R,P M O Q,P E I L,N A E F,P E F J,N E L O,N F G K,N M O R,N B D I,P E F G,N E L M],[k A A A,k A A K,k A A M,k A A R,k A A S,k I T D,k F M R,k G B F,k G E B,k E O I,k G R B,k D G F,k G D J,k D A L,k F D O,k D M K,k A B I,k G L D,k F B B,k F R R,k A G M,k D L Q]), ([P A B F,N I Q S,N I L M,N M O R,N G I L,P E F J,N F G J,N A D E,N A E F],[k A A I,k A A S,k A B I,k J L A,k K Q E,k D M A,k G K E]),
  ([P O R T,N I L M,N L Q T,N L Q S],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k K O Q,k L G D,k A A J,k B Q J,k B M F,k G B F,k G E B,k J R F,k B E J,k D M O,k E M E,k E M G,k J L A,k B S S,k D F M,k D F Q,k D F R,k D G F,k K B T,k K D E,k G D I,k E M J,k G I L,k L I M,k A J K,k F A B,k F R T,k A F T,k D J I,k A S G,k D I R,k L I Q,k G D E,k L I R,k J R I,k B O R,k E S D,k K I S,k E S I,k F R J,k A R L,k F D O,k F R K,k A B Q,k J T E,k A B M,k L I S,k E I L,k E I S,k L I T,k J T B,k G A R,k D A Q,k E L K,k E K M,k J B R,k G S A,k G S G,k I R I,k G T L,k F A R]), ([N O R T,P A B D,N G I L,P E F G,P E F K],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K J G,k E L J,k E Q F,k G E B,k J R I,k I T O,k G D E,k D G F,k L I R,k A J M,k F A B,k A J L]),
  ([P E I L,N L Q T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K O Q,k L I J,k A R L,k G E B,k J R L,k E M E,k B S S,k D F M,k D F R,k D G F,k L J B,k F R G,k K D E,k L J A,k F R K,k F R F,k J T I,k E R S]), ([N J K M,N L Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A S,k K O Q,k L I J,k B L L,k B J G,k B L R,k B S S,k D F M,k D F R,k K A L,k B J L,k L J B,k L I L,k B J S,k L J A]),
  ([N I Q S,P G K O,P I L M,P A B D,P A F G,N G J K,P K R S],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A S,k J T B,k F I L,k G B F,k J R L,k B F T,k D R S,k E I L,k J T I,k B F S,k G M D,k G L L,k E R S,k D J A,k F E Q,k I G Q]), ([P F G J,N L Q S,P K R S,P D E G,N L M O,P L M Q,P G K O,N G L O,P I Q S,P Q S T,P A B D,P A F G,P D F J],[k A A A,k A A I,k A A M,k A A S,k A K F,k F I L,k G B F,k J R F,k G M D,k G L L,k D J D,k F E Q,k F F D,k I G Q,k I M J,k D J A,k E E L,k J M K,k I L M]),
  ([P L M Q,N L Q T],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k K O Q,k L I J,k L I L,k L J D,k L J E,k B J G,k B E L,k E I E,k E M E,k J L A,k A E R,k B S S,k D F M,k D F Q,k D F R,k D E I,k J R I,k B J K,k B E K,k G D I,k I T O,k L J B,k D I E,k B D O,k D F A,k K D E,k K I S,k L J A,k E L K,k E O Q,k I R L,k A E F,k E J A,k I T S,k L J F,k D G D,k F G A,k F G E,k L J G,k E I L,k E I O,k K A R,k J L K,k J B D,k E K I]), ([N L Q T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K O Q,k L I J,k L J D,k L J E,k L J I,k B J G,k G I K,k J R L,k E I E,k J L A,k B S S,k D F M,k D F R,k B J E,k B K B,k D T K,k E O R,k E R S,k K A L,k B J K,k I T O,k L J B,k I R L,k F I S,k G B O,k G J G,k D F A,k B S K,k E J A,k A E L,k A E F,k K A K,k J L I,k G O D,k F G F,k G Q L,k D K F,k J O B,k E I O,k I J A,k I F D,k G Q I,k D I R]),
  ([P A B D,P B D G,P M Q R,P D G I,N A I L,P D K L],[k A A A,k A A G,k A A M,k A A O,k A A S,k E T K,k G O D,k J R L,k J O B,k D K F,k F I S,k I J A,k G Q I]), ([N F G J,P M Q R,P F K L,P F G I,P D G I,N A I L,P D K L,N G J K,P J L M,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k D T Q,k B J B,k D F L,k A A J,k J R L,k G I S,k G B O,k E I O,k I F D,k D I R,k L J K,k B S S,k F O G,k I A O,k I E M,k J O B,k E B S,k J E L]),
  ([P D E G,N J M Q,N D I M,P E G J,P G K L,N D I L],[k A A M,k A A O,k I E R,k I B F,k J L I,k E E K]), ([N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k B J B,k D T K,k E L B,k E O R,k E R S,k A A J,k B Q J,k B K B,k B J G,k G E B,k G I K,k J R L,k K A L,k B S A,k B J J,k B J S,k B J K,k D G F,k F I S,k G B O,k G G A,k G G Q,k G J E,k G J G,k F R I,k A E L,k A M D,k E A S,k J E D,k D R Q,k E I F,k J L E,k L J L,k J D J,k E E E,k L J M,k B S T,k D G D,k G O D,k I T S,k D K F,k E J A,k E Q F,k I R L,k B S K,k D F M,k K A K,k I B D,k F Q A,k E B S,k J I K,k J E S,k I I Q,k I E O,k G Q G,k E B J,k D I E,k I F B]),
  ([P D K O,P B E F,N I L M,N D I L,N F J K,N J M Q,N A I M,P A B D,N F M Q],[k A A I,k A A M,k A A O,k A A S,k I I Q,k I J J,k I G S,k G Q G,k G Q J,k D I E,k G R G,k I E B,k E B S,k J E S]), ([P D E F,P M Q R,P A B D,P I S T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k A A J,k B Q I,k B Q J,k F I L,k J R L,k B Q R,k G J L,k B Q B,k B S A,k F I S,k B Q Q,k B Q D,k J R M,k F I Q,k G B L,k G F S,k B J D,k I D O,k I G A,k E A Q,k J D S,k G J E,k G J G,k E D F,k F Q A,k J I J,k J I K,k D K S,k L J Q,k D D M,k D K F,k G Q A,k G M M,k I J K,k G Q D,k D R A,k J E S,k G M B,k B D O,k D I O,k B D M])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P M Q R,P F G K,P A B D,P D G O,N G O R,P Q R T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k B Q I,k B Q J,k G E B,k J R L,k B Q R,k G J L,k K D A,k B Q B,k B I R,k B S A,k D G F,k K A K,k B Q Q,k J R M,k B I M,k F R G,k L J R,k F I Q,k G B L,k B J D,k B I K,k D F M,k I G S,k G J G,k I S L,k I T M,k D E O,k E J J,k G M K,k I J I,k G O T]), ([P E F G,N A I L,P A B D,P D G O,N D J K,P F G K,N G O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k B J B,k B Q J,k G E B,k G I F,k D G F,k F R I,k I R L,k I T M,k E O S,k D M D,k E J J,k G J A,k G R J,k I J D,k G O B]),
  ([N J L Q,N F I S,P A B D,N D J L,N I L M,N A I L,N F J K,N D I L,P D G O,P F M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D T E,k G O S,k I J D,k I J B,k B A I,k G O R,k A A J,k I J E,k B Q J,k B K J,k G E E,k E J K,k D K F,k E E Q,k B J M,k G M M,k I G B,k G Q D,k D G E,k I T T,k E Q L,k I J F,k D K G,k B O S,k J I J,k B J R,k D I L,k B J D,k G M B,k G J E,k D R A]), ([N D F J,P J L Q,P A B D,P D F I,N F J K],[k A A A,k A A I,k A A S,k L J J,k D I E,k B J G,k E S T,k B J K,k J K A,k D Q T]),
  ([N F I S,P K M Q,P O R T,N F I Q,P A B D,P D F I,N F J K,P E G K,N D I L,P D E F,N D J L,N I L M,N A I L,P D G O,P F M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k L J J,k A I I,k D S L,k L K A,k B J B,k G O R,k A A J,k B B A,k G I F,k F R I,k L K B,k G J A,k I S R,k G M B,k E L D,k K G T,k D I F,k J E A,k J I G,k E Q A,k K B T,k K D O,k G J B]), ([N I S T,N E J L,P Q R T],[k A A A,k A A B,k A A R,k L J J,k B J B,k K A J,k K A F,k E F R]),
  ([N J L Q,N D J L,P A B D,N F I S,N A I L,N F J K,N D I L,P D G O,N M Q R,P D E F],[k A A I,k L J O,k B M M,k D T B,k I E I,k B K A,k E D E,k L K A]), ([N I L M,N F I Q,P O R T,P A B D,P D F I,N F J K,P E G K,N D I L,P D E F,N D J L,N F I S,N A I L,P D G O,N M Q R],[k A A R,k L J J,k A I I,k I D O,k F R I,k E D E,k I S R,k L K D,k E Q B]),
  ([P B D J,P D E F,P A B D,P K R S,P O R T,N G I M,P E G K,N D I L,N A I L,P D G O,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k A B G,k G O B,k E M L,k B J B,k D F L,k D J O,k A F E,k G F O,k G I K,k B K Q,k G I F,k G I T,k F A D,k I G E,k G L O,k B S K,k B K O,k A R R,k F G O,k G Q M,k F A F,k D G O,k D Q M,k E A R,k J D S,k B A R,k A J T,k F O T,k L K E,k F Q A,k L K F,k L K G,k F D L,k G J A,k B J S,k B K A,k E L D,k D S S,k D O M,k K G T,k G I O,k L A J,k K D O,k G J B]), ([P J L Q,P D J L,N K M O,P B D I,P A B D,P E G K],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k L J J,k L J O,k B J B,k A F B,k A A J,k K A D,k K A F,k F L Q,k F A F,k F A I,k J A A,k I M L,k I Q S,k A Q M,k D G G,k G D Q,k F R Q,k E O D,k I T B,k K B T,k E Q A]),
  ([N I L M,N F J K,N A I L,P A B D,P L Q S,P D E F,N D I L,P I S T,N B D J,P O R T,N M Q R,P E G J,P E G K],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k D F K,k D J M,k I D O,k B J B,k A A J,k I G S,k A F B,k F A I,k J R J,k D J Q,k F L O,k D J S,k B J E,k J R I,k I S Q,k I S R,k I Q S,k E O J,k E Q A,k E Q B,k G J E,k G I I,k D K A,k K D O,k G O T,k G F T,k D Q L,k E A Q,k F Q A,k J I J,k D E B,k G M J,k E B R,k J E Q,k G O O,k E B K,k I E B,k D I E,k E S T,k G M T,k J K F,k I I M]), ([P D F J,P I L M,P O R T,P K R S,P J K R,N E F J,N D I S,P F J Q,N D I Q,N D I L],[k A A A,k A A I,k A A S,k L J O,k I Q M,k B J S,k I G K,k B J G,k E B O,k B J L,k K B I,k E B K,k G J M,k I M D,k K B D]),
  ([P Q S T,P B D F,P A B D,P L Q S,P F L Q],[k A A I,k A A R,k J K F,k G F T,k E S T,k D Q M]), ([N F J K,P I S T,P O R T,P A B D,N A I L,P K R S,N D I L,N M Q R,P D E F,N B D J,N G I M,P E G J,P E G K],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k L J O,k E M L,k B J B,k D F L,k D J O,k B J G,k I G S,k B K Q,k G I T,k F A D,k F A I,k A G I,k D J Q,k D J R,k B K O,k D J T,k D K F,k J R I,k F A F,k B O R,k L K J,k I M L,k E S I,k K A R,k L K K,k B J S,k B K A,k B J L,k D S S,k E K I,k D K A,k I B B,k I Q T,k B O D,k E B Q,k L K L,k D I E,k G M T,k D R E,k I I O,k L K M,k K D O,k G F Q,k J I I,k D Q M,k E S S]),
  ([P M Q S,P F I L,N M Q R,P E G K,P J K M],[k A A A,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k G I I,k G E B,k G F Q,k E Q B,k D G F,k I S R,k F R I]), ([P I S T,N A I L,P O R T,N M Q R,P A B D,P E G K,P K R S,N D I L,P D E F,N B D J,N G I M,P E G J],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k L J J,k L K O,k B J B,k D F L,k D J O,k I G S,k B K Q,k J D S,k G I T,k A F B,k D J Q,k D J R,k G R I,k B K O,k F S R,k D J T,k F L Q,k J R I,k L K Q,k A E S,k F A F,k I T S,k L K J,k A K R,k D I T,k K A R,k G F T,k E S G,k K D O,k I K D,k E Q A])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N M Q S,N E I Q,P E G K,N K M O,N Q S T,P O R T],[k E S G,k K D O,k J B F,k E Q A]), ([N A I L,N G I M,P F G J,P O R T,P F G K,P E G K,N D I L,P A B D,P K R S,P E G J,P D G O,N G O R],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k B J B,k D J O,k B J G,k G I K,k I G S,k J R K,k B K Q,k A F B,k B S K,k L J T,k B K O,k F L Q,k L J S,k D F M,k F A F,k I T S,k J A A,k L K I,k D F J,k D G G,k D J Q,k L K R,k J R I,k B K S,k B L J,k K A F,k K A G,k K A I,k K A J,k B R Q,k D K D,k E K K,k E O E,k A K A,k I B B,k A J O,k E B O,k L K S,k I G K,k G I I,k L K Q,k E Q B,k D Q M,k J D S,k G Q F,k D I E,k K T R]),
  ([N J K M,N D F K,P A B D,N D J K],[k A A A,k A A I,k A A M,k A A R,k A A S,k L J J,k D J Q,k D S T,k F I L,k G F O,k G L O,k F G O,k J D S,k J E A,k D Q Q,k D I F,k G M B]), ([P M Q S,P J K M,P E G K,N M Q R,P A I L],[k A A A,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k G I I,k G E B,k F I M,k E Q B,k D G F,k I S R,k F R I]),
  ([N K M Q,N F I L,P A B D,N D F K,N D I Q,P A I L,P F G K,P K R S,N M Q S,N M Q R],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L J O,k E Q D,k E S G,k B A S,k D E R,k J D O,k G E B,k J D S,k B G Q,k J D G,k F I R,k B A R,k D F J,k D G F,k A T I,k L A L,k B K A,k F R F,k A E K,k J T B,k K A R,k I R L,k F G R,k F I J,k D F M,k E O D,k L A J]), ([N F I L,N D F K,P K R S,P A B D,N D I Q,P A I L,N M Q S,P O R T,N K M O,P F G K,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L J O,k L L D,k B A S,k D E R,k J D O,k A A J,k F I Q,k G E B,k J D S,k G I F,k B A R,k D F J,k D S G,k D G F,k A T I,k L A L,k E O S,k I M I,k F R I,k A E K,k J T B,k E Q A,k I R L,k K D O,k D F M,k F G R,k F I R,k K A R,k K B T,k F I J,k L A J,k E O D]),
  ([N D I L,P E G K,P O R T,P K R S,P A B D,P F G K,P F G J,P E G J,P D G O,N G O R,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k B J B,k D D I,k D J O,k D S O,k B Q J,k G F O,k G I K,k I G S,k J R L,k B K Q,k G I F,k A F B,k G I T,k B S K,k B K O,k F L Q,k L J S,k F A F,k J A A,k I M F,k D G G,k L K T,k A E M,k F I Q,k A D O,k E L D,k E O S,k I B F,k I R L,k D G E,k D F M,k I T T,k K G T,k E Q L,k L L A,k G I G,k L L B,k L L E,k F G O,k G L O,k G L Q,k D J R,k D J T,k A D A,k L K J,k A J O,k K A R,k L K S,k F I R]), ([P F I L,P E G K,P D I L,P A B D],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k A A J,k G E B,k G F O,k F S R,k J K I,k J K S,k D G F,k D I D,k F R I,k E T G,k E T I,k K G D,k I K E,k I O R,k J R I,k E F B,k I S R,k K B T,k E Q A]),
  ([P F J L,N L Q S,N A D I,N B D L,N F J K,P K R S,N E F G,P D F J],[k A A A,k A A I,k A A K,k A A M,k A A S,k L J J,k D D I,k D F M,k G B F,k F T K,k A G G,k A I L,k K A R,k F R L,k E B G,k D L K,k G Q T,k G L I,k B T R]), ([N F J L,N A D I,N E F G,N B D I,N L Q R],[k A A A,k A A I,k A A K,k A A M,k A A S,k L J J,k E K K,k D F M,k B J G,k G B F,k B J K,k D Q T,k E B J,k A I L,k G Q T,k F R Q,k B T R,k D L M,k G L I]),
  ([P M Q S,P E G K,N M Q R,P D I L,P J K M],[k A A A,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k G I I,k G E B,k G B J,k E Q B,k D G F,k I S R,k F R I]), ([N G K O,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k B I A,k D S G,k E E K,k E J A,k E Q F,k B F Q,k F I L,k G B F,k G E B,k G I K,k B K Q,k G I F,k B G T,k E Q I,k B F R,k D G F,k B S K,k B K O,k A L Q,k A Q Q,k A T L,k F R I,k A L D,k G M D,k D E I,k J A A,k D J F,k L J S,k L L F,k A M F,k F A B,k F E S,k G B L,k L L G,k A M E,k A B R,k E O S,k D E R,k E A R,k J D S,k F A O,k I R L,k A D D,k D B B,k L B R,k L L J,k D B T,k F O T,k J R I,k L L K,k L L I,k G B M,k E S G,k K D O,k J F K,k E Q A]),
  ([N F I L,N F J K,N K M O,P L Q S,P D I L,P A B D,P J M Q,N E F G],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k E K B,k L G K,k L L L,k D T O,k B R J,k D M F,k E A R,k D F M,k A A J,k F A B,k F E R,k G B L,k G B M,k G B F,k B J E,k J D O,k G E M,k F O S,k A F I,k L L J,k A O F,k D D O,k D K I,k J L A,k D G S,k D I E,k J F O,k A O E,k G L J,k D T Q,k F T L,k L G G,k K G O,k F S E,k B M O,k E E F,k E E J,k G J E,k F S G,k E S E,k K B I]), ([P F I L,P D F S,P A B D],[k A A A,k A A M,k A A R,k A A S,k L J J,k G F O,k F S R,k J K S,k D I D,k E T I]),
  ([P D I L,N K M O,P L Q S,P A B D,N E F G,N M Q S],[k A A I,k A A R,k A A S,k G B M,k I O R,k E R M,k L L O,k J D S,k L L M]), ([N E G J,N Q S T,P F G J,P K M Q,P D F I,P A B D,N K M O,N F G K,N D I L,N G J O,N G J M],[k A A A,k A A B,k A A I,k A A K,k A A S,k E E I,k E E F,k B J B,k D S O,k A A J,k B L T,k G I S,k B J E,k E E E,k G J E,k I B G,k E G G,k E S E,k D G S,k J A M,k K B I,k E S S,k J I A])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N Q S T,N F G K,N E F G,N K M O,P A B D,P E F I,P L Q S,P D F I,N G J O,N M Q S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A S,k L J J,k L J O,k A O F,k D D O,k D T T,k L G K,k D T S,k E Q Q,k E R M,k E S G,k L L Q,k B J B,k B E B,k B R J,k B F R,k F I L,k A O E,k F F L,k D J O,k B E K,k A Q O,k D G D,k J F I,k F A E,k E A B,k D G G,k L L R,k J F L,k A J E,k I B E,k G M D,k J L F,k D J B,k G J A,k K A F,k L B A,k F A I,k D G S,k I Q Q,k I Q R,k I G I,k I L T,k B I E,k E A G,k E A D,k E A I,k J L R,k I Q L,k E S E,k J Q B]), ([N F I L,N E F G,P L Q S,P A B D,N K M O,N M Q S],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k A A S,k L L L,k L L Q,k B J B,k D T O,k D Q M,k E A R,k J D O,k G E M,k J L A,k D T Q,k J D M,k L L S,k F I R,k G J B,k J L G,k G O Q,k I B G,k G M L,k D G S,k D K F,k G M T,k L K M,k I I O]),
  ([N E F G,P G K M,P A B D,N M Q S,P L Q S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L L L,k D T O,k B R J,k A A J,k B J G,k G E B,k G F O,k G I K,k G E M,k B J F,k B J K,k D G F,k D R O,k J L A,k J L D,k F R G,k D T Q,k B J Q,k L L Q,k L L T,k I T S,k J A A,k B J D,k D J O,k F G M,k F M B,k F S Q,k G F S,k G F T,k J I T,k L L O,k D G D,k D G G,k G K O,k G L O,k A F J,k B S L,k E R M,k A L B,k I A J,k I G E,k D I R,k D J T,k E E E,k E G E,k I K A,k I O S,k K R M,k E E F,k B M O,k G J E,k E E J,k E S E,k I O Q,k K B I]), ([P B D F,P D F G,P L Q S,P A B D],[k A A I,k A A R,k E S K,k E S M,k E I E,k J G R,k F I D,k D Q M,k G K R]),
  ([P M O R,N Q S T,P L Q S,N D I L,N K M O,P A B D,N M Q S,P E F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A S,k L G K,k E L M,k E R M,k E S G,k K D O,k B J B,k I B I,k D J O,k D S O,k A A J,k B L T,k E L J,k K J G,k F A E,k G I S,k B J E,k B D J,k A O B,k D F R,k G J E,k D G D,k I A L,k I B A,k I L J,k A I F,k E I O,k E I R,k K O M,k L M B,k I M G,k D I E,k I G K,k I M D,k B D D,k E B K,k D K S,k I A K,k I B B,k G Q S,k J E Q,k E T K,k J M M]), ([P F G I,N Q S T,N D I L,P A B D,N B D F,N M O R,N K M O,P E F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k E L G,k E S E,k A M O,k B J B,k I B I,k E R Q,k D J O,k D S R,k B K F,k B K Q,k B R T,k G D G,k B K A,k J R J,k A F B,k B R G,k G D D,k J D S,k I E D,k F L O,k B K R,k B E K,k D I E,k D I G,k I S O,k D F R,k F O G,k I A L,k I B A,k K G R,k J E J,k J E K,k J E R,k J M R,k J M T,k J O T,k I B B,k K G S,k F A I,k E B Q,k K B I,k I Q M]),
  ([N Q S T,N K M O,P L Q S,N D I L,P A B D,P E F G,N M Q S],[k A A D,k A A E,k A A I,k A A K,k A A R,k L J J,k L L L,k E S G,k L M D,k D J O,k D S O,k B G R,k E G G,k E L G,k E R Q,k E S E,k A F B,k B K A,k F L O,k I S O,k I S R,k D F R,k D G D,k I B A,k A I F,k K O M,k L M B,k D I E,k L M E,k I G K,k E I D,k F M K,k G A B,k J R A,k A G A,k I A K,k E T T,k E B O,k J A K,k K B I,k I Q D]), ([N E F K,P Q S T,P L Q S,P E F G,N D I L],[k A A I,k A A K,k A A M,k A A O,k A A R,k D F R,k E B S,k G G O,k I B A,k E I E,k J E K,k F O I,k J Q I]),
  ([P D E F,P E F K,N D G K,N A I L,P G J L,N G J K,N D I L],[k A A I,k A A M,k A A O,k I A O,k I G A,k F Q I,k G O L,k B D O,k G M I,k B D M,k D E D]), ([P G J M,P G M Q,P A B D,P D F L,P L Q S,P Q S T,N D I Q,P J M Q],[k A A I,k A A M,k A A O,k A A R,k A A S,k I M G,k F I R,k G G O,k D R O,k J L A,k D I R,k E T L,k G O A,k J Q I,k B I D,k I I T,k D S I,k D K F,k B K A,k G M O,k G Q E]),
  ([N K M O,N D I L,P L Q S,N M Q S,P E F G,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L G K,k L L L,k L M F,k B J B,k B S J,k D D I,k A A J,k B L T,k I G Q,k F I R,k F O B,k G E F,k G G O,k L M G,k G J B,k A B F,k F F D,k B J E,k G T D,k A R J,k I T S,k J L A,k I T O,k J L G,k F D J,k A R I,k D G D,k B D O,k D M L,k I R K,k L M I,k D G O,k I B E,k E L K,k A G S,k E I L,k A I R,k K B D,k I A G,k A T S,k E J I,k L M J,k E E F,k I S F,k G J E,k E L G]), ([N D I L,P G K M,P L Q S,P A B D,N M Q S],[k A A A,k A A D,k A A I,k A A R,k A A S,k L M A,k I G S,k L M K,k J L D,k J R I,k F I D,k D J Q,k G L S]),
  ([P E F K,P D I L,P A B D,N M Q S,N Q S T,N F G K],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k F I L,k G E B,k G I J,k B R T,k F E S,k D G F,k E S J,k A D L,k F R G,k E F E,k I T O,k D M L,k E L J,k A G O,k K D O,k E R Q,k B K A,k I S O,k E L G,k G I G,k D D K,k K I B,k I L A,k K I M]), ([P G I L,P D G S,P A B D,P L Q S],[k A A D,k A A R,k L J J,k G A B,k J R A,k D I Q,k E T T]),
  ([P G K M,N M Q S,P L Q S,P A B D],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L L L,k L M A,k L M L,k A A J,k G B F,k G E B,k G D E,k F A B,k F E R,k G B M,k I O R,k I Q E,k D G F,k D J I,k E R M,k L M M,k L L O,k L M O,k A B T,k A O B,k D F R,k E B S,k J D S,k E D O,k E I E,k J L A,k J L D,k D B G,k I A L,k G K L,k G Q Q,k J E J,k D D T,k B T T,k K G Q,k G K K,k D L B,k F Q S,k F R A,k E I R,k K B I,k G J E,k E S E]), ([N G J K,N G K M,P A B D],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L L L,k F I L,k G B F,k G E B,k B G R,k D G F,k J R I,k F R I,k D R R,k E D T,k I T S,k G M D,k D E G,k D I S,k G L K,k I G Q,k F E S])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N G K M,P L Q S,P A B D],[k A A A,k A A D,k A A I,k A A M,k A A R,k A A S,k L L L,k L M R,k B G R,k J L A,k J R I,k F I D,k J O E,k L M O,k G L S,k A L T,k D J Q,k I L A]), ([P K M O,P L Q S,P A B D],[k A A A,k A A D,k A A I,k A A M,k A A R,k A A S,k L M S,k J R I,k J L D,k F I D,k J O E,k L M O,k G L S,k A L T,k D J Q,k I L A]),
  ([P G I L,P L Q S,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J O,k L M O,k L M S,k L M T,k B R J,k F I D,k G A B,k G D K,k G E M,k G G M,k J O E,k B J G,k G E B,k I Q E,k L M Q,k B L T,k G L S,k D G A,k D Q A,k B J K,k D G F,k G G K,k G I I,k I Q A,k I Q B,k L M B,k D J T,k F R G,k D S M,k J B B,k J F B,k I Q I,k B Q Q,k D G G,k D I E,k B M O,k E L I,k G L T,k I D S,k I S O,k E F T,k D B E,k B O F,k I A K,k B O E,k E B Q,k I Q D]), ([N B D J,N F J Q,P D E F,N D I L,P F K O,P L Q S,N D G S,N D J M,P E K M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k G S E,k B J B,k D S O,k A A J,k D L S,k G I S,k J A L,k D J T,k I B B,k I Q G,k J E R]),
  ([P J L Q,P D F G,P M Q S,N D G S,N D I S,P E K M,N G L M,P A B D,P B D J,P F G I,P D E F],[k A A A,k A A B,k A A M,k A A O,k L J J,k L J O,k A B G,k F A J,k B J B,k F D L,k G I O,k G S R,k I E K,k K G R,k D L S,k E A F,k J A I,k B I O,k I Q B]), ([N B D F,P E K M,N D I L,P D E F,N D G S,P F K O,P A B D,P L Q S,N D J M,P J Q S],[k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k L J O,k L L L,k L M S,k L O A,k B O I,k D J O,k I G L,k L M L,k D R O,k E I E,k A F J,k A F R,k A L K,k A L L,k F M B,k D K F,k J M S,k J D O,k J D S,k D G S,k D I E,k I Q D,k L O B,k F A L,k L O D,k I J E,k J E R,k A M I,k G O B,k I B B,k F I Q,k E B Q,k B M O]),
  ([P D F I,P J M Q,N D I L,P L Q S,P B D F,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k E S S,k G K M,k L B A,k L L L,k L M B,k L M S,k L M T,k L O A,k F I L,k F F T,k J L G,k L M L,k B L T,k J L A,k G M B,k I T S,k B O F,k J I F,k B J E,k G I I,k D Q D,k D G D,k B O E,k G J G,k I B E,k J I A,k E G I,k J A O,k I B Q,k D G L]), ([P J M Q,P D E F,P A B D,N D I L,P L Q S,N D G S,P F K O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k L L L,k L M S,k L M T,k L O A,k D D I,k D J O,k G F O,k L M L,k B L T,k D R O,k E I E,k J L A,k A B F,k A F B,k B O F,k I Q J,k B J E,k G I I,k F D E,k F L O,k B O E,k G J G,k I T S,k E G I,k D G D,k L O E,k E S K,k L O F,k A K I,k D Q M,k I A J,k F G M,k G F Q,k G K O,k G S O,k D I R,k D L S,k I O Q,k J A O]),
  ([P F I L,P G J M,N D I L,N G J K,P D G I,P A B D,P M Q S],[k A A R,k L J J,k L J O,k F G O,k G F Q,k G K O,k I E F,k D I R]), ([P E K O,P D E F,N D I L,P L Q S,N F I S,P A B D,N G L M,N J M Q],[k A A I,k A A K,k A A M,k A A R,k A A S,k L J O,k L L L,k L M S,k L O A,k I G A,k J A Q,k J I D,k B M L,k L M L,k J L A,k A O T,k A Q A,k J D O,k J D S,k J L G,k J I I,k J E R,k A O R,k I B B,k D G G,k D D T,k I B S,k I D S,k B K A,k F I M,k E J B,k G M T,k G O M,k D G S,k D T Q,k I B G]),
  ([P D F J,N E F J,N J M R,P O R T,P K R S,P J K R,N D I S,N D I Q,N D I L,P F J M],[k A A G,k L J O,k I E B,k G J L,k L K L,k B O D,k E B Q]), ([N E F K,N D G S,N D I L,P L Q S,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k K I I,k L J O,k L G K,k L L L,k L M S,k L O A,k D J O,k D F R,k E B S,k J R L,k L M L,k D R O,k E I E,k J L A,k F A E,k L O G,k F A D,k B S I,k A L K,k A L L,k J E S,k J L I,k J M S,k I E O,k J M Q,k L O I,k E A R,k J D S,k I O T,k E B G,k J I I,k L O J,k A S E,k E G J,k E G L,k L O K,k D I E,k E S K,k D Q D,k J D F,k B K A,k F I M,k D R E,k G M T]),
  ([P I L M,N D G S,N G J K,N F O R,P A B D,P B F K,N G L M,P M Q S],[k A A A,k A A E,k A A I,k A A M,k A A S,k L J O,k B K A,k G I J,k F I M,k G J M,k D S I,k E L A,k E L Q,k G O A,k G O I,k D J G,k D A S,k B I S,k G T G,k B I T,k A L T]), ([N D G S,N D I L,P A B D,P L Q S],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k L L L,k L M S,k L M T,k L O A,k L O L,k D D I,k D J O,k L M L,k B L T,k D R O,k J L A,k A B F,k A F B,k B J E,k G I I,k A L L,k F D E,k F L O,k J M S,k I T O,k B D O,k D M L,k B D M,k L O M,k D O I,k G S Q,k E L I,k B Q Q,k G J G,k F I Q,k J L I,k G Q E,k I E F,k G M O,k D I R,k D K E,k L J K]),
  ([N J M Q,N A I L,P D G I,P A B D,N G J K,N I L M,N D I L],[k A A E,k A A K,k A A M,k A A R,k A A S,k L J J,k L L L,k D J M,k I E E,k B M F,k J L I,k A F B,k B E G,k B M A,k G Q E,k I E F,k F L Q,k G M O,k D I R,k I S S,k D K E,k G O A,k D G G,k L J K,k I D G,k E F T]), ([P B D G,P J M Q,N D I L,P L Q S,P A B D,P D E F,P D K O,N A I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k K I I,k L J J,k L J O,k A B E,k L L L,k L M S,k L M T,k L O A,k L O O,k G O A,k B J B,k G O R,k D F L,k D J O,k A E S,k A A J,k J T T,k L M L,k B L T,k B E L,k D M Q,k D R O,k J L A,k E T T,k I I T,k G M D,k F L L,k G I S,k G I O,k B J E,k B E K,k F B M,k E T K,k G K O,k B I G,k F B R,k A Q O,k D S A,k J O S,k J M O,k J M S,k J M T,k J O T,k F G M,k B I I,k D G G,k J M M,k D S B,k D O E,k F A I,k D Q M,k E F R,k G J E,k B K A,k L O F,k I Q K,k E S E,k K G S,k K B G])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N F G J,N B D F,P A B D,N D I L,N Q S T,N K M O,P F G I,N G J M,N G J K],[k A A A,k A A K,k D T R,k E I R,k E I J,k A A J,k L M E,k B J E,k G J E]), ([N B D F,P G Q S,P A B D,P E K O,N D I L,P D E F,N Q S T,N K M O,P F G I,N G J M,N G J K],[k A A A,k A A B,k A A I,k A A M,k A A R,k L J J,k L L L,k L O S,k B J B,k I B I,k D J O,k B R T,k I A L,k A F J,k J A I,k F M B,k J D O,k D G S,k I B G,k I Q L,k J L G,k F A I,k K A F]),
  ([N A I L,N I L M,N D I L,P L Q S,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D J M,k G O S,k L M S,k L M T,k L O A,k G F O,k A F B,k L M L,k B L T,k D R M,k E I D,k J L A,k F L O,k B J E,k G I I,k L O Q,k I S R,k B O F,k G J G,k G J I,k D G D,k B O E,k D O O,k E G I,k E L I,k I D Q,k A G J,k G Q B,k I S O,k E E O,k D K F,k D E K,k D F R,k B I Q,k L O R,k B I O,k D I R,k G A S,k L O T,k L O F,k D Q L,k I A J,k L L O,k J A O,k I O Q]), ([N D F I,P J Q S,N G J K,P D G I,P A B D,P E K O],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L L L,k D Q M,k G E B,k G F O,k F G O,k L L O,k D G F,k G K O,k F R I,k D I R,k I T S,k I O Q,k D G D,k J A O,k I A J]),
  ([N I L M,N D I L,P A B D,P L Q S],[k A A A,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k D D G,k D J M,k D S M,k L M S,k L M T,k L O A,k L Q A,k A B F,k A F B,k L M L,k B L T,k D R M,k E I D,k J L A,k F I Q,k F I R,k F D E,k F L O,k G I I,k B Q Q,k I S R,k I S S,k E G I,k E L I,k D G D,k D G G,k G S O,k I S O,k I D Q,k I D S,k D L S,k D F R,k E E O,k E F T,k B I Q,k B O F,k B I O,k B O E,k L Q B,k L O F,k L O T,k G A S,k J M O,k D I R,k E T K]), ([P O R T,P D G J,P G J Q,P B D I,P A B D,P J O R,N Q S T],[k A A A,k A A S,k K B I,k B J G,k I Q O,k K A G,k F A I]),
  ([N B D G,N D I L,P A B D,P L Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k L J O,k L L L,k L M S,k L M T,k L O A,k L Q D,k B J B,k D J O,k B J G,k L M L,k B E L,k J L A,k B J S,k B K A,k G J L,k B S I,k F I M,k F M S,k G E D,k G F Q,k G I O,k G J M,k B E K,k D I R,k B J L,k I T S,k J A A,k D Q M,k J D O,k E F Q,k E O D,k D J D,k I G O,k D G D,k D G G,k G B D,k I B E,k G O J,k E E L,k E J B,k D L B,k E E F,k E E I,k G O E,k G A S,k G B A,k B O D,k E E J,k L Q E,k E G J,k K J G,k B T T,k D B E,k G R R,k L O J,k D T Q,k E S S,k I B G,k D G S]), ([N D I L,P L Q S,P A B D],[k A A I,k L J O,k L M S,k L O A,k L Q D,k L Q F,k L M L,k D R O,k B K A,k F I M,k E T K,k G O A,k J M S,k D S I]),
  ([P G J M,N E F K,P F G I,N B D I,N A D I,P E G I,N G J K,N I L M,N F I L],[k A A K,k A A R,k L J J,k D Q L,k J D F,k D F R,k D T Q,k A I I,k G Q Q,k F R I,k B T T,k I S Q,k G K K,k D L B]), ([P L Q S,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k L M S,k L M T,k L O A,k L Q G,k G B F,k G E B,k L M Q,k B L T,k E D O,k E I E,k J L A,k F A B,k F E R,k G B L,k I O R,k D G F,k G B J,k G I I,k L L O,k A B T,k F R G,k E M D,k J D I,k I S R,k B Q Q,k D B G,k E L I,k I S O,k D B E,k E B S,k L Q I,k E O J,k B O F,k L L M,k B O E,k G Q Q,k I A L,k B T T,k J E J,k G K K,k F R A,k D L B]),
  ([N E G J,P D I Q,P A B D,P D E F,N G J M,N G J K],[k A A A,k A A D,k A A I,k A A O,k A A R,k A A S,k K I I,k L J J,k L Q J,k E E F,k E E G,k E D T,k B J G,k B K Q,k B R T,k B J E,k J R I,k B J K,k B J L,k B K O,k B O R,k B M I,k E E E,k B J S,k F A F,k E S I,k L D S,k D J M,k K A T,k F F D,k G A Q,k G F F,k D D E,k D I R,k D Q D,k J D D,k A D J,k I A K,k I I S,k E B I,k K J S]), ([P D I L,N G J M,N G J K,P A B D,N E F K],[k A A A,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L L L,k L Q J,k D F R,k A A J,k A M F,k F A B,k B J G,k G B F,k G E B,k G F O,k F E S,k L Q K,k B J K,k D G F,k A Q E,k G R A,k A B T,k F R I,k I T S,k J A A,k D A E,k D B G,k D B J,k G L I,k I A J,k D L M,k F S R,k F R Q,k E A R,k J D O,k J D S,k K B A,k G K J,k K G Q,k D K M]),
  ([P E G J,N D I L,P A B D,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L L L,k L Q G,k B J B,k I B I,k A Q F,k D J O,k D S O,k A A J,k F I L,k G F O,k B R K,k G D L,k A F B,k G I S,k B E L,k F L Q,k B E K,k I T S,k D G D,k I A J,k I B E,k F S R,k E I O,k E O E,k J D O,k J D S,k I A L,k L K B,k E A B,k G M B,k D G S,k F S K,k I G I,k J M L,k E A G]), ([N G J M,N E F K,N G J K,P A B D],[k A A A,k A A D,k A A I,k A A K,k A A O,k A A S,k K I I,k L J J,k L M R,k L Q J,k L Q L,k D F R,k B J G,k B F M,k L Q M,k B J K,k J R I,k E E F,k E E G,k E E E,k B O R,k B M I,k E S I,k K A T,k G A Q,k G F F,k J Q D,k D I R,k D Q D,k J D D,k E T L,k I A K,k E B I,k F T K,k J J T,k D I E,k E S O]),
  ([P J L Q,P B D G,P A B D,N F J K,P D E F,P D F G,P G J L],[k A A A,k A A D,k A A I,k A A S,k L J J,k B J G,k J Q D,k B J K,k E T L,k I A K,k E B J,k F T K,k J J T,k D I E,k E S O]), ([P B D F,P D F G,P A B D],[k A A I,k A A R,k L J J,k E S K,k E S O,k E I E,k J J R,k F I E,k D Q M,k G K R])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N J L Q,N F J O,P D E F,N D I L,N L Q S,P F K O],[k A A K,k E K L,k A A J,k I B B,k K B A,k E B O]), ([N F G J,N D I L,P A B D,P D E F,P G J L,N G J K,P F K O],[k A A I,k L J J,k L Q G,k A T L,k D Q D,k A T J,k L Q R,k D I E,k I G K,k L Q S,k G A Q,k L Q Q,k D I R]),
  ([N D I L,N E G J,N G J K,P A B D,P G J M,P D E F,P F K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k A Q Q,k E D T,k L Q G,k B J B,k D D I,k D S O,k A A J,k G G F,k G F O,k A Q O,k J R I,k B R T,k A B F,k G I S,k D G G,k E S D,k F D F,k E E E,k I G E,k L Q T,k A M R,k A S K,k G F F,k G F I,k G E O,k K B A,k D R O,k D L R,k K S E,k D O G,k G S M,k K B T,k E F S]), ([P B D G,P D F J,P A B D,N J O R,P D E F,N B D I],[k A A D,k A A I,k A A M,k A A R,k A A S,k L J J,k A F T,k A G B,k B M F,k D M Q,k I A K,k B M E,k J Q J,k E B O,k E T S,k I K Q]),
  ([N B D F,N J O R,N G J K,N J L M,P D I L,N E F K,P A B D,P G J O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L L L,k D F R,k F A B,k G B L,k G E B,k G F O,k F E S,k D G F,k D I D,k F R I,k A D F,k F S R,k I T S,k E A R,k J D M,k J D O,k J D S,k D B O,k D B T,k L R B,k D I Q,k G A D,k E D O,k E I E,k K G Q,k K G O]), ([N J L Q,N E G J,P A B D,N E F K,N G J K],[k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k L J J,k L J O,k L Q J,k E E A,k L Q O,k D F R,k A A J,k E B S,k B M M,k B M E,k K B A,k L R A,k E E I,k F A B,k F E S,k L R D,k A F I,k L Q R,k D M F,k D Q A,k J K I,k G E O,k E T G,k D F F,k I K B,k A D I,k D D E]),
  ([N E G J,N E F K,P A B D,N G J K],[k A A A,k A A I,k A A K,k A A S,k L J J,k L R E,k D F R,k B J G,k B J K,k E E E,k G A Q,k G F F,k D I R,k A T L,k D Q D,k A T J,k L Q Q]), ([N E F K,N G J K,P A B D],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k L L L,k L Q J,k L Q O,k L R F,k D F R,k A A J,k G B F,k G E B,k G F O,k B R T,k A Q F,k L Q M,k D G F,k G D L,k F A B,k F E S,k A J B,k F R I,k E M E,k G R A,k A B T,k A D J,k D L G,k I S Q,k I T S,k D D E,k B J S,k G B J,k I K E,k D A E,k D B G,k F Q S,k I A J,k K Q K,k K B E,k F S O,k K S J,k J D O,k K G Q]),
  ([P D I L,N G J K,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k L J O,k L L L,k L Q J,k L R G,k B D T,k B J B,k A A J,k B J G,k G B F,k G E B,k F E S,k E L T,k A M A,k B J K,k D G F,k A B T,k F R E,k F R I,k A O M,k D E I,k I T O,k I T S,k J A A,k A D S,k B D O,k D F A,k A O D,k D B J,k E L K,k A E F,k G L L,k E I J,k E I L,k E I O,k J R I,k K A R,k F R Q,k G A Q,k J Q O,k D D E,k D I R,k A D I,k E T S,k A E E,k I K S,k K I R,k I S O,k K B T,k E L G]), ([P B D G,P J L Q,P E F K,N D I Q,P A B D,N K M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k L Q J,k A A J,k A M F,k B J G,k F I L,k G E B,k G I F,k B J K,k G M D,k D G F,k E L E,k D S A,k F R I,k I B D,k J Q D,k J Q O,k J A A,k A I J,k E T L,k E T S,k D G G,k A K B,k D R O,k F R Q,k F I E,k G L S,k D J T,k I L B,k K I R,k I T A,k K B T,k E L G]),
  ([P J L Q,N G J K,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k L J O,k L L L,k L Q J,k L R G,k L R I,k B J B,k A A J,k B Q J,k G E B,k G I F,k D D I,k D J O,k I G Q,k K A D,k D G F,k E L E,k A B F,k F A F,k F R I,k I B D,k F D F,k I T O,k I T S,k D F T,k G T D,k B D O,k D F A,k D M L,k A O D,k D G D,k I T Q,k B D M,k E L K,k A E F,k E L L,k B D R,k E L O,k K B M,k D O K,k G I G,k L R J,k D J A,k G R M,k J M K,k I M J,k F G J,k F R D,k E J B,k I S G,k K B T,k E L G]), ([N G J K,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k L Q J,k L R G,k L R I,k L R K,k G E B,k G I F,k E O F,k D G F,k E L E,k F R I,k I B D,k I T O,k D F M,k B D O,k I R K,k E L K,k E I L,k K A R]),
  ([N J L Q,N E J O,N B G I,N A G I,N F J O,N L Q S,P J K R],[k A A D,k A A I,k A A K,k A A R,k K I I,k L J J,k K A R,k D F F,k D G J,k A A J,k E L K,k G A D,k G L T,k K B A,k E B O,k J D A,k I A K,k D B E]), ([P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L J O,k L Q J,k L R L,k A A J,k B J G,k B M F,k G E B,k G F O,k B F K,k J L A,k B J K,k B M E,k D G F,k F I E,k F M L,k G A D,k G E O,k J Q J,k F R I,k G L S,k D I Q,k D Q A,k J A A,k D J T,k E T S,k L Q R,k D G G,k I L A,k I L B,k D I D,k G L T,k I K L,k D J Q,k D J R,k F S R,k J R I,k J D S,k D I E,k I K Q,k L R M,k F R Q,k L Q Q,k E F Q,k D B E,k K B T,k I T A,k E L G]),
  ([P G J K,N L Q S,P J L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L J O,k L R O,k B F K,k B R K,k A A J,k B J G,k G B F,k J L A,k G G R,k B S S,k B T B,k B T D,k J Q O,k B J K,k B T O,k F I E,k G A D,k G E O,k E L D,k F R Q,k F K G,k D F B,k D F D,k I A K,k D T O,k I G F,k K G T,k E B J,k F O M,k E G J,k B T J,k J F D,k E F Q,k K B T,k K M F]), ([P G J L,N L Q S,P J L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L J O,k L R O,k B G F,k L R Q,k B R K,k A A J,k B J G,k G B F,k F I J,k F M Q,k G A Q,k G F F,k G I F,k J Q D,k J Q O,k B S S,k B T B,k B T D,k B G E,k B J K,k B T O,k D F G,k D F I,k D B A,k A L Q,k D T Q,k E L D,k F K G,k B J E,k B J I,k F B S,k A L O,k F O I,k F O M,k I G F,k K G T,k B T Q,k E I E,k E G J,k B T J,k F K R,k A I A,k G R D,k D Q T,k J F D,k D T B,k K B T,k K M F])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N L Q S,P J L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k L J O,k L R O,k L R R,k B J B,k B R K,k A A J,k B J G,k G B F,k G F O,k G I F,k B S S,k B S T,k B T D,k B E A,k K A D,k B J K,k B T O,k E L D,k E O S,k B E L,k E E E,k E I O,k F K G,k B E K,k I A J,k I A L,k I B F,k I G F,k K G T,k F S R,k E A B,k E E K,k A S E,k D E K,k B T J,k I G Q,k J D O,k E G L,k A E A,k F J K,k B T L,k D T T,k E A A,k J F L,k J L D,k J M K,k F F S,k F J S,k E E L,k I D I,k K B T,k E G G]), ([N E K M,P J K M,N Q S T,N K M O,N M Q R],[k A A A,k A A O,k A S A,k E G G,k E G I,k E G J,k G I I,k K D O]),
  ([N G J L,P J L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L J O,k L R O,k L R S,k B J B,k B E A,k B J G,k F M R,k G B F,k G F O,k J R L,k G I F,k B M L,k A A T,k B S S,k B S T,k B T D,k G J A,k G J B,k E D O,k B J K,k B T O,k L G E,k E L D,k E O S,k F Q L,k E E E,k E I O,k F K F,k F Q S,k I A J,k I A L,k I B F,k I G F,k I G S,k K G T,k F S Q,k E E K,k D A J,k D E K,k B T Q,k B T J,k J D O,k A E A,k F K Q,k F J J,k D T T,k G L B,k B E E,k B F M,k J L D,k F D E,k B J D,k G J G,k L R T,k G S O,k I E J,k B J S,k G I O,k E J T,k K D O]), ([P J L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k L J J,k L R O,k L R S,k L S A,k B J B,k B J G,k G B F,k G I F,k B S S,k B S T,k G A O,k G G T,k J M M,k J R D,k K A F,k B J K,k B T O,k B T K,k E L D,k F Q O,k F K F,k F J Q,k E D O,k K G T,k I A K,k G E M,k B T J,k E B J,k D Q A,k J G S,k F J F]),
  ([P G I L,P F J M,P B D F,P M O R,P L Q S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J J,k L J O,k L R O,k G E M,k G G M,k G G O,k G B F,k J R A,k B T B,k B T D,k D Q A,k B T O,k F J F,k F K F,k I G F,k E G J,k K D O,k G G K,k J G T,k D S M,k I D S,k B Q Q,k E F T]), ([P D F G,N E F K,P M O R,P L Q S,P B D G,P A E F,N G J K,P B D F,P F G I],[k A A A,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k L R O,k F I T,k F J A,k G Q O,k A E R,k B O S,k E B S,k F M R,k B T D,k F K F,k L G E,k B O T,k E M S,k G R E,k D T Q,k I B A,k K O T,k L M G,k J E K,k K D O,k L R T,k F J R,k J M S,k I D I]),
  ([N M Q R,N Q S T,P F G J,P B D F,P L Q S,P G J L,N G I M,P M Q S,N J M R,P J K M,N K M O],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A R,k A A S,k L J O,k L R O,k B O D,k L R T,k A S M,k A E O,k A E R,k B J G,k G B F,k G F B,k B S T,k B T D,k G E M,k F L E,k B T O,k L G E,k F K F,k I B E,k I D T,k D E F,k E E J,k G F Q,k K T S,k A D Q,k E A R,k K A G,k K B I,k F F M,k J I A]), ([N Q S T,P F G J,P B D F,P L Q S,P G J L,N G I M,P M O R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J O,k L R O,k A S M,k A E R,k A A J,k B O S,k G B F,k G F B,k G I J,k B S T,k B T F,k G E M,k B O T,k E S I,k B T O,k E M S,k E G Q,k L G E,k F K F,k B J E,k K D O,k I B E,k I G S,k G J E,k B T Q,k E E F,k G F J,k G F L,k I J G,k L S F,k B Q R,k G J L,k B Q Q,k G S L,k F O A]),
  ([P F J L,P M O R,P B D F,P G J L,P L Q S],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J O,k L R O,k L G K,k B B J,k B F J,k A E R,k A A J,k B O S,k G B F,k J R L,k B S T,k B T D,k B O T,k B T O,k B L T,k F K F,k B J E,k I B B,k I B D,k I B E,k I B F,k I G F,k G J E,k E E K,k A S E,k D E K,k E B K,k E E F,k I G Q,k E G L,k A D T,k L S D,k B T L,k D R O,k E I E,k J L A,k F J O,k E E B,k L S E,k D Q D,k L S G,k G F T,k D E R,k J D F,k F G R,k G J M,k J F I,k K B D]), ([N F J L,P G J L],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L R O,k L S B,k A T M,k B F J,k B S S,k E K K,k J E R,k B A A,k F I Q,k G B L,k G G M,k E B S,k E J A,k J L A,k I G Q,k L M I]),
  ([P G J L,P L Q S],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L J O,k L R O,k L S B,k L S J,k B Q J,k G B F,k B S S,k B S T,k B T D,k B T E,k B M M,k B B J,k B T O,k F K F,k I B B,k I B E,k I G G,k I G S,k K G T,k E G M,k B T J,k L S I,k E R J,k B K A,k I D T,k E G G,k G I G,k D D K,k E B E,k E D T,k A K S,k J F B,k J L A,k A D G,k G E M,k J O E,k D Q A,k F D R]), ([N G J L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k L R O,k L S B,k B Q J,k G B F,k B S S,k B S T,k E I Q,k E O E,k J L G,k I A L,k F O A,k G B L,k G F S,k B I A,k E E K,k I G B,k J D S,k B G T,k E E Q,k I A M,k E A G,k I G I,k J E O,k B T G,k G R Q]),
  ([],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k K I I,k L J J,k L R O,k L S B,k L S L,k A A J,k G B F,k B S S,k B S T,k B T D,k L S J,k L S K,k B T O,k K B A,k F K G,k I B B,k I B E,k I G F,k I G S,k E B O,k E E I,k A S E,k I G K,k I G O,k E G L,k K A R,k D D L,k D Q R,k D R S,k A D G,k J F B,k J L A,k G E O,k J Q J,k D Q A,k F D S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))) (.node (.node (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16))) (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20)))) (.node (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23))) (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.leaf rs27)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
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
  have he11 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L Q,N F G I] := by by_contra hne; exact p12 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨N F G I, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N I L Q] := ⟨N I L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 12 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [N J K O] := ⟨N J K O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 11 <;> first | rfl | exact absurd hv p14⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4.main
