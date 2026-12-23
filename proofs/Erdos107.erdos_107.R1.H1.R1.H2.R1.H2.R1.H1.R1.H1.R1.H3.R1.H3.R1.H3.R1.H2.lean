import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1629 original clauses, 310
learned clauses, 9671 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [P K O R], [N I K M,N I K O], [P I K M]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m1F A B E F, .m3F A B E F, .m1F A B E I, .m3F A B E L, .m3F A B L O,
  .m1T A D E F, .m2F A D E F, .m3F A D E F, .m3T A D E F, .m3T A D E G, .m1T A D F G, .m1F A E F I, .m3F A E F I,
  .m3F A E F L, .m3F A E F O, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m1F B D E I, .m2F B D E I, .m2F B D E L,
  .m3F B D E L, .m1T B D F G, .m1F B D F I, .m1T B D F I, .m3T B D F I, .m1F B D G I, .m2F B D G L, .m1F B D I K
]
private def sp1 : List (OrigSpec) := [
  .m3F B E F G, .m1F B E F I, .m3F B E F I, .m1F B E G I, .m3F B E I L, .m3F B E L O, .m3F B F I K, .m1F D E F G,
  .m1T D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2T D E F I,
  .m3T D E F I, .m2T D E F J, .m1T D E F K, .m1F D E F L, .m1T D E F L, .m2F D E F L, .m2T D E F L, .m3F D E F L,
  .m3T D E F L, .m2T D E F M, .m1F D E G I, .m3F D E G I, .m2T D E G J, .m3T D E G J, .m1F D E G L, .m2F D E G L
]
private def sp2 : List (OrigSpec) := [
  .m3F D E G L, .m3T D E G L, .m2T D E G M, .m3T D E G M, .m2T D E I J, .m2F D E I K, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m3T D E J M, .m1F D E K L, .m3F D E K L, .m3F D E L O, .m1F D E L Q, .m3F D E L Q, .m2F D F G I,
  .m2T D F G I, .m2T D F G J, .m3T D F G J, .m3F D F G K, .m3F D F G L, .m3T D F G M, .m2T D F I J, .m1F D F I L,
  .m3F D F I L, .m1F D F J M, .m1F D F K L, .m3F D F K L, .m3F D F L O, .m2F D F L Q, .m3F D F L Q, .m2T D G I J
]
private def sp3 : List (OrigSpec) := [
  .m3T D G I J, .m1F D G I L, .m2F D G I L, .m1F D G J K, .m1T D G J M, .m3T D G J M, .m1F D G K L, .m3F D G K L,
  .m2T D I J M, .m2F D J K L, .m3F D J K L, .m1F E F G I, .m2T E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J,
  .m2T E F G J, .m3F E F G J, .m2F E F G K, .m1F E F G L, .m2F E F G L, .m3F E F G L, .m1T E F I J, .m1F E F I K,
  .m1F E F I L, .m1T E F I L, .m2F E F I L, .m3F E F I L, .m2F E F I O, .m1F E F J K, .m1F E F J Q, .m2F E F L O
]
private def sp4 : List (OrigSpec) := [
  .m3F E F L O, .m1F E F L Q, .m2F E F L Q, .m1F E G I J, .m2T E G I J, .m3T E G I J, .m1F E G I K, .m3F E G I K,
  .m1F E G I L, .m2F E G I L, .m1F E G J K, .m2F E G J M, .m3F E G K L, .m1T E G L O, .m3F E I J K, .m3F E I J M,
  .m2F E I K L, .m1F E I K O, .m2F E I K O, .m3F E I K O, .m2T E I L O, .m3T E I L O, .m2F E I L Q, .m2T E I L Q,
  .m3F E I L Q, .m2F E I L S, .m3F E I L S, .m2F E I M O, .m1T E I O Q, .m2F E J K L, .m3F E J K L, .m2F E J M O
]
private def sp5 : List (OrigSpec) := [
  .m3T E J M Q, .m1T E L O Q, .m3F E L O Q, .m3T E L O Q, .m1F F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K,
  .m2F F G I K, .m2T F G I K, .m3F F G I K, .m2F F G I L, .m1F F G J K, .m1T F G J K, .m2T F G J M, .m3F F G J M,
  .m3T F G J M, .m1F F G K L, .m2T F G M R, .m2F F I J K, .m3F F I J K, .m2T F I J M, .m1T F I K L, .m2T F I K M,
  .m3T F I K M, .m1F F I K O, .m2F F I K O, .m3F F I K O, .m2F F I K Q, .m3F F I K Q, .m2F F I K R, .m3F F I K R
]
private def sp6 : List (OrigSpec) := [
  .m3F F I K S, .m2T F I L M, .m2T F I L O, .m2F F I L Q, .m3F F I L Q, .m2F F I L S, .m2T F I O R, .m2F F J K L,
  .m3F F J K L, .m3T F J M Q, .m3T F J M R, .m3T F J Q R, .m2T F K L O, .m3F F L M O, .m2T F L O Q, .m2F F L Q S,
  .m3F F L Q S, .m2F F L S T, .m3F F L S T, .m1T F M Q R, .m3T F M Q R, .m2F G I J K, .m2T G I J M, .m2T G I K M,
  .m3T G I K M, .m1T G I K O, .m2F G I K O, .m3F G I K O, .m2F G I K Q, .m1T G I K R, .m3T G I K R, .m1T G I K S
]
private def sp7 : List (OrigSpec) := [
  .m2T G I L O, .m2T G I L Q, .m2T G I L S, .m2T G I O Q, .m1T G I O R, .m2T G I Q R, .m3T G I Q R, .m1T G I Q S,
  .m2T G I R S, .m2F G J K L, .m3F G J K L, .m2F G J M Q, .m3T G J M R, .m3T G J Q R, .m2F G K M O, .m2T G K O R,
  .m3T G K O R, .m3T G K O S, .m2T G L O Q, .m1T G M Q R, .m3T G M Q R, .m2F G M R S, .m2F I J K L, .m3F I J K L,
  .m1F I J K Q, .m1F I J K S, .m3F I J K S, .m2F I J L Q, .m2F I J L S, .m1F I J M Q, .m2F I J M Q, .m2T I K L M
]
private def sp8 : List (OrigSpec) := [
  .m2T I K L S, .m1T I K M O, .m1T I K M R, .m3T I K M R, .m2F I K O Q, .m3F I K O Q, .m2T I K O R, .m3T I K O R,
  .m2F I K O S, .m3F I K O S, .m1F I K Q R, .m3F I K R S, .m2T I L M O, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q,
  .m3T I M Q R, .m3F I O Q R, .m3F I O R S, .m1F J K L O, .m3F J K L Q, .m1F J K L R, .m1F J K L S, .m2F J K M Q,
  .m3T J K O Q, .m2T J K O R, .m3T J K O R, .m3T J K O S, .m2T J K Q R, .m2T J K R S, .m2T J L Q R, .m1T J M O Q
]
private def sp9 : List (OrigSpec) := [
  .m1T J M O R, .m3T J M O R, .m1T J M Q R, .m2T J M Q R, .m3T J M Q R, .m2T K L M O, .m2T K L M Q, .m3T K L M Q,
  .m1T K L O Q, .m2T K L O Q, .m1T K L O S, .m2T K L Q R, .m2T K L S T, .m2F K M O R, .m2F K M O T, .m2F K M Q R,
  .m1F K O Q R, .m2T K O Q R, .m3F K O Q R, .m1F L M O Q, .m2F L O Q R, .m3F L O Q R, .m2F L O Q S, .m1F L O Q T,
  .m3F L O Q T, .m1F L O R S, .m3F L O R S, .m3F L O R T, .m2F L O S T, .m3F L O S T, .m2F L Q R S, .m3F L Q R S
]
private def sp10 : List (OrigSpec) := [
  .m2F L Q S T, .m3F L Q S T, .m2F M O Q R, .m2F M O R S, .m3F M O R S, .m2F M Q R S, .m3F M Q R S, .m1F O Q R S,
  .m3F O Q R S, .m1F O Q R T, .m2F O Q S T, .m2T O Q S T, .m2F O R S T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T,
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D G J, .k5 A B D G M, .k5 A B D I J,
  .k5 A B D J M, .k5 A B D K M, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E G J, .k5 A B E G M, .k5 A B E I J
]
private def sp11 : List (OrigSpec) := [
  .k5 A B F G J, .k5 A B F I J, .k5 A B F K M, .k5 A B G I J, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E G J,
  .k5 A D E G M, .k5 A D E I J, .k5 A D E J M, .k5 A D E L Q, .k5 A D F G J, .k5 A D F G Q, .k5 A D F I J, .k5 A D F J M,
  .k5 A D G I J, .k5 A D G J M, .k5 A D G J Q, .k5 A D G J S, .k5 A D G K M, .k5 A D G M R, .k5 A D I K M, .k5 A D I M R,
  .k5 A E F G J, .k5 A E F G M, .k5 A E F I M, .k5 A E F K M, .k5 A E G I J, .k5 A E G M Q, .k5 A E G M R, .k5 A E I K M
]
private def sp12 : List (OrigSpec) := [
  .k5 A F G I J, .k5 A F G J M, .k5 A F I K M, .k5 A F J M R, .k5 A G I J M, .k5 A G I K M, .k5 A G J M R, .k5 A I K M Q,
  .k5 A I K M R, .k5 A J K O R, .k5 B D F G J, .k5 B D F G M, .k5 B D F I J, .k5 B D F J M, .k5 B D G I J, .k5 B D G I K,
  .k5 B D G J M, .k5 B D G J Q, .k5 B D G J R, .k5 B D G J T, .k5 B D G K M, .k5 B D G M R, .k5 B D I J M, .k5 B D I K M,
  .k5 B D J M R, .k5 B E F G J, .k5 B E F G M, .k5 B E F I J, .k5 B E F J M, .k5 B E G J M, .k5 B E G M R, .k5 B E I J M
]
private def sp13 : List (OrigSpec) := [
  .k5 B E I K M, .k5 B E I K R, .k5 B E J M R, .k5 B E L O Q, .k5 B F G J M, .k5 B F G K M, .k5 B F G M R, .k5 B F G Q R,
  .k5 B F I J M, .k5 B F I K M, .k5 B G I K M, .k5 B I K M R, .k5 D E F G J, .k5 D E F G K, .k5 D E F G M, .k5 D E F I J,
  .k5 D E F I K, .k5 D E F I M, .k5 D E F I O, .k5 D E F I R, .k5 D E F J M, .k5 D E F J Q, .k5 D E F J R, .k5 D E F K M,
  .k5 D E F L M, .k5 D E F L O, .k5 D E F M R, .k5 D E F O Q, .k5 D E F O R, .k5 D E G I J, .k5 D E G J L, .k5 D E G J M
]
private def sp14 : List (OrigSpec) := [
  .k5 D E G J Q, .k5 D E G J R, .k5 D E G K M, .k5 D E G M R, .k5 D E I J M, .k5 D E I J R, .k5 D E I K M, .k5 D E I K R,
  .k5 D E I L O, .k5 D E I M Q, .k5 D E I O Q, .k5 D E I O S, .k5 D E J M R, .k5 D E J O Q, .k5 D E J Q R, .k5 D E K M R,
  .k5 D E K O Q, .k5 D E K O R, .k5 D E L M Q, .k5 D E L O Q, .k5 D E L O R, .k5 D E L Q R, .k5 D E L Q S, .k5 D E L Q T,
  .k5 D E O Q R, .k5 D F G I J, .k5 D F G J L, .k5 D F G J M, .k5 D F G J R, .k5 D F G K M, .k5 D F G M R, .k5 D F G O Q
]
private def sp15 : List (OrigSpec) := [
  .k5 D F G O R, .k5 D F G Q R, .k5 D F G R S, .k5 D F I J M, .k5 D F I J R, .k5 D F I K M, .k5 D F I K R, .k5 D F I Q R,
  .k5 D F I R S, .k5 D F J M R, .k5 D F J O Q, .k5 D F J O R, .k5 D F J Q R, .k5 D F J R S, .k5 D F K M R, .k5 D F K O Q,
  .k5 D F K O R, .k5 D F K R S, .k5 D F L M Q, .k5 D F L O Q, .k5 D F L O R, .k5 D F L Q R, .k5 D F M O Q, .k5 D F M O R,
  .k5 D F M Q R, .k5 D G I J M, .k5 D G I J R, .k5 D G I K M, .k5 D G I Q R, .k5 D G I R S, .k5 D G J K O, .k5 D G J M R
]
private def sp16 : List (OrigSpec) := [
  .k5 D G J Q R, .k5 D G J R S, .k5 D G K M R, .k5 D G K O Q, .k5 D G K O R, .k5 D G K Q R, .k5 D G L O Q, .k5 D G M O Q,
  .k5 D G M O R, .k5 D G M Q R, .k5 D G M R S, .k5 D G M R T, .k5 D I J M R, .k5 D I K M Q, .k5 D I K M R, .k5 D I K O R,
  .k5 D I K Q R, .k5 D I K R S, .k5 D I L O Q, .k5 D I L Q R, .k5 D J K O R, .k5 D J M Q R, .k5 E F G I J, .k5 E F G J M,
  .k5 E F G K M, .k5 E F G L O, .k5 E F I J M, .k5 E F I J Q, .k5 E F I K M, .k5 E F I O Q, .k5 E F J K O, .k5 E F J L O
]
private def sp17 : List (OrigSpec) := [
  .k5 E F K M R, .k5 E F K O Q, .k5 E F K O R, .k5 E F L O Q, .k5 E F L O R, .k5 E F L Q R, .k5 E G I J M, .k5 E G I K M,
  .k5 E G J K O, .k5 E G J L O, .k5 E G J L S, .k5 E G J Q R, .k5 E G K M R, .k5 E G K O Q, .k5 E G K O R, .k5 E G K Q R,
  .k5 E G L M Q, .k5 E G L O Q, .k5 E G L O T, .k5 E G L Q R, .k5 E I J R S, .k5 E I K M O, .k5 E I K M Q, .k5 E I K M R,
  .k5 E I K Q R, .k5 E I L O Q, .k5 E I L O R, .k5 E I L Q R, .k5 E I L S T, .k5 E J K O R, .k5 E J K O S, .k5 F G I J M
]
private def sp18 : List (OrigSpec) := [
  .k5 F G I J R, .k5 F G I K M, .k5 F G J K O, .k5 F G J L O, .k5 F G J L S, .k5 F G J M O, .k5 F G J M Q, .k5 F G J M R,
  .k5 F G J O Q, .k5 F G J O R, .k5 F G J Q R, .k5 F G J R S, .k5 F G K M R, .k5 F G K O Q, .k5 F G K O R, .k5 F G L M Q,
  .k5 F G L O Q, .k5 F G L O R, .k5 F G M Q R, .k5 F I J Q R, .k5 F I K L M, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O R,
  .k5 F I K Q R, .k5 F I K R S, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O T, .k5 F I M Q R, .k5 F J K O R, .k5 F J K O S
]
private def sp19 : List (OrigSpec) := [
  .k5 F J M O R, .k5 F J M Q R, .k5 F J M R S, .k5 F J R S T, .k5 F K L O Q, .k5 F K O Q R, .k5 F M Q R T, .k5 F M R S T,
  .k5 G I J M R, .k5 G I J Q R, .k5 G I J R S, .k5 G I K L M, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M R, .k5 G I K O Q,
  .k5 G I K O R, .k5 G I K Q R, .k5 G I K R S, .k5 G I K S T, .k5 G I L O Q, .k5 G I L O R, .k5 G I L Q R, .k5 G I L Q S,
  .k5 G I M Q R, .k5 G I M R S, .k5 G I R S T, .k5 G J K O Q, .k5 G J K O R, .k5 G J K O S, .k5 G J M O Q, .k5 G J M O R
]
private def sp20 : List (OrigSpec) := [
  .k5 G J M Q R, .k5 G J M R S, .k5 G J Q S T, .k5 G J R S T, .k5 G K L O S, .k5 G K L O T, .k5 G K L Q R, .k5 G K M Q R,
  .k5 G K M R S, .k5 G K O Q R, .k5 G K O R T, .k5 G M Q R T, .k5 G M R S T, .k5 I K L M Q, .k5 I K M Q R, .k5 I K R S T,
  .k5 I L O Q R, .k5 I L O S T, .k5 I M R S T, .k5 J K O Q R, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T, .k5 J K Q S T,
  .k5 J K R S T, .k5 J M O Q R, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O Q S T, .k5 K L Q S T, .k5 K L R S T
]
private def sp21 : List (OrigSpec) := [
  .k5 M O Q S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F L, .k6 A B D E F O, .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E F T,
  .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G O, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E K L,
  .k6 A B D E L O, .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E O Q, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q S,
  .k6 A B D E Q T, .k6 A B D E S T, .k6 A B D F I L, .k6 A B D F L O, .k6 A B D F L Q, .k6 A B D G I L, .k6 A B D G K L, .k6 A B D J K L
]
private def sp22 : List (OrigSpec) := [
  .k6 A B E F I L, .k6 A B E F J K, .k6 A B E F K L, .k6 A B E F L O, .k6 A B E F L Q, .k6 A B E F L S, .k6 A B E F L T, .k6 A B E F Q S,
  .k6 A B E G I L, .k6 A B E I K L, .k6 A B E I K O, .k6 A B E I L Q, .k6 A B E I L S, .k6 A B E J K L, .k6 A B E L M O, .k6 A B E L O Q,
  .k6 A B E L O S, .k6 A B E L O T, .k6 A B E L Q S, .k6 A B E L Q T, .k6 A B E L S T, .k6 A B E O Q R, .k6 A B E O S T, .k6 A B F G I L,
  .k6 A B F G I S, .k6 A B F I K L, .k6 A B F I K O, .k6 A B F L M O, .k6 A B F L O Q, .k6 A B F L O S, .k6 A B F L O T, .k6 A B F L Q S
]
private def sp23 : List (OrigSpec) := [
  .k6 A B F L Q T, .k6 A B F L S T, .k6 A B F O Q R, .k6 A B G L M O, .k6 A B G L O Q, .k6 A B G L O S, .k6 A B G L O T, .k6 A B G L Q S,
  .k6 A B G L Q T, .k6 A B G L S T, .k6 A B G O Q R, .k6 A B I L Q S, .k6 A B I L Q T, .k6 A B I L S T, .k6 A B L O Q R, .k6 A B L O S T,
  .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B O Q R S, .k6 A D E F G I, .k6 A D E F G L, .k6 A D E F G O, .k6 A D E F G S, .k6 A D E F G T,
  .k6 A D E F I K, .k6 A D E F I L, .k6 A D E F K L, .k6 A D E F K O, .k6 A D E F L O, .k6 A D E F L Q, .k6 A D E F L S, .k6 A D E F L T
]
private def sp24 : List (OrigSpec) := [
  .k6 A D E F S T, .k6 A D E G I L, .k6 A D E G K L, .k6 A D E G L O, .k6 A D E G L S, .k6 A D E G Q T, .k6 A D E I K L, .k6 A D E I L Q,
  .k6 A D E I L T, .k6 A D E J K L, .k6 A D E K L Q, .k6 A D E L M O, .k6 A D E L O S, .k6 A D E L Q S, .k6 A D E L Q T, .k6 A D E L S T,
  .k6 A D E O S T, .k6 A D E Q S T, .k6 A D F I K L, .k6 A D F I L T, .k6 A D F O S T, .k6 A D I L S T, .k6 A E F I K L, .k6 A E F I K O,
  .k6 A E F J K L, .k6 A E F L M O, .k6 A E F L O Q, .k6 A E F L O S, .k6 A E F L O T, .k6 A E F L Q S, .k6 A E F L Q T, .k6 A E F L R S
]
private def sp25 : List (OrigSpec) := [
  .k6 A E F L S T, .k6 A E G I K L, .k6 A E G J K L, .k6 A E G L S T, .k6 A E I J K L, .k6 A E I K O Q, .k6 A E L O S T, .k6 A E L Q R S,
  .k6 A E O Q R S, .k6 A F G I K L, .k6 A F G I K O, .k6 A F G J K L, .k6 A F I K O Q, .k6 A F L O S T, .k6 A G I K O Q, .k6 A G I K O S,
  .k6 A G I L S T, .k6 A G L O S T, .k6 A I K O S T, .k6 A L O Q R S, .k6 A L O R S T, .k6 A O Q R S T, .k6 B D E F G I, .k6 B D E F G J,
  .k6 B D E F G K, .k6 B D E F G L, .k6 B D E F G O, .k6 B D E F G Q, .k6 B D E F G S, .k6 B D E F G T, .k6 B D E F I L, .k6 B D E F I O
]
private def sp26 : List (OrigSpec) := [
  .k6 B D E F J K, .k6 B D E F K L, .k6 B D E F L O, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F Q S, .k6 B D E G I L,
  .k6 B D E G I O, .k6 B D E G I Q, .k6 B D E G I S, .k6 B D E G K L, .k6 B D E G L O, .k6 B D E G L Q, .k6 B D E G L S, .k6 B D E G L T,
  .k6 B D E G O Q, .k6 B D E G O S, .k6 B D E G Q S, .k6 B D E I K L, .k6 B D E I K O, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I L T,
  .k6 B D E I O Q, .k6 B D E I O S, .k6 B D E J K L, .k6 B D E L M O, .k6 B D E L O Q, .k6 B D E L O S, .k6 B D E L O T, .k6 B D E L Q S
]
private def sp27 : List (OrigSpec) := [
  .k6 B D E L Q T, .k6 B D E L R S, .k6 B D E L S T, .k6 B D E M O T, .k6 B D E Q S T, .k6 B D F G I L, .k6 B D F G I S, .k6 B D F G K L,
  .k6 B D F I K L, .k6 B D F I K O, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I M Q, .k6 B D F I M R, .k6 B D F I O Q,
  .k6 B D F I O S, .k6 B D F J K L, .k6 B D F K L Q, .k6 B D F K L S, .k6 B D F K M Q, .k6 B D F K O Q, .k6 B D F K O S, .k6 B D F K R S,
  .k6 B D F L O Q, .k6 B D F L O S, .k6 B D F L O T, .k6 B D F L Q S, .k6 B D F L R S, .k6 B D F L S T, .k6 B D F O Q R, .k6 B D F Q S T
]
private def sp28 : List (OrigSpec) := [
  .k6 B D G I K L, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I O Q, .k6 B D G J K L, .k6 B D G K L Q, .k6 B D G K L S,
  .k6 B D G K O Q, .k6 B D G K O S, .k6 B D I J K L, .k6 B D I K O Q, .k6 B D I K O S, .k6 B D I K O T, .k6 B D I K R S, .k6 B D L O S T,
  .k6 B D O Q R S, .k6 B E F G I L, .k6 B E F G K L, .k6 B E F I K L, .k6 B E F I K O, .k6 B E F J K L, .k6 B E F K O S, .k6 B E F L M O,
  .k6 B E F L O Q, .k6 B E F L O S, .k6 B E F L O T, .k6 B E F L Q S, .k6 B E F L Q T, .k6 B E F L S T, .k6 B E G I K L, .k6 B E G I K O
]
private def sp29 : List (OrigSpec) := [
  .k6 B E G J K L, .k6 B E G K O Q, .k6 B E I J K L, .k6 B E I K O Q, .k6 B E I K O S, .k6 B E I K R S, .k6 B E I L Q S, .k6 B E L O S T,
  .k6 B E L Q R S, .k6 B E L Q S T, .k6 B E O Q R S, .k6 B F G I K L, .k6 B F G I K O, .k6 B F G J K L, .k6 B F G K O Q, .k6 B F I J K L,
  .k6 B F I K O Q, .k6 B F I K O S, .k6 B F I K R S, .k6 B F I L S T, .k6 B F L O R S, .k6 B F L O S T, .k6 B F L Q R S, .k6 B F O Q R S,
  .k6 B G I K O Q, .k6 B G I K O S, .k6 B G L O R S, .k6 B G L O S T, .k6 B G O Q R S, .k6 B I L Q R S, .k6 B L O Q R S, .k6 B L O R S T
]
private def sp30 : List (OrigSpec) := [
  .k6 B O Q R S T, .k6 D E F G I K, .k6 D F G I K O, .k6 D F G I L T, .k6 D F G J K L, .k6 D F I K O Q, .k6 D F I K R S, .k6 D F J K L Q,
  .k6 D F J K L S, .k6 D F J K L T, .k6 D G I K O Q, .k6 D G I K O S, .k6 D G I K O T, .k6 D L O Q R S, .k6 E F G I K L, .k6 E F G I K O,
  .k6 E F G I L S, .k6 E F G I L T, .k6 E F G J K L, .k6 E F G K L Q, .k6 E F G K L S, .k6 E F G K L T, .k6 E F G K O Q, .k6 E F G O R S,
  .k6 E F G Q S T, .k6 E F I J K L, .k6 E F I K L T, .k6 E F I K O Q, .k6 E F I K O S, .k6 E F I K O T, .k6 E F I K Q S, .k6 E F I K R S
]
private def sp31 : List (OrigSpec) := [
  .k6 E F J K L Q, .k6 E F K Q R S, .k6 E F L O R S, .k6 E F L O S T, .k6 E F L Q R S, .k6 E F O Q R S, .k6 E G I K L T, .k6 E G I K O Q,
  .k6 E G I K O S, .k6 E G I K O T, .k6 E G I K R S, .k6 E G J K L Q, .k6 E G J K L S, .k6 E G J K L T, .k6 E G L O S T, .k6 E I J K L S,
  .k6 E I K O Q T, .k6 E I K O S T, .k6 E I K Q R S, .k6 E I L Q S T, .k6 E I O Q R S, .k6 E I O R S T, .k6 E L O Q R S, .k6 E L O R S T,
  .k6 E L Q R S T, .k6 E M Q R S T, .k6 E O Q R S T, .k6 F G I K L T, .k6 F G I K O Q, .k6 F G I K O S, .k6 F G J K L Q, .k6 F G J K L S
]
private def sp32 : List (OrigSpec) := [
  .k6 F G J K L T, .k6 F G J M R S, .k6 F G L O S T, .k6 F I J K L T, .k6 F I L Q R S, .k6 F I O Q R S, .k6 F L O Q R S, .k6 F L O R S T,
  .k6 F O Q R S T, .k6 G I K O S T, .k6 G I O Q R S, .k6 G L O Q R S, .k6 G L O R S T, .k6 G O Q R S T, .k6 I J K L O Q, .k6 I J K L Q S,
  .k6 I J K L S T, .k6 I J Q R S T, .k6 I M Q R S T, .k6 I O Q R S T, .k6 K M O Q R S, .k6 K M Q R S T, .k6 L O Q R S T, .j44 A G B E D F,
  .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G
]
private def sp33 : List (OrigSpec) := [
  .j44 A I B E F G, .j44 A I B F D E, .j44 A I B F D G, .j44 A I E F B D, .j44 A I E F D G, .j35 A I B D E F, .j35 A I B D E G, .j35 A I E B D F,
  .j35 A I E B D G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I G B D E, .j35 A I G D E F, .j44 A K B D F G, .j44 A K B E D G,
  .j44 A L B E J K, .j44 A L D E J K, .j44 A L D F J K, .j44 A L E F J K, .j44 A L E G J K, .j35 A L B D E F, .j35 A L B D E G, .j35 A L B D E I,
  .j35 A L B F G I, .j35 A L B F G K, .j35 A L B F J K, .j35 A L B G J K, .j35 A L E B D F, .j35 A L E B D G, .j35 A L E D F G, .j35 A L E D G K
]
private def sp34 : List (OrigSpec) := [
  .j35 A L F B D E, .j35 A L G B D E, .j35 A L G D E K, .j44 A O B D I K, .j35 A O B B E I, .j35 A O B B E L, .j35 A O B D E L, .j35 A O B D G K,
  .j35 A O B F G K, .j35 A O L B D E, .j35 A O L B E F, .j35 A O L B E K, .j35 A O L B F K, .j35 A O L B G K, .j35 A O L B I K, .j35 A O L D E I,
  .j35 A O L D F I, .j35 A O L D F K, .j35 A O L D I K, .j35 A O L E F K, .j35 A O L E G K, .j35 A O L E I K, .j35 A O L F I K, .j35 A O L G I K,
  .j35 A Q O B D E, .j35 A Q O B E L, .j35 A Q O B F L, .j35 A Q O B G L, .j35 A Q O D E L, .j35 A Q O D G K, .j35 A Q O E F L, .j35 A Q O F I K
]
private def sp35 : List (OrigSpec) := [
  .j35 A Q O G I K, .j35 B G D D E F, .j44 B I E F D G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B K E F D G, .j44 B K E F D I,
  .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D G K, .j35 B L E D I K, .j35 B L E D J K, .j35 B L E F G I, .j35 B L F D E G,
  .j35 B L F D E I, .j35 B L F D G I, .j35 B L F D G K, .j35 B L F D I K, .j35 B L F E G K, .j35 B L G D E F, .j35 B L G D E K, .j35 B L G D F I,
  .j35 B L G D F K, .j35 B L G D I K, .j35 B L I D F K, .j35 B L I D G K, .j44 B M E K D F, .j44 B M E K D G, .j44 B M E K F G, .j44 B M F I D G
]
private def sp36 : List (OrigSpec) := [
  .j44 B M F K D G, .j44 B M F K E G, .j44 B M G I D F, .j44 B M G K D F, .j44 B M I K D F, .j44 B M I K D G, .j44 B M I K F G, .j44 B O E L D K,
  .j44 B O E L F K, .j35 B O E D F L, .j35 B O E D I K, .j35 B O F D G I, .j35 B O F D I K, .j35 B O G D I K, .j35 B O L D E F, .j35 B O L D E G,
  .j35 B O L D E I, .j35 B O L D E K, .j35 B O L D E L, .j35 B O L D E M, .j35 B O L D F I, .j35 B O L D F K, .j35 B O L D G I, .j35 B O L D G K,
  .j35 B O L D G M, .j35 B O L D I K, .j35 B O L E F K, .j35 B O L E G K, .j35 B O L E I K, .j35 B O L F G K, .j35 B O L F I K, .j35 B O L G I K
]
private def sp37 : List (OrigSpec) := [
  .j35 B Q L D F K, .j35 B Q L D K O, .j35 B Q L I K O, .j35 B Q O D E F, .j35 B Q O D E I, .j35 B Q O D E L, .j35 B Q O D F K, .j35 B Q O D F L,
  .j35 B Q O D G I, .j35 B Q O D I K, .j35 B Q O D K M, .j35 B Q O E F K, .j35 B Q O E F L, .j35 B Q O E I K, .j35 B Q O E K M, .j35 B Q O F I K,
  .j35 B Q O G I K, .j44 B R E J O Q, .j44 D J E F F G, .j44 D K E F G I, .j44 D K E F G J, .j44 D K E F I J, .j44 D L E F G I, .j44 D L E F G K,
  .j44 D L E F J K, .j44 D L E G J K, .j35 D L E F G I, .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K
]
private def sp38 : List (OrigSpec) := [
  .j35 D L E I J K, .j35 D L F G J K, .j44 D M E I F G, .j44 D M E I F J, .j44 D M E K F J, .j44 D M E K G J, .j44 D M F K G J, .j44 D M G K F J,
  .j44 D M I K F J, .j44 D M I K G J, .j44 D O E L G K, .j44 D O E L I K, .j44 D O E L J M, .j44 D O E L K M, .j35 D O L F I K, .j35 D O L F I M,
  .j35 D O L G I K, .j44 D Q E K G M, .j44 D Q E L F M, .j44 D Q E L G M, .j44 D Q E L I M, .j44 D Q E L J K, .j44 D Q E L J M, .j44 D Q E M I J,
  .j44 D Q E O F G, .j44 D Q E O G J, .j44 D Q E O G M, .j44 D Q E O I J, .j44 D Q E O I K, .j44 D Q E O I M, .j44 D Q E O J M, .j44 D Q F K G M
]
private def sp39 : List (OrigSpec) := [
  .j44 D Q F O G M, .j44 D Q I K F M, .j44 D Q K O J M, .j44 D Q L O F M, .j35 D Q E G K O, .j35 D Q E I K O, .j35 D Q F J K L, .j35 D Q O G K M,
  .j44 D R E J G M, .j44 D R E O I K, .j44 D R E Q I K, .j44 D R F I G M, .j44 D R F K G M, .j44 D R I K F M, .j44 D R I K G M, .j44 D R K M F J,
  .j44 D R K M I J, .j44 D R K O F M, .j35 D S E I K O, .j44 E L F G J K, .j35 E L F F J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K,
  .j35 E L G F I K, .j35 E L G F J K, .j35 E L G G I K, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L K G I K, .j44 E M F K G J
]
private def sp40 : List (OrigSpec) := [
  .j44 E M G K F J, .j44 E M I K F G, .j44 E M I K F J, .j44 E M I K G J, .j44 E O F L G K, .j44 E O F L G M, .j44 E O F L I K, .j44 E O G L F K,
  .j44 E O G L F M, .j44 E O G L I K, .j44 E O I L F K, .j44 E O I L G I, .j44 E O I L G K, .j44 E O I L G M, .j35 E O F G I K, .j35 E O G F I M,
  .j35 E O L F G I, .j35 E O L F G K, .j35 E O L F G M, .j35 E O L F I K, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L G I K, .j44 E Q F L I K,
  .j44 E Q F O G J, .j44 E Q F O G M, .j44 E Q F O I K, .j44 E Q F O J M, .j44 E Q G L J M, .j44 E Q G L K O, .j44 E Q G O F J, .j44 E Q G O F M
]
private def sp41 : List (OrigSpec) := [
  .j44 E Q G O I K, .j44 E Q G O J M, .j44 E Q I O F G, .j44 E Q I O F J, .j44 E Q I O F M, .j44 E Q I O G J, .j44 E Q I O G M, .j44 E Q L M F I,
  .j44 E Q L M F J, .j44 E Q L M G I, .j44 E Q L M G J, .j44 E Q L M I J, .j44 E Q L O F G, .j44 E Q L O F J, .j44 E Q L O F M, .j44 E Q L O G J,
  .j44 E Q L O G K, .j44 E Q L O G M, .j44 E Q L O I J, .j44 E Q L O I K, .j44 E Q L O I M, .j44 E Q L O J M, .j35 E Q F G K O, .j35 E Q F I K O,
  .j35 E Q G F K L, .j35 E Q G F K O, .j35 E Q G I K O, .j35 E Q L F G I, .j35 E Q L F G K, .j35 E Q L F G M, .j35 E Q L F G O, .j35 E Q L F I K
]
private def sp42 : List (OrigSpec) := [
  .j35 E Q L F I M, .j35 E Q L F J L, .j35 E Q L F J O, .j35 E Q L F K M, .j35 E Q L F K O, .j35 E Q L G I K, .j35 E Q L G J M, .j35 E Q L G J O,
  .j35 E Q L G K O, .j35 E Q L I K O, .j35 E Q L J K L, .j35 E Q O F I K, .j35 E Q O F K M, .j35 E Q O G I K, .j35 E Q O G J M, .j35 E Q O G K M,
  .j35 E Q O I K O, .j44 E R I K G M, .j44 E R I K O Q, .j44 E R I O F G, .j44 E R I O F I, .j44 E R I O F J, .j44 E R I O G J, .j44 E R I O J M,
  .j44 E R I Q F G, .j44 E R L O I K, .j44 E R L O O Q, .j44 E R L Q F G, .j44 E R L Q F I, .j44 E R L Q F J, .j44 E R L Q F K, .j44 E R L Q F M
]
private def sp43 : List (OrigSpec) := [
  .j44 E R L Q G I, .j44 E R L Q G J, .j44 E R L Q G M, .j44 E R L Q I K, .j35 E R L F G I, .j44 E S F L K O, .j44 E S F O J R, .j44 E S G L K O,
  .j44 E S L Q J R, .j35 E S F G K O, .j35 E S F I K O, .j35 E S F I K R, .j35 E S G I K O, .j35 E S G I K R, .j35 E S L F G O, .j35 E S L F G R,
  .j35 E S L F J O, .j35 E S L F J Q, .j35 E S L F K L, .j35 E S L F K O, .j35 E S L F K R, .j35 E S L F Q R, .j35 E S L G J O, .j35 E S L G K O,
  .j35 E S L I K O, .j35 E S L I K R, .j35 E S L J K L, .j35 E S L J M R, .j35 E S L K M R, .j35 E S L K Q R, .j35 E S L O Q R, .j35 E S O F K R
]
private def sp44 : List (OrigSpec) := [
  .j35 E S O F L O, .j35 E S Q F K R, .j35 E S Q F L Q, .j35 E S Q I K R, .j35 E S Q L O R, .j35 E T F G K L, .j35 E T F L O S, .j35 E T G I M O,
  .j35 E T G J K L, .j35 E T G L O S, .j35 E T L F L S, .j35 E T L I O S, .j35 E T O F L O, .j35 E T O Q R S, .j35 E T Q F L O, .j35 E T Q O R S,
  .j35 E T S F L O, .j35 E T S O Q R, .j44 F L G J J K, .j35 F L I G J K, .j35 F L K G J K, .j44 F M I K G J, .j44 F O G L I K, .j44 F O I L G K,
  .j44 F O I L I K, .j44 F O I L J M, .j35 F O L G I K, .j35 F O L G J M, .j35 F O L I J M, .j44 F Q G O I K, .j44 F Q G O K M, .j44 F Q I K G M
]
private def sp45 : List (OrigSpec) := [
  .j44 F Q I K J M, .j44 F Q I L K O, .j44 F Q I O G J, .j44 F Q I O G M, .j44 F Q I O J M, .j44 F Q K O G M, .j44 F Q K O J M, .j44 F Q L M G I,
  .j44 F Q L M G J, .j44 F Q L O G J, .j44 F Q L O G M, .j44 F Q L O I J, .j44 F Q L O I K, .j44 F Q L O I M, .j44 F Q L O J M, .j44 F Q L O K M,
  .j35 F Q G I K O, .j35 F Q L G J M, .j35 F Q L G K O, .j35 F Q L I J M, .j35 F Q L I K O, .j35 F Q L J K L, .j35 F Q L J M O, .j35 F Q O G I K,
  .j35 F Q O G J M, .j35 F Q O G K M, .j44 F R I K G M, .j44 F R I K J M, .j44 F R I O G M, .j44 F R I O J M, .j44 F R K M G I, .j44 F R K M G J
]
private def sp46 : List (OrigSpec) := [
  .j44 F R K O G M, .j44 F R K O I K, .j44 F R K O J M, .j44 F R K Q G J, .j44 F R K Q G M, .j44 F R K Q I M, .j44 F R K Q J M, .j44 F R L O G J,
  .j44 F R L O I K, .j44 F R L O I M, .j44 F R L Q G J, .j44 F R L Q G M, .j44 F R L Q I J, .j44 F R L Q J M, .j35 F R L G J M, .j44 F S G L M R,
  .j44 F S G M M R, .j44 F S I L M R, .j44 F S I O M R, .j44 F S K O M R, .j44 F S K Q I R, .j44 F S K Q J R, .j44 F S L O I R, .j44 F S L Q G J,
  .j35 F S G I K O, .j35 F S L G K O, .j35 F S L G K R, .j35 F S L G M R, .j35 F S L I K O, .j35 F S L I K R, .j35 F S L I M R, .j35 F S L J K L
]
private def sp47 : List (OrigSpec) := [
  .j35 F S L J Q R, .j35 F S L K M R, .j35 F S L O Q R, .j35 F S Q G K O, .j35 F S Q I L Q, .j35 F S Q L O R, .j44 F T L O G J, .j35 F T G J K L,
  .j35 F T G L O S, .j35 F T L I O S, .j35 F T L J K L, .j44 G O I L J M, .j44 G O K L I K, .j44 G Q I K J M, .j44 G Q I L K O, .j44 G Q I L M O,
  .j44 G Q I O J M, .j44 G Q K O J M, .j44 G Q L O I K, .j44 G Q L O I M, .j44 G Q L O K M, .j35 G Q I J K L, .j35 G Q I J M O, .j35 G Q L I K O,
  .j35 G Q O I K O, .j44 G R I K J M, .j44 G R I O J M, .j44 G R K O J M, .j44 G S I L K O, .j44 G S I L M R, .j44 G S I O M R, .j44 G S I O Q R
]
private def sp48 : List (OrigSpec) := [
  .j44 G S K O M R, .j44 G S K O Q R, .j44 G S K Q J R, .j44 G S O Q M R, .j35 G S I J K L, .j35 G S L I K O, .j35 G S L I K R, .j35 G S L K M R,
  .j35 G S L O Q R, .j35 G S O I K O, .j35 G S Q I K O, .j35 G S Q L O R, .j44 G T O Q R S, .j44 G T O S Q R, .j35 G T L I O S, .j35 G T Q L O S,
  .j35 I O L J K L, .j44 I Q K M K O, .j44 I Q L O J K, .j44 I Q L O J M, .j35 I Q L J K L, .j44 I R K O J M, .j44 I R K Q J M, .j44 I R L O J K,
  .j44 I R L O J M, .j44 I R L Q J M, .j44 I S L O J R, .j44 I S L O K Q, .j44 I S L O K R, .j44 I S L O Q R, .j44 I S L Q K R, .j44 I S L Q O R
]
private def sp49 : List (OrigSpec) := [
  .j35 I S L J K L, .j35 I S L J M R, .j35 I S L J Q R, .j35 I S L K O Q, .j35 I S L K Q R, .j35 I S L M Q R, .j35 I S L O Q R, .j35 I S O J K L,
  .j44 I T K M M O, .j44 I T L O R S, .j44 I T L Q R S, .j44 I T L S K L, .j44 I T L S Q R, .j35 I T L J K L, .j35 I T L K O Q, .j35 I T L K O S,
  .j35 I T L K Q S, .j35 I T L O R S, .j35 I T L Q R S, .j44 J Q K O K L, .j44 J R K O K L, .j44 J R K O M Q, .j44 J R K O O Q, .j44 J S K O M R,
  .j44 J S K O Q R, .j44 J S L O M R, .j44 J S L O Q R, .j44 J S L Q M R, .j44 J S O Q M R, .j44 J T K O R S, .j44 J T L O R S, .j44 J T L Q R S
]
private def sp50 : List (OrigSpec) := [
  .j44 J T L S Q R, .j44 J T O Q R S, .j44 J T O S Q R, .j44 K S L O M Q, .j44 K S L O M R, .j44 K S L O Q R, .j44 K S L Q M R, .j44 K S L Q Q R,
  .j35 K S L M O Q, .j35 K S L M Q R, .j44 K T L O Q R, .j44 K T L O Q S, .j44 K T L O R S, .j44 K T L Q R S, .j44 K T L S M R, .j44 K T L S Q R,
  .j35 K T L M O R, .j35 K T L M R S, .j35 K T L Q R S, .j35 K T O Q R S, .j35 L S O M Q R, .j35 L S Q O Q R, .j35 L S R O Q R, .j44 L T Q S O R,
  .j35 L T O O R S, .j35 L T O Q R S, .j35 L T Q O R S, .j35 L T S O Q R, .j35 M T O Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))))) (.node (.node (.node (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))) (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30)))) (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37))))) (.node (.node (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43)))) (.node (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k B A I,k F A K,k F D B,k F D F,k I I O,k B G Q,k A A R,k B A G,k B L I,k D B Q,k D F G,k D J Q,k B G O,k B B A,k A M D,k E I D,k E F B,k I E J,k A M M,k B R K,k I F J,k B E R,k E J D,k G L I,k D J K,k E L Q,k E T K,k F S I,k B Q Q,k B I I,k D O Q]), ([N D E F,N E F J,N E F I,P D E G],[k A A D,k B O S,k A E J,k A O F,k F Q B]),
  ([P G I K,P D E F,P F G I,P E G I],[k A A A,k A A B,k A A K,k A A S,k B A I,k A A R,k B A G,k G M L,k G A F,k E G B]), ([N L O Q,P A D E,P D E I,P R S T,P D E F,P F I K,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k D J M,k D F K,k D L T,k E B G,k E B J,k F J T,k E F F,k E Q T,k I E Q,k I I B,k D F J,k F O S,k G O O,k F E A,k E A O,k D S R,k F I L,k I I K,k D E F]),
  ([P F L O,P L O Q,P D E I,P A B F,P R S T],[k A A I,k A A K,k A A O,k D S O,k F B I,k F J T,k D F L]), ([N E G J,N D E G,P D E I,P D E F,P F I K,N G I K,N A B D,P R S T],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A F Q,k B J I,k B Q R,k D J T,k A S J,k A F O,k I I T,k A T K,k A S I,k B I F,k F D G,k B R B,k D M D,k E O T,k G Q E,k F E A,k E A Q,k I J A,k D E E,k G B E,k I I L,k D B E,k D S T,k F K B]),
  ([P E G J,P F I K,P R S T,N G I K,P D E F],[k A A B,k A A G,k A A K,k A A L,k A A Q,k D J T,k D K O,k E T Q,k G A G,k I I B,k E G B,k E G D,k D K A,k G Q E,k G O O,k D M D,k F D G]), ([P F I K,P D E I,P R S T,P D E F,N G I K,N A B D],[k A A I,k A A K,k A A O,k A A Q,k A A S,k I J D,k D J T,k D E I,k I J B,k E G I,k F J E,k D K F,k F M R,k E Q S]),
  ([P E F I,P D E F,N A B D,P R S T,P F G K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A D D,k E F R,k D I R,k D K O,k D I L,k D I M,k G M I,k A R J,k E F T,k E K A,k A T L,k G M D,k F D G,k I I L,k D B E,k D E R,k A R I,k A T K,k A I A,k A J T,k D L K,k E G A,k E G M,k B I F,k D E B,k B J I,k F K M,k G O A,k F E F,k D T O]), ([P L O Q,P B D G,P D G I,P R S T,P E I K,P A D E,P D E F,N E I J,P F I K],[k A A G,k A A I,k A A L,k A A O,k A A S,k A B L,k F D G,k A A R,k A B K,k D M D,k E O D,k G Q E,k B I S,k E A Q,k A B D,k G B G,k D S O,k F B I,k F K A,k D K F]),
  ([P D E F,N G I K,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k D F Q,k A S J,k D A M,k D E I,k D G A,k E I L,k A S I,k E F G,k D D J,k I J F,k D D O,k I J D,k I J E,k A F O,k A L D,k B R G,k B I F,k B J K,k A B L,k I J G,k A B K,k D K E,k D L T,k E L D,k F K A,k E F F,k E Q T,k I E Q,k I I B,k D K A,k F O Q,k G O O,k B I S,k E A O,k A B D,k G D I,k F I L]), ([P F I K,P I K Q,N E I J,N B O Q,P D G I,P B D G,N D E F,N L O Q,N E O Q,P B D F],[k A A I,k A A S,k G O O,k G G M,k D K E,k A E T,k F J B,k F Q G,k B R G,k D R D,k F O Q,k B I S]),
  ([N L O T,P I K Q,N B O Q,N E I J,P B E L,N A O Q,P E F G,N I Q R,N D F G,N G I S,P R S T],[k A A G,k A A I,k A A K,k A A S,k I I K,k I E K,k A T J,k B T B,k G I J,k G I M,k F O E,k F I K,k B R G,k B I S,k F O Q]), ([N L O Q,N E G J,N A B D,N G I K,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I I Q,k I J I,k A L E,k B G S,k D K E,k D L T,k D F Q,k A S J,k D A M,k D E I,k D G A,k B G R,k E F F,k E Q T,k F A L,k E I L,k E G I,k A F O,k A G E,k B Q S,k B I F,k B I I,k A S G,k E L D,k F J L,k F O J,k I D D,k I E Q,k I F B,k D J A,k I I B,k A T G,k D K A,k A T F,k F O K,k F R J,k B I B,k E J F,k I J J,k B T A,k G M F,k B O O,k E M A,k E S J,k G E O,k A T I,k I J K,k D S A,k B I O,k B I S,k G B B,k F O Q]),
  ([P F G K,P E I K,N F I K,P R S T,P A B E,P L O Q,P B D G,P E F G],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A O J,k F D G,k D I I,k D K O,k B O L,k D M D,k A T L,k A D Q,k E S G,k G G K,k A T K,k E L M,k D B E,k E S D,k F J M,k D R S,k D S D,k I G Q,k I I L,k D D A,k G I K]), ([N D E I,N F I K,P R S T,N G K M,N A B D,P F G I,P K M R,P L O Q,N G I O,N E G J,P E G I],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A F M,k A L D,k F D G,k D I I,k D I R,k B R G,k B T F,k A F Q,k B Q S,k D M D,k A M D,k A E Q,k A F O,k G M F,k E O D,k F A F,k B I F,k B O O,k B I S,k I A L,k I J M,k B S Q,k D G R,k F J D,k E L J,k B I B,k E R K,k F R I,k I I A,k D J B])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P D F J,P G K O,N G I O,P E G I,P R S T,N E G J,P K O Q,P D E I,P K M R,N D G K,N G K M],[k A A B,k A A K,k A A L,k A A O,k A A Q,k F R I,k D F Q,k D I R,k E I L,k E R K,k A F A,k I I A,k G A O,k D J B,k E I F,k E I I,k G T R,k I F A,k E G I,k I A L,k B Q S]), ([N F G K,P E F K,N G K M,N D E F,P E G I,P R S T,P K O Q,P F G I,N A B D,N G I O,N E G J,P D E I,P K M R],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k B S Q,k D F Q,k D G R,k D I R,k E I L,k A R J,k A F O,k A R I,k B I F,k E L J,k I J Q,k B I B,k E J F,k D K F,k G T R,k I I L,k E I F,k G A O,k G B L,k G B O,k B J G,k B T T,k B R B,k F K L,k F E G,k D T O]),
  ([N F I K,N E G J,N G I K,N A B D,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k I J I,k I J L,k A L E,k D I E,k B D D,k B G Q,k D F Q,k D I I,k A Q J,k A S J,k D A M,k D E I,k D G A,k D I G,k F D G,k D E K,k B G O,k E I L,k A Q I,k A S I,k B F A,k D M D,k A T K,k A F O,k A G E,k B Q I,k D I J,k B I F,k B I I,k B B E,k E L M,k E L E,k I J O,k A D G,k E I D,k E I J,k I J R,k A K B,k E G M,k B J I,k B Q S,k G M F,k B O O,k E M B,k E S F,k E S G,k G A M,k I I A,k A T T,k I A M,k A E E,k E B I,k E B J,k A T S,k D J B,k I E R,k I E S,k I F A,k F R J,k G B B,k B A A,k G I D,k B I B,k B I O,k A S S,k E J I,k B S T,k B T B,k A T J,k I B O,k I E L,k G F R,k D S D]), ([N E G J,N G I K,N A B D,P R S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I J I,k I J L,k I J S,k A L E,k D D E,k D F Q,k D J T,k D A M,k F D G,k F Q J,k E I L,k D M D,k A F O,k E R F,k E S M,k G Q E,k B I F,k A E R,k F J B,k B R G,k D R E,k E O D,k B I S]),
  ([P B E F,P F I M,P R S T,P I M R,P E F L,P F L Q,P L O Q],[k A A O,k E M O,k E M J,k I I L,k G R K]), ([P F I K,P E L Q,P R S T,P L O Q,P I M R,N A B D,P D G I,N D E F,P K O Q],[k A A B,k A A L,k A A O,k A A Q,k A A S,k D D E,k D K O,k A A R,k F Q J,k E R F,k E S M,k G Q E,k B I A,k B J F,k B Q A,k I K A,k F J B,k B I F,k F Q S,k F R A,k E B R,k E K J,k I I L,k G R K]),
  ([P D E L,N F I K,P E I K,N K L Q,P R S T,P E L Q,P L O Q],[k A A K,k A A O,k E I O,k E I T,k I G Q,k I I L,k D I K,k G I K]), ([N L Q T,N D F G,N B E I,P D F I,N F L O,P L O Q,P B D F,N J K S,N D E L,N K L Q,P R S T],[k A A B,k A A I,k A A L,k A A O,k A A Q,k I G Q,k I I L,k D K O,k B D Q,k B S E,k D I M,k F Q S,k F J J,k D B A,k D R S,k G R I,k F D R,k B J O]),
  ([N A B E,N D F G,N B E I,P D F I,N B E F],[k A A B,k A A L,k A A Q,k F D R,k B I L,k D K O,k B J O,k E S B]), ([P E I K,P I O Q,P R S T,N K L Q,N G K M,P F G I,N D E F,N A B D,P I M R,P D G I,P K O Q],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k B E K,k B G Q,k D I R,k D K O,k A A R,k B G O,k E E F,k E O D,k G G K,k F A A,k I K B,k B D M,k B L B,k B O K,k B T F,k I K D,k A B R,k A E A,k F Q Q,k F Q S,k B I B,k B I F,k E J S,k F J D,k A R B,k B S Q,k I K F,k I K E,k I J M,k D S D,k B K J,k F J J,k G M D]),
  ([N D F J,N E L Q,P R S T,P E F J,N O Q T,N F J R],[k A A L,k A A Q,k B T Q,k B D L,k I G A,k B D K,k G G B,k B T M]), ([N E L Q,N O Q T,P R S T,P E G J,N G J R,N A B D,P E F J,N F J R],[k A A B,k A A L,k A A Q,k I K I,k B D L,k D I R,k D K O,k B D K,k E K A,k B G T,k E R E,k D G K,k D G M,k G G I,k I G A]),
  ([P K O Q,P E G J,P R S T,N A B D,N D E F,N M R S,N G K M,P F G I,P I M R,P D G I,P I K Q],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k B B E,k B A J,k D F Q,k D I R,k D K O,k A A R,k E I L,k E T M,k G A Q,k I K G,k B R G,k G B D,k A E T,k A G J,k E I F,k E I I,k E I J,k D L A,k B A M,k I E R,k I F A,k G I E,k G I G,k G I I,k A R G,k B J L,k B Q O,k A K O,k G Q Q,k B Q E,k G I F,k I K J,k E B R,k I F S,k B T Q,k D G M,k E K A,k E R E,k B G T]), ([P D F J,P E G J,P R S T,N L O Q,N B O Q,N A B D],[k A A B,k A A G,k A A K,k A A L,k A A Q,k B D D,k B D L,k D I R,k D K O,k E K A,k E R K,k F Q Q,k B G T,k I I B,k F O F,k E R E,k B D O,k D G L,k G E S,k E I R,k I F R,k I I K,k D G M,k G J A]),
  ([N F G J,N E L Q,P R S T,P I K Q,N B O Q,N E O Q,N A B D,P E G J,P D G I,P F G K,N L O Q,N D E F,P F G I],[k A A A,k A A G,k A A I,k A A S,k A J T,k I K L,k B O O,k B A J,k D K E,k A I A,k B I B,k A J Q,k F D A,k B I F,k E J F,k G F S,k B T O,k F J L,k B J O,k B S M,k B S O,k B T F,k G E Q,k G B D,k G J A,k F O Q,k I I K,k F D R,k D S A]), ([P L O T,P E L O,P D G I,P G I L,P A B E,N A B D],[k A A B,k A A K,k A A L,k A A Q,k D S A,k E I R,k D K O,k F J L,k F Q S,k B I F])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P E L O,P A B E,N E L Q,P R S T,N G I K,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A O B,k I J I,k I J T,k I B T,k B D D,k D K O,k D A M,k D J R,k D K E,k D L T,k E T Q,k I K O,k E Q T,k I I A,k I F R,k I G O,k I I K,k I K L,k D K B,k B S F,k B I B,k B T Q,k G J D,k A F E,k G I Q,k G B D,k F O I,k B Q E,k D L A,k G R Q]), ([N E L O,N L O Q,N M Q R,N D E F,P E G J,P F J Q,P E F O,P I K Q],[k A A S,k G E Q,k A K S,k G F D,k B Q E,k G B D,k G O R,k D K T]),
  ([P A B E,N G I K,P R S T,N A B D],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I I Q,k A A T,k I J I,k I J T,k B D L,k D K O,k A S J,k D A M,k D G A,k D J R,k E T Q,k A S I,k I I A,k I I B,k D K K,k B D O,k D K A,k I K K,k D M D,k E F F,k E Q T,k F B J,k F D G,k B Q M,k D K E,k I K L,k B T O,k I K R,k I K Q,k F I K,k F I O,k F J L,k F Q S,k B I F]), ([N E F J,N L Q S,N B O Q,P E F L,P G J S,N A B E,P E G J],[k B I O,k A J T,k F O O,k G S I]),
  ([P E L Q,N E O Q,P I K Q,N D F G,N A B E,N B O Q,P E F L,P E G J,P D G I,P Q S T,N I L Q],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A M I,k F O F,k B L K,k D I R,k D K O,k F O E,k F E T,k F Q S,k B R G,k E O K,k F O Q,k F D S,k B K D,k I K T,k E M F,k B I M,k I K F,k G G M,k B T F]), ([N D G J,P E G J,N E L Q,P R S T,P E F L,P B E F,N L O Q,P F G J],[k A A B,k A A G,k A A L,k A A Q,k B D D,k D A R,k B D L,k E T Q,k I I B,k B D O,k D A T,k G O K,k E M L,k I F R,k I I K,k D B A,k G J A]),
  ([N G I K,N A B D,P R S T],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I J I,k I J T,k I K S,k B G S,k D D E,k D I R,k D K O,k A S J,k D A M,k D G A,k D J R,k B G R,k F Q J,k E T Q,k A S I,k I I A,k I I B,k D K K,k D K A,k I K K,k D M D,k E Q T,k F A L,k F D D,k F D G,k B B Q,k D K E,k I K L,k B I B,k E J F,k B S Q,k I L A,k I K M,k E S B,k B I L,k E M F,k I L B,k B Q E,k F Q E,k F O M,k A Q O,k G R G,k A Q Q,k D L A,k G M F]), ([P D G J,N E L Q,N D F I,P R S T,P G I K,P E G I,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k G G F,k A S F,k A I T,k A A R,k F Q S,k F R A,k A G T,k B B F,k E R O,k G D G,k I I S,k D M D,k I F Q,k E I R,k E Q T,k D J L,k I E K,k I I K,k F O I,k B T J,k G R O,k G I O,k B O S]),
  ([P B E F,N D E F,P E G J,P R S T,N E L Q,N L O Q,N D G J],[k A A B,k A A L,k A A Q,k D A R,k D I R,k G A G,k E M F,k I L B,k A J T]), ([N E L Q,P E G J,P R S T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I L D,k B A I,k A L F,k D K O,k A A R,k B A G,k G G F,k E M T,k E T Q,k G A G,k E T I,k E T K,k G D G,k I I B,k D M D,k I F Q,k A O B,k D B T,k D I J,k E Q T,k I K L,k B I B,k E J J,k I L E,k A I S,k D B A,k B I I,k G J A,k F J O,k I I K,k D S A,k E I R,k A F I,k I L F,k B I L,k B I M,k E R R,k E S K,k B S K,k B J R,k F D I]),
  ([N B E F,N B E G,N A B E,N D F I,P G I K],[k A A A,k A A B,k A A D,k A A S,k B I L,k B I M,k A A R,k E S K,k E R S,k B J R,k B S K,k F D I]), ([P E G J,N A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I L D,k I L G,k B A I,k A L F,k D K O,k I F E,k A A R,k F A J,k B A G,k E M T,k G A G,k E T I,k E T K,k G D G,k B E M,k A L A,k D M D,k I F Q,k E F F,k E Q T,k F A G,k F A L,k F O D,k F O F,k I K L,k G G Q,k F Q S,k F Q T,k B I B,k D B T,k D I J,k D B A,k B I I,k E J J,k F J O,k F I K,k I L I,k A D T,k F O O,k B O O,k G R L]),
  ([P K O Q,P D E F,P G I K],[k A A D,k A A K,k A A S,k A A R,k E Q J,k F A O,k F J F,k D D G,k D D O,k E F M,k G O T]), ([P E F L,N I K Q,P D E F,N E I J,P R S T,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I L K,k B A I,k E G B,k E G F,k F K F,k D I R,k A A R,k D M D,k B A G,k G T L,k G M L,k E F F,k F D G,k I I B,k B S K,k D D G,k D F J,k A E I,k E F K,k E I D,k D G T,k B J K,k E G O,k F D L,k D T G,k F I M,k I I K,k D F D]),
  ([P E F G,N I K Q,N A O Q,P D E F,N E I J,P B D I,P R S T,P F I K,N E F L],[k A A A,k A A B,k A A G,k A A K,k A A S,k A K D,k A K F,k A Q D,k B A I,k E F Q,k A A R,k B A G,k G T I,k G M G,k I I B,k D B T,k D F J,k F K K,k E I D,k B J K,k F D L,k D T G,k F I M,k I I K,k D F D]), ([N I K Q,P D E F,N E I J,P B D I,P G I K,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k I L K,k I L L,k B A I,k D M D,k B A G,k E F F,k F D G,k G A F,k D E D,k D F K,k B Q Q,k A K J,k D D O,k I L M,k D D G,k E O M,k F A M,k I I B,k D B T,k D F J,k F K D,k E I D,k B J K,k F D J,k D S R,k F I L,k I I K,k D E F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E F,P G I K,N E I J,P B D I,P R S T],[k A A D,k A A G,k A A K,k A A L,k A A S,k I L K,k I L O,k D M D,k E Q T,k F B J,k F B Q,k F O T,k G Q I,k F J F,k D D G,k D D O,k E F L,k G M Q]), ([P F I K,P E F I,P R S T,P I K Q],[k A A G,k A A L,k A A S,k G G M,k A A R,k F A L,k E S M,k D M D]),
  ([N L O Q,P D F I,P R S T,N A B D,P I K Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I I Q,k I L D,k I L J,k D I L,k D L T,k D F Q,k I A B,k A L E,k E F F,k E Q T,k F A L,k E I L,k F I T,k F O T,k G G Q,k A G E,k B L E,k B J D,k B Q Q,k B I I,k I D D,k E G O,k F O K,k D J A,k F R J,k B I B,k F K I,k D T G,k F I M,k I I K,k D F D]), ([N L O T,P L O Q,P A B G,P D F I,P B D F,N E G L],[k A A I,k D F B,k D I O,k D T E,k F K I]),
  ([P B G L,N F G L,P R S T,P G L Q,P A B G,P L O T],[k A A O,k D T J,k D T G,k I I L,k D I A]), ([N F I K,P I K Q,N A B D,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I L D,k I L J,k D F Q,k D I I,k D I R,k A Q J,k B A S,k B T F,k A L E,k E I L,k A R J,k A Q I,k A R A,k I L S,k A G E,k A R I,k F D G,k B I I,k D M D,k I L Q,k E Q J,k E T I,k I A I,k B Q I,k B Q J,k B J D,k B Q Q,k E G Q,k A K E,k G A K,k A F A,k B I B,k I L T,k I M A,k F K I,k F K J,k D I M,k B T T,k F B O,k G B I]),
  ([P I K Q,N A B D,P R S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I L D,k I L J,k I M B,k D F Q,k A A R,k A L E,k I L R,k E I L,k A K G,k A G E,k B I I,k I L Q,k I I R,k B Q Q,k E T I,k G G Q,k D M D,k F A L]), ([N E F I,P I J R,P R S T,P B D I,N I K Q,N E G J,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k B A I,k A L E,k I B T,k D D E,k A A R,k B A G,k A K G,k I L O,k B B F,k A E T,k B O S,k F Q J,k I I R,k D M D,k A E S,k A O F,k F B D,k B Q Q,k B Q T,k B R A,k E F F,k E Q T,k F D G,k A D O,k I I B,k E M R,k G D G,k G O K,k D B T,k G R D,k B I Q,k F J O,k F O G,k D R D,k D S A,k F I K,k F J I,k I G O,k I I K,k D A A,k G I R]),
  ([P E G I,P B E L,N A O Q,N E G J,N L Q R,P G I R,P G I K],[k A A S,k G I T,k A A R,k F I K,k E M S,k B I Q]), ([N L O T,N A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I I Q,k I L D,k I L J,k I M D,k B A I,k B G S,k I I K,k I B T,k I E K,k B D D,k I I J,k D F Q,k A A R,k D L R,k A L E,k B A G,k D L F,k I G L,k I F R,k E I L,k B B F,k D B T,k D F J,k D I J,k D F E,k A F O,k A G E,k D M D,k E I D,k B I F,k B I I,k B F F,k E F F,k B J K,k B R E,k E K T,k F J O,k I M E,k I D D,k B J T,k D A Q,k G A J,k D J A,k I M F,k B Q Q,k A F T,k E B B,k E B D,k F I O,k D E S,k I A E,k G I O,k F I Q,k B T J,k F R I,k E J J,k B I B]),
  ([P F I K,P D E G,P L O T,P E F I],[k A A A,k A A B,k A A K,k A A S,k B A I,k A A R,k B A G,k G D D,k G A J,k E I R,k A F T]), ([N F I K,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I M B,k D I R,k B T F,k D I J,k B F A,k I I B,k F D G,k E R K,k I E Q,k D I L,k B I B,k E J O]),
  ([N A B D,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I L D,k I L J,k I M D,k I M G,k I M J,k B A I,k D F Q,k A A R,k A L E,k B A G,k E I L,k A F O,k A G E,k B I F,k B I I,k E K T,k D A L,k I M E,k E S L,k G D D,k I M I,k I I B,k B Q Q,k D B T,k E M R,k F J O,k B I Q,k D S A]), ([P E F I,N I K Q,P F I K,P E G I,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A S,k I M K,k B A I,k E S K,k A A R,k B A G,k E D I,k E S Q,k G D D,k I I D,k D O T,k D K A,k F Q O,k E E A,k F Q R,k B L O,k B L R,k F D M,k F D K,k B S K,k E R R]),
  ([P G I K,N A O Q,P R S T,N E F G,P F G I,P E G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I M K,k I I S,k B A I,k D D E,k A A R,k B A G,k F Q J,k E O O,k G D G,k G M L,k D O T,k F Q R,k B L R,k A D K,k F D K,k D Q M,k E D O,k F I R,k I I K,k D A F]), ([N I K Q,P F I K,P E G I,P R S T],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I I Q,k I M K,k I M L,k D K O,k A A R,k D L R,k D O J,k A J M,k A J O,k A T L,k B B F,k A O I,k A T K,k D M D,k E F F,k F B J,k I M M,k G Q K,k D K A,k B R B,k I I B,k F A T,k G L F,k B O O,k D O I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E I K,N E F Q,P R S T,P I K Q,N E F O],[k A A G,k A A L,k A A S,k G D L,k A A R,k F B J,k G F I,k D M D]), ([P D E I,P F I K,P R S T],[k A A I,k A A K,k A A O,k A A S,k I M K,k A A R,k D O R,k F E L,k D F L,k F I G,k E F E]),
  ([P D E F,P I K Q,P R S T,P E I K],[k A A K,k I M D,k D O E,k D O F,k I M Q]), ([P L O T,N E O Q,P I K Q,P A B D,N E F I,P E F L,P F L O],[k A A K,k A A S,k E D O,k G L O,k F E D,k D Q G,k B M I,k F S O]),
  ([P O Q R,N G I K,P I K Q,P R S T,P F I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I L D,k I L R,k I M R,k E F F,k F A L,k F D G,k I B T,k D K O,k D A M,k D E I,k B R G,k F I J,k F I S,k D K E,k G O O,k A J M,k G F D,k I M S,k F E M,k D O T,k B O O,k F Q G,k F Q S,k I M T,k B M B,k I G O,k I I K,k D K B,k G R L,k F I R,k F E D,k B M I,k F S O,k F T L,k D Q G,k G L Q]), ([N L O T,N D E O,P R S T,P K O Q,N E F I,P E F L,P L O Q,N G I K,P F G J,P G J T],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k I M G,k G T G,k F B R,k D J T,k E D L,k I G O,k F E D,k D K B,k B M I,k F T F,k F T K,k D Q J,k G L S]),
  ([P D I K,P G J R,P F G J,P E F L,P L O T,P R S T,N D E L,P K O Q],[k A A K,k A A O,k A A S,k I M K,k A A R,k F R M,k F T F,k F A I,k D Q J,k G R I,k G L R]), ([N G I K,P F G J,P R S T,P F I K,P I K Q],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I L D,k I M R,k I L R,k I O A,k D D E,k D J T,k D K O,k D A M,k B R G,k D L T,k D M D,k I M S,k E E F,k E O T,k G G K,k G G T,k G Q E,k F Q J,k F E J,k D Q A,k D Q E,k F Q S,k B M B,k B M D,k I O B,k I O D,k B M I,k A D M,k F E D,k D Q O,k E D L,k E D R,k D A E,k I I L]),
  ([P F I K,P E G I,P R S T],[k A A G,k A A L,k A A S,k I M O,k I M R,k A A R,k I L R,k B R G,k A J M,k I M S,k B O O,k I O E,k E T I,k G G Q,k D M D,k F A L]), ([P O Q R,P I K Q,P E G I,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I M D,k I O F,k F A L,k F D G,k D K O,k B T F,k G G Q,k D F K,k D I L,k D K E,k D A M,k D G A,k D O R,k D Q L,k D Q Q,k B R G,k G F D,k D O T,k F Q L,k F Q S,k B L L,k B L T,k G M F]),
  ([P F G J,P K O Q,P A B D,N F I K],[k A A B,k A A K,k A A L,k A A Q,k A A S,k D I I,k D K O,k B T F,k D D O,k G M F,k E O Q,k G M D,k A K M,k D Q L,k A K L,k A D K,k D O R,k B L T,k B R G,k F Q S,k G G K,k D Q A]), ([P E I K,P F G I,P R S T,N G K M,N F G J,P D G I,P D F I,P K O Q],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I M K,k B D D,k A A R,k D G D,k E E F,k G G K,k A T K,k F E I,k F E J,k D Q A,k B L L,k B M E,k F Q L,k F Q M,k D K F,k D G R,k F A I,k F R L]),
  ([P K O Q,N D E G,P R S T],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k I M K,k B Q Q,k D K O,k A A R,k I O F,k A T L,k E T I,k B T F,k D D O,k I O I,k A T K,k A S J,k D A M,k D G A,k D O B,k A S I,k B O O,k B R B,k I O J,k B R G,k D O R,k G A M,k G B O,k D G R]), ([N D E G,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k I M K,k I O K,k B A I,k B Q Q,k D K O,k D M D,k B A G,k I O F,k F D G,k I O G,k B T F,k D I L,k D K E,k D I J,k D Q L,k I I B,k E T G,k F A T,k I E Q,k D G A,k B L L,k E R D]),
  ([P O Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I M K,k I O L,k B A I,k F B Q,k F D G,k D F Q,k D K O,k D O J,k D O K,k D O L,k D O Q,k F D O,k B A G,k D F K,k D E I,k G L J,k E E M,k D O R,k E E K,k I I B,k A O F,k B R G,k D D G,k G D T,k D O A,k D I J,k B O S,k G A J]), ([P R S T],[k A A K,k A A L,k A A S,k I M K,k I O L,k I O M,k A A R,k D O J,k D O M,k D M D,k D E I,k G F L,k E E R,k B R G,k F E O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P G I K,P L O Q,P A G I],[k A A G,k A A L,k A A S,k A A R,k E E R,k F I I,k D M D,k E F D]), ([N F I K,N E F G,P A B D,P G J M],[k A A K,k A A S,k D D O,k G M F,k D O B,k B O O]),
  ([P D E I,P A B D],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k D O R,k F E L,k F E O,k D K O,k A A R,k D F K,k A T L,k G A Q,k I O Q,k A T K,k A S J,k D E I,k A S I,k D O J,k B Q S,k B R B,k G B O,k D G R,k G A M,k I O R,k E E O,k F I G,k D L K,k E F D]), ([P A E F,P M R S,P K M R,N D E F,P F K O,N A L O,P E F L,P L S T],[k F I D,k E D T,k B Q I,k G T A]),
  ([N J M Q,P I M Q,P O Q R,P A B D,N E F I,P K M R,P F K O,P L O Q,N M Q R],[k A A G,k A A K,k A A S,k I O O,k I O S,k B E E,k D M L,k E F D,k F A G,k F B G,k A A R,k B R G,k D M O,k I I M,k F G K,k G B G,k D O D,k B Q A,k I O T,k F E D,k B M I,k F I B,k F R M,k D Q B,k D Q D,k G K R,k G L L,k F S Q,k G S R,k B K I]), ([P L O Q,N E F G,P O Q R,P K M R,N G I M,P K M Q,P A B D,P D G I,P F I K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k B F F,k I O S,k E F D,k F A G,k F B G,k D K O,k A A R,k B F E,k B R G,k F G K,k A Q M,k F I G,k G D D,k G B G,k A Q L,k F E M,k D O D,k E T E,k B O O,k B O S,k F A S,k I G K,k D K J,k I Q A,k G Q A,k G Q D,k B L T,k F Q E,k F Q S,k F I D,k D Q B,k F E D,k G K D,k G K R,k B M G,k I F J,k F S M,k D J K]),
  ([P E F I,P E F L,N L O Q,P F G J,N G I K,P A B D,P F I K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k D K E,k I B T,k B D L,k D J T,k D K O,k D A M,k D J R,k D M J,k E S O,k G D D,k D Q Q,k E S S,k D M F,k D O T,k F Q S,k B L T,k B M A,k I A K,k G O K,k D M O,k E T D,k I G E]), ([N A E F,N E F G,P O Q R,P A B D,P F I K,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I O O,k B K J,k I B T,k B L K,k D J T,k D K O,k A S J,k D A M,k D J Q,k D J R,k F F D,k F A S,k I Q B,k I G K,k I Q D,k D K J,k B K L,k F E D,k F E E,k G O Q,k B M I,k A K T,k E T B,k A K S,k E T F,k D O T,k F Q S,k F Q T,k B K A,k B M G,k G Q J,k I D J,k D M L,k D M O,k I G E,k E T D,k G K T,k D M F,k D Q F,k G A B,k D Q K,k G L T,k G M A,k I G L,k F S O,k D K A]),
  ([P E F L,N B D G,P A B D,P K M R,P A E F,N L O Q,N G I M,P K M Q,N E F I,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k I O O,k I B T,k D O D,k D K O,k I F E,k B O O,k B Q A,k D M S,k F A S,k E D S,k I G K,k D K J,k G O Q,k A K T,k E D M,k A K S,k I G E,k D O T,k D M O,k F Q S,k G R R,k B L T]), ([N E F G,P F I K,N G I K,P A B D,P O Q R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k I Q E,k D J M,k I B T,k A B B,k B D L,k D J T,k D K O,k A S J,k B O L,k D A M,k D J Q,k D J R,k B R G,k E D G,k D M J,k I Q B,k D R K,k D K E,k A E D,k D Q Q,k I Q F,k D E D,k F Q G,k G A G,k D O G,k D O I,k B M Q,k G J L,k G J M,k D M F,k I A K,k D M O,k I G E,k E E Q,k G L G,k F F T,k B S D]),
  ([P F I K,P O Q R,N G I K,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k A O K,k I Q G,k I B T,k B D L,k D D E,k D J T,k D K O,k D E I,k D J R,k D O A,k D M J,k A T L,k E S B,k A J M,k F Q J,k A T K,k E S O,k E S S,k G D D,k D M F,k D O T,k F A G,k F Q M,k B L L,k B S M,k I A K,k D M O,k I G E,k E E G,k E T D,k F F O,k D A D]), ([N D E L,N B D F,N F I K,N B D G,P F G I,P G I L],[k A A B,k A A L,k A A Q,k A A S,k F Q L,k D K O,k B L L,k F Q S,k G M F,k B L T]),
  ([N L O Q,N F I K,P A B D,P F G I,P K M Q,P D G I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k A Q E,k D I E,k D F K,k D I L,k D K E,k A B B,k D I I,k A Q J,k B T F,k D D O,k B R G,k A L T,k A Q G,k D Q Q,k D Q L,k A K I,k A M D,k D R K,k D O S,k I Q J,k D O T,k D Q B,k D Q D,k G F D,k G K B,k G K J,k D I J,k I G K,k D M F,k I F J,k G K Q,k D I Q,k G L M,k D I D,k G F E,k G F B,k B M S,k I D D,k B E B,k D K T,k D M O,k G M F,k I O R,k B L L,k G B T,k F R B,k I A R,k D I B,k B M F,k F S A]), ([P G J M,N E O Q,N D E O,N B D G,N E L S,N I O S,N E L O,N B D F,N G I K,P A B D,N F I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k I O O,k B S J,k B L S,k I O S,k I O R,k I E I,k A B B,k B D B,k D I I,k D G A,k D I F,k D I G,k G M F,k B R M,k G B T,k I G K,k I Q K,k B L L,k A M B,k I A L,k I A S,k E F D,k F S J,k D M O,k F G M,k B O I,k G K O,k I A R,k F K R,k B M F,k D I B,k F S L]),
  ([P D E L,P O Q R,P A B D,N G I K],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k I Q I,k D O T,k D Q B,k D Q D,k B D L,k D D E,k D F Q,k D J T,k D K O,k D A M,k D G A,k D J Q,k B R G,k B T F,k G K R,k D M J,k D Q S,k G K L,k I Q K,k A M D,k G K J,k G K K,k I G K,k E F D,k D M F,k I F J,k F G K,k F I F,k G L M,k F E I,k F E J,k I Q L,k B L T,k D K T,k F S K,k F S R,k D G L,k B M J,k E R E,k I F I,k B L M,k D L O,k G Q L]), ([N K O Q,N G I K,P A B D],[k A A B,k A A G,k A A L,k A A S,k D J S,k I O S,k D K M,k D M D,k A S J,k D A M,k D G A,k D J Q,k B R G,k A T L,k I Q I,k I Q M,k A S I,k A T K,k B T F,k I Q K,k F Q S,k E F D,k F A G,k F I F,k F E I,k F E J,k B L T,k B M E,k G M F,k F R L,k B L L,k D G Q,k F Q M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N F G J,P D G K,P A B D,P K O Q,N B D G,P F G I],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I O S,k A O E,k B D D,k A A R,k B R G,k D G D,k E E F,k G F I,k G G K,k A T K,k D O F,k D Q A,k B O S,k E S M,k B T F,k F E I,k B L L,k I Q J,k F Q M,k D K F,k D G R,k F R L,k F T E,k G L E,k D Q I]), ([N E Q S,P G J M,N G I K,N K L Q,P E I K,P F L Q,P E F L],[k A A L,k A A Q,k A A S,k I O O,k G L B,k B D L,k D J R,k D M J,k I G G,k G L D,k D M O,k I A K]),
  ([N G I K,P A B D],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k I Q O,k D D E,k D J T,k D K O,k A S J,k D A M,k D G A,k D J R,k B R G,k A S I,k E E F,k G F I,k G G K,k F E J,k D O F,k D Q A,k B M E,k F Q J,k F Q S,k I Q Q,k B L T,k F A R,k I O I,k E S M,k G Q E,k I Q R,k D Q I,k F T E,k F T F,k I A M,k B M I,k D M O,k F E D,k I G G,k E D Q]), ([P F G J,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k I Q S,k B A I,k A O G,k I B T,k D K O,k A A R,k B R G,k B A G,k E E M,k E O Q,k E S B,k B B A,k F A O,k F A Q,k G M L,k G T O,k F D O,k B B O,k D M D,k D M F,k B Q Q,k A L G,k G A F,k G B R,k G D G,k E T D,k E T F,k D O T,k I G F,k G Q I,k F Q R,k B L R,k D A K,k A D K,k D Q R,k F D K,k I D G,k D Q M,k A D A,k E D K,k D M O,k E E J,k D A B,k I G E,k I I E,k D B B,k D L R,k G G S]),
  ([P F G I,P A B D],[k A A D,k A A K,k A A S,k I Q S,k I Q T,k A A R,k E E L,k E R S,k F D O,k B O O,k B Q Q,k I I S]), ([P F I K,N D E L,P A B D],[k A A A,k A A B,k A A D,k A A K,k I Q S,k I Q T,k I R A,k B A I,k A O F,k B S K,k D D G,k B A G,k D O A,k F Q O,k B O S,k B L O,k G A J,k F D M,k A F T,k E E A,k B Q Q]),
  ([P E G I,N F I K,P B D G,P A B D,N D F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k I O O,k I Q S,k I R A,k D I E,k I B T,k B D L,k D I I,k D I G,k B S K,k E E A,k G A L,k D M J,k E T I,k E T J,k G D G,k F D M,k E T L,k D M D,k D M F,k B L Q,k F A G,k G Q M,k D M O,k I G E,k E E G,k E T R,k F F Q,k D B G]), ([N D E L,P B D G,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k I R B,k I B T,k A B B,k B D L,k D I R,k A A R,k B R G,k B O K,k D I G,k D M J,k F Q Q,k D R L,k I R D,k A E A,k B Q Q,k A F T,k D O M,k D O O,k D O Q,k G A K,k G B K,k G F L,k G J O,k G J Q,k B M O,k D M D,k D M F,k G Q M,k F B M,k D M O,k B S D,k I G E,k G L K]),
  ([P D E L,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I O S,k I Q S,k I Q T,k I R A,k I B T,k A B B,k D O T,k D Q B,k F G A,k B D L,k D I R,k A A R,k B R G,k A O F,k D D G,k D M J,k G D G,k D R L,k G K J,k D O A,k G K K,k B Q Q,k D M F,k B O S,k D O K,k A E B,k G D D,k G A K,k G B K,k D I G,k B M O,k E F A,k G Q M,k I G E,k D M O]), ([P A B D],[k A A A,k A A B,k A A D,k I Q S,k I R F,k B A I,k I R E,k B A G,k B L R,k F Q R]),
  ([N M R S,N E G L,P D F I,P B D F,P A D E,P E F I,P G I K,P I J M],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k I O O,k B G F,k B G D,k D I R,k D M B,k D M O,k B G G,k B G E,k G A K,k E J R,k I D J,k B E E,k B E A,k A Q I,k I D D,k I O Q,k F E Q,k B Q E,k B Q I,k G M K,k G R B,k F K I,k G B I,k E Q L]), ([P J M R,N E F J,P A D E,P E F I,P B D F,P D F I,P G I K,P I J M,P M R S],[k A A I,k A A L,k A A Q,k I E A,k I F I,k B D L,k I D F,k E J M,k B D K,k E E S,k B D T,k F E Q,k G M K,k B Q E]),
  ([P G L O,P K O S,P E F K,P D E G,P B D F,P D F I,P L O S,P A B G],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D T F,k D I R,k F K I,k A R J,k D I L,k D I M,k A R I,k F B M,k I B M,k F K J,k D M D,k E I B,k B T T,k G F K]), ([P K O S,P E F K,P E J M,P G I K,P K M Q,P B D F,N E G L,P D E G,P D F I,P K M R,P M R S,P E K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k G J I,k I B T,k D I R,k A A R,k I G E,k A R J,k E Q K,k I B L,k A R I,k B J D,k E I B,k I R K,k G F J,k D F A,k G B I,k I G G,k B T T,k E K D,k F K J,k I G K,k D T I,k D T K,k G D O,k G D Q,k D M L,k D J F,k I I M]),
  ([P A B G,P L O Q,P D F M,P B D F,P G I K,P K M R,P M R S,P B G L,P L Q S,P L S T],[k A A G,k A A L,k A A S,k D T I,k D T K,k A A R,k I B I,k A S M,k I A I,k F L D,k A S L,k D M D,k F G Q,k E F D]), ([N G L O,N D E F,P B D F,P K M R,P M R S,N E G L,P G I K,N K O S,P E F K],[k A A B,k A A D,k A A G,k A A L,k A A Q,k A A S,k D F A,k D F B,k G B I,k D I S,k D M F,k B E Q,k A A R,k B T T,k G S D,k A R J,k B F O,k B Q L,k A R I,k G B J,k E K B,k F K J,k D A I,k I G G,k I R M,k B J D,k E Q J,k F M S,k D J F,k E Q R])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N D E F,P D E G,P B D F,P D F I,P K M R,P M R S,N E G L,P G I K,P E J M,P K M Q,P E K O,N F K M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k B Q I,k I B T,k D I R,k I R L,k I G E,k A R J,k G A K,k D M F,k I R O,k A R I,k B J G,k E Q M,k I B S,k F K I,k F K J,k E B F,k D I L,k B T T,k F B M,k G F K,k D M D]), ([P D E F,P E F G,P G I K,P A D E,P E F I],[k A A I,k E A K,k F E Q,k D I L,k I O Q]),
  ([P E G I,P L O S,P D F I,P B D F,P G I K],[k A A G,k A A I,k A A L,k A A S,k A A R,k E T I,k E T J,k G D G,k D M D,k D M F,k F A G,k E O I,k D I L,k F J J]), ([P M R S,P E F I,P D F I,P G I K,P K M R,P K M Q,N F K M,N D E L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k I R G,k B A I,k I B T,k B L K,k D D E,k D F Q,k D I R,k B A G,k I G E,k F F A,k A J L,k E I L,k F Q Q,k F Q R,k A J K,k B I B,k A G S,k D A K,k A G L,k I R S,k A J R,k B S A,k B Q Q,k I R R,k A F T,k G A K,k I R Q,k I R J,k B R O]),
  ([N F I K,N D E L,P G I K],[k A A B,k A A D,k A A I,k A A L,k A A Q,k A A S,k I O O,k I R G,k A O J,k B L K,k D I R,k I F E,k A Q J,k B T F,k D D O,k D I F,k D I G,k A O L,k F F A,k F Q Q,k D M S,k A Q I,k D F S,k B I B,k I R T,k D M O,k I R I,k I D J,k A F T,k B F K,k B Q Q,k I R S]), ([P E G I,P L O Q,P G I K],[k A A G,k A A L,k A A S,k A A R,k E T I,k G D G,k D M D,k F A G]),
  ([N M R S,N D E L,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k I O O,k I S A,k B A I,k B G F,k D I R,k D M E,k A A R,k D M O,k B A G,k B G G,k F Q R,k B E E,k D A K,k I D D,k I D J,k I S B,k B F M,k B Q Q,k A F T,k I M I,k G A K,k I I R,k A F D,k I L K,k D M D,k F B G,k F B M,k G M L,k G M G,k B S K,k A I E]), ([P L O Q,N E F L,P F I K,P G I K,P O Q R],[k A A D,k A A G,k A A S,k F B G,k F B M,k A A R,k G M G,k G M L,k A K F,k D D G]),
  ([P E F G,N E G L,P O Q R,P B D I,P M R S,P F L O,P F I K,P D E F,P A D E],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A S,k E A F,k E A G,k E A I,k F D L,k B A I,k I B T,k A A R,k B A G,k A R O,k B B A,k G S J,k E A M,k B B O,k D M F,k G T J,k I G E,k D B R,k D D T,k F K K,k F L Q,k D T D,k D T L,k D E T,k G M R,k I I E,k D L R]), ([P D E G,N D E L,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k I R G,k A F R,k A F T,k I S A,k I S D,k B A I,k F Q T,k I B T,k B L K,k D F Q,k D I R,k A A R,k B A G,k B I I,k F F A,k G A K,k B B A,k G T O,k G A J,k B B O,k A J I,k I I R,k A F D,k A F I,k I L K,k D M D,k I S E,k D A D,k D B G,k I S F,k D D G,k G A D,k A O I,k E O M,k F A Q,k F D J,k D M F,k F B B,k I G E,k D B B,k D B R,k F K D,k F L O,k D S M,k D T B,k D A B,k G Q K,k I I E,k D L R]),
  ([N L M Q,P F G I,P G I K,N D E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A S,k I R G,k B S B,k I S G,k A S F,k F Q T,k B E I,k D L Q,k A A R,k B Q Q,k F Q S,k B I I,k B E G,k E R R,k B B A,k F A Q,k G A F,k I I S,k D B Q,k B B O,k I F J,k B O O,k F J O,k D A T,k D R R,k G O J,k B I L,k E M I]), ([N E F G,N D E L,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A S,k I R G,k I S A,k I S D,k I S G,k A S F,k B A I,k F Q T,k D D G,k I B T,k A A R,k B Q Q,k F Q S,k B A G,k B I I,k A O I,k I S I,k A S M,k F A O,k F A Q,k G M L,k G B R,k I I S,k B I F,k F Q R,k G A F,k G A R,k A S L,k D M D,k D M F,k B O O,k B J T,k D A L,k A G M,k E T F,k E T D,k I D L,k I G E,k I I E,k D B A,k B R S,k D B R,k D L R,k G Q S,k F L L,k G Q K,k E O L,k D B B,k G G O,k F G I,k F J G,k E A B,k D R D,k F O R,k F E S]),
  ([N K M R,P L M Q,P E G K,P O Q R,P O S T,P E L O,P B D I,N F G K],[k A A A,k A A B,k A A G,k A A S,k D G O,k B A I,k D B R,k A A R,k B A G,k F L L,k F J O,k E O L,k E O I,k G G S,k I I E,k D L R]), ([P L O S,P D F G,P A D F,N L O Q,P O S T,P E L O,P E G L],[k E E G,k E T R,k F F R,k D G T]),
  ([N D E L,P G I K],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A Q,k A A S,k I R G,k I S A,k I S D,k I S G,k I S J,k A S F,k B A I,k F Q T,k I B T,k D D E,k D I R,k A A R,k B Q Q,k E S B,k B A G,k B I I,k F Q K,k F Q Q,k B B A,k E R S,k G T O,k A J M,k A L I,k E M S,k E T I,k E T J,k G D G,k I S B,k A O F,k F Q O,k B I B,k B B O,k B S K,k E M D,k D M D,k D M F,k B J R,k E J I,k I L I,k I S L,k I G E,k D B R,k I S K,k F J O,k B S B,k D R R]), ([P F G I,P B F L,P A D E,N L M Q,P G I Q,P G I K],[k A A D,k A A E,k A A I,k A A S,k G O I,k I S I,k D L Q,k A A R,k E O M,k B B A,k B B O,k D S M,k E B M,k F D J,k G E K,k B Q Q])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N L O S,N L M Q,P G I K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k I S M,k B E I,k D L Q,k I D Q,k B D D,k D F Q,k A A R,k B E G,k I F L,k E I L,k B B A,k D B Q,k D F G,k D I F,k D J K,k B B O,k E I D,k E I M,k G E M,k A G E,k B J K,k B R F,k B I I,k I D L,k F K D,k F K K,k D J D,k D L D,k A R M,k A T Q,k G E J,k G E L,k A F A,k A F O,k B I B,k B I F,k E J J,k E K T,k B T I,k D A O,k G E I,k G E K,k I S O,k B Q Q,k D D G,k I I R,k E A E,k F D L,k D G S,k D T D]), ([N L M Q,P G I K],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k I S M,k I S Q,k B E I,k D L Q,k D F Q,k A A R,k E I Q,k B E G,k E I L,k B B A,k G D G,k D B Q,k D F G,k D I F,k B B O,k A L F,k B Q Q,k E I D,k G D D,k B F D,k A F O,k A L E,k A I S,k A K G,k B J K,k B I I,k I I R,k E L O,k F K D,k F M K,k D M F,k D T S,k E Q F,k F F F,k D E D]),
  ([P G L O,N F L O,P D E F,P L O S,P O S T,P O Q R],[k A A G,k A A K,k E Q M,k F B M,k F K F,k D E D]), ([P E F G,P O S T,P G I K,P L O S,P D E F],[k A A G,k A A K,k A A L,k A A S,k I L K,k E F K,k E F Q,k A A R,k D M D,k G T J,k I S S,k D G T,k G M G,k E Q R,k D D O,k F M S,k F J F]),
  ([P O S T,P L O S,P G I K,P D E F],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I S M,k I L K,k I S T,k D F Q,k A A R,k E I Q,k D M D,k D D G,k G A D,k G D G,k G M L,k F B B,k B Q Q,k E Q F,k F B G,k F J S,k D F A]), ([P K O S,P D E F,P G I K],[k A A D,k A A K,k A A S,k A A R,k E Q K,k F A Q,k F J F,k D D G,k D D O,k E F O,k G S J]),
  ([P E F G,P D E F,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k E R A,k I L K,k I S R,k I T B,k A S F,k I B T,k E F L,k F J A,k D I R,k I F E,k A A R,k D F S,k D M D,k D M F,k E L F,k A R J,k D M S,k I S T,k A I S,k A R I,k B F K,k I I E,k B I I,k E G A,k I D J,k D L R,k D M O,k I G E,k D B R,k D D T,k F L Q,k G M R,k E Q O]), ([P D E F,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k I L K,k I S R,k I T B,k I T D,k I B T,k D F Q,k I F E,k A A R,k D M D,k D M F,k D D G,k E I L,k D M S,k G T O,k I T A,k A O L,k G M L,k I I S,k B F K,k I I E,k E G B,k B Q Q,k D E G,k D L R,k G A I,k E G M,k I D J,k A G E,k D M O,k B I I,k I G E,k D B R,k D E O,k F L O,k G Q K,k E Q I]),
  ([P F K M,P D G K,N B O Q,P K M Q,P F L O,N K M R,P G I K,P B D I,P D I K,P B D F],[k A A D,k A A K,k I S M,k I T E,k E K E,k F O F,k A F J,k A F B,k G G D,k B R S,k F J I,k F Q D,k F O R,k D R D,k B J T,k F E S]), ([N K M R,P B D I,N L O S,N B O Q,P F G I,P F G J,P G I K,N D F I,N L O Q,N G K M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A S,k I O O,k I S M,k I S Q,k I T E,k A D O,k D B B,k D L J,k E L L,k I B T,k B D D,k D B R,k A A R,k I I E,k A F E,k I F K,k G M L,k D L I,k D B O,k E K L,k I G D,k I T F,k I D D,k B T R,k G Q R,k G Q S,k D M M,k F O G,k D K L,k D L D,k I G M,k I D L,k G S E,k B T E,k B Q D,k E S K]),
  ([N M R S,N E O S,P G I K,P B D F,N B O Q,N K Q R,P F G M,N L O R],[k A A A,k A A B,k A A D,k A A I,k I O O,k I R G,k I T E,k B A I,k I D I,k D L O,k D M O,k B A G,k D M J,k G R E,k I D J,k F O G,k D A K,k E K T,k F Q D,k B I G,k G K S,k F T O]), ([N E F G,N L O S,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I O O,k I R G,k I S J,k I S Q,k I T E,k B A I,k D D G,k D M A,k I B T,k B F L,k D I R,k A A R,k I I E,k A E O,k A F E,k B J E,k B O O,k B O Q,k B O R,k B A G,k I G F,k E R B,k F A O,k F A Q,k G M L,k D L R,k B Q Q,k A O J,k B G T,k D M D,k A I O,k I G D,k G D G,k I S B,k E J J,k E K A,k E K L,k E K R,k A G O,k F G G,k G Q K,k E B T,k E A B,k F O F,k I T I,k I F I,k I G E,k D J J,k I T G,k I D D,k B I I,k D M M,k A I G,k F Q F,k I G M,k E S K,k G G D,k B Q D,k B T R,k G Q R,k F O G,k D K L,k G S E]),
  ([P D I J,P O Q R,P K M Q,P A F G,P G K O,N K M R,P I J R],[k A A D,k A A G,k A A L,k A A Q,k A A S,k I R G,k F T T,k A I S,k D D E,k B L J,k A A R,k A J D,k F G D,k E L T,k F T I,k D G O,k F E R,k F G J,k F O L,k E A B]), ([N A B O,N K M R,P L M Q,P O S T,P E L O,P O Q R,P B D I,P A F G,P G K O,P D E L],[k A A D,k A A K,k A A L,k A A Q,k A A S,k F G J,k F G G,k D F Q,k D F I,k A A R,k I S K,k E I E,k A L L,k B J K,k A L E]),
  ([N L O S,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k I O O,k I R G,k I S M,k I S Q,k I T E,k I T J,k A S F,k B A I,k D M A,k I B T,k B F L,k A A R,k I I E,k E S B,k B A G,k D L E,k A S M,k E R S,k D L R,k A O F,k A S L,k B K T,k B S K,k D F S,k D F T,k B O S,k I D J,k I D L,k D M O,k D J D,k I G E,k B O M,k D F I,k D I G,k E S M,k G A J,k G D D,k D M D,k E I O,k I T K,k B I I,k A D S,k I T L,k E A B,k F O L,k F T S,k B I B,k E J I,k D G O,k I S K,k I A E,k A L G,k E G O,k B Q Q]), ([P J M Q,P F J Q,P A E G,P L S T,P O Q R,N D E F,N I O Q,P D F I,P B D F,P D E G,P I J M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k I D D,k D I R,k E Q R,k E K A,k F L S,k F M E,k G O E,k B J S,k B Q E,k A B M,k G A K,k G D R,k E B E,k I B J])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P E G L,P B D F,P G I K,P O S T,P O Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I S M,k I T E,k I T M,k B G J,k I B T,k D I R,k A A R,k A D J,k A F S,k A F E,k B F Q,k E I Q,k E T R,k B F G,k E K A,k A S M,k B B A,k F B K,k G T O,k A D R,k E K K,k B F O,k G D G,k F B L,k B E L,k I F J,k G M L,k B K O,k B Q Q,k D E G,k B T O,k A O G,k E E D,k E G M,k E G S,k A O F,k I B J,k I B R,k B O S,k G D D,k G D E,k B T F,k D I F,k D I G,k I T O,k I G K,k A R K,k B E B,k D I Q,k D M O,k I B I,k G A T,k B J G,k F F G,k D T S,k F L S,k F M E,k F M S,k G S B,k B J D,k B Q L,k G D S,k D A J,k F L B,k I R M,k I A D]), ([P B D F,P O S T,P G I K,P O Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I S M,k I T E,k I T M,k I T Q,k B A I,k B F B,k B L K,k D F Q,k D I R,k A A R,k B F Q,k E I Q,k A G A,k B A G,k F F E,k A M R,k E I L,k G A K,k A S M,k B B A,k F B K,k B F O,k A L Q,k G D G,k A M Q,k B J G,k B Q F,k I I R,k F B L,k I F J,k D E G,k G A J,k G B S,k B R R,k B T F,k D I F,k D I G,k A Q I,k I R I,k I T O,k B Q I,k A M T,k I R O,k I R Q,k E F A,k B R T,k F G B]),
  ([P M R S,N M Q R,P O Q R,P I J M,P D E G,P E F J,P K M R,N G L S,N K O S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k I B I,k I B J,k I B T,k D F R,k D I S,k D K Q,k D M F,k I F I,k I G E,k E I L,k A T L,k B R O,k A T K,k E G M,k G A T,k B L D,k D J A,k F F L,k G E A,k D T S,k F L S]), ([P O S T,P O Q R,P G I K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k I S M,k I T M,k I T R,k B D L,k D F Q,k D I R,k A A R,k A D J,k B F Q,k E I Q,k B I A,k B I B,k B I E,k D M J,k E I L,k F B K,k E L S,k B F O,k G D G,k E R J,k A F A,k I F J,k F R R,k F R T,k E J B,k B K O,k B Q Q,k D E G,k G A K,k B R R,k D I F,k D I G,k A I T,k E E D,k A K R,k I G K,k A I S,k I B G,k G K F,k I T S,k B I I,k D J I,k A S D,k F T Q,k F T D,k F M K,k E Q R]),
  ([P O Q R,P G I K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I R G,k I S M,k I T E,k I T M,k I T T,k B F B,k D F Q,k D I R,k A A R,k E I Q,k D M F,k E I L,k A R J,k A S M,k B B A,k G D G,k B B K,k E Q K,k E R M,k F A Q,k I B F,k I B K,k A R I,k F B L,k B Q Q,k B B J,k B J D,k A I T,k A O G,k E G R,k E I A,k A I S,k A O F,k G A K,k B I I,k B O S,k A F A,k B Q E,k E L O,k E S O,k G B S,k B I B,k D B Q,k B T F,k A Q I,k E J T,k B Q I,k G O E,k I R K,k D F A,k G B I,k B T S,k E K D,k F K J,k I G K,k D T K,k D M L,k I I M]), ([P G I K],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k I R G,k I S M,k I T E,k I T M,k J A A,k D F Q,k D I R,k A A R,k E I Q,k D M D,k A M R,k E I L,k B B A,k G D G,k E Q J,k E R L,k F A O,k I A I,k I A J,k I D A,k A M Q,k B Q Q,k D E G,k B J D,k A I T,k A O G,k E G Q,k E G T,k A I S,k A O F,k G A K,k B I I,k B O S,k A F A,k B J G,k E L M,k E S M,k G B S,k B I B,k D B R,k B T F,k A Q I,k I R I,k I R J,k B R O,k I R Q,k B S A,k E B L,k F K G,k I G G,k D T I]),
  ([P D E G,P K O Q],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k B D L,k D F Q,k D I R,k D K O,k A A R,k A S J,k D A M,k D E I,k D G A,k D J R,k B D K,k E I L,k A R J,k A T L,k A S I,k A F L,k E G I,k E G K,k F J E,k A R I,k A T K,k I A F,k E O T,k E G M,k A Q J,k B T F,k D E R,k A Q I,k G T R,k E I F,k G A O,k A F A,k B I B,k E J L,k G M I,k D D J,k E F G,k B J G,k B Q E,k B Q I,k F E G,k G M K,k G B L,k B D T,k B T T,k D M O,k F K L,k I G G,k D T M]), ([P F G K,P E I L,P K O Q,P G M R,P M R S,P E F G,P B E L,P L Q S,N E F J,P B D F],[k A A B,k A A Q,k A A S,k J A D,k E S G,k A J S,k A A R,k A T T,k B Q R,k A T S,k A T K,k E J I,k E M B,k B S T,k B I O,k D S B,k G F R,k G G K,k I B D,k B M T,k I E D,k D R O]),
  ([N F G K,P L Q S,N E G J,P B D F,P K O Q],[k A A I,k A A Q,k A A S,k J A B,k J A D,k D G R,k A S J,k D G A,k A S I,k B R B,k B S Q,k G B O,k E J F,k F J D,k G T R,k E O G]), ([N J M Q,P E F K,N D E F,P K O Q,P M R S,N E F J,P B D F,N D I K,N F I K,N M Q R],[k A A B,k A A L,k A A Q,k A A S,k I R G,k D K T,k D B S,k D K O,k D B Q,k D B R,k F R K,k G M F,k A T L,k B D I,k B I F,k A J T,k B O O,k A T K,k B D E,k I G G,k J A F,k E J I,k E M B,k E S G,k G A M,k B I O,k D B E,k F J M,k D S B,k J A E,k G G K,k B S R,k G B A]),
  ([P E F G,P E I L,P K O Q,P M R S,P F G K,P L Q S,N E F J,P B D F,P D G K,P J M Q,N J Q R],[k A A B,k I R G,k J A D,k A J S,k A F Q,k B Q R,k B Q T,k A F O,k A T K,k A T M,k B I F,k E J I,k E M B,k F J M,k B I O,k J A E,k D S B,k B S R,k G F Q]), ([P F G J,P L Q S,P F J R,P K O Q,P E F K,P B D F,P F J M,N J M R,P D F I],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k B E T,k D K O,k A A R,k D J R,k D K A,k E S B,k G M D,k G M E,k E J K,k B E Q,k A I J,k E J M,k E J O,k E G A,k G M F,k E K M,k I E D,k B J E,k A T O,k B L G,k D A S,k D K S,k D L D,k F F M,k F Q S,k G Q G,k E B Q,k D M T,k G G E,k E A A,k I E T,k B T T,k G S F,k F M T]),
  ([P L Q S,P F G K,P M R S,P K O Q,N E F J,P B D F,P J M Q,N J Q R,N D E F,N J M R,P D F I],[k A A B,k A A D,k A A L,k A A Q,k A A S,k B Q E,k B Q G,k D J K,k D K O,k B A R,k A T L,k E J Q,k A T K,k A Q I,k B Q I,k J A J,k B O O,k E S G,k G A M,k D B E,k J A I]), ([N F G K,N E F J,P B D F,P K O Q],[k A A I,k A A L,k A A Q,k A A S,k J A B,k J A D,k D D R,k D G R,k A S J,k D G A,k A O O,k A S I,k A J T,k B R B,k B S Q,k J A F,k E O A,k G B O,k E J F,k F J D,k B I Q,k D K I,k D R M]),
  ([P K L Q,P E I L,N F G J,P B D G,P A D E,P F G K],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k I R G,k J A B,k A O Q,k F B S,k I D E,k I F D,k D D E,k D M E,k A S J,k D A M,k E R I,k G M B,k G Q F,k J A D,k F T G,k A S I,k E L A,k B I B,k A T K,k B R B,k D K F,k E L G,k E S D,k I I I,k D B E,k B O O,k E K S,k E A Q,k G T F,k G B E]), ([P J M R,N L Q R,P G J M,P B D G],[k A A I,k A A L,k A A Q,k A A S,k J A B,k B D L,k A S J,k D A M,k B D K,k A S G,k B D T,k I D K,k G T M,k E L A])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P K L Q,N F G J,P E G K,P B D G,P A D E,P F G K],[k A A B,k A A I,k A A Q,k A O Q,k J A M,k G M B,k G B O,k A T K,k D B E,k E L G]), ([P I L Q,P D E I,P A D E,P L Q S,P B F L,P K O Q,P D E F,N O Q S,P B I L],[k A A G,k A A S,k E B I,k D T M,k E Q Q,k A A R,k F E F,k A K K,k D D O,k D E F,k E O T,k D S S,k F E A]),
  ([N E I L,P A D E,N O Q R,P B D G,N F G J,P G J M,P F G K],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I O O,k J A B,k A O Q,k B R J,k D M D,k D D E,k A A R,k A S J,k D J O,k D J R,k A R J,k G M B,k J A D,k A S I,k A R I,k A T K,k F Q K,k B R B,k G A M,k A L K,k G B O,k J A Q,k B O O,k G T M,k D B E,k I A M,k E A L,k D M K,k E L I,k F K B,k F K M,k D M O,k D E B,k I G J,k I G G,k J A R,k D F M,k G O A,k E Q G,k E A K,k G Q E,k D D O]), ([N B F L,N I L Q,P K O Q,P B D G],[k A A B,k A A L,k A A Q,k A A S,k J A B,k D K O,k D A M,k A T L,k F K A,k A T K,k G T R,k F K B,k D B E]),
  ([N G I L,P B E L,P A D E,P B D G,N I L Q,P E I L,N O Q R,P G J M],[k A A G,k A A I,k A A L,k A A Q,k A A S,k J A B,k D K G,k G T M,k D M D,k A A R,k D J R,k E O J,k D M K,k B E Q,k G G K,k G T S,k B R G,k D B J,k F F I,k F L F,k D T T,k F O B]), ([P F L Q,P D I L,N F I J,P K O Q,P B F L,P L Q S,P B D F],[k A A S,k D S S,k E K M,k A A R,k B J A,k A I I,k E O T,k B T F]),
  ([N G K O,N I L Q,P B D F,N F I J,P A D E,P B D G,N E F J,P E I L,N O Q R,P G J M,N K L Q],[k A A B,k A A L,k A A Q,k A A S,k I O O,k J A B,k D L K,k B D D,k B D L,k B F A,k D B E,k D D E,k D G R,k D K O,k I A M,k A A R,k B O L,k D J R,k J A T,k D D S,k B D O,k A J L,k A T L,k D M O,k A D Q,k B E S,k A R I,k A J K,k A T K,k I G G,k E L M,k A Q A,k A J G,k F J M,k J B A,k A J B,k A O M,k J B B,k G Q E,k A Q J,k B T F,k D D O,k A Q I,k E A K,k B Q I,k J A K,k J A G]), ([N I L Q,N F G J,P B D F,N E F J,N O Q R],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A S,k I R G,k J A B,k A J T,k I D E,k A O F,k D L T,k D D R,k D M D,k A S J,k E K A,k J A D,k J A L,k A S I,k A I A,k B J I,k B Q S,k B R B,k B I F,k J A S,k J A T,k J B D,k E O A,k E O R,k E S G,k G Q B,k B I Q,k B I T,k B M K,k D S O,k D R E,k G B E]),
  ([N F G J,N E F J,P B D F,N O Q R],[k A A B,k A A D,k A A I,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k A J T,k J B E,k B D D,k D D R,k D M D,k B D L,k A A R,k A S J,k D A M,k D J R,k A L E,k D E K,k E K A,k J A D,k J A L,k B D K,k A S I,k A T K,k A I A,k B J I,k B Q S,k B R B,k B I F,k E L A,k J A Q,k J A S,k G T M,k A M J,k E B I,k B D T,k A M G,k B R G,k D M O,k E O D,k E T T,k G F I,k I G G,k B I S,k F A D,k D S B,k B G M,k F J M,k D M F,k D B E,k E S G,k G T D,k B M K,k D R I]), ([P L Q S,P B D G,N B F I,P K O Q,P B E F,P F I L,P I L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k J A B,k J A D,k A R E,k G T E,k F B S,k F B E,k D D E,k D K O,k A A R,k A S J,k A R D,k D L G,k A S I,k E M M,k B R B,k F Q J,k G A G,k E G G,k B J I,k G F G,k G F I,k D B E,k B R G,k F K B,k F E A,k D S S]),
  ([P B D G,P I L Q,P K O Q,N K L Q,N B F I,P F I L,N E F I],[k A A B,k A A G,k A A L,k A A Q,k A A S,k I O O,k J A B,k J A D,k A R E,k F B E,k D K O,k A A R,k D A M,k D J R,k A R D,k E L F,k F J B,k J B G,k I G G,k D M O,k J A O,k B K A,k B Q S,k A B O,k G A G,k G A Q,k D R E,k E B I,k F D S,k B R G,k E O D]), ([P I L Q,N E F J,N K L Q,P B D F,P K O Q,P F I L],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k A R E,k E J L,k B D L,k B F B,k D F Q,k D K O,k A A R,k D J R,k A R D,k B T F,k D M J,k J B F,k E I L,k A Q M,k E O T,k E S M,k A K A,k A Q L,k J B I,k E K F,k B I F,k B I G,k A F O,k F Q S,k F R A,k G A G,k A I R,k E K M,k E G D,k A I Q,k D M R,k I G G,k B J E,k F Q E,k A G Q,k D L O,k E D A,k F T O,k G L A]),
  ([P F L Q,P D G M,P K O Q,P B D F,P D G J,N E F J,N K L Q],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k B D L,k B F B,k D F Q,k D K O,k D J R,k D M J,k J B F,k E I L,k F Q S,k F R A,k A K A,k A F O,k A I R,k E K M,k G A G,k A I Q,k D M R,k I G G,k E G D,k A G Q,k D L O,k B O R,k F Q E,k E J E,k G Q T,k G L A,k E K F,k F T O]), ([N L Q S,N F L Q,P F J M,N K L Q],[k A A G,k A A S,k I O O,k J A B,k B F S,k D J R,k G R Q,k I G G,k D M O]),
  ([N B D G,P F G J,P K O Q,P B D F,N E F J],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I R G,k A K A,k D K O,k A A R,k B I F,k B I G,k F A R,k G M D,k F Q S,k J B K,k G Q E,k A Q J,k B T F,k D D O,k A Q I,k E F R,k B J E,k B Q E,k B Q G,k B Q I,k J B L,k E B Q,k J A J,k G G E,k G R B]), ([N F L Q,N E F J,P K O Q,P B D F,P F G J],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k J A L,k J B M,k D K O,k A A R,k G Q B,k A T L,k E L F,k G M D,k G Q E,k D B E,k A T K,k A Q J,k D D O,k G M F,k A Q I,k E F R,k B K A,k D A S,k B Q E,k B Q I,k F F S,k G R B,k G R Q,k G G E,k E E I])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P L Q S,P F L Q,P K O Q,P B D G,P B F L,P D I L,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k J A B,k A R T,k J A D,k D S S,k J B B,k F B S,k E Q G,k D K O,k A A R,k A S J,k D A M,k A R S,k E O S,k E S K,k D L G,k A S I,k F E B,k F J B,k B K E,k E M M,k F Q I,k G A G,k E G G,k B J I,k G F I,k F E A,k B R G]), ([N E F J,P B D F,N O Q R],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k I O O,k J A B,k J B F,k D M D,k B D L,k D K O,k A A R,k D A M,k D J M,k D J R,k A K A,k J A D,k J B M,k J B O,k D M J,k E E M,k F A R,k G M D,k E L F,k J B J,k J A T,k E Q G,k D D D,k J B Q,k I D R,k I G G,k D L O,k D M O,k I A K,k I D K,k B K A,k B Q S,k A B O,k A B Q,k G A G,k E A Q,k B O R,k G Q L,k E D B,k E S M,k A E R,k F J B,k B R E,k D R E,k E O B,k F D S]),
  ([N E F I,P Q S T,P E F K,P E L Q,P G M R,P K O Q,P B D F,N D E F,N B E F],[k A A B,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k B J F,k B Q B,k B D L,k D K O,k A A R,k D A M,k D M J,k A Q L,k F J B,k E K F,k B I F,k B I G,k F Q S,k F T O,k A G R,k G L A,k E D A]), ([N B D G,P D F I,P B D F,N L Q S,P G M R,N D I K],[k A A B,k A A L,k A A Q,k I O O,k I R G,k B D L,k D I R,k D K O,k B I F,k B I G,k D M J,k E K A,k F T R,k A I A,k I D R,k G M D,k E J L]),
  ([N I L Q,N G J M,N D E F,N F I O,P G M R,P B D F,N L Q S,N L Q R],[k A A B,k A A L,k A A O,k A A Q,k A A S,k J A B,k D K I,k I D S,k D K O,k D G A,k G Q O,k E J F,k B O R,k B S M,k E S B]), ([N L Q S,N L Q R,P K O Q,P E I L,N D E F,P B D F,P E F K,P E L Q,N B E F,N K L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k D M R,k I G I,k D I R,k D K O,k A A R,k D G A,k D J R,k D K A,k E K A,k I G G,k B B E,k D L O,k D M O,k J B S,k E S K,k E S M,k A I G,k B T F,k B I I,k E J S,k E L M,k J B T,k J A O,k J D A,k E I F,k E J L,k B R G,k G M D,k E O D,k B S M,k F J D]),
  ([P F L Q,N B E F,P K O Q,P E I L,P B D F,N D E F,P E F K,N K L Q,P E F Q,P E F L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k A L B,k E T E,k B L K,k D K O,k A A R,k A S J,k D A M,k D G A,k D L G,k J D B,k A S I,k E I S,k E K M,k A G J,k F Q S,k F F B,k B R G,k B I F,k E E F,k E O D,k F J B,k F E K,k E S M,k B S Q,k B T F,k A I J,k F D R,k G M I,k D S B,k D B E,k F J M]), ([N E L Q,P G J M,N D F J,P E F J,P K O Q],[k A A Q,k A A S,k J A B,k J A D,k A A R,k A S J,k G G K,k A S I,k G B B,k B R B,k B T K,k G G J,k I A M]),
  ([P E L Q,P L Q S,P K O Q,N F L Q,P B D G,N B E F,P B D F,P E I L],[k A A B,k A A K,k A A L,k A A Q,k A A S,k J A B,k E I S,k D K O,k A A R,k A S J,k D G A,k A G J,k A T L,k G Q E,k A S I,k B R G,k A T K,k B T F,k E O D,k F J D,k B S Q,k I K F,k G Q B,k D S B,k D B E,k F J M]), ([P L Q S,P B D G,P B D F,P K O Q,N M Q R,P E F J,N F L Q,N K Q R],[k A A B,k A A K,k A A L,k A A Q,k A A S,k J A B,k J A D,k B D L,k D F Q,k D I R,k D K O,k A A R,k A S J,k B D K,k A K Q,k E D J,k E K A,k E M F,k G A O,k A T L,k E L F,k A S I,k B T M,k J D F,k A T K,k B R B,k G G B,k G G E,k G G K,k J D E,k G G J,k B R G,k A J F,k D A S,k D G R,k E I G,k E J I,k I E D,k B S M,k I F O,k E S B,k D B L,k B K K,k G Q T]),
  ([N L Q S,N F I O,P B D F,P E F J,P K O Q],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k B F S,k D F Q,k D I R,k A A R,k D J R,k A K Q,k E F T,k E K A,k E M F,k E S T,k G A O,k I G G,k J D B,k D L O,k G G K,k J D E,k B R G,k J D A,k E I F]), ([P B D F,N O Q R],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J B R,k D L T,k D M D,k B D L,k B F A,k D F Q,k D I R,k D K O,k A A R,k D J R,k B D K,k B D O,k D K A,k A K Q,k E I L,k E D J,k E F T,k E K A,k E M F,k E S T,k G A E,k G A O,k B E Q,k B E S,k B B E,k B R R,k B T M,k A K R,k J D D,k G Q E,k B O K,k B T F,k A D L,k E J S,k E L M,k J D I,k J D G,k B I F,k A I A,k F Q S,k F R K,k E S B,k G M D,k E I O,k E I S,k D K S,k B K K,k E J M,k G G B,k G G E,k G D F,k I E D,k G Q T,k B T K,k D L O,k I F O]),
  ([N G J M,P L Q S,P K O Q,P D F M,N O Q S,N E L Q,N F G J],[k A A B,k A A L,k A A Q,k I O O,k I R G,k J A D,k B L A,k D G I,k B D D,k B D L,k D F Q,k B Q S,k D G D,k B D K,k A L L,k A T K,k D G K,k G G J,k G G I,k D G R,k D M Q,k I F O,k F E R,k F F K,k D J I,k E A A,k G A A,k F O A]), ([P G J M,N G K Q,P I K Q,N I L T,N O Q S,N F J M,N D E G,N G L Q,N G K O,N E I K],[k A A A,k A A B,k A A Q,k A A S,k I O O,k A S O,k I E Q,k D L L,k I A M,k D F F,k G B D,k A R L,k I G T,k B R A,k D J D,k D I T,k I B B,k I A G,k I E T,k D M T]),
  ([N E L Q,P D F M,N K L Q,P K O Q,N F G J,P E F G,P E F J],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k J A D,k B D L,k B E T,k D I R,k A A R,k A S J,k D G A,k D M J,k D K A,k A R J,k G A O,k G G K,k A S I,k G F M,k G G A,k B M T,k B R G,k G B B,k B R B,k A D F,k E I F,k E I G,k E I I,k G G J,k E L M,k A T A,k I E D,k D G R,k G F O,k J D L,k D G I,k J D K,k I D R,k I F M,k F T Q,k D J I]), ([P I K R,P E I L,N E Q S,N L Q S],[k A A K,k A A L,k A A Q,k A A S,k I O O,k B D L,k D M J,k G L D,k I D R,k B R G,k E I F])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N O Q R],[k A A B,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D J,k D M D,k D F Q,k D I R,k D K O,k A A R,k D G A,k D J R,k B G T,k B I B,k B I E,k J A D,k E I L,k E R E,k E R I,k F Q Q,k A E L,k A F A,k G A O,k J D M,k A G R,k E I S,k D M R,k I G G,k E J E,k D J I,k D M O,k J D O,k F T Q,k I A K,k E L M,k B L A,k F D Q]), ([N E I K,P E I Q,N B E G,N I K R,P G M R],[k A A G,k A A K,k J D Q,k B O A,k B R I,k G I A,k G I B,k F O E,k B I R,k A M O,k E A B,k F G E]),
  ([N F G J,P E L Q,P E L O,N B E I,P G I L,N G J M],[k A A G,k A A K,k A A S,k J A B,k J D Q,k B L A,k B O E,k B S M,k D G A,k F D T,k F J R,k F Q L,k F G F,k F O F,k E A B]), ([P D E L,P A D E,P E L O,P E L Q],[k A A G,k A A K,k J D Q,k F G G,k F O F,k E A B]),
  ([P A B E,P F G J,P E F L,N I K R,P G M R,N L O Q,P I K Q,N J Q R,P E L Q],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k B B L,k A O D,k D K E,k A B A,k D K O,k A S R,k D A M,k J D T,k E S B,k A T F,k A F I,k F Q S,k B A D,k B O R,k B I F,k G O L,k G Q L,k F J L,k D R D,k A E F,k F J B,k D S F,k G G M]), ([P E L Q,N L Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I O O,k J A B,k J D Q,k B F S,k I B T,k B D L,k D K O,k I F E,k D A M,k D E I,k D J M,k D J R,k B F B,k B G I,k I I F,k B F E,k B D F,k D M J,k B E M,k B E J,k B F G,k A O D,k B B S,k D K E,k B D R,k D K A,k I G G,k I D O,k A M I,k E G I,k D J K,k D L O,k D M O,k I A K,k I D J,k B Q S,k E M T,k G A G,k J D R,k E I D,k B R E,k E O B,k J D S,k E S B,k J E A,k B I L,k F D S,k A E A,k B K A,k B O J,k F Q S,k G O M,k J D T,k E G B,k B J E]),
  ([N L Q S],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J E B,k B F S,k B D L,k D F Q,k D K O,k D E I,k D G A,k D J R,k B G I,k I I F,k B S G,k B D F,k D M J,k G G L,k B F G,k D K E,k B D R,k I G G,k I D O,k E G I,k D J I,k D L O,k D M O,k G I S,k G J B,k I A K,k A G D,k B Q S,k A F K,k A G B,k E M T,k G A G,k G J A,k B I E,k B I G,k B I R,k A F F,k D L D,k E J F,k E L F,k D R Q,k G J J,k B S M,k D A T,k F Q A,k E S B,k G O K,k F O I,k D R D,k G R M,k B M L]), ([P G J Q,P B E F,P A B E,P E G J,N F O Q,N F L O,P F G J],[k A A G,k J D Q,k G D J,k G O K,k F G L,k E F D]),
  ([P D E F,P E G J,P G M R,P A B E,P A B L,P F G J],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k A B A,k A D D,k B D L,k D F Q,k D I R,k D K O,k A A R,k D J M,k D J Q,k A B L,k A D B,k D M J,k E B K,k A O O,k E T O,k G A G,k G M D,k I G K,k D R D,k D R F,k D Q T,k B A E,k G S L,k G T B,k D D O,k A S Q,k J E E,k E D B,k G S O,k D K L,k D M F,k I F J,k A T Q,k D A T,k D L D,k E L F,k B I G,k F S T,k F T J,k F T M,k E D E,k G S G,k G J G,k D T S,k F L R]), ([P B E F,P E G J,P A B E,P F G J,N D E F],[k A A B,k A A G,k A A L,k A A Q,k J D Q,k D D E,k D I R,k D K O,k F Q J,k D R A,k G M E,k D R D,k D R F,k B Q F,k D R B,k G T B,k G S T,k F Q E,k J E E,k D A T]),
  ([P L O Q,N D E F,P A B E,P G M R,P G M Q,P B E L,N B E F,P F I K,P B D F,P F K O],[k A A G,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k D R S,k B D L,k D K O,k A A R,k D A M,k B F B,k E Q R,k D M J,k G D D,k B D J,k F M F,k F J B,k B I F,k B I G,k F Q E,k F S S,k F T O,k E T A,k G K E,k D M G,k D S E,k I I M]), ([P E G J,P G M R,P A B E,P J M Q,P F G J,N I K R,P D E L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J E D,k I B T,k A D J,k D K O,k I F F,k D L S,k D A M,k D J M,k B F B,k A D I,k E R E,k E S B,k G A G,k B A E,k A B G,k B G T,k A F F,k J E F,k E K M,k B O R,k J E G,k G O F,k G Q L,k G R M,k E J J,k J E I,k D T T,k G O L,k I D D,k E K K,k F L K,k B T D,k D M A,k I G F,k E S K,k D S G,k G R E,k F J B,k F M T,k B I F,k B I G,k F Q E,k F T O,k G K S]),
  ([P D E G,P A D E,P F I L,N B F G,N E F G],[k A A E,k A A K,k A A S,k J A B,k F D J,k A E O,k D E I,k D J M,k E A K,k F J E,k D D O,k D S K]), ([P G M R,P B D G,P A B E,P L O Q,N I K R,P F G J,P D E F,P A B L],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k J D Q,k J E F,k A B A,k A D D,k E F I,k B D D,k B B G,k D K O,k A S J,k D A M,k D J Q,k B F B,k D T R,k F B G,k A D B,k D E K,k B D A,k E O Q,k F A S,k G M D,k A S I,k F M G,k A B E,k A T K,k I G K,k J E K,k B Q S,k B R B,k A O S,k G T T,k I A K,k D M L,k D M O,k I I M,k G S M,k D R F,k D T A,k G B E,k F K B,k D B D]),
  ([N E F L,P B D G,P A B E,N A L O,N F L O,P E G M],[k A A G,k A A S,k J A B,k J D Q,k G B F,k A A R,k D J O,k G B G,k F D E,k B K S,k D B I,k A B F,k F L F,k F G R]), ([P B D G,P L O Q,P A B E,P D E F,N I K R,P F G J,P A B L],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k J D Q,k J E L,k A B A,k A D D,k E F I,k D K O,k D J Q,k D J R,k B F B,k D T R,k E F D,k F B G,k D L O,k A D B,k E O Q,k F A S,k G M D,k G M E,k F L R,k A B E,k I G K,k J E K,k D R B,k B R D,k D E A,k J E M,k F G O,k D R F,k G T A,k G T B,k F K T,k G D K,k D B K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P L O Q,P D E F,P A B E,P A B L,P F G J,N I K R],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J E O,k A B A,k A D D,k D F Q,k D K O,k A A R,k D J Q,k D J R,k B F B,k D T R,k E F D,k B I F,k A B L,k A D B,k D R Q,k E B K,k F A S,k G M D,k G M E,k F L R,k A F O,k I G K,k D Q T,k D R B,k G A G,k J E F,k D D O,k D E A,k D R F,k D L O,k F I A,k G S O,k G T B,k G T A,k I F I,k F R G,k B O B,k D K T,k G D M]), ([P E F L,N L O Q,N B F I,P F G J,P D E F,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A S,k J A B,k E A O,k E A R,k D K E,k I B T,k D I R,k B O K,k A A R,k D E I,k D J Q,k G O K,k D J E,k G S S,k G S O,k E B A,k G O S,k E A L,k I G K,k I F J,k B Q T,k D J K,k G A S,k G O M,k D K T,k B O J,k I D D]),
  ([P D E F,P A B E,P F G J,N I K R,P A B L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J E Q,k I B T,k A B A,k A D D,k D F Q,k D K O,k D A M,k D E I,k D J M,k D J R,k D I L,k D K E,k A D B,k E B K,k E A K,k D R J,k A B E,k D D O,k D S K,k J E R,k D E D,k G A G,k A F O,k B M Q,k B I F,k I A K,k F K A,k D M O,k D S Q,k I G E]), ([N M R S,P A B E,P F G J,N I K R,P D E L],[k A A B,k A A G,k A A K,k A A L,k A A Q,k I O O,k J A B,k B G F,k A B A,k D K O,k D L O,k D M O,k B G G,k E O Q,k E S B,k G M D,k I A K,k B E E,k J E K,k J E J,k B Q S]),
  ([N L O Q,P J M Q,N K L S,P F I L,P B D F,N E L O,P M R S,N D E F,P D E L,P E G M],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A Q,k A A S,k J A B,k J D Q,k B O D,k G F F,k A F E,k G F A,k I B T,k I D D,k B D L,k D I R,k D K O,k I F F,k A A R,k A S J,k D J R,k I F G,k A L M,k D J J,k E K A,k D I B,k D L M,k D K J,k I G E,k I F I,k B T L,k A O T,k E K K,k E S B,k G O Q,k G O R,k B Q A,k B J S,k B Q E,k E S K,k E M F,k G E Q,k B T D,k B I L,k B T O,k E D D,k B D O,k I E S,k I G S,k I G B,k D S E,k G J T]), ([N F I K,P K O S,P L O Q,P F G J,P D E L,N D E F,N I K R,P J M R],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I R G,k J D Q,k B T G,k G Q M,k A D J,k B B G,k D I I,k D I R,k D K O,k D M E,k D I F,k I F G,k B Q E,k A D I,k B D A,k B B K,k E R E,k E S B,k F A S,k G M D,k B G K,k E M F,k B B J,k B G T,k B O R,k I G K,k B I L,k E J O,k E J T,k E K A,k I E S,k G O B,k G O D,k B T L,k B G L,k D L M,k D L B,k I I M,k D S E,k G J T,k G K A,k I G B,k B T O]),
  ([P J M R,P L O Q,N D E F,N B E F,N E L O,P F G J,P D E L,N I K R,P M R S],[k A A B,k A A G,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k A F E,k I F I,k D K O,k A A R,k D A M,k D J Q,k B F B,k J F B,k E R E,k F A S,k B D J,k A Q M,k E S O,k G S O,k B G T,k I G K,k A Q L,k F J B,k E K Q,k E K G,k B I F,k B I G,k I I M,k F Q E,k D L M,k D M G,k F S S,k E T A]), ([N G J M,P A B E,P D E L,N I K R,P F G J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J E T,k I B T,k A B A,k A D J,k B B G,k D I R,k D K O,k A A R,k D J O,k D J Q,k D J R,k A D I,k B D A,k E O Q,k E R E,k E S B,k F A S,k G M D,k F D E,k I G E,k A B G,k B G T,k I G K,k J E K,k D K R,k D R T,k J E S,k E K A,k D K T,k B Q S,k A F E,k E E B,k J E G,k J E J,k E K K,k B K R,k J F A,k D T R,k J F D,k B T K,k D J J,k G O E,k G M O,k F M E,k B M M,k B T F,k G D D]),
  ([P A B E,N I K R,P F G J,P D E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J E D,k J E T,k J F E,k I B T,k A D J,k B B G,k D K O,k A A R,k D A M,k D J M,k D J Q,k D J R,k A O S,k F B A,k G M F,k A D I,k B D A,k E R E,k F A S,k I G E,k A Q M,k A B G,k B G T,k I G K,k D R T,k A Q L,k J E S,k E J J,k B E D,k G D D,k A F E,k A F J,k A E R,k D J K,k B O S,k E K K,k E K M,k B R L,k G O M,k G Q A,k A M B,k D T R,k E F D,k D M L,k F M A,k F G M,k I I M,k D S E,k E K Q,k I O T,k G K O,k G S M,k F E E,k F R F,k B K F,k B I F,k F K Q]), ([P F I K,P M R S,N E L Q,P L O Q,N A B E,P B D F,P D F L,N M Q R,N D E F,P B E F],[k A A G,k A A L,k A A Q,k A A S,k J A B,k J D Q,k D K O,k A A R,k B O L,k D A M,k D J R,k E Q R,k A Q M,k E J K,k A Q L,k A E R,k F M L,k B R G,k B Q I,k F Q E,k F M O,k G T A,k A E D,k F D S,k E K Q,k B I Q,k B K A,k I I M,k G G G,k D M L]),
  ([N F I K,N B L O,P F J M,N I O Q,P F G J],[k A A B,k A A G,k A A L,k A A Q,k A A S,k I R G,k D K O,k B T F,k D I F,k G M F,k E R E,k F A S,k B G T,k I G K,k F M E,k D K T,k G O E]), ([P L O Q,N D E F,N A B E,N I K R,N E L Q,P D F L,P F G J],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k B B G,k D I R,k D K O,k A A R,k D A M,k D J M,k D J Q,k E Q R,k I I G,k B D A,k E R E,k E S B,k F A S,k B G T,k B I L,k I G K,k E K O,k E M F,k B Q E,k J F I,k A Q M,k E J J,k J F G,k A Q L,k A E R,k D M O,k F M L,k B R G,k G R R,k F Q E,k F M O,k B K A,k F D S]),
  ([P F I K,N D E F,N A B E,P B E F,N I K R,P A D E,P D E L,P B D F,P I M Q,N L O Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I O O,k J A B,k J D Q,k J E D,k A F E,k D K E,k I B T,k D K O,k A A R,k A S J,k D A M,k D G A,k D J R,k B F R,k E K M,k E J K,k E M E,k E M A,k E K O,k A R R,k A E R,k B Q A,k B O O,k B Q M,k B R G,k G O Q,k A K S,k E K K,k F G G,k I G E,k I G F,k E A B,k D K K,k D M O,k D K A,k G R F,k G R R,k F O Q,k F O M,k F D S,k F Q E,k B K A]), ([N D E F,N I K R,P F G J,P D E L,N E L Q],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I R G,k J A B,k A F E,k J F F,k D I R,k D K O,k A S J,k D J Q,k J F J,k E R E,k E S B,k F A S,k B G T,k B I L,k B J E,k I G K,k E M F,k D K J,k B Q E,k J F K,k A Q J,k G M F,k A Q F,k D K T,k I D D]),
  ([N L O Q,N G J M,P F G J,P D E F],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k J A B,k D I L,k D K E,k A D D,k D K O,k A A R,k D E I,k D J M,k D J Q,k E F R,k F A S,k E G I,k D D O,k I G K,k B Q S,k E J J,k D K T,k G A G,k I D D,k E G B,k E G E,k B T D,k G S O,k G O M,k I F J,k D J K]), ([N G J M,P D E F,N A B E,P F G J],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k J A B,k J D Q,k J F M,k D F Q,k D K O,k A A R,k D E I,k D J Q,k E Q R,k E I L,k F A S,k G M D,k F L R,k I G K,k E F R,k D K T,k D D O,k F M R,k F J E,k B Q S,k E M T,k G A G,k B I R,k E G E,k G S O,k G T B,k G D K,k G D M,k B A E,k B R O,k D L O,k I F I])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P E G J,P M R S,P D E F,P G J M],[k A A B,k A A K,k A A L,k A A Q,k A A S,k J A B,k D I R,k D K O,k D J R,k A R J,k G A G,k A R I,k E G E,k E G A,k G T A,k G A S]), ([P L O Q,P B E G,P M R S,P F K O,N E G J,P B E I,P F I K,P F G J,P G J M],[k A A B,k A A G,k A A K,k A A L,k A A S,k J A B,k J D Q,k A Q K,k A O S,k A D E,k B D D,k D E J,k A A R,k A S J,k D A M,k D E I,k D J Q,k D J R,k E F D,k E Q R,k F B F,k D E K,k F A S,k A S I,k F M G,k F M O,k F M R,k A T K,k I G K,k G T T,k B R G,k F J E,k D M L,k B J I,k B R B,k I I M,k F E A,k F K E,k F G O,k D T A,k G S M,k G T A,k B R D,k F L A]),
  ([N I K R,P F G J,P D E L,N E L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J F F,k J F L,k I B T,k D F Q,k D K O,k A A R,k D A M,k D E I,k D J Q,k D J R,k B F B,k J F O,k E I L,k F A S,k G M E,k G M F,k I A K,k I G K,k E G A,k D M O,k B E D,k D E A,k I G E,k J F Q,k A F O,k A L D,k B I Q,k D E M,k B I F,k B I S,k J F R,k D K E,k G O K,k E G I,k F K A,k B J I,k D S Q,k E Q F,k D M F,k E O E,k E Q A,k B R G,k F E A]), ([N L O Q,P G J M,N E L O,P F G J,P I K R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k I O O,k I R G,k J A B,k D K E,k B D L,k D F Q,k D K O,k B B B,k G M F,k A S J,k D A M,k D E I,k D J Q,k D M J,k E I L,k F A S,k A S G,k E G I,k E Q B,k I D O,k I G K,k I D D,k B B T,k B E E,k B A Q,k B E D,k G F B,k A G E,k B I I,k E L R,k F R K,k B I F,k D A T,k F K A,k G E S,k G O K,k B J I,k D S Q,k E Q E,k F E A,k G I K,k B R G]),
  ([P G J M,P I K R,P D E L,P F G J],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k B D L,k D K O,k G M F,k A S J,k D E I,k D J Q,k B F B,k I F G,k D M J,k A T L,k E R E,k F A S,k A S I,k E Q B,k G S Q,k I D O,k A T K,k B G T,k I G K,k F J E,k E I Q,k B R B,k J F T,k F B G,k G M M,k B D S,k D M L,k I I M,k E J B,k E K Q,k G K K,k A F F,k F R A,k B R G,k G B D,k G B E,k B I F,k B J I,k D B D,k F E A,k F K B,k D T A]), ([P D E G,N G J M,P F G J],[k A A B,k A A L,k A A Q,k I R G,k D K O,k E O Q,k E R E,k E S B,k G M D,k A E J,k J E K,k J F O,k A A T]),
  ([N A D E,N G J M,P F G J],[k A A B,k A A K,k A A L,k A A Q,k A B A,k D K O,k J F O,k E S B,k B J E]), ([P D E F,P I K R,P E F L,P F I L],[k A A K,k A A L,k A A Q,k A A S,k I O O,k E F R,k E G E,k B D L,k D D O,k D M J,k G S Q]),
  ([P A B E,P K Q R,N D E F,N D F K,P G M Q,N M R T,N E F I,P L O Q,P B E L,P F I K,P F K O,P E G J,P F G J],[k A A G,k A A L,k A A Q,k A A S,k I R G,k J A B,k J E G,k D K O,k B I D,k D A M,k J E I,k F J B,k D B M,k B I F,k F S S,k F Q E,k E T A]), ([P F I K,N G J M,P B E L,P F G J,P I K R,P D F L],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J G B,k A Q S,k B B I,k B D L,k D K O,k D M E,k G R A,k B B B,k B B D,k D A M,k D J Q,k B F B,k B Q S,k A Q R,k G M J,k D M J,k E R E,k E S B,k F A S,k B D J,k G A G,k E R G,k E S S,k G S Q,k I D O,k B G T,k I G K,k J G E,k E K I,k E K K,k E K Q,k B B T,k A E R,k B Q A,k G R J,k I G R,k B R G,k G O Q,k B F M,k E O F,k I I M,k B F O,k D L M,k D M G,k D M F,k J G F,k B I L,k F D S,k E M G,k B K A,k F Q E]),
  ([P L O Q,P I K R,P D E L,P F G J],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J G A,k A D J,k B B I,k D I R,k D K O,k D M E,k D J Q,k E Q R,k I F G,k J G B,k J G D,k A D I,k E R E,k E S B,k F A S,k G M D,k B G K,k B Q S,k B G T,k I G K,k G A G,k E K A,k D K T,k A F F,k J G E,k B T L,k J G G,k B O R,k B T F,k E J M,k E J O,k F M E,k I E G,k G O B,k G O D,k G O E,k B A E,k D L M,k B Q E,k B T K,k D L O,k I I M,k I F I,k E B S,k I E S,k G J T,k B G L,k I G B,k D L B,k B T O,k G K A]), ([P F G J,P D E L,N E L Q],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J F S,k B D L,k D K O,k D J Q,k J G A,k J G I,k D M J,k E R E,k E S B,k F A S,k G M D,k J G B,k J G D,k J F M,k I D O,k B G T,k I G K,k B Q S,k A F E,k B O R,k E B O,k D K T,k E E B,k E K K,k G O L,k B A E,k B K Q,k D L O,k J F A]),
  ([N G J M,N J L S,P D E L,N M Q R,N I L T,N E L O,N L O Q,N F G J],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k D K T,k B O D,k A O T,k B S M,k D K E,k D G B,k D F Q,k A A R,k D E I,k D G A,k I F G,k G F F,k D I B,k E I L,k E G I,k E J F,k D G J,k G F A,k A G K,k B Q S,k B I E,k E M T,k G E S,k A F K,k B I R,k D G L,k G E R,k I F J,k D J G,k I E S,k I F T,k I G B,k D S E,k G K G]), ([P I K R,N G O Q,P D E L,P E F G,N L O Q,N F G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J E D,k B B S,k D K E,k A D J,k B B I,k B D L,k D F Q,k B B B,k A S J,k D G A,k D J Q,k B F R,k B B R,k A D I,k D M J,k E I L,k A S I,k E M A,k E R T,k E S A,k E J A,k B B M,k I D O,k I D T,k G J E,k B A K,k E I Q,k I G K,k B A O,k G B T,k G E O,k B B T,k J G K,k G F E,k A S G,k G T T,k A L S,k B A Q,k D J A,k D M L,k A G E,k I E B,k B I I,k E L R,k F R J,k B I B,k B T O,k E J F,k G E Q,k B S Q,k B S S,k B T A,k B I O,k G D A,k A T F,k I B A,k I E O,k I E S,k D S E,k I B Q,k G J R]),
  ([N D F G,P Q R T,P E F G,P D E L,N I L T,N I L S,N E L O,N F G Q,N G O Q],[k A A D,k A A G,k A A O,k A A S,k J A B,k A E K,k B J Q,k B T A,k B S S,k B S K,k A A R,k A S J,k A E M,k E S I,k G B T,k A S I,k A B M,k A T E,k B S Q,k A T F,k G D A,k I E O,k I B A,k E B S,k I E S,k G J R,k I B Q]), ([P G J M,N G O Q,P D E L,P E F G,N L O Q,N I K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k D K E,k I B T,k D F Q,k D K O,k A S J,k D E I,k D G A,k D J M,k D J Q,k D J R,k I A K,k E I L,k E S B,k A S G,k E G I,k E R T,k E S A,k D M O,k I D D,k I D T,k I G E,k I G K,k E I Q,k B E D,k D J A,k D K J,k D M L,k G E O,k D G L,k G F E,k J G M,k G E S,k E J F,k B J I,k B I B,k A F A,k F R D,k G B B,k E B G])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P J L S,N I L S],[k A A A,k A A B,k B A O,k B D G,k B A L]), ([N L O Q,P E F G,N F G J,P D E L,N G I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A S,k I O O,k I R G,k J A B,k J D Q,k B B S,k D K E,k I B T,k B D D,k D G A,k D J Q,k A T A,k E R T,k E S A,k B A B,k I D T,k J G Q,k J G L,k I G K,k J G O,k B L A,k B S M,k D G I,k J G K,k F D Q,k F F J,k E J F,k E I Q,k F M B,k B I E,k I F K,k I G F,k A B I,k D J I,k D K A,k E A B,k F T Q,k F O K]),
  ([P Q R T,P E G J,N I O Q,N F G J,N O S T,P K O S,P D E L,P L O Q],[k A A K,k A A L,k A A Q,k A A S,k J D Q,k A A R,k I F G,k I I M,k B B K,k D G J,k E J B,k B B J,k G K G,k G K J,k I G B,k B R G,k D G L,k E I K,k G E F]), ([N Q R T,P D F M,N D I K,N I L S],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k J D Q,k I D T,k D B Q,k B F B,k I G K,k B D J,k D J G,k D M G,k F T A,k I E E]),
  ([P K O S,N I L T,N G J M,N F G J,P Q R T,P D E L,P L O Q,N I L S],[k A A B,k A A G,k A A K,k A A Q,k A A S,k J A B,k J D Q,k J G Q,k A A R,k D E I,k B F B,k I E G,k D G E,k I E S,k A T K,k J G S,k B Q S,k E G I,k E G M,k I A O,k D E Q]), ([P F M R,N E L S,N B L O,N I O Q,P E F M,N D I K,P D F M,N M Q R],[k A A K,k A A L,k A A Q,k A A S,k I O O,k F T Q,k A S E,k B D L,k G E E,k D M J,k F L T,k G K K,k B R G]),
  ([P D F M,P E I L,N G J M,N F G J,P D E L,P L O Q,N I L S],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k B L A,k D G F,k D G G,k D G I,k D F Q,k A A R,k D G A,k E Q R,k I E G,k I F G,k I F F,k E I L,k F D Q,k B R Q,k F M K,k A M S,k J G T,k F M D,k I I M,k A F K,k E J B,k J I B,k D J I,k G K M,k I F I,k B J L,k G K J,k J I A,k B R G,k E B J]), ([N G J M,N I L S,N F G J,P D E L,P L O Q,N D E F],[k A A B,k A A G,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J G Q,k A O T,k B S M,k D I R,k A A R,k D G A,k B F B,k E F D,k E Q R,k I E G,k D G E,k A O R,k A T K,k B Q E,k E D J,k G A O,k J I D,k B I E,k E J F,k E J I,k E K A,k F J D,k D G Q,k B J S,k F M O,k I A O,k A B J,k B R G,k I F J,k F G S,k B T O,k G E D]),
  ([N E I K,P B D F,N I L S,P M R S,P E F G,N E L S,P D E L,P Q R T,N E L O,N G O Q,P D F I,N D E F,P F M Q,N B L O],[k A A G,k A A K,k A A S,k J A B,k J D Q,k B R G,k G B A,k D G A,k I E G,k F L T,k G E B,k G E E,k B Q L,k G R T,k G S A,k B A F,k E J O,k G J S,k J G M,k A Q B,k E J F,k I A Q]), ([N D F M,P M R S,N E L O,N A L O,N E L S,N B L O,N I L S,P D E L,P Q R T,N G O Q,N D E F,N F G J,P D J M],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A S,k I R G,k J A B,k J D Q,k B O O,k A I K,k I D T,k A O F,k A A R,k B I E,k A S J,k D G A,k D J O,k D J Q,k D J R,k B F B,k A I A,k A I G,k B O S,k A S I,k F D E,k I G K,k G K O,k B I F,k B I I,k G D D,k D A J,k F M K,k B O K,k B T F,k J I F,k A G F,k F M O,k G K J,k B R T,k A E A,k F J D,k B S Q,k I K F,k G D A,k F G M,k I A T,k F K Q,k B S R,k D B I,k G D B]),
  ([P E I K,P D F M,N A L O,P D F I,N E K M,P F J M,N B L O,P E F I],[k A A K,k A A S,k I R G,k J A B,k A A R,k D G A,k A M D,k F M O,k A M B,k A E B,k F M A,k F R E,k B I B,k F J D,k F K O,k I K F,k F G M]), ([N I L S,N D E F,P D E L,N F G J,N G I Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J E D,k B O O,k I D T,k A O F,k D F Q,k A A R,k D E I,k D G A,k D J Q,k D J R,k I E G,k E I S,k J G R,k B O S,k E I L,k I G K,k A T D,k A O B,k E F D,k E Q R,k J I E,k G B T,k G D D,k G T T,k B T F,k B E E,k D D F,k D J A,k D M L,k D M O,k I I M,k E J B,k G K O,k J I G,k J I I,k B R G,k G B A,k G B B,k F L T,k A I F,k D I B,k A F A,k B J G,k G E G,k B I B,k E J F,k F L E,k I A Q,k F G R,k B R D,k F E G]),
  ([N E I L,P L O Q,P I L S,N D E F,P E F K,P E F G],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k G B L,k D F Q,k D I R,k D K O,k A S J,k D E I,k D J Q,k B F B,k B T T,k E I L,k A R J,k G A O,k A T L,k A S I,k A R I,k A F A,k B J G,k B Q E,k A T K,k B I B,k G O G,k G A M,k E K D,k F K L,k D G Q,k I G K,k G B O,k D M L,k B R B,k I I M,k F E G,k D T Q]), ([N D F G,N Q R T,N I O Q,N G I O,P E F G,N F G J],[k A A B,k A A G,k A A S,k J A B,k B S L,k B S M,k A S J,k D J Q,k A T K,k G T T,k A S I,k D M L,k B S Q,k I G K,k E S E]),
  ([N D E F,P D E L,N E L Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J G J,k D I R,k D M E,k A A R,k D G A,k D J Q,k B F B,k A O F,k B O O,k B G K,k B B A,k B D J,k B O S,k G F M,k J G R,k J I J,k A O B,k B F J,k E Q R,k G B T,k G D E,k A Q I,k B Q I,k J I K,k A M L,k E I G,k A M K,k B R G,k E J B,k A M D,k F M O,k B F O,k I I M,k F A E,k D M F,k D M G,k J I L,k F A B,k F J D,k B I B,k B I E,k E R J,k I G K,k D J G,k D M L,k F T A,k G T Q,k E L O,k B L A,k F D Q]), ([P J M Q,P K Q R,P B D G,P G J M],[k A A G,k A A I,k A A L,k A A Q,k A A S,k J A B,k J D Q,k D A M,k G T Q,k I F G,k I E E,k B D S,k E L B,k G T M])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P K L S,P D E F,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k J A B,k J D Q,k I D T,k D I R,k D K O,k A S J,k D A M,k D E I,k B F B,k G S S,k A T L,k I B E,k A S I,k E L B,k E G E,k A T K,k E G L,k D K E,k E L I,k B R B,k F B G,k D B D,k G B E]), ([P G K O,P L S T,P I L S,N E I L,P F G K],[k A A I,k A A K,k A A S,k J A B,k G B O,k G M I,k A S J,k D E I,k E Q D,k A S I,k F J E,k B R B]),
  ([P I L S,N F I J,P D E F,N E G J,P B D G,P D E L,P G J M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k J A B,k J D Q,k J I Q,k B D D,k A A R,k A S J,k B O L,k D A M,k D G A,k D J Q,k B F B,k I F G,k B A T,k D E K,k A S I,k A D Q,k E L B,k E F G,k I G K,k A T K,k D K E,k G T M,k D D J,k E Q R,k B D S,k F M K,k D M L,k B K G,k I I M,k E D F,k A G I,k J I R,k D B D,k D E Q,k F K B,k F K M,k E G M,k D T Q,k B J I,k F E F,k D D O,k A Q T,k F M R,k A R F,k B J A,k D T A]), ([N G K O,P M R S,P B D G,N F I J,P D E F,N E I L,N I L S,N E G J],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k J A B,k J D Q,k D F O,k J G Q,k D F K,k D B E,k D E R,k D I R,k A A R,k D J O,k D J R,k B F B,k D E L,k E F D,k E Q R,k A R J,k F D E,k A T K,k A R I,k A L O,k E G M,k F K B,k E G A,k A L K,k B J I,k D E A,k I A Q,k B R D,k G B Q,k D B I,k F L F,k F G R,k F E F,k D D O,k F M R,k B J A,k D T A,k F G O,k G T A,k F K T]),
  ([N E I L,N F G J,P D E F,N I L S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k I D T,k A O F,k D F K,k D G B,k D F Q,k D I R,k A S J,k D E I,k D G A,k D J Q,k B F B,k I E G,k E F D,k E Q R,k G A Q,k E I L,k A R J,k A S I,k G B M,k E F G,k I G K,k A F O,k A R I,k D D I,k D D J,k B I F,k E G A,k G T T,k D E A,k B E E,k D M O,k J I T,k F M Q,k G B O,k G M I,k B I T,k B R B,k E F R,k F G O,k F J E,k D D O,k A E G]), ([P D E G,P F I K],[k A A G,k A A I,k A A K,k A A S,k J A B,k J D Q,k A A R,k D E I,k E G I,k F J E,k D K E,k F M R,k E Q R]),
  ([P O S T,P L O S,P D E F,P A D E,P G K O,P B F L,P B L O],[k A A G,k J D Q,k E Q F,k D T S,k E Q R,k F F F,k D E D]), ([P B L O,P G K O,P B D G,P D E L,P D E F,P A D E,P I J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A S,k I O O,k J A B,k J D Q,k J I Q,k I B T,k A S J,k D A M,k D E I,k D J Q,k D J R,k E Q R,k A S I,k I G K,k D K E,k I D D,k E B A,k F K A,k B E E,k D M L,k B R B,k D M O,k I G E,k E B O,k J J D,k G E T,k D M F,k E L K,k G K I,k D B F,k E B S,k I G S]),
  ([N L O Q,P F I O,P G K O,P D E F,P D E L,P M R S,N G I O,P Q R T,P A B F,N D G K,P B D G,P G M Q,N E L O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A S,k J A B,k G F A,k D K E,k I B T,k E F S,k D A M,k D E I,k D G A,k D J R,k D D O,k F K A,k E G I,k I G E,k A O I,k B J J,k B R D,k D S Q,k I A R,k D E D,k E A R,k E A S,k G S K,k G T K,k D M F]), ([P G K O,P D E F,P D E L,N F G J],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k A O F,k A D D,k A D J,k D I R,k A S J,k D A M,k D G A,k D J O,k D J Q,k A D B,k A D I,k E F T,k E K A,k A S I,k E F G,k A T R,k A J T,k A I A,k D D I,k D D J,k B I F,k A S G,k G M I,k J I Q,k J I S,k E F R,k I G K,k I E G,k D D M,k D D O,k D D Q,k I E B,k J J B,k B J I,k B R B,k J J E,k F L R,k F M B,k F M G,k F M I,k F M J,k F M M,k F M Q,k G T T,k D B K,k B I Q,k B I T,k B E B,k D M L,k D M O,k J J F,k E F D,k F B G,k I I M,k F I E,k G B E,k D S E,k D R F,k D R G,k G K I,k G T B,k D M F,k G D K,k G T K,k B K R,k I A R]),
  ([P A B F,P E G M,N E F O,N M Q R,P B D G,P M R S,P F K O,N A L O,P B F L,P L S T],[k A A G,k A A S,k J A B,k J D Q,k F G O,k D T A,k D J R,k G T B,k G T A,k G D K,k F K T,k D B K]), ([N G M R,N A L O,P D E F,N B L O,N F G J,P M R S,P B F L,P L S T,N D E G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k A E I,k B R D,k F B T,k A O F,k F L R,k D I R,k A A R,k D J Q,k B F B,k A I B,k B S M,k B S R,k A R J,k I G K,k A I A,k J F Q,k A R I,k B I F,k B J I,k E G A,k D E A,k J J I,k B I T,k B J A,k F L G,k F M R,k F G R,k D D O,k F E F]),
  ([P L O Q,P D E F,N I L S,N G K O,N F G J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J G Q,k I D T,k A O F,k A D D,k D B E,k D E R,k D G R,k D I R,k A A R,k A S K,k D J Q,k E F D,k E Q R,k F B M,k I E G,k D G E,k E F J,k E F T,k E K A,k I G K,k A T K,k D D I,k D D K,k A J T,k A I A,k E G M,k G T T,k I A M,k B I F,k B J I,k D M L,k D M O,k F K B,k I I M,k J J J,k I A Q,k I A T,k A O M,k E A K,k D D O,k E Q A,k G S O,k B J A,k D T A]), ([P A B F,P L S T,N E L O,N M Q R,N G K O,P M R S,P B D G,P F I K,N L O Q],[k A A A,k A A B,k A A I,k A A S,k J A B,k D K E,k I B T,k A A R,k A S J,k D A M,k D G A,k D J R,k D S L,k D K J,k F K A,k D S I,k I G E,k D T A,k D S Q,k G S O,k G O Q,k I A T,k F K S,k B O G,k D B K,k G O L]),
  ([P B F I,N L O Q,P D E F,P A D E,P L O S,P B F L],[k A A I,k A A L,k A A S,k D I L,k A A R,k E A K,k D D O,k E Q A,k F M R,k D M F,k D T S,k E Q F,k F F F,k D E D]), ([P D E L,N E L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J G J,k J I M,k I B T,k B D D,k D I R,k D G A,k D J Q,k D J R,k B F B,k A O F,k A D D,k J J G,k D G D,k E F T,k E F G,k E K A,k D B D,k D E Q,k A T K,k A J T,k D D I,k A I A,k E G M,k I A A,k I A M,k B I F,k B J I,k D M O,k E L I,k F K B,k J I S,k I G E,k I G K,k J J K,k E B O,k D M L,k J J M,k B J A,k B O K,k D S Q,k J J L,k G O O,k I G S,k D K A])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N L O Q,P L O S,N E I J,P B E L,N D E L],[k A A I,k A A L,k A A S,k B S D,k D D B,k A A R,k D R T,k E O I,k A G G,k B I S,k D M F,k B R G,k E O E]), ([N L O S,P K Q S],[k A A A,k A A B,k A A G,k A A I,k J A B,k I B T,k I D M,k I G F,k D K A]),
  ([P F L O,P I K Q,P K Q S,P B D G,P B D F,P I O S,P E F L],[k A A I,k A A S,k J A B,k J J R,k A R B,k D A M,k E M K,k E J T,k F J B,k B T F,k E S R]), ([N L O Q,N L S T,N D E L,N Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k B S D,k F Q T,k D K E,k I D B,k D I R,k D K O,k A A R,k D A M,k D E I,k D G A,k D J M,k D J Q,k B I I,k D M I,k F Q Q,k F Q S,k F Q L,k J J R,k B I B,k B I F,k E L B,k F J L,k I D T,k I E M,k A E F,k D R T,k E O I,k J J Q,k I G K,k B E O,k E O L,k D M F,k A L D,k E O B,k G A I,k D K D,k E L O,k F D S,k B B J,k B K A,k B K B,k G G R,k D M L,k I G S,k D B T,k J J S,k G O K,k G O O,k B J O,k B T F,k F D R]),
  ([P E I J,N F I K,N D E F,N Q R T,P B D F],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k J A B,k J D Q,k B O T,k A L R,k E E E,k E O B,k E T S,k D K O,k D I F,k D G A,k B F B,k A B S,k I G K,k F J D,k B D J,k D L M,k D M L,k D M G,k F A B,k G M S,k G T Q,k B K K,k B S M,k E S B]), ([N I K Q,N G J M,N A L O,N D E L,N D E F,P G M Q,N F I K,P J M Q],[k A A B,k A A L,k A A Q,k A A S,k J A B,k G M S,k G M T,k D I I,k D I R,k D K O,k D G A,k B O R,k B Q E,k F Q Q,k E S B,k G A O,k B J S,k B S M,k A G J,k F E K,k B R G,k F I F]),
  ([N M Q R,N F I K,N A L O,N D E F,N E L Q,N Q R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I R G,k J I M,k D J G,k D L M,k D M L,k I B T,k D D E,k D K O,k A Q J,k B T F,k F S B,k F S D,k F S G,k F S F,k A Q I,k B I E,k B I G,k B I J,k D M G,k B Q I,k J K A,k F J Q,k I G F,k J I O,k J J Q,k J K B,k F A B,k I E E,k B R G,k E J M,k A G J,k G M D,k J I K,k B O O]), ([P K L S,N D E F,P B D F],[k A A B,k A A L,k A A Q,k A A S,k J A B,k D K O,k A S J,k D G A,k A T L,k F A S,k I B E,k A S I,k A T K,k B O O,k E J G,k E S E,k B S Q]),
  ([P E F L,N B L O,P K O S,N A L O,N E L Q,N Q R T],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k I R G,k J A B,k J J O,k D D E,k D I R,k D K O,k A A R,k D A M,k D J M,k D J Q,k A F I,k F S F,k F Q Q,k F Q S,k D M G,k B I B,k B I F,k J K E,k I G K,k D M L,k J K D,k J I O,k E J J,k E S O,k G S O,k B K A,k A E R,k F J B,k B R G,k D R F,k E O E,k F D S]), ([N L S T,N E L Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J J O,k I B T,k D D E,k D K O,k A S J,k D G A,k D J O,k D J Q,k B J M,k B S I,k A J L,k F S F,k F Q S,k A S I,k B E F,k B F T,k A J K,k B I F,k J J T,k B F I,k E F D,k E Q R,k F B G,k I I M,k B F O,k A R Q,k D M G,k D M F,k J K F,k A F G,k B Q J,k G A G,k A I L,k E A D,k J I Q,k D D J,k I G K,k A I D,k D M L,k J I O,k B Q S,k B S M,k J G B]),
  ([N G J M,N E F G,N E G J],[k D D I,k B Q S,k J G B]), ([P J M Q,P F G J,P G J M,P B D G],[k A A G,k A A S,k J A B,k J D Q,k G Q J,k G M F,k A A R,k D A M,k E Q I,k A Q M,k F L M,k F B F,k G T T]),
  ([P K O S,P E G K,P B D G,P A D E,P L S T,P D E F,P F I K,P E K O,N E F L],[k A A B,k A A L,k A A Q,k A A S,k J D Q,k G J F,k D K O,k A A R,k B F B,k A S B,k A T L,k E Q A,k A S A,k A T K,k E A T,k G J K,k G J L,k D B D,k B R G,k F K B,k F E A,k D T A]), ([N E I K,N D E G,N E F L,N K O S,P M R S,P F K O,P F G J,P G J M,N D E L],[k A A B,k A A G,k A A I,k A A L,k A A S,k I R G,k J A B,k J D Q,k D K Q,k B M T,k B R G,k G B D,k G M F,k A S J,k F Q S,k A G G,k A G J,k A S I,k B I F,k D D B,k B R B,k E F D,k F B G,k J F R,k G B O,k B I Q,k I A T,k J E M,k B M R]),
  ([P F G J,P D E F,P L S T,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k A F D,k A F I,k F B T,k I B T,k E F I,k B L K,k D D E,k D K O,k A A R,k A S J,k D A M,k D J Q,k D J R,k B F B,k F F A,k A J L,k E O Q,k F Q S,k G A G,k G M D,k G M E,k A S I,k I G K,k A J K,k B I F,k J K I,k J E K,k A I M,k A G L,k G M F,k J K J,k B R B,k B T S,k B R T,k B E E,k J K K,k D M O,k D M F,k I G E,k J K L,k G B G,k E Q F,k F B G,k F K A,k D K E]), ([P F L O,P O S T,N M Q R,P B D G,P I J M],[k A A A,k A A B,k A A G,k A A I,k A A S,k I O O,k J A B,k J D Q,k I B T,k D A M,k D J R,k F B G,k D K E,k I D D,k F K A,k B E E,k E Q F,k D M O,k I G E])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P F I K,P D E F,N F G J,P L S T,P B D G,N E F L,P A D E,P E K O],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A Q,k A A S,k I O O,k J A B,k J D Q,k J J B,k J I Q,k E A J,k A Q D,k A O F,k A S J,k D J Q,k B F B,k A E I,k G M B,k D D L,k A S I,k I G K,k B S M,k A T K,k B R B,k J K K,k D M F,k J K O,k D E D,k G B E,k E F D,k E Q R,k D B D,k I A M,k F K B,k D M O,k I A T,k J J J]), ([P D E F,P L S T,N D E L],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k A F D,k A F I,k J K M,k B D D,k B L K,k D D E,k D K O,k A S J,k D G A,k B F B,k D G D,k F F A,k A J L,k F Q S,k A S I,k E F G,k A T K,k A J K,k B I F,k D D J,k A G L,k B R T,k J K Q,k B T F,k D D O,k A I J,k A K J,k F E F,k G M I,k J J A,k D B D,k D T Q,k F K M]),
  ([N G K O,N E L O,P L S T,N A L O,P D F I,N B L O,N D E L,N F G J,P G J M],[k A A B,k A A G,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J K R,k B D D,k D G B,k D B E,k D D E,k D G R,k I A M,k A A R,k D J O,k D J R,k B F B,k B O O,k D G D,k F Q S,k A J L,k D M O,k F D E,k A T K,k B I F,k A J K,k F Q M,k G A M,k F J M,k A G L,k B J O,k A G J,k B R T,k B R G,k F M O,k F D R,k D S E,k F G M,k G K J,k G K O,k I A T,k F K Q,k B S R,k D B I,k G D B]), ([P L O Q,P G J M,P E G K,P L S T,P D F I,N F G J,N D E L],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J K R,k D I R,k A A R,k A S J,k D G A,k E F D,k E Q R,k F A G,k B O O,k F Q Q,k A S I,k J K S,k B I B,k G B O,k G D A,k A G J,k B S Q,k B R G,k F J D,k F M O]),
  ([P G J M,P E G K,N D E L,N F G J,P D F I,P L S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A S,k I O O,k I R G,k J A B,k J K T,k F B T,k I B T,k D G B,k A S J,k D A M,k D G A,k D J Q,k D J R,k B S D,k D K E,k F Q S,k A S G,k I G K,k F Q L,k B I F,k I D D,k B J O,k F J L,k B E E,k D M O,k I G E,k D R T,k J J Q,k F D R,k E O B]), ([N D E G,P D F I,N F G J,N D E L,P L S T],[k A A B,k A A E,k A A L,k A A Q,k A A S,k I R G,k J A B,k D G B,k D I R,k A S J,k D G A,k D J M,k F Q Q,k A S I,k B I B,k B R B,k J L A,k A O T,k B Q S,k B S M,k A O R,k E M T,k G A Q,k F J D,k B J S,k A G J,k F D I,k B R G,k D R K]),
  ([P D E G,P E F G,N D E F,P E F K,N D E L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k A F R,k A F T,k B L K,k D D E,k D I R,k A A R,k D A M,k D E I,k D J O,k F F A,k F Q J,k F Q Q,k G A K,k A J A,k A L J,k E G J,k E G L,k F D E,k F E G,k A K E,k B I B,k B Q E,k D D B,k G B L,k A S T,k E F D,k J I K,k G R B,k F G R,k A T B,k D M O,k F L E,k G R S,k D A G,k B Q L,k G B J]), ([N F G J,N E L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A S,k I R G,k J A B,k J J O,k J K G,k A O F,k I B T,k D G B,k A A R,k A S J,k D A M,k D J Q,k F B T,k J K R,k F Q S,k I G K,k B O O,k B O S,k B I F,k D K J,k G F T,k A Q I,k B Q I,k J L D,k J L B,k B T F,k E S O,k G D D,k G F S,k D M F,k A O B,k D K A,k D K E,k I G F,k F J L,k E O I]),
  ([P I J M,P E L O,P E F L,P F G J,N L O Q,N D G J,N I L S,P I M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A S,k I O O,k I R G,k J A B,k B A Q,k I E F,k D K E,k I B T,k I D D,k D A R,k B I F,k D A M,k D J R,k I E B,k B E E,k E S B,k F J L,k D A T,k D M O,k G O K,k I G E,k D R T,k E M K,k B I L]), ([N L O Q,N E L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J J O,k J K G,k J L E,k D D B,k D K E,k I B T,k B D D,k B D L,k D K O,k A S J,k B L F,k D A M,k D E I,k D J Q,k B S D,k F Q T,k F B T,k J K R,k A G G,k D M J,k E S B,k F Q S,k E E T,k E G I,k I G K,k F Q G,k B O R,k B I F,k D K J,k F J L,k F S E,k J L F,k A J J,k A S G,k B R E,k D B O,k A J E,k B K A,k B Q S,k E O B,k F D S,k D R T,k J E G,k I D O,k I F K,k I G F,k F J B,k D B L,k D K A,k G Q L,k G F S]),
  ([N M R S,N D E F,P L O Q,P F G J,N D E L,N M Q R],[k A A B,k A A G,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k D D E,k D I R,k D K O,k A A R,k D L O,k D M O,k D A M,k B F B,k B G B,k E F D,k E Q R,k F A G,k F B G,k A J L,k F Q J,k F Q Q,k E E M,k E R E,k E S B,k F Q S,k G M D,k B A E,k B E A,k A J K,k B I B,k A E J,k B O R,k A K L,k F R O,k G M M,k A G L,k G O F,k A G J,k B I J,k B K A,k B Q S,k B R T,k B R G,k F J Q,k A B Q,k A M A,k F M O,k F A E,k F D S,k G O D,k J E G,k F G T,k J E I,k B T F]), ([N G J M,P B E L,P L S T,P E I K,P M R S,N B E I,N D G J],[k A A L,k A A S,k J A B,k B K A,k D A S,k A A R,k D A M,k I F I,k F D S,k G K J,k D S E]),
  ([P F I K,P M R S,N D E F,P L S T,N B L O,P B D G,N E L O],[k A A B,k A A L,k A A Q,k A A S,k J A B,k D D E,k A A R,k D A M,k D J R,k F Q J,k A Q M,k G D D,k A Q L,k F J B,k E M Q,k F M L,k G T A,k B Q I]), ([N E L Q],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J J O,k J K G,k J L E,k J L G,k D D E,k D I R,k D K O,k A A R,k D J Q,k F B T,k J K R,k A O B,k E Q R,k F Q Q,k F Q S,k G M D,k I G K,k F Q J,k B I B,k B I F,k J L I,k A K L,k J L K,k A G J,k B T F,k G M F,k B R G,k F J J,k F M O,k J L J]),
  ([N E L O,P L S T,P M R S],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I R G,k J D Q,k J E D,k J L L,k D I R,k D K O,k B F B,k A O A,k A O D,k E I S,k A R J,k G I L,k E Q R,k F B G,k F B M,k F Q Q,k F Q S,k J K R,k A R I,k B F E,k B I B,k B I F,k B Q K,k E E I,k E O J,k J L K,k A B T,k F J K,k A Q J,k B T F,k B T S,k A Q I,k F J J,k B K M,k G M D,k G B I,k J L B,k A F T]), ([P L S T,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J E D,k J L L,k J L M,k F B T,k I B T,k B L K,k D D E,k D I R,k D K O,k I F E,k A A R,k A S J,k B L F,k D A M,k D E I,k D J Q,k D J R,k B F B,k E I S,k A M E,k F A G,k A S I,k I G K,k I G E,k B D J,k F F A,k F Q Q,k F Q S,k J K R,k A M F,k D K E,k D K J,k B I B,k B I F,k F Q J,k A G J,k E B A,k E E T,k F J L,k B R G,k B R B,k E O I,k E O J,k E O K,k J J Q,k D M F,k B E M,k D M I,k E O B,k B B K,k D K A,k J L J,k B B J,k A S G,k J J S,k J L F,k G O O,k J L A,k B T F])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N L O Q,P D F I,N L S T],[k A A K,k J E D,k J L L,k E I S,k J J T,k B F T,k B G A]), ([P D F I,N L S T],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J E D,k J L L,k J L Q,k D D E,k D I R,k D K O,k A A R,k A S J,k D G A,k D J O,k D J Q,k B F B,k E I S,k B F F,k E R Q,k F A G,k I I M,k A R J,k A T L,k B B A,k A S I,k F Q Q,k F Q S,k B F E,k F R Q,k A R I,k A T K,k F R S,k B I B,k B I F,k E O J,k B I K,k A Q I,k F J J,k F J K,k F J M,k F J Q,k F L I,k B T S,k D B D,k B I J,k F L J,k G M I,k F T B,k B J B,k B O F,k D M L,k D S J,k I G K,k I B E]),
  ([N B E L,P F I K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I R G,k J A B,k J D Q,k J E D,k J L L,k J J B,k D K O,k A A R,k A S J,k D A M,k B F B,k E I S,k A T L,k A Q M,k A S I,k F Q S,k A T K,k F B F,k B R B,k B I F,k B B Q,k F J L,k F J M,k D K E,k D K G,k B K E,k D B D,k F A G,k F B G,k E E I,k G D D,k G B E,k F E E,k A B T]), ([N L S T],[k A A G,k A A K,k A A S,k J D Q,k J E D,k J L L,k J L R,k E I S,k B T F,k J L S,k E O J,k E O K,k B F E,k J J T,k B F F]),
  ([P B E L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J A B,k J D Q,k J E D,k J L L,k J L T,k D K O,k D A M,k B F B,k D S B,k E I S,k E O J,k E O K,k J L O,k B D J,k F Q S,k B F E,k D M O,k D M I,k B I F,k B F F,k J J R,k J A O,k J J Q,k B K A,k E O B,k F D S]), ([],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k I O O,k I R G,k J D Q,k J E D,k J L L,k J L T,k J M A,k B D L,k D D E,k D I R,k E I S,k J L O,k J L S,k B D K,k F J Q,k F Q Q,k D M O,k B T F,k B I J,k B I B,k B D T,k F J J,k F R O,k D I L,k F A G])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19)))))

set_option maxRecDepth 8192 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [N O R S,N R S T] := by by_contra hne; exact p10 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p12⟩
  have he13 : EvalCl fn [N I K M,N I K O] := by by_contra hne; exact p13 ⟨(by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne), (by cases hv : fn 6 8 11 <;> first | rfl | exact absurd ⟨N I K O, by simp, hv⟩ hne)⟩
  have he14 : EvalCl fn [P I K M] := ⟨P I K M, List.Mem.head _, p14⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2.main
