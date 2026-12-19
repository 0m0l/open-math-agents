import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1454 original clauses, 203
learned clauses, 7067 unit-propagation hints, max 78 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [N D E F], [N O Q R], [P J K M]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D F, .m3T A B D G, .m1F A B E F, .m3F A B E F, .m1T A B F G, .m3T A B F J, .m3F A B F K, .m3F A B J K,
  .m3F A B J O, .m1F A D E F, .m2F A D E F, .m3F A D E F, .m3F A D E G, .m3T A D E G, .m3T A D F G, .m3F A F J K,
  .m3T A G I L, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m2F B D E I, .m3F B D E I, .m1F B D F J,
  .m2F B D F J, .m1F B D G I, .m1F B D I J, .m1F B E F K, .m2T B E G I, .m3T B E G I, .m1F B E G L, .m1F B E I J
]
private def sp1 : List (OrigSpec) := [
  .m1F B F I J, .m2F B F J K, .m3F B F J K, .m3F B F J M, .m3F B F J O, .m1F B F K O, .m3F B F K O, .m2F B F M O,
  .m3F B F M O, .m1F B G I J, .m3F B G I J, .m1F B J K O, .m3F B K L M, .m1F B K M O, .m3F B K M O, .m1F D E F I,
  .m3F D E F I, .m3F D E F O, .m1F D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m2T D E G L,
  .m3T D E G L, .m1F D E I J, .m1T D E I L, .m2T D E I L, .m3T D E J M, .m2F D E J O, .m2F D F G I, .m3F D F G I
]
private def sp2 : List (OrigSpec) := [
  .m2T D F G O, .m1F D F I J, .m1F D G I J, .m2T D G I L, .m3T D G I L, .m2T D G I M, .m3T D G I M, .m2T D G I O,
  .m2T D G I Q, .m3T D G I Q, .m2T D G J L, .m3T D G J L, .m1T D G J M, .m2T D G J M, .m3T D G J M, .m3T D G J O,
  .m1F D I J M, .m3F D I L M, .m2T D I L Q, .m3T D I L Q, .m1T D I M O, .m2F E F G I, .m2T E F G L, .m1F E F I J,
  .m2T E F I L, .m3T E F I R, .m2F E F J K, .m3F E F J K, .m1T E F J M, .m1T E F J O, .m3T E F J O, .m3T E F J R
]
private def sp3 : List (OrigSpec) := [
  .m3F E F K O, .m3F E F K R, .m3T E F K R, .m3F E F K T, .m1T E F M O, .m3T E F M R, .m1F E F O R, .m1T E F O R,
  .m3F E F O R, .m3T E F O R, .m3T E F R T, .m1F E G I J, .m3F E G I J, .m1F E G I L, .m1T E G I L, .m2F E G I L,
  .m2T E G I L, .m3F E G I L, .m3T E G I L, .m1F E G I M, .m2F E G I M, .m2T E G I M, .m3F E G I M, .m3T E G I M,
  .m2T E G I O, .m3T E G I O, .m2T E G I Q, .m1T E G J L, .m2T E G J L, .m3T E G J L, .m3T E G J M, .m1T E G K M
]
private def sp4 : List (OrigSpec) := [
  .m2F E G L M, .m2T E G M O, .m3T E G M O, .m1F E I J M, .m1F E I J O, .m3T E I K M, .m1F E I L M, .m2F E I L M,
  .m3T E I L M, .m2F E I L O, .m3F E I M O, .m3T E I M O, .m2F E J K O, .m3F E J K O, .m2F E J M O, .m3F E J M O,
  .m3F E K L M, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M,
  .m3F F G I M, .m1F F G I O, .m3F F G I O, .m1F F G J M, .m1F F G J Q, .m1F F G K O, .m1F F G M O, .m2T F I J K
]
private def sp5 : List (OrigSpec) := [
  .m1F F I J L, .m1F F I J M, .m1F F I K M, .m1F F I K O, .m3T F I M O, .m1F F I M Q, .m3F F I M Q, .m2F F I M R,
  .m1F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m2F F J K Q, .m3F F J K Q, .m1F F J K R, .m2F F J K R,
  .m3F F J K R, .m2F F J K S, .m3F F J K S, .m2F F J K T, .m3F F J K T, .m1F F J L M, .m2F F J L M, .m2F F J L R,
  .m2F F J M O, .m3F F J M O, .m3F F J M Q, .m2F F J O R, .m2F F J R S, .m3F F J R S, .m1F F K L M, .m3F F K L M
]
private def sp6 : List (OrigSpec) := [
  .m3F F K L O, .m1F F K M O, .m2F F K M O, .m3F F K M O, .m3F F K M Q, .m3F F K M T, .m3F F K O Q, .m1F F K O R,
  .m1T F K O R, .m2F F K O T, .m3F F K O T, .m2F F K R S, .m3F F K R S, .m2F F K R T, .m2T F K R T, .m3F F K R T,
  .m2F F K S T, .m2F F M O R, .m2F F M R T, .m1F F O Q R, .m3F F O Q R, .m3F F O Q S, .m2F F O R S, .m1F F O R T,
  .m2F F O R T, .m2F F O S T, .m2T F Q R T, .m3T F Q R T, .m3F F R S T, .m1F G I J M, .m2F G I J O, .m2F G I J T
]
private def sp7 : List (OrigSpec) := [
  .m3F G I J T, .m1F G I L M, .m1T G I L M, .m2F G I L M, .m3F G I L M, .m1T G I L O, .m2T G I L Q, .m3T G I L Q,
  .m1T G I M O, .m2T G I M O, .m3F G I M O, .m3T G I M O, .m2T G I M Q, .m3T G I M Q, .m2T G I M R, .m1T G I O Q,
  .m2F G J K O, .m3F G J K O, .m2F G J K R, .m3F G J K R, .m3T G J L O, .m2F G J M O, .m3F G J M O, .m2T G J M R,
  .m3F G K L M, .m1T G L M O, .m2T G L M O, .m3T G L M O, .m1T G L M R, .m1T G L Q R, .m3T G L Q R, .m2T I J K L
]
private def sp8 : List (OrigSpec) := [
  .m3T I J K L, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K R, .m1T I J M O, .m1T I J M Q, .m2T I J M Q,
  .m2T I J M R, .m1F I J Q R, .m2F I K M O, .m2T I K O Q, .m1T I L M O, .m2T I L M O, .m3T I L M O, .m3F I L M Q,
  .m2F I M O Q, .m2T I M O Q, .m3F I M O Q, .m3T I M O Q, .m2F I M O R, .m3F I M O R, .m2F I M O S, .m2F I M Q R,
  .m2T I M Q R, .m3F I M Q R, .m2F I O Q R, .m1T J K L O, .m1T J K L R, .m1T J K M O, .m2T J K M O, .m1T J K M R
]
private def sp9 : List (OrigSpec) := [
  .m3T J K M R, .m3F J K O Q, .m1T J K O R, .m1F J K Q R, .m2F J K Q R, .m2F J K R S, .m3F J K R S, .m3T J L M O,
  .m1F J L M Q, .m2T J L M Q, .m3T J M O Q, .m2F J M O R, .m2T J O R S, .m2F K L O Q, .m2F K L O R, .m2F K L Q R,
  .m2F K M O Q, .m2F K M O R, .m2F K M O S, .m2F K M Q R, .m2F K M Q S, .m2F K M R S, .m2F K O Q R, .m3F K O Q R,
  .m2F K O Q S, .m3F K O Q S, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m2F K O S T, .m3F K R S T, .m3T K R S T
]
private def sp10 : List (OrigSpec) := [
  .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R, .m1T L M Q R, .m2T L M Q R, .m2T L M Q T,
  .m1F M O Q R, .m1T M O Q R, .m2F M O Q R, .m3F M O Q R, .m2T M O Q S, .m3T M O Q S, .m1F M Q R S, .m1F O Q R S,
  .m2F O Q R T, .m3F O Q R T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D G I,
  .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D G Q, .k5 A B D I L, .k5 A B D I O, .k5 A B D I Q, .k5 A B D J L
]
private def sp11 : List (OrigSpec) := [
  .k5 A B D J M, .k5 A B D K M, .k5 A B D L Q, .k5 A B E G I, .k5 A B E G L, .k5 A B E G Q, .k5 A B E I L, .k5 A B E I Q,
  .k5 A B F J L, .k5 A B F O R, .k5 A B G I L, .k5 A B G L Q, .k5 A D E G I, .k5 A D E G L, .k5 A D E G O, .k5 A D E G Q,
  .k5 A D E I L, .k5 A D E I M, .k5 A D E I O, .k5 A D E I Q, .k5 A D E J L, .k5 A D E M O, .k5 A D G I L, .k5 A D G I M,
  .k5 A D G I S, .k5 A D G L Q, .k5 A D G M O, .k5 A D I L Q, .k5 A E F K M, .k5 A E F M O, .k5 A E F R S, .k5 A E F R T
]
private def sp12 : List (OrigSpec) := [
  .k5 A E G I L, .k5 A E I L Q, .k5 A E I L R, .k5 A G I L Q, .k5 A G I M Q, .k5 A G I O Q, .k5 A G I Q R, .k5 A G L M O,
  .k5 A G L O Q, .k5 A G L Q R, .k5 B F I M Q, .k5 B F I M R, .k5 B F I M S, .k5 B F I O Q, .k5 B F J L O, .k5 B F J M O,
  .k5 B F J O Q, .k5 B G I L Q, .k5 B G I M Q, .k5 B G I M R, .k5 B G I O Q, .k5 B G L O Q, .k5 B I J K L, .k5 B I J K R,
  .k5 D E G I L, .k5 D E G I M, .k5 D E G I O, .k5 D E G I Q, .k5 D E G I S, .k5 D E G I T, .k5 D E G J L, .k5 D E G J M
]
private def sp13 : List (OrigSpec) := [
  .k5 D E G K L, .k5 D E G K M, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O, .k5 D E G M Q, .k5 D E G M R, .k5 D E G O Q,
  .k5 D E I K L, .k5 D E I L O, .k5 D E I L Q, .k5 D E I L R, .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O Q,
  .k5 D E J K L, .k5 D E J L O, .k5 D E J L Q, .k5 D E J M O, .k5 D E J M Q, .k5 D E J O R, .k5 D E L M O, .k5 D E L O Q,
  .k5 D E L O T, .k5 D E M O Q, .k5 D F I L O, .k5 D F I M O, .k5 D F I M Q, .k5 D F I M R, .k5 D F I O Q, .k5 D F J L O
]
private def sp14 : List (OrigSpec) := [
  .k5 D F L O Q, .k5 D G I J K, .k5 D G I K L, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R,
  .k5 D G I M S, .k5 D G I O Q, .k5 D G I O R, .k5 D G I O S, .k5 D G I Q R, .k5 D G I Q S, .k5 D G I R S, .k5 D G J K L,
  .k5 D G J M O, .k5 D G J M Q, .k5 D G L M O, .k5 D G L O Q, .k5 D G M O Q, .k5 D G O R S, .k5 D I J K L, .k5 D I J K Q,
  .k5 D I J K R, .k5 D I L M O, .k5 D I L O Q, .k5 D I L O T, .k5 D I M O Q, .k5 D I M Q R, .k5 D I M Q S, .k5 D I M R S
]
private def sp15 : List (OrigSpec) := [
  .k5 D I O R S, .k5 D J K O Q, .k5 D L M O Q, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R,
  .k5 E F I O Q, .k5 E F J L O, .k5 E F J M O, .k5 E F J M Q, .k5 E F J O Q, .k5 E F J O R, .k5 E F J R S, .k5 E F K M O,
  .k5 E F K O Q, .k5 E F K O S, .k5 E F K R S, .k5 E F L M O, .k5 E F M O Q, .k5 E F M O R, .k5 E F M Q R, .k5 E F M R S,
  .k5 E F O Q S, .k5 E G I J K, .k5 E G I K L, .k5 E G I L M, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q
]
private def sp16 : List (OrigSpec) := [
  .k5 E G I M R, .k5 E G I O Q, .k5 E G J K L, .k5 E G J L O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R,
  .k5 E G J O Q, .k5 E G K O Q, .k5 E G L M O, .k5 E G M O Q, .k5 E I J K L, .k5 E I J K Q, .k5 E I J K R, .k5 E I J K S,
  .k5 E I L M O, .k5 E I M O Q, .k5 E I M O S, .k5 E I M Q R, .k5 E I M Q S, .k5 E I M R S, .k5 E I O Q S, .k5 E I O R S,
  .k5 E J K O Q, .k5 E J M O Q, .k5 E L M O Q, .k5 E L M O R, .k5 E L M O T, .k5 E L M Q S, .k5 F I J K L, .k5 F I J K O
]
private def sp17 : List (OrigSpec) := [
  .k5 F I J K Q, .k5 F I J K R, .k5 F I J K S, .k5 F K R S T, .k5 F L M O Q, .k5 G I J K L, .k5 G I J K Q, .k5 G I J K R,
  .k5 G I J K S, .k5 G I L M O, .k5 G I L O Q, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L R S, .k5 G I M O Q, .k5 G I M O R,
  .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S, .k5 G I M R T, .k5 G I M S T, .k5 G I O Q S, .k5 G I O Q T,
  .k5 G I O R S, .k5 G I Q R S, .k5 G I Q S T, .k5 G J K O Q, .k5 G J K Q R, .k5 G J K Q S, .k5 G J L M O, .k5 G J L O Q
]
private def sp18 : List (OrigSpec) := [
  .k5 G J M O R, .k5 G J M Q T, .k5 G J M R S, .k5 G J O Q S, .k5 G J O R S, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S,
  .k5 G L M O T, .k5 G L M Q S, .k5 G L M R S, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S,
  .k5 G L R S T, .k5 G O Q S T, .k5 G Q R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K M O,
  .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T
]
private def sp19 : List (OrigSpec) := [
  .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L M Q, .k5 I J M O Q,
  .k5 I J M O R, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q S, .k5 I J O R S, .k5 I J Q R S, .k5 I J R S T,
  .k5 I K O R S, .k5 I K Q S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O T, .k5 I L M Q S, .k5 I L M R S, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L R S T, .k5 I M O R S, .k5 I M O S T, .k5 I M Q R S, .k5 I M Q R T, .k5 I M Q S T
]
private def sp20 : List (OrigSpec) := [
  .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T,
  .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T,
  .k5 M Q R S T, .k6 A B D E F R, .k6 A B E F K S, .k6 A B E F O Q, .k6 A B E F O S, .k6 A B E F O T, .k6 A B E F S T, .k6 A B F J K O,
  .k6 A B F J K R, .k6 A B F J K S, .k6 A B F J K T, .k6 A B F J M O, .k6 A B F J R S, .k6 A B F K M O, .k6 A B F K R S, .k6 A B F K R T
]
private def sp21 : List (OrigSpec) := [
  .k6 A B F K S T, .k6 A B F M R S, .k6 A B F O Q R, .k6 A B F O R S, .k6 A B F O R T, .k6 A B F O S T, .k6 A B F R S T, .k6 A B J K S T,
  .k6 A B J O S T, .k6 A B K M O R, .k6 A B K M Q R, .k6 A B K M R S, .k6 A B K O Q R, .k6 A B K R S T, .k6 A B O Q R S, .k6 A B O R S T,
  .k6 A D E F I J, .k6 A D E F J K, .k6 A D E F K O, .k6 A D E F K R, .k6 A D E F K S, .k6 A D E F K T, .k6 A D E F L R, .k6 A D E F M O,
  .k6 A D E F O R, .k6 A D E F O S, .k6 A D E F R S, .k6 A D E F R T, .k6 A D E F S T, .k6 A D E G J T, .k6 A D E G K R, .k6 A D E I J O
]
private def sp22 : List (OrigSpec) := [
  .k6 A D F J K O, .k6 A D F J K R, .k6 A D F M R S, .k6 A D F R S T, .k6 A D G J K O, .k6 A D G J K R, .k6 A E F K O S, .k6 A F J K R S,
  .k6 A F K M Q R, .k6 A F K R S T, .k6 A F O Q R S, .k6 A F O R S T, .k6 A G I J R S, .k6 A K M O Q R, .k6 A K O Q R S, .k6 A K O R S T,
  .k6 B D E F I J, .k6 B D E F J K, .k6 B D E F K O, .k6 B D E F K R, .k6 B D E F K S, .k6 B D E F K T, .k6 B D E F L M, .k6 B D E F L R,
  .k6 B D E F M O, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O R, .k6 B D E F O S, .k6 B D E F O T, .k6 B D E F Q S, .k6 B D E F R S
]
private def sp23 : List (OrigSpec) := [
  .k6 B D E F R T, .k6 B D E F S T, .k6 B D E G I J, .k6 B D E G I M, .k6 B D E G I O, .k6 B D E G J K, .k6 B D E G J O, .k6 B D E G L M,
  .k6 B D E I J O, .k6 B D E I J R, .k6 B D E I J T, .k6 B D E I M O, .k6 B D E I M R, .k6 B D E I O R, .k6 B D E I Q R, .k6 B D E J K O,
  .k6 B D E J K R, .k6 B D E J K S, .k6 B D E J M O, .k6 B D E J M R, .k6 B D E J O R, .k6 B D E K R S, .k6 B D E L M R, .k6 B D F J K O,
  .k6 B D F J K R, .k6 B D F J K T, .k6 B D F J M O, .k6 B D F K O R, .k6 B D F K Q R, .k6 B D F K R S, .k6 B D F M O R, .k6 B D F O Q R
]
private def sp24 : List (OrigSpec) := [
  .k6 B D G I J R, .k6 B D G I J T, .k6 B D G J K O, .k6 B D G J K R, .k6 B D G J K S, .k6 B D G J R S, .k6 B D J K O S, .k6 B D J K O T,
  .k6 B D J K R T, .k6 B D J K S T, .k6 B D J O R S, .k6 B D K R S T, .k6 B E G I J O, .k6 B E G J K O, .k6 B E J K R S, .k6 B E K M O R,
  .k6 B E O R S T, .k6 B F G I J O, .k6 B F G I J R, .k6 B F G I O R, .k6 B F G J K O, .k6 B F G M O R, .k6 B F I M O R, .k6 B F I M Q R,
  .k6 B F J K O R, .k6 B F J K O S, .k6 B F J K O T, .k6 B F J K Q R, .k6 B F J K R S, .k6 B F J K R T, .k6 B F J K S T, .k6 B F J L M R
]
private def sp25 : List (OrigSpec) := [
  .k6 B F J M O R, .k6 B F J M Q R, .k6 B F J M R S, .k6 B F J O Q R, .k6 B F J O R S, .k6 B F J O S T, .k6 B F J Q R T, .k6 B F J R S T,
  .k6 B F K M O R, .k6 B F K M O S, .k6 B F K M Q R, .k6 B F K M R S, .k6 B F K O Q R, .k6 B F K Q R T, .k6 B F K Q S T, .k6 B F K R S T,
  .k6 B F L M Q R, .k6 B F M O Q R, .k6 B F O Q R S, .k6 B F O R S T, .k6 B I M Q R T, .k6 B I O R S T, .k6 B J K R S T, .k6 B J O R S T,
  .k6 B K M O Q R, .k6 B K M Q R S, .k6 B K M Q R T, .k6 B K O Q R S, .k6 B K O Q R T, .k6 B K O R S T, .k6 D F K O Q R, .k6 D G M O Q R
]
private def sp26 : List (OrigSpec) := [
  .k6 D I M Q R T, .k6 D K M O Q R, .k6 E F O R S T, .k6 E G I J Q R, .k6 E G I K O R, .k6 E G I K O T, .k6 E G I K Q R, .k6 E G I K R T,
  .k6 E G I M Q R, .k6 E G I M R S, .k6 E G I O Q R, .k6 E G J K O R, .k6 E I L M Q R, .k6 E I M Q R T, .k6 E K M O Q R, .k6 E L O Q R S,
  .k6 F G I J O R, .k6 F G I J R S, .k6 F G I K Q R, .k6 F G I K R S, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I M O R, .k6 F G I M Q R,
  .k6 F G I O Q R, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K O T, .k6 F G J K Q R, .k6 F G J K R S, .k6 F G J K R T, .k6 F G J K S T
]
private def sp27 : List (OrigSpec) := [
  .k6 F G J L Q R, .k6 F G J M O R, .k6 F G J M O S, .k6 F G J M Q R, .k6 F G J M R S, .k6 F G J O Q R, .k6 F G J O S T, .k6 F G J R S T,
  .k6 F G K M Q R, .k6 F G K M R S, .k6 F G K Q S T, .k6 F G K R S T, .k6 F G L M Q R, .k6 F G L O Q R, .k6 F G M O Q R, .k6 F G O Q R S,
  .k6 F G O R S T, .k6 F I K O Q R, .k6 F I L Q R S, .k6 F I M Q R T, .k6 F J K O Q R, .k6 F J K O R S, .k6 F J K O R T, .k6 F J K O S T,
  .k6 F J K R S T, .k6 F J L M Q R, .k6 F J L O Q R, .k6 F J M O Q R, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J O Q R S, .k6 F J O R S T
]
private def sp28 : List (OrigSpec) := [
  .k6 F K L O Q R, .k6 F K M O Q R, .k6 F K M Q R S, .k6 F K M Q R T, .k6 F K O Q R S, .k6 F K O Q R T, .k6 F K O R S T, .k6 J M O Q R T,
  .k6 J M O R S T, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K M O Q R S, .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .k6 K O Q R S T,
  .j44 A G B F D E, .j44 A I B F D E, .j44 A I B F D G, .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I, .j44 A J B F D E,
  .j44 A J B F D G, .j44 A J B F D I, .j44 A J B F G I, .j44 A J B G D E, .j44 A J D E G I, .j44 A J D F E G, .j44 A J E F G I, .j35 A J B D E G
]
private def sp29 : List (OrigSpec) := [
  .j35 A J B D E I, .j35 A J B F G I, .j35 A J F B E I, .j35 A J F D E G, .j35 A J F D E I, .j44 A K B F D E, .j35 A K B D E F, .j35 A K B D E G,
  .j35 A K B D E I, .j35 A K B D F J, .j35 A K F B E G, .j35 A K F B E J, .j35 A K F B G J, .j35 A K F D E G, .j35 A K F D E J, .j35 A K F D G J,
  .j44 A L B F D E, .j44 A L B K D E, .j44 A L B K G I, .j44 A M B E D G, .j44 A M B G D E, .j44 A M B K G I, .j44 A M B K G L, .j44 A M D F E G,
  .j35 A M K B F J, .j35 A M K B F L, .j35 A M K D E F, .j35 A M K D F I, .j35 A M K D F L, .j35 A M K E F J, .j35 A M K G I L, .j35 A O B D E F
]
private def sp30 : List (OrigSpec) := [
  .j35 A O B D F K, .j35 A O B F J K, .j35 A O F B E K, .j35 A O F B G K, .j35 A O K B F J, .j35 A O K D E F, .j35 A O K D E G, .j35 A O K E I M,
  .j44 B J E G D I, .j35 B J F D E G, .j35 B J F D E I, .j35 B J F D F I, .j35 B J F D G I, .j35 B J F E G I, .j35 B J F F G I, .j35 B K D D E F,
  .j35 B K F D E F, .j35 B K F D E G, .j35 B K F D E J, .j35 B K F D G J, .j35 B K F E G J, .j44 B L E J D G, .j44 B L F J D E, .j44 B L F J D G,
  .j44 B L F J D I, .j44 B L F J G I, .j44 B L F K D E, .j44 B L F K D G, .j44 B L F K D I, .j35 B L K D E F, .j35 B L K D E G, .j35 B L K D E I
]
private def sp31 : List (OrigSpec) := [
  .j35 B L K D G I, .j44 B M E G D I, .j44 B M E I D L, .j44 B M E J D G, .j44 B M E J D I, .j44 B M E J D L, .j44 B M E K D I, .j44 B M F J D E,
  .j44 B M F J D G, .j44 B M F J D I, .j44 B M F J G L, .j44 B M F K D G, .j44 B M F K D I, .j44 B M F K D J, .j44 B M F K E I, .j44 B M F K G L,
  .j44 B M G J D I, .j44 B M G K D I, .j44 B M J K D E, .j44 B M J K F J, .j35 B M F D E L, .j35 B M F D I L, .j35 B M F E J L, .j35 B M I D E L,
  .j35 B M K D E F, .j35 B M K D E G, .j35 B M K D E I, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D G I
]
private def sp32 : List (OrigSpec) := [
  .j35 B M K D G L, .j35 B M K D I L, .j35 B M K D J L, .j35 B M K E G I, .j35 B M K E I L, .j35 B M K E J L, .j35 B M K F G I, .j35 B M K F I L,
  .j35 B M K F J L, .j44 B O E J D G, .j44 B O F J D I, .j44 B O F L D G, .j35 B O E F J K, .j35 B O F D E G, .j35 B O F D E K, .j35 B O F D G K,
  .j35 B O F D G M, .j35 B O F D I J, .j35 B O F D J K, .j35 B O F D J M, .j35 B O F E G K, .j35 B O F E J K, .j35 B O F E J M, .j35 B O F F J K,
  .j35 B O F G J K, .j35 B O I F J K, .j35 B O J F J K, .j35 B O J F J M, .j35 B O K D E F, .j35 B O K D E I, .j35 B O K D E L, .j35 B O K D G I
]
private def sp33 : List (OrigSpec) := [
  .j35 B O K D J M, .j35 B O K E I M, .j35 B O K F G I, .j35 B O K F I M, .j35 B O K F J K, .j35 B O K F J M, .j35 B O K F K M, .j35 B Q O E I M,
  .j35 B Q O F I M, .j35 B Q O F J M, .j35 B R F D I J, .j35 B R F D J K, .j35 B R F E M O, .j35 B R F G J K, .j35 B R F G M O, .j35 B R K D E F,
  .j35 B R K D F M, .j35 B R K E I O, .j35 B R K E L O, .j35 B R K F I M, .j35 B R K F I O, .j35 B R K F J M, .j35 B R K F L O, .j35 B R O D E F,
  .j35 B R O E I M, .j35 B R O F I M, .j35 B R O F J K, .j35 B R O K M Q, .j44 D L E K G I, .j44 D L F K G I, .j44 D M E G I L, .j44 D M E I G L
]
private def sp34 : List (OrigSpec) := [
  .j44 D M E J G I, .j44 D M E J G L, .j44 D M E K G I, .j44 D M E K G L, .j44 D M E K I L, .j44 D M F I G L, .j44 D M F J E G, .j44 D M F J E I,
  .j44 D M F J G L, .j44 D M F J I L, .j44 D M F K E I, .j44 D M F K G L, .j44 D M F K I L, .j44 D M G I E L, .j44 D M G I I L, .j44 D M G J I L,
  .j44 D M G K I L, .j44 D M J K G L, .j35 D M F G I L, .j44 D O E I G L, .j44 D O F J G I, .j44 D O F M G L, .j35 D O F G I J, .j44 D Q E I G L,
  .j44 D Q J M G L, .j44 D R F J G Q, .j44 D R G I L Q, .j44 D R G M I Q, .j44 D R I M G Q, .j44 D R J L G Q, .j44 D R J M G L, .j44 D R J M G Q
]
private def sp35 : List (OrigSpec) := [
  .j44 D R J M I Q, .j35 D R F J M O, .j35 D R K G L M, .j35 D R K M O Q, .j44 E L F J G I, .j44 E L F K G I, .j44 E M F I G L, .j44 E M F J G I,
  .j44 E M F J G L, .j44 E M F J I L, .j44 E M F K G I, .j44 E M F K G J, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M G I I L,
  .j44 E M G J I L, .j44 E M G K I L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M F G I L, .j35 E M K G I L, .j44 E O F J G I,
  .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K I L, .j44 E O F K I M, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L, .j44 E O G M I L
]
private def sp36 : List (OrigSpec) := [
  .j44 E O I M G L, .j44 E O J K G I, .j44 E O L M G I, .j35 E O F G I J, .j35 E O F G I K, .j35 E O F G I M, .j35 E O F G J K, .j35 E O F G J M,
  .j44 E Q F J G I, .j44 E Q F K G I, .j44 E Q F K I M, .j44 E Q F K L M, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M I L, .j44 E Q F O G I,
  .j44 E Q F O G L, .j44 E Q F O I L, .j44 E Q F O I M, .j44 E Q F O J K, .j44 E Q F O J L, .j44 E Q F O J M, .j44 E Q G K L M, .j44 E Q G O I M,
  .j44 E Q G O J M, .j44 E Q I M G O, .j44 E Q I O G I, .j44 E Q K O G I, .j44 E Q K O I M, .j35 E Q F G I K, .j44 E R F J G I, .j44 E R F J I M
]
private def sp37 : List (OrigSpec) := [
  .j44 E R F J I Q, .j44 E R F K G O, .j44 E R F K I M, .j44 E R F K I O, .j44 E R F K L O, .j44 E R F M G O, .j44 E R F M I O, .j44 E R F M J O,
  .j44 E R F M M O, .j44 E R F O G I, .j44 E R F O I L, .j44 E R F O I M, .j44 E R F O I Q, .j44 E R F O J K, .j44 E R G K I O, .j44 E R G K L O,
  .j44 E R G K M O, .j44 E R G O I M, .j44 E R G O J K, .j44 E R G O J M, .j44 E R I L G Q, .j44 E R I M G I, .j44 E R J M G Q, .j44 E R J M I Q,
  .j35 E R F G I J, .j35 E R F G I K, .j35 E R F G I O, .j35 E R F G I Q, .j35 E R F G J K, .j35 E R F G J O, .j35 E R F G L M, .j35 E R F G M O
]
private def sp38 : List (OrigSpec) := [
  .j35 E R F G O Q, .j35 E R F I K Q, .j35 E R F I L M, .j35 E R F I M O, .j35 E R F I M Q, .j35 E R F I O Q, .j35 E R F J K O, .j35 E R F J K Q,
  .j35 E R F J M O, .j35 E R F J M Q, .j35 E R F K M Q, .j35 E R F L O Q, .j35 E R F M O Q, .j35 E R K G I L, .j44 E S F R G I, .j44 E S F R I Q,
  .j44 E S F R J K, .j44 E S F R K M, .j44 E S O R J O, .j35 E S F G I J, .j35 E S F G I O, .j35 E S F G I R, .j35 E S F G M R, .j35 E S F I M R,
  .j35 E S F J K R, .j35 E S F J M R, .j35 E S F K M R, .j44 E T F R J K, .j35 F M K G I L, .j35 F M K G J L, .j44 F O L M G I, .j35 F O K G I L
]
private def sp39 : List (OrigSpec) := [
  .j35 F O K G I M, .j35 F O K G J K, .j35 F O K G J M, .j44 F Q K O I M, .j44 F Q K O J M, .j44 F Q M O I M, .j44 F Q M O J M, .j44 F Q M O K M,
  .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G I M, .j35 F Q O G J K, .j35 F Q O G J L, .j35 F Q O G J M, .j35 F R K G I M, .j35 F R K G I O,
  .j35 F R K G I Q, .j35 F R K G J O, .j35 F R K G L O, .j35 F R K G M O, .j35 F R K G O Q, .j35 F R K I L M, .j35 F R K I M O, .j35 F R K I M Q,
  .j35 F R K J K Q, .j35 F R K J L M, .j35 F R K J L O, .j35 F R K J L Q, .j35 F R K J M O, .j35 F R K J M Q, .j35 F R K J O Q, .j35 F R K L O Q
]
private def sp40 : List (OrigSpec) := [
  .j35 F R K M O Q, .j35 F R M K M Q, .j35 F R O G I M, .j35 F R O G J K, .j35 F R O G J M, .j35 F R O I M Q, .j35 F R O J M Q, .j35 F R O K M Q,
  .j44 F S O R G I, .j35 F S K G Q R, .j35 F S K I M O, .j35 F S K I M R, .j35 F S K J L R, .j35 F S K J M O, .j35 F S K J M R, .j35 F S K M Q R,
  .j35 F S K O Q R, .j35 F S O G I K, .j35 F S O G J K, .j35 F S O I M R, .j35 F S O J K Q, .j35 F S O J K R, .j35 F S O J M R, .j35 F S O K M R,
  .j35 F S O K Q R, .j35 F S Q J K R, .j35 F S R G I K, .j35 F S R G J K, .j35 F S R I M Q, .j35 F S R J K O, .j35 F S R J K Q, .j35 F S R J K R
]
private def sp41 : List (OrigSpec) := [
  .j35 F S R J M Q, .j35 F S R K M Q, .j35 F S R K O Q, .j35 F S R M O Q, .j44 F T R S G I, .j44 F T R S J K, .j35 F T K G I J, .j35 F T K I M O,
  .j35 F T K J K R, .j35 F T K J K S, .j35 F T K J M O, .j35 F T K J Q R, .j35 F T K M R S, .j35 F T K O R S, .j35 F T M J K O, .j35 F T M O R S,
  .j35 F T O J K O, .j35 F T O J K R, .j35 F T O J K S, .j35 F T O M O S, .j35 F T R G I J, .j35 F T R I Q S, .j35 F T R J K O, .j35 F T R J K Q,
  .j35 F T R J K R, .j35 F T R J K S, .j35 F T R J O S, .j35 F T R J Q S, .j35 F T R J R S, .j35 F T R K O S, .j35 F T R K Q S, .j35 F T R K R S
]
private def sp42 : List (OrigSpec) := [
  .j35 F T R O Q S, .j35 F T R O R S, .j35 F T S G L M, .j35 F T S I Q R, .j35 F T S J K O, .j35 F T S J K R, .j35 F T S J O R, .j35 F T S K M Q,
  .j35 F T S K O Q, .j35 F T S O Q R, .j44 G M J K I L, .j44 G O J K I L, .j44 G O L M I J, .j44 G Q I M L O, .j44 G Q I O M O, .j44 G Q J K L O,
  .j44 G R I M L Q, .j44 G R J K I Q, .j44 G R J K L M, .j44 G R J K L O, .j44 G R J K L Q, .j44 G R J M I Q, .j44 G R K O J K, .j44 G R L M I Q,
  .j35 G R J L O Q, .j35 G R J M O Q, .j35 G R O K M Q, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O
]
private def sp43 : List (OrigSpec) := [
  .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J L M Q, .j44 I R J O L Q, .j44 I R J O M Q, .j44 I R K O L Q,
  .j44 I R K O M Q, .j44 I R L M O Q, .j35 I R J L M Q, .j35 I R J L O Q, .j35 I R J M O Q, .j44 I S J K L R, .j44 I S J K M Q, .j44 I S J K M R,
  .j44 I S J K O Q, .j44 I S J O M Q, .j44 I S J O M R, .j44 I S J Q L O, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K O M R, .j44 I S K Q M O,
  .j44 I S K Q M R, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S M O Q R, .j35 I S J O Q R, .j44 I T J K O Q, .j44 I T J K Q R, .j44 I T J K R S
]
private def sp44 : List (OrigSpec) := [
  .j44 I T K O Q R, .j44 I T K O Q S, .j44 I T K Q O S, .j44 I T K R O Q, .j44 I T K R Q S, .j44 I T K S O Q, .j44 I T K S Q R, .j44 I T M O Q R,
  .j44 I T M O R S, .j44 I T R S O Q, .j35 I T J M Q R, .j35 I T J M Q S, .j35 J R K L O Q, .j35 J R K M O Q, .j35 J S K L M R, .j35 J S K M O Q,
  .j35 J S K O Q R, .j35 J T K M Q R, .j35 J T K O R S, .j35 K R Q M O Q, .j44 K S O R M Q, .j35 K S O M Q R, .j35 K S Q M O Q, .j35 K S R M O Q,
  .j44 K T Q S M O, .j44 K T R S L O, .j44 K T R S M O, .j44 K T R S M S, .j44 K T R S O Q, .j44 K T R S O S, .j35 K T O M Q R, .j35 K T O M R S
]
private def sp45 : List (OrigSpec) := [
  .j35 K T Q M O S, .j35 K T R M O Q, .j35 K T R M Q R, .j35 K T R M Q S, .j35 K T R O Q S, .j35 K T R O R S, .j35 K T S M O Q, .j35 K T S O Q R,
  .j44 L S M O Q R, .j44 L S M R O Q, .j44 L T M O R S, .j44 L T R S O Q, .j44 M T R S O Q, .j44 M T R S O R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13))) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))) (.node (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19))) (.node (.leaf sp20) (.node (.leaf sp21) (.leaf sp22)))))) (.node (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27)))) (.node (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30))) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))))) (.node (.node (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))) (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.leaf sp40) (.node (.leaf sp41) (.leaf sp42))) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N I M O,P J K T,P D E G,N E I L,N B F G,N B K M,N F J M,N M O Q],[k A A J,k A A K,k A A M,k B S L,k D B S,k A B T,k A A D,k A L G,k F A J,k E A I,k B J R,k F G I,k E L R,k B I L,k D M J,k E T I]), ([P J K O,P D E G,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k D D O,k E D J,k A L S,k E R I,k E I K,k D A T]),
  ([N B F J,P B D I,P Q R T,P M Q R,P D I M,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k E T I,k D D O,k E R I,k B A T,k D I F,k D I G,k E K M,k A L S,k D A T,k E L L,k E L A,k G M O,k D B E,k D J F,k E T L,k E I K,k F S T,k D I L,k E E L]), ([N E G I,N I M Q,P Q R T,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A Q,k A A F,k D R S,k A A D,k B A T,k D I F,k D I G,k E L L,k E F J,k E L A,k G M O,k D D J,k D J F,k D J T,k F B E,k F A L,k F S L,k A J T,k B M G,k A F F,k A J R,k G O Q,k A G A,k D I L,k B I L,k E F L,k E L D,k F S R,k B S L,k G O R,k F E D,k B T K,k G O O,k G L S]),
  ([P B F J,N I M Q,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K M,k D D O,k D E D,k A A F,k A D T,k D R S,k B A T,k D I F,k D I G,k D I I,k G O S,k D R R,k B B E,k E L L,k G M O,k B F A,k D S T,k B T E,k D J O,k D G D,k D J F,k E D J,k E E M,k E E E,k D I L,k F L G,k A R E,k E F L,k D F I,k F E D,k G K O,k F J F,k F J G,k A Q B,k D M J,k D E O,k B J M,k A Q A,k F E A,k D Q D,k E L S,k F K K,k B O M]), ([N F J M,N B F J,N I M Q,N D E L,P E G I,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k D E D,k D R S,k A A D,k F J F,k F J G,k B R E,k A F F,k E R L,k B I G]),
  ([N G I M,N I M Q,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A T M,k B R E,k D E S,k G O T,k D E D,k A A F,k A A D,k D I F,k D I G,k D F I,k E R L,k E L L,k E F J,k E L A,k G K O,k B I G,k D D J,k D G D,k A Q B,k F A L,k A Q A,k A F F,k D S D,k F J L]), ([N I M Q,P Q R T,N Q R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K M,k G Q B,k D R S,k B A T,k D I F,k D I G,k G O S,k B B E,k E L L,k E L A,k F J F,k D J O,k D J F,k F J J,k D R T,k D S D,k F S R,k G E J,k G E K,k G L F,k F L G,k D F I]),
  ([P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A R,k B S E,k D B L,k D D O,k D E D,k D I B,k A A F,k A A D,k B G S,k A A E,k D I F,k D I G,k B A Q,k A L S,k D R R,k E L J,k B G R,k G Q D,k E L L,k B F R,k D D J,k D G D,k D L B,k D L I,k E F B,k E F R,k E G M,k E I F,k E K A,k G I T,k G L J,k G M O,k G M T,k F A F,k A G R,k A L E,k A S S,k F J E,k E K G,k A S R,k D T J,k G E E,k E I O,k B I R,k A F F,k A S Q,k B J R,k D S D,k D A T,k E B G,k B I G,k D Q M,k E A S,k B M G,k B Q T,k E G D,k E G F,k G J G,k G K J,k E K E,k B R I,k B S S,k F K I,k E L D]), ([N K O Q,P I O R,P E G I,N D G I,P K O T,N I K Q],[k A A A,k A A J,k A A K,k A A M,k B B K,k D I L,k B R I,k G F E,k F Q J,k D S R]),
  ([N E F R,N K R S,N D G I,P I M Q,P F I O,P I M O,P E G I,P I O R,P E L M,P M Q R],[k A A A,k A A B,k A A G,k A A O,k F Q J,k B Q S,k B A R,k A A F,k B R I,k F Q G,k B A Q,k G J L,k B Q T,k D L B,k F Q I,k G K J]), ([P M Q R,P F K O,P I M O,P A E F,P R S T,N D G I,P I M Q,P E G I,P E L M,P K O T,P I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F A,k E G G,k A R J,k B Q S,k G I T,k B A R,k A A F,k A M Q,k A O I,k D I I,k A F D,k B K F,k A R I,k E K G,k B A Q,k A O A,k B F A,k A B M,k D S M,k B Q T,k F L A,k E G E,k G J E,k E K Q,k D L E,k B D B,k G Q F,k G Q G,k E K B,k D Q J,k D Q K,k D I O,k G D T,k G F M,k D L B,k D L G,k G I M,k G K F,k G D O]),
  ([N M Q R,N Q R S],[k A A G,k A A O,k D L I,k A A F,k B G J,k B F T,k B G K]), ([P J K Q,N I K Q,P I O S,P I M O,N F R T,N F R S],[k A A G,k A A K,k A A F,k G D O,k G F F,k G K F,k G K T,k D L G]),
  ([N D G I,N E F K,N F R S,P E G I,N F R T,P R S T,P I M Q,P K O T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A F A,k B A R,k A F O,k A A F,k G F E,k A A E,k B A Q,k A F Q,k D I M,k G Q J,k B Q T,k B F E,k B D I,k E G G,k G D J,k E G E,k A G E,k B K F,k B R D,k A G D,k A B O,k B B M,k A B J,k B B O,k A G S,k A F J,k B Q E,k G Q I,k F K I,k B R I,k B R K,k G Q K,k G I M,k D L B,k D L D,k G J R,k G L D,k G F I]), ([N M O Q,N L M Q,N J R S,P I M Q,N D E G,P D G I,N E F K,N F K M,N K R T,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k D E D,k A A F,k A A D,k D G D,k D L B,k F J L,k G O B,k A F G,k D L K,k A F F,k G K B,k B I G,k E A R])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N F K O,N J K Q,N E F K,N F R T,N F R S,P M Q R,P I M Q,N J R S,P D G I,P K O Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S F,k D E E,k D I S,k G I T,k D I B,k A A F,k A B T,k A A D,k D I F,k D S T,k G F G,k A Q R,k E A G,k A R A,k F J D,k A F S,k D E I,k G I K,k G Q M,k E F G,k G I M,k B Q K,k E D F,k G D L,k D D M,k D G I,k D L K,k F A L,k F J L,k G F O,k A F F,k B J M,k F L J,k B I G,k B O L,k E R L,k E L S,k D M G]), ([N J K Q,N E F K,P E G I,P M Q R,P I M Q,N F R S,N F R T,P K O Q,N J R S,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k G Q O,k D B M,k D I S,k D I B,k A A F,k D I F,k A R E,k E E L,k E F O,k G D T,k G F O,k A D T,k D L B,k D L M,k E R J,k E K S,k E K R,k G I L,k F F M,k B O I,k D E I,k F J M]),
  ([P I M Q,P K O Q,P E G I,N F R S,N F R T,P R S T,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G F L,k B A R,k D B L,k D E D,k A A F,k A B T,k A A D,k B F F,k E K B,k E L Q,k D I F,k D I J,k B F E,k D I O,k D I Q,k G Q J,k G I T,k G J B,k A O Q,k B E B,k A Q F,k D S A,k E G A,k D S F,k G Q L,k D A A,k G Q Q,k A O M,k E D K,k G D O,k G F F,k A O L,k E R J,k E R L,k B F B,k B F G,k E A L,k B I G,k B I I,k D L B,k E F Q,k E K S,k A Q O,k F G K,k F F M,k B A I,k D G F,k D G G,k D G I,k D E I,k G M R,k G M G,k E G L,k D G O,k G F K,k B O I,k G K A]), ([P J K Q,N F K M,N I M Q,P E G I,N F R S,P K Q R],[k A A A,k A A J,k A A K,k A A M,k A A Q,k G A G,k G D O,k D I J,k D S A,k B F B,k F J J,k D E T]),
  ([N E F K,P M O Q,N I M Q,P R S T,P E G I,P E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B T,k A I T,k D B L,k D D O,k D E D,k D I A,k A A F,k A B T,k D S Q,k D S R,k D I F,k D I G,k D I J,k D R R,k D S T,k G F Q,k E F G,k E K S,k G M A,k B T D,k B F D,k D I T,k G M F,k A Q Q,k F J J,k G Q S,k F A M,k G F G,k F J D,k D E T,k D F A,k D E I,k G O A,k F J M,k D G S,k D L M,k G I L,k B O I,k B Q J,k D T L,k E R J,k F B F,k F M I,k D M G,k B J O,k E L S]), ([P M O Q,N I M Q,P E G I,P R S T,P E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G Q T,k D E D,k D I A,k A A F,k D R S,k F E Q,k D I F,k D S A,k D S D,k D S T,k A I Q,k E F G,k G A R,k A O Q,k A E L,k F A G,k D I T,k G J A,k A J D,k F K L,k D O M,k G E L,k B L D,k D F E,k E O E,k E O T,k B J M,k D E I,k F K M,k G I O,k D G J,k G O I,k E Q E,k B L G]),
  ([P O R S,P K O R,P R S T,P E F R],[k A A J,k A A M,k E F M,k D S R,k F D L,k G F S,k A J I]), ([N F K R,N M O Q,P E G I,P F I M,P M O R],[k A A A,k A A J,k A A K,k A A M,k A A Q,k G A E,k D R S,k B A T,k D E O,k D J F,k F J F,k G A L]),
  ([P K O Q,P E F R,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D B L,k D D O,k D E D,k A A F,k D R S,k D S Q,k D S R,k B F F,k D I F,k D R R,k D S T,k A I Q,k G R B,k G Q R,k D L E,k B T E,k G R A,k D G D,k D L B,k G R D,k G D T,k D S A,k G F Q,k A R A,k D I T,k F J J,k F J L,k D E O,k B J M,k E D E,k F K K,k B O M,k E L S,k E R J,k D M G]), ([N G I M,N I M Q,P R S T,P J K O,N D E G,P G L M,P E F R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B R E,k D E T,k D E D,k A O K,k D L S,k D S Q,k F F F,k D I G,k A O J,k G D S,k D R T,k F J L,k A F G,k B J M,k A F F,k B I G,k E R L,k E D G,k F B L,k G M B,k D O Q,k E B R,k E Q Q,k A J F]),
  ([N I M Q,P E F R,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k G Q E,k G R A,k G R E,k D B L,k D E D,k A A F,k D S Q,k D S R,k D I G,k D K O,k D I L,k A J K,k D S T,k D G D,k D L B,k A O K,k G R F,k A O J,k F J T,k D R T,k F J J,k A R B,k G B F,k G D S,k D S K,k D K Q,k F L E,k G F O,k G F R,k D F M,k F M A]), ([P F K M,P G L M,P I M Q,P E G I,N F R T,P O Q S,N L M Q,P J M Q,P M Q R,N F R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k D B L,k D E D,k A M Q,k A O G,k A A D,k A M T,k E D S,k G B E,k G D R,k A O E,k E R J,k D S K,k D L K,k G F D,k G F R,k F L Q,k F L T,k B R M,k F F Q,k E R L,k B I G]),
  ([N E F O,P Q S T,P E G I,P R S T,P E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A J I,k G R E,k G R G,k B A R,k D E D,k D I D,k A A F,k A B T,k D L S,k D S Q,k D S R,k A A E,k B A T,k D I G,k D I I,k D I L,k B A Q,k B E M,k G F B,k G F S,k G Q J,k B E R,k A O K,k G F E,k B F R,k G L K,k D L E,k D G D,k D L B,k A O J,k D J J,k B E S,k G F R,k G R I,k E A K,k E D G,k F L Q,k F G K,k B I G,k E R L,k B Q T,k B R M,k E G B,k G K S]), ([P E F O,P B O R,P R S T,P F M R,P A D E],[k A A G,k A A M,k A A F,k D Q G,k E Q Q,k A R S,k D O Q,k D L E]),
  ([P E F R,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R E,k G R G,k D D O,k D E D,k D I D,k A A F,k D S Q,k D S R,k F F F,k A A E,k D I G,k D I I,k D I J,k D I L,k D R R,k D S T,k B E M,k G Q J,k B E R,k A O K,k G D M,k A I I,k B F R,k B D I,k B F A,k G I T,k D G D,k D L B,k A O J,k B E T,k A O F,k B E B,k D R T,k D L G,k E G A,k G F J,k B B F,k G R I,k F J L,k B J M,k G R K,k F L A,k G R J,k G J S,k D L K]), ([P I M Q,N F R T,P E G I,P R S T,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k D B L,k D E D,k D I D,k A A F,k A M Q,k A B T,k A A D,k A A E,k D I G,k D I I,k A J K,k F Q G,k G Q J,k B D I,k G I T,k G J E,k B D F,k A O R,k E K G,k F Q L,k B B I,k A O Q,k A Q K,k G Q R,k B B F,k A I S,k G F S,k B E M,k B E R,k D F K,k B T R,k D L E,k B F R,k B D A,k D D J,k D G D,k D L B,k A O A,k B D B,k B E S,k G R I,k G Q G,k E A K,k E D G,k F G K,k E R L,k B I G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P I M O,P A D E,N I M Q,P B F J,P M O R,N E F R],[k A A A,k A A B,k A A K,k A A M,k F R A,k G I S,k D D O,k B O M,k D M G,k D O R,k E L S,k B T E,k E D E]), ([N E F K,P O Q S,P R S T,N I M Q,N O R S,P D G I,N F K M,P G L M,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B K L,k B T Q,k F J L,k F J J,k G R G,k D B L,k D D O,k D E D,k A A F,k A I K,k A A D,k A T M,k D R R,k D S T,k D L E,k A T L,k B T E,k A F G,k B J M,k B O D,k A F F,k A B I,k F Q Q,k B I G,k A T G,k E R L,k D F G,k A D T,k G R O,k A D S,k D E O,k D R M,k G M F,k E Q K,k E D L,k E E Q,k G J A,k G L M,k F O A,k B Q O,k B T J,k B O Q,k E Q G,k E M R,k E L S,k A B F,k F F B,k D O M]),
  ([P B F J,P K R S,P R S T,P E F K,N F M O,N O R S,N E I Q,N J K S,P O Q S,P A E F,P E G I,N A K M,P F J M,N B K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B E E,k E Q G,k E Q M,k D B Q,k D E G,k G J R,k B A R,k A A F,k A B T,k F A G,k A A T,k A I F,k D S T,k D J D,k F A O,k F K L,k B J F,k B T G,k F B G,k D F G,k B Q Q,k F J B,k G L L,k D E J,k G I Q,k D G M,k F K M,k B J M,k E O E,k D O M,k F E S,k F F B,k B O Q,k E L S]), ([P O Q S,P G L M,P E G I,N F R T,P R S T,N O R S,P D G I,N I M Q,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k G R Q,k D B L,k D D O,k D E D,k A A F,k D R S,k A A D,k D I F,k B K O,k A I J,k A I S,k D S D,k E R Q,k D R R,k D S T,k D L E,k F R R,k B T E,k G J R,k A M E,k G R D,k B T G,k G A A,k D R M,k E F G,k E L M,k G A R,k G L Q,k G M F,k A M I,k B O B,k F A G,k B T J,k B E E,k E B K,k G A B,k A K R,k F K L,k F A L,k A T Q,k B L D,k D F G,k D F J,k F R Q,k G R R,k E R J,k E R L,k B O Q,k B I G,k F O E,k A F F,k F I T,k G E L,k F K M,k D K E,k G O I,k D G M,k E Q O,k G I Q,k D E J]),
  ([N B F J,N O Q S,N F R T,P E G I,P M Q R,N F K M,P G L M,N D F O,N I M Q,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D B L,k D E D,k A A F,k A B T,k A A D,k B A T,k D I F,k D I G,k E R J,k E R L,k F I E,k D L B,k B O M,k B I G,k B I J,k D J L,k E F G,k A K A,k A F R,k A K R,k F A L,k A F F,k G Q A,k F J L,k F A O,k D S A,k D S D,k G A B,k G A M,k G A O,k D G S,k D J J,k F I B,k G O A,k D F E,k G E G,k G J A]), ([P G L M,N O R S,P E G I,N F R T,P D G I,N E F O,P R S T,N F K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k D B L,k D E D,k A B T,k D R S,k A A E,k D I G,k A J K,k D S T,k F L A,k G Q J,k D J M,k G R M,k F Q M,k G R S,k D A G,k D G A,k E A Q,k G R T,k E E A,k F K F,k D F E,k G J A,k A O R,k E D M,k A O Q,k A I S,k F J J,k F J L,k D E T,k B M T,k G O A,k G G M,k D L M]),
  ([N O Q S,P I L M,N E F R,N D E G,N G L M,P M Q S,P B F J,N F R T,P R S T,N J K Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A T A,k B G L,k D D R,k A A F,k A D T,k D I F,k D I G,k A T B,k B G M,k D R R,k B A K,k E E I,k E F G,k A T D,k D G K,k D F E,k G I L,k G J A,k B T A,k A O R,k D M G,k E D M,k F B F,k A O Q,k G O A,k A I S,k D G S,k F J M,k F Q R,k B O I,k B J O,k E L S]), ([P B F J,P L O R,P R S T,N G L M,N F R T,N J K Q,N I M Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R G,k D E E,k B A R,k A A F,k D R S,k D I F,k D S T,k D G D,k D J D,k E F G,k F B G,k B T I,k F J B,k A S T,k D E I,k D E T,k G S B,k G M F,k E D L,k G I Q,k G L L,k D E J]),
  ([P O Q S,N G L M,P E G I,N F R T,P R S T,N D E I,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k B A R,k D E D,k A A F,k D I F,k B A K,k D G D,k D J D,k G G L,k D G M,k E F G,k G E A,k G M E,k G M F,k G R M,k F A G,k G D O,k B F O,k E K G,k G F Q,k F K L,k G S D,k A R M,k G I Q,k G J A,k D F G,k B O I,k B M B,k B O Q,k F O E,k G E L,k D G J,k F Q T,k G A I,k D E I,k E S I]), ([N J K R,P J O Q,P E G I,N O Q S,N F R T,P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k D I T,k D R S,k G J A,k G F Q,k D F E,k G A O,k F K F]),
  ([N O R S,P D G I,P R S T,N F R T,P E G I,N E F O,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A S L,k G R L,k G S A,k D B L,k D E D,k D I A,k A A F,k D I F,k A J K,k F L A,k A Q Q,k B A K,k D G D,k D J M,k G R M,k D G M,k G M A,k F Q M,k G Q S,k G S D,k E R J,k G S E,k D G A,k D G K,k G S F,k G I L,k A O R,k B O I,k A O Q,k A I S,k F J D,k F J M,k D E I]), ([P J K R,P O R S,P R S T,P D G I,N I M Q,N F O R,N E F O,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k G Q E,k F O M,k D B L,k D E D,k A A F,k A O R,k E K G,k D I F,k D I G,k D I J,k D K O,k A I J,k F J T,k D S T,k A Q K,k E L O,k B F D,k G B F,k B D T,k D G E,k D F A,k F J L,k F O K,k B J M,k B O M,k E O B,k E R J,k E Q S,k F F J,k D O Q]),
  ([P A B F,P B F J,P O R S,P R S T],[k A A A,k A A J,k A A K,k A A M,k D M F,k D M J,k D R S,k D I M,k G L T,k D R Q,k B T M,k E R B]), ([N B K O,P D E I,N A B F,P F I M,N D E G,N M O S,P G L M,P J M O,P B F J,P B M O],[k A A J,k A A K,k A A M,k F E D,k A E M,k D R S,k F A J,k F J G,k D B T,k B J M,k F E A,k E L S]),
  ([P D E I,P B F J,P R S T,P F I M,P E G I,N F R T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B I B,k G F S,k G S J,k B S E,k D B L,k D E D,k A A F,k A D T,k D R S,k A A E,k B A T,k D I F,k D I I,k A S G,k B G T,k B J I,k A F I,k D S T,k A D S,k G Q J,k E L O,k B G G,k D G E,k D J G,k D T T,k A I L,k D A B,k A E F,k G F A,k G S K,k A E K,k E F M,k D I M,k D T Q,k E D J,k F J T,k F K A,k G M Q,k B J M,k D F A,k E L S,k E M R,k F F I,k A B G,k D O Q]), ([N G I M,P B E I,P R S T,N F R T,P O R S,P E I M,N I M R],[k A A A,k A A K,k A A Q,k D F A,k D F B,k D I F,k D I I,k A R T,k E L O,k G M Q,k D E Q,k G E O,k F D S,k D I M,k E F M])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P B F J,P O R S,P R S T,N F K M,P E G I,N F R T,N E F O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k G S J,k G R L,k G F S,k D D O,k D E D,k D R S,k A A E,k B A T,k D I F,k B K Q,k A S B,k D R R,k F L A,k E L O,k A A T,k F L Q,k G R M,k D J G,k D F I,k B T E,k F O L,k G S L,k B J F,k B O M,k F O K,k G S M,k F J F,k F J J,k A Q I,k F E D,k A I R,k E F M,k A O J,k D I M]), ([P D G I,N F K M,N E F O,N F R T,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A S L,k G R L,k G S G,k D B L,k D E D,k A A F,k A A D,k A A E,k B A T,k D I F,k D I J,k A S E,k B G Q,k G F S,k G S O,k F L A,k E L O,k F R S,k A S D,k E R J,k E R L,k G R M,k D G E,k D J G,k D K A,k F L Q,k A A S,k B I G,k G S I,k F K E,k D F I,k D J A,k F O L,k A R M,k F I F,k B J K,k D G Q,k E T J,k G I R,k G E J,k B O J,k G O J,k F O J,k D E M]),
  ([N F K M,N F R T,P E G I,P R S T,N E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k G S Q,k D E D,k D R S,k A A E,k D I G,k A J J,k F R O,k A F O,k D S T,k F L A,k G Q J,k B K G,k G R M,k A B M,k B Q L,k B R E,k F J J,k F J T,k F L D,k A I S,k A J A,k E O E,k F S K,k D O J,k G K Q,k F A G,k B R O,k F M O,k F O I,k A O Q,k G E M,k G J A,k D K K,k B R I,k G R D,k F K L,k G A R]), ([N F R T,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A O,k A A Q,k A S L,k G R L,k G S R,k D E D,k A A E,k D I G,k D I I,k F L A,k G Q J,k A R B,k G D S,k G R M,k B F A,k D E T,k D K Q,k F J T,k G F O,k F R F,k D I S]),
  ([N O R S,N A F K,P E J K,P R S T,N B F K,P F K O,N M O Q,N G I L,P G I M,N E F R,P E G M,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D J R,k D D O,k A A F,k E R T,k A D T,k A A D,k B A T,k F R E,k A L S,k D L B,k D L E,k D J F,k D I L,k F Q Q,k E I S,k F R G,k G D T,k B S B,k A F L,k F F R,k A G O,k B Q I,k B I F,k B K E,k E T A,k E M G,k E O K,k D O E,k E Q A,k F E L]), ([P F K M,P G I M,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A K E,k F L D,k G R L,k D B L,k A A F,k A A D,k A A E,k D I F,k D I G,k F J T,k A J K,k G Q J,k A R A,k B B J,k E K S,k D R G,k E E J,k F R J,k G B F,k A O I,k B S L,k D J T,k E R T,k F K E,k G S T,k D R K,k E F A,k E K Q,k E L E,k B Q D,k D I M,k A L L,k F D D,k F L E,k F B O,k B R Q,k F F T,k F G B,k B K E,k B I L,k E M B,k E T E,k E Q T]),
  ([P O R S,P G I M,N E F O,P R S T,P E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G Q E,k A K E,k F L D,k G R L,k G S S,k G T A,k A A F,k D R S,k A A D,k A A E,k B A T,k D I F,k D I G,k A K B,k A S J,k F J J,k F J F,k G Q J,k E L O,k A S K,k A I R,k D S D,k F R J,k D J G,k D K A,k A R O,k G E M,k A Q I,k G E J,k F K E,k G E G,k A S A,k F O I,k A O J,k G L G,k G O J,k F L Q,k D I M,k B R O,k D E M,k D F I,k E F M,k F O J,k F O L,k A E O,k F A J,k F A Q,k B O J,k B I G,k G I R,k F I F,k D G Q]), ([N G I L,P O Q S,N M R S,N F K R,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k D E J,k D D O,k A A F,k G O I,k D R R,k D E I,k B T A,k G A D]),
  ([P G I M,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A K E,k F L D,k G R L,k G S S,k G T A,k G T B,k B A R,k A M G,k A A F,k A B T,k D R S,k A A D,k B A T,k D I F,k A K B,k F J J,k D K K,k A M F,k D J D,k F J F,k A I S,k D S D,k G R D,k A R O,k D R M,k E F G,k G A R,k G E G,k F A G,k F A J,k D I T,k G J A,k F K L,k B O Q,k B L D,k B M B,k B R I,k D F E,k D F G,k E Q D,k F A Q,k F O E,k D O M,k B I G,k G E L,k F E R,k D J K,k F I D,k F F D,k D G M,k G I Q,k G T D,k E Q O,k E S I,k D K E,k G A I]), ([P G I L,N G I M,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S S,k A T B,k A J S,k G R L,k B A R,k D I A,k A A F,k D R S,k D I F,k A J Q,k B A K,k D G D,k D G E,k D J D,k F J B,k B A J,k E F G,k E K S,k E L O,k A T G,k A E L,k F A G,k A Q Q,k D F G,k E S Q,k F J D,k A I S,k D S D,k G A I,k D G J,k G J I,k G E L,k B O Q,k F O E]),
  ([P M R S,N D E I,P I O R,N F K R,N E F M,P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k D I J,k B F D,k E K G,k G J A,k B O Q,k F O A,k F O E,k D S D,k G E L]), ([N D E I,N F K R,P R S T,N O R S,N G I L,P D G I,N G I O,P M O Q,N G I M,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F G,k B O M,k D E D,k A A F,k D R S,k A A D,k G A R,k D I F,k A S M,k D E I,k E F G,k A L F,k F A G,k F A L,k G T G,k D F A,k D F T,k F M Q,k F M T,k A O Q,k D I T,k G J A,k G L M,k D F E,k B T J,k G T D,k F K O,k G I Q,k B J R,k D G M,k E O E,k F K M,k D O M,k A F F,k F F D,k B I G,k E R L]),
  ([P E F K,N E I Q,P R S T,N O R S,P B F J,N F M O,P A E F,P E G I,N G I O,P M O Q,P D E J],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k A I J,k D R S,k D I F,k D T R,k D T S,k D R M,k E F G,k D I T,k G J A,k G L M,k D F E,k B T J,k G R R]), ([N F K R,P M O Q,P R S T,P E G I,N O R S,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k G T F,k B A R,k B S E,k D B L,k D D O,k D E D,k A A F,k D R S,k B G K,k G A R,k D I F,k D R R,k F Q G,k D E I,k D J D,k B G J,k E F G,k E K S,k G J L,k F A G,k A T K,k B R D,k B T D,k B K M,k A T I,k D F G,k G A F,k B D J,k G T I,k A D E,k A F I,k D T M,k D T O,k E R J,k F A S,k F B G,k G T J,k B T I,k B T T,k E D L,k G J A,k G L L,k D D E,k B S J,k G R Q,k G I Q,k B A I,k D G M]),
  ([N I O Q,N E I L,N O R S,P F K R,P R S T,P D G I,P E G I,P M O Q,N G I O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B R,k D F E,k G G O,k D B L,k D S A,k D I F,k E K S,k G M F,k G R Q,k E E Q,k E K G,k B A I,k A D T,k D G M,k E R J,k G I Q,k B O I]), ([N D E I,P J K R,N E I O,N O Q S,N G I M,N I J R,N E F R,P M Q R,N E I L,N I M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B O I,k B O L,k B R D,k D E D,k A A D,k D I G,k G J K,k F R B,k D G K,k D L M,k D E T,k F I A,k G O A,k B I G,k E D M,k E R L])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N L O Q,P D E I,P M Q R,N A B F,N G I M,N D E G,N K R T,N E I M,N I M O,N O Q S],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D G K,k D L M,k D D O,k D I G,k F K R,k D R R,k G O A,k B J M,k B T D,k D D B,k E L S,k E D F]), ([P M O Q,N O R S,P R S T,N G I M,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k G T F,k G T K,k D B L,k D D O,k D E D,k A A F,k A B T,k B G K,k D I F,k D I G,k D I J,k A I S,k A O O,k A J K,k D R R,k D S T,k F Q G,k D E I,k B G J,k E F G,k E K S,k G M A,k G J L,k G J J,k F J M,k A T K,k B R D,k B T D,k G T L,k F A M,k F R D,k G J A,k E K G,k F Q L,k B F D,k G M F,k D F A,k G T M,k D T L,k E R J,k D M G,k E D K,k E D M,k E E F,k G T O,k G G Q,k G I L,k B M T,k B Q J,k F J L,k F B F,k D G I,k E L S,k G K B,k G O A,k B J O,k D G S,k F M I]),
  ([P D E I,N M O Q,N L M Q,P R S T,N O R S,P E G I,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k A F A,k G R L,k B S E,k D B L,k D E D,k A A F,k A O R,k B D R,k D I F,k A F I,k E R J,k D S T,k D G D,k D L B,k D L E,k A O Q,k D T R,k A D T,k E D M,k E E F,k B E S,k A I S,k E E G,k E D G,k G R Q,k D D G,k G Q M]), ([P D G I,N M O Q,P I M Q,N D E G,N L M Q,P M O R,P J K R,P R S T,P B D G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B S E,k D E D,k A O R,k B D R,k D I F,k A F T,k E R L,k A O Q,k B E S,k E B A,k A D T,k E D M,k E E F,k D S A,k E D G,k E E G,k D F K,k G Q M]),
  ([N O R S,N G I M,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k G R L,k G T Q,k B A R,k D E D,k A A F,k A A D,k D E O,k B A Q,k D S T,k B F T,k D G D,k D L B,k D L E,k B D D,k F R A,k G I S,k B D B,k E K G,k G T R,k F Q J,k B O M,k F F Q,k B I G,k G T S,k B Q T,k B R I,k F Q I,k G K J]), ([P J K R,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G T E,k D E D,k A A F,k E K G,k A A D,k A A E,k D I F,k G T T,k F L A,k G Q J,k B F J,k E L O,k D I O,k D G E,k A O K,k E K Q,k G J E,k B L B,k B R E,k E M A,k G S I,k E F A,k A E B,k F B T,k E R L,k F G S,k B I G]),
  ([P J K O,P E I M,N E F O,N G I M,P O R T,P A B F,P R S T,P D J K,P B D J],[k A A A,k A A Q,k E B F,k F B T,k D I I,k D O B,k G M Q,k F O K,k D F A]), ([N B F J,N E F O,N J K R,N G I L,P R S T,P O R S,N G I M],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k B I B,k B M F,k D B O,k D E F,k A A F,k A A D,k A A E,k D I F,k A D R,k E R J,k A S M,k G Q J,k E L O,k G I T,k D E Q,k D F R,k D G E,k B L B,k B L J,k B O M,k B R E,k D A Q,k E M A,k E M J,k E R L,k G R G,k A D G,k B I G,k F G G,k F G S,k I A B,k D I M,k D R Q,k E F M,k E L E,k E R F,k F D R,k F K K,k A I S,k D S D,k G A M,k G E F,k G E M,k F I G,k G O J,k D G Q,k D E M,k G I R,k F O J,k B K S]),
  ([N B K O,N I M Q,N A B F,P I M O,N D E G,P G L M,P I L M,P J M O,P B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k F E D,k D D O,k A B T,k D R S,k D R R,k A B S,k F J G,k F J I,k B T E,k A B A,k B J M,k F E A,k B J E,k E L S,k F D S,k B O M]), ([N E F O,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G T E,k I A A,k D B L,k D D O,k D E D,k A A F,k D R S,k A A E,k D I F,k D I G,k D I I,k G T F,k G T T,k D I T,k D R R,k A S M,k D S T,k G Q J,k D E I,k E L O,k I A D,k G I T,k D E Q,k D F R,k D G E,k A D T,k G S J,k B T E,k A D S,k E E J,k E E Q,k I A E,k A E K,k E F M,k E F F,k D I M,k B T M,k E D J,k A O J,k G M Q,k A I R,k D F A,k F J L,k F M T,k B J M,k B O M,k E L S,k E M R,k F F A,k A B F,k D O M]),
  ([N E I M,P G L M,P R S T,N A B F,P B F J,P E G I,N I M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k I A F,k B O M,k B S E,k D B L,k D D O,k D E D,k D R S,k D I I,k F D L,k A F I,k A L A,k D T G,k D R R,k D S T,k A I M,k A I L,k B T E,k E A B,k D J M,k E F M,k D I M,k D T Q,k E D J,k F K A,k G M Q,k B J M,k D A F,k D D D,k E L S,k G R K,k F F I]), ([P O R S,P E I M,P R S T,N A B E,P G L M,P E G I,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A F,k D E D,k A A F,k A D T,k D R S,k A A E,k B A T,k D I F,k D I G,k D I I,k F D L,k D S T,k A I O,k G Q J,k E L O,k E F M,k E E J,k D J G,k D K A,k D I M,k A Q G,k A O J,k E D J,k D S G,k D R T,k G M Q,k F J J,k F J L,k F J M,k D A F,k D F A,k B J M,k B J E,k G R K,k F F G]),
  ([P G L M,P B F J,P E G I,P R S T,N A B F,N I M Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k G R L,k I A F,k I A G,k A A F,k A B T,k D R S,k B A T,k A J E,k A J G,k A B S,k A I M,k A B A,k I A I,k D L E,k F R T,k F R A,k B E L,k B B D,k B T O,k D J M,k A Q K]), ([P M O Q,P E F O,N E F R],[k A A A,k A A J,k A A M,k A A O,k A A Q,k F R L,k D I F,k A J B,k E F G,k F A G]),
  ([P M O R,P E M O,N E F M,N F O R],[k F O G,k A R S]), ([P B F J,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k I A F,k D D O,k D E D,k A A F,k A B T,k D R S,k A A E,k B A T,k A E S,k A J G,k I A K,k D R R,k A B S,k A D F,k A I M,k A I O,k G Q J,k D G D,k D J F,k A F M,k A L O,k A Q G,k D S G,k I A L,k D L E,k E B J,k G S J,k A B A,k I A J,k G B D,k G J E,k F J E,k E B L,k B J B])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k I A F,k I A M,k B A R,k D E D,k A A F,k D R S,k A A D,k A A E,k B A T,k D I G,k D I I,k A J G,k D S M,k F D L,k I A K,k B A Q,k D S T,k A I M,k A I O,k G Q J,k B F T,k D G D,k D J F,k G B F,k A L O,k A Q G,k D S G,k I A L,k D L E,k E F M,k D I M,k A O J,k G E R,k D R T,k G M Q,k F J J,k F J L,k D F A,k A F G,k B D F,k A F F,k F Q K,k B I G,k E R L,k B Q T,k B R E,k B R M,k F Q I,k G I T,k E K G,k G E S,k G K I,k G L B,k D L K]), ([P I M Q,N B F J,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k B S E,k D B L,k D D O,k D E D,k A A F,k A A D,k A A E,k D I F,k E R J,k A L S,k E R O,k G Q J,k E L O,k A F B,k E I F,k G I T,k D K A,k B M I,k E K G,k F G O,k F J Q,k E R I,k B F J,k B I L,k B J R,k D A T,k D I O,k E L R,k G B A,k A O K,k D O A,k E K Q,k F B S,k G J E]),
  ([P D E G,N M R S,N A F O,N D E L,N G K M,N B F O,P J K O,P I L M,N K O Q,N G O R,P J K R,P E I M,N B F K,N B F J],[k A A A,k A A B,k A A J,k A A M,k D B L,k E R I,k E R S,k F B M,k A A D,k E R J,k D A T,k D B I,k F J S,k F O S,k F O T,k F D G,k A F K,k B J R,k B S Q,k B O R,k B I L,k E M K,k E T S,k E R A]), ([P J K R,N B F O,N E F O,N A F O,N D E L,N B F J,N E F K,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G Q E,k I A A,k I A Q,k B S E,k D B L,k D I A,k A A F,k A M Q,k E K G,k A A D,k B G Q,k D I F,k D I G,k D I J,k D K O,k E R J,k A M A,k B F J,k E L O,k B F D,k A F B,k B O M,k E J G,k B F I,k B F L,k B T S,k D I O,k D K A,k B I F,k B A G,k A E E,k A M M,k E J R,k I A R,k B M G,k B M R,k G G J,k F L E,k G I E,k F B Q,k F D B,k F G R,k E R G,k B I L]),
  ([N D E G,P J K O,P I L M,N B F O,P B D G,N G K M,N E F O,N E G I],[k A A A,k A A B,k A A J,k A A M,k A A Q,k B M S,k B M G,k B S E,k A A D,k G G J,k A T S,k F L E,k A T R,k F B Q,k F D B,k F G R,k E R G,k B I L]), ([P J K O,N A F O,N B F O,N G O R,N D E L,P I L M,P R S T,P E I M,N B F J,N E F O,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k G Q E,k I A O,k B D S,k D B M,k D D R,k G I K,k A O K,k A A D,k B A T,k D I G,k D I I,k E R J,k A L S,k D L J,k A O J,k A F B,k G I J,k A E E,k B I F,k I A T,k E R I,k E R S,k F B M,k G O Q,k D A T,k D B I,k F J S,k F O S,k G M Q,k F D G,k A F K,k B J R,k B S Q,k D J K,k B I L,k F Q A,k E T R,k E T S,k E J A,k E R A,k B Q B,k E M K]),
  ([P F O R,N B F J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D R K,k E F A,k E F T,k G E M,k G E Q,k G Q E,k I A O,k I A Q,k D B L,k D D O,k D E D,k A A F,k A A D,k A A E,k B A T,k D I F,k D S D,k D S I,k D A Q,k D K O,k E R J,k A L S,k E R O,k B B E,k E L O,k A M G,k B O M,k D J O,k B G G,k D A D,k D D K,k D J G,k D K A,k A E G,k A M O,k F A B,k E J R,k I A S,k B E A,k D I T,k I B A,k D I M,k E L E,k A Q S,k F K K,k F S T,k F J M,k F S L,k B S L,k A F K,k B J R,k B M G,k B I L,k E L R,k E R I,k E T I,k E T L,k D B E,k D M O,k G A M]), ([N F K O,N B F J,P B D I,N F O R,P M Q R,N M O Q,N E G J,P G I M,P J M O],[k A A A,k A A B,k A A G,k A R G,k D D O,k F S R,k A L S,k B S L,k F S T,k E T I,k D B E,k G A M]),
  ([N B F J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k G Q E,k I A O,k I A Q,k I B B,k D B L,k D D O,k A A F,k A A D,k B A T,k D I F,k D I G,k D I I,k D A Q,k D K O,k E R J,k A L S,k E L O,k G A T,k G B F,k A F B,k B G G,k D J G,k D K A,k F S L,k A G B,k B K E,k B M G,k A G A,k E R I,k B I L,k D A T,k I B D,k E L E,k D I M,k D R B,k E I K,k G M Q,k B S Q,k D J K,k E T I,k G B B,k G B E,k B R S]), ([P J K O,P G J K,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k D D O,k A A F,k A O K,k A B T,k A A E,k B A T,k B D M,k D I G,k D I I,k A D T,k D M F,k E D J,k F D F,k A L S,k A O J,k A B S,k E A F,k G Q J,k E L G,k G M Q,k E F A,k E D B,k D R T,k A B A,k E E J,k D K A,k D J K,k G B A,k B J A,k F J M,k F S L,k G B B,k D I T,k G I T,k E B M,k B M G,k E E Q,k D A Q,k D B E,k E L R,k F T O,k E D S,k B J R,k D D D,k F G F]),
  ([N J K O,P O R S,P R S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k D I M,k A A F,k D R S,k A A E,k B A T,k D I F,k A D T,k G S J,k E F M,k E L E,k G O D,k G Q J,k E L O,k A E O,k F E E,k E D M,k B G G,k D J G,k D K A,k G I T,k F E D,k F S L,k D A Q,k F J I,k B M G,k F B E,k F S R,k E L R,k D B S,k B J R,k F A J]), ([P D E I,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k I B G,k D B L,k A A F,k A B T,k A A E,k D I F,k D I G,k D I I,k A D T,k A O K,k E D J,k F D F,k I B F,k D T G,k E A F,k G Q J,k E L O,k A O J,k E E B,k G M Q,k E F A,k D A T,k E E J,k D K A,k G J E,k F S L,k D A Q,k B K R,k G A T,k E M M,k D D D,k F A J,k F G J,k F F K,k E Q R,k D O Q]),
  ([P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k I B G,k I B I,k A A F,k A A E,k D I F,k D I G,k A D T,k G S J,k A O K,k F D I,k I B F,k A F B,k G Q J,k E L O,k A D S,k A O J,k E E B,k E F D,k D A T,k E E J,k D K A,k D R T,k B R J,k F S L,k F J M,k B M G,k B J R,k D T E,k E L R,k E M Q,k A S O,k A B F,k G J E,k D O J,k B R E,k F B E]), ([P B F G,P G I M,P D E G,P A D E,P M O R,N E K M],[k A A A,k A A G,k A A O,k A A Q,k A M G,k F B E,k D I F,k E D D,k D O I,k E F G,k E O F,k D B K,k A K Q]),
  ([P G I M,P A D E,P D E G,P R S T,P B F J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B J,k A M G,k A A F,k A D T,k A B T,k D O S,k D I F,k D L E,k A B S,k A D K,k E B Q,k I B K,k E L R,k A B E,k D M G,k D O I,k D I T,k F A I,k D M O,k G A A,k D B K,k D R M,k G L M,k E Q G,k B T J]), ([P A D E,P D E G,P B F J,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k I A M,k I B J,k I B L,k D E D,k A A F,k A A E,k D I I,k D A O,k D A R,k D L E,k G Q J,k B D B,k G I S,k B F A,k A O R,k D M G,k E D K,k E E F,k E L R,k G I M,k E B T,k E D A,k D L B,k D A S,k G K D])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N G I M,P E I M,N E G I],[k A K D,k A K F]), ([N M O Q,P E I L,P B F J,P M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A F,k D R S,k B A T,k D J T,k D J F,k F J I,k E D R]),
  ([P J K R,N I O Q,P M Q S,P M O Q,P B F J,P R S T],[k A A A,k A A K,k A A Q,k E D L,k E D M,k D I F,k D I G,k G M F,k G O A,k D K S]), ([P D E G,P B F J,P R S T,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A M,k I B J,k I B M,k B A R,k D I A,k A A F,k A D B,k A D T,k D R S,k A A E,k D I F,k B J R,k B J S,k B J T,k D J D,k D L E,k G Q J,k I B O,k E E G,k I B Q,k A M G,k E F G,k E J O,k A E L,k F A I,k F B G,k E S M,k E S O,k A K T,k F K Q,k B T I,k A I G,k A J R,k D B J,k A K G,k D K I,k A M B,k F S L,k F A R,k E I G,k E J L,k D K D,k I B R,k D I T,k G L L,k E E Q,k B S A,k F T T]),
  ([N A B K,N F K R,P L O R,N L O Q,P A D E,N B K L],[k A A M,k E O S,k E O E,k B Q F,k F O B]), ([N J K R,N D E G,P R S T,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k D I T,k B A R,k D I A,k A A F,k A D T,k D R S,k D I F,k B J L,k B M G,k B M J,k B M L,k D J D,k D L E,k E E Q,k A B K,k A M D,k F S O,k G B G,k E E G,k A B J,k A R F,k F S L,k F S Q,k D J T,k D K I,k D R M,k E F G,k G L M,k F T T,k E Q L,k A E L,k F B G,k B T J,k B T I,k E Q G,k G L L,k A A T,k B M D,k B Q R,k I B T,k B J A,k D O M,k A D O,k F F E,k F E T,k E O R,k B Q F]),
  ([P B F J,N D E I,P R S T],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k I A M,k I B J,k I B S,k A A F,k A D T,k A A E,k D I F,k D I I,k B J L,k B M G,k B M J,k I D A,k D L E,k G Q J,k E I G,k F S O,k A O R,k D M G,k E D L,k E E G,k B F A,k A O Q,k F S L,k E D K,k D Q A,k D J T,k D I S,k G M F,k I B R,k D K S,k D K D,k E E O,k E E R,k F L K,k E O R,k B Q E]), ([N D E G,P F K R,N B F J,P A D E,P M Q R,P B D G,N F K M,N O Q S,P M O R,N E G I],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k B M G,k B M J,k B A R,k D I A,k A A F,k D Q A,k D I G,k A M D,k F S L,k E I G,k A Q Q,k D J D,k B B O,k D K S,k F J O,k D K F,k E J M,k B M T,k F J L,k B R T,k E S F,k E S K,k E K I,k E K J,k D G I,k B O S,k G O A,k E M F,k D M Q]),
  ([N Q S T,N D G O,N F K M,N E G I,N B F J,P J L O,N J K Q,N O Q S],[k A A A,k A A G,k A A J,k A A M,k A A O,k D K S,k D L M,k A A F,k A A D,k E I G,k E K J,k G I L,k A G F,k D A L,k B I M,k F S L,k E S G,k B S I]), ([P J K R,P M O Q,N B F J,P A D E,P B D G,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k B A R,k B D L,k D D O,k D E D,k A A F,k A M Q,k A O R,k E K G,k A B K,k A A D,k B G K,k B A T,k B D Q,k D I F,k D I G,k A L S,k E R L,k D J D,k A M A,k A O Q,k A Q F,k D Q S,k B G J,k B E K,k E K S,k G M A,k G M F,k D Q E,k E G R,k F S M,k I D D,k D A A,k D J L,k A B L,k E R I,k E J D,k D A T,k D B A,k B A A,k D R D,k E I L,k E I O,k A T T,k A G Q,k D I S,k G I M,k D Q O,k I D E,k B R D,k E J J,k G O A,k E I F,k D J J,k B S O,k E J A,k B R R,k E K K,k A Q D,k E T I,k E S E,k B I L,k B Q E,k F G I,k F M E,k D K D]),
  ([P D E G,N D E L,N J K R,N G K R,P L O R,N G J L,N B F K,N B F J],[k A A J,k A A O,k E R I,k E R S,k D B A,k F O Q,k G L L,k B Q F]), ([P F K R,P L O R,N J M O,P B D G,N J K R,N F K M,N B F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B L Q,k D D S,k D I T,k B A R,k D I A,k A A F,k A M Q,k D S A,k B A T,k A L S,k D R I,k E E Q,k A Q Q,k D J D,k A M A,k D J F,k A M K,k E T K,k E S J,k E S K,k F S M,k E J K,k E J O,k B R T,k I D G,k B K J,k F J L,k B M O,k B M T,k F J K,k G I A,k B R R,k E O Q]),
  ([N B F K,P E G L,N F K M,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A M,k D I A,k A A F,k E R R,k A Q Q,k F J L,k E S K,k B R T]), ([N J L O,N F K T,P A D E,N A K M,N F K R,P B D G,P E G O,N B F J,P R S T,N I L M,N G J L],[k A A A,k A A G,k A A M,k A A O,k A A Q,k B L O,k I A O,k I B E,k B A B,k D F Q,k A A F,k E Q J,k D I F,k A K I,k D G B,k G A Q,k D F O,k D J T,k F S O,k G A I,k E F G,k D K E,k G E L,k F O D,k F O F,k B S D,k F B I,k F B K,k F B D,k E Q I,k B O S,k E M F]),
  ([P J L O,N G L O,P B D G,N B F J,P L O R,N F K R,N J K R],[k A A O,k G A J,k G L L,k E S F,k B S A]), ([N I L M,N A K M,P B D G,N B F J,P A D E,N F K M,P R S T,N J K R,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k I A O,k I B E,k B L Q,k D D S,k B A R,k A A F,k G J A,k D A K,k A L S,k B B O,k D J D,k D A S,k A M D,k D K I,k A Q E,k F S M,k A M J,k I D I,k F T T,k G A B,k I D L,k D B A,k D F Q,k E R I,k G A Q,k B O F,k I D K,k D Q D,k F J O,k F M S,k B O S,k B S D,k E M F,k F B K,k E Q I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F K R,P B D I,N B F J,N O R S,N E G J,P G I O,P J O R],[k A A A,k A A B,k A A G,k A A O,k D D O,k F T Q,k A L S,k B S R,k F T S,k F B J,k D B G,k G A O]), ([P M O Q,P A D E,P R S T,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k I D B,k D E D,k A M Q,k A A D,k B G K,k D I F,k D I G,k A F B,k E R O,k A M A,k D R M,k E F G,k E F S,k E K S,k B E R,k B I F,k B I S,k E J S,k I D F,k B B A,k D I T,k G I S,k G J A,k G L M,k D J M,k E B K,k E J K,k B R D,k B O Q,k B R I,k I D M,k F J A,k A T A,k F S L,k F A R,k B M G,k A G A,k E L R,k E R I,k B I L,k I D O,k D M O,k E R S,k E T L,k F O O,k A I B,k B S R]),
  ([N E G J,N A F K,P D I M,P A D E,N G K R,P F R S,P R S T,N D E I,N B F K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k I A O,k I B J,k I D B,k I D Q,k D A T,k D D O,k D E D,k A A F,k A A D,k B A T,k A F B,k A L S,k E R O,k D J T,k D L E,k D J F,k B I F,k E I S,k E S A,k A K O,k B M Q,k F G Q,k D B K,k E L R,k E O M,k B I L,k D O E,k F O R,k E T R,k F E O,k B Q I,k E O L,k E Q B]), ([N J K R,P F K R,P R S T,N D E I,P A D E],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k I A O,k I B J,k I D Q,k D D S,k D I T,k A A F,k A M Q,k A B K,k A A D,k B A T,k A F B,k A L S,k A R L,k D R I,k E E Q,k G F Q,k D J T,k D L E,k A M A,k D J F,k B I F,k A R K,k A B Q,k D Q K,k G I S,k E J K,k E I S,k D R A,k B S L,k F I S,k I D R,k E O A,k B M G,k G G J,k E S A,k E S B,k A G L,k F G Q,k B S B,k B I L,k F Q Q,k E S S]),
  ([P E G J,P J K R,P R S T,P O Q S,P I L M,N B F J],[k A A A,k A A G,k A A J,k A A M,k A A Q,k I A O,k I B J,k A A F,k E R I,k B D R,k D I F,k D L E,k B J L,k B M G,k B E S,k F S L,k G G J,k A R A,k E G K,k F Q L,k D I L,k D Q J,k G D T]), ([N B F R,P B D I,N M O Q,N E G I,P M O R,N J R S,P J K R,P G J K],[k A A A,k A A B,k A A G,k A A Q,k F E M,k D A I,k B M E,k B S E,k A A F,k B A T,k B D R,k A E J,k A L T,k A D J,k F E J,k B F T,k D L B,k D J F,k B E S,k E I O,k F E K,k E I S,k E I I,k E T R,k B S S,k B S L,k G O B,k E I E,k D L K,k B L T,k G K B]),
  ([P J K R,P A D E,N D E I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I A O,k I B J,k I D B,k I D Q,k D D O,k D E D,k A A F,k A O R,k A A D,k B A T,k B D R,k A F B,k A L S,k E R O,k B F T,k D J T,k D L B,k D L E,k A O Q,k D J F,k B I F,k I D T,k B E S,k D Q A,k E I S,k D A T,k B M Q,k D B E,k B A A,k E B A,k E I I,k E I O,k E L R,k E J F,k F G Q,k D I L,k B I L,k G O B,k I E A,k D L K,k D O E,k G D K,k G D R,k G D T,k G J O,k E T I,k B O M,k B S L,k F K K]), ([P A D E,N D E I,P R S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k I A O,k I B J,k I D B,k I D Q,k I E B,k A A F,k A E Q,k A A D,k B A T,k A F B,k G J A,k I D S,k D L E,k D J F,k B I F,k B Q O,k G I S,k G A L,k A O B,k E T G,k A M E,k B S B,k G A A]),
  ([N M O Q,P E I L,P M O R,N E G J],[k A A A,k A A B,k A A G,k A A Q,k D D O,k A A F,k B A T,k A L S,k D J T,k D J F,k F J R,k E I S]), ([N J K R,P L O R,P F G L,N E G L,P B D G,N J M O,N F K M,N B F J,P R S T,P J L O],[k I D I,k F T T,k I D L]),
  ([N D E I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I A O,k I B J,k I D B,k I E D,k B A R,k D D O,k D I A,k A A F,k A A D,k A A E,k D I F,k D I G,k A F B,k B J L,k B J R,k B J S,k B J T,k A L S,k D J D,k D L E,k G Q J,k B I F,k E R I,k I B O,k D A T,k I E E,k A M G,k E F G,k E K S,k E J O,k A E L,k F A I,k F S M,k E S M,k E S O,k A K T,k F K Q,k D B A,k A I G,k A J R,k D B J,k A K G,k A K S,k D K I,k A M B,k F S L,k E I G,k B K D,k E J L,k E T F,k E T T,k D K D,k E K K,k I E F,k E F E,k E I O,k G M F,k G O A,k D K S]), ([P M O Q,N K R T,N E G I,P M Q R,P D E I,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A F E,k D B L,k D I A,k A A F,k D I F,k D I G,k A D B,k D T I,k E R J,k E F G,k E K S,k G M A,k G M F,k G J L,k A E L,k F A J,k E D K,k D A O,k E S Q,k E I F,k F A Q,k D B R,k D D B,k F S L,k G O A,k B R A,k D L M,k G I L]),
  ([P J K R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k I E G,k B S E,k D B L,k A A F,k A O R,k E K G,k A B T,k A A E,k B D Q,k B D R,k A F I,k D T I,k E R J,k D L E,k E A G,k G Q J,k D T R,k E A A,k E D M,k E E F,k B E S,k I E I,k E D G,k B F T,k D D I,k D L B,k D D G,k E D R,k G O B,k F G F,k D L K,k D B S,k G K B,k E I E,k D A Q]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k I E G,k I E J,k B S E,k D B L,k A A F,k A B T,k D R S,k B A T,k D I F,k A I D,k A F E,k D I T,k G J A,k A F I,k D T G,k E R J,k D L E,k B F K,k B T G,k D A S,k D J M,k A D T,k G I S,k E D I,k E A B,k E E G,k E E Q,k A O B,k D I L,k F T Q,k A M E,k D D F,k G A A,k A L K,k F D M,k F A J,k D O L,k E F G,k D B K,k D J F,k D J T,k A L Q,k E D R,k F S L,k A I L,k F G E,k B K R,k D A B,k E O I,k E A O,k E Q F]),
  ([N F J M,P E I M,N G I L,P D E I,N J K R,P G I M],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k F G F,k F A J,k A B T,k D R S,k D I F,k E A F,k F J F,k A E O,k D I L,k D A M,k E F K,k G I R,k D L Q]), ([N E G I,P D F K,N D F J,N J M R,P B F J,P F J M,P B F O,P B K M,N J K R,N G I L],[k A A A,k A A G,k A A O,k A A Q,k I E K,k B K R,k D A M,k D A I,k B A T,k D I F,k D I G,k G I R,k A L T,k A E O,k D L Q,k E E T,k E F I,k E F K,k D J I,k F E I,k F T B,k F T M,k D O O,k D B F,k E Q R,k E M M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N I M O,P D E I,N J K R,P B F J,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k D B S,k D E O,k B S G,k D E F,k A A F,k A D T,k A B T,k B A T,k D I F,k D I I,k D T L,k F A J,k A F I,k D J T,k B A S,k D J F,k D K R,k A E O,k A L D,k D T T,k D O K,k E E K,k A E D,k E O G,k F G J,k F S L,k I E L,k E A J,k E D T,k I E M,k D S T,k F J T,k B J Q,k D T Q,k F Q E,k D I L,k D G T,k E F K]), ([P K O Q,N J M R,P D E I,N E J M,N D E G,P B J K,P B K O],[k A A A,k A A B,k A A O,k I E K,k D B L,k D O L,k E F K,k A B F,k D G T,k E M R,k F Q E,k B J Q]),
  ([P F J M,P E G I,P D E I,N J K R,P G L M,N E I M,P J M O,P B F J,P M R S],[k A A A,k A A J,k A A K,k A A O,k A A Q,k I E K,k D M K,k F D K,k F E D,k E D T,k B B B,k B S G,k D B O,k D D S,k D E F,k D I G,k F A A,k B B G,k A F I,k A L A,k A M S,k D S T,k F Q D,k I E Q,k A T O,k D I L,k B O E,k D T Q,k E D I,k A K B,k F K A,k B J M,k B O A,k E L S,k E M R,k G G R,k A B G,k D L Q,k D O O,k G M D,k F E G,k D D A]), ([P J K O,N G I M,P M R S,P B F J,P G L Q,N J K R,P D E I,P A D E,P D G J,P B D G],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k I E K,k E A T,k B S G,k D B O,k A A F,k D M F,k E D I,k F D J,k A B K,k D I G,k D I J,k G I B,k D Q Q,k E M R,k E L S,k D Q R,k B E T,k D L Q,k A B G,k A F S,k D L G,k G M D,k D O O,k D O G,k D E S,k G J T,k F E G,k B Q M]),
  ([N J K S,P A D E,P D E I,P B F J,N A K O,P I M O,N B K O,P Q R S,P M R S],[k A A A,k A A K,k A A M,k A A O,k D D T,k G J Q,k D O S,k G L R,k D O R,k B T L,k B T F,k E R B,k F E A,k E L S]), ([P E G I,P I M O,N L M Q,P G L M,P I L M,P J M O,P B F J,P D E I,N J K R],[k A A A,k A A J,k A A K,k A A M,k A A O,k I E K,k A F A,k B S G,k D B O,k D E F,k G I O,k D T K,k A D T,k D R S,k A A D,k G J A,k A F T,k D S T,k D L L,k A D S,k I E R,k F J F,k F J G,k A F G,k B J M,k B O A,k A F F,k E M R,k B I G,k A B F,k I E S,k D I L,k D O L,k F D M,k F M J,k A T E,k G I R,k D L Q,k D R O,k I E T,k D M I,k D O F,k I A E,k G O F,k G I T,k D L J]),
  ([P B K O,N E G I,P M R S,N I J O,P B F J,N E I M,P Q R S],[k A A A,k A A G,k A A K,k A A O,k A A Q,k A A F,k A D T,k E F K,k D I G,k D I J,k A E D,k D I L,k E E T,k A O K,k E D I,k B E T,k G M D,k D L G,k D D A,k E E D,k F T J,k G J T,k D A R]), ([P D E I,P B F J,N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k I E K,k I E O,k D B O,k A A F,k A D E,k A D T,k G J A,k B A T,k D I I,k D T K,k G I S,k D T G,k B F T,k D G D,k D J T,k A D D,k D J F,k B G B,k I F A,k D L L,k A D M,k D A S,k E E K,k A D A,k F S L,k D A M,k G I R,k D L Q,k I F B,k F D Q,k F E B,k D I L,k E E L,k F S R,k B R E,k B R F,k G I T,k G J Q,k D L J,k E D O,k G O F]),
  ([P A B F,N A K O,P B F J,P Q R S],[k A A J,k A A K,k A A M,k A A O,k E R B,k D M I,k D R S,k G L R,k B T L]), ([N E G I,P A D E,N A B F,N B K O,N G I L,N I O Q],[k A A G,k B M G,k D A S,k E L R,k F D T]),
  ([N B K O,P Q R S,P M R S,P B F J,N D E I,N M O Q,N I O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A A F,k A D T,k F E B,k A B T,k D R S,k B A T,k D I F,k D I J,k B F T,k D G D,k D J T,k D I L,k A B S,k D J F,k A E O,k F E E,k B F D,k D R O,k F E D,k F S L,k E D L,k I F E,k F J G,k F J I,k A B A,k B J R,k B J B,k B J E,k I F F,k A F D,k F B A,k D E O,k F D S,k I A E,k B O O,k G I T,k G J Q,k D L J,k E D O,k G O F]), ([P E G I,P Q R S,P A D E,P B E I,N F O Q,N D E I,N M Q R,P M R S,N J O S,N F K M,N E F K,P B E G],[k A A A,k A A B,k A A M,k A A O,k F J J,k D E D,k D E S,k E B L,k G J T,k B O O,k F E F,k F L T,k D O O,k E Q Q]),
  ([P Q R S,P B F J,P M R S,N D E I,N M O Q,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I F G,k D D O,k D E D,k A A F,k A D T,k A B T,k D I G,k D I I,k D I J,k E F K,k A L S,k D G D,k D J T,k A D S,k A E D,k A B S,k E E K,k D I L,k E E T,k F S L,k A O K,k D M F,k E D I,k A O J,k A B A,k B E T,k G M D,k D R T,k D L G,k F J L,k F J M,k E E D,k B J B,k B J E,k B J R,k I F I,k A F B,k B M G,k E L R,k E B S,k E D B,k G J T,k D A T,k B R F,k E M Q,k F B E,k A B F,k D O K]), ([P B F J,N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I F D,k D E F,k A A F,k A D T,k D R S,k G J A,k B A T,k D I I,k B F T,k D J T,k D J F,k B F S,k G I O,k D L L,k E E K,k I F J,k F S L,k D G T,k D L Q,k D E J,k G I R,k B L A,k B O J,k B R B,k F J I,k F J M,k F K G,k A E T,k E D T,k F E D,k D R T,k A O J,k D I L,k D O L,k E O E,k B J Q,k E M L,k F Q E,k D T T]),
  ([P G I L,N A D E,P E G K,P M Q R,P I L M,N E K M],[k A A A,k A A G,k A A J,k A A Q,k F K E,k F S L,k D I G,k B J L,k E E J,k E R S]), ([N A D E,P G Q R,P M R S,P J M O,N B F J,N I L Q,P M Q R,P I L M,P J R S,P I Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D B L,k D E D,k A M Q,k D R S,k D I G,k E R J,k A M A,k B J R,k B K A,k E J G,k F J I,k F K B,k F M R,k F J S,k A Q M,k A Q L,k D S Q,k F R J,k I F L,k A T F,k B L A,k A K J,k E M J,k E M L,k D T S,k D T T,k E R T,k D J B,k F Q E,k D M R,k G B O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P B F K,P B D J,P J M O,P D G Q,P G Q R,P M R S,P I L M,P E I L,P A B F],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k A B E,k D R S,k D I F,k F J I,k D M M,k A Q I,k F J M,k D R T,k D S B,k A O J,k G B O,k D I L,k F I Q,k D O L,k F D R]), ([N G I L,P G Q R,P J M O,P M Q R,P G L M,P I L M,N I L Q,N B F J,N J K R,N L O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k A T F,k B L A,k B R B,k D E J,k D B O,k D E F,k G I O,k A A F,k A B T,k A A D,k G L M,k D I G,k A T E,k G I Q,k E R J,k E M J,k E R L,k D L L,k A B S,k E M A,k D L D,k D L O,k B O J,k A A S,k B I G,k B I K,k F K B,k B J K,k F G S,k I F O,k E R R,k E R T,k E T Q,k F K J,k F F S,k G B F,k D O A,k F B T,k F D A,k F D E,k D I L,k F I Q,k E M E,k G G G,k F S I,k D M E]),
  ([N G J M,N A F K,P D L M,N I L Q,N E G I,N E F R,P M Q R,N B F K,P G J K,N D G J,P I L M,P E I L],[k A A J,k A A M,k A A Q,k B R S,k F G Q,k F J R,k A A D,k F K B,k F R I,k A I A,k E S B,k A G T,k B J A,k B I T,k E O K,k E T D]), ([N B D I,N D G M,N E F S,P M R S,P I Q R,P I L M,N D E G],[k A A J,k A A M,k A A D,k B I L,k B I O,k F F O,k F I K,k F S E]),
  ([P A B F,P E G K,N A F K,N I L Q,N E G J,P I L M,N E F S,P M R S,P I Q R,N D E G,P B D G,P G M O,P E J L,P F O R,P O R S,P F M R],[k A A A,k A A B,k B B Q,k D O A,k D M S,k B A R,k B S E,k F B R,k D J E,k I F S,k F A E,k E R G,k F A D,k E O J,k B K K,k E M D]), ([N Q R S,N B F J,P I L M,P J M O,P D L M,P G L M,N J K R,N L O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k G Q J,k B B B,k B S G,k D B O,k D D S,k D J A,k G I O,k A A F,k A M Q,k A A D,k G L M,k D I G,k D I K,k D G T,k D L A,k D L Q,k D J Q,k E R J,k A L S,k D L L,k A M A,k G I R,k B G O,k E J G,k B O J,k I F M,k I F Q,k F J S,k F K B,k A B K,k F S L,k G G J,k A R D,k D R G,k E E J,k F T F,k G A S,k G B F,k G D S,k A R M,k E O M,k E O O,k D Q F,k D Q T,k D Q G,k D Q J,k A S F,k F K D,k F G T,k F R J,k B I F,k E S A,k I F R,k B A E,k E I S,k E I T,k F L F,k B A D,k D L E,k D L G,k B M O,k A S I,k E I R,k D Q L,k B O T,k I F T,k E M I,k E O D,k B K K,k F G B]),
  ([P E G I,P G L Q,P M Q R,P Q R S,N A B E,P G I M,N B F J],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E D,k D I G,k E R M,k E F I,k E K T,k B J B,k F A G,k F J J,k F L M,k D S B,k G B Q]), ([N A B F,N G I L,P M Q R,P Q R S,N B F J,N J K R],[k A A A,k A A G,k A A J,k A A M,k A A Q,k A B D,k B J G,k D B O,k D D S,k D E F,k G I T,k A A F,k A B T,k D I G,k E R J,k A M R,k E M J,k E M S,k E R O,k D E I,k A B S,k E F I,k A B R,k B L A,k B L B,k A B B,k A B A,k E J T,k B J J,k B L I,k I G B,k A D L,k B M G,k F B B,k E L R,k B J R]),
  ([N E G I,P M Q R,P Q R S,N B F J,N M O Q,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D A Q,k D A I,k D B L,k A A F,k A A D,k B A T,k D I G,k A L T,k E R J,k D J T,k D J F,k E K T,k G M D,k A F B,k F S L,k A G B,k B M G,k A G A,k E R I,k B I L,k D A T,k E I J,k D I L,k E L B,k F S R,k F S T,k B S L,k D B E,k E T I,k E K L]), ([P G I M,N G I L,N B F J,P J M O,P E G I,P Q R S,P A B F,P M Q R,P F J M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k A Q I,k D B L,k D E D,k A A F,k A B T,k A A D,k D I G,k A Q G,k E R J,k A A R,k E K T,k G M D,k D S G,k A B J,k F J J,k D R E,k D S B,k D S D,k E R R,k A O J,k F S R,k G B M,k G B O,k G B Q,k A B E,k D I L,k D I Q,k D K L,k G K K,k G O G,k F L L,k D O L,k B F M,k D E K,k B L E,k B R L,k G E I,k F L O,k E M A,k E R L,k B O K,k F D R,k B I G,k G J M,k F I O,k D G R]),
  ([P M Q R,N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k I F K,k B M F,k D B O,k D E F,k G I T,k A A F,k A A D,k B A T,k D I G,k A D R,k E R J,k B F T,k B S T,k D D J,k D G D,k D J T,k D J F,k B L J,k B O M,k B F S,k G I O,k I G A,k D L L,k E F I,k E K T,k G M D,k I G E,k F A G,k F A L,k F S L,k G Q A,k I G D,k I G F,k B L B,k B R E,k D E O,k E M A,k E R L,k B I G,k A F F,k F G S,k F J L,k E B E,k D S B,k D I L,k D I Q,k G B J,k G B Q,k D R O,k D L G,k G O G,k F L M,k E R F,k B F M,k D E K,k B A O,k E B I,k F L O,k D G R,k B K T,k G J M]), ([P D G L,N F K M,P Q R S,P F I M,P A D E,P G L M,P I M Q,N D E I,N D E L],[k A A J,k A A M,k A A O,k F F Q,k A F F,k F J L,k D O T,k D Q B,k E O E,k F T A,k G B R,k D O L,k F L T,k F D L]),
  ([N D G I,P F I Q,P Q R T,P E G I,P M R S,P Q R S,P F I M,N G I M,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A F A,k B K F,k B R F,k B R G,k B R I,k B A R,k A A F,k A F D,k G B K,k G D A,k B A Q,k A B M,k D S B,k D S L,k B Q T,k F K I,k F L B,k E L B,k G K E,k D I L,k E K F,k D L G,k B D E,k F S B,k D Q L,k G G A,k G G I,k B R L,k F L Q]), ([P F I M,P B D J,P A B F,P I M Q,P Q R S,P M R S,P A D E,P G L M,N D E L,N B F J,P Q R T,P E G I,N G I M,N I O Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k A O E,k B B R,k D B L,k D E D,k A A D,k D I I,k I G J,k F T D,k E R J,k E R L,k B I G,k F F Q,k F G S,k I G I,k A Q S,k G D F,k E L B,k D Q I,k D I L,k F L T,k F B T,k D M T]),
  ([N E F O,N D G I,P E G I,P Q R T,P J K O,P G I O,P I M S,P M R S,P I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k A F A,k E G I,k B Q S,k B A R,k A A F,k D T B,k A B T,k A A D,k E G J,k B D M,k B I E,k A E R,k A G E,k B K F,k B R E,k A J L,k A S M,k B A Q,k F K T,k A B S,k E L F,k A B M,k F L E,k A G M,k B Q T,k F G M,k D G D,k I F J,k B R Q,k B I R,k F L B,k E R M,k E M G,k G K E,k I G K,k E K F,k F J E,k D L G,k B J B,k B D E,k F S B,k D M E,k G G B,k G G I,k G K R,k F L Q,k B R L]), ([N F I M,P E G I,P Q R T,P M R S,P Q R S,N I O Q,N B F J,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B A R,k B M E,k D D O,k D E D,k A B T,k D R S,k A A D,k B A Q,k A D R,k A L S,k A M S,k E R M,k A B S,k E R K,k B L K,k B L L,k F J G,k F G D,k G J Q,k B J B,k B I G,k A O T,k E R L,k A O S,k B Q T,k B R I,k D L T,k F K I,k E L B,k D I L,k I G L,k D M A,k D M B,k D M D,k F T G,k G B S,k G B T,k G E T,k G K G,k G L E,k G D B,k B R L,k D F L,k F L I,k G D G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J K O,P B D I,P M R S,P A D G,N M O Q,P Q R S,P Q R T,P G I M,P E G I,P G I Q,P F J O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k A O J,k D B L,k D T A,k E K B,k D I I,k F J T,k D R T,k A J K,k A B M,k F M K,k F J J,k G D F,k D Q I,k F L D,k F L E,k F L Q,k B S L,k B R Q,k D R J,k E E T,k G G I,k F D D,k D Q L,k E M B,k F S J,k E Q T,k E T E]), ([N D G I,P E G I,P Q R S,P M R S,N M O Q,N M Q R,P F I M,N I O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F A,k B R I,k A A F,k D R S,k A A D,k B A T,k A F D,k B F T,k D J T,k F K F,k D J F,k D L J,k A Q G,k D S G,k D A E,k F K D,k A O D,k A G B,k B K E,k I G J,k A G A,k A B M,k E G I,k B I L,k B D G,k B R L,k I G O,k D I L,k D R O,k E L B,k E R D,k F K I,k F L Q,k D Q B,k G B R]),
  ([N J K O,P I L Q,P J M Q,N D E I,P Q R S,P J M O,P M R S,P D G L,P G I M,P E G I,P E L O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k I E K,k B D O,k D D Q,k D I L,k A A F,k D R S,k E G Q,k A L S,k E F K,k E L B,k F J F,k B F R,k F D L,k F D O,k A R A,k A Q J,k E K L,k A F F,k F J J,k A M L,k D L J,k D S B,k D S D,k G O F,k G B I,k G B R,k G E I,k F L R,k F L S,k B A M,k B O K,k D G R,k G J M]), ([P G I M,P D G I,P M R S,P Q R T,P Q R S,P J M Q,P E G I,P D G L,N D E I,P E I O,N L Q R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B E J,k D I B,k A A F,k D R S,k D I I,k F J T,k E L I,k D J T,k F J F,k A Q I,k F T E,k D S G,k F K D,k D E J,k D E K,k A L I,k I G R,k A L M,k A O J,k D T Q,k A L L,k D R T,k F F R,k F J J,k G D F,k D S L,k F M D,k E E T,k G G I,k F B O,k D S S,k F F T,k F S J]),
  ([P F O Q,P E K O,P G L M,P D G L,P M R S,P Q R T,P Q R S],[k A A A,k A A J,k A A M,k A A O,k A A Q,k E E T,k G G I,k D I I,k F B O,k D S S,k F G A,k F S J]), ([N E G L,P D G L,N D E G],[k A F F,k A F G]),
  ([P E F O,P I M Q,P F I M,P G L M,P E G L,P Q R S,P M R S],[k A A A,k A A J,k A A M,k A A O,k A A Q,k D S L,k F D L,k D I I,k E F K,k G D F,k F T A,k F J L,k D R T]), ([P E G I,P Q R S,P M R S,N M Q R,N M O Q,N L Q R,N B F J,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D B L,k D E D,k A A F,k A A D,k B A T,k E R J,k D S T,k B F T,k D G D,k D J I,k B O Q,k D L J,k I G M,k I G Q,k E R L,k B I G,k F F Q,k I G S,k I I A,k D E O,k D E S,k I I B,k F L T,k G B R,k I G T,k D S B,k F M L,k F K K,k E L B]),
  ([P E G L,P J M Q,P Q R S,P I L M,N E G I,P B D G,P M R S,P G L M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A J T,k D T F,k A M Q,k D I F,k D I I,k E I B,k F S L,k G G J,k B J L,k A M A,k B E I,k A R A,k G D F,k E J I,k E L B,k D Q I,k D I L,k F L E,k I A T,k A K K,k E E T,k F M B]), ([P D G L,N G J L,P J K O,N D G I,P I L M],[k A A J,k A A M,k A A Q,k A G K,k A G B,k A A D,k G G J,k B I F,k E A T]),
  ([P G I L,N G J M,P I L M,N D E I,P J K O,N E F O,N F O Q],[k A A G,k A A Q,k F T I,k G G J,k B O J,k F L E,k F J R]), ([N B F O,N F O Q,N E F O,N M Q R,N D E I,P B D I,P M R S,N J O S,P G J K,P J K O],[k A A A,k A A B,k A A G,k A A Q,k F D G,k B M E,k B S E,k D D O,k B A T,k A E I,k F B S,k A L S,k D J I,k G J T,k F T M,k B M A,k E T R,k F T J,k B S M]),
  ([N F O Q,P J K O,P M R S,N B F J,N E F O,N M Q R,N J O Q,N E G L,N E G I,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k G Q J,k B L R,k D A I,k B D K,k D B L,k A A F,k A A D,k B A T,k D I J,k A O J,k A L T,k E R O,k E R J,k B E F,k D J I,k A I R,k A F B,k B E G,k F T M,k F T L,k I I G,k I I F,k A J R,k B M G,k A G A,k B J R,k E R I,k B I L,k E L R,k D A T,k D B F,k D B G,k E I J,k F T K,k B E T,k D I R,k D L G,k E J E,k I I I,k D O D,k G B T,k G D E,k G D G,k G J Q,k E T I,k B O O,k B S M,k F L J]), ([P F K O,N E F O,N M Q R,N G O Q,P I L M,N B F J,P E L M,N E G I,P M R S,P Q R S,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A I,k B S E,k D B L,k A A F,k A M Q,k A O I,k A A D,k E L B,k B A T,k D I F,k D I I,k D I J,k A L T,k E R J,k A M A,k E K O,k D I L,k D J I,k A Q T,k A F B,k E J I,k I I J,k B I F,k D R J,k E E T,k A E E,k A E G,k I A T,k F A B,k E R I,k E R S,k F B M,k D A T,k D B G,k D B I,k F J S,k F M G,k E I J,k F D G,k A F K,k B J R,k B E T,k B I L,k D L G,k F B S,k E J E,k G J T,k B O O,k F M F,k B S M,k E T B,k E T S,k F D D,k E R A,k B O R,k E M K]),
  ([N F K O,P M R S,N B F J,N M Q R,N G O Q,P Q R T,P Q R S,N E G L,N E G I,P I L M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D A I,k D B L,k A A D,k D I F,k A L T,k E R O,k E R J,k A R A,k F S T,k A F B,k F S L,k A G B,k A J R,k B M G,k A G A,k B J R,k E R I,k B I L,k E L R,k D A T,k D B F,k F S S,k D I L,k D R O,k G O F,k E R E,k E I Q,k G J Q,k B O O,k F M F,k B S M,k E T I,k E T L,k G B O,k D M R]), ([N J K R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k I F K,k I G G,k B M F,k D B O,k D D S,k B A R,k A A F,k A A D,k G J A,k B A T,k D I I,k B G I,k D L R,k A D R,k E R J,k A L S,k B F T,k D D J,k D G D,k D J D,k D J T,k D J F,k D J I,k B G B,k B L M,k D L J,k B E G,k B G E,k D L L,k A M I,k I I D,k E J Q,k A F B,k B I F,k I I E,k I I L,k D R T,k E L B,k I I K,k D I L,k D S J,k D S L,k F T L,k F T M,k G D F,k I I F,k F S L,k A G A,k B M G,k B I L,k E R I,k D A T,k D B F,k F T K,k G B T,k G D E,k D I R,k G J Q,k E T I,k G D G,k B O O,k B S M,k F L J])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N E G L,P M R S,N M O Q,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I I M,k B A R,k D B L,k D D O,k D E D,k A A F,k A O K,k A A D,k E K B,k D I G,k D I J,k B A Q,k A L S,k D J T,k A O J,k B F D,k D R T,k E D L,k E I M,k G D D,k G D I,k G D Q,k E R J,k D A T,k G G J,k D S L,k D S O,k D S Q,k E R I,k A J R,k B M G,k I I A,k B O J,k B I G,k E R L,k B Q T,k F L B,k F M M,k B B K,k B R I,k F Q J,k D K T,k E K D,k G J F,k D L Q,k I I D,k E K T,k G J G,k F J J,k B R E]), ([P M R S,P J K O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I I M,k I I O,k D B L,k D D O,k D E D,k A A F,k A O K,k D R S,k D I G,k D I I,k D I J,k B D Q,k A L S,k D E B,k D G D,k D J T,k A O J,k B F D,k E J B,k D S E,k F J G,k F K A,k D R T,k E D L,k E I M,k G D D,k G D Q,k A I E,k A L M,k F S G,k F J L,k G G J,k D S L,k D S Q,k A L B,k D S S,k A J T,k F R E,k F R D,k G F T,k G G F,k F L A,k B E S,k B G F,k D F S,k D L F,k D E L,k G G E,k G J D,k D L Q,k E K L,k I I D]),
  ([P J K O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I I Q,k B A R,k D B L,k D D O,k D E D,k D I E,k A A F,k A A D,k E K B,k D I J,k D K R,k D L L,k B A Q,k A L S,k B F T,k D D J,k D G D,k D J T,k B G A,k B G B,k B G D,k E A E,k E I D,k B E O,k B D B,k G O M,k B E Q,k E D G,k E I I,k B I A,k E R J,k D A T,k D L G,k B O G,k E R I,k B E T,k B M G,k G D M,k D S Q,k F Q J,k F Q O,k F Q S,k A F F,k B B K,k B I G,k B R I,k E R L]), ([P I O Q,N D G I,N B E I,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I E K,k B B S,k I I M,k I I R,k B Q S,k B A R,k A A F,k A A D,k E I G,k B D A,k D I L,k A L T,k B A Q,k B S T,k D G D,k D L D,k A T J,k B Q T,k G K M,k G L I,k G M L,k A S S,k G E D,k E D L,k E I A,k E I M,k D S Q,k G L A,k D A T,k F R D,k G G D,k E R I,k A L J,k D S S,k B M G,k E S T,k F S A,k F S D,k B I T,k G K L,k F I J,k D L Q]),
  ([P G I O,P J K R,P O Q T,N J K O,P E G I],[k A A A,k A A J,k A A K,k A A M,k I E K,k F K S,k D I L,k A O R,k G M L,k A O Q,k F S G,k D S A,k D S S,k F K I,k G G G]), ([P B E I,P G L M,N B E G,P J K R,P K R S],[k A A A,k A A B,k A A K,k A A Q,k B M E,k D B L,k D R F,k A D Q,k E M T,k E B O,k B J B,k F K A]),
  ([P E G L,P K O Q,P O Q T,P J K R,P G L M],[k A A A,k A A J,k A A K,k A A M,k A A Q,k I E K,k A O R,k D I F,k F K A,k G M L,k A O Q,k F S G,k D S A,k D S S,k F J L,k G G G,k A R A]), ([N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I E K,k I I M,k I I R,k D D O,k D E D,k A A F,k A A D,k D I L,k A L S,k D G D,k D J T,k D L D,k G M L,k I J B,k E D L,k E I M,k D A T,k G G J,k E R I,k B M G,k I I A,k E R M,k I I T,k B I G,k I J A,k E R L,k B R I,k I I S]),
  ([P K R S,N G I M,P B D G,P J K R],[k A A A,k A A B,k A A G,k A A K,k A A O,k I J D,k B E E,k D E D,k E D L,k B E D,k E R L,k E G S,k B R D,k G J L]), ([P E G I,N E G L,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k A J M,k B A R,k D E D,k D I B,k A A F,k A O R,k A A D,k D I F,k D I G,k D I J,k B A Q,k D S T,k A O Q,k E K S,k E L L,k G M A,k B E R,k A F G,k B J M,k I I A,k D S A,k B I D,k E K B,k A F K,k B I G,k F J J,k D I O,k I J E,k G M F,k G M I,k G M J,k G M K,k G M M,k D L M,k B Q G,k B S K,k D E R,k D F D,k D L G,k F R K,k G I L,k G J K,k B D E,k D Q J,k D Q K,k E A R,k G Q K,k B Q T,k E G E]),
  ([N K R S,N E G I,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k B A R,k D I B,k A A F,k D I F,k B F Q,k D E A,k B G K,k B A Q,k G M I,k E F G,k E K S,k E L L,k G M A,k G M F,k G M J,k D S A,k B G J,k D A J,k B I D,k D D L,k D K B,k I E I,k E G T,k D L M,k F A L,k F J M,k D J S,k B Q G,k B J R,k B O I,k F R K,k G I L,k D Q J,k G D O]), ([N E G L,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J F,k D D O,k D I A,k A A F,k A O R,k A B T,k A A D,k D I F,k D I G,k I J G,k A L S,k D B J,k A O Q,k E K S,k E L K,k B E R,k B E E,k E D L,k E I M,k E A M,k A Q Q,k D L A,k E K B,k B E D,k B R Q,k D A T,k F G K,k E R I,k B I G,k B J L,k B M G,k B M T,k E B D,k F S L,k G G K,k G I G,k G I I,k B S I,k D K G,k B O B,k G M S,k G O L,k G G D,k D Q L,k F S E,k F S G,k B O R,k E M F,k D M O,k E S L,k E T K,k B I O,k F I K]),
  ([N E G I,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J I,k B A R,k D I A,k A A F,k A O R,k A A D,k D I F,k A J O,k A J T,k D J D,k A O Q,k E F G,k E K S,k D S A,k A E L,k A Q Q,k F S L,k F J L,k F J O,k E S O,k E S Q,k D K B,k B R T,k B J L,k A F B,k G M J,k B I F,k E D L,k E S D,k E S K,k E B O,k D M O,k B O R,k E M F]), ([P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J I,k I J J,k D B L,k D E D,k D I A,k A A F,k A O R,k A B T,k A A D,k D I F,k A O Q,k A B S,k E K S,k E L K,k D S A,k A Q Q,k D G T,k F J J,k F J L,k F J D,k B A K,k B L F,k D G G,k D E I,k A B R,k G M J,k F J M,k B E E,k E A M,k E D L,k I J E,k B E D,k F G L,k E M J,k E R J,k B I K,k D R L,k B I L,k D M O,k B O I,k G J L,k E T L,k G J K,k B O L,k F I L,k D G L,k E T O,k G M S,k G O L,k B J E,k G G D,k F S F,k D M E]),
  ([P I L M,P E I L,P D G Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D E D,k A A F,k A B T,k D R S,k A A D,k D I F,k G J A,k D J D,k F J I,k E F G,k E G O,k E K S,k E L K,k F A G,k F A O,k F K E,k F J M,k D G T,k D L Q,k D S A,k D S B,k G I R,k G A R,k B L A,k F K L,k F K O,k E M A,k D F F,k D E J,k F A T,k G L L,k G O K,k F I M,k B Q Q,k G B L]), ([P G I L,P D G Q,P E G I,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D E D,k D I A,k A A F,k A B T,k D R S,k A A D,k D I F,k D I T,k G J A,k D J D,k F J B,k E F G,k E G O,k E K S,k E L K,k F A G,k A L R,k A Q Q,k D G T,k F F L,k F F M,k F J D,k E A D,k E A M,k D S B,k F R M,k G A R,k D K J,k F K L,k G B L,k B L D,k F I M,k E M A,k F A T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B D G,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B S E,k D B L,k D E D,k A A F,k A D A,k A B T,k D R S,k A A D,k D I F,k B B B,k G L M,k B I F,k B I K,k E F G,k E L K,k D J Q,k B T J,k I J M,k D G T,k D L Q,k F A O,k D E I,k G I R,k F I I,k G I O,k I J L,k B L A,k D L L,k B O J,k E M O,k A F I,k E R J,k F A K,k D M L,k E D T,k A A T,k F Q E,k B J D]), ([N G I L,P B D G,N D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k B S E,k D D O,k D E D,k A A F,k A B T,k D R S,k D I F,k B B B,k G J A,k G L M,k A L S,k D R R,k D E I,k D J D,k D R M,k E F G,k E L K,k D J Q,k B T J,k G I O,k F A G,k D G T,k D L Q,k A M K,k F A O,k D L L,k G I R,k E J O,k A T F,k B L S,k B R B,k B T B,k A T E,k A D I,k A F T,k E R L,k F A Q,k F B F,k F A S,k E B D,k A E A,k E D T,k E Q G,k F B G,k A T G,k E E S,k B A F,k E L T,k B Q Q,k D F F,k B K I,k G L L,k G O E,k F A R,k B S J,k E D O,k B A L,k F K O,k D G R,k B O J,k G J M,k E L S,k F Q B,k B J Q]),
  ([P E G I,N D E G],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k I J D,k I J K,k I J O,k D I A,k D I F,k G J A,k I J Q,k E F G,k E K S,k A E L,k F A G,k A Q Q,k E S R,k F J D,k B R I,k D S A,k F K L,k G A R]), ([P E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D D O,k D I A,k A A F,k A B T,k D R S,k A A D,k D I F,k D I T,k G L M,k A L S,k D J D,k E F G,k E K S,k E L K,k B T J,k A E L,k F S M,k D L A,k A M K,k F A O,k E S O,k A K M,k E J O,k I J R,k A F E,k B J L,k B M K,k A F B,k F T R,k G G S,k B I F,k D Q A,k I D J,k F J K,k F J L,k F J O,k D M O,k B R R,k B A I,k G I F,k E B B,k G L O,k G O L,k D G L,k G L L,k B O S,k B Q Q,k E M F,k E D Q]),
  ([N D E G,P B D G,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k I J S,k I J R,k I J Q,k B A R,k D D O,k A A F,k D R S,k D I F,k D I T,k D J A,k G L M,k B J M,k B M T,k B M K,k B M M,k A M D,k A L S,k D J D,k E K S,k E L K,k B T J,k G E B,k E J M,k F S M,k D L A,k D Q J,k D K G,k B M O,k F T R,k G G S,k G O E,k G O L,k A I S,k A R Q,k F J K,k A R R,k B R R,k G I D,k D Q L,k E S A,k E D T,k F S I,k D M O,k B Q A,k E M F]), ([N A D E,N J M R,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k I E K,k I J D,k I J S,k B K A,k B A R,k D D O,k A A F,k D I F,k A L S,k D J D,k E F G,k E K S,k E L K,k F S M,k D L A,k A K L,k F Q F,k B K B,k F A K]),
  ([N J M R,P F K R,P B D J,P D I L,P D E G,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k A E T,k I K A,k D I A,k A A D,k D I F,k B G K,k D I T,k E F G,k E K S,k E L K,k G I S,k A Q Q,k D L A,k B R D,k F B E,k E L R,k D M O,k E S L,k E T M,k B I O,k F I R]), ([N E G J,P J M R,N I L O],[k A A A,k A A B,k A A G,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D D O,k A A F,k D I F,k G L M,k A L S,k D J D,k E K S,k D B D,k F S M,k E J B,k D B A,k G O L,k G L L,k D K G]),
  ([P J M R,P D E G,N I L O],[k A A G,k A A J,k A A K,k A A M,k A A O,k I E K,k I J D,k I J K,k I J S,k I K D,k A A F,k D R S,k G L M,k D T D,k E R I,k D B J,k B T J,k G G T,k E D T,k D L L]), ([N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k I J S,k D A I,k B A R,k D I A,k A A F,k D R S,k A A D,k D I F,k B G K,k G L M,k A L T,k D B J,k D J D,k D R M,k E F G,k E K S,k E L K,k G I S,k B T J,k A E L,k F S M,k D L A,k D L Q,k D A O,k G I R,k F B E,k D A M,k F S L,k B B L,k B S I,k D B R,k E S Q,k A F B,k B I F,k F A R,k I J T,k A G J,k I K E,k B I Q,k I K A,k I K B,k E L R,k F T R,k E Q G,k A G I,k E R I,k A G G,k D B B,k B I O,k G A K,k E S G]),
  ([],[k A A A,k A A B,k A A J,k I K F,k D E D,k I J R,k D S T])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N D E F,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N D E F] := ⟨N D E F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 3 4 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N O Q R] := ⟨N O Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 12 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.main
