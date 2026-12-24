import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1873 original clauses, 305
learned clauses, 9906 unit-propagation hints, max 91 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [P K O Q], [N M Q R,N J K M], [N M Q R], [P M O S]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m2F A B D F, .m3F A B D F, .m1F A B D G, .m2F A B D I, .m3F A B D I, .m1F A B D L,
  .m1T A B E F, .m2F A B E F, .m3T A B E F, .m2F A B E I, .m3F A B F G, .m2F A B G L, .m1F A D E F, .m3F A D E F,
  .m3F A D E L, .m3F A D F I, .m3T A D F K, .m1F A D F L, .m3F A D F L, .m3T A D G J, .m3T A D G K, .m1F A D G L,
  .m1F A D I L, .m2T A D J K, .m3F A D L M, .m3T A E F K, .m3T A E G J, .m3T A E G K, .m1F A E I L, .m3T A F G J
]
private def sp1 : List (OrigSpec) := [
  .m3T A F G K, .m3F A F L M, .m2F A I J K, .m3F A I J K, .m1F A I L O, .m3F A L M O, .m1T B D E F, .m2T B D E F,
  .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I, .m1T B D E L, .m3T B D E L, .m1T B D F G, .m3F B D F I,
  .m3T B D F I, .m3F B D F K, .m1F B D F L, .m3F B D F L, .m3T B D F L, .m3F B D F O, .m1T B D G L, .m3F B D G L,
  .m3T B D G L, .m3F B D G M, .m3F B D G O, .m2T B D I J, .m1F B D I K, .m3F B D I K, .m1F B D I L, .m3F B D I L
]
private def sp2 : List (OrigSpec) := [
  .m2F B E F G, .m3F B E F I, .m3T B E F I, .m1T B E F L, .m3T B E F M, .m3F B E G L, .m3T B E G M, .m1F B E I L,
  .m3F B F G J, .m3T B F G K, .m1T B F I J, .m3F B F I L, .m3T B I L M, .m1F D E F G, .m2F D E F G, .m2T D E F G,
  .m3F D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F J, .m1F D E F K,
  .m1F D E F L, .m2F D E F L, .m2F D E G I, .m2F D E G L, .m1F D E I K, .m1F D E I L, .m2F D E I L, .m1F D E J K
]
private def sp3 : List (OrigSpec) := [
  .m1F D E J L, .m1F D E K L, .m1F D E L M, .m2F D E L M, .m1F D E L O, .m2F D E L O, .m3F D E L O, .m1F D F G I,
  .m2F D F G I, .m2T D F G I, .m3F D F G I, .m2T D F G J, .m3T D F G J, .m2F D F G K, .m1T D F G M, .m2F D F G M,
  .m2T D F I J, .m3T D F I J, .m1F D F I K, .m2F D F I K, .m3F D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L,
  .m1F D F I M, .m2F D F J K, .m3T D F J K, .m1F D F K L, .m1F D F L M, .m2F D F L M, .m3F D F L M, .m1T D F L O
]
private def sp4 : List (OrigSpec) := [
  .m2F D F L O, .m3F D F L O, .m2T D G I J, .m1F D G I K, .m1F D G I M, .m1F D G L M, .m2F D G L M, .m3F D G L M,
  .m2F D I J K, .m1T D I J M, .m2F D I J M, .m3F D I K L, .m1F D I K M, .m1T D I L M, .m2T D I L M, .m3T D I L M,
  .m1F D I L O, .m2T D I L O, .m2F D I L S, .m3F D I L S, .m2F D I M O, .m3F D I M O, .m3T D J K M, .m3T D J L M,
  .m2T D K L M, .m3F D L M O, .m3T D L M Q, .m3F D L M S, .m2F D L O R, .m3F D L O R, .m2F D L O S, .m1T E F G I
]
private def sp5 : List (OrigSpec) := [
  .m3T E F G I, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m2F E F G L, .m3F E F G L, .m3T E F G L, .m2T E F I J,
  .m3T E F I J, .m1T E F I K, .m1F E F I L, .m3F E F I L, .m2T E F J K, .m3F E F K L, .m3F E F K M, .m2T E F O Q,
  .m2T E G I J, .m3T E G I J, .m1F E G I K, .m1F E G I L, .m1T E G I M, .m1F E G J K, .m2F E G K M, .m2F E G L O,
  .m3F E G L O, .m2F E I J K, .m2F E I J M, .m3F E I K L, .m3T E I K M, .m2T E I K R, .m3T E I K R, .m1F E I L M
]
private def sp6 : List (OrigSpec) := [
  .m2T E I L M, .m3T E I L M, .m1T E J K M, .m3T E J K M, .m3T E J Q R, .m2T E K L M, .m2T E K M Q, .m3T E K O Q,
  .m3T E K Q R, .m3F E L M O, .m2T E L M Q, .m1F F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1T F G I K,
  .m1F F G I L, .m2F F G I L, .m1F F G I M, .m1F F G J K, .m3F F G J K, .m1F F G J L, .m1F F G J M, .m1F F G K L,
  .m1T F G K M, .m2T F G K R, .m2F F I J K, .m3F F I J K, .m2F F I J M, .m2T F I J Q, .m2T F I J R, .m2F F I K L
]
private def sp7 : List (OrigSpec) := [
  .m1F F I K M, .m3F F I K M, .m2T F I K R, .m3T F I K R, .m2T F I L M, .m3T F I L M, .m2T F I L O, .m3T F I L O,
  .m2F F I L S, .m3F F I L S, .m2F F I L T, .m3F F I L T, .m2F F I M O, .m3F F I M O, .m2T F I M Q, .m3T F I M Q,
  .m2F F I O S, .m2T F I Q R, .m3T F I Q R, .m2F F J K L, .m3F F J K L, .m2F F J K M, .m2T F J K R, .m3T F J K R,
  .m3T F J L M, .m1F F J M O, .m2T F J M Q, .m3T F J M Q, .m1T F J M R, .m3T F J M R, .m3T F J Q R, .m2T F K L O
]
private def sp8 : List (OrigSpec) := [
  .m2F F K M O, .m2T F K M R, .m3T F K M R, .m3T F K Q R, .m1F F L M O, .m2F F L M O, .m3F F L M O, .m2T F L M Q,
  .m2F F L O S, .m3F F L O S, .m1T G I J K, .m2F G I J K, .m1T G I J M, .m3T G I J M, .m2T G I J Q, .m3T G I J Q,
  .m2T G I J R, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m1T G I K M, .m3F G I K M, .m3T G I K M, .m3T G I K R,
  .m3T G I L M, .m2T G I L O, .m2F G I L S, .m3F G I L S, .m2F G I L T, .m3F G I L T, .m2F G I M O, .m2T G I M Q
]
private def sp9 : List (OrigSpec) := [
  .m3T G I M Q, .m2T G I O Q, .m2T G I Q R, .m2F G J K L, .m3F G J K L, .m2F G J K M, .m3F G J K M, .m3T G J K M,
  .m2T G J K R, .m3T G J K R, .m1T G J M Q, .m2T G J M Q, .m3T G J M Q, .m3T G J M R, .m1T G J Q R, .m3T G J Q R,
  .m2F G K M O, .m2F G K M S, .m3T G K O Q, .m3T G K Q R, .m2F G K R S, .m1F G L M O, .m2F G L M O, .m3F G L M O,
  .m2T G L M Q, .m3F G L M R, .m1F G L M S, .m3F G L M S, .m2F G L M T, .m2F G L O R, .m2F G L O S, .m2F I J K L
]
private def sp10 : List (OrigSpec) := [
  .m3F I J K L, .m1F I J K M, .m2F I J K M, .m2T I J K M, .m3F I J K M, .m1F I J K Q, .m3F I J K Q, .m2F I J L M,
  .m2F I J L O, .m2F I J M O, .m3T I J Q R, .m1T I K L O, .m2F I K L O, .m2T I K L Q, .m2F I K M O, .m3F I K M O,
  .m3T I K M O, .m2T I K M Q, .m3T I K M Q, .m1T I K M R, .m2F I K M R, .m3T I K M R, .m1T I K O Q, .m2T I K Q R,
  .m3F I K Q R, .m3T I K Q R, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m2T I L M Q, .m3T I L M Q
]
private def sp11 : List (OrigSpec) := [
  .m1T I L M S, .m2F I L M S, .m3F I L M S, .m2T I L O Q, .m1T I L O S, .m3T I L O S, .m3T I L O T, .m1F I M O Q,
  .m3F I M O Q, .m2T I M O S, .m3T I M O S, .m3F I M O T, .m2F I M Q R, .m2F I M Q S, .m2F I M S T, .m1F J K L M,
  .m1F J K L Q, .m1T J K M Q, .m2T J K M Q, .m3T J K M Q, .m1T J K M R, .m3T J K M R, .m2T J K O Q, .m3T J K O Q,
  .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m1F J K R S, .m2F J K R S, .m3F J K R S, .m2T J L M Q, .m3T J L M Q
]
private def sp12 : List (OrigSpec) := [
  .m1T J L M R, .m2T J L O Q, .m2F J M Q R, .m3F J M Q R, .m2T K L M Q, .m3T K L M Q, .m1T K L O R, .m2T K L Q R,
  .m1T K M O Q, .m3F K M O Q, .m3F K M O R, .m2F K M O T, .m3F K M O T, .m2F K M Q R, .m3F K M Q R, .m2F K M R S,
  .m2F K M S T, .m2T K O R T, .m2F K Q R S, .m3F K Q R S, .m1F L M O Q, .m2F L M O Q, .m2T L M O Q, .m1F L M O R,
  .m1F L M O S, .m2T L M O S, .m3T L M O S, .m1F L M O T, .m2F L M O T, .m3F L M O T, .m2F L M Q R, .m3F L M Q R
]
private def sp13 : List (OrigSpec) := [
  .m2F L M Q T, .m3F L M Q T, .m2F L M R S, .m2F L M S T, .m3T L O Q S, .m1F L O Q T, .m3F L O Q T, .m2F L O R S,
  .m3F L O R S, .m3F L O R T, .m2F L O S T, .m3F L O S T, .m2F L Q R S, .m1F M O Q R, .m1F M O Q S, .m3F M O Q S,
  .m3F M O R S, .m2T M O R T, .m1T M O S T, .m2T M O S T, .m3T M O S T, .m2F M Q R S, .m3F M Q R S, .k5 A B D E F,
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J
]
private def sp14 : List (OrigSpec) := [
  .k5 A B D F K, .k5 A B D G J, .k5 A B D G K, .k5 A B D I J, .k5 A B D I K, .k5 A B D L M, .k5 A B E F G, .k5 A B E F I,
  .k5 A B E F J, .k5 A B E F K, .k5 A B E G J, .k5 A B E G K, .k5 A B E I J, .k5 A B E J K, .k5 A B E M Q, .k5 A B F G J,
  .k5 A B F G M, .k5 A B F I J, .k5 A B F J K, .k5 A B G I J, .k5 A D E F J, .k5 A D E G J, .k5 A D E G K, .k5 A D E I J,
  .k5 A D F G J, .k5 A D F G K, .k5 A D F I J, .k5 A D F K R, .k5 A D G I J, .k5 A D G K R, .k5 A D I K M, .k5 A D J K R
]
private def sp15 : List (OrigSpec) := [
  .k5 A D L M Q, .k5 A E F G J, .k5 A E F G K, .k5 A E F I J, .k5 A E F I M, .k5 A E F J K, .k5 A E F K R, .k5 A E F M Q,
  .k5 A E F Q R, .k5 A E G I J, .k5 A E I M Q, .k5 A E I Q R, .k5 A E J K M, .k5 A E J M Q, .k5 A E J Q R, .k5 A E K Q R,
  .k5 A F G I J, .k5 A F G Q R, .k5 A F J M Q, .k5 A F J Q R, .k5 A F K Q R, .k5 A F L M Q, .k5 A G I J M, .k5 A G J M Q,
  .k5 A G L O Q, .k5 A I K M Q, .k5 A I L O Q, .k5 A J K M Q, .k5 A J K M R, .k5 A J K O Q, .k5 A J K Q R, .k5 B D E F G
]
private def sp16 : List (OrigSpec) := [
  .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F M, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J,
  .k5 B D E I K, .k5 B D E I M, .k5 B D E J K, .k5 B D E K M, .k5 B D E K R, .k5 B D E L M, .k5 B D E L O, .k5 B D E M Q,
  .k5 B D E O Q, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G Q, .k5 B D F I J, .k5 B D F I K, .k5 B D F J K,
  .k5 B D F J M, .k5 B D F J Q, .k5 B D F J R, .k5 B D F K M, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L M, .k5 B D F M Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B D G I J, .k5 B D G J K, .k5 B D G J Q, .k5 B D G J R, .k5 B D G K R, .k5 B D G L M, .k5 B D G M Q, .k5 B D I J Q,
  .k5 B D I J R, .k5 B D I K M, .k5 B D I K Q, .k5 B D I K R, .k5 B D I M Q, .k5 B D J K M, .k5 B D J K R, .k5 B D J M Q,
  .k5 B D K M Q, .k5 B D L M Q, .k5 B E F G J, .k5 B E F G K, .k5 B E F I J, .k5 B E F I K, .k5 B E F J K, .k5 B E F J Q,
  .k5 B E F K R, .k5 B E F M Q, .k5 B E G I J, .k5 B E I K M, .k5 B E I K Q, .k5 B E I K R, .k5 B E I Q R, .k5 B E J M Q
]
private def sp18 : List (OrigSpec) := [
  .k5 B E J Q R, .k5 B E K M Q, .k5 B F G I J, .k5 B F G J K, .k5 B F G J Q, .k5 B F G K Q, .k5 B F G M Q, .k5 B F I J M,
  .k5 B F I J Q, .k5 B F I J R, .k5 B F I K M, .k5 B F I K Q, .k5 B F I K R, .k5 B F I L M, .k5 B F I M Q, .k5 B F J K Q,
  .k5 B F J M Q, .k5 B F J M R, .k5 B F J Q R, .k5 B F K Q R, .k5 B F L M Q, .k5 B G I J Q, .k5 B G I J R, .k5 B G I K Q,
  .k5 B G I M Q, .k5 B G I Q R, .k5 B G J M Q, .k5 B G J Q R, .k5 B G K M Q, .k5 B I J O Q, .k5 B I K M Q, .k5 B I K O Q
]
private def sp19 : List (OrigSpec) := [
  .k5 B I L O Q, .k5 B I M O S, .k5 B J K M Q, .k5 B J K M R, .k5 B J K Q R, .k5 D E G I J, .k5 D E L M Q, .k5 D F G I J,
  .k5 D F G J K, .k5 D F G K R, .k5 D F G L M, .k5 D F G M Q, .k5 D F I J Q, .k5 D F I K M, .k5 D F I K Q, .k5 D F I K R,
  .k5 D F I L M, .k5 D F I L O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F I Q R, .k5 D F J K M, .k5 D F J M Q, .k5 D F J Q R,
  .k5 D F K M Q, .k5 D F K O Q, .k5 D F L M O, .k5 D F L M Q, .k5 D F L O Q, .k5 D F L O T, .k5 D F M O Q, .k5 D F M O S
]
private def sp20 : List (OrigSpec) := [
  .k5 D G I J O, .k5 D G I K R, .k5 D G I M Q, .k5 D G I O Q, .k5 D G J K R, .k5 D G J Q R, .k5 D G K M Q, .k5 D G K O Q,
  .k5 D G L M Q, .k5 D G L O Q, .k5 D I K M Q, .k5 D I K O Q, .k5 D I K Q R, .k5 D I L M Q, .k5 D I L O Q, .k5 D I L O S,
  .k5 D I M O S, .k5 D J K Q R, .k5 D K L M Q, .k5 D K M O S, .k5 D L M O S, .k5 D L M Q S, .k5 D L Q R T, .k5 E F G I J,
  .k5 E F G J K, .k5 E F G J Q, .k5 E F G J R, .k5 E F G K M, .k5 E F G K R, .k5 E F G M Q, .k5 E F G O Q, .k5 E F G Q R
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I J L, .k5 E F I J M, .k5 E F I J Q, .k5 E F I J R, .k5 E F I K M, .k5 E F I K Q, .k5 E F I K R, .k5 E F I L M,
  .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I Q R, .k5 E F J K Q, .k5 E F J K R, .k5 E F J M Q, .k5 E F J O Q,
  .k5 E F J Q R, .k5 E F K M Q, .k5 E F K Q R, .k5 E F L M Q, .k5 E F L O Q, .k5 E G I J M, .k5 E G I J Q, .k5 E G I J R,
  .k5 E G I K M, .k5 E G I K Q, .k5 E G I K R, .k5 E G I L M, .k5 E G I L O, .k5 E G I M Q, .k5 E G I O Q, .k5 E G I Q R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G J K M, .k5 E G J K R, .k5 E G J M Q, .k5 E G J Q R, .k5 E G K M Q, .k5 E G K O Q, .k5 E G K Q R, .k5 E G L M Q,
  .k5 E G L O Q, .k5 E G M O Q, .k5 E I J M Q, .k5 E I K M Q, .k5 E I K O Q, .k5 E I K Q R, .k5 E I K R T, .k5 E I L M Q,
  .k5 E I L O Q, .k5 E I M O Q, .k5 E I M O S, .k5 E I M R T, .k5 E J K M Q, .k5 E J K M R, .k5 E J K O Q, .k5 E J K Q R,
  .k5 E J M O Q, .k5 E J M O S, .k5 E J M Q T, .k5 E J Q R T, .k5 E J R S T, .k5 E K L O Q, .k5 E K M O Q, .k5 E K M O S
]
private def sp23 : List (OrigSpec) := [
  .k5 E K R S T, .k5 E L M O S, .k5 E L M Q S, .k5 E L O S T, .k5 E M O S T, .k5 F G I J M, .k5 F G I J Q, .k5 F G I J R,
  .k5 F G I J S, .k5 F G I K M, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L M, .k5 F G I L O, .k5 F G I L S, .k5 F G I M Q,
  .k5 F G I O Q, .k5 F G I Q R, .k5 F G J K M, .k5 F G J K R, .k5 F G J L M, .k5 F G J M Q, .k5 F G J M R, .k5 F G J Q R,
  .k5 F G K M Q, .k5 F G K O Q, .k5 F G K Q R, .k5 F G L M Q, .k5 F G L O Q, .k5 F G M O Q, .k5 F G M O S, .k5 F I J M Q
]
private def sp24 : List (OrigSpec) := [
  .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K Q R, .k5 F I L M Q, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S,
  .k5 F I L O T, .k5 F I M O Q, .k5 F I M O S, .k5 F J K M Q, .k5 F J K M R, .k5 F J K O Q, .k5 F J K Q R, .k5 F J L M Q,
  .k5 F J M O Q, .k5 F J M O S, .k5 F J M Q T, .k5 F J Q R T, .k5 F J R S T, .k5 F K L M Q, .k5 F K M O Q, .k5 F K M O S,
  .k5 F K R S T, .k5 F L M O S, .k5 F M O S T, .k5 G I J M Q, .k5 G I J O Q, .k5 G I J Q R, .k5 G I K M Q, .k5 G I K M R
]
private def sp25 : List (OrigSpec) := [
  .k5 G I K O Q, .k5 G I K Q R, .k5 G I L M Q, .k5 G I L O Q, .k5 G I L O S, .k5 G I L O T, .k5 G I M O Q, .k5 G I M O S,
  .k5 G I M S T, .k5 G J K M Q, .k5 G J K M R, .k5 G J K O Q, .k5 G J K Q R, .k5 G J L M Q, .k5 G J M O Q, .k5 G J M O S,
  .k5 G J M Q T, .k5 G J Q R T, .k5 G J R S T, .k5 G K L M Q, .k5 G K M O Q, .k5 G K M O S, .k5 G K R S T, .k5 G M O S T,
  .k5 I K L M Q, .k5 I K M O Q, .k5 I K M O S, .k5 I K R S T, .k5 I L O S T, .k5 I M O S T, .k5 J K M O Q, .k5 J K M O S
]
private def sp26 : List (OrigSpec) := [
  .k5 J K M Q S, .k5 J K M Q T, .k5 J K M R T, .k5 J K M S T, .k5 J K Q R T, .k5 J K R S T, .k5 J L R S T, .k5 J M O S T,
  .k5 J M R S T, .k5 K L M O S, .k5 K L M Q S, .k5 K L R S T, .k5 K M O Q T, .k5 K M O R T, .k5 K M O S T, .k6 A B D F G I,
  .k6 A B D F G L, .k6 A B D F G O, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I K, .k6 A B D F I L, .k6 A B D F I M, .k6 A B D F I O,
  .k6 A B D F I S, .k6 A B D F J K, .k6 A B D F K L, .k6 A B D F K O, .k6 A B D F L M, .k6 A B D F L O, .k6 A B D F L S, .k6 A B D F L T
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D F M O, .k6 A B D F O S, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D G L O, .k6 A B D G L S,
  .k6 A B D G L T, .k6 A B D G M O, .k6 A B D G O S, .k6 A B D G S T, .k6 A B D I K L, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I M O,
  .k6 A B D I O S, .k6 A B D J K L, .k6 A B D L M O, .k6 A B D L M S, .k6 A B D L O S, .k6 A B D L O T, .k6 A B D L R S, .k6 A B D L S T,
  .k6 A B D O R S, .k6 A B D O S T, .k6 A B E F I L, .k6 A B E F M O, .k6 A B E G L S, .k6 A B E I K L, .k6 A B E I L S, .k6 A B E I M O
]
private def sp28 : List (OrigSpec) := [
  .k6 A B E L M O, .k6 A B F G I K, .k6 A B F G I L, .k6 A B F G J K, .k6 A B F G K L, .k6 A B F G K M, .k6 A B F G L S, .k6 A B F G L T,
  .k6 A B F G M O, .k6 A B F G O S, .k6 A B F G S T, .k6 A B F I K L, .k6 A B F I L S, .k6 A B F J K L, .k6 A B F L M O, .k6 A B F L O R,
  .k6 A B F L O S, .k6 A B G I M O, .k6 A B G L S T, .k6 A B L M O T, .k6 A B L O S T, .k6 A B M Q R S, .k6 A B O Q R S, .k6 A D E F I L,
  .k6 A D E F L T, .k6 A D E I K L, .k6 A D E I L S, .k6 A D E L M O, .k6 A D E L O S, .k6 A D F I K L, .k6 A D F I L S, .k6 A D F I M O
]
private def sp29 : List (OrigSpec) := [
  .k6 A D F L M O, .k6 A D F L O S, .k6 A D F L S T, .k6 A D F M O T, .k6 A D F O S T, .k6 A D G I K L, .k6 A D G I M O, .k6 A D G L M O,
  .k6 A D G L O S, .k6 A D G L S T, .k6 A D G M O T, .k6 A D G O R S, .k6 A D G O S T, .k6 A D I L R S, .k6 A D I L S T, .k6 A D I M O T,
  .k6 A D L M O T, .k6 A D L M R S, .k6 A D L O R S, .k6 A D L O S T, .k6 A D M Q R S, .k6 A E F G I K, .k6 A E F G I L, .k6 A E F G K L,
  .k6 A E F G L O, .k6 A E F G L S, .k6 A E F G L T, .k6 A E F G S T, .k6 A E F J K L, .k6 A E F L M O, .k6 A E F L O S, .k6 A E G I L S
]
private def sp30 : List (OrigSpec) := [
  .k6 A E G I L T, .k6 A E G I M O, .k6 A E G K L S, .k6 A E G L M O, .k6 A E G L O S, .k6 A E I L S T, .k6 A E I M O T, .k6 A E L M O T,
  .k6 A F G I K L, .k6 A F G L O S, .k6 A F I L S T, .k6 A F I M O T, .k6 A F L M O T, .k6 A F L O R S, .k6 A F L O S T, .k6 A F M Q R S,
  .k6 A F O Q R S, .k6 A G I K L S, .k6 A G I L S T, .k6 A G I M O T, .k6 A G L M O T, .k6 A G L O S T, .k6 A G O Q R S, .k6 A I J K L S,
  .k6 A I M Q R S, .k6 A I O Q R S, .k6 A J K L S T, .k6 A J K M O T, .k6 A L M Q R S, .k6 A L O Q R S, .k6 B D F G I L, .k6 B D F G L T
]
private def sp31 : List (OrigSpec) := [
  .k6 B D F I K L, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F J K L, .k6 B D F L M O, .k6 B D F L O S, .k6 B D F L S T, .k6 B D F M O T,
  .k6 B D G I K L, .k6 B D G I L S, .k6 B D G J K L, .k6 B D G K M O, .k6 B D G L M O, .k6 B D G L O S, .k6 B D G L S T, .k6 B D I K L S,
  .k6 B D I K M O, .k6 B D I L S T, .k6 B D I M O T, .k6 B D K M O T, .k6 B D L M O T, .k6 B D L M Q R, .k6 B D L M R S, .k6 B D L O R S,
  .k6 B D L O S T, .k6 B D M Q R S, .k6 B E F G K L, .k6 B E F G L O, .k6 B E F I K L, .k6 B E F I L S, .k6 B E F I L T, .k6 B E F J K L
]
private def sp32 : List (OrigSpec) := [
  .k6 B E G I K L, .k6 B E G I L S, .k6 B E G I L T, .k6 B E G I M O, .k6 B E G I Q S, .k6 B E I K S T, .k6 B E L O R S, .k6 B E L O S T,
  .k6 B F G J K L, .k6 B F I K L S, .k6 B G I K L S, .k6 B G L M O T, .k6 B G L O S T, .k6 B J K L R S, .k6 B L M Q R S, .k6 B L O Q R S,
  .k6 D E F G I L, .k6 D E F G I M, .k6 D E F G J K, .k6 D E F G K L, .k6 D E F G K M, .k6 D E F G L O, .k6 D E F G L T, .k6 D E F G M T,
  .k6 D E F I K L, .k6 D E F I K M, .k6 D E F I L S, .k6 D E F I L T, .k6 D E F I M O, .k6 D E F J K L, .k6 D E F J R S, .k6 D E F L M O
]
private def sp33 : List (OrigSpec) := [
  .k6 D E F L O S, .k6 D E F L S T, .k6 D E F M O T, .k6 D E G I K L, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I M O, .k6 D E G I S T,
  .k6 D E G J K L, .k6 D E G L O S, .k6 D E G L S T, .k6 D E I J K L, .k6 D E I K L S, .k6 D E I K L T, .k6 D E I K M O, .k6 D E I K O T,
  .k6 D E I K R S, .k6 D E I L S T, .k6 D E I M O T, .k6 D E J K L S, .k6 D E J K L T, .k6 D E J M O T, .k6 D E K M O T, .k6 D E L M O T,
  .k6 D E L M Q R, .k6 D E L M S T, .k6 D E L O R S, .k6 D E L O S T, .k6 D E L Q R S, .k6 D E M Q R S, .k6 D E O Q R S, .k6 D F G I K L
]
private def sp34 : List (OrigSpec) := [
  .k6 D F G I K M, .k6 D F G I L M, .k6 D F G I L S, .k6 D F G I L T, .k6 D F G I M O, .k6 D F G J K L, .k6 D F G K L S, .k6 D F G K M O,
  .k6 D F G M O T, .k6 D F I J K L, .k6 D F I K L S, .k6 D F I K M O, .k6 D F I L S T, .k6 D F I M O T, .k6 D F I O R S, .k6 D F I O S T,
  .k6 D F J K L S, .k6 D F J M O T, .k6 D F J M Q R, .k6 D F K M O T, .k6 D F L M O T, .k6 D F L O Q R, .k6 D F L O R S, .k6 D F L O S T,
  .k6 D F M Q R S, .k6 D G I K L S, .k6 D G I K M O, .k6 D G I L S T, .k6 D G I M O T, .k6 D G K M O T, .k6 D G K Q R S, .k6 D G L M O T
]
private def sp35 : List (OrigSpec) := [
  .k6 D G L M R S, .k6 D G L O R S, .k6 D G L O S T, .k6 D G M Q R S, .k6 D I J K L S, .k6 D I K L S T, .k6 D I K M O T, .k6 D I K M R S,
  .k6 D I K Q R S, .k6 D I L Q R S, .k6 D I M Q R S, .k6 D I M R S T, .k6 D I O Q R S, .k6 D J K M O T, .k6 D K M Q R S, .k6 D L M Q R S,
  .k6 D L O Q R S, .k6 E F G I K L, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G J K L, .k6 E F I J K L, .k6 E F I J K M, .k6 E F J K L S,
  .k6 E F K M O T, .k6 E F M Q R S, .k6 E G I K L S, .k6 E G I K M O, .k6 E G I L S T, .k6 E G I M O T, .k6 E G K M O T, .k6 E G L Q R S
]
private def sp36 : List (OrigSpec) := [
  .k6 E G M Q R S, .k6 E I J K L S, .k6 E I J K L T, .k6 E I K M O T, .k6 E I K Q R S, .k6 E I M Q R S, .k6 E K M Q R S, .k6 E L M Q R S,
  .k6 E L O Q R S, .k6 F G I K L S, .k6 F G I K M O, .k6 F G I K R S, .k6 F G I L S T, .k6 F G I M O T, .k6 F G I M R S, .k6 F G I O R S,
  .k6 F G J K L Q, .k6 F G J K L R, .k6 F G J K L S, .k6 F G J M O T, .k6 F G K M O T, .k6 F G L M O T, .k6 F G L M R S, .k6 F G L O S T,
  .k6 F G L Q R S, .k6 F G M Q R S, .k6 F I J K L S, .k6 F I J M O T, .k6 F I K M O T, .k6 F I K M Q R, .k6 F I K O R S, .k6 F I K O S T
]
private def sp37 : List (OrigSpec) := [
  .k6 F I K Q R S, .k6 F I M O Q R, .k6 F I M Q R S, .k6 F I O Q R S, .k6 F J M Q R S, .k6 F K M Q R S, .k6 F L M Q R S, .k6 F L O Q R S,
  .k6 F M Q R S T, .k6 G I K M O T, .k6 G I K M Q R, .k6 G I K O R S, .k6 G I K Q R S, .k6 G I L M Q T, .k6 G I M O Q R, .k6 G I M Q R S,
  .k6 G J K L S T, .k6 G J K M O T, .k6 G J M Q R S, .k6 G K M Q R S, .k6 G L M Q R S, .k6 G L O Q R S, .k6 G M Q R S T, .k6 I J K L O S,
  .k6 I J K L R S, .k6 I J K L S T, .k6 I J K M O T, .k6 I J K M Q R, .k6 I J K O R S, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J L M O T
]
private def sp38 : List (OrigSpec) := [
  .k6 I J M Q R S, .k6 I J O Q R S, .k6 I J Q R S T, .k6 I K M Q R S, .k6 I K Q R S T, .k6 I L M Q R S, .k6 I M O Q R S, .k6 I M Q R S T,
  .k6 K M Q R S T, .k6 L M O Q R S, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E,
  .j35 A G D B E F, .j44 A I B D E F, .j44 A I D E B F, .j44 A I D F B E, .j35 A I B B D F, .j35 A I D B E F, .j35 A I D E F G, .j35 A I F B D G,
  .j35 A I G B D F, .j44 A J D I E F, .j44 A J D I F G, .j44 A J F I B D, .j44 A J F I B E, .j44 A J F I D G, .j44 A J F I E G, .j44 A J G I B D
]
private def sp39 : List (OrigSpec) := [
  .j35 A J I B D F, .j35 A J I B D G, .j35 A J I D F G, .j35 A J I E F G, .j44 A K B D E F, .j44 A K B D E G, .j44 A K D E B G, .j44 A K D I B E,
  .j44 A K D I E F, .j44 A K D I F G, .j44 A K G I B D, .j35 A K I B D F, .j44 A L B D E F, .j44 A L B D J K, .j44 A L D E J K, .j44 A L D F E G,
  .j44 A L D F J K, .j44 A L D G E F, .j44 A L D G J K, .j35 A L B E F G, .j35 A L B E F I, .j35 A L B E I K, .j35 A L D B E F, .j35 A L D B E G,
  .j35 A L D B E I, .j35 A L D B F G, .j35 A L D B F I, .j35 A L D E F I, .j35 A L D F J K, .j35 A L D G J K, .j35 A L F B D G, .j35 A L F B D I
]
private def sp40 : List (OrigSpec) := [
  .j35 A L F B E I, .j35 A L G B D F, .j35 A L G B D I, .j35 A L I B D F, .j44 A M B D J K, .j44 A M D L J K, .j35 A M B D G K, .j35 A M D B E G,
  .j35 A M D B F I, .j35 A M I I J K, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B D J, .j35 A M L B F J, .j35 A M L D F J,
  .j35 A M L E F G, .j35 A M L I J K, .j35 A O B D L M, .j35 A O F B D L, .j35 A O G F L M, .j35 A O L B D F, .j35 A O L B D I, .j35 A O L B D M,
  .j35 A O L B I K, .j35 A O L D G M, .j35 A O L D I M, .j35 A O L E F M, .j35 A O L F G M, .j35 A O L F I M, .j35 A O L G I K, .j35 A O L G I M
]
private def sp41 : List (OrigSpec) := [
  .j35 A O L I J K, .j35 A O L I K M, .j44 B I D E D F, .j44 B I D F E G, .j35 B I D E F G, .j44 B J D I E F, .j44 B J D I F G, .j44 B J F I D G,
  .j44 B J F I E G, .j44 B J G I E F, .j35 B J I D F G, .j35 B J I E F G, .j44 B K D E F G, .j44 B K D F E G, .j44 B K D F E J, .j44 B K D F G I,
  .j44 B K D F G J, .j44 B K D G E F, .j44 B K D G F I, .j44 B K D G F J, .j44 B K D I E F, .j44 B K D I E G, .j44 B K D I F J, .j44 B K D I G J,
  .j44 B L D E G I, .j44 B L D E I K, .j44 B L D E J K, .j44 B L D F I K, .j44 B L D F J K, .j44 B L D G J K, .j44 B L E F J K, .j35 B L D E F G
]
private def sp42 : List (OrigSpec) := [
  .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D F G I, .j35 B L D F G J,
  .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j35 B L F E I K, .j35 B L G E I K,
  .j44 B M D E J K, .j44 B M D L E G, .j44 B M D L E J, .j44 B M D L F I, .j44 B M D L J K, .j44 B M G L E J, .j35 B M L E F K, .j35 B M L I J K,
  .j35 B O D F I M, .j35 B O L D G I, .j35 B O L D G K, .j35 B O L D I K, .j35 B O L D I M, .j35 B O L D K M, .j35 B O L F I M, .j35 B O L I J K
]
private def sp43 : List (OrigSpec) := [
  .j44 B Q D M E J, .j44 B Q D M F J, .j44 B Q L M F I, .j35 B Q M D G K, .j35 B Q O D I K, .j44 D J G I E F, .j35 D J I E F G, .j44 D K F G E I,
  .j44 D K F G E J, .j44 D K F I E G, .j44 D K F I E J, .j44 D K F I G J, .j44 D K G I E F, .j44 D K G I E J, .j44 D L F G E I, .j44 D L F G J K,
  .j35 D L F E G I, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F G I K, .j35 D L G E F I, .j35 D L G E I K, .j35 D L G E J K,
  .j35 D L G F I K, .j35 D L I E F K, .j35 D L I E J K, .j44 D M F I E J, .j44 D M F L E I, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L G I
]
private def sp44 : List (OrigSpec) := [
  .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I F J, .j44 D M G L E K, .j44 D M G L F I, .j44 D M I K E F, .j44 D M I K E G, .j44 D M I L E J,
  .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L F K, .j35 D M F E F K, .j35 D M F E G K, .j35 D M F E I K, .j35 D M F G I K,
  .j35 D M G E F I, .j35 D M G E J K, .j35 D M G F I K, .j35 D M I E F K, .j35 D M I I J K, .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F J,
  .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G I, .j35 D M L F G J
]
private def sp45 : List (OrigSpec) := [
  .j35 D M L F G K, .j35 D M L F I K, .j35 D M L I J K, .j44 D O F L E K, .j44 D O F L E M, .j44 D O F L I K, .j44 D O F L J M, .j44 D O F L K M,
  .j44 D O G L F J, .j44 D O G L J M, .j44 D O I L E M, .j44 D O I L F M, .j44 D O I L L M, .j35 D O F E F K, .j35 D O F E F M, .j35 D O F E G I,
  .j35 D O F E I M, .j35 D O F G I M, .j35 D O F I K M, .j35 D O G E I M, .j35 D O G E L M, .j35 D O G F I M, .j35 D O I E G K, .j35 D O L E F G,
  .j35 D O L E F I, .j35 D O L E F K, .j35 D O L E F M, .j35 D O L E G I, .j35 D O L E I K, .j35 D O L E I M, .j35 D O L E J K, .j35 D O L E J M
]
private def sp46 : List (OrigSpec) := [
  .j35 D O L E K M, .j35 D O L E L M, .j35 D O L F G I, .j35 D O L F G K, .j35 D O L F G M, .j35 D O L F I K, .j35 D O L F I M, .j35 D O L F J M,
  .j35 D O L F K M, .j35 D O L F L M, .j35 D O L G I M, .j35 D O L G J M, .j35 D O L G K M, .j35 D O L I J K, .j35 D O L I J M, .j35 D O L I K M,
  .j44 D Q F K E J, .j44 D Q F M E F, .j44 D Q F M E I, .j44 D Q F M E J, .j44 D Q F M G I, .j44 D Q F M G J, .j44 D Q F M G K, .j44 D Q F M I J,
  .j44 D Q F M I K, .j44 D Q F M J K, .j44 D Q G K E J, .j44 D Q G M F I, .j44 D Q G M F J, .j44 D Q G M F K, .j44 D Q G M I K, .j44 D Q G M J K
]
private def sp47 : List (OrigSpec) := [
  .j44 D Q I K E J, .j44 D Q I M E F, .j44 D Q I M E J, .j44 D Q I M E K, .j44 D Q I M F G, .j44 D Q I M F J, .j44 D Q I M F K, .j44 D Q I M G J,
  .j44 D Q I M G K, .j44 D Q I M J K, .j44 D Q I O F K, .j44 D Q K M E J, .j44 D Q K M F I, .j44 D Q K M F J, .j44 D Q L M E F, .j44 D Q L M E G,
  .j44 D Q L M E I, .j44 D Q L M E J, .j44 D Q L M E L, .j44 D Q L M F G, .j44 D Q L M F I, .j44 D Q L M F J, .j44 D Q L M F K, .j44 D Q L M F L,
  .j44 D Q L M G I, .j44 D Q L M G J, .j44 D Q L M G L, .j44 D Q L M I J, .j44 D Q L M I K, .j44 D Q L O F G, .j44 D Q L O I J, .j44 D Q M O F J
]
private def sp48 : List (OrigSpec) := [
  .j35 D Q L F I L, .j35 D Q M E I K, .j35 D Q M F I K, .j35 D Q M G I K, .j44 D R G K E J, .j44 D R I K E J, .j44 D R I M F I, .j44 D R K M E J,
  .j35 D R L E F I, .j35 D S F E I L, .j35 D S F E K L, .j35 D S F L O R, .j35 D S G F I L, .j35 D S G J K L, .j35 D S G L M R, .j35 D S L E F I,
  .j35 D S L F G L, .j35 D S L F G R, .j35 D S L M Q R, .j44 E K F I G J, .j44 E K G I F J, .j44 E L F G J K, .j44 E L F I J K, .j35 E L F G I K,
  .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L I F J K, .j44 E M F K G J, .j44 E M F L J K, .j44 E M G I F K
]
private def sp49 : List (OrigSpec) := [
  .j44 E M G K F J, .j44 E M G L F K, .j44 E M G L J K, .j44 E M I K F G, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G K, .j44 E M I L J K,
  .j35 E M F G J K, .j35 E M F I J K, .j35 E M I F G K, .j35 E M L F G I, .j35 E M L F G K, .j35 E M L F J K, .j35 E M L G J K, .j35 E M L I J K,
  .j44 E O F I J M, .j44 E O F L K M, .j44 E O I L F J, .j44 E O I L F M, .j44 E O I L J K, .j44 E O I L K M, .j35 E O L F G I, .j35 E O L F G M,
  .j35 E O L F I M, .j35 E O L F J K, .j35 E O L F J M, .j35 E O L F K M, .j35 E O L G I M, .j35 E O L G J M, .j35 E O L G K M, .j35 E O L I J K
]
private def sp50 : List (OrigSpec) := [
  .j35 E O L I J M, .j35 E O L I K M, .j44 E Q F M G J, .j44 E Q F M I J, .j44 E Q F M I K, .j44 E Q F M J K, .j44 E Q G M F J, .j44 E Q G M I K,
  .j44 E Q I K F J, .j44 E Q I M F G, .j44 E Q I M F J, .j44 E Q I M F K, .j44 E Q I M G I, .j44 E Q I M G K, .j44 E Q I M J K, .j44 E Q K M F J,
  .j44 E Q K M G I, .j44 E Q K M G J, .j44 E Q K M I J, .j44 E Q L M F J, .j44 E Q L M G I, .j44 E Q L M G J, .j44 E Q L M I J, .j44 E Q L O F J,
  .j44 E Q L O G J, .j44 E Q L O I J, .j35 E Q L F G I, .j35 E Q L I J K, .j35 E Q M F G I, .j35 E Q M F I K, .j35 E Q M G I K, .j35 E Q O F G I
]
private def sp51 : List (OrigSpec) := [
  .j35 E Q O G I K, .j44 E R G Q F J, .j44 E R I K M Q, .j44 E R I M G I, .j44 E R I M J K, .j44 E R I Q G J, .j44 E R J Q G K, .j44 E R K M F J,
  .j44 E R K M G J, .j44 E R K O M Q, .j44 E R L O F J, .j44 E R L O J K, .j44 E S G I I L, .j44 E S G K L M, .j44 E S L O I J, .j44 F K G I I J,
  .j44 F L G I J K, .j35 F L G I J K, .j35 F L I G J K, .j44 F M G L I K, .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K,
  .j35 F M I G J K, .j35 F M I I J K, .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O G L I K, .j44 F O G L I M, .j44 F O G L J M
]
private def sp52 : List (OrigSpec) := [
  .j44 F O G L K M, .j44 F O I L G M, .j44 F O I L I K, .j44 F O I L J K, .j44 F O I L J M, .j44 F O I L K M, .j35 F O G I K M, .j35 F O I G K M,
  .j35 F O L G I M, .j35 F O L G J M, .j35 F O L G K M, .j35 F O L I J M, .j35 F O L I K M, .j44 F Q G M I K, .j44 F Q G M J K, .j44 F Q G O I K,
  .j44 F Q I M G I, .j44 F Q I M G J, .j44 F Q I M G K, .j44 F Q I M J K, .j44 F Q K M G J, .j44 F Q K M I J, .j44 F Q L M G I, .j44 F Q L M G J,
  .j44 F Q L M I J, .j44 F Q L M I K, .j44 F Q L O G I, .j44 F Q L O G J, .j44 F Q L O G K, .j44 F Q L O I J, .j44 F Q L O I K, .j44 F Q M O G I
]
private def sp53 : List (OrigSpec) := [
  .j44 F Q M O G J, .j44 F Q M O G K, .j44 F Q M O I J, .j44 F Q M O I K, .j35 F Q I G J K, .j35 F Q M G I K, .j35 F Q O G I K, .j35 F Q O J K L,
  .j44 F R I K G J, .j44 F R I L M Q, .j44 F R I Q G J, .j44 F R L M G I, .j44 F R L O G J, .j44 F S G K K R, .j44 F S I L Q R, .j44 F S I O K R,
  .j44 F S J K K R, .j44 F S K O J R, .j44 F S L O K R, .j44 F S M O K R, .j35 F S G I K L, .j35 F S G I K R, .j35 F S G I M R, .j35 F S G K Q R,
  .j35 F S G L M R, .j35 F S G L O R, .j35 F S G M Q R, .j35 F S I J K L, .j35 F S I M Q R, .j35 F S L G J R, .j35 F S L G Q R, .j35 F S L I J R
]
private def sp54 : List (OrigSpec) := [
  .j35 F S L I K R, .j35 F S L I M R, .j35 F S L J K L, .j35 F S L J M R, .j35 F S L K M R, .j35 F S L K Q R, .j35 F S L M Q R, .j35 F S L O Q R,
  .j35 F S O I K R, .j35 F T G I M O, .j35 F T G K M O, .j35 F T G L M O, .j35 F T G L O S, .j35 F T L I M O, .j35 F T L I O S, .j35 F T L K M O,
  .j35 F T L K O S, .j35 F T S I K O, .j35 F T S L M R, .j35 F T S L O R, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M,
  .j44 G O K L I K, .j35 G O L I K M, .j44 G Q I M J K, .j44 G Q I O J K, .j44 G Q L M I K, .j44 G Q L O I K, .j44 G Q M O I K, .j44 G Q M O J K
]
private def sp55 : List (OrigSpec) := [
  .j44 G R I K M Q, .j44 G R I L M Q, .j44 G R I Q J K, .j44 G R K L M Q, .j44 G R K M J Q, .j44 G S I L J R, .j44 G S I L Q R, .j44 G S I O J R,
  .j44 G S I O K R, .j44 G S K O J R, .j44 G S L O J R, .j44 G S L O K R, .j44 G S L O Q R, .j44 G S M O K R, .j44 G S M O Q R, .j35 G S I M Q R,
  .j35 G S L I K L, .j35 G S L J K L, .j35 G S L K M R, .j35 G S L K Q R, .j35 G S L M Q R, .j35 G T L I M O, .j35 G T L I O S, .j35 G T L K M O,
  .j35 G T L K O S, .j35 G T L L M O, .j35 G T M L M O, .j35 G T S L M R, .j35 G T S L O R, .j35 G T S M Q R, .j35 I O L J K L, .j35 I O L J K M
]
private def sp56 : List (OrigSpec) := [
  .j35 I O L J L M, .j35 I O M J K M, .j44 I Q L M J K, .j44 I Q L O J K, .j44 I Q M O J K, .j35 I Q K J K L, .j44 I R K M J Q, .j44 I R K M M Q,
  .j44 I R L M J K, .j44 I R L M K Q, .j44 I R L O J K, .j44 I R L O J Q, .j44 I R L O K Q, .j44 I R L O M Q, .j44 I R M O J K, .j44 I S K M M R,
  .j44 I S K O J R, .j44 I S K O Q R, .j44 I S L M K R, .j44 I S L O J K, .j44 I S L O J R, .j44 I S L O K R, .j44 I S L O Q R, .j44 I S M O J K,
  .j44 I S M O J R, .j44 I S M O K Q, .j44 I S M O K R, .j44 I S M O Q R, .j35 I S K J Q R, .j35 I S L J K L, .j35 I S L J K R, .j35 I S L J M R
]
private def sp57 : List (OrigSpec) := [
  .j35 I S L J Q R, .j35 I S L K M R, .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L M Q R, .j35 I S L O Q R, .j35 I S M J K L, .j35 I S M J Q R,
  .j35 I S O J K L, .j35 I S O K Q R, .j35 I S O M Q R, .j44 I T L O M O, .j44 I T L O M Q, .j44 I T L O O S, .j44 I T O R M Q, .j35 I T L J K L,
  .j35 I T L J M O, .j35 I T L K M O, .j35 I T L K O S, .j35 I T L M R S, .j35 I T L Q R S, .j44 J S K O Q R, .j44 J S K Q Q R, .j44 J S L O Q R,
  .j44 J S M O K L, .j44 J S M O K R, .j44 J S M O Q R, .j35 J S K O Q R, .j44 K Q L M M O, .j44 K R L O M Q, .j44 K S L M M Q, .j44 K S L M Q R
]
private def sp58 : List (OrigSpec) := [
  .j44 K S L O M Q, .j44 K S L O Q R, .j44 K S L Q Q R, .j44 K S M O Q R, .j35 K S L M Q R, .j35 K S O M Q R, .j44 K T L M M O, .j44 K T O R M Q,
  .j44 K T Q R M O, .j35 K T L Q R S, .j35 L S O M Q R, .j35 L S O O Q R, .j35 L S R M Q R, .j35 L T S M Q R, .j35 M S O O Q R, .j44 M T O S Q R,
  .j35 M T O Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))) (.node (.node (.node (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35)))) (.node (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39))) (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))))) (.node (.node (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50)))) (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P K Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B F S,k F R D,k J G J,k A A L,k F R I,k J G S,k J G B,k B F R,k F L A,k J E R,k F R L,k F Q K,k D B G,k D L Q,k D S D,k F E O,k F F D,k D R L,k B Q K,k F J F,k E J Q,k D E K]), ([P K M O,P G I M,P A B D,P M O T,P F I M,P F J K,P F K M,P I K O,P I K M],[k A A D,k I R K,k B G Q,k F M M,k F G O,k F L O,k D D F,k D J G,k E I B]),
  ([N F G I,P F G T,P M O T,N E F I,P A J K,P F I M,N L M Q,P D E F,P G M T,P G L T,P A B D,N G M Q],[k A A B,k A A D,k A A E,k A A G,k A A R,k A R O,k D J G,k D M G,k E G J,k A R M,k E I B,k F D F,k F D G,k D D E,k E A L,k E A Q,k F G O,k F I R,k J D L,k G A A,k D O L,k E O K,k G S L]), ([P F G I,P G L T,P A J K,N F M Q,N L M Q,P A B D,P M O T,N E G I,P G I M,P F I L],[k A A D,k A A E,k A A G,k A A R,k F L O,k A R S,k B T J,k E G K,k E G J,k J D L,k B O Q,k F M E,k D Q R,k D L I,k D R G,k I M F,k I M R,k E J I,k F I D,k D D S,k F T R,k G S D,k E O B]),
  ([P I L T,P D E F,P M O T,P A J K,P A B D,N L M Q,N G M Q,N F M Q,P F I L,N I M Q,P G I L,P D E G],[k A A D,k A A E,k A A G,k A A I,k A A R,k A T L,k F D L,k B D O,k F E E,k E G K,k B J F,k E G J,k A T K,k D O I,k B D M,k D Q O,k B O Q,k B M L,k J I D,k B F M,k A R O,k D M G,k J I B,k A R M,k F D F,k F D G,k I R J,k I R L,k B T B,k E A L,k E A O,k J D L,k D K L,k D Q B,k F I R,k D O L,k E I R,k F T T,k D D E,k E O K,k G S L]), ([N F G L,N F G I,N L M Q,N G M Q,P M O T,P A B D,P A J K,P F I M,P D E F,N I Q R,N L O Q],[k A A A,k A A B,k A A E,k A A I,k A A R,k E A L,k E A M,k I J T,k E B E,k E G J,k B F F,k E S D,k F I R,k J A J,k J A K,k G A A,k G K E,k E O K,k D O L,k J I B,k G S L,k I R L,k D D E,k D K L,k G A T]),
  ([N D L M,P D F I,N I Q R,N L M Q,P D E F,P F I M],[k I A D,k G M F,k D O L]), ([N F G I,P F I M,P M O T,N I Q R,N L M Q,N E F J,P A B D,N G M Q,P A J K,N L O Q,N E L M],[k A A D,k A A K,k A A R,k D T T,k A R O,k D J G,k D M G,k D A T,k D S T,k I I D,k A R M,k J I F,k D F K,k A O E,k E G S,k A O D,k D D E,k J I G,k E K A,k E O S,k G F R,k G A G,k B R I]),
  ([P D F I,N E F G,P G I L,N I Q R,N E G J,P F G I,N L M Q,P G J K,P J K M,P M O T,P D E F,P F I M,P D I L],[k A A E,k A A R,k J I G,k A K E,k E G J,k E O S,k F A D,k F I D,k D Q B,k I K L,k I M F,k D F A,k D Q R,k G A F,k G G B,k B R K]), ([P E G I,N D F G,P G J K,P J K M,P G I M,P M O T,N I Q R,P D E G,P G I L,N E L M,N L M Q],[k A A R,k G M J,k G J S,k D S T,k E O S,k F I D,k A D D,k I K L,k B S I]),
  ([N I M O,N I Q R,P M O T,P A J K,P A B D,N L M Q,N F M Q,P G J K,P J K M,N E L M,N E G J,N E F J,N G M Q,N L O Q],[k A A D,k A A I,k A A K,k A A R,k D T A,k D L Q,k E B E,k E E B,k D A T,k D B D,k D S T,k E B K,k E E G,k B O Q,k J I I,k A R S,k F B S,k F M E,k J I J,k D L I,k D R G,k A J K,k J I K,k B T J,k D Q R,k I M F,k I M R,k E R M,k F I D,k G A Q,k F T R,k D D S,k E O B,k G S D]), ([N D F I,P D E G,N L M Q,P A B D,P M O T,P I J Q,N I M Q,P I M O,N I Q R,N E F J,N G M Q,P A J K,N L O Q,N E L M],[k A A I,k D K A,k B I L,k E E B,k I R O,k J I I,k F L O,k D Q O,k G J S,k E I R,k F I D,k D D E,k I M I]),
  ([P E G I,P E F I,P L O T,P A B D,P D F G,N L O Q,N F G J,P D E F,N I Q R,N I M Q,N E I M,N I M R,P D E G,P I M O],[k A A I,k I G M,k I J B,k E B E,k E E B,k D T T,k B E A,k F B S,k D F A,k D M R,k G F S,k I A O,k E K E]), ([N B D I,P A B D,P R S T,N D I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J G T,k D E J,k D E K,k A A L,k B Q F,k F O I,k F Q F,k F R G,k F R K,k J G S,k E G J,k B G E,k F R L,k F R M,k B Q E,k D E M,k B M O,k F R A,k E B E,k E E B,k J B B,k F J L,k B M M,k D A Q,k D J D,k E B Q,k E E M,k G F K,k G F F,k G F G,k F F G,k D I A,k D I L,k I I F,k I I B,k I I E,k D B G,k D A T,k D B D,k J I E,k J E T,k J F D,k E F Q,k J I L,k E O R,k F F A,k J I M,k A B T,k F G O,k D O I,k I K I,k G K E,k B S I,k F I R,k J I O,k E A L,k A M R,k D Q O,k F D F,k J A E]),
  ([P A B D,N D I K,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J G T,k J I Q,k A A L,k B Q F,k F O I,k F Q F,k F R G,k F R I,k F R K,k J G S,k E G J,k D L M,k A B F,k A E L,k F R L,k F R M,k B Q E,k D L K,k B M O,k B G E,k A B E,k A B L,k D A K,k D L Q,k E B E,k J B B,k B M M,k A D I,k A D Q,k E J Q,k G A R,k G B A,k D A Q,k E B Q,k E E M,k E O S,k E R G,k J E T,k J F B,k J F D,k E R M,k E S D,k E F Q,k E A L,k I E O,k I E Q,k I K L,k D A T,k D B D,k J I L,k G T Q,k E J R,k E R F,k J I M,k E I E,k F G O,k I B F,k D B T,k D O I,k A T T,k J I O,k B T I,k A M R,k D Q O,k E Q K,k J A E]), ([N D I K,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J G T,k J I R,k A A L,k F R I,k F R K,k J G S,k E G J,k D L M,k B Q G,k B Q K,k B R D,k F R L,k F R M,k D L K,k B G E,k D I S,k E B E,k J B B,k F R A,k A F Q,k D S G,k E B Q,k F A D,k G K B,k F D O,k G M O,k F I D,k D O S,k E F Q,k I M J,k I A E,k J E T,k G J K,k B Q R,k E T A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N A B D,P D F I,N K Q R,N L M Q,P D I K,N J Q R,P M O T,P F J K,P A J K],[k A A B,k A A E,k A A K,k A A R,k F T O,k E F I,k B Q G,k E G J,k F D O,k F A D,k D O S,k I A M,k I A E,k E B B,k B Q R,k E S S]), ([N E G I,P D E F,P A B D,N F L M,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k J G T,k D J E,k D Q M,k A A L,k F O I,k F Q F,k F R G,k F R K,k J G S,k E D J,k F R L,k F R M,k D Q O,k D K L,k E B E,k J B B,k A I I,k D A Q,k E B Q,k F F G,k J I E,k F D O,k J F D,k D Q R,k I M F,k J I I,k D O I,k E B J,k G K E,k F I M,k J A E,k D D S,k E J I]),
  ([P I M O,P E G I,P M O T,P D I K,N L M Q,N L O Q,N K Q R,N K M Q,P D E F,N I M Q,P D F I],[k A A A,k A A E,k A A I,k F K O,k B J I,k F G O,k E F I,k B I L,k E B E,k E E B,k J B B,k D T R,k D O I,k E E M,k F B S,k F D I,k E A S,k E B B,k F J F,k I A M,k E F Q,k E O S,k I K I,k G A L,k B S T]), ([P D E F,P D F I,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k A A R,k A G T,k J G T,k J I S,k B F S,k A A L,k F R G,k F R I,k F R K,k J G S,k E G J,k A I M,k A K A,k B F R,k F R L,k F R M,k D M A,k A L L,k E E B,k J B B,k A I T,k A K L,k B K K,k D A Q,k E B Q,k E E M,k F F G,k F I D,k B K J,k J I T,k J J A,k A I K,k I I D,k J J B,k A L B,k E B J,k E E F,k J D L,k D I J,k D T T,k J I G,k F B S,k E K A,k G G L,k G G M,k B D D,k D I L,k F I O,k I I E,k E F Q,k J I J]),
  ([P D F I,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J G T,k J I S,k J J D,k B F S,k A A L,k B Q F,k F R G,k F R I,k F R K,k J G S,k E G J,k B Q G,k D A R,k D A T,k B F R,k F R L,k F R M,k B Q E,k E F B,k E J M,k J B B,k D E M,k B K K,k D J D,k E B Q,k E E M,k F J L,k B K J,k G F K,k I D L,k F K D,k F F G,k A I L,k I E O,k I I B,k E F Q,k D A B,k F J F,k A D R,k G A M,k B I B,k E D Q,k E O S,k B I G,k E R I,k D T T,k I A I,k D D S,k E J D,k E J I,k D L F,k J A G]), ([P F L M,N F M Q,P D I K,P M O T,N K Q R,P A J K,P D E I],[k A A A,k A A B,k A A E,k A A R,k B F S,k E G J,k B F R,k B B F,k F I D,k B B E,k F T S,k G K A,k E O B,k D R O,k G S I]),
  ([P A B D,N K M Q,P K M O,P M O T,P B D F,P F K L,P D F L],[k E I K,k E I R,k D K I,k I R R]), ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J G T,k J I S,k J J E,k B F S,k A A L,k F O I,k F R I,k F R K,k J G S,k E G J,k B F R,k F R L,k F R M,k E D E,k E F B,k J B B,k B K K,k D A Q,k D J D,k B K J,k G F K,k E D O,k F F G,k I I F,k D B G,k J J F,k D A E,k D K L,k I M I,k B S K,k D D E,k A D B,k E O S,k G T S,k I A M,k B I J,k D R O,k E D T,k B I G,k G K F,k G M M,k B T L,k D K D,k F I R,k E F J,k G A E,k E A L,k J J G,k E M B,k B Q I,k G J A,k F E B,k B R T,k D Q R,k I M F,k D G A,k E L D,k E L G,k E A I,k J A G]),
  ([N L M Q,P G I M,P D E F,P M O T,P I J R,N J Q R,N G L M,P D E J,N D L M],[k A A D,k A A R,k J J I,k E A L,k G T T,k A R D,k D S M,k J D I,k F L O,k J A E,k D M G,k F D F]), ([N F G I,N D F J,P K M O,P D I K,P I J R,N A B D,P F I M,N G L O,N K M R,P G L T,P B D F],[k A A D,k A A G,k A A K,k A A M,k A A R,k J J I,k A R O,k D J G,k B Q K,k A A L,k A J L,k E S R,k A L A,k E A M,k I K Q,k B R B,k F B R,k J D I,k A F O,k D S M,k G I O,k I B G]),
  ([P B D F,P Q R T,P M O T,P K M O,P G I Q,P D I K,N A B D,N G L O,N K M R,P G L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k J J I,k F J F,k B L K,k F Q K,k B F S,k B B R,k J G F,k B Q I,k B Q K,k B Q A,k E A T,k E D R,k J B G,k B O O,k D S E,k E B M,k B F R,k J B F,k B O B,k B D S,k G K B,k E T B,k E S S,k F E B,k E T F,k D K A,k D Q G,k I R F,k J J K,k F L O,k I M R,k J D I,k E T G,k D S M,k G S B,k A R D]), ([N K Q R,P G L T,P K M O,P M O T,P D I K,N G L O,N A B D],[k A A A,k A A B,k A A K,k A A Q,k J G I,k F J F,k B F S,k B Q G,k B Q I,k B L O,k B F R,k B I E,k B L Q,k E A T,k E D R,k B I G,k F D I,k F E B,k D O L,k D Q R,k J J L,k B Q Q,k B Q S,k F G J,k G T M,k F I B,k B T B,k F A B,k D O T,k F T D]),
  ([N B D F,P K M O,N A B D,P M O T,N E F I,P F J Q],[k A A A,k A A B,k A A E,k A A G,k A A Q,k A A R,k B Q Q,k B Q R,k B Q S,k J G F,k B Q A,k F G J,k F I B,k B O B,k B T B,k F Q J,k J G D,k D O T,k G T O,k F T D,k F A B]), ([P I M O,P G L T,P D E F,P F I M,N G L O,P G I M,P M O T],[k A A D,k I K Q,k F L O,k F D F,k D M G]),
  ([P G L T,P K M O,P M O T,N G L O,P D I K,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k J J I,k B L M,k F J F,k J J M,k F Q K,k B F S,k J G F,k A A S,k B Q G,k B Q I,k B Q J,k B Q K,k B Q A,k F J I,k B F R,k F E L,k B L S,k B O B,k B R M,k F J E,k J G D,k B G T,k D R L,k E A S,k E B L,k E D Q,k F B E,k G K A,k F D I,k F D O,k F E B,k D O I,k D Q F,k D Q G,k D Q O,k J D M,k J J Q,k D O S,k J D I,k J J O,k D S M,k E T F,k A R D,k I R E,k G T L,k G R S,k F A B,k A E T]), ([P K M O,P D I K,N A B D,P M O T,N D L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k J J I,k B L M,k F J F,k B F S,k J G F,k A A S,k B Q G,k B Q I,k B Q J,k B Q K,k B Q A,k B Q D,k D M D,k B F R,k F E L,k B L S,k B O B,k B R M,k F J E,k J G D,k B I A,k D R L,k E D Q,k B G T,k F B E,k G G R,k F E B,k F B L,k B T J,k D Q F,k D Q G,k D Q O,k J D M,k J J J,k J G K,k F B M,k J J R,k J A E,k J A G,k J D I,k D R D,k D S M,k F T E,k A R D,k F A B,k G T L])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D I K,N D L M,N A B D,P M O T],[k A A A,k A A G,k A A K,k A A M,k A A R,k J J S,k B Q K,k A A L,k D M B,k E F R,k J G B,k J G Q,k A L M,k G M O,k G O A,k D S G,k B R B,k J B D,k F A A]), ([N G J K,P G K Q,N I M Q,P I M O,P M O T,N A I J,P A D F,P A D G,N F I J,N J K R],[k B E J,k D L D,k E A B,k B E I,k F S O,k F T A,k E R L,k D J J,k I M A]),
  ([N K M O,P A J K,P M O T,P D E F,P D E K,P B D I,P D E J,N D L M,P D E G],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k J J I,k A A L,k B Q A,k D M D,k D S R,k E D G,k E F E,k E F R,k J G B,k J G Q,k B I M,k B M O,k G M I,k G M L,k G M O,k G L I,k B O B,k D Q A,k D R F,k D S G,k E T T,k J B A,k J B B,k J B D,k J E D,k E S M,k F O F,k F Q E,k F A A,k G B T,k I K M,k G T B,k G T F,k G T I,k G T J,k A R I,k A D J,k D S S,k A D A,k A D F,k J D Q,k J K A,k I S K,k E O F,k J A E,k G J E,k J J Q,k D O O,k I M B]), ([P A J K,N A B D,P M O T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k F T O,k A A S,k B Q G,k B Q I,k B Q K,k B Q L,k B Q A,k E G J,k B M O,k F A D,k B O B,k J J T,k E S K,k B R D,k D L L,k J G D,k J K B,k D L K,k B G Q,k E S L,k B F T,k F M M,k F O J,k J E T,k F A A,k D S D,k E B L,k E E J,k F Q S,k G J K,k G J O,k G K K,k F D O,k B E D,k F E I,k F G O,k F I M,k E T T,k B R I,k D O Q,k B E B,k B R K,k J E D,k D O I,k D Q O,k G S T,k G T A,k F A Q,k F B A,k I K A,k I L D,k I O Q,k I S G,k J F K,k B T I,k E A I,k A R D,k E Q G,k D S M,k D M K,k I T E]),
  ([N F J K,N I L S,P G K Q,P M O T,N A I J,N F I J,N J K R,P B D G,P J K Q,P I J M,N D F K,P A E F,N B I J,P D E F,P B D F],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k B A G,k D O O,k J B B,k B F A,k A A L,k J E D,k B A F,k G J E,k F B R,k J E E,k J G Q,k B S L,k G I J,k G I K,k J B D,k I S L,k B E J,k J K A,k B E I,k B S O]), ([N A B D,P M O T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k J K D,k B Q G,k B Q I,k B Q L,k A A L,k B Q A,k B Q D,k E G J,k A E A,k D A O,k J G Q,k B I M,k B M O,k A E B,k F Q O,k B O B,k J G E,k D A J,k D A L,k B F T,k F Q K,k D S Q,k E D F,k E F D,k J G B,k G L I,k D A Q,k J B A,k J B D,k E S M,k F B Q,k F J R,k F O F,k F Q D,k G I G,k G M I,k G M L,k G O A,k I K M,k G L B,k D Q A,k D R F,k B R B,k E T T,k F A A,k J E D,k G T B,k G T F,k G T I,k A R I,k B T R,k B Q S,k B R A,k D S S,k A D L,k A D O,k E T Q,k J D Q,k J A D,k J K E,k I L Q,k I M B,k G B S,k E R L,k D M G,k F S Q,k F L O,k D Q T,k I S K]),
  ([P J K M,N D F I,P F L T,P M O T,P E G I,P G J K,N E F M],[k A A A,k A A E,k A A I,k A A K,k A A R,k J K F,k I E I,k I E J,k E G J,k D B D,k D B G,k B I M,k A I K,k I S D,k A J G,k G J S,k E I R,k F I D,k D B T,k I K L]), ([N D F L,P K M O,N K M Q,P E G I,P G J K,P D E L],[k A A B,k A A I,k A A K,k A I J,k B E D,k I D I,k B E B,k D B D,k G J S,k G J T,k I S G,k D R D]),
  ([P F I M,P B G I,P M O T,P I J M,P E G I,P G J K,P D E F,P I M O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J K F,k A T O,k F G O,k I R O,k J E L,k A A L,k B Q D,k A T M,k F M T,k B O K,k F E A,k F O S,k J K G,k J G D,k E F Q,k D J A,k G F K,k J K I,k E I R,k D D E,k D D F,k F M L,k F M M,k J F K,k E D Q,k E D O,k G E R,k I M E,k F I B]), ([N J K M,P D F L,P F G I,P G J K,P M O T,P D E F,P E F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k A A R,k J K F,k A I E,k B E D,k B F S,k B Q A,k E F R,k B E B,k B F R,k B L M,k J G F,k F D I,k B L L,k B O B,k E B A,k F O S,k F E R,k J G D,k D R L,k E B L,k F J F,k J E T,k B A D,k F D L,k B A B,k I K A,k I L E,k J J G,k D O T,k D B T,k G K J,k F G B,k E J Q,k I S G,k G F D,k E A I,k D F A,k F D B]),
  ([P J K M,P E F I,P M O T,P D F I,N G M Q,N J K Q,P D E F,P F G I,P G J K,N F L M],[k A A G,k A A I,k A A R,k J J I,k J K F,k B E F,k F O T,k I K L,k E D J,k B E E,k J G B,k B I M,k B K K,k E B Q,k I S D,k E G E,k I K G,k F B S,k E I E,k B S T,k D M O,k D B T,k G A L,k F G I,k E O S,k I T O,k G M S,k D M M]), ([N I M Q,P D E F,P M O T,P G J K,P I M O,N G I M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k B J I,k B D S,k D I I,k D Q O,k D T R,k I S K,k B I K,k J E L,k B Q D,k B D R,k B O K,k F O S,k J G D,k B K A,k E D L,k J K J,k A T D,k D K A,k D O I,k J K L,k D J A,k E F Q,k J K K,k G F K,k J K I]),
  ([N D F L,P K M O,N G I K,P I L S,P L S T,N F L O,P A B D,P G J K,P D E L],[k A A B,k A A E,k A A G,k A A I,k A A Q,k A A R,k G O G,k F O S,k E G J,k J G D,k B I M,k D E S,k J K I,k F T K,k D Q L,k E S A]), ([N J K M,P I L S,P D E F,N G I K,P G J K,P M O T,N F I J,N F L O,P D E L],[k A A B,k A A E,k A A G,k A A I,k A A Q,k A A R,k J K F,k B J E,k B Q D,k E F R,k E G J,k B O L,k B I M,k B O K,k F O S,k J K O,k J G D,k E B L,k B A D,k B A B,k J J G,k D D E,k F G M,k D O G,k I L E,k J K K,k D O T,k D T M,k G J M,k F I L]),
  ([P D E F,N G I M,P G J K,P M O T,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J K F,k J K M,k B F S,k B I K,k J E L,k A A L,k B Q D,k F L E,k F O A,k J E D,k B F R,k F R F,k B O K,k A Q S,k D B J,k F O S,k D B O,k F E T,k J G D,k A Q L,k D R S,k D R L,k F O G,k F Q E,k A S T,k B D E,k B F T,k A S L,k F Q S,k J K Q,k I E G,k I S D,k D B K,k B D L,k E S A,k F I L,k B D K,k F S R,k B S M,k G K T,k D E R,k E O J,k D S I,k G O J]), ([P J K M,P E F J,P M O T,P G J K,N G I M,P E F K],[k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k F O T,k B Q D,k E E G,k E G J,k E D G,k J G B,k B I K,k J E L,k I D R,k I S D,k B O K,k F K M,k J E D,k D I I,k I S K,k G F I,k E B Q,k F F G,k I E O])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P F G I,P G I L,P M O T,P E F G,P D F G,P K M O],[k A A A,k A A B,k A A G,k A A Q,k F K A,k F K B,k B F S,k J D O,k J E T,k B F R,k J G D,k F F R,k E D Q]), ([P I M Q,P E I L,P L S T],[k A A G,k A A K,k A A Q,k F L E,k J E D,k D B J,k F E T]),
  ([N G I M,P G J K,P M O T,P I M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J K F,k J K R,k B F S,k J E L,k A A L,k B Q D,k A E I,k D A R,k D A T,k D B A,k B F R,k F R F,k B O K,k F K D,k J K S,k F O S,k D B T,k E F Q,k J G D,k B K B,k D J A,k E B L,k B K A,k G F K,k I D M,k E A E,k A I Q,k J L A,k D T R,k F F R,k J K T,k E D Q,k I S F,k F J F,k F L B,k J E T,k J F K,k D B I,k E J Q,k F F A,k G F F,k I G K,k D I A]), ([N J K M,N D G L,P M O T,P G I M,P I K O,P I K M,N D G I,N E G L],[k A A B,k A A G,k A A I,k A A K,k A A Q,k A A R,k J K F,k F O R,k F R B,k E F R,k E B L,k F O J,k J E T,k I D L,k D A T,k G J M,k D O T,k I L E,k J I A,k F D L,k D O I]),
  ([P F I M,P D F G,N F I J,P I M O,P M O T],[k F G O,k I R J,k J K F,k D D E,k E I B]), ([P D E F,N D G L,N B D F,P J K M,N J M Q,P E F I,N D G I],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A R,k G K E,k D K S,k G J E,k A A L,k E G J,k E B E,k F Q T,k B I M,k F Q E,k D O R,k I K G,k G O I,k D D G]),
  ([P G I M,P I M O,P M O T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k E S B,k F I M,k F K O,k F L O,k J A E,k J K F,k B F S,k B B M,k B I K,k J E L,k A A L,k F O R,k B Q D,k D D S,k A O T,k A R O,k D J G,k B F R,k F Q A,k F O Q,k B O K,k E J I,k A O S,k A R M,k F Q J,k D B G,k J L E,k J G D,k F F A,k G K F,k D K A,k D O I,k A Q S,k D R L,k D R M,k F S I,k D B O,k A I L,k J L D,k F Q K,k J L F,k E D F,k J G B,k D A T,k D B A,k I D L,k I D T,k E B Q,k F Q D,k J B A]), ([N D E F,P I M O,P M O T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k J K F,k J L G,k B I K,k J E L,k D A R,k D B A,k A A L,k B Q D,k J L B,k F R F,k B O K,k F Q J,k J G D,k E E J,k F Q K,k E D F,k E F D,k J G B,k I E E,k E E M,k J L A,k J B A,k E S M,k F J R,k F L G,k G B T,k G O A,k I E M,k I E R,k E A K,k D B G,k F E T,k F F A,k I G L,k B B B,k D A D,k E D I,k A D S,k J D Q,k B E J,k D L D,k E A B,k B E I,k F S T,k F S K,k D E D,k E O R,k G T I]),
  ([P E F J,N B D F,N G M Q,P D E F,P F G I,N D I J,P G K M,P E F I,P I J M,P M O T,N D L M],[k A A G,k A A I,k A A Q,k A A R,k J K F,k G M G,k F Q S,k D M D,k E B T,k B I M,k J E S,k F D L,k I K F,k D D A,k F G B,k I S F,k E A E,k G J F,k D F B,k D M O,k G E E,k G L J,k E J Q]), ([N B D F,N I M Q,P I M O,P M O T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A Q,k A A R,k J J I,k B J I,k J K F,k J L G,k J L I,k B I K,k J E L,k B Q D,k B D S,k D T R,k J L B,k B O K,k B D R,k B B K,k F Q J,k J G D,k E D Q,k E E J,k B F T,k F Q K,k F Q S,k E F D,k J G B,k E E M,k J B A,k E S M,k F J R,k F O F,k G O A,k I K M,k D D E,k F G O,k D O I,k I M B,k J L J,k D D G,k D F F,k D O O,k D O Q,k F G T,k G B R,k E E Q,k J F J,k J F K,k E F F,k D O S,k B F B,k G T E,k I M A,k E J R,k B S J,k G E D,k G M R,k D M I]),
  ([N F I L,P F G J,P F J M],[k A A E,k A A I,k A A R,k I L D,k E G J,k E E R,k B I M,k I K E]), ([N I M Q,P I M O,P M O T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B J I,k J K F,k J L G,k J L K,k B I K,k J E L,k A A L,k B Q D,k D T R,k J L B,k B O K,k E G R,k B B K,k F Q J,k D J I,k J G D,k E D Q,k E E J,k B F T,k F Q K,k F Q S,k J G B,k E E M,k J B A,k J B B,k E S M,k F L G,k F O F,k F O G,k G B T,k I E R,k I K M,k F S S,k D B G,k D K F,k F F A,k J L L,k I G Q,k E I E,k D B K,k D K A,k E R L,k I R O,k F S L,k E I R,k D E R,k G K O,k G O F,k D S I]),
  ([P F I L,N F L O,N J M Q,P A B D,N F I J,N F I M,P D E J,P I L S,P L S T],[k A A R,k A T J,k E R K,k F G M,k A T I,k F S L,k B S K,k G K L,k D E R,k E O A,k D S J,k G O F]), ([P B D F,P D E J,P M O T,P I L S,N J M Q,P D F I,P B F I,N A I J],[k A A E,k A A G,k A A I,k A A M,k A A R,k J K F,k A E R,k E S T,k A A L,k E G J,k F S S,k E J O,k J G Q,k B I M,k D K F,k G L G,k I L D,k D S I]),
  ([N J M O,N G J K,P I L S,P L S T,N F I L,P D E F,N D L M,N G I M,P D E J],[k A A I,k A A M,k A A R,k E E L,k D M D,k D S J,k E B T,k I L B,k B I M,k G K T,k G M G,k J L L,k G L G,k F I L,k B T E,k D M I,k E O Q,k D T M,k F S F]), ([P I M O,P M O T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B J L,k J K F,k J L G,k J L I,k J L M,k B I K,k J E L,k A A L,k B Q A,k B Q D,k J L B,k E S I,k F J K,k F O A,k J E D,k F R F,k B J Q,k B O K,k B B K,k E E L,k A L Q,k F Q J,k J L A,k J G D,k D R S,k I F D,k E D Q,k E E J,k F O G,k D B K,k B F T,k F Q K,k G B J,k G M D,k I K J,k F Q S,k E F D,k J L O,k I E F,k D G O,k D J S,k D O G,k J L R,k D B E,k J L Q,k I L D,k D O Q,k G J E,k F I L,k D Q L,k D T M,k F E G,k J L J,k I T R])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N G J K,P M O T],[k A A A,k A A G,k A A M,k A A R,k J L S,k B B L,k A A L,k E D S,k J G Q,k B G Q,k J B D,k J G B,k E E M]), ([P D F I,P F G J,P M O T,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k J L S,k J L T,k F G J,k A R O,k A A J,k A A L,k E G J,k E E G,k F M A,k I K A,k B O S,k J G Q,k B B M,k J G D,k A K G,k J B Q,k F M B,k F I D,k E G E,k J F K,k I K L,k J D K,k E F Q,k J K K,k D O B,k D O F,k J D I,k A K D,k E F A,k F I B,k B E R,k I M D]),
  ([N J K M,N E F K,N B D F,P F I J,P M O T,P D E K,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k J L S,k F M K,k E F R,k J D L,k J G D,k B G Q,k F F F,k F M D,k D O T,k E D S,k D R D,k F I B,k G E O,k G E R,k D F K,k D I J,k I G S]), ([P F G J,P D E J,P M O T,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k J L S,k J L T,k A A J,k A A L,k E G J,k E E G,k A S D,k F K D,k F M A,k B O S,k J G Q,k B B M,k D A R,k J G D,k J B Q,k J B D,k F M B,k J M A,k E G E,k J F K,k A E S,k D D E,k J D K,k E D O,k D E L,k I M E,k I O A,k A L I,k F E A,k A I R,k A O Q,k J M B,k F J O,k I K L,k J G B,k F I D,k D J D,k G F M]),
  ([P J K M,N F M Q,P M O T,P D E J],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A Q,k A A R,k J K F,k J L S,k J L T,k B G D,k F Q K,k B F S,k A A L,k E G J,k D L S,k J D L,k J G B,k J G Q,k F Q R,k A L K,k J B D,k A M G,k D A Q,k D S G,k E B Q,k A I S,k G L T,k G M O,k F F G,k F J B,k A M J,k F J R,k I E O,k I E Q,k F J S,k J I L]), ([P D E J,N B D F,P M O T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k J J I,k J K F,k J L S,k J L T,k J M D,k B F S,k A A L,k B J K,k D L S,k D S A,k E E G,k B E D,k A R M,k D B T,k B F R,k J G Q,k J E F,k B B O,k B E B,k D D E,k J G D,k A L K,k A Q K,k A K I,k F F E,k F I I,k J F K,k J M E,k A M F,k A R B,k E F Q,k A I R,k G K G,k B G Q,k F F F,k D L L,k E B A,k E D S,k A K A,k F F R,k F I B,k D M G,k D T G,k D O T,k J D I,k E D D,k B A Q,k I G R,k A I F,k F D B,k F D I,k E A I,k D F D,k F I O,k J A G,k G E T,k E J I]),
  ([P D E F,P E F G,P E F K,P K M O,P M O T,N F I J,P D G L],[k A A A,k A A B,k A A G,k A A M,k A A Q,k A A R,k J K F,k J L S,k J L T,k B F S,k B G Q,k B J K,k B E D,k B F R,k E B A,k J E F,k B E B,k F D I,k J G D,k F D B,k D F D,k E A I,k F I O,k J A G,k G E T,k E J I]), ([N F G I,P E F K,P K M O,P M O T,P E J K,N F I J,P D G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k J L S,k D G A,k D M G,k D T F,k D T G,k B G Q,k B J K,k J M G,k J D I,k D L L,k J E F,k J E G,k D A T,k E D D,k J G D,k B A Q,k I G R,k F F F,k A I M,k G E M,k D B G,k E A I,k A O S,k F K Q,k A Q E]),
  ([P D F I,N E L M,P M O T,P K M O,P E J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k J L S,k B F S,k F G J,k B G Q,k B J K,k B F R,k D L L,k E B A,k E D S,k J E F,k A K A,k E M O,k G K I,k J G D,k F I B,k D O T,k J M I,k F F R,k F J T,k B S I,k D A R,k J M A]), ([N J K M,N B D F,P M O T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k J L S,k J M F,k B F S,k A A L,k B Q D,k E F R,k E G J,k B J K,k J D G,k D B K,k B F R,k B G Q,k J E F,k J F L,k D I R,k E B A,k E D S,k J G D,k E D M,k G F J,k G F L,k A S K,k B G J,k F F G,k F I D,k J F K,k J M J,k E D O,k D D E,k A R M,k F K E,k I M E,k I M I,k A S B,k D A S,k F I B,k F K I,k I R R,k J G K,k F M D,k G E R,k J M B,k F I G,k D I M,k B S B,k D B L,k F T F,k I E T,k E M I]),
  ([N E F G,P D F G,P J K M,P D F I,P M O T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k A G R,k J L S,k J L T,k D M G,k D A R,k E G J,k D L S,k E B K,k E E G,k J D L,k F E I,k B I M,k G M Q,k A L R,k B D I,k F J R,k J I J]), ([N D L M,P I K M,N I K R,P D F I,P F I M,P D E F],[k G M T,k G M F,k D O F]),
  ([N B D F,P M O T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k J K F,k J L S,k J L T,k J M K,k A A J,k A A L,k E G J,k E B K,k E E G,k J D L,k B G D,k F O T,k B O S,k J G Q,k B I M,k B G A,k J G B,k J B Q,k J B D,k B D I,k E G E,k D A Q,k D J D,k E B Q,k J D K,k G F K,k G F M,k F F G,k F I D,k I E O,k I K L,k I K M,k D A T,k D B T,k D D E,k J M L,k J M M,k F B S,k A M J,k F J R,k F J S,k J I I,k F J B,k G L S,k G M A,k D O F]), ([P D L M,P D E I,P M O T,N K Q R,P D E G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k J J I,k J K F,k J L S,k J M O,k B F S,k A A J,k F J R,k E G J,k D S A,k E E G,k B F R,k B O S,k B I M,k E K A,k J B Q,k A Q T,k B D I,k A F A,k A F B,k E G E,k D I D,k G J S,k G K A,k J D K,k I R L,k D R O,k D Q K,k E I B,k I S M,k G J Q,k F M E]),
  ([N L M Q,P G I K,P M O T,P I K Q,N D L M],[k A A A,k A A K,k A A R,k J J I,k J K F,k J L S,k I S M,k I A M,k A A J,k D M D,k D L S,k B O S,k E S D,k A L O,k J B Q,k G B A,k E G E,k D E L,k J D K]), ([P J K M,P M O T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k J K F,k J L S,k J L T,k J M O,k B G D,k F Q K,k A A J,k A A L,k E G J,k E B K,k E E G,k B G A,k J G B,k B O S,k J G Q,k E I F,k J B Q,k J B D,k E G E,k D J D,k J D K,k G F K,k D J R,k F F G,k I E Q,k I E R,k D B D,k D B G,k J M Q,k G M J,k G M M,k D Q K,k D R O,k J M R,k F O F,k F Q D,k I K K,k I K B,k D J G,k E G S])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P M O T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J K F,k J L S,k J M O,k J M S,k B F S,k E G J,k B J K,k E B K,k E F R,k B F R,k B I M,k J E F,k B G Q,k A T E,k J G D,k D I R,k D R M,k A S R,k G F J,k J J G,k A I J,k G K A,k I D J,k D B G]), ([N D E I,N I K R,P A B D,P L O S,P B D F,P D E L,N E L Q,P F M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k A B B,k A E F,k A E I,k D B G,k G E A,k A B J,k F K T,k I D J,k I I L,k D J R,k J G D,k A I J,k E Q Q,k A S K,k B K A,k A F B,k E I Q,k E Q M,k E D L,k E K D,k I R F,k A O G,k G Q K,k I L L,k I G B,k J F K,k E D O]),
  ([P F I J,P G I K,N E K M,N K M R,N D F M,N F L S,N B D I,P A B D,N I K O,N K M Q,P F K O,N F L T,P K M O,N F L O,P G J K,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k I L L,k B E D,k B F S,k A R M,k D R M,k I R F,k E G G,k J F K,k B E B,k B F R,k A S D,k I R S,k E D O,k I L K,k J B T,k G S G,k I I A,k D L F,k D E I,k D B G,k E J D,k I Q R,k G S A,k D D S,k E F A,k D F Q,k G S D,k I J E,k E K O,k D Q R,k B R K,k F A S]), ([P O S T,N E G I,P G K L,N K M Q,P K M O,N F L O,N D F M,N F M Q,P D E I,P E I K,P A B D,P B D F,N I K O,P F K M,P F K O,N F L T,P L O S],[k A A A,k A A B,k A A D,k A A G,k I R S,k B F S,k J B T,k B F R,k D Q R,k G K F,k G S D,k F J A,k D D S,k I K S,k E J D,k E G S,k D L F,k G J G,k I L K]),
  ([N E G I,P F I M,P A B D,P B D F,P D E I,N D L O,N F L O,P G K L,N K M Q,P K M O,N D F M,N F M Q,P E I K,P F K M,P F K O,N F L T,P L O S,N I M Q],[k A A A,k A A B,k A A D,k A A R,k G Q M,k D Q O,k B F S,k J O D,k B F R,k E F O,k G K F,k G R K,k I L I,k B S M,k D J G,k E O I,k E G S,k I K Q]), ([N D F I,N F L T,P A B D,P B D F,P D E I,N D L O,N F L O,N D F M,P L O S,N F L S,N J K M,N I K R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k J J I,k A B B,k A I A,k D J R,k B F S,k F E L,k D J T,k B Q F,k I R F,k D K R,k E F R,k A S K,k B F R,k B Q E,k G Q K,k I L M,k I R A,k A S R,k E L L,k J G D,k E I K,k B I A,k B K B,k D L K,k D R L,k E D Q,k E E J,k D K I,k D K J,k B G T,k B K A,k A I M,k E J M,k E M J,k G Q M,k B D B,k A S S,k I R D,k D R K,k G Q S,k B D A,k J O B,k J O E,k D G I,k D G J,k F E B,k J B F,k B S E,k I G A,k I J I,k E E T,k E F A,k J G R,k J B S,k I R S]),
  ([P D F I,N I K R,P B D F,P K M O,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k E I D,k E I E,k F S D,k F S I,k A A L,k E B A,k E B E,k E B I,k I L E,k E S O,k G D I,k G D Q,k D T L,k I S S,k E G R,k D J L,k I K T,k E F G,k B O K,k F Q J,k J G D,k D I Q,k D K I,k G D T,k F T L]), ([N G I K,N K M Q,P A B D,P K M O,P B D F,P G J K,P D E L,N I K R],[k E D Q,k D Q K,k J O G,k J K I,k D J R,k E I O,k I L M]),
  ([P I K M,P G I K,N G L M,P F I K,P K M O,P L O S],[k A A D,k I K B,k F L K,k I S J,k B T S,k E R J]), ([P D F L,P D E I,P L O S,P B D F,P A B D,N D F M,N J K M,N I K R],[k A A R,k A F B,k E T E,k E I Q,k E I R,k E F R,k E K D,k J O G,k J O F]),
  ([N F L O,P F I K,P I K O,N D F L,P D E M,P K M O],[k A A G,k A A Q,k A A R,k G O E,k G O D,k I L M,k D T D,k D L K,k F M R,k J G E]), ([P K M Q,P K R T,P F L O,P F I K,P I K O,P A B D,P B D F,P D E K],[k A A G,k A A I,k A A M,k A A Q,k B G M,k A A L,k J G D,k J F O,k F O G,k D S O,k I B K,k E J A,k I R T,k I S B,k B L T]),
  ([N I K R,P B D F,P L O S,P A B D,N G L M,P D E L,N J K M,N D F M,N E L Q],[k A A A,k A A B,k A A K,k A A M,k A A Q,k A A R,k B F S,k D K R,k E F R,k B F R,k J O A,k J O G,k J O K,k D J R,k G K A,k A Q Q,k D R M,k D R Q,k I J A,k A Q O,k D B R,k D B M,k J O L,k J O M,k D R L,k E E J,k J O J,k J O I]), ([P F I K,N E G I,P L O S,P F L O,N F L M,N D F L,P A B D,N G L M,P I K M,P K M O,P F K M],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k A S T,k I K B,k J O J,k J A R,k A A L,k F M O,k F O A,k D Q J,k F O G,k B K B,k D Q O,k F M S,k G K R,k E G D,k D D S,k J G R,k E R Q,k F M G,k G A Q,k D L J]),
  ([P O S T,N E G I,P L O S,N F L M,N G L M,P A B D,P B D F,P F L O],[k A A D,k A A G,k A A I,k A A M,k B O L,k E I O,k E R Q,k I R M,k A A L,k B O K,k E I B,k F O G,k D J K,k D R S,k F M G,k J L A,k D L J,k D Q O,k G A Q,k G K R,k D D S]), ([N K M Q,P F L O,P A B D,P B D F,P L O S,N F L M,N G L M,N E I K,P D E L,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J M T,k A B B,k E I O,k D R L,k B K B,k E E J,k E F S,k E F T,k F Q G,k A T F,k D B I,k A A J,k A A L,k E F R,k E L S,k B Q E,k B A R,k A T G,k G K M,k F O B,k F O G,k J K I,k E I L,k A G L,k D R S,k D Q Q,k J O R,k D K I,k J G R,k J O Q,k E G D,k D G L,k J B M,k J E B,k I Q J,k I B J,k E I A,k E J A,k D J G,k I S B,k F L R,k B O T,k J E Q,k D S B,k D Q O,k F L Q])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P F L O,P B D F,P A B D,P L O S,N F L M,N G L M,P D E L,N J K M,P I K R,P L R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A B B,k E I O,k B B J,k B F S,k F Q G,k A T F,k A E I,k A A J,k A A L,k E L S,k A I J,k B B I,k B F R,k B A R,k A T G,k F O G,k I D J,k E I T,k A G L,k D R S,k D S O,k E E B,k D B G,k G O O,k G K A,k D R M,k J O S,k F L F,k F O E,k F R B,k J F O,k J G D,k D B L,k D F L,k D G K,k E R O,k I Q J,k F M K,k J D O,k I B K,k F M Q,k G A S,k E I A,k D G G,k E J A,k D J G,k F Q S,k I S B,k F L J,k J G G,k D Q I,k E E S,k F A T,k I D O,k B R K]), ([P F I K,N E K O,P I K O,N F L O,N D F L,P K M O],[k A A K,k A A Q,k J O L,k A A J,k D B R,k F M Q,k I J J]),
  ([P K M Q,N F I K,P B D F,P A B D],[k A A A,k A A B,k A A G,k A A Q,k F Q L,k F R B,k J G D,k D J O,k E S G,k E I I,k F S S,k I Q L,k D K E]), ([N D F L,N F L O,P A B D,P B D F,P D E L,N J K M,N F L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k D K M,k D K O,k A I J,k D K K,k B F S,k A A L,k E F R,k I D J,k B I M,k B F R,k E S O,k F Q E,k F R J,k G O G,k I E T,k D B G,k D B L,k G K A,k G K M,k G O B,k D R M,k D R T,k A R G,k G O E,k J Q A,k J Q B,k A R F,k D E S,k D L K,k E E J,k D B R,k I S J,k J K I,k G O D,k F T K,k D Q L,k D T D,k G D R,k B O K,k D Q O,k E S A,k J E D]),
  ([P I L S,P F I L,N F L S],[k A T J,k A T I]), ([N F I K,N D L O,N F L O,P A B D,P B D F,N F L T,P L O S,P A G L,N F L S,N J K M,N E L O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k J Q B,k E B A,k A A L,k B Q F,k E F R,k B K B,k E A S,k E B L,k E E J,k B Q E,k B G Q,k B K A,k I F T,k B A D,k E I J,k D B I,k B A B,k D K F,k E I K,k I R B,k D K I,k B K D,k I L E,k E G E,k E I E,k J Q E,k A I B,k D J Q,k J E D,k J E E,k I D B,k J E B,k D K A,k D K B,k D B D,k E G D,k G J J,k J G R,k D R D,k E S E,k I R Q,k I L K,k I K Q,k E G S,k D J G,k D J J,k I L I,k I T I,k D Q O,k G Q L]),
  ([P B D F,P L O S,P A B D,N J K M,P D E L,N F L M,N G L M,P L R S,N E L Q,N A L M],[k A A G,k A A K,k A A M,k A A Q,k A A R,k G B K,k A E I,k A A L,k B Q F,k E F R,k J O O,k B Q E,k J O T,k J Q D,k A F B,k E I Q,k E I R,k G A T,k E K D,k I R F,k I R G,k G R T,k A O R,k D B S,k A J E,k J Q F,k I L M,k I Q S,k B I B,k B L R,k J B R]), ([P D L O,N D E G,P G I K,N B D F,P D E L,P L O S,N F L O,N I L S,P F I K,P G J K,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k E K D,k B F S,k D B D,k A A L,k G G M,k B F R,k F J S,k G G J,k G G L,k D I E,k I M O,k J D S,k B R T,k D D E,k D I L,k E M O,k I I I,k I M L,k E M M,k B S I,k F R Q,k F F R,k D G A]),
  ([P E L O,N D L O,P D E L],[k A J E,k A J F]), ([N F G I,P E G J,N K M Q,P K M O,N D L O,N I L S,P F G K],[k A A D,k A A G,k A A K,k A R O,k D G A,k D T F,k G E M,k J D S,k G Q S,k E A G,k I G T]),
  ([P G J Q,P E F L,P D E F,P E G J,N D L O,P L Q T,N E L O,P F G J,N G M Q],[k A A G,k A A M,k A A Q,k A A R,k I I I,k B E K,k A A L,k B O E,k I F O,k J G Q,k E G G,k I M S,k B O K,k G Q K,k F D T,k I G A,k I R F]), ([N O S T,N D L O,P I J M,N F L O,N B D F,P F I M],[k A A R,k E F O,k E G G,k G R F,k I L L,k D D E]),
  ([N F I J,P J R S,N D L O,P F I M,N E F I,N B D F],[k A A R,k D O B,k D D E,k J D I,k G R F]), ([P E G I,N I L S,N K M Q,N B D F,P I J M,N F L O,P L O S,P L Q T,P F I K,P K M O,P D E L,P G J K,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k J J I,k I L M,k B F S,k J E D,k D R L,k E D Q,k B F R,k A Q A,k F E B,k I D G,k D B D,k D B F,k J Q I,k F K S,k J Q J,k I F Q,k E A I,k J Q K,k F F R,k F J T,k D B T,k D D D,k D A R,k F D I,k J Q L,k D O I,k J Q M,k B O L,k B O K,k F D T,k I Q Q,k B E Q,k E F A,k J Q O,k I L L,k I Q R,k J F K,k D I F,k E D O,k G E R,k I M E,k G R I]),
  ([P F I J,N D L O,N B D F,P B E G,P K M O,N F L O,N K M Q,P G J K,P I J Q],[k A A D,k I M E,k A R M,k G R I,k A S D,k G E O,k I L K,k D R D]), ([P F G K,N D L O,N J Q R,P G I M,P I J R,N E K M,N K M Q,P A B D,P G K L,P E F G,P D F K],[k A A D,k A A K,k A A R,k J J I,k F D B,k A J O,k D A T,k E J D,k I G R,k D D S,k B A Q,k G R K,k E D D,k J D I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N K O S,N E K M,N K M R,P F I K,N F I Q,P I J R,N I K O],[k A A A,k A A B,k A A G,k A A K,k J J I,k J B S,k B F S,k J B T,k E D D,k B F R,k D O L,k I J G,k F D I,k D A T]), ([N D L O,N J Q R,N K M Q,P F I K,P I J M,N F L O,N B D F,P I J R,P A B D,N A L M,P K M O,P G I M,P G J Q,P B E G,P G J K,P I J Q,P D E I],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k J J I,k B L J,k I L M,k J Q R,k B E D,k B F S,k B L A,k F O R,k B D F,k D L K,k D R L,k D D E,k B E B,k B F R,k E G I,k A I M,k G Q M,k A K A,k E M J,k E M O,k G K F,k G Q S,k G R I,k I M D,k B S I,k F F R,k D M G,k J Q S,k A S I,k E A I,k E A J,k E A O,k A Q F,k G R M,k A L B,k D D S,k E J G,k E J I,k E J J,k J A A,k J A D,k G S L,k J Q T,k J A I,k J G R,k J Q M,k E D B,k D O I,k I G F,k F D I,k B S D]),
  ([N I L S,N F L O,N B D F,N D L M,P F I K,P A B D,P L O S,N K M Q,P I J M,N A L M,P K M O,P G J K,P L Q T,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k I L M,k J Q Q,k A S K,k B F S,k A A L,k J E D,k D L K,k D R L,k E D Q,k A O T,k D F K,k D Q F,k D Q G,k B F R,k D Q O,k A O S,k J D S,k E J M,k D B G,k D R B,k D E M,k E M J,k G K F,k J R A,k E K D,k F J S,k A F G,k G G E,k G G K,k G G T,k I M L,k I M O,k D D S,k B R M,k D I A,k D B T,k A L D,k E O E,k F F R,k F J B,k D M G,k I G F,k F R S,k B S D,k D F D,k F D I]), ([P E F I,P A B F,P B F G,P D E L,P L O S,P G L O,P I M O,P F I M,P F I K],[k A A A,k A A B,k A A K,k F D M,k I F I,k A S K,k D A T,k E M M,k I D L,k F R Q,k F E J]),
  ([N B D L,N A D G,N F I J,P D E L,P L O S,P I M O,P F I K,P G L S,N F L O,N I M Q,P E I K,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A M,k B F S,k B S M,k A A L,k B F R,k G G E,k G G J,k G G L,k G K D,k B R T,k D G Q,k D I I,k A F B,k G R K,k I L I,k D D E,k F J S,k D G A,k D M G,k E L F,k E A M,k J R D,k A I D,k D F D,k F E L,k F R S,k B R M]), ([N F I J,P G I K,P F I K,N I M Q,P I M O,P A B D,P L O S,P D E L,P G L S,N F L O,P E I K,N B D F],[k A A A,k A A B,k A A D,k A A K,k D D E,k B F S,k B F R,k G K I,k E J G,k D D S,k E O E,k J R E,k E K D,k G R F,k G R K,k D O I,k D T R,k F D I,k F J T,k D A R]),
  ([N F L O,P I J M,P L O S,P F I K,P A B D,P D E L,N B D F,N D L M,N K M Q,N A L M,P K M O,P G J K,P L Q T],[k A A B,k A A D,k A A R,k I L M,k J R B,k B E D,k B M J,k B I A,k D R L,k E D Q,k B E B,k B I T,k B G T,k B B T,k B J K,k B D L,k B D K,k J R F,k A R M,k I L L,k A R O,k E G G,k F L M,k B O L,k B O K]), ([P G I K,N D F G,N A D F,N B D L,N K M Q,N E F L,N G L M,P F I K,P K M O,P L O S],[k A A A,k A A B,k A A D,k J O J,k B F S,k I D J,k D R L,k B F R,k G G E,k I D G,k B R M,k D F K,k F R R]),
  ([P F I J,N A D F,N I K Q,P K M O,N B D F,N K M Q,N B D L,N G L M,P F I K,P L O S,P G J K,P F L O],[k A A A,k A A B,k A A D,k A A K,k F G J,k F K E,k A R M,k D A S,k F G E,k A B R,k F D S,k I D I,k I D J,k J R I,k B S G,k D Q J,k E D Q,k G E B,k F E Q,k B R K,k D F M,k F S B]), ([N E F I,N A D G,P G I K,N B E I,N A D F,N B D L,N K M Q,N G L M,P F I K,P K M O,P L O S,N F I J,P F L O],[k A A B,k A A D,k A O I,k B T B,k D F D,k D M S,k A O G,k E Q Q,k B F R,k B R M,k J R I,k F R S,k F F R,k D M G]),
  ([N K M Q,P F I K,N D L M,P A B D,P L M Q,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k B K B,k D J A,k E E J,k E F T,k B F S,k A A J,k B M R,k E S M,k F O F,k F Q D,k J G K,k J G M,k E F R,k B K A,k G F K,k B M T,k B F R,k B M Q,k E D L,k B M S,k F F M,k J Q G,k D D Q,k J R G,k A K T,k E M T,k F I F,k F I G,k A K S,k J B O,k E F O,k J G R,k E K D,k E G D,k G G J,k F M S,k D G Q,k J R J,k B R T,k B S K,k E L S,k F G L,k G K I,k D R L,k E D Q,k A F G,k G G E,k D D S,k E O E,k J R K,k A F T,k F D I,k I D K,k I F I,k A G B,k D A R,k E M M,k A G E,k F J T,k D F K,k D G A,k F E B,k F R Q]), ([P F I K,P L M Q,P A B D,N D L M,N J K M],[k A A A,k A A B,k A A G,k A A K,k A A Q,k J R L,k B F S,k B M R,k E S M,k F L G,k F O F,k F Q D,k J G K,k J G M,k J G D,k B F R,k B M Q,k D B O,k F M K,k F G K,k F F M,k D D E,k J Q G]),
  ([P G I K,P K M Q,N G L M,P E F I,P A B D,P D E L,P I K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B G L,k B G M,k A A J,k A A L,k F O K,k F Q B,k F Q L,k J G D,k I S I,k J F O,k F O L,k E R T,k F I J,k F K K,k F K T,k I T S,k J D O,k J F I,k D A F,k F S R,k D D S,k B T J,k D B G,k F Q S,k D E O,k E J G,k E R A,k F E M,k D E R,k I B O,k D F L,k G O J,k E J L,k F Q E,k J A M,k D R S,k E B E,k J G G,k E K Q,k F A O,k E D A,k B R I,k I D S]), ([N D E F,N J K Q,P A B D,N B D F,P K L S,N I K M,P F G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B F S,k F J D,k F K T,k F Q J,k J D O,k D A R,k D A T,k D B B,k A A L,k E F K,k B F R,k D B G,k F K A,k F K G,k F K J,k J A R,k F E M,k E E B,k E E E,k E B O,k D D R,k D F L,k I E B,k E S O,k B O K,k I S E,k E D K,k E A A,k G D L,k G O L,k I F B,k E J O,k E K Q,k G E F,k A B I,k B R S]),
  ([P K M Q,N K L R,N B D F,P A B D,N G L M,P D E L,N F I K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k E B A,k B L Q,k F Q B,k F Q L,k F R B,k J G D,k B L O,k D O D,k F J D,k F Q J,k J D O,k J F I,k F Q Q,k J R O,k D T J,k J R Q,k F D K,k E B I,k I L D,k B O K,k D D I,k E F G,k F G S,k I K T,k E B O,k D D B,k F G A,k I S E,k E A A,k G J F,k D M L,k D M O,k F G F,k I T B]), ([P I L S,P E F I,N K M Q,P A B D,P K M O,P D E F,P F K L,P I K M,N B D F,P F J M,N E F J],[k A A G,k A A I,k A A M,k A A R,k F D K,k A A L,k E B E,k E B I,k I L D,k I L E,k F J S,k E G G,k D D L,k D O T,k G R R,k B O K,k A I G,k G K J,k G Q S,k E J O,k E O Q,k D F T,k G F D,k F T G,k B R I])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P E F G,P F G I,P K M O,P D E F,P G K L,N K M Q],[k A A I,k F B S,k F D B,k I S G,k E A I]), ([N F I L,N I L S,N A L M,P A B D,N G L M,P K M O,P D E F,P G K L,N K M Q,P I M O,P I K M,N B D F,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k J L L,k B F T,k B I K,k E B E,k I L E,k A A L,k J E D,k D B T,k B G G,k D O T,k E S O,k F J S,k F Q E,k B A I,k G R R,k I S J,k B A B,k G J M,k A O O,k G R K,k D T R,k J R T,k A O F,k B S T,k A R T,k F T I,k I T F,k G D K,k D M R,k G T D]),
  ([N F G J,N E F G,N A L M,N I M Q,P A B D,P K M O,P F G M,P I K M,P L O S,P E F I,P F I L,N E F J,N B D F],[k A A G,k A A M,k A A R,k D F A,k B G R,k A M T,k D B T,k E K K,k G F S,k B G Q,k B R K,k E K D,k G R D,k G R R,k B E S,k I T Q,k D R E,k D M R,k G F E,k G T D,k E J R]), ([P J M O,N D L O,N I L T,P D E F,P I K O,N K M Q,N G J Q,P K M O,N I L S,N B D F,P G J K,N F I Q,N J M Q,P D G J,P F J M],[k A A D,k A A G,k A A Q,k A A R,k J J I,k G R L,k G R G,k E D L,k B Q F,k D I K,k D D J,k D D K,k B Q E,k G E S,k A S O,k J D R,k G R I,k J D S,k B E O,k D O T,k E E T,k E F A,k G Q J,k J G R,k I O T,k J F A]),
  ([N D L O,N G J Q,P A B D,P D E F,N K M Q,P K M O,P G J K,N B D F,N E F J,P I K O,N I L T,N A L M,N I L S,N F I Q,N J M Q,P D G J,P E F I,P I K M],[k A A G,k A A Q,k A A R,k J J I,k B G Q,k D O Q,k G R R,k J E D,k J S D,k E G G,k J F K,k J F A,k B E R,k D I L,k D O S,k E F A,k G E S,k G F G,k G R I,k E J R,k D O T,k G T E,k G Q J,k D D K,k I O T]), ([N E F G,N I L S,P G J K,P A B D,P L O S,P D E F,N K M Q,P K M O,N B D F,N E F J,P I K O,N A L M,N J M Q,P E F I,P I K M,N F I M,P F I L],[k A A B,k A A G,k A A Q,k A M S,k F D L,k J E D,k A T R,k I L S,k A T Q,k B D R,k D D R,k D M O,k A J R,k J S B,k G B L,k I L T,k D E A,k J S E,k E K D,k G F S,k G G M,k D F G,k D I L,k A S O,k J D S]),
  ([P D L O,P B E G,P L O S,P D G L,N J K Q,N I L S,N F G I,P K M O,P I K M,N E F J,P E F I,P F I L,P A B D],[k A A D,k A A G,k A A M,k A A Q,k A A R,k D T Q,k E K D,k A A L,k A F G,k G F S,k G G B,k F J S,k D D S,k B R I,k F I K,k D Q J,k J E B,k E G D,k J G R,k E Q B,k F J A,k G A G,k D R I]), ([P E F I,P D E F,N K M Q,N B D F,P I K M,P A B D,P L O S,N D L M,P I K O,N A L M,N G L M,N J K M],[k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k J J I,k G M F,k B G B,k B K B,k E B L,k E E J,k E F S,k A A L,k E F R,k E B K,k F Q S,k B A D,k F D O,k B E D,k B Q E,k B A B,k D O Q,k B E B,k J R S,k J D R,k J E D,k J E E,k J S A,k B K D,k G K E,k J S F,k E G E,k A G S,k J R T,k D T R,k D T S,k F E F,k D F K,k J S G,k G Q I,k G R K,k B S M,k D D S,k A B D,k E O I,k E J I,k E L T,k I S J,k D I G,k G J M,k J E B,k D O T,k E G D,k G R I,k J G R,k D D O,k J A F,k I O R]),
  ([N D L O,P F J M,P D E F,P M Q T,P D F I,N B D F,P G J M,N E F I,N J K Q,P L M Q,N J M Q,P E J K,P K M O,P F K M,P I M O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k G R I,k G R F,k I D F,k A A J,k D D M,k G E Q,k B T D,k D O I,k A K G,k D F R,k J B O,k J E D,k J E M,k F I F,k E M Q,k F G M,k B O K,k J G O,k E G G,k E G D,k I E S,k I L J,k I S F,k I Q G,k F G Q,k B S I,k B D L,k J E Q,k F G A,k B D K,k D M G,k E Q J,k E Q L,k I K R,k J A M]), ([P I L S,N E F I,P M Q T,P A B D,P D F I,P B J K,P F J M,P B E F,N B D L,P G I L,N B D F,P G J M,P I K Q,N J K Q,P L M Q,P F I O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B D L,k A E G,k F O O,k B F S,k F G J,k G F M,k A T G,k B J D,k G F K,k A A J,k A A L,k F J R,k F O D,k F Q D,k J G M,k B D K,k B I S,k B F R,k B T B,k E M Q,k F G M,k I B M,k F G R,k F G Q,k G I D,k F B O,k B J K,k A S R,k J G O,k E G G,k E G Q,k J R M,k G G A,k E G D,k J R R,k J B M,k D O T,k D S D,k F I F,k J S J,k I L J,k F J S,k B S I,k F G A,k D M G,k E Q J,k E A M,k F I T,k D E E,k G L D,k E J L,k D O I,k J A M,k J E Q]),
  ([P D E F,P L M Q,P A B D,N D L M,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J R M,k A A L,k B M R,k E S M,k F L G,k F O F,k F Q D,k F R E,k J G K,k J G M,k E F R,k A S L,k E B A,k B M Q,k D B O,k F Q I,k B G Q,k F F M,k J Q G,k D D E,k D D Q,k J R R,k A G T,k B K B,k D J A,k D S D,k E A S,k E B L,k E E J,k E F T,k B K A,k F E Q,k J S I,k F D O,k A O J,k D F D,k D O A,k D O E,k D O G,k I D B,k D O Q,k D O T,k A K F,k D R A,k J S J,k A L S,k E K D,k F J S,k F J M,k G G M,k E E B,k D O K,k J S K,k J D S,k J E B,k J E D,k D I L,k E G D,k D O I,k J G R,k E M R,k G I B,k G L D,k E Q B,k F I G,k B R T,k F J A,k D Q D,k I M L,k E A M,k G A F,k B S I,k G A J,k B R K,k D G A,k G G B,k F G D,k D Q O]), ([P F G I,N B D L,P I K M,N F I K,N I L S,N J K Q,P D E L,P L O S,N D L M,P E F J,N L O Q,N B F J,N F G J,P E F G,N E O Q],[k A A B,k A A G,k A A I,k A A K,k A A Q,k A A R,k D E T,k D G R,k I I R,k E E B,k A A J,k J E D,k B M E,k F F I,k E Q M,k G G F,k I E L,k I E O,k B R R,k D G D,k E E F,k E F Q,k A B I,k B B Q,k J D S,k D I A,k I G K,k I I G,k E K R,k E M M,k F F K,k F F L,k J G R,k E G D,k J B M,k D F M,k D G L,k F E Q,k F S A]),
  ([P D L O,N I L S,P D E L,P L O S,N J K Q,P I K M,N F I K,N D L M,P E F J,N F G J,P E F G,P F J K,P K M O,N E L Q,P A B D],[k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k A J D,k B G R,k E K D,k I D L,k A A L,k J E D,k B G Q,k G G K,k A I L,k F F Q,k F J S,k A F G,k J S M,k D D S,k D T R,k F I K,k D T K,k I D D,k J E B,k I F M,k E G D,k F F L,k J G R]), ([N E G I,P I K M,P K M O,P L O S,P F J K,P E F J],[k A A B,k A A D,k I D D,k I D L,k B T J,k I S J,k E R D]),
  ([N I L S,N F G I,P D E L,P L O S,N J K Q,P I K M,N F I K,N D L M,P E F J,N F G J,P E F G,P F J K,P K M O,N E L Q,P A B D],[k A A G,k A A Q,k B G R,k J S Q,k J S O,k J E D,k B G Q,k J Q J,k D T R,k I F M]), ([N F G I,N J K Q,P K M O,P L M Q,N F I K,N D L M,P E F J,N F G J,P E F G,P F J K,P A B D,N K M Q],[k A A B,k A A G,k A A I,k A A K,k A A Q,k A R R,k E A S,k I J S,k A A J,k B M R,k F L G,k J G K,k E A I,k B M Q,k D B O,k J S Q,k F F M,k F K L,k J S R,k D T K,k F E D,k F K M,k D B E,k J G O,k I F Q,k E G D,k F F K,k J B M])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P I L S,P E I L,P K M O,P I K M,P G J M,P F G I,P D F G],[k A A G,k A A I,k A A K,k A A M,k A A R,k F G A,k A A L,k E E B,k E E E,k I S F,k F L I,k E G G,k I F T,k B O K,k D B I,k F E T]), ([N G I L,N I L S,P A B D,N A L M,N D I K,N F J Q,N F G J,P G K L,N F G Q,N K M Q,P G J M,P K M O],[k A A G,k A A I,k A A M,k A A Q,k A A R,k J J I,k I T F,k E E B,k I S F,k I S G,k D L L,k A A L,k J E D,k B T T,k J F K,k D L F,k E A I,k B G Q,k E S O,k B A Q,k E A G,k E J D,k F T J,k E D D,k G D K,k I T E,k G T G,k D E B]),
  ([N J M O,N B D G,P E F G,N E L O,N I M Q,N K M Q,P A B D,N A L M,P K M O,N D L O,P F J K,N D I K,N F J Q,N F G J,P I K O,N I L T],[k A A G,k A A R,k J J I,k B G Q,k E G G,k J F K,k J F A,k B A Q,k D I A,k D K G,k E A G,k E D D,k G F B,k G F F,k A J M,k G R M,k E J R,k E A I,k G T G,k G R B,k D E B,k I T J]), ([P L M Q,N J K M,N D L M,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k J R M,k J S L,k B M R,k B Q F,k E S M,k F L G,k F Q D,k J G K,k J G M,k E F R,k A S L,k E B A,k A E I,k D A R,k D A T,k D B A,k B M Q,k B Q E,k D B O,k F Q I,k B G Q,k D D E,k F F M,k J R R,k B K B,k E A S,k E B L,k E E J,k B K A,k I D M,k B E D,k F K D,k B E B,k D B T,k E A E,k J S S,k A J I,k I I K,k J S T,k J D T,k J E D,k J S O,k G R A,k G R R,k J Q J,k I F L,k I F T,k B B A,k D B I,k B A T,k G Q O,k I G J,k I G K,k D D J,k J T A,k E J B,k F G B,k J T B,k G R G,k G R L,k I F O,k B A M,k D G S,k D E A,k D E B,k D B D,k E D D,k G F B,k G F F,k B B Q,k I T G,k G R M,k J D S,k E J S,k D R D,k E D B,k G Q F,k J G R,k I T J,k J F A]),
  ([P O S T,P D G K,P K M O,P D F G,P J R S,N G L O,N B D G,N D L M,N L M Q,N F G J,N J K O,P I K O,N I L T],[k A A G,k A A Q,k D E T,k J F A,k J F E,k J G E,k E A G,k I A J,k B Q T,k D E B,k I T J,k I T K,k E K D,k G R B,k G R M,k E A I]), ([P J M O,N K M R,N B D G,P K M O,P A B D,P D F G,N G L O,N D L M,N L M Q,N F G J,P I K O,N I L T,P F J K,N J M R,P E F J,N E L O],[k A A Q,k A A R,k J J I,k D E T,k E A F,k I F J,k I F K,k B L B,k B A O,k D G T,k B A L,k E D D,k G F B,k J T E,k D T B,k J G R,k E K D,k E D B,k G R L,k G R M,k D E A,k I T D]),
  ([P E F G,P F G I,N D L M,N L M Q,N F G J,P F J K,P A B D,N E L O,N I L S,P K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k D M E,k I F F,k J D O,k E F B,k E F I,k J F M,k A A L,k D M D,k B Q E,k B D J,k J G D,k F J T,k B M F,k J E E,k A R J,k J R T,k E D Q,k E D S,k E E B,k D L B,k A E I,k D A T,k B F T,k J D T,k F K B,k E J B,k D B T,k I F J,k I I B,k J D R,k J T F,k E G G,k J F K,k B A Q,k D I A,k E D D,k G F B,k J T E]), ([P G L O,P E G L,N E L O],[k A Q I,k A Q G]),
  ([P L O S,N D L O,P A B D,P B D F,P A G L,N J K M,N E L O,P O S T,N K M Q,P D E L,N I M Q,P D G I,N D L R,P D E I,P K R S,N D F M,N G L M,N E L Q],[k A A R,k E E J,k J O O,k E F R,k F E S,k J D K,k D R L,k G R K,k D Q O,k J K I,k E I O,k E I Q,k E I R,k I L M,k J Q F]), ([N L O S,P B D F,P A B D,P K M O,P D E G,P G J K,P D E L,N K M Q,N G I Q,P K R S],[k A A A,k A A B,k A A G,k A A I,k B F S,k J D E,k J D F,k B F R,k J O I,k D Q R,k F E B]),
  ([P B D F,P A G L,P A B D,N J K M,N E L O,P O S T,N K M Q,N I M Q,P D G I,N D L R,P D E I,P K R S,N G L M,N E L Q,P B D L,P D E G,N G I Q,P F K L],[k A A K,k A A M,k A A R,k E E J,k E I K,k A E O,k E F R,k D K J,k J T K,k B A S,k E K D,k E I S,k J T J]), ([N B D G,P O S T,N E F G,N D L M,N F G J,N J K M,N E L O,P A B D,N D L R,P K R S],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A R,k A O B,k J T D,k A R M,k D D S,k D B Q,k D M D,k A M T,k B L E,k B S S,k D E T,k E D E,k A O G,k I A I,k I A A,k B I M,k D B D,k B L D,k A B G,k A F F,k A F I,k D B G,k B I R,k A B O,k I A K,k B I Q,k B F I,k D E F,k D M O,k A L F,k D R G,k J T L,k J T I,k D B T,k I A B,k D M R,k I T M,k I T Q,k E K D,k G R D]),
  ([P L O S,P G I M,P F G I,P O S T,P K R S,P A B D,P B D G,N D F M,P D E L,N J K M,P B D F,N E L Q,N L O Q,P G M O,P F G L],[k A A R,k F M G,k B F E,k D L J,k J O O,k G A Q,k J D K,k E R Q,k I L I]), ([P O S T,P F G I,P A B D,P K R S,N J K M,N E F G,N D L M,N F G J,N E L O,N D L R],[k A A E,k A A I,k A A K,k A A M,k A A R,k J T D,k A O B,k A R L,k D M I,k J T M,k D B Q,k D M D,k E F R,k B L E,k E F B,k E F I,k A O G,k A E K,k I A A,k B I M,k B M D,k B L D,k E J D,k D B G,k B I R,k E B D,k E E A,k D L G,k B I Q,k A R S,k E J B,k B E S,k A J I,k D L A,k E J J,k A J K,k D D E,k A J Q,k J T O,k J D E,k J T K,k D K T,k I M F,k F L K,k A K Q,k D R L,k G K A]),
  ([N I K R,P D E I,N K M Q,P F G I,N D F M,P A B D,P B D F,N J K M,P L O S,P D E L],[k A A A,k A A B,k A A R,k E E J,k J O K,k B F S,k E F R,k B F R,k J O I,k G K A,k F L K,k D R L]), ([P F G I,N F G J,N J K M,P A B D,N I L S,N D L M,N E L O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A Q,k A A R,k J J I,k A R L,k J T D,k B J R,k J D O,k D B Q,k B Q F,k D M D,k E F R,k A M K,k D E T,k B K R,k J G D,k B Q E,k B I M,k B K Q,k B K B,k E B L,k E B D,k E E A,k E A R,k J T G,k A R S,k J D R,k A O B,k B K D,k B K S,k A M T,k A O G,k E G E,k E G F,k D B D,k D B G,k E K F,k J T Q,k D T B,k E D K,k E F G,k J G R,k E K D,k D M F,k E G D,k F M I,k J E B,k B F I,k D M O,k G R D,k D B T,k E I E,k E I S,k D J Q,k J T R,k F L L,k I Q S,k D Q J,k E I Q,k G J S])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P B D F,P I M O,P D E L,N J K M,P L O S,N J K Q,N I L S,P A B D,N L O Q,N F I K,N I O Q,P D F G,P F I L],[k A A G,k A A Q,k A A R,k E G S,k E I B,k E I E,k E A M,k D J Q,k J E B,k E G D,k J G R,k E S E,k I R M,k G A T,k D K M]), ([P I K R,N D L O,P K R S,N J K Q,P G I O,N I L S,N K M Q,P A B D,P F I L,N I M Q,N F I J,P D E L,N J K M,P L O S,N L O Q,N I O Q,P D F G,P E F G,N E G I,P G I M,N D L R,P D E I],[k A A D,k A A G,k A A K,k A A Q,k A A R,k E B L,k F E S,k E F R,k J D K,k D R L,k G R K,k J S Q,k B S M,k D D S,k D A T,k A B D,k G Q G,k E L T,k I L F,k J T T,k D D E,k G R F,k D O I,k G K E,k G Q I,k E J F,k E J I,k I S J,k D I G,k G J M,k J E B,k D O T,k E G D,k G R I,k J G R,k D D O,k J A F,k I O R]),
  ([N F I K,P D E F,P L O S,P O S T,P F I L,P K M O,P G I K,N I K R,N K M Q],[k D O F,k E A S,k G K E,k I S J,k F J A]), ([N E F I,P D F I,N D L O,N F I Q,N I M Q],[k A A G,k A A R,k D O L,k D O I,k J D L,k G R F]),
  ([P F I K,P O S T,P F J K,P A B D,P K M O,N D L O,P I J R,P E F G,N J Q R,P G I M,N L M Q,N E L M,P D E I,P D F I,P E F I],[k A A B,k A A E,k A A K,k A A M,k J J I,k B G K,k A K D,k G R E,k B L E,k E F B,k E F I,k J F M,k A K B,k A K J,k B L D,k F D I,k G K I,k B M F,k A I M,k E J T,k D A T,k I A Q,k G Q S,k I I B,k A F L,k J Q S,k B A Q,k D I A,k E A I,k E A J,k E D D,k A G K,k G R M,k J B S,k G F A,k J A I,k E J I]), ([P O S T,P D F I,P K M O,N I K R,N I L S,N F G I,N D L M,N F G J,P F J K,P A B D,N L M Q,P L O S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k D T L,k B S S,k D E T,k I A D,k J D O,k D M G,k D T F,k D T G,k E F I,k J F M,k J E D,k D M D,k E Q B,k A E M,k A E O,k J G D,k J D S,k B M F,k D T R,k K A D,k F B G,k G Q T,k E A G,k E B E,k I I J,k I I E,k D B G,k D B D,k K A E,k F E B,k E A S,k K A B,k J S Q,k D A T]),
  ([P D F I,P L O S,P K M O,N E L O,N I K R,N I L S,N F G I,N D L M,N F G J,P F J K,P A B D,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k D T L,k D E T,k I A D,k K A F,k J D O,k D T F,k E F I,k J F M,k J E D,k D M D,k E K D,k E F O,k J G R,k J G D,k J D S,k B M F,k D T R,k A R J,k K A D,k E D B,k E B E,k G R K,k I I B,k D D S,k D A T,k F D I,k G K E,k E A S,k E J F,k I S J]), ([P L O S,N F G J,N E L O,N I L S,N D L M,P A B D,N J K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k J T D,k J T S,k J D O,k A R M,k D B Q,k A A J,k A A L,k J E D,k B M J,k D M D,k E F R,k D E T,k E F I,k D J G,k D M G,k D T F,k J G D,k B O G,k J E E,k D T R,k B J A,k A R J,k B M D,k E K D,k J D S,k B K B,k E B L,k E K F,k D T S,k E B D,k I I F,k E A G,k B K I,k D B G,k I I E,k E G E,k D B D,k G M J,k K A A,k K A G,k A I A,k A J G,k D D E,k D J R,k G Q G,k D D S,k E G S,k I L F,k E A L,k D R L,k E J E,k G K F]),
  ([P F I K,P D E I,P B D G,P K M O,N L M Q,P A B D,P D F G,N F I J,N I Q R,P D E F,N D L M],[k A A E,k A A M,k A A Q,k B L E,k E F B,k E F I,k B J M,k B L D,k E J D,k F D I,k D L G,k D O J,k B E S,k J I G,k E J J,k D D E,k E G S,k E G T,k E A L,k I L F,k A L G,k D R L,k G K F]), ([N F G J,N E L O,N D L M,P A B D,N I L S,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k J J I,k J T D,k J T S,k K A I,k A R M,k J A Q,k A A J,k A A L,k E F R,k D J G,k D M G,k D T G,k D T I,k E B G,k J D F,k J F T,k B O I,k J G Q,k J D D,k I J Q,k D T T,k J B K,k E D D,k D B G,k I A I,k E G E,k I J K,k D D S,k J D E,k D A T,k D K T,k G M E,k K A J,k E A O,k D O F,k E B B,k E J J,k G K E,k I S M,k A L G]),
  ([N L O S,P J R S,N D L M,N L M Q,N F I R,N E F J,N B D F],[k A A A,k A A B,k A A G,k A A I,k J A Q,k J D B,k J D D,k J F T,k B K L,k A S Q,k B K J,k D D K,k D O S,k I A E]), ([N I K R,N I L T,N E F J,N B D F,P A B D,P K M O,N I L S,P G J K,N F I Q,N D L M,N L M Q,N F I R,P F G J,N F I K],[k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k J J I,k D E T,k A T A,k I O D,k D O F,k I O I,k F B I,k F L S,k D A T,k E B A,k J E D,k D D O,k B J S,k E F A,k A E Q,k B L D,k G M F,k B G Q,k B K Q,k K A L,k D E B,k E A S,k I L T,k D O Q,k E K D,k G R I,k G R R,k J S D,k D O T,k D E L,k E G G,k J F K,k G Q J,k E J R,k J F A,k D O S,k I O T,k G T E,k D D K]),
  ([P E F I,N B D F,P K M O,N D L M,N L M Q,P G J K,N E F J,N I L S,N F I Q,P A B D,P K R S,P F G J,N F I K],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k D E T,k I O D,k F B I,k F L S,k F L T,k I K A,k D A T,k E B A,k J E D,k B J S,k A E Q,k B L D,k E G L,k F D L,k G M F,k B K Q,k E K F,k I L T,k D O Q,k I B I,k D E A,k K A M,k J D E,k E K D,k J S D,k E G G,k J F K,k J F A,k B E R,k D I L,k D O S,k E F A,k G E S,k I A E,k G R I,k D D K,k D O T,k I O T,k G Q J]), ([P D F I,N F I K,N I L S,P G J K,P K M O,N D L M,N L M Q,N E F J,P A B D,P K R S,P F G J],[k A A B,k A A G,k A A I,k A A Q,k D E T,k I A D,k I K A,k J E D,k E I E,k K A O,k D O F,k K A D,k J D E,k E K D]),
  ([N F I K,N E L O,N J K M,P A B D,N I L S,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k J T D,k K A K,k A S L,k B J R,k J D O,k J A Q,k D B Q,k A A J,k E B A,k A A L,k B Q F,k J E D,k D M D,k E F R,k D E T,k E B R,k J G D,k I A A,k J E A,k J E E,k B Q E,k B M D,k B G Q,k A S E,k B K B,k E A S,k E B L,k E E J,k B L F,k I F T,k J D T,k F K D,k E G L,k D B I,k B K E,k D A R,k E K F,k E G E,k F D O,k K A Q,k D D E,k D J M,k D J Q,k D J R,k D K B,k G J L,k J D S,k J E B,k J D E,k A T M,k D L E,k E G D,k E K D,k E I S,k I M L,k J G R,k E R Q,k F M G,k B F G,k D A I,k D L J,k J T J,k G A Q,k D D S]), ([P B D F,P D E I,P L O S,P K R S,P A B D,P D E L,N J K M,N E L Q,N L O Q,P F G L,N J K Q,P F I K,N D L O,N I M Q,N I O Q,N K M Q,P F G I,P F K L],[k A A D,k A A G,k A A M,k A A Q,k A A R,k B O D,k E E J,k E I K,k E F R,k B O R,k D K J,k B A S,k E I S,k J T R,k F L L,k I Q S,k I R I,k J D K,k E I Q,k E I T,k G Q O,k J K I,k A Q D,k D Q J,k D Q O,k D R J,k F M S,k G O T,k E G D,k D D S,k J G R,k J T O])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N J Q R,P L O S,P F G J,P B D L,N L M Q,P K R S,P A B D,N J K M,N E L Q,P F I K,N E L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A R,k J J I,k E K D,k D J F,k A S K,k A R O,k E D O,k B L E,k E D E,k E F I,k D S T,k A S B,k I I F,k B L D,k B I M,k B M D,k A S G,k D B G,k B K B,k E E J,k B I R,k F K D,k B I Q,k B J B,k D A R,k K A S,k F D I,k A F D,k D O I,k G R J,k I M G,k I M I,k B E R,k J Q O,k E F A]), ([P L O S,P F I K,N J K M,N E L Q,P A B D,N E L O,N I L S,P F G J,P B D L,N L M Q,N E L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k J J I,k E K D,k D J F,k D T A,k B J R,k J D O,k E F I,k E F R,k B Q E,k B K R,k J G D,k B K Q,k E E J,k E D L,k F K D,k J D R,k D A R,k B K D,k F D I,k E G E,k K A T,k J D S,k J F K,k D O A,k D Q F,k I L L,k J K I,k A K S,k A K T]),
  ([N B D F,P I J Q,N L M Q,N D L M,N D F I],[k D E T,k D D E,k A F D,k I M I,k A K O,k A K Q]), ([N E L O,N I L S,N D L M,N J K M,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k J J I,k J T D,k K A K,k K A R,k J D O,k J A Q,k D B Q,k A A J,k J E D,k D M D,k E F R,k D E T,k E F I,k A R O,k J G D,k I A A,k A R J,k D S D,k E E J,k K B A,k F K D,k B O I,k J D F,k J F T,k D A R,k I J L,k F D I,k B K J,k E G E,k D O I,k E D O,k J D E,k J I G,k I A L,k I I F,k K B B,k D B G,k J O I,k F L K,k D L K,k D R L,k E J M,k G K A,k D E I,k E I O,k J D D,k I O M,k E F A]),
  ([P F G J,P B D F,N L O R,N D I J,N L O S,P A B D,P D E I,N F O Q,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k J J I,k B F S,k A R O,k J A Q,k B F R,k I O F,k J F T,k D L M,k D R O,k E J M,k G K A,k D E I,k E I O,k J D D,k I O M,k E F A]), ([P B D F,N F O Q,P A B D,P K M O,N L M Q,N D L M,N L O S,P G J K,P K R S,N L O R,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A R,k A B B,k D E T,k I O G,k E F I,k E B F,k J A Q,k J B K,k J D E,k J D F,k A E F,k A E I,k D M D,k A E O,k B L D,k E I E,k J F T,k F A R,k I A A,k J O I,k D J R,k B K J,k A R K,k E D O,k D B R,k I A L,k A J B,k I I F,k D B G,k G T S,k K B E,k D F Q,k A M T,k A R M,k D B D,k J T K,k I A I,k D D S,k K A J,k D J G,k F L K,k I M F,k D R L,k E L Q,k G G Q]),
  ([P G I K,P D F G,P A B D,P E F I,N D L M,N L M Q,N L O S,P K M O],[k A A D,k A A E,k A A G,k A A I,k A A K,k J J I,k D E T,k B L E,k E F I,k E B G,k J D F,k A A J,k A E O,k B L D,k F F R,k B O I,k I A A,k D T F,k D T G,k D T T,k A R K,k J B L,k J D D,k I A I,k D B R,k E D D,k D D S,k A J B,k B A Q,k I I B,k D A T,k F D I,k G K E,k E A S,k E J F,k I S J]), ([N F G J,N I K R,P A B D,N L O T,P E F K,N J K M,N D L M,N L O S,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A R,k J J I,k J T D,k D B T,k A R M,k E E D,k J A Q,k J D B,k J D F,k E F R,k E F L,k D E T,k I A B,k D D E,k J F T,k B K O,k A E O,k I A D,k B K J,k I A A,k D O L,k E A G,k A R K,k K B G,k I A J,k D B R,k B D G,k D K T,k D T L,k A J B,k B E A,k E J B,k I I E,k D M R,k D E B,k D B D,k F B S,k B B S,k G T R,k D A T,k J D D,k I I T,k E D D]),
  ([N I L S,N J K M,P A B D,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k J T D,k K B D,k B J R,k J D O,k J A Q,k A A J,k A A L,k E F R,k D E T,k B K R,k J G D,k F L I,k A E M,k A E O,k E B L,k E E J,k B K T,k F B F,k J Q J,k E D M,k J B K,k E K D,k E K E,k G D B,k B G I,k E G E,k J D F,k J F T,k E R S,k J F G,k J D E,k K B F,k E D O,k K B B,k I A D,k B A A,k A T A,k D D O,k I A F,k D Q A,k K B I,k F K D,k I O K,k D A R,k E F A,k F D O,k K A L]), ([P O S T,N L S T,P I O S],[k A A I,k B O K,k J E O]),
  ([N D E F,N D L O,P A B D,P D E L,N I M Q,P F J K,P G I L,P I L S],[k A A B,k A A D,k A A I,k A A K,k A A R,k B D L,k B J D,k D A R,k D A T,k B D K,k B J J,k F K A,k I D L,k B J K,k D T R,k A I L,k G R K,k E J G,k D D S]), ([N J K M,N D L M,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k J T D,k K B J,k B J R,k B Q F,k D M D,k E F R,k B L E,k D E T,k E F I,k B J D,k B J E,k B K R,k B Q E,k B I M,k B L D,k A E O,k B J J,k E K D,k B K Q,k B I R,k D L O,k D R R,k E B D,k E E A,k J B A,k E B L,k E E J,k B J K,k J Q J,k E D L,k B I Q,k A M B,k E J O,k A T J,k J Q E,k B D L,k K B L,k A M A,k A T S,k B D K,k F D K,k E K G,k D O I,k K B K,k G R F,k E G G,k J G R,k G R Q,k I F S,k E G D,k D E G,k D B G,k K B B,k E I Q,k E I T,k D K L,k G K A,k J K I,k D R L,k D Q O,k G Q A,k G O T,k D E K,k D D S,k J B J,k E J G,k I Q I,k D L I,k E I A,k F M F,k G J Q]),
  ([P D F G,N L O Q,P B D F,P A B D,P O S T,P L O S],[k E G S,k E I B,k E A M,k I R M,k E S E,k D K M,k G A T]), ([P D F L,P E J K,P J K M,N D L O,P D E G,P K R S,P F I O,P G K Q,N L O Q,P I K Q,P A B D,P B D F,P L O S,N D L S],[k A A A,k A A D,k A A G,k A A I,k A A Q,k A A R,k E I G,k E I O,k E I Q,k E I R,k A T G,k J A R,k I M M,k I M Q,k J Q E,k E G Q,k D J R,k J E D,k I R Q,k K B O,k J D K,k D J G,k D J J,k I L I,k I T I,k D Q O,k G Q L]),
  ([N L M Q,P L O S,P A B D,P B D F,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A R,k J J I,k D E T,k D M E,k K B M,k D M D,k A E O,k E K D,k B O Q,k B G D,k J A R,k B I M,k B M D,k G Q T,k B G A,k E F D,k E G Q,k J G B,k B I R,k E B D,k E E A,k J B A,k I E R,k B O L,k K B O,k B I Q,k B J B,k E I E,k B K K,k D L T,k D S G,k E E M,k D B G,k B O K,k D K B,k E G E,k G J R,k I E Q,k G M M,k E K G,k F M G,k D B D,k D R O,k D L J,k G M L,k I S O,k D R F,k K B Q,k A K R,k D K M,k G J S,k E R Q,k D Q K,k D Q O,k G A Q,k J D K,k D D S,k G O T]), ([N D F L,P L S T,P A B D,P B D F,P F J M,N F L M,P J K M,P D E I,P D E L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k D K K,k G K S,k G K M,k A I J,k I K M,k J A R,k A A L,k F O D,k D S A,k I D Q,k J G B,k F R J,k D B K,k D L T,k G K O,k J B B,k D S I,k E S O,k F O G,k I L D,k G O F,k A K G,k D E R,k F S L,k E R K,k G D O,k J E D,k D K A])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E J K,N D F I,N F I J,N J Q R,N D F M,N F M Q,N I L S,N B D G,N B D J,N G I M,N K Q R],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k D S G,k D B K,k A A L,k J E D,k E E G,k G S J,k J B B,k G S B,k D K A,k I S K,k D E Q,k E S O,k F B R,k D F S,k D D T,k J D Q,k G D O,k G I Q,k G S E,k E F F,k F S M,k D R B,k I J F,k G E I,k B R L]), ([N D F I,N E I M,N E L M,N D L M,N E F M,N F I J,N D F M,P A B D,N F L O,P I M O,P B D F,N F L T,N G L O,N F L S,N A L O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k D J M,k K B M,k G D E,k D J T,k A A L,k B Q F,k I R F,k J A R,k J Q E,k B Q E,k E F E,k E G Q,k J G B,k J D S,k J E D,k J E E,k D K A,k D K B,k G D O,k I K Q,k I Q T,k I R Q,k F S L,k E G S,k D J G,k I L I,k D L A,k D Q O,k F S G,k K B T,k I G E,k I J D,k E E M,k E G E,k I E I,k D B D,k G L O,k G O R,k D R F,k I T I,k G S F,k D E D]),
  ([P I M O,N A L O,P B D F,N D F M,P A B D,P F J M,N E L M,N D L M,N F I J,N F L O,N F L T,N G L O,N F L S,N D L O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k A B B,k G D E,k K B M,k B I K,k B I L,k A E I,k A A L,k D K R,k B A E,k I E R,k A E E,k F R F,k G O Q,k G L M,k D B G,k G B Q,k G O S,k K D A,k A E R,k E I E,k F S I,k I K G,k I L D,k J L L,k G D R,k A O M,k D G R,k D S I,k D B K,k G L G,k E J O,k J E D,k D T R,k I S K,k E G R,k D J I]), ([N I M O,N D I K,P A B D,N A L M],[k A A A,k A A K,k A A R,k J J I,k A A J,k D L S,k B O S,k G B M,k J B Q,k D E L,k E G E,k J D K]),
  ([P L O S,P B D F,P A B D,N D L M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k A B B,k K B M,k K B R,k A E I,k A A L,k A B A,k B G D,k J A R,k E S M,k F L G,k F O F,k J G Q,k B G A,k F Q S,k E G Q,k J G B,k G B K,k G B T,k D B O,k I E R,k I K M,k B O L,k D K Q,k F S S,k D B G,k B O K,k D K F,k G L Q,k K B S,k D R O,k A D D,k A F B,k E I O,k E I Q,k E I R,k G A T,k G B B,k E Q B,k E K G,k I R F,k E S E,k G Q K,k G S I,k K D D,k K D B,k A E D,k E S O,k E S J,k E B E,k I M Q,k J B B,k E I E,k B K K,k D S G,k E E M,k D K B,k E G E,k I E I,k D B D,k G J J,k K B Q,k D R F]), ([P B D F,N D L M,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K B M,k K D E,k J A Q,k A A J,k A A L,k D M D,k B G D,k D L R,k E B G,k E E D,k J G K,k J F T,k B O I,k J G L,k B G A,k E I E,k J B K,k J B B,k E G E,k D J D,k E E M,k J D E,k G G S,k D J R,k A J B,k I E Q,k I E R,k D B D,k D B G,k G M M,k D R O,k I A M,k I M J,k D E L,k E I M,k G A R,k G J S,k A D T,k G D D,k D Q K,k E R R,k E S F,k I O E,k I L R,k D J G,k E G T]),
  ([N D F I,N B D F,N D L M,P J K M],[k A A A,k A A G,k A A Q,k A E S,k D D E,k G O A,k I K M,k D E G,k F O F,k K B B]), ([P F L O,P K R S,P I M O,N D L M,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K B M,k K D F,k A T F,k A A L,k B G D,k J A R,k K D G,k A T G,k F O G,k B G A,k E D G,k E G Q,k J G B,k A K G,k J B B,k G M T,k F I G,k D J D,k E B Q,k E B B,k J D E,k J G K,k G G S,k A T B,k I A M,k A J B,k A T A,k D E L,k I E O,k D D O,k E J R,k D A T,k I A F,k G M B,k D Q A]),
  ([N L M Q,P D E F,P G I L,P E J K,P D F G,P K R S,P F I L,P A B D,P B D L,P A D L,N F L O,N D L M],[k A A A,k A A G,k A A I,k A A R,k A M K,k D M E,k K B M,k K D F,k D M D,k B O Q,k J A R,k A F D,k K D G,k B M D,k E D F,k E F D,k E G Q,k J G B,k I A G,k I A D,k I A S,k G M I,k G M S,k B B G,k B I Q,k B J B,k D Q A,k I A F,k D D O,k I O O,k I Q A,k I Q B,k B F D,k B O L,k E K D,k B O K,k G Q K,k K A D,k E K G,k B T G,k G K E,k G Q I,k I B T,k F J A,k I A K,k I O R,k A S J,k E A M,k B F I,k I T O,k G R D,k D M O,k E Q F,k E Q K,k D T S,k J A F]), ([P F K R,N I O Q,P F G L,P D E F,P G I L,P J K M,P E J K,P D F G,N D L O,P K R S,N D L S,N F I O,N F G K],[k A A A,k A A G,k A A I,k A A Q,k A A R,k I B S,k D O K,k I O R,k I O O,k J A R,k I Q B,k J A D,k I B R,k B F D,k E G Q,k G Q K,k I Q M,k I B T,k B T G,k A S J,k I T O,k G R D,k D M O,k E Q F,k E Q K,k D T S,k J A F]),
  ([N J K Q,P K R S,P I M O,P A B D,N D L M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K B M,k K D F,k K D I,k B I K,k B I L,k A A L,k J A R,k K D G,k B B F,k E D G,k E F E,k J G B,k D A Q,k D J D,k D S G,k E B Q,k E E M,k E G D,k G B E,k G G S,k G I D,k I E G,k I K G,k I K L,k I S D,k A J B,k D B T,k I E O,k I E Q,k I E R,k G M S,k D A T,k D B D,k D B G,k G M I,k K D J,k D Q A,k E S M,k F Q D,k J G K,k J G O,k I E A,k I K D,k E K D,k E K G,k F E T,k J L A,k F E K,k G R F,k J E E,k J A D,k D O I,k G Q I,k K D K,k B T F,k D D O,k G S O,k G B L,k D D S,k G R K,k D T R,k E Q F,k D M M,k D M O,k I T O,k G R D]), ([N E F J,P D F J,P K R S,N D L O,N F J K,N J M Q],[k A A R,k D O O,k D O Q,k J F J,k G R G]),
  ([N E F K,P E F J,N A L O,P A B D,N D I J,P D F K,N I O Q,N F K R,N K Q R],[k D F I,k D Q A,k G E E,k G T K,k G D F]), ([N D I M,N J K R,P A B D,N A I J,P J K Q,N I M Q,P I M O,P G K Q],[k A A A,k A A D,k A A G,k A A I,k A A M,k G T J,k G T I,k J B B,k A A L,k D E Q,k E S O,k F S R,k G D R,k I S K,k B E J,k D L D,k B E I,k F S T,k D E D]),
  ([N I M Q,N F K R,P A B D,P K R S,N D L M,P I M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K B M,k K D F,k B J G,k B J I,k K D L,k B I K,k A A L,k B G D,k G O A,k J A R,k D D O,k K D G,k B K G,k F Q Q,k J B B,k J B A,k F Q S,k E D F,k E F D,k E G M,k E G Q,k E S O,k F J S,k F L I,k E S M,k F Q D,k B O F,k G D S,k G R F,k I F R,k B O K,k I M B,k D B G,k A K K,k G Q O,k K D M,k B T K,k K D O,k G M I,k I D T,k I E E,k I G L,k D A R,k E R E,k D I B,k I E K,k J D Q,k A G J,k E A K,k I G O,k K D Q,k D B E,k A L J,k A M E,k E J R,k F E K,k G B O,k A M D,k G E F,k J A D,k D E Q,k G D G,k E A B,k G S R,k I S K,k A F J,k G R K,k D D S]), ([N F K R,P K R S,P A B D,N D L M,P I M O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K B M,k K D F,k K D L,k K D R,k B I K,k A A L,k B G D,k G O A,k J A R,k D D O,k K D G,k J B B,k F L E,k J E D,k J E K,k F Q S,k E D G,k E G Q,k F J S,k D B J,k G L L,k K B K,k E O Q,k F E T,k F G M,k I E E,k I K G,k B T F,k A K K,k F S J,k K D M])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F J K,N E F J,N D L O,P K R S,N J M Q,N B D F],[k K D M,k D D G]), ([P F J K,P J K Q,P D F I,N F I M,P J K M],[k A A A,k A A G,k A A I,k A A M,k A A Q,k A A R,k I M B,k J A R,k B K G,k J E D,k J E K,k E G Q,k I L B,k K B K,k F G M]),
  ([P I M Q,P E F J,P A B D,N D I J,P F M O,N B D F,N J M Q,P L S T],[k A A G,k A A I,k A A Q,k J L A,k J E D,k I F A,k I F B,k B A J,k B A L,k B A K,k B T G,k D D R,k F S J,k G O L,k E O Q]), ([P K R S,P I M O,N D L M,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K B M,k K D F,k K D I,k K D L,k K D S,k A A L,k B G D,k G O A,k J A R,k K D G,k B K G,k F Q Q,k J B B,k I Q A,k I Q B,k F Q S,k E G Q,k B B B,k F J S,k F L I,k B O L,k G R F,k I F R,k B O K,k K E A,k D B G,k I O S,k K D T,k G Q O,k B K M,k K E B,k A T R,k I G L,k A T Q,k D B A,k D D R,k F D Q,k G Q K,k G O L,k B A F,k D F J,k J D Q,k G E E,k E J O]),
  ([P I L S,P D F G,P E F J,N D I J,P A B D,N F G K,N G M Q,P D E F,N J M Q,P J M O,P L S T],[k A A D,k A A E,k A A I,k A A R,k G J E,k E G J,k F I L,k B I M,k I S F,k E A E,k G J F,k B T A,k D M O,k F S J,k G L J,k E O Q]), ([N E F G,N F G Q,N D L O,P D F G,N G M Q],[k A A G,k A A R,k D M R,k D M O,k I T Q,k G R D]),
  ([P E F G,P J M O,N J M Q,N D I J,P D E F,P F G I],[k A A I,k G J F,k F B S,k E A E,k I S F]), ([N I M Q,P E F J,N A L O,P I M O,N D I J,N D L O,N J M Q,N D L M,N B D F,P G K Q,N F I M,N E I M,P F K Q],[k A A D,k A A K,k B J I,k I M A,k I G L,k D D A,k D B A,k G J E,k G M G,k G R K,k E B S,k B D S,k D T R,k B D R,k K E G,k B T A,k K E F,k F S J,k G T D,k G D K]),
  ([P E F J,P I M O,P A B D,N D L M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K B M,k K D F,k K E D,k B I K,k A A J,k A A L,k B G D,k G O A,k J A R,k K D G,k E D I,k E F F,k E G E,k B O S,k F R F,k F Q S,k E D G,k E G Q,k J G B,k J B K,k E G O,k B B B,k B F B,k B K K,k B O J,k J B A,k J B B,k B O K,k F L G,k E S O,k F J S,k I E R,k G R F,k D B G,k G Q O,k K E I,k J E D,k J L A,k K E B,k I E D,k I E E,k I M T,k E B S,k D B A,k D D A,k G J E,k K E E,k F I L,k B E L,k I S F,k B E M]), ([P I M Q,P J K Q,N I L Q,P L S T,P D E F,N D L M,P D E J,P D F I,P D F J,P F J M],[k A A A,k A A G,k A A I,k A A M,k A A Q,k B I O,k J B B,k A A L,k F I A,k F O R,k J E D,k F J S,k B J T,k G L A,k F G M,k G R G,k F I L,k J L R,k I S D]),
  ([P E F G,N A L O,P D F J,P F J Q,P I M O,N D L O,P L S T,P B G L,N I M Q,P A B F,N B D I,P B E F,P B E G,P D E F,N D L M],[k A A D,k A A G,k A A Q,k B J I,k G E D,k A F S,k G M E,k D T R,k A B M,k E A O,k G R K,k E M A,k B S M,k J A D,k G D J,k G S M]), ([P I M O,N D L M,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K B M,k K D F,k K E D,k K E J,k B I K,k A A J,k A A L,k B G D,k J A R,k K D G,k E F F,k E G E,k D A T,k B O S,k F R F,k F Q S,k E D G,k E G Q,k J G B,k J B I,k J B K,k A G T,k E G O,k D O Q,k G M I,k B F B,k B K K,k B M Q,k B O J,k J B A,k J B B,k B O K,k E S M,k F Q D,k E S O,k F J S,k G Q O,k G R F,k K E A,k A O M,k B T E,k D D G,k D F F,k D B K,k G B R,k G L K,k G R G,k A B Q,k F J J,k D S I,k E E Q,k J F K,k K E K,k D O S,k D O I,k I G O,k I M A,k G T E,k I A R,k B S F,k B S J,k E J R,k G D K,k G D G,k G M K,k G M R,k F S E,k B R K,k B R O,k G I A,k G I E,k E K G,k I D A,k G I S,k G I T,k B T Q,k B S A,k A D M,k K E L,k A M R,k D M I,k E Q T,k I S K]),
  ([N D L M,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k J J I,k K B M,k K D F,k K E M,k A A J,k A A L,k B G D,k J A R,k K D G,k E B K,k B O S,k J G Q,k B G A,k J G B,k J B Q,k J B D,k E G E,k D J D,k E B Q,k J D K,k G G S,k J M M,k A J B,k D A T,k I E O]), ([P F G I,N A D E,P E F J,N I M O,P E F I,N E M Q,N F G J,N K Q R,N B D L,P G I L,P D F G],[k A A A,k A A B,k A A E,k A A G,k A A Q,k A A R,k J J I,k A O B,k G G F,k F F T,k B F S,k D I T,k E B K,k E E G,k E G J,k J D L,k E Q F,k I I M,k B R R,k D G B,k B F R,k A G M,k I E L,k A B I,k I T A,k F F R,k E K S,k E G E,k E D T,k A G G,k J D K,k I I O,k D F O,k D G M,k F S A,k G B I,k I A T,k E Q D]),
  ([P A B F,P E G L,P G I K,P E L M,P B F G,N A D E,N B E F],[k A A A,k A A B,k A A D,k A A E,k A A R,k F R Q,k A B K,k B F S,k E G J,k B F R,k E K S,k F E B,k A G E,k D F K]), ([P J K M,N I M O,N B D L,N B E F,P E F J,N L M Q,P E F I,P D L O,N B D F,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k F K F,k J A T,k E F I,k E G K,k A A J,k A A L,k E G J,k J G B,k B O Q,k B O S,k F J S,k J B D,k J B Q,k E E B,k D J D,k E B Q,k E E M,k E G E,k G F K,k G G S,k I D L,k I E O,k F K D,k J D K,k F F O,k E M L,k D B T,k K E Q,k D G A,k D T L,k K E R,k B R T,k G G J,k E B B,k I I Q,k I S M,k B T J,k E R B])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N I M O,N B E F,N L M Q,P E F J,N B D L,N B D F,P E F G,N K M Q,P E F I,P D L O,P I J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k K E S,k B G J,k F K E,k E F I,k E G J,k D J A,k E B L,k E E J,k E F R,k J F K,k G F K,k G G K,k I D L,k F K D,k B G Q,k D I A,k D B T,k E B A,k E D S,k I I B,k G G J,k F F R,k E M L,k B R T,k D G A,k K E R]), ([N F J K,N J K Q,N K M Q],[k A A A,k A A G,k A A I,k A A R,k E B Q,k E B L,k J G B,k J A R]),
  ([P E F J,P E L M,P G I K,P B F G,N A D E,P A B F,P F J K],[k A A B,k F A R,k I D L,k K E R]), ([P E F I,N E F J,P L O S,P B E G,P K M O,N F G I,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K E O,k B F S,k D T E,k J A R,k D A T,k E G J,k A M I,k F J R,k B F R,k F Q S,k A M J,k B I M,k F J Q,k F D I,k B J T,k E B D,k E A S,k F D K,k G K E,k J S G]),
  ([P E L M,N A D E,P K M O,P A B F,P B F G,P A B D,P L O S,N I K Q,P G I K,P L M S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A R,k F R Q,k K E O,k E K T,k B B L,k B F S,k A R E,k J A R,k F L G,k B M K,k E K B,k A R O,k D M G,k F E I,k B F R,k F L F,k I F E,k E F B,k A R M,k A O S,k F E B,k D A L,k E B L,k A Q R,k D F K,k F T Q,k K F B,k G G D,k F F J,k G Q D,k K F D,k I J O,k E G B,k D F D,k D O E,k B E T,k G F R,k E A L,k B F K,k B F Q,k E J K,k E L J,k D D S,k I L F,k E O E,k A Q M,k F R S,k G G E,k B R M]), ([N E F I,N E I J,N B D L,N K M Q,P K M O,P A B F,P B F G,P L O S,P L M S,N L M Q,N I K Q],[k A A A,k A A D,k A A E,k A A K,k A A R,k D O E,k E F B,k E F I,k D B G,k B M K,k A S K,k E L D,k A R Q,k A S B,k D M G,k A R M,k D F D,k G F R,k E A L,k B F L,k B F Q,k E L J,k I L F,k D R L,k G G E,k G K F,k B R M,k E O G,k F R S]),
  ([N A D E,N I K Q,P A B F,P K M O,P A B D,P B F G,P L M S,P L O S,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A R,k K E O,k F R Q,k E K T,k K F E,k B F S,k J A R,k B Q F,k B M K,k A M I,k E K B,k F J R,k D T F,k B F R,k B Q E,k B I M,k F J Q,k E F B,k I I F,k F E B,k E B D,k E B L,k E L D,k K F F,k D F K,k E L O,k E A I,k G F S,k K F D,k A B K,k I D L,k I I B,k J S Q,k E K M,k D I A,k J A A,k J B F]), ([P G I K,P K Q R,P B F G,P A B D,P A B F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K E O,k E K T,k F O M,k J F R,k J A Q,k E G J,k J G B,k A M I,k F J R,k D T E,k D T F,k E K B,k J F T,k A M J,k B I M,k J A R,k F J Q,k F Q S,k K F G,k E B D,k D J A,k E B L,k G F K,k E L O,k A B S,k E M L,k E M M,k D G S,k E Q B,k I I F,k E G G,k K F F,k I F K,k E M G,k D A T]),
  ([P K Q R,P B F G,P A B D,P A B F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K E O,k K F I,k A A J,k B Q F,k E G J,k J G B,k A M I,k F J R,k E D S,k B Q E,k B I M,k J A R,k F J Q,k B G Q,k A L Q,k E B D,k E E A,k D A L,k D J A,k F J K,k E L A,k D J G,k D T K,k I J R,k F L D,k J B J,k J B M,k J E B,k D B I,k E O T,k I B Q,k E L M,k G A J,k D G Q,k E A L,k B F J,k F I S,k B F O,k G A A,k G F O,k E O L,k E J L,k G Q B,k G Q E,k J A L,k D D E,k D S B,k E I A,k I Q F]), ([N G I K,P K M O,P B F G,P A B F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k A A R,k J J I,k K E O,k K F J,k J A R,k E D S,k E G J,k F J R,k B L O,k B G Q,k A M J,k B I M,k B M D,k B K E,k D J B,k E E K,k A L Q,k E B D,k E E A,k J B A,k E G E,k E L B,k F J K,k E L A,k E G D,k A R M,k D J G,k D T L,k J G R,k J D A,k J D E,k A M L,k E Q B,k K B O,k A M Q,k G A J,k G A K,k D D E,k E K J,k E A M,k D G Q,k F J A,k G Q E,k G F O,k A F K]),
  ([P L O S,P K M O,P A B F,P A B D,P B F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K E O,k K F J,k K F K,k J A R,k A A L,k B M J,k E G J,k F J R,k B L O,k B B K,k E K T,k A M J,k B I M,k B M D,k D A M,k D J B,k E L B,k D J G,k A L T,k A L Q,k E B D,k J B A,k G F K,k A R M,k F J M,k F J K,k E G D,k J G R,k E Q B,k K B O,k A B S,k G A J,k G A K,k D D E,k K F G,k E A L,k E A M,k D G Q,k B I F,k B F L,k F J A,k B G Q,k B F Q,k G A A,k G Q E,k E O M]), ([P I K Q,P D F I,N B D L,P K M O,P G I K,N I K R,N L M Q,N E O Q,N K M Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A R,k I S M,k I I S,k B I A,k B L J,k J A R,k E G J,k B T J,k F G L,k F I K,k B M F,k E B L,k E R B,k D O F,k B S M,k E B E,k I D L,k E O G,k D A T,k G K E]),
  ([N E F J,N A D G,P E F G,N F I J,N B E I,P F I K],[k A A A,k A A B,k A A K,k A O G,k B F S,k D A T,k B R M,k B F R,k F R S,k F D I,k D F D]), ([P E F J,P G I K,P B F G,P A B F,P F J K,P D E L,N L M Q,P F J Q],[k A A E,k A A R,k I I B,k E G J,k K F B,k E M L]),
  ([P E F I,P K M O,N B D L,N K Q R,P G I K,N I K R,N L M Q,N E O Q,N K M Q,P D E F,P D E I],[k A A E,k A I B,k E F I,k K F M,k F D I,k E B B]), ([P E I K,P G L M,P E F G,N F I J,N E F J,P F I K,N B D L],[k A A A,k A A B,k A A E,k A A K,k A A R,k A O G,k B F S,k E G J,k D B G,k B F R,k G G E,k G K F,k K F O,k E O G])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P K M O,P B F G,P A B D,P A B F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K E O,k K F J,k K F K,k K F L,k J A Q,k J A R,k A A L,k B Q F,k E G J,k F J R,k B L O,k B B K,k E K T,k J F S,k A M J,k E K A,k B K E,k D J B,k E B M,k E L B,k D J G,k D M G,k B K J,k E G E,k G F K,k E L O,k A R M,k J D E,k A J D,k D I A,k F F Q,k K F Q,k A O G,k D A T,k D B G,k K F R,k D F D,k D O F,k G F R,k E A L,k K F S,k D R L,k F G L,k I L F,k D D E,k E G T]), ([P F I K,N E F J,P B F G,P A B F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K E O,k K F J,k K F T,k A S K,k D A T,k A A L,k E G J,k F J R,k E F E,k E F K,k E L O,k J G Q,k B I M,k E K A,k G O M,k B M D,k E L E,k F D J,k A G I,k J B A,k A F R,k A R Q,k A R M,k B K K,k E G D,k D M G,k D F D,k E G E,k G F R,k E A L,k E A M,k K F S,k B F F,k D R O,k E L I,k I O B,k I L O,k F J B,k J A O,k G M A,k E L K,k D D E,k I Q E,k I Q K,k E I S,k D E L,k G S I]),
  ([N E F I,N F I K,P A J K,N F I J,P D F G,P A B D,P K R S,P E F G,P O S T],[k A A B,k A A E,k A A G,k A A I,k A A Q,k A A R,k D F E,k D O F,k K E O,k E G J,k J D E,k J D K,k F J R,k B I M,k E K A,k B M I,k B M D,k A L Q,k G F R,k K B O,k F J K,k E A L,k E A M,k D D E,k D O I,k B F L,k F J A,k G Q E,k B F Q,k G A A,k E O M]), ([N I K R,P I K Q,P A B F,P D L M,P D G I,N F I K,N F G I],[k A A E,k A A G,k A A I,k A A Q,k A A R,k D G M,k D T L,k F J R,k E G J,k I B B,k B I M,k E Q D,k E B D,k A D K,k G A K]),
  ([N E F J,P B F G,P A B D,P A B F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k J J I,k K E O,k K F J,k K F T,k K G A,k D A T,k E G J,k F J R,k E G Q,k A S L,k E B B,k A M J,k B I M,k E K A,k B M D,k E B D,k E E A,k J B A,k E L A,k B K K,k D A Q,k D J G,k D M G,k E G E,k K G B,k G K E,k A F G,k D D S,k K G D,k J D E,k E Q B,k F J A,k G A J,k E A M]), ([P B F G,P A B F,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k J J I,k K E O,k K F J,k K F T,k K G E,k E G J,k F J R,k E F R,k E G Q,k B I M,k E E A,k J B A,k E L A,k B K K,k D J D,k E B Q,k B K J,k E G E,k G F K,k E L O,k I E O,k D I A,k A R J,k K F Q,k F F L,k D T L,k J D E]),
  ([N K Q R,P L O S,P E F J,N L O Q,P D E L,N B F J,N J K R,N J K Q],[k A A Q,k A A R,k B K J,k E G D,k D I A,k J G R,k I I G,k F F L]), ([N K R S,N J K Q],[k A A G,k J J I,k B M A,k E G E,k J F F,k B K I]),
  ([P A B F,N A D E,N I K R,P E F I,N K Q R,P E F G,P E I M,P I M O,N B E F,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A Q,k A B K,k K E M,k K G F,k B F S,k B I K,k E K R,k F J R,k D G A,k B F R,k D F O,k E B D,k J B A,k F J T,k D A Q,k E D T,k F T Q,k A J A,k F F O,k I I O,k D G M,k F S A,k G A K,k I A T,k A D K,k E Q D]), ([P E F J,N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K E O,k B F S,k B L O,k E G J,k F J R,k B F R,k B L Q,k A M J,k B I M,k E K A,k J A S,k B M D,k A L Q,k E E A,k J B A,k G G O,k E B R,k F J K,k B K F,k B K K,k D J D,k E B Q,k E E M,k K G I,k G F T,k D I O,k B K J,k G F K,k F D O,k G G K,k I D L,k A E F,k A J A,k D A R,k D A S,k D I A,k K G G,k F F O,k F K D,k F K E,k K E T,k I G K,k I I B,k J D E,k E M L,k K G J,k B R R,k B R T,k G G F,k G G J,k D T L,k E B B,k I I Q,k I S M,k B T J,k E R B]),
  ([N I K R,P A B E,P E I L,P I K Q,N G M Q,P D L O,P D G I,N E O Q,N F G I],[k A A D,k A A G,k A A K,k A A Q,k D T L,k A A S,k I B B,k I I S,k K E O,k E Q D,k D F K,k A D K,k G B G,k G A I,k I G G,k D F O]), ([P B F G,N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K E O,k K G F,k K G K,k B F S,k A A L,k E G J,k F J R,k A A T,k D A T,k B F R,k A M J,k B I M,k E K A,k J A S,k B M D,k E F B,k A B R,k A L Q,k D R R,k E B D,k E E A,k J B A,k E E O,k G G I,k F J K,k G G F,k D A Q,k E G D,k K G I,k G G G,k B S J,k D M G,k D T R,k F T Q,k J G R,k A R M,k A G O,k A J D,k B R T,k F F Q,k G G J,k E B B,k K G B,k G F S,k G K E,k B R I,k A F G,k A L E,k D D S,k F J B,k K G L,k J D E,k J D K,k E Q B,k F J A,k F E F,k D R I,k D F K,k G A G]),
  ([P F G J,P I M O,P D G I,N I M Q,P O S T,P D E G,P A J K,P L O S,P L M S,P G J Q,N L O Q,N L M Q],[k A A B,k A A I,k I M L,k E E B,k B B J,k F I G,k B B I,k F T S,k G J S,k E O D,k D Q O,k G O T]), ([P G I M,N B D O,N F G J,P I M O,P D G I,P F G I],[k G O T,k F G D,k A F E,k D B T]),
  ([P I K R,P O S T,P F G I,N E F G,P A J K,P G J Q,P A B D,P F G L,P D E L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A R,k K E O,k E G J,k F J R,k A M J,k B I M,k E K A,k B M D,k A L Q,k E E A,k J B A,k F J K,k K G I,k J D A,k J D E,k J D K,k A M L,k E Q B,k F F L,k F M G,k A M Q,k A B S,k I I I,k D A I,k E K J,k B S E,k A D G,k B S M,k K G O,k D F A,k K G Q,k D Q O,k G G B,k G J S,k B R K,k F I G,k G A F,k D Q D]), ([P E G I,P F M O,N F I J,P B E F,N I K R,N B D L,P D L M,N K Q R,N E G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k B F S,k D B D,k F J R,k E G J,k B F R,k B I M,k F E B,k D R R,k E B D,k E E A,k E D T,k G F S,k G G B,k G J S,k D O F,k B R K,k A F B,k A K M,k E K L,k D D E,k F I I,k I B A,k I G D,k E Q D,k D F O,k A D K,k G A I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P I M O,N F G J,N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k K E M,k K G K,k K G M,k B F S,k A R M,k B I K,k B I L,k F J R,k A M T,k D A T,k D G A,k D G D,k B F R,k A O G,k A L Q,k E K A,k G O M,k B I R,k B M D,k E B D,k E E A,k J B A,k D B G,k E J R,k F J K,k B J B,k A R S,k F B S,k D A Q,k E G D,k A I O,k D F A,k J G R,k G F S,k K G R,k D O I,k D O K,k B I G,k D E L,k A S A,k A T M,k F M J,k K G S,k D Q K,k D Q Q,k D Q R,k F F R,k B D Q,k I M F,k B S I,k E M S,k G K A,k G K D,k D R O,k D D S,k G S Q,k E J J]), ([P G I K,N F G J,N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K E O,k K G K,k K G M,k K G T,k B F S,k A R M,k A A J,k A A L,k E G J,k D G A,k E B K,k B F R,k A O G,k B O S,k J G Q,k E K A,k G O M,k A S A,k F F R,k D B G,k J B Q,k A F R,k F M J,k D B T,k E G E,k A F B,k F L L,k G K A,k G K D,k D E L,k D R O,k D D S,k G S Q,k I S Q,k E J J]),
  ([N F G J,N K Q R,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k J J I,k K E O,k K G K,k K G M,k K G T,k K I A,k A R M,k A A J,k A A L,k E G J,k A M T,k D A T,k D G A,k E B K,k E E G,k E D T,k B O S,k J G Q,k B I M,k E K A,k F B T,k J B Q,k A T E,k D F A,k E G E,k G F S,k J D K,k D O F,k D Q K,k I O B,k K G S]), ([P E G I,P I K Q,N I K R,P B E F,P F M O,P F L M,P D L M,N E G J,N B D L,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k B B D,k K G S,k D B D,k A A L,k E G J,k F G J,k F O G,k E E B,k G G B,k G J S,k B R K,k A K M,k E M S,k E K L,k F I I,k F S B,k I G D,k D F O]),
  ([P I K Q,N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K E O,k K G K,k K G M,k K I B,k A A L,k B L O,k E G J,k F J R,k D A T,k D G A,k A O A,k J G Q,k B L Q,k B I M,k E K A,k G O M,k B I A,k E B D,k J B A,k A F R,k A R S,k B K A,k B K K,k D A Q,k D J D,k E E M,k E G D,k D O Q,k B K J,k G F K,k G G M,k J G R,k A S F,k D I L,k F M J,k I M G,k I M S,k K G R,k F D R,k D E L,k G F Q,k I D I,k G S Q,k K I D,k D Q K,k I O E,k I S Q,k F I I,k E J J,k G L R,k D D S]), ([N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k K E O,k K G K,k K G M,k K I E,k B F S,k E G J,k F J R,k D A T,k D G A,k B I J,k D R O,k E D T,k B F R,k E K A,k B I G,k F F R,k G G E,k G G L,k D I J,k I M F,k F D R,k I D G,k I D J,k D F K,k B R M,k D B G,k F R R,k G K A,k E M S]),
  ([P F G J,P B E G,N E I J,N L M Q,N B D L,P L O S,N K M Q,P K M O,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A K,k B B L,k A R O,k E F B,k E F I,k D B G,k A S D,k F G E,k F L K,k G G D,k D R L,k D R D,k G G E,k G K A,k I L K,k B R M,k E M T,k F R R]), ([N F G I,N E G I,P A B D,N I K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A R,k K E O,k K I F,k D Q J,k B F S,k A R O,k D F K,k D G A,k J A Q,k E G J,k A M I,k F Q Q,k J G B,k B F R,k A R M,k K F I,k J F T,k E K A,k F J Q,k B R T,k K F A,k G G J,k D O E,k E A S,k K F D,k J S Q]),
  ([N E G I,N I K Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k D Q J,k K E O,k K I F,k K I I,k B F S,k A O T,k D F K,k J A Q,k E G J,k A M I,k F J R,k J G B,k B F R,k A O S,k J F T,k E K A,k F J Q,k F L K,k F F R,k D B G,k K I G,k D R L,k D B T,k G K A,k A F B]), ([P G I K,P F G I,N L O Q,P L O S,N I M Q,P E G I,N B D L],[k A A A,k A A B,k A A G,k A A K,k A A R,k B F S,k B F R,k F J T,k G G L,k I D G,k D A R,k D I I,k F D S,k I L I,k I M K,k J D L,k D I J]),
  ([N D E I,P D E F,P L O S,P K M O,P I K M,N B D F],[k A A A,k A A B,k A A K,k A G T,k D B G,k D D F,k I D J,k I L M,k F D S]), ([N F L O,P F G J,N B G J,P G J M,N L O Q],[k A A G,k A A R,k I L J,k I M L,k J F K,k D I L]),
  ([P F G J,P I K M,N B E G,N I K Q,P G J K,P E I L,P L O S,P D F L,N B G J,P G J M,N L O Q,P K M O,N B D F],[k A A B,k A A K,k K I M,k F K D,k E M T,k D A R,k F D S,k K I L,k A O K,k I D I,k F E Q,k D O E,k B R K,k D F M,k F G L,k F S B]), ([P F G I,N I K Q,P L O S,P K M O,P G I L,P D L O,P F I L,N B D L,N B F J,P E I L,P G J M,P D I K,N K M Q,N I M Q,P E G I,N G K Q,N G M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k G G F,k G G B,k J A R,k A A L,k B Q F,k D G E,k D G F,k B E G,k D J A,k F J S,k B Q E,k G G M,k G F K,k K I K,k J K I,k E D Q,k A F B,k F J G,k K I O,k A R L,k B R R,k D B T,k D G D,k D D E,k F G G,k F G L,k I T D,k D G L,k D O E,k D I A,k G A K,k G F S,k E Q B,k D F A,k E F G,k F B S,k I F G,k D A T,k E M M,k I G I,k F S A,k F E Q]),
  ([N I K Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K E O,k K I F,k K I J,k B F S,k J B E,k J A Q,k E G J,k A M I,k F J R,k F Q Q,k J G B,k B F R,k B G O,k J G A,k J F T,k A M J,k B I M,k E K A,k G O M,k F J Q,k J A R,k B I Q,k B O M,k D R R,k E B D,k E E A,k A F R,k B K A,k K F A,k E E J,k F Q I,k A Q B,k G G B,k D E K,k G G K,k G G M,k B L G,k A E J,k D I K,k F K R,k D D S,k B F I,k A L B,k F I Q,k K I Q,k A J J,k D G A,k D T K,k F G J,k K F J,k F I K,k B R T,k E A S,k G G J]), ([P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K E O,k K I F,k K I R,k A A J,k B Q F,k E G J,k A M I,k F J R,k B M B,k F Q Q,k J G B,k B I I,k F L D,k F M S,k J B M,k J E B,k J E J,k B Q E,k A M J,k B I M,k G O M,k F J Q,k J D J,k J A R,k D B I,k A S L,k B M G,k A M O,k E Q A,k I B L,k A L Q,k D R R,k E B D,k E E A,k B K A,k K F A,k D J A,k E E J,k A I O,k A M M,k F J K,k E M K,k F E T,k G A M,k G A O,k F F K,k E K I,k K B K,k D A A,k D A G,k E G G,k I F K,k I F O,k B S D,k B S E,k F D K,k F E D,k D O I,k D Q O,k G I I,k B R T,k K F J,k D G A,k F L Q,k I L I,k B I D,k E L R,k F I F,k E G A,k D I D,k G F M,k I S A,k E J A])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N B D L,N J K M],[k A A B,k A A E,k A A G,k A A Q,k K I S,k B R E,k F T O,k A M I,k D A L,k F J Q]), ([N F I L,N D I J,N J K Q,N I L R,P J K O,P I L S,P B E G,N I K M,P I K O,P B E F,P G M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K I S,k B G S,k B G L,k E B E,k I K T,k I L A,k I L B,k A A L,k I O J,k B Q G,k B R B,k J A R,k E A S,k D O M,k E S O,k F B R,k J G D,k G E J,k G D S,k G I L,k F B K,k G L E,k D Q I,k B T G,k F A T,k I S E,k I S T,k E A A,k D M O,k F T B]),
  ([P K M Q,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K I S,k B F S,k J A Q,k A A J,k B L Q,k B Q F,k F L F,k F Q L,k F R B,k J G D,k A A S,k B Q G,k B Q I,k B Q J,k B Q K,k B Q M,k B F R,k J F O,k B L O,k B Q E,k J F Q,k F J D,k F M K,k F Q J,k J D O,k J E I,k F F B,k F F O,k F E M,k F Q Q,k B O A,k B R B,k K B K,k A R A,k B T M,k D S F,k B R Q,k D R M,k E T R,k D T D,k E F G,k F Q M,k B S Q,k G L E,k G L F,k G O K,k A G D,k A G F,k E O O,k K J A,k F A O,k D M T,k D O D,k F Q S,k F B J,k I Q D,k D S K,k B R T,k G E I,k J G G,k A D M,k D Q S,k I S E,k I T T,k E Q R,k D Q I,k F L J,k D G A,k E L F,k E L K,k I K O,k J A M]), ([P E F G,P A E F,P L O S,P J M O,P F J M,P D G L,P G L S],[k K I S,k E Q J,k F R O,k I K R,k E T O]),
  ([P F G I,P L O S,P D F L,P G I M,P I M O,P G I K],[k K I S,k F G D,k I L I,k B Q O,k E T E]), ([P I L S,N E F I,P F J M,P D G L,P D F L,P G I M,P G I K,P E I L,N E G I],[k A A D,k A A I,k A A K,k A A R,k K I S,k I J M,k B J D,k B J E,k B Q J,k B D K,k B J J,k F E T,k B J K,k K B K,k K J E,k E G G,k A R O,k D M G,k A R M,k K J D,k B T B]),
  ([N O S T,N D G K,P L O S,P E F G,P F J M,P D G L,P A E F,N J Q R,N J K Q],[k A A G,k A A K,k A A Q,k A A R,k K I S,k E G G,k J G R,k B Q K,k K J D,k D S L,k E G D,k G S K,k J A B]), ([P F G L,N I K O,P I J R,P K M O,P B D K,P O S T,P L O S,P E F G,P A E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k J J I,k K I S,k B O L,k A O E,k E Q K,k G A B,k B F S,k D R M,k E D S,k B Q J,k B Q K,k B O K,k F T M,k E M D,k B F R,k E Q E,k K J B,k G I O,k A Q L,k B D B,k D T F,k G T L,k F E T,k B D A,k J D S,k E Q G,k A R D,k E A J,k D S M,k J A I,k J B S]),
  ([N F G I,P L O S,P I J R,P F I M,P K M O,P E I K,N J Q R,P D I K,P G I K,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K I S,k A Q J,k B B L,k B F S,k A R O,k D M G,k D T E,k J A R,k A A L,k B L A,k A A S,k B Q J,k B Q K,k B E D,k B F R,k A R M,k A S M,k F Q S,k K I T,k E G I,k B R G,k F E Q,k G K G,k B E B,k B T B,k B J T,k K J B,k F A K,k F R O,k D I Q,k E A I,k E T I,k E T K,k E T O,k E T L,k B S M,k A L A,k K J G,k B R B,k B O L,k F A I,k A F M,k B O K,k G Q M,k E O J,k K J I,k J A A,k E A M,k I K Q,k F B R,k J D I,k G I O,k D S M,k I B G]), ([P L O S,P G I M,N E G I,P K M O,P G I K,P F I K,P F I M,P E I K,P D I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k J J I,k K I S,k A Q J,k B F S,k B B O,k B T J,k D Q F,k D Q G,k J A R,k A A L,k B Q G,k B Q K,k B F R,k A S M,k K I T,k G K B,k G K G,k A Q L,k F D I,k K J B,k K J F,k J D S,k K J J,k A R Q,k F F R,k K J E,k B Q O,k J D I,k J D L,k E T E,k D S M,k D Q R,k I L K,k A R D,k I M K,k D R D,k G T L,k F B R,k F T E,k G I O]),
  ([P F G I,N L M Q,P D F L,P G I Q,P G I K],[k A A E,k A A R,k K I S,k I M F,k E F I,k E G J,k F F R,k E T D,k B Q O]), ([N I K M,N E G I,P K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k J J I,k K I S,k D Q I,k B F S,k A O T,k D Q E,k D Q G,k D Q M,k J A R,k E G J,k A A S,k B Q G,k B Q J,k B Q K,k B F R,k A O S,k F Q S,k K I T,k B D A,k B R M,k B J T,k K J B,k K G I,k B I A,k D L K,k D R L,k E A S,k B G T,k G K A,k G K F,k F D I,k D Q O,k A G A,k D O I,k K J K,k J D D,k J D F,k J G K,k D S M,k D Q R,k K J L,k A R O,k D M G,k A R M,k F A K,k B T B,k E A I,k F R O,k E T L,k E T M,k I B D,k E A L,k I T L,k E Q I]),
  ([P G I K,P I K M,P K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K I S,k F I K,k F L K,k I S J,k J A R,k F O K,k E G J,k B Q G,k B Q K,k B S M,k D M G,k D S D,k F D E,k G K G,k E O G,k E O I,k E A L,k J G K]), ([N O S T,P G I L,P G J M,P D G I,P B D L,P I K Q,N J K Q],[k A A G,k A A I,k A A K,k A A Q,k A A R,k K I S,k A A J,k E G G,k J G R,k E G D,k J B M,k J E B,k F A G,k E T J,k G R L,k B Q T]),
  ([N E G I,P K M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A Q,k K I S,k K J M,k A O T,k D Q E,k D Q M,k J A R,k B Q K,k B G R,k F R B,k K J O,k F Q S,k K I T,k B G Q,k B K B,k D S D,k D Q J,k D Q K,k D R A,k K G I,k G J O,k J D E,k K J Q,k B O L,k F A I,k B O K,k G R K,k F I L,k D Q O,k J E D]), ([P G I L,P G J R,P K M O,P F G O,N J Q R,P L O S,P O S T,P A E F,P F G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k J J I,k K I S,k K J R,k B E R,k A R T,k B F S,k J A R,k B Q G,k B Q I,k B Q K,k B F R,k K I T,k F E D,k F E E,k G J S,k F E B,k F A I,k K J B,k J E D,k F I G,k E D S,k G Q G,k D S D,k E B L,k E D Q,k B G Q,k J F A,k D M G,k E Q M,k G R R,k I L M,k D O S,k B R D,k G J K,k G R F,k D O I,k G A D,k G Q I,k E M D,k G I M,k G T A,k G T E,k G T G,k A R D,k B Q R,k B Q T,k D S M,k E S Q,k I T J,k G J I,k G I K,k I L G,k D L F])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N J Q R,P L O S,P K M O,P O S T,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k J J I,k K I S,k K J R,k B O L,k B F S,k J A R,k A A L,k B Q I,k B Q K,k B Q L,k B O K,k B F R,k K I T,k F E B,k F A I,k K J B,k E D S,k G Q S,k D S D,k E D Q,k E E J,k B G Q,k I G S,k G K B,k G K K,k I D E,k G R R,k F E I,k F I G,k B R D,k D R B,k I L M,k E T T,k G J K,k J E D,k J E E,k G R F,k B D T,k I L T,k D M Q,k B S T,k D M K,k K J S,k E E B,k I T E,k F B R,k D S M,k G I M,k A R D,k G T A]), ([P L O S,N E F G,P K M O,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I S,k K J R,k K J T,k B F S,k J A R,k B Q I,k B Q K,k J F K,k B F R,k K I T,k F E B,k F A I,k K J B,k E D S,k G Q R,k B K B,k D S D,k E E J,k B K A,k G Q Q,k F E I,k B T O,k J F E,k D R A,k A D M,k J F A,k I S F,k E Q S]),
  ([P F G J,N L M Q,P G J K,P D F L,P G J Q],[k A A B,k A A E,k A A R,k K I S,k I M G,k F G E,k E G J,k B Q O,k E T D]), ([N E F G,P O S T,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k J J I,k K I S,k K J R,k K K A,k B F S,k D M G,k J A Q,k J A R,k A A J,k B Q F,k B Q I,k B Q K,k E E D,k J G K,k B F R,k J F T,k B O I,k J F S,k G J S,k F E B,k J B K,k E E J,k E D Q,k B K J,k E G E,k F E I,k J D E,k D R B,k B D G,k K K B,k A R L,k B S T,k D M K,k B B S,k J D D,k D S M,k I B E,k E T S,k B R B,k F R T,k A J S,k D O F,k A J T,k F G L]),
  ([N F G I,P E G I,N G I M],[k A A G,k A A I,k A A K,k A A Q,k K I S,k D T R,k D T O,k B Q I,k J E D,k F E D]), ([N F G J,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J M T,k K I S,k K J R,k B F S,k A R M,k J A R,k B Q F,k A A S,k B Q G,k B Q I,k B Q J,k B Q K,k B F R,k B J R,k E A A,k K I T,k A I K,k F E B,k E A D,k F E I,k K J B,k E D S,k B E B,k B R K,k B K B,k E D Q,k B G Q,k B K A,k F B B,k D R A,k K K E,k J R T,k B S T,k D M J,k K K D,k B Q B,k E G G,k J G R,k E E I,k I S F,k B J O,k F A T,k K J Q,k F B D,k B B Q,k J D S,k D S L,k G S S,k E T S,k B R B,k F R T,k A J S,k D O E,k A J T,k F G L]),
  ([P K M O],[k A A A,k A A B,k A A I,k A A K,k A A R,k K I S,k K K F,k J A R,k B Q G,k B Q I,k B Q K,k K I T,k K J B,k B K B,k D S D,k E E J,k B K A,k G K B,k F D A,k F E I,k F G E,k K K D,k D R A,k B Q O,k E F M,k E G G,k E T E,k I L J]), ([P L O S,P D F L,P F G J,N E F G],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K I S,k K K G,k A R O,k A A L,k E G J,k A A S,k B Q I,k B Q K,k B Q L,k D S R,k E D G,k E F E,k E F K,k E F R,k E G Q,k J G B,k J G Q,k B I M,k B R F,k B O L,k F I G,k G L I,k B O K,k B B F,k I K K,k I K L,k I K M,k E D T,k E E M,k B G E,k J B A,k J B B,k J B D,k F B Q,k F J R,k F B R,k G I F,k G I G,k G M L,k G O A,k D Q A,k D R F,k B R B,k E T T,k G I M,k J D S,k J E D,k G T A,k G T B,k G T F,k G T I,k A R D,k A R I,k B Q S,k B R A,k D S M,k D S S,k E T F,k G E K,k J D Q,k I Q O,k D L D,k B E I,k G E G,k D J J,k G I Q,k I M A]),
  ([P D F L,N E F G,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K I S,k K K G,k K K I,k A A J,k A A L,k B Q I,k J G B,k J G K,k B O I,k J G L,k J B K,k J B B,k B K J,k E E M,k F E I,k K K B,k D R B]), ([N D F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K I S,k K K G,k E G J,k B Q K,k B Q L,k D S R,k J G B,k B I M,k G K B,k G K Q,k D S G,k F O F,k J B A]),
  ([P F G J,N B I J,P B E F,P L O S],[k K K K,k G E L,k K K I]), ([P J K Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K I S,k K K G,k K K K,k B G F,k F Q Q,k J B B,k B K G,k A A L,k E G J,k A A S,k B Q G,k B Q I,k B Q L,k D S R,k E D G,k E F E,k E G Q,k E S O,k F B R,k F I E,k F J S,k F Q E,k J G L,k J G Q,k B I M,k G I R,k A M J,k G R O,k B F G,k B O L,k J B D,k G L I,k G M I,k G M L,k B R B,k G L B,k B O K,k B R J,k D R F,k G I M,k E T T,k K K L,k J D S,k J E D,k E A G,k G T B,k G T I,k G T J,k G T G,k A R I,k B R A,k D S S,k E T Q,k J D Q,k J A D,k B S R,k D L D,k A D E,k I S K,k I S R,k E O F,k I L I,k G J E,k B T S,k D O O,k G D M,k I L Q]),
  ([N B D G,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K I S,k K K G,k K K M,k B F S,k D D S,k E G J,k A A S,k B Q G,k B Q I,k B Q K,k F R O,k B L I,k E F R,k E G Q,k J G B,k K G I,k B F R,k B I M,k A G Q,k K F A,k D A Q,k D S G,k E E M,k A J G,k F D O,k F T O,k G B D,k G M O,k I S D,k F G J,k B R I,k F A J,k A M J,k F B S,k B T B,k F A I,k F A M,k J D E,k E B B,k D T L,k I B B]), ([P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K I S,k K K G,k K K M,k K K O,k B F S,k E G J,k A A S,k B Q G,k B Q K,k B L I,k E F E,k E F R,k E G Q,k J G B,k K G I,k B F R,k B I M,k K F A,k F D D,k D A Q,k D S G,k E E M,k F D O,k E A K,k F T O,k G K G,k G M O,k I S D,k B R I,k E T M,k A M J,k F B S,k I K D,k F A I,k D T G,k F A L,k J D E,k J D D,k I T L,k D T L,k D S M,k E T I,k I B D,k B S M,k G J B,k G B F,k E M E]),
  ([P G I K],[k A A D,k A A E,k A A R,k K K G,k K K K,k K K Q,k E G J,k E F K,k D M G,k K K J,k F F S,k I K K,k B S I,k E M S]), ([P E F I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k J J I,k K I S,k K K G,k K K K,k K K M,k K K Q,k K K R,k A A L,k B Q F,k E G J,k B Q K,k B L I,k E F R,k E G Q,k J G B,k K G I,k A M S,k K K J,k B Q E,k B I M,k K F A,k D A Q,k D S G,k E D T,k B S T,k D M K,k I K G,k F T O,k G M O,k F R T,k A O L,k G A L,k A M J,k F A F,k E Q O,k G D A,k E Q B,k I O L,k E M F,k J D E,k B B S,k G J D,k J D D,k I B E,k D S M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A R,k K I S,k K K G,k K K K,k K K M,k K K Q,k K K R,k K K S,k E G J,k B Q K,k E F R,k E G Q,k J G B,k K G I,k D M G,k K K J,k D A Q,k D S G,k E D T,k A R L,k F T O,k G B D,k G M O,k F A J,k A M J,k F A E,k F A I,k J D E,k D O F,k I B A,k I M J,k B S K,k E M S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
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
  have he11 : EvalCl fn [N M Q R,N J K M] := by by_contra hne; exact p11 ⟨(by cases hv : fn 10 12 13 <;> first | rfl | exact absurd ⟨N M Q R, by simp, hv⟩ hne), (by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [N M Q R] := ⟨N M Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 12 13 <;> first | rfl | exact absurd hv p12⟩
  have he13 : EvalCl fn [P M O S] := ⟨P M O S, List.Mem.head _, p13⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3.main
