import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2852 original clauses, 651
learned clauses, 21888 unit-propagation hints, max 104 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [N K O R], [P I L S], [P D F G]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F,
  .m3T A B D G, .m1F A B E F, .m3F A B E F, .m1T A B E I, .m3F A B E I, .m1F A B E K, .m2F A B E L, .m1T A B F G,
  .m2T A B F G, .m3T A B F G, .m1F A B F I, .m3T A B F I, .m3F A B F L, .m3T A B F L, .m1F A B L M, .m2F A D E F,
  .m2T A D E F, .m3T A D E F, .m1T A D E G, .m1T A D E I, .m3T A D E I, .m2F A D E K, .m3F A D E L, .m1T A D F G
]
private def sp1 : List (OrigSpec) := [
  .m3T A D F G, .m1F A D F I, .m3T A D F I, .m3F A D F K, .m1F A D G I, .m3F A E F I, .m3F A E F K, .m3F A E G I,
  .m3F A E I L, .m2F A E L M, .m3F A E L M, .m3F A F G I, .m3F A F G L, .m3F A F I K, .m3F A F I L, .m3T A J K M,
  .m3T A J K O, .m1F B D E F, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m1F B D E K,
  .m2F B D E K, .m1F B D E L, .m2F B D E L, .m3F B D E L, .m1T B D F G, .m2T B D F G, .m3T B D F G, .m1F B D F I
]
private def sp2 : List (OrigSpec) := [
  .m1T B D F I, .m2F B D F I, .m2T B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F K, .m1F B D F L, .m2F B D F L,
  .m1F B D G I, .m2F B D G I, .m3F B D G K, .m1T B D I J, .m1T B D I M, .m3T B D I M, .m3T B D J L, .m1T B D K M,
  .m3T B D K M, .m1F B E F G, .m1F B E F I, .m1T B E F I, .m2F B E F I, .m2T B E F I, .m3F B E F I, .m3T B E F I,
  .m1F B E F J, .m1T B E F L, .m2F B E F L, .m2T B E F L, .m3F B E F L, .m3T B E F L, .m1F B E G L, .m3F B E G L
]
private def sp3 : List (OrigSpec) := [
  .m3T B E G L, .m1F B E G M, .m1F B E I L, .m3F B E I L, .m3T B E I L, .m2T B E I M, .m3T B E I M, .m2T B E K M,
  .m3T B E K M, .m2F B E L M, .m3F B E L M, .m3T B E L M, .m1T B E L O, .m1F B F G I, .m2F B F G I, .m3F B F G I,
  .m3F B F G L, .m2T B F I K, .m3F B F I K, .m3F B F I L, .m3T B F J L, .m3F B F K L, .m2F B F L M, .m3F B F L M,
  .m3T B I J O, .m2T B I L O, .m3T B J K M, .m3F B L M Q, .m1T D E F G, .m2F D E F G, .m3F D E F G, .m3T D E F G
]
private def sp4 : List (OrigSpec) := [
  .m1F D E F I, .m1T D E F I, .m2F D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m3F D E F J,
  .m1T D E F K, .m1F D E F L, .m1T D E F L, .m2F D E F L, .m2T D E F L, .m3F D E F L, .m3T D E F L, .m1T D E F M,
  .m3F D E F S, .m2T D E G I, .m1T D E G J, .m2T D E G J, .m3T D E G J, .m1F D E G L, .m3F D E G L, .m1F D E G M,
  .m1T D E G M, .m2T D E G M, .m3T D E G M, .m2T D E G O, .m2F D E I J, .m2T D E I J, .m3T D E I J, .m2F D E I K
]
private def sp5 : List (OrigSpec) := [
  .m1F D E I L, .m2F D E I L, .m3F D E I L, .m1T D E I M, .m2T D E I M, .m3F D E J K, .m1T D E J M, .m2T D E J M,
  .m3T D E J M, .m3T D E J O, .m1F D E K L, .m3F D E K L, .m1T D E K M, .m3T D E K M, .m1T D E L M, .m2T D E L M,
  .m3T D E L M, .m3T D E M O, .m3F D E Q S, .m1T D F G I, .m3T D F G I, .m1T D F G J, .m2T D F G J, .m3T D F G J,
  .m3T D F G K, .m2T D F G M, .m3T D F G M, .m2T D F G O, .m3T D F G O, .m2T D F I J, .m3T D F I J, .m2F D F I K
]
private def sp6 : List (OrigSpec) := [
  .m3F D F I K, .m3T D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m3T D F I L, .m1T D F I M, .m3T D F I M,
  .m2F D F J K, .m1F D F J L, .m3T D F J M, .m2T D F J O, .m3T D F J O, .m3F D F K L, .m1T D F K M, .m3T D F K M,
  .m2F D F L M, .m2T D F L M, .m1F D G I J, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m2F D G I K, .m2T D G I K,
  .m3F D G I K, .m3T D G I K, .m1F D G I L, .m3T D G I M, .m3T D G I O, .m1T D G J K, .m2F D G J K, .m2T D G J M
]
private def sp7 : List (OrigSpec) := [
  .m3F D G J M, .m3T D G J M, .m1T D G K M, .m2T D G K M, .m3T D G K M, .m1T D G K O, .m2T D G K O, .m3T D G K O,
  .m1T D G M O, .m2F D I J K, .m3T D I J M, .m2T D I K M, .m3T D I K M, .m2T D I K O, .m3T D I K O, .m2T D I K R,
  .m3T D I K R, .m2T D I L M, .m2T D I M O, .m2F D J K L, .m1T D J K M, .m3T D J K M, .m1T D J K O, .m3T D J K O,
  .m1T D J K R, .m3T D J K R, .m1T D J L M, .m3T D J L M, .m2T D J M R, .m2T D K M O, .m3F D K M O, .m1F E F G I
]
private def sp8 : List (OrigSpec) := [
  .m1T E F G I, .m2F E F G I, .m3F E F G I, .m1F E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m3F E F G K,
  .m2F E F G L, .m1F E F G M, .m2T E F G M, .m3T E F G M, .m1F E F I J, .m2T E F I J, .m3T E F I J, .m1F E F I K,
  .m2F E F I K, .m2T E F I K, .m3F E F I K, .m1T E F I L, .m2F E F I L, .m3F E F I L, .m3T E F I L, .m1F E F I M,
  .m1F E F J K, .m2F E F J K, .m2F E F J L, .m2T E F J O, .m3T E F J O, .m1F E F K L, .m2F E F K L, .m3F E F K L
]
private def sp9 : List (OrigSpec) := [
  .m1T E F K M, .m2T E F K M, .m3T E F K M, .m2T E F K O, .m3T E F K O, .m3F E F K S, .m1F E F L M, .m1T E F L M,
  .m2F E F L M, .m2T E F L M, .m3F E F L M, .m3T E F L M, .m1T E F L O, .m2F E F L Q, .m3F E F L Q, .m1T E F L S,
  .m2F E F L S, .m3F E F L S, .m3F E F L T, .m3F E F Q S, .m2F E F S T, .m1F E G I J, .m1T E G I J, .m2T E G I J,
  .m3T E G I J, .m2F E G I K, .m3F E G I K, .m2F E G I L, .m3F E G I L, .m1F E G I M, .m1F E G J K, .m2F E G J K
]
private def sp10 : List (OrigSpec) := [
  .m3F E G J K, .m3T E G J K, .m2F E G J M, .m3T E G J M, .m1T E G J O, .m2T E G J O, .m3F E G J O, .m3T E G J O,
  .m2F E G K L, .m1T E G K M, .m3T E G K M, .m2T E G K O, .m3T E G K O, .m2T E G L O, .m3T E G L O, .m2F E G M O,
  .m2T E G M O, .m1T E I J K, .m2F E I J K, .m3F E I J K, .m1T E I J L, .m3T E I J L, .m1T E I J M, .m3F E I J M,
  .m3T E I J M, .m3T E I J O, .m3F E I J Q, .m2F E I K L, .m2F E I K M, .m3F E I K M, .m3T E I K O, .m3F E I K T
]
private def sp11 : List (OrigSpec) := [
  .m2T E I L M, .m2T E I L O, .m1T E I L Q, .m2F E I L T, .m3F E I L T, .m3T E I M Q, .m2F E I Q T, .m2F E I S T,
  .m2F E J K L, .m3F E J K L, .m1T E J K M, .m3T E J K M, .m1T E J K O, .m3T E J K O, .m1T E J L M, .m3T E J L M,
  .m1T E J L O, .m3T E J L O, .m3F E K M O, .m3F E K M Q, .m2F E K M S, .m3F E K M S, .m3F E L M O, .m2F E L M S,
  .m3F E L M S, .m2F E L Q S, .m3F E L Q S, .m2F E L Q T, .m3F E L R S, .m1F F G I J, .m2T F G I J, .m3T F G I J
]
private def sp12 : List (OrigSpec) := [
  .m1F F G I K, .m2F F G I K, .m2T F G I K, .m3F F G I K, .m3T F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L,
  .m1F F G I M, .m3F F G I M, .m1F F G J K, .m2F F G J K, .m3F F G J K, .m3T F G J K, .m2F F G J L, .m1F F G J M,
  .m2T F G J M, .m1F F G J O, .m3F F G J O, .m3T F G J Q, .m1F F G K L, .m2F F G K L, .m3T F G K O, .m1F F G M O,
  .m2F F G M O, .m3F F G M O, .m3T F G M O, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m3T F I J M, .m2F F I J O
]
private def sp13 : List (OrigSpec) := [
  .m2T F I J O, .m3F F I J O, .m3T F I J O, .m1T F I K L, .m2F F I K L, .m3F F I K L, .m1T F I K M, .m2F F I K M,
  .m2T F I K M, .m3F F I K M, .m3T F I K M, .m2T F I K O, .m3T F I K O, .m2F F I K Q, .m3F F I K Q, .m3F F I K T,
  .m1F F I L M, .m2F F I L M, .m2T F I L M, .m1F F I L O, .m2T F I L O, .m2F F I L Q, .m2T F I L Q, .m3F F I L Q,
  .m3T F I L Q, .m2T F I L S, .m2F F I L T, .m3F F I L T, .m2T F I M O, .m3F F I M O, .m3T F I M O, .m3F F I M R
]
private def sp14 : List (OrigSpec) := [
  .m2F F I M T, .m2F F I O Q, .m3F F I O Q, .m3F F I O T, .m2F F I Q T, .m2F F I S T, .m2F F J K L, .m3F F J K L,
  .m1T F J K M, .m3T F J K M, .m1T F J K O, .m3T F J K R, .m1T F J L M, .m3T F J L M, .m1T F J L O, .m3F F J M O,
  .m3T F J M O, .m2T F J O R, .m1F F K L M, .m2T F K L M, .m1F F K L O, .m2T F K L O, .m1F F K L Q, .m2F F K L Q,
  .m3F F K L Q, .m1F F K M O, .m2T F K M O, .m3F F K M O, .m2F F K M Q, .m2T F K M Q, .m3F F K M Q, .m2F F K M S
]
private def sp15 : List (OrigSpec) := [
  .m3F F K M S, .m3F F K O Q, .m3F F L M O, .m1F F L M Q, .m2T F L M Q, .m3F F L M Q, .m3T F L M Q, .m2F F L M S,
  .m3F F L M S, .m3T F L M S, .m2F F L M T, .m1F F L O Q, .m3F F L O Q, .m2F F L O R, .m3F F L O T, .m2F F L Q R,
  .m3F F L Q R, .m2F F L Q S, .m3F F L Q S, .m2F F L Q T, .m3F F L Q T, .m2F F L S T, .m3F F L S T, .m1T G I J K,
  .m2F G I J K, .m1T G I J M, .m3T G I J M, .m1T G I J O, .m2T G I J O, .m3T G I J O, .m1T G I J T, .m1F G I K L
]
private def sp16 : List (OrigSpec) := [
  .m1T G I K L, .m2F G I K L, .m3F G I K L, .m3T G I K L, .m1T G I K M, .m2F G I K M, .m2T G I K M, .m3T G I K M,
  .m1T G I K O, .m2T G I K O, .m3T G I K O, .m3F G I K T, .m1T G I L M, .m2T G I L M, .m2T G I L O, .m2F G I L T,
  .m3F G I L T, .m2T G I M O, .m3T G I M O, .m1T G I M R, .m2F G I M T, .m1T G I O T, .m2F G I O T, .m3F G I O T,
  .m2T G I Q R, .m1T G I Q T, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3F G J K M
]
private def sp17 : List (OrigSpec) := [
  .m3T G J K M, .m1T G J K O, .m2T G J K O, .m3T G J K O, .m3T G J K Q, .m1T G J K R, .m2T G J K R, .m3T G J K R,
  .m1T G J L M, .m2F G J L M, .m3T G J L M, .m1T G J L O, .m3T G J L O, .m1T G J M O, .m2F G J M O, .m2T G J M O,
  .m3T G J M O, .m2T G J M R, .m3F G J M R, .m2F G J O Q, .m1T G J O R, .m2T G J O R, .m3T G J O R, .m3T G J O T,
  .m1T G J Q R, .m3T G J Q R, .m1F G K L M, .m2T G K L M, .m3T G K L M, .m2T G K L O, .m3F G K L Q, .m3F G K L R
]
private def sp18 : List (OrigSpec) := [
  .m1F G K M O, .m3F G K M O, .m1T G K M R, .m3F G K M R, .m2T G K Q R, .m3F G L M O, .m2F G L M S, .m2F G L M T,
  .m1T G M O R, .m2T G M O R, .m3T G M O R, .m3T G M R T, .m3T G O Q T, .m3T G O R T, .m3T G Q R T, .m2F I J K L,
  .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m1F I J K Q, .m1F I J K S, .m2F I J L S,
  .m1F I J M O, .m2F I J M O, .m2T I J M O, .m3F I J M O, .m2F I J M Q, .m2T I K L M, .m3T I K L M, .m2F I K L Q
]
private def sp19 : List (OrigSpec) := [
  .m3T I K L Q, .m2T I K L T, .m3T I K L T, .m1F I K M O, .m2T I K M O, .m3F I K M O, .m3T I K M O, .m2F I K M Q,
  .m3F I K M Q, .m2F I K M S, .m3F I K M S, .m3T I K M T, .m3T I K S T, .m1F I L M O, .m3F I L M O, .m3F I L M S,
  .m1T I L M T, .m2F I L M T, .m1T I L O T, .m3T I L O T, .m3F I L Q R, .m3T I L Q R, .m3F I L Q S, .m1T I L Q T,
  .m3T I L Q T, .m1F I L R S, .m3F I L R S, .m1T I L S T, .m3T I L S T, .m2F I M O Q, .m2T I M O R, .m3T I M O R
]
private def sp20 : List (OrigSpec) := [
  .m3T I M O T, .m2T I M Q R, .m3T I M Q R, .m1F I M Q T, .m3T I M Q T, .m2T I O Q R, .m3T I O Q R, .m1T I O Q T,
  .m3T I O Q T, .m3T I O S T, .m3T I Q S T, .m2T I R S T, .m3T I R S T, .m1F J K L M, .m1F J K L O, .m3F J K L Q,
  .m3F J K L R, .m3F J K L T, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m2T J K M Q, .m3T J K M Q, .m3F J K M R,
  .m1T J K O Q, .m2T J K O Q, .m1T J K O R, .m2T J K Q R, .m3T J K Q R, .m1F J L M O, .m2F J L M O, .m2T J L M O
]
private def sp21 : List (OrigSpec) := [
  .m3F J L M O, .m3F J L Q S, .m2T J L S T, .m1T J M O Q, .m2F J M O Q, .m3F J M O Q, .m1T J M O R, .m2T J M O R,
  .m3T J M O R, .m1T J M Q R, .m2T J M Q R, .m2T J O Q R, .m2F J O R S, .m3T J O R T, .m3F J Q R S, .m1T K L M O,
  .m2T K L M O, .m1T K L M Q, .m3T K L M Q, .m1T K L M S, .m2T K L O Q, .m2T K L O R, .m2T K L O T, .m2T K L Q R,
  .m2F K L Q S, .m2T K L Q S, .m2F K L Q T, .m3F K L Q T, .m1F K L R S, .m3F K L R T, .m3F K L S T, .m1F K M O Q
]
private def sp22 : List (OrigSpec) := [
  .m2T K M O Q, .m3T K M O Q, .m1F K M O R, .m2T K M O R, .m3T K M O R, .m1F K M O S, .m3T K M O S, .m1F K M O T,
  .m2T K M Q R, .m3T K M Q R, .m1F K M R S, .m3F K M R S, .m3T K M S T, .m1T K O Q R, .m2F K O Q R, .m3T K O Q R,
  .m2F K O Q S, .m2F K O R S, .m3F K O R S, .m2F K Q R S, .m3F K Q R S, .m2T K Q R T, .m3T K Q R T, .m2F K Q S T,
  .m3F K Q S T, .m3T K Q S T, .m1F L M O Q, .m3F L M O Q, .m2F L M Q S, .m1F L M S T, .m2F L M S T, .m3F L M S T
]
private def sp23 : List (OrigSpec) := [
  .m2T L O Q R, .m2F L O R S, .m1T L Q R S, .m2F L Q R S, .m3F L Q R S, .m3F L Q R T, .m1F L Q S T, .m2F L Q S T,
  .m2T L Q S T, .m3F L Q S T, .m2T L R S T, .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3F M O Q R, .m3T M O Q R,
  .m2F M O R S, .m3F M O R S, .m2F M O S T, .m2F M Q R S, .m2T M Q R T, .m3T M Q R T, .m2F M Q S T, .m2T M Q S T,
  .m3F M Q S T, .m1F O Q R S, .m2T O Q R T, .m3T O Q R T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G
]
private def sp24 : List (OrigSpec) := [
  .k5 A B D F I, .k5 A B D G I, .k5 A B D G J, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I M, .k5 A B D J M,
  .k5 A B D J O, .k5 A B D K M, .k5 A B D L M, .k5 A B D M R, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F K,
  .k5 A B E F M, .k5 A B E F O, .k5 A B E G J, .k5 A B E I J, .k5 A B E L O, .k5 A B F G J, .k5 A B F G M, .k5 A B F G O,
  .k5 A B F I J, .k5 A B F I O, .k5 A B F K O, .k5 A B F L M, .k5 A B F M O, .k5 A B G I J, .k5 A B G J Q, .k5 A B I J M
]
private def sp25 : List (OrigSpec) := [
  .k5 A B I J O, .k5 A B I K O, .k5 A B L M O, .k5 A D E F G, .k5 A D E F I, .k5 A D E G J, .k5 A D E G M, .k5 A D E G O,
  .k5 A D E I J, .k5 A D E J M, .k5 A D E J O, .k5 A D E K O, .k5 A D E L M, .k5 A D E L O, .k5 A D E L Q, .k5 A D E O R,
  .k5 A D F G J, .k5 A D F G M, .k5 A D F G O, .k5 A D F I J, .k5 A D F J O, .k5 A D F M R, .k5 A D G I J, .k5 A D G J M,
  .k5 A D G J O, .k5 A D G J R, .k5 A D G K M, .k5 A D G K O, .k5 A D G M R, .k5 A D G O R, .k5 A D I J M, .k5 A D I K O
]
private def sp26 : List (OrigSpec) := [
  .k5 A D I O R, .k5 A D J M R, .k5 A E F G J, .k5 A E F G M, .k5 A E F I J, .k5 A E F I M, .k5 A E F I O, .k5 A E F J M,
  .k5 A E F K M, .k5 A E F M O, .k5 A E G I J, .k5 A E G J M, .k5 A E G M R, .k5 A E G O R, .k5 A E I J M, .k5 A E J M R,
  .k5 A F G J M, .k5 A F G O R, .k5 A F I J M, .k5 A F I K O, .k5 A F I L O, .k5 A F I M O, .k5 A G I J M, .k5 A G I K O,
  .k5 A G J O R, .k5 A J K M O, .k5 A J M O R, .k5 A J O Q R, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G O
]
private def sp27 : List (OrigSpec) := [
  .k5 B D F I J, .k5 B D F I M, .k5 B D F I O, .k5 B D F J M, .k5 B D F L O, .k5 B D F M O, .k5 B D G I J, .k5 B D G J M,
  .k5 B D G J O, .k5 B D G J R, .k5 B D G K O, .k5 B D G M O, .k5 B D I J M, .k5 B D I J O, .k5 B D I J R, .k5 B D I K M,
  .k5 B D I K O, .k5 B D I M R, .k5 B D I O R, .k5 B D J K M, .k5 B D J K O, .k5 B D J M R, .k5 B D J O R, .k5 B D M O R,
  .k5 B E F G J, .k5 B E F G M, .k5 B E F I J, .k5 B E F I M, .k5 B E F I O, .k5 B E F J M, .k5 B E F J O, .k5 B E F K O
]
private def sp28 : List (OrigSpec) := [
  .k5 B E F M R, .k5 B E G I J, .k5 B E G J O, .k5 B E G K O, .k5 B E G L O, .k5 B E G M R, .k5 B E G O R, .k5 B E I J M,
  .k5 B E I J O, .k5 B E I J R, .k5 B E I K M, .k5 B E I K O, .k5 B E I L O, .k5 B E J M R, .k5 B E K O Q, .k5 B E L M O,
  .k5 B E L Q S, .k5 B E M O R, .k5 B E O R T, .k5 B F G I J, .k5 B F G J M, .k5 B F G K M, .k5 B F G O R, .k5 B F I J M,
  .k5 B F I J O, .k5 B F I K M, .k5 B F I K O, .k5 B F I L O, .k5 B F I M Q, .k5 B F I Q R, .k5 B F J K M, .k5 B F J O R
]
private def sp29 : List (OrigSpec) := [
  .k5 B F K L M, .k5 B F K O Q, .k5 B F L Q R, .k5 B G I J M, .k5 B G I J O, .k5 B G I K M, .k5 B G I K O, .k5 B G I L O,
  .k5 B G I M O, .k5 B G J M O, .k5 B G J M R, .k5 B G J O R, .k5 B G L M O, .k5 B G M O R, .k5 B I L M O, .k5 B I L M Q,
  .k5 B J M O R, .k5 B L M Q R, .k5 D E F G I, .k5 D E F G J, .k5 D E F G K, .k5 D E F G M, .k5 D E F G O, .k5 D E F G Q,
  .k5 D E F G R, .k5 D E F I J, .k5 D E F I K, .k5 D E F I M, .k5 D E F I O, .k5 D E F I Q, .k5 D E F I R, .k5 D E F J M
]
private def sp30 : List (OrigSpec) := [
  .k5 D E F J O, .k5 D E F J R, .k5 D E F K M, .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F L R,
  .k5 D E F M O, .k5 D E F M Q, .k5 D E F M R, .k5 D E F O R, .k5 D E G I J, .k5 D E G I O, .k5 D E G J L, .k5 D E G J M,
  .k5 D E G J O, .k5 D E G J R, .k5 D E G K M, .k5 D E G K O, .k5 D E G L M, .k5 D E G L O, .k5 D E G M O, .k5 D E G M R,
  .k5 D E G O R, .k5 D E I J L, .k5 D E I J M, .k5 D E I J O, .k5 D E I J Q, .k5 D E I J R, .k5 D E I K M, .k5 D E I K O
]
private def sp31 : List (OrigSpec) := [
  .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I O R, .k5 D E I Q R, .k5 D E J K M, .k5 D E J K O, .k5 D E J L M,
  .k5 D E J M O, .k5 D E J M R, .k5 D E J M T, .k5 D E J O R, .k5 D E K M O, .k5 D E K O Q, .k5 D E L M O, .k5 D E L O Q,
  .k5 D E L Q R, .k5 D E M O R, .k5 D E O Q R, .k5 D E O R T, .k5 D F G I J, .k5 D F G J K, .k5 D F G J L, .k5 D F G J M,
  .k5 D F G J O, .k5 D F G J Q, .k5 D F G J R, .k5 D F G K M, .k5 D F G K O, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O
]
private def sp32 : List (OrigSpec) := [
  .k5 D F G M R, .k5 D F G O R, .k5 D F G Q R, .k5 D F I J L, .k5 D F I J M, .k5 D F I J O, .k5 D F I J Q, .k5 D F I J R,
  .k5 D F I K M, .k5 D F I K O, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I M R, .k5 D F I O Q,
  .k5 D F I O R, .k5 D F I Q R, .k5 D F I Q T, .k5 D F J K M, .k5 D F J K O, .k5 D F J L M, .k5 D F J L O, .k5 D F J M O,
  .k5 D F J M R, .k5 D F J O R, .k5 D F J Q R, .k5 D F J R S, .k5 D F K L M, .k5 D F K M O, .k5 D F K O Q, .k5 D F K Q R
]
private def sp33 : List (OrigSpec) := [
  .k5 D F L M O, .k5 D F L M Q, .k5 D F L Q R, .k5 D F M O R, .k5 D F O Q R, .k5 D G I J M, .k5 D G I J O, .k5 D G I J Q,
  .k5 D G I J R, .k5 D G I J T, .k5 D G I K M, .k5 D G I K O, .k5 D G I L O, .k5 D G I M O, .k5 D G I O R, .k5 D G I Q R,
  .k5 D G J K M, .k5 D G J K O, .k5 D G J L O, .k5 D G J M Q, .k5 D G J M R, .k5 D G J O R, .k5 D G J Q R, .k5 D G K M O,
  .k5 D G K O Q, .k5 D G K Q R, .k5 D G L Q R, .k5 D G M O R, .k5 D G O Q R, .k5 D G O R T, .k5 D I J O Q, .k5 D I J O R
]
private def sp34 : List (OrigSpec) := [
  .k5 D I K L M, .k5 D I K M O, .k5 D I K M S, .k5 D I K O Q, .k5 D I K Q R, .k5 D I L M O, .k5 D I L Q R, .k5 D I M O R,
  .k5 D I O Q R, .k5 D J K M O, .k5 D J K O Q, .k5 D J K Q R, .k5 D J L Q R, .k5 D J M O R, .k5 D J O Q R, .k5 D J R S T,
  .k5 D K L Q R, .k5 D K M O R, .k5 D M O Q R, .k5 E F G I J, .k5 E F I J L, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M,
  .k5 E F I K O, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O, .k5 E F I M R, .k5 E F J K M, .k5 E F J K O, .k5 E F J L M
]
private def sp35 : List (OrigSpec) := [
  .k5 E F J O R, .k5 E F K M O, .k5 E F K O Q, .k5 E F K Q S, .k5 E F L M O, .k5 E F L M Q, .k5 E F L O S, .k5 E F L Q R,
  .k5 E F L Q S, .k5 E F M O R, .k5 E F O Q R, .k5 E F O R T, .k5 E G I J M, .k5 E G I J O, .k5 E G I J S, .k5 E G I K M,
  .k5 E G I K O, .k5 E G I L M, .k5 E G I L O, .k5 E G I O R, .k5 E G J K M, .k5 E G J K O, .k5 E G J L O, .k5 E G J O R,
  .k5 E G K M O, .k5 E G K O Q, .k5 E G L M O, .k5 E G L Q R, .k5 E G M O R, .k5 E G O Q R, .k5 E I J O R, .k5 E I K L M
]
private def sp36 : List (OrigSpec) := [
  .k5 E I K M O, .k5 E I K M S, .k5 E I K O Q, .k5 E I K Q R, .k5 E I L M O, .k5 E I L M Q, .k5 E I L O Q, .k5 E I L Q R,
  .k5 E I M O R, .k5 E J K M O, .k5 E J K M S, .k5 E J K Q R, .k5 E J L Q R, .k5 E J M O R, .k5 E J O Q R, .k5 E J O R T,
  .k5 E K L M Q, .k5 E K O Q T, .k5 E L M O S, .k5 E L M Q R, .k5 E M O Q R, .k5 E M O R T, .k5 F G I J O, .k5 F G I L O,
  .k5 F G J K O, .k5 F I J M O, .k5 F I J O R, .k5 F I J Q R, .k5 F I K L M, .k5 F I K M O, .k5 F I K O Q, .k5 F I K Q R
]
private def sp37 : List (OrigSpec) := [
  .k5 F I L M O, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F I L S T, .k5 F I M O Q, .k5 F I M O R, .k5 F I Q R T,
  .k5 F J K M O, .k5 F J K M S, .k5 F J K O Q, .k5 F J K O S, .k5 F J K Q R, .k5 F J K Q S, .k5 F J M O R, .k5 F J M Q R,
  .k5 F J O Q R, .k5 F J O R T, .k5 F K L M O, .k5 F K L M Q, .k5 F K L Q S, .k5 F K M Q R, .k5 F K Q S T, .k5 F L M Q R,
  .k5 F L Q R T, .k5 F O Q R T, .k5 F O Q S T, .k5 G I J M O, .k5 G I J M Q, .k5 G I J M R, .k5 G I J O Q, .k5 G I J O R
]
private def sp38 : List (OrigSpec) := [
  .k5 G I J O S, .k5 G I J Q R, .k5 G I J Q S, .k5 G I J S T, .k5 G I K L M, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M S,
  .k5 G I K O Q, .k5 G I K O T, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R T, .k5 G I L M O, .k5 G I L Q R, .k5 G I L S T,
  .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q R, .k5 G I M R T, .k5 G I O Q R, .k5 G I O R T, .k5 G I Q R T, .k5 G I R S T,
  .k5 G J K M O, .k5 G J K M S, .k5 G J K O Q, .k5 G J K O S, .k5 G J K Q R, .k5 G J K R T, .k5 G J L M O, .k5 G J M O Q
]
private def sp39 : List (OrigSpec) := [
  .k5 G J M O R, .k5 G J M Q R, .k5 G J M R T, .k5 G J O Q R, .k5 G J O Q S, .k5 G J O R T, .k5 G J O S T, .k5 G J Q R T,
  .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L O S, .k5 G K L S T, .k5 G K M O R, .k5 G K M Q R, .k5 G K M S T,
  .k5 G K O Q R, .k5 G L M O R, .k5 G L M Q R, .k5 G L M Q T, .k5 G M O Q R, .k5 G M O R T, .k5 G M R S T, .k5 G O Q R T,
  .k5 G O Q S T, .k5 I K L M Q, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M S T, .k5 I L M Q R
]
private def sp40 : List (OrigSpec) := [
  .k5 I L M Q T, .k5 I L O Q R, .k5 I L O R T, .k5 I M O Q R, .k5 I M Q R T, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R T,
  .k5 J K M O Q, .k5 J K M O R, .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R, .k5 J K M R T, .k5 J K M S T, .k5 J K O Q R,
  .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J M O Q R, .k5 J M O R T, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T,
  .k5 J O Q R T, .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q T, .k5 K L Q R T
]
private def sp41 : List (OrigSpec) := [
  .k5 K M O Q R, .k5 K M Q S T, .k5 M O Q R T, .k5 M O Q S T, .k6 A B D E F I, .k6 A B D E F L, .k6 A B D E F Q, .k6 A B D E F S,
  .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E I K, .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E I Q, .k6 A B D E I T, .k6 A B D E J L,
  .k6 A B D E K L, .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M S, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T,
  .k6 A B D F I K, .k6 A B D F I L, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F K L, .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F L S
]
private def sp42 : List (OrigSpec) := [
  .k6 A B D F L T, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F Q T, .k6 A B D F S T, .k6 A B D G K L, .k6 A B D I K L, .k6 A B D I L T,
  .k6 A B D J K L, .k6 A B D L M S, .k6 A B D L Q S, .k6 A B D L S T, .k6 A B E F K L, .k6 A B E F L M, .k6 A B E F L S, .k6 A B E F L T,
  .k6 A B E F Q S, .k6 A B E F Q T, .k6 A B E F S T, .k6 A B E G L T, .k6 A B E G M S, .k6 A B E I K L, .k6 A B E I L Q, .k6 A B E I L T,
  .k6 A B E I M S, .k6 A B E J K L, .k6 A B E K L T, .k6 A B E K M T, .k6 A B E K S T, .k6 A B E L M O, .k6 A B E L M S, .k6 A B E L O Q
]
private def sp43 : List (OrigSpec) := [
  .k6 A B E L O S, .k6 A B E L Q S, .k6 A B E L R S, .k6 A B E L S T, .k6 A B E M O Q, .k6 A B F G I K, .k6 A B F G I Q, .k6 A B F I K L,
  .k6 A B F I K M, .k6 A B F I K T, .k6 A B F I L T, .k6 A B F J K L, .k6 A B F K M S, .k6 A B F K M T, .k6 A B F L M O, .k6 A B F L M S,
  .k6 A B F L O S, .k6 A B F L Q R, .k6 A B F L Q S, .k6 A B F L S T, .k6 A B F M O Q, .k6 A B I J K L, .k6 A B I K L Q, .k6 A B I K L T,
  .k6 A B I K M T, .k6 A B K O R S, .k6 A B L M Q S, .k6 A B L M S T, .k6 A B L O R S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M Q R S
]
private def sp44 : List (OrigSpec) := [
  .k6 A D E F I K, .k6 A D E F I Q, .k6 A D E F J K, .k6 A D E F K L, .k6 A D E F L Q, .k6 A D E F L S, .k6 A D E F L T, .k6 A D E F M S,
  .k6 A D E F Q S, .k6 A D E F S T, .k6 A D E G K L, .k6 A D E G L T, .k6 A D E I K L, .k6 A D E I L T, .k6 A D E J K L, .k6 A D E K S T,
  .k6 A D E L M O, .k6 A D E L M S, .k6 A D E L Q S, .k6 A D E L S T, .k6 A D F I K L, .k6 A D F I L T, .k6 A D F I M S, .k6 A D F I S T,
  .k6 A D F J K L, .k6 A D F K M S, .k6 A D F L M S, .k6 A D F L Q S, .k6 A D F L S T, .k6 A D F M O Q, .k6 A D F Q R S, .k6 A D F Q S T
]
private def sp45 : List (OrigSpec) := [
  .k6 A D G I K L, .k6 A D G I L T, .k6 A D I J K L, .k6 A D I M O Q, .k6 A D J K L Q, .k6 A D L Q R S, .k6 A E F G I K, .k6 A E F G K L,
  .k6 A E F I K L, .k6 A E F I K T, .k6 A E F J K L, .k6 A E F K L Q, .k6 A E F K L T, .k6 A E F K M S, .k6 A E F K M T, .k6 A E F L M S,
  .k6 A E F L O S, .k6 A E F L Q S, .k6 A E F L S T, .k6 A E G I L T, .k6 A E G K L Q, .k6 A E G K L T, .k6 A E I J K L, .k6 A E I K L Q,
  .k6 A E I K L T, .k6 A E I K M T, .k6 A E J K L Q, .k6 A E J K L T, .k6 A E K O R S, .k6 A E L M Q S, .k6 A E L M S T, .k6 A E L O R S
]
private def sp46 : List (OrigSpec) := [
  .k6 A E L Q R S, .k6 A E L Q S T, .k6 A F G I K L, .k6 A F G I L T, .k6 A F G J K L, .k6 A F I J K L, .k6 A F I K L Q, .k6 A F I K L T,
  .k6 A F I K M Q, .k6 A F I K M S, .k6 A F I M O Q, .k6 A F K O R S, .k6 A F L M Q S, .k6 A F L M S T, .k6 A F L O R S, .k6 A F L Q R S,
  .k6 A F L Q S T, .k6 A G J K L T, .k6 A I J K L Q, .k6 A I J K L T, .k6 A I J K M T, .k6 A L M O R S, .k6 A L M Q R S, .k6 A L M Q S T,
  .k6 B D E F G I, .k6 B D E F G K, .k6 B D E F G M, .k6 B D E F I K, .k6 B D E F I L, .k6 B D E F I Q, .k6 B D E F I T, .k6 B D E F J L
]
private def sp47 : List (OrigSpec) := [
  .k6 B D E F K L, .k6 B D E F K Q, .k6 B D E F K T, .k6 B D E F L M, .k6 B D E F L O, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T,
  .k6 B D E F M S, .k6 B D E F O Q, .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F S T, .k6 B D E G I L, .k6 B D E G I Q, .k6 B D E G I T,
  .k6 B D E G J K, .k6 B D E G K L, .k6 B D E G L Q, .k6 B D E G L S, .k6 B D E G L T, .k6 B D E G M O, .k6 B D E G M T, .k6 B D E I J K,
  .k6 B D E I K L, .k6 B D E I K T, .k6 B D E I L Q, .k6 B D E I L T, .k6 B D E I M T, .k6 B D E I Q T, .k6 B D E J K L, .k6 B D E K L Q
]
private def sp48 : List (OrigSpec) := [
  .k6 B D E K L R, .k6 B D E K L S, .k6 B D E K L T, .k6 B D E K S T, .k6 B D E L M O, .k6 B D E L M S, .k6 B D E L O R, .k6 B D E L O T,
  .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L R S, .k6 B D E L S T, .k6 B D F I J K, .k6 B D F I K L, .k6 B D F I K M, .k6 B D F I K T,
  .k6 B D F I L Q, .k6 B D F I L T, .k6 B D F I M T, .k6 B D F I O T, .k6 B D F I Q T, .k6 B D F I S T, .k6 B D F J K L, .k6 B D F K M S,
  .k6 B D F K M T, .k6 B D F K Q S, .k6 B D F L M O, .k6 B D F L M S, .k6 B D F L O R, .k6 B D F L O T, .k6 B D F L Q S, .k6 B D F L Q T
]
private def sp49 : List (OrigSpec) := [
  .k6 B D F L S T, .k6 B D F M Q T, .k6 B D F O Q T, .k6 B D G I K L, .k6 B D G I K T, .k6 B D G I L Q, .k6 B D G I L T, .k6 B D G I M T,
  .k6 B D G J K L, .k6 B D G K L Q, .k6 B D G L M S, .k6 B D I J K L, .k6 B D I K L Q, .k6 B D I K L T, .k6 B D I M O Q, .k6 B D J M R S,
  .k6 B D K M O Q, .k6 B D K O R S, .k6 B D L M Q S, .k6 B D L Q R S, .k6 B E F G I L, .k6 B E F G K L, .k6 B E F I K L, .k6 B E F I K T,
  .k6 B E F J K L, .k6 B E F K L Q, .k6 B E F K M S, .k6 B E F K M T, .k6 B E F L M S, .k6 B E F L Q S, .k6 B E F L S T, .k6 B E F O R S
]
private def sp50 : List (OrigSpec) := [
  .k6 B E G I K L, .k6 B E G K L T, .k6 B E I J K L, .k6 B E I J K M, .k6 B E I K L Q, .k6 B E I K L T, .k6 B E I K M Q, .k6 B E I K M S,
  .k6 B E I K M T, .k6 B E I K Q S, .k6 B E J K L Q, .k6 B E K M Q S, .k6 B E K O R S, .k6 B E L M O Q, .k6 B E L M Q S, .k6 B E L M S T,
  .k6 B E L O R S, .k6 B E L Q R S, .k6 B E L Q S T, .k6 B E M Q R S, .k6 B F G I K L, .k6 B F G I L T, .k6 B F G J K L, .k6 B F I J K L,
  .k6 B F I K L Q, .k6 B F I K L R, .k6 B F I K L T, .k6 B F I K M Q, .k6 B F I K M S, .k6 B F I K Q S, .k6 B F I M O Q, .k6 B F I M O T
]
private def sp51 : List (OrigSpec) := [
  .k6 B F I O R S, .k6 B F K M Q S, .k6 B F K O R S, .k6 B F K Q S T, .k6 B F L M O Q, .k6 B F L M Q S, .k6 B F L M R S, .k6 B F L M S T,
  .k6 B F L O R S, .k6 B F L Q R S, .k6 B F L Q S T, .k6 B F M Q R S, .k6 B G I K M Q, .k6 B G I K M S, .k6 B I J K L Q, .k6 B I J K L T,
  .k6 B I J K M T, .k6 B I J K Q S, .k6 B I J M O Q, .k6 B I K Q R S, .k6 B L M O R S, .k6 B L M Q R S, .k6 B L M Q S T, .k6 D E F M O Q,
  .k6 D E I J K L, .k6 D F I J K L, .k6 D F I K L Q, .k6 D F I K O R, .k6 D F K O R S, .k6 D F L Q R S, .k6 D G I K M S, .k6 D G I M O T
]
private def sp52 : List (OrigSpec) := [
  .k6 D G J K L Q, .k6 D G J K L S, .k6 D G J K L T, .k6 D G J L S T, .k6 D G J M O T, .k6 D G K L Q R, .k6 D G K O R S, .k6 D I J K L Q,
  .k6 D I J K L S, .k6 D I J K L T, .k6 D I K O R S, .k6 D J K L R S, .k6 E F G I K L, .k6 E F G I K T, .k6 E F G I L T, .k6 E F G I M T,
  .k6 E F G J K L, .k6 E F G K L Q, .k6 E F G K L T, .k6 E F G K M T, .k6 E F G K O R, .k6 E F G K R S, .k6 E F G L M S, .k6 E F G M O Q,
  .k6 E F G M R S, .k6 E F I J K L, .k6 E F I K L Q, .k6 E F I K L T, .k6 E F I K M Q, .k6 E F I K M R, .k6 E F I K M S, .k6 E F I K O R
]
private def sp53 : List (OrigSpec) := [
  .k6 E F I K Q S, .k6 E F I K R S, .k6 E F I K S T, .k6 E F I M O Q, .k6 E F J K L Q, .k6 E F K M Q S, .k6 E F K M S T, .k6 E F K O Q S,
  .k6 E F K O R S, .k6 E F K Q R S, .k6 E F K Q S T, .k6 E F L M O Q, .k6 E F L M Q S, .k6 E F L M R S, .k6 E F L M S T, .k6 E F L O R S,
  .k6 E F L Q R S, .k6 E F L Q S T, .k6 E F M O Q S, .k6 E F M Q R S, .k6 E G I K L Q, .k6 E G I K L T, .k6 E G I K M Q, .k6 E G I K M S,
  .k6 E G I K Q S, .k6 E G J K L Q, .k6 E G J K L T, .k6 E G J O R S, .k6 E G J Q R S, .k6 E G K M Q S, .k6 E G K O R S, .k6 E I J K L Q
]
private def sp54 : List (OrigSpec) := [
  .k6 E I J K L R, .k6 E I J K L S, .k6 E I J K L T, .k6 E I J K M Q, .k6 E I J K M S, .k6 E I J K M T, .k6 E I J K Q S, .k6 E I J L S T,
  .k6 E I J M O Q, .k6 E I J O Q S, .k6 E I J O R S, .k6 E I K L R S, .k6 E I K M Q S, .k6 E I K M R S, .k6 E I K O R S, .k6 E I K Q R S,
  .k6 E I K Q S T, .k6 E I M Q R S, .k6 E I O Q S T, .k6 E J K M R S, .k6 E K O R S T, .k6 E L M O R S, .k6 E L M Q R S, .k6 E L M Q S T,
  .k6 F G I K L Q, .k6 F G I K L R, .k6 F G I K L T, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M S, .k6 F G I K Q S, .k6 F G I K R S
]
private def sp55 : List (OrigSpec) := [
  .k6 F G I M O Q, .k6 F G J K L Q, .k6 F G J K L R, .k6 F G J K L S, .k6 F G J K L T, .k6 F G J K M Q, .k6 F G J K M S, .k6 F G J M O Q,
  .k6 F G J M R S, .k6 F G J O Q S, .k6 F G J O R S, .k6 F G K L Q T, .k6 F G K M O Q, .k6 F G K O R S, .k6 F G K Q R S, .k6 F G L M O Q,
  .k6 F G L M Q S, .k6 F G L M S T, .k6 F G L O R S, .k6 F G L Q R S, .k6 F G L Q S T, .k6 F G M O Q S, .k6 F G M Q R S, .k6 F I J K L Q,
  .k6 F I J K L R, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K M Q, .k6 F I J K M R, .k6 F I J K Q S, .k6 F I J K R S, .k6 F I J M O Q
]
private def sp56 : List (OrigSpec) := [
  .k6 F I J O Q T, .k6 F I J O R S, .k6 F I K L Q T, .k6 F I K L R S, .k6 F I K M O Q, .k6 F I K M O R, .k6 F I K M Q T, .k6 F I K M R S,
  .k6 F I K O R S, .k6 F I K Q R S, .k6 F I K Q S T, .k6 F I M O R S, .k6 F J K Q R S, .k6 F K M O Q S, .k6 F K M O R S, .k6 F K O Q R S,
  .k6 F K O R S T, .k6 F L M O R S, .k6 F L M Q R S, .k6 F L M Q S T, .k6 F L O Q R S, .k6 F L Q R S T, .k6 G I K L R S, .k6 G I K O R S,
  .k6 G J K L Q R, .k6 G J K L R S, .k6 G K O R S T, .k6 I J K L Q R, .k6 I J K L Q S, .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K L S T
]
private def sp57 : List (OrigSpec) := [
  .k6 I J K Q S T, .k6 I J K R S T, .k6 I J L M O Q, .k6 I J M O R S, .k6 I J O Q S T, .k6 I J O R S T, .k6 I K M O R S, .k6 I K O R S T,
  .k6 J O Q R S T, .k6 K M O R S T, .k6 K O Q R S T, .k6 L M O Q R S, .k6 L M O Q S T, .k6 L M O R S T, .j35 A F B B D E, .j44 A G B F D E,
  .j44 A G E F B D, .j35 A G F B D E, .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E, .j44 A I B F D G, .j44 A I E F B D, .j44 A I E F D G,
  .j35 A I B B D E, .j35 A I B D E F, .j35 A I E B D F, .j35 A I E B D G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I F B E G, .j35 A I F D E G
]
private def sp58 : List (OrigSpec) := [
  .j44 A J B E D F, .j44 A J B F D E, .j44 A J B I D E, .j44 A J B I D F, .j44 A J E F B D, .j44 A J E I B D, .j44 A J E I B F, .j44 A J E I D F,
  .j44 A J F I B D, .j44 A J F I D E, .j44 A J F I D G, .j44 A J G I D E, .j35 A J I B D E, .j35 A J I D E F, .j35 A J I D E G, .j44 A K B E D G,
  .j44 A K B F D G, .j44 A L B D J K, .j44 A L B E D I, .j44 A L B F J K, .j44 A L D E J K, .j35 A L B D E F, .j35 A L B D E I, .j35 A L B D E K,
  .j35 A L B D F I, .j35 A L B D F K, .j35 A L B D G K, .j35 A L B D I K, .j35 A L B E I K, .j35 A L B F I K, .j35 A L B G I K, .j35 A L B G J K
]
private def sp59 : List (OrigSpec) := [
  .j35 A L B I J K, .j35 A L E B D F, .j35 A L E B D I, .j35 A L E B D K, .j35 A L E B F K, .j35 A L E B I K, .j35 A L E D F I, .j35 A L E D F K,
  .j35 A L E D G I, .j35 A L E F I K, .j35 A L E I J K, .j35 A L F B D E, .j35 A L F B D K, .j35 A L F B E I, .j35 A L F B E K, .j35 A L F B G K,
  .j35 A L F B I K, .j35 A L F D E G, .j35 A L F D E I, .j35 A L F D E K, .j35 A L F D G K, .j35 A L F E G K, .j35 A L F E I K, .j35 A L F G I K,
  .j44 A M B E D F, .j44 A M B E D G, .j44 A M B F D E, .j44 A M B I D E, .j44 A M E F B D, .j44 A M E I B D, .j44 A M F G D E, .j44 A M F I D E
]
private def sp60 : List (OrigSpec) := [
  .j44 A M F L B D, .j44 A M I J B D, .j44 A M I J D E, .j35 A M L B D E, .j35 A M L B D F, .j35 A M L B E K, .j35 A M L B F K, .j35 A M L B I K,
  .j35 A M L D E I, .j35 A M L E F K, .j35 A M L E I K, .j35 A M L F I K, .j35 A M L I J K, .j44 B I E F D G, .j35 B I D D E F, .j35 B I E D E F,
  .j35 B I F D E G, .j44 B J D I D G, .j44 B J E F D G, .j44 B J E I D F, .j44 B J E I D G, .j44 B J E I F G, .j44 B J F G D E, .j44 B J F I D E,
  .j44 B J F I D G, .j44 B J G I D E, .j35 B J F D E G, .j35 B J I D E F, .j35 B J I D E G, .j44 B K E F D I, .j35 B K F D G I, .j44 B L E F D I
]
private def sp61 : List (OrigSpec) := [
  .j44 B L E F G I, .j44 B L E F J K, .j35 B L D D E F, .j35 B L E D E F, .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D G K,
  .j35 B L E D I K, .j35 B L E D J K, .j35 B L E F I K, .j35 B L E F J K, .j35 B L E G I K, .j35 B L E G J K, .j35 B L E I J K, .j35 B L F D E F,
  .j35 B L F D E G, .j35 B L F D E I, .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G I, .j35 B L F D G K, .j35 B L F D I K, .j35 B L F D J K,
  .j35 B L F E G K, .j35 B L F E I K, .j35 B L F E J K, .j35 B L F F I K, .j35 B L F G I K, .j35 B L F G J K, .j35 B L F I J K, .j44 B M E F D G
]
private def sp62 : List (OrigSpec) := [
  .j44 B M E I D F, .j44 B M E I D G, .j44 B M E J D F, .j44 B M E L D G, .j44 B M E L G J, .j44 B M F G D E, .j44 B M F I D E, .j44 B M F I D G,
  .j44 B M F L D E, .j44 B M F L D F, .j44 B M F L D G, .j44 B M F L D J, .j44 B M F L G I, .j44 B M F L G J, .j44 B M G K D E, .j44 B M I J D E,
  .j44 B M I J D F, .j44 B M I J D G, .j44 B M I K D E, .j44 B M I K D F, .j44 B M I L D E, .j35 B M F D F L, .j35 B M L D E F, .j35 B M L D E I,
  .j35 B M L D F I, .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D F L, .j35 B M L D G I, .j35 B M L D G K, .j35 B M L D I K, .j35 B M L E F G
]
private def sp63 : List (OrigSpec) := [
  .j35 B M L E F K, .j35 B M L E I K, .j35 B M L E J K, .j35 B M L F I K, .j35 B M L G I K, .j35 B M L I J K, .j44 B O E I D G, .j44 B O E I D J,
  .j44 B O E J D F, .j44 B O E J D G, .j44 B O E K D G, .j44 B O E K D I, .j44 B O E K G I, .j44 B O E K K M, .j44 B O E L D G, .j44 B O F I D E,
  .j44 B O F I D G, .j44 B O F I D J, .j44 B O F J D G, .j44 B O F K D G, .j44 B O F K D I, .j44 B O F K D J, .j44 B O F K D M, .j44 B O F L D G,
  .j44 B O F L D J, .j44 B O G I D J, .j44 B O G K D J, .j44 B O I J D E, .j44 B O I J D F, .j44 B O I J D G, .j44 B O I K D F, .j44 B O I K D G
]
private def sp64 : List (OrigSpec) := [
  .j44 B O I K E F, .j44 B O I L D G, .j44 B O L M D F, .j44 B O L M D G, .j35 B O K F I M, .j35 B O L D E G, .j35 B O L D E M, .j35 B O L G I M,
  .j35 B O L G J M, .j35 B Q L D E K, .j35 B Q L D F J, .j35 B Q L D F K, .j35 B Q L D F M, .j35 B Q L D F O, .j35 B Q L D G I, .j35 B Q L E J O,
  .j35 B Q L E M O, .j35 B Q L F I K, .j35 B Q L F J O, .j35 B Q L F M O, .j35 B Q L I J K, .j35 B Q L I J O, .j35 B Q L I M O, .j35 B Q M E I K,
  .j44 D J F I E G, .j44 D K E F G I, .j44 D K E F G J, .j44 D K E F I J, .j44 D K F G G I, .j44 D K F G I J, .j44 D K F I G J, .j35 D K E F I J
]
private def sp65 : List (OrigSpec) := [
  .j44 D L E F F I, .j44 D L E F G I, .j44 D L E F G J, .j44 D L E F G K, .j44 D L E F I K, .j44 D L E F J K, .j44 D L F G E F, .j44 D L F G J K,
  .j44 D L F J E F, .j44 D L G J J K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G I K,
  .j35 D L F G J K, .j35 D L F I J K, .j44 D M E F G I, .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F I K, .j44 D M E I G J, .j44 D M E K G I,
  .j44 D M E K G J, .j44 D M E L G J, .j44 D M E L I K, .j44 D M E L J K, .j44 D M F G G J, .j44 D M F I E G, .j44 D M F I G J, .j44 D M F K G J
]
private def sp66 : List (OrigSpec) := [
  .j44 D M F L G K, .j44 D M F L I K, .j44 D M I J E F, .j44 D M I K G J, .j35 D M L F I K, .j35 D M L G I K, .j35 D M L G J K, .j35 D M L I J K,
  .j44 D O E F G J, .j44 D O E F G M, .j44 D O E G G M, .j44 D O E I G J, .j44 D O E I G M, .j44 D O E I J M, .j44 D O E J G M, .j44 D O E J I M,
  .j44 D O E K F I, .j44 D O E K G I, .j44 D O E K G J, .j44 D O E K G M, .j44 D O E K I J, .j44 D O E K I M, .j44 D O E K J M, .j44 D O E K K M,
  .j44 D O E L G J, .j44 D O E L G M, .j44 D O E L J M, .j44 D O F I G J, .j44 D O F I G M, .j44 D O F J G M, .j44 D O F J I M, .j44 D O F K G J
]
private def sp67 : List (OrigSpec) := [
  .j44 D O F K G M, .j44 D O F K I J, .j44 D O F K J M, .j44 D O F L G M, .j44 D O F L J M, .j44 D O G I J M, .j44 D O G K E G, .j44 D O G K J M,
  .j44 D O I J E G, .j44 D O I J G M, .j44 D O I K E G, .j44 D O I K G J, .j44 D O I K G M, .j44 D O I K J M, .j44 D O I K K M, .j44 D O I K L M,
  .j44 D Q E J M O, .j44 D Q E K F I, .j44 D Q E K I O, .j44 D Q E K J O, .j44 D Q E K M O, .j44 D Q E L J O, .j44 D Q E L M O, .j44 D Q E M I J,
  .j44 D Q E M I K, .j44 D Q E M I O, .j44 D Q E M J O, .j44 D Q F K G O, .j44 D Q F K J O, .j44 D Q F K K O, .j44 D Q F L J K, .j44 D Q F L J O
]
private def sp68 : List (OrigSpec) := [
  .j44 D Q F L M O, .j44 D Q F M I K, .j44 D Q F M I O, .j44 D Q I K G O, .j44 D Q I K M O, .j44 D Q I L J O, .j44 D Q I L M O, .j44 D Q K O G J,
  .j35 D Q E F I L, .j35 D Q E F L M, .j35 D Q E I K M, .j35 D Q E J K L, .j35 D Q E K M O, .j35 D Q F I K M, .j35 D Q F J K L, .j35 D Q F K M O,
  .j35 D Q F L M O, .j35 D Q L F I K, .j35 D Q L I J M, .j35 D Q L K M O, .j44 D R F I G J, .j44 D R F I G M, .j44 D R F O G M, .j44 D R I K K O,
  .j44 D R M O K M, .j35 D S E F L M, .j35 D S E F L Q, .j35 D S E G K R, .j35 D S E I K M, .j35 D S E I K Q, .j35 D S F I K M, .j35 D S L I J Q
]
private def sp69 : List (OrigSpec) := [
  .j44 D T K L I K, .j44 E K F I I J, .j44 E K G I F G, .j35 E K F F G I, .j35 E L F F I K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K,
  .j35 E L I F G K, .j35 E L I F I K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L J G I K, .j35 E L K F I K, .j35 E L K G I K, .j44 E M F K G I,
  .j44 E M F K G J, .j44 E M F L G I, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K, .j44 E M G L I K, .j44 E M I J F G,
  .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L J K, .j44 E M J K F K, .j35 E M F F I K, .j35 E M F G I K, .j35 E M K F G J, .j35 E M L F G I
]
private def sp70 : List (OrigSpec) := [
  .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F K G I, .j44 E O F K G J,
  .j44 E O F K G M, .j44 E O F K I J, .j44 E O F K J M, .j44 E O F L G J, .j44 E O F L G M, .j44 E O F L J M, .j44 E O G K J M, .j44 E O G L J M,
  .j44 E O I J F G, .j44 E O I J F M, .j44 E O I J G M, .j44 E O I K F G, .j44 E O I K F J, .j44 E O I K F M, .j44 E O I K G M, .j44 E O I K J M,
  .j44 E O I K K M, .j44 E O I L F G, .j44 E O J K F G, .j44 E O J K G M, .j44 E O K L F G, .j44 E O K L G M, .j44 E O K M F G, .j44 E O L M F G
]
private def sp71 : List (OrigSpec) := [
  .j44 E O L M F I, .j44 E O L M F J, .j44 E O L M G J, .j35 E O K F G M, .j35 E O K F I M, .j35 E O K G I M, .j35 E O K I J M, .j35 E O L F G I,
  .j35 E O L F G J, .j35 E O L F G M, .j35 E O L F I J, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L F K M, .j35 E O L I J M, .j44 E Q F I M O,
  .j44 E Q F J M O, .j44 E Q F K G J, .j44 E Q F K G O, .j44 E Q F K I J, .j44 E Q F K I O, .j44 E Q F K J O, .j44 E Q F K M O, .j44 E Q F L G O,
  .j44 E Q F L I O, .j44 E Q F L J O, .j44 E Q F L K O, .j44 E Q F L L M, .j44 E Q F L M O, .j44 E Q F M G I, .j44 E Q F M G K, .j44 E Q F M G O
]
private def sp72 : List (OrigSpec) := [
  .j44 E Q F M I J, .j44 E Q F M I K, .j44 E Q F M I O, .j44 E Q F M J O, .j44 E Q G K J O, .j44 E Q G K M O, .j44 E Q G L J O, .j44 E Q G L M O,
  .j44 E Q G M I K, .j44 E Q I K F G, .j44 E Q I K F O, .j44 E Q I K G O, .j44 E Q I K M O, .j44 E Q I L F G, .j44 E Q I L F I, .j44 E Q I L F O,
  .j44 E Q I L G O, .j44 E Q I L J O, .j44 E Q I L M O, .j44 E Q I M F G, .j44 E Q I M F J, .j44 E Q I M F K, .j44 E Q I M F O, .j44 E Q I M J K,
  .j44 E Q I M J O, .j44 E Q K O F I, .j44 E Q K O G I, .j44 E Q K O G J, .j44 E Q K O J M, .j44 E Q L M F G, .j44 E Q L M F J, .j44 E Q L M I K
]
private def sp73 : List (OrigSpec) := [
  .j44 E Q L M J O, .j35 E Q F G I L, .j35 E Q F G M O, .j35 E Q F I K L, .j35 E Q F I K M, .j35 E Q F I M O, .j35 E Q F J K L, .j35 E Q F J M O,
  .j35 E Q F K M O, .j35 E Q F L M O, .j35 E Q I G I L, .j35 E Q I J K L, .j35 E Q K F G O, .j35 E Q K F M O, .j35 E Q L F G K, .j35 E Q L F G M,
  .j35 E Q L F G O, .j35 E Q L F I K, .j35 E Q L F I M, .j35 E Q L F I O, .j35 E Q L F J K, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L F K M,
  .j35 E Q L F L O, .j35 E Q L F M O, .j35 E Q L G I M, .j35 E Q L G I O, .j35 E Q L G J O, .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I J M
]
private def sp74 : List (OrigSpec) := [
  .j35 E Q L I J O, .j35 E Q L I K L, .j35 E Q L I K M, .j35 E Q L I M O, .j35 E Q L K M O, .j35 E Q M F I K, .j44 E R I K K O, .j44 E R L Q F J,
  .j35 E R L F G M, .j35 E R L F I M, .j35 E R L G K M, .j44 E S F K O R, .j44 E S F L L Q, .j44 E S G L L M, .j44 E S I L K M, .j44 E S I L L M,
  .j44 E S I L O Q, .j44 E S I L O R, .j35 E S F G K R, .j35 E S F G L M, .j35 E S F G O R, .j35 E S F I K M, .j35 E S F I K Q, .j35 E S F J O Q,
  .j35 E S F K M R, .j35 E S F K O R, .j35 E S F L M Q, .j35 E S F L O R, .j35 E S F L Q R, .j35 E S F M O Q, .j35 E S K F I O, .j35 E S K F I Q
]
private def sp75 : List (OrigSpec) := [
  .j35 E S K G I K, .j35 E S L F G K, .j35 E S L F G M, .j35 E S L F G Q, .j35 E S L F I K, .j35 E S L F I O, .j35 E S L F I Q, .j35 E S L F I R,
  .j35 E S L F J M, .j35 E S L F J Q, .j35 E S L F K M, .j35 E S L F K Q, .j35 E S L F L Q, .j35 E S L F M O, .j35 E S L F M Q, .j35 E S L F O Q,
  .j35 E S L F O R, .j35 E S L G I K, .j35 E S L G K R, .j35 E S L G O R, .j35 E S L I J K, .j35 E S L I J L, .j35 E S L I J M, .j35 E S L I J O,
  .j35 E S L I J Q, .j35 E S L I K M, .j35 E S L I K Q, .j35 E S L I M Q, .j35 E S L I M R, .j35 E S L I O Q, .j35 E S L I O R, .j35 E S L I Q R
]
private def sp76 : List (OrigSpec) := [
  .j35 E S L J M R, .j35 E S L J O R, .j35 E S L J Q R, .j35 E S L K M Q, .j35 E S L K M R, .j35 E S L K O R, .j35 E S L K Q R, .j35 E S L M Q R,
  .j35 E S Q F L Q, .j35 E S Q K O R, .j35 E S Q L O R, .j44 E T F I I L, .j44 E T K L I K, .j35 E T F G I L, .j35 E T F G K L, .j35 E T F J K L,
  .j35 E T F L M S, .j35 E T F L Q S, .j35 E T I F I L, .j35 E T L F L S, .j35 E T L F M S, .j35 E T L G I L, .j35 E T L K M S, .j35 E T L K Q S,
  .j35 E T L M Q S, .j35 E T Q F I L, .j35 E T Q L M S, .j35 E T S F L M, .j35 E T S F L Q, .j35 E T S F L S, .j35 E T S G I L, .j35 E T S M Q R
]
private def sp77 : List (OrigSpec) := [
  .j44 F L I K J K, .j35 F L G G I K, .j35 F L G I J K, .j35 F L I G I K, .j35 F L I G J K, .j35 F L I I J K, .j35 F L J G I K, .j35 F L K G I K,
  .j35 F L K G J K, .j35 F L K I J K, .j44 F M I K G I, .j44 F M I K G J, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M I G J K,
  .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I J G M, .j44 F O I J K M, .j44 F O I J L M, .j44 F O I K G I, .j44 F O I K G J,
  .j44 F O I K G M, .j44 F O I K J M, .j44 F O I K K M, .j44 F O I K L M, .j44 F O I L G I, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M
]
private def sp78 : List (OrigSpec) := [
  .j44 F O I L K M, .j44 F O I M G I, .j44 F O J K G M, .j44 F O K L G M, .j44 F O K M G I, .j44 F O K M G J, .j44 F O K M I J, .j44 F O L M G I,
  .j44 F O L M G J, .j44 F O L M I J, .j35 F O I G J M, .j35 F O K G I M, .j35 F O K G J M, .j35 F O K I J M, .j35 F O L G I M, .j35 F O L G J M,
  .j35 F O L G K M, .j35 F O L I J M, .j44 F Q I J G O, .j44 F Q I J M O, .j44 F Q I K G J, .j44 F Q I K G O, .j44 F Q I K J O, .j44 F Q I K M O,
  .j44 F Q I L G O, .j44 F Q I L J K, .j44 F Q I L J O, .j44 F Q I L M O, .j44 F Q I M G O, .j44 F Q I M J O, .j44 F Q J K G O, .j44 F Q J M G O
]
private def sp79 : List (OrigSpec) := [
  .j44 F Q K L I K, .j44 F Q K M G O, .j44 F Q K M I O, .j44 F Q K M J O, .j44 F Q K O G I, .j44 F Q K O G J, .j44 F Q K O I J, .j44 F Q K O I M,
  .j44 F Q L M G J, .j44 F Q L M G O, .j44 F Q L M I J, .j44 F Q L M I K, .j44 F Q L M I O, .j44 F Q L M J O, .j35 F Q I J K L, .j35 F Q K G I L,
  .j35 F Q K G J O, .j35 F Q K G M O, .j35 F Q K I J M, .j35 F Q K I M O, .j35 F Q L G I K, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K,
  .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L G M O, .j35 F Q L I J K, .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I K L, .j35 F Q L I K M
]
private def sp80 : List (OrigSpec) := [
  .j35 F Q L I M O, .j35 F Q L J K L, .j35 F Q L J M O, .j35 F Q L K M O, .j35 F Q M G I K, .j44 F R I L G M, .j44 F R I O G J, .j44 F R J K G M,
  .j44 F R K M G J, .j44 F R K Q G J, .j44 F R K Q G M, .j44 F R K Q I M, .j44 F R K Q I O, .j44 F R L Q G M, .j44 F R L Q I J, .j44 F R L Q I M,
  .j44 F R L Q K O, .j44 F R M O G I, .j44 F R M O G J, .j44 F R M O I J, .j44 F R M O I Q, .j44 F R M O K M, .j44 F R M Q I O, .j44 F R O Q G M,
  .j44 F R O Q I M, .j44 F R O Q K M, .j44 F S I L G O, .j44 F S I L K M, .j44 F S I L L M, .j44 F S I L L Q, .j44 F S I L M R, .j44 F S I L O R
]
private def sp81 : List (OrigSpec) := [
  .j44 F S J M O R, .j44 F S J Q M R, .j44 F S K L L M, .j44 F S K L O R, .j44 F S K M G R, .j44 F S K M O R, .j44 F S K Q J R, .j44 F S M Q G R,
  .j44 F S M Q I R, .j44 F S O Q G R, .j35 F S I L Q R, .j35 F S K J O R, .j35 F S L G I M, .j35 F S L G I Q, .j35 F S L G J L, .j35 F S L G J R,
  .j35 F S L G K M, .j35 F S L G K Q, .j35 F S L G L M, .j35 F S L G M O, .j35 F S L G O R, .j35 F S L G Q R, .j35 F S L I J K, .j35 F S L I J M,
  .j35 F S L I J O, .j35 F S L I J Q, .j35 F S L I K M, .j35 F S L I K Q, .j35 F S L I K R, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I O Q
]
private def sp82 : List (OrigSpec) := [
  .j35 F S L I O R, .j35 F S L I Q R, .j35 F S L J O R, .j35 F S L J Q R, .j35 F S L K M Q, .j35 F S L K M R, .j35 F S L K O R, .j35 F S L K Q R,
  .j35 F S L M O R, .j35 F S L M Q R, .j35 F S M I O Q, .j35 F S M I O R, .j35 F S Q I K M, .j35 F S Q K O R, .j35 F S Q L O R, .j44 F T K L G I,
  .j44 F T K L I K, .j44 F T L Q I J, .j35 F T I G I L, .j35 F T I G K L, .j35 F T K I K L, .j35 F T L G I K, .j35 F T L G I L, .j35 F T L G K L,
  .j35 F T L I K L, .j35 F T L I K S, .j35 F T L I M S, .j35 F T L I Q S, .j35 F T L K M S, .j35 F T L K Q S, .j35 F T L M Q S, .j35 F T Q G I L
]
private def sp83 : List (OrigSpec) := [
  .j35 F T Q I K L, .j35 F T Q J K L, .j35 F T Q L M S, .j35 F T S G I L, .j35 F T S K O R, .j35 F T S L M S, .j44 G M I L J K, .j44 G O I J J M,
  .j44 G O I K J M, .j44 G O I K K M, .j44 G O I K L M, .j44 G O I L J M, .j44 G Q I K J O, .j44 G Q I K M O, .j44 G Q I L J O, .j44 G Q I L M O,
  .j44 G Q I M M O, .j44 G Q J K M O, .j44 G Q K M J O, .j44 G Q L M J O, .j35 G Q I J K L, .j35 G Q L J M O, .j35 G Q L K M O, .j44 G S I K O R,
  .j44 G S I L J R, .j44 G S I L K M, .j44 G S I L K O, .j44 G S I L K R, .j44 G S I L M R, .j44 G S I L O R, .j44 G S I M O R, .j44 G S I Q M R
]
private def sp84 : List (OrigSpec) := [
  .j44 G S J K O R, .j44 G S K L O R, .j44 G S K M O R, .j44 G S K Q J R, .j44 G S K Q M R, .j44 G S K Q O R, .j44 G S M Q O R, .j35 G S L K O R,
  .j35 G S O K O R, .j44 G T J O I L, .j44 G T K L I K, .j44 G T K L I L, .j44 G T K S Q R, .j44 G T M O I K, .j44 G T M S Q R, .j44 G T Q S O R,
  .j44 G T R S I K, .j44 G T R S I M, .j44 G T R S I O, .j35 G T I J K L, .j44 I M K L J K, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M,
  .j44 I Q K L J O, .j44 I Q K L M O, .j44 I Q K M J O, .j44 I Q K O J M, .j44 I Q L M J K, .j44 I Q L M J O, .j44 I Q L O M O, .j35 I Q K J M O
]
private def sp85 : List (OrigSpec) := [
  .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J M O, .j35 I Q L K M O, .j35 I Q O J K L, .j44 I R K M J O, .j44 I R K Q J M, .j44 I R L Q J M,
  .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R O Q J M, .j35 I R L J K L, .j35 I R M J K L, .j44 I S K M J R, .j44 I S K M O R, .j44 I S K M Q R,
  .j44 I S K Q J O, .j44 I S K Q J R, .j44 I S K Q M R, .j44 I S K Q O R, .j44 I S M O J R, .j44 I S M O Q R, .j44 I S M Q J R, .j44 I S M Q O R,
  .j44 I S O Q J R, .j44 I S O Q M R, .j35 I S K J M R, .j35 I S K J O R, .j35 I S K J Q R, .j35 I S K M Q R, .j35 I S K O Q R, .j35 I S L J K L
]
private def sp86 : List (OrigSpec) := [
  .j35 I S L J K M, .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J L M, .j35 I S L J L Q, .j35 I S L J M Q, .j35 I S L J M R, .j35 I S L J O Q,
  .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M Q, .j35 I S L K M R, .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L L Q R, .j35 I S L M O Q,
  .j35 I S L M O R, .j35 I S L M Q R, .j35 I S L O Q R, .j44 I T L S J L, .j44 I T L S J M, .j44 I T L S Q R, .j44 I T M S O R, .j44 I T M S Q R,
  .j44 I T O S Q R, .j44 I T Q S M R, .j44 I T Q S O R, .j44 I T R S J K, .j35 I T K J K L, .j35 I T L J K L, .j35 I T L J K Q, .j35 I T L J K S
]
private def sp87 : List (OrigSpec) := [
  .j35 I T L J M S, .j35 I T L J Q S, .j35 I T L K M S, .j35 I T L K Q S, .j35 I T L M Q S, .j35 I T M J K L, .j35 I T Q J K L, .j35 I T S J K L,
  .j44 J R M O K L, .j44 J R M O K M, .j44 J R O Q K L, .j44 J S K M O R, .j44 J S K Q O R, .j44 J S M O Q R, .j44 J S M Q O R, .j44 J S O Q M R,
  .j35 J S K M O R, .j35 J S L M O R, .j35 J S L M Q R, .j35 J S L O Q R, .j44 J T K S O R, .j44 J T K S Q R, .j44 J T L S O R, .j44 J T L S Q R,
  .j44 J T M S O R, .j44 J T M S Q R, .j44 J T O S Q R, .j44 J T Q S M R, .j44 J T Q S O R, .j44 J T R S K L, .j44 K R L M O Q, .j44 K R L Q M O
]
private def sp88 : List (OrigSpec) := [
  .j44 K R L Q O Q, .j44 K S L M O R, .j44 K S L M Q R, .j44 K S L O O R, .j44 K S L Q M R, .j44 K S L Q O R, .j44 K S M O O R, .j44 K S M Q O R,
  .j35 K S L M O Q, .j35 K S L M O R, .j35 K S L M Q R, .j35 K S L O Q R, .j35 K S M M O R, .j44 K T L M O R, .j44 K T L M Q R, .j44 K T L Q O R,
  .j44 K T L S M R, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T M S O Q, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T Q S M O, .j44 K T Q S O R,
  .j44 K T R S O R, .j35 K T L M O Q, .j35 K T L M O S, .j35 K T L M Q S, .j35 K T L O Q S, .j35 K T L O R S, .j35 L S Q M O R, .j35 L T Q O R S
]
private def sp89 : List (OrigSpec) := [
  .j35 L T S M Q R, .j44 M T Q S O R, .j35 M T S O Q R, .j44 O T Q S R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15)))) (.node (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18))) (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21)))))) (.node (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26)))) (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))) (.node (.node (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41))) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))))))) (.node (.node (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.node (.leaf sp48) (.leaf sp49)))) (.node (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52))) (.node (.leaf sp53) (.node (.leaf sp54) (.leaf sp55))))) (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.node (.leaf sp59) (.leaf sp60)))) (.node (.node (.leaf sp61) (.node (.leaf sp62) (.leaf sp63))) (.node (.leaf sp64) (.node (.leaf sp65) (.leaf sp66)))))) (.node (.node (.node (.node (.leaf sp67) (.leaf sp68)) (.node (.leaf sp69) (.node (.leaf sp70) (.leaf sp71)))) (.node (.node (.leaf sp72) (.node (.leaf sp73) (.leaf sp74))) (.node (.leaf sp75) (.node (.leaf sp76) (.leaf sp77))))) (.node (.node (.node (.leaf sp78) (.node (.leaf sp79) (.leaf sp80))) (.node (.leaf sp81) (.node (.leaf sp82) (.leaf sp83)))) (.node (.node (.leaf sp84) (.node (.leaf sp85) (.leaf sp86))) (.node (.leaf sp87) (.node (.leaf sp88) (.leaf sp89)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N L M Q,P O Q S,N E K O,N G K O,N O Q R,P K L T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k I R B,k M S Q,k F L T,k F T L,k G A K,k G B A,k O B A,k M R O,k F A E,k F A O,k I B B,k D S L,k D J S,k I S L,k I M B,k E E M,k F L E,k F R Q,k D B J,k F E M,k F J T,k G L Q,k F S E,k I E G,k L L Q,k E S M,k I S B,k J E E,k F T D,k D E A,k K G M,k I T E,k E B B,k E Q D,k G E J]), ([N E F I,P O Q S,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k D G T,k E A R,k F I K,k D S B,k I S E,k J B T,k J D L,k J E I,k O D Q,k M Q S,k F A E,k D G S,k E A Q,k D R T,k D S A,k F I J,k J A L,k B O E,k I S L,k D Q O,k I I L,k J B L,k M I J,k E G E,k E Q K,k F I G,k F J T,k F R J,k F R L,k G O O,k G T I,k J E E,k J L T,k J E L,k D Q I,k F T D,k O E E,k J D F,k K R I,k B T F,k E R S,k F J E,k M J J,k J E O,k G D D]),
  ([P G J O,P E F I,P K L T,N G L O,N G K O],[k A A B,k A A K,k A A S,k D E M,k D E A,k F A O,k D D L,k I T E,k I M B,k M I D,k E Q D,k G S R]), ([P O Q S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k O E F,k D G T,k E A R,k M M F,k J D L,k J E I,k O D Q,k D G S,k E A Q,k D F Q,k I J S,k I R B,k M S Q,k I M M,k O E G,k F M R,k J E L,k F T D,k J E E,k E S M,k K A M,k I A M,k F A B,k L G T]),
  ([N I J O,P E F I,N D E G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E I,k I M K,k D A Q,k D S B,k O B A,k O D Q,k M Q S,k E A K,k D B R,k D S A,k D J S,k G S D,k I J S,k I L K,k I R B,k M S Q,k M T F,k E S F,k D Q O,k K A M,k E S M,k D Q F,k I A M,k I A O,k O D S,k B F M,k F L E,k L I A,k J D Q,k M K Q,k J E Q,k E E S,k O B F,k E S J,k F B A,k F L J,k D K G,k K R T,k D I J,k L B T,k J L B,k F F O,k F A A,k K A Q,k L D B,k G A E,k K J K,k L Q D,k E B D,k E Q F,k G E E]), ([N E I L,N J O R,P K L T,N I L Q,N O Q R,P J O Q,P D F I,P F G O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k L D A,k D G T,k G S D,k I J S,k M S Q,k K S K,k M R O,k E T M,k D G S,k J G O,k E A S,k I D A,k L S L,k M D S,k F I T,k J M M,k E E D,k E R M,k J G B,k L B S,k G K I,k F E E,k K A R]),
  ([P B D F,N J O R,N I L Q,P J O Q,N B E I,N E I J,P D F I,P I L T],[k J M D,k I D A,k F D K,k L S L]), ([N I K M,N J M O,P R S T,N F I K,P F G J],[k A A O,k F M Q,k L O M,k J E K,k F S T]),
  ([P E F I,P F G J,P R S T,P J O Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E I,k D G T,k J E J,k D S B,k J E I,k O B A,k O D Q,k M Q S,k O E D,k D G S,k D S A,k D J S,k I J S,k I R B,k I T E,k M S Q,k M T G,k I M M,k D Q O,k J E A,k F K F,k F B K,k D Q F,k D E I,k J M O,k O D S,k O E J,k J D Q,k J E F,k M M Q,k O B F,k D F F,k D K G,k F B A,k O E K,k B J E,k I A M,k B J D,k B J G,k E S L,k E S S,k G Q J,k I G F,k O E L,k E A S,k E I R,k G F D,k G F G,k J G F,k L Q J,k E K G,k G A E,k K L F,k M O B,k G G I,k O E M,k E J T,k K F L,k K L L,k I S I,k O B I]), ([P I K M,P L M Q,P Q S T,N E F L,P E I K,N E F Q],[k A A O,k A A Q,k K Q E,k L E E,k J D D,k O B I]),
  ([N G J O,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E I,k D G T,k D S B,k J B T,k J E I,k O B A,k O D Q,k M Q S,k F A J,k F T E,k O E D,k D G S,k D S A,k D J S,k I L K,k J A L,k M S Q,k I T E,k O E O,k D Q O,k F F A,k E Q K,k F I F,k F I G,k F I J,k D Q F,k J E F,k M M Q,k I I L,k M I E,k M I J,k M I T,k O D S,k J M I,k G T B,k G T I,k G T M,k J B B,k E T G,k E T M,k O B F,k G Q M,k L L S,k L A K,k D K G,k G E J,k J D F,k L D A,k E B F,k M O I,k I A M,k I E Q,k E G S,k E S S,k K R L,k O E Q,k F G A,k K G D,k J E K,k F S T]), ([P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E I,k O E R,k D G T,k M M F,k D L R,k D S B,k I S E,k J D L,k J E I,k O D Q,k M Q S,k F A E,k E A K,k D E D,k D G S,k D E O,k D S A,k D F Q,k F A O,k J A L,k M S Q,k I L B,k I Q L,k M M D,k I S L,k D D L,k D Q O,k O E G,k F E M,k F J T,k M I I,k D Q F,k E Q K,k G T S,k O D S,k G T I,k E S D,k E S F,k I T M,k G Q F,k I G A,k L L R,k B G J,k O B F,k E D B,k G E J,k D K G,k G I L,k E B B,k I E G,k J T L,k F R R,k M K Q,k F F O,k J D F,k E G Q,k L A I]),
  ([P G J O,N D E G,P I L T,N A B D,P K L T,N E K O,N D E K],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k A A R,k O E S,k K I B,k D G T,k E R O,k D E D,k M R O,k O A Q,k E B B,k D G S,k I Q L,k I Q F,k E S A,k F E M,k M K J,k I E G]), ([N I K M,N J M O,P D G J,N D I K,N G I K],[k A A A,k A A B,k A A O,k A A R,k F G A,k K G D,k M Q S,k F S T,k O B K]),
  ([N E F I,N I L Q,P I L T,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k F I L,k D K I,k D K J,k D G T,k I L K,k J A L,k M T I,k O B A,k M Q S,k M R O,k F A E,k B Q M,k D Q L,k D G S,k E Q K,k F I F,k F I G,k D J S,k M R D,k F I J,k B Q L,k B R E,k B R F,k I S L,k M R J,k G R I,k I I L,k G T I,k G T M,k G T O,k F J T,k F R J,k J M I,k L I K,k J L T,k O B M,k E T G,k E T I,k E T M,k L L S,k B J J,k G E J,k I B B,k E B F,k E E M,k O E T,k I E Q,k B G F,k F F F,k F T D,k L I E,k J G L,k J M J,k L D A,k L I I,k M M Q,k E F Q,k E B D,k G L Q,k K I D,k E S S,k G A E,k M O B,k O F A,k O E Q,k D S K,k G A J,k L I G,k K L D]), ([P B D F,N I K Q,P J O Q,N Q S T,P K L T,N J K Q,P J K M,P D F I,P I L T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D M K,k I D A,k I J S,k I R B,k M M E,k O B A,k M Q S,k M D S,k D J S,k O B M,k L O R,k F D E,k F I R,k J M D,k J M M,k I G F,k E R M,k L B L,k F E E,k F Q L,k K A O,k M R I])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N Q S T,P J K M,P J O Q,P I L T,N F I K,P K L T,N G J K,P K Q T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k D S K,k G S D,k I R B,k O B A,k M R O,k M R A,k D J S,k F B K,k F S O,k M R Q,k O F D,k E A S,k E I S,k A B B,k J G O,k L S F,k E T G,k G A J,k K Q L,k M R I,k G I I,k E L J]), ([N I J O,P J K M,N I L Q,N O Q R,N B I J,P D F I,P I L T,N A I J,N E I J],[k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k E S M,k K A M,k O B A,k I A M,k D J S,k L I A,k K Q L,k E E S,k E T G,k J G O,k E A S,k I D A,k K A O,k L O R,k M D S,k F E E,k F I R,k L B S,k J G Q,k E R M]),
  ([P J K M,N I L Q,P I L T,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k D K J,k O F B,k M O A,k G S D,k I J S,k I R B,k M M E,k O B A,k M Q S,k M R O,k F A E,k D Q L,k O B I,k I M M,k D J S,k F B K,k F M R,k L Q G,k O B M,k D B K,k D B R,k O F F,k O E G,k M R J,k F A J,k F T D,k D F G,k I T E,k M M Q,k D F F,k O F E,k F B A,k I S I,k O E K,k B J E,k I A M,k B J D,k E S S,k G Q J,k I G F,k O E L,k E A S,k G F D,k J G F,k K F M,k E K E]), ([N J O R,N I L Q,P I L T,P K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F B,k O F G,k D G T,k I R B,k M Q S,k M R O,k F A E,k D G S,k I M M,k F B K,k F M R,k L Q G,k O B M,k D B K,k D B R,k O E G,k D F G,k E I J,k F T D,k D F F,k G S A,k F B A,k D D T,k F S J,k O E K,k D J F,k O B K,k I A M,k F S T,k E S L,k E S R,k M O B,k I G F,k G A E,k O E L,k L Q J,k E I R]),
  ([N I L Q,P K L T,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F B,k O F G,k O F I,k D G T,k G S D,k I J S,k I L K,k I R B,k J A L,k O B A,k M Q S,k M R O,k M R J,k D G S,k D J S,k D A Q,k E D T,k E S M,k K A M,k I M M,k D A O,k D B R,k G K I,k I A M,k F M R,k F A J,k F L E,k L I A,k O B M,k I T E,k D G F,k E E S,k F K E,k F S J,k J G R,k D J F,k O B K,k E S E,k J S B,k B F M,k F A A,k M K Q,k L D B,k E S J,k F B A,k G A E,k L B T,k K R T,k K J K,k L Q D,k F F O,k E Q F,k K A Q,k G E E,k E B D]), ([N E I L,P K L T,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F J,k D G T,k D M A,k G S D,k I J S,k J A L,k M S O,k M T F,k M T G,k E T A,k D S B,k O B A,k M R O,k F A E,k D K G,k D G S,k M S M,k I A K,k I A O,k I A Q,k D S A,k D J S,k O B F,k I S L,k D K K,k M R B,k F L E,k L E M,k F J T,k O D R,k E T G,k L E L,k D R D,k F L J,k J G O,k J M I,k M K Q,k D M I,k D J D,k E A S,k I I J,k F B A,k F B J,k K S D,k I B T,k I D E,k M D S,k L T R,k F I Q,k J M M,k E E D,k E Q F,k E R M,k J G B,k M B F,k G K G,k G A G,k J S D,k K A T,k M D R,k F E D,k E K T,k K S F]),
  ([P B D F,P K L T,P E F Q,P K L Q,N B E I],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k D G T,k I Q S,k J A I,k M T G,k M R O,k D G S,k E D D,k J M D,k F D E,k L T R,k M J A,k I D E,k G I A,k F B K,k E K L,k I M L]), ([P K L T,P I L T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F J,k O F K,k D G T,k I R B,k M T G,k M R O,k D K G,k B J E,k I A L,k D G S,k O B F,k B J G,k E S S,k G Q I,k I G E,k L E D,k O F L,k E A S,k G F G,k J G F,k K L M,k E K E]),
  ([P I L Q,N D E K,P I J M,P I L T,N D E S,N J O R,N E I J,N B D F,P E I K],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k D G T,k A F A,k D M L,k I R R,k O B A,k D K G,k E A S,k E I O,k E I R,k D G S,k D J S,k O B F,k G Q I,k I T A,k J A I,k J G F,k D E I,k E I T,k E K L,k E K E,k D F F,k I K L,k G O E,k K L M,k L Q J,k A Q B,k G F G,k D G J,k L L K,k L M K,k G A G,k F M T,k L O O,k M R G,k O D R,k E G A,k F S T,k K I G]), ([N M O R,N G J K,N G K R,N J M O],[k A A Q,k F S T,k D R D,k D D O,k D G D]),
  ([P E L M,N G J K,P O R T,N K M R,P L M Q,P M Q S],[k A A A,k A A G,k A A Q,k A A R,k I S I,k I S G,k O D I,k D R J,k M R A,k F S O]), ([N F I K,P E I K,N E I J,P A B D,N D E L,N I L Q,N G I K,N G K R,P I J M,P I J O,P F G M,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k O E S,k I R R,k O B A,k M Q S,k M R J,k F M R,k L Q I,k L Q J,k D J S,k O B M,k D F G,k F F F,k F T F,k F T D,k G A E,k D F F,k K E Q,k M M Q,k M O B,k D G J,k O F Q,k G A G,k O B K,k F M Q,k F S J,k I R Q,k M O A,k O B I,k O F R,k E T R,k K F M,k G S F,k E K E,k J L L,k J G F]),
  ([P M O R,N D E L,P D I K,N G I K,P L M O],[k A A A,k A A B,k A A O,k A A R,k I S F,k M Q S,k K F L,k O B K,k F R F]), ([P E I L,N E I J,N B D F,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k B I E,k B I F,k B J E,k A F D,k I A M,k D S B,k O B A,k D K M,k M Q S,k M R O,k A F R,k E A S,k E I O,k E I Q,k E I R,k B J J,k D G S,k B J D,k E S L,k E S M,k D S A,k B J I,k E S S,k E J G,k I T Q,k G E T,k G F D,k M R J,k D Q O,k G F I,k E J L,k K E O,k D Q F,k O F O,k K M M,k F R J,k M M T,k O F S,k O B M,k O B F,k K E L,k A G E,k E I T,k E J A,k E J T,k K E E,k I O S,k E J E,k L S A,k K M K,k K M L,k G D D,k L R K,k M A T,k O F T,k D R D,k F S A,k D G D,k D B E]),
  ([N I L Q,N M O R,N B I J,P M O Q,P J M O,N E I L],[k A A K,k M O B,k L D B,k J R S,k F A A]), ([P K L Q,N E I Q,P A B D],[k A A A,k A A B,k A A K,k A A L,k G S B,k L E M,k J G O,k E T G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N M O R,N B I J,P M O Q,N I L Q,N E I L,N G J M],[k O G B,k F S T]), ([N E I L,P A B D,P F G J,P F G M,P I L T,N B E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k D G T,k E L O,k E T A,k O B A,k M Q S,k M R O,k D G S,k A I I,k G E L,k G E Q,k G E R,k J F J,k D J S,k K O K,k F L B,k O G D,k L M B,k G K F,k F L E,k L Q J,k O B M,k O B F,k L O E,k L O O,k G A E,k D K G,k O G E,k G S F,k O B K,k F S J,k J L O,k K Q L,k J G O,k E T G]),
  ([P L M O,P M O R,P F G J,P A B D,P I L T,P E I J,N D E L,N G I K,P D F L],[k A A A,k A A B,k A A O,k A A Q,k A A R,k O F T,k I R A,k I S F,k M R O,k O B K,k K R F,k E J T,k F S J,k G G I,k L O E,k A R D]), ([P M O R,N D E Q,P E I J,N D E L,N B D G,P A B D,P I L T,P F G J,N F L M,P D F L,P E I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k D G T,k I R A,k K E R,k E J G,k E A A,k I R R,k O B A,k D G S,k O B K,k D T T,k D J S,k K E O,k F R F,k F R J,k O G G,k I R Q,k O B M,k E T R,k F G F,k F R Q,k L R J,k G G I,k E J J,k F T D,k M L K,k E J Q,k E J T,k K E Q,k I R L,k M M Q,k K L L,k D O Q,k O B I,k O F R]),
  ([P J M O,P I J M,N B D F,N F L O,N D E L,N I L Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k A A S,k L S A,k M O B,k D G T,k M Q S,k M R O,k E I R,k E I T,k D G S,k K E L,k F M R,k L Q J,k O B M,k G A E]), ([N J M O,N D E L,N B D F,N F L Q,P I M O,N M O R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k F S T,k D G T,k M Q S,k M R O,k A F R,k E I O,k D G S,k D J D,k E J G,k L O M,k K E O,k K E L,k F R J,k E J A,k O B M,k M A T,k G D D]),
  ([N B D F,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k D G T,k A F A,k D S B,k O B A,k D K M,k D K O,k M Q S,k M R O,k A F R,k E A S,k E I O,k E I Q,k E I R,k D G S,k D S A,k E J G,k I T Q,k O G F,k D Q O,k E J L,k B J E,k G E M,k O G A,k D Q F,k B J D,k B J I,k E S S,k G Q G,k I Q S,k K O I,k G F D,k G F I,k O B F,k I O S,k K E O,k K E R,k K M M,k D K G,k D T G,k E J E,k F R J,k B K M,k K M K,k K M L,k O B M,k G F G,k O G I,k D R D,k D G D,k D B E,k F S A,k O G K,k O G J,k E J O,k A G E,k G G I,k K E L,k F G G,k L Q J,k G A E,k K L G,k E K I,k J K Q,k J L A,k L G D,k J J L,k G Q T]), ([N I L Q,N I J M,P M O Q,P I M O,P I L T,N M O R,P E M O,N F I L],[k A A A,k A A B,k A A G,k A A K,k O G L,k L D B,k F O D,k L S M,k I A M,k F E D,k E S L,k J R T,k I G B,k J O R,k J Q T,k I I A,k L G D]),
  ([P D E F,P K L Q,P E F I,P A D E],[k A A A,k A A B,k A A L,k G L A,k G S B,k L T R,k J G Q,k F I R]), ([N I J M,N F I L,P E F I,N D E L,P F G O,N M O R,P M O Q,P I M O,P I L T,P E M O],[k A A A,k A A B,k A A I,k A A O,k A A Q,k A A R,k O E S,k O G L,k O G M,k D G T,k D J Q,k F O B,k M R O,k D K G,k D G S,k D T A,k O B F,k D K L,k I J R,k I Q S,k J R T,k B I J,k E G R,k F E D,k B I T,k G Q I,k E E O,k K S D,k K S F,k O G O,k E Q F,k E R L,k M B F,k M D R,k G A G]),
  ([N D E F,P K L Q,P B D F,N M O R,N B I J,P I J M,N F I L,N D E L,P J M O,P F G O,N E I J,N F J M],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A R,k O E S,k E Q S,k D G T,k F O B,k D M B,k D M D,k M R O,k I O E,k D G S,k D T A,k D J F,k F D D,k D K L,k J M D,k I G E,k K S D,k K S I,k E E D,k E Q F,k M B F,k G A G,k M D R,k M R G,k E R L,k E T K,k K S F,k J G B,k F E D,k G K G,k J S D]), ([N F I K,P J M O,N D E L,N M O R,P M O Q,P I M O,P I L T,P F G L],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k D J Q,k D M B,k M R O,k E M L,k F B K,k F I J,k L Q K,k A F S,k I D A,k I E R,k B L G,k B A A,k M K Q,k A O R,k F B A,k F A A,k O G Q,k I K B,k I R J,k M O B,k D K G,k O B F,k O G R,k G S Q,k J M M,k L T R,k F I Q]),
  ([P K L Q,P J M O,N D E L,P F S T,N G K O,N D F I,P F I K,P F G J],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k O E S,k B M O,k D G T,k I T A,k J A I,k D L R,k D M B,k B R I,k D G S,k D E A,k F F A,k F B E,k F B F,k D M Q,k B R G,k I I J,k I M L,k M R J,k J M I,k J M J,k E G E,k E Q K,k D F G,k E T F,k E T I,k G O M,k G T O,k D F F,k G Q L,k L E G,k B J J,k L I K,k B F D,k G E G,k A O M,k M G Q,k E B D,k K R L,k K I D,k E G S,k D G J,k M R G,k G A G]), ([P J M O,P F G J,N D E L,P M O Q,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k I T I,k O F M,k O G L,k D G T,k K E R,k G D M,k D M B,k D S B,k D K M,k M Q S,k D A K,k D J A,k D G S,k D J R,k D D R,k D S A,k F S A,k D B Q,k F A M,k D Q O,k F A Q,k I T Q,k D Q F,k O G S,k B O S,k I B Q,k B R F,k O G T,k O B F,k D K G,k M O B,k A T L,k E F R,k E J O,k F B E,k F E F,k B A A,k A E B,k I M K,k A O R,k F A A,k L D B,k A O B,k E S L,k K O I,k A L Q,k I O S,k E Q M,k M A T,k G M M,k G Q A,k I F Q,k I O T,k I Q A,k J F G,k J F I,k J L Q,k D Q I,k E F I,k E B D,k K E Q,k K J D,k F S O,k G A F,k I R G,k O D I]),
  ([N A B D,P K Q S,N I K M,N K Q R,P G I L,P I L T,N B E L,N D G J,N D I J],[k A A A,k A A B,k A A D,k A A S,k E B B,k E B F,k D G T,k F A E,k I E G,k D G S,k F E L,k J O J,k I S R,k F G E]), ([N I M O,P E F L,N D G J,P L Q S,N E F G,P O R T,P I L T,P E G I,P I O Q,N D E L,N M O R,N G L M,N G K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A Q,k D K S,k F S A,k F T Q,k D G T,k K E R,k F I D,k O B Q,k D K R,k M O O,k D B E,k D B F,k D B O,k D G S,k D K A,k K E O,k D K T,k E J G,k F E R,k L F M,k M A G,k G Q A,k I F Q,k I O T,k I Q A,k J E T,k E B O,k D Q I,k O D G,k G J A,k O I B])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P G I L,N A B D,P L Q S,P I L T,N D G J,N E F G,P O R T,N D E L,P E F L,P M O Q,P F G M,N M O R,N G I M],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k E B B,k F S A,k K E R,k D T D,k M R O,k I E G,k J D R,k D J D,k A S M,k F F M,k M A L,k B E R,k I F Q,k I O T,k I Q A,k B E Q,k E B O,k D Q I,k O D I,k G J A,k O I B]), ([N A B D,N D E F,P F I K,P G K L,P M O Q,P I M O,N M O R,P E F L,P L Q S,P I L T,N D G J,N E F G,P O R T,N D E L,P F G M,N D F I],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k E B B,k E Q B,k D G T,k K E R,k J B J,k D K G,k I S T,k D G S,k E B F,k D J D,k O I E,k I E R,k F R R,k M J S,k A R G,k A T M,k I O T,k F F M,k F E D,k M A T,k A T B,k E Q M,k J O I,k I F G,k I I A,k J Q S,k L F K]),
  ([N E L Q,N D E F,P F I K,P A B D,P M O Q,P I M O,N M O R,P E F L,P F M O,N D E L],[k A A A,k A A B,k A A G,k L F K,k E T T,k K K G,k D G T,k I O T,k E K I,k D G S,k M A T,k J K O,k E Q M,k G O J]), ([N F L Q,P A B D,P D K L,N M O R,P E L Q,N B F M,P M O Q,N D F L],[k A A G,k A A Q,k F E B,k K K T,k D R D,k G Q T,k E K I,k K M J,k J J D,k A G T]),
  ([N D E F,N E F G,P I L T,N D E L,P O R T,P L Q S,P D K L,N M O R,P M O Q,P F I K,P F L T,P F M T,P G K L,N D G J,P F G M,N D F I,N G L M,N G K M,P F S T,P D J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k A K S,k O F M,k O G L,k F T Q,k D G T,k K E F,k D T D,k D K B,k D K G,k E R O,k J B E,k O D K,k D G S,k B F B,k I L M,k D L J,k B F E,k O I D,k O I F,k A B G,k G F I,k G F T,k G G B,k F E D,k G K E,k O I G,k O I I,k G Q A,k I O T,k I Q A,k J E T,k D Q I,k F G G,k O D I,k E J G,k G G I,k K E O,k E J S,k F R L,k K M Q]), ([P A B D,N D K M,N M O R,P M O Q,N D E L,P D K L,P Q R T,P F L Q,N I L Q,P I L T,P D E F,N A F G],[k A A D,k A A G,k A A K,k F I A,k A O L,k A B B,k G E G,k G E I,k G E J,k J F A,k A O O,k L E J,k E R O,k F A A,k L L Q,k G J E,k F R R,k A J I,k G R S,k L I O,k J J O,k K K G,k A G S,k E K I]),
  ([P L Q R,P B D G,P I L T,N I L Q,P M O Q,N M O R,N E F L,N G K M,P G K L,P E M O,P F G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k F T Q,k L A O,k D G T,k J A D,k M O D,k I J K,k D G S,k L B I,k J Q F,k J O T,k A T E,k E F L,k E R O,k F F M,k K O F,k M J S,k F E L,k G O A]), ([P F G J,P M O Q,P I L T,N D E L,N M O R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A O,k A A Q,k A A R,k O E S,k O F M,k O G L,k O I A,k D G T,k K E R,k B K S,k G D M,k D R D,k D K M,k M R O,k D O J,k E I L,k F G Q,k F O R,k F S T,k G D E,k M T J,k D G S,k D J R,k J E B,k D R E,k M T K,k G D I,k B L S,k D J T,k L O O,k B A M,k D E L,k D J F,k O D K,k A E S,k B A F,k B R K,k D D T,k B L F,k B Q M,k I D A,k B A D,k D D L,k L O M,k E A L,k J I E,k B L L,k G R E,k I I G,k I L T,k I T A,k K E Q,k I T S,k B Q L,k B Q T,k B R F,k A O L,k I T O,k O B E,k D K G,k O I J,k A L Q,k G L K,k L I J,k L I K,k A O Q,k K I I,k F A A,k L A O,k O I K,k E B B,k E B F,k O I L,k D Q I,k F R R,k I E G,k F E L,k K O F,k E R O,k A M F,k J E S,k F F L,k G K B,k J A E,k J Q G,k O D I,k F G E,k I S R]),
  ([N I L Q,P B D I,N D E L,N L Q R,N M O R,P F L Q,P M O Q,P B D G,P I L T],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k D K F,k F G G,k F O D,k F R R,k O I M,k D G T,k M M T,k M O K,k F A E,k M O M,k A M T,k D B T,k I E G,k B K R,k D G S,k O B F,k B L F,k I I F,k I L R,k D Q I,k E S S,k D B S,k F E F,k F E M,k E D F,k B B G,k E G B,k M O B,k G K B,k B B Q,k G Q A,k G D E,k J Q G,k J Q K,k K O F,k F G E,k E D D,k E L A,k I S R,k G I D,k O D I,k F K M,k J A E]), ([N A B D,N L Q R,N M O R,P I L T,N D E L,P F L Q,P M O Q],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F M,k O I M,k D G T,k K E R,k D L R,k D R D,k D K O,k M R O,k F A E,k A Q I,k E E T,k F A F,k F A G,k F A I,k D G S,k E B F,k D R E,k A Q G,k F D G,k D D L,k D J F,k E B B,k B R G,k O I O,k D K G,k O B F,k D Q M,k I E K,k I E O,k I S J,k M K E,k D T J,k K J R,k F E L,k F J S,k M J J,k M J K,k A T B,k I E F,k G T R,k D O J,k F G Q,k F A M,k F F M,k E S B,k G D I,k B A E,k I M A,k G Q E,k M K O,k K L R,k E G B,k E G O,k G M S,k G O M,k M G Q,k K R J]),
  ([P K L Q,P A B D,N F G J,P K M O],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G D,k D G T,k F M J,k M R O,k E E T,k F A E,k F A G,k G E Q,k D G S,k M K E,k A B D,k D D L,k E S S,k I S J,k G J G,k L E D,k M J K,k G E G,k E M F,k E Q D,k I M A]), ([N L Q R,P F L Q,P M O Q,N D E L,N M O R,P I L T],[k A A D,k A A K,k A A O,k A A Q,k A A R,k A A S,k E T T,k O I M,k O I Q,k D R D,k F A E,k D R E,k O I R,k F G T,k G D S,k O B F,k B K L,k D K G,k B K K,k F R R,k G F F,k G R D,k I L R,k K L O,k E Q D,k O I K]),
  ([P F L Q,P M O Q,P I L T,N M O R,N D E L],[k A A B,k A A D,k A A E,k A A G,k A A Q,k A A R,k A A S,k O F M,k O I M,k O I S,k G D M,k D R D,k D K M,k F A E,k A Q I,k B K R,k E E T,k F A G,k B T T,k D T E,k G R S,k I O T,k M E L,k M R R,k D R E,k A Q G,k D D L,k B T S,k M D Q,k G M I,k O D K,k G M R,k A E R,k B D F,k B L F,k F B E,k K L S,k K L T,k A E M,k E Q K,k J A D,k M O B,k A O R,k M K G,k F G Q,k G D E,k F A A,k B A L,k E A L,k O I L,k B A D,k E B B,k O I K]), ([N E F L,N F L Q,N M O R,N D E L,P L M Q,P M O Q],[k L A M,k L A O,k A O T,k F A A]),
  ([N A B D,P M O Q,P L Q R,P A D F,P F K L,P D G M,N M O R,P I M O,P E F M,N D E I,P D G K,P G K L,N D G J,N D I J],[k A A G,k A A O,k A A Q,k A A R,k I L F,k E B B,k E B F,k D R D,k M R O,k M M K,k A G L,k J O I,k I E R,k D R E,k E S S,k I I A,k A O D,k I E T,k L F K,k L G D,k F A A,k F E D,k J R A,k A R R,k G I F,k J I K,k J K J,k G K Q,k K B T]), ([P M O Q,P L M Q,P I L T,N D E L,N M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k O I M,k O I T,k D G T,k K E R,k G D M,k D L R,k D R D,k M R O,k F A E,k A Q I,k E E T,k F A G,k F A I,k O J A,k D G S,k D J R,k J E B,k D R E,k A Q G,k F D E,k F D G,k D D L,k A L Q,k D J T,k M B D,k M B A,k B R G,k A K O,k E Q D,k O B F,k I L O,k I L R,k I L S,k D K G,k M J J,k M J K,k F S A,k F R R,k M J S,k F G Q,k F A M,k E S G,k F F M,k B A M,k K O J,k B B K,k A T E,k B A D,k A O B,k O J B,k A B D,k G F O,k A R S,k F E D,k G K E,k L F K,k G Q T,k O I I,k J J A])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E F G,P G J K,P J M O],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A R,k A A S,k D G T,k I L T,k M R O,k F A E,k D G S,k F A I,k I L O,k M J J]), ([N D G J,P E F L,P J M O,P A B D,P I L T,P G M O,N F L O,N D E F,N J K M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k F E T,k D G T,k A B B,k M R O,k O J E,k D G S,k E Q D,k E Q F,k L O E,k L R S,k L Q J,k B Q M,k E J I,k B Q L,k J E T,k G G S,k G O J,k E K L,k J L Q,k L S A,k F E F]),
  ([P A E F,N B E F,P J O Q,N F L Q,N D E F,P F I K,P E F L,P L S T,P F J K],[k A A A,k A A B,k A A D,k A A O,k G Q B,k D G T,k G O L,k D G S,k E K R,k G O J,k M G B,k E K L,k F Q S,k M A Q]), ([P F I J,N A E F,N D I J,P A B D,P J M O,N F L O],[k A A A,k A A B,k L S A,k I M K,k E J O,k J F G]),
  ([P F G M,P J O Q,P L Q R,P A B D,P G M O,P J M O,N F L O,N F L Q,N D E F,P E F L,P I L T,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O G L,k D G T,k K E R,k L Q S,k A B B,k L R B,k D K O,k M R O,k A B G,k D G S,k B Q M,k L Q J,k G J L,k G J M,k B Q L,k G F T,k G G S,k K K S,k O J G,k O J I,k E M J,k M R J,k E K G,k E M S,k J G E,k J G J,k L F G,k J J K,k G Q T]), ([P F I K,N D F J,P A B D,N F I J,P J O Q,P E F J,P L Q R,N F L Q,P I L T],[k A A A,k A A B,k A A G,k A A O,k A A R,k B M M,k O F M,k O G L,k D G T,k D J A,k A B G,k G F J,k D G S,k B O S,k G J M,k F B F,k B Q L,k M R J,k G F T,k E M S,k K K S,k L F G,k E K G,k G Q T,k J G J,k J J K]),
  ([P F J K,P E F G,P J O Q,P A B D,P I L T,N F I J,P E F J,P L Q R,N F L Q,N D E L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k O G L,k K E M,k K O L,k A B B,k M R O,k M R R,k A B G,k O J K,k G I I,k G J M,k E M L,k F B K,k G J L,k J F L,k L S L,k G Q G,k E M S,k E L J,k M R J]), ([N D E F,P G K L,P I L T,P L Q R,N F L Q,N D E L,P F G K,P A B D,P G M O,P J M O,N O Q R,N J K M,N F L M],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k E R G,k D S T,k A B B,k D M D,k I T Q,k M R O,k F A E,k I O S,k D J F,k O J F,k K E Q,k B L Q,k D E A,k F T D,k O J J,k B L J,k B L S,k E Q F,k E Q M,k E Q S,k K O J,k I M K,k G I I,k O J L,k B M M,k F D D,k F B J,k J M D,k J F L,k G Q G]),
  ([P G I L,N E F T,P A B D,P I L T],[k A A D,k A A K,k A A S,k L L Q,k F A E,k E R O,k G R D,k J F A]), ([N F I J,N E J O,N B F I,N E F I],[k A A K,k A A O,k A A R,k E M J,k J M I,k M R J,k E T M]),
  ([P D E F,N F L Q,P J M O,P A B D,N O Q R,P I L T,N D E L],[k A A A,k A A B,k A A I,k A A K,k A L Q,k G B A,k G E E,k G E J,k J E R,k K O I,k B T O,k F I K,k O J O,k G J L,k F K B,k M J M,k G E K,k E R S,k K R M,k F T D,k L A K,k O J Q,k G R F,k L S A,k J F O,k E S L]), ([N F L Q,P L Q R,P I L T,P A B D,N D E L,P G M O,P J M O,N O Q R,N J K M,N I K M,P I M O,P L M Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k O J R,k B T F,k D G T,k G B A,k A B B,k M Q S,k M R O,k F A E,k E R G,k D G S,k B T O,k L R R,k O J F,k D B G,k K E Q,k F A M,k D E D,k F A F,k O J M,k F T D,k M L A,k O J J,k F B A,k B L J,k B L S,k E Q F,k E Q M,k E Q S,k K S D,k I M K,k G I F,k O J L,k B M M,k F D D,k F B J,k J M D,k J F L,k G Q G]),
  ([P L Q R,P A B D,P Q R T,N O Q R,N D E L,P J M O,P I L T,P G M O,N J K M,N I K M,P I M O,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O J S,k D G T,k D T E,k D K M,k M R O,k F A E,k D J A,k G R S,k I O T,k M E L,k D G S,k M D Q,k K O I,k G F L,k A E R,k F B J,k A E M,k J F O,k B K T,k J F A,k E S M,k E S R,k I T Q,k E R O,k M R J,k B I S,k J K G,k K O F,k B J I,k A E I,k J G F,k M J J,k G F I,k E K D,k E K G,k E G M,k K E F,k K O G,k A L T,k D E A,k L I O,k F T D,k K K F]), ([P D E F,N L Q R,P J M O,N D E L,P A B D,P I L T],[k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k A L K,k G E E,k G E J,k D S B,k D K M,k M R O,k F I K,k O J O,k F I J,k A R E,k B Q M,k F R R,k M J M,k M K L,k B R F,k D K G,k F A I,k O B F,k O G T]),
  ([N G I L,N D F I,P J M O,N D E L,P F I K,P F S T,N L Q R],[k A A I,k A A O,k A A Q,k A A R,k A A S,k F R R,k M J M,k D S B,k D K G,k F A I,k M K L,k O B F,k O G T]), ([P F I K,N L Q R,P J M O,P A B D,P I L T,N D E L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k E T T,k O K A,k D G T,k K E R,k A B B,k D M D,k D S B,k J B J,k D K M,k M Q S,k F A E,k D J A,k G F J,k D G S,k D S A,k D J F,k B K T,k B O S,k D Q O,k I T Q,k B Q L,k B R F,k D Q F,k G F T,k O K B,k I L R,k E Q D,k O G T,k O B F,k D K G,k G J A,k F G G,k J O R,k G G I,k A G M,k E J O,k E J S,k M O I,k K E E,k E K F,k I O S,k K J E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P A B D,P G M O,P I L T,P J M O,N D E L,P Q R T,N O Q R,N J K M,N I K M,P I M O,P L M Q],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A R,k A A S,k O G L,k O J T,k D G T,k M R O,k F A E,k A B G,k O K A,k O K D,k D G S,k E M K,k F B J,k L Q J,k G J L,k G F M,k J F L,k E Q F,k F O D,k M I B,k D K G,k M K Q,k O B F,k F B A,k G Q I,k K S D]), ([P K L Q,P E F I,N F G M,N D E L,P F G O,P L M O,P B D G,P D G J],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k B M L,k D G T,k I E J,k I J R,k I Q S,k M R O,k D G S,k F K F,k J M E,k J M O,k I G E,k K S D,k K S G,k E Q F,k E E G,k O G O]),
  ([P D E F,N F J O,P B D G,P D G O,P E F I,N D E L,N F L S,P L Q S],[k A A A,k A A B,k A A K,k A A O,k A A R,k A L Q,k L G O,k E E R,k J F K,k G K F,k J M M,k K A Q,k F I T,k M R J]), ([N E I J,P L Q R,P J O Q,P A D F,N D E J,N F J O,P F G O,P E F G,P B D G,P D G J],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k K R T,k J M E,k D G T,k M R O,k M R J,k D G S,k K S D,k E T M,k F D K,k G I F,k J G I,k J F T,k J I O,k K B S,k G K Q]),
  ([N J O R,P A D F,P B I K,P L Q S,P A B E,N M O Q,P J O Q,P E I J,N F J O],[k A A A,k A A B,k A A D,k F D K,k D G T,k F Q S,k D G S,k I R K,k L F T,k G E D,k G J A,k G R A,k J O R,k J J F,k J G D]), ([N F I K,N M O Q,N D E L,N O Q R,P L M O,N A B D,P I L T,N I K M],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A Q,k A A R,k A A S,k G A E,k G D D,k O G L,k F B J,k F I I,k D I Q,k F M O,k D K M,k D K O,k M R O,k F A E,k D M B,k A Q D,k I D A,k I D F,k L Q J,k L O L,k K E O,k B Q K,k A Q L,k E F A,k D B Q,k M J J,k A Q K,k F A Q,k F A I,k E B D,k B L G,k L O E,k L Q I,k M K Q,k F E T,k F T D,k F B A,k O K F,k O B F,k D K G,k F O D,k L S J,k L S L,k F F O,k K A S,k O K G,k A D K,k E Q F,k K S L,k G L R,k O K I,k I G B,k J F B,k G I K,k O K J,k J T K,k I R L,k L L A,k K A Q,k G J D,k J O R]),
  ([P J O R,N D E F,P F J K,P E F L,P L S T,N A B D,N D I J,P G M O,N D F I],[k A A A,k A A B,k A A D,k A A O,k A A R,k M R J,k F B F,k F E G,k K J K,k I M K,k E B D,k J L Q,k I F J,k I F R,k E Q T,k M G B]), ([N E F I,P B D G,N O Q R,N B E I,P I J O,P F L T,P E F L,P L Q S,N D E L,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k A L Q,k D T D,k F A E,k E Q K,k J D R,k B K Q,k D Q F,k I O S,k L R S,k L S A,k F E F,k J L Q,k A I O,k G G S,k I F Q,k I G T,k J F D,k M A Q,k E F I,k F T D,k K I J]),
  ([P B D G,N J O R,N A B D,P D M O,P J M O,P F K L,N O Q R,N J K M,P F I K,P E I J,N D F I,P F L T,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k O E S,k B I D,k D G T,k I G B,k I Q S,k I Q T,k K E R,k K O I,k F Q S,k D M L,k D G S,k O B F,k D Q F,k E B F,k G D B,k D K G,k O K M,k B B O,k B B S,k I M K,k I O A,k I O J,k E F D,k F B E,k K T R,k G Q S,k I G T,k J J I,k J O J,k J O L,k K J B,k A T T,k E D J,k J M J,k E B I,k A T S,k J J E,k F E T,k F F F,k J O K,k K A F,k K A G,k O J E,k B A J,k F G R,k E B M,k B B G,k B A O,k M A J,k M O I,k I O T]), ([P D G M,P B D I,N D E L,P G M O],[k A A A,k A A B,k A A O,k A A Q,k A A R,k K I K,k D G T,k D S B,k M Q S,k M R O,k D G S,k D S A,k K J O,k D Q O,k J O J,k D Q F,k I G T]),
  ([P E F I,P B D J,P F G M,N O Q R,P I J M,P F G J,N J O R,P F I K,P L Q S,P B D G,N E I J,P B E L,P E I L,P I L T,P J M O,N E F G],[k A A B,k A A K,k A A O,k A A Q,k A A R,k A A S,k B D B,k B I F,k O G A,k G S M,k D K O,k B B T,k I O J,k D G S,k A K O,k L R O,k I B Q,k I F G,k E R S,k E B O,k G I F,k G J A,k G J D,k J M E,k F F E,k F F F,k M O L,k L F O,k L F D,k F G R,k F B T,k J T I,k L K R]), ([P F L O,N E I J,P J M O,P B D G,N J K M,P E G I,P E I K],[k A A A,k A A B,k A A O,k A A Q,k A A R,k D G T,k D S B,k I R R,k M Q S,k D G S,k D S A,k D Q O,k D Q F,k G R R,k I J J,k I O S,k J K G,k J Q K,k K O F,k A E I,k J M E,k M J J,k F E T,k E G M,k K O G]),
  ([N J O R,N E F G,N D K O,P F I K,P I L T,P J M O,N O Q R,N A B D,N D E F,N D G M,N J K M,P D M O,N D E L],[k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k O F M,k O G L,k A K S,k E Q D,k E Q E,k E Q F,k E B D,k B A Q,k J B J,k O B A,k D K M,k D J A,k E R O,k I T Q,k D J F,k D J S,k B O S,k I B S,k M G T,k B Q L,k B R F,k A L A,k O K O,k O G T,k E S R,k E S T,k E S L,k O B F,k O K S,k D K G,k E R F,k L R S,k L S A,k A S S,k E Q K,k E B I,k O K R,k A J D,k J O K,k J M E,k B A G,k F F E,k F F F,k F G R,k M O I,k M A J,k I O T]), ([P J O R,N D E F,P F J K,P L S T,N A B D,N D I J,P G M O,N D F I],[k A A A,k A A B,k A A O,k A A R,k A L A,k O K L,k M R J,k K O I,k E S M]),
  ([N D E F,P F I K,N O Q R,P J M O,N D E L,P I L T,N J K M,N D K O,N A B D,P D M O,P G M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k B M O,k K E R,k O B A,k D K M,k D K O,k A K O,k F A E,k D J A,k I D G,k E B F,k D J S,k B K T,k B O S,k I B S,k M G T,k O K Q,k I T Q,k B Q L,k B R F,k A L A,k O L A,k E B D,k E S D,k E S T,k F D K,k O K T,k O K O,k I L R,k O J E,k O K B,k B G A,k D E A,k F E T,k B B D,k F T D,k J M E,k L F G,k A J D,k I I A]), ([N F I J,P L Q R,P F J O,P J O Q,P F I K,P A D E,N J O R,N E F L,P Q S T,P L Q S,P B D G,P D G J],[k A A A,k A A B,k A A G,k J M J,k D G T,k D G S,k G J I,k J Q M,k I J K,k L A K,k E T M,k J G A,k J G K,k K D B,k J I Q,k G K Q])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D G J,N J O R,P B D G,N F L O,P I L T,P F I K,N O Q R,N E F L,N M O Q,N D E L,N E L O],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k E R F,k F J G,k G D D,k E E Q,k K I J,k B M O,k K O I,k A S F,k F Q S,k D K M,k D J A,k D T A,k D E B,k D F G,k F A J,k F K I,k F T D,k G L B,k I E G,k B O S,k I B S,k D K L,k D F F,k B F G,k M R I,k F I T,k B R F,k G E D,k O G T,k O K B,k O B F,k D K E,k O L D,k G R F,k L S A,k M A Q,k J F S,k E S L,k I J K,k E S J,k A O B,k K A I,k L B T,k F F O]), ([P F I J,N E G J,P A D E,P J M O,N F L O],[k A A A,k A A B,k A A D,k L S A,k G R F,k B K R,k F J O,k L R S,k J F S,k E R S]),
  ([N E G I,P D J O,P B D J,P B F L,P F I L,P I L T,P A D E,N G I O,N I K M],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A R,k A A S,k O G L,k E R Q,k F K D,k D G T,k F K B,k D K O,k F A E,k I D A,k D G S,k I I F,k F B J,k J E S,k G J I,k G K D,k K A A,k M F T]), ([P E G I,P G J K,P A D E,P F I K,P J M O,N E F L],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k D G T,k K O G,k J B J,k D G S,k K O F,k M J J,k E R S,k F A I,k J L T,k I I G,k G J I,k J E S]),
  ([N J O R,N F L O,P I L T,N I K M,P B D J,N O Q R,N E F I,N D E L,N E F L,P B D G,P F I K,N J K M,N M O Q,N E L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k G D D,k E E Q,k O L E,k D G T,k F I K,k F A E,k K R Q,k F E T,k D G S,k B L F,k K O G,k O L I,k O L F,k E R O,k F J O,k F J S,k A M G,k I I E,k I S J,k J E S,k O B F,k G J I,k D K G,k J M I,k O J Q,k E T K,k M O I,k M O L,k J A D,k L B G,k F G R,k K A J,k G K A,k O L G,k M A G]), ([N F L O,P B D G,N O Q R,N D E L,P F I K,P I L T,N I K M,P B D J,N E F I,N E F L,N J K M,N M O Q,N E L O],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A R,k A L O,k F J G,k G D D,k E E Q,k O L J,k B M O,k K O I,k F I K,k D K M,k D K O,k D T A,k M R J,k A R E,k B Q M,k D K L,k E S M,k F E G,k F I G,k F J Q,k B R F,k A O B,k I E G,k G R F,k I I I,k M K Q,k O K B,k J F S,k J F E,k D K E,k E S J,k G J M,k L B T,k F F O,k K A B,k K A I,k M G B,k G K D]),
  ([P E G I,P A D E,P B D G,N O Q R,P J O Q,P J M O,N D E L,P F I K,P I L T,N J K M,P F L O,N E F L],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A Q,k A A R,k O G L,k O L I,k D G T,k K O I,k B Q E,k D K B,k M M F,k D S B,k J B J,k D K M,k M Q S,k D A I,k D G S,k O K S,k B R D,k I D D,k B S F,k O B D,k D S A,k F E M,k E S S,k B R F,k G R M,k D T A,k D Q O,k I E G,k A O B,k A E Q,k D K L,k D Q F,k M K Q,k O K B,k J F S,k G R R,k I J J,k D K E,k E S J,k J Q R,k L D A,k L B T,k F F O,k J T K,k K A S,k J Q L,k J J T,k E T F,k J G B]), ([N O Q R,N D E L,P I L T,N M O R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k D T Q,k D G T,k K E R,k G D M,k D R D,k D S B,k D K M,k M Q S,k M R O,k F A E,k D J A,k G D Q,k D G S,k D R E,k D S A,k O J D,k D J F,k D M E,k D Q O,k F I B,k G A E,k G B D,k G D D,k G E B,k D Q F,k O K E,k E B F,k O K K,k O K Q,k B K T,k B O F,k B O S,k E B D,k I T Q,k B L F,k B R F,k D F T,k A T D,k E B K,k I F A,k O L B,k A L Q,k G S M,k G T O,k L I M,k E E Q,k K I L,k E B I,k O L K,k G R R,k I J J,k J Q I,k B A G,k F G R,k O L L,k E R O,k F J Q,k F J S,k A M G,k M R I,k M R J,k I S J,k J K I,k G E D,k O B F,k J G M,k J A E,k E T M,k L B G]),
  ([N D E L,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k O F M,k O L M,k D G T,k D K O,k M Q S,k M R O,k F A E,k D J A,k D G S,k O B M,k F G D,k F M R,k F R J,k K M T,k B K T,k K E O,k M L L,k A O L,k I T Q,k E F G,k E J G,k E T Q,k F F J,k I G O,k L L F,k J O I,k J G S,k G J D]), ([P F L O,P J M O,N G K O,N G L Q,N E G L,P G K L,N A B D,N J O R,N O Q R,P A D E,P G I K,P A D G],[k A A A,k A A B,k A A D,k A A O,k F K M,k D G T,k D S T,k D G S,k G R R,k I J J,k J K E,k J K I,k J Q O,k K J I,k J G M,k E D Q,k E B I,k E T M,k J J S,k L B G,k K A L,k F G R]),
  ([P J M O,P L Q R,P F I L,P I L T,P A D E,N I K M,N E G I,N G K M,N D G I,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k O F M,k F J S,k D G T,k E F G,k E R O,k F E F,k F E G,k D F M,k F E O,k M Q S,k A Q D,k F A E,k D G S,k M R J,k F A Q,k D B T,k M L M,k F B J,k B B A,k G R D,k I I F,k J A D,k D B S,k G L L,k J F A,k J E S,k G L M,k F K K,k K R R,k G J I,k O B M,k O L Q,k L S A,k J M I,k O J Q,k A O J,k E T K,k L B G,k A O I,k M O L,k F G R,k E B I,k K A J,k G K A,k O L G,k M A G]), ([P L Q R,P A D E,P I L T,N E F L,P B D G,P F I L,N M O R,N E G I,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k O F M,k O L O,k E R O,k G D M,k F K B,k D R D,k M Q S,k M R O,k F A E,k A D R,k G L T,k D B T,k I E G,k M L M,k D R E,k B L F,k G R D,k G O F,k D B S,k G L L,k D G A,k D J F,k J A D,k G L M,k F K K,k B G L,k O L R,k O B M,k F K O,k F L Q,k G D D,k B J R,k K M D,k L B I,k B J J,k F A A,k A O O,k J K R,k J K D,k M A L,k G R S]),
  ([P A D E,N E F L,N G K O,P I L T,N M O R,P B D G,P F I L,N E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O L S,k D G T,k B F J,k E R O,k F J O,k F J R,k F K B,k D S B,k M Q S,k M R O,k F A E,k F J I,k D G S,k F K F,k D I I,k D B T,k M L M,k D S A,k F J T,k B L F,k G R D,k I I F,k I E J,k D B S,k G L L,k D Q O,k I S J,k J F A,k J E S,k A S E,k G L M,k D Q I,k O B F,k E B F,k F K M,k D K G,k D O A,k G K B,k J A E,k M O I,k F L O,k J Q G,k J Q B,k F G E,k E T K,k I S R,k K R R,k O D I,k G D E]), ([N J M O,P L Q R,P G M O,P D E K,N B F G,N M O R,P I L T,N E F L,N I L Q,P B D G,P G K L,N G K M,P F G L,N O Q R],[k A A B,k A A G,k A A K,k F L Q,k F S T,k D F L,k G D D,k D E K,k O I L,k B J S,k F A A,k B J J,k J R F,k J Q D,k M A L,k I J K]),
  ([N E G I,P B D G,N M O R,P I L T,N G K O,P F I L,P F L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F M,k O L O,k D G T,k B F J,k E R O,k F J Q,k F K B,k D R D,k D K O,k M Q S,k M R O,k F A E,k D G S,k B F I,k A K O,k M R J,k M L M,k D R E,k I B M,k F J T,k B L F,k I I F,k G T I,k F K I,k I A A,k D G A,k L L F,k I S J,k O L T,k F K K,k B G L,k O B F,k E E J,k E E M,k O B M,k F K O,k D K G,k I A M,k F L I,k O M A,k K R R,k E E K,k I A R,k J M G,k J M K,k B J O,k J Q O,k F L R,k I J K,k M A J]), ([P D E G,N G J O,N D F I,P E G I],[k A A A,k A A B,k A A K,k A A O,k A A R,k J L T,k I I I,k F B F,k K D J,k M R J,k F K I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N A D E,N E F L,N D F I,N F L Q,N I L Q,P J M O,N O Q R,N F L O,N M O R,P E G I,P I L T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k K R Q,k D G T,k K O I,k G B S,k M R O,k E E K,k D G S,k B I G,k E E J,k L A L,k I A R,k K O F,k F L J,k I A M,k B J O,k M J J,k L I A,k F L R,k F A I,k E E S,k M A J,k O M D,k E E G,k K R O,k G A E,k L A O,k M A T,k M O B,k A Q A,k F B E,k J R G,k I I I]), ([N E M O,P A D E,N D F I,N F L Q,P I M O,P J M O,N I L Q,N M O R,N O Q R],[k A A A,k A A B,k F A A,k F M E,k M A T,k M O B,k J K S,k F B E,k G R F]),
  ([P F I J,P D G O,P B D G,P B F L,P L S T,P F J K,P A D E,N E I J,N D I J,N F L Q,P J O Q],[k A A A,k A A B,k A A O,k M A Q,k I I I,k E S M,k F F S,k J F E,k G J M,k G K D,k K A B,k M G B]), ([N E F L,N O Q R,P L Q R,P B D G,P B F L,P J M O,N M O R,P F I K,P I L T],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k D S T,k O F M,k O G L,k B M O,k D G T,k K O I,k D T E,k I J K,k D M B,k D M D,k J B J,k D K O,k M R R,k F A E,k I J J,k D J A,k I D G,k D G S,k D J F,k B K T,k B O S,k I B S,k B O F,k I T Q,k B Q L,k O M B,k K O F,k O M E,k E O F,k F E L,k O L I,k A G J,k I E G,k D E A,k F E T,k I E M,k M K Q,k F T D,k O M D,k E S J,k L A I,k F F O,k O M G,k F B F,k M R I,k M R J,k G A J,k F D K,k O L D]),
  ([P J O Q,N J O R,N F L Q,P J M O,N D E F,N J K M,P B D G,N B E F,N E L Q,P F J O],[k L F G,k J M B,k F E T,k F F F,k O J E,k M A J,k E K J]), ([N F I J,N A B D,N O Q R,P F I K,P L Q S,P B D G,P E I L,P I L T,P J M O,P B E L,N F L O,N D E F,N F L Q,N J K M,N E L Q,N E L O,N E L S],[k A A B,k A A D,k A A O,k A A Q,k A A S,k B M M,k O F M,k O G L,k E Q K,k L L F,k F A E,k D J A,k I D G,k B D B,k L J E,k B K T,k G O K,k I B S,k I F I,k I O J,k I T Q,k F B E,k F B F,k K T G,k M Q M,k F D K,k O M J,k F T D,k D E A,k I E J,k O J E,k E G B,k E G D,k L R O,k O K R,k A T A,k E B I,k A S S]),
  ([N O Q R,P L Q R,N M O R,P J M O,P F I K,P I L T,P B D G,P B F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k D S T,k O F M,k O G L,k O L M,k O M I,k B M O,k D G T,k D T E,k I J K,k D M B,k D K O,k F A E,k I J J,k D J A,k A G G,k I B G,k I B J,k A L M,k D G S,k I B M,k B K T,k B O S,k I B S,k M G T,k A F L,k I D T,k B O F,k I T Q,k B Q L,k M G G,k B D E,k G F T,k G T I,k I A M,k E R D,k O M K,k B K Q,k I M K,k L R Q,k L R O,k E Q M,k D A L,k E O D,k E S L,k F E F,k F S A,k A G J,k I G B,k J L Q,k M A T,k I E M,k G G O,k G A E,k J F D,k O K L,k E F I,k F F S,k I E J,k L F T,k D E A,k F T D]), ([N K O Q,N F L O,P J M O,P F L T,P E G I,P B D G],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k D G T,k F S L,k M R O,k D G S,k I E J,k O J E,k F R J,k I E D,k K O F,k F E F,k G T I,k M M M,k E Q D,k F F D,k L R S]),
  ([P L Q S,N F L O,P B D G,P I L T,P J M O,P F I K,N J K M,P E G I,P D E L,N I K M,N L Q R],[k A A A,k A A B,k A A D,k A A R,k A A S,k D G T,k D K G,k F A E,k D G S,k F R R,k G Q D,k I E G,k I L R,k M I G,k A S F,k E F G,k F E F,k F E L,k A D L,k M O I,k K O F,k F F E,k G L G,k L R S,k E Q D]), ([P K L Q,P J M O,P B D G,N J K M,P F I K],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k D G T,k J A I,k J B J,k F A E,k D G S,k G R G,k I I J,k I S J,k A E M,k J M J,k M J J,k F E T,k E G T,k I T A]),
  ([P F L Q,P G J K,P E G I,P I J M,P J M O,P F I K,N E L S,P L Q S],[k A A B,k A A G,k A A K,k A A R,k L J O,k D K G,k M D Q,k K O G,k O L I,k E E F,k G T Q,k J L T,k F R R,k A K D,k I J K]), ([N A D E,N F L Q,N D F I,N I L Q,P J M O,N M O R,P E G I,P I L T,P F L T,N E I J,P A D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k O F J,k E E J,k A D K,k M Q S,k M R O,k D J A,k I A M,k G T I,k I A K,k F L G,k F L B,k B T O,k O B M,k O M E]),
  ([P G J K,N F I J,P B D G,P I L T,P J M O,P F I K,N M O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O L O,k D G T,k D K D,k D M B,k D S B,k D K O,k M Q S,k F A E,k D J A,k A F M,k D G S,k I B I,k O M Q,k D S A,k I B M,k B K T,k B O S,k I B S,k A F L,k B O F,k O B F,k D Q O,k L L F,k I T Q,k B Q L,k E F D,k F B E,k B K L,k D K G,k D Q F,k O M B,k K T G,k O M R,k O M S,k O L I,k A L M,k B D E,k G L G,k I O S,k G F T,k O M M,k O M K,k O B M]), ([N F I J,P J M O,N M O R,P F I K,P I L T,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k O M T,k D G T,k D M B,k J B J,k M Q S,k D A I,k F F A,k F S L,k D G S,k O M Q,k F E M,k J M J,k O B M,k O B F,k I E G,k J Q M,k D K G,k O M L,k F R R]),
  ([P E F L,P J M O,N M O R,P F I K,P I L T,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O L O,k O O A,k D K D,k D M B,k D M D,k J B J,k M Q S,k F A E,k D J A,k A F M,k A L M,k J A I,k L O F,k D J F,k B K T,k B O S,k A G I,k I D Q,k O B F,k I T Q,k B Q L,k O M B,k O M M,k O M O,k O B M,k O M L]), ([P J M O,P B D G,N M O R,P I L T,P F I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O O A,k O O B,k D G T,k D M B,k D M D,k J B J,k M Q S,k F A E,k D J A,k I I I,k J A I,k J A J,k L O F,k K O I,k D G S,k D J F,k B K T,k B O S,k O B F,k D Q F,k I T Q,k B Q L,k D K G,k O M B,k J L T,k K O F,k F E L,k F R J,k M J J,k I E G,k O B M,k E R S,k F R R,k M K Q,k K O G,k O M I,k E S J,k D E A,k F E T,k J Q R,k F T D,k J M E,k J Q K,k E S R,k I A M,k L B T,k L D A,k O G B,k F F O,k G A E,k J T K,k K A I,k K A S,k K S G,k J Q L,k G R R,k E E G,k E T F,k J J T,k J G B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F L O,N G M R,N M O R,P M O Q,N G K M,P E G I,N E F S,P G K L,P B D G,P F I L],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k A A R,k D G B,k B Q D,k M M F,k M R O,k D F S,k B S F,k B O O,k D Q F,k I J B,k M G Q,k I J J,k A K B,k B F D,k J Q F,k J L T,k A T E,k E S I,k F F M,k L E B]), ([N B F L,N E F L,N F L O,N G M R,N M O R,P E G I,P B D G,P F I L],[k A A E,k A A K,k A K D,k G D M,k J L T,k B T B,k E S I,k J R L,k K R O,k F F M]),
  ([N B F I,N G I L,P B F L,P M O Q,P B D G,P G K L,N G K M,N M O R,N E F L,N F L O,N G M R,P E G I],[k A A G,k A A K,k A A Q,k A A R,k O E S,k D A S,k J L T,k D R D,k G A G,k D B E,k E S I,k F S A,k K R O,k F F M,k A T E,k J R I,k I E K,k M A T,k O B E,k I J K,k D K G,k F R R]), ([N E F L,P M O Q,N M O R,P I L T,P B D G,P F I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F M,k O G L,k O L O,k O O D,k D G T,k G D M,k D R D,k J B J,k D K O,k F A E,k D J A,k D O J,k F L Q,k F S T,k D G S,k I B E,k J E B,k D R E,k M T K,k I B M,k B K T,k B O S,k I B S,k M G T,k G D I,k B O F,k B E I,k B J R,k D E L,k D J F,k D D T,k B E S,k I T O,k I T Q,k B Q L,k B M E,k F J K,k B J J,k D D L,k K O G,k O M B,k K O F,k D B E,k E O F,k F E L,k F S A,k A G J,k I E G,k I E R,k M K O,k A T M,k O O E,k O O F,k O O G,k G J I,k I I J,k I I R,k O B E,k D K G,k F R R,k M J S,k O I L,k F K O,k F A A,k K F Q,k A O O,k E E F,k J I I,k J K L,k G K Q,k K D D]),
  ([P B F I,P M O Q,P I L T,N M O R,P B D G,P F I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F M,k O G L,k O L O,k A K B,k O O D,k O O I,k D G T,k I I I,k D K B,k D R D,k D K M,k D K O,k F A E,k D J A,k I J B,k D O J,k D G S,k D R E,k D L M,k I B M,k B O S,k G J K,k I B S,k G D I,k I I J,k B S M,k O D K,k D L O,k B Q L,k O B E,k D L J,k G T I,k B K L,k E Q K,k E R B,k I F G,k L F A,k L F D,k L J I,k F B T,k D K R,k M Q D,k B Q S,k L J M,k A R I,k F E D,k L F K,k J Q S,k F F M,k M A A,k M J Q,k E D G,k I I E]), ([N I L Q,P G M O,P M O Q,N D E F,P I L T,P D F L],[k A A D,k A A S,k M J S,k D K J,k O G L,k F A E,k I D S,k I L R,k M A L,k E Q F]),
  ([P K L Q,N D E F,P F I K],[k A A A,k A A B,k D G T,k J A I,k D G S,k E Q K,k I M L]), ([P M O Q,P B D G,N M O R,P I L T,P F I K],[k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F M,k O G L,k O L O,k O O D,k O O I,k O O J,k G D M,k D K B,k D R D,k D K O,k F A E,k D J A,k D O J,k A L M,k E M M,k D J R,k D R E,k I B M,k B K T,k B O S,k G D I,k I D T,k D J T,k O D K,k I T Q,k B Q L,k D L J,k G T I,k O M B,k O O L,k O B E,k B K L,k D A B,k D K G,k L F M,k O O K,k F F M,k J R I,k M A T,k M F R,k F S A,k D K R,k I E I,k F E R]),
  ([P B D G,P F I K,P I L T,N M O R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O L O,k O O D,k O O M,k D G T,k D R D,k J B J,k D K O,k M Q S,k F A E,k D J A,k F S T,k G D D,k D G S,k M T K,k I B M,k B K T,k B O S,k O B M,k B O F,k D D T,k I T Q,k B Q L,k F R J,k I E J,k O M B,k I E D,k I L O,k K O F,k L K A,k F E I,k A L M,k G T I,k M Q O,k I D T,k E Q D,k F F G,k M G G,k L T F]), ([P E F I,P F I M,P K M O,P I O T,N B F I,P F I O,N E K S,N K L T,N E K O,N K O Q],[k A A G,k L I R,k K T E,k L D K,k D L K,k E M Q,k O D L,k M Q F]),
  ([N J M O,N B F I,P Q R T,N K O Q,P I J O,N F L S,N D E F,P I O T,N K L T,P F I O,N E K S,N E K O,P D G J,N D F I,N M O R],[k A A D,k A A G,k A A O,k A A Q,k F S T,k D R D,k M G G,k K F R,k D R E,k O O Q,k E Q K,k L T G,k M F J,k F R A,k M T Q,k O A L,k O D L]), ([P F I M,P J M O,N F L O,N J L S,N D E F,N G I M,P K M O,P I O T,N B F I,P F I O,N E K S,N K L T,N E K O,N K O Q,N F K O],[k A A D,k A A G,k O O Q,k L T I,k E Q K,k F S B,k L R Q,k O A B,k F Q O]),
  ([N B F I,N K O Q,N D F I,N D E F,N F L O,N J L S,P I O T,P F I O,N E K S,N K L T,N E K O,P M O T,P D G J,P Q R T,P I J O,N F L S,N M O R],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k A L A,k O O R,k A S F,k M G G,k M R O,k D I K,k D M D,k I L E,k A M A,k F R J,k I K S,k L I T,k O O S,k E M O,k E Q M,k M Q Q,k I M K,k F T A,k E M I,k M M M]), ([N G M O,N M O Q,P I O T,P F I K,N M O R,P I K T,P L S T,N B D G,P B D F,P F L T,N E L S,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k G A E,k I B S,k D J B,k D Q R,k B M O,k E J G,k A F E,k D R D,k J B J,k L L F,k F A E,k D T L,k D R R,k M S B,k O B M,k E L A,k D R E,k D Q Q,k J B O,k F B S,k E L R,k E T Q,k F L B,k F R J,k F S L,k L D L,k D Q F,k D M K,k A F I,k L L O,k D B M,k I L O,k K E S,k K O F,k L K A,k M L Q,k D D M,k F Q R,k I F A,k G E T,k D D K,k I D O,k I D T,k G T I,k D J O,k E B B,k E Q I,k I B D,k I L D,k K L I,k M F F,k D F J,k D G R,k F T J,k O O T,k I I I,k E Q K,k F B E,k F B I,k L I R,k M M M,k D L K,k O D L,k M Q E,k I I S,k F B Q,k K F R,k M Q Q,k F T A]),
  ([P B F I,P G M O,P F I K,P I L T,P D E L,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k A K B,k O F M,k O G L,k D G T,k I I I,k M M F,k A F F,k D K M,k D K O,k M Q S,k A F Q,k I J B,k D J A,k A G F,k D G S,k D L M,k I B M,k B S F,k G J K,k I B S,k M G T,k I I J,k I I K,k D L O,k L L F,k A B G,k E D G,k E F D,k F B E,k F B I,k O B F,k D Q F,k E B B,k E B D,k K T D,k B K L,k D K G,k K G L,k K I D,k K I O,k K I T,k K J D,k D K I,k B G S,k A F J,k I I T,k A E D,k J I K,k G M O,k A D Q,k G K O,k M F D,k K B G,k A M K,k K R J,k K S M,k G S T,k E Q K,k I F G,k L F D,k L J E,k L J I,k E B O,k D J O,k K M E,k K M F,k A B Q,k G I K,k G I O,k F T J,k G A G,k G K K,k M Q E,k M Q J,k M Q L,k K B E,k E L Q,k F B Q,k K F R,k M Q Q,k F T A,k L D O,k O B M,k O D O,k D L F,k D L L,k F D A,k L I S]), ([P E F I,P K O Q,N K L T,P I Q T,P D G J,N D F I,P F I Q,N E L S,P F I O,N E L Q,P I R S],[k A A A,k A A B,k O E S,k L J G,k L F D,k L J I,k I M K,k D L L,k K M E,k F B I,k O D O,k F T J,k M Q J])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N O Q S,P O Q T,N F O R,P B D F,P D G M,P J M R,N J O Q,P G R S,P F G R],[k O E S,k M T S,k M E K,k G A G,k I E B,k K M G]), ([N I O Q,P J M R,P I O T,N J Q S,P F G M,N K L T,P K O Q,N E L S,P E F O,P B D F,P D G M,N J O Q,P F G R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k O E S,k D L I,k D L J,k F R B,k D O R,k L J T,k M Q S,k D O K,k O B M,k D I O,k F S E,k D L D,k D D I,k M M B,k D D E,k O Q E,k L J S,k O D O,k M D I,k O A M,k D G M]),
  ([P K O Q,P D G M,P B D F,P L Q S,N M O Q,N E L S,P E I O,P I O T,N K L T,P E F O,P E K L,P D E K,N F L S,N F L O,N D E F,P I Q T,P D G J,N D F I,P F I O,N E L Q,P I R S,N J O R],[k A A D,k A A G,k A A K,k A A O,k A A Q,k O E S,k D A B,k A L A,k A S F,k F Q S,k I B A,k L J T,k L K R,k M G G,k A M A,k O B M,k D L F,k D O M,k G D D,k F D A,k F R A,k O Q D,k B A S,k E E E,k E Q K,k E Q F,k E Q J,k J I I,k L R Q,k M A Q,k M F K,k F Q Q,k O Q F,k B R A,k L K Q,k G D K,k M T S,k G K R,k G A G,k K B Q,k K M G]), ([N D E F,N M O Q,N M O R,P I L T,P F I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F M,k O G L,k O L O,k O O L,k O O O,k B M O,k D G T,k D K B,k D K D,k D R D,k D S B,k J B J,k D K M,k D K O,k M Q S,k A K O,k F A E,k D J A,k A L L,k A L R,k O B F,k I D G,k D G S,k D R E,k D S A,k D L M,k I B M,k E R O,k B O S,k I B S,k M G T,k I D Q,k I D T,k D K G,k I B K,k A L G,k D Q O,k D L O,k L L F,k B Q L,k A L A,k B D R,k M G G,k D K I,k D Q F,k G F T,k O Q A,k A B J,k E B B,k E B D,k O Q B,k E D Q,k A M D,k K G K,k K G O,k K G R,k K I D,k K I O,k L L A,k F Q S,k O Q G,k F R J,k F S L,k L D L,k L D M,k D B M,k I L O,k L K A,k D D M,k E D R,k D D K,k E E D,k E Q I,k D J O,k I L D,k J I I,k M F F,k G L S,k G K O,k D G R,k O O R,k D I K,k K B J,k K B I,k O O S,k E M O,k E Q M,k M Q Q,k I M K,k F T A,k E M I,k M M M]),
  ([N F I J,P D E K,N E F L,P J O Q,N B F I,N E F I],[k A A B,k A A K,k A A L,k A A O,k A A Q,k E D J,k O J Q,k D L R,k L A K,k B K A,k B J J,k I A S,k J Q D,k O B F,k G K B]), ([N E G M,P D G M,N D E G],[k A M K,k A M L]),
  ([P D G M,P G M O,N E F L,N D E G,N E K O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k O Q K,k K I D,k M M F,k K R O,k K S Q,k I A T,k J Q D,k D Q F,k I J J]), ([N M O Q,P F I K,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O L O,k O O O,k O Q I,k D G T,k D K B,k D R D,k J B J,k D K O,k M Q S,k F A E,k D J A,k A F E,k A F F,k G S M,k D G S,k D R E,k I B M,k B K T,k B O S,k E L A,k D J F,k L L F,k I T Q,k B Q L,k G T I,k O Q A,k K O F,k O Q B,k O Q L,k F R J,k E B D,k O B M,k A B B,k G F A,k G F D,k G D D,k A B A,k B J D,k O L I,k B I S,k B J E,k D E A,k E S R,k B J B,k F T D,k J F O,k O G D,k G R F,k O B F,k O J Q,k D K G,k L D A]),
  ([N D G M,P M O Q,P I L T,N B D G,N M O R],[k A A D,k A A K,k A A O,k A A Q,k A A R,k E B D,k E J M,k O L O,k A F E,k G F A,k G F D,k E L A,k B J D,k L M F,k B J E,k M J S,k B J B,k D K G,k O G D,k O B F]), ([P A B D,P E K L,N I L Q,N M O R,P I L T,P M O Q],[k A A K,k A A Q,k O L O,k G E T,k D R D,k G F A,k G F D,k D R E,k B J D,k L G E,k B J E,k A O Q,k L D B,k F A A]),
  ([P E J O,N E F L,N I L Q,P M O Q,N M O R,N G K O,P I L T,N B D G],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k D T R,k O L O,k K O I,k A F E,k B J Q,k D S B,k D K O,k E L D,k B J K,k I A R,k D S A,k I B M,k B J J,k L K B,k O Q Q,k E B B,k A M D,k K O G,k D E A,k O F Q,k F T D,k M O B,k L D A,k E S L,k I A M]), ([N E F L,P L Q S,P M O Q,N M O R,P I L T,N D F I,N G K O,N B D G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k O L O,k O Q O,k D G T,k K O I,k D T D,k A F E,k A F F,k D R D,k D S B,k D K G,k D K O,k I B K,k D G S,k I B L,k E L A,k E L D,k O Q K,k D S A,k O Q R,k I B M,k K O F,k L G L,k L F Q,k L K B,k D B E,k D G L,k F S A,k D G K,k E L G,k B G E,k K O G,k O F Q,k M O B,k E S L,k F B E,k I A M,k I I I,k F L I,k L D B,k O G B,k F A A,k J Q R,k J R G,k I J K,k M A T]),
  ([P J M O,N F L Q,P M O Q,P F J K,N M O R,N D E F,N D F I,N I L Q],[k A A A,k A A B,k A A D,k M B B,k M O B,k E Q S,k D A L,k F B E,k G O L,k F S A,k I M K,k M A T,k E G F]), ([P L Q S,N D F I,N M O R,P M O Q,P F J K,N B D G,P I L T,P F K L,P F L T,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A Q,k A A R,k O E S,k D T M,k O F M,k O G L,k O L O,k O Q S,k G D M,k D K B,k A F E,k D R D,k D K G,k D K O,k M Q S,k I D G,k I B K,k A L M,k G T I,k D J R,k E L A,k D R E,k D R K,k I B M,k G F T,k I D R,k A L A,k O O K,k D J T,k L G E,k O B J,k O D K,k E B B,k O Q T,k D G L,k D L J,k A Q G,k D O J,k F S T,k G A G,k D O I,k K F D,k K F G,k K Q R,k F Q S,k L F K,k L G D,k L K O,k E Q J,k F E D,k F S A,k D K R,k L F L,k M M A,k F B T,k D L E,k L F D,k I E A,k E Q K,k M E I,k M A Q,k O D M,k G D K]),
  ([P F I K,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k O F M,k O G L,k O L O,k O O O,k O Q M,k B M O,k D G T,k D R D,k D S B,k D K M,k D K O,k F A E,k D J A,k A F F,k O Q O,k D G S,k D R E,k D S A,k I B M,k B K T,k B O S,k I B S,k M G T,k O Q K,k D M E,k L L F,k I T O,k I T Q,k B Q L,k B R F,k B G L,k O R A,k L K B,k O B F,k G R G,k I I J,k J A I,k M A R,k O O L,k E I B,k J M I,k G S T,k G T F,k G T O,k E T F,k O Q L,k G Q L,k L E G,k D G L,k B F D,k G E G,k G A G,k M G Q,k E B B,k M R G,k I K T,k E G S,k O F Q,k K R L]), ([P K L Q,P D E F,N F I Q],[k A A A,k A A B,k A A K,k A A L,k I J R,k L T R,k J M M,k F I R])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D E F,P M O Q,N D I J,N F I L,N M O R,P J M O,P E F I],[k A A K,k A A O,k A A Q,k A A R,k G S Q,k O R D,k O B F,k D K G,k L S M,k M O B,k F J K,k K G B]), ([P L Q S,P M O Q,N M O R,P I L T,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O G L,k O L O,k O R B,k D K G,k M R O,k I B K,k B M Q,k M O B,k E M L,k F B K,k F I J,k B M R,k A F S,k I D A,k F O G,k I E M,k F O D,k L S M,k L G D,k O G M,k O R E,k F E D,k F A A,k A Q L,k J Q T,k J R T,k I G B,k G K F,k K Q I,k E E D,k J K M,k J L B,k K D G,k J I T,k G K Q]),
  ([P M O Q,P J M O,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k O G L,k O R B,k O R F,k M M F,k D M B,k D M D,k M R O,k F A E,k F M O,k O B F,k O B D,k D J F,k F B K,k F I J,k L Q K,k L Q G,k I J R,k I L I,k I Q S,k D T A,k I D A,k D B R,k D K L,k O R E,k F A R,k E Q S,k B L G,k I O E,k M K Q,k F D D,k F B A,k J M D,k I G E,k K S D,k K S I,k E E D,k E Q F,k M B F,k G A G,k M D R,k E R L,k K S F,k F E D,k J R B,k J S D,k I G L,k G K G,k E T F,k J G B]), ([P K L Q,P B D G,P D G J,P E I K],[k A A A,k A A B,k D G T,k I Q S,k D G S,k J M E,k I G E]),
  ([P E F G,P A D F,P D F I,P J O Q,P D G J,N O Q R,N G I L,P D E L,N D G M,P B D I,P I L T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k A S T,k G M F,k I E M,k F M I,k D K O,k M K Q,k M R O,k F A I,k G S J,k I B M,k F B A,k B B F,k A D K,k K S D,k K S K,k K S L,k A O A,k G L R,k G G I,k E B D,k O R I,k O B F,k B K L,k D K G,k L E T,k L F G,k F O D,k F F O,k O K I,k I G B,k L F T,k J F B,k F F S,k G I K,k L L A,k J T K]), ([N B I J,N F J O,P D E F,P B D G,P D G O],[k A A K,k A A O,k A A R,k K A Q,k J M M,k M R J,k F I T]),
  ([P J M O,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k O L O,k O R B,k O R G,k D M B,k D S B,k M Q S,k M R O,k F A E,k F M O,k D S A,k E I D,k E M L,k F B K,k F I J,k F M R,k L Q G,k D Q O,k A F S,k I D A,k O B M,k D B R,k D Q F,k L O D,k G A E,k F A R,k M J J,k L Q J,k B L G,k F A I,k A Q L,k E F A,k M K Q,k L O E,k L Q I,k A Q K,k A E A,k F B A,k F E T,k F T D,k O R J,k B B M,k E Q F,k B B L,k G E E,k G S Q,k E B D,k O R D,k O B F,k D K G,k L S J,k L S L,k F F O,k F K Q,k O R K,k G K F,k J F K,k E E G,k K B F,k K J L,k G K O,k J I M]), ([N I L Q,N M O R,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k O G L,k O L O,k O R B,k O R L,k D G T,k G D M,k D R D,k D K O,k M Q S,k M R O,k F A E,k A F M,k D O J,k F G Q,k F L Q,k F O R,k F S T,k D J R,k I B E,k M M I,k D R E,k M T K,k I B M,k E M L,k F B K,k F M R,k L Q G,k G D I,k D J T,k B J R,k B R Q,k D E L,k D J F,k B A F,k B R K,k A F S,k I D A,k O B M,k D B K,k L L E,k I D B,k B J J,k B R G,k D D L,k L O M,k K E I,k I D G,k I E M,k F O D,k G D D,k F A O,k F O G,k E E T,k B L G,k A Q G,k I F D,k L S M,k O Q Q,k M J S,k K M D,k F J K,k F F M,k B D T,k A T B,k G S T,k O J B,k E Q D,k I A M,k K O J]),
  ([N M O R,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O R B,k O R L,k O R M,k D G T,k G D M,k D R D,k M R O,k F A E,k F O R,k F S T,k D K G,k M M I,k D R E,k M T K,k F I J,k L Q G,k O B F,k D E L,k D J F,k B R K,k D B K,k D D L,k L O M,k L T R,k F A O,k G S Q,k I M A,k E Q D]), ([P K L Q,P D E F,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k O R O,k D G T,k J D O,k M M T,k O B A,k M R O,k F A E,k D G S,k O D R,k D J S,k I S J,k F R Q,k F J T,k M I S,k L E A,k G T M]),
  ([P A B D,P G I L,P I L T,P D E F],[k A A K,k O J O,k G E J]), ([P K M S,P B D I,P A B F,P L S T,N K M O,P F G K,P G K M,P G I K],[k A A A,k A A B,k A A D,k A A S,k M E T,k D G T,k F A E,k G K D,k D G S,k I S Q,k J Q G,k F G A]),
  ([N I K M,N O Q R,P B D I,P L Q S,P A B F,P L S T,N E G I,P F K M,N K M O,N K M S,P I K T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k F J S,k F G A,k F K T,k D J M,k D G T,k E R O,k M O R,k F A E,k I A K,k G J Q,k D G S,k A K O,k M I F,k E T D,k J Q G,k G T I,k G K B,k G K D,k L A J,k M G G,k F G J,k K A E]), ([P G I K,N D I K,N K M S,P F G M,P F G L,P I L T,P G L T,P G M T,P I K M,N E F L],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A S G,k O R O,k D I R,k D Q D,k J D I,k O B A,k F A E,k A S J,k K O F,k F G D,k D J S,k I S M,k L O T,k F E G,k E R O,k O B M,k O B I,k J D A,k I A E,k I A G,k F L E,k F K L,k I A M,k I T T,k J A A,k E S S,k G A S,k M M Q,k J A G,k G D J,k L B J,k O D F,k F G E]),
  ([N D I K,P I K M,N E F Q,N E F S,N E F L,P I L T,P G I L,N A B D,N K M S,P F G M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k D B T,k K O I,k D Q D,k O B A,k D K O,k M R O,k F A E,k D A R,k D B S,k D J S,k D S Q,k F G D,k B L I,k D G I,k O B M,k O S A,k F E M,k F J T,k I E G,k B F O,k E B B,k E B E,k B F M,k K J M,k I A M,k D F I,k F T D,k E S M,k E S S,k M M Q,k M R I,k M R J,k O E Q,k D O Q,k G A J,k O D I,k K L D,k L I G]), ([N G I K,P D I K,N G K O,N K M S,N E F L,N A B D,P I K M,P I L T,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A S I,k D A T,k D B D,k K O I,k D Q D,k I L L,k O B A,k F A E,k A S K,k K E D,k F J T,k F R J,k D J S,k M I S,k I E G,k B F O,k O B M,k G T M,k E B B,k B F M,k I A M,k A M R,k E S M,k E S S,k A M D,k A M Q,k K Q E,k L E E,k K O G,k E B F,k O B I,k D E A,k J Q G,k F T D,k I J F,k M M Q])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I K M,N K M S,N A B D,N E F L,N G K O,P I L T,P G I L,N E F Q,N E F S,P F G M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k O G L,k O R O,k O S B,k K O I,k D I R,k O B A,k F A E,k O S D,k D J S,k I I F,k K O F,k L O T,k E R O,k I D M,k J D A,k K F A,k F L E,k E B F,k I A M,k J Q G,k E E J,k G J S,k J E S]), ([N K M S,P F K M,P L Q S,N G K O,N A B D,N E F L,P I L T,P G I L,N E F Q,N E F S,P F G M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k O F M,k O R O,k O S E,k D G T,k K O I,k D Q D,k D K O,k F A E,k D J A,k M L M,k J B R,k F L A,k F R I,k D G S,k I I F,k B I A,k I A K,k K O F,k I A R,k E E J,k E R O,k A M Q,k G L L,k J E S,k E B F,k F K K,k O R T,k O B M]),
  ([P G I L,P D E F,P I L T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k A A S,k D B T,k O F M,k O R O,k O R Q,k O R R,k D G T,k D K O,k M Q S,k M R O,k F A E,k M L M,k M R T,k O B F,k D G S,k O B K,k I I F,k M G S,k M I B,k M I G,k M I S,k M J D,k G S T,k G S R,k G T I,k G T M,k G T O,k F J A,k F I J,k F I M,k K O I,k B K T,k B L J,k I T Q,k O S F,k M Q T,k F L K,k F S J,k I A R,k K O G,k A M Q,k A M D,k E B F,k E B B,k I E G,k F E M,k I S Q,k K O F,k F K T,k E R O,k I A J,k I A A,k E E J,k F K J,k J E S,k O R S]), ([P K M S,P D E F,P I L T],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k O R O,k O S G,k D G T,k O B A,k D K O,k M Q S,k M Q T,k M R O,k M K K,k D G S,k D J S,k O B K,k D B B,k F R Q,k F K J,k F L K,k F O J,k F S J,k F R F,k J D A,k B J K,k B R I,k D D M,k B J J,k B R G,k D D L,k G S T,k I A A,k F J A,k M D M,k B Q M,k G S O,k B Q L,k F I J,k G T I,k I I O,k M F L,k K O G,k K Q E,k E E F,k E S S,k G L Q,k J F E,k L G R,k G K D,k E T O,k J Q D]),
  ([P B D G,P D G O,P A B F,P I K M,N A L M,N I M O,P L S T,N F L M,P D G M],[k A A O,k A A Q,k A A R,k J R L,k M R O,k G K D,k K A S,k M G G,k J L I,k K A D,k A D B,k J L G,k E I F,k B O I]), ([P J K M,N E F L,P I L T,P D E F,P A B F],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k O R O,k O S G,k O B A,k D J S,k F R Q,k I K E,k J D A,k J T F,k K Q F,k L Q B,k J M M,k E T G,k F I R,k J M I,k L O R,k G J L]),
  ([P A B D,P D E I,N A L M,P I K M,P D E F],[k A A K,k A A O,k A A Q,k A A R,k G E E,k J F O,k M R O,k J L M,k F I J]), ([N F I K,P B D G,N I L Q,P F G O,N O Q R,P A B F,P I L T,N B F K],[k A A O,k A A Q,k A A R,k A K A,k M R O,k E M L,k K A S,k G J L,k F F O,k L S J]),
  ([N J K M,N E I L,P A B F,P I L T,N A B D,P D E F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F K,k O R O,k O R Q,k O S G,k O S I,k E L O,k E T A,k O B A,k D K O,k M R O,k D J A,k M R T,k O B F,k F K B,k M K Q,k F L L,k F O K,k F S K,k O B O,k A F G,k D J S,k I A K,k D K G,k F B A,k I A R,k B R I,k K O M,k G B J,k F L E,k F K T,k B R G,k A M D,k G S F,k I K E,k J D A,k J E M,k G S T,k E B B,k J S R,k F J A,k A T R,k J L G,k B A B,k O S M,k A K B,k J L T,k E S J,k L B T,k F F O,k A T J,k O S J]), ([P D E I,P A B F,P I L T,P D E F],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k O F M,k O R O,k O S I,k I A M,k O B A,k D J A,k O B O,k D J S,k I A K,k F L E,k F K T,k G S F,k I K E,k O S L,k O S O,k J T F,k O S K,k J M M,k B D E,k F I R,k L O R]),
  ([N D E I,P D E F,P I L T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k A L D,k O R O,k O S G,k O S I,k D G T,k E T A,k O B A,k M R O,k O B O,k D G S,k L L M,k D J S,k E S S,k D B B,k B Q L,k F R Q,k F R F,k G T I,k J D A,k K Q E]), ([P J K M,N F I L,P D E F,N B L M],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k J T F,k O B A,k J M M,k D J S,k F I R,k L O R]),
  ([N F I L,N E G J,P I K M,N A L M,P D E F,P B E G,P G K L,N O Q R,N K M O,N I L Q,P F G O,P F G K],[k A A I,k A A K,k A A O,k A A Q,k A A R,k F I L,k L S J,k L Q R,k A F E,k M R O,k F F O,k F K Q,k K A S,k B G O,k J L I,k I A A,k J F K,k E E F]), ([P G J K,P D E F,P I L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O R O,k O R Q,k O S G,k O S I,k O S R,k D D M,k D S B,k O B A,k M Q S,k M R O,k D J A,k A F B,k O B F,k F K B,k M K Q,k O B O,k I A M,k O S Q,k D D L,k M K L,k D J S,k I A K,k D K G,k F B A,k K O M,k A B L,k F A O,k F L E,k F K T,k F L B,k E D B,k G S F,k I K E,k O B M,k O S T,k G S O,k F I J,k J T D,k J F E,k J L T,k E E F]),
  ([P D E F,P I L T],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k O R O,k O S I,k O S R,k O T A,k O B A,k M R O,k O B O,k I A M,k O S Q,k D A I,k F S K,k D J S,k F R F,k F L E,k I K E,k J D A,k O S S,k L Q B,k G S O,k E D J,k F I J,k J T D]), ([P F L M,N A B F,P A G I,N B L M,P M O R],[k A A O,k A K G,k J D A,k A K I,k E E B,k A D F])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D G J,P F I J,N O Q R,N J K M,N D F K,P F I K,P I K M,P B D F,P L S T,N D E F,P G J K],[k A A B,k A A D,k A A K,k A A O,k A A Q,k B O K,k O O L,k K D L,k K E Q,k K E T,k B O I,k O B F,k I O J,k I B M,k I D R,k K I S,k L J L,k F T D,k M T M,k M A Q,k F Q S]), ([N A B F,N B L M,P L S T,P F K M,N D E F,P F I K,P I K M,P B D F,P M O R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k J T D,k A B G,k J S L,k J B F,k J D S,k J B J,k F A E,k E D J,k A J S,k I M K,k A D A,k E D Q,k J T E,k E I I,k F E M,k F R J,k O T D,k O B M,k E R E,k L Q B,k F S J,k O T E,k E B B,k J L Q,k I F R,k J S T,k M G G,k E R D]),
  ([P F L S,N E F I,N D G J,P I K M,N F L M,P E F L,P L S T,P B D F],[k A A D,k A A O,k A A Q,k A A R,k A A S,k G Q B,k I F R,k I D T,k M R O,k F A E,k K G A,k L O T,k E J T,k F E M,k J F G,k J L Q,k E B B]), ([P F I J,N J K M,P F K M,P B D F,N B L M,P F I K,P I K M,N D E F,N F L M,P L S T,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k J S L,k O O L,k E R E,k I M K,k J A K,k J B J,k F A E,k O B F,k E Q O,k D J F,k L O T,k G B K,k D B L,k F E M,k F R J,k O B M,k F S E,k O T E,k L T O,k O T G,k D A B,k M F T,k M G G,k M G J,k M A S,k E R D,k E R J,k G B O,k J S T,k G S G,k I Q D,k J L Q,k J L K,k E B B,k J F G,k J L E,k E K B,k K L B]),
  ([N J K M,P G J K,P I L T,N F L M,P I K M,N D F I,N B L M],[k A A B,k A A D,k A A E,k A A I,k A A O,k A A Q,k A A R,k A A S,k O G L,k O R O,k O T A,k F B L,k O B A,k D K O,k M R O,k F A E,k M R T,k B Q M,k D J S,k F B K,k L O T,k F B O,k B Q L,k F E M,k B O I,k O T F,k O T I,k A B F,k E Q K,k A D K,k K R B,k G M A,k I S F,k K E Q,k F D T,k F R Q,k G F T,k I E G,k E B B]), ([P G J K,N F L M,P I L T,P I K M,N D F I,N B L M],[k A A D,k A A E,k A A O,k A A Q,k A A R,k A A S,k O T A,k O T J,k O B A,k F A E,k L Q A,k D J S,k E Q D,k M J G,k I L R]),
  ([N F L M,N B L M,N D F I,P I L T,P I K M],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k O R O,k O T B,k O T K,k O B A,k M Q S,k M R O,k E A A,k J E G,k D E D,k F S L,k D J S,k F B K,k D T T,k F S J,k O B M,k J T D,k J B I,k L Q B,k F T D,k E M J,k E Q K,k M M Q,k M R J,k I M O,k K R B,k F T F,k O B I,k O F R]), ([N G J K,N B L M,P I K M,P I L T,P F L M,N I L Q,N B F L,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k O G L,k O R O,k O T B,k D E A,k D I R,k F F A,k F S L,k O B A,k M Q S,k M R O,k J S M,k J D A,k J E G,k D A M,k A S F,k D J S,k O B M,k A L L,k K F A,k F S J,k F G F,k F R Q,k F T D,k M O A,k M Q T,k A M T,k D B T,k I E G,k K E A,k O B I,k E S S,k D D F,k A I L,k I O R,k I O O,k O D D,k M M O,k M M Q,k D G O,k F S O,k E J Q,k I R S,k G G I,k J O J,k E B E,k K L D]),
  ([N I J O,N D G J,P G I L,P I L T],[k A A D,k D A Q,k F E G,k D A O,k G O A,k E F J]), ([N B D G,N K M S,P F L M,P M Q S,P I L T,P F M T,P G K M,N D G J,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k O G L,k O R O,k O T B,k E B B,k E J L,k D G T,k E J G,k D F O,k E A D,k O B A,k M R O,k J D A,k G F Q,k G G B,k K F E,k D G S,k K E D,k D J S,k K E S,k I O O,k I O Q,k I O R,k F G F,k F R Q,k F R J,k G A S,k G G I,k O T O,k O A R,k I Q D,k E J T,k M M Q,k K L A,k G D J,k F R L,k O D F]),
  ([P J K M,N B L M,P I K M,P F L M,N G K O,P I L T,P F M T,N D G J,P G J M,N I L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k A K G,k O G L,k O R O,k O T B,k D D Q,k M O A,k A S E,k D I R,k O B A,k M Q S,k M Q T,k M R O,k F A E,k A K I,k J S F,k J D A,k A K O,k D F O,k O B I,k D J S,k A L L,k E R O,k O T Q,k F R Q,k E T R,k J Q F,k I E G,k I L R,k O T O,k A J K,k F F J,k F E M,k A J L,k O B M,k K O F,k K Q Q,k G O S,k I O O,k I O R,k J E T,k E Q A,k M M Q,k E B F,k I Q D,k G D J,k J O J,k M B E,k O D F,k F G E]), ([N B L M,P I K M,P I L T,P F S T,P F M T,N D F I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k O G L,k O R O,k O T B,k O T L,k D I A,k O B A,k M R O,k F A E,k J E G,k A K O,k A K G,k J D A,k J S M,k J E D,k D J S,k F B K,k E R O,k A K I,k A L L,k F G F,k F R Q,k B K T,k O O L,k E T R,k L M R,k I T Q,k O B F,k A J K,k D K G,k A J L,k O T M,k J O Q,k K E Q,k E O K,k O T R,k F G K,k K E F,k I O R,k G B R,k I Q I,k F E M,k I E G,k E B B,k G F I,k G G I,k K M O,k E J T]),
  ([N B D G,N D G J,P I L T,P F M T,P F L M,N G K O,P I K M,P D I L,P F Q T,P F S T,P G I L],[k A A D,k A A E,k A A O,k A A Q,k A A R,k E B B,k O G L,k O T B,k E J G,k O B A,k M R O,k G G I,k G G D,k G G E,k K E A,k E J T,k I O R,k K L Q,k K M R,k O B I,k F T S,k O T Q]), ([N D G J,P E L M,P F L M,P I K M,P G I L,P I L T,P F M T,N G K O,P D I L,P F Q T,P F S T],[k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k O F M,k O R O,k O S G,k O T O,k O T T,k A S E,k D I R,k O B A,k M R O,k F A E,k M L M,k E A A,k A K O,k I E G,k D J S,k I L R,k D T T,k E R O,k F E M,k I Q G,k I Q I,k K O F,k K Q Q,k O B I,k G O S,k I F O,k I O Q,k I O R,k I O O,k J E T,k E B O,k G A S,k M M Q,k E B F,k G I R,k I Q D,k J O I,k J O J,k M B E,k F F J,k F G E,k O A R,k O D F,k G D J]),
  ([P F L M,P I K M,N I L Q,N G K O,P I L T,P F M T,P F Q T,P F S T,N L M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k O R M,k O T B,k D G T,k D I R,k G D O,k D K B,k O B A,k M R O,k F A E,k J E G,k D T T,k D J S,k I D M,k M R D,k F G F,k F L E,k F R Q,k A L L,k K F A,k F S R,k I A M,k D B T,k I L R,k E T R,k E S S,k D D G,k Q A A,k A S D,k K E B,k K E Q,k I E G,k I F O,k I O Q,k I O R,k D E A,k F S J,k F S L,k E B O,k M O A,k M Q T,k O A R,k G I R,k O B I,k O D D,k F T D,k I O O,k D G O,k M M O,k M M Q,k F S O,k E J Q,k I R S,k G G I,k J O J,k E B E,k K L D]), ([N I J O,N F L M,N K M S,N D F I],[k A A A,k A A D,k A A O,k F B F,k F Q S,k L Q B,k M T M])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P I K M,N D F I,P I L T,P F M T,P F Q T,P F S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k O G L,k O R O,k O T B,k O T S,k D K B,k O B A,k D K O,k M Q S,k M R O,k F A E,k E A A,k I K E,k D J S,k F B K,k D T T,k F R Q,k B K T,k O O L,k J B I,k D B T,k I L R,k I T Q,k O B F,k D D G,k E Q D,k E Q G,k D K G,k Q A B,k F D T,k L O T,k L R J,k I D R,k I D T,k F R J,k M A S,k M F E,k M F L,k O B M,k O B I,k D G Q,k Q A D,k F T D,k O D E,k L R K,k M R J,k M M Q,k G K M,k E Q K,k E I J,k K R B,k J I S,k O F R]), ([P D G J,P G J O,N D F K,N D E F,P G J K],[k A A O,k A A Q,k K I S,k K D L,k I O J]),
  ([N B D G,N D G J,P F L T,P G I K,P B D F],[k A A A,k A A B,k A A D,k E B B,k D G T,k E J G,k G F T,k D G S,k K E S]), ([P A E F,P F K M,P E F L,P L S T,P K M T,N D E F],[k A A O,k A A Q,k G Q B,k G O R,k M G G,k E R D]),
  ([N E F K,P B D I,P L S T,P D I K,P E F L,N D E F],[k A A O,k A A Q,k J M Q,k E R D,k I F R,k M G G]), ([N D G J,P F K M,P K M T,P L Q S,P D I K,N I O R,P M O Q,P I L T,N F L M,P F L T,P G I K,N J O R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O R O,k O T B,k F F F,k D G T,k A S E,k D K O,k F A E,k D J A,k I D J,k Q A G,k J B R,k A K O,k E R E,k D G S,k I L Q,k A L J,k I E E,k E R O,k Q A I,k E Q D,k E T O,k F E R,k J E T,k L R J,k E B F,k J E M,k J O J,k Q A J,k I F M,k E B O,k G I M,k G J A,k G J D,k L F M,k L L F,k F G J,k J T M]),
  ([N K M S,P I J O,N I K M,P L Q S,P I L T,N F L M,P F L T],[k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k O E S,k F G B,k F R I,k O F M,k O G L,k O R O,k O T B,k D Q D,k M O R,k M R J,k F A E,k D A I,k D J A,k O B O,k D J M,k I L Q,k M L T,k G A L,k E E D,k E Q J,k M E E,k I D J,k Q A K,k K D L,k K E Q,k Q A F,k I O J,k G M B,k F D R,k L F I,k O B M,k M M L,k F T D]), ([P K M Q,P E F I,N E L S,N D F I,P I Q T,N I M R,N K L T,P M Q S],[k A A A,k A A B,k A A G,k A A R,k O D M,k M Q S,k D L L,k O B L,k L J G,k D L A,k F D A]),
  ([N G J O,P E F K,N I K M,P I J O,P I Q T,N K L T,P F I M,N D E F,N K M O,P K M S,N D F I,P M R S,P L S T,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k B O L,k D J G,k F R F,k G A L,k A L A,k O B A,k M R J,k A K O,k B M O,k O O L,k D J E,k D A I,k D F G,k F F F,k E R O,k I D G,k O B F,k E T B,k F T J,k K E Q,k F D K,k I B F,k I B K,k I B M,k L J L,k L K A,k L K O,k L R G,k E Q K,k F B I,k L F B,k M Q G,k Q A M,k L T D,k F T D,k J E M,k M Q R,k K S T,k F B S]), ([P E F K,P I J O,P F L T,P B D F,P L S T,P K M S,P K M T,N D E F,N K M O,N I K M,P I Q T,N K L T,P F I M,N D F I,P M R S],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k F G A,k F R F,k Q A O,k D G T,k I O J,k F A E,k D G S,k I L O,k E Q D,k L R F,k G O Q,k I D I,k I F L,k L J L,k K I S,k K J A,k E B O,k Q A G,k G J D,k J E T,k J O J,k E B F]),
  ([N E F K,P F L T,P G I K,P B D F,P L S T,P K M T,N D E F,P D I K,P G J K,N K M O],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k E R D,k K D K,k A T K,k K D M,k F A E,k M G G,k E J G,k K E F,k K O D,k G Q B,k Q A J,k J E T,k E B F]), ([P I J O,N I K M,P I L T,P F L T,N D F I],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A Q,k A A R,k O F M,k O G L,k O R O,k O T B,k F B J,k D G T,k O B A,k D K O,k M Q S,k D J A,k E A A,k M R T,k O O L,k D G S,k O B K,k D J M,k D T T,k F B O,k O B F,k F G A,k F R F,k D K G,k K E E,k D A I,k D K I,k Q A R,k Q A Q,k D R O,k Q A L,k I O R]),
  ([P F I L,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k B Q M,k O F M,k O G L,k O R O,k O T B,k D G T,k D K B,k O B A,k D K M,k D K O,k M Q S,k M R O,k F A E,k B Q L,k D J A,k I D A,k E A A,k D G S,k B R F,k D S Q,k O B K,k A L A,k F B K,k D T T,k B T L,k D M D,k B M O,k O O L,k F Q M,k I D G,k O B F,k M R G,k D T G,k D A D,k Q A E,k D I B,k D J M,k F G A,k F R F,k Q A S,k F S J,k D B M,k I L O,k D A Q,k E S M,k F B F,k F E G,k F Q R,k F Q S,k Q A R,k D D G,k E E D,k E Q G,k I R I,k I M K,k K E O,k K E S,k M T M,k O A D,k E Q O,k G M B,k G M D,k I D T,k F S E,k L F S,k L J L,k M F E,k M G B,k M T R,k L T B,k D G Q,k E Q T,k O B L,k O D M,k D O L,k O A O,k F D L,k L J K]), ([N I J O,P K M T,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O R O,k Q A T,k D I E,k D A Q,k O B A,k M Q S,k D J A,k F B L,k D A O,k D J S,k O B K,k I B S,k F A J,k F M T,k F M R,k L O E,k O D R,k O B M,k F S J,k D K G,k G S E,k I J T,k I R F,k O F F]),
  ([N G J K,P K M T,P I L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O G L,k O R O,k O T B,k Q A T,k Q B A,k D A J,k D E D,k F S L,k O B A,k M Q S,k M R O,k F B L,k M D S,k M R J,k D J S,k O B K,k O B M,k E R M,k D F G,k F M T,k F R F,k F S J,k F T D,k D F F,k O D R,k I J T,k I R F,k F B A,k D K G,k O E L,k I G J,k E S S,k K S D,k I A M,k E E D,k K Q L,k L B S,k E T G,k F E E,k J G B,k K A R,k G K J]), ([P K M T,P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O R O,k O T B,k Q A T,k Q B B,k O B A,k D K O,k M Q S,k M R O,k F A E,k D J A,k F B L,k D D M,k L O E,k D J S,k O B K,k L Q O,k I B S,k D D L,k A Q I,k E E T,k E Q D,k F M T,k D B K,k F M Q,k F M R,k A Q G,k I L R,k O D R,k F A O,k O B M,k M K Q,k D K G,k I M D,k F B A,k F F I,k K S D,k K S R,k L S J,k G Q K,k I G J,k F F O,k J F L,k J F B,k E B B,k G I M,k J O I,k J T L,k G J D,k L L F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P G J K,P L S T,P D G O,N A L M,P B D F,N B L M,P F G O,N K M O,N D E F,N F I L],[k A A A,k A A B,k A A I,k A A O,k A A Q,k A A R,k A A S,k D D M,k D G T,k L O E,k F B L,k M D L,k M R O,k D D L,k D G S,k A Q I,k E E T,k E Q D,k M L J,k B O F,k A Q G,k K S D,k K S R,k A T I,k F M Q,k J L L,k J T A,k J F L,k J F B,k E B B,k J L F,k J O I,k J T L,k G J D,k L L F]), ([P I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O F M,k O G L,k O R O,k O T B,k Q A T,k Q B D,k O B A,k D K O,k M Q S,k M R O,k F A E,k D J A,k F B L,k M D S,k D J S,k O B K,k L Q O,k D J M,k I B S,k E R M,k F M T,k D B R,k F M R,k G S F,k I K E,k I S F,k O D R,k F A R,k O B M,k D K G,k B L G,k M K Q,k F B A,k L S J,k F F O,k Q B E,k F S J,k J T F,k K R F,k L O R,k F D E,k J M D,k J T A,k E S S,k K S D,k I A M,k E E D,k K Q L,k L B S,k E T G,k F E E,k J G B,k K A R,k J L I]),
  ([N F I L,P A D E,P I K M,P J K M,P B D F,N O Q R,P J O Q,N D E F,P M O R,P F G K],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k O B A,k M D S,k M R O,k D J S,k E R M,k F M T,k L O Q,k L O R,k G S F,k I K E,k I S F,k O D R,k F D E,k J T F,k K R F,k D K G,k J M D,k M O A,k J T A,k F T R,k E S S,k M S A,k J L J,k L D G,k L D J,k F E E,k J T J,k K A R,k J T B,k J L I,k E T G,k J G B]), ([N J O R,N A L M,N O Q R,P I K M,P B D F,N E I M,N I M Q,P A D E,N B I J,N D E F,N E J O,N F J R],[k A A O,k A A Q,k A A R,k E T M,k B S A,k M R O,k J G B,k E R M,k J L I,k L D G,k K A R,k F E E]),
  ([P F O R,P Q R T,N K M S,N F K Q,P I J M,P B D F,N B L M,N F J M],[k A A O,k Q B F,k M D T,k M E F,k M S T,k J S L,k O D F,k F D S]), ([N B L M,N F J R,P I K M,P B D F,P A D E,N D E F,N O Q R,P M O R,P I J M,P E F K,P J O Q,N J M Q,P F G O,P D F J,P D E I,P J K M],[k A A A,k A A G,k A A K,k A A O,k A A R,k J S K,k J T F,k J S I,k M Q T,k F O S,k L S S,k M S A,k G A I,k L D F,k L D J,k Q B J,k E R M,k L D G,k F E E,k K A O,k K B B,k M R J,k G S F,k Q B I]),
  ([N F J K,P A B L,P F G O,N F L M,P M Q S,N O Q R,P I K M,P B D F,P A D E,N D E F,P M O R,P I J M,P E F K,P J O Q,P D E I,P J K M],[k A A A,k A A E,k A A L,k A A O,k A A Q,k A A R,k F D E,k F O M,k O B A,k M Q T,k M R F,k D S A,k D J S,k M R B,k B R M,k Q B K,k G K L,k G K M,k L T K,k M M O,k G A I,k F O O,k O D F]), ([P D E I,P M Q S,N G J K,N F I K,N F L M,N D E F,P J K M,P B D F,P F G O,P I K M,P A D E,P M O R,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q B F,k E R E,k D E D,k F S L,k O B A,k M Q S,k M R O,k D E B,k O B M,k B O O,k B M G,k F T D,k B O M,k Q B G,k E R D,k B D E,k A O B,k J I G,k G M A,k Q B L,k B D K,k K R D,k E Q T,k B M T,k L S G,k L T Q,k M R J,k M R Q,k G K L,k F T F,k F S O,k J S I,k M R A,k L D I,k O D I,k M T E]),
  ([N B L M,P M Q S,P E I M,P B E L,N G J O,P B D F,N D E I,P J K M,N E F G,P I K M,P D F I],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k A G D,k I B R,k J S J,k O B A,k M Q S,k M R O,k A G A,k E S S,k F M R,k J T A,k O B M,k A I B,k F T D,k E B O,k G I R,k K R F,k E L J,k J M D,k M R J,k F D K,k F T F,k L S Q,k O D A,k L K M,k G J D]), ([P I J O,N D F J,P B E L,P J K M,N F I K,P B L M,P M Q S,P E I K,N G J O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k B I B,k E A D,k I R R,k O B A,k M Q S,k M Q T,k M R J,k I S D,k F M R,k D J S,k F D K,k F T F,k D R D,k O B M,k O D A,k O D E,k I K E,k F T D,k I G S,k L S G,k M M Q,k E T R,k I K G,k I B M,k O D I,k L K L]),
  ([N D F J,P B E L,P D F I,P J K M,N D E I,N F I K,P B L M,P M Q S,N G J O],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k O B A,k M R O,k B O O,k E S S,k Q B Q,k B M T,k E S M,k E F E,k I G B,k K R F,k J F B,k G I R]), ([P E I J,N E F G,P B E L,P B F I,P J K M],[k A A A,k A A E,k A A O,k A A Q,k I G D,k K R F,k O B A,k A I B,k G I R,k E B O]),
  ([N E F G,N G J K,N K M R,P J K M,P B D F,P I K M,P D F I,N I M O,N D E F,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k A G D,k I B R,k E E D,k E Q E,k E Q G,k D E D,k F S L,k D R D,k O B A,k M Q S,k A G A,k D J S,k O B M,k F T D,k Q B G,k A R E,k I B T,k J O E,k I D M,k M O A,k Q B S,k O B I,k Q B M,k E S M,k E T B,k M M Q,k M R J,k Q B O,k F T F,k I K F,k I K G,k D R J,k O D I,k F S O,k M R A]), ([P I J O,N L M O,P E F G,P B E L,P M Q S,N G J R,P J O Q],[k A A E,k A A O,k A A Q,k A A R,k A A S,k O B A,k M R J,k D J S,k D F F,k M M Q,k F B A,k I G R,k K S S]),
  ([N E I J,N I J O,P E F G,N K M S,P E I L,P F G K],[k A A E,k A A K,k A A O,k A A Q,k A A S,k E S M,k K R T,k O B A,k A O B,k F B A,k I B F,k M L B,k K R A]), ([P B L M,P J K M,P B D F,P D F I,N G J O,P E F G,P E I L,N G J R,P M O R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k M M E,k D E B,k I K E,k O B A,k M Q S,k M Q T,k M R O,k I B Q,k F A O,k D J S,k F M R,k F M T,k O B M,k I B T,k J O E,k F T D,k M O A,k O B I,k Q D A,k Q D B,k I A I,k I G B,k K R F,k Q B R,k G I R,k I G R,k I G S,k I D G,k J F B,k M M O,k E F B,k F O O,k L S R,k O D F,k G A I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N I J O,P J K M,P D F I,P I K M,P B D F,P J O Q,N D E F,P M O R,P A D I,N B I J,P E F G,P E I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k I B R,k E D T,k D I E,k D A Q,k O B A,k M Q S,k M Q T,k F M R,k D B K,k O B M,k F A O,k Q D B,k G Q G,k K R F,k A B M,k A D M,k G I R,k Q B G,k J O E]), ([N G J K,P B D F,P D F I,N D E F,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k A G D,k F S J,k D A J,k D E D,k D M D,k F K F,k F S L,k F S M,k O B A,k M Q S,k M R O,k D I D,k M M E,k M Q T,k F R F,k D E B,k D E S,k D S A,k D J S,k O B M,k D J E,k F A O,k F A S,k D R L,k M R B,k F T D,k D R D,k Q B T,k D E I,k B B D,k K Q K,k Q D D,k J S R,k J T F,k E F S,k Q D E,k M R J,k D F F,k F T F,k F B A,k O D E,k K S D,k I A J,k J T A,k A D O,k Q B G,k J O E,k I G S,k K R D,k K R F,k F D E,k J M D]),
  ([N B E I,P K M Q,P L Q S,P I K M,P B E L,N E I J],[k A A O,k A A Q,k A A R,k E D D,k M R O,k G J A,k E L M,k L G B]), ([P K M Q,P E F G,P F G M,P L Q S,P E I L,P I K M,N B L M,P B E L,N E I J],[k A A K,k A A O,k A A Q,k A A R,k A A S,k Q D G,k M R L,k M R O,k I G G,k E S S,k K S D,k A O B,k F B A,k I B K,k M L G,k L E S]),
  ([N E I K,P E F G,P F G M,P Q R T,N G I R,P I K M,N G K M,N I M Q,N B L M,P E I L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q B F,k J S S,k M Q S,k M R O,k E L M,k E S S,k F L B,k K S D,k A J D,k J S I,k O B M,k A Q O,k F B A,k L D D,k F E E,k M L B,k F B B,k L D G,k M T B,k D D J,k E D A,k M L R,k M S F,k L J B,k G J D]), ([N L S T,P E I K,N G I K,N E L M,P Q R T,P M Q R],[k A A A,k A A B,k A A R,k O D T,k M Q S,k L D S,k O D B,k F R L]),
  ([P E F G,P B E L,P M O R,N E L M,P I K M,N O Q R,N G I K,N E I J,N B L M,P F G M,P E I L,P L Q S,N A B D,N D F J,P F G K,P G J K],[k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k Q D I,k B L E,k K R A,k I L T,k E A A,k J E G,k K Q S,k F T R,k A Q G,k F A J,k D T T,k M S A,k A S E,k E B B,k M K B,k I M J,k E B F,k G D J,k D D D,k J S R,k Q D J,k A M S,k J T A,k Q D K,k E T O,k E D D,k G J A,k G J D,k L K K,k L L F,k M L B,k F B A,k K S S,k L E T,k G S F,k F F O,k J L F,k J T L]), ([P F I L,N B L M,N K M O,N D E F,N J O R,N E L M,N E I J,P B D F,P D F I],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k A A S,k O E S,k Q B F,k A G D,k G F K,k I B T,k J O E,k J S J,k K D T,k Q D F,k D G T,k M Q S,k M R O,k A Q D,k A Q E,k M M T,k B D E,k D G S,k D J E,k A G K,k O B F,k I B Q,k B Q R,k F O G,k L R A,k F M Q,k F M R,k B O M,k D B K,k D D A,k J T E,k O B M,k E R D,k F A O,k F A S,k B L M,k I D G,k F D K,k Q D L,k E E D,k E Q D,k L O S,k L Q I,k D F G,k E I J,k F F F,k F T D,k F T F,k F T J,k J I S,k K E Q,k L S G,k L S Q,k G M B,k M S A,k L F G,k G B O,k E R A,k L F I,k M R L,k F D Q,k O E A,k G K R,k M T D,k K B M,k M E G]),
  ([N B L M,N E L M,N K M O,N D E F,N J O R,P B D F,N E I J,P D F I],[k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k J S J,k Q D F,k Q D M,k O B A,k M R O,k A Q E,k F O E,k D J S,k D J E,k L Q O,k F M T,k F O F,k F O G,k D B R,k J E M,k G S F,k O D R,k F A R,k D K G,k B L G,k M K Q,k F B A,k L S J,k Q B E,k F F O]), ([P E F G,N E L M,N O Q R,P F G M,P I J O,P B L M,P D F I,N E L Q,N L M O,P G J K],[k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k L E S,k E L S,k F M B,k K S S,k I L T,k G S L,k O B A,k M R J,k A Q E,k D T T,k E F B,k F B A,k A Q I,k D J S,k K Q S,k I M J,k M K Q,k M L G,k A L G,k F D K,k F M T,k D D D,k I F E,k E T M,k K T A,k J I J,k E B R,k G K L,k G K M,k L D Q,k L D T,k F B B,k G D J,k D D J,k M L R,k M S F,k L J B,k G J D]),
  ([N E L M,P I J O,N D E F,P D F I,P B D F,N K M O,N E I J],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q D F,k D G T,k O B A,k O B G,k M Q S,k M R J,k M R O,k A K O,k A Q E,k D G S,k D J S,k D T T,k Q D O,k D J E,k I B Q,k F M Q,k F M R,k L Q G,k M R M,k O B M,k D B K,k D D A,k D R D,k E S D,k F A S,k I K E,k B F S,k E T R,k F M T,k I A R,k I B T,k E T M,k M M T,k O B F,k I B K,k Q D Q,k E Q D,k L Q I,k E I J,k F T D,k F T F,k J I S,k L D T,k A K M,k G K L,k G K R,k O E A]), ([P I J O,N E I J,P D F I,P B D F,N D E F,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q D F,k Q D R,k D G T,k O B A,k O B G,k M Q S,k M R J,k M R O,k D G S,k D J S,k I B F,k L G S,k D T T,k I B Q,k K E Q,k A O B,k F M Q,k F M R,k A Q F,k F F F,k E S S,k M R M,k O B M,k F D K,k L Q I,k D R D,k E E T,k I S F,k F G F,k F M T,k A R B,k J I J,k J J G,k J O E,k G M L,k A E L,k G Q R,k A J L,k G I R,k A E K,k A J K,k E D D,k A D G,k I G G,k I G I,k O B I,k G K L,k F Q I,k L T Q,k G K S,k G D J,k K D I,k O D F,k F M S]),
  ([N E I J,P B D F,P D F I,N D E F,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q B F,k Q D F,k Q D S,k I B O,k D G T,k D M D,k O B A,k M Q S,k M R O,k A K O,k D A Q,k E L J,k E S M,k F K R,k B O B,k D G S,k D A O,k D B K,k B M T,k I A J,k E R T,k F A J,k F A O,k E Q T,k F K T,k F L B,k I Q K,k K O M,k I L T,k B L M,k O B M,k O B F,k A J D,k A O B,k E Q G,k I D G,k I F J,k I B F,k I B K,k E F E,k F D I,k E B O,k K R D,k L F F,k M T M,k M T R,k D J L,k M T B,k M R L,k D I G,k D J K,k G B O,k D I I,k G I J,k G M G,k M S A,k L D E,k L S O,k F D L,k G A I,k O A I,k O A K,k G J D,k L J J]), ([N E F G,P I K M,P D F I,P E I J,P B D F,P G J K,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k A G D,k I B R,k E Q D,k E Q E,k E Q G,k B I D,k I B O,k I G B,k I Q S,k I R A,k O B A,k M R O,k A G A,k L O E,k B L A,k B L M,k B I Q,k B B Q,k O B F,k F M R,k L Q I,k A I B,k J O E,k I D G,k O B M,k E B O,k Q B S,k F T D,k G I R,k G J A,k L F G,k L G B,k E F E,k F D K,k G B O,k M T M,k I S A,k D J L,k L K K,k D J K,k G J D,k G M G,k Q D K,k L S O,k G A I]),
  ([N Q R T,P B D G,P D G I,P G J O,P E G J,N O Q R,N K L Q],[k A A G,k A A R,k G D J,k G D S,k L F O,k M R R,k I I A,k M J R,k J O G]), ([P J O Q,P B D G,P D G I,P A B E,P L Q S,P G J O,P E G J],[k A A R,k L F O,k D K G,k G J A,k M J R,k J O G])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N B E L,P B D G,N K M O,P G K L,P B D F,P D F I],[k A A E,k A A O,k A A Q,k A A R,k A A S,k J O I,k J O E,k D S B,k O B A,k A Q D,k F F I,k D J S,k J O G,k L O Q,k M K L,k F A O]), ([P B D F,N D E F,N K M O,P D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q D F,k Q D T,k I B O,k D G T,k D M D,k O B A,k O B G,k M Q S,k M R O,k A Q D,k D D M,k B F I,k B I D,k G Q G,k I G B,k I Q S,k B B Q,k D G S,k F M K,k D T T,k D D L,k B F T,k J F L,k O B F,k I B Q,k B I I,k I Q R,k F M Q,k F M R,k F A O,k B I O,k I R Q,k Q E A,k O B M,k B L M,k D R D,k I L T,k I D G,k E E T,k F A J,k F A K,k A Q G,k J F B,k B G G,k I Q M,k I Q O,k E B B,k F D K,k F D L,k Q E B,k Q E E,k G I R,k G J A,k K R A,k K T A,k L D R,k L G B,k G S F,k F T R,k J L F,k O D T,k G J D,k L K D,k L L F,k F B A,k J T L,k L E T,k F F O]),
  ([P G J O,N D L M,N D E F,P D F I,P E F L,N K M O],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q E F,k D G T,k I K K,k D E D,k M R O,k E A S,k E I O,k D G S,k E Q K,k G R E,k L O J,k L Q I,k L R F,k B D R,k B D B,k G M E,k K E L,k K G E,k G E T,k A D S,k G F B,k L J L,k L L F,k M O R,k K G T,k K I B,k M B G,k E F K]), ([P E I J,N E L T,P Q R T,P A B D,P E K M,N E L S,P E F K,N J K M,N B D I,P I J M,N E L Q,P J O Q],[k A A D,k A A G,k A A K,k A A O,k L K G,k L F S,k L F T,k E J Q,k F Q S,k M T M,k M T R,k B K F,k L J L,k L M G,k L L D,k B K E,k O A K,k F Q F,k G F E,k F R A,k L L I,k K K I]),
  ([N I K M,N G J O,P Q R T,P A B D,P E F I,N K M O,P D G I,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O E S,k F G A,k F K T,k F M Q,k F R F,k G A M,k G A O,k D G T,k I M K,k A B B,k D M D,k M Q S,k B B S,k D T T,k D G S,k F M K,k G G G,k G I F,k K E O,k K O Q,k D I B,k G F A,k G F B,k G F D,k G E T,k L F A,k L L F,k E T O,k E T Q,k L L E,k O B M,k F T D,k Q E I,k E L J,k E L K,k M M L,k M O F,k B K D,k L L D,k D F G,k F T F,k F T J,k O E A,k M Q A,k L M I]), ([P K M Q,N E L Q,P E G J,P A B D,P I K M,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k D J J,k L G B,k B F J,k O B A,k M R O,k D J I,k D J S,k D J D,k E S S,k L F L,k G E M,k F S A,k F L E,k K O M,k O D R,k F S J,k D K G,k M O A]),
  ([N E I L,P J K M,P A B D,P M O R],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k O B A,k D J S,k F L E,k K Q L,k G S F,k E T G,k J L O,k J G O]), ([N A L M,N G J K,P O R T,N E L S,P M Q S,N E L T,P J O Q,N D E K,N J O R,P A B D,N E I J,P I K M,P E I K],[k A A A,k A A G,k A A K,k A A Q,k J L L,k D A J,k J L D,k J G F,k E K G,k K K D,k K K L,k L L G,k L M J,k F R L,k O D I,k L K L]),
  ([P J K M,P M Q S,N K M R,P A B D,N E I J,P I K M,N G J O,P I J M,N F I K,N G I K,P F G M,P F G J,N F L M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k L Q A,k D I R,k D R D,k D S B,k O B A,k M Q S,k M R O,k F S L,k Q E L,k D S A,k D J S,k D S O,k O B M,k B I M,k G E M,k M R B,k D K G,k F T D,k G E T,k E S M,k E S S,k D E I,k M M Q,k M R J,k D E G,k F T F,k O F S,k G F B,k G F D,k Q E M,k G S G,k G S I,k D R J,k O D I,k F M S,k L K L]), ([N K M Q,N E I J,P Q R T,P A B D,P D G J,P E G J,N K M O,P I K M,N G J O,N F I K,N G I K,P F G M,P F G J,N F L M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k D I A,k O B A,k O B G,k O B I,k M Q S,k M R O,k D J S,k D T T,k F M R,k M R M,k O B M,k Q E O,k F T D,k F G K,k F S J,k G B O,k G G J,k K E Q,k K O M,k G F B,k G E M,k L L I,k E S M,k M M Q,k M R J,k G S G,k E K G,k J L D,k K K L]),
  ([P E L Q,P M O R,P A B D,P B E L],[k A A E,k A A K,k A A O,k A A Q,k A B B,k G F A,k O B A,k G J A,k G I R,k O D R,k E T R]), ([P B E L,P Q R T,N K M O,N D E F,P D F I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q E F,k I K K,k A F K,k O B A,k O B G,k M Q S,k M R O,k A Q D,k A F A,k A F R,k E A S,k E I O,k E I R,k E Q K,k D T T,k D J E,k A I Q,k A F E,k A B B,k G G K,k G I R,k Q E G,k E J J,k E L B,k Q E J,k K G E,k K G F,k M R M,k B O O,k F M R,k D R D,k B Q O,k O B M,k Q E R,k E J F,k F T D,k Q E K,k A R T,k Q E Q,k B I D,k K R F,k L F T,k F S J,k F M L,k K E Q,k M T M,k G F B,k L K K]),
  ([P D E L,N B E L],[k A A K,k A F L,k A F M]), ([P A E L,P E L M,N K M S,P Q R T,N G J K,P M Q S],[k A A A,k A A E,k A A O,k A A Q,k A A R,k G Q Q,k O B A,k D J S,k G Q R,k M M O,k O D F,k F S O]),
  ([P E I J,N G J K,N K M R,N G J O,P J O Q,N D I J,P A B D,P Q R T,P J K M],[k A A A,k A A E,k A A O,k A A Q,k A A R,k I R D,k I R E,k K R F,k D R D,k O B A,k O B I,k I S F,k D J S,k Q F A,k F G F,k J J B,k E J Q,k I R L,k M M Q,k F T F,k O F R]), ([P Q R T,N D E F,P D F I,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q E F,k Q E S,k D G T,k I K K,k D M D,k D S B,k O B A,k O B G,k M Q S,k M R O,k A Q D,k A F R,k E A S,k E I O,k E I R,k Q E T,k D G S,k F M K,k D S A,k D J S,k D T T,k K E R,k K E L,k K E O,k M R B,k F M Q,k F M R,k L Q I,k M R M,k O B M,k E J J,k D R D,k F T D,k K E Q,k D E I,k F S J,k D E G,k M Q T,k Q E L,k Q F B,k A J D,k E L J,k E L M,k M R J,k O F S,k F T F,k D K G,k O D E,k O D R,k E L S,k F M T,k L M L,k K L J,k G F G])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N G J K,N Q R T,N F I J,P F G O],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k Q B F,k F S L,k F S M,k M Q S,k D S A,k O B M,k M R B,k G A I,k F S Q,k L S B,k D S F,k M R K,k M S R,k F T I,k D E E]), ([N E I J,P K Q R,N D E K,P A B D,N Q R T,P D F I,P F G J,N F K O,N B D J,N D E I],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k E S K,k E S M,k E S O,k M Q S,k M R Q,k D G S,k M R J,k M R K,k E K G,k F T I,k L S E,k L T F,k K E L,k O B M,k G F B,k G D J,k L L G,k K K D]),
  ([N E L S,P E I J,P F G O,N Q R T,P D F I,N D E K,P K Q R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k K D S,k I R A,k L L G,k L L F,k K K A,k E T Q,k F O I,k O B M,k L K S,k G A I,k B I L,k L S B]), ([N D E F,P D F I,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q E F,k Q F D,k D G T,k I K K,k D O S,k M R O,k A F R,k E A S,k E I O,k E I Q,k E I S,k D G S,k E Q K,k A F E,k I T Q,k Q F E,k D F Q,k E J L,k D D M,k I T A,k L O E,k E L E,k A S R,k D D L,k G D S,k A R E,k B D F,k G G J,k B G J,k I K Q,k B D E,k G E T,k M A I,k G E M,k G B T,k E S S,k B B S,k I O J,k Q F F,k Q F G,k G F B,k K E L,k K E Q,k L Q I,k E J J]),
  ([P D F I,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q F I,k D G T,k O B A,k O B G,k M Q S,k M R O,k A Q E,k A F D,k A K T,k D G S,k D J S,k D T T,k D J E,k I A J,k I B Q,k F K T,k F L B,k B O O,k F I J,k L Q G,k M R M,k O B M,k B Q O,k G E E,k G S O,k D B K,k D B R,k D R D,k F M T,k F A O,k F A R,k G S F,k I K E,k O D R,k L O Q,k B L G,k J S G,k O S S,k D K G,k F K J,k M K Q,k E G K,k F O J,k F S J,k F B A,k G O L,k I D G,k D D M,k L O E,k L S J,k D D L,k A Q G,k B B E,k F F O,k I A A,k E B B,k E E F,k K A S,k J F K,k J L I]), ([P I K M,P E I K,P B D G,P A D E,N E F L,P F G L,N J K M,P M O R,N E F S],[k A A D,k A A E,k A A O,k A A Q,k A A R,k K Q E,k L I F,k D I R,k I R R,k O B A,k J D A,k G B R,k D J S,k G R Q,k I J I,k J A A,k F R Q,k F K L,k J Q E,k J K A,k F E M,k E R O,k K O F]),
  ([N D E F,P B D G,N J K M,N K M O,N F G J],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A Q,k A A R,k A A S,k G B K,k Q F I,k E Q D,k D G T,k B K R,k O B A,k M R O,k F A E,k D G S,k E Q K,k D J S,k F B K,k I L O,k F E M,k F R F,k I M R,k K R B,k G B R,k I S F,k I G S,k F R Q,k J O G]), ([N L M O,N F M Q,N I M S,N O Q R,P B D G,P D G I,P D E F,P M S T,P E F L,N E G J,P E G I],[k A A E,k A A K,k A A O,k A A Q,k A A R,k O B A,k D J S,k F R Q,k G T Q,k E E F,k J I F,k G K M,k J S G,k J S O,k K B D,k M K R,k F F O,k E S J,k L A S]),
  ([P E F L,P E G I,P B D G,P F K M,N O Q R,N F I J,P F I K,P I K M,P D G I,P D E F,P M O R,N E G J,P F I M,N J K M],[k A A G,k A A K,k A A O,k A A Q,k G T F,k G T G,k G T I,k M A S,k M F L,k M G G,k G B O,k G B R,k M G K,k M I L,k Q F M,k G S F,k I K E,k J S G,k J S O,k J T D,k M K R,k E D J,k J L T,k J L G,k E S J,k K A D,k L A S,k F F O]), ([P L M O,N E F L,N O Q R,P B D G,P I K M,P Q R T,N J K M,P G K L,N K M O,P F K M,P E G I,N F I J],[k A A E,k A A K,k A A O,k A A Q,k A A R,k G B J,k G B K,k Q F J,k D I R,k M R O,k D S M,k G S F,k I K E,k J D A,k O D R,k K O F,k F B K,k D B L,k J T D,k D B K,k E D J,k J L T,k J L G,k E S D,k K Q D,k F F I,k J Q F,k G K B,k M A S,k F T R,k O D T,k G K D,k M F L,k M G G,k M L B,k K A D,k E S J,k F F O,k L A I]),
  ([N G I K,P I K M,N F I J,N J K M,P B D G,N O Q R,P Q R T,P G K L,N K M O,P D E F,N E G J],[k A A E,k A A O,k A A Q,k A A R,k G B K,k Q F J,k O B A,k M R O,k M R T,k D J S,k F B K,k F E M,k F J T,k F B O,k B O I,k Q F O,k Q F Q,k F J E,k F R Q,k J Q E,k G J S,k I J I,k E D J,k G B R,k I I O]), ([P I K M,P B E F,N J K M,N F G J,P B D G,N O Q R,P Q R T,P G K L,N K M O],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k F G K,k F O J,k G B K,k Q F L,k B K R,k D I R,k O B A,k E E T,k F A E,k K E I,k I F J,k A D I,k B B E,k Q F R,k I I E,k I S Q,k L O T,k E D F,k G B R,k G O S,k J D A,k G J S,k J A A,k K O F,k F K L,k E R O,k J O T]),
  ([N E F L,N I K M,P B D I,N O Q R,P A B F,N K M O,P Q R T,N J K M,P F K M,P G K L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A S,k F G A,k F K T,k F M Q,k F R F,k G A M,k D G T,k K O I,k O B A,k F A E,k D G S,k B K T,k I A J,k I E O,k J Q G,k K O F,k E E J,k O B F,k G J S,k E R O,k G K B,k F J E,k F J F,k G L L,k G S F,k F K J,k J L G,k M A K,k G A Q,k O D T,k G K D,k O R S,k M G G,k M O R,k K A E,k E T D,k F G J,k L A J]), ([P G I O,N F K O,P B D I,P F K M,P A B F,N O Q R,P M O R,N F L Q,N F L M],[k A A D,k A A O,k A A S,k F A E,k L R I,k M A G,k G S F,k F G J,k J L G,k K A E]),
  ([N F G J,N J K M,P Q R T,P B D I,N O Q R,N K M O,P G K L,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k F G K,k F L K,k G B K,k Q F J,k D G T,k B K R,k O B A,k M R O,k A Q I,k E A S,k F A E,k K E I,k I A R,k M R T,k D G S,k F B K,k A Q G,k B M F,k B K T,k E B B,k Q F L,k A F B,k A L I,k G S T,k Q F S,k B B Q,k F J A,k F G A,k F K T,k F R F,k I E O,k J Q G,k I A J,k I E D,k I I E,k O B F,k E E J,k F E Q,k E D F,k G J S,k G K B,k Q F T,k M A F,k G L F,k G L G,k M E O,k M G G,k Q G A,k F E R,k M O R,k M Q I,k B S T,k M E T,k M I O,k M G E,k B S S,k F K J,k M S I,k F T R,k G L I,k G L L,k F E S,k M G K,k E R O,k L A Q]), ([P B D G,N M S T,N F L S,N G I O,N I M O,N G O R,P G I K,N B F K],[k A A D,k A A S,k J M R,k F A E,k A S O,k F E Q,k F E R,k F F Q,k M E O,k M S G])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D E F,N F L M,N O Q R,N A B D,P F G J,N D E J,N E I J,P M O T,N K M O,P A B F,P M O R,P K M S,P E F L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A L F,k A M Q,k Q F J,k A B E,k D R G,k D G T,k B K S,k G T F,k G T G,k G T I,k M R O,k M R T,k F D E,k K E J,k E B F,k D T T,k D G S,k M G G,k F B K,k G J M,k B R G,k M F L,k G S T,k F K T,k F R F,k F J A,k I A J,k M A E,k G J O,k G M K,k M G F,k M I O,k Q G A,k E S M,k E A B,k M O F,k E M S,k E T M,k B M A,k M F E,k Q G D,k E B B,k K I S,k F T D,k F T F,k F T G,k L A F,k M M L,k M O T,k M G E,k M I Q,k O E A]), ([P F K M,N I K M,P I J O,N O Q R,N D E F,P D G J,P G J K,N E L Q,P A D F,P K M S],[k K D L,k G M K,k L F I,k Q A F,k M M L,k F T D]),
  ([N I K M,P D G J,P K M S,N D E F,N K M O,P B D F,P I J R,P I O Q,N O Q R,P F G J,P I J O,P G J K,P A D F],[k A A A,k A A B,k A A O,k A A Q,k A A R,k O E S,k D J G,k D R G,k F M Q,k Q F I,k K D L,k A D K,k I K T,k I L A,k I L B,k K E Q,k M R J,k D J E,k D T T,k B M O,k O B F,k F B O,k G M J,k G M B,k F D K,k Q G F,k L R F,k L R G,k D F G,k F T D,k F T F,k E Q K,k F T J,k L T D,k O D A,k L F B,k L F D,k G M D,k Q A O,k M Q G,k F B T,k F D B,k O D M,k L J G,k M S L]), ([P D G J,P I O Q,P B D F,N J K M,P K M S,N F L M,N D E F,N K M O,P I J R,P Q R T,N O Q R,P F G J,P I J O,P G J K,P A D F],[k A A B,k A A D,k A A E,k A A O,k A A Q,k A A R,k Q E F,k A D K,k Q G G,k I K T,k K E Q,k K E T,k A S F,k O B A,k M R O,k A L A,k K D R,k O B F,k I K R,k G M A,k E S S,k M F L,k G M B,k G M O,k L G B,k Q D K,k G B O]),
  ([P I K M,P B D G,P E F L,N E I J,P F I K,P K M S,P E I K,N F L M],[k A A D,k A A O,k A A Q,k A A S,k I M R,k M F L,k I G I,k I R R,k F A E,k E D D,k I S Q,k G G R,k F E M,k J L Q]), ([P F L S,P A D G,P E F L,N K M O,P B D I,P E K M,P M Q S,P E G K,P F K M,N I K M,P Q R T,P L M Q,P A B F],[k A A A,k A A B,k F G A,k D G T,k D G S,k J Q G,k G K D,k O D T,k G A Q,k I G M,k I O F,k I Q Q,k J M Q,k F F I,k G G R,k J G S]),
  ([N G I O,N F L M,P E F L,N K M O,P Q R T,P A B F,N E I J,P K M S,N A B D,N J K M,N O Q R,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q F J,k A B E,k A B I,k F L K,k G B K,k G B M,k F S E,k D D M,k D G T,k M R O,k F A E,k I A R,k M R T,k D D L,k D G S,k D B K,k F B K,k A M Q,k E B F,k Q G B,k I L T,k I T A,k Q G E,k O B F,k A K O,k A L A,k E Q G,k E S D,k E S M,k E S O,k E S Q,k E S S,k M R J,k M R K,k Q G I,k E B B,k F F F,k F F G,k Q G J,k L R F,k L T J,k F G A,k F R F,k G J O,k G M K,k J Q G,k I E D,k A L J,k G K B,k E F G,k F E Q,k F E R,k E T O,k M A F,k M Q I,k Q G K,k M F E,k M G G,k Q G D,k E R D,k I O G]), ([N F L M,P K M S,P E F L,N K M O,P A B F,N O Q R,N A B D,P G J K,P Q R T,N E I J,N J K M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k A B E,k F L K,k G B K,k G B M,k Q G L,k D D M,k D G T,k G B A,k M R O,k F A E,k I A R,k M R T,k D A M,k D D L,k D G S,k D B L,k L R E,k L R I,k A M Q,k D D B,k B L D,k I S Q,k G M K,k D S L,k O D R,k E B F,k I T Q,k F G A,k Q G B,k J Q G,k Q G E,k G K B,k A K O,k A L J,k Q A F,k M A F,k Q G A,k E S D,k E T O,k E B B,k I O J,k M B T,k M G G,k I E D,k Q A J,k D T F,k E F G,k D T I,k Q G K,k G B F]),
  ([P K M S,P E F L,N A B D,N K M O,P G J K,P A B F,N O Q R,P Q R T,N E I J,N J K M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k A B E,k G D T,k F L K,k Q G M,k D G T,k O B A,k M R O,k I A R,k G T D,k I O M,k D G S,k D J S,k G J S,k G M L,k A M Q,k A K O,k F R Q,k A I L,k K E T,k E B F,k E R O,k E B B,k J O J,k J O G,k F G A,k F E M,k I Q I]), ([N D G J,P I K M,N O Q R,P F I K,N J K M,P F K M,P L Q S,P E F L,N F L M,P L S T,P A B F,P M O R,P F G J,N J O R,N A B D],[k A A D,k A A G,k A A K,k A A O,k A A Q,k G J J,k F F F,k A B I,k E B B,k B K S,k J B J,k B M B,k L R J,k L O T,k G S F,k I K E,k I S F,k F E M,k F J T,k J L G,k K R B,k J L T,k J L Q,k O T G,k I F Q,k J S T,k M F E,k M G G,k M A S,k E S J,k E R D,k K A D,k G B O,k J S G,k F F O,k M G K,k L A S]),
  ([P I K M,P E J O,N O Q R,P M S T,N J K M,P A B F,P F I K,P B D L,P G J K,P E F L,P M O R,P F G J,N J O R,N A B D,P F I M],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A B E,k A B I,k B O I,k I T A,k F Q S,k O B A,k O B F,k D S S,k I O R,k D S R,k Q G Q,k K E Q,k K E T,k I B F,k A G I,k G M M,k G M O,k K R B,k A D E,k M A S,k M G G,k G K M,k G B O,k J S L,k M G K,k K I S,k F T D,k L B D,k M A Q,k J S G,k E Q K]), ([P E F L,P A B F,N A B D,N O Q R,N E I J,N K M O,N J K M,P G J K,P Q R T],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k O E S,k A B I,k Q F J,k E I K,k F L K,k F O J,k G B K,k G B L,k Q G O,k D D M,k D G T,k O B A,k M R O,k J I A,k I A R,k G J M,k M R T,k D T T,k G B R,k M T M,k D D L,k D G S,k F B K,k A M Q,k F B O,k D R M,k D S S,k I O R,k E M S,k E T M,k E B F,k D S R,k Q G B,k B M A,k I T A,k Q G R,k O B F,k F G A,k F K T,k F R F,k M O R,k J Q G,k I A J,k A D E,k G K B,k G K D,k E S Q,k G K M,k M F E,k M G G,k M O Q,k F T J,k D F E,k M B J,k J S L,k Q G A,k K I S,k F E R,k E B B,k I E D]),
  ([N F L S,P B D G,N O Q R,P F G J,P F I M,P F K M,P A B F,N D F J,P M O R,N J K M,P F I K,P I K M,N E F L,P L Q S],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k F D D,k G J J,k M F L,k D A B,k B K S,k J B J,k M G G,k O B A,k G J M,k M T M,k B T J,k E M S,k F J E,k L O T,k B M A,k G S F,k F J T,k M F E,k J L G,k J L T,k K A D,k E S J,k F F O,k L A I]), ([N F L M,P I K M,P Q R T,N J K M,P A B F,P F L S,P L Q S,P B D G,P G K L,N K M O,N E F L],[k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q F J,k F J F,k D I R,k M R O,k F A E,k F B K,k L O T,k B K T,k G J I,k F J T,k I T Q,k J L T,k E S D,k K Q D,k F F I,k J Q F,k G K B,k G K D,k M A S,k O D T,k F T R]),
  ([P A B F,N J K M,N E I J,P Q R T,N K M O,N O Q R,N A B D,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k F G K,k F L K,k F O J,k G B K,k Q F J,k A B E,k Q G S,k D D M,k D G T,k O B A,k M R O,k F A E,k K E I,k B J K,k I A R,k M R T,k G M J,k K E F,k K O G,k D D L,k D G S,k D J S,k F B K,k B J J,k A M Q,k F B O,k A M D,k B D Q,k E B F,k E B B,k F J A,k Q G B,k Q F T,k I T A,k O B F,k Q G T,k Q I A,k G J S,k J D A,k J Q G,k F L E,k F R Q,k E F S,k J Q A,k J Q E,k A D O,k E S S,k F E M,k Q F K,k I S Q,k G L K,k G B R,k M J F]), ([P F L M,P I K M,N A B F,P G J K,N E I J,P F I K,N A B D,N J K M,P B F L],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k J B J,k O B A,k E A S,k F A E,k D J F,k D J S,k I J I,k I D M,k G B J,k G B R,k K E T,k I J E,k I I O,k I M R,k I S Q,k E B B,k F R Q,k F E M,k F J T,k J L Q,k G T Q,k A B L,k I F O,k E D D,k K O G,k I G I,k E E F,k E S S,k J F E])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N E F L,P I K M,P F I K,N A B F,P M O R,N F L M,P G J K],[k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k F J E,k K Q E,k K O G,k J B J,k F A E,k I K E,k E S S,k L O T,k J T D,k F J T,k J F E,k J L T,k E E F]), ([P B D G,N D E F,N A B F,P F I K,P I K M,P F K M,P B D F,P M O R,P F G J,N F L M,N J K M,N J O R,N E I J,P E I K,P G J K],[k A A B,k A A E,k A A O,k A A Q,k E R E,k I E J,k O B A,k Q G J,k F F F,k G B R,k L R J,k D S S,k I K E,k D S R,k O T F]),
  ([P F L S,P F K M,P Q R T,N J K M,P G J K,N A B D,N A B F,P I K M,P M O R,P F G J,N F L M,N E I J,N D F I],[k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k B T K,k E A T,k I L T,k I T A,k B K S,k M R O,k O B F,k L O T,k F B K,k Q I E,k B F A,k G T G,k B E T,k A L A,k E E D,k E S M,k E S S,k M R J,k Q I F,k E B B,k K D L,k K E Q,k G M A,k G M B,k G M D,k L F I,k Q D K,k G B O]), ([N D E F,N E F I,P I J O,P M O R,N F L M,P F I K,N A B F,P L S T,P I K M,P F K M,P B D F],[k A A O,k E Q K,k O T F,k L R K,k I K E]),
  ([P D G J,P M Q R,N F M Q,P E J O,P I J O,N O Q R,N F K O,P F K L,P M O R,N F L M,P F I K,N A B F,P L S T,P I K M,P F K M,P B D F,P G J K,N D E J],[k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k A M D,k K E Q,k K E T,k O B A,k M R J,k I D T,k I B F,k M F L,k K R B,k K R E,k Q I I,k G B R,k G S T,k K R I,k E I J,k F T D,k J I S,k L B D,k G K M,k J S G]), ([P I K M,N A B F,P M O R,P F G J,N O Q R,P G J K,N D E J,N J K M,N D F I,P Q R T,N A B D,N E I J,P B F L,P F I M],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k B L O,k E A T,k B O I,k I T A,k L O J,k B K S,k O B A,k M R O,k I T Q,k O B F,k F B K,k Q I D,k L O T,k Q I G,k D B J,k F J T,k D A B,k M F L,k M G G,k M G J,k F S E,k M A S,k G B R,k M T M,k Q A D,k E D O,k G B O,k D S S,k E T M,k I J M,k D S R,k Q I J,k F F F,k L R J,k I K E,k J T D,k O T F,k E D K,k J L T,k G S T,k J S G,k M F T,k K R I,k L B B,k E E F,k E T D,k J F E]),
  ([P D E F,P M O R,P L Q S,N I K M,P I J O,N O Q R,N A B F,N B E G,N K M O,P A D E,P E F L,P B D F],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A Q,k A A R,k A A S,k O E S,k F K T,k F R F,k Q F J,k G L E,k G L F,k A F B,k D G T,k M R J,k F A E,k B I B,k F B L,k M G G,k A B L,k A I A,k D G S,k M A E,k G L R,k E D L,k E D B,k E D I,k B O E,k G L O,k E T M,k M F E,k G L D,k F J A,k K R I,k K R K,k D F E,k F T D,k F T F,k E S Q,k F T J,k L A F,k M M L,k M Q A,k I J A,k I J D,k O E A]), ([P D G J,P F K M,P B D F,P M O R,N D E F,P G J K,P F G J,N F L M,N O Q R,N I K M,P I J O],[k A A B,k A A E,k A A K,k A A O,k A A Q,k K D L,k L Q A,k I K T,k K E Q,k O B A,k I O J,k K Q M,k O B F,k I B F,k I A R,k I B K,k A M D,k L F I,k M M L,k F T D,k K I S,k K T B,k J S L,k I K E]),
  ([P E F K,N D G I,N I K M,P B G I,P F K M,P B E L,P Q R T,P L M Q,N J K M,P L Q S,N A L M,P E K M,N E F G,N B L M],[k A A O,k A A Q,k J S T,k E B O,k G J A,k J L F,k L F I,k G A Q,k O D T,k G J D,k L J L,k L L F,k M O R,k J T O,k F E R]), ([P F K M,N F L M,N A B F,N I K M,P Q R T,P E F L,N D E F,P B D I,N J K M,N K M O,N J Q R,N A B D,P G J K,N O Q R,P I J O],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A R,k A A S,k F G A,k F M Q,k F R F,k G A M,k D D M,k D G T,k M R J,k E A S,k F A E,k O O L,k D D L,k D G S,k B K T,k O B F,k Q G B,k G R B,k I L O,k J O J,k Q I M,k A B S,k E B B,k F F F,k F F G,k E D Q,k I E D,k L R J,k L T J,k E F G,k G S F,k I K E,k J S L,k A L J,k E T O,k Q I O,k E R D,k J M Q,k Q A J,k I J B,k I F Q,k O D T,k J G T,k G A Q,k F F I,k M A K]),
  ([N F K M,N I K M,P I J R,N D E F,N K M O,P B D F,N O Q R,P F G J,P I J O,P G J K],[k A A D,k A A O,k A A R,k O E S,k Q F I,k L R F,k L R G,k M R J,k D A M,k E F D,k D F G,k F F F,k F S E,k F T J,k Q G G,k M O Q]), ([N J K M,N O Q R,N K M O,N A B D,P G J K,P Q R T,N E I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k E I K,k F L K,k G B K,k Q F J,k Q I B,k D D M,k D G T,k O B A,k E A S,k I A R,k M R T,k J I D,k D D L,k D G S,k A M Q,k F B O,k E B F,k Q G B,k I I G,k I L T,k I T A,k Q I K,k O B F,k F G A,k F K T,k F R F,k J O J,k I A J,k E E J,k E S M,k E S O,k E S Q,k J E S,k M R K,k E R O,k I F T,k K O F,k Q I L,k Q I R,k Q I Q,k B E L,k I F O,k B E J,k E B O,k G I R]),
  ([N B E L,P B G I,P G I L,P B D G],[k A A A,k A A B,k A A O,k A A Q,k A A R,k J O G,k D G T,k M R O,k D G S,k F E M,k J O O]), ([P B E L,N E F G,P F L M,N D E F,P Q R T,N K M S,P E L M,P M Q S],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k I G R,k O B A,k D J S,k G I R,k I G S,k M M O,k E B O,k O D F,k I F O,k F G M,k K E F]),
  ([N B E L,P F L M,N K M S,P Q R T,P M Q S,P E G I,P I K M,P G I L,P B D G,P B D I],[k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k Q I T,k D I R,k O B A,k M R O,k F A E,k J O J,k D J S,k E O G,k K O F,k K Q Q,k I O O,k I O R,k G A S,k O D F,k I Q D,k F G E,k M B E]), ([P F L M,N D E F,P Q R T,N K M S,P F I K,P M Q S,P I K M,P G I L,P B D I,N A B D,P G J K,P M O R],[k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k D I R,k J D A,k O B A,k A K O,k E A S,k F A E,k D J S,k E R O,k I D M,k A L L,k K E T,k E T R,k E B B,k Q J B,k A J L,k I G R,k I G S,k Q J A,k G A S,k O D F,k B A S,k I L O,k I I D,k F R L,k L G F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N L M Q,N K M S,P D E F,P Q R T,P F I M,N G I K,N D F I,N F L M],[k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k B Q A,k B T G,k F J F,k Q A D,k D Q B,k D Q D,k F Q D,k M R O,k B T E,k G E F,k G T G,k G T I,k M M Q,k G S T,k D B L,k F B K,k F E M,k F J T,k F R J,k M G G,k L T M,k D Q E,k O B M,k F R L,k D S L,k F S E,k F T D,k O D F,k L T O,k K R I,k M I L,k K I M,k Q F M,k E B B]), ([P E F L,N B L M,N O Q R,N G K O,P B D G,N E F K,P G J M,N D E G,N K M O,P G J K,P Q R T,N A B D,N G I M,P I J O,P F I M,P M S T,P K Q R,P D E F],[k A A G,k A A K,k A A O,k A A Q,k F T T,k F J A,k A F D,k G T G,k G T I,k J S L,k M G G,k M G I,k M I L,k K R K,k K K Q,k M K R,k Q I S,k E S J,k D D Q,k L A B,k J S Q,k F F O,k A T F]),
  ([N J K M,N A B D,N O Q R,N E I J,P Q R T,N K M O],[k F S J,k Q I S]), ([P G J K,P E F L,N F L M,P D E F,P I K M,N K M S,P Q R T,N D L M],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A L Q,k D D M,k D Q D,k G E F,k G T F,k G T G,k D S B,k O B A,k M R O,k F A E,k K E G,k D D L,k M G G,k D R F,k D J S,k I B F,k D J D,k L O T,k B M F,k Q F J,k D B L,k F E M,k F J T,k F R J,k G S T,k F B K,k F B O,k Q A D,k D B K,k O B M,k M A S,k Q J E,k K R K,k O B I,k Q I S,k M F Q,k D D S,k K G G,k K R E,k M J G,k D D Q,k E B B,k G T Q,k E E F,k E S D,k J I F,k G K L,k J S G,k J S O,k J S Q,k F S B,k M G K,k L A R,k F F K,k O D F,k Q J F]),
  ([P B L M,N G J K,P O R T,N K M R,P L M Q,P M Q S],[k A A A,k A A G,k A A Q,k A A R,k I K G,k I K F,k O D I,k D R J,k M R A,k F S O]), ([P E F L,N K M S,P D E F,N F L M,P I K M,P Q R T,P B D L],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A L Q,k D I R,k D Q D,k G E F,k G T F,k G T G,k G T I,k D S B,k M R O,k F A E,k A L M,k M G G,k D R F,k D S A,k D J D,k L O T,k Q F J,k D R L,k D B L,k F R J,k A R F,k F B K,k F B O,k Q A D,k D B K,k O B M,k B O E,k G S O,k M A S,k Q J E,k M R J,k G S T,k O B I,k K R K,k I F B,k Q J G,k Q J I,k K G I,k L Q B,k D E A,k E B F,k F T D,k F T F,k Q J J,k J S G,k J S R,k J T D,k O J Q,k L A F,k L B D,k M G I,k M I R,k F G E,k O D I,k M F M]),
  ([N K M S,P Q R T,N F L M,P D E F,P I K M,P B D L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q J K,k D Q D,k D S B,k M R O,k F J E,k K O I,k K Q E,k D R F,k D S A,k E S S,k F L B,k Q F J,k D R L,k O B M,k F B K,k D R D,k G S F,k I K E,k O S L,k J T D,k Q J G,k K Q F,k L Q B,k E T G,k J M I]), ([P Q R T,P I K M,P D E F,N F L M,P B D L],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k Q B F,k Q J L,k M R O,k M Q T,k M T B,k D J F,k F S J,k G B J,k Q F J,k O E B,k F B K,k G R K,k M F L,k G T G,k K O I,k K Q E,k Q I S,k E S S,k J F O]),
  ([P A B D,P I K M,P D E F,N F L M],[k A A K,k A A O,k A A Q,k A A R,k G E F,k M R O,k F J E,k K Q E,k D J D,k E S S,k G E O,k O S L,k F L J,k G S F]), ([N J K M,P I K M,P D E F,N G I K,N Q R T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k M Q S,k M R O,k D J F,k F J T,k F R J,k F S J,k G B L,k Q F J,k O B M,k D T T,k F B K,k E A M,k G D J,k M R M,k E A L,k G B Q,k E A E,k J B G,k D M G,k G B T,k J B K,k M J O,k F T F,k O M D,k M T M,k E R T,k M F L,k K O G,k G T G]),
  ([P I K M,P D E F,N F L M,P B D L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q J M,k D S B,k M Q S,k M R O,k F A E,k D S A,k D J F,k L O T,k Q F J,k F R J,k Q J Q,k F B K,k O B M,k L Q B,k E A M,k G D J,k F B F,k E A L,k M R J,k F L S,k F T F,k B J Q,k M J O,k K Q F,k J B K,k G T G,k D S G,k M F O,k D S F,k F R O]), ([P J K M,N I K M],[k A A A,k D I B,k D I D]),
  ([N K M S,N Q R T,N I K M,N F K O,N F L Q],[k A A D,k A A E,k A A G,k A A O,k A A S,k G A R,k Q J S,k D Q D,k E A O,k M O S,k F A E,k M T M,k E A I,k F S G,k F Q S,k E A F,k L T E,k O B L,k O B M,k M M L,k G D J]), ([N O Q R,P I J O,N G L Q,N F L Q,N Q R T,P D E F,N I K M,N F L S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k O E S,k E A M,k F Q J,k G D J,k G E B,k D G T,k M Q S,k M R J,k F A E,k E A L,k M R R,k M M L,k D G S,k F Q A,k F T F,k O B L,k L S L,k M A J,k E A F,k G B E,k G S O,k E E T,k F A I,k E A E,k M A F,k F I I,k M K F,k F S D,k G M E,k D O G,k G D E,k G D I,k M R T,k M F R,k F B O]),
  ([N K O Q,N F K O,P D E F],[k A A B,k A A K,k A A L,k F J B,k F O L,k G S T,k B R I,k B R G]), ([N Q R T,N A B D,N I K M,N F L S,N F L Q,P D E F,P F G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k F Q J,k D G T,k M G G,k M Q S,k F A E,k J A D,k D G S,k Q K B,k O B M,k E A M,k F Q K,k G A I,k G B I,k G E B,k Q K A,k E A L,k G T K,k M A G,k F E G,k F J M,k F S F,k M D S,k M E D,k M F T,k G S O,k G S T,k F I G,k I I I,k M A M,k J T S,k G B T,k M G I,k L A B,k L A G,k A M M,k F M F,k E B E,k O B K,k I E D,k F R F])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N O R T,P E I J,N F L S,N J K M,P Q R T,P J O R,P D E F,P F I J,N F L Q,N F L T,N E F K,N J L S,N D E O,N G M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A S,k F A D,k G A F,k B M Q,k I R A,k M T M,k F A E,k L G M,k O A A,k O B K,k B K T,k B S S,k F Q M,k F J A,k M E T,k G T J,k M A O,k M F I,k M I O,k M T R,k O A K,k M G E,k F R A,k F T R,k L A T,k M G K]), ([P M O R,P O R T,P J O R,P F I J,N F L S,N F L T,P K M S,N E F K,N J L S],[k A A A,k A A B,k A A D,k A A O,k J A K,k O A A,k O B K,k F Q M,k F J A,k M F I,k M I O,k O A J]),
  ([P G I K,N I J O,N F L T,P D E L,N J K M,P Q R T,P D E F,N F L Q,N F L S,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k D A J,k D G T,k D A Q,k F E G,k F J Q,k F M G,k F Q S,k A F D,k M G G,k M Q S,k D D M,k D G S,k D A O,k K D O,k B F L,k M G B,k M T M,k Q K B,k I E D,k L O D,k L O G,k L O I,k F A J,k B L M,k B F K,k B F S,k O B M,k E B D,k E B E,k G S O,k G S S,k G S T,k M A I,k M E R,k I D G,k I A J,k I A R,k F I G,k B D O,k M T O,k A R O,k K I Q,k E S M,k B D M,k A Q M,k A R M,k G A E,k A O K,k E E L,k M F E,k E B J,k Q K E,k D G J,k O A G,k Q K F,k G A G,k G M D,k D O I,k I E S,k A O G,k F A A,k K T T,k L A G,k M G D,k M I Q,k F R A,k O A O,k L K J]), ([P E I J,N D F I,N O Q R,N F K Q,N E F K,N A B D,N F L S,N F L Q,P I M O,P J M O,N M O R,N I L Q,P D G O,N E I O,P A D I],[k A A A,k A A B,k A A D,k A A G,k L A D,k B I D,k G Q G,k I G B,k I K J,k F R A,k B I B,k A D M,k J T G,k M G D,k B D J,k O M F,k E B D,k K T T,k K G O,k G A E]),
  ([P G M O,P F I J,P L S T,P B F L,N E I J,N D I J,N F L Q,P D G O,N A B D,N I J O,N D F J,N F J O],[k A A A,k A A B,k A A D,k A A K,k A A L,k F F R,k K J K,k K S B,k I I I,k F J Q,k F D E,k E B D,k J L T,k O M G,k E E G]), ([P F I J,N E F K,N M O R,P I M O,N F L Q,N O Q R,P B F L,N A B D,N I J O,N F L S,N G I K,N F L T,P B D F,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k D I J,k D I L,k B M Q,k I B O,k M A M,k M F G,k I I I,k J A I,k J A K,k D A Q,k F J Q,k F Q S,k B M O,k O B F,k O D A,k F S E,k J L T,k M G B,k M T O,k O A E,k I D G,k D K G,k M F M,k M I K,k K I R,k F R L,k M K I,k E B G,k M G I,k E S J,k I E M,k L A E,k L A B,k E F R,k F F O,k Q K I,k Q K J,k G A E,k L A G,k M A D,k F A A,k J R G]),
  ([N F I J,N I J O,P D E F,N O Q R,N A B D,P J M O,N M O R,P F G L],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k A A S,k F B F,k F I G,k A K T,k G S O,k G S Q,k J L R,k I A I,k B L G,k O R D,k I E M,k M K Q,k O B F,k O R E,k F B A,k D K G,k G A E,k L S J,k K J K,k K S B,k F F O,k F K Q,k E B D,k K J J,k K A Q,k E E G,k G K F,k J F K]), ([N I J O,N F L T,N F L S,N A B D,N F L Q,P B F L,P D E F,P F G L,N I K M,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q J S,k Q K D,k D A Q,k F J Q,k F Q S,k F Q T,k A F D,k M G G,k M Q S,k Q K G,k D A O,k M G B,k D O O,k Q K B,k D B I,k F R F,k F A J,k O B M,k O B K,k M E S,k D O I,k F S A,k D F B,k D O J,k Q K L,k B M Q,k I B O,k I I I,k L O K,k M A M,k M F G,k B M O,k O M D,k G S T,k M T O,k I D G,k E R S,k Q K K,k M F M,k F S F,k G A F,k F R L,k M F T,k K I Q,k M G I,k E B D,k L A A,k J T T,k F F Q,k M K I,k M K T,k M I K,k I E J,k O A F,k F F G]),
  ([P J M O,N D E J,N E G J,P F I J,N F L O,N E F K,N F K O],[k O L F,k K R L,k E E K]), ([P F I J,P G M O,N F L Q,N F L O,N F K O,P D E F,P I J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k Q K B,k B O A,k M A Q,k J A K,k L O K,k B K R,k B M S,k O B M,k G S T,k F L R,k F T D,k B J Q,k K R I,k I A R,k Q K O,k B R T,k G D D,k B L S,k M A L]),
  ([P D E G,P M O Q,N M O R,N F L S,N F G M,N F L Q,N G I O,N I K M,P G K L,P G I L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k D G T,k G T Q,k I A A,k F A E,k D G S,k F J S,k F K D,k B L D,k I I E,k M A E,k J R F,k M Q D,k F A A,k M F A,k L B F]), ([P G I K,P O R T,N F L S,P F K Q,N F L T,N I Q R,N G I O,P I M R,P M R S,P B D G,N F L Q],[k A A A,k A A B,k A A D,k A A S,k D G T,k F A E,k D G S,k M A E,k I E D,k M Q B,k F E R,k F E S,k M I Q,k M E Q,k M S L]),
  ([N J M O,P G M O,P D E F,P E F L,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k D E S,k A L Q,k Q J S,k G E F,k G T E,k G T F,k G T G,k G T I,k J O S,k D L R,k M Q S,k F A E,k K E G,k D E D,k D E T,k M G G,k D E O,k Q K D,k Q K M,k Q K B,k B L R,k D D L,k M R J,k Q K Q,k O B M,k B R G,k G S S,k D O G,k G D D,k G S T,k B B Q,k F I Q,k G D I,k M A L,k K R I,k Q I S,k M B A,k A Q L,k B L J,k B L K,k F A T,k K F O,k O B K,k O B F,k A Q K,k M J T,k M K O,k E B B,k G D E,k D K Q,k B L G,k M A G,k G S O,k Q K R,k F I I,k F I O,k A M J,k E E F,k F A A,k J I F,k K T S,k L A G,k M G A,k M G I,k Q K S,k F E L,k F R L,k M F M,k O D I,k G K R,k M I M,k K B R,k M K S]), ([P M O Q,N I L Q,N F I J,P D E F,P F M O,P J M O],[k A A K,k L S M,k M O B,k G S O,k F I F]),
  ([P E F I,N E G M,P L Q S,P Q S T,P D E F,P I J O,N O Q R,N K Q R,P G M O,P F G J,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k A L D,k D G T,k G S O,k D K G,k M R O,k A L B,k D G S,k B L G,k E I E,k L O E,k L Q S,k F O D,k Q F J,k M K Q,k F S O,k E F A,k D M E,k F B A,k L S K,k A E A,k L S J,k F I Q,k F K Q,k J M M,k G K F,k K D E,k J F K,k G K Q,k E E G,k J I M,k K J L]), ([P D E G,N E J M,N K Q S,N F L Q,P F G J,P F I K,N J K M,P E G I,N D F I,N F I J],[k A A B,k A A G,k A A K,k A A L,k O M D,k F B D,k D S E,k J L T,k D E D,k D G S,k I I G,k M A I,k G J I,k F L M,k J E S,k I A R,k E E K])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N E F K,P I K Q,P D E F,P E F L,N G J M,N K Q S,N J K M,P E G I,P I J O,P G M O,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k F J D,k D I K,k D G T,k D S E,k A F D,k G E F,k G T D,k G T E,k G T F,k G T G,k J O B,k D M D,k D S B,k M R J,k F A I,k K E G,k M R T,k D G S,k D R R,k B S I,k M G G,k Q J R,k D R T,k O B F,k B S M,k K R J,k K R L,k Q K Q,k D K G,k B E B,k F J K,k Q L A,k G E D,k Q L B,k F I I,k I B Q,k Q L D,k E E G,k E R S,k O Q K,k J I F,k K R I,k E B D,k G K R,k F F F,k K D A,k J M J]), ([N K Q S,N G I K,P I J O,P G M O,P E F L,N J K M,P J M O,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k F R M,k F R E,k D S E,k M M F,k M R O,k F A E,k K E G,k D R R,k F J T,k M J J,k G S J,k F A I,k Q L E,k G S T,k G T A,k B O E,k L R D,k B O Q,k F Q G,k B D G,k B B M,k O R D,k B B L,k F Q E,k Q L B]),
  ([P E F I,P L Q S,P D E F,P I J O,N O Q R,P G M O,P F G J,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k A L D,k D G T,k G S O,k D K G,k M R J,k M R O,k D G S,k B L G,k E I E,k L Q Q,k L Q S,k F O D,k I A J,k M K Q,k F T D,k E F A,k K S G,k F B A,k L S L,k A E A,k L S J,k F I T,k F K Q,k J M M,k G K F,k K D F,k J F K,k G K Q,k E E G,k J I M,k K J L]), ([P D E G,N E J M,N O Q R,P F G J,P F I K,N F L Q,N J K M,P E G I,N D F I,N F I J],[k A A B,k A A K,k A A L,k O M D,k F B D,k J L T,k D E D,k M A J,k D G S,k I I G,k F L R,k G J I,k B J Q,k J E S,k I A R,k E E K]),
  ([N G I K,P J M O,P E F L,N J K M,P D E F,P G M O,P I J O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q L F,k F R E,k A F D,k G E F,k G T D,k G T E,k G T F,k G T G,k J O B,k M Q S,k M R J,k M R O,k K E G,k D S D,k M G G,k Q J R,k D Q K,k F J T,k F R J,k M J J,k D Q O,k Q K Q,k O B M,k F A I,k Q L G,k B B R,k B D G,k F I I,k F I T,k B O E,k I B Q,k M F M,k G S T,k F R L,k K R J,k K R L,k D Q I,k M G I,k Q L I,k E E G,k E R S,k O Q K,k J I F,k K R I,k E B D,k G K Q,k F F F,k F T D,k J M J,k K D B,k L A F,k G J I,k E T M,k J G A]), ([N G J O,N E G M,N A B D,P G J K,N D F I,N F I J,N J O R],[k A A B,k A A K,k F F F,k F K I,k I E J,k G T T,k E B D,k O Q K]),
  ([N D E G,N D G I,N E F K,N F L S,P F I K,N I K Q,P I J M,N A B D,N B F G,N O Q R,N J O R,N F L O,P J M O,N E G J,N E G M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A M E,k E R S,k D G T,k E R O,k M G G,k E T M,k L R S,k D G S,k K R G,k K R L,k E D F,k F E R,k K J F,k E T K,k G J I,k M F T,k E B I,k M O G,k K A A,k M G I,k F G R,k L A F]), ([N F G J,N D G I,N F L S,N E F K,N O Q R,N A B D,N F L Q,N E J M,N I K Q,P I J M,P F I K,N J O R,N B F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k E D F,k D G T,k E M D,k J M G,k D G S,k A O J,k E T K,k E T M,k G J I,k A O I,k M O G,k M O L,k E B I,k M G I,k M A G,k L A F,k F E R,k F G R,k M F T,k K A A]),
  ([N D G M,P F I K,N F L S,N F L Q,N A B D,P I J M,N O Q R,P G J O,N F L O,P J M O,N E F K,N J O R,N E G M,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k E B D,k D A J,k D G T,k M G G,k F A E,k I E J,k D G S,k B E E,k K R I,k K R L,k M A E,k I E D,k I I E,k B E D,k Q L L,k Q L M,k L R O,k M A J,k A S S,k F F E,k F G R,k F L R,k E B I,k M O L,k B J O,k M A G,k I A R,k F E R,k E E K,k M F T,k J E S,k K A A,k G J I]), ([P G M O,P E F L,P D E F,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A L Q,k Q J S,k Q K T,k D G T,k A F D,k G E F,k G T E,k G T F,k G T G,k G T I,k J O S,k M Q S,k F A E,k K E G,k D G S,k M G G,k Q K M,k Q K B,k D I K,k M R J,k Q K Q,k Q L J,k O B M,k L R M,k B L D,k D A I,k L O D,k L O I,k B L A,k G S O,k G S T,k I B Q,k F I F,k K R J,k Q L K,k Q L O,k A S M,k O Q K,k I E D,k A F F]),
  ([P F I K,P D E G,N G L M,N F L Q,N G M O,N G L Q,N A B D,N J K M,P Q R T,N F K O,P I J O,P D E F],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k Q K B,k B M O,k D G T,k A F D,k M Q S,k B R I,k D G S,k O B M,k B R G,k I B Q,k G A E,k G S T,k B E E,k K R K,k B E D,k Q J G,k B K B,k O B K,k F K O,k B G K,k K F Q,k I A A,k M A T,k D B A,k F S A,k D B O]), ([P D E G,N G M O,P D E F,N I K M,N G L M,N F L Q,N A B D,P Q R T,N F K O,P I J O,P E G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k Q J S,k Q K B,k A F D,k I A B,k I A D,k M Q S,k Q L R,k M L I,k O B M,k E M K,k F I I,k F M Q,k G A E,k A F S,k G S O,k D G A,k O B K,k I E M,k F K O,k O R E,k B G L,k F S T,k I A A,k D E J,k D D L]),
  ([N F I K,P M O Q,P D E F,N F L M,N I K M],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k F B J,k F I I,k F M Q,k F M O,k M Q S,k M R O,k A K T,k G S O,k G S Q,k J L R,k O B K,k I A J,k O R D,k I E M,k K S J,k O B F,k O R E,k D K G,k F O R,k L S M,k B R O,k F J K,k B R G,k B D T,k G S T]), ([N Q S T,N G I K,P G J O,N F L S,P F I K,N O Q S,P O R T],[k A A Q,k G D K,k O D I,k M J O,k M F M]),
  ([P G J M,N M O R,P M O Q,P F M O,P F I K,N O Q S,P O R T,P E G M,P D E F,P E F L,P D G M,N D E G,N J O R,N F K M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k B G B,k I K I,k B M O,k D G T,k E R O,k G E F,k G T F,k G T G,k B B L,k B E A,k B R I,k D G S,k M B A,k B M I,k M A L,k B J L,k B R G,k O B F,k M F E,k E O Q,k I A R,k G S T,k E S J,k E G J,k K O S,k K O T,k A S M,k F S A,k A M D,k B G I,k E E F,k M A T,k E B B,k J I F,k I E D,k J R I,k Q M A,k G J I,k G K R,k A B K,k K D D,k E D B,k J K L,k A J A,k F A A,k K B T]), ([P E F L,P D E F,N F L M,N I K M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A L Q,k Q J S,k Q L Q,k D G T,k G E F,k G T F,k G T G,k G T I,k J O S,k O B A,k M Q S,k K E G,k D G S,k M G G,k B B J,k M F B,k Q K D,k Q K M,k Q K B,k M R J,k Q L S,k O B M,k E S G,k G A E,k Q L T,k B O F,k M A R,k B O E,k O B F,k G S T,k D K G,k B E E,k K R K,k B E D,k Q J G,k B K B,k B S M,k O B J,k O B K,k B D T,k F F M,k G A F,k F J K,k Q M B,k D E Q,k F S T,k F T D,k Q L A,k M A Q])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P K L Q,N E J M,P M R S,N E F I,P F I K],[k A A A,k A A B,k A A K,k A A R,k D G T,k J A I,k D G S,k F I F,k I I J,k M R G,k J M I,k E T K]), ([N F L S,P J M O,P I M O,N E F L,N M O R,P D E F,P F M O,P F I K,N O Q R,P E G M],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k A A R,k O E S,k M M F,k G S M,k D R D,k M G G,k B S F,k K R O,k K R Q,k D G L,k G A E,k G A G,k Q M E,k O B E,k D A B,k D K G,k L A O,k M A T,k Q L A,k F A A,k I I I,k J R G]),
  ([N F L Q,P M O Q,N M O R,P I M O,N B F I,N E F L],[k A A K,k M A T,k L A O,k J R G,k F A A]), ([P E M O,P O R T,P F I J,N G J K,P F L Q,P D E I,P M O Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k B M Q,k D A J,k J A I,k F R E,k O B F,k I A J,k D K G,k L B O,k L D B,k J B K,k J Q A,k F S O,k I J L,k J A Q,k O D I]),
  ([P M O Q,P F I J,N M O R,N F L M,N G J K,P I M O,N E F L,P J M O,N E F Q,P E G M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k J A S,k L E I,k L E B,k I I I,k J A I,k J A J,k K O I,k G A F,k Q M G,k O B F,k E S L,k Q M I,k F A A,k A O J,k J R J,k J R S,k I A R,k I J K,k I J L,k D Q I,k O D I,k F L M,k I K A]), ([P G M O,P J M O,P E G I,N A B D,N J K M,N E F L,P E G M],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k K R O,k D G T,k K O I,k K S M,k D S B,k M Q S,k M R O,k D G S,k I A R,k D S A,k K S G,k A M Q,k D Q O,k O K S,k E B F,k D Q F,k E B D,k I J J,k K J O,k J Q G]),
  ([P F I J,P E M O,P O R T,N G J K,N E I J,P F L Q,P M O Q,P J M O],[k Q M I,k J A S,k E S L]), ([P E J M,P J M O,P D E F,P M O Q,N E F L],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k L E I,k K R Q,k M M F,k G T L,k B S F,k M G Q]),
  ([P E G J,P E G M,N F L M,N E F L,N M O R,P D E F,P F I K,P E G I,N A B D,N J K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A R,k O E S,k B E M,k K Q B,k K Q A,k K O G,k G S M,k D R D,k M Q S,k F J K,k F S T,k F S A,k F S L,k Q M K,k O B M,k D G L,k G A F,k G A E,k Q M F,k G A G,k O D A,k Q M M,k D A G,k Q M E,k D A F,k O B E,k G T O,k D A A,k D K G,k B F D,k Q L A,k Q M J]), ([P F I J,P O R T,N G I K,P A D E,P B D G,N F L M,N M O R,P E G M,P M O Q,P D E F,P I M O,N E F L],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k I I I,k J A I,k J A J,k M R O,k Q M G,k O B F,k D J D,k D A B,k D A A,k G L J,k L E B,k L E F,k F F M,k J R A,k J R L,k G K B,k I J K,k I J L,k J F E,k D Q I,k O D I,k E S R,k F R L,k I G K]),
  ([P F L Q,P B F L,N G I K,P O R T,N F I J,P F I K,P L Q S],[k A A E,k A A G,k A A Q,k G K B,k I J L,k F R E,k D T D,k I J K,k E D J,k O D I,k J B D,k I I Q,k D Q I,k F R L]), ([N F L Q,P M O Q,P F M O,P F I K,P A D E,N M O R,P I M O,N E F L],[k A A A,k A A B,k A A G,k M A T,k F J I,k L A O,k Q M G,k D G T,k F A A,k D G S,k J K S,k G J I,k J I Q,k J K L,k G K Q,k K D D]),
  ([P B F I,P O R T,N G I K,N F I J,P F I K,P F L Q],[k A A E,k A A O,k A A Q,k F R E,k I I J,k J Q M,k O B F,k Q M R]), ([P K L Q,P E G M,N E F K,N M O R,P D E F,N G K M,P E J K,P B D G,P G K L],[k A A B,k A A K,k A A O,k A A Q,k I E K,k L E G,k A T E,k G T L,k F F M,k M G Q,k K R J]),
  ([P E G M,N A B D,N F L M,P F I K,P D E F,N E F L,N M O R,N D E G,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k B E M,k G B K,k B M O,k D G T,k E R O,k J B J,k M Q S,k F J K,k B R I,k D G S,k K Q A,k Q M O,k D J F,k B R G,k K O F,k F S A,k A M E,k B G D,k E E F,k E R R,k D B G,k B D S,k F E L,k F R J,k A M D,k E T F,k M J J,k D D L,k O B M,k E B B,k G D E,k G D D,k Q O A,k Q M Q,k Q M S,k O B F,k D K G,k Q M R,k J Q E,k J R L,k M J S,k F F M]), ([N B F L,N I L Q,P F I K,P E G I,P A D E,P G M O,N E F L,P B D G,N F I J],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k D G T,k J B J,k M Q S,k D G S,k J Q M,k K O F,k J M J,k F E M,k F R J,k F F A,k J Q E,k O B M,k O L I,k M J S,k G D D])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N O R T,N J O R,P F I K,P E G I,P A D E,N E F L,N M O R],[k A A L,k F T F,k G D E,k D E D,k O L I]), ([N F I J,P F L Q,P F I K,P B D G,P G M R,N M O R,N E F L,P E G I,P A D E,N E F I],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k O E S,k D G L,k F I E,k F I G,k D R D,k J B J,k M Q S,k D G S,k M R J,k D R E,k K O F,k Q O E,k D M E,k F E M,k F R J,k Q M T,k O B M,k E D J,k J M J,k F E T,k O L I,k D O G,k G D D,k G D I,k M J Q,k M K O,k I E F,k J Q E,k D I S,k G K B,k O B E]),
  ([N J M O,N B F I,P A D E,P D E F,P F L Q,P L Q S,P B D G,P G M O,N G I K,N M O R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k O E S,k D O J,k G D E,k J D O,k D R D,k D K G,k M Q S,k M R O,k G D I,k O B S,k O D A,k F E M,k F R J,k M R M,k D A E,k O B M,k D A F,k G D D,k G L K,k M J Q,k M J S,k J Q E,k G K B,k I J L,k J F E,k O D I,k E S R,k L I G]), ([P B F L,P F I J,P A D E,N E I J,P J M O,P F L Q],[k A A A,k A A B,k A A O,k A A Q,k I I I,k J A I,k J A J,k O B F,k D Q F,k G K B,k I J J,k J F E,k L S A,k E S L]),
  ([P F L Q,P A D E,P B D G,N D E G,N E F L,P F I K,P D E F,P G M O,N M O R,P G M R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k G K T,k D G T,k K O I,k E R O,k D R D,k J B J,k M Q S,k F A E,k D G S,k Q O F,k D R E,k B K T,k K O F,k I I I,k J A I,k J A O,k D J F,k I T Q,k F E M,k F R J,k O B F,k O B M,k D K G,k Q O G,k O L I,k Q O I,k D E A,k F E T,k J Q E,k J Q R,k F T D,k J M E,k F R R,k M K Q,k J Q K,k G R S,k E S J,k E S R,k J K B,k L B T,k L D A,k F F O,k J T K,k K A S,k J Q L,k J J T,k E T F,k J G B]), ([N B F L,N F L Q,N E F L,N D E G,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k E O B,k D G T,k E R O,k M Q S,k M R O,k J D M,k D G S,k K O F,k F E M,k F R J,k J Q E,k D Q E,k O B M,k M K Q,k B T O,k E S J,k K A I,k L A I,k F F O]),
  ([N B F I,N G J K,N D E G,N O Q R,P B F L,P B D G,N E I J,N F L Q,P J O Q,P F J K,N D I J,P A D E,P Q R T,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k B R I,k G B A,k F F A,k M Q S,k B R G,k B T O,k J M A,k J M J,k A G A,k L S A,k M A M,k E S L,k F S O,k A L A,k J F E,k O D B,k G L D,k G K D,k O M G,k M F G,k M G I,k F F O,k M K T,k L A B,k E S J]), ([N A B D,N D E G,P F I K,N E F L,P D E F,N M O R,N F L M,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q O B,k B M O,k D G T,k K O I,k E R O,k A F D,k J B J,k M Q S,k F A E,k A M L,k E E G,k E S G,k E S I,k O Q K,k D G S,k B F Q,k I D G,k B K T,k F A A,k E B D,k I B Q,k K O F,k A O E,k I T Q,k Q O J,k F R J,k E B G,k F J I,k F J J,k L A O,k Q O K,k O B M,k I E M,k G D D,k G E B,k O L I,k D E A,k F E T,k F T D,k Q O L,k I I I,k F B F,k M R I,k M R J,k G E D,k F D K,k O L D]),
  ([P F I J,P J M O,P A B D,N F L O,N E I J],[k A A A,k A A B,k A A K,k L S A,k G R F,k E S L,k J F O]), ([N G J K,P B F L,P A B F,N E F Q,P F I K,P E G I,N E F L,N M O R,N E F I,P A B D,N G K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O F Q,k D A J,k K O I,k M M F,k D E D,k F S L,k M Q S,k D M B,k F R E,k O B D,k O B M,k G J I,k G J T,k F T D,k Q O O,k J M I,k O J Q,k E T F,k L A K,k L E G,k G K B,k O B F]),
  ([P B F L,P A B F,P F M O,P F I K,N M O R,P I M O,N E F L,N E F Q,P E G I,P E G K,N E F I,P A B D,N G K R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k Q O Q,k D G T,k A B B,k J B J,k M Q S,k B F S,k D G S,k A B A,k L E G,k G J I,k K O F,k O L I,k O B F,k F R J,k G K B,k O B M,k Q M G,k G D D]), ([P J O Q,P L Q S,P F L Q,P O R T,P A B D,N E F S,P E I K,P D J O,N E L Q,N G I K,P G J O],[k A A K,k A A Q,k K K F,k M J O,k J J M,k L I G,k G R T,k O D I]),
  ([N J M O,P A B D,N F L M,N E F S,P B E L,N E F Q,N D E G,N J K M,N B F L,N E F L,P F I K,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k O E S,k E R E,k D G T,k E R O,k A B B,k J R J,k D R B,k J B J,k L I K,k M Q S,k Q J O,k D G S,k B K B,k O B K,k K O F,k D O J,k F A A,k F G Q,k F L Q,k F S T,k G D E,k F R J,k D O I,k G D I,k J R M,k B J L,k J R Q,k O D A,k O B M,k E K G,k L E G,k E O M,k G J D,k G D D,k O B E,k L A O,k L I Q,k B K L,k D K G,k L D B,k G E M,k E S R,k Q O S,k G D K,k G R T,k J J M,k J K T,k K K G,k E K I]), ([N F I J,N E L Q,P J O Q,P A B D,P F I L,P L Q S,P F L Q,P J M O,P D E F,P F M O,N E F I],[k A A K,k A A O,k A A R,k F I F,k F I G,k D K G,k M R I,k M R J,k M O B,k G E D,k G R T,k A E R,k J J M,k J G J,k K K F,k E K G]),
  ([P L Q S,P F L Q,N E I J,P J O Q,P J M O,P F I L,P A B D,P D E F,P F M O,N E F I,P B E L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D G T,k D T D,k A B B,k D M D,k M R O,k D G S,k J D R,k G J A,k D J F,k D Q F,k Q Q A,k G R F,k Q O O,k J F O,k G R R,k E S M,k E S R,k J J M,k J B A,k J K G,k K K F,k J G F,k E K G]), ([P K L Q,N E K O,N B F I,N E F I,N E F Q],[k A A A,k A A B,k J A I,k L E G,k O J Q,k B J O])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N D E G,P F I K,P B E L,P D E F,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k D G T,k E R O,k A F D,k A F K,k G S M,k D S B,k J B J,k M Q S,k F A E,k D G S,k Q J R,k F I K,k D S A,k B K T,k Q J S,k Q M D,k D Q O,k I T Q,k B E M,k K O F,k K O I,k K Q A,k D Q F,k E S D,k F R F,k F R J,k I G T,k O B K,k O B M,k B E O,k F J K,k F S A,k Q O M,k F J L,k A B B,k A B G,k G E G,k G E I,k A B A,k G J I,k L I B,k L I K,k Q O R,k Q Q D,k Q O T,k O B F,k O L I,k D E A,k F T D,k Q Q B,k B T M,k L A K,k Q O O,k O J Q]), ([P J O Q,P J M O,N J O R,N F L Q,P G J O,N E F L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k A A S,k M A J,k L A K,k D G T,k M R O,k F A E,k F A I,k E T M,k D G S,k M J J,k J M G,k I I E]),
  ([P J M O,P G J O,N F L Q,P F I K,P I J M,N E F K,N J O R,P D E G,N I K M,N E F L,P G J K,N E G K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k D E R,k F J I,k Q Q F,k D G T,k M Q S,k F A E,k I A F,k J D J,k D G S,k B K T,k I T Q,k B G O,k F K K,k K R R,k B G M,k D Q E,k O B M,k B T O,k F G R,k F L R,k B A I,k B J O,k I A R,k A O J,k E E K,k E T L,k A M I,k A O I,k O L I,k M S E,k F J S,k G R B,k I I E,k J F A,k J E S,k E B I,k Q L O,k J Q I,k G K D]), ([P K M O,P M O Q,P D E G,N I K M,N F L Q,N I L Q,N E G K,N E M O,N G K O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k D G A,k D G T,k M Q S,k F A E,k B G L,k D G S,k O B K,k F A A,k F K O,k M A L,k M J S,k J R F,k G T Q,k I I E,k F J S]),
  ([N F I J,N F L Q,P D E G,N I K M,N E F L,P F I K,N E F K,N D F I,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q J S,k F J I,k F B D,k F B E,k F B F,k K D J,k K O I,k D L R,k M Q S,k F A E,k M R R,k D G S,k M R J,k F K E,k F K G,k B K T,k F K I,k D D L,k I T Q,k I A A,k F K K,k Q Q G,k O B M,k G D D,k L A O,k Q Q I,k F K J,k F R F,k M A K,k G R B,k M M L,k J F A,k G D J,k Q I S]), ([N F L Q,P D E G,N I K M,N E F L,P F I K,N E F K,N D F I,N E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q J S,k F J I,k Q Q J,k D G T,k K O I,k D I Q,k M Q S,k F A E,k M R R,k G R F,k I I I,k D G S,k B K T,k A E M,k J L T,k I T Q,k J F A,k B F G,k F J O,k F J Q,k F K A,k F K E,k J B A,k M A Q,k D B A,k F K I,k I A A,k F K K,k Q Q G,k O B M,k G D D,k G D J,k L A O,k Q I S,k Q Q I]),
  ([P K M O,N J O Q,P D E G,P F L Q,P F G L,N F L M,N J M O,N G K O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D G A,k D M J,k M Q S,k D F M,k D L S,k O B K,k O B F,k F S T,k D E J,k D D L,k I A A,k F K K,k O B M,k G D D,k O B J,k G D K,k I J L,k J A E,k J O T,k J R J,k L B I,k F A A]), ([N K M O,P F L Q,P D E G,N E I J,P L M O,N I K M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k F G A,k F K T,k F R F,k G A M,k D G T,k F A E,k B I A,k O D R,k D G S,k I A R,k G R B,k I A J,k I I E,k A M Q,k J F A,k E E J,k E B F,k J E S,k J Q G,k G K B]),
  ([P B F L,P G I K,P E J O,P J O Q,N E I J,P O R T,P D E G,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k D G T,k I J K,k M Q S,k F A E,k O D J,k D G S,k D Q O,k I I E,k I S J,k D Q I,k O B F,k G K B,k I J L,k J E S,k O D I,k E E J,k I S R,k I A J,k F L D]), ([P G I K,P O R T,P F G L,N K Q R,P J O Q,P E J O,P B D I,P D E G,N E I J,P F L Q],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k Q Q O,k D G T,k F A E,k J O T,k D G S,k L B G,k I S J,k J Q G,k O B F,k F G E,k J A E,k I S R,k O D I]),
  ([N J M O,N A B D,P F I K,P D E G,N E I J,P F L Q,P L M O,N I K M,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k D M R,k Q J S,k Q Q M,k B M O,k M Q S,k F A E,k D M T,k B R I,k O B K,k B K T,k B R G,k D O J,k F L Q,k F S T,k G D E,k I T Q,k B M E,k D O I,k B J M,k D E L,k Q Q L,k I A R,k D D L,k A M Q,k E T M,k I A A,k E B F,k L B E,k I T R,k Q Q Q,k F J S,k J L T,k I I I,k Q M T]), ([P E G I,N I L Q,P F I K,P F L Q,P D E G],[k A A G,k A A K,k B Q G,k G T Q,k J L T,k B Q J,k F R R,k A K D,k I J K]),
  ([N J O Q,N A B D,P F L Q,N E J M,P I J M,N I L Q,N O Q R],[k A A B,k A A G,k A A K,k A A L,k F G R,k F L R,k B A I,k B J Q,k I A R,k A O J,k E T K,k A O I,k M O I,k E B I,k I J K,k J Q I]), ([N A B D,P D E G,P F L Q,N I K M,P F I K,N E I J,P L M O,N F L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q J S,k Q Q R,k B M O,k D G T,k D I Q,k A F F,k M Q S,k F A E,k B R I,k D G S,k O M Q,k B K T,k B R G,k O B F,k I T Q,k B M E,k D K G,k Q Q S,k F J O,k F J Q,k F J S,k F K A,k M O B,k M R J,k D B A,k I A A,k F K K,k K R R,k O B M,k Q Q T,k M R I,k G E D,k I J L,k J A E,k J O T,k J Q O,k L B G,k J M K,k E T M]),
  ([P F I K,P D E F,P B E L,N F L M],[k A A A,k A A B,k A A D,k A A K,k A A S,k Q Q E,k B M O,k D G T,k A F D,k A F K,k G S M,k F A E,k B R I,k D G S,k Q J R,k B R G,k I B Q,k Q M D,k G S T,k F J E,k K O I,k Q Q K,k Q R A,k G E K,k J F A,k F J S,k G R B]), ([P D E F,N F L M,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q R B,k A F K,k M Q S,k M R O,k F A E,k B M Q,k F M O,k Q J R,k F I J,k F M R,k L Q G,k F M Q,k Q L T,k Q M D,k B B A,k G E E,k G S Q,k O B M,k D B R,k O B K,k K O F,k O R D,k G A E,k G D D,k F A R,k O B F,k M J J,k Q K L,k F A I,k Q L G])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P I J O,P J M R,P E F G,P J O Q,P A D F,P B D G,P D G J,P E F J,P B E L,P L Q S,N M O Q,N G J R],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k A A S,k D G T,k D K G,k M R I,k M R J,k M R O,k A K Q,k D G S,k G E D,k D F F,k A K R,k I I B,k F B A,k A D K,k L F G,k L F T,k K S D,k K S L,k G L O,k G L R,k E S L,k O K I,k M O I]), ([N E I J,P Q R T,P F G K,P E F G,N G J K,P L Q S,P E G L,N I J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k Q B F,k E L J,k E S M,k K R T,k D A J,k D I E,k F M G,k G S K,k M Q S,k E F B,k E I S,k F B A,k F R E,k A L A,k A D K,k M K Q,k M K T,k I A J,k Q D F,k B F M,k I F E,k M S S,k D J F,k O B K,k A J D,k A O B,k K Q J,k G M B,k A Q L,k L E R,k F E D,k M L F,k K S A,k M R A,k E B T,k F S O,k M R Q,k O D B,k L B K,k G J D,k F B B,k L J A,k M L O]),
  ([N M O Q,P J O Q,P B E L,P L Q S,P F G K,P E G L,N O Q R,N A B D,N D E F,N F I K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k G A E,k G D D,k G E B,k D S B,k M Q S,k M R O,k E A S,k D M B,k D S A,k E M L,k F B K,k L Q J,k L Q K,k A F S,k A Q L,k E F A,k E Q F,k F A T,k E Q S,k I E M,k A Q K,k I M F,k O J E,k E B D,k D E F,k F E T,k D F A,k Q R E,k F F S,k Q R F,k A M O,k I G B,k E T F,k J F B,k G I K,k G J A,k L F R,k F S O,k O D B,k G J D,k L K E,k L L A,k L L G,k M K T,k J T K,k F B A,k F F O,k L E O]), ([N E L Q,N G J K,P M O Q,P B D F,N F I K,P E I J],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k B I D,k K O A,k L F R,k I G B,k I R A,k M R O,k B D A,k F S O,k J L S,k F B K,k I O J,k I R S,k Q D F,k L S I,k B S M,k O B K,k B O G,k F E D,k F O G,k J Q T,k L G D]),
  ([N G J K,P E I J,P B E L,P L Q S,P B D F,N F I K,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k Q R I,k K O A,k I G B,k I Q S,k I Q T,k M R O,k G J A,k I I A,k I I B,k A I G,k J L S,k F B K,k D Q I,k E B O,k J F B,k Q D F,k F S O,k E F A,k O A S,k I R G,k I M I,k O D I,k G A F]), ([P E I J,N F J M,N F I K,P M O Q,N F L Q,P B E L,P J O R,N D E F,P B D F,P F G J,P J M O,P F G K,P L Q S],[k A A A,k A A B,k A A L,k A A O,k A A Q,k E Q L,k Q R J,k B I D,k B M Q,k I G B,k I R A,k D M D,k I R L,k B L M,k I L T,k M A I,k A I G,k O B K,k I D G,k E Q F,k M T O,k E B O,k A R L,k L Q D,k F E D,k G A F,k L S I,k O D A,k L K L,k G J D]),
  ([P G J K,P J O R,P B E L,P M O Q,N F I K,N F L Q,N F J M,N D E F,P B D F,P F G J,P J M O,P F G K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k Q B F,k E Q S,k M A I,k O J E,k B L M,k B M Q,k I T D,k D M D,k M R J,k M T O,k E Q F,k I D G,k I F J,k O B K,k L Q D,k A R L,k E B O,k G A F,k F E D,k O D A,k L S D,k L S I,k G J D,k M R K,k M T D,k F D L,k O A O,k L J K]), ([P K Q R,P A D E,P M O Q,N I J M,P B D F,N E I K,N F I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k B I D,k D I A,k D S E,k M Q S,k M R Q,k B I J,k F K T,k D S D,k L B O,k O B K,k D Q O,k F A A,k F L J,k D Q I,k J L B,k J R S,k J I T,k G K F,k G K Q,k J K M,k K D G]),
  ([N A B L,P A D E,P M O Q,N I L Q,N I J M,N M O R,P D E I],[k A A A,k A A B,k J I G,k J I T,k L D B,k J L B,k F A A]), ([N E F G,N I J M,N D E F,P B D F,P M O Q,P L Q S,P D E I,P E F J,P B E L,N G J K,N F I K,N F L Q],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k O E S,k Q B F,k E E D,k E Q F,k A L A,k D I D,k F M O,k D K G,k M Q S,k M R O,k M A L,k Q D F,k G L O,k O B K,k Q R M,k D G L,k G A F,k Q R O,k F L D,k F S O,k G A G,k A B R,k D I F,k M R A,k O D I,k G K R,k G R A,k M T A,k K D E,k L F E,k J R T,k F D D,k F E D,k K B L,k K S F,k M E A,k E R L]),
  ([N I J O,P M O Q,P B D F,N F I K,N D E F,P L Q S,P B E L,N F L Q,N G I O],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q B F,k D A O,k B M Q,k D I E,k F Q S,k D B R,k D S B,k M Q S,k A K O,k D E B,k F A J,k B O B,k F B F,k D S A,k E S F,k F A O,k B M T,k B O M,k Q E F,k M R B,k E Q T,k B S M,k D J F,k O B K,k B O G,k L O M,k F O G,k F S T,k D I J,k B R S,k Q R K,k Q R L,k E S L,k F S Q,k Q R Q,k K Q I,k Q R F,k F A S,k D S F,k M K A,k M S R]), ([P K Q R,P E F G,N I L Q,P M O Q,P J O Q,P I J O,P K M O,N G I K,P B E L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k M O D,k F R E,k D S E,k M Q S,k M R O,k M R Q,k D S D,k O B K,k M J K,k M J O,k M J Q,k D Q O,k F A M,k F A J,k F A S,k D Q I,k I M F,k I L T,k K Q J,k I I A,k O F Q,k I A J,k L F T,k M M S,k E S L]),
  ([P E L Q,N E I J,P I K Q,P O R T,P E I L,P B E L,P L Q S],[k A A K,k A A O,k A A Q,k A A R,k G J A,k I I B,k I B K,k M R O,k E D D,k O D I,k A O B,k I G K,k E S S]), ([N E I J,P O R T,P F G Q,P E F G,P I K Q,P B E L,P M R S,N B E F,P G O Q,P F G K,P F J O,P J O Q,P L Q S,N F I K],[k A A A,k A A B,k A A O,k A A Q,k A A R,k A A S,k Q B F,k D K G,k M Q S,k L B Q,k O D A,k Q R T,k L E R,k L E T,k L F G,k F B A,k E B R,k M L F,k G J D,k M T D,k L J D,k M L S]),
  ([N J M O,P F G Q,P J O Q,P L Q S,P D G I,P E F G,P I K Q,P B E L,P F G K,N F I K,N A B D,N J O R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k B B I,k B L A,k D O G,k D T D,k M M F,k G S K,k I M E,k O B A,k M Q S,k M R O,k E A S,k I O J,k K O B,k G D I,k J D R,k D F Q,k F B K,k D Q F,k F A R,k Q E F,k I G T,k I M G,k B S M,k D O T,k O B K,k B K G,k F O R,k F S T,k G D E,k B R J,k D E J,k K Q T,k I D G,k D D L,k B M D,k E E T,k F A J,k A Q G,k F D K,k I F F,k D F D,k E B B,k Q S A,k B F F,k I G B,k Q E D,k J F B]), ([P E F G,P M O Q,P L Q S,N F I K,P B E L,P J O Q,N A B D,P I J O,N G I K],[k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k F M O,k D S B,k D K G,k M R J,k M R O,k E A S,k D S A,k D B L,k F B K,k F E M,k D B K,k Q F J,k F A O,k Q R S,k I M F,k F M S,k D G E,k F B B,k Q S B,k M O B,k O J E,k D E F,k Q R J,k D F F,k E S L,k F B A,k I A J,k K S D])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P D E I,N J O R,P B D F,P F G K,N D E F,P M O Q,P L Q S,N E F G,P B E L,N F I K,N F L Q],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k A L A,k E E D,k E Q D,k F M O,k D K G,k M Q S,k M R O,k Q E F,k G L O,k D J F,k O B K,k L O M,k F S T,k L Q K,k M O B,k E Q S,k K S E,k Q R Q,k F D K,k B L M,k I D G]), ([P J O Q,N F I K,P B E L,P L Q S,N D E F,N F L Q,N A B D,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k D K G,k M Q S,k M R O,k A K O,k E A S,k D B L,k F B K,k F M R,k D B K,k D B R,k Q E F,k O B M,k F A O,k E S F,k D J F,k O B K,k Q R G,k Q R R,k M R J,k Q S D,k E E D,k E Q D,k Q S E,k L O M,k L Q I,k F S T,k F F F,k M O B,k E S L,k L F T,k Q R J,k G M B,k K E Q]),
  ([P I K Q,N D E I,N E L Q,P F K L,N B E F,P A D F,N M O R,P M O Q,P I M O,N A B D,P G K L,N D G J,N D I J,P E F G,N F L Q,P G J R,N G K Q,P M R S,P Q S T],[k A A G,k A A O,k A A Q,k A A R,k A A S,k Q B F,k L G D,k E B B,k D F R,k M R O,k M R Q,k A K Q,k A Q F,k M T D,k D I T,k E S S,k F F K,k M L D,k M L E,k F D M,k E S I,k B B K,k L F Q,k F F M,k J R A,k O J B,k G I F,k L G I,k E B R]), ([N D E I,P F K L,P A D F,P M O Q,N A B D,P G K L,N D G J,N G I K,N F I K,N E L Q,P E F G,N F L Q,P G J R,P M R S,P Q S T],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A R,k A A S,k A S E,k D S B,k M Q S,k M R O,k D S A,k B O O,k D B L,k E I D,k F B K,k D Q O,k B O M,k D B K,k A E A,k Q F J,k F A O,k B S M,k D J F,k O B K,k G O I,k I F F,k L E R,k B O G,k F O G,k G O D,k Q S G,k A T M,k F M S,k L S I,k M J Q,k D Q I,k E G K,k F F M,k A T B,k O J B]),
  ([N F I K,P L Q S,N A B D,N F L Q,P B E L,N G I K,N D E F,N F L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k O E S,k Q B F,k Q S F,k F M O,k M Q S,k M R O,k E A S,k F Q R,k B O O,k D B L,k F B K,k F M R,k M R J,k B O M,k D B K,k D B R,k Q E F,k O B M,k F A O,k B S M,k D J F,k O B K,k F O T,k F T D,k B O G,k B R L,k B R R,k D E A,k D E M,k L Q I,k F O G,k I D G,k B R G,k D D L,k E E T,k E Q D,k F A L,k A Q G,k A D K,k O J E,k D O G,k G D D,k G D I,k M R S,k G D K,k I I B,k L E R,k Q S I,k G L O,k K Q J,k F A S,k F A T,k M J Q,k M L E,k M T D]), ([N E L Q,P F M O,N G I K,P M O Q,P E F G,P F I K,P E F I],[k A A S,k L F K,k L F A,k A K Q,k B B K,k M J Q,k E S G]),
  ([N M O R,P M O Q,N G I K,P F I K,N F L Q,P B E L,P L Q S,P B D F,P E F G,P E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k A A S,k B M O,k I M K,k F R E,k G D M,k G S M,k D R D,k D K G,k M Q S,k F A E,k I B Q,k I G Q,k D R E,k E F D,k O Q T,k K Q S,k O B J,k F S T,k G D E,k F S A,k K Q T,k O D A,k I O D,k F A J,k A R I,k F E D,k Q S K,k I I A,k I I B,k F E B,k Q M A,k G M O]), ([P I K M,P I J O,P F I K,N F L M,N G I K,P B E L,P E F I,N F L Q],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k B O K,k I M O,k I M R,k K R B,k I M S,k O B A,k M Q S,k B Q A,k O B I,k F R J,k I G S,k I G R,k O B M,k L T M,k M M Q,k F R L,k G D J,k O D F]),
  ([P E F G,P L Q S,P B E L,N A B D,N G I K,N F L Q,N F L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k Q R D,k F R E,k D T D,k D S B,k M Q S,k M R O,k E A S,k F A E,k E R E,k J D R,k D S A,k D B L,k F R J,k B B B,k A I L,k D Q F,k D B K,k O B M,k I M K,k I G T,k I J J,k F A O,k Q S J,k I M F,k B M M,k G O J,k I B Q,k I D G,k E F D,k F B E,k F B F,k Q S M,k D B I,k D I B,k F R F,k O B K,k F S A,k Q S L,k K T M,k G A E,k G D D,k A R I,k K T K,k M J J,k O J E,k A Q K,k B L T,k D E A,k D E F,k F E T,k E B D,k E G I,k F D J,k F T D,k Q R E]), ([P E L Q,N M O Q,N G I K,P E I K,N F L Q,P F G M,P B E L,P L Q S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k G J A,k I I B,k J D O,k F R E,k D T D,k I I A,k I B K,k D S B,k I R R,k G E D,k I R M,k M B Q,k F E M,k F R J,k D R T,k D Q F,k D Q I,k O A T,k I G T,k F R L,k G A E,k I G K,k K I K,k J F D,k E F O]),
  ([P B D G,P F L S,P D G I,N G J M,P E F L,N B E I,P G J K,N E F I],[k A A B,k J L Q,k I E J,k G G R,k E F I,k J F D]), ([N Q S T,P G J K,N D E F,P G M O,N A B D,P D G I,N G J M,P E F L,N B E I,N E F I,P F K Q,P I O Q,N J K Q,N M O Q],[k A A G,k A A Q,k A A R,k A A S,k E Q O,k G D A,k G E D,k M S B,k E A S,k M F S,k D R S,k I D K,k Q S R,k E B B,k E B D,k K D L,k K I T,k I O I]),
  ([P D G J,P Q S T,P A D E,P G M O,P E K L,P L Q S,P F K Q,N A B D,N D E F,P G J O,P G J K],[k A A B,k A A O,k A A Q,k A A S,k D T K,k Q A F,k K E Q,k E A S,k D T I,k K B M,k G M D,k G K R,k L L F,k J I I,k K I B]), ([P I K Q,N G J M,P D G I,N D E F,P E F L,N A B D,P A D E,P L Q S,N O Q R,N F L Q,P F I K,P I O Q,N M O Q,N E L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k B O R,k O O L,k F S S,k G A E,k L F A,k J B K,k G B A,k J B J,k B O Q,k L S T,k A L E,k E Q K,k B T O,k B D R,k E S S,k M A M,k L S A,k F S O,k E S L,k I G B,k Q S S,k I R T,k M T O,k F Q S,k L F T,k F T D,k Q S T,k E B B,k E F I,k J L Q,k Q S R,k J F D,k M G G,k G G O,k E R D]),
  ([N E F I,P E F K,P D G I,N D E I,P A D G,P F K L,N F L O,P J M O,P B D G,N D E F],[k A A A,k A A B,k J L Q,k E Q K,k G G O,k L S A,k J F D,k E S L,k I G B]), ([P E F I,P B D J,P D J O,P E I K,P L S T,P B E L,N D F I,N E F G,N E L Q,P I O Q,P F I K],[k A A A,k A A B,k A A O,k L F D,k D G T,k F B T,k D G S,k I F G,k E B O,k G I F,k G J D,k J T I,k L K R])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N D G J,P K M T,P E F L,N D E F,P L S T,P D G I,P J M O,P B E L,N E F G,N E L Q,P I O Q,P F I K,N O Q R,N A B D,N G J M,P G M O],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A S B,k A K S,k E Q F,k E B B,k A T A,k E F I,k B M O,k D G T,k G B A,k M M F,k D M D,k J B J,k E R S,k A S S,k A D T,k D G S,k L F J,k L R D,k D J F,k E B I,k G M E,k A L A,k O K L,k E S R,k F F F,k L F O,k F G R,k Q T D,k J F I,k Q T B,k Q A I,k E R B]), ([N J O Q,P F O Q,P L Q S,P E K L,P A D E,P G M O,P J M R,P I O Q,P F I O,N A B D,P L S T,P D G J,N D E F,N E L O,N F L O,N O Q R],[k A A B,k A A L,k A A O,k A A Q,k A A S,k O E S,k F T D,k E A S,k D E D,k K G J,k K I J,k I E J,k G M D,k E B D,k L J S,k L J T,k L L F,k G D K,k M T S,k K I B,k G A G,k J I I,k K M G,k G K R,k K B Q]),
  ([P J O R,P I M O,P L S T,N A B D,N D E F,N D F I,P G M O,P F J K],[k A A A,k A A B,k A A K,k A A O,k E A T,k O L A,k I D G,k I E M,k K E R,k A L G,k E B G,k I B M,k K G S,k L L A]), ([P J O Q,P G M O,N A B D,N E L Q,N D E F,N J K M,P J M O,N F L Q,N J O R,P I O Q,P F I K],[k A A A,k A A B,k A A D,k A A S,k B M O,k D G T,k F Q S,k E A S,k D G S,k M A Q,k I D G,k I B Q,k E Q K,k F D K,k I F G,k L F D,k O M J,k K I O,k E B D]),
  ([N M O Q,P L Q S,N A B D,N D E F,N F L Q,P E F L,P B E L,N E F G,N G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k A I L,k E E D,k E Q D,k E Q E,k E Q F,k F R E,k D T D,k M M F,k D K G,k M Q S,k M R O,k E A S,k I T Q,k J D R,k D B L,k F E M,k F R J,k F R K,k D Q F,k D Q T,k O B M,k I G T,k I J J,k D R A,k M O A,k F S E,k G A E,k G B D,k G D D,k G E B,k Q S J,k D J F,k D R I,k L R B,k L R D,k L R S,k I B Q,k B D R,k A L A,k E S R,k Q S Q,k Q T A,k F R L,k O D B,k Q T E,k Q T G,k Q T I,k F T D,k D E A,k K I M,k K D L,k B R B,k L F D,k I O J,k B R A,k E Q K,k Q T F,k L R Q,k F Q Q]), ([N F K M,N I M O,N G I K,P F I M,P F I J,P I J O],[k A A A,k A A B,k A A O,k B O I,k L R G,k J A K,k D B I,k O B K,k F S A]),
  ([N E F I,P I J O,N F L M,N D E F,P B D F,P F I K,N F L Q,P M O Q,N G I K,N E L O],[k A A A,k A A G,k A A O,k A A Q,k E Q K,k E Q M,k B L B,k L Q B,k L R K,k M A Q,k M A T,k I T Q,k D S M,k J E M,k Q T K,k F T D,k G D J,k M B D,k D E A,k F R F,k G B K,k M A S,k I K E,k G B O,k O T I,k O D T]), ([P I J O,P L Q S,P B E L,N A B D,N G I K,N F L M,N F L Q],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k Q R D,k Q S O,k F R E,k D T D,k D K G,k M Q S,k M R O,k E A S,k E R E,k E Q F,k J D R,k D B L,k F R J,k A I L,k Q T J,k D Q F,k O B M,k M A L,k I G T,k I J J,k F S E,k Q S J,k I B Q,k Q T L,k A L A,k I F G,k I M K,k Q S M,k E S S,k E B O,k F B E,k D B I,k F R F,k G I F,k G J A,k M O B,k O B K,k L F D,k F F M,k F S A,k F S T,k B Q Q,k L G D,k K F R,k J R A,k E B B]),
  ([N I K M,N I M O,N G I K],[k A A A,k A A B,k A A O,k A A R,k D B I,k F R F,k M Q S,k F S A,k O B K]), ([N D G J,P F L S,P E F L,N B E I,P D G I,N E F I,N G J O,N A B D],[k E F J,k E J J,k J F D,k J L Q,k G G R]),
  ([P L Q S,N A B D,N G I K,N F L M,P B E L,N F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k Q R D,k Q S O,k Q T M,k F R E,k M Q S,k M R O,k E A S,k E R E,k D A Q,k F E G,k F Q R,k F R J,k Q T J,k D A O,k Q S F,k O B M,k I B Q,k F S E,k A L A,k F B F,k Q A D,k E S M,k I M K,k L Q B,k M A M,k I G B,k E Q M,k E Q O,k M A T,k L T O,k Q T O,k B O I,k D J F,k M A S,k M F L,k I D I,k F S J,k G B O,k Q T Q,k I E J,k K D L,k O T E,k E B E,k O D T,k G A I,k G B T,k K K M,k I O K]), ([N A B D,N G I K,N F L Q,N F L M,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k Q R D,k Q T R,k F R E,k M M F,k M R O,k E A S,k F A E,k O B F,k O B D,k B S I,k D Q A,k I J R,k I Q S,k M A R,k M B A,k M M T,k D T A,k B S J,k B S R,k F B K,k F D E,k L T S,k D K L,k B O D,k F Q B,k B R J,k Q D T,k J M D,k M K Q,k O D R,k D J F,k D M E,k I G E,k F B A,k F O R,k K S D,k K S I,k E E D,k E Q F,k M B F,k G A G,k M D R,k E R L,k K S F,k F E D,k J R B,k J S D,k I G L,k G K G,k E T F,k J G B]),
  ([P B E I,P D G J,N M O R,P A B D,N F I K,N I K M,N D E F,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k D B I,k D I Q,k F M O,k A B B,k A F G,k M Q S,k M R O,k A K O,k D B Q,k A B O,k G I F,k G G G,k F M R,k E S E,k G K F,k E S R,k O F A,k O B M,k G E M,k G E Q,k B F M,k O G D,k M K Q,k O B F,k F B A,k D K G,k K S D,k O G B,k E Q F,k G A E,k L Q J]), ([N M O Q,N B E I,P A B D,N F I K,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k F M O,k M Q S,k M R O,k E L M,k F B K,k F M R,k O B M,k G A E,k G D D,k L Q J,k M J J,k E I R,k F A I,k G F K,k J F L,k L Q I,k G Q G,k G Q I,k F T D,k E L J,k J M D,k O B F,k M R J,k D K G,k F D K,k L S L]),
  ([P L Q S,P J M O,P E I K,P A B D,P M O Q,N D E K,N M O R,P I M O,N G I K,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k D O F,k F R E,k A B B,k D K G,k D O E,k G I F,k G J A,k M O B,k L G D,k E L I,k G Q G,k L F R,k L F T,k J K Q,k F Q S,k E K I,k M T O,k K K E,k K K G,k G F B,k L K L,k L L G,k F R L]), ([P J M O,N B E I,P D F I,N F K O,P A B D,N F L Q,P M O Q,N M O R,P I M O,N G I K,P B E L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k A J E,k F R E,k M M F,k M M R,k A B B,k M Q S,k M R O,k B I M,k O B D,k G I S,k E L M,k G E T,k D T A,k R A B,k D K L,k D Q K,k O B F,k F R M,k B S I,k G Q I,k I Q S,k L G A,k M M T,k B O Q,k J F L,k E G R,k J G F,k G F A,k B Q I,k E I R,k K I L,k M B F,k E K F,k G A G,k M R G])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P D G J,N F I K,N I K M,N M O R,P A B D,N F L Q,N G I K,P B E L,N D E F],[k A A E,k A A K,k A A O,k A A Q,k A A R,k F B J,k Q T O,k Q T T,k G D M,k A B B,k M R O,k A J E,k R A A,k G I Q,k B O O,k G E M,k B O M,k R A D,k F S T,k K F G,k K F K,k L G D,k G F A]), ([P M O Q,N F I K,P A B D,P L Q S,N D E K,N G I K,P B E L,P K M O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k F M O,k A B B,k D K G,k M Q S,k M R O,k G J A,k M O D,k O B K,k F B K,k L G E,k Q T O,k A O Q,k L G D,k F A A,k L D B,k G E M,k E S R,k G I F,k R A B,k F S T,k L O M,k E I O,k G F K,k J Q T,k L S M,k F E D]),
  ([N F I K,P K M O,P A B D,N G I K,P B E L,N D E F,N F L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k M M G,k A B B,k M Q S,k M R O,k A K O,k D L Q,k O B K,k D J F,k F M R,k L Q L,k R A E,k O B M,k E R B,k A M B,k A Q F,k F E T,k E T I,k F D D,k F D F,k B J J,k M B A,k B R G,k G E T,k O B F,k G G O,k R A F,k G A E,k G D D,k L Q J,k O J E,k E K K]), ([P D F I,P G M O,P A B D,N D E K,N G J M,N G I K,P F I K,N D L Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A Q T,k G F J,k K M A,k B M O,k K D S,k F R E,k I K M,k M Q S,k A F R,k E I R,k F R L,k A R J,k K E L,k F R J,k E J I,k L Q D,k G G J,k G F B,k O B M,k M R J,k L L F,k L L G,k E K G,k K I B,k K K D,k F T D]),
  ([N B D F,P Q R T,P E F L,N D E K,N G I K,P E I K,P A B D,N F L Q,P J M Q,N D F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A G E,k E I T,k E J A,k E J B,k A F D,k I R R,k M Q S,k E I R,k M A M,k M A O,k D B L,k E I I,k F R J,k D I A,k E J O,k O B M,k Q T O,k G O B,k K D M,k K E R,k F S E,k M A T,k A E E,k G F B,k G F D,k G A E,k L L F,k K I D,k K I E,k E F O,k F Q S,k M T O,k L J M,k M B L,k L L G,k O D B,k K K B,k L M D,k E F T,k M F T]), ([P D E L,N E F I,P A B D,N D E K,P F J K,N D E F,N G I K,P J O R,P K Q S,P E I K,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k A L L,k E Q O,k G F B,k I R R,k M Q S,k G F S,k L K L,k D B L,k F R J,k M F T,k M G B,k F R L,k O B M,k E Q T,k L L G,k F S E,k G O L,k K K B,k J F G,k E K B]),
  ([N I J O,P Q R T,N D E F,P B F L,P F J K,P A B D,P J M O,N F L O,N D E K,N G I K,P E I K,P B D F,N F L Q,N D F I],[k A A A,k A A B,k A A D,k A A O,k A A R,k A B G,k F B F,k F E G,k F Q S,k M J I,k M Q S,k G R F,k I M K,k M A M,k J F Q,k M T O,k E J I,k R A K,k K E Q,k K E R,k F S O,k O J I,k O D B,k G O L,k G K D,k E Q T,k M G B]), ([P A E F,N F K O,N D F K,N G J M,N O Q R,P D G I,N B E F,P F I K,P L S T,N D E F,N F L Q,P E F L],[k A A A,k A A B,k A A O,k A A Q,k E K S,k A L J,k B M O,k D G T,k A E G,k O J G,k D G S,k G Q O,k F T D,k G O J,k K I B,k J L Q,k E J I]),
  ([P J O Q,N A E F,P A B D,N J O R,N E L Q,N D E L,P F J O],[k K K F,k L F G,k E K G,k J G E]), ([N A E F,N D E L,N G J M,N E L O,N D F I,N O Q R,N J O R,N E L Q,P A B D,P F J O,P I O Q,N D E F,P J M O,N F L O],[k A A S,k R A O,k F A I,k F T D,k K I J,k K T J,k E J I,k J E T]),
  ([N D E L,N G J M,N E L O,N O Q R,P D G I,P A B D,N F L Q,P I J O,N D E F,P F I K,N D F I,N E L Q,P F J O,P I O Q,P J M O,N F L O],[k A A A,k A A B,k A A O,k A A R,k D G T,k M R J,k D G S,k R A Q,k G O J,k E Q K,k G R F,k M A Q,k J F Q,k F T D,k E J I,k K I J]), ([P G J O,N B E F,P A B D,P D G I,P F I K,N G J M,N E K O,N D E K,N E L O],[k A A A,k A A B,k A A L,k D E T,k K I B,k D G T,k D E D,k E J I,k D G S,k O J E,k J L Q,k J E T,k G O J]),
  ([N M O Q,P F I K,P A B D,N G I K,N E L Q,N D E F,N F L Q,P E F L,N E L O,P B F L,N D L Q,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k O O L,k D T O,k B M O,k F R E,k A B B,k J B J,k M Q S,k D R D,k B R I,k B O F,k D B L,k F E M,k F R J,k D R E,k B D L,k B R G,k B D E,k D Q E,k O B M,k D J F,k B J J,k G E M,k B T O,k F S E,k G A E,k G D D,k G E B,k G E T,k E S R,k M J J,k F T A,k R A I,k R A J,k A B G,k R A L,k G J M,k M R J,k E M S,k R A R,k A L L,k G F B,k G F S,k L L F,k M G G,k E R D,k G G O,k R A S,k F T D,k F T F,k L F G,k M A Q,k O D A,k E K L,k O J G,k L F A,k J G E,k F R L,k E K G,k L L G,k K K D]), ([P K M O,P A B D,P B E L,N G I K,N D E F,N F L Q,P E F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k R A G,k A I L,k F R E,k M M F,k A B B,k A F K,k M Q S,k M R O,k O O L,k B O F,k O B D,k O B K,k D J F,k O B F,k B D E,k G I T,k F R G,k Q T O,k G G L,k G J A,k B I M,k G E M,k O B L,k G E T,k E S R,k R A T,k G I F,k K M D,k L G D,k M A T,k R A B,k A J G,k E Q M,k G D E,k A J F,k G O J,k L F A,k O D A,k F R L,k G J D,k L L G,k K K E,k E K I,k A G O,k J K O,k G G G,k L E Q,k A Q S,k F E D,k A R R]),
  ([N B D I,P F I O,P I O Q,N D E M,N J K M,P M Q R,P I K M,P E I K,P A B D,N E L M,N D E F],[k A A G,k A A K,k A A O,k A A Q,k I R R,k E J T,k K F F,k K F L,k G F B,k G F D,k L K K,k L L I,k G B R,k K K K,k L M E,k E K B,k M G M]), ([N G I K,N F L Q,N F L M,P B E L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k Q R D,k Q T S,k F R E,k M M F,k O B A,k M Q S,k M R O,k E R E,k A B B,k O B D,k D B L,k F E M,k F R J,k R B A,k G I R,k G I T,k O B M,k D J E,k F R F,k Q F I,k F S E,k G D T,k A L A,k F B K,k F B O,k E S S,k K R B,k M A S,k B O I,k G I F,k E Q K,k E Q O,k A I F,k G R F,k L Q B,k L T O,k J F Q,k F S J,k G B O,k G S G,k J L D,k R B B,k A F T,k J F G,k Q T L,k J L K,k D A O,k K D L,k E J J])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N D I K,P F I J,N F L O,N F L Q,P F I M,P G I K,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A S G,k A T O,k F G A,k J A K,k J D I,k A S J,k O B K,k F G D,k F E F,k F G I,k O B M,k L S A,k M A T,k G D D]), ([N K M O,P Q R T,P A E F,P E F L,P L M Q,N I K M,N D E F,N F L Q,P F G K,P L M O,N D G K,N D F K],[k A A O,k A A Q,k G A M,k F F I,k F D Q,k G S F,k M A K,k J L K,k G A Q,k E R D,k O D T,k M G G,k G Q B]),
  ([N D G I,N G M O,P A E F,N I K M,N D E F,N F L Q,P F G K,N O Q R,P A B D,P F K L,N F L M,P F I J,P G K L,N B F G],[k A A A,k A A B,k A A D,k A A O,k A A Q,k E R G,k J A K,k E J G,k F E G,k F E I,k I T Q,k A F O,k G G F,k L R K,k M A Q,k L T L,k G F O,k A T I,k G D J,k A T G,k R B F,k B A R,k O B K,k A T B,k F F M]), ([P K M O,P D G I,N D E K,N I M O,P M O Q,N E L Q],[k A A A,k A A B,k A A O,k A A R,k L G E,k M Q S,k K F I,k O B K,k F S A]),
  ([P K M Q,N K M O,P F I J,N J M Q,N E L Q,P E F K,N E L S,P E K M],[k A A D,k A A O,k L F I,k L L D,k L R G,k M T R,k F Q S]), ([N J M O,N O Q R,N E L Q,N F L M,P A E F,P A B D,P G I K,N D E F,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k G D D,k A D J,k D A J,k D G T,k F Q M,k A K O,k F A E,k A B D,k D D M,k D G S,k E R O,k B L D,k G O G,k L O T,k G J F,k D D L,k L O I,k K O R,k B L A,k E Q F,k G E T,k G O J,k M A L,k E Q K,k E Q M,k E Q O,k M A O,k R B G,k M A T,k K D K,k K E O,k R B I,k A E G,k G F B,k E T O,k G Q O,k R B J,k K I A,k G A Q,k F S E,k L T B,k L T O,k J L K,k G S G]),
  ([N I J M,P A E F,P A B D,P E F L,P G I K,N D E F,N B D I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k E J O,k D A J,k D G T,k F J O,k K D M,k K D Q,k K E R,k D G S,k A E G,k B L M,k G F B,k K O R,k G Q O,k G O L,k G E T,k E Q T,k K I E,k F Q S,k M E M,k M G B,k B E F,k B E T]), ([P A E F,P A B D,P G I K,N D E F,N E L Q,N F L M,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k E R E,k D A J,k D G T,k M M F,k M Q S,k A K O,k F A E,k D D M,k D G S,k O B D,k E R O,k B L D,k L O T,k D D L,k G O T,k K O R,k B L A,k I T Q,k G E T,k G O J,k E Q K,k E Q M,k R B E,k G G G,k R B L,k L S A,k R B K,k O B M,k E T Q,k F F J,k G Q O,k G G F,k A E G,k E J G,k K D K]),
  ([P F I J,P I M O,P E F L,N E L T,N D E K,N E L S,P F G M,P E F K,N J K Q,N B D G,P A B D,N A E F,N F L Q,N B D I,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k I M K,k J A K,k L O K,k E J G,k I O J,k L L F,k E G F,k E G G,k J F I,k B S E,k E T Q,k K I A,k M A T,k O B M,k F S E,k G A E,k G D D,k G E B,k K I D,k O J I,k E F O,k G O B,k K I E,k F Q S,k M T O,k L J M,k M B L,k L L G,k O D B,k K K B,k L M D,k E F T,k M F T]), ([P D I J,P D M O,N E L T,N E L S,N D E K,N D E J,N M O R,N J K Q,N F I J,P F G M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k A M Q,k A Q Q,k D G T,k I E M,k I L J,k K E R,k L L F,k A Q R,k L K F,k A F M,k E T Q,k K I E,k A G D,k O B M,k F M L,k L Q D,k E A S,k M T O,k G A E,k G A F,k K J T,k K K E,k O A G,k L L B,k L M I,k G G M,k F M M,k O A O,k K M S]),
  ([P M O Q,P I M R,P E F K,N E L S,N B D G,N I K Q,P F G J,N D E K,N E K M,N M O R,P D M O,P I J M],[k A A G,k O E S,k K K E,k M M S,k L L G,k D O J,k F S T,k G D I,k K F J,k M Q B,k E J K,k L J M,k M B K]), ([P K M O,N E L S,N D E K,N I K Q,N B D J,P A B D,P F I K,N B E F,N E L O,P F G J,P E F K,N B D G,N B D I,N E L T,N D E J,N J K Q,P F G M,P E F L,N A E F,N F L Q,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k O O L,k E J G,k L L F,k M Q S,k O B F,k B K B,k E T Q,k K I A,k O B K,k B K L,k K F I,k O B M,k F S A,k F S E,k K I F,k R B O,k A G Q,k E K A,k E G E,k E K I,k L F D,k L J E,k R B Q,k E J O,k E J Q,k R B R,k M Q M,k G D D,k E K G,k K I G,k L R L,k E K F,k R A S,k M O G,k F T D,k L L G,k K K D]),
  ([N F I J,P I J R,P E F K,N E L S,N D E F,N K M O,N I K M,N O Q R,P F G J,P I J O,P G J K,N E L Q,P I O Q],[k A A O,k E Q K,k Q F I,k L F D,k E I T,k F B T,k Q I R,k M O R,k L J L]), ([N D I J,N B D I,P I O Q,P A B D,N I K M,N E L S,P E F K,N F L M,N K M O,N E L Q,P E K M,N F L Q,N D E F,N O Q R,P F G J,P G J K],[k A A G,k A A K,k A A O,k E J Q,k E J R,k G A M,k R B T,k L R G,k L R K,k L F I,k L J L,k G S F,k G A Q,k M O R,k J L D,k L L I,k E K B,k K K K]),
  ([P A B D,N F L Q,N F L M,P B E L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q R D,k R B D,k D G T,k M M F,k A B B,k A F K,k M Q S,k F A E,k A K O,k E R E,k D A I,k D G S,k O B D,k B L D,k L O T,k M A E,k E R O,k I L O,k I S J,k L O I,k G I T,k B L A,k I T Q,k Q J S,k K O O,k K O R,k E Q D,k E Q F,k E Q G,k O B F,k G E S,k G E T,k M A I,k G G L,k G J A,k R B M,k J E T,k E J G,k E J L,k K D K,k K E O,k A S G,k A S R,k G G O,k G F B,k G F D,k G G G,k G G J,k L L F,k R B S,k E T Q,k K I A,k D M D,k E T O,k Q F I,k O B M,k F Q M,k A G B,k F S E,k R D A,k A M Q,k K I E,k K M B,k E M J,k F Q R,k Q A D,k R B J,k Q E I,k L J L,k G A I,k L T A]), ([N I J O,N O Q R,N K M Q,P E F K,N E L S,P F I O,N F L M,N D F I],[k A A D,k Q A D,k D A Q,k L J L,k F S E,k L T B])
]
private def rs31 : List (List Lit × List Cid) := [
  ([N O Q R,N K M Q,N F L M,N D E F,N A B D,P G I K,P E F K,N E L S,P F I J,N F L Q],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k A A S,k E R E,k D A J,k L Q B,k D G T,k I K K,k I M K,k B K R,k G B S,k I O J,k E A S,k F A E,k G B O,k D G S,k E Q O,k D Q S,k L O T,k D T Q,k R D D,k J B A,k L R G,k M A Q,k D O M,k L J L,k Q I M,k G D J,k M O R,k A S E,k E B B,k E B F,k I E D,k Q I Q,k F E R,k Q G A]), ([N K M Q,P F I J,N F L M,N E L S,N D E F,P E F K,N A B D,P G I K,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k R D E,k M A M,k I K K,k I M K,k J A K,k J A L,k I O J,k F A E,k D R R,k D M F,k A L A,k E Q Q,k O B M,k L O T,k I O K,k F Q O,k D M K,k L T E,k L T G,k B S Q,k L R Q,k F Q R,k E S O,k F R A,k E R K,k L R K,k L K I,k M T Q,k J E M,k L J Q,k G A L,k O B K,k O D L,k M D E,k O A L,k F S G]),
  ([N K O Q,N M Q R,N F K O,P F I M,P F I J,P F G M],[k A A D,k O E S,k L T I,k L T G,k B K R,k D L B,k F S B,k F R A,k G B G,k D A K,k D O L,k I T J]), ([P D G I,N M Q S,P F I R,P B D F,P Q S T,P L Q S,N E L Q,P M O Q,P E K L,P A D E,N D E F,P K M O,N I M O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k O E S,k R B I,k M Q S,k F A E,k J I I,k O B K,k G K R,k F S A,k K B K,k K F B,k L E Q,k F E D,k M D A,k K B O,k F S I,k M E J]),
  ([P M O Q,P K M O,P F K L,N D E F,N E L Q,P L Q S,P F I J,P G K L,P B D F,P E K L,P A D E,P E F K,P K M Q,N G K M,N J O Q,N F L Q,P F G M],[k A A A,k A A B,k A A D,k A A O,k A A S,k M A L,k G R F,k I M K,k J A K,k J A L,k F A E,k E Q M,k E Q R,k O B J,k O B K,k A E M,k M A T,k G D K,k F F M,k O D M,k A T E,k R D I,k E F G,k E J G,k F E J,k A D S,k J I L,k M D D,k G K R,k G M Q,k L F K,k A L S,k J Q S,k F A A,k G G O,k K B T,k J K K]), ([P Q S T,P D G M,P B D F,N F O R,P F G M,N J O Q,P J M R,P A B L,P L Q S,P K O Q],[k A A A,k A A B,k A A G,k A A R,k O E S,k Q B F,k G K R,k M Q S,k M S Q,k O B M,k O D O,k M T S,k G A G,k K M G,k M D I,k K B Q]),
  ([P I J O,P F I J,N D E F,N A B D,P G I K,N E L O,N F L O,N E L S,P E F K,P K M Q,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k K T L,k E R F,k M A Q,k D A J,k D G T,k J A I,k J A K,k L O K,k B K R,k J B A,k I O J,k L L F,k A K O,k E A S,k F A E,k A L E,k E E E,k E Q M,k D D M,k D G S,k O B F,k O B L,k B D R,k B L O,k E R O,k B L J,k D D L,k B K L,k M A K,k R D G,k L F I,k O B M,k L R G,k D O M,k F T D,k R D J,k F R A,k G B D,k G D D,k K T F,k L R O,k L R Q,k E I G,k E S L,k F E F,k F Q Q,k J I R,k L K J,k G M T,k I E D,k E F I,k E B D,k K G J,k L J T,k R D K,k G D K,k O A M,k L J S,k F S D,k M D J]), ([N M O R,P M O Q,N D F I,P F J K,N D E F,N F L Q,N I L Q,P J O R],[k O Q T,k D O I,k D O J]),
  ([P F I J,P E F K,N F L Q,N D E F,N A B D,P G I K,N E L O,N E L S,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k O E S,k R D F,k B M Q,k D G T,k I K K,k I M K,k J A I,k J A K,k J A L,k L O K,k I O J,k F A E,k B B T,k B M O,k D G S,k A L A,k E E E,k E Q M,k E Q O,k E Q Q,k O B F,k O B L,k B S E,k B I B,k B L J,k B Q F,k B K L,k R D L,k G L R,k R D G,k D A Q,k E S M,k F E G,k F Q S,k O B M,k L K E,k I E D,k L L A,k E B D,k E B E,k A O K,k K G R,k A M M,k G A E,k L K D,k R D M,k D G J,k M T T,k O B K,k G A G,k E T J,k F Q M,k B S L,k L K T,k L F S,k E R J,k D O L,k M T R,k F R A,k L J R,k O D M,k L K J,k M D G,k O A O,k F S F]), ([N O Q R,P M O R,N F L M,N I K M,P B D I,N J Q R,N A B D,P G J K,P I J O,N D E F,N F L Q,P I J R,P F G J,P E F K,N E L S,N F I J,N E L Q],[k A A B,k A A O,k A A Q,k A A S,k Q J S,k E R E,k I T D,k I O J,k E A S,k O B K,k Q I R,k R B T,k F S E,k G B I,k Q G A,k Q I Q]),
  ([P M O R,P B D I,N F L M,N I K M,N D F I,N A B D,P G J K,N D E F,N F L Q,P F G J,P E F K,N E L S,N F I J,N E L Q],[k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k F B J,k E Q K,k F B F,k F B G,k F B I,k I T D,k O B A,k L J E,k M R K,k O B K,k B K J,k R D Q,k G A L,k M Q R,k J E M,k F B S,k K S T]), ([P O Q R,P E F I,N D F I,N E L O,P I J R,P K M O,N J Q R,N E L S,P I J M,N F K O,P F G J],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k O E S,k Q B F,k L L F,k M Q S,k M R O,k M S B,k M S Q,k O B M,k F B K,k F B S,k L D K,k L T F,k M M M,k L J E,k L J F,k F D A,k D F K,k F F G,k F T I,k F T J,k M S J,k O D L,k M Q E,k K T E,k F B Q,k K F R,k M Q Q,k F T A]),
  ([N M O Q,N I Q S,N I O Q,N J M R,N D F I,P F G J,N F L O,P E F I,N E L O,N O Q R],[k A A A,k A A B,k A A L,k O E S,k Q B F,k G B D,k G D D,k G B S,k G D I,k M S Q,k K T M,k L R S,k F B R,k F T B,k M Q K,k M S K,k O D O]), ([N I O Q,N M O R,P F G J,N E L Q,P E F I,P I J R,P K M O,N D F I,N F L O,N E L O,N O Q R,N E L S,P I J M],[k A A A,k A A B,k A A R,k O E S,k A L B,k D L G,k M O L,k M Q S,k D L F,k E T E,k F D A,k L J G,k R D T,k D K Q,k O B J,k B J F,k M Q J,k B D I,k F T J,k L F K,k M D B]),
  ([P M O Q,N B E F,N A B D,N D E F,N M O R,N E L Q,P F M O,N I K Q,P I J M,N F L Q,P F G M],[k L F K,k M M S,k M A L,k F S T,k F F M,k K F D,k J Q S,k E B B]), ([P E F K,N E L S,N D E F,N F L Q,N A B D,N E L O,N F L M,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A S,k R D O,k D A J,k D G T,k M M F,k I O J,k A K O,k E A S,k F A E,k E Q K,k D G S,k O B D,k B S F,k E R O,k B L D,k L O T,k M A E,k I L O,k I S J,k D T A,k B F L,k L K A,k B L A,k B L M,k Q J S,k E E D,k E Q D,k E Q F,k O B F,k B K O,k B F K,k I B Q,k I F G,k I D G,k B K L,k G L O,k F B E,k F B F,k F B G,k F B I,k E B O,k A Q Q,k M Q M,k M Q O,k G I F,k E B F,k R D R,k G A M,k R D S,k R E A,k L F D,k F B T,k D K R,k L K R,k L G K,k A R I,k F E D,k R E B,k G A E,k G D D,k K G Q,k Q T I,k E B I,k F G R,k J T I])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N E L S,N F L Q,N D E F,N A B D,N E L O,N F L M,P G I K],[k A A O,k A A Q,k E R G,k R E D,k E R D,k M G G,k B E T,k B F A]), ([N E F K,P J M O,N F L O,N D E F,P G I K],[k A A D,k A A L,k A A O,k A A Q,k E R B,k K D K,k D M D,k J D I,k F E F,k L Q L,k L S A,k B D B,k E Q K]),
  ([P I J M,P Q R T,N I K Q,P E L S,P B E L,N D F I,N E F G,P I M O,P F I K,N D E F,N F L O,P J M O],[k A A A,k A A B,k A A L,k A A Q,k A A R,k E Q D,k L S A,k D G T,k D M D,k M Q S,k L R S,k E Q K,k D G S,k D R B,k I F G,k E B O,k G J D,k O B T,k O D B,k F T B,k M O G]), ([N O Q R,P K M R,N F L Q,N D E F,P E L S,N A B D,P G I K,P B E L,N F L O,N M O Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k G A E,k G B D,k G D D,k G E B,k D A J,k D G T,k M Q S,k E A S,k F A E,k R E F,k O J E,k D G S,k B L D,k L R R,k M A E,k I O J,k E E D,k B L A,k I B Q,k R E G,k E I G,k F B E,k F E F,k J I R,k I M K,k I E D,k K E O,k E Q M,k E B D,k G M D,k K I T,k O B T,k O D B,k F S D,k M B M,k M B S,k K B M,k G K Q]),
  ([N I J M,N F K O,N K O Q,P F G M,N D E F,N J K Q,N D F I],[k A A A,k A A B,k A A D,k A A G,k A A R,k F B E,k F Q O,k M Q S,k I M K,k D M F,k E Q M,k O B L,k R D G]), ([P F I J,N F K O,P G I K,N M O R,N K O Q,P E L S,N F L O,P I J M],[k A A A,k A A B,k A A D,k A A Q,k L T G,k Q K B,k L R Q,k D G T,k I M K,k J A K,k F E I,k G D E,k D G S,k E E E,k O D A,k K E O,k G M D]),
  ([N F K O,P K Q R,P E L S,P B E L,N D F I,N D E F,P G I K,N M O R,N K O Q,N F L O,N J K Q],[k A A A,k A A B,k A A D,k A A G,k A A R,k A A S,k F D R,k D G T,k M Q S,k F A E,k A R A,k D G S,k I L O,k E Q D,k E Q F,k L T F,k R E J,k R E K,k E Q K,k F B G,k I F G,k M R K,k E B O,k F T I,k G J D,k O D B]), ([N M O Q,N A B D,P E F L,N D E F,P G I K,P E L S,P B E L,N F L Q,N J K M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k A I L,k G B J,k D A J,k D G T,k J D I,k M Q S,k E A S,k F A E,k D R B,k D G S,k O B K,k B L D,k I L O,k I S K,k B L A,k E Q D,k D Q F,k I B Q,k M A I,k I J J,k R E I,k D R R,k O B M,k F G D,k R E L,k I O J,k K D M,k R E F,k E B F,k G D E,k Q A J,k O D A]),
  ([P F K O,N L S T,N F L M,N A B D,N D E F,P M O Q,N F L Q,P G I K],[k A A A,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k E R E,k D A J,k I K O,k I O J,k J D I,k M G G,k A K O,k F A E,k A L J,k E R B,k K D K,k K D L,k K D M,k B O M,k E R O,k K O D,k L O T,k M B D,k E F G,k F E G,k F E I,k F E K,k E B F,k B O O,k B F L,k E Q D,k Q J S,k D J E,k E T O,k M R J,k M R K,k B D B,k F E Q,k F F F,k F F G,k E Q K,k M A F,k L R J,k M A J,k L T J,k M I A,k J E M,k D T I,k G D J,k G B F,k Q I Q,k Q G K]), ([N D G I,P K M Q,P E F K,P B E L,N F L Q,P F I J,N K M O],[k A A D,k A A G,k F E G,k F E J,k L R G,k M B R,k L F I,k I I A]),
  ([P Q R T,P L M Q,P F I O,N J K Q,N K M O,P F I J,P E F K,P G I K,P B E L,N F L Q,N I K M,N L S T,P B D F],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k B T F,k O D T,k D G T,k D L S,k I M K,k J A K,k F A E,k Q R D,k G A Q,k D G S,k O B F,k O D A,k O D B,k M A E,k E E E,k R E Q,k K E O,k G M B,k L F I,k F D Q,k L R E,k F S F,k M B O,k M Q D,k I D K]), ([N Q R T,N O Q R,P G I K,P F I O,P E F K,N F L Q,P F I J,N I K M,N F K O,N J K Q,N J M Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A S,k G A I,k G B I,k G D J,k Q J T,k G B T,k G D F,k D G T,k J A K,k E A S,k M A Q,k I O K,k D G S,k O B L,k F E G,k L T B,k I E D,k I D I,k E B E,k K K M]),
  ([P Q R T,P F I J,N F L M,P B E L,N F L Q,N L S T],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k Q R D,k R B D,k R D B,k L Q B,k M A M,k I M K,k J A J,k J A K,k F A E,k E R E,k E A S,k E Q M,k E Q O,k D Q F,k O D A,k O D B,k L O T,k B L J,k I G T,k D M O,k R E E,k D M M,k R E M,k F R A,k M A L,k R E O,k L T L,k G A F,k E R D,k O B K,k R E R]), ([P F I J,N L S T,N F L Q,P B E L,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k A A S,k Q R D,k R B D,k R D B,k R E T,k L Q B,k M A M,k D G T,k I M K,k J A J,k J A K,k F A E,k E R E,k G B T,k M S D,k E Q M,k E Q O,k D Q F,k O D A,k L O T,k D O B,k B L J,k I G T,k F R D,k R E E,k D I I,k R E M,k M A L,k R E O,k G A F,k E R D,k O A A,k I O K,k F Q M,k M A B,k R E S,k J E M,k O A D,k L R K,k F Q R]),
  ([N L S T,N F L Q,N F L M,P B E L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k Q R D,k R B D,k R D B,k R F A,k D G T,k M Q S,k F A E,k E R E,k E A S,k E Q K,k D G S,k O D A,k B L D,k L O T,k I L O,k I S J,k G B B,k B L A,k Q J S,k E Q D,k E Q F,k O B F,k I G T,k B D B,k I B Q,k I F G,k R E E,k F B F,k E B O,k R E M,k M R J,k G J A,k M A L,k F T F,k G A F,k L R J,k M A J,k O B K,k D S M,k J E M,k L R F,k G D J,k L F I,k O D T,k G A Q]), ([N K M O,P B E F,P E F K,P L M O,P F I J,P I J O,N I K M],[k A A O,k L R G,k G A M,k J S T,k I K E])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N F L Q,N F L M,P B E L],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k O E S,k Q B F,k Q R D,k R B D,k R D B,k R F B,k D G T,k F A E,k M S Q,k A K O,k E R E,k D A I,k E A S,k D T L,k D G S,k B L D,k L O T,k E R O,k D D M,k D Q Q,k I L O,k I S J,k L O I,k B L A,k I T Q,k Q J S,k K O R,k D D L,k D Q F,k E E D,k E Q F,k O B F,k I G T,k R E E,k G J D,k G M D,k R E M,k E B O,k K E O,k I F G,k I F R,k F E G,k F E I,k F E J,k E Q K,k M G G,k L R K,k M A Q,k M B R,k E R D,k L T G,k I I A,k R F D,k D G A,k D Q S,k R D J]), ([P F I J,P E F L,P B E L,P F L Q],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k B E R,k I M K,k J A I,k F A E,k B E Q,k O B F,k B B B,k G J A,k I F Q,k E B O]),
  ([P G I K,N B E F,P E L Q,P B E L],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k D G T,k F A E,k D G S,k I L O,k I S J,k E B O,k O B F,k G J A]), ([P L Q S,N B E F,N J O R,P F L Q,N F I J,N M O R,N L Q R,P B E L,P E L Q,P B F L],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k A A S,k D T B,k G J A,k R F G,k D G T,k D R D,k D K G,k J D R,k A B B,k E B R,k M R E,k F G G,k M O J,k D Q F,k E A S,k F G O,k I G T,k I D R,k A R B,k A R K,k F B E,k F B J,k M O I,k Q M R,k F D J,k G D E,k K T O]),
  ([P E F G,P K L Q,P B E L,N M O R,P F G K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k I M A,k D G T,k I Q S,k G D M,k M M F,k D R D,k M Q S,k M R O,k A K Q,k D D L,k D G S,k M M I,k F T M,k D R E,k F T O,k M L A,k E R R,k F A G,k D E L,k D T A,k D M E,k F B A,k B B D,k F S T,k K S D,k K S O,k I O E,k G Q I,k I G E,k I A S,k E M R,k F D D,k E G R,k E D D,k J M F,k J G G,k J M D,k G J B,k G J D,k E D G,k E A S,k L L F,k L G J,k J G F,k K I G,k G A G,k E K F,k M R G]), ([P A B D,P M R S,P K L Q,N E L O,P J M O,P E L Q,N M O R,P D G J,N I K M,N D E F,N G I K],[k A A A,k A A B,k A A E,k A A K,k A A R,k O G D,k I Q S,k F R E,k G F A,k G E Q,k K I L,k E S L,k E S R,k M R G,k G Q I,k E K F,k J G F]),
  ([N B E F,N J O R,P E L Q,P B E L,N D E F,P F L Q,N F I J,N L Q R,P B F L,P K M O],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k R F G,k E K L,k M M G,k D M L,k M Q S,k M R O,k F R E,k D L T,k O B K,k D J F,k M J K,k D Q F,k D Q I,k R F I,k F A M,k I G T,k F R L,k O B F,k D I S,k I M L,k I Q S,k R F J,k F B J,k E B O,k E K J,k E K K,k I T A,k L O M,k L Q J,k F E T,k F S T,k D G L,k L Q K,k G A G,k E K Q,k R F K,k I O E,k E A S,k F D D,k I B T,k J M D,k M D R,k A B O,k G I F,k E K T,k G K G,k K S F,k J S D,k F E D]), ([P B E F,P E F K,P B E L,N M O R,N D E F,P E F L,P F L Q],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A Q,k A A R,k A A S,k A I L,k I F Q,k D G T,k D R D,k M Q S,k M R O,k O B F,k D G S,k D R E,k I F K,k I J R,k D M E,k B R G,k F D O,k M E D,k A K E,k A Q J,k E R M,k A I J,k R F J,k K A T,k I G L,k E E D,k G K G,k E T F,k J G B]),
  ([N E F G,P J O R,N M O R,P E L Q,N I K M,N D E F,P B E L,N F I J,N B E F],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A Q,k A A R,k A A S,k O E S,k D O I,k E Q F,k A I Q,k E B O,k R F G,k M M F,k M R J,k D O J,k G J A,k O B D,k L Q D,k D I M,k M J I,k O B F,k G I T,k D G L,k F F M,k I J R,k I Q S,k M M T,k G A G,k A T A,k E L I,k R F K,k G I G,k E A S,k B D E,k J R T,k M D R,k F E D,k E K T,k K S A]), ([N B E F,P K M O,P B E L,P E L Q,N D E F,N F I J,P F L Q,N L Q R,P B F L],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k A A S,k R F G,k R F L,k M Q S,k M R O,k M R J,k O B K,k D J F,k M J K,k F B F,k R F O,k F A M,k R F J,k O B F,k G J A,k M D Q,k A B B,k A R E,k E A S,k I D R]),
  ([P K M O,N D E F,P B E L,P E F L,P F L Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k A I L,k B E R,k R F F,k D G T,k I O T,k M Q S,k M R O,k B E Q,k E Q K,k D G S,k O B K,k R F Q,k I F G,k R F M,k L Q L,k E R B]), ([N F L M,P B E L],[k A A A,k A A B,k A A O,k A A Q,k A A R,k Q R D,k R F E,k D G T,k D S B,k M Q S,k M R O,k E R E,k D G S,k D S A,k B E R,k R F F,k R F R,k D Q O,k B E Q,k E Q K,k Q F I,k D Q F,k E F D,k F B K,k I G T,k I F G,k I M L,k R F G,k O B F,k F R F,k G M M,k K R B,k F D T,k B K G]),
  ([N B E F,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k A I K,k A I Q,k R F S,k D G T,k D S B,k O B A,k M Q S,k M R O,k F A E,k B E L,k B S D,k G T D,k D G S,k D S A,k D J S,k G J S,k I J I,k M D O,k B E J,k D Q O,k B Q B,k B L F,k G I R,k I B F,k D Q F,k A B B,k E B O,k E B Q,k E B S,k K E R,k I G T,k E A S,k I L O,k I M G,k I M K,k E B F,k B K G,k K T I,k K T M,k K T Q,k F R J,k E D J,k F R Q,k G A A,k D B K,k Q T O,k Q E F,k O B M,k F B F,k F B K,k M R J,k I I M,k I I O,k O B I,k O D E,k I G R,k F T F,k M M Q,k D E A,k G D J,k Q J D]), ([N D E F,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k R F S,k R F T,k D G T,k D S B,k O B A,k M Q S,k M R O,k A K O,k D G S,k D S A,k D J S,k I F O,k M D O,k M E B,k E R O,k D Q O,k M R B,k E R F,k E R I,k K E E,k K E F,k K O I,k B D F,k K O F,k D Q F,k B S E,k F G D,k B A I,k B A K,k E K E,k A L E,k E Q K,k F E M,k B T Q,k G R R,k I J J,k J B S,k F G S,k E S L,k E S M,k E S S,k J A I,k K E A,k I F S,k F G R,k J B A,k J K G,k J Q K,k O B F,k F R Q,k M K J,k M K M,k J G F,k D K G,k J D A,k E S A,k M J R,k K O G,k F F F,k O F Q,k J M E,k J A S,k E B D,k G A E,k K G K]),
  ([N B E I,N E K O,N D E G,N E F L,N O Q T,N A B D,P J M O,P F I J,P D G J],[k A A A,k A A B,k A A G,k F M A,k J A K,k K O I,k O B M,k E L I,k J M E,k J A S,k E B D,k G A E,k O Q L]), ([N J O R,N G J M,N O Q R,N I L Q,N M O R,N A B D,P A B E,N D E G,P J M O,P F I J,P D G J,P B E L,P J O Q,N G J R],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A Q,k A A R,k A A S,k A A T,k R F S,k R F T,k D F F,k B M Q,k D G T,k J A J,k E R O,k F Q S,k G D M,k D M D,k M R O,k E A S,k B S D,k A B L,k G G Q,k E S J,k D G S,k D Q F,k J A T,k B T B,k I D L,k B S M,k G J R,k Q O E,k G R R,k K F A,k J Q R,k M J E,k E B F,k G I B,k J Q G,k L I K,k R G B,k A B O,k J J Q,k J J T,k L B T,k O G B,k F F O,k G A E,k K A S,k K J O,k E B D])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P J M O,P A B E,N A B D,N I L Q,N M O R,P F I J,P B E L,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k A A T,k R F S,k R F T,k B M Q,k G R F,k J A J,k J A K,k G D M,k D M B,k D S B,k M R O,k E A S,k A B L,k G G Q,k B L B,k D Q F,k B T B,k D S A,k F J T,k F R J,k M J J,k I D L,k G J R,k K O I,k I T Q,k G R R,k J A R,k J F R,k J F S,k O L I,k O B M,k K F A,k J Q R,k A I T,k D E A,k D E I,k F E T,k F T D,k R G D,k J B A,k E L J,k J J Q,k B F M,k O G B,k M K Q,k G A E,k E L G,k K J K,k L B T,k E B D,k F F O,k K A Q]), ([P A B E,N A B D,P L Q S,N G I K,N M O R,P F I J,P B E L],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k O E S,k R F S,k R F T,k J A K,k L O F,k L O K,k G D M,k D R D,k D K G,k M R O,k E A S,k A B L,k B T B,k D R E,k R G E,k F E M,k F J T,k F R J,k M J L,k I D L,k G J R,k B S E,k M J K,k D O J,k F S T,k G D E,k O B M,k G D I,k D D O,k D E J,k M J E,k G D D,k K E T,k D D L,k G I B,k E B B,k J Q E,k O O E,k M K O]),
  ([N D G J,P D G K,N B F L,N A B D],[k A A B,k A S Q,k E B B,k K E K,k J Q F,k D D L]), ([N A B D,N M O R,P L Q S,N G I K,P F I J,P B E L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k R F S,k R G A,k R G F,k B M Q,k I I I,k J A I,k J A J,k J A K,k F R E,k G D M,k D R D,k D K G,k M R O,k E A S,k G T D,k D Q F,k B T B,k D R E,k F J T,k F R J,k M J L,k I D L,k K O I,k I J J,k D J F,k J L T,k D Q E,k O B M,k K F A,k E D D,k J Q R,k E S E,k B T O,k E B F,k J Q K,k J Q G,k E S R,k A T R,k J Q A,k A T Q,k B F M,k M K Q,k E S J,k L B T,k F F O,k A T F,k R G G,k K G D,k O G E,k G A E,k K J O,k K S G,k E B D,k E E G,k E S I,k Q O J]),
  ([N M O R,N G I K,P L Q S,P B E L,P F I J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k R F S,k R G A,k R G I,k B M Q,k G R F,k J A J,k J A K,k F R E,k G D M,k A F K,k D R D,k M R O,k G T D,k A B B,k G E I,k B L B,k J F O,k D Q F,k B T B,k D R E,k F J T,k F R J,k K O I,k A B A,k G J A,k L I K,k I T Q,k E S S,k E T A,k G R R,k O B M,k E S M,k B I M,k J J M,k J K G,k J B A,k J J R,k J G F,k J T Q,k A G R,k E K G,k B A D,k K K F,k J J O,k F T D,k A G S,k D E A,k E K I,k O L I,k K K G,k G D D]), ([P A B D,N G I K,P I K M,N E F Q,N L M O,P B E L,N A F I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k R F S,k R G A,k A B B,k J F O,k O B A,k M Q S,k M R O,k G E F,k G E I,k D J S,k G I R,k E S S,k F R J,k K O I,k E T R,k L E E,k L I F,k O B M,k E S M,k J J M,k O B I,k G R Q,k G R O,k L D S,k M M Q,k F R L,k G D J,k O D F]),
  ([N B F L,N K M R,N E F L,P I K M,N E F Q,P F L M,N O Q R,N D F L,N A B D,P G I L,P D G I,P E I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k J Q E,k K O I,k J Q A,k O B A,k M R O,k E B B,k E S M,k D J S,k E S S,k K E T,k M R J,k L E E,k D E D,k O B I,k F T D,k F T F,k M M Q,k J D B,k J D D,k D R J,k O D I,k F S O,k M R A]), ([P D G J,N O Q R,N D E G,N B F I,N E I J,P F L M,P B F L,N I L Q,N K M O,N D F L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D G T,k K E T,k O B A,k M R O,k D G S,k D E D,k F S J,k D J S,k G J S,k I J I,k F T D,k M O A,k M Q T,k A D D,k O B I,k E E A,k I J F,k M M O,k M M Q,k F S O,k E S M,k I K D,k O D F,k I A J,k J F E,k G A I,k E E I,k L B M]),
  ([N G I K,P F I J,P L Q S,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R F S,k R F T,k R G A,k R G J,k B M Q,k G R F,k I I I,k J A K,k B K R,k O B A,k D K G,k M R O,k A F A,k G T D,k E A A,k J D A,k M R T,k O B K,k B T J,k D J S,k F E M,k F J T,k F R J,k I D M,k K O I,k D T T,k Q T O,k B T I,k D A A,k F G F,k F L E,k F R Q,k J L T,k O B M,k J B I,k G T J,k G T L,k A S L,k R G K,k R G L,k A K I,k G J S,k I J I,k R G M,k J F F,k E B B,k F F A,k E F J,k I E L,k K O G,k Q I D,k E E F,k I T F,k I T G,k J F E,k O B I,k E S S,k I J F,k G A B,k M K D,k I J M,k G D J,k L B A,k O D F,k F R L]), ([P I K M,N D I K,N O Q R,N E L M,P E I K,P I J O,P F G L,P G I K,N E G L],[k A A A,k A A D,k A A E,k A A O,k A A Q,k A A R,k A A S,k A M S,k K Q G,k B I B,k O B A,k M R J,k F A E,k A O F,k J A A,k I S M,k I S Q,k E T M,k O B I,k I T T,k L D S,k L D T,k F G E,k G D J,k O D F]),
  ([N J O Q,N E G L,P F G L,P L Q S,P E M O,P F K M,P K M O,N O Q R,N A B D,P F L Q,P I J M],[k A A B,k A A D,k A A O,k A A Q,k A A R,k A A S,k M T L,k D K G,k M R O,k F A E,k D Q F,k Q Q T,k D J F,k J A B,k B O J,k B G R,k K R S,k B L J,k B G T,k G D D,k J A F,k L B I,k G D K,k J A E]), ([P E I K,P F I J,P L Q S,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A S,k R F S,k R F T,k R G A,k R G O,k B I B,k B M Q,k D G T,k G R F,k I I I,k I K K,k I M K,k J A K,k L O B,k L O K,k B K R,k O B A,k F A E,k B S D,k A F A,k G T D,k D A I,k I A R,k D G S,k G S T,k A E M,k A J S,k B K T,k I D M,k K O I,k D D M,k I A J,k K O F,k I T Q,k K E T,k K F A,k D D L,k E E J,k E S L,k E S M,k E R O,k J B A,k G L L,k J E S,k J F A,k E T M,k F F F,k F K K,k G J S,k E B F,k O B M,k J O T,k J Q K,k J Q G,k E D D,k G I R,k R G Q,k A T O,k F G A,k Q Q K,k A O D,k J B R,k F A A,k R G R,k I T K,k L B E,k L B G,k I T R,k J A E,k Q Q Q,k G E D,k G D E,k J A S]),
  ([N B F L,P J O Q,N J O R,N I L Q,P D E I,P G I K],[k A A A,k A A B,k A A D,k A A K,k D G T,k J Q A,k D G S,k L D A,k J Q O,k E T M,k J M K]), ([P J O Q,N A B D,N E I J,N O Q R,P F G J,N K L Q,P F L M,P D E I,P G I K,P I J O,P G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k M M J,k D A J,k B K S,k M M F,k I T L,k O B A,k O B F,k I A J,k I T B,k D J S,k D K G,k D Q F,k M M Q,k R G T,k I J F,k I J J,k O B I,k B T B,k I S M,k D O T,k F K T]),
  ([P B F L,N J K Q,P L Q S,P G I K,N E I K,P Q R T,N E I J,N A B D,N O Q R,P F L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k B F K,k A K I,k F K S,k D T D,k M M F,k J D I,k O B A,k F A E,k B F L,k J D G,k B I R,k G J S,k I J I,k G R B,k I I E,k E R O,k D Q F,k B J A,k A B S,k J E S,k I J J,k E D Q,k E E Q,k B T B,k I B F,k D O T,k F K T,k I J O,k I J Q,k O B I,k O D F,k I J F,k F L D,k F M D,k M B E,k I J M]), ([P F I J,N K L Q,P B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k R F S,k R F T,k R G A,k D G T,k G R F,k J A J,k J A K,k L O B,k B K R,k D S B,k O B A,k O B F,k M R O,k F A E,k B S D,k A F A,k G T D,k D G S,k D Q F,k D S A,k D J S,k R G O,k R G S,k I D M,k K O I,k I G T,k D A I,k I S S,k K O F,k E L M,k E S S,k F L B,k K E T,k L G G,k E R O,k F J O,k F J Q,k A F G,k J F O,k O B M,k J B A,k F F F,k R I A,k D M J,k E I M,k F L R,k G D J,k A E T,k B J O,k B J T,k R I B,k B J J,k J I D,k J O T,k J Q A,k J Q G,k J Q D,k F L E,k F L F,k K Q L,k K M I,k J D A,k B T F,k Q I B,k B A R,k R G R,k A O O,k F A A])
]
private def rs35 : List (List Lit × List Cid) := [
  ([P G I K,P F L Q,P F G L,P E J O,P I J M,P L Q S,P F G K,P I J O,P K M O,P F K M,N O Q R,N D I J,N B F L,N A F L,N E F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A E O,k D A J,k D G T,k K O I,k J B R,k I T Q,k D K G,k D D M,k D G S,k D G A,k D D L,k J Q O,k K O F,k E D Q,k E G L,k E R O,k J J S,k J K F,k J F A,k J O T,k J R R,k E B F,k F A A,k R G R,k L B E,k L B G,k M R I,k I T R,k J A E,k Q Q Q,k G E D,k G D E,k M O B]), ([P G J K,N A B D,P D G I,N I L Q,P J O Q,N B F L,N J O R,N D F L,N E F L],[k A A B,k J Q Q,k K E T,k E O M,k E B B,k M J R,k J Q E]),
  ([N A B D,N E K O,N D E G,N E F L,N O Q R,P D E F,N F I J,N I L Q,P F M O,N B E I,N M O R,N G K R,P D G I,P J O Q,N B F L,N J O R,N D F L],[k A A A,k A A B,k A A K,k A A L,k R I F,k K O I,k J L S,k F F A,k O F Q,k A I F,k J M E,k Q L A,k O Q J,k E B D,k G A E,k K I D]), ([P J O Q,N D E G,N A F L,N O Q R,N F I J,P F M O,N M O R,P D G I,N B F L,P B E L,P L Q S,P E G I,P E J O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k A I L,k R F S,k R G A,k D G T,k G D M,k A F K,k D R D,k D S B,k D K G,k M R O,k K O I,k B S D,k D G S,k L Q F,k A G I,k D R E,k D S A,k L D A,k L Q M,k B S K,k K O F,k M R J,k D J F,k J Q A,k M J K,k E E J,k E S R,k E S B,k Q O E,k J K G,k J Q K,k M J E,k E D D,k G L K,k G J A,k L I B,k L I K,k R I G,k J G F,k J J M,k E K G,k K K F]),
  ([P A B D,N E L Q,N M O R,P M O Q,N E I M,N A E I,N A F L],[k A A K,k J K Q,k J J M,k E K I,k K K G]), ([N O Q R,P K M O,N F I J,P B E L,P L Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k R F S,k R F T,k R G A,k D G T,k D T D,k M M F,k M M G,k D R B,k O B A,k D K G,k M Q S,k M R O,k F A E,k B S D,k A F A,k G T D,k D G S,k J D R,k D O T,k D L Q,k B T J,k D J S,k M D O,k O B K,k D J F,k B S M,k L Q E,k L Q L,k M D K,k I D M,k D Q F,k B T B,k D A A,k B Q B,k B D F,k B L F,k M D F,k I J B,k M R J,k B K T,k K F A,k B T M,k G R R,k I J J,k G T L,k B M R,k J A B,k A K B,k I T Q,k J M I,k O J Q,k D G A,k E T I,k R I E,k B J J,k F E L,k F J S,k Q T O,k J L T,k E S B,k R I I,k F T D,k D E A,k D E M,k K E T,k K O G,k D D L,k E E F,k J Q J,k O L I,k Q O E,k E D B,k G D D,k M J E,k G J A,k J J R,k L E F,k L E J,k G I B,k A J J,k E M A,k L D B,k J J Q,k E L L,k J K G,k R I J,k E B B,k O O E,k Q O F]),
  ([P K M O,N F I J,P B E L,P L Q S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k R F S,k R F T,k R I K,k D G T,k D T D,k M M F,k O B A,k M Q S,k M R O,k A F A,k D G S,k J D R,k D O T,k O B M,k I D M,k D Q F,k B T B,k F G D,k K F A,k I G T,k G R R,k I J J,k J D E,k J Q G,k E T S,k E B F,k J J M]), ([P G I K,P A B D,N E F L],[k A A A,k A A B,k A A D,k A A K,k A A S,k D G T,k F A E,k D G S,k G R B,k K O F,k J F A,k E R O]),
  ([P A B D,N E F Q,N K M O,N F I J,P B E L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k Q F J,k R F S,k R G A,k D G T,k A B B,k O B A,k O B G,k M Q S,k M R O,k G E E,k G E F,k J E R,k D G S,k D J S,k G I R,k D T T,k F B K,k R I M,k G J I,k F R F,k F R J,k O J Q,k J B I,k O B M,k D R D,k J D A,k E T R,k F L E,k R G K,k J J M,k G E M,k G R J,k G R K,k G R Q,k E S S,k O B I,k G R O,k L D S,k L D T,k F R L,k G D J,k O D F]), ([N B F L,P I J O,P B E L,N A B D,N E F Q,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k A I L,k R F S,k Q F J,k D G T,k A F K,k O B A,k O B G,k M Q S,k M R O,k F A E,k K O I,k F B L,k D G S,k A G I,k D J S,k D T T,k F B K,k B L F,k K F A,k E B F,k J Q G,k F G A,k F G D,k J B I,k O B M,k D R D,k J D A,k F L E,k F R Q,k J Q A,k R G L,k E S S,k F E M,k J Q K,k K O F,k E D D,k E R O,k G I R,k J O T,k R G Q]),
  ([P G I K,P B F L,N A B D,N O Q R,P F L M,N K L Q,P I J O,N E F L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k D A J,k D G T,k K O I,k O B A,k O B F,k M R J,k F A E,k K O G,k D G S,k G J S,k F K I,k I I E,k K O F,k E D F,k E R O,k J E S,k E E J,k I A J,k R I A,k D M J,k G D J,k R I B]), ([N K L Q,P B E L],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k R F S,k R F T,k R G A,k R I D,k O B A,k O B F,k M Q S,k M R O,k A F A,k G T D,k B T J,k D J S,k M D O,k R I L,k M E B,k I D M,k D A A,k B D F,k O B G,k A R Q,k G T L,k F I G,k F I J,k D T T,k R I O,k R I Q,k G J S,k I J G,k I J I,k E D J,k A K B,k I J B,k F D R,k O A R,k R I R,k F R F,k I I M,k I I O,k O B I,k I J F,k G A T,k M M O,k M M Q,k E A G,k G D J,k G D A,k O D F,k I I Q,k F R L]),
  ([P B E L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k R F S,k R G A,k R I S,k D G T,k D S B,k O B A,k M Q S,k M R O,k F A E,k B S D,k G T D,k D L S,k I L I,k J A I,k M M T,k M O E,k O R D,k D G S,k D S A,k D J S,k D M J,k B R A,k G S Q,k I S J,k D Q O,k G T K,k F I G,k F I J,k F E M,k D Q F,k M R J,k I I J,k J M I,k O Q J,k E T G,k L E G,k G E G,k G T L,k G T M,k E B F,k M G Q,k M G R,k M J B,k I E O,k B E D,k B S M,k B T B,k F G A,k F R Q,k M G O,k I E F,k O D E,k E B B,k F T F,k K I B]), ([N K M O,N J O R,P F L M,N A B D,N E F L,N G I K],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k A A S,k R I T,k Q F J,k F R F,k F R E,k O B A,k O B G,k M Q S,k M R O,k E A S,k A I M,k Q E T,k D J S,k D T T,k F B K,k F E M,k F R J,k I D M,k K E R,k M R M,k O B M,k E B F,k D R D,k J O J,k J D A,k E F S,k F G F,k F L E,k F R Q,k J I B,k J M S,k J O G,k R G L,k E B B,k G G T,k G I A,k K J M,k M G O,k M J B,k F T F,k O D E]),
  ([P E F Q,P F L O,N E F L,P E G I,N A B D,N J K M,P F Q S,N M O R,N E F I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k D G T,k K O I,k M M F,k G T L,k M R O,k D G S,k B S F,k A L E,k E Q K,k K E F,k K E E,k E S L,k E S S,k B A F,k F G L,k F G Q,k J B S,k J A S,k O K S,k G A E,k E B D,k K J O]), ([N B D G,P F L Q,N E F I,N E I J,N B F I,P E M O,N E F Q,N M O R,N J O R,N I K M,N G I K,N D F L,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O E S,k R I T,k D B I,k E B B,k E B D,k K F A,k M Q S,k M R O,k Q E T,k D B G,k K E T,k E B F,k F R J,k D D O,k D E D,k O K Q,k O B M,k F S T,k F T F,k D G L,k G A E,k G A G,k L E I,k Q M L,k E M I,k J M I,k M R G,k E T K])
]
private def rs36 : List (List Lit × List Cid) := [
  ([N F I J,P B D G,N G I K,P F L Q,N B F I,N M O R,N E F L,P F I K,N G K M,N E F Q,N A B D,P F S T,N E F I],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k R I T,k J M J,k O J Q,k J B J,k A I M,k F F A,k B J Q,k F J T,k R G G,k K O G,k L E G,k J L T,k A T E,k O B F,k E E F,k F F M,k D K G,k Q O D]), ([P M O Q,N M O R,P B D G,N G I L,N I L Q,P L M O,N E F Q],[k R I T,k M J S,k L E K,k F F M,k J R D]),
  ([N J O R,P F L M,N G I K,N A B D,N E F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k Q B F,k R I T,k R J A,k K O I,k B S D,k F R E,k M M F,k O B A,k M R O,k E A S,k M S Q,k A I M,k Q E T,k D M E,k B S M,k J B R,k L Q T,k D O T,k D J F,k F E M,k F J T,k F R J,k F R K,k L Q L,k M J K,k I D M,k K E R,k M G Q,k A K D,k B D F,k J O E,k B T B,k M J L,k F R G,k B T A,k J B S,k D Q G,k E B F,k J L T,k R J B,k B S O,k B T R,k J O J,k E S E,k B T D,k K J S,k A I S,k A O R,k F A A,k R J D,k J O G,k F R S,k D A F,k R J E,k J A I,k O B F,k D K G,k R J F,k G A E,k G D D,k O K S,k Q M K,k E S R,k E E G,k E L F,k A L A,k Q O J]), ([P F L M,N G I K,N A B D,N E F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k R I T,k R J G,k K O I,k O B A,k M Q S,k M R O,k A I M,k J O R,k Q E T,k M R J,k D J S,k M D O,k D B L,k F J T,k F R J,k A K J,k B I K,k E L J,k E S M,k A K D,k D A O,k D B R,k O B M,k A K K,k B J A,k A J B,k A J D,k E M J,k J L T,k A J O,k E D E,k E O R,k E O S,k J S E,k L I A,k G R F,k J A I,k E R T,k E S F,k J D A,k B T F,k E M B,k J F R,k O B F,k K O G,k B F M,k F A A,k D K G,k M K Q,k Q M I,k E L G,k G A E,k L B T,k K I K,k F F O,k E B D,k J T R]),
  ([P F I J,P E G I,N A B D,N E F L,N F L M],[k A A A,k A A B,k A A K,k A A O,k A A R,k R I T,k B E M,k E R E,k B M Q,k L Q B,k D G T,k I I I,k A I M,k B E K,k D G S,k J L T,k J R J,k K O F,k Q O M,k A O S,k M R T,k E B L,k Q T O,k Q J R]), ([P D E G,P F G J,N J O R,N B F J,P E G I],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k R I T,k D G T,k J L T,k J M L,k M R O,k D G S,k F K I,k J O L,k L Q I]),
  ([N M O Q,N G I K,N E F L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J I,k G D L,k M Q S,k M R O,k A I M,k J O R,k Q E T,k B E M,k E R E,k E O G,k F J T,k F R J,k M J L,k E D M,k B E K,k J M M,k J R O,k R J J,k D Q T,k O B M,k F A Q,k E E O,k F I R,k F R T,k D R A,k D T S,k G A E,k G D D,k A J T,k G J M,k D J D,k D M E,k M J J,k Q K L,k E M E,k M R J,k R J K,k Q O M,k F I I,k O G O,k Q L G,k O B F]), ([N G I K,N E F L,N A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J I,k R J L,k D G T,k F R E,k O B A,k M Q S,k M R O,k E A S,k A I M,k J O R,k Q E T,k E R E,k M R D,k F J T,k J R K,k K E R,k J M M,k A S A,k E B F,k F I S,k E B L,k J O J,k B R G,k Q J R,k A K F,k F G A,k Q J S,k Q L T,k O B K,k A K B,k Q O M,k J L T]),
  ([N M O R,N E F L,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J M,k D G T,k K O I,k G D M,k D R D,k M Q S,k F A E,k A I M,k Q E T,k D A I,k D G S,k D R E,k B L D,k I S O,k K E R,k K E Q,k I L O,k I S J,k I S K,k J O O,k K E O,k K O F,k L O A,k L O I,k B L A,k I T Q,k R G G,k O B F,k D Q F,k E O D,k E O E,k J M K,k A Q D,k B A T,k E R O,k B D S,k F F J,k M R J,k Q Q K,k O B M,k E T M,k Q R A,k B S B,k B T B,k R I E,k G R R]), ([N E F L,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J M,k R J O,k D G T,k M M F,k O B A,k M Q S,k M R O,k F A E,k A I M,k Q E T,k D A I,k M R T,k D G S,k D J S,k O B K,k B L D,k K E R,k K E Q,k J O O,k K O F,k L O A,k I T Q,k E B F,k R G G,k E O E,k E O J,k E L A,k E R O,k D F Q,k J O J,k F F J,k B L K,k A I R,k A I S,k K J G,k F G A,k O B M,k B G Q,k I S M,k I S Q,k L O T,k E D E,k O B I,k J D A,k E L S,k E O O,k E O R,k L G Q,k I T T,k J A A,k A J B,k D G G,k G A S,k M M Q,k E L M,k G I E,k J A G,k G D J,k L B J,k O D F,k F G E]),
  ([P G I K,P F L M,N A B D,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J Q,k D A J,k D G T,k B S D,k E A A,k J D A,k O B A,k F A E,k Q E T,k G T D,k D G S,k J B R,k D T T,k F T K,k D J S,k B L D,k K E Q,k K E R,k A K O,k D B B,k J O O,k I O Q,k I T Q,k E B B,k E B F,k E R O,k E O E,k J O I,k J O J,k F F J,k F G A,k O A R,k I Q G,k I Q I,k O B I,k I O O,k Q J B,k M M Q,k G D J]), ([P F L M,P M O R,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J Q,k R J R,k B S D,k J D A,k O B A,k M Q S,k M R O,k E A S,k Q E T,k G T D,k F R E,k J B R,k D J S,k I O R,k F E M,k F R J,k K E R,k Q E F,k F R Q,k O B M,k E B F,k A L A,k F B K,k J O G,k J O J,k E S S,k O O L,k E B B,k E B E,k O B F,k K E Q,k D K G,k F S J,k M O A,k M Q T,k O B I,k I O O,k M M O,k F S O,k I R S,k O D F,k K L D,k G A I]),
  ([P D G J,N K M R,N D E F,N F L M,N K M O,N D I K],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k R I T,k E R E,k Q F I,k F G A,k F F T,k O B A,k M Q S,k M R O,k Q E T,k A I O,k D J S,k F B K,k F G D,k K J M,k K E Q,k J O L,k O O L,k O B M,k F S J,k O B F,k F T D,k L Q B,k D K G,k E K L,k E M J,k M O A,k K R B,k M M Q,k M R J,k O B I,k F T F,k O F R]), ([P M O R,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J Q,k R J S,k D G T,k E A A,k O B A,k M Q S,k M R O,k E A S,k F A E,k Q E T,k A I O,k J O D,k D G S,k D T T,k D J S,k O B K,k K E R,k Q E F,k E B F,k A L A,k F B K,k J O J,k E S S,k F G A,k I R Q,k L O T,k R J T,k F E M,k E B B,k J L Q,k J O G,k K R B,k F R Q,k I S F]),
  ([N G I L,N B F K,N A B D,N F K O,N I L Q,P G J O,P G M O],[k A A A,k A A B,k A A E,k A A G,k A A R,k A A S,k R I T,k E O A,k M J R,k M J S,k E M T,k M Q S,k E A S,k O B M,k J O F,k F G R,k G D D,k K A F,k K J B,k E B I]), ([N J O Q,P G M O,P L Q S,P F G M,P E L M,N A B D,N B F K,N F K O],[k A A A,k A A B,k A A E,k A A G,k A A R,k A A S,k R I T,k B M K,k R J Q,k E O A,k E M T,k M Q S,k E A S,k B M J,k B E G,k O B M,k J O F,k F G R,k K A F,k E B I,k K J B,k G D D,k I Q B,k M A L,k G D K,k I Q A])
]
private def rs37 : List (List Lit × List Cid) := [
  ([P E F I,P E L M,P L Q S,N A B D,P B D G,P F K L,N B F I,N D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J Q,k R K A,k A I E,k D G T,k I M K,k D T D,k D L R,k D K G,k M R O,k F A E,k Q E T,k B E G,k D R D,k G D M,k D G S,k E D J,k E M I,k E M J,k J M J,k J D R,k E L M,k E M L,k K E R,k D R E,k B K G,k M R J,k F F B,k D Q F,k B B S,k B K T,k G O J,k I M Q,k E B F,k F F F,k D D L,k G Q S,k I O S,k I O J,k I T Q,k J O J,k J O I,k J J E,k L R T,k E F M,k A T E,k F F M,k R K B,k J J J,k F E L,k I L O,k B B M,k E G B,k R K D,k I T K,k L T T,k M A J,k I O K,k I Q A,k F G E,k G E D,k I M T,k M O B,k O D I,k G D E]), ([N E F I,P L Q S,P E F L,N D I K,N M O R,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k D T D,k D R D,k M R O,k A I O,k J O D,k J D R,k D R E,k E K L,k E K M,k J L Q,k A K O,k D Q F,k D J F,k F E F,k F E M,k E R O,k I O S,k L S A,k R B E,k G D E,k I O T,k I Q A,k D Q I,k O D I,k F G E,k I Q J]),
  ([P F L Q,N D G J,N M O R,N D I K,P B D G,P I J M,P E F K,P L Q S,P A B F,P E F L,P F K L],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k G K B,k G Q A,k I Q A,k R K F,k B S G,k F F T,k I O T,k F F A,k D R D,k I O J,k D K G,k M D Q,k F A E,k I O K,k J O Q,k F R R,k M O I,k M O J,k A K D,k F G E,k J O G,k E O L,k E M K,k F E L,k I M T,k I L O,k O D I,k E G B,k G D E,k L R O]), ([N B G I,P G M O,N A B D,N F L Q,P G J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J Q,k D G T,k E D Q,k E O I,k M Q S,k M R O,k F A E,k Q E T,k A I O,k D G S,k A B J,k E O G,k K E R,k D B A,k B L D,k I L O,k E B F,k J O I,k I T Q,k E K J,k E K K,k J O J,k F F J,k M A J,k M A L,k A T R,k O B M,k F G J,k F G R,k G D D,k M A G,k K J I,k K A K,k E B I]),
  ([P F I K,P B D G,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R J Q,k R K A,k B M O,k D G T,k J B J,k M Q S,k A F R,k Q E T,k J O D,k D R D,k B R I,k D G S,k K E R,k O O L,k D R E,k B R G,k I B Q,k J O L,k E B F,k O B F,k D J F,k J O F,k A L A,k J O J,k D K G,k E S R,k A T R,k F G D,k R K F,k A T Q,k O B M,k B B S,k I M K,k R K E,k I O J,k E D J,k E M I,k E M J,k J M J,k J R D,k M R J,k R K G,k F F M,k F F F,k R K I,k Q I T,k M J R,k M J S,k F G R,k G D D,k B A G,k K J B,k J O K,k E B I]), ([N I L Q,P J M O,N O Q R,N F I K,P B D G,N F I L,P J O Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k F B M,k L S L,k F M O,k F O A,k D M B,k M R O,k F A E,k J O R,k A Q D,k L O D,k J O G,k M J J,k M K Q,k F A I,k F B A,k L O E,k L S J,k F E T,k F F O,k J T R,k K A B,k K A S,k K B A,k G Q S,k J O M,k A J B,k J J F,k F D D,k J M E,k E D S,k J G D,k I R J,k E F A,k G A E,k L Q J]),
  ([P J M O,P B D G,N M O R,N F I K,N D E F,P B D F,N O Q R,N G I K],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k E Q L,k G D M,k D M B,k M R O,k J O R,k Q E T,k E O G,k F B K,k L Q K,k M J J,k Q I T,k J O E,k F A I,k M K Q,k L O E,k L Q I,k F B A,k F E T,k F T D,k R K K,k D K G,k O B F,k I Q S,k O K F,k O G R,k L Q J,k J S A,k F F M]), ([P B D G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A A S,k O E S,k R I T,k R J Q,k R K A,k R K J,k M Q S,k M R O,k A F R,k F A E,k A I O,k J O D,k D R D,k G D M,k F M O,k E M L,k F M R,k L Q G,k D R E,k A F S,k A J R,k O B M,k D B R,k D J F,k J O J,k J O O,k Q I T,k D G F,k K J R,k R K L,k D O J,k F S T,k G D D,k G D I,k D E J,k L O M,k M K O,k D D L,k E K J,k F A T,k J O I,k I M I,k A T B,k F F M]),
  ([P I J M,N F I L,P B D F,N M O R,P J M O,N D E F,P F G O,N F J M,P M O Q],[k A A O,k A A Q,k A A R,k R I T,k I K B,k I R J,k M O B,k Q E T,k D K G,k O G R,k O B F]), ([N F I K,P M O Q,N M O R,P B D F,P J M O,N D E F,P F G O,P M R S],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k R I T,k F M O,k D R D,k M R O,k J O R,k F B K,k L Q K,k J O E,k M D R,k R K O,k E R L,k J R T,k E F F,k F E D,k A D K,k K S F,k L S M,k G L O,k D K G,k E S L,k O B E,k I Q S]),
  ([N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k R I T,k R J Q,k R K A,k R K M,k D G T,k D S B,k M Q S,k M R O,k E A S,k Q E T,k A I O,k J O D,k D R D,k A B J,k A F Q,k E B A,k E B B,k E B D,k D G S,k D S A,k K E R,k D R E,k A B T,k K E Q,k K E O,k D Q O,k E B F,k D J F,k F S L,k J O J,k O K Q,k O B M,k O F A,k D G L,k G A F,k G A E,k K J Q,k D G K,k G A G,k E B I,k E I A,k J O K,k R K Q,k B M O,k I B Q,k J O L,k O O L,k A I D,k O B E,k D K G,k M O B,k O Q T,k E L I,k I O T,k I Q A,k D Q I,k O D I,k F G M,k I R G]), ([P F I K,P M O Q,N D E F,N I L Q,P J M O],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k R I T,k R K R,k O O L,k M O B,k B M O,k D G T,k D M D,k M Q S,k Q E T,k O B F,k D G S,k O B K,k K E R,k J O L,k K E L,k E J O,k E M I,k A L A,k O Q T,k I M K,k E S L,k J F G,k K O I,k G Q A]),
  ([N Q S T,N F J K,P F G O,P O R T,N O Q S],[k A A A,k A A Q,k A A R,k G A J,k O D I,k L S R,k M R A]), ([P K Q S,P M O Q,N I J M,N A E I,N M O R,N F J K,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k Q B F,k R I T,k R K R,k E G R,k B M O,k J D T,k D A L,k M T D,k Q E T,k I Q T,k F M O,k F O O,k F S A,k K E R,k D Q I,k E J O,k G G G,k K L E,k E K I,k J K Q,k J L A,k L G D,k J J L,k G Q T]),
  ([P M O Q,N I L Q,P J M O,N D E F],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k R K R,k M O B,k R K S,k M M T,k D M D,k M Q S,k M R O,k J O R,k Q E T,k O B F,k O B J,k O B K,k F B K,k L Q K,k K E R,k O G B,k E J O,k A J D,k E L I,k G Q G,k J F L,k E I R,k E I S,k E J D,k L Q J,k K E M,k G A F,k R K T,k R L A,k F O Q,k L F R,k G R A,k J J B,k J J L,k K L G,k J L A,k E K I]), ([N F J K,P G M O,N I K M,N D E F,N M O Q,N M O R],[k A A A,k A A D,k A A E,k A A L,k A A S,k R K R,k B M O,k F D E,k L R B,k F A E,k F M O,k A Q F,k E Q F,k I L O,k Q T T,k R A A])
]
private def rs38 : List (List Lit × List Cid) := [
  ([N F I K,P F J K,N M O Q,N D E F,P J M O],[k A A B,k A A D,k A A O,k A A Q,k A A R,k A A S,k R I T,k R K R,k L M T,k M R O,k F A E,k E M L,k L Q K,k A J R,k E Q S,k J O O,k K O L,k R A A,k A J D]), ([N F I J,N G J M,N O Q R,P I K Q,P D G I,P F I K,P L Q S,P Q S T,N D E F],[k A A B,k A A G,k A A L,k A A R,k R I T,k R K R,k B O R,k E Q K,k O O L,k J B K,k D K G,k Q E T,k L F A,k D I T,k L B R,k G R A,k K E L,k K O E,k A E J,k J J K,k E I T,k I Q A,k J F M,k J G J,k J J A,k E J I,k E K E,k K E Q,k K K R,k F S O]),
  ([P F L Q,P E I K,N D E F,P L Q S,P Q S T],[k A A A,k A A B,k A A L,k R K R,k G R T,k I Q A,k D G T,k K E F,k K O I,k D G S,k E K E,k J K G,k J G F]), ([P F I J,N A E I,N K Q R,P J M O,N F L O,N F L Q],[k A A A,k A A B,k A A D,k R I T,k R K R,k L S A,k M A M,k B K R,k Q E T,k F E F,k F S O,k L R S,k J F M,k K E Q,k E J I]),
  ([N D G J,N A E F,N F L O,P J M O,N D E F],[k A A L,k R K R,k F F A,k O J E,k E G B,k J E T,k L R S,k E J I]), ([N F I J,N K Q S,P F I K,P L Q S,P Q S T,N D E F,P J M O,P F K L],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k R I T,k R K R,k E Q K,k D G T,k D S E,k D M D,k Q E T,k B D B,k D G S,k D R R,k K E R,k I O J,k G O J,k K E L,k B S E,k B S M,k E I T,k R L J,k G F O,k A S D,k K F S,k K E O,k R L F,k F R L]),
  ([N K Q S,P Q S T,P L Q S,P J M O,N D E F,N M O Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k R I T,k R K R,k D Q J,k D G T,k J D O,k D S E,k D M D,k M R O,k Q E T,k D G S,k D R Q,k D R R,k O B K,k D J F,k D Q E,k G A E,k R L D,k B R I,k R L E,k B R G,k K E L,k R L K,k A L A,k E S R,k R L G,k B T O,k Q O O,k R L I,k G Q G]), ([P F I J,P Q S T,P J M O,P L Q S,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k D T K,k B M Q,k D G T,k G R F,k I I I,k J A J,k J A K,k L O K,k B K R,k M R O,k Q E T,k D T I,k D G S,k J F O,k D Q F,k K E R,k E S S,k R L G,k E R G,k A I O,k I O S,k L R S,k L S A,k O J I,k E J O,k F E F,k G Q B,k A F T,k G G G,k M G G,k G F O,k F G D,k R A M,k O B M]),
  ([P E I J,P Q S T,P L Q S,N M O Q,P J M O,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k R I T,k R K R,k R L L,k R L M,k B I D,k D G T,k G Q G,k I G B,k I Q T,k I R A,k K O I,k B F I,k Q E T,k E Q K,k B I B,k D G S,k D Q F,k K E R,k A E F,k B B S,k B F R,k I O S,k I O L,k I Q R,k R L J,k A S D,k K E Q,k K E O,k D E A,k F S L,k R A A,k O B M,k B O F,k J O L,k K E L,k F T D,k B O E,k E M I,k E M J,k E I T,k K T R,k I R L,k G F O,k G Q S,k K K O,k J J K,k E K G,k J G J]), ([N G J K,P Q S T,P L Q S,N M O Q,N D E F,P J M O],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k R I T,k R K R,k R L L,k R L M,k R L O,k D A J,k D T D,k D E D,k D M D,k F S L,k M Q S,k M R O,k Q E T,k D S J,k J D T,k E Q K,k F R E,k J D R,k O B K,k O B M,k D J F,k D S I,k F S O,k F T D,k G A E,k D Q I,k R L D,k B R I,k J O M,k R L E,k B R G,k B D B,k G O J,k I O B,k J O L,k K E L,k K O K,k I O K,k E M J,k E I T,k M Q M,k G F O,k E M S,k K K O,k R A O,k E K G,k G Q T,k J G F,k A E J]),
  ([P Q S T,N M O Q,N D E F,P J M O,P L Q S],[k A A A,k A A B,k A A G,k A A O,k A A Q,k R I T,k R L M,k R L Q,k D G T,k D T D,k Q E T,k E Q K,k O J E,k D G S,k J D K,k K E Q,k E Q D,k E Q E,k D Q F,k L O E,k B L M,k B D F,k R L E,k I O S,k G O J,k R L J]), ([N F I J,P F I K,N D E F,P O Q S,P J M O],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k R I T,k R K R,k B M M,k E Q K,k D G T,k M Q S,k Q E T,k B R I,k B D B,k D G S,k B R G,k I O J,k G O J,k J O L,k K E L,k B S E,k E M J,k E I T,k R L J,k M R I,k G F O,k F D R,k K I S,k O B M,k F T D]),
  ([P D G J,N E F I,N D E I,P O Q S,P F I O,N M O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k R I T,k R K R,k D G T,k A S F,k E T A,k D S B,k M Q S,k M R O,k Q E T,k D G S,k A J D,k D R T,k K E Q,k K E R,k K E O,k M R A,k D E D,k F S L,k D B L,k F S O,k O B M,k F S E,k F T D,k G E B,k M F S,k M R I,k O D B,k E J Q,k E L J,k J F G,k K O I,k G Q B]), ([P F I K,P O Q S,P J M O,N M O Q,N D E F],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k R K R,k R L S,k D M B,k A K O,k A B B,k B K R,k G R F,k I M K,k J A J,k E R O,k A B A,k J F O,k E Q O,k D Q F,k R L T,k F E T,k O L I,k I O S,k L R S,k L S A,k E J I,k F E F,k J F Q]),
  ([N I L Q,N D E F,P J M O],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k R L B,k M M T,k D M D,k M Q S,k M R O,k O B F,k O B K,k D J F,k R L R,k G E D,k R M A,k F M R,k R L E,k O B M,k R L D,k G A E]), ([N D E F,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k O E S,k R I T,k R K R,k R M B,k D G T,k D M B,k D M D,k D S B,k M Q S,k M R O,k A K O,k D K G,k D G S,k D S A,k O B K,k D J F,k E R O,k E L T,k O B F,k D Q O,k M R B,k I Q E,k I Q S,k O G D,k O I R,k O O L,k D Q F,k G E Q,k I T A,k F B J,k L Q K,k E S R,k F E T,k E Q S,k G Q I,k I O E,k J F L,k J G F,k E I R,k E K D,k M B I,k K L M,k G A G,k G F F,k R F K,k L L L])
]
private def rs39 : List (List Lit × List Cid) := [
  ([P M O Q,P J M O],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M D,k D G T,k D L R,k D M D,k M Q S,k M R O,k G E E,k G E F,k G E G,k G E I,k J E R,k D G S,k D M S,k O B K,k F I J,k K O I,k L I K,k L E K,k G J I,k A J M,k Q Q D,k E M A,k O B F,k D K G,k L D B,k M O B,k A J D,k E L I]), ([N D E I,P J O Q,P L Q S,N E F T,N E F L,N M O Q],[k A A A,k A A B,k A A O,k A A Q,k A A R,k R I T,k R K R,k D G T,k K O I,k M R O,k Q E T,k D G S,k A M R,k E S M,k E S S,k M R I,k M R J,k G E D,k E T M,k L M A,k L A K,k K K F,k G R T,k E K G,k J K G,k J G F]),
  ([P J M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A A S,k R I T,k R K R,k R M D,k R M E,k D G T,k D M D,k M Q S,k M R O,k F A E,k Q E T,k A B B,k G E E,k G E F,k G E G,k G E I,k G E J,k J E R,k D G S,k D J F,k A B A,k F I J,k R I M,k L I K,k B K T,k G J I,k F J S,k F R J,k I T Q,k Q Q D,k O L I,k O B M,k O B F,k D E A,k D K G,k F T D,k R M F,k A O B,k J F O,k L D A,k G R F,k O J Q]), ([N M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k A A S,k R I T,k R K R,k R M G,k D G T,k G D L,k M Q S,k M R O,k F A E,k Q E T,k F S S,k G D D,k D G S,k M M I,k O B M,k D E L,k F M R,k F R J,k D D L,k B K T,k K E O,k I T Q,k E J G,k F F J,k G G F]),
  ([P O Q R,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M I,k D G T,k M Q S,k M R O,k Q E T,k J E M,k D G S,k O B M,k F T K,k F F J,k F R J,k G G F,k K E O,k E J G]), ([P G I K,P F I K],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A Q,k A A S,k R I T,k R K R,k R M I,k B M O,k D A J,k D G T,k O B A,k F A E,k Q E T,k R I M,k B R I,k D D M,k D G S,k B K T,k A I O,k A L Q,k B R G,k D D L,k I I E,k I L O,k I S J,k K E O,k I T Q,k E K K,k O B F,k E J G,k R M J,k J E T,k G O J,k G O S,k G Q A,k E K L,k L O T,k M A L,k R B G]),
  ([P B D G,N B E F,N I L Q,P F I K],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M K,k D S B,k J B J,k M Q S,k F R E,k D S A,k E O G,k F E M,k F R J,k J O L,k D Q O,k Q I T,k J F Q,k J L Q,k O B M,k A J Q,k D Q F,k F R R,k M K Q,k J J K,k G O J,k E M G,k G Q S,k G Q T,k J E T,k J T R,k L E T,k F F O]), ([P F L M,N K M S,P E F I,P F I K,P D G K,P E F M,P E F L,P M Q S],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k R I T,k R M K,k I O O,k I M K,k I L G,k O B A,k F R E,k G D R,k R M J,k D J S,k I O R,k J O L,k M M O,k E A G,k E M J,k G D A,k M M Q,k I M T,k G D J,k F R L,k O D F]),
  ([N K M O,P E F I,P F I K,P D G K,P E F L],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k R I T,k R K R,k Q F J,k R M K,k B M O,k I M K,k I L G,k O B A,k F R F,k J O M,k E I T,k F B F,k R M J,k I M O,k I M Q,k I M R,k K Q O,k K R B,k M R J,k O B I,k D R D,k E M S,k R M M,k I S F,k F D T,k J J A,k G Q Q,k G Q R,k L T M,k L T Q,k F R L,k G D J,k O D F]), ([P Q S T,P B D F,N M O R,P E L Q,N B F M,P L Q S,P E F L],[k A A A,k A A B,k A A E,k R K R,k R M G,k R M I,k G R A,k I Q A,k D G T,k G D M,k F G Q,k J J A,k J E B,k O I I,k B A M,k B A D]),
  ([P E F I,P E F L,P L Q S,P F I K],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M G,k R M I,k B D B,k R M K,k B M O,k I M K,k G S M,k I M S,k D K G,k M Q S,k A I O,k Q E T,k I O J,k B L B,k F R E,k B R I,k R M L,k I T Q,k J O L,k K E L,k B R G,k E J L,k E D J,k E I T,k R M O,k G F O,k B S M,k D J F,k O B J,k O B K,k A R S,k Q T O,k F S T,k G D E,k F E D,k K F S,k G K E,k O I G,k E J J,k R M Q,k G D K,k O D I,k M J O,k I M T]), ([N M O R,N E F I,N G I K,P E F L,P L Q S,N B D G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M G,k R M I,k J D O,k D R D,k M R O,k A I O,k G D E,k M T J,k D R E,k E K M,k O B S,k D J F,k Q T O,k M A T,k G Q A,k I O T,k I Q A,k L M O,k J F G,k D Q I,k O D I,k G F I,k E J S,k F R L,k K M Q]),
  ([P G J O,N D F L,P I K M,N D E Q,P E F L,N E F I,P L Q S,P J O Q,N G I O],[k A A E,k A A O,k A A Q,k A A R,k R I T,k R K R,k D A O,k O B A,k M R O,k A I O,k D J S,k E K L,k M M Q,k M A Q,k G Q A,k I Q A,k J F G,k E J T,k K G A,k K L L,k I O O,k G E A]), ([N G J K,N K Q R,N I L Q,P F I J,P E F L,N K M O],[k A A A,k A A E,k A A O,k A A Q,k A A R,k F S O,k F S J,k O B A,k J A M,k L Q B,k D J S,k O B I,k M M O,k I O O]),
  ([P G J O,P J O Q,P E F L,N E F I,P L Q S,P I K M,N G I O,P B D F],[k A A K,k R I T,k R K R,k D A O,k A I O,k E K L,k M A Q,k G F R,k L L J,k R M T,k G F F]), ([P J O Q,P B D F,P E F L,N K M O,N B D G,P L Q S,P I K M,N G I O,N E F I],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k R I T,k R K R,k R O B,k D T D,k O B A,k D K G,k A I O,k Q E T,k E J J,k J D R,k E K L,k K E R,k K E Q,k F S J,k R O A,k L Q B,k D Q I,k G O S,k I O T,k J F G,k M A Q,k E J Q])
]
private def rs40 : List (List Lit × List Cid) := [
  ([P K Q R,P Q R T,P I K M,N E F I,P E F L,P F L S,N D G J,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k R K R,k O B B,k M Q S,k M R O,k O D B,k G Q B,k L M Q,k O T G,k J F G,k G F I,k I O R,k E J T,k O D F,k K M O]), ([P F L M,P I K Q,N D F M,N E F I,P M Q S,P E F L],[k A A E,k A A G,k A A O,k A A Q,k A A R,k R K R,k B E L,k I O O,k O B A,k M R O,k G D Q,k G O S,k I Q D,k J F G,k K L A,k E J T]),
  ([P B D F,N Q S T,N E F I,N G I K,P E F L,N O Q R,N B D G,P L Q S],[k A A A,k A A B,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M G,k B D D,k R M S,k M Q S,k M R O,k A I O,k Q E T,k A J D,k M R T,k O B K,k D B L,k E K O,k E L M,k Q T O,k D B K,k F S E,k R O D,k E J L,k D O D,k F T D,k G D J,k G D K,k G D G,k D E A,k M F S,k M G L,k I R O,k K E Q,k G F S,k G G A,k R O E,k F R L,k R O F,k F E A,k K F T,k O T G,k F T R,k O D T]), ([N B D F,P E F L,N O Q R,N G I K,P F I J,P M O R,N D F I],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k A G E,k J A I,k J A J,k O B A,k M R O,k M R T,k Q E T,k O B F,k D Q F,k D J S,k E J T,k Q T O,k K E R,k I O S,k O F T,k K F L,k E J Q,k E J E,k B K J,k L R K,k B K I,k B K K,k K M K,k G F E,k G F F,k G F I,k K L K,k L M M,k G A S,k M M Q,k G D J,k L M S,k O B R,k K K J,k F R L]),
  ([P E F L,P L Q S,P F I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k A A S,k R I T,k R M K,k R M R,k J B J,k O B A,k D K G,k M Q S,k F A E,k A I O,k J O D,k Q E T,k B L B,k F R E,k D B L,k F R J,k B B B,k E K L,k E K M,k R M L,k I T Q,k K E L,k O B M,k E K J,k R M S,k J B M,k O B K,k R O I,k Q T O,k R O G,k B O I,k R O D,k D T K,k I Q A,k F T D,k D T I,k M A S,k D E A,k O B I,k E A J,k E A G,k I O R,k L Q A,k L R J,k O T I,k I K E]), ([P Q S T,P E I K,N E I M,N M O R,P L Q S,P F L Q,N E F T],[k A A A,k A A B,k R K R,k R M I,k G R T,k L M A,k D G T,k R I J,k D G S,k J K G]),
  ([N F L M,P L Q S,N G I K,N E F L,N B F I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M G,k R M I,k B E M,k E R E,k F J F,k D K G,k M Q S,k Q E T,k F Q M,k B E K,k G E G,k G E I,k G E J,k Q J O,k A J M,k F R F,k Q T O,k O B J,k O B K,k D I J,k L E F,k E M A,k F S T,k G D E,k O J A,k M R J,k L D B,k J R E,k A J D,k E O M,k E L L,k R O K,k G D K,k O D I,k M J O,k L I G]), ([N I K M,P L Q S,N G I K,P F Q S,N E F L,P F I M,P F K M],[k A A B,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M G,k R M I,k Q J S,k D B I,k F R F,k Q T O,k A B B,k D B G,k B S M,k J B Q,k J B R,k M B D,k D I L,k G R L,k E O T,k F G Q,k F S T,k G D E,k M R J,k J F O,k A K L,k B A F,k D D O,k M J E,k E S R,k J O A,k K E F,k J O Q,k G G T,k G I B,k G E J,k E O M,k L E F,k R O K,k G D K,k O D I,k M J O,k L I G]),
  ([P L Q S,P F I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k R I T,k R K R,k R M K,k R O J,k B M O,k J B J,k O B A,k M Q S,k A B B,k F R E,k K O I,k B R I,k D B L,k E O G,k F E M,k F J T,k F R J,k D J S,k B O F,k J O L,k B R G,k D B R,k G E K,k O B M,k R O L,k E S F,k B O T,k B S B,k B T J,k D A A,k R O M,k D J F,k O B G,k D T T,k J B I,k D R D,k J D A,k E L S,k E O R,k F R Q,k A J B,k J M T,k K E A,k E L J,k E L M,k G G T,k G E I,k G E J,k L E E,k L I D,k L I F,k L L T,k O B I,k L I L,k G A D,k M M O,k M M Q,k E A G,k G D J,k G D A,k O D F,k L I G,k F R L]), ([P F I K],[k A A E,k A A K,k A A O,k A A Q,k R K R,k R M K,k R O O,k J B J,k F R E,k O B F,k G R G,k O O L,k J F O,k G E G,k E S S,k L E D]),
  ([],[k A A A,k A A B,k A A E,k A A O,k A A Q,k A A R,k A A S,k O E S,k R K R,k R M G,k R M I,k R O Q,k M Q S,k M R O,k B O O,k F B K,k B O M,k Q F J,k B S M,k D J F,k D R B,k O B K,k B S D,k D O J,k F O R,k F S T,k G D I,k B R O,k L O M,k B R G,k E I O,k O I R,k G F K,k G F O,k O B E,k A R S,k D K G,k F E D,k L S M])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19)))))) (.node (.node (.node (.node (.leaf rs20) (.leaf rs21)) (.node (.leaf rs22) (.node (.leaf rs23) (.leaf rs24)))) (.node (.node (.leaf rs25) (.leaf rs26)) (.node (.leaf rs27) (.node (.leaf rs28) (.leaf rs29))))) (.node (.node (.node (.leaf rs30) (.leaf rs31)) (.node (.leaf rs32) (.node (.leaf rs33) (.leaf rs34)))) (.node (.node (.leaf rs35) (.node (.leaf rs36) (.leaf rs37))) (.node (.leaf rs38) (.node (.leaf rs39) (.leaf rs40))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [N O R S,N R S T] := by by_contra hne; exact p10 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p12⟩
  have he13 : EvalCl fn [P I L S] := ⟨P I L S, List.Mem.head _, p13.1⟩
  have he14 : EvalCl fn [P D F G] := ⟨P D F G, List.Mem.head _, p13.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1.main
