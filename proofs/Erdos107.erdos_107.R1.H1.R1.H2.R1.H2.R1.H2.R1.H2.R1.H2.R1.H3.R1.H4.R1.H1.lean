import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1968 original clauses, 375
learned clauses, 12489 unit-propagation hints, max 97 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [N Q R S], [N K M O], [P K Q R]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m3T A B D F, .m1F A B D J, .m2F A B D J, .m3F A B D J, .m1T A B E F, .m2T A B E F,
  .m1F A B E J, .m2F A B E J, .m3F A B E J, .m1F A B F J, .m1F A B J O, .m3F A B J O, .m3F A B J Q, .m1T A D E F,
  .m3T A D E F, .m1F A D E J, .m3F A E F I, .m1F A E F J, .m1F A E G I, .m3F A E J O, .m3T A F G L, .m3F A F J O,
  .m3T A G I L, .m3F A J K M, .m3F A J K O, .m3F A J K Q, .m1F B D E F, .m2T B D E F, .m3F B D E F, .m1F B D E I
]
private def sp1 : List (OrigSpec) := [
  .m1F B D E J, .m2F B D E J, .m3F B D E J, .m3F B D E O, .m1T B D F G, .m2F B D F G, .m3T B D F G, .m3T B D F I,
  .m1F B D F J, .m2T B E F G, .m3T B E F G, .m1F B E F J, .m2F B E J K, .m3F B E J K, .m3F B E J O, .m3F B E J Q,
  .m3F B F G I, .m2T B F J K, .m3T B J K L, .m3F B J K M, .m3F B J K O, .m3F B J K Q, .m3F B J O Q, .m1T D E F G,
  .m2F D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I, .m2T D E F I, .m1F D E F J, .m1T D E F J, .m1F D E F K
]
private def sp2 : List (OrigSpec) := [
  .m1T D E F K, .m2T D E F K, .m3F D E F K, .m2T D E F L, .m3T D E F L, .m1F D E G I, .m3F D E G I, .m2T D E G L,
  .m3T D E G L, .m2T D E G O, .m1F D E I J, .m3F D E I J, .m2F D E I K, .m3F D E I K, .m2T D E I L, .m3T D E I L,
  .m1F D E J K, .m3F D E J K, .m1F D E J O, .m3F D E J O, .m3F D E J Q, .m3T D E K L, .m1T D E K M, .m1T D F G I,
  .m2F D F G I, .m3F D F G I, .m2F D F G J, .m2F D F G K, .m1T D F G L, .m2T D F G L, .m3T D F G L, .m3T D F G M
]
private def sp3 : List (OrigSpec) := [
  .m2F D F I K, .m3F D F I K, .m2T D F I L, .m3T D F I L, .m2T D F I M, .m3T D F I M, .m2T D F J L, .m2F D F J O,
  .m3F D F J O, .m3F D F J Q, .m2T D F K L, .m3T D F K L, .m3F D F K O, .m3T D G I L, .m3T D G I M, .m3T D G K M,
  .m2T D G L O, .m3T D G L Q, .m2T D G L R, .m3T D G L R, .m2T D I J K, .m1T D I K M, .m2T D J K L, .m3T D J K L,
  .m3F D J K Q, .m1T E F G I, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m1T E F G K, .m2F E F G K, .m2T E F G L
]
private def sp4 : List (OrigSpec) := [
  .m3T E F G L, .m2F E F I K, .m2T E F I K, .m3F E F I K, .m3T E F I K, .m2T E F I L, .m3T E F I L, .m1F E F I M,
  .m1T E F I M, .m2T E F I M, .m3T E F I M, .m1F E F I Q, .m1F E F J K, .m2T E F J K, .m2F E F J O, .m3F E F J O,
  .m2F E F J Q, .m2F E F J T, .m2T E F K M, .m3F E F K M, .m3T E F K M, .m3F E F K O, .m1F E F K Q, .m2F E F K Q,
  .m3F E F K Q, .m3F E F M Q, .m2T E G I L, .m3T E G I L, .m2T E G I M, .m1F E G I Q, .m2F E G I Q, .m1T E G K M
]
private def sp5 : List (OrigSpec) := [
  .m1F E I J K, .m2T E I J K, .m3T E I J K, .m1F E I J Q, .m2F E I J Q, .m2T E I J Q, .m3F E I J Q, .m2F E I K M,
  .m3F E I K M, .m3T E I K M, .m1F E I K Q, .m2F E I K Q, .m3F E I K Q, .m2F E I K R, .m3F E I K R, .m2F E I L Q,
  .m2F E I M O, .m3F E I M Q, .m3T E I O Q, .m2T E J K L, .m3T E J K L, .m3F E J K M, .m1F E J K O, .m3F E J K O,
  .m1F E J K Q, .m2F E J K Q, .m3F E J K Q, .m3F E J K R, .m3F E J O Q, .m3T E J O Q, .m1F E J O R, .m3F E J Q S
]
private def sp6 : List (OrigSpec) := [
  .m3F E K L M, .m3T E K O Q, .m3F E O Q R, .m3T E O Q R, .m3F E O R S, .m1F F G I J, .m3F F G I J, .m1F F G I K,
  .m3F F G I K, .m1F F G I L, .m1F F G I M, .m2F F G I M, .m2T F G I M, .m3F F G I M, .m1F F G I Q, .m2F F G I Q,
  .m2F F G J K, .m2F F G J Q, .m2F F G L M, .m2T F G L M, .m3F F G L M, .m2T F G M O, .m3T F G M O, .m3T F G M Q,
  .m3T F I J K, .m2F F I J O, .m2F F I J Q, .m1F F I K L, .m3F F I K L, .m1T F I K M, .m3F F I K M, .m3T F I K M
]
private def sp7 : List (OrigSpec) := [
  .m2F F I K Q, .m3F F I K Q, .m1T F I L M, .m3F F I L M, .m3T F I L M, .m2T F I L R, .m2T F I M O, .m3F F I M O,
  .m2F F I M Q, .m3T F I M R, .m2T F J K L, .m3T F J K L, .m1T F J K M, .m3T F J K O, .m3F F J M O, .m2T F J Q R,
  .m3F F J Q R, .m3T F J Q R, .m3F F J Q S, .m2F F K M O, .m2F F K M Q, .m1T F K M R, .m2T F K Q R, .m3T F K Q R,
  .m1T F L M O, .m2T F L M O, .m3T F L M O, .m3T F L M R, .m1T F L Q R, .m2T F M O R, .m3F F O Q R, .m3T G I J K
]
private def sp8 : List (OrigSpec) := [
  .m1F G I J M, .m3F G I J M, .m3F G I J O, .m2T G I K L, .m1T G I K M, .m2T G I K M, .m3F G I K M, .m3T G I K M,
  .m3T G I K O, .m1F G I L M, .m1T G I L M, .m2T G I L M, .m1T G I L O, .m2T G I L O, .m3T G I L Q, .m1T G I L R,
  .m2T G I L R, .m3T G I L R, .m2T G I M O, .m3T G I M O, .m1T G I M R, .m2T G I M R, .m3T G I M R, .m2T G I O R,
  .m3T G I O R, .m2T G I Q R, .m2T G I R S, .m2T G J K L, .m1F G J L M, .m2F G K L R, .m2F G K M O, .m3F G K M O
]
private def sp9 : List (OrigSpec) := [
  .m3T G K M R, .m2T G K Q R, .m1F G L M O, .m1T G L M O, .m2T G L M O, .m3T G L M O, .m3T G L M R, .m3T G L O R,
  .m1T G L Q R, .m3T G L Q R, .m2F G M O Q, .m2F G M O R, .m3F G O Q R, .m3T G O Q R, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m2T I J K M, .m3T I J K M, .m1T I J K Q, .m1T I J K R, .m2T I J K R, .m2T I J L O, .m1T I J L R,
  .m2T I J M O, .m1T I J M R, .m2T I J Q R, .m3T I J Q R, .m2F I K L Q, .m1T I K M O, .m2F I K M O, .m3F I K M O
]
private def sp10 : List (OrigSpec) := [
  .m1T I K M Q, .m2F I K M Q, .m1T I K M R, .m2T I K M R, .m3T I K M R, .m1T I K O Q, .m3T I K O Q, .m2T I K O R,
  .m2T I K Q R, .m3T I K Q R, .m2F I K Q T, .m3F I K Q T, .m2F I K R S, .m2T I L M O, .m2T I L M Q, .m2F I L O Q,
  .m3T I L O R, .m3T I L Q R, .m3T I L R S, .m2F I M O Q, .m3F I M O Q, .m3T I M O Q, .m2T I M O R, .m3F I M O R,
  .m3T I M O S, .m1T I M Q R, .m3F I M Q R, .m3T I M Q R, .m2F I M Q S, .m2T I M R S, .m3F I O Q R, .m1T J K L Q
]
private def sp11 : List (OrigSpec) := [
  .m2F J K M O, .m3F J K M O, .m2F J K M Q, .m2F J K M S, .m3F J K O T, .m2F J K Q S, .m3F J K Q S, .m2F J K Q T,
  .m3F J K Q T, .m2F J K R S, .m2F J K S T, .m2F J L O Q, .m2F J M O S, .m2F J O Q R, .m3F J O Q R, .m2F J O S T,
  .m3F J O S T, .m1F J Q R S, .m3F J Q R T, .m2F J Q S T, .m3F J Q S T, .m2T J R S T, .m3T J R S T, .m2F K L M R,
  .m2F K L O Q, .m2F K L Q R, .m2F K L R S, .m2F K L S T, .m2F K M O Q, .m3F K M O Q, .m1F K M O R, .m2F K M O R
]
private def sp12 : List (OrigSpec) := [
  .m3F K M O R, .m2F K M O S, .m3F K M O S, .m3F K M O T, .m1T K M Q R, .m2F K M Q R, .m3T K M Q R, .m1T K M Q S,
  .m2F K M Q S, .m2F K M R S, .m3F K M R S, .m2F K M R T, .m2F K O Q R, .m3F K O Q R, .m2F K O Q S, .m2T K O Q T,
  .m3T K O Q T, .m1T K Q R S, .m2T K Q R T, .m3T K Q R T, .m3F K Q S T, .m3T K Q S T, .m1T L M O Q, .m3T L M O Q,
  .m1T L M O R, .m2F L M O R, .m2T L M O R, .m3T L M O R, .m3T L M O S, .m3T L M O T, .m1T L M Q R, .m3T L M Q R
]
private def sp13 : List (OrigSpec) := [
  .m2T L M R S, .m2T L M R T, .m1T L O Q R, .m1T M O Q R, .m2F M O Q R, .m2T M O Q R, .m3T M O Q R, .m1F M O R S,
  .m3T M O R S, .m2F M Q R S, .m3F M Q R S, .m2T M R S T, .m3T M R S T, .m3F O Q R S, .m2T O Q R T, .m2F O Q S T,
  .m2T O Q S T, .m3F O Q S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T,
  .m3F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F L, .k5 A B D F M, .k5 A B D F O, .k5 A B D G I, .k5 A B D G L
]
private def sp14 : List (OrigSpec) := [
  .k5 A B D G M, .k5 A B D G O, .k5 A B D I L, .k5 A B D I M, .k5 A B D K L, .k5 A B D L O, .k5 A B D L R, .k5 A B E F G,
  .k5 A B E F L, .k5 A B E I L, .k5 A B F G L, .k5 A B F I L, .k5 A B J K L, .k5 A D E F G, .k5 A D E F I, .k5 A D E F L,
  .k5 A D E G L, .k5 A D E G M, .k5 A D E G O, .k5 A D E I L, .k5 A D E I O, .k5 A D E K L, .k5 A D E K M, .k5 A D F G L,
  .k5 A D F G O, .k5 A D F I L, .k5 A D G I L, .k5 A D G L O, .k5 A D G L R, .k5 A D G Q R, .k5 A D I M O, .k5 A D J K L
]
private def sp15 : List (OrigSpec) := [
  .k5 A E F G L, .k5 A E F I L, .k5 A E F K L, .k5 A E F M O, .k5 A E G M O, .k5 A E I L O, .k5 A E J K L, .k5 A E J K M,
  .k5 A F G K L, .k5 A F G L O, .k5 A F G L R, .k5 A F I K L, .k5 A F I L R, .k5 A F I M O, .k5 A F J K L, .k5 A F L M O,
  .k5 A G I K L, .k5 A G I L R, .k5 A G I M O, .k5 A G I M R, .k5 A G L M O, .k5 A I J K L, .k5 B D F G L, .k5 B D F G M,
  .k5 B D F G O, .k5 B D F I L, .k5 B D F I M, .k5 B D F I R, .k5 B D F J K, .k5 B D F K L, .k5 B D F L O, .k5 B D F M O
]
private def sp16 : List (OrigSpec) := [
  .k5 B D G I L, .k5 B D G L O, .k5 B D G L R, .k5 B D G M O, .k5 B D G M R, .k5 B D I K L, .k5 B D I L O, .k5 B D I L R,
  .k5 B D I M O, .k5 B D I M R, .k5 B D J K L, .k5 B D L M O, .k5 B D M O S, .k5 B E F G L, .k5 B E F I L, .k5 B E F I M,
  .k5 B E F K L, .k5 B E F K M, .k5 B E F L O, .k5 B E F O R, .k5 B E F Q R, .k5 B E G I L, .k5 B E G I M, .k5 B E G M R,
  .k5 B E I K L, .k5 B E I K M, .k5 B E I L O, .k5 B E I L R, .k5 B E I M R, .k5 B E J K L, .k5 B F G K M, .k5 B F G M Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B F G M R, .k5 B F G O R, .k5 B F I L R, .k5 B F I M R, .k5 B F J K L, .k5 B I J K L, .k5 B J K L Q, .k5 B J K L R,
  .k5 B J K O R, .k5 B J K Q T, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O, .k5 D E F I K, .k5 D E F I L, .k5 D E F I M,
  .k5 D E F I Q, .k5 D E F I R, .k5 D E F J K, .k5 D E F K L, .k5 D E F K M, .k5 D E F L O, .k5 D E F L R, .k5 D E F M O,
  .k5 D E F O Q, .k5 D E F Q R, .k5 D E G I L, .k5 D E G K L, .k5 D E G L O, .k5 D E G L R, .k5 D E G M O, .k5 D E G M R
]
private def sp18 : List (OrigSpec) := [
  .k5 D E G Q R, .k5 D E I K L, .k5 D E I K M, .k5 D E I L O, .k5 D E I L R, .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R,
  .k5 D E I O R, .k5 D E I Q R, .k5 D E J K L, .k5 D E J K M, .k5 D E K O Q, .k5 D E K Q R, .k5 D E L M O, .k5 D E L O S,
  .k5 D E M O S, .k5 D F G K L, .k5 D F G K Q, .k5 D F G K R, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F G M Q,
  .k5 D F G M R, .k5 D F G O R, .k5 D F G Q R, .k5 D F G R S, .k5 D F I K L, .k5 D F I K M, .k5 D F I K O, .k5 D F I K Q
]
private def sp19 : List (OrigSpec) := [
  .k5 D F I K R, .k5 D F I L O, .k5 D F I L R, .k5 D F I M O, .k5 D F I M R, .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S,
  .k5 D F J K L, .k5 D F J Q R, .k5 D F K M R, .k5 D F K M S, .k5 D F K O Q, .k5 D F K O R, .k5 D F K Q R, .k5 D F L M O,
  .k5 D F L M R, .k5 D F L O S, .k5 D F L Q R, .k5 D F M O R, .k5 D G I J K, .k5 D G I K L, .k5 D G I K M, .k5 D G I L O,
  .k5 D G I L R, .k5 D G I M O, .k5 D G I M R, .k5 D G I M S, .k5 D G I O R, .k5 D G I Q R, .k5 D G K O R, .k5 D G K Q R
]
private def sp20 : List (OrigSpec) := [
  .k5 D G L M O, .k5 D G L O R, .k5 D G L R S, .k5 D G L R T, .k5 D G M O Q, .k5 D G M O R, .k5 D G M O S, .k5 D G M Q R,
  .k5 D G M R S, .k5 D I J K L, .k5 D I K M R, .k5 D I K Q R, .k5 D I K Q S, .k5 D I K Q T, .k5 D I K R S, .k5 D I M O Q,
  .k5 D I M O R, .k5 D I M Q R, .k5 D I M R S, .k5 D J K O R, .k5 D J K Q R, .k5 D L M O R, .k5 D L M Q R, .k5 E F I K L,
  .k5 E F I K M, .k5 E F I K O, .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I M R, .k5 E F I M S, .k5 E F I Q R
]
private def sp21 : List (OrigSpec) := [
  .k5 E F J K L, .k5 E F K M R, .k5 E F K O Q, .k5 E F K Q R, .k5 E F L M O, .k5 E G I K L, .k5 E G I K M, .k5 E G I K R,
  .k5 E G I L R, .k5 E G I M O, .k5 E G I M R, .k5 E G I M S, .k5 E G I O R, .k5 E G I Q R, .k5 E G K M Q, .k5 E G K M R,
  .k5 E G K O R, .k5 E G K Q R, .k5 E G L M O, .k5 E G M O R, .k5 E G M O S, .k5 E I J K L, .k5 E I J K M, .k5 E I K M R,
  .k5 E I K M S, .k5 E I K M T, .k5 E I K O R, .k5 E I K Q R, .k5 E I K Q S, .k5 E I M O R, .k5 E I M O S, .k5 E I M Q R
]
private def sp22 : List (OrigSpec) := [
  .k5 E J K L O, .k5 E J K L R, .k5 E J K O R, .k5 E J K Q R, .k5 E J O Q R, .k5 E K M Q R, .k5 E O R S T, .k5 F G K M R,
  .k5 F G L M O, .k5 F G L M R, .k5 F G L O R, .k5 F G L Q R, .k5 F G M O R, .k5 F G M Q R, .k5 F G M R S, .k5 F I J K L,
  .k5 F I K M Q, .k5 F I K M R, .k5 F I K M S, .k5 F I K O R, .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R T, .k5 F I L M O,
  .k5 F I L M R, .k5 F I L Q R, .k5 F I M O R, .k5 F I M Q R, .k5 F J K M Q, .k5 F J K M R, .k5 F J K M S, .k5 F J K O R
]
private def sp23 : List (OrigSpec) := [
  .k5 F J K Q R, .k5 F J M O R, .k5 F J R S T, .k5 F K M Q R, .k5 F L M O Q, .k5 F L M O R, .k5 F L M O S, .k5 F L M O T,
  .k5 F L M Q R, .k5 F L M R S, .k5 F L M R T, .k5 F L O R S, .k5 F L O R T, .k5 F L R S T, .k5 F M R S T, .k5 F O R S T,
  .k5 G I J K L, .k5 G I J K M, .k5 G I K M Q, .k5 G I K M R, .k5 G I K M S, .k5 G I K O R, .k5 G I K Q R, .k5 G I K Q S,
  .k5 G I K Q T, .k5 G I K R T, .k5 G I L M O, .k5 G I L M R, .k5 G I L O R, .k5 G I L Q R, .k5 G I L R S, .k5 G I L R T
]
private def sp24 : List (OrigSpec) := [
  .k5 G I L S T, .k5 G I M O Q, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S,
  .k5 G I M R T, .k5 G I M S T, .k5 G I O R S, .k5 G I O R T, .k5 G I Q S T, .k5 G I R S T, .k5 G J M O R, .k5 G J M Q R,
  .k5 G K M Q R, .k5 G K M S T, .k5 G K O Q R, .k5 G K Q R T, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q, .k5 G L M O R,
  .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q T, .k5 G L M R S, .k5 G L M R T, .k5 G L O R S, .k5 G L O R T
]
private def sp25 : List (OrigSpec) := [
  .k5 G L O S T, .k5 G L Q S T, .k5 G L R S T, .k5 G M R S T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q,
  .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K M Q, .k5 I J K M R, .k5 I J K O R, .k5 I J K Q S, .k5 I J K Q T,
  .k5 I J L M O, .k5 I J M O R, .k5 I J M Q R, .k5 I J O Q R, .k5 I J R S T, .k5 I K M Q R, .k5 I K O Q R, .k5 I K Q R T,
  .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I M O Q R, .k5 I M O R T, .k5 I M O S T, .k5 I M Q S T
]
private def sp26 : List (OrigSpec) := [
  .k5 K M R S T, .k5 K O R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T,
  .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 M O R S T, .k6 A B D E F J, .k6 A B D E G J,
  .k6 A B D E I J, .k6 A B D E I K, .k6 A B D E J K, .k6 A B D E J L, .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E J S, .k6 A B D E J T,
  .k6 A B D E K Q, .k6 A B D E L Q, .k6 A B D E M O, .k6 A B D E O Q, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q R, .k6 A B D E Q S
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D E Q T, .k6 A B D E S T, .k6 A B D F I J, .k6 A B D F I K, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D F J R, .k6 A B D F J S,
  .k6 A B D F J T, .k6 A B D F K O, .k6 A B D F K Q, .k6 A B D G I J, .k6 A B D I J Q, .k6 A B D J K Q, .k6 A B D J Q S, .k6 A B D O S T,
  .k6 A B E F I J, .k6 A B E G I J, .k6 A B E I J Q, .k6 A B E I K Q, .k6 A B E I M O, .k6 A B E I M Q, .k6 A B E I O S, .k6 A B E J K Q,
  .k6 A B E J O S, .k6 A B E J Q S, .k6 A B E J S T, .k6 A B E K O S, .k6 A B E O S T, .k6 A B E Q S T, .k6 A B F I K Q, .k6 A B F J Q S
]
private def sp28 : List (OrigSpec) := [
  .k6 A B F K Q T, .k6 A B J K M O, .k6 A B J K M Q, .k6 A B J K O Q, .k6 A B J K Q S, .k6 A B J K Q T, .k6 A B J K R S, .k6 A B J M O Q,
  .k6 A B J O Q R, .k6 A B J O S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B O Q R S, .k6 A B Q R S T, .k6 A D E F I J, .k6 A D E F J O,
  .k6 A D E F J S, .k6 A D E F J T, .k6 A D E G I J, .k6 A D E I J S, .k6 A D E I K Q, .k6 A D E J K Q, .k6 A D E J M O, .k6 A D E J O Q,
  .k6 A D E J O S, .k6 A D E J O T, .k6 A D E J Q R, .k6 A D E J Q S, .k6 A D E J Q T, .k6 A D E J R S, .k6 A D E J S T, .k6 A D E K O Q
]
private def sp29 : List (OrigSpec) := [
  .k6 A D E O S T, .k6 A D E Q S T, .k6 A D F I K Q, .k6 A D F J O S, .k6 A D F J Q S, .k6 A D F J S T, .k6 A D I K Q T, .k6 A D J K O Q,
  .k6 A D J K Q T, .k6 A D J Q R S, .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F I K Q, .k6 A E I K Q S, .k6 A E J K M O, .k6 A E J K O Q,
  .k6 A E J K Q S, .k6 A E J K Q T, .k6 A E J K R S, .k6 A E J O S T, .k6 A E J Q R S, .k6 A E J Q S T, .k6 A E O Q R S, .k6 A E Q R S T,
  .k6 A F I K Q T, .k6 A F J O S T, .k6 A F J Q R S, .k6 A F O Q R S, .k6 A G I J Q T, .k6 A G I J S T, .k6 A I J Q R S, .k6 A J K M O Q
]
private def sp30 : List (OrigSpec) := [
  .k6 A J K M O R, .k6 A J K M O S, .k6 A J K M R S, .k6 A J K O S T, .k6 A J K Q S T, .k6 A J M Q R S, .k6 A J O Q R S, .k6 A J Q R S T,
  .k6 A K M O S T, .k6 B D E F G I, .k6 B D E F I J, .k6 B D E F I K, .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S,
  .k6 B D E F J T, .k6 B D E F K Q, .k6 B D E F L M, .k6 B D E F M O, .k6 B D E G I J, .k6 B D E I J O, .k6 B D E I J Q, .k6 B D E I J R,
  .k6 B D E I J S, .k6 B D E I J T, .k6 B D E I K O, .k6 B D E I K Q, .k6 B D E I M O, .k6 B D E I M Q, .k6 B D E I R S, .k6 B D E J K M
]
private def sp31 : List (OrigSpec) := [
  .k6 B D E J K Q, .k6 B D E J K S, .k6 B D E J L Q, .k6 B D E J M O, .k6 B D E J M Q, .k6 B D E J O Q, .k6 B D E J O S, .k6 B D E J Q R,
  .k6 B D E J Q S, .k6 B D E J Q T, .k6 B D E J R S, .k6 B D E J S T, .k6 B D E K M O, .k6 B D E K Q T, .k6 B D E K R S, .k6 B D E O R S,
  .k6 B D E O S T, .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D F G I J, .k6 B D F G I K, .k6 B D F G I M, .k6 B D F G L M, .k6 B D F I J O,
  .k6 B D F I J Q, .k6 B D F I J R, .k6 B D F I J S, .k6 B D F I J T, .k6 B D F I K O, .k6 B D F I K Q, .k6 B D F I K S, .k6 B D F I M O
]
private def sp32 : List (OrigSpec) := [
  .k6 B D F I M Q, .k6 B D F I Q S, .k6 B D F I Q T, .k6 B D F I R S, .k6 B D F J M O, .k6 B D F J O Q, .k6 B D F J O S, .k6 B D F J O T,
  .k6 B D F J Q S, .k6 B D F J Q T, .k6 B D F J R S, .k6 B D F J S T, .k6 B D F K M O, .k6 B D F K O Q, .k6 B D F K O S, .k6 B D F K Q S,
  .k6 B D F K Q T, .k6 B D F L M Q, .k6 B D F O R S, .k6 B D F O S T, .k6 B D F Q R S, .k6 B D G I M O, .k6 B D G I O Q, .k6 B D G I Q S,
  .k6 B D I K Q T, .k6 B D J K M O, .k6 B D J K Q S, .k6 B D J K Q T, .k6 B D J Q R S, .k6 B E F G I J, .k6 B E F I K O, .k6 B E F I K Q
]
private def sp33 : List (OrigSpec) := [
  .k6 B E F K M O, .k6 B E F K Q T, .k6 B E I K Q T, .k6 B E I K R S, .k6 B E I L M Q, .k6 B E I M O Q, .k6 B E I M Q S, .k6 B E J K M O,
  .k6 B E J K O Q, .k6 B E J K Q S, .k6 B E J K Q T, .k6 B E J K R S, .k6 B E J Q R S, .k6 B E J Q S T, .k6 B E O Q R S, .k6 B E Q R S T,
  .k6 B F G I J Q, .k6 B F G I J T, .k6 B F G I O Q, .k6 B F G I Q S, .k6 B F I K Q T, .k6 B F I K R S, .k6 B F I M O Q, .k6 B F K M R S,
  .k6 B J K M O Q, .k6 B J K M O R, .k6 B J K M O S, .k6 B J K M Q S, .k6 B J K M R S, .k6 B J K O S T, .k6 B J K Q S T, .k6 B J M Q R S
]
private def sp34 : List (OrigSpec) := [
  .k6 B J O Q R S, .k6 B J Q R S T, .k6 B K M O R S, .k6 D E F G I K, .k6 D E J K M R, .k6 D E J O Q R, .k6 D F G I J O, .k6 D F G I J Q,
  .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K Q, .k6 D F G I Q T, .k6 D F I K M O, .k6 D F I K Q S, .k6 D F I K Q T,
  .k6 D F I K R S, .k6 D F J Q R S, .k6 D F M O S T, .k6 D F Q R S T, .k6 D G I J Q T, .k6 D G I M O Q, .k6 D I K M O R, .k6 D J K M O Q,
  .k6 D J Q R S T, .k6 D K M O S T, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K Q
]
private def sp35 : List (OrigSpec) := [
  .k6 E F G I K R, .k6 E F G I M O, .k6 E F G I M Q, .k6 E F G I M R, .k6 E F G I O Q, .k6 E F G I Q S, .k6 E F G I R S, .k6 E F G K M O,
  .k6 E F G K O Q, .k6 E F G K R S, .k6 E F I J O S, .k6 E F I K M O, .k6 E F I K Q S, .k6 E F I K Q T, .k6 E F I K R S, .k6 E F I K S T,
  .k6 E F I L M Q, .k6 E F I M O Q, .k6 E F I M O R, .k6 E F I M O S, .k6 E F I M Q S, .k6 E F K M O Q, .k6 E F K M O S, .k6 E F K O S T,
  .k6 E F K Q S T, .k6 E F O Q R S, .k6 E F Q R S T, .k6 E G I K M O, .k6 E G I L O S, .k6 E G I M O Q, .k6 E G K M O Q, .k6 E G Q R S T
]
private def sp36 : List (OrigSpec) := [
  .k6 E I K M O Q, .k6 E I K M O R, .k6 E I K M O S, .k6 E I K Q S T, .k6 E I M Q R S, .k6 E I Q R S T, .k6 E J K M O Q, .k6 E J K M O R,
  .k6 E J K M O S, .k6 E J K M Q S, .k6 E J K M R S, .k6 E J K O R S, .k6 E J K O S T, .k6 E J K Q S T, .k6 E J K R S T, .k6 E J O Q R S,
  .k6 E J Q R S T, .k6 E K M O R S, .k6 E K M R S T, .k6 F G I J M O, .k6 F G I J M Q, .k6 F G I J Q S, .k6 F G I J Q T, .k6 F G I J R S,
  .k6 F G I K M O, .k6 F G I K Q S, .k6 F G I K Q T, .k6 F G I K S T, .k6 F G I L R S, .k6 F G I M O Q, .k6 F G I M O R, .k6 F G I M O S
]
private def sp37 : List (OrigSpec) := [
  .k6 F G I M R S, .k6 F G K M O Q, .k6 F G M O R S, .k6 F I K M O S, .k6 F I K M R S, .k6 F I K Q S T, .k6 F J Q R S T, .k6 F K M O S T,
  .k6 I J Q R S T, .k6 I K O R S T, .k6 I M Q R S T, .k6 J K M O Q S, .k6 J K M O Q T, .k6 J K M O R S, .k6 J K M O R T, .k6 J K M O S T,
  .k6 J K M Q R S, .k6 J K M Q S T, .k6 J K M R S T, .k6 J K O Q R S, .k6 J K O R S T, .k6 K L O R S T, .k6 K M O Q R S, .k6 K M O R S T,
  .k6 K M Q R S T, .j44 A G B F D E, .j44 A G E F B D, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B F D E, .j44 A I B F D G, .j44 A I E F B D
]
private def sp38 : List (OrigSpec) := [
  .j44 A J B D F I, .j44 A J B D G I, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B E G I, .j44 A J D E G I, .j35 A J B B D E, .j35 A J B D E F,
  .j35 A J B D E I, .j35 A J B D F I, .j35 A J B F G I, .j35 A J E B D F, .j35 A J E B D G, .j35 A J E B D I, .j35 A J E D F I, .j44 A K B D G I,
  .j35 A K J B D E, .j35 A K J B D F, .j35 A K J B D G, .j35 A K J B D I, .j35 A K J B E I, .j35 A K J D G I, .j35 A K J E F I, .j44 A L J K B D,
  .j44 A M B E D G, .j44 A M B I D E, .j44 A M E I B D, .j35 A M K B D E, .j35 A M K B E I, .j35 A O B B D E, .j35 A O B D E I, .j35 A O B D E J
]
private def sp39 : List (OrigSpec) := [
  .j35 A O E B D J, .j35 A O E F I M, .j35 A O J B D E, .j35 A O J B D F, .j35 A O J B E K, .j35 A O J B F K, .j35 A O J D E I, .j35 A O J E F K,
  .j35 A O J J K M, .j35 A Q D G I J, .j35 A Q E G I J, .j35 A Q J B D E, .j35 A Q J B D F, .j35 A Q J B E K, .j35 A Q J B F K, .j35 A Q J B I K,
  .j35 A Q J D I K, .j35 A Q J E F K, .j35 A Q J E I K, .j35 A Q O B J K, .j44 A R J O O Q, .j44 B I E F D E, .j44 B I E F D G, .j35 B J D F G I,
  .j35 B J E D F I, .j35 B J E D G I, .j35 B J E F G I, .j35 B K J D E F, .j35 B K J D E G, .j35 B K J D E I, .j35 B K J D E J, .j35 B K J D F I
]
private def sp40 : List (OrigSpec) := [
  .j35 B K J D G I, .j35 B K J E F I, .j35 B K J F G I, .j44 B L E I D F, .j44 B L E I D G, .j44 B L F G D F, .j44 B L J K D E, .j44 B L J K D F,
  .j44 B L J K D G, .j44 B L J K E G, .j44 B L J K F G, .j35 B L J D E G, .j44 B M E F D I, .j44 B M E I D G, .j44 B M E I D L, .j44 B M E K D G,
  .j44 B M E K D I, .j44 B M F I D G, .j44 B M F K D G, .j44 B M F K D I, .j44 B M F K D L, .j44 B M I K D E, .j44 B M J K D G, .j44 B M J K D I,
  .j44 B M J K E F, .j44 B M J K F G, .j35 B M J D E G, .j35 B M K D E F, .j35 B M K F G I, .j35 B O E D F J, .j35 B O E D K M, .j35 B O E F I M
]
private def sp41 : List (OrigSpec) := [
  .j35 B O E J K M, .j35 B O J D E F, .j35 B O J D E I, .j35 B O J D E K, .j35 B O J D F K, .j35 B O J D G I, .j35 B O J D G K, .j35 B O J D K M,
  .j35 B O J E F K, .j35 B O J E I K, .j35 B O J E I M, .j35 B O J J K M, .j44 B Q D F I J, .j35 B Q E D F J, .j35 B Q E D I K, .j35 B Q J D E F,
  .j35 B Q J D E I, .j35 B Q J D E K, .j35 B Q J D E O, .j35 B Q J D F I, .j35 B Q J D F J, .j35 B Q J D F K, .j35 B Q J D F M, .j35 B Q J D G I,
  .j35 B Q J D G K, .j35 B Q J D G O, .j35 B Q J D I K, .j35 B Q J E F K, .j35 B Q J E I K, .j35 B Q J E J K, .j35 B Q J E M O, .j35 B Q J F I K
]
private def sp42 : List (OrigSpec) := [
  .j35 B Q J F I M, .j35 B Q J I M O, .j35 B Q J K M O, .j35 B Q O D E J, .j35 B Q O D F J, .j35 B Q O D F K, .j35 B Q O D F M, .j35 B Q O D I K,
  .j35 B Q O D I M, .j35 B Q O E F K, .j35 B Q O E J K, .j35 B Q O F J M, .j35 B Q O J K M, .j44 B R J O O Q, .j35 B R Q E I M, .j44 D I E F F G,
  .j35 D J E F G I, .j44 D K E J G I, .j44 D K F I G I, .j44 D K I J F I, .j35 D K J F G I, .j44 D L E K F G, .j44 D L J K F G, .j44 D L J K F I,
  .j44 D L J K G I, .j44 D M E F G I, .j44 D M E G F L, .j44 D M E I F G, .j44 D M E I F L, .j44 D M E I G L, .j44 D M E J G L, .j44 D M E K F G
]
private def sp43 : List (OrigSpec) := [
  .j44 D M E K F I, .j44 D M E K F L, .j44 D M E K G I, .j44 D M E K G L, .j44 D M E K I L, .j44 D M F I G L, .j44 D M F I I L, .j44 D M F K G I,
  .j44 D M F K G L, .j44 D M F K I L, .j44 D M I K G L, .j44 D M J K F L, .j44 D M J K G L, .j44 D M J K I L, .j44 D O E F I M, .j44 D O E I G L,
  .j44 D O E J I M, .j44 D O E M F L, .j44 D O F I G L, .j44 D O F K G L, .j44 D O I M F I, .j44 D O I M F L, .j44 D O J K G L, .j35 D O E F I K,
  .j35 D O E F I M, .j35 D O E F K M, .j35 D O E G I M, .j35 D O E I K M, .j35 D O E J K M, .j44 D Q E F F K, .j44 D Q E M F K, .j44 D Q E M I K
]
private def sp44 : List (OrigSpec) := [
  .j44 D Q E M I L, .j44 D Q E O F K, .j44 D Q E O G L, .j44 D Q E O G M, .j44 D Q E O I K, .j44 D Q E O I L, .j44 D Q F O I M, .j44 D Q J O I L,
  .j35 D Q E F I J, .j35 D Q E F I K, .j35 D Q E F I M, .j35 D Q E G I J, .j35 D Q E I L M, .j35 D Q J F G I, .j35 D Q J F I K, .j35 D Q J F L M,
  .j35 D Q J G L M, .j35 D Q J I M O, .j35 D Q J K M O, .j44 D R E O G L, .j44 D R E Q G M, .j44 D R E Q I M, .j44 D R E Q L M, .j44 D R E Q M O,
  .j44 D R F I G M, .j44 D R F I G O, .j44 D R F K G M, .j44 D R F K G O, .j44 D R F M G L, .j44 D R F Q I M, .j44 D R G K F M, .j44 D R G K F O
]
private def sp45 : List (OrigSpec) := [
  .j44 D R I K F O, .j44 D R I K G M, .j44 D R I K G O, .j44 D R I M F L, .j44 D R I M G O, .j44 D R J K G L, .j44 D R K M F L, .j44 D R K M G L,
  .j35 D R Q I L M, .j35 D S E F K Q, .j35 D S E G I J, .j35 D S E I K Q, .j35 D S E I K R, .j35 D S E J K Q, .j35 D S O I M Q, .j44 D T E F F J,
  .j44 E K I J F I, .j35 E K J F G I, .j44 E L I K F G, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K I K, .j35 E L K F G I, .j44 E M F I G L,
  .j44 E M F I I L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M I K F G, .j44 E M I K F L, .j44 E M I K G L, .j44 E M J K F G
]
private def sp46 : List (OrigSpec) := [
  .j44 E M J K F I, .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M J F G I, .j35 E M J F I K, .j35 E M K F G L,
  .j44 E O F M G L, .j44 E O I K F L, .j44 E O I M G L, .j44 E O J K F G, .j44 E O J K F I, .j35 E O F J K M, .j35 E O J F G I, .j35 E O J F G K,
  .j35 E O J F G M, .j35 E O J F I K, .j35 E O J F I M, .j35 E O J F K M, .j35 E O J G I M, .j35 E O J G K M, .j35 E O J I K M, .j35 E O J J K M,
  .j35 E O M I K M, .j35 E O M J K M, .j44 E Q F M G I, .j44 E Q F M I L, .j44 E Q F O G I, .j44 E Q F O G L, .j44 E Q F O G M, .j44 E Q F O I K
]
private def sp47 : List (OrigSpec) := [
  .j44 E Q F O I L, .j44 E Q I M F G, .j44 E Q I M F K, .j44 E Q I M F L, .j44 E Q I M G K, .j44 E Q I M G L, .j44 E Q I O F G, .j44 E Q I O F L,
  .j44 E Q I O G L, .j44 E Q J M F I, .j44 E Q J M F K, .j44 E Q J M I K, .j44 E Q J M I L, .j44 E Q J O F G, .j44 E Q J O F I, .j44 E Q J O F K,
  .j44 E Q J O F L, .j44 E Q J O G L, .j44 E Q J O I K, .j44 E Q J O I L, .j44 E Q J O I M, .j44 E Q K M F I, .j44 E Q K O F I, .j44 E Q K O F K,
  .j35 E Q F G K O, .j35 E Q J F G I, .j35 E Q J F G K, .j35 E Q J F G M, .j35 E Q J F G O, .j35 E Q J F I K, .j35 E Q J F I M, .j35 E Q J F I O
]
private def sp48 : List (OrigSpec) := [
  .j35 E Q J F K M, .j35 E Q J F K O, .j35 E Q J F L M, .j35 E Q J F M O, .j35 E Q J G I J, .j35 E Q J G I K, .j35 E Q J G I M, .j35 E Q J G I O,
  .j35 E Q J G K M, .j35 E Q J G L M, .j35 E Q J G M O, .j35 E Q J I K O, .j35 E Q J I L M, .j35 E Q J I L O, .j35 E Q J I M O, .j35 E Q J K M O,
  .j35 E Q O F G I, .j35 E Q O F I K, .j35 E Q O F I M, .j35 E Q O F K M, .j35 E Q O G I K, .j35 E Q O I K M, .j35 E Q O I M O, .j35 E Q O J K M,
  .j44 E R F K G M, .j44 E R F Q G M, .j44 E R F Q I K, .j44 E R F Q I L, .j44 E R F Q I M, .j44 E R F Q L M, .j44 E R I K G M, .j44 E R I K G O
]
private def sp49 : List (OrigSpec) := [
  .j44 E R I M F L, .j44 E R I M G L, .j44 E R I Q G I, .j44 E R I Q G M, .j44 E R I Q L M, .j44 E R I Q M O, .j44 E R J O F G, .j44 E R J O F I,
  .j44 E R J O G M, .j44 E R J O I M, .j44 E R J Q F J, .j44 E R J Q G M, .j44 E R J Q I L, .j44 E R J Q K M, .j44 E R J Q L O, .j44 E R K M G L,
  .j44 E R K O F I, .j44 E R K O O Q, .j44 E R K Q F I, .j44 E R K Q G O, .j44 E R K Q I K, .j44 E R K Q I O, .j35 E R I F G K, .j35 E R J F G I,
  .j35 E R J F G K, .j35 E R J F I K, .j35 E R J F I M, .j35 E R J I L M, .j35 E R J K M O, .j35 E R Q F I K, .j35 E R Q F I M, .j35 E R Q I L M
]
private def sp50 : List (OrigSpec) := [
  .j35 E R Q K M O, .j35 E S J F G Q, .j35 E S J F I M, .j35 E S J F I R, .j35 E S J F J O, .j35 E S J F J R, .j35 E S J F K Q, .j35 E S J F K R,
  .j35 E S J F M R, .j35 E S J F O R, .j35 E S J G K Q, .j35 E S J G K R, .j35 E S J G M R, .j35 E S J G Q R, .j35 E S J I K O, .j35 E S J I K Q,
  .j35 E S J I K R, .j35 E S J I M O, .j35 E S J I M Q, .j35 E S J I M R, .j35 E S J I Q R, .j35 E S J K M O, .j35 E S J K M R, .j35 E S J L M R,
  .j35 E S J M Q R, .j35 E S J O Q R, .j35 E S O F J M, .j35 E S O F K Q, .j35 E S O F M R, .j35 E S O I K R, .j35 E S O I M Q, .j35 E S O I M R
]
private def sp51 : List (OrigSpec) := [
  .j35 E S O I Q R, .j35 E S O J K M, .j35 E S O J K Q, .j35 E S O J K R, .j35 E S O J M Q, .j35 E S O J M R, .j35 E S O M Q R, .j35 E S Q F G I,
  .j35 E S Q F I R, .j35 E S Q G I J, .j35 E S Q I K R, .j35 E S Q J K R, .j35 E T J F I J, .j35 E T J F K Q, .j35 E T J G I J, .j35 E T J G K Q,
  .j35 E T J I K Q, .j35 E T J I Q S, .j35 E T J K O S, .j35 E T J K Q S, .j35 E T J M O S, .j35 E T J Q R S, .j35 E T O J K S, .j35 E T O J M S,
  .j35 E T O J Q S, .j35 E T O M Q S, .j35 E T Q F K Q, .j35 E T Q J K Q, .j35 E T Q J R S, .j35 E T S F K Q, .j35 E T S I K Q, .j35 E T S I K R
]
private def sp52 : List (OrigSpec) := [
  .j35 E T S J K Q, .j35 E T S J K R, .j35 E T S J Q R, .j44 F L J K G I, .j44 F L J K G K, .j44 F L J K I K, .j44 F M G K G I, .j44 F M I K G I,
  .j44 F M I K G L, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L, .j44 F O I K G I, .j44 F O I K G L, .j44 F O I M G L, .j44 F O J K G I,
  .j44 F O J K I M, .j35 F O J G I K, .j35 F O J G I M, .j35 F O J G K M, .j35 F O J G L M, .j35 F O J I K M, .j44 F Q J K G I, .j44 F Q J K I K,
  .j44 F Q J K I M, .j44 F Q J M G K, .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J O G I, .j44 F Q J O G L, .j44 F Q J O I K, .j44 F Q J O I L
]
private def sp53 : List (OrigSpec) := [
  .j44 F Q J O I M, .j44 F Q J O K M, .j44 F Q K M G L, .j44 F Q K M I L, .j44 F Q K O G L, .j44 F Q K O I L, .j35 F Q J G I J, .j35 F Q J G I K,
  .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G K O, .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J G M O, .j35 F Q J I K M, .j35 F Q J I K O,
  .j35 F Q J I L M, .j35 F Q J I L O, .j35 F Q J I M O, .j35 F Q J K M O, .j35 F Q K G I J, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q O G I J,
  .j35 F Q O G I K, .j35 F Q O G I M, .j44 F R I K G L, .j44 F R I K G M, .j44 F R I K G O, .j44 F R I K L M, .j44 F R I K L O, .j44 F R I L G O
]
private def sp54 : List (OrigSpec) := [
  .j44 F R I M G L, .j44 F R I M G O, .j44 F R I Q G L, .j44 F R I Q G M, .j44 F R I Q L M, .j44 F R I Q L O, .j44 F R J K G L, .j44 F R J K G O,
  .j44 F R J K I M, .j44 F R J M G K, .j44 F R J M G L, .j44 F R J M I L, .j44 F R J O G L, .j44 F R J O I L, .j44 F R J Q G L, .j44 F R J Q G M,
  .j44 F R J Q I J, .j44 F R J Q I L, .j44 F R J Q I M, .j44 F R J Q I O, .j44 F R J Q L M, .j44 F R J Q M O, .j44 F R K M G L, .j44 F R K M I K,
  .j44 F R K M I L, .j44 F R K M O Q, .j44 F R K O G L, .j44 F R K O I K, .j44 F R K O I L, .j44 F R K Q G L, .j44 F R K Q G M, .j44 F R K Q G O
]
private def sp55 : List (OrigSpec) := [
  .j44 F R K Q I L, .j44 F R K Q I M, .j44 F R K Q L O, .j44 F R L M G I, .j44 F R L M G O, .j44 F R M O G L, .j44 F R M Q G L, .j35 F R J G L O,
  .j35 F R J I L M, .j35 F R J I M O, .j35 F R J K M O, .j35 F R K I L O, .j35 F R O G I J, .j35 F R Q G I J, .j35 F R Q I M O, .j44 F S I J L R,
  .j44 F S I K L R, .j44 F S J K I M, .j44 F S J K I R, .j44 F S J O I Q, .j44 F S J O L R, .j44 F S J Q I R, .j44 F S K O I R, .j44 F S K O L R,
  .j44 F S K Q I R, .j44 F S K Q L R, .j44 F S M O I R, .j44 F S M Q I R, .j35 F S J G I J, .j35 F S J G I Q, .j35 F S J G K Q, .j35 F S J G K R
]
private def sp56 : List (OrigSpec) := [
  .j35 F S J G L M, .j35 F S J G M R, .j35 F S J G Q R, .j35 F S J I K Q, .j35 F S J I K R, .j35 F S J I L R, .j35 F S J I M O, .j35 F S J I M Q,
  .j35 F S J I M R, .j35 F S J I Q R, .j35 F S J K M O, .j35 F S J K M R, .j35 F S J M O R, .j35 F S J M Q R, .j35 F S J O Q R, .j35 F S O I K Q,
  .j35 F S O I L R, .j35 F S O I M R, .j35 F T J G I J, .j35 F T J I K Q, .j35 F T J I Q S, .j35 F T J K O S, .j35 F T J K Q S, .j35 F T J K R S,
  .j35 F T J Q R S, .j44 G M I K K L, .j44 G O L M I J, .j44 G R I K L M, .j44 G R I K L O, .j44 G R I K M O, .j44 G R I Q L M, .j44 G R I Q L O
]
private def sp57 : List (OrigSpec) := [
  .j44 G R I Q M O, .j44 G R J K L O, .j44 G R K M I J, .j44 G R K Q L M, .j44 G R K Q L O, .j44 G R K Q M O, .j44 G R L M I J, .j44 G S I O M Q,
  .j44 G S I Q M R, .j44 G S J Q M R, .j44 G S K O L R, .j44 G S K O M R, .j44 G S K O O R, .j44 G S K O Q R, .j44 G S K Q L R, .j44 G S K Q M R,
  .j44 G T K Q O R, .j44 G T O Q R S, .j44 G T Q S O R, .j44 I O J K K M, .j44 I O J M K M, .j44 I Q J K M O, .j44 I Q J O K M, .j44 I Q J O L M,
  .j35 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K M O, .j44 I R J Q L M, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R J Q O Q
]
private def sp58 : List (OrigSpec) := [
  .j44 I R K M M Q, .j44 I R K Q L M, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I R M Q L O, .j35 I R J K M O, .j44 I S J K K R, .j44 I S J K L O,
  .j44 I S J K M O, .j44 I S J M L R, .j44 I S J O L R, .j44 I S J O M Q, .j44 I S J O M R, .j44 I S J Q K R, .j44 I S J Q L O, .j44 I S J Q L R,
  .j44 I S J Q M R, .j44 I S J R L O, .j44 I S J R M O, .j44 I S K M L R, .j44 I S K O L Q, .j44 I S K O L R, .j44 I S K Q L R, .j44 I S K Q M R,
  .j44 I S K Q O R, .j44 I S K Q Q R, .j44 I S K R L O, .j44 I S M O L Q, .j44 I S M O L R, .j44 I S M Q L R, .j44 I S O Q L R, .j35 I S J K M O
]
private def sp59 : List (OrigSpec) := [
  .j35 I S J K M R, .j35 I S J L M Q, .j35 I S J L M R, .j35 I S J L O R, .j35 I S J M Q R, .j35 I S J O Q R, .j35 I S K L M Q, .j44 I T J K K Q,
  .j44 I T J Q R S, .j44 I T J S K Q, .j44 I T J S K R, .j44 I T J S M R, .j44 I T J S O R, .j44 I T J S Q R, .j44 I T K Q L R, .j44 I T K Q M Q,
  .j44 I T K Q M R, .j44 I T K Q O R, .j44 I T K Q R S, .j44 I T M O R S, .j44 I T O Q R S, .j44 I T Q S O R, .j44 I T R S M O, .j35 I T J K O S,
  .j35 I T J K Q S, .j35 I T J L O S, .j35 I T J M O Q, .j35 I T J M O S, .j35 I T J M R S, .j35 I T J O R S, .j35 I T J Q R S, .j35 J Q O K M O
]
private def sp60 : List (OrigSpec) := [
  .j35 J R Q K M O, .j35 J S O K M O, .j35 J S O K M Q, .j35 J S O K M R, .j35 J S O M Q R, .j35 J S Q K M O, .j35 J S Q K M R, .j35 J S Q L M R,
  .j35 J S Q L O R, .j35 J S Q O Q R, .j35 J S R K M O, .j44 J T Q S M O, .j44 J T R S K Q, .j44 J T R S Q R, .j35 J T O K Q S, .j35 J T O M Q S,
  .j35 J T Q K M O, .j35 J T Q K O S, .j35 J T Q K R S, .j35 J T Q O R S, .j35 J T S K M O, .j35 J T S K M R, .j35 J T S K O R, .j35 J T S M Q R,
  .j35 J T S O Q R, .j35 J T S Q R S, .j44 K S M Q L R, .j35 K S M L Q R, .j35 K S Q L O R, .j35 K S Q L Q R, .j35 K S Q M O R, .j35 K S Q M Q R
]
private def sp61 : List (OrigSpec) := [
  .j35 K S Q O Q R, .j44 K T O S L R, .j44 K T Q R M O, .j44 K T Q S L R, .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S M O, .j35 K T Q L R S,
  .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T S M O R, .j44 L T O Q R S, .j44 M T Q S O R, .j44 M T R S O R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))) (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.leaf sp53)))) (.node (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))) (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.leaf sp61))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q T,N M O R,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D T R,k A A F,k D M R,k F O L,k E D F,k I L I,k I L J,k E A T,k J K J,k F I O,k J B T,k D E J,k E R R]), ([P K Q T,P D G I,P B D G,P A B J,N F J T,P F I K],[k A A K,k A A Q,k J D A,k D S R,k E A E,k E L D,k G A R]),
  ([N G I O,P B D G,P O R S,P R S T,P D E F,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B E Q,k D R Q,k D T R,k A A F,k D J G,k D M R,k A A E,k D S R,k B E O,k E R J,k A F M,k E R M,k E R R,k E F T,k D M F,k E S R,k J B T,k B K M,k J K M,k B K L,k D K L,k D O L,k I O Q,k E S B,k B R R,k F R F,k J O S,k J O K,k D Q T,k E A D,k E L A,k G A R]), ([P G I O,P D E F,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B E Q,k D T R,k A A F,k A D O,k D M R,k I L A,k I L Q,k A A E,k F Q F,k B E O,k F A A,k E R M,k F Q B,k E F T,k B O D,k B B A,k I O I,k B K M,k I Q A,k D G S,k B I A,k B K L,k E B D,k I O J,k I L I,k D O R,k F F G,k G A K,k G A L,k G Q I,k D F J]),
  ([N B J K,P D E F,P R S T,P O R S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J Q A,k A A F,k G A K,k G B E,k A A D,k D M R,k A A E,k F Q F,k E R M,k E F T,k E D F,k I Q A,k G Q J,k A G F,k J O T,k B Q Q]), ([P D E F,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J Q A,k J Q B,k D T R,k A A F,k A D O,k A A D,k D J G,k A A E,k F Q F,k D S R,k F A A,k A F M,k E F T,k E D F,k E S R,k F F G,k G R A,k I L J,k J O T,k A I O,k B Q Q,k A I M]),
  ([P A B J,P B J K,P R S T,P O R S],[k A A G,k A A K,k A A M,k A A O,k A A Q,k A A F,k A A E,k E K S,k D S R,k E F T,k D S L,k E L D,k B K L,k J O K,k E L A,k D S Q]), ([P B J K,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J Q D,k J Q E,k D T R,k A A F,k B T O,k A A E,k F Q F,k D S R,k A B K,k E F T,k D T D,k E D F,k B K M,k F F G,k B K L,k I L J,k B R J,k D E J,k G A J,k F D M,k A B J,k B R G,k G Q S,k F E G,k F E J,k D S Q,k J O K]),
  ([N D F G,P I K O,P E F G,P R S T,P O R S,P D E J,P G O Q,N G O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k B E L,k D I I,k D T R,k B Q G,k I A L,k F I J,k F I K,k B Q F,k A I B,k E T I,k E F A,k E T T,k J J G,k J M A,k E T D,k I J F,k I E E,k B D J,k D I K]), ([P B F G,N J K M,P R S T,P O R S,P E F G,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J Q F,k D Q E,k D T S,k E E K,k E E M,k B E Q,k A A F,k I L I,k A A E,k F Q F,k B R L,k G A T,k G D I,k F E S,k G A F,k G A J,k F Q G,k B E O,k E F T,k D T D,k E A D,k J K M,k A B B,k A B I,k D R M,k E B D,k B K L,k B E J,k B I A,k E O F,k E O Q,k F E T,k G J K,k D G J,k B D G,k B D F,k J Q G,k F A A,k B Q K,k E G R,k E I D,k D F S,k I B K]),
  ([P D E J,N J K M,P R S T,P O R S,N K O R,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q B,k J Q F,k J Q I,k B E T,k D T S,k E E K,k A A F,k I L I,k A A E,k F Q F,k B O T,k G A O,k G B E,k B E S,k F I O,k E F T,k E D F,k G O S,k G Q Q,k B B D,k B K L,k G R A,k E A D,k D D Q,k D D O,k A G F,k J K F,k B E J,k F J G,k J E L,k D D S,k J Q G,k I A L,k A E D,k E I D,k B Q Q]), ([N J K M,N F G L,P R S T,P O R S,N K O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k J Q D,k D T S,k E E K,k E E M,k A A F,k D J G,k I L I,k A A E,k D E J,k F Q G,k E F T,k F I O,k J Q J,k E B D,k B K L,k J K M,k D G J,k G G R,k B I A,k E O Q,k F E G,k A I O,k D A E,k F J B,k A I M,k F R K,k D K L,k B Q Q,k G A I]),
  ([N D F G,P D E J,P O R S,P R S T,P I K O,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q B,k J Q F,k F O I,k B E Q,k D T R,k A A F,k I L A,k A A E,k B O T,k G A O,k J Q J,k B E O,k E O K,k F I J,k F I K,k F I O,k E F T,k G Q A,k B B A,k E F A,k J K F,k B K M,k F O L,k J F G,k B S F,k D G S,k E T D,k B K L,k A B Q,k G R Q,k J E L,k J E M,k J Q G,k D I J,k B E J,k J E S,k A S F,k D I K,k G Q L,k I E E,k I B K,k J M A,k E M L]), ([P F G M,P I M R,P R S T,P O R S,P D E J,P I K O,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J Q L,k D T R,k A A F,k A A E,k F G E,k F G F,k E F T,k E F A,k B K M,k J F G,k E T D,k B K L,k G Q L,k E S J,k I B K,k G I K,k E T I,k I E I,k J M A]),
  ([P E J Q,N D E G,P G M R,N B D F,P O R S,P R S T,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D T R,k A A F,k E I D,k E T I,k A A E,k F Q F,k B Q I,k B Q K,k J M A,k D T D,k F G E,k G I J,k E F A,k I E G,k E T D]), ([N F G L,N K Q T,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J O K,k J Q D,k B E Q,k D Q D,k D T R,k A R I,k A A F,k A A E,k F Q F,k J Q K,k D E J,k B E O,k D E O,k E F T,k D T D,k F I K,k A K J,k B K M,k F L E,k J F G,k E S B,k B K L,k D G J,k G O S,k B B F,k E A A,k E A D,k F O T,k J Q L,k E B F,k F A A,k J Q M,k D R L,k D R O,k J Q O,k I B J,k I B K,k G I J,k D F S,k B Q K,k E G R])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N E J Q,N K O R,N B J K,N K Q T,P R S T,P G L M,N D E F,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D E I,k D E F,k D T R,k A A F,k A T K,k I L A,k I L J,k A A E,k A Q J,k J O F,k A T J,k E F T,k G Q A,k E A O,k D F A,k B K M,k E Q Q,k F I F,k I B Q,k A F J,k B R M,k B K L,k G I E,k D F J,k I A S,k I B B,k I S J,k I S L,k J F G,k D K T,k D E O,k I L G,k G J A,k I A M,k E M Q,k F R R,k J J T,k I E R,k B Q I,k D J F,k G A Q]), ([N D F I,N M O T,P R S T,P E F I,N F I R,P D G L,P G L M],[k A A G,k A A M,k D J F,k G J D,k A A F,k A A E,k J K A,k E F T,k F J S]),
  ([N K Q T,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O K,k J Q D,k J Q F,k J Q Q,k D R Q,k E E G,k A A F,k D J G,k I L A,k A A E,k F Q F,k J O F,k E F T,k E D F,k E A O,k I L J,k J Q R,k F I F,k F L E,k J K Q,k G I E,k D G J,k E I D,k E T D,k E T I,k B Q I,k J L R,k J M A,k F B D,k I R L,k I R M,k D K T,k D E O,k I E F,k J Q S,k F A G,k G A Q,k J F G,k I L G]), ([N D E J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J Q T,k D G J,k D T R,k A A F,k B T O,k D J G,k A A E,k F Q F,k D S R,k G G R,k E F T,k B O D,k E D F,k E O S,k F E J,k F L E,k A D A,k I L I,k I L J,k E B D,k A I O,k B S R,k D A E,k B I A,k A I M,k F I O,k F R K,k F J B,k J K M,k B Q Q,k D K L,k G A I]),
  ([P E F G,N D F G,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k J Q F,k J R A,k D T R,k G A O,k J Q L,k F I O,k G O S,k J K M,k B B G,k E A D,k B D G,k F Q B,k B D F,k G R K,k D I I]), ([N D G L,N F K Q,P R S T,P F G L,N O Q T,N G L R,N L O R],[k D K T,k D K S,k J O M,k I Q E]),
  ([P L R S,N D F I,P I L O,N F J Q,N I M O,N M O S,N O Q T,P R S T],[k J I L,k J O M,k D I T,k I O S]), ([P B D F,N K O R,P R S T,N E J Q,N O Q T,N D E F,N M O S,P A D E,P G L M,P F G L,N L O R,P K Q T,N B J K],[k A A A,k A A B,k A A G,k A A K,k A A O,k F A E,k B L Q,k D E G,k D T R,k A A F,k A T K,k D J G,k I L A,k A F F,k B L R,k B J B,k E G B,k A T J,k E A L,k D F J,k B J F,k I B Q,k D F A,k I B B,k F B I,k I A S,k J F G,k D J M,k I S J,k I L G,k F B R,k G A Q,k I S K,k J R D,k B G F,k G J A,k G J D,k D J D,k E M Q,k I O T,k J R E,k E A O,k I S L,k D E O,k I A Q,k I E R,k J K B,k D J F]),
  ([N D F G,P O R S,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J Q D,k J Q F,k J Q T,k J R A,k J R B,k E E E,k A A F,k A T K,k A A E,k F Q F,k D S R,k B R M,k D E J,k F Q D,k A T J,k E F T,k E D F,k B J G,k G B J,k D F A,k B K M,k J O R,k I L J,k B J F,k B K L,k B I S,k E Q Q,k F O Q,k E M L,k F Q B,k I A S,k I B Q,k J R F,k I S J,k A E B,k B Q I,k D A T,k F R R,k G J A]), ([N E I K,N B D F,N D E L,P F L M,N I K M],[k A A A,k A A B,k A A J,k D F T,k G Q M,k D Q D,k A G A,k E G R,k B Q K]),
  ([P O R S,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J Q F,k J Q T,k J R A,k J R G,k D T R,k A A F,k A A E,k F Q F,k D S R,k G B E,k A D T,k F A A,k F G F,k E F T,k D T D,k B J G,k F D K,k J F G,k B J F,k G I B,k J R I,k E T I,k B B F,k E A E,k G A M,k E A T,k I J R,k I B O,k E I F,k G I L,k B Q K]), ([P K Q T,P E F M,N I Q R,N O R S,N M Q R,P D F L,N D E G,P M O Q,P E F G,P D E J,P E K Q,N I J Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A A F,k E T M,k D S R,k A G S,k B J G,k G Q A,k B J F,k D R G,k E T I,k I A I,k I B A,k I B Q,k G I S,k B A G,k D T G,k D T K,k I B I,k J D Q,k D F L]),
  ([N M O S,N I J Q,P M O R,P R S T,N D E I,P D F L,N G I M],[k A A G,k A A M,k E B A,k A A F,k A A E,k J F O,k D T E,k B O E,k F L R,k G I L,k I B O]), ([N A B D,N D E I,P R S T,P O S T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k A A T,k B Q I,k B Q J,k B Q K,k B Q L,k D T R,k A A F,k A D L,k A A E,k D S R,k A I G,k F G F,k F G G,k F G J,k G G R,k E G D,k A B F,k E F T,k A G D,k J K O,k E S R,k B K R,k J G D,k A F I,k D G I,k B L D,k G O S,k B B F,k E A E,k J R L,k A O K,k F G T,k J O I,k B T A,k J R K]),
  ([P E J Q,P K Q T,P A B D,P O S T,N B D F,N I J Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k D L I,k D T R,k A A F,k E I D,k I L A,k F L R,k D S R,k E G D,k D G J,k G G R,k E A J,k B K R,k J K R,k E O S,k I K K,k D A E,k B L D,k F R M,k E I R,k I L J,k B E D,k E D J,k E D O,k G L L,k J F M,k D B E]), ([N G I M,N I K Q,N D E I,P D F L,N E J K,P A B D,P O S T,P R S T,N I J Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k J R J,k D G J,k A A F,k A A S,k I L A,k E I F,k E G D,k E A J,k J G A,k J R L,k D G D,k E R G,k F O Q,k I K B,k F S K,k F S L,k G R B,k G J S,k D D J,k D T K,k J F T])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P K Q T,N I J Q,P D F L,P O S T,P R S T,N D E I,N B D F,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R M,k D R Q,k A A F,k D M R,k I L A,k A A E,k D S R,k A A S,k J R O,k A R D,k E F T,k A A R,k A Q J,k A K L,k I B Q,k B T E,k D G J,k E G Q,k A B S,k E I F,k D F J,k E O G,k I J R,k E A E,k J R Q,k G I B,k B B J,k G Q T,k A I L,k E Q Q,k G J A,k F R R]), ([N I J Q,P D F L,P R S T,N D E I,P O S T,N B D F,P E I K],[k A A G,k A A J,k A A K,k A A M,k A A O,k J R J,k J R M,k J R R,k A A F,k A A E,k J O I,k E G D,k E F T,k D T E,k J R L,k I L I,k E Q Q,k J K R,k F R R,k F L R,k G I S,k I B Q]),
  ([P I J Q,P A B D,P O S T,N B D F,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D A D,k D T R,k A A F,k A D L,k A T K,k I L A,k E Q O,k F E R,k F G F,k I Q B,k A T J,k J K R,k A E B,k D A E,k D B R,k D A R,k I L J,k G L K,k E D G,k E I R,k J O I,k I K J]), ([P M O S,P I M Q,P F L O,P E I K,P A B D,P O S T,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k J R J,k D R Q,k A A F,k A A S,k A D L,k I L A,k F O F,k F O Q,k J O I,k D S R,k B O G,k A A R,k E A J,k D B S,k J R T,k I L K,k J R O,k D B O,k A Q J,k I A O,k B T E,k D G J,k A B S,k E I F,k E O G,k I J L,k I J M,k I J R,k J K K,k I S T,k E A E,k E D O,k G I B,k I L O,k D A E]),
  ([N G I M,P A B D,P R S T,P E I K,P F L O,P O S T,N B D F],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k A A F,k A A E,k D S R,k E G D,k E F T,k B K R,k J R T,k B L D,k E B D,k J S A,k E B A,k J F O,k J G A,k E R F,k F L R,k F T K,k F T T,k A Q J,k I B O,k D G J,k F S J,k E I F,k D B L,k I K D,k G M F]), ([N D E I,N B D F,P E I K,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J R J,k J R M,k B E Q,k D R Q,k A A F,k A T K,k D M R,k I L A,k A A E,k B E O,k A R D,k E G D,k A T J,k E F T,k B B A,k A K L,k J R T,k D A M,k E G Q,k J R S,k D F K,k D A O,k F K O,k J S B,k I L E,k I L I,k A I K,k E Q Q,k J K R,k F R R,k F R T,k F L R,k D A R,k I B Q,k G I T]),
  ([N B D F,P E I K,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k J S D,k A M T,k D T R,k A D L,k D S R,k E G S,k E S K,k A G K,k G A D,k B Q I,k E A E,k E S R,k A K J,k G O S,k E S B,k A F I]), ([P D E K,N D E F,P I L R,P F I R,N B J Q,P B D F],[k A A J,k A A Q,k A F R,k G E S,k G F D,k I E T,k I S R,k D E O]),
  ([P G I M,N E K M,N A B D,P B D F,P R S T,P O S T,N I K M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k A R M,k I L F,k A A F,k B T O,k D E B,k I L A,k I L I,k A A E,k E G D,k A E G,k B I S,k F O Q,k E F T,k F F I,k F M O,k J K R,k B I R,k B M L,k B O F,k B R L,k G A Q,k B I G,k E Q J,k E R F,k F D L,k F F S,k B M R,k E L F,k B I M,k I O M,k I Q A,k G L T,k E A O,k D J F,k D L E,k D Q B,k G D J,k D F J,k G Q I,k G A K,k J S F,k A I E,k D G M,k G I T,k D G R,k B Q O,k B S J,k G F O,k G B Q,k F S G,k F T M]), ([N M O S,P E G I,P E I K,P R S T,N E J Q,P M O R,N A B D,N I J Q,N D E K,N G I M],[k A A A,k A A B,k A A G,k A A M,k A A Q,k A G M,k E B A,k B E Q,k A A F,k A A E,k D G M,k J F O,k J G A,k B E O,k E D G,k B O E,k A O J,k F F S,k I B D,k I B O,k F L D,k G F L,k D K D,k G I M,k B Q Q,k G B M,k G F F,k D L E,k J D R]),
  ([P I M O,P E F I,P B D F,P M O R,P M O S,P O S T],[k A A A,k A A B,k A A O,k A A Q,k J K K,k B E Q,k D R Q,k J O I,k J G A,k B E O,k F A K,k F J M,k D I L]), ([N D E F,N D E K,P E I K,N I J Q,P O S T,N E J Q,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A G M,k J R J,k J S E,k D R Q,k D T R,k E E D,k A A F,k I L A,k A A E,k D G M,k F A A,k E G D,k E A J,k E F T,k A O J,k A Q G,k A F F,k B K R,k F K S,k I B Q,k F L D,k D F J,k B L D,k A Q R,k J S G,k A I D,k E B D,k J S I,k B I A,k F O Q,k J O I,k I B F,k G R B,k I L K,k D G A,k D E O,k G Q R,k J S J,k B B T,k D J A,k D I E,k F A K,k G Q Q,k J K I,k D E J,k D G Q,k I L O,k E D O,k I E O,k J F T,k F F S,k F D T,k G F A,k G B A,k I R D,k D J S]),
  ([N I M O,N D F K,N O R S,N A B D,P I L O,N F J T,P O S T,P A B J,P F I K,P K M S,N G I M],[k A A O,k A A Q,k D K I,k E B A,k B K S,k J O I,k J D D,k J D A,k J O S,k J F T,k B Q Q,k E D O,k G K A]), ([N D E K,N E J Q,P R S T,P E I K,N A B D,N I J Q,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A G M,k J R J,k J S E,k J S K,k B E Q,k D T R,k A A F,k D M R,k I L A,k A A E,k A F Q,k A F T,k B E O,k E G D,k E R M,k E R O,k E R R,k E A J,k E F T,k A K T,k F K S,k I T J,k J B T,k I B Q,k D J K,k G Q K,k B S E,k J S G,k D G A,k F R F,k J S L,k J G A,k J K K,k I O F,k J S I,k D O D]),
  ([P I M O,P D E K,P R S T,P E I K,N E J Q,P M O R,N I J Q],[k A A J,k A A M,k A A Q,k J F O,k J G A,k F F S,k A O L,k G E S,k A O K]), ([N D E I,P K Q T,P D G I,N E F G,N A B D,N J K M,N E I O,N G M O,N O R S,N I K Q,N E I L],[k A A B,k A A K,k A A Q,k B S B,k D G A,k D M R,k D S R,k E A E,k J F T,k E D O,k B E A,k G J Q,k I L J,k B Q Q,k D E J,k G A R,k F R F,k E L D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N E J Q,N I J Q,N A B D,P O S T,P R S T,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k J S E,k J S M,k A M T,k D R Q,k D T R,k A A F,k D E B,k I L A,k D S R,k A G L,k E T L,k F A A,k E G D,k A E G,k E A J,k A Q J,k B K R,k F I E,k J S O,k B L D,k J S G,k B D A,k D K I,k D O I,k E B A,k E B D,k B B T,k E B J,k E S B,k F O Q,k J O I,k D I E,k G R B,k I L K,k E T M,k F D K,k G Q Q,k I F D,k G J M,k B Q T,k F D G,k J S Q,k E S M,k G A M,k A F D,k E L D,k F F S,k F R G,k B R M,k B R R,k E R J,k G R J,k D M J,k E D O,k J F M]), ([N I J Q,N A B D,P O S T,P R S T,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k J S E,k J S R,k D R Q,k D T R,k A A F,k D J G,k I L A,k D S R,k F L R,k E G D,k E A J,k J F O,k J K R,k I L I,k I L K,k B D A,k D K I,k E B A,k E B J,k J O I,k B J G,k B J F,k E T I,k F B I,k D G J,k I S A,k F E J,k G A G,k G A I,k D I S,k B Q Q,k J F M,k G J T,k E D O]),
  ([P I J Q,P B D F,P M O R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B F A,k B E Q,k D A D,k D R Q,k D T R,k A A F,k D M R,k I L A,k B E O,k E Q O,k F A G,k F I K,k I O E,k E A J,k J K R,k D I L,k E R M,k I L K,k D E J,k D E O,k I L J,k F J M,k E D G,k J O I]), ([P I K Q,P F I K,N D E F,P R S T,N F J R,N I J Q,P O S T,N F J Q,N F J T,N I K M],[k A A G,k A A M,k A A O,k J R J,k J D A,k B F R,k A A F,k A A E,k J O I,k I O G,k E G D,k E F T,k E B A,k I O T,k J F O,k D E Q,k F L R,k I A M]),
  ([N M O S,P B D F,P A B D,P M O Q,N G M O,N I M O],[k A A B,k A A G,k A A K,k A A O,k D L E,k E B A,k D J G,k I L A,k B D O,k I L I,k E J D,k B D Q,k E Q Q,k I Q A,k A J Q,k F R S,k F R T,k G J F,k D A R]), ([P E I K,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k J S E,k B E Q,k D R Q,k A A F,k D J G,k D M R,k I L A,k A A E,k D S R,k B E O,k E G D,k E A J,k E F T,k F K S,k J S T,k J S S,k E G O,k E I T,k E J D,k E J E,k E J G,k F R K,k D I L,k J T A,k J G A,k D J A,k A R J,k I O M,k J T B,k F O Q,k J O I,k I L K,k E O S,k D E O,k G Q R]),
  ([P B D F,P E F M,N I K M,N J K M,N E I K,N I Q R,P K Q T,N O R S,N I M O,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A O I,k D F T,k B F M,k D Q E,k D T S,k A A F,k I L I,k D Q K,k D S R,k A L G,k A F K,k F A A,k B D A,k B G K,k F J M,k B B T,k B G J,k D I E,k F A T,k G Q L,k B R M,k D E J,k F R G,k I L M,k E L D,k E D O,k G B F,k G D G,k I R D,k D J Q,k D B T,k G Q M]), ([N B D F,N G I Q,N I Q R,N J K M,N E J K,N O R S,N D I M,N I M O,N D I K,N A B D],[k A A A,k A A B,k A A G,k A A J,k D O M,k B Q I,k B Q K,k A K B,k D T S,k A A F,k G K D,k G I E,k E S B,k D T K,k D R G,k J D Q,k G R A,k D F L]),
  ([N D E F,N I M O,N D I M,N I K M,N J K M,N E I K,N I Q R,P K Q T,N O R S],[k A A A,k A A G,k A A J,k A A Q,k B S O,k D F T,k A M S,k D Q E,k D Q K,k A F K,k E G R,k B G K,k E O E,k G K B,k B G J,k A T E,k D F F,k J T E,k B Q I,k J T F,k F G L]), ([P M O S,N I K M,N E I K,N I Q R,N O R S,P O S T],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k D D I,k D F T,k B E Q,k D Q D,k D R Q,k D M R,k F I I,k F O Q,k J O I,k D Q K,k A D Q,k B E O,k E S I,k F D G,k J K K,k A K D,k J T G,k E R J,k E R R,k D M F,k J D A]),
  ([P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R J,k J T D,k B E Q,k D Q D,k D T R,k A A F,k B T O,k A A E,k D Q K,k B E O,k E G D,k E F T,k D F S,k B K M,k E S E,k E S I,k B F S,k J F G,k J K O,k E S M,k J T I,k D Q O,k E D G,k J F O,k G Q O,k E Q J,k E R F,k F F S,k I O F,k G E R,k G F S,k D O D,k I E D,k E S B,k D G R,k B R R,k G D D,k F S I,k F T Q]), ([N E I K,P I M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k B E Q,k D Q D,k D R Q,k D T R,k A A F,k B T O,k A A E,k D Q K,k D S R,k B O T,k B E O,k E F T,k E G E,k D D G,k D F S,k B I F,k A D Q,k E G R,k E S E,k E S I,k J F G,k J F O,k J K L,k J K O,k E Q J,k F F S,k I O F,k I O T,k A F D,k G E R,k G F J,k D O D,k G B E,k E S B,k I D T,k D G O,k B D I,k I E B,k D F R,k D T I,k E D L,k A M O,k J R I,k G J J,k G Q O,k J D R,k F A A,k B Q Q,k B R R,k D F O,k D I E,k I E A,k G Q L,k D L G,k G B S,k G F Q,k D M F,k I L G,k E L O,k D E J]),
  ([P J K M,P F G Q,P B D F,P E F I,P I M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k J T J,k J T K,k B E Q,k D R Q,k D T R,k A A F,k A A E,k B O T,k B E O,k F A A,k E G F,k E F T,k E G E,k F F J,k B K R,k J G A,k J K R,k G A M,k G B F,k F O T,k A O L,k F F S,k F L R,k D J Q,k F L D,k G F L,k I A M,k I B O,k D I L,k E I T,k G F A,k A R Q,k I R B,k J D R,k E D L,k D I E,k G I M,k I R A,k B Q Q,k D L G,k G B M]), ([P E F G,N J K M,N D F G,P R S T,P I M O],[k A A A,k A A G,k A A K,k A A M,k A A Q,k J R B,k D T S,k A A F,k D S R,k F I K,k F I O,k E G D,k J K O,k J F O,k F L R,k A Q J,k I A I,k G Q Q,k J D R,k D I E]),
  ([P J Q R,N D E F,P L O R,N I Q R,P L M Q,P B D F,P I K Q,P E F I,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k B E Q,k A A F,k F F S,k F L R,k D S R,k B E O,k I A M,k A F D,k D I L,k G B F,k G F A,k D J Q,k I R D,k I A T,k D F D]), ([N D E F,P B D F,P R S T,P I M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k J T J,k J T K,k B E Q,k D R Q,k D T R,k A A F,k A T K,k I L A,k A A E,k B O T,k B E O,k F A A,k B G M,k A T J,k E F T,k B Q B,k E G E,k A F F,k D F A,k B I B,k J F K,k J G A,k D F J,k F O J,k A O L,k A M M,k A O K,k F L D,k F K Q,k A M E,k D I J,k F K J,k I T O,k D E Q,k J T L,k J T M,k D E J,k I L J,k B E D,k D A B,k E D J,k E D O,k E D R,k A D G,k J T O,k J F M,k E Q L,k F A G,k F T J,k J L T,k D I L,k E Q F,k J I J,k I F M])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D E F,P I M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J Q D,k J T K,k B E Q,k D R Q,k D T R,k A A F,k A D O,k A A D,k D M R,k I L A,k B E O,k E R J,k E G D,k E R M,k E R O,k E R R,k E A J,k D M F,k B I F,k J G A,k I O E,k I T I,k J B T,k J D G,k A S S,k E S K,k F A M,k I O F,k J F O,k A L J,k G Q G,k J K L,k A S R,k G J E,k B T R,k E R F,k F F S,k A L I,k A G Q,k E R S,k B Q T,k F T T,k G E Q,k G F L,k D G O,k G F J,k A D B,k I D J,k I D M,k D L O,k J D M,k E D L,k J D F,k B T B,k G I M,k I D G,k B Q Q,k D L G,k G B M]), ([P G L M,N G M O,P R S T,N A J Q,P D G I,N B D F,N D E I,N E I M,N I Q R,P I M R,N E J Q,N D E F,N F I K,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A D M,k I L G,k D T R,k D A E,k D B M,k F G J,k G G R,k G I K,k I A I,k J K L,k J D O,k D R O,k D T I,k G I L,k B Q K,k E I F,k E J K,k F T K,k I K D,k D B A,k G M B]),
  ([N G L M,N A J Q,P R S T,P E G I,P I M R,P D E J,N B D F,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k D T R,k A A F,k D M B,k D R G,k A D K,k G I E,k B Q I,k E I F,k F S F,k F T K,k I J O,k I K D,k D B K,k J K L,k G M E,k E D L]), ([P J Q R,P I M O,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k J T K,k J T R,k A A F,k E R F,k F F S,k F I G,k F L R,k F O E,k A A E,k D S R,k B O T,k J T Q,k E G F,k E F T,k A F D,k A K G,k A Q J,k E G E,k A D L,k F K T,k I B O,k I O T,k G A M,k D G J,k B I F,k J G A,k D A J,k D B Q,k A O L,k F T T,k A I G,k G L O,k A K J,k F L D,k A B T,k J T T,k I L G,k J T S,k B S R,k J D R,k I A I]),
  ([P I M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J T J,k J T R,k K A A,k D E D,k D Q D,k D R Q,k D T R,k A A F,k I L A,k B O T,k J T Q,k E G F,k E A J,k E G E,k J F K,k J F O,k J K R,k A O E,k F G F,k G E L,k I L K,k A O B,k B Q I,k F I A,k D A I,k E I D,k I T M,k G L G,k D G J,k J G T,k E I R,k A Q K,k I K L]), ([P L M R,P E J K,N I J R,P R S T,P A B D,P L O S,N J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J T J,k K A B,k D L I,k D T R,k A A F,k I L A,k E F O,k E A J,k F L G,k J F I,k J F L,k I L I,k A Q K,k E J L,k B T T,k D K I,k F T I,k G L K,k E O J,k E I R,k G O G,k I K L,k D B E,k J G S]),
  ([P E J K,P A B D,N D E K,P R S T,N G L M,N I J R,N J Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A G S,k J T J,k K A B,k D L I,k A A F,k I L A,k D S R,k J R A,k E F O,k B E D,k E D F,k E A J,k B K T,k E D O,k E D R,k B K R,k K A D,k E D L,k B L I,k F L T,k J O J,k F L O,k G J B,k E O S,k J F J,k F R M,k D B E]), ([P A B D,N G L M,P R S T,N J Q R,P E F I,P I K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J T J,k B E Q,k D Q D,k D T R,k A A F,k A A S,k I L A,k B O T,k B E O,k E G R,k B E D,k E D F,k E A J,k D F S,k E D Q,k J K R,k A O L,k E K A,k A L K,k A O K,k F K J,k E I G,k I T M,k K A E,k D G J,k G R B,k E I D,k D D J,k A O B,k J F M]),
  ([N G L M,P I K Q,P R S T,N J Q R,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k D T R,k A A F,k A D L,k I L A,k D S R,k D O T,k D R G,k E D F,k E A J,k A M K,k J K R,k E S B,k I L K,k D B O,k K A F,k B Q I,k A F I,k G G R,k G Q A,k E S R]), ([P I K Q,N J Q R,P R S T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k J T J,k K A B,k K A G,k D T R,k A D L,k D S R,k B O T,k B F O,k B Q B,k E F M,k B F Q,k B K R,k J K R,k I L I,k I L J,k B D A,k D O I,k D A E,k D B M,k B B T,k E S B,k F G F,k G G R,k D F O,k E S R,k G Q Q,k G R A,k A S E,k A G G,k D F L,k A S D,k B B M,k J F M,k D T K,k B A G,k G Q S,k J R I,k A G A,k B Q K,k E I D,k E I F,k I E K,k I J R,k D R O,k J O J]),
  ([N F G L,P G I K,N B D F],[k A A A,k A A G,k A A J,k A A K,k A A Q,k D A E,k B A Q,k A D L,k D S R,k G G R,k D B M,k E S R,k G O S]), ([P E J K,N J Q R,P R S T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k J T J,k K A B,k K A I,k D T R,k D S R,k E F O,k B F A,k E A E,k A Q J,k E S R,k F L G,k B F K,k K A J,k A Q I,k G G R,k I L J,k B Q I,k E I G,k K A E]),
  ([N J Q R,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k J T J,k K A B,k K A I,k K A K,k D Q D,k A A F,k A D O,k I L A,k B O T,k B F A,k E A E,k E A J,k B Q B,k E F M,k G O S,k K A J,k J K R,k A F J,k G R B,k I L J,k A F I,k B E D,k B Q I,k E D O,k E G R,k J F M,k D G A]), ([P D E I,N A B D,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B Q I,k B Q K,k J T J,k K A B,k K A L,k D Q D,k D T R,k A A F,k A D L,k D S R,k B O T,k B F O,k F F S,k F I G,k E S I,k G A D,k B Q B,k B F Q,k A F D,k A K G,k G L M,k J K O,k A K J,k G A M,k G B E,k G I E,k E S B,k A G A,k D R G,k G R I,k G Q O,k D T K,k D F L,k J D Q]),
  ([N A B D,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B Q I,k B Q J,k B Q K,k J T J,k K A B,k K A L,k K A M,k D T R,k A A F,k A A E,k D S R,k A I G,k B O T,k F F S,k F I G,k F L R,k F O G,k A F L,k D G D,k F G J,k G G R,k E F L,k A G D,k B Q B,k E F M,k A K G,k G L M,k A L F,k J K O,k B K M,k I B Q,k A F I,k B K R,k G I B,k G I E,k D G I,k F Q G,k E A E,k D R G,k A O K,k J D O,k G E S,k J R K,k G I S,k J O J,k D T I]), ([P I K Q,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A I,k K A O,k B E Q,k D Q D,k D T R,k A A F,k A T K,k A A E,k D S R,k B O T,k B F O,k E R F,k F L R,k F O E,k B E O,k E G R,k A T J,k E F L,k E F M,k B F Q,k B G D,k A D K,k F T K,k A Q J,k I O F,k D F S,k D A M,k I B Q,k B K R,k I O I,k F R R,k F S F,k D G J,k B B F,k D K D,k B B T,k D B K,k E I F,k E J K,k I J R,k I K D,k D B A,k J O J,k G M E,k G M B,k E B F,k E D L,k D R O,k G M D,k G I Q,k B S O,k D A E,k F T R,k I L G,k A I R])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N B D F,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A L,k K A O,k K A Q,k A A F,k I L A,k A A E,k D S R,k B O T,k E R F,k F F S,k F I G,k F L R,k F O E,k D L K,k E A E,k E A J,k E F L,k B Q B,k E F M,k A D K,k F T K,k A F D,k A K G,k A Q J,k K A J,k I B Q,k B K R,k F R R,k F S A,k G A T,k G I B,k D G J,k G J B,k D B G,k A E B,k D A F,k E I F,k D B E,k D A R,k I O M,k I K D,k J F T,k G I T,k G M D,k E D O,k E B F,k B E A,k F O T,k I L J]), ([P J K M,P D I K,P R S T,P F G L,P A B D],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A R,k A A D,k A T K,k D J G,k I L A,k B Q G,k A A E,k B O T,k E F O,k A T J,k E J G,k F R K,k B Q F,k E F L,k E F M,k E Q S,k F L G,k J L D,k D F A,k J D G,k B K R,k J K R,k F R R,k F R S,k F S A,k G Q A,k E Q D,k F O T,k E R F,k D J O,k D B G,k I B Q,k F T L,k F T S,k G M M,k F Q J,k E B F,k D A R,k G I T]),
  ([N I K Q,P A B D,P R S T,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A Q,k J T J,k K A R,k D R Q,k A A F,k I L A,k D L K,k B O T,k E I T,k E A J,k K A S,k B Q B,k I L J,k I L K,k B E D,k D I S,k E D O,k J F T]), ([P A B D,P F G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J T J,k K A B,k K A R,k K A T,k B E Q,k D R Q,k A A D,k A T K,k D J G,k B O T,k B F O,k B E O,k E I T,k A T J,k E J D,k E J G,k F R K,k E F M,k B F Q,k D I L,k D J A,k D F A,k I O F,k J D G,k B K R,k A S S,k J D A,k B B F,k A S R,k J O J,k E B F,k I R T,k E Q B,k E R F,k I A M,k F T L,k F T S,k G M M,k F Q Q,k D B G]),
  ([P I Q R,P I K Q,P R S T],[k A A A,k A A B,k A A J,k A A M,k B E Q,k D Q D,k F L D,k J K O,k B E O,k A O L,k E S I,k D F S]), ([N G L M,P J Q R,N D E F,P I K Q,P R S T],[k A A B,k A A G,k A A K,k A A M,k A A O,k J T J,k K A Q,k K B B,k A A F,k I L A,k F O E,k B O T,k B E D,k E D E,k E A J,k E D Q,k B K M,k F Q G,k E D J,k I O R,k J T O,k D E O]),
  ([P J Q R,N D E F,P F G L,P I K Q,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J T J,k K A A,k K A Q,k K B A,k K B D,k B E Q,k A T K,k D J G,k F F S,k F L R,k F O E,k J M I,k B F O,k E F O,k B E O,k A T J,k I O F,k F B K,k B F Q,k D F A,k D K D,k J B J,k I L G,k A S S,k I A M,k A S R,k G F D,k G F K,k G J G,k G A E,k B Q Q]), ([N E J Q,N D E F,P I K Q,P R S T,N G L M,N J Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k J T J,k K A B,k K A Q,k K B B,k D T R,k A A F,k D E T,k I L A,k D S R,k B O T,k B F O,k B E D,k D O T,k D R G,k E D F,k I E J,k E A J,k A Q J,k B Q B,k B F Q,k E D Q,k A M K,k B K R,k J K R,k A T Q,k G Q A,k I B B,k G R B,k D F I,k B R M,k J F L,k J F M,k A L R,k E D L,k D G A,k I S D,k J O J,k E M B,k D F F,k J T E]),
  ([P K Q T,P E J Q,P B D F,P E F I,P I K Q],[k A A A,k A A B,k A A J,k A A K,k A A Q,k F J M,k J J F,k B E Q,k D R Q,k D S R,k B J F,k B E O,k E T I,k D I L,k D G J,k G A G,k F E J]), ([N D E F,P I K Q,P R S T,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J T J,k K A B,k K A Q,k K B E,k D R Q,k D T R,k A A F,k I L A,k B O T,k E A J,k E F M,k B K R,k J K R,k I L I,k I L J,k I L K,k B T T,k K B F,k D E O,k K B G,k J O J,k E B F,k E D L,k J F L,k F A G,k F T J,k D J A,k E Q F,k I F O]),
  ([P I K Q,P F G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A Q,k K B A,k K B B,k K B I,k B E Q,k D R Q,k D T R,k A A F,k D M R,k D S R,k B O T,k B F O,k E F O,k B E O,k E R J,k E R M,k E R Q,k E R R,k E F M,k B F Q,k B G D,k D M F,k D M L,k D M Q,k I O F,k J B J,k J D G,k B K R,k I O I,k J D A,k A S R,k B B F,k D O D,k B B T,k J O J,k E R S,k E S B,k E B F,k D F O,k I R T,k E R F,k F F S,k A F D,k G E Q,k G F D,k G F Q,k G B E,k I D I,k I D L,k D G O,k D L G,k D G D,k I D M,k E D L,k G J G,k G Q J,k B Q Q,k B R R,k G B T,k F Q M,k F T O]), ([P D E F,N M R S,N A J Q,N F K M,N A B D,N B F G,N D E I,P I L R,P R S T,N B J Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J T R,k G E Q,k D M R,k I L A,k D S R,k D G D,k E R R,k A F D,k J D G,k G A K,k G B E,k I D K,k I D L,k D O A,k A G O,k B S A,k D L T,k E B F,k B Q T,k G Q I,k G D A,k D F J,k F T O,k F Q I]),
  ([P G L M,N F J Q,N E K M,N A J Q,N B J Q,N E F I,P R S T,P F G L,N F J S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A R,k G R F,k K B A,k K B J,k J A R,k A A F,k A T K,k I L A,k I L J,k A A E,k D S R,k B O T,k E F O,k F A E,k D Q K,k E A E,k A T J,k E A J,k E F L,k A F D,k E F M,k J B J,k B K M,k G A M,k G A T,k B K R,k J K R,k F O R,k F O T,k F L R,k B M R,k E A O,k K B K,k A F F,k D E O,k D E S,k D F A,k D F J,k I S R,k J S F,k G F K,k D G M,k G J A,k G J B,k B R F,k B Q Q,k B Q T,k F T M,k G A E,k G B R,k D K I,k D L S,k I B E]), ([P J Q R,N E F I,P R S T,P F G L],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A A,k K A R,k K B J,k A A F,k D J G,k I L A,k E R F,k F F S,k F L R,k F O E,k J M I,k A A E,k D S R,k B O T,k D M L,k D Q K,k E A J,k F B K,k E F L,k A F D,k B Q B,k A R J,k B K M,k I B Q,k G A M,k I O M,k F Q G,k K B L,k B E A,k E D J,k E D O,k I B L,k J F T,k D G A]),
  ([N E F I,P F G L,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k J T J,k K A B,k K B J,k K B M,k A A F,k I L A,k B O T,k B F A,k E A J,k B Q B,k E F M,k J K R,k I L J,k I L K,k B E D,k D M J,k E D O,k J F M]), ([N G L M,P F G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A R,k K B J,k K B O,k D Q D,k D R Q,k A A F,k I L A,k D S R,k B O T,k D S B,k E A E,k E R J,k B E D,k E D E,k E D F,k E A J,k E D Q,k B K M,k B K R,k J F S,k J F T,k F Q G,k E D L,k E D J,k F O T,k J O J,k F J R,k D I S,k G A G,k G A Q,k F E J,k E L D,k G O S,k G R B,k B R M,k D G A,k F R G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P F G L,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A R,k K B A,k K B J,k K B O,k K B Q,k A A E,k B O T,k E F O,k D S B,k E A E,k I L J,k E F L,k E F M,k F F J,k F L G,k B K M,k B K R,k J K R,k G A Q,k G A S,k G B F,k D G J,k G O S,k G Q B,k F O R,k F O T,k E R F,k F L R,k J M I,k D J A,k B R F,k A I T,k I B Q,k E T K,k I A O,k B Q T,k I F T,k D L S,k B I M,k G B R,k D J F,k F T M,k I E T]), ([N B J K,P I M R,N J Q R,P B D F,N D G L,N I M O,P G I K,P D G I,P F I K],[k A A B,k A A K,k G A R,k G A Q,k D J G,k B Q Q,k D J A,k E J D,k I R T]),
  ([P F I M,P I M R,P E F I,P R S T,N J Q R],[k A A B,k A A K,k A A M,k I F O,k K A R,k I R T,k D J G,k F E Q,k G E M]), ([P I M R,P F I K,P R S T,P E F I,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K A B,k K A R,k K B R,k A S G,k D L I,k E R K,k D S R,k F A B,k D E J,k A I O,k B S F,k F J A,k G O S,k A I M,k D K I,k A Q J,k E S R,k F L R,k A G J,k K B S,k K B T,k D G D,k A F D,k D J A,k F R I,k G A G,k A B O,k E K F,k E L M,k F Q L,k G G O]),
  ([N I K Q,P E F I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A B,k K A R,k K B R,k D R Q,k D T R,k D J G,k A A E,k D S B,k D S R,k E A E,k B O T,k E R J,k F A A,k E F L,k K D A,k E F M,k D E J,k A I O,k B K R,k G O S,k A I M,k F L E,k I L I,k D K I,k E B F,k J O J,k E O S,k F E J,k F R K,k G A I,k B Q Q]), ([P F I K,P E F I,P R S T],[k A A G,k A A J,k A A M,k A A O,k J T J,k K A B,k K A R,k K B R,k K D B,k E R K,k F J K,k B O T,k F A M,k F J M,k I A M,k D E J,k B F R,k E F M,k D J A,k F L R,k F I T,k B K R,k K B T,k J O J,k E B F]),
  ([P E J K,P E I M,N G I M,P R S T,P D F I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K A B,k K A R,k K B R,k D R Q,k D T R,k D S R,k E A T,k G A G,k F A A,k B K R,k E K F,k F E J,k G F M,k B S F,k J O J,k F Q L,k F R I,k E B F,k A B O,k G G O,k E L M]), ([P E F I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J T J,k K A B,k K A R,k K B R,k K D B,k K D D,k D R Q,k D T R,k A A E,k B O T,k B F O,k E R J,k F A A,k E F L,k E F M,k B F Q,k D I O,k I L L,k D E J,k A I O,k B S F,k B K M,k I L F,k E I T,k B B T,k A I M,k A B R,k F R I,k F Q G,k D I E,k B Q Q,k G Q L,k A O L,k E M B,k A O K,k D G D,k K D E,k D G J,k G Q Q,k J K R,k E L J,k E M J,k E R F,k G F L,k I A K,k I B Q,k F Q L,k D L F,k F T M,k G B Q]),
  ([N G I M,N A J Q,P R S T,N B J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K A B,k K A R,k K B R,k K D F,k D T R,k D J G,k D M R,k D S R,k B D A,k B F O,k D K I,k D O I,k E A S,k E A T,k A R I,k D M L,k F A A,k G F B,k A F D,k B B T,k D M I,k E S B,k B K M,k B K R,k D E O,k A I O,k I Q A,k B R L,k D F O,k F Q G,k E G O,k E R R,k G A K,k G E Q,k A I M,k E B D,k J D G,k D O A,k B Q Q,k G F R,k I D I,k J O S,k B R K,k J O J,k F T O,k D L G,k G B T]), ([P J Q R,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T J,k K A A,k K A R,k K B R,k K D F,k D J G,k D M R,k E R F,k F F S,k F O E,k J M I,k A A E,k D S R,k B O T,k B F O,k E F O,k A R I,k K D G,k F B K,k E F L,k A F D,k E F M,k B F Q,k D E O,k D M K,k I L I,k I O G,k J B J,k G F T,k B K R,k E G O,k B F R,k G D L,k F O T,k D Q K,k K B K,k G A M]),
  ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k J T J,k K A B,k K A R,k K B R,k K D F,k K D I,k D T R,k D M R,k B O T,k B F O,k A R I,k D M L,k F A A,k E F M,k D M I,k A L E,k D E O,k A I O,k B K R,k J K R,k A K Q,k E G O,k E R M,k E R R,k A I M,k I L I,k I R T,k B Q Q,k D K I,k D O I,k E B F,k E S B,k J O J,k B R R,k J O S,k F R F]), ([P B D G,N M Q S,P M O R,N L O R,N D E G,P K O R,P D E F,P D G I,P K Q T,P F I K],[k A A B,k A A J,k A A K,k A A O,k A A Q,k K D J,k D M R,k D S R,k E G L,k E R Q,k E R R,k F F T,k J M O,k J B L,k J O S,k G D K,k B R L,k F R F,k F F O,k B R R,k J O O,k G R G,k E D Q]),
  ([P D E F,N A B D,N L O R,N D J K,N J K M,P M O R,N D E G,P K O R,P D G I,P K Q T,P F I K,P I M Q,P F I M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k A R J,k D M R,k I M G,k E G L,k E R Q,k E R R,k F M T,k J M O,k J B F,k K D K,k B Q Q,k G J L,k B E A,k E D Q,k J O O,k F F O,k J D E,k G A K,k D O A]), ([N A B D,N L O R,N D J K,P D G I,P M O R,P K O R,P I M Q,P F I M,N J K M,N D E G,P K Q T,P F I K],[k A A A,k A A B,k A A K,k A A O,k K D J,k B M I,k K D L,k D T S,k G I G,k I M G,k E G L,k E A K,k J M O,k I L K,k D E O,k F K B,k G Q R,k F E I,k F L K,k F L M,k G A I,k J O O,k B Q Q,k E D Q,k G K E]),
  ([P F I M,P D G I,P B D F,P K Q T,P M O R,P K O R,P I M Q,N D E G,P F I K,N J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K D J,k F A R,k D T R,k A A F,k D E B,k D J G,k D M R,k I L A,k I M G,k J K R,k A E G,k E A J,k B J G,k F D K,k I L K,k B J F,k D I S,k F I B,k J F M,k E G L,k K D M,k J M O,k E G O,k F R K,k D E O,k E O R,k G Q R]), ([N I M O,P B D F,P K Q T,N J Q R,P F I K,P K M R,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k B T T,k D K I,k D O I,k E A T,k A S G,k D Q D,k D T R,k A A F,k D J G,k I L A,k B L D,k D S R,k B K Q,k J K R,k E S B,k E A J,k E B D,k B J G,k K D O,k B J F,k B T M,k D J A,k D M L,k E Q L,k F B I,k E Q G,k G A G,k G A Q,k E R J,k E A E,k F E J,k E L D,k G O S,k G R B,k A B J,k B R M,k D E J,k B R I,k F R G,k I L O,k I R O,k D G A,k D G B,k D G D,k E D T,k J F M,k F E E,k J I E,k E D Q,k F F O,k J O O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N J K M,P G I K,P D G I,P K Q T,P B D F,N D E F,P G L M],[k A A A,k A A B,k A A G,k A A K,k A A Q,k B A Q,k F A B,k D J G,k I L J,k D S R,k A I O,k D E J,k A I M,k G O S,k E O S,k F E J,k F R K,k G A I,k B Q Q]), ([N F I M,P D G I,N D E F,P G L M,N J Q R,P B D F,P F I K,P K M R,P M R S,P K Q T],[k A A B,k A A G,k A A K,k A A Q,k D E Q,k D J G,k D S R,k F J M,k B J G,k E A E,k B J F,k K D R,k F B I,k E Q T,k F F L,k F L J,k F S D,k F S E,k G A Q,k G O S,k G J D,k B S R,k B S L,k I R O]),
  ([P F I M,N D E F,P I M Q,P K M R,P M R S,P B D F,N J Q R,N F J Q,P I M O],[k A A G,k A A K,k A A M,k D J I,k I O T,k A A F,k E F J,k E F T,k B J M,k B J O,k I M R,k F B E,k G D M,k J L A,k F E O,k I L K,k I B T,k D E O]), ([P E F G,N D G I,P O R T,P I M S,P K Q S,P G I Q],[k A A A,k A A B,k A A G,k A A K,k B E Q,k F J D,k A A F,k I L A,k I M E,k B E O,k B I L,k B B O,k D K D,k G O S,k F L M,k E G I,k J K D,k B M E,k D K L,k B G Q,k F J B]),
  ([N D E F,P B D F,N J Q R,P K M R,P M R S,N G I M,P F I K,P K Q T],[k A A A,k A A B,k A A G,k A A K,k A A Q,k K D J,k K D Q,k D T R,k A A F,k D J G,k I L A,k B L D,k D S R,k F A A,k E A J,k E B D,k B J G,k J L L,k B J F,k F M F,k F B I,k F M E,k B F J,k K D T,k J F O,k A T A,k D E Q,k E D F,k E G E,k F J M,k K D S,k A I F,k A J O,k D K J,k D K K,k D K M,k B S I,k D L D,k J I F,k K E A,k D E J,k D E K,k I L J,k I O M,k J L A,k E F T,k E O A,k B J M,k I M L,k B J O]), ([N Q S T,N D G I,N F J Q,N M Q S,P O R T,N I Q S],[k A A G,k E F Q,k E G I,k J K D,k A A F,k D K L,k B M F,k I O I,k B I A]),
  ([N D G I,P D E F,N F J Q,P O R T,P M R S,N I K Q,N I Q R,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A Q,k D K M,k D K J,k D K K,k D M R,k D S R,k J I F,k E R Q,k E R R,k J A M,k B I L,k K E D,k F F O,k J D E,k G A K,k D O A]), ([P K Q S,P Q S T,P D E F],[k A A B,k A A J,k A A K,k A A Q,k D M R,k D S R,k E R R,k F F O,k J D E,k G A K,k D O A]),
  ([P F I M,N F J O,P I M Q,N J Q R,N F J Q,P I M O],[k A A G,k I M R,k I O T,k A A F,k E F T,k B J M,k B J O]), ([N B J K,N A B D,N E G L,P G I K,P D G I],[k A A B,k A A J,k G A R,k G B E,k B Q Q,k A G F]),
  ([P B D F,N J Q R,P M R S,P K Q T,N G I M,P F I K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D Q,k K E B,k A S G,k D T R,k E E G,k A A F,k D E B,k D M R,k I L A,k B L D,k D S R,k E R K,k A A D,k B K I,k A E G,k E R L,k E R M,k E R R,k E B D,k E A M,k F D K,k I O E,k I R R,k J D A,k K E G,k J F O,k B F J,k E A E,k D M M,k D M O,k E D F,k E G E,k J I F,k G Q F,k K E E,k K E F,k K E I,k E L B,k F F L,k F R F,k G J L,k B R R,k B Q Q,k E S B,k D O M,k F D F,k B I L,k J K D,k E G I,k D O L,k B M E,k F D E,k B G Q]), ([P O R T,P E F I,P F I K,P L M Q,P M O R,N Q S T],[k A A B,k A A G,k A A K,k A A O,k J O O,k A A F,k I L A,k J O L,k E A J,k F J Q,k J J E]),
  ([N A B D,P G I K,P K Q T,N B D F,P A G I],[k A A A,k A A G,k A A K,k A A Q,k B Q I,k B A Q,k D S R,k G I B,k F Q S,k F D K]), ([P B J K,N Q S T,N B D F,P F I K,P K Q T,P K M R,P M R S],[k A A B,k A A G,k A A J,k A A K,k A A Q,k B M D,k F F L,k A A F,k I L A,k D S R,k E A J,k E L B,k I L K,k D A I,k F G O,k E A E,k K A J,k I L J,k D A B,k A D G,k K E L,k A B A,k F R E,k B S Q,k D G J,k G O M,k I K R,k E I S]),
  ([N O R T,P A B D,P K Q T,N D E I,N M Q R,N B D F,P F I K,N J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k D L I,k D T R,k A A F,k A A S,k I L A,k D S R,k E G E,k E A J,k B J G,k J K R,k B J F,k I L I,k I L K,k F M E,k E B D,k D A I,k J F O,k F G Q,k B D A,k D G D,k E A E,k B B T,k E K D,k K A J,k I L J,k B E A,k E D J,k E D Q,k J F M,k D D J,k G R B,k E O S,k I K K,k F R M,k E I R,k D B E,k G L L]), ([P M O R,P L M Q,P G I K,P O R T,N Q S T],[k A A B,k A A G,k A A K,k A A O,k J O O,k A A F,k I L A,k J O L,k E A J,k F M K,k J J E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F K Q,P A B D,P K Q T,P E F K,P D F K,P K Q S],[k A A J,k I K M,k G O I,k E I S]), ([P L M Q,P F G L,N F K Q,P G I K,P O R T,N Q S T],[k A A G,k I Q D,k K E Q,k A A F,k E D F]),
  ([P G I K,P A B D,P K M R,P M R S,P I M Q,N D E I,N Q S T,N F K Q,P O R T,N B D G,N B D F],[k A A B,k A A J,k A A K,k A A Q,k K A J,k B L B,k B L D,k I S M,k K E S,k D A T,k E D J,k E G I,k G I M,k I L J,k I G T,k F L I,k E I E,k D G J]), ([P A B D,N Q S T,P K M R,P M R S,P I M Q,P F I K,N B D F,P K Q T,N J Q R,P D G I],[k A A A,k A A B,k A A J,k A A K,k A A Q,k B M D,k D Q D,k D T R,k A D L,k A T K,k B L D,k E G R,k E J K,k A T J,k K E O,k D A M,k D B R,k K E R,k K E T,k E A E,k A S R,k A S S]),
  ([P I K Q,N B D F,P M R S,P K M R,P K Q T,P F I K],[k A A B,k A A G,k A A J,k A A K,k F G Q,k J D A,k A A F,k A D O,k D A L,k I L A,k B Q J,k D A I,k G O Q,k E A J,k A L S,k I L K,k E I F,k F L J,k D G J]), ([P F K Q,P Q S T,P M R S,P F G L,P A B D,P O R S,P K Q T,P E F K,P D F K,P K M R],[k A A B,k A A G,k A A J,k A A K,k A A O,k F K G,k I J M,k A A F,k J M O,k E I F,k E D F,k D G J,k I L J,k F L J]),
  ([P J K M,N G L R,P K M R,N J Q R,P Q S T,P D G K,P A B D,P M R S,P O R T],[k A A B,k A A G,k A A J,k A A O,k E Q T,k F L J,k J L E,k A A F,k F O O,k F R R,k F R T,k B T E,k E D F,k D A T,k E Q D,k G J A,k I E M]), ([P Q S T,P A B D,P F G L,P K M R,N J Q R,P D G K,P M R S,P O R T,P K Q T,P E F K,P D F K],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k A A F,k D S R,k B Q D,k K F D,k I S M,k K F E,k I L J,k E D F,k J M O,k E R B,k F L M,k F R R,k D G J,k D G M,k E I F,k I K A]),
  ([P A B D,N B D F,P K M R,P M R S,P I M Q,P F I K,P K Q T,N J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K F B,k D Q D,k A R F,k A D L,k A T K,k I L A,k B L D,k E A E,k E G R,k A T J,k K A J,k K E O,k D A M,k D B R,k A I K,k K F F,k K E M,k K F A,k G A T,k D A R,k A E B]), ([N J Q R,P K Q T,P K M R,P M R S,P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K E J,k D T R,k B L D,k D S R,k K F B,k E B D,k E A E,k K F G,k B Q I,k G G R,k G I B,k A D T,k F D K]),
  ([P D F G,P F G L,P K Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D T R,k G I E,k D S R,k G G R,k F D K,k A D T]), ([N J K M,N I K Q,P B D F,P F I K,P Q S T,P O R S,N E J K,P F G L],[k A A B,k A A G,k A A K,k A A O,k A A Q,k A A F,k I L A,k I L J,k D R A,k E A J,k E D F,k I L K,k J G A,k J M O,k F F O,k K E F,k G A Q,k D E O,k D J A,k G Q R]),
  ([P E F I,N G L R,P D L M,N A B D,P M R S,N E J S,P E I K,N A J K,N D F I,P G L M,N E F G,N E J Q,P I M Q,P F I K,N B J K],[k I A O,k G A S,k D J B,k G J D,k B R F,k I I A,k A K A,k F S B,k A J T,k G B O,k B R E]), ([N F K Q,N D E F,P B D F,N B J Q,N F J Q,P I M O,N F J O,P J K O,P D L M,N A B D,P M R S,N E J S,P E I K,N A J K,P G L M,N E F G,N E J Q,P I M Q,P F I K,N B J K,P F G L],[k A A M,k A A Q,k G A Q,k I M B,k I O K,k D J O,k I S M,k B G O,k K F L,k D E O,k D E Q,k I M Q,k I O T,k A F E,k E F T,k G E B,k F Q A,k I O D]),
  ([N D E F,P G I K,N G I M,N A B D,P K Q T,P M R S,N F K M,P G L M,N E F G,P Q S T,N B J Q,N F J Q,P I M O,N F J O,P J K O,P D L M,N E J S,N A J K,N E J Q,P I M Q,P F I K,N B J K,P F G L,P K R S],[k A A G,k D F B,k K F J,k F M J,k A K S,k B Q I,k K F M,k F B R,k F K G,k G J G,k J I F,k B Q Q,k D K J,k G A R]), ([P G I K,P Q S T,P O R T,P M R S,N G I M,P K Q T,N A B D,N E J S,N E J Q,P F I K,P F G L,P K M R,N E J K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K F J,k B L J,k K F I,k G Q A,k F M J,k A A F,k B T O,k D J G,k B Q E,k B L D,k B Q D,k B Q I,k B L I,k B G I,k E Q J,k B J T,k E B D,k K F K,k B G G,k B K A,k B I S,k E Q T,k F F L,k F O M,k J L A,k F B K,k B R L,k D M D,k E A T,k E D F,k F B E,k J B K,k E L J,k K F O,k G A K,k K E E,k G Q J,k K E I])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P Q S T,P D E J,P K Q T,P F I K,P O R T,P M R S,N G I M,P F G L,P K M R,N A B D],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K F J,k K F I,k A A F,k A T K,k D J G,k D M R,k I L D,k B Q E,k D S R,k B Q D,k B Q I,k E T F,k A T J,k B J T,k E S R,k B K A,k E T K,k F B K,k K F Q,k J B K,k D K D,k E A E,k A S S,k F J M,k F O D,k J D A,k A S R,k J M O,k E R R,k F B R,k E D F,k D F A,k G J G,k F D S,k B Q Q,k G A E]), ([N E J S,N D E F,N B J Q,N F J Q,P I M O,N F J O,P D L M,N A B D,P M R S,P B D F,N A J K,P G L M,N E F G,N E J Q,P I M Q,P F I K,N B J K,P F G L,P K Q S],[k A A B,k A A K,k A A O,k G A Q,k A T K,k I L D,k I L J,k A F K,k A T J,k B I S,k D F S,k D F A,k K F M,k I G E]),
  ([N F K Q,N L R T,P G L M,N D F I,P I M R,P F G L],[k A A Q,k I S M,k I S S,k D L A,k G J D]), ([N D E F,P G L M,P K Q T,P F G L,N G I M,P O R T,P K M R,P D E J,N A B D,P M R S,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k A F O,k K F I,k K F R,k A A F,k A T K,k I L J,k B L B,k B L D,k B M A,k B Q I,k E T F,k F G S,k B M D,k A T J,k B I S,k E Q T,k E S Q,k F F L,k F O O,k J L A,k E B D,k D F A,k G Q A,k B R L,k G A Q,k D M D,k E A T,k E T E,k F B E,k B R M,k E L J,k K F S,k E M O,k J M B,k J M D,k J M E,k B M M,k E B G,k B M S,k K F T,k F B Q,k G T Q,k D J M,k J M G,k I A S,k E F T,k B K L]),
  ([P G L M,P D E J,P O R T,P M R S,N G I M,P F I K,P K M R,P K Q T,P F G L,N A B D],[k A A B,k A A J,k A A K,k A A M,k A A Q,k B L J,k K F I,k K F R,k K G A,k B T O,k D M R,k I L J,k B L I,k B M D,k E Q J,k E R Q,k F F L,k J B A,k J B B,k J B K,k G A K,k E A E,k B G G,k G Q J,k K E E,k K E I]), ([P D E J,P O R T,N A B D,P M R S,N G I M,P F I K,P K M R,P K Q T,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K F R,k K G B,k D T R,k A A F,k I L A,k B L D,k D S R,k D A B,k E D F,k E A J,k E D J,k B J G,k A D G,k J O L,k J O O,k B J J,k J I S,k E Q M]),
  ([P O R T,P F G L,P F I K,P K M R,P M R S,N A B D,N G I M,P K Q T],[k A A B,k A A G,k A A K,k A A O,k A A Q,k K D J,k K G D,k A A F,k B T O,k I L A,k B L D,k D S R,k B Q D,k D G J,k E A J,k E O S,k F L J,k A D A,k I L J,k I L K,k E D F,k E D J,k B S S,k J M O,k K E K,k F L M]), ([N I K Q,P Q S T,P M R S,P M O R,N D F G,P K Q T,P I M Q,P B D F,P F I K,N F I L,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A S G,k D Q D,k A A F,k D S R,k E A E,k J F T,k J G A,k D S F,k D I S,k D M J,k B I D,k G A G,k G A Q,k E R J,k F E J,k E L D,k F F G,k G O S,k G R B,k B R M,k D G A,k F R G]),
  ([P I K Q,N F I L,P K Q T,P F I K],[k A A B,k A A J,k A A K,k F J M,k J D A,k D M R,k D E O,k E R R]), ([N G L M,P F G L,P K Q T,P K M R,P M R S,P B D F,P F I K,N F J Q,N O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K F J,k A S G,k D Q D,k A A F,k I L A,k B L D,k D S R,k B E D,k E D F,k B B J,k E A J,k E D J,k E D Q,k E B D,k K E J,k I O R,k K G G,k E A E,k J F T,k K G F,k D I S,k D M J,k B M D,k G A G,k G A Q,k E R J,k F E I,k F E L,k E L B,k G O S,k I B L,k B R M,k D G A,k F R G]),
  ([N B D G,N B J Q,P G O R,P G L M,N E K M,N D E O,N A B D],[k A A J,k A A Q,k B Q Q,k B Q S,k G J A,k A G I,k G E S,k I F A]), ([N I K Q,N B J K,N G I M,P B D G,P M O R],[k A A Q,k E A E,k J G A,k G A R,k D K I]),
  ([P F G L,N A B D,P F I K,N G I M,P K Q T,P K M R,P M R S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K F J,k K F I,k K G E,k A A F,k B T O,k D J G,k I L D,k B L D,k B M A,k B Q I,k E G E,k E Q J,k J L M,k B O A,k B O B,k K G I,k F B J,k I Q A,k I L J,k I O K,k F F G,k F L E,k F O M,k D M E,k B R L,k B T E,k D R E,k E E B,k E G L,k E L J,k E Q B,k A R A,k B E M,k I T F,k I B Q,k G E T,k K G J,k G B G,k G F I,k K G K,k B S K,k A J R,k A S S,k F F B,k F M J,k B R D,k A S R,k D K D,k G D B,k F Q O,k E K R]), ([N B J K,N F G L,P M R S,N I K Q,N F J Q,N G I M,P B D G],[k A A G,k A A Q,k K G K,k A A F,k B G I,k E A E,k E G E,k B G G,k G A R,k D K J,k D K K,k D K M,k K E E,k J I F,k D E J,k K E A]),
  ([N A B D,P K Q T,N G I M,P M R S,P K M R,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K F I,k K G L,k D T R,k E E G,k A A F,k B T O,k D M R,k D S R,k A R I,k B K I,k D R G,k E Q J,k K G G,k D S I,k B G I,k E A E,k B G G,k K A J,k F A A,k A I O,k A I M,k B Q Q,k K G M,k E L D,k F F L,k A B K,k B R J,k G A J,k F E J,k G O S,k G R A,k D E J,k F R F,k B R R,k E S B,k D O I,k D O J,k D O K,k D O M,k J G A,k J I F,k F F A,k E G E,k F F O,k B I L,k K E E,k J K D,k E G I,k D O L,k B M E,k F D E,k B G Q]), ([P E J K,N G L O,P M R S,P I M Q,P A B D,N B D G,P K M R,P K Q T,N I K Q,P L R S,P L M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D A S,k F L J,k D L I,k D T R,k A A F,k E G T,k I L A,k D S R,k G G R,k A J M,k E A J,k E O S,k I K K,k I K R,k D I D,k F R M,k E I R,k E I S,k I L J,k G L L,k G O J,k E D F,k D B E,k D B F,k J I S,k J F T,k J I E,k E D Q,k F L M,k J O O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N G L M,N B D G,P K M R,P M R S,P I M Q,P A B D,N I K Q,P F I K,N I M O,P K Q T,P J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K D J,k D Q D,k A A F,k A A S,k I L A,k B L D,k D S R,k E G R,k B E D,k E D F,k E A J,k E D J,k D G D,k J F S,k E K D,k B E E,k E D T,k K G Q,k B T E,k D G J,k E Q B,k E I E,k E I F,k I B L,k I G T,k D D J,k D D K,k J F T,k J I E,k E D Q,k J O O,k E R B,k I K A,k F R R,k D G M]), ([N E J K,P M O R,P G L M,P K Q T,P A B D,P G I K],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k D G J,k G O S,k A A D,k A T K,k E I F,k D E J,k D E L,k A T J,k I L J,k D F A,k F O M,k I J M,k E E B,k I S Q]),
  ([P M O R,N I K Q,P K M R,P M R S,P K Q T,P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K F I,k K G O,k D T R,k D J G,k B L D,k D S R,k E A E,k J G A,k B O A,k E B D,k D K I,k E J K,k K G R,k K G S,k E G T,k E O S,k F L E,k G G R,k F R K,k I L J,k D A E]), ([P E J K,P G I K,P A B D,P G L M,P K Q T,P K M R,P M R S],[k A A B,k A A K,k A A Q,k F L J,k D J G,k D S R,k I L J,k E O S,k K A J,k F R K]),
  ([N I K Q,P K Q T,P M R S,P K M R,P F I K,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A Q,k K G O,k K G T,k A R F,k A A F,k A T K,k E A E,k A A D,k E D F,k A T J,k K I A,k D F A,k D G J,k G O S,k A K O,k E I E,k E I F,k D E J,k I I E,k I J M,k I J Q,k I L J,k I S M,k D K Q,k E Q T,k F R R,k F R T,k G J A,k D A T]), ([P K Q T,P K M R,P M R S,P F I K,N G I M],[k A A B,k A A K,k K G O,k K I B,k D J G,k J D A,k K F B,k E J G]),
  ([P I K Q,P A B D,N E J S,N G I M,N F K M,N M Q R,P B D F,N G K R,N E J O,P F I Q,P F I K,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A S R,k I A M,k D Q D,k D T R,k A A F,k A A S,k A A D,k D J G,k I L A,k I L D,k E J J,k A K K,k E G R,k D E O,k D E Q,k D F B,k E J D,k E J E,k E J F,k E A J,k D E J,k D F S,k G T Q,k I O F,k I L K,k I O R,k I T G,k E K A,k D K D,k E D J,k E G J,k E J K,k G J G,k J B G,k D A S,k D D L,k I T F,k E G L,k F O M,k E A T,k I B O,k E F T,k B L L,k E R E,k I I I,k D J M,k F S T,k F T F,k G L B,k F Q Q,k D B D]), ([P G L M,P A B D,P B D F,N G I M,P F G L,P M R S,N I K Q,N K Q T,N E J O,N E J S,P K M R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k B B K,k D L M,k I I E,k A A F,k A A D,k A T K,k D E B,k I L J,k B L D,k A T J,k A E G,k E Q T,k J L E,k E B D,k D F A,k F R R,k F R S,k F S A,k E J O,k G J B,k D J O,k D B E,k G T Q,k I G E,k J F T,k J I F,k E G L,k D B I,k F O M,k E A T,k G J O,k G L S,k I G I,k E F T,k B A O,k E R E,k G L E,k F T A]),
  ([P A B D,P B D F,N G I M,P M R S,P K M R,N E J K,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A Q,k B L J,k E J A,k K I D,k D G J,k A R F,k A A F,k A A D,k D J G,k I L A,k B L D,k B L I,k E I B,k E I D,k E I E,k E J D,k E J F,k E A J,k E B D,k J A Q,k J B B,k J B K,k B G G,k D J E,k K I E,k E A E,k G O S,k D E J,k K I F,k E D F,k E D J,k J G A,k I O R,k D J A,k D E O,k I A O]), ([P D F I,P A D E,P L O R,N I L O,N E J K,N I M R,P F G O,P K M R,P M R S,P I M Q,P B D F,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A Q,k K D J,k F A R,k G A Q,k D Q D,k D Q R,k A A F,k I L A,k D R A,k I Q S,k F F L,k E A J,k E E B,k G R B,k J M L,k D G A,k E L B,k F R G]),
  ([P F I L,P M O R,N F J R,P L M Q],[k A A B,k A A G,k A A K,k A A O,k A A F,k I L A,k E A J,k I L K,k I O R,k J K R,k A T R]), ([N G L M,N I K Q,P K M R,P M R S,P I M Q,P B D F,P F I K,N E J K,N K Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k E A G,k J J Q,k A S G,k A A F,k D J G,k I L A,k B G I,k G O S,k E D K,k B E D,k E D F,k E A J,k B F B,k J O G,k J F S,k E F B,k E D Q,k E D M,k F B J,k J F T,k J J R,k K I J,k D I S,k D M J,k E R J,k B R M,k D E L,k K I I]),
  ([N I L O,N G I O,P M R S,P G L M,P B D F,P F I K,N F I L,P K M R],[k A A A,k A A B,k A A G,k A A K,k B B M,k D I S,k D T R,k G A Q,k F A A,k F F L,k D I D,k I L J]), ([P M O R,N F I L,N I K Q,P M R S,P B D F,P F I K,N E J K,P K M R,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k K G T,k K I G,k D T R,k D M R,k B L D,k D R A,k E A E,k J G A,k J O G,k E B D,k G O S,k B D A,k D K I,k D O I,k K I K,k E B K,k E S B,k K I L,k J F T,k E G L,k F O M,k J I G,k G R A,k I L J,k B R R,k K E I,k D E J,k E L B,k F R F]),
  ([N I M R,P D E F,P B J Q,N E G L,P I M Q,P I M O,N G I M],[k A A A,k A A B,k A A J,k A A K,k A A M,k D O J,k D R Q,k D T R,k D M R,k E R J,k E S B,k E R L,k E R M,k D M M,k B R R,k K E G,k F R F,k E L J]), ([P B J K,N I O R,P M R S,N I K Q,P I M O,N G I M,P G L M,N E J K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F F L,k D T R,k A A F,k D M R,k B G I,k B L D,k D R A,k D S B,k E A E,k J G A,k G R A,k I L J,k B G G,k E B D,k A F D,k G O S,k E G E,k K A J,k D E J,k F A A,k K I G,k E R L,k E R M,k K I O,k A I O,k K E E,k J I F,k A I M,k E L B,k B Q Q,k F R F,k B R R,k E S B,k D O L,k D O M,k F D E,k G E D,k I M L,k B I A,k F F R,k E F T])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P D E F,N F J Q,N A B D,N B J K,P M R S,P K M R,P G L M,N I K Q,P O R T,N I Q R,N G I M],[k A A B,k A A J,k A A K,k A A Q,k K E E,k G A K,k D M R,k E A E,k E R Q,k K E I,k J B K,k G Q J]), ([P I M R,P F I O,P K M R,P M R S,P D E J,N D F I,P G L M,N L R T,N F I L,N E F G,N A B D,N B J K,N I K Q,P O R T,N I Q R,N G I M,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B S I,k D I Q,k J I F,k B I I,k D J E,k B F A,k A A F,k D J G,k E F F,k A S K,k J G R,k E O B,k E T G,k K I R,k A B R,k D E J,k D E O,k D F A,k I L J,k K F T,k I A Q,k J L A,k I G E,k B I A,k E M G,k E M O,k E F T,k G T O,k J M G]),
  ([N F I L,N I K Q,P K M R,P M R S,N G I M,P B D F,N E J K,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A Q,k K I B,k K I G,k K I M,k D G J,k A A F,k D J G,k B G I,k E A E,k E A T,k E D F,k E G E,k B G G,k G O S,k J J S,k K I Q,k G A Q,k B S I,k D I T,k D J D,k J J O,k K I S,k D J B,k D K J,k K E I,k G R A,k J L A,k J L E,k E T E,k E O B,k G R T,k K I R,k D E O]), ([N I M R,P F I R,P B D F,P J Q S,N K Q T,N L M Q,P G L M,N F K M,P D E J,N A B D,P J K M,P K M R,N B J K,P G I K,N D E I,N G I M],[k A A B,k A A J,k A A Q,k K D J,k D G F,k B D E,k D K J,k E B G,k B R L,k B L D,k E B M,k G A R,k J M D,k E B D,k B Q Q,k E T K,k G J G,k I G T,k E G I,k B M B,k E L K,k J A G,k G F D]),
  ([N J S T,N F J Q,P F I M,N G I M,P J O Q,P Q R T,P J K M],[k A A G,k A A O,k J M G,k A A F,k J M B,k E F T,k E B B,k I O T]), ([N I K Q,P B D F,P K M R,N G I M,P M R S,N E J K,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A Q,k K I B,k K I G,k K I T,k D G J,k D Q S,k A A F,k D J G,k I L A,k B L D,k D Q K,k E A E,k E F F,k A R I,k G Q B,k B K I,k E A J,k E B D,k E A M,k A T A,k I L K,k K I K,k F F L,k J L A,k J L E,k G A M,k F B E,k F B G,k I M Q,k I O K,k K J B,k F B K,k J B G,k J B K,k D K J,k K J A,k K E I,k D E S,k G Q J,k G A K]),
  ([P G L M,N E K M,N E F I,N A B D,P F K Q,P A B J,P J Q S,P I K Q,N M Q S,P E G L,N F K M,N E J Q,N I K M],[k A A B,k A A G,k A A J,k A A K,k G Q J,k I B I,k D M G,k I L A,k A M G,k E G I,k I L D,k A M K,k A M F,k E L K,k I B D,k G E S,k G F K,k D K D,k G J A,k G A E,k B Q Q]), ([P J S T,P J K M,N A B D,P I K Q,N B J K,P E G L,P F I K,P M R S,P K M R,P B D F,P D E J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A S S,k B L J,k F O B,k J L E,k B R L,k A A F,k E T K,k G B E,k D J G,k I L A,k B L D,k A S R,k B L I,k E T G,k I I E,k F B K,k E A J,k I A M,k J B A,k J B B,k J B K,k B L G,k K J E,k D K R,k E D F,k E D J,k G B G,k F O M,k J K R,k I B L,k B Q S,k E E B,k E L J,k A G O,k G M T,k B Q T,k G F J]),
  ([P J K M,P E G L,N G I M,N A B D,P I K Q,N B J K,P F I K,P M R S,P K M R,P B D F,P D E J],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k J L A,k J L E,k K J F,k A A F,k D J G,k B L D,k E T G,k J M B,k F B E,k F B G,k I A M,k E D I,k I M O,k G Q F,k I B I,k K J B,k E G G]), ([P J Q S,N J S T,P I K Q,P M O T,P F I K,N F I L,P L O R,P I L O,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k D T R,k E T G,k D M R,k J M T,k F M D,k I A M,k J F M,k D E O,k B J T,k E R Q,k B K A,k J B A,k J O B]),
  ([N J S T,P E G I,N E I L,N D I M,P D G O,N G L M,P M R S,P L O S,P I L O,P L O R,P I K Q,P F I K,N F I L,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A O,k K D J,k F K L,k J G F,k B E Q,k D T R,k A A F,k D K R,k E D I,k E E R,k J D J,k A J M,k K J I,k B F E,k B J D,k J G O,k J L F,k J L G,k J O B,k G L K,k E D M,k E E B,k E T T,k G O B,k I J I,k J J K]), ([P E G L,N B J K,P F I K,P M R S,P B D F,N G I M,N E J K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K D J,k G A Q,k B L J,k K I D,k K I G,k K J D,k B R L,k D G J,k D T R,k G B F,k G B I,k A A F,k G B E,k D J G,k D M R,k I L A,k B L I,k K J G,k D D E,k D J Q,k E A J,k G R A,k G R B,k I L K,k A S A,k B E D,k D A B,k D K R,k E D F,k E D G,k E D I,k A G O,k B S I,k D I S,k A D G,k G B G,k J O G,k J O I,k B Q T,k B Q S,k E D Q,k E D R,k G D F,k K J J,k E O D,k E Q M,k E T K,k J A S,k J B A,k J B B,k J J A,k B D B,k J O B,k E E B,k E B M,k G M I,k G M T,k I G A,k G F J,k D E O,k E L K,k E R M,k J A D]),
  ([P D E F,N D G M,N K Q S,N D F G,N J Q S,P M R S,N J Q R,P I L O,P I K Q,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k A S S,k A A F,k D M R,k A R O,k E R L,k E R M,k I M O,k A R S,k A S J,k J L I,k J E I,k J F M,k E F T,k D I G,k E G L,k I O M,k J M O,k D L D]), ([N J Q S,N K Q S,P M R S,N E J K,N D F I,N D F G,P I K Q,P F I K,N B J K,P B D G,P G L M,P K M R,P J R S],[k A A A,k A A B,k A A G,k A A K,k J L E,k B J S,k D T R,k G D E,k I L J,k A R I,k D I S,k K J L,k D E J,k D E O,k F I K,k G Q R,k J G R,k D J B]),
  ([N D E F,N F J Q,P A B J,P G L R,P F K Q,P B E F,N E F G],[k A A B,k A A K,k A A M,k D E J,k A T K,k I R O,k A T J,k E L J,k D F A,k G F K]), ([P F I L,N B F I,P A D E,P B D G,N F K M,N M Q R,N E F O,P I K Q,N D F K,P J O Q,N F J S,P M R S,P I M O,N F J Q,P G L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k B E Q,k D T R,k A R I,k I O F,k A A F,k I L A,k B E O,k A S B,k E A J,k D O D,k J A S,k A T A,k E L T,k I O T,k D F Q,k E F T,k B L L,k E R E,k J B O,k D J M,k G S O,k G S Q,k D L F,k D F S,k G B T,k F Q M,k F T D])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P O Q R,P E G M,N F K M,N M Q R,P A B F,N E F O,P B D G,N D F K,P J O Q,N F J S],[k A A M,k A A Q,k E R E,k J B O,k B L L,k G S O,k D J M,k D L F,k F T D,k G B T]), ([P F G M,N B F I,P B D G,N M O R,P I M O,N F J Q,N F K M,N M Q R,P A B F,N E F O,N D F K,P J O Q,N F J S,N D E G,P M R S],[k A A G,k J A S,k A A F,k D F Q,k K J R,k E F T,k I O M,k I O T,k D L D,k G B S]),
  ([N B J Q,N F J Q,P F I K,P K M Q,N F J S,P M R S,P B D G,N M O R,P I M O,N F K M,N M Q R,P A D E,P I K Q,P G L M,P D E F,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k I O O,k A S S,k G F Q,k J B A,k D T R,k E E F,k A R F,k I O F,k A A F,k G E Q,k D M R,k A S R,k A E R,k I L B,k D K E,k D O E,k E A B,k E G E,k E L Q,k E L S,k G F D,k G F F,k E L T,k B L G,k I M O,k D F K,k A F E,k G D S,k K J Q,k B R K,k K J S,k D D R,k J E G,k J E Q,k J D B,k G F G,k E G I,k J O D,k B M E,k D K O,k B K G,k I A G]), ([P J S T,N B J K,P M R S,P B D F,N G I M,N E J K,P F I K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k G A Q,k B L J,k K I G,k K J D,k K J K,k B R L,k D E E,k D G J,k D T R,k A A F,k G B E,k D J G,k I L D,k B L B,k B L D,k B K D,k A I I,k B L I,k A S S,k E T K,k D O T,k A G F,k F B K,k B K E,k A S R,k B Q Q,k J B A,k J B B,k J B K,k B L G,k K J M,k A Q Q,k A T T,k I A M,k I O F,k A K K,k D K D,k D O D,k G A E,k E S B,k B R R,k D F L,k D F M,k J D L,k K J O,k E G L,k J M O,k E A T,k E G E,k K J T,k E L K,k E G I,k J O D,k B M E,k E A D,k B K G,k I O Q]),
  ([P D E F,N B J K,P M R S,P B D F,N G I M,N E J K,P F I K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k G A Q,k B L J,k K I D,k K I G,k K J D,k K J K,k K K A,k B R L,k D T R,k A A F,k G B E,k D M R,k I L D,k B L B,k B L D,k A I I,k B L I,k D O T,k A G F,k E R L,k E R M,k E R O,k E R Q,k B Q Q,k I M O,k I O F,k D S T,k J B A,k J B B,k J B K,k D O D,k K J M,k E A I,k E S B,k B L T,k B R R,k D F L,k J M G,k J D L,k E F T,k E G L,k B K L,k J M O,k I O Q,k E A T,k E G E,k E A D,k K J T,k J O D,k E L K]), ([N F J Q,N J Q R,N E J K,N D F I,N D F G,P I K Q,P F I K,N B J K,P B D G,P G L M,P K M R,N D E F,P I L R,P M R S],[k A A B,k K D J,k A T S,k I R S,k D G J,k D S T,k B S I,k D E O,k A B R,k F J L,k I A M,k K J M,k E M K]),
  ([P F J Q,N B J K,P I K Q,P M R S,N E J K,P F I K,P B D G,P G L M,P K M R,N D E F,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k K D J,k F A M,k D T R,k A A F,k D J G,k I L A,k A I I,k A J I,k F B G,k E A J,k F D B,k J L E,k I T M,k I L K,k E F B,k D E O,k K J M,k F J L]), ([N B J K,P B D F,N E J K,P K M R,P M R S,P F I K,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k G A Q,k K I G,k K J D,k K J K,k K K B,k B R L,k D G J,k A A F,k G B E,k A T K,k I L A,k I L D,k A I I,k A S S,k A F K,k D O T,k A G F,k A T J,k A M J,k A S R,k B Q Q,k D F A,k B S A,k D G B,k K K E,k I O F,k K K D,k D K D,k E L J,k E M J,k G F K,k I A M,k G A E]),
  ([N D E F,N J K M,P K R S,P B J K,P M R S,N D F I,N E J K,P I K Q,P F I K],[k A A A,k A A B,k A A G,k A A K,k A F K,k B T F,k D G K,k D T S,k A A F,k I L A,k E A J,k G R B,k I L K,k B S A,k A J A,k D E O,k D J Q,k E O L,k F D Q,k G Q R,k I A M,k G Q S,k D J A,k D J B,k E M K,k B R G,k J G R,k A B G,k F I K,k E L E,k B S R,k J F K,k I L J,k E D F]), ([N E G L,P B J K,N K Q S,N M Q S,P M R S,P I M Q,P D E F,N G I M,N I K R,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K D J,k D O F,k E E O,k D T R,k E E F,k A A F,k D J G,k D M R,k A F D,k E S B,k A F M,k E R M,k B R R,k D F L,k E S R,k I O E,k F R F,k J D L,k E G L,k J M O,k E A T,k E G E,k K I O,k J G R,k E L K,k E G I,k J O D,k B M E,k D Q T,k B K G,k E L A]),
  ([P B D F,N E J K,P M R S,N G I M,P F I K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k B L J,k F O B,k K J D,k K K F,k D T R,k A A F,k D M R,k I L A,k I L D,k D R A,k B L I,k A S S,k B F R,k F A M,k A E S,k F F L,k E A J,k A F D,k A S R,k F F F,k K K G,k G R B,k I L K,k E R M,k E R Q,k E R S,k D I T,k A S J,k I O F,k J A L,k J B A,k J B B,k D O D,k J I T,k B L G,k E S B,k K K I,k G Q J,k B E E,k E D F,k E D I,k E D T,k J M O,k J O B,k J G Q,k E E B,k E L K,k F R F,k B R T,k B S A,k I D Q,k E S K]), ([N G L M,N E I L,P K R S,P B J K,N B D F,N D E G,N K Q T,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A O,k B T E,k D Q D,k A A F,k A D L,k B E D,k D R G,k E D F,k G Q A,k J O G,k A F I,k B R F,k E D Q,k B Q I,k A B G,k E G R,k E L E,k D G A,k J F J]),
  ([P B J K,N E J K,N B D F,P F I K,N K Q T,P K M R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k B L J,k F F L,k D G J,k D T R,k A A F,k A D L,k I L A,k B L I,k E A J,k G R B,k I L K,k D A I,k D B O,k F G R,k A K J,k E S B,k K K K,k G R A,k I L J,k A G G,k D F L,k K A J,k E A E,k J D L,k F G O,k I A M,k E G L,k E I D,k J M O,k B Q K,k D T D,k A G A,k G Q S]), ([P E J Q,P F L M,N D E L,N E J K,N B D F,P M R S,P K M R],[k A A B,k A A J,k D G J,k E I D,k E T G,k B Q K,k J L E,k A G A,k G Q S]),
  ([P I K Q,P I M O,P D E J,N B D F,N E J Q,P F I K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A S S,k I A M,k A A F,k A D L,k A D O,k A T K,k A S R,k D B Q,k G G Q,k A T J,k B Q I,k D A M,k D B R,k E I B,k E I E,k G K M,k G T Q,k A L R,k I O T,k E F T,k E R E,k I I I,k F S T,k G K S]), ([N M O R,P G L M,P M R S,P K M R,N E J K,P F I K,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F O B,k B B I,k E A T,k K I D,k K K J,k D D M,k D G J,k A R F,k A A F,k A T K,k D M R,k A D L,k K K L,k A D R,k D T D,k A T J,k G B E,k D A M,k D B R,k J R I,k K K M,k A I R,k A K O,k G A M,k K K O,k G A L,k B G I,k E A E,k D F J,k B G G,k G A T,k G O S,k K A J,k D G I,k A E B,k A F I,k I L J,k A M M,k D A R,k B Q I,k E Q T,k J L A,k J L E,k E I E,k F R R,k F S A,k F S D,k E J O,k I G B,k I G M,k I I E,k B S M,k G J A,k A J S,k B S L,k I M M,k I S M,k I G E,k J I F,k D B I,k G L S,k E F T,k E R E,k I I I,k F S T,k G K S])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N I K Q,P M O R,P D I K,P K M R,P M R S,N B D F,P G L M,N D E G,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k D G J,k D M R,k I L A,k B G I,k B L D,k E A E,k B F B,k B O A,k G O S,k K A J,k E F B,k A F I,k I L J,k E T J,k A E E,k B Q I,k E Q Q,k F O M,k I F L,k D A R,k E I E,k F R R,k E G L,k F S D,k I G D,k G J A,k I T F,k B S K]), ([P F G L,P G L M,N B D F,P M O R,P M R S,P K M R,N D E G,N B J K,N E J K],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A S B,k D E F,k G B J,k G Q A,k G B E,k B T O,k I L J,k B L D,k A R T,k B K I,k A E B,k A F I,k E Q R,k F O M,k J K R,k B O A,k K K M,k B Q I,k E G L,k E Q J,k I B Q,k F R R,k B M T,k G J A,k I O L,k D A S]),
  ([P G L M,N E J K,P F I K,P M R S,P K M R,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k B L J,k K I D,k K K J,k K K Q,k D D M,k A R F,k A T K,k B L I,k A D L,k K K L,k A D R,k A T J,k B R L,k D A M,k D B R,k A B B,k A I R,k A K O,k G A L,k K K R,k K K S,k A R I,k K A J,k D A I,k F G O,k F G R,k G L O,k J M O,k E O I,k E G L,k J K R,k J D L,k G R A,k D F L]), ([N E J K,P K M R,P M R S,P F I K,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B L J,k K I D,k K K J,k K K T,k D G J,k A A F,k A T K,k I L A,k B L D,k B L I,k A D L,k K K L,k B E D,k D O T,k D R G,k E D F,k A T J,k E A J,k E D J,k A E T,k G Q A,k J O G,k D B R,k G B K,k E D Q,k A K S,k A F I,k G A M,k B Q I,k E I D,k E I E,k I B L,k I G F,k D G A,k I T K,k J F T,k D B O,k I A M]),
  ([N B D F,P Q S T,P E J K,P A D E,P K R S,P G O R,P F I K,P I K Q,N F I L],[k A A A,k A A B,k A A G,k A A K,k D A I,k D T R,k I M F,k E M T,k G L I,k E M D,k E M S,k G G R,k I J K,k B S G,k I R F]), ([P I K Q,P D G I,P A G I,P K R S,P E J K,P L O R,N F I L,P F I K,P M O T,P M O R],[k A A A,k A A B,k A A J,k A A K,k A A O,k K D J,k A S S,k D T R,k E E E,k A L M,k D J G,k I M F,k A S R,k E S R,k E R S,k F R D,k D E O,k F J L,k F J O,k J M L,k J O B,k E E B,k K L B,k F A M,k A J A,k B S I,k D I S,k A I T,k J F J,k E O T,k F E K,k I J K,k F R K,k F Q T,k G A I,k B Q T,k E K M,k B Q S,k G E O,k G M T]),
  ([P B E J,P D F I,N F I L,N B E I,N I K Q,P L R S,P M O R,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k D T R,k D S R,k E K F,k E S R,k F E I,k F Q L,k G G R,k J I E,k J M O,k B S G,k E E B,k I Q Q]), ([P F I M,P M O R,P D F I,P I M Q,N D E K],[k A A J,k A A M,k A A O,k G L J,k G I R,k E T S,k I F R]),
  ([N G L M,P E J K,P I M Q,N F I L,N K Q T,P K R S,P F I K,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k E D J,k A S G,k E E Q,k D L I,k D T R,k A A F,k I L A,k A Q J,k E S R,k B E D,k D A B,k D K R,k D S F,k E D F,k E D I,k A Q I,k A G J,k G G R,k B B L,k A D G,k A J M,k J O G,k E B K,k E D Q,k K L D,k J F S,k J F T,k B E E,k E D M,k D G A,k D I S,k E D T,k J J R,k F E B,k K L E,k G A G,k B Q I,k D A G,k E I G,k K L F,k I Q S,k E E B,k F L S,k J I G,k G J B,k E O R,k D B E,k F R M]), ([N I K Q,P M O R,P B D F,P E J K,N D G L,N G I M,P I L O],[k A A A,k A A B,k A A K,k A A O,k A A Q,k K D J,k D T R,k D J G,k D S R,k J F T,k J G A,k E G L,k D K I,k J M O,k E O R,k F E I,k F R K,k G A I,k B Q Q]),
  ([P M O R,P K M R,N G I M,P M R S,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k B L J,k K I D,k K L A,k D T R,k A A F,k D J G,k I L A,k B L D,k D S R,k B L I,k F L F,k E A J,k B O A,k E B D,k E S R,k I L K,k B I A,k A F M,k G G R,k K L G,k D E O,k I L J,k F J O,k A I O,k D A E,k D E J,k D I D,k A I M,k F J B,k B B M,k K L I,k F I Q,k F J L,k J D L,k J M O,k E G L]), ([P Q S T,P B F I,P I M O,P E O Q,P E F I,N D F I,P M R S,N I J Q,P E J Q,P B E J],[k A A G,k A A M,k F E M,k A A F,k J G R,k D J B,k F F E,k G D Q,k E F T,k F E O]),
  ([P B E J,N M Q S,P E J K,P O R T,N K Q S,P I M O,P E O Q,N D F I,P M R S,N I J Q,N F I L,N A E F],[k A A A,k A A B,k A A G,k A A K,k B S S,k E E O,k E E F,k A A F,k A Q J,k E K F,k A B E,k B R K,k K L K,k E G I,k J O D,k B M E,k D S Q,k B K G,k F E G]), ([P I K Q,P E J K,P O R T,P M R S,P I M Q,P I M O,P B D F,N D G L,N F I L,P K M S,P E F G,P A D F,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A S L,k E M T,k D T R,k E E F,k A K K,k F I Q,k A A F,k E R I,k D E B,k D J G,k I M F,k E O K,k F I K,k F J K,k F J L,k I A M,k I B S,k D K D,k D K R,k A E G,k E A A,k B L G,k F L J,k K L L,k I L J,k G A I,k G A J,k B Q Q,k B R J,k E J D,k E J M,k F R K,k E K O,k E Q B,k K D T,k D E A,k J G R,k E Q D,k E G I,k J O D,k B M E,k D M A,k B K G,k E O Q]),
  ([N I M R,N B E J,P B D F,N D G L,P I M O,P E F I,P I M Q,N G I M],[k A A A,k A A B,k A A K,k A A M,k A A Q,k D K J,k D D M,k D R Q,k D T R,k D J G,k D S R,k G A G,k G A I,k A Q J,k D J B,k B Q Q,k E J B,k E J D,k F R K,k K E G,k E Q B]), ([N B E J,N I K Q,P M R S,N G I M,N F G L,P E J K,P I M O,P E F I,P I M Q],[k A A A,k A A B,k A A G,k A A K,k A A Q,k B F A,k D T R,k B T O,k D E B,k D J G,k D S R,k E A E,k G A J,k K A J,k B R J,k G B D,k A B K,k A I M,k K L O,k J G R,k J I F,k E K Q,k E L B,k E O R,k K G M,k F R K,k B Q Q])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D F I,P I M Q,N I M R,P E J K,P O R T,P I M O,P B E J,N M Q S,P M R S,N I J Q,N F I L,N A E F],[k A A K,k A A Q,k D J B,k B S S,k D S R,k I B T,k F E I,k K L L]), ([P K M R,P M R S,N G I M,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B L J,k K L A,k K L J,k A S G,k D L I,k D T R,k A A F,k D J G,k B L D,k D S R,k F L J,k E A T,k E D F,k E F K,k E G E,k E B D,k E S R,k I L J,k I L K,k A F M,k A G J,k G G R,k D E J,k D E O,k A I O,k B S F,k D A E,k E O K,k F I K,k A I M,k K L M,k K L Q,k E K F,k F E I,k G G J,k B L G,k J I F,k D G F,k K L R,k F Q L,k F R I,k F E D,k G E J,k E F T,k A B M,k E L L]),
  ([P B J K,P I M Q,P A D E,P D E J,N I M R,P J K M,P K M Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k E K T,k G G L,k D Q D,k A A F,k F F G,k G E K,k F R G,k E F T,k D G F,k E L L,k F F R,k F S Q,k I A B]), ([P I M Q,N K Q S,P F G L,P I M O,P E G I,P E F I,P D E J,N D F G,P D F I,P F I K,P A D E,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k A I S,k A L A,k E E L,k E E F,k A A F,k I L A,k F G M,k A I R,k A K S,k B I S,k J M M,k B G B,k J F R,k E A M,k B G A,k E F D,k K L T,k G A M,k G A Q,k D G F,k B Q I,k E I B,k E I D,k E I E,k G R T,k I A B,k I A M,k I B O,k I Q R,k E F T,k E D T,k E R E,k I I I,k J I E,k A D J,k F S T,k F S A,k G L D,k D B F]),
  ([N B J K,P M Q R,P J K M,N E J M,N I K Q,N K Q S,P F G L,N I M R,P I M O,P E F I,P D E J,N D F G,N I O R,P D F I,P F I K,P E I K],[k A A B,k A A J,k A A M,k K D J,k A Q D,k D L L,k B I J,k G A Q,k G A S,k G R E,k D E E,k G A M,k B O J,k G Q A,k G Q B,k B Q I,k J M M,k D G E,k D G G,k B L G,k B R F,k E I B,k E I E,k D S I,k A O R,k E K B,k G R T,k I I G,k E I J,k I Q R,k G K R,k E D T,k J I A,k D B F,k D D K,k F S A,k G T L,k A D I,k E R D]), ([N K Q S,P F G L,P A D E,P E F I,P D E J,N D F G,P D F I,P F I K,N G I M,N K M R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k A L A,k E E L,k G O R,k E E F,k A K J,k I L A,k B K O,k B K R,k F G M,k A K S,k B I S,k J M M,k E A T,k B G B,k B I R,k E A M,k K M A,k B G A,k B G F,k B G G,k E M E,k B F R,k E B D,k E B E,k K M B,k B L G,k A F A,k E K S,k F F Q,k F R G,k G T I,k G T L,k I Q T,k D G B,k E D T,k J I A]),
  ([P B J K,P F G L,P D F I,P I M O,P F I K,P J K M,P J K O,N D F G,P B D J,P K Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A I S,k E E G,k A A F,k I L A,k E K S,k F F G,k F F J,k D S R,k B K I,k A B D,k B M F,k E G F,k F F O,k E A M,k B Q I,k F F M,k E G I,k F A L,k F B L,k F F K,k J I B,k I M T,k E D S]), ([P K O S,P A B D,N K O Q,P J K O,P O S T,N E J T],[k A A J,k E R A,k I J T,k F R R,k D G L]),
  ([P E F I,P D E J,P F I K,P D F I,P B D J,N G I M,N K M R,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A L A,k A I S,k A K I,k E E L,k D T R,k E E G,k A A F,k E R K,k I L A,k B K O,k B K R,k F G M,k D S R,k A K S,k A I R,k B I S,k E S B,k B K I,k B R M,k D E J,k E A T,k B G B,k A F I,k E A M,k B G A,k K M D,k B J E,k K M E,k B J D,k G A M,k G A Q,k G A S,k E M K,k D G F,k B Q I,k B R F,k I B O,k E I B,k E I E,k E I F,k E K B,k E F T,k G R S,k G R T,k I G S,k B L M,k I I I,k I Q R,k E G F,k E D T,k K M F,k J I D,k D D K,k I A A,k E R E,k A D J,k F S T,k F S A,k G L D,k D B F]), ([P B E J,P D F I,P F I K,N G I M,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A O,k E E L,k A D R,k B K R,k F G M,k F E F,k F D I,k E A T,k B G B,k E A A,k D G J,k G I F,k B G A,k G O S,k K M G,k D B O,k D M M,k A D L,k F A Q]),
  ([P D E O,P F G L,N I J M,N G K M,P E J K,P K R S,P J K M,P A B D,P A D E],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A Q D,k D L I,k E E G,k E I K,k E I L,k E I M,k I L A,k E O O,k G S I,k B K I,k I D F,k I I S,k I J A,k F R M,k E I J,k E A M,k E B R,k E B S,k I R E,k I J E,k I K F,k E D T,k G K R,k J G I,k D B F]), ([P D F I,N K M R,N G I M,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K M I,k A S G,k E E L,k G I A,k D T R,k E E G,k A A F,k I L A,k B K R,k F G M,k D D M,k G A G,k B I S,k B A S,k B K I,k E A T,k B B D,k B G B,k E A A,k E O O,k E S Q,k F L E,k F L G,k G S F,k E A M,k B G A,k E F I,k K A J,k G G R,k E F T,k E G F,k D A A,k B Q I,k F L Q,k F L L,k F R D,k F R M,k K M J,k G K F,k G K G,k G K L,k I Q R,k D B J,k E D T,k J I D,k D B F,k G L D,k G L F,k E Q E,k F S R]),
  ([P E O Q,P D J O,P A B D,P J K M,P O Q R],[k A A B,k A A J,k A A M,k A A O,k E I K,k E Q E,k G K L,k F S R,k D B J]), ([N D E J,P O S T,P E I M,N G I M,P D F K,N D E M,P F I R,P I R S,P A B D,P M R S,P F I L,P J K M,P J K O,P D I M,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G J R,k D G J,k D T R,k E E G,k E E J,k A A F,k D E B,k I L A,k I T T,k D S R,k A Q D,k F L E,k F L L,k B A R,k B K I,k E F T,k J A E,k E A M,k F L Q,k A J L,k I M Q,k A J F,k K M L,k I D F,k I O A,k G K I,k A E A,k E I L,k E I M,k F S M,k E J Q,k I I T,k I J D,k I K E,k E L L,k J A G,k B K K,k G K O,k E A R,k I J E,k E B D,k E B Q,k G O O,k G G K,k J M J,k I R K,k B G T]),
  ([P D E J,N B D I,P A B D,N K M R,P F I L,P E F O,P I M O,P E I M,N B D F,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E E G,k A A F,k A D L,k E I B,k E I D,k E I E,k A T K,k I L A,k B K I,k A L O,k I B O,k A T J,k E A M,k E F T,k D B R,k I M Q,k I I I,k G S A,k E R E,k I S G,k F S T,k D B F,k G L D]), ([N B D F,N I M R,P A B D,P M R S,P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K D J,k B D E,k K L S,k D Q D,k A A F,k A D O,k A T K,k E B M,k B K O,k B K R,k D S M,k K M K,k E G R,k A T J,k D S Q,k B I E,k E A T,k A E F,k D A I,k D A K,k D G F,k D A M,k D G G,k D B I,k A O R,k G J O,k E I J,k K M O,k D G J,k K M M,k F L G,k E G F])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N I M R,P A B D,P M R S,P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K L S,k K M Q,k E E G,k A A F,k A A D,k A T K,k D J G,k I L A,k B K O,k B K R,k D S M,k K M K,k B K I,k A T J,k E J D,k F R K,k E A T,k D J B,k E A M,k D F A,k E O O,k I O T,k D G J,k E F T,k E I B,k B L M,k G R T,k G S A,k D E O,k D J J,k I O D,k E J I]), ([P A B D,P M R S,P F I K,N G I M],[k A A A,k A A B,k A A J,k A A K,k A A O,k K L S,k K M R,k D Q D,k A T K,k D J G,k I L D,k B G A,k E G R,k A T J,k B G B,k I S F,k D F S,k I M D,k A O G,k E J B,k I I Q,k D A M,k E I L,k G K I]),
  ([P I M R,P O S T,P B D F,P M R S,P F I K,N K M R],[k A A B,k A A K,k A A O,k B G A,k D J G,k B G B,k A S O,k I M D,k J B S,k A J G,k F D A]), ([P E J K,P O Q R,N F J M,P F I K,N D F I,P M R S,N A B D,P B E O,P O S T,P D G I,P A G I,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k A Q D,k D T R,k E E G,k A R F,k I L A,k F E O,k F E F,k D S R,k F Q S,k B K I,k I D F,k F R B,k G A I,k F D I,k E A M,k E K L,k B Q Q,k I I T,k I J D,k I R I,k E D D,k I J A,k G O D,k E D T,k J M J,k I J B,k I M J,k I M K,k J I E,k D I T]),
  ([P E F I,N E J M,N J O S,N D F I,N G I M,N E O Q,P F I M,P F I K,N E J R],[k A A M,k A A Q,k I B T,k I F I,k E B D,k B G G,k J L B,k D J E,k G T I]), ([P F J O,P O S T,N G I M,P F I K,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K L S,k K M S,k D T R,k E E G,k A A F,k A T K,k A T M,k B T O,k D J G,k D M R,k I L A,k D S R,k B Q A,k D S M,k K M K,k B K I,k A T J,k B I R,k E Q I,k A J G,k A L Q,k E R L,k B I Q,k B Q D,k B Q J,k E A M,k A J F,k A L O,k A F K,k D F A,k F B B,k F B D,k F B F,k F B T,k G D M,k K M T,k B J K,k J K Q,k I T L,k B D E,k D A A,k D G F,k D J B,k D K J,k B M E,k E F T,k E F B,k E B M,k F E O,k K O A,k D G J,k A G T,k E T A,k E T J,k E T R,k K O B,k B R O,k D E O,k D E R,k D E S,k F S Q,k I M K,k E L L,k J L B,k G G A,k G G B,k E B D,k J A D,k A T G,k I I O,k G G E,k E G I,k B K B,k J L O,k B K A,k J A G,k E M O,k G G D,k G G I,k D J J,k G A E,k A M A,k I A R,k B Q Q,k I G G,k J M J,k G M L,k E D T]),
  ([P F I L,N E J R,N A B D,P G I K,P D G I,P E I K,P O Q R,P B D F,N K M R,P Q R T,N F J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k E E L,k E E G,k A T K,k D E B,k D J G,k I L A,k B K O,k B I S,k B K I,k A T J,k A E G,k B L M,k E A M,k F D I,k I M Q,k I O D,k A K F,k F F R,k F L Q,k J M G,k A K E,k A F B,k G E B,k F B K,k B R B,k G A M,k G A R,k D J J,k J B O,k G E F,k B Q Q,k G S A,k G O F,k D F A,k E D T,k G D S,k J B D,k G S R,k D G B]), ([P K O S,P F K O,P O S T],[k A A B,k A A J,k A A K,k F K F,k J D D,k A T K,k D M R,k A T J,k E R R,k D F A]),
  ([P D G L,P G L Q,P B D K,N F J O,P O Q R,N K M R,P G L R,N D F L],[k A A M,k A A O,k G O F,k A I M,k G E F,k I M M,k F F R]), ([P G L R,N E F G,N D E G,N F J O,P O Q R,P G I K,P D G I,N A B D,P B D K,N K M R,N D F L,N G Q R],[k A A A,k A A B,k A A K,k A A M,k A A O,k B E G,k E E L,k D M R,k K O G,k B I S,k B Q Q,k G A R,k A F B,k E K S,k F F R,k I M M,k A K R,k D E J,k A K Q,k F R F,k B R R]),
  ([N E J K,P O Q R,P F I M,P O S T,N D E G,N F J O,P I M O,P G I K,P D G I,N A B D,N K M R,N G Q R,N D F I,P E I K,P Q R T,P J R S],[k A A B,k A A G,k A A J,k A A K,k A A M,k K D J,k A T F,k G G S,k B Q J,k G G T,k B T E,k G O S,k I L S,k I L T,k I L R,k E F R,k A S I,k E T J,k F Q A,k K M T,k K O E,k D A A,k A J A,k D I T,k F R Q,k K O I,k E D T,k J G J,k J I D,k E Q A,k F F M,k K O F,k G R T,k D M T,k D E O,k G A K]), ([P O Q R,N E O Q,N D F I,N A B D,N F J O,P D G I,N K M R,N F J M,P F I K,P M R S,P O S T,P A G I,N D E G,P I M O,P Q R T,P J R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k B Q J,k E E L,k D T R,k E E G,k A R F,k I L A,k I M D,k K M T,k B I S,k B K I,k I M A,k D Q F,k E A A,k D J B,k E A M,k B D R,k F R Q,k I L S,k B D S,k K O J,k A Q F,k F E F,k F L L,k K O A,k F L Q,k G A I,k G D O,k G D Q,k I M Q,k B Q Q,k D D T,k G O F,k J I D,k E D T]),
  ([N E O Q,N F J O,N D F I,N A B D,P I M O,P D G I,N K M R,N F J M,P F I K,P M R S,P O S T,P A G I,P J R S,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k B Q J,k E E L,k D T R,k A A F,k I M D,k K M T,k E S B,k D Q F,k E A A,k I D B,k E F F,k K O K,k E F T,k F F G,k I D E,k G A M,k D G F]), ([N O Q R,P I R S,P B D F,N K M R,P O S T,P I M O,P F I M,N I K O],[k A A B,k A A G,k A A J,k A A K,k A A O,k E F E,k A A F,k A T K,k D J G,k D M R,k I L R,k E F T,k A T J,k F J S,k I O T,k E R M,k F B I,k D E S,k D F A,k J L S,k F K D,k J A E,k D J J,k F B M]),
  ([P O S T,P M R S,P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K L S,k K M S,k K O D,k D T R,k E E G,k A R F,k I L A,k B K O,k B K R,k D S M,k K M K,k I M D,k B A R,k B K I,k I M A,k D S Q,k E A T,k B Q J,k B G B,k D Q F,k E A A,k E B O,k E A M,k B D R,k J D T,k K M T,k B G F,k I L S,k A T O,k B D S,k E F B,k B D E,k D A A,k D J B,k D K J,k D O J,k E B M,k F R Q,k E S B,k K O L,k K O M,k B I O,k E Q E,k F E O,k I E S,k B G D,k F S S,k G D O,k G D R,k E F F,k G A R,k K O J,k B Q Q,k A Q E,k F L L,k G O F,k F L Q,k E D T,k I M Q,k J I D,k B T L]), ([P M R S,P F I K,N G I M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K L S,k K M S,k K O O,k A A F,k D J G,k D M R,k B K R,k D S M,k K M K,k E G F,k E A T,k B Q J,k F L G,k F O A,k J K S,k J L D,k J L J,k D G J,k B G B,k D Q F,k E A A,k F B E,k F B G,k E T J,k B G A,k I O F,k D J B,k D K J,k E F F,k F K A,k I O T,k J B E,k E F T,k E R Q,k K O E,k D E O])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P I M O,N F I L,P M O R,P F I M],[k A A B,k A A J,k A A K,k F J T,k I T I,k D M R,k D E O,k E R O]), ([N F I L,P F I M,P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A S T,k A T B,k A R L,k K O Q,k D T R,k E E G,k A A F,k D M R,k B O L,k E B F,k E E A,k E G J,k B K I,k B O K,k I R G,k B M G,k B M K,k J F S,k B M O,k E B I,k K O R,k I T S,k B D A,k B T T,k D K I,k D O I,k E B B,k B B T,k E S B,k J O E,k D F O,k B J I,k K L D,k D G J,k E T J,k I F J,k I F K,k D B O,k D E O,k A D L,k E G O,k E R M,k E R Q,k F B S,k I O F,k I R Q,k J B B,k A I T,k I D O,k J D K,k B Q T,k E S K,k D K R,k B S A,k F R F,k E L E,k E L J,k G B G,k G F J,k B Q R,k G M S]),
  ([P F I L,P M O R,P L M Q],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A F,k B T O,k I L A,k E A J,k I L K,k I O R,k J K R,k E Q J]), ([N I M O,P D E J,P L M R,P B D J,P F I K,N F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D J A,k D M L,k D T R,k A A F,k I L A,k E A J,k J F S,k F A M,k G L O,k I A M,k F D L,k E I D,k J F L,k B Q I,k F G F]),
  ([P E F I,N A B D,P G O R,P I M O,P F I K,P L M R,P M O S,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k A S G,k G O R,k J G G,k D T R,k F M Q,k A A F,k A D T,k I L A,k B K T,k E S S,k K O Q,k B G M,k B M G,k B M K,k A D S,k E A J,k B J A,k B T E,k E E A,k J F T,k B J L,k E O L,k F D Q,k I A M,k F J J,k A E Q,k A I B,k E Q B,k E T G,k B F G,k E T S,k J F L,k J K R,k I F Q,k F G F,k F I K,k B Q I,k B R F,k B S R,k F A G,k E J T,k I L J,k D K R,k E D I,k G B B,k J K E,k J L K,k B Q R,k E K M,k G M G,k I J G]), ([P D G L,N D I K,N F J S,P G O R,P F I K,N A B D,N B J K,N F I M,N D F I],[k A A B,k A A G,k A A O,k K D J,k G J D,k G B G,k A A F,k B Q S,k E D I,k G M T,k J O E,k J B B]),
  ([N B J Q,P D G I,P L M R,N A B D,N F J S,P G O R,P F I K,N F I M,N D F I],[k A A G,k A A K,k A A M,k A A Q,k A J D,k D J A,k A A F,k D S R,k A J B,k B G M,k B M G,k A F D,k B R A,k J F T,k A S S,k G F J,k J B I,k K Q D,k B Q Q,k D K R,k G F F,k J D O]), ([N A B D,P D E J,P G M R,P L M R,N F I M,P F I K,P I M O,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k D T R,k A A F,k B T O,k D M R,k I L A,k I L D,k B G M,k B M G,k B M K,k E A J,k J F T,k B E K,k A T A,k K Q B,k A L E,k D B O,k D E O,k G Q G,k D O B,k A D L,k E R M,k E R Q,k F A M,k I O F,k I S B,k D K D,k D O D,k K Q E,k E S B,k E L J,k A B K,k F R F,k B R K,k B R R,k B R S,k B S A,k G Q F,k E S K,k E D I,k I D O,k J O E,k F F D]),
  ([N E J K,P F I K,P G M R,P L M R,N F I M,P M O S],[k A A B,k A A G,k A A J,k A A K,k A A Q,k D D M,k D G J,k A A F,k D M R,k I L A,k A D R,k E A J,k K Q A,k A T A,k J F S,k K Q F,k E G O,k E I D,k D E O,k I A M]), ([N D F I,P A B D,P E J Q,P L M R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k E E G,k A A F,k D J G,k B K I,k B M K,k B M O,k K O T,k A J A,k D A I,k D J Q,k E J D,k F R K,k I S B,k E Q B]),
  ([P A B D,P E J K,P F I K,P L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D J,k A M S,k A A F,k I L A,k D S R,k E G S,k E A J,k A Q J,k J F I,k J F S,k K Q I,k A F L,k G L I,k E I O,k E I Q,k I F M,k I J K,k E F I]), ([N I K R,P L M R,P I M Q,P E J K,P F I K,N M Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K D J,k B M Q,k A A F,k B T O,k I L A,k E F I,k B M F,k B M K,k E A J,k F L E,k K O T,k J F I,k J F S,k E O T,k K G G,k A D A,k K L G,k I L J,k J D K,k B S R,k F I Q]),
  ([P F I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K O Q,k D T R,k E E G,k A A F,k D M R,k I L A,k I L D,k D S R,k B O I,k E E A,k E G J,k B K I,k E A J,k B O J,k E B E,k B M K,k B M O,k J F S,k B O A,k J O Q,k K O T,k A S S,k B Q A,k K O S,k A S R,k E G F,k K Q G,k A L L,k A Q J,k E S R,k F L E,k K Q J,k K Q K,k E R S,k G G R,k D E O,k B Q I,k E O L,k F J O,k F A M,k J O E,k E D I,k G J D,k I L J,k B Q Q,k B S R,k F I K,k F I Q,k J F L,k D K D,k F E L,k G A I]), ([P E J K,N A B D,P D F I,P L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D R Q,k D T R,k A A F,k I L A,k D S R,k E A J,k A Q J,k E S R,k G G R,k B Q I,k F A G,k G A G,k J F L,k F E L]),
  ([P I J Q,N A B D,P D F I],[k A A A,k A A B,k A A G,k D R Q,k D T R,k F A G,k F G F,k B Q I]), ([N B D F,P J Q R,P E G K,P D E J,N A B D,N D J Q,P L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k B Q I,k B Q K,k B Q L,k D T R,k E E G,k A A F,k A D O,k E T F,k I L A,k D S R,k G L M,k F G I,k B K I,k G G Q,k E A J,k A K G,k B M O,k A K J,k J I T,k G I E,k G L Q,k E S B,k D T O,k D R G,k B T Q,k D T F,k G L R,k I B I,k J D O,k J E A,k A D E,k J M T,k J O E,k B Q Q,k B R R,k F R J,k J J M,k E L J,k E M O,k G F G,k I G K,k G M O])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P G L M,N E J Q,P F G K,N F I K,N I K M,P L M R],[k A A A,k A A B,k A A J,k A A Q,k D M G,k I L G,k D R Q,k J E A,k E R J,k I A J,k D E J]), ([P B D G,P A D E,P K R S,P I K R,P J K R,N E I L,P D G L],[k A A A,k A A B,k G B B,k B E Q,k D Q D,k G B G,k F E A,k B E O,k E L E,k D F S,k F R G]),
  ([N A B J,P K R S,P I K R,N E I L,P A D E,P B E J],[k A A A,k A A B,k A B J,k B E Q,k D Q D,k B R I,k B E O,k F R G,k F E A,k D F S]), ([N A B D,P L M R,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k B E Q,k D R Q,k D T R,k E E G,k A A F,k A T K,k I L A,k B E O,k B K F,k B K I,k B M K,k A T J,k E A J,k B B A,k B T K,k D I L,k D M F,k B L D,k B M O,k J F I,k F Q R,k K Q M,k K Q O,k A K J,k E R J,k B O A,k B T E,k D D M,k D G J,k J F L,k E S B,k D F A,k J F G,k E Q B,k F D L,k D F K,k I B L,k K Q Q,k F A A,k F A J,k D G S,k J I T,k K Q R,k E E A,k B E D,k D I B,k D K R,k E D I,k B E B,k G Q A,k J M T,k J O E,k D I E,k B R M,k I Q K,k I S O,k K Q S,k K Q T,k B Q R,k E L J,k G F A,k G F D,k G F K,k I R A,k G M J,k B R F,k J J M,k I G F,k E K J]),
  ([P I K R,P K R S,N F I K,P L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K R A,k J G E,k B E Q,k D L I,k D Q D,k D R Q,k D T R,k A A F,k I L A,k B J I,k B E O,k E G R,k B M K,k E A J,k F M F,k D I L,k D F S,k J F I,k J G D,k E I T,k I F B,k I G R,k I J J,k E I E,k E I Q,k D G J,k G G R,k G L G,k A Q G,k E O T,k D A E,k J F L,k F R M,k I L G,k D B D,k E D I,k G O L,k J M T,k E I S,k I K T]), ([P M R S,P K R T,P A B D,P D G I,P L M R,P E L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k I I F,k D T R,k A A F,k I L A,k E I E,k E A J,k D G J,k J F I,k J I T,k I K S,k G O J,k E I S]),
  ([N I K R,P L M R,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A Q,k K D J,k D I R,k D S E,k I Q M,k K R A,k D Q D,k D R Q,k D T R,k E E F,k A A F,k B G G,k D S B,k A I G,k E G R,k E I T,k B A J,k B F L,k D G I,k B A I,k A O K,k A O Q,k D A Q,k E I G,k E I I,k D G O,k K R D,k E E A,k I Q K,k A I Q,k F G K,k G G R,k J D K,k A G R,k D R G,k G I E]), ([P L M R,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k K R A,k K R E,k B E Q,k D Q D,k D R Q,k D T R,k A A F,k D S B,k A A S,k A A D,k K R B,k B E O,k E G R,k B M K,k D E M,k J O E,k D I L,k D F S,k E J R,k E D I,k E I T,k A O L,k F K S,k I L G,k D A E,k D B M,k G G R,k E I D,k E I E,k I A I,k I I B,k J D O]),
  ([N Q S T,P O R T,P E I K,N F I K,N M Q S,N E J Q,N K Q S],[k A A A,k A A B,k A A G,k E G I,k J O D,k E E F,k A A F,k D S A,k B M E,k I B K,k B K G]), ([P G L M,P J O Q,P A B D,N E J S,N E J Q,N E J T,N F I K,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k K R F,k D I M,k D M G,k D R S,k D R T,k I L G,k B E Q,k D Q D,k D R Q,k D T R,k A A F,k A A S,k A A D,k D S B,k E G J,k A I G,k A K J,k B L D,k B E O,k E G R,k E I T,k D E J,k B L I,k I I E,k E J K,k E J S,k I B D,k D F S,k D A E,k I A I,k A O L,k I G Q,k I G R,k A O K,k B L G,k E I G,k G I Q,k G J A,k D R M,k D A S,k J D L,k E G L,k J M O,k D R L,k E G E,k K R G,k I J S,k J E G,k D B B,k D D F,k I B J,k E F T,k E R E,k I I I,k F S T,k G L A]),
  ([P D E J,P A B D,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K D J,k K R F,k B E Q,k D Q D,k D R Q,k A A F,k E I A,k E I B,k E I D,k E I E,k E I F,k D S B,k E G J,k B E O,k E G R,k A Q A,k D I L,k D F S,k E I T,k A O L,k G S E,k G T T,k I G Q,k A O K,k D R T,k K R I,k E I G,k B L I,k D R G,k E D F,k I G R,k G I D,k J M O,k D A G,k E E B,k I Q L]), ([N G L M,P K R T,P E J K,P I K Q,P A B D,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A M S,k B E Q,k D L I,k A A F,k I L A,k D S R,k A O L,k B E O,k B E D,k E D F,k E A J,k A O K,k F L S,k J M O,k E I G,k E O R,k G J B,k F R M,k D B D,k D B E,k G O K,k E I S,k I K O,k I K S,k J O G,k J F J,k E D Q]),
  ([N I K R,P A B D,N G J M,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k D I R,k D S E,k K R J,k B E Q,k D L I,k D Q D,k D R Q,k D T R,k E E G,k D S B,k A I G,k D G J,k B E O,k E I T,k G G R,k E J K,k A M R,k D A E,k D A G,k I Q J,k I Q L,k D A T,k E D T,k E E B,k K R K,k G I O,k I L G,k I L J,k G S G,k E O O,k E I J,k F R M,k D B D,k G K K,k G K Q,k E I K,k E I L,k I D D,k I J E,k J M J,k E B Q,k I J B]), ([P G L M,P A B D,N G J M,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k B D L,k K R F,k K R J,k K R L,k B E Q,k D L I,k D Q D,k D R Q,k D T R,k A A F,k D E B,k D S B,k B D K,k E G J,k D G J,k B E O,k G G R,k A M R,k D I L,k D G S,k E I T,k D A E,k I L G,k I L J,k F K R,k G S G,k A Q D,k E O O,k E F T,k E I J,k F R M,k D B D,k G K K,k G K Q,k E I L,k F S M,k I I M,k I J D,k I J E,k E L L,k E D D,k E B Q,k I R I,k G G K]),
  ([P A B D,N G J M,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A O,k K D J,k K R F,k K R J,k K R L,k K R M,k B E Q,k D L I,k D Q D,k D T R,k A A F,k D G J,k E D M,k B E O,k J E E,k E D I,k A M R,k B F D,k B L A,k J O E,k B L K,k E O T,k I K Q,k F R M,k E I S,k D B D,k G O L]), ([P E J K,P L M Q,P D F I,N D E I,N G L O,P M O R,P K R S,P I K Q,P E F I,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k K O T,k K Q M,k D R Q,k D T R,k B K R,k F L F,k D S R,k D S G,k E G J,k I L I,k A Q J,k E S R,k K L J,k G G R,k B Q I,k F A I,k G A G,k K B G,k E K F,k F E I,k F E K,k J O G,k J M O,k B F D,k E D Q,k E E B,k J F J,k I Q L,k D G A,k B S G,k F E B,k F Q L])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P O R S,N I J S,N G L O,P M O R,N M Q S,N E J K,P I K Q,P E I K],[k A A B,k A A G,k A A K,k A A O,k A A F,k I L A,k F O M,k J M O,k E A J,k E O M,k F L A,k G R B,k J O O,k B T D,k E D Q,k J J A]), ([N G L M,P E I K,N F I K,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k A K T,k K R F,k B E Q,k D R Q,k A A F,k I L A,k D S B,k A L B,k D R I,k E D M,k B E O,k B E D,k E D F,k E D I,k E A J,k E S K,k A K J,k E R J,k D I L,k B K R,k B L A,k J O E,k A G E,k B L D,k B L K,k E D J,k K R Q,k D G J,k G Q A,k A F I,k B R M,k D E L,k B Q I,k F A J,k J I S,k K R R,k E E B,k I Q L,k I G R,k J J J,k E M O]),
  ([P I K R,P L O R,P E F G,N F G L,N A B D,N E K M,N L M R,P K R S,P D E J,P E I K,N I K M,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A Q,k A O O,k I G R,k B F T,k J G M,k D T R,k E E D,k F I R,k A O M,k E T K,k E T G,k F I M,k J D I,k E T O,k J J K,k D T J,k G I S,k B Q K,k F A A,k D G S,k D I D,k I A J,k J E B]), ([N O R S,N E J K,N A B D,P E I K,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k A K T,k K R A,k K R S,k D G J,k D R Q,k D T R,k G Q D,k D S B,k D T Q,k E F S,k E G L,k E G M,k A L B,k E G J,k D I L,k E S K,k B K O,k F K S,k A K J,k E R J,k K Q O,k B L J,k I L G,k A G E,k B L I,k D E J,k F I L,k F I Q,k E F B,k E T J,k I F L,k K R T,k J D L,k B T I,k D F L,k D I D,k F Q K,k F R J,k G R A,k F A A,k J K R,k B Q M,k E L J,k G M R,k G F J]),
  ([N G L O,P O R S,N F I K,P G L M,P E I K,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R F,k B D T,k A K T,k D G J,k D R Q,k D T R,k I L A,k D S B,k B D O,k A L B,k B B L,k E S K,k B D Q,k A K J,k E R J,k B A T,k A G E,k D F L,k G R A,k B I S,k F O M,k B I R,k B M J,k E T A,k D R J,k G T K,k G Q A,k I L G,k B R M,k G S E,k E M F,k E M G,k J F E,k J L B,k E B R]), ([P F G L,N E J K,P E I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k K Q L,k B T E,k D G J,k D Q S,k D R Q,k D T R,k G Q A,k G Q D,k A A F,k D S B,k K R F,k K R J,k B A S,k D I L,k D M F,k E S K,k E G J,k K R S,k A I G,k E R J,k I L G,k A G D,k B R M,k A O G,k B F Q,k F K R,k F K T,k G S E,k J F B,k A F I,k B F O,k E F T,k E G F,k A D D,k A I A,k E M G,k E M E,k B Q I,k E Q E,k E M R,k G T K,k F A Q,k I D D,k I I Q,k J L B,k I Q R,k D S K,k E D T,k I I O,k J M J]),
  ([P I K M,P E F G,P D E J,N G I M,N E K L,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k B B E,k K Q L,k A O G,k B E Q,k D T R,k E E G,k G Q E,k A A F,k F K R,k F K T,k G S E,k J F A,k E A E,k K R F,k K R J,k A O F,k B E O,k F I J,k E F T,k E G F,k A I A,k E T D,k E T E,k B I R,k E G J,k E T L,k B B A,k E T R,k J F E,k E T A,k J G L,k B S D,k G T K,k F S Q,k J L B,k E L L,k E B D,k E B R,k I I O,k F J F,k J M J,k B T G,k D G S,k D T M,k F Q K,k F A A,k G G G,k B Q K,k G O A]), ([P E J O,P D F L,N D E G,N E J K,P G L M,P K M R,P M R S,N I J O],[k A A B,k A A G,k A A J,k A A K,k A A Q,k D G J,k A A F,k I L A,k B L D,k E T D,k E T E,k E A J,k J L A,k J F F,k G R A,k D T G,k A G G,k G Q S,k A G A]),
  ([N F L M,N L O R,P E I K,N I J S,P O R S,P I K Q,N M Q R],[k A A B,k A A G,k A A K,k A A O,k D T G,k A A F,k I L A,k B A J,k D T D,k E A J,k D T L,k J M O,k J I S,k F L A,k J O O]), ([N J K M,P D F L,N D E G,N E J K,P F L M,P G L M],[k G Q S,k G R A,k A G A,k A G G]),
  ([P D F L,N E J K,N G I M,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S D,k A Q B,k D G J,k D R Q,k D T R,k G Q D,k A A F,k D S B,k K R F,k A I O,k A Q A,k K R J,k D I L,k D M F,k D R G,k A O L,k E S K,k E G J,k F G E,k F G I,k K S A,k A I G,k E R J,k A O K,k K S B,k A G D,k D E J,k K S E,k A S Q,k B F R,k D R S,k J J B,k K S F,k G R O,k G T T,k B B M,k J J A,k K S G,k G I L,k K S I,k B I S,k F F L,k F O M,k J L E,k B R L,k G B E,k D S J,k E T G,k A G A,k I B O,k I A T,k E F T,k E G G,k E L G,k F Q A,k J M G,k A Q S,k E T K,k G E A,k I I E,k G I S]), ([P E I M,N E J Q,P E F G,P B D G,N D F G,P K M R,P A D F,P D E J,P E I K,P I M Q,N F I K,P J O Q,P J K O,P I M O],[k A A G,k A A J,k A A M,k A A O,k A A Q,k K D J,k A O S,k K R F,k A Q L,k I B O,k F I S,k A A F,k E R I,k F L B,k D S B,k E G J,k G S E,k A M L,k B M F,k E F T,k A B R,k A O K,k D I M,k E G G,k E R E,k F F R,k F Q A,k J M G,k G E J,k A Q S,k E M O,k F Q L,k I G L,k I I E,k F T B,k D I G,k G B Q,k G R R,k D L B]),
  ([P O Q R,N G K Q,P E F G,N D F G,N M Q R,P E I K,N E I M,P B D G,P D E J,N F I K,P J O Q],[k A A J,k A A M,k A A O,k A A Q,k K D J,k D G T,k K R F,k F G D,k F F R,k F Q E,k B L L,k E D A,k E G J,k G R Q,k D S A,k J M G,k G E I,k E T K,k G B M,k I G O,k D L B,k J E K,k G R R,k D I G]), ([P J K M,P B D G,P E I K,P D E J,P E F G,N D F G,P K M R,P A D F,P I M Q,N G I M,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k A F G,k F G B,k K Q L,k D R Q,k A A F,k E R I,k I L A,k B I S,k F O M,k B L D,k G Q D,k D S B,k K R F,k A B R,k E A T,k E G E,k B B A,k D I L,k E G J,k D G S,k F R I,k J L A,k J L E,k E M G,k E M K,k G R Q,k G T T,k I A J,k K S K,k K S L,k E B T,k E F T,k I B K,k D S A,k J M E,k E M O,k I G Q,k E D B,k J E Q,k E L K,k D F Q,k G F L,k I B J,k G B M,k D L D]),
  ([N E J K,P E I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D J,k K Q L,k K S D,k K S J,k A Q B,k D D M,k D G J,k D R Q,k D T R,k G Q D,k A A F,k I L A,k D S B,k K R F,k A I M,k A Q A,k K R J,k D I L,k D M F,k D J Q,k B B A,k E G J,k B Q K,k B Q Q,k K S A,k K Q O,k E R J,k F A A,k F A F,k F A I,k F A J,k D E J,k B S F,k D G S,k E F B,k F D M,k K S E,k E T J,k B F R,k D R S,k I F F,k I F G,k K S M,k B D S,k G Q Q,k G Q S,k D I J,k D I E,k D I F,k D I G,k B R G,k B D D,k J G L,k J G R,k E K G,k E K I,k G T M,k I A J,k E D A,k J E D,k J E Q,k E G E,k I G Q,k E K J,k J J I,k J M G,k J E R,k E F T,k D I I,k B E J,k I A L]), ([P M O Q,P A E J,P O R T,P M R S,N I J Q,N D E I,P E J K,P B E J,P B E I,P I M O],[k A A A,k A A K,k A A O,k F E D,k J F D,k B K M,k D G F,k A Q J,k E O R,k B K L,k J G R,k E O Q,k E Q D,k D S Q,k J O D])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E I K,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S O,k B E Q,k D R Q,k D T R,k A A F,k I L A,k D S R,k D S B,k K R F,k B E O,k B A R,k B A S,k A Q J,k E S R,k E S K,k E G J,k B B A,k D I L,k K R O,k G G R,k K Q O,k K R S,k B Q I,k D G S,k G A G,k A R R,k A E M,k E K F,k F E F,k F E I,k F E L,k G G J,k A E L,k B E S,k D S O,k I L J,k A S Q,k B L I,k B S F,k D I D,k F E K,k F Q L,k F R I,k F R O,k J D S,k G A A,k E G L,k J M O,k D S J,k E G E,k K S Q,k E F T,k B J M,k E L L,k G A B,k A B L]), ([P E J Q,N E I M,N E I K,N D E G,N D E F,P O Q R,P M R S,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A O D,k A M S,k B E Q,k D T R,k B T E,k D G J,k B E O,k E Q B,k E T G,k G G A,k D F S,k B J M,k J F Q,k J G R,k E L L,k G G M,k A O T,k A B M,k F S O,k F R J,k B R M,k B R R,k G O T,k I D S,k B T J]),
  ([N M Q R,N K M Q,N E I M,P D F L,N G I M],[k A A A,k A A B,k A A J,k A A K,k A A O,k K D J,k B L E,k D R D,k D T A,k D Q Q,k K S R,k B E Q,k D Q D,k E E G,k A T K,k E F R,k E T L,k A M S,k B E O,k A T J,k A Q B,k D G J,k D F S,k A J K,k A Q A,k E S D,k A F S,k A I D,k B S D,k G S A,k A G A,k E M G,k J G K,k J G L,k J M J,k I D R,k D T M]), ([N K M Q,P D F L,N E I M,P E F G,N G I M,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S R,k K S T,k B E Q,k D Q D,k D T R,k E E G,k A K K,k A A F,k A T K,k I L A,k D R R,k A M S,k B E O,k B A R,k E O K,k F I J,k F I L,k F I M,k F I O,k B K I,k A K J,k A T J,k D G J,k G Q A,k B B A,k D F S,k K R O,k E F B,k J I Q,k J J B,k E S B,k B S T,k D R K,k E T J,k E G F,k D F K,k G S T,k G T D,k I F F,k J K F,k G T B,k B A F,k A G G,k B R R,k D F M,k D K Q,k B A E,k A G A,k A G F,k F R G,k B B R,k G T A,k B Q Q,k B A L,k D T M,k J E J,k J G J,k G E E,k E L I]),
  ([P I K M,P L R S,P G L Q,N D E G,P D E I,N E J O,P E F G,P I K O,P O Q R,N G K M,P K M Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D Q D,k A A F,k E S D,k E S G,k E S I,k J F E,k J I Q,k J I R,k J J D,k F F R,k E G F,k D R F,k G D T,k J K F,k G R Q,k G T G,k J E J,k D F M]), ([N I K M,N B D F,N E I K,P F L M,N D E F],[k G Q M,k J R I,k A G B]),
  ([N B D F,P B D K,P E F G,P O Q R,P F L M,N E I M,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S R,k B E Q,k D T R,k E E G,k A K K,k A D O,k I L A,k B L L,k K R F,k A M S,k B E O,k B A R,k F I J,k F I K,k F I M,k B K I,k A K J,k K T D,k D Q J,k E G J,k G Q A,k B B A,k D F S,k K R O,k E S B,k J I R,k D R K,k B Q K,k D F K,k K S S,k K T A,k I B G,k J F E,k A Q L,k F F R,k K T B,k G E F,k D T M,k G O E]), ([P J K M,P E F G,P O Q R,N E I M,P F L M,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S R,k B E Q,k D T R,k I L A,k D S B,k K R F,k A M S,k B E O,k B A R,k E O K,k F I J,k F I L,k F I M,k E G J,k D D M,k D G J,k G Q A,k B B A,k D D G,k D F S,k K R O,k E F B,k J J D,k A D R,k A D Q,k E T J,k F D I,k I F F,k A K F,k E B M,k A K E,k E S O,k B R B,k K T E,k F A A,k B S F,k D G S,k A B Q,k F J F,k I F E,k B D S,k D I J,k G S S,k G T E,k J J B,k F S O,k F T E,k E B R,k E L L,k E R E,k G G F,k G T M,k J F E,k E M G,k D L J,k J L A]),
  ([P E F G,P F L M,P O Q R,N E I M,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S R,k K T F,k B E Q,k D T R,k A K K,k A A F,k E R I,k I L A,k F Q E,k D S B,k K R F,k A M S,k B E T,k D S M,k D S O,k B E O,k F D M,k F I J,k F I K,k F I L,k F I M,k F I O,k A K J,k B M F,k E G J,k D D M,k D G J,k G Q Q,k G Q S,k B E S,k B L D,k B B A,k D D G,k E F B,k J J D,k E S B,k B L I,k B R G,k K T D,k D R M,k E T J,k K S S,k F A A,k I F F,k D G S,k D I G,k F J I,k I A J,k B D D,k B D S,k J E Q,k J G L,k D I J,k J K G,k E K G,k G T E,k E G I,k G R O,k E K E,k J E F]), ([P J O Q,P L R S,N D E F,N K O S,P F L Q,P B D F,P D F K,P D E I,P A D E,P O Q R],[k A A A,k A A B,k A A M,k D Q D,k E R E,k F F R,k E M A,k F T E,k G E B,k J J D,k J A F,k G T F,k D F E]),
  ([N E J O,P B D F,P O S T,N K O S,N D E F,P F L Q,P D E I,P A D E,P O Q R,N K M R,P F G L],[k A A A,k A A B,k A A K,k A A O,k K D J,k D Q D,k A T K,k F R G,k A T J,k D F A,k G S A,k D J J,k I S E,k I S I,k E D T,k D F G,k K T I,k A L O,k G T R,k D F E,k J A B,k J A F,k E L I,k G E B]), ([N M O Q,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k E A S,k K Q L,k K S R,k B E Q,k D Q D,k D R Q,k D T R,k E E G,k A A F,k K R F,k A M S,k B E O,k B A R,k B K I,k D T B,k E D E,k E F T,k E G J,k D G J,k D F S,k D I L,k D M F,k K R O,k B L L,k E S D,k E S E,k E S G,k E S I,k E S L,k A K J,k E R J,k D Q J,k K T G,k E S B,k B R M,k D E J,k A F I,k K S S,k F R G,k I L G,k I L J,k B Q I,k J I Q,k J I R,k E K S,k F A Q,k E G F,k G B F,k J K F,k D J T,k K T J,k A Q L,k E M G,k J F E,k J G L,k A T I,k I Q R,k E D T,k J G J,k J M J,k A T D,k J G K,k D F E,k G T A]),
  ([N F L M,P B D F,N L M R,N D E F,N E J K,P D E I],[k A A A,k A A B,k A A G,k A A O,k A A Q,k K D J,k D J R,k D Q D,k D T R,k A A F,k D R A,k G B F,k F A A,k D T D,k A I O,k G Q A,k B R M,k D E L,k F R G,k I T B,k E L B,k E E B,k J M O]), ([N K Q S,P D G L,P E F K,N A B D,P D E J,N E F L,P K R S,P B D F,P J Q S,P A B J,P F L R,P L R S,P M O T,P M O R],[k A A A,k A A B,k A A J,k A A O,k K D J,k J A I,k E E O,k J M O,k J O B,k E R S,k E E B,k B K B,k E L K,k B R Q,k B K A,k A F D,k G F D,k E M O,k G B G,k I G F,k B Q S,k G M K]),
  ([N G L M,P I K S,P E F K,N I J S,P F L O,P D F I,P B D F,P D E J,P I K Q,N I J T,N A B D,N E F L,P K R S,P J Q S,P A B J,P F L R,P L R S,N M Q R],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k F A O,k I T Q,k E D J,k A A F,k I L A,k A L B,k K R A,k B E D,k D K R,k E D F,k E D I,k E A J,k E R J,k E D M,k B L A,k K T M,k J I S,k B R Q,k B L K,k J K G,k J O O,k E D Q,k I Q O,k I S T,k J J J,k I G E,k E M O]), ([P L R S,P B D F,N E I K,N F I K,P M O Q,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R F,k A M S,k B E Q,k D Q D,k D R Q,k D T R,k E E I,k A A F,k A T K,k I L A,k B K M,k D Q K,k D D M,k D G J,k B E O,k F A A,k B K J,k A T J,k B F S,k B B A,k D F S,k D I L,k D M F,k D G S,k E S E,k E S G,k E S I,k A K J,k E R J,k J F G,k J J B,k E S B,k D F A,k K T L,k G Q M,k B R Q,k D F D,k D F E,k F R G,k I T R,k B G L,k F B A,k A T D,k J G Q,k E M K,k K T O,k G Q O,k I L G,k D F M,k D E J,k F D M,k F J E,k F J I,k G Q L,k I A J,k B R G,k B D S,k D I E,k D I F,k J E O,k D I J,k J E D,k B E J,k J K G,k E G E,k I A L,k D I I,k B D F,k J E T,k J J L,k I F S,k E K J])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P B D F,P M O Q,N E I K,N F I K,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k K R F,k K T Q,k A M S,k B E Q,k D Q D,k D R Q,k D T R,k A A F,k I L A,k D Q K,k E G J,k D T M,k E D T,k D D M,k D G J,k B E O,k F A A,k B A K,k B E E,k B B A,k D F S,k D M F,k D G S,k E S E,k E S F,k E S G,k E S I,k E R J,k J F G,k E F B,k D Q G,k G Q M,k I L G,k E T J,k B L I,k D E J,k F D M,k F J I,k G Q L,k I F F,k B R G,k B D S,k D I E,k D I F,k D I G,k D I J,k B E J,k B D D,k J G R,k E K I,k I A J,k I A L,k J E D,k J E Q,k D I I,k E G E,k J K G,k B D F,k J E T,k J J L,k I F S,k E K J]), ([P K Q S,P D E J,P E G K,N I J S,P K R T,P G L O,N G I K,N F L O,P M O R,N M Q S,P I K Q,N I J T],[k A A J,k A A Q,k J K G,k J O O,k D T L,k J D L,k J E B,k J J J,k I G J,k E T K]),
  ([N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K Q L,k K S R,k K T K,k B E Q,k D Q D,k D R Q,k D T R,k A A F,k I L A,k D S B,k K R F,k A M S,k B K M,k B E O,k B A R,k E A J,k E G J,k D G J,k B F S,k B B A,k D F S,k D M F,k K R O,k E S E,k E S G,k E S I,k A K J,k E R J,k K T R,k J F G,k J J B,k E S B,k B Q I,k B Q M,k D Q G,k D Q I,k K T D,k D F K,k A F I,k F G K,k B L I,k B A J,k B A K,k B T Q,k D T D,k D T F,k D T G,k D T J,k I T A,k G O T,k D T M,k J I S,k B L K,k A D E,k D R G,k F R J,k G Q O,k A G G,k B R R,k D F L,k D F M,k A G F,k K T S,k B B R,k B Q Q,k J E O,k J M O,k J O B,k J G Q,k D T Q,k B K B,k E L K,k B K A,k G F G,k E M O,k G M Q,k I G K]), ([P M O R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k B T O,k I L A,k B K R,k F M O,k I L I,k B B J,k B K Q,k B L D,k B F O,k E Q R,k F F I,k F L F,k F O M,k J K R,k B L L,k B O A,k B F Q,k B R L,k B T E,k D R E,k E E B,k E G L,k E Q J,k B B F,k E L J,k E Q B,k A R A,k I O G,k I B Q,k G E T,k J G B,k D K F,k G A R,k G I T,k K G J,k F R R]),
  ([N D E F,N E J Q,P A B J,P B D F,P I R S,N K Q S,P M O Q,P Q S T,N E F I,P D G I],[k A A G,k A A K,k A A O,k K T T,k D E S,k I B Q,k G I I,k I L I,k J A G,k G I T,k I B A,k A F R,k J A J,k G F D,k J L D,k E L K]), ([P D E F,P M O Q,P E I L,N B J K],[k A A B,k A A G,k A A J,k A A K,k A A O,k L A A,k A A F,k G A K,k D M R,k E F K,k E R M,k G Q K,k I Q A]),
  ([P M O Q,P I R S,P B D F,P D G I,P D E J,P A B J,N K Q S,P Q S T,N E F I,P E I L,P K M Q],[k A A B,k A A G,k A A K,k A A O,k K T T,k B K L,k A K K,k A T K,k F I D,k I L I,k A T J,k B I S,k E K S,k L A D,k B R M,k D E S,k D F A,k L A B,k F K D,k E M K,k E M L,k G J F,k J L D,k F B M,k E F O,k J A E,k J L S]), ([P E J Q,P A D E,P D E J,P E I L,P O Q R],[k A A J,k A A M,k E M K,k G G A,k J L I,k E L L,k A Q M,k F S Q]),
  ([N D E F,P I R S,P A B J,P B D F,P Q S T,P D G I,P K M Q,P D E J,P E I L,N K Q S,N E F I],[k A A B,k A A G,k A A K,k K T T,k B R O,k D E S,k L A E,k A A F,k A T K,k G I I,k J A G,k E F T,k A T J,k B A B,k L A F,k D F A,k A M I,k I A R,k A L R,k G J F,k J A D,k G F D,k E L K]), ([N I L R,P K M Q,P G I K,P E I K,P B D F,P Q R T,P A B J,P Q S T,N A B D,P D E J,N K Q S,N D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K D J,k K T T,k L A A,k D I T,k E E O,k B E Q,k A A F,k D M R,k I L A,k I L I,k E S R,k B F F,k B M K,k B B S,k D K G,k D O G,k E K S,k G Q B,k E F B,k E G J,k E B M,k G A M,k E T J,k D G B,k L A E,k L A G,k E F T,k E R L,k E R Q,k G A K,k K O E,k G Q I,k J B K]),
  ([P E I L,N F O Q,P A B J,P D E F,P I L R,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L A A,k I E L,k E E G,k A A F,k D M R,k E L J,k B K I,k D T D,k E R L,k B G S,k E R T,k G S R,k A L D,k G D S,k I M Q,k A F E]), ([P F K M,P O Q R,P G L R,N E F G,P G I K,N I Q R,N A B D,P B D K,N D F L,N G Q R,N B J K,P D E F,P A D E,P K M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k L A A,k B R L,k A R G,k A A F,k D M R,k I L A,k B M K,k E L Q,k E L R,k E G J,k I M A,k I M S,k J B O,k J B K,k E L G,k D O Q,k G D S,k G A L,k D F J,k K O I,k G S L,k D K M]),
  ([P O Q R,N E J Q,P G L R,N E F G,P G I K,N A B D,P B D K,N D F L,N G Q R,P D E F,P K M Q,N D E I,P A B J,P I L R,N I Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T T,k D M R,k I L A,k F Q E,k B L L,k I L I,k E R L,k E R Q,k B L M,k E K S,k I L T,k J B O,k G A K,k G A T,k G B E,k D L Q,k L A J,k D M T,k A G O,k B S A,k B Q T,k L A K,k G D A,k G Q I,k D F J,k D O M,k F Q I,k I M L,k F T D,k E R E]), ([P M O Q,N E F K,N F J Q,P A B J],[k A A B,k A A G,k A A J,k A A K,k A A O,k K T T,k L A A,k I L A,k I Q A,k A R M,k I L I,k A M B,k G Q I,k I O M,k E K S,k A L T,k D F J,k D Q A,k G A L,k A M Q]),
  ([P D E F,P K M Q,P D E J,P G L R,P G I K,N A B D,N D F L,N D E I,P A B J,P I L R,N I Q R,P F G Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k K T T,k L A A,k F G A,k A A F,k A T K,k D M R,k I L I,k B M K,k A J E,k E R L,k E R M,k E R Q,k E K S,k E G J,k A K E,k I L T,k J A T,k G A K,k B R B,k L A M,k E F L,k L A L,k E T G,k J L E,k J L I,k D M S,k I M S]), ([N F K M,P D I M,N A B D,P O Q R,P D E J,P Q S T,P B D F,P A B J,P G L R,N D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K D J,k K T T,k L A A,k D F B,k E E G,k A A F,k A T L,k B O M,k B L L,k I L I,k B K I,k B M K,k E F K,k D S S,k B O S,k B L M,k B E I,k E G J,k E T A,k B O Q,k G R D,k B R M,k D E J,k I O B,k I S E,k I S M,k J L A,k I A F,k B J R,k E L I,k E M G,k B J Q,k G E B,k G E G,k G T Q,k E M O,k G J I,k B R F,k E R E,k I I E,k B Q T,k F T B,k G B R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P O Q R,P K M Q,N A B D,P D E J,P Q S T,P B D F,P A B J,P G L R,N D E F,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k D T R,k E E G,k A A F,k A T K,k B L L,k D S R,k B K I,k B M K,k A T J,k B L M,k B I T,k B E I,k E G J,k D F A,k E T B,k F M B,k F M R,k G R D,k B F I,k B R M,k D E J,k E F B,k I O B,k E M M,k A M D,k F K I,k I Q I,k D L S,k L A Q,k G S A,k I D A,k A Q O,k A Q T]), ([N M Q R,P A B J,N A B D,P B D F,P D E J,N I K Q,N K Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k D Q L,k D S D,k E A F,k E F G,k E E O,k A A F,k A T K,k I L A,k J I I,k E F F,k F A D,k I L I,k F M G,k E S R,k B M K,k E F K,k A T J,k E K S,k E F D,k G O S,k E G J,k G A M,k G A Q,k G B F,k D J E,k L A I,k A R O,k J I E,k E D T,k L A O,k A F F,k B R M,k D E J,k D F A,k L A R,k D F J,k I S M,k I T D,k E F T,k F K D,k F K M,k I S E,k D L R,k J L E,k E L K,k E M K,k G F D,k G F K,k I B A,k G J I,k G B L,k B Q T]),
  ([N F K M,P F G L,N K Q S,N D F I,N K M Q,N K M R,N I K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K D J,k B L F,k I S E,k E E F,k I L A,k E D T,k J M K,k J I E,k E A M,k D I T,k I O A]), ([N D E F,P M Q R,P D E J,P B D F,N K Q S,N D F I,N I K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T T,k E A F,k E E O,k A T K,k J M Q,k B L D,k I L I,k E S R,k A T J,k B I S,k G O S,k D F A,k B I R,k B R M,k D E J,k E T A,k L A T,k F B L,k G S A,k D J O,k E M G,k G T J,k J L B]),
  ([P A B J,N K Q S,N I K Q,N A B D,P D E J,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k D Q L,k D S D,k E A F,k L A S,k E E O,k E E F,k A T K,k D M R,k I L A,k J I I,k I L I,k A R F,k F M G,k B L D,k B O D,k B O J,k J M Q,k E S R,k J M M,k A T J,k E K S,k J M R,k B L G,k G O S,k E A M,k G A M,k G A Q,k G B F,k D J E,k L B A,k A J J,k A R O,k E R L,k E R Q,k G A K,k B R B,k I M A,k J A T,k J B M,k D M T,k D O O,k B A A,k G A L,k E S A,k D F J,k G S K,k G S J,k D G B,k D K M,k J I A,k K O I,k E D T]), ([P D E F,N K Q S,N I K Q,N E K L,N A B J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k K T T,k L A A,k D S D,k E A F,k B R L,k D T R,k E E F,k A A F,k D M R,k I L A,k J I I,k I L I,k E R K,k J M M,k B M K,k E R L,k F R F,k F F G,k G E K,k E A M,k E G J,k I L S,k B S D,k E F T,k E G A,k F F L,k E T L,k F F R,k B L O,k I M L,k I M Q,k D O M,k D M K,k E S B,k J I D,k B R R,k E D T,k I E Q]),
  ([N K Q S,N A B D,N I K Q,P D E J,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K D J,k K T T,k L A A,k E A F,k L B B,k E E O,k D Q D,k E E F,k A A F,k A D T,k A T K,k I L A,k I L I,k B R L,k B I Q,k E S R,k J M M,k B M K,k A D S,k A T J,k B I S,k A F A,k F F G,k G E K,k E S T,k G O S,k E A M,k E G J,k A B J,k B I R,k E F T,k A Q A,k F F L,k B R F,k E T A,k F F R,k L B D,k B R M,k D E J,k D F A,k F R G,k F D R,k I S E,k E D T,k J I E,k D G B,k G T L,k I A A,k F F Q,k F S Q,k D T A,k E L L,k G G L]), ([N A B J,N D E F,N I M Q,N E F G,P K Q S,P B E J],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K T T,k D E J,k D E K,k A B J,k B R L,k E E G,k A A F,k A T K,k I L A,k D S R,k I L I,k A R K,k B R F,k B K I,k A T J,k F F O,k B I S,k F F J,k E A M,k D F A,k E F Q,k E G F,k F D R,k F F K,k F F M,k A S M,k I M T,k I O A,k E D S,k D E O,k J I B,k F D O]),
  ([N K M Q,P L R S,P E G I,P D E J,P Q R T,P F I Q,N D F I,N D E F,N F K M,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T T,k L A A,k D T A,k D T T,k B E R,k E E K,k E E G,k I L A,k A R M,k E E S,k E S Q,k B K I,k A R K,k E T A,k G O S,k E A M,k B R M,k I O A,k D E O,k D I T,k G T I,k I A D,k J L B,k J M F,k E M G,k E M O,k G R T,k I I D,k J I L]), ([N F I L,P M O S,P D I M,P D E J,P F I Q,P Q R T,P L R S,P I L R,N A B D,N E J O,P F I K,N B J K,P F I O,N E J Q,N D F L,N D E F],[k A A G,k A A J,k A A K,k A A M,k A A O,k K T T,k A I T,k D E O,k A D T,k G A O,k B K T,k F O A,k F M Q,k I L I,k B Q T,k G A S,k G T O,k I A Q,k A D S,k G R L,k B K S,k B B F,k J I O,k G O S,k F O K,k B R F,k E F L,k F Q A,k J M G,k I A E,k E K J,k E K K,k I I D,k G B R]),
  ([P I L R,P L R S,P B D F,N F J Q,P Q R T,P D E J,P F I Q,N A B D,P F I K,N B J K,N E J Q,N D E F,P K M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T T,k L A A,k G A Q,k A F O,k D E F,k G B F,k F M L,k A A F,k F A D,k I L I,k I O G,k B K I,k B M K,k A F F,k F O R,k J I M,k B G S,k B M J,k D F J,k B I K,k D L S,k F O S,k J K T,k B G R,k B I E,k E T E,k F B E,k D J D,k G S B,k J I L,k L B I,k I M Q,k I O S,k J B D,k E G K,k F B K,k F O K,k J M G,k E F L]), ([P M O Q,P I R S,P F I R,P B D F,P K M Q,P J Q S,P A B J,N L O Q,N E J Q,P E F M],[k A A G,k A A K,k A A O,k K T T,k L A A,k I B A,k I L I,k D K A,k F O K,k E G K,k E L K,k F O S,k G F E,k J A K]),
  ([N G L R,N F K M,P D E J,P B D F,N D E F,P K Q S,N D E I,P Q R T,P F I Q,N A B D,P F I K,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k A F O,k E E G,k A A F,k A D T,k I L A,k D S R,k E D T,k B B F,k F A D,k I L I,k B K I,k B M K,k A D S,k B B Q,k B J E,k E S R,k A F F,k B I S,k E A M,k B M J,k E B M,k B J D,k G O S,k D F J,k E A L,k E T G,k F B G,k B R M,k I B E,k L B F,k E K S,k G A Q,k L B G,k L B J,k D G B,k D I T,k D K G,k E A Q,k I B M,k G Q B,k G I I,k G J F,k D E S,k L B K,k E F T,k F Q A,k I O D,k F B O,k G E B,k J M S,k E L G,k E L I,k I A A,k J K T,k E M I,k E F Q,k J L O]), ([N F K M,N D E F,P D E J,P K Q S,P B D F,P Q R T,N D E I,P F I Q,N A B D,P F I K,N I K M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k K T T,k L A A,k D F B,k A F O,k L B L,k A A F,k I L A,k D S R,k B B F,k F A D,k I L I,k B M K,k B J E,k E S R,k A F F,k B M J,k E G J,k B J D,k G O S,k D F J,k B E F,k F B G,k B R M,k D E J,k I O L,k I S E,k I S M,k J L A,k F K G,k I G E,k E M G,k E G K,k E M O,k G S B,k G T Q,k F O K,k J M G,k E F L]),
  ([N D E F,P K Q S,P B D F,P D E J,P Q R T,N A B D,P F I K,N I K M,N I Q R,P E I K],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K T T,k A A F,k A D T,k A T K,k I L A,k D S R,k B B F,k F A D,k I L I,k A D S,k A T J,k B J E,k E S R,k A F F,k D F A,k B J D,k G O S,k D F J,k E T G,k I B E,k L B F,k E K S,k G A M,k G A Q,k D J E,k L B M,k F B L,k F D R,k F K E,k G S A,k D J O,k B R F,k E G F,k A E O,k I I K,k E K L]), ([P E J O,N Q S T,P F I Q,N F J O,P D E J],[k A A G,k A A J,k E T D,k E T E,k I M L,k J A A,k E B L])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N B J K,N J O Q,N Q S T,N E J O,P E G I,P G I K,N A B D,P D G I,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K T T,k K E I,k D E F,k G A K,k D M R,k I L A,k G S B,k G T S,k B K I,k G Q I,k E R Q,k E D S,k E A M,k J B J,k J I K]), ([N J O Q,N A B D,P G I K,N E F G,P B D K,N G Q R,N Q S T,N E J O,P D E F,P B D F,N I Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k K T T,k L A A,k D R B,k B A Q,k D R Q,k E E G,k A A F,k D M R,k I L A,k I L I,k E R J,k B K I,k B M K,k E R L,k D M Q,k E A M,k E G J,k I L T,k I M L,k I M Q,k D K M,k D O M,k E B L,k D M K,k E S B,k L B R,k F A S,k F F J,k F F L,k A J A,k J I L,k K O I,k E D T]),
  ([P B J K,P J O Q],[k A A G,k A A K,k A A M,k A A O,k K T T,k A A F,k I L I,k F F G,k G E K,k E F T,k F F R]), ([N A B D,N I K Q,P D E J,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T T,k L B E,k D R Q,k E E G,k A D T,k D J G,k D M R,k I L A,k B G I,k D Q K,k D S B,k D S R,k E A E,k E F F,k B L S,k B K I,k B G G,k A R F,k B J E,k E S R,k F D J,k F M G,k E A M,k B J D,k G O S,k A K F,k L B O,k F B G,k A K E,k E R J,k E R L,k E R Q,k K E F,k B R B,k D M Q,k I L T,k J A O,k J A Q,k L B Q,k D O S,k B D S,k L B S,k L B T,k B R L,k G A K,k G A L,k L A M,k D F J,k E F L,k G Q I,k E L G,k J B O,k J B J,k G D S,k J I K,k G S L,k E D S,k D K M,k G S M,k K E I]),
  ([P O Q R,P J O Q,P A B D,N F K M,P B D F,N E F G],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T T,k A A D,k I L A,k E R E,k B L L,k I L I,k D F B,k B L M,k F T G,k F R S,k D J L,k G J F,k F T F,k D A R,k F Q J]), ([P M O Q,P A B D,N G K M,N E J Q,N F J Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k K T T,k L A A,k I L A,k I B Q,k A R M,k I L I,k I O M,k E Q Q,k D L D,k F R R,k A J Q,k G I T,k F R T,k D A R]),
  ([N I K Q,P B D F,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K T T,k L D A,k D R Q,k E E G,k A T K,k D J G,k I L A,k B G I,k D S B,k E A E,k E G T,k E I B,k E I D,k A A D,k E I T,k B K I,k A T J,k E J B,k E J D,k B G G,k A R F,k G O S,k E A M,k D F A,k I L T,k D J E,k I M A,k G S A,k L D D,k E F L,k L D B,k G T O,k I M Q,k D E O]), ([N L R S,N B O Q,P B D F,P D G L,N F M R,P F I L,N M Q R],[k A A G,k K D J,k A R I,k E D T,k G M L,k I T E,k G G E]),
  ([P O Q R,P B D F,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D E,k B E Q,k E E G,k A A F,k B T O,k D J G,k D M R,k I L A,k B L L,k A R M,k B E O,k B M K,k B L M,k D S Q,k A R K,k E G J,k B G E,k B I R,k B F O,k F B B,k F A Q,k F I S,k F M Q,k I L T,k D I L,k E G F,k A D F,k A J G,k A L Q,k E J B,k E R L,k F B E,k F B F,k G D M,k I M J,k E Q K,k A J F,k F D A,k A L O,k B R M,k F E O,k J L B,k I Q G,k I Q I,k A G T,k J B Q,k F S Q,k I B S,k D K D,k B F S,k E M R,k E L L,k D E O,k F D D,k G I I,k B Q Q,k I I L,k L D F,k J B R,k J M J,k E A Q,k J L Q,k J O A]), ([P B D F,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K D J,k K T T,k L A A,k L D E,k L D G,k B E Q,k A A F,k A T K,k D J G,k D M R,k I L A,k A R M,k F A D,k I L I,k B E O,k B M K,k E F T,k E G E,k A T J,k A R K,k B I S,k B B A,k E G J,k B K M,k F F G,k F M M,k F O L,k D G S,k B F S,k B R L,k B F O,k D Q M,k B O O,k F M S,k F A R,k F I T,k I O G,k B F Q,k B B B,k E J D,k E R M,k F B G,k F B I,k A O I,k F M I,k D E J,k D F A,k J L D,k J L E,k F K D,k E F O,k I S E,k B O R,k J L S,k E D T,k L A I,k J I D]),
  ([N I L R,N E O Q,P A B D,P D I K,P O Q R,N E J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D Q D,k E E G,k I L A,k B L L,k E G R,k B K I,k D S Q,k D G B,k E A M,k I A A,k E R E,k A D J,k F S T,k F S A,k G L D,k D B F]), ([P G L R,P A B D,P O Q R,N E O Q,P D F K,N F J O,P F G L],[k A A A,k A A B,k A A J,k A A M,k A A Q,k E E G,k I S M,k B K I,k G K S,k B E I,k F S T,k I M M,k E R E]),
  ([P D E J],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D I,k A A F,k A T K,k I L A,k I L I,k A D L,k A D O,k B M K,k A T J,k B I S,k E G J,k D A M,k D B R,k B I R,k E T A,k G R D,k A E J,k A F J,k A K M,k D B M,k A E I,k D D D,k A F I,k A E B,k B Q I,k D A R,k E I B,k E I D,k E I E,k K R J,k G I I,k G S A,k G S B,k G S D,k A I R,k I G G,k B A D,k B A M,k B A E,k D D A,k D D B,k A L O,k A L R,k L D D,k E F L,k I I I,k L D J,k L D K,k E D T,k J I L,k E Q S,k I I D,k F R R,k G I T]), ([N G L R,P I L R,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L D L,k D R Q,k D T R,k E E G,k A A F,k D J G,k D M R,k I L A,k D S R,k E D T,k I L I,k D G J,k A R D,k G G R,k B D M,k B I S,k A Q D,k A Q J,k E O O,k F L E,k F L G,k G R M,k A I J,k D I A,k B I R,k E F T,k J I L,k F R L,k F M A,k F K I,k D A R,k J G I,k I Q F,k I Q I,k G K J,k J G Q,k J I M,k E I L,k E I M,k I I J,k I I T,k I J B,k I K G,k I M I,k E D B]),
  ([P G L R,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k D T R,k A A F,k A T K,k D E B,k D J G,k I L I,k D G J,k G G R,k B M K,k A T J,k B I S,k A Q D,k E O O,k F L E,k G S I,k E G J,k B I R,k F R K,k E F T,k E I J,k F L J,k F M A,k D A E,k D A M,k I S E,k I S M,k G K I,k G K O,k E I L,k F S M,k I J D,k I J E,k E L L,k I R J,k E E T,k G G K]), ([P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L D L,k L D O,k D L I,k E E G,k A A F,k I L A,k D S R,k I L I,k D G J,k E D T,k L D M,k B K I,k E O O,k F L E,k G S F,k G S I,k E A Q,k E A M,k F R M,k E F T,k E I J,k D B F,k F L Q,k G K R,k G L F,k K M L,k G L D,k I D F,k E I L,k E I M,k J M J,k I I T,k I K I,k J O A])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P D E O,P L R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k L D Q,k B E Q,k D R Q,k D T R,k E E G,k A A F,k D J G,k I L A,k D S R,k I L I,k E G M,k D G J,k B E O,k G G R,k B K I,k B I S,k E T Q,k A Q D,k F E F,k F L E,k F L G,k B Q I,k E A M,k B I R,k E F T,k E G F,k G A G,k F B B,k A Q T,k E T R,k D I L,k I D F,k I I T,k J M J,k I J B,k I M J,k I M K,k J I E,k D I T]), ([P I L R,P L R S],[k A A A,k A A B,k A A G,k A A K,k A A O,k K T T,k L D L,k L D Q,k L D R,k B E Q,k D T R,k F M L,k A A F,k D E B,k D J G,k I L I,k D G J,k B E O,k G G R,k A F M,k F E F,k F L G,k B Q I,k A F F,k A E K,k E G F,k J I L,k D F J,k F I S,k G K J,k I L T,k B R F,k D K D,k G D M,k F K K,k E K L,k J I A,k I I S]),
  ([N I L R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k L D Q,k B E Q,k D R Q,k D T R,k E E G,k A A F,k D J G,k I L A,k I L I,k D G J,k B E O,k G G R,k B K I,k B M K,k B T S,k D K G,k B I S,k F E F,k F L E,k F L G,k G S F,k B Q I,k E A M,k E G J,k B I R,k E F T,k E G F,k G A G,k F B B,k F L Q,k D I L,k D I T,k K O A,k I M Q,k G D M]), ([N E O S,N D E O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k L D Q,k L D T,k D Q D,k D T R,k A A F,k B T O,k D J G,k D S R,k I L I,k E G M,k D G J,k L D S,k G G R,k B M K,k B I S,k A R B,k A Q D,k A Q J,k E O O,k F E F,k F L E,k E D T,k B Q I,k E G J,k B I R,k A O A,k A D A,k E F T,k G M A,k I J D,k F B B,k I I R,k A Q T,k B Q Q,k I R J,k G A I,k B S R,k D K M,k I B R]),
  ([N D G I,P E O S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k L D Q,k D K B,k B E Q,k A I G,k A A F,k D J G,k I L A,k I L I,k D G J,k A R E,k B E O,k B Q J,k B M K,k B S J,k F E F,k F L E,k F L G,k G S F,k A I J,k D K D,k E G J,k E F T,k E G F,k F R A,k F M G,k F L J,k F L Q,k E K L,k B G B,k G D M,k B G G,k I M L,k D K M]), ([N D E O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k L D Q,k L D T,k L E A,k D T R,k E E G,k A A F,k I L I,k D G J,k L D S,k L E B,k B K I,k B M K,k G K L,k F E F,k F L E,k E D T,k E G J,k A K F,k G A I,k E F T,k B E I,k F L J,k A K E,k B Q Q,k B R B,k G K T,k G O F,k F E O,k G D O]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D J,k K T T,k L A A,k L D L,k L D Q,k L D T,k L E D,k D Q D,k D T R,k A A F,k B T O,k D J G,k D S R,k I L I,k E G M,k D G J,k L D S,k G G R,k B M K,k B I S,k E T Q,k A Q D,k A Q J,k E O O,k F E F,k F L E,k F L G,k E D T,k B Q I,k E G J,k B I R,k A O A,k A D A,k E F T,k E G F,k F B B,k A Q T,k E T R,k I I R,k I J D,k I R J,k A I O,k B S R,k A I M,k I B R,k B Q Q,k D K M,k G A I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N K M O] := ⟨N K M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 10 11 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [P K Q R] := ⟨P K Q R, List.Mem.head _, p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1.main
