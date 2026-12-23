import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2906 original clauses, 818
learned clauses, 24120 unit-propagation hints, max 84 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [P O R S], [P I L Q], [P F I K]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D I,
  .m1F A B D J, .m3T A B D L, .m3T A B D Q, .m1F A B E F, .m2T A B E F, .m1T A B E J, .m3F A B E L, .m1T A B G J,
  .m1F A B L Q, .m2F A B L Q, .m2T A B L Q, .m3F A B L Q, .m1T A D E F, .m2T A D E F, .m3T A D E F, .m1F A D E I,
  .m3F A D E L, .m1F A D F I, .m3T A D F J, .m3F A D I L, .m1F A E F I, .m3T A E F I, .m3T A E F J, .m3F A E G I
]
private def sp1 : List (OrigSpec) := [
  .m3F A E G K, .m3T A E I J, .m1F A E L Q, .m2F A E L Q, .m3F A E L Q, .m2F A F G I, .m1T A F G J, .m3T A F G J,
  .m3T A F G K, .m3T A F G M, .m3T A F G O, .m2T A F I J, .m1F A F I L, .m3F A F I Q, .m3T A F J M, .m3T A F J O,
  .m2F A F L Q, .m1F A G L Q, .m2F A G L Q, .m3F A G L Q, .m3F A L M O, .m3F A L M Q, .m3F A L O Q, .m1F B D E F,
  .m2F B D E F, .m2T B D E F, .m3F B D E F, .m1F B D E G, .m2F B D E G, .m3F B D E G, .m1F B D E I, .m2F B D E I
]
private def sp2 : List (OrigSpec) := [
  .m3F B D E I, .m1F B D E J, .m3F B D E K, .m2F B D E L, .m3F B D E L, .m1F B D F G, .m2F B D F G, .m3F B D F G,
  .m3T B D F G, .m1F B D F I, .m2F B D F I, .m3F B D F I, .m1F B D F J, .m1T B D F J, .m2T B D F J, .m3T B D F J,
  .m1F B D F K, .m3T B D F K, .m1F B D G I, .m2F B D G L, .m1T B D I J, .m1T B D I K, .m3T B D I K, .m1T B D K O,
  .m2F B D L Q, .m1F B E F I, .m2F B E F I, .m3F B E F I, .m3T B E F I, .m1F B E F J, .m3F B E F J, .m3T B E F L
]
private def sp3 : List (OrigSpec) := [
  .m3F B E G I, .m3T B E G I, .m1F B E G K, .m3F B E G K, .m3F B E G Q, .m3T B E I J, .m1F B E I L, .m1F B E L Q,
  .m2F B E L Q, .m3F B E L Q, .m1F B F G I, .m3F B F G I, .m3T B F G J, .m3T B F G K, .m3T B F I J, .m1F B F I L,
  .m3F B F I Q, .m3F B G I L, .m3F B G I Q, .m1F B G L Q, .m2F B G L Q, .m3F B G L Q, .m3F B I J K, .m3T B J K O,
  .m2T B K M Q, .m3F B L M O, .m3F B L M Q, .m3F B L O Q, .m1F B M O Q, .m3F B M O Q, .m1F D E F G, .m1T D E F G
]
private def sp4 : List (OrigSpec) := [
  .m2F D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m3F D E F I, .m1T D E F J,
  .m2T D E F J, .m1F D E F K, .m3F D E F K, .m3F D E F L, .m3T D E F L, .m2T D E F M, .m3T D E F M, .m2T D E F R,
  .m1F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m1T D E G J, .m2T D E G J, .m1F D E G K, .m3F D E G L,
  .m3T D E G L, .m3F D E G M, .m3T D E G M, .m3F D E G Q, .m1T D E I J, .m2T D E I J, .m3T D E I J, .m1F D E I K
]
private def sp5 : List (OrigSpec) := [
  .m1T D E I K, .m2F D E I K, .m2T D E I K, .m1F D E I L, .m1T D E I L, .m2F D E I L, .m3F D E I L, .m1F D E I M,
  .m1T D E I O, .m3F D E J K, .m1T D E J L, .m3F D E J L, .m2T D E J M, .m3T D E J M, .m1F D E K R, .m1T D E L M,
  .m3F D E L M, .m1F D E L Q, .m3F D E L Q, .m1F D F G I, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m3T D F G I,
  .m1F D F G J, .m1T D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J, .m1T D F G K, .m3F D F G K, .m3T D F G K
]
private def sp6 : List (OrigSpec) := [
  .m3F D F G L, .m2T D F G M, .m3T D F G M, .m2F D F G Q, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m2T D F I K,
  .m3T D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m2F D F I Q, .m3F D F I Q, .m3F D F J L, .m2T D F J M,
  .m3T D F J M, .m2F D F J Q, .m1F D F K L, .m1T D F K M, .m3T D F K M, .m2F D F K Q, .m2T D G I J, .m3T D G I J,
  .m2F D G I L, .m1F D G J K, .m2F D G J K, .m3F D G J K, .m3T D G J K, .m2T D G J M, .m3T D G J M, .m1F D G K L
]
private def sp7 : List (OrigSpec) := [
  .m3T D G K M, .m3T D G K O, .m2F D J K L, .m3F D J K L, .m1T D J K O, .m2T D J K O, .m3T D J K O, .m3T D J K R,
  .m2T D J O R, .m2T D K L O, .m3F D K M O, .m3F D K M Q, .m3F D K O Q, .m2T D K Q R, .m3F D L M Q, .m3F D L O Q,
  .m2T D L Q R, .m1T E F G I, .m2F E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J, .m1T E F G J, .m2T E F G J,
  .m3F E F G J, .m3T E F G J, .m1F E F G K, .m2F E F G K, .m2F E F G L, .m3F E F G L, .m2F E F G Q, .m1F E F I J
]
private def sp8 : List (OrigSpec) := [
  .m2T E F I J, .m3F E F I J, .m3T E F I J, .m1F E F I K, .m2T E F I K, .m3T E F I K, .m1F E F I L, .m2F E F I L,
  .m3F E F I L, .m1F E F I M, .m2F E F I M, .m1F E F I Q, .m2F E F I Q, .m3F E F I Q, .m3F E F I T, .m2F E F J K,
  .m3F E F J K, .m2F E F J L, .m3F E F J L, .m2F E F J M, .m2T E F J M, .m3T E F J M, .m1T E F J Q, .m3T E F J R,
  .m2F E F K L, .m2F E F L Q, .m3F E F L Q, .m2F E F L T, .m2T E G I J, .m3T E G I J, .m1F E G I K, .m3T E G I K
]
private def sp9 : List (OrigSpec) := [
  .m1F E G I L, .m2F E G I L, .m3F E G I L, .m2F E G I M, .m1F E G I Q, .m2F E G I Q, .m3F E G I Q, .m2F E G J K,
  .m2T E G J K, .m2F E G J L, .m3F E G J L, .m2F E G K Q, .m3F E G K Q, .m2F E G L M, .m3F E G L M, .m1F E G L Q,
  .m2F E G L Q, .m1T E I J K, .m2F E I J K, .m3F E I J K, .m1T E I J L, .m2F E I J L, .m1F E I K L, .m2F E I K L,
  .m3F E I K L, .m2F E I K Q, .m3F E I K Q, .m3F E I K R, .m2F E I K T, .m2F E I L M, .m3F E I L M, .m2T E I L O
]
private def sp10 : List (OrigSpec) := [
  .m3T E I L O, .m2T E I L Q, .m3T E I L Q, .m2F E I L T, .m3F E I L T, .m3T E I M O, .m2F E I O Q, .m2F E I O R,
  .m3F E I O R, .m2F E J K L, .m3F E J K L, .m2T E J K M, .m3F E J K M, .m2T E J K O, .m3T E J K O, .m2F E J K Q,
  .m3F E J K Q, .m2F E J M Q, .m3F E J M Q, .m3T E J M Q, .m3F E J O Q, .m2T E K L Q, .m2F E K L T, .m3F E K L T,
  .m2F E K M Q, .m2F E K O Q, .m3F E K O Q, .m3F E L M Q, .m3T E L M Q, .m2F E L M T, .m3F E L M T, .m1F E L O Q
]
private def sp11 : List (OrigSpec) := [
  .m3F E L O Q, .m3F E L O R, .m3T E L Q R, .m2F E L Q T, .m3F E L Q T, .m3F E M O Q, .m1T F G I J, .m2T F G I J,
  .m3T F G I J, .m1T F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m1T F G I L, .m2F F G I L, .m2T F G I L,
  .m3F F G I L, .m1F F G I Q, .m2F F G I T, .m3F F G I T, .m3T F G I T, .m1F F G J K, .m2F F G J K, .m3F F G J K,
  .m1T F G J L, .m3F F G J L, .m1T F G J M, .m2T F G J M, .m1T F G J O, .m3F F G K L, .m1T F G K M, .m3T F G K M
]
private def sp12 : List (OrigSpec) := [
  .m1T F G K O, .m2T F G K O, .m3T F G K O, .m3F F G K R, .m2F F G L T, .m2T F G L T, .m2F F G M T, .m1F F I J K,
  .m3F F I J K, .m1T F I J L, .m2F F I J L, .m1T F I J M, .m2F F I J M, .m2T F I J M, .m1T F I J O, .m2T F I J O,
  .m3T F I J O, .m1T F I J Q, .m3T F I J Q, .m1T F I K L, .m3T F I K L, .m1T F I K M, .m3T F I K M, .m1T F I K O,
  .m2T F I K O, .m3T F I K O, .m1T F I K Q, .m1T F I K R, .m1T F I L M, .m2F F I L M, .m3F F I L M, .m3T F I L M
]
private def sp13 : List (OrigSpec) := [
  .m1F F I L O, .m2T F I L O, .m3T F I L O, .m2T F I L Q, .m3T F I L Q, .m2F F I L T, .m2T F I L T, .m3F F I L T,
  .m3T F I L T, .m2T F I M O, .m2T F I Q R, .m2F F J K L, .m3F F J K L, .m1F F J K M, .m1T F J K M, .m2F F J K M,
  .m3F F J K M, .m3T F J K M, .m1T F J K O, .m2T F J K O, .m3T F J K O, .m2F F J K Q, .m3F F J K Q, .m1T F J L M,
  .m3T F J L M, .m2T F J L O, .m1T F J M O, .m2T F J M O, .m3T F J M O, .m2T F J M S, .m3T F J M S, .m3F F J O Q
]
private def sp14 : List (OrigSpec) := [
  .m3T F J O Q, .m2F F K L T, .m2T F K M O, .m3F F K M O, .m3F F K M Q, .m3T F K M Q, .m3F F K M R, .m3F F K M T,
  .m2F F K O Q, .m3F F K O Q, .m3F F K O R, .m2T F K Q R, .m3T F K Q R, .m1F F L M Q, .m3F F L M Q, .m3F F L M T,
  .m1F F L O Q, .m3F F L O Q, .m1F F M O Q, .m3F F M O Q, .m3T F M O Q, .m2F G I J K, .m1T G I J L, .m2T G I J M,
  .m3T G I J M, .m1T G I J O, .m2T G I J O, .m3T G I J O, .m1T G I J Q, .m1F G I K L, .m1F G I K M, .m2T G I K M
]
private def sp15 : List (OrigSpec) := [
  .m1T G I K O, .m2T G I K O, .m3T G I K O, .m2F G I L M, .m3F G I L M, .m3T G I L M, .m2T G I L O, .m1T G I L Q,
  .m3T G I L Q, .m2F G I L T, .m2T G I L T, .m3F G I L T, .m3T G I L T, .m2T G I M O, .m3T G I M Q, .m2T G I Q R,
  .m2T G I R S, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3T G J K M, .m1T G J K O,
  .m2T G J K O, .m3T G J K O, .m2F G J K Q, .m2T G J K Q, .m3F G J K Q, .m1T G J L M, .m2T G J M O, .m2F G J M Q
]
private def sp16 : List (OrigSpec) := [
  .m2T G J M S, .m3T G J M S, .m2F G J O Q, .m3F G J O Q, .m2T G J Q R, .m3T G J Q R, .m2T G K L M, .m3T G K L M,
  .m2F G K L T, .m2T G K M O, .m3T G K M Q, .m1F G K M R, .m3F G K M T, .m1F G K O Q, .m2F G K O Q, .m3F G K O Q,
  .m2T G K Q R, .m3T G K Q R, .m1F G L M O, .m3F G L M O, .m1F G L M Q, .m3F G L M Q, .m1F G L M R, .m1T G L M T,
  .m2F G L M T, .m1F G L O Q, .m3F G L O Q, .m1T G L O T, .m3F G L R T, .m3T G M Q T, .m3T G O Q T, .m3T G O R T
]
private def sp17 : List (OrigSpec) := [
  .m2F G Q R S, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m1F I J K Q, .m2F I J K Q,
  .m3F I J K Q, .m1F I J K R, .m3F I J K R, .m2F I J L M, .m2F I J L Q, .m1F I J M O, .m2F I J M Q, .m1F I J M R,
  .m3F I J M R, .m2F I J O Q, .m1F I J O R, .m3F I J O R, .m2F I J Q R, .m2T I K L M, .m3T I K L M, .m1T I K L Q,
  .m2F I K L Q, .m1F I K L T, .m1F I K M O, .m2T I K M O, .m3F I K M O, .m1F I K M Q, .m2F I K M Q, .m3F I K M Q
]
private def sp18 : List (OrigSpec) := [
  .m3F I K M R, .m1F I K O Q, .m1T I K O Q, .m2F I K O Q, .m3F I K O Q, .m2F I K O R, .m3F I K O R, .m2F I K Q T,
  .m3F I K Q T, .m3T I K Q T, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m2T I L M Q, .m3F I L M Q,
  .m3F I L M R, .m2F I L M T, .m3F I L M T, .m3T I L M T, .m2T I L O Q, .m1T I L O T, .m3T I L O T, .m1T I L Q R,
  .m3T I L Q R, .m1T I L Q T, .m3T I L Q T, .m3F I L S T, .m3F I M O Q, .m1F I M O R, .m3T I M Q T, .m1T I O Q R
]
private def sp19 : List (OrigSpec) := [
  .m2F I O Q R, .m3T I O Q R, .m3T I O Q S, .m3F I O Q T, .m3T I O Q T, .m2F I O R T, .m3F I O R T, .m3T I O S T,
  .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m2F J K L T, .m3F J K L T, .m1F J K M O, .m2T J K M O, .m3F J K M O,
  .m1T J K M Q, .m2T J K M Q, .m3T J K M Q, .m2T J K M R, .m3F J K M R, .m1F J K M S, .m2T J K M S, .m2F J K M T,
  .m1T J K O Q, .m3T J K O Q, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m2F J K R S, .m2T J K R S, .m3T J K R S
]
private def sp20 : List (OrigSpec) := [
  .m1T J L M O, .m2T J L M O, .m2T J L M Q, .m2T J L Q R, .m1F J M O Q, .m3T J M O Q, .m2T J M O R, .m3T J M O R,
  .m1T J M O S, .m2T J M O S, .m3T J M O T, .m1T J M Q R, .m2F J M Q R, .m3T J M Q R, .m1T J M Q S, .m1T J M R S,
  .m2F J M R S, .m2T J M R S, .m3F J M R S, .m3T J M R S, .m2T J O R S, .m3T J O R S, .m2F J Q R S, .m3F J Q R S,
  .m2T K L M O, .m2F K L M Q, .m2T K L M Q, .m3T K L M Q, .m2T K L M R, .m1T K L M T, .m3T K L M T, .m2T K L O Q
]
private def sp21 : List (OrigSpec) := [
  .m2T K L Q R, .m1T K L Q T, .m1F K M O Q, .m1T K M O Q, .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m3T K M O Q,
  .m1F K M O R, .m2T K M O R, .m3F K M O R, .m2T K M O S, .m3T K M O T, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R,
  .m1T K M Q S, .m3T K M Q S, .m2F K M Q T, .m3T K M Q T, .m2F K M R S, .m2T K M R S, .m3T K M R T, .m2T K M S T,
  .m2F K O Q R, .m2F K O Q T, .m3F K O Q T, .m2F K O R T, .m3F K O R T, .m2F K O S T, .m2F K Q R S, .m3F K Q R S
]
private def sp22 : List (OrigSpec) := [
  .m1T K Q R T, .m3F K Q R T, .m3T K Q R T, .m3F K Q S T, .m2F K R S T, .m1F L M O Q, .m3F L M O Q, .m1F L M O R,
  .m3F L M O R, .m3T L M O T, .m1F L M Q R, .m2F L M Q R, .m2T L M Q R, .m3F L M Q R, .m1T L M Q T, .m3T L M Q T,
  .m3F L M R T, .m3T L O Q S, .m2T L O R S, .m2F L O R T, .m3F L O R T, .m2F L O S T, .m2F L Q R S, .m3F L Q R S,
  .m1T M O Q R, .m2F M O Q R, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m3T M O Q T, .m2T M O R S, .m3T M O R S
]
private def sp23 : List (OrigSpec) := [
  .m2F M O R T, .m3F M O R T, .m1F M O S T, .m2F M O S T, .m2T M O S T, .m2F M Q R S, .m3F M Q R S, .m1T M Q R T,
  .m3T M Q R T, .m2F M Q S T, .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T, .m1T O Q R T,
  .m2F O Q R T, .m1T O Q S T, .m3T O Q S T, .m1T O R S T, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G,
  .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D F O, .k5 A B D F R, .k5 A B D G J, .k5 A B D G M
]
private def sp24 : List (OrigSpec) := [
  .k5 A B D G O, .k5 A B D I J, .k5 A B D I O, .k5 A B D J M, .k5 A B D K O, .k5 A B D L O, .k5 A B D M O, .k5 A B D Q R,
  .k5 A B E F G, .k5 A B E F J, .k5 A B E F M, .k5 A B E G J, .k5 A B E I J, .k5 A B E J M, .k5 A B E J O, .k5 A B E M O,
  .k5 A B F G J, .k5 A B F G K, .k5 A B F G M, .k5 A B F G O, .k5 A B F G R, .k5 A B F I K, .k5 A B F J M, .k5 A B F J O,
  .k5 A B F J R, .k5 A B F K O, .k5 A B F M O, .k5 A B G I J, .k5 A B J K O, .k5 A B L Q R, .k5 A D E F G, .k5 A D E F J
]
private def sp25 : List (OrigSpec) := [
  .k5 A D E F M, .k5 A D E G J, .k5 A D E G M, .k5 A D E I J, .k5 A D E I K, .k5 A D E I O, .k5 A D E J M, .k5 A D E K O,
  .k5 A D E L M, .k5 A D E L O, .k5 A D E L Q, .k5 A D E M S, .k5 A D F G J, .k5 A D F G M, .k5 A D F I J, .k5 A D F J M,
  .k5 A D F J O, .k5 A D F K O, .k5 A D F M O, .k5 A D G J O, .k5 A D G K O, .k5 A D I J O, .k5 A D I K O, .k5 A D J K O,
  .k5 A D J M S, .k5 A E F G J, .k5 A E F G K, .k5 A E F G M, .k5 A E F G O, .k5 A E F I K, .k5 A E F J K, .k5 A E F J M
]
private def sp26 : List (OrigSpec) := [
  .k5 A E F J O, .k5 A E F K O, .k5 A E F M O, .k5 A E G I J, .k5 A E G J O, .k5 A E I J M, .k5 A E I J O, .k5 A E I K O,
  .k5 A E I L M, .k5 A E I L O, .k5 A E J K O, .k5 A E J M O, .k5 A F G I J, .k5 A F G J M, .k5 A F G K M, .k5 A F G K O,
  .k5 A F G M O, .k5 A F G R S, .k5 A F I K M, .k5 A F I K O, .k5 A F I L M, .k5 A F I L T, .k5 A F J K O, .k5 A F J M O,
  .k5 A F J M R, .k5 A F J M S, .k5 A F M Q R, .k5 A F M R S, .k5 A F O Q R, .k5 A F O R S, .k5 A G I J M, .k5 A G I K O
]
private def sp27 : List (OrigSpec) := [
  .k5 A I L Q R, .k5 A J K Q R, .k5 A J M R S, .k5 A L M Q R, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G O,
  .k5 B D F I J, .k5 B D F I K, .k5 B D F I O, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O, .k5 B D F J Q,
  .k5 B D F K O, .k5 B D F L O, .k5 B D F L Q, .k5 B D F L T, .k5 B D F Q R, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O,
  .k5 B D G J R, .k5 B D G K M, .k5 B D G K O, .k5 B D G M O, .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O
]
private def sp28 : List (OrigSpec) := [
  .k5 B D J K M, .k5 B D J K O, .k5 B D J L M, .k5 B D J M O, .k5 B D J M S, .k5 B D K M O, .k5 B D O R S, .k5 B E F G J,
  .k5 B E F G K, .k5 B E F G M, .k5 B E F I J, .k5 B E F I K, .k5 B E F J M, .k5 B E F K O, .k5 B E F L O, .k5 B E F L Q,
  .k5 B E F M O, .k5 B E F Q R, .k5 B E G I J, .k5 B E G J M, .k5 B E G J O, .k5 B E G K M, .k5 B E G K O, .k5 B E G M O,
  .k5 B E I J M, .k5 B E I J O, .k5 B E I J Q, .k5 B E I K M, .k5 B E I K O, .k5 B E I K Q, .k5 B E I L M, .k5 B E I L O
]
private def sp29 : List (OrigSpec) := [
  .k5 B E I L T, .k5 B E I M O, .k5 B E I M Q, .k5 B E I Q R, .k5 B E J K O, .k5 B E K M O, .k5 B E L M Q, .k5 B F G I J,
  .k5 B F G J M, .k5 B F G K M, .k5 B F G K R, .k5 B F I K M, .k5 B F I K O, .k5 B F I K Q, .k5 B F I L M, .k5 B F I L O,
  .k5 B F I L T, .k5 B F J K O, .k5 B F J M R, .k5 B F J M S, .k5 B F J R S, .k5 B F K M O, .k5 B G I L O, .k5 B G K M O,
  .k5 B I J M O, .k5 B I K M O, .k5 B I L M Q, .k5 B I L Q R, .k5 B J K M O, .k5 B J K R S, .k5 B J M R S, .k5 B J O R S
]
private def sp30 : List (OrigSpec) := [
  .k5 B K L M Q, .k5 B L Q R T, .k5 B M O Q S, .k5 B M O R S, .k5 D E F G I, .k5 D E F G J, .k5 D E F G K, .k5 D E F G M,
  .k5 D E F G O, .k5 D E F G Q, .k5 D E F I J, .k5 D E F I K, .k5 D E F I M, .k5 D E F I O, .k5 D E F J K, .k5 D E F J M,
  .k5 D E F J O, .k5 D E F K O, .k5 D E F K Q, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M O, .k5 D E F M Q, .k5 D E F M S,
  .k5 D E F Q R, .k5 D E G I J, .k5 D E G I M, .k5 D E G J M, .k5 D E G J O, .k5 D E G J R, .k5 D E G K M, .k5 D E G K O
]
private def sp31 : List (OrigSpec) := [
  .k5 D E G L M, .k5 D E G L O, .k5 D E G M O, .k5 D E G M S, .k5 D E G Q R, .k5 D E I J M, .k5 D E I J O, .k5 D E I K M,
  .k5 D E I K O, .k5 D E I K Q, .k5 D E I K R, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q, .k5 D E I Q R,
  .k5 D E J K M, .k5 D E J K O, .k5 D E J L O, .k5 D E J M O, .k5 D E J M S, .k5 D E J O S, .k5 D E J Q R, .k5 D E K L M,
  .k5 D E K M O, .k5 D E K M S, .k5 D E K O S, .k5 D E K Q R, .k5 D E L M Q, .k5 D E L Q R, .k5 D E L Q S, .k5 D E M Q R
]
private def sp32 : List (OrigSpec) := [
  .k5 D E M R S, .k5 D E O Q R, .k5 D E O Q S, .k5 D E O R S, .k5 D F G I J, .k5 D F G I K, .k5 D F G I O, .k5 D F G J K,
  .k5 D F G J L, .k5 D F G J M, .k5 D F G J O, .k5 D F G J Q, .k5 D F G K M, .k5 D F G K O, .k5 D F G K Q, .k5 D F G L M,
  .k5 D F G L O, .k5 D F G L Q, .k5 D F G M O, .k5 D F G M Q, .k5 D F G O R, .k5 D F G Q R, .k5 D F G Q S, .k5 D F G R S,
  .k5 D F I J M, .k5 D F I J O, .k5 D F I J Q, .k5 D F I J R, .k5 D F I K M, .k5 D F I K O, .k5 D F I K Q, .k5 D F I K R
]
private def sp33 : List (OrigSpec) := [
  .k5 D F I L M, .k5 D F I L O, .k5 D F I L T, .k5 D F I M O, .k5 D F I M R, .k5 D F I Q R, .k5 D F J K M, .k5 D F J K O,
  .k5 D F J K Q, .k5 D F J L O, .k5 D F J M O, .k5 D F J M Q, .k5 D F J M R, .k5 D F J M S, .k5 D F J O Q, .k5 D F J O R,
  .k5 D F J Q R, .k5 D F J R S, .k5 D F K M O, .k5 D F K M R, .k5 D F K Q R, .k5 D F K R S, .k5 D F M Q R, .k5 D F M R S,
  .k5 D F O R S, .k5 D G I J O, .k5 D G I K M, .k5 D G I K O, .k5 D G I K R, .k5 D G I L O, .k5 D G I M O, .k5 D G I M R
]
private def sp34 : List (OrigSpec) := [
  .k5 D G I Q R, .k5 D G J K M, .k5 D G J K O, .k5 D G J L M, .k5 D G J M R, .k5 D G J M S, .k5 D G J O R, .k5 D G J O S,
  .k5 D G J R S, .k5 D G K M O, .k5 D G K M R, .k5 D G K Q R, .k5 D G K R S, .k5 D G L M O, .k5 D G M Q R, .k5 D G M R S,
  .k5 D G O R S, .k5 D I J M O, .k5 D I J Q R, .k5 D I K M O, .k5 D I K Q R, .k5 D I L M Q, .k5 D I L Q R, .k5 D I M R T,
  .k5 D I O R S, .k5 D J K M O, .k5 D J K M R, .k5 D J K M T, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K R S, .k5 D J M Q R
]
private def sp35 : List (OrigSpec) := [
  .k5 D J M R S, .k5 D J M R T, .k5 D J O Q S, .k5 D J O R S, .k5 D K M Q R, .k5 D K M Q S, .k5 D K M R S, .k5 D K O Q S,
  .k5 D L M Q R, .k5 E F G I J, .k5 E F G J M, .k5 E F G J O, .k5 E F G K M, .k5 E F G K O, .k5 E F G L M, .k5 E F G L O,
  .k5 E F G M O, .k5 E F G Q R, .k5 E F I J M, .k5 E F I J Q, .k5 E F I J R, .k5 E F I K M, .k5 E F I K O, .k5 E F I K Q,
  .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I L T, .k5 E F I Q R, .k5 E F J K M, .k5 E F J K O, .k5 E F J M O
]
private def sp36 : List (OrigSpec) := [
  .k5 E F J M R, .k5 E F J M S, .k5 E F K M O, .k5 E F K M S, .k5 E F K Q R, .k5 E F L Q R, .k5 E F M Q R, .k5 E F O Q R,
  .k5 E F O R S, .k5 E G I J M, .k5 E G I J O, .k5 E G I J R, .k5 E G I K M, .k5 E G I K O, .k5 E G I K Q, .k5 E G I L M,
  .k5 E G I L O, .k5 E G I L T, .k5 E G I M O, .k5 E G I Q R, .k5 E G J K M, .k5 E G J K O, .k5 E G J L O, .k5 E G J Q R,
  .k5 E G K M O, .k5 E G K Q R, .k5 E G L Q R, .k5 E G O R S, .k5 E I J M O, .k5 E I K L M, .k5 E I K Q R, .k5 E I L M O
]
private def sp37 : List (OrigSpec) := [
  .k5 E I L M Q, .k5 E I L O Q, .k5 E I L Q R, .k5 E I M Q R, .k5 E I O Q S, .k5 E I O R S, .k5 E J K M O, .k5 E J K M S,
  .k5 E J K O R, .k5 E J K Q R, .k5 E J K R S, .k5 E J L M O, .k5 E J M Q R, .k5 E J M S T, .k5 E J O Q S, .k5 E J O R S,
  .k5 E K L M Q, .k5 E K L Q R, .k5 E K M Q R, .k5 E K M Q S, .k5 E L M Q R, .k5 E L M Q S, .k5 E L O Q S, .k5 E M O Q R,
  .k5 E M O R S, .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q
]
private def sp38 : List (OrigSpec) := [
  .k5 F G I L M, .k5 F G I L O, .k5 F G I L T, .k5 F G I M O, .k5 F G I M Q, .k5 F G I M R, .k5 F G I Q R, .k5 F G J K M,
  .k5 F G J K O, .k5 F G J K Q, .k5 F G J L M, .k5 F G J L O, .k5 F G J M O, .k5 F G J M S, .k5 F G J Q R, .k5 F G J R S,
  .k5 F G K L M, .k5 F G K L R, .k5 F G K M O, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L M R, .k5 F G L Q R,
  .k5 F G L Q S, .k5 F G M O R, .k5 F G M Q R, .k5 F G M Q S, .k5 F G M R S, .k5 F G O Q R, .k5 F G O Q S, .k5 F G O R S
]
private def sp39 : List (OrigSpec) := [
  .k5 F I J M O, .k5 F I J Q R, .k5 F I J Q S, .k5 F I K L M, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K M S,
  .k5 F I K O Q, .k5 F I K O S, .k5 F I K O T, .k5 F I K Q R, .k5 F I K Q T, .k5 F I K R S, .k5 F I L M O, .k5 F I L M Q,
  .k5 F I L O Q, .k5 F I L Q R, .k5 F I L Q S, .k5 F I M Q R, .k5 F I M Q S, .k5 F I M R S, .k5 F I O Q R, .k5 F I O Q S,
  .k5 F I O R S, .k5 F J K M O, .k5 F J K M Q, .k5 F J K M S, .k5 F J K M T, .k5 F J K O Q, .k5 F J K O R, .k5 F J K O S
]
private def sp40 : List (OrigSpec) := [
  .k5 F J K O T, .k5 F J K Q R, .k5 F J K Q T, .k5 F J K R S, .k5 F J K R T, .k5 F J L M O, .k5 F J L M Q, .k5 F J L Q R,
  .k5 F J M O Q, .k5 F J M O R, .k5 F J M Q R, .k5 F J M R S, .k5 F J M R T, .k5 F J M S T, .k5 F J O Q R, .k5 F J O Q S,
  .k5 F J O R S, .k5 F K L M O, .k5 F K L M Q, .k5 F K M Q R, .k5 F K M Q S, .k5 F K M Q T, .k5 F K M R S, .k5 F K O Q R,
  .k5 F K O Q S, .k5 F K O R S, .k5 F L M Q R, .k5 F L O Q S, .k5 F M O Q R, .k5 F M O Q S, .k5 F M O Q T, .k5 F M O R S
]
private def sp41 : List (OrigSpec) := [
  .k5 G I J M O, .k5 G I J M R, .k5 G I J M S, .k5 G I J R S, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q,
  .k5 G I L Q R, .k5 G I M Q R, .k5 G I O Q S, .k5 G I O R S, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M S, .k5 G J K M T,
  .k5 G J K O Q, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q T, .k5 G J K R S, .k5 G J L M O, .k5 G J L M Q,
  .k5 G J L Q R, .k5 G J M O Q, .k5 G J M Q R, .k5 G J M Q S, .k5 G J M R S, .k5 G J M S T, .k5 G J O Q R, .k5 G J O Q S
]
private def sp42 : List (OrigSpec) := [
  .k5 G J O R S, .k5 G J O S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L Q R, .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S,
  .k5 G L M Q R, .k5 G L M Q S, .k5 G L O Q S, .k5 G M O Q R, .k5 G M O Q S, .k5 G M O R S, .k5 I K L M Q, .k5 I K M Q R,
  .k5 I K O R S, .k5 I L M Q R, .k5 I L M Q S, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O R S, .k5 I L Q R T, .k5 I M O Q T,
  .k5 I M O R S, .k5 J K M O Q, .k5 J K M Q R, .k5 J K M Q S, .k5 J K M Q T, .k5 J K M R S, .k5 J K O Q R, .k5 J K O Q S
]
private def sp43 : List (OrigSpec) := [
  .k5 J K O Q T, .k5 J K O R S, .k5 J K O R T, .k5 J K R S T, .k5 J L M Q R, .k5 J L Q R T, .k5 J M O Q R, .k5 J M O Q S,
  .k5 J M O Q T, .k5 J M O R S, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M R S, .k5 K M O Q S, .k5 K M O R S, .k5 M O R S T,
  .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F J, .k6 A B D E F L, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G J, .k6 A B D E G L,
  .k6 A B D E G M, .k6 A B D E G Q, .k6 A B D E G T, .k6 A B D E I K, .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E I Q, .k6 A B D E I T
]
private def sp44 : List (OrigSpec) := [
  .k6 A B D E J K, .k6 A B D E J L, .k6 A B D E J T, .k6 A B D E K L, .k6 A B D E K T, .k6 A B D E L M, .k6 A B D E L O, .k6 A B D E L Q,
  .k6 A B D E L R, .k6 A B D E L T, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E Q T, .k6 A B D F G I, .k6 A B D F G L, .k6 A B D F G T,
  .k6 A B D F I L, .k6 A B D F I T, .k6 A B D F J K, .k6 A B D F K L, .k6 A B D G I L, .k6 A B D G I T, .k6 A B D G K L, .k6 A B D G L T,
  .k6 A B D I L T, .k6 A B D J K L, .k6 A B D K L T, .k6 A B D L M Q, .k6 A B D L M T, .k6 A B E G I L, .k6 A B E G I T, .k6 A B E G L T
]
private def sp45 : List (OrigSpec) := [
  .k6 A B E I K L, .k6 A B E I L T, .k6 A B E K L T, .k6 A B E L M Q, .k6 A B E L M T, .k6 A B E L Q R, .k6 A B E L Q T, .k6 A B E Q R S,
  .k6 A B F G I T, .k6 A B F G L T, .k6 A B F I L T, .k6 A B F J K L, .k6 A B G I L T, .k6 A B G K L T, .k6 A B G L M Q, .k6 A B G L M T,
  .k6 A B G L Q T, .k6 A B I J K L, .k6 A B I K L T, .k6 A B I K Q T, .k6 A B I L M T, .k6 A B L M Q T, .k6 A B Q R S T, .k6 A D E F G I,
  .k6 A D E F G L, .k6 A D E F I L, .k6 A D E F K L, .k6 A D E F L T, .k6 A D E G I K, .k6 A D E G I L, .k6 A D E G L Q, .k6 A D E G L T
]
private def sp46 : List (OrigSpec) := [
  .k6 A D E I L T, .k6 A D E K L T, .k6 A D E L Q R, .k6 A D F G I L, .k6 A D F G K L, .k6 A D F G L T, .k6 A D F I L T, .k6 A D F J K L,
  .k6 A D G I L T, .k6 A D I K Q T, .k6 A D I L M T, .k6 A D L M Q T, .k6 A E F G K L, .k6 A E F I L T, .k6 A E F J K L, .k6 A E F K L T,
  .k6 A E F L M T, .k6 A E G I L T, .k6 A E G K L T, .k6 A E G L M T, .k6 A E I K L T, .k6 A E I K Q T, .k6 A E I L M T, .k6 A E J K L T,
  .k6 A E L M Q T, .k6 A E L Q S T, .k6 A E Q R S T, .k6 A F G I K L, .k6 A F G I L M, .k6 A F G I L T, .k6 A F G J K L, .k6 A F G L R S
]
private def sp47 : List (OrigSpec) := [
  .k6 A F I L M T, .k6 A F J K L T, .k6 A F J L Q T, .k6 A F L M Q T, .k6 A F L Q R S, .k6 A G I K L T, .k6 A G I K Q T, .k6 A G I L M T,
  .k6 A G I O R T, .k6 A G J K L T, .k6 A G J K Q T, .k6 A G L M Q T, .k6 A G L Q S T, .k6 A G Q R S T, .k6 A I J K L T, .k6 A I J K Q T,
  .k6 A I K M Q T, .k6 A L M O Q T, .k6 A L M R S T, .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G T,
  .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F I T, .k6 B D E F J K, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F L T, .k6 B D E F M O
]
private def sp48 : List (OrigSpec) := [
  .k6 B D E F M T, .k6 B D E G I L, .k6 B D E G I T, .k6 B D E G J L, .k6 B D E G K L, .k6 B D E G K T, .k6 B D E G L M, .k6 B D E G L Q,
  .k6 B D E G L T, .k6 B D E I K L, .k6 B D E I K T, .k6 B D E I L M, .k6 B D E I L T, .k6 B D E I M T, .k6 B D E I Q T, .k6 B D E J K L,
  .k6 B D E J L T, .k6 B D E J O Q, .k6 B D E K L T, .k6 B D E K Q T, .k6 B D E L M Q, .k6 B D E L M T, .k6 B D E L Q R, .k6 B D E L Q S,
  .k6 B D E L Q T, .k6 B D E L R S, .k6 B D E M Q R, .k6 B D E M Q T, .k6 B D E O Q T, .k6 B D E O R T, .k6 B D E Q R S, .k6 B D F G I K
]
private def sp49 : List (OrigSpec) := [
  .k6 B D F G I L, .k6 B D F G I T, .k6 B D F G J L, .k6 B D F G K L, .k6 B D F G L M, .k6 B D F G L Q, .k6 B D F G L R, .k6 B D F G L T,
  .k6 B D F G M R, .k6 B D F G M T, .k6 B D F G O T, .k6 B D F I L M, .k6 B D F I L T, .k6 B D F I M Q, .k6 B D F I O Q, .k6 B D F J K L,
  .k6 B D F J L T, .k6 B D F J M T, .k6 B D F K L T, .k6 B D F K M T, .k6 B D F L M Q, .k6 B D F M Q T, .k6 B D G I K L, .k6 B D G I L M,
  .k6 B D G I L T, .k6 B D G I R T, .k6 B D G J K L, .k6 B D G J L T, .k6 B D G K L T, .k6 B D I J K L, .k6 B D I K L T, .k6 B D I K M Q
]
private def sp50 : List (OrigSpec) := [
  .k6 B D I K Q T, .k6 B D I L M T, .k6 B D I O Q T, .k6 B D J K L Q, .k6 B D J K L S, .k6 B D J K L T, .k6 B D L M Q T, .k6 B D L O R T,
  .k6 B D L Q R S, .k6 B D L Q S T, .k6 B D L R S T, .k6 B E F G I L, .k6 B E F G K L, .k6 B E F I L T, .k6 B E F J K L, .k6 B E F M Q T,
  .k6 B E G I L T, .k6 B E G J K L, .k6 B E G K Q T, .k6 B E I J K L, .k6 B E I K L T, .k6 B E I K M Q, .k6 B E I K Q T, .k6 B E I L M T,
  .k6 B E I M Q T, .k6 B E I O Q T, .k6 B E J K L T, .k6 B E J K Q T, .k6 B E K M Q T, .k6 B E L M Q T, .k6 B E L Q R S, .k6 B E L Q S T
]
private def sp51 : List (OrigSpec) := [
  .k6 B E Q R S T, .k6 B F G I L T, .k6 B F G J K L, .k6 B F I L M T, .k6 B F J K L T, .k6 B F J K Q T, .k6 B F K M Q T, .k6 B F Q R S T,
  .k6 B G I K L T, .k6 B G I K M Q, .k6 B G I K Q T, .k6 B G I L M T, .k6 B G I O Q T, .k6 B G I O R T, .k6 B G J K L T, .k6 B G J K Q T,
  .k6 B G K M Q T, .k6 B G L M Q T, .k6 B G L Q R S, .k6 B G L R S T, .k6 B G Q R S T, .k6 B I J K L T, .k6 B I J K Q T, .k6 B I J K R T,
  .k6 B I K M Q T, .k6 B I K O Q T, .k6 B I K O R T, .k6 B I L M S T, .k6 B K Q R S T, .k6 B L M O Q T, .k6 B L M O R T, .k6 B L M R S T
]
private def sp52 : List (OrigSpec) := [
  .k6 B L Q R S T, .k6 B M Q R S T, .k6 D E F G I Q, .k6 D E F I L T, .k6 D E F J K L, .k6 D E F J M O, .k6 D E I L M T, .k6 D E L M Q T,
  .k6 D E L Q R S, .k6 D F G I L M, .k6 D F G I L T, .k6 D F G J K L, .k6 D F G J L T, .k6 D F G K L T, .k6 D F I J K L, .k6 D F I L M T,
  .k6 D F I O Q T, .k6 D F I O R T, .k6 D F J K L T, .k6 D F J K Q T, .k6 D F J O R T, .k6 D F K O R T, .k6 D F M O R T, .k6 D F M O S T,
  .k6 D G I L M T, .k6 D G J K L T, .k6 D G J K Q T, .k6 D G K M Q T, .k6 D I J K L T, .k6 D I J K Q T, .k6 D I J K R T, .k6 D I K O Q T
]
private def sp53 : List (OrigSpec) := [
  .k6 D I L M S T, .k6 D K M R S T, .k6 D K Q R S T, .k6 D L M O Q T, .k6 D L M R S T, .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F G I L T,
  .k6 E F G I O Q, .k6 E F G I R T, .k6 E F G J K L, .k6 E F G J M R, .k6 E F G K L T, .k6 E F G R S T, .k6 E F I L M T, .k6 E F I M Q T,
  .k6 E F I O Q T, .k6 E F J K L T, .k6 E F J K Q T, .k6 E F J K S T, .k6 E F K M Q T, .k6 E F K O Q T, .k6 E F K O R T, .k6 E F K R S T,
  .k6 E F L M Q T, .k6 E F L O Q T, .k6 E F L Q R S, .k6 E F Q R S T, .k6 E G I K L T, .k6 E G I K M Q, .k6 E G I K Q T, .k6 E G I L M T
]
private def sp54 : List (OrigSpec) := [
  .k6 E G I M Q T, .k6 E G I O Q T, .k6 E G I O R T, .k6 E G J K L T, .k6 E G J K Q T, .k6 E G K M Q T, .k6 E G K O Q T, .k6 E G K O R T,
  .k6 E G K R S T, .k6 E G L M Q T, .k6 E G L O R T, .k6 E G Q R S T, .k6 E I J K L T, .k6 E I J K M Q, .k6 E I J K Q T, .k6 E I J K R T,
  .k6 E I K L S T, .k6 E I K M Q T, .k6 E I K M S T, .k6 E I K O Q T, .k6 E I K O R T, .k6 E I K Q R S, .k6 E I K R S T, .k6 E I L M Q T,
  .k6 E I L M S T, .k6 E I L R S T, .k6 E I M O Q T, .k6 E I M O R T, .k6 E I Q R S T, .k6 E J K M Q T, .k6 E J L M S T, .k6 E J M O R T
]
private def sp55 : List (OrigSpec) := [
  .k6 E K M R S T, .k6 E K Q R S T, .k6 E L M O Q T, .k6 E L M O R T, .k6 E L M O S T, .k6 E L M R S T, .k6 E L Q R S T, .k6 E M Q R S T,
  .k6 F G I L M T, .k6 F G I O R T, .k6 F G J K L T, .k6 F G J K Q T, .k6 F G K M Q T, .k6 F G K O Q T, .k6 F G K O R T, .k6 F G L Q R S,
  .k6 F G Q R S T, .k6 F I J K L T, .k6 F I J K Q T, .k6 F I L M R S, .k6 F I L M S T, .k6 F I Q R S T, .k6 F J K M Q T, .k6 F J K M R T,
  .k6 F J O Q R S, .k6 F K Q R S T, .k6 F L M R S T, .k6 F L Q R S T, .k6 F M Q R S T, .k6 G I K M Q T, .k6 G I K M S T, .k6 G I K O Q T
]
private def sp56 : List (OrigSpec) := [
  .k6 G I K O R T, .k6 G I K R S T, .k6 G I L M S T, .k6 G I L R S T, .k6 G I M Q R S, .k6 G I Q R S T, .k6 G J L Q R S, .k6 G K M O Q T,
  .k6 G K M R S T, .k6 G K Q R S T, .k6 G L M O Q T, .k6 G L M R S T, .k6 G L Q R S T, .k6 G M Q R S T, .k6 I J K L R T, .k6 I J K L S T,
  .k6 I J K M O Q, .k6 I J K M Q T, .k6 I J K M R S, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L M S T, .k6 I J L Q R S, .k6 I J M O Q T,
  .k6 I J M O R T, .k6 I J O Q R S, .k6 I J Q R S T, .k6 I K M O Q T, .k6 I K M O R T, .k6 I K M R S T, .k6 I K Q R S T, .k6 I L M R S T
]
private def sp57 : List (OrigSpec) := [
  .k6 I M Q R S T, .k6 J M Q R S T, .k6 K M Q R S T, .k6 L M Q R S T, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F,
  .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G, .j44 A I B E D F, .j35 A I B D E F, .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G,
  .j35 A I E D F G, .j35 A I F B D E, .j35 A I G B D E, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B G D E, .j44 A J B G D F,
  .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I F G, .j44 A J E F B D, .j44 A J E F D G, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I D G
]
private def sp58 : List (OrigSpec) := [
  .j44 A J E I F G, .j44 A J F G D E, .j44 A J G I D E, .j35 A J E B D G, .j35 A J F B D E, .j35 A J G B D E, .j35 A J G B D F, .j35 A J I B D E,
  .j35 A J I B D F, .j35 A J I B D G, .j35 A J I D E F, .j35 A J I D E G, .j44 A K B E D F, .j44 A K B E D G, .j44 A K B F D E, .j44 A K B G D E,
  .j44 A K B G D F, .j44 A K D E F J, .j44 A K E F B D, .j44 A K E G B D, .j44 A K F I D J, .j35 A K I B D E, .j44 A L B D F I, .j44 A L B D J K,
  .j44 A L B E F I, .j44 A L D E J K, .j35 A L B B D E, .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D F I, .j35 A L B E F I, .j35 A L B F G I
]
private def sp59 : List (OrigSpec) := [
  .j35 A L B F J K, .j35 A L E B D G, .j35 A L E B D I, .j35 A L F B D E, .j35 A L G B D E, .j35 A L G B D I, .j44 A M E G J K, .j44 A M I L J K,
  .j35 A M L B D E, .j35 A M L B D K, .j35 A M L D E J, .j35 A M L E F K, .j35 A M L E I K, .j35 A M L G J K, .j44 A O D E J M, .j44 A O F K J M,
  .j44 A O I K D F, .j35 A O L B D F, .j35 A O L I J M, .j44 A Q L M E F, .j35 A Q B B E L, .j35 A Q B D E G, .j35 A Q B D E I, .j35 A Q B F I M,
  .j35 A Q E B D G, .j35 A Q G B D E, .j35 A Q G B E L, .j35 A Q L B D E, .j35 A Q L B D F, .j35 A Q L B D G, .j35 A Q L B D I, .j35 A Q L B D J
]
private def sp60 : List (OrigSpec) := [
  .j35 A Q L B D K, .j35 A Q L B E G, .j35 A Q L B E I, .j35 A Q L B E K, .j35 A Q L B F G, .j35 A Q L B F I, .j35 A Q L B F K, .j35 A Q L B G I,
  .j35 A Q L B G K, .j35 A Q L B G M, .j35 A Q L B I K, .j35 A Q L B I M, .j35 A Q L B J K, .j35 A Q L D E G, .j35 A Q L D E I, .j35 A Q L D E K,
  .j35 A Q L D E L, .j35 A Q L D F G, .j35 A Q L D F I, .j35 A Q L D F K, .j35 A Q L D I K, .j35 A Q L E F I, .j35 A Q L E G I, .j35 A Q L E G K,
  .j35 A Q L E I K, .j35 A Q L E I M, .j35 A Q L E J K, .j35 A Q L E K M, .j35 A Q L E L M, .j35 A Q L F G I, .j35 A Q L F I O, .j35 A Q L F J K
]
private def sp61 : List (OrigSpec) := [
  .j35 A Q L F J M, .j35 A Q L G I K, .j35 A Q L G I M, .j35 A Q L G J K, .j35 A Q L I J K, .j35 A Q L I J M, .j35 A Q L I K M, .j35 A Q M B E L,
  .j35 A Q M B G L, .j35 A Q M E I K, .j44 B G D F D E, .j35 B I D D E F, .j35 B I D D E G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F,
  .j44 B J D G D E, .j44 B J E F D G, .j44 B J E G D F, .j44 B J E I D F, .j44 B J E I D G, .j44 B J E I F G, .j44 B J F G D E, .j44 B J F I D E,
  .j44 B J F I D F, .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J E D F G, .j35 B J F D E G, .j35 B J G D E F, .j35 B J I D E F
]
private def sp62 : List (OrigSpec) := [
  .j35 B J I D E G, .j35 B J I D F G, .j35 B J I E F G, .j44 B K E F D E, .j44 B K E F D G, .j44 B K E G D F, .j44 B K E G D J, .j44 B K E I D F,
  .j44 B K E I D G, .j44 B K E I D J, .j44 B K E I F J, .j44 B K F G D E, .j44 B K F G D J, .j44 B K F I D E, .j44 B K F I D G, .j44 B K F I D J,
  .j44 B K G I D E, .j44 B K G I D F, .j44 B K G I D J, .j35 B K I D F G, .j35 B K I D F J, .j44 B L D G F I, .j44 B L E F D E, .j35 B L E D F G,
  .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D G I, .j35 B L E D G K, .j35 B L G D E I, .j35 B L G D F I, .j35 B L G D F K, .j35 B L G D J K
]
private def sp63 : List (OrigSpec) := [
  .j35 B L G F J K, .j35 B L I D E J, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G K, .j44 B M E I D K, .j44 B M E J D F, .j44 B M E K D F,
  .j44 B M E K D G, .j44 B M G K D F, .j44 B M G K E F, .j44 B M I J D E, .j44 B M I J D F, .j44 B M I K D F, .j44 B M I K D G, .j35 B M G D F K,
  .j35 B M I E J K, .j35 B M K D F G, .j35 B M L D E F, .j35 B M L D E I, .j35 B M L D E J, .j35 B M L D E K, .j35 B M L D F G, .j35 B M L D F I,
  .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D G K, .j35 B M L E F J, .j35 B M L F G I, .j35 B M L F G K, .j35 B M L F J K, .j35 B M L G J K
]
private def sp64 : List (OrigSpec) := [
  .j35 B M L I J K, .j44 B O D I J M, .j44 B O F I J M, .j44 B O I K D E, .j35 B O L D E F, .j35 B O L D E G, .j35 B O L D E I, .j35 B O L D E M,
  .j35 B O L D F G, .j35 B O L D F M, .j35 B O L F J M, .j35 B O L I J M, .j35 B O M D E J, .j35 B O M D F J, .j44 B Q E K F M, .j44 B Q G K D M,
  .j35 B Q L D E F, .j35 B Q L D E G, .j35 B Q L D E I, .j35 B Q L D E K, .j35 B Q L D E L, .j35 B Q L D E M, .j35 B Q L D E O, .j35 B Q L D F G,
  .j35 B Q L D F I, .j35 B Q L D F J, .j35 B Q L D F K, .j35 B Q L D G I, .j35 B Q L D G K, .j35 B Q L D G L, .j35 B Q L D G M, .j35 B Q L D I K
]
private def sp65 : List (OrigSpec) := [
  .j35 B Q L D I M, .j35 B Q L D I O, .j35 B Q L D J K, .j35 B Q L D K M, .j35 B Q L D K O, .j35 B Q L E F I, .j35 B Q L E F K, .j35 B Q L E G I,
  .j35 B Q L E I K, .j35 B Q L E I M, .j35 B Q L E I O, .j35 B Q L E J K, .j35 B Q L E K M, .j35 B Q L F G I, .j35 B Q L F G K, .j35 B Q L F I M,
  .j35 B Q L F I O, .j35 B Q L F J K, .j35 B Q L F J M, .j35 B Q L F K M, .j35 B Q L F L M, .j35 B Q L G I K, .j35 B Q L G I M, .j35 B Q L G I O,
  .j35 B Q L G J K, .j35 B Q L G K M, .j35 B Q L G L M, .j35 B Q L I J K, .j35 B Q L I J M, .j35 B Q L I K M, .j35 B Q L J K M, .j35 B Q L K M O
]
private def sp66 : List (OrigSpec) := [
  .j35 B Q M D E I, .j35 B Q M D E L, .j35 B Q M E I K, .j35 B Q M G I K, .j35 B Q M I J K, .j44 B R I J E M, .j44 B R L Q D E, .j44 B R L Q D L,
  .j44 B R L Q K O, .j35 B R Q D I K, .j35 B R Q E I K, .j35 B R Q G I K, .j35 B R Q G L O, .j44 B T O Q K L, .j44 D I E F F G, .j44 D I E G F G,
  .j44 D J E I F G, .j44 D J F I E G, .j44 D K E F F G, .j44 D K E F F J, .j44 D K E F G J, .j44 D K E G F J, .j44 D K E I F G, .j44 D K E I F J,
  .j44 D K E I G J, .j44 D K E I I J, .j44 D K F G G J, .j44 D K F G I J, .j44 D K F I G J, .j44 D K F I I J, .j44 D K G I F J, .j35 D K E F G J
]
private def sp67 : List (OrigSpec) := [
  .j44 D L E F F I, .j44 D L E F J K, .j44 D L E G F I, .j44 D L F G J K, .j44 D L G I J K, .j35 D L E E F G, .j35 D L E E F I, .j35 D L E F G I,
  .j35 D L E F G J, .j35 D L E F G K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L G F J K, .j35 D L I F G K,
  .j35 D L I F J K, .j35 D L I G J K, .j44 D M E I F J, .j44 D M E I F K, .j44 D M E I G K, .j44 D M E I J K, .j44 D M E K F G, .j44 D M E K F J,
  .j44 D M E K I J, .j44 D M E L F G, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L J K, .j44 D M F I G K
]
private def sp68 : List (OrigSpec) := [
  .j44 D M F I J K, .j44 D M G I F K, .j44 D M G I J K, .j44 D M G L F K, .j44 D M G L J K, .j44 D M I J F G, .j44 D M I K F G, .j44 D M I K F J,
  .j44 D M I K G J, .j44 D M I L F K, .j44 D M I L G K, .j44 D M I L J K, .j44 D M J K F G, .j35 D M E F G I, .j35 D M E F J K, .j35 D M E G I K,
  .j35 D M E G J K, .j35 D M I F J K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F G K, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K,
  .j44 D O E G F J, .j44 D O E G F M, .j44 D O E I F G, .j44 D O E I F J, .j44 D O E I F M, .j44 D O E I J M, .j44 D O E J F M, .j44 D O E K F G
]
private def sp69 : List (OrigSpec) := [
  .j44 D O E K F J, .j44 D O E K F M, .j44 D O E K G J, .j44 D O E K J M, .j44 D O E L F G, .j44 D O E L F M, .j44 D O E L G M, .j44 D O F G J M,
  .j44 D O F I G M, .j44 D O F I J M, .j44 D O F K J M, .j44 D O G I F J, .j44 D O G I F M, .j44 D O G J F M, .j44 D O G K F M, .j44 D O I J F M,
  .j44 D O I K E F, .j44 D O I K F G, .j44 D O I K F J, .j44 D O I K F M, .j44 D O I L F J, .j44 D O J K F G, .j44 D O J K F M, .j44 D O J K G M,
  .j44 D O K M F J, .j35 D O E F J M, .j35 D O E G J M, .j35 D O E I J M, .j35 D O I F J M, .j35 D O K F J M, .j35 D O L F G M, .j35 D O L F J M
]
private def sp70 : List (OrigSpec) := [
  .j35 D O L I J M, .j44 D Q E F F I, .j44 D Q E G J K, .j44 D Q E K F O, .j44 D Q E K G M, .j44 D Q E K J M, .j44 D Q E L F I, .j44 D Q E L F K,
  .j44 D Q E L G K, .j44 D Q E L G M, .j44 D Q E L I K, .j44 D Q E L I M, .j44 D Q E L I O, .j44 D Q E L J K, .j44 D Q E L J M, .j44 D Q E L K M,
  .j44 D Q E L K O, .j44 D Q I K F O, .j44 D Q I K G O, .j44 D Q I K M O, .j44 D Q L M I K, .j35 D Q E F G I, .j35 D Q E F I M, .j35 D Q E F I O,
  .j35 D Q E F J K, .j35 D Q E F L O, .j35 D Q E G L M, .j35 D Q E I K M, .j35 D Q E J K M, .j35 D Q L F G I, .j35 D Q L F G K, .j35 D Q L F I O
]
private def sp71 : List (OrigSpec) := [
  .j35 D Q L F J K, .j35 D Q L F J M, .j35 D Q L F J O, .j35 D Q L F K M, .j35 D Q L F K O, .j35 D Q L F M O, .j35 D Q L G I M, .j35 D Q L G J K,
  .j35 D Q L G J M, .j35 D Q L I J K, .j35 D Q L I J M, .j35 D Q M F G I, .j35 D Q M F G K, .j35 D Q M F J K, .j44 D R E Q F I, .j44 D R E Q G I,
  .j44 D R E Q G J, .j44 D R E Q G K, .j44 D R E Q G M, .j44 D R E Q I K, .j44 D R E Q I O, .j44 D R E Q J K, .j44 D R E Q J M, .j44 D R E Q K M,
  .j44 D R E Q K O, .j44 D R F Q J K, .j44 D R G I J M, .j44 D R G Q I K, .j44 D R I M G O, .j44 D R L Q F G, .j44 D R L Q F J, .j44 D R L Q F O
]
private def sp72 : List (OrigSpec) := [
  .j44 D R L Q G O, .j44 D R L Q I O, .j35 D R E F K O, .j35 D R L I J M, .j44 D T E I F G, .j44 D T M Q J L, .j44 E K F I F J, .j44 E K F I G J,
  .j44 E K F I I J, .j44 E K G I F J, .j35 E L G F J K, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G I K, .j35 E L I G J K, .j35 E L K F J K,
  .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G K F J,
  .j44 E M G L F K, .j44 E M G L I K, .j44 E M G L J K, .j44 E M I K F G, .j44 E M I K F J, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K
]
private def sp73 : List (OrigSpec) := [
  .j44 E M I L G K, .j44 E M I L J K, .j44 E M J L F K, .j35 E M G F I L, .j35 E M I F G I, .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K,
  .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F I G M, .j44 E O F I J M, .j44 E O F L G M, .j44 E O F L J M,
  .j44 E O G I F J, .j44 E O G I F M, .j44 E O G I J M, .j44 E O G K F M, .j44 E O G L F M, .j44 E O G L J M, .j44 E O I J F G, .j44 E O I J F M,
  .j44 E O I K F G, .j44 E O I K F J, .j44 E O I K F M, .j44 E O I K J M, .j44 E O I L F G, .j44 E O I L F M, .j44 E O I L G M, .j44 E O I L J M
]
private def sp74 : List (OrigSpec) := [
  .j44 E O I L K M, .j44 E O I M F J, .j44 E O I M G J, .j44 E O J K F M, .j44 E O K M F J, .j44 E O L M F G, .j44 E O L M F J, .j35 E O I F G M,
  .j35 E O L F G J, .j35 E O L F J M, .j35 E O L G J M, .j35 E O L I J M, .j35 E O L I K M, .j44 E Q F L G I, .j44 E Q F L G K, .j44 E Q F L I O,
  .j44 E Q F L J K, .j44 E Q F L K M, .j44 E Q F L K O, .j44 E Q F M J K, .j44 E Q F M K O, .j44 E Q G K F M, .j44 E Q G K J M, .j44 E Q G L F K,
  .j44 E Q G L F M, .j44 E Q G L I K, .j44 E Q G L I O, .j44 E Q G L J K, .j44 E Q G L J M, .j44 E Q G L K M, .j44 E Q G L K O, .j44 E Q G M I K
]
private def sp75 : List (OrigSpec) := [
  .j44 E Q G M J K, .j44 E Q I K F M, .j44 E Q I K G M, .j44 E Q I K J M, .j44 E Q I K J O, .j44 E Q I L F G, .j44 E Q I L F K, .j44 E Q I L F M,
  .j44 E Q I L G K, .j44 E Q I L G M, .j44 E Q I L G O, .j44 E Q I L J K, .j44 E Q I L J M, .j44 E Q I L K M, .j44 E Q I L K O, .j44 E Q I M F G,
  .j44 E Q I M F J, .j44 E Q I M G J, .j44 E Q I M J K, .j44 E Q J L F G, .j44 E Q L M F G, .j44 E Q L M F I, .j44 E Q L M F J, .j44 E Q L M F K,
  .j44 E Q L M G J, .j44 E Q L M G K, .j44 E Q L M G O, .j44 E Q L M I K, .j44 E Q L M I O, .j44 E Q L M J K, .j44 E Q L M J O, .j35 E Q G I K M
]
private def sp76 : List (OrigSpec) := [
  .j35 E Q I F G I, .j35 E Q I G J M, .j35 E Q K F K O, .j35 E Q K G I K, .j35 E Q L F G I, .j35 E Q L F G K, .j35 E Q L F G M, .j35 E Q L F G O,
  .j35 E Q L F I M, .j35 E Q L F I O, .j35 E Q L F J K, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L F K M, .j35 E Q L F K O, .j35 E Q L F L M,
  .j35 E Q L F L O, .j35 E Q L G I K, .j35 E Q L G I M, .j35 E Q L G I O, .j35 E Q L G J K, .j35 E Q L G J M, .j35 E Q L G K M, .j35 E Q L I J K,
  .j35 E Q L I J M, .j35 E Q L I K M, .j35 E Q L I K O, .j35 E Q L I M O, .j35 E Q L J K M, .j35 E Q L J M O, .j35 E Q L K M O, .j35 E Q L L M O
]
private def sp77 : List (OrigSpec) := [
  .j35 E Q M F G I, .j35 E Q M G I K, .j35 E Q M G I O, .j35 E Q M I J K, .j44 E R F Q G I, .j44 E R F Q G K, .j44 E R F Q G M, .j44 E R F Q J K,
  .j44 E R F Q J M, .j44 E R F Q K M, .j44 E R F Q K O, .j44 E R G Q F J, .j44 E R G Q F K, .j44 E R G Q F M, .j44 E R G Q I K, .j44 E R G Q J K,
  .j44 E R G Q J M, .j44 E R G Q J O, .j44 E R G Q K M, .j44 E R G Q K O, .j44 E R I J F G, .j44 E R I J F M, .j44 E R I J G M, .j44 E R I J M O,
  .j44 E R I K G J, .j44 E R I M G J, .j44 E R I Q F G, .j44 E R I Q F I, .j44 E R I Q F J, .j44 E R I Q F K, .j44 E R I Q F M, .j44 E R I Q G J
]
private def sp78 : List (OrigSpec) := [
  .j44 E R I Q G K, .j44 E R I Q G M, .j44 E R I Q J K, .j44 E R I Q J M, .j44 E R I Q K M, .j44 E R I Q K O, .j44 E R K Q F G, .j44 E R K Q F I,
  .j44 E R K Q G I, .j44 E R L M F G, .j44 E R L M F J, .j44 E R L M G I, .j44 E R L M G J, .j44 E R L Q F G, .j44 E R L Q F J, .j44 E R L Q F K,
  .j44 E R L Q F M, .j44 E R L Q G I, .j44 E R L Q G J, .j44 E R L Q G K, .j44 E R L Q G M, .j44 E R L Q G O, .j44 E R L Q I J, .j44 E R L Q I K,
  .j44 E R L Q I M, .j44 E R L Q I O, .j44 E R L Q J M, .j44 E R L Q J O, .j44 E R L Q K O, .j44 E R M Q I K, .j35 E R L F J M, .j35 E R L I J M
]
private def sp79 : List (OrigSpec) := [
  .j35 E R L I K O, .j35 E R Q F G J, .j35 E R Q G I K, .j35 E R Q G I O, .j44 E T I L F I, .j44 E T I L L Q, .j44 E T I L M S, .j44 E T I L O Q,
  .j44 E T I L O R, .j44 E T K L M Q, .j35 E T F G I L, .j35 E T F I L M, .j35 E T F J K L, .j35 E T F J K Q, .j35 E T F K M Q, .j35 E T G F I L,
  .j35 E T G F K L, .j35 E T G I K L, .j35 E T G I K Q, .j35 E T G I L M, .j35 E T G J K L, .j35 E T G K M Q, .j35 E T G L M Q, .j35 E T G Q R S,
  .j35 E T I F I L, .j35 E T I F K L, .j35 E T I J K L, .j35 E T J F I L, .j35 E T K I K L, .j35 E T L F G L, .j35 E T L F I L, .j35 E T L F K L
]
private def sp80 : List (OrigSpec) := [
  .j35 E T L F L M, .j35 E T L G I L, .j35 E T L I K L, .j35 E T L I K Q, .j35 E T L I L M, .j35 E T L I M Q, .j35 E T L I O R, .j35 E T L I Q S,
  .j35 E T L I R S, .j35 E T L J K L, .j35 E T L J K Q, .j35 E T L K M Q, .j35 E T L K O R, .j35 E T L Q R S, .j44 F L G I J K, .j44 F L G J J K,
  .j35 F L G I J K, .j35 F L I G I K, .j35 F L I G J K, .j35 F L I I J K, .j44 F M G I J K, .j44 F M G L J K, .j44 F M I K G J, .j44 F M I L G J,
  .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K, .j35 F M I G J K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O G I J M, .j44 F O G K J M
]
private def sp81 : List (OrigSpec) := [
  .j44 F O G L J M, .j44 F O I J G M, .j44 F O I K G I, .j44 F O I K G J, .j44 F O I K G M, .j44 F O I K J M, .j44 F O I L G J, .j44 F O I L G M,
  .j44 F O I L J M, .j44 F O I M G I, .j44 F O J K G J, .j44 F O J K G M, .j44 F O J K J M, .j44 F O K M G J, .j44 F O L M G J, .j35 F O I G J M,
  .j35 F O L G J M, .j44 F Q G K M O, .j44 F Q G L J K, .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G L K O, .j44 F Q G L M O,
  .j44 F Q I K G M, .j44 F Q I K G O, .j44 F Q I K J M, .j44 F Q I K J O, .j44 F Q I K K M, .j44 F Q I K M O, .j44 F Q I L G I, .j44 F Q I L G J
]
private def sp82 : List (OrigSpec) := [
  .j44 F Q I L G K, .j44 F Q I L G M, .j44 F Q I L J K, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L K M, .j44 F Q I L K O, .j44 F Q I L M O,
  .j44 F Q I M J K, .j44 F Q I M J O, .j44 F Q L M J O, .j44 F Q L M K O, .j35 F Q L G I K, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K,
  .j35 F Q L G J M, .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L G K O, .j35 F Q L I J K, .j35 F Q L I M O, .j35 F Q L J K M, .j35 F Q L J M O,
  .j44 F R G I J M, .j44 F R G Q J M, .j44 F R G Q K O, .j44 F R G Q M O, .j44 F R I J J O, .j44 F R I J M O, .j44 F R I K J M, .j44 F R I K M O
]
private def sp83 : List (OrigSpec) := [
  .j44 F R I M G J, .j44 F R I M J O, .j44 F R I M K O, .j44 F R I Q G I, .j44 F R I Q G J, .j44 F R I Q J M, .j44 F R I Q J O, .j44 F R I Q K O,
  .j44 F R I Q M O, .j44 F R J Q G J, .j44 F R J Q K O, .j44 F R J Q M O, .j44 F R K Q G I, .j44 F R K Q G J, .j44 F R K Q G O, .j44 F R K Q J O,
  .j44 F R L Q G O, .j44 F R L Q J O, .j44 F R L Q K O, .j44 F R M Q J O, .j35 F R K G K O, .j35 F R Q G K O, .j44 F S I L J M, .j44 F S I Q J M,
  .j44 F S I R G I, .j44 F S I R J M, .j44 F S J K J M, .j44 F S J M Q R, .j44 F S K Q J M, .j44 F S L Q J M, .j44 F T G I I L, .j44 F T I L O Q
]
private def sp84 : List (OrigSpec) := [
  .j44 F T I L O R, .j44 F T O Q J M, .j44 F T O Q K L, .j35 F T G I L M, .j35 F T G J K L, .j35 F T G J K Q, .j35 F T G K O R, .j35 F T I G K L,
  .j35 F T I I L M, .j35 F T I J K L, .j35 F T I Q R S, .j35 F T L G I L, .j35 F T L J K L, .j35 F T L J K Q, .j35 F T L Q R S, .j35 F T M I L M,
  .j44 G M I L J K, .j44 G O I K J M, .j44 G O I L J M, .j44 G O J K K M, .j35 G O L I K M, .j44 G Q I K J M, .j44 G Q I K J O, .j44 G Q I K M O,
  .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q I M J O, .j44 G Q I M K O
]
private def sp85 : List (OrigSpec) := [
  .j44 G Q J K K O, .j44 G Q L M I K, .j44 G Q L M J K, .j44 G Q L M J O, .j35 G Q L I K M, .j35 G Q L I K O, .j35 G Q L I M O, .j35 G Q L J K M,
  .j35 G Q L K M O, .j44 G R I J J M, .j44 G R I J K M, .j44 G R I J M O, .j44 G R I K J O, .j44 G R I K K O, .j44 G R I L J M, .j44 G R I M J O,
  .j44 G R I M K O, .j44 G R I Q J K, .j44 G R I Q J M, .j44 G R I Q J O, .j44 G R I Q K M, .j44 G R I Q K O, .j44 G R I Q M O, .j44 G R J K M O,
  .j44 G R K Q J O, .j44 G R L Q I K, .j44 G R L Q I M, .j44 G R L Q I O, .j44 G R L Q M O, .j35 G R L I K O, .j35 G R L I L M, .j44 G S I Q J M
]
private def sp86 : List (OrigSpec) := [
  .j44 G S K L Q R, .j44 G S K Q Q R, .j44 G S K R J M, .j44 G S M R K O, .j44 G T I L K Q, .j44 G T I L M R, .j44 G T I L O Q, .j44 G T I L O R,
  .j44 G T I L R S, .j44 G T K L M Q, .j44 G T K M R S, .j44 G T K Q O R, .j44 G T K Q R S, .j44 G T M Q O R, .j44 G T M Q R S, .j44 G T O Q J M,
  .j44 G T O Q K L, .j44 G T O Q R S, .j35 G T I J K L, .j35 G T I K O R, .j35 G T K J K L, .j35 G T L I K Q, .j35 G T L I M Q, .j35 G T L I O R,
  .j35 G T L I R S, .j35 G T L J K L, .j35 G T L J K Q, .j35 G T L K M Q, .j35 G T L K O R, .j35 G T L K Q S, .j35 G T L K R S, .j35 G T L Q R S
]
private def sp87 : List (OrigSpec) := [
  .j35 G T M K O R, .j35 G T O J K L, .j44 I M K L J K, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q L M J K, .j44 I Q L M J O, .j44 I Q L M K O,
  .j44 I Q L O J K, .j44 I Q L O K M, .j35 I Q K J M O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J L M, .j35 I Q L J M O, .j35 I Q L K M O,
  .j44 I R L M J K, .j44 I R L M J O, .j44 I R L M K O, .j44 I R L Q J K, .j44 I R L Q J L, .j44 I R L Q J M, .j44 I R L Q J O, .j44 I R L Q K M,
  .j44 I R L Q K O, .j44 I R L Q M O, .j44 I R L Q M Q, .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R M Q K O, .j44 I R O Q J O, .j44 I R O Q K M
]
private def sp88 : List (OrigSpec) := [
  .j44 I R O Q K O, .j35 I R L J K L, .j35 I R L K M O, .j35 I R Q J K L, .j35 I R Q J K Q, .j35 I R Q K M O, .j44 I S L Q J M, .j44 I S L Q K M,
  .j44 I S L Q M R, .j44 I S O Q K O, .j44 I T K Q L M, .j44 I T L M O R, .j44 I T L M R S, .j44 I T L Q K M, .j35 I T K J K L, .j35 I T L J K L,
  .j35 I T L J K Q, .j35 I T L J K S, .j35 I T L J L M, .j35 I T L J M O, .j35 I T L J M Q, .j35 I T L J M S, .j35 I T L J O R, .j35 I T L J Q S,
  .j35 I T L J R S, .j35 I T L K M Q, .j35 I T L K M R, .j35 I T L K M S, .j35 I T L K O Q, .j35 I T L K O R, .j35 I T L K O S, .j35 I T L K Q S
]
private def sp89 : List (OrigSpec) := [
  .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M O R, .j35 I T L M R S, .j35 I T L Q R S, .j35 I T M J K L, .j44 J R K Q M O, .j44 J R K Q M Q,
  .j44 J R L Q M O, .j44 J S K Q M R, .j35 J S M O Q R, .j35 J S R M Q R, .j35 J S R O Q R, .j44 J T K Q O R, .j44 J T K Q O S, .j44 J T K Q R S,
  .j44 J T L M R S, .j44 J T L O K L, .j44 J T L Q R S, .j44 J T M Q O R, .j44 J T M Q R S, .j44 J T M R R S, .j44 J T O Q K L, .j35 J T L Q R S,
  .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S M Q Q R, .j35 K S L M Q R, .j35 K S L O Q R, .j44 K T L M O R, .j44 K T L M O S, .j44 K T L M R S
]
private def sp90 : List (OrigSpec) := [
  .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T M O O R, .j44 K T M O O S, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q Q R,
  .j44 K T M Q R S, .j35 K T L M O Q, .j35 K T L M O R, .j35 K T L M O S, .j35 K T L M R S, .j35 K T L Q R S, .j35 K T M Q R S, .j35 K T Q Q R S,
  .j35 L T M Q R S, .j35 L T Q M R S, .j35 L T Q Q R S, .j35 L T R Q R S, .j35 L T S Q R S, .j44 M S O Q Q R, .j35 M S R O Q R, .j44 M T O R R S,
  .j44 M T R S O Q, .j35 M T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15)))) (.node (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18))) (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21)))))) (.node (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26)))) (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))) (.node (.node (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41))) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))))))) (.node (.node (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.node (.leaf sp48) (.leaf sp49)))) (.node (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52))) (.node (.leaf sp53) (.node (.leaf sp54) (.leaf sp55))))) (.node (.node (.node (.leaf sp56) (.node (.leaf sp57) (.leaf sp58))) (.node (.leaf sp59) (.node (.leaf sp60) (.leaf sp61)))) (.node (.node (.leaf sp62) (.node (.leaf sp63) (.leaf sp64))) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67)))))) (.node (.node (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))) (.node (.node (.leaf sp73) (.node (.leaf sp74) (.leaf sp75))) (.node (.leaf sp76) (.node (.leaf sp77) (.leaf sp78))))) (.node (.node (.node (.leaf sp79) (.node (.leaf sp80) (.leaf sp81))) (.node (.leaf sp82) (.node (.leaf sp83) (.leaf sp84)))) (.node (.node (.leaf sp85) (.node (.leaf sp86) (.leaf sp87))) (.node (.leaf sp88) (.node (.leaf sp89) (.leaf sp90)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P K L T,N E I O,N I L M,N L M Q,P D E L,P E F K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k F M S,k F T R,k I R M,k O B R,k G D A,k D T M,k I B M,k M A R,k D T O,k G I R,k E T F,k G L J,k M T G,k M T F,k F D O,k G B Q,k I E M,k K M L,k E A J]), ([N F J O,P G J K,N A B D,N J Q R,P F J K,N E I M,N I M Q,N D E G,N G L M,N L M Q,N D E F],[k A A B,k A A G,k A A O,k E R S,k D T M,k L J S,k G B R,k F E S,k M O B,k I E R,k E S M,k E A G,k L J T,k I L L,k F R Q]),
  ([P L M R,N I M Q,N L M Q,N F M O,P M R S],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k D T M,k A A M,k D T O,k G I R,k I A A,k I K R,k I O D,k I T E,k J A K,k J B L,k J D R,k F A M,k M G L,k F M S,k F T R,k G E F,k M T E,k M T G,k B M G,k F K F,k G A F,k I A I,k L K M,k E R T,k E S E,k L K G,k O I K,k O G O,k B R M,k D K M,k F T L,k G A T,k G F B,k B R L,k D K L,k K S D,k L K L,k M M T,k E S I,k E T I,k F L O,k F Q Q,k J K B,k G K M,k I B M,k K A B,k I A T,k M J M,k O E D,k B B K,k O I L,k B T R,k K Q A,k M G J,k E A J,k G F Q,k I D S,k M E B,k F D E,k E F J,k L J R]), ([P E F G,N D F G,P K R T,N L M Q,N E I M,N I M Q,P F G L,P L M T],[k A A D,k A A E,k A A G,k A A L,k A A O,k L J R,k F B D,k G G B,k D T M,k A A M,k F D E,k F D F,k L E D,k G I R,k D D S,k M M R,k I O O,k F B O,k B L B,k I O M,k D B S,k O G O]),
  ([N I L M,P D E F,N L M Q],[k A A G,k A A K,k A A L,k A A O,k A A R,k F T R,k D T M,k I A I,k G I R,k F K F,k M T G]), ([P F I L,N G K O,N I M Q,N E I M,P B D G,P E G I,P I L M,P L M T,P M S T],[k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k B F Q,k I J B,k J A D,k A A M,k B B G,k F O A,k J O Q,k J R Q,k O F J,k J A L,k E S R,k F G L,k L G Q]),
  ([N D F G,N F G J,N E G J,P B D G,N I M Q,N E I M,P M S T,N L M Q,P L M T,P K R T,P D J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K J B,k F B D,k G G B,k D T M,k A A M,k O I O,k G I R,k E R E,k O I Q,k I T I,k F L S,k M M M,k F B O,k O I R,k F K K,k M F S,k I A K,k M L G,k O G O,k F G L,k F M J,k J T D,k I B D,k G Q D,k E D T,k J E M]), ([N E F G,P E F I,P D F G,N F G K,P B D F],[k A A G,k A A L,k A A O,k A A Q,k B A D,k F J O,k D T M,k I D S,k G I R,k M M M]),
  ([P G I L,N K Q R,N G L Q,P B D F,P F K L,P L M T,N L M O,P I L M,N E I L,N F I L],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k B T D,k I J L,k B D T,k B J Q,k F K K,k D T M,k B T B,k E D L,k J O R,k G I R,k G O R,k M F F,k J S Q,k E R T,k F F D,k L I G]), ([N K Q R,P E F G,P F K L,P I L M,P L M T,N E I M,N I M Q,N E F J,P B D F,N G L Q,N L M O,N F I L,N G K O,N F G K],[k A A I,k A A K,k A A Q,k B F Q,k B L A,k F S B,k O J A,k B K T,k L J I,k F L S,k F Q T,k E S R,k I A E,k E D R,k E R T,k J E O,k L J F,k G Q D,k F F D,k J T B]),
  ([P K Q R,P I L M,P D F G,P G J K,P B D F,P M S T],[k A A B,k A A E,k A A G,k A A I,k A A O,k O F J,k A A M,k J B A,k O G O,k F Q T,k M S A,k I D T]), ([N G I L,P I L M,P F K L,P L M T,N E I M,N I M Q,N E F J,P B D F,N G L Q,N L M O,N K Q R,N F G K,P B D G,P M S T],[k A A G,k A A I,k A A L,k A A O,k A A Q,k F L S,k D T M,k G I R,k M M M,k F J O,k O I R,k O J B]),
  ([P I L M,P D F G,P L M T,P B D F,P F K L,N L M O,P D E I,N E I M,N I M Q,N E F J,N F G K,P B D G,P M S T,P G J K,P B D I],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k I L F,k O J D,k A A M,k F M T,k F O A,k J A L,k J B M,k B R T,k O J E,k I D S,k O J A,k F J J,k B B G,k M L B,k E S B,k I A G]), ([P D F G,N E I O,N L M Q,P K Q T,P L M T,P B D F,P D E I,N E I M,N I M Q,N E F J,P B D G,P M S T,P G J K,P B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k G D A,k G G B,k G G Q,k B F R,k D T M,k A A M,k I E B,k I B J,k F Q F,k G I R,k D R E,k O J F,k F M R,k G E E,k M T G,k I B M,k J S M,k I D S,k O B R,k F Q Q,k O G O,k F M Q,k I J K,k M M T,k E D L,k G O R]),
  ([N E I M,P G J O,N I M Q,P M S T,N L M Q,P O Q T,P L M T,P F J K,P K R T,P D J K,P K Q T,P B D F,P B D I,N A B D,N D E J,N I M O,P F J O,N E M O],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k E T Q,k B G E,k L G A,k L F T,k D A J,k D T M,k A M E,k G I R,k E A Q,k O J G,k F B D,k O I S,k B K E,k M D A,k M E B,k I T O,k M T G,k I T I,k O I R,k F L S]), ([P F I L,N F L Q,P E G K,N K Q R,P L M T,P I L M,P B D G],[k A A R,k B M Q,k I J B,k I O Q,k B M O,k J R Q,k E F O,k F G L,k G R S,k L G Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N G I L,P G J K,P G K L,P L M T,P B D F,P M S T,N A B D,P E I M,P B D I,N L M O],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k G E E,k F F O,k F Q T,k D T M,k A A M,k G E I,k B F O,k D I A,k I F T,k G I R,k J A L,k D G T,k K J T,k M M M,k I B O,k E A Q,k A L S,k E T M,k E S R,k I I G,k I S I,k J O O,k O F J,k F B O,k O J J,k F D T,k M D A,k M F S,k E E M,k F G L,k J E L,k J S L,k G O D]), ([N F I L,P G I L,P F K L,P L M T,N L M O,P B D F,P M S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k B J Q,k F T Q,k F K K,k D T M,k A A M,k F T T,k F S E,k I J L,k I Q R,k J B A,k G I R,k J B M,k E D L,k J O R,k E G B,k O F J,k M G F,k G O R,k G S B,k E R T,k J S Q,k L I G,k F F D]),
  ([P I L M,P F I L,P L M T,P G I L],[k A A D,k A A K,k A A R,k I O Q,k M L B,k I T I,k E R L,k F J J,k I A G]), ([P G I K,P B G L,P L M T,P I K Q,N L M Q,P K Q T],[k A A D,k M M T,k I J K,k G O R,k E D L]),
  ([N J O Q,P B D I,P L M T,N L M Q,P B D F,N B M Q,P M S T,N A B D,P K Q T,N I M Q,P O Q T,P F J K,P K R T,N I M O,N E M O,N B M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k I E R,k G D A,k G G B,k D T M,k A A M,k F E Q,k D T O,k E R A,k F J A,k F O Q,k G F R,k G I R,k D T R,k D R F,k A T F,k K B M,k D A J,k O J I,k O J K,k O J L,k O J M,k M T G,k O I Q,k B M J,k F D O,k M E B,k G A F,k I E M,k J S I,k J S O,k A Q K,k E R E,k D J B,k O B R,k O E D,k E A Q,k D J E,k O G O,k F T L,k O J O,k F F L,k F Q Q,k I F J,k I D S,k I G L,k B T R,k E E M,k F D E,k L K D,k G O D,k E B J,k J E L,k L F J,k I I F]), ([N I L M,P F I L,N L M Q,N D F J,P B D F,P L M T,P J O Q,N L M R],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k G E F,k O I Q,k M T F,k M T E,k M T S,k F E G,k A A M,k B L I,k B S L,k F Q K,k B L S,k F D J,k B S K,k I D S,k B L R,k I E M,k J S I,k F B K,k E R S,k O B R,k I G Q,k O G O,k D K L,k G F B,k F E S,k I O K,k L K F,k E B I,k G O D]),
  ([P F I L,P J O Q,N A B D,P L M T,P M S T,N L M Q,N D F J,P B D F,N L M R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O J R,k G J K,k A A M,k B L I,k I J B,k I O Q,k J A D,k M L R,k O J M,k J A M,k J Q G,k E R K,k O F J,k F L S,k M M K,k E T T,k I A S,k J O Q,k L I B,k E S M,k G F B,k L B G]), ([P D E F,N J K Q,N F I L,P G K L,N G K O,N G J O,P F G I],[k A A B,k A A G,k A A I,k A A K,k A A O,k F K K,k I A E,k A A M,k I A K,k F J L,k F J O,k M D A,k M L G,k G F B,k O G O]),
  ([N D F J,N A B D,P B D F,P M S T,P L M T,N L M Q,N L M R,N B M Q,P K Q T,N I M Q,P O Q T,P K R T,N I M O,N E M O,N B M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k G D A,k G G B,k F E G,k D T M,k E R B,k A A M,k B L I,k G I R,k D R I,k A R E,k E A T,k O J Q,k O J S,k F T Q,k M G A,k M G D,k O J L,k F Q T,k M M K,k M M M,k O J T,k E R S,k I O T,k L B M,k O G O,k B F Q,k G F B,k O J K]), ([N K Q R,P I L M,P L M T,N D E F,P B D F,P F K L,P G K L,P E F K,P D F J,N G I L,P K Q T],[k A A A,k A A B,k A A L,k A A Q,k I E R,k G A O,k G A T,k M M M,k I K F,k I R Q,k M M I,k J Q B,k F R I,k I I G,k J Q T,k L J F,k L J L,k F B O,k F F D,k E T T,k L B L,k J T B,k E D Q,k G Q D,k J F I]),
  ([N F I L,N D E F,P D F J,N L M O,P M S T,P L M T,P B D F,P F K L,P G K L,P E F K,P K Q T],[k A A A,k A A B,k A A E,k A A G,k F T Q,k O J L,k D D T,k O K B,k O F J,k I K L,k J D E,k J T A,k G B E]), ([P F I L,N F J K,N L M Q,P B D F,P D F I,P L M T],[k A A A,k A A B,k A A G,k A A O,k I E L,k I E M,k A A M,k M T E,k O B R,k G A T,k O G O]),
  ([N D E F,P D F J,N L M O,P M S T,P L M T,P B D F,P F K L,P G K L,N F I L,P K Q T,N F K O],[k O K D,k E R T]), ([P D F J,P B D F,P M S T,P L M T,P K Q T,N L M Q,N B M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k K B O,k I E R,k G D A,k G G B,k D T M,k B L I,k B Q B,k F K Q,k G A O,k E R A,k G B R,k A R F,k D R F,k O K E,k O J L,k O K F,k F Q T,k M M K,k M M M,k J Q R,k O J T,k I K F]),
  ([N F I L,N D F K,P L M T,P F J K,P A B D,P B D F,N L M O],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k F T Q,k F D T,k F K K,k D T M,k A A M,k G L T,k J E Q,k G J T,k G I R,k M L J,k G S F,k M G F,k O G O,k E R T,k F F D,k L J F]), ([P B D F,N L M Q,P L M T,P M S T,N L M R,N B M Q,P K Q T,N I M Q,P O Q T,P K R T,N I M O,N E M O,N B M O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k O K G,k G D A,k D T M,k E R B,k B L I,k F E G,k O K A,k G I R,k D R I,k G M B,k O K I,k G L S,k F D O,k M T G,k G S S,k I O Q,k J E T,k E R K,k E T M,k G K D,k L T L])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P I K Q,P D F G,N I K O,P G I L,P K Q T,P A B D,P L M T,P E I K,N L M Q],[k A A D,k A A K,k M A A,k M B B,k G K K,k G L J,k E S J,k K J G,k I Q Q,k F Q Q]), ([N D F J,N I L M,P L M T,N L M Q,N B D F,P K Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k F M S,k G E F,k O I Q,k E A J,k E J Q,k G D A,k G G Q,k D T M,k A A M,k E R L,k G K M,k D T O,k G I R,k M T G,k B M J,k E T I,k B L R,k B B B,k M T F,k G F Q,k M E B,k E J D,k O K K,k F T L,k O G O,k L T S,k O B R,k G K K,k I L K,k E S J,k F Q Q,k I Q M]),
  ([P K Q R,N D E I,N L M Q,N I L M,P D F J,N D E K],[k A A A,k A A B,k A A G,k A A L,k A A O,k D T M,k A A M,k D T O,k G I R,k I S T,k O G O,k B I K,k I R M,k K M S,k E T F,k G B Q,k M T F]), ([P A B D,P D F J,P L M T,N L M Q,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k F M S,k M T E,k F O S,k D T M,k G K M,k G L B,k G I R,k O K M,k M T G,k F T L,k G A T,k E T I,k K J K,k L K L,k G L E]),
  ([N K Q R,N I L M,N L M Q,P L M T,P K Q T,P D F J,P B D L,P D F G,N J K R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k G E F,k D K L,k M T E,k D T M,k F T L,k F O J,k G A T,k G F B,k D T O,k G I D,k G I R,k I B R,k K J K,k K J Q,k I L L,k D R E,k M T G,k A L I,k I D E,k A I B,k F R Q,k L G F,k O J O,k L K I,k G B Q,k B T A,k F L O,k M T F,k I A T,k B S K,k E S M]), ([P F I L,N L M Q,P L M T,P K Q T,N B D F,N L M R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k F O S,k D T M,k G I E,k A A M,k E J J,k G I R,k D R G,k I L R,k F M R,k M T G,k M T S,k O K L,k E I B,k O K O,k E A G,k J I F,k O K Q,k O G O,k I D A,k O B R,k O K M,k I B M]),
  ([P K Q R,P D F J,P G K L,N L M O,N B D F,P F K L,P E F K,P E K L,P I L M,P M S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k D D T,k O F J,k D T M,k A A M,k I K L,k I M S,k I S I,k J B A,k J D E,k D T O,k J D Q,k O G O,k K Q D,k B F F,k E T M,k B S O,k F L S,k F O L,k G F F,k D J M,k M A J,k G B Q,k J S T,k D J L,k G K R,k L J D,k M M F,k E T T,k E A G,k I I K,k I L M,k E B Q,k F R I,k I R B,k M S A,k E M D,k G M Q]), ([P D E I,P D F G,P L M T,N I M Q,P K Q T,N K Q R,P I L M,P G K L,P D F J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k I L F,k A F S,k D T M,k I F T,k G I R,k K J R,k K J S,k F S B,k G A T,k L J I,k I K F,k L J L,k E T T,k J Q K,k I J L,k M M I,k M M M,k F M E,k E S R,k J Q S]),
  ([N A B D,N K Q R,P L M T,P K Q T,N G L Q,P I L M,P G K L,P D F J,N I M O,N I M Q,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A B F,k E A G,k E A I,k D D T,k D T M,k O K T,k I L R,k G I R,k E T M,k E T O,k M G F,k B F E,k I I G,k B F O,k E D J,k I D E,k A O L,k K J J,k K J K,k E T T,k A J O,k G A T,k I R Q,k L I L,k J Q E,k A M G,k F R I,k E S J,k M M I,k I Q R]), ([P E I L,P A B D,N E L Q,P K Q T,N K Q R,P D F J,P I L M,P L M T],[k A A A,k A A B,k A A K,k A A L,k G S F,k M B D,k G L J,k K J K,k G A T,k I R Q,k K R O,k J F Q,k E K T]),
  ([P D F J,P I L M,P K Q T,P L M T,N E L Q,P E K L,N G L Q,P G K L,N I M O,N I M Q,N B D F,N L M O,P F K L,P E F K,P M S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k O K S,k O L A,k A A T,k O L B,k A A S,k E G J,k A D G,k G R K,k K J S,k G A T,k G T R,k L J L,k J G G,k E T T]), ([N E I L,N K Q R,P I L M,P L M T,P A B D,P E F G,P G K L],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k L B L,k E T M,k D T M,k F S B,k J F A,k G I R,k L J I,k G T G,k F L S,k M M M,k G K E,k E S R]),
  ([N K Q R,P A B D,N E L Q,P I L M,P L M T,P D F G,P G K L,P E F G],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k O L E,k D T M,k G S F,k M A B,k M B D,k G I R,k G K K,k G L J,k E S J,k K J J,k I Q R,k F S B,k F F O,k M M M,k K R I,k J E R,k E K K]), ([P M Q R,P M R S,P L M T,P K Q T,P O Q T,P K R T,P M S T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D S Q,k D T M,k A A M,k D S K,k D T O,k G I D,k G I R,k I K T,k I T G,k J A M,k J D S,k J E B,k A K O,k B J E,k B S B,k D I M,k D R E,k F O S,k G D A,k G G B,k O I M,k O K J,k A F G,k O K R,k F T Q,k F T T,k M G F,k I T F,k J B M,k E L O,k O L D,k E A J,k E J Q,k M G D,k G F Q,k M E F,k E J D,k E L G,k O L F,k O F J,k O G O,k I S I,k M A J,k E T M,k G K R]),
  ([P A B D,P D E I,P K L T],[k A A A,k A A B,k A A K,k A A L,k G T Q,k G K R,k J G G,k M A K,k E T T]), ([N D F J,N E I L,N M Q R,N D K M,N F M O,P K L T,P E F I],[k A A B,k A A I,k A A K,k A A L,k A A Q,k E T M,k D J J,k F E G,k O L I,k F E J,k M L J,k E A J,k B O L,k I A K,k I F A,k E S E,k A S B,k L J G,k F F F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P B D F,N E J M,N J L M,N I K Q,P J M Q,P M O Q,P K L T,P O Q T,N I K M,P D F M,P D F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k D S M,k J T F,k J T O,k I E R,k I K E,k I R M,k J Q L,k A A M,k F T B,k D S L,k I I K,k F K Q,k J T M,k J D T,k G Q A,k I J I,k I F E,k B E T,k E T T,k J Q R,k J D G,k M M E,k E I K,k J F I,k F R M,k E D Q,k J F K,k L D L,k A E J]), ([N G I K,N E G M,N J K M,P K L T,N I K Q,P M O Q],[k A A A,k A A B,k A A K,k F L Q,k M M G,k I K E,k E T A,k I B A,k J Q S,k M S A,k F M D]),
  ([N E I L,P K R S,P M O R,P K L T,N J K M,N I K Q,P M O Q,N M Q R,N I K M,N J L M,P O Q T,N D K M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A R,k I K E,k O B Q,k E M R,k E T M,k F K E,k F T B,k M F O,k A F Q,k I B K,k O L I,k O L J,k I F Q,k I M A,k K L G,k F K O,k G B K,k J Q R,k L J B,k E S E,k L I T,k E I K,k F F F,k O L K,k E A G,k K L F,k A E J,k F S K,k L J A,k O L L,k G S L,k I J I,k F Q J,k J Q K,k J D G,k F A B]), ([P D F J,N A B D,N I K Q,N J M O,N D E K,N D E I,P E J M,N G K Q,P K L T,N M Q R,N I K M],[k A A A,k A A B,k A A D,k A A E,k A A R,k E T J,k G G R,k I M A,k I R M,k F A G,k F T B,k M F M,k I I D,k B O Q,k E B M,k J Q B,k G B K,k G O A,k E A G,k L I F,k K G S,k A J B,k F R M,k E M A,k M M E,k I Q M]),
  ([N A B D,N I K Q,N G K M,P K L T,N D E K,N G L M,P E F M,N G K Q,N M Q R,N B E K,N E K M,N J M O,N D E I,P E J M,N I K M],[k A A B,k A A D,k A A E,k A A G,k A A O,k A A R,k E T J,k O L O,k D T M,k A A M,k E I A,k F T B,k F T L,k E A J,k F E K,k G J G,k G S D,k I S T,k J T G,k M F K,k M F O,k A D M,k F F F,k G F K,k K B Q,k L I E,k D A B,k D A O,k M D F,k E D K,k A J B,k M S A,k B T T,k E F J,k E M A,k I O M,k I Q M,k E O J,k F Q O,k G O I]), ([P K Q R,N M Q R,P O Q T,N J L M,P M R S,N K L R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k D O Q,k D Q R,k D S Q,k D T M,k A A M,k F T B,k D M M,k J D A,k D Q Q,k D S R,k D S K,k I M T,k I S S,k I S T,k J B I,k J B J,k J D O,k J D Q,k O G M,k J B L,k F D M,k M F O,k D J M,k I R M,k O B R,k O L M,k D J L,k B F D,k B F G,k I B M,k I B S,k I D A,k A L B,k E T E,k E T G,k E S E,k J D G,k G S D,k I I D,k L T T,k F A B,k E B M,k G O A,k O L Q,k G K K,k J E Q,k J F Q,k E S J,k E L B,k I Q M,k K R E,k F F K,k M M G,k G F K,k J E R,k M D F,k E K L,k E J D,k K R D,k K K F,k F S K]),
  ([N I K M,P G K Q,P A B D,P K L T,P M O R,P M O Q,P O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k O L I,k A A M,k M T L,k F T B,k F T D,k E T G,k J B G,k O F I,k G S D,k L T T,k M B A,k I T F,k G K K,k G L J,k E S J,k K R I,k I Q M,k E K J,k F F K,k J E R]), ([P E I K,P D F G,P I L T,P G J K,N G I K,N M Q R,P O Q T,P I K M,P M Q T],[k A A E,k A A L,k A A O,k A A Q,k D T I,k I R T,k G J K,k G I T,k D T S,k G I K,k D G R,k I S D,k M L S,k F Q Q,k I L K]),
  ([P J K M,N E G J,P A B D,P E G I,P I L T,N D E L,N E L M,N I L M,P G J K],[k A A L,k K K Q,k M L S,k E K T,k G R T,k J F O]), ([P D F G,P K L T,P M Q T,N M Q R,P M R S,P O Q T,P A B D,N K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O L I,k G T Q,k I R M,k O B R,k G J K,k A A T,k D J J,k D S Q,k D T M,k G I T,k A A M,k F T B,k E T M,k J G G,k K G S,k D G R,k D S R,k D S K,k B G D,k G M T,k E T T,k F R I,k F R L,k B G B,k M A D,k I R B,k B T T,k G L J,k G K K,k I L O,k E S J,k F S B,k I Q M,k O L S,k J D L,k O L T,k E M M,k O A A,k O A I,k I T E,k I T F,k O M A,k F I J,k G I K,k A T B,k K R R,k A T A,k E L E,k G M K]),
  ([P G J K,N D F G,P K L T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k D A A,k I T K,k O B R,k F B D,k D T M,k B T T,k E R E,k G I R,k I O G,k I O M,k M M M,k F B O]), ([P K L T,P A B D,P O Q T,P M Q T,N M Q R,P M R S,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O L I,k O M B,k G T Q,k I R M,k O B R,k G J K,k A A T,k D S Q,k D T M,k A A M,k F T B,k E T M,k J G G,k E T F,k D G R,k D S K,k G I R,k B G D,k G M T,k E T T,k B G B,k G S G,k L T M,k G L J,k G K D,k O M D,k B E I,k D A J,k F G A,k G F B,k I R F,k G F S,k J G B,k M T T,k O A F,k E K K,k I T E,k I T F,k K K O,k K R O,k G G E,k E K T,k I S O,k J F Q,k F I J,k G S D,k J D L,k E M L]),
  ([N G J K,P A B D,P M R S,P K Q T,N M Q R,P M Q T,N K M O,N K Q R],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k G E M,k G F B,k G J K,k D A J,k F G A,k F M E,k A A M,k J B T,k G T R,k I R Q,k D G R,k D A I,k G F S,k G K F,k G G E,k J G G,k J G J,k E S R,k E T T,k E K K,k L D S,k M B K,k G K M,k G L J,k E T F,k K K O,k M T T,k I T E]), ([P F G I,P J K M,P M Q T,P G J K,P L M Q,P E I L,P A B D,P I L T],[k A A A,k A A D,k A A K,k A A R,k I S G,k B L I,k M L S,k G S O,k I O G,k J E J,k E S J,k L T K,k G K D,k E R E,k E R K,k M D M,k B B F,k I Q I]),
  ([P E G I,P J K M,P A B D,P I L T,N D E L,N I L M,P G J K,P M R S,N F G I,P I K Q,P K Q T],[k A A L,k A A O,k I Q Q,k G I T,k A A M,k F Q Q,k O A A,k I T E,k L E K,k O M A]), ([P J K M,P I L T,P O Q T,P A B D,P G J K,P M R S,P I K Q,P K Q T,P M Q T,P L M Q,P E I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B G D,k I S G,k O M G,k D D T,k A A T,k D S Q,k D T M,k B L I,k B G B,k M L S,k F J J,k B F E,k D S K,k G L J,k B T L,k G J S,k G K T,k O M I,k B T J,k E R K,k E T T,k E M A,k E S J,k G M R,k G K K,k L D K,k L T R,k J B K,k F T Q])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F G I,P B D K,P A B D,P K M Q,P M Q T,P E G I,P I L T,N K M O,N I L M],[k A A R,k F Q S,k B J J,k G R T,k F S A,k J I B,k I R E]), ([P G I L,P K M Q,N K M O,P M Q T,P D K L,P A B D,P B D K,P E G I,P I L T],[k A A R,k G R T,k F T D,k J I B,k I K I,k I R E,k A I E,k F G J,k G M I,k A S R,k A S I]),
  ([P F G J,P B D K,P A B D,P K M Q,P M Q T,P E F I,P I L T,P G J O,N K M O,P G J K],[k A A B,k M E O,k M D A,k I Q D,k G R O,k J I A]), ([P I L T,P E I L,P M Q T,P A B D,P G J K,N M Q R,P O Q T,P M R S,P I K Q,P K Q T,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k B G D,k D G I,k D A A,k G J K,k A A T,k G K M,k G I T,k A A M,k B L I,k F T D,k B G B,k B F M,k B T T,k O M J,k G M T,k G L J,k G L D,k F I J,k G A J,k G I K,k K J M,k F A I,k A T B,k B O M,k I R T,k L T Q,k M A E,k A T A,k B O L,k E M M,k G K D,k G K K,k O A I,k E R K,k E S J,k I T F,k A I L,k A I S,k K R R,k E L E,k O M L,k M M L,k E M E,k F G J,k F S A,k G M F,k K I F,k E K G,k O M M,k E J D,k E L G,k G M B,k B A K,k F F A,k I Q D]),
  ([N D E I,P A B D,P K Q T,P M Q T,N M Q R,N K Q R,P O Q T,P M R S],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k D T I,k O M E,k G J K,k E T M,k D S Q,k D T M,k A A M,k F T L,k D T S,k D G R,k D S R,k G I R,k O G M,k O G K,k F T F,k O M F,k O M O,k O B S,k O D J,k O D M,k G A T,k G I K,k E T I,k F D O,k F K F,k M D J,k M L S,k M A A,k M B B,k B B F,k G L S,k G K K,k G L J,k I Q I,k E S J,k M D M,k I Q Q,k E J D,k F Q Q,k K J G]), ([P A B D,N M Q R,P M Q T,P O Q T,P K Q T,N K Q R,P M R S],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k D T I,k O M E,k O M Q,k G J K,k D S Q,k D T M,k D T S,k G K M,k D G R,k D S R,k D S K,k F M R,k O G K,k G T T,k O M F,k J J I,k F A R,k L T J,k G L B,k F A I,k L J O,k G I K,k J J O,k L D T,k J G E,k E T T]),
  ([N E I L,P G J K,P I L T,P J K M,P G I L,P E K M,P M O Q,P O Q T,N I L M],[k A A D,k A A K,k A A L,k F M R,k L D T,k I K O,k B G Q,k E T T,k K A E,k K A R,k B G O,k J Q K,k E E G,k G O M,k J F F]), ([N E G I,N D E I,P L M Q,P M Q T,P M R S,P O Q T,P I O Q,P J K M,N A B D,P G L T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A L T,k J D A,k B D O,k E S J,k F L K,k D S Q,k D T M,k G I T,k A A M,k D G R,k A S G,k B D M,k I B I,k D S K,k G I R,k J E B,k A S F,k A M Q,k D Q K,k D O Q,k E A T,k E T T,k D Q J,k F T L,k L D K,k I F S,k I J T,k J B K,k J B L,k F T Q,k M T T,k O A A,k G B S,k F D O,k K Q A,k J S O,k E A J]),
  ([N I K O,P F I L,P I L T,P G J K,N G I K,N M Q R,P O Q T,P I K M,P M Q T,N A B D,N D E I],[k A A R,k E T I,k F D O,k O L T,k I E M,k E A G]), ([N L M O,P E G I,P I L T,N A B D,P G I L,P M Q T,N D E I,P G J K,N M Q R,P O Q T,N G I K,P I K M],[k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k G J K,k D G L,k D T M,k G I T,k D G R,k G I R,k F T Q,k O O A,k I S B,k O A O,k K I I,k I Q S,k E A Q,k F F Q,k I F I]),
  ([P G J K,P G I L,P D K M,P O Q T,P J K M,P M Q T,N M Q R,P I L T,N A B D,P I K M,P I K Q,P K Q T,P M R S,P E K M],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k B T L,k G J K,k D S Q,k D T M,k G I T,k B T J,k D G R,k D S K,k G I R,k O M S,k D G B,k I B M,k O M T,k I G S,k I Q Q,k O O B,k I O B,k I T A,k K M F,k L E K,k E A Q,k E B L,k I F I,k G M T,k F F L,k O A O,k I Q S,k F F Q,k K L A,k I S K,k A T F,k J T E,k A T E,k E B D]), ([P G I L,P I L T,P M R S,P M Q T,N M Q R,P G K M,P K Q T,N K Q R,P D K M,P O Q T,P J K M,P I K M,P E K M],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k O M R,k B S F,k G J K,k A A M,k B L I,k F T L,k D G R,k O O D,k D A J,k F G A,k F M E,k F R I,k G F B,k D A I,k G F S,k A S G,k B E K,k I B B,k B J F,k B K J,k I R Q,k G R I,k B D T,k E S R,k I L K,k M L L,k B J Q,k E F D,k I B M,k E A G,k E E B,k E T F,k I E M,k M T T,k O A M,k K K R,k J A K,k I O R,k L D A,k E R K,k G Q L]),
  ([P I L T,P G K M,P J K M,N M Q R,P O Q T,P M R S,P M Q T,P K Q T,N K Q R,P D K M,P I K M,P E K M],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O M R,k O O E,k G J K,k D T M,k A A M,k B L I,k G E I,k D G R,k G I R,k D R K,k B T E,k M L S,k M M M,k I K R,k I O D,k I T E,k J A K,k G E J,k F G A,k F M E,k F R I,k G F B,k K A S,k K M G,k L E L,k J Q S,k E S R,k L D A,k L D S,k I B M,k E E B,k K G S,k E A G,k F B O,k M D I,k B O G,k I E M,k B O E,k A R D,k G Q L,k F E G,k E R K,k I Q A,k G R O,k I O R,k J F M,k K K R,k E F D]), ([N D F G,N I M R,P E F G,N E L M,N F G K],[k A A D,k A A L,k A A O,k F B O,k F B D,k G I T,k L E E,k M O S]),
  ([N K M Q,P M Q T,P K Q T,N K Q R,P M R S,P O Q T,N M Q R],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k D R A,k F J D,k F Q A,k G G E,k G G R,k G I K,k O M R,k G J K,k G I T,k A A M,k F T L,k D T S,k O O F,k D G R,k O B S,k O D O,k O E B,k E I T,k G A T,k G F B,k E I B,k F D O,k F K F,k J I G,k J J G,k M D J,k M L S,k I G F,k A E M,k I A I,k K M E,k G T B,k E A J,k M D M,k J S I,k J S O,k E R E,k I I O,k I J T,k L E G,k M D E,k O O G,k I D S,k I E G,k F Q Q,k M S E]), ([N I L T,P M O Q,P O Q T,P K M Q,P M Q T],[k A A A,k A A B,k A A R,k O D J,k O B R,k F T D,k O G J])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P G I K,P G L T,N D K M,P K L T,P I L T,N K Q R,N I K M,N M Q R,P M O R,P K R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k F J D,k D S I,k A A M,k M T L,k B J K,k F K E,k F T B,k F T D,k M T M,k J A T,k F R S,k I J I,k I Q M,k O F I,k M I R,k E D L,k J O R,k J Q K,k E S J,k J B M,k G O O,k E S E,k E T S,k I B I,k M O I,k M A D,k L I I,k L I L,k G K K,k F F F,k G A T,k J T J,k I M A,k E A J]), ([P G J K,P K L T,N K Q R,N A B D,P D F G,P I L T,N I K M,N D K M,N M Q R,P M O R,P K R S,N G K M],[k A A B,k A A Q,k I M J,k M S A,k M S J,k E A Q,k O O K,k F F K,k F Q O,k I F I,k I D T,k M M I,k E A J,k G A T,k I M A]),
  ([N I K M,P D F G,P I L T,N K Q R,N A B D,N M Q R,P K Q T,P M R S,P O Q T],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k G G R,k D S Q,k A A M,k F T B,k F T F,k F T G,k M T M,k D S R,k I M T,k J B I,k O G M,k D Q D,k I K E,k I M M,k I R M,k J D D,k O O L,k E A T,k F M D,k F R G,k M Q G,k I F Q,k J Q S,k K G S,k K L F,k E T A,k I B M,k F S K,k L J J]), ([P K L T,N G I K,P K M Q,N K M O,P D F G,N A B D,P F J K,P G J K],[k A A B,k A A G,k A A L,k A A O,k A A Q,k B O M,k I M A,k M S A,k M S J,k G I T,k A A M,k B O L,k E A J,k I D T,k I E G,k I F A,k F Q Q,k F F A,k O A I,k M F E,k J B M]),
  ([P B D F,N K M O,P K M Q,N G I K,P I L T,P D F G,P M Q T,N B I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k J S B,k J B T,k G I T,k A A M,k F S A,k G A J,k I J S,k I R E,k M M L,k M S L,k B O M,k I D S,k I E G,k B O L,k F Q Q,k O A I,k J B M,k M F E,k F F A,k F L A,k J R E,k J R T,k I A O,k I G S,k G O M,k E S J,k L B J,k I B I,k E D R,k L I O,k J G R,k F A I]), ([P D F G,P M Q T,P O Q T,N K Q R,N M Q R,P K Q T,P M R S],[k A A A,k A A B,k A A G,k A A K,k A A O,k O M R,k O O I,k D S Q,k D T M,k J B T,k D S K,k O O J,k O O M,k I K I,k I R T,k J A O,k J D L,k F O F,k G A J,k O O Q,k I B R,k E A J,k A L I,k K I G,k L B M,k I B M]),
  ([P G K M,P D E K,P F G I,P I L T,P K M Q,P M Q T],[k A A K,k A A Q,k I T M,k M M L,k J R L,k I I T]), ([N F K M,N E F G,P F K L,P G J O,N K M O],[k A A K,k F L A,k M E O,k I A O,k E R E]),
  ([N E I L,N K M O,P K M Q,P M Q T,P F K L,P I L T,P F G I],[k A A A,k A A B,k A A K,k A A Q,k A A R,k J B T,k L J O,k G E M,k F A I,k D A A,k L B Q,k J R O,k O O S,k B T T,k F M I,k F S A,k I B D,k L B L,k E D T,k E S M,k O O T,k I J F,k M G E,k J G Q,k G O K]), ([P F K M,P E F I,P I L T,P D G K,P B D G,P K M Q,P M Q T],[k A A Q,k I Q D,k M G E,k J R D,k I G O]),
  ([N G K M,N B E K,N D F G,N K M O,P I L T,P B D G,P K M Q,P M Q T,P E I L],[k A A A,k A A B,k A A R,k E Q G,k F G J,k J B T,k F T D,k A J A,k G E M,k I R T,k I F K,k J R I,k G M T,k E B L,k J G O,k L B G,k E F B,k O Q B,k F F A,k M E O,k J G M,k E E M]), ([N K M O,N D I K,P K M Q,P M Q T,N D F G,N A B D,P I L T,P F K L],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k F I B,k J B T,k F B D,k G I T,k A A M,k I R T,k G A J,k G E M,k O Q A,k B F B,k I B M,k A M S,k E E B,k E T I,k K I I,k F A I,k O A I,k E A Q,k I I M,k J A L,k O Q D,k L G T,k I T M,k M M L,k B K E,k I O G,k M L L,k E R E,k G Q L]),
  ([P F J K,N K Q R,N D F G,P M O Q,P O Q T,P K M Q,P M Q T,N A B D,P K Q T],[k A A B,k A A K,k A A Q,k A A R,k O O J,k E A G,k B O M,k B L G,k F T L,k I E R,k B O L,k A R E,k E A T,k I F S,k O Q E,k J D L,k O G J,k F D M,k F K E,k M L J,k I E M,k I A K,k M G A,k O M D,k G F B]), ([P M R S,P M S T,P O Q T,N K L R,P L M T,P K R T,P K Q T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k O L G,k D D T,k D S Q,k D T M,k A A M,k B L I,k F T B,k G J K,k D S R,k D T A,k D S K,k M T O,k D S L,k O L R,k O M R,k O O I,k O O R,k J B T,k O O J,k E A G,k O Q F,k F E F,k F K O,k G A J,k G A L,k G A T,k A Q J,k A R F,k J D L,k O G J,k D Q D,k I K F,k I R Q,k I M K,k I E M,k J D D,k J Q R,k J Q B,k M G G,k M Q G,k I I D,k E S E,k F D A,k E T G,k L D L,k I B M,k E D Q,k L J G,k L J L,k F F F,k E T S,k J T O,k J F I,k G Q A]),
  ([N E F G,N E J M,P O Q T,P B D F,N I K M,N M Q R,N E I L,N D E F,N F I L,P K M O,N F J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A R,k E D Q,k E R G,k M T D,k D T M,k F T B,k M E G,k G G M,k M G G,k O G J,k E S E,k I K E,k L J G,k F F F,k J T F,k J T O,k I I K,k G Q A,k E T S,k J F I]), ([N E I L,N D E F,N D F G,P F G K,P O Q T,P B D F,N I K M,N M Q R,N K L S,N F I L,P K M O,N F J K,P J M Q],[k A A G,k A A Q,k L J M,k O Q I,k L B L,k L J E,k M Q S,k F D E])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P K L T,P E I K,P D F J,P B D F],[k A A A,k A A B,k A A E,k A A R,k I R M,k F T B,k J Q B,k I I D]), ([P E I K,P D F J,N D F G,P K Q T,N G J K,P K M O,P O Q T,P B D F],[k A A A,k A A B,k A A G,k A A O,k A A R,k O Q K,k I E R,k A A M,k O G O,k F T L,k G A T,k I I F,k I R Q,k J Q B]),
  ([N K L T,P D F J,P K Q T,P B E I,P I L T,P M Q T,P E F J,N D F G,N F I L,N G J K,P K M O,P O Q T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k O G J,k M M B,k D T M,k A A M,k F B M,k G D O,k G G M,k O G O,k M E G,k G F B,k E E O,k F D B,k I K F,k M R J,k J Q R,k E R G,k I G M,k L B L,k G M T,k E B K,k J F D,k L G B,k I I L]), ([P E F G,N F I L,N D F G,P D F J,P K Q T,P K M O,P O Q T,N E I K,N G J K,P B E I,P I L T,N K L S,P K L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D D T,k D J M,k B O A,k M T D,k G E S,k M M B,k D T M,k F T T,k D J L,k O F M,k F B M,k G A G,k J D F,k I O M,k I I J,k M Q S,k F D E,k L J E,k L K B,k G M T,k I B M,k I B S,k E T G,k E T S,k J D L,k I I K,k G G L,k J F D,k L G G,k E E O]),
  ([N F J K,P B D F,N D F G,P O Q T,P I L T,N M Q R,N K L S,P K Q T,N G J K,P M Q T,N J K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A R,k B O T,k D A F,k F E F,k F K O,k G A J,k G A O,k B L I,k G B K,k D A E,k O Q L,k O F M,k A R F,k F B M,k B F B,k I E M,k J Q B,k O Q M,k I K E,k O Q O,k J Q R,k E D Q,k E R G,k M E G,k G G L,k J D L,k E T G,k O Q J,k G Q S]), ([N E I K,P E J K,N E F J,P I L T,P O Q T,P F L T,P B D F,N A B D,N F L Q,P F J K,N G J K,P K M O,N D E I],[k A A G,k A A L,k A A O,k A A Q,k A A R,k E E D,k E T G,k E T J,k F G A,k G E S,k D T M,k A A M,k B L G,k J D L,k D G B,k J D Q,k G G M,k G F B,k L G S,k M G A,k G Q L,k I E M,k E R K,k I G O,k I O S,k J O T,k K O I,k E A R]),
  ([P E I L,N E F J,P I L T,P B D F,P J M R,P K M Q,P M Q T,P O Q T,P F L T,N A B D,P F J K,N G J K,N E I J,P J L T],[k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k J A F,k B F D,k B O M,k I B M,k A A M,k G E M,k I B S,k B O L,k E E B,k E T E,k J E A,k E T S,k O A E,k D L O,k J A L,k O Q R,k B B D,k I R T,k G Q K,k F D M,k E R R,k I E M,k M G B]), ([N F I L,N E F J,P F I T,P J M Q],[k A A I,k A A K,k A A Q,k F K K,k M G B,k I A K,k E R R]),
  ([P K L T,P B D F,N G J K,P O Q T,P I L T,P J M Q,P J M R,P K M Q,P M Q T,N A B D,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k J A F,k D J M,k I J D,k I O T,k I R M,k I T T,k M L J,k M L M,k F M E,k D T M,k A A M,k G E M,k D J L,k O Q T,k J Q O,k D T O,k G I D,k O Q S,k I E M,k B B G,k F O A,k F D M,k F D Q,k J A L,k J D L,k J D Q,k B R T,k G G L,k G F B,k L E Q,k L G S,k E E A,k E T S,k J F E,k J Q G,k G O K]), ([N E I L,P F I L,P I L T,N B F J,N D E G,P J K Q,P G M O],[k A A A,k A A I,k A A K,k A A L,k A A Q,k A A R,k L F Q,k L J L,k B L I,k E E A,k E T T,k J F E,k J Q G,k G O K]),
  ([N A B D,P M Q T,P O Q T,N G J K,P K M Q,P I L T,P J M R,P K Q T,N D F G,N M Q R,N K L S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A G,k D L O,k J B T,k F M E,k G E S,k A A M,k B L I,k G E M,k O Q Q,k O F M,k I E R,k O R A,k A R E,k O G J,k O G O,k G G L,k G F B,k I J E,k I Q A,k M G A,k M L O,k J Q O,k I E M,k O R B,k F D I,k F D M,k I B M,k O A E,k I R T,k A M M,k J A L,k E T S,k O Q R]), ([P J K Q,N D E L,P F I L,P K Q T,P I L T,P A B D,N J K M,P J M R,N D E I,P E J K],[k A A A,k A A G,k A A K,k A A O,k A A Q,k L T O,k I K F,k I R Q,k J A A,k A A M,k G K D,k E T E,k B L J,k E R K,k O A E,k G R O,k I T F,k K R O,k E K S,k A I D,k J F L,k G M I,k I Q A,k A R K,k F E F,k A R Q]),
  ([P E I L,P F I L,P I L T,P A B D,P J M Q,N G J K,P K Q T,N J K M,P J M R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B G D,k F R G,k D D T,k A A T,k G K M,k D A J,k D T M,k A A M,k B M D,k B G B,k B F E,k G M T,k B S J,k D T O,k B F G,k G L J,k G K T,k G E K,k G L B,k E T S,k O R E,k G F B,k I S T,k J D Q,k O G O,k K R E,k D F T,k E M O,k E O O,k I R M,k G S D,k G O K,k E M I,k J Q E,k J F Q,k E D A,k E L B,k M E D,k M T K,k G G L]), ([P F I L,P A B D,P K Q T,N G J K,N J K M,P O Q T,P I L T,N I L M,P J M Q,P J M R],[k A A A,k A A B,k A A G,k A A K,k A A O,k F M D,k G E M,k O R F,k D D T,k A A T,k D T M,k A A M,k G K F,k B B G,k E G I,k E T L,k B L K,k D T O,k B B I,k O L I,k B D A,k A D O,k O G J,k O G O,k F K O,k A B L,k G G L,k G F B,k G O L,k O R B]),
  ([N K L T,P M Q T,P O Q T,P I L T,N M Q R,N K L S,P K Q T,N G J K,N D F G,N J K M,N F I L],[k A A G,k A A I,k A A O,k A A Q,k G E M,k D T M,k A A M,k O G J,k O G O,k G G M,k G F B,k M E G,k M G A,k E J F,k O Q Q]), ([P M Q T,N G J K,N D F G,P I L T,N M Q R,N K L S,P K Q T,P O Q T,N I L M,P J M R,P K M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k D L O,k O R D,k J B T,k G E S,k A A M,k F T B,k A A T,k G E M,k O R G,k O F M,k F K J,k F T T,k M G B,k O R I,k G J T,k I T F,k G T Q,k I R M,k O L I,k E R R,k J G G,k E T E,k E T L,k I O T,k E T S,k G M T,k O Q Q,k M B J,k E J F,k G L J,k M E G,k K R Q,k G G L,k J D G,k J D L,k E L B,k E M L,k J F Q,k G S D])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N D E F,P K L T,N F I L,P K Q T,P O Q T,N G J K,P I L T,N K L S,N D F G,N J K M,N F G M,N F J M],[k A A A,k A A B,k G E M,k E J F,k E R G,k E R R,k I R M,k I O T,k F E F,k J Q B,k O Q K,k O Q O]), ([P K L T,N F I L,N J K M,P K Q T,P O Q T,N G J K,P I L T,N K L S,N D F G,N F G M,N F J M],[k A A A,k A A B,k A A I,k A A K,k O R K,k I K E,k F K K,k J Q R,k I A K,k F K O,k M L J]),
  ([N F I L,N G J K,P I L T,N J K M,N D F G,P K Q T,P O Q T,N K L S,P G M O,P J M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D A F,k F R G,k G E M,k G E O,k M E G,k A A M,k M G B,k D A E,k O F L,k A R A,k E E O,k E J F,k O R L,k F B M,k F F F,k O G J,k O G O,k M F S,k B S D,k G F B,k D B T,k I K F,k I R Q,k M G A,k D B S,k F E F,k F K O,k F D E,k J Q B,k J Q R,k E R G,k J R A,k L J E,k G M T,k E B K,k J F D,k L G B,k I I L]), ([N G J K,N D F G,P O Q T,P K Q T,P M S T,P I L T,N K L S,P K M Q,N M R S],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D T E,k O F L,k F M E,k G E S,k A A M,k M T M,k B L I,k G J L,k O F M,k D A F,k G E M,k G E Q,k D G R,k G F K,k G F M,k O R J,k D S L,k D S M,k G G L,k O R M,k B O G,k O R G,k B O E,k E A G,k I E M,k A R F,k F D I,k F D M,k F D Q,k K G T,k K I O,k F E F,k O A E,k I S A,k J D Q,k J A L,k G F B,k I J E,k I Q A,k O R B,k I B M,k A M M,k O Q R,k E T S]),
  ([N E J K,N E F J,P F G I,P G J K,P K Q T,P F I L,P I L T],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E G K,k E T T,k A A M,k B L I,k A D Q,k J Q G,k G R O,k G O K,k F K G,k J D Q,k F O J,k I T L,k M M I,k E B S,k I I T]), ([P J K Q,P E J K,P K M R,P I L T,P F I L,N D F G,P G J K,P K Q T],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k B O G,k I T L,k I R Q,k F B D,k A A M,k L J L,k M M I,k B O E,k E E M,k I B M,k I O G,k G R F,k E E B,k E R E,k F D M,k G Q L,k O A G,k L G S,k J A L]),
  ([N F G J,N A B F,P J M O,P I L T,N D F G],[k A A D,k A A I,k E B S,k F B J,k F B D,k M M A,k I I T]), ([N A B F,P A D E,N E G J,P J M Q,N F L Q,P G J K,P J M O,P I L T,N D F G],[k A A B,k O R S,k I J A,k M G S,k J E E,k E S L]),
  ([P F G J,P A B D,N E G J,P J M Q,N F L Q,P G J K],[k A A B,k A A K,k M G S,k G S Q,k E S L,k J E J]), ([N D E I,N F L Q,N D F G,P I L T,P G J K,P D E F,P D J K,P F I L,N M Q R,N E I O,P O Q T,N E K M,N E I J],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k A L B,k A L F,k E E E,k F B D,k D T M,k A R I,k F D M,k L B G,k D T O,k A R G,k A M S,k F A I,k J D L,k G J F,k K M O,k F I R,k O R T,k G O K,k A J L,k J R R,k E B B,k G K D,k O S A,k E O I,k M M A,k G S O,k L T K,k J E J,k E S J]),
  ([N B F I,P G J M,N E I L,P I L T,P F G I,N G L M,N E K O,P I K M,P O Q T,N E K M,P D J K],[k A A G,k A A I,k A A K,k A A O,k A A R,k D T M,k J R O,k J R R,k D T O,k F A I,k J D L,k G J F,k K O B,k M M A,k E B B,k B D T,k G S O,k E S S,k J E J]), ([N F G J,N K Q R,N D F G,P F J K,P K M Q,P O Q T,P K Q T,P I L T,P B D F,P F I L,N E I L,N G L M,N E K O,P I K M,N E K M,P D J K],[k A A D,k A A G,k A A O,k E E M,k F B J,k F B D,k D T M,k O S D,k D T O,k G O K,k A B A,k O R S,k G J F,k D S M,k O Q F,k D S L]),
  ([P M O Q,N E I L,P K M Q,P F K L,P I L T,P F G I,P O Q T,P I K M],[k D S M,k J D L,k D S L,k O Q A]), ([P D E F,N D E J,P F I L,P G J K,N D F G,P I L T,N M Q R,P K M Q,P O Q T,P F J K,P K Q T,N E I J,P L M Q,N J K Q,P K M R],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k B O G,k I L B,k F B D,k A F K,k D T M,k A A M,k B L G,k B M B,k B O E,k F K E,k F K G,k L B G,k B J M,k D T O,k G I D,k G I R,k F K B,k I A Q,k O A G,k J D Q,k O A R,k J D K,k I K S,k I T R,k J A L,k F I M,k F A F,k A K L,k D D E,k B R T,k L G R,k L G T,k L I A,k O S B,k I B M,k O S E,k O S F,k F Q G,k G J F,k K B G,k L E R,k A O M,k B I B,k E E F,k O S A,k O R T,k E B B,k G O K,k J R R]),
  ([P F G J,N B D J,N A E F,N D G J,N F I O,P J M O,P G J K],[k A A B,k M E R,k I O K,k A S Q,k E K F,k A S O,k J E F,k E B B]), ([P J M O,N A E F,P I L T,N D F G,N F I O,P G J K,P D J K,N B E I,N D E I,P O Q T,P F J M],[k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k F B D,k D T M,k M E E,k G I R,k I S B,k J R J,k K I I,k O S I,k E F J,k F B J,k I O G,k M M A])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N E F J,P F J K,P K M Q,P I L T,P K M R,N D F G,P F I L,P O Q T,P K Q T,P G J K,N M Q R,P L M Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F B D,k D T M,k A A M,k B L G,k O R Q,k D T O,k G I R,k B A S,k I B R,k O R R,k O S G,k E D R,k E R K,k E R R,k O M D,k B B I,k G R O,k I G O,k M A Q,k O G O,k B B G,k E B J,k F I M,k F T L,k G Q S,k G M T,k A T B,k D G B,k A T A,k I O S,k O S J,k G J F,k D S M,k O G J,k D S L,k F T D,k O Q F,k I K I,k O A G,k G L J,k I T F,k K R R,k E L E,k A I E,k J I A,k G M I,k I Q D,k A R K,k F F A,k A S A]), ([P M O Q,P E F I,P I L T,P K M Q,P G J K,N D F G,P F K L,P E L T,N D E I,P K M R,P E F K,P F J K,P O Q T,P K Q T,N K L T],[k A A B,k A A G,k A A O,k A A R,k D S M,k O G J,k D A A,k A A M,k D S L,k F T D,k B T T,k O G O,k I Q D,k I R T,k O Q F,k F F A,k K I I,k A Q O,k G M B,k G M F,k E J D,k E K G,k M E O]),
  ([P A B D,P E F J,P I L T,N D F G,P J M O,P G J K,P D J K,P O Q T,P F J K,P E L T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k B B S,k G M J,k G R Q,k F B D,k G L J,k D T M,k K J M,k G I R,k I Q E,k B M G,k O S I,k B A J,k F B J,k I O G,k M M A]), ([P F J K,P F I L,P I L T,N D F G,P G J K,P O Q T,P K M Q,P K M R,P K Q T,N M Q R,P L M Q],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k O S K,k D T M,k A A M,k B M B,k B B S,k I G Q,k I O T,k I Q A,k L B F,k L B M,k D T O,k G I R,k O G O,k M A Q,k I B M,k I Q E,k F I M,k O S L,k B M G,k G J F,k O S M,k E A G,k I E M,k F D O,k K O J,k I S B,k E B B,k J R J,k J R R,k G M T,k G O K,k E B I,k O R S,k I O K]),
  ([N F J K,P G J K,N D F G,N J K M],[k B K F,k F E F,k K I K,k A Q J]), ([N A B D,P G K L,P D G K,N D F G,P F J K,P O Q T,P K M Q,P M O Q,P K Q T,N D G J],[k A A G,k A A O,k D S M,k E A Q,k A A M,k D S L,k I F M,k O Q F,k O G O]),
  ([N D F G,P K M Q,P O Q T,P K Q T,P I L T,P M S T,N K L S,N M R S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k O R O,k D T E,k O F L,k D T M,k A A M,k M T M,k D A A,k G J L,k D T O,k G I O,k O S Q,k B T T,k D G R,k B O M,k O S O,k B O L,k F K J,k F T T,k M D A,k M G E,k J B M,k A Q M,k E J D,k F B J,k F B T,k A Q K,k B J Q,k M M A,k M M L,k G J F,k M M O,k F D A,k M F T,k F G Q,k A S S,k O S R,k G J T,k G M B,k O M D,k F F A,k O G J]), ([P M O Q,N K L T,P A B D,P I L T,P K M R,P D F G,P O Q T,P K M Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k D S M,k O G J,k A A M,k M T M,k D S L,k F T D,k F I J,k G T S,k I R T,k O A G,k A T B,k J I E,k I T F,k J B M,k A T A,k F A I,k L I O,k L J O,k M B L,k G K G,k G K M,k G L J,k E S J,k K I F,k K R R,k F S A,k E L E,k M M L,k O M L]),
  ([N F I L,N D E I,N I L M,P A B D,P D F G,P F J K,P I L T,P J M O],[k A A B,k A A D,k A A I,k A A K,k E T L,k F D S,k M E I,k B G D,k A L B,k B G B,k E R R,k G L J,k L B K,k K J K,k A M G,k E J O,k E S J,k G L O,k J E I,k F Q S,k G R T]), ([P G I L,N D F J,P D F G,P A B D,P J M O,P I L T,P I O Q,P O Q T,P F I L],[k A A A,k A A D,k A A K,k A A R,k I L K,k B L I,k F J J,k G J S,k E R K,k L T R,k G K K,k E S J,k G R T,k I Q T,k J E I,k M D Q,k E J O]),
  ([N D E I,P J M O,P D F G,P A B D,P I L T,P I O Q,P O Q T,N I L M,P F J K,P G K L],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k E T L,k O T A,k D T M,k B G D,k G I R,k B G B,k G L J,k K J J,k K J K,k O T B,k B J R,k M M M,k G L Q,k M D R,k E J O]), ([P F I L,P J M O,P A B D,P D F G,P I L T,P I O Q,P O Q T,N D F J,N D I L],[k O T B,k A R K,k B J R,k A Q S]),
  ([N K L T,P G K L,P D F G,P I L T,P O Q T,P F J K,N I L M,P A B D,P K M R,P K M Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k O S T,k D T M,k A A M,k G I R,k G J G,k O G O,k F T L,k D G B,k O T D,k A F S,k G K M,k G M I,k L B M,k K J S,k O T E,k F K J,k M E I,k G J T,k E R R]), ([N F I L,P G I T,P D F G,P A B D,P I L T,N G I K,N D E L,N B D K,N M Q R,P K M Q,N F G K,P F J M],[k A A G,k A A I,k A A O,k A A Q,k M E I,k D T M,k A A M,k F T T,k M G E,k G J G,k I T F,k J B M,k B K Q,k K R R,k F S K,k E L E,k K R J,k M O I,k M T R,k E G Q,k F F K,k F Q O,k G M E,k G S O,k E K L,k M M O]),
  ([N G I L,P M O Q,N M Q R,N F G K,N B D I,N D E L,P K M Q],[k A A G,k A A I,k A A O,k A A Q,k E Q F,k A A M,k G E I,k M M L,k M M O,k A I A,k I T F,k B K R,k E K L,k F S K,k K R J]), ([P M O Q,N D E L,P K M Q,N B D K,P O Q T,P K M R,N G I K,P I L T,P D F G,N M Q R,N F G K,N B D I],[k A A G,k A A O,k A A Q,k O T I,k A A M,k I L K,k F Q O,k J D L,k O A G,k E L E,k I T F,k K R R])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N F G J,P F J K,P A B D,P I L T,P O Q T,N I L M,P D F G,P K M Q,P K M R,N M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k G G T,k D D T,k M B R,k B J G,k F R I,k D T M,k G I T,k M T M,k F T B,k M T O,k B T T,k D T O,k G I D,k O T F,k G S T,k I J D,k I L O,k I M A,k M L D,k M S A,k O L I,k J G D,k G L R,k E T L,k L B D,k E T S,k A F G,k A G O,k E J O,k B G B,k M A D,k E L K,k E L A,k G L J,k G K K,k B B F,k A T A,k E S J,k I Q J,k G M K,k I Q M,k E J T,k O T G,k A R K,k G M I,k O T J,k G J F,k M E E,k O T D,k O A S]), ([P F J K,P A B D,P D F G,P K Q T,P I L T,P O Q T,N I L M,P K M Q,P K M R,N M Q R],[k A A B,k A A G,k A A O,k O T K,k A A M,k A Q L,k I L L,k I M A,k I M B,k O G O,k G F B]),
  ([P F I L,P J M O,N F J K,P J M R,P K Q T,P I L T,N J K M,P A B D,P O Q T,N I L M,P J M Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k F K O,k O R G,k D D T,k A A T,k B Q D,k D T M,k A A M,k B L I,k B M D,k B L K,k D T O,k B B A,k B L Q,k B D A,k L T R,k M A I,k M A L,k M A Q,k G A F,k B B G,k G K K,k G K R,k G L A,k G L J,k G M T,k E S J,k E T S,k A I S,k O R E,k G A T,k J D Q,k O G O,k D F T,k I Q M,k I R B,k M L T,k E M B]), ([P K L T,N D E L,N E L Q,N F J K,P A B D,P I L T,P J M Q,P G J K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F A O,k D A A,k G T J,k I R B,k B Q D,k F E G,k A A M,k F T B,k J B F,k J G E,k B Q B,k J G F,k J D T,k D L A,k E T T,k E J S,k B I L,k M A D,k K K L,k G K K,k G D B,k E S J,k E S L,k L M M,k I Q M,k M M J,k M M E,k G R T,k J D Q,k J F O,k G A T,k E K S,k K R O]),
  ([N D E L,P G J K,N G L Q,P A B D,N E L Q,P I L T,P K Q T,N F J K,P J M Q],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k O T O,k A A T,k A A M,k O G O,k G A T,k G T K,k I R D,k K R O,k M M I,k M S K,k J G E,k E K T,k E T T,k J F O,k L I L,k G R T,k G M R,k E M A]), ([N E L T,P A B D,P K Q T,N F J K,N I L M,P I L T],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k B G B,k D I B,k B Q D,k F E G,k F K Q,k A A M,k B G D,k B Q B,k O K O,k G K A,k E T L,k J E B,k E R T,k O L I,k L D R,k O G O,k G D B,k G A T,k M T M,k G T R,k L J L,k J G G,k E T S]),
  ([N K L T,P A B D,P D F G,P I L T,P K Q T,N F J K,P J M Q,P J M R,P O Q T,N I L M,P K M R,P K M Q],[k A A A,k A A G,k A A K,k A A O,k A A Q,k O T R,k O S T,k A A M,k M T M,k G L J,k D L E,k O G O,k O T M,k G A T,k F T T,k G T R,k I R Q,k I T F,k J B M,k J G G,k O T Q,k E T S,k F R G,k L J L,k K G S,k A O F]), ([P A B D,P D F G,P I L T,P K Q T,P O Q T,P K M Q,N M R S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k D T E,k A A M,k M T M,k D T F,k G J L,k G I O,k D G R,k O T L,k B O T,k O T R,k G B K,k G B L,k G L J,k O T S,k I R M,k O L I,k E T E,k K G S,k O A E,k F R G,k I T F,k O T O]),
  ([P K Q R,N D E I,N A B D,P D F J,P K L T,N M Q R,P O Q T,P I M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k I M A,k I M M,k I R M,k E T M,k D T M,k A A M,k F T B,k G A O,k A M M,k E E B,k E T E,k D T O,k I S T,k J B J,k J D Q,k B F G,k E T T,k B I K,k D F O,k E T J,k G Q T,k G S G,k O Q K,k E A L,k K M T,k G D M,k J D G,k E G L,k O L O]), ([N D E I,P K M O,P O Q T,N A B D,P D F J,P K L T,P I L T,P D F G,P G J K,N F J K,N M Q R,P I M Q,P J M R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k Q A A,k I M J,k I M M,k I R B,k I R M,k M S J,k M T D,k G A O,k G A Q,k A A M,k F T B,k F T L,k G A T,k E A Q,k A M M,k E E B,k E T E,k D Q I,k D G B,k M M I,k E T S,k O A E,k I F I,k J B M,k L I L,k G Q R,k E S J,k I G S,k I Q M,k I Q T,k J Q A,k F F K,k E A L,k J D L,k K O M,k G D M]),
  ([N K Q R,N E I L,N D E F,P K M O,P O Q T,N B G J,P I L T,P K Q T,P D F G,P G J K,N F J K],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k G A T,k B F S,k M T D,k G A Q,k D T M,k F T L,k I M K,k L J L,k M M I,k D Q I,k F O D,k E T S,k B D T,k J O S,k J Q K,k B E A,k I F I,k G O M,k I J K,k I J M,k J F F,k F F K,k E D S,k J D L,k L E T,k G D M]), ([P B D F,N I K Q,P K L T,P D F J,P D F G,P G I T],[k A A D,k A A E,k A A R,k I D T,k J Q L,k F T B,k F Q R,k I J I]),
  ([N F J K,P G J K,P O Q T,P D F G,P K M Q,P I L T,P K Q T,P K L T,N M R S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k B K F,k O T T,k I J Q,k I L L,k I M J,k I T T,k M S A,k D T E,k B Q D,k F E G,k F K Q,k D T M,k A A M,k M T M,k F R S,k E A Q,k D T F,k B K M,k J Q Q,k D T O,k B O T,k D J I,k G A J,k I F M,k F S Q,k B L L,k G B L,k G A B,k Q A B,k I B M,k Q A D,k D Q R,k I O A,k J B J,k J D Q,k D Q Q,k A T L,k D B O,k D F O,k Q A E,k E A L,k K O Q,k G D M,k G D R,k O L M]), ([P K Q R,N F G K,P G L T,N E F J,N M Q R,P K L T,P F K L,N D F K,N F G I,N D E F,P K M Q,N K L R],[k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k E R R,k F R T,k D T M,k A A M,k F T B,k D T O,k G I R,k I O A,k J A J,k J B J,k J D Q,k A T L,k E S A,k D B R,k F Q R,k A S B,k G R R,k M D R,k I Q M,k F F F,k G J F,k E G B,k M E T,k G S A,k E G A,k L I E]),
  ([N G I K,P M O Q,P K M Q,P D F G,N A B D,P K L T,P F J K,P G J K],[k A A B,k A A Q,k O O O,k I M A,k M S A,k M T R,k E A J,k F Q O,k I D T]), ([P M O Q,P F K Q,P K Q T,P K L T,P K M Q,P D F G,N A B D,P F J K,P G J K,P I M Q,P O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k D O D,k Q A I,k I M A,k M L J,k M S J,k O B R,k A A M,k F T B,k J A R,k E A J,k I Q M,k B M J,k F D O,k F K F,k E S J,k B M I,k I E M,k I A K,k I B I,k F T T,k E R T,k J B M,k L I G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P G J K,P K L T,P K Q T,P K M Q,P D F G,P O Q T,N K L R,P I L T,N M R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O T T,k Q A F,k D A A,k I M M,k M S A,k M S J,k M S T,k D T E,k D T M,k G I T,k A A M,k F T B,k B O M,k I M A,k I O T,k M L D,k B T T,k E A T,k D T F,k D T O,k B O L,k E A J,k I L O,k I F Q,k I D T,k I E G,k I E K,k I F A,k F J J,k F S O,k I A G,k E R R,k Q A G,k F F D,k F I D,k D F Q,k Q A J,k G J F,k M D S,k M E E,k D D J,k O A I,k J B M]), ([P K L T,P D F G,P I L T,P K Q T,P K M Q,P O Q T,N K L R,N M R S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k O T T,k Q A K,k I K E,k I R M,k I T T,k D T E,k D T M,k F M E,k F R I,k D T F,k G J L,k D T O,k J Q S,k B J F,k J Q T,k K G S,k D G R,k A K T,k I L K,k E A L,k I B M,k L D O,k L F M,k F S K,k F S O,k L J J,k L J K,k E T A,k K M J,k M M O,k G D M]),
  ([N G J K,P F M O,P I L T,N A B D,P D F G,P K Q T,N K Q R],[k A A A,k A A I,k A A K,k A A L,k A A Q,k G F B,k F M E,k F R I,k G E T,k I K F,k I R Q,k D Q I,k J Q S,k J Q T,k K G S,k A K T,k E A L,k I B M,k K M J,k L F M,k L J K,k F S O]), ([P F G I,P D F J,P O Q T,P I L T,P F M O,P D F M,P K Q T,N A E F,N A B D,N K Q R,N M Q R,P J M O,P D F G],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k I L K,k Q A M,k D T M,k A A M,k F T L,k G E I,k M M A,k I L L,k M M I,k G I R,k I O E,k G F K,k E G O,k G A T,k K S T,k J E K,k E F R,k I F S,k L B M,k K Q B,k I B M,k I S B,k K I G]),
  ([N D E I,P G L T,P I Q T,P O Q T,N A B D,P G J K,P J M O,P F M O,P D F M,P I K Q,P K Q T,N M R S,P D F J,N F G I,P I O R],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K M M,k F Q J,k F Q T,k D T M,k A A M,k B G I,k D T O,k G I R,k B G G,k D I T,k D T R,k I D O,k K Q J,k K Q L,k G B L,k E A T,k O A E,k I F S,k J B M,k K Q B,k L I K,k I S B,k O D M,k I B I,k K I I,k E S J,k E A Q,k I Q T,k I F I,k K O M]), ([N B D F,P F M O,P I L T,P O Q T,N A B D,P J M O,P K Q T,N M R S,N K Q R,P D F G],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A B F,k E A J,k E A K,k E A L,k D R A,k Q A M,k D T E,k A F G,k A F K,k G I T,k D I J,k F T L,k D T S,k D T F,k G J L,k A B M,k I M E,k D G R,k Q A O,k B M G,k F Q S,k G A I,k B T L,k B T J,k Q A Q,k I B M,k L F O,k A L O,k A L Q]),
  ([P D F M,P F M O,N D I K,P B D F],[k A A G,k A A I,k A A L,k A A O,k A A Q,k K Q B,k K B J,k D T M,k G I T,k A A M,k G I D,k O A I,k A K L,k I K S]), ([N F J K,N E I L,P O Q T,N K Q R,P I L T,P K Q T,P D F G,P G J K,P K M O,N B I J],[k A A K,k A A L,k G A T,k F K Q,k I J R,k J Q R,k Q A D]),
  ([N E I L,P G I L,P M S T,P I L T,P E F G,P K S T,N K Q R,P B D F,P O Q T,P K Q T,P D F G,P G J K,P K M O,N A B D,N D F M,P I J M,N M Q R,P J M O],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k B D T,k B T L,k L F R,k L F S,k A A M,k F O A,k B T J,k F O M,k F Q A,k I K S,k J B M,k I E G,k K F M,k M F B,k M F E,k Q A T,k A R R,k B O M,k L B K,k M F A,k E B B,k B O L,k E R R,k F I M,k F O J,k I A O,k I B R,k F L B,k E E F,k J E G,k G O M,k J O R,k J S A,k F K E,k J A Q]), ([P D E F,P F J K,P I L T,P E F G,N A B D,P M S T,N D E K,N D E I,N K Q R,P J M O,P K M O,P G I L,P K Q T,P O Q T],[k A A K,k A A L,k A A O,k A A R,k A L J,k A L K,k A L B,k D R A,k I A G,k G I T,k B B D,k F D O,k D T S,k M L E,k E E D,k J A S,k M L F,k F I M,k J E G,k K O K,k G O M,k E B B,k J S A]),
  ([P F J M,N F G L,P J M O,P G O Q],[k A A G,k A A L,k A A O,k A A Q,k A A R,k M D S,k G I T,k A A M,k M E E,k D D J,k O A I,k J B M]), ([P F J K,P B D J,P E I L,P I L T,N E L O,P K M O,P D F G,N F G I,P G I L,P K Q T,P A D E,N K Q R,N F J M,N G L Q,N A B D,P M S T,N D E K,P J M O,P O Q T,P B D F],[k A A B,k A A D,k A A O,k A A R,k B T L,k G Q S,k D Q S,k A G G,k I E R,k F J J,k A A M,k F T L,k B T J,k I F I,k E E R,k F E O,k Q B B,k D R D,k I E G,k E R R,k M F A,k I Q B,k L B K,k F I M,k D K F,k G Q R,k E S J,k I G S,k I Q Q,k J E D,k F F K,k G M T,k I S A,k J R J]),
  ([N F G I,P B D F,P I L T,P G J K,P K Q T,N K Q R,N J K M,P K M O,P D F G,N A B D,P M S T,P J M O,P O Q T,N D F M,N M R S,P K S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A G G,k G I O,k F J J,k F Q J,k F Q T,k D T M,k A A M,k B J J,k F T L,k I F K,k D O O,k B T L,k D T O,k G I R,k F S B,k A S F,k Q B A,k B T J,k D G B,k D B Q,k E A T,k I B M,k I E G,k I F S,k I G A,k A M M,k Q B D,k A M S,k A O I,k E T S,k A R R,k G B K,k G B L,k F A T,k E B B,k O A E,k I T F,k J B M,k B I R,k L M I,k E E B,k Q B E,k F E F,k G A T,k I R D,k L I L,k J Q A,k G Q R,k I G S,k E S J]), ([N M O Q,P D F G,P I L T,N K Q R,P K Q T,N J K M,N A B D,P M S T,P O Q T,N M R S,P K S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k G I J,k D T M,k F T L,k G D O,k G I R,k G J G,k Q A M,k Q A R,k D A A,k I L L,k A G G,k B T T,k I F K,k I E B,k A S F,k F S B,k E A T,k I F S,k Q A S,k Q B F,k A Q F,k I D S,k J O O,k I E M,k M M A,k M M I,k M M M,k M E I,k F J K,k G A T,k I A E,k I E R,k E R R,k E E R,k I G Q,k L B M,k G M T,k E B K,k J E D,k L F B,k I I A]),
  ([P K M Q,P I L T,P O R T,P O Q T,P M S T,P K S T,N K L S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k D I F,k E A D,k G I T,k M T M,k D S B,k D Q M,k O F O,k J B Q,k D Q J,k D Q L,k O Q G,k O S S,k O T T,k Q A L,k O G O,k Q B G,k D S M,k O G J,k D S L,k F O F,k F T D,k G A J,k I B R,k I K I,k I R T,k J A O,k O O Q,k E A J,k A L I,k K I G,k L B M,k I B M]), ([P D F J,P F J K,P I K R,P M Q T,N M Q R,N D E I,P J K M],[k A A K,k K I G,k K L Q,k L S O,k I D L])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P F J K,N B D F,P J K M,P L M Q,P I L T,N K R S,P I K Q,P K Q T,N M Q R,P M Q T,P E F L],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A F G,k G I T,k A A M,k D G R,k E J J,k F T O,k E L L,k M D J,k B B G,k G R F,k L T R,k M A Q,k I B M,k Q B J,k A D K,k E A J,k E F G,k G K K,k G L J,k E S J,k K K Q,k I Q Q,k B I L,k I T F,k O A B,k O A I,k G F E,k F Q Q,k O M G]), ([N B D F,P I L T,P K Q T,P J K M,P M O Q,P O Q T,P L R T,P F K M,N M R S,P M Q T,N K R S,N K Q R],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O I I,k D R A,k D T E,k A F G,k G I T,k E J J,k F T L,k F T O,k D T S,k D T F,k G J L,k D G E,k D G R,k I L T,k B M T,k E L Q,k Q B K,k B Q D,k E I F,k G A T,k G B B,k B Q B,k I R Q,k O A B,k O A L,k E J S,k E L O,k I T F,k J B M,k L D R,k B I L,k D D E,k B G D,k I B M,k K K L,k L D I,k B G B,k K K B,k G L J,k I I I,k I S K,k E A G,k E B M,k K G S,k A E G,k F R I,k M L S,k M S K,k G S O,k G M R,k F R B,k E M A,k I Q S]),
  ([N F J K,P I L T,P K Q T,P F K M,P B D F,P L M Q,N K R S,N K Q R],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k G B B,k D Q S,k G A T,k B Q D,k F E G,k F K Q,k A A M,k D G R,k O A B,k I K G,k I M Q,k I R R,k B Q B,k I K S,k J Q R,k J Q B,k A K K,k E R T,k K A J,k L D R,k E E T,k G M T,k I B M,k J F D,k A M M,k I I L,k E T T]), ([N D E I,P D K M,N E F J,P M O Q,P O Q T,P I L T,N D F I,P J K M,P M Q T,P I M Q,P F I L,N F L M,N D I J],[k A A A,k A A I,k A A K,k A A L,k B O G,k A M M,k M D O,k E T M,k B O E,k E T T,k L D B,k I A Q,k E R K,k G R O,k I G O,k I O R,k E B J,k F E B,k K K S,k G M T,k I S K,k A T F,k E K T,k J T E,k A T E,k J F L,k E B D]),
  ([P I L T,P M S T,P O R T,P O Q T,P K S T,N K L S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q B I,k D I F,k D T M,k E A D,k G I T,k B L I,k D S B,k G I R,k D Q M,k O F O,k O G E,k J B Q,k D O E,k D Q J,k D Q L,k O Q G,k D T E,k D O T,k D T F,k F J E,k F Q B,k G D D,k G I L,k G J L,k O F K,k D Q E,k D G R,k Q B L,k Q B M,k I E R,k M D J,k A R E,k I E M,k F D O,k O A I,k O A O,k I K S,k I T F,k J A L,k A K K,k B I L,k B R Q,k K A E,k K A Q,k L E I,k Q B O,k I B M,k L D T,k L J Q,k E T T,k E E G,k J Q G,k J F E,k G O K]), ([N E I L,N M Q R,P K Q T,P O Q T,N I L T,P M S T,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k E M S,k L T G,k L T F,k O B S,k O B R,k F M T,k D T M,k A A M,k F O A,k A F Q,k D T O,k F B A,k G I R,k O G O,k I K S,k O D M,k F O J,k F T L,k G A T,k A K L,k F K F,k K B B,k L D T,k I F S,k L B M,k G Q B,k G I K,k K F O,k F I B,k O G J,k F Q G,k G J F,k K B G,k M E E,k E E L,k E R R,k J E M]),
  ([P D E F,N D I K,P O Q T,N I L T],[k A A G,k A A K,k A A L,k A A O,k A A R,k D T M,k D T O,k G I R,k O D M,k F K F,k K O S,k I A I,k F L G,k M K R]), ([P M O Q,P K M Q,N I L T,P O Q T],[k D S M,k O O J,k D S L]),
  ([N M O Q,N E I K,P O Q T,P M S T,N I L T,P G J K,P F J K,N D E J,N A B D,N D I K],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k Q B S,k D T M,k D T O,k G D O,k G G M,k G I R,k G J G,k O D M,k K Q B,k L F L,k M E D,k M E E,k E A L,k F A D,k E R G,k I E R,k O D E,k I O K,k L F I,k E E R,k B S I,k F Q J,k F S O,k B S G,k M R F,k F B J,k G R B]), ([P D E I,N M R S,P O Q T,N I L T,P M S T,P K Q T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O B S,k O B R,k D T E,k A F S,k D T M,k A A M,k F T B,k D T F,k G J L,k E A A,k G I R,k O E D,k O G O,k I B J,k D G R,k O D M,k F O J,k F T L,k G A T,k G F B,k Q B R,k B M J,k I B R,k D G I,k I F S,k O D R,k A O F,k G K M,k B M I,k D G G,k E F F,k Q B S,k A O E,k I D D,k Q D A,k I B Q,k E R T,k A D L,k D S M,k Q B T,k L Q O,k D S L,k D O S,k G D B,k G I K,k G R L,k D Q E,k L E I,k K M E,k F F E,k E D R,k E A J,k J I M,k K A J,k G Q E]),
  ([P F G I,N F G K,N I K O,P B D F,N B E I,P O Q T],[k A A R,k J O O,k M E A,k F B O,k B S T]), ([P B D F,P M Q T,N I M O,N I K O,N B E I,P O Q T,N M Q R,P E M Q,P G K M,P E F G,P J K M,P F J K,P L M Q],[k A A Q,k A A R,k D T G,k D G R,k F D O,k F T K,k J A G,k M D J,k D Q J,k D O Q,k J S I,k J S O,k F T L,k I I O,k I J T,k L E G,k M D E,k Q D D,k A Q G,k F Q Q,k I E G,k M S E]),
  ([P M O Q,N D E I,P O Q T,P K Q T,N M R S,P E F L,N I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D S M,k O I I,k O D T,k Q B T,k O B S,k O B R,k D T E,k O I F,k G I T,k D S L,k O G O,k D O T,k D T F,k G G F,k G I L,k G J L,k D T R,k F T L,k G A T,k G F B,k D Q E,k D G R,k I Q I,k O D O,k F T O,k M L S,k M D M,k E T I,k F D O,k Q B J,k I I F,k L S O,k M A A,k M B B,k A L B,k E R E,k Q D E,k E A J,k E J D,k G K K,k G L J,k E S J,k K J G,k I Q Q,k F Q Q]), ([N B D F,N F G J,P J M Q,N D E O,P J M O,P I K Q,P K Q T,N I K O,P F M O,N D E K,P E L T,P L Q T,P F J K],[k A A B,k A A D,k A A K,k A A R,k M E E,k E J O,k K J K,k G L J,k E A L,k K Q B,k I F S,k E A T,k A S F,k K Q L,k K Q K,k F Q J,k E G O,k J E K]),
  ([P M S T,P O Q T,P O R T,P K S T,N K L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q B Q,k D T M,k E A D,k G I T,k M T L,k O B R,k D T O,k O E D,k D Q M,k O D O,k O F O,k O F S,k O G O,k O B B,k D Q J,k D Q L,k B M J,k E I B,k F D O,k F T L,k O B S,k O Q G,k B M T,k G A F,k G A T,k G F B,k D T E,k Q D B,k D T F,k A L B,k E T I,k E T R,k E S B,k G S E,k M B B,k B F J,k B G F,k Q D F,k A D M,k I D B,k I D M,k G D M,k G G L,k G J F,k M E D,k M E E,k E F L,k G B K,k I O K,k Q D G,k I E R,k E E R,k F E O,k O D E,k B S I,k F Q J,k B S G,k J E S,k F B J]), ([N I L T,P F G I,P O Q T,P B D F,N I K O,N F G M,P J M O,P K Q T],[k A A A,k A A B,k A A G,k A A O,k A A R,k O B S,k O B R,k A A M,k E I B,k E O M,k M E E,k O G O,k A E E,k A G J,k F T L,k G A T,k G F B,k G T F,k I F S,k I E R,k D A A,k M L T,k Q B S,k E E R,k B T T,k E R G,k I O K,k F B J,k G R B,k G R D,k M R D,k F S B])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P E F J,P F G I,P A D F,N G J M,P K Q T,N F I L,N I K O,P I L T,P F J K],[k A A B,k A A G,k A A K,k A A O,k A A R,k I Q A,k I O T,k L B M,k A A M,k I B M,k O G O,k E T I,k F T L,k G F B,k G S E,k M D A,k J E S,k F B J]), ([P F G I,P J M Q,P F J K,P K Q T,N I K O,P J M O,P B D F,P O Q T,N F G M],[k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k Q D J,k I E R,k A A M,k F D O,k F T B,k M E E,k I E M,k E E R,k M B T,k M G A,k M L T,k Q D K,k E R R,k O Q T,k I A E,k M L J,k F J K,k O G O,k M D A,k G F B]),
  ([P I L T,N F J M,P F J K,P E F I,P G I K,P K Q T,P G I L,P K M Q,P D F G,P O Q T,N K L R,N M R S],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k B T L,k Q A L,k A A M,k B T J,k O G O,k F T L,k I J K,k I Q Q,k J O R,k E S J,k E R R,k I B I,k L B K]), ([N I K O,P F J K,P O Q T,P K Q T,P K M Q,N K L R,N M R S,N I L M,P J M O,P B D F,N M Q R,P G M O,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k D F M,k I E R,k A A M,k E I B,k F D O,k F K F,k M E D,k M E E,k E E R,k F E L,k A D J,k Q D L,k A Q G,k F Q O,k F Q S,k Q D M,k O B R,k O G O,k F T L,k G R J,k I Q Q,k M S E,k Q B S,k E S J,k E R R,k I B I,k L B K]),
  ([N F G I,N D E F,N E I K,P F J K,N G I K,N K Q R,P I L T,N D F M,N G L Q,P J M O,P B D F,P K M Q,P K Q T,P O Q T,N M R S,N F I O,N I L M],[k A A B,k A A I,k F B E,k F Q O,k F Q S,k I E R,k O T T,k M T J,k B T L,k D D K,k B T J,k I E G,k M D S,k M F A,k A R R,k E E R,k E R R,k F I M,k E B B,k L B J,k L B M,k J R J,k I G S,k G M T,k J E D]), ([P D F G,P A D F,P K Q T,N D E G,P I L T,P E I L,N K Q R,P B D F,P F G I,P G K L],[k A A G,k A A L,k A A O,k A A Q,k G R B,k J O O,k G R D,k D T M,k G M T,k F S B,k G I R,k J E D,k M M M,k I I A,k E S R]),
  ([N F J M,P F G I,P I L T,P F J K,P O Q T,P K M Q,P K M R,P K Q T,N M Q R,P L M Q,N K Q R,P B D F,P J M O,N D E F],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k D R A,k E R R,k I E R,k D J J,k G I E,k E R L,k D T S,k I Q A,k L B K,k L B M,k E E R,k D K T,k B A A,k G F B,k I R K,k I B M,k D A A,k D D B,k A M A,k B T T,k Q D R,k F B R,k O S O,k B J Q,k M D A,k M M A,k F B J]), ([N D E F,P I L T,P O Q T,P K Q T,N I L M,N E I K,P B D F,P F J K,P K M O,N F L Q,N M R S,N M Q R,P K M Q,P K M R,P L M Q,P J M O,N E L O,N K Q R,N G I K,N D F M,N G L Q,P I O Q],[k A A B,k A A I,k A A R,k E S D,k M I F,k I E R,k E R L,k A L G,k I O S,k E T S,k Q D Q,k Q D S,k L G J,k M E I,k E D R,k B B G,k B O G,k I E M,k G Q S,k B O E,k A Q F,k K O J,k O S K,k F I R,k F I S,k O Q R,k O R F]),
  ([P F J M,N D F G,P I L T,P G M O,N F L Q,N B I J,P D E F,N K Q R,P F J K,N E I J,P O Q T,P K M Q,P K M R,P K Q T,N M Q R,P L M Q,P J M O,N B L O],[k A A A,k A A I,k A A K,k A A R,k M I F,k I L E,k K B K,k M E I,k A F K,k B O G,k O S K,k I E M,k B O E,k F M D,k G F B,k K I O,k I A Q,k J Q O,k L G S,k O R B,k E T S,k I B M,k A M M]), ([N G J K,N D F G,N F L Q,P I L T,P D E F,P G M O,P F J K,P K Q T,N B I J,N J K M,N D I J,P O Q T,N K L S,P J M Q,N K Q R],[k A A K,k F M D,k O R M,k G F B,k J Q S,k I J E,k M L O,k O R B,k I A Q,k I B M,k L G S,k A M M,k E T S]),
  ([N D F G,P F G L,P J M O,P I L T,P F J K,P O Q T,P K M Q,P K M R,P K Q T,N M Q R,P L M Q,N F L Q,P D E F,P G M O,N B I J,N J K M,N D I J,N K L S,N K Q R,N E I J,N B L O],[k A A B,k A A I,k Q E A,k I L D,k G B K,k Q E B,k O S K,k B J Q,k M D A,k M M A,k F B J]), ([P F G I,P I L T,P B D F,N B I K,P J M O,P F J K,P O Q T,P K M Q,P K M R,P K Q T,N M Q R,P L M Q,N F L Q,P D E F,P G M O,N J K M,N K L S,N K Q R,N E I J,N B L O,N G L O],[k A A A,k A A I,k A A K,k A A R,k J S D,k D D A,k A K F,k I A E,k B L G,k F J Q,k A R E,k Q E D,k A Q L,k I D S,k F J K,k M M A]),
  ([P F J K,P B D F,P K M Q,P K Q T,P O Q T,N M R S,N I L M,P J M O,P K M R,N M Q R,P L M Q,P G M O,N K L S,P K M O,P F M O,N K L R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q D O,k M T D,k D T M,k G I T,k A A M,k B L G,k D T O,k G I D,k G I R,k O A I,k O A S,k D G D,k I K J,k I M R,k I S B,k J A R,k O D M,k I K S,k I T F,k J A L,k J B M,k J D Q,k Q A S,k B F B,k A K L,k B I S,k D D K,k Q D T,k I A R,k Q E E,k B J F,k F B D,k F J J,k F Q S,k O T K,k I A F,k M D S,k M F A,k A R R,k B D D,k F I M,k F O J,k E B B,k I B R,k J S A,k E E F,k G O M,k J E G]), ([P D F G,N K Q R,P J M O,P I L T,P B D F,P O Q T,N F J K,P K Q T,P K M O,P F M O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A R,k G A T,k M T D,k F E G,k G A O,k F T L,k G T R,k I K F,k I M O,k I R Q,k J Q L,k D G B,k J G I,k J Q B,k I J M,k Q A M,k I R D,k M M I,k Q A T,k J Q A,k G M T,k I B M,k I G S,k A M M,k L F A,k E T S,k E B O,k I I L]),
  ([N D F G,N F I L,N J K M,P I L T,P K Q T,P O Q T,N K L S,P G M O,P J M Q,N F J K],[k O R M,k O S Q]), ([P I L T,P B D F,P J M O,P O Q T,N F J K,P K Q T,P K M O,P F M O,P K M Q,N K L R,N M R S,N K L S,P G M O,P J M Q],[k A A A,k A A G,k A A I,k A A L,k A A O,k A A R,k M T D,k F E G,k A A M,k B L I,k A R F,k I E M,k Q E I,k Q A L,k Q E G,k O G O])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P B D F,P K Q T,P J M O,P O Q T,P K M O,P F M O,P K M Q,N K L R,N M R S,N K L S,P G M O,N M Q R,N I L M,P K M R,P L M Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k Q E F,k A A M,k M E M,k G B K,k Q E J,k O B R,k O B S,k O G O,k G A T]), ([P G I K,P E G L,P I K Q,P K Q T],[k A A D,k A A K,k I Q Q,k M S E,k E S J,k I B I]),
  ([P A B D,N I K O,P I K Q,P K Q T,P E I L,P D E L],[k A A K,k G K M,k G L J,k E T I,k M B B]), ([N I L T,N K Q R,P K Q T,N B D F,P J M O,P G M O,P F M O,P O Q T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A R,k D R A,k O B S,k A F G,k D J Q,k G I T,k F T L,k D T S,k G A T,k G F B,k O D O,k D F M,k M E D,k M E E,k E J F,k E J O,k E L M,k I L L,k K J K,k L B K,k L B M,k Q E L,k Q E M,k F Q O,k M L T,k E A L,k E G O,k K Q B,k J E K,k I F S]),
  ([N A B D,N K Q R,P J M O,P O Q T,P F M O,P K Q T,N M R S,N B D F,P I L T],[k E A G,k Q A R]), ([N K Q R,P K Q T,N J K M,P O Q T,P K M Q,P K M R,N M Q R,P L M Q,N M R S,P G M O,P J M O,N B D F,P F M O],[k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k Q E O,k D T M,k D G R,k E J J,k F T L,k Q E Q,k G I R,k O T T,k D G B,k E J D,k E J F,k I L S,k M E G,k M E L,k M E R,k O S O,k G F K,k G F M,k O R G]),
  ([P O Q T,P O R T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k D T M,k E A D,k G I E,k G I T,k D T O,k E A A,k G I R,k D S D,k D Q M,k O F O,k D S B,k D S E,k D Q J,k D Q O,k J B Q,k J B R,k Q D I,k D Q G,k D T B,k D T J,k D T K,k O I J,k D O M,k D R J,k D S M,k D Q B,k D R R,k D Q F,k D T L,k D J R,k D G M,k G D M,k G G L,k G J F,k Q E K,k Q E R,k J D Q,k O G O,k D G D,k O B R,k M E D,k Q A L,k E J F]), ([N B D F,P J M O,P K L T,N I K O,N D F G],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k E A G,k E J F,k I R M,k D T M,k O L I,k M E D,k E T E,k G G M,k M T Q]),
  ([P M O Q,N M Q R,P K L T,N D K M,N I K Q,P B D F,P J M O],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A R,k M T K,k I K E,k I R M,k O B R,k D J O,k F K G,k F T B,k M F O,k J T M,k E G E,k E T E,k E F A,k F F F,k G S D,k I B M,k L I T,k O L J,k E S E,k G R G,k J Q R,k F K O]), ([P E F G,N E I L,N D F G,P K L T,P F G K,N K L S],[k A A G,k A A Q,k I O M,k L J E,k M Q S,k F D E]),
  ([P D E F,N J K M,P K L T,P E F I],[k A A A,k A A B,k A A K,k I K E,k I A K,k J Q R,k M L J,k F K O]), ([P J M O,N D F G,P K L T,N I K Q,P F G K,N K L S,N D K O,P J O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k D L D,k O B R,k D J O,k D J Q,k D T M,k A A M,k F K G,k M F K,k A T K,k D T O,k F J G,k J D T,k Q F D,k D G D,k E R R,k D F M,k Q E T,k I O T,k Q F A,k F E F,k G G L,k O Q K,k M E D,k E T G,k E R G,k I B M,k Q F B]),
  ([P B D F,N D E F,N J M O,P K L T,N I K Q,P F G M,P O S T,P E F M,P F G K,N J L M,P D F J,P J M T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k D K S,k O Q K,k I E T,k D J M,k I K E,k O B R,k O E E,k A A M,k F T B,k O E T,k E T J,k L I T,k B K K,k D J L,k D S E,k I B M,k I B O,k J Q T,k I E S,k J B R,k G B F,k Q F B,k J E B,k E D Q,k F F F,k F O B,k G B K,k D F O,k L J B,k J T O,k F A B,k G Q A,k J F I]), ([N B D F,N J M O,N E K Q,P K L T,N J L M,N I K Q,N O Q T,P J M T,N D F G],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k E A G,k E J G,k I R M,k A A M,k F T B,k O L I,k M F J,k E T J,k M R R,k M R S,k G S D,k M A M,k G G B,k J F Q,k G L D,k J E B,k E L B,k G F K,k K R E]),
  ([N D E I,P B D F,N F J O,P K L T,N I K Q],[k A A B,k A A L,k A A R,k E T J,k F D Q,k O Q K,k A L B,k F E G,k E R S,k I O T]), ([P F J K,P E F I,N F J O,P K L T],[k A A B,k A A K,k I O T,k M L J,k E R S,k I A K])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N J M O,P B D F,P O S T,N E I K,P K Q R,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k Q E S,k D D T,k F M O,k D Q R,k O F J,k E A D,k G J J,k G I S,k G J I,k D Q Q,k J A J,k J D Q,k O G O,k O G Q,k D S T,k J D D,k B R J,k E T J,k F K G,k M F O,k D J M,k I K E,k O B R,k O F F,k D T B,k D J L,k D K G,k I B M,k M F L,k J D E,k Q F J,k F E G,k F K Q,k I E S,k I E T,k J Q L,k J Q R,k G B E,k G B F,k I J I,k E R T,k E S E,k D G M,k J E B,k L I T,k L D R,k D O Q,k G B K,k F F F,k D K D,k M M E,k A S D,k O L L,k F R M,k L J A,k J Q T,k F S K,k A Q R,k Q F F]), ([N D F G,P J M O,N I K Q,P K L T,N K L S,N D K O,P J O Q,N G K O],[k Q F E,k F B O]),
  ([P B D F,N E I K,P O S T,P K Q R,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k Q E S,k Q F K,k E A D,k G I E,k G I S,k D J O,k I O A,k J B J,k J D Q,k O G O,k D S D,k A T M,k D B R,k F K G,k I K E,k O F F,k D S E,k M F L,k J B R,k Q F J,k Q F L,k F E F,k J Q T,k Q A E,k F R G,k M S A]), ([P D E I,P K Q R,P O R T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k Q E S,k D Q R,k A F S,k E A D,k F T B,k D T Q,k G I S,k D Q Q,k J D Q,k O G O,k O G Q,k I B J,k J D D,k D G D,k D J M,k I F Q,k O B R,k O L I,k Q F M,k D K G,k I B M,k A B F,k A F G,k E A G,k E A L,k E A M,k A B M,k K O T,k K Q B,k K R T,k E F M,k G D M,k G D R,k E I M,k M K T,k M L A,k A E K,k G B T,k G D A,k D G M,k J E B,k L D O,k D O Q,k G B K,k F S K,k D K D,k L J B,k L J A,k O L L,k G S L,k I J I,k F Q J,k J Q K,k J D I,k F A B]),
  ([N J M O,P G J K,P K Q R,P O S T,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k Q E S,k Q F O,k D Q R,k O F J,k E A D,k G J J,k M T L,k F T B,k E T M,k D Q Q,k I S T,k J B J,k J D Q,k O G O,k D S T,k B F G,k B I E,k E T J,k F K G,k I M M,k I R M,k O B R,k O F F,k D T B,k I D A,k B B D,k I S F,k M B A,k A M M,k E T F,k M F L,k I S I,k I Q G,k F A B,k Q F I,k Q F J,k M T F,k E J Q,k J E B,k D O Q,k B R F,k D F S,k B O Q,k O L O,k G B K,k G L J,k O T O]), ([P G J K,P K Q R,P O S T,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q E S,k Q F O,k Q F Q,k E A D,k M T L,k F T B,k G I S,k E T M,k I S T,k J D Q,k O G O,k B F G,k B I E,k B I K,k E T J,k F K G,k I R M,k O B R,k O F F,k I D A,k M B A,k E T E,k D L D,k M F L,k J D I,k Q F I,k Q F J,k G D R,k K M T,k E A L,k G L J,k O T O]),
  ([P K Q R,P O R T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k Q E S,k Q F O,k Q F R,k D D T,k J D B,k O F J,k E A D,k G I E,k F T B,k D T Q,k G I S,k E T M,k D A J,k F R I,k I O A,k I S T,k J D Q,k O G O,k O G Q,k D S D,k M M S,k B F E,k G F Q,k A T M,k E T J,k D J M,k I R M,k D S E,k M F L,k D K G,k K G S,k I R S,k Q F I,k Q F L,k D L K,k Q F G,k D T B,k I S Q]), ([N G J K,P D J K,N D E L,P I J O,N K Q R],[k A A G,k A A L,k A A O,k A A Q,k G F B,k D A J,k A A M,k K R O,k G F S,k I T F,k O A F]),
  ([P E I K,P A B D,P K L T,N D E F,N K Q R,P J O Q,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k O L I,k B F A,k I R M,k O B R,k G I T,k F T B,k M A D,k M B J,k E T F,k I S D,k G S D,k G K K,k G L J,k J F Q,k E S J,k E K T,k A D R,k I Q M,k Q F T,k F Q Q,k I R B,k O M D,k E G D,k I L K,k M M K]), ([P G J K,N K M O,P A B D,N E L Q,P J O Q,N K Q R,P L M T,P K L T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k O L I,k O M D,k D A A,k G T J,k I R B,k I R M,k I T K,k O B R,k A A M,k E T M,k B T T,k J G E,k E T F,k E R E,k B G D,k I L O,k E T T,k O L F,k B G B,k F S A,k M A D,k M T F,k G L J,k G K K,k B I L,k J E B,k E S J,k E S M,k O M A,k M M K,k G I K,k G R T,k K R R,k L M F,k E L E,k J I B]),
  ([P A B D,N D E F,P J O Q,P K L T,N K Q R,P M O R,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k O L I,k Q G A,k G T Q,k I K E,k I R M,k O B R,k D M Q,k E A D,k G I T,k E T M,k E T G,k E T I,k J G G,k E T F,k B G D,k J D M,k O A I,k E T T,k B G B,k I T F,k G S G,k G L J,k Q G B,k B E I,k F G A,k G E M,k Q F T,k I R G,k J G B,k L M M,k E K T,k E K K,k A I D,k J F Q,k G M I,k G S F,k F I E,k K L K,k J E B,k G G E]), ([N G J K,P D F G,P K L T,N K Q R,N J M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k I K E,k I R M,k O B R,k D A J,k F M E,k F R I,k A A M,k D A I,k D A Q,k J Q S,k K G S,k A K T,k E S R,k E T A,k I B M,k L J I,k L J J,k F S B,k I L O,k G G A,k G G B,k D G M,k J E B,k L D O,k F S K]),
  ([N E I L,P E F K,P O R T,P M O R,P J O Q,N F G I,P G I L,P K L T,P J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k B D T,k O B R,k B J I,k D M Q,k E A D,k F O A,k L J L,k F T B,k B E A,k F R I,k I K S,k E O D,k E T T,k G T J,k A F T,k J Q K,k I G E,k G O M,k I J I,k I J L,k A B R,k F L M,k F M S,k L D R,k E D M,k J D M,k J E B,k F I J,k G D B,k K F Q]), ([N B D F,P J O Q,P O R T,P K L T,N K Q R,N J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D J M,k I R M,k O B R,k D M Q,k A F G,k A F K,k E A D,k G I T,k G J J,k M T L,k F T L,k D J L,k Q G D,k D M T,k A B F,k E A G,k E A J,k E A K,k A B M,k Q G E,k I M A,k I M E,k G T J,k I M J,k M S J,k B Q D,k E I F,k G A T,k E F T,k E A Q,k G B S,k A E F,k M M I,k G S O,k I F I,k F Q K,k Q G F,k O A F,k B F D,k I B M,k I T F,k J B M,k I B S,k E E B,k E T T,k L I L,k G Q R,k Q E L,k E S J,k F F K,k I Q R,k J D M,k M T E,k G A J,k J E B,k L M M,k O A M,k G D B,k L M A,k K K T]),
  ([N L Q R,P B D F,P I L T],[k A A L,k A A O,k A A Q,k A A R,k G I T,k F T T,k O A I,k I E M,k F D O]), ([N F G L,P G I L,P I L T,P B D F,N B G J,N D F K,N G L M,P J K M],[k A A D,k A A L,k M D E,k B Q D,k F E G,k B Q B,k J Q L,k E E T,k G O M,k J F G])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P G J K,P J K M,N F L M,P F L T,P K L T,P B D F,P G L T,N D F K,N G L M,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A Q,k M D M,k M L S,k I J Q,k O B R,k M T L,k Q G J,k D M T,k B J Q,k B K I,k I E G,k F B D,k O M D,k I A M,k I A Q,k O R Q,k L D B]), ([P J K M,N M Q R,P K L T,P B D F,N F L M,N J L M,N I L M,N K Q R,N J M O,N G L M],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k M D O,k D J M,k I K E,k O B R,k D M O,k M T M,k D J L,k D Q B,k G D B,k G G E,k B R G,k I F B,k D B M,k B Q T,k D B I,k Q G K,k D A J,k F G A,k F M E,k Q G E,k D A I,k G F S,k J Q S,k F B O,k E S R,k M D I,k M D K,k L D A,k I E M,k I E S,k I A Q,k F D J,k F E G,k E R K,k O A M,k I O T,k G R O,k I O R,k J F M,k K K R,k E F D]),
  ([N G J K,N M Q R,P B D F,P K L T,N J K M,N J M O,N K Q R],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A Q,k A A R,k D A F,k G E M,k G F B,k Q G E,k I K E,k O B R,k D A J,k F T B,k G F J,k D A Q,k M T R,k F D A,k F D M,k F K E,k I E M,k Q F D,k M G A,k M G G,k F E F,k E S E,k O Q K,k E T G,k L D L,k I B M,k E D Q,k L J G,k L J L,k F F F,k E T S,k J T O,k J F I,k G Q A]), ([N D E F,N J K M,P O R T,P M O R,P J O Q,P K L T,P B D F,P M O Q,N K Q R,N I L M,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A R,k O M D,k M S A,k M S J,k O B R,k E A D,k E R L,k F T B,k A G G,k I D T,k I E G,k Q G I,k F Q S,k J B M,k I F I,k M F D,k Q F J,k F E F,k G A J,k J Q L,k J D M,k I J I,k F F K]),
  ([P L M Q,P K L T,P O R T,P J O Q,N K Q R,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k Q G G,k D D T,k O B R,k D T M,k E A D,k G J J,k D G R,k M T O,k Q G I,k G J G,k J E B,k J A L,k J B M,k B R Q,k D D E,k Q G L,k G I K,k Q G M,k I J Q,k Q G O,k J Q Q,k Q F D,k F K O,k F K E,k M L M,k J D M,k I A Q,k F O F,k L G T,k B G K,k F A I,k B G J,k I D A]), ([P D E F,N L M Q,P L M T,P M S T,N D F J,P J O Q,P B D F,N L M R,P F I T],[k A A I,k A A K,k O I Q,k I A K,k F K K,k G S S,k O J S,k G K D,k J E T,k L T L,k E T M]),
  ([P K L T,P M S T,N K Q R,P O R T,N J M O,N O Q T],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k O F F,k D M Q,k E A D,k G J J,k M T L,k Q G G,k Q G Q,k D M T,k D G Q,k E Q S,k G D A,k G J K,k G J L,k K G O,k M L A,k I K T,k J A M,k D T E,k A K M,k B S A,k O K G,k O I M,k F E G,k I O T,k M L J,k Q G R,k E R S,k Q G D,k M G D,k O J S]), ([P D F G,P I L M,P F K L,P B D F,P L M T,P F J Q,N F I L,P E F G,N K Q R,P M S T,P G J K],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k D A A,k D G M,k E O R,k D T M,k A A M,k D G O,k F T T,k B T T,k O J L,k A G J,k G I R,k I T F,k J B M,k I E B,k M M M,k O L F,k O J K,k L J S,k O J B]),
  ([P I L M,P F J K,P B D F,P L M T,P M S T,P K R T,N K Q R,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k D I A,k B O M,k I E R,k D G M,k D T M,k A A M,k D G O,k D G R,k E R L,k F T L,k Q G I,k B O L,k G G A,k G I D,k G I R,k I O Q,k D E F,k J B M,k E O R,k F D T,k M G A,k O J L,k J D K,k D D K,k A G J,k G F B,k M M M,k F E S,k M D A,k E R E,k Q G T,k F B O,k F B S,k L B L,k O I O,k G S F,k O J K,k J E Q]), ([P E F J,P E I L,P B E I,P A D F,P D F K,P M O R,P O R T,P K M Q,N B L Q,N E I M,P F J O,N K M O],[k L F T,k L G D,k O E A,k K E M,k G M T,k J G M]),
  ([N D F G,N F I L,P O R T,P B E I,P D F K,P M O R,P K M Q,N E I M,N K M O,P G K L,P E F G,N F G J],[k A A G,k A A L,k A A O,k A A Q,k A A R,k A Q R,k A Q M,k E E M,k F B G,k F B K,k D J Q,k E A B,k E A D,k G I T,k F T T,k F T D,k I G M,k L B L,k M F S,k Q F Q,k I A B,k I K S,k M Q I,k J O F,k F E R,k Q I B,k E B J,k G M T,k M K S,k O D O,k F F I,k J J S]), ([N F I L,P F J K,N D E F,N K M O,P M O R,P O R T,P B D F,N K Q R,N I L M],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k B M R,k F T R,k M D J,k E A D,k G I T,k F T T,k F T D,k G E M,k J E B,k I K S,k I T F,k J B M,k D A A,k M D A,k G A B,k G I K,k B T T,k E R E,k L M J,k M G E,k M O D,k F F A,k J R G,k J R T,k K E J,k Q I D,k I E B,k F S A,k K F J,k L M F,k M M L,k J R E,k I D S,k F Q Q,k O D O,k B T L,k G O M,k I G S,k B T J,k E S J,k L B J,k I B I,k E D R,k L I O,k J G R,k F A I]),
  ([P I L T,P G I L,N K M O,P B D F,P D F G,N E I M,P E I L,P F I L,P F J K],[k A A G,k A A K,k A A L,k A A O,k A A R,k B T L,k Q G I,k I D S,k I E M,k I B M,k D J Q,k D T M,k A A M,k B T J,k A R I,k E T O,k E T Q,k G J G,k J B M,k I E G,k F F A,k J D S,k M O F,k M F E,k M D D,k G I K]), ([P I M Q,N K M Q,P D E G,P E F K,P B G L,P M Q T,P G I M],[k A A G,k A A K,k A A Q,k M S F,k J B D,k D G Q,k I B I,k G D B,k I J T,k L D I]),
  ([P M Q R,P B G L,P L M T,P I K Q,P G I K],[k A A D,k A A G,k A A O,k A A M,k I K T,k J E B,k K G B,k M M T,k E D L,k G O R]), ([P K M Q,P B G L,P L Q T,P I K M,P G I K],[k A A D,k I J J,k M O D,k E D L,k G O S])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N G I L,P G K M,N I L M,P G J K],[k A A G,k A A O,k A A Q,k G E F,k M L S,k A A M,k M M L,k J E B,k G I K]), ([N G L M,P J K M,P I K M,P B D F,N D E F,N F G I,P F J K,P M Q T,N M Q R,P D F G],[k A A D,k A A L,k A A O,k A A R,k E R D,k M D D,k M D E,k G G I,k G I T,k B A O,k I E G,k J S G,k B A M,k M S F,k I I O,k G A B,k O A O,k L E I,k F D O,k F Q Q,k E D R,k K A G,k L E J,k G Q E,k E S J,k J I L]),
  ([N M Q R,P M Q T,P B D F,P F I L,P I K M,N D E F,N F G I,P F J K,P D F G,N K M Q],[k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k G I K,k G J K,k G I T,k A A M,k Q I L,k D D E,k I J T,k J B M,k J S O,k O A I,k F D O]), ([P M Q R,N F G I,P I K Q,P F I L,P B D F,P L M T,N I L M],[k A A G,k A A L,k A A O,k A A R,k D T M,k A A M,k G I R,k J E B,k M T G,k F D O,k F Q Q,k J S O,k Q I I]),
  ([N K M Q,N F G I,P F I L,P I K M,N D E F,P B D F,P F J K,P D F G,N M Q R,P O R T],[k A A L,k A A O,k Q I M,k G I T,k O G E]), ([P I K O,P I M Q,P O R T,P E F I,P M O R,N K M O,P B D F,P D F G,P G I L,P F I L,P F J K],[k A A G,k A A L,k A A O,k A A Q,k B B I,k E A D,k G I T,k B B G,k O A I,k O D O,k I T F,k I E M,k Q I F,k L L I,k I S L,k F E B]),
  ([P D F G,P F I L,P B D F,P O R T,P M O R,N K M O,P F J K,P I K Q,N D E F,N I L M,N J L M],[k A A B,k A A E,k A A L,k A A O,k A A Q,k A A R,k I E R,k G I T,k D F I,k E R L,k F T D,k A Q I,k O F O,k O F S,k F G A,k F G B,k B T T,k I E B,k F S A,k Q I K,k I D S,k Q I O,k Q I Q,k D F Q,k Q I R,k F D O,k F Q Q,k J S O,k Q I J]), ([P E I K,P D F I,P G J K,N D F G,P B E L,P L Q T,P B F I,P K M Q,P I K M],[k A A B,k I I E,k L M J,k A I J,k G O F,k E B I,k J E L,k I O K,k E E M]),
  ([P E F G,N M Q T,P O R T,P F G M,N E L Q,N I K O,N E I K],[k A A O,k L L F,k L F I,k M R O,k F S R]), ([P D F I,P K M Q,N D E F,P O R T,N K M O,P F K L,P F J M,N D F G,P M O R,P I M Q,P B D F,P F I L,P I O Q],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k A Q G,k D S T,k A G L,k I E O,k A R L,k I E M,k J S I,k I E Q,k E A D,k G I T,k M T L,k M T M,k F T D,k D S S,k A G K,k A R K,k O E A,k O D O,k O F S,k G E M,k O D J,k O D K,k M E J,k B M I,k Q I T,k G I O,k B T O,k E R T,k E T I,k O E B,k F D A,k A O B,k I D I,k L L O,k Q J A,k O O T,k G F S,k M I T,k O F B,k E R S,k L L L]),
  ([P A B D,P K M Q,N K M O,N E L Q,N E F K,N A E F,P E L T],[k A A K,k J I A,k G L J,k E L E,k K R R]), ([P K M Q,N I L M,N D E F,N K M O,P F I L,P O R T,P F K L,P F J M,N D F G,P M O R,P B D F,P I K Q],[k A A A,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k D O B,k D F Q,k F B D,k E A D,k G I T,k M T M,k E R L,k D G B,k G E M,k B B I,k Q J B,k A R I,k F D O,k K I M,k F F A,k O A I,k O D O,k I Q K,k I T F,k G R O,k I G O,k M A Q,k L L O,k Q J D,k E A Q,k J R D,k F G J,k M I A,k M M L,k E F K,k I O G]),
  ([P I K O,P E F G,N D F G,N K M Q,N E L Q,N I L M,P O R T],[k A A D,k A A G,k A A L,k A A O,k A A Q,k F B D,k D T M,k E A D,k G I T,k G I R,k O D O,k M T G,k I O G,k B I L,k J E B,k M M M,k G G E,k F B O,k L E G]), ([N G I L,P F G K,N K M Q,P E F G,N E L Q,P M O Q,N I L M],[k A A G,k A A O,k G E E,k G E F,k A A M,k L M R,k J E B,k L E G,k G G E]),
  ([N M Q R,P F G K,P E F G,N E L Q,N K M Q],[k A A E,k G G E,k G J K,k L E G,k B I L]), ([P E F G,N E L Q,N D F G,N K Q R,N I L M,N K M Q,P F I L,P B D F,N G I O,P O R T,P I R T],[k A A A,k A A B,k A A G,k A A O,k A A R,k F B F,k Q J F,k E A D,k G E L,k F T E,k F T L,k I O J,k B M J,k B S T,k F D O,k F T I,k O B L,k D F K,k D E F,k F B O,k I E M,k J S I,k D O E,k B O J,k J D K,k Q J I,k O E D,k Q J G,k D T F,k I K T,k J D S,k J E B,k B T R,k I G L,k D T E,k M T E,k O K E,k F D E,k O I M,k G F B,k I E R,k L K D,k I O K,k F E S,k O J R,k G O D,k E E M,k B Q S,k E B J,k J E L,k L F J,k K G A])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P M Q R,P F G J,N I L M,P B D F,P F I L,P L M T,N D F J,P M O Q],[k A A G,k A A L,k A A O,k A A R,k D T F,k D T M,k A A M,k D T E,k D T O,k G I R,k J A M,k J D S,k J E B,k B S B,k M T G,k O I M,k M E B,k O J R,k G F Q]), ([N E L Q,P F I L,P B D F,P O R T,N D E F,P F J K,N K M Q,N I L M,P M O Q,N D F G,N K Q R],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k A K R,k I E R,k D T M,k G I T,k E R L,k F T L,k E S J,k G I R,k O F O,k O G E,k B B I,k D G B,k L L J,k L M B,k G A I,k D J F,k D J E,k Q J J,k E R E,k E R F,k Q J K,k I T Q,k G G E,k G G T,k G I K,k B I L,k I Q I,k L E I,k M D M,k E R S,k D A G,k F G A,k B L R,k G F S,k O A M,k O D F,k I O R,k G R O,k I E M,k J F M,k K K R,k E F D]),
  ([N E F G,P E F M,N D E F,P M Q T,P F J K,N I K O,N I L M,P B D F,P F I L,P L M T,P M O Q,N A B E],[k A A B,k A A O,k A A R,k E R E,k E B I,k I E R,k M E B,k I G Q,k I G R,k Q J K,k G F S,k E R S,k M K B]), ([N M Q R,P F G K,P E F G,P M Q T,P B E L,N K M Q],[k A A E,k G G E,k G J K,k L E G,k I I O]),
  ([P F J K,P B D F,N D E F,P O R T,N K Q R,N K M O,P M S T,N J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k B O M,k I E R,k G D S,k D T M,k E A D,k G I T,k G J J,k M T L,k E R L,k F T L,k B O L,k F E K,k G J G,k D Q M,k O F O,k O F S,k D Q L,k Q I A,k D E L,k Q I E,k B B I,k Q I S,k B B G,k F B D,k Q J E,k O G E,k Q J L,k I D I,k I T F,k A O F,k O A I,k O A J,k E T I,k F D O,k M E A,k E T O,k J S I,k B S T,k B B J,k G O F,k F B O,k Q J M,k Q J O,k I K T,k Q J K,k K G A,k E E M,k J E L]), ([P M Q R,P B D F,P K R T,P L M T,N D E F,N K Q R,P J K Q,P E F K,P D F J],[k A A A,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k J Q L,k A A M,k I K T,k I T G,k J E B,k K G D,k L O B,k G D A,k G G B,k M T E,k J Q B,k I J L,k I I G,k M M I,k L J F,k L J L,k F R I,k F F D,k E T T,k J Q T,k J T B,k A Q R,k G Q D,k L B L,k J F I,k E D Q]),
  ([N E F G,P E I L,P B D F,P D F J,N M Q R,P J K M,P J O R,P O R T,P I J M,N D E F],[k A A A,k A A E,k A A L,k A A O,k A A Q,k A A R,k E D Q,k E R F,k G J K,k G I T,k M T M,k B L I,k D G R,k G G E,k O G E,k A R F,k M D I,k I E M,k J S I,k O D D,k O D F,k I I O,k G B K,k L E L,k K A I,k E T F,k G Q E,k J I M]), ([P F G K,P D F I,P B D F,N M Q R,P M Q T,P E F G,N K M Q],[k A A G,k A A O,k A A Q,k Q J I,k Q J O,k A A M,k J S I,k I T F,k F T T]),
  ([N I L T,N F G K,P B D F,N G I O,P G O R,P O R T,P J O R],[k A A D,k A A L,k M R G,k O D F,k B S K,k F Q K,k D A I,k I D S,k F B O]), ([P B D F,N D E F,P O R T,N K Q R,N K M O,P M S T,N J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q J Q,k G D S,k E A D,k G I T,k G J J,k B L I,k B Q D,k E O T,k F E G,k G A J,k G A S,k G A T,k O F O,k B L Q,k B Q B,k G B S,k A J Q,k A R F,k J Q L,k M T M,k D Q L,k G A I,k E R T,k A G J,k O G E,k I J O,k Q J R,k I F O,k G D B,k G J K,k D G R,k L D R,k Q J S,k Q J T,k B K S,k F S R,k Q K A,k I B M,k I E M,k Q G I,k A M M,k F T Q,k I K S,k I T F,k E T T,k I K Q,k L M G,k K E L,k K A J,k J Q B,k E E T,k G M T,k J F D]),
  ([P L Q R,N I M O,P I L T,P M Q T,P D F G,P E I M,P J O R,N M Q R,N K Q R,P E F K,P F K M,P J K M,P D F J],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k D R M,k D T G,k G J K,k A A M,k D R S,k D G R,k I O E,k I T F,k J B M,k D G T,k A T Q,k B I L,k D D E,k I B O,k K M E,k L E L,k L D I,k E I F,k E T F,k K G S,k O A M,k A E G,k F R I,k I I I,k M L S,k E B M,k B T L,k G S O,k B T J,k F R B,k G M R,k I Q S,k E M A]), ([P J O R,P D F J,P I L T,P M Q T,N M Q R,N K Q R,P F K M,P J K M,P D F G,P M O R,P O R T,N B D F,N D E F],[k A A D,k A A E,k A A K,k A A L,k A A Q,k I M D,k A F J,k G J K,k B Q B,k D G R,k E J S,k E L O,k L D R,k I B M,k K K B,k I S L,k Q K D,k G E I,k O A F,k I L K,k F Q K]),
  ([P D F J,P J K M,P M Q T,P I L T,N M Q R,N K Q R,P F K M,P D F G,P M O R,P O R T,N B D F,N D E F],[k A A B,k A A E,k A A K,k A A L,k A A O,k Q K E,k G J K,k G B S,k B Q D,k K J K,k K M E,k A G D,k I G F]), ([N K M Q,P M Q T,N M Q R,P I L T,N F G K,N B D F,N K Q R,P M O R,P O R T,N D E F],[k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k G D B,k G I K,k E J E,k G J K,k G I T,k E J J,k E R L,k F T B,k Q K F,k D G R,k A G R,k A L G,k A Q I,k E A J,k E J L,k E K T,k E T T,k F G A,k M D J,k L D T,k M L S,k L T R,k M A Q,k O M G,k B T L,k G K K,k G L J,k M D D,k B T J,k E S J,k K J A,k I Q S,k I R J,k O A O,k K L D,k F Q Q,k G M G,k K J L,k E K E]),
  ([P A B D,P K M Q,P M Q T,N F G I,P I L T,N K M O,N I L M],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G I T,k A A M,k F T D,k G T S,k J A O,k J I E,k F Q Q,k F A I,k O A I,k M A E,k M B L,k I T F,k G K K,k G L J,k E S J,k K R R,k O M K,k E L E]), ([P M Q T,P I L T,N B D F,N K M O,N M Q R,N F G K,N K Q R,P M O R,P O R T,N D E F],[k A A A,k A A E,k A A Q,k A A R,k E J E,k F S A,k Q K G,k G J K,k F T D,k I M L,k J B T,k M M L,k D G R,k J A O,k F I J,k G A J,k I L K,k A S J,k Q K I,k E A J,k E A Q,k K I Q,k I F I])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D F J,P F J K,P G L T,P G K M,P K M Q,P L Q T,N D E J],[k A A B,k A A K,k A L I,k K J K,k L B K,k I D I,k I B I,k L M F,k K I E]), ([N E L Q,P I L T,P K M Q,P A B D,N K M O,P G K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k L M F,k G I T,k A A M,k M M L,k M T M,k F T D,k F O F,k L M J,k B G K,k B G J,k G L B,k F A I,k L J O,k B G D,k G K M,k B G B,k E T I,k G L J,k O A I,k K R R,k J B M,k E L E,k L I O,k J I B,k A M G,k G R T,k E S J]),
  ([P I L T,N M Q R,N B D F,P O R T,N K M O,N F G K,N K Q R,P M O R,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F S A,k Q K J,k E A D,k G I T,k D I K,k F T D,k O G E,k M M L,k M T M,k B T L,k F O F,k G A J,k B T J,k I B R,k Q K K,k E A J,k Q K L,k B J D,k I T F,k B J B,k F I F,k O A I,k G L M,k G M I,k K S L,k E K R]), ([P K M Q,N D E Q,P G I K,P I K M,P E I K],[k A A D,k I Q O,k L K R,k E S J,k A M L]),
  ([P E L Q,P A B D,P D F I,P M O R,P O R T,P B J K,N M Q R,P I K M,P E I K,P I K Q,N I K O,P D F G,P G I L],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D S T,k J D M,k D F F,k G J K,k I S E,k G K L,k G L G,k E A B,k E A D,k G G S,k D F I,k B B D,k D J Q,k A L B,k K J G,k D T B,k I T F,k O F S,k I Q F,k F Q Q,k Q K B,k F T T,k B J D,k K J L,k E J S,k B J B,k E K E,k G L M,k Q K O,k G D B,k O G E,k K K L,k G S I,k I T B,k M A F,k J I T,k G K K,k F G O,k K J A,k I R J]), ([N D F J,P E F K,P E F G,N M Q R,P O R T,P I K M,P M O R,P D F G,P G I L,N I L T,N K Q R,P E F L,N B D F],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A R,k D S J,k O E A,k E A J,k E J M,k E J Q,k G J K,k G I T,k E J J,k F T L,k G I Q,k A A T,k B B T,k I Q F,k O D O,k A A S,k B G J,k B M G,k E J S,k G L B,k B L R,k F A L,k O D F,k B I J,k E Q R,k G L L,k A K G,k F B B,k L T I,k G K M,k E T I,k E T O,k Q K Q,k B I L,k L M J,k G D B,k O G E,k K K L,k A D I,k G L J,k J J D,k G R L,k M B E,k G T L,k G E J,k L D I,k K M A,k G K G,k F Q Q,k E S J,k L E J]),
  ([N E L M,P J K M,N I L T,P O R T,P D F J,P G I L,P M Q T,P L M Q,P E F G,P G J M,P D F K,P F K M],[k A A D,k A A K,k A A L,k A A O,k L E F,k K K L,k G I T,k F R I,k A G D,k I M E,k L E K,k I G F,k K M E,k B Q A,k G B S,k O D F,k B S L,k F L K,k B S K,k I A T,k E S M]), ([N D E L,N I L T,P O R T,P D F J,P D F G,P G I L],[k A A B,k A A D,k A A L,k A A O,k K J G,k K J K,k F Q K,k B Q D,k O D F,k G B S]),
  ([N K M Q,N M Q R,N I L T,P O R T,P D F J,P G I L,N E L M,P E F G,P D F K,P I J M],[k A A L,k A A O,k G D B,k G I K,k F Q D,k G I T,k O G E,k O D D,k Q K S,k G F K]), ([N M Q R,N F G K,P O R T,P I J M,P M O R,N K Q R,N B D F,N D E F,N K M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k E J E,k A F J,k E R F,k F S A,k Q K M,k G J K,k G I T,k M T L,k F T D,k O D O,k O F S,k B M J,k B M I,k B M T,k B K S,k E J S,k E L O,k E L Q,k F S R,k M R G,k Q K R,k Q K T,k A G D,k I D D,k I D I,k Q L A,k L M F,k M T M,k G A J,k K I E,k K J Q,k I A T,k A I B,k F L O,k Q I J]),
  ([N I L T,P G I L,P M Q R,N E G K,P D F J,N K Q R,N E I K,P O R T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k F M Q,k D T M,k E A D,k G I T,k G I D,k J E B,k O D O,k O F O,k D R E,k E T I,k D I A,k F M R,k M T E,k J S M,k G A T,k Q I I,k K I E,k F L O,k I A T]), ([N G I K,P G I L,N G M Q,P D F J,N E L M,N K Q R,P L M T,N L M Q,N F G I],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k F Q Q,k D T M,k G I T,k A A M,k D G Q,k G I R,k O A I,k F R D,k M T G,k J B M,k B F O,k B T B,k I J L,k I M I,k B E B,k J Q K,k K I Q,k B E Q,k E T T,k G A T,k L I L]),
  ([P G I K,P D F J,N K Q R,N E L M,P B D L,P L M T,P M Q R],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A M,k F T L,k I K T,k J B O,k J E B,k Q I I,k K G B,k M M T,k A I B,k J Q K,k B E O,k K J Q,k E T T,k G A T,k L I S]), ([P J K Q,N E G K,P L M T,N L M Q,N E L M,N B M Q],[k A A A,k A A D,k A A K,k A A L,k A A Q,k L K O,k K G D,k M T E,k D K J,k E T T,k J Q K,k I J L,k M M I,k M M M,k F M E,k E S R,k J Q S]),
  ([N G I L,P F J K,P L M T,N B D F,N K Q R,P D F G,N E L Q,P G K L,P E F G,N E G K,N L M O],[k A A B,k A A I,k A A K,k G E E,k F L S,k O L F,k E A J,k K I E,k K J S,k J O M,k I F T]), ([P D F J,P G I L,P M Q R,N E G K,N K Q R,P O R T,N E L M,P B D L],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k F M J,k E A D,k G I T,k F T L,k I K T,k J B O,k J E B,k O F O,k L K L,k Q L F,k Q L G,k Q L D,k Q L E,k D A L,k F O J,k I O G,k L K I,k I B R,k B A F,k A L I])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P D E L,P D F G,N K Q R,P G K L,P E F G,N B D F,P M Q R,P O R T,P G K Q],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A G D,k D T M,k E A D,k G I T,k F T L,k G I D,k G I R,k I K T,k J E B,k O F O,k K F T,k D R E,k I D E,k L K J,k L K L,k Q L G,k G A T,k Q L I,k Q L J,k E A J,k O L F,k F M R,k M T G,k G K M,k E T I]), ([N I L M,N D E M,N G M Q,P I K Q,N E M Q,N F G I,N B E L,N L M Q],[k A A D,k A A G,k A A L,k A A O,k E Q K,k D T M,k A J F,k G I R,k M T G,k E M M,k F Q Q,k L I R,k L M T,k A M J,k E S J]),
  ([P A B D,N F G I,P D F G,P L M T,P G K L,P E F G,P E F I,N G M Q,N E M Q,N K Q R,N L M Q,P E L M],[k A A G,k A A K,k A A O,k A A Q,k A A R,k B I Q,k A A T,k A A M,k F T L,k B I O,k G O D,k G L K,k Q L L,k I O Q,k O L F,k F T T,k I T F]), ([P G I L,N G M Q,N L M Q,N K Q R,P O R T,N D E L,P D F G,N B D F,P G K L,P E F G,P E F I,N E M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k F A M,k K J G,k E A D,k G I T,k B J I,k F Q K,k O F O,k F R I,k Q L M,k E A J,k K J K,k B Q D,k G A T,k G B S,k M O A,k M T E,k O A F,k I J L,k I Q R,k J B M,k J Q K,k E G B,k E T T,k G S B,k L I L]),
  ([N F G K,N B D F,N K Q R,P O R T,P I J M,P M O R,N D E F,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k E J E,k F S B,k E R F,k Q L B,k F R S,k D T M,k E A D,k G I T,k E R L,k Q L K,k G I D,k G I R,k I T G,k J B O,k J E B,k O F O,k D R E,k Q L O,k G E E,k G E I,k M M M,k I A B,k I T F,k E E K,k K R I,k O L F,k E F D,k E A J,k K J K,k G A T,k J O D,k L M G,k M M I,k F G A,k F M E,k J F R,k J G L,k G S F,k E S R,k L J I]), ([N A B D,P I L M,P L M T,P F G K,N D L Q,N B D F],[k A A E,k A A I,k A A K,k E A G,k D G K,k D G M,k G G A,k K J J,k K J R,k I D E,k I F T,k B F O,k A F Q,k E M T]),
  ([P D F G,N D E G,N K Q R,N E L Q,P L M T,P I L M,P A B D],[k A A E,k A A I,k A K T,k D G M,k O L F,k G G A]), ([P I L M,N B D F,N K Q R,P L M T,P F G K,P E F I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k I O Q,k D G M,k A A M,k D G R,k F T T,k M F S,k G G A,k I A B,k I O E,k I T F,k F M J,k Q L R,k I B D,k Q L S,k E J D,k M D A,k G F B,k J O D,k L M G,k J G G,k E T T,k L J L,k L K O,k G S F,k G L E,k J F Q,k K R O,k E K T]),
  ([N L M Q,P F G J,N B D F,N I L M,P O R T,P A B D],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A R,k M T E,k D T M,k G I T,k G I R,k O F O,k M T G,k O K O,k M E B,k O K L,k G F S,k O E O]), ([N E L Q,P G J K,P A B D,P F G J,P E F I,N B D G,P O R T,N K M O,P L M Q,P E F L],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k L L R,k M D A,k E A D,k G I T,k F T D,k M D M,k B B G,k J E B,k G K M,k G I K,k L M J,k E T I,k K I I,k O D O,k E K G,k G R O,k M A Q,k M E O,k Q J D,k L L O]),
  ([N L Q R,P I J O,P F G J],[k A A L,k A A O,k A A Q,k A A R,k G I T,k O A F,k O A I,k G F S,k M E B]), ([N D F J,P F G J,P A B D,N D E F,N K Q R,N K M O,P O R T,N B D G,P L M Q,N F I O,N B D F],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A Q L,k E R O,k A F J,k A G R,k E J L,k E J Q,k B M T,k E A D,k G I T,k D G R,k E J E,k E K T,k B L R,k E L Q,k I T Q,k Q M D,k I T F,k Q M B,k D A G,k G E M,k Q F T,k G F S,k M D J,k G L J,k O D F,k M A Q]),
  ([N E L Q,P F G J,P E F I,P A B D,N I L M,P F G K,N K M O,N K Q R,P O R T,N B D G,P L M Q,P E F L],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k B I L,k Q M B,k A F L,k E A D,k G I T,k D A J,k G E M,k J E B,k I T Q,k G F S,k L E L,k M T M,k E K K,k E M F,k G G E,k K K O,k L D S,k M D I,k G L J,k G K M,k M A Q,k E T F,k O D F]), ([N D F G,P A B D,P O R T,N K M O,P F G K,N K Q R,N D E F,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A F J,k A G I,k E J D,k E A D,k G I T,k B J K,k E J J,k E R L,k I T Q,k O F O,k B S S,k Q L T,k G E L,k Q M A,k I L T,k B M T,k Q M E,k E L Q,k Q M F,k B F T,k G L G,k I T F,k G K Q,k K J K,k K J O,k F I F,k Q M D,k G A J,k E K O,k E T F,k M T M,k J J A,k L E L,k O G E,k G S I]),
  ([N K M Q,N M Q R,P D F G,P L Q T,P E F G,P F G K],[k A A E,k A A K,k G G E,k Q J I,k D B G,k I D I,k K J J]), ([P K M Q,P D F G,P F G K,P A B D,P L Q T,P E F G,N K M O],[k A A A,k A A B,k A A K,k A A Q,k A A R,k M T M,k F T D,k G E M,k D A A,k B T T,k K J J,k L B L,k G L G,k G K M,k L M J,k K I F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P A B D,P F G K,N K Q R,P O R T,N B D F,N K M O,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q M G,k D T M,k E A D,k G I T,k M T L,k B J J,k E R L,k F T L,k G I R,k O F O,k O F S,k B A A,k Q L T,k G K E,k A K T,k Q M J,k Q M I,k J E B,k F M S,k G E F,k M T G,k G K M,k K J G,k E T I,k G L E,k L K L]), ([P M Q R,N E L M,P O R T,P D F G,N B D F,P E G K,N F M O,N I L M,P F G K],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k D T F,k D T M,k E A B,k E A D,k G I T,k B J K,k D T E,k G I R,k Q F S,k I O F,k J D S,k J E B,k O F O,k B D R,k F T L,k K T M,k F T R,k G E F,k M T G,k O I M,k L K L,k I A T,k O K R,k A K T,k M R L,k L F I,k F S R]),
  ([P G K L,N E L Q,P O R T,P D F J,N J M O,P F G K,P D F G,N K M O,N M Q R,P E G K],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k I E B,k G J K,k I B D,k E A D,k G I T,k B J J,k F T D,k A F K,k B I L,k A K T,k O G B,k K I A,k L B L,k L E E,k Q J I,k D S S,k L L O,k L M J,k M T M,k K I F,k G E M,k A F S,k I B M,k I L L,k I F R,k O D J,k O D K,k O D O,k F R M,k G D F,k K Q A,k O E B,k G B S,k M O R,k O F B,k E S M,k L M E]), ([P D E L,P D F J,P O R T,N K M O,N J M O,P F G K,P D F G,P E G K,N B D F,N F M O,N I L M],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k G I T,k M T L,k O F O,k O F S,k I D E,k I D I,k Q M L,k Q M M,k B T T,k D B G,k D A A,k G G E,k G E M,k M T M]),
  ([N D E F,N K M O,P O R T,N J M O,N K Q R,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k Q K B,k G D S,k E A D,k G I T,k G J J,k E R L,k O F O,k Q L Q,k B J J,k Q L T,k Q M K,k E A G,k E A J,k E A L,k K I A,k I M F,k B A L,k Q M O,k K J G,k K J J,k K J K,k G E F,k D B G,k G A J,k J E B,k M T M,k G G E]), ([P F G K,P J K M,P D E F,P E K M,P L M Q,P O R T,P G K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D D T,k E A D,k G I T,k D G R,k M T O,k I T Q,k M D I,k M D K,k I A I,k I A M,k F K F,k F K Q,k O A I,k O D O,k I K S,k J A L,k B O G,k A K K,k B R Q,k B O E,k K A O,k K A Q,k I A Q,k L D A,k L D B,k E S R,k E T T,k J Q O,k J Q F,k F M E,k M D M]),
  ([N D F G,P J K M,P L M Q,P O R T,P D E F,N F G K],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k F B O,k F B D,k D T M,k E A D,k G I T,k D A I,k B J L,k G I R,k J E B,k M S B,k M S M,k M S S,k D A J,k M O O,k M M M,k B K B,k B K G,k D G E,k B L D,k B L F,k I T J,k I A Q,k I A S,k B S T,k F L F,k O A I,k O D O,k J A L,k I I T,k B R O,k J Q F,k L D B,k E T T]), ([N E F I,P J K M,P D E F,P D F G,P L M Q,P O R T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k F K K,k A F K,k E A D,k G I T,k B L I,k F K F,k B B A,k O A I,k O D O,k F K Q,k J B M,k I E M,k D D E,k A Q F,k M D E,k F J J,k I A F]),
  ([N M Q R,N K M Q,N K Q R,P O R T,P D E F],[k A A A,k A A E,k A A K,k A A L,k A A O,k A A Q,k D O R,k F Q A,k G G E,k G I K,k G J K,k G I T,k D G R,k Q M R,k D O J,k Q M S,k Q M T,k I A I,k F T Q,k M D J,k I K Q,k F K Q,k K A S,k J Q R]), ([P E F I,N F G K,P L M T,P F K L,N L M O,P M S T,P D E F,P D F G],[k A A I,k A A K,k A F K,k I A I,k O I T,k O J L,k I A E,k F Q T]),
  ([P D F G,P I L M,P L M T,P F K L,N L M O,P M S T,P D E F,P G K L],[k A A I,k A A K,k A K Q,k A F K,k A F O,k I E B,k A G F,k Q O B,k F K K,k I J B,k O J M,k A J K,k E Q F]), ([N E F I,N L M Q,P D E F,N K Q R,P M S T,P L M T,N L M R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k O I Q,k G J K,k F K K,k A F K,k D T M,k G I T,k A A M,k B L I,k F K F,k G S S,k I J B,k M L I,k M L R,k O J M,k D T O,k G I R,k J A M,k O A I,k J Q I,k J R O,k I A S,k F L S,k M M M,k J A L,k Q G R,k L I D,k J O Q,k G F Q,k E S R,k K O A,k O J J,k E A Q,k G K D,k J E T,k L T L,k E T M]),
  ([P J K Q,N I M Q,P D E F,N F I M,N B M Q],[k A A A,k A A K,k A A L,k M G I,k K G D,k F K Q,k J Q R]), ([P M Q R,P M S T,P L M T,P K R T,N K Q R,P D E F,P M O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k D T F,k A F K,k D T M,k A A M,k D T E,k A F I,k G I D,k I K T,k J A M,k J D S,k J E B,k B S B,k D R E,k G D A,k G G B,k O I Q,k O I M,k D I A,k Q O D,k Q O E,k D G T,k A I L,k A L F,k G J T,k I A I,k I A J,k J O L,k I I G,k I B O,k Q O F,k I F T,k F I M,k G F B,k K J T,k L B Q,k M D A,k E A Q,k O I S]),
  ([N J M O,P O R T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q E S,k Q F S,k E A D,k G I T,k G J J,k G J I,k D Q M,k O F O,k D S T,k D Q L,k D T B,k Q G S,k O G K,k Q M Q,k Q O G,k Q O A,k M T M,k G A J,k G E M,k B O M,k D A A,k B O L,k B T T,k I A O,k F L A,k M G E,k I A I,k F K F,k L B G,k O A I,k O D O,k I K S,k J A L,k J B M,k B O G,k K F B,k M F E,k B O E,k I A F,k I A Q,k F J J,k L G T,k F A I,k J R O,k G O K,k J G Q,k E D T,k I B D,k F M I,k M I A,k M M L,k E B T,k I I T]), ([P F G I,P G I L,P I L T,P D E F,N D J M,N F G K,N K Q R,N E F L,N F L Q,N F G J],[k A A D,k A A K,k A A L,k G S O,k I I T,k J Q F,k E T T,k L G S,k F I M,k J R M,k E B B,k G K D,k J E J,k L T K,k E S J])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P G I L,N F G K,N E J M,P I L T,N G I K,N K Q R,N D J M,P F J K,N G L Q,P D E F,N E F L,N F L Q],[k A A B,k A A D,k A A K,k B T L,k B K E,k A F K,k B T J,k Q O J,k F B D,k F J J,k I E G,k G J S,k M F A,k E B B,k F I M,k F O J,k J S A,k I B R,k G O M,k E E F,k J E G]), ([N F G K,N E F I,N E J M,P I L T,N G I K,N K Q R,N D J M,N G L Q,P D E F,N F L Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k F K K,k A F K,k D T M,k B L I,k B O G,k I E M,k G I R,k B B A,k B O E,k F K Q,k I A Q,k Q O K,k F F O,k M M M,k A Q B,k F B O]),
  ([N J K Q,P E G I,P I L T,N E J M,N G J M,P F G J,N E F I,N K Q R],[k A A B,k A A I,k A A K,k A A R,k F O J,k G F B,k F K K,k I B R,k I J A,k L B G,k E E F,k E S L,k J E E,k J O Q,k G O K]), ([N G I L,P I L T,P G M O,N B I J,N E F L,N F L Q,N B L Q,N E J M,N E F I,N K Q R,N D F G,P J M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k E S D,k F L E,k F K K,k F L S,k A A M,k M M J,k M M O,k B L I,k J Q R,k I O E,k F B J,k D L E,k F K A,k F K Q,k Q O M,k D J O,k K T K,k K E T,k L G S,k M G R,k E T S,k F M D,k A M M,k J Q O,k I B M,k O R B]),
  ([P J K Q,P G I L,N F L Q,P I L T,N B F G,N E I J,N E F L],[k A A D,k A A K,k A A L,k L G S,k B S F,k E T T,k A M Q,k J Q F,k I B M,k M G R,k B D T,k F M E,k B E K]), ([N E F I,P D E F,P J M O,N K Q R,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k F K K,k A F K,k D J Q,k D T M,k E A D,k G I T,k B B E,k F K E,k F K F,k L B I,k G I D,k G I R,k D O I,k F L D,k J D M,k I K K,k J A S,k O A I,k O D O,k D O O,k B R I,k F Q I,k G G O,k A K F,k I K S,k J A L,k J B M,k B O G,k A K L,k K D K,k B R S,k B O E,k K B G,k I A Q,k L E R,k A O M,k F O M,k Q O L,k A Q Q,k B J J,k Q O O,k G S O,k I I T,k Q O Q,k F I M,k F O J,k G F B,k I B R,k L B G,k E E F,k O R T,k G O K,k J R R,k E B B,k G K D,k J E J,k L T K,k E S J]),
  ([P G I L,P A D E,P D E F,P B G I,P I L T,N F I L],[k A A I,k G O M,k B J Q,k F K K,k J E G,k B J S,k B A D]), ([N J K Q,P D E F,P J M Q,P B G I,P I L T,N F I L,N E J M,N K Q R],[k A A B,k A A E,k A A I,k A A K,k A A Q,k F O J,k G F B,k O E G,k I B R,k M D A,k G J K,k E E F,k F A B,k D G R,k Q O S,k F Q S,k M M A,k G Q G,k F J K]),
  ([P D E F,N K Q R,P O R T,P J M O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q O R,k D J O,k D J Q,k D T M,k E A D,k G I T,k I A I,k I A K,k J O R,k Q F D,k G I D,k D O I,k F T T,k M E I,k M L K,k D O O,k O G M,k I K S,k G B K,k G B L,k A K L,k K B S,k K B D,k L O I,k F L I,k M K S,k Q O T,k K F L,k M G A,k J Q R,k F K O]), ([P E J K,N E J M,P J M O,P I L T,P F G J,N F I L,P J K Q],[k A A A,k A A G,k A A I,k A A K,k A A O,k A A Q,k B G M,k D T M,k A A M,k F T T,k L J L,k M G A,k D T O,k I K S,k I T F,k I B M,k F E F,k K E L,k L M G,k E B O,k E T E,k K G S,k G M T,k M T Q,k J Q B,k G G L,k E J F,k M E G]),
  ([N D F G,N E I L,N D E F,N B I J,N F I L,P J M O,N F J K,N A B D,N G Q R],[k A A G,k A A I,k A A L,k A A O,k A A Q,k E A G,k F D E,k D J O,k D T M,k A A M,k L J E,k G A K,k D T O,k E R G,k J E A,k M E G,k G G L,k M G G,k M T Q,k E S E,k J T M,k L J G,k F F F]), ([N E J K,N G I L,N D E F,N F I L,P J M O,N G Q R,P I L T,P J K Q],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k B F A,k J D B,k D J O,k E O D,k E T T,k F O I,k A A M,k F T T,k M G A,k M M I,k B F B,k D J S,k A F T,k D Q I,k I A B,k I K S,k F M D,k F R G,k A M Q,k J D T,k J O D,k K E A,k K F L,k I B M,k J G G,k J Q S,k Q Q D,k J Q T,k K L M,k E A L,k F S K,k K Q F,k L J J,k G D M,k E T A,k M M O]),
  ([N G I L,N F I L,P I L T,P J M O,P O R T,P J K Q,N D E F,N J Q R],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D J O,k E A D,k F T T,k M G A,k M M I,k I K S,k I T F,k F E F,k F R G,k L M G,k M F R,k D B E,k D B D,k Q Q E,k K E L,k L J L,k Q Q B,k I B M,k I S R,k K G S,k G G O,k M E G,k E E O,k E J F,k J F D,k J Q B,k G M T]), ([N A B D,N G I O,P F M O,P G I L,P I L T,N B D F,N D G J],[k E A L,k E A Q,k K O M,k I F I]),
  ([P E J K,N E L Q,P J K Q,N E G J,P F M O,P G I L,P I L T,N D G J,P D F J,P I O R,P O R T,N G L Q],[k A A D,k A A K,k A A L,k A A O,k A A Q,k B T L,k L I L,k E A B,k L J L,k B T J,k Q O I,k B G D,k I B I,k D J O,k B G B,k E S J,k G R T,k I G S,k I R A,k J Q A,k Q Q G,k G L J,k J F O,k K R O,k E K S]), ([N F I L,P J K Q,N D E F,P I L T,P O R T,P J M O,N J Q R],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q Q F,k B O A,k D J O,k E A D,k F T T,k M G A,k B J Q,k B S F,k G A I,k I K S,k I O E,k I T F,k J B M,k F E F,k B J S,k B K J,k F Q J,k F R G,k J D I,k K F I,k K T G,k L M D,k G D R,k Q Q I,k E T S,k L G B,k J Q K,k E D S,k G O M,k J F F])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N E J K,N D E I],[k A A A,k A A L,k B F A,k E T T,k K I J,k A M M]), ([N B D F,N A B D,P F M O,P G I L,P I L T,P O R T,P O S T,P J K Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A G,k E A J,k E A K,k E A L,k Q O I,k D E I,k A F K,k E A D,k G I T,k B L I,k I L K,k I M G,k K Q F,k D J O,k J D K,k I M E,k B J F,k F Q J,k D S Q,k K I T,k Q Q J,k B M G,k F R G,k B B G,k G A I,k I B M,k K M M,k Q Q K,k B G I,k B G G,k I D O,k K Q J,k G B L,k O A E,k I O E,k I T F,k J B M,k K T G,k L M D,k Q Q I]),
  ([N A B D,P F M O,P I L T,P G I L,P J K Q,P O R T,P O S T],[k A A A,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k B T L,k Q E S,k Q F S,k Q O I,k Q Q L,k D E I,k D I E,k E A D,k B L I,k B T J,k D J O,k Q Q A,k Q G I,k D J D,k J D K,k E R K,k I O E,k I T F,k J A L,k J B M,k Q Q J,k K T J,k L L J,k G R O,k I E M,k I G O,k A R D,k E E Q,k F D I,k F E F,k J D I,k L L K,k M F A,k G G O,k G R E,k K O I,k F B D,k E A R,k I O G,k J O T,k E F J,k F F T,k M G R]), ([P L Q R,P A B D,P J K Q,P I L T,P F I L,N A E F,N D E L],[k A A A,k A A B,k A A G,k A A L,k A A O,k D D T,k A A M,k B L K,k I K S,k I T F,k K F L,k K R O,k E K T,k A I D,k J F L,k G M I,k L L K,k A R K,k F E G,k A R Q]),
  ([P A B D,P J K Q,P I L T,P J M O,P F I L,N A E F,P E L T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k D E I,k G L J,k G I T,k D E M,k K J O,k Q Q O,k F I F,k O A I,k O E I,k G M I,k M E E,k D S R,k E K M,k D S Q,k O A E,k G B L]), ([N L Q R,P J K Q,P I L T,P O R T,P O S T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q G I,k Q O I,k F O A,k F T T,k G E I,k M T L,k B L I,k A F G,k D J Q,k B G D,k E L K,k O F I,k B G B,k G R O,k G D R,k Q Q Q,k Q Q L]),
  ([P J K Q,P I L T,P O R T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q E S,k Q F S,k Q O I,k Q Q R,k D E I,k D I E,k E A D,k B L I,k D J O,k Q Q A,k D J D,k I O E,k I T F,k J A L,k J D K,k E R K,k K T J,k L M G,k E S D,k Q Q J,k L L J,k B B G,k G R O,k I G O,k M A Q,k I B M,k Q Q Q,k E T E,k J D I,k G D R,k G G O,k Q Q M,k M M I,k F F T,k F R G,k K G S,k E A G,k I E M,k A R D,k K O I,k F E F,k E A R,k L L K,k J O T]), ([N D F I,N B E F,P I L T,P E I L,P G J K,P D J K,N G J M,N A B D,N E L O,P D G I,P J M O,N F I O],[k A A B,k A A L,k A A R,k A Q B,k K O J,k D J Q,k F D M,k F B J,k E B B,k L G M,k I O K,k J R J,k E B I,k G M T]),
  ([P F I L,P F G I,N B L Q,P F M O,N A B D,P I K Q,P O R T,N G J M,P F J K,P G J K,P I L T,P D J K,N E L O,P D G I,P J M O,N F I O,P E F L,P E F I],[k A A B,k A A K,k A A L,k A A O,k B B G,k I G O,k G I T,k I B M,k Q Q T,k I E M,k E A G,k E A J,k E A L,k I L L,k K I G,k E G O,k I S D,k J E K,k K Q B,k K D R]), ([P D F J,N D I K,P F M O,N A B D,P O R T,P F J K,N D E I],[k A A B,k A A L,k A A O,k K I G,k I E R,k G I T,k E A L,k I S D,k K Q B]),
  ([N G I L,N A B D,P I L T,P F M O,P O R T,P F J K,P G J K,P I K Q,N B L Q,N D E F,P J M O,P D J K,N E L O,N F I O],[k A A B,k A A I,k A A K,k E R O,k K I T,k K J D,k M B Q,k M M A,k Q R A,k M D A,k M E I,k E G O,k F B J,k E R R,k J E K,k L B M,k K D R,k I B M,k A L S,k Q R B,k E S L,k E A J,k E E R,k I G T,k J O O,k J E D,k G M T]), ([N F G I,P E I L,P I L T,P D J K,P O R T,P G I L,P I K Q,N E L Q,N A B D,P F J K,N D F M,N D F J,N D E F,P J M O,N G L O],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k B T L,k E A L,k E O G,k F B D,k F Q J,k I B M,k D J Q,k D T M,k B T J,k A G E,k G G K,k I E G,k I F I,k B I S,k M D S,k L G L,k A R R,k E E R,k E R R,k E E B,k E B B,k L B K,k G Q R,k E S J,k I G S,k L L T,k J E D,k F F K,k G M T,k L G M,k J R J]),
  ([P E I L,N D F M,N A B D,P I L T,P J M O,P O R T,P G M O,P G I L,N D E F,P I K Q,N E L Q,P F J K,P D J K,N D F J,N G L O],[k A A G,k A A L,k A A O,k A A R,k E A L,k Q R E,k D T M,k E A B,k G I T,k E R L,k B J S,k I O G,k G I R,k Q F S,k Q Q S,k B J Q,k E R E,k E R G,k D G B,k G F B,k G R O,k I E M,k I G O,k M E D,k L L J,k K I M,k E B I,k I S D,k O S I,k G M T,k J R J]), ([N D F J,N A B D,N D E F,P J M O,P I L T,P O R T,P G M O,P G I L,P I K Q,N E L Q,P F J K,P D J K,N G L O,N B L O,P F M O],[k A A B,k A A I,k E A J,k K I T,k K B J,k Q R F,k B B G,k L B M,k M E I,k E R R]),
  ([N A B D,N E L Q,P I K Q,P O R T,P F J K,P I L T,N D E J,N D E F,P J M O,P G M O,P D J K,N G L O,P F M O,P G J K,N B L Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k D J Q,k D T M,k E R L,k G G K,k G I R,k A K L,k B I S,k D G B,k L L J,k Q R D,k B T L,k Q R G,k B T J,k A L I,k I E R,k L B K,k L B M,k E A G,k I B I,k I B M,k I L K,k E S J,k K I G,k L L T,k L G M,k F Q O]), ([P D F J,P A B D,P I L T,P F J K,N D E J],[k A A B,k A A K,k A L I,k K J K,k L B M,k G L J,k B G D,k B G B])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N B D F,N D E L,P I L T,N D E F,N F I O,N B D J,P G J K,P A B D,P E F L,N G L O,N E L Q,P J M O,N D F J],[k A A B,k A A D,k A A G,k A A I,k A A O,k E J K,k E R O,k E J O,k K J M,k B M T,k D T M,k M D S,k M E I,k G A G,k G D L,k B A M,k G R F,k G R O,k B I S,k A M G,k O S I,k L G J,k E S J,k E E M,k B A G,k L M B,k E S L,k M D Q,k M M A,k I L K]), ([P F J M,N D G J,P I L T,N D E F,N F I O,N B D J,P J M O,P G J K,P A B D,P B D F,N G L O],[k A A D,k A A I,k E R O,k M D S,k M E I,k G L Q,k G R O,k F B D,k O S I,k E F J,k F B J,k I O G,k M M A]),
  ([N G I L,N F G J,P A B D,P B D F,P J M O],[k A A I,k F Q T,k M M A,k G L O,k F B J]), ([N D E L,P A B D,P I L T,P J M O,N D E F,N F I O,N B D J,P G J K,P F J K,N G L O,P E F L,N E L Q,N D F J],[k A A B,k A A D,k Q R K,k K J M,k Q R L,k E R R,k G R Q,k L B K,k O S I,k A M G,k B A J,k Q R M,k E S J,k I O G,k G R T,k F B D,k J E I]),
  ([P L Q R,P I L T,N D E F,P J M O,P G J K,P F J K,N D E J,P D J K,P I K Q,P O R T,P G M O,P F M O],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k K I T,k D T M,k E A D,k E R L,k G I D,k G I R,k I K S,k I T F,k J B M,k D G B,k D D K,k L L J,k Q R I,k G M J,k Q R J,k Q R O,k G L J,k B G B,k M A Q,k B G D,k M E I,k L B M,k E R R]), ([P I L T,P O R T,P O S T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q F S,k Q O I,k Q Q S,k G I T,k B L I,k F T L,k Q Q A,k F I M,k F O J,k G A T,k G F B,k O E F,k E R K,k I B R,k D S R,k G D R,k G G O,k D S Q,k Q R Q,k F T T,k G E I,k O A I,k G R O,k M E D,k M E E,k E F L,k G B L,k I O G,k O A E,k F Q J]),
  ([P I J M,N D L O,P D I K,N A B D,P J M R,P J M O,P I K Q],[k A A G,k A A O,k A A Q,k K Q S,k A A M,k O A E,k E A T,k I K S,k K D R]), ([P G J K,N E L Q,P E G J,P I K Q,P D I K,N A B D,P F G I,N G J M,P E F G],[k A A B,k A A G,k A A O,k L M D,k I O K,k A A M,k E G O,k J E K,k I F S,k K D R,k O E R,k I K S,k F R R,k L S A]),
  ([P G I L,P D F M,N I L T,P O R T,N K Q R,N A B D,P J M O,P D F J,P D F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q Q A,k Q K T,k O B R,k D J Q,k E A B,k G I E,k G I T,k M T L,k F T L,k A G D,k O G K,k O G L,k O D O,k O F S,k I G G,k G D R,k G G O,k D S Q,k B M J,k M E E,k I D I,k K Q B,k K Q Q,k G A I,k G B L,k E R G,k Q R S,k B S I,k E I Q,k F L J,k F Q J,k B S G,k G T I,k I A T,k B S T,k E S L,k Q R T,k D A G,k G F B,k G F S,k L M G,k O D F,k E M I,k K O R,k A F Q,k I F O]), ([N A B D,N B D F,P J M O,N I L T,P O R T,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A B F,k E A G,k E A J,k E A L,k O B R,k A F G,k D J Q,k D T M,k E A D,k G I T,k F T L,k Q S A,k A B M,k O G K,k G I D,k O D O,k F Q T,k G E I,k M M A,k M R G,k G D R,k G G O,k I K S,k I O E,k I T F,k F M L,k K Q B,k M E D,k A K L,k K D R,k E F L,k K B E,k E A T,k E S L,k K T J,k Q R T,k G F B]),
  ([N E I J,P E G L,P O R T,N I L T,P A B D,P E F G,N I J O,N I J M],[k A A K,k A A O,k E T F,k L F F,k G K M,k F S R,k B D T,k M R G]), ([P E L Q,P D F J,N I L T,P O R T,P D F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k E A D,k G I T,k M T L,k I T F,k O F S,k G E I,k I D I,k Q K T]),
  ([P J K Q,P G I L,P O R T,N I L T,P A B D,P E F G,P I M O,P E F J,N E L Q],[k A A A,k A A D,k A A L,k A A O,k L L K,k L M G,k B Q D,k G B S,k O D F,k D E O,k F L K,k Q S D,k B E A]), ([P G I L,P D F J,P O R T,P A B D,P E F J,N K Q R,N I L T,P E F G,P I M O,P D F G],[k A A B,k A A K,k A A L,k A A O,k A A R,k Q K T,k Q S E,k G I T,k F T L,k G L J,k Q S F,k O D O,k M B M,k G A T,k L B M,k L B R,k Q E M,k G L B,k O E O,k K M S,k G B S]),
  ([N B D F,P O R T,N I L T,N K Q R,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k Q S B,k O B R,k A F G,k D J Q,k D T M,k G I T,k O G K,k G I D,k O D O,k G G O,k G I I,k B M J,k M E E,k M E D,k G A I,k E J O,k E L M,k E J F,k E L J,k Q S E,k Q S G,k B I S,k M R G,k F S R,k K O D,k L F I,k G L J,k G K L,k M B F,k K M K]), ([P A B D,P B D F,N I L T,P O R T],[k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k D T M,k E A D,k G I T,k G I D,k O D O,k F D O,k G L S,k F T T,k M K S,k I A B,k F F I,k A F F,k J J T])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N G I L,N E L Q,N K Q R,P J M O,N I L T,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k B T M,k M R G,k Q Q A,k Q S I,k O B R,k G E G,k M M A,k D J Q,k E A D,k G I T,k G E I,k F T L,k F G S,k F S R,k Q S J,k O G K,k M S B,k O D O,k I K S,k G D R,k G G O,k A S T,k A K L,k M E D,k K B I,k K B J,k E R G,k F B J,k A Q T,k L F I,k I O K,k E A R,k K E I,k A S M,k G F B,k J Q D,k L M G]), ([N D F G,N E L Q,N I L T,P O R T,N K Q R,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k Q Q A,k O B R,k F B D,k D J Q,k D T M,k G I T,k F T L,k A K R,k O G K,k G I D,k O D O,k E S J,k G G O,k B I S,k M E A,k L L T,k M E D,k B S T,k M L T,k E R G,k F B O,k F B J,k L L E,k I O K,k L G I,k G F B,k G F S,k L M G,k O B S,k O D F,k M R L,k L F F,k F D D]),
  ([N E L Q,P O R T,N I L T,N K Q R,P J M O],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k Q Q A,k Q S I,k Q S K,k Q S L,k G I T,k F T L,k I D S,k O D O,k F Q K,k B M J,k F Q Q,k M E E,k O D F,k B M I,k G A I,k L L T,k E R R,k G B S,k E S J,k B Q A,k L E S,k L B K,k M S G,k I B I]), ([P O R T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q F S,k Q O I,k Q R R,k E A D,k G I T,k M T L,k D J Q,k O B R,k Q S I,k Q S M,k O D O,k O F S,k D O I,k O G K,k I T F,k F D O,k M E E,k I D I,k L T E,k O G M,k G G O,k F T T,k G E I,k A O F,k G B L,k M E D,k J S I,k O A E,k G O F,k E T E,k F Q J,k I I B,k I D S,k J E L,k E E O]),
  ([P J M O,N D F G,P L Q T,P E L Q,N O R T,N J L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k I D I,k D J Q,k G J A,k A A M,k B F T,k D O I,k I T F,k B G A,k F T T,k O A G,k O A I,k O E I,k A O F,k F D M,k M E E,k G G O,k O I G,k M E D,k G B L,k E E O,k E J F,k O A E,k J S I,k E T E,k G O F,k I I B,k J E L]), ([N B E I,P B E L,P F G K,P K O S,P O S T,N I L M,N K M O,N K Q R,N D F G,N A B E,P D F I,P E F I],[k A A A,k A A B,k E B M,k J E L,k A I L,k E E M,k E B I,k I O K,k G E M,k G F B,k I R O,k L E L,k M T E,k O G F,k I I O]),
  ([P B E L,P M O S,P O S T,N K Q R,N D F G,P E L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F B D,k I I Q,k D S R,k G I T,k A A M,k M T L,k F T L,k F I F,k F T T,k O A I,k O F I,k E I B,k F D O,k F K F,k F T J,k M E A,k F T D,k I A I,k O F Q,k O F T,k B S T,k G S S,k G O F,k I D I,k F B O,k A O B,k Q S R,k E T I,k I I B,k I I E,k K G A,k E T F,k O G F,k I K T,k Q M D,k Q J O,k E R E]), ([N D F G,P E L Q,P O S T,N I L T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q S O,k O B R,k G I T,k A A M,k M T L,k I T F,k O G O,k E Q L,k F I F,k F T T,k G E I,k O A I,k F T L,k B M J,k F D O,k F T J,k D E F,k A Q D,k O F Q,k O F T,k D E M,k D I A,k I D I,k Q S Q,k A O B,k K J O,k G J J,k E T I,k O F I,k F T D,k O G D,k D T B,k I S A,k D O L,k Q S S,k A J F,k J S I,k J S K,k E A G,k E J D,k M E B,k Q M D,k E K G,k B L R,k E K O,k E M J,k K J M,k E J Q,k J J A,k G E M,k O K O,k I R O,k L E L,k O G F,k G S I]),
  ([P A B D,P L M Q,P F I L,P D F I,P M O S,P O S T,N D E L,P D J K,P K O S,P G I K,P I K M,P E I K,P E Q T],[k A A D,k A A E,k A A G,k A A K,k A A O,k D F F,k G L M,k A A M,k K J L,k Q K O,k J E B,k E K E,k O G F,k G I K,k K K Q,k G S I,k I T D,k M A F,k J I T,k G K K,k F G O,k K J A,k I R J]), ([P L M Q,N D E F,N F G I,P I K M,P F J K,P F I L,P D F G,P K O S,P O S T,P G I K,P D F I,P M O S,N D E L,P D J K,P E I K,P E Q T],[k A A A,k A A B,k A A G,k A A O,k A A Q,k Q T A,k K J K,k A A M,k M T L,k E A J,k J E B,k O F T,k J S O,k Q I J,k O G F,k Q I M]),
  ([P E L Q,N I L T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k Q S T,k O B R,k G I T,k A A M,k M T L,k I T F,k O G O,k F I F,k F T T,k G E I,k G G D,k O A I,k F T L,k B M J,k F D O,k F K F,k F T J,k B M I,k I A I,k O F Q,k O F T,k D I A,k B J D,k I D I,k B J B,k A O B,k K J G,k E T I,k B A D,k F Q J,k F Q K,k F Q Q,k O A E,k O A F,k F J B,k G B S,k A T F,k B Q A,k K J K,k F E M,k M E E,k G J J,k O F I,k F T D,k O G D,k D T B,k I S A,k D O L,k Q T B,k B I M,k G G T,k I T G,k J B O,k Q I O,k Q L M,k E A J]), ([N D E L,N L M Q,N I L T,P D F J,N E L Q],[k A A A,k A A B,k A A G,k A A O,k F A O,k K J K,k O B R,k A A M,k O G O,k O G S,k G A T,k D I A,k M T E]),
  ([P L M T,N L M Q,P D F J,P O S T,N B D F,N I L T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k D I A,k Q T D,k O B R,k D T M,k A A M,k M T E,k O K O,k Q T E,k D T O,k G I R,k O G O,k E A G,k A G D,k I D E,k M T G,k D K M,k F O J,k F T L,k O K Q,k I B R,k L K L,k O E Q,k A L I,k F A E,k L F J,k L K Q,k G B Q]), ([N L M T,P O S T],[k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k O F Q,k G I T,k A A M,k F T J,k O G S,k O A I]),
  ([P I L M,P D F J,N K Q R,P L M T,N L M Q,N E L M,N B D F],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k B F O,k F Q D,k D G K,k A F G,k A A M,k B F Q,k E M T,k E L L,k I K T,k A F Q,k Q L T,k I F T,k F S B,k K J S,k L J I,k G A T,k Q L G]), ([P D F J,N B D F,N L M Q,N K Q R,N E L M,P O S T],[k A A G,k A A K,k A A L,k A A O,k A A R,k Q T G,k D T M,k F T L,k Q T F,k Q T I,k G I R,k L K L,k F M S,k M T G,k I B M,k E T I])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N B D F,N K Q R,N L M Q,N E L Q,N E L M,P O S T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k E O F,k F A M,k Q T G,k Q T J,k G G B,k A F G,k D T M,k F T L,k E A J,k E J Q,k A I R,k D T O,k G I D,k G I R,k L K L,k G L J,k D R E,k M A S,k M G K,k G F Q,k M E Q,k E J D,k E L G,k O L F,k F M R,k M T G,k G K M,k E T I]), ([N I L M,P B D F,N L M Q,N E L M,P L M T,N K Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F M S,k F T R,k G E F,k G G T,k G I A,k O I Q,k M T E,k D T M,k A A M,k D G Q,k F T L,k D T E,k E R L,k G A T,k G I R,k O I E,k J A M,k L K L,k Q I O,k I E R,k M T G,k B S B,k B A A,k I D S,k Q J K,k E T I,k O I M,k E R E,k I B M,k L R L,k L K D,k O E D,k F D E,k B T R]),
  ([N D E F,P F J K,P B D F,P F K L,P L M T,P I L M,N I M Q,N L M O,N K Q R,N L M R,P G K L,P M S T,N E L M,N F M Q],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k D I A,k B F O,k E S F,k D T M,k A A M,k E R L,k Q G I,k B F Q,k B B K,k G I R,k I O Q,k J B M,k L B M,k M G I,k O J L,k G F B,k M M M,k M D A,k E R E,k L B L,k O J B]), ([P F J K,N K Q R,P L M T,P B D F,N L M Q,N E L M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k F Q D,k F Q E,k Q T L,k G D A,k G G B,k D T M,k A A M,k D G Q,k D T E,k B F O,k D G M,k G I R,k J A M,k O I J,k J D R,k B F Q,k E O A,k Q T M,k A F Q,k Q O D,k Q O E,k I F T,k F B D,k G J T,k I A I,k I T I,k M G A,k M M M,k G F B,k F B O,k K J T,k L B Q,k M F S,k E A Q,k F G L,k F M J,k J T D,k I B D,k G Q D,k E D T,k J E M]),
  ([N K Q R,N E L M,N L M Q,N E L Q,P O S T],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k F Q D,k Q T G,k Q T K,k G D A,k G G B,k A A M,k D G Q,k Q T L,k Q T O,k I K T,k B F O,k B Q D,k F K Q,k G A T,k B F Q,k B Q B,k K G D,k L K A,k Q L G,k J Q R,k E T T,k L J I,k E R T,k F S B,k L J F,k L B L,k F F D,k E D Q,k J T B,k J F I,k G Q D]), ([P D E L,N L M Q,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k Q S O,k Q T G,k D D T,k F O S,k G D A,k G J K,k D T M,k A A M,k D R Q,k I D E,k D T O,k G I D,k O I J,k I D I,k D T R,k D R E,k Q T Q,k I S T,k J D Q,k O F J,k O G O,k F K G,k J D E,k B I G,k D J M,k I D A,k M L A,k O F F,k G B E,k B I F,k D J L,k K R B,k M F L,k G L J,k Q F J,k E A M,k F E G,k I E S]),
  ([P B D F,N F J K,N D E L,P L M T,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k K J O,k G D A,k G J K,k B Q D,k F E G,k F K Q,k D T M,k A A M,k B Q B,k A R D,k O I E,k E A F,k I K T,k O I J,k O K E,k A K O,k F T R,k F T T,k O K G,k I A B,k I K S,k I T F,k D Q T,k G B A,k E E K,k J O D,k K F L,k L M G,k J G K,k J Q B,k E R T,k I I G,k L J F,k L J L,k F F D,k E T T,k J T B,k J F I,k G Q D]), ([N E I L,N B I J,P J K Q,P I L M,P L M T,P G K Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k B F S,k D K J,k A A M,k D G R,k F O A,k L J I,k L J L,k B F R,k G J K,k I A B,k E T T,k I K T,k J O D,k J Q K,k Q L G,k I J L,k I D E,k M M I,k M M M,k E E J,k F M E,k E S R,k J G L]),
  ([P I L M,N B D F,N D E L,P L M T,N B M Q,N E M Q,N F J K,P F K L,N L M O,P G K L,P E K L,P M S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E J L,k A F G,k B Q D,k A A M,k E J J,k E L L,k B Q B,k I L R,k E J S,k E L O,k F T T,k O K S,k I K S,k I T F,k J B M,k G A T,k Q L T,k K F L,k L M G,k A Q R,k F S B,k Q T T,k A O F,k K G S,k Q Q K,k F R I,k L I L,k M M I,k A M G,k I Q R,k E S J]), ([N F J K,N L M Q,P L M T,N D E L],[k A A A,k A A E,k A A G,k A A L,k A A O,k F A M,k Q T S,k D M L,k F O S,k G D A,k G G B,k G J K,k G J L,k G A O,k A A M,k D T E,k D M R,k I K T,k I T G,k O I J,k I T E,k D R E,k R A A,k F T Q,k M T E,k O K R,k G B A]),
  ([N B D F,N I L M,N L M Q,P O S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k F T R,k G E F,k G G T,k G I A,k Q T G,k Q T R,k M T E,k D T M,k A A M,k D T E,k F A M,k R A B,k G I R,k I T G,k J B O,k B I Q,k I T E,k K J K,k M T G,k B I O,k O K R,k E A J,k F T M,k G F D,k O E Q,k A A T,k G L K,k K J M,k G O D,k F G G,k Q L L,k M E B,k K J G,k E J D]), ([N I L M,N L M Q,P O S T],[k A A B,k A A G,k A A L,k A A O,k A A R,k F I E,k F T R,k G E F,k G G T,k G I A,k Q S O,k Q T G,k Q T R,k R A D,k D T M,k A A M,k D T E,k A O B,k F A M,k R A B,k D T O,k G I R,k O I E,k I K T,k I T E,k I E R,k D T R,k M T G,k O J R,k Q J K,k E T I,k F D O,k O F F,k J S I,k O G O,k G O D,k F T L,k K G A,k Q I O,k J E L,k I D S,k E E M]),
  ([N E F I,N K Q R,N L M Q,P L M T],[k A A E,k A A G,k A A I,k A A O,k A A R,k G J K,k G J L,k F K K,k A A M,k E R L,k D T E,k O I J,k O I Q,k Q O E,k J A B]), ([P D E F,P D G K,P G K L,P I L M,P L M T,N D G J,P A D E,P E F I],[k A A K,k J E M,k G J T,k G Q D,k E A Q,k J T D]),
  ([N D F G,P G J K,N G I L,P L M T,P B D F,P M S T,P G K L,N L M O,P I L M,N I M Q,N D G J,P A D E,P E F I,N K Q T],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k I O Q,k O B K,k D T M,k A A M,k E O R,k F D T,k M D A,k G I R,k E A F,k J D Q,k A G J,k M M M,k E A E,k F B O,k D R B,k M F S,k F G L,k M Q T,k R A G,k F D E,k E R E,k L B L,k L J R,k G S F,k O J K,k J E Q]), ([N K Q T,N G I L,P B D F,P L M T,P I L M,N D E L,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k O B K,k Q T S,k G D A,k G G B,k G J K,k D G M,k D T M,k A A M,k D G O,k G E I,k D E F,k I E R,k G I R,k J D Q,k O I J,k I T F,k J D K,k M M M,k R A F,k E E K,k F E S,k I O Q,k M G A,k G F B,k K J M,k R A I,k I E B,k Q G T,k F J O])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N D E F,P E F I,P F J K,N L M Q,N O Q T,P L M T,P I L M,P B D F,P K R T],[k A A B,k A A E,k A A G,k A A O,k A A R,k G J K,k A A M,k O I J,k Q I A,k J D Q,k O G O,k O F F,k Q F J,k M F L]), ([P E F I,P K R T,P L M T,P F J K,N L M Q,N O Q T,P I L M,P B D F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k R A K,k G J K,k D G K,k A A M,k I A K,k G I G,k O I J,k M L J,k Q O G,k O G O]),
  ([N E F I,N L M Q,P L M T],[k A A G,k A A O,k A A R,k R A F,k A A M,k F K G,k J D Q]), ([P K Q R,P F J K,P E F I,N O Q T],[k A A B,k A A G,k A A O,k A A R,k A A M,k J D Q,k O G O,k O F F,k Q F J,k M F L]),
  ([N B D F,P I L M,N K Q R,P L M T,N E L Q,P G K L,N F G J,N D F J],[k A A K,k E J D,k E A J,k A F G,k O L F,k E L G]), ([N L M Q,P O S T],[k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k Q S O,k Q T G,k Q T R,k R A E,k G D A,k G G B,k G J K,k D T M,k A A M,k R A M,k R A B,k D G M,k D T O,k O I J,k I O Q,k K J K,k D T R,k F T T,k M G A,k R A O,k I T F,k G F B,k M D A,k R A Q,k O J L,k R A L,k R A J,k D Q S]),
  ([N E G K,P F G I,P E F G,N G I Q,N I L M,P G J K,N D E G],[k A A G,k A A L,k A A O,k E S Q,k E S R,k G I T,k A A M,k Q I K,k M Q E,k I O G,k O E D]), ([N F G K,P F J O,N D E F,N B L Q,N F K M,N K M O,P B G I,N A L Q,N I L T,N G I M,P B D F,P K M Q,N E L Q,N I L M,P G J K],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k E Q E,k F F A,k F S A,k B Q D,k A A M,k A G S,k A Q R,k B S Q,k K F J,k L M F,k M M L,k O E D,k K E B,k J R E,k I D S,k F R E,k F R F,k O E B,k A K A,k J L G,k K E G,k F J F,k I K D,k E S J,k L B J,k K B T,k E D R,k L Q A,k J G R,k F A I]),
  ([P F G K,P K M Q,N K M O,P E F G,N I L T,N F G J,N F I L,P B D F,P G K L],[k A A G,k A A O,k A A Q,k A A R,k B K O,k G R M,k I E B,k I O M,k A A M,k F T T,k M G E,k F T D,k B J Q,k E E M,k O E D,k O G O,k I A B,k I K S,k I T F,k F F A,k M R I,k A D D,k L M J,k F D G,k J R G,k L Q K,k L R F,k J L A,k J L R,k J G M,k F A I,k K E M]), ([P F J M,N K M O,P B D F,N I L T,N F I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k B O I,k F T S,k A A M,k F T T,k M G B,k F T D,k B O F,k O E D,k I A B,k I K S,k I T F,k J B M,k O G S,k A K L,k D D K,k B R R,k D I A,k B M M,k B Q G,k F T Q,k F T R,k B O L,k A K J,k D D B,k J E B,k K A I,k G A B,k G F K,k F E G,k D A O,k M D G,k M D J,k B T T,k F R I,k G I K,k M G E,k M O D,k F F A,k F L A,k J R T,k I A O,k K F F,k E R E,k R B A,k A Q R,k F S A,k R A T,k K F J,k M M L,k E E S,k I D S,k J G S,k F R F,k J L G]),
  ([N K M O,N J M O,N I L T,N J M S,P B D F,N F I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k R B B,k M D B,k O B R,k G D S,k F T S,k A A M,k F T T,k B Q M,k F E K,k F K R,k B L L,k O E D,k O G O,k I A B,k I K S,k I T F,k O G S,k B Q B,k I E R,k A F F,k A K L,k D I A,k G A J,k G A T,k F T Q,k F T R,k M T M,k K F L,k L M G,k A F D,k A K J,k J E B,k J Q R,k J Q B,k G A B,k G B K,k G D B,k E R T,k O D D,k K A J,k J J L,k O G I,k E E T,k F F E,k A D D,k J F J,k L Q O,k J L L,k J L A,k J L Q,k J F D,k Q Q K,k J T S]), ([N F J M,N J M O,N J M S,P B D F,N F I L,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k B Q M,k F E K,k F K R,k G B I,k G B J,k R B D,k O B R,k A A M,k F T T,k B Q L,k I E R,k J Q L,k D O K,k M T R,k O E D,k O G O,k I A B,k I K S,k I T F,k O G M,k F T L,k G A T,k G B L,k K F E,k K F L,k L M G,k F Q O,k J Q R,k J Q B,k M F Q,k E S E,k K E I,k M Q A,k M Q F,k E T G,k F R M,k K D A,k J Q T,k L Q Q,k L R B,k F D A,k F F G,k F A B,k L D L,k J T O,k E D Q,k J L K,k J F I]),
  ([N D F G,P E F G,N D G J,P B D F,N M R S,N E K M,N I K M,N I L T,P M O R,N F I L,N F G J],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A R,k E I E,k F E A,k E E M,k O B R,k F B D,k D T E,k A A M,k F T T,k A D J,k M F Q,k D T F,k O E D,k O G O,k I A B,k I K S,k I T F,k M Q F,k F T L,k F D A,k J M D,k L D L,k L L F,k A M T,k J M I,k K E I,k F G Q,k F A L,k J E Q,k J E L,k E A Q,k J L B,k J T I]), ([N G I L,P G M R,N I K M,P B D F,N A L Q,P E F M,N D E F,N B L Q,P F J M,P D F G,N I L T,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k F L T,k F R A,k M R E,k O B R,k A A M,k M M O,k J O O,k D T L,k O E D,k O G O,k F T L,k K E I,k E T G,k L D M,k K D A,k E D R,k L Q Q,k L Q T,k F F G,k E T A,k J T O,k J E O,k J L K]),
  ([N D E F,N M R S,P B D F,N G K M,N I K M,P F J M,N I L T,P M O Q,N E K M,P M O R,N F I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B B,k O B R,k D B F,k D T E,k A A M,k F T T,k M G B,k M G G,k D J R,k D T F,k O G O,k I A B,k I K S,k I T F,k J B M,k G F L,k E S E,k B O T,k F T L,k K F R,k D A O,k M D F,k I E R,k B T T,k E R E,k A Q K,k R B F,k I E B,k J T T,k F S B,k F S M,k R B G,k I D S,k F Q O,k K F E,k L L T,k E D L,k E G B,k E M A,k E S J,k J L I,k J M G,k K B T,k J T J,k J T K,k L D G,k F F F,k F F G,k E B J,k L I I,k L O O,k G M R,k M S R]), ([N J M O,N F I L,P B D F,N I L T,N J M S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E O S,k F K L,k R B D,k R B E,k O B R,k D T M,k G I T,k G J J,k A A M,k B O D,k F T T,k A G J,k D J R,k M G B,k G J G,k D O I,k O E D,k O G O,k I A B,k I K S,k I T F,k J B M,k B O T,k D J S,k M T R,k O G M,k M J E,k D O O,k F T L,k L M Q,k M O I,k G F B,k G F M,k K D R,k R B I,k D A A,k M D A,k K L I,k G J T,k I A L,k J O R,k B T T,k E A Q,k B A G,k K F E,k F F K,k F Q O,k K D L,k I A E,k M Q F,k F J M,k F J S,k M F S,k M F T,k F M J,k F G Q,k I B D,k J T Q,k E D T,k J L K,k J E M])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N F I L,P B D F,N J M S,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B J,k O B R,k G E A,k F T S,k D T M,k A A M,k F T T,k M E I,k M T Q,k O D B,k O G O,k I K S,k I T F,k B Q Q,k F E O,k F K T,k G B O,k G D O,k F T L,k A K L,k B I S,k B Q O,k I E R,k D T D,k K B L,k L G L,k G A R,k J Q R,k J Q B,k O D Q,k E S G,k K E I,k L F K]), ([N M O Q,N E I K,P K O S,P M S T,N I L T,P E F M,N O Q T],[k D S O,k G D Q,k D T D,k L F K,k O D Q]),
  ([N I K M,P F G I,N E L Q,P B D F,N A L Q,N J M S,N I L T,N F J M,N B L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B K,k B Q Q,k F E O,k G B O,k O B R,k G E A,k A A M,k F K E,k F T F,k B Q O,k I E R,k O E D,k O G O,k I A I,k O G M,k G A R,k G A S,k F T L,k G A T,k E S G,k G B L,k K F L,k L M G,k O B S,k J Q B,k D Q J,k K E I,k E T G,k R B L,k K D A,k M T Q,k L Q Q,k L R B,k E I L,k F F G,k F A B,k J T O,k J L K,k J F I,k E D Q,k L D L,k L K S,k A E J,k M Q A,k J F K,k F R M]), ([N K M Q,N A L Q,N B L Q,P D F J,P B E I,P J K Q,N I Q R,N J Q R,N D E F,P B D F,N B L M,N M Q T,N M Q R],[k A A A,k A A L,k A A O,k D K A,k K D J,k K A I,k G D E,k D E I,k K F L,k G I T,k A A M,k G B K,k K A J,k M J K,k O G I,k D E Q,k E E T,k E R T,k F F E,k A D F,k J F J,k L Q O,k J L L,k J L A,k J L Q,k J F D,k Q Q K,k J T S]),
  ([N A L Q,N E L Q,P B D F,N J M S,N I L T,N F J M,N B L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B K,k B Q Q,k E Q B,k F E O,k F K T,k G B O,k D D T,k O B R,k G E A,k A A M,k B Q O,k A G M,k I E R,k J Q L,k B L K,k B L M,k O E D,k O G O,k G A R,k G A S,k I A M,k I E S,k B M Q,k F T L,k G A T,k E S G,k O F G,k K F E,k K E A,k L M G,k M T E,k O B S,k J Q B,k A K K,k J E B,k D Q J,k K E I,k G B K,k R B L,k O D D,k R B O,k M T M,k F I J,k M T R,k F Q O,k R B M]), ([N E L Q,N F J M,N J M S,N I L T,P B D F,N B L Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k E Q B,k F E O,k R B K,k R B Q,k O B R,k G E A,k A A M,k A G M,k I E R,k B L M,k I A B,k O G O,k B M Q,k O A B,k O A E,k G A T,k G B B,k G B L,k K E A,k M T E,k O G M,k J E B,k F I K,k G B K,k M T M,k O D D,k O G I]),
  ([N F J M,N B L Q,N J M S,N I L T,P B D F],[k A A A,k A A B,k F E O,k R B K,k R B R,k D D T,k A J I,k B L K,k A J J,k J S J]), ([P E L Q,N B L Q,P F I L,P B D F],[k A A G,k A A L,k A A O,k A A Q,k A A R,k A J I,k G I T,k A A M,k A J J,k I T F,k J S I,k O A I,k F D O]),
  ([P D F J,N B L Q,N K Q R,P F I L,P B D F,P F J M],[k A A A,k A A B,k A A R,k K A I,k I E R,k B L I,k A K K,k G A T,k A R F,k M T E,k I E L]), ([N L Q R,P M O R,P F J K,P B D F,N I L T,N D F K,N B L Q,P J K Q,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E Q T,k B Q F,k R B T,k O B S,k G I T,k A A M,k G E I,k M T L,k A R G,k B Q E,k L L K,k O A I,k E A E,k O F I,k B M J,k F D O,k F K F,k D R B,k F F A,k F I B,k B M I,k I E L,k J S O,k I A I,k E E T,k M T E,k E R S,k E R T,k B I L,k J E B,k K F K,k B L R,k K E F,k L L O,k L R R,k Q M D,k D K A,k D O S,k G G E,k F F E,k E L G,k D Q E,k O G I,k L E G,k O E B,k O O G,k G R B,k Q I L]),
  ([N K M Q,P I M Q,N A L Q,P E F K,N G Q R,N D F K,N E L Q,P A B E,P F J K,N F G I,P D F G,P F I L,N D E F,P B D F,N M Q R,P J K Q],[k A A D,k A A O,k G G R,k G I K,k A A M,k Q I M,k M D D,k O G I,k L M A,k F F E,k E M A,k L O M,k J K T]), ([N F K M,P A B E,N A L Q,N E L Q,N G Q R,P E F M,N F G I,P M O Q,N K L T,N D F K],[k A A D,k A A G,k A A O,k A A Q,k A A R,k A S D,k F F A,k F F B,k A A M,k A R G,k M T R,k O G M,k O G O,k F Q O,k F F G,k F I D,k L O O,k L L T,k J K T,k E M A]),
  ([N I M Q,N B L M,P B D F,N M Q R],[k A A L,k A A O,k A A R,k G A B,k G I T,k K A G,k O A O,k F D O]), ([N F G I,N A L Q,P I M Q,P F J K,P F I L,P B D F,N M Q R,P J K Q,P M O Q,N K L T,P F K Q,N B L Q,P M O R,P F G L],[k A A D,k A A G,k A A K,k A A L,k A A O,k K D K,k R B T,k F B D,k F J J,k G I T,k A A M,k L L K,k I E G,k K D G,k I A F,k M S R,k M I K,k M I L,k E R T,k E S E,k K E F,k E B J,k R D D,k R D E,k L L O]),
  ([P D F G,P F G I,P J K Q,P B D F,N B I J],[k A A L,k A A Q,k I D S,k J Q T,k M M I,k F R I]), ([N F G J,N D E F,N D F G,N E L Q,P F G I,P J K Q,N I Q R,N J Q R],[k A A L,k A A O,k E R E,k F B L,k G I T,k L L D,k D A K,k M Q E,k L L E,k F B O])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N D E F,N J K M,P B D F,P M O Q,N I Q R,N B L Q,P J K Q,N F L Q,N E L Q,P F G I,N J Q R,N E F J],[k A A A,k A A L,k A A O,k A A Q,k A A R,k E R S,k K F L,k D K I,k R D I,k R D J,k M G R,k M G T,k G E M,k G F S,k M T R,k M J F,k F D M,k K D I]), ([P K M Q,N G I M,N I L T,N F L Q,N B L Q,P J K Q,N D L Q,P M O Q,P F I L,P B D F,P F G I,N E F J],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B T,k D E I,k K F L,k G I T,k A A M,k M T M,k R D I,k J D K,k O E D,k R D K,k I A I,k K B S,k F K E,k F K M,k M T R,k K D I,k F O F,k G E M,k B G S,k L G S,k D A M,k K I M,k B G R,k G K B,k I A Q,k D A K,k K D B,k E A Q,k M L Q,k F A I,k K D M,k L O J,k F G J,k G I O,k M I A,k O E B,k F B O,k M O S]),
  ([P G I Q,N D G J,N G I M,N B L Q,P M O Q,N F L Q,P D E F,P J K M,N E F I,P J K Q,N F G J,P F G I],[k A A K,k A A L,k A A Q,k B T Q,k K E O,k D G Q,k J Q F,k B R Q,k E T T,k L B T,k L D B,k M I E,k G K B,k F F Q,k E A Q,k K D L]), ([N F G J,N K R S,P I M Q,N B L Q,P D E F,P J K M,N D F I,N F L Q,N I Q R,P M O Q,N E F I,P J K Q,P F G I,N D F G,N D F J],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k M G O,k F B G,k A Q K,k K B S,k G I T,k A A M,k D G Q,k L B G,k M M I,k R D M,k B R Q,k F M B,k M O T,k M Q E,k I A T,k F I Q,k F O K,k E D T,k E S R,k K K S,k L D B,k K E R,k G K B,k G Q L,k E A Q,k M L Q,k J R Q,k L O E,k F G M]),
  ([P D E F,P I M Q,N B L Q,N F L M,P G K M,P J K Q,N F L Q,P J K M,P M O Q,P F G I,N D F J,P B D F,N I L T,P F I L],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k K F L,k M D O,k I A I,k K B S,k D K J,k F E G,k A A M,k R D I,k F K I,k K E T,k O E D,k O D S,k F K M,k K D I,k R D O,k B K E,k M D M,k M I B,k F M E,k G F E,k J Q O,k E S R,k L B S,k L D A,k K E R,k I A Q,k J Q G,k M L Q,k E T T,k L O G]), ([P M O Q,P J K Q,P B D F,N B L Q,N D F J,N I L T,P F I L,P I J M],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k R B T,k D E I,k K F L,k O B R,k D K I,k D K J,k F E G,k A A M,k M T Q,k B L I,k B Q F,k L L K,k J D K,k O E D,k G J J,k B Q E,k K D K,k R D B,k I A B,k I O E,k J A L,k J B M,k O G S,k M F A,k D I A,k M T E,k A K K,k B R Q,k J E B,k R D F,k R D G,k M G O,k R D I,k R D L,k D K A,k G G E,k R D Q,k E R K,k E R S,k R D J,k L L I,k B K E,k M D M,k M G T,k M I B,k F G A,k G F S,k M J F,k J M E,k K D I,k J F M,k K K R,k E F D]),
  ([P F G J,P I K O,N I L T,N J O S,P J K Q],[k A A A,k A A G,k A A L,k A A O,k D E E,k D K I,k A A M,k Q M D,k J A L,k M G R,k M G T,k G F A,k G F T,k O D Q]), ([N B F G,N E F Q,P J M O,N M R S,P D E F,P J K Q,N F L Q,P F I Q,N A L Q,N J M S,N F G J],[k A A G,k A A K,k A A L,k A A O,k A A R,k E B S,k J Q F,k G I T,k A A M,k J L E,k E T T,k F A D,k J R O,k L G S,k I A Q,k M L Q,k L O I,k L O K,k F I S,k K O B]),
  ([N D F G,P J M O,N B L Q,N I Q R,N M R S,P J K Q,N F L Q,N A L Q,N J M S,N F G J,P F I L,N E L Q,N J Q R],[k A A D,k A A K,k A A L,k F B L,k F B D,k D J O,k D A K,k R D J,k G I O,k I A I,k K B S,k F K M,k R D T,k K E O,k K E Q,k M Q D,k F B M]), ([P J K Q,N B L Q,P B D F,N J M S,N I L T],[k A A A,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k R B K,k R B S,k D E I,k G E A,k J D B,k D K I,k D T M,k G I T,k A A M,k R B T,k R D A,k O E K,k J D K,k O E D,k F E G,k R D R,k F E S,k D S K,k G J F,k B Q E,k D L J,k D S Q,k M E E,k K D K,k O A I,k R D S,k I A B,k J A L,k J B M,k R E A,k M F A,k K D G,k I E G,k M S R,k M I J,k M I K,k F I S,k K O K]),
  ([P J M O,P D F G,P F J M,N B L Q,P I O Q,P B D F,P G J M,N K Q S,N J K Q],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k F I O,k M E I,k M M A,k D T M,k G I T,k A A M,k D I D,k M E E,k R B T,k I D S,k D T O,k G I R,k A K L,k O A I,k M D Q,k K B I,k J B M,k K F G,k L M B,k F S O,k M O E,k E S J,k Q B D,k J R S,k J S A,k K B T,k G L Q,k I E G,k E B B,k M S R,k K O B,k L Q B]), ([N D F K,N K M O,P I M Q,P F J K,N F G I,N M Q R,N A L Q,N D E F,N G Q R,N E L Q,N F K O,N K R S],[k A A D,k F F A,k E E T,k E R T,k F F E,k A D F,k L L O,k L O M,k G I K,k J L O,k M D D,k E S J,k L M A]),
  ([P I K O,N A L Q,N B L Q,N D E F,N F G K,N D F J,N I L T,P B D F,N E L Q,N I L M,P G J K,N M Q R,N B L M,N F G I,N G Q R,N F K O,P M O Q,N G L R],[k A A G,k A A L,k A A O,k A A Q,k R D F,k F E G,k G D J,k A A M,k D G F,k M Q O,k O E D,k O D S,k F Q O,k F R F,k M T R,k F S A,k R E E,k J R T,k K A J,k J L G,k K F F,k G D B,k K F J,k R A T,k J G S,k E E S]), ([N A L Q,N M R S,P B D F,N G L T,P G M R,P M O Q,N G L Q,P E F M,N B L Q,N E L Q,N F G I,N D E F,N F G K,N D F J,N I L T,N I L M,P G J K,N F K O,N G L R],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k E R T,k D D F,k M S J,k F B D,k D T E,k A A M,k I E I,k D T F,k G G J,k M S R,k O G O,k F S L,k A K K,k F S B,k F T L,k R E F,k E O M,k F Q Q,k A G J,k K F E,k L L T,k K D R,k E D L,k E S J,k J L I,k J L J,k K B T,k L O M,k L O O,k F F G,k J T J,k D B L,k M O I,k M S Q,k F I B,k F F E,k M O D,k J T R,k G D B]),
  ([N M R S,N F G I,P M O R,P B D F,N G L T,P M O Q,N B L Q,N G L Q,N D E F,N D F J,N I L T,P G J K,N G L R,P D F G,P F I L],[k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k F R A,k A G G,k K D G,k R B T,k G J M,k D T E,k G I T,k A A M,k B J J,k E R L,k M Q Q,k D T F,k G J L,k M S R,k O E D,k A K K,k M I K,k M I L,k F R F,k K A F,k R D F,k E S E,k K D L,k F S M,k L L I,k R E G,k G A E,k I A B,k M Q K,k O A J,k F F Q]), ([N L Q R,N F G I,P F I L,P D F G,P F J K,P I K M,N D E F,P B D F,N G L Q,P I K Q,N G L M],[k A A G,k A A L,k A A O,k A A Q,k A A R,k G I T,k A A M,k O A I,k F Q Q,k M M T,k M O D,k M Q J,k J E B,k F T O,k Q I M,k O G I])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N F G I,N G L Q,P B D F,N G L T,N B L Q,N D E F,N D F J,N I L T,P G J K,P M O Q,N G L R,P F I L,P D F G,N G L M,P M O R],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k R B T,k A G G,k K D G,k R E I,k M S J,k F E G,k G I T,k A A M,k B J J,k M S R,k O E B,k O E D,k O G M,k O G O,k M I K,k F R E,k F R F,k D O I,k F T F,k F T L,k B T B,k K D L,k R E J,k I A B,k O G S,k Q I O,k D R M,k I K R,k K A F,k R D F,k R E F,k F S K,k K F F,k M S F,k F F L,k E D L,k M O D,k J L J,k G D B,k O G I,k J T R,k R E E]), ([P F G L,P D F G,P B D F,N D E F,N B L Q,P F J M,N I L T,P M O Q,P G J K,P F I L,P M O R,P E F G],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A G G,k I E D,k I E E,k I E F,k I E G,k K D G,k D A A,k O B R,k A A M,k B T T,k M S R,k O G O,k I E B,k M I L,k R D A,k F S B,k E S E,k R E K,k K D M,k A Q F,k I D S,k I E L,k G E I,k Q I K,k I A B,k A S S,k F G J,k F G K,k M T R,k O G M,k R B G,k F G R]),
  ([N I K M,P G L T,P B D F,P E F M,N G L Q,P G K Q,N A L Q,N M Q R,P I K Q,N B L Q,N E L Q,P M O Q,N F G I],[k A A D,k A A K,k A A R,k F Q O,k F T D,k K F E,k L L T,k M O I,k E D L,k E S J,k J L I,k I B I,k J T J,k L I I,k F F F]), ([N G L R,P K M R,N D E F,N D F J,N I L T,P B D F,N F G I,P G J K,N M Q R,N A L Q,N F K O,P M O Q,N F K M,N B L Q,P E F M,N G L Q,P F I L,P D F G,P M O R],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A Q,k A A R,k D O R,k R B T,k A G G,k O B R,k G J K,k A A M,k B J J,k A K K,k D D E,k D G R,k O E D,k O G O,k R E K,k F R F,k F S B,k F T L,k K D L,k R E M,k M O D,k M T R,k F F L,k F F A,k R E F,k J R T,k I K D,k A K A]),
  ([P G L R,P K M Q,P M O Q,N G L Q,P E K L,P B D F,P E F M,P G K Q,N A L Q,N M Q R,P I K Q,N B L Q,N E L Q,N F G I,P L R S,P L R T],[k A A D,k A A I,k A A O,k A A Q,k D D M,k E G M,k F Q T,k A A M,k R E M,k G S R,k I K B,k M O D,k M T R,k M F E,k A J T,k F F A,k J R T]), ([N G L Q,N A L Q,P B D F,N I L T,N B L Q,N M Q R,P M O Q,N D E F,N D F J,P G J K,P F I L,P D F G,P M O R,P E K L,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k R B T,k A G G,k D S J,k B J M,k F S G,k F S I,k M F G,k O B R,k G J K,k F E G,k A A M,k G I Q,k B J J,k D S F,k E S E,k A K K,k D D E,k O E D,k O G O,k O I B,k M F F,k R D F,k M D E,k F R F,k F S B,k F T L,k E R T,k G I K,k K D L,k L L O,k R E Q,k R E K,k R E O,k R E M,k F F B,k G D F,k M O D,k O E B,k J R T,k F F R,k K F F]),
  ([P G L Q,N B L Q,P F I L,P B D F],[k A A G,k A A L,k A A O,k A A Q,k A A R,k A K D,k G I T,k A A M,k A K E,k J B M,k J S O,k O A I,k F D O]), ([N F G I,P G L T,N I L T,N B L Q,P I K M,P B D F,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B K,k R B S,k R E B,k O B R,k B J I,k F B D,k D T M,k A A M,k B M B,k R E S,k F R I,k I E G,k D T O,k G I D,k O G O,k F S G,k D D K,k F O J,k F T L,k G A T,k R D A,k I A B,k O G S,k M D S,k B G K,k D D I,k D I A,k G J F,k G J J,k B G J,k I E J,k Q I O,k M T R,k F S K,k R E R,k D D D,k I A O,k M D E,k F L A,k G I K,k M F E]),
  ([P D E F,N M Q R,N B L Q,N I Q R,P G I L,P I K M,P F G I,P E J K,P E J M,P G J K,P F L T,P F I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k D A A,k G J K,k A F K,k I A I,k I A Q,k D T M,k G I T,k A A M,k B T T,k A K K,k F K F,k F K M,k L B G,k D T O,k G I D,k K A A,k O A I,k B M K,k F L F,k I A B,k J A L,k K D K,k B R O,k B R T,k L D B,k L E R,k G I K,k G J F,k L G T,k M T R,k F A I,k F F A,k J R O,k K F B,k J L E,k J G Q,k E D T,k I A T,k I B D,k F M B,k F M I,k K E O,k M I A,k E B T]), ([N E F K,N F L Q,P F G I,N D E F,P K M Q,N E L Q,N K M O,N E I K,N A L Q,P E L T,N B L Q,N I L T,N F I M,P G J K,P E J K],[k A A G,k A A L,k A A O,k E R T,k E R M,k K I D,k L M M,k G I T,k A A M,k M J A,k O E D,k O E B,k M J G,k G I O,k J M E,k K E E,k Q J D,k E A Q,k J R D,k F G J,k M I A,k M Q D,k E F K,k L L D]),
  ([P D F K,P G M Q,N E L Q,N D F G,N K M O,N D E F,N K Q R,P G O R,N B L Q,P B D F],[k A A L,k A A O,k A Q R,k K D K,k G I T,k B R M,k M J Q,k M K D,k E R I,k D B J,k L L F,k F D A]), ([P F L Q,P E F L,N E L Q],[k B D K,k B D J]),
  ([P K M Q,N A L Q,N D F G,N D E F,N B L Q,P B D F,P G O T,P G M T,P F G I,N F L Q,N K M O,P E L T,N I L T,N F I M,P G J K,P E J K,N I L M,P F J M,P F I L,P I K M],[k A A G,k A A O,k A A R,k R B T,k D F R,k O D J,k G J Q,k A A M,k B M B,k L M J,k D D O,k J D Q,k Q J E,k R F B,k D D R,k L L O,k R F D,k F F A]), ([N K M Q,N M Q R,N I Q R,N D F G,N E L Q,P F G I,N D E F,P G J K,N F I M],[k A A E,k A A L,k A A O,k G G E,k G I K,k G J K,k G I T,k M D L,k B I L,k E R E,k L E G,k L L D,k F B O,k M Q E]),
  ([N F G K,N D E F,P F G I,N I Q R,N E L Q,N D F G],[k A A L,k A A O,k E R F,k F B O,k G I T,k L L D,k M Q E]), ([P E F G,N G I O,P G O T,N D F G,N I L T,P I K M,N E L Q,N J M S,P F G K,P G M Q,P F G I,P G J K],[k A A B,k A A G,k A A L,k A A O,k L L F,k L L D,k I O K,k D T M,k G E L,k A A M,k F D A,k F B J,k G I R,k O E D,k B T O,k M Q A,k M Q F,k D F K,k D I O,k G J J,k O D M,k O E B,k D D Q,k F I S,k L L G,k K O G])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N M O R,P F G O,N B L Q,P I K M,P B D F,N J M S,P G O T,P F G J,N F L O,N I L T],[k A A A,k A A B,k A A G,k A A O,k A A R,k R B S,k R E B,k O B R,k D S R,k G J J,k G J R,k D S Q,k M E S,k O E D,k O G O,k F G E,k G F M,k G F B,k M J E,k K I M,k K D I]), ([N M Q R,P G L T,P B D F,N I L T,P I K M,N J M S,N B L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k B T K,k R B K,k R B S,k R E B,k R E T,k O B R,k G J K,k D T M,k A A M,k B L I,k B T M,k B M B,k R B T,k R E S,k B K B,k I D T,k A K K,k D G R,k G I D,k G I R,k O E D,k O G O,k D D E,k B K A,k B L D,k R D F,k D D K,k D I G,k F I M,k F O J,k F T L,k G F B,k D D G,k D D L,k I B R,k D G B,k F A D,k R F A,k A K R,k E R K,k K I T,k R F I,k E S J,k B B Q,k L L I,k L L S,k R F E,k L M B,k B D L,k R F G,k O D J,k D D O,k R F J,k E R E,k E R I,k R F K,k O B A,k Q J E,k R F F,k D D R,k I A B,k M J S]),
  ([P D E F,N L M Q,P F I L,N I L T],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O I Q,k I A I,k G I T,k A A M,k D I A,k F K F,k O G S,k O A I]), ([P I L M,P F I L,P B D F,N I L T],[k A A G,k A A L,k A A O,k A A Q,k A A R,k I E L,k D I A,k G I T,k A A M,k F D O,k O G S,k O A I]),
  ([N L M T,N D F J,N F I O,N D E F,N E L Q,N D F G,N L Q R,P F G I,N F K R,N J L M,N I L M],[k A A O,k A A R,k A A M,k B M L,k O B M,k O E S,k M K I,k F E T,k B T S,k L R Q,k F D G,k E R S,k L R O,k B L R,k E R E,k Q M D]), ([N L M Q,N L Q R,P B D F,N D E F,N E L Q,N K Q R,P F G I,N F K R,N J L M,N I L M],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A R,k F A O,k G E F,k M T E,k G I T,k I D S,k G A T,k B R K,k I E R,k B M G,k R F Q,k I D E,k Q T L]),
  ([P E F J,N D F J,N M Q R,N I L T,N E L M,N L Q R,N E L Q,P F J M],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A R,k B J A,k L R Q,k L L L,k F E G,k G I E,k A A M,k M T L,k F E T,k L E I,k B I T,k O F D,k G I K,k L G J,k O D J,k G J J,k F T D,k O F I]), ([N D F J,N D F G,N I L T,N E L Q,N L Q R,N M Q R,P F G K,N D E F,N E L M,N G L Q,N J M S],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k F E O,k G I T,k A A M,k M T L,k R F S,k O A I,k E R S,k B M J,k M E E,k B L R,k G J J,k Q M D,k M Q M,k O F I,k E R E,k F D A,k F T D,k L R O,k Q J I,k L L F,k F D G,k O D J,k M R Q]),
  ([N L Q R,N E L Q,N I L T,N D E F,P B D F,P F G K,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k F A O,k R B K,k O B R,k G E A,k G I T,k A A M,k F O A,k G E I,k M T L,k O A B,k B J J,k E R L,k A L M,k R F O,k O A E,k O A I,k O E D,k O G O,k I D S,k B A A,k R F E,k D E L,k A K R,k L R T,k M K A,k B T R,k E R T,k E T D,k L R R,k B E S,k R F R,k B I L,k J E B,k R F T,k A Q M,k I E R,k M E B,k Q M D,k G A T,k G B B,k G F S,k L M G,k D L F,k E T F,k O F I,k G A J,k M T M,k O G I,k Q J I,k O D D,k E D Q,k G B K,k J I M,k K A I,k G Q E]), ([N I J O,P F G J,N A L Q,P B D F,N E L Q,P K M Q,N I L T,N D F J,N E F G,N M Q R,P F J M,N B L M,N D E F,N B L Q,N G I O],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k D E E,k F E G,k A A M,k B M J,k O E D,k B L R,k E R S,k I G Q,k L L L,k E B I,k G F K,k M D F,k L M J,k O D J,k E M M,k O F D,k J L A,k F E T,k L Q M]),
  ([P E F J,P F G J,N E L Q,P K M Q,P B D F,N A L Q,N E F G,N M Q R,P F J R,N I Q R,P F J M,N B L M,P F J K],[k A A G,k A A I,k A A O,k A A Q,k A A R,k L Q M,k L L L,k K A L,k B B S,k D T M,k G F K,k E B I,k L L O,k D T O,k G I D,k M D F,k J L A,k B I S,k L M J,k L G J,k J R G,k G J F,k F F A,k M T R]), ([N F K M,N K M O,N K Q R,P B D F,N B L Q,N E F G,P F K L,P F J O],[k A A O,k F F A,k O O T,k K D K,k G F S,k M J R]),
  ([N K M O,N E F G,N A L Q,N B L Q,N I L T,N F I M,P G J K,N D E F,P K M Q,N E L Q,P B D F,P F K L,P F J O,N G K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k E R D,k E R E,k E R M,k F G J,k F M I,k O B R,k G I T,k A A M,k F T D,k M D A,k B E G,k O E D,k O G O,k L M J,k B B I,k R G E,k R F E,k L L O,k E R T,k K I D,k R F B,k M J A,k M J G,k M B O,k O E B,k J M E,k K E E,k G G G,k J R D,k E A Q,k J I A,k J K L,k E L E,k L A G]), ([P G J M,P K M O,P F G J,N F L O],[k A A G,k A A O,k A A Q,k A A R,k M E S,k D T M,k M D F,k G J G,k M T R]),
  ([P F G J,P K M Q,P B D F,N J M S,N A L Q,N I L T,N D E F,N B L Q,N E L Q,N G K M,N M Q R,N B L M,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k R B K,k R B S,k R E B,k R D F,k O B R,k B T F,k D T M,k G E L,k G I T,k A A M,k M T M,k E R L,k B M B,k K A I,k G G K,k O E D,k O G O,k B O T,k B B I,k L L I,k G F B,k L L S,k I O K,k R G B,k D F A,k O D I,k F E T,k R G D,k E R S,k R G F,k D O I,k R G G,k O G M,k F G E,k G F M,k K I M,k M J E,k K D I]), ([N J M O,P A B E,N A L Q,N K Q R,N M Q R,N D G J,P E F G,N E L Q,P B D F,P F I L,P A D F,N D F G,N G I Q,N I Q R,P K M O],[k A A G,k A A O,k A A R,k D T M,k G J J,k F T L,k G J G,k M Q F,k O B E,k L M Q,k F D A,k F D M,k L D L,k L L F,k G L S,k B F K,k F G Q,k E A Q,k B F J,k J T I,k J L B])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P A B E,P D J M,N D F G,N A L Q,P B D F,N E L Q,N F K O,P E F G,P F J M,N I L T,N M Q R,N D G J,P F I L,P A D F,N G I Q,P K M O],[k A A A,k A A B,k A A G,k A A O,k A A R,k O B R,k D T M,k A A M,k G D I,k O E D,k O G O,k R G J,k K O G,k K O K,k M E E,k L L G,k L M K,k O D M,k J R G,k M R T,k J L A,k F D G,k L Q K]), ([P K M O,P A D F,N B L Q,P F J M,N B E F,N D F G,N A L Q,P B D F,N E L Q,N F K O,P E F G,N I L T,N M Q R,N D G J,P F I L,N G I Q,N J M R],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k A A R,k A F I,k A Q J,k O B R,k D T M,k G D J,k A A M,k A D F,k D T O,k G I D,k D O I,k O E D,k O G O,k B I S,k O G M,k F T L,k D M B,k F I S,k D L T,k R G K,k F E T,k E B J,k L G J,k L Q M,k G J F,k J L Q,k M T R,k E T G,k F D M,k K E I,k J E L]),
  ([P L M Q,N E L Q,P B D F,N I L T,P F G K,N D E F,N J M S],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k R B K,k R G A,k O B R,k D T M,k A A M,k B J J,k B J K,k E R L,k G I R,k I A B,k I K S,k J A L,k J E B,k O E D,k O G O,k A K K,k R B Q,k R E B,k M I B,k R D F,k K A I,k G F B,k B S S,k L L I,k D A A,k B T T,k I E B,k A K R,k R F G,k E S R,k M I A,k R G I,k A Q K,k E E M,k E R E,k F B J,k A D F,k B A K,k I G M,k L L D,k L L O,k L L Q,k M Q A,k R G L,k D B J,k F F A,k F T D,k F D A,k L M J,k O D J,k L L F,k J R G,k M R Q,k F D G,k L Q K,k L R F,k J L A,k J L R,k J G M,k F A I,k K E M]), ([N E L Q,P F G K,N I L T,P B D F,N D E F,N J M S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k R B K,k R G A,k R G M,k O B R,k D T M,k A A M,k R F O,k G G B,k G J K,k G I R,k I A B,k I K S,k O G O,k O G S,k F I E,k I E B,k O I E,k M T G,k R B Q,k F T L,k Q T L,k F D O,k R D A,k I D E,k J S I,k Q J K,k A O B,k G O D,k E E M,k E T I,k J E L,k K E I]),
  ([P M Q R,N D F G,P E F I,N K Q R,N I L M,P E L Q,P B E L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k I I Q,k G I T,k A A M,k B F T,k F T L,k O A I,k I A D,k I K T,k J E B,k E O M,k F D O,k J O G,k K F S,k M T E,k E T I,k G F B,k K G A,k A I J,k J E L,k E B I,k E E M,k I O K]), ([P E F G,N K M S,P F G K,P B E L,N M Q R,N J K R,P F G J],[k A A A,k A A B,k A A O,k A A Q,k I O K,k A A M,k G E Q,k G F E,k M T M,k O G I,k Q J O]),
  ([N G J K,N K M S,P B E L,N I L T,P I J M,P E L Q,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k G E Q,k G J K,k I I Q,k F G A,k A A M,k M T L,k M T M,k O A B,k G F E,k O G A,k O G I,k I D I,k I I O,k O D D,k K K M,k G F K]), ([P F G J,P E L Q,P B E L,P B D F,N F L M,P F G K,N I L T,P I J M,N M Q R,N D E F],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k G D K,k D D T,k I I Q,k A A M,k M T L,k B L I,k G I F,k O A B,k O A D,k Q M D,k E A E,k D L B,k B L S,k D E O,k I I R,k F S T,k B L R,k G I I,k D E M,k E R S,k O F I,k F T D,k O A G,k O B G,k R G R,k R G S,k B K F,k M D M,k I E R,k I G Q,k G I O,k E B I,k G O B,k G O F,k O F A,k O G T,k F E T,k L R K]),
  ([P A B E,P E F G,N D F G,P I K M,P F G K,P E L Q,P B E L,P L M Q],[k A A O,k A A Q,k G O E,k G O F,k G O B,k A A M,k O A G,k O B O,k L E G,k G G G,k M R K,k O G T,k F D G,k L R J]), ([P F G K,N D E F,P B D F,N J M S,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k R B K,k R G O,k O B R,k G E A,k G I T,k A A M,k M T L,k B J J,k B J K,k E R L,k R F O,k R B T,k I T F,k O G O,k F I F,k G E I,k O A I,k I D S,k B T A,k F D O,k A R J,k J S I,k R G Q,k G G T,k I F D,k R G T,k A Q M,k E E M,k E R E,k F B J,k F B K,k J I O,k I G L,k M L T,k B S K,k A D B,k G J J,k O A F,k G Q F,k O F I,k F E R,k F T D,k R I A,k E B J,k J E L,k L F J,k I I E,k K G K,k Q J O,k F T O,k O G I]),
  ([N D F G,N I K O,P E F G,P I O Q,N F G K],[k A A D,k F B O,k F B D,k B S T,k I O I]), ([N K M Q,N M Q T,P E I Q,N D E F,P F J K,P L M Q,P B G L,P D F G,P B D F,N E Q R,N L Q R,N G Q R],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G I M,k G I T,k A A M,k G E I,k O A I,k O G I,k I D S,k F T O,k F Q Q,k L T A,k M Q J,k E S J,k I E E,k I B G,k M D E,k L B K,k G O Q,k E D R,k E D L,k K G L,k G Q F,k J K E,k J K F,k L O Q,k E T I]),
  ([P K M Q,P L M Q,P B G L,P D F G,P B D F,N K M R,P G I K,P I K M],[k A A A,k A A D,k A A O,k A A Q,k I J J,k M O D,k Q I J,k A A M,k M T M,k E D L,k I E E,k G I O,k G O Q,k O G T,k F S F]), ([P L M Q,P E I Q,N D E F,P F J K,P D F G,P B D F,N E Q R,N L Q R,N G Q R,P F I L,P I K M],[k A A G,k A A L,k A A O,k A A Q,k A A R,k G I T,k A A M,k G E I,k O A G,k O A I,k J E B,k I D S,k F D O,k F Q Q,k J S O,k R I F,k Q I M,k R I E]),
  ([P E L Q,N A B E,N D E F,N J M S,P B D F,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k R B K,k R I B,k O B R,k G E A,k G I T,k A A M,k B F T,k M T L,k R B T,k R F O,k E R F,k I T F,k O G O,k G E I,k O A E,k O A I,k F T L,k B M J,k E I B,k F D O,k D G A,k B M I,k J I I,k J S O,k R I D,k A J G,k A K B,k I D S,k I I S,k I K D,k F Q K,k F Q Q,k O A F,k G B S,k B Q A,k I E R,k F E M,k M E E,k G J J,k O F I,k F T D,k R I G,k G G T,k M M T,k I A D,k I K T,k I E D,k K G B,k F S G,k E D L,k J O I]), ([N L M Q,P D F G,P B D F,P I K Q,N I L M,P F I L],[k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k G E F,k G G T,k D T M,k A A M,k I D S,k G I R,k I A D,k I K T,k Q I O,k M T G,k O F R,k O G S,k F D O,k F Q Q,k F T O,k J S O,k K G B,k M Q J,k E D L,k J O I])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N L Q R,P G I K,N E L Q,P D F G,N D E F,P B D F,N I L T,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k F A O,k I D R,k R B K,k O B R,k G E A,k G I T,k A A M,k F O A,k M T L,k A L M,k F Q K,k R F O,k O A E,k O A I,k O G O,k R F E,k O A F,k F D O,k F T L,k M K A,k G B S,k J S O,k L L T,k R I J,k E R T,k B Q A,k E S J,k B I L,k J E B,k L R R,k I E R,k F E M,k M E E,k R F S,k G J J,k E D R,k O F I,k F T D,k O A G,k R I F,k G D B,k Q I M,k O G I,k F F E,k F T O,k K A J,k L S G,k M Q J,k A K K,k E T I,k G Q Q,k J I M,k L D I,k A D B,k G O Q,k G Q F,k E D L,k K G L]), ([P G I K,P D F G,N I L T,P B D F,N D E F,N J M S,N E L Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k I D R,k R B K,k R I K,k B S E,k O B R,k D T M,k A A M,k E R L,k E R D,k B M B,k R F O,k D T O,k G I R,k I A B,k I K S,k J B M,k O G O,k O G S,k B B I,k R B Q,k M O E,k F T L,k B D I,k R D A,k M E E,k Q I O,k G J F,k G J J,k R E L,k R E R]),
  ([N F G L,P D F G,N I L T,P B D F,N E L Q,N D E F,N J M S],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k R B K,k R G O,k R I L,k M B S,k O B R,k D T M,k G I T,k A A M,k B J M,k R F O,k D T O,k G I R,k O G O,k B J F,k F Q O,k F Q Q,k F S B,k F R I,k M T G,k O A I,k D B Q,k J E B,k I A B,k I K S,k J B M,k O I B,k A K K,k R B Q,k R E T,k M F F,k K A I,k Q B D,k D D M,k M S R,k G J F,k R E F]), ([N B L Q,P F J M,N D E F,P D F G,P F G L,N I L T,P B D F,P G J K,P G J M,N J M S],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k I E G,k K D G,k R B K,k R E B,k R I B,k O B R,k D T M,k A A M,k E R J,k D T O,k G I R,k E A F,k O G O,k E A E,k F S B,k F T L,k M S O,k D G B,k R E D,k G J F,k G J J,k R E L]),
  ([N L Q R,N G I K,P D F G,P B D F],[k A A L,k A A O,k A A Q,k G I T,k G E I,k O A I,k I D S,k F Q Q]), ([P D F G,N E L Q,N D E F,N I L T,P B D F,N J M S],[k A A A,k A A B,k A A G,k A A O,k R B K,k R I L,k R I M,k O B R,k A A M,k R I Q,k I E G,k O G O,k I A B,k I K S,k M S R,k K D G,k R B Q,k R E B,k M I J,k R D A,k G F B,k A Q I,k R I O,k F G D]),
  ([N E L Q,N D E F,N I L T,P B D F,N J M S],[k A A D,k A A G,k A A O,k R G O,k R I R,k A A M,k F B D,k O E D,k R F I]), ([N D E F,P B D F,N J M S,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k R B K,k R I B,k R I S,k O B R,k G E A,k G I E,k G I T,k A A M,k M T L,k R F O,k E R F,k B F T,k R B T,k R I I,k I T F,k O G O,k O A B,k O A E,k O A I,k F T L,k E O M,k F D O,k D G A,k A G J,k J S I,k J S O,k R I D,k A J G,k G O F,k J K D,k J K K,k R I J,k R I Q,k G O G,k O G A,k G Q F,k G T O,k F T O,k G B B,k K G M,k K G J,k M Q J,k I E R,k R I G,k I E E,k F E M,k F I B,k M D S,k O F I,k G J J]),
  ([P D F G,N M Q R,N G L Q,N G L M,P F J K,N D F K,P D E F,P I K M,N G Q R,P B D F,N B L Q,P F J M,P G J M,P I O Q,N K Q S,N J K Q],[k A A G,k A A K,k A A O,k A A Q,k K D G,k R E D,k D T M,k F J T,k G J G,k I A F,k M T R,k M D E,k F F A,k G I K,k M F E]), ([N F G K,N K M O,P E J K,P D J K,N I L T,P D E F,P E J M,P G J K,P F I L,N I L M,N D F G],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F S A,k B K G,k R F M,k E J E,k F B O,k F B Q,k K I L,k F B D,k I A I,k D J Q,k D T M,k G I T,k A A M,k F T D,k Q I K,k A Q M,k F K F,k F G T,k G J G,k J B J,k J E B,k O E D,k O A I,k O A O,k M Q E,k I A B,k I K S,k J A L,k K B S,k K E O,k R D R,k R F A,k M G O,k J R L,k E I T,k M L Q,k M O S,k F A I,k L O K,k O E B,k L O J,k F A K,k G I O,k M R B,k L D F,k L O F,k J M F,k J J F]),
  ([P J K M,N F Q R,N E F Q,N K R S,N B L M,N G K O,N D G J,P G I L,P D E F,N G I M,P E J K,P G J M,N F L M],[k A A K,k L D F,k D A D,k L D B,k I A T,k G K B,k E S R,k E A Q,k L O E,k K A K,k F G M]), ([P F I M,P K M Q,P D E F,N F L Q,N D G J,N K M O,P D G K,P A D E,P I M Q,N B L Q,N A L Q],[k A A K,k A A R,k K E R,k J R O,k J R Q,k F A I,k E A Q,k L G T,k G K B]),
  ([P G I L,N K M O,N I L T,P D E F,N D G J,P F G K,P F K M,N M Q R,N B L M,P E J K,P G J M,P E J M,P G J K,P F G I,P F I L],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D A A,k A F K,k I A I,k K A A,k D T M,k G I T,k A A M,k F T D,k B T T,k R D F,k F K F,k F K I,k L B G,k F L F,k G I R,k O E D,k O A I,k O D S,k F K M,k I A B,k I K S,k J A L,k K B S,k K D I,k R F A,k B R O,k M G O,k M I B,k M L Q,k R J D,k G I K,k K F B,k M I A,k F G J,k F M I,k I B D,k E D T,k R J E,k F E D,k O E B,k G G G,k L O J,k F A I,k J G Q,k J R O,k J L E]), ([P D E K,N B F K,N A L Q,P F I Q,P A D E],[k A A K,k A A R,k J G Q,k J R O,k J L E]),
  ([N K M O,P D E F,N I L T,N D G J,P G J K,N I L M,P E J K,P G J M,P E J M,P F I L,P D J K,N D F G,N D F K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O I Q,k R J B,k F F A,k D A A,k F B D,k A F K,k I A I,k G I T,k A A M,k B T T,k F K F,k L B G,k J E B,k O E D,k O A I,k O A O,k F K M,k I A B,k I K S,k J A L,k A K K,k K B S,k K D I,k R J F,k M L S,k Q I K,k G I K,k F G J,k F M I,k K F B,k I B D,k E D T,k R J E,k R J G,k F E D,k F A I,k O E B,k L G T,k G G G,k G Q L,k L O J,k M L Q]), ([P B D F,N J M S,N I L T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R B K,k R I T,k O B R,k D T M,k G I T,k A A M,k B L I,k B M B,k R F O,k I A I,k R F M,k D T O,k G I R,k E A F,k O E D,k O G O,k I A O,k B B A,k F K E,k F K F,k F K G,k J E B,k E A E,k F K M,k F L D,k F K Q,k F K T,k O A I,k O A S,k O D R,k B R I,k I A B,k I K S,k J A L,k J B M,k K B S,k K D I,k K D K,k R E B,k R F L,k B R S,k D D E,k F I M,k F O J,k G F B,k M S R,k I B R,k K I M,k F A D,k F G E,k R J A,k R J I,k M T R,k G J F,k L E O,k L E R,k J M Q,k K E S,k I A Q,k J I D,k J R O,k M L Q,k E F I,k L O K,k K O B])
]
private def rs33 : List (List Lit × List Cid) := [
  ([P F I Q,P J M R,N J M S,P A B D,N A L Q,P D F Q,P D F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k I L Q,k G E A,k J K L,k A A M,k B L T,k O A E,k A R T,k I T F,k J K R,k K R F,k E L D,k G L J,k L A F,k M B O]), ([P G J K,P J M R,N D E Q,N J M S,P A B D,P D G J,P D G K],[k A A B,k A A G,k A A K,k A A O,k A S K,k K J M,k A A M,k G M J,k G L J,k E L D,k M B O,k L A F]),
  ([N D F G,P D F L,N I L T,N B L Q,N J M S,P K M O,N A L Q,N F Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k O B R,k G E A,k M T D,k D T M,k G I T,k A A M,k A G I,k E A G,k E J D,k E J E,k E J F,k E J J,k E K D,k D T O,k G I D,k D O I,k O E D,k O G O,k J K L,k M K E,k O G M,k D O O,k F T L,k K S J,k E K K,k R G G,k E K F,k G F K,k G F M,k G F O,k J O E,k O A E,k R J K,k R J L,k J G G,k I T F,k M J E,k G E Q,k G F B,k E T S,k F A D,k L M I,k E I J,k O D L,k L J L,k J M R,k G K M,k M E L,k E T G,k G G L,k J M I,k L M O,k J F Q,k E K S,k E L B,k K R O,k L A F,k G L J,k M B O]), ([N G J K,P D F G,N B L Q,N M R S,N I L T,N J M S,N J K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k D A F,k F M D,k F R G,k G E Q,k O B R,k G E A,k D T E,k A A M,k F T B,k D A T,k G F M,k G F O,k G F L,k O E D,k O G O,k D A S,k O A E,k O D L,k K F M,k G F B,k I T F,k J Q S,k L M G,k A K T,k E T B,k K G S,k I B J,k K D A,k L D L,k L Q T,k F S M]),
  ([P G I K,P J M R,N B L Q,N J M S,P I K Q],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A Q,k K F E,k D E F,k G E A,k A A M,k J Q K,k O A E,k J D K,k F A D,k I T F,k J B M,k D L L,k L L T,k L I M,k E S J,k I B I,k K B T,k M S R,k L O S]), ([P J M R,N F I Q,P K M R,N J K M,N D E K,N I L T,N J M S,P E F G,N B L Q,P G J M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k D M A,k R J J,k I O L,k O B R,k G E A,k A A M,k D T E,k E J D,k O A E,k O E D,k O G O,k G I L,k I O E,k I T F,k M J E,k M Q A,k F T L,k E J O,k G B O,k K S O,k R J Q,k F Q O,k L M J,k O D L,k F A J,k G A L,k L R D,k K I G,k K D A]),
  ([P I K M,N E L O,N A L Q,N I Q R,P I O R,P D F G,N B D F,P A J M,N D E O,P F J M,P D J M,N D E K,N F K O,P K M O],[k A A D,k A A G,k A A K,k A A O,k A A Q,k D I R,k D I S,k D F M,k L G M,k O B E,k G D J,k A A M,k G D G,k G J J,k O A I,k J J Q,k J J R,k K O B,k K Q J,k I T F,k J B M,k L R E,k E A J,k L I Q,k J L Q,k G K G,k K I F,k E S J,k A E I,k M D R,k L M B,k M Q E,k M D Q,k J M O]), ([P E I K,N G L Q,N I Q R,P E F G,N I K M,P I K Q,N A L Q,N M R S,N B D F,P D F G,N D E K,P F J M,P K M O,N E L Q],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L I J,k J M I,k D T E,k D T M,k A A M,k D T F,k D T O,k G I R,k L M K,k M E E,k G J F,k G J J,k L M Q,k K K F,k K K G,k F S K,k F S M,k E A J,k G K G,k J K L,k E S J,k L L T,k F F K,k F Q O,k J E R,k K S E,k M Q F,k E K L,k K R J,k L A A,k G L J,k M B O]),
  ([N E I K,N I K M,N K Q R,N A L Q,P I M Q,P E F G,P G K L,N B D F,P F J M,N D E K],[k A A K,k A A Q,k E T G,k F M Q,k A O A,k K L G,k E A J,k G K M,k J F A,k L B L,k J M T,k J O A,k F S B,k F L M,k B S R,k L J I,k G K E,k E S Q]), ([N E L Q,P F J M,P K M O,N I Q R,P E F G,N A L Q,N M R S,N B D F,P D F G,N D E K,N K Q R,P G K L,P I O R,P A J M,N D E O,P D J M,N F K O],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k D I R,k D I S,k B R B,k D T E,k A A M,k M T L,k F T L,k D I D,k G D G,k B M E,k B I S,k G A D,k R J S,k R K A,k L M K,k R J T,k M E E,k J B M,k G J J,k O F I]),
  ([N F I Q,P D F G,N A L Q,P K M O,N D E K,N I L T,N J M S,N B L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k O B R,k M T D,k D T M,k G I T,k A A M,k M T L,k A F G,k G I R,k D O I,k O E D,k O G O,k O G M,k M J G,k F A L,k R J O,k B M G,k B I J,k D A A,k I L L,k G A I,k K D F,k B T T,k E L G,k F R O,k R J R,k E J A,k F I S,k G B L,k R K B,k I T F,k O A I,k O F I,k M E E,k G J J]), ([N L Q R,P F J M,P K M O],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k G I T,k M T L,k O A I,k O F I,k M E E,k G J J]),
  ([N I K M,P F J M,P E F G,N A L Q,N M R S,N B D F,P D F G,N D E K,N I Q R,P K M O,N K Q R,P G K L],[k A A G,k A A O,k A A R,k R K E,k D T E,k A A M,k B M F,k F T L,k I T F,k J B M,k G A D,k R J T,k R K A]), ([P F J M,P F I Q,N A L Q,N J M S,N M R S,P D F Q,N B D F,N D E I,P K M O,P E F G,P D F G,N D E K,N I Q R,N K Q R,P G K L],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A R M,k R K E,k R K F,k D T M,k G I T,k A A M,k E J J,k D F M,k M T R,k G I D,k I O E,k I T F,k D G F,k G J G,k A T R,k K R F,k D G E,k K Q R,k E A J,k G L J,k J K L,k J K Q,k R J K,k M B O,k E Q Q,k L A D,k K A T]),
  ([N F L T,P K M O,N B L Q,N J M S,N A L Q,N I L T,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k O B R,k G E A,k M T D,k D T M,k G I T,k A A M,k A F G,k E J J,k E K B,k G I R,k D O I,k M L Q,k O E D,k O G O,k D O A,k O G M,k E K D,k E L T,k R J M,k F T L,k R J O,k R K D,k D A A,k I L L,k B B M,k J M A,k B T T,k E L G,k F R O,k K D A,k R K G,k E E R,k E I J,k G B L,k G B O,k A E G,k M Q A,k O A E,k R J Q,k J M O,k I T F,k F Q O,k L M J,k O D L,k K I G,k G A L]), ([N F J M,P K M O,N B L Q,N J M S,N A L Q,N I L T,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k E I J,k F E O,k G B O,k R B S,k R K I,k O B R,k G E A,k M K L,k M T D,k G I T,k A A M,k E J J,k B O F,k E K D,k D O I,k O E D,k O G O,k B O I,k O G M,k D O O,k F T L,k A R L,k G B L,k G B K,k R J M,k O A E,k R J Q,k R J O,k R K D,k I O E,k I L L,k R J K,k A E G,k F R O,k K T I,k M Q A,k E A Q,k J M O,k K D L,k F Q O,k K I Q,k O D L,k G A L])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P D F G,P K M O,N A L Q,N J M S,N B L Q,N D E K,N I L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k R J J,k R K D,k R K J,k O B R,k M T D,k G I T,k A A M,k B L I,k A F G,k A F K,k E J J,k D O I,k J A E,k O G O,k E L K,k A R O,k K Q T,k O G M,k J M E,k B B M,k R J O,k K D A,k D A A,k I L L,k B T T,k E F J,k R K G]), ([P K M O,N A L Q,N B L Q,N J M S,N I L T,N D E K],[k A A A,k A A G,k A A K,k A A O,k A A R,k R J J,k R K I,k R K K,k A A M,k B L I,k A F G,k E J J,k B O F,k E A G,k O E D,k E L K,k B O I,k L T D,k A R L,k G K M,k R J M,k E T R,k I Q L,k B B L]),
  ([N G J R,P G J K,P I K Q,P I K M,N E L Q,P L M T,N D E I,N B D G,N D E G],[k A A B,k A A G,k A A K,k A A O,k E K I,k E S O,k A A M,k K I I,k K J M,k L M J,k I D E,k L E K,k L K L,k G I K,k J E B]), ([P G J K,P F G J,N D L Q,N I L T,P E F L,P L M T,N K M O,P A B D,N A L Q,N E L Q,N B D G,N D E G,N B D F],[k A A B,k A A G,k A A K,k A A O,k A A R,k I T K,k M D A,k A F G,k J K L,k A A M,k E J J,k F T D,k B B G,k E L L,k O E D,k O G O,k G K M,k F T L,k R K M,k M J D,k M J O,k A R O,k K R F,k A S E,k G L E,k G L J,k J K S,k L K E,k M A S,k M B O,k E L E,k J E B,k M D M,k L A G,k G I K,k G I O,k D F Q,k O E B,k K S F,k M I S]),
  ([N D F G,P E J L,N E L Q,N K M O,N D L Q,N I L T,P L M T,N B D F,N F L Q,N A L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k D I A,k A G I,k E A G,k E J D,k E J E,k O B R,k A F G,k J O K,k D T M,k A A M,k G K T,k J K L,k E L R,k G I R,k O G O,k E T T,k R K O,k M I B,k D A J,k G E M,k G F B,k E K K,k G F S,k L D T,k L M M,k L M G,k M T E,k G K M,k B I L,k J E B,k E T F,k G G E,k O A M,k K K D,k K K O,k J M J,k G L J,k J F Q,k M B E,k M B O,k E K T,k O G I,k L A E,k G F E]), ([N G J K,P D F G,N D L Q,P F J M,N I L M,N K Q R],[k A A A,k A A G,k A A L,k A A O,k G F B,k F G A,k F R I,k A A M,k M T E,k A Q I,k A T Q,k J E B,k K S T,k K M B,k G F K]),
  ([N D E G,P J O R,N I K R,P I K Q,N E L Q,N E G J],[k A A D,k E S M,k E S J,k M O M,k L L T]), ([P D E I,P G I L,N E L Q,N E G J,P I K M,N I L T,N D E K,P J K M,N D L M,N B D F,N A L M,P F J M,N I L M,P M O R,N M Q R,N B L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k A M R,k B O R,k D S J,k E J B,k O B R,k A F G,k A F S,k K D A,k G I T,k A A M,k M T M,k G I B,k A K K,k E L L,k E A F,k O E D,k O G O,k A K L,k K A B,k E A E,k L Q L,k L R E,k F I D,k K B F,k F O B,k B O K,k E E G,k O D R,k F O E,k K D S,k E L T,k D O S,k B B M,k M J G,k M J I,k E L O,k E L S,k L D R,k B D B,k G K M,k J S M,k J J K,k E A J,k E T T,k K L T,k K M S,k L R A,k G B S,k G B B,k D Q E,k O D S,k O G I,k O E B,k R K S,k D I O,k G Q O,k Q I G,k F M A]),
  ([P D E G,P I J O,N M Q R,P E J K,P J K M,N D L M,N B D F,P E G L,P G I L,N B L Q],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k G K G,k I A T,k I B I,k K B T,k A A M,k M T M,k E A J,k L D F,k M S R,k K M E,k L O R,k B Q D,k G B B,k G B S,k O G I,k O A M,k M S F]), ([P D F J,P E G I,N E L Q,P E F G,N I Q R,P G J O,N M Q R,P M O Q,P F J M,N D E I,P J K M,N D L M],[k A A A,k A A L,k A A O,k K K A,k F J I,k K M E,k L M L,k B I L,k B Q D,k L E L,k G B S,k E T F,k M Q B,k O A M,k L L D,k L M A,k F R B]),
  ([P J O R,N I M O,P E F G,N E L Q,P E G I,N I Q R,P G J O,P I J O,N M Q R],[k M Q B,k O A M,k L L D,k L M A,k F R B]), ([P I M Q,N D E Q,N I Q R,N F G K,P G I L,P A B D,P D F G,N D L Q,P J K M,P D J K,N I M O,P E I M,N E L T,N E L Q,P E G I],[k A A G,k A A L,k A A O,k K S M,k M B E,k L M A,k G I T,k A A M,k F F Q,k F R B,k M B O,k O G I,k G M D,k K S E,k F S D,k M Q E,k K T T,k E K K]),
  ([P J K M,N M Q R,P D F G,N D L Q,N E L Q,P M O Q,N A L Q,N B D F,P F J M,N B L Q,N G L M,P I K M,N I L T,N D E K,N I L M,P M O R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k G G I,k O B R,k A F G,k G I T,k A A M,k M T M,k A F E,k A T Q,k B I L,k O E D,k O G O,k G G E,k L E L,k R K R,k K M D,k L E K,k M L S,k E L I,k R K T,k E T F,k Q Q K,k L D K,k R L A,k E S J,k E S M,k L E J,k R L B,k A G R,k E A J,k E K T,k J J I,k J K L,k K K E,k K K Q,k L M L,k G L J,k R L E,k G E J,k O A O,k K L O,k F Q Q]), ([P G I M,P E G L,N B D F,N G I K,P F J K,N D L Q,P I M Q,N E L Q],[k A A D,k A A K,k K T F,k L M A,k K I Q,k E S J,k E A J,k G K G]),
  ([N E G I,N D E J,N B D F,P E G L,P F J M,N G I M],[k A A K,k E S K,k L D D,k G K G,k A L I,k E A J]), ([P D E G,P E G I,N I L M,N K M O,P G J K],[k A A B,k A A K,k D A A,k I A T,k B T T,k Q I K,k I B D,k F M I])
]
private def rs35 : List (List Lit × List Cid) := [
  ([P A B D,P K M Q,N E L Q,N K M O,N J K M,N I L T,P E G I,N A L Q,N G I M,P D F G,P L Q T,P E F G,P E I L],[k A A G,k A A K,k A A L,k A A O,k Q M J,k G K E,k J K L,k G I T,k A A M,k F S A,k O E D,k L M F,k E S R,k M O S,k M Q E,k O E B,k J M F,k G I O,k J I B,k E L E,k K R R,k L A G,k G L J,k M B O]), ([N M Q R,P F J M,N E L Q,N B L Q,N D E K,N D L Q,N B D F,N K M O,N I L T,N A L Q,P D F G,P L Q T,N I L M,N G L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F A I,k G G T,k O B R,k A F G,k D J Q,k D T M,k G I T,k G J Q,k A A M,k F T D,k A K K,k D D E,k G J G,k O E D,k O G O,k R L F,k F T L,k R K R,k B G L,k B O T,k G I K,k I L L,k K A D,k D F Q,k J M L,k L I O,k L J O,k L M J,k M O D,k O D J,k E L G,k R L G,k R L I,k R L J,k R L K,k E A J,k E A K,k K I E,k K I G,k K S T,k K T B,k A D S,k K D A,k O F D,k L R D,k L R E,k F R R,k G D F,k K M S,k L Q R,k O E B,k G B S,k E G D,k M O R]),
  ([P E G I,N L M Q,N B D F,N I M Q,P I K Q,P L M T,P D F G,N I L M,N K M O,P G J K,N E L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k F M S,k G E F,k R L J,k L L T,k D E F,k I L L,k D T M,k A A M,k A K T,k D T O,k G I D,k G I R,k J D K,k D R E,k M T G,k F R Q,k F Q Q,k K J G,k I D E,k L E E,k L G E,k L K I,k L K L,k F S O,k E S M,k E T I,k L K K,k M M Q,k G K M,k G B Q,k E A J,k K M I]), ([P F J M,N G L Q,P L M T,N B D F,N K M O,N E L Q,N B L Q,N D E K,N D L Q,N I L T,N A L Q,P L Q T,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k D I A,k D D T,k O B R,k A F G,k D T M,k A A M,k O D A,k E L R,k G I R,k O G O,k B Q I,k F T L,k B B T,k R K Q,k R K R,k R L L,k J D S,k J E B,k F M S,k M T G,k R L M,k E G B,k F L O,k M M T,k Q I I,k G S B,k J S M,k L I J,k E T I]),
  ([N J K M,N E G I,P E F J,N G L Q,N K M O,N M Q R],[k A A R,k G A J,k G I K,k F T D,k L B J,k M O D]), ([N E G I,P E F K,N B L Q,N B D F,P E F J,N G L Q,N K M O,N F I M,N D L Q,N I L M,P J O Q],[k A A D,k A A G,k A A K,k A A L,k A A O,k F L R,k B D O,k E S J,k F L K,k A A M,k F M E,k M T F,k A T Q,k D D E,k J E B,k G A B,k R L Q,k M O G,k G D B,k L D E,k L D I,k K F F,k R L A,k J Q K,k E T T]),
  ([P D E G,N I L M,N K Q R,N B L Q,N K M O,P E G I],[k A A A,k A A K,k A A L,k R L J,k F M E,k G F B,k J Q S,k K F L]), ([N G J K,P L Q T,N B L Q,N D E G,N E L Q,N K M O,N D L Q,N I L T,P L M T,N B D F,N F L Q,N A L Q,P I J M,N F J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k G E M,k D I A,k O B R,k A F G,k D A J,k D J Q,k F R I,k A A M,k B O S,k M T M,k D E L,k D A I,k B Q M,k O E D,k O G O,k E S R,k B Q B,k G A T,k E L O,k L M G,k M T E,k A T Q,k J E B,k G B K,k G D B,k G G E,k O D D,k L E A,k O G I,k R K Q,k K G S,k K M D,k K D A,k F S D,k L Q S]),
  ([P J K M,P D F K,N B L Q,P E G I,P M O Q,N E L Q,N I Q R,P J O R,P E F G,N D E G,N I L M,P G J K,N K Q R,N F J M],[k A A A,k A A G,k A A L,k A A O,k A A Q,k A A R,k B O S,k A A M,k M T M,k F T L,k G A O,k G A T,k D G B,k L M D,k M T E,k L M B,k E D T,k E S M,k J E B,k B S K,k M Q B,k G D B,k O A F,k R L D,k B E F,k I A B,k L M L,k B E E,k K K B,k J L Q]), ([N M Q R,N D E G,N K M O,N B L Q,N E L Q,P E G K,N J K M,N I L T,P E G I,N A L Q,P D F G,P L Q T,P E I L,N D L Q,P G J M,N F J M],[k A A A,k A A B,k A A G,k A A L,k A A O,k G I K,k G B K,k O B R,k D J Q,k A A M,k L M F,k L M E,k B Q M,k O G O,k F S A,k E S M,k G B S,k K S Q,k M Q I]),
  ([P L Q R,N A L Q,N I L T,N B L Q,N J M S,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k R J J,k R K L,k O B R,k G E A,k D T M,k A A M,k B L I,k A F G,k D J Q,k D T O,k G I D,k G J O,k I O E,k I T F,k J A L,k J B M,k O E D,k O G O,k O G S,k O I A,k D D K,k F T L,k D I A,k R L O,k B L L,k B Q M,k E J O,k E L M,k B Q B,k G B Q,k G B S,k E J S,k E L O,k R L R,k R L S,k E S T,k R L T,k D A A,k B E J,k R K Q,k A K T,k I L L,k R M A,k F R M,k G A J,k K I E,k L B M,k R M B,k J D S,k J E B,k R L M]), ([P D F G,N I M Q,N B D F,N D E G,N D E K,N L Q R,N J L M,P I K Q,N I Q R,N L M Q,N K M O,P G J K,P E G K,N B L Q,P F G I,N D M Q],[k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k K I R,k K G R,k K T L,k G I T,k A A M,k F O A,k G E I,k O A I,k I L J,k K J G,k K D D,k L S M,k R L M,k K M R,k O E S,k O F R,k F S R,k F R R,k F T O,k L S E,k L S A,k L S G,k E S M,k E T I,k M Q B,k G K M,k G B S,k E A J,k K M I]),
  ([P M Q R,P G J K,P I K Q,N B D F,N D E G,N D E K,N L Q R,N J L M,N I Q R,N K M O,N B L Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D R L,k E S J,k D T M,k G I T,k A A M,k F O A,k O A K,k D R O,k G I R,k O A I,k I O F,k I T G,k D G B,k L M T,k L O A,k F Q Q,k B S T,k E S R,k R M E,k A G I,k E A G,k E J D,k G K M,k M E B,k E T I,k E K G,k L K L,k K J M,k G L E]), ([N D F G,P G J K,N B L Q,P I K M,P K M Q,N I K O,P E I L,N B D F],[k A A B,k A A K,k A A R,k A G I,k E A G,k E J D,k G K M,k M E B,k E T I,k E K G,k L M J,k K J M,k G L G]),
  ([N J K M,N D E G,N A L Q,N B L Q,N J M S,N I L T,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R K L,k R M D,k D J I,k O B R,k E S J,k G I T,k A A M,k D J Q,k F A I,k F T D,k G E M,k F O A,k G E I,k O A I,k O E D,k O G O,k O A G,k F A L,k F T L,k G I O,k R M F,k O E B,k G I K,k B I I,k D F Q,k I Q O,k J M L,k O D J,k R M G,k K D E,k B T A,k E I R,k F Q Q,k A K T,k I L L,k B S T,k J O A,k K J G,k F R M,k E S R,k K D D,k A D S,k L M J,k L S M,k E G G,k E T I,k L F I,k J M J,k A O G,k G K M,k K D A,k F S R,k E A J,k L A M,k K M S,k E A S,k G B S,k I F K,k M O R,k E G D,k L K T,k L Q J,k O F D,k F G I]), ([N A B D,P G J K,N B D F,N D E G,N D E K,N L Q R,P I K Q,N I Q R,N K M O,N B L Q,P J K M,P I J M,P D F G],[k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A J,k E A K,k E D O,k K G F,k G I T,k G E I,k A B J,k L B A,k O A I,k K G G,k B M G,k A T S,k G A I,k E B G,k A I I,k L A T,k E B A,k K D R,k K O T,k K Q A,k F S R,k G B S,k L A S,k O A F,k E A S,k B S L,k F F J,k F Q K,k B S K,k I F G,k K J G,k E S M,k D E L,k K D D,k L E K,k R M F,k B I L,k G G T])
]
private def rs36 : List (List Lit × List Cid) := [
  ([N G J O,N D G J,N A E I,N L Q R,P A B D],[k A A D,k A A Q,k E K G,k F G F,k J E R,k O A F,k F F J]), ([N I J O,P G J O],[k A A D,k B S K,k B S L]),
  ([P B D G,P L M Q,N G Q R,P E G L,N I K O,P J K M,P D J K,P A B D,P D I L,N A L Q,P I K M,P E G I,N A E I],[k A A A,k A A G,k A A O,k A A Q,k A A R,k J K O,k J E R,k A A M,k M T M,k B M J,k F D O,k F F L,k J E B,k B M I,k J E Q,k L E J,k G D B,k E J S,k J M M,k J I T,k J J A,k K L B,k E K R,k I R J,k L A L,k O G I,k F T O]), ([N M Q R,P A B D,P D F G,P M O Q,N A L Q,N B D F,N B L Q,P I K M,N I L T,N D E K,P M O R,P E G L,P J K M,P E G I,N J M O,N L Q R,P G J K],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G J K,k J K L,k G I T,k A A M,k F I F,k F O A,k F T T,k G E I,k M T M,k O A B,k O A J,k A F E,k D G R,k K G I,k O A I,k O E D,k G K M,k F J D,k J J I,k B M J,k E O M,k E T I,k E T R,k J J J,k K L S,k B O J,k J J M,k B E D,k A I G,k R M K,k I R L,k E L F,k R M L,k O A F,k A T I,k G B S,k A T G,k B Q K,k R M M,k E K E,k J S E,k K L R,k K S K,k F Q Q,k K J G,k A O T,k A Q A,k R L F]),
  ([P G J K,P D F G,P I J M,N B D F,N D E G,N D E K,N L Q R,N K M O,N B L Q,N A L Q,N I L T,P J K M],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k D E B,k O B R,k E S J,k D J O,k D T M,k G I T,k G J Q,k A A M,k F O A,k G E I,k G J G,k O A I,k O E D,k O G O,k B D S,k F T L,k R M J,k R M O,k I T G,k R M F,k L M T,k D E L,k F Q Q,k I L J]), ([P D F G,N D E G,P I J M,N B D F,N I L T,N D E K,N L Q R,N K M O,N B L Q,N A L Q,P J K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A K T,k R M Q,k O B R,k A A M,k G E I,k M T M,k O A B,k B L I,k F R I,k O G O,k B S F,k G F E,k B J F,k G F B,k K J I,k O F R,k O G I,k I L J,k I D E,k O D D,k M T E,k L E F,k J E B,k G F K]),
  ([N D E G,N A L Q,N I L T,N D E K,N B L Q,N J M S],[k A A A,k A A B,k A A D,k A A K,k A A Q,k R J J,k R K L,k R M D,k R M I,k G E A,k F I F,k F O A,k R M R,k E A G,k E J D,k G K M,k Q M D,k E T F,k L E L,k G L E,k F A O,k K J O,k A E B,k E K O,k A E D,k J J A]), ([P A B D,P J K M,N A L Q,P I K Q,N L Q R,P D E G],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G K E,k G K G,k G K I,k G K K,k J K L,k G I T,k A A M,k F I F,k F O A,k F T T,k M T M,k F L K,k F M K,k O A I,k M A G,k G K M,k O A F,k A F A,k F K F,k L A I,k E T I,k F J B,k A F B,k L E B,k L I R,k A T D,k J J D,k J J E,k J B O,k K K Q,k E K R,k G G T,k L A B,k M A F,k F T O,k O G I]),
  ([N A B D,N I K O,N B L Q,P I K Q,P F J O,N D I J,N B D F],[k E A T,k E A J,k K D R,k K Q A]), ([N A L Q,N D E K,N I L T,N B L Q,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R K L,k R M D,k R M S,k O B R,k G I T,k A A M,k F T D,k F O A,k G E I,k A M F,k K B T,k O A I,k O G O,k B S F,k I A T,k F T L,k I B B,k F L K,k F M E,k O A F,k A S L,k G B S,k A S F,k R O A,k G K I,k G K M,k R M T,k E T I,k L I R,k L K R,k J B O,k G I K]),
  ([P D E G,N J K M,N J M S,N L Q R,N B L Q,P I K Q,P A B D],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G E A,k G K E,k G K G,k G K I,k G K J,k G I T,k A A M,k F O A,k O A E,k F L K,k F M K,k O A I,k G K M,k O A F,k A K D,k E T I,k G B S,k A K E,k L I R,k B Q D,k J B O,k J S S,k G I K,k E Q A,k L K R,k R K E,k F T D]), ([P K M O,N J M R,N K L T,N L Q R],[k A A L,k A A O,k R K E,k G I T,k A A M,k G B L,k D O I,k O G M]),
  ([N J K M,P A B D,N B D F,P I K Q,N D E K,N L Q R,N I Q R,N K M O,N J M S,N B L Q],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k G E M,k R O D,k D J I,k G I T,k F O A,k G E I,k F T D,k E S J,k R M F,k O A I,k G K M,k G I K,k E T I,k I Q O,k R M G,k L M J,k F Q Q,k G L G,k K J G]), ([N F J M,N M Q R,N I L T,P I J M,N J K R,N K M Q],[k A A O,k G B K,k G D B,k A A M,k O D D,k B O O,k O G I,k G B B]),
  ([P D E L,P E F G,P E I M,N K M Q,N M Q R,P I K Q,P E G I,N L Q R,P A B D,N B L Q],[k A A E,k A A K,k A A L,k A A O,k A A Q,k A A R,k G G E,k G G R,k G J K,k A G D,k G K O,k G L E,k G L G,k G L J,k G I T,k A A M,k G M L,k L E G,k L E J,k L S I,k O A I,k O O G,k E T I,k F Q Q,k L S G,k K M A,k F T O,k G E J,k O G I,k M B E]), ([P M Q T,P B D G,P F K M,P D F K,P A B D,P E G L,P L M Q,P E L M],[k I R J,k G S I,k K L B,k J I T])
]
private def rs37 : List (List Lit × List Cid) := [
  ([P D F G,N G Q R,P A B D,P A L Q,N K M Q,P D F K,P E G L,P E I M,N M Q R,P I K Q,N B L Q,N D E G],[k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k G D B,k A K T,k E S J,k G J K,k G I T,k A A M,k D F G,k D G R,k I A B,k K L J,k G E I,k O A I,k R O I,k K J G,k K K L,k F Q Q,k K J L,k E K E,k R O J,k O G I,k F T O,k L T A,k G S K,k A E A,k J K I,k J J A,k L A L,k E K R]), ([P F G J,P L M Q,P A B D,P J K M,N B E I,N F L M,N L Q R],[k A A A,k A A B,k A A K,k A A O,k A A Q,k M D M,k Q M D,k A A M,k F I F,k M T M,k O A B,k E M J,k G F E,k L E L,k O G I,k G L E,k G S I,k K J O,k J J A,k E K O]),
  ([N D E L,P M Q T,P D F K,P A B D,P F K M,P L M Q,P D F I,P F I L,N I K O,P D F G,P G I L],[k A A D,k A A K,k A A R,k K K L,k K J G,k B M D,k M A F,k F Q Q,k G K K,k K J L,k K J A,k E K E,k R O J]), ([P M Q T,N M Q R,P J K M,P E I M,P A B D,P I K Q,P E F G,N L Q R,N B L Q,P D F K,P D F I,P D F G],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k J B T,k G J K,k G J S,k K G F,k G I T,k F T T,k G E I,k G D B,k L B A,k O A I,k E R T,k R O M,k J J D,k R O I,k G T L,k E S J,k L D I,k G K G]),
  ([N E G I,P I K R,P A B D,P A L Q,N B E Q],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k E M A,k E S J,k G I T,k A A M,k A J D,k G K K,k I A B,k M A G,k F I F,k F O A,k O A I,k G K M,k E T I,k L O Q,k G T O,k A E T,k J K J,k J J E,k L A B,k E K R]), ([N M Q R,P A B D,P A L Q,P E I M,P I K Q,N B L Q,P E I Q,P J K M,N B D F],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G J K,k M T A,k A A T,k A F G,k G K O,k G I T,k A A M,k B G A,k M T M,k E J J,k I A B,k E Q L,k O A I,k B M J,k E O M,k E T I,k B M I,k A J R,k G M S,k E J S,k K F D,k R O L,k E J D,k E L G,k R O O,k O G I,k F T O,k L S G,k A J I,k R O Q,k A M A,k B D S,k B E D,k R O K,k I R L]),
  ([P A B D,P A L Q,N B D F,N K Q R,N B L Q,N D E K,N I Q R,N K M O,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k G I T,k G J Q,k A A M,k F T L,k I A B,k F O A,k G E I,k O A I,k O A J,k R O F,k G K M,k E T I,k E T O,k E T R,k R O R,k I A D,k I T G,k J B O,k J E B,k J O J,k L I R,k L K L,k G K I,k G L E,k E S J,k L M T,k F F L,k F Q Q,k G M D,k K J G,k E J D,k M E B,k Q M D,k E K G,k E G F,k K J M,k L O B,k G F B]), ([N L M Q,N J L M,N B D F,N K Q R,N D E K,N L Q R,N D E G,N I Q R,N K M O,N B L Q,N I L M],[k A A A,k A A R,k G J D,k M T E,k F T L,k G F B,k R M F]),
  ([P J K M,N D L Q,N I L T,P I J M,N B D F,N A B D,N D E K,N L Q R,N B L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A G,k E A K,k E A M,k O B R,k M T D,k K G F,k G I T,k A A M,k G E I,k M T M,k O A B,k L A R,k L B A,k O A I,k O E D,k O G O,k E I O,k B M G,k F T L,k G A I,k L A T,k E B A,k I F O,k K D R,k R O A,k K O T,k G B S,k A E K,k O A F,k F L K,k F Q K,k I A T,k G S M,k R M J,k D E L,k R K R,k R O T,k R O G,k J E B]), ([N D E K,N B L Q,N I L T,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R O B,k O B R,k G E A,k G I T,k A A M,k A D A,k I A B,k O E D,k O G O,k G E I,k O A E,k O A I,k F T L,k R O E,k B M J,k D J Q,k F T D,k R O S,k G A I,k A B F,k A B K,k E A G,k E A J,k E A M,k A I I,k L A O,k L A R,k L A T,k R Q A,k E D D,k E I O,k E B A,k D J I,k G A J,k G E M,k I F O,k K D R,k K J K,k I J A,k R O A,k K O T,k K D D,k F R M,k A E R,k G B S,k F S R,k J G T,k O A F,k L A S,k F L K,k R M L,k E A S,k G Q O,k I F K,k E S M,k R M F,k L M E,k L S A,k G I K,k F G I,k O D J,k O F D]),
  ([P K M Q,P E G J,N E L Q,N G J R,N J M S,P D F G,N K M O,N I L T],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A R,k D J Q,k A A M,k M T M,k F T D,k G E M,k O D J,k I L L,k F R M,k F R R,k L M E,k O F D]), ([N L Q R,N A B D,N I L T,N D E G,N B L Q,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R Q B,k O B R,k E S J,k G E A,k K G F,k G I T,k A A M,k F O A,k M T L,k A B F,k E A G,k E A J,k E A M,k E A O,k K D B,k O A E,k A O Q,k O A I,k O E D,k O G O,k A K T,k A L R,k B I E,k R O E,k A T O,k F T L,k L R I,k L R F,k E B G,k B F J,k L L B,k B T R,k E D D,k A I I,k B F K,k E T R,k F Q Q,k E T D,k L A Q,k L A R,k L F I,k I B L,k K E O,k B E L,k B D G,k E I O,k D E L,k F S B,k L F J,k A E K,k G B S,k M Q B,k E S M,k L Q R,k R Q D,k Q J I,k J D S,k J E B,k M T E,k G F B,k G S Q,k R L M,k F R R,k O E S]),
  ([P M Q R,N K M O,N B D F,N E L Q,P L M T,P E G I,N I L M,N K Q R,P D F G],[k A A A,k A A G,k A A O,k A A R,k A A M,k F T L,k J D S,k J E B,k M T E,k R L M,k G F B]), ([N K M O,P D F G,N J M S,N I L T,N D E G,P D F J,N B L Q,P L M T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k R J J,k R Q B,k D I A,k O B R,k E S J,k A A M,k M T L,k A G A,k K D B,k O E D,k O G O,k B I E,k F T L,k L R I,k R Q F,k B F J,k B T R,k G G T,k E T D,k A K K,k B E E,k K A E,k F Q A,k K E B,k K Q I,k G B S,k M Q B,k E S M,k L Q R,k R Q D]),
  ([N A B D,N D E G,N B L Q,N I L T,N J M S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R Q B,k R Q E,k O B R,k E S J,k D T M,k G I T,k A A M,k A B F,k E A G,k E A J,k K D B,k D T O,k G I R,k O E D,k O G O,k O G S,k A K T,k F T L,k L R I,k R Q G,k L R F,k B F J,k D G B,k B T R,k D J R,k D O I,k E D D,k E O B,k E T D,k O G M,k A F Q,k B E E,k R J O,k K D R,k K D T,k I J A,k F R O,k M Q A,k G B L,k K L G,k K Q M,k M T R,k G J F]), ([P A B D,P D E K,N K Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k G L B,k D J J,k A A M,k M T L,k B G J,k F O T,k B G K,k F A A,k I A B,k F O J,k J G G,k J O D])
]
private def rs38 : List (List Lit × List Cid) := [
  ([N G J K,N B L Q,P D E G,N K Q R],[k A A A,k A A K,k A A L,k G F B,k F M E,k K F L,k J Q S]), ([P J K Q,N J K M,N B L Q,N J M S,N I L T],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A Q,k D J S,k R Q B,k D E I,k J D B,k A A M,k K D B,k D E G,k R Q J,k J D K,k B G R,k R Q I,k B G S,k B I A,k F A F,k R Q K,k F O G,k F O O,k J Q K,k M M I,k O D L,k K F E,k I A T,k F L M]),
  ([P K M O,N B L Q,N J M S,N I L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k R J J,k R Q B,k O B R,k M T D,k D T M,k G I T,k A A M,k A G A,k K D B,k R Q L,k D T O,k G I R,k D O I,k O E D,k O G O,k K E D,k O G M,k F O J,k F T L,k G A T,k G F B,k R Q J,k I B R,k B F J,k D A A,k E A J,k R Q I,k F A D,k B T T,k A L I,k K J Q,k A F O,k L R B,k I B D,k K D O,k G B L,k K Q O,k L D G,k G J F,k M O I]), ([N J K Q,P D E G,N B D F,N B L Q,P B D L,N K Q R,N K M O,P D E I,P D F J],[k A A B,k A A G,k A A K,k A A O,k A A R,k F O J,k G A T,k G F B,k A F O,k K B T,k A A M,k F T D,k F T L,k I B R,k G R G,k K J Q,k A L I,k K D O,k L B K,k L B M,k G K G,k I B F,k I B I,k I B L,k A B B,k M S R,k R L J,k L O L,k L B J,k E D I,k M M T,k M O D,k A K K,k J E B,k K A Q,k G I K]),
  ([N B L Q,N J M S,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R Q B,k R Q M,k O B R,k M T B,k D T M,k A A M,k B L I,k A F G,k A G A,k K D B,k G I R,k O E D,k O G O,k E L K,k J R B,k K E D,k F T L,k R Q J,k L R G,k L L A,k A T J,k B F J,k D E F,k E A J,k R Q I,k B O K,k B R A,k E B E,k E T R,k J D K,k R Q K,k E L T,k E L S,k R Q O,k B G R,k D K I,k M M I,k B D F,k F A F,k B I D,k I A T,k J Q K,k F O R,k F L K,k A J T,k O A F,k I G I,k I K A,k O G S,k D I A,k M T E,k R L R,k A K K,k B B K,k K A B]), ([P D F J,P D E G,N L Q R,N D E J,N D G I,P F J O],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A R,k A L I,k K O L,k B Q D,k G I T,k L B K,k O A I,k I B G,k B M J,k M Q L,k G A I]),
  ([P I K R,N E Q R,N I K O,P A B D,P D I L,P A L Q,N E G Q,P E I K],[k A A G,k A A K,k A A O,k L O Q,k A A M,k G T O,k A E T,k J K J,k J J E,k L A B,k E K R]), ([N E G I,P J K Q,P I K Q,N L Q R,P I K M,N B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k E M A,k E S J,k F L K,k D F F,k F L S,k A F G,k D K I,k G I T,k A A M,k F I F,k F O A,k F T T,k E J J,k A F L,k J O K,k O A F,k E L L,k O A I,k F O R,k G B S,k B M J,k F L O,k I B T,k B Q R,k B M I,k I F F,k B Q E,k E J S,k R Q R,k E A J,k G K G,k G K I,k G K J,k G K K,k G K M,k L E B,k M A G,k E T I,k M T E,k L D J,k L K R,k B R E,k D K A,k R M T,k R Q S,k F T O,k O G I,k G T L,k R O M,k J J D]),
  ([N K M Q,P L M Q,N I K O,P I K M,P E G I,P E I M,P A B D,P D F K,P E F G,P D F I,P F I L,P D F G,P G I L,P K R S,P F K Q],[k A A G,k A A K,k A A O,k D M J,k B R E,k G K O,k A A M,k E T I,k J E B,k O G A,k O G I,k B D Q,k Q M I,k R O M,k I R I,k G L E,k G L J,k J I K,k E O K,k L E J,k M B E,k G Q E,k F Q Q,k G E J,k K A M]), ([P K M Q,P D F G,P G I L,N I K O,P A B D,P I K M,P E G I,P E I K],[k A A K,k I Q O,k L M J,k F Q Q,k G L G,k K J G]),
  ([N D E L,N G Q R,P A B D,P E G I,P I K M,P E I M,P D F K,P E F G,P D F I,P D F G,P F K Q,P I K Q,N L Q R],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k K R G,k D F F,k G K O,k G I T,k A A M,k F I F,k F T T,k G E I,k O A I,k K J G,k E T I,k F Q Q,k R R B,k K J L,k L M T,k E K E,k I T G,k G J K,k R R A,k F T O,k L T A,k G S K,k A E D,k J K I,k J J A,k L A L,k E K R]), ([N D F J,P G K Q,N L Q R,P I K Q,P I K M,N B D F,N I M O,P J K Q],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A G R,k E A J,k E J Q,k E J R,k R Q T,k A F G,k G I T,k A A M,k F O A,k F T T,k G E I,k E J J,k E K T,k B Q E,k G K E,k E L L,k O A I,k G K M,k K R A,k B M J,k E T I,k E T O,k I R L,k B L R,k B M I,k B B B,k B D Q,k Q M D,k E J S,k E J D,k E L G,k R R B,k R R D,k D B K,k G L E,k G L G,k L E G,k L K G,k L S B,k R R A,k F S D]),
  ([P A B D,P E F J,P I K Q,N L Q R,N D E G,P G J K,P J K Q,P D E L],[k A A A,k A A D,k A A K,k A A L,k A A O,k A A Q,k E S J,k G L G,k G L J,k D K I,k A A M,k G E I,k O A B,k L L K,k L L T,k L M D,k L L M,k M A T,k G B B,k E S M,k G B S,k O D S,k M O M]), ([N K R S,P E F J,N D E G,P E G K,N K M R,P D E L,N F G J,N I L T,P J K Q,P D F J,N J K R],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k B A J,k D K R,k G B B,k G J B,k E S J,k A G D,k G I E,k G I T,k F T O,k D K Q,k K S I,k K S S,k K T O,k L L K,k F R R,k I D Q,k I G I,k I O F,k I D G,k I D I,k L T A,k O A I,k G J K,k F Q Q,k I D D,k L E E,k L E I,k G I O,k O B I,k O G T,k D R G,k L R M,k L G F,k E S M,k G B S,k M O R]),
  ([P D E L,P J K Q,P G J K,N I L T,N K M R,P D F J,N B D F,P E G I,P B L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k D E I,k A G D,k D K I,k G I T,k A A M,k M M I,k M T L,k D E G,k A G B,k I K S,k I A T,k A J G,k O A B,k O A I,k I I S,k B M J,k G A I,k L T B,k B S T,k E S R,k B E G,k I B R,k A L I,k R R F,k E A G,k I L L,k R R G,k O D S,k O G A,k I D I,k L L M,k L M D,k G B S,k R K S]), ([P J K Q,P G J K,N I L T,N B D F,P B L Q,P I K M,N I M O],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k D A M,k D E I,k G I T,k A A M,k M M I,k D A K,k D E G,k I K S,k O A G,k O A I,k R Q T,k R R E,k B M J,k R R I,k B M I,k K J K,k K J M,k B Q A,k A Q J,k G B S,k K J G,k O A F,k F Q K])
]
private def rs39 : List (List Lit × List Cid) := [
  ([P E G I,P A B D,N I K O,P D I L,P E L Q,P D F K,N D E L,P D F I,P F I L,P D F G,P G I L,P I K Q,P I K M,P E I K],[k A A D,k A A E,k A A G,k A A O,k A A R,k B E A,k K J G,k R R B,k D F F,k A A M,k B E R,k F Q Q,k I R L,k K J L,k L E J,k L M T,k E K E,k I T G,k G D B,k G J K,k R O J,k O G I,k F T O,k L T A,k G S K,k A E D,k J K I,k J J A,k L A L,k E K R]), ([N D E L,P F J K,P I K Q,P I K M,N B D F,N L Q R],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k F A O,k K J K,k A F G,k G I T,k A A M,k F I F,k F T T,k G E I,k E J J,k E A J,k E J Q,k E L L,k O A I,k A O B,k B M J,k E T I,k B L R,k B M I,k Q M D,k E J S,k E J D,k R R K,k E S J,k G K I,k G K J,k G K K,k L E B,k L I R,k L K R,k M A G,k J B O,k G D B,k G G T,k G I K,k R O M,k R M T,k O G I,k R Q S,k F T O]),
  ([N E G I,P K R S,P I K Q,P I K M,P D E L,N B D F,N L Q R,N D E J],[k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k E M A,k E S J,k F L K,k D F F,k G I T,k A A M,k F O A,k A F L,k O A F,k O A I,k O F R,k G B S,k F L O,k I D E,k I F F,k R Q R,k E A J,k G K G,k G K J,k G K M,k J J D,k E T I,k L D J,k L K L,k L K R,k G T L,k O G I]), ([N D F J,P K R S,N B D F,N K M O,N I L M,N K Q R,P E G I,N L Q R,P D E L],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A J,k E J Q,k A G D,k G I T,k G J Q,k A A M,k F O A,k F T D,k F T L,k G L E,k G L G,k G L J,k O A I,k O A J,k O F R,k G K M,k L E J,k B M J,k G M M,k E T I,k E T O,k F Q Q,k B L R,k L K L,k L M J,k Q M D,k J E B,k O G I,k E J D,k M B E,k K M A,k G E J]),
  ([P M Q R,N I L M,N B D F,P D F J,P L M T,N E L Q,N K M O,N K Q R,P E G I],[k A A G,k A A O,k R Q F,k A A M,k E A G,k J E B,k O K O]), ([N I K R,P F J K,N I L T,N J M S,N D E J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R Q Q,k O B R,k G E A,k G I T,k A A M,k M T L,k F T O,k D G F,k I K S,k O G O,k O F R,k O G A,k F O A,k G E I,k O A E,k F T L,k D I A,k R O E,k F T D,k R R L,k I D E,k I D I,k R R M,k I A T,k R R O,k A L I,k R R Q,k L E I,k G I K,k L M J,k E T I,k L F J,k G K M,k G B S,k E A G,k R K S,k L Q I,k R Q D]),
  ([N E L Q,N G I M,N I M R,N D E G,P E F J,P G J R,N L Q R,P I K R],[k A A L,k A A O,k A A Q,k L S A,k L S G,k G I T,k E S M,k O A I,k M O R,k L F J,k G B S]), ([N E L M,N D E G,P E F J,P E G K,P G J R,P D E L,N I L T,N L Q R,P I K R,N K M R,P E F G,P F G I,P F J K],[k A A I,k A A K,k A A O,k L E E,k L E I,k G I E,k A A M,k G I O,k O E B,k R R S,k I D I,k O G T,k D R G,k L R M,k L G F,k E S M,k G B S,k M O R]),
  ([P E G I,P E F J,N L Q R,P G J R,P I K R,P D E L,N I L T,N K M R,P E F G,P F J K,P D F J,N E Q R],[k A A G,k A A K,k A A L,k A A O,k A A Q,k L S T,k L T A,k G I T,k A A M,k G E I,k A Q M,k O A I,k O E D,k I A T,k F Q Q,k K I E,k I L J,k R R T,k A O S,k I D D,k G G T,k I D K,k I K T,k L M S,k K F T,k L S A,k L S G,k E S M,k L F J,k M Q B,k G B S]), ([N A B D,P I K R,N L Q R,P D E L,N I L T,N K M R,P F J K,N E Q R,P G J K,N D E J,N B D F],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k E A G,k E A J,k D E J,k A F G,k G I T,k A A M,k I L L,k A L I,k O A I,k O D I,k E L G,k L B K,k F R R,k R S A,k E S J,k F L O,k I B G,k M Q J]),
  ([P G J K,N J M S,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k R Q Q,k O B R,k G E A,k G I T,k A A M,k I K S,k O G O,k F O A,k O A E,k O A I,k F T L,k R O E,k D F L,k F T D,k O A G,k R R J,k F O J,k G A T,k I B R,k R R L,k R R R,k A G D,k A G B,k A J G,k I I S,k R S B,k G K M,k G L G,k E T I,k L S G]), ([P D E L,P E I L,N B D F,N I J O,P F G J,P G J M,P J K M,P L M Q,P M Q T,P L M T],[k A A A,k A A K,k I L G,k A G D,k L E L,k I G F,k E T F,k K M B,k G K M,k E A G]),
  ([N J M S,N I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k R J J,k R Q Q,k R S D,k O B R,k G E A,k G I T,k A A M,k B L I,k F R I,k I K S,k O G O,k B J F,k E I S,k F I F,k F O A,k G E I,k O A B,k O A E,k O A I,k Q M D,k G F B,k G F E,k R O E,k E I B,k O F R,k G E M,k A E M,k D I A,k M T M,k M T E,k O G I,k J E B,k G T B,k O D D,k G F K,k R S E,k A O B,k K J G,k E T F,k E A G,k I I B,k R O L]), ([N I J O,N L Q R,N J L Q,P J M S,N D E L,P A B D],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A R,k G J E,k F A O,k D E E,k K J O,k F Q K,k A A M,k F I F,k F T T,k G E I,k B L I,k F D O,k E F E,k E K O,k E A E,k K J G,k G L S,k A B G,k J J A,k E J F,k G O T,k G S J,k M D T,k O B F,k G G O,k E Q I,k O E I]),
  ([N L Q R,P A B D,N I L T,N D E L],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k A A R,k R S F,k D D T,k K J O,k G I T,k A A M,k F T T,k G E I,k O A D,k O A I,k D L B,k B M J,k F D O,k F I A,k G A I,k G L S,k D E M,k R S G,k D F A,k Q M D,k O D I,k E J D,k D L R,k K J G,k O A E,k F Q J]), ([N B D F,P A B D,N I L T,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R S F,k R S I,k D D T,k O B R,k D T M,k G I T,k A A M,k E J J,k J D F,k D T O,k E A F,k I A B,k I T F,k J B M,k O E D,k O G O,k E A E,k K R F,k F T L,k M J G,k D E F,k O D R,k E J S,k O D G,k K R G,k D L Q,k M K M,k D L A,k J D T,k E J O,k B I L,k K J K,k K K L,k G A T,k G D B,k J O D,k K R O,k L M G,k M T M,k J G G,k E F G,k E K T,k F I J,k E T S,k A B I,k J F Q,k L I L,k L J L,k J L M,k J M I,k A M G,k A O F,k E S J,k E T G,k E T K,k M T R,k O D S,k G G L,k E Q O,k M E L,k E J F,k K G S,k F R G,k L M D,k M O T,k J F O,k J M F])
]
private def rs40 : List (List Lit × List Cid) := [
  ([P D F G,P A B D,P B D F,N A L Q,P J M Q,N G L Q,N I Q R],[k A A B,k A A D,k A A K,k A A L,k G L O,k G L Q,k J E I,k F J J,k F Q J,k F R F,k M F B,k G J S,k J O E,k J M F,k E R R,k J G I,k E S J,k F E G,k G K G,k L B K]), ([N F G J,P A B D,N D E L,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k R S F,k R S I,k R S J,k O B R,k D T M,k A A M,k G I R,k E A F,k I A B,k I T F,k J A L,k J B M,k O E D,k O G O,k E A E,k F T L,k D E F,k D G B,k O D G,k K R M,k D L Q,k F I I,k R S K,k F B D,k F B J,k F B K,k R M L,k D F A,k O D I,k D L R,k M Q A,k J M O,k L L D,k J E J,k E R E,k E S J,k A L L,k L G O]),
  ([P F I Q,P E F I,N E L Q,P F J K,P I J O,N D E L,N K Q R,N G J M,N E F G,P A B D,N A L Q,P B D F,N B L Q],[k A A L,k A A R,k K R F,k J M E,k J E F,k E K F,k K I M,k G F B,k Q F T,k L L K,k E K T,k J F L]), ([N F I L,P F J K,P F G J,N K Q R],[k A A B,k A A Q,k M D A,k M G A,k G F B]),
  ([N E F I,P E J K,N F L Q,N K Q R,N D E L,P E G J],[k A A R,k E R L,k L B G,k A L L,k G F B,k L G S]), ([P F J K,P E G J,N K Q R,P F G J,P I J O,N D E L,P A B D,N A L Q,P B D F,N B L Q,N F L Q,N E L Q,P J M Q,N I Q R],[k A A B,k A A K,k A A L,k A A R,k R S O,k L M E,k B L G,k G L S,k F D I,k F E E,k J O E,k J G G,k E T T,k R S Q,k R S M,k B A E,k I O K,k L L K,k G F B]),
  ([N F J K,N A L Q,P A B D,P B D F,N K Q R],[k A A A,k A A L,k G A T,k F E G,k J O D,k J G I]), ([P A B D,N D E L,N I L T],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k R S F,k R S I,k R S J,k R S L,k O B R,k A A M,k B L I,k E A F,k I A B,k I K S,k I T F,k J A L,k O E D,k O G O,k E A E,k F T L,k R S S,k D E F,k R S O,k O D G,k G L S,k D L Q,k F D J,k R S R,k F M E,k O S A]),
  ([P E F G,P J M R,N E L Q,P J K Q,N D F J,N I L T,P F I L,N D E L,P F G L,N E F J,P G M Q],[k A A A,k A A D,k A A G,k A A L,k A A O,k F A O,k R S T,k B A O,k K J E,k L L F,k D E I,k L M G,k D K I,k A A M,k E A J,k B A M,k B B G,k E R R,k D E T,k I K S,k J B O,k O E D,k A M G,k A O F,k B K L,k D L O,k E S J,k E T E,k M Q A,k L M B,k R D R,k L L D,k D L E,k M D Q]), ([N E F G,N F G J,P A D E,N A L Q,P J K Q,N F L Q,N I Q R,P J O R,N D E L],[k A A D,k A A L,k E R E,k F J L,k F J J,k A L L,k M Q B,k L G S,k J M O,k E T T,k J F T]),
  ([N E L Q,P J K Q,N I L T,P F I L,N D E L,N A L Q,P F J K,P G J K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k R S F,k E E K,k F A O,k K R O,k L L K,k D A M,k D E I,k K J K,k A A M,k B L G,k A T F,k E A F,k J A L,k J B M,k O E D,k F J B,k E A E,k M G R,k M F A,k O D G,k R T B,k D L Q,k G Q I,k D A R,k E R S,k R T A,k M I M,k D L R,k O D I]), ([P E L Q,N A L Q,N D F J,P F I L,P B D F,P I M Q,P J M S],[k A A G,k A A L,k A A O,k A A Q,k A A R,k R B T,k G I T,k A A M,k A B T,k E A F,k I K S,k A D B,k E A E,k O A I,k E I B,k F D O,k J K G,k J I O,k J S I,k E E R,k I I R,k B L O,k O B F]),
  ([P J K Q,P E F G,P F J K,N I L T,P F I L,N D E L,N A L Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k R S F,k R S T,k D E I,k K J K,k A A M,k E A J,k E A F,k E A E,k O D G,k D L Q,k D E Q,k R T E,k L L K,k R T D,k B A E,k F M E]), ([N F J M,N E F J,P D J K,N A L Q,N G L O,N I Q R,P E F G,P A D E,P F I L,N D F J,P B D J],[k A A L,k A A R,k E R R,k F K R,k G Q G,k G Q J,k J E G,k D J Q,k F R F,k F K E,k J L G,k M M D,k J S A]),
  ([N E F J,P D J K,P B D J,N A L Q,P K M Q,N B L Q,P B D F,P E F G,N G L R,N G L O,P A D E,P F I L,N D F J,N D J M,N I L T],[k A A A,k A A B,k A A G,k A A O,k A A R,k R B T,k R E S,k R J J,k I G B,k I G D,k A A M,k B L I,k J R R,k D M K,k O F L,k O E D,k A K K,k F I R,k R T G,k R D F,k M F B,k K E R,k G Q I,k B L O,k E R K,k O D E,k D T K,k F I T,k M J E,k B B O,k K D I,k K E E,k B B M,k F D M,k E B J,k L M J,k J L A,k J R J]), ([N F G I,P E I Q,N A L Q,P B D J,P D J K,P A D F,P K M Q,N E L Q,P E G I,N B L Q,N G I K,N I Q R],[k F B E,k F Q O,k F R F,k L M J,k K E G,k J R J,k J E D,k J L A])
]
private def rs41 : List (List Lit × List Cid) := [
  ([P E F G,N A L Q,N D E L,P F J K,P F I L,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k R S F,k R S T,k R T F,k K J K,k O B R,k D T M,k A A M,k E A J,k G I D,k E A F,k O E D,k O G O,k E A E,k E I T,k F I M,k F T L,k G F B,k J I J,k D E F,k I O K,k O D G,k D L Q,k D E Q,k D J T,k R T E,k F A O,k F A Q,k K R Q,k I K S,k J B M,k D S F,k E B B,k D D K,k J S R,k I K B,k R T I,k L B K,k L B M,k L L L,k A M G,k A O F,k E E R,k F E M,k E S J,k E T R,k L L T,k R T J,k L L D,k M Q A,k E S L,k F B J,k I G T,k J O O,k J E D,k J L A]), ([P E F J,N E L Q,P B D J,N A L Q,N I Q R,N K Q R,N D E L,N E F G,P F J K,P J M Q],[k A A B,k A A G,k A A L,k A A O,k A A R,k L L K,k L L L,k G R Q,k I G Q,k K J K,k L B M,k D T M,k F I M,k E F L,k E B I,k F E K,k A O F,k G I R,k O E F,k E T R,k G G O,k J L A,k M E D,k J R J,k L M K]),
  ([N G I Q,N D E I,N E G J,P J M R,N I Q R],[k F F S,k M Q A,k A L S,k E S L]), ([P G I Q,N A B F,P A D E,P B E G,N B L Q,P F G I],[k A A D,k K E G,k K E O,k E S J,k J E E]),
  ([N F J M,P G J K,P A D E,N E F G,N I Q R,N B L Q,P B F I,N A L Q,P F I L,N E F J,N D F J],[k A A B,k A A D,k A A R,k E F R,k E R R,k F K S,k E E R,k F J J,k G Q J,k F K M,k L B G,k B J T,k J L E,k J L T,k A B L,k E B L,k R T O,k M Q A,k E S L,k F B J,k J E E,k I J A]), ([P E G J,P B E I,N A L Q,N E F G,P F I Q,N B L Q,P G J R,N I Q R,P G J K],[k A A R,k L Q R,k L B G,k J L A,k K E E,k E B I]),
  ([N G J M,N A B F,P A D E,P G J K,N E G J,N E F G],[k A A B,k E S L,k F J K,k J E E,k I J A]), ([P D J K,N E F G,N A L Q,N I L T,P F I L,N E F J,N D F J,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k R S F,k R S T,k O B R,k F J J,k A A M,k E A J,k E A F,k O E D,k O G O,k E A E,k F T L,k D E F,k O D G,k D L Q,k D E Q,k R T E,k E E K,k F A O,k K R L,k K R O,k K R Q,k I K S,k J A L,k D J T,k G F B,k E B B,k K J M,k J R R,k K E R,k R T Q,k B L O,k O D E,k D T K,k F I G,k F I T,k D E R,k M J E,k O D I,k J L E,k K D I,k F G I,k F D M,k L M J,k J R J,k R T R,k R T S,k M G S,k M Q A,k E B S,k K E O]),
  ([N A B F,N E L O,N D E L,N E F J,P D G J,N B L Q,P J K Q,N D F J,N I L T,P F I L,N F L Q,P E G J,P J O R,N B F J,P A D E],[k A A A,k A A G,k A A L,k A A O,k A A Q,k A Q I,k R S T,k E D G,k J F E,k M I D,k J D B,k D K I,k A A M,k E A G,k E T T,k B A S,k J A I,k O E D,k L J L,k R S Q,k M J F,k A O F,k K E E,k E T E,k J O T,k R D R,k E A R,k G G L,k K O F]), ([P E F I,P D G J,N D E L,P A B F,N A L Q,P J K Q,N D F J,N I L T,P F I L,P J O R,N E F J],[k A A G,k A A L,k A A O,k A A Q,k A Q K,k R S T,k B B I,k K J F,k B A R,k B A T,k D T M,k A A M,k B A I,k A B F,k B B G,k E R S,k D T O,k O E D,k R T T,k A O F,k M J F,k E T E,k E T F,k J L E,k O A F,k J Q J,k I K S,k E A R,k R D R,k K Q G,k G G L]),
  ([N A L Q,P F J K,N I L T,P F I L,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k R S F,k R S T,k R T K,k K J K,k O B R,k D T M,k A A M,k B L G,k E A J,k G I D,k G I R,k E A F,k O E D,k O G O,k E A E,k F T L,k D E F,k O D G,k D L Q,k D E Q,k R T E,k B I S,k E E K,k F A O,k K R Q,k K R S,k I K S,k J A L,k E B B,k R T L,k R T T,k A T D,k F I M,k F J B,k K E T,k R T D,k F G A,k F M E,k S A A,k S A B,k F K M,k R S Q,k J L E,k E T T,k J Q G]), ([P F J K,P F I L,N I L T,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A R,k R S F,k R S T,k S A D,k K J K,k K J O,k O B R,k G I T,k A A M,k M T L,k E A J,k E A F,k I A B,k O G O,k E A E,k F A O,k F I F,k G E I,k O A B,k O A I,k F T L,k Q T D,k A O B,k F D O,k F K F,k D E F,k E A B,k J S I,k D E M,k I I R,k O B F,k B S I,k E T E,k F G T,k F Q J,k B S G,k B A R,k O E I,k I D S,k G R Q,k G G O,k F B J,k Q S Q,k M E D,k O G A,k E F L,k G F E,k I O K]),
  ([N L Q R,P F J L,N I L T,N F J K,N D E L],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k R S F,k F A O,k B Q D,k E I F,k A A M,k G E I,k M T L,k O A B,k Q T D,k G B S,k G B B,k G B D,k E A B,k O A F,k O G A,k D R D,k F Q K,k G T A,k O B T,k K J G,k D K E,k M K K,k Q S Q,k G A J,k G B J,k O F I]), ([P B D F,P E G I,N B L Q,N E L Q,P J K Q,N I Q R,N D E I,N F J K,N B E J,N A L Q,N D E F,N B L M,N M Q T,N M Q R,P I K Q],[k A A A,k A A G,k A A L,k A A O,k A A Q,k E T R,k Q Q K,k E R Q,k D E F,k K F L,k L M G,k O B D,k D K I,k E O T,k F E G,k G A Q,k A A M,k A I Q,k D E T,k A G M,k J Q B,k D Q I,k J D K,k K E A,k J L A,k K E I,k K E K,k R B O,k E B I,k J F D,k E T G,k L M M,k F I J,k M T R,k G G L,k L G G,k E E O,k J Q M,k R D I,k F R G,k F R F,k L M D,k K E G,k E B L]),
  ([P F I L,N D E L,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R S F,k R S T,k S A E,k D D T,k O B R,k D T M,k A A M,k F E G,k F K Q,k G A O,k B L K,k D T O,k G I D,k E A F,k O E D,k O G O,k A R Q,k I A M,k S A F,k E A E,k F T L,k G A T,k A R K,k I A B,k I K S,k I T F,k J B M,k D E F,k A O B,k B I S,k K R O,k K R S,k L M G,k Q T E,k O D G,k Q Q K,k E B D,k E T E,k A K K,k B I L,k J E B,k D L Q,k K E L,k L I L,k O D D,k A M G,k E S J,k L L T,k S A G,k A G T,k E A G,k E A L,k K K L,k K G S,k K O E,k G D B,k F R I,k G D M,k L M M,k M M I,k F I J,k K J G,k M T R,k F Q O]), ([P G I K,P J K Q,N G L Q,N D E L,P I K Q,N A L Q,N E L Q],[k A A D,k A A L,k J M T,k E E K,k L L T,k J G A,k E S J,k E T T,k A M G,k L I L])
]
private def rs42 : List (List Lit × List Cid) := [
  ([N B D F,P I K M,N F J K,N M Q R,N D E L,N E L O,N E L M,N A B D,N F K O],[k A A A,k A A G,k A A O,k A A Q,k E A K,k E A L,k D T M,k K K L,k K O E,k G D B,k G D O,k M T M,k M T R,k G A J]), ([N F G I,P J K Q,N G L Q,N D E L,N B L Q,N A L Q,P D F J,N M Q R,N E L M,N A B D,N F K O,N E L Q,N G I K,N I Q R],[k A A A,k A A B,k A A D,k A A I,k A A L,k E E I,k F Q O,k F R F,k K J K,k B J I,k M T I,k F R I,k B I S,k K F I,k L M D,k S A K,k J Q A,k J Q L,k K E G,k J L G,k E S J,k J F F,k A M G,k E T T,k L I L]),
  ([N D E I,P B D F,P J K Q,N E L Q,N I Q R,P E G I,N F J K,N B L Q,N A L Q,N D E F,N B L M,N M Q T,N M Q R,P I K Q],[k Q Q K,k S A G,k K E L]), ([P B D F,N F J O,P I K Q,N D E L,N M Q R,N F I L,N F J K,N A B D,P J K Q,N I Q R,N B L M,N K Q T,N I L M,P F G I],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k F K J,k E O T,k F E G,k F K Q,k G A Q,k A A M,k B O D,k F T T,k M F Q,k B A A,k A G M,k K A I,k M J B,k I A B,k I K S,k I T F,k M Q E,k G B K,k B T R,k K E A,k K F L,k E E K,k J Q R,k R D I,k F B O,k M D I,k G G E,k M T M,k F I J,k F I L,k D Q A,k S A M,k A O F,k L J L,k Q Q D,k E T S,k B Q L,k D L E,k J F I,k E S E,k M T R,k J L K,k L J G,k J T O,k F F F]),
  ([P D F J,N D E L,N I L T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A R,k R S T,k S A I,k K J K,k O B R,k D T M,k A A M,k F T S,k F T T,k B Q D,k D T O,k O E D,k O G O,k I A B,k I K S,k I T F,k J B M,k O G S,k B Q B,k F T L,k G A T,k B I S,k Q T E,k D I A,k L M G,k O B S,k S A J,k A K K,k B I L,k J E B,k S A L,k S A O,k E A G,k E A L,k K J G,k K K J,k K O E,k M M I,k F S K,k G D M,k F R I,k R Q K,k M M O,k K G S,k E T A,k A O F,k L J J]), ([P F G I,P A D F,N I Q R,N D E L,P F J K,N K Q R,N F J M,P B D F,P J M R,N F I L],[k A A B,k A A G,k A A O,k A A Q,k B O S,k R S O,k A A M,k F T T,k M F Q,k F R G,k I A B,k I T F,k M Q A,k E E K,k F B J,k F J K,k J O O,k G Q G,k E R R,k L B K,k L B M,k A M G,k A O F,k E S L,k E T R,k I G T,k J L A,k J E D]),
  ([N D E I,P D J K,N A L Q,P B D J,P A D F,P K M Q,N E L Q,N F G I,N B L Q,N I Q R,P I K Q,N D E L,P F J K,N F J M,P D F I],[k A A B,k A A D,k E T R,k A L B,k E R R,k L B K,k A M G,k E S J,k L L T,k R T J]), ([N D E L,N I L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k R S F,k R S T,k S A I,k S A Q,k O B R,k A A M,k F D T,k F K K,k F T T,k E A J,k F E G,k O E D,k O G O,k I A B,k I K S,k I T F,k O G S,k O I D,k M G A,k F T L,k E E K,k D I A,k D I L,k F I M,k F T R,k M D J,k M K F,k J E B,k A R S,k E E R,k F E M,k G I K,k A R R,k S A R,k E B B,k B A D,k F R F,k S A S,k A O F,k L B M,k E R R,k J E G,k J O R,k J L G]),
  ([P D E F,N E F J,P G I Q,P E F G,N A L Q,N B L Q,P B D F,N I L T,N E J M,P L R S,N A B D,P F J K,N G L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k I L A,k R J J,k I E R,k O B R,k I A F,k D S A,k D T M,k A A M,k F Q J,k F S G,k M F A,k D R T,k J B E,k O G O,k O D E,k O G S,k D D K,k F I M,k F O J,k O I J,k D I A,k I B R,k F O M,k A O O,k E E F,k M F B,k A O M,k J E G,k E B B,k J L G,k R T G,k J O R,k F K J]), ([P B D F,P D E I,N B L Q,P G I Q,P E F G,N A L Q,N I L T,P L R S,P F J K,N G L Q,N J R S,P D F G],[k A A B,k A A G,k A A K,k A A O,k R J J,k I E R,k D M F,k K D A,k A A M,k D L R,k F E T,k D L Q,k J B E,k L Q M,k L R B,k R S K,k S B A,k A L D,k E R R,k K D I,k M J E]),
  ([P D E I,P I J M,P F J K,N B L Q,P G I Q,P E F G,N A L Q,N I L T,N J R S,P D F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R Q Q,k O B R,k A F S,k K D A,k D T M,k G I T,k A A M,k D L R,k O B F,k A F R,k B E E,k D T O,k G I R,k J B E,k O G O,k O A E,k D S F,k B E F,k L R B,k F T L,k J B M,k A I T,k A M B,k K D R,k S B B,k A F L,k A F G,k K D L,k A I M,k L Q L,k B O K,k E L T,k B B M,k M J E,k M J G,k E J O,k E L M,k E L O,k K I Q,k L B K,k B B R,k M O E,k G K G,k I B R,k E A L,k F A B,k K Q B,k M T Q,k G D M]), ([N B D F,N D I K,N A L Q,P I K Q,N E L Q,N E I J,P J M R,N F G I,N B L Q,P F J K,N D E I,N A B D],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A M Q,k E T E,k E A J,k E A L,k D T M,k A A M,k A L I,k K I G,k D T O,k G I R,k L B K,k J M I,k K E I,k L M K,k A D T,k E B M,k F Q Q,k K Q B,k L L T,k G D M,k E M A,k M T Q,k G M R,k J K T,k E G L,k M S R,k L O S]),
  ([P D E G,P E F J,P F J R,P E G L,N A L Q,P A D E],[k A A G,k A A O,k G Q R,k J L O,k A A M,k L O L,k M S R]), ([P E F J,P F J R,N E L Q,N F G I,N B L Q,P E I Q,N I Q R,N A L Q,P A D E,N A B D,N D F M,N D F J,P J M Q,N K Q R,P F J K],[k A A B,k A A D,k A A R,k L L L,k L L K,k L B K,k F T L,k A R R,k E E R,k D J T,k F I M,k S B F,k E B B,k E S J,k L L T,k R T J]),
  ([P F J M,P B D F,P D F G,N F G Q,P J M R,N G L Q,P J M Q],[k A A G,k A A O,k M I J,k M F B,k A A M,k I E G,k M S R]), ([N A B D,N F G I,N B L Q,N I L T,P F J K,N A L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k R Q Q,k S A T,k O B R,k F B D,k F J J,k F Q J,k F Q L,k F Q M,k A A M,k A G D,k K D D,k O B F,k J D K,k O D I,k O E D,k O G O,k D S F,k D L R,k F R F,k F T L,k I D J,k I G K,k D L L,k O A E,k S B D,k L S R,k L B B,k J B M,k E T R,k E E B,k E A T,k K D R,k S B E,k I E R,k K D G,k F E T,k S B I,k A R S,k S B G,k B D E,k E R R,k B D D,k S B A])
]
private def rs43 : List (List Lit × List Cid) := [
  ([N F J M,N F G I,N E L Q,P I K Q,P A B D,P F J K,N D E I,N B D F],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k E J O,k A F G,k D T M,k K I G,k E L M,k G I R,k L B K,k L M K,k G K G,k F Q Q,k E S J,k L L T]), ([N F G I,N B L Q,N A L Q,P F J K,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k R Q Q,k S A T,k S B J,k O B R,k F B D,k F J J,k F Q J,k F Q L,k F Q M,k A A M,k B L G,k K D D,k G L J,k J J D,k J K L,k O B F,k E A F,k J D K,k O D I,k O E D,k O G O,k M B O,k E A E,k D L R,k F R F,k F T L,k G T M,k D L L,k S B D,k R S K,k E J I,k S B K,k K T Q,k M F B,k M I I,k M K J,k M A O,k M S I]),
  ([N B D F,P F J M,P F G I,N A L Q,N E L Q,N I L T,N B F J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R S F,k S A T,k A G O,k O B R,k A F G,k D T M,k A A M,k E J J,k A G D,k E K T,k E L L,k J S F,k G I R,k E A F,k O E D,k O G O,k A Q E,k R F E,k E A E,k F T L,k M K O,k D E F,k D G B,k I G J,k O D G,k L L J,k D L Q,k G A I,k K S T,k M G B,k E A J,k E J Q,k B B G,k G L J,k J K L,k B L R,k G K M,k M B O,k D F A,k E T R,k K T Q,k K T R,k L A E,k O D I,k M B G,k B O K,k M K J,k B T R,k D L R,k M K G,k E K D,k M B I,k L A F,k M I J,k M I Q,k J M A,k J M E,k E L B,k A R B,k B F L,k O D S,k J K O,k G F E,k K I I,k E K F,k O S I,k M Q A,k E E M,k K S E]), ([P G I Q,N K R S,N D F I,P A B D,N E F J,P J M Q,N F L Q,P F I Q,N A L Q,P B D F,P D E L,P F G I,N E L Q],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k J M O,k L L D,k G L I,k G L J,k J K L,k G I T,k A A M,k B T I,k B L I,k F D O,k J E J,k M B O,k L S S,k A M I,k E S J,k B D T,k L G O,k G K M,k G K B,k E R E,k E R K,k M G S,k J M E,k J E F,k J F L,k E K F,k E K T,k K I I,k L A E,k G F E]),
  ([P E F I,N K R S,N D F I,N D F Q,N G J M,P A B D,N E F G,N E F J,P F I Q,N A L Q],[k A A G,k A A L,k A A O,k A A R,k B B O,k J M E,k A A M,k J E F,k J F L,k I Q L,k E K F,k E K T,k K I M,k L A J,k G F E]), ([P A B D,N E F J,N A L Q,P B D F,P F G I,N E L Q,N I L T,P F I L,N A I J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k A B E,k J K M,k R J J,k R S T,k G L S,k O B R,k J G G,k G I T,k A A M,k B L I,k J J B,k F D O,k F D R,k E T T,k E A F,k O E D,k O G O,k F D K,k F D L,k O A I,k O D S,k E A E,k F E E,k O D I,k G T D,k O D G,k B J T,k D L R,k D L Q,k J L D,k S B O,k F M B,k M Q A,k G K E,k E O I,k E S L,k B A I,k S B Q,k E R K,k L B G,k G K B,k G F B,k L G S]),
  ([P B F I,P J K R,N B F J,N D E G,N E F I,P G M O,P F I Q,N A L Q,N B L Q,P I O Q],[k A A G,k A A K,k A A L,k A A O,k A A R,k A J S,k J L E,k K E S,k A A M,k E R L,k L E M,k I J G,k K B S,k E E A,k L O G,k J F E,k E T T]), ([N G J K,N E F I,N B F J,N A L Q,N B L Q,N D F J,P B D F,N I L T,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k O B R,k E O T,k F M E,k G E S,k G E T,k G F A,k D T M,k A A M,k B L I,k E R L,k F K F,k F K I,k J Q O,k D T O,k O E D,k O G O,k F K A,k K B S,k O A I,k O B J,k O D S,k F K M,k G F B,k J A L,k G F E,k R D R,k D O E,k G G L,k M I F,k S B S,k J Q G,k E T S,k L G S,k L O G,k I A Q,k M L Q]),
  ([N D E G,N K R S,N A B D,P J M R,P D E F,N B L Q,N F L Q,P J M S,N I Q R,N D G M,N D G J,N E G J],[k A A D,k A A G,k A A K,k A A L,k A A O,k E A R,k A M D,k E D T,k E S L,k E S J,k K B S,k A A M,k E T T,k M Q A,k M R A,k K D L,k K E G,k L G O,k G Q L,k M L Q,k L O D,k L O E,k L O G,k L A K,k F I Q,k E B B,k J R F]), ([N J K R,P J M R,N I Q R,N E F G,N E G J,P G J K,P F G I,P B E G,N B L Q,P F I Q,N A L Q,N A B D,N E J M,N K R S],[k A A B,k A A K,k A A R,k F I Q,k F O K,k I B R,k A O O,k E E F,k A O M,k E B B,k J R R,k J L E,k R T O,k R T S,k M Q A]),
  ([N E F I,N A B D,P F G I,N A L Q,N B L Q,N B F J,N D F J,P B D F,N I L T,P F I L],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k B A B,k R J J,k S B T,k G I T,k A A M,k B L I,k E R L,k F K F,k F K I,k L B G,k E A F,k O E D,k F K B,k F K D,k O A I,k O D S,k E A E,k F K M,k J D K,k O D I,k J A L,k O D G,k B J T,k K D I,k F M G,k D L R,k D L Q,k I T S,k K I M,k D A R,k E A Q,k K D Q,k S D A,k A F M,k K B T,k L O S,k S D B,k D K K,k L O R,k M O T,k M G R,k E T T,k K E O,k J Q F]), ([P J K Q,N E I J,N B E I,N A B D,N F I O,N D F I,N F L Q,N D E F,P F G I,N D F J,P I J M,P B D F,N I L T,P F I L,N B L Q],[k A A G,k A A L,k A A O,k A J E,k E M K,k E R O,k A Q F,k R B T,k R D R,k D K J,k F E G,k D T M,k A A M,k E O D,k A I L,k D O E,k L L K,k G G M,k J D K,k O E D,k L M M,k K O I,k R D J,k E A R,k M G R,k J O T,k F F T]),
  ([P F J M,N B L Q,N I L T,N A L Q,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R Q Q,k S A T,k S B L,k O B R,k D T M,k A A M,k B L G,k K D D,k G I R,k E A F,k O E D,k O G O,k E A E,k F T L,k D E F,k D G B,k O D G,k D L Q,k D E Q,k J M S,k K F A,k L L L,k M G B,k A E L,k S B M,k B A S,k I E R,k S B R,k S D D,k B B I,k I A I,k L L I,k L L J,k R F E,k E R S,k B L O,k G A I,k B L R,k D F A,k O D I,k D L R,k M J E,k B B O,k B J T,k K D I,k K E E,k B B M,k B A Q,k K D G,k A L D,k F D M,k F D O,k E B J,k R F I,k L M K,k J K T,k J L A,k M I B,k S D E,k E M F,k D J T,k F I M,k G F B,k L M F,k J R J,k K I I,k E B B,k E A Q,k K O J,k J R I,k D L E,k F G J,k M T R]), ([P F G J,P B F J,N D F J,N A L Q,N I L T,P F J K,P E F J,P I O R,N E L Q,P G M O,P G J K],[k A A B,k A A G,k A A L,k A A O,k A A R,k A G Q,k L L K,k G O L,k I G Q,k I J A,k I J D,k I O K,k D T M,k A A M,k B L G,k E D A,k E B I,k G I R,k O E D,k O G O,k M D T,k M E D,k F I M,k D F A,k L M K,k O D I,k J R J,k F E T,k J L A,k L Q M]),
  ([P D F G,N G K O,N B L Q,N A L Q,P A D F,P E F J,P E G L,P A D E,N D F J,N J K Q,N I L T,P F G I,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A Q I,k A Q L,k F E I,k G R B,k J O O,k O B R,k A A M,k F G A,k M B R,k S D F,k O E D,k O G O,k B T T,k F E K,k G R D,k M M A,k F S B,k M R D,k O E R,k F E T,k L Q M,k S B F,k J L A,k E S L,k J E D,k I G T]), ([N E F G,N D F J,P E F J,N A L Q,N I L T,P D J K,P B D J,P I O R,N E L Q,P G M O,N B E F,N D E F],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k B A J,k E B I,k E L J,k I G E,k F E G,k D T M,k A A M,k B L I,k M E D,k L L K,k G I R,k O E D,k O G O,k M D T,k L M K,k G F B,k D F A,k J R J,k S D G,k O D I,k J L A,k E Q D,k L Q M])
]
private def rs44 : List (List Lit × List Cid) := [
  ([P B D F,N D E F,N A L Q,N J K Q,N I L T,P I O R,N B L Q,N A B D,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k S A T,k S B J,k S D F,k I E R,k O B R,k G I T,k A A M,k K D D,k E R R,k A R S,k E E R,k F E K,k F E M,k O E D,k O G O,k I G Q,k L B K,k A R R,k A D F,k F I M,k G F B,k O E F,k E B B,k G G O,k S D J,k I O K,k L L D,k M Q A,k M Q E,k F B J,k S D I]), ([P G M O,N E I Q,N F G J,N I L T,N G I Q,P G K L,P E F M,P D F M,N D I J,N G I O],[k A A G,k A A K,k A A L,k A A O,k R S F,k B T O,k G E L,k G I T,k A A M,k D I O,k O E D,k O E B,k M Q E,k M Q F,k D M B,k G D R,k M Q A,k K O R,k L F B,k D F A,k I B D,k O D I,k E S L,k F R R,k L Q R]),
  ([P B E I,N F G J,N I L T,N J K Q,N F J M,N G I Q,P D F M,N G I O,N B L Q,P F J K,P D F J],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k R S F,k F R J,k B K K,k I M A,k M B R,k A F Q,k A A M,k B T T,k I F O,k E A F,k O E D,k O G O,k E A E,k M O T,k F O J,k F T L,k D K L,k I B R,k D E F,k K E I,k F A F,k O D G,k K I G,k D L Q,k K D A,k B G T,k K D E,k A L O,k S D L,k F S J,k O E F,k F A B,k F G T,k L R B,k O D E,k G B M,k D T K]), ([N D E F,N A B D,N J K Q,N B L Q,P F J K,N I L T,N G I O,N A L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k R Q Q,k S A T,k S B J,k S D F,k O B R,k D T M,k G E L,k A A M,k K D D,k E R R,k G I R,k S D K,k E A F,k O E D,k O G O,k A B F,k E A G,k E A J,k E A L,k E A E,k F T L,k G F B,k E D F,k D E F,k I L L,k O D G,k A J M,k B A J,k D L Q,k K E O,k D J T,k S D M,k E O B,k J R K,k K D A,k L M J,k L M K,k F T F,k O G M,k D M B,k M Q A,k R T M,k F R M,k Q R T,k O E F,k K Q B,k G D R]),
  ([N A B D,N J K Q,N B L Q,N A L Q,P F J K,N I L T,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k S B J,k S D F,k S D O,k O B R,k B T F,k A A M,k A F K,k I A E,k I A L,k O E D,k O G O,k I E R,k F J R,k B D E,k F K R,k F I M,k F O J,k G F B,k A R S,k B D D,k I B R,k A R R,k E E F,k E B B,k J R R,k R T Q,k B J Q,k M D A,k M M A,k F J K]), ([N D F J,N F G J,N A L Q,P A B D,P F G I,N E L Q,N I L T,N G I M,N G L O,N F J M],[k A A G,k A A K,k A A O,k R S L,k E J O,k F E K,k F E M,k D T M,k A A M,k G L F,k G L O,k Q R M,k G G K,k O E D,k F B J,k F B S,k A F F,k B S G,k L G K,k M Q A,k B J Q,k J K A,k L L D,k S B R,k B A F]),
  ([N F G J,N J K Q,P A B D,N A L Q,P F J K,P F G I,N G I K,N E L Q,N I L T,N G I M,N G L O,N F J M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k R S F,k R S L,k S D R,k O B R,k J K L,k A A M,k G L J,k A Q M,k G M A,k K I Q,k E A F,k O E D,k O G O,k M B O,k K S E,k A F G,k E A E,k F T L,k E L M,k L B M,k G K M,k E T R,k K I G,k M B G,k J M I,k M B B,k M Q R,k J E R,k O E R,k E K F,k F R R,k K T S]), ([N J K Q,N F L Q,P F J K,N A L Q,N I L T,N B L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k R S F,k S A T,k S B L,k S D F,k O B R,k D T M,k A A M,k K D D,k G I R,k E A F,k O G O,k E A E,k F I M,k F T L,k G F B,k D E F,k D G B,k M G M,k O D G,k M G Q,k D L Q,k B T F,k S D Q,k D E Q,k G L J,k G M J,k J K L,k M G O,k M B O,k S D S,k I O K,k M G S,k O S A,k L B G,k L B Q,k G J T,k G K M,k E R G,k E R R,k G R Q,k J E F,k E K F,k K I I,k L M K,k M B B,k M E D,k O E R,k G G O,k D L R,k O E F,k L A F,k E L B]),
  ([P J K Q,N B L Q,N A L Q,N I L T,P F J K],[k A A A,k A A B,k A A K,k A A Q,k S A T,k K E T,k S B L,k S D F,k J O D,k M G A,k K D D,k L L K,k E L M,k E R R,k A F G,k I A I,k I E R,k S B R,k S D D]), ([N B L Q,N A L Q,P F J K,N I L T],[k A A G,k A A L,k A A O,k A A Q,k A A R,k S E A,k G I T,k A A M,k S D T,k A E S,k B O B,k J A L,k A E O,k O A I,k E I B]),
  ([N E F J,N F L Q,P J M S,N L Q R,N J K Q,N K Q S,N A B E],[k A A K,k A A L,k A A O,k A A Q,k A A R,k G I T,k F T T,k O A I,k F K F,k I A I,k E R R,k E R S,k M E E,k M J T,k D L I,k D M E]), ([N E L Q,N J K Q,N K Q S,N L Q R,N A F J,N A B E,P J M Q,P F J K,P J M S],[k A A B,k A A L,k A A O,k A A Q,k A A R,k G I T,k F O A,k O A I,k F K F,k B B F,k R F E,k S E D,k I G Q,k L L L,k E B K,k A E Q,k E I I,k L R S,k O E J,k E I L]),
  ([P E L Q,P G I L,N A B L,N J K R,N D E F,P J M S,P D E L,N A L Q],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k J L S,k I D G,k I D I,k A A M,k M T L,k E D Q,k O B F,k O G A,k B S I,k F Q J,k G F E,k B S G,k J I R,k I O K,k E G O]), ([N A L Q,P F J K,N I L T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R S F,k S A T,k S E B,k O B R,k G I T,k A A M,k A G D,k A B T,k E A F,k I K S,k O G O,k A G B,k A D B,k E A E,k F O A,k F T T,k G E I,k O A B,k O A I,k F T L,k A B Q,k J I S,k F K F,k D E F,k O D R,k B B F,k I A I,k J I Q,k O D G,k S E F,k D L Q,k R F E,k S E E,k L L K,k E F R,k E F S,k M E E,k M J T,k D L I,k D M E]),
  ([N J M R,N I L T],[k A A D,k A A O,k R S F,k G D T,k A A M,k D L R,k O D E,k O F E,k D T K]), ([N J K Q,N L Q R,N G I K,P F M O,N G J M,P D E L,N I K O,P E F G,P J R S,N K Q R],[k A A B,k A A K,k A A O,k A A Q,k F Q Q,k F O J,k G E D,k G F B,k D J K,k D M D,k A A M,k F O A,k G E I,k I B R,k I O K,k D M E,k O E R,k O F A,k F B J,k Q E M,k I D I,k I D S,k L S L,k E A L,k K M Q])
]
private def rs45 : List (List Lit × List Cid) := [
  ([N L Q R,P J R S,N I L T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S A T,k S E I,k O B R,k D M D,k G I T,k A A M,k F O A,k G E I,k M T L,k O A B,k B L I,k O A E,k D M E,k O A I,k O D I,k O G O,k D K B,k D E A,k F L J,k F Q J,k O A F,k D E J,k M O J,k F T L,k M O K,k O G M,k F T D,k I A T,k F T O,k O F I,k O G A,k G D R,k G G O,k I D I,k M D T,k L L T,k E R G,k F S M,k L R O,k S E J,k L S D,k L M G,k O B S,k A M K,k E T E,k L F G,k G K M,k A L O,k E A L,k I D S,k F B M,k F D G,k L L E,k M R M]), ([P E F G,N D F G,N K Q T,P F G K,N E L Q,N I J R,N E I J],[k A A O,k L L E,k L Q D,k A A M,k F D G,k M R M]),
  ([P A B D,P J K Q,P D E I,N A I J],[k A A K,k A A L,k A A Q,k G K M,k J G G,k L J L,k E T T]), ([N D F G,N I J R,N D E F,N E I J,N M R S,N F J K,N I J M,N B I J,N A B D,N K Q T,N E L Q,N I Q R],[k A A A,k A A D,k A A L,k A A O,k A A R,k E A G,k F B D,k B Q D,k B L I,k J T M,k R F I,k G B S,k F F G,k S E L,k D F B,k L Q E,k E R G,k E S E,k M D T,k M I O,k G G O]),
  ([P J R S,N D E F,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k S A T,k S E I,k S E K,k O B R,k D M D,k A A M,k I D F,k D M E,k I A B,k I K S,k I O E,k O D I,k O E D,k O G O,k S E G,k D E K,k D E S,k D F B,k F L L,k F Q M,k G A T,k D K B,k J O D,k K F L,k K T J,k L M G,k O B S,k O G M,k J T L,k E T E,k F A S,k S E M,k K G E,k S E O,k K L E,k R D I,k F S M,k E A L,k L Q F,k K O R,k G D R,k L Q G,k M O L,k E B R,k E M G,k E T A,k G M O,k R Q K,k M M I]), ([P D E G,N B L Q,P E G I,P J K Q,N K Q R],[k A A K,k A A Q,k R Q K,k I A T,k M M I]),
  ([P L Q R,N G M O,N M R S,N I Q R,N J R S,P D F G,P E F G,P J K Q,N E L Q,N F G K,N G J M,N G K O,P E G I,N K Q R,P D E L],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k E G R,k F S B,k L M G,k A A M,k I A B,k I K S,k S E R,k E S L,k E S R,k E T A,k L M D,k B E M,k L J I,k F R I,k B E L,k K G S,k K D B,k G K M,k I B M,k K D A,k J F B,k R M D,k L Q S,k L Q T,k K E A,k F S D,k F S M,k D K O,k K L M,k D K E]), ([P M O R,P E G I,N M R S,N I Q R,N J R S,P D F G,P E F G,P J K Q,N E L Q,N F G K,P J M R,N K Q R,P D E L,N G I Q],[k A A A,k A A L,k A A O,k A A Q,k M Q A,k M Q F,k D E I,k L M G,k G I T,k D E M,k M Q E,k S E S,k O A E,k O E I,k F M M]),
  ([P F G I,N F G K,P J K Q,P D F M,N I Q R,N E L Q,N D E F,N A B D,N M R S,N J R S,P D F G,P E F G,P J M R,N K Q R,P D E L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k K G Q,k L L D,k A G D,k D K I,k G I T,k A A M,k B A A,k M Q E,k S E T,k E G R,k D L G,k G D R,k J E K,k D J O,k M D R,k K Q F,k I F O,k E R R,k K O R,k L L M,k G B S,k M Q B,k O A F,k K O O,k I G I,k I K S,k K T G,k K E A,k F R G,k J F B]), ([P E G I,N F J K,N B L Q,N F J M,P D F K,N I Q R,P E F G,N E L Q,P J O R,N K Q R,N I L M,P D F M,N D G I,N F G I],[k A A D,k A A L,k A A Q,k A A R,k G A T,k A S G,k G A O,k G A Q,k F T L,k S E R,k F G A,k D Q I,k D G B,k L L T,k L M B,k F F K,k K O M,k G D M,k M T R,k R M A,k G A J]),
  ([P M O Q,P D E G,P J M R,P J K Q,P I K Q,N F G I,P K M O],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A Q,k J B S,k F Q J,k A A M,k M T R,k M T Q,k O A E,k F Q O,k I K S,k J B M,k K B T,k K F E,k J Q K,k E T S,k F A B,k L I L,k L O S,k I B I,k M S R]), ([N F G I,P J K Q,P J M R,N B D F,N I Q R,P E F G,N E L Q,N K Q R,N A B D,N D E F,P J M Q,P B D L,P J M S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k F R F,k A B F,k E A J,k E A K,k E A L,k A F J,k D E I,k B J I,k F Q J,k F Q K,k M T I,k D K I,k D K J,k A A M,k E R L,k F T L,k B S M,k A B M,k D E Q,k F R I,k O A E,k D E T,k J D J,k D B A,k D G O,k L L I,k I G I,k I K S,k J B M,k K S S,k K S T,k K T A,k K T D,k K T G,k A K L,k D D J,k E F Q,k G B S,k E F T,k E A Q,k K D L,k S F B,k E S J,k R L R,k K B T,k S F D,k F Q G,k G D M,k K B G,k K O M,k A L O,k K F G,k L F D,k J Q K,k I B I,k K M Q,k M S R,k L O T]),
  ([N B L Q,N G I Q,N I Q R,N M R S,P D F G,N J K M,P D F M,P J K Q,P F G J,N A B D,N G R S,P E F G,P D E I,P E G I,N K Q R],[k A A K,k A A L,k A A O,k S E R,k K D A,k L Q K,k E G T,k J F B,k K E A,k K L M,k K Q F,k F S M,k G D R,k L Q T,k M Q F,k E T A]), ([P J K Q,N K Q T,N A B D,P E F G,N K Q R,N I Q R,N E L Q,N D E F,N J R S,P J M R,P D E L,N B D F,P J M Q,P J M S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A G,k E A L,k D L S,k L M G,k G E B,k O E L,k A G D,k D K I,k A A M,k M T L,k E R L,k D F D,k S F E,k B A A,k L L D,k S F A,k L L E,k Q J I,k D A K,k M R M,k M T M,k D A M,k D B B,k F R Q,k G E M,k G F S,k K G S,k A F S,k S F F,k I F O,k I K S,k O A F,k O F I,k K O R,k G D R]),
  ([N J K Q,P E F G,N J R S,N E L Q,N I L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k S E I,k O B R,k A A M,k O G O,k F O J,k G A T,k G F B,k I B R,k S E G,k I O K,k I A B,k F R R,k G E I,k L S K,k O A E,k L S A,k E E F,k B S I,k F L J,k B S G,k G Q O,k E S L]), ([P E F G,N E L Q,N A B D,N D E F,N B D F,N I L T],[k A A A,k A A B,k A A G,k A A O,k R S F,k S A T,k S E I,k S E Q,k O B R,k A A M,k D M F,k S F I,k O E D,k O G O,k D L Q,k O B S,k S F G])
]
private def rs46 : List (List Lit × List Cid) := [
  ([N E F G,P D F G,N D E F],[k A K T,k A L A]), ([N B D F,N A B D,N I L T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k E A G,k E A L,k S A T,k S E I,k S E Q,k G I T,k A A M,k M T L,k B L I,k S F K,k D M F,k S F J,k F T A,k I D F,k I D I,k D E M,k G E I,k O A B,k O A E,k O A I,k O G A,k B S I,k F Q J,k F S S,k F T O,k G B B,k G F E,k B S G,k O E I,k S E G,k I L L,k G D R,k E G O,k K Q B,k J E K,k J I R,k K G J,k A B S,k G Q F]),
  ([P E L Q,P E F G,P B D F,P J M R,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k I L I,k I D I,k A A M,k M T L,k G E I,k O A B,k O A E,k O G A,k B S I,k F Q J,k G F E,k B S G,k I D S,k I O K,k F B J]), ([N D F G,P J K Q,P B D F,N I Q R,N E L Q,N D E F,N M Q R,P I K Q,P L M Q,P E F G,N K Q T,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A K R,k D E F,k F B D,k A A M,k E S J,k R F I,k J D K,k L L E,k Q J I,k R D J,k M R M,k M T M,k B A I,k I O K,k F D G,k L L K,k G E R,k L Q K,k L R O,k D Q A,k I A B,k I K S,k A K K,k K D A,k S A M]),
  ([P F G J,P J K Q,N J L Q,P B D F,P D F G],[k A A A,k A A G,k A A O,k I E A,k J Q T,k A A M,k G F I,k K F L,k I K S]), ([P E F G,P B D F,N I L T,N D E F,N F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R J J,k S A T,k S E I,k S E Q,k O B R,k D T M,k A A M,k B L I,k S F M,k D L S,k D M F,k D T O,k G I R,k O E D,k O G O,k S F I,k D T E,k D L Q,k D M G,k F T A,k F T L,k L M G,k O B S,k D T F,k G J L,k D E M,k D G B,k S F O,k A G G,k S F Q,k F R I,k L M D,k M M I,k I D S,k F Q J,k F R F,k O A E,k O D D,k I A B,k I K S,k J B M,k S E G,k A K K,k K D L,k K F I,k E O T,k F E G,k A G M,k J Q A,k J Q B,k J Q L,k K E A,k K E G,k R B O,k A K A,k J L G,k K F E,k K F G,k E S J,k M O G,k I K D,k F F K,k F F M,k K B T,k F I J,k O D S,k M T R,k F I Q,k G D M,k L O R,k L E T,k E T S,k E D S,k J F F]),
  ([N J K M,N A L Q,P I K Q,P A D E,P M O Q,P B D F,N M R S,P E F M,N I Q R,P J M R,N B L Q,P E G I,P J K Q,N E L Q,N F J K,N D E F,N B L M,N M Q R,N K Q T,N G J K],[k A A A,k A A Q,k G A J,k G A M,k K F L,k M T R,k D Q A,k S A M,k J L Q,k L Q Q,k L R B,k F F G,k J T F,k J T O,k K E L,k J L K,k E T S,k J F I]), ([P L Q R,N E L Q,N D E F,P J K Q,N I L T,P A D E,P E G I,P B D F,N G J K,P F G M],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A Q,k R S F,k S E I,k S E Q,k D E I,k L M G,k O B S,k D K I,k A A M,k D L S,k D M F,k D E G,k O E M,k I A B,k I K S,k J D K,k O E D,k D T E,k D L Q,k S E G,k D L M,k G J L,k F E G,k M E L,k A K K,k J Q B,k K D J,k G G L,k G G O,k M J L,k E S E,k S F S,k D E D,k M T M,k O D D,k R B O]),
  ([N L Q R,P F G M,N J L Q,P J M R],[k A A D,k A A L,k A A O,k A A Q,k A A R,k G I T,k O A E,k O A I,k G D S,k M E D,k O E I,k G G O]), ([P B D F,N D E F,N I L T,N F L Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A R,k S A T,k S E I,k S E Q,k S F R,k O B R,k A A M,k B L I,k E R L,k D M F,k E D Q,k E R F,k E R G,k O G O,k A T T,k F T A,k D E M,k S G A,k G R A,k I A B,k S E G,k B K F,k G A T,k S F T]),
  ([N G J K,N A L Q,P A B D,N B D F,N D L Q,P L Q T,N I L T,P L M T,N B L Q,N F L Q,N D E G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k R S J,k S E G,k S E I,k O B R,k A A T,k J K L,k F R I,k D T M,k A A M,k G L G,k G L I,k G L J,k F K Q,k D T O,k O E D,k O G O,k M B O,k L S Q,k F T L,k G A T,k L A F,k J O D,k L M G,k S E M,k E T E,k E T R,k K G S,k R L T,k J L A,k E J F,k M E L,k G G L,k M T Q,k M T R,k E L B,k E M L,k J F Q,k J M I]), ([P L Q R,P A B D,N I L T,N B D F,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k R S T,k S E I,k O B R,k A A M,k G L G,k G L J,k I A B,k I K S,k I O E,k J B M,k O E D,k O G O,k O G S,k O I A,k M B O,k J K L,k S E G,k F T L,k B Q D,k G A T,k G B S,k J O D,k J G G,k S E M,k E T T,k L I L,k G K G,k E S J,k S G D,k L M D,k R K S,k R T M,k O D S,k J M F,k G B B,k J F O,k L A E,k E K T]),
  ([N D E F,N F L Q,N I L T],[k A A D,k A A K,k A A Q,k S A T,k S E I,k S E Q,k S G B,k G E B,k S F L,k G L G,k S G E,k F O A,k L S F,k O A E,k G K M,k E T E]), ([N F J K,P D E F,N K Q R],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k G A T,k F K Q,k A A M,k D E I,k I A M,k J Q R,k D E M,k K F L,k G B G,k I K S]),
  ([N F L Q,N I L T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k S E I,k S G F,k O B R,k A A M,k B L I,k O G O,k S G G,k S E G,k I A B,k F T T,k O A E,k I A I,k F K A]), ([N I L T],[k A A A,k A A G,k A A K,k A A O,k A A Q,k A A R,k S A T,k S E I,k S G I,k A A M,k B L I,k B O B,k J A L,k B M A,k B O D,k F O A,k O A E,k D E M,k F K A,k S G A,k B B F,k I A I,k R F E,k E R G,k G L G,k S F M,k S F L])
]
private def rs47 : List (List Lit × List Cid) := [
  ([N D E L,P F J K,N L Q R],[k A A A,k A A B,k A A Q,k A A R,k S G J,k K J K,k D I I,k Q G I,k O A T,k E J O,k D M S,k R K E,k F T L,k F T D,k R R L]), ([P D E L,N L Q R],[k A A D,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k G I T,k F O A,k G E I,k D I K,k Q G I,k O A I,k B G D,k I B M,k I D I,k B M J,k B G B,k G A I,k G L J,k L S J,k E A G,k E A J,k I L K,k K M L,k F Q K,k G B S,k O A F]),
  ([N L Q R],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k S G J,k S G L,k F I F,k G E I,k Q G I,k K J O,k S G K,k B Q D,k G B S,k O A F,k E K O,k F Q K,k G M I,k I L K,k E A G]), ([P E I J,N F J K],[k A A A,k A A B,k A A G,k A A O,k S G M,k I R M,k A A M,k I T F,k O G O,k L M G,k G A T]),
  ([N K Q R,P D F G,P M O Q,P E F G,N I K M,N D E L,N F J K],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k G A T,k S G O,k D F E,k A A M,k F T D,k F T E,k F T L,k M T E,k I A B,k I K S,k I T F,k J B M,k D J R,k J E A,k B I L,k S A J,k K K J,k F L M,k F Q O,k F S K,k S E R,k I L K,k M M I,k M M O,k F R G,k E T A,k K G S,k L J J,k A O F]), ([N D E G,P D F G,N E I J,P K L T,P G M Q,N J K M,P M O Q,N I K Q,P J M Q],[k A A B,k A A D,k A A E,k A A R,k E S J,k F T B,k M F I,k I Q M,k M M E,k M M G,k O L L,k E S L,k E G S,k L J A,k I R B,k G S D,k F R G,k J F S]),
  ([N A B D,N D E L,N F J K,N B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G M,k S G O,k E A G,k E A J,k E A K,k E A L,k A F K,k B Q D,k D T M,k A A M,k F T B,k S F K,k B Q B,k D T O,k G I D,k I O E,k I T F,k J B M,k O G S,k B I S,k E E K,k R A B,k K O E,k A T Q,k B I L,k J E B,k G D M,k A O R,k K K J,k K K K,k K K L,k S A K,k F S K,k G B K,k G D B,k S G Q,k M T M,k J D Q,k O G O,k S G R,k A M G,k A M J,k L I M,k O L L,k G Q M,k G T E,k F L J,k J G A,k M T K,k F A B]), ([P G I K,N D E L,N F J K,P A B D],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A R,k S G J,k S G M,k B S E,k F E G,k A A M,k F T B,k I A B,k I T F,k J B M,k O G S,k D F J,k R A B,k B I L,k J E B,k K K K,k G B K,k O T Q,k D G J,k G B A,k S A J]),
  ([P I K Q,N D E L,N F J K,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k S G J,k S G M,k S G O,k S G S,k B Q D,k D J J,k D T M,k A A M,k A A T,k B Q B,k B Q J,k D T O,k I A B,k I K S,k I T F,k J B M,k J D Q,k O G S,k E J S,k E J T,k G A T,k R A B,k J O D,k K F L,k K R O,k B I L,k D G R,k J E B,k J G G,k S E M,k E F G,k E K T,k K K L,k E T T,k E T L,k A B I,k A I D,k J F Q,k G D B,k L I L,k G M T,k J L M,k G M I,k J M I,k L M M,k A M G,k A R K,k E M L,k E Q M,k E S J,k M T R,k G G L,k M E G,k E J F,k K G S,k F R G,k L M D,k M M I,k J F O,k G R T]), ([N D E L,N F J K,N B D F],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k S G M,k S G O,k E J L,k S G S,k S I A,k B Q D,k G A O,k D T M,k A A M,k F T B,k S G T,k F T L,k D G D,k G B R,k I T F,k O G S,k F L Q,k O G O,k M M F,k R A B,k G K E,k O L I,k B I L,k J E B,k E S M,k E T I,k K K K,k I R B,k G S D,k G B K,k F R I,k J F Q,k K R Q,k K G S,k E L B,k Q E T]),
  ([N I K Q,N A B D,P D F J,N D E I,N M Q R,P I J M,P D F M,P I M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k Q Q K,k D F O,k E T M,k D T M,k A A M,k F T B,k F T L,k D T O,k G I R,k B F G,k I S T,k J B J,k O G O,k B I K,k G S G,k I D A,k K M T,k G D M,k M T K,k E G L,k O L O]), ([N D E I,N F J K,N B D F],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k S G J,k S G M,k Q Q K,k S G O,k E J L,k S I B,k E T M,k B Q D,k D T M,k A A M,k I B R,k E E B,k E T E,k E T F,k A O D,k I D F,k B G D,k B Q B,k G B S,k D T O,k G B R,k I O E,k J B M,k O G S,k A M O,k B G B,k E J S,k O A Q,k G L J,k E A G,k E A L,k E A T,k K G S,k I F T,k F R I,k M T F,k J E B,k O A M,k S I D,k J D Q,k G A T,k K T G,k L I L,k M M I,k E A Q,k B T L,k I F I,k B T J,k G Q R,k E S J,k L L T,k L M A,k L M B,k F F K,k K K T,k K O M,k G D B,k G D M,k L M M,k M T R,k G A J]),
  ([P G J K,N K M O,P J O Q,N B D F,N F I M,P E F J,P E F K,P J K Q,N E I L],[k A A A,k A A G,k A A O,k A A Q,k S G M,k D A M,k A A M,k M M I,k D A K,k I K S,k I O E,k J B M,k O G S,k B D T,k K F L,k B E A,k Q T T,k R L R]), ([N K M O,N K Q R,N B D F,N F J K],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k G A J,k G A T,k S G G,k S I B,k S I E,k A F G,k B Q D,k D J Q,k F K Q,k D T M,k A A M,k B L I,k M T M,k D K I,k I D F,k I B M,k B Q B,k B Q L,k G J G,k I A B,k I K S,k I O E,k O G S,k L J L,k E L O,k E L S,k J O D,k D G T,k E O D,k S E M,k I B O,k A F T,k A B F,k E A G,k B B K,k K E A,k S F K,k S I F,k K Q E,k D A J,k F R I,k R Q K,k E D B,k D A I,k B J F,k E S R,k I I T,k L J I,k F S B,k Q J G,k Q L R]),
  ([P I K Q,N F J K,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k S G J,k S G M,k S I E,k M T B,k A F K,k G A O,k D T M,k A A M,k I B M,k D T O,k I A B,k I K S,k J D Q,k G A T,k S I G,k J O D,k L J L,k D M I,k D O A,k S E M,k E O D,k E T T,k D G M,k J E A,k A B F,k E A G,k E A L,k A F T,k J Q K,k S F K,k K E A,k K F E,k L D O,k K Q F,k E D A,k F S K,k G D M,k L J J,k M T R,k F L M,k F Q O,k S E R,k I I T,k E T A,k M M O]), ([P K M O,N G M Q,P B D G,N B I K,P M O Q],[k A A G,k A A O,k A A Q,k D O F,k A A M,k M T R,k J E A,k J T Q,k F G Q])
]
private def rs48 : List (List Lit × List Cid) := [
  ([N D E G,N E I M,N I K Q,P B D G,P M O Q,P A F G,N E I L,P J O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k S G J,k S G M,k D D T,k E S J,k A A M,k F T B,k F T L,k E A F,k O G S,k B F I,k L B O,k O F J,k O G O,k E A E,k D G T,k M M F,k M M G,k D J M,k I K E,k E S M,k E T A,k D J L,k I R B,k L J A,k F G A,k F R I,k I F L,k J F K,k G Q A,k S I J,k E Q J,k D F O,k D I Q,k F O B,k D T J,k J E B,k J D E,k G F G]), ([N F J K,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k S G J,k S G M,k S I B,k S I E,k S I I,k B Q D,k D J J,k F K Q,k G A O,k D T M,k A A M,k F T B,k A F S,k I B M,k F T L,k D G D,k D T O,k G B R,k E A F,k O G S,k J B J,k O F J,k O G O,k E A E,k D G T,k D J M,k I F Q,k I K E,k O L I,k I B O,k D J L,k E A G,k E A L,k E A M,k K O T,k K Q B,k K R T,k F S O,k G D M,k E I M,k K S A,k K S B,k A E K,k E A S,k E B F,k S I K,k J Q S,k F M E,k F M F,k M S A,k M S D,k B T T,k I B A,k I B E,k F L J,k F L O,k F L S,k M T K,k I J I,k E D L,k J Q K,k G O O,k A O K,k F A B,k K B R,k L I F,k L B E,k D T J,k J B A,k F M S,k L D Q,k J E B,k G B K]),
  ([N A B D,P M O Q,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k S G J,k S G M,k E A G,k E A J,k E A L,k S I L,k A F K,k A A M,k B L I,k I M A,k K J K,k K I B,k I A B,k I K S,k I O E,k I T F,k O G S,k O G O,k B B R,k K S S,k K T E,k I D E,k F T L,k I B R,k G F B,k G D R,k A L I,k I L L,k O E F,k L B M,k L E I,k F R M,k F S S,k I B M,k K I G,k B F K,k L K L,k B F J,k J E B,k K D B,k G I K,k L M J,k F T D,k F T F,k L M Q,k O G M,k K K G,k K K I,k E I G,k G B K,k G B L,k E A T,k A E G,k L M I,k M M J,k K D R,k G S O,k S B E]), ([P K M O,P I K Q,N B D F,P K M Q,N M Q R,N D I K,N D E I,P G J M,P M O Q],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S I I,k D F Q,k A M S,k Q Q K,k S I M,k A F G,k G I T,k A A M,k M T R,k D G O,k A O J,k D O I,k I A B,k I T F,k J A L,k J B M,k E K Q,k E T G,k M D F,k Q R J,k E K A,k G M I,k B F K,k E J D,k E L G,k E J O,k E J Q,k A R K,k I S M,k O T K,k M G D,k R J T,k O F F,k O G M]),
  ([P I K Q,N D E L,N B D F,N M Q R,N D E I,P M O Q],[k A A B,k A A E,k A A G,k A A L,k A A O,k S G J,k S G M,k S I A,k S I M,k G J K,k A A M,k K J K,k I T F,k J A L,k J D Q,k A G R,k E J O,k B I L,k K R K,k E K A,k E K T,k M I G,k K K Q,k K R O,k E L B,k G I K,k G F B,k K R Q,k K R R,k G F K,k S I O,k E L E,k F I B,k Q K L,k A I F,k L M J,k F S A,k G M I,k K I F,k A R K,k E J D,k M D A]), ([N I K Q,P F J O,P F J K,P E F I],[k A A G,k A A O,k A A R,k D T M,k F T L,k D T O,k R A O,k D T R,k D T T,k Q E S]),
  ([P E I K,N M Q R,N B D F,P M O Q],[k A A A,k A A E,k A A K,k A A R,k S G J,k S I L,k S I M,k B F A,k A F G,k F T B,k G K L,k G K S,k E L L,k B F I,k Q R J,k B G D,k E J Q,k B G B,k S I R,k G L J,k S I Q]), ([N D E I,N M Q R,N B D F,P M O Q],[k A A I,k A A K,k S G J,k S I M,k S I S,k E T M,k E T J,k B G D,k S I Q,k B G B,k G L J]),
  ([N M Q R,P M O Q,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k S G J,k S G M,k S I L,k S I M,k S I S,k S I T,k D D T,k G J K,k A F G,k A A M,k A A T,k G K M,k G K O,k G K R,k O L I,k D G R,k M T O,k E L L,k I A B,k L B M,k F O B,k O G O,k M A I,k E L M,k R Q J,k M D J,k R S O,k F A L,k G I K,k E L G,k F R K,k J L B,k L J O,k B T T,k E O E,k R K A,k M T R]), ([N F G J,N L M Q,N B D F,N K M O,N I M Q,N E M Q,N G M Q,P A B D],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k S G J,k S G M,k R A R,k E J D,k S I L,k B J G,k G G B,k A F G,k F R I,k D T M,k A A M,k E L G,k E L K,k D T T,k G I D,k I T F,k O G S,k R A O,k D R E,k F T L,k O L F,k F T Q,k R L M,k L T R,k E S J,k G K K]),
  ([P M O Q,N B D F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k S G J,k S G M,k S I L,k S I M,k S J A,k A F G,k D T M,k A A M,k E J J,k D I E,k B O M,k E L L,k D T O,k G I R,k I A B,k I T G,k J A L,k J B O,k J D S,k J E A,k J E B,k O G S,k J K L,k E L R,k D O A,k R A R,k B B T,k S J B,k D J G,k D T T,k G K T,k B K E,k D J A,k R A O,k Q R J,k K S G,k Q L T,k E J Q,k M T G,k B L R,k M E B,k M T F,k G F Q]), ([P A B D,N K Q R,N F I O,N B D F,P F I L],[k A A G,k A A K,k A A O,k A A R,k S G J,k S G M,k E J K,k S I L,k S J D,k B M S,k A F G,k A F K,k D T M,k A A M,k G R F,k E L L,k E L Q,k G D L,k G J G,k I T F,k J B M,k A D E,k M A L,k M A Q,k D D K,k G L A,k G L J,k Q Q Q,k Q R J,k G F B,k A G R,k Q R K]),
  ([N K Q R,P F G J,N B D F],[k A A B,k A A G,k A A L,k A A O,k A A R,k S G M,k S I L,k D T M,k A A M,k E J J,k F T L,k R S O,k G I R,k I O E,k D G B,k K S R,k S J E,k E A G,k E A J,k I L L,k K S S,k G F B]), ([P K Q R,P F J K,P E F I],[k A A G,k A A O,k R A O,k D T M,k D T O,k D T T,k D T R,k Q E S]),
  ([P F I L,N B D F],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k S G J,k S G M,k S I L,k S J D,k A F G,k A F K,k D T M,k A A M,k E J J,k E L L,k D S K,k G D O,k G I D,k G I R,k G J G,k I K S,k I O E,k I T F,k K I S,k S J G,k D S Q,k A T R,k B B G,k F T L,k S J F,k I B M,k D G B,k K S R,k S J E,k E A J,k E A L,k K I G,k K Q R,k L M K,k G B L,k K Q B,k K D R,k Q R S,k B S I,k F Q J,k B S G,k J E K,k E G O]), ([N B D F],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S I L,k S J D,k S J I,k A F G,k D T M,k A A M,k F K K,k F T S,k M G A,k D S K,k G D O,k G I R,k G J G,k I K S,k I O E,k I T F,k S J G,k D S Q,k M E I,k A T R,k F O J,k F T L,k R S O,k E J O,k E L M,k G B L,k I B R,k L B M,k Q R J,k I B M,k E A L,k K I G,k L M K,k K Q B,k K D R,k Q R S,k B S I,k F Q J,k B S G,k J E K,k E G O])
]
private def rs49 : List (List Lit × List Cid) := [
  ([P F G I,P A D F,P E I L,N F G J,P J M R,P E F I],[k A A B,k A A G,k A A K,k A A L,k A A O,k S G J,k S G M,k S J J,k B A A,k F R I,k A A M,k I B M,k D S G,k A L F,k A M A,k D S F,k E R E,k I S J,k I O G,k M O Q,k E S L,k F B J,k I G T,k J O O,k J E D,k G M T]), ([N F J M,P E I L,P D J K,P I K Q,N F G J,P E F I,N A B D,P F J K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k S G J,k S G M,k S J J,k D T M,k A A M,k I B M,k I E R,k G I D,k I T F,k A L F,k A Q K,k A R S,k E E R,k F E K,k F E M,k B I S,k E R R,k E A Q,k A R R,k A D F,k D J Q,k S J K,k L B K,k E B B,k F B D,k F Q T,k B T L,k I F I,k B T J,k G Q R,k E S J,k I G S,k L L T,k J E D,k F F K,k G M T,k L G M,k J R J]),
  ([P M Q R,P D F G,P E F G,P G J K,P F J Q,N K Q R,P F K L,N F I L],[k A A G,k A A O,k S G M,k S J J,k A A M,k J E B,k O G S,k O I J,k F T R,k Q G T]), ([N F G I,N D E K,N F I L,P F J K,P M O Q,P E F M,P E F G,N K Q R,P B D G],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k B J O,k R S O,k B O M,k M B Q,k F B D,k F Q L,k A A M,k G A A,k B J J,k F T L,k I E R,k F R I,k B O L,k B T L,k I A B,k I K S,k I T F,k J B M,k J D K,k D S F,k F S B,k B T J,k F E S,k J B B,k K D M,k S J M,k D R M,k R E M,k D G S,k M T R,k M D J,k F A I,k F G J,k G I K,k L I O,k L M F,k M F E,k I B I,k F F A,k E S J,k J R E,k I G S]),
  ([P D F G,P M O Q,N G I L,P G J K,P E I L,P I K Q,P F G I,P G K L],[k A A G,k A A K,k A A O,k A A Q,k S G J,k S G M,k S J J,k A A M,k I B M,k A G G,k I E B,k J O O,k I K S,k J D Q,k O G S,k K E I,k F S B,k I I G,k E T G,k K D M,k Q I K,k M T R,k F G J]), ([P I K M,P K M Q,P E I L,P A D F,P B D G,P D G K,N F K M,N D E K,P B E L,P G J K,N D F G,P B F I,P D F I,P M O Q],[k A A G,k A A O,k A A Q,k S G J,k S G M,k S J J,k A A M,k M T R,k D I K,k I K S,k F A I,k F F A,k Q I T,k K E M,k J R G,k J G M,k G M T]),
  ([N I L M,P E K Q,P A D F,P B D G,P I K Q,P M O Q,P E I L,P D G K,P B E L,P G J K,N D F G,N F I L,P E F G,N G I L],[k A A G,k A A K,k A A O,k A A Q,k S G J,k S G M,k E I D,k E O Q,k F D S,k F T R,k A K S,k Q I K,k A A M,k M M O,k I B M,k I I Q,k A D J,k E S Q,k F B M,k I A B,k I K S,k J E B,k F D A,k B A K,k Q J G,k J M D,k K D B,k L L F,k L L O,k F G Q,k S J R,k E T G,k F I B,k K E I,k L M Q,k J E L,k J T I,k J L B]), ([P E I L,N A B D,N F I L,N K Q R,P F J K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k R S O,k E O R,k F D T,k F K K,k D T M,k A A M,k M G A,k F T L,k I B M,k I E R,k F R I,k M B R,k A G J,k D T O,k G I R,k I K S,k I T F,k O G S,k F I M,k A L B,k A Q K,k B T T,k K D R,k S J L,k E R E,k E A Q,k A M S,k M E I,k F A L,k G J F,k M G G,k E S E,k S J O,k I O G,k M M M,k S J Q,k E E M,k F B O,k L L E,k F G L,k J S L,k S J S,k B F Q,k I I G,k B F O,k J E L,k G O D]),
  ([N D F G,P B D G,N F I L,P F J K,N K Q R,N E I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k R S O,k B O M,k L B M,k F D T,k F K K,k D T M,k A A M,k F T L,k I E R,k E E M,k F B I,k F B J,k B O L,k B A G,k A Q D,k D T O,k G I R,k I A B,k O G S,k A Q K,k B T T,k I F I,k M M A,k M M M,k G J F,k F B O,k M M O,k L B L,k M F S,k F D A,k E R E,k F G L,k F M J,k M F T,k I A O,k I B D,k F L D,k E D T,k J M B,k J E M,k R A G,k J L K,k F M S,k L D S,k S I J,k J E B,k F F A,k G G E,k M G E]), ([N K M O,N E F J,P F K L,P K M Q,N E K M,N F K M,N D G K],[k A A G,k A A K,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k F A I,k F F A,k F L A,k F G J,k A A M,k F T D,k D I K,k J S Q,k I A O,k M M L,k I K S,k Q I J,k E D R,k K F J,k J R S,k J G R,k G O M]),
  ([P M O Q,P G L T,P G K Q,P I K Q,N M Q R,N F G I,P K M O,N F I L],[k A A G,k A A I,k A A K,k A A O,k A A Q,k S G M,k S J J,k F K K,k A A M,k M G G,k M T R,k I A B,k I K S,k I T F,k J B M,k F Q O,k R E M,k K F E,k E S E,k J O R]), ([P G I L,N E F J,N D E J,N F I L,P G K Q,P I K Q,N M Q R,P K M O,N E I L,P D F G],[k A A G,k A A I,k A A K,k A A O,k S G J,k S G M,k B J Q,k B D T,k F K K,k F M T,k D T M,k A A M,k B T L,k I L K,k D T O,k J B M,k B T J,k D D K,k S K D,k G J F,k L F E,k M D S,k E E F,k E R R,k J O R,k Q O S]),
  ([N A B D,N F I L,P F J K,N K Q R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k R S O,k S J T,k B O M,k F K K,k D T M,k A A M,k M G A,k F T L,k I E R,k F R I,k M B R,k E T M,k L B M,k B O L,k D T O,k G I R,k I A B,k I K S,k J B M,k O G S,k D K M,k F O J,k A Q K,k B T T,k D G T,k D K L,k I B R,k E A Q,k I B O,k F E S,k S K A,k I E B,k F S B,k O I T,k K D M,k L J I,k S J M,k F O B,k D G O,k L D T,k G I K,k L J O,k M G E,k S K B,k S K E,k B T G,k F L R,k F Q S,k M M M,k I A E,k R A S,k E D R,k E R R,k J E O,k M D R,k J L K,k G J F,k M G G,k M T R,k E S E,k J T O,k L J G,k F F F]), ([N F I L,P F J K,N K Q R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k R S O,k S K F,k B O M,k B O A,k E O R,k F D T,k F K K,k F T S,k D T M,k A A M,k M G A,k F T L,k I E R,k F R I,k A B E,k B O L,k B M T,k A G J,k J E Q,k G J T,k D T O,k G I R,k I A B,k I T F,k J B M,k O G S,k F I M,k G M B,k G M I,k E S B,k M G F,k J M I,k D D K,k G M J,k F F D,k O K I,k E R T,k J L F,k D G M,k D R E,k L J F,k K L L,k J E B,k A O E,k G K M,k G I K,k Q R O,k E T G,k L L O,k G J F,k E Q E,k M T R]),
  ([P K M Q,N D E F,N K M O,P F J K,P F I L],[k A A A,k A A D,k A A G,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k D O G,k A A M,k M T M,k E R L,k F T D,k I E M,k I T F,k J A L,k G E M,k B B I,k G R O,k I G O,k M A Q,k D F R,k A R I,k K I M,k B B G,k D F Q,k F F A,k L L I,k L L O,k F E B,k Q J D,k L M L,k E A Q,k J R D,k F G J,k M I A,k M M L,k E F K,k Q I F,k I O G,k F B D]), ([N D E F,N K M O,P F J K,P F I L],[k A A G,k A A L,k A A O,k A A R,k S G J,k S G M,k S J J,k S K I,k D J Q,k D T M,k G I T,k A A M,k E R L,k I E M,k G I R,k G J G,k I T F,k O G S,k B B I,k G R O,k I G O,k F D O,k I O Q,k B B G,k M T G,k B I L,k J E B,k F J D,k G I K,k O A O,k L E I,k L L I,k E B J,k F E B,k K K S,k G M T,k L M L,k A T F,k E K T,k J T E,k A T E,k J F L,k E B D])
]
private def rs50 : List (List Lit × List Cid) := [
  ([P K M Q,N K M O,N K Q R,P F I L,N E F I,N E F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k S G J,k S G M,k A A M,k M T L,k M T M,k B B E,k I K S,k J A L,k J B M,k D M K,k G E M,k F L A,k L G T,k D G R,k D A A,k L B G,k K F B,k M F E,k F A I,k B T T,k B A O,k J R O,k F J J,k G O K,k J G Q,k E D T,k I B D,k R L J,k F M I,k F L R,k M I A,k I I T,k E B T]), ([N K M O,P F J K,N K Q R],[k A A G,k A A K,k A A L,k A A O,k A A R,k S G J,k S G M,k S K G,k D T M,k A A M,k B L G,k B O G,k S K J,k G I R,k I K S,k J A L,k O G S,k B O E,k I A I,k I A Q,k R A F,k L I A,k S K K,k A K K,k B R Q,k J E B,k F Q A,k G I K,k K A E,k K A Q,k L D B,k E E G,k E T T,k J F E,k J Q G,k G O K]),
  ([N E F I,P F I L,P J M O,N K Q R,P G M O,N D E M,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k S G J,k S G M,k S J J,k D J O,k D T M,k A A M,k B L I,k E R L,k F K E,k L B I,k B O G,k I E M,k G I K,k G I D,k I K S,k J A L,k J B M,k F K A,k B O E,k A R I,k A K L,k B R T,k M O D,k I A Q,k K B L,k L E R,k A O M,k F O M,k Q O L,k A Q Q,k B J J,k Q O O,k G S O,k I I T,k Q O Q,k F I M,k F O J,k G F B,k I B R,k L B G,k E E F,k O R T,k G O K,k J R R,k E B B,k G K D,k J E J,k L T K,k E S J]), ([P F G J,P G J K,N K Q R,P J M O,N F I O,N B F I,N D G J,N A E F],[k A A G,k A A O,k A A R,k S G M,k O S I,k A A M,k J R R,k J A L,k F I M,k M G R]),
  ([P G J K,P G L T,N B F I,N K Q R,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S K G,k S K L,k M T B,k D T M,k G I T,k A A M,k E D E,k E O L,k E O M,k E O O,k I E M,k D M I,k D T O,k G I D,k G I R,k D O I,k I K S,k I T F,k J B M,k A B D,k M T R,k K I M,k D G M,k O A S,k D O O,k J D O,k A K L,k D D K,k M O E,k F Q G,k G G L,k G J F,k K B G,k S K M,k A I K,k G R O,k L L J,k E M Q,k K B A,k S K O,k E Q Q,k S J K,k E O G,k F B D,k F Q S,k G O J,k M D S,k M F A,k E F R,k F I M,k L B J,k S J L,k G R T,k J E I]), ([N G J K,N B E I,P J M O,P F I L,N A E F,P E L T,N D G M,N K Q R],[k A A A,k A A G,k A A L,k A A O,k S G J,k S G M,k G F B,k F G A,k A A M,k Q Q Q,k I T F,k E A R,k L M G,k J Q D]),
  ([N B F I,P F J K,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S K G,k S K L,k M T B,k D T M,k G I T,k A A M,k E D E,k E O L,k E O M,k B O G,k I E M,k D M I,k D T O,k G I D,k G I R,k D O I,k I K S,k I T F,k A B D,k M T R,k B O E,k D G M,k O A S,k D O O,k J D O,k A K L,k L M K,k F Q G,k G G L,k G J F,k K B G,k S K M,k A I K,k A L E,k G R O,k L L J,k M A Q,k E M Q,k K B A,k K O I,k E Q Q,k S K R,k K I I,k S K Q,k S K O,k B L E,k B T J,k S J K,k B K D]), ([N F G I,P F J K,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S K G,k S K L,k S K S,k B J I,k F B D,k M T B,k D T M,k G I T,k A A M,k B L G,k F T L,k I E M,k M K Q,k G O K,k D M I,k D T O,k G I D,k D O I,k I K S,k J B M,k E E Q,k F D M,k B T J,k A B E,k D G M,k D O O,k A K L,k D D K,k M T R,k G R E,k F Q G,k G G L,k G J F,k M F A,k K B G,k M D S,k F I M,k S K M,k A L E,k S J L,k E T L]),
  ([N J K Q,P E I L,N B E F,P B D J,N E I K,P F G J,N K Q R],[k A A B,k S G J,k F I M,k G F B,k J R J,k I O K,k G M T,k E B I]), ([P F J K,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S K G,k S K L,k S K S,k S K T,k M T B,k D T M,k G I T,k A A M,k F T L,k I E M,k D J R,k G O K,k D M I,k D T O,k G I D,k G I R,k D O I,k I K S,k I T F,k J A L,k A Q F,k F D M,k F D O,k A B E,k D G M,k D G B,k D O O,k A K L,k M T R,k L M K,k K E S,k F Q G,k G G L,k G J F,k K B G,k K O I,k K O J,k O R S,k S K M,k E A R,k E B B,k A L E,k I G O,k E T L,k S L A,k L L K,k M G R,k J O T,k F F T]),
  ([P E I L,N D F G,N F J K,P J K Q,P F G K,N E I K],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S G O,k D E I,k J D B,k D K I,k E O T,k F E G,k G A Q,k A A M,k B L I,k I B M,k D E T,k A G M,k J Q B,k D Q I,k I A B,k I K S,k O G S,k A R F,k E T G,k Q Q K,k G M T,k K E A,k K E K,k I I G,k I E M,k J M K,k K E L,k M T E,k M D I,k A B O,k A I O,k J F D,k J E B,k E D M,k E B I,k E E O,k G G E,k L G G,k K F Q,k G G L,k F I J,k M T R]), ([N M Q R,N K M Q,P D F K],[k A A E,k A A G,k A A O,k S G M,k S J J,k G D B,k G J K,k A A M,k K A J,k I K S,k A K K]),
  ([N L M Q,P A B I,P D F K,N E I L],[k A A E,k A A G,k A A O,k S G M,k S J J,k F M S,k G D A,k A A M,k J T B,k O G S,k G Q D]), ([P F G J,N K Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S L B,k D D T,k D T M,k A A M,k B L I,k F T L,k B Q D,k E O T,k F E G,k G A T,k M E K,k S G G,k S G O,k J D F,k D T O,k I A B,k I K S,k D E F,k B Q B,k A G M,k A R F,k D A I,k J Q B,k S F Q,k R S S,k K D J,k K F L,k J D K,k E R T,k K E A,k I E M,k K E I,k F B O,k M J J,k S L D,k D B D,k L J F,k L J L,k F D E,k Q Q D,k F F D,k E T T,k L J E,k B Q L,k G J F,k E D Q,k E S E,k J F I,k L J G,k J L K,k S L F,k J E B,k F F F,k S L E,k J T O,k M T M,k M T R,k F I J]),
  ([N K Q R],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S L B,k S L G,k D T M,k A A M,k B L I,k F T L,k B Q D,k E I F,k E O T,k F E G,k G A O,k G A T,k S G G,k F R I,k D T O,k I A B,k I K S,k I T F,k J B M,k O G S,k B Q B,k A E G,k A G M,k A R F,k J Q L,k D G B,k M M I,k J O B,k K F I,k L M D,k K E A,k I E M,k K F E,k K F G,k B T L,k G O M,k G S O,k I J L,k J Q A,k B T J,k A B R,k J F G,k F Q O,k F T R,k I G S,k E D M,k E E T,k J E B,k E S J,k S L E,k I B I,k K F Q,k L I L,k F I J,k E T S,k M T R,k J F F,k G D M,k E D S,k L E T]), ([P D F G],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k S J J,k S L I,k A A M,k J D Q,k O G O,k F K G,k I K E,k S J G,k J Q T,k F E G,k F R I,k Q A E,k M S A])
]
private def rs51 : List (List Lit × List Cid) := [
  ([P K M Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A R,k S G J,k S G M,k S J J,k S L I,k S L J,k D T M,k A A M,k M T M,k F T B,k D T O,k G I R,k I O A,k J A J,k J B J,k J D Q,k J E A,k O G O,k O I D,k A T M,k B R D,k B R J,k F B Q,k D F R,k F K G,k I K E,k J B R,k Q F D,k S J G,k B O Q,k B Q A,k F E F,k G B K,k G B Q,k Q F I,k O Q K,k Q F E,k I B M,k L J B,k B Q L,k Q F B,k F A B,k E S E,k E D Q,k L I T,k J F I,k F F F,k G Q A,k J T O]), ([],[k A A G,k A A L,k A A O,k A A R,k S G M,k S J J,k S L I,k S L K,k D T M,k A A M,k F T E,k O F K,k G I R,k E A F,k I K M,k J D Q,k O G R,k O G S,k D T E,k D O E,k E A E,k O G G,k A K I,k F K G,k J D O,k D T J,k A K O,k S J G,k D O Q,k F E G,k J E B,k O K G])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))) (.node (.node (.node (.node (.leaf rs26) (.node (.leaf rs27) (.leaf rs28))) (.node (.leaf rs29) (.node (.leaf rs30) (.leaf rs31)))) (.node (.node (.leaf rs32) (.node (.leaf rs33) (.leaf rs34))) (.node (.node (.leaf rs35) (.leaf rs36)) (.node (.leaf rs37) (.leaf rs38))))) (.node (.node (.node (.leaf rs39) (.node (.leaf rs40) (.leaf rs41))) (.node (.leaf rs42) (.node (.leaf rs43) (.leaf rs44)))) (.node (.node (.leaf rs45) (.node (.leaf rs46) (.leaf rs47))) (.node (.node (.leaf rs48) (.leaf rs49)) (.node (.leaf rs50) (.leaf rs51))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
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
  have he11 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p12.1⟩
  have he13 : EvalCl fn [P F I K] := ⟨P F I K, List.Mem.head _, p12.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1.main
