import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1922 original clauses, 385
learned clauses, 11107 unit-propagation hints, max 85 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [P D E F], [P O Q R], [P G I L]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m1F A B D F, .m3F A B D I, .m1T A B E F, .m2F A B E F, .m3F A B E F,
  .m1T A B E G, .m3F A B E K, .m1T A B F G, .m1F A B G J, .m1F A B J K, .m3F A B J K, .m1T A D E F, .m2T A D E F,
  .m3T A D E F, .m2T A D E J, .m1F A D E K, .m3F A D E K, .m3T A D F G, .m3T A D F K, .m3F A E F J, .m3T A E F J,
  .m3F A E F K, .m3F A E F M, .m3F A E F Q, .m3F A E J K, .m3F A E J M, .m3F A E J Q, .m3F A F I K, .m2F A F J K
]
private def sp1 : List (OrigSpec) := [
  .m3F A F J K, .m3F A F J M, .m3F A K M Q, .m1F B D E F, .m1F B D E J, .m2F B D E J, .m3F B D E J, .m2F B D E M,
  .m1T B D F G, .m3T B D F G, .m1F B D F I, .m1T B D F I, .m3T B D F I, .m3T B D G I, .m1F B D G J, .m3F B D G J,
  .m3T B D G L, .m1F B D I J, .m2F B D J K, .m3F B D J K, .m2F B D J M, .m3F B D J M, .m1T B E F G, .m3T B E F G,
  .m1F B E F I, .m1T B E F J, .m3F B E F J, .m3T B E F J, .m3F B E F K, .m2F B E F M, .m3F B E F M, .m3F B E G J
]
private def sp2 : List (OrigSpec) := [
  .m1F B E J K, .m3F B E J K, .m1F B E J M, .m3F B E J M, .m3F B E J Q, .m3F B E K Q, .m3F B E K R, .m3F B E M Q,
  .m3T B F G M, .m1F B F I J, .m3F B F J K, .m1T B F J M, .m2F B F J M, .m3F B F J M, .m3T B F K M, .m3T B G I L,
  .m3F B K M Q, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I, .m2T D E F I, .m1T D E F J, .m2F D E F J,
  .m3T D E F J, .m1T D E F K, .m2T D E F L, .m1T D E F M, .m3T D E F M, .m2T D E F O, .m3T D E F O, .m2T D E G I
]
private def sp3 : List (OrigSpec) := [
  .m1F D E G J, .m1F D E I J, .m3F D E J K, .m1T D E J M, .m3F D E M Q, .m3F D E M R, .m3F D E Q R, .m2F D F G I,
  .m3F D F G I, .m2F D F G J, .m1T D F G L, .m2T D F G L, .m1T D F G M, .m2F D F G M, .m2T D F G O, .m3T D F G O,
  .m1F D F I J, .m2F D F I K, .m3F D F I K, .m1F D F I M, .m2F D F I M, .m3F D F I M, .m2F D F J K, .m3F D F J K,
  .m1T D F J M, .m3F D F J M, .m3T D F J M, .m2T D F J R, .m3T D F J R, .m1F D G I J, .m1T D G I J, .m1F D G I L
]
private def sp4 : List (OrigSpec) := [
  .m2T D G I L, .m3T D G I L, .m2F D G J K, .m3F D G J K, .m1F D G J L, .m2T D G J L, .m3T D G J L, .m1T D G J M,
  .m3T D G J M, .m2T D G K L, .m3T D G L R, .m2T D I L O, .m3T D I L O, .m3T D I M O, .m1T D J K M, .m3F D J M R,
  .m1F E F G I, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m1F E F I J, .m1F E F I Q, .m1F E F J K, .m2F E F J K,
  .m3F E F J K, .m1F E F J M, .m1T E F J M, .m2F E F J M, .m3F E F J M, .m3T E F J M, .m3F E F J Q, .m2F E F K Q
]
private def sp5 : List (OrigSpec) := [
  .m3F E F K Q, .m2F E F M Q, .m3F E F M Q, .m3T E F M Q, .m3F E F O Q, .m2F E F Q R, .m3F E F Q R, .m3F E G I J,
  .m1F E G I M, .m2F E G J K, .m3F E G J K, .m2F E G J Q, .m1F E I J M, .m2F E I O Q, .m1F E J K M, .m2F E J K M,
  .m3F E J K M, .m2F E J K Q, .m3F E J K Q, .m2F E J K T, .m3F E J K T, .m3F E J L M, .m2T E J M Q, .m3F E J M Q,
  .m3T E J M Q, .m3F E K M O, .m1T E K M Q, .m3F E K M Q, .m3F E K O Q, .m3F E K O R, .m2F E K Q R, .m3F E K Q R
]
private def sp6 : List (OrigSpec) := [
  .m2F E K S T, .m3F E K S T, .m1F E M O Q, .m1F E M S T, .m3F E M S T, .m1F F G I J, .m3F F G I J, .m1F F G I M,
  .m2F F G I M, .m1F F G I O, .m3F F G I O, .m2T F G J L, .m1F F G J M, .m2T F I J K, .m1F F I J L, .m2T F I J L,
  .m1F F I J M, .m2T F I L O, .m3T F I M O, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m3F F J K O,
  .m1F F J K Q, .m2F F J K Q, .m3F F J K Q, .m3F F J K R, .m2F F J K S, .m3F F J K S, .m1F F J L M, .m3F F J L M
]
private def sp7 : List (OrigSpec) := [
  .m2T F J L R, .m2F F J M O, .m2T F J M O, .m3T F J M O, .m1T F J M Q, .m2F F J M Q, .m3F F J M Q, .m2F F J Q R,
  .m3F F K L Q, .m2F F K M O, .m2T F K M O, .m3F F K M O, .m1F F K M Q, .m2F F K M Q, .m2T F K M Q, .m3F F K M Q,
  .m3F F K M S, .m1F F K O Q, .m3F F K O Q, .m1F F K Q R, .m2F F K Q R, .m2F F K R S, .m1T F L M O, .m2T F L M Q,
  .m2T F L M R, .m3T F L O Q, .m2F F M O Q, .m3F F M O Q, .m2F F M Q R, .m3F F M Q R, .m3T F M Q S, .m2T F M R S
]
private def sp8 : List (OrigSpec) := [
  .m2T F O Q R, .m3T F O Q R, .m3F F Q R S, .m2T G I J K, .m3T G I J K, .m1F G I J L, .m2T G I J L, .m1F G I J M,
  .m2F G I J Q, .m1F G I K L, .m2T G I L O, .m3T G I L O, .m1T G I M O, .m3T G I M O, .m2T G I O R, .m3T G I O R,
  .m2T G I Q R, .m3T G I Q R, .m2T G I R S, .m3T G I R S, .m2T G J K L, .m3T G J K L, .m3T G J K M, .m1T G L M O,
  .m3T G L M Q, .m2T G M R S, .m1T G O Q R, .m3T G O Q R, .m2T G O R S, .m3T G O R S, .m2T I J K L, .m3T I J K L
]
private def sp9 : List (OrigSpec) := [
  .m1T I J K M, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m3T I J K Q, .m1T I J K R, .m2T I J K R,
  .m3T I J K R, .m2T I J K T, .m3T I J K T, .m2T I J L O, .m1T I J M O, .m2T I J M O, .m3T I J M O, .m2T I J M Q,
  .m3T I J M Q, .m3T I J M R, .m2T I J Q R, .m3T I J Q R, .m3T I K M R, .m3F I K O R, .m2T I L M O, .m3T I L M O,
  .m3T I L O R, .m2T I M R S, .m3T I M R S, .m1F I O Q R, .m3T I O Q R, .m2T J K M O, .m3F J K M O, .m1F J K M Q
]
private def sp10 : List (OrigSpec) := [
  .m2T J K M Q, .m3F J K M Q, .m3T J K M Q, .m1F J K M S, .m3F J K M S, .m1F J K Q S, .m3F J K Q S, .m1F J K Q T,
  .m3F J K Q T, .m1F J L M O, .m2T J L M O, .m1F J L M Q, .m1F J L M S, .m1F J L Q R, .m1F J M O Q, .m2F J M O Q,
  .m3F J M O Q, .m1F J M O R, .m3F J M O R, .m1F J M Q R, .m2T J M Q R, .m3F J M Q R, .m1T J M Q S, .m2F J M Q S,
  .m2F J Q R S, .m3F J Q R S, .m3F J Q R T, .m2F K L M Q, .m2F K L O R, .m2F K L Q R, .m1F K M O Q, .m2F K M O Q
]
private def sp11 : List (OrigSpec) := [
  .m2T K M O R, .m3T K M O R, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R, .m2T K M Q S, .m3T K M Q S, .m2F K M R S,
  .m2T K M R S, .m2T K M S T, .m2T K O Q R, .m3T K O Q R, .m2F K O Q S, .m2T K Q R S, .m2T K Q R T, .m3F K Q R T,
  .m2F K Q S T, .m2T K Q S T, .m3F K Q S T, .m2F K R S T, .m2T K R S T, .m1T L M O R, .m2T L M O R, .m3T L M O R,
  .m2T L M O S, .m2T L M O T, .m1T L M Q R, .m3T L M Q S, .m2T L M R S, .m1T L O Q R, .m3T L O Q R, .m1F M O Q R
]
private def sp12 : List (OrigSpec) := [
  .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m3T M O Q S, .m2F M O R S, .m2F M Q R S, .m3F M Q R S, .m3T M Q R S,
  .m2F M Q S T, .m1T O Q R S, .m2T O Q R S, .m3T O Q R S, .m3T O Q R T, .m2T O Q S T, .m3T O Q S T, .m1T Q R S T,
  .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F L,
  .k5 A B D F O, .k5 A B D G I, .k5 A B D G J, .k5 A B D G L, .k5 A B D G O, .k5 A B D I L, .k5 A B D J L, .k5 A B D K L
]
private def sp13 : List (OrigSpec) := [
  .k5 A B D L O, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F M, .k5 A B E G M, .k5 A B E I L, .k5 A B E J L,
  .k5 A B F G L, .k5 A B F M O, .k5 A B G I L, .k5 A B G J L, .k5 A B G L O, .k5 A D E F G, .k5 A D E J M, .k5 A D F G L,
  .k5 A D F G O, .k5 A D F I L, .k5 A D F J O, .k5 A D G I L, .k5 A D G L O, .k5 A D G L R, .k5 A D L O S, .k5 A E F I O,
  .k5 A E F J L, .k5 A E F J M, .k5 A E F J O, .k5 A E F L O, .k5 A E F M R, .k5 A F G L O, .k5 A F I M O, .k5 A G I K L
]
private def sp14 : List (OrigSpec) := [
  .k5 A G I L O, .k5 A G I O R, .k5 A G J K L, .k5 A I J K L, .k5 B D F G L, .k5 B D F G O, .k5 B D F G Q, .k5 B D F J L,
  .k5 B D F J O, .k5 B D F J Q, .k5 B D F K L, .k5 B D F K M, .k5 B D F K O, .k5 B D F L O, .k5 B D F M O, .k5 B D G I L,
  .k5 B D G J L, .k5 B D G J M, .k5 B D G K L, .k5 B D G L O, .k5 B D G L R, .k5 B D G R S, .k5 B D I K L, .k5 B D I L O,
  .k5 B D I M O, .k5 B D I M R, .k5 B D I O R, .k5 B E F G L, .k5 B E F G O, .k5 B E F J L, .k5 B E F J M, .k5 B E F J Q
]
private def sp15 : List (OrigSpec) := [
  .k5 B E F K M, .k5 B E G I L, .k5 B E G J L, .k5 B E I L R, .k5 B E I M O, .k5 B E J K L, .k5 B E J K Q, .k5 B E J M O,
  .k5 B E J M R, .k5 B E J Q R, .k5 B F I M O, .k5 B F I O R, .k5 B F I Q R, .k5 B F J L R, .k5 B F M O R, .k5 B F M Q S,
  .k5 B G I K L, .k5 B G I L O, .k5 B G I L Q, .k5 B G I O R, .k5 B G J K L, .k5 B G J M O, .k5 B G J O R, .k5 B G L M O,
  .k5 B G M O R, .k5 B I J K L, .k5 B J K O R, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O, .k5 D E F I L, .k5 D E F I O
]
private def sp16 : List (OrigSpec) := [
  .k5 D E F I R, .k5 D E F J L, .k5 D E F J M, .k5 D E F J O, .k5 D E F J Q, .k5 D E F K M, .k5 D E F K O, .k5 D E F K Q,
  .k5 D E F K R, .k5 D E F L O, .k5 D E F M O, .k5 D E F M Q, .k5 D E F M R, .k5 D E F O R, .k5 D E F Q R, .k5 D E G I L,
  .k5 D E G J L, .k5 D E G K L, .k5 D E G L O, .k5 D E G O R, .k5 D E G Q R, .k5 D E I L O, .k5 D E I M O, .k5 D E I O R,
  .k5 D E I Q R, .k5 D E J K L, .k5 D E J L O, .k5 D E J L R, .k5 D E J M O, .k5 D E J M Q, .k5 D E J M R, .k5 D E J M S
]
private def sp17 : List (OrigSpec) := [
  .k5 D E J O R, .k5 D E J Q R, .k5 D E M O R, .k5 D E M Q R, .k5 D F G L O, .k5 D F G O R, .k5 D F G Q R, .k5 D F G R S,
  .k5 D F I L O, .k5 D F I L R, .k5 D F I M O, .k5 D F I M R, .k5 D F I O R, .k5 D F I R S, .k5 D F J L O, .k5 D F J L Q,
  .k5 D F J L S, .k5 D F J M O, .k5 D F J M Q, .k5 D F J M R, .k5 D F J O R, .k5 D F J Q R, .k5 D F J Q S, .k5 D F L M O,
  .k5 D F L Q R, .k5 D F L R S, .k5 D F M O R, .k5 D F M Q R, .k5 D F M Q S, .k5 D F M R S, .k5 D F O Q R, .k5 D G I J K
]
private def sp18 : List (OrigSpec) := [
  .k5 D G I K L, .k5 D G I K M, .k5 D G I K T, .k5 D G I L O, .k5 D G I L Q, .k5 D G I L R, .k5 D G I L S, .k5 D G I L T,
  .k5 D G I M O, .k5 D G I M R, .k5 D G I O R, .k5 D G I Q R, .k5 D G I R S, .k5 D G J K L, .k5 D G J K Q, .k5 D G J L Q,
  .k5 D G J M O, .k5 D G J M R, .k5 D G J O R, .k5 D G J Q R, .k5 D G L M O, .k5 D G L O Q, .k5 D G L O R, .k5 D G L Q S,
  .k5 D G L R S, .k5 D G L S T, .k5 D G M O R, .k5 D I J K L, .k5 D I J K M, .k5 D I J K Q, .k5 D I J K R, .k5 D I J K S
]
private def sp19 : List (OrigSpec) := [
  .k5 D I J K T, .k5 D I J M Q, .k5 D I J M S, .k5 D I K R S, .k5 D I L M O, .k5 D I L O R, .k5 D I L O T, .k5 D I L Q R,
  .k5 D I M O R, .k5 D I M Q R, .k5 D I M R S, .k5 D I O Q R, .k5 D J K M O, .k5 D J L R S, .k5 D J M O S, .k5 D L M O S,
  .k5 D L M Q R, .k5 D M O R S, .k5 E G I L O, .k5 E G I R S, .k5 E G J K L, .k5 E G J K Q, .k5 E I J K L, .k5 E I J K R,
  .k5 E I J M Q, .k5 E J M O R, .k5 E J M Q R, .k5 E L M Q R, .k5 E L M R S, .k5 F G L R S, .k5 F G O Q R, .k5 F I J K L
]
private def sp20 : List (OrigSpec) := [
  .k5 F I J K M, .k5 F I J K Q, .k5 F I J K R, .k5 F I J K S, .k5 F I M O R, .k5 F I M Q R, .k5 F I M R S, .k5 F J M O R,
  .k5 F J M O T, .k5 F K M O R, .k5 F K O Q R, .k5 F K Q S T, .k5 F L M Q R, .k5 F L M R S, .k5 F L O Q R, .k5 F L O R S,
  .k5 F L R S T, .k5 F O Q R S, .k5 F O R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K Q, .k5 G I J K R,
  .k5 G I J K S, .k5 G I J K T, .k5 G I J M Q, .k5 G I J M R, .k5 G I K M O, .k5 G I K R S, .k5 G I L M O, .k5 G I L M Q
]
private def sp21 : List (OrigSpec) := [
  .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L R S, .k5 G I M O R, .k5 G I M Q R,
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T, .k5 G I Q R T, .k5 G I R S T, .k5 G J K L R,
  .k5 G J K M O, .k5 G J K M R, .k5 G J K O R, .k5 G J K Q R, .k5 G J K R S, .k5 G J L Q R, .k5 G J L R S, .k5 G J M O R,
  .k5 G J M Q R, .k5 G J M R S, .k5 G J O R S, .k5 G K O Q R, .k5 G L M O R, .k5 G L M O S, .k5 G L M Q R, .k5 G L M Q S
]
private def sp22 : List (OrigSpec) := [
  .k5 G L M R S, .k5 G L O Q R, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q S T, .k5 G L R S T, .k5 G M O Q R,
  .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T, .k5 G O R S T, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K M O,
  .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R,
  .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L M Q, .k5 I J M O R
]
private def sp23 : List (OrigSpec) := [
  .k5 I J M O S, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J M S T, .k5 I J O Q R, .k5 I J O R S,
  .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M R S,
  .k5 I K O Q R, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I M O Q R, .k5 I O Q R S, .k5 I O Q R T,
  .k5 I O Q S T, .k5 I O R S T, .k5 J K Q R S, .k5 J M Q R S, .k5 J M Q R T, .k5 J O Q R S, .k5 J Q R S T, .k5 K M O Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S,
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T,
  .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S, .k5 M O Q R T, .k5 M O R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E G J,
  .k6 A B D E J K, .k6 A B D E J M, .k6 A B D E K M, .k6 A B D E K Q, .k6 A B D E K R, .k6 A B D E K S, .k6 A B D E K T, .k6 A B D E M Q
]
private def sp25 : List (OrigSpec) := [
  .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S,
  .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F I J, .k6 A B D F J K, .k6 A B D F K M, .k6 A B D F K Q, .k6 A B D F K S, .k6 A B D F M Q,
  .k6 A B D G I J, .k6 A B D I J M, .k6 A B D I J O, .k6 A B D I J Q, .k6 A B D I L M, .k6 A B D J K M, .k6 A B D J K Q, .k6 A B D J K R,
  .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J Q S, .k6 A B E F J K, .k6 A B E F K M, .k6 A B E F K Q, .k6 A B E F K S, .k6 A B E F K T
]
private def sp26 : List (OrigSpec) := [
  .k6 A B E F M Q, .k6 A B E F M S, .k6 A B E F M T, .k6 A B E F O Q, .k6 A B E F Q R, .k6 A B E F Q S, .k6 A B E F Q T, .k6 A B E F S T,
  .k6 A B E I J M, .k6 A B E J K M, .k6 A B E J K Q, .k6 A B E J K S, .k6 A B E J K T, .k6 A B E K Q R, .k6 A B E K R S, .k6 A B E K S T,
  .k6 A B E M O Q, .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M Q T, .k6 A B E M S T, .k6 A B E Q R S, .k6 A B E Q R T, .k6 A B E Q S T,
  .k6 A B E R S T, .k6 A B F J K M, .k6 A B F J K Q, .k6 A B F K S T, .k6 A B F Q R S, .k6 A B G J K M, .k6 A B G J K Q, .k6 A B J M O Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A B K M O Q, .k6 A B K Q R S, .k6 A B K Q R T, .k6 A B K R S T, .k6 A B M Q R S, .k6 A B Q R S T, .k6 A D E J K M, .k6 A D E K Q R,
  .k6 A D E K S T, .k6 A D E M R S, .k6 A D E Q R S, .k6 A D E Q R T, .k6 A D E R S T, .k6 A D F J K Q, .k6 A D F J K S, .k6 A D F J K T,
  .k6 A D F K R S, .k6 A D F K S T, .k6 A D G J K Q, .k6 A D G J M Q, .k6 A D J M O Q, .k6 A D K Q R S, .k6 A E F G I J, .k6 A E F I L M,
  .k6 A E F J K M, .k6 A E F J K Q, .k6 A E F J K R, .k6 A E F J K S, .k6 A E F J K T, .k6 A E F J M Q, .k6 A E F J M R, .k6 A E F J O Q
]
private def sp28 : List (OrigSpec) := [
  .k6 A E F J R S, .k6 A E F K O Q, .k6 A E F K Q S, .k6 A E F K Q T, .k6 A E F K S T, .k6 A E F M O Q, .k6 A E F M Q R, .k6 A E F M Q S,
  .k6 A E F M Q T, .k6 A E F M R S, .k6 A E F M S T, .k6 A E F O R S, .k6 A E F Q R S, .k6 A E F Q R T, .k6 A E F Q S T, .k6 A E F R S T,
  .k6 A E J K M S, .k6 A E J K Q R, .k6 A E J M O Q, .k6 A E J M O R, .k6 A E J M Q R, .k6 A E J M R S, .k6 A E J Q R S, .k6 A E K M O Q,
  .k6 A E K O R S, .k6 A E K Q R S, .k6 A E K Q S T, .k6 A E K R S T, .k6 A E M O R S, .k6 A E M Q R S, .k6 A E M Q R T, .k6 A E M Q S T
]
private def sp29 : List (OrigSpec) := [
  .k6 A E M R S T, .k6 A E Q R S T, .k6 A F J K M T, .k6 A F J L O Q, .k6 A F J M O Q, .k6 A F K M O Q, .k6 A F K O R S, .k6 A F M Q R S,
  .k6 A F Q R S T, .k6 A G I K R S, .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M Q S T, .k6 A K M R S T, .k6 A K Q R S T, .k6 A M Q R S T,
  .k6 B D E G I J, .k6 B D E G J K, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K Q, .k6 B D E J K R, .k6 B D E J K S, .k6 B D E J K T,
  .k6 B D E J M Q, .k6 B D E J M R, .k6 B D E J O Q, .k6 B D E K Q R, .k6 B D E K R S, .k6 B D E K S T, .k6 B D E M O Q, .k6 B D E M Q R
]
private def sp30 : List (OrigSpec) := [
  .k6 B D E M Q S, .k6 B D E M Q T, .k6 B D E M S T, .k6 B D E Q R S, .k6 B D E Q R T, .k6 B D E Q S T, .k6 B D E R S T, .k6 B D F G I J,
  .k6 B D F I M R, .k6 B D F J K M, .k6 B D F J K Q, .k6 B D F J K R, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F J M O, .k6 B D F J M Q,
  .k6 B D F J M R, .k6 B D F J O Q, .k6 B D F K Q R, .k6 B D F K S T, .k6 B D G I J M, .k6 B D G I J Q, .k6 B D G I O Q, .k6 B D G J K M,
  .k6 B D G J K Q, .k6 B D G J K R, .k6 B D G J K T, .k6 B D J K M R, .k6 B D J K Q R, .k6 B D J K S T, .k6 B D J M O Q, .k6 B D K M O Q
]
private def sp31 : List (OrigSpec) := [
  .k6 B D K Q R S, .k6 B E F G I J, .k6 B E F G I K, .k6 B E F I L M, .k6 B E F I L O, .k6 B E F J K M, .k6 B E F J K Q, .k6 B E F J K R,
  .k6 B E F J K S, .k6 B E F J K T, .k6 B E F J M O, .k6 B E F J M R, .k6 B E F J O Q, .k6 B E F J Q R, .k6 B E F K M S, .k6 B E F K Q R,
  .k6 B E F K Q S, .k6 B E F K Q T, .k6 B E F K S T, .k6 B E F M O Q, .k6 B E F M O R, .k6 B E F M Q R, .k6 B E F M Q S, .k6 B E F M Q T,
  .k6 B E F M S T, .k6 B E F Q R S, .k6 B E F Q R T, .k6 B E F Q S T, .k6 B E F R S T, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S
]
private def sp32 : List (OrigSpec) := [
  .k6 B E J K M T, .k6 B E J K O Q, .k6 B E J K Q R, .k6 B E J K Q S, .k6 B E J K R T, .k6 B E J K S T, .k6 B E J L O Q, .k6 B E J M O Q,
  .k6 B E J M Q R, .k6 B E J M Q S, .k6 B E J M Q T, .k6 B E J M R S, .k6 B E K M O Q, .k6 B E K O R S, .k6 B E K Q R S, .k6 B E K Q S T,
  .k6 B E K R S T, .k6 B E M O R S, .k6 B E M Q R S, .k6 B E M Q S T, .k6 B E M R S T, .k6 B E Q R S T, .k6 B F J K M Q, .k6 B F J K M T,
  .k6 B F J M O Q, .k6 B F K M O Q, .k6 B F K O R S, .k6 B F M O R S, .k6 B F M Q R S, .k6 B F Q R S T, .k6 B G J K O Q, .k6 B G J K Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 B G J M O Q, .k6 B K M O R S, .k6 B K M Q R S, .k6 B K M Q S T, .k6 B K M R S T, .k6 B K Q R S T, .k6 B M Q R S T, .k6 D E M Q S T,
  .k6 D E Q R S T, .k6 D F G I J M, .k6 D F G I J Q, .k6 D F G I K Q, .k6 D F G J K Q, .k6 D F G J K T, .k6 D F J K M O, .k6 D F J K M R,
  .k6 D F J K M S, .k6 D F J K M T, .k6 D F J K Q S, .k6 D F J K R S, .k6 D F J K S T, .k6 D F J Q S T, .k6 D G J K M T, .k6 D G J K O Q,
  .k6 D K M Q S T, .k6 D K Q R S T, .k6 E F G I J M, .k6 E F G I J Q, .k6 E F G I K M, .k6 E F G I K Q, .k6 E F G J K M, .k6 E F G J K Q
]
private def sp34 : List (OrigSpec) := [
  .k6 E F G J O Q, .k6 E F G M O Q, .k6 E F I K M Q, .k6 E F I L M R, .k6 E F I M O Q, .k6 E F I M Q S, .k6 E F J K M O, .k6 E F J K M Q,
  .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T, .k6 E F J K O Q, .k6 E F J K O R, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K Q T,
  .k6 E F J K R S, .k6 E F J K R T, .k6 E F J K S T, .k6 E F J M O Q, .k6 E F J M O R, .k6 E F J M Q R, .k6 E F J M Q S, .k6 E F J M Q T,
  .k6 E F J M R S, .k6 E F J M R T, .k6 E F J M S T, .k6 E F J O Q S, .k6 E F J O R S, .k6 E F J Q R S, .k6 E F J Q R T, .k6 E F J Q S T
]
private def sp35 : List (OrigSpec) := [
  .k6 E F J R S T, .k6 E F K M O Q, .k6 E F K M O T, .k6 E F K O R S, .k6 E F K Q R S, .k6 E F K Q S T, .k6 E F K R S T, .k6 E F M O R S,
  .k6 E F M Q R S, .k6 E F M Q S T, .k6 E F M R S T, .k6 E F Q R S T, .k6 E G I J O Q, .k6 E G I K M T, .k6 E G I M O Q, .k6 E G J K M Q,
  .k6 E G J K M S, .k6 E G J K M T, .k6 E G J K O Q, .k6 E G J K Q R, .k6 E G J K Q S, .k6 E G J K Q T, .k6 E G J M O Q, .k6 E I M Q R S,
  .k6 E J K M O Q, .k6 E J K M R S, .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J M O Q S, .k6 E J M Q R S, .k6 E J M Q S T
]
private def sp36 : List (OrigSpec) := [
  .k6 E J M R S T, .k6 E J Q R S T, .k6 E K M O Q S, .k6 E K M O R S, .k6 E K M Q R S, .k6 E K M Q R T, .k6 E K M Q S T, .k6 E K M R S T,
  .k6 E K Q R S T, .k6 E L M O R S, .k6 E M Q R S T, .k6 F G I J M Q, .k6 F G I J O Q, .k6 F G I K M Q, .k6 F G I K M T, .k6 F G I K O Q,
  .k6 F G I M O Q, .k6 F G J K M Q, .k6 F G J K M T, .k6 F G J K O Q, .k6 F G J K Q R, .k6 F G J K Q T, .k6 F G J M O Q, .k6 F G M O Q S,
  .k6 F I L O R S, .k6 F I L Q R S, .k6 F I L R S T, .k6 F J K M Q R, .k6 F J K Q R T, .k6 F J L Q R S, .k6 F J M O Q S, .k6 F J M O R S
]
private def sp37 : List (OrigSpec) := [
  .k6 F J O Q S T, .k6 F J Q R S T, .k6 F K M O R S, .k6 F K M R S T, .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O Q S T, .k6 F M Q R S T,
  .k6 J K M Q S T, .k6 J K Q R S T, .k6 J M Q R S T, .k6 K L O R S T, .k6 K L Q R S T, .k6 K M O Q S T, .k6 K M O R S T, .k6 K M Q R S T,
  .j44 A G E F B D, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I E F B D, .j44 A I E F D G, .j44 A J B D G I, .j44 A J B E D G,
  .j44 A J B E E F, .j44 A J B E G I, .j44 A J B F D G, .j44 A J B F G I, .j44 A J D E B I, .j44 A J D E G I, .j44 A J D F B G, .j44 A J D F G I
]
private def sp38 : List (OrigSpec) := [
  .j44 A J E F D G, .j44 A J E F G I, .j35 A J B D E I, .j35 A J B D G I, .j35 A J B F G I, .j35 A J E B D G, .j35 A J E B D I, .j35 A J E B G I,
  .j35 A J E D G I, .j35 A J E F G I, .j35 A J F B D G, .j35 A J F B E I, .j35 A J F E G I, .j44 A K B E G I, .j35 A K B B D I, .j35 A K B D E J,
  .j35 A K B D F J, .j35 A K B E F J, .j35 A K E B D F, .j35 A K E B D I, .j35 A K E B D J, .j35 A K E B F J, .j35 A K E D F J, .j35 A K E E F J,
  .j35 A K F B E J, .j44 A M B D I J, .j44 A M B E D G, .j44 A M B F D G, .j44 A M B K E F, .j44 A M D F B G, .j44 A M E F D G, .j44 A M E J D G
]
private def sp39 : List (OrigSpec) := [
  .j44 A M E J D L, .j35 A M B E F K, .j35 A M E B D F, .j35 A M E B F K, .j35 A M E B J K, .j35 A M E D F K, .j35 A M E D G J, .j35 A M E E J K,
  .j35 A M E E J L, .j35 A M E G I J, .j35 A M F B E K, .j35 A M K B D E, .j35 A M K B D F, .j35 A M K B D G, .j35 A M K B D I, .j35 A M K B E F,
  .j35 A M K B E J, .j35 A M K B F J, .j35 A M K B J L, .j35 A M K D F J, .j35 A M K E F J, .j35 A M K E J L, .j35 A Q B E F K, .j35 A Q B E F M,
  .j35 A Q E B D F, .j35 A Q E B F K, .j35 A Q E D F K, .j35 A Q E E F K, .j35 A Q F B E K, .j35 A Q K B D E, .j35 A Q K B E F, .j35 A Q K B E J
]
private def sp40 : List (OrigSpec) := [
  .j35 A Q K B E M, .j35 A Q K B G J, .j35 A Q K D F J, .j35 A Q K E F J, .j35 A Q K E F M, .j35 A Q K E J M, .j35 A Q M B E F, .j44 B I E F D G,
  .j35 B I E D F G, .j44 B J D F G I, .j44 B J E F D G, .j44 B J E F D I, .j44 B J E F E I, .j44 B J E F G I, .j35 B J E D F I, .j35 B J E D G I,
  .j35 B J E F G I, .j35 B J F D G I, .j44 B K D F F J, .j44 B K E F F J, .j35 B K D D E J, .j35 B K E D F J, .j35 B K E D G I, .j35 B K F E G I,
  .j35 B K J D E J, .j44 B M D J G I, .j44 B M D J G L, .j44 B M E F D G, .j44 B M E J D G, .j44 B M E J D I, .j44 B M E J D L, .j44 B M E J F I
]
private def sp41 : List (OrigSpec) := [
  .j44 B M E K D F, .j44 B M E K D I, .j44 B M E K D J, .j44 B M E K F I, .j44 B M F J D G, .j44 B M F J D I, .j44 B M F K D I, .j35 B M E D F K,
  .j35 B M E D G I, .j35 B M E D G L, .j35 B M E D I J, .j35 B M E D I K, .j35 B M E D J K, .j35 B M E F J K, .j35 B M E G I J, .j35 B M E G J K,
  .j35 B M F E J K, .j35 B M J D G L, .j35 B M J E I L, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D F L,
  .j35 B M K D G L, .j35 B M K D I L, .j35 B M K E F I, .j35 B M K E F J, .j35 B M K E F L, .j35 B M K E I L, .j35 B M K E J L, .j35 B M K F J L
]
private def sp42 : List (OrigSpec) := [
  .j44 B O E F I J, .j44 B O E J D I, .j44 B O E K D I, .j44 B O E M D I, .j44 B O F J D I, .j44 B O F K D I, .j44 B O G J D I, .j44 B O J L D F,
  .j44 B Q E F G J, .j44 B Q E J G I, .j35 B Q E D F K, .j35 B Q E D G J, .j35 B Q E D I J, .j35 B Q E D J K, .j35 B Q E D J M, .j35 B Q E D J O,
  .j35 B Q E E F M, .j35 B Q E F J K, .j35 B Q E F J O, .j35 B Q E F M O, .j35 B Q E J M O, .j35 B Q F E J K, .j35 B Q F E J M, .j35 B Q F E M O,
  .j35 B Q K D E G, .j35 B Q K D E I, .j35 B Q K D E J, .j35 B Q K D E M, .j35 B Q K D F I, .j35 B Q K D F J, .j35 B Q K D F L, .j35 B Q K D F M
]
private def sp43 : List (OrigSpec) := [
  .j35 B Q K D I M, .j35 B Q K D J M, .j35 B Q K E F J, .j35 B Q K E F M, .j35 B Q K E I M, .j35 B Q K E I O, .j35 B Q K E J M, .j35 B Q K E J O,
  .j35 B Q K E M O, .j35 B Q K F J K, .j35 B Q K F J M, .j35 B Q K K M O, .j35 B Q M E J K, .j35 B Q M E J O, .j35 B R E D J K, .j35 B R E D J M,
  .j35 B R E D L M, .j35 B R K D E J, .j35 B R K D F M, .j35 B R K D I M, .j35 B R K J M Q, .j35 B R Q E F K, .j35 B R Q E J K, .j35 B R Q E J M,
  .j44 D I E F F G, .j44 D J E F G I, .j35 D J E F G I, .j35 D J G F G I, .j44 D K E F F J, .j44 D K E F G J, .j44 D M E F G I, .j44 D M E F G J
]
private def sp44 : List (OrigSpec) := [
  .j44 D M E F G L, .j44 D M E F I J, .j44 D M E J F I, .j44 D M E J F L, .j44 D M E J G I, .j44 D M E J G L, .j44 D M E J I L, .j44 D M E K F I,
  .j44 D M E K F J, .j44 D M E K G I, .j44 D M E K G L, .j44 D M E K I L, .j44 D M F J G I, .j44 D M F J G L, .j44 D M F J I L, .j44 D M F K G I,
  .j44 D M F K G L, .j44 D M F K I L, .j44 D M G J I L, .j44 D M J K G I, .j44 D M J K G L, .j35 D M E F J K, .j35 D M E F J L, .j35 D M E G I J,
  .j35 D M E G I K, .j35 D M E G J K, .j35 D M J F G I, .j35 D M J F G L, .j35 D M K F G I, .j35 D M K F G L, .j35 D M K F I L, .j35 D M K F J L
]
private def sp45 : List (OrigSpec) := [
  .j44 D O E F I J, .j44 D O E J G I, .j44 D O E K G I, .j44 D O E K I M, .j44 D O E M F L, .j44 D O E M G I, .j44 D O E M G L, .j44 D O F J G I,
  .j44 D O F J G L, .j44 D O F J I L, .j44 D O F K G I, .j44 D O F K G L, .j44 D O F K I L, .j44 D O F M G I, .j44 D O F M G K, .j44 D O F M G L,
  .j44 D O I L F I, .j44 D O I L K M, .j44 D O J M F L, .j44 D O J M G I, .j44 D O J M G L, .j35 D O E G I K, .j44 D Q E F F L, .j44 D Q E F I J,
  .j44 D Q E F I L, .j44 D Q E F L M, .j44 D Q E F L O, .j44 D Q E F M O, .j44 D Q E J F I, .j44 D Q E J G I, .j44 D Q E J G O, .j44 D Q E J I L
]
private def sp46 : List (OrigSpec) := [
  .j44 D Q E J L O, .j44 D Q E K F M, .j44 D Q E K G L, .j44 D Q E K I L, .j44 D Q E K I M, .j44 D Q E K I O, .j44 D Q E M G L, .j44 D Q E M G O,
  .j44 D Q E M I L, .j44 D Q E M I O, .j44 D Q F J G I, .j44 D Q F J G L, .j44 D Q F J G O, .j44 D Q F K G L, .j44 D Q F K G O, .j44 D Q F K I L,
  .j44 D Q F K I M, .j44 D Q F K I O, .j44 D Q F L G O, .j44 D Q F M G L, .j44 D Q F M G O, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q I L G O,
  .j44 D Q I M F O, .j44 D Q J K G O, .j44 D Q J M G O, .j44 D Q L M G O, .j35 D Q E F J K, .j35 D Q E F J M, .j35 D Q E F M O, .j35 D Q E G I J
]
private def sp47 : List (OrigSpec) := [
  .j35 D Q E G I K, .j35 D Q E G J K, .j35 D Q E I L M, .j35 D Q E I L O, .j35 D Q E I M O, .j35 D Q E J M O, .j35 D Q K F G I, .j35 D Q K F I M,
  .j35 D Q K F J M, .j35 D Q K G J M, .j44 D R E K I L, .j44 D R E K I M, .j44 D R E M I L, .j44 D R E Q I L, .j44 D R E Q I M, .j44 D R F J G L,
  .j44 D R F J G O, .j44 D R F J L O, .j44 D R F K I L, .j44 D R F K I M, .j44 D R F M G O, .j44 D R F M I L, .j44 D R F Q I K, .j44 D R F Q I M,
  .j44 D R I M F O, .j44 D R J K G O, .j44 D R J M G O, .j44 D R J O G L, .j44 D R J Q F L, .j35 D R E F J K, .j35 D R E F J M, .j35 D R E G I J
]
private def sp48 : List (OrigSpec) := [
  .j35 D R E G J K, .j35 D R E J M Q, .j35 D S E F J K, .j35 D S E J M R, .j35 E J F F G I, .j35 E M F F J K, .j35 E M F G I K, .j35 E M F G J K,
  .j35 E M J F G I, .j35 E M J F G L, .j35 E M J F I L, .j35 E M J F J K, .j35 E M K F G I, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K F J K,
  .j35 E M K F J L, .j35 E M K G I J, .j44 E O I M F L, .j44 E O J M F G, .j44 E O J M F L, .j44 E O J M G I, .j35 E O F G I K, .j35 E O J F G I,
  .j35 E O K F G I, .j35 E O K F G L, .j35 E O M F G I, .j35 E O M F J K, .j35 E O M G I J, .j35 E O M G I K, .j44 E Q J M F G, .j44 E Q J M F I
]
private def sp49 : List (OrigSpec) := [
  .j44 E Q J M F O, .j44 E Q J M G O, .j44 E Q J M I O, .j35 E Q F F J K, .j35 E Q F F J O, .j35 E Q F G I K, .j35 E Q F G I M, .j35 E Q F G I O,
  .j35 E Q F G J K, .j35 E Q F G J M, .j35 E Q F G J O, .j35 E Q F G M O, .j35 E Q F J K M, .j35 E Q F J K O, .j35 E Q F J L O, .j35 E Q F J M O,
  .j35 E Q F K M O, .j35 E Q J F J K, .j35 E Q J F J O, .j35 E Q J F M O, .j35 E Q J K M O, .j35 E Q K F G I, .j35 E Q K F G L, .j35 E Q K F G O,
  .j35 E Q K F I L, .j35 E Q K F I M, .j35 E Q K F I O, .j35 E Q K F J K, .j35 E Q K F J M, .j35 E Q K F J O, .j35 E Q K F M O, .j35 E Q K G I M
]
private def sp50 : List (OrigSpec) := [
  .j35 E Q K G I O, .j35 E Q K G J K, .j35 E Q K G J M, .j35 E Q K I L O, .j35 E Q K J M O, .j35 E Q K K M O, .j35 E Q M F I O, .j35 E Q M F J K,
  .j35 E Q M F J L, .j35 E Q M F J M, .j35 E Q M F J O, .j35 E Q M F K O, .j35 E Q M I L M, .j35 E Q M K M O, .j44 E R I Q G L, .j44 E R J M F G,
  .j44 E R J M F I, .j44 E R J M F L, .j44 E R J M G L, .j44 E R J O F I, .j44 E R J Q F G, .j44 E R J Q F I, .j44 E R J Q F J, .j44 E R J Q F L,
  .j44 E R J Q F M, .j44 E R J Q G I, .j44 E R J Q G L, .j44 E R J Q I M, .j44 E R J Q M O, .j35 E R F J K Q, .j35 E R J F L Q, .j35 E R J F M Q
]
private def sp51 : List (OrigSpec) := [
  .j35 E R K F G I, .j35 E R K F I L, .j35 E R K F J M, .j35 E R K F J Q, .j35 E R K I M Q, .j35 E R K J M Q, .j35 E R M F I L, .j35 E R M F J K,
  .j35 E R M F J Q, .j35 E R M I L Q, .j35 E R Q F G I, .j35 E R Q F I M, .j35 E R Q F J K, .j35 E R Q F J L, .j35 E R Q F J M, .j35 E R Q F J O,
  .j35 E R Q G I M, .j35 E R Q G J K, .j35 E R Q J M O, .j35 E R Q K M O, .j35 E S F J K M, .j35 E S F J K Q, .j35 E S F K O R, .j35 E S K F J K,
  .j35 E S K F J Q, .j35 E S K F J R, .j35 E S K F M R, .j35 E S K J M Q, .j35 E S K J M R, .j35 E S K J O R, .j35 E S K J Q R, .j35 E S K M O R
]
private def sp52 : List (OrigSpec) := [
  .j35 E S K M Q R, .j35 E S M F J K, .j35 E S M F J R, .j35 E S M J O R, .j35 E S M J Q R, .j35 E S M K Q R, .j35 E S Q F J K, .j35 E S Q F J R,
  .j35 E S Q F K O, .j35 E S Q J M O, .j35 E S Q J M R, .j35 E S Q K M R, .j35 E S Q K O R, .j35 E S Q K Q R, .j35 E S Q M O R, .j35 E S R F J K,
  .j35 E S R F J Q, .j35 E S R J M Q, .j35 E S R K M O, .j44 E T R S K M, .j35 E T K F J K, .j35 E T K F K S, .j35 E T K F M Q, .j35 E T K J M Q,
  .j35 E T K M Q S, .j35 E T K M R S, .j35 E T K Q R S, .j35 E T M K Q R, .j35 E T M K Q S, .j35 E T M K R S, .j35 E T O M Q S, .j35 E T Q K R S
]
private def sp53 : List (OrigSpec) := [
  .j35 E T R K M O, .j35 E T S K Q R, .j35 F M K G I J, .j44 F O I M G L, .j44 F O J M G I, .j44 F O J M G L, .j44 F O J M I L, .j35 F O K G I J,
  .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G J K, .j44 F Q I M G O, .j44 F Q J L G O, .j44 F Q J M G I, .j44 F Q J M G O, .j44 F Q J M I O,
  .j44 F Q K M J K, .j44 F Q L M G O, .j35 F Q K G I J, .j35 F Q K G I M, .j35 F Q K G I O, .j35 F Q K G J M, .j35 F Q K G J O, .j35 F Q K G L O,
  .j35 F Q K G M O, .j35 F Q K I K M, .j35 F Q K I L M, .j35 F Q K I L O, .j35 F Q K I M O, .j35 F Q K J M O, .j35 F Q M G I J, .j35 F Q M G I K
]
private def sp54 : List (OrigSpec) := [
  .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G J O, .j35 F Q M G L O, .j35 F Q M I L O, .j35 F Q M J K O, .j44 F R I L G O, .j44 F R I M G O,
  .j44 F R I O G I, .j44 F R I Q G O, .j44 F R I Q L O, .j44 F R J M G O, .j44 F R J M I O, .j44 F R J M L O, .j44 F R J O I L, .j44 F R J Q G I,
  .j44 F R J Q G L, .j44 F R J Q G O, .j44 F R J Q I O, .j44 F R J Q L O, .j44 F R K M J Q, .j44 F R K O J L, .j44 F R K Q G O, .j44 F R K Q I L,
  .j44 F R K Q J M, .j44 F R K Q J O, .j44 F R M O G L, .j44 F R M O I L, .j44 F R M Q G I, .j44 F R M Q G L, .j44 F R M Q G O, .j44 F R M Q I L
]
private def sp55 : List (OrigSpec) := [
  .j44 F R M Q J K, .j44 F R M Q J L, .j44 F R M Q J M, .j44 F R M Q J O, .j35 F R K G I M, .j35 F R K G L O, .j35 F R K J M O, .j35 F R M I L O,
  .j35 F R M I L Q, .j35 F R Q G I K, .j35 F R Q G I M, .j35 F R Q G J K, .j35 F R Q G J M, .j35 F R Q G L M, .j35 F R Q I L O, .j35 F R Q J K M,
  .j35 F R Q J L M, .j35 F R Q J M O, .j35 F R Q K M O, .j44 F S I Q O R, .j44 F S M Q G I, .j44 F S M Q G M, .j44 F S M Q I R, .j44 F S M Q J K,
  .j44 F S M R I O, .j44 F S M R L O, .j44 F S Q R G L, .j44 F S Q R I L, .j44 F S Q R J L, .j44 F S Q R J Q, .j35 F S K G O R, .j35 F S K G Q R
]
private def sp56 : List (OrigSpec) := [
  .j35 F S K J O R, .j35 F S K M O R, .j35 F S M J O R, .j35 F S M K O R, .j35 F S Q J M R, .j35 F S Q K M R, .j35 F S Q K O R, .j35 F S Q M O R,
  .j35 F S R I L O, .j35 F S R J M O, .j35 F S R K M O, .j44 F T M Q I L, .j44 F T Q R I L, .j44 F T Q R J K, .j35 F T K Q R S, .j35 F T M J K M,
  .j35 F T M Q R S, .j35 F T Q M R S, .j35 F T Q O R S, .j35 F T S K O R, .j35 F T S M Q R, .j44 G Q I M L O, .j44 G Q J K L O, .j44 G Q J K M O,
  .j44 G R I M L O, .j44 G R I Q L O, .j44 G R J Q I K, .j44 G R J Q L O, .j44 G S J K O Q, .j44 G T L M R S, .j44 I Q J K L M, .j44 I Q J K L O
]
private def sp57 : List (OrigSpec) := [
  .j44 I Q J K M O, .j44 I Q J M L M, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K K M, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q,
  .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J M L Q, .j44 I R J Q L M, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L O,
  .j44 I S J K L M, .j44 I S J K L O, .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M Q, .j44 I S J K M R, .j44 I S J K O Q, .j44 I S J K O R,
  .j44 I S J K Q R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J M Q R, .j44 I S J Q M R, .j44 I S J R L Q, .j44 I S K M O R, .j44 I S K Q M R
]
private def sp58 : List (OrigSpec) := [
  .j44 I T J K L M, .j44 I T J K L S, .j44 I T J K M Q, .j44 I T J K Q S, .j44 I T J K R S, .j44 J S Q R L O, .j44 J S Q R M O, .j35 J S K L O R,
  .j35 J S K L Q R, .j35 J S K M O Q, .j35 J S K M O R, .j35 J S K M Q R, .j35 J T K L Q S, .j35 J T K L R S, .j35 J T K M O Q, .j35 J T K M Q R,
  .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K O R S, .j35 J T K Q R S, .j44 K R M Q L O, .j44 K S M Q L O, .j44 K S M Q O R, .j44 K S M R L O,
  .j44 K S O Q L R, .j44 K S O Q Q R, .j44 K S Q R L O, .j44 K S Q R M O, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j35 K S Q M O R
]
private def sp59 : List (OrigSpec) := [
  .j44 K T M Q Q R, .j44 K T M Q R S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S Q R, .j44 K T Q R L O, .j44 K T Q R O S, .j44 K T Q R R S,
  .j44 K T Q S L O, .j44 K T Q S O R, .j44 K T R S L O, .j44 K T R S Q R, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q S,
  .j35 K T M O R S, .j35 K T M Q R S, .j35 K T Q L R S, .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T R M Q S, .j35 K T R Q R S, .j35 K T S L Q R,
  .j35 K T S M Q R, .j35 K T S M R S, .j35 K T S Q R S, .j44 L S M Q O R, .j44 L T M Q O R, .j44 L T M Q R S, .j44 L T O Q R S, .j44 L T Q R O S
]
private def sp60 : List (OrigSpec) := [
  .j44 L T Q S O R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))) (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56))) (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k D L T,k A A F,k E B D,k F O D,k F O L,k I O F,k D R O,k D T D,k F M Q,k A S D,k D A T,k D L I,k F G I,k J J O]), ([P D F J,P E M T,N D F G,P J K M],[k A A J,k A A K,k E R G,k G M B,k B M A,k E D S]),
  ([P Q R S,P M Q R,P E F J,P R S T,N K M T],[k A A A,k A A K,k F L I,k J J R,k I G E,k D S E]), ([N K Q R,N Q R S,P Q S T,N J M Q,N F M Q,P E F J,P M Q S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D T R,k E A I,k B D O,k D L T,k D R K,k E B M,k I Q O,k I G E,k B D M,k J I I,k E M O,k B Q O,k D M R,k F T G,k J D S]),
  ([P E M Q,P D G L,N F K Q,N Q R S,P I L Q,N J M R,N F J O,P A G I,N D F G,P J K M,P M Q S,P Q S T],[k A A A,k A A B,k A A K,k E M O,k F E E,k D L T,k A S B,k G M B,k F T G,k A S A,k B O S,k J E I,k F T B,k D R A,k G R L]), ([N D F J,P D G L,P M R S,P E F J,P J Q R,P A D E,N E M Q,N Q R S,P I L Q,N F M R,N I L O],[k A A A,k A A B,k D I J,k A J Q,k D E F,k I T F,k D R A,k G R D,k G R J,k E J G,k I J F]),
  ([P D G L,N Q R S,P I L Q,P Q S T,P J K M,P E F J,N F M R,N F J O,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B L E,k D I J,k D L T,k D R K,k A M F,k A S B,k F G F,k I B O,k E B M,k B A L,k A M E,k F I B,k I Q M,k E O S,k J L B,k D T F,k A I R,k G K I,k F G L,k D S F,k J D O,k F J B,k J I S,k B Q Q,k D D B,k D M R,k F I G,k F Q L,k J I E,k J L D,k J L E,k E R G,k G M B,k J K T,k B M A,k E J G,k I M K,k E D I,k I J G,k G Q S,k D R A]), ([N Q R S,P M Q S,P J K M,N L Q S,P E F J,N F J O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B L E,k D L T,k D R K,k A M F,k A S B,k E T B,k F G F,k I B B,k E A D,k E B M,k D O A,k A M E,k F I B,k F J G,k E O S,k I Q Q,k J L B,k G K I,k F G L,k D S F,k J D O,k B B I,k D F T,k D M R,k D E A,k J I E,k F J I,k J L F,k B Q A,k B R T,k D I E,k F R F,k G B O,k A D J,k E G G,k E M I,k B M R,k I F D]),
  ([P M Q S,N F J O,P E F J,P R S T,N K M T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D R T,k D K O,k D L T,k D R L,k A S B,k I B B,k A R B,k J J L,k F I D,k F J G,k J L G,k J J R,k J L A,k D S E,k D Q F,k D S S,k I G E,k I Q R,k E M O,k E Q Q,k D G L,k G M E,k F T D,k B O T]), ([P A B D,P E M T,N A E F,P I J M],[k A A A,k A A B,k A A G,k A A J,k A A O,k D L T,k E D S,k F F I,k G M E,k F O Q,k B R O]),
  ([P B E M,P A B E,P Q R S,P E F J,N K M Q,P R S T,P E M Q],[k A A A,k A A K,k A G E,k E G T,k E I B,k J I R,k I J K,k D S I]), ([P I J M,N D I L,N A E F,P E M Q,P Q R S,P E F J,N K M Q,P R S T,N B E F],[k A A A,k A A B,k A A G,k A A J,k A A O,k D I J,k D L T,k F F I,k B M R,k J L K,k G E I,k B M L,k E D O,k F O Q,k G M E,k B R O]),
  ([P A B D,N E F G,P I K M,N D E M,N F Q R,P B D F,N A E Q,N A E J,N A E F,N K R S],[k A A A,k A A B,k A A O,k G A F,k F O Q,k B D O,k D I J,k B R O,k B D M,k F R D,k G M F,k B S D,k D M L,k I A D]), ([N A B D,N K R S,N J Q R,N B E M,P I K M,N B E Q,P D G J,N B E J,N D I L,N D G L],[k A A A,k A A B,k B M L,k B M J,k B D O,k D L T,k G E J,k G G J,k B D M,k G B O,k D I T,k D F Q,k J D I]),
  ([N D F J,N F Q R,P I K M,N A E F,N J Q R,P E M Q,P E J Q,P Q R S,P R S T,P E F J,N K M Q,P F J M,N M Q R,N B E F,N F J O,P G L O,P I L O],[k A A A,k A A B,k A A G,k A A K,k B O S,k B R F,k G O F,k G O G,k B D O,k D I J,k D K O,k A B M,k J L L,k B D M,k A R B,k D S S,k F I E,k J I R,k D S I,k I J K,k I T J,k E J I,k E M R,k F D B,k D G L,k A J A,k A D L,k A G A,k A G E,k J L O,k F R D,k G A F,k J L M,k B S D,k F F K,k I A D,k D M L]), ([P D F J,P E M Q,N D F G,P J K M],[k A A J,k A A K,k E R G,k G M B,k B M A,k E D O])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N M Q R,P I K M,N A E F,N D F J,P E M Q,P E J Q,P R S T,P E F J,N K M Q,P F J M,N B E F,N F J O,P I L O,N O R S,P E F Q,P F J Q],[k A A A,k A A B,k E A Q,k D R K,k F I L,k F J J,k J I A,k J L Q,k D Q S]), ([N F J O,N O R S,P R S T,P E F J,N K M T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k J L I,k D R T,k D I J,k D L T,k D R K,k A M F,k A S B,k E K F,k E T B,k F G E,k F G G,k A M E,k D T M,k J I B,k B J B,k E O S,k D M R,k D S F,k G K I,k A O S,k A S I,k I D T,k I G E,k J L R,k G O G,k J L S,k E Q O,k F I B,k D S T,k F F I,k G M E,k B M R,k B R O,k E G R,k F O Q,k G E I,k B M L]),
  ([P I L O,N B E M,N A B D,N F K O,N D F K,P L O Q,N J M Q],[k A A A,k A A B,k G O K,k J D S,k D I J,k B M L,k G E I]), ([P M Q R,P A B E,P E F J,N F K O,P E M Q,N A B D,P R S T,N K M T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E G R,k F L I,k D R T,k D L T,k D R K,k E Q O,k E F J,k D R F,k E B M,k A S B,k G E L,k G M B,k A S A,k F I B,k A F G,k B M D,k G E E,k J M A,k B Q Q,k D F T,k D M R,k F Q D,k G B O,k J I I,k G E K,k B M K,k F G L,k G S G]),
  ([P A B E,P I K M,P E F J,P R S T,N A B D,N F K O,P Q S T,N K M T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k D R T,k B D O,k D L T,k D R K,k D R M,k A M F,k E F J,k D L I,k A S B,k E K F,k F G E,k F G F,k B D M,k I O E,k J J M,k A M E,k F G J,k D T D,k D O B,k E G G,k E J D,k D S B,k G K I,k J J Q,k B M A,k D T E,k J L T,k I E A,k I G I,k I J O,k J M B,k B I T,k E A Q,k J I A,k I S G,k E I B,k F J J,k J L K,k B F F,k D Q S,k G G I,k G O J,k G O K,k B M J,k B M L,k J L L,k G B O,k G E J,k D S S,k D F Q,k F I E,k I T G,k J I R,k D I T]), ([P I K M,N A B D,P R S T,P Q S T,P E F J,N F K O,N K M T],[k A A A,k A A B,k A A G,k A A K,k A A M,k J M D,k D R T,k B D O,k D K O,k D L T,k D L I,k A S B,k E K F,k E T B,k F G D,k F G E,k I B J,k B D M,k A R B,k I O E,k F G J,k A B B,k B M R,k A T I,k D T D,k D S B,k F F I,k F F K,k B O G,k F F Q,k J J Q,k B Q O,k A G K,k D Q I,k J L T,k F Q G,k F Q J,k I G I,k I J O,k A F S,k G G S,k F B T,k F D B,k D S T,k E A Q,k F B F]),
  ([N A B D,N F K O,P E F J,P Q S T,P R S T,N K M T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J M E,k D R T,k D L T,k B D Q,k A S B,k F G E,k I B J,k I O E,k D T L,k D T M,k D T D,k F I B,k J L A,k J L I,k E B M,k I G I,k J D S,k F B T,k J M B,k B Q Q,k A F T,k F Q G]), ([N I J M,P L O Q,P A B D,N D F J,P E J M,P E M Q,P Q S T,P E F M,P I L Q,N J M Q],[k A A O,k D I R,k D M I,k D S T,k J D S,k E M O,k F J G,k B T R,k A D K,k G B G,k F R D,k F S S,k B S E,k G S B]),
  ([P I J M,P A B D,N A E F,N D E M],[k A A A,k A A B,k A A G,k A A O,k D L T,k F F I,k G M E,k F O Q,k B R O]), ([N J M Q,P A B D,P R S T,N K M T,P E F J,P E M Q,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A Q D,k D R T,k D R L,k E D O,k A Q F,k E K F,k I B B,k J J L,k G M B,k J M I,k D O A,k D S S,k J M G,k F L I,k E B M]),
  ([N F K O,P E F J,P R S T,P Q S T,N K M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J M F,k D R T,k B D O,k D I J,k D K O,k D L T,k D L I,k A S B,k F G E,k I B J,k B D M,k A R B,k I O E,k F G J,k E D G,k D T D,k D S B,k G K I,k J J Q,k D T E,k J L T,k I E A,k I E S,k I G I,k I J O,k E D O,k J L R,k J M J,k F I B,k F I E,k D T L,k E A Q,k J I R,k E M R,k F J J,k D S I,k A D L,k I T J,k F R D,k D G L,k B S D,k F R B,k B R O,k G M F,k B T Q,k D M L,k G B G,k I A D,k G A F]), ([P Q R S,P A B D,P R S T,P E F J,N K M T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k J J R,k J L A,k D R T,k B D O,k D I J,k D K O,k D L T,k D S E,k A S B,k F G E,k B D M,k A R B,k I D T,k I E R,k I G E,k D T L,k F J J,k E D O,k J M J,k G M B,k F I E,k J I R,k D S I,k I J K,k I T J,k E M R,k D G L,k A D L,k F R B,k F R D,k B R O,k B S D,k G M F,k B T Q,k D M L,k G B G,k I A D,k G A F]),
  ([P A B D,P E F J,N K M T,P R S T,P Q S T],[k A A A,k A A K,k A A M,k J M K,k J M L,k D R T,k A S D,k E A L,k A S B,k F G E,k I G I,k E A Q,k J M J,k F I B]), ([P M Q R,P E F J,P Q S T,P R S T,N K M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J L A,k J M K,k J M M,k D R T,k D I J,k D L T,k D R K,k A M F,k D L R,k E A T,k E B M,k A S B,k E T B,k A T R,k F G J,k I G J,k F I B,k F J B,k D S D,k D S F,k I L F,k F G L,k E R B,k J I I,k D M R,k G S T,k J D S,k B M L,k F F I,k G E I,k B M R,k E G R]),
  ([P I J M,P Q R S,P E F J,N K M Q,P R S T,P E M Q,N B E F,N A B D,N A E F],[k A A A,k A A B,k A A G,k A A O,k J L L,k B Q T,k D L T,k A K Q,k F S G,k F F I,k A K R,k B M R,k G M E,k J L K,k A E E]), ([P D G I,P J M Q,N B E Q,N A B D,P G L O,N J M O,P I K M,N D E M,N B E J],[k A A A,k A A B,k G M F,k B D O,k D L T,k B D M,k G B O,k B Q O,k B M J,k F Q D,k G Q A,k G G M])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P E F J,N K M T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J M M,k J M O,k D R T,k D K O,k D R K,k A A F,k A M F,k A S B,k E K F,k E T B,k F G E,k F G F,k A R B,k E B D,k A M E,k D T L,k E A Q,k J I A,k B I T,k F G T,k D S E,k A O S,k I D T,k I G E,k F K R,k F J J,k J M Q,k D S O,k D S S,k F I E,k J I R,k J K R,k D S I,k D Q S,k I J K,k I T J,k E Q T,k F D B,k D G L,k A J A,k A G A,k A G E,k J M R,k A K R,k A K Q,k J L O]), ([P I K M,P F M Q,P R S T,P Q R S,N E F J,P B E F],[k A A A,k A A B,k A A G,k A A L,k A A O,k B D O,k D L T,k A I F,k B B D,k B D M,k E S R,k G K G,k D D G,k A G T,k B O T,k D F Q,k D B O,k D B Q,k F L L,k I B D,k E F Q,k F A E,k G G Q,k J I R,k F D B,k D S I,k I J R,k D G L,k F Q E,k F Q Q,k G K D,k G A E,k E J B]),
  ([P J M Q,P Q R S,P B E F,P J K M,P R S T,N E F J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F O I,k B D O,k D L T,k A I F,k D B A,k B B D,k E S R,k G K G,k D D G,k A T B,k A G T,k B O T,k J M T,k D B Q,k D T L,k F A L,k F J O,k I E K,k D G L,k F A G,k F Q E,k I T O,k E F Q,k E G D,k D T O,k D B K,k J B R]), ([P Q R S,N I J M,P B E F,P R S T,N E F J,N K M T],[k A A A,k A A B,k A A G,k A A L,k A A O,k J J R,k D R T,k D K O,k D L T,k A I F,k D S E,k J O A,k A R B,k G K G,k D D G,k D S S,k B O T,k E O O,k F E D,k F O E,k G J K,k D B J,k I Q R,k D G L,k F Q E,k E F S,k G B D,k J B Q,k D B M]),
  ([P M Q R,P L O Q,P E G I,P I L O,P G I K,P B E F,P F M Q,P J K M],[k A A K,k F A B,k F M J,k I B D,k J D T]), ([N Q R S,P B E F,P A D G,P J K M,P E J K,P E G I,P I L O,P G I K,P F I L,P I L S],[k A A A,k A A B,k A A M,k J A J,k B B A,k E B M,k A O E,k I R A,k J O D,k E A Q,k F A L,k F J O,k I E K,k D G L,k E G A,k F Q E]),
  ([P B E F,N E F J,P R S T,N K M T],[k A A A,k A A B,k A A G,k A A L,k A A O,k D R T,k B D O,k D I J,k D K O,k D L T,k D R M,k A I F,k D A R,k B B D,k B D M,k A R B,k E S R,k G K G,k J J M,k D D G,k A R M,k A R J,k A G T,k A K R,k B O T,k D F Q,k D F T,k D G D,k D B O,k D I F,k J O E,k J J R,k J O B,k D S E,k B D Q,k G K R,k J M T,k I Q R,k I S L,k D G L,k E O O,k F E D,k G J K,k F Q E,k E F S,k G B D,k J B Q,k D B M]), ([N F M Q,N K M T,P R S T,P I L O,P F I L,P G J K],[k A A A,k A A B,k A A G,k A A M,k I R A,k D K O,k E B M,k A R B,k J J R,k I Q R,k D S E]),
  ([N K M T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A O,k J M S,k D R T,k B D O,k D I J,k D K O,k D L T,k D A R,k J O F,k B B D,k A R B,k G K G,k I B A,k A R M,k G B J,k A K R,k B R O,k D F T,k A F E,k A K Q,k G B I,k B S S,k B M L,k D G L,k F O Q,k F J O,k I B E,k J O G,k A M S,k E L D,k E L F,k E L M,k E A Q,k J I R,k B A S,k D S I,k I T J]), ([P J K Q,N F Q R,P F J M,N I J M,P K O R,P R S T,P K M R,P G J K,P A B G,P E G J],[k A A A,k A A B,k A A G,k E I M,k F K B,k D K O,k A A F,k J J T,k J K A,k A R B,k D T A,k E B E,k I T K,k I T R,k D A B]),
  ([P E F Q,P A B G,P G J Q,P F J M,P J M Q,P E G J,P Q R S,P R S T,P G J K,P A E F,P Q S T],[k A A A,k A A B,k A A G,k A A M,k F J J,k J O I,k D L T,k A A F,k F J R,k F L J,k E B D,k D R Q,k D R R,k B I O,k F J S,k D S B,k J O J,k D S E,k E O M,k F L F,k F O B,k G A R,k I F S,k I Q L,k D A B]), ([N E F J,N D G J,P R S T,N B E F,P J M Q,P G J K,P Q S T,P Q R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k A F J,k B S M,k B S O,k B D O,k D I J,k D L T,k A A F,k F M R,k B B D,k G B J,k G B L,k G B Q,k I B A,k E B D,k D G T,k A L D,k B R Q,k B O I,k A F D,k A K Q,k B S S,k B M L,k F O Q,k J O K,k G G F,k I E F,k I E G,k D S E,k D A B,k F O B,k I Q L]),
  ([P B E J,N A K Q,P Q R S,P R S T,N D E J,P A B E],[k A A B,k G A O,k D D G,k D D R,k E G K,k J G T]), ([N J K Q,N D F J,P Q R S,P R S T,P E F J,P B D G,N D I L,N B E F,N M Q R,P E G I,P J M Q,P K M Q,N D G I],[k A A A,k A A G,k A A K,k A A M,k A I E,k D S E,k A A F,k E O M,k F L F,k E B D,k A Q J,k I F K,k J D Q,k D E R,k D G F,k I G A,k I B K,k I F O,k B M R,k D J G,k J O M,k G D L,k B M L,k F O Q,k E K K,k G A T,k J G T,k D F B]),
  ([N D G J,N B E F,P G J K,P Q S T,P Q R S,P R S T,N M Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J O I,k B A T,k B D O,k D I J,k D K O,k D L T,k A A F,k F L M,k B B D,k A K L,k A R B,k G K J,k E B D,k B D Q,k D T L,k A L D,k B R Q,k A J G,k F L S,k A G R,k D S S,k B I O,k A K Q,k A I D,k D R R,k D B O,k J O L,k F L T,k D D G,k A M F,k J O O,k D S B,k E K G,k F F O,k F G O,k I D T,k B M R,k F O Q,k J J T,k J K A,k F J J,k E G I,k B M L,k D T A,k E B E,k I T J,k I T K,k D S I,k J E F,k D G Q,k F J D,k D G F,k F G T,k I T A,k D J I,k G D L,k G E B,k I J S,k G G R,k E I B]), ([N E J M,N I M O,P K R S,P R S T,P D E Q,P D J K,P J K Q,P E K Q,N B D G,N M R S,N D E J,P G L M,P D G I],[k A A A,k A A B,k A A J,k G L B,k G L A,k D A G,k B M J,k D O F,k E D J,k E E D,k E F D,k I M O,k A E R,k G T J,k B S F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J K Q,P E G J,P K M O,P G J K,N I J M,P Q R S,P K O R,P K M R,P D G J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A O I,k F K B,k I F R,k A K T,k E J S,k E S F,k G S R,k D K O,k D L T,k A A F,k A O G,k J J T,k J K A,k A K S,k B O T,k E Q T,k A R B,k D M M,k E Q A,k D T A,k E B E,k G K G,k I J R,k F E K,k F F O,k I J T,k I J M,k D S I,k J E B,k J E F,k D A J,k D Q Q,k J O R,k I J S,k D E R,k I O B,k E R I,k B Q A,k B M A,k G L I,k E D J]), ([P A B D,P E J M,P Q R S,P F M Q,N J K Q,P R S T,P J M Q,P D G J],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k D I L,k D M D,k D S E,k A A F,k E D G,k E O M,k F L F,k D M M,k E B D,k G K I,k G A L,k G B B,k J D M,k I G A,k F R B,k F R D,k B R O,k G K G,k A M G,k I F K,k I F M,k D E R,k E E J,k B R A,k B R M,k I O B,k G Q R,k D Q R,k E D M,k J D O,k I M D,k I M I,k B S E,k J K L,k G T L,k D O B]),
  ([N B D G,N D F I,P I L Q,N E K Q,N J Q R,N J K Q,N O R S,N B K Q,P B D F,N J M O,P J M Q,N D F L,N A B D],[k A A A,k A A G,k A A L,k A A M,k A A O,k B F Q,k B M G,k B M J,k D M D,k A A F,k A Q J,k A J J,k G K G,k D M M,k I F K,k D E R,k I O A,k I O B,k G I L,k D O I,k D Q R,k I R S,k J D O,k D A O,k D E F,k I B M]), ([P E J M,N B E J,N B E F,P D G J,P G J K,P R S T,N J K Q,N B K M,P Q R S,P F M Q,P K M O,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F O E,k D K R,k D M D,k D S E,k D R L,k A A F,k G E T,k D S S,k F E B,k F F G,k F L F,k F O K,k D M M,k E B D,k G K I,k A Q E,k J O T,k G T G,k D M T,k J D M,k I G A,k F K R,k B M A,k B A E,k D Q E,k G B M,k G I M,k F O M,k J Q A,k E S I,k G B I,k G B O,k J G A,k I F K,k D G K,k D E R,k I R O,k G I L]),
  ([P B D G,N J K Q,P R S T,P Q R S,N B E F,N M Q R,P J M Q,P K M Q,N B E J,N E J M,P G J K,P D G J],[k A A A,k A A G,k A A O,k A E O,k E S I,k G B I,k D M D,k D S E,k A A F,k A E B,k J G A,k J G T,k G B O,k E O M,k D M M,k A I Q,k G K I,k B O T,k D G K,k G L D,k D B O,k A D A,k I R O,k J O O,k G A S]), ([N A B D,N E J M,P G L M,N B E J,N B D G],[k A A J,k B M J,k G L B,k A E B,k A E D]),
  ([P D I M,N G I M,N D E Q,P J M R,P R S T,P Q R S,P E F J,P A B D,N E K Q,P I M Q],[k A A J,k A A K,k G R A,k E D M,k I M A,k I M I,k J G R,k G T M,k D O F]), ([N B D F,N B E J,N E J M,P G L O,N I M O,P B D I,N D F G],[k A E J,k B R A,k G D O,k I M T]),
  ([N B E J,N B E F,P R S T,P Q R S,P K M Q,P G J K,P D G J,P F M Q,P K M O,N I J M,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k F O O,k A K T,k B D O,k B T B,k D A G,k D K O,k D L T,k A A F,k G K L,k D S S,k A K S,k B B D,k G B Q,k D M M,k E B D,k A F D,k B I O,k B S S,k F F E,k D S B,k J O S,k D S E,k J D M,k J D Q,k E O M,k F E B,k F J A,k F L F,k D Q M,k A G Q,k J Q B,k B T E,k B T F,k J Q D,k I Q L,k B R O,k J Q E,k B S M,k E D F,k G A L,k G K I,k G L A,k G L B,k D O E,k B R T,k J Q F,k B S F,k A E R,k J Q G,k E F G,k E E I,k E E J,k J G T,k D E I,k D F B,k I F G,k G A T,k F Q A]), ([P A B D,P B E J,P R S T,P Q R S,N A K Q,P E J K],[k A A J,k A A S,k E D F,k J O M]),
  ([N D E J,N D F G,N B K Q,N I M O,N M Q R,N E J M,P G L M,N B E F,P Q R S,P R S T,P B E J,N A K Q],[k A A A,k A A B,k A A G,k A A K,k A F G,k J O M,k D D G,k D I J,k G J G,k B M R,k B M S,k A F R,k A I R,k D S E,k I B F,k I B G,k D D D,k F B M,k D O E,k B O O,k G J A,k I F G,k F O S,k D E I]), ([P B D G,N J K T,N L M Q,P R S T,N M Q R,N G L R,P D G I,N B E M,N B K M],[k A A A,k D Q M,k G E F,k G E G,k D O E,k D I F,k J F S,k J K L]),
  ([P B D F,N J K Q,P R S T,P J M Q,N I J O,P K M O,N B K M,N B E F,P E G I,P Q R S,P E J K,P B E J,P F M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F O I,k A F J,k A F R,k D M D,k D S E,k D R L,k A A F,k E R E,k E O M,k F B M,k F E B,k F O K,k D M M,k E B D,k J Q J,k I F K,k G I O,k G J D,k D M T,k J D M,k J D Q,k A I J,k B A E,k D Q M,k D D T,k G I M,k J Q K,k A I D,k E Q E,k G I I,k G I L,k J G A,k J G T,k I I G,k B B T,k D G K,k B B S,k D E E,k I I A,k B M R,k B S J,k G A Q,k I R Q,k J Q L,k B M J,k G K Q,k G B A,k I E T,k I I F,k D F I,k G O O,k D F L,k F O M,k J G R,k D Q S,k B G S,k I R L,k J Q A,k B Q J,k A J T,k I G R,k D J G,k D F G,k J F S,k J K L]), ([N B E F,P G J K,P F M Q,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k F O E,k J O I,k B A T,k D K O,k D L T,k A A F,k J O Q,k F L M,k A R B,k D M M,k E B D,k A K T,k F F D,k G K L,k B D Q,k D T L,k A K S,k D R O,k D R R,k A M E,k D S S,k B I O,k J Q I,k B G O,k F F E,k A E A,k A F J,k F L K,k D S B,k A E T,k A L T,k E O R,k J O S,k D B O,k D S E,k J D M,k J D Q,k E O M,k E S Q,k F E B,k J K I,k B A E,k D Q M,k J Q J,k A G Q,k G I R,k E S L,k J Q M,k J F F,k B M A,k B M E,k F E L,k G K I,k G M I,k G M J,k G T D,k G Q D,k J G T,k G I I,k D O D,k D O E,k A M R,k F O M,k I I K,k J F S,k G I J,k J K L,k G O A,k D K L,k D L O,k I I I,k J D G,k D B S]),
  ([P D E J,N D G L,P R S T,P F L R,P F G L,P Q R S,P B D F,N B K Q,P E J K],[k A A J,k A A L,k E Q E,k G I I,k A I D,k A I F,k J G T,k G I L,k I I D,k I R Q,k A S Q,k D I F,k J G L]), ([N J K Q,P B E J,P Q R S,P B E F,P E J K,P R S T,P J M Q,P F M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B F Q,k F O I,k D M D,k D S E,k B D O,k A A F,k A D T,k E S R,k F E B,k F O B,k J K D,k D M M,k D S L,k E B D,k D A J,k A G Q,k G I T,k G J D,k F B A,k J D M,k G F M,k D B K,k J E B,k D Q M,k B A F,k G K Q,k J Q Q,k D D J,k D D K,k I Q L,k D A S,k E T G,k G I S,k J G L,k J G T,k D I F,k I R Q])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P J K Q,N I J M,P Q R S,P R S T,P K O R,P K M R,P B E F,P K M O,P G J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k B A T,k B D O,k D K O,k D L T,k A A F,k E T D,k E S S,k B B D,k A R B,k D A S,k G K G,k A G T,k F M B,k B O T,k D B Q,k J J T,k J K A,k E J S,k I E F,k D T A,k E B E,k F A G,k I T K,k I T R,k D G Q]), ([P G J K,P F M Q,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k F O E,k J O I,k J Q O,k B A T,k B D O,k D K O,k D L T,k A A F,k B B G,k E S S,k F L M,k B B D,k A R B,k E B D,k A G T,k B D Q,k D T L,k F L S,k D B Q,k D B R,k D S S,k B I O,k D R O,k D R R,k A O G,k F J S,k D S B,k J Q S,k D S E,k J Q R,k E O M,k F L F,k F O B,k A F I,k I F S,k D B E,k D A S,k G K G,k I Q L,k B O T,k D G Q,k F Q E,k E F O,k G A M,k J B M,k D B M]),
  ([N E F J,N B E J,P R S T,N A K Q,P E F K,P D G J,P Q R S],[k A A A,k A A B,k A A L,k A A O,k D L T,k G K G,k B O T,k B R O,k F Q E,k G B I,k E F O,k G A M,k J B M,k D B M]), ([N D G I,P J K T,N D F G,P Q R S,P R S T,N J K Q,P E F J,N D I L,N B E F,N M Q R,P E G I,P J M Q],[k A A K,k A A O,k B F Q,k B O T,k B R O,k A D A,k J O O,k E J O]),
  ([P B D F,P B D I,N A E F,N B D G,P I M Q,N E K Q,N F J M,P G L M,N I M O,P J K T,N B E J],[k A A A,k A A B,k A A K,k D K O,k E R L,k G B M,k G L L,k D E I,k B M J,k I F G,k F Q A]), ([N D I M,P J K T,N F K L,N D F G,N A E F,N B D G,N E K Q,N F J M,P G L M,N I M O,N B E J,N M Q R],[k A A A,k A A B,k A A K,k B S F,k D J G,k D A G,k J R D,k A E R,k B M A,k B R I,k E F G,k A K D]),
  ([P A B D,P D I M,P D G I,N D E J,P E K T,P Q R S,P F M Q,N J K Q,P R S T,P D G J],[k A A A,k A A J,k F O E,k D S E,k E D M,k B I T,k F L F,k B J A,k G R A,k A Q J,k D O E,k G L G]), ([P J K T,P D G I,P Q R S,P F M Q,N J K Q,P R S T,P D G J,N B E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B L S,k F O E,k B T D,k D M D,k D S E,k D R L,k A A F,k B L Q,k A Q A,k E Q E,k G B O,k G K G,k B I T,k F L F,k F O B,k D M M,k E B D,k J Q T,k A O T,k G K I,k E K K,k F G F,k A T F,k J D M,k J D Q,k B D D,k D Q M,k D Q F,k I F K,k J R E,k J R F,k B M A,k B M J,k E R L,k G L L]),
  ([N A B D,N B D G,P R S T,P I L Q,N E K Q,P K M O,N J K Q,N B K Q,N J Q R,P J M Q,N I J M,N B E J,P F L Q,P G L M],[k A A A,k A A G,k A A J,k A A L,k A A M,k B M G,k B T G,k J Q E,k D K R,k D M D,k A A F,k G I I,k G K G,k E B D,k G K I,k I F K,k I G A,k B M A,k D L E,k G B M,k G I M,k F O M,k J Q A]), ([P D G I,N B E J,P R S T,P Q R S,P F M Q,N J K Q,P D G J,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B L S,k F O E,k J R G,k D K R,k D M D,k D S E,k D R L,k A A F,k B L Q,k J G T,k G B O,k G K G,k E O M,k F E B,k F L F,k F O K,k D M M,k E B D,k J Q T,k B T G,k F G D,k D M T,k J D M,k J D Q,k G I I,k B D D,k B D S,k B A E,k D Q M,k G K I,k D Q F,k J R I,k G A L,k J O T,k B T F,k G L A,k G L B,k D O E,k B R T,k J Q F,k B S F,k J Q G,k E E I,k E E J,k D E I,k D F B,k I F G,k G A T,k F Q A]),
  ([N B E J,N J K Q,P R S T,P Q R S,P F M Q,P D G J,P K M O,P E G J],[k A A A,k A A G,k A A L,k A A O,k F O E,k J R J,k A F O,k D M D,k D S E,k A J E,k A K R,k B O T,k B R O,k B S R,k B I T,k E O M,k F O B,k A J F,k A K Q,k B J A,k A T K,k D B E,k A D A,k I M S,k J R A,k D S S,k A F I,k J O O,k J R B,k G A S,k J G A,k J G T,k D G K,k I R O]), ([P B D F,N I J O,P R S T,P K M O,N J K Q,P B E J,P Q R S,P F M Q],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k F O E,k D M D,k D S E,k A A F,k E R E,k F E B,k F O B,k E B D,k A G R,k A T K,k D B E,k G J J,k D B O,k I M S,k A M E,k D S S,k J Q M,k J Q R]),
  ([N J K Q,N G J K,P R S T,P Q R S,P F M Q,N O Q S],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k D G M,k D K B,k D O T,k F O E,k D M D,k A A F,k E O M,k F E B,k F O B,k J I G,k D M M,k E B D,k A T K,k A T M,k D B E,k A T S,k J D M,k J D Q,k I M S,k B F R,k A M E,k I O E,k B A E,k D Q M,k D S S,k D O Q,k J R K,k A E A,k J Q J,k J R L,k G I R,k B M A,k B M E,k G K F,k G K I,k G M I,k G M J,k G Q D,k A L R,k E Q E,k G I I,k D O D,k D O E,k A M R,k E O Q,k J G T,k J F S,k G I J,k I I K,k J K L,k G O A,k D K L,k B A G,k I I I,k J D D,k D B S]), ([P B E J,N B D F,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k D L T,k A D T,k A E A,k A F G,k G B S,k G B T,k A K D,k A M E,k E F D,k E Q A,k B M A,k G K I]),
  ([P E Q R,N B D F,P B G J,P J K Q,P D F K,P Q R S,P R S T],[k A A A,k A A B,k A A K,k A A O,k E M R,k F E F,k D L T,k A S I,k G S K,k A S G,k G B G,k G A I,k B O I,k F Q M]), ([N B D F,P J K Q,P R S T,P Q R S,N G J K,P K M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J R O,k B D B,k D A A,k D A G,k D L T,k D O O,k A A F,k B T B,k G B Q,k E B D,k A O S,k E Q A,k A E F,k A O R,k G K I,k B R O,k B M A,k G K G,k E D J,k A M D,k F G I,k F G O,k B F S,k D O Q,k D O R,k J J S,k B I O,k F I R,k J J T,k D Q D,k F G J,k B R J,k D O S,k A K D,k J R Q,k J K A,k E F D,k I J K,k I J L,k E B E,k A E R,k D Q A,k B R E,k I J T,k J E F,k G S K,k G L G,k B S F,k E E D,k D O F,k I M O,k G T J])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N E Q R,P I M R,N D F K,N I M O,P R S T,N A E F,P A B D,P F I M,P E F J],[k A A A,k A A K,k I J J,k A M F,k I J K,k F Q A,k D S I,k B S F,k F J D,k G T T]), ([P D G I,N I M O,P A B D,P Q R S,P R S T,N G J K,P J K Q,P K M T],[k A A A,k A A B,k A A K,k A A L,k A A M,k J R R,k D I J,k D K O,k D L T,k A S I,k E A B,k E E I,k G K G,k A S G,k D E I,k A M F,k A M M,k E K G,k F G I,k F G O,k I E R,k E E L,k F J J,k D O Q,k D O R,k F I R,k J J T,k G L O,k D O F,k J R S,k E M R,k A D L,k G A F,k F R D,k I A E,k B S F]),
  ([N I M O,P A B D,P J K Q,P K M T,P Q R S,P R S T,N G J K],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J R R,k J R T,k D A A,k D G L,k A A S,k A S I,k E A B,k E E J,k B R O,k D G F,k A S G,k A I D,k A E M,k F R B,k F R I,k D D G,k E F D,k A D Q,k E M S,k A D J,k D J K,k E M E,k E O B,k I B K,k D B B,k F O Q,k E F L,k E K G,k G B I]), ([N E F J,P A B D,P D G J,P J M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D L T,k A A F,k D A S,k G K G,k E B D,k B R O,k E O A,k F R I]),
  ([P A B D,N G J K,P R S T,P Q R S,P J K Q,P K M T,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J S A,k D G L,k D K A,k D L T,k A A F,k A S I,k E D E,k E B D,k F M R,k D B O,k F L Q,k B B E,k D Q F,k B G O,k F J K,k B E L,k J S B,k E K G,k F G I,k F G O,k B F S,k B I O,k F G J,k D O S,k J K A,k E B E,k J E F,k J E L,k I J K,k F F J,k E E A,k F O Q,k G S O,k B R O]), ([P I M O,P B D I,P R S T,P Q R S,P E F J,N J Q R,P M O R],[k A A A,k A A B,k A A K,k J E L,k J E F,k D I J,k I J K,k G G K,k F D B]),
  ([P E Q R,P A D G,P D G J,P J K Q,P B F K,P Q R S,P R S T],[k A A K,k E M R,k F D B,k A S I,k G G R,k A S G,k F Q I,k G A G]), ([N D G I,P M O R,P J K Q,N D F J,P E F J,P J M R,P D G J,P Q R S,P R S T,N F K M,N M R S,N A B D],[k A A B,k A A G,k A A K,k A A O,k A I E,k A S I,k E T D,k I D T,k A K R,k B O T,k D D G,k F I L,k F J J,k A K Q,k B M L,k J S E,k D G F,k I T I,k B F I,k D J I,k B F G,k G E D,k D G K,k J S F,k I J I,k I J M,k B M R,k D E R,k E G I,k I J S,k G D L]),
  ([N E Q R,N B E F,P D G I,N A B D,N D F J,N M R S,P M O R,P E F J,P J M R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A I E,k I J M,k D I J,k A A F,k I J K,k D E R,k G L K,k A J Q,k D M M,k J E F,k I J S,k D O F,k J E B,k D E I,k D Q Q,k I J J,k G L B,k G B E,k B M J]), ([P E F J,N A B D,P Q R S,P R S T,P J K Q,N G J K,P K M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J R R,k D G L,k D L T,k A A F,k A M F,k A S I,k E T D,k F G I,k F G O,k I E R,k E R I,k D M M,k E B D,k A S G,k F I L,k B D D,k B F S,k D O Q,k D O R,k B I O,k F I R,k J J T,k F G J,k D Q G,k D O S,k J K A,k E B E,k J S G,k J S I,k E Q T,k F D B,k G S O,k A G A,k G G I,k J E J,k G B O,k D Q Q,k B M J,k G L Q]),
  ([P E Q R,N D G I,N J Q R,P E G I,P B E F,P R S T,P K M R,P B D I,P Q R T,P D G J,P K M O,P E J K,P K O Q,P A E F,P E K Q,P E J Q,P F K Q,P Q R S],[k A A G,k A A L,k A A M,k B L Q,k A K M,k B I M,k E M R,k F D B,k A A F,k A T L,k F O O,k A D I,k G A J,k A G B,k G G K,k E B D,k J Q T,k I E L,k D B D,k G Q J,k I E Q,k D O S,k G D R,k F O A,k D J G,k D J R,k I E D,k J E L,k D G F]), ([P F Q R,P B E K,P D G J,P E K Q,P A D G,P J K Q,P E J K,P Q R S,P R S T],[k E O F,k F D L,k G A K,k G I B,k F Q E]),
  ([N M R S,N I M R,P R S T,P A D G,P D G J,P A E F,P B E F,N D E J,P F J M,P M O R,P K M O,P J K Q,N E K M,P B D I,P Q R S,N I J M],[k A A B,k A A L,k D J I,k F O G,k D T A,k D D G,k G D R,k I S F,k A O S,k A O R,k J S L,k I T R,k I T S,k D D K,k D B B,k E F L,k G A D,k F Q E,k E J B,k G K E]), ([P M R S,P F K Q,P A E F,P K M R,P R S T],[k A A L,k F M T,k J J T,k D B B,k E K T]),
  ([P E F K,P F J M,N D E J,P B E F,P J M R,P R S T,P Q R S,P J L R,P F J L,P A D G,P D G J,P F K Q,P A E F,P K O Q],[k A A G,k E F L,k E T R,k G A D,k E K R,k A A F,k F Q E,k E J B,k I S B,k G K B,k G K E,k J K A,k D D K,k E B E,k I T D]), ([P B E J,P F K O,P K M O,P F K M,P A B F,P Q S T,P Q R S,P R S T,P E J K,P K O Q,P J K Q],[k A A A,k A A G,k F A R,k G I B,k A A F,k D S B,k E I K,k F O A,k I T S,k E B E])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P O R S,P E J K,P K O Q,P B E F,P A B E,P F K O,P R S T,P F O R],[k A A A,k F O A,k J B S,k D S B,k E G D,k I E L]), ([P F M Q,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k B L S,k F O E,k J K S,k J O I,k J Q T,k B D O,k D I J,k D K D,k D L T,k A A F,k D G L,k J R M,k B D M,k E B D,k A S I,k J R R,k J S D,k B A I,k A S G,k F M R,k E R E,k E R I,k J S J,k A G R,k A I D,k A M A,k D A R,k D A S,k G K G,k D B O,k D D G,k D D R,k D A M,k A K R,k B M G,k B O T,k D F Q,k D G B,k A O R,k A K Q,k A L A,k G B I,k F Q Q,k F J L,k F M I,k B M L,k B D Q,k D T L,k D J L,k D S S,k B I O,k E J T,k J O A,k D O Q,k D O R,k J S K,k J S O,k D Q G,k J S Q,k D B B,k D B D,k F D G,k A G I,k F Q I,k J S R,k F Q E,k E F T,k D B L,k J S S,k E B E,k I J T,k I T S,k J S M,k E G A,k I J Q,k G Q E,k D G F,k J E L]),
  ([P B E F,N F J Q,N O R S,P Q R S,P R S T,N I M O,N B K M,P F L M,P E F J,P E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k G F K,k G F I,k D L T,k E T G,k D B G,k E S R,k J G T,k D A J,k I R T,k I M T,k D Q S]), ([N E I M,N J Q R,N G J Q,N D E G,P G L R,N I Q R,N O R S,N B K Q,P E F L,N I M O],[k A A J,k D D D,k I B S,k G I G,k D L O,k I G M,k J D J,k D B S]),
  ([N D E J,P B E J,N B E F,N M Q R,N B K Q,P G L M,N I M O,P Q R S,P R S T,N E J M,N A K Q],[k A A A,k A A B,k A A G,k J Q K,k D L T,k G K I]), ([N D F G,N J Q R,N O R S,N I M O,N I Q R,N E J Q,N L R S,P D F I,N B K M,N B K Q,P F L M,N G R S,N A B D],[k A A L,k D E E,k B M A,k I I A,k G F B,k G F E,k G I K,k D A J,k D F G,k I M T,k I I E,k D Q S,k D B G,k I R I]),
  ([P B E J,N I Q R,N O R S,N B K Q,N I M O,N D E L,N L R S,N M R S,P G L M,N B K M,P F L M,N G I S,P E F I,P E G Q,P R S T,P Q R S,P E J K,N B E F,N A K Q,P J M Q],[k A A A,k A A B,k A A G,k A A J,k J Q J,k F O I,k G J D,k D L T,k A E A,k G I F,k J T D,k G I R,k E Q E,k G I I,k J G A,k J G T,k A O J,k B B S,k I I B,k D E L,k J T E,k E R E,k G M I,k G M J,k B M E,k D O F,k D K L,k A I I,k I I J,k J T B]), ([P D E J,N B E J],[k A A J,k A E B,k A E D]),
  ([N A B D,N J Q R,P R S T,N E K Q,P K M O,N J K Q,N B K Q,P J M Q,N I J M,N B E J,P G L M,N G I R,N L Q R,N B K M,P F L M,P D F J],[k A A A,k A A G,k A A K,k A A O,k J T G,k D M D,k D M T,k G K I,k B M A,k E R L,k G F E,k J G A,k D F F,k D G K,k J R I,k G B O]), ([P A B D,P I L R,P Q R S,P R S T,N F J M,P J M Q,P G L M,N E K M,N D E J,N F M Q,N M Q R,N G R S,N A K M,P D G M,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A T A,k F T L,k D I J,k D L T,k A A F,k E E J,k A S I,k B S B,k G K I,k E B D,k D S E,k B R A,k E O M,k F L F,k I S L,k G A L,k A L I,k G L B,k G L I,k G B B,k I G A,k E D M,k F R D,k I O B,k I M I,k D Q R,k G T L,k J D O,k B S E]),
  ([N M R S,P E J K,P R S T,N F M Q,N O R S,P Q R S,P K M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k B L B,k B D O,k D L T,k D R L,k A A F,k B A M,k B L D,k B T O,k D F K,k J A A,k J A E,k B B D,k F O K,k D M M,k E B E,k B A O,k I S K,k I S Q,k J F F,k J E Q,k D S I,k J E B,k J E F,k B B Q,k B K K,k B A B,k B J F,k D K K,k D L L,k D Q Q,k D O B,k D Q D,k A T Q,k B G A,k B J D,k I S O,k I S R,k I M S,k D R O,k D A M,k D A R,k D S S,k D T A,k A L R,k A T B,k I S S,k E O Q,k A S I,k A K I,k D D A,k D S E,k E O M,k F E B,k F L F,k A D S,k A G Q,k A Q J,k G F A,k J T A,k J T F,k G B Q,k J T G,k A G F,k G K I,k A J L,k J A B,k B D G,k J T J,k B M A,k J T I,k E R L,k J G T]), ([P J Q R,P B D F,P Q R S,P R S T,P K M T,N F M Q],[k A A A,k A A K,k A A L,k B I G,k F M R,k J G T,k B I F,k D B A,k E R L,k F G I,k F I Q,k D R Q,k A K K,k F O O,k A K J,k B I A,k D F J,k A L O,k A K F]),
  ([P J K M,P E J K,P K M T,P E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F A Q,k D K O,k D L T,k F G I,k J B O,k A R B,k G K G,k F L S,k B O T,k B R O,k D G L,k F Q E,k G B I,k E F S]), ([N B E J,N J Q R,P Q R S,N E K M,N F M Q,N M Q R,N A K M,N O R S,P K M O,N J K Q,N I J M,P R S T,N B K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k J T G,k D F J,k D S S,k D M D,k D S E,k D R L,k I S K,k A A F,k A T B,k G K I,k F E B,k F L F,k F O K,k D M M,k A T D,k D F B,k A J K,k J D M,k D L K,k D Q M,k J T I,k E E J,k F T L,k B R A,k B R B,k I R Q,k I R R,k B S A,k B D L,k G L B,k G L I,k B D K,k E D M,k J T J,k I M E,k D O B,k J K L]),
  ([N D E J,N E J M,P R S T,P E F J,P M R S,P B E J,P G L M,N B K Q,N M Q R,N I M O,P Q R S,N A K Q],[k A A K,k D D M,k J T D,k J G R,k E T G]), ([P B D F,N J K T,N L M Q,P R S T,N M Q R,N O R S,N I M O,N I Q R,N J Q R,N E J Q,P D F I,N B K M,N B K Q,N G R S,N A B D],[k A A A,k A A G,k D L K,k G F B,k D M G,k D L B,k E R E,k J F S,k J T E,k J K L])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N J Q R,P E J K,N O R S,P Q S T,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J O I,k J S T,k D L T,k A A F,k D B J,k J T K,k I Q M,k D M M,k E B D,k E B E,k J T M,k B E T,k B A J,k J E L,k B D S,k D R O,k D R Q,k D R R,k B E S,k I O F,k F O O,k E O L,k F E A,k F L E,k J K G,k D T E,k D S S,k I S K,k I S T,k A T B,k D A T,k A S I,k A T D,k F G S,k D S E,k J D M,k J T O,k J F B,k E O M,k F E B,k D Q M,k A E A,k J Q J,k G J D,k G I R,k J T Q,k E Q E,k G I I,k J G A,k J G R,k B B T,k D G K,k D J T,k B G R,k B B S,k E O Q,k G O T,k D O I,k I R K,k D A O,k I G Q,k D E L,k J T R,k B M A,k B M E,k G M I,k G M J,k G O S,k D O E,k D L O,k J F S,k J D F,k J K L,k D B S,k D K L,k I G S]), ([P E J K,N O R S,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J O I,k J S T,k J T S,k D L T,k A A F,k D B J,k F K R,k F M R,k J G T,k J T L,k D M M,k E B D,k J T M,k A O S,k D B A,k E Q E,k B R G,k D R O,k D R Q,k J D M,k I M A,k G K I,k E J O,k I F A,k F O O,k B M A,k B R A,k A D A,k D Q M,k E D M,k I S L,k G L I,k B Q B]),
  ([N E J K],[k A A B,k A A K,k A A L,k D D G,k A M E,k A I F,k A M F]), ([P R S T,P Q R S,P M O R,P K M O,P Q S T],[k K A A,k F O M,k J T T]),
  ([P O R S,N E J M,P D F L,N J K Q,P E L M,P K M O,P M O R,N J K S,N M Q S],[k A A A,k A A J,k A A M,k A A O,k F D R,k F L G,k J G I,k G F A,k D M M,k A I I,k J D M,k I D A,k J K J,k D L M,k D M Q,k J D O]), ([N M Q R,P D F O,P D F L,P D F G,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K A A,k D L T,k A J F,k A A F,k A R L,k G K F,k A I S,k E D F,k E O S,k E Q A,k E Q B,k E Q D,k G D A,k F E G,k D M M,k E B D,k A L R,k D R O,k D S E,k D S S,k J D M,k J E B,k J D Q,k E O Q,k E S O,k E Q J,k E Q F,k D K J,k D Q M,k E B I,k A G S,k G M K,k G M L,k E S Q,k J F F,k I F B,k D O D,k D O E,k G T E,k J F A,k B Q M,k E B K,k K A D,k A D M,k K A B,k A D O,k D L S,k E B L,k E B R,k J F B,k J D G,k I A F,k B Q L,k F O R,k F R A,k G I Q,k A B K,k E I R]),
  ([N R S T,N O R S,N D E G,P D E J,P M Q R,P D F O],[k A A A,k A A J,k A A L,k A A M,k K A A,k D L S,k E D D,k E O S,k E Q D,k B A R,k D R Q,k J G J,k F D S,k G E T,k I D Q,k A I L,k A I M]), ([N J M Q,N E J M,N D E G,P D F O,P F O Q,P G O Q],[k A A L,k I D Q,k A I L,k A I M]),
  ([N M R S,P R S T,P K R S,P B J K,P D I M,N A B D,N G L O,N D K M,P D F G,N L M R],[k A A A,k A A B,k A A G,k D Q Q,k D L T,k G M K,k G M L,k D O F,k B Q L,k F O R,k F R A,k G J T,k A B L,k E I T]), ([P R S T,P D F O,P D E J,P M Q R,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K A A,k D L T,k A A F,k G K F,k E D F,k E O S,k E Q B,k E Q E,k G D A,k G D F,k F E I,k D M M,k E B D,k A L R,k D R O,k D R Q,k D R R,k D S I,k J E G,k J E B,k E O Q,k E S O,k F O O,k G M K,k D L R,k D R F,k D T F,k E B M,k G S F,k J D B,k K A I,k F E A,k J G R,k G E T,k B G T,k K A G]),
  ([N B D F,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K A A,k D L T,k A A F,k A I S,k E D F,k E O S,k E Q B,k E Q D,k E B D,k B M A,k B M E,k B M F,k D R Q,k D S I,k G K F,k K A E,k E Q K,k A L R,k B K O,k K A J,k E O Q,k E D D,k A G S,k K A F,k F D S,k J G J,k I I Q,k J F E,k J G I,k G E T,k B B M,k I B T,k D B T,k D K M,k I D R]), ([N J M Q,N E J M,P B D F,N J K S,N J K Q,N R S T,N E K S,P D F J,P K M Q,N I J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k D K I,k D K F,k D M I,k B D O,k A A F,k E R L,k E D D,k E R E,k D M M,k D S L,k E B D,k E O J,k F D S,k J F F,k B G Q,k G F D,k I O A,k I O L,k D O G,k B B R,k I D S,k I O O,k J F D,k B B Q,k D A O,k D E D,k I D O,k I D M,k B T K,k B O L,k D A J,k D A L,k A E I,k I O B,k I O M,k I R G,k G F G,k D Q R,k D R I,k D R J,k J D O,k J F T,k J F E,k D J B,k I T T,k D D E,k J G E,k D B L,k F Q S,k I D Q,k F T S,k D F M,k G G E]),
  ([N B D G,P G O R,N E K S,P M R S,N D F M,P G L M,N A B D],[k A A L,k B M J,k B M K,k G K Q,k I A A,k I K I]), ([N O R S,P I L Q,P D E J,N M Q R,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k K A A,k K A K,k D R J,k E B R,k E D A,k E D B,k D L T,k A A F,k A I F,k A I S,k E D F,k E O S,k E Q A,k E Q B,k E Q D,k B K Q,k E R E,k D M M,k B D S,k D R O,k D S E,k J E D,k D S K,k J D M,k J E B,k D S S,k B B J,k D F T,k E Q L,k D Q M,k E B L,k E Q F,k B B I,k J F B,k D E A,k I B G,k B O L,k D A L,k F R O,k I R E,k I S M,k E I Q,k E I R,k G F B,k G I O,k A I A,k D E F,k K A M,k D D B,k I B I,k G F F,k G F L,k G B E,k B Q A,k E F J,k F O T]),
  ([P G O R,N I O R,N F K S,P O R S],[k A A G,k B B M,k J A M,k I R F,k A R G]), ([P E F G,P O R S,N J K S,N I M O,P F G O,N E J M],[k A A G,k I B T,k I B F,k J G I,k D O D])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N G I M,N F J M,N J K Q,P F G L,N J K T,N J K S,P O R S,N M Q R],[k A A A,k A A G,k A A M,k A A O,k D O E,k A A F,k J F A,k D M M,k E B D,k J D M,k J D Q,k J K J,k D O D,k D M Q,k J G I,k J D O,k I O B,k D Q R]), ([N J M O,P J M Q,N J K T,N L Q S,P O R S,N J K Q,N I O R,N F J M,P F G L,P E G I,N E J M],[k A A A,k A A G,k A A M,k A A O,k I O B,k I D B,k A A F,k D Q R,k D O J,k D M M,k J D O,k J D M,k D M Q,k J K J,k J K Q,k J G Q]),
  ([N F M Q,N E J M,N D F I,N J K S,N M Q S,N R S T,N M Q R,P F G L],[k A A A,k A A G,k A A L,k A A O,k I S L,k I S K,k A A F,k D R D,k D O M,k D M M,k J E T,k J A D,k D E G,k D A Q,k I B I]), ([N E J M,N R S T,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K A A,k K A K,k B D O,k D L T,k A A F,k A I D,k A I F,k E D D,k A I S,k A O Q,k E D F,k E Q A,k E Q D,k E Q E,k E R E,k D S L,k E B D,k A K E,k B D S,k D R O,k D R Q,k D S E,k D S K,k A G R,k J D Q,k E R S,k E Q L,k E R T,k D B O,k K A L,k B G J,k E R O,k J G J,k J G F,k D M T,k J E S,k K A O,k J F E,k K A Q,k D E B,k K A R,k B O L,k D A J,k D A K,k F R O,k K A S,k K A T,k I Q F,k E I Q,k E I R,k A R F,k B G G,k J G G,k J G I,k G I I,k G F B,k J G E,k D I I,k D M Q,k J D O,k E B Q,k J G Q,k K B A,k G I O,k A I J,k D F I,k D D S,k I E T,k G J F,k G K M,k B M G,k B O T,k G D J,k F S I,k E F J]),
  ([N R S T,P D E J],[k A A A,k A A J,k A A M,k K A A,k K B B,k E D D,k E O S,k E Q F,k G E T,k B D S,k D R Q,k D S S,k F D S]), ([P E J M,P D E J],[k A A A,k A A J,k K A A,k K B D,k E Q G,k G E T,k E O S,k B D S,k D R R,k D T A,k F E A]),
  ([P B K M,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K A A,k K A K,k K B D,k K B E,k D L T,k A A F,k A I D,k E O S,k E Q B,k E R E,k D M M,k E B D,k D R O,k D R R,k J E B,k E I Q,k F E A,k F R O,k F R Q,k D Q Q,k B O L,k B O O,k I B G]), ([N D G L,N B E I,P D G I,P E F J,N E F I,N G L O,N A B D],[k A A K,k B Q A,k B R T,k F O T,k G B E,k E F J]),
  ([P F G O,N G I O,P G O Q,P M Q R,N I L O,P D E J],[k A A A,k A A G,k A A J,k A A L,k A A O,k K A A,k B B I,k K A K,k K B D,k K B E,k K B F,k A A F,k A I D,k A I F,k D F T,k D M R,k A I S,k E D F,k E Q A,k E Q B,k E Q E,k D M M,k G F D,k D S E,k D S I,k J E G,k J D M,k J E B,k I O M,k E Q J,k I O J,k I O R,k B I B,k J G O,k I F E,k G F B,k G F E,k J G R,k B O L,k A I A,k D E F,k D Q Q,k F R O,k D D B,k I B I,k E I T,k G F L,k D A O,k G J R,k G K A,k K B G,k G E R,k G K Q,k B M K,k I I O,k G R S,k G S A,k G J S,k J A F,k J A G,k D O K,k D B G,k J K O,k I I M]), ([N Q R S,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K A A,k K A K,k K B D,k K B E,k D L T,k A A F,k D R F,k E B M,k E Q A,k E Q B,k E Q E,k E R E,k D M M,k J D O,k J D M,k J E B,k J F Q,k B B J,k E B I,k B B I,k K B I,k D E A,k D A L,k I B G,k D Q Q,k J D L,k J G R,k D E E,k I G O]),
  ([P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K A A,k K A K,k K B D,k K B E,k K B F,k K B J,k D R K,k A A F,k A I D,k E O S,k E O T,k E Q A,k E Q E,k B L S,k E B D,k D R O,k B E A,k J G A,k J G T,k B L Q,k J D Q,k D T D,k J T S,k K A B,k E Q I,k E R R,k F O J,k J G S,k D K G,k D L A,k D M Q,k J G M,k G F B,k J D O,k D E L,k J K M,k I G T,k D O B,k D A M,k I R M]), ([P Q R S,N I R S,N E J M,P R S T],[k A A A,k A A G,k A A K,k A A M,k K A A,k K B K,k B L S,k A A F,k A O Q,k D D L,k B L Q,k E B D,k D R O,k F O I,k J S T,k K A B,k A T B,k I S K,k A S I,k D G K,k J D Q,k G L A,k D O D]),
  ([P D G I,P Q R T,P A D E,P J K R,P I J Q],[k A A A,k A A B,k A A K,k A A L,k D L T,k G K G,k G S O,k I J K,k E J J]), ([P Q R T,N J K T,N E J M,P J K Q,P R S T],[k A A A,k A A G,k A A L,k A A O,k K B K,k B G E,k B G F,k B L Q,k D I Q,k D M G,k J G A,k A A F,k B O M,k D D K,k B I I,k B J S,k K B L,k D M M,k B J L,k D T F,k J G D,k G L D,k D S I,k F F J,k G Q E,k D Q L,k K B M,k D A J,k G L B,k B R O,k D G D,k J F R,k D I G,k J A I,k A O D,k E L L,k F A I,k A O B,k F O Q,k B M R,k B M L,k E I D,k G G K]),
  ([N K Q R,P F Q R,P B D G,N E J L,P K O Q,N Q R T,P G I K,N Q R S,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K A A,k D T S,k J I J,k B B A,k A A F,k F E J,k B B B,k E B G,k A G R,k J J D,k D B O,k D B Q,k D S D,k I E B,k F A R,k F G J,k F J S,k B O E,k D G L,k E G A,k G B I]), ([P F Q R,P B D G,P K O Q,P R S T,P J M O,N E J L,P J K Q,N Q R T,P G I K,N Q R S,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B Q,k B B A,k D K D,k A A F,k E B M,k E B S,k E L R,k F A S,k F G L,k I I L,k A R D,k B O E,k G B O,k A M A,k D A S,k F M A,k B O T,k D F T,k D A M,k D G L,k F Q Q,k G B I,k E L O,k E G A,k J B F,k J B G,k G Q I,k I E O,k D J O,k B Q D,k F S Q])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N D G I,N Q R S,P K O Q,P R S T,P J M O,N E J L,P J K Q,N Q R T,P K M O,N J K T],[k A A A,k A A G,k A A K,k A A L,k A A O,k B G F,k B E I,k D F O,k A K R,k B R O,k D G D,k B J M,k B E G,k J F R,k D S J,k D F S,k D I G,k A S J,k K B R,k A T E,k J A I,k D T F,k D A J,k F F J]), ([N J K T,P I L O,N E J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K A A,k K B K,k D M G,k J G A,k B D O,k A A F,k A O Q,k D D K,k K B L,k D S L,k D R O,k E A T,k E B M,k A Q B,k J D O,k K B O,k K B S,k G K G,k F G J,k F G L,k D S D,k J I J,k J J D,k E B G]),
  ([N K Q R,P J K Q,P R S T,N Q R T,P F Q R,N E J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k B L S,k B D O,k D L T,k A A F,k E B A,k A O Q,k B B D,k G K I,k D S L,k D R O,k D R R,k A G R,k A Q B,k J I J,k B I S,k D B Q,k D J O,k E B G,k E B I,k J J D,k G Q G,k D S D,k F A R,k F G J,k F J S,k B O E,k G K G,k D G L,k E G A,k B R O,k G B I]), ([N Q R T,P I L O,N E J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k B L S,k K B T,k B D O,k D L T,k A A F,k E B A,k E B O,k A O Q,k D D K,k J B L,k B D M,k D S L,k J D O,k D R O,k A Q B,k K D A,k F G L,k G K G,k B R O,k D F Q,k K B R]),
  ([N E F J,N E F G,N D I L,P B D G,P Q R T,P E F Q,N Q R S,P J L S],[k A A A,k A A B,k A A L,k D I J,k D A R,k J A K,k E L L,k F A I,k F O Q,k G B J,k B M L]), ([N E F G,P B D G,P Q R T,N Q R S,N D I L,P J K R,P J K Q,P E F Q,P J L S],[k A A A,k A A B,k A A K,k K D D,k D I J,k A S I,k E K G,k E T D,k I J K,k F I M,k F O Q,k B M R,k D T F,k B M L,k E I D,k G G K]),
  ([P E F G,N Q R S,P Q R T,P F J Q],[k A A A,k A A B,k A A G,k D L T,k F F J,k I B A,k D T F,k F I M]), ([N Q R S,P Q R T,P A D E,N D I L,P J L S,P K M R,P K M O,P Q S T,P I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k D L T,k A A F,k E B M,k J D O,k A S I,k F K J,k F K K,k K D F,k B I S,k J I J,k B J L,k E B I,k D J O,k D S I,k G Q G,k K D E,k B R O,k G K G,k K B M,k F I M,k D T F]),
  ([P I L O,N E J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k K B T,k K D B,k B D O,k D L T,k A A F,k A O Q,k B O M,k D D L,k D D O,k B L Q,k G K I,k B F E,k D S L,k E B D,k D R O,k D R R,k A G R,k G L D,k B G K,k D B O,k K D G,k F O I,k J S T,k K A B,k A T B,k A S I,k D B A,k J D Q,k E T G,k D O D,k J R B,k G L A]), ([P A B D,P J K T,N E J M,N I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K B K,k D A G,k D L T,k A A F,k A R L,k D F T,k D M M,k G K G,k G L D,k E K K,k B S E,k A E R,k F Q A,k E F G,k I B I,k A K D,k D E F,k A J S]),
  ([P Q R T,N E J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k B L Q,k K D I,k D I J,k D L T,k D R K,k A A F,k D D K,k D D L,k D F T,k D M Q,k D M R,k G K I,k D M M,k B G I,k G K G,k F O J,k J T T,k D R F,k J G B,k J I I,k F I M,k F G L,k J D M,k E B I,k J G O,k E T G,k K D J,k B M A,k E R L,k A J Q,k G R K,k D E F,k B M K,k I B I,k G B E]), ([P J K T,N E J M,P G O Q,N L M Q,N I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K A A,k K B K,k K D J,k D I J,k D L T,k D F T,k D M O,k G K I,k G K G,k G L D,k B M A,k E T G,k A L K,k E R L,k A L J,k A J Q,k B M Q,k D E F,k I B I,k B M S,k G B E,k E G K,k B M K,k G D M,k G S J]),
  ([N A B D,P L Q S,P R S T,P D G I,P J Q S,P G O Q,N D I L,P J K R,N B D G],[k A A A,k A A B,k A A J,k A A K,k A A L,k B M K,k D L T,k A S J,k G S E,k G K G,k J E S,k F I Q,k I L O,k J F L,k E R D,k I A O]), ([N B D G,N E J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K B K,k K D I,k K D K,k D A G,k D L T,k D R K,k A A F,k A R L,k B R O,k D D L,k D D M,k D D O,k B B J,k D M S,k D R G,k D M M,k G K G,k B B I,k J J B,k G L D,k B R T,k F G L,k B S E,k G L B,k J D M,k A E R,k B D F,k D Q O,k K D L,k B I E,k J G Q,k J G R,k D R B,k D Q Q,k J E B,k E K I,k K D M,k E F E,k F Q A,k A K D,k F F T,k A J S,k D E F]),
  ([P D F I,P F G L,N E K M,P G O Q,N M R S,P M Q R,P B D F,P I M R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k E R F,k D I J,k A A F,k A J Q,k D M M,k E R J,k J E B,k J E G,k D Q Q,k I O J,k I B L,k D A L]), ([N E J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k K D I,k K D K,k K D O,k D I J,k D L T,k D R K,k A A F,k A O M,k D D K,k D D M,k B B J,k D F T,k D M S,k B L S,k D R G,k E B T,k A I R,k G K I,k D M M,k B B I,k E E Q,k G B O,k G K G,k G L A,k J J B,k D D B,k A E G,k D E A,k F A S,k J D M,k E B I,k K D L,k J G R,k D O F,k K D Q,k D E F,k I B I,k G B E,k E T E,k J E B,k D Q Q,k G L B,k B Q A,k K B G,k F Q T,k G E S,k E I O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P F J M,P B E F,N I J M,P E F J,P R S T,N E K R],[k A A A,k A A K,k E T J,k G F J,k E T B,k D T A,k D R R,k F E A]), ([N E F I,P I O Q,P R S T,P E F J,N E K R,P D G I,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K D R,k G B E,k D L T,k A A F,k D A O,k A F I,k E T D,k E S A,k D M M,k D S E,k K D S,k J D M,k I O O,k F B F,k G J D,k E B I,k F E B]),
  ([N I L O,N E K R,P R S T,P E F J,P D G I,P B D G,N D F I],[k A A A,k A A B,k A A G,k A A M,k A A O,k K A A,k D E F,k D L T,k D R M,k A A F,k B B J,k D M Q,k G B O,k D M M,k D O G,k B I K,k K D T,k A Q L,k I B M,k I I R,k A Q G,k D O B,k D R O,k J J M,k F A Q]), ([P J K M,P I L O,N I J M,P B E J,N J K S,P G O Q,P K R S,P R S T,P E F J,P B D G,P D G J,P B F J],[k A A K,k K D I,k E S E,k F D D,k F D E,k J D K,k J I R,k J M S,k F B I,k E B Q,k J D S]),
  ([N Q S T,P I L O,N J K S,N O Q S,N I J Q],[k A A A,k E B Q,k D T I,k J D O,k B G B]), ([N J K R,N D F I,P R S T,P G O Q,P B D G,P D G I,P E F J],[k A A A,k A A G,k A A M,k K A A,k K D R,k D I M,k D M E,k D S I,k D S J,k A A F,k A K L,k E S A,k E S B,k G B O,k G B R,k B J T,k E B D,k A F R,k F B B,k F B E,k F B Q,k D S O,k K E A,k K E B,k D R O,k F O M,k B L G,k K E D,k J T T,k B J L,k E B M,k B G D,k J D O]),
  ([P Q S T,N D F I,P E F J,P E F I,P M O S,P B E K,P R S T,N O R S],[k A A A,k A A G,k A A K,k A A M,k A A O,k K A A,k J K S,k J M S,k A A F,k J T T,k B K T,k F G I,k D M M,k E B M,k D R O,k F B K,k J I J,k I B M,k F G L,k D E F,k J D O]), ([P I L O,N Q R S,P B E J,N Q S T,P E J M,P E F J,N I J M,P L O Q],[k A A A,k A A M,k K A A,k J D S,k J D O,k E B S,k F B F,k F A S,k F B E,k E A Q,k D S Q,k F A L,k J I J,k D R O]),
  ([N D F I,P D G I,P R S T,P E F J,P B D G,P G O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k K D R,k K E E,k D I J,k D L T,k D R K,k A A F,k E T E,k I J E,k A K L,k E S A,k G B O,k D M M,k E B D,k G B E,k E S G,k A F R,k A F T,k F B E,k F D A,k D S Q,k B L A,k B L G,k K E F,k B L Q,k E B Q,k B L S,k K E G,k D E F,k D M R,k I B M,k J I E,k F B K,k F A M,k D O Q]), ([P M R S,N I M Q,P G O Q,P D F I,P B E J,P B D F,P E I L,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k K D R,k D I J,k D L T,k A A F,k A J Q,k E R E,k D M M,k E R G,k D R R,k E O L,k F E A,k F T Q,k G F B,k G F L,k I O J,k F O S,k B O Q]),
  ([N Q S T,P D G I,P E F J,P R S T,P B D G,P G O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k B L Q,k K D R,k K E I,k D I J,k D L T,k A A F,k B L S,k E A E,k E B O,k E B T,k A I R,k A J Q,k E S A,k G B O,k G K I,k D M M,k E S D,k A F R,k K E G,k A E G,k B B I,k D D B,k E R G,k E R I,k E R J,k D E A,k D R O,k J D M,k J E B,k F B K,k E B I,k F B F,k J E G,k K E J,k D Q Q,k D T A,k I B L,k E R Q,k D A L,k I O M]), ([P D G I,P B D G,P R S T,P G O Q,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k K B K,k K D R,k K E I,k K E K,k D I J,k D K D,k D L T,k A A F,k J M S,k A I R,k A J Q,k A O K,k E S A,k G B O,k G K I,k D M M,k E B D,k F G I,k A F R,k A E G,k F B E,k D R O,k D R Q,k E R I,k E R J,k D S O,k F B K,k J D M,k D S I,k K A B,k F B Q,k E A D,k E B I,k E B M,k E S D,k F B F,k I J A,k J D O,k D S T,k B B I,k D D B,k F D T,k D E A,k K E J,k G F B,k K D Q,k D L D]),
  ([N J M O,P Q S T,P I L O,P R S T,P E F J],[k A A A,k A A K,k A A M,k J O I,k F G I,k B D S,k D R O,k D S O,k D S Q,k K A B,k E B M,k J I J,k J D O,k F G L]), ([N Q R S,P K O S,P I L O,P Q S T,P A D E,P K M R,P K M O,N D I L,N F J L,P B D F,P E F J],[k A A A,k A A G,k A A K,k A A M,k A A F,k E B M,k J D O,k E R I,k F G L,k D E Q,k J I J,k K D G,k E B G,k J J D]),
  ([P Q S T,P I L O,P R S T,P E F J,P A D E,N D I L,P B D F,P F L M],[k A A A,k A A G,k A A K,k A A M,k J O I,k K D I,k K E M,k A A F,k F G I,k E B D,k D R O,k D R Q,k D R R,k F G T,k I G A,k B I O,k A S M,k F G J,k D S D,k K E O,k F L F,k J S T,k D S E,k A T A,k A S I]), ([P B D G,P G O Q,P R S T,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K B K,k K E L,k B D O,k D I J,k D L T,k A A F,k A K R,k B O T,k D F T,k B D M,k G K I,k A K Q,k D F Q,k A D A,k A E G,k A J I,k A B Q,k D F E,k K E Q,k B L Q,k B L K,k B L S,k E B A,k E B O,k B L L,k F G J,k J D O,k E B G,k E J L,k E K G,k E T D,k F G L,k I G E,k D T R,k J I J,k F F L,k B F L,k D R O,k B M R,k F O Q,k D E R,k F G E,k B M L,k E A Q,k E G R,k F I B,k G E I,k J D S])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N Q S T,P I L O,P E F J,P D G I,P R S T,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B L Q,k D L T,k A A F,k E B M,k B L K,k J D O,k B L L,k F G L,k F G O,k E B G,k J J E,k B J R,k J I J,k D S I,k D S K,k D R O,k I J E,k I L O,k A S B,k F G E,k E R D,k E A Q,k A J B,k F I B,k G M E,k J D S]), ([P I L O,N Q R S,P D G I,P E F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D I,k K E S,k D L T,k A A F,k B L J,k E A T,k E B M,k K E M,k B L I,k F G J,k J D O,k E B E,k B F L,k D S D,k A S I,k F G L,k I J S,k J I J,k E B G,k J J D,k E R A,k F I M,k G S O,k D T F]),
  ([P J M O,P Q S T,P M O R,N G L O,N L M Q,P R S T,P B G I,P K Q S,P D G L,P M O S,P E F J,P J O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K B K,k J O I,k K D R,k F I A,k B G M,k D L T,k B K S,k F G I,k E L T,k I L G,k F K O,k G K I,k I G A,k F R E,k E R B,k D Q O,k E M I,k F B O,k B O K,k G T B,k G L L,k G M A,k G D I,k G D B,k F S A,k B M A]), ([P J M Q,P A B D,P M Q R,P D J K,P K M Q,P K M O,P M O T,N G L O,P D G L,P B G I,N L M Q,P E J M,P Q S T],[k A A A,k A A B,k A A J,k A A M,k E M A,k F K M,k I J B,k F K O,k D L T,k E B S,k E D K,k D Q O,k F R E,k G L I,k B O K,k E M E,k I M Q,k F S A,k E E F,k G D I,k I A R]),
  ([N B D F,P Q S T,N I L O,P E F J,P G O Q,P K M Q,N I J M,N I J Q,P M Q R,P K M O,P M O T,P D G L,N L M Q,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k B D O,k D L T,k A M F,k B B J,k B T R,k D S M,k G K I,k F I S,k B B I,k G B G,k B M A,k B R B,k B R J,k A K D,k K F B,k B E O,k D S T,k I O M,k I O J,k E O K,k F F F,k F L D,k A K G,k F T J,k G M O,k G L F,k A K A,k I O K,k E D M,k F T M,k I M A,k I M F,k B S E,k J G K,k G R F,k D O A]), ([P A B D,N J K R,P Q S T,N F K M,N I L O,P B D F,N Q R S,N E K M,P E F J,N A K M,N F M Q,P D G L,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k F T K,k D K S,k B D O,k A A F,k E E J,k G R T,k E E I,k D M M,k D S L,k D E R,k D R A,k D E F,k I B Q,k G A A,k J E E,k I B M,k D E O,k D O A,k F Q A,k J G K,k B S E,k I M A,k G L J,k E D M]),
  ([N J M Q,P Q S T,P E F J,P R S T,P G O Q,N Q R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k J M S,k K D R,k K E R,k E A J,k D L T,k A A F,k A M F,k E A L,k E B S,k F G I,k A M G,k B R O,k G K I,k D M M,k B G M,k B D S,k D R O,k D R Q,k K E T,k B E Q,k D S R,k D S T,k J D R,k F I R,k B B J,k D T F,k E O K,k F D T,k F J G,k F L D,k J K B,k B B I,k F G R,k B R T,k D S I,k K F D,k K F E,k B M K,k G S A,k G D Q,k F B Q,k I I T,k G R K,k G F D,k I O M,k A J M,k A J O]), ([P Q S T,N Q R S,P R S T,P G O Q,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J K S,k J O I,k K D R,k K E R,k K F F,k D L T,k D R K,k A A F,k E A L,k B L I,k F G I,k B R O,k F K O,k F L J,k D M M,k E B E,k D R O,k D R Q,k K E T,k B B J,k B Q Q,k B T R,k D M R,k B B I,k J I I,k B R T,k F G L,k B E B,k D S F,k J D M,k B K J,k D Q O,k E B I,k B K F,k F B F,k F I B,k I J B,k K F A,k F Q G,k G L L,k D L F,k K F D,k E R J,k G D B,k D S I,k E G M]),
  ([N D F J,N A E J,P G O Q,P J Q S,N B D G,P R S T,N Q S T,N I L O,N M R S,N L M Q,N F J M],[k A A A,k A A B,k A A O,k K D O,k E B K,k D E S,k D I J,k D L T,k B B J,k B Q Q,k D M O,k F B G,k I L R,k B B I,k G L M,k F Q G,k B R T,k A L K,k B S E,k E I F,k G L L,k A L J,k F R D,k D Q Q,k B M K,k B M Q,k G S J,k G J Q]), ([P J M Q,P J Q S,P G O Q,P R S T,N Q S T,N I L O,N L M Q,P M Q R,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k K D R,k E B K,k B I B,k F I B,k K E R,k D L T,k B B J,k B Q Q,k B T R,k D M O,k E M A,k F B F,k I J B,k I L R,k F K Q,k G K I,k B B I,k F R E,k F Q G,k E R D,k K F I,k B O K,k E I F,k I A R,k A K E,k I A L,k A G D,k A K D,k D S I,k J E B,k G D B,k E M J,k D Q Q,k B M A,k G D I,k F S A]),
  ([N F J M,N J M Q,N B D G,P G O Q],[k A A A,k A A B,k A A G,k A A K,k K B K,k D E S,k I O M,k D L T,k G K I,k A J O,k B R B,k A J M,k E E J,k B M K]), ([P D F J,P B D F,P F J M,P R S T],[k A A A,k A A K,k E R Q,k G F D,k E R G,k B D S,k D R R,k D T A,k F E A]),
  ([P K R S,P F J Q,P R S T,P J Q R,N I J M,P B D F,P D J M,P B D J,P E M Q,P M Q R,P E R S,P A G I,P G O Q,P D G O,P B J K,P F Q R,P E K R,P E F K],[k A A A,k A A B,k F B Q,k F J D,k D L T,k A F Q,k G D S,k A T T,k F Q G,k G R M,k E G R,k E I F,k G E E,k G J O,k I S A,k D T A,k F L E]), ([N A B D,N Q R S,P G O Q,P R S T,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K E R,k K F G,k D I J,k D L T,k D R K,k A A F,k A M F,k E B S,k B M G,k B M I,k B M K,k G K I,k D M M,k K E S,k B M A,k B Q Q,k D M R,k F Q D,k F Q L,k J I I,k F G L,k B E B,k G S G,k J D M,k D T F,k D T I,k A E T,k E B I,k A E S,k K F J,k G S I,k K F K,k A F B,k K F L,k A F A,k A J Q,k G R K,k D E F,k E T L,k I I T,k I J F,k I L Q,k J A L,k E J K,k A J B,k G M E,k G R E,k K F M,k D S I,k G J M,k I A Q,k E I F,k B M S,k F Q G,k I B M,k A F Q,k A F S,k F B K,k F D A,k D O Q,k J I E,k E S J]),
  ([N E K M,N A E F,P A B D,N I L O,P F I L,N D E K],[k A A G,k A A O,k A A F,k D M M,k G L J,k I B M,k B S E,k F Q A]), ([N M R S,P B D F,P A B D,N I L O,P F I L,P E F J,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A A,k D I J,k D R K,k A A F,k A M F,k D M R,k D M M,k E B D,k J I E,k F G F,k B D S,k D R O,k D T A,k F I R,k E K M,k I I S,k E D K,k K F Q,k E M E,k A D J,k F R S,k F R D,k G L R,k B S E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P B D I,P I L R,P R S T,P F I L,P M R S,P A B D,N A E F],[k A A A,k A A B,k K D R,k F Q A,k D I J,k I J D,k F R D,k E M Q,k A D K]), ([P J K M,P B D F,P R S T,P A B D,P E F J,N I L O,P F I L,P F J M],[k A A A,k A A B,k A A K,k A A O,k A M K,k A S A,k K F R,k D R M,k A M F,k E K F,k F G I,k E E K,k F J I,k J J M,k D O B,k K F S,k B S E,k G T S,k I A B,k F J D,k F S S,k D S I,k E M Q,k I J E]),
  ([N D F J,P A B D,P E F J,P R S T,N I L O,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A M K,k B D O,k D I J,k D L T,k A A F,k B Q Q,k B T R,k A J Q,k D M M,k D S L,k F Q O,k G B G,k D E F,k A A T,k K F R,k K F T,k F J I,k D R R,k E O L,k F L E,k F T K,k F T R,k G A A,k I B M,k I B Q,k K F Q,k F Q A,k B T L,k E D M,k B S E,k I M A,k I A B,k J G L,k D O B]), ([P K M R,P D I L,P R S T,P M R S,P E F J,P J Q R,P A B D,P G O Q,P F J M,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k E O L,k F L E,k B D O,k D L T,k A A F,k F T J,k F T T,k G L F,k G K I,k D S L,k E D M,k B O Q,k G M D,k I M A,k I M G,k I O K,k G T K,k B G L,k D O B,k J G L]),
  ([P D I L,P M R S,P E F J,P A B D,P D F J,P R S T,P J Q R,P G O Q,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k K D R,k K G B,k D L T,k D R M,k D R R,k G K I,k A O O,k F E R,k G M B,k J K T,k E D I,k J J M,k E D Q,k D O B,k I J E,k G T I,k D S I,k I M L]), ([P M R S,P A B D,P R S T,N I L O,P E F J,P J Q R,P G O Q,P F J M],[k A A A,k A A B,k A A K,k K G A,k D A G,k D K O,k A K E,k A K G,k K G D,k A R Q,k A K D,k B S E,k A K A,k A E R,k F T M,k E F B,k E O L,k D R R]),
  ([N Q R S,P G O Q,P E F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E R,k K F G,k K F O,k D R K,k A A F,k B L J,k B R O,k D M M,k B L M,k K E S,k B L L,k D M R,k E B G,k J I I,k F G L,k B E B,k J D M,k D T F,k D T I,k E B I,k K F J,k K F K,k K G A,k K G E,k J I E,k F E O,k B D S,k D R O,k D T A,k I A M,k I I S,k E E E,k E D K,k I L S,k G L F]), ([P Q R S,P E F J,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k B L S,k K D R,k D R K,k A A F,k B L Q,k E B D,k J M S,k J S T,k J T T,k F G I,k F O J,k B D S,k D R Q,k D M Q,k F O O,k K E M,k D S S,k I G A,k A T B,k F L F,k A S I,k D S E]),
  ([P E F J,P R S T],[k A A M,k K G G,k D R F,k K G F]), ([N Q R S,P A B D,P K M O,N E F J,N I K O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K B K,k B D T,k B D O,k D K O,k D L T,k A A F,k D A R,k D T Q,k E B M,k B B D,k G K G,k G K I,k I B A,k A R M,k B R O,k D F T,k D G D,k A G R,k F O Q,k B E J,k J D O,k J A J,k D B Q,k E M T,k F R I,k D G L,k F J S,k F J T,k I E F,k D S D,k J I J,k E L L,k E B G,k J J D]),
  ([P Q R S,P K M Q,P R S T],[k A A A,k A A B,k A A L,k A A O,k B L S,k F O O,k K G G,k D K O,k D L T,k B L Q,k D A R,k G K G,k J S T,k A R M,k D G B,k I S O]), ([P Q R T,N Q R S,P G I K,P J K Q,P F Q R,P B E F],[k A A G,k A A K,k A A L,k A A O,k F A I,k E S S,k F M K,k A G T,k D T R,k D B O,k I E B]),
  ([N K Q R,P K O Q,P A D G,N Q R T,P B E F,P F Q R,P J L O,P G I K,P B D G,P K M O,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J I J,k K B Q,k B B A,k E S S,k A A F,k E B M,k B B B,k A G T,k E B G,k F B D,k I E M,k D B Q,k J J D,k E G A,k D S D,k F Q E,k F J S,k D G L]), ([N J K M,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K B K,k K D R,k K G I,k B D S,k D I K,k D K Q,k D M A,k D R O,k D R Q,k A A F,k D A R,k B D R,k B B B,k G K G,k G K I,k K G K,k E B D,k A R M,k B D A,k A K R,k B O T,k B R O,k D F R,k D F T,k D G D,k A G R,k E A L,k E A T,k E B M,k A K Q,k A L B,k A L G,k J A J,k D B Q,k F L K,k F L O,k I Q J,k J D O,k B E J,k K G J,k B M L,k B M M,k B M O,k G B J,k E S O,k K G L,k K G M,k E S K,k E T O,k F A S,k F J T,k I I L,k A L M,k D B B,k D G L,k F A K,k F Q E,k J B I,k E G A,k D J M,k I E O]),
  ([N Q R S,N E F J,P J K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K B K,k B D O,k D I J,k D K O,k D L T,k D A R,k E B M,k B B D,k B D M,k G K G,k G K I,k I B A,k A R M,k A K R,k B O T,k B R O,k D F Q,k D F T,k D G D,k A G R,k A K Q,k I R A,k D B O,k D B Q,k J O E,k G B I,k G B J,k D G L,k B M L,k F J O,k I B E,k F O Q,k E A Q,k E L D]), ([P R S T],[k A A L,k K A A,k K G I,k K G O,k K G Q,k B L S,k B L Q,k J O I,k J S T,k J T M,k D B J])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P A B E,P B E F,P K O R,P E F Q,P O R S,P F K M],[k A A L,k E G B,k E F K,k J B D,k D B D]), ([P J K Q,N F M Q,P E F Q,N E F J,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K G R,k B D O,k D K O,k D L T,k A A F,k D A R,k E D D,k B D M,k A R B,k G K G,k E B D,k A R M,k F K I,k I Q R,k B O T,k B R O,k D F Q,k D F T,k D G B,k B A J,k D G L,k I Q O,k I S O,k I O G,k F Q Q,k G B I,k J E O,k D T Q,k E B R,k I R B,k D O S,k K G S,k F Q E,k F A T,k G J K,k D T T,k E J A,k E L M,k F S R,k J B D,k D B D]),
  ([P B E F,P M Q R,P J O Q,P F K M,N E F J,N G J O,P O R S,P E F M,P K Q R,P Q R T,P K O R,P E F Q],[k A A A,k A A B,k A A L,k A A O,k K B K,k K G R,k F A I,k K G S,k D L T,k D A T,k B L T,k B A A,k G K G,k D B F,k B O T,k E T M,k J J A,k F A F,k J A S,k D D Q,k D G S,k F Q E,k F Q Q,k G J L,k F S R,k E J A]), ([N F M Q,P E F Q,P J K M,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k K G R,k A M T,k B D O,k D I J,k D K O,k D L T,k D R L,k A A F,k A S B,k D A R,k D A T,k J T M,k B B D,k A R B,k G K G,k G K I,k I B A,k E B D,k A S A,k A R M,k J J K,k A K R,k B R O,k D F T,k D G B,k A G R,k B A J,k K G T,k A K Q,k I R A,k I S O,k D B Q,k I O F,k D S E,k B K L,k D T D,k B J I,k E B R,k I Q S,k K I A,k G B I,k G B J,k D G L,k D G S,k B M L,k F J Q,k J A S,k F O Q,k J J A,k E L I]),
  ([N B E F,P F M Q,P E F Q,P J K M,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G R,k A F J,k B S L,k K G Q,k B D O,k D I J,k D K O,k D L T,k A A F,k A R O,k B B D,k G B J,k A R B,k G B L,k G B Q,k G K G,k I B A,k E B D,k B T R,k A F D,k A K R,k B R O,k B S S,k A K Q,k G B I,k B M L,k D G L,k F O Q,k F J O,k I B E,k E L K,k E L B,k E L E,k I T M,k I O I,k E B R,k D S B,k J I D]), ([P G J K,P O R S,P F M Q,P B E F,P J K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B A T,k B D O,k D K O,k A A F,k E S S,k B B D,k A R B,k E B D,k A G T,k F L R,k D B Q,k I B E,k E T T,k F A D,k I O I,k J I D,k D S B]),
  ([P E F M,P J K O,P A D G,P D G J,P G I K,P F M Q,P B E F],[k A A G,k A A M,k K A A,k E F Q,k A A F,k F Q E,k E B D,k F A R,k E T T,k D T Q,k I O G]), ([N K O R,P B E F,P E F Q,P J K M,P O R S,P G I K,P A D G,P F M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K G R,k K I E,k D S B,k E S S,k A A F,k E D D,k D G L,k A G T,k E B D,k F A G,k K I F,k D B O,k F K F,k D B I,k D B K,k I B D,k B A K,k D T K,k D T L,k J B E,k F A L,k E G B,k F Q E]),
  ([P E F Q,P J K M,N E F J,P Q R T],[k A A A,k A A B,k A A K,k A A L,k A A O,k K A A,k K G R,k K G Q,k K I B,k B D O,k D K O,k D L T,k A S B,k D A R,k K I D,k B D M,k G K G,k A S A,k A R M,k F A G,k B O T,k D F Q,k D F T,k I T O,k I T M,k E B R,k K I E,k K I G,k D G L,k B I Q,k K G S,k F Q Q,k F Q E,k F A L,k G E Q,k J I D,k F D J,k E L E,k D B I]), ([P F M Q,P B E F,N D G I,P K O R,P J K M,N E F Q,P F J M,P Q R T,N K M R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K G R,k A M S,k D F O,k B D O,k A K R,k B O T,k B R O,k D F T,k A O Q,k I E K,k B L T,k B B B,k E S R,k B D M,k A K Q,k A O O,k A G T,k D F Q,k D B O,k D B Q,k I B D,k I B E,k D T L,k J E M,k D G L,k E O E,k F D K,k J D A,k E B R,k A D R,k G E Q,k F R I,k F Q E,k B M L,k E G E,k F T I,k I K A,k I K D,k J F M,k G F S,k D G I,k D J J,k I E E]),
  ([P A B E,P O R S,P K O R,P B E F,P E F M,P F K M],[k A A L,k E F R,k E F K,k J A T,k D B D]), ([N M S T,P B E J,N I K Q,N K M S,P Q R T,P M Q T],[k A A A,k K A A,k J J A,k B L F,k D S E,k D T T,k F A T]),
  ([P D G J,P M Q R,P O R S,P E F M,P Q R T,P M Q T,P J K M,N A B E,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K A A,k K B K,k A M L,k B M T,k K G Q,k K I I,k B D O,k D L T,k A A S,k D A T,k B K R,k A I Q,k A S A,k A F M,k B D M,k G K G,k F A A,k D B O,k F B R,k B M G,k B O T,k D F Q,k I O F,k E S E,k F Q E,k F Q Q,k I D L,k I E B,k D T D,k F A O,k D T Q,k K I L,k F A R,k E L I,k D O S,k J A S,k J A T,k D D Q,k D B D,k G J L,k F S R,k E J A]), ([P B E F,P J K M,P Q R T,N E F J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K G R,k K G Q,k K I I,k B D O,k D I J,k D K O,k D L T,k D R L,k A S B,k D A R,k D A T,k D B M,k I E K,k B B D,k B D M,k E S R,k G K G,k A S A,k A R M,k B A Q,k B I J,k A G T,k D F Q,k D F T,k D G A,k D G B,k D G E,k B A R,k D B O,k D B Q,k F M G,k A O A,k B K I,k G M Q,k I D D,k E B L,k D T D,k D T Q,k F K G,k I E I,k I E L,k D S B,k K I J,k D B J,k I R A,k I S O,k J B J,k B K L,k E B R,k K I K,k K I M,k D G L,k D G S,k F J Q,k I E F,k J A S,k D S E,k F A F,k J J A]),
  ([P J K M,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K B K,k K G R,k K G Q,k K I I,k K I O,k B D O,k D A G,k D I J,k D K O,k D L T,k D R L,k D A R,k D A T,k D B M,k I E K,k B B D,k G B J,k G B L,k G K G,k G K I,k I B A,k A R M,k B A Q,k B I J,k B O I,k B T R,k B T S,k B R O,k A G R,k B A R,k F M G,k G Q F,k G B I,k D B Q,k A O A,k B K I,k B M L,k D G L,k G F Q,k E B L,k F O Q,k E I L,k F J Q,k I B E,k I E F,k D T D,k E L G,k D S E,k I E I,k I T E,k J J A,k D A D,k E B R,k E L I,k J A S]), ([P A E F,N D G J,P K M Q,P O R S,P F J O,N I J M,P Q R T,P J O Q,P K M O,P F I L,P I L R,P E F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k D K O,k A A F,k A R B,k E B D,k E L B,k A S R,k A T G,k I S J,k D G Q,k D B D,k J I O,k E K S,k I Q B,k I Q D,k D S S,k D G S,k J K F,k J A Q,k E L A])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N A E F,P A B E,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A O,k D I J,k D L T,k G K G,k I B A,k A K R,k B R O,k A K Q,k F O Q,k B M L,k G B J,k A B D,k A B E]), ([P A B E,P O R S,P E F M,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K I S,k K I Q,k D K O,k D L T,k A A F,k D A R,k D A T,k B D S,k D R O,k D R Q,k G K G,k E B D,k A R M,k B R O,k D G B,k E L B,k I O F,k I S J,k D T D,k E O I,k K I R,k F T O,k G B I]),
  ([P A E F,P B F K,P Q R T,P K M Q,P O R S,P F J O,N I J M,P E J M,P J O Q,P K Q R,P A D G,N A B E,N B F J,P E F M,N B K M,P K M O,P F I L,P I L R],[k K B K,k E K O,k F S K,k K I R,k B M T,k E I S,k F Q E,k F Q I,k G I T,k G J E,k I S O,k D D Q,k J K F,k J A Q,k E I J]), ([P O R S,P E F M,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K B K,k K G R,k A M I,k K I Q,k K I T,k B D O,k D K O,k D L T,k A A F,k D A R,k D A T,k B L T,k B D S,k D R O,k D R Q,k B M T,k B B D,k A R B,k G K G,k G K I,k D S L,k E B D,k A R M,k A F M,k B O T,k D G B,k A G R,k E T T,k A F L,k D B Q,k A S R,k A T G,k I O F,k I S J,k A T J,k D B D,k D T D,k F D R,k J I O,k A G M,k A F K,k G F O,k E T Q,k I Q D,k I S E,k F B M,k K J A,k F Q Q,k D G Q,k D G S,k I F S,k J A Q,k D S S,k E T S,k J K F]),
  ([P E F M,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G R,k K J B,k D K O,k D L T,k D A R,k B L T,k E B R,k G K G,k I B A,k A R M,k B K M,k D F T,k I R A,k I T M,k A M S,k E L K,k F A G,k K I S,k B M R]), ([P L O R,P G J K,P Q R T,P B E F,P I L O,P F I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E T A,k I T M,k B D O,k B K M,k A L S,k F A I,k B B D,k J D O,k A G T,k I E F,k D B Q]),
  ([N E F Q,P B E F,P K M Q,N I J M,P Q R T,N D G J,P K M O,P O R S,P F J M,N D G M,P F J O,N A B E,P J O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K B K,k B D O,k D G L,k D I J,k D L T,k A A F,k B B D,k A I R,k E S R,k E B D,k A G T,k D B O,k D B Q,k I E F,k I E I,k J D Q,k D G S,k D D D,k J A Q,k A O F,k I E J,k D I I,k F M O,k F M S,k D G Q,k D B B,k I E G,k E T S,k D S S,k J K F]), ([N F K Q,N D G J,P J M Q,P F J M],[k A A A,k A A B,k A A G,k A A M,k D K O,k A A F,k A R B,k E B D,k I Q B,k I Q L,k D G Q]),
  ([P M O R,P B E F,P F K Q,P K M O,P O R S],[k A A L,k F M S,k J I O,k D B B,k E T Q]), ([N A E F,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G R,k A D E,k B Q F,k B Q G,k B Q I,k K I S,k K I Q,k K J D,k B D O,k D K O,k D L T,k A A F,k B L T,k A B B,k B M T,k B D S,k D R O,k D R Q,k B Q K,k A R O,k B B D,k B D M,k A R B,k F Q R,k F R G,k G K G,k E B D,k A R K,k B Q O,k B Q Q,k A B I,k B O T,k B I O,k B O J,k F Q Q,k F S M,k F L O,k D G L,k B D T,k F D M,k K J E,k D T D,k D S B,k B K B,k E B R,k E B L,k K J F,k F A G,k B A K,k D S S,k K J G,k K J I,k D I I,k D S O,k E B F,k F M E,k F D Q,k D G R,k J B A,k F A J,k E B Q,k J J G,k J D O,k F D O]),
  ([N M O R,N A B E,P B E F,P K M Q,N I J M,P Q R T,P K M O,P O R S,P F J M,N D G J,P F J O,P I L O,P J O Q,P M R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D S O,k E T K,k B D O,k D G L,k D K O,k D L T,k A A F,k K J J,k B B D,k A R B,k E S R,k E B D,k E B F,k A G T,k B I O,k E O A,k F M D,k F M M,k D B O,k F L T,k A L F,k D G R,k F R K,k D S B,k K J F,k J B A,k A B F,k E L M,k B O J,k E B Q,k J J G,k J D O,k F D O]), ([P M O R,N D G J,P K M Q,N I J M,P B E F,P Q R T,P F J M,P K M O,P O R S,P F M O],[k A A L,k F M S,k K J I,k J A R,k D B B,k K J G,k E T S,k D S S,k J K F]),
  ([N D G J,P O R S,P B E F,P F J M,P K M Q,N I J M,P Q R T,P K M O,P F J O,P I L O,P J O Q,P M R S,P F M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K J L,k B D O,k D G L,k D K D,k D K O,k D L T,k A A F,k D S O,k K J K,k B B D,k A R B,k E S R,k E B D,k A G T,k E O A,k F M D,k D B O,k D B Q,k F R J,k A L F,k D G R,k D I I,k J B A,k E G B,k I E F,k I E J,k J D Q,k A O F,k B T A]), ([P A B E,N G J K,N I K Q,N D G I,P M R S,N M O R,P B D I,N E J M,P F S T,P B E F,N A F K],[k A A B,k A A G,k A A M,k A A O,k K A A,k K B K,k A E L,k E G E,k D G L,k A A F,k F S F,k A I Q,k E B D,k G D K,k G D L,k D B O,k D I I,k D J F,k J D E,k F J M,k I K B,k D G G,k J F O]),
  ([P F K Q,N E F Q,P B E F,P D G J,P K O R,P K M O,N E F J,N D E M,N I J M,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K B K,k K G R,k A M Q,k K J I,k B D O,k D L T,k A A F,k D A S,k D B M,k A I Q,k E D D,k D B D,k G K L,k D D S,k D S O,k B D M,k G K G,k B K E,k E B D,k E B F,k D B O,k E O D,k F D I,k J S B,k A K R,k B O T,k D F Q,k E B L,k F D F,k I E O,k J B T,k A K Q,k G D E,k I E B,k F Q I,k B M L,k E I K,k K J O,k G I E,k B O B,k F S I,k I E J,k D I I]), ([N E F Q,P O R S,P B E F,P Q R T,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K B K,k K G R,k K I O,k K J B,k K J J,k D I J,k D K O,k D L T,k A A F,k D A R,k D A S,k D A T,k D B M,k B L T,k B D S,k D R O,k D R Q,k A I K,k D B I,k G K G,k E B D,k A R M,k B A Q,k B O T,k D F T,k B I O,k E L J,k F M F,k I E L,k G M Q,k B K B,k D S B,k D T D,k E B L,k K J M,k G K O,k K J Q,k D B E,k I Q L,k D D K,k D Q E,k F D J,k J A R,k A G L,k E F M,k E L A,k F Q I,k F Q E,k J K F,k E I K,k D Q F,k G I D])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P M O R,P J M Q,P A D G,P D G J,P F J L,P B E F,P E F Q,P K M O,P O R S,P F M O,P F J M],[k A A A,k A A B,k A A G,k A A O,k K B K,k K J I,k J B E,k F M O,k B D O,k A A F,k E G B,k F A J,k D D K,k A R O,k D M M,k F Q E,k I Q I,k F B G,k E B K]), ([P B E J,P O R T,P B E F,P E F Q,P F J M,P M R S,P K O Q,P J M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K B K,k K G R,k E T I,k D K O,k D L T,k A A F,k A F R,k F A R,k E D D,k D A R,k G K G,k E B D,k D S B,k F A G,k A R M,k D G E,k F B E,k I Q L,k J B K,k D D M,k A M O,k K J J,k J B A,k F B M,k E L M,k D S E,k J J G,k F A T]),
  ([P O R S,P B E F,P Q R T,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G R,k K I O,k K J B,k K J J,k K J R,k B D O,k D L T,k A A F,k D A R,k D A S,k D A T,k B D S,k D R O,k D R Q,k D R R,k D B I,k D B K,k E L L,k G K G,k D S L,k E B D,k B A K,k B O T,k D F T,k I T Q,k B I O,k D S S,k E B L,k B G O,k K J M,k E J T,k K J S,k D Q E,k E B F,k I Q L,k K J T,k F Q E,k E F L,k E G B,k D B B,k J B B]), ([P B E F,N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K G R,k K J J,k K K A,k B D O,k D K O,k D L T,k D A R,k B L T,k E B R,k B D M,k E K D,k G K G,k A R M,k B K M,k A G T,k D F Q,k D F T,k D B O,k I T M,k J D O,k E L K,k F K I,k I E B,k J E O]),
  ([N E F Q,P K M Q,P Q R T,N I J M,P A E F,N D G J,P K M O,P F J M,N D G M,P F J O,P I L O,P J O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G R,k E K O,k B D O,k D G L,k D K D,k D L T,k A A F,k B L T,k D A R,k K K B,k B B D,k E K D,k E B D,k G B K,k D G O,k A F E,k F M L,k B S R,k B S S,k I E F,k I E I,k J D O,k J D Q,k D G S,k B K L,k B T A,k E B R,k A O F,k J A Q,k I E J,k D I I,k F M O,k F M S,k D G Q,k B S Q,k I E G,k E L A,k D S S,k J K F]), ([P M O R,P A E F,P F K Q,P K M O,P O R S],[k A A L,k F M S,k J I O,k D B B,k E K S]),
  ([N E F J,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G R,k K I Q,k K J D,k K J J,k K K B,k B D O,k D K O,k D L T,k A A F,k D A R,k D A S,k D A T,k B L T,k B D S,k D R O,k D R Q,k D B K,k B B D,k B D M,k A R B,k E K D,k G B L,k G K G,k E B D,k A R M,k A R J,k A R K,k A F E,k A G O,k B T Q,k B T R,k B R O,k B I O,k B S S,k D A E,k G B I,k G D J,k F L O,k D G L,k B D T,k F J S,k D T D,k D S B,k K K D,k E L K,k B A K,k I T L,k I T M,k D S S,k E B L,k E B R,k K J G,k K K E,k D I I,k D S O,k E B F,k F M E,k F K D,k D G R,k J B A,k E L M,k E B Q,k J J G,k J D O,k F K A]), ([N E Q S,N D G I,N M O R,P B D I,N B E J,P M R S,P J M R,P E F J],[k A A A,k A A G,k A A K,k A A M,k I L I,k A A F,k I L D,k G D L,k E B D,k J F B,k D J F,k D G G,k F L Q]),
  ([N D G J,N F J M,N M O R,P M R S,N J Q S,P J K Q,P Q S T,P E F J,N G J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k B R R,k D G R,k D G L,k D I J,k D K O,k D L T,k A A F,k E K G,k E T D,k A K L,k A R B,k G K I,k D M M,k E B D,k F F O,k A G R,k G L S,k B M R,k F O Q,k D B O,k E G I,k B M L,k K K G,k E I E,k G G K,k G G R,k J F K,k G E B,k D G G,k D J F,k F J M]), ([P I M R,P B D G,P D G J,P Q S T,N B E F,P G I Q,P E F J,P M R S,N J Q S],[k A A A,k A A B,k A A G,k A A K,k J F K,k J F B,k D L T,k B B F,k I L D,k F F J,k G G J,k B M R,k E I E]),
  ([N B F J,P F G M,N A E F,P B D G,N M O R,N D I L,N F J M,P D I M],[k A A G,k A A M,k G E A,k G E B,k A A F,k D I I,k B M L,k E B D,k F O Q,k F F R]), ([N A B E,P G I M,P J M O,P A D G,P D G J,N B E F],[k A A G,k A A M,k F Q E,k B M R,k A A F,k I B F,k E B D,k F B E]),
  ([N D G I,P Q S T,P M R S,P E F J,N M O R,P J K Q,P J M O,N J Q S,N I Q R],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K B K,k D G J,k D F O,k A J E,k A A F,k E K G,k E T D,k A K R,k B O T,k B R O,k A R D,k G K I,k E B D,k A K Q,k A D A,k A G R,k F G T,k F M D,k E J L,k D B O,k K K I,k D E T,k K K J,k D E J,k D G G,k A R E,k F J M,k K K L,k D J F,k E G I,k K K K,k E I I,k G G R,k A A T,k E I E,k B M L,k K K G]), ([N A B D,N B D G,N F J M,P J K Q,P G L M],[k A A A,k A A B,k A A G,k A A K,k K B K,k B M J,k D L T,k G L L,k G K I,k E R I,k B M A]),
  ([P B D I,N D F I,P I M O,P M R S,N J Q S,N A E F,P A B D],[k A A A,k A A B,k A A G,k A A M,k F Q A,k D I J,k A A F,k E E T,k E B D,k J F K,k F G A,k D E J]), ([P I M R,P Q S T,P D G I,P E F J,P M R S,N J Q S],[k A A A,k A A B,k A A J,k A A K,k J F K,k J F B,k D L T,k I L D,k G S O,k E R B])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P B D I,P I M O,P J K Q,P A B D,P M R S,N J Q S,N A E F],[k A A A,k A A B,k A A K,k K K Q,k D A G,k A R L,k A E R,k A J S,k E F D,k A K D]), ([P I M O,N D E K,P K O R,P Q S T,P O R S,N I M R,P J K Q,P A B D,P M R S,N J Q S,N A E F],[k A A G,k A A J,k A A M,k K K S,k A A F,k B S G,k E B D,k G M T,k G T A,k I L K,k E E B]),
  ([P A B D,P Q S T,P K M R,P M R S,P J K Q,P D G I,N F J M,N M O R,P K O R,P O R S,N I M R,N J Q S,N A E F,P E K Q],[k A A J,k A A K,k E D J,k K K T,k D O D,k G L G,k G L K,k I L J,k G S K,k E E B]), ([P K M O,N M O R,P J K Q,P O R S,P E K Q,P E F J,P F J Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K B K,k K G R,k D I J,k D L T,k A A F,k E K G,k E T D,k F G D,k F G M,k E D D,k G K I,k B K E,k D Q K,k E B D,k E B F,k B D S,k B F S,k D R R,k D R S,k F I L,k E B L,k D S O,k B I O,k B J E,k F G T,k F G J,k F G Q,k D S B,k B E F,k J J G,k B E S,k F I O,k K K M,k K K R,k K L A,k B M A,k K K O,k E R I,k G B E,k A J Q,k G L K,k D E J,k D O D,k F G A]),
  ([N M O R,P O R S,P J K Q,P E F J,P E K Q,P F J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L B,k D I J,k D L T,k E K G,k E T D,k B I R,k D L G,k E A O,k B I Q,k A R T,k D S B,k F G T,k I D J,k D S O,k E Q M,k F F I,k G M E,k J M I,k B M R,k A K R,k E G Q,k A K Q,k G E I,k B M L]), ([P Q S T,N J M S,P B D I,N D G I,P O R S,N F K O,P J K Q,P J K M,P E F M,P M Q S,P E M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k F J G,k F O F,k E M O,k F B T,k D F O,k D I J,k B O T,k I O Q,k G E L,k A R D,k G E I,k I Q R,k J F I,k D G L,k D G I,k F Q I,k I Q Q,k F S T,k D J J,k G G B]),
  ([N Q S T,P M Q S,P E M Q,N B E F,P B D I,P G I K,N J M Q,P I L O,N K Q S,N O Q S],[k A A A,k A A B,k A A G,k D T T,k E B Q,k D I J,k F F L,k J D S,k B M R,k G E I,k E G S]), ([N D G I,N A B D,P J K Q,P J K M,P E F J,P F J Q,P O R S,N F M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B D O,k A M F,k A S B,k E T B,k F G E,k F G M,k I B B,k I G E,k A K R,k D F T,k B D M,k A K Q,k D F Q,k B M L,k I O G,k D T Q,k F G J,k D S B,k D S D,k F I T,k J I D,k B J K,k F I D,k K L F,k F I O,k K L E,k B I D]),
  ([P K O R,P Q S T,P D G I,P I L O,P J K M,P E M Q,N A B D,P E F J,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K B K,k D L T,k A M F,k A S B,k F G E,k I B J,k G K I,k F I T,k A S A,k J I D,k B M A,k E Q Q,k F B T,k F I D,k G M E,k A F T,k G E E,k J D S,k G B O,k D Q R,k B M J,k G O J]), ([P Q S T,N A B D,P D G I,P J K M,P M O R,P O R S,P E F J,P I L O,P E M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K G R,k J K S,k K L I,k B D O,k D L T,k D R M,k I B B,k I B J,k D S B,k B D M,k F J E,k A S E,k F G J,k I D J,k I O F,k F I K,k D T Q,k J I F,k F B R,k I L M,k D T D,k I O G,k D R D,k A F T,k B Q O,k G B O,k F Q D,k F Q G,k B M J,k E I E,k I A J,k G G O]),
  ([P O Q S,P J O Q,P E F J,N K Q S],[k A A A,k A A K,k F I J,k B J K,k A S E,k D S D]), ([N Q S T,P J K M,P J K Q,P E F J,P F J Q,P O R S,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D L T,k D R K,k A S B,k E K F,k F G E,k F G G,k F G M,k I G E,k I O F,k E A S,k J I K,k D T D,k E Q Q,k F I D,k D M Q,k K L K,k E B Q,k J D S,k G M E,k J M I,k K L G]),
  ([N A B D,P M O R,P O R S,P E F J,P J K Q,P F J Q],[k A A A,k A A B,k A A K,k A A O,k D R K,k F G M,k I G E,k J I M,k J I O,k D M Q,k D R O,k I B B,k F J E,k K L G,k K L L,k K L J]), ([N D F M,N F M Q,P D G I,N F M O,P D I O],[k A A M,k G O L,k G S D,k D O G]),
  ([P M Q S,P D G I,N F M O,P A B D,P E F J,P O R S,N I J M,P J K M,N J Q S,P Q S T,P E M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K A A,k B I E,k E M O,k F E E,k I M M,k B D O,k D I J,k D L T,k A M F,k A S B,k I B B,k J F I,k F T E,k G M B,k E D T,k B D M,k A K L,k A S A,k F J G,k F R D,k G M G,k B S I,k B Q S,k D A A,k K L O,k F S S,k G B G,k B O I,k B T Q,k A B J,k F Q M,k G Q B,k F T A,k F T B,k D T Q,k B R K,k F G J,k F I T,k D A I]), ([P D G I,P A B D,P M O R,P O R S,P E F J,N I J M,P J K M,N J Q S,P Q S T,P E M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B D O,k D I J,k D L T,k E D O,k F G E,k I B B,k B B D,k B D M,k A K L,k E E Q,k G M B,k F J E,k B D A,k G M G,k D F D,k K L Q,k B R S,k D S T,k D T M,k J I D,k A T B,k G M F,k D O S,k B T Q,k F G J,k G B G,k D Q J,k E E O,k G O M])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P O R S,P J K Q,P E F J,P F J Q,P E K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A A,k K G R,k K L D,k B D O,k D K O,k E K G,k F G M,k I G E,k E D D,k K L M,k B D M,k A R B,k J I O,k E D O,k D R O,k J M I,k A O Q,k F G E,k I B B,k F J E,k K L L,k F I O,k K L R,k B R O,k D F Q,k F O Q,k F F K,k F F M,k D T L,k D G L,k E M L,k F R B,k A D K]), ([N D G I,N J Q R,P E F J,P L O R,N K Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k K G R,k D F O,k D S E,k D I J,k A K R,k B R O,k D F T,k E A M,k E K G,k E T D,k A K Q,k J E D,k J E K,k I J K,k F F J,k B M R,k F O Q,k E I B,k B M L,k G G K]),
  ([P J K M,P E F M,N A B D,N K Q R,N J Q R,P L O R,P G I K,P Q R T,P G O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K A A,k K G R,k K I Q,k B B A,k D S E,k D R K,k A S B,k B K M,k A O Q,k B L T,k F G E,k F G F,k K L T,k I G E,k J I A,k E Q O,k F B S,k F I B,k G M E,k G M F,k A F T,k J D S,k B F A,k G B O,k B Q Q,k E A A,k B M K,k F Q D,k F G Q,k G E K,k I A G]), ([N I L O,P D G O,P G I K,P Q S T,P E F J,P J K Q,P G O R,P K M O,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K G R,k B B A,k D I J,k D R K,k A A F,k E T D,k B Q Q,k D M S,k G K I,k D M M,k E B D,k F Q D,k J J I,k B M A,k E O G,k F G Q,k E R I,k B E D,k I A G,k A J Q,k G T Q,k D T J,k G G L,k D E F,k I L E,k E I E,k B M S,k F R L,k I B M,k F B K]),
  ([P I L O,P G I K,P D G I,P E F J,P L O R,N K Q R],[k A A A,k A A J,k A A K,k K G R,k J E O,k J E D,k E B B,k G S Q,k I J K,k E Q T]), ([P D G O,P G I K,N K Q R,N J Q R,P L O R,N A B D,P Q R T,P G O R],[k A A A,k A A B,k A A K,k A A O,k K K F,k D S E,k D R K,k K L T,k F G M,k K M D,k D M S,k J J F,k K M B,k D R O,k I B B,k K M A]),
  ([P G I K,N A B D,N K Q R,N J Q R,P L O R,P Q R T,P G O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k K B K,k K K F,k K M E,k B B A,k D S E,k D I J,k A A F,k K L T,k B M K,k G K I,k E T D,k D M M,k E B D,k A K L,k K M D,k G B O,k G D D,k A E G,k G B E,k E S F,k E G I,k E R I,k B O A,k A J Q,k K M A,k D E F,k D O Q,k I B M,k F B K]), ([P B D G,P F I L,P L O R,P E M Q,P E F J,P D G I,N B E F],[k A A A,k A A B,k A A G,k A A M,k A A O,k K A A,k K G R,k G B E,k D L T,k D R K,k A A F,k E D D,k G B O,k D M M,k E B D,k A F R,k I B I,k I B M,k A F T,k F B K,k F B S,k D R O,k J I A,k F A L]),
  ([N I L O,P A G I,P L O R,P E F J,P J K Q,P G O R,N A B D,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K G R,k D I J,k D L T,k D R K,k A A F,k A R L,k A S I,k E T D,k F G L,k F G M,k I G E,k D M S,k E D D,k F Q D,k G K I,k D M M,k E B D,k J J B,k J J F,k J J I,k F I L,k B M A,k F G Q,k K M F,k E R I,k B E F,k A J Q,k D T J,k D E F,k K M G,k B M K,k G T Q,k I A G,k I L E,k A E T,k G G L,k A E S,k E I E,k B M S,k F Q G,k I B I,k I B M,k A F Q,k A F T,k F B K,k F B S,k D M K,k J I A,k F F S]), ([N A B D,N J Q R,P Q R T,P L O R,P G O R,N K Q R],[k A A A,k A A B,k K B K,k K K F,k K M F,k D S E,k B D O,k D L T,k K L T,k B D M,k B Q O,k F Q L,k K M I,k J E D,k J E K,k K B M]),
  ([P I L O,P D G I,P A D E,P Q R T,N J Q R,P L O R],[k A A A,k J E K,k J E D,k K B M]), ([P J K M,P L O R,P I L Q,P A B D,P Q S T,P E M Q,N I J M,P E F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k D R K,k E D O,k A S B,k F G E,k I B B,k I B J,k B K M,k G M B,k J I A,k J M G,k F I B]),
  ([N D F J,P A B D,N I L O,P K M O,N F K M,N D E K,N A E F,P F K Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k K A A,k D I J,k D L T,k A A F,k B T R,k A J Q,k D M M,k E B D,k G B G,k D E F,k E E L,k K F Q,k G L R,k E M E,k B S E,k A D J,k F R D]), ([P F K Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A A,k K G R,k K K F,k D A G,k D L T,k D R K,k D R M,k A A F,k A S F,k B L T,k A M D,k D M M,k E B D,k A M M,k F I M,k F J A,k A M O,k B I L,k D S E,k D M T,k E K G,k F G M,k I G E,k K L S,k D R J,k E B E,k E B R,k K L T,k K M J,k A A S,k E D J,k E D O,k A A R,k G M E,k K M K,k D M S,k J J F,k K M L,k D R O,k F I R,k K M M,k A K E,k G S K,k A K D,k E E A,k E F D,k I J T,k A E R,k G L J,k B S E]),
  ([P D I L,P G O R,P E F J,P F G O,N I J M,P M R S,P E M Q,P K Q R,P A D E,P K S T,N E K M],[k A A G,k A A M,k A A O,k K B K,k K G R,k A A F,k E D D,k D M M,k G L D,k G L J,k E J E,k E J F,k I K K,k I K Q,k I R J,k D S S,k I F K]), ([P G O R,N J Q R,P E M Q,P A B D,N I L O,N E K M,P Q S T,P D F J,P Q R T,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k K G R,k K K F,k K M O,k D A G,k D I J,k D L T,k A A F,k A A S,k A K E,k A R L,k E E J,k B L T,k G K I,k I O S,k D M M,k A A R,k A J R,k B R B,k J E J,k I R R,k I S D,k E B L,k F F B,k B J O,k J F K,k B J Q,k I R E,k K M Q,k B S E,k A E J,k A E K,k F R D,k F R M,k A G G,k G D T,k G K S,k E I R,k E G O,k E M B,k I K Q,k I R J,k D S S,k G J I])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P O R S,P E M Q,N I L O,N E K M,P A B D,P Q S T,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k B D O,k D I J,k D R K,k A A F,k D M Q,k D M M,k D S L,k J I M,k B J S,k F G M,k B J Q,k J D M,k F G S,k J K J,k J G E,k E M O,k I M F,k D D I,k E D M,k F T F,k G L J,k F R D,k B S E]), ([P E M Q,P Q S T,P A B D,N I L O,N I J M,N E K M,P Q R T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k K G R,k K K F,k K M O,k D I J,k D L T,k D R K,k A A F,k A A S,k E E J,k D M S,k B L T,k K M S,k G K I,k D M M,k A A R,k J J I,k D R J,k B R B,k F E T,k K M R,k I S D,k J E B,k B J O,k E B L,k B J Q,k F F A,k K M Q,k J F F,k B S E,k I R G,k A E K,k F R D,k G Q K,k E M D]),
  ([P G O R,P M O T,P E F J,N I L O,P Q S T,N B D F,P K M O,N I J Q,P D G L,N L M Q,P D F L,N F M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K B K,k D L T,k F G D,k B D J,k G K I,k B D S,k D R Q,k B R B,k I O R,k I S M,k G K T,k K F D]), ([N D I L,P Q S T,P E F J,N I L O,P K M O,N B D F,N I J Q,N E M Q,P A B D,P D J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K G R,k B S E,k D J B,k D J D,k B D O,k D A G,k D I J,k D L T,k A A F,k I G E,k B B J,k D F T,k E D D,k A E K,k A E R,k A I R,k F R D,k D J A,k D S L,k B B I,k E E Q,k G O Q,k E F E,k E F F,k E F G,k A I B,k J D M,k B R T,k A R R,k J E B,k J F F,k J F Q,k B R L,k B K D,k D D F,k B K G,k A M B,k A M R,k K O A,k D R J,k E O I,k J G E,k G A B,k D D I]),
  ([P O R S,N E M Q,P I O Q,N B D I,P A B D,N J K S,P M O R,P K M O],[k A A A,k A A J,k E O I,k J F E,k F T J,k B S I,k G R G]), ([P Q S T,N E K M,P K M O,P A B D,N I L O,P Q R T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k D I J,k D L T,k D R K,k A A F,k A A S,k A K E,k E E J,k F E M,k G K K,k B B J,k D F T,k D M Q,k D M S,k B L T,k A I R,k G K I,k I O S,k D M M,k E B D,k A A R,k A K D,k B D S,k D R Q,k B B I,k D O G,k E E Q,k J J I,k D D B,k B R B,k B R D,k K M T,k B R T,k F E T,k A Q I,k I G E,k I G K,k K O B,k J E B,k D S E,k D S G,k E F A,k G L D,k G L J,k B K D,k E B L,k B J Q,k I G A,k A B T,k E D L,k E D M,k F F A,k D S R,k E K B,k I K K,k I M B,k K O D,k J A O,k D R J,k B D I,k I R J,k K F D,k G T F,k D S S]),
  ([P D I L,P G O R,P F G O,P J L Q,P J Q S,P E F J,P A B D,N E K M],[k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k K G R,k A A F,k E D D,k D M M,k G L J,k E D L,k I K E,k I K F,k J G F,k I R R,k D M T,k I K M,k G Q O]), ([N O R S,N E K M,P A B D,P Q R T,N I L O,P D F J,N Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k B L O,k B D O,k D A G,k D I J,k D L T,k A A F,k A K E,k E E J,k B L G,k D R J,k I B O,k G K I,k I O S,k D M M,k D S L,k A K D,k D R I,k D R O,k B R B,k D T I,k I B Q,k I O K,k K O F,k B S E,k G O R,k A E K,k A E R,k F R D,k G M M,k G O Q,k E F F,k E F I,k I R D,k A R R,k J F F,k J E T,k B R L,k I R G,k D L Q,k G Q K,k I A K,k E M D]),
  ([P B D I,P O R S,P L O R,N A K M,P A B D,P D J K],[k A A A,k A A B,k A A G,k K B K,k B D O,k D A G,k D I J,k A A F,k A E R,k F R D,k D S L,k E F F,k G A B,k J G E,k D D I]), ([N E K M,P K M O,P A B D,P Q R T,N I L O,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K O E,k D R K,k A A F,k A K E,k F E M,k B B J,k D M Q,k D M S,k B L T,k D L J,k K O G,k D M M,k A K D,k B D S,k D O G,k J J I,k F E S,k F E T,k J D M,k J E B,k E B K,k B K D,k E O I,k K O I,k B S E,k G L D,k G L J,k E D L,k I K E,k I K J,k K O D,k D S S,k I K Q]),
  ([P K M O,P D F J,P Q R T,P A B D,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A A,k K B K,k K G R,k K M O,k K O J,k D L T,k D R K,k A A F,k A K E,k A R L,k E E J,k F E M,k B B J,k B T R,k D M Q,k D M S,k B L T,k G K I,k D M M,k E B D,k A K D,k A J R,k B D S,k D R Q,k D R T,k B B I,k J J I,k B R B,k E M E,k I G B,k F L A,k I L T,k F E T,k A D J,k F R T,k F S A,k D S S,k E E E,k J E B,k F R E,k B S E,k B K D,k E B L,k B O K,k F K T,k I J T,k D R J,k A J D,k I S D,k G S L,k G S S,k I M R,k I R J,k D Q M,k E E G,k G D I,k I A T]), ([P D F J,N I L O,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K B K,k K G R,k K K F,k K O K,k D A G,k D L T,k D R L,k A K E,k B L T,k D R O,k G K I,k A K D,k F E Q,k G M B,k I B O,k J L R,k E F B,k J I L,k E D R,k E D I,k I G E,k A E R,k D M T,k D S E,k B S E,k I L B,k G Q T]),
  ([P J K M,P D I L,P Q R T,P A B D,P B D F,P F J M],[k A A A,k A A B,k A A K,k A A O,k K G R,k K I Q,k K M O,k A S A,k D R L,k B L T,k F G G,k E E K,k J I L,k G R O,k D M T]), ([P D I L,N E M Q,P A B D,N D F J,P Q R T,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K G R,k K K F,k B D O,k A A F,k B L T,k D M M,k D S L,k E B D,k G L M,k I G G,k K O M,k B D S,k D R O,k D R Q,k D S S,k I G L,k E O J,k J K F,k I B Q,k F T J,k F G S,k D E O,k G R F,k J G F,k D M T]),
  ([P F J M,P K M Q,N I J M,P E F J,P A E F,N E M Q],[k A A M,k K G R,k E K L,k G A A,k E D D,k D S S,k E O J]), ([N E K M,N E M Q,P D G L,N D F J,N B D G,P Q R T,P L O R,P B D I,P A B D,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A O,k K G R,k K K F,k K M O,k D I J,k A A F,k B L T,k I B O,k E E R,k D M M,k D R Q,k I B M,k I Q I,k F Q A,k E K J,k K O Q,k D E S,k G L L,k J G J,k D Q M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N E M Q,N I L O,P Q R T,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k K G R,k K K F,k K O L,k D I J,k D L T,k D R L,k A A F,k B B J,k B T R,k D F T,k D M Q,k B L T,k I G E,k A J Q,k E B D,k B B I,k G B G,k E E Q,k D S E,k D E F,k K O O,k B R T,k B S E,k F R D,k K O R,k A D J,k I G L,k E M G,k D R O,k E K F,k E L Q,k F Q A,k J I L,k I F F,k D J E]), ([P M Q R,P F J M,P A B D,P Q R T,N I L O,P E K M],[k A A A,k A A B,k A A O,k K A A,k K O L,k K O S,k F L B,k D I J,k D L T,k B T R,k A O M,k E M M,k D R Q,k G B G,k A D K,k K O M,k F R D,k B S E]),
  ([P F J M,P E K M,P Q R T,N I L O,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K K F,k K M O,k K O L,k K O T,k D I J,k D L T,k D R K,k A A F,k B B J,k B T R,k D F T,k D M Q,k A J Q,k D M M,k E B D,k B B I,k G B G,k E E Q,k J I A,k D E F,k B R T,k A T O,k F G E,k I Q I,k D R O,k D Q M,k E M E,k G L Q,k F R S]), ([P E K M,N I L O,P Q R T,P A B D],[k A A A,k A A B,k A A G,k A A M,k A A O,k K A A,k K O L,k K Q A,k D I J,k A A F,k A O M,k D E R,k D M M,k E B D,k G L M,k E L S,k B S E,k F R D]),
  ([N F J M,N I L O,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A O,k K G R,k K K F,k K M O,k K O L,k K Q B,k D I J,k D L T,k A A F,k B B J,k D F T,k B L T,k D E S,k A J Q,k D M M,k B B I,k E E Q,k D E F,k G L M,k B R T,k I B M,k I Q I,k B S E,k G L L,k F Q A,k D Q M,k E K J,k J G J]), ([P M Q R,N I L O,P A B D,P F I L,N E K M,P E F M,P E M Q],[k A A J,k A A M,k K G R,k E D D,k E M L,k I K Q,k A D G,k E D L,k K F Q]),
  ([N I L O,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K F,k K M O,k K O L,k K O S,k K Q B,k K Q D,k D I J,k D L T,k A A F,k B B J,k D F T,k D J S,k A M K,k A J Q,k D M M,k B B I,k E E Q,k I B R,k D E F,k B R T,k I Q I,k K Q E,k D Q M,k D S S,k G L I,k I F K,k E D J]), ([P F J M,P J M Q,N F K Q,P A B D,P E F J,N E K M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K A A,k K G R,k A T D,k K J G,k F I B,k I F K,k B D O,k D I J,k D K O,k A A F,k E D D,k A S G,k E D J,k A R Q,k D S L,k E B D,k D S E,k G L F,k I B Q,k I Q K,k E M G,k B R E,k A D J,k F R S,k F R B,k F R D,k B R O,k B S F,k G L G,k G R Q,k D O E]),
  ([P J K Q,N F K Q],[k A A K,k A S G,k A S I]), ([N M O R,N E J M,N E K Q,N B E F,N D F M,N I M O,N G M O],[k A A M,k A A O,k K B K,k D F I,k D O D,k D I I,k D R E,k G L A,k I F M,k B R O,k G D J]),
  ([P J K S,N F K S],[k A A K,k A S K,k A S L]), ([P M O R,P D I O,N E K O,P A B D,N I J M,P E F J,N E K Q,P B D F,P O R S,N F K S,P K M O],[k A A G,k A A K,k A A L,k A A M,k A A O,k K G R,k J A R,k K Q K,k E O I,k E E J,k E D D,k D B I,k J G I,k F T K,k D E R,k G A A,k I F K,k D S S,k F J F,k G S D,k K L O,k D O G,k B R O,k I D F,k F O Q]),
  ([N M O R,N E K Q,N B E F,N I M O,N G M O,N D F J,P E F J,N I J M],[k A A M,k D S O,k D R E,k F G T,k I G A,k A K I,k K Q J]), ([P J K S,P B D F,N E K M,P D I M,P Q R T,P A B D],[k A A A,k A A G,k A A K,k A A L,k A A O,k K Q K,k K K F,k K M O,k E E M,k E K J,k F G S,k I B O,k A I G,k G R Q,k D R Q,k J K F,k D O E,k G L G,k I B K,k B R O,k F O Q]),
  ([P F K S,P D I O,N E K M,N F K Q,P A B D,P K S T,P B D F,P E F K],[k A A A,k A A G,k A A L,k A A M,k A A O,k K Q I,k E E M,k E L A,k A A F,k A I G,k G R R,k E B D,k D O G,k J D Q,k B B L,k G L G,k I B K,k B R O,k F O Q]), ([P A E K,P D I O,P A B D,N I J M,P E F J,N F K S,P B D F,P O R S,P K M O,N I M O,N G M O,P K Q R],[k A A J,k A A K,k A A M,k K G R,k A A S,k E E J,k B J I,k E D D,k E F J,k E M F,k E M G,k K Q L,k K Q M])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P B D F,N B D I,N E K M,P A B D,P Q R T],[k A A A,k A A G,k A A K,k A A M,k A A O,k K A A,k K G R,k A E I,k K K F,k K M O,k K Q F,k A A F,k A M D,k I B O,k K Q I,k E B D,k B D S,k D R O,k D R Q,k D S E,k J D O,k J D Q,k B I O,k B K M,k B S F,k B T I,k A T S,k E B R,k K Q O,k A R E,k D S K,k J F E,k I Q F,k B S I,k K Q Q,k K Q R,k A D F,k F R S,k G R R,k D O G,k B B K,k G O I,k I B K,k B R O,k F O Q]), ([P G I M,N J K S,P A B D,N B D I,P Q R T,N E K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K Q F,k K Q S,k D M F,k B D O,k I B K,k A A F,k B L T,k I B O,k K Q I,k G K I,k B O L,k D A J,k D S L,k E B D,k B D S,k D R O,k D S E,k J D O,k A E G,k I B Q,k B K M,k D Q R,k B R O,k B R E,k E B R,k G L A,k G L G,k J F E,k A B T,k E D J,k E D L,k B S I,k E K B,k I G A,k D S O,k I O B,k E O I,k I K O,k G T F,k F T J,k D S S,k G O B,k I K Q,k D O G,k G R G]),
  ([N J K S,N B D I,N E K M,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K B K,k K G R,k K K F,k K M O,k K Q F,k K Q S,k K Q T,k D M F,k B D O,k A A F,k B L T,k I B O,k K Q I,k B B E,k G K I,k D S L,k E B D,k D R O,k J D O,k B R A,k I B Q,k J D Q,k B K M,k D Q R,k B R E,k B B L,k D O D,k E B R,k D O G,k J G I,k K O D,k I O B,k G L F,k K Q G,k E D L,k D Q F,k I K Q]), ([N B D I,N E K M,P Q R T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k K K F,k K M O,k K Q S,k K R A,k B D O,k D L T,k A A F,k I B O,k K Q I,k F G S,k I K E,k G K I,k D S L,k E B D,k D R Q,k D S E,k E D L,k A E G,k I B Q,k J D Q,k J K F,k B R O,k B R E,k B S F,k G L G,k I A S,k D O E,k E E G,k G R A,k I M R]),
  ([P J K S,N E K M,P Q R T,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k K K F,k K M O,k K Q F,k K R B,k D A G,k D R L,k A A F,k A R L,k E K J,k F G S,k I B O,k K Q I,k A E R,k A T F,k B F E,k E B D,k F Q A,k D R Q,k D S G,k E F F,k J D M,k J D Q,k J K F,k B J Q,k A K D,k E B K,k A J S,k B R I,k D E I,k K Q O,k F G B,k D J G]), ([P B D F,N E K Q,P B D I,P A B D,P E F J,N I M O,N J K S,P O R S,P K M O,N I J M],[k A A A,k A A G,k A A J,k A A K,k A A M,k K G R,k D K T,k J F E,k A A S,k A M F,k E E J,k I F J,k E A B,k E D D,k E E I,k E F J,k D S E,k D E I,k D E K,k F J A,k A R E,k I Q F,k K Q M,k E O I,k J G I,k F T M,k D E R,k A L L,k G A A,k D J J,k F Q A,k I F I]),
  ([N E K M,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k K A A,k K B K,k K G R,k K K F,k K M O,k K Q F,k K R B,k K R D,k D I J,k D L T,k A A F,k B L T,k I B O,k K Q I,k E E R,k F R D,k G K I,k E B D,k D R O,k D S E,k J D O,k A D J,k J D Q,k B K M,k D Q R,k E M G,k E B R,k K R E,k A E K,k B R A,k I M T,k A K B,k G K S,k A K A,k E L S,k F T M,k D S O,k E O I]), ([P B D I,N I O R,P O R S,P A B D,P E F J,P E K M,P K Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k K A A,k K B K,k K G R,k A B A,k D A G,k D I J,k A A F,k A R L,k E D D,k A E R,k F Q K,k E E S,k F R D,k E B D,k D T D,k A D J,k A B S,k E M E,k E M G,k D R O,k I F L,k E F B,k E K F,k A K D,k F Q A,k A D B,k A J S,k A A T,k D E K,k E I G,k I F I,k G G A,k D J J]),
  ([N E K Q,P D I O,P E F J,P A B D,P E K M,P K O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A Q J,k A Q K,k E D I,k D R Q,k G R B,k E K F,k D O G,k G M S,k I D F,k B R O,k F O Q]), ([P B D G,P J K M,N A E J,P A B D,N A E F],[k A A A,k A A B,k A A G,k F R B,k F O Q,k D K O,k D G L,k A R B,k F F M]),
  ([P G I O,N D F J,P B G J,P F K M,P A B D,P M O R,P O R S,P D G I,N F K O,N D E M],[k A A A,k A A B,k A A O,k G O I,k G O B,k D L T,k E E K,k E M K,k G B G,k F T B,k B O I,k F Q M]), ([N K M O,P D I O,N F K Q,P A B D,N I O R,P O R S,N D E M,N A E J,N A E F,P E M T,N J K O],[k A A A,k A A B,k A A K,k A A M,k A A O,k J M I,k B F L,k D M B,k D R O,k D S A,k D S O,k B B B,k A S B,k G M B,k K R J,k A T S,k A S A,k B R O,k B R Q,k G M G,k D A A,k K R K,k B T T,k D O G,k G B G,k G R R,k E E K]),
  ([N I O R,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A A,k K G R,k K K F,k K M O,k K R F,k D L T,k A A F,k A A S,k B L T,k E A G,k A M D,k K Q I,k E B D,k D S E,k J D Q,k B J I,k K R G,k B J J,k F G K,k B S I,k K R I,k A Q O,k E M G,k I L B,k I L L,k I M J,k A Q M,k A D F,k A D J,k E D R,k E E B,k E I B,k J L J,k F R G,k K R L,k B F M,k F K T,k D L A,k D O D,k D S O,k A R E,k F G T,k G I A,k G T B,k I Q F,k D A F,k D I I,k A L E,k F R B,k B R O,k G L K,k G L T,k F S D,k F S A,k G D G,k B O I,k A B I,k F S L,k F S B,k G S M,k A G J,k B T M]), ([P A B D,P Q R T],[k A A A,k A A G,k A A J,k A A K,k A A M,k K G R,k K K F,k K M O,k K Q F,k K R F,k K R M,k A A F,k K Q I,k B F K,k E B D,k D S E,k D S G,k J D O,k B K M,k E B R,k J F E,k E K J,k F G S,k I K R,k B J Q,k E D R,k E B Q,k J M I,k F K S,k J F G,k D R O,k A S B,k F G G,k F I I,k J J A]),
  ([P I O Q,N D E M,N A B D,P O R S,P E F J,P J K M,N J M S,N I J M,N F K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k D I S,k J F G,k J F I,k K Q I,k D R K,k I Q A,k E T B,k F G G,k G M B,k A I R,k B F J,k D S E,k D G I,k J I K,k A J Q,k D D F,k B J I,k D M Q,k D E K,k A O L,k J D O,k D Q R,k E B Q,k K L I,k A Q S,k I G D,k G O D,k G B E,k B M J]), ([P D G I,P G I O,P F K M,P M O R,P O R S,P B D F,N F K O,N D E M],[k G O I,k G O B,k G E E,k F B R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P E M O,P A D G,P B F K,P J K M,P B G J,P M O R,P O R S],[k A A B,k A A K,k E M K,k F B R,k A S B,k G E L,k G E O,k A S A,k D G L,k F S T,k F Q I]), ([N D E M,P M S T,P E F J,P O R S,P J K M,P M O R,N A B D,N I J M,N F K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k K G R,k K Q I,k D K O,k A M F,k A S B,k E T B,k G M B,k E D D,k B F O,k D S E,k A R B,k A S A,k F I A,k F I I,k B M D,k D S S,k B J I,k B E M,k K R Q,k F I T,k D T D,k D J J,k D O G,k I Q D,k K R R,k A K R,k B O T,k A K Q,k B M L,k G G B,k G G D,k K R S,k G F T,k I D I,k F B S,k B M R,k I G I,k E G G,k E I A,k D F A,k G F R,k I K T]),
  ([N D G I,N E J O,P B D I,P J K M,N B E F,N F K Q,N E M Q,N I O R,N I Q R],[k A A G,k A A M,k K A A,k D G I,k I D E,k I Q A,k B M R,k D J J,k E G G,k G F R]), ([N K M O,P O R S,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K R O,k D R O,k D I J,k D L T,k D R K,k E A O,k B L T,k K Q I,k A S B,k E T B,k F G G,k G K I,k B F O,k D S E,k J D Q,k F G T,k J I K,k B M A,k D S S,k J J A,k B E K,k D S O,k D M Q,k E R G,k F I I,k D T D,k K R T,k J D O,k A J Q,k J F I,k J F J,k E Q O,k E Q S,k D Q R,k D E K,k I G I,k I L B,k D F A,k G O F,k G O G,k I K T,k B M J,k B M L,k K S A,k G B E,k G M R,k I F I,k D O G]),
  ([N F J M,N B E I,P O R S,N J K Q,P E J M,N B K M,N A K M,P M Q T,P B D F,N O Q S,N I O R,P F G O,N J M Q,P I O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k B L I,k D E S,k I O O,k D K R,k D S E,k B D O,k G B F,k A A F,k E R K,k G D B,k B T J,k D E K,k B J I,k D M M,k D S L,k F B M,k A E I,k A F F,k G B M,k F B L,k G F G,k F T Q,k G F M,k B M R,k B O D,k F O S,k D D I,k B O O,k J G E,k I D G,k D J B,k D Q R,k I F T]), ([P J K S,P D G I,N I J M,P Q R T,P K M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K K F,k K M O,k K R O,k D I J,k D L T,k A A F,k E T F,k F G S,k K Q I,k G K I,k D M M,k E B D,k J K F,k D S G,k B M A,k J D M,k J D Q,k D S S,k B J Q,k E R K,k D Q M,k E B K,k A J Q,k F I D,k D E I,k G L K,k G L L,k D O E,k B M J,k F G B,k G B E]),
  ([N F J M,N D F J,N J K S,P O R S,P D G I,N I M O],[k D E R,k G L K,k J G I,k D O D]), ([P E K Q,N E K M,P D G I,P G L M,P Q R T],[k A A A,k A A B,k A A J,k K A A,k K G R,k K M O,k K R F,k D L T,k B L T,k K Q I,k D S E,k E Q J,k F B M,k G L I,k A F R,k B M J,k G B O]),
  ([N D F J,P D G I,P Q R T,P O R S,N I J M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K K F,k K M O,k K R O,k K S B,k B D O,k D I J,k A A F,k K Q I,k F G D,k A J Q,k D S L,k E B D,k D R Q,k J D Q,k K S E,k B E K,k D E I,k J F E,k K S F,k D T D,k A R E,k D E K,k F G T,k I Q F,k D S O,k F D R,k F K T,k G F J,k I B Q,k D E M,k J G E,k D M Q,k J D O,k D Q R,k B D E,k K S G,k I F L,k G O E,k G O F,k D O G,k B M J,k I F I,k G B E]), ([P F J M,P D F J,P K M O,N I J M,P B D F,P O R S,P E F J],[k E R M,k G F D,k D S O,k F D R]),
  ([N D G L,N J M O,P D F J,N F J M,P Q R T,P O R S,N J K S,N B K M,N A K M,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K B K,k K G R,k D L E,k K M O,k K R O,k A K O,k D I O,k D M F,k J F E,k B D O,k I O A,k A A F,k A S B,k D D K,k B L T,k K Q I,k B M J,k A I R,k G K I,k D O G,k D I A,k D S L,k D R O,k D S E,k G B O,k D D E,k F K T,k F T Q,k G F M,k K S G,k D D I,k J G E,k D I D,k D J B,k I O B,k I O D,k B O O,k D A M,k F R Q,k I F I,k E I R,k D E K,k G J B,k F O S]), ([N I L O,P A G I,P B E K,P E J M,N B K M,P O R S,N J K Q,N F J M,N A K M,P B D F,P F G O,P I O Q,N J K S,P O R T],[k A A A,k A A B,k A A G,k A A O,k K B K,k D I L,k D M D,k D S K,k J F D,k J F E,k B D O,k A A F,k D M Q,k A I R,k D M M,k D S L,k J G E,k D D B,k J D M,k D D I,k G F L,k J K J,k J K K,k G F M,k K S D,k F Q G,k I K J,k E G O]),
  ([P M O R,N F J M,P O R S,N J K S,P D F J,P Q R T,P D G I,P K M O],[k A A A,k A A G,k A A K,k A A M,k K B K,k J G I,k K M O,k K R O,k E O I,k F D R,k D M F,k J F E,k A S T,k D D K,k I O A,k K Q I,k K S K,k G K I,k A S S,k B B O,k B Q R,k D O G,k D O J,k B M A,k B B M,k G D B,k D E B,k K S L,k J D O,k D L M,k D Q R,k B A D,k I O B,k G F E,k A J J]), ([P D G I,P O R S,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k K B K,k K G R,k K K F,k K M O,k K R O,k K S B,k K S I,k D L T,k A A F,k B L T,k K Q I,k F G D,k G K I,k E B D,k D S E,k D R Q,k B M A,k J D Q,k K S E,k G D B,k K S J,k F B M,k K S M,k D L E,k D O D,k I G A,k G L A]),
  ([N E J M,P E F M,P G L R,N M O R,P K Q R,P A D G,P D G M,P O R S,N I M O,P F G O,N J K S],[k A A L,k A A M,k K A A,k K G R,k F S O,k K A R,k E A B,k E D D,k A D J,k D A J,k E M G,k I S I,k I F M]), ([N J K S,N F J M,P Q R T,P O R S,N A E F,N D G I],[k A A A,k A A G,k A A K,k A A M,k A A O,k K G R,k K M O,k K R O,k D F O,k J F E,k A J E,k A A F,k A K R,k B O T,k D G B,k B L T,k K Q I,k B B B,k D G I,k D E K,k E B D,k A K Q,k J E T,k D S E,k A L B,k A R I,k I O A,k I Q A,k J D Q,k B M L,k D I F,k B M M,k J G G,k J G I,k A R S,k E S M,k E A F,k D J F,k A R E,k G E B,k I Q F,k D I I,k A L E,k F S M,k K S Q,k F B E,k I G A,k F Q E,k G B Q,k E M G,k I L L,k F S B,k E I E,k B O F,k F S J,k I S I,k G G T])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N F J M,P K M O,P Q R T,P O R S,N A E F,N D G I],[k A A A,k A A G,k A A K,k A A M,k A A O,k K A A,k K K F,k K M O,k K R O,k K S R,k A J E,k A A F,k A S B,k A K R,k D F T,k K Q I,k E T F,k F G S,k B M B,k E B D,k D R Q,k A K Q,k D S G,k J D O,k E R K,k J D Q,k J K F,k B M L,k B J Q,k D E R,k D G F,k E B Q,k I O T,k F K L,k D J G,k I B F,k G D L,k B M R,k E G J]), ([N K S T,P F J M,N I J M,P Q R T,P K M Q],[k A A A,k A A G,k A A O,k K K F,k K M O,k J K F,k A A F,k K Q I,k D S S,k D M M,k D S G,k F I D,k J D M,k B J Q,k E B K]),
  ([P O R S,N A E F,P Q R T,N I J M],[k A A A,k A A G,k A A K,k A A M,k A A O,k K J J,k K M O,k K R O,k K S B,k K S O,k A A F,k K Q I,k F G D,k A J E,k A K R,k K S S,k E B D,k D S E,k D R Q,k B M B,k A K Q,k A M K,k F G T,k J D Q,k K S T,k K S J,k B M L,k A M J,k B E M,k D S O,k D G F,k F G S,k D T D,k E O I,k F D R,k F K T,k J F E,k G F J,k I B K,k D G I,k B M R,k I Q A,k F T Q,k D J J,k A L L,k G F R,k G D R,k E G L,k E G O,k I F L,k I K L,k D F A]), ([N B E J,P K M Q,P Q R T,N I J M,P G O R,P K S T,N D F J,N J M R,P A G I,P D G I],[k A A A,k A A K,k K G R,k K K F,k K R O,k B E R,k D M J,k K S I,k B L T,k F G E,k D T J,k F Q D,k F Q G,k G B O,k E D A,k D R O,k B M K,k G T Q,k I A I,k I K G,k E G O,k G D S,k F L A,k I J T,k D S S,k E I B,k G G M]),
  ([P K M Q,P K S T,P Q R T,N I J M,P F I L,P G O R,P F J M,N D F J,P A G I,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K A A,k K B K,k K G R,k K K F,k K M O,k D I J,k A A F,k B K A,k B L T,k A M K,k F G E,k K Q I,k A I R,k D M M,k E B D,k F G R,k A M J,k D R O,k D S E,k A I O,k J E B,k E B L,k F I F,k K T B,k A F R,k F B K,k F B M,k I B M,k I F K,k A L Q,k D S S,k E O J,k F D S,k F T Q,k G F J,k B M R]), ([P B E J,P I L Q,P F I L,N B E F,P K Q R,P J K M],[k A A M,k K A A,k K G R,k A F R,k E G G,k E D D,k B M S,k F B M,k I F F]),
  ([P K S T,P F J M,N D F J,P A G I,P D G I,P F I L,P Q R T,N I J M,P G O R],[k A A A,k A A B,k A A K,k A A M,k A A O,k K G R,k K K F,k K M O,k K R O,k K T D,k D L T,k D R L,k B D J,k B K A,k B L T,k F G S,k K Q I,k B M D,k D R Q,k F G R,k D S E,k A S A,k B F T,k B G A,k E T B,k B E F,k D T B,k J I L,k D T J,k D M T,k K T E,k F Q G,k G B O,k B M K,k G R M,k G T Q,k G E E,k I K S,k E I A]), ([P F J M,P F I L,P A G I,P D G I,P Q R T,N I J M,N D F J,P G O R],[k A A A,k A A B,k A A K,k A A M,k A A O,k K K F,k K M O,k K R O,k K T F,k D L T,k D R L,k B D J,k K Q I,k B M D,k D S K,k K S T,k J K E,k D S E,k E T F,k I K R,k D R Q,k D M T,k A S A,k F G G,k K T E,k J J A,k F Q G,k G B O,k E I A,k B M K,k G E E,k G R M]),
  ([N D F J,N A E F,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K G R,k K J J,k K M O,k K R O,k K T A,k D I J,k A A F,k B L T,k K Q I,k D R J,k E A G,k E B R,k A J Q,k D M M,k B F K,k B K M,k J D M,k I Q A,k J D O,k B B I,k B Q Q,k D E F,k D F T,k K T G,k A K I,k A S B,k D E S,k G L M,k A I J,k D R Q,k A L K,k K S E,k A L J,k J G J,k B M Q,k D D T,k D Q M,k G L L,k A E Q,k B Q A,k K M G,k F Q B,k E S T]), ([P F G O,N F J M,N A E F,N I L O,N G L O,N L M Q,P B E J,P M R S,N J K S,P G O R,N E K Q,N F J L],[k A A A,k A A M,k A A O,k K B K,k K G R,k I R J,k J F B,k B D J,k D F T,k D M O,k E D D,k F B J,k I R E,k I O M,k G K S,k J G J,k D E F,k D Q M,k I B I,k G L B,k F Q B,k B Q A]),
  ([N F G O,P B E J,P K M Q,N J K S,N I L O,P K M O,N L M Q,N E K M,P D F J,P F G L],[k A A A,k A A G,k A A L,k A A M,k A A O,k K B K,k K G R,k D I O,k D M F,k A R G,k D A L,k D M O,k E D D,k A I R,k G K I,k D A O,k I B L,k D D B,k B O Q,k I B M,k D Q M,k D E F,k E O J,k F D S,k J G J,k G F L,k D D L,k F O S,k F T Q]), ([P F J M,P D F J,P Q R T,N I J M],[k A A A,k A A B,k A A G,k A A K,k K B K,k K G R,k K R O,k D L T,k B L T,k G K I,k B M A,k E R G,k E R O,k G F D,k D R Q,k D S S,k F D S]),
  ([P B E J,N A E F,N I L O,N G L O,N L M Q,N F J M,P M R S,N J K S,P G O R,N E K Q,N F J L,P K M Q,P K M O,N E K M,P D F J],[k A A A,k A A G,k K B K,k K T J,k D M F,k K T K,k G K I,k D E A]), ([N A E F,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K B K,k K G R,k K M O,k K R O,k K T A,k K T I,k B D O,k D K O,k D L T,k A A F,k B L T,k K Q I,k D R J,k E A G,k E B R,k K T L,k G K I,k D M M,k D S L,k E B D,k D S E,k B D J,k B F K,k B K M,k A S B,k B M A,k J D M,k A S O,k I Q A,k J D O,k D R O,k D R Q,k E R J,k E R K,k G D B,k B B I,k B Q Q,k D F T,k J E B,k D S K,k F B K,k F B M,k E B L,k K T M,k F Q G,k G B M,k G B O,k A B G,k E G O,k D E F,k B M K,k E I R,k I B M,k G Q M,k G I L,k B Q E,k I K M,k I R S]),
  ([P G O R,N B E J,N A B D,N L M Q,N J K S,N E K S,P M R S,P F G O,N F J M,N F J Q,N F K S],[k A A M,k K B K,k K G R,k I R J,k I R R,k J A M,k B D J,k E D D,k I K K,k E B R,k I O M,k I K M,k B K M,k J G J,k G Q Q,k D J Q,k B M Q,k G D M]), ([N B E J,P D F J,P Q R T,N I J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K R O,k K T L,k K T O,k D L T,k A A F,k A K E,k B L T,k A F I,k K Q I,k A B O,k A D D,k E K I,k E K J,k F Q F,k F R R,k F S E,k E K D,k G K I,k D M M,k E B D,k D S E,k D S K,k A F E,k B S K,k B M A,k J D M,k J E B,k J D Q,k E I R,k E M G,k E J R,k B S R,k G D B,k E B L,k G I L,k E G O,k K T Q,k D R J,k J F E,k K S O,k A K R,k D G I,k A K Q,k I F Q,k I O A,k B M L,k D J J,k E L S,k A L L,k G D L])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P O R S,P B E J,N F J M,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K R O,k K S O,k K T A,k D L T,k A A F,k B L T,k K Q I,k A K R,k B M G,k B O T,k D F T,k D G B,k A D D,k E K J,k F R R,k E K D,k E B D,k D S E,k J D O,k A B R,k J E T,k D A J,k D A K,k D A L,k J D Q,k E I R,k D I B,k D I F,k I Q F,k I O B,k E K A,k E L S,k J G I,k A I T,k D I I,k D D S,k K S Q,k G J F,k G D J,k F S I,k E F J]), ([P D F J,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K R O,k K T L,k K T O,k K T R,k D I J,k D L T,k A A F,k A K E,k B L T,k K Q I,k A S B,k A B O,k A D D,k E K I,k E K J,k F R R,k K T S,k A I R,k E K D,k G K I,k D M M,k E B D,k D S E,k D R O,k D S I,k J F F,k D R J,k E B R,k D A J,k D A L,k B M A,k J D M,k J E B,k E I R,k E I Q,k E J Q,k B D J,k J E D,k I R G,k I R J,k E B L,k I T B,k I O M,k D D B,k D F T,k G I K,k E M B,k J G J,k G F L,k D E F,k D Q M,k E K E,k G L B,k K B G]),
  ([N F J M,P B E J,N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K B K,k K G R,k K K F,k K M O,k K R O,k K T O,k K T S,k K T T,k D I J,k D L T,k A A F,k A S B,k B L T,k K Q I,k A D D,k E K I,k E K J,k F R R,k E B R,k E D A,k D E R,k D E S,k A I R,k A J Q,k E K D,k D M M,k E B D,k D R O,k B K M,k J E D,k E L T,k J G J,k D A J,k J D M,k E I Q,k D D B,k D E F,k D F T,k I Q E,k D Q M,k G F L,k E K E,k G L B,k K B G]), ([P F J M,N I J M,P E F J,N E K Q,P A E F],[k A A A,k A A K,k A A M,k K G R,k I F K,k G A A,k E K F,k E D D,k D S S,k D R Q,k E O J]),
  ([N I J M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K G R,k K K F,k K M O,k K R O,k K T O,k K T T,k D L T,k A A F,k B L T,k K Q I,k A D D,k E K I,k E K J,k F S E,k E K D,k D M M,k E B D,k D S E,k B E F,k D A K,k J D M,k J D Q,k E M G,k D T J,k I Q F,k L A B,k E K Q,k A K I,k D E R,k D E S,k L A A,k E L S,k J G J,k A F I,k D J Q,k K Q J,k G D M,k J G I,k B M Q,k E B R,k G T R]), ([N D G I,N J K S,P E F J,P M S T,P M Q T,N F K Q,P I J M,N A B D,N J K R],[k A A A,k A A G,k A A K,k A A M,k A A O,k K G R,k K Q I,k B D Q,k B D S,k B E F,k D F O,k D I M,k A J E,k A K R,k D F T,k E D D,k D S E,k J E A,k E T B,k B E E,k F F I,k B M B,k A K Q,k J E D,k J F F,k B J I,k B I T,k B M R,k E R G,k B M L,k E B R,k B F B,k G E I,k J F E,k B D T,k E G R,k E I A,k D T D,k K S A,k I G I,k I K T,k D F A]),
  ([N J K S,N A B D,P E F J,P J L Q,P M S T,P I J M,P M Q T,N F K Q,N J K R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k K G R,k K Q I,k L A E,k B D S,k B E F,k D I M,k D K E,k D M E,k A A F,k E D D,k D S E,k E T B,k D T J,k A I R,k E S A,k F E G,k F F I,k G M E,k E B D,k A I O,k B M J,k B M K,k B M A,k B M R,k E Q R,k E Q S,k E Q M,k E R G,k E G F,k I G F,k I K S,k I L B,k I D K,k D E M,k G T O,k G T Q,k D T D,k D R D,k D R J,k I F L,k J E T,k J G E,k G O F,k B S T,k D M Q,k D Q R,k I F T]), ([P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A O,k K G R,k K K F,k K M O,k K R O,k L A D,k B D O,k D I J,k D L T,k D R L,k A R L,k B L T,k K Q I,k B D Q,k B D S,k B B D,k F E G,k F F I,k I M S,k D S E,k I Q G,k E T B,k F G G,k B M A,k J J J,k J I Q,k B M R,k J I L,k J J A,k F G Q,k D M T,k D Q B,k L A F,k I K R,k E I A,k G E E,k G E I,k G R O,k B M L]),
  ([P E F J,P J K S,P I J M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K G R,k L A G,k B D S,k D L T,k D R K,k E T F,k I K R,k E D D,k E B O,k F G E,k F G G,k I B B,k F F I,k E A R,k B M R,k F J F,k I Q M,k D T G,k F I L,k A S I,k J D O,k B T R,k D M S,k G E M,k J I T,k E I A]), ([N E F J,N F M Q],[k A A A,k A A B,k A A L,k A A M,k A A O,k L A G,k D K O,k D L T,k D A R,k E B O,k G K G,k A R M,k D F T,k I R A]),
  ([P I J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A A,k K G R,k L A G,k B D S,k D I J,k D L T,k E D D,k B L K,k B L R,k E B O,k G K R,k F F I,k F L J,k B L L,k J T M,k D A J,k E A K,k F J F,k I Q M,k I Q T,k L A J,k D T G,k D Q T,k E T B,k L A I,k B M R,k D S K,k J E R,k J F F,k E G G,k B J G,k B T R,k D O L,k G E M,k G G G,k E I A,k I L A]), ([N J K S,P E F J],[k A A A,k A A G,k A A K,k A A M,k A A O,k K B K,k K G R,k L A G,k D M F,k D S K,k A A F,k E D D,k B L R,k E B O,k G K I,k D M M,k J F F,k B J R,k D O L,k F G O,k B E B,k J D M,k J D O,k D T G,k E B J,k B Q Q,k D F T,k F I L,k J G J,k F Q L,k G Q L,k G R I,k I O L,k I K M,k I L A,k A Q R,k E J F,k A Q Q,k G L F,k A Q T,k F L A,k J K T,k D R Q]),
  ([P J K M,P D G I,P E F J,P L O T],[k A A A,k A A B,k A A G,k A A K,k A A M,k K B K,k K G R,k L A G,k L A K,k L A L,k D L T,k D R K,k A S B,k F G G,k E D D,k I K R,k G K I,k J J B,k J I T,k F G L,k A R A,k F I I,k B E B,k J K T,k J F J,k D T G,k D O L,k F I L,k G R I]), ([N B D F,N E K M,N I M Q,N I L O,N A E F,P E K S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k L A G,k D L T,k B Q Q,k B T R,k D R G,k G K I,k F Q R,k G B G,k B M A,k B R B,k L A L,k E D L,k I O J,k E J M,k K F Q,k G L E,k B O R]),
  ([N I L O,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K B K,k K G R,k L A G,k L A L,k D I J,k D R K,k A A F,k D F T,k D M S,k E D D,k D R G,k E K J,k E T F,k I K E,k A I R,k B F D,k D M M,k J J B,k L A M,k D D D,k F G L,k D R Q,k B E B,k J D M,k D T G,k E B J,k F I L,k F K E,k F L A,k L A O,k E R K,k A J Q,k G R K,k D E F,k I B M,k G B E,k B M K,k E D L,k K F Q]), ([P E F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k K G R,k L A G,k L A Q,k D L T,k E D D,k E B O,k J D O,k A S I,k F G L,k F G O,k I F J,k F I L,k B J M,k K L S,k D T G,k D S J,k E B R,k I J K,k K L T,k E Q T,k G S O])
]
private def rs24 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K A A,k K B K,k K G R,k L A G,k L A R,k B D O,k D K O,k D L T,k E D D,k E B O,k D A R,k B D M,k G K G,k G K I,k I B A,k A R M,k D F Q,k D F T,k D G E,k A G R,k J D O,k J B K,k D B O,k F K I,k D T S,k I E B,k E L K,k F A G,k K I S,k B M R])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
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
  have he9 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p9.1⟩
  have he10 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p9.2⟩
  have he11 : EvalCl fn [P G I L] := ⟨P G I L, List.Mem.head _, p10⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1.main
