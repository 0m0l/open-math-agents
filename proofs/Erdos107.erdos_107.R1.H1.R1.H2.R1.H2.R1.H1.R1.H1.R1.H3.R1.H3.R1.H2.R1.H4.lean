import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (1228 original clauses, 264
learned clauses, 7499 unit-propagation hints, max 78 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [P O R S], [N I L Q,N F I K], [N I L Q], [N I L M]]

private def sp0 : List (OrigSpec) := [
  .m3F A B D E, .m3F A B E F, .m1F A B E I, .m3F A B E I, .m1T A B F I, .m1F A B L Q, .m3F A B L Q, .m3F A D E F,
  .m3T A D E F, .m1F A D E I, .m3T A D E I, .m1F A D F I, .m1T A D F J, .m1F A E F I, .m3F A E F I, .m1F A E G I,
  .m3F A E G I, .m3T A E I J, .m3F A E I Q, .m3F A E L Q, .m3T A F G J, .m3T A F I J, .m3F A F L Q, .m3F A I J L,
  .m2F A I L Q, .m3F A I L Q, .m1F B D E F, .m2F B D E F, .m3F B D E F, .m2F B D E G, .m2T B D E G, .m3F B D E G
]
private def sp1 : List (OrigSpec) := [
  .m1F B D E I, .m2F B D E J, .m3F B D E J, .m3F B D E Q, .m1T B D F G, .m1F B D F I, .m1T B D F I, .m2F B D F L,
  .m1F B D G I, .m3F B E F G, .m1F B E F I, .m1F B E F J, .m3F B E F L, .m1F B E G I, .m3F B E G I, .m1T B E I J,
  .m2F B E I J, .m3T B E I J, .m3F B E I Q, .m3F B E L Q, .m2F B F I L, .m1F B F L M, .m3F B F L Q, .m3F B G I L,
  .m3F B I J Q, .m2F B I L M, .m3F B I L M, .m3F B I L Q, .m3F B I M R, .m1F D E F G, .m1T D E F G, .m2F D E F G
]
private def sp2 : List (OrigSpec) := [
  .m2T D E F G, .m3F D E F G, .m1F D E F I, .m1T D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J,
  .m1T D E F J, .m2T D E F J, .m3F D E F J, .m3T D E F J, .m1T D E F L, .m1F D E G I, .m1F D E G J, .m1T D E G J,
  .m2T D E G J, .m3T D E G J, .m2T D E G K, .m1T D E G L, .m1T D E I J, .m2T D E I J, .m3T D E I J, .m2F D E I L,
  .m3F D E J L, .m1F D F G I, .m1T D F G I, .m3T D F G I, .m1F D F G J, .m1T D F G J, .m2T D F G J, .m3F D F G J
]
private def sp3 : List (OrigSpec) := [
  .m3T D F G J, .m1T D F G K, .m3F D F G L, .m1F D F I J, .m1F D F I L, .m1T D F I L, .m2F D F I L, .m2T D G I J,
  .m3T D G I J, .m2F D G I Q, .m1F D I K L, .m3F D I L M, .m2T D I L O, .m3T D I L O, .m3F D I L Q, .m1F E F G I,
  .m2T E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m1F E F G K,
  .m2T E F G K, .m1F E F G L, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m2F E F I M, .m3F E F I M, .m1T E F I Q
]
private def sp4 : List (OrigSpec) := [
  .m2F E F I Q, .m1T E F J K, .m2T E F J K, .m1F E F K L, .m1F E F L Q, .m3F E F L Q, .m2F E F M Q, .m2T E G I J,
  .m3T E G I J, .m1T E G I L, .m2F E G I L, .m2T E G I L, .m2F E G I M, .m1F E G I Q, .m2F E G I Q, .m1F E G L Q,
  .m2F E I J K, .m3F E I J K, .m2F E I J L, .m2F E I L M, .m3F E I L M, .m2F E I L Q, .m3F E I L Q, .m2F E I M Q,
  .m2F E I Q T, .m3F E I Q T, .m2F E J K L, .m3F E J K L, .m2T E J K O, .m3T E J L O, .m2F E K M Q, .m2F E L M Q
]
private def sp5 : List (OrigSpec) := [
  .m3F E M O Q, .m3T E M Q T, .m2T F G I J, .m3T F G I J, .m2F F G I M, .m1F F G I Q, .m2F F G I Q, .m2F F G J K,
  .m3F F G J K, .m2T F G K O, .m2F F G L R, .m2F F I J K, .m3F F I J K, .m2T F I J O, .m1F F I K L, .m2T F I K O,
  .m2T F I K R, .m2F F I L M, .m3F F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m2T F I M O,
  .m2F F I M T, .m3F F I M T, .m3F F I O Q, .m2T F I Q R, .m2F F I Q T, .m3F F I Q T, .m2F F J K L, .m3F F J K L
]
private def sp6 : List (OrigSpec) := [
  .m2T F J K O, .m3T F J K O, .m2F F J K Q, .m3F F J K Q, .m2T F J L O, .m1T F K Q R, .m3T F K Q R, .m2T F L M O,
  .m3F F L M Q, .m2T G I J O, .m3T G I J O, .m1F G I K L, .m3F G I K L, .m2T G I K O, .m1T G I L M, .m2F G I L M,
  .m3F G I L M, .m2T G I L O, .m3T G I L O, .m2F G I L Q, .m3F G I L Q, .m2T G I M O, .m3F G I M R, .m3F G I O Q,
  .m2T G I Q R, .m1F G J K L, .m2F G J K L, .m3F G J K L, .m2T G J K O, .m3T G J K O, .m2F G J K Q, .m3F G J K Q
]
private def sp7 : List (OrigSpec) := [
  .m1T G J L O, .m2F G J O Q, .m1T G K O Q, .m2F G K O R, .m2T G L Q R, .m2T G L R S, .m3T G L R S, .m2F I J K L,
  .m3F I J K L, .m3F I J K Q, .m1F I J L Q, .m2T I K L M, .m1F I K L Q, .m2T I K L Q, .m1F I K L T, .m1F I K O R,
  .m2F I K R T, .m1F I L M O, .m3F I L M O, .m2F I L M Q, .m1F I L M R, .m3F I L M R, .m2F I L M T, .m3F I L M T,
  .m1T I L O Q, .m2F I L Q T, .m3F I L Q T, .m2F I M Q R, .m2T I M Q R, .m3T I M R T, .m2F I Q R S, .m3F I Q R S
]
private def sp8 : List (OrigSpec) := [
  .m1F J K L O, .m2F J K L Q, .m3F J K L Q, .m3F J K L R, .m1T J K O Q, .m1T J K O R, .m3T J K O R, .m1T J K Q R,
  .m3T J K Q R, .m3T J O Q R, .m2T K L M O, .m1T K L M Q, .m2F K L M Q, .m2T K L M Q, .m3T K L M Q, .m3T K L M T,
  .m2T K L Q R, .m2T K L Q S, .m3T K L Q S, .m2T K L R S, .m3T K L R S, .m1T K M Q S, .m2T K M R S, .m2F K Q R S,
  .m3F K Q R S, .m3F K R S T, .m2F L M Q T, .m3F L M Q T, .m3T L M Q T, .m3F L M R T, .m2F L Q S T, .m2F M O R T
]
private def sp9 : List (OrigSpec) := [
  .m2F M Q R S, .m2F O Q R S, .m3F O Q R S, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F I,
  .k5 A B D F J, .k5 A B D G J, .k5 A B D G K, .k5 A B D I J, .k5 A B D L O, .k5 A B D M Q, .k5 A B E F G, .k5 A B E F J,
  .k5 A B E G J, .k5 A B E I J, .k5 A B F G J, .k5 A B F I J, .k5 A B G I J, .k5 A B I L O, .k5 A D E F G, .k5 A D E F J,
  .k5 A D E G J, .k5 A D E G K, .k5 A D E G O, .k5 A D E I J, .k5 A D E J K, .k5 A D E K O, .k5 A D E M O, .k5 A D F G J
]
private def sp10 : List (OrigSpec) := [
  .k5 A D F G O, .k5 A D G I J, .k5 A D I L O, .k5 A D J K O, .k5 A E F G J, .k5 A E F I K, .k5 A E G I J, .k5 A E G K O,
  .k5 A E I L O, .k5 A E I Q R, .k5 A E J K O, .k5 A F G K O, .k5 A F I L O, .k5 A F J K O, .k5 A G I L O, .k5 A G J K O,
  .k5 A J K Q R, .k5 A J K R S, .k5 B D F G J, .k5 B D F K O, .k5 B D G I J, .k5 B D G J O, .k5 B D G J R, .k5 B D G J S,
  .k5 B D G K O, .k5 B D G Q R, .k5 B D I K O, .k5 B D I L O, .k5 B D J K O, .k5 B E F G J, .k5 B E F I J, .k5 B E F Q R
]
private def sp11 : List (OrigSpec) := [
  .k5 B E G K O, .k5 B E I L O, .k5 B E I M O, .k5 B F I L O, .k5 B F I L R, .k5 B F J K O, .k5 B F K R S, .k5 B G I L O,
  .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G M, .k5 D E F I J, .k5 D E F I K, .k5 D E F J L, .k5 D E F J O,
  .k5 D E F K O, .k5 D E F K R, .k5 D E F L O, .k5 D E F M O, .k5 D E F M Q, .k5 D E F Q R, .k5 D E G I J, .k5 D E G I Q,
  .k5 D E G J K, .k5 D E G J O, .k5 D E G K O, .k5 D E G L O, .k5 D E G M O, .k5 D E G M Q, .k5 D E G Q R, .k5 D E I L O
]
private def sp12 : List (OrigSpec) := [
  .k5 D E I Q R, .k5 D E J K O, .k5 D E J L O, .k5 D E K Q R, .k5 D E L M O, .k5 D E L Q R, .k5 D F G I J, .k5 D F G J K,
  .k5 D F G K O, .k5 D F G K R, .k5 D F G L O, .k5 D F G M O, .k5 D F G O S, .k5 D F G Q R, .k5 D F G R S, .k5 D F I L O,
  .k5 D F I Q R, .k5 D F J K O, .k5 D F K M O, .k5 D F K Q R, .k5 D F K R S, .k5 D F L M O, .k5 D G I J Q, .k5 D G I L O,
  .k5 D G J K O, .k5 D G J L O, .k5 D G J Q R, .k5 D G K M O, .k5 D G K Q R, .k5 D G K R S, .k5 D G L M O, .k5 D I L R S
]
private def sp13 : List (OrigSpec) := [
  .k5 D J K M O, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K R S, .k5 D J L M O, .k5 D K L M O, .k5 E F G I J, .k5 E F G K O,
  .k5 E F G L O, .k5 E F I L O, .k5 E F I M O, .k5 E F I M R, .k5 E F I Q R, .k5 E F J K O, .k5 E F J L O, .k5 E F L M O,
  .k5 E F L Q R, .k5 E G I J O, .k5 E G I L O, .k5 E G I M O, .k5 E G J K O, .k5 E G J Q R, .k5 E G K M O, .k5 E G K Q R,
  .k5 E G K R S, .k5 E G L M O, .k5 E G L Q R, .k5 E G O R S, .k5 E I Q R T, .k5 E J K M O, .k5 E J K Q R, .k5 E J K R S
]
private def sp14 : List (OrigSpec) := [
  .k5 E J L M O, .k5 E J L M T, .k5 E J L Q R, .k5 E J O Q S, .k5 E K L M O, .k5 E K L M T, .k5 E K L Q R, .k5 F G I L O,
  .k5 F G J K O, .k5 F G J L O, .k5 F G K M O, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G O R S, .k5 F J K M O,
  .k5 F J K O R, .k5 F J K O S, .k5 F J K Q R, .k5 F J K Q S, .k5 F J K R S, .k5 F J L M O, .k5 F J O R S, .k5 F J O S T,
  .k5 F K L M O, .k5 F K L M Q, .k5 F K L M T, .k5 F K O R S, .k5 F L M R S, .k5 G I K R S, .k5 G I M Q R, .k5 G I M R T
]
private def sp15 : List (OrigSpec) := [
  .k5 G J K M O, .k5 G J K O S, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S, .k5 G J L M O, .k5 G J O R S,
  .k5 G J O S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R, .k5 G K L M T, .k5 G K L Q R, .k5 G L M R S, .k5 J K O Q S,
  .k5 J K O R S, .k5 J K O S T, .k5 J K Q S T, .k5 J L M Q R, .k5 J L M R S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S,
  .k5 K L M R S, .k5 K L M R T, .k6 A B D E F I, .k6 A B D E F M, .k6 A B D E F Q, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G M
]
private def sp16 : List (OrigSpec) := [
  .k6 A B D E G Q, .k6 A B D E I M, .k6 A B D E I Q, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E L T,
  .k6 A B D E M Q, .k6 A B D E M T, .k6 A B D E Q T, .k6 A B D F K L, .k6 A B D F L Q, .k6 A B D I L M, .k6 A B D I M Q, .k6 A B E F I T,
  .k6 A B E F M T, .k6 A B E F Q T, .k6 A B E I M T, .k6 A B E I Q T, .k6 A B E L M Q, .k6 A B E L M T, .k6 A B E Q R S, .k6 A B F L M Q,
  .k6 A B F L M T, .k6 A B F Q R S, .k6 A B G L M Q, .k6 A B G L M T, .k6 A B G L Q T, .k6 A B G Q R S, .k6 A B I J K L, .k6 A B I L M Q
]
private def sp17 : List (OrigSpec) := [
  .k6 A B I L M T, .k6 A B I Q R S, .k6 A B I R S T, .k6 A B Q R S T, .k6 A D E F G M, .k6 A D E F I M, .k6 A D E F I Q, .k6 A D E F I T,
  .k6 A D E F M T, .k6 A D E G I T, .k6 A D E G M Q, .k6 A D E G M T, .k6 A D E G Q R, .k6 A D E G Q T, .k6 A D E I L M, .k6 A D E I M R,
  .k6 A D E I M T, .k6 A D E I Q T, .k6 A D E J K L, .k6 A D E J L M, .k6 A D F I L M, .k6 A D F I M T, .k6 A D G L M T, .k6 A D I L M Q,
  .k6 A E F K L Q, .k6 A E F L M Q, .k6 A E F L M T, .k6 A E G L M Q, .k6 A E I L M Q, .k6 A E I L M T, .k6 A E I L Q T, .k6 A E I Q R S
]
private def sp18 : List (OrigSpec) := [
  .k6 A E Q R S T, .k6 A F G I Q T, .k6 A F I L M Q, .k6 A F I L M T, .k6 A F Q R S T, .k6 A G I L M Q, .k6 A G I L M T, .k6 A G Q R S T,
  .k6 A I J K L Q, .k6 A I J K M Q, .k6 A I J L M Q, .k6 A I L M Q T, .k6 A I Q R S T, .k6 A M Q R S T, .k6 B D E F G I, .k6 B D E F G L,
  .k6 B D E F G Q, .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F I Q, .k6 B D E F I T, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F K R,
  .k6 B D E F L Q, .k6 B D E F M Q, .k6 B D E F M T, .k6 B D E F Q R, .k6 B D E F Q T, .k6 B D E G I M, .k6 B D E G I Q, .k6 B D E G I R
]
private def sp19 : List (OrigSpec) := [
  .k6 B D E G I T, .k6 B D E G J L, .k6 B D E G K L, .k6 B D E G L Q, .k6 B D E G M Q, .k6 B D E G M T, .k6 B D E G Q T, .k6 B D E I L M,
  .k6 B D E I L Q, .k6 B D E I M Q, .k6 B D E I M R, .k6 B D E I M T, .k6 B D E I Q T, .k6 B D E J K L, .k6 B D E J L M, .k6 B D E L M Q,
  .k6 B D E L M T, .k6 B D E M R S, .k6 B D E Q R S, .k6 B D F G I M, .k6 B D F G I Q, .k6 B D F G I T, .k6 B D F G K L, .k6 B D F G L Q,
  .k6 B D F G M T, .k6 B D F G O Q, .k6 B D F G Q T, .k6 B D F I K M, .k6 B D F I L M, .k6 B D F I L Q, .k6 B D F I M Q, .k6 B D F I M T
]
private def sp20 : List (OrigSpec) := [
  .k6 B D F I O Q, .k6 B D F I Q T, .k6 B D F I R T, .k6 B D F J K L, .k6 B D F J K M, .k6 B D F J K Q, .k6 B D F J L Q, .k6 B D F J O Q,
  .k6 B D F K O Q, .k6 B D F L M Q, .k6 B D F L M T, .k6 B D F L Q T, .k6 B D F Q R S, .k6 B D G I L M, .k6 B D G I M Q, .k6 B D G I M T,
  .k6 B D G I O Q, .k6 B D G I Q T, .k6 B D G J K L, .k6 B D G L M T, .k6 B D G L Q T, .k6 B D I L M Q, .k6 B D I L M T, .k6 B D M R S T,
  .k6 B D Q R S T, .k6 B E F L M Q, .k6 B E F L M T, .k6 B E F L Q T, .k6 B E I L M Q, .k6 B E I L M T, .k6 B E J K M Q, .k6 B E Q R S T
]
private def sp21 : List (OrigSpec) := [
  .k6 B F I L M Q, .k6 B F I L M T, .k6 B F I Q R S, .k6 B F M R S T, .k6 B F Q R S T, .k6 B G I L M Q, .k6 B G I L M T, .k6 B G I L Q T,
  .k6 B G Q R S T, .k6 B I J K L Q, .k6 B I J K M Q, .k6 B I J L M Q, .k6 B I L M Q T, .k6 B I L M R T, .k6 B I L Q R S, .k6 B I L R S T,
  .k6 B I M R S T, .k6 B I Q R S T, .k6 B M Q R S T, .k6 D F G I M Q, .k6 D F G I M T, .k6 D F G I Q T, .k6 D F G J L Q, .k6 D F G L Q T,
  .k6 D F I L M Q, .k6 D F I L M T, .k6 D F I L Q T, .k6 D F J K L Q, .k6 D F J K M Q, .k6 D G I L M T, .k6 D G J K M Q, .k6 D I J K M Q
]
private def sp22 : List (OrigSpec) := [
  .k6 D I J L M Q, .k6 D I L M Q T, .k6 D I M R S T, .k6 D I Q R S T, .k6 D M Q R S T, .k6 E F G I L M, .k6 E F G I M T, .k6 E F G I O Q,
  .k6 E F G I Q T, .k6 E F G J K L, .k6 E F G K L Q, .k6 E F G K M Q, .k6 E F G L M Q, .k6 E F G L M T, .k6 E F G L Q T, .k6 E F I L M Q,
  .k6 E F I L M T, .k6 E F I L Q T, .k6 E F J K L Q, .k6 E F J K Q S, .k6 E F L M Q T, .k6 E F M R S T, .k6 E F Q R S T, .k6 E G I K M Q,
  .k6 E G I L M Q, .k6 E G I L M T, .k6 E G I Q R S, .k6 E G I R S T, .k6 E G J K L Q, .k6 E G J K M Q, .k6 E G K R S T, .k6 E G L M Q T
]
private def sp23 : List (OrigSpec) := [
  .k6 E G Q R S T, .k6 E I J K L Q, .k6 E I J K M Q, .k6 E I J L M Q, .k6 E I L M Q T, .k6 E I L M R T, .k6 E I L Q R S, .k6 E I L Q S T,
  .k6 E I L R S T, .k6 E I M R S T, .k6 E I Q R S T, .k6 E M Q R S T, .k6 F G I L M Q, .k6 F G I L M T, .k6 F G J K L Q, .k6 F G Q R S T,
  .k6 F I J K L O, .k6 F I J K L Q, .k6 F I J K M Q, .k6 F I J L M Q, .k6 F I J L M T, .k6 F I L M Q T, .k6 F I L M R T, .k6 F I L Q R S,
  .k6 F I L R S T, .k6 F I M R S T, .k6 F I Q R S T, .k6 F J K L S T, .k6 F J K Q S T, .k6 F K Q R S T, .k6 F M Q R S T, .k6 G I L M Q R
]
private def sp24 : List (OrigSpec) := [
  .k6 G I L M Q T, .k6 G I M R S T, .k6 G I Q R S T, .k6 G M Q R S T, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L M Q T, .k6 I J Q R S T,
  .k6 I K Q R S T, .k6 I L M Q R S, .k6 I L M R S T, .k6 I L Q R S T, .k6 I M Q R S T, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B F D E,
  .j44 A I E F B D, .j35 A I B B D E, .j35 A I B D E F, .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I F B D E, .j35 A I G B D E,
  .j35 A I G D E F, .j44 A J B I D E, .j44 A J B I F G, .j44 A J E I B D, .j44 A J F I D E, .j35 A J I B D E, .j44 A L D E J K, .j35 A L B D E J
]
private def sp25 : List (OrigSpec) := [
  .j35 A L E B D J, .j35 A L E F G J, .j35 A L F D E J, .j35 A L I B D E, .j35 A L I B D G, .j35 A L I B D J, .j35 A L I B E F, .j35 A L I D E J,
  .j44 A Q B D E I, .j44 A Q B D G I, .j35 A Q B D E I, .j35 A Q B D F I, .j35 A Q B F G I, .j35 A Q B G J L, .j35 A Q E B D E, .j35 A Q E B D I,
  .j35 A Q E B F I, .j35 A Q E D F I, .j35 A Q E F G I, .j35 A Q G D E I, .j35 A Q I B D E, .j35 A Q I B E I, .j35 A Q I D E G, .j35 A Q I D E J,
  .j35 A Q I E L M, .j35 A Q I F G L, .j35 A Q M B D E, .j35 A Q M B E F, .j35 A Q M B E L, .j35 A Q M B F K, .j35 A Q M B F L, .j35 A Q M B G L
]
private def sp26 : List (OrigSpec) := [
  .j35 A Q M B I L, .j35 A Q M D E G, .j35 A Q M D E I, .j35 A Q M D E J, .j35 A Q M D E L, .j35 A Q M E F L, .j35 A Q M E I L, .j35 A Q M F I L,
  .j35 A Q M F J K, .j35 A Q M G I L, .j35 A Q M I J K, .j44 B I E F D G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B J E I D F,
  .j44 B J F I D E, .j44 B J G I D E, .j35 B J I D E F, .j35 B J I D E G, .j44 B K E I D G, .j35 B L E D F J, .j35 B L E D G K, .j35 B L E F G K,
  .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G K, .j35 B L G D E G, .j35 B L G D E K, .j35 B L G D F K, .j35 B L G E F K, .j35 B L I D E F
]
private def sp27 : List (OrigSpec) := [
  .j35 B L I D E G, .j35 B L I D E J, .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K,
  .j35 B L I E F K, .j35 B L I E G K, .j35 B L I F G K, .j35 B L I I J K, .j35 B M I D E F, .j35 B M I D F L, .j44 B Q I M E G, .j44 B Q I M F L,
  .j35 B Q E D F I, .j35 B Q E D F L, .j35 B Q E D G I, .j35 B Q E D G K, .j35 B Q E D G L, .j35 B Q F D E I, .j35 B Q F D G I, .j35 B Q F I L M,
  .j35 B Q G D E I, .j35 B Q G D F I, .j35 B Q G I L M, .j35 B Q I D E F, .j35 B Q I D E G, .j35 B Q I D E J, .j35 B Q I D E L, .j35 B Q I D F G
]
private def sp28 : List (OrigSpec) := [
  .j35 B Q I D F L, .j35 B Q I D G L, .j35 B Q I F L M, .j35 B Q L I J K, .j35 B Q M D E G, .j35 B Q M D E I, .j35 B Q M D E J, .j35 B Q M D E L,
  .j35 B Q M D F G, .j35 B Q M D F I, .j35 B Q M D I L, .j35 B Q M E F L, .j35 B Q M E I L, .j35 B Q M F I L, .j35 B Q M G I L, .j35 B Q M I J K,
  .j35 B R Q D E I, .j35 B R Q D F L, .j35 B R Q D G L, .j35 B R Q E G K, .j35 B R Q E J K, .j35 B R Q I J K, .j35 B R Q I L M, .j44 D I E F E G,
  .j44 D J E I F G, .j44 D J G I E G, .j44 D K E I G J, .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G F J, .j44 D L F G J K, .j35 D L E F G K
]
private def sp29 : List (OrigSpec) := [
  .j35 D L E F J K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G J K, .j35 D L G F J K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K,
  .j35 D L I F J K, .j35 D L I G J K, .j44 D O I L E G, .j44 D O I L F G, .j44 D O I L F J, .j44 D O I L G J, .j44 D Q E M F K, .j44 D Q E M G I,
  .j44 D Q E M G K, .j44 D Q E M I K, .j44 D Q E M I L, .j44 D Q E M J K, .j35 D Q E F G I, .j35 D Q E G I M, .j35 D Q E G K L, .j35 D Q E G K M,
  .j35 D Q E I L M, .j35 D Q E J K L, .j35 D Q E J K M, .j35 D Q F I L M, .j35 D Q M F I L, .j44 D R E M G K, .j44 D R E M I K, .j44 D R E M J K
]
private def sp30 : List (OrigSpec) := [
  .j44 D R E Q F K, .j44 D R E Q G K, .j44 D R E Q I K, .j44 D R E Q J K, .j44 D R I M G K, .j44 D R I Q G K, .j44 D R I Q J K, .j35 D R M I J K,
  .j35 D R Q F G L, .j35 D R Q G K O, .j35 D R Q I J K, .j44 E L F G J K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F J K, .j35 E L I F G J,
  .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j44 E O I L F G, .j44 E O I L G I, .j44 E O I L G J, .j44 E O I L G K, .j44 E O J K F G,
  .j44 E O J K G K, .j44 E O J L G I, .j44 E Q F M G K, .j44 E Q F M I L, .j44 E Q F M J K, .j44 E Q G I J K, .j44 E Q G M F I, .j44 E Q G M F K
]
private def sp31 : List (OrigSpec) := [
  .j44 E Q G M I L, .j44 E Q G M J K, .j44 E Q G M K O, .j44 E Q I M F K, .j44 E Q I M G K, .j44 E Q I M G L, .j44 E Q I M J K, .j44 E Q L M I L,
  .j35 E Q F G I M, .j35 E Q F G K M, .j35 E Q F G L M, .j35 E Q F I L M, .j35 E Q F J K L, .j35 E Q F J K M, .j35 E Q G F K M, .j35 E Q G F L M,
  .j35 E Q G I L M, .j35 E Q G J K L, .j35 E Q G J K M, .j35 E Q I F G I, .j35 E Q I F G K, .j35 E Q I F G L, .j35 E Q I F I L, .j35 E Q I F J K,
  .j35 E Q I F K M, .j35 E Q I F L M, .j35 E Q I G I O, .j35 E Q I G J K, .j35 E Q I G K M, .j35 E Q I G L M, .j35 E Q I J K L, .j35 E Q I J K M
]
private def sp32 : List (OrigSpec) := [
  .j35 E Q I J L M, .j35 E Q L I L M, .j35 E Q M F G I, .j35 E Q M F G K, .j35 E Q M F I L, .j35 E Q M F K O, .j35 E Q M G I L, .j35 E Q M G J K,
  .j35 E Q M G J O, .j35 E Q M I J K, .j35 E Q M I L M, .j44 E R F L G K, .j44 E R F M I K, .j44 E R F M I L, .j44 E R F M J K, .j44 E R F Q G K,
  .j44 E R F Q G L, .j44 E R F Q I L, .j44 E R F Q J K, .j44 E R F Q K O, .j44 E R G M F K, .j44 E R G M J K, .j44 E R G Q F K, .j44 E R G Q J K,
  .j44 E R G Q K O, .j44 E R I L J K, .j44 E R I M F K, .j44 E R I M G K, .j44 E R I M J K, .j44 E R I Q F I, .j44 E R I Q F K, .j44 E R I Q G I
]
private def sp33 : List (OrigSpec) := [
  .j44 E R I Q G K, .j44 E R I Q J K, .j44 E R I Q K O, .j44 E R J Q F K, .j44 E R J Q G K, .j44 E R J Q G O, .j44 E R L M F G, .j44 E R L Q F K,
  .j44 E R L Q G K, .j44 E R L Q J K, .j44 E R M Q G K, .j44 E R M Q J K, .j35 E R I F L M, .j35 E R I J L M, .j35 E R M I J K, .j35 E R Q F G K,
  .j35 E R Q F G L, .j35 E R Q F G M, .j35 E R Q F G O, .j35 E R Q F J K, .j35 E R Q F L M, .j35 E R Q G J K, .j35 E R Q G L M, .j35 E R Q I J K,
  .j35 E R Q I L M, .j35 E R Q J L M, .j35 E T F I L Q, .j35 E T I G L Q, .j35 E T I L M Q, .j35 E T I Q R S, .j35 E T L I L M, .j35 E T L I L Q
]
private def sp34 : List (OrigSpec) := [
  .j35 E T M I L M, .j35 E T M Q R S, .j35 E T Q I L M, .j35 E T Q I L Q, .j35 E T Q M R S, .j44 F L G I J K, .j35 F L I G I K, .j35 F L I G J K,
  .j35 F M I G J L, .j44 F O I K G J, .j44 F O I L G I, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G L, .j44 F O J K G J, .j44 F O L M G J,
  .j44 F Q G J J K, .j44 F Q G M I L, .j44 F Q G M K O, .j44 F Q I M G K, .j44 F Q I M G L, .j44 F Q I M J K, .j44 F Q I M K O, .j44 F Q J K I L,
  .j44 F Q L M I L, .j35 F Q G I L M, .j35 F Q G J K L, .j35 F Q I G J L, .j35 F Q I G K M, .j35 F Q I G L M, .j35 F Q I J K L, .j35 F Q I J K M
]
private def sp35 : List (OrigSpec) := [
  .j35 F Q I J L M, .j35 F Q L I L M, .j35 F Q M G I L, .j35 F Q M I J K, .j35 F Q M I J L, .j35 F Q M I K O, .j35 F Q M I L M, .j44 F R G Q K O,
  .j44 F R I K J O, .j44 F R I L G K, .j44 F R I L J K, .j44 F R I M G K, .j44 F R I M G L, .j44 F R I M J K, .j44 F R I M K O, .j44 F R I Q G K,
  .j44 F R I Q J K, .j44 F R I Q K O, .j44 F R L M J O, .j44 F R L Q G J, .j44 F R L Q G K, .j44 F R L Q J K, .j44 F R L Q J O, .j44 F R L Q K O,
  .j35 F R M I J K, .j35 F R Q G K O, .j35 F R Q I J K, .j35 F R Q I K O, .j35 F R Q I L M, .j35 F R Q J K M, .j44 F S L Q G J, .j44 F S L R G L
]
private def sp36 : List (OrigSpec) := [
  .j44 F S L R J O, .j44 F T I Q L M, .j44 F T L M K O, .j35 F T I G I Q, .j35 F T I G L Q, .j35 F T I J K L, .j35 F T I L M Q, .j35 F T I Q R S,
  .j35 F T M I L M, .j35 F T M Q R S, .j35 F T Q I L M, .j35 F T Q L R S, .j35 F T Q M R S, .j44 G Q I M J K, .j44 G Q I M K O, .j44 G Q L M I L,
  .j35 G Q I J K L, .j35 G Q I J K M, .j35 G Q I J L M, .j35 G Q L I L M, .j35 G Q M I L M, .j44 G R I K J O, .j44 G R I K K O, .j44 G R I L J K,
  .j44 G R I L K O, .j44 G R I M J K, .j44 G R I M K O, .j44 G R I Q J K, .j44 G R I Q K O, .j44 G R I Q L M, .j44 G R L M K O, .j44 G R L Q J K
]
private def sp37 : List (OrigSpec) := [
  .j44 G R L Q J O, .j44 G R L Q K O, .j44 G R M Q J K, .j35 G R Q I L M, .j35 G R Q J K M, .j44 G S L R J O, .j44 G S L R K O, .j44 G T I Q L M,
  .j44 G T I Q O R, .j44 G T M R O S, .j35 G T I K O R, .j35 G T I L M Q, .j35 G T I Q R S, .j35 G T M I L M, .j35 G T M Q R S, .j35 G T Q I L M,
  .j35 G T Q M R S, .j35 I O L J K L, .j35 I Q M J K L, .j44 I R M Q J K, .j35 I R Q J K L, .j35 I R Q J L M, .j44 I T O R L M, .j35 I T M Q R S,
  .j35 I T Q J L M, .j35 I T Q J O R, .j35 I T Q K O R, .j35 I T Q K R S, .j35 I T Q L M R, .j35 I T Q L R S, .j35 I T Q M R S, .j44 J T L Q O R
]
private def sp38 : List (OrigSpec) := [
  .j44 K T L M O R, .j44 K T L M O S, .j44 K T L M Q R, .j44 K T L M R S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T M Q O R,
  .j44 K T M Q R S, .j44 K T M R O S, .j35 K T L Q R S, .j44 M S O Q Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))))) (.node (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E F I,N D F L,N B D G,N I M Q,P F J K,P D E F,P A D E],[k A A B,k A A G,k A A K,k A A O,k D E F,k D E I,k D A L,k A A M,k F I F,k F L F,k B E K,k F R L,k E O D,k B T D]), ([P E I L,P D G K,N E M Q,N F G J,P A B D,P D F I,P L M T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k A T J,k A A M,k B A B,k D F Q,k F F R,k F F T,k A T I,k B T K,k E D E,k D B I,k D B K,k A T O,k B I B,k E O T,k E B J,k E M S,k B R M]),
  ([N F G J,N B D G,P A B E,N E M Q,P A B D,P D F I,P L M T,N I M Q,N D E G,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k A D R,k B J J,k F Q B,k B I E,k B E A,k A A M,k B A D,k B A I,k A T Q,k D Q Q,k B T S,k B T L,k B A G,k E B J,k B R I,k D R G,k F L R,k B I J,k B I T,k F R Q,k B J A,k E R T,k D D B,k B R M,k E T E]), ([N E I M,N A B D,N B I L,N D I L,N I M Q,N D E F,N D E G,P E F M,P E G M],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k A K Q,k A L O,k F Q B,k B E A,k A A M,k B A D,k A T Q,k B T S,k B S K,k B T L,k E B J,k F I G,k F L R,k B J T,k B K L,k E T D,k E T E,k B M D,k B R M,k E J F,k E O I,k B E G]),
  ([P G J K,P D G K,P L M T,N B E I,P E L M,N D F G,N A B D,N F I L],[k A A B,k A A I,k A A K,k A S M,k F G I,k B L S,k D J T,k A S L,k B F S,k E O A,k E B R,k B E K,k D D F,k E I G]), ([N F I L,P A D E,N A B I,N E F G,P G J K],[k A A B,k A A I,k F G I,k B O K,k B J J,k E D B]),
  ([P G J K,P D E I,P L M T,N L M Q,N A B I,N E F G,P D G K,N D E G,N E I L,N D I L],[k A A B,k A A E,k A A K,k A A R,k A A S,k E O K,k E S B,k B T L,k E D A,k B F J,k B E K,k F S A,k E I L,k D O A,k F I J,k E B S,k D D J]), ([P G I L,P E F I,P F J K,P L M T,P D E G,N L M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B B R,k B S K,k D A G,k A D S,k B T T,k A A M,k A S E,k F L S,k D G G,k D O G,k F O Q,k A T Q,k E B D,k E B B,k D M D,k B F E,k E G R,k D J F,k E B J,k E O E,k D D M,k E S R,k E S T,k F K A,k B K S,k B J T,k E D I,k E S S,k B E J,k B M D,k E I Q]),
  ([N F I L,P D E G,P L M T,P F J K,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B B R,k B S K,k B T L,k D A G,k B L S,k B O K,k A D S,k B E A,k A A M,k B A I,k A T Q,k D J B,k F S D,k A D Q,k B T S,k E B O,k B A G,k E B J,k B J I,k B M I,k B Q B,k B R I,k B Q I,k A E J,k A E Q,k A G Q,k D L S,k D A R,k D M G,k D M Q,k D J M,k F L R,k E O J,k E S A,k B E J,k D K S,k F I D,k F I G,k B O I,k D G R,k B F I,k B J T,k E D D,k E T D,k D D T,k B M D,k E J F]), ([P D E G,P L M Q,P M Q T],[k A A I,k A A K,k A A S,k B A B,k D O O,k E A T,k E I T,k B Q B,k B Q K,k D I T,k F O M]),
  ([P A B D,P L M Q,P M Q T],[k A A I,k A A K,k A A S,k B A B,k D G M,k D T E,k E E D,k B K S,k B L E,k D B D,k F F O]), ([P B D F,N B I L,P I Q T,P O R T,P L M Q,P D F J,N E I J,P E F K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k E J E,k E G S,k A T J,k F Q A,k B T T,k B A B,k D M O,k B B L,k B S F,k B S J,k B K S,k E B G,k E J F,k D J O,k F R I,k B M B,k F A J]),
  ([P D F G,N B I J,N A B I,P J K M,P K M Q,N I M R,P F G I,P I Q T,N D I L,P I M Q],[k A A E,k A A I,k A A L,k A A O,k A A S,k D Q F,k D Q D,k B T T,k B A B,k F M A,k F M L,k B T K,k B R J,k E O I,k E D L,k B G M]), ([P B I L,P I Q T,P J K M,N D F G,P L M Q,P D F J,P E F J,P B D F,P O R T],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k A I T,k D L E,k B T T,k B A B,k D D S,k D O O,k F G R,k B T K,k F R I,k A S O,k D O L,k D T B,k B L J,k E I B,k E G S,k D M O,k B K S,k E R T,k D J O,k B F G,k F A S,k E D K,k B L A]),
  ([P I Q T,P B D F,P O R T,P L M Q,P D F J,N F K O,P E F J,P J K M,N D F G],[k A A A,k A A B,k A A I,k A A K,k A A S,k F S K,k A T J,k B A B,k E J E,k E J M,k B S F,k E I B,k D T D,k B J T,k F S I]), ([N D F G,P D F J,P J O R,P O R T,P L M Q,N F K O,P E F J,P J K M,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A S,k B E G,k A T J,k B S M,k B A B,k F S L,k F Q T,k B A I,k F Q J,k B A K,k B S F,k F Q S,k D L G])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N I Q T,P J K M,N D E G,P D F G,P O R T,P J O R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A S,k F Q K,k A T J,k B T T,k B A B,k A R L,k F Q T,k A R K,k B A I,k F Q J,k B K K,k B A K,k B T G,k F Q S,k F R E,k D Q G,k D S O,k B R J]), ([P K M Q,P G J L,P D F G,P L M T,N A B D,P J K M,N G I Q],[k A A A,k A A L,k A A S,k F M A,k D Q S,k B R J,k B E M,k E O G,k D M G]),
  ([P G J L,P J O R,N D E G,P D F G,P L M Q,P O R T,N A B D,P J K M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k F S O,k B K G,k B E D,k B T T,k B A B,k D S J,k E B M,k F Q T,k A S B,k B R I,k A S A,k D Q F,k B K M,k F S Q,k B B M,k F R I,k F R E,k D R A,k D S S,k D T E,k E O G,k B R Q,k B R J,k D Q I,k E S B,k F M T,k B K K]), ([N F J K,N A B D,P O R T,N D E G,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k A T J,k B K G,k F Q A,k A R A,k B A T,k B M A,k B O Q,k B R T,k B A B,k D S J,k A Q T,k B S G,k B B L,k B T K,k A S B,k B R S,k A S A,k F S M,k F S O,k F S R,k A S T,k B R K,k B T G,k A S O,k D Q T,k D T D,k E B G,k B K L,k B E M,k E M J,k F R I,k D M F,k D J O,k E O I,k F A O,k B R L]),
  ([P J K M,P I Q T,P D F I,N A B D,P F J K,P K M Q],[k D Q O,k F I S,k B E J,k D L A]), ([P B D F,P I Q T,P K M Q,N D E G,P L M Q,P O R T,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k B K G,k F Q A,k B T T,k B A B,k D S J,k B B L,k B T K,k B R I,k D K G,k D K F,k E G O,k B R L,k F O L,k D M O,k B K L,k B K S,k F A O,k D J O]),
  ([P I Q T,P K M Q,N A B D,P L M Q,N D E G,P O R T,P D F G],[k A A B,k A A I,k A A K,k A A S,k F S S,k F T A,k B A A,k B E J,k E M T,k E O J,k D J S,k D M F,k A M D,k A D T,k B J B]), ([P K L Q,P D F G,P F G I,N A B D,P F J K,P E F G],[k A A B,k A A L,k D Q M,k A I O,k B E J,k B M J,k D K E,k F L T]),
  ([P D F G,N A B D,P L M Q,P O R T,N D E G],[k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A S,k A F T,k F S S,k B K G,k B T T,k B A B,k D S J,k F Q T,k A S B,k B R I,k B A I,k A S A,k F T D,k B K M,k F R E,k B A K,k F T B,k F R I,k D O O,k D R A,k D S S,k E O J,k B R Q,k B E J,k E J D]), ([P G J K,P M Q T,P L M Q,N D F G,P D G L,P L Q T,N D E G,N A B D],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k A S M,k B T T,k A A M,k B A B,k D G M,k D O O,k D R A,k D T E,k E A F,k A S L,k E B M,k E O K,k E S B,k B O K,k F G I,k B E K,k D M E,k F O A,k B K L,k B L J,k E J K,k E R T,k B E T,k B I Q,k D B S,k E E G,k F L G,k B O S]),
  ([P D E F,P M Q T,P L M Q],[k A A I,k A A K,k A A S,k B A B,k D O O,k E A F,k E I S,k B O K,k B O S,k D I E,k F L G]), ([N K M Q,N A B D,N D E G,P L M Q,P O R T],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k B B O,k F S S,k F T E,k B K G,k B E D,k B T T,k B A B,k B E G,k D S J,k E B M,k F R E,k F R I,k A S B,k D T E,k E A F,k F T G,k A S A,k E S A,k A Q E,k B K M,k B J S,k A Q D,k D S S,k B K B,k B M R,k D S E,k F T F,k B M F,k A S Q,k D L M,k B T I,k F K G]),
  ([P J K M,N D E F,P L M Q,P K M Q,N A B D,P F J K,P I Q T],[k A A A,k A A I,k A A S,k F S T,k E A B,k B L S,k B J O,k D R S]), ([P F I L,P G J K,P D G I,N A B D,P E F L,P L Q T,P B D F,P L M Q],[k A A B,k A A R,k A A S,k D S A,k F J A,k D L M,k D M M,k E O D,k E G M,k B E K]),
  ([N D E F,P L Q T,N D F G,N A B D,P K M Q,P F G L,P L M T,P D G I,P L M Q,P F J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k B E G,k F Q A,k B T T,k A A M,k B A L,k B A B,k E B M,k B A K,k B B L,k B T K,k F T J,k B M T,k B S T,k E M O,k F T K,k B J D,k F G I,k A E F,k B J J,k D M F,k D R R,k F O A,k B L J,k D R M,k E R T,k B M M,k A I I,k D M O,k B L E,k F R T]), ([N F I L,P G J K,P L M Q,N D E G,P D E F,N A B D,P F G L,P L Q T,P I Q T,N D F J,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A G A,k A S M,k F G I,k B L S,k B O K,k F Q A,k B T T,k A A M,k B A B,k A S L,k A I R,k A K G,k A G B,k D I E,k E B M,k B B L,k B E K,k A K E,k D J O,k F L E,k B F J,k F O A,k E D B,k B K L,k D D S,k F A O,k E J I,k B M M])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G J K,P L Q T,P K M Q,N D E G,N A B D,P L M Q,P B D F,P D E F,P L M T,P M R T,P F G L,N D F J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A S M,k B K G,k F Q A,k B T T,k A A M,k B A D,k B A L,k B A B,k A S L,k D S J,k B A K,k B B L,k B M I,k F T M,k A Q B,k D M T,k E A G,k F J A,k F L L,k F T K,k A Q A,k D A J,k D L M,k D I O,k E R O,k E A K,k E O D,k E T J,k E T M,k B F J,k B E K,k F M L,k B K S,k B K L,k E B S,k E T K,k D D I,k B M M,k E I L]), ([P L Q T,P K M Q,P L M T,N A B D,P F J K,N D E G,P L M Q,P M R T,N D F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A R,k A A S,k B E G,k B K G,k F Q A,k B A L,k B A B,k D L D,k D S J,k B A K,k B B L,k A S B,k B M I,k A S A,k B L L,k F T L,k F T O,k B S T,k E A B,k F I S,k F S T,k A Q Q,k B L S,k A Q O,k D M T,k D I O,k E G T,k E T Q,k B L A]),
  ([P F I L,P K L Q,P L M T,P L M Q],[k A A A,k A A B,k A A K,k A A L,k A A S,k E A A,k D M T,k D R S,k F L L,k E G T,k B J O,k B L A,k D I O,k E T O]), ([N A B D,N D E G,P L M Q,P O R T],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k F S S,k F T E,k F T I,k B K G,k B T T,k B A B,k B E G,k D S J,k F Q T,k B S J,k B T K,k D A F,k A S B,k B D S,k F T Q,k F R E,k D S B,k F I R,k F T R,k A O R,k A Q E,k B L S,k B O K,k D L A,k D I D,k F Q L,k B J S,k A O S,k A R Q,k A O Q,k B J T,k B L J,k F Q K,k D F J,k D R L,k B T I,k B G E,k F G K]),
  ([P K L Q,P A B D,P L M T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A S,k D G J,k D T A,k B B R,k E D Q,k B L A,k F A R,k D B B,k B K S,k D F O,k F G B,k E D M,k D B L,k B I O,k E Q K]), ([P E I L,P D F G,P K M Q,N G I Q,P A B D,P D G I,P L M T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k F T T,k F Q A,k B T T,k A A M,k A M G,k D T G,k B A B,k D F Q,k F F R,k F G B,k D T L,k B T Q,k B B L,k E D F,k D B I,k D B L,k F M O,k E M S,k B I J,k B R L,k E Q I]),
  ([N F G J,N B D F,P K M Q,P L Q T,P A B D,P L M T,N D E G,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B I B,k B J J,k B K G,k F Q A,k A A T,k B T T,k A A M,k B A L,k B A B,k D S K,k E B M,k B A K,k B B L,k B T K,k A S B,k B M I,k B R I,k A S A,k D Q F,k B K M,k G A A,k B J A,k B K S,k E R T,k D D D,k D B D,k B R L,k F F M,k F A O,k F O A,k B K L]), ([P J K M,P K M Q,P A B D,P L M T,P I Q T],[k A A A,k A A I,k A A K,k A A L,k A A S,k F T T,k D G K,k D T B,k B B Q,k E D Q,k B L A,k F A S,k A M K,k D B B,k A M J,k B K S,k D B L,k D F O,k E Q L,k E D M,k B I O]),
  ([N B D F,P G J O,P L M Q,P K M Q,P L Q T,P A B D,P L M T,N D E G,N D E F,P B D I],[k A A I,k A A S,k G A B,k A E G,k F G M,k D M T]), ([P E I L,P L Q T,P A B D,P L M Q,P K M Q,P L M T,N D E G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k A A S,k B K G,k F Q A,k B A L,k D F R,k F F L,k F F S,k F G D,k B A B,k D S J,k B A K,k D A Q,k D B I,k D B L,k B B L,k B M I,k G A D,k E Q J,k E D F,k B M T,k B S T,k B I M,k E M O,k E O A,k B I F,k G A E,k E D E,k A J F,k B L S,k B M F,k D R S,k D F K,k E B T]),
  ([N D E G,P L M Q,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k F T S,k B K G,k F Q A,k B E D,k B T T,k B A B,k A A T,k F S G,k D S J,k E B M,k F Q T,k B B L,k B T K,k F R I,k A S B,k B A I,k F T T,k A S A,k F R E,k B K M,k B A K,k G A F,k G A D,k B J A,k B K S,k B S T,k D D D,k D B D,k E D G,k F F M,k D G B,k F O A,k B O K,k F G I,k B K L,k D A L,k F A O,k B J J,k B R L,k E R T]), ([P A B D,P L M Q,P L M T,P D E G],[k A A I,k A A K,k A A S,k D A R,k D A T,k B Q B,k E T T,k D G F,k B K S,k E D I]),
  ([P G I L,P B G L,P L Q T,P L M Q,P L M T],[k A A D,k A A R,k A A S,k D O I,k F M D,k B F E,k D D O]), ([P L Q T,N D E F,N E I L,P K M Q,P D E G,P L M Q,P L M T,P M R T,P B D F,P E F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A F R,k B J A,k B K S,k F Q A,k B T T,k A A M,k B A D,k B A L,k B A B,k A D T,k E B M,k B A K,k B B L,k B S J,k D M F,k D J O,k F A K,k B M F,k D L M,k F K I,k B J T,k F A J,k B M B,k E I Q,k E J F,k G A J,k A F L,k D D S,k D O Q,k B Q B,k B R I,k B S O,k E D D,k D O T,k B F I,k E S A,k B R S,k D O L,k F S J]),
  ([N D E F,P B D F,P O R T,N E I L,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G A G,k B K S,k B T T,k B A J,k B A B,k F S F,k A G D,k F Q T,k D A F,k F R I,k D K T,k B D S,k A Q D,k B K B,k G A K,k F R E,k D O K,k E I D,k B Q E,k F L T,k D I R,k B Q B,k D O F,k F O S,k E I A,k D J G,k B L A,k F A A]), ([P G I L,P B D F,P L M Q,P D E F,P L M T],[k A A D,k A A I,k A A K,k A A S,k D O F,k D T O,k F O S,k E G R,k B L G,k B O K,k D K L,k F I K])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P B D F,N E I L,P O R T,P L M Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k G A G,k G A L,k B J A,k F Q A,k B T T,k B A B,k F S F,k A D T,k F Q T,k B B L,k B T K,k F R I,k D M F,k G A M,k D J B,k E O L,k B Q B,k B R I,k B Q G,k B Q M,k D I R,k D I T,k E G Q,k D G R,k F O J,k F O L,k D M T,k B O I,k B L S,k F I O,k D L A]), ([N E I L,P L M Q,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k G A G,k G A O,k B J A,k B K S,k F Q A,k B T T,k B A B,k F S F,k A D T,k F Q T,k B B L,k F R I,k D M F,k G A I,k B E J,k E O J,k E O O,k B R S,k B S G,k D O L,k E I D,k B Q E,k F M A,k D I R,k B Q A,k B Q B,k F Q K,k D O F,k D J O,k E I A,k F A S,k B L A]),
  ([P L M Q,P O R T],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k G A G,k G A Q,k B T T,k D J I,k E T T,k F Q T,k A G Q,k D J G,k B M I,k F O S]), ([P G I L,N L M Q,P L M T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B B R,k D A G,k A A M,k F L S,k D G G,k D O G,k D Q Q,k D S K,k D T Q,k F O Q,k A T Q,k E B D,k E I A,k B G A,k B K G,k B L G,k E B J,k B L A,k D F G,k D J F,k E S T,k E T A,k B K S,k B S B,k E D I,k E O E,k F S E,k B E J,k F I A,k D K J]),
  ([P D E G,P L M T,N L M Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G A S,k B B R,k D A G,k A A M,k B Q B,k A T Q,k D Q B,k E B O,k D I Q,k E G Q,k E B J,k D O A,k F S E,k B S B,k E L S,k F L Q,k E I D,k B Q E]), ([N F J K,N D I L,N I M Q,N D E G,P L M T,N E I M,P E G M,N E F G,N F M Q,N B M Q,N A M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k F Q B,k A R A,k B A T,k B O Q,k A A M,k B A B,k A T Q,k A R E,k E B J,k A R I,k B S B,k E G L,k E L S,k E T G,k E I B,k B L A,k B F G,k B K D,k E D Q,k E D K,k F R S,k D D T]),
  ([P J K Q,N E I M,P L M T,N I M Q,P F J K,N F M Q],[k A A A,k A A I,k A A K,k A A L,k A A S,k E T G,k F I F,k F J D,k B L A,k A K Q,k E G T,k A K R,k D O A,k B O K]), ([N E I L,P L M T,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G A T,k B B R,k B T L,k D A G,k B J A,k B K S,k B E A,k A A M,k B A I,k A T Q,k A D T,k B T S,k D G Q,k D Q B,k E A R,k E B D,k E B O,k B A G,k E B J,k D M G,k B K Q,k D J M,k A L O,k F L R,k B K L,k E T E,k B M O,k B R M,k E R T,k G B A,k G B B,k B T D,k E O K,k F S B,k D D T,k E J I,k B E K,k E D G,k D G D,k B O K,k F G I,k D A L,k B J J]),
  ([P A B D,N F G J,N E M Q,N D E F,P L M T,N I M Q,N D E G,P D F I,P D G I,N A E I],[k A A K,k E D F,k A A T,k F R R]), ([N F I L,P G J K,P L M T,N E M Q,P E L M,N B E I,P F G I,N D F J,N I M Q,N D E G,P D G I,N A E I,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k F G I,k F Q B,k B G O,k B L S,k B E A,k A A M,k B A I,k A T Q,k A B Q,k A G B,k B T S,k B A G,k E B J,k B G E,k G B E,k D R G,k B E J,k F L R,k E G O,k B L J,k F R T,k F B D,k B M O]),
  ([N J K Q,N D F J,N L M Q,P L M T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G A S,k G A T,k G B D,k B B B,k D A G,k B E A,k A A M,k B M I,k B R I,k D F Q,k D J I,k D M Q,k E T I,k F F T,k A T Q,k B T S,k D T M,k E A R,k E B O,k D J T,k E B J,k E S M,k B G T,k B O A,k B T D,k E D R,k E O A,k G B F,k D R T,k F I J,k F L J,k D E J,k B J Q,k E M O,k F J F,k D F L,k D M L,k E G M,k B E K,k D B K,k E B T,k E Q A,k B I L]), ([P F J K,P L M T,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G B D,k D A G,k A A M,k B A I,k D M Q,k E T I,k F F T,k D G Q,k D T M,k E A R,k E B O,k B A G,k D J T,k E S M,k E M T,k G B G,k E G J,k F B K,k F I F,k F J D,k B F A,k A Q K,k A Q J,k D B T,k B I R,k D R T,k B L S,k D F F,k D K S,k A B O,k B E J,k B G D,k D B K,k E Q D]),
  ([P A B D,N E M Q,P J K Q,N A E I,P E M T],[k A A A,k A A K,k A A L,k F B K,k D B K,k E D M,k E Q D,k B I O]), ([P O R T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G A R,k B E D,k B T T,k B B R,k D A G,k F Q T,k A T Q,k D T M,k E B O,k B A I,k G A S,k G B D,k G B I,k E B J,k B A G,k B R I,k D F Q,k D J I,k D M Q,k F F T,k B M A,k B S B,k F B K,k G B J,k E G S,k B E G,k D Q E,k E M J,k F L Q,k B R J]),
  ([N I M Q,P J K Q,N A B D,P L M T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A A M,k B A D,k B A I,k D A G,k G A S,k G B D,k G B I,k B A G,k D T M,k B R I,k D J I,k D M Q,k B M A,k F B K,k E G S,k B E G,k D Q E,k E M J,k F L Q,k B R J]), ([P M Q T,P B D G,P J O R,N E G J,P D E L,P L M Q,P L M T],[k A A G,k A A O,k A A R,k F S F,k B D L,k A A M,k A I D,k B K K,k E B M,k D M E,k F M T])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P G J K,P F G I,N F J K,P L M T,N E M Q,N A B D,P J K Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A O I,k F B I,k G B L,k A S M,k F Q A,k A R A,k B G Q,k B O Q,k A A M,k B A B,k A O J,k A M I,k B S G,k A K B,k E B M,k E B O,k B B L,k A D E,k F A D,k D A G,k B R S,k E B Q,k A M S,k F M B,k F M A,k D M F,k B L F,k B Q T,k E O K,k B E K,k G B M,k F R J,k B S E,k F E K,k F M M,k B L A,k D Q A,k E J A,k A F M]), ([P D E G,P E G J,P L M Q],[k A A A,k A A B,k A A I,k A A K,k A A S,k A T J,k D J A,k E I D,k B A B,k D O M,k B T G]),
  ([N F G K,N M Q T,P E G K,N E I Q,N G K R],[k A A A,k A A B,k A A I,k A A O,k A A S,k B R O,k F Q A,k A A M,k B A B,k F R J,k B B L,k F A O,k B R L]), ([N B I J,N A B I,P D E J,N E F G,P E F J],[k A A K,k E D K,k E I B,k B F G]),
  ([P B I J,P D E J,N E F G,P E F J,P J K R,P J K Q,P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k E L D,k E M F,k A T J,k A A M,k B A B,k D O M,k D E D,k B Q T,k B S F,k A B G,k D I F,k E D S,k B F G]), ([N K R S,P B D F,N M Q R,N E M Q,P L M T,N E F G,P J K Q,N F J K],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B S E,k D A G,k A R A,k B O Q,k A A M,k B A B,k F E M,k A M S,k A Q T,k E B M,k B S J,k B L A,k G B T,k E I B,k G B S,k B J T,k D D S,k F E I,k E J F,k B M E]),
  ([N M Q T,P E G K,N E M Q,P J K Q,N F J K,N A B D,P L M T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A O A,k B D O,k G B L,k E B E,k F Q A,k B O Q,k A A M,k B A B,k F F T,k E B K,k A M I,k B B L,k B R E,k B T K,k B J A,k F E L,k B R S,k A D T,k G B R,k D M F,k E R T,k E O I,k B E G,k G D A,k F R J,k A M R,k D O L,k F A S,k B L D,k B L A,k E J B,k G B S,k D D S]), ([N G J K,N E M Q,N A B D,P J K Q,N F J K,P L M T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G B L,k A T J,k A S Q,k B M A,k B Q E,k B R J,k A A M,k B A B,k A M I,k A S O,k E B O,k A M G,k D A G,k B J A,k G B Q,k A D T,k B K L,k D M F,k G D B,k D O O,k E B G,k B S F,k B T G,k E J E,k E O G,k B E G]),
  ([N E M Q,N F J K,P L M T,N A B D,P J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G B L,k G D D,k F Q A,k A A M,k B A B,k A M I,k G B O,k E B O,k B B L,k B R I,k D A G,k B R S,k A S E,k D O G,k E A T,k A L R,k E B B,k E I A,k B L A,k F A B,k F E A,k F R J,k B S E]), ([P I Q R,P D E G,P E J K,P J K R,P J K Q],[k A A G,k A A K,k A A O,k A A M,k D Q A,k E B B,k E K O,k E S Q,k F D I,k D I T,k F O O]),
  ([P D E G,P G J K,P J K R,P L M Q,P L M T,P E J K,P J K Q],[k A A D,k A A G,k A A I,k A A K,k A A S,k G D F,k F E A,k F M M,k D I R,k B Q B,k D O F,k F O S,k B F E,k D J G,k E T T,k F D I,k B K S,k D D Q,k E K J]), ([P G I Q,P G J O,P B D G,N F J O,P K O S,N K M R,P E G L,P I L R,P I M R,P F G I,P A F G,P D G I],[k A A E,k A A G,k A A I,k A A O,k A A S,k D G A,k E E O,k E F B,k A A M,k B A B,k D E D,k D F T,k F Q Q,k F Q R,k D A J,k F F G,k F Q O,k B M R,k F R K,k E M B,k B S I,k F O F]),
  ([N E G J,P J K R,N F J O,P K O S,P J K M,P L M T,P J K Q,P A F J,N A B D,P E F J,N D E J],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k G B L,k A K D,k A G T,k B L A,k B Q E,k A A M,k B A B,k A D E,k B E K,k E B M,k E B O,k F E K,k F M S,k D A G,k G D G,k B K G,k B K K,k D S J,k A S B,k B M I,k B R I,k F M I,k A S A,k D L R,k B K M,k F M K,k A L S,k D S T,k F O E,k G D I,k F M M,k D G O,k D T L,k E F K,k F A Q,k B R Q]), ([P I Q R,P E G J,P D F J,N A B D,P J K Q,P L M Q,P E J L],[k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k A A M,k B A B,k D Q A,k D R D,k D T L,k A F M,k A J R,k F A M,k F A T,k B R J,k B S F,k B T G,k E J E,k E O G,k B E G]),
  ([P D F G,N D I L,P E I Q,P L M T,P L M Q,N D E J,N G K O,P F G J],[k A A A,k A A B,k A A I,k A A K,k A A S,k E O G,k A T J,k B A B,k B T G,k D T D,k F Q J,k E M J,k D J O]), ([P J L M,P B D F,P E I Q,P L M Q,P D F J,P L M T],[k A A A,k A A B,k A A I,k A A K,k A A S,k A T J,k D T D,k F Q J,k E G S,k D J O,k D M O,k B K S])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D F G,N G K O,P J K R,P B F J,P E I Q,N D E F,P L M Q,P D F J,P L M T,P E J K,N A B D],[k A A A,k A A G,k A A I,k A A O,k A A R,k A A S,k A I T,k B E G,k A A M,k A M F,k B A B,k G D M,k B S F,k B T G,k E I F,k E J E,k A F D,k D D S,k D M S,k F F I,k E G S,k A B D,k D M O,k B K S,k E R S,k B E R,k B F G,k A E M,k E E L,k E M E,k D E D]), ([N G I Q,P J K R,P L M Q,P L M T,N D E J,P B F J,P D F J,N A B D,N I Q R],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A S,k A G I,k F M M,k B B G,k B L A,k A A M,k B R J,k F M O,k F E A,k G D O,k G D L,k D M F,k E Q J,k B E M,k A E D,k E R L,k D M J]),
  ([P D F G,P E I Q,P L M T,P L M Q,N D E J,N D I L,P J K R,P E G J,P G I Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k A T J,k A L J,k B A B,k D S J,k B R I,k D Q F,k E Q E,k F Q J,k D K B,k B T G,k F F F,k E O G,k B R J]), ([P J K R,N D E J,P D F J,P L M T,N A B D,P B F J,P J K Q,N F J O,P K O S,P J K M,P A F J,P E F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A S,k A G I,k G B L,k G D J,k B A T,k B L A,k A A M,k A L J,k B L B,k E B O,k D S K,k D A G,k B G R,k G D K,k F E A,k G D Q,k E E K,k D M J,k E R L,k B E M,k D M F,k G D R,k A I Q,k G D O,k E O Q,k A S O]),
  ([N D F G,N B E F,P L M T,P D F J,P L M Q,N E I J,P E I Q,N A B D],[k A A I,k A A S,k A I T,k B E G,k B A B,k E G S,k G D M,k D M O,k B S F,k B T G,k B G J,k E J E,k E R S,k D D S,k B E R,k A B B]), ([P F G J,P E I Q,P L M T,P L M Q,N D E J,N D I L,P D F G,N F I L],[k A A I,k A A L,k G D L,k F G M,k A S O]),
  ([P E G I,P K R S,P J O R,P G I Q,P B D G,N E G J,P K M Q,P L M T],[k A A E,k A A I,k A A K,k A A O,k A A S,k D I R,k A A M,k A T M,k D S K,k B K K,k D S I,k B M I,k F M F,k D M A,k F Q M]), ([N D E J,N M Q T,N A B D,P L M T,N F J K,P J K Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A S,k B D O,k A O M,k F Q A,k A R A,k B G Q,k B J F,k B L A,k B M A,k B O Q,k B S A,k A A M,k B A B,k A O O,k B S G,k B B L,k A D F,k B R S,k D G B,k G D S,k B S E,k F R J,k D M R,k D Q S,k D T B,k F A B,k F A S,k A E M,k B E M,k G D T,k D M F,k G E A,k B R J,k D Q R,k D S Q,k F M A,k B E K,k G E B,k B K G,k B Q B,k D J G,k F O S]),
  ([N F G J,P D E J,N F J K,N M Q T,P L M Q,N D I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k E O F,k F Q A,k E I A,k B A T,k B R J,k A A M,k B A B,k D O F,k B R K,k E O K,k B B L,k B Q B,k A G S,k B Q Q,k D I R,k F M A,k F M B,k F R J,k B Q T,k B Q S,k E J A,k F M M,k A F M,k D Q A]), ([P D F G,N K R S,P D E J,P L M T,P E G K,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A T J,k D J Q,k A A M,k B A B,k A T L,k A L T,k B G L,k E S J,k B T K,k E B I,k A M A,k D J B,k A D A,k A I G,k A F T,k D F Q,k E R S,k E R T,k G B D,k B T G,k B G M,k B R O,k D O M,k F Q J,k F E E,k E D L,k D J O,k E K Q,k F D T,k D E A]),
  ([N K R S,P D E J,P L M T,N A B D,P J K Q,P F G J,N F J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k B S E,k G D E,k A T K,k D J Q,k A R A,k B M A,k B O Q,k F G R,k A A M,k B A B,k A L T,k B G L,k A Q T,k A K D,k A S O,k D T M,k E B I,k B S J,k B T K,k A M A,k D A G,k A D A,k G B Q,k D F O,k B K L,k G E F,k B E G,k B L J,k E R T,k G B T,k E I B,k G B S,k B J T,k D D S,k E J F,k E J J,k B M E,k G D T,k F E D,k F D R,k E K Q,k D E A]), ([N D F G,P K M Q,P E F K,P L M T,P D F J,P L M Q,N A B D,P D E J,N B I J,P E F J,N G K O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A S,k B E G,k B L J,k F Q A,k A E B,k B A B,k A E A,k B B L,k B S J,k B T K,k A E S,k A E T,k D M O,k E R T,k G B S,k D D S,k E J F,k E J J,k B M B,k G D T,k F A J]),
  ([N M Q T,N F J K,N A B D,P J K Q,P L M T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k B D O,k G E D,k A O M,k A T J,k F Q A,k A R A,k B G Q,k B M A,k B O Q,k A A M,k B A B,k A E B,k D J Q,k A O O,k A Q T,k B B L,k B T K,k A E A,k A L T,k A D F,k B Q Q,k A M A,k D G B,k A F A,k A I G,k A D T,k D M F,k G E E,k A K D,k F G M,k G E G,k G B Q,k A S O,k F R J,k B K L,k D O L,k D S R,k E I B,k B J T,k G E I,k E O G,k E O I,k B T G,k G B R,k F Q J,k D J O]), ([N F J K,P J K Q,P L M T,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k G D E,k G E J,k A T J,k A R A,k B M A,k A A M,k B A B,k B D L,k B S G,k D T M,k E B M,k D A G,k D O O,k D R A,k D T E,k E B G,k F S F,k B S F,k B T G,k E J E,k E M Q,k B E G,k D S S,k E O G,k B R Q,k B R J,k D Q I,k E S B,k F M T,k B K K]),
  ([N E I Q,N D E G,P D F G,P L M Q,N A B D,P G K Q,P J K Q,P F J K,P E G L],[k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k A F Q,k A F T,k F A I,k F A Q,k B T T,k A A M,k B A B,k F A E,k A G M,k E B M,k B R Q,k A G K,k F A F,k B E J,k F O A,k E J D,k B K L,k A F M,k D O O,k D Q A,k G B R,k F D T]), ([P B D F,N K L Q,P D F G,P E I Q,P L M T,N D E G,P F J K,P L M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A F Q,k D L D,k B K G,k B T T,k A A M,k B A B,k B A I,k A I O,k D S J,k D T L,k B T K,k B M J,k B R I,k D K G,k D K E,k E G O,k F M O,k D M O,k B K L,k B G J,k B K S,k E S A,k E S B,k D J O,k B F I,k B A K,k F O I,k E E L,k F R G,k B R Q,k D E D,k B R O,k E J D,k E M D,k D D S,k B E T,k A B B])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D F J,P L M Q,P F J K],[k A A B,k A A I,k A A K,k A A S,k E M T,k E O J,k B A A,k D J S,k D M F,k A M D,k A D T,k B J B]), ([N D E G,P D F G,N A B D,P J K Q,P L M T],[k A A A,k A A D,k A A G,k A A I,k A A O,k A A S,k A F T,k G E K,k A T K,k B K G,k A A M,k G B I,k D S K,k E B I,k G E O,k A S B,k B R I,k A I O,k B E J,k A S A,k F T D,k B M L,k B K M,k G E M,k A S R,k G E L]),
  ([P E G L,P E F G,N E F J,P D E G,N A B I,N E I L],[k A A I,k A A K,k A L K,k A L L,k E D D,k B R I,k B F I,k D G R]), ([P D E F,P E F G,P B D F,P L M T,P L M Q],[k A A I,k A A K,k G A M,k D G R,k B R I]),
  ([N G K O,N A B I,P D E G,P L M T,N E F J,P B D F,P L M Q,N E I L,N F G K,N F G O],[k A A D,k A A E,k A A I,k A A S,k B O I,k A O K,k B G J,k B A B,k G E R,k G E S,k A B B,k B S J,k B Q K,k B F I,k B J T,k B E S,k E D D,k E I R,k B Q B,k D D L,k D O F,k B F E]), ([P B I L,N E F J,P L M Q,P B D F,P D E G,P D F G,P L M T,N E I L,N F G O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B G J,k B T T,k A A M,k A F M,k D O R,k B A B,k D D S,k E K L,k D Q A,k B S J,k B T K,k A B B,k D O J,k D K G,k B E S,k G E T,k F M O,k F O A,k D I R,k D J D,k B Q B,k B Q K,k D O F,k F O S,k G A M,k B F E,k D K L,k D D L,k F J I,k E I R,k B J T]),
  ([N I Q R,N D E F,N D F K,N E I Q,N M Q T,P E F I],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A S,k F D Q,k F Q A,k B T T,k A A M,k B A B,k A Q M,k B B L,k B K F,k B M B,k A K T,k F K A,k B J T,k F A J,k F D R,k F R J,k B M E]), ([N D E F,N D F K,N E I Q,P D E G,P J K Q,P B D F,P L M Q,N E F J,N D F J,N F I J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A S,k A F R,k F S F,k A G M,k B F I,k B J O,k F Q A,k B T T,k A A M,k B A B,k B L A,k G F B,k B B L,k D G O,k D Q A,k E B B,k B M B,k E F G,k E K S,k E S Q,k D E K,k F O O,k F J I,k B J T,k E T R,k F D G,k F R J,k B M E]),
  ([N E I Q,P D E G,P L M T,P L M Q,P B D F,P J K Q,P D F G,P F J K],[k A A B,k A A D,k A A I,k A A L,k A A R,k G B Q,k D L F,k F A I,k A Q S,k B B E,k A M G,k B Q E,k A I S,k A Q R,k A S S,k A O B,k A T A,k D K K,k G F A,k E J D,k E J F,k G F D,k G A M,k G E S,k A S B,k B O J,k A S A]), ([P D E F,N I Q R,P D E G,N F G K,P B D F,P L M T,P L M Q],[k A A I,k A A K,k A A L,k A A O,k G A M,k G E S,k B T T,k B Q B,k B O I,k D I R,k F M O]),
  ([N G I L,P D E G,P L M T,P L M Q,P B D F,P D F G,N F G O,P F J K,P E I Q],[k A A B,k A A I,k A A K,k A A S,k F G F,k B M I,k B A B,k D K E,k E G O,k A G Q,k D M O,k D J O,k E S A,k F O I,k G F A,k B Q K,k E I T]), ([P D F G,P J K Q,P L M T,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k G E K,k G E Q,k A T K,k B B E,k B T T,k A A M,k B A B,k B A I,k G B I,k E B I,k B S J,k B T K,k G B Q,k G E O,k B Q F,k B E J,k A T A,k D K G,k G F E,k D K K,k D T L,k G F G,k G F F,k A R T,k D O F,k F M D,k F O S,k A R S,k B F E,k D J D,k D J G,k D K L,k D D L,k E R R,k E T T,k F I L,k E I Q,k B F I,k B K S,k D F A,k E F D,k B A K,k D G I,k F R G,k F J I,k B M E,k B J T,k F D G]),
  ([P D E G,N D F G,P L M T,P L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A F R,k F S F,k B L G,k F Q A,k B T T,k A A M,k B A B,k D T O,k E B M,k B B L,k B T K,k A S B,k B Q B,k D J B,k A S A,k E G Q,k B Q G,k B L L,k D M T,k B O K,k D I D,k F I Q,k B Q K,k D J D,k E I T,k F O A,k A F M,k B L J,k D Q A,k F I O,k F J S,k F R J,k B Q J]), ([N B F L,N E F Q,N F Q R,N K R S,N D I L,N A B D,P E J L,P D G K],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A S,k A J Q,k E I J,k B A B,k A J O,k B L A,k B T K,k B E O,k F D B,k E I L,k A E I,k B T F,k B E K,k E O D]),
  ([N E F I,P B L M,N K R S,N D E G,P L M Q,N E I L,N F Q R,N A B D,P E J L,P E G K,P D E F,P L M T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k A K M,k B J A,k B K S,k B O K,k A A M,k B A B,k A D T,k D M T,k F K O,k F L L,k B O S,k D M F,k D A J,k D I O,k F B S,k B M Q,k G F K,k A F F,k D D I,k D O D,k B F D,k E B S,k F K J,k B F J,k B T F,k E R O]), ([P B I L,N E I L,N K R S,N D E G,P F J K,N I Q R,P D E F,P L M Q,N F Q R,N A B D,P E J L,P E G K,P L M T],[k A A B,k A A K,k A A S,k A F L,k D D S,k A F K,k G F L,k D I D,k E D B,k F J T,k B F J,k B T F,k E S B])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N E I L,N K R S,N A B D,P D E F,P L M T,N D E G,P F J K,N I Q R,P L M Q,P F G K,P E I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A T J,k B J A,k B K S,k B T T,k A A M,k B A B,k A D T,k D J O,k E K F,k D M F,k F Q J,k D O E,k B Q T,k F K K,k B K L,k G F M,k E I S,k B O S,k F L A,k D I D,k B O K,k A F E,k F L L,k D I O,k F B S,k G F K,k B M Q]), ([P E I L,P D E F,P L M T,P B E F,P L M Q],[k A A I,k A A K,k A A R,k A A S,k D J J,k E T M,k A G B,k D I O,k B L S,k F L L]),
  ([P D E J,N B I L,P L M T,N B F I],[k A A A,k A A B,k A A I,k A A K,k A A S,k A T J,k E G T,k E J A,k B A B,k E A E,k B Q T]), ([P E G K,N B I L,N A B D,N K R S,P E J K,N I Q R,P D E F,P L M T,N D E G,P F J K,P L M Q],[k A A B,k A A E,k A A I,k A A K,k A A S,k A M M,k A D O,k E I S,k B A B,k A M L,k A D M,k B O S,k B T K,k A L D,k G F Q,k D L K,k A K J,k G F O,k F D T,k F E A,k B M Q,k B T F,k E J I,k E O D,k B E K]),
  ([N B I L,P F I L,P D G I,N A B D,N G L M,N D E G,N K R S,P D E F,P L M T,P F J K,P L M Q],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A F E,k F T R,k B F F,k B T T,k A A M,k A Q G,k E A I,k D G B,k D M T,k E A L,k B R G,k A B E,k G F R,k E I K,k B L A,k G F S,k A I B,k B K L,k B E L,k F M O,k F M R,k E K G,k F K O,k D D K]), ([P F I L,N K R S,N D E G,P L M Q,N A B D,P D E F,P L M T,P D G I,P F J K,P E G L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A T J,k A D O,k D I A,k B A T,k B T T,k A A M,k B A B,k D M T,k F L L,k A D M,k D I O,k G F Q,k E T L,k G F T,k A F L,k E K I,k A F K,k D O E,k F K O,k F M R,k B K L,k G F L,k B L B,k B Q T,k E G T,k E A D]),
  ([P B I L,N K R S,P F J K,N D E G,P D E F,P L M Q,N A B D,P L M T,P E F I],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k A G F,k A Q S,k D I D,k D I E,k A A M,k A F M,k B A B,k D D S,k D J I,k F I T,k F L I,k D Q A,k E D B,k B Q T,k B F K,k G F M]), ([N E G K,P D G L,N A B D,N G I Q,N D E K,N D E G],[k A A G,k A A L,k A A O,k A A R,k A I B,k B K L,k B T T,k A A M,k B E L,k F M O,k E B M,k D Q A,k F O A,k E L A]),
  ([N K R S,P D E F,P L M Q,N A B D,P L M T,N D E G,P F J K,P F G I,P F G L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A Q S,k A D O,k A A M,k B A B,k D T O,k A D M,k B R E,k A S B,k B M I,k G F Q,k A S A,k B J A,k B K M,k A D T,k G G A,k D M F,k B O K,k D I D,k D I E,k G G B,k F I Q,k F I T,k F L I,k B F F,k E I S,k E J B,k B M R,k B Q T,k B O S,k E J A,k F L A,k B L A,k F L D,k G G D,k G F S,k D E A,k E K M,k E L B,k F B S,k G F K,k B M Q]), ([P F I L,P K M Q,P F J K,N A B D,P L M Q,P L M T,N D F G,P K R S],[k A A B,k A A G,k A A O,k A A S,k F T R,k G F J,k A A M,k B A I,k B E F,k F R G,k B A G,k B E E,k F T Q,k B D R,k B A Q,k E A M,k B A E,k B D D,k E A J]),
  ([P D E F,P F J K,P L M T,N A B D,P L M Q,N D F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A S,k F T G,k G E O,k B E G,k G F J,k B L G,k F Q A,k A A M,k B A B,k B A I,k G A M,k B B L,k A S B,k A S A,k B L L,k G G E,k F R J,k G G F,k B O K,k D I D,k F I R,k F I S,k F R G,k B S T,k B A K,k F T M]), ([P L Q T,P K R S,P L M Q,N D F G,N A B D,P E F L,P F J K,N K Q S,P D F I,P L M T],[k A A B,k A A I,k A A L,k A A O,k A A R,k A A S,k B E G,k A I L,k A I M,k G F J,k G G G,k A A M,k B A L,k D Q L,k B A B,k B A K,k F G L,k D L A,k A S A,k B L L,k F I Q,k F T L,k B M R,k B D F,k F R J,k B D G,k D S E,k D T E,k F T F,k E B L,k E S A,k A S Q,k B J S,k B T I,k F K B]),
  ([P K R S,N F I L,N D F G,P F J K,P L M Q,N A B D,N K Q S,P L M T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A S,k G B K,k B E G,k G G G,k A Q S,k A T J,k B L G,k A Q E,k B L S,k B T T,k A A M,k A T M,k B A B,k B A I,k F Q G,k A Q R,k A T I,k A Q D,k B D K,k D K M,k B T K,k A T R,k F G G,k B K B,k A T T,k G G I,k D L B,k F R G,k D S B,k F I R,k B J S,k D L A,k F Q M,k A O T,k A T S,k F J J,k F M G,k B K A,k B T I,k B L J,k D F J,k F G K,k D R L,k B G E]), ([P F G J,P F J O,P B D F,P E F L,P F J K,N F I M,N F I L,N F Q R,P J L Q,P G J L,N K R S,P K L Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A S,k F G J,k F I M,k D T R,k B L S,k F G M,k F Q A,k A A M,k B A B,k B G S,k B T A,k B T F,k D L A,k E J T,k B B L,k E E Q,k F J L,k F J Q,k D M S,k B S T,k D E D,k F Q Q,k F Q R,k F K Q,k D A E,k F F E,k F Q O,k B M F,k F R K,k E M A,k B T J,k F K T]),
  ([P K L Q,N F Q R,N G I L,P L M T,N D E F,P B D F,P F J K,N F I L,N D F G,N K R S,P J K Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A S,k G B I,k B B A,k A T J,k D S B,k F I R,k F Q B,k A Q E,k A S B,k B L S,k B T T,k A A M,k B A A,k B A B,k B J S,k A Q D,k A S A,k D K R,k D L A,k E J T,k A S F,k B T K,k B K B,k B L L,k F Q J,k D M S,k B L M,k B T G,k G G K,k B J J,k D R L,k D R O,k F E T,k F F A,k B L J,k B L K,k F M J,k F M R,k A T D,k F Q Q,k F Q O,k F F B,k F O G,k B L O,k D A A,k F O K]), ([P E F G,N M R T,N L R S,N G L R,N D F G,P F G M,N E Q R],[k A A E,k A A I,k A A L,k A A S,k F F A,k D A K,k B A B,k F F J,k B T K,k E S D,k E R T,k B L O,k B L J,k F O K,k F O G,k D A A])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N M R T,N E Q R,N L Q T,N F I L,N D E F,N L R S,N D F G,P F G M,N K L Q,P F G L,P F J O,P B D F,P E I Q,P F J K],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A S,k D A K,k A Q E,k A A M,k B A B,k F F J,k A Q D,k B K S,k E S A,k B K B,k B F I,k F F E,k E E L,k B M F,k D E D,k E M A,k F K S,k F K T,k A T F,k B L R,k A O L,k G G M,k B J J,k F G I,k F G M,k B T A,k B T J,k F R F]), ([N L M R,N L R S,N D F G,N F I L,N A B D,N D E F,N K R S,P L M T,N F I M,P F J K,P F G L,N G I M,N I Q T],[k A A B,k A A E,k A A L,k A A O,k A A S,k G B I,k B T M,k D A J,k B T T,k A A M,k F Q R,k F J O,k F J Q,k F M L,k A T G,k B T F,k B L J,k A T F,k F G I,k F J M,k B L R,k B J J,k B M Q,k E R T,k F E G,k D M O,k F R T]),
  ([N I L R,N F I L,N D F G,P L M T,N A B D,N K R S,N D E F,N G I L,P F J K],[k A A B,k A A E,k A A I,k A A L,k A A O,k A A S,k B J E,k B E G,k F J L,k G B I,k B T T,k B A B,k A E F,k B T F,k F M J,k B T K,k D M F,k F G I,k B L J,k B J J,k F J K,k E R T,k B M Q,k A I I,k D M O,k B L E,k F R T]), ([P L R S,N E Q R,N D F G,N A B D,P D G L,N D E G,P E F G,P I L R],[k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k B L G,k A A M,k B A B,k D O S,k D T J,k F Q Q,k B R E,k B T K,k D R J,k E J B,k E R T,k G G D,k B L J,k E S G]),
  ([N E I L,P M R T,P F G L,P E F G,N G L M,N D F G],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B K S,k E S D,k D G S,k B T T,k A A M,k B A B,k B F T,k E B M,k B T K,k A B J,k E R T,k B L J,k F M R,k F O A,k F Q O,k F A F,k D F A]), ([N E Q R,P G J K,N D F G,P B D F,P L M T,N F I L,N K R S,N A B D,N D E F,P F J K,P F G L,P E F G,P F G M,N D E G,P I L R],[k A A I,k A A L,k A A O,k A A S,k G B I,k D R Q,k F E T,k B J D,k B T T,k B A B,k A E F,k B M R,k D M F,k G G S,k G G M,k G G T,k A I I,k D M O,k D T F,k B L E,k F M R,k F R T,k B L J,k B M Q,k F E S]),
  ([N F G J,P E F G,P L M T,N F I L,N A B D,P J K Q],[k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k G E K,k G F I,k B L S,k B R J,k B T T,k A A M,k B A J,k B A A,k B A B,k F G T,k G B I,k A F S,k A I T,k B E G,k B F S,k B L G,k B E F,k E B M,k A S R,k G G G,k A I R,k D R F,k D R I,k B E E,k B E K,k A S A,k A S F,k E A O,k B L L,k B L M,k G G J,k D R O,k G G R,k B M R,k G I A,k D F T,k D M S,k E F A,k E K D,k E K E,k B M Q,k F O A,k B L J,k F A E,k F J S,k D T L]), ([P E F G,N F I L,P J K Q,P L M T,N A B D],[k A A B,k A A G,k A A I,k A A O,k G E K,k G F I,k G I B,k B L S,k A A M,k G B I,k B E G,k A K F,k D R K,k D S D,k F A I,k G G J,k D T L,k B T F,k F F D,k F J T,k D M S,k E J T]),
  ([N B E Q,P E F L,P L M Q,P F J K,P J K R,P B D F,P D F I],[k A A G,k A A I,k A A O,k A A R,k A A S,k E J T,k A A M,k B A B,k F J T,k E B M,k D T L,k F K F,k F A K,k E K A,k B M F]), ([N E I Q,P F L Q,P B D F,P E J K,P J K R,P L M Q,P E F L],[k A A G,k A A I,k A A O,k A A S,k F E A,k F A K,k A A M,k B A B,k D Q A,k B M F,k E K T]),
  ([N F I L,P J K Q,P L M T,N A B D],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k G B L,k G E K,k G F I,k G I D,k A Q E,k B L S,k A A M,k B A I,k G B I,k B E G,k B L G,k A Q D,k B E F,k E B M,k G E O,k G G G,k D K R,k D T O,k B E E,k A G J,k B J J,k B J L,k B J M,k B K B,k E A O,k B L A,k F G I,k A O E,k G G J,k B T F,k G G R,k F E K,k F K F,k G I E,k A L E,k G I F,k D M S,k D S G,k D T L,k F F D,k G G L,k F J T,k B J S,k D L A,k B A K,k F Q Q,k G G O,k G G Q,k F Q O]), ([N G J K,N M Q T,P F I J,N J K R],[k A A A,k A A B,k A A I,k A A O,k A A S,k B T F,k D T T,k A A M,k B A B,k F R J,k B B L,k E A B,k B S T]),
  ([P J K Q,P L M T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A S,k G E K,k G F I,k G I G,k A A M,k G B I,k B E G,k B L G,k A Q B,k D Q K,k D R T,k F L L,k E A F,k G G G,k D T O,k A Q A,k A G D,k B J O,k B J I,k B M I,k D L K,k B K S,k A G O,k D M O,k E T M,k A E Q,k D S G,k F K L,k G I I,k E O A,k B E K,k E G M,k D D A,k D M K,k B E T,k E R O]), ([N D F G,N E F I,P F L M,P L M T,N A B D],[k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k A A S,k B E G,k G I J,k B L G,k B O K,k A A M,k D L L,k B B B,k D T Q,k F I I,k A T Q,k B M I,k G B I,k E B J,k G G G,k B O A,k B T D,k E M O,k E O D,k D M K,k B E K,k E G M]),
  ([N D F I,P L M T,N A B D],[k A A I,k A A R,k A A S,k B E I,k G I J,k B L S,k A Q B,k D R T,k F I I,k A Q A,k G B I,k G I K,k F I K,k A I K,k D K L,k B M I,k F O S]), ([P F L M,P D F G,P B D F,P L M T,N F G O,P F J K,N K L Q,P D J K,P E J K],[k A A B,k A A K,k A A S,k D L L,k G B I,k A J B,k E R M,k G E S,k E M O,k E T S,k F A K,k G E M,k D J G,k G F G,k F O S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P G I L,N D E F,N K L Q,P E F I,P F J K,P B D F,P L M T,P D F G],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G A S,k A Q S,k B T T,k A A M,k A S E,k A R T,k B A I,k D O G,k D S K,k F O S,k E A T,k A Q R,k E B B,k A R S,k B F E,k B G G,k B K G,k D K L,k D D L,k D F M,k D J G,k E I Q,k E R R,k E T T,k G F B,k B F I,k B K S,k D F A,k E F D,k B A K,k D G I,k F R G,k F J I,k B M E,k B J T,k F D G]), ([P E I Q,N G I L,P B D F,P D F G,N F G O,P F J K,P L M T,N K L Q],[k G B I,k G E M,k G F G]),
  ([P D E G,N G Q R,N D E F,P D F G,P B D F,N E I Q,P E F I,P L M Q,N E I L,P L M T,N E F J,N F G O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k F S F,k B J R,k G F A,k F Q A,k B T T,k A A M,k B A B,k A Q R,k B F F,k B B L,k E J F,k B M B,k G F B,k D E A,k E K O,k E K S,k F J I,k B J T,k E T R,k F D G,k F R J,k B M E]), ([N D E F,P D F G,P B D F,P D J K,P E F I,P L M T,N F G O,P F J K,N K L Q],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k G B I,k G I O,k B T T,k A A M,k B A B,k A S B,k B R I,k G I Q,k E B M,k B T K,k A S A,k D K F,k A M G,k D K G,k F O O,k E S A,k G I R,k B K M,k F A Q,k B R Q,k D K I,k E J D,k F O A,k A F M,k D O O,k B K L,k D Q A,k G B R,k F D T]),
  ([P D F G,P B D F,P L M T,P F J K,P D J K,P E F I,N K L Q,P E J K,N D I L],[k A A B,k A A I,k A A K,k A A S,k G B I,k E O F,k E O M,k B A B,k G I M,k G I S,k B O S,k A D M,k A F Q,k A G L,k E I S,k G F Q,k G F A]), ([N E I Q,N D F G,P E F G,P F G L],[k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k F A F,k B T T,k A A M,k A M G,k B A B,k E B M,k B T K,k F O A,k E R T,k B L J]),
  ([N E I L,N F I L,N D E F,N D F G,N K L Q,P F G L,P B D F,P F J K,N A B D,P E F G,N D E G,N G I L,P I L T,P A D E,N G L M],[k A A B,k A A G,k A A I,k A A O,k A A S,k G J A,k A R R,k G G T,k E S A,k A S B,k B G J,k B K S,k A A M,k B A A,k B S S,k B J S,k A D B,k D F A,k A S F,k B A E,k D F T,k B A K,k B L M,k F Q Q,k G G O]), ([P L M T,N A B D],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k G I J,k G I L,k B T T,k A A M,k B A J,k B A A,k B A B,k B A I,k B B B,k D Q K,k B E F,k A T Q,k B O K,k B E E,k E B J,k B O A,k B Q R,k B S B,k B T D,k G B I,k F G I,k G E O,k A I R,k A J D,k B E J,k B E K,k B E M,k D M F,k G I T,k A I L,k B F S,k E M R,k G F J,k G G G,k D L Q,k D L T,k A B J,k B J J,k A S F,k D R O,k G J A,k B L M,k G J B,k D T L,k A I I,k D M O,k D T I,k B L E,k E B R,k B D B,k F R T,k B D A,k G G J,k B M Q,k G G R,k G I A,k D D G,k E J T,k E K B,k F J S,k F M O,k B L J]),
  ([N E F J,P D F I,P F G K,P E F G,N I Q R,N A B D,P L M Q,P E L M,N D F G,N D F J,N B E F],[k A A E,k A A G,k A A I,k A A O,k A A S,k A K F,k G J D,k B E S,k A A M,k D Q J,k A I R,k B T O,k D D E,k F R D,k B J D,k B E K,k E I I,k E I G,k B F B,k B M Q,k F E S,k F J S,k D F T,k E E T]), ([N B E Q,P E F L,N D E L,N I Q R,P F G K,P L M Q,P F J K,N A B D,P B D F,P D F I,P E L Q],[k A A B,k A A E,k A A O,k G J D,k E J T,k G I E,k A F D,k A A M,k B T O,k F J S,k F R D,k B M Q,k B T F,k E I G,k E O A,k B E K]),
  ([P E F G,P F G K,P E L M,N B E I,N D F G,N A B D,P F J K,P L M Q,N I Q R,P E L Q,P E G I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k B E G,k G J D,k G E O,k A E R,k A J S,k B J A,k D J S,k A A M,k B T O,k A E K,k D R S,k A K L,k F R D,k B L S,k G J E,k G J F,k D M S,k F E S,k F F D,k B M Q,k B T F,k D R K,k E O A,k B F S,k B E K,k E B R,k E I G,k D D E]), ([P D F I,N I M R,P F J K,N K R S,P F G J,P I M Q,P B D F],[k A A B,k A A R,k D K R,k D K Q,k F J Q,k F G I,k B T F]),
  ([N D F I,P D G I,P L M Q,N A B D,N D E F,N D E L,N F Q R],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A S,k G I L,k B L S,k A A M,k A Q B,k D R S,k F R D,k A Q A,k B J O,k F K L,k B O D,k B T F,k E M O,k E O A,k D M K,k B E K,k E G M]), ([P G J K,P L M Q,N D F G,N A B D,P F J K,P E I L,N I Q R,P E L Q,P E G I,N D E F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B E G,k B T T,k A A M,k D J J,k A M E,k D F O,k D M O,k D S J,k E T M,k A M D,k A S B,k B M I,k D S G,k D J S,k A S A,k E O A,k G J J,k B L L,k B E K,k A G E,k D K O,k A B R,k F G I,k B F S,k B G E,k E B R,k D R O,k G J G,k B L J,k F M O,k F M R,k E K B,k F F J,k D D G]),
  ([P L M Q,P F J K,N I Q R,P E I L,N A B D,P E L Q,N D F G,P E G I,N D E F],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k G J D,k B E G,k G J K,k A A M,k B A D,k A M E,k D S J,k E T M,k B L I,k F R D,k A M D,k B M I,k D S G,k B T F,k D J S,k F J T,k G J J,k E J T,k G J I,k D M S,k D T K,k F F J,k D A J]), ([P D F I,N A M Q,P E L Q,N B E I,N D F G,N A B D,N I Q R,P F J K,P F G Q,N B M Q],[k A A B,k A A E,k A A K,k A A L,k A A O,k A A S,k B E G,k G J D,k E L I,k B T T,k A A M,k D K O,k E L K,k B T O,k F R D,k A O G,k F J T,k F M O,k B T F,k B L J,k E O A,k F G I,k F J S,k B E K,k B F S,k B M Q,k E B R,k E I G,k E F O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P F J K,N D E F,N A B D,N I Q R,P E L Q,N D F G,P F G Q,P E G I,P E I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k G J L,k F Q E,k A A M,k D T G,k D A G,k B B T,k D G Q,k D Q B,k D T M,k E A R,k E L I,k E L O,k F B G,k G J M,k B M I,k B L S,k B L T,k F B E,k A Q F,k B J O,k F J D,k B O A,k B T D,k E M O,k E O A,k E L M,k B E K,k E G M]), ([P M Q R,P D F J,P B D F,P J K Q,P E I L],[k A A A,k A A G,k A A O,k A A R,k A A M,k D Q B,k D T M,k E L O,k F B K,k E G S]),
  ([N F J K,P E I L,P B D F,N K R S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k B S E,k A T J,k B D I,k B M A,k A A M,k A M G,k B A B,k B S D,k A M F,k G J Q,k D A G,k D M O,k E G S,k D T D,k F F I,k B S F,k D M S,k E I F,k A F D]), ([P L M Q,N B F I,N A B D,N D E G,P E I L,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k A T J,k B K G,k B J D,k B T T,k A A M,k D J J,k A M E,k D F O,k D M O,k E T M,k B T O,k A M B,k D S J,k F J A,k F J G,k F R D,k A M D,k A B T,k D I M,k D I O,k A R M,k D I J,k D I K,k D J S,k F K O,k B S Q,k A I J,k E O B,k D A J,k B L A,k B E M,k F L O,k D M F,k F B O,k F B Q,k F B R,k B M S,k F M J,k B T F,k F L M,k B G I,k E M L,k F B M,k B E K,k B M Q,k E I E]),
  ([N B E I,P E I L,N A B D,N D E G,P D E F,P F L Q,P B E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k G J D,k A E L,k A T J,k B K G,k D I J,k B T T,k A A M,k D J J,k G J S,k A M B,k E R Q,k F R D,k D A G,k A I G,k B F A,k D G Q,k D Q B,k D T M,k E A R,k A I F,k A B A,k E F M,k E G G,k F B G,k E S M,k B E M,k E F R,k A B T,k D B T,k E L L,k F L K,k F D A,k G F K,k F M J,k B M Q,k B G I,k F B S]), ([P E I L,N I Q R,N D E G,N A B D,P E L Q,N D F G,P F G Q],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k G J D,k B E G,k B K G,k A A M,k D J J,k F R D,k G J R,k G J O,k A D M,k A G B,k B L T,k A Q F,k G J T,k D M O,k E L O,k D A G,k D Q B]),
  ([P G J K,P F L M,P L M Q,P D E I,N B F I,P D G K,N D E G,N A B D,N E F L,N D I L],[k A A B,k A A E,k G J D,k E O K,k E R O,k B T O,k B E K,k B F J,k E I L,k E B S,k D D I]), ([N D F I,N F Q R,P L M Q,N D E G,N A B D,N E I L],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G I L,k B K G,k B J A,k B K S,k B L S,k B T T,k A A M,k B A D,k B A A,k B A B,k E S E,k A D T,k A K O,k A Q B,k D M T,k F K O,k F R D,k D J K,k A S F,k D M F,k B O S,k D A J,k B K O,k E A K,k A L O,k F M L,k B K L,k F D M,k B M Q,k G K B,k B T F,k F D O,k F K L,k B L A,k E G T]),
  ([P D E F,P J K R,N E F G,P J K Q,P L M Q,N I Q R,P E F I],[k A A K,k A A L,k D I D,k F J T,k B M A,k B O Q,k A G I,k E I B,k G B T]), ([P D E J,P E F K,N I Q R,N E I M,N I Q T,N K R S,P B D F,P L M Q,P A D E,N B I J],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k E D K,k A T J,k A A M,k B A B,k D D S,k B S J,k E J A,k E J F,k B Q T,k B M E,k F Q F,k F D L,k D A J,k F Q R]),
  ([N F J K,N B Q R,P B D F,N E I R,N I Q T,N E I M,P J K R,N I Q R,N K R S,P L M Q,P A D E,N D E F],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A S,k E M F,k A R A,k B A T,k B M A,k A A M,k B A B,k A Q T,k B J T,k G K F,k B L A,k B L B,k F D O,k F Q R,k D A J,k E M G,k F E Q,k E J E,k B S F]), ([N G J K,N E F G,P D F I,N E I L,P E I Q,P B D F,N L M T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B B S,k B G J,k B K S,k A S Q,k B T A,k A A M,k B A J,k D K Q,k B A B,k D F S,k D J O,k E L F,k F R A,k F R D,k F R L,k D K T,k B O K,k D Q B,k B T J,k B T F,k B T D,k A Q D,k D A G,k F Q D,k G K E,k D J K,k D K R,k B F G,k B K B,k E E L,k D E D,k E L T,k G K G,k E S A,k F J L,k F J Q,k B J S,k F Q Q,k F Q R,k F K T,k D A J,k E M A,k F E O,k B M F]),
  ([P D G K,P E I Q,N A B D,N D E G,N D F G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k B E G,k B K G,k B T T,k A A M,k A M F,k B T O,k A L Q,k D T L,k D S T,k B L Q,k G K A,k B G J,k B J A,k B K S,k E E J,k A D T,k E K F,k E L F,k D M J,k D O E,k D Q B,k E R K,k D A G,k B L J,k D M F,k G K D,k E R T,k D K O,k G K I,k E O K,k E S B,k B E K,k B F J,k E J I,k F S A,k D D S]), ([N F I Q,N I Q R,N D F G,P G K R,P F G Q],[k A A L,k A A O,k F J S,k A O G,k B T T,k B L J,k F M O]),
  ([P I M R,N B Q R,N F I L,N E Q R,N D F G,P F G M,N D E F,P B D G,P F G L,N F Q R,N I Q R,N L M T,N I Q T],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A S,k A F R,k A T J,k F G Q,k A A M,k B A B,k B A E,k B K M,k F Q R,k F Q Q,k D A J,k B D Q,k E M G,k F F G,k F Q F,k B M R,k B T G,k E M B,k E J G,k G G M,k B M J,k B J J,k F G I]), ([N I M R,N D E F,N F I M,N E I M,P F K R],[k A A L,k A A O,k F D L,k B T T,k B J T,k F J R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P E I Q,N D F G,N A B D,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k B E G,k G J D,k G K J,k A T J,k B K G,k A A M,k A M F,k B A A,k B A B,k A J A,k B E L,k A L Q,k D T L,k F R D,k D S T,k B M E,k B M Q,k B L Q,k G K A,k G K K,k B G J,k B K S,k E S E,k A D B,k D J O,k E K F,k E L F,k A S A,k A S F,k D F T,k D O E,k D Q B,k B L L,k B L M,k D A G,k B A D,k G K D,k D J K,k D K O,k D K R,k B O K,k D I D,k G K M,k F Q R,k G K L,k D A J,k D E D,k F Q F,k E E L,k E E M,k B T G,k B F G,k B F S,k E R S]), ([N I Q R,N D E F,N E F G,N E I Q,P B D F,N L M T,P I M R],[k A A B,k A A E,k A A G,k A A L,k A A O,k A A S,k B F G,k B J J,k B K T,k B Q O,k B A M,k B S L,k B E A,k A A M,k A G D,k A G G,k F R B,k D A G,k B T S,k F R D,k D K O,k B D M,k F G I,k G F B,k B T D,k B T F,k D L J,k E J F,k F E A,k B J T,k D D S,k B L A,k A L A,k E D K,k G B T]),
  ([N D E F,P I M R,P B D F,N E I Q,N D E G,N E F G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k B F G,k B J J,k G J D,k A T J,k B K G,k B A T,k A A M,k A M G,k B A J,k B A A,k B A B,k B B S,k B S L,k G K Q,k A T L,k E B M,k F R D,k B K S,k E S E,k F R L,k D G O,k D Q A,k D R D,k E A L,k E B I,k D E S,k A S F,k A F M,k A J R,k A Q G,k A Q L,k B K O,k E J F,k F G I,k A Q D,k A Q I,k B M E,k B K J,k B T B,k B T D,k B T F,k B K B,k B K D,k F R S,k E B O,k D A G,k F A K,k B M F,k F L B,k E K T,k B J T,k F K F,k F E D,k B M A,k E F I,k G D K,k B L B]), ([P L M Q,N E F Q,N F Q R,N A B D,N G I Q,N D E G,N B I Q,P F L M,P F J L,N F I Q,N E I Q],[k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k B I S,k G J D,k B K I,k E L B,k F I T,k A A M,k A M G,k B A B,k A D L,k B R F,k B R A,k F R D,k E S E,k G K D,k D L K,k E I K,k A S A,k A J E,k B K M,k G F K,k E T L,k B M Q,k B M R,k F B S,k G G D]),
  ([P I Q R,P I M R,N A B D,N D E G,N D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k B E G,k G K O,k A T J,k B K G,k B A S,k B A T,k B E A,k B T T,k A A M,k B A J,k B A B,k B B S,k B R F,k B T O,k A T L,k D S L,k B A R,k B T S,k D Q A,k E A L,k E B M,k F A L,k F R L,k D S M,k A F J,k A F M,k A Q G,k A S A,k A S G,k B F F,k E J B,k B O K,k B K M,k B L L,k D E B,k G J A,k A F O,k G K R,k D I E,k E I B,k E I S,k E J O,k E K M,k F L I,k B O Q,k B O R,k B O S,k B O T,k F B T,k F D D,k E J Q,k G K S,k A T E,k B F Q,k D A G,k B K R,k E A R,k E B O,k E J R,k E J S,k F L R,k F R O,k B I T,k E I L,k E S L,k B M O]), ([N F I Q,P A D E,N I Q R,N A B D,P D G K,P D E F,P L M Q,N D I L],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A S,k B O O,k G J D,k A A M,k E D B,k B T O,k F R D,k D D R,k D D S,k E I B,k E J I,k B O Q,k B E K,k F J T,k E O K,k B T F]),
  ([P A D E,N I Q R,N E I Q,N D E G,N A B D,P I M R,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k B G K,k B K T,k G J D,k B A M,k A B I,k A T J,k B K G,k B T T,k A A M,k A M G,k B A A,k B A B,k A B K,k D A G,k F D S,k F R D,k E S E,k D F I,k A S J,k A S A,k B K R,k B K M,k A L R,k F A Q,k F M O,k B K L,k F D T,k B M Q,k G L A,k A K T,k A Q F,k D E G,k A L F,k B O K,k B O L,k B O S,k D F E,k D M T,k E A K,k G K D,k G K B,k B T R,k D G E,k B T F,k F Q F,k A D G,k F E A,k B Q T,k B L A,k E E B]), ([P I M R,N D F G,N A B D,N D E G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B E G,k G J D,k G K O,k G K T,k B K G,k B T T,k A A M,k B A J,k B B S,k B R F,k A M G,k B A M,k F E B,k F R D,k F A L,k F R L,k D A G,k A S A,k B L L,k G J A,k G K Q,k G L B,k B F J,k B F Q,k E S B,k E J B,k B T D,k B T F,k E K I,k G K E,k D O E,k B O K,k G K D,k D K O]),
  ([P L M Q,N E K O,N I M R,P F L M,P D G K,N D E G,N A B D,N E F L,N D F I,N E I L,P F I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A R J,k G J D,k B E I,k G K D,k A T J,k B K S,k A A M,k B A D,k B A B,k D G B,k D M T,k B R F,k D L O,k D G E,k D O E,k F R D,k D J K,k E Q M,k A D G,k A F G,k G K B,k E I K,k B T F,k B F Q,k F D O,k B L A,k E D O,k E E B,k E A D,k B Q T]), ([P F Q R,N A F I,N F M Q,N D I L,N A B D,N E K O,P D G K,P D E F,P F L Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k G J D,k B G O,k A A M,k B B S,k B R F,k B T O,k A J G,k D O E,k F L K,k F R L,k A F G,k D I L,k E I K,k E I L,k B F Q,k B E K,k E O D,k B T D,k E S O,k F J D,k B L A,k E D O]),
  ([N E J L,N F M Q,N B F I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A R,k A M M,k A T J,k B J D,k B L A,k E A I,k E G T,k B R B,k F J E]), ([N E F I,N I M R,N A B D,N D E G,N E I Q,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B O M,k G J D,k A K S,k B K G,k B O K,k B T T,k A A M,k A M G,k A Q A,k B B S,k A J T,k A Q G,k D K O,k F R D,k A K M,k B J A,k B K S,k F R L,k A O F,k A Q F,k E A L,k A D T,k A G D,k D T S,k F E B,k B K R,k A L R,k F M O,k B K L,k F D T,k B M Q,k G L E,k D A G,k D G Q,k D Q B,k E A R,k E G I,k E L L,k E L Q,k G L F,k G L G,k G F K,k E F R,k B F D,k E B S,k F J D,k B F J,k B T D,k E R O]),
  ([N A D E,P E J L,N I M R,N K R S,P E F I,N E I L,N E F G,N D E G],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A S,k B F G,k B F J,k B A B,k D I B,k E S B,k B S J,k B T F,k D I G,k F J Q,k A L B,k B O Q,k B F O,k D I F,k D J R,k B S F]), ([P D E F,P A D E,N F I L,N I M R,N D F G,P F G M,P E F I,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k A G F,k D E F,k E D B,k G J D,k B T T,k A A M,k D E R,k A O E,k D D R,k B T O,k F R D,k F M L,k E I B,k B L J,k B O Q,k F J M,k F J Q,k B M Q,k B Q S,k B T F,k D F B,k E S B,k A G T,k B E K,k E J I,k D D S,k E F T,k D A G,k D G Q]),
  ([P E J K,P J K R,N E I Q,N I M R],[k A A G,k A A I,k A A K,k A A O,k A A R,k F E A,k F D O,k A A M,k A M G,k F Q I,k B K S,k D J M]), ([P E J L,N D F G,N A B D,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B E G,k G J D,k G K O,k G L D,k B K G,k A A M,k B A J,k B A A,k A M G,k G L I,k F R D,k F A L,k F A G,k A S A,k A S F,k B L L,k B L M,k G J A,k G L J,k G L K,k B J J,k F G I,k B T F,k G L L,k B L A,k D F D,k E D S,k E E I,k E J A,k A D K,k A D J,k A B F,k D E D,k E M F,k E D K,k D D S,k E F T,k D A D,k D G Q])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P M Q R,P A D E,N K R S,P B D F,P D E J,P E F K,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A O,k A A R,k A A S,k A T K,k A A M,k B A B,k D G Q,k D Q B,k E B I,k B S J,k E G D,k E L S,k F E D,k E D K,k B M E,k E F T,k E J F]), ([P A D E,P D E J,N E I Q,P E F I,N E F G,P J K R,P J K Q,N I M R,P J O Q,N D F G,P F G M,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A R,k A A S,k B E G,k G I J,k A T J,k A A M,k F A G,k B A B,k B S L,k E B F,k G L K,k A F R,k A G J,k G L M,k D L I,k B Q T,k A Q T,k B J T,k G L O,k B A O,k D A G,k F D R,k D O M,k B M E,k E D K,k E J F,k D D S]),
  ([N D F G,N D E G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B E G,k G J D,k G K O,k G L D,k G L M,k B K G,k B A T,k B E A,k A A M,k B A A,k B B S,k B R F,k G L I,k A M M,k A M Q,k B L B,k E S K,k F R D,k F R L,k A M O,k B R D,k A S A,k A S F,k B Q S,k B Q R,k B L L,k B L M,k G J A,k G L Q,k B F G,k B F Q,k D I B,k E J B,k F J Q,k A F M,k B O Q,k D Q A,k E I B,k G K E,k E L S,k D A G,k D Q B]), ([P D E J,P E G O,P E F G,N B M Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A T J,k D J Q,k E L G,k A A M,k A T L,k E S I,k E B I,k B R R,k F E F]),
  ([P J K R,N I M R,N B M Q,N E M R,P E J K,N A D E],[k A A A,k A A K,k G L L,k F E R,k E L F,k B F M]), ([N J K R,N A D E,N B M Q,P E F J,N K R S],[k A A B,k A A K,k A A R,k B I A,k B S E,k E D R,k E S A,k E L I,k A M G,k A M F]),
  ([N A D E,N I M Q,N B M Q,N K R S,P E F G,P M R S,N D E F,N E M O,N D E G],[k A A A,k A A G,k A A K,k B F I,k B F R,k B F L,k B D I,k G M A,k D K A,k G L S,k B D J,k F E R,k B F O,k B B J,k B F M,k G L T,k E T G,k D J L]), ([P I M R,N I M Q,N D E G,N A B D,P E F M,P E G M,P M R S],[k A A O,k A A S,k G L D,k A A M,k A F Q,k D O T,k D R B,k D T K,k A F L,k A J M,k F R S]),
  ([P D E J,P G K R,N D E G,N E M Q,P J O Q,N B M Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A I A,k A T J,k E L G,k A A M,k F B J,k A T L,k A S O,k E B I,k B K L,k F E E]), ([P J K R,N B M Q,N I M R,N D E G,N E M Q,N A B D,N D M R],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k G J D,k G L R,k E R I,k B K G,k B B F,k B E A,k A A M,k B B S,k B T O,k A F T,k B E M,k F B G,k B E B,k E B F,k F R L,k E L L,k B R I,k B B K,k B B J,k E O I,k F B B,k F B K,k B R O,k G M E,k B L A,k G L L,k D T L,k E L F,k F M M,k E M J,k B R J]),
  ([P E I Q,P F G I,P D F G,N A B D,N B M Q,P F J K,P A D E,N A M Q],[k A A B,k A A I,k A A R,k E G B,k A M F,k B K S,k E G E,k E L O,k E M T,k E G O,k B E J]), ([N L M Q,N D E G,N A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k G J D,k G L R,k B K G,k B T L,k D A G,k D A I,k B E A,k A A M,k B B S,k A F Q,k A F T,k B D T,k B T S,k F R M,k D G Q,k D Q B,k D R E,k D T M,k E A R,k E B D,k E B O,k F R D,k F R L,k B E Q,k A M T,k F B G,k B K E,k B K Q,k D M I,k G M B,k B R I,k G M D,k G M F,k B Q S,k B S E,k D F B,k G M G,k A M G,k B K S,k E R T,k E S A,k B R M,k B R O,k A G K,k B E J,k D K D,k F L R,k B K L,k E T E,k F D T,k D E T,k F Q I]),
  ([N E I Q,N D E G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k G L R,k G M I,k A T J,k B K G,k B A T,k B T T,k A A M,k A M G,k B A B,k B T O,k A F T,k A T L,k E B M,k F R D,k E S E,k E R T,k E B I,k A S A,k B R O,k B K M,k F A Q,k B R Q,k F A F,k F O A,k B G M,k B K L,k F D T,k F E E,k F E J,k D G O,k D Q A,k A F M,k E K Q,k E K R,k E J D,k B L B,k B L E,k B E J,k F A T,k E F J,k E M T,k B T G,k B S E,k E E A,k F M S,k B R J]), ([P F G J,N D E I,P D F G,P L M Q,N D I L],[k A A A,k A A B,k A A I,k A A S,k E M J,k E O G,k A T J,k B A B,k D T D,k B T G]),
  ([P E I L,P J K R,N I Q R,P F G I,P D F G,P L M Q,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k A A M,k B A D,k D J J,k A M E,k D M O,k D Q D,k A M D,k E G O,k D J S,k B E J,k E O B,k E M T,k B E M,k B G Q,k D M F,k G M K,k A D E,k B R J,k F M K,k F M M,k D T K,k E F B,k D A J,k D F T,k F F J]), ([P J K R,P E J K,N D E G,N A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k G L R,k G M I,k G M J,k A M M,k B K G,k A A M,k B A B,k B A D,k D S J,k D T L,k A S B,k B R I,k A S A,k G M L,k B K M,k B G J,k B J A,k B K S,k F D K,k A D B,k E E J,k A D T,k D J K,k D J O,k D F T,k D M J,k D M F,k F D O,k F Q Q,k F Q R,k D A J,k F F G,k F F K,k B R Q,k B T G,k E R J,k E O G,k B R J,k E S B,k F M M,k B K K,k D K E,k F O F,k B E J,k E O J,k E O O,k B S A,k B S I,k F R A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F J K,N D E G,N A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k G L R,k G M I,k G M J,k B K G,k B A T,k B T T,k A A M,k B A B,k B T O,k A F Q,k B A D,k G E O,k D S J,k D T L,k F R D,k A I O,k B E J,k A S B,k B R I,k B M K,k D K G,k A S A,k D K E,k E G O,k B R O,k B K M,k F M B,k F M O,k A F B,k D M O,k B K L,k D M S,k B K S,k E S A,k D J K,k D J O,k B F I,k F D M,k E E L,k F Q R,k D E D,k D A E,k E M G,k F F G,k E J D,k B R Q]), ([N D E G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G J D,k G L R,k G M I,k G M J,k G M O,k A T J,k B K G,k A A M,k B A B,k B T O,k A F T,k B A D,k B D M,k D S J,k D T L,k F R D,k B R I,k B S E,k G M L,k G M M,k B J A,k B K S,k E R T,k B L A,k A D T,k D J K,k D J O,k B R O,k A I A,k D M F,k E S F,k G E E,k A S O,k E O G,k B K L,k B T G,k F D M,k F Q F,k F Q R,k D A J]),
  ([P E G J,P J K Q,P D E G],[k A A A,k A A E,k A A G,k A A K,k A A O,k G B Q,k E I D,k A A M,k D A G,k E L S,k D Q B]), ([P M Q R,P J K R,P D E G,P J K Q],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k G M R,k A A M,k B Q E,k D Q B,k E B D,k E B O,k E L E,k F L Q,k D I Q,k B Q B,k E L R,k E I A,k B L A,k E T A,k F D I,k D J F,k F O R]),
  ([P D E I,P G I M,P G I L,P J K R,P E J K,P I M Q,P E I Q],[k A A E,k A A G,k A A K,k A A O,k A A S,k D J K,k E K J,k A A M,k F D O,k D O J,k E B A,k F O D,k D A J]), ([N F J K,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k G J D,k G M Q,k B O Q,k A A M,k B A A,k B B S,k A D S,k F R D,k F R L,k B S E,k B S B,k G M R,k G M S,k A K D,k B Q E,k D A G,k F Q D,k D M B,k F O B,k B D M,k A J I,k D J E,k B E M,k D M F,k B G B,k G E E,k B L A,k F D F,k G D F,k F E A,k F M M,k D I R,k B Q B,k B Q D,k G M T,k A B L,k B K S,k E T T,k D E O,k D E Q,k F O D,k F O T,k D A J]),
  ([N D E I,P J K R,P D E G],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A S,k A G Q,k B K S,k A A M,k A J J,k B M G,k B M I,k E M K,k A J I,k B M J,k E B I,k A L I,k A I E,k B B I,k B F M,k B L A,k G M S,k D A G,k F O B,k E T T,k D E L,k D E O,k D E Q,k F D F,k F O D,k F O T,k D A J]), ([P E J K,P J K R,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G O B,k A T J,k D J Q,k A A M,k B A A,k A T L,k A G R,k E B I,k B M J,k B B I,k G D F,k G M S,k F E A,k F M M,k F Q D,k D I R,k B Q B,k B Q D,k G M T]),
  ([P J K R,P D E G,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G O B,k G O D,k A T J,k A A M,k B A B,k D J I,k B L A,k A T L,k E B M,k E S A,k E I A,k E B I,k A G M,k B B I,k G M R,k G M S,k B Q E,k D A G,k F M S,k D O F,k D J D,k A S B,k B Q B,k B R I,k B Q K,k A S A,k D I R,k E G Q,k D G R,k F M M,k B O J,k D O B,k F I Q]), ([N F G L,N E F K,N G Q R,P F G I,N B I Q,P B D F,P E J K,N G L O],[k A A K,k A A L,k A A O,k B L L,k B O J,k B T T,k E K S,k D G R,k F J I,k B J T]),
  ([P I Q R,N A B D],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k G J D,k G M Q,k G O A,k A A M,k B A J,k B A B,k B S L,k G O E,k D Q A,k D R D,k E A L,k E B B,k E B M,k F Q I,k F R D,k A F M,k E K O,k A J R,k A Q G,k A S E,k A S I,k B Q S,k E I T,k E O J,k B L S,k B Q B,k B R I,k A S A,k B Q K,k B Q L,k B E J,k D I T,k D K S,k E J F,k F O O,k B M E,k F D G,k G O F,k F I E,k F I Q,k E B O,k D A G]), ([P M Q R,P B D F,N K R S,P D E G,P E G I,N E F J,P F G I,N I Q R],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B A M,k D I Q,k D I S,k E G Q,k B T T,k A A M,k B A B,k A S J,k F M L,k D G Q,k D Q B,k B S J,k B T K,k E L E,k E L Q,k D J B,k B L S,k B Q J,k E L K,k F J S,k F K A,k B O I,k D G R,k B F I,k B J T,k E D D,k F D G,k E F T,k B M E,k E J F]),
  ([N D E F,N E I Q,P B D F,P D E G,P E G I,N I Q R,P L M Q,N M Q T,N E F J],[k A A B,k A A S,k E M I,k B F I,k B J R,k G F B,k E D D,k A Q R,k D D S,k E J F]), ([P D E F,N G K O,N I Q R,P G K R,P E F I,P F G I],[k A A K,k D G R,k D I D,k B O I,k F J S]),
  ([N G I L,N A B D],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k G J D,k G M Q,k G O A,k G O G,k B M I,k B Q B,k B R I,k B T T,k A A M,k B A B,k B B S,k B S L,k B T O,k G O E,k A G Q,k D I Q,k D I R,k E G Q,k F R D,k F R L,k D J B,k D J I,k F M O,k B Q S,k B T F,k B Q I,k B Q J,k E S A,k D J Q,k A S K,k A T B,k A G K,k B E J,k G O I,k B S R,k D A G,k D J K,k B D M,k D M T,k F M B,k B O K,k G O K,k A F R,k B F I,k G O J,k D K K,k E D D,k D F A,k A O K,k D D S,k B J T,k E I T,k E J F,k B Q K,k B M E,k F M Q,k F D L,k D A E,k F Q R]), ([N G Q R,P G M R,P D E G,P F K R,P E F K,P G I L],[k A A E,k A A K,k A A O,k A A S,k F D G,k A A M,k F O D,k D J G,k D A J,k F O T])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P E F K,P L M Q,P E I Q,P D E G,P F K R,P G I L,N E F J],[k A A D,k A A G,k A A I,k A A K,k A A S,k D I I,k D O F,k F M E,k B F I,k B F E,k D J E,k F D E,k G O M,k D D Q,k D E O,k E K J,k E T T,k B K S]), ([P L M Q,N D F K,P B D F,N I Q R,N D E F,P D E G,N E F J,P G I L,P E F I,N L M T],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k F S F,k B T T,k A A M,k B A D,k A R T,k D O F,k D R S,k G F B,k F R D,k B F E,k B L S,k B M E,k D K R,k G O O,k B J T,k F J R,k F K A,k E B A,k E K K,k D A J,k D D Q,k F O D]),
  ([N D F K,N D E F,P D E G,N I Q R,P B D F,P E F I,N E F J,P G I L,N L M T],[k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k B F I,k G O Q,k B B S,k B T T,k A A M,k D A G,k F R D,k F R L,k D G Q,k D Q B,k D T M,k E B D,k B M E,k B M D,k E G A,k F B E,k B L S,k E L K,k F K A,k B J T,k E S S,k F D G,k D E M,k F O R]), ([P L M Q,P B G L,P G I L],[k A A D,k A A S,k A R T,k D O F,k A R S,k B F E,k D D L]),
  ([P B G L,P G I L],[k A A D,k A A E,k A A G,k A A O,k A A R,k G O S,k A A M,k A S E,k D A G,k A S D,k D G Q,k D Q B,k E F S,k E L R,k B F E]), ([N G Q R,N G M Q,P E F G,N B G I,N D E K,P F K R,N E G Q,N F G Q],[k A A I,k A A K,k A A L,k A A O,k A A R,k F D G,k B T T,k F D J,k F J I,k B F Q,k B J T,k D E E,k E G R,k F I A,k B O K]),
  ([P M Q R,P D E G,P B D F,P F K R,P G I L],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G O T,k B E A,k A A M,k B A B,k E A S,k A F I,k B T S,k B E F,k D G Q,k D Q B,k E A R,k E B D,k B R E,k G A S,k E G K,k E L E,k F J B,k E I O,k F R B,k B L G,k B O G,k A R G,k E L J,k G Q A,k F O R,k D J F,k D K J,k E S S,k E T B,k F I A,k F I B,k B F Q,k B O K,k B J T,k E D J]), ([P E F I,P D E G,N I Q R,P B D F,N E F J,P G I L,N L M T],[k A A E,k A A K,k G O T,k B S L,k A F I,k E I Q,k E G R,k G O R]),
  ([N A B D],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k G J D,k G M Q,k G O A,k G O G,k G O L,k A A M,k B S L,k G O T,k F R D,k A F I,k E I M,k E I A,k E R R,k A G K,k B E J,k E I Q,k G Q D,k B M E,k B O K,k G Q B,k D A G,k D T O,k F I K,k A O D,k B O G,k A O B,k D G T,k B J O]), ([P A G I,P G I L],[k A A E,k A A G,k A A O,k A A R,k A A S,k A A M,k E G K,k D G F,k D G Q,k D A G]),
  ([P D E G,P E I L],[k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k G Q E,k A A M,k D A S,k D A T,k E S T,k E T T,k E B D,k D A G]), ([P G I L],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k G Q E,k G Q F,k A A M,k E D I,k B K S,k G Q G,k B K G,k D S J,k F B G,k D A G,k D T M]),
  ([P F K R,P D F K,N E M Q,N D E Q,N F Q R],[k A A G,k A A K,k A A O,k G Q E,k E Q T,k A R F,k A A M,k E O R,k F G A,k D B K]), ([P F K Q,P E F G,N E M Q,N D E L,P E I L,N A M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k B E A,k B T T,k A A M,k A M G,k E G G,k B A B,k A A T,k E F L,k A L M,k B G R,k B M I,k B Q B,k B R I,k B T S,k E A Q,k A M F,k D T L,k B T K,k A K K,k A B S,k E D F,k A J S,k F B B,k E F O,k A L E,k F B E,k F M O,k D S G,k B L S,k B G I,k B I J,k E D E,k A K I,k F B F,k B I D,k E O R,k G Q J,k D B K,k F F T,k F G A,k F R D,k E R A,k B J G,k B R O,k E F Q,k E I I,k B F B,k D R K,k B T D,k B T F,k F B K,k E R D,k E D M,k B I O]),
  ([N K R S,N E Q R,N D E Q,N A E I,N E M Q,P E F G,N D E L,N G K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A R,k A A S,k G Q E,k G Q I,k B R O,k B D I,k B A B,k B Q B,k B D J,k B T K,k A J S,k E M S,k F B E,k B L S,k E D E,k B I B,k D R K,k B T D,k B T F,k F B K,k E R D,k E D M,k B I O]), ([P L M T,P E I L,N L M Q],[k A A E,k A A G,k A A O,k A A R,k A A S,k G Q E,k G B I,k B B R,k D A G,k A A M,k D F Q,k F F T,k A T Q,k D T M,k E B J,k G B J,k B S B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P E F G,N D F G,P G J K,N E M Q,N D E L,P E I L,N A M Q],[k A A B,k A A D,k A A I,k A A R,k G Q E,k D R K,k B L G,k E G G,k B I B,k A K A,k E D E,k F B E,k B L S]), ([N D E M,P E F L,N A M Q,N E M Q,P G J K,N D E F,N D E L,P E I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k A S M,k E O A,k B T T,k A A M,k A M G,k D T G,k E G G,k E Q B,k F B L,k A A T,k B M I,k A S L,k B E F,k A M F,k D T L,k B I M,k G Q M,k E D F,k E O S,k A L E,k F R B,k B I G,k F M O,k E F M,k B I J,k E O T,k B R M,k E M S,k G Q O,k B I Q,k F G I,k F K D,k F B E,k E G F,k E B T]),
  ([P F G J,N D I K,N F M R,N D E F,N A M Q,P E F L,N E M Q,P G J S,N L Q S,P G J K],[k A A B,k A A G,k A A L,k A A O,k A A R,k G Q E,k F K R,k F G I,k B E A,k A L F,k E G F,k F B E,k B T S,k A L G,k B G F,k E B T,k F J F,k B I L]), ([N J K Q,N K R S,N E M Q,N D E L,N D E F,N F M R,N A M Q,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k G Q E,k G Q I,k A T J,k B D I,k B T T,k A A M,k A M G,k E G G,k A A T,k E F L,k B M I,k B R I,k A T I,k B O B,k B T E,k D A B,k A M F,k D T L,k E D F,k A R O,k E M O,k E O A,k D T I,k E F O,k B S Q,k G Q Q,k B I I,k A E O,k D B K,k F G A,k E R B,k G Q R,k B I Q,k F B B,k G Q L,k F M O,k E R A,k B I J]),
  ([P E I L,N D E F,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k G Q E,k G Q M,k D A G,k D A I,k A A M,k E T I,k B D T,k D G Q,k D T M,k E A R,k F R D,k D B F,k E F L,k E G G,k B K E,k D S F,k G Q S,k F B K,k F J D,k G B J,k E D M,k B J O,k F G A,k B I O,k A B R,k F B E,k E R D,k B S E,k B T F,k A R D,k F G I,k A R B,k B G E,k G Q K]), ([N D E F,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k G Q T,k B B R,k B S K,k B T L,k D A G,k B E A,k B T T,k A A M,k A S B,k B Q B,k B J A,k B K S,k A T Q,k B T S,k D G Q,k D R E,k E A R,k E B M,k E B O,k A S A,k D A R,k A D T,k A G D,k D B A,k E B J,k B K E,k B K M,k D B Q,k E Q O,k A K Q,k E T F,k F I G,k F O A,k B J T,k B K L,k E T D,k E T E,k B M D,k B R M,k D B M,k E O I,k B I B,k F G I,k B T D,k E G L,k E T G,k E D Q,k B L A]),
  ([N L M Q],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k G Q E,k G R A,k D A G,k A A M,k D A L,k D A M,k D G Q,k E A R,k B O K,k E S M,k E G I,k B K S,k E D G]), ([N F G K,N D E Q,P D G K,N G K R],[k A A A,k A A B,k A A I,k A A O,k A A S,k G Q E,k G R B,k B R O,k F Q A,k A A M,k B A B,k F S G,k B B L,k F R J,k B R L,k E Q I]),
  ([P K R S,P E I L,N K L Q],[k A A E,k A A O,k A A S,k G Q E,k G R B,k G Q G,k A A M,k D T E,k F R D,k F R G,k F R J,k G A F]), ([P B D J,P J K R,P E L Q,N A E I],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A S,k G Q E,k G R B,k A T J,k A A M,k B A B,k E D M,k D T D,k F F I,k B O E,k D F T,k E D T,k A D D]),
  ([N A E Q,P D I Q],[k A A I,k A A K,k A A S,k G Q E,k G R B,k E E R,k E E S,k E Q J,k B I M]), ([P J K R,P E I L],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G R B,k A A M,k A M G,k D F O,k F B A,k F B L,k D T L,k G R F,k D B J,k B I O,k E Q S,k E R G,k G R G,k D F T,k E R D,k F F J,k D B L,k D A J,k F G E]),
  ([N B D I,N D F G,P G J K,N D E F,N F Q R,N D I K],[k A A B,k A A I,k A A L,k A A O,k A A S,k G R B,k B I L,k B I M,k B T T,k D F I,k F K M,k B J Q,k D R S,k B G O,k F G I,k A B M,k B F S]), ([N F G J,N D F G,N D E F,N A E I],[k A A D,k A A I,k A A S,k G Q E,k G R B,k B I B,k A O B,k E D E,k B J O,k B L S,k D R S]),
  ([N D F G,P E F L,P G J O,P G J K,N D E F,N A E I,N F Q R,N D I K],[k A A B,k A A I,k A A S,k G Q E,k G R B,k G R K,k G R J,k B A B,k F G I,k F G S,k D R S,k D F K,k E B T]), ([N E Q T,P M R S,P E I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k G R B,k G R I,k A T J,k B T T,k A A M,k A M E,k B A B,k F G B,k B M I,k B R I,k B A D,k D F O,k E T M,k F B A,k F B L,k A T I,k F G E,k D T K,k B T K,k F R D,k E D F,k D A O,k D S G,k D B G,k D B J,k A R O,k B O D,k B T F,k B S Q,k E M O,k E O A,k E Q R,k B I F,k G R L,k D Q D,k E M S,k F M L,k B R O,k B I J,k E Q Q])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P M R S,P E I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k G R B,k G R I,k G R M,k B T T,k A A M,k A M E,k B A B,k B M I,k B A D,k D F O,k E T M,k F B A,k D B L,k D T K,k B O F,k B T K,k E D F,k D A O,k D S G,k D B G,k E Q F,k E Q J,k F M L,k A J L,k B I M,k B I J,k D B R,k E M M,k E Q G,k E R E,k G R E,k G R D,k B T F,k E M S,k E O A,k G R L,k B I F]), ([P E I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k G R B,k G R I,k G R O,k B T T,k A A M,k A M G,k B A B,k B M I,k D F O,k E T M,k E T T,k F B A,k B B D,k D A J,k D T L,k B T K,k E D F,k D S G,k D S T,k D B G,k B A F,k F F J,k F K O,k B I K,k D T J,k D F T,k B L S,k B D E,k G R G,k E D E,k B D D,k A J K,k B T F,k F M O,k F G I,k B I J,k B I B,k E R F,k E M S,k B R O]),
  ([P D F G],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G Q E,k G Q I,k G R B,k G R Q,k B T T,k A A M,k B A B,k A S B,k B Q B,k F S G,k B K S,k E B M,k B T K,k A S A,k D A R,k D B B,k D B D,k A F T,k B K M,k F F Q,k E R T,k F A Q,k B M R,k B R Q,k F A F,k F O A,k B K L,k G B R,k F D T,k D G O,k A D K,k E F E,k E E E,k E R A,k B I J]), ([P G K R],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k G Q E,k G Q I,k G R B,k G R Q,k G R R,k A A M,k B A B,k A A T,k A S B,k B Q B,k B G J,k B K S,k E B M,k B T K,k A S A,k D A R,k A B B,k D B B,k D B D,k E D G,k B L L,k D D S,k F F Q,k D G B,k G J A,k A Q E,k B O K,k A Q D,k D A L,k B J K,k B K B,k E J L,k F G O,k F K E,k F A K,k B K L,k B M F,k F D T,k D B O,k D G O,k A E E,k E F E,k B I J,k E R A]),
  ([P K R S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k G Q E,k G R B,k G R Q,k G R R,k G R S,k F Q A,k A A M,k B A B,k F S G,k B K S,k B L K,k F R D,k B B L,k B T K,k F R J,k E D G,k B A I,k F T T,k E R T,k D G B,k F R G,k B O K,k B A K,k D A L,k G A D,k B J J,k B S T,k F G I]), ([N A I Q,P B D J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A R,k A A S,k G Q E,k G R B,k G R Q,k A T J,k B A T,k A D K,k B A B,k A A T,k B J A,k A D I,k E E F,k E F F,k E D Q,k B O E,k B L B,k F A T]),
  ([P D E J],[k A A A,k A A B,k A A I,k A A K,k A A S,k G Q E,k G R B,k A T J,k B A B,k D B E,k E D Q,k B Q T,k D G L]), ([],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k G Q E,k G R B,k G R Q,k G R R,k G R S,k G R T,k G S B,k A A M,k B A B,k B K S,k B L K,k B L A,k B T K,k D B B,k D B D,k E D G,k E R T,k F F Q,k D G B,k B O K,k D A L,k B J J,k F G I,k B T F,k F E A,k D G O,k E F E,k G S A,k E R D,k B I O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have he11 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L Q,N F I K] := by by_contra hne; exact p12 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 4 6 8 <;> first | rfl | exact absurd ⟨N F I K, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N I L Q] := ⟨N I L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 12 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [N I L M] := ⟨N I L M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 10 <;> first | rfl | exact absurd hv p14⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4.main
