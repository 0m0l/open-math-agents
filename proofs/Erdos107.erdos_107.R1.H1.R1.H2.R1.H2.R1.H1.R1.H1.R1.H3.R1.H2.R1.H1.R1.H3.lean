import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1395 original clauses, 215
learned clauses, 7529 unit-propagation hints, max 77 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [P K O Q], [P O Q R], [N G J K,N M O R], [N G J K], [P D G I]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m3F A B D F, .m1F A B D G, .m2F A B E G, .m1F A B G L, .m2F A D E F, .m2F A D E G, .m2F A D E L,
  .m1T A D F G, .m2F A D F G, .m3T A D F G, .m1F A D G L, .m2F A D G L, .m3F A D G L, .m3F A D G M, .m3T A E F J,
  .m1F A E G L, .m3T A E I J, .m3T A F I J, .m3F A F L O, .m2F A G I L, .m3F A G I L, .m3F A G I M, .m3F A G L O,
  .m3F A L M O, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E J, .m3T B D E J, .m1T B D F G
]
private def sp1 : List (OrigSpec) := [
  .m3F B D F G, .m3T B D F G, .m2T B D F J, .m3T B D F J, .m3T B D F K, .m2F B D F L, .m1F B D G L, .m3F B D G L,
  .m3F B D G M, .m3F B D G O, .m3F B D G Q, .m2F B D I L, .m3F B D I L, .m3F B D I M, .m1F B D J M, .m3T B E F J,
  .m2F B E G L, .m3F B E G L, .m2F B E J M, .m3F B E J M, .m3F B F G J, .m2F B F G L, .m3F B F G L, .m1F B G I L,
  .m3F B G I L, .m3F B L M Q, .m3F B L O Q, .m1T D E F G, .m2F D E F G, .m1F D E F I, .m2F D E F I, .m1F D E F J
]
private def sp2 : List (OrigSpec) := [
  .m2F D E F L, .m2F D E G I, .m1T D E G J, .m2F D E G L, .m3F D E G L, .m2F D E G Q, .m1T D E I J, .m2F D E I J,
  .m2F D E I L, .m3F D E I L, .m1F D E I O, .m2F D E J L, .m3F D E J M, .m2F D E L O, .m1T D F G I, .m2F D F G I,
  .m3F D F G I, .m1T D F G L, .m2F D F G L, .m3F D F G L, .m1T D F I J, .m3T D F I J, .m1F D F I L, .m3F D F I L,
  .m3F D F I M, .m1F D F J M, .m3F D F L Q, .m2T D G I J, .m3T D G I J, .m1T D G I L, .m3T D G I L, .m3F D G L M
]
private def sp3 : List (OrigSpec) := [
  .m1F D G L Q, .m3F D G L Q, .m3F D G M O, .m2T D I L O, .m3T D I L O, .m2F D I L Q, .m3F D I L Q, .m1F D J K O,
  .m3F D L M O, .m2F D L O Q, .m3F D L O Q, .m3F D L Q R, .m2F E F I L, .m2T E F J K, .m3T E F J K, .m2T E F L M,
  .m2T E G I J, .m2F E G I M, .m2T E G L M, .m2T E G L O, .m2T E G Q R, .m2F E I J K, .m2F E I J R, .m2T E I L M,
  .m3F E I L Q, .m3T E I O R, .m1F E J K M, .m2T E J K M, .m3T E J K M, .m2T E J K R, .m3T E J K R, .m2T E J K T
]
private def sp4 : List (OrigSpec) := [
  .m3T E J K T, .m1T E J L M, .m3T E J M O, .m3T E J M R, .m3T E J O R, .m3T E K L O, .m2F E K M O, .m3T E K M O,
  .m2T F G I J, .m3T F G I J, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1T F G I M, .m2T F G I M, .m3F F G I O,
  .m2F F G J K, .m3F F G J K, .m2T F G J M, .m2T F G L M, .m2F F G L O, .m2T F G M O, .m3T F G M O, .m2F F I J K,
  .m3F F I J K, .m2F F I L M, .m2T F I L M, .m3F F I L M, .m1T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q
]
private def sp5 : List (OrigSpec) := [
  .m2T F I M R, .m3T F I M R, .m2F F I O Q, .m2T F J K M, .m3T F J K M, .m1F F J K O, .m2T F J K R, .m3T F J K R,
  .m3T F J L O, .m3T F K M O, .m3F F L M O, .m3F F L O Q, .m3T G I J M, .m1F G I K M, .m3F G I K M, .m1F G I K R,
  .m1F G I L M, .m2T G I L M, .m2T G I L O, .m3T G I L O, .m2F G I L Q, .m3F G I L Q, .m2F G I L S, .m1F G I M Q,
  .m2F G I O Q, .m3F G I O Q, .m1F G I Q S, .m3F G J K L, .m1F G J K M, .m3F G J K M, .m1F G J K O, .m3F G J K O
]
private def sp6 : List (OrigSpec) := [
  .m3F G J K Q, .m2F G J L O, .m3F G J M O, .m1T G K L O, .m3T G K L O, .m3T G K M O, .m2T G L M O, .m3F G L M O,
  .m1F G L M Q, .m3F G L M Q, .m3F G L M T, .m2F G L O Q, .m3F G L O Q, .m3T G L O Q, .m2F G L Q R, .m3F G L Q R,
  .m3F G L Q S, .m3F G L Q T, .m1F G M O Q, .m3F G M O Q, .m3F G Q R S, .m2F G Q S T, .m3F G Q S T, .m2F I J K L,
  .m3F I J K L, .m2F I J K M, .m1F I J K R, .m2F I J K R, .m3F I J K R, .m2F I J L O, .m2F I J M O, .m2F I K M O
]
private def sp7 : List (OrigSpec) := [
  .m3T I K M O, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m3F I L M Q, .m1T I L O Q, .m3T I L O Q,
  .m2T I L O R, .m3T I L O R, .m2T I M O R, .m2T I O Q R, .m1F J K L R, .m1T J K M O, .m3T J K M O, .m1T J K M R,
  .m2T J K M R, .m3F J K M R, .m3T J K M R, .m1F J L M O, .m2T J L Q R, .m3F J M O Q, .m1T J M O R, .m2F J O Q S,
  .m1T K L M O, .m1T K L O Q, .m2F K L O Q, .m1T K L O R, .m2F K M O Q, .m3F K M O Q, .m1T K M O R, .m3F K M O R
]
private def sp8 : List (OrigSpec) := [
  .m1T K M Q R, .m3T K M Q R, .m2T K O Q R, .m3T K O Q R, .m1F L M O Q, .m3F L M O Q, .m1F L M O R, .m3F L M O R,
  .m2F L M Q R, .m2F L O R S, .m3F L O R S, .m3F L Q R S, .m3F L Q R T, .m2F L Q S T, .m1F M O Q R, .m2T M O Q R,
  .m3T M O Q R, .m2T M O Q S, .m2F M Q S T, .m3F O Q S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F,
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F G, .k5 A B D F J, .k5 A B D F M, .k5 A B D G I
]
private def sp9 : List (OrigSpec) := [
  .k5 A B D I J, .k5 A B D J K, .k5 A B D J M, .k5 A B E F J, .k5 A B E J K, .k5 A B E K M, .k5 A B F G J, .k5 A B F J K,
  .k5 A B F K M, .k5 A B G I J, .k5 A B G L M, .k5 A D E F J, .k5 A D F I J, .k5 A D F J M, .k5 A D G I J, .k5 A E F J K,
  .k5 A E J K M, .k5 A E J K R, .k5 A E J M O, .k5 A F J O R, .k5 A G I J O, .k5 A G I L O, .k5 A G L O R, .k5 A J K M R,
  .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F M, .k5 B D E G L, .k5 B D E I J, .k5 B D E I K
]
private def sp10 : List (OrigSpec) := [
  .k5 B D E I M, .k5 B D E J K, .k5 B D E J M, .k5 B D E K M, .k5 B D E K R, .k5 B D E K T, .k5 B D E L M, .k5 B D E L O,
  .k5 B D E Q R, .k5 B D F G L, .k5 B D F I J, .k5 B D F I M, .k5 B D F J K, .k5 B D F J M, .k5 B D F K M, .k5 B D F K R,
  .k5 B D F L M, .k5 B D F M R, .k5 B D G I J, .k5 B D G L M, .k5 B D G L O, .k5 B D G M Q, .k5 B D G Q S, .k5 B D I K M,
  .k5 B D I K R, .k5 B D I L O, .k5 B D I M R, .k5 B D J K M, .k5 B D J K R, .k5 B D J K T, .k5 B D J M O, .k5 B D J M R
]
private def sp11 : List (OrigSpec) := [
  .k5 B D J O R, .k5 B D K M R, .k5 B E F I J, .k5 B E F J K, .k5 B E I K R, .k5 B E I M R, .k5 B E J K M, .k5 B E J K R,
  .k5 B E M O R, .k5 B F G I J, .k5 B F G M O, .k5 B F J K M, .k5 B F J K R, .k5 B F J M R, .k5 B F M O R, .k5 B G I K M,
  .k5 B G I K R, .k5 B I L O R, .k5 B J K M R, .k5 B J K R S, .k5 D F G I J, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O,
  .k5 D F I L M, .k5 D F I L O, .k5 D F I M O, .k5 D F J K R, .k5 D F J M R, .k5 D F J O R, .k5 D F L O R, .k5 D G I J M
]
private def sp12 : List (OrigSpec) := [
  .k5 D G I J O, .k5 D G I J R, .k5 D G I K M, .k5 D G I K R, .k5 D G I L M, .k5 D G I L O, .k5 D G I M O, .k5 D G I M R,
  .k5 D G I O R, .k5 D G I Q R, .k5 D G I Q S, .k5 D G I R S, .k5 D G K M Q, .k5 D G K R S, .k5 D G L M R, .k5 D G L O R,
  .k5 D G L Q R, .k5 D G M O R, .k5 D G M Q R, .k5 D G O Q R, .k5 D I K M R, .k5 D I L O R, .k5 D I M O R, .k5 D I O Q R,
  .k5 D J K M R, .k5 D J K R S, .k5 D J L O R, .k5 D K O Q R, .k5 D L O Q R, .k5 D L Q S T, .k5 E F G I J, .k5 E F G L M
]
private def sp13 : List (OrigSpec) := [
  .k5 E F G L O, .k5 E F I K M, .k5 E F I K R, .k5 E F I L O, .k5 E F I M R, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S,
  .k5 E F J K M, .k5 E F J K Q, .k5 E F J K R, .k5 E F J K T, .k5 E F J L M, .k5 E F J L O, .k5 E F J M O, .k5 E F J M Q,
  .k5 E F J M R, .k5 E F J O Q, .k5 E F J O R, .k5 E F J O S, .k5 E F J Q R, .k5 E F K M R, .k5 E F K R S, .k5 E F L M O,
  .k5 E F M O R, .k5 E G M Q R, .k5 E I K M R, .k5 E I K R S, .k5 E I L M R, .k5 E I L O R, .k5 E I L Q R, .k5 E I M O R
]
private def sp14 : List (OrigSpec) := [
  .k5 E I M Q R, .k5 E I M R T, .k5 E I O Q R, .k5 E I O R T, .k5 E I R S T, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R,
  .k5 E J K M T, .k5 E J K O Q, .k5 E J K Q R, .k5 E J K R S, .k5 E J K R T, .k5 E J M O Q, .k5 E J M O R, .k5 E J M Q R,
  .k5 E J M R S, .k5 E J M R T, .k5 E J O Q R, .k5 E J R S T, .k5 E K O Q R, .k5 E K O Q S, .k5 E K R S T, .k5 E M R S T,
  .k5 F G I J M, .k5 F G K M Q, .k5 F G K M R, .k5 F G K R S, .k5 F G L O R, .k5 F G M O R, .k5 F G O Q R, .k5 F G Q S T
]
private def sp15 : List (OrigSpec) := [
  .k5 F I K L M, .k5 F I K M R, .k5 F I L M O, .k5 F I L M R, .k5 F I L O R, .k5 F I M O Q, .k5 F I M O R, .k5 F I M Q R,
  .k5 F I M Q T, .k5 F I M R S, .k5 F I M R T, .k5 F I O Q R, .k5 F J K M Q, .k5 F J K M R, .k5 F J K O Q, .k5 F J K Q R,
  .k5 F J K R S, .k5 F J M O R, .k5 F J M R S, .k5 F J M R T, .k5 F J R S T, .k5 F K O Q R, .k5 F K O Q S, .k5 F K O Q T,
  .k5 F K R S T, .k5 F M O Q R, .k5 F M R S T, .k5 G K O Q R, .k5 G L O Q R, .k5 G L O Q T, .k5 G L O R S, .k5 G M O Q R
]
private def sp16 : List (OrigSpec) := [
  .k5 I K L M O, .k5 I K M R S, .k5 I K O Q R, .k5 I K O Q S, .k5 I L M Q R, .k5 I L O Q R, .k5 I L O Q S, .k5 I M O Q R,
  .k5 J K M Q R, .k5 J K M Q S, .k5 J K M R S, .k5 J K M R T, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O Q T, .k5 J K R S T,
  .k5 J L M Q R, .k5 J L R S T, .k5 J M O Q R, .k5 J M R S T, .k5 K L M O R, .k5 K L M Q R, .k5 K L M Q T, .k5 K L M S T,
  .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q T, .k5 K M O S T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T
]
private def sp17 : List (OrigSpec) := [
  .k5 K O Q S T, .k6 A B D F G K, .k6 A B D F G L, .k6 A B D F G M, .k6 A B D F G O, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T,
  .k6 A B D F I L, .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F M Q, .k6 A B D F O Q, .k6 A B D F Q S, .k6 A B D G K O,
  .k6 A B D G L M, .k6 A B D G L Q, .k6 A B D G L S, .k6 A B D G L T, .k6 A B D G M O, .k6 A B D G M Q, .k6 A B D G M S, .k6 A B D G M T,
  .k6 A B D G O Q, .k6 A B D G O T, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G S T, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D L O Q
]
private def sp18 : List (OrigSpec) := [
  .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D O Q S, .k6 A B D Q S T,
  .k6 A B E I L Q, .k6 A B F G S T, .k6 A B F L S T, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B G I M O, .k6 A B G L O Q, .k6 A B G Q R S,
  .k6 A B G Q S T, .k6 A B L M O Q, .k6 A B L O Q T, .k6 A B L O R S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M Q R S, .k6 A B Q R S T,
  .k6 A D E I L M, .k6 A D F G Q T, .k6 A D F G S T, .k6 A D F L O Q, .k6 A D F L Q T, .k6 A D F Q S T, .k6 A D G K M O, .k6 A D G L M T
]
private def sp19 : List (OrigSpec) := [
  .k6 A D G L O Q, .k6 A D G L Q S, .k6 A D G L Q T, .k6 A D G L R S, .k6 A D G L S T, .k6 A D G M O Q, .k6 A D G M S T, .k6 A D G Q S T,
  .k6 A D L M O Q, .k6 A D L O Q S, .k6 A D L O Q T, .k6 A D L O R S, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M Q R S, .k6 A E F G L S,
  .k6 A E F G M S, .k6 A E F G M T, .k6 A E F G Q S, .k6 A E F G S T, .k6 A E F L O Q, .k6 A E G J K L, .k6 A E G Q S T, .k6 A E I L Q S,
  .k6 A E I L S T, .k6 A E L M O Q, .k6 A E L O Q S, .k6 A E L O Q T, .k6 A F G I K L, .k6 A F G I K O, .k6 A F G I L M, .k6 A F G I L Q
]
private def sp20 : List (OrigSpec) := [
  .k6 A F G I L S, .k6 A F G I M Q, .k6 A F G L Q S, .k6 A F G L S T, .k6 A F L M O Q, .k6 A F L O Q S, .k6 A F L O Q T, .k6 A F L O R S,
  .k6 A F L Q R S, .k6 A F L Q S T, .k6 A F M O R S, .k6 A F M Q R S, .k6 A F O R S T, .k6 A G I L M Q, .k6 A G I L M S, .k6 A G I L Q T,
  .k6 A G I L S T, .k6 A G I M S T, .k6 A G I Q S T, .k6 A G L M O Q, .k6 A G L O Q S, .k6 A G L O Q T, .k6 A G L O R S, .k6 A G L Q R S,
  .k6 A G L Q S T, .k6 A G M O R S, .k6 A G M Q R S, .k6 A G O R S T, .k6 A I L Q S T, .k6 A L M O Q S, .k6 A L M O Q T, .k6 A L M O R S
]
private def sp21 : List (OrigSpec) := [
  .k6 A L M Q S T, .k6 A L O Q S T, .k6 A L O R S T, .k6 A L Q R S T, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D F G L M, .k6 B D F G L S,
  .k6 B D F L O Q, .k6 B D F M S T, .k6 B D G L O Q, .k6 B D I L M Q, .k6 B D I L M S, .k6 B D I L M T, .k6 B D I L Q S, .k6 B D I L S T,
  .k6 B D I M O Q, .k6 B D I M S T, .k6 B D I Q S T, .k6 B D L M O Q, .k6 B D L O Q S, .k6 B D L O R S, .k6 B D L O S T, .k6 B D M O R S,
  .k6 B D M Q R S, .k6 B E F G K L, .k6 B E F G L M, .k6 B E F G L Q, .k6 B E F G L S, .k6 B E F G O Q, .k6 B E F G S T, .k6 B E F I L Q
]
private def sp22 : List (OrigSpec) := [
  .k6 B E G I O Q, .k6 B E G J K L, .k6 B E G L M T, .k6 B E G L O Q, .k6 B E M O R S, .k6 B F G I L Q, .k6 B F G I O Q, .k6 B F G J K L,
  .k6 B F G L O Q, .k6 B F L O R S, .k6 B F L Q R S, .k6 B F M O R S, .k6 B F M Q R S, .k6 B G I O R S, .k6 B G L M O Q, .k6 B G L O Q S,
  .k6 B G L O Q T, .k6 B G L O R S, .k6 B G L Q R S, .k6 B G M O R S, .k6 B L M O Q S, .k6 B L M O R S, .k6 B L O R S T, .k6 D E F G K L,
  .k6 D E F G L M, .k6 D E F G L Q, .k6 D E F G L S, .k6 D E F G L T, .k6 D E F G O Q, .k6 D E F G S T, .k6 D E F I L M, .k6 D E F I L Q
]
private def sp23 : List (OrigSpec) := [
  .k6 D E F I L T, .k6 D E G L O Q, .k6 D E I L M Q, .k6 D E I L Q S, .k6 D E I M O Q, .k6 D E I Q S T, .k6 D E J M O Q, .k6 D E L O Q S,
  .k6 D F G I K O, .k6 D F G I L M, .k6 D F G J K L, .k6 D F G Q S T, .k6 D F I L M Q, .k6 D F I L Q S, .k6 D F I M O Q, .k6 D F I O Q S,
  .k6 D F I O Q T, .k6 D F I O R S, .k6 D F J L R S, .k6 D F L Q R S, .k6 D F M O R S, .k6 D F M Q R S, .k6 D G L M O Q, .k6 D G L O Q S,
  .k6 D G L O Q T, .k6 D G L Q R S, .k6 D L M O Q S, .k6 D L O Q S T, .k6 D M O R S T, .k6 E F G L M T, .k6 E G L M O Q, .k6 E G L O Q S
]
private def sp24 : List (OrigSpec) := [
  .k6 E G L O Q T, .k6 E G L O R S, .k6 E G M Q R S, .k6 E I J M O Q, .k6 E L O Q S T, .k6 E L O R S T, .k6 E M O R S T, .k6 F G I K L S,
  .k6 F G I K L T, .k6 F G I K M O, .k6 F G I L M Q, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I L S T,
  .k6 F G I M O Q, .k6 F G I M R S, .k6 F G I M S T, .k6 F G I O Q S, .k6 F G I O Q T, .k6 F G I O R S, .k6 F G I Q S T, .k6 F G J M O Q,
  .k6 F G L M O Q, .k6 F G L O Q S, .k6 F G L O Q T, .k6 F G L O R S, .k6 F G L Q R S, .k6 F G L Q S T, .k6 F G M Q R S, .k6 F G O Q S T
]
private def sp25 : List (OrigSpec) := [
  .k6 F G O R S T, .k6 F I J M O Q, .k6 F I O R S T, .k6 F L M O Q S, .k6 F L M O Q T, .k6 F L M O R S, .k6 F L M Q R S, .k6 F L M Q S T,
  .k6 F L O Q S T, .k6 F L O R S T, .k6 F L Q R S T, .k6 F M Q R S T, .k6 G I K R S T, .k6 G I L M Q S, .k6 G I L M Q T, .k6 G I L M S T,
  .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I M R S T, .k6 G I O Q S T, .k6 G I O R S T, .k6 G J M O Q S, .k6 G J M Q R S, .k6 G L M O Q S,
  .k6 G L M O Q T, .k6 G L M O R S, .k6 G L M Q R S, .k6 G L M Q S T, .k6 G L O Q S T, .k6 G L O R S T, .k6 G L Q R S T, .k6 G M O R S T
]
private def sp26 : List (OrigSpec) := [
  .k6 I J K M R T, .k6 I J L M O Q, .k6 I J L M R S, .k6 I J L O Q S, .k6 I J M O Q S, .k6 I J M O R S, .k6 I J M Q R S, .k6 I J O Q S T,
  .k6 I J O R S T, .k6 I K M R S T, .k6 J M O Q S T, .k6 L M O Q S T, .k6 L M O R S T, .k6 L M Q R S T, .j35 A G E B D F, .j35 A I G B D F,
  .j35 A I G B E F, .j44 A J D F B E, .j44 A J F G B D, .j44 A J G I B D, .j44 A J G I B F, .j44 A L B D F G, .j44 A L B F D G, .j35 A L B B D G,
  .j35 A L B D G K, .j35 A L B E F G, .j35 A L E B D G, .j35 A L F B D G, .j35 A L F B D I, .j35 A L G B D F, .j35 A L G B D G, .j35 A L G B D I
]
private def sp27 : List (OrigSpec) := [
  .j35 A L G B D J, .j35 A L G B E F, .j35 A L G B E I, .j35 A L G D E I, .j35 A L G D F I, .j44 A M B D E F, .j44 A M B L D G, .j44 A M D E B F,
  .j44 A M D F B E, .j35 A M B D G L, .j35 A M F B D G, .j35 A M F G I L, .j35 A M G B D F, .j35 A M G B D L, .j35 A M G F I L, .j35 A M L B D G,
  .j35 A M L F G I, .j44 A O D L J K, .j44 A O F L D G, .j35 A O L B D G, .j35 A O L E J M, .j35 A O L G I K, .j35 A O M B D G, .j35 A Q B D L O,
  .j35 A Q L G I O, .j35 A Q M B D G, .j44 B L D E D G, .j35 B L G D F I, .j35 B L G E F I, .j35 B L G F J K, .j44 B M D I E F, .j44 B M D I E J
]
private def sp28 : List (OrigSpec) := [
  .j44 B M D I F J, .j44 B M D L J K, .j44 B M G L J K, .j35 B M E E G L, .j35 B M F D I L, .j35 B M G D I L, .j35 B M L D F G, .j35 B M L D G K,
  .j35 B M L E F G, .j35 B M L F G I, .j44 B O D E J K, .j44 B O D I E J, .j44 B O D I E K, .j44 B O D I F K, .j44 B O D L E J, .j44 B O D L J K,
  .j44 B O G L E K, .j44 B O G L J K, .j44 B O I L D I, .j44 B O I L J K, .j35 B O L D I K, .j35 B O L E F G, .j35 B O L E J M, .j35 B O L F G M,
  .j35 B Q F D G L, .j35 B Q F D I O, .j35 B Q G D I L, .j35 B Q G D I O, .j35 B Q G D L O, .j35 B Q G D M O, .j35 B Q L D I M, .j35 B Q L D I O
]
private def sp29 : List (OrigSpec) := [
  .j35 B Q M D G L, .j35 B Q M D I O, .j35 B R Q D G K, .j44 D J G I E F, .j44 D K G I E F, .j44 D K G I E J, .j44 D L F G E I, .j44 D L F G E J,
  .j44 D L F G E K, .j44 D L F G J K, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F I J K, .j35 D L G E F G, .j35 D L G E F I, .j35 D L G E G I,
  .j35 D L G E I K, .j35 D L G E J K, .j35 D L G F G I, .j35 D L G F I K, .j35 D L G F J K, .j35 D L G G J K, .j35 D L G I J K, .j44 D M F G J K,
  .j44 D M F I E K, .j44 D M F L E F, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G I F J
]
private def sp30 : List (OrigSpec) := [
  .j44 D M G I F K, .j44 D M G K E J, .j44 D M G L E G, .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L F G, .j44 D M G L F J, .j44 D M G L J K,
  .j44 D M I L E J, .j35 D M F E I L, .j35 D M G E F I, .j35 D M G E I L, .j35 D M G F I L, .j35 D M G F J L, .j35 D M L E F G, .j35 D M L E F I,
  .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F I K, .j35 D M L F J K, .j44 D O F G E K, .j44 D O F I E K, .j44 D O F L E J, .j44 D O F L J K,
  .j44 D O F L J M, .j44 D O F M E J, .j44 D O F M E K, .j44 D O G I E J, .j44 D O G I E K, .j44 D O G I E M, .j44 D O G I J K, .j44 D O G L E G
]
private def sp31 : List (OrigSpec) := [
  .j44 D O G L E I, .j44 D O G L E J, .j44 D O G L E K, .j44 D O G L F J, .j44 D O G L F K, .j44 D O G L F M, .j44 D O G L J K, .j44 D O G L J M,
  .j44 D O G M E J, .j44 D O G M E K, .j44 D O G M F J, .j44 D O G M F K, .j44 D O G M J K, .j44 D O I L E K, .j44 D O I L F J, .j44 D O I L J K,
  .j44 D O I M E K, .j44 D O L M F J, .j35 D O F I K M, .j35 D O F J K M, .j35 D O G E F K, .j35 D O G E G M, .j35 D O G E I M, .j35 D O G F I M,
  .j35 D O G F J K, .j35 D O G F K M, .j35 D O G I K M, .j35 D O L E F G, .j35 D O L E F I, .j35 D O L E F K, .j35 D O L E I K, .j35 D O L E I M
]
private def sp32 : List (OrigSpec) := [
  .j35 D O L E J K, .j35 D O L E J M, .j35 D O L F G I, .j35 D O L F G M, .j35 D O L F I K, .j35 D O L F I M, .j35 D O L F J K, .j35 D O L F K M,
  .j35 D O M E J K, .j35 D O M F J K, .j44 D Q F L J M, .j44 D Q F L J O, .j44 D Q F M J O, .j44 D Q G I L O, .j44 D Q G L E F, .j44 D Q G L J M,
  .j44 D Q G L J O, .j44 D Q G M F J, .j44 D Q G M J O, .j35 D Q F E I L, .j35 D Q F E I M, .j35 D Q G E I L, .j35 D Q G E I M, .j35 D Q G E I O,
  .j35 D Q G E M O, .j35 D Q G F I L, .j35 D Q G F I M, .j35 D Q G F I O, .j35 D Q G F J L, .j35 D Q G F J M, .j35 D Q G F J O, .j35 D Q G F M O
]
private def sp33 : List (OrigSpec) := [
  .j35 D Q G I L M, .j35 D Q G I M O, .j35 D Q G J M O, .j35 D Q G L M O, .j35 D Q L E F G, .j35 D Q L E F I, .j35 D Q L E I M, .j35 D Q L E I O,
  .j35 D Q L F I O, .j35 D Q L F J O, .j35 D Q M E I L, .j35 D Q M E L O, .j35 D Q M F I L, .j35 D Q M F J O, .j44 D R F O I K, .j44 D R G I E K,
  .j44 D R G I E M, .j44 D R G K E J, .j44 D R G O F I, .j44 D R G O F K, .j44 D R G O I K, .j44 D R G O J K, .j44 D R G Q E G, .j44 D R I M E K,
  .j44 D R I O E K, .j44 D R I O E M, .j44 D R L O F I, .j44 D R M O E J, .j44 D R M O E K, .j35 D S G E I L, .j35 D S G F I Q, .j35 D S G F J M
]
private def sp34 : List (OrigSpec) := [
  .j35 D S G F J Q, .j35 D S G I O Q, .j35 D S G I O R, .j35 D S G J K Q, .j35 D S G J O Q, .j35 D S G L O Q, .j35 D S G L O R, .j35 D S G M Q R,
  .j35 D S L F I Q, .j35 D S Q F I O, .j44 E K F J I J, .j44 E K G I F J, .j35 E L G F J K, .j35 E L G I J K, .j44 E M F G J K, .j44 E M F I J K,
  .j44 E M F L J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I I J, .j44 E M G I J K, .j44 E M G L F K, .j44 E M G L J K, .j44 E M I K F J,
  .j44 E M I L F J, .j44 E M I L J K, .j35 E M L F J K, .j44 E O F I J K, .j44 E O F I K M, .j44 E O F L J K, .j44 E O F L K M, .j44 E O G I F K
]
private def sp35 : List (OrigSpec) := [
  .j44 E O G I J K, .j44 E O G L F K, .j44 E O G L J K, .j44 E O G L K M, .j44 E O G M J K, .j44 E O I L F K, .j44 E O I L J K, .j44 E O I L J M,
  .j44 E O I L L M, .j44 E O I M F K, .j44 E O J L F K, .j35 E O L F G M, .j35 E O L F I M, .j35 E O L F J K, .j35 E O L F J M, .j35 E O L F K M,
  .j35 E O M F J K, .j35 E O M I J K, .j44 E Q F L M O, .j35 E Q F L M O, .j35 E Q G F M O, .j35 E Q G J M O, .j35 E Q G L M O, .j44 E R G Q F J,
  .j44 E R I K F J, .j44 E R I M J K, .j44 E R I O F K, .j44 E R I O F M, .j44 E R I O J M, .j44 E R J K F M, .j44 E R L O F J, .j44 E R M O F K
]
private def sp36 : List (OrigSpec) := [
  .j44 F K G I I J, .j35 F L G I J K, .j44 F M G I J K, .j44 F M G L J K, .j44 F M I L J K, .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K,
  .j44 F O G I J K, .j44 F O G L I K, .j44 F O G L J K, .j44 F O G L J M, .j44 F O G M J K, .j44 F O I L J K, .j44 F O I L K M, .j44 F O I M J K,
  .j44 F O L M J K, .j35 F O G I J K, .j35 F O G I K M, .j35 F O G J K M, .j35 F O L G I K, .j35 F O L G I M, .j35 F O L G J K, .j35 F O L I J K,
  .j35 F O L J K M, .j35 F O M G I K, .j35 F O M G J K, .j35 F O M I J K, .j44 F Q G I J K, .j44 F Q G L I O, .j44 F Q G L J K, .j44 F Q G L J M
]
private def sp37 : List (OrigSpec) := [
  .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G M I L, .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q I L M O, .j35 F Q G I L M, .j35 F Q G I M O,
  .j35 F Q G J M O, .j35 F Q G L M O, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G M O, .j35 F Q M G I L, .j35 F Q M G I O, .j35 F Q M G L O,
  .j35 F Q O G L O, .j44 F R G O I K, .j44 F R G O J K, .j44 F R G O K M, .j44 F R I O J K, .j44 F R I O J M, .j44 F R L O G I, .j44 F R M O J K,
  .j44 F R O Q I K, .j35 F R O G I K, .j35 F R Q G I K, .j44 F S G Q L O, .j44 F S I Q K R, .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G I O Q
]
private def sp38 : List (OrigSpec) := [
  .j35 F S G I O R, .j35 F S G J K Q, .j35 F S G J K R, .j35 F S G J M Q, .j35 F S G J O Q, .j35 F S G J O R, .j35 F S G L O Q, .j35 F S G L O R,
  .j35 F S G L Q R, .j35 F S G M Q R, .j35 F S L G I Q, .j35 F S M G I Q, .j35 F S Q G I O, .j35 F S Q G I R, .j35 F S Q G L O, .j35 F S Q L M O,
  .j35 F T G I L Q, .j35 F T G I L S, .j35 F T G I M S, .j35 F T G I Q S, .j35 F T G L O Q, .j35 F T G L Q S, .j35 F T G O R S, .j44 G O I L L M,
  .j44 G O L M I K, .j44 G O L M J K, .j35 G O L I K M, .j35 G O L J K M, .j44 G Q I L J K, .j44 G Q L M J K, .j35 G Q I J M O, .j35 G Q L I M O
]
private def sp39 : List (OrigSpec) := [
  .j35 G Q L J M O, .j35 G Q L L M O, .j35 G Q M J L O, .j44 G R I O J K, .j44 G R L O I K, .j44 G R L O J K, .j44 G R L O K M, .j44 G R L Q I M,
  .j44 G R L Q J K, .j44 G R L Q J M, .j44 G R M O I K, .j44 G R M O J K, .j44 G R M Q J K, .j44 G R O Q I K, .j44 G R O Q I M, .j44 G R O Q J K,
  .j35 G R L J K M, .j44 G S L Q K R, .j35 G S L I M R, .j35 G S L I O Q, .j35 G S L I O R, .j35 G S L J K Q, .j35 G S L J K R, .j35 G S L J O R,
  .j35 G S L M O Q, .j35 G S L M O R, .j35 G S M I O R, .j35 G S M J O R, .j35 G S M L O Q, .j35 G S M L O R, .j35 G S M L Q R, .j35 G S Q I M O
]
private def sp40 : List (OrigSpec) := [
  .j35 G S Q I M R, .j35 G S Q I O R, .j35 G S Q J M R, .j35 G S Q J O R, .j35 G S Q L M O, .j35 G S Q L M R, .j35 G S Q L O R, .j44 G T L S J K,
  .j35 G T L I L Q, .j35 G T L I O Q, .j35 G T L I Q S, .j35 G T L I R S, .j35 G T L J K L, .j35 G T L M O Q, .j35 G T L M Q S, .j35 G T L O Q S,
  .j35 G T L O R S, .j35 G T M L O Q, .j35 G T M L Q S, .j35 G T M O R S, .j35 G T O L O Q, .j35 G T Q L M O, .j35 G T Q L O S, .j35 G T Q L Q S,
  .j35 G T Q O R S, .j35 G T S J Q R, .j35 G T S L O Q, .j35 G T S L Q R, .j35 G T S M Q R, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M
]
private def sp41 : List (OrigSpec) := [
  .j44 I Q L O J K, .j35 I Q L J L O, .j35 I Q L J M O, .j44 I R L M J K, .j44 I R L O J K, .j44 I R L O J M, .j44 I R L O K M, .j44 I R L Q J K,
  .j44 I R L Q J M, .j44 I R L Q K M, .j44 I R M O J K, .j44 I R M Q J K, .j44 I R O Q J K, .j44 I R O Q J M, .j44 I R O Q K M, .j35 I R O J K L,
  .j44 I S L O J R, .j44 I S L O K R, .j44 I S L Q J R, .j44 I S L Q K R, .j44 I S L Q M R, .j44 I S M O J R, .j44 I S M O K R, .j44 I S M Q J R,
  .j44 I S M Q K R, .j44 I S O Q J R, .j44 I S O Q K R, .j44 I S O Q M R, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J O R, .j35 I S L M O R
]
private def sp42 : List (OrigSpec) := [
  .j35 I S M J K R, .j35 I S M J O Q, .j35 I S M J O R, .j35 I S Q J K R, .j35 I S Q J M O, .j35 I S Q J M R, .j35 I S Q J O R, .j44 I T L Q J K,
  .j44 I T L Q R S, .j44 I T L S J K, .j44 I T L S M R, .j44 I T M O R S, .j44 I T M Q J K, .j44 I T O Q K R, .j44 I T O Q M R, .j44 I T O Q R S,
  .j44 I T O S K R, .j44 I T O S M R, .j44 I T Q S K R, .j44 I T Q S M R, .j44 I T R S K M, .j35 I T L J K L, .j44 J Q K M M O, .j44 J S L M O Q,
  .j44 J S L M O R, .j44 J S L Q M R, .j44 J S L Q O R, .j44 J S M Q O R, .j44 J T M S Q R, .j44 K R O Q M O, .j44 K R O Q M Q, .j44 K S L Q M R
]
private def sp43 : List (OrigSpec) := [
  .j44 K S O Q M O, .j44 K S O Q M R, .j44 K S O Q Q R, .j44 K T L M R S, .j44 K T L S M R, .j44 K T O Q M R, .j44 K T O Q R S, .j44 K T Q S M R,
  .j35 K T L M R S, .j35 L S Q M O R, .j35 L T M O Q S, .j35 L T M O R S, .j35 L T Q M O S, .j35 L T Q O R S, .j35 L T S M O Q, .j35 L T S M O R,
  .j35 L T S M Q R, .j44 M T O Q R S, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15)))) (.node (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18))) (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21)))))) (.node (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26)))) (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))) (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N L M O,P E J O,N G L O,P L M T],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k D B M,k B E Q,k B I A,k F S J,k A D L,k D I R,k D R A,k E S T,k F J A,k B F T]), ([N D E J,P O Q S,P Q S T],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k B D J,k B F T,k D B E,k D B M,k B I A,k D M T,k E B D,k E F M,k E K B,k B G G,k F J A,k B M B,k A G B,k G B R,k D F B]),
  ([P O Q S,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A S I,k B D F,k D B A,k D B E,k D B M,k B I A,k B K R,k B K S,k A S G,k B D E,k E A L,k E E I,k E F M,k E G G,k G J K,k G K D,k B S A,k F A S,k E S L,k E S T,k G K B,k E F B,k E G L,k B T L,k G E O,k D D A,k D D K,k A M M,k F A T,k F S L,k B R S,k B R G,k E G J,k G J I,k B L A,k G B M,k G I E,k E B I,k D F B,k B M Q,k B D G,k D S L,k D S S,k F L J,k B M T]), ([N F G L,P F I O,P D G L,N E F J,P R S T,N G L O],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A R,k B S M,k A A J,k D B M,k B E Q,k G J O,k F L K,k D J A,k B O K,k F M O,k G E M]),
  ([P I O Q,P F G I,P D G L,N E J K,P G I O,P R S T],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k E D D,k F O L,k A A J,k D B E,k B E Q,k G J F,k E E K,k D I S,k B R L,k F T E,k F T I,k G J O,k D J A]), ([P I K M,P O Q T,P L M O,P F G I,P G I K],[k A A M,k E B J,k F L E,k D D K,k E E D]),
  ([P F G I,P L M O,P B D I,P R S T,N E J K,P D G L,P G I O],[k A A A,k A A D,k A A L,k A A M,k A A R,k G K E,k G K G,k A K E,k B K R,k G E M,k G E O,k B R L,k G F K,k G J F,k B L B,k G K I,k A S J,k B Q K,k A K M,k G I T,k B R S]), ([P L M O,P G L T,P D G L,P R S T,N G L O,P D E F,P D E K,P B D I,N E J K],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k A A J,k B R J,k B S D,k B E Q,k E O B,k E G M,k E S M,k G K J,k B M Q,k D S L,k B S M,k F L K,k G J O,k B O I,k B O K,k D J A,k F S L,k G E K,k A L G,k D D K,k E Q Q,k F S R]),
  ([N L M T,N E J K,P R S T],[k A A A,k A A E,k A A I,k A A K,k G J B,k A A J,k B R L,k G J L,k G E D]), ([P G L T,P F G L,P E F G,P D G L],[k A A D,k A A K,k A A R,k D S L,k B I A,k B D G,k D F B]),
  ([P M O Q,P A B D,N M O R,N G L T,P O Q T,P L M O],[k A A D,k A A R,k G B O,k D M Q,k B I A,k B L T,k E J R]), ([P A B D,N J M R,N E J K,P R S T,P B E J,N G L T,P O Q T,P D G L],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K E,k G K L,k A A J,k B R J,k D B E,k B I A,k A R K,k E A I,k E I G,k F S J,k D I A,k E G M,k G K O,k D D A,k D D K,k E M F,k F S L,k B R S,k B R G,k G I T]),
  ([N L O R,P O Q T,N E J K,P R S T,P E F G,P B E J,P D G L,N G L O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K E,k G K L,k B F F,k B S M,k D A Q,k A T J,k G E D,k B R J,k D A M,k D B A,k A I M,k B E Q,k B K R,k E A O,k G K M,k A T I,k B E T,k B R L,k A I L,k A B L,k G E E,k F S J,k B L I,k D J K,k G K Q,k E G M,k G B J,k A J I,k B D G,k B D S,k B T L,k G F K,k E O B,k E R Q,k F A L,k F A M,k A B R,k B S O,k B O A,k E I J,k G B O,k D I A,k D D A,k D D K,k E M D,k E M F,k F M A,k B R S,k B M D,k G I T]), ([N G L T,P O Q T,N E J K,P R S T,P E F G,P B E J,P D G L,P G I O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K E,k G K L,k G B J,k A A J,k B R J,k D B A,k D B E,k A I M,k B E Q,k B K R,k A R K,k B T L,k G E M,k E A I,k A I L,k A B O,k G E O,k F S J,k B E T,k B R L,k G K R,k D J K,k G K Q,k E G M,k G F K,k D O A,k D S F,k A J I,k B D G,k B D S,k E R Q,k F A L,k F A M,k E M D,k B S O,k B O A,k G B O,k D D A,k D D K,k E K D,k F M A,k B R S,k B M D,k G I T]),
  ([N J K R,P E F G,P R S T,N G L O,N E J K,P D G L],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k A K Q,k B J G,k B R L,k G K L,k B R J,k B S D,k A I M,k B E Q,k B I A,k A K O,k G J F,k A I L,k D I R,k B G D,k F S J,k E S M,k G K S,k D F B,k B D G,k B D S,k G K K]), ([P G L T,N E J K,P R S T,N G L O,P D G L],[k A A D,k A A K,k A A L,k A A Q,k A A R,k G K L,k B R J,k A I M,k B E Q,k B I A,k A I L,k D I R,k D F B,k F S J,k B D G,k B D K,k B D S,k G K K])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N A B D,N E J K,P R S T,N G L O,P D G L],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K L,k G L A,k A A S,k B D G,k B D K,k A A J,k B R J,k B S D,k A I M,k A R K,k B E D,k E O B,k G B S,k E S M,k A I L,k F S J,k A E R,k B D S,k E G M,k G K J,k B M Q,k G K T,k F T E,k F T R,k G E K,k G J O,k D Q O,k A R T,k F Q A,k B O I,k F S L,k A L G,k D D K,k E Q Q,k F S R]), ([P M O Q,N G L Q,N E J K,P R S T,N M Q R,N G L T,P A B D,P L M O],[k A A A,k A A K,k A A L,k A A Q,k A A R,k B F T,k A A J,k B A M,k E G M,k B R F,k G K O,k A Q O,k G J F,k F S S,k B R L,k B R Q,k G E K,k E Q O,k F S R]),
  ([N E J K,P D G L,N G L O,P R S T],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K E,k G K L,k G L A,k G L B,k B F T,k A A J,k B R J,k B S D,k D A M,k A I Q,k B I A,k B K R,k G J A,k A R K,k G B S,k A E G,k D E T,k B R K,k F S J,k D F R,k F S O,k E G O,k G L D,k D D A,k D D K,k F A T,k F S L,k A K L,k B R G,k B G B,k G I T,k E S M,k B R S,k G E E,k G E O,k D O A,k G J O,k G B J,k E K B,k G B I,k G J F,k G E I,k B R L,k D O B,k F F E,k E K I,k B I L,k E I B]), ([P J K R,P A B D,N G O R,P D J K],[k A A D,k A A M,k A A Q,k A A R,k F F E,k F T R,k B I A,k D F I]),
  ([N O Q T,P E F G,P A B D,N D L O,N G O R,P D F G,N G L O,N J K R,N M O Q,P R S T],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k D D L,k G J T,k D A G,k D B Q,k G J F,k B I A,k F S L,k B K B,k B T S,k D B K,k E L K,k F L K,k A G O,k D E A,k F J O,k B F K,k F A L,k F A O,k B S Q,k F Q B,k B Q F,k D F I,k B G Q,k F F B]), ([P D E F,N I O Q,N J K M,P I M O,N F I J,P A B D,P D F G,P D G L,P R S T,N G L O],[k A A D,k A A L,k A A M,k A A R,k G K E,k B T L,k D A M,k D B A,k B I A,k E O B,k A E G,k G K F,k D F R,k D E A,k F A M,k B G K,k F B D,k F B E,k B M T,k B O D,k G E Q,k G F L,k D B K]),
  ([N F G I,P A B D,P D G L,P R S T,N G L O,N M O Q],[k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K E,k G L E,k A L J,k B K D,k B M Q,k B S I,k A A J,k D A M,k D B G,k D B M,k D D A,k D D K,k B I A,k A L I,k F S L,k A D L,k A E G,k D F B,k E I K,k D Q T,k D F R,k G B S,k A J S,k F A S,k B F Q,k A D Q,k A F T,k B I L,k F I S,k G L F,k G L G,k D K L,k G B J,k G E O,k G L I,k B F K,k F J O,k F J Q,k B T O,k D A A,k G I T]), ([P M R S,P F G I,P A F L,P G I O,N M O Q,P R S T],[k A A I,k A A M,k A A R,k G J T,k G K E,k D B E,k D B G,k E D D,k D L F,k G F L,k F M E,k B L G]),
  ([P O Q T,P F G I,P K M R,P A F L,P G I O],[k A A I,k A A L,k A A M,k A A R,k E D D,k D B A,k D B E,k G E Q,k D L F,k B L A,k F M D]), ([P G I K,P F G I,P R S T,N G L O,P I K R],[k A A K,k A A L,k A A M,k F T D,k A A J,k D B A,k E E J,k F M D]),
  ([P A B D,N M O Q,N G L O,P R S T,P D G L],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k G L E,k G L J,k A A J,k D A M,k D B A,k D B M,k D D K,k B I A,k A G R,k F S L,k A D L,k A E G,k D E T,k E I L,k D Q T,k D F R,k A J S,k B F Q,k A F Q,k A F T,k F A Q,k F I L,k F I S,k E E A,k G L K,k A T L,k D B K,k B L J,k G L L,k A Q D,k G J F,k B Q L,k G L M,k B L A,k G E J,k G E Q,k D L I,k F O L]), ([N M O Q,P D G L,P R S T,N G L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G L E,k G L O,k A S I,k A A J,k D A L,k D A M,k D B A,k D B M,k D D K,k B E Q,k B I A,k B K R,k A A S,k B D G,k B D J,k A S G,k A R B,k A B O,k E O B,k E O E,k E O L,k F A S,k B E B,k F S K,k D J K,k D J L,k E K G,k G J F,k G J T,k G E E,k D I G,k D A T,k B R S,k F T F,k E Q T,k E O A,k B S L,k D Q J,k B M Q,k D K M,k F M D,k A B I,k D I L]),
  ([P G I K,P F G I,P M O Q,P R S T,N G L O,N K R S],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G L M,k A S I,k D A M,k D B A,k B E Q,k B I A,k B Q L,k A S G,k D K O,k F M D,k A D L,k A B I,k D Q T,k D I L,k A J S,k E O K,k B F Q]), ([P F G I,N O Q T,P R S T,P D G L,N G L O],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A R,k D A O,k G L E,k G L Q,k A A J,k D B Q,k G J F,k A G R,k B E Q,k B I A,k B A M,k G L R,k A G S,k A D L,k A D M,k E K K,k B A O,k E O E,k A B K,k A D T,k D Q T,k A F L,k A F M,k A T Q,k B D J,k A J S,k A B E,k F G Q,k D E S,k E I L,k B F Q,k F S J,k A F T,k D L D,k E G M,k F I S,k F G S,k A F S,k D K D,k D E K,k F O L,k F O M,k G G R,k B L T,k B L L,k E J R,k F Q F,k A D I,k D O A]),
  ([N G I K,N O Q T,P R S T,N G L O,P D G L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k D A O,k G L E,k G L Q,k G L S,k A A J,k D B Q,k G J F,k B I A,k E O E,k B A M,k B K D,k B M Q,k F K S,k A D L,k A E G,k B D J,k B A O,k D Q T,k D E S,k D E T,k D F B,k D F R,k A T Q,k A J S,k F S J,k G B S,k B F Q,k A J I,k E G M,k A F T,k F I D,k F I S,k F S R,k E F D,k B T F,k G E K,k A T L,k B T S,k B L J,k F G L,k F L B,k A Q D,k B F K,k D E A,k E R R,k F A L,k B G K,k B O E,k B S Q,k D F I,k F F A,k B O G,k G G I,k G G R,k D F T,k F E I]), ([P A B D,N F I J,P D F G,N G L O,N K R S,P G I K,P R S T,P D G L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G L O,k A A J,k D A L,k D A M,k D B A,k D B M,k B I A,k B A M,k A D L,k A E G,k D E R,k D E S,k D E T,k D F B,k E I K,k B A O,k D Q T,k D F R,k B L M,k B L O,k F S I,k G B S,k A S S,k A T Q,k A J S,k A O O,k A O R,k A J I,k D K J,k E G M,k B F Q,k F S R,k G B L,k E R S,k B T F,k G E K,k B Q L,k B T S,k F T K,k F T O,k F I K,k F L B,k D F D,k D F I,k B F K,k D E A,k E R K,k B G K,k B O G,k F F A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D E J,P A D L,P M O Q,P R S T,P E J K],[k A A E,k A A K,k A A L,k A A M,k A A J,k B A M,k D B M,k B A O,k F B I,k A T Q,k E A M,k E R T,k D D D,k D J I]), ([P D G L,N G L O,P R S T],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G L E,k G L Q,k A A J,k D B M,k B E Q,k B I A,k B A M,k A B O,k B A O,k G M B,k A T Q,k B D J,k D E S,k D F B,k E I L,k F S J,k D L D,k E G M,k F L G,k G K O,k G J F,k G L S,k G L T,k B K D,k G M A]),
  ([P G I K,N G L O,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G M D,k A A J,k B S D,k D A E,k D B A,k D B M,k B K S,k B L R,k E T A,k E T F,k E G I,k D O A,k E B E,k E E J,k G J O,k B D K,k E K E,k B G G,k F M D,k E I B,k A G B,k B K D,k B M Q,k B I M,k B I S,k F I T,k F J A,k B F L,k B F T,k E O B,k E O O,k E S T,k B Q A,k F L K,k B S A,k E T B,k F B S,k B G M,k E F Q,k D E G,k E G R,k G E G,k B K J,k F R S]), ([P D F G,N G L O,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G M D,k A A J,k B S D,k D A E,k D B M,k B K S,k B L E,k B L R,k E T A,k E G I,k E Q A,k E B E,k G J O,k B D K,k B M Q,k B G G,k A G B,k F I T,k F J A,k B F L,k B F T,k E O B,k E O O,k E S T,k B Q A,k F L K,k B S A,k E T B,k B O K,k F M S,k B G M,k E F Q,k D E G,k G E G,k D L R,k F R S,k E G R,k B K J]),
  ([N G L O,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G M D,k G M F,k A A J,k B S D,k D B M,k B K R,k B L E,k B L R,k A G T,k B K D,k E T A,k E B E,k E E J,k G J L,k G J O,k B G B,k B G G,k E B M,k E B Q,k A F S,k G D O,k F I O,k F I Q,k A O K,k E G M,k B F T,k D D K,k E Q K,k G E A,k B R Q]), ([P M O Q,P E J K,N E G L,N M Q R,P F G L,P L M O],[k A A L,k E D I,k B A M,k F I F,k D B I]),
  ([N D F G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G M G,k A S I,k B K D,k A A J,k D B E,k D B M,k B E Q,k B I A,k B L E,k A Q A,k A S G,k E F O,k A R M,k D I S,k A D L,k A D T,k A L M,k A L R,k B J T,k B M E,k B Q O,k G E D,k A R L,k A G T,k D Q T,k D R B,k E D K,k F O R,k F O S,k A M D,k E D S,k A J S,k G J F,k E E L,k B F Q,k B M J,k B R L,k D D E,k E O K,k E O L,k D T A,k B Q L,k B D J,k G D O,k A B A,k D E O,k D F I,k G M I,k D G Q,k F F D,k D D K,k G J T,k A F G,k F A B,k D B K,k G E F,k B I G,k B J R,k E I M,k F Q J,k A D B,k D L M]), ([N I K M,P I K R,P R S T,P A B D,N F G O,N E F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G M G,k G M J,k B M T,k A S I,k A A J,k D B E,k D B M,k B E Q,k F O T,k F Q I,k A S G,k E F O,k F L T,k D I S,k D M L,k B M E,k E Q B,k A D G,k B G K,k E I R,k D E G,k D E O,k B I G,k F S F,k F E Q]),
  ([N K R S,P G I K,P R S T,N M O Q,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G M E,k G M J,k A S I,k A A J,k D B A,k D B E,k D B G,k D D K,k B E Q,k B I A,k D T K,k A S G,k E F O,k D T I,k A R M,k G D R,k D I S,k A D L,k A L I,k B T D,k G E D,k B M Q,k A R L,k D Q T,k D R B,k B T S,k D F I,k A J S,k F G M,k B F Q,k B F K,k E O S,k D S M,k E O Q,k B Q L,k G M K,k A O Q,k G E F,k D B K,k E F A,k G J T,k B O D,k D M E,k F A G,k B G K,k D E G,k E I O,k F S D,k B K Q]), ([P G I K,P A B D,P R S T,N M O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G K E,k G M E,k G M J,k G M L,k A S I,k A A J,k D B E,k D D K,k B E Q,k B I A,k B K R,k D T K,k E E M,k G J F,k A S G,k E F O,k D I S,k A L I,k D M E,k D R S,k E A S,k G D D,k B M E,k B Q O,k B T D,k G E E,k F G O,k D F J,k E I R,k B F Q,k B I I,k E O S,k F A K,k B J D,k B Q K,k E J A,k G I T,k D A A,k F I G,k B E B,k E K M,k B M T,k E Q B,k B G K,k D E G,k E I O,k F S D,k B K Q]),
  ([P B D F,P O Q T,N L O R,P A B D,N A G L,P D F G],[k A A I,k A A M,k E I O,k D E G,k D B E,k B K Q,k F S D]), ([P A B D,N M O Q,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A Q,k A A R,k G K E,k G M G,k G M J,k G M M,k A A J,k D B E,k D B G,k D D K,k B E Q,k B I A,k B L E,k A Q A,k D T K,k B L A,k E F O,k A R M,k G D R,k D I S,k A D M,k E F D,k A L I,k B T D,k G E F,k A R L,k E O R,k B T O,k D B K,k D F I,k F G L,k G J T,k B F K,k D M E,k E O Q,k G M O,k B O E,k B G K,k D T S,k F A G,k G F L,k B O D]),
  ([N M O Q,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G K E,k G M G,k G M Q,k A A J,k D B E,k D D K,k B E Q,k B K R,k B D J,k E F O,k G D R,k D I S,k G E E,k E O T,k A K M,k B R G,k B R S,k G I T]), ([N A B D,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G M G,k G M R,k B D J,k B D K,k A A J,k B S D,k D B E,k D B M,k A I M,k B D R,k B A M,k E F O,k E T O,k A I L,k D O K,k B A O,k G E D,k B D S,k E O T,k A L G,k B R L,k G K L,k E R D,k G J F,k D O O,k E F I,k G D O]),
  ([P O Q T,P M O Q,P E I L,N J K R,P A B D,P D J L,P G L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k B A M,k D B E,k D B M,k B I A,k B A O,k D M E,k E A I,k E A S,k G B T,k A T Q,k E I S,k F G O,k D F G,k B I M,k B F Q,k E R G,k E R L,k E F I,k G D O]), ([P I R S,P D F I,P L M O,P R S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G M G,k G M R,k G M S,k A A J,k D B E,k D B M,k B E Q,k B I A,k B K S,k A Q A,k B A M,k E F O,k A B A,k D I S,k A D L,k A S O,k E F D,k B A O,k B Q O,k B T D,k G E D,k D G Q,k D R B,k B M K,k A T Q,k G M T,k G G R,k G J F,k B K B,k B R L,k B T S,k E L A,k F G M,k B F K,k E O Q,k B O E,k F G R,k F D L,k D T Q,k D F L,k G G L,k G D E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N B D F,P L M O,P R S T,N A G L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G M G,k G M J,k G M R,k G M S,k A A J,k D B E,k D B M,k B E Q,k B I A,k B K S,k D T K,k B A M,k E F O,k A R M,k D I S,k A D L,k A S O,k A L I,k B A O,k B Q O,k B T D,k G E D,k A R L,k D Q T,k D R B,k B M K,k B G K,k A T Q,k D F I,k A J S,k G M T,k G O A,k B F Q,k G J F,k E J B,k B K B,k B T S,k F G M,k B E L,k E O Q,k B O G,k F F A,k F F K,k G D I,k D F R,k D F L,k E K T,k F E B]), ([P L M O,N A G L,P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G M G,k G M J,k G M R,k G M S,k G O B,k A A J,k D B M,k B L E,k B A M,k D E E,k E I O,k E F O,k A D E,k B A O,k F O J,k G E D,k E I B,k A T Q,k B I M,k E Q M]),
  ([N L M O,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G M G,k G M J,k G M R,k G M S,k D D D,k A A J,k D B E,k D B M,k B I A,k B K S,k B L E,k A Q A,k D T K,k D O D,k E B F,k E F O,k E F R,k G K A,k G D O,k A D L,k A S O,k E F D,k A L I,k E K F,k F J T,k B Q O,k B T D,k G E D,k E E Q,k D R B,k B M K,k B F Q,k D D E,k G M T,k D I I,k E R L,k D O E,k G J F,k D F G,k E K J,k B T S,k G D B,k F G M,k F L M,k B E L,k D E B,k D S Q,k B G K,k B O E,k F F A,k F D L,k B O G,k G G R]), ([P R S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G M G,k G M R,k G M S,k G O E,k A A J,k D B E,k D B M,k B E Q,k B A M,k G O D,k E F O,k A B A,k B A O,k D M B,k D M E,k G E D,k D G Q,k A T Q,k G J F,k E L A,k B K B]),
  ([P G L M,N E J M,P M O Q,P E I L,P L M R,P L M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A R,k G O F,k B B E,k E A F,k E F G,k B G A,k A A J,k B A M,k B E Q,k B K R,k E F K,k E Q F,k D D S,k E F J,k B A T,k A G F,k B R Q,k D D Q,k G E A,k G B E,k F D E,k D J G]), ([N I L Q,N E J M,P L M Q,P E I L,N B D J,N D F L,P J O Q,N F G S,P M O Q,P J K R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k G E G,k E O M,k B G A,k A A J,k D D R,k B K R,k B K S,k F R I,k A G G,k G E A,k F B L,k B F A,k B I Q,k B I S,k A B T,k F B K,k G F Q,k B R R,k D K I,k G J S]),
  ([P D F G,P E I L,N D F L,P L M O,P F I L,N B D J,P M O Q,P B D F,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k G O F,k B B E,k A D S,k D D T,k D E E,k D E F,k E G Q,k A D K,k A A J,k B A M,k B B B,k D B M,k F O J,k D K E,k B A O,k B S J,k E Q J,k A J S,k A T Q,k B A Q,k A Q M,k A J R,k B F Q,k E Q M,k D D Q,k B G F,k B I M,k A F S,k G E D,k F G S,k F R G,k B F T,k E Q K,k E S F,k B S A,k G O I,k D T B,k F D E,k G J J,k D F K,k B R Q,k G B A,k E S I,k B I R]), ([P J M O,P F G I,N B D J,N G L O,N D G L,P M O Q,P G J M],[k A A D,k A A G,k A A L,k A A R,k G O F,k E T G,k B A E,k E F E,k F S Q,k B A M,k B K R,k B I R,k E F F,k D D S,k B A T,k E D F,k D D Q,k G G E]),
  ([P E I L,N D F L,N D G L,P L M O,P M O Q,N B D J,P F I L,P B D F,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k B B E,k G O J,k A A J,k B A M,k D A L,k D B M,k D D R,k B I A,k B K S,k B K D,k B A O,k A D L,k A L K,k A R E,k A T Q,k D Q T,k E D I,k A Q M,k A J S,k E R G,k B F Q,k B I M,k A G J,k G E D,k A G B,k E D L,k F I F,k G O K,k B F T,k B I Q,k E R B,k E S T,k B F A,k B R Q,k B S A,k A B T,k G J J,k D K G,k G E G,k E D M,k F B R,k F B S,k B R R,k B I S,k G J S,k G F Q,k D K I]), ([N D F G,P L Q R,N E J M,N B D J,P D J M,N D G L,P J O Q,P L M Q,N G L M],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k B K E,k B K D,k A A J,k D D R,k B K S,k B L E,k E D M,k F B R,k F B S,k B R R,k B I S,k G J S,k G F Q,k E B R]),
  ([P L Q R,N E J M,P L M Q,P F I L,N B D J,N D F L,P D J M,P J O Q,P B D F,P A B D,N D G L,N G L M],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k G O M,k A A J,k D D R,k B K S,k D E F,k D E G,k F R I,k F B K,k F B L,k B R R,k B I S,k G J S,k G F Q,k F R T]), ([N E J M,N J M O,P A B D,P F I L,N E I L,N B D J,N D F L,N D G L,P L M O,P B D F],[k A A D,k A A I,k A A K,k A A M,k A A R,k A L A,k B R O,k B R Q,k B I Q,k A A J,k B L E,k B S A,k B B E,k E F J,k G J J,k G O O,k B Q Q,k E B O,k F Q Q,k B K D,k D E F]),
  ([P E J M,P D E J,P L M O,P M O Q,P L M R,N D F L,N D G L,N E L M],[k A A G,k A A L,k G O F,k B B E,k E Q K,k E R B,k A K T,k B A M,k E E B,k E E F,k F O J,k E D I,k D D S,k B A T,k E O G,k D D Q,k D T L,k G B E]), ([P D F G,N B F J,P F I Q,P M O Q,P J M O,P B D F,P A B D],[k A A D,k A A L,k A A M,k A A R,k G O F,k D E E,k D E G,k B A M,k B B B,k B K R,k F O I,k B A O,k E G D,k B J O,k B A Q,k D D S,k D D Q,k F S B,k G G E]),
  ([P B D F,N A G L,P A B D,P L M O,P M O Q],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A A T,k E I O,k A T B,k A A J,k B A M,k D A L,k D B M,k B I A,k B K R,k B L E,k B A O,k E I Q,k A D E,k A R E,k A T Q,k E G R,k E I B,k E I D,k A Q M,k B K I,k G O L,k B Q M,k B Q O,k F I J,k F J I,k B F T,k G O R,k G O Q,k G E A,k A M R,k G O S,k B K D,k A L K,k G O K,k E D L]), ([N G L M,P G L O,N L Q S,P Q S T,P M R S,N D G L,N B D F,N B D J,N F G L,P J K M,N E G L,P F K M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k B I B,k B L Q,k E R G,k F L B,k F I E,k A S I,k A A J,k B D T,k B I M,k B G M,k B F L,k E G A,k G E D,k E R F,k E O B,k G B F,k B O M,k B O S,k D F K,k G I J,k F D M])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P L O R,P G L M,N B D J,P M O Q,P J M O,P Q S T,N E J M,N B D F,P L M O,P G L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k E G K,k B B F,k E D I,k A S I,k F S G,k A A J,k B A M,k D A E,k B E Q,k B K R,k G J A,k G O G,k B G J,k E F T,k G B F,k G E A,k B A S,k F J E,k D J G,k D T L,k E E T,k D D Q,k B F L,k F E A,k F O I,k E O B,k B I R,k B G O,k B O M,k G I J,k F D M]), ([P G L O,N E J M,P A B D,N B D J,P M O Q,P J M O,N B D F,P L M O,N D G L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k E Q F,k B G A,k B A M,k B B B,k D A E,k D B E,k E Q E,k B I A,k B K R,k B K T,k B L E,k A G F,k E O T,k B A O,k G I F,k A G A,k A D R,k E G D,k G E A,k A O J,k B A Q,k D S T,k D R I,k D D S,k D D Q,k E E T,k G Q A,k G Q B,k B Q O,k G E D,k A K I,k F D E,k A K Q,k D T E,k D F L,k B S B,k G G D,k G E S,k D D M,k G D F]),
  ([N G L O,P Q S T,P M R S,N L Q S,P G J M,N B D J,N B D F,P J M O,N D G L,N F G L,N E G L],[k A A D,k A A K,k A A L,k A A M,k A A R,k A R A,k B I D,k E T G,k F L L,k D A E,k A Q T,k B E A,k B I R,k B G O,k F I T,k B A B,k G B A,k G I J,k B F L,k D F K,k E O B,k F D M,k B O M]), ([P J M O,N D G L,P L M O,P A B D,P M O Q,N B D J,N B D F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k A S I,k A T B,k B A M,k B B B,k D A E,k B E Q,k B I A,k B K R,k B K S,k B K T,k B L E,k A S G,k B A O,k G I F,k A B A,k A D L,k E B B,k E D T,k E G D,k G E A,k A S Q,k A O J,k B A Q,k A Q O,k A B B,k B F Q,k B G K,k D D S,k D D Q,k D T D,k E O S,k D T Q,k E E T,k A K G,k A M K,k B G F,k B G S,k A G B,k A I A,k G Q E,k G Q A,k G Q D,k A O S,k D T F,k F J G,k F K E,k B F T,k F D E,k D K F,k F G R,k D F L,k G A R,k G A S,k G B E,k D D M,k B J E,k F K J,k B T B,k G D F,k D G I,k D B R,k D Q R,k G E S,k G E T,k B E B,k D A D,k F K I]),
  ([P D G Q,P G L M,N F I K,P G L O,N K M O,N D G L,P M R S,P L M O,P A B D,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A R,k G O F,k B S S,k A T B,k D D K,k B E Q,k B I A,k B K T,k D M B,k E A Q,k D J G,k D F L,k F G O,k G B D,k G B E,k B F Q,k D D M,k B Q M,k B T B,k G E B,k E O S,k G D F,k E J B,k D B R,k G E S,k G E T,k D A D,k B O A,k F K I,k E O Q,k B E L]), ([N G Q S,N D G Q,P M O Q,P A B D,N A G L,P G L M,P L M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A R,k G O F,k B I F,k A R G,k B B E,k E A F,k E A Q,k E D I,k G B D,k G O T,k A S I,k A S D,k A T B,k A A J,k B A M,k B K T,k A D M,k E F K,k F G O,k F K T,k A S G,k A O T,k G B F,k F F F,k B A T,k B F Q,k B G K,k B M E,k B Q O,k B T D,k G E D,k A K D,k D D Q,k E Q B,k E I R,k E J B,k D B R,k B G I,k G A S,k A G E,k B I K,k F D T,k G F E,k G F F,k D A D,k B O A,k F K G,k E O Q,k B E L]),
  ([N J K R,N B D I,N M O R,N M Q S,P M O Q,N D G Q,P F J M,N F J K],[k A A A,k A A D,k A A R,k G O F,k A O G,k B J M,k B K L,k A M G,k B K T,k D A D,k E K S,k A M I,k G F G,k F D T,k A I E,k B T F,k F D K]), ([N D E F,P F J M,P M O Q,N M O R,N D G S,N D G Q,N M Q S,P A B D,N A G L,P D E L,N E G Q,N I L M,N E G L],[k A A A,k A A B,k A A K,k G O F,k F G O,k B F K,k B F L,k B F M,k B F Q,k F G M,k F I I,k F K D,k A G I,k E J B,k F F O,k B J Q,k E I R,k G Q J,k G E K,k G F M,k F D T,k D A I,k E K S,k F K R,k B E G,k F D I,k E J G]),
  ([N D I L,P E J M,N I L M,P D E L],[k A A I,k A A K,k A A L,k A A M,k E R I,k A G I,k D B M,k B F T,k F J F]), ([N F J K,N D I M,P M O Q,N D G Q,N M O R,N B D I,P D J M,N E F J,N B D F],[k B J B,k B G M,k E K Q,k A I J,k B Q I,k F D R]),
  ([P J K R,N M O R,P M O Q,N D G Q,P E J M,N D G L,P D E F,N A G L,N B D I,P D J M,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A Q,k A A R,k B B Q,k G E K,k B I J,k B A M,k B I A,k E O B,k A S T,k F D T,k D B I,k A D R,k E K R,k G Q M,k D R G,k F L D,k F Q G,k A L I,k E O Q,k F D R,k B G K,k B J A,k A I F,k A I I,k E J D,k F D J,k F G R,k G E G,k B E D,k E A B,k E I T,k E J I,k F K A,k B J I]), ([P G L M,P G L O,N A G L,P A B D,P L M O,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A R,k G O F,k B B E,k E A F,k E A Q,k E D I,k E F G,k G O T,k A S I,k A T B,k F S G,k A A J,k B A M,k B E Q,k B I A,k E F K,k B F O,k F G O,k F K T,k D D S,k A S G,k A D E,k E F J,k B A O,k B A T,k D B I,k A B F,k B F Q,k B G K,k E F L,k E I B,k D D Q,k E Q B,k G Q F,k G Q G,k B I Q,k B R Q,k B T T,k G Q I,k A S F,k D K F,k A S E,k F K F,k D F M,k B G F,k G Q K,k G Q L,k E O B,k E I R,k G Q O,k B O K,k D B R,k F L D,k E O Q,k B O A,k G F I,k F D F,k F D K,k B Q R,k F G R,k F D T,k B J G,k E K R]),
  ([P G L O,N A G L,P A B D,P L M O,P M O Q],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O T,k G Q Q,k B A M,k D A E,k D B E,k D B M,k B E Q,k B I A,k B L E,k B A O,k D I S,k A D L,k A D R,k A D E,k A O J,k A T Q,k D R B,k D R I,k E I B,k F I E,k F L B,k G Q F,k B F L,k B G M,k E O B,k E R F,k B O Q]), ([N A G L,P M O Q,P A B D,P L M O],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O T,k G Q R,k B A M,k D A E,k D B M,k B I A,k B L E,k A R G,k B A O,k A D M,k A D T,k E I Q,k A D E,k A O J,k A T Q,k E R A,k E R E,k E I B,k A K A,k A M B,k G Q F,k B G F,k B G S,k A G B,k A I A,k F I E,k F L B,k B F L,k B G M,k E O B,k E R F,k B O Q]),
  ([N D G L,N E F J,P L M O,P M O Q,N B D F,P A B D,P D F J],[k A A B,k A A D,k A A L,k A A M,k A A Q,k A A R,k G O F,k G Q S,k E Q D,k B A M,k B B B,k B K R,k D M B,k B O I,k B A O,k E R F,k A Q O,k B A Q,k B O Q,k B O S,k D D Q,k E F E,k F S Q,k G Q F,k G G E,k D D S,k E I B,k D M A]), ([P D E F,N B D F,P L M O,P M O Q,P A B D,N F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k B G M,k G D Q,k A A J,k B A M,k B T Q,k B B B,k B I A,k E O B,k A F R,k B T M,k A Q R,k B A L,k B O K,k G Q T,k A Q O,k D D J,k A E G,k D E T,k D F A,k D G A,k F S S,k F T I,k G A G,k B O Q,k A J L,k B Q A,k E Q R,k F E J,k F S R,k B S A,k G E K,k D M R,k G A J,k E J R,k E T I])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P J K R,P E F K,N D L R,N G L S,N G L Q],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k A A J,k D A E,k G E M,k F T I,k G A F,k B I A,k A J L,k D A I,k A D L,k D Q T,k A J S,k B F Q,k A F T,k F E G,k F I R,k F K K,k G A D]), ([P M O R,P D F K,P A B D,N G L S,P L M O],[k A A D,k A A K,k A A L,k A A M,k A A R,k A A J,k D A E,k B I A,k D M R,k G A J,k E J R,k E T L]),
  ([N D G M,N G L T,P M Q S,P M O Q,N G L S,N M Q R,P D F K],[k A A L,k A A M,k B M A,k D A E,k G B Q,k E T L,k D D S,k G A I]), ([N B D F,N F J K,P M O Q,P A B D,P L M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k B B E,k G Q S,k G R A,k G D Q,k A A J,k B A M,k B B B,k D A E,k B I A,k B K T,k D M B,k B F L,k B A O,k B A L,k A D L,k A D M,k A O J,k D D J,k D Q T,k F I E,k A J S,k A E T,k A G D,k B F Q,k A E S,k A G B,k A F T,k A E F,k D E T,k D F A,k D F B,k F I A,k F I R,k D G A,k F S R,k G A D,k G R B,k F J J,k A T L,k A O G,k B L J,k A O F,k D A D,k A Q D,k B G R,k G F A,k G R D,k D F S,k B B Q,k F E F,k G F G,k G R E,k E J R,k D M O,k D M S,k D D S]),
  ([P D G M,P J K R,P L M O,P A B D,P M O Q],[k A A D,k A A K,k A A Q,k A A R,k A A J,k B E Q,k B I A,k D J E,k E J R,k F T L,k D M R]), ([N G L S,N A L M,P A B D,N D G M,N F G J,P J K R,P M O R,P B D F,P D E J,P L Q S,P J K T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A R S,k A D K,k A A J,k D A L,k G B G,k B I A,k B L E,k F T I,k E O B,k G A J,k A Q Q,k E T I,k G A G,k B S A,k B Q A,k F M S,k D E A,k B K D,k B K G,k E B R,k G F R,k B L F,k E J S,k E I A,k B I S,k F B S,k F D A,k E I L,k E D Q,k D L I,k G E L,k F O K]),
  ([P B D J,P L S T,P J O Q,N G L Q,P G L S,N E F J,P A B D,N F G J],[k A A D,k A A I,k A A K,k A A R,k E I A,k E I B,k A A J,k B K S,k B L E,k D L B,k D L S,k F M S,k G F Q,k B Q A]), ([P L S T,P L Q R,P A B D,P B D F,N E J M,N I L M,P J O Q,P L M Q,N G L M,N J M O,N G L Q,P G L S,N F G J],[k A A D,k A A K,k A A R,k A D K,k A A J,k B E Q,k B K S,k B L D,k E O B,k D J D,k G R J,k F B S,k B I Q,k B I S,k G O M,k G F Q,k D E G,k D L S,k F R T,k E G R,k B K I]),
  ([N G L Q,N J M O,N F G J,P B D F,P A B D,N E J M,P J K T,P L M Q,N I L M,P J O Q,N G L M,P G L S,P J K R],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k A D K,k D D R,k F T I,k B I A,k B L D,k E O B,k G R K,k D F A,k B O Q,k G G J,k G J S,k B R R,k F B R,k F M R,k B I Q,k D E A,k E I A,k B K D,k D K S]), ([P M O R,P B D F,P A B D,N K M Q,P J K R,P A G L,N F G J,P J K T,N G L M,P D E J,N D G M,P L M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k B B G,k A T B,k G E D,k A D K,k A A J,k B B S,k B I A,k B K R,k B L E,k E O B,k D M F,k D M R,k G J J,k B B E,k E G E,k G R I,k B O Q,k D F A,k E R B,k E S T,k B S A,k G R L,k D M G,k D M I,k B B I,k G E G,k D D O,k B R R,k E B O,k F R B,k B K D,k D E F]),
  ([P D F G,P Q S T,P B D F,P A B D,P G I Q,P M R S,N L Q S,N G L O,P J M O],[k A A D,k A A G,k A A I,k A A K,k A A R,k D E A,k D E G,k B B L,k A D K,k B K R,k B K S,k F L L,k E O B,k A S Q,k B O S,k A S T,k G E I,k G G E,k D M A,k F S B,k E G R,k A M R,k B K I]), ([N D G L,N F G J,P A B D,N G L O,P M O Q,P B D F,P A G L,N M O R,P D E J,N G L M],[k A A B,k A A D,k A A I,k A A L,k A A Q,k A A R,k G O F,k B B Q,k E R B,k E O T,k B A M,k B K R,k B L E,k B R Q,k B A T,k B R F,k A D D,k E G D,k G E A,k D D Q,k A Q O,k D D S,k A Q E,k D M M,k G R O,k B K D,k D K R,k G O K,k E I A]),
  ([N F J K,P M O Q,P A B D,P L M O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A R,k G Q S,k G R F,k A A J,k B A M,k A L S,k B I A,k D M B,k A D K,k B T M,k A L T,k E O B,k A Q O,k A J Q,k B O K,k B O L,k A J O,k G E D,k G R G,k B F T,k D M F,k G R M,k G E K,k G R Q,k D E T,k F S R,k F S S,k E Q O,k B R Q]), ([P B D J,P E J M,P L M O,P M O Q,P F G I,N G L Q,P I K R,P A B D,N F G J],[k A A A,k A A K,k A A L,k A A R,k G O F,k B B E,k E I A,k A S K,k A D O,k A D Q,k A A J,k A F B,k E Q O,k A F A,k D K T,k E J S,k A E Q,k D M O,k D M R,k D G D,k D D S,k F F L,k D M S,k B S B,k G F G]),
  ([N J K R,N B D J,P M O Q,P A B D,P B D F,N F L M,P L M O],[k A A D,k A A L,k A A M,k A A R,k G O F,k B I M,k G O T,k G R R,k B A M,k D B A,k D B M,k B I A,k D B R,k D M B,k B A O,k E S Q,k A S S,k A T Q,k E Q M,k F L B,k D E K,k D E A,k B K D,k E Q G,k F L E,k F O L,k F O M,k B L B,k E T M,k G F K,k E J R,k D M O]), ([P E J M,P A F L,N G L Q,P A B D,P B D F,P L M O,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k D L D,k F S T,k G O T,k G R R,k B A M,k B B B,k D B A,k D B E,k D B M,k B I A,k B A O,k A R M,k A D L,k A S S,k A T Q,k B A Q,k F L K,k D Q T,k F L F,k D D Q,k D E A,k A J S,k B K D,k B F Q,k F L E,k A F T,k B L B,k G R S,k G R T,k F T I,k G E M,k G R G,k D L I,k F O L,k B L I,k E S Q,k F I S,k B I O,k B F T,k E Q O,k G R M,k E B T,k A T K])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D G L,N G L Q,P B D F,P L M O,N J M O,P A B D,P M O Q],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k A A J,k B A M,k B S D,k D A L,k D B M,k B I A,k B A O,k A Q Q,k A T O,k D F A,k E I L,k A L G,k G A G,k D L D,k G S A,k B A F,k F L F,k A K K,k B G A,k B R Q,k A L B,k D M R,k G A J,k G J J,k E J R,k E T J,k B G D,k B G E,k A K O,k G R I,k A K R,k A K S]), ([N B D J,N D F L,P L M Q,P L Q R,P F I L,N E J M,P J O Q,P B D F,P A B D,N D G L,N G L M,N J M O],[k G O O,k B I Q]),
  ([N G L Q,N J M O,P B D F,P A B D,P L M O,P M O Q],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k B B E,k F S T,k G R R,k G S B,k A D K,k A A J,k D B E,k D B M,k B L E,k B L S,k F B Q,k A R M,k A T O,k F L O,k F K B,k F L K,k B G F,k A I A,k D E A,k A G B,k B K D,k F I F,k B F T,k E R B,k E S T,k B R Q,k B S A,k D M R,k E E E,k G S D,k F L F,k E I A,k D K S,k E J S,k G F R,k B L F]), ([N J M O,P B D F,P L M O,P A B D,P M O Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O T,k G R R,k G S E,k A A J,k D B M,k B I A,k B L E,k D M B,k D M G,k A T O,k A D M,k D E T,k F L B,k E R A,k E R G,k D E A,k A K A,k B K D,k B G F,k A G B,k F I F,k B F T,k E R B,k B R Q,k E E E,k G J J,k F L F,k D L A,k E B O,k E I A,k G E G,k B I M]),
  ([P B D F,P M O Q,P A B D,P L M O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A R,k G O T,k G R R,k G S F,k A A J,k B A M,k B I A,k B K R,k B L E,k D M B,k G I F,k G E A,k A Q O,k F L B,k E D G,k F S S,k D E A,k D E T,k B K D,k E R G,k D K R,k E I A,k B I M,k G O K,k G E D,k D M F]), ([P M O Q,P L M O,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k G Q S,k G R R,k G S G,k A A J,k B A M,k D B A,k D B M,k B E Q,k B I A,k D M B,k B A O,k A B A,k A B L,k A D L,k A D R,k A D T,k A S S,k A T Q,k D J I,k A B B,k D Q T,k D R G,k F L B,k A B S,k A J S,k A L I,k A F F,k A I B,k D K J,k B F Q,k B G K,k A F E,k A I A,k F I K,k A G R,k E S A,k A E F,k D E T,k D F A,k D F B,k B F K,k B M Q,k F L A,k F L I,k E R Q,k F S R,k G A D,k F L M,k F L R,k A T L,k A S B,k G A I,k G A J,k E R R,k B L J,k D D S,k B Q R,k G E K,k B O A,k A Q D,k G B Q,k D B R,k G F B,k G F I,k D F S,k F E F]),
  ([N I M R,N I Q S,P K M O,P K R S,N B D F,P A B D,P A D L,P G I Q,N O Q S,P K M Q,N G L Q,N E I K,N F I M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k A Q D,k A M T,k B O D,k B T J,k D B F,k G D R,k B F R,k B A M,k B E Q,k B I A,k B L G,k A M S,k G I T,k A R M,k A F T,k B T E,k D A J,k A B A,k B G T,k B Q K,k B T O,k D G O,k E T E,k F S K,k A E G,k B J S,k F G L,k G F B,k G F K,k B F K,k D F S,k A Q I,k E O D,k F E E,k D F I,k B Q E,k F Q M,k F A J,k B G R]), ([P I M R,P E J M,N I O R,N D L R,P G I M,N G L Q,N G L S],[k A A B,k A A D,k A A K,k A A M,k A A Q,k A A R,k G O F,k F T G,k G A A,k A O M,k B I A,k A J L,k D D B,k A D L,k F K M,k G E O,k D Q T,k F E G,k A J S,k B F Q]),
  ([N O Q S,N I M R,P G I Q,P K M O,P K R S,N B D F,P A B D,P A D L,N G L T,P K M Q,N G L Q,N E I K,N F I M],[k A A L,k G S J,k D D S,k G B K]), ([P E J M,P K R S,N D L O,P G I O,P K M O,N G L S,N B D F,P A B D,P A D L,N G L T,P K M Q,N G L Q,N F I M,N E I M,N D L R,P G I M,P J M O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A J T,k F A T,k F J G,k G D R,k B F S,k A A J,k B B B,k B M M,k D B A,k D B M,k G I Q,k A G J,k G A D,k B B A,k F A Q,k B Q J,k A B G,k G S K,k A Q G,k B O D,k B Q T,k G S L,k D K K,k G A B,k G K D,k B T L,k F A M,k B F K,k F J O,k B T O,k B T R,k G J G,k G A E]),
  ([N I M R,P K M R,N G L T,P A B D,N K Q S,P G I Q,P K M O,P K R S,N B D F,P A D L,P K M Q,N G L Q,N E I K,N F I M,N E I M],[k A A D,k A A I,k A A M,k A A R,k B T K,k G S L,k D B E,k B I A,k G J G,k D M T,k G B R,k E K B,k B M B]), ([N J K R,P G I M,N B D F,N G L S,N G L T,P A B D,P K M O,P A D L,P K M Q,N G L Q,N F I M,N E I M,P B D L,P G I O,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k B G L,k A J T,k A T M,k A O M,k G D R,k B F S,k A A J,k B B B,k D B A,k D B E,k D B M,k G I Q,k B I A,k B K T,k D B R,k D B T,k G A D,k B B A,k D F R,k B Q J,k D G A,k F A Q,k A Q G,k G S M,k A Q D,k B G A,k F A S,k A K Q,k B R G,k B R K,k B S B,k G A E,k G F A,k G S O,k D F S,k F T Q,k G A A,k D F I,k B R S,k D A K,k G E O,k F K O,k F E I,k B F M,k F Q E,k E O B,k B G O,k B O I,k F A I]),
  ([P J K R,N I O R,N J K M,P D F I,N D L R,N G L Q,N G L S],[k A A A,k A A D,k A A K,k A A M,k A A Q,k A A R,k G R B,k G E M,k F T I,k B F L,k A J L,k E O B,k F E I,k B O I,k F Q D]), ([N D L Q,N E F K,N D G O,N B D F,P K M O,P K R S,N I Q S,N O Q S,P D E F,N I O R,P F J M,P I O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A R,k G O F,k G G B,k G D R,k D B B,k D B O,k G I S,k B E Q,k B I A,k B L I,k A O D,k A S R,k A T O,k B B T,k A D L,k A D R,k F A I,k F L O,k D B J,k D Q T,k D R G,k B D O,k A J S,k A L I,k B F Q,k B G K,k F A F,k F A G,k F E I,k B O E,k F Q E,k E O Q,k F E E,k D D B,k A B O,k A E G,k D E T,k D F A,k D F B,k F Q M,k G I T,k G S Q,k B G R,k B Q E,k E Q S]),
  ([N E F J,N D G O,N G L Q,P B D L,P A D L,P I M R,N B D F,P K M O,P K R S,N I Q S,N O Q S,N I O R,P I O Q,N F G M,N D L O],[k A A A,k A A B,k A A K,k A A L,k A A R,k G O F,k G G B,k G E R,k B F K,k D A F,k D B O,k B L K,k B O K,k D D J,k F A D,k A Q D,k F A I,k B D O,k B G O,k D G A,k A M A,k G S S,k A J L,k D F S,k F T J,k G F D,k D D B]), ([P I O Q,N G I M,P A B D,N B D F,P B D L,N G L Q,P A D L,P K M O,N F G M,N G L T,N G L S,P G I O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k A L Q,k A Q J,k G A B,k G D Q,k G D R,k A A J,k B B B,k D B E,k D B M,k B I A,k B K R,k B K T,k B L G,k B G L,k A Q D,k A Q I,k D D S,k G A D,k B A L,k D F R,k A D L,k D F I,k G B K,k D D J,k D Q S,k D G A,k F I B,k G S R,k B F Q,k D B R,k G S T,k E O B,k F G T,k B F M,k B G O,k F A I,k A O G,k B T O,k D A D,k G I T,k G F A,k D A K,k D F S,k F K L,k F E G])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P Q S T,P O Q S,P A B D,N G L T],[k A A D,k A A I,k A A M,k A A R,k G B R,k D B E,k B I A,k B M B,k D M T,k E K B]), ([P E F J,N Q S T,N G L S,N J K M,N J M R,N E L O,N G I M],[k A A L,k A A M,k A A Q,k B B B,k D B M,k B B A,k A T O,k F J O,k F J Q,k B T O,k B T R,k D A B,k G A E,k G J G]),
  ([P G I O,P B D L,P A B D,N G L S,N G L T,N B D F,N G L Q,P A D L,P K M O,N F G M,P K M Q,N F I M,N E I M,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k B G L,k G D Q,k G D R,k B F S,k A A J,k B B B,k D B A,k D B E,k B K R,k A G R,k G A D,k B A L,k D F R,k B M Q,k A T L,k D D J,k F B D,k B L J,k D G A,k A Q D,k G S R,k G S Q,k B L G,k G T A,k B M G,k B T L,k G E O,k A G K,k D D B,k A G O,k G F D,k G F L,k D F S,k G T B,k G T D,k B F K,k F A M,k F E D,k B M T,k B O F,k B S R,k G E Q,k A Q K,k D B L,k A Q F,k G I B,k G G K,k F G I,k D G B]), ([N G I O,P K M O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k G D R,k B S D,k D B M,k A L F,k E S M,k E S Q,k E S O,k B G B,k B I L,k A K L,k A D Q,k A G M]),
  ([N G L Q,N B D F,P B D L,P A B D,P A D L,P K M O,N F G M,P K M Q,N F I M,N E I M,P J M O,P E F G,P D E F,P D K M,P F K M],[k G T F,k F M T,k D S K,k D S L,k G T E]), ([N B D F,N K M R,N Q S T,P J M O,P F I L,P D E F,P K M O,P K M Q,N E I M,N D L Q,P I M Q,P A B D,P G M O,N D F J],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k B A R,k G T F,k A E B,k G D R,k A A J,k D D S,k D A E,k D B E,k D B M,k B I A,k B Q R,k A E A,k B F G,k B I L,k B K A,k B R G,k D B L,k A J K,k A D R,k A D T,k E J T,k E L R,k F A O,k A F D,k F B A,k F B B,k B Q E,k A L I,k B M Q,k F B G,k B G K,k F E D,k A E D,k F B E,k B S R,k B I T,k D F K,k G T G,k A I T,k E O Q,k E T F,k B O D,k F I L,k G I B,k D T R,k D T T,k G G Q,k A T L,k G D K,k B O F,k D F M,k F F Q]),
  ([P G L O,P B D F,P O Q S,P A B D,P D J K,P E I L],[k A A B,k A A I,k A A L,k A A M,k D B E,k D B M,k D M D,k E D J,k E I O,k E O J,k E S G,k D E F,k F R F]), ([N K M R,N D L Q,P A B D,P I M O,P J M O,P F J K,P D E F,P K M O,P K M Q,N Q S T,P I M Q,P G M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G T F,k G D R,k A A J,k D D S,k D B E,k D B M,k B I A,k B M I,k B R G,k D B L,k A J K,k F L O,k A D L,k F J F,k F B F,k D Q T,k A J S,k B F Q,k F A R,k G T I,k G T J,k E T F,k F L K,k D F A,k E I L,k D E A,k G A D,k D L E,k B K D,k A T L,k E S G,k F M E,k B L J,k D E L,k B L G,k F R K,k G I B]),
  ([N G L O,P B D F,P A B D,P K M R,P G I O,P O Q S,P F J K],[k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k D A M,k D B A,k D B M,k B I A,k F L K,k A D L,k D E A,k D Q T,k B K D,k A J S,k E D B,k B F Q,k B R A,k G E Q,k E S S,k B L A,k E I L,k F M D,k D L E]), ([P B D F,P K M R,P A B D,N J K M,P O Q S,P G I O,P F J K],[k A A D,k A A I,k A A L,k A A M,k G T L,k A Q B,k D B E,k D B M,k D M D,k E D J,k A D E,k E I O,k A L M,k E I B,k B K D,k B I L,k D E F,k E S G,k F R F]),
  ([P G L O,P D J O,P O Q S,N J K M,P A B D,P D F I,P K M R,N I L Q,N F I K,P D I L,P F I L,P D E F],[k A A D,k A A I,k A A L,k A A M,k A A R,k D B E,k D B M,k D D R,k B I A,k A R M,k D M D,k E A G,k E I R,k E O Q,k B M T,k G E J,k G E Q,k G D L,k D T R,k D F M,k F I L,k F F T,k F G D,k B J F,k B S A,k E L L]), ([N D L Q,P D E F,P K M O,P J M O,P A B D,P F J K,P I M O,N Q S T,P G M O,N M Q R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G T F,k B M O,k G D R,k D D S,k B M L,k D B A,k D B E,k D B M,k B E Q,k B I A,k D B I,k A J K,k F L O,k A D L,k F B F,k D Q T,k A J S,k B F Q,k F A R,k B Q S,k G T K,k G T M,k A D R,k A D T,k A E B,k D R G,k F B A,k F B B,k B I L,k A L I,k B M Q,k A J G,k E T R,k B G K,k F E D,k D T O,k F B D,k F B E,k B S R,k G T O,k D F K,k E T F,k A B O,k A E G,k A I T,k D F A,k D F B,k G T E]),
  ([N G L O,N E G L,P K M O,N D G L],[k A A K,k A A L,k A A M,k F J B,k B S D,k B G B,k E T A]), ([P K M R,P G L O,N J K M,P A B D,P O Q S,P D E F,N D G L,P L Q S,P G I O,P F J K],[k A A A,k A A B,k A A I,k A A L,k A A M,k G T M,k A S I,k E Q D,k B M L,k D B E,k D B M,k A S G,k A E B,k E D J,k F L O,k B I L,k F K T,k A J G,k E T R,k B G K,k D T O,k E Q B,k G T O]),
  ([N E F J,N Q S T,P K M O,N M Q R,N I L M,P I M O,P J M O,P A B D,P G M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G T F,k G D Q,k G D R,k B F K,k D D S,k D B E,k D B M,k B I A,k B A J,k B O I,k A D L,k D D I,k F L O,k G T Q,k D Q T,k A J J,k D F S,k A J S,k D G F,k A E G,k B F Q,k A E J,k E O Q,k F A F,k A K G,k B G F,k A G B,k G T R,k E D J,k G T S,k F K T,k B K A,k B M I,k B R G,k D B L,k E L R,k F I L,k F J F,k F G E,k G T J,k D F M,k B G K,k G D K,k D T R,k F A G,k G G Q,k B O D]), ([N G S T,P G L O,N I L Q,P K M R,N F J M],[k A A D,k A A I,k A A L,k A A M,k A A R,k D B E,k D D R,k B K R,k A R M,k G D K,k G D L,k G J E,k G E I,k D A B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P G L O,N F J M,N Q S T,P K M R,P J K Q,P A B D,N I L Q,N F K M,N J K M,P B F J,P D J L,P D I L],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A Q,k A A R,k I A A,k G D S,k D D S,k D A E,k F S M,k B I A,k B K R,k D M D,k D F M,k A D E,k E I R,k E I S,k E I D,k B I L,k B E I,k F G B,k E L O,k G J G,k F F T,k D A B,k G E O]), ([N Q S T,P I M O,P A B D,P K M O,P J M O,P G M O,N M Q R,N I L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G T F,k G T T,k A S I,k G D Q,k G D R,k D D S,k B B B,k D A E,k D B E,k D B M,k B E Q,k B I A,k E O B,k B A J,k D B I,k B B A,k E G B,k A D L,k A D K,k B F I,k B F J,k B F L,k D D I,k D Q T,k F J E,k F J K,k A J S,k B F Q,k A G J,k D T B,k A G I,k A G L,k D T G,k F J L,k F J M,k F J O,k F J Q,k F J R,k B J L,k B T O,k B T R,k B G Q,k I A B,k E T D,k A B O,k A E G,k D E T,k D F A,k D F B,k D J J,k G T E,k F A R]),
  ([P O Q S,N G L O,P A B D,P G I O,P Q S T],[k A A D,k A A M,k A A R,k E F B,k G K D,k G T B,k A I M,k B I A,k B R A,k A I L,k D F B,k A G F,k E S S]), ([N D G L,P D E L,N G L O,P K M O],[k A G B,k G T R]),
  ([N M R S,N G L O,P A B D,P K M O,P K M Q,P J M O,P I M O,P Q S T,N G L M,P G M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k G T F,k G D Q,k G D R,k A A J,k B B B,k D B M,k B E Q,k B I A,k B K R,k D A K,k D D B,k B A L,k A D L,k A D M,k G E E,k G E O,k D D J,k D Q T,k A Q J,k A J S,k A Q I,k B F Q,k D F I,k F A E,k F A F,k A K A,k B G F,k I A F,k A B O,k A E G,k D E T,k D F A,k D F B,k E I G,k E I L,k D G A,k A Q D,k G A D,k D I B,k D L G,k G E I,k F M G,k A J L,k D L I,k F E G,k F O L,k F K L,k B J J,k B K D,k B F M,k E M G,k E O B,k B O I,k F L K,k D E A,k B G K,k G T E,k F A G]), ([N G L O,P L M O,P A B D],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k A R G,k G S I,k A T B,k A A J,k D A E,k D A M,k D B A,k D B M,k B I A,k B B S,k D A R,k D B G,k D D A,k D D K,k A D L,k B B R,k F S L,k G T F,k D Q T,k I A D,k D B I,k A J S,k I A E,k I A G,k B F Q,k G I T,k B A A,k B K A,k B M I,k B T O,k A T S,k D B R,k E L K,k E L T,k E T F,k F L K,k A E F,k D E T,k D F A,k D F B,k E I L,k D F R,k G A D,k A G O,k F A Q,k F B F,k A T L,k F J O,k B Q K,k B K M,k B L J,k B F K,k F S K,k A Q D,k G B K,k F A O,k B L B,k G F B,k G F K,k D F S,k D L J,k A Q I,k F O L,k D F I,k B K D,k G S S,k D E A]),
  ([P D F G,P D J K,P A B D,P B D F,P Q S T,P G L Q,N I L Q,P K R S,N E F I,P K M O,P I K M],[k A A I,k A A L,k A A M,k D E D,k D E G,k D B E,k D B M,k F M A,k B O A,k G F B,k D M I,k F S E,k E I O,k A O L,k E S G]), ([N K M R,N I L Q,P Q S T,P G L Q,P K M O,P A B D,P B D F,N E F I,N E I K],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k B A R,k B Q K,k G D R,k B F R,k D B E,k D B M,k B E Q,k D D D,k B A A,k B K A,k B M I,k B R G,k A B A,k I A I,k D B R,k E M B,k F J F,k D G Q,k I A J,k A F G,k B K D,k E O F,k E B J,k E D O,k B J S,k G F B]),
  ([N I L Q,P B D F,P A B D,P G L O,P Q S T,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k A A T,k A S I,k B D D,k G D R,k A D J,k A D K,k A A J,k D B E,k D B M,k B E Q,k B I A,k B K R,k B L E,k A S G,k E O B,k A R M,k E F M,k A B A,k D I S,k A D L,k B O I,k D G Q,k D Q T,k F L O,k A J S,k E K M,k B F Q,k E O S,k I A K,k G I T,k D D B,k G E E,k G E I,k D M F,k E D L,k G D L,k A D E,k E I O,k A L K,k E I B,k B J J,k B I L,k D G J,k E S G,k F R G]), ([P L O R,N D F L,N J K M,P A B F,P Q S T,P A B D,P F I L,P G L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k A I G,k A A J,k D B M,k B L E,k D M F,k E D L,k A D E,k A L K,k F K T,k E I B,k B K D,k B G K,k B I L,k D E F,k E S G,k F R G]),
  ([P B D F,P G L O,P A B D,P K M O,P Q S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k A A T,k I A L,k A S I,k G D Q,k G D R,k A D K,k D B E,k D B M,k B E Q,k B I A,k B K R,k B L E,k A T F,k A S G,k B A J,k E O B,k D I S,k A D L,k E E T,k B O I,k D Q T,k F L O,k A J S,k A M R,k B F Q,k A M Q,k A O A,k E O S,k D E K,k D E O,k I A M,k B K Q,k B M E,k B Q O,k G E D,k G E E,k D F Q,k F D B,k F D E,k D B R,k D D B,k D E Q,k D F K,k G I R,k B Q K,k F A A,k B I I,k G E T,k F Q L,k F R Q,k D E E,k E O F]), ([N K M R,P I L Q,N F I M,P A B D,P Q S T,P G L O,P K M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k G T F,k I A O,k A S I,k A T F,k A T G,k G D R,k A A J,k D B M,k B E Q,k B I A,k B G L,k A S G,k A Q J,k B A A,k B M I,k B T O,k D B L,k D I S,k A D L,k A Q I,k D B R,k E T R,k F L O,k E Q B,k D R B,k D F I,k D F Q,k F D J,k B S T,k F G M,k A E K,k D F K,k D F L,k F A K,k B F K,k D G G,k G A T,k B I I,k D S R,k G E T,k B O D,k B O E,k G D F,k F G J,k G G T]),
  ([P I L Q,P G L O,P A B D,N F I M,P Q S T,P K M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k G T F,k I A O,k I A Q,k A T F,k G D R,k A A J,k D A E,k D B M,k B I A,k B K R,k B G L,k E F B,k A D L,k G I T,k D Q T,k D D B,k A J S,k G E E,k B F Q,k G B F,k D F K,k F D E,k F D J,k F J E,k F L O,k B F L,k B O I,k E O B]), ([N F I L,N D G S,N B D I,P F M R,N E I O,N A G I,P K M O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k F L Q,k G D R,k A A J,k D A E,k D B M,k F L O,k B J L,k B O I,k E I D,k E O B,k B E I,k B F M,k E L O,k F K L,k F G A]),
  ([N F J K,N D G S,N B D I,P F M R,N E I O,N A G I,N J K M],[k A A D,k A A K,k A A L,k A A M,k A A R,k A O D,k B J L,k B O I,k A A J,k D A E,k A O B,k E I D,k E O B,k B E I,k B F M,k E L O,k F K L,k F G A]), ([N M R S,P K M O,N B D F,P A B D,P G L O,N I L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k G D R,k A A J,k B S D,k D B E,k D B M,k D D R,k B E Q,k B I A,k B K R,k B L E,k D A K,k D D B,k A R M,k D I S,k A D L,k A D R,k G E E,k G E I,k G E O,k D Q T,k D R B,k D R G,k D M F,k G B F,k G D L,k A J S,k A L I,k A D E,k D F K,k D F M,k B F Q,k B G K,k E I B,k F D G,k F D L,k B I L,k E T R,k E I R,k I A S,k I A T,k E J D,k E Q D,k F G M,k B E O,k B F K,k F Q E,k E O Q,k F G A,k F I L,k F I M,k E L M,k B J F,k B E E,k E G T])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P L M O,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k G S I,k I A I,k A S I,k A T B,k D B E,k D B M,k B E Q,k B I A,k B B S,k D A R,k D B G,k D D A,k D D K,k A S G,k A R M,k D I S,k A D L,k B B R,k G D R,k A R L,k D R B,k I A D,k D F I,k E F M,k I A O,k A D R,k D R G,k A L I,k B G K,k E Q B,k F A G,k I A R,k I B A,k G I T,k B A A,k B R G,k B T O,k D B R,k F G M,k F L O,k B F K,k E O Q,k B O A,k F I L,k G F B,k G F K,k G D G,k F D L,k D F L]), ([P D F I,P Q S T,N I L Q,P G L O,P A B D,N E F I,P F I L],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I B B,k A A J,k D B E,k D B M,k B E Q,k B I A,k D A S,k A R M,k G D O,k D I S,k E R M,k E Q B,k D F F,k D F G,k B O A,k G A O,k G D A,k G E D,k G F B,k D B R]),
  ([P J K R,N D F I,P A B D,P D E F,P F J O,P M S T,P F I L,P G L O,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k G E G,k G E D,k A A J,k D B E,k D B M,k D D R,k B I A,k B L E,k A T A,k D M F,k E A T,k E D L,k G A O,k A R M,k G D O,k B K K,k A D E,k F G O,k A L K,k F K T,k D F F,k G D L,k A M J,k E I B,k B F Q,k B M Q,k B G K,k E R L,k D S O,k D E J,k F J F,k F R E,k F R G,k F R I,k B F T,k B I S,k E S F,k F B L,k B S A]), ([P L O R,N J K R,P A B D,P D E F,P M S T,N D F I,P F I L,P G L O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k A A J,k D B M,k B L E,k E O B,k D M F,k E D L,k B O K,k A D E,k A L K,k F K T,k F L S,k E I B,k B K D,k B G K,k B I M,k D E F,k D E J,k F R G,k E S G]),
  ([P Q S T,N I L Q,P F J K,P G L O,P D E F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k A A J,k D A E,k D B E,k D B M,k B I A,k D D D,k A O E,k A R M,k F L O,k G D O,k A D L,k A R L,k A T E,k D S Q,k D Q T,k D F I,k D D E,k D D F,k I B D,k A J S,k B D A,k B F Q,k I B E,k I B F,k B Q O,k E R J,k E R L,k E A D,k E A E,k A J A,k F M L,k F O R,k F L M,k B G K,k E O F,k D E B]), ([P O Q S,P G L O,P A B D,P F I L,P F J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k D B E,k D B M,k B I A,k E A R,k E D J,k G A M,k G D O,k F G O,k A L K,k F K T,k D F F,k A M L,k B F Q,k B K D,k E R M,k A M J,k E R L,k B G K,k F J F,k D E F,k D E J,k B F T,k F R D,k F R F,k B S A,k E S F]),
  ([P D F G,P B D F,P A B D,P I L Q,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A D S,k D E B,k D E E,k D E F,k E G Q,k I B B,k A A J,k D A E,k D B M,k D K E,k A T A,k D D D,k A O E,k F L M,k F L O,k F L S,k G D O,k A J S,k B L F,k F R E,k D F D,k D M J,k D E J,k F O F,k B F Q,k A D F,k E J M,k D D E,k E R L,k E I B,k F R J,k B Q O,k F J F,k B I S,k F R G,k B F T,k F B M,k E S F,k B S A]), ([P B D F,P G L O,P A B D,P I L Q,P F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k I B J,k A A J,k D B M,k B I A,k B L E,k B K D,k G D O,k A D L,k A L M,k F O O,k D Q T,k E D L,k D E M,k A J S,k B Q O,k B F Q,k E R J]),
  ([P G L O,P D E F,P F J K,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A M,k A A R,k I B B,k D A E,k D B E,k D B M,k B E Q,k B I A,k A O E,k F L O,k G D O,k A B A,k I B I,k D G Q,k D D S,k E K O,k I B G,k I B K,k A D R,k A F D,k A L I,k B G K,k D T M,k E R M,k F E M,k D D E,k A E I,k D G E]), ([N A F M,N J O R,P A B D,N G M Q,P J O Q],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A R,k I B B,k D B M,k B I A,k B L E,k G D O,k E J K,k E J L,k F D A,k E I B,k B I S]),
  ([P D E F,P F J K,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k I B L,k A A J,k B S D,k D B M,k B I A,k B K S,k B L E,k A T A,k D D D,k A R F,k F L K,k F S J,k G D O,k A D M,k B L F,k F L M,k D E S,k D S I,k E S R,k E T A,k B M Q,k A K B,k B G D,k D K Q,k E B K,k E B L,k B G G,k D D E,k D D G,k A G B,k E D Q,k E D A,k F J A,k G G A,k B F T,k E S T,k A L D,k B S A,k A K O,k I B M,k D L K,k D L L,k F M K,k F O O,k E I A,k G E G,k B I S,k E D M,k F B S]), ([P F J K,P A B D],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k I B O,k A A J,k D B M,k B I A,k D D D,k B F K,k F S J,k A D L,k F G M,k F J S,k E L B,k D R D]),
  ([N D E F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k I B B,k B F K,k B F L,k A A J,k D A E,k D B E,k D B M,k B E Q,k B I A,k B K T,k F J E,k F S J,k G D O,k A D L,k D E S,k D Q T,k A J S,k B F Q,k A G J,k D T A,k E R L,k A G B,k D D E,k A B Q,k D F F,k D F G,k F I T,k D J Q,k A R M,k G A M,k G A O,k F E K,k F E L,k D D S,k F K Q,k G D A,k D A D,k G F A]), ([P F I L,P L S T,P A B D,P G L O,N I L Q,P M S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k I B Q,k I B R,k A A J,k D B M,k A I M,k B I A,k B K S,k A M G,k E O B,k G D O,k A I L,k A M I,k B O K,k G E D,k E D L,k G A O,k A L K,k D F F,k B K D,k E R M,k A I D,k B G K,k I B E,k D E G,k B K O,k F R T,k G F Q]),
  ([P Q S T,N I L Q,P G L O,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k I B Q,k I B R,k A S I,k B D D,k A A J,k D B E,k D B M,k B I A,k B L E,k D D D,k E O B,k A R M,k G D T,k G D O,k A J Q,k B J B,k B O K,k B O L,k B O O,k A T D,k A J O,k G E D,k G E G,k G G G,k G G M,k D M F,k G A O,k G B F,k G D L,k B B O,k B D A,k A D E,k D F F,k D F K,k D F M,k E E R,k I B S,k F G F,k B K J,k B O B,k E G R,k E G S,k B G M,k B E D,k E R O,k G I I,k B Q A,k E T K,k E T T,k F D Q,k D M J,k B S A,k E J O,k E L Q]), ([P F J O,P B E J,N D I O,P A B D,P D F J,N D M Q],[k A A A,k A A I,k A A L,k A A M,k I B B,k F E O,k E T Q,k D B M,k B S A,k G D O,k E L L,k D F O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F I L,N D G S,P O Q S,P A B D,N D M Q,N D G M,N A G I],[k A A D,k A A I,k A A L,k A A M,k A A R,k I B B,k I B Q,k I B R,k B F D,k A M O,k B F E,k B K J,k B O B,k D D R,k A T A,k B T A,k E O B,k A S O,k B T L,k E G R,k A S Q,k A J Q,k B J B,k B O O,k F F T,k B G M,k B O Q,k A J O,k E G S,k E R O,k F F R,k B E D,k I D A,k B O T,k B Q B,k G I G,k B A G,k E E R,k F F S,k G I M,k B Q D]), ([N I L Q,P G L O,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A R,k I B B,k I B Q,k I B R,k I B T,k D B E,k D B M,k D D R,k B I A,k B K S,k B L E,k A M G,k E O B,k D D S,k A R M,k G D O,k A M I,k B E R,k B O K,k D M D,k E D J,k G A M,k A T D,k G E G,k A D E,k A L M,k D F F,k G E L,k G D L,k B K D,k B M Q,k D F M,k D K B,k F G G,k I D B,k A M L,k E R M,k F Q O,k I B I,k B G K,k D D G,k B O T,k D E G,k G F T,k F S A]),
  ([P F I L,P I Q S,P I L Q,P D F G,P A B D,N F G M,N F G Q,N D G M],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k A M R,k I B B,k A T G,k D B M,k D T K,k B A K,k G D O,k A L I,k E R M,k B G K,k D E F,k D E G,k F Q Q,k F S B,k D D I]), ([N F J O,N D G M,P A B D,P I L Q,N D G Q,N A G I,P D F G,N F G M,N F G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I B B,k I B Q,k I B R,k B F D,k B F E,k G D Q,k A A J,k B B B,k D B M,k D D R,k B I A,k A T A,k E O B,k A S O,k E E S,k B A L,k G D O,k A S Q,k B Q A,k B Q B,k B O O,k D D J,k B O Q,k G G F,k I D E,k B K J,k E G R,k B G M,k E A A,k E R O,k F D M,k F D O,k B A D,k G I K,k G I L,k B Q D,k E E T,k E E O,k F B T,k D D S,k D B S,k B A G,k G D M,k F F S,k D F M]),
  ([N F I L,N D G Q,P A B D,N D G M,P I L Q,P F J O,N A G I],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k I B Q,k I B R,k B F D,k A T F,k B F E,k B K J,k B O B,k B T D,k A A J,k D D R,k B I A,k B T A,k D D D,k E O B,k A S O,k A Q E,k E G R,k A J Q,k B J B,k A O I,k A Q I,k B G M,k A J O,k E G S,k E R O,k E T K,k E T Q,k E T T,k F D Q,k B E D,k A S A,k D M J,k F D S,k B S A,k E J O,k D B S,k E L Q,k G D M,k F G F,k D F M]), ([P G L O,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k I B B,k I B Q,k I B R,k I D D,k A A J,k D B M,k B I A,k B K S,k B L E,k A M G,k E O B,k G D O,k A M I,k A J Q,k B E R,k B O K,k F G K,k A J O,k G E D,k B F Q,k B F T,k D M F,k E D L,k G A O,k G B F,k A D E,k A L M,k D F F,k D F K,k E I B,k B K D,k B M Q,k E R L,k D J S,k D K A,k I D F,k I D G,k A J M,k E R M,k F O A,k F O F,k I D E,k B Q G,k B G K,k D D E,k G G F,k D E F,k D E J,k D M K,k B I S,k F R G,k F R J,k E J M,k E S F,k F B M,k B S A]),
  ([P G M Q,N B D J,P F J O,P M Q R,P A B D,P B D F],[k A A G,k A A K,k A A L,k A A M,k I B B,k I D I,k A A T,k D M K,k E B A,k E D Q,k A A J,k D B M,k D D R,k A R F,k E J M,k G D M,k A M F,k B J K,k F J D,k A M E,k D G J,k B F T,k F R E,k F R J,k E S J,k B I S,k B S A,k F B M]), ([P L M Q,P B D F,P A B D,P F I L],[k A A A,k A A D,k A A I,k A A L,k A A M,k A A R,k I B B,k D B M,k B L E,k G D O,k E B K,k F O F,k B K D,k D E E]),
  ([P G M Q,P B D F,P A B D,P F I L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A T,k I B B,k I B Q,k I D I,k D E I,k I D K,k A A J,k D B M,k D D R,k B K S,k A T A,k A M G,k A R F,k D D E,k G D O,k B K K,k B L F,k A M I,k D M K,k E D Q,k G D M,k A D F,k E J Q,k B J K,k B K G,k E I B,k A D A,k D G J,k D E G,k I D J,k F Q O,k B F B,k D D G,k G G A,k F S A]), ([P D F G,P I M S,P F I L,P B D F,P A B D],[k A A A,k A A E,k A A I,k A A L,k A A M,k D E F,k D E G,k D E I,k I B B,k D B M,k A T A,k G D O,k B K K,k F Q O,k F S A,k D D G]),
  ([P I M S,P F I L,P B D F,P A B D],[k A A A,k A A D,k A A E,k A A I,k A A L,k A A M,k A A R,k I B B,k I D M,k D B M,k B L E,k A T A,k B K D,k G D O,k B L F,k E B L,k E D A,k D D G]), ([P F I L,N D G M,P A B D],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k I B Q,k I B R,k I D I,k A A J,k D B M,k A I M,k B K S,k B L E,k A L S,k A M G,k E O B,k F S J,k G D O,k A I L,k A L T,k A M I,k A J Q,k A I R,k E R M,k A J O,k A I D,k B G K,k B F T,k I D L,k I D O,k E S T,k G G A,k B S A,k B K O,k F D A,k F O D,k B I S,k D E B,k E I A,k B K D,k D K Q]),
  ([P A G I,N F G M,P J O Q,N E F J,P G I M,P I L M],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A R,k A D F,k A A J,k B K S,k B L E,k D L O,k D L Q,k D D E,k D D G,k D M K,k D L T,k F O D,k G G A,k B Q A]), ([N G M Q,N D G M,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k B I E,k B M A,k I B B,k I B Q,k I B R,k I D I,k I D Q,k A A J,k D B E,k D B M,k D D R,k A Q L,k B K R,k B L E,k A T A,k E O B,k B K J,k B O B,k B T A,k F S J,k F T A,k E G F,k B L F,k A J Q,k B O J,k A G R,k E R K,k A I R,k B O O,k B O R,k A J O,k A Q S,k A L O,k B F T,k E S T,k B S A,k F O D,k I D R,k B Q A,k E G R,k B G M,k E R O,k F B T,k G I I,k B Q D,k E E R,k G D J,k G I M,k D F M,k F F R]),
  ([N D G M,P A B D],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k I B Q,k I B R,k I D I,k I D Q,k I D S,k A A J,k D A L,k D B M,k D D R,k B I A,k B K S,k B L E,k A T A,k E O B,k B K J,k B O B,k B T A,k A Q Q,k F S J,k A S O,k A L L,k B L F,k A J Q,k B E R,k A F O,k A G Q,k A G R,k E R K,k A I R,k A R I,k B O O,k B M S,k A J O,k E R L,k A L O,k B F T,k E S T,k B S A,k I D R,k E G R,k B G M,k E R O,k E T B,k B Q A,k G B B,k G I I,k D F K,k D K A,k E E R,k I D F,k A T D,k B Q Q,k B T G,k B T I,k G D L,k B D A,k D F M,k D D S,k F G G,k I D B]), ([P A B D],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I B B,k I B Q,k I B R,k I D I,k I D T,k A A J,k D A L,k D B M,k B I A,k B L E,k A L S,k E O B,k A Q Q,k F S J,k G D O,k D F E,k D F F,k E J K,k A L T,k A J Q,k B O K,k D E S,k G A L,k A J O,k F T M,k B Q A,k B F T,k D L L,k E T B,k E S T,k B G M,k B S A,k F O D,k D E B,k B K D,k B K F,k D K Q,k F O O,k E I A,k G E G,k B I S,k E D M,k F B S])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P G L Q,P Q S T,N I L Q,N G M T,N E J K,N G M S],[k A A A,k A A D,k A A G,k A A R,k G O F,k G D A,k G A Q,k B K T,k G E G,k G F A,k A K Q,k B S B]), ([N G L Q,N F G L,P F I O,P J K Q],[k A A A,k A A D,k A A K,k A A M,k A A R,k I E A,k F M O,k F M Q,k B D G,k G E M,k E O B,k B O K]),
  ([P F G I,N F M S,N E J K,N L M T,P G I Q,N F M Q,N F M O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k F R L,k B S D,k D B A,k D B E,k B D K,k F M J,k E S M,k B L B,k F O Q,k G E M,k B R L,k B R M,k G F K,k G I A,k G J K]), ([N G L Q,N F G L,P M Q R,N I M S,P G L M,N I O R,P J K Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k F M Q,k I E D,k G D S,k B S D,k A I M,k B E Q,k B D G,k B D K,k B T L,k A R M,k A I L,k E O B,k E T A,k B D S,k B O K,k E J J,k G F S,k D I F,k B S F,k E M T,k F F I]),
  ([P J K R,N L Q R,P M Q R,N G M S,P G L M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k G E D,k A A J,k B S D,k F T I,k B E Q,k B I A,k B D K,k G A O,k E T A,k E J J,k E M S,k D I F]), ([P B D F,P I L M],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k A S T,k A T B,k A D K,k A A J,k B B B,k B S D,k D B E,k D B M,k A I M,k B E Q,k B D I,k B D J,k B D K,k D D D,k E O B,k B B A,k F S J,k A I L,k E S M,k E T O,k E T S,k B D S,k A E O,k D O L,k D O M,k D O O,k E L D,k E L E,k D Q G,k D D E,k D D G,k D R L,k D S B,k F B I,k D Q I,k D R M,k D O T,k E S K,k E T J,k B R K,k D O J,k D J F,k G A K,k A T L,k B L J,k I E E,k B K D,k B M Q,k D O F,k I E F,k G A Q,k I E G,k B E T,k B O K,k A B R,k F L K,k F L M,k G A M,k G A O,k D J T,k D D S,k B Q O,k I E B,k F E K]),
  ([P I L M],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k I E I,k A S T,k A T B,k A A J,k B B B,k B S D,k D B M,k A I M,k B E Q,k B L E,k A A S,k B D G,k B D J,k B D K,k B D M,k B D O,k D D D,k B B A,k F S J,k A I L,k E O B,k E S M,k E T O,k E T S,k D T J,k B D S,k B E B,k B M Q,k A E O,k D O L,k D O M,k E L E,k D Q K,k D Q G,k D D E,k D D G,k D S B,k F B I,k F B J,k D O T,k E T J,k B R K,k B O K,k D J F,k G A K,k I E G,k I E F,k G A Q]), ([P M Q R,P J K R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k A A J,k B B R,k B S D,k D B E,k D B M,k D D R,k G E M,k A I M,k B E Q,k B D K,k G E B,k G I O,k G D O,k A I L,k E S M,k E T O,k B B I,k A L G,k B B D,k D S E,k E F J,k B D S,k G J S,k E R D,k D O R,k D J D,k G F M,k G A D,k G A J,k B S F,k E T J,k F F I,k E J F,k E M R,k D I D]),
  ([N I M O,P O R T,P L Q R,P D G L,P J K R],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k I E A,k I E J,k I E K,k G E K,k A A J,k B S D,k D B M,k A I M,k B E Q,k B D K,k G E L,k G D O,k A I L,k E T S,k D S E,k G J R,k B D S,k D J D,k E M Q,k G A J,k D I D,k E T J,k E J F]), ([N K M O,P I M O,N G L Q],[k A A K,k A A L,k A A M,k A A R,k I E A,k B S D,k D D K,k B D K,k A L G,k F S R,k E Q Q]),
  ([P L S T,P F G L,P L Q R,P I O Q,P D G L,P A E F,N I O R,P J M R],[k A A D,k A A G,k A A K,k A A L,k A A R,k G O F,k I E A,k A I M,k A I O,k B E Q,k B K R,k B L I,k B D I,k B D L,k A I L,k A B O,k D J D,k B D S,k D J M,k G A B,k D O R,k F E G,k D D S,k G F O,k A K J,k B S G,k B R D,k F E S,k F F J,k E M J,k E M R,k D I D,k E I J,k B M Q,k F O L,k F R O,k D R K,k D G M,k E I F]), ([N I O R,N G L Q,P J K R,P L Q R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k G E D,k A A J,k B S D,k D B E,k D B M,k D D R,k G E M,k F T B,k B E Q,k B D G,k B D I,k B D J,k B D K,k A R M,k B B M,k E O B,k E T A,k A B O,k D J L,k D J M,k F A S,k F E G,k B R B,k I E L,k I E M,k F S L,k A T R,k B E S,k B O I,k A B R,k F L K,k I E O,k B B O,k D D S,k E D B,k G A B,k B M Q,k D J R]),
  ([N G L Q,P L Q R,P J K R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k I E K,k I E Q,k A A J,k B S D,k D B E,k D B M,k A I M,k B E Q,k A A S,k B D G,k B D K,k G E L,k A R M,k A I L,k E O B,k E S M,k E T A,k B D S,k B E B,k D R O,k E D E,k G A D,k A B O,k B E J,k B M Q,k A B M,k D Q M,k A B D,k F L K,k D I D,k B O I,k E M Q,k F S L,k E T S,k I E M]), ([P L Q R,N G L M,P J K R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E R,k A A J,k B S D,k D B M,k D D R,k G E M,k A I M,k B D G,k B D K,k A R R,k D S A,k E A J,k E D M,k G D L,k A I L,k E O B,k A R Q,k B E K,k E R D,k B M R,k B D S,k D G R,k A L G,k D S O,k E M L,k G D R,k B O I,k E Q D,k F L O,k F R A,k B D O,k B S F,k E K L,k F F I,k E S E,k F Q S]),
  ([P G L O,N G L M,P B G Q,P Q S T,P L O R],[k A A K,k A A J,k D R T,k G B F,k B E K,k D G S]), ([N A B F,N B F G,P D G L,P L O R],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A A R,k B E F,k A A J,k D B M,k B E Q,k F M F,k E I F,k D R J])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N J K M,P G I R,P I K R,P L O R,P I L Q,P G L Q,N G L O],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k A R O,k A A J,k B S D,k D B M,k B E Q,k B I A,k B L E,k A A S,k B D G,k B D J,k B D K,k B A K,k E O B,k E T A,k B E B,k B O I,k A B O,k D I T,k E M I,k F L K,k D J L,k D D I,k D Q L,k F A S,k B M Q,k B R I,k D R E,k I F A,k D G L,k D G M,k F Q K,k F R O,k B L A,k G I D]), ([N G L M,P J K R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G O F,k I E A,k I E S,k A S M,k G D Q,k G E D,k A A J,k B S D,k D B M,k A I M,k B E Q,k B D K,k F T I,k G E G,k A S L,k B A J,k B B K,k F S J,k A I L,k E T O,k B B J,k B D S,k A J F,k D O Q,k E M K,k A J E,k D D I,k G J J,k D Q A,k I E T,k G E K,k G G B,k E T A,k B S F,k A I S,k D J B,k F E R,k D J G,k I F B,k F S L,k F T S,k A L G,k D D K,k D D Q,k E Q Q,k D O S,k G A S,k F F G]),
  ([P F J K,P D F I,N B G L,N D L O],[k A A I,k A A L,k A A M,k I E A,k D B M,k F B F,k F L O,k B D O,k E K L]), ([P Q S T,P J K R],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k I F D,k B D D,k G E D,k A A J,k B S D,k D B M,k G E M,k A I M,k B E Q,k B L E,k A A S,k B D G,k B D K,k G D O,k A I L,k E O B,k E T O,k A R G,k E F J,k B D S,k B E B,k D R T,k E D L,k G B F,k A E M,k A F I,k A L M,k A S F,k D J G,k D Q E,k B E J,k B M Q,k A S E,k D G S,k D Q Q,k E M K,k E M L,k G E G,k B B M,k B B O,k D O R,k G F M,k B S F,k F F I,k F F M,k F Q S,k E S E,k I F E,k B E R,k B O I,k G D R,k D D K,k E M O,k E J E,k B Q I,k F D R,k F O E,k B D Q,k E K L]),
  ([P J K R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k I E J,k I E K,k I F D,k I F F,k G D Q,k B S D,k D B E,k D B M,k D D R,k G E M,k A I M,k A A S,k B D G,k B D K,k D B D,k D D S,k B A J,k G D O,k A I L,k E O B,k E S M,k E T O,k A R J,k D D I,k A R G,k E F G,k B D S,k B E B,k E D B,k D R R,k D D K,k A E M,k D O Q,k B M Q,k G D R,k D Q D,k G E G,k B O I,k G D L,k I F E,k D Q Q,k E S E,k F Q R]), ([N F G S,P F I O,N Q S T,P K M R,N E J M],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k I F G,k B G A,k D D S,k B B B,k B S D,k D B E,k D B M,k A I M,k B K R,k B D G,k B D K,k A T T,k F Q R,k B B A,k A I L,k E O B,k E T O,k G E O,k B D S,k B O I,k B R T,k A E M,k G J G,k D Q D,k F Q T,k F A S,k B R K]),
  ([N B G L,N E J M,P K M R,N Q S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k I F G,k G D Q,k D D S,k B S D,k D B E,k D D R,k A I M,k B K R,k A A S,k B D G,k B D K,k A T T,k B A J,k A L E,k A I L,k E O B,k E T O,k A K L,k D D I,k B D S,k B O I,k B E E,k A E M,k D O Q,k E L S,k D Q D,k A R M,k E D J,k I F E,k E O I,k F K T,k E S E,k B E M,k I F I,k D I K,k G D K,k G D L,k G J E,k G E I,k B R T]), ([P M R T,P K M R,P F G L,N Q S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k G J G,k E F S,k A S I,k D D S,k B B B,k B S D,k D B E,k D B M,k B E Q,k B D G,k B D J,k B D K,k A S G,k B B A,k E D J,k E O B,k E S M,k E T A,k A B O,k D J J,k F A S,k B E S,k B R K,k A B R,k G A E,k D J D,k D J R,k G J D,k B M Q,k E B G,k E D B,k B L A,k G E Q]),
  ([N J K M,N Q S T],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k D D S,k B S D,k D B E,k D B M,k A I M,k B K R,k B D G,k B D J,k B D K,k A T O,k A I L,k E O B,k E S M,k E T O,k B D S,k B O I,k A E M,k D Q D,k F A S,k F A T,k B E S,k B R G,k A B R,k I F J,k D R R,k F L K,k I F K,k B R T,k G E O,k E D B,k G A B,k B M Q,k D J R]), ([P D F G,P O Q S,P M O Q,P F G L],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A R,k I E A,k I E J,k I F G,k B A M,k D B M,k B D G,k B A O,k G D O,k E O B,k A T Q,k D S D,k E A K,k B O K,k E S B,k B D O,k D O G,k E L F,k G A I,k F L M]),
  ([N Q S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k I E A,k I E J,k I F G,k I F L,k A A J,k D D S,k B S D,k D B M,k A I M,k B K R,k B D G,k B D J,k B D K,k G D R,k G D O,k A I L,k A S J,k E O B,k E S M,k E T O,k A L G,k D D K,k B D S,k B O K,k E Q Q,k D S D,k E A K,k E E B,k E F G,k A E M,k E R T,k E Q L,k F L F,k F L B,k B R M,k A E E,k I F M,k B K D,k E D B,k E D E,k E L J,k F L E,k A T L,k B E F,k B L B,k B L J,k G G O,k G I A,k G J Q,k F R K,k D G K]), ([P O Q S,P F G I,P F G O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k I E J,k I F G,k I F O,k B S D,k D B E,k D B M,k B E Q,k B D G,k B D J,k B D K,k B D B,k E D R,k E A L,k E E I,k G D O,k E O B,k E S M,k B M B,k F A S,k E G L,k B O K,k E K A,k D D K,k G L L,k F M I,k B R G]),
  ([P E J K,P F G I,P B D F],[k A A B,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k D B A,k D B E,k B D J,k E O E,k E O L,k F M D,k D O I]), ([N J K M,P F G I,P F G L,N O Q S,N E J K],[k A A D,k A A I,k A A K,k A A L,k A A R,k G O F,k I E A,k I F G,k I F O,k A K M,k B R E,k B R G,k A A J,k B S E,k A I M,k B K R,k B K T,k B D K,k B D L,k A K Q,k G T F,k G I T,k A I L,k A K F,k B S B,k E D E,k B R S,k B S G,k B D S,k B R D,k G F J,k G E E,k F E S,k F F J,k D R F,k E D L,k F R O,k E M J,k E T A,k D G M,k I F A]),
  ([P F L M,P J R S,P A D F,N I M O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k I E J,k I F O,k A A J,k D B E,k D B M,k B K T,k B D I,k G D O,k G F E,k B B D,k E E E,k F R R,k E E G,k B Q R,k D I O,k G F G,k F D D]), ([N D F G,P F G L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k I F G,k I F O,k B K D,k B S D,k D B M,k B E Q,k B K R,k B K T,k B D K,k B D M,k G D O,k A B K,k E S D,k E S M,k I F R,k I F Q,k A K Q,k B R M,k I F S,k B S B,k A S J,k G D R,k G F J,k A L G,k D D K,k F O L,k E Q Q,k E B S,k G F E,k I F T,k E Q L,k F L E,k A I K,k D I M,k B L B,k D I O,k G J M,k F R M,k G G S])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F G I,P D F G],[k A A R,k A G S,k A G R]), ([N E J K,P F G L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k I F G,k I F O,k I G A,k A A J,k B R J,k B B B,k B S D,k D B E,k A I M,k B K T,k B D G,k B D K,k B D L,k A K Q,k B E T,k B J G,k I G B,k G D O,k B B A,k A I L,k E O B,k E S M,k B S B,k B M Q,k B B D,k B R K,k B D S,k A B R,k A E R,k B O K,k D S J,k D S K,k D S L,k E I J,k F M M,k G A D,k A Q D,k G F A,k D I E,k A F J,k A F K,k E L I,k E M E,k F L M,k F O B,k B S Q,k G A J,k G B Q,k G B R,k G F G,k G F J,k E M Q,k E M R,k B M F,k F F J,k I E M,k B S G,k F M B,k G I T,k B R G]),
  ([P F G L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k I F G,k I F O,k I G A,k I G D,k G D Q,k A A J,k D A L,k D B E,k D B M,k B E Q,k B I A,k B K R,k B K T,k B D G,k B D J,k D B R,k I G B,k B A J,k A R D,k G D O,k A B J,k E O T,k F A S,k B M Q,k E I E,k A B O,k A J K,k F B O,k D S G,k D S J,k D Q E,k D J O,k A Q D,k G E E,k F T T,k G F A,k D D B,k B S B,k G I R,k F E T,k B S K,k E I I,k D I Q,k E L G,k D D K,k D G T]), ([P D L O,N K M O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k I F G,k I F O,k I G E,k A J B,k D B E,k D B M,k D D K,k A I M,k B K T,k B D G,k B D J,k A J D,k A T Q,k G D O,k A I L,k E O B,k B D S,k B O K,k A E M,k E M A,k F L B,k D Q B,k E M M,k D R Q,k E R T,k A F G,k A K Q,k B E J,k B S B,k D G S,k G E S,k G B D,k D Q F,k D D M]),
  ([P G Q S,N M O R,P M O Q,P F I M,P I M Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k I E A,k I F O,k I G E,k G D Q,k B S D,k B E Q,k B D I,k B D K,k A L E,k D J G,k E O I,k F D F,k D T L,k B Q R,k F O G]), ([N K M O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I E J,k I F G,k I F O,k I G E,k I G F,k B A I,k A A J,k B S D,k D B E,k D B M,k D D K,k B K T,k B D G,k B D J,k B D K,k F K T,k A L E,k A L G,k A T Q,k G D O,k E O B,k F A S,k E O I,k A J I,k B B D,k B O K,k A K Q,k E S B,k F L B,k F L D,k F L K,k B S B,k B D O,k D R Q,k E F J,k E F L,k G E S,k E K L,k G F G,k B E M,k E Q I,k I G G,k G B D,k D D M,k G F E,k G D F,k F O G,k D I J]),
  ([],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A R,k G O F,k I E A,k I F G,k I F O,k I G E,k I G I,k G D Q,k A A J,k B S D,k D B E,k D B M,k A I M,k B E Q,k B K R,k B K T,k B D G,k B D J,k B D K,k B D L,k F K T,k G D R,k A L E,k A I L,k E O B,k E T O,k E O I,k B D S,k B O I,k A E M,k F L K,k F L O,k A E L,k D I S,k E F M,k E O T,k E Q D,k A K M,k A K Q,k B R G,k B D O,k B S B,k G I T,k G F J,k B R S,k B S G,k G E E,k D R T,k G B F,k A F G,k E K L,k A S F,k B E J,k B E M,k E S E,k A S E,k D G S,k D I K,k E M L,k F Q S,k F F J])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have he8 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [P K O Q] := ⟨P K O Q, List.Mem.head _, p9.1⟩
  have he10 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p9.2⟩
  have he11 : EvalCl fn [N G J K,N M O R] := by by_contra hne; exact p10 ⟨(by cases hv : fn 5 7 8 <;> first | rfl | exact absurd ⟨N G J K, by simp, hv⟩ hne), (by cases hv : fn 10 11 13 <;> first | rfl | exact absurd ⟨N M O R, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [N G J K] := ⟨N G J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 7 8 <;> first | rfl | exact absurd hv p11⟩
  have he13 : EvalCl fn [P D G I] := ⟨P D G I, List.Mem.head _, p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3.main
