import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2054 original clauses, 384
learned clauses, 11879 unit-propagation hints, max 99 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [P K O Q], [P O Q R], [N G J K,N M O R], [P G J K]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m1F A B D G, .m1T A B D G, .m3F A B D G,
  .m3T A B D G, .m1F A B D I, .m2T A B D I, .m3F A B D I, .m3T A B D I, .m2F A B D M, .m3F A B D M, .m1T A B E F,
  .m2F A B E F, .m1F A B E G, .m1T A B E I, .m3F A B F I, .m3F A B I L, .m1F A D E F, .m2T A D E F, .m3F A D E F,
  .m3T A D E F, .m2F A D E G, .m3F A D E I, .m3F A D E M, .m1F A D F G, .m3F A D F I, .m3F A D F L, .m3F A D F M
]
private def sp1 : List (OrigSpec) := [
  .m1F A D G I, .m2F A D G I, .m3F A D G I, .m3F A D G L, .m1T A D I J, .m3F A D I L, .m3F A D I M, .m3T A E F G,
  .m3T A E I J, .m3T A F G J, .m3T A F I J, .m3F A F I L, .m3T A G I J, .m3F A G I L, .m3F A G I M, .m3F A I L M,
  .m1T B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I, .m1T B D E M,
  .m3T B D E M, .m1F B D F G, .m1T B D F G, .m3T B D F G, .m1F B D F I, .m1T B D F I, .m3F B D F I, .m3T B D F I
]
private def sp2 : List (OrigSpec) := [
  .m3T B D F J, .m2F B D F L, .m3F B D F L, .m1T B D F M, .m3F B D F M, .m3T B D F M, .m1F B D G I, .m2T B D G I,
  .m3F B D G I, .m3F B D G J, .m2F B D G L, .m3F B D G L, .m3F B D G M, .m3F B D G Q, .m1T B D I J, .m3T B D I J,
  .m1F B D I L, .m2F B D I L, .m3F B D I L, .m3F B D I M, .m3T B D I M, .m3F B D J M, .m2F B D L M, .m3F B D L M,
  .m3T B D M Q, .m1F B E F G, .m1T B E F G, .m2T B E F G, .m1F B E F I, .m3T B E F I, .m1F B E G I, .m3F B E G I
]
private def sp3 : List (OrigSpec) := [
  .m3F B E G J, .m3F B E G K, .m1T B E I J, .m2F B E I J, .m2T B E I J, .m3T B E I J, .m2F B E I L, .m1T B E J K,
  .m1F B F G J, .m2F B F G J, .m3T B F G L, .m1T B F I J, .m3T B F I J, .m2T B F I L, .m3T B G I J, .m2F B G I L,
  .m3F B G I L, .m3T B J K R, .m1F D E F G, .m2F D E F G, .m3F D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I,
  .m2T D E F I, .m3T D E F I, .m1F D E F J, .m3F D E F J, .m1F D E F L, .m2F D E F L, .m2F D E F M, .m1F D E G I
]
private def sp4 : List (OrigSpec) := [
  .m1F D E G J, .m2F D E G J, .m3F D E G J, .m3T D E G L, .m1T D E G S, .m1T D E I J, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m1F D E I M, .m2F D E I M, .m3F D E I M, .m1F D E I S, .m1F D E J L, .m1F D E J M, .m2F D E L M,
  .m1F D F G I, .m2F D F G I, .m1F D F G J, .m2F D F G J, .m3F D F G J, .m2T D F G K, .m3F D F G K, .m3T D F G K,
  .m1F D F G L, .m2F D F G L, .m3T D F G M, .m3F D F G O, .m3F D F G S, .m2F D F I J, .m3F D F I J, .m3T D F I J
]
private def sp5 : List (OrigSpec) := [
  .m1F D F I L, .m1T D F I L, .m2F D F I L, .m2T D F I L, .m3F D F I L, .m1F D F I M, .m2F D F I M, .m3F D F I M,
  .m1T D F I S, .m2T D F J K, .m1F D F J L, .m3F D F J L, .m3T D F J L, .m1F D F J M, .m1F D F J O, .m2F D F L M,
  .m3F D F L M, .m2F D F M Q, .m1T D G I J, .m3T D G I J, .m1F D G I L, .m1T D G I L, .m2F D G I L, .m2T D G I L,
  .m3F D G I L, .m1F D G I M, .m1F D G I S, .m2F D G I S, .m2T D G J K, .m3T D G J K, .m1F D G J M, .m1F D G J O
]
private def sp6 : List (OrigSpec) := [
  .m3F D G J O, .m1F D G L M, .m2F D G L M, .m2F D G M O, .m2F D I J L, .m2F D I J M, .m2F D I L M, .m2T D I L M,
  .m3F D I L M, .m3T D I L M, .m3T D I L O, .m2T D I L Q, .m2F D I L S, .m3F D I L S, .m3T D I L S, .m1F D I M Q,
  .m3F D L M Q, .m3F D L O Q, .m3F D M O Q, .m3F D M Q R, .m3F D M Q S, .m1F E F G I, .m1F E F G J, .m1T E F G J,
  .m2F E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m1F E F G K, .m2T E F G K, .m3T E F G K, .m1F E F G L
]
private def sp7 : List (OrigSpec) := [
  .m3T E F G L, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m3T E F I K, .m1T E F I L, .m1T E F I O, .m3T E F I O,
  .m2T E F J K, .m3T E F J K, .m1F E F J L, .m2F E F J L, .m3F E F J M, .m2F E F J O, .m3F E F J O, .m1T E F L O,
  .m2T E F L O, .m1T E F M Q, .m1T E G I J, .m2T E G I J, .m3T E G I J, .m1T E G I K, .m3T E G I K, .m2F E G I L,
  .m1T E G I O, .m2T E G J K, .m3T E G J K, .m3F E G J L, .m3F E G J O, .m1T E G M O, .m2F E I J K, .m2F E I J O
]
private def sp8 : List (OrigSpec) := [
  .m3F E I L M, .m2T E I L O, .m3T E I L O, .m2T E I M O, .m3T E J L O, .m1T E J M O, .m3T E J M O, .m1T E K M O,
  .m2F E K M O, .m3T E K M O, .m3F E M Q R, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1T F G I K, .m3T F G I K,
  .m2F F G I L, .m2T F G I L, .m3F F G I L, .m2T F G I M, .m3F F G I Q, .m2T F G J K, .m3T F G J K, .m2F F G J L,
  .m3F F G J L, .m1F F G J M, .m1F F G J O, .m2F F G J O, .m2T F G J O, .m3F F G J O, .m1F F G K L, .m2F F G L M
]
private def sp9 : List (OrigSpec) := [
  .m1T F G M O, .m2F F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L, .m1F F I K O, .m1F F I L M, .m2F F I L M,
  .m3F F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L S, .m3F F I L S, .m2T F I M O, .m3T F I M O, .m3T F J K M,
  .m1F F J K O, .m3T F J K O, .m2T F J K R, .m2F F J L M, .m3F F J L M, .m3T F J L O, .m1T F J M O, .m2T F J M O,
  .m3T F J M O, .m2F F J M Q, .m3T F J M R, .m2F F J O Q, .m3F F J O Q, .m2T F J O R, .m3T F J O R, .m3T F K L O
]
private def sp10 : List (OrigSpec) := [
  .m1T F K M O, .m2F F K M O, .m3T F K M O, .m2F F L M Q, .m2F F L M S, .m3F F L M S, .m3F F L O Q, .m3F F L O T,
  .m2F F L Q S, .m3F F L Q T, .m2F F L S T, .m3F F M O Q, .m3F F M Q R, .m1T G I J K, .m1T G I J L, .m1T G I J O,
  .m2T G I K M, .m1F G I L M, .m2F G I L M, .m3F G I L M, .m3T G I L M, .m1T G I L O, .m2T G I L O, .m3T G I L O,
  .m2F G I L S, .m3F G I L S, .m2T G I M O, .m2T G I M Q, .m2F G I M S, .m2F G I M T, .m3F G I M T, .m2T G J K M
]
private def sp11 : List (OrigSpec) := [
  .m3T G J K M, .m2T G J K R, .m3T G J K R, .m2F G J L M, .m3F G J L M, .m1F G J L O, .m3F G J L O, .m3T G J L O,
  .m3T G J L R, .m1T G J M O, .m2T G J M O, .m3T G J M O, .m1T G J M R, .m2F G J O Q, .m2T G J O R, .m3T G J O R,
  .m2T G J Q R, .m1T G K M O, .m2F G K M O, .m3T G K M O, .m3T G K O Q, .m2F G L M S, .m3F G L M S, .m3F G L O T,
  .m2F G L S T, .m3F G L S T, .m3F I J K L, .m1F I J K M, .m3F I J K M, .m1F I J K O, .m3F I J K O, .m1F I J K Q
]
private def sp12 : List (OrigSpec) := [
  .m3F I J K Q, .m3F I J K R, .m1F I J L M, .m2T I J L M, .m2F I J L O, .m1T I J M O, .m2F I J M O, .m3T I J M O,
  .m2F I J M Q, .m1F I J O Q, .m2F I J O Q, .m2F I J O R, .m2F I K M O, .m3T I K M O, .m1F I L M O, .m3F I L M O,
  .m1F I L M Q, .m2F I L M Q, .m3F I L M Q, .m1F I L M S, .m2F I L M S, .m3F I L M S, .m3T I L M S, .m2F I L M T,
  .m3F I L M T, .m1T I L O S, .m3T I L O S, .m3F I L Q R, .m3F I L Q S, .m3F I L R S, .m2F I L S T, .m3T I M O Q
]
private def sp13 : List (OrigSpec) := [
  .m2T I M Q R, .m3F I M Q R, .m3F I M R S, .m1T I M S T, .m2F I M S T, .m3F I M S T, .m2T I O Q R, .m3T I O Q R,
  .m1F J K L M, .m1T J K M O, .m3T J K M O, .m3T J K M Q, .m3T J K M R, .m2T J K O Q, .m2T J K O R, .m2T J L M O,
  .m3F J L M Q, .m2F J L O R, .m3F J L O R, .m2F J L Q R, .m2F J M O Q, .m3F J M O Q, .m2F J M O R, .m3F J M O R,
  .m2T J M Q R, .m1F J O Q R, .m2T J O Q R, .m2F J O Q S, .m3F J O R S, .m1T K L O R, .m1T K M O Q, .m2F K M O Q
]
private def sp14 : List (OrigSpec) := [
  .m2F K M O R, .m2T K O Q R, .m3T K O Q R, .m3T K O Q T, .m2T K O R T, .m3T K O R T, .m1F L M O Q, .m2F L M O R,
  .m3F L M O R, .m2F L M Q R, .m1F L M Q S, .m1T L M Q S, .m2F L M Q S, .m1F L M Q T, .m1F L M S T, .m1T L M S T,
  .m3T L O Q R, .m2F L O R S, .m3F L Q R T, .m2F L Q S T, .m3F L Q S T, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R,
  .m2F M O Q S, .m2F M O R S, .m3F M O R S, .m3F M Q R S, .m2F M Q S T, .m3F M Q S T, .m2T M R S T, .m2F O Q R S
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D F G,
  .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D G J, .k5 A B D G K, .k5 A B D I J, .k5 A B D I M, .k5 A B D J K,
  .k5 A B D M O, .k5 A B E F J, .k5 A B E F K, .k5 A B E F O, .k5 A B E G K, .k5 A B E I J, .k5 A B E I K, .k5 A B E J K,
  .k5 A B E L O, .k5 A B F G K, .k5 A B F I J, .k5 A B F J K, .k5 A B G I J, .k5 A B G J K, .k5 A B I L O, .k5 A D E F G
]
private def sp16 : List (OrigSpec) := [
  .k5 A D E F J, .k5 A D E F K, .k5 A D E G J, .k5 A D E G K, .k5 A D E I J, .k5 A D E J K, .k5 A D E J M, .k5 A D E L O,
  .k5 A D F G K, .k5 A D F G L, .k5 A D F I J, .k5 A D F J K, .k5 A D G I J, .k5 A D G J K, .k5 A D I J M, .k5 A D I J O,
  .k5 A D I L O, .k5 A D J O R, .k5 A E F G K, .k5 A E F I J, .k5 A E F J K, .k5 A E F L O, .k5 A E F O R, .k5 A E G I J,
  .k5 A E G J K, .k5 A E G O R, .k5 A E J O R, .k5 A F G J K, .k5 A F I L O, .k5 A F J O R, .k5 A G I J M, .k5 A G I L O
]
private def sp17 : List (OrigSpec) := [
  .k5 A G J K R, .k5 A G J O R, .k5 A I L O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E G J,
  .k5 B D E G K, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M, .k5 B D E I O, .k5 B D E J K, .k5 B D E J O, .k5 B D E L M,
  .k5 B D E L O, .k5 B D E M O, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F I J, .k5 B D F I K, .k5 B D F I M,
  .k5 B D F J K, .k5 B D F J M, .k5 B D F J O, .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D F O R, .k5 B D G I J
]
private def sp18 : List (OrigSpec) := [
  .k5 B D G J K, .k5 B D G L O, .k5 B D G O R, .k5 B D I J M, .k5 B D I J R, .k5 B D I L M, .k5 B D I L O, .k5 B D I L S,
  .k5 B D I M O, .k5 B D I M Q, .k5 B D I M S, .k5 B D J K R, .k5 B D J L O, .k5 B D J M O, .k5 B D J M R, .k5 B D J O R,
  .k5 B D L M Q, .k5 B D M Q R, .k5 B E F G K, .k5 B E F I J, .k5 B E F I O, .k5 B E F J K, .k5 B E F K R, .k5 B E F L O,
  .k5 B E F M O, .k5 B E F O R, .k5 B E G I J, .k5 B E G J K, .k5 B E G J O, .k5 B E G M O, .k5 B E G O R, .k5 B E I L O
]
private def sp19 : List (OrigSpec) := [
  .k5 B E I L S, .k5 B E J K O, .k5 B E J K R, .k5 B E J L O, .k5 B E J M O, .k5 B E J M Q, .k5 B E J O R, .k5 B F G I J,
  .k5 B F G J K, .k5 B F G M O, .k5 B F G O R, .k5 B F I L M, .k5 B F I L O, .k5 B F I M O, .k5 B F I Q R, .k5 B F J K R,
  .k5 B F J M O, .k5 B F J O R, .k5 B F O Q R, .k5 B G I L M, .k5 B G I L O, .k5 B G I L Q, .k5 B G I M O, .k5 B G J K R,
  .k5 B G J L O, .k5 B G J O R, .k5 B I J O R, .k5 B J R S T, .k5 B M O Q R, .k5 D F G I J, .k5 D F G J K, .k5 D F G K R
]
private def sp20 : List (OrigSpec) := [
  .k5 D F G L M, .k5 D F G L O, .k5 D F G O R, .k5 D F I J O, .k5 D F I L M, .k5 D F I L O, .k5 D F I M O, .k5 D F J K R,
  .k5 D F J L M, .k5 D F J L O, .k5 D F J M O, .k5 D F J M R, .k5 D F J O R, .k5 D F L M O, .k5 D F L O R, .k5 D G I J M,
  .k5 D G I J O, .k5 D G I L M, .k5 D G I L O, .k5 D G I L S, .k5 D G I M O, .k5 D G J K R, .k5 D G J K T, .k5 D G J L O,
  .k5 D G J M O, .k5 D G J O R, .k5 D G J Q R, .k5 D G L M O, .k5 D I K M R, .k5 D I L M O, .k5 D I L M Q, .k5 D I L O Q
]
private def sp21 : List (OrigSpec) := [
  .k5 D I L O R, .k5 D I L O S, .k5 D I M Q R, .k5 D I O Q R, .k5 D J L M O, .k5 D J O Q R, .k5 E F G I J, .k5 E F G J K,
  .k5 E F G K R, .k5 E F G L M, .k5 E F G L O, .k5 E F G M O, .k5 E F G O R, .k5 E F G Q R, .k5 E F I J O, .k5 E F I K R,
  .k5 E F I L M, .k5 E F I L O, .k5 E F I L S, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O R, .k5 E F I Q R, .k5 E F J K R,
  .k5 E F J L O, .k5 E F J M O, .k5 E F J M Q, .k5 E F J O R, .k5 E F J Q R, .k5 E F K R S, .k5 E F L M O, .k5 E F L Q R
]
private def sp22 : List (OrigSpec) := [
  .k5 E F M Q R, .k5 E F O Q R, .k5 E F O R T, .k5 E G I L M, .k5 E G I L O, .k5 E G I M O, .k5 E G J K M, .k5 E G J K Q,
  .k5 E G J K R, .k5 E G J K T, .k5 E G J L M, .k5 E G J L O, .k5 E G J M O, .k5 E G J M Q, .k5 E G J O R, .k5 E G J O S,
  .k5 E G J Q R, .k5 E G K O Q, .k5 E G K Q R, .k5 E G L M O, .k5 E G O Q R, .k5 E I J O R, .k5 E I L O R, .k5 E I L O T,
  .k5 E I L S T, .k5 E I M Q R, .k5 E I O Q R, .k5 E J K O Q, .k5 E J K R T, .k5 E J L M O, .k5 E J M Q R, .k5 E J O Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 E J O R S, .k5 E J O R T, .k5 E K O Q R, .k5 E K O Q S, .k5 E K R S T, .k5 E L M Q R, .k5 E L O Q R, .k5 E M O Q R,
  .k5 F G I J M, .k5 F G I J O, .k5 F G I L M, .k5 F G I L O, .k5 F G I L Q, .k5 F G I L S, .k5 F G I M O, .k5 F G I M S,
  .k5 F G I O R, .k5 F G J K M, .k5 F G J K R, .k5 F G J K S, .k5 F G J K T, .k5 F G J L M, .k5 F G J L O, .k5 F G J L R,
  .k5 F G J M O, .k5 F G J M R, .k5 F G J O R, .k5 F G J Q R, .k5 F G K M R, .k5 F G K O Q, .k5 F G L M O, .k5 F G L Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 F G L S T, .k5 F G M Q R, .k5 F G O Q R, .k5 F G R S T, .k5 F I J O R, .k5 F I K M R, .k5 F I L M O, .k5 F I L M Q,
  .k5 F I L O R, .k5 F I L Q R, .k5 F I L S T, .k5 F I O Q R, .k5 F I R S T, .k5 F J K M R, .k5 F J K O Q, .k5 F J K Q R,
  .k5 F J L M O, .k5 F J L Q R, .k5 F J M Q R, .k5 F J O Q R, .k5 F J O Q S, .k5 F J O R S, .k5 F J R S T, .k5 F K O Q R,
  .k5 F K O Q S, .k5 F K R S T, .k5 F L M Q R, .k5 F L O Q R, .k5 F M O Q R, .k5 G I J O Q, .k5 G I J O R, .k5 G I K M R
]
private def sp25 : List (OrigSpec) := [
  .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O R, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I L S T,
  .k5 G I M Q R, .k5 G I O Q R, .k5 G J K M Q, .k5 G J K M R, .k5 G J K Q R, .k5 G J K R S, .k5 G J K R T, .k5 G J L M O,
  .k5 G J L Q R, .k5 G J M Q R, .k5 G J O Q R, .k5 G J R S T, .k5 G K L M Q, .k5 G K O Q R, .k5 G K O Q S, .k5 G K R S T,
  .k5 G L M Q R, .k5 G L O Q R, .k5 I K O Q R, .k5 I K O Q S, .k5 I L O Q R, .k5 I L O Q S, .k5 I M O Q R, .k5 J K O Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 J K O Q S, .k5 J L M Q R, .k5 J M Q S T, .k5 J O Q S T, .k5 K L M O R, .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q S,
  .k5 K L M S T, .k5 K L R S T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T, .k5 K O Q S T, .k6 A B D F G I, .k6 A B D F G J,
  .k6 A B D F G K, .k6 A B D F G L, .k6 A B D F G M, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F I M,
  .k6 A B D F I O, .k6 A B D F I Q, .k6 A B D F I R, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F J M, .k6 A B D F L M, .k6 A B D F L Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F M Q, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O T, .k6 A B D F Q S, .k6 A B D F Q T,
  .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G I M, .k6 A B D G I Q, .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G J M, .k6 A B D G L M,
  .k6 A B D G L S, .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G R S, .k6 A B D G S T, .k6 A B D I J K,
  .k6 A B D I K O, .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I M Q, .k6 A B D I M S, .k6 A B D I M T, .k6 A B D I Q S, .k6 A B D I R S
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D I S T, .k6 A B D J M S, .k6 A B D L M Q, .k6 A B D L M S, .k6 A B D L M T, .k6 A B D L O Q, .k6 A B D L Q R, .k6 A B D L Q S,
  .k6 A B D L S T, .k6 A B D M O Q, .k6 A B D M O R, .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D Q S T,
  .k6 A B E F G I, .k6 A B E F G L, .k6 A B E F J L, .k6 A B E F L M, .k6 A B E F O Q, .k6 A B E G I M, .k6 A B E G L M, .k6 A B E I L M,
  .k6 A B E I M T, .k6 A B E M S T, .k6 A B F I L S, .k6 A B F J L M, .k6 A B F L M Q, .k6 A B G I L M, .k6 A B G I S T, .k6 A B G L S T
]
private def sp29 : List (OrigSpec) := [
  .k6 A B I J K L, .k6 A B I L M Q, .k6 A B I L S T, .k6 A B L O R S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M O R S, .k6 A B M Q R S,
  .k6 A D E I L M, .k6 A D E I L S, .k6 A D E M O Q, .k6 A D F I L M, .k6 A D F I L S, .k6 A D F I M Q, .k6 A D F Q R S, .k6 A D F Q S T,
  .k6 A D G I L M, .k6 A D G I L S, .k6 A D G J O Q, .k6 A D G L M Q, .k6 A D G L Q S, .k6 A D G L S T, .k6 A D G M S T, .k6 A D G Q S T,
  .k6 A D I J K L, .k6 A D I L M Q, .k6 A D I L M S, .k6 A D I L M T, .k6 A D I L Q S, .k6 A D I L S T, .k6 A D I M Q R, .k6 A D I M Q S
]
private def sp30 : List (OrigSpec) := [
  .k6 A D I M S T, .k6 A D L O R S, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M O Q S, .k6 A D M O R S, .k6 A D M Q R S, .k6 A D M Q S T,
  .k6 A E F G I L, .k6 A E F G I M, .k6 A E F G I S, .k6 A E F I L S, .k6 A E F I M Q, .k6 A E F I M S, .k6 A E F I Q T, .k6 A E F L M Q,
  .k6 A E F L M T, .k6 A E F L O Q, .k6 A E G I L M, .k6 A E G I M T, .k6 A E G M Q S, .k6 A E I L S T, .k6 A E M O R S, .k6 A F G J O Q,
  .k6 A F I J K L, .k6 A F I L M Q, .k6 A F I L M S, .k6 A F I L S T, .k6 A F I M S T, .k6 A F I Q S T, .k6 A F L O R S, .k6 A F L Q R S
]
private def sp31 : List (OrigSpec) := [
  .k6 A F M O R S, .k6 A F M Q R S, .k6 A G I L M Q, .k6 A G I L M S, .k6 A G I L M T, .k6 A G I L S T, .k6 A G I M S T, .k6 A G I Q S T,
  .k6 A G L O R S, .k6 A G L Q R S, .k6 A G M O R S, .k6 A G M Q R S, .k6 A I J L M Q, .k6 A I J L M T, .k6 A I J O Q S, .k6 A I J O R S,
  .k6 A I L M Q S, .k6 A I L M Q T, .k6 A I L M S T, .k6 A I L Q R S, .k6 A I L Q S T, .k6 A I M O R S, .k6 A I M Q R S, .k6 A L M O R S,
  .k6 A L O R S T, .k6 A M O R S T, .k6 B D F G J L, .k6 B D F I L M, .k6 B D F I L S, .k6 B D F L M T, .k6 B D F L S T, .k6 B D F M S T
]
private def sp32 : List (OrigSpec) := [
  .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G L S T, .k6 B D G M Q S, .k6 B D G M R S, .k6 B D I J K L, .k6 B D I L M O,
  .k6 B D I L M Q, .k6 B D I L M S, .k6 B D I L M T, .k6 B D I L Q S, .k6 B D I L S T, .k6 B D I M Q S, .k6 B D I M S T, .k6 B D J M Q S,
  .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B D M O R S, .k6 B D M Q R S, .k6 B E F G I L, .k6 B E F G I M, .k6 B E F G J L,
  .k6 B E F I L S, .k6 B E F L O R, .k6 B E G I L M, .k6 B E G I L T, .k6 B E G I M S, .k6 B E I J K L, .k6 B E I L M Q, .k6 B E I L M S
]
private def sp33 : List (OrigSpec) := [
  .k6 B E I L M T, .k6 B E I L Q S, .k6 B E I L S T, .k6 B E I M S T, .k6 B E J O Q S, .k6 B E L O R S, .k6 B E M O Q S, .k6 B E M O R S,
  .k6 B F G I L M, .k6 B F I L M Q, .k6 B F M O R S, .k6 B F M Q R S, .k6 B G J M Q S, .k6 B G M O R S, .k6 B I L Q S T, .k6 B I M O Q S,
  .k6 B L M O R S, .k6 D E F G I M, .k6 D E F G I S, .k6 D E F G I T, .k6 D E F G J L, .k6 D E F G J O, .k6 D E F G K L, .k6 D E F G Q T,
  .k6 D E F G S T, .k6 D E F I L M, .k6 D E F I L S, .k6 D E F I M Q, .k6 D E F I M S, .k6 D E F I M T, .k6 D E F I S T, .k6 D E F J K L
]
private def sp34 : List (OrigSpec) := [
  .k6 D E F J L M, .k6 D E F J O Q, .k6 D E F L M S, .k6 D E F L M T, .k6 D E F L O Q, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I M T,
  .k6 D E G I O S, .k6 D E G I Q S, .k6 D E G I S T, .k6 D E G J L M, .k6 D E G J M Q, .k6 D E G J M S, .k6 D E G J O Q, .k6 D E G J Q S,
  .k6 D E G M Q S, .k6 D E I J K L, .k6 D E I L M Q, .k6 D E I L M S, .k6 D E I L M T, .k6 D E I L Q S, .k6 D E I L S T, .k6 D E I M Q S,
  .k6 D E I M S T, .k6 D E I O Q S, .k6 D E J L M T, .k6 D E J M Q S, .k6 D E L O Q S, .k6 D E L O R S, .k6 D E L Q R S, .k6 D E L Q S T
]
private def sp35 : List (OrigSpec) := [
  .k6 D E M O Q S, .k6 D E M O R S, .k6 D E M Q R S, .k6 D F G I L M, .k6 D F G I L S, .k6 D F G J L M, .k6 D F G J L Q, .k6 D F G J M Q,
  .k6 D F G J M S, .k6 D F G J Q S, .k6 D F G L M S, .k6 D F G L M T, .k6 D F G O Q S, .k6 D F I J K L, .k6 D F I L M Q, .k6 D F I L M S,
  .k6 D F I L M T, .k6 D F I L Q S, .k6 D F I L S T, .k6 D F I M Q R, .k6 D F I M Q S, .k6 D F I M S T, .k6 D F I O Q S, .k6 D F I O R S,
  .k6 D F J L M Q, .k6 D F J L M S, .k6 D F J L M T, .k6 D F J M Q S, .k6 D F J O Q S, .k6 D F J O R S, .k6 D F L O Q S, .k6 D F L O R S
]
private def sp36 : List (OrigSpec) := [
  .k6 D F L Q R S, .k6 D F L Q S T, .k6 D F M O R S, .k6 D F M Q R S, .k6 D G I L M Q, .k6 D G I L M S, .k6 D G I L M T, .k6 D G I L Q S,
  .k6 D G I L S T, .k6 D G I M Q S, .k6 D G I M S T, .k6 D G I O Q S, .k6 D G J L M S, .k6 D G J L M T, .k6 D G J M Q S, .k6 D G J M R S,
  .k6 D G J O Q S, .k6 D G J O R S, .k6 D G L M Q S, .k6 D G L O Q S, .k6 D G L O R S, .k6 D G L Q R S, .k6 D G L Q S T, .k6 D G M O R S,
  .k6 D G M Q R S, .k6 D I J L M Q, .k6 D I J L M T, .k6 D I J O R S, .k6 D I L M Q S, .k6 D I L M Q T, .k6 D I L M S T, .k6 D I L Q S T
]
private def sp37 : List (OrigSpec) := [
  .k6 D I M O Q S, .k6 D I M O R S, .k6 D I M Q R S, .k6 D I M Q S T, .k6 D I M R S T, .k6 D J M O R S, .k6 D L M O R S, .k6 D L O R S T,
  .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G I L M, .k6 E F G I L S, .k6 E F G J O Q, .k6 E F I J K L, .k6 E F I L M T, .k6 E F L O Q S,
  .k6 E F M O R S, .k6 E G I L M T, .k6 E G I O Q S, .k6 E G J O R S, .k6 E I J L M T, .k6 E I J O R S, .k6 E I M O R S, .k6 E J M O R S,
  .k6 E L M O R S, .k6 E L O R S T, .k6 E M O R S T, .k6 F G I L M Q, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I L Q S, .k6 F G I L S T
]
private def sp38 : List (OrigSpec) := [
  .k6 F G I M S T, .k6 F G J L M Q, .k6 F G J L M S, .k6 F G J L M T, .k6 F G J M Q S, .k6 F G J O R S, .k6 F G L O Q S, .k6 F G L O R S,
  .k6 F G L Q R S, .k6 F G M O R S, .k6 F G M Q R S, .k6 F I J L M Q, .k6 F I J L M S, .k6 F I J L M T, .k6 F I J L O Q, .k6 F I J L R S,
  .k6 F I J O R S, .k6 F I L M Q S, .k6 F I L M S T, .k6 F I L Q S T, .k6 F I M O Q S, .k6 F I M O R S, .k6 F I M Q R S, .k6 F J M O R S,
  .k6 F L M O R S, .k6 F L O R S T, .k6 F M O R S T, .k6 G I L M Q S, .k6 G I L M Q T, .k6 G I L M S T, .k6 G I L Q R S, .k6 G I L Q S T
]
private def sp39 : List (OrigSpec) := [
  .k6 G I M O Q S, .k6 G I M O R S, .k6 G I M Q R S, .k6 G J L O Q S, .k6 G J L O R S, .k6 G L M O R S, .k6 G M Q R S T, .k6 I J L M O R,
  .k6 I J L M Q S, .k6 I J L M Q T, .k6 I J L M S T, .k6 I J L O R S, .k6 I J L Q S T, .k6 I J M O Q S, .k6 I J M O R S, .k6 I J M Q R S,
  .k6 I J O Q S T, .k6 I J O R S T, .k6 I L M Q R S, .k6 I L M Q S T, .k6 I M O R S T, .k6 I M Q R S T, .k6 L M O Q S T, .k6 L M O R S T,
  .j44 A F B D B E, .j44 A G B D E F, .j44 A G B F B E, .j44 A G D E B F, .j44 A G D F B E, .j35 A G D B E F, .j44 A I B D E F, .j44 A I B E F G
]
private def sp40 : List (OrigSpec) := [
  .j44 A I D F B E, .j44 A I D F B G, .j35 A I B B D F, .j35 A I B E F G, .j35 A I D B D F, .j35 A I D B E F, .j35 A I D B E G, .j35 A I D B F G,
  .j35 A I D D E G, .j35 A I D E F G, .j35 A I F B D G, .j35 A I F B E G, .j35 A I G B D F, .j35 A I G B E F, .j44 A J B D E F, .j44 A J B I E F,
  .j44 A J D E B F, .j44 A J D F B E, .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I E F, .j44 A J E I B F, .j44 A J F I B D, .j44 A J F I B E,
  .j44 A J F I E G, .j44 A J G I B D, .j44 A J G I B E, .j35 A J F B D G, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I D E F, .j35 A J I E F G
]
private def sp41 : List (OrigSpec) := [
  .j35 A L B D F I, .j35 A L B E F I, .j35 A L B E F J, .j35 A L D B E F, .j35 A L D B E G, .j35 A L F B D G, .j35 A L F B G J, .j35 A L F I J K,
  .j35 A L G B D F, .j35 A L I B D F, .j35 A L I B D G, .j35 A L I B D J, .j35 A L I E F G, .j35 A L I I J K, .j44 A M B L D F, .j44 A M B L D G,
  .j35 A M B D F L, .j35 A M B D G L, .j35 A M B D I L, .j35 A M B E I L, .j35 A M D B E F, .j35 A M D B E G, .j35 A M D B E I, .j35 A M D B E L,
  .j35 A M D B F I, .j35 A M D B F L, .j35 A M D B G L, .j35 A M D B I L, .j35 A M D D I L, .j35 A M D E F I, .j35 A M D E F L, .j35 A M D E G L
]
private def sp42 : List (OrigSpec) := [
  .j35 A M D E I L, .j35 A M D F I L, .j35 A M D G I L, .j35 A M E D I L, .j35 A M F B D G, .j35 A M F B D I, .j35 A M F B D L, .j35 A M F D I L,
  .j35 A M F G I L, .j35 A M G B D F, .j35 A M G B D L, .j35 A M I B D F, .j35 A M I B D G, .j35 A M I B D J, .j35 A M I B F G, .j35 A M I D E J,
  .j35 A M I D F J, .j35 A M I F J L, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B E F, .j35 A M L B E G, .j35 A M L B E J,
  .j35 A M L B F G, .j35 A M L B F I, .j35 A M L B G J, .j35 A M L D E I, .j35 A M L D F I, .j35 A M L D F J, .j35 A M L D G I, .j35 A M L D G J
]
private def sp43 : List (OrigSpec) := [
  .j35 A M L E F G, .j35 A M L E F I, .j35 A M L I J K, .j44 A O D E B F, .j44 A O D F E G, .j44 A O E I F G, .j44 A O F I E G, .j35 A O L D E J,
  .j35 A O L I J K, .j35 A O M I J K, .j44 B I D E D G, .j44 B I D E F G, .j44 B I D F E G, .j35 B I D E F G, .j44 B J D E F G, .j44 B J D F E G,
  .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J E I F G, .j44 B J F I E G, .j44 B J G I E F, .j35 B J I D F G, .j35 B J I E F G,
  .j44 B K D E I J, .j44 B K F G I J, .j44 B K G I F G, .j44 B L D E E F, .j44 B L D E G I, .j44 B L D E G J, .j44 B L D F G J, .j35 B L D E F G
]
private def sp44 : List (OrigSpec) := [
  .j35 B L D E F J, .j35 B L D E G J, .j35 B L D F G J, .j35 B L D I J K, .j35 B L E I J K, .j35 B L I E F J, .j35 B L I E G J, .j44 B M D E I L,
  .j44 B M D F E J, .j44 B M D I E J, .j44 B M D I F J, .j44 B M D L E F, .j44 B M D L E I, .j44 B M D L E J, .j44 B M D L F J, .j44 B M D L G J,
  .j35 B M D D I L, .j35 B M D E F G, .j35 B M D E F I, .j35 B M D E F K, .j35 B M D E F L, .j35 B M D E G J, .j35 B M D E I L, .j35 B M D F I L,
  .j35 B M D G I L, .j35 B M D I J K, .j35 B M F D I L, .j35 B M G D I L, .j35 B M I D F G, .j35 B M I D G J, .j35 B M I E F J, .j35 B M L D F I
]
private def sp45 : List (OrigSpec) := [
  .j35 B M L D F K, .j35 B M L D G J, .j35 B M L E F G, .j35 B M L E F I, .j35 B M L E F J, .j35 B M L E F K, .j35 B M L E G K, .j35 B M L F G K,
  .j35 B M L I J K, .j44 B O D E F J, .j44 B O D F E J, .j44 B O D I E F, .j44 B O D I E G, .j44 B O D I E J, .j44 B O D I F J, .j44 B O D L E J,
  .j44 B O D M E J, .j44 B O D M F J, .j44 B O D M G J, .j44 B O E I F G, .j44 B O E I F J, .j44 B O E L F J, .j44 B O E M F J, .j44 B O F I E J,
  .j44 B O F L E J, .j44 B O G I E F, .j44 B O G L E J, .j44 B O G L F J, .j44 B O I L E G, .j44 B O I L E J, .j44 B O I L F G, .j35 B O L D G J
]
private def sp46 : List (OrigSpec) := [
  .j35 B O M D F K, .j44 B Q D M J K, .j44 B Q I L D I, .j35 B Q D F J L, .j35 B Q D I J O, .j35 B Q L D G O, .j35 B Q L D I O, .j35 B Q L D J O,
  .j35 B Q M D G O, .j35 B Q M D I O, .j35 B Q M D J O, .j44 D J F I E G, .j44 D J G I E F, .j44 D J G I E G, .j44 D J G I F G, .j35 D J I E F G,
  .j44 D K F I I J, .j44 D K G I E F, .j44 D K G I E G, .j44 D K G I I J, .j35 D L E F G J, .j35 D L E I J K, .j35 D L F E G J, .j35 D L F I J K,
  .j35 D L G E F J, .j35 D L I E F G, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I F G J, .j35 D L I I J K, .j44 D M F I E J
]
private def sp47 : List (OrigSpec) := [
  .j44 D M F I E K, .j44 D M F I G J, .j44 D M F I J K, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L G J, .j44 D M G I E J, .j44 D M G I E K,
  .j44 D M G I F J, .j44 D M G I I L, .j44 D M G L E F, .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L F J, .j44 D M I L E F, .j44 D M I L E G,
  .j44 D M I L E J, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L G J, .j35 D M E E F L, .j35 D M E F I L, .j35 D M E F J L, .j35 D M E G I L,
  .j35 D M F E I L, .j35 D M F E J L, .j35 D M F F I L, .j35 D M F G I L, .j35 D M F G J L, .j35 D M F I J K, .j35 D M G E I L, .j35 D M G E J L
]
private def sp48 : List (OrigSpec) := [
  .j35 D M G F I L, .j35 D M G F J L, .j35 D M I E F J, .j35 D M I E F L, .j35 D M I E G J, .j35 D M I E I L, .j35 D M I E J K, .j35 D M I F G J,
  .j35 D M I F G L, .j35 D M I F I L, .j35 D M I F J K, .j35 D M I F J L, .j35 D M I G I L, .j35 D M I G J L, .j35 D M I I J K, .j35 D M I I J L,
  .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E J K, .j35 D M L F G J,
  .j35 D M L F G K, .j35 D M L F I K, .j35 D M L F J K, .j35 D M L G I L, .j35 D M L I J K, .j44 D O F I E J, .j44 D O F L E F, .j44 D O F L E G
]
private def sp49 : List (OrigSpec) := [
  .j44 D O F L E J, .j44 D O F L G J, .j44 D O F M E G, .j44 D O F M E J, .j44 D O F M G J, .j44 D O G I E J, .j44 D O G I E K, .j44 D O G I F J,
  .j44 D O G J E K, .j44 D O G L E J, .j44 D O G L E K, .j44 D O G L F J, .j44 D O G M E J, .j44 D O G M E K, .j44 D O G M F J, .j44 D O I J E K,
  .j44 D O I J G K, .j44 D O I L E F, .j44 D O I L E G, .j44 D O I L E I, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I L F G, .j44 D O I L F I,
  .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L G I, .j44 D O I L G J, .j44 D O I M E F, .j44 D O I M E I, .j44 D O I M E J, .j44 D O I M E K
]
private def sp50 : List (OrigSpec) := [
  .j44 D O I M F G, .j44 D O I M F I, .j44 D O I M F J, .j44 D O I M G J, .j44 D O J M E K, .j44 D O L M E J, .j44 D O L M F G, .j44 D O L M G J,
  .j35 D O F E G J, .j35 D O I E G J, .j35 D O I F G K, .j35 D O L E F G, .j35 D O L E F J, .j35 D O L E F K, .j35 D O L E G J, .j35 D O L E G K,
  .j35 D O L E J K, .j35 D O L F G J, .j35 D O L F G K, .j35 D O L F J K, .j35 D O L I J K, .j35 D O M E F G, .j35 D O M E F J, .j35 D O M E G J,
  .j35 D O M E G K, .j35 D O M E I K, .j35 D O M E J K, .j35 D O M F G J, .j35 D O M F G K, .j35 D O M F I K, .j35 D O M I J K, .j44 D Q F L G O
]
private def sp51 : List (OrigSpec) := [
  .j44 D Q F L I M, .j44 D Q F L J M, .j44 D Q F L J O, .j44 D Q F M G J, .j44 D Q F M G O, .j44 D Q F M J O, .j44 D Q F M L O, .j44 D Q G L F O,
  .j44 D Q G L I M, .j44 D Q G L J M, .j44 D Q G L J O, .j44 D Q G M F J, .j44 D Q G M F O, .j44 D Q G M J O, .j44 D Q I L F O, .j44 D Q I L G O,
  .j44 D Q I M F G, .j44 D Q I M F J, .j44 D Q I M F L, .j44 D Q I M F O, .j44 D Q I M G J, .j44 D Q I M G O, .j44 D Q I M J O, .j44 D Q J M F G,
  .j44 D Q L M F G, .j44 D Q L M G J, .j35 D Q F E G O, .j35 D Q F E J O, .j35 D Q F G J M, .j35 D Q F G J O, .j35 D Q F I L M, .j35 D Q G E J L
]
private def sp52 : List (OrigSpec) := [
  .j35 D Q G F J O, .j35 D Q G I L M, .j35 D Q G J L M, .j35 D Q I E F L, .j35 D Q I E G L, .j35 D Q I E J L, .j35 D Q I F G L, .j35 D Q I F J M,
  .j35 D Q I F L M, .j35 D Q I G J O, .j35 D Q I G L M, .j35 D Q I J L M, .j35 D Q L E G J, .j35 D Q L E I M, .j35 D Q L E I O, .j35 D Q L E J O,
  .j35 D Q L F I M, .j35 D Q L F I O, .j35 D Q L F J M, .j35 D Q L F J O, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G J M, .j35 D Q L G J O,
  .j35 D Q L I J O, .j35 D Q M E I L, .j35 D Q M E I O, .j35 D Q M E J O, .j35 D Q M E L O, .j35 D Q M F I L, .j35 D Q M F I O, .j35 D Q M F J O
]
private def sp53 : List (OrigSpec) := [
  .j35 D Q M F L O, .j35 D Q M G I L, .j35 D Q M G I O, .j35 D Q M G J O, .j35 D Q M I J K, .j35 D Q M I J O, .j35 D Q M I L M, .j44 D R G O E K,
  .j44 D R I O E K, .j44 D R J O E K, .j44 D R J O F K, .j44 D R J O G K, .j44 D R L Q E K, .j44 D R L Q G K, .j35 D R G E F J, .j35 D R I E F G,
  .j35 D R I E G J, .j44 D S G I I L, .j44 D S I L L Q, .j44 D S I L M Q, .j35 D S F G J M, .j35 D S F I L M, .j35 D S F I L Q, .j35 D S F I L R,
  .j35 D S F I M R, .j35 D S F L O R, .j35 D S G E L M, .j35 D S G F I L, .j35 D S G F J M, .j35 D S G I L M, .j35 D S G I O Q, .j35 D S G J M Q
]
private def sp54 : List (OrigSpec) := [
  .j35 D S G L O R, .j35 D S G M Q R, .j35 D S I E F G, .j35 D S I F G M, .j35 D S I F J M, .j35 D S I F J Q, .j35 D S I F L M, .j35 D S I G J M,
  .j35 D S I G L M, .j35 D S I J L M, .j35 D S I M Q R, .j35 D S L F I Q, .j35 D S L F O R, .j35 D S L I M Q, .j35 D S L I O R, .j35 D S M E I L,
  .j35 D S M E M R, .j35 D S M E O Q, .j35 D S M F I L, .j35 D S M F I Q, .j35 D S M F M R, .j35 D S M F O Q, .j35 D S M G I L, .j35 D S M G O Q,
  .j35 D S M I J K, .j35 D S M I O Q, .j35 D S M I O R, .j35 D S M L O R, .j35 D S M L Q R, .j35 D S M M O R, .j35 D S Q I L M, .j44 E K G I I J
]
private def sp55 : List (OrigSpec) := [
  .j35 E L F I J K, .j35 E L I F G J, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I F J,
  .j44 E M G I J K, .j44 E M G L F K, .j44 E M I L F K, .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K, .j35 E M I F G K, .j35 E M I G J L,
  .j35 E M L F G J, .j35 E M L F G K, .j35 E M L I J K, .j44 E O F I G J, .j44 E O F I G K, .j44 E O F I J K, .j44 E O F L G J, .j44 E O F L G K,
  .j44 E O F L J K, .j44 E O F M G J, .j44 E O F M G K, .j44 E O F M J K, .j44 E O G I F J, .j44 E O G I F K, .j44 E O G J F K, .j44 E O G J J K
]
private def sp56 : List (OrigSpec) := [
  .j44 E O G L F J, .j44 E O G L F K, .j44 E O G M F J, .j44 E O G M F K, .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L F K, .j44 E O I L G J,
  .j44 E O I L G K, .j44 E O I L J K, .j44 E O I M F G, .j44 E O I M F K, .j44 E O I M G J, .j44 E O I M G K, .j44 E O I M J K, .j44 E O J M F G,
  .j44 E O J M F K, .j44 E O L M F J, .j44 E O L M G J, .j35 E O F I J K, .j35 E O L F G J, .j35 E O L F G K, .j35 E O L F J K, .j35 E O L I J K,
  .j35 E O M F G J, .j35 E O M F G K, .j35 E O M I J K, .j44 E Q F L J M, .j44 E Q F M J O, .j44 E Q G L J M, .j44 E Q G M J O, .j44 E Q I L J M
]
private def sp57 : List (OrigSpec) := [
  .j44 E Q I M G J, .j44 E Q I M G O, .j44 E Q I M J O, .j35 E Q F G J O, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L G I O, .j35 E Q L G J M,
  .j35 E Q L G J O, .j35 E Q M F J O, .j35 E Q M G J O, .j44 E R F O G K, .j44 E R G O F K, .j44 E R I O F K, .j44 E R J O F K, .j44 E R J O L O,
  .j44 E R O Q F K, .j35 E S M G I L, .j44 F K G I I J, .j35 F L G I J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M G G I L,
  .j35 F M I G J L, .j35 F M I I J K, .j35 F M L G I L, .j35 F M L I J K, .j44 F O G J J K, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L I K
]
private def sp58 : List (OrigSpec) := [
  .j44 F O I L J K, .j44 F O I M G I, .j44 F O I M G J, .j44 F O I M G K, .j44 F O I M J K, .j44 F O J L G K, .j44 F O J M G K, .j44 F O L M G J,
  .j44 F O L M G K, .j44 F O L M I J, .j44 F O L M J K, .j35 F O G I J K, .j35 F O J I J K, .j35 F O L I J K, .j35 F O M I J K, .j44 F Q G L I M,
  .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G M J O, .j44 F Q I J J M, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I M G J, .j44 F Q I M G O,
  .j44 F Q I M J O, .j44 F Q J M G O, .j44 F Q L M G J, .j44 F Q L M G O, .j44 F Q L M J O, .j44 F Q M O J M, .j35 F Q G I L M, .j35 F Q I G J M
]
private def sp59 : List (OrigSpec) := [
  .j35 F Q I J L M, .j35 F Q L G J M, .j35 F Q L G J O, .j35 F Q L J M O, .j35 F Q M G I L, .j35 F Q M G J O, .j35 F Q M I J K, .j35 F Q M I J O,
  .j35 F Q M I L M, .j44 F R J O G J, .j35 F R Q I J K, .j44 F S I L M Q, .j44 F S I L O Q, .j44 F S I L O R, .j44 F S J L O Q, .j44 F S J L O R,
  .j44 F S J M O R, .j44 F S L M O Q, .j44 F S L M O R, .j44 F S L Q O R, .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G J M Q, .j35 F S G J O R,
  .j35 F S G L O R, .j35 F S G L Q R, .j35 F S G M Q R, .j35 F S I G J M, .j35 F S I G J Q, .j35 F S I J L M, .j35 F S I J M Q, .j35 F S I M O R
]
private def sp60 : List (OrigSpec) := [
  .j35 F S I M Q R, .j35 F S L I L Q, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I O R, .j35 F S L M O R, .j35 F S M I O R, .j35 F S M L O Q,
  .j35 F S M L O R, .j35 F S Q I L M, .j35 F S Q L O R, .j35 F T G I L M, .j35 F T G I L S, .j35 F T G I M S, .j35 F T G J L M, .j35 F T I G L M,
  .j35 F T I J L M, .j35 F T I J L S, .j35 F T I J M S, .j35 F T I L M S, .j35 F T I L Q S, .j35 F T L I L S, .j35 F T L I Q S, .j35 F T L M Q R,
  .j35 F T M I M S, .j35 F T M L Q S, .j35 F T O I L M, .j35 F T Q I L M, .j35 F T S I L M, .j35 F T S M Q R, .j44 G O I L J L, .j44 G Q I L J O
]
private def sp61 : List (OrigSpec) := [
  .j44 G Q I L M O, .j44 G Q I M J L, .j44 G Q I M J O, .j44 G Q L M J O, .j35 G Q I J L M, .j35 G Q M J L O, .j44 G R J K M O, .j44 G S I L K R,
  .j44 G S I L O Q, .j44 G S I L O R, .j44 G S I M O R, .j44 G S J L O Q, .j44 G S J L O R, .j44 G S J M O R, .j44 G S J Q K R, .j44 G S L M I L,
  .j44 G S L M O R, .j44 G S L Q O R, .j35 G S I J L M, .j35 G S I J L Q, .j35 G S I J M Q, .j35 G S I J O R, .j35 G S I L M Q, .j35 G S I L Q R,
  .j35 G S I M O R, .j35 G S I M Q R, .j35 G S L I O Q, .j35 G S L I O R, .j35 G S L J O R, .j35 G S L M O R, .j35 G S M I L M, .j35 G S M I O R
]
private def sp62 : List (OrigSpec) := [
  .j35 G S M L O R, .j35 G S M L Q R, .j35 G S Q J O R, .j35 G S Q L O R, .j44 G T L M Q R, .j44 G T M S Q R, .j35 G T I J L M, .j35 G T I J L S,
  .j35 G T I J M S, .j35 G T I L M Q, .j35 G T I L M S, .j35 G T Q I L M, .j35 G T S I L M, .j35 G T S L Q R, .j35 G T S M Q R, .j44 I O L M J K,
  .j35 I O L J K L, .j35 I O L J K M, .j44 I Q K O L M, .j44 I Q L M J O, .j35 I Q L J K M, .j35 I Q M J L O, .j44 I R L O J K, .j44 I R L Q J K,
  .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R O Q J K, .j44 I S L Q J R, .j44 I S M O L M, .j44 I S O Q J R, .j44 I S O Q K R, .j35 I S L J K R
]
private def sp63 : List (OrigSpec) := [
  .j35 I S L J M Q, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S M J K R, .j35 I S M J O Q,
  .j35 I S M J O R, .j35 I S Q J O R, .j44 I T L O J K, .j44 I T L S J K, .j44 I T Q S K R, .j44 I T R S J K, .j35 I T L J Q S, .j35 I T Q J L M,
  .j35 I T S J L M, .j35 I T S J Q R, .j35 I T S M Q R, .j44 J R O Q M O, .j44 J S L M O R, .j44 J S L Q O R, .j44 J S M Q O R, .j44 J T L M O R,
  .j44 J T L M Q R, .j44 J T M S Q R, .j44 K R O Q M O, .j44 K S O Q Q R, .j44 K T L M R S, .j35 L S Q M O R, .j35 L T M O Q S, .j35 L T M O R S
]
private def sp64 : List (OrigSpec) := [
  .j35 L T Q M O R, .j35 L T S M O Q, .j35 L T S M O R, .j35 L T S M Q R, .j44 M S O Q Q R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.leaf sp31)))))) (.node (.node (.node (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35))) (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55)))) (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))) (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.node (.leaf sp63) (.leaf sp64)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E J K,N B E J,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k D A F,k D I S,k D I T,k B A O,k D E M,k A A J,k E D F,k A A O,k A A S,k B K O,k J S E,k D E J,k B S J,k F S J,k G A B,k G A F,k K B D,k B L B,k F T S,k F A G,k F O F,k F S I,k K A Q,k B S I,k J G O,k J R Q,k D J A,k D J E,k B M G,k F I B,k F I J,k G J F,k I D R,k I F B,k I F O,k I G D,k B M F,k D I Q,k J B E,k E Q K,k F M M,k F O B,k E L B,k E M G,k D A S,k E F S,k A F T,k B M S,k D F D,k J D T,k F J R,k E D A,k D O S,k J F R,k I G L,k G B D,k D I D]), ([N L M T,P R S T],[k A A A,k A A E,k A A I,k A A K,k A A Q,k K A L,k A A J,k E E M,k K A Q,k J S E]),
  ([N D I L,P E G J,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B F,k B K J,k D G E,k D M R,k A A J,k D S T,k E F D,k E F J,k E F Q,k A A O,k F A G,k F Q I,k I F D,k B K M,k G A F,k K B D,k G J G,k D E R,k B T B,k F T S,k D M M,k A L F,k B M G,k J B F,k J B G,k B M F,k B J Q,k D M I,k D E G,k E K M,k B J O,k G D M,k G S L,k I E T,k D F T,k E E Q,k D S B,k F T I,k I K D,k E G E,k G A D]), ([P E G J,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B F,k K B G,k A A J,k E F D,k E F Q,k A A O,k F O G,k F Q J,k G A F,k I I O,k J D J,k J R Q,k D E I,k E Q K,k F B J,k F I B,k G J S,k J B G,k J B I,k D A B,k K B E,k G B T]),
  ([P D I L,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B F,k K B I,k A A J,k E F J,k E F Q,k A A O,k B A J,k D R G,k B K M,k B S J,k F A I,k F O G,k G A F,k K B D,k B A I,k J S E,k F T S,k B S I,k G J I,k I I O,k J R Q,k K B E,k F O F,k D R O,k A R G,k B M G,k E Q K,k F B J,k F M M,k A R E,k F O B,k B M F,k A E B,k B T M,k E G E,k D B S,k E L B,k B M S,k F O I,k F T E,k G O Q,k D S Q,k I J M,k I O A,k J M T,k D F R,k B I O,k E J T,k B I M]), ([N I M Q,P I L M,P L M T,P A B D,P A E G,N J O R,P G J O,P J O Q,N D I M],[k A A D,k A A I,k B M G,k J M T,k I K E,k B M F,k D G Q,k E S A,k G D I,k D R B,k E T B]),
  ([P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B F,k K B I,k K B J,k A A J,k D S T,k E F J,k A A O,k B A J,k D D G,k D G E,k I F D,k B K M,k G A F,k K B D,k B A I,k B T B,k F T S,k D M M,k D E M,k D R O,k B M G,k I F B,k I F K,k B M F,k D S Q,k D F R,k E K M,k K B K,k G A D,k E G E,k E T S,k F S L,k G E J,k D L T,k D M K,k E J M,k J R I]), ([N G I L,P L M Q,N J O R,P G J O,P I L M,P L M T,N D I L],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k E D O,k B L Q,k D G E,k D L T,k D T K,k I F K,k D S T,k E D F,k E F Q,k B L B,k A F D,k D F R,k I F D,k B J F,k F D O,k B T B,k J B E,k E J K,k G B J,k D E E,k J O B,k E S I,k E B R,k J F M,k J F R,k G S J,k D K O,k D Q K,k E G O,k I F G,k D F G]),
  ([P L M Q,N J O R,P I L M,N D I L,P L M T,P G J O],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B M,k D G E,k D S T,k E D F,k B G M,k E S T,k F L B,k F Q K,k J R K,k A F D,k I F D,k B B Q,k D O E,k F D O,k B T B,k B D D,k J B E,k D E E,k F F F,k G R L,k J I O,k D Q K,k D L D,k I F G,k G B L,k D F G]), ([N J O R,P G J O,P I L M,N D I L,P L M T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B M G,k K B O,k E D O,k B L O,k B L Q,k D G E,k I F K,k D S T,k E F Q,k E G L,k B M F,k E G E,k B L B,k A F D,k D B M,k D F R,k I F D,k B J F,k F D R,k A F B,k B T B,k J B I,k A D I,k A B D,k E K M,k D E M,k I F B,k D S Q,k K B K,k F A E,k F S T,k J T T,k A E Q,k G G L,k D K E,k D M B,k E M O,k E J M,k J Q I,k J R E,k I J M,k D O B,k D G Q,k G E K]),
  ([P L M S,N I M Q,N D G S,N D I M,N E F J,N F J K,P A B D,N A G I,P I L M,N F G S,P G I L],[k A A D,k A A G,k A A I,k A A L,k A A M,k D M T,k J K B,k F S M,k D D O,k E G L,k D L D,k F T Q,k G B L,k D Q J,k D F G,k I J S,k I Q L,k D Q L,k K A I]), ([P J L M,P D F G,P A B D,N F J O,P F J L,P L M T],[k F K J,k J L O,k D F J,k E I D]),
  ([P G J O,N D I L,P L M T,P I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B M G,k K B Q,k B K J,k B L O,k B L Q,k D G E,k D M R,k I F K,k A A J,k D S T,k E D F,k E F Q,k B M F,k E F O,k A F D,k A F E,k D F R,k F R D,k F T K,k J Q D,k J Q T,k I F D,k B Q Q,k F D R,k I F A,k B D E,k D K O,k D O F,k B T B,k J B E,k J B I,k B A S,k B D D,k E J L,k E K A,k E K M,k D E E,k D E M,k D E R,k D L T,k D M B,k G R L,k E T B,k J R L,k D Q G,k E K E,k F F G,k J K F,k K B S,k D S M,k K A B,k I K Q,k I Q J,k K B R,k K A D,k B L R,k F S T,k F S Q,k D T D,k E G J,k F S K]), ([P G I L,P I M Q,P I L M,N D I L,P L M T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k B I A,k B L R,k E T B,k F L E,k F O S,k J R K,k K B T,k B G O,k B L O,k B L Q,k A A J,k D S T,k E F Q,k F S T,k A E L,k D F Q,k B A B,k B J E,k B M Q,k I F D,k E G E,k D D S,k J A Q,k B Q Q,k B T B,k F S K,k D E M,k E K B,k G D I,k E G J,k D G L,k F S Q,k I K T,k K A D,k D S M,k I K Q]),
  ([P A I L,P L Q S,P I L Q,P I L M,P L M Q],[k A A I,k A A L,k F A B,k B R J,k E T R,k B L O,k E G M,k J S L,k B S G]), ([P B D G,P M Q S,P L M Q,N L M O,P A B D,N A I L,P D G I],[k G E J,k E J L,k D M K,k J Q E])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N Q S T,P G J L,N D I L,N B I L,N E G J,N D I Q,P L M Q,N G L O,N A I L,P D G I,N E F J,P I L M,P J O S],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k F L B,k F T T,k B L Q,k A A J,k E G M,k D S T,k E F D,k E F Q,k J M O,k E G D,k B Q K,k I F D,k B O Q,k B S G,k B S I,k B T B,k D R L,k F R S,k K D D,k D L D,k J F O,k J F R,k D F R,k D F S,k D D B,k F L Q,k F L T,k B Q G,k E A O,k D R R,k G E L,k D O F,k F J I,k J K L,k D F B,k E I K]), ([N J L M,P J O R,P F G I,P D E F,P I L Q,P I L M,P L M Q,N D I L,N B I L,N G L O,P D G I,P D E G,P D E J],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k B L A,k B L Q,k D G E,k A A J,k J R T,k D S T,k E F Q,k A A O,k D S M,k E B R,k E E Q,k B Q L,k B K M,k I F D,k F T O,k G S J,k G S L,k J T I,k B T B,k D Q I,k D R L,k E K O,k I L D,k K A D,k K D B,k K D E,k F S A,k G A A,k D D L,k J F R,k K A E,k E S M,k I L F,k J I Q,k D F G,k D K O,k E G O]),
  ([P J O R,P L M Q,N D I L,P I L M,P L M T,P F G I,P I L Q,P D G I,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k B L S,k B K J,k G S O,k B L O,k B L Q,k D B R,k D G E,k D M R,k I F J,k A A J,k J R T,k D S T,k E D F,k E F D,k E F Q,k B M Q,k A F D,k B I E,k F T K,k B K M,k I F D,k B Q Q,k F D O,k E T Q,k F R R,k J T I,k B T B,k J B E,k J B G,k J B I,k A B I,k E K O,k D E E,k D E G,k D E M,k E M S,k F G I,k K D F,k B O R,k F T G,k I L K,k J O B,k E G J,k D G L,k D M F,k E A E,k F T L,k G D E,k G D M,k G R Q,k E S I,k E S M,k D F S,k J F O,k J I R,k I L J,k D L I,k D S A,k G D L,k I L B,k D F B,k J O S,k I F E,k D O L]), ([P L M Q,P F G I,P L M T,N D I L,P I L M,P I L Q,P D G I,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K B T,k K D G,k B K J,k G S O,k B L Q,k D G E,k D M R,k A A J,k D S T,k E D F,k E F D,k B J Q,k D R O,k E A J,k A F D,k F T K,k I F D,k B J O,k F D O,k B T B,k J B E,k J B G,k D E E,k D E G,k G R Q,k G S L,k I E T,k D O L,k E E Q,k D D I,k I F E,k E T L,k F R K,k J T Q,k A E F,k G D G,k E S I,k D O S,k J F O,k E R O,k D F B,k J I R,k G D L,k D L I]),
  ([P B D F,N D I S,N F M Q,N D I L,P D E G,N L M O,N A I L,P L M T,N G L O,N A I M,P D F I,P F G I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k D M M,k B K J,k G E M,k E G B,k D D T,k I E T,k A A J,k D S T,k E G L,k B K T,k D S B,k F T K,k I F D,k F T O,k B T B,k E G O,k E I L,k G D L,k G E I,k G G K,k D K S,k D L I,k D L M,k I J B,k J L Q,k J L R,k D M K,k E E Q,k G E J,k G S E,k D F R,k D F T,k D R L,k I J A,k J O R,k I R F,k D R R,k J M A,k K A I]), ([P G J L,N G M Q,P D F J,N D I S,P D E F,N D I L,P L M T,N L M O,P F G I,N G J O,P D F G,P D E G],[k A A I,k A A K,k A A L,k A A M,k A A Q,k B J D,k B J E,k G S M,k A A J,k D S T,k E G L,k B O Q,k D O F,k E A J,k I F D,k F F A,k G S I,k B T B,k J R E,k E A O,k E B R,k K A B,k G S J,k B K E,k I R G,k J R J,k D Q I,k B K D,k D F S,k I R B,k E J S,k K A I,k I J K,k D Q L]),
  ([P I M Q,N D I L,P L M T,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k B L R,k K B T,k K D A,k B K J,k G S O,k B L O,k B L Q,k D G E,k D M R,k A A J,k D S T,k E D F,k E F D,k E F Q,k E G L,k B G Q,k D L T,k D R B,k D T K,k B K T,k A F D,k F T K,k I F D,k B I E,k B I J,k K D I,k F D R,k B T B,k E G E,k J B E,k J B G,k E K K,k F A E,k F S E,k F T Q,k J T T,k D E E,k D E G,k A E Q,k D L E,k D Q A,k J G A,k J G B,k E K R,k F G J,k F F O,k J Q I,k J K R,k K D J,k D F B,k D F G,k I F E,k K D K,k D R K,k E A E,k E E Q,k I B B,k G R Q,k D O J,k D O K,k D O L,k F J K,k I R A,k J O M,k J O R,k F T J,k I R I,k J R D,k D G L,k D O M,k E K S,k I K F]), ([P D F G,P J L M,P G O R,N E F G,N D I S,P F G M,P F G L,P L M T,N D I M,N I M Q],[k A A A,k A A B,k A A K,k A A L,k A A M,k I R A,k F J K,k I J R,k B K J,k A A J,k E G L,k D O M,k J O R,k J R D,k F T J]),
  ([N G J L,P A B D,P L M T,N I M Q,P I L M,N D G O,P B D I,N G M O,N G L O,N D I J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k B M G,k B K J,k B L Q,k A F D,k E D F,k E F D,k E F I,k B M F,k E E Q,k F D R,k J S D,k E K M,k E T M,k F R M,k J T R,k J B E,k J B G,k D M F,k D R K,k E A E,k E K R,k D E E,k D E G,k G D M,k G R Q,k G R K,k D F T,k D O J,k D O K,k F J R,k K D M,k J F O,k D F B,k E I L,k G D L,k J L R,k D L I]), ([P D F I,P B D F,P A B D,P L M S,P I L M,N E G J,P F G J,N I M Q,P I M S,N D I S],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k E I F,k E I K,k E I L,k B K J,k B L Q,k A A J,k E G L,k A A O,k J I E,k B K T,k D R R,k F T O,k D R L,k J K K,k K A I,k E T T,k J M A,k G E I,k D L M]),
  ([N D F I,N D I S,N D I M,N I M Q,P A B D,P D G I,P I L M,P L M S,N E G J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k A O G,k B K J,k D L D,k A A J,k E G L,k A A O,k B K T,k E S J,k F R T,k F T O,k G B J,k D R L,k D F R,k I K B,k I Q B,k D R R,k K A I]), ([N D I S,N D F G,P A B D,P L M S,P I L M,N E G J,N I M Q,P I M S,P L M T,N D I M],[k A A D,k A A I,k A A L,k A A M,k A A Q,k D K M,k E F D,k D K O,k F Q L,k D L T,k K D R,k F J Q,k K D Q,k J F O,k D F B]),
  ([N D F G,P A B D,P L M T,P I L M,N I M Q,N E G J,P B D I,P J O R,P G J L],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k B M G,k D K M,k D E F,k A A J,k E F J,k E G L,k D D G,k D K O,k D R F,k B M F,k F Q M,k A K A,k B K M,k F R A,k B K R,k E K M,k D L T,k A E F,k J T G,k K A B,k K D S,k E K R,k J T S,k D R R,k I K B,k J I E,k D F R,k E R M,k G B J,k D O S,k E S J]), ([N I S T,N D I L,P L M T,P I L M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k B M G,k K B T,k K D L,k B K J,k A R J,k B L Q,k D G E,k D S T,k E D F,k E F D,k E F J,k E F Q,k E G L,k B M F,k B M O,k J T R,k D O A,k A F D,k I F D,k B K M,k B O A,k B R Q,k E B R,k E E Q,k F D R,k B T B,k B L I,k J B E,k J B G,k E K L,k J T S,k D E E,k D E G,k G S J,k G S L,k D Q L,k D R O,k I J S,k K D T,k A M B,k J F L,k D F G,k E G O,k E I B,k D T K,k J K B,k E T A,k D L D,k G B L]),
  ([P B D F,P D F I,P L M T,P A B D,P I L M,P D F G],[k A A I,k G B L,k E G O,k E T B,k D T K]), ([N F G I,P L M S,N D I M,N F G S,N I M Q,P A B D,N F J K,P I L M,P D E F,N D I S,P L M T,P F O R],[k A A D,k A A I,k B M D,k D T K,k B I I,k E T A,k F L D,k A Q K,k G R L,k K B R])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P L M S,N D I L,P L M T,P I L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k B M D,k K B T,k K D L,k K E A,k G S O,k B L O,k B L Q,k D G E,k D S T,k E D F,k E F D,k B M B,k B G Q,k A F D,k I F D,k I F I,k B I E,k B I J,k F D Q,k B T B,k J B E,k J B G,k E K L,k E K R,k D E E,k D E G,k I E S,k I E T,k D Q S,k D S B,k I K A,k I K D,k K D O,k G S L,k K D S,k A M E,k G S M,k I J R,k B D D,k D O F,k I Q T,k J K B,k D L D,k K E B,k D F G,k D F O,k K E D,k B D B,k K D K,k B I K]), ([N D I L,P I L M,P L M T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k B M G,k K B T,k K D L,k K E E,k B K J,k G S O,k B L O,k D G E,k D M Q,k A A J,k D S T,k E D F,k E F D,k B M F,k B G Q,k A F D,k J S D,k I F D,k B I E,k B I J,k F D R,k B T B,k J B E,k J B G,k E K M,k D E E,k D E G,k I E S,k I E T,k D Q S,k D S B,k I K A,k I K D,k K D O,k G S L,k D R O,k K A B,k K D T,k F L M,k J R E,k A M K,k D F R,k B D L,k E J M,k K B S,k G R L,k D Q G]),
  ([N B D F,P F J O,N B D L,N D L O,P B E F,N D G Q,N E J K,P I L M,P L M T,N F J K,N F I J],[k A A I,k A A M,k K E F,k D F G,k D F D,k E Q K,k I K R,k F J R,k D S Q,k D O S,k G O Q,k G B D,k D A F]), ([P B D F,P D F G,P L M T,P A B D,P I L M],[k A A I,k E I D,k K E B,k J L K,k D L D]),
  ([N D F I,N B D F,P D F G],[k A A D,k D F D,k A L R,k B B L,k G R O]), ([P G I L,N B D F,N E J K,P I L M,P L M T,N F J K,N F I J,N L M S,P L O R,P D F J,P A B D,P D E F],[k A A D,k A A K,k F L E,k J R K,k J R L,k K E F,k B G O,k A A J,k D F Q,k G R L,k A R G,k F T B,k E K B,k E K E,k D I D,k A R E,k D Q G,k I Q R,k E L B,k F K J,k K E G,k K A B,k D Q K]),
  ([P F J L,N F J O,N B D L,N E I L,N F G K,N G J O,N L M S,N L M O,P D F J,P L M T],[k A A K,k F K J,k A A J,k E E Q,k K A B,k D Q K,k E A J,k G K R,k I S S,k D G T]), ([N F J L,N E F K,N A D I,N B D I,P L M T,P D E J,N L M O],[k A A A,k A A B,k A A I,k A A L,k A A M,k E B R,k B K J,k E F J,k F I J,k F M J,k B K M,k B L B,k D J A,k D Q G,k G B T,k G J R,k B T T]),
  ([N F J O,N G I M,N I M Q,N B D L,N E I L,N F G K,P F J L,N L M S,N L M O,P D F J,P L M T],[k A A M,k K E L,k E D A,k J M T]), ([P D F G,P D E F,N L M S,P L M T,P I L M,P A B D,N I M Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A Q,k A J T,k B M G,k K E F,k K E I,k B L Q,k E D F,k E F D,k E F Q,k B M F,k A R G,k E K I,k E Q K,k K E J,k A R E,k A D M,k A K D,k F J M,k F J R,k E L B,k A D F,k F I B,k D O S,k E B G,k J F O,k J F R,k J B E,k J B I,k F F M,k D B K,k D B D,k K E K,k K E M,k D R B,k D T K,k F G F,k K E O,k J B D,k J I G,k D D B,k E E T,k G B I,k J F M,k D O F]),
  ([N B D F,P D E F,P I L M,P L M T,N D F G],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k D E T,k D F B,k B K J,k B L Q,k A A J,k E F D,k E F J,k E F Q,k F Q M,k J F O,k J G G,k B K M,k D R B,k E E A,k F J R,k F G A,k D F D,k G J L,k I S R,k F R M,k F R R,k J G M,k D I K,k D E I,k E E Q,k F K Q,k F I B,k G K O,k J B F,k D K I]), ([P F I J,N G J O,P D E G,N D F L,N L M O,P L M T],[k A A A,k A A B,k A A K,k A A L,k A A M,k B K J,k A A J,k E F J,k F R M,k B K M,k E E Q,k F R R,k G S E,k D R O]),
  ([N G J O,P D G J,N L M S,P L M T,N D F I,P D E G,N D F L,N L M O],[k A A I,k A A K,k K E S,k A A J,k D L A,k G R K,k B L B,k D R O,k D R K,k K A B,k F L M]), ([P D E F,N L M S,P L M T,P I L M,P A B D,N I M Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K E F,k K E Q,k B L O,k B L Q,k A A J,k E F D,k E F Q,k A R G,k E K I,k E Q K,k D K M,k K E R,k A R E,k F Q M,k A B B,k A E R,k A F L,k A F O,k E L B,k A Q F,k D R B,k E E A,k A B R,k D J L,k D J M,k A F T,k A G K,k J M J,k J M K,k J M L,k B E F,k D F R,k E J D,k E J F,k E J G,k E R R,k I Q I,k I S R,k D E I,k A D J,k F I B,k J B G,k J B I,k D B A,k K E T,k I G G,k I K M,k D I K,k D S Q,k G B E,k G O Q,k D A F]),
  ([N D E F,P I L M,P L M T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k B K J,k B L Q,k A E T,k D E B,k D E E,k A A J,k E D F,k E F D,k E F Q,k B G M,k F O O,k J B E,k E B G,k J F O,k F I B,k D F B,k D E I,k F Q B,k I S Q,k J D F,k E E Q,k F O S,k F I M,k D T K,k G S B,k G J K,k D J G]), ([P E G I,P E F G,N E F K,P B E G,P I L M,P L M T],[k A A I,k F D J,k K E F,k D T K,k E Q K,k F B J,k G B E,k G J M,k B T T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P G I L,N B D F,P I L M,P L M T],[k A A A,k A A D,k A A I,k A A Q,k E T B,k F L E,k F O S,k F Q M,k J R L,k K E F,k K F B,k B G M,k A E L,k D F Q,k F B J,k B A E,k B B Q,k G S A,k J E T,k D D R,k B A I,k B D D,k B T M,k J S E,k D F G,k E K E,k K E K,k I Q M]), ([P G J O,P E G I,P I L M,P L M T,N F I L,N E I L],[k A A I,k A A L,k A A M,k A A Q,k J B F,k J F M,k E D F,k D I K,k D O F,k J B E,k K F D]),
  ([N E G J,P D F G,P I L M,P E F I,N F G K,N J L M,N E F K,P E G I,P L M T,N G J O],[k A A G,k A A K,k A A L,k A A M,k A A Q,k B L A,k D R J,k B M G,k K E F,k K F B,k D I L,k D R O,k A A J,k E G L,k A A O,k B J D,k B M F,k A R G,k K F D,k K A B,k F T O,k F F M,k D O F,k D O J,k F M O,k D R L,k F J J,k F J F,k F J G,k K A E,k K A I,k F M L,k D R R,k E F G,k J I E,k F M T]), ([P B E G,P L O R,N B D I,P E G J,P G J L],[k A A A,k A A K,k A A L,k A A M,k G J S,k G K S,k A A J,k E F Q,k F B R,k I I B]),
  ([N B D F,P I L M,P L M T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B M G,k K E F,k K F B,k K F E,k B K J,k B L Q,k A A J,k E D F,k E F D,k E F Q,k E G L,k A A O,k B M F,k A R G,k E Q K,k F B J,k K E R,k A Q F,k D D Q,k D L T,k D R B,k E E A,k B K T,k A R E,k A J T,k K E J,k A M G,k A D R,k F T O,k A K Q,k G B G,k F J R,k F K Q,k D B M,k F I B,k D O S,k J F O,k J F R,k A K R,k A L T,k D I Q,k J B E,k J B G,k K F F,k K E M,k E E T,k F K J,k E E Q,k K F G,k K F I,k D A B,k A A R,k E M G,k G B D,k E L B,k D G T,k D I D,k D I F,k F F B,k F F S,k F G A,k E A G,k E A J,k K E L,k F G L,k F G M,k F M O,k K A E,k K A I,k F M L,k E A K,k E D J,k J D R,k F M T]), ([P I L M,P L M T],[k A A A,k A A B,k A A E,k A A I,k A A K,k K E F,k K F B,k K F J,k B L O,k B L Q,k A A J,k A R G,k F B J,k E G D,k A F L,k B S I,k D J L,k D J M,k J M K,k J M L,k B E F,k F A M,k G S F,k B T M,k E J F,k E J G,k I K O,k I Q D,k I Q G,k E G E,k K F A,k B M S]),
  ([P E G K,N D F M,P D E I,N B D I,P B D F,P A B D,P D E L,N F L M],[k A A K,k A A L,k A A M,k A A Q,k A F O,k A A J,k E F D,k A A O,k A K F,k K A J,k B K A,k I T A,k I T D,k F S D,k A K M,k D G G,k E I R,k A L I,k J L D,k A K O,k J A J]), ([P M Q R,P J O Q,N D F M,N B D J,P F I L,N F L T,P L M Q],[k A A A,k A A K,k A A L,k A A M,k A A J,k E F J,k E G L,k B K M,k J M F,k K B A,k I J D,k J M D,k D G Q,k J T A]),
  ([P D F L,P F I M,P B D F,P A B D,N E G J,N D F M,N B D J,P F I L,P L M Q,P D E J,P L Q S,P A D F],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A Q,k K B L,k A B B,k E I O,k E I Q,k E I R,k E I S,k G E G,k A A J,k B Q T,k E F J,k E F Q,k D R E,k D R G,k A A O,k B E F,k J K S,k B K M,k B Q R,k J L D,k J R Q,k J S B,k J S F,k E G K,k I E A,k F A F,k E T I,k J L A,k D S Q,k G I I,k K F M,k B M R,k J S G,k D J O,k J G Q,k J K T,k E G S,k E G J,k D K O,k J M E,k J I T,k J T I,k D R O]), ([N J O R,P F L Q,P A B D,P B D G,P J K R,P D I L,P B D F,P L M O,N E J O,N B D J],[k A A A,k A A G,k A A M,k A A Q,k D S R,k D S S,k D G Q,k D S Q,k A A O,k F T D,k K A M,k K A R,k K A T,k B G I,k B G J,k E J G,k I Q E,k J S F,k E S Q,k J K I,k G E D,k A M L,k I J J,k D K R,k F R G]),
  ([N E F G,P G L Q,P J K R,P G I L,P L Q S,N G L M],[k A A A,k A A D,k A A G,k D O I,k D O E,k F R G,k F Q O,k J S F]), ([N M Q R,P G I L,P A B D,P D E G,P J K R,P B D F,P B D G,P D I L,N D G I,P L M O,N E J O,N B D J,P D I M,N D F L,N E J M],[k A A A,k A A D,k A A G,k A A K,k A A Q,k A O A,k J S G,k D L R,k A A J,k A A O,k I I R,k F T D,k K A M,k K F Q,k J T A,k B I I,k B I G,k E J R,k I J G,k K F R,k A K A,k E I B,k J K D,k J K I,k J S F]),
  ([P I L S,P G I L,P B D F,P A B D,P L S T,P F I L],[k A A D,k F Q Q,k J L L,k D K M,k E I D]), ([P D I M,P B D F,N I L M,N B D I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A R I,k A F L,k A F O,k A A J,k B Q T,k E F J,k E F L,k E F Q,k E G L,k A A O,k D J K,k B K M,k J R Q,k B Q R,k F M S,k B R E,k F A F,k F E R,k F O E,k F Q G,k F S G,k K A M,k E E K,k B L E,k D J M,k D E Q,k G O G,k I D L,k I T T,k J F K,k A G O,k B T M,k D E I,k D B J,k G G T,k A L I,k K F L,k F I S,k B A I,k D E G,k D E M,k G R K,k D R G,k D R L,k K F O,k G T A,k G T D,k B B D,k D F R,k D S Q,k A G E,k A G G,k D K A,k K F S,k K B A,k K F T,k J T A,k D G Q,k K F Q,k I I T]),
  ([P B D F,N B D I,N I L M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A F L,k A F O,k D G D,k K G A,k A E R,k A A J,k B Q T,k E F D,k E F L,k E F Q,k E G L,k B G M,k A A O,k D J K,k A I B,k B T O,k D G G,k J R Q,k B Q R,k K A J,k F S D,k J T B,k B R E,k F T D,k K A M,k E D Q,k E E K,k B K A,k B E L,k F D G,k B K K,k G M I,k G S T,k J F I,k B E K,k I T A,k I T B,k F T O,k A G O,k E I R,k D E G,k D E M,k D G K,k D G M,k G R K,k G S Q,k D R L,k G S S,k D F R,k A G E,k A G G,k D K A,k I O S,k K F T,k B I G,k K B A,k E J R,k D S O,k I I S,k I J I,k K F R,k A K A,k E I B,k J K D,k J K I,k J S F]), ([P B D G,N G I M,N M Q R,P L Q R,P D F J,P D J M,P A B D,P G L S,P D G S,N B D I],[k A A L,k A A M,k E J R,k E K E,k A G G,k E G L,k G T G,k J R M,k E B T,k I J I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D E G,N A D G,P E F G,N F J K,N B E J,N G I M,P F J M,P G I L,P I L S,N D L M],[k B E Q,k F G E,k I T F,k I T G,k D I D,k D A F,k G A M]), ([N D I M,P I L S,P D E I,P G I L,P D E L,P E F G,N F J K,N D L M,N B D I,N M Q R,P M Q S,P L Q R,P D F J,P D J M,P D G S],[k A A D,k A A K,k A A Q,k B I I,k F O K,k B T O,k D G G,k A A J,k A A O,k B I G,k B B M,k D J F,k F O D,k F S S,k E A G,k K G D,k D F Q,k D F R,k E O S,k F L O,k D S O,k E B T,k G L I,k G L J,k K G E,k D A K,k A L A,k G A K,k B A F,k E O I]),
  ([P I L S,P F I L,N E I M,N F I M,P D E I,P G I L,P D E L,P E F G,N F J K,N D L M,N B D I,N M Q R,P M Q S,P L Q R,P D F J,P D J M,P D F I],[k A A K,k A A L,k A A M,k A A Q,k D S I,k I Q K,k A A J,k E D F,k A A O,k K G F,k E Q Q,k F M S,k A D J,k D Q A,k J B K,k F F J,k D A S]), ([P F I L,P E F G,N E L M,N M Q R,N L S T,P G I L,N F J K,N D L M,N B D I,P D F J,P D J M,P D F I,P J K R,P L Q S],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k A F O,k F J S,k J S G,k J S E,k D E Q,k A A J,k E B O,k E F D,k E G L,k A A O,k J S F,k F I M,k B K O,k B S D,k F O D,k B R T,k J D D,k J D F,k B Q Q,k B L F,k B S A,k D F B,k D E I,k E G J,k F I F,k F K B,k K G G,k J S R,k J T K,k E E S,k E A B,k I D F]),
  ([N D E G,P O Q S,P D E I,P G I L,P D E L,P E F G,N F J K,N D L M,N B D I,N M Q R,P I L S,P L Q R,P D F J,P D J M,P M Q S,N E I M,P D E S],[k A A G,k A A K,k A A L,k A A M,k A A Q,k A L B,k B S Q,k D E G,k E F D,k A A O,k K G F,k J B M,k F M S]), ([N I M O,P M Q S,P D F J,P A B D,P G L S,P I M Q,N G L M,N F G I,N E I M],[k A A D,k A A K,k A A L,k A A M,k D T O,k D T I,k E D F,k F L I,k B L E,k J B K,k D F Q,k D E E,k E J R,k G R L,k G T M,k D Q I]),
  ([P L Q R,P D I S,P D J M,N M Q R,P D E I,P G I L,P D E L,P E F G,N F J K,N D L M,N B D I,P I L S,P D F J,P G L S,P I M Q,N G L M,N F G I,N L S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k A L L,k B D S,k B B M,k F S O,k B Q T,k E G L,k A A O,k B B O,k D T S,k B R T,k B Q R,k B S D,k I D L,k J S B,k B S A,k E A L,k B T M,k E G J,k E G M,k F I F,k K G J,k K G K,k I D D,k F M R,k F S R,k B A I,k K G F,k D E M,k A Q J,k I Q Q,k G T E,k D S O]), ([P E F G,P G I L,P L Q S,N G L M,P J K R,P D J M,N M Q R,N D L M,N B D I,N L S T,P D I L,N E L M,P D F I,N B D F,N E L O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k J S G,k D E Q,k A A J,k E D F,k E F D,k E F Q,k A A O,k J D D,k J D F,k F O D,k K A J,k B D D,k D E I,k B F T,k D F G,k K G I,k B B R,k E B J,k B B T,k E A O,k E A R,k A R M,k B L Q,k K G L,k E A Q,k E B I,k E Q L,k F I D,k F L F,k A D J,k I T J,k D B L,k D A S,k E Q B,k G R L,k G T M,k D Q I]),
  ([N I L S,P F G J,N F I M,N O R T,P O Q S],[k A A A,k A A G,k A A L,k A A M,k A A Q,k B S Q,k E F J,k A A O,k B K M,k J T B,k J S T,k J F T,k E E T]), ([P G I L,N M Q R,N B D I,P D F I,N O R T,N L S T,P J K R,P L Q S,N G L M,P D J M,N D L M,P D I L,N E L M,N B D F,N E L O],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k K G M,k J S G,k A A J,k B Q T,k E F D,k E F Q,k E G L,k A A O,k D E A,k D O E,k D O F,k D O I,k J D F,k B Q R,k B S D,k F O D,k K A J,k A L S,k F Q O,k B B R,k B O L,k B Q Q,k B K A,k A G G,k J S F,k D F R,k B R T,k B S A,k E G J,k E G M,k F K B,k K G O,k E O L,k F F J,k F J B,k A D F,k D Q A,k I T A,k I T B,k F M R,k D B A,k F G E,k A T T,k D I J,k D R L,k G A L,k F L O,k D A F,k D S O,k G L I]),
  ([N J M Q,N A D F,N D F G,N E J K,N F I M,N E F I,N B D I,N D I M,N M Q R],[k A A Q,k D S O,k E E S,k G L I,k I S T,k D A F,k D I K,k G A L]), ([N D F J,N I L Q,N B D I,P M Q S,P D E J,N G I L,N E G K,N F I M,N D I M,N M Q R,P I L S,P D E F,N I L M],[k A A I,k A A K,k A A L,k A A M,k A A Q,k D K D,k K G B,k A A J,k E F Q,k B A I,k A A O,k A G E,k D F F,k D F G,k D F I,k D F R,k J F R,k F S F,k A L T,k E O L,k F F J,k K G R,k F I K,k F L O,k D J B,k D R L,k G B S,k G J Q,k D A B]),
  ([N F J M,N E F G,N D I J,N B D I],[k A A K,k A A L,k A A M,k A A Q,k D G A,k A A J,k E F D,k A A O,k F T O,k D Q I,k J G E,k G J R,k D G T]), ([N D F J,P D E F,P M Q S,N G I L,N F I M,N D I M,N M Q R,P I L S,N B D I,N I L M,N F I O],[k A A I,k A A L,k A A M,k A A Q,k B M E,k K G B,k B Q T,k E F D,k E F Q,k A A O,k B R L,k D F F,k D F G,k B Q R,k K A J,k J F R,k E E K,k B K A,k E O L,k F F J,k F J S,k A D F,k I T A,k I T B,k K G S,k D B D]),
  ([N E F G,P M Q S,N B D I,N D I M,N M Q R,P I L S,N I L M,N F I M,N G I L,N F I O],[k A A A,k A A K,k A A L,k A A M,k A A Q,k D G G,k D E A,k A A J,k B Q T,k D O F,k A A O,k K I A,k B Q R,k F A D,k A K J,k E E K,k I B E,k I B J,k I B O,k K G T,k F K K,k G G R,k I A T,k E E S,k D D B,k I B F,k J F B,k K G R,k E R K]), ([N J M Q,P D E J,N M Q R,N B D I,N D I M,N G M O,N F J K,N D L M,P D F G,P E F J,P M Q S,N A I M],[k A A L,k A A M,k A A Q,k D S O,k E B T,k E E S,k E D F,k G G Q,k G L J,k I A T,k I B F,k D A K,k D A S,k D J G,k J B A,k G A K,k G G O,k F G R,k E A S])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D E J,P E F G,P M Q S,P D G J,N M Q R,N B D I,N D I M,N G M O,N F J K,N D L M,P D F G,P E F J,N A I M],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k D G I,k K I D,k A Q A,k A A J,k E D F,k E F D,k A A O,k F I K,k F L O,k F L I,k B J S,k B G R,k B I Q,k B K K,k I B O,k F T O,k E A G,k J B R,k G R Q,k D E E]), ([P J M Q,N F G K,N B D I,N D I J,N D E J,N A D E,P D G J,P M Q S,P D F J],[k A A K,k A A Q,k D B E,k F L O,k F K K,k A A J,k A A O,k F Q F,k D J R,k E A G,k G B R,k G J O,k D A I]),
  ([P M Q S,N D I M,N B D I,N M Q R,P I L S,N I L M,N A I M,N F I M,N G I L,N F I O],[k A A A,k A A K,k A A L,k A A M,k A A Q,k A I B,k D G G,k A R F,k K G B,k D K A,k D T J,k K I B,k A A J,k B Q T,k E D F,k E F D,k A A O,k A G E,k G J M,k B E D,k B Q R,k F Q E,k K A J,k D F R,k E B D,k E E K,k D E K,k B K A,k B K K,k G M I,k I B O,k I T O,k F T O,k A G O,k B D D,k D F B,k D G M,k D F G,k D I D,k A Q O,k F M F,k K I E,k A K R,k D E M,k I T M,k E O I,k K I F,k E B T,k E E S,k G L J,k I B F,k D A K,k D J G,k G A K]), ([P Q S T,N L S T,P L Q S],[k B S A,k B S B]),
  ([N D I M,N M Q R,N B D I,P I L S,N I L M,P M Q S,N F I M,N G I L,N F I O],[k A A K,k A A Q,k D G G,k K I G,k A A J,k A A O,k F A D]), ([N J M Q,P F G I,N B D I,N F J K,N D L M,P D F G,P D E F,N M Q R],[k A A Q,k E B T,k E E S,k I B T,k I D F,k D I D,k D O F,k G J M]),
  ([N L S T,N B D I,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k D G D,k K G B,k A A J,k B Q T,k E D F,k E F D,k E F L,k E F Q,k E G L,k B G M,k A A O,k J R Q,k B Q R,k B S F,k B R E,k B R G,k F E R,k F O E,k F Q G,k F S G,k F T D,k K A M,k K A T,k E D Q,k E E K,k B Q Q,k K B A,k B R F,k D E Q,k K I I,k B R D,k B K K,k G O G,k I D L,k I T T,k J F K,k F I M,k E G J,k E G M,k B R B,k F T O,k A G O,k D E I,k D F D,k E E O,k D G M,k J S G,k J S J,k K G Q,k F I F,k F K B,k F K E,k D K A,k D T J,k E E F,k A G E,k K I J,k D F R,k E Q Q,k F M R,k A D J,k A D M,k J B K,k J G A,k J G B,k D A S,k D B G,k D B K,k K I K,k F K K,k F L O,k K G T,k E A G,k G R Q]), ([P M Q S,P J M Q,N B D I,N D I J,N B D F,P D I L,P L S T,P D E I,P D F I],[k A A I,k A A K,k A A L,k A A M,k A A Q,k D G A,k A A J,k E D F,k E F Q,k A A O,k J S R,k F T O,k E Q M,k F I E,k F J T,k A D J,k A D M,k J B E,k J B I,k J F R,k D B D,k D B K,k F I K,k F K K,k D J B,k D Q I,k G B T,k G J R,k B T T]),
  ([P I L S,N B E F,N D I J,P J M Q,N I L Q,P D I L,P L S T,P D E I],[k A A I,k A A K,k A A L,k A A M,k A A Q,k E Q M,k F I E,k A A J,k E D F,k A A O,k D B O,k J D Q,k J B E,k F T O,k B T T,k D J B,k G B T]), ([N E F K,N F J R,N D I J,P D I L,N E L Q,P Q S T,P L Q S,N B D I,P J M Q,P E F M,N G L M,P E F G,P E F J],[k A A A,k A A D,k A A G,k A A K,k A A Q,k F M Q,k D G A,k A S L,k G J R,k D E E,k A A J,k A A O,k D E G,k B T T,k D I E,k G R L,k G R Q,k G T J,k F T O,k B E T,k A G G,k F M E,k E A G,k J S F,k D F R,k F G L,k I M E,k D I K,k E Q T,k A E D,k G E B,k G B T,k J D M,k D J B]),
  ([N F J M,P J M Q,N E L Q,N B D I,N E I J,P D I L,N D L M,P L Q S,P Q S T,N G L M,P L S T],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k K B L,k F M Q,k D E I,k A A J,k B Q T,k E D F,k E F D,k B G M,k A A O,k B Q S,k B Q R,k K A J,k E D R,k E D Q,k E E K,k E G K,k B F T,k B K Q,k B K K,k I D L,k B L G,k F T O,k B T M,k K G T,k B F G,k D J R,k D Q I,k J G E,k B F F,k G J R,k D I G,k K I O,k J S S,k J T B,k B F J,k K I Q,k I T I,k J B K,k I L M,k E L F,k E R A,k G L L,k A E D,k D A D,k G D A,k G E B,k D A I,k D I K,k G J T,k J E F,k E A G]), ([N B E F,N I M O,P I M Q,N E F J,N F I J],[k A A K,k A A L,k A A M,k D I D,k D I A,k D E D,k E F Q,k F F K,k J G B]),
  ([P F J K,N B E G,P J O Q,N J O R,P B E F,N F L Q,N F M O,N D L M,P L Q S,P Q S T,P A B D,P D F I,P I M Q,N I M O],[k A A D,k A A L,k A A M,k A A Q,k A I I,k B M Q,k E D O,k B O M,k E F D,k E F Q,k D J G,k B Q Q,k B L E,k J G B,k J I T,k B O K,k E O M,k F K A,k I L R,k D K I,k I D J,k E L F,k E R A,k G L K,k G L Q,k J A J,k E E S,k D A B,k G B S,k G E A,k D J B,k J D K]), ([N B E G,P J M Q,N F L Q,P B E F,N F M O,P D I L,N D L M,P L Q S,P Q S T,P A B D,P F J M,N B D F,N J O R,P D F I,N I M O],[k A A A,k A A B,k A A L,k A A M,k A A Q,k J I M,k F J M,k E F D,k B Q B,k B Q Q,k J J A,k J I A,k E E J,k B L G,k I D L,k K I T,k D F G,k I L T,k E L F,k E R A,k G L K,k A E D,k J A J,k D A B,k G B T,k G E A,k D J B,k J D K]),
  ([P J M Q,N B D F,N G L M,P L Q S,N B D I,P D I L,N D L M,N F I J,P L S T,N E I J,P D F L,P D E L],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k D F D,k D E I,k A A J,k B Q T,k E F J,k B G M,k A A O,k B Q S,k B K M,k B Q R,k B S F,k E D R,k E D Q,k E E K,k B Q Q,k B K Q,k B K K,k I D L,k B L G,k F T O,k B T M,k K I M,k E G J,k F I Q,k F K S,k F M Q,k K I R,k J E B,k J I B,k F J T,k J T A,k J T B,k D G G,k K I S,k A O D,k F K T,k K J A,k G J S,k D R G,k D R L,k J S F,k J I S,k B D E,k D O F,k B D D,k D F G,k G T M,k I L T,k F M D,k E L E,k J G R,k G K Q]), ([P D L Q,P B E G,N J M Q,N D L M,N F J K,P D E F,N M Q R,N A D F,N B D I,P B E F,N E J K,P D G L,P L Q S,P Q S T],[k A A D,k D S O,k E R A,k F B T,k A E A,k G L M,k D A F,k G A L,k G A M,k K I K,k D O E])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D G I,P F J O,P D F J,N A L M,P A B D,P L S T,P D G L],[k A A D,k A A K,k A A Q,k D B L,k D F Q,k A A J,k A A O,k E Q D,k G I A,k J Q M,k I E O]), ([N D L Q,P D G I,N J M Q,N D L M,N F J K,P D E F,N B D F,N I M O,P I M Q,N B D I,P D F I],[k A A G,k A A L,k A A M,k I M B,k D G G,k I L R,k E F D,k D T O,k F M T,k J G A,k K I K,k D F B]),
  ([P Q S T,P I M Q,N D L M,P B E F,N J M Q,N F J K,N B D I,N E J K,P D G L,P L Q S,N B D F,N I M O,N F M O,P D F I,N A L M,P L S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k A E S,k D F G,k B M Q,k D G G,k D G E,k A A J,k D S K,k B Q D,k F M T,k F O A,k F M Q,k B O I,k E B T,k E E S,k K A E,k I D L,k G I M,k I B T,k B T M,k D Q F,k D Q K,k J S F,k K J E,k K J F,k E L E,k K J D,k G L K,k G L Q,k D I K,k D K I,k J A I]), ([P I M Q,N I M O,N D L M,P B E F,P L S T,N E J K,P D F I,N J M Q,N F J K,N B D I,P D G L,P L Q S,N B D F,N F M O,N A L M],[k A A A,k A A G,k A A L,k B M Q,k D G G,k K J G,k D S K,k B Q D,k F M T,k E F T,k B O I,k D S O,k E Q Q,k F K B,k I R M,k I D L,k D Q A,k B T M,k G B D,k E L G,k D A F,k G L M]),
  ([P I L S,P G J M,P B E F,N I L M,N B D I,P D G I],[k A A A,k A A K,k A A L,k A A M,k A A Q,k K G B,k K I L,k A A J,k E F Q,k B I R,k A A O,k F L G,k J R Q,k D T J,k F S G,k G J M,k J F K,k D O F,k D F D,k J F B,k F J T]), ([P I L S,P D G L,N I L M,N B D I,P B E F],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k D G D,k K G B,k K I L,k A A J,k B Q T,k E F D,k E F Q,k B G M,k A A O,k A R M,k E Q M,k J R Q,k B Q R,k K A J,k A R L,k F O E,k F Q G,k F S G,k E D Q,k E E K,k B K A,k B K K,k I D L,k I T T,k J F K,k F T O,k B T M,k D E I,k D F D,k E L G,k F I E,k F J T,k A G K,k I T L,k D O R,k D F Q,k G B D,k K J J,k D A B,k D R L,k G J S]),
  ([N G J M,N E G K,N D I J,P L Q R,N J O R,P D I L,P D F J,P F J O,N F M Q,N E F M,N B D I],[k A A G,k A A K,k A A M,k A A Q,k D Q R,k D G A,k A A J,k A A O,k F T Q,k F T O,k D R M,k B J K,k G J S,k E E T,k D A B,k I M A,k J D L,k E Q T,k D J E,k A E D,k G B T]), ([P A B E,P G J M,N D L M,N A D F,P B E G,P B E F,N A D G],[k A A Q,k G A L,k G A M,k I D F,k D O F]),
  ([N B D L,P L Q R,N F M Q,N G L Q,P D F J,N E M O,N D L M,N E J K,P B E F,N J O R,N A L M,P D G J,P D I L,N B D I,N F M O,N F J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k D G R,k G L K,k G L A,k D S K,k D S T,k E F D,k A A O,k B G A,k D Q R,k A G O,k B B G,k J A J,k B Q E,k B O J,k D E G,k B Q F,k D G O,k I D L,k A Q O,k G J R,k F M G,k D Q I,k D Q K,k G I M,k G L O,k K J L,k D A K,k G I Q,k G L Q,k I D B,k D K I,k D I K,k K J M,k D A F,k G L M,k B B D,k D S Q,k J G T,k J I T,k G I G,k D J G]), ([N I O R,N I M O,P G J O,N B D I,P B E F,N A L M,P A E F,N G I O,N F I O],[k A A Q,k D T R,k D Q D,k G J M,k G I S,k D O F,k J F T]),
  ([N F J K,P B E F,N B D I,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k K B L,k D G D,k K G B,k K I L,k B D S,k B K J,k A A J,k E B O,k B Q T,k A A O,k A E S,k D F G,k B D T,k D F E,k A R B,k B K O,k J R Q,k B Q R,k A K J,k A K D,k A M R,k F A F,k F E R,k F O E,k F T D,k K A M,k E B D,k E B M,k A L M,k F G S,k B K K,k G O G,k I D E,k I D L,k K J B,k F T O,k A G O,k B T M,k G J R,k D G M,k D D B,k D Q F,k D Q I,k A L O,k A O M,k J S J,k G I M,k G T M,k F I S,k F K T,k A D D,k K J K,k B M L,k J S Q,k J T A,k J T B,k J S F,k E F F,k D G Q,k D Q K,k D G G,k K J I,k F M D,k A O O,k K J E,k J S G,k A G G,k A Q I,k F L A,k D F R,k F M F,k K J O,k E L E,k E L G,k I L S,k I M A,k I M D,k I R L,k D S Q,k E E T,k B J I,k K J Q,k G I Q,k I R O,k G O K,k G O M,k J E K,k D A F,k D B A,k K J M,k I D B,k D I K]), ([P E G K,N E F I,P D F I,P L M O,P A B D,P L S T,P B E F,N F M O],[k A A A,k A A K,k A A L,k A A M,k A A Q,k A A J,k E D F,k E D L,k E F D,k E F J,k A A O,k B F S,k J A B,k J A J,k F O E,k K A M,k B L M,k F K F,k G L K,k I D I,k B O E,k E L F,k E L G,k D O Q,k D Q E,k I L S,k I R K,k J S J,k E E M,k E E O,k J S O,k J T L,k G A E]),
  ([N B E G,P D F M,N J O R,N J M Q,N D F J,N A D F,N A L M,P B E F,N D L M,N E G K],[k A A G,k A A K,k A A M,k A A Q,k D A B,k D E G,k A A J,k D I K,k A A O,k G B S,k G I D,k I D B,k F K T,k D J E,k E E S,k J A I,k F L A,k E E T,k J D L]), ([P B E F,N B D I,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D G D,k K G B,k K I L,k K J R,k J R R,k A A J,k B Q T,k E D F,k E F D,k E F J,k E F Q,k A A O,k B D D,k B F Q,k B K M,k J F R,k J R Q,k B Q R,k K A J,k B D E,k B D O,k F A F,k F E R,k F O E,k F Q G,k F S G,k F T D,k K A M,k E E K,k B K A,k D E Q,k D F K,k I D J,k I T T,k J F K,k I D G,k A M I,k B T G,k D E I,k D F D,k K J B,k K J K,k F J S,k J T A,k J T B,k D G G,k J G A,k A L I,k A O D,k G I L,k G O A,k F I S,k F K T,k K J S,k B A I,k K J T,k G A L,k G J Q,k D A F,k D R G,k D R O,k J S F,k J S J,k F K R,k J I T,k D S Q,k B B D,k G O M,k G L M,k E L E,k E L G,k I L S,k I R O,k D Q D]),
  ([N A B E,N E G J,N B D I,N I L M,N E J K],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K I L,k K K A,k D A F,k B A O,k A A J,k D S K,k E D F,k D R E,k D R G,k A A O,k B T T,k D A E,k D E J,k B K O,k J R Q,k B K L,k J S J,k J B E,k F O E,k K A M,k F T O,k F D T,k I D L,k F D S,k J B R,k J S Q,k J T A,k B T M,k J S F,k G L M,k E D I,k E L E,k E L G,k J E O,k I L O,k G O M,k J E M,k I R O]), ([P B E J,N D L Q,P E F J,P G J O,N A L M,P D I L,P L S T,N J M Q,N E M O,P A B E,N D I J],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k G I F,k G B T,k D T F,k E D F,k B B D,k D S O,k E Q M,k B Q D,k D S Q,k J T D,k J B R,k I M F,k J M T,k D E E,k D B M,k G R L,k G I O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P B D L,P G J O,P E F J,N E G M,P D E J,P L S T,P A B G,N G L M,N A L M,P D I L,N J M Q,N E M O,P A B E,N D I J,P A B D,P L Q S],[k A A K,k A A M,k A A Q,k E L F,k A A J,k A A O,k K K D,k D J D,k G T K,k A G J,k E M Q,k J Q L,k J Q M,k D J E,k J A T,k I L Q,k E D A]), ([N B E J,P G J O,N E G M,N D L M,P E F J,N J M Q,P D J M,N B D L,N G L M,P D E J],[k A A G,k A A K,k A A M,k A A Q,k D J D,k A A J,k A A O,k G T K,k A G K,k D F R,k A Q O,k F L S,k F M F,k D J E,k J A T,k D J S,k E D A,k G L O,k J D O,k E B T,k F M G]),
  ([P G J O,P E F J,P D I L,N J M Q,P L M R,N A L M,P L S T,P A B E,N E G M,N D L M,P D J M,N G L M,P D E J,P A B G,P A B D,P L Q S],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A Q,k A L O,k A A J,k B Q T,k A A O,k B Q R,k F I S,k E E K,k B A M,k I D L,k B A L,k K K E,k D R G,k K K F,k G B T,k K K D,k A E D,k E Q L,k E Q T,k J S F]), ([P B E G,N B D I,N I L M],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k D G D,k K G B,k K I L,k K K A,k A A J,k B Q T,k E D F,k E F D,k E F J,k E F Q,k B G M,k A A O,k A I J,k B K M,k J R Q,k B Q R,k K A J,k B R G,k F A F,k F E R,k F O E,k F Q G,k F S G,k F T D,k K A M,k E D Q,k E E K,k B K A,k D E Q,k D F K,k B K K,k G O G,k I D L,k I T T,k J F K,k G O E,k G O F,k F T O,k A G O,k B T M,k G J S,k K J B,k B A I,k B D D,k D G M,k D D G,k D R L,k D E M,k K K B,k D I D,k A B S,k G I E,k G I J,k K K G,k D K I,k J A O,k J T A,k D E E,k E Q M,k G R L,k G B E,k F L G,k D R A]),
  ([P I L S,N B E F,N I L M,P E G J,P L S T,P D F I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k F J T,k A A J,k B Q T,k E D F,k E F D,k E F J,k E F Q,k A A O,k E B E,k J F O,k J F Q,k J F R,k B Q R,k K A J,k F O E,k F Q G,k D G T,k E B D,k E B M,k B F T,k B K K,k I D L,k I T T,k F T O,k D E I,k F I E,k I T J,k I T K,k D E E,k E A G,k G R Q]), ([P D E F,P F G M,N I M O,N D L M,N B E F,P E F I],[k A A L,k A A M,k I B R,k I B S,k E F D,k D G T,k J G A]),
  ([N G J O,N B E F,N D L M,N E I J,N A L M,N E L O,P L Q S,P E F I,P D E L,N G M O,N B D I,N I L S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k D G F,k F O M,k A E R,k D E I,k A A J,k E E T,k E F D,k E F J,k E F Q,k A A O,k D F D,k B J S,k B J T,k B K M,k J T B,k A M R,k B O J,k J S T,k J T A,k B L D,k B L E,k D G G,k G I T,k I D L,k E G M,k B J Q,k D M I,k E A J,k A L I,k A R D,k A R E,k F I Q,k K I I,k B J O,k G J T,k A L Q,k A Q O,k J R Q,k D J I,k D J J,k A Q T,k B R G,k K K K,k K J B,k D E A,k D E D,k G D Q,k I T R,k I T S,k J B J,k J B Q,k J E D,k E E S,k D A I,k G I K,k D J S,k B R I,k A B Q,k G B R,k G D A,k G I F,k A E D,k D J E,k E Q T,k I L Q]), ([N D E F,P L S T,P L Q S,N D L M,N B D I,N F M O,P E G J,P G J O,N I L S,N A D E,N E L O,N E L M],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A Q,k K B L,k B M L,k D A Q,k D A R,k D A S,k D B F,k B S R,k A A J,k E F Q,k A A O,k J D B,k F Q A,k J D E,k J D F,k D J G,k D T T,k B Q E,k D B B,k J S F,k J S J,k J S Q,k E A I,k F I O,k E D I,k I D B,k J E G,k G A K,k E D A,k D A K,k B F E,k G O O,k G L O,k E L E,k E L G,k I L O,k I R O,k J E M]),
  ([N B D I,N I L M],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k K G B,k K I L,k K K A,k K K I,k A A J,k B Q T,k E F Q,k B G M,k A A O,k A F A,k D I K,k J R Q,k B Q R,k D F R,k B R G,k F A F,k F E R,k F O E,k F Q G,k F S G,k K A M,k E D Q,k E E K,k B R F,k D E Q,k B K K,k G O G,k I T T,k J F K,k F I M,k F T O,k A G O,k D E I,k D F D,k D I A,k D G M,k K K J,k A Q O,k J T B,k F M F,k D G G,k K K L,k A O D,k B J I,k J B L,k F K T,k I D B,k G I K,k K K M,k A J T,k K K K,k A M J]), ([N B E F,N J O R,N I M O,P D E F,N A L M,P B D I,N D L M,N F I J],[k A A A,k A A L,k A A M,k A A Q,k D I A,k E B B,k E D F,k E F J,k E F Q,k A A O,k I B S,k B L E,k B L L,k B Q E,k J G B,k B O I,k B F T,k D I D,k G I T,k I D A,k I B T,k G D O,k B T T,k B F J,k A A R,k B F M,k G I B,k D I I,k I F L]),
  ([N F J O,P E F G,P L Q S,N A L M,P B D I,P D E F,P G J O,P B E F,N I L S],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k F F D,k B M L,k A A J,k E D A,k E F J,k A A O,k D T T,k J M Q,k B K M,k J T B,k J S F,k F D D,k J T A,k D T O,k D Q K,k G K D,k G R L,k A J R,k G I O,k A J Q,k D B M,k A G R,k I M F,k F B S]), ([P J O Q,N D L Q,P L Q R,P D F I,P E F I,P D E F,P A E F,N F J K,P L S T,P G J O,P F J O,N I L Q,N F G M],[k A A A,k A A G,k A A K,k A A Q,k K B L,k I M F,k B E S,k I M A,k J I D,k A A J,k A Q M,k D M D,k B K O,k D F G,k E R K,k G D S,k A Q L,k E I E,k J S Q,k J T A,k E O B,k B T B,k B T Q,k D T B,k G R F,k I O I]),
  ([N D L Q,P E F G,P D E F,N A L M,N I L S,P E K R,P G O Q,P B D I,P I O Q,P L Q R,N B L M,P D E J,P L S T,P A E F,N G L M,P E F I,N F J K,P G J O,P F J O,N I L Q,N F G M,P D E I],[k A A G,k A A K,k A A M,k A A Q,k A K F,k A A J,k A A O,k K K S,k J T B,k D S Q,k K A A,k I F O,k B B E,k B J K,k G I B,k G T K,k B T B,k G A I,k F B A,k G M S,k J Q M,k D B M,k I E L,k G E Q,k E O B,k G R D,k G R E,k I O F,k I O G,k J O I,k J Q K,k E R G,k I E D,k D T O,k G I O]), ([P E F I,N I L S,P D E F,N A L M,P B D I,N B L M,N G L M,P G J O,P D E I,N D L M,P L Q S,P B E F],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A Q,k K B L,k I B S,k B M L,k A A J,k E D F,k E F Q,k A A O,k J T B,k K A J,k B E O,k J F T,k J G B,k B F T,k B E M,k E B K,k D O F,k D T T,k E A B,k G O D,k G M T,k K K R,k J S F,k J S Q,k J T K,k A T G,k B D R,k B F E,k D T B,k D E M,k E A T,k G O B,k D D B,k K K T,k A R K,k F B S,k G Q T,k A G R]),
  ([P D L Q,N I L S,P G J M,P L Q S,P B D I,N D L M],[k A A A,k A A G,k A A K,k A A Q,k B M L,k I O T,k A G T,k E L F,k F B S,k B S S,k J S F,k I D B,k D R G]), ([N J K R,N I M O,P B D I,N D L M,P G J O,N A L M],[k A A K,k A A Q,k D M D,k D R G,k A A O,k I G A,k J O E,k G I B,k B J I,k B S S,k I D B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D G J,P L S T,P B D I,P I O Q,N B L M,P E K R,P G J O,N F I J,P L Q S,P D F L,P F I M,N A B D,N D M O,P A E F,N D L Q],[k A A G,k A A K,k A A M,k A A Q,k A Q R,k B T R,k I M F,k B T A,k B T B,k A A J,k A A O,k A R A,k A I E,k D S Q,k I O L,k B J I,k G M S,k G A I,k D O F,k I D F,k B T F,k F A O,k G M Q,k J L D,k D B J,k I D M,k I E A,k J L B,k G E O,k I O G,k E O B,k G R E]), ([N A B D,N E F I,N B L M,N A L M,P B D I,P G J O,P L Q S,N I L S,N G L M,N F L M,N D L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k K B L,k B M L,k F B E,k B S S,k B T A,k B T B,k B T E,k A A J,k B Q T,k D S T,k A A O,k I E Q,k B Q R,k F I S,k J T B,k J T A,k E E K,k B B F,k B L E,k D Q A,k I F Q,k K L D,k J F K,k G T B,k G T L,k B J K,k A I A,k J S F,k J S J,k J S Q,k D D A,k I D B,k K L B,k F D A,k D T B,k D R I,k I O I,k J T K,k K L E,k A Q M,k B T K,k D B M,k A Q L,k F B A,k B T Q,k J Q M,k I E M,k G E Q,k E O B,k G R E,k G R F,k I O G,k D S Q,k J Q K,k I E D,k G I O,k B D A,k G I R,k D O F,k A M A,k A F R,k F A O,k G M Q,k J L B,k I D M]),
  ([N E F G,N J O R,P J O Q,P A B D,N F I J,P B D G,P F I L,P L Q R,P G J O,P G I L,P J K R,P L Q S,N G L M],[k A A G,k A A Q,k K F R,k D O F,k J I T,k E S Q,k A E K,k G E D,k G D E,k I J J,k D G Q]), ([N I L S,P G J O,N I L M,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k K K O,k A A J,k B Q T,k E F J,k E F Q,k A A O,k A F D,k A F E,k B K M,k J R Q,k B Q R,k J T B,k F D M,k J T A,k F A F,k F E R,k F O E,k F S G,k F T D,k K A M,k E E K,k B L E,k K L D,k B M L,k J F K,k B J K,k J S J,k J S F,k K K Q,k K L B,k K L A,k I L O,k A S S,k D O R,k D Q A,k K L F,k B B A,k D Q K,k G I B,k D E S,k A O E,k I G A,k A L J,k A O F,k D F R,k J B O,k A F Q,k A F B,k D E M,k I F O,k D S Q,k J M Q,k K L G,k A K A,k E G S,k E I B,k J G S,k J K I,k E T I,k A E M,k G E G,k G D I,k I I T,k D G Q]),
  ([N D F I,P L S T,P A B D,P I L S,N F G L,N I L M],[k D L B,k K K O,k B B S,k A F Q,k K F T]), ([P B D F,P L S T,P I L S,N I L M,P A B D,P D F I,P D F G],[k G B L,k E G O,k E T D,k D T J]),
  ([N D F I,P D F G,P A B D,P I L S,N F G L,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A L R,k K E J,k K K O,k K L J,k J F A,k A A J,k E F Q,k E G L,k B G M,k A A O,k D L Q,k A E T,k E G R,k E I B,k E K J,k A M Q,k J R Q,k B S F,k F T O,k G R S,k B D D,k A M S,k D M O,k F S G,k K A M,k B Q Q,k D L J,k A T G,k K B A,k K I I,k D E M,k E G J,k G T A,k J K E,k D S O]), ([N L S T,P D F G,P A B D,N F J K,N I L M,P D E F,P G J O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K I L,k K L I,k J R R,k A A J,k E B O,k B Q T,k E D F,k E F J,k E G L,k A A O,k E K J,k J R Q,k B F Q,k E K G,k B Q R,k B S F,k D M O,k I F K,k K A M,k G S K,k D M L,k B Q Q,k K B A,k D F R,k K I I,k A T G,k B K K,k E G J,k D E M,k F T O,k G T R,k B J K,k D S O,k J Q B,k E J L,k G R L,k D Q I,k F K K,k J K E,k D F G,k E I B]),
  ([P E F G,P A B D,P G J O,P D E F,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k A K B,k F F D,k K K O,k K L I,k J R R,k A A J,k E D F,k E F J,k E F Q,k A A O,k A K A,k B D E,k D T S,k E A B,k E K J,k B F Q,k B K M,k J R Q,k B D D,k B K L,k J T M,k G S I,k I E S,k I F K,k G S K,k B L B,k K A M,k K L M,k F T O,k E K Q,k K L L,k D Q S,k D F R,k A T G,k B J F,k I O Q,k K L K,k D E M,k E B A,k D F G,k I F B,k E K D,k G T T,k D S Q,k D Q I,k G R L,k G S J,k I O O,k E J I,k E J L,k J M Q,k J Q A,k J Q D,k E B S,k B F M,k F A A,k J Q F,k D F O,k G E J,k I J F]), ([P A B D,P G J O,P D E F,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K K O,k K L I,k K L O,k A A J,k B Q T,k E F Q,k A A O,k E K J,k D O E,k D O F,k J R Q,k B Q R,k I F K,k F R D,k J F M,k F A F,k F Q G,k F S G,k E E K,k A M A,k D F R,k B Q E,k A M T,k D E Q,k G I A,k D L K,k A K M,k B D I,k I T E,k F R I,k D E M,k I E L,k D S S,k K A T,k E S K,k F Q Q,k G B J,k D L S]),
  ([P B D F,P G J O,P I L S,N A B D,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K G B,k B T A,k B T B,k B T E,k A A J,k B Q T,k D S T,k E F L,k E F Q,k E G L,k B G M,k A A O,k I F D,k J R Q,k B Q R,k B S F,k F I S,k F B L,k B R E,k F O E,k K A M,k E D Q,k E E K,k B Q Q,k B B F,k K A S,k K A T,k K B A,k F B K,k K I I,k B K K,k I D E,k B R A,k E G J,k E G M,k F T O,k B R B,k B J K,k D S L,k J S G,k F B M,k I F Q,k F E Q,k F S B,k F S R,k G S R,k G T F,k F A L,k J F B,k D J G,k D K O,k A F I,k G M L,k F A S,k E A S,k J M R,k F B B,k I E M]), ([N G I L,P E F G,N A B D,P M Q S,P G M Q,N F J K,N E G M,N I L Q,P G J O],[k A A K,k A A M,k A A Q,k D T L,k J M Q,k B S R,k B T A,k A A J,k A A O,k D S Q,k E D A,k F E T,k J Q G,k I E L,k J A T,k F B B,k D D B,k G A I]),
  ([P G J O,P D E F,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K K O,k K L I,k K L Q,k A A J,k B Q T,k D S T,k E D F,k E F L,k E F Q,k E G L,k B G M,k A A O,k A A S,k B S S,k B T B,k K L R,k J R Q,k B Q R,k B S F,k K A J,k I F D,k B T F,k B T G,k B R E,k B R G,k F E R,k F O E,k K A M,k E D Q,k E E K,k B Q Q,k B B I,k B F T,k A G T,k F B L,k B R F,k F B K,k B K K,k I D J,k I D A,k K B A,k K I I,k F B R,k F T O,k B T T,k E G J,k E G M,k I G O,k I G S,k B J K,k D D G,k D R G,k D O F,k J S G,k G M T,k F B M,k E A S,k I F Q,k E S B,k F E Q,k F S R,k K L S,k G T F,k E O S,k F A S,k D B M,k G A I,k F L O,k D D B,k E B T,k G M O]), ([P I L S,N B D G,P B E F,N F J K,P D G J,N B L M,N A B D,N E I J,P L Q S,P L M Q,P G I L,P D F G,P B D I,P D I L],[k A A D,k A A K,k A A L,k A A M,k A A Q,k A B G,k F J B,k F B L,k A A J,k E G L,k A A O,k D A M,k B B M,k D O E,k D T G,k K I I,k K B A,k B S J,k G A I,k F T O,k E G M,k D D B,k E A G,k B S G,k G O B,k F E L,k E B T]),
  ([N B D G,P D F J,N A B D,N F G K,P L Q S,P B D L,N D I J,P D E F,N G J O,P B E F,N F J K,N B L M,N E I J,P L M Q,P G I L,P D F G,P B D I,P D I L],[k A A D,k A A G,k A A K,k A A L,k A A M,k B T K,k B T L,k B G O,k A A J,k E A M,k E E T,k K M A,k I E R,k J S T,k J T A,k E G M,k E A J,k F B T,k B D G,k F D F,k I M A,k B D F,k D B T,k D O G,k D Q K,k I O K,k I O M,k G B O,k G D T,k G R F,k E O B]), ([N B D F,P G I L,P D E F,P L Q S,N B L M,N A B D,N G J O,N E I J,P L M Q,P B D I,P D I L,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k K B L,k B T F,k B T G,k B T I,k B T J,k A G T,k F B K,k F B E,k B G O,k B G Q,k A A S,k B S S,k B T B,k A A J,k B Q T,k D S T,k E D F,k E E T,k E F D,k B G M,k A A O,k E E I,k I E E,k I E G,k I E Q,k B Q R,k F K T,k K A J,k B L I,k E D Q,k E E K,k E G K,k B F R,k B K A,k B K K,k I D J,k I D A,k I D G,k F T O,k B T T,k B J J,k K M B,k I E M,k A G I,k F A S,k F A T,k G M S,k F B D,k J S T,k J T A,k D R L,k E A G,k B J L,k E G M,k B D G,k F D F,k F B T,k J T O,k B D F,k D B T,k D O G,k I L L,k I M A,k B I S,k J O O,k D Q K,k J S F,k D Q M,k G D T,k I O J,k E O B,k G R F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P Q S T,P B D F,N A B D,N B L M,P L Q S,P G I L,N F I J,N E I J,N D I J,P D E F,N G J O,P B D I,P D I L,P B D L],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K I I,k F B T,k B G O,k B G Q,k A A S,k B S S,k B T B,k A A J,k D S T,k E D F,k E E T,k E F D,k E F L,k E F Q,k A A O,k F B L,k E E I,k I E Q,k A R S,k K A J,k J T B,k B L I,k J T A,k I G Q,k B F T,k D R O,k E A J,k D A B,k G M R,k A T T,k G R K,k I L L,k B D G,k F A J,k F D K,k G M Q,k B B R,k J T O,k J G A,k J G B,k D B G,k D K Q,k A O I,k G D R,k J O O,k B T Q,k E O D,k D T B,k G R F,k I O I]), ([P G I L,N A B D,N I L M,P D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K K O,k K L T,k A A S,k B S T,k B T A,k B T B,k B T E,k A A J,k B Q T,k D S T,k E F J,k E F Q,k E G L,k A A O,k F B E,k B G Q,k E E T,k F G S,k I F D,k B K M,k J R Q,k B Q R,k B S F,k F I S,k I E E,k A G T,k J S A,k F E R,k F O E,k F S G,k K A M,k E E K,k B Q Q,k B B F,k K M D,k I D E,k J F K,k G T B,k D A F,k K M E,k A F S,k E G J,k E G M,k F E B,k J S T,k F A S,k F B L,k A F I,k K A T,k K B A,k A J J,k D S S,k B B R,k J S I,k F A L,k F B M,k G S R,k I F Q,k F S B]),
  ([P B D F,P D G K,P D F I,P I L S,N B L M],[k A A I,k A A L,k A A M,k A A Q,k F A L,k E D F,k E F D,k A A O,k J F O,k K A J,k A M D,k B F T,k G M R]), ([P F G J,P D F J,N A B D,N D L Q,P M Q S,N M Q R,N D L M,P D F G,P D E F],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k I D F,k B T B,k A A J,k B Q T,k D S T,k E F D,k E F L,k E F Q,k B G M,k A A O,k E E S,k A R S,k B Q R,k F K K,k I G T,k I I B,k E D Q,k G R Q,k B K K,k D B T,k F T O,k D Q I,k I G B,k G B O,k F B Q]),
  ([N B D G,N M Q R,N B L M,P M Q S,N A B D,N D L Q,N D L M,P D E F,P D F I,P I L S],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k A B G,k B T L,k A A S,k A A J,k B Q T,k E D F,k E F L,k E F Q,k B G M,k A A O,k D A M,k K M G,k A R S,k B Q R,k B T F,k B T G,k I G M,k E D Q,k I I A,k K M I,k B T T,k B K K,k D O F,k F T O,k G A I,k E A G,k D D B,k F E L,k G O B,k E B T]), ([N Q S T,N A B D,N D L Q,P D E F,P B D I,N G J O,P L M Q,P L M O,P D I L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k A R R,k F B F,k F B E,k B T B,k B T E,k A A J,k E G M,k B Q T,k D S T,k E E T,k E G L,k B G M,k A A O,k K M F,k I E G,k I E Q,k B Q R,k B S F,k B S J,k F E R,k F I S,k B I B,k J S T,k E D Q,k B S G,k B B F,k F B L,k B K K,k K B A,k F T M,k E E G,k I G B,k F B M,k I F Q,k F E Q,k F S B,k G S R,k K M J,k A G I,k G M M,k F B Q,k E E S]),
  ([N B D F,P Q S T,P L Q S,P J O Q,N J O R,P B I L,N A B D,N B I J,N O Q S,N E F G,P F G O,N D L Q,N D L M],[k A A G,k A A I,k A A K,k A A L,k K I I,k F E O,k B T F,k B T G,k B T I,k D K J,k E F M,k B S R,k E D G,k E F E,k I F E,k I G E,k I M A,k I M G,k A R S,k B L Q,k D Q K,k B T M,k I G M,k I G T,k K M F,k F B L,k D B T,k D O G,k E E B,k G B O,k G B Q,k J O F,k A D B,k D Q M,k E O B,k I O J,k G R F]), ([N A B D,P D E F,N I L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K K O,k K L T,k K M F,k A A S,k B S S,k B T B,k A A J,k B Q T,k D S T,k E D F,k E F D,k E F J,k E F Q,k A A O,k E E T,k E D S,k E D T,k I F D,k B K M,k B Q R,k K A J,k F E R,k F O E,k F S G,k K A M,k A G T,k E E K,k B F T,k F B K,k A G S,k G O G,k J F K,k I D A,k E E B,k E E E,k B T T,k F B S,k K M K,k B S A,k F T R,k F B L,k J O I,k J T A,k J T B,k D R O,k E A J,k I F Q,k G R K,k G K F,k A O D,k D O L,k K M L,k G K E,k G M Q,k G M R,k J G A,k J G B,k D B G,k D K Q,k A O I,k G E O,k J O F,k B T Q,k E O B,k D T B,k G R F,k I O I]),
  ([N I L S,N E I O,N D I M,P A B D,P B D F,N F I J,N D F J,N G J O,P L Q S],[k A A A,k A A K,k A A L,k A A M,k A A Q,k B M L,k A A J,k E E T,k E F D,k E F J,k A A O,k B K M,k J T B,k J T A,k B B A,k D L L,k D R O,k D E S,k J I D,k A L J,k E I E,k J B M,k G R K,k D E G]), ([P Q S T,P D F I,P B D F,N I L M,P I L S,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A F O,k F A L,k E I K,k E I L,k G A T,k B K J,k A E T,k A A J,k B Q T,k E F D,k E F J,k E F Q,k A A O,k E K J,k E B E,k K L Q,k E K G,k J F R,k B Q R,k J K Q,k G T O,k F A F,k F T F,k K A M,k D M L,k E B M,k J A J,k G G T,k F T L,k J M B,k K I I,k B K K,k G I T,k D E G,k E M T,k K L K,k F T O,k G D L,k G T Q,k I D T,k D K O,k B J J,k D L G,k D S B,k J F B,k D I M,k J L S,k D M G,k D R L,k G D M,k G L E,k E E R,k J O L,k D F T,k I I Q,k I J Q,k G E I,k F A A]),
  ([P D F I,P I L S,N I L M,P A B D,P B D F],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A Q,k K K O,k E I E,k E I K,k E I L,k G A T,k K M Q,k B K J,k A E T,k A A J,k B Q T,k E F D,k E F J,k E F Q,k E G L,k A A O,k E K J,k E B E,k E B F,k E G M,k K L Q,k B K M,k E K G,k B Q R,k B S F,k B S J,k J K Q,k G T O,k F A F,k F T F,k E E T,k D M L,k B S G,k J A J,k J A K,k G G T,k E T O,k B K K,k D E G,k D E M,k G D L,k F T M,k G T Q,k I D T,k G T R,k D L G,k B J J,k D L J,k D S B,k D I M,k J K O,k D S O,k K B A,k E M T,k J L S,k K L K,k J O K,k D K O,k G L E,k J F B,k D R L]), ([P L S T,P B D G,P A B D,P I L S,P F I L,P B D F],[k A A I,k E S K,k K F T,k G B J,k D L T]),
  ([P I L S,P B D F,P A B D,N I L M],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A Q,k A B B,k K G B,k K M R,k A A J,k B Q T,k E F D,k E F J,k E F Q,k E G L,k A A O,k A B K,k E K J,k D L B,k E K G,k J R Q,k B Q R,k B S F,k K A J,k E M R,k A M S,k D M O,k E M J,k F Q G,k F S G,k K A M,k D M L,k E E K,k B Q Q,k B K A,k A J K,k D E Q,k B K K,k J F K,k A K M,k F T O,k I T D,k I T E,k D J R,k D E G,k D E M,k G R K,k G T A,k D R L,k G T D,k D F R,k K M S,k K B A,k K I I,k D S O,k E G J,k F R B,k J K E,k D K O,k E I B]), ([P B D F,P A B D,N G J O,N I L M],[k A A A,k A A K,k A A L,k A A M,k A A Q,k K G B,k K M T,k A A J,k B Q T,k E F Q,k A A O,k A F E,k J R Q,k B Q R,k J T B,k F A F,k F S G,k K A M,k E E K,k G I B,k G I T,k J F K,k I F M,k G D L,k K M O]),
  ([N I L S,N D I M,N B D F,N D I J,P D E F,P D F I,N G J O],[k A A A,k A A K,k A A L,k A A M,k A A Q,k A A J,k E F D,k E F J,k A A O,k B K M,k J T B,k J T A,k I F S,k B J Q,k E A J,k B E M,k B J O,k G R Q,k D F M,k D O L,k A O E,k I F R,k J G A,k D F B]), ([P Q S T,P A B D,P B D G,P L Q S,N G L Q,P F O Q,N D I L,N B D F,N F J L,P G J L,N G I T],[k A A G,k A A K,k K I I,k B D F,k A A J,k J R F,k E A Q,k J J Q,k D F O,k I J F,k I J O,k G E J,k F A A])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D E F,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K K O,k K L T,k K M M,k B K J,k A A J,k B Q T,k E F D,k E F J,k E F Q,k E G L,k A A O,k F B E,k E E T,k K O A,k B K M,k E K G,k J R Q,k B Q R,k B S F,k K A J,k A F Q,k J S A,k F A F,k F Q G,k F S G,k F T F,k K A M,k D M L,k E E K,k B Q Q,k B K A,k G I B,k D E Q,k D F K,k B K K,k K O B,k F T O,k E K J,k B J J,k A L F,k A M T,k I E S,k I T M,k J F D,k J F E,k D Q S,k D E M,k D F B,k D F G,k G T R,k G T S,k G T T,k D O K,k D Q I,k G R Q,k G R L,k G S J,k E A D,k E A G,k I A A,k D F R,k E J L,k E J M,k J Q A,k E B S,k J Q F,k K O D,k E G J,k E G M,k J Q B,k J J O,k D S O,k J R F,k K B A]), ([N I L M],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K K O,k K O E,k A A J,k E D F,k E F Q,k A A O,k A F E,k B S R,k D E E,k J R Q,k J B E,k F A F,k A L G,k G I B,k A L F,k E K J,k J T B,k J B K,k A L J,k A L K]),
  ([P I O Q,P G I L,P M S T,P O Q S,P D G O,P E I L,N E I J,N A D F,N D F G,P A B D,P G J O,N E F I,P D F I,P D G I],[k A A M,k A A Q,k K O F,k A K G,k F K E,k E O G,k F I I,k J A A,k D A T,k D I K,k F G D,k G A L,k B A G,k D A D,k D S B,k G M E,k I S F,k E L O]), ([P G I L,P E I L,N E F I,P D F I,P A B D,P M S T,P D G O,N Q S T,N E I J,N A D F,N D F G,P G J O,P D G I],[k A A A,k A A D,k A A L,k A A M,k A A Q,k K O F,k E G M,k E F J,k A A O,k K O G,k B S F,k B O F,k J S J,k B O E,k D D R,k D K F,k E E O,k D Q E,k A E L,k A J O,k G F T,k G M G,k E R B,k E L O,k I I M,k I S A,k D O Q,k J T L]),
  ([P E I L,N D F G,N A D F,N E F I,P D F I,P D E I,N I L S,P D G O,N Q S T,P A B D,P D G I],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A Q,k K O F,k D B I,k F G S,k F J M,k E G M,k E F L,k B M D,k D O O,k F R E,k E G G,k J S T,k E E T,k K O I,k B I D,k D K B,k J O G,k E E I,k D S B,k F I I,k F K E,k A T E,k J A A,k D Q S,k D D G,k D I K,k G J B,k A I O,k I S D,k G M E,k E L O]), ([N D F G,P F I L,P A B D,N B D F,P D F I,N E F I,P D E I,N I L S,P D G O,N Q S T,P D G I],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A Q,k K O F,k A O B,k A K I,k F J M,k E G M,k E F L,k E F Q,k B M D,k E O K,k A K L,k D O O,k F K O,k E G G,k K O J,k F I L,k J S T,k A T D,k B A T,k J B I,k D S Q,k E E T,k A T Q,k D S J,k J A E,k D Q S,k F K E,k D I K,k G A L,k D A F,k G O J,k G Q F,k I S D,k G M F,k E L O]),
  ([P F G J,P D F I,N F L O,P A B D,N B D F,N I L S,N Q S T,N B D I,P D E F],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k K O F,k D G F,k A K D,k F J M,k B B M,k E G M,k E D K,k E F J,k A A O,k B L Q,k A L S,k B K M,k B S F,k A G G,k A Q B,k J S T,k D F R,k F M A,k D O D,k E D A,k E E T,k A Q Q,k B D J,k J F M,k J G F,k F F I,k D I A,k K O K,k F J A,k F J L,k I I K,k B I D,k D S B,k E L I,k E R B,k E E I,k G M B,k G F S,k F K E,k J A E,k G J E,k D D G]), ([N E F I,P E F G,P E J O,N F I O,P A B D,P M S T,P O Q S,P D F O,P D F I,N E I O],[k A A D,k A A I,k A A L,k A A M,k K O F,k A S D,k A T F,k D I B,k D O S,k E F Q,k D R B,k D Q S,k I A R,k J A D,k I S D,k E L O,k A G L,k G M F,k D F Q,k G Q F,k E O R,k D A F,k G A M]),
  ([P F G O,P A F G,P O Q S,N E I O,P E F G,P D E F],[k A A G,k A A I,k A A Q,k K O F,k G J D,k I I D,k B S Q,k J B B,k A A O,k G F R,k E R D]), ([P E I L,N B D M,N E G I,P I O Q,P O Q S,N F J K,P B F I,P F J O,P D E I],[k A A D,k K O F,k G M E,k I A O,k A I L,k A G L,k D I D,k D F Q,k J A L,k F L K]),
  ([N B D M,P I O Q,P L S T,P A B D,P O Q S,N B D I,P E F O,N F J K,P F J O,N E G I,P B F I,P D E I,P G I L],[k A A D,k A A I,k K O F,k K O Q,k G M G,k J B D,k D I D,k G O K,k G Q I,k I Q O,k F L K,k J Q J,k D F Q,k B K I,k E K E,k B K G]), ([P D F I,P D E F,P A B D,N I L S,N B D F,N Q S T,P D I L],[k A A A,k A A E,k A A I,k A A L,k A A M,k A A Q,k K O F,k A K D,k A M R,k E G M,k E F J,k E F L,k A A O,k B M D,k E K I,k B K M,k F K O,k B S F,k E G G,k J S T,k K O L,k D O D,k D S Q,k E D A,k B D E,k D D K,k D F A,k D O F,k D T T,k E A B,k B D D,k A J T,k J S J,k J T K,k D F G,k F I I,k F K E,k A O O,k K O O,k K O M,k E A T,k F F I,k J O G,k D J L,k J J L,k F G D,k D Q S,k K O R,k E L I,k E L O,k I I E,k I S I,k D I D,k G O K]),
  ([N D F I,P G J O,N B D F,P O Q S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k D F D,k K E J,k B S Q,k E F L,k E F Q,k A A O,k A F K,k J G M,k J G O,k D F Q,k F O Q,k F K T,k I S R,k I A K,k D E I,k D R B,k I A G,k G J L,k J B F,k D I K]), ([P F G J,P D F I,P G J O,P E F G],[k A A I,k A A K,k A A Q,k K O F,k J D G,k J F M,k A A J,k A A O,k I A D,k F I S]),
  ([N G I L,N B E I,P B F G,P O Q S,P I O Q,N I L S],[k A A K,k A A M,k D T M,k J O G,k G J K,k E A T,k F I I,k G Q A]), ([P D E I,P G I L,P B F G,P E F K,N F J K,P F J O,P F K R,N B D M,P O Q S,P I O Q,P E I L],[k A A D,k K O F,k A T I,k F I I,k E O G,k G M E,k I A O,k G Q B,k A G L,k D A K,k D F Q,k G A K,k F L K,k F G D,k J A L])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N B D M,P D F J,P O Q S,P I O Q,P B F G,P E F K,N F J K,P F K R,P E I L,N I L S],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k K O F,k E B O,k B G M,k A A O,k G M E,k B K O,k B S F,k K Q B,k J S T,k E D A,k K Q D,k D E I,k I S Q,k J D J,k F O T,k F I R,k I E F,k I A F]), ([N Q S T,P D I L,N I L S,N B D F,P A B D],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k E G M,k E F J,k E F Q,k A A O,k B M D,k B K M,k B S F,k E G G,k J S T,k D O D,k E D A,k E E T,k K O T,k K O S,k D E A,k D E D,k D E E,k K Q A,k J B D,k B D E,k D J G,k D T T,k B D D,k J S J,k J S Q,k D F G,k E D I,k A O O,k J E R,k K Q E,k A F F,k E L O,k F E E,k I R S,k I S D,k J D J,k G O I,k D J T,k D E I,k D A K,k E O G,k G J A]),
  ([P E G I,P B F G,P F J O,N D M S,N F J K,N A D E,N B D I,P I O Q,N E L Q,P G I L],[k A A K,k K O F,k J E E,k A A J,k F E G,k F G D,k D T R,k G A K,k I S J,k D A K,k G O O]), ([N G I O,N E J K,N B D I,P E J O,P E F G,N D M S,N F J K,P G I L,N F G I,P F J O,N E G I,P D F J],[k A A K,k K O F,k D T R,k J A L,k I E F,k A A J,k D I D,k E O R,k I S J,k G A M,k G O M,k D A F]),
  ([P B F G,P G I L,P M S T,P D G M,P I O Q,N D M Q,N B D I,N D M S,N F J K,P A B D,P F J O,P D F J,N E I K,N A D E,P D E L,N I L Q,N D I J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K O F,k I M Q,k G J T,k A A J,k B I A,k F E G,k D S Q,k D O F,k D T T,k B G T,k J S E,k J S F,k F I O,k I S L,k K Q G,k B A D,k B A I,k D B D,k K Q I,k I M D,k D B L,k D F Q,k E Q E,k E J Q,k J Q R,k I E I]), ([P G I L,P F J O,N D M S,P D F I,P M S T,P D G M,P I O Q,N D M Q,N F J K,P A B D,N B D I,P D F J,N E I K,N A D E,P D E L,N I L Q,N D I J],[k A A D,k A A I,k A A K,k A A M,k A A Q,k K O F,k I M O,k B E S,k I M Q,k K Q J,k A A J,k A A O,k D S Q,k E E T,k D J F,k D J G,k I S M,k F J A,k F O J,k J F M,k D A Q,k E O K,k A K J,k F F I,k I I J,k D Q D,k J A A,k I S J,k D I K,k G O M,k G A L,k D A F]),
  ([P F G J,P E J O,N B D I,N D M S,N F I O,P G J O,N D L Q,P D F J,P D F I,N D M O,N E L O],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k K Q A,k I I K,k J F M,k A A J,k D T E,k E F Q,k D E A,k E O K,k A R S,k A K J,k F F I,k I G R,k D Q D,k J A A,k I S J,k D I K,k G O M,k G A L,k D A F]), ([P F J O,N F J K,N D M O,N A D E,N B D I,N D M S,N E I O,N I L S,P D F J,P D F I,N I L Q,P D G M,P I O Q,N D M Q,P A B D,N E I K,P D E L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k K B L,k K O F,k B E S,k I M O,k I M Q,k B A S,k A A J,k B M D,k I I O,k D S Q,k E E T,k E G G,k K Q K,k D T K,k E E A,k E E B,k J O I,k I S K,k I S L,k K Q L,k D J G,k D O F,k D T T,k G J M,k J S Q,k D I D,k E D I,k I G L,k D A S,k J E L,k J E M,k I S J,k G O L,k G O O,k D I K,k D A K,k I G I,k G A K]),
  ([N F G J,P J O Q,P D J O,P A B D,P M S T,P D G M,N L M Q,N D M Q,N I L Q,N J O R],[k A A A,k A A G,k A A Q,k E A J,k D T T,k I O A,k J O A,k J S F,k D B M,k D F R,k E Q E,k E J Q,k J Q S,k I J J]), ([P E F G,P J O Q,N D M Q,N J O R,N O Q S,P B F J,N A D E,N B F G,P F G O,N E L Q,N D I J,P F G J,N E M O],[k A A A,k A A I,k A A L,k K O F,k G R Q,k J B B,k E F E,k A D G,k J D I,k A D E,k D A I,k G K I,k A B Q,k G B R,k E M F,k I M K,k A I T,k D J E]),
  ([N F J O,N D M Q,N J O R,N O Q S,N A D E,N D I J,N E M O,N B D I,P A B D,P M S T,P D G M,N L M Q,N I L Q,N D M S,P D E L],[k A A I,k A A L,k K B L,k K O F,k B F O,k D J S,k D L L,k D Q K,k E D B,k A G Q,k D G B,k E F E,k E G M,k E D E,k A M M,k G J R,k D G Q,k J S K,k A T A,k K Q O,k F I Q,k G J T,k J J I,k B J O,k D J J,k K Q Q,k D A Q,k D G T,k F F I,k J F O]), ([P J O Q,P D E F,N D M Q,N B D I,N D I J,N F I O,N J O R,P D F I,N F M Q,P F G J,P F J O,N I L Q],[k A A L,k A A M,k K O F,k A F O,k J J D,k I M Q,k J I D,k E F D,k E F Q,k D R O,k E O K,k F F I,k G J Q,k A D F,k J A B,k J A D,k D A B,k D B D,k G B S,k I M K,k D J E]),
  ([P D E F,P F G J,N D M S,N F I O,P D F I,N D M O,N B D I,N D M Q,N J O R,N F M Q,P F J O,N I L Q],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A A J,k E F Q,k I I O,k K Q S,k D S Q,k E E T,k I I K,k J F M,k E O K,k F F I,k D Q D,k J A A,k J A D,k I S J,k D I K,k G O M,k G A L,k D A F]), ([P F G J,P F J O,N E M Q,N E M O,N D M S,N F I O,P D F I,N D M O,N B D I,N D M Q,N J O R,N F M Q,N I L Q],[k A A K,k A A M,k K Q T,k D E A,k D E D,k J D G,k J E I,k E E T]),
  ([P E I L,P I O Q,N I L S,N B D I,P A B D,P D E L,N B D F,N O Q S,P B D M],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k A G A,k A G D,k A F F,k A F G,k A A J,k E F K,k E F R,k B Q T,k A A O,k B M D,k B K M,k B Q R,k E L J,k F E F,k F E J,k E G G,k J T A,k E G K,k I I O,k J D J,k J G O,k E L O,k E L L,k D E I,k D F D,k I R R,k I S B,k E O G,k F G T,k I A O,k I I I,k E G E,k A S A,k B B J,k B G L,k I M I,k I M J,k I M O,k K Q R,k K R A,k B D E,k B D D,k D F G,k K Q M]), ([N D M Q,P B E F,P D L M,P A B D,N E J K,P F J O,P D F J,P D F I,P M S T,P L O R,P G L M,P I O Q,N B D I,N F J K,N D M S,P E F G,N E G I],[k A A D,k A A I,k A A K,k A A M,k A A Q,k K O F,k I M Q,k G J M,k D R B,k D E M,k A A J,k A A O,k D S Q,k I S K,k K Q I,k I M T,k D F Q,k E J Q,k I E I,k E T G,k J Q R,k A E M,k E J S,k I A R,k I E L,k D O S,k E T J,k G B M,k G G J,k D A F,k G O Q])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P F J O,P D F J,P Q S T,P D I L,P B D M,P A B D,P D F I,P M S T,P I O Q,N F J K,P E F G,N I M S,N E I L],[k A A D,k A A E,k A A I,k A A K,k A A Q,k K B L,k K O F,k E L O,k B E S,k D S E,k J B D,k A A J,k B S O,k A R G,k B L O,k E K I,k J B I,k A S E,k D I D,k E L M,k A R E,k D D G,k G J M,k D T K,k D T O,k E R T,k B G T,k K R D,k A S A,k E G E,k F L B,k I K S,k D B L,k E Q A,k E Q F,k I E K,k J R A]), ([N F G J,P I O Q,P Q S T,N J O R,P B D M,P A B D,P M S T,P D I L,N I M S,N E I L,N B D F],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k E A J,k E L O,k D F A,k E D F,k B D E,k D O F,k E A A,k B S O,k E K I,k J B F,k K E J,k J B E,k B D D,k I S G,k E L M,k D I K,k D E E,k D F G,k K R E,k D Q K,k E D A,k G J R,k G R L,k B T T,k A G G,k D F R,k I O A,k A S A,k E G E,k E Q I,k F L B,k G B E,k D R B]),
  ([P E F J,N E F G,P D E F,N B D I,N D I J,N E I J],[k A A I,k A A L,k A A M,k K O F,k G J R,k A S S,k E F D,k D G T,k F F I,k J F O]), ([P D M Q,N E F J,N D I J,N J O R,N B D I,N F I J,P F G J,P D F I,P D I L,N E I L,N D M S,P Q S T,P A D M],[k A A E,k A A I,k A A L,k A A M,k K O F,k A S B,k E F D,k B L O,k E G F,k J B G,k B L T,k E Q I,k F J O,k B L S,k D O S,k J F M,k K I S,k D R O,k G B D,k G J S,k D A B]),
  ([P I O Q,P B D M,P D I L,N B D F,P A B D,N I L S],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k A G A,k A G D,k A B O,k K Q F,k A F F,k A A J,k B Q T,k E D F,k E F J,k E F L,k E F Q,k A A O,k B M A,k B M D,k E K I,k K F J,k A B M,k B K M,k B Q R,k E L J,k F E F,k F E J,k E G G,k K A O,k J T A,k E G K,k I I O,k J D J,k J G O,k E L O,k D E I,k D F D,k I S B,k A L E,k K R B,k J B E,k K R F,k D E E,k G R Q,k K R G,k D Q K,k K R I,k I M O,k I O E,k E G E,k B G L,k K Q T,k I M M,k J F M,k J F R,k E E T,k D F G,k I M Q]), ([P B D M,P D I L,N B D F,P A B D,N I L S],[k A A A,k A A I,k A A L,k A A M,k A A Q,k K B L,k K O F,k K Q F,k K R J,k E F L,k E F Q,k A A O,k E K I,k K F J,k J S J,k E L J,k K A O,k B I T,k I I O,k E F A,k D G B,k J S M]),
  ([N I O Q,N B J K,N O Q S,P I J R],[k A A A,k A A M,k K B L,k J S M,k J S J,k D K K,k A J S]), ([P F G J,N I L Q,P D E F,P D F I,N B D M,N B D I,N F I O,N J O R,N D M Q,P F J O,N F M Q],[k A A A,k A A I,k A A L,k A A M,k A A Q,k K O F,k B Q T,k E F Q,k A A O,k B Q S,k B S F,k E E L,k A R T,k I O B,k K Q S,k D S Q,k E E T,k G O R,k I I K,k J F M,k E O K,k F F I,k J A A,k J A D,k D I K,k D A F,k G A L]),
  ([N F G J,P D F I,P F J O,N B D M,P A B D,N B D L,N B D I,N D M Q,N E F J,N B D F],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A Q,k K O F,k A S I,k A A J,k B D E,k D O F,k D T T,k A A O,k B A J,k B D D,k J S E,k B S F,k B A I,k D F G,k D I D,k A R T,k D E M,k I M Q,k G J M,k D S Q,k D T K,k G O R,k D A F,k G A M,k E O R,k D F Q,k A G K,k A G L,k I E I,k I A R,k E T G,k D O S,k A E M,k G B M]), ([P D F I,N E F J,N B D F,N B D M,N B D I,N J O R,P A B D,N D M Q,P I O Q,P D I M],[k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k D Q K,k D G S,k I M O,k A O D,k D E D,k E F Q,k A R E,k F L A,k A I F,k K R O,k K R M,k I M M,k J F M,k J F R,k E E T,k D F G,k I M Q]),
  ([N E F J,N D M Q,N J O R,N B D F,P D I L,N B D M,P A B D,P I O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k D E D,k A A J,k B Q T,k E F D,k E F L,k E F Q,k A A O,k A R G,k E K I,k B Q S,k K R Q,k E E L,k D F D,k K E J,k I O B,k J G M,k J G O,k J J E,k A F K,k F G B,k E S R,k F K T,k A O S,k D F Q,k I S R,k G G F,k I A K,k D E I,k D R B,k A D J,k I A G,k G J L,k J B G,k J B I,k D I K,k D A B,k D B D,k J B F,k G B T,k E E T,k D J E,k I K K]), ([P F I J,N D M O,P E F J],[k A A A,k A A B,k A A K,k B D T,k F O M,k B D S,k D E B,k F F Q]),
  ([P D E F,N D M Q,N J O R,P E F J,N B D I],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A M,k A A Q,k A K K,k B K J,k F F Q,k G R L,k D G E,k B Q T,k E F L,k E F Q,k A A O,k A G G,k A R B,k B Q S,k B S F,k D F R,k A L M,k E B Q,k A R T,k I M L,k I O B,k I I E,k J D F,k E D A,k K R G,k I O A,k G R Q,k E A J]), ([N F J O,P E I L,P D I L,N B D I,N J O R,N D M Q,N B D M],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k D J S,k E D D,k A I G,k E D O,k E D A,k E F D,k E F Q,k A A O,k G M E,k B O M,k G R B,k I O D,k G Q S,k A I T,k A J K,k A J F,k D J E,k G M F,k I M K,k J F O,k D E M,k B A I,k A I S,k A F A,k D F R,k I O A,k E A J,k G J O,k D A I,k G B R,k G D A,k E O G,k G G A,k D E I,k E S E,k J D J]),
  ([P J O Q,P M Q R,N B D F,P F J O,N D M Q,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k I M Q,k F F S,k J E I,k E F Q,k D F G,k D E B,k F I T,k J F R,k F O M,k I A D,k D F D]), ([P D G I,P B F G,P A B F,P G J O,N B E I,P E F K,N D M Q,P I O Q],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k I M T,k D I Q,k E D F,k E F Q,k A A O,k J A M,k B S F,k A I Q,k A R T,k D I K,k I I F,k G A K,k E O G,k D E I,k G J K,k J D J,k D T K,k E O J,k I A F])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D M Q,N B D M,N B D F,P D I L,N J O R,P A B D,N O Q S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k D G S,k E D G,k K A K,k B G M,k E K I,k K B B,k E E L,k A R T,k G Q S,k I O B,k D G B,k K R L,k K R R,k K R S,k K R T,k D F D,k D E A,k D E E,k J B E,k G M E,k K S A,k G O S,k K S B,k E E T,k K Q A,k B D E,k D J G,k B D D,k D A K,k K S D,k D F Q,k A F A,k A G L,k A I Q,k I A O,k I S Q,k D E I]), ([N D G I,P F J O,P A B D,P D I L,N B D F,N I L S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k K O F,k D M A,k K Q F,k K R K,k A Q A,k D F Q,k D L R,k A A J,k E F L,k B G M,k A R G,k K F J,k G M G,k D M D,k D M E,k A F J,k A G L,k B L B,k J T A,k A R E,k K A O,k J S E,k J T J,k J T K,k G K J,k B F D,k A Q S,k K S E,k B D D,k D F G,k I A S,k I E K,k B K F,k J R A,k B K G,k E K A,k E K E,k I K S,k I Q S,k E F S]),
  ([N E F J,N G L O,P E J O,P D M Q,P E F G,P D G I,N B D M,N F J K,N B D L,N B D I],[k A A D,k A A E,k A A G,k A A I,k K O F,k A T I,k D I D,k B L Q,k A T G,k G J M,k G K Q,k D T K,k E A O,k E O R,k F L B,k G M G,k G A M,k E G E,k D A L,k D A F,k E R E,k G Q J,k G F J]), ([P F G I,N A D M,P F J O,P D I L,N F J K,P E L M,P L O R,P B F G,N B E I,P A F G],[k A A K,k K O F,k G A Q,k G J K,k A A J,k G F L,k G F F,k A L E,k G B F,k F I M,k D A K,k G Q D]),
  ([N A D M,P B F G,N F J K,P F J O,N B D M,P E G L,P D G I,N I M S,P D I L,P E L M,P L O R,N B E I,P A F G],[k A A D,k A A I,k A A K,k K O F,k A Q B,k K S I,k A A J,k D T K,k D T Q,k F M B,k G M G,k I A F,k B G T,k D A L,k A D K,k G F Q,k G F J,k D D F,k G Q K,k F G D,k D A K,k G A K]), ([N F G J,P E J O,P D I L,N B D M,P F J O,P Q S T,P D M Q,N I M S,P D G I,N B D I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A Q,k K O F,k A Q B,k D G J,k A A J,k B D E,k D D K,k D J G,k D O F,k D T T,k A A O,k B L Q,k A R E,k B D D,k J S E,k A I F,k F M B,k K S G,k J A R,k J B D,k J B S,k G M E,k K S J,k E R D,k E R E,k G O S,k E G E,k D A K,k E Q I,k F L B,k G B F,k D T K]),
  ([N F J K,P G J O,P E J O,N B D M,P D M Q,P F G J,P F J L,N B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k K O F,k B D M,k D F G,k B D S,k B B M,k J F M,k A A J,k B L O,k B L Q,k B D K,k A O K,k B D T,k D F E,k G M F,k J G F,k I F T,k E O K,k F J O,k K Q A,k A J L,k D A J,k E G E,k D E A,k D J Q,k E R E,k F F I,k J S E,k A E E,k G F I,k A T B,k D D A,k F K Q,k A T G,k G F O,k G Q G,k J A E,k D A F,k D I K,k G A L,k G B E,k F J A,k D R B]), ([P B E G,P E G I,N B F L,P L O R,P D I L,N B D F,P E J O,N A F I,N B D M],[k A A I,k A A K,k A A L,k A A M,k K O F,k A I Q,k G J L,k G B K,k A A J,k E F Q,k G M E,k A M R,k J B I,k F K Q,k D A F,k G Q G]),
  ([N A B E,N B E I,P F L M,N E F J,N B D M],[k A A A,k A A B,k D A D,k B T S,k I S R,k G M B]), ([P B E F,P E G J,P G J O,N A D M,P A B E,N B D M,P F L M],[k A A A,k A A B,k A A I,k A A K,k A A Q,k K O F,k G F B,k E M A,k J B F,k A A J,k A A O,k J A I,k I S R,k F K T,k D E I,k I A G]),
  ([P E G J,N A D M,N E F I,P G J O,P D E F,N B D M,P F L M,N E F J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k J B F,k A A J,k E F L,k E F Q,k A A O,k G M E,k K S O,k K S Q,k D I A,k J G M,k J G O,k F G B,k F K T,k I S R,k I A G,k D E I]), ([N A D M,P A B F,P D G I,N B D M,P F G I,N I M S,P L O R,P D I L,N B D F,P G J O,P D E F,P F L M,N E F J,P F I L,P E J O],[k A A D,k A A I,k A A K,k A A Q,k K O F,k A Q B,k G F I,k A A J,k B L O,k F F I,k G F S,k F M B,k K S R,k B A J,k D I K,k B A I,k K S M,k D R B,k D R D,k F J A,k G M G,k I A K,k B G T,k D A L,k A D Q,k G F J,k G A L,k G Q J,k D A F]),
  ([P A D M,P F I L,P D G I,N B D F,P D I L,P G J O,N B D M,P Q S T,P D M Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A Q,k K O F,k E R F,k A A J,k A A O,k E G F,k E R D,k F J O,k F L B,k I K O,k G O T,k D F D,k D K B,k D A M,k D K F,k G A S,k J J J,k E O O]), ([N E G J,N A B E,P D G I,N B D M,N I M S,N A D M,P D I L,P G J O,P E J O,N B D F,P F G J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A S G,k B K J,k B B M,k J F M,k A A J,k E F Q,k B A J,k D R G,k A A O,k B L Q,k D E D,k B K T,k G M F,k B A I,k J S E,k J G F,k F T O,k D A F,k K S S,k B B E,k D A J,k G L G,k J G O,k F K T]),
  ([N A B E,P F J K,N B D M,P G J O,P D G I,N I M S,N A D M,P D I L,P E J O,N B D F,P F G J],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k K T A,k A A J,k E F Q,k A A O,k J B F,k G F R,k G M E,k A B T,k D A D,k D A O,k J D J,k G L F,k F I S]), ([P E F J,P G J O,N B D F,P F G J,P F J K,P F J M],[k A A A,k A A B,k A A K,k F F Q,k D E A,k D E B,k K Q A,k F O M,k D F D])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N J O Q,P D G I,N B D M,N I M S,P D I L,N B D F,P Q S T,P D M Q,P F J O,N B D I],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A Q,k K O F,k D G J,k E D M,k D S Q,k E E T,k A A O,k B L Q,k A R E,k B L B,k K S K,k K A A,k A I F,k B F D,k B J F,k B B M,k J F M,k J G F,k B F G,k K S L,k G K T,k K S T,k K T D,k K T B,k D E D,k F F I,k K S R,k D I K,k D R G,k G A J,k J S E,k K S S]), ([P A B E,N A D M,N J O R,P D G M,P J O Q,P D G I,P B E G,N A D I],[k A A D,k A A E,k A A G,k A A I,k K O F,k G F D,k G B E,k D R B,k F L B,k G F T,k E G E,k G D J,k F M G,k D J E,k J D O]),
  ([P G I L,P F M Q,P D G I],[k A A E,k A A G,k K O F,k F L B,k I A K,k E G E,k F L A]), ([P F G J,P B E G,N B D F,P D I M,P D G I,P J O Q,P G J O],[k A A E,k A A G,k A A I,k K O F,k J J D,k J F M,k K T G,k D R B,k G J L,k A O D,k F J O,k F L A,k E G E]),
  ([N F G J,N E F J,P D G I,P F J O,P J O Q,N B D M,N B D I,P D G M],[k A A E,k A A G,k A A I,k A A Q,k K O F,k B D E,k D O F,k B D D,k D I D,k G J M,k G L S,k D T K,k J G T,k F L B,k F M G,k E G E]), ([P G I L,P F G J,P J O Q,N J O R,P D G I,N B D M],[k A A D,k K O F,k K T G,k G M G,k J J D,k A J O,k D K I]),
  ([N A B E,P F I M,N F I J,N B D M,P E G J,N E F J],[k A A I,k A A L,k A A M,k K O F,k A S T,k B T S,k E F D,k D A D,k G L T,k G M E,k D O S,k J B G,k G M F,k D A B,k G K B]), ([P F I L,N A D M,N F M Q,N J O R,P J O Q,P A B E,P D E F],[k A A D,k K O F,k E D O,k F F I,k G F S,k J J F,k D I A,k G D F,k G F B,k D J E,k J D L]),
  ([P M Q R,N F M Q,N B D M,N E F G,P J O Q,P E G J,N E F J,P F J O,P D M Q,N I L S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k B A B,k B S K,k E R E,k J T D,k D E A,k A A J,k B O M,k E F D,k E F J,k I Q A,k J I G,k J J E,k B K M,k G F L,k K T L,k J T A,k G B E,k K T M,k A I K,k D J L,k J F O,k G F G,k D A I]), ([N F M Q,P E G J,N B D M,N E F J,P D I L,N E F G,P J O Q,P F J O,P D M Q,N I L S,N B D F],[k A A A,k A A E,k A A I,k A A L,k A A M,k K O F,k B F L,k K T O,k B O M,k E F D,k B L O,k B F I,k E G E,k J J E,k E E S,k B L T,k E Q I,k J J G,k G M D,k B L S,k D O S,k J F O,k K I S,k A S O,k G B D,k A S M,k D A B]),
  ([N F I L,P B E F,P A B E,P D I L,N I L S,P F M Q],[k A A E,k K O F,k D O T,k J J K,k G B D,k E G F,k E Q I]), ([P L M Q,P D E I,P L O R,P A B E,N B D F,P Q S T,P F I L,P D I L],[k A A A,k A A I,k A A K,k A A L,k A A M,k K O F,k A A J,k E F Q,k F G T,k F J O,k I K O,k D I Q,k D F D,k G A R,k J G M,k E O Q,k J L J]),
  ([P B E F,P A B E,P B G J,N B D F,P F M Q,P D M Q,P L O R,P Q S T,P D I L,N I L S,P F O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k G A G,k K T R,k E M B,k B K J,k A J O,k A A J,k B Q T,k E F J,k E F Q,k A A O,k A R G,k B M A,k E K I,k K R K,k B E B,k B K M,k J D A,k B Q R,k A G F,k E L T,k J T A,k D E I,k E E K,k E G K,k D Q K,k K T S,k B M T,k K T E,k E G E,k B M S,k E R E,k F L A,k A E E,k I A G,k I A M,k D I Q,k G B T,k G F E,k D J E,k J D T]), ([N B E F,N E F J,N B D M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k D I D,k D E D,k A A J,k E F L,k E F Q,k A A O,k J F R,k F F I,k A I M,k D I A,k D I Q,k J G M,k J G O,k F G B,k F K T,k I S R,k I A G,k D E I]),
  ([P A B E,P F I L,P B E F,N B D F,P D M Q,P L O R,P Q S T,P D I L,N I L S,P F O Q,P D G I,P J O Q,P D E F,P D E I],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k K O F,k K T S,k A A J,k E F J,k A R G,k E G E,k B K M,k A L I,k A Q I,k E R E,k J T A,k F I T,k A E E,k G F B,k K T M,k K T F,k A T S,k K T T,k D I K,k D K I,k J E A]), ([P F I L,N E F J,N B D M,N B D F,P D G I,P J O Q,P F G J,P D M Q,P Q S T,P D I L,N I L S,P F O Q],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K O F,k L A A,k D E D,k A A J,k E F D,k E F J,k A R G,k B E G,k G M F,k B K M,k B E F,k J T A,k G M B,k K T K,k I S R,k D R B,k E E A,k D E I,k L A B,k D A D,k G M E,k J B G,k D A B,k G J L,k K T I,k F J M,k D R O,k G K B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N E F J,P F J O,N B D F,P D M Q,P Q S T,P D I L,N I L S,N B D M,N B D I,P D G I],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L A A,k A A J,k B Q T,k E D F,k E F D,k E F J,k E F Q,k A A O,k A R G,k B L Q,k B M A,k B K M,k B Q R,k K A J,k A Q I,k A R E,k K T E,k B L B,k J T A,k E G K,k B F T,k A I F,k B F L,k K T J,k B F D,k B M T,k G M A,k B F K,k A S J,k L A D,k D O S,k J F M,k J F O,k J F R,k G L T,k D R O,k A S M,k D F G,k J I G,k K T Q,k B M S,k K T R,k E G E,k D A B,k F K G,k G K S,k E E Q]), ([P D E I,P E M Q,P E I L,P D I M],[k A A E,k A A G,k K O F,k A L I,k F G T,k F I T,k E G E]),
  ([P F J O,P D I L,N B D F,N I L S,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k K Q F,k K R K,k K S F,k B K J,k A A J,k E F J,k E F L,k E F Q,k A A O,k A R G,k B L Q,k B M A,k E K I,k K F J,k B K T,k B K M,k K A O,k F T O,k B L B,k J T A,k B F G,k B F D,k K S E,k K T E,k L A E,k A T L,k A T O,k F F S,k J B D,k J E I,k F O R,k A T M,k D E A,k L A F,k J G O,k K S K,k D E I,k D F D,k F O L,k K T K,k J D F,k J D J,k D K I,k E E A,k E S E,k F I S,k F I M,k G G A,k I A D,k G K M,k A D M,k J F R,k E E Q,k D B K,k I A E]), ([P E I J,N B D I,N F G K,P B F J,P D I L,P L O R,N B I J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A J A,k F G S,k B A A,k A A J,k E F Q,k A A O,k A I R,k J D F,k J D J,k A F A,k F I M,k E S E,k F I S,k D F Q,k G S D,k G G A,k I A F,k G D A,k D T K,k D A I,k G J K]),
  ([P E I L,P F G J,N E I J,P D M Q,P B F J,N B D M],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k D E I,k E F D,k G M E,k F G T,k A J D,k G K A,k E G E,k A J B,k E R E,k A J K,k G F R,k G M F,k G D D,k J F O,k D A I]), ([P A B F,N I M Q,N F G K,P E F J,N E I L,N G O R,N A D M,P B F I,P F G I,N A D I,P A F I],[k A A I,k A A L,k A A M,k K O F,k A D A,k G F G,k G B F,k E A M,k G F K,k D Q B,k D J J,k J B G,k J B B,k J I F,k D G T,k D S B,k G B D,k G Q L,k D A B]),
  ([N E F G,N A D M,P E F J,N B I J,P B F G,N F G K,N G O R],[k A A I,k K O F,k D B T,k D O L,k G B Q,k G Q O,k G F K]), ([P M Q R,N G O R,P E G I,N E I L,P F G J,N B D J,P E F J,N B I J,N F G K,P B F I,P A F I,P D I M,P D M Q,N I L S],[k A A D,k A A G,k A A I,k A A L,k A A M,k D I R,k B B M,k E R E,k F D B,k F M T,k E D F,k A E E,k A I A,k J B E,k L A K,k D A I,k L A L,k G J M,k J B B,k B T T,k E A T,k G B E,k G F E,k D I O,k J D S]),
  ([P B F G,P L M Q,N B D L,P F G J,N B D I],[k A A A,k A A B,k A A I,k K O F,k G K T,k G J T,k B K J,k B L Q,k F M I,k E E Q]), ([P F G J,P E F J,P B F J,N B D I,P D I L,P A F I,P D M Q,N I L S,N B D M,P E F I,P J O Q,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A S G,k B K J,k E S G,k B B M,k A A J,k B Q T,k E F D,k A A O,k A R G,k B L Q,k B A B,k B K T,k A J L,k F J A,k B Q R,k A R E,k A R D,k G M F,k E E A,k J O I,k E E K,k A I F,k A I D,k J F O,k G M I,k L A I,k L A J,k L A M,k E G E,k E Q I,k L A O,k D A I,k D J J,k G D A,k J B B,k F M I,k D G T,k E B R,k G K R]),
  ([P L M Q,P A B F,P B F G,P D G I,P D I L],[k A A I,k K O F,k E Q I,k F L B,k G B F,k D T K]), ([P M Q R,N E F K,P E F J,N B D M,P A F G,P B E G,P J O Q,P D I M,P G J O,P D M Q,N I L S],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k E S F,k E R E,k F M T,k D E E,k A A J,k E F J,k A S K,k A E E,k J M T,k G R L,k B K M,k F E S,k A Q I,k J T A,k D T K,k K T F,k G M G,k B T T,k G K D]),
  ([N E I L,N B D I,P E F G,P D I L,P E F J,N B D M,P A F G,P J O Q,P G J O,P D M Q,N I L S],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k J B F,k E D F,k A R G,k D I K,k J B E,k D E E,k L A S,k G R L,k E G E,k E Q I,k F L B,k D R B,k D T K,k G B E,k G J M,k B T T]), ([P D I L,N B D F,N I L S,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k K Q F,k K R K,k L A G,k A A J,k B Q T,k E D F,k E F D,k E F J,k E F L,k E F Q,k A A O,k A R G,k E K I,k K F J,k E D A,k B E R,k B K M,k J G L,k B Q R,k K A O,k J T A,k E B M,k D D M,k D J S,k D Q K,k K S E,k G M I,k A E J,k A J L,k A T A,k G M F,k E B G,k J F O,k D F B,k L A I,k L A Q,k D E I,k A E I,k A S K,k E A J,k L A T,k F G T,k G M E,k I A O,k L A F,k E G E,k A I T,k D A D,k J E J,k E R E,k F M G,k D J E,k D I K,k J D O,k G F D]),
  ([N M Q R,N B D F,N I L S,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L B A,k B K J,k E G E,k A A J,k E D F,k E F J,k E F Q,k B L Q,k D B R,k D G E,k D M R,k G S O,k B L T,k B K M,k A B I,k A F D,k A F M,k A F Q,k F T K,k B L S,k J T A,k E M S,k F D O,k F E I,k E K K,k J B E,k J F R,k J J M,k D E E,k D F G,k I E S,k K O B,k I F G,k D I I,k B J F,k I F K,k D Q K,k D F R,k G L D,k G R L,k E B R,k E J K,k J O B]), ([N B D F,N I L S,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k L B A,k L B B,k B K J,k A A J,k D S T,k E D F,k E F D,k E F J,k E F Q,k A R O,k D G E,k D M R,k D M S,k J T D,k I F D,k B K M,k I R J,k A F E,k A F Q,k F T K,k B R S,k G K G,k J T A,k I F A,k I F F,k B M M,k B A S,k B E I,k D E R,k D F L,k A L F,k A M T,k J B E,k J F O,k J F R,k J J M,k D E E,k D F B,k D F G,k D F O,k I E S,k I F E,k I F G,k D D E,k D I I,k D Q S,k D Q K,k I J O,k G R L,k G S J,k B M K,k I M S,k E B S,k D T K,k J O I,k D O L,k E R I,k G K F,k J M S,k E A E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P B D I,N I M Q,P G J O,P A B D,P D G I],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A F E,k E F Q,k E K I,k I F A,k I F K,k B A S,k D F R,k D E R,k E J J,k A L F,k J M T,k J B I,k D S Q,k D E M,k I F B]), ([N E I L,P D L M,P A B D,P G J O,P D G J,P D G I,P F I L,P F L O,N I L S],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k D S G,k L B D,k D S E,k D S F,k J B F,k A A J,k E F Q,k A A O,k B G F,k D I K,k E S O,k J L G,k J L J,k J B I,k B G J,k A E K,k E J A,k E J E,k E J G,k I A K,k I E B,k I K M,k I Q I,k D R B,k E S R,k D S Q,k G B K,k G G E,k D A F,k G O Q]),
  ([P M Q R,P D G I,P G J O,P A B D,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k K B L,k K O F,k L B D,k J T D,k A A J,k E F L,k B L O,k A B B,k A E R,k L B E,k A B A,k A B R,k A F L,k A F O,k A G G,k D G G,k D J L,k D J M,k A L R,k D F R,k A R E,k B E F,k D K O,k E I O,k G S F,k I D S,k D G B,k B G E,k E R S,k L B F,k I S R,k D E I,k I A G,k A D Q,k E I T,k E J A,k E J B,k E R E,k J J D,k J L F,k J L G,k I M I,k E G A,k J S E,k J M I,k B I T,k J S K,k E F A]), ([P D G I,P G J O,P A B D,N I L S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A Q,k K O F,k L B D,k L B G,k B L Q,k A B B,k A E R,k E G E,k A B R,k F L B,k D T K,k E G O,k D K O,k J F M,k J G F,k E S I,k E I O,k E R Q,k G B J,k I S R,k D F R,k D E I,k I D S,k I G F,k F G T,k L B F]),
  ([P L M Q,P G I L,P B D F,P A B D],[k A A D,k A A I,k K O F,k E S T,k F Q K,k G B L,k D K M,k D L D,k E I A,k J I O]), ([P D F G,N D F L,P A B D,P B D F,P G I M,P M Q R,P F J O,N J O R,P D E J,P L O R],[k A A D,k A A G,k A A K,k A A M,k E G T,k E I B,k A A J,k J K J,k J K G,k I D R,k D S Q,k J G T,k E T K,k A E O,k G G I,k G D I,k I J D,k D G Q]),
  ([N D F G,P G I L,P A B D,N J O R,P B D G,P M Q R,P G J O,N D G L,P D E J,P L O R],[k A A D,k A A G,k A A K,k A A M,k A A Q,k K O F,k D K M,k A A J,k D K O,k B B T,k J F F,k F R F,k F R J,k I E I,k D S Q,k J J D,k E S S,k G G B,k G G G,k I J M,k G D I,k D G Q]), ([P G J O,N I L S,P A B D],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A Q,k K O F,k L B D,k L B I,k A A J,k B G M,k B L O,k A E T,k A Q A,k D F Q,k D L R,k D L T,k D M B,k G R L,k D M D,k A F B,k J T A,k L B J,k B G T,k J S E,k G R T,k D Q K,k E G E,k E J Q,k B A I,k D E M,k L B L,k L B K,k E I O,k G E G,k J I L,k E T G,k D S Q,k I E I]),
  ([P G I L,P Q S T,P J R S,P F G I,P A B D,P B D F,P D G I,P E G I,P B G I],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A Q G,k K T G,k G K L,k E F D,k E F L,k E F Q,k A A O,k F G D,k G M G,k I A K,k J F J,k A Q E,k J J B,k D E G,k E L J,k E J B,k E I O,k E K I,k I I O,k A K M,k D G B,k J A F,k J S K,k B G E,k J M I]), ([P F L O,P E J O,P J O Q,P A B D,P B D F,P M S T,P L O R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K O F,k A E R,k A A J,k E F Q,k F D I,k J L G,k J L J,k I S R,k E J A,k E J E,k D E I,k I K K,k I A G,k D E M,k J B I]),
  ([P E J O,N D F L,P J O Q,P A B D,P B D F,P M S T,P L O R],[k A A K,k A A L,k A A M,k L B Q,k A E T,k E F Q,k I D R,k I D O,k D E M,k A T R,k J A G,k D E R,k A K M]), ([N F L O,N D F L,N I M Q,P B D F,P A B D,P F G O,P E G J,N E F L],[k A A A,k A A K,k A A L,k A A M,k E F D,k E F Q,k J A F,k J G M,k D E G,k G R K,k I D Q,k E I F,k D S B,k J I F]),
  ([P G O Q,N D I J,P E G J,N A F M,P A B D,N G O R,N I M Q,P D G O,P D E G,N D F Q],[k I K D,k I K J,k G G D,k D I O,k G J S]), ([N D F L,N I M Q,P A B D,N G O R,P E G J,P D G I,P B D F,P M S T,P I O Q,P L O R,N I L R,P F G O,N J O R,P J O Q],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L B R,k G S F,k A A J,k E F D,k E F Q,k A A O,k D E O,k D J E,k J E Q,k A K S,k A L D,k D E R,k A K M,k L B S,k B E I,k E S O,k J L G,k J L J,k E I G,k G E F,k E J A,k E J E,k G D M,k I A G,k D F T,k J B G,k D E G,k G R K,k J G O,k E S R,k L B T,k D S B,k I E T,k E K I,k G G F,k G J S,k G B T,k D A B]),
  ([P M Q R,N I L S,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k K B L,k K O F,k L B D,k L B M,k J T D,k J R R,k A A J,k B Q T,k E D F,k E F D,k E F J,k B L O,k B L Q,k B M D,k F T T,k A B B,k A E T,k B G Q,k E E T,k B Q M,k B K M,k E G G,k A B A,k E E I,k E G I,k J S T,k J T A,k B M M,k E G M,k B J Q,k D K I,k D M I,k D R O,k E A J,k B J O,k E F A,k A J O,k A Q A,k B A B,k B B M,k E G Q,k L B O,k D K T,k E E A,k L D A,k A D O,k E I O,k E Q S,k B E F,k J G G,k J I K,k I G M,k D J M,k D S B,k A S M,k A F L,k D E G,k E K I,k I E T]), ([P D F L,P B D F,P A B D,P L M Q,P E G J,N D F G],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A F T,k E I O,k B K J,k A E T,k A A J,k E D F,k E F D,k E F L,k A A O,k B L Q,k E K T,k B K T,k E L D,k J G G,k A R E,k F T O,k I G M,k A R G,k A S M,k D E G,k G S L,k E E Q,k B F A,k E T L,k D L J,k G D L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N I L S,P A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k K O F,k L B D,k L B M,k L D B,k B K J,k A A J,k E F D,k E F J,k B L Q,k B M D,k E E T,k E G E,k B K M,k E G G,k L B J,k B L B,k J T A,k D T K,k E E A,k D R O,k E G O,k L D D,k L B R,k B A Q,k D E L,k F G T,k J B G,k D E G,k G S E,k E E Q,k E T L,k F R K,k G D L,k G R K,k D L I,k E I I,k J I R]), ([P L M Q,N F I Q,P A B D,P J L M,P B D F],[k A A A,k A A B,k A A I,k A A K,k J I R,k L B J,k B K J,k A A J,k E E A,k E T L,k F T K,k G D L,k D L I]),
  ([N J O R,N B D G,P B D F,P M Q R,P G O Q,N F M Q,P J O Q,N F I M,P A B D,N D F J,N G J R],[k A A G,k D L L,k B J O,k J I G,k D F T,k F A E,k I J B,k G G K]), ([N B D G,N J M S,P B D F,P M Q S,P G O Q,N F M Q,N D F L,N F L O,P E G J,N E F L,P A B D,P D E G,P M S T,P A D I,P M Q R,N F I M,N D F J,N G J R],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k J A E,k A A J,k E F J,k B E G,k E E T,k B K M,k A O A,k L D G,k D G E,k J T G,k E K L,k I B B,k J O M,k D F T,k I J B,k I K D,k G G K,k F A E]),
  ([N D F J,N E F L,P B D F,P A B D,P E G J,N D F L,P M Q R,P M Q S,P G O Q,P D E G,P A D I,N F I M,N G J R,N F I T,N F I S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k A B B,k A K T,k G S E,k B K J,k J K R,k A A J,k B S E,k E F J,k B E G,k B L Q,k A K S,k B K T,k B K M,k B E J,k E E Q,k F T O,k B L B,k B E I,k D L J,k D K G,k D L I,k E M K,k J K M,k A J G,k E G G,k J L T,k L D I,k E J O,k G D K,k J O M,k G G S,k D J J,k F A E,k J I F]), ([P D F I,P E G J,P B D F,P A B D,N D F L,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k K B L,k K O F,k A F O,k E I F,k E I G,k E I I,k E I J,k E I K,k E I L,k G B B,k A M R,k G S E,k B K J,k A E T,k A A J,k E F J,k B L Q,k B E I,k E B L,k I E T,k B G O,k B K T,k I E S,k B K M,k E E Q,k E K Q,k D S B,k D T K,k A T R,k L D F,k I O R,k E G O,k D E R,k E G E,k E G F,k A K M,k F T Q,k L D J,k E I M,k G D L,k J I I,k E T Q,k D K T,k B J O]),
  ([P E G J,P D E G,P A B D,N D F L,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k G S E,k L D K,k B K J,k G S F,k B A B,k G R M,k A A J,k E F J,k E F L,k E F Q,k E G L,k A A O,k B L O,k B L Q,k B M I,k B M J,k B G O,k G R K,k B K M,k B S F,k D L E,k E E Q,k F G G,k B R S,k E E A,k E S G,k F R O,k J G K,k J G M,k J G O,k F R R,k F R K,k F R L,k E E I,k F R Q,k G B J,k B J F,k J L J,k B G K,k E S R,k E G E,k E G G,k B J G,k E E T,k E J E,k F S E,k J M M,k B J O,k E J G,k D F T,k L D A,k L B T,k I Q F,k D S B,k I E T]), ([N B D G,N B D L,N D L O,N E J K,P B E G,N A F I,P G J O,N D F Q,N D F M],[k A A D,k A A I,k A A M,k A A Q,k K O F,k D F Q,k D F R,k I A K,k I K M,k D R B,k D S Q,k G B K,k G O Q,k D A F]),
  ([P D L O,N D F M,P B D F,P M Q R,P L O R,P A B D],[k A A K,k A A L,k A A M,k A A J,k B R R,k E G L,k I Q I,k I J E,k E J G,k J M M]), ([N B D G,N A F I,N E J K,N E G J,N D F Q,N D F M,P A B D,P B D F,P M Q R,N I M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k B K J,k A A J,k E F L,k E G L,k D F R,k D I K,k D R G,k F T T,k K F K,k J S D,k J S E,k D R K,k L D O,k I A L,k K A G,k D R R,k I J A,k I K B,k I K I,k E S S,k J M M,k G G D,k G G E,k E J G,k D G E,k L D M,k I Q D,k D R O,k K A B]),
  ([P F L O,P M Q R,P A B D,N E G J,N E J K,P B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k K O F,k B E I,k D E M,k A A J,k D S K,k D R G,k B L O,k B E J,k B K O,k J S E,k B E O,k B L B,k E S O,k J K G,k J L G,k J L J,k F S E,k D R K,k A E K,k E I B,k E J A,k E J E,k D K M,k L D Q,k A B F,k G B J,k G E D,k G E E,k D L T,k D M B,k F Q L,k E G G,k F Q R,k J T G,k D K I,k L B L]), ([P G I M,N J O R,P B D F,N D F L,P M Q R,P A B D,P D E J,P L O R,P G J O,N D G L,P B D G],[k A A D,k A A I,k A A K,k E J J,k A E T,k D L T,k G R L,k L B L,k D Q K,k L B K]),
  ([N G I M,P G J O,P M Q R,P A B D,P B D F,P J O Q],[k A A G,k A A I,k A A Q,k K O F,k J M T,k B I A,k B L O,k F S E,k D T K,k J F T,k E G O,k D K O]), ([P A G I,P G I M,P I M S,P G I L],[k A A E,k K O F,k E T E,k E T A,k E G G]),
  ([P G J O,P M Q R,P B D F,N D F L,P A B D,P D E J,P L O R,N F L O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k I D R,k I D S,k A A J,k E F J,k B L O,k F T T,k D S Q,k D F R,k B K M,k J O A,k L D T,k E J Q,k E J J,k L D S,k D L T,k F R D,k J T G,k D K O,k L E A,k E I B,k E I D,k G B L,k D L D,k D L E,k J K B,k J L M,k E G G]), ([P D F G,P F I M,P I M S,P F I L,P A B D,P B D F],[k A A E,k K O F,k E I B,k E I D,k J K B,k J L M,k E G G])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P G I M,P I M S,P A B D,P B D F,P B E G],[k A A D,k A A E,k A A I,k K O F,k F D L,k B L O,k D R B,k L E A,k G B L,k D L D,k D L E,k L E D,k D K M,k F Q L,k F Q R,k E G G]), ([N L M S,P M Q R,N E G J,P A B D,P B D F,N E J K,P J O R],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A Q,k K O F,k E G G,k A A J,k D S K,k D I K,k B L O,k K A B,k B K O,k B L B,k J T G,k D R K,k L E E,k D M B,k D T O,k E G O,k D K O,k J F G,k E S L,k J M G,k G B J,k E J B,k D F R,k I A L]),
  ([P M Q R,N E J K,N E G J,P A B D,P B D F,N D F L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D R,k B K J,k D E M,k A A J,k D S K,k E G L,k D I K,k B L O,k B L Q,k F T T,k K F K,k D L O,k B K O,k D L M,k F T K,k L E B,k D R K,k D R O,k D R Q,k J T G,k L E F,k L E E,k B G D,k B R K,k B R O,k D M B,k D T O,k B G B,k B G G,k K I I,k E G O,k E J A,k E J E,k E G M,k D K O,k B Q K,k F Q T,k K A G,k D R R,k J K L,k E I K,k D L D,k D L E,k E S J,k F S E,k G B J,k L D Q]), ([P F I L,P L M S,P D E J,P L M Q,P A B D,P B D F,N E G J],[k A A A,k A A B,k A A I,k A A K,k A A Q,k K O F,k L B J,k B K J,k A A J,k A A O,k E S I,k F R S,k J L I,k D L T,k B K T,k E J E,k G B J,k F T O,k I K O,k D F R,k D R L,k I F K,k I K L,k D R O,k K A E]),
  ([N F I L,P L M Q,P D E F,P F G I,N G L O,P D G I,P D E G,N E G J,N B F L,N D F L,P F G J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K O F,k A J M,k A O A,k B K J,k E B G,k J F M,k A A J,k E F Q,k B L T,k D R O,k F T K,k J A Q,k D R K,k D E M,k F Q S,k K D F]), ([P D E G,N D F L,P B D F,P A B D],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A B B,k L D L,k A E T,k A A J,k E F J,k B L Q,k B A J,k D R G,k B K M,k D L M,k B A I,k J S E,k B L B,k D E M,k L E G,k D R K,k E G E,k E M L,k L B J,k B I F,k D L T,k D T K,k B I E,k E G O,k D K O,k F Q S,k L E J,k E S I,k L E I,k G B J,k K A B,k D F R,k D R O,k I D S,k I F K,k J L J,k I K O,k E J E]),
  ([P D E I,P M S T,P A B D,P B D F,P E I L],[k K O F,k L D E,k I A G,k I R Q,k A G B,k E L O]), ([P E F L,N D F L,P B E F],[k A A K,k A K M,k G K K]),
  ([N D F L,P B D F,P A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k K O F,k L E K,k A E R,k E F D,k D E G,k L E M,k J B G,k I S R,k D E I,k F I A,k L E L,k E G G]), ([P G J O,P D G I,P A B D,P B D F],[k A A I,k A A Q,k K O F,k A B B,k L E O,k B L Q,k A B A,k E I O,k J G F,k D D K,k D K O,k A D L,k E G O,k E O R,k D T K]),
  ([N G J O,N J O R,P B D F,P A B D],[k A A I,k A A K,k A A L,k A A M,k K O F,k B J Q,k D R O,k E A J,k L E O,k A E T,k E D F,k E F D,k E F L,k B L O,k B L Q,k B J O,k E G Q,k A F T,k E I O,k D K T,k L D D,k E L D,k B E F,k J G G,k J I K,k I G M,k D J M,k D S B,k A S M,k A F L,k D E G,k E K I,k I E T]), ([N J O R,P B D F,P A B D],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E O,k L E R,k A E T,k A A J,k E F Q,k B G M,k B L O,k B L Q,k E I O,k G E G,k L E Q,k B E F,k J G J,k D F Q,k D L T,k D M B,k G R L,k G R S,k B E G,k L B J,k B G T,k D Q K,k A T G,k E B G,k E J Q,k J I L,k D E M,k E T G,k D S Q,k I E I]),
  ([P B D F,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E O,k L E S,k B K J,k A E T,k A A J,k E D F,k E F D,k E F J,k E F L,k E F Q,k E G L,k A A O,k B L O,k B L Q,k K F K,k A F T,k E I O,k G E I,k B K T,k B K M,k B S F,k E L D,k B E F,k D Q O,k J G G,k J G J,k F T O,k E T Q,k J T I,k B Q Q,k I G M,k D J M,k D L E,k G D L,k A S M,k A T G,k A F L,k G B L,k A O L,k D L J,k D E G,k D E M,k E K I,k E K O,k A T K,k B F A,k I L D,k E E Q,k K A B,k K A G,k K A D,k G S L,k B R O,k E T A,k D R R,k K I I,k D T K,k E G J,k E G O,k E T R,k D K O,k J I J]), ([N E G J,N G J Q,P F G J,N F L M],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A Q,k K O F,k D R R,k A S G,k B K J,k A A J,k E G L,k A A O,k K F K,k B K T,k K A G,k F T O,k B F A,k D Q I]),
  ([N J L M,P E G J,P E F I,P B E F,N E G K,P A B D,P D L M,P D E G,P J O R],[k A A I,k A A K,k K O F,k A A J,k B L Q,k K A B,k E E Q,k E L A,k G S L,k G K S,k E Q J,k D A B,k G B D]), ([N L M Q,N E F G,P A B D,N F L M,P D E G,P J O R,P F G J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k L E T,k E D J,k J I J,k B K J,k B B M,k A A J,k E F D,k E F J,k E G L,k B E F,k B L O,k K F K,k L F A,k B K T,k B K M,k D Q A,k J F S,k J G A,k F T Q,k B L B,k F M K,k J T G,k B I J,k A S O,k D F B,k D G T,k D O K,k A S M,k B D Q,k J R B,k D O M,k I K F,k I K G,k L F B,k B F A,k K G T,k E K I,k E K L,k I F E,k I J R,k D O L,k F A E,k J T T,k J O R,k G G M,k E K R,k D G L,k I R I])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P J L M,N E F G,P I Q S,P A B D,N D I J,P L M Q,N F L M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k K O F,k L E T,k B F A,k B K J,k B O G,k A A J,k E F D,k B E F,k B L O,k B L Q,k K F K,k K G T,k F T G,k J R S,k J G A,k D Q O,k B R M,k E K I,k E K O,k B Q O,k D F B,k A S R,k E G J,k I F E,k I L E,k B S B,k D O L,k J O S]), ([P F G J,P D E F,P A B D,N F L M,P J O R],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k A A J,k E F D,k E F J,k A A O,k B E F,k B L O,k B L Q,k K F K,k B K M,k B S F,k J G A,k F M K,k J T I,k B Q Q,k D F B,k G R Q,k A J T,k L F D,k B R M,k L F E,k E E Q,k F J E,k G S M,k K A D,k F M L,k B S B,k E G J]),
  ([P L M Q,P D I L,P B F G,N F J O,P F J L,P J O R,P A B D,P D Q S],[k A A D,k A A K,k A A L,k A A M,k A A Q,k K O F,k A A J,k E D F,k A A O,k F M L,k I K S,k K F K,k B E R,k B S F,k B R M,k B Q Q,k E G J,k B S B,k E L Q,k K A D,k A G M,k G R A,k D F Q,k D A K,k L A R]), ([N G I L,N B D I,P E F G,N E F K,P B E G,N A D I],[k A A I,k D R B,k D T K,k G B E,k G J M,k B T T]),
  ([P D I L,N J Q R,P D F J,P A B D,P D E F,P L M S,P E F G,P G J Q,P D E G,P B F G,P F J L,P J O R],[k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k A K A,k F K I,k A A J,k E D F,k E G L,k E K I,k E Q J,k I Q M,k I S O,k K F K,k K E J,k B Q L,k F K M,k B R O,k A K D,k L F G,k F I A,k B R K,k E F S,k J B E,k K I I,k E G M,k B Q K,k F G Q,k D I K,k L F I,k F L D,k J Q O,k D F Q,k G R L,k E J S,k E K E,k D Q L,k J R O,k I J K]), ([N J L M,P D E F,P A B D,P D F J,P J O R,P E F L,P D E G,N F G J],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k A A J,k E F J,k E G L,k B D E,k D J G,k D O F,k A A O,k B L A,k B L Q,k K F K,k B Q L,k K A B,k B K M,k B D D,k F T O,k E B R,k K A F,k K A G,k B M B,k B R O,k F F T,k J T I,k E A K,k L F J,k D G E,k G S I,k G S J,k I E S,k E K L,k E K O,k E A O,k D D B,k D Q I,k D Q L,k D Q T,k I L A,k I L F,k I J S,k J K A,k K A E,k K I I,k E G M,k B Q K,k I R D,k E K R,k J T T,k E D J,k F S K,k J Q E,k D T K,k E R J]),
  ([N D I L,P O Q S,P G J L,P J L M,N F L M,P A B D,P I M S,P D E F],[k A A D,k A A I,k A A M,k A A Q,k B F A,k D G E,k D M Q,k I E S,k B F B,k E K L,k F T A,k D Q S,k I B M,k D Q G,k J J S,k D F R,k G R L,k J O T,k E J L]), ([P D I L,P D G I,N E G J,P G J L,P J L M,P J O R,P E F J,P A B D],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A Q,k K O F,k B J B,k A S F,k A A J,k E D F,k E F J,k D I K,k A R G,k E K I,k B J A,k B K M,k A G G,k J T G,k D F R,k F L L,k F L S,k E G G,k J A O,k E Q R,k F L J,k L F I,k B G S]),
  ([P D E F,N F L M,P A B D,P J O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k L F F,k B K J,k A A J,k E F J,k E F Q,k A A O,k B E F,k B L O,k B L Q,k D F A,k D O F,k B K T,k B K M,k J G B,k D Q O,k A J T,k F T O,k B L B,k J T G,k J T I,k D F G,k E A E,k L F K,k B F A,k F G K,k D Q I,k G R L,k L F M,k D B R,k D G E,k I E S,k L F L,k A D S,k E K L,k D Q S,k E G M,k I B L,k I B M,k E T F,k D T K,k D F R,k J O B,k F E T,k E D J,k J O T,k J Q I,k J J T,k D F O,k I J L,k I K A,k G G L,k F A E]), ([P E F K,P I M S,P D E I],[k A A E,k A A I,k A A L,k A A M,k K O F,k E D F,k B L O,k J B E,k J B K,k F I A,k F I G,k E G G]),
  ([P G J L,N G I L,N B D I,N A D I,N E F K,N E I M,P J L M,N F I M],[k A A Q,k I T Q,k J F G,k D I K,k D O F,k L F I]), ([N G J L,N A D I,P E F I,N F G K,N E G K,N D I J,P D E F,N B D I],[k A A I,k D B Q,k B L B,k D R K,k E A E,k G J S,k G R Q,k D A B,k D G T,k G B D]),
  ([P G I L,P D F J,P J L M,P M S T,P D E F,P I M S,P I L S],[k A A A,k A A D,k A A I,k A A L,k A A M,k K O F,k B I I,k E F J,k B I A,k B I L,k B K M,k F L J,k B L B,k D B L,k G R L,k E Q E,k D Q G,k I A S]), ([N B D I,N G I L,N E F K,N E I M,P J L M,N F I M,N D I J,P M S T,P I M S],[k A A I,k A A K,k A A L,k A A M,k K O F,k D G E,k D E E,k E F D,k B A R,k B E G,k A R G,k J B G,k D O S,k J F O,k E Q R,k L F R,k L F S]),
  ([P G J L,P M Q R,P A B D,N G M Q,P F O Q,N D I M,P M S T,P F G I,P D E F,P J L M,N F I M],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k B J B,k I B M,k J F G,k A A J,k E F L,k E F Q,k B E G,k D F R,k D O F,k J O D,k J F R,k F F A,k D F G,k J R G,k I B K,k D Q G,k I A T,k J J R,k D F O,k I J L,k I K A,k G G L,k F A E]), ([N L M S,P J O R,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k L D E,k L E T,k E G G,k A A J,k B Q T,k E F D,k E F J,k E F Q,k B L O,k K A B,k B O O,k B K M,k B K S,k B L B,k E T Q,k F M K,k F Q D,k F R R,k J T G,k J T I,k B L K,k D E I,k D F D,k B O D,k F I G,k L F Q,k F K D,k F K F,k B O B,k J B M,k D E E,k J G A,k J G B,k B E I,k D E G,k L F O,k D F B,k D F G,k D F L,k L F T,k B I F,k D R B,k D T K,k L G A,k B I E,k F G J,k E K I,k E K L,k E K O,k I E S,k I F E,k I B A,k I L G,k D Q S,k D D D,k E G E,k J Q I,k L G B,k E A E,k G D Q,k D O J,k D O L,k I B G,k J O R])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N G J L,N F G Q,N J Q R,N D I J,P D E F,N J L R],[k B J G,k E A F,k B J R,k G R Q,k D O M]), ([P J L M,P D E F,P L M S,N F I M,N D I J,P D F L,P D F G,P F L M,P A B D,P I Q S,P I M S,P B E F,P D F J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k B E E,k F F T,k I R E,k F K I,k B K J,k A A J,k E F J,k E G L,k B E J,k E B G,k B K M,k E B K,k F T K,k B L I,k D Q G,k G J R,k G R L,k E K L,k E K O,k E K R,k I L G,k J T S,k E G E,k J T T,k I J R,k I J T,k D Q Q,k B Q A,k L G E,k F L L,k J O T,k D F R,k E J L]),
  ([P B D I,P D F L,P F L M,P D F J,P F J Q,P D I S,P A B D,P I Q S,P I M S],[k A A E,k A A L,k A A M,k E K R,k E K O,k E K L,k E G L,k I L G,k I J S,k E G E,k J T T]), ([N F G J,P J O R,P A B D],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k L E T,k L G D,k B B L,k A A J,k E F D,k E F J,k E G L,k B D E,k D J G,k D K O,k D O F,k B L Q,k K F K,k B M B,k D F D,k B K M,k B D D,k F J Q,k B L B,k F M K,k F Q D,k J T I,k D F G,k B E J,k D O S,k E A E,k D E I,k B E I,k F I A,k L F Q,k D F L,k J B G,k D E E,k D E G,k F F L,k L F O,k F F T,k I R E,k A S Q,k D I F,k B A K,k L G F,k D S M,k E B R,k K A G,k A T J,k D R R,k D Q L,k L F J,k L G G,k D G E]),
  ([P J O R,P A B D],[k A A A,k A A I,k A A K,k A A L,k A A M,k K O F,k L D E,k L E T,k L G D,k L G I,k A A J,k B Q T,k E F D,k E F J,k E F Q,k E G L,k B L O,k B L Q,k K F K,k B M B,k B Q L,k B O O,k B K M,k B R O,k B K S,k F M K,k F Q D,k F R R,k J T I,k B L K,k D E I,k D F D,k F I A,k L F Q,k F J Q,k F K F,k J B G,k D E E,k D O S,k J F O,k J F R,k B E I,k B E M,k D E G,k G R Q,k L F F,k F F L,k D F B,k D F G,k D F L,k D F M,k D G T,k A O Q,k L G F,k E E Q,k K A G,k L F B,k F J E,k D R R,k K A D,k F J I,k K I I,k B Q K,k E G M]), ([N E F G,P E F I,N B I J,N J O R,N I M Q,P J O Q,N E G K,N B D M,N A D M,N A D I,N G O R,N F G K],[k A A I,k A A M,k K O F,k D O L,k D B T,k D G T,k G F M,k G B D,k J I F,k J I G,k D A B,k D S B,k D Q K,k G Q L,k G B Q,k G F K]),
  ([P E F G,N I M Q,N A D M,N G O R,N B D I,N G I L,N A D I,P F G J,P D M Q,N E I J,N B D M,N J O R,P D E F,P J O Q,N B I J],[k A A I,k A A L,k A A M,k A S J,k G K F,k E D F,k F F S,k D J S,k L A J,k D I Q,k J B B,k J B E,k E A T,k B T T,k L F I,k G F E,k D I O,k J D S]), ([N F I L,N E G K,N J O R,N I M Q,P J O Q,N E F G,N B D M,N A D M,N A D I,N G O R,N B I J],[k A A I,k A A L,k D O S,k D R S,k L G K,k J F O]),
  ([P F I L,N B D M,P E G J,N F I J,P J L M,P D E F,N A D M,N J O R,N F M Q,P J O Q],[k K O F,k B E A,k K T M,k B E G,k F F R,k K T L]), ([P D I J,P J O Q,N J O R,N G O R,P E G J,P J L M,P D E F,N B D I,N G I L,P F G J,N E I J,P D F M,P L O R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D S D,k B K J,k E Q G,k G S F,k A A J,k E F D,k E F Q,k A A O,k I O D,k F M I,k I B Q,k F K Q,k I I B,k I I O,k E G E,k J G M,k F B R,k E R D,k F D A,k F L A,k F M T,k G L A,k L G O,k L G L,k J F O,k L G M,k A S O,k A S M]),
  ([N G J L,N B D I,P A B D,P D F J,P D E F,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k K O F,k L G J,k A K J,k B K J,k B G O,k D G E,k A A J,k E F Q,k B L Q,k E D O,k B K T,k E E A,k A R B,k A R G,k E E Q,k B L B,k B O S,k A L M,k A O J,k A R D,k B J F,k D R K,k B J G,k F I M,k F K Q,k A O M,k E E T,k B J O,k J D F,k J G M,k L G Q,k G R Q,k K R G,k D Q G,k D Q K,k F K G,k I M Q,k E G E,k E L K,k E R E,k F L A,k F M T,k L A A,k L G O,k J I G,k D O S,k G L T]), ([N F I L,N B D I,N J O R,P G J L,N E F G,P F G J],[k A A G,k A A I,k A A L,k A A M,k K O F,k B D G,k D G E,k D J L,k D O S,k E B G,k J F M,k E F D,k E F Q,k B D F,k A R G,k A F L,k D R O,k E E T,k J F O,k J F R,k K F I,k A S O,k D F B,k D G T,k D F G,k A S M,k F J D,k D A B,k E L T,k G B D,k D Q K,k A E E,k E Q I,k I M Q,k E F S,k E R E]),
  ([P J O Q,P F I L,N J O R,N F M Q,P D E F,N F I J,N E F J,N B D M,P M Q S,P D F J,N I M S,P F G J],[k A A E,k A A G,k K O F,k D Q K,k J J D,k B E G,k F R S,k I M Q,k D R O,k E G E,k K T L,k E R E,k K T M]), ([P E G J,P M Q R,P D F L,N E F I,N B D M,P D E F,P G J O,P F L M,N E F J,N E F L],[k A A G,k A A I,k A A M,k K S R,k J A E,k E F L,k E R E,k I M R]),
  ([N B D I,P D F J,P D E F,P A B D,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k A K J,k L D E,k L E T,k L G J,k A M A,k L G R,k B K J,k B B M,k D G E,k A A J,k E F Q,k A A O,k A Q A,k F F B,k B K T,k A R B,k A R G,k L G S,k A O J,k A R D,k B E G,k F F I,k A L O,k A O M,k B E F,k F I S,k F K T,k J D J,k J G O,k A S S,k A M Q,k D I A,k F J O,k F J Q,k I R T,k E G E,k E G F,k E G G,k F L A,k E L O,k F K D,k G M B,k G M F,k L G T,k D A J,k D S Q,k E E T,k L I A,k D R G,k J S E,k J S J,k K S S,k K R Q,k E R E]), ([P D F J,P F G J,P D E F,P A B D],[k A A A,k A A D,k A A I,k A A L,k A A M,k K O F,k L E T,k L G J,k L I B,k E F D,k E D O,k E K F,k E K I,k B L B,k G R Q,k I F G,k D Q K,k J J I,k G S J,k B J O,k J G D,k D O L,k D F B,k I F E])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N E I J,P E I L,P A B D,N A B E],[k A A E,k A A K,k K O F,k L D E,k D A D,k D E I,k F D Q,k G M E,k I R Q,k E G G,k E L O]), ([P E I J,P F L M,P D E F],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A Q,k I S R,k A A J,k E F Q,k A A O,k I A B,k J D J,k F I S]),
  ([P E F L,P A B E,N E F I,P F L M,P D E F],[k A A A,k A A I,k A A L,k A A M,k E M A,k E F L,k E F Q,k D I A,k F G B,k J G M]), ([P B D M,P F I L,P A B D],[k A A A,k A A E,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k L E T,k A A J,k E F Q,k A A O,k A G A,k F E J,k J G O,k D F D,k F J Q,k I R T,k E G G,k E L O]),
  ([P A B E,P D F I,P A B D,N E F J,P F I L,P D E F,P F L M,N D F G],[k A A D,k A A E,k A A G,k A A M,k A A Q,k K O F,k L E T,k L G J,k A O B,k L I I,k E O K,k F F I,k F J O,k I A J,k I B I,k G A L,k L I G,k E G E,k A I A,k D I K,k F L A,k L I A,k B G Q,k E E T,k E E I,k K T M,k K R Q,k E R E]), ([N F I J,P F G J,P A B D,P D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k K O F,k B B K,k L E T,k L G J,k L I D,k E F Q,k B L O,k B L Q,k D F D,k A M B,k D F G,k A K D,k A L S,k F F Q,k J F R,k J G B,k J G J,k F G S,k A O B,k F J O,k F J Q,k I A J,k I B I,k L I I,k L I J,k A M T,k E G E,k E G G,k A I A,k G M F,k K T L,k L I E,k F L A,k F K D,k D A J,k D R G,k D R O,k D S E,k J S J,k J J D,k K R Q,k D S Q,k E R E,k K S S]),
  ([P F G J,P D E F,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k L G J,k L I D,k L I K,k B K J,k A A J,k B Q T,k E F D,k E F L,k E F Q,k A A O,k B L Q,k E D O,k A M B,k A M O,k F R O,k J G O,k B Q R,k J G I,k A F K,k A F Q,k E S R,k F K T,k E E K,k L I F,k D F Q,k D G E,k A O R,k I A M,k D E I,k I A K,k G G F,k I A G,k D R B,k A D J,k J B G,k J B I,k G J L,k D B A,k D B D,k D A B,k D I K,k G B T,k G S E,k D J A,k E E Q,k I A I]), ([P E G J,P A B E,P L O R,N F J K,P A F G,P B F G,P I L S,P D E G,P G J O,P G J L],[k A A D,k A A I,k A A K,k A A M,k A A Q,k K O F,k F G O,k I I F,k G S L,k B A B,k J B F,k A A J,k A A O,k B L Q,k E D A,k F G D,k E M F,k E R D,k J B T,k D T K,k K S I]),
  ([P E I L,P F J O,P E F G,P A B E,P L O R,P D I L,P B E G,P A B D,P D E I],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k A L E,k A A J,k E F D,k E M F,k F I A,k I A O,k I R Q,k F I M,k A I O,k E G G,k J D D,k D K B,k E L O,k B D D,k J O Q,k A G L,k E M E,k D F Q,k A Q B,k E O R,k F M B,k G A M,k J A R,k D I D]), ([N J O Q,P A B E,P D F I,P A B D,P L O R,P D E J,P E F G,N F J K,P B E G,P D E I],[k A A D,k A A I,k A A K,k A A M,k K O F,k A A J,k D S Q,k E D A,k B L Q,k I F B,k L I O,k J B D,k D I D,k E L R,k E L S,k G A M,k D T K,k E A O,k E O R,k D F Q,k E J Q,k I E I,k E T G,k J Q R,k A E M,k E J S,k G B M,k I A R,k D O S]),
  ([N E F J,P J O Q,P A B D,P G J O,P E F G,P A B E,N F J K],[k A A A,k A A I,k A A K,k A A L,k A A Q,k K O F,k L E T,k L G J,k D I D,k D Q F,k A A J,k B L Q,k D F G,k D Q K,k E L S,k G A M,k J S E,k F K L,k I K R,k E A O,k E O T,k E G M,k D F R,k E Q F,k E J Q,k J R A,k I E K]), ([P B E F,P D G I,P E F G,P A B E],[k A A I,k K O F,k E L R,k G A M,k D T K,k E O R]),
  ([P E G I,P J O Q,P G J O,P Q S T,P D I Q,P D I L,P B E G,P A B E],[k A A E,k K O F,k E M D,k G B E,k A R G,k J M T,k E Q I,k E Q O,k E G E]), ([P A B E,P D E F,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k K O F,k L D E,k L E T,k L G J,k L I L,k B L O,k E D O,k B B L,k B D E,k D D K,k D F A,k D J G,k D O F,k D T T,k E A J,k B L B,k D F D,k B D D,k A J T,k J S E,k B J F,k A K D,k D F G,k L I M,k A K J,k D I K,k L I Q,k L I R,k F F S,k G R L,k B F O,k L I S,k B F M,k D I I,k I E S,k I F L,k E K I,k A Q I,k A G G,k K R T,k D F R,k A R Q,k F L R,k E G M,k L I T,k D R B,k F L B,k E G E,k E R E,k A E E,k K T F]),
  ([P D G I,P G I L,P B E F,P E F G,P J O Q,P A B D,P D I M],[k A A D,k A A E,k A A G,k K O F,k L D E,k L G J,k A Q I,k F L B,k F L D,k I S E,k E G E,k E G G,k F M G,k E L O,k G L S,k G M G,k J G T,k G K D,k D Q K]), ([P D I L,P J O Q,P A B D,P D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k L G J,k L I L,k L J A,k A A J,k E D F,k A R G,k B L O,k E K I,k B B L,k B D E,k D O F,k D T T,k D F D,k B D D,k J S E,k A K D,k D F G,k F G S,k L I E,k J B E,k B T T,k G J M,k D T K,k D T O,k L J B,k B G T,k D F Q,k G R L,k E J Q,k D Q K,k I E K,k I K R,k J R A,k E K A])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N D I L,P D E F,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k K O F,k L E T,k L G J,k L I L,k L J A,k D G E,k D M R,k I E S,k E F Q,k B L Q,k B D E,k D O F,k E A J,k B O S,k D A A,k D Q S,k J D A,k B D D,k G S I,k I F K,k E A F,k D F G,k E A O,k D B M,k D F R,k I F G,k A B D,k E J Q,k B F O,k D Q K,k B F M,k A S S,k G K D,k G R L,k G S G,k D D E,k E M M,k E J K,k E J L,k L B E,k E B R,k D T K,k E K K,k E R L,k J O B,k J O T,k E G E,k E G G,k J Q I,k L G B]), ([P D G I,P E F G,P E J O,N E F J,N F J K,P I O Q,P A B D,P D I L,P L O R,P G I L],[k A A A,k A A E,k A A K,k K O F,k L D E,k L E T,k L G J,k A Q B,k B D S,k A A J,k A R G,k E K I,k F L D,k I D K,k I S E,k D F E,k F M B,k E G G,k E L O,k A I F,k K R Q,k K S G]),
  ([P D E F,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L E T,k L G J,k L I L,k L J A,k L J E,k A A J,k E F Q,k E G L,k A A O,k B L O,k B Q J,k E D O,k B B L,k B D E,k D O F,k D T T,k A R G,k E K I,k L J D,k B L B,k D F D,k B D D,k J S E,k J S J,k A R E,k D S Q,k E D A,k A K D,k D F G,k B B B,k F G S,k A K J,k L I E,k J B D,k J B I,k B T S,k D Q L,k D A F,k G J M,k D T K,k D T O,k L J F,k B G T,k D F Q,k E J Q,k I E I,k J Q R,k J R A,k E J S,k E K A,k I A Q,k I E L,k I J K,k I K S,k E T J,k E F S,k G G J,k J R O,k G O Q,k E K E,k I Q R]), ([P B D G,P G I L,P A B D],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k L J G,k A F A,k E D F,k B G M,k D E E,k F D J,k J B E,k I S Q,k D E I,k F I A,k I A O,k I R Q,k E G G,k A G L,k E L O]),
  ([P G I L,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L D E,k L G J,k L J G,k L J I,k A A J,k E D F,k E F Q,k B G M,k A A O,k B I A,k D E A,k D E E,k D F Q,k B G T,k F O J,k J B E,k A Q G,k F L B,k F L D,k I A F,k B B M,k B B Q,k D J F,k E G E,k E G G,k F I S,k D T T,k E A J,k B D D,k F I T,k J D J,k J S E,k D E I,k L I E,k F M B,k E O G,k J A S,k E M E,k D I J,k D I K,k F G D,k J E S,k J E J,k G A K,k E M I,k E D A,k D A K,k G Q E]), ([P G J O,P M S T,P A B D,P F J O,P D G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k K O F,k L B M,k L E T,k L J G,k L J J,k A Q A,k I F K,k A A J,k A A O,k B L Q,k D E A,k D E B,k D E D,k D E E,k B I F,k D T K,k E E A,k F O M,k J B D,k J B S,k E E I,k D F D,k K Q A,k B D E,k D D K,k D J G,k B D D,k G J K,k F G S,k F G T,k I R Q,k L I E,k E G E,k E L O,k E M F,k K S I,k E R D,k E R E,k G O S,k K S D,k D A K]),
  ([P E I J,P B G J,P F J L,P D F I,N B D F,P L O R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k F D M,k A A J,k E F Q,k A A O,k B L Q,k A F D,k J D F,k J D J,k D G E,k F I M,k E S E,k F I S,k G K M,k G G A,k I A D,k E E Q,k A D M,k J F R,k I A E,k D B K]), ([N G J O,P F J O,P D F I,N B D F,P L O R,P E F J,P E I L,N J O R],[k A A K,k A A M,k K O F,k B O S,k D K I,k E E T,k B O T,k J E I,k B F D,k L J L,k D E I,k I B D,k L A F]),
  ([P F J O,P D G J,P A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A Q,k K O F,k L E T,k L G J,k L J G,k L J J,k D E A,k D E B,k D E D,k D T K,k E E A,k F O M,k J B D,k D F D,k L J M,k K Q A,k L J K,k D J G,k E G G,k G J K,k F I A]), ([N F G J,P D G J,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L G I,k L J G,k L J J,k L J O,k E D F,k D J G,k B L O,k E A J,k D E E,k D R B,k D T K,k E D A,k I F K,k I G A,k J B E,k G J K,k F L R,k I L I,k F G S,k L A F,k E G M,k L I E,k J E J,k L I T,k D I K]),
  ([P D E I,P B F J,P F G J,P A B D,P J O Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k K O F,k L D E,k L E T,k L G J,k L I L,k L J J,k F G S,k E D F,k A K E,k D E A,k D E D,k D E E,k E E A,k F O L,k J B E,k A L G,k F I A,k I R Q,k L J M,k A L F,k E G G,k E K I,k E L O,k K S A,k L A J]), ([P D G J,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k L E T,k L G J,k L J J,k L J O,k L J Q,k A A J,k E F D,k E F Q,k E D O,k E E A,k D F J,k D J S,k E D A,k J G L,k B L B,k A J I,k L J R,k A M Q,k A F E,k D E I,k D G E,k J D F,k L J L,k F E D,k J G D,k G L B,k L A I]),
  ([P A B D],[k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L J G,k L J J,k L J S,k E D F,k D E E,k D K B,k D L T,k D F R,k J B E,k A G E,k G J J,k E K I,k A L G,k A L F]), ([P J O Q,P A D G,P D G L,P B D J,P D J O,P G J O,N L M Q],[k A A E,k A A G,k G R J,k J O A,k E G E,k G E S,k E O F]),
  ([N D G I,P A D G,P I O Q,P M Q R,P E K R,P B D I,P D G L,N G M S,P E J O],[k A A G,k A A K,k K O F,k L J T,k A Q D,k A A J,k B T A,k B T B,k G T I,k I E D,k B G T,k J Q Q,k G E S,k I O G,k E O F,k G R I]), ([N D G J,P E K R,P G O Q,N I M S,P E F G,P I O Q,P B D I,P G J O,N L M Q,P L O R,P D G M,P M S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L J T,k E F B,k E G E,k A A J,k D S T,k E F J,k A Q M,k D B M,k D F R,k B S R,k B T B,k B K M,k A Q L,k E Q E,k F F E,k I F D,k J T G,k B T Q,k J Q R,k B D D,k A G T,k I O I,k I E J,k F B R,k L K A,k D S Q,k E D A,k L K B,k I G L,k A D T,k E O R,k D D B,k G E T,k D T K,k E O F,k E R I,k G R G,k J O J,k I O F])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N F G J,P E I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L J T,k A A J,k E F J,k E F Q,k B D E,k D O F,k D T T,k A A O,k B A R,k A A S,k B S R,k B S T,k B T D,k B K M,k B D D,k J S E,k J S J,k F G S,k F G T,k F I A,k I A O,k F I M,k D A D,k E G E,k E G G,k D A G,k G M E,k F E A,k A J E,k F D A,k F D B,k J T E,k J T G,k I I D,k I I O,k D T B,k E A J,k E A T,k B T M,k A G R,k L K D,k F B R,k A O T,k I O A,k E D A,k I G L,k D D B,k G A I,k F A R,k G Q Q,k D T K,k E O A,k G B A,k A D B]), ([N J O Q,P M Q R,N I M S,P D F M,P M S T,P F G J,N D M O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L J T,k A A J,k B S E,k D S Q,k E E T,k E F Q,k B L Q,k B S S,k B T A,k B T B,k F K T,k I I K,k J F M,k I I O,k J G F,k I I F,k J G O,k B T F,k B T M,k D R G,k F A K,k F A Q,k J S E,k J S J,k J T E,k D B J,k I D M,k J L G,k D T B,k J L E,k I D R,k I O G,k G E R,k G R I,k E O F]),
  ([P B D F,P D G K,N B M O,P D F I],[k A A I,k A A L,k A A M,k K O F,k E D F,k E F D,k F A K,k G Q R,k J F O,k A M D]), ([N B D J,N E F G,N J O R,N D M Q,P G K Q,P J O Q,N B M O,P D F I],[k A A L,k A A M,k A A Q,k L J T,k B K B,k D K L,k B T Q,k A R T,k A Q L,k L K G,k B T F,k B T G,k I I L,k I M Q,k D B T,k D Q K,k G B O]),
  ([P E I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L J T,k L K E,k A A J,k B Q T,k E F D,k E F J,k E F Q,k B G M,k A A O,k B A R,k A A S,k B S R,k B S S,k B S T,k B T A,k B T B,k B Q S,k B K M,k F G S,k F G T,k F I A,k I A G,k E D R,k D A D,k E G E,k E G G,k F K T,k B K Q,k G M E,k F L A,k F E A,k J G O,k F D A,k F D B,k J T G,k I I G,k I I O,k L K F,k I M I,k D A B,k D R T,k B T M,k G R Q,k B L J,k I M K,k J J D,k J T F,k D D J,k D R O,k E G M,k A E G,k A T T,k G R K,k G F A,k F D J,k E O E,k E O F,k E E D,k L K I,k G R I,k K I I,k G R J,k E S D,k I O I,k D T B,k J O F,k D O G,k I G J,k J F O,k B T F,k F A K]), ([N G J O,P E F J,N J O R,P M Q R,N O Q S,P J O Q,P D F G,N D M Q,N F G K],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k K B L,k K O F,k L J T,k B J Q,k E A J,k E D O,k B S K,k D T A,k E G M,k B L O,k B S R,k B T B,k I O D,k B S M,k K R T,k I F D,k I F Q,k G R Q,k B S L,k D B T,k D O G,k F B O,k G B O,k G D B,k B I S,k G E T,k J T E,k E O F,k D T B,k G R J,k I O I]),
  ([N D M Q,N O Q S,P D F G,N J O R,P M Q R,P J O Q,N F G K,P D F J],[k A A D,k A A G,k A A I,k A A K,k A A L,k K O F,k L J T,k L K J,k I M Q,k D T A,k E D G,k B L O,k A A S,k B S R,k B S S,k B T B,k D Q K,k J B E,k I F Q,k G R L,k L K K,k B T T,k F M T,k F G O,k I O A,k J M T,k A S F,k B T K,k F D E,k F A R,k D T K]), ([P J O R],[k A A A,k A A E,k A A I,k A A K,k A A L,k A A M,k K O F,k L J T,k A A J,k D S T,k E F J,k B L O,k B T B,k B K M,k I F D,k I F Q,k F M K,k J T G,k B T M,k F B I,k F B O,k E G G]),
  ([P D F G,P B D I,P J O Q,N F G K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L J T,k L K J,k L K M,k A A J,k D S T,k B D D,k A A O,k B L O,k B T B,k B A T,k D S E,k B Q I,k E D O,k I F D,k I F Q,k D S J,k F B G,k F B I,k G L R,k G M K,k E G E,k E G G,k F E M,k F D B,k F B O,k I E M,k J T F,k L K L,k A L T,k A M B,k D L F,k D M I,k D M J,k D O F,k J T E,k B J M,k D T B,k L K D]), ([P B D I,N F G K,P J O Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L J T,k L K M,k L K O,k D S T,k B D D,k B L O,k B S S,k B T B,k A M F,k D B G,k D K O,k D K Q,k B D S,k I F D,k I F Q,k A O I,k B D T,k F B G,k F B I,k G M J,k B T Q,k E G E,k E G G,k F E K,k F B O,k J J D,k B J Q,k D R O,k B I S,k G R K,k J T E,k A D M,k D T B,k G E T,k I O I,k E O F,k G R J]),
  ([N F G K,P J O Q],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L J T,k L K J,k L K Q,k A A J,k E A M,k E D F,k E F Q,k B D D,k B G M,k A A O,k A A S,k A B L,k B T M,k J B G,k J B E,k B D S,k A B J,k G S A,k I I O,k D A B,k B D T,k G R R,k A D T,k F D A,k A D M,k A B E,k A A T,k D A L,k D A J,k G M G,k G M F,k L F I,k D O S,k D B T,k G A O]), ([P D I J,P F I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L J T,k L K J,k G S F,k A A J,k E F Q,k A A O,k D S E,k I I B,k I I O,k F K Q,k E Q S,k F D A,k J G M,k A D O,k G M F,k A A T,k D A J]),
  ([P J O Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L J T,k L K J,k L K M,k L K R,k A A J,k D S T,k E F D,k E F Q,k A A O,k B S S,k B T B,k D S E,k B D E,k J F O,k I F D,k L K S,k B T M,k A G T,k F B G,k G M J,k F B R,k E G E,k F E J,k I G T,k F E K,k J G O,k B T F,k J J D,k F A K,k D R O,k G R K]), ([P F G K],[k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K O F,k L J T,k L K T,k A A J,k D S T,k E F D,k B D E,k A A O,k B L O,k B T A,k B T B,k D S Q,k J F O,k I F D,k I F Q,k L K S,k B T M,k A I A,k F B G,k F B I,k G M J,k F D A,k E G E,k E G G,k F E J,k F B O,k I E A,k L K F]),
  ([P B D I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k K B L,k K O F,k L J T,k L K J,k L K T,k L L A,k F B E,k A A J,k D S T,k E F Q,k A A O,k B L O,k A A S,k B S R,k B T A,k B T B,k B A T,k D S E,k D S Q,k E D A,k E E T,k B D D,k J B I,k I F D,k I F Q,k D S J,k J B D,k D A F,k A G T,k F B G,k F B I,k G L R,k G M J,k G M K,k D D B,k D Q F,k G Q M,k F B R,k E G E,k E G G,k F D A,k F E J,k F E M,k F B O,k I E A,k I E L,k J T E,k L K F,k D T B,k D O F,k G A I,k I G K,k E A T,k L K D,k A O T,k G Q Q,k F A R,k E O A,k D T K,k A D B,k G B A]), ([],[k A A I,k A A M,k A A Q,k L J T,k L K J,k L K T,k L L A,k L L B,k E D A,k B D D,k B T M,k J B D,k L K S,k D D B,k D O S,k G A O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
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
  have he12 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2.main
