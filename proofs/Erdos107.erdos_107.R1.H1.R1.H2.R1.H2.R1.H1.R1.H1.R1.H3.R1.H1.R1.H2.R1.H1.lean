import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2406 original clauses, 544
learned clauses, 18850 unit-propagation hints, max 96 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [N I L Q,N E F G], [P I L Q], [P E F J]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m1F A B D G, .m1T A B D G, .m3F A B D G, .m3T A B D G, .m3F A B D I,
  .m3F A B I L, .m2F A B L Q, .m3F A B L Q, .m2F A D E F, .m1F A D F G, .m3F A D F G, .m1F A D G I, .m1T A D G I,
  .m1T A D G K, .m1T A D G L, .m3F A D G L, .m2F A D G Q, .m1F A D L Q, .m2F A D L Q, .m3F A D L Q, .m3F A D M O,
  .m3F A D O Q, .m1F A E F G, .m3T A E F J, .m3T A F I J, .m3F A G I L, .m3F A G I Q, .m1T A G L O, .m2F A G L Q
]
private def sp1 : List (OrigSpec) := [
  .m3F A G L Q, .m3T A J K M, .m3T A J K O, .m3F A L M O, .m3F A L M Q, .m3F A L O Q, .m1T B D E F, .m2T B D E F,
  .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I, .m3T B D E J, .m1F B D F G, .m3F B D F G,
  .m1F B D F I, .m1T B D F I, .m3T B D F I, .m2T B D F J, .m3T B D F J, .m1F B D F K, .m1F B D G I, .m1T B D G I,
  .m3F B D G I, .m1F B D G L, .m2F B D G L, .m2T B D G L, .m3F B D G L, .m1T B D I J, .m3T B D I J, .m1F B D I K
]
private def sp2 : List (OrigSpec) := [
  .m3F B D I K, .m1F B D I L, .m2F B D I L, .m3F B D I L, .m2F B D L Q, .m3F B D L Q, .m3F B D O Q, .m1T B E F G,
  .m2F B E F G, .m3F B E F G, .m3T B E F I, .m3T B E F J, .m1F B E G I, .m2T B E G J, .m1T B E G K, .m2T B G I J,
  .m1F B G I L, .m3F B G I L, .m3F B L M O, .m3F B L M Q, .m1F B L O Q, .m3F B L O Q, .m3T B O Q R, .m1F D E F G,
  .m2F D E F G, .m3F D E F G, .m1F D E F I, .m2F D E F I, .m2T D E F I, .m1F D E F J, .m2T D E F J, .m3T D E F J
]
private def sp3 : List (OrigSpec) := [
  .m1F D E F K, .m2F D E F L, .m3F D E F L, .m1F D E F M, .m1F D E G I, .m2T D E G I, .m1T D E G L, .m2F D E G L,
  .m3T D E I J, .m1F D E I K, .m2F D E I K, .m3F D E I K, .m2F D E I L, .m3F D E I L, .m1F D E J K, .m2F D E J K,
  .m3F D E J K, .m1F D F G I, .m2F D F G I, .m2T D F G I, .m1F D F G J, .m2T D F G J, .m1F D F G K, .m1F D F G L,
  .m2T D F G L, .m3F D F G L, .m3T D F G L, .m1F D F I J, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1F D F I K
]
private def sp4 : List (OrigSpec) := [
  .m2F D F I K, .m2T D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m2F D F I Q, .m2F D F J K, .m3F D F J K,
  .m3T D F J L, .m3T D F K M, .m2T D G I J, .m3T D G I J, .m1F D G I K, .m2F D G I K, .m2T D G I K, .m3F D G I K,
  .m1F D G I L, .m2F D G I L, .m2T D G I L, .m3F D G I L, .m1F D G I M, .m3F D G I M, .m2F D G I Q, .m3F D G I Q,
  .m1F D G J K, .m3F D G J L, .m2T D G J O, .m3T D G J O, .m2T D G K M, .m2F D G K Q, .m3F D G K Q, .m3F D G L M
]
private def sp5 : List (OrigSpec) := [
  .m3T D G L M, .m1T D G L O, .m2F D G L O, .m3F D G L O, .m1F D G L Q, .m1T D G L Q, .m2F D G L Q, .m3F D G L Q,
  .m3F D G M O, .m1F D G M Q, .m2F D I J K, .m3T D I J M, .m3F D I K M, .m2T D I K O, .m3T D I K Q, .m2F D I L M,
  .m2T D I L Q, .m3T D I L Q, .m3T D J K M, .m2T D J K Q, .m2T D K L Q, .m3F D L M O, .m1F D L M Q, .m2T D L M Q,
  .m3F D L M Q, .m2F D L O Q, .m3F D L O Q, .m2F D L O R, .m3F D L O R, .m1F D M O Q, .m3F D M O Q, .m1F E F G I
]
private def sp6 : List (OrigSpec) := [
  .m2F E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J, .m2T E F G J, .m3F E F G J, .m1F E F G K, .m3F E F G K,
  .m1F E F G L, .m2F E F G L, .m3F E F G L, .m3F E F G M, .m1F E F I J, .m2T E F I J, .m1T E F I K, .m3F E F I K,
  .m3T E F I K, .m1F E F I L, .m2F E F I L, .m3T E F I O, .m1T E F J K, .m2F E F J K, .m2T E F J K, .m3T E F J K,
  .m1T E F J M, .m2T E F J M, .m3T E F J M, .m1T E F J O, .m2T E F J O, .m3T E F J O, .m1T E F K O, .m2T E G I J
]
private def sp7 : List (OrigSpec) := [
  .m2F E G I K, .m1F E G I L, .m2T E G I L, .m1F E G I M, .m2T E G J K, .m3T E G J L, .m2T E G J M, .m3T E G J M,
  .m2T E G J O, .m3F E G K L, .m2T E G K M, .m3T E G K M, .m2T E G L M, .m1T E G L O, .m2T E G L Q, .m2F E I J K,
  .m1T E I K O, .m2T E I K O, .m3T E I K O, .m2T E I L O, .m3F E J K L, .m1T E J K M, .m3T E J K M, .m1F E J K O,
  .m1T E J K O, .m2T E J K O, .m3T E J K O, .m2T E J K R, .m3T E J K R, .m1T E J M O, .m3T E J M O, .m3T E J M R
]
private def sp8 : List (OrigSpec) := [
  .m3T E K M O, .m3F E K O R, .m3F E M O Q, .m3T E O Q R, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1T F G I K,
  .m2T F G I K, .m3F F G I K, .m3T F G I K, .m1F F G I L, .m1T F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L,
  .m3T F G I L, .m1F F G I M, .m3F F G I M, .m1T F G I O, .m3F F G I O, .m1F F G I Q, .m1T F G I Q, .m3F F G I R,
  .m2T F G J K, .m2T F G J L, .m2T F G J M, .m3T F G J M, .m2T F G J O, .m1F F G K L, .m3F F G K L, .m2T F G K M
]
private def sp9 : List (OrigSpec) := [
  .m3T F G K M, .m2T F G K O, .m3T F G K O, .m1T F G L M, .m3T F G L M, .m1T F G L O, .m1T F G L Q, .m3T F G L Q,
  .m3T F G L T, .m1T F G M O, .m2T F G M O, .m2T F G O S, .m3T F G O S, .m2T F G Q R, .m1F F I J K, .m2F F I J K,
  .m3F F I J K, .m2F F I J M, .m2T F I J M, .m3F F I J M, .m1F F I K L, .m2F F I K L, .m3F F I K L, .m1T F I K M,
  .m2T F I K M, .m1T F I K O, .m3T F I K O, .m3F F I K Q, .m3F F I K T, .m2F F I L M, .m3T F I L O, .m2T F I L Q
]
private def sp10 : List (OrigSpec) := [
  .m3T F I L Q, .m2F F I L T, .m3F F I L T, .m3T F I M O, .m3F F I O R, .m2F F J K L, .m3F F J K L, .m1T F J K M,
  .m2F F J K M, .m3T F J K M, .m3T F J K O, .m3T F J K Q, .m3T F J K R, .m2F F J L T, .m3F F J L T, .m2F F J M O,
  .m2T F J M O, .m3T F J M O, .m3T F J M R, .m2T F K L M, .m3T F K M O, .m3F F K M Q, .m3F F L M Q, .m1T G I J K,
  .m2F G I J K, .m1T G I J L, .m2F G I J M, .m2T G I J M, .m3T G I J M, .m2T G I J O, .m3T G I J O, .m3T G I J Q
]
private def sp11 : List (OrigSpec) := [
  .m3T G I J T, .m2F G I K L, .m3F G I K L, .m1F G I K M, .m2F G I K M, .m3F G I K M, .m1F G I K O, .m2T G I K O,
  .m3F G I K O, .m3T G I K O, .m1F G I K Q, .m2F G I K Q, .m3F G I K Q, .m1F G I K R, .m2T G I K R, .m3F G I K T,
  .m1T G I L M, .m2F G I L M, .m2T G I L M, .m3T G I L O, .m2T G I L Q, .m3T G I L Q, .m2F G I L S, .m2F G I L T,
  .m2T G I L T, .m3F G I L T, .m3T G I L T, .m3T G I M O, .m2F G I M Q, .m2T G I M Q, .m3T G I M Q, .m1F G I O R
]
private def sp12 : List (OrigSpec) := [
  .m3F G I Q T, .m1F G I R S, .m3F G I R S, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2F G J K M, .m1F G J K Q,
  .m3T G J K Q, .m2F G J L T, .m2F G J M T, .m2T G K L M, .m3T G K L M, .m2T G K L O, .m2T G K L Q, .m2T G K L T,
  .m1F G K M Q, .m3F G K M R, .m2F G K O Q, .m1F G K O R, .m3F G K O R, .m3F G K Q R, .m3F G L M O, .m1F G L M Q,
  .m3F G L M Q, .m3F G L M R, .m2F G L M T, .m3F G L M T, .m1F G L O Q, .m2F G L O Q, .m3F G L O Q, .m1F G L O R
]
private def sp13 : List (OrigSpec) := [
  .m3F G L O R, .m2F G L O T, .m3F G L O T, .m2F G L Q R, .m3F G L Q R, .m1F G L Q T, .m2F G L Q T, .m3F G L Q T,
  .m3F G L R T, .m1F G M O Q, .m3F G M O Q, .m1F G M O R, .m2F G M Q R, .m2F G M Q T, .m3F G M Q T, .m3T G O Q S,
  .m2F G O Q T, .m3F G O Q T, .m3T G O Q T, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m3F I J K M,
  .m1F I J K O, .m2F I J K O, .m3F I J K O, .m1F I J K Q, .m2F I J K Q, .m3F I J K Q, .m1F I J K R, .m3F I J K R
]
private def sp14 : List (OrigSpec) := [
  .m2F I J L M, .m3F I J L M, .m2F I J L Q, .m2F I J L T, .m1F I J M O, .m2F I J M O, .m3F I J M O, .m1F I J M R,
  .m1T I K L M, .m2T I K L M, .m3T I K L M, .m1T I K L O, .m1T I K L Q, .m1F I K L T, .m1F I K M O, .m1T I K M O,
  .m2T I K M O, .m3F I K M O, .m3T I K M O, .m2F I K M Q, .m3F I K M Q, .m3T I K M Q, .m1F I K O Q, .m1T I K O Q,
  .m2F I K O Q, .m3F I K O Q, .m2F I K O R, .m2T I K O R, .m3F I K O R, .m2T I K Q R, .m3F I K Q R, .m3T I K Q R
]
private def sp15 : List (OrigSpec) := [
  .m2T I K R S, .m3T I K R S, .m1F I L M O, .m3F I L M O, .m1F I L M Q, .m2T I L M Q, .m3F I L M Q, .m2F I L M T,
  .m3F I L M T, .m2T I L O Q, .m1T I L O T, .m3T I L O T, .m2T I L Q R, .m3T I L Q R, .m1T I L Q T, .m3T I L Q T,
  .m1F I M O Q, .m2T I M O Q, .m3F I M O Q, .m2F I M Q R, .m1T I M Q S, .m3T I M Q S, .m2T I M R S, .m3T I O Q T,
  .m2T I O R S, .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m3F J K L Q, .m3F J K L R, .m2F J K L T, .m3F J K L T
]
private def sp16 : List (OrigSpec) := [
  .m1T J K M O, .m2F J K M O, .m2T J K M O, .m3T J K M O, .m1T J K M Q, .m3F J K M Q, .m2T J K M R, .m2F J K M T,
  .m2F J K O Q, .m3F J K O Q, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m1T J K R S, .m2F J M O Q, .m3F J M O R,
  .m1T J M Q R, .m3T J M Q R, .m2T J M R S, .m3T J O Q R, .m2T J O R S, .m3T J O R S, .m2T K L M O, .m2T K L M Q,
  .m3T K L M Q, .m1T K L M T, .m2T K L O Q, .m1T K L Q R, .m2F K L Q R, .m2T K L Q R, .m2T K L R S, .m2F K M O Q
]
private def sp17 : List (OrigSpec) := [
  .m3F K M O Q, .m1F K M O R, .m2F K M O R, .m3F K M O R, .m1T K M Q R, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R,
  .m3T K M Q S, .m3F K M Q T, .m2T K M R S, .m2F K M R T, .m1T K O Q R, .m2F K O Q R, .m3T K O Q R, .m2T K O Q S,
  .m2F K O Q T, .m3F K O Q T, .m2T K O R S, .m3T K O R S, .m2F K O R T, .m3F K O R T, .m2F K Q R S, .m3F K Q R S,
  .m1F L M O Q, .m2F L M O Q, .m3F L M O Q, .m1F L M O R, .m1F L M O T, .m2F L M Q R, .m3T L M Q R, .m2F L M R S
]
private def sp18 : List (OrigSpec) := [
  .m3F L M R S, .m1F L M R T, .m3T L O Q S, .m2F L O Q T, .m2T L O R S, .m2F L O R T, .m3F L O R T, .m2F L Q R S,
  .m3F L Q R S, .m2F L Q S T, .m3F L R S T, .m1T M O Q R, .m3T M O Q R, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T,
  .m2T M O R S, .m3T M O R S, .m2F M O R T, .m3F M O R T, .m1F M O S T, .m2F M O S T, .m2F M Q R S, .m3F M Q R S,
  .m2F M Q R T, .m3T M Q R T, .m1T M Q S T, .m1T M R S T, .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S
]
private def sp19 : List (OrigSpec) := [
  .m1F O Q R T, .m2F O Q R T, .m1T O Q S T, .m1T O R S T, .m2F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F,
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G, .k5 A B D F J,
  .k5 A B D F K, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G O, .k5 A B D G Q, .k5 A B D I J, .k5 A B D I K,
  .k5 A B D I M, .k5 A B D J O, .k5 A B D K O, .k5 A B D L O, .k5 A B D L Q, .k5 A B E F J, .k5 A B E G J, .k5 A B E I J
]
private def sp20 : List (OrigSpec) := [
  .k5 A B E J K, .k5 A B E J M, .k5 A B E J O, .k5 A B E K O, .k5 A B F I J, .k5 A B F J K, .k5 A B G I J, .k5 A B G K O,
  .k5 A D E I J, .k5 A D E J K, .k5 A D E J M, .k5 A D F I J, .k5 A D F J K, .k5 A D F J M, .k5 A D F J O, .k5 A D F K O,
  .k5 A D F M O, .k5 A D G I J, .k5 A D G J O, .k5 A D G K O, .k5 A D G L M, .k5 A D G L Q, .k5 A D I J M, .k5 A D I K O,
  .k5 A D I K R, .k5 A D K M O, .k5 A D L M Q, .k5 A E F I J, .k5 A E F J K, .k5 A E F J M, .k5 A E F J O, .k5 A E F K M
]
private def sp21 : List (OrigSpec) := [
  .k5 A E F Q R, .k5 A E G I J, .k5 A E J K M, .k5 A E J K O, .k5 A E J K Q, .k5 A E J M O, .k5 A E J R S, .k5 A F G I J,
  .k5 A F G K M, .k5 A F G L M, .k5 A F G L O, .k5 A F G L Q, .k5 A F J K O, .k5 A F J M O, .k5 A G I J O, .k5 A G I K O,
  .k5 A G I L O, .k5 A G I M O, .k5 A G O R S, .k5 A J K Q R, .k5 A J K R S, .k5 A J M R S, .k5 A J O R S, .k5 B D E F I,
  .k5 B D E F J, .k5 B D E F K, .k5 B D E G L, .k5 B D E I J, .k5 B D E I K, .k5 B D E J K, .k5 B D E J M, .k5 B D E J O
]
private def sp22 : List (OrigSpec) := [
  .k5 B D E J Q, .k5 B D E K M, .k5 B D E L M, .k5 B D E L O, .k5 B D E L Q, .k5 B D F G M, .k5 B D F I J, .k5 B D F J K,
  .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K O, .k5 B D F M O, .k5 B D F O S, .k5 B D G I J, .k5 B D G J O,
  .k5 B D G K M, .k5 B D G K O, .k5 B D G L M, .k5 B D G L Q, .k5 B D G M O, .k5 B D G Q R, .k5 B D I K M, .k5 B D I K O,
  .k5 B D I K R, .k5 B D I L O, .k5 B D I M Q, .k5 B D J K O, .k5 B D J K Q, .k5 B D J K R, .k5 B D J M O, .k5 B D J M R
]
private def sp23 : List (OrigSpec) := [
  .k5 B D J O S, .k5 B D L Q R, .k5 B E F G I, .k5 B E F I J, .k5 B E F J K, .k5 B E F J L, .k5 B E F J M, .k5 B E F J O,
  .k5 B E F K M, .k5 B E F K O, .k5 B E F M O, .k5 B E G I J, .k5 B E G K M, .k5 B E G K O, .k5 B E I K M, .k5 B E I K O,
  .k5 B E J K O, .k5 B E J K R, .k5 B E J M O, .k5 B E J M R, .k5 B E J M S, .k5 B E J R S, .k5 B E K M O, .k5 B E K O S,
  .k5 B E M O S, .k5 B F G I J, .k5 B F G L M, .k5 B F G L Q, .k5 B F I K M, .k5 B F I L O, .k5 B F J K O, .k5 B F J M O
]
private def sp24 : List (OrigSpec) := [
  .k5 B F J M R, .k5 B F J Q R, .k5 B F K M O, .k5 B G I J M, .k5 B G I J O, .k5 B G I J Q, .k5 B G I K O, .k5 B G I L O,
  .k5 B G I M O, .k5 B G J M R, .k5 B G K O R, .k5 B G L Q R, .k5 B I K M O, .k5 B I L Q R, .k5 B J K M Q, .k5 B J K R S,
  .k5 B J M R S, .k5 B O R S T, .k5 D F G I J, .k5 D F G I O, .k5 D F G J K, .k5 D F G J M, .k5 D F G L M, .k5 D F G L O,
  .k5 D F G L Q, .k5 D F I J M, .k5 D F I J O, .k5 D F I K M, .k5 D F I K O, .k5 D F I L O, .k5 D F I M O, .k5 D F J K M
]
private def sp25 : List (OrigSpec) := [
  .k5 D F J K O, .k5 D F J K R, .k5 D F K M O, .k5 D F M O S, .k5 D F M Q R, .k5 D G I J M, .k5 D G I J O, .k5 D G I K M,
  .k5 D G I K O, .k5 D G I K R, .k5 D G I L O, .k5 D G I L T, .k5 D G I M O, .k5 D G J K M, .k5 D G J M O, .k5 D G K M O,
  .k5 D G K O Q, .k5 D G K Q R, .k5 D G L M Q, .k5 D G L Q R, .k5 D G M O T, .k5 D G O Q R, .k5 D I J Q R, .k5 D I K L M,
  .k5 D I K M O, .k5 D I K M Q, .k5 D I K Q R, .k5 D I L Q R, .k5 D J K Q R, .k5 D J K R S, .k5 D J M Q R, .k5 D K M Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 D L M Q R, .k5 D L M Q S, .k5 D L M R S, .k5 D L O Q S, .k5 D L O R S, .k5 D M O Q S, .k5 E F G I J, .k5 E F G I O,
  .k5 E F G L M, .k5 E F G L O, .k5 E F G L Q, .k5 E F G M O, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O,
  .k5 E F I K R, .k5 E F I L O, .k5 E F I M O, .k5 E F I O S, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K M, .k5 E F J K O,
  .k5 E F J K Q, .k5 E F J K R, .k5 E F J K S, .k5 E F J L M, .k5 E F J L O, .k5 E F J L Q, .k5 E F J M O, .k5 E F J M Q
]
private def sp27 : List (OrigSpec) := [
  .k5 E F J M R, .k5 E F J M S, .k5 E F J O Q, .k5 E F J O R, .k5 E F J O S, .k5 E F J O T, .k5 E F J Q R, .k5 E F J R S,
  .k5 E F K M O, .k5 E F K M R, .k5 E F K O S, .k5 E F K Q R, .k5 E F K R S, .k5 E F M O S, .k5 E F M O T, .k5 E F M Q R,
  .k5 E F M R S, .k5 E F O Q R, .k5 E F O Q S, .k5 E F O R S, .k5 E G I J O, .k5 E G I K M, .k5 E G I K O, .k5 E G I K R,
  .k5 E G I L O, .k5 E G I M O, .k5 E G I Q R, .k5 E G J K M, .k5 E G J K O, .k5 E G J K Q, .k5 E G J K R, .k5 E G J L M
]
private def sp28 : List (OrigSpec) := [
  .k5 E G J L O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J M R, .k5 E G J O R, .k5 E G J Q R, .k5 E G K L M, .k5 E G K M O,
  .k5 E G K M R, .k5 E G K Q R, .k5 E G L M O, .k5 E G L O S, .k5 E G L Q R, .k5 E G M O S, .k5 E G M O T, .k5 E G O Q R,
  .k5 E I K L M, .k5 E I K M O, .k5 E I K O R, .k5 E I K O S, .k5 E I K Q R, .k5 E I K R S, .k5 E I L M Q, .k5 E I L Q R,
  .k5 E I M Q R, .k5 E I M R S, .k5 E I O R S, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R, .k5 E J K O T, .k5 E J K Q R
]
private def sp29 : List (OrigSpec) := [
  .k5 E J K Q S, .k5 E J K R S, .k5 E J M O Q, .k5 E J M O T, .k5 E J M Q R, .k5 E J M R S, .k5 E J O Q R, .k5 E J O Q S,
  .k5 E J O R S, .k5 E K L M Q, .k5 E K M O S, .k5 E K M Q R, .k5 E K O Q R, .k5 E K O Q S, .k5 E K O R S, .k5 E L M Q R,
  .k5 E M O Q R, .k5 E M O R S, .k5 E O R S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M,
  .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L M, .k5 F G I L O, .k5 F G I L T, .k5 F G I M O, .k5 F G I M Q
]
private def sp30 : List (OrigSpec) := [
  .k5 F G I O Q, .k5 F G I Q R, .k5 F G I R S, .k5 F G J K M, .k5 F G J K O, .k5 F G K L M, .k5 F G K M O, .k5 F G K M Q,
  .k5 F G K M R, .k5 F G K O S, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L M Q, .k5 F G L M R, .k5 F G L O Q,
  .k5 F G L O S, .k5 F G L Q R, .k5 F G L Q S, .k5 F G L S T, .k5 F G M O S, .k5 F G M Q R, .k5 F G O Q R, .k5 F G O R S,
  .k5 F G Q R T, .k5 F G R S T, .k5 F I K L M, .k5 F I K M O, .k5 F I K M R, .k5 F I K O Q, .k5 F I K O S, .k5 F I K Q R
]
private def sp31 : List (OrigSpec) := [
  .k5 F I K Q S, .k5 F I K R S, .k5 F I L M O, .k5 F I L M Q, .k5 F I L O Q, .k5 F I L Q R, .k5 F I L Q S, .k5 F I M Q R,
  .k5 F I M Q S, .k5 F I O Q R, .k5 F I O R S, .k5 F J O R S, .k5 F K L M O, .k5 F K L M Q, .k5 F K L Q R, .k5 F K M Q R,
  .k5 F K O Q R, .k5 F K O Q S, .k5 F K O R S, .k5 F K O R T, .k5 F L M Q R, .k5 F M O Q R, .k5 F M O Q S, .k5 F M O R S,
  .k5 F O R S T, .k5 G I J M O, .k5 G I K M O, .k5 G I K M Q, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q
]
private def sp32 : List (OrigSpec) := [
  .k5 G I L Q R, .k5 G I M Q R, .k5 G I M Q S, .k5 G I O Q R, .k5 G I O R S, .k5 G I R S T, .k5 G J K Q R, .k5 G K L M O,
  .k5 G K L M Q, .k5 G K L Q R, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G K O R T, .k5 G L M Q R,
  .k5 G L Q R T, .k5 G L R S T, .k5 G M O Q R, .k5 G M O Q S, .k5 G O R S T, .k5 I K L M Q, .k5 I K M O S, .k5 I K M Q R,
  .k5 I K M Q S, .k5 I K M R S, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I K O S T, .k5 I K Q R T
]
private def sp33 : List (OrigSpec) := [
  .k5 I L M Q R, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I M O Q R, .k5 I M O Q S,
  .k5 I M O R S, .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R, .k5 J K M Q S, .k5 J K M R S, .k5 J K M S T, .k5 J K O Q R,
  .k5 J K O Q S, .k5 J K O Q T, .k5 J K O R S, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T, .k5 J K R S T, .k5 J M O Q R,
  .k5 J M O Q S, .k5 J M O Q T, .k5 J M O R S, .k5 J M Q R T, .k5 J M R S T, .k5 J O R S T, .k5 K L M O Q, .k5 K L M O S
]
private def sp34 : List (OrigSpec) := [
  .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M R S, .k5 K L M S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S,
  .k5 K M O R S, .k5 K M Q R T, .k5 K M R S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D F G I, .k6 A B D F G L, .k6 A B D F G M,
  .k6 A B D F G O, .k6 A B D F G Q, .k6 A B D F G R, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F K L, .k6 A B D F L Q,
  .k6 A B D F L T, .k6 A B D G I L, .k6 A B D G I S, .k6 A B D G K L, .k6 A B D G K M, .k6 A B D G L M, .k6 A B D G L Q, .k6 A B D G L R
]
private def sp35 : List (OrigSpec) := [
  .k6 A B D G L S, .k6 A B D G L T, .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O Q, .k6 A B D G Q R, .k6 A B D G Q S, .k6 A B D G Q T,
  .k6 A B D G R S, .k6 A B D G S T, .k6 A B D I K L, .k6 A B D I K Q, .k6 A B D I L M, .k6 A B D I L R, .k6 A B D I L S, .k6 A B D I L T,
  .k6 A B D I M Q, .k6 A B D I O Q, .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D J K L, .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L M S,
  .k6 A B D L M T, .k6 A B D L O Q, .k6 A B D L O R, .k6 A B D L Q R, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D Q R S
]
private def sp36 : List (OrigSpec) := [
  .k6 A B E F G I, .k6 A B E F G L, .k6 A B E G I L, .k6 A B E I L T, .k6 A B F J K L, .k6 A B G I L T, .k6 A B G J K L, .k6 A B G L Q T,
  .k6 A B G M Q R, .k6 A B G Q R S, .k6 A B I L M S, .k6 A B I L S T, .k6 A B I M S T, .k6 A B L M Q T, .k6 A B L O R T, .k6 A B L Q R S,
  .k6 A B M Q R S, .k6 A B Q R S T, .k6 A D E F G I, .k6 A D E F G L, .k6 A D E F G T, .k6 A D F G I T, .k6 A D F G L T, .k6 A D F G M T,
  .k6 A D F G S T, .k6 A D F L M T, .k6 A D G I K L, .k6 A D G I L M, .k6 A D G I L S, .k6 A D G I L T, .k6 A D G J K L, .k6 A D G K M Q
]
private def sp37 : List (OrigSpec) := [
  .k6 A D G K O Q, .k6 A D G K R S, .k6 A D G L M Q, .k6 A D G L M S, .k6 A D G L M T, .k6 A D G L O Q, .k6 A D G L Q R, .k6 A D G L Q T,
  .k6 A D G L S T, .k6 A D G M R S, .k6 A D G M S T, .k6 A D G Q R S, .k6 A D I L M T, .k6 A D I L R S, .k6 A D I L S T, .k6 A D I O Q T,
  .k6 A D L M O Q, .k6 A D L M Q T, .k6 A D L O Q T, .k6 A D L O R T, .k6 A D L Q R S, .k6 A D L R S T, .k6 A D Q R S T, .k6 A E F G I K,
  .k6 A E F G I L, .k6 A E F G I M, .k6 A E F G I S, .k6 A E F G I T, .k6 A E F G K L, .k6 A E F G L M, .k6 A E F G L Q, .k6 A E F G L R
]
private def sp38 : List (OrigSpec) := [
  .k6 A E F G L S, .k6 A E F G L T, .k6 A E F G M S, .k6 A E F G M T, .k6 A E F G Q R, .k6 A E F I K L, .k6 A E F I L S, .k6 A E F I L T,
  .k6 A E G I K L, .k6 A E G L M T, .k6 A E G L Q T, .k6 A F G I M T, .k6 A F G L M T, .k6 A F G L O T, .k6 A F I L M T, .k6 A F J K L T,
  .k6 A G I L M S, .k6 A G I L M T, .k6 A G K M Q T, .k6 A G L M O Q, .k6 A G L M Q T, .k6 A G L O Q T, .k6 A G L O R T, .k6 A G L Q R S,
  .k6 A G Q R S T, .k6 A I K Q R S, .k6 A L M O Q T, .k6 A L M Q R S, .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D F G I L, .k6 B D F G K L
]
private def sp39 : List (OrigSpec) := [
  .k6 B D F G L T, .k6 B D F G M T, .k6 B D F J L T, .k6 B D F K L T, .k6 B D G I K L, .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I L T,
  .k6 B D G I M Q, .k6 B D G I R S, .k6 B D G J K L, .k6 B D G J O Q, .k6 B D G K M Q, .k6 B D G K O Q, .k6 B D G K Q T, .k6 B D G K R S,
  .k6 B D G L M Q, .k6 B D G L M S, .k6 B D G L M T, .k6 B D G L O Q, .k6 B D G L O R, .k6 B D G L Q T, .k6 B D G L R S, .k6 B D G L R T,
  .k6 B D G M Q T, .k6 B D G Q R S, .k6 B D I J K L, .k6 B D I K L S, .k6 B D I K L T, .k6 B D I K M Q, .k6 B D I K Q T, .k6 B D I L M S
]
private def sp40 : List (OrigSpec) := [
  .k6 B D I L M T, .k6 B D I L R S, .k6 B D I M Q T, .k6 B D I O R T, .k6 B D K M O Q, .k6 B D K M Q T, .k6 B D L M O Q, .k6 B D L M Q T,
  .k6 B D L O Q T, .k6 B D L O R T, .k6 B D L O S T, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B D L R S T, .k6 B D M O S T, .k6 B D Q R S T,
  .k6 B E F G I K, .k6 B E F G I L, .k6 B E F G I R, .k6 B E F G I S, .k6 B E F G I T, .k6 B E F G K L, .k6 B E F G K Q, .k6 B E F G L M,
  .k6 B E F G L O, .k6 B E F G L Q, .k6 B E F G L S, .k6 B E F G L T, .k6 B E F G O R, .k6 B E F G S T, .k6 B E F I K L, .k6 B E F I L M
]
private def sp41 : List (OrigSpec) := [
  .k6 B E F I L T, .k6 B E F L M T, .k6 B E G I K L, .k6 B E G I L T, .k6 B E I K M Q, .k6 B E I L R S, .k6 B G I K M Q, .k6 B G I K R T,
  .k6 B G L O Q T, .k6 B G L Q R S, .k6 B G M Q R S, .k6 B L M O Q T, .k6 B L M Q R S, .k6 B L Q R S T, .k6 B M Q R S T, .k6 D E F G I K,
  .k6 D E F G I L, .k6 D E F G I M, .k6 D E F G I O, .k6 D E F G I Q, .k6 D E F G I R, .k6 D E F G I S, .k6 D E F G I T, .k6 D E F G K L,
  .k6 D E F G K M, .k6 D E F G K O, .k6 D E F G K Q, .k6 D E F G K R, .k6 D E F G K T, .k6 D E F G L M, .k6 D E F G L O, .k6 D E F G L Q
]
private def sp42 : List (OrigSpec) := [
  .k6 D E F G L R, .k6 D E F G L S, .k6 D E F G L T, .k6 D E F G M O, .k6 D E F G M Q, .k6 D E F G M T, .k6 D E F G O Q, .k6 D E F G O R,
  .k6 D E F G Q T, .k6 D E F I K L, .k6 D E F I K O, .k6 D E F I K R, .k6 D E F I L M, .k6 D E F I L T, .k6 D E F I M O, .k6 D E F I O Q,
  .k6 D E F L M T, .k6 D E G I K L, .k6 D E G I L T, .k6 D E G I M Q, .k6 D E G I O Q, .k6 D E G I R S, .k6 D E G K Q T, .k6 D E G L M Q,
  .k6 D E G L O Q, .k6 D E G L Q T, .k6 D E I J K L, .k6 D E I K L T, .k6 D E I K M Q, .k6 D E I L M T, .k6 D E I O R T, .k6 D E J K L R
]
private def sp43 : List (OrigSpec) := [
  .k6 D E J K L S, .k6 D E J K L T, .k6 D E J K M O, .k6 D E J K M R, .k6 D E J K O Q, .k6 D E J K O R, .k6 D E J L O R, .k6 D E J M O Q,
  .k6 D E K M Q T, .k6 D E K O R T, .k6 D E L M O Q, .k6 D E L O R T, .k6 D F G L Q T, .k6 D F I J K L, .k6 D F I J K M, .k6 D F I K L S,
  .k6 D F I K L T, .k6 D F I K M Q, .k6 D F I K O R, .k6 D F I K Q T, .k6 D F I K R T, .k6 D F I L M T, .k6 D F I O R T, .k6 D F I O S T,
  .k6 D F I Q R S, .k6 D F J K L S, .k6 D F J K L T, .k6 D F J K R T, .k6 D F J M Q T, .k6 D F L M O Q, .k6 D F L M Q T, .k6 D G I K L T
]
private def sp44 : List (OrigSpec) := [
  .k6 D G I K M Q, .k6 D G I K M S, .k6 D G I K O Q, .k6 D G I K Q T, .k6 D G I K R T, .k6 D G I L M S, .k6 D G I L M T, .k6 D G I M Q T,
  .k6 D G I O S T, .k6 D G I Q R S, .k6 D G I R S T, .k6 D G K M O Q, .k6 D G K M Q T, .k6 D G K O Q T, .k6 D G K O S T, .k6 D G K R S T,
  .k6 D G L M O Q, .k6 D G L M Q T, .k6 D G L M R S, .k6 D G L M S T, .k6 D G L O Q T, .k6 D G L O R T, .k6 D G L Q R S, .k6 D G L Q S T,
  .k6 D G L R S T, .k6 D G M O S T, .k6 D G Q R S T, .k6 D I J K L S, .k6 D I J K L T, .k6 D I J M S T, .k6 D I K L S T, .k6 D I K M O R
]
private def sp45 : List (OrigSpec) := [
  .k6 D I K M Q T, .k6 D I K O Q T, .k6 D I K O R T, .k6 D I K Q R S, .k6 D I K R S T, .k6 D I L M R T, .k6 D I L R S T, .k6 D I M O Q T,
  .k6 D I M O R T, .k6 D K Q R S T, .k6 D L M O Q T, .k6 D L M O R T, .k6 D L M Q R S, .k6 D L M R S T, .k6 D L Q R S T, .k6 D M Q R S T,
  .k6 E F G L M T, .k6 E F G L Q T, .k6 E F I O R T, .k6 E G L M O Q, .k6 E G L Q R S, .k6 E J K L R T, .k6 E J K O R T, .k6 E J K Q R S,
  .k6 E J M O S T, .k6 E J Q R S T, .k6 E L Q R S T, .k6 E M Q R S T, .k6 F G I L M T, .k6 F G L M Q T, .k6 F G L Q R S, .k6 F I K Q R S
]
private def sp46 : List (OrigSpec) := [
  .k6 F I K R S T, .k6 F I L M S T, .k6 F J K L Q T, .k6 F J K L R S, .k6 F J K L R T, .k6 F J K O Q T, .k6 F J K O S T, .k6 F J M O Q T,
  .k6 F J M O R T, .k6 F J M O S T, .k6 F K Q R S T, .k6 G I K M O Q, .k6 G I K M O R, .k6 G I K M Q T, .k6 G I K O Q T, .k6 G I K O R T,
  .k6 G I K O S T, .k6 G I K Q R S, .k6 G I K R S T, .k6 G I L M S T, .k6 G I L R S T, .k6 G I M O Q T, .k6 G I M O R T, .k6 G I M Q R S,
  .k6 G I Q R S T, .k6 G J Q R S T, .k6 G K M O R T, .k6 G K Q R S T, .k6 G L M O Q T, .k6 G L M O R T, .k6 G L M Q R S, .k6 G L M Q S T
]
private def sp47 : List (OrigSpec) := [
  .k6 G L M R S T, .k6 G L Q R S T, .k6 G M Q R S T, .k6 G O Q R S T, .k6 I J K L Q T, .k6 I J K L R T, .k6 I J K M Q T, .k6 I J K M R S,
  .k6 I J K M R T, .k6 I J K O Q T, .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L M Q T, .k6 I J L O R T,
  .k6 I J L Q R S, .k6 I J M O Q T, .k6 I J M O R T, .k6 I J M Q R S, .k6 I J Q R S T, .k6 I K M O Q T, .k6 I K M O R T, .k6 I K M O S T,
  .k6 I K M Q R S, .k6 I K O Q R S, .k6 I K Q R S T, .k6 I L M R S T, .k6 I M Q R S T, .k6 I O Q R S T, .k6 J L Q R S T, .k6 J O Q R S T
]
private def sp48 : List (OrigSpec) := [
  .k6 K M Q R S T, .k6 K O Q R S T, .k6 L M Q R S T, .k6 M O Q R S T, .j44 A G B D E F, .j35 A G D B E F, .j44 A I E F B D, .j35 A I B E F G,
  .j35 A I D B E G, .j35 A I D E F G, .j35 A I G B D F, .j44 A J G I B D, .j44 A J G I B E, .j44 A K B D E F, .j44 A K D G B E, .j35 A K I E F G,
  .j44 A L B D F G, .j44 A L B D J K, .j44 A L D G J K, .j44 A L E F J K, .j35 A L B D G K, .j35 A L B E F G, .j35 A L B E F K, .j35 A L B E J K,
  .j35 A L D B E G, .j35 A L D B E I, .j35 A L D E F G, .j35 A L D E F K, .j35 A L D G I K, .j35 A L G B D F, .j35 A L G B D I, .j35 A L G B E F
]
private def sp49 : List (OrigSpec) := [
  .j35 A L G B E I, .j35 A L G E F I, .j44 A M B D J K, .j44 A M D G B E, .j44 A M G L J K, .j35 A M B D G L, .j35 A M D E F L, .j35 A M L B D F,
  .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B E F, .j35 A M L D G I, .j35 A M L D G K, .j35 A M L E F G, .j35 A M L E F I, .j35 A M L G I K,
  .j44 A O B D J M, .j44 A O D E L M, .j44 A O G I E F, .j44 A Q B D J K, .j35 A Q B B L M, .j35 A Q B D G L, .j35 A Q B E G L, .j35 A Q D B D L,
  .j35 A Q D B E G, .j35 A Q D B E L, .j35 A Q D B F G, .j35 A Q D E F G, .j35 A Q D G L O, .j35 A Q G B D F, .j35 A Q G B D L, .j35 A Q L B D G
]
private def sp50 : List (OrigSpec) := [
  .j35 A Q L B D I, .j35 A Q L B D K, .j35 A Q L B D L, .j35 A Q L B F J, .j35 A Q L B F K, .j35 A Q L B G K, .j35 A Q L B I K, .j35 A Q L D F J,
  .j35 A Q L D G I, .j35 A Q L D G K, .j35 A Q L D G L, .j35 A Q L D G M, .j35 A Q L D I K, .j35 A Q L E F G, .j35 A Q L E G K, .j35 A Q L E G L,
  .j35 A Q L G I K, .j35 A Q L G I M, .j35 A Q M B D G, .j35 A Q M B D L, .j35 A Q M D G K, .j35 A Q M D G L, .j44 A R L Q L O, .j44 B G D E E F,
  .j35 B I D E F G, .j44 B J D E F G, .j44 B J E F F G, .j44 B K D F E J, .j44 B K D G E F, .j44 B K D G E I, .j44 B K D G E J, .j44 B K D G G I
]
private def sp51 : List (OrigSpec) := [
  .j44 B K D I E F, .j44 B K D I E J, .j44 B K G I E J, .j44 B L D E J K, .j44 B L D G J K, .j44 B L E G F I, .j44 B L E G J K, .j44 B L F G J K,
  .j35 B L D E F G, .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F I K, .j35 B L D G I K,
  .j35 B L G D F I, .j35 B L G D I K, .j35 B L G E F I, .j35 B L G F I K, .j35 B L I E F G, .j44 B M D G E F, .j44 B M D I E J, .j44 B M D I E K,
  .j44 B M D K E F, .j44 B M D K E I, .j44 B M D L E I, .j44 B M D L J K, .j44 B M E L F G, .j44 B M E L J K, .j44 B M G K E F, .j35 B M G D I L
]
private def sp52 : List (OrigSpec) := [
  .j35 B M L D F J, .j35 B M L D G I, .j35 B M L D G K, .j35 B M L D I K, .j35 B M L E F G, .j44 B O D G E J, .j44 B O D I E J, .j44 B O D I J K,
  .j44 B O F I J M, .j44 B O I K E J, .j35 B O L E F G, .j35 B O L E J K, .j35 B O L F I K, .j44 B Q D F F I, .j44 B Q I M D J, .j35 B Q D E F G,
  .j35 B Q D E I K, .j35 B Q G D I M, .j35 B Q L D F K, .j35 B Q L D G I, .j35 B Q L D G K, .j35 B Q L D G M, .j35 B Q L D G O, .j35 B Q L D I K,
  .j35 B Q L D I M, .j35 B Q L D I O, .j35 B Q L D K M, .j35 B Q L E F G, .j35 B Q L E G I, .j35 B Q L E I K, .j35 B Q L F J K, .j35 B Q L F J M
]
private def sp53 : List (OrigSpec) := [
  .j35 B Q L G I K, .j35 B Q L G K M, .j35 B Q M D G K, .j35 B Q M D G L, .j35 B Q M D I K, .j35 B Q M E I K, .j35 B Q M G I K, .j44 B R L Q D O,
  .j35 B R Q D G K, .j35 B R Q D I K, .j35 B R Q D K M, .j35 B R Q D L O, .j35 D I F E F G, .j35 D I G E F G, .j44 D K E I E J, .j44 D K F I E J,
  .j44 D K G I E F, .j44 D K G I E J, .j44 D K G I F J, .j44 D K G I I J, .j35 D K G E F G, .j35 D K I E F G, .j35 D L E E F G, .j35 D L E E J K,
  .j35 D L F E I K, .j35 D L F E J K, .j35 D L G E F G, .j35 D L G E F I, .j35 D L G E F K, .j35 D L G E I K, .j35 D L G E J K, .j35 D L G F I K
]
private def sp54 : List (OrigSpec) := [
  .j35 D L G F J K, .j35 D L G I J K, .j35 D L I E F G, .j35 D L I E F K, .j35 D L I E J K, .j35 D L I F J K, .j44 D M F I E J, .j44 D M F I E K,
  .j44 D M F K E I, .j44 D M F K E J, .j44 D M F L E I, .j44 D M F L E J, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I E K, .j44 D M G I F J,
  .j44 D M G I F K, .j44 D M G I J K, .j44 D M G K E F, .j44 D M G K E J, .j44 D M G K F I, .j44 D M G K F J, .j44 D M G L E F, .j44 D M G L E G,
  .j44 D M G L E I, .j44 D M G L E J, .j44 D M G L F I, .j44 D M G L J K, .j44 D M I J F I, .j44 D M I K E F, .j44 D M I K E J, .j44 D M I K F J
]
private def sp55 : List (OrigSpec) := [
  .j44 D M I L E F, .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F J, .j35 D M F E I L, .j35 D M G E F I, .j35 D M G E F K, .j35 D M G E I L,
  .j35 D M G E J K, .j35 D M G F I L, .j35 D M G I J K, .j35 D M I E F G, .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F K, .j35 D M L E G I,
  .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F I K, .j35 D M L F J K, .j35 D M L G I K, .j35 D M L I J K, .j44 D O F I E J,
  .j44 D O F I J M, .j44 D O F J E K, .j44 D O F J E M, .j44 D O F K E J, .j44 D O F K J M, .j44 D O F L E K, .j44 D O F L I K, .j44 D O F L J K
]
private def sp56 : List (OrigSpec) := [
  .j44 D O G I E J, .j44 D O G I F J, .j44 D O G I J K, .j44 D O G K E F, .j44 D O G K E I, .j44 D O G K E J, .j44 D O G K E M, .j44 D O G L E F,
  .j44 D O G L E J, .j44 D O G L E K, .j44 D O G L E M, .j44 D O G L J K, .j44 D O G M E F, .j44 D O G M E I, .j44 D O G M E J, .j44 D O G M E K,
  .j44 D O G M F I, .j44 D O I K E F, .j44 D O I K E J, .j44 D O I K E M, .j44 D O I L E J, .j44 D O I L E K, .j44 D O I M E J, .j44 D O I M E K,
  .j44 D O K M E J, .j44 D O L M E F, .j44 D O L M E J, .j35 D O G F J K, .j35 D O I E F G, .j35 D O I E J M, .j35 D O I F J K, .j35 D O L E F G
]
private def sp57 : List (OrigSpec) := [
  .j35 D O L E F I, .j35 D O L E F K, .j35 D O L E F M, .j35 D O L E G I, .j35 D O L E G M, .j35 D O L E I K, .j35 D O L E J K, .j35 D O L E J M,
  .j35 D O L F I K, .j35 D O L F J K, .j35 D O L F J M, .j35 D O L G J K, .j35 D O L I J K, .j35 D O L I J M, .j35 D O L I K M, .j35 D O M E F G,
  .j35 D O M E I K, .j35 D O M E J K, .j44 D Q F K E O, .j44 D Q F K J M, .j44 D Q F L J K, .j44 D Q G I E O, .j44 D Q G J E O, .j44 D Q G K E O,
  .j44 D Q G K F M, .j44 D Q G L E G, .j44 D Q G L E O, .j44 D Q G L F J, .j44 D Q G L F K, .j44 D Q G L F M, .j44 D Q G M E O, .j44 D Q G M F I
]
private def sp58 : List (OrigSpec) := [
  .j44 D Q G M F J, .j44 D Q G M I K, .j44 D Q I K E O, .j44 D Q I K F M, .j44 D Q I K G M, .j44 D Q I L E O, .j44 D Q I L F J, .j44 D Q I L F K,
  .j44 D Q I L F M, .j44 D Q I L G K, .j44 D Q I L I K, .j44 D Q I M F J, .j44 D Q L M E F, .j44 D Q L M F I, .j44 D Q L M G K, .j44 D Q M O F I,
  .j35 D Q G E F G, .j35 D Q G E F I, .j35 D Q G E F L, .j35 D Q G E F M, .j35 D Q G E I M, .j35 D Q G E I O, .j35 D Q G E J K, .j35 D Q G E K M,
  .j35 D Q G E L M, .j35 D Q G F I M, .j35 D Q G F J O, .j35 D Q G F M O, .j35 D Q G I K M, .j35 D Q G I K O, .j35 D Q G I M O, .j35 D Q G J K M
]
private def sp59 : List (OrigSpec) := [
  .j35 D Q G L M O, .j35 D Q I E F G, .j35 D Q L E F G, .j35 D Q L E F I, .j35 D Q L E G I, .j35 D Q L E G K, .j35 D Q L E G M, .j35 D Q L E G O,
  .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E I O, .j35 D Q L E J K, .j35 D Q L E J M, .j35 D Q L E J O, .j35 D Q L E K M, .j35 D Q L E K O,
  .j35 D Q L E M O, .j35 D Q L F I K, .j35 D Q L F I M, .j35 D Q L F I O, .j35 D Q L F J K, .j35 D Q L F J M, .j35 D Q L F J O, .j35 D Q L F K M,
  .j35 D Q L G I K, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G J O, .j35 D Q L G K M, .j35 D Q L G K O, .j35 D Q L G L O, .j35 D Q L G M O
]
private def sp60 : List (OrigSpec) := [
  .j35 D Q L I J K, .j35 D Q L I J M, .j35 D Q L I J O, .j35 D Q L I K M, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q L K M O, .j35 D Q M E F G,
  .j35 D Q M E F I, .j35 D Q M E G I, .j35 D Q M E G K, .j35 D Q M E G L, .j35 D Q M E I K, .j35 D Q M E J K, .j35 D Q M G I K, .j35 D Q M G I O,
  .j35 D Q M G L O, .j44 D R F Q I K, .j44 D R G I E O, .j44 D R G J E O, .j44 D R G K E O, .j44 D R G K F J, .j44 D R G L E O, .j44 D R G M E O,
  .j44 D R G Q E J, .j44 D R G Q F I, .j44 D R G Q F J, .j44 D R G Q F K, .j44 D R G Q F M, .j44 D R G Q I K, .j44 D R G Q I O, .j44 D R G Q J O
]
private def sp61 : List (OrigSpec) := [
  .j44 D R I K E O, .j44 D R I K F J, .j44 D R I L E O, .j44 D R I M E O, .j44 D R I Q F J, .j44 D R I Q F M, .j44 D R I Q F O, .j44 D R I Q G K,
  .j44 D R I Q J O, .j44 D R K M E O, .j44 D R K Q E O, .j44 D R L M F I, .j44 D R L Q E F, .j44 D R L Q E J, .j44 D R L Q E O, .j44 D R L Q F I,
  .j44 D R L Q G K, .j44 D R L Q G O, .j44 D R L Q I O, .j44 D R L Q L O, .j44 D R M Q E O, .j44 D R O Q L O, .j35 D R G E F O, .j35 D R I F J K,
  .j35 D R L E F G, .j35 D R L F J M, .j35 D R L F J O, .j35 D R Q E G K, .j35 D R Q E I K, .j35 D R Q F I K, .j35 D R Q G I K, .j35 D R Q G I O
]
private def sp62 : List (OrigSpec) := [
  .j35 D R Q G K M, .j35 D R Q G K O, .j35 D R Q G L O, .j35 D R Q L M O, .j35 D S G F I R, .j35 D S L F I R, .j35 D S L G Q R, .j44 D T G L L Q,
  .j44 E K G J F G, .j35 E K I F G I, .j44 E L F G J K, .j44 E L F I J K, .j44 E L F J J K, .j44 E L G J F G, .j44 E L G J J K, .j44 E L I K J K,
  .j35 E L G I J K, .j44 E M F I J K, .j44 E M F L J K, .j44 E M G I J K, .j44 E M G J F G, .j44 E M G L J K, .j44 E M I K F G, .j44 E M I L F K,
  .j44 E O F I J K, .j44 E O F I J M, .j44 E O F J I J, .j44 E O F J J K, .j44 E O F J J M, .j44 E O F K J M, .j44 E O F L J K, .j44 E O F M J K
]
private def sp63 : List (OrigSpec) := [
  .j44 E O G I J K, .j44 E O G I J M, .j44 E O G K J M, .j44 E O G L J K, .j44 E O G L J M, .j44 E O G L K M, .j44 E O I J J M, .j44 E O I K J M,
  .j44 E O I L J K, .j44 E O I L J M, .j44 E O I M J K, .j44 E O L M J K, .j44 E Q F I J O, .j44 E Q F L J O, .j44 E Q G L I K, .j44 E Q G L J K,
  .j44 E Q I L J K, .j44 E Q I L J O, .j44 E Q J M F G, .j35 E Q L J K O, .j35 E Q L J M O, .j44 E R F I J O, .j44 E R G Q I K, .j44 E R I K F G,
  .j44 E R I M J O, .j44 E R L Q G I, .j35 E R F J M O, .j44 E S J K K O, .j44 E S J R M O, .j44 E T G J F G, .j44 E T O Q F G, .j44 E T O R L M
]
private def sp64 : List (OrigSpec) := [
  .j44 F K G I I J, .j44 F L G I J K, .j44 F L G J J K, .j35 F L G G I K, .j35 F L G I J K, .j44 F M G I J K, .j44 F M G L I K, .j44 F M G L J K,
  .j44 F M I L J K, .j44 F O G I J K, .j44 F O G I J M, .j44 F O G K J M, .j44 F O G L I K, .j44 F O G L J K, .j44 F O G L J M, .j44 F O G M J K,
  .j44 F O I K J K, .j44 F O I K J M, .j44 F O I L J K, .j44 F O I L J M, .j44 F O I M J K, .j44 F O L M J K, .j35 F O G I K M, .j44 F Q G I J O,
  .j44 F Q G I K M, .j44 F Q G K J M, .j44 F Q G K J O, .j44 F Q G L I K, .j44 F Q G L I M, .j44 F Q G L I O, .j44 F Q G L J K, .j44 F Q G L J M
]
private def sp65 : List (OrigSpec) := [
  .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G L K O, .j44 F Q G L M O, .j44 F Q G M I K, .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q G M K O,
  .j44 F Q G M L O, .j44 F Q I L G I, .j44 F Q I L J K, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L K O, .j44 F Q L M J K, .j35 F Q G I K M,
  .j35 F Q G I K O, .j35 F Q G J K M, .j35 F Q G J K O, .j35 F Q G J M O, .j35 F Q G L M O, .j44 F R G I J M, .j44 F R G I J O, .j44 F R G K J M,
  .j44 F R G K J O, .j44 F R G L I K, .j44 F R G L J K, .j44 F R G L J M, .j44 F R G L J O, .j44 F R G L K O, .j44 F R G M J K, .j44 F R G Q I K
]
private def sp66 : List (OrigSpec) := [
  .j44 F R G Q J K, .j44 F R G Q J M, .j44 F R G Q J O, .j44 F R G Q K M, .j44 F R G Q K O, .j44 F R G Q L O, .j44 F R G Q M O, .j44 F R I Q J O,
  .j44 F R L Q I K, .j44 F R L Q M O, .j44 F R M Q I O, .j44 F R M Q L O, .j35 F S G I K R, .j35 F S G I L M, .j35 F S G I M R, .j35 F S G J K L,
  .j35 F S G K Q R, .j35 F S G L Q R, .j44 F T G I I L, .j44 F T G I M R, .j44 F T G I O Q, .j44 F T G I O R, .j44 F T G J J L, .j44 F T G L I K,
  .j44 F T G L I L, .j44 F T G L K L, .j44 F T G L M Q, .j44 F T G L O Q, .j44 F T G L O R, .j44 F T G M O Q, .j44 F T I L O R, .j35 F T G I K L
]
private def sp67 : List (OrigSpec) := [
  .j35 F T G I L M, .j35 F T G I M Q, .j35 F T G I O R, .j35 F T G J K L, .j35 F T G K O S, .j35 F T G L M Q, .j35 F T G L O Q, .j35 F T G L O R,
  .j35 F T G Q R S, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j44 G O L M I K, .j44 G O L M J K, .j35 G O L I K M, .j44 G Q I L J K,
  .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q L M I K, .j44 G Q L M J K, .j44 G Q L M J O,
  .j44 G Q L M K O, .j35 G Q L I K M, .j35 G Q L I K O, .j35 G Q L I M O, .j35 G Q L K M O, .j44 G R I K K O, .j44 G R I L J K, .j44 G R I L K Q
]
private def sp68 : List (OrigSpec) := [
  .j44 G R L Q I K, .j44 G R L Q I O, .j44 G R L Q J O, .j44 G R L Q K L, .j44 G R L Q K M, .j44 G R L Q K O, .j44 G R L Q M O, .j44 G R M Q K O,
  .j35 G R Q L M O, .j44 G S I L J M, .j44 G S I L J R, .j44 G S I L K M, .j44 G S I L K R, .j44 G S I L M R, .j44 G S I L Q R, .j44 G S I M K R,
  .j44 G S L M I R, .j44 G S L M K R, .j35 G S I J K L, .j35 G S I K Q R, .j35 G S I M Q R, .j35 G S L I K M, .j35 G S L I K R, .j35 G S L I M R,
  .j35 G S L I Q R, .j35 G S L J K L, .j35 G S L J K O, .j35 G S L J Q R, .j35 G S L K M R, .j35 G S L K Q R, .j35 G S L M Q R, .j35 G S M I K R
]
private def sp69 : List (OrigSpec) := [
  .j35 G S M L Q R, .j35 G S Q L Q R, .j44 G T I L J L, .j44 G T I L K Q, .j44 G T I L M Q, .j44 G T I L O Q, .j44 G T I L O R, .j44 G T I L O S,
  .j44 G T I L Q R, .j44 G T L M O Q, .j44 G T L M O R, .j44 G T L Q O R, .j44 G T O R L Q, .j44 G T O S I L, .j35 G T I J K L, .j35 G T I J L M,
  .j35 G T I K M R, .j35 G T I L M S, .j35 G T I Q R S, .j35 G T L I K L, .j35 G T L I K Q, .j35 G T L I K R, .j35 G T L I L M, .j35 G T L I L S,
  .j35 G T L I M Q, .j35 G T L I O Q, .j35 G T L I O R, .j35 G T L I Q S, .j35 G T L I R S, .j35 G T L J K L, .j35 G T L J K Q, .j35 G T L J M Q
]
private def sp70 : List (OrigSpec) := [
  .j35 G T L J M S, .j35 G T L K M Q, .j35 G T L K M R, .j35 G T L K M S, .j35 G T L K O Q, .j35 G T L K O R, .j35 G T L K O S, .j35 G T L K R S,
  .j35 G T L L O R, .j35 G T L M O Q, .j35 G T L M O R, .j35 G T L M O S, .j35 G T L M R S, .j35 G T L Q R S, .j35 G T M I R S, .j35 G T M L O Q,
  .j35 G T M L O R, .j35 G T M Q R S, .j35 G T Q L O R, .j35 G T S L Q R, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M,
  .j44 I Q K M J O, .j44 I Q K O J K, .j44 I Q L M J K, .j44 I Q L M J O, .j44 I Q L M K O, .j44 I Q L O J K, .j44 I Q L O K O, .j35 I Q K J K L
]
private def sp71 : List (OrigSpec) := [
  .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J L M, .j35 I Q L J L O, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R K M J O,
  .j44 I R K O J M, .j44 I R K Q J M, .j44 I R K Q J O, .j44 I R K Q M O, .j44 I R L M J O, .j44 I R L Q J K, .j44 I R L Q J M, .j44 I R L Q J O,
  .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R L Q M O, .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R M Q K O, .j44 I R O Q J K, .j44 I R O Q J M,
  .j44 I R O Q K M, .j44 I R O Q K O, .j35 I R K J K L, .j35 I R L J K L, .j35 I R L J K M, .j35 I R L J K O, .j35 I R L J K Q, .j35 I R L K M O
]
private def sp72 : List (OrigSpec) := [
  .j44 I S L Q K O, .j44 I S L Q K R, .j44 I S O Q J K, .j44 I S O Q J M, .j44 I S O R J K, .j44 I S O R J M, .j35 I S L J K L, .j35 I S L J Q R,
  .j35 I S L K M R, .j35 I S L K Q R, .j35 I S L M Q R, .j44 I T L M O R, .j44 I T L Q R S, .j44 I T L S M O, .j44 I T M Q O R, .j44 I T M Q O S,
  .j44 I T M Q R S, .j44 I T O Q R S, .j44 I T O R R S, .j44 I T Q R M O, .j44 I T R S J O, .j44 I T R S M O, .j35 I T K J M S, .j35 I T L J K L,
  .j35 I T L J M S, .j35 I T L J O Q, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L J R S, .j35 I T L K M Q, .j35 I T L K M S, .j35 I T L K O Q
]
private def sp73 : List (OrigSpec) := [
  .j35 I T L K O R, .j35 I T L K O S, .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M O R, .j35 I T L M O S, .j35 I T L M Q R, .j35 I T L Q R S,
  .j44 J Q K M M O, .j44 J R K Q M O, .j44 J R L M K O, .j44 J R L Q M O, .j44 J S K M Q R, .j44 J S L M Q R, .j44 J T K Q M S, .j44 J T K Q R S,
  .j44 J T M Q R S, .j44 J T M S Q R, .j44 J T O Q K L, .j44 J T O R R S, .j44 J T R S M O, .j35 J T L M R S, .j35 J T L Q R S, .j44 K R L Q M O,
  .j44 K R O Q M O, .j44 K S L M Q R, .j44 K S L Q M R, .j44 K S L Q Q R, .j44 K S M Q Q R, .j44 K S O Q Q R, .j44 K S O R Q R, .j35 K S L M Q R
]
private def sp74 : List (OrigSpec) := [
  .j44 K T L M O Q, .j44 K T L M O R, .j44 K T L M O S, .j44 K T L M R S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L S M O,
  .j44 K T L S Q R, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S, .j44 K T O Q R S, .j44 K T O R R S, .j44 K T Q R M O, .j44 K T R S M O,
  .j35 K T L M O Q, .j35 K T L M O R, .j35 K T L M O S, .j35 K T L M Q R, .j35 K T L M R S, .j35 K T L Q R S, .j35 L T M Q R S, .j35 L T O Q R S,
  .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T R Q R S, .j35 L T S M Q R, .j35 L T S Q R S, .j44 M S O Q Q R, .j44 M S O R Q R, .j44 M T O Q R S
]
private def sp75 : List (OrigSpec) := [
  .j44 M T O R R S, .j35 M T S Q R S, .j44 O T R S Q R, .j35 O T Q Q R S, .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22))) (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))))) (.node (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32)))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37))))))) (.node (.node (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.node (.leaf sp55) (.leaf sp56)))))) (.node (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65))))) (.node (.node (.node (.leaf sp66) (.leaf sp67)) (.node (.leaf sp68) (.node (.leaf sp69) (.leaf sp70)))) (.node (.node (.leaf sp71) (.leaf sp72)) (.node (.leaf sp73) (.node (.leaf sp74) (.leaf sp75)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L M R,N G M Q,N L M Q,P R S T,P O Q T,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k D F M,k D F Q,k G O L,k G S Q,k I A J,k F B F,k F D B,k D G Q,k D I M,k B T B,k A A L,k D Q F,k I A Q,k D F O,k D M I,k E R L,k F A M,k K S I,k D G L,k D I O,k A Q T,k A R B,k A I G,k G F E,k I T K,k J G K,k F Q B,k G F S,k G E Q,k E I F,k B O I,k D F I,k E K L,k B B A,k A I F,k E R E,k J Q F,k K R L,k E Q A,k E Q O,k K B O,k J D G,k K Q L,k I T Q,k B E L,k K S J,k I T O,k F E O,k E J R,k L I B,k D M Q,k E O D,k K K F,k K S K,k K I A,k K I L,k E L G,k J D I,k E K D,k B K E,k J G M,k D J I,k K K B,k L E E,k D R R,k F G M,k E S O,k F I T,k D R D,k F R B,k J F O,k E I A]), ([N A B D,P K O Q,N L M Q,P E J O,P D G L,P L M T,P G K Q,P K Q T,P A E F],[k A A J,k A A M,k D J I,k A A L,k I B A,k F T M,k F T S,k J B B,k K K F]),
  ([P E I K,P B E F,P D L M,N L M Q,P A E F,P O Q T,P I J O,N F G I,P R S T,N D M Q,N D M O],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A O,k B B B,k E G D,k F B F,k F D B,k D I M,k A R A,k F Q K,k D I O,k A S O,k D Q J,k G I J,k I Q L,k J E Q,k J L K,k L I B,k E Q F,k F D I,k E R I,k K T I,k D E R,k L F Q,k E O F,k D E Q,k L J E,k F K F,k A F K,k I J K,k D R M,k D K O,k F M I,k I B B]), ([N K O Q,P A E F,P O Q T,N G M O,P R S T,P D F I,P F I L,P G I M,N L M O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k D I M,k A A L,k F D S,k F E Q,k K S B,k B J R,k G K B,k F Q L,k L I D,k K T L,k E I G,k K B L,k K B O,k K R O,k F Q T]),
  ([P F I Q,P D F I,P R S T,N L M Q,P O Q T,N G M O,N D M Q,N D M O,N G M Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k J G L,k J G O,k G J L,k F D B,k B F Q,k B T B,k A A L,k D Q F,k D F I,k B T S,k J L E,k J L F,k B D B,k D M J,k D S T,k E G L,k E Q M,k L J F,k L J G,k D E R,k L F Q,k D E Q,k G K B,k K S K,k E G O,k G J Q,k G J T,k L I B,k E M A]), ([P I K Q,P A D G,N I K O,P F I L,P L M T,N F I Q,P G I K,N L M Q],[k A A J,k A A O,k B F J,k K K B,k D Q F,k E G O,k F O A,k I Q J]),
  ([P K L T,N I K O,P F I L,P D F I],[k A A A,k A A B,k A A J,k A A O,k B Q A,k L D E,k D Q F,k B O T,k G G L,k G J Q,k E G O]), ([N I L M,P L M T,N F I Q,N L M Q,P K Q T,P R S T,P D F I,P K O Q],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k E S T,k F A M,k K S K,k F B F,k F D B,k A A L,k D Q F,k L J K,k G E Q,k G F E,k L I B,k E Q F,k E R I,k B J I,k G S F,k E I A,k G G G,k E S O,k G K T,k L J J,k D L R]),
  ([P F G I,P A D G,N G L Q,N F K O,P L M T,N K Q R,N L M O,P E J K,P I L M],[k A A B,k A A E,k A A I,k A A J,k A A M,k A A O,k G Q K,k E T K,k A A L,k D Q F,k D O Q,k A I G,k A B M,k A I F,k F O K,k I Q T,k I R A,k E J J,k D J I,k J G E,k F G L,k D R J]), ([P A D G,N K Q R,P D F I,N G L Q,N F K O,P E J K,P L M T,P I L M,N L M O],[k A A B,k A A E,k A A I,k A A J,k A A O,k G K B,k L J M,k E T K,k D Q F,k B B K,k E Q K,k E R K,k F R R,k F O A,k I Q K,k I Q M,k E J J,k D J I,k J F K,k I B I,k D R J]),
  ([N K Q R,P I L M,P L M T,P K O Q,P D F I,N G L Q,N L M O,N D M Q,N J K Q],[k A A D,k A A E,k A A I,k A A J,k A A M,k A A O,k G K B,k E M O,k F B E,k A A L,k D Q F,k K E L,k A I G,k G F E,k L J O,k E R I,k D L R,k J L I,k G L D,k E K F,k E Q K,k K J T,k D L T,k D T L,k J G G,k F O K,k G A Q,k I B F,k I I F,k D K L]), ([P K O Q,P D F I,P R S T,P M S T,N D M Q,N F I Q,N L M Q,P O Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k D E R,k G T G,k D D F,k L F Q,k A A L,k D Q F,k D E Q,k E I E,k D D I,k A Q T,k A I I,k L J L,k D F F,k E K K,k G I L,k G K B,k E M E,k K E I,k G S R,k L J Q,k L F G,k L I B,k G R T,k K O M,k E Q K,k G F D]),
  ([P F G I,N F J K,P F J Q,P E K O,P I L M,P L M T],[k A A I,k A A J,k A A M,k A A O,k B G J,k G Q K,k A A L,k D M K,k K J O,k A R B,k I B G,k E D A,k F O K,k J D B,k J G D,k D J J,k D R E,k F G L]), ([P L M T,P D F I,P E K O,P F J Q,N L M O,P G O Q,P R S T,P J K O],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k K S B,k G K B,k E T B,k K B S,k G S R,k L J S,k B M K,k B B K,k E Q K,k E R K,k F R R,k G L D,k D L R,k F O A,k J B G,k J F J,k D J J,k D R E,k I B I]),
  ([P D F I,N D M O,P R S T,P M S T,N D M Q,N L M Q,P O Q T,N G M O,N G M Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L J I,k D I M,k A A L,k D Q F,k L J R,k D I O,k E G B,k A I I,k J E O,k E O L,k F D J,k F E Q,k L F L,k D F I,k E S D,k J E Q,k K S B,k E M A,k B Q J,k I A A,k E J D,k L J T,k L I D,k B T L,k E T B,k B T K,k G G K,k E I A]), ([N L M T,P A E F,P O Q T,N G M O,P G O Q,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k K O G,k L F Q,k G S T,k L I D,k A A L,k F D R,k F E O,k K T L,k F Q L,k E I G,k K B L,k K B O,k K R O,k F Q T])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P I L M,N G M Q,P O Q T,N D F I,P G O Q,P R S T,P E K L,P L M T,P G I M,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k B J R,k G S T,k B S S,k E D L,k A A L,k D Q F,k B M J,k F D R,k E D M,k F R M,k G Q R,k K I Q,k A Q T,k A R B,k G O Q,k A I G,k B M I,k B F L,k L F G,k F M A,k A S O,k B B A,k A I F,k G G B,k D L F,k A D J,k D L J,k D R D,k K E F,k G I L,k F M G,k F I A,k E M E,k D J I,k D J J,k G S R,k I Q G,k J A L,k E M O,k E O K,k K D M,k G T G,k D O K]), ([P G L M,N K Q R,P F I K,N G L Q,P A D G,P L M T],[k A A D,k A A E,k A A J,k A A M,k A A O,k B M F,k F O A,k A A L,k F D B,k A Q T,k G O Q,k A S O,k K D J,k D Q J,k E M A,k I Q L]),
  ([N K Q R,N G L Q,N L M Q,P A E F,P K O Q,P L M T,P E J O,P K Q T,P F I K,P B D F,P A D G],[k A A E,k A A J,k A A M,k L K E,k F B F,k A E F,k A A L,k E E S,k E R L,k A I G,k F Q K,k A I F,k E R I,k F G M,k L J E]), ([P K L T,P B D F,P E J K,P F J K],[k A A B,k A A J,k A A M,k G I R,k K I T,k A E F,k A A L,k D J I,k A I G,k F I A,k A I F]),
  ([P M Q R,P M R S,P R S T,P O Q T,P M S T,P L Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q A,k G O O,k G S S,k I A K,k I A S,k D G Q,k D I M,k F E A,k A A L,k D Q F,k B O T,k E O G,k L J D,k D G L,k D I O,k A Q T,k A R B,k A I G,k D F J,k A Q M,k B O I,k B T S,k A S O,k B B A,k A I F,k J E O,k L K A,k D Q J,k E S D,k A J R,k A K M,k D L J,k D R D,k E D I,k B O R,k D L R,k E E K,k A B J,k B O Q,k L K B,k L K D,k K S B,k K S J,k E D Q,k F E O,k E O D,k D E R,k K S K,k B A I,k D E Q,k E D K,k L K G,k L I B,k L K F,k B O B,k F O E,k B M I,k I Q L,k F M E,k E M A,k K E A]), ([P A B D,P B D F,P M Q T,N D G L,N M Q R,P F I M],[k A A D,k A A E,k A A J,k A A M,k A A O,k F F R,k A E F,k A A L,k A I G,k A Q T,k A I F,k A S O,k F I A,k D Q J,k K I R,k K J B,k E M F,k I R I,k I S F,k I D L,k F S A]),
  ([P B D F,P E J O,P O Q T,P M O Q,P E J M,P M Q T,N M Q R,N I M O,P F I L,P G L Q,P L Q T],[k A A A,k A A B,k A A E,k A A J,k A A M,k F F R,k A E D,k A E F,k A A L,k B T D,k A G G,k A G F,k A E M,k G A B,k I Q J,k E G S,k L K J,k D J I,k I Q M,k I S G,k B A I,k G S K,k K S B]), ([N A B D,P G K M,N M Q R,P M Q T,P F J K,P G L Q,P L Q T,N B D F],[k A A B,k A A E,k D J M,k D J O,k F F R,k G J K,k I Q Q,k G A B,k G L R,k D J T,k K B E,k G L K,k F E J]),
  ([P D G L,P G K M,P M Q T,N M Q R,P G I M,P F J K,P G L Q,P L Q T],[k A A D,k A A E,k A A M,k A O E,k F O E,k F F R,k B K A,k A A L,k D L R,k G L R,k A M D,k G O R,k G L E,k K B E,k F E J,k B R T,k G L K,k A O M,k A L K]), ([P G L Q,P M O Q,P O Q T,N M Q R,P M Q T,P L Q T,P M O R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q A,k G T A,k F F R,k G S R,k B K A,k A A L,k D Q F,k B O T,k B L M,k E F J,k E T B,k K T L,k K T S,k L F E,k B I O,k A R B,k G E T,k G F I,k E I G,k B Q S,k B B A,k E Q A,k E Q M,k E R D,k L E J,k K T O,k L K M,k E O F,k I Q J,k B A M,k E G S,k L K K,k D R D,k A K S,k I Q O,k I S I,k G K M,k E G O,k G S K,k K T R,k K D B,k F E S]),
  ([P E J K,N E F K,N G L Q,N F G L,P M O Q,P O Q T,N M Q R,P B D F,N E G L],[k A A E,k A S D,k F F R,k L K G,k B M F,k L G Q,k J S B,k E J F,k F E J,k K D R]), ([N D G L,P M O Q,P O Q T,N G L Q,N M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k D R T,k E E T,k B Q A,k F F R,k A A L,k D Q F,k A E I,k B O T,k G T Q,k B M F,k K S T,k A Q T,k I Q I,k A I F,k J F G,k E I L,k I S D,k A S O,k E K O,k K D T,k A T M,k B G B,k E J O,k D Q J,k A M G,k D R A,k I Q K,k J F L,k I Q L,k A J E,k D L Q,k D R K,k L K Q,k D Q L,k I S G,k E O A,k K D O,k E I M,k G T R,k B Q B,k B Q E,k E O T,k E L R,k E E L,k F M B,k L G Q,k K O M]),
  ([P F J K,N E J K,P O Q T,N M Q R,P R S T,P M O Q,P K L T,N G L Q],[k A A B,k A A D,k A A E,k A A J,k A A M,k A A O,k A S B,k D A O,k F R O,k K I T,k F F R,k A A L,k D Q F,k D A M,k B M F,k A Q T,k A R E,k K A L,k B D F,k B L G,k K O M,k G F S,k G F D,k K B E,k E O T,k B A D,k G T R,k E O A,k D O L,k K D O]), ([P K L T,P B D F,P M O Q,P O Q T,N G L Q,P M Q T,P R S T,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k L K R,k B Q A,k D A O,k G M K,k L D E,k D D G,k F F R,k I A T,k A E D,k A E F,k A A L,k D A M,k D B E,k B M F,k G T M,k A G G,k A I G,k A R B,k E I J,k A G F,k A I F,k B G M,k F S S,k K I D,k A E M,k A K E,k B G L,k B L G,k B L I,k F I F,k F S Q,k F S R,k D J I,k D J J,k D K D,k D O G,k E S B,k G I R,k G A F,k L K S,k D L K,k E D O,k E D Q,k E D R,k A B K,k G T D,k G T G,k K T T,k E O J,k E O K,k G A S,k J B O,k J D E,k K K A,k G S B,k F M L,k I R M]),
  ([P D E K,P D E J,P E J M,P A D G,P M O Q,P O Q T,N D I M,P E K O,N D G M],[k A A M,k J D E,k J B O,k G S B,k L D T,k K K A,k I R L,k F M L]), ([P A B D,N F G L,P M Q T,N M Q R,P D G L,N A L M,P B D F],[k A K F,k I E E,k A K I,k E E A,k A E O,k K I I,k F I R])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N F J K,P E J M,P D E K,P M O Q,P O Q T,P D E J,N D G M,P B D I,P M Q T,P A F G,N M Q R,N D F J],[k A A A,k A A G,k A A K,k D L K,k E D Q,k E D R,k D I M,k A B K,k G T G,k K T T,k E O L,k G A S,k L L A]), ([P F J K,P D E J,N G L Q,N K M R,P O Q T,N K M O,P M Q T,P B D F,N F G L,N M Q R,N K Q R],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k B G D,k F F R,k A E F,k D I M,k B G B,k B M F,k D I O,k B D L,k K B E,k E R D,k F E J,k F R S,k K D R,k K J S,k E A S,k E J F,k B B O,k A F B,k E Q A,k G B B,k D M G,k J D F,k A B Q,k E O D,k E O F,k L D G,k K T E,k F M L,k G R L,k I O Q]),
  ([N F G L,P B D F,P O Q T,P M Q T,N M Q R,P M O Q,N G L Q,N K M R,N K M O,N K Q R],[k A A A,k A A E,k A A J,k A A O,k D O J,k E A J,k L K R,k F F R,k A E M,k B M F,k B E A,k E R K,k E S B,k F S I,k G E J,k G A F,k L L B,k D J I,k D J J,k L L E,k E I D,k B Q E,k I T I,k G T R,k D K D,k E I M,k I K Q,k K D O,k L L D,k E O A]), ([P B D F,N M Q R,P O Q T,P M Q T,N G L Q,P R S T,P M R S],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q A,k F F R,k A E D,k A E F,k D G Q,k D I M,k A A L,k G T M,k D G L,k D I O,k A G G,k A I G,k A Q T,k L K R,k L K T,k A G F,k A I F,k E K O,k L G Q,k L I A,k L I B,k A E M,k B K T,k L L F,k A F K,k F S O,k F G M,k F S Q,k G B E,k E R D,k D J I,k D J J,k K R G,k I T K,k K Q R,k E S B,k F E J,k G A F,k I T S,k J B O,k E M O,k E O K,k D E R,k G T G,k D E Q,k E K K,k K Q M]),
  ([P D L M,P G K Q,P O Q T,P F G L,P L M Q,P M Q T,P M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k F O R,k G B E,k G Q L,k G O I,k D I M,k B T D,k A A L,k D Q F,k E L I,k D I O,k K S B,k I J F,k A I G,k G F S,k F E O,k D K L,k D E R,k K R A,k I D F,k D E Q,k D T L,k G I D]), ([P F J K,N E J K,P O Q T,P J K Q,N G L T,N G M O,N F G M],[k A A O,k E G J,k K B O,k A Q T,k E M M,k E K K,k D E Q,k K Q M]),
  ([P I M O,P A B D,P D I L,P E J M,P B E J,P M O Q,P O Q T],[k G O E,k L D T,k I K D,k F J O]), ([P A B D,P G M Q,P D I L,P M Q T,P B E F,N G I M,P E J M,P B E J,P M O Q,P O Q T],[k A A M,k L L K,k A A L,k E Q M,k G B R,k I I F,k K O A,k F J O]),
  ([P J K M,P D E J,P O Q T,P F G L,N M Q R,P M Q T,P M R S],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D I G,k B Q E,k G T D,k G T E,k F F R,k K S E,k D G Q,k D I M,k A A L,k A I O,k D I R,k F B I,k D E D,k F G F,k D G L,k D I O,k A Q T,k G F S,k I Q S,k G F F,k G T S,k K R G,k E R I,k E K S,k L L I,k K Q O,k I T K,k I T S,k E O A,k E S B,k E M O,k L L J,k D M K,k D T A,k E I E,k E I G,k F K R,k G T G,k K T T,k D K Q,k E O K,k K Q F,k L L L,k D J J,k I B A,k J B O,k G A F]), ([N J K M,N G L T,P O Q T,P M O Q,P M Q T,N M Q R],[k A A B,k A A J,k A A M,k A A O,k F E J,k D A G,k A A L,k D Q F,k K Q R,k A Q T,k E K J,k E K O,k K Q L,k B K T,k L G Q,k G F E,k E R D]),
  ([P F G L,N M Q R,P O Q T,P M Q T,N B D F,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q A,k F F R,k D G Q,k D I M,k A A L,k D Q F,k B T D,k G T M,k D G L,k A Q T,k A R B,k G F S,k E K O,k B B A,k K R G,k L L O,k B K T,k D R D,k B Q E,k G T E,k L L M,k G F E,k B Q D,k D E D,k A I L,k E R I,k D R E,k L L I,k B D F,k I T K,k I T T,k K J G,k K B O,k G E Q,k F E S,k K B B,k K Q F,k E T E,k L A B,k I T L,k E G O]), ([N G L T,P M Q T,P M O Q,P O Q T,N M Q R,N A L O,N G L M,N F G L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K R G,k L L O,k F B O,k B E A,k E G F,k E R K,k K I I,k K I J,k D I M,k D Q F,k K B E,k B T D,k E S B,k A D T,k E J O,k E J S,k A S E,k D M K,k D T A,k E I G,k A S F,k I S Q,k J B K,k A S D,k I E I,k K T T,k G A F,k D K Q,k K Q F,k I B A,k L L L]),
  ([P A B E,P D G I,P O Q T,P M O Q,N G I M,P B E F],[k A A I,k A A M,k A A L,k F K Q,k I B B,k E Q K,k E Q M,k F M L,k L D T]), ([N G I M,P J K M,N I L M,P M O Q,P O Q T,P E J M,P E K O,P G M Q,P M Q T,N B L M,P I M Q,P A E F,N D I J,P D I L,P B E F,N E J K],[k A A J,k A A M,k D Q L,k A A L,k I R L,k L L S,k D K Q,k L L L,k D J J,k D K D,k I B A,k G A S,k G A F,k J D E,k J B O,k L D T,k K K A,k F T E]),
  ([N F J K,P M Q T,P G L T,N D L Q,P M O Q,P O Q T,N M Q R,N G L Q,N F G L,N B D F],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k L K R,k E G I,k D R E,k F F R,k D I M,k A S E,k D M K,k D Q F,k D T A,k E I D,k E I E,k E I F,k E I G,k A Q F,k B M F,k B T D,k D I O,k A S D,k B Q E,k G T G,k J K Q,k K T T,k I T K,k E R K,k G T R,k E O K,k E S B,k G E J,k E I M,k G K K,k I S T,k E O A,k L L T,k G L E,k G S B,k D R M,k F I R,k D J J,k D K D,k J D E,k G A S]), ([N I K M,P D E J,N K M O,P K M Q,P M Q T,P B D I,N K M R,P F J M,P D F J],[k A A D,k A A K,k A A M,k A A O,k E B K,k F A I,k A A L,k A I O,k A F O,k G E O,k G B B,k E Q A,k J D F,k K T E,k E O F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B D,P K M Q,P M Q T,N G L Q,N F K M,N J K O,N J K M,P M R S,P R S T,P O Q T,P F J K,N B D F],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k D E G,k D I L,k D J O,k D J Q,k B G D,k D J D,k I A Q,k D J E,k D J I,k D G Q,k D E J,k G K I,k A L D,k B G B,k D I R,k L L Q,k D G R,k G K J,k L I A,k B D L,k L G R,k D B D,k E J G,k E R F,k E I Q,k G L K,k K J S,k A M F,k D J T,k A L I,k D K D,k L M B,k G R L,k L D L,k I O Q,k F T E]), ([P I K M,P B D I,P A B D,N F K M,P K M Q,P M Q T,P M O Q,P O Q T],[k A A A,k A A B,k A A J,k A A O,k L D L,k I A B,k G T D,k D Q F,k F J O,k E J F,k D A G,k I Q T,k E I J,k B G B]),
  ([P B D I,P A B D,P D F M,N M Q R,P M O Q,P O Q T,N F K M,P K M Q,P M Q T,P D E K],[k A A A,k A A B,k A A J,k A A M,k A A O,k L M E,k B Q A,k D Q F,k B O T,k F J I,k E F F,k I S L,k L G Q,k E J O,k L D E,k J G F,k F J O]), ([N I K M,P D G I,P G J K,P M O Q,P O Q T,P K M Q,P M Q T,N B D I],[k A A A,k A A B,k A A J,k A A M,k A A O,k D S D,k B L A,k B Q A,k A A L,k D Q F,k A L K,k B K T,k B O T,k G L K,k G F E,k E R D,k L G Q,k G K O,k K O M,k E Q E,k G F D]),
  ([P M R S,P M S T,P R S T,P L Q T,P O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L K I,k B Q A,k D G Q,k D I M,k A A L,k D Q F,k F F R,k D G R,k D I A,k D G L,k F D S,k A Q T,k K S T,k D G M,k E K O,k L K O,k B K T,k B M F,k B M M,k L K R,k L L G,k G F E,k L L Q,k E R R,k K D T,k F S K,k G O M,k D R K,k A E B,k L L R,k L M A,k B D F,k K B E,k K B L,k F E J,k K D R,k A L G,k L M D,k A I Q,k F I R,k G J F,k L M F,k D R M,k L M G,k G M Q,k I A B,k L D L,k E A D,k E J F,k E R D,k I I Q,k G L K,k K J S,k D K L,k F M L,k I B M]), ([P K M Q,N K M O,P M Q T,N B D I,N G L Q,P D G L,P I K M],[k A A D,k A A J,k A A M,k A A O,k G M Q,k L D L,k A A L,k D Q F,k D K E,k A I G,k I Q B,k A I F,k E R D,k G L K,k K J S,k K Q R,k F I R,k G F S,k A E O,k D R M,k K D R,k F M L,k D R I,k E J F,k A I Q,k I I K,k G J F,k D K L,k E A D,k I B M]),
  ([P G L T,N B D F,P M O Q,P O Q T,N M Q R,N G L Q,P M Q T,P R S T,N G L M,P J K M],[k A A G,k A A J,k A A M,k A A O,k A A L,k D Q F,k G F S,k E R R,k K B E,k G O M,k L M A]), ([N G I L,P J K M,N I L M,N B D I],[k A A M,k A A O,k E Q J,k K J G,k A A L,k A Q T,k I I F,k J R F,k D T A,k B D F]),
  ([N G L T,P E K O,P M O Q,P O Q T,P J K M,N I L M,P G M Q,P M Q T,N B L M,P I M Q,P A E F,N D I J,P D I L,P B E F,N E J K,N M Q R,P G J M],[k K Q F,k K Q O,k L L T,k E O A]), ([P G L T,P M O Q,P M Q T,N M Q R,P O Q T,N G L Q,N K M R,N K M O,N K Q R,P R S T,N G L M,P J K M],[k A A J,k A A M,k A A O,k L M K,k A A L,k D Q F,k L L F,k G F S]),
  ([N F G L,P M O Q,P M Q T,P O Q T,N M Q R,P R S T,N G L M,N G L T,N G L Q],[k A A G,k E R L,k L L R,k E R R,k D F G,k F S K,k A E B]), ([N L Q R,N F G M,N G M O,N F G I,N G L Q,P I K R],[k A A A,k A A K,k A A M,k A A O,k K K Q,k K T L,k E Q F,k E I G,k K T R,k K B O,k F E S]),
  ([P F J K,N F I K,N D L M,N M R S,N G L T,P M Q T,P M R T,P J K M,N F G I,N G M O],[k A A D,k A A G,k A A J,k A A K,k A A O,k K B B,k E G D,k D I D,k D Q F,k K Q F,k D I E,k I T K,k E T F,k K B O,k I T L,k F E S,k E G O,k L A B]), ([P M O Q,P M Q T,P O Q T,N M R S,P R S T,P I K M,N B D I,P L Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k I A B,k B Q B,k B Q A,k D I D,k D J D,k I A T,k D S G,k A A L,k D Q F,k F G F,k G T R,k D I E,k D I I,k F F S,k D I F,k A Q T,k A R B,k A I G,k L K O,k B T D,k G T M,k A S O,k E K S,k B B A,k A I F,k B M F,k L K R,k E K O,k D Q J,k L M J,k B K T,k D E E,k D E F,k E T O,k F E J,k L F K,k G F E,k D E I,k L M L,k L M O,k E R I,k G E Q,k K Q Q,k K R G,k L M Q,k D B S,k L L I,k E J E,k I T K,k I T M,k I T R,k J A D,k E S B,k E M B,k D K D,k L M R,k F G M,k G E L,k D R D,k A G T,k I T T,k L M S,k A S D,k B G K,k D M K,k D T A,k E I E,k K T T,k G T G,k L M M,k E O K]),
  ([N G I T,N F G M,N B D I,P J M O,P F M R,P M R T,P I L T],[k A A I,k A A M,k A A O,k K G T,k B K G,k A A L,k K J J,k I I F,k B D I,k D T D]), ([P M Q T,P I K M,N M R S,P R S T,N B D I,P O Q T,P L Q T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L M T,k D I D,k D J D,k D I M,k A A L,k D Q F,k F F M,k D I E,k D I F,k F A D,k F B T,k F D S,k F F F,k F G E,k B S T,k G F T,k K S E,k E I D,k F E J,k F E L,k B S A,k G M Q,k G R L,k L D L,k K T Q,k I A I,k G O M,k G S R,k A Q I,k B M M,k J D S,k E J Q,k L O A,k B K E,k G F D,k G F S,k E Q J,k K B M,k K D M,k A S G,k D T D,k E M O,k D Q M,k I I R,k I O R,k D K R,k F M L,k I B B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F G L,N G I K,N B D I,P I K O,P O Q T,N D I K,N E F M,N K Q R,P J M O,P F J K,N G L Q],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A O,k E G I,k K D M,k B Q F,k D I M,k E M O,k B R B,k D I O,k F D S,k I I R,k B S S,k B M M,k K B L,k K B M,k F E O,k A S G,k D T D,k L D O,k D K R,k D Q M,k I I F,k I B B,k I O R,k E Q J,k F M L]), ([N F G I,N G L T,P I J M,P M S T,P J M O,N G I O],[k A A I,k A A O,k K B I,k E Q K,k E I R,k L D F,k B K E,k B K G]),
  ([P I K M,N B D I,P M S T,P O Q T,P R S T,P L Q T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L M I,k B Q B,k D I M,k A A L,k D Q F,k D I D,k L O B,k D I O,k F D S,k D I E,k D G M,k D G O,k F A B,k F B S,k F E D,k F F E,k F G D,k G F T,k B R M,k K S E,k E I D,k F E J,k F E L,k B S A,k K T Q,k L A F,k I A I,k G O M,k G S R,k A Q I,k J K T,k K K G,k J D S,k L O D,k G F S,k K Q G,k L O E,k G E Q,k I I F,k K J J,k D T D,k B D I]), ([P F G I,P G J K,P O Q T,N I K M,N B D I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D S D,k B L A,k D I M,k A A L,k D Q F,k B K T,k D I O,k I I F,k G E O,k G E Q,k G F D,k G F E,k D T D,k A L M,k F A I,k K J I,k K O M,k F E O,k L G Q,k G L L,k F F E,k K B J]),
  ([N B E F,P F J M,P B E G,P J M O,P D I K,P I J M,P M S T,N I K M,P O Q T,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k A G E,k B Q A,k K B T,k D I M,k A G J,k D K L,k D Q F,k I I I,k B O T,k D I O,k F D S,k B B A,k D S T,k G G G,k G G L,k G G M,k I Q J,k K B R,k L D F,k B F F,k G M A,k G M R,k E A A,k D T F,k E T Q,k J T A,k J D R,k I D F,k F O S]), ([P F G L,P G K O,P D I K,N B D I,P G I K,P I J M,P J M O,P O Q T,P O S T,P R S T,P B E F],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B J D,k G T R,k D I M,k A A L,k D Q F,k D I O,k F D S,k F G E,k A R B,k G B Q,k G D F,k G D J,k I J F,k B B A,k E B S,k K J M,k K Q G,k K R A,k G B F,k E T G,k F D I,k J E L,k J D Q,k D K D,k E G M,k F G M,k J E F,k D R D]),
  ([P F J M,P J M O,P O Q T,N B D I,N I K M,P I J M,P R S T,P G I K,P O S T,P M S T,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D S D,k G R G,k B I F,k B Q A,k K B T,k D I M,k A A L,k D Q F,k D G Q,k B L A,k L O G,k B O T,k F D S,k A Q T,k A R B,k A I G,k B K T,k E B S,k A S O,k B B A,k G G R,k G F E,k D Q J,k D T J,k K B J,k L O I,k L O J,k K B M,k B M M,k F S B,k G E F,k G M A,k G S R,k I J S,k I Q L,k I Q R,k K T M,k E G M,k D K D,k E O B,k I Q O,k J T E,k D R D,k F I A,k I D L,k K J D,k J A M]), ([P F I K,P A B D,P F J K,P R S T,P I J M,P J M R,N F G L],[k A A A,k A A B,k A A G,k A A M,k B Q A,k K B A,k K T M,k B O T,k G S R,k E D F,k K D J,k K T G,k L I B,k G J Q,k K I O,k D R D,k F I A]),
  ([N F J M,P G I K,P I J M,P R S T,P F J K,N B D I,N I K M,P G I L,P M S T],[k A A B,k A A D,k A A G,k A A M,k A A O,k D S D,k B G D,k A A L,k D M L,k E I Q,k E I R,k B G B,k K T M,k G M L,k L D D,k L D F,k G S R,k D K D,k B J O,k B K E,k F Q R,k K D M,k L O L,k L E M,k A K R,k F I D,k D R F,k G K I,k I Q Q,k L I B,k F I R,k E S O,k D R M,k G K T]), ([P J M O,N B D I,P O Q T,N I K M,P I J M,P R S T,P G I K,P O S T,P M S T,P F J M,P I J O],[k L O K,k B R B]),
  ([N B D I,P M S T,P L Q T,P R S T,P O S T,P O Q T],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k L M I,k L O F,k D I M,k A A L,k D I D,k B R G,k D I O,k A Q T,k D I E,k F D F,k K S R,k E I D,k E K J,k L O G,k E O T,k E Q A,k E Q E,k E Q J,k L O M,k L O O,k F F E,k F F I,k D G O,k D G M,k L K O,k L L O,k L M G,k L K R,k A L J,k D R M,k A L I,k F I R,k D K D]), ([P D E J,P I J O,P K M Q,P R S T,P M O Q,P O Q T,P B D I,P E J K,P E J M,N I K M],[k A A B,k A A G,k A A K,k D D O,k D G O,k I S M,k G I R,k D E R,k D G M,k A F Q,k L G Q,k L I B,k D E Q,k G B B,k G A M,k J D F,k K T I,k E O F]),
  ([P G I K,P G L T,P B D I,P D G L,P K M Q,P R S T,P M O Q,P O Q T,P E J K,P E J M,N I K M],[k A A A,k A A B,k A A D,k A A J,k A A M,k A A O,k B Q A,k A A L,k D Q F,k B O T,k G E O,k E Q A,k L O R,k D J I,k F I R,k F J I,k A F E,k A L L,k I I O]), ([N J M O,N I K M,P O Q T,P B D I,P R S T,N J K M,N M Q R,P F J M,P L Q T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F D E,k D J D,k D I M,k F F I,k A A L,k D Q F,k D I R,k F F F,k A Q T,k D G T,k E K J,k D G M,k L K O,k L L O,k L K R,k G F S,k K D O,k E O A,k B A D,k L O S,k E Q E,k F A I,k G F D,k L G Q,k K O M]),
  ([P G L T,P J M O,P O Q T,N M R S,P B D I,P I J M,P R S T,P F J M,P L O T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k G T R,k B Q A,k D I M,k A A L,k D Q F,k B O T,k F D S,k F G E,k G F S,k K S E,k K B M,k F E L,k B M M,k F S B,k G E F,k G S R,k I J R,k E F J,k K T M,k K T Q,k I D M,k E O B,k D J I,k I S M]), ([N I K M,P I J M,P B D I,N M R S,P O Q T,P F J M,P L O T,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q D,k D F T,k D I D,k A E K,k D I M,k A A L,k D Q F,k B G G,k D A G,k D I E,k D I O,k D I S,k F D S,k A Q T,k L O T,k E K O,k G R E,k L Q A,k B K T,k F B S,k B M S,k K R L,k G F E,k G F T,k K B M,k K B J,k B D I,k I Q S,k K R A,k K R D,k K J J,k A F T,k F D I,k F E O,k D E S,k G E Q,k G B F,k K B G,k J D O,k J E B,k K Q G,k E S D,k E M B,k E T G,k B O R,k J D Q,k B O Q,k E G M,k G G F,k K F O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P J M O,N G L T,P F J M,P O Q T,P I K M,N M R S,P I J M],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k G R E,k D I M,k A A L,k D Q F,k D I O,k F B T,k F G E,k G F T,k K S E,k B D I,k F E L,k K J J,k L A F,k G E Q,k K Q G,k K B I]), ([N F G I,P M O Q,P O Q T,N G L T,N D I J,P D I L,P G J M,N E F K,P R S T,N M R S,P M R T,N D L M,N F I K,N G L Q,P I K R],[k A A A,k A A D,k A A G,k A A J,k A A O,k D G O,k K R G,k D I J,k E F S,k E G D,k D I D,k I A T,k D Q G,k D G M,k K Q Q,k G O B,k D I E,k E F R,k I T K,k D B S,k L L O,k E S B,k L M R,k E J E,k L M S,k G E L,k A S D,k B G K,k D M K,k D T A,k E I E,k A G T,k K T T,k G T G,k L M M,k E O K]),
  ([N G L T,P I J M,P R S T,P B D I,P F J M,P M S T,P O R T,P O Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q A,k G A I,k K R L,k A E K,k D I M,k F E A,k A A L,k D Q F,k D I O,k D G D,k G T O,k A Q T,k A I G,k D F T,k D G B,k E K Q,k B O E,k L M I,k B O F,k B K T,k D I D,k F F T,k L Q B,k G F E,k D I E,k F F S,k B M G,k L Q D,k B T D,k E K S,k F F E,k D G O,k I A B,k D G M,k D G S,k E R D,k K Q O,k L L O,k L M Q,k K Q T,k E O A,k B G F,k I Q S,k D E I,k A F T,k G B E,k I T K,k I T M,k I T Q,k I T R,k E S B,k E M B,k B O M,k B O L,k G G F,k K F O,k L Q E,k B B R,k B B S,k G E Q,k E T E,k F A L,k K J G,k G E J,k A T A,k B D F,k E K K,k D M K,k D T A,k G T G,k L L T,k E O K]), ([P F G I,P G L T,N M Q R,P O Q T,P M O Q,N K M O,N G L Q,P R S T,N G L M,N K Q R,P M R T],[k A A A,k A A B,k A A J,k A A M,k A A O,k D G O,k F B O,k B Q A,k A A L,k D Q F,k D G M,k K S T,k G E Q,k G F D,k G F S,k E I J,k B G B,k B D L,k E R D,k K J S,k K O Q,k F E J,k L M O]),
  ([P J K M,P G L T,N M Q R,P O Q T,P M O Q,N K M O,N G L Q,P R S T,N G L M,N K Q R,P M R T],[k A A A,k D G O,k G T F,k D G M,k L M O]), ([P I J M,P F J M,P O Q T,P R S T,P O R T,P B D I,P M S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L Q F,k B Q A,k D I M,k F E A,k A A L,k D Q F,k D I O,k D G D,k G T O,k G F S,k D F T,k D G B,k E I K,k L M I,k B G B,k D I D,k F F T,k L Q A,k L Q B,k B D L,k D I E,k F F S,k D F R,k F F E,k F F I,k B T D,k B M I,k D G O,k I A B,k G G B,k D G M,k D G S,k E R D,k E S B,k L K O,k B L Q,k B M E,k K D O,k G S J,k E F M,k L Q G,k L Q I,k E Q J,k A O S,k F E J,k G L K,k G R L,k K D R,k L D L,k A M F,k E J F,k L M E,k I O Q,k D J S,k F T E]),
  ([P F J M,P B D I,P R S T,P O R T,P O Q T,P M S T],[k A A A,k A A B,k A A D,k A A J,k A A M,k A A O,k L Q J,k G A I,k A A L,k D Q F,k B E S,k E O T,k I S K,k I O K]), ([P F G I,P G J K,P B D I,P D E J,P O Q T,P R S T,P J M S,P M S T,P A E F,P K M Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B L A,k D I M,k A A L,k B K T,k D I O,k F Q F,k F Q J,k F Q K,k K J I,k K J O,k K J S,k K O M,k F E O,k L E M,k E R D,k L I B,k K J T,k L G Q,k E M O,k E R I,k E O Q,k I R A,k K M T,k F J O,k D J K,k I B A,k J B D,k F T M]),
  ([N K Q R,P K O Q,P D E J,P O Q T,P G I L,P I L T,P E M O,P A E F,P B D I,N B L Q,P J M R,P I J M,N J K Q],[k A A B,k A A J,k A A M,k K T G,k E M O,k A A L,k I M E,k I R A,k F J O,k D J K,k I B A,k J B T,k F T E,k G R M,k I O R]), ([N J K M,N F J M,P B D I,P R S T,P O Q T,P M S T,N M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k F E J,k B Q A,k F F R,k D I M,k A A L,k A S I,k D M L,k D Q F,k E I D,k E I M,k E I Q,k E I R,k B O T,k B T D,k D I O,k F D S,k A Q T,k A S G,k A I G,k E K J,k D Q M,k A I F,k L Q L,k E O T,k E Q J,k G T R,k K T M,k L A E,k L D F,k E O Q,k G E L,k G S R,k B K G,k B M M,k B K E,k F Q R,k K B L,k K D M,k F E O,k L Q M,k I A I,k L I B,k B S D,k G A K,k G K I,k K I T,k J B T,k D R F,k D J K,k F I A]),
  ([P M S T,P O Q T,P R S T,P O R T,P O S T],[k A A A,k A A G,k A A I,k A A K,k A A O,k D I M,k F E A,k D I O,k D G D,k D F T,k L M I,k L O Q,k D I D,k L Q K,k D I E,k E I M,k L Q O,k B Q E,k K S E,k G T R,k F G D]), ([P K Q R,N F J M,P E M O,P F J K,P B D I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q A,k I A I,k L I B,k D I M,k A A L,k D Q F,k B O T,k G K I,k K I T,k L F L,k A I G,k G A K,k D R F,k B S G,k A I F,k J B T,k F I A,k D J K]),
  ([N I K O,N F G I,P O Q T,N K Q R,P K O Q,P E M O,P A E F,P B D I,N B L Q,P J M R,P I J M,P F J K,N G L Q,P I J O,P D E J],[k A A B,k A A D,k E Q F,k D E R,k K T F,k K T G,k K A R,k E G D,k D E Q,k D E L,k I M E,k K Q A,k J B S,k F Q R,k E O D,k K D M,k L D G,k L Q M]), ([N F G I,P K O Q,N G L Q,P D E J,P O Q T,N K Q R,P F J K,P E M O,P A E F,P B D I,N B L Q,P J M R,P I J M,P A B D,P I J O],[k A A B,k A A D,k A A O,k L Q S,k K A R,k E G D,k A I O,k L D O,k F J O,k L Q M,k I Q S,k K D M]),
  ([P F G I,P A B D,P B D I,P F J K,N F J M,P G O Q,P O Q T],[k A A B,k A A J,k A A M,k A A O,k A A L,k D M L,k D Q F,k F Q F,k A I G,k K O B,k A I F,k F J O,k F G L,k I R B,k D R F]), ([P A B D,N F J M,N D L O,P F J K,N G L Q,P O Q T,N K Q R,P E M O,P B D I,N B L Q,P I J M,P I J O],[k A A G,k A A J,k A A K,k A A M,k A A O,k D I M,k A A L,k A S I,k D M L,k D Q F,k E I Q,k E I R,k D I O,k E F T,k A S G,k A I G,k J D O,k L A T,k B M M,k D Q M,k A I F,k E S D,k F J R,k L R A,k L Q T,k F E O,k J D M,k K B L,k D R F,k F G M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J K O,N F G I,P O Q T,P I O Q,P F J K,N G L O],[k A A D,k A A J,k A A O,k K B G,k K B L,k E G D,k D Q F,k K Q G,k G F S]), ([N F G I,N G L Q,P F J K,P D E J,P O Q T,N K Q R,P E M O,P A E F,P B D I,N B L Q,P J M R,P I J M,P G K O,P I K O],[k A A B,k A A D,k A A G,k A A I,k A A K,k K A R,k E G D,k D I M,k D I O,k F D S,k L A E,k B M M,k L R D,k F E O,k K R A,k L D O,k F Q R,k L Q M,k K D M]),
  ([N F J M,P I J M,P F J K,P O Q T,P E M O,P B D I,P G J K,P I J O,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L Q R,k B L A,k D I M,k A A L,k A S I,k D M L,k E I Q,k B K T,k D I O,k F D S,k A S G,k K T G,k K T M,k F Q K,k D Q M,k G E L,k G O M,k G S R,k E R I,k I M E,k A Q I,k L R B,k D J K,k I B A,k J B T,k I M A,k J B D,k L R E,k F Q F,k K J I,k K J T,k F E O]), ([P I J M,P B D I,P O Q T,N M R S,P J M O,P R S T,P L O T,P F J K,P E M O,P G J K],[k B R D,k L R F,k L Q A,k L Q B,k L Q D]),
  ([P B D I,P E M O,P F J K,P O Q T,P R S T,P G J K,N M R S,P J M O,P L O T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R G,k B L A,k G A I,k D I M,k A A L,k D Q F,k B I K,k E O T,k B K T,k A O J,k D M D,k D I O,k B I J,k G E Q,k G E S,k G F D,k G F E,k I T J,k K J I,k F A T,k K O M,k B D I,k F E O,k F O O,k L I B,k D M L,k D E R,k K J T,k J D K,k E R I,k D E Q,k E S D,k L R A,k D J K,k I B A,k J B D,k F T M]), ([N I J M,P O Q T,N B D I,P G J K],[k A A A,k A A D,k B Q B,k E O T,k L O G]),
  ([P F G I,N F G M,P J M O,N B D I],[k A A I,k A A J,k A A M,k A A O,k A A L,k D Q F,k I I F,k G E Q,k D T D,k K J J,k B D I]), ([N A B D,P F J M,P J M O,P O Q T,P I J M,N B D I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D K D,k A A Q,k D I M,k A A L,k I Q R,k J E L,k D K L,k F D S,k G B F,k G M A,k I J F,k K B M]),
  ([P F G L,P F J M,N B D I,P I J M,P J M O,P O S T,P R S T,N F G I,P O Q T,N M R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k B B Q,k K B I,k B Q A,k B B B,k E B S,k E G D,k D I M,k D Q F,k B I G,k B O T,k B B A,k A R I,k D I O,k F D S,k A I E,k G F S,k B K T,k A R G,k K Q G,k L Q D,k G F E,k E T G,k D S D,k E Q E,k K B J,k G G R,k L O J,k D T J,k D K L,k D S T,k I D F,k J D Q,k F O S]), ([P F J M,P J M O,P O Q T,N M R S,P I J M,P K M R,P R S T,N B D I,P O S T,N F G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R L,k L R M,k B Q A,k E B S,k D J D,k K B T,k D I M,k F E A,k D Q F,k K B A,k K B M,k B O T,k D I R,k D I O,k F D S,k A R L,k F S D,k G M B,k B M M,k D Q J,k I Q J,k G S R,k I Q L,k K T M,k K T Q,k E O B,k D S D,k E G M,k J T E,k A J G,k I Q O,k G M R,k D R D,k E O K,k F I A,k I D L,k K J D,k J A L]),
  ([P D F J,P G I K,P K Q T,P A B D,P J M R,P I J M,P R S T,P F J K],[k A A B,k A A D,k A A G,k G K I,k I Q Q,k L I B,k K T G,k G K T,k K Q A,k D R M,k F I R]), ([P G I K,P F J K,P R S T,P I J M,N B D I,N F J M,P K O Q,P O Q T],[k A A D,k A A G,k A A M,k A A O,k D E R,k G R B,k G R M,k A A L,k D M L,k E I M,k E I O,k E I Q,k D E Q,k F Q E,k D A S,k K T M,k E B S,k B R R,k G O M,k J K R,k D K D,k L R Q,k D R F,k A E Q,k F G M,k E A K,k L O L]),
  ([P O Q T,P O R T,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L Q Q,k D I M,k F E A,k A A L,k D Q F,k D I B,k D I K,k D I O,k F D S,k D G D,k A Q T,k D G O,k F F Q,k D I L,k E O Q,k F B S,k F F E,k F G D,k B S T,k G F T,k K S E,k E I D,k E K J,k F E L,k L R I,k L R J,k L R K,k E Q J,k L R O,k A S I,k D M L,k E I Q,k K T M,k L A E,k G O M,k G S R,k A Q I,k B M M,k L R D,k F E O,k L R R,k E Q E,k E Q F,k E Q G,k J E M,k L D O,k I A I,k B K G,k L O D,k B K E,k F Q R]), ([N F J M,N F G I,P I J M,P R S T,P O R T,N B D I,P F G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k B E R,k B B K,k B B B,k E B S,k E G D,k E Q A,k F E A,k A S I,k D M L,k D T D,k E I M,k E I Q,k E I R,k B E T,k A R A,k A S G,k F Q R,k I D I,k F K R,k G T S,k K T M,k L B B,k F O T,k D K R,k F G F,k F Q A,k K Q I,k J E L,k K S E,k D K D,k E I D,k E K J,k F G M,k K B G,k K Q L,k D R D,k D R F,k F E S,k L I B,k J K A,k K T G,k E M O,k J J R,k I I R,k G M S,k E G O,k E Q F,k F R E,k J K F,k L D I,k J A R,k E I T]),
  ([P J M R,P F J M,P I J M,P R S T,N G Q R],[k A A G,k A A J,k A A M,k A A O,k K F R,k K T M,k A A L,k D Q F,k G O M,k J I S]), ([P J M O,N D L O,P D F I,P G I K,N G L O,N G L T,P O R T,P F J M,N F G I,P I J M],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A O,k G R F,k K B I,k B I F,k E G D,k D Q F,k F G F,k K Q I,k B L A,k K J M,k E T I,k B K T,k J D Q,k G F E,k E G M,k K B J,k J E F,k K R B,k F D L])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N I K M,N D L Q,P O R T,P R S T,P A B D,P L M T,P F G L,N I Q R,N I M O,N K M O,N K M R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B R O,k E S J,k F A I,k B Q A,k A A L,k D Q F,k F D L,k B I E,k B O T,k A Q T,k A R B,k A I G,k F L T,k G F S,k B L A,k G G G,k A S O,k B B A,k A I F,k K R B,k B K T,k E G S,k E I A,k D L F,k D S T,k F G M,k G F E,k I J F,k D R D,k E R D,k F K F,k J J S,k J G L,k I A S,k F D E,k J K K,k K Q R,k J B A,k L B M,k E M I]), ([P F I K,P L M T,P A B D,P F G L,P I K M],[k A A D,k A A E,k A A J,k A A M,k A A O,k B R I,k A A L,k D Q F,k A R B,k A I G,k G G G,k B B A,k A I F,k D S T,k F G M,k I J F,k D R D,k F K F,k I T T]),
  ([P L Q R,P A B D,P G I K,P O R T,P R S T,P F G L,P F J M,N F G I,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k B B Q,k B Q A,k B B B,k D O E,k E B S,k E G D,k F S K,k G E L,k G O M,k G Q M,k L I D,k L I E,k D I M,k D Q F,k B I G,k B O T,k A R A,k B B A,k F G M,k F R K,k F R L,k F D S,k F L T,k G F S,k B K T,k A S O,k D R D,k A Q I,k K O T,k G F E,k D L F,k L S B,k L I B,k F F I,k E R I,k D G T,k K R I,k L G R,k B J I,k D G S,k E R D,k G S F,k B I T,k K Q S,k G S D,k L S D,k K K G,k L S E,k E S O,k I M Q,k J K F,k K K B,k D L D,k D R M,k A E A,k I A S,k I G B,k I E F,k J B L,k E M I,k K Q I,k B J D,k B J F,k E B I,k E G O,k L G G,k I T B,k K Q F,k E T E]), ([N F I K,P G I M,P F G L,P R S T,N K M Q,P G I K,N I K R],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k E G Q,k E S R,k E S I,k A A L,k D Q F,k L G J,k A R I,k A I G,k G F L,k G F S,k A R G,k G G R,k K O T,k K Q F,k D T J,k L I B,k E S O,k K K B,k I A S,k E T E,k I T L,k F O R,k G B E,k I D F,k I J F,k D K L]),
  ([P I K M,P A B D,P O R T,P G I K,P F G L,P R S T,N I K R],[k A A E,k A A I,k A A J,k A A K,k A A M,k A A O,k B J B,k F E A,k A A L,k D Q F,k D G D,k G F L,k G F O,k K K G,k L S G,k L S E,k D F K,k L F R,k K J K,k F D L]), ([N E F I,P A B D,P R S T,P O R T,P F G L,P G I K,P F J M,N F G I,P I J M],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k L S F,k B B B,k E B S,k E G D,k D Q E,k F E A,k K S Q,k B T L,k B B A,k F G M,k G F L,k G F M,k G F O,k G F S,k F B G,k B T K,k D M J,k D S T,k D R D,k K K Q,k G F E,k I D B,k I D I,k I J F,k L S I,k F L M,k F O T,k I L I,k L S B,k E S E,k F F I,k K O I,k K O J,k K T S,k L F E,k F K K,k E R D,k L S D,k K L A]),
  ([P A B D,P G I K,P O S T,P O R T,P R S T,P F G L,P F J M,N F G I,P I J M],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k L S F,k L S J,k B Q A,k E G D,k K S Q,k D Q F,k B O T,k G F O,k G G G,k K K Q,k E S R,k L S I,k D E S,k E S J,k G R Q,k L F E,k K B R,k F F I]), ([P G I K,N F G I,P R S T,P O R T,P F G L,N B D I,P O S T,P I J M],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A O,k L R T,k B I F,k B Q A,k B B B,k D O E,k E B S,k E G D,k F E A,k D Q F,k L S K,k B O T,k B B A,k A I E,k G F S,k A A Q,k D K D,k D K F,k I B Q,k G G R,k K O T,k D K L,k A K L,k A L I,k G B G,k F M M,k F T I,k J E I,k J E J,k A B A,k I B A,k F F I,k F E S,k D L D,k D M J,k G O F,k L G R,k D F B,k G D M,k E K G,k D F A,k E S J,k G E E,k G E D,k L S G]),
  ([N A B D,P I K O,P O R T,P F G L,P A F G,N B D I],[k A A A,k A A I,k A A K,k I B Q,k D K D,k D K E,k F E A,k G M S,k G B G,k F E S,k J E K]), ([N K M O,P J K O,P F G L,P R S T,P O R T,N F G I,P I K R,P E F I,P F K O],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A O,k B B K,k A Q S,k B I A,k B Q I,k D I M,k F G F,k D Q F,k F D S,k F L T,k G F O,k G F S,k G G K,k G G L,k K R I,k K S B,k L D I,k L E A,k D F F,k G O J,k E O F,k E Q M,k I A S,k I T K,k I T L,k I T M,k K B O,k L M R,k B F T,k E T E,k A S D,k G O M,k E T I,k D L G,k J K G,k K Q I,k J A Q]),
  ([P E F I,P D F I,P R S T,P I K M,P O R T,P F J M,N F G I,P O S T,P F G L,P I K R,P I K O],[k A A A,k A A I,k A A J,k A A K,k A A O,k A Q S,k L R S,k B B K,k D Q F,k D I Q,k G F S,k G G L,k L D Q,k E T S,k F E S,k L S O,k D A R,k I A E,k K S E,k K B I,k D G Q,k K Q I,k F E L,k E T I,k L A F,k G G O]), ([P K M O,P D F I,N D L Q,P I K M,N E F I,N J M R,N O Q T,P R S T],[k A A A,k A A G,k A A I,k A A M,k L I T,k K S E,k K T D,k F F E,k L I O,k E O B,k F E L,k J S G,k L A F,k J J T]),
  ([P F I O,N F G M,N G M O,N G Q R,P D F I,N D L Q,N F I K],[k A A A,k A A G,k A A K,k A A O,k J J T,k B F I,k D I M,k D I O,k L A S,k L A G,k E I I,k F E S,k K B O]), ([N F G I,N B D I,P O R T,P F G L,P O S T,P R S T,P I J M],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k L R S,k L R T,k L S L,k D O E,k E B S,k E G D,k F E A,k D Q F,k B B I,k E Q E,k E Q F,k E Q I,k K A Q,k G F L,k G F O,k G F S,k B B F,k L S M,k K R L,k F G M,k L S A,k D R D,k L S Q,k D M J,k D S T,k I D B,k I J F,k F L M,k I L I,k E S E,k K O I,k K O J,k F K F,k F K K,k I T K,k L S R,k F G F,k K R I,k L S S,k A R T,k E J T,k K I B,k B K E,k L D Q,k L D S,k L E A,k L E E,k F E S,k E G S,k E I A,k J S F,k J J S,k J G L,k E M R,k I A S,k K T T]),
  ([N B D I,P F G L,P O R T,P I J M,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L S T,k B Q A,k D S G,k F E A,k A A L,k D Q F,k D I Q,k F D T,k G T O,k A Q R,k A Q T,k I I F,k A I G,k G E Q,k G F D,k A Q Q,k E K Q,k A G J,k D K L,k D T A,k D T D,k E B E,k F A Q,k K O S,k B K T,k A G L,k G O M,k L I D,k L S A,k G F E,k A Q I,k J I S,k E B G,k B D F,k J D O,k K J J,k K J I,k K O M,k E S E,k F F I,k F E O,k F E S,k L I B,k K O D,k L G R,k K J T,k K G A,k E R I,k E R D,k D T G,k J J B,k K J S,k D T L,k A G K,k I B F,k F K T,k F O K,k E M D,k J S E,k I A S,k E T O]), ([N G I L,P G J K,P G K M,N I L M,P R S T],[k A A G,k A A M,k F A M,k K J G,k K J S,k I A S,k F E J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N J K O,P I K M,P R S T,P F G L,P M O R,P O R T,P E F I,P G K M,N I L M],[k A A J,k A A K,k A A M,k A A O,k B R F,k F E S,k A A L,k D Q F,k D F B,k A Q T,k G F O,k G F S,k G G G,k D F A,k E K K,k L T B,k B B L,k G E Q,k G G L,k L D Q,k L E A,k E Q F,k E Q M,k K K G,k K Q B,k L S G]), ([N K M O,P E F I,P O R T,P R S T,P O S T,P F G L,P I J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L T A,k B Q A,k F E A,k F G F,k A A L,k D Q F,k F D T,k A E K,k B O T,k G T O,k G T S,k A Q T,k G F L,k G F S,k I Q S,k A I J,k G G G,k E I M,k E K Q,k K R I,k A F T,k E S J,k B K T,k G B G,k G F E,k J D O,k J D Q,k E R D,k E S E,k E T I,k K O I,k G A Q,k L T D,k B Q I,k G T I,k K S B,k B Q G,k B S J,k E O M,k A Q B,k D F F,k L S Q,k I T K,k I A S,k G E Q,k K B O,k E S B,k F A Q,k K O D,k D M K,k G E L,k F J O,k D J J,k I B A,k J B O,k I M B]),
  ([P J K O,P G J K,P F J K,N G I O],[k A A I,k A A J,k A A M,k A A O,k K B G,k K J I,k A A L,k D Q F,k G E Q]), ([N A B D,P G K Q,N B L Q,P E M O,N G K O,P A E F],[k A A J,k A A M,k D J K,k A A L,k J B D,k I B A,k I M A]),
  ([P E F I,P F G L,P O R T,P R S T,P I J M,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L T A,k L T E,k B Q A,k F E A,k A A L,k D Q F,k K S E,k B O T,k G T O,k A Q T,k G F S,k I Q S,k E I D,k G G G,k E K J,k E K Q,k A F T,k K Q L,k B K T,k G B G,k L G R,k L I B,k G F E,k J D Q,k E O R,k F A E,k F E F,k F F I,k E S O,k E R I,k E T I,k J D S,k B R A,k K Q I,k L T F,k F E S,k K R B,k K B J,k A S G,k D M L,k D T D,k E I Q,k I D B,k F K R,k K T M,k D K R,k F L O,k F S K,k L T G,k A B E,k F J O,k I G D,k L D I,k L D Q,k E O F,k I L G]), ([P A B D,P K O R,N E F I,P O R T,P B D I,P F G L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k I B D,k B Q A,k A E J,k D Q E,k F E A,k A A L,k B O T,k A G I,k A I G,k F Q R,k I D B,k I Q S,k F J I,k A I F,k K R B,k F L M,k F J O,k F G M,k I L I,k L D Q,k B D R,k E G O,k D R J,k A K Q]),
  ([N I L T,P K O R,P A B L,P O R T,P B D G,N K L T,N G K O,P I J M,P R S T,P D E J,N F G I,P I J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k L D Q,k E Q L,k L D I,k B Q A,k E G D,k E Q D,k L F R,k L I B,k K S D,k K S Q,k A I O,k E Q F,k B I G,k E O F,k B O T,k L D K,k B L L,k B K T,k J B B,k F T A,k E J E,k J B F,k G F E,k D L R,k F T S,k E R I,k I G G,k I I A,k F S K,k F S L,k K T M,k F B O,k B G S,k K B J,k F F I,k L F E,k E R D,k F M O,k I K S,k L G G,k F L L]), ([P I L T,P F I L,N F G I,N G L T],[k K G S,k B K E]),
  ([P K O R,N E F I,P I J M,P R S T,P O R T,P B D I,P F G L],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A M,k A A O,k L T J,k G T I,k E G R,k D Q E,k A A L,k D J I,k A Q O,k A Q R,k A Q T,k A R B,k G F S,k E K A,k E K K,k B B A,k K R B,k L T L,k K Q L,k D M J,k I B A,k I D B,k L T K]), ([N A B D,N G L T,P O R T,P E J O,P G I Q,P B D I,P R S T,N K R S,N D L O,P J K O,P A E F],[k A A A,k A A G,k A A J,k A A K,k A A M,k D K J,k A E K,k D J I,k D I M,k A A L,k J E D,k D I O,k I B A,k E M R,k K T L,k L A D,k G B J,k G E L,k J J I,k I L T,k E M I,k J A Q,k K Q I]),
  ([P F G L,P I J M,P R S T,P O R T,P O S T],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L T A,k L T I,k F E A,k A A L,k D Q F,k A E K,k E G R,k L T M,k A Q O,k A Q R,k A R B,k G F L,k G F O,k G F S,k I Q S,k D E T,k F D L,k F E S,k E K A,k E B S,k B B A,k L T L,k A F T,k D E S,k D M J,k L D I,k L E E,k G B G,k I D B,k E O F,k E I A,k E K I,k J D O,k J E B,k F L M,k L T O,k E S E,k E M B,k F G M,k K O I,k K O J,k A E R,k A E S,k F K F,k F K K,k I L K,k I L L,k I T K,k E G M,k A L B,k I F Q,k F S K,k K T M,k L M R,k L S R,k K L D,k F G F]), ([N F J K,P G I M,P R S T,P E J O,N I L T,N G L T,P O R T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k D J A,k B I K,k A S E,k E I G,k E I I,k L T Q,k A S D,k K T L,k L B A,k D Q L,k G O M,k L I D,k K Q I,k B M J,k J A Q,k E R L,k J K G,k I A S,k K T T]),
  ([N K M O,N G L T,N F G L,P R S T,P O R T,N I L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B E F,k K I K,k B Q A,k F E A,k F G F,k K S Q,k D Q F,k E J T,k G T O,k K J E,k K R F,k L E A,k A S J,k E I K,k B E B,k B G B,k E S E,k B D L,k K O D,k E R D,k B B O,k E Q M,k L T R,k K B L,k F E S,k K R B,k L F R,k L G A,k J A T,k B M J,k B O E,k E R L,k K B E,k E R R,k I A S,k G O M,k F E J,k J K K]), ([N G L T,N I L T,P I J M,P R S T,P O R T,N F G L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k B E F,k K I K,k L T S,k L D E,k F E A,k E J T,k K S E,k L G R,k L I B,k K J E,k K R F,k E I D,k F F I,k B E B,k K B L,k K B M,k E S E,k F E S,k D M L,k E I Q,k E I R,k K O D,k L D Q,k K T G,k K T M,k L B B,k B B O,k F S K,k K Q I,k E Q F,k I E S,k I G Q]),
  ([P L Q R,P E J K,P G L T,P A B D,P G I K,N K Q R,P I J M,N F G L,P J M O,P F M O,P R S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k G O M,k G S R,k D I M,k D Q F,k F D S,k A Q I,k B M M,k J D S,k K B M,k A S G,k E I Q,k D Q M,k K T G,k I Q M,k J K F,k F I R,k D R M]), ([N J K O,P J M O,P O R T,N F G L,N M R S,P I J M,P A B D,P F M O,P R S T,N I L T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B R D,k D J A,k L T T,k B Q A,k K B A,k L D E,k F E A,k F E S,k A A L,k D Q F,k L D I,k L D J,k B K F,k B O T,k A R L,k L I B,k L D Q,k E O F,k D D A,k G F D,k D Q J,k B A I,k E J E,k E Q F,k M A A,k K T M,k B G S,k E O B,k K B M,k J T E,k G M B,k I Q L])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P K M O,N I L T,P A B D,P I J M,P R S T,P O S T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L T Q,k B Q A,k L D E,k K S E,k F E A,k A A L,k D Q F,k K B A,k L T T,k B O T,k L G R,k L G S,k E I D,k D G D,k A I G,k A R L,k B K F,k F A E,k F F I,k D G Q,k B M R,k A I F,k D Q J,k B K I,k F E L,k M A B,k B O S,k G R D,k K B L,k K B S,k D E S,k B M K,k G M B,k K R S,k G S R,k A L T,k I Q J,k I Q L,k K T L,k K T Q,k D R M,k E M B,k E M R,k E G M,k F J E,k I Q O,k K G F,k D R D,k J G S,k F I A,k J S M,k K J E]), ([P J K O,P E I L,P A B D,P O R T,N J K R,N F G L,N K M O,P O S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k D A T,k G T J,k K B A,k F E A,k F G F,k E I G,k D E S,k A R L,k K B E,k K B L,k E B O,k D Q J,k G S L,k G M B,k K R Q,k K S B,k I J A,k I T E,k F I T]),
  ([N D G L,P K O R,P A B D,P O R T,P R S T,N F G Q,N F G M,N I K O,N I M O,N K M O,N K Q R,P F I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k B Q A,k A A L,k D Q F,k B O T,k A Q T,k A R B,k I Q J,k A S O,k B B A,k E G O,k E G S,k D Q J,k I Q O,k I Q L,k D R D,k E L R,k E M A,k K E O,k K E A,k L G G,k G S S,k L K J]), ([N E I K,P G L Q,P G I M,P D G L,P F J K,P L Q T,P R S T,P G I K,P D G I,N I K R,N K M O,N K Q R],[k A A G,k A S Q,k E M B,k E L R,k E M A,k E L E,k G K Q,k J L M,k L G J,k G O O,k L K M]),
  ([N L Q R,N K M O,P R S T,P A B D,P G L T,P O R T,N I L T,N F G L,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k E R R,k B Q A,k K B A,k L D E,k F G F,k E M E,k E T B,k K S Q,k K T L,k A A L,k D Q F,k B O T,k A R L,k B L O,k L I B,k K T S,k B B J,k E I G,k M A E,k D Q J,k G F K,k E Q M,k F E S,k E R D,k D F B,k K T R,k L F R,k L G A,k D F A,k E Q F,k B M I,k B O D,k G G B,k G G F,k M A F,k A O E,k F I M,k F O E,k A O D,k D R M,k F K K,k G L A,k M A G,k I J K,k D K O,k I B B,k D S T,k G G G,k E S J,k E S O,k G I K,k J L K,k L G G,k G O O,k L K M]), ([P E I K,P D F I,P R S T,P A B D,P L M T,N A D G,P G K M,N D L Q,N K Q R,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B Q A,k G J L,k A A L,k D Q F,k B O T,k A R L,k A I I,k A J J,k J J F,k A J I,k B S O,k E S O,k A L K,k B S L,k G G G,k J K K,k D S T,k E I A,k I B B,k D K O,k I J K,k F K F,k I T R,k J G L,k F D E,k I A S]),
  ([N B D G,N G L O,N F G L,P R S T,P L M T,P F J Q,P G O Q,N I L T,P O R T,N D L Q,P A B D,P G K M,P G I M,P G I Q,N A L Q,P B F G],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A O,k E D E,k E G G,k E R O,k B T F,k D J A,k A E M,k K B A,k L D E,k B I K,k D R M,k G S T,k D Q F,k D R D,k L I B,k L T T,k M A D,k A M B,k A M E,k I G F,k J K G,k A I E,k B M I,k F G D,k G M I,k M A J,k J J A,k G G B,k J K O,k E M A,k J J R,k J K F,k L S S,k E K D,k E K E,k E T G,k L D Q,k L D S,k J K I,k F E S,k J S Q,k K S B,k E M R,k D F F,k K T T,k I A S]), ([N I L T,P A B D,P O R T,P R S T,P O S T,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L T Q,k M A D,k B Q A,k L D E,k L E E,k F E A,k A A L,k D Q F,k F D T,k K B A,k L T T,k F G F,k B O T,k L I B,k D G D,k A R L,k B K F,k B L O,k M A I,k L E A,k B M R,k D Q J,k B I Q,k G F D,k G F K,k F S K,k G O M,k G Q I,k G S R,k L I D,k B O S,k B Q T,k E A G,k E Q A,k E Q M,k E Q R,k E R D,k D R A,k B M M,k L F D,k L D I,k E J D,k E O F,k M A K,k F I R,k A J E,k I Q L,k J B E,k J B F,k E M A,k E J T,k D Q L,k K D J,k K I M,k J S T,k I Q J,k F E S,k E G O,k L D Q]),
  ([N M Q R,P D J K,N D G L,N G L Q,N K M Q],[k A A E,k F E J,k F F R,k I S J,k B M F]), ([P I K O,P K O Q,N K Q R,P R S T,N D G L,N F G L,N E G L,P A B D,P F J K,P K O R,P O R T],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k D E L,k G R O,k B G D,k L F R,k K S M,k D Q I,k K T R,k A A L,k D Q F,k B G B,k F S K,k G S R,k A I F,k I Q K,k D M B,k K D M,k K D S,k E J J,k E F K,k E M O,k J F K,k I Q M,k D L O,k D R J,k D Q M,k A A R,k F G L,k F I A,k J S L,k I G A,k E Q E,k F F E,k K T D,k E A S,k K D R,k M A M,k I A S,k D F F,k K S K,k K I Q,k L J O,k E D L]),
  ([P M Q R,P K O Q,N K Q R,P R S T,P A B D,P O R T,N F G Q,P K O R,N D G L,N F G M,N I K O,P F J K,P I K Q,P G K M],[k A A B,k A A E,k A A G,k A A I,k A A M,k D E B,k D E L,k B S E,k L F R,k G S S,k I A K,k I A S,k D D R,k F D R,k K E A,k K E B,k K E E,k B T Q,k D F F,k E D K,k D O T,k E M O,k M A F,k I B S,k E S S,k E T B,k L J O,k G S R]), ([N F I L,P G I K,P F K Q,N D G L,P A B D,P I K Q,P R S T,P K O Q],[k A A G,k A A I,k A A M,k E D L,k E T B,k K E L,k F S K,k G S R,k I G Q,k J F K,k I B I,k D R J]),
  ([N J K O,P I O R,P O R T,P R S T,N D G L,N K Q R,P G K M,P A B D,P L Q T,N F G L,P I K Q,N D L Q,P I J M,N E G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k D J A,k A O B,k D A I,k J R Q,k K B A,k B L K,k D Q I,k D I M,k F E S,k B R K,k A A L,k D Q F,k E I E,k M A L,k E I K,k D Q J,k B D M,k F E Q,k L F R,k A I F,k J G Q,k B G B,k G I M,k B D F,k M A O,k I Q K,k A T R,k E J J,k A S M,k E J T,k K I K,k B M I,k G G B,k M A Q,k F F R,k B T D,k L T B,k A L T,k D L R,k E E F,k A A T,k B I T,k M A R,k F L D,k G G L,k A G O,k E G O,k I Q O,k K D J,k L O L,k D R D,k G S R,k F I A,k E F J,k K I S,k F J O,k A F L,k D S O,k J A F,k F F I,k G S D,k G S I,k M A F]), ([N L Q R,P J K O,N K R S,P A B D,P I L T,N D L Q,P I O R],[k A A A,k A A M,k J O S,k E F J,k K T L,k F J O,k E B O,k I L E]),
  ([P F I L,N J M Q,P D E J,P R S T,P M O Q,N F G Q,P B D F,P A B D,P J K Q,P J K O,P I L T,P L M T],[k A A A,k A A G,k A A J,k A A M,k B F S,k A E F,k A A L,k B F R,k A I G,k F I F,k A I F,k F I A,k K I Q,k K S B,k K S I,k K F A,k I A S,k I R J,k E O A]), ([N D L Q,P G K M,P A B D,P I J M,N D G L,P O S T,P O R T,N K Q R,P R S T,P I K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A O B,k L R S,k L T Q,k M A L,k B Q J,k A A L,k D Q F,k D I Q,k F D T,k K B A,k B T I,k B T O,k I A A,k A I G,k J G Q,k A Q I,k A R L,k D A E,k E J D,k A I F,k A M R,k D Q J,k E F B,k J I B,k A T T,k E M I,k D Q T,k A J E,k M A S,k G T I,k G T J,k E O M,k D E S,k M A T,k F S K,k G S R,k L I D,k B M K,k J F J,k J B G,k J B J,k J S T,k K B L,k D Q R,k E F K,k D Q L,k D L K,k D R E,k J T B,k A A R,k F G L,k F G D,k I F T,k E Q K,k K T B,k E A O,k K D O,k M B A,k E A L,k E D L,k A E Q,k I B I,k L J T,k F J O,k F R R,k D F F,k I S R,k I A S,k E O A])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P F I O,P I O R,P A B D,P O R T],[k A A D,k A A M,k A A O,k G K D,k G O S,k K I S,k A A L,k A Q R,k A R B,k E B S,k B B A,k F I A,k D R D]), ([N K O R,N J K R,N F I O,N E F I],[k A A K,k D E T,k F E S,k D E S,k J S F,k E M R]),
  ([P G K M,N D G L,P O R T,P R S T,P A B D,N K Q R,P I K Q,P I J M,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L T Q,k M A L,k M B B,k I Q R,k B R K,k A A L,k D Q F,k K B A,k B T I,k B T M,k B T O,k A O Q,k G O M,k A R L,k D A E,k F K K,k J R E,k A O R,k F J S,k E B L,k E T B,k K T L,k K T M,k D Q J,k A F J,k B O D,k A L Q,k A F M,k G G L,k A G Q,k G G F,k D R M,k D S O,k D M J,k F J E,k J I B,k E M I,k M B D,k M B E,k K T R,k L F R,k E B D,k E G O,k B M I,k B I T,k I Q O,k F Q T,k J A F,k F F I,k G S D,k G S I,k M A F]), ([P F I L,N I K O,N E I K,N F I O,P K M O,P A B G,P L Q T,P R S T,N F G L,P I K Q,P F J K,P I J M,P A B D,N D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A O,k E L S,k B R R,k B B J,k G Q S,k K B A,k E L Q,k D Q F,k D D R,k E B S,k I Q J,k E G M,k I Q O,k K D J,k L O L,k D R D,k F L E,k G S R,k F I A,k I J T,k L F E,k K I O,k F F I,k L I A,k I L F,k E B Q]),
  ([P K O R,N D G L,P A B D,P R S T,N E I K,P K M O,P A B G,P L Q T,N F G L,P F J K,P I J M,P O R T,N K Q R,N E G L,P D E K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D J A,k D E K,k E M A,k G J G,k B G D,k D Q I,k A A L,k D Q F,k M A O,k M B F,k A T Q,k B G B,k A I F,k B R R,k E M I,k I Q K,k J S D,k M B D,k E J J,k B D O,k M B G,k E T B,k M A R,k G S R,k E Q E,k J F K,k F G L,k D R I]), ([N D G L,N K Q R,P O R T,P R S T,N E I K,P I J M,P A B D,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E M A,k L R S,k L T Q,k M A L,k B Q A,k D Q K,k F E A,k A A L,k D Q F,k M B F,k D I Q,k B T I,k B T O,k G T O,k A I G,k B L J,k D A E,k E I K,k A M Q,k B E A,k D M A,k D R S,k E E S,k I S E,k B G B,k A M K,k B D O,k A A T,k I A S,k A T I,k A T K,k B D L,k I Q K,k E F O,k D Q R,k D Q S,k E R D,k D M O,k K S R,k A J E,k G J J,k E I D,k A T L,k M B I,k E L O,k E O M,k F E S,k J B G,k K B S,k B M K,k K R S,k F R E,k G S R,k F J E,k K T L,k J I B,k M B E,k E M I,k M B D]),
  ([P F I O,N G L O,N F G L,N E I K,P R S T,P A B D,P O R T,P I O Q],[k A A A,k A A G,k A A K,k A A M,k A A O,k M B D,k K D L,k E M I,k L B A,k G S R,k A T S,k E I I,k K T R,k K B L,k F E S]), ([N L Q R,P D G L,N E I K,P R S T,N K Q R,P O R T,N F G L,N F I O,P I L T,P I J M],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A K F,k E R R,k K B A,k F E A,k B T O,k E T B,k F A Q,k K S Q,k K T L,k K T M,k A A L,k D Q F,k A K I,k G M B,k F O E,k E I G,k E I Q,k A I G,k G G L,k A B L,k D L R,k K B M,k G G S,k M B E,k D L J,k F F I,k D F B,k K T R,k K T S,k L F E,k D F A,k E G O,k E K D,k E K G,k G K A,k M A G]),
  ([P G I K,P D G L,P A B D,P I L T,N D L Q,P I K Q],[k A A D,k A A M,k B J K,k J K F,k B T M,k D R M,k B K Q,k F I R,k B K E]), ([P I L M,P D F I,P L M T,N G L Q,N K Q R,N D L Q,P K O Q,N J K Q],[k A A I,k A A M,k B S T,k B T D,k L J Q,k A Q E]),
  ([N I K O,P F J K,P A B D,P I L T,N F G L,N G L O,P O R T,P G J K,P R S T,P L M T,N G L Q,N K Q R,N D L Q,P K O Q,N G I K,N F I K],[k A A B,k A A J,k A A K,k A A O,k D O I,k E D E,k E G G,k B T E,k K D M,k B J G,k E Q F,k E D K,k B G D,k D Q F,k E M O,k B J E,k B B O,k F R J,k M B O,k B G B,k A I E,k F L S,k G F D,k B J S,k L T B,k B D L,k K O M,k B E A,k E R D,k E R I,k L G R,k J J B,k F F I,k J S S,k L R K,k D L I,k F J O,k I R A]), ([P F G I,P K M O,P A B D,P I L T,N F G M,N F G L,N G L O,P F J K,P O R T,P G J K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B B O,k E D E,k E G G,k K B L,k B G D,k D I M,k D Q F,k F G L,k B G B,k F E Q,k G F D,k B D L,k K J T,k K O M,k L G R,k F F I,k K B J,k L R K,k D R F,k F J O,k I R B]),
  ([P K M O,N F G M,N F G L,N D L O,N D I K,P E J K,P A B D,P D G L,N G I K,P I L T,P F J K,P O R T,P G J K],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A O,k J R I,k K S D,k E G A,k D Q F,k D D D,k G M B,k B S T,k M B R,k E Q E,k E Q J,k I A D,k A L R,k B K G,k F A E,k F F I,k F J O,k B K E,k J D S,k K B M,k I I R,k F I R,k A S G,k D T D,k D R M,k D K R,k F M L,k I B B]), ([N I L M,P E J K,P A B D,N D L Q,N G I K,N F G L,P I L T,P D G L,P O R T,N G L Q,P R S T,N G L R,P K O Q,P I K O,P K O R],[k A A G,k A A I,k A A J,k A A M,k A A O,k E G I,k J L A,k K S K,k G Q D,k K S M,k D Q F,k A Q T,k A Q F,k B M F,k I A S,k E I E,k A Q I,k I Q B,k E K K,k I T K,k K B E,k M B S,k F E J,k E R D,k K D R,k J K K,k K J S,k E D S,k E J F,k A L R,k A I Q,k I O Q,k F J O,k J J M,k F M L,k I I Q,k E A D,k D K L,k I B M]),
  ([P K O R,P D G L,P L M T,N F G L,N G L Q,N K Q R,N D L Q,P A B D,N G I K,P I L T,P O R T,P R S T,N G L R,N F I K],[k A A A,k A A D,k A A I,k A A K,k A A O,k E D F,k E G I,k D E K,k G T I,k F E A,k A Q T,k E I E,k B M Q,k E K K,k K D M,k M B Q,k E M O,k M B T,k B S T,k M B O,k E R K,k A J R,k F O A,k D L R]), ([P G I L,P M O R,P O R T,N D L Q,P J K R,N J M Q,P R S T,N E J K,P J K Q,P B E F,P L M T,P I L T,P A B D,P D G L],[k A A A,k A A D,k A A G,k A A M,k B K G,k A L R,k A A L,k B K E,k F J O,k A G G,k F I R,k G D T,k D R M,k F M L,k G L D,k I B B,k K S I,k D K Q,k I A S,k E O A,k K T T,k I K D,k J K G,k G O F,k E K G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N K Q R,N E I K,P O R T,P R S T,P I J M,P A B D,P O S T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E M A,k L R S,k L T Q,k M A L,k M B J,k F E A,k A A L,k D Q F,k B Q J,k D I Q,k F D T,k B T I,k A K F,k G M B,k I A A,k D A E,k A K I,k E J D,k M B K,k M B L,k D G F,k G M D,k G O M,k L I D,k D G E,k K D J,k A Q I,k M B M,k G M F,k M D A,k E O M,k E T S,k F E S,k J D R,k K B L,k A S D,k B G J,k D T A,k E I D,k E I G,k K S E,k F G D,k F G F,k K T B,k E I M,k K D O,k M D B,k E Q K,k F G L,k I I F,k L J S,k D R E,k F J O,k I S T]), ([P K Q R,P A B D,N F G L,N O Q T,P R S T,N K L R],[k A A A,k A A B,k A A G,k A A O,k D D L,k G T K,k L I B,k G S R,k E I F,k L E S,k E D F,k G K I,k K I T,k K D Q,k F I A,k D R G]),
  ([N D L Q,P L M T,P A B D,P E I K,P R S T,N K Q R,P O R T,N F G L,P I L T,P I J M],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A O,k A T O,k B Q A,k K B A,k F E A,k A A L,k D Q F,k J R K,k B O T,k A R L,k A I G,k B G B,k B R L,k D Q J,k B D L,k G I J,k I Q F,k I Q L,k J J F,k E R I,k G M B,k E S O,k F A K,k K T G,k J J B,k B F K,k K I E,k E I Q,k B F R,k F I R,k K B M,k F I F,k D R M,k F F I,k D R D,k F M I,k L G R,k M A J,k E L E]), ([P D L Q,P I L T,P E I K,N F G L,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B Q A,k K B A,k G O M,k B T O,k A A L,k D Q F,k B O T,k A R L,k E R R,k E T B,k F K K,k D Q J,k G G L,k I J K,k I Q L,k D S T,k D K O,k F O E,k I B B]),
  ([P A B D,P I J M,P R S T,P O R T,P O S T],[k A A A,k A A B,k A A E,k A A I,k A A J,k A A K,k A A O,k L R S,k L T Q,k M A L,k F D T,k K B A,k B T J,k A R L,k D G B,k D Q J,k G T B,k M D E,k M D D,k M D G,k A Q I,k M D F,k J E B,k L F R,k F D L]), ([N L M T,N D L Q,P D E J,P R S T,P O R T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k L F R,k L F T,k L I D,k F E A,k F E S,k K T L,k J O T,k E M R,k J E D]),
  ([N K O R,P I L T,N A B D,N F G L,P R S T,N D L O,P L R T,P L M T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D J E,k D J I,k D J J,k D E T,k D I M,k E O M,k F E S,k L F M,k A A L,k D E S,k D I O,k J D B,k J E D,k J E K,k E M O,k E M R,k D K D,k K T L,k G A Q,k G E L,k G S R,k K S B,k K S I,k K D M,k A Q B,k I A S,k D M K,k E I D,k I T K,k K T T,k I B A,k K S E,k E S B,k I M F,k B A Q,k F G D,k I M B,k J D E,k J B O,k K K J,k K K A,k I R M,k F T E]), ([N B D G,P G K M,N I L M,P F J K,P I L T,P R S T,N D L Q,N A B D],[k A A D,k A A G,k A A J,k A A M,k A A O,k D J T,k A A Q,k A A L,k J K K,k D K L,k A R B,k I B A,k B B A,k D M J,k G D Q,k E S T,k K B F,k I A S,k F E J]),
  ([N K M O,N I L M,N F G L,N G L Q,N B L Q,N A B D,P I O R,P O R T,P R S T,P I L T,N K Q R,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k E G I,k E R R,k L B J,k D K K,k D J I,k F E A,k A Q T,k I A M,k L I I,k G B G,k E I L,k M D K,k B G B,k G T I,k B D L,k E I E,k E K K,k E R D,k K D M,k L T B,k M D L,k E M O,k B B O,k F T E,k F T I,k I Q M,k E Q A,k I O R,k A L I,k F T S,k G R O,k D K D,k E R L,k K B E,k G A T,k I A S,k A O L,k F E J,k D K I,k K K G,k I M I,k E F F,k J D F,k I M E,k E O F,k K T I]), ([N M O R,P E J K,P K O R,P O R T,P I L T,N I L R,N B L Q,N A B D,N K Q R,P I J M,N D L O,N F G L,N G L O],[k A A B,k A A J,k A A K,k A A M,k A A O,k D E K,k E G G,k D J I,k D J K,k D G R,k E O R,k F F I,k J R K,k D G Q,k J E E,k J E L,k K B M,k B G B,k E O B,k D K D,k D M L,k B D L,k K T G,k I B A,k E R I,k I M E,k L T G,k J B T,k K J T,k G R O,k F T E,k I O R]),
  ([N K Q R,N F I O,N A B D,N G L Q,N D L Q,N F G L,N B L Q,P I O R,P O R T,P R S T,P I L T,P I J M,P L R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D K K,k E R R,k D J A,k D G I,k K B A,k D J I,k D G A,k D I M,k L I D,k G B I,k D F S,k M D K,k B M M,k D E K,k G T I,k E I E,k K D M,k E M O,k G I R,k I R A,k G O D,k M D O,k L G R,k M D M,k G A Q,k M B O,k D K D,k A K M,k A K L]), ([P K Q R,P F J K,N A B D,N O Q T,P R S T],[k A A B,k A A G,k A A J,k A A M,k B G D,k G R I,k L I B,k D J L,k A A L,k B G B,k G K I,k K I T,k D J O,k K A M,k F S T,k J E S]),
  ([N E J K,N J K O,P R S T,N F G L,N K Q R],[k A A D,k A A G,k A A K,k A A M,k A A O,k B A I,k E M O,k E I E,k E O F,k K D M,k K E I,k G S R,k B B J,k K T O,k E Q A]), ([P G L Q,P D G L,N D L Q],[k A O E,k A O D]),
  ([P I L T,N D L Q,N A B D,N F G L,P O R T,P R S T,P I J M,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k B T I,k B T J,k F D T,k D J G,k D J I,k D A E,k D G B,k A Q I,k M D J,k J J I,k M D K,k E M I,k G T I,k E I E,k M D R,k M D S,k I Q M,k M D T,k E R R,k E R S,k K D L,k G E L,k D G E,k M D Q]), ([P B D I,P D I K,P R S T,P E J O,N F G L,N K L T,P O R T,P L M T,N A B D,N G L O,P I J M,N B L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A F Q,k E G G,k I M E,k B Q A,k K B A,k L I B,k D J E,k D J I,k B O T,k E S O,k K T G,k J B F,k G G G,k E I Q,k D M J,k K B M,k I B A,k F F I,k F T S,k L G R,k E R L,k K B D,k J D F,k I A S,k I M I,k F D E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N I K O,N G L O,N D L Q,P G J O,P R S T,P E J O,N F G L,N K L T,P O R T,N A B D,P I J M,N B L Q,N F G I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A O,k E G G,k E Q F,k B Q A,k K B A,k L I B,k A A Q,k D J I,k B I E,k B O T,k D K L,k J B S,k M D J,k M E B,k D K D,k A L I,k A L J,k F T I,k J K F,k I B A,k E S O,k D M J,k G D M]), ([N G L Q,N D L Q,P R S T,P O S T,P O R T,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k L T Q,k M D I,k A A L,k F D T,k E R R,k A A Q,k D J I,k M E A,k A Q T,k A Q I,k B M M,k G E L,k L I D,k D K L,k L D E,k L T T,k B T F,k B K F,k G D A,k E Q A,k L D I,k E L A,k E O F,k M E D,k L D Q,k L D R,k F E S,k D E S,k J E D,k J E K,k K B L,k K S B,k E M R,k D K D,k E I D,k D F F,k K S E,k I A S,k F G F,k K T T,k L E A,k I M F,k J D D]),
  ([N D L Q,P I J M,P O S T,P O R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L T Q,k M D I,k M E E,k K S Q,k D J I,k G S R,k M D T,k B L M,k K T L,k I Q M,k G S J,k E I G,k E M R,k M D S,k D E S,k G R D]), ([N E J K,N J K S,N J K R,P E J O],[k A A K,k E M R,k B A F,k D E S,k K A J]),
  ([P I J M,P O R T,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L T Q,k M D I,k M E F,k B Q A,k F E A,k K S Q,k A A L,k K B A,k A A Q,k D J I,k G O M,k B O T,k A Q A,k A Q T,k A R L,k D K L,k E R R,k E T B,k E T M,k K T L,k K T M,k G O G,k D K M,k D K O,k B B J,k B D L,k E I G,k E I Q,k A G F,k E Q A,k K T O,k D D B,k E O F,k D D A,k D B L,k M E G,k I Q M,k G M B,k K B L,k K B M,k F E S,k F F I,k D F B,k K T R,k L G A,k K T S,k L F E,k D F A,k E Q F,k F O E,k G A B,k E Q M,k E R D,k D L R,k A E M,k I B A,k G L A,k D M J,k M A G,k G D M,k E S J,k E S O,k G E A,k I O B,k L G G,k G E M,k L K L]), ([P O R T,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R S,k M E I,k B Q A,k A A L,k D Q F,k D I Q,k B I K,k B Q B,k B Q E,k E O T,k F A G,k B Q R,k A Q T,k A R B,k B I J,k F L S,k G E O,k G E Q,k G E S,k G F D,k E K J,k E K O,k A T E,k B D J,k F A I,k F A Q,k F B A,k K J I,k K J O,k K O M,k B K T,k A T D,k B D I,k L R K,k G E L,k F E O,k L G R,k L I B,k G F E,k D L I,k D M L,k G A T,k K J T,k E O R,k E M O,k E R I,k J D K,k I R A,k L T G,k E S E,k F J O,k K O D]),
  ([N I J M,P G K Q,P A B D,P R S T,P D I L],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A O,k B Q E,k B I K,k E O T,k F A G,k A A L,k D Q F,k B I J,k A Q T,k A R B,k G E Q,k E K J,k J S A,k E D B,k F A Q,k K J O,k B D I,k L R K,k F G L,k F S K,k F J O,k D R F,k I F Q,k K M T,k L E E,k L E O,k J O A,k E J E]), ([P F G I,N I L T,P O S T,P A B D,P B D I,N F G O,P R S T,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q A,k L E E,k A A L,k D Q F,k B O T,k A I G,k G E Q,k F J I,k A I F,k F A Q,k K J T,k K O E,k I Q B,k F G L,k F S K,k B E K,k E R G,k I F Q,k B E J,k L D R,k D R L,k J B R,k J O D,k E J T]),
  ([P L Q R,P G I Q,P E J K,P D E J,P D J O,P A B D,P B D I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k B Q A,k I R A,k F S K,k G S F,k G S R,k D I M,k F E A,k B O T,k A F T,k I F Q,k D I O,k F J I,k F K I,k A M D,k J O F,k J E D,k A M E,k E O F,k F E O,k I O R,k J B S,k K K I]), ([P B D I,P D E J,P E J K,P A B D,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A J Q,k M E J,k B Q A,k I R A,k F E A,k A A L,k A I O,k A J O,k L J A,k B O T,k A F T,k F J O,k F K A,k F J I,k F K I,k L E E,k J D O,k J E D,k F E O,k F E S,k M E L,k E Q A,k E Q R,k L D J,k D S Q,k M E M,k K T O,k K T R,k E O F,k J B S]),
  ([N D L Q,N B D G,P E J O,N J R S,N L Q R,P D E J,P G O R],[k J O L,k J O R,k E A B,k I L B]), ([N G L Q,N A L Q,P A B D,P B E G,P E J O,N J R S,N L Q R,P D E J,P G O R,P O S T,P K O R],[k A A A,k A A B,k A A M,k A A O,k E L K,k E R R,k K L B,k K S Q,k A A L,k J B B,k F B G,k F I J,k M E Q,k A D B,k I F S,k A D D,k I J F,k I D F,k D K L]),
  ([N B E F,P K O S,P D G L,P O S T,P R S T,N E G L,P G I K,P D G I,N K M O,N K Q R,N I K O,N A D L,P E I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k B R Q,k A S R,k A S S,k B Q A,k K S Q,k A A L,k D K L,k D Q F,k D T A,k A J B,k E K G,k B I G,k B O T,k L G B,k A R B,k I D G,k B K T,k B B A,k D T O,k A T G,k D S T,k E L E,k G G G,k E S J,k E S O,k G I K,k J L K,k J T M,k L G I,k G O O,k L K M]), ([P K O S,P G L Q,P D G L,P R S T,P D G I,N K Q R,N B D L,N I K O,N A D G,P O S T,N E G L,N A D L,N F G I,N L Q R,P F J M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A O E,k E Q F,k G T J,k B Q A,k J R Q,k E G D,k E M E,k E T B,k K S Q,k D Q F,k G M I,k A L O,k E I E,k B O T,k B L M,k L G B,k G L M,k I D K,k G F I,k B O E,k K B J,k B O D,k F F I,k G G F,k K T S,k L F E,k D O R,k M E S,k I B B,k I J G,k D K O,k E G O,k I J K,k K F O,k M A G]),
  ([N A L Q,N I K O,P D G L,P R S T,N K Q R,P O S T,N F G I,N L Q R,P F J M,P A B D,P D E J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k M E J,k E Q F,k B Q A,k B B B,k E B S,k E G D,k E Q A,k D I M,k F D L,k K S Q,k A I O,k B O T,k A R A,k B B A,k K T O,k F D J,k F B G,k A I E,k A S O,k E O F,k L E T,k G F E,k G G R,k E R I,k D M R,k D T J,k B L S,k G G D,k E S E,k M E R,k A D O,k F I M,k I G I,k I G O,k M D T,k A D Q,k D R M,k I F M,k A B R,k M E T,k E L T,k E S M,k I J K,k G G G,k D K O,k D S T,k I B B]), ([N K O S,N G Q R,P A L Q,P R S T,P D G K,N I K O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k E L T,k E S M,k B Q A,k F S K,k D I M,k F D L,k K S Q,k A A L,k D Q F,k B O T,k F D J,k F B G,k A Q T,k A R B,k G G G,k G F E,k A S O,k B B A,k E R G,k D M J,k D S T,k F M Q,k F T L,k J K L,k J Q R,k I B B,k I B A,k F Q D,k D K O,k I F E,k I J K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P G L Q,N I K O,P R S T,N K Q R,N F G I,N L Q R,P D G L,P O S T,P F J M,P A B D,P A L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k E Q F,k A O E,k M D T,k F I M,k B Q A,k B B B,k E B S,k E G D,k K S Q,k K T L,k D Q F,k G M I,k D R M,k B O T,k A R A,k B B A,k B L M,k F B G,k E I G,k A I E,k A L O,k F M I,k A S O,k G F I,k A J A,k G G R,k M F B,k D M R,k D T J,k G L M,k L G B,k K B J,k F K K,k F R I,k F F I,k I J J,k I J O,k M E T,k K T S,k L F E,k A D A,k E B F,k E L E,k F Q D,k J Q M,k M A G,k I J K,k D K O,k I B B,k D S T,k G G G,k E S J,k E S O,k G I K,k J L K,k L G I,k G O O,k L K M]), ([N I K O,N L Q R,N F G I,P A B D,P R S T,P D E J,P O S T,P F J M,N K Q R,P D G L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k E Q F,k M E J,k M F A,k B Q A,k B B B,k E B S,k E G D,k E Q A,k F D L,k K S Q,k A I O,k M F D,k B O T,k B B A,k K T O,k F B G,k A I E,k E R R,k K K Q,k K L B,k E O F,k L E T,k G F E,k G G R,k J B B,k B D S,k E R G,k K B J,k F I J,k E S E,k L G B,k F F I,k D R M,k M E Q,k K T S,k L F E,k F K K,k E K G,k I J F,k D S T,k G G G,k E S J,k L S G,k G K Q]),
  ([P K M Q,N K M R,P R S T,N O Q T,N K O Q],[k A A A,k A A M,k D D O,k K S R,k L I O,k F E L]), ([N G L Q,P A B E,N L Q R,P G I R,P B J K,P R S T,P L M O,P D E J,P E J K,N M Q R,N O Q T,N K O Q,N F G I,P I K R],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k E L K,k F E R,k K K Q,k I Q E,k L I T,k F D T,k A A Q,k J E D,k E Q E,k F K G,k K T Q,k M F F,k F E J,k G I S,k I K J,k F G D,k F G F,k F O Q,k G J I,k J Q T,k I D F,k I K L,k F Q D,k D T J,k I F G,k K A G]),
  ([N B E F,N L Q R,N O Q T,P R S T,P J K O,P G I R,P D E J,P E J K,N F G I,N K R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k G J A,k J E D,k J E R,k D S S,k B Q A,k I Q M,k B B B,k E B S,k L I T,k F D T,k J T F,k F E A,k E T B,k K T L,k A I O,k D K L,k D T A,k B O T,k B B A,k A Q I,k J Q B,k D Q A,k E B O,k A I E,k D S T,k A O A,k A Q L,k G G G,k G G K,k G M I,k G O O,k E S R,k K S B,k M F G,k G F O,k K B L,k G I F,k J Q S,k I J D,k F Q D,k A D D,k I F F,k I F K,k I D G,k K A D,k D T M,k K T Q,k M F F,k F E J,k G I S,k I E A,k F G D,k G L Q]), ([N L Q R,N F G I,P D E J,P E J K,P R S T,P O S T,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k M E J,k B Q A,k G I O,k I Q M,k B B B,k E G D,k E O T,k D J D,k D I M,k F E A,k E T B,k K T L,k L J A,k B O T,k D D L,k A R A,k K T M,k D I R,k F D S,k E I G,k A S O,k E I Q,k M F E,k K T R,k F E S,k L G L,k G J A,k J E D,k J E R,k K B G,k D Q A,k A Q I,k F K G,k J Q B,k A O A,k A F K,k A Q L,k G M I,k D R M,k G O O,k G L F,k F F R,k D A F,k B T D,k E Q S,k K S B,k M F I,k I J F,k I J G,k K B L,k F O B,k J Q S,k I B B,k F K O,k F Q D,k D K O,k I L O,k I F K,k I J K,k E M B,k K F O,k E G M,k K T Q,k M F F,k F E J,k G I S,k I E A,k F G D,k G L Q]),
  ([P L M Q,N K M Q,P E J K,P D E J,N D L Q,P R S T],[k A A G,k A Q F,k I A S,k I T S,k F E J]), ([N B D L,P G K M,P R S T,P A B D,N D L Q,P L M T,N K Q R,N F G I,P K O Q,N L M Q,P D F L,P D G L],[k A A D,k A A E,k A A I,k A F K,k E B S,k F D B,k E Q K,k D R M,k A J R,k G L D,k K S K,k E Q F,k F M I,k J K F,k M A J,k E M A]),
  ([N K M Q,P L M T,P A B D,P D E J,P R S T,N D L Q,N F G I,N B D I,P E J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k M F K,k G I R,k I Q G,k I Q M,k E G D,k E Q A,k D I M,k A I O,k B T B,k F B F,k L I B,k D I O,k F D S,k D S I,k G F E,k A Q I,k D F F,k E R E,k J E D,k F E O,k M F L,k F K F,k A O O,k J D I,k K S J,k E O D]), ([N D G I,P I K Q,N A L Q,P I O R,P I J R,P R S T,P I J O,P O S T,P D E J,P A B D,N D L Q,N G L Q,P E J K],[k A A B,k A A D,k A A G,k A A K,k A J Q,k I O R,k M E O,k I Q M,k D R M,k A J O,k M B M,k F I R,k I F O,k F K A,k L D J,k L D K,k K R L,k D S Q,k J M F,k J M M,k J M O,k E A B,k E O F,k I L D]),
  ([N I L T,N B E J,P D E J,P I K M,N D L Q,P K O Q,N A L Q,P D G I,N J K M,N E K O,N F G I,P I M O,P O S T,P I K O,P R S T],[k A A G,k A A I,k A A M,k L E B,k G K S,k L D R,k I A G,k L E E,k K S M,k F E G,k B B I,k E A E,k E Q R,k A Q I,k K T D,k E R G,k I G F,k F F E,k J K L,k J E E,k I B M,k D K R]), ([P J M O,N A D G,N B E J,N D L O,P D E J,N G L O,N F G L],[k A A O,k J E E,k E G G,k K B M,k D K R,k D T D,k I B B]),
  ([N E I K,N F G I,P D E J,P O S T,P R S T,P E J K,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M E J,k A J Q,k I O M,k M E O,k M F J,k G I R,k J R O,k E B S,k E G D,k E Q A,k E Q D,k E Q K,k D I M,k A I O,k L J A,k F S K,k G O M,k G S R,k L I D,k L I B,k B I R,k F D S,k A I E,k J J J,k M F M,k E M A,k G F E,k A Q I,k B M M,k D B B,k J J M,k B R T,k E R I,k J E D,k J J B,k F E O,k B S F,k J J O,k J J I,k E M I,k M F O,k J K F,k J K G,k E Q E,k E Q F,k E Q M,k J K T,k I I R,k M F Q,k B K G,k F M L,k B K E,k G F S,k K D R,k M F R,k F F E,k K T D,k E A D,k E J F,k E L E,k I I Q,k J K K,k D K L,k I B M]), ([P D G I,P M O Q,P O S T,N F G M,N D L Q,N K L T,P K M Q,P G I M,P D I K],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k A M B,k B B S,k A L K,k B Q A,k A A L,k D Q F,k J K O,k E Q K,k J K K,k B O T,k E S A,k B I R,k L G S,k G F E,k E R D]),
  ([N J M O,N G L Q,P O S T,P D E J,P A B D,P D G L,N A L Q,N D L Q,N K L T,P K M Q,P D I K,N F G I,N I K Q,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k F D O,k A O I,k B Q A,k K S O,k E G D,k E Q A,k E Q K,k D I M,k F F I,k A I O,k L G T,k A J M,k B O T,k D D E,k K T I,k F F F,k K T J,k J J M,k B I R,k A Q F,k E O F,k E Q M,k G F E,k I T K,k B A M,k E R I,k E S B,k M F T,k D L R,k D R M,k I G G,k I G J,k F I R,k I R T,k J B M,k K K K,k K R J,k E O I]), ([N F G I,P D E J,P O S T,P A B D,P R S T,P E J K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k M E J,k A J Q,k M E O,k M F J,k M F S,k G I R,k I Q M,k B B B,k E O T,k D I M,k F S K,k G O M,k G S R,k L I D,k A J I,k L I B,k A R A,k F D S,k M F M,k A S O,k A Q I,k A J F,k J J F,k K T G,k M G A,k D B O,k J E E,k L I Q,k E O B])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P D E J,P E J K,P R S T,P O S T,P A B D],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k M E J,k M E O,k M G B,k B A A,k G I R,k D I M,k F E A,k A A L,k A I O,k L J A,k L I B,k F D S,k G J D,k A Q T,k I I F,k A I G,k G E Q,k G E T,k G F D,k I O K,k E K Q,k A G J,k D T A,k D T D,k F A Q,k B K A,k K O S,k B K T,k G O M,k L I D,k G F E,k A Q I,k J I S,k J J J,k B D F,k E R I,k J E D,k K F R,k J J B,k F E O,k D T T,k M B O,k J E E,k L T B,k F F E,k A T J,k E L E,k K K A,k L G S,k E L L]), ([P F G I,P K M O,P O S T,N F G M,P G J K,P M O Q],[k A A B,k A A J,k A A M,k A A O,k A A L,k D Q F,k G E Q,k G F D,k K K A,k K O M,k E S A,k L G S]),
  ([P F M O,N G L Q,P R S T,P M O Q,P M O R,N F G Q],[k A A G,k A A J,k A A M,k A A O,k K D T,k K G D,k A A L,k D Q F,k K R L,k G F S]), ([N K L T,N A L Q,P A B D,P M O Q,N D L Q,N G K M,N F M O,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B Q A,k I A T,k L I B,k A A L,k D Q F,k F D R,k A Q T,k K T A,k E K Q,k B K T,k G F E,k B D Q,k E R D,k E R I,k L G S,k E D T,k E J L,k E S A,k A I T,k I R S,k J K O,k J J Q,k F I J,k I G G,k E A F,k I K B,k I D T,k D K L]),
  ([N G K M,N D L Q,P A B D,P E J O,P M O Q,P O S T,P R S T,P M O R,P G J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k M E J,k B L B,k B L D,k B Q A,k D J D,k I A T,k K S Q,k A A L,k D Q F,k B L A,k E I D,k B O T,k D I R,k J I S,k B K T,k G F E,k B D Q,k E R D,k K T D,k L F E,k L F F,k M G E,k F S K,k G S R,k K E S,k E Q E,k M G F,k B A I,k M G G,k G K I,k K O T,k L E S,k L K G,k G F S,k D R G,k K D Q]), ([P K M O,P G K M,P M O R,P R S T,P M O Q],[k A A A,k A A B,k A A G,k A A M,k K K K,k K S Q,k G S R,k L F E]),
  ([N I K O,N F G M,P A B D,P F I M,P O S T,P R S T,P I K M,N F G Q,P I K Q,N D G L,N E F I],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k B B R,k E G O,k B R I,k A A L,k B B B,k K E A,k K E O,k I Q O,k A Q T,k B B A,k G S S,k A S O,k D R D,k D Q J,k L K J,k I Q L,k L G I,k E L T]), ([N F G M,N F M O,N L Q R,P A B D,P M O Q,P R S T,N D G L,P E J K,N D L Q,N K M O,P F I M,P O S T,P I K Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B E G,k A O B,k B B R,k M E J,k M G D,k I A T,k F E A,k B R K,k E M E,k E T B,k K T L,k A A L,k D Q F,k E S E,k B B B,k E O T,k A E L,k E S D,k E I G,k A Q T,k I Q J,k J G Q,k J O R,k B B A,k K T B,k D S L,k A S O,k D Q J,k I Q L,k E L R,k M G K,k K T R,k F E S,k M B E,k D A Q,k J S O,k K B O,k I S J,k J G T,k A O F,k B O G,k I T E,k G S S,k K S B,k K G I,k K G J,k F R T,k L B S,k J A O,k E I B,k I D L,k J O O,k D R D]),
  ([P F G M,N L Q R,N D L Q,P O S T,P A B D,P G L Q,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k D S R,k A O D,k M D T,k B K A,k E T B,k K S Q,k K T L,k A A L,k D Q F,k A M E,k E T M,k A R B,k A I G,k G G B,k I Q J,k I T K,k J G Q,k E E B,k E E D,k I Q K,k B B A,k A I F,k F K F,k K T O,k F G O,k L F S,k F F L,k D R D,k E J I,k K R R,k M D I,k J O O,k K G A,k E I B,k M B E,k L B S,k B G A]), ([P G L Q,N K M O,P E J K,P M O Q,P M O R,P A B D,P R S T,N D L Q,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k A O D,k M D T,k M G D,k B Q A,k D J D,k G S R,k K S Q,k A A L,k D Q F,k D Q M,k B O T,k D J B,k E M E,k E T B,k K T S,k B L M,k A Q T,k J G Q,k J O K,k M G M,k I Q J,k G S J,k A S O,k K A I,k E G S,k D Q J,k I Q L,k E L R,k E M A,k M G K,k M G L,k K T R,k J I J,k K G G,k F E S,k I T A,k J G S,k D A Q,k K S B,k J R S,k K F A]),
  ([N D G L,P I K O,N G L Q,P E J K,P A B D,P R S T,N O Q T,N B D J,N K M O,P D E L],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D M B,k E E T,k A J D,k A J E,k L I T,k F D T,k A A L,k D Q F,k J R K,k L I D,k L I I,k J T O,k B M M,k A I F,k I Q I,k B G B,k G Q B,k D S K,k J S T,k I Q K,k M D E,k F E O,k E J F,k E J J,k K D S,k K D R,k J F K,k M A M,k D R J,k I A S,k F I A,k D F F,k K S K,k K I Q,k L J O,k E D L]), ([N D F I,P D G L,N G L Q,P A B D,P R S T,N K M O,P E J K,N E I K],[k A A D,k A A G,k A A J,k A A M,k A A O,k D Q K,k A A L,k D Q F,k A I J,k A R B,k A I G,k I O K,k A R M,k B B A,k A I F,k A J T,k A S D,k E J F,k D R D,k D R M,k F G M,k F I L,k K D R,k E R L,k K B E,k I A S,k F E J]),
  ([P J K M,N A L Q,P A B D,P D F I,N E F I,N O Q T,P R S T,N D L Q,P M O Q,P E J K,N F M O,P I K O,N M Q R,N G L M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k J R R,k F B O,k G J M,k D Q E,k A A L,k J J S,k A Q F,k D M J,k D S T,k K T T,k L A B,k I T K,k E I G,k F E S,k M B E,k K B E,k J S O,k K B O,k J J T,k F Q R,k J K O,k L B R,k K R L,k I K B,k E I B,k I F O,k J M G]), ([N J K M,N B D F,P R S T,N G L Q,P F K M,N D L Q,N J M O,N M Q R],[k A A G,k A A J,k A A K,k A A M,k A A O,k D A Q,k F E J,k A A L,k D Q F,k F E S,k J K E,k K D R,k J I S,k D R J,k G F S,k K G A,k K R L]),
  ([N E F I,N F G I,N G L Q,P R S T,P A B D,P D F I,N O Q T,N D L Q,P E J K,P I K O,N M Q R,N J M O,N K M O],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A I K,k F F G,k B R S,k J R J,k E G D,k F F R,k D Q E,k F F I,k F I B,k A Q F,k B M F,k J I S,k I T K,k I T R,k I T T,k M G F,k A R M,k E G Q,k E J F,k M G T,k M G S,k F S K,k K L D,k L M R]), ([P J K M,N F I Q,P I K O,P O S T,P R S T,P E J K,N E I M,P E F I,P G M Q,N G L Q,P M O Q,N I L M,N F G I,N D L M,P F J M],[k A A G,k A A J,k A A K,k A A O,k B M E,k A Q S,k B D D,k B G F,k D Q F,k I T M,k A S D,k K B B,k K B E,k K B F,k K K J,k G F S,k G G L,k J T I,k K R L,k L D R,k F E S,k E J I,k K G A])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P F K M,N J K M,N G L Q,P R S T,P A B D,N D L Q,N J M O,N M Q R],[k A A J,k A A M,k A A O,k F E J,k M G T,k A A L,k D Q F,k K D R,k A I G,k F G M,k A I F]), ([N M Q R,P I K O,N D L Q,P A B D,P R S T,N J M O,P O S T,P E J K],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M G D,k F F R,k D J D,k D I M,k F F I,k A A L,k D Q F,k E I M,k A E L,k D Q O,k A Q F,k B T D,k D I R,k F D S,k F F F,k A Q T,k A I G,k I T K,k A Q I,k A S O,k E K S,k E S B,k D Q J,k M G I,k J J D,k J E B,k I T Q,k M G J,k A T A,k B R S,k M G O,k L T B,k B M E,k G E Q,k A T K,k D Q S,k M G Q,k M G R,k M I A,k I T L,k J I T,k E T E,k J J G,k M I B,k F E G,k F E J,k M I D,k J K K,k K K G,k E D S,k E J F,k A I Q,k I O Q,k J J M,k F I G,k J K G,k E A D,k I I K,k E Q M,k D K L,k L E B,k I B M,k F M L]),
  ([N L Q R,N L M O,P I K O,N G L Q],[k A A A,k A A J,k A A K,k A A M,k A A O,k E R R,k K T L,k K T R,k A A L,k D Q F,k F E S,k A Q T,k G F L,k E K M,k K J L]), ([N K O R,P D F I,P F J Q,N L M O,P G O Q,P R S T,P L M T],[k A A K,k E O M,k F E S,k L J T]),
  ([P I K O,N D L Q,P R S T,P E J K,P A B D,N J M O,P O S T],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M G D,k M I E,k D J D,k D I M,k F F I,k A A L,k D Q F,k L J A,k A E L,k A I M,k D Q Q,k G O O,k I A Q,k I A S,k D I R,k F D S,k F F F,k A Q T,k A E T,k G Q G,k A Q I,k D F F,k D D Q,k A S O,k E A R,k J D O,k M G O,k D Q J,k E S D,k M I F,k J E B,k G Q I,k L I D,k D R A,k M G Q,k M G R,k M I G,k D E M,k B S G,k K S K,k I A I,k G I L,k L J Q,k J T Q]), ([P J K Q,P L M T,N G L Q,N D L Q,P R S T,N I K O,P G J O,N K M O,P O S T,P D F I,P E J K,P I J Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k B R Q,k J J J,k J T O,k B Q K,k K S G,k A A L,k D Q F,k A I M,k J J R,k D B F,k K S S,k A R F,k E G O,k E S J,k E S M,k K J R,k E D Q,k G G Q,k G E Q,k K D M,k K E M,k E Q F,k E Q M,k G F S,k A Q F,k I A S,k K K G,k I T L,k L G I,k E T E,k K Q F]),
  ([P I K Q,N G L T,P G I M,N M Q R,P O S T,N D L M,N G L Q,P G I K,N I K O,N K M O,N D L Q,P D F I],[k A A J,k A A O,k J J R,k D Q F,k E G O,k E S J,k E S M,k I T L,k K K G,k E T E,k L G I,k K Q F]), ([N I K Q,P G I M,P D F I,P G K M,P A B D,N A L Q,N D L Q,P O S T,P R S T,P M O Q,N I M O,N M Q R,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k B Q A,k F E F,k A A L,k D Q F,k B O T,k M G J,k A I I,k I T K,k E S B,k B L Q,k G S J,k E F I,k E M A,k E S O,k G I J,k I Q L,k I T R,k G G G,k F D D,k F D E,k E G S,k M F T,k J J S,k D L R,k D R M,k I G J,k F I R,k K Q R,k K R J,k L B O,k J B Q,k E G T]),
  ([P L M Q,N A L Q,N K M O,P O S T,N I K O,N D L Q,P D F I,P G K M,P A B D,N G L Q,P R S T,P M O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k B R Q,k A Q F,k B M F,k I A S,k I A T,k B T D,k A A L,k D Q F,k F D I,k A Q T,k A I I,k K S S,k E I E,k E K K,k L T B,k G E Q,k E Q F,k E Q M,k M I L,k J J F,k M I K,k E L R,k G F S,k K K G,k K B E,k F E J]), ([P I K Q,P F I L,N L M Q,P L M T,N I K O,P G I K,N D L Q,P D F I],[k A A D,k A A J,k A A O,k K K B,k J K F,k J J R,k D Q F,k D L R,k E G O,k F O A,k I Q J]),
  ([N F G L,P L M T,P A B D,N D L Q,P G K M,P R S T,P D F I,N G L Q,N L M Q,N I K O,N J K Q,N O Q T,N K L R],[k A A D,k A A J,k A A O,k E G I,k E R L,k F D K,k M D E,k D Q F,k M B O,k B J S,k E S T,k G E R,k E Q F,k M I O,k E M A,k E S O,k L K E,k D L R,k M A J]), ([P L Q R,P D F I,P A B D,P R S T,N D L Q,P G K M,N I K O,N G L Q,N K M O,P O S T,P M O Q,P E J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k M E J,k M G D,k B Q A,k D J D,k F S K,k G Q I,k I A T,k L I D,k L I I,k A A L,k D Q F,k A I M,k D Q O,k D Q Q,k B O T,k D I R,k M I M,k F D I,k F D R,k G Q B,k A Q T,k A I G,k A K J,k G Q G,k A Q E,k D F I,k J T T,k A Q I,k A I F,k E F D,k E K K,k J D O,k E S D,k J J E,k A T F,k M I J,k M I Q,k A K G,k G F L,k G F S,k I Q I,k K Q L,k L I B,k L J Q,k E S S,k F A L,k G E Q,k E Q F,k L T L,k M F L,k K K B,k L E E,k F K F,k E S O,k J G L,k G G G,k E I A]),
  ([N I K Q,N G L T,P G K M,P R S T,P D F I,N D L M,N D L Q,N F I R,N I Q R,N I M O,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A O,k E S O,k B Q A,k D Q F,k I T T,k B O T,k G G G,k E G S,k E I A,k E I B,k J J S,k J G L,k L B Q,k I A S,k K Q R,k F D E]), ([P D F I,N G L Q,P O S T,P R S T,N I K O,N K M O,N D L Q,P G K M,P A B D,P M O Q,P E J K],[k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k B R Q,k M I R,k B L K,k F D L,k A A L,k D Q F,k B T L,k D S R,k E R R,k F A Q,k J O O,k K K T,k K L B,k G F E,k B T K,k G F L,k G F S,k G E Q,k D D L,k E R G,k E Q F,k E Q M,k L F S,k F K F,k M I S,k K K B,k M I K,k I A S]),
  ([N D L Q,N J M O,P A B D,P O S T,P E J K,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M G D,k M I I,k D I M,k F F I,k A A L,k D Q F,k J R K,k A E L,k A I M,k D Q O,k F D J,k F F F,k A Q T,k A R B,k A I G,k B G B,k A E T,k K S S,k E K S,k B B A,k A I F,k E A M,k M G I,k M G J,k M G O,k M I T,k A J R,k D R D,k E D K,k D L R,k F G M,k F I D,k L K G,k E R R,k E D S,k L I B,k L I D,k K D R,k L K E,k E R L,k K B D,k I A S,k F D E]), ([N D F I,P D J K,P A B D,P M O Q,N K M O,N L Q R,P O S T,P R S T,N K Q R,N I M O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M E J,k E D M,k B Q A,k I A T,k E M E,k F A Q,k K T L,k A A L,k D Q F,k B O T,k E I G,k A Q T,k A R B,k A I G,k G E Q,k A S O,k B B A,k A I F,k A J T,k E O T,k E Q A,k D Q J,k D R D,k D R M,k K T B,k K T O,k A I J,k F G M,k F G O,k F G Q,k F G R,k E O F,k L E T,k E R R,k E S D,k D B L,k F I M,k F J A,k M E G,k I Q L,k E L R,k E M A,k M G K,k K T R,k F E S,k D A Q,k J T I,k K B O,k I S J,k A O F,k I T E,k K S B,k F R T,k K F A,k I D L,k I R I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P L M O,P B E F,P M O Q,P A B D,P D L Q,P E I M,P R S T,P E J K,P J K M,P G L M,P M O R,P D F L],[k A A A,k A A B,k A A G,k F R T,k G O T,k K L F,k G K L,k J R Q,k F S F,k G M I,k J R S,k I F M,k J I Q,k I D O,k I K I,k D K O]), ([N E F I,P G L O,P R S T,P E J K,P A B D,P O S T,P M O Q,P D L Q,P G L M,P M O R,N K O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M G D,k D D S,k G O M,k I A T,k F E S,k L F M,k A A L,k L G L,k A E L,k A I M,k D D T,k E F J,k E M E,k K T L,k K T S,k F D R,k J S F,k A Q T,k A R B,k D A T,k D S L,k E B O,k E D R,k J T I,k A S O,k B B A,k M J B,k D Q J,k D M J,k D S T,k A K S,k G K E,k M J D,k D A F,k F F O,k K S B,k E I B,k B T D,k I T E,k F F R,k G M G,k F S L,k G O O,k K B O,k J L Q,k F Q T,k I J A,k K R R,k I G S,k J M G]),
  ([N F G L,N K O R,P R S T,P E J K,P A B D,P O S T,P D L Q,P M O R,P M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k M G D,k D D S,k G O M,k F E S,k D Q F,k A I M,k D D T,k E T B,k K T L,k D A T,k E D R,k K B E,k K B L,k M J E,k G G K,k I Q J,k K S B,k G L Q]), ([N K O R,P M O R,P R S T,P M O Q,P A B D,P E J K,P O S T,P D L Q],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M E J,k M G D,k M J F,k G O M,k F D L,k F E S,k A A L,k D Q F,k A I M,k F A Q,k K T L,k A R I,k G F O,k I Q D,k G E Q,k E D R,k A R G,k K L D,k M I F,k E A G,k K B G,k K B O,k G J I,k K K R,k I T K,k I K K,k L B S,k F K B,k F O Q,k J Q T,k E Q S,k I J F,k F Q D,k D K L,k I D F,k I F G,k D T J,k K A G]),
  ([P J K M,N G L M,P O S T,P R S T,P G I M,N L Q R,P K O R,P A B D,P I J M],[k A A A,k A A E,k A A J,k A A M,k A A O,k B J Q,k B I I,k B Q D,k K S R,k K T L,k K T R,k A A L,k D Q F,k B L D,k E I G,k G E Q,k G F F,k K B E,k E Q F,k G F O,k K K Q,k K L B,k L S G,k E R G,k L S E,k L F S]), ([P F G L,P G I M,P R S T,N K M O,P A B D,P D L Q,P O S T,P K O R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k B Q A,k G O M,k K S Q,k A A L,k D Q F,k B O T,k K T R,k F B G,k A R B,k G E R,k G F O,k G F E,k B B A,k E Q F,k E B J,k K L B,k K K Q,k E R G,k L G B,k F K K,k A F G,k I J F,k D R M,k D S T,k G G G,k E S J,k L S G,k G K Q]),
  ([N F I K,P L Q T,P G L Q,P G I K,P K M Q,P F I L,N K M O,N I K O],[k A A D,k A A J,k A A O,k E S J,k E G O,k D Q F,k G K Q,k I Q J,k D L R,k F O E]), ([N G L M,N K M O,P D F I,P A B D,P D L Q,P O S T,P R S T,P G I M,P K O R,P I J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B J Q,k M J J,k B Q A,k G J L,k G O M,k A A L,k D Q F,k B B O,k E R K,k E R L,k B O T,k A R L,k E R R,k E T B,k K T R,k M J I,k I A S,k E Q F,k F E G,k F E J,k L I F,k F K K,k M J K,k G G G,k G J R,k I Q O,k D S T,k E L R,k F O E,k I J K,k I B B,k D K O]),
  ([P F I K,P G L Q,P R S T,P O S T,P F J M,P K O R,P D L Q,P A B D,P D F I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k G J S,k B Q A,k G J L,k G O M,k B K A,k K S Q,k A A L,k D Q F,k B O T,k A Q A,k E T M,k G E T,k G G G,k I Q O,k G O G,k A Q O,k D M J,k D S T,k A O A,k F I M,k M F D,k D M R,k G M I,k D R M,k A D B,k I F S,k I G I,k I G L,k I G O,k A D D,k I J I,k K G A,k M E T,k E J I]), ([N J M O,P E J K,P O S T,P A B D,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k M G D,k M J A,k B Q A,k F A G,k D I M,k F F I,k K S Q,k A A L,k D Q F,k E I M,k A E L,k G O M,k B O T,k F F F,k A Q A,k A I G,k E T B,k F A Q,k K T L,k K T S,k L F E,k M J G,k G O G,k G E Q,k D S L,k K T R,k E Q M,k M J B,k E Q F,k M J J,k M J L,k G G R,k E R R,k D M R,k M J M,k E G O,k E S M,k I Q J,k L F S,k L G B,k F I L,k M F D,k F O A,k F R G,k F K K,k D R M,k A D B,k M E T,k A D D]),
  ([P G L Q,N F I K,P A B D,P R S T,P E I L,N O R T,P J M O,N M R S,P I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k G S R,k L J A,k F E B,k K S Q,k A A L,k D Q F,k E F J,k E T B,k K T S,k F D R,k B L M,k A I G,k G F O,k F G F,k M E K,k K S E,k K T M,k F E L,k E I Q,k K T Q,k K B M,k K B R,k E A K,k E G M,k G I F,k K T R,k I Q J,k I J B,k L G L,k A M T,k A O E,k J K M,k J Q S,k E S R,k A M S,k G M I,k F Q D,k F K G,k A D D,k I J G,k D K L,k I D G,k I F F,k D T M,k K A D]), ([N L Q R,N F G I,P K M R,N G L Q,P I K R],[k A A M,k K K Q,k K T Q,k E Q E]),
  ([N K O R,P E F I,P A B D,P R S T,N G L Q,N M R S,P J M O,P D I L,N F I K,N O R T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E T T,k F B M,k F E T,k L G L,k L J A,k L F M,k A A L,k D Q F,k E S R,k F D R,k A Q T,k A I G,k G F G,k B M M,k A I F,k E R I,k M E K,k K T B,k F G D,k K S E,k E I D,k E K J,k F E L,k K B L,k K J I,k L T F,k F G M,k G F S,k G E Q,k K R L,k M J R,k F S K,k G O M,k A Q I,k J I S,k J D Q,k J D R,k K F T,k E T G,k E J K,k D R I,k J K I,k J M J,k D R M,k I F O]), ([P L Q R,P K O R,P J M O,P E J M,P R S T,P E F I,N F I K,P E G L],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k G O M,k G Q A,k G Q I,k D I M,k A A L,k D Q F,k J S K,k K A A,k D I O,k F D S,k A I G,k J I S,k B G O,k F B T,k D E M,k A Q I,k B M M,k J D Q,k J D S,k J E A,k E T G,k A S G,k A T D,k K B M,k K B R,k K J J,k G F S,k K K I,k G E Q,k K R L,k K B I,k K G A,k J K I,k J S L,k I O Q]),
  ([P E F I,N F I K,P J M O,P A B D,P E J M,P R S T,N D F J,N M R S,N O R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A O,k B Q A,k D I D,k L J A,k J T G,k A A L,k A R K,k D Q F,k F F S,k F D R,k A R R,k A Q T,k J T D,k A I G,k K S T,k A I S,k B R B,k A I F,k E K O,k A J K,k M J Q,k B K T,k B M M,k M J S,k G F E,k J T A,k M J T,k E R R,k K L B,k F G M,k K B J,k D R F]), ([N F I K,N M R S,P R S T,P A B D,P J M O,P E J M,N D F J,N O R T],[k A A A,k A A D,k A A G,k A A I,k A A M,k M K A,k B E Q,k L J A,k J T G,k A A L,k E G M,k J S G,k E G K,k E G L,k A Q R,k K T B,k B R B,k E B S,k F G D,k M J Q,k K S E,k F E L,k K T Q,k L A F,k G O M,k K D L,k J J T,k F G M,k D R D])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P L Q R,P F I K,P A B D,P R S T,P J M O,P E J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q A,k F S K,k G O M,k G S R,k I A M,k D I M,k A A L,k D Q F,k J S K,k B O T,k D I O,k F D S,k A Q T,k A R B,k A I G,k B G O,k G G G,k A Q I,k B M M,k A S O,k E K R,k B B A,k A I F,k A Q O,k J D O,k J D S,k B K T,k D M J,k D S T,k J S R,k E S E,k A S G,k G F E,k B K O,k K B M,k K B J,k F G M,k F K R,k F Q R,k D R D,k D K O,k K Q K,k K R L,k J E F,k E I B,k F D I,k J T E,k J M G,k J K L,k I F O,k I I L]), ([N G L Q,P F I K,P A B D,N L Q R,P G K O],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E R R,k K L B,k D I M,k A A L,k D Q F,k F D L,k F D S,k A R B,k A I G,k G G I,k B B A,k A I F,k D S T,k F G M,k I J F,k D R D,k F K G,k J E F]),
  ([P D F I,P F I K,P A B D,P R S T,P O S T,P F J M,P G L Q,P G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q A,k G J L,k D I M,k F E A,k A A L,k D Q F,k B O T,k A R L,k F D S,k B M Q,k G G G,k G J O,k I Q O,k D S T,k A M T,k A O E,k F O B,k G M F,k J Q S,k A M S,k G M I,k I B B,k D D M,k F K O,k F K G,k D K O,k I L O,k I J K,k K F O,k E M B]), ([P E J K,P A B D,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M G D,k M J O,k B Q A,k D I M,k A A L,k D Q F,k J R K,k A E L,k A I M,k D Q M,k B O T,k F D S,k A Q T,k A R B,k A I G,k B G B,k A E T,k G Q F,k J T G,k A S O,k J R M,k B B A,k A I F,k D G Q,k D Q J,k J T D,k B K T,k M K B,k A J L,k B R B,k G F E,k G G G,k M K D,k A J K,k D M J,k E G K,k K T S,k K T M,k F G F,k D S O,k E A Q,k K S E,k K B J,k F E L,k M K E,k K T Q,k F Q M,k K B M,k M K F,k A J R,k D R D,k D L R,k F G R,k F I A,k F I D,k F O B,k K J F,k J A K,k I Q L,k K J A,k D E S,k E M B,k K F O,k F S F,k A D Q,k I F L,k I D M,k J L R,k D S D]),
  ([P G L Q,N E J K,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k G S R,k K S Q,k A A L,k D Q F,k K T L,k B L M,k G F O,k E I G,k E M R,k G S J,k D E S,k M D S,k G R D]), ([N L Q R,N E J K,P O S T],[k A A A,k A A D,k A A J,k A A K,k A A M,k A A O,k F A Q,k K T L,k A A L,k D Q F,k E I G,k E M R,k G E Q,k D E S,k E Q A,k G R D,k K T O,k B A I,k E O F]),
  ([N G L T,P J O R,P O S T,N F G Q,P I J O,P F I L,N F G I,P R S T],[k A A G,k A A O,k L T L,k K R L,k L D J,k K F S,k E J A]), ([N J K O,P I J O,P R S T,P O S T,P A B D,P F I L,N F G I],[k A A B,k A A D,k A A G,k A A K,k A A O,k M E J,k M K G,k E G D,k D J D,k E I E,k B A I,k D M T,k M K J,k D I R,k E O F,k A D I,k F S K,k L I I,k I G L,k G R A,k M K K,k F Q R,k M D E,k M D S]),
  ([P F I K,P A B D,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M K G,k B E O,k B Q A,k D I M,k A A L,k D Q F,k A S A,k M K I,k M K J,k B O T,k F D S,k A R B,k A I G,k A R E,k A R O,k G O M,k B F D,k B M M,k B B A,k A I F,k B B D,k A Q I,k E G L,k M K L,k B Q G,k K B L,k J E F,k F G M,k D R D]), ([P F G L,N F G I,P A B D,P R S T,P O S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k B B K,k B B Q,k M E J,k M K G,k E B S,k E G D,k E Q A,k E Q D,k D I M,k D Q F,k L J A,k D Q L,k M K J,k F G M,k M K L,k F D S,k A I E,k G F S,k F S K,k G O M,k L I D,k G T J,k K R L,k L T L,k J I S,k K Q D,k D E S,k L D K,k L E E,k M K K,k K S B,k E M R,k E J E,k E Q R,k E O F,k D F F,k K F Q,k J J A,k J J L,k I A S,k D R E,k D T A,k E I D,k K T T,k J M I,k J O A,k F K R,k K S E,k I F O,k I F Q,k D K Q,k F G D,k D R M,k D B M,k J K G,k E O A,k E K G,k I K D,k J L B]),
  ([P D G I,P E J M,N B D I,P M O Q,N D L Q,N E J K,N F G I,P B E F,P I M Q,P G I Q,N A L Q],[k A A D,k J K G,k I G F,k E G D,k E Q M,k I B B,k J L B,k D K Q,k I K D]), ([N I L T,P F I L,P A B D,N F G I,P R S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k M E J,k M K G,k M K O,k L D E,k E Q A,k E Q D,k L E E,k D I M,k L J A,k D Q L,k M K I,k M K J,k L I B,k L D J,k L D K,k E Q R,k F D S,k F S K,k G O M,k L I D,k E M O,k E J A,k E J E,k B M M,k B T F,k K D M,k K D Q,k K S I,k B G K,k D T A,k E I D,k E O D,k I A S,k L A D,k K S E,k J B F,k K T T,k K D L,k F G D,k J A E,k D B M,k F I B,k E O A,k D R E,k J O A,k I F Q,k M K Q,k D R M,k F I R,k I F O,k K R L,k J M I]),
  ([P F I L,N F G I,P R S T,P A B D,P O S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M K G,k M K M,k M K O,k M K R,k E G D,k E O T,k E Q A,k E Q B,k E Q K,k D I M,k D Q F,k L J A,k D Q L,k M K I,k M K J,k B E Q,k K I F,k M K L,k I A A,k F D S,k G G L,k B E E,k G O M,k L I D,k G T J,k E J D,k B M M,k D S T,k D E O,k D E S,k K B L,k E M Q,k E M R,k E I D,k K S E,k F G D,k K T B,k E I M,k K D O,k M B A,k D R D,k D R E,k G K B,k J F J,k J G D,k K S I,k F I R,k F J O,k I A S,k D R M,k E O A,k K T T,k F M L,k J J S,k I B B,k E G S,k D K Q,k J L B,k I K D]), ([P I L T,N D I M,P B E F,P E J M,N E J K,P G I L,P D G I,P A B D,P D I L],[k A A M,k F M L,k F J O,k A A L,k I K D,k I B B,k D K Q]),
  ([N B D G,P B E F,P M O Q,N D L Q,N F M O,N F G M,P O S T,P E J M,N E J K,P A B D,P D I L,N F G I,P I M Q],[k A A D,k A A I,k D R M,k E Q K,k J K G,k E Q M,k J L B,k M K T,k L E B,k E J L,k E S A,k I K B,k J K O]), ([N F G I,P A B D,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k M E J,k M K G,k M K O,k M K S,k E G D,k E O T,k E Q B,k D J D,k E Q K,k L J A,k D Q L,k M K I,k M K J,k B F M,k E D L,k E G R,k E T A,k E T D,k I A A,k D I R,k F S K,k G O M,k L I D,k L I I,k B B T,k B M M,k D G E,k E J D,k A E B,k G T B,k E S D,k G S A,k M D E,k E M O,k M D S,k K D M,k L A L,k D M K,k D T A,k E I D,k M I G,k K S E,k A D T,k B M D,k B S T,k D F F,k F G D,k I E L,k I E M,k I A S,k K D T,k K T B,k E T E,k E I M,k K D O,k E O A,k I S G,k I S R,k M L A,k F I G,k F I R,k I F O,k I R L,k K R L,k I G R,k K Q F,k I B I,k L E Q,k D R E,k E J E,k J M I])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P I M Q,P B D I,P A B D,P R S T,P E J M,P O S T],[k A A G,k A A J,k A A M,k A A O,k F J Q,k M K G,k M L B,k I A K,k B T A,k A A L,k D Q F,k A S A,k B A D,k D Q L,k M K J,k A I G,k G E Q,k I T J,k A R E,k I S R,k F S K,k G O M,k A I F,k K J G,k E S B,k F J O,k I F Q,k J J K,k F G L,k B D F,k K O A,k L E E,k D R E,k L E Q,k J O A,k E J E]), ([P B D I,P E J M,P A B D,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M K G,k M L B,k M L D,k B Q A,k D J D,k D I M,k A A L,k D Q F,k L J A,k M K J,k D I R,k F D S,k A Q T,k G E Q,k G E R,k G F D,k I O K,k G O M,k G T Q,k L I D,k L I I,k F A R,k F A S,k A Q I,k E K R,k G T B,k I A S,k L I R,k D I D,k J D O,k K O O,k D F F,k F A M,k E S D,k F J K,k I A J,k I Q S,k E R K,k M D E,k K O R,k M D S,k L E L,k L E I,k E J D,k M I G]),
  ([N B E F,N F G Q,N G Q R,N E J K],[k A A O,k A G J,k D T A,k D T R,k K F Q]), ([N I M Q,N G I T,N B D F,P R S T,P A B D,P B D I,P L M T,P D F I,N G I L,N E J M,N G I M,P I O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B K M,k F A R,k B T R,k B Q A,k I A L,k F A O,k A A L,k A S F,k D Q F,k B K L,k G Q J,k I A S,k L I R,k K T A,k A Q T,k A R J,k B A S,k D F F,k F A M,k E K Q,k B A L,k F J K,k K O O,k E O D,k I Q S,k K E D,k E R K,k D R G,k K O R,k J G D,k L E L,k E J D]),
  ([N D I L,P D F J,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k I R B,k J G D,k E I F,k E J D,k B Q L,k I A A]), ([P A B D,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M K G,k M K M,k M L B,k B Q A,k D I M,k A A L,k D Q F,k L J A,k M K I,k M K J,k F D S,k A Q R,k A Q T,k A I G,k G E Q,k G E R,k G E S,k G F D,k I O K,k G O M,k G T Q,k L I D,k A I F,k F A T,k K O S,k A Q I,k J I S,k E K R,k F G L,k J D O,k M L F,k I I F,k M L E,k A S F,k M L G,k A R J,k I A K,k E O A,k K J Q,k B D I,k E K S,k E K T,k D R F,k M L I,k F J O,k K M S,k M E L,k L F B,k D E M,k M J S]),
  ([P F J K,N E J K,N A B D,N O Q T,P R S T,N D L Q,P D F J],[k M D R,k J K A,k E M O]), ([P J K M,P J M O],[k A A A,k A A G,k A A I,k A A K,k A A M,k B Q E,k K S E,k D I M,k K T B,k F G E]),
  ([N G I L,P D F J,N O Q T,P R S T,N A B D,N E J M,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q A,k L I T,k E Q K,k F A O,k A A Q,k F A Q,k A A L,k K T A,k D K L,k G E L,k G O M,k L I D,k A Q T,k I I F,k A I B,k E K Q,k G A Q,k I L I,k B K T,k F A M,k E S D,k G D B,k I A S,k E O A,k J K B,k D M L,k E I M,k I B A,k M L L,k I M D,k E I D,k J D J,k J K A,k M D R,k F E O,k E R I,k L E G,k K J T,k E O R,k L T G]), ([P J M O,P B D I,P G I L,P F J K,P D F J,N G L Q,P R S T,N A B D,N K Q R,N D L O],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M L L,k D K J,k J E G,k J E I,k D J E,k D J I,k D J K,k D I M,k A A L,k D M L,k E I Q,k D I O,k F E Q,k A Q T,k G E Q,k I B A,k E K J,k E O T,k E Q A,k K T B,k K T G,k K T M,k E O Q,k G B J,k G E L,k L R F,k I M E,k M L K,k J B T,k K K I,k I O R,k F T E,k I L T,k L E E,k E Q R]),
  ([N J M O,N G L Q,N K Q R,N J K Q,P K O Q,P I J O,P R S T,N E J M,P D F J,N D L Q],[k A A G,k A A K,k A A M,k A A O,k B A M,k I A R,k E I M,k E O F,k E O D,k J K B,k K T O,k J K S,k E O A,k L I D,k A K K,k I A S,k M B O,k K S J]), ([N D L Q,P F J K,P G I L,N A B D,P D F J,P R S T,N K Q R,N E J M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k J K A,k I Q Q,k D J E,k D J I,k D I M,k A A L,k E M O,k M D T,k D I O,k F D S,k G E Q,k A Q I,k E O T,k E Q A,k J E D,k F E O,k M L Q,k J E L,k M L O,k D K D]),
  ([N L Q R,P I J O,N O R T,P R S T,N E J M,P I J M],[k A A K,k A A M,k K T M,k K T O,k B A O,k E O B,k E O F,k L E T,k D G Q,k B A L,k K A K]), ([P F J K,P G I L,N A B D,P D F J,P R S T,N D L Q,N E J M,N O Q T],[k M L R,k M D R]),
  ([P D F J,N E J M,P R S T,N A B D,P D I L,N O R T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A O,k D J D,k L J A,k A A Q,k A A L,k D I R,k F D R,k D K L,k A R B,k M L M,k B B A,k G B R,k A K M,k E O T,k E Q A,k E Q B,k M L S,k I A A,k D G F,k F S K,k G E L,k G O M,k L I D,k E J D,k D G E,k A I B,k M L T,k I G E,k G O D,k I L I,k E I D,k E I E,k A A S,k E S D,k M L L,k L A L,k D L B,k E I M,k M I G,k I M O,k D F F,k E O A,k I A S]), ([N F J K,N F G Q,P O S T,P J O R,P R S T,P J O Q,N D F J],[k A A A,k A A G,k A A J,k A A M,k M L J,k D L K,k E D Q,k E D R,k I A O,k A A L,k D J F,k D J J,k K S S,k K T L,k A I F,k E O K,k G S R,k J A G,k K D Q,k K F S,k F M D,k K R L])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N F G I,N F G Q,P O S T,P J O R,P R S T,P F J M,N E J M,P J O Q,P D I L,P I J M],[k A A D,k A A G,k A A M,k M E J,k M L B,k B B B,k E B S,k E Q A,k M M A,k B B A,k K T O,k D J O,k A K L,k G S R,k L I D,k D K D,k G A Q,k K S J,k I A S,k E O A,k K D O,k K E J,k F S Q,k M K K]), ([N F G Q,P M O Q,P R S T,P O S T,P D I L,P J O R,P F J M,N E J M,P J O Q,P I J M],[k A A G,k A A J,k A A M,k A A O,k K E T,k M M D,k A A L,k D Q F,k D O B,k A Q T,k G E Q,k A D I,k E K S,k F A Q,k I B G,k K J Q,k L I D,k E O A,k F O K,k I A S,k F A M]),
  ([N J M O,N E J M,P R S T,P O S T,P D I L],[k A A D,k A A G,k A A K,k A A M,k A A O,k B A M,k D O B,k E M S,k F A G,k D I M,k A A L,k E I M,k E O F,k A D I,k E O E,k A Q T,k M M E,k E K S,k I G L,k J T S,k F S K,k K J Q,k K T O,k F Q F,k E Q A]), ([N L Q R,N E J M,N O R T,P R S T,P J M O,N J L Q],[k A A D,k A A J,k A A M,k A A O,k L E J,k F A Q,k A A L,k D Q F,k L I Q,k G E Q,k E O B,k E O T,k K T M]),
  ([P J O R,P F J O,P R S T,N G L R,N F G Q],[k A A G,k A A J,k A A M,k A A O,k K F K,k K F S,k A A L,k D Q F,k K R L,k G F S]), ([P F G L,P I K O,N G L Q,P D E J,P B D G,N B L Q,N F G I,P B E J,P R S T,P F J K,N F G Q,P G K R],[k A A D,k A A G,k A A I,k A A K,k A A O,k B B K,k E G D,k D I M,k A G J,k D I O,k F D S,k G D J,k A I B,k K R E,k K R L,k L T L,k K F Q,k L E E,k E M R,k E Q R,k I L J,k I L T,k F E O,k I O R,k K K I]),
  ([N F G I,P B D G,P R S T,N B L Q,P D E J,N G L Q,P B E J,N F G Q,P D E M,P B D I,N K Q R,P G O R,P L S T,P L R T,N E J M,N D F J,N O Q T,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M L L,k B Q A,k D O E,k E G D,k E O T,k L I T,k E Q K,k F D T,k A G J,k E D O,k B O T,k K T B,k B M M,k B I R,k E O Q,k L I O,k G D B,k J A I,k J B I,k E O B,k E R I,k G A E,k K T G,k K T M,k I M A,k M M I,k I M E,k F S K,k J B D,k E O F,k J B T,k B L T,k M M J,k K B L,k K B M,k B A I,k F E O,k D L L,k K K I,k A B K,k I O R,k F M L,k I G F,k L E E,k E Q R]), ([N E J M,P D I L,P O S T,P R S T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k M M F,k D J D,k D Q M,k D I M,k A A L,k D Q F,k L J A,k A A Q,k D J F,k D J K,k M M A,k M L L,k D I R,k F D S,k A Q T,k A R B,k D K R,k A I F,k D J O,k D A G,k E D O,k E K J,k A K B,k A E O,k E K O,k M D R,k A L I,k B K T,k D K D,k F S O,k A F T,k E R I,k B L E,k G S G,k E F D,k B Q S,k M M G,k G B J,k G E L,k G S R,k L I I,k L I K,k A Q I,k J I S,k I M A,k J D O,k E S E,k M M K,k B D A,k F S M,k L T F,k K J O,k F E O,k L E G,k K J T,k E O R,k J B D]),
  ([P G J K,P F G I,P O S T,P M O Q,N F G M,N I L M,P R S T],[k A A B,k A A J,k A A M,k A A O,k M G E,k B L A,k A A L,k D Q F,k B K T,k G E Q,k G F E,k L T B,k E R D]), ([P F G I,P D I L,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k M M L,k B Q A,k D I M,k A A L,k D Q F,k L J A,k A A Q,k D J I,k D J J,k F D S,k A Q T,k G E Q,k G E S,k D K L,k K T A,k F A Q,k F A T,k I I F,k E K Q,k G E L,k L I D,k B K T,k A I B,k I M G,k G A Q,k G D B,k J D L,k F A L,k F A M,k F F E,k A G S,k I A S,k K K A,k I L A,k E S B,k M M M,k B D F,k E K K,k D M K,k K S S,k I B A,k E O K,k I M B,k J B O]),
  ([N F J K,P D I L,P R S T,P O S T],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k M E J,k M L J,k M M L,k M M O,k A A L,k A S E,k D M K,k E I D,k E I E,k E I F,k E I G,k L J A,k D J I,k D J J,k E Q K,k A S D,k I B A,k K S E,k K S S,k K T L,k M K I,k F G D,k E O K,k G E L,k G O M,k L I D,k J K Q,k D K D,k G A Q,k K S I,k I A S,k K T T,k I M F,k J D E,k K K J,k I R L,k F T E,k I L T,k L E E,k E Q R]), ([P L Q R,P G K R,N F G I,P R S T,P F J K,N A B D,P J K O],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k B Q I,k E G D,k G E L,k G O M,k G S R,k A A Q,k D J E,k D J I,k D I M,k B Q G,k G F J,k J I S,k F D S,k B D F,k A Q I,k B M M,k J E D,k J E J,k K B L,k D K Q,k D J S,k M M J]),
  ([P J K O,N J M O,N F G I,P R S T,P F J K,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k D A Q,k G R D,k M L B,k E G D,k D I M,k K S S,k D Q F,k D E S,k D J I,k F F F,k F B K,k G F G,k E R J,k M M R,k K T L,k M K J,k D Q A,k I T S,k J E R,k I B R,k I D S,k G B D,k G B M,k F F O]), ([N G K O,P A D G,P O S T,P R S T,P G K Q,P G K M,P B D G,P E J O],[k A A E,k A A G,k A A J,k A A M,k A A O,k M L J,k B L K,k A A L,k D Q F,k D J I,k G F E,k J B B,k E R G,k F M O,k I D A,k I I A,k I K S,k L G I,k F S L,k F L L,k F F R]),
  ([P B D G,P D K M,P K O R,P F J K,P D G L,P R S T,N L Q R,P O S T,P G K M,P E J O,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k B I T,k B I F,k B Q A,k B L K,k D J D,k F E A,k K S Q,k K T R,k A A L,k D Q F,k L J A,k A A Q,k D J I,k B I K,k F T I,k B O T,k D I R,k G A A,k G F E,k D K L,k J B S,k K T M,k A L I,k F T A,k M D R,k E I Q,k D K D,k D L R,k E R I,k A F Q,k M M T,k K L B,k F O E,k G D G,k I I B,k L G B,k K B M,k F S L,k E S M,k F F E,k F F R,k G B A,k F M S,k E R K,k K B D,k L I F,k F D D]), ([N L Q R,P D G L,P R S T,P F J K,P O S T,N J K O,N F G I,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k B Q A,k B B B,k E G D,k E Q A,k D J D,k F E S,k K S Q,k D Q F,k A A Q,k D J I,k B O T,k B B A,k K T O,k D I R,k K T R,k F B G,k L F E,k D K L,k D Q D,k E O F,k M D R,k E Q F,k G F E,k A D S,k J D F,k E R D,k I B R,k M O A,k A B D,k D J R,k I B A,k D L D,k D M J,k I B T,k G D M,k E S J,k E S M,k E S O,k G E D,k J A B,k L F S,k I O D,k L G I,k G D R,k G E M,k G B E,k F A A])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N B D G,N D L Q,P F J K,P R S T,P O S T,P M O Q,N F G I,P K O Q,P L M T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k M E J,k M L J,k B Q A,k K A R,k B B B,k D R M,k E G D,k D J D,k A A Q,k D J F,k D J T,k B O T,k B B A,k G L D,k I B A,k D I R,k D K L,k J K L,k B I R,k D M J,k M D R,k G D B,k G D M,k E R G,k E R I,k E S O,k J J B,k J K F,k E Q E,k E Q F,k K T D,k L D R,k E L E,k M D L]), ([N G K O,P E J K,P G I L,N G L Q,P I J O,P O S T,N K M O,N D L Q,P R S T,N G L R,N F G Q,N K Q R,N I L M,N D G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M E J,k M K G,k D L T,k D R R,k E E O,k E E Q,k E E R,k F G F,k A A L,k D Q F,k L J A,k A A Q,k D J G,k D J I,k K S S,k M M T,k G E Q,k I Q M,k E I E,k D K S,k E O D,k E O F,k M O B,k K S J,k K T I,k M M I,k G E L,k M F K,k J J F,k E J A,k I M R,k E L R,k L D J,k D L E,k K K G,k F L B,k I I S]),
  ([N I K M,N K M O,P D E J,N B L Q,P K M Q,P I J O,N K Q R,P B D I,P B E I],[k A A K,k E B K,k E F F,k A F O,k I M E,k I M I,k K T I,k J D F,k E O F]), ([P E J K,P M O R,P O S T,P D I L,P R S T,P M O Q,N J K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M K G,k M M L,k M M O,k M M Q,k B Q A,k D J D,k I A T,k F E S,k A A L,k A A Q,k D J G,k D J I,k B B B,k E Q A,k E Q K,k B O T,k D I R,k F E O,k D K L,k G I I,k I Q M,k E R A,k B I R,k M D R,k D K O,k M O B,k G D B,k D G F,k G E L,k G M D,k G O M,k L I D,k E R I,k D G E,k I M J,k M O D,k G M F,k F T I,k F T S,k I M A,k A L I,k I R T,k D K D,k K K K,k G A Q,k M O E,k K K F,k A Q F,k I A S,k M F K,k I T S,k K L E,k M O F,k F E G,k I M B,k K K G,k I O R,k A M B,k F T E,k E Q M,k L E B]),
  ([N J M O,P D I L,P R S T,P O S T],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k M M O,k M M Q,k D J D,k D I M,k F F I,k A A L,k A A Q,k E Q A,k M M S,k D I R,k F F F,k D K L,k M D R,k M O G,k B A I,k D M T,k E M O,k M D S,k M K J,k E O F,k A D I,k K E I,k G D J,k F S K,k M K K,k I G L]), ([P D I L,P O S T,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k M M L,k M M O,k M O I,k B Q A,k D I M,k F E A,k A A L,k L J A,k A A Q,k D J I,k B B B,k E O T,k G Q F,k M L L,k B O T,k F D S,k A Q T,k D K L,k J E E,k B B A,k D G Q,k B A D,k D K M,k A Q I,k A Q K,k J Q B,k F E L,k G I Q,k I Q M,k G O M,k A Q J,k K T M,k K T Q,k D Q B,k E Q E,k A D R,k I E Q,k G D S,k I B R,k A G D,k I O E,k D M R,k G B I,k G B L,k I O J,k G B O,k D D M,k F L R,k J Q S,k A B I,k E L J,k E R Q,k I F D,k I D B,k K K Q,k D M J,k E S R,k G D M]),
  ([P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M E J,k M L J,k M O J,k D J D,k A A L,k D Q F,k L J A,k D J I,k D J J,k A O R,k M L I,k D I R,k I Q S,k I R A,k J D A,k J D B,k J I R,k E O D,k E O F,k E O K,k M M B,k K S S,k M D R,k M D S]), ([N J K M,N K L T,P R S T,N J M R,N E J K],[k B A D,k E M L,k E O B,k L I A]),
  ([P F J K,N A B D,N E J K,P F K Q,N B L Q,P J K Q,P R S T,N D L Q,N G L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A S B,k I M M,k M O K,k J K A,k K D M,k K S L,k D J E,k D J F,k D J K,k A A L,k L J B,k D J O,k A Q I,k A I F,k A R E,k G F L,k G F R,k G F S,k J I S,k I L S,k J D O,k B D F,k K R L,k A K D,k E S E,k K J O,k K K D,k K Q L,k K F Q,k F S M,k I A S,k E M R,k E O T,k E Q A,k D E S,k K R E,k K M I,k B L T,k B A I,k J B D,k E O F,k E O Q,k L A A,k K T B,k E A O,k K F E,k M O L,k K B B,k K E R,k K Q F,k L G J]), ([N A B D,N B L Q,P R S T,N D L Q,P J K Q,P L S T,P L M T,N E J K,P F K Q,N G L Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k M O K,k M O M,k J K Q,k K S L,k D J J,k A A L,k L J B,k D M K,k E I D,k E I E,k E I G,k D K D,k I B A,k K S E,k K S S,k K T L,k F G D,k E O K,k F S K,k B A Q,k J D B,k A E B,k G A Q,k K S B,k K S I,k A D T,k I A S,k I E L,k K T T,k E S B,k I M F,k I M B,k J D E,k J B O,k K K J,k K K A,k I R M,k F Q F,k F T E,k I L T,k L E E,k E Q R]),
  ([P F G L,N M Q R,N E J K,N D L Q,P M O Q,N A L Q,N F G I,P A B D,P F J M,N I Q R,P F J R,N F J K,P R S T],[k A A A,k A A D,k A A G,k A A O,k E Q R,k B G K,k E B S,k E G D,k D M K,k D T A,k K T T,k F G M,k F Q R,k D R E,k K R L,k J K B,k J O A,k J M I,k E O A,k I F Q,k I F O,k M K Q,k D R M]), ([P D G I,P G I Q,P A B D,N A L Q,N F G I,P E J M,N E J K,N D L Q,P M O Q,P B E F,P I M Q],[k A M E,k M K Q,k A M D,k I F Q]),
  ([N I L T,N F G I,P A B D,P R S T,N A L Q,P D E J,N F J K,N E J K,N D L Q,P M O Q,P F J M,N G L Q,P J K Q,P L M T],[k A A A,k A A D,k A A G,k A A O,k B T F,k E Q D,k L E E,k D T A,k E I G,k K S I,k L D K,k E Q R,k B M F,k I A S,k E J E,k K T T,k M O Q,k K D K,k K D O,k E O A,k I R D,k I S G,k M O R,k D R M,k I R L,k F I R,k I F O,k I G R,k K R L,k I B I,k J M I,k D R E]), ([P B D F,N J M Q,P R S T,P D E J,P A B D,P I L T,P F J Q,P L M T,P G O Q,N F G Q,P J K Q,P M O Q,P J K O],[k A A A,k A A G,k A A I,k A A M,k M B A,k G T K,k K S L,k K S S,k E A L,k E D L,k D E K,k A E Q,k M I G,k F J O,k B S T,k D F F,k I S R,k I A S,k E O A]),
  ([N F G I,N F J K,N D L Q,N E J K,P A B D,P R S T,P F J Q,N G L Q,P L M T,P M O Q,P D E J,P J K Q,P F J M,N A L Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M L B,k M O S,k B E O,k E B S,k E G D,k I A T,k E Q K,k K S L,k D I M,k A I O,k D M K,k D T A,k E I E,k E I G,k B E Q,k B K G,k K O L,k A I E,k J I S,k K S S,k B K E,k B O O,k G G S,k E O K,k F Q R,k K D O,k M O T,k D R D,k D R E,k L J T,k J F J,k J G D,k D F F,k F I R,k I A S,k D R M,k E O A,k K T T,k M K T,k J K G,k J L B,k E K G]), ([N F J K,P M O Q,P A B D,N A L Q,N D L Q,N E J K,P F J Q,N G L Q,P L M T,P R S T,P D E J,P J K Q,P F J M],[k A A A,k A A G,k A A M,k A A O,k M Q A,k I A T,k A A L,k A I O,k D T A,k E I E,k E I G,k A I G,k I I F,k K S S,k B Q O,k A I F,k I F Q,k E O K,k F G L,k L J S,k D R E,k I S T,k F J O,k L D K,k L E E,k E J E,k J O A])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P F J K,P A B D,P R S T,N E J K,P J K Q,N D L Q,N G L Q],[k A A G,k A A J,k A A K,k A A M,k A A O,k M L J,k J K A,k K D M,k A A L,k D Q F,k D I T,k A I G,k G F S,k J I S,k A I F,k K R L,k F G M,k K F Q,k D R G,k B A K,k E M R,k K F S,k B A J,k L G L,k E O F,k B A R,k B A F]), ([N L Q R,N E J K,P R S T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M K J,k D I M,k F A Q,k K T L,k A A L,k D Q F,k D I S,k E M R,k G E Q,k L G K,k E Q A,k K S S,k K T O,k B A I,k E O F]),
  ([P F J K,P A B D,P R S T,N E J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k M L J,k A S B,k M Q E,k D I M,k A A L,k G O M,k G S R,k L I I,k D I S,k A R E,k M Q D,k G R A,k B D F,k D O A,k E M O,k A D I,k L I B,k M D E,k K Q L,k F Q R]), ([P A B D,N E J K,P R S T,P D E J],[k A A A,k A A G,k A A I,k A A O,k M L J,k M Q E,k M Q F,k L J B,k F S K,k G O M,k G S R,k L I D,k E I D,k E I F,k K S E,k M L L,k B Q L,k F G D,k E I M,k I A A,k M Q B,k E J D]),
  ([P J K Q,N E J K,P R S T,N A B D],[k A A A,k A A G,k A A O,k M Q E,k G T K,k A S A,k G E L,k G O M,k G S R,k L I D,k L I K,k E J J,k M O O]), ([N E J K,P D E J,P R S T],[k A A G,k A A K,k A A O,k M O K,k M Q G,k D I M,k M Q I,k D I S,k E I F,k E M O,k M D R]),
  ([N L M Q,N B L Q,N K Q R,N A B D,N G L M,P D E J,N F G I,P K O Q,N I L M],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A O,k K K F,k K S K,k B B B,k E G D,k E Q A,k F B F,k F D B,k A A Q,k D J E,k D I M,k E Q F,k B B A,k K S J,k D K L,k G F E,k K K B,k E O E,k E R I,k E S O,k J B B,k G D M,k I M A,k D M J,k I B A]), ([N B D G,P K M Q,N D L Q,P M O Q,N K Q R,N F G I,N A B D],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A M,k A A O,k D J R,k D J T,k B Q A,k B B B,k E G D,k E Q K,k A A Q,k J K K,k B O T,k B B A,k I B A,k D K L,k B I R,k D M J,k G D B,k G D M,k E R D,k E S O,k K T D,k J K F,k E Q E]),
  ([N B L Q,N J M R,P D E J,P R S T,P M O Q,P M O R,N A B D,P G I Q,P G J Q,N D L Q,N F G I,N G L M,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k M Q J,k E Q J,k E G D,k E Q A,k I A T,k A A Q,k D J G,k G I R,k I Q M,k J J J,k B I G,k F D R,k D K L,k G I I,k L I B,k M D T,k B L F,k B K T,k A Q I,k D K O,k G D B,k J E D,k E R I,k F E O,k F E S,k M Q K,k M F K,k M Q L,k F T I,k I L T,k I M A,k A L I,k I O R,k D K D,k K K G,k M O F,k D D R,k K K K,k L I A,k I R T,k E O B]), ([P F G L,N F G I,N D L Q,N A L Q,P R S T,P M O Q,P M O R,N A B D,P G J Q,P D E J,P F J M,P I J M,P L M T],[k A A B,k A A D,k A A G,k A A J,k B B K,k B B Q,k M Q J,k D O E,k E G D,k E Q D,k D J E,k F R K,k G F S,k J I S,k K Q D,k K R L,k L T L,k K F R,k L D K,k L E E,k E Q R,k M Q M,k A B G,k G E L,k A B I,k J O L,k I D E,k D O D]),
  ([P B D G,N F G I,P D E J,P R S T,P M O Q,P M O R,N A B D,N J M R,P G J Q,N D L Q,N F G L,P L M T],[k A A B,k A A G,k A A I,k A A O,k M Q J,k E Q K,k G I R,k I Q M,k J R K,k L I B,k F T S,k M D T,k B G B,k E R K,k E R R,k B D L,k B S T,k G E L,k E R I,k M Q M,k B J I,k E Q R,k I O R,k L E E,k F T E]), ([N F G I,N A L Q,P D E J,P R S T,P L M T,P M O Q,N A B D,P M O R,P G J Q,N J Q R,P F J M,N D L Q,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A O,k M Q J,k M Q O,k B Q A,k E G D,k I A T,k E Q K,k A A Q,k G I R,k I Q M,k K B A,k B O T,k F D R,k D K L,k L I B,k M D T,k A Q I,k E R R,k K D O,k J E D,k G E L,k D B Q,k F E O,k M Q Q,k A B D,k D J R,k I B A,k M Q L,k D L D,k G L D,k D M J,k M F K,k G D M,k K S K,k E S O,k E Q F,k I M Q]),
  ([P F G I,P M O Q,P D E J,P R S T,N J K Q,N D L Q,P L M T,P G J M,P B E F],[k A A B,k A A G,k A A M,k A A O,k M Q J,k D A J,k A A L,k G I R,k I R A,k A Q T,k G B Q,k G B R,k I I F,k L I B,k E K L,k E K R,k F A Q,k K J Q,k G A Q,k F A K,k B K T,k G E L,k F A M,k L T B,k G D B,k I M E,k I A S,k E R D,k E O A,k K T D,k I S M]), ([N J M O,P L M T,P D E J,N D L Q,N A B D,P R S T,N J K Q],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M O K,k M Q J,k D A J,k D A K,k F A G,k A A Q,k D J E,k D J F,k D J L,k D I M,k F F I,k A A L,k E I M,k D I T,k G I R,k I Q M,k D K L,k F D S,k F F F,k A Q T,k L I B,k M D T,k A Q I,k E K R,k E K S,k D B K,k J D O,k J E D,k B K T,k M Q S,k D B J,k E S E,k F E S,k G D B,k E Q A,k E L B,k E R I,k M Q R,k J J B,k F S K,k J O M,k J O R,k K L B,k K T O,k L F E,k K A O,k D K A,k E O F,k E L E,k J B B,k F T K,k I M S,k M F K,k G E M,k E O O]),
  ([P J M O,N G L Q,P D E J,P R S T,N F G Q,N A B D,N J K Q,N D L O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M L L,k M O K,k M Q J,k J E E,k D A J,k A A Q,k D J E,k D J F,k D J K,k D I M,k A A L,k D A G,k D I T,k L J B,k G I R,k I R A,k J E D,k D K R,k D I S,k A I F,k A Q T,k A R B,k J D O,k M M G,k L I B,k M M A,k F E O,k E K O,k B B A,k E S E,k G E L,k L I I,k L I K,k L E G,k A K A,k D J O,k B K T,k A K L,k E O R,k D J S,k F S O,k D K D,k E R I,k M M K,k I M A,k F S M,k J B D,k K J T]), ([N D L Q,N J K Q,P R S T,N A B D,P D E J],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M Q J,k D A J,k A A Q,k D J E,k D I M,k A A L,k I Q M,k D K L,k F D S,k A Q T,k J I S,k M D T,k A Q I,k E K R,k J E D,k M R A,k B K T,k F E S,k M Q T,k G D B,k L F T,k L I D,k E R J,k F A Q,k K L B,k J O Q,k G B R,k J B B,k E Q A,k E O F,k K T O])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N K O S,N M Q R,P D E J,P B D L,P R S T,N K M R,N G L Q,N L Q R],[k A A G,k A A K,k M O K,k M Q J,k D I M,k F D M,k F F A,k L J B,k D I S,k M I F,k G J A,k M F F,k F E J,k G I S,k I T S,k F G D,k G B D]), ([N L M Q,P D G K,N A B D,P G K Q,P F G L,P R S T,N I K R,P G I K,P G I M],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k D D F,k F D B,k F F R,k A A Q,k A A L,k D D E,k G E M,k D K L,k A R B,k L S G,k I M S,k B B A,k G D M,k I B A,k D M J]),
  ([P A E F,P D G K,P R S T,P L M Q,P G K M,P F G L,N A B D],[k A A E,k A A G,k A A M,k B L K,k A A L,k F Q K,k I B A,k I D B,k F T K,k I K S,k F L L,k I F A,k L G J,k F L R,k E R J,k I O F]), ([N I K O,N G L Q,P R S T,N A B D,N L Q R,P D E J],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k E R R,k M Q E,k B Q A,k A A Q,k D J E,k F D L,k F A Q,k K S Q,k A A L,k G I O,k B O T,k D K L,k K L B,k F B G,k A R B,k G E Q,k D D L,k A G G,k G D B,k B B A,k E O T,k E Q A,k E Q F,k E R I,k K T M,k K T O,k G D S,k K K Q,k E I Q,k E O F,k K B J,k J B B,k F F I,k K T S,k L F E,k E K G,k E R D,k M R E,k M R F,k D M J,k G D M,k E S J,k L S G,k K K G]),
  ([N G L Q,P B L Q,N L Q R,P R S T,P D E J,P B D L,N L Q S,N A B D],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E R R,k M O K,k M Q E,k M R G,k A A Q,k D J E,k F E A,k F A Q,k A A L,k D I T,k B R J,k K T R,k L A Q,k M I F,k D K L,k A R B,k G E Q,k F E S,k L G L,k D F J,k B B A,k J E D,k D F L,k I O J,k M R D,k F L R,k M J R,k A B I,k E S R,k I D B,k G D M,k D M J]), ([P K R S,N M Q R,P G L Q,N K M O,N F I K,P F I L,P G I K,N I K O,P D G L,P G I M,P F J K,P R S T],[k A A A,k A A B,k A A M,k E S J,k K S Q,k B J A,k L G D,k L K M,k M J K,k L G J]),
  ([P I K R,P D I K,P R S T,N A B D,P D G L,P G L Q,P G I K,N D Q R],[k A A D,k A A G,k J Q M,k A L J,k D L R,k A L I,k I F B,k D K D,k F L R,k I O G]), ([N F I K,P G I K,P R S T,P B G L,P G L Q,N K M O,P F I L,N I K O,P D G L,P G I M,P F J K,N I K R,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A M,k E S R,k E S O,k K S Q,k M R J,k L G D,k G E M,k F L E,k I O D,k D L D]),
  ([N J K Q,N A B D,P R S T,P D E J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M Q J,k M R B,k B Q A,k D A K,k D J D,k A A Q,k F E A,k A A L,k E I F,k G I R,k I Q M,k G O M,k B O T,k D J B,k D K L,k A Q T,k A R B,k L I B,k E T B,k F A Q,k E K L,k B B A,k D O T,k G B R,k I B R,k E O T,k E Q A,k A F I,k A G B,k G B K,k K T M,k K T O,k A G A,k G B O,k E I Q,k E O F,k M R I,k J Q S,k G D G,k K B L,k K B M,k F E S,k F F I,k K T R,k K T S,k L F E,k E Q F,k J B S,k E Q M,k J D F,k M R K,k M R L,k G D M,k D M J,k I B A,k F T A,k F T I,k G A B,k I M T,k D L R,k A L I,k G E M,k I F B,k D K D,k F F R,k F L R,k A F Q,k F M S,k I O I,k E R M,k K B D,k L I G,k F D G]), ([P F I K,P G I K,P R S T,P G L Q,N A B D,P D E J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R M,k B I F,k B Q A,k G S R,k D J E,k K S Q,k A A L,k D I T,k I Q M,k J L L,k K S L,k B O T,k A R B,k G E O,k G F O,k G O O,k G G G,k B B A,k E O T,k E Q A,k F F R,k D M J,k K T M,k K T O,k M L S,k I B A,k E I Q,k E O F,k F T A,k F T I,k F T Q,k F T T,k G A B,k D L R,k A L I,k E R M,k K B D,k K B M,k I F B,k D K D,k L I G,k I S M,k F F I,k F L R,k F D G,k A F Q,k L F E,k I O I,k J D F]),
  ([N I K R,P G L Q,P R S T,N A B D,P D E J],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M Q J,k M R M,k B Q A,k D J D,k G S R,k A A Q,k D J E,k B K A,k K S Q,k A A L,k I Q M,k J L L,k B O T,k D J B,k E T B,k K T L,k D K L,k G E T,k G O O,k G M E,k E I G,k A G G,k E O T,k E Q I,k K T M,k G D S,k M R O,k E I Q,k E S R,k D E S,k L A Q,k K B R,k F F I,k K T S,k L F E,k E K G,k M R J]), ([P G L Q,N A B D,P R S T,P D E J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M Q J,k M R M,k M R Q,k D J D,k G S R,k D J E,k F E A,k B K A,k A A L,k I Q M,k D J B,k K T L,k G E T,k G F O,k G M E,k E I G,k E Q A,k L A R,k K T O,k D Q A,k E O F,k I E T,k G B O,k J Q S,k K B L,k F E S,k K T R,k E Q F,k J B S,k M R K]),
  ([N A B D,P D E J,P R S T],[k A A G,k A A J,k A A M,k A A O,k M Q J,k M R M,k M R R,k D J D,k A A Q,k A A L,k J J J,k D J B,k D K L,k G O M,k E R R,k I J F,k A G B,k G B K,k A G A,k M R I]), ([N K O R,N I K R,P A B D,N G L Q,N L Q R,P R S T],[k A A K,k D E T,k F B L,k D E S,k M K E,k E S R]),
  ([N F I K,P G I K,P D G I,P F G L,P R S T,N I K R,P G I M,N K M O],[k L S G,k E S J,k G K Q]), ([P G I K,N L Q R,P D E J,N G L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k E R R,k K K Q,k M R S,k B Q A,k E T B,k K S Q,k A A L,k A I O,k M R T,k B O T,k F B G,k A Q T,k A R B,k A I G,k G E O,k G F L,k G F S,k K L B,k G F E,k A S O,k B B A,k A I F,k G G R,k E O T,k E Q A,k E Q D,k L T L,k B D S,k A J F,k F G M,k K T M,k K T O,k L D K,k E S E,k D R D,k E I Q,k E O F,k K B J,k J B B,k F F I,k F I J,k K T S,k L F E,k D R M,k M E Q,k E K G,k E R D,k M S A,k K L A,k G G G,k D S T,k I J F,k F K K,k I G T,k L B K,k L G D,k F S L,k E I B,k E M B,k F B O,k F K D,k I T R,k J O J,k F D G,k L I G])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N L Q R,N G L Q,P D E J,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k E R R,k M O K,k M Q E,k M R S,k M S B,k D I M,k E T B,k F A Q,k K T L,k A A L,k A I O,k D I T,k D I S,k F D S,k E I G,k G E Q,k G F S,k E Q F,k E Q I,k L T L,k K T R,k L D S,k F E S,k J E D,k K B G,k F K G,k K K R,k I J F,k L B S,k M F I,k E Q S]), ([N B E F,N A D G,N D L Q,P K M Q,N E K M,P I K M,N G I O,N F G I],[k A A G,k A A J,k A A K,k A A M,k A A O,k J K T,k D S S,k D I M,k D K L,k D Q F,k D T D,k D I O,k I Q B,k K B I,k F F E,k K T D,k E A D,k E R D,k I B M,k J K K]),
  ([N F G I,P F G L,N D L Q,N G I O,N A L Q,P R S T,P D E J,N I L M,N G I K],[k A A G,k A A K,k A A M,k A A O,k B B K,k B B Q,k E B T,k E G E,k E Q Q,k M Q J,k M R S,k E Q E,k E Q F,k A I O,k B T G,k I A L,k A J Q,k I O R,k F G M,k G F S,k J I S,k A Q I,k F I G,k K R L,k L T L,k J E D,k D S B,k L E E,k F E O,k F E S,k E Q R,k J L A,k K S K,k K G A,k A M D,k I G F,k M F K,k D R J,k I F Q,k J J M,k J K E,k I I R,k M S E,k F K R,k I I Q,k D K R,k E J F,k J E E,k K T D,k F F E]), ([P B E F,N G K M,P D E J,N B D F,N B L Q,P D F K,P I K R,P R S T,N A L Q,P F G I],[k A A A,k A A B,k A A G,k A A M,k A A O,k A E E,k M Q J,k M R S,k B Q M,k B Q A,k A A L,k G I R,k I R A,k B O T,k G D A,k I I F,k I M J,k K O S,k F J I,k F J O,k I F Q,k I Q B,k L D K,k L D S,k L E E,k E R F,k E J E,k E R J,k L I A,k J O A,k J O E,k D R F,k I R T,k K F R,k E O B]),
  ([P F G L,N G I K,N A L Q,P I K Q,P R S T,N B L Q,P I K R,N I L M,N D L Q,P D E J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k B Q J,k I A I,k D I M,k A A L,k A I O,k L J B,k I O R,k J J J,k B Q S,k F D S,k A Q T,k A I G,k G F S,k J I S,k F B D,k A Q I,k E K R,k A I F,k K R L,k J E D,k B K T,k F G M,k F E O,k F E S,k G F E,k B S F,k K G A,k E R I,k J K I,k D R J,k J J B,k M S F,k A Q R,k G E Q,k A Q Q,k K J T,k L T B,k D T L,k E L E,k M S G,k A G J,k D K L,k D T D,k I B F,k K B J,k I G K,k D T S,k F F E,k I S M,k K T D]), ([P F G I,P E J M,P D E J,N A L Q,P I K Q,P M O Q,P A B E,N E G K,N I L M,P R S T,P K O Q,P E F I],[k A A M,k A A O,k M Q J,k A Q Q,k A A L,k A I O,k A T A,k G E Q,k K J T,k L T B,k D T L,k E L E,k I B F,k K T D,k I G K,k I S M]),
  ([N B E F,N G I K,N A L Q,N D L Q,P D E J,N I L M,P R S T,P I K Q,N F G L,N G L O,N G L R],[k A A A,k A A B,k A A G,k A A O,k M O K,k M Q J,k E D E,k E R O,k K B A,k I A I,k A G J,k A I O,k D K L,k D T A,k D T B,k D T D,k L J B,k A J Q,k I O R,k A Q I,k D S T,k A I E,k K B L,k B G B,k K B M,k J D Q,k F E O,k B D L,k D T S,k F F E,k E T G,k E R I,k J K I,k J J B,k M S J,k E Q E,k E Q F,k E Q J,k K S K,k M F K,k J J M,k M S E,k F M L,k I G F,k L E E,k E Q R]), ([P G K M,N F G L,N A L Q,P D E J,P R S T,N G L O,P B E F,N D L Q,N F K O,N I L M,P B F G,N G I K],[k A A B,k A A G,k A A K,k A A O,k M O K,k M Q J,k M R S,k E G G,k E R O,k D I M,k L J B,k I O R,k I Q M,k J J J,k A Q T,k A Q I,k E T R,k M D T,k E K L,k L T B,k B B O,k F I G,k E Q F,k A E M,k K S K,k D R J,k M F K,k J K E,k J K K,k I I K,k I I M,k E J F,k K K K,k F F E,k M F R,k F M L,k I G F,k L E E,k E Q R]),
  ([N F G I,N F G L,N A L Q,P D E J,N D L O,P R S T,N G L O,N G K M,N G I K],[k A A B,k A A G,k A A I,k A A M,k M O K,k M Q J,k M R S,k B B I,k E Q E,k E Q G,k E Q K,k L J B,k I O R,k I R A,k E R D,k I A I,k F I G,k J E M,k K T D,k E R I,k D R Q,k F F E,k A M M,k I G G,k M F R,k I I R,k F J O,k I F Q,k L E E,k A M D,k E Q R]), ([N G I K,P I K R,P D E J,P R S T,N I L M,P I K Q,N G L Q],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M S D,k D I M,k A A L,k A I O,k L J B,k I Q M,k J R K,k D G F,k F S K,k G E L,k G O M,k F D S,k A I G,k B G B,k D G E,k M S I,k A Q I,k B M M,k A I F,k G M F,k B D L,k E A J,k J E D,k M S K,k F E O,k K D S,k M S L,k B D Q,k M S M,k B D O,k F G L,k D R I,k M S G]),
  ([P I K R,P D F I,P D E J,P R S T,P I K Q,N G L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M S D,k B Q M,k I A I,k D I M,k A A L,k A I O,k L J B,k I Q M,k F S K,k G O M,k L I D,k F D S,k J I S,k J J J,k A Q I,k J E D,k F E O,k M B O,k M S O,k I G Q,k J K F,k K K I,k M B M,k I B I,k D R M,k L D K,k F I R,k I F O,k E J E,k K R L,k J M I,k J M L,k D R G,k J B S,k K F S,k E O F]), ([N F G I,P K R S,N G L R,P D E J,P R S T,N A L Q,P D F I,P I K Q,N D L Q,N I K R],[k A A B,k A A D,k A A K,k A A O,k M Q J,k M R S,k J J R,k B S M,k E Q I,k E Q D,k D E S,k I Q M,k B B E,k I G Q,k J K F,k D E T,k M B M,k E R I,k I B I,k D L R,k D R M,k L D K,k I G G,k F I R,k E J E,k K R E,k B M A,k J M B,k J B B,k D R G,k E O F,k K F F]),
  ([P D I K,P B E G,P E G I,P F G I,N A L Q,P I K Q,P A B D],[k A A M,k A A O,k I G K,k F J J,k A A L,k I B F,k I I F,k D K L]), ([N F I K,N G L Q,P D E J,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M S D,k D I M,k A A L,k A I O,k L J B,k G I R,k I O O,k I Q M,k I R A,k D G F,k F S K,k G O M,k I A M,k L I D,k F D S,k A Q T,k A I G,k L I B,k A I I,k D G E,k J J J,k A Q I,k E K R,k A I F,k E S O,k G M F,k E K L,k J E D,k B K T,k J J F,k M S Q,k F E O,k F E S,k G F E,k E G Q,k E M B,k K A E,k M B O,k B S K,k E R I,k M S R,k J J B,k M E K,k A Q Q,k B B G,k B D E,k F G L,k G E Q,k K K L,k B J M,k L T B,k D T L,k A T J,k E L F,k M S S,k A S T,k L I A,k D S E,k J B S,k E M G,k F J O,k E O F,k B R E,k K F F,k L D K,k D R G,k E J E,k J M R]),
  ([P I K Q,N G L Q,P A B D,P F I K,N D L Q],[k A A D,k A A J,k A A M,k A A O,k K D J,k J J R,k A A L,k D Q F,k A R B,k A I G,k B B A,k A I F,k D R D,k F G M]), ([P B D F,P E J O,P D E J,N G L Q,P K O Q,P A B D],[k A A A,k A A B,k A A J,k A A M,k A A O,k A E F,k K S S,k A A L,k B A I,k A I G,k J R K,k A I F,k B G B,k F G M,k F I D,k K D S,k J A J])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N G K M,P E I M,P A B D,N A L Q,P B E F,P G K Q,P M O Q,N D L Q,P D F I,P F I M],[k A A A,k A A B,k A A M,k A A O,k I S A,k G J L,k A A L,k A M M,k I G G,k A R L,k G D D,k A M L,k I B B,k E R D,k I F R,k D K O,k J L D,k I K G]), ([N F G L,P D F I,N I K Q,P R S T,N D L Q,N I Q R,N K Q R,P A B D,P D G L,N A L Q,N F K M,P K M Q,N G L Q,N E F I,P F J M],[k A A A,k A A B,k A A D,k A A G,k A A K,k M O K,k E F I,k E S O,k E R R,k B G E,k K D O,k G J L,k K S O,k I A Q,k L J B,k B G D,k D S T,k D D E,k E O A,k B G B,k A Q F,k M K D,k B D L,k F F E,k F F I,k E R I,k K T J,k E G S,k J J S,k E M F,k M T D,k J K K,k A L K,k D R M,k F I R,k I F O,k K R L,k M I S,k J M G]),
  ([N D G K,N E F I,N G L T,P R S T,P D F I,P G O R,N A L Q,P D E J,P E J O,P E I K,P B E I,P G I K],[k A A G,k M R S,k J B B,k I I L,k K R L,k B J D,k I F O,k B K O,k J M G,k K Q K,k E I B]), ([N G L Q,P D E J,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M S D,k M S T,k B Q A,k D I M,k A A L,k A I O,k L J B,k G I R,k I Q M,k F S K,k G O M,k I A M,k L I D,k B O T,k F D S,k A Q T,k A R B,k L I B,k M T A,k G G G,k A Q I,k A S O,k E K R,k B B A,k B S O,k E F I,k E M A,k F A K,k A Q O,k A Q R,k J D O,k J E D,k B K T,k D M J,k D S T,k E G K,k E G L,k B S L,k F J I,k D M R,k E S E,k F E O,k G F E,k K T G,k K T I,k M F M,k E R I,k E I Q,k E O F,k I A Q,k I G M,k M T B,k D R D,k A K O,k J K E,k M T E,k F K R,k F Q R,k D K O,k M T F,k A M M,k J K K,k J K L,k A M L,k E L E,k K B J,k I F R,k F F E,k F F I,k J L D,k K T J,k I K G,k E G S,k E M F,k J J S]),
  ([N G K M,P D G K,N A D G,N B D L,P R S T,P D G L,P A B D,P G L Q,P F J M,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M O K,k A O E,k B Q A,k D J D,k G M D,k D I M,k F E A,k K S Q,k A A L,k D Q F,k D I T,k G M I,k B O T,k D J B,k E M E,k F D S,k B L M,k A Q T,k A R B,k G F O,k G M E,k B M L,k G F I,k A S O,k B B A,k G G D,k E R D,k E R F,k E S E,k L F E,k L F I,k F E F,k F F I,k K B J,k K B M,k M J Q,k B L T,k J Q S,k G G G,k G L O,k F Q D,k D M J,k D S T,k I F J,k I B B,k K F O,k D K O,k E M B,k I J K]), ([P F I K,P G K M,P D G L,P G L Q,P D G I,P R S T,N K Q R,P D G K,N B D L,N A L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k A O E,k M D T,k M O K,k I G I,k B E O,k B Q A,k B L K,k B K A,k K S Q,k A A L,k D Q F,k G M I,k A D B,k D I T,k B O T,k A Q T,k A R B,k G E T,k G F E,k G G G,k I J M,k A S O,k B B A,k E A G,k B B F,k D L A,k D S T,k B I T,k I F I,k I B B,k K F O,k D K O,k I J K,k E M B,k G L O,k L G D,k L G L,k B L R,k M A G,k D D R]),
  ([N M O Q,N F I K,P R S T,P G L Q,P A B D],[k A A G,k A A K,k A A M,k M O K,k G S R,k D I M,k D I T,k E M E,k D G L,k F E E,k F F F,k D G Q,k M J Q]), ([P B E F,N F I K,P D E J,N A L Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k M Q J,k M R S,k M S T,k B E Q,k D J D,k D I M,k F E A,k K S Q,k A A L,k I Q M,k I R A,k A D O,k G S R,k M T K,k D J B,k F D S,k B L M,k A O E,k M D T,k A D Q,k E T B,k K T L,k G M E,k M E K,k A B T,k G M I,k A Q G,k I F M,k E I G,k K T B,k A D F,k I J G,k D M J,k E G O,k E G Q,k I F J,k K T R,k L A R,k K G B,k F E S,k D Q A,k D A Q,k J E R,k J S M,k I E A,k A D E,k G L Q,k I E D,k K D B]),
  ([N I K O,N F I K,P G L Q,N K M O,P G I M,P D G L,P R S T,N A L Q,P A B E,P D G I,P I K Q],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k E S L,k A O E,k M D T,k A D O,k E S I,k G M D,k B K A,k A A L,k D Q F,k K S S,k G M I,k A D B,k A D Q,k E M E,k E T B,k A D L,k A I G,k E I E,k I D Q,k D O O,k D T O,k G G R,k J L M,k D T J,k G O O,k I F F,k M R J,k K A D,k E S R]), ([P D G K,N A L Q,P D E J,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M T G,k D I M,k F E A,k K S Q,k A A L,k A I O,k D I T,k G I R,k I Q M,k I R A,k A D O,k B K A,k G S R,k D I S,k B L M,k L I B,k F I M,k I G I,k M D T,k A D Q,k A D L,k G E T,k I I D,k K T L,k M E K,k D R M,k I F M,k D O M,k A D M,k E I G,k K T M,k M L S,k D O S,k E I Q,k M T I,k M T J,k E S O,k M T K,k M T L,k G J E,k G L J,k D K L,k F F I,k K T S,k D O R,k M T M,k K T R,k F E S,k L G L,k K B G,k M F I,k B K O]),
  ([N A L Q,P D E J,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M T G,k M T O,k D J D,k D I M,k F E A,k A A L,k A I O,k I Q M,k A D O,k B K A,k G S R,k D J B,k D I S,k I Q A,k F I M,k I G I,k A D Q,k A D L,k G E T,k I I D,k K T L,k G M E,k D R M,k A B O,k A D M,k E I G,k A L K,k A L O,k D O S,k D M E,k D M F,k B B F,k K T R,k L A R,k M T L,k F E S,k K B G,k M F I,k B K O]), ([N B E F,P I K R,P R S T,P G I O,P I K Q,P D E J,N K R S],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M T G,k M T Q,k B J T,k D I M,k A A L,k A I O,k D K L,k L J B,k I Q M,k G S R,k D I S,k F D S,k A I G,k G E Q,k A O E,k F I M,k E M E,k B M L,k G M I,k D R M,k G G D,k E S E,k B K O,k M F I,k F E O,k F E S,k B S F,k B S I,k K T R,k G I A,k J Q O,k D T J,k F Q D,k A D A,k I F F,k I D G,k K A D,k D T O]),
  ([N J K O,P B E F,P A B D,P D G I,P I K M,P R S T,N F I K,N F G I,P G I O,N L Q R,P I K Q],[k A A G,k A A K,k A A M,k D I M,k F E S,k E T B,k F E Q,k K T R,k B S F,k B J G,k E G O,k J L O,k J A B,k G D O,k I J G,k G O O,k F K D,k F D Q]), ([P B E F,P G I O,P R S T,N F I K,P D E J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k M Q J,k M R S,k M S T,k B J T,k D I M,k K S Q,k A A L,k G I R,k I Q M,k I R A,k G S R,k M T K,k F D S,k B L M,k G B R,k G D G,k L I B,k F I M,k M D T,k K T L,k M E K,k E S O,k D R M,k A Q G,k E I G,k K T B,k F F I,k L F E,k E S J,k M T S,k D A Q,k J E R,k K B E,k A Q L,k G L Q,k G O O,k K S B,k F F R,k B T D]),
  ([P J K O,P G I R,P D E J,P R S T,N B E F],[k A A G,k A A K,k A A M,k A A O,k M O K,k M Q J,k M T G,k D I M,k A A L,k A I O,k D I T,k G J B,k G S R,k D I S,k G F A,k L G L,k M F I]), ([P G I O,N F I K,P D E J,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M S T,k M T T,k D I M,k K S Q,k A A L,k A I O,k L J B,k G I R,k I Q M,k I R A,k G S R,k M T K,k D T A,k F D S,k B L M,k L I B,k F I M,k E T B,k B M L,k M E K,k E S O,k D R M,k G G D,k K T B,k E S E,k F F I,k B K O,k K T S,k L F E,k O A A,k B K J,k F E O,k F E S,k B S F,k K T R,k J L O,k B J G,k G O O,k M R J,k E S R,k M T R])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N F I K,P D E J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k M Q J,k M R S,k M S T,k M T Q,k O A B,k E S I,k K S Q,k A A L,k A I O,k G I R,k I Q M,k I R A,k B K A,k G S R,k M T K,k B L M,k A I G,k L I B,k A O E,k F I M,k G E T,k E M E,k E T B,k K T L,k M E K,k E S O,k G M I,k D R M,k E I G,k K T B,k K B G,k F F I,k F E S,k K T S,k L F E,k K T R,k E Q M,k E S J,k E G O,k E Q F,k G G K,k G G R,k J A B,k J L M,k D T J,k G O O,k F D Q,k M R J,k F K D,k E S R,k I J G,k J Q M,k D K L,k F Q D,k A D A,k I F F,k I D G,k K A D,k D T O]), ([P I K R,N G Q R,P R S T,P F I K,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K F O,k J Q L,k G J L,k A A L,k D Q F,k F Q D,k G G J,k I F J,k D M J]),
  ([N K R S,P D E J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M T G,k O A D,k B Q A,k D I M,k K S Q,k A A L,k A I O,k D I T,k I Q M,k I R A,k B K A,k G S R,k B O T,k F D S,k B L M,k A Q T,k A R B,k A I G,k A O E,k F I M,k M D T,k G E T,k G G G,k G F I,k M E K,k A S O,k B B A,k A I F,k G M I,k D R M,k E Q A,k B B F,k E R J,k A J F,k D S T,k A J R,k M L S,k A L O,k F M I,k B J L,k O A E,k I B B,k G L I,k E M B,k D K O,k E I B,k I J K,k A G B,k F K G,k F K K,k I G T,k F K O,k J E E,k F S L,k J Q J,k F F I,k F F R,k L F E,k F K D,k E L E,k I T R,k J O J,k J Q Q,k L I G,k F D G]), ([P D E J,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k M O K,k M Q J,k M R S,k M T G,k O A D,k O A F,k B Q A,k K S Q,k A A L,k A I O,k D I T,k L J B,k G I Q,k G I R,k I Q M,k I R A,k B K A,k G S R,k B E O,k G Q Q,k B O T,k B L M,k L G D,k A Q T,k A R B,k A I G,k D D M,k L I B,k F I M,k M D T,k G E T,k G G G,k M E K,k F O E,k K O K,k A S O,k B B A,k G I G,k G M F,k D R M,k F K K,k E Q A,k E Q I,k K T M,k D S T,k B M O,k M L S,k A L O,k E I Q,k I B B,k J T A,k M T I,k D K O,k F F E,k B I T,k I J K,k G L J,k M A G]),
  ([P D G I,N K M O,P B E F,N B D L,P G L Q,N I K R,P R S T,P F J K,P L Q T,P G I K,N K Q R,P D I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A L Q,k B Q A,k G S R,k F G F,k A A L,k F O E,k B O T,k K T S,k A Q T,k G B Q,k I B B,k A S O,k E Q M,k D K O,k M A G,k I J K]), ([N K M O,P D I K,P R S T,P K R S,P F I K,N K Q R,P G L Q,N B D L,P F J K,P G I K,P D I L,N I K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k O A G,k G O A,k B R Q,k B Q A,k L F T,k K S Q,k A A L,k D Q F,k D J I,k B O T,k L G D,k A Q T,k A R B,k G G G,k B O E,k A S O,k B B A,k E G S,k B M I,k B O D,k D Q J,k D S T,k O A I,k D L R,k D R M,k F O E,k F I T,k F J E,k I Q L,k I Q O,k E L R,k E M A,k D R D,k J I K,k J F R,k L G J,k G S S,k L K J]),
  ([N B D L,P F I K,N L Q R,P K R S,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k G Q Q,k O A G,k B E O,k B Q A,k D J D,k D E S,k E B L,k E F J,k F A Q,k K S Q,k A A L,k D Q F,k L A I,k D Q M,k B O T,k D J B,k D E T,k A F R,k E T M,k L G D,k A Q T,k A R B,k G E Q,k D D L,k G G G,k B S K,k D S F,k D G G,k A S O,k B B A,k E Q I,k G M M,k D Q J,k D S T,k D D M,k I J F,k I J I,k E R R,k O A J,k L F E,k F F I,k J S L,k J T E,k K F L,k I Q L,k G M F]), ([P E I K,N D L M,P R S T,N D L Q,N L Q R,P F I K],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A O,k O A G,k B Q A,k B T L,k K S Q,k A A L,k D Q F,k D J I,k D Q M,k B O T,k B T K,k L A J,k F B G,k A Q T,k A R B,k A I G,k G G G,k D D L,k G F E,k A S O,k B B A,k A I F,k E R I,k D Q J,k D M J,k J J B,k I Q L,k J J F,k M D T,k E R R,k M K E,k F G M,k F Q R,k J S S,k D R D,k F F I,k J O O,k K T J,k L F E,k M I S,k E L E]),
  ([P F I K,P K R S,P R S T,N L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k G Q Q,k O A G,k O A K,k L F T,k D E S,k K S Q,k A A L,k D Q F,k L A I,k D J I,k D Q M,k D E T,k L G D,k A R B,k D D L,k F K F,k B S K,k F K K,k B B A,k I T K,k J I S,k O A L,k E M A,k J T E,k J J R,k K E A,k M T A,k F F I,k D R D,k G S S,k M D T,k K T S,k L F E,k E D M,k E L R,k L K J,k K E O,k L G J]), ([P G L Q,P I K Q,P G I K,P R S T,N F I K,P K R S,N K M O,P F I L,P G I M,N I K O,P F J K],[k A A D,k A A G,k A A J,k A A O,k O A G,k E G O,k D Q F,k D J I,k I Q J,k F I M,k M R J,k D R M,k G O O,k J L M]),
  ([P K R S,N L Q R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A M,k A A O,k O A G,k O A M,k G T L,k D E S,k E T B,k F A Q,k K S Q,k A A L,k D Q F,k A E L,k A I M,k E S I,k D A L,k E I G,k D E T,k A I G,k G E Q,k A E T,k D D L,k K T R,k E O T,k E S O,k E Q F,k K T M,k G G R,k G R S,k E A Q,k K B R,k F F I,k K T S,k L F E,k E K G,k E S J,k O A O,k E R R,k K K G,k L S G]), ([P I K R,P M O R,P R S T,N L Q R,P M O Q,N G L Q],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O A G,k E L K,k E R R,k F B Q,k K K Q,k K L D,k F E A,k B T L,k F A Q,k A A L,k D Q F,k D J I,k D J B,k B T K,k G E Q,k G F S,k I Q D,k E A G,k E Q F,k E Q R,k L M R,k M I F,k K Q J,k G G A,k I T K,k D F J,k G J I,k B K K,k F K B,k F O Q,k J Q T,k G O L,k I K K,k D A A,k I J F,k F Q D,k D A D,k D K L,k E Q S,k I D F,k I F G,k D T J,k K A G]),
  ([N K M O,N G L Q,N L Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k E R R,k M S D,k O A Q,k B Q A,k D I M,k F G F,k K S Q,k A A L,k D Q F,k D J I,k B O T,k F G E,k F B G,k A Q T,k A R B,k A I G,k F L T,k G F L,k O A R,k G F E,k A S O,k B B A,k A I F,k B S R,k E M B,k E S R,k E R D,k D L F,k F G M,k B S Q,k G G G,k K L A,k D R D,k D S T,k E I B,k I J F,k J O O,k F K K,k I G T,k F S L,k F B O,k F K D,k I T R,k J O J,k F D G,k L I G]), ([N G L Q,N L Q R,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E R R,k M O K,k M S D,k O A S,k K S Q,k A A L,k D Q F,k D I T,k A I M,k D J I,k D Q M,k F B G,k L F E,k A I G,k G F E,k F F I,k L I Q,k A I F,k M K B,k F G M,k M K E,k D R F,k K B J]),
  ([P E I K,P G L O,P B E F,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B Q A,k D I M,k A A L,k B O T,k F D S,k A Q T,k A S O,k D Q J,k I Q L,k A M T,k F O B,k A M S,k I B B,k F K G,k D K O,k I J K]), ([P D G L,P I K R,P F I K,P R S T,P F L Q,P G L Q],[k A A D,k A A G,k A A J,k A A M,k A A O,k O A G,k A O E,k B K A,k A A L,k D Q F,k D J I,k G M I,k G E T,k F I M,k O A E,k D R M,k A J T])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P K M O,P F I K,P R S T,N L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O A G,k O A M,k O A T,k B Q A,k D I M,k E F J,k K S Q,k A A L,k D Q F,k A E L,k A I M,k D J I,k B O T,k F D S,k B L M,k L F E,k A R B,k A I G,k G F O,k A E T,k G G G,k B M L,k M E K,k F F I,k B B A,k A I F,k G G D,k K T M,k D S T,k K D D,k E A Q,k K B M,k O B A,k E M B,k K G F,k O B B,k I Q O,k D R D,k F G R,k F I A,k K F O,k K J F,k F S F,k A D Q,k I F L,k I D M,k J L R,k D S D]), ([N D G L,P F I K,P R S T,N L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k M O K,k O A G,k E E T,k M Q E,k O A M,k O B D,k B Q A,k D I M,k E F J,k K T L,k A A L,k D Q F,k L J B,k D J I,k D F D,k B O T,k F G E,k A L Q,k E B O,k E F L,k A Q T,k A R B,k A I G,k D F E,k I Q O,k D R M,k I I T,k A S O,k B B A,k A I F,k D Q J,k D R D,k I Q L,k F G O,k F G R,k F I A,k E L R,k E M A,k E M B,k K J F,k K E O,k K E A,k K F O,k K G F,k G S S,k F J B,k F S F,k F I E,k F E J,k F F R,k A D Q,k I F L,k I R K,k J I F,k I D M,k J L R,k K F A,k D S E,k J T J,k K E Q,k F E O]),
  ([P F I K,N L Q R,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k O A G,k O A M,k O A T,k O B D,k O B E,k B Q A,k K S Q,k A A L,k D Q F,k D J I,k A O E,k M D T,k B O T,k B L M,k A Q T,k A R B,k A I G,k F I M,k G M I,k G G G,k G F I,k A S O,k B B A,k A I F,k D R M,k B B F,k E R D,k E R J,k D Q J,k D S T,k A J R,k A L O,k F M I,k B J L,k O A E,k I B B,k G L I,k E M B,k D K O,k E I B,k I J K,k A G B,k F K K,k I G T,k F K O,k F S L,k J Q Q,k F F R,k F K D,k I T R,k J O J,k F D G,k L I G]), ([P E I K,N G Q R,N F G L,P F J K,P I K Q,P R S T,P I K M,P I K R,P B J K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A O,k O A G,k K A D,k K B A,k A A L,k D Q F,k D J I,k A R L,k A I G,k D Q J,k G I K,k J L K,k J Q K,k G O O,k F K O,k F Q D,k F E J,k F F R,k I L Q,k K B E,k D K O,k G I E,k I F F,k I J D]),
  ([P J K O,N I L M,P D G L,N F G L,P F J K,P M O Q,N J M O],[k A A A,k D A Q,k K S B,k K B E,k G L Q]), ([P L M Q,P D G L,N L Q R,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O A G,k O A Q,k O A T,k O B F,k B T D,k E F J,k E M E,k E T B,k F A Q,k K S Q,k K T L,k A A L,k D Q F,k D J I,k D F D,k A O E,k M D T,k E S R,k B L M,k E B O,k E I G,k G E Q,k G F O,k F I M,k M T K,k E S Q,k G M I,k M E K,k D R M,k K T B,k F F I,k O B I,k L F E,k F E S,k E S J,k K T R,k O B G,k E G O,k E Q F,k D T O,k J A B,k J Q M,k F K D,k F Q D,k I J G,k A D D,k D K L,k I D G]),
  ([P D G L,N L Q R,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M Q E,k O A G,k O A Q,k O A T,k O B F,k O B J,k D I M,k A A L,k D Q F,k D J I,k D F D,k B K A,k F F R,k F D S,k A I G,k F I M,k E S Q,k G O O,k D R M,k J L G,k J L J,k J L Q,k J L M,k J S T,k E K D,k F E S,k K T R]), ([N L M Q,N E F I,P G I R,P R S T,P F J K,P J K O,P B D G,P M O Q,P E I L],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k O A G,k F F R,k A E I,k D Q E,k A A L,k D J I,k F S L,k G S S,k A I F,k A R B,k I G S,k B O I,k B B A,k K B O,k F G O,k G G B,k D R D,k K R M,k K R R,k E I B,k J M G]),
  ([N L Q R,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M Q E,k O A G,k O A Q,k O A T,k O B F,k O B K,k D J D,k D I M,k F E A,k E F J,k E M E,k E T B,k K T L,k A A L,k D Q F,k D J I,k B E Q,k D J B,k F D S,k A L Q,k E B O,k E F L,k E I G,k I Q J,k M T K,k A R L,k B M L,k D R M,k E E B,k D M J,k E G O,k D Q J,k G G D,k K T B,k K T R,k E S E,k F F I,k F E S,k K T S,k D A Q,k J A S,k J T I,k I S J,k B K O,k O B L,k B T D,k G S O,k K S B,k D F J,k F R T,k K L F,k G S Q,k F J B,k F R A,k F S F,k J I A,k J I Q,k K F A,k D A B,k I K J,k I R I,k D A D,k I F M,k I D L,k E I B,k D R D,k J O O]), ([N D G L,N M Q R,P R S T,N G L M,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M O K,k O A G,k O B M,k D R S,k B G D,k B Q A,k D I M,k A A L,k D Q F,k L J B,k D J I,k D Q L,k D Q M,k F S K,k G S R,k L I I,k A E I,k B G B,k B O T,k D I S,k F D S,k A Q T,k I Q I,k I S D,k G Q B,k A I F,k I Q K,k B M M,k A S O,k K B E,k A S G,k M D E,k D Q J,k F E J,k K B M,k E J J,k I Q L,k K D R,k F F E,k J F K,k E M A,k E J F,k D R I,k K D J,k K T D,k F G L,k E D J,k E Q E,k I B I,k I G Q]),
  ([N I K M,N F M R,P B E F,N B G K,N K L T,P R S T,P M O R,P M O Q,N F I K],[k E S J,k E S K,k M G J,k L I A,k I K M,k E J Q]), ([N E F I,P M O Q,N F K M,N F I K],[k A A M,k A R Q,k E G M,k E J F,k K T D]),
  ([P I K M,P M O Q,P K M Q,P I O Q,P G J K,N I L M,N F K M,P R S T],[k A A B,k A A G,k A A J,k A A M,k A A O,k O A G,k O B M,k B L A,k K T D,k A A L,k D Q F,k D J I,k F S K,k G E L,k G O M,k G S R,k B K T,k E D S,k E J F,k K K G,k G F E,k A I Q,k I O Q,k E R D,k J J M,k J K I,k I M R,k J K K,k K J S,k E A D,k F I G,k G E Q,k A G M,k I I K,k D K L,k M S E,k F K S,k F M L,k I G F,k L E E,k E K I]), ([N B E F,P B E G,P I K Q,N D L Q,N A L Q,P K O Q,P A B D,N I K M,N G K M,N F M O],[k A A B,k A A D,k A A J,k A A O,k A G E,k D T I,k D K L,k D Q F,k D T A,k I I I,k I R S,k I S L,k K A S,k I G K,k B K T,k I B F,k F I J,k E K B,k D R M,k J K F]),
  ([N B D G,P M O Q,N F G M,P R S T,P K M R,P B E F,N I K M,N G L R,P G K Q,P I K Q,N G K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O A G,k O B M,k B S B,k D R Q,k D R M,k A A L,k D J I,k D Q M,k F S K,k G E L,k G O M,k G Q I,k K S R,k A M M,k J G G,k A Q T,k G D D,k I G G,k I M J,k J K F,k K A A,k A M L,k G M I,k E K J,k D O F,k E R D,k E Q E,k F F I,k I F R,k A B K,k J L D,k G D A,k I I F,k K G D,k I K F,k K O M,k F J O,k I F Q,k D L Q,k L I A,k L E E,k E J Q,k J O B]), ([P M O Q,P K M Q,N F I K,P G J K,P D G L,N F G M,P K O Q,P R S T,N I L M,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M O K,k O A D,k O B K,k A K F,k B E Q,k B L A,k I A R,k D I M,k A A L,k D Q F,k A I M,k D J I,k D Q L,k D G F,k F S K,k G M D,k G O M,k L I I,k A K I,k A R L,k B K T,k D I S,k A I G,k A L F,k D G E,k K D R,k K D S,k K D T,k G Q B,k D Q J,k B D M,k B G B,k G M F,k O B R,k B F G,k F A E,k M D E,k A I J,k E T G,k E R I,k E S O,k O B S,k J J B,k E S J,k E S K,k K K K,k D T K,k O B T,k O D A,k A B B,k F I R,k I F O,k I G B,k K I G,k K R L,k O B Q,k J M K,k D R K,k F G L,k I B I,k E Q E,k I G Q])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N F G L,P K O Q,P R S T,N F G M,N F I K,N I L M,N M Q R,P K O R,N G L M,P F J K],[k A A G,k A A J,k A A K,k A A O,k M O K,k O A G,k E A I,k K B E,k O B O,k I A R,k D I M,k D I T,k A I M,k D J I,k D Q M,k I I G,k F E J,k D I S,k E Q T,k O D B,k F F E,k L I O,k M K B]), ([N I K M,N K L T,P R S T,N F I K,N G Q R,N F G M,N G L R,P K O Q,N B D F,P K O R,P E G L],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O A G,k O B M,k E G M,k E S J,k E S K,k D R B,k I A R,k L I B,k A A L,k D Q F,k D J I,k D Q M,k B O A,k F S K,k G O M,k E S O,k A Q T,k A I E,k M J T,k J I S,k A T B,k F F E,k F F I,k B K T,k K K K,k K G D,k G F E,k D R K,k E R I,k J J B,k D T K,k O B T,k O D A,k A B B,k I F O,k I G B,k J M K,k O B Q]),
  ([P G I K,N F K R,N D L M,N I L T,P R S T,N M Q R,N F I K,P F G L,P I K M],[k A A D,k A A G,k A A J,k A A O,k O A G,k O B M,k E F Q,k B J B,k J A B,k D Q F,k D J I,k F S K,k G Q M,k D R M,k A E A,k K K G,k I E F,k E T O,k L S G,k I T D,k G R S,k E J K]), ([P B D G,P G I L,N D L M,N M Q R,N F I K,P F G L,P I K M,P D F K,P R S T],[k A A G,k A A J,k A A M,k A A O,k B B L,k O A D,k O B M,k A A L,k D Q F,k D J I,k F S K,k G E Q,k G F S,k F I G,k I F O,k K R L,k L T L,k J M J,k O D F,k E E G,k I O Q,k L D S,k E J K]),
  ([P M O Q,P B E F,N M Q R,P F J K,P R S T,P K O Q,P K O R,N D L M,N F I K,P F G L,P I K M,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A O,k O A G,k O B M,k B Q B,k K S S,k K T D,k A A L,k D J I,k D Q L,k F S K,k G E L,k G O M,k G Q M,k B Q Q,k K T B,k A G G,k A Q T,k G D J,k I I E,k I M J,k E K K,k E K O,k K R L,k A I F,k B K T,k K G A,k F G M,k G D B,k D R J,k E R D,k L T B,k B B L,k G B R,k O D G,k L T L,k D R M,k D S B,k L E E,k J A B,k E Q R,k E Q F,k A M D,k I M K,k J L A,k L A B,k I F Q,k J K G,k I I Q,k J R T,k E J F,k M G T]), ([N M O Q,N F I O,P R S T,N F I K],[k A A G,k A A J,k A A K,k A A O,k M O K,k O A G,k D I M,k D I T,k A I M,k D J I,k D Q M,k D G L,k F F F,k D G Q,k M K B]),
  ([N J K O,N F I K,P R S T,N M Q R,N D L M,P F J K,N I L M,N G L M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O A D,k O B M,k O B O,k D I M,k F E S,k A A L,k D Q F,k D J I,k D G F,k G O M,k F E Q,k A Q T,k A I G,k I T K,k D G E,k J I S,k E K K,k A I F,k O D D,k G M F,k A R I,k F G M,k G F S,k A R G,k K Q L,k K R L,k L I B,k K G A,k O D E,k E S O,k B F G,k B S F,k O D J,k O D I,k D T G,k I T M,k E T O,k O B S]), ([N F I K,N D L M,P F J K,P R S T,N M Q R,N I L M,N G L M],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k B E M,k M O K,k O A D,k O B M,k O D K,k D I M,k A A L,k D Q F,k D I T,k L J B,k A I M,k D J I,k D Q L,k D Q M,k G O M,k G S R,k K B Q,k K S S,k D I S,k F D S,k A I G,k I T K,k F B J,k A Q I,k B M M,k A I F,k K B O,k G F G,k J D O,k K B L,k B D F,k E S E,k F G M,k G F S,k K J I,k L T F,k B O J,k D R D,k G E Q,k J D T,k K R K,k M K B,k D A Q,k D A R,k F F E,k J R T,k M I A,k K K J,k I T L,k K D A]),
  ([P F G L,N D L M,P R S T,N M Q R,P G J K,P F I K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M O K,k O A G,k O B M,k B L A,k B Q A,k A A L,k D Q F,k L J B,k D J I,k D Q M,k F S K,k G O M,k G Q M,k L I D,k B K T,k B O T,k A Q T,k A R B,k A I G,k G F S,k M K D,k J I S,k M T A,k L S E,k G F E,k G G G,k A S O,k B B A,k A I F,k K Q L,k K R L,k F F E,k F F I,k F D E,k D S T,k F G M,k L I B,k K F O,k F K R,k D R D,k E M A,k E R I,k K T J,k B S L,k D K O,k E G S,k J J S,k E M F,k M T D,k J K K,k M I S,k I I L,k J M G,k I F O]), ([P L M Q,P F J K,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k M O K,k O A G,k O B M,k B G D,k B Q A,k I A S,k D I M,k B T D,k A A L,k D Q F,k A E L,k A I M,k D J I,k D Q L,k D Q M,k D G F,k F S K,k G O M,k G S R,k L I I,k B G B,k B O T,k K S T,k D I S,k A Q T,k A R B,k A E T,k D G E,k A Q F,k B M F,k G Q B,k A S O,k E K O,k B B A,k O B O,k O D L,k D Q J,k B K T,k G M F,k G G G,k M K D,k M T A,k G F E,k E A O,k F F I,k B D F,k O D M,k K B D,k K B E,k K F G,k M D E,k F D E,k M I D,k B S L,k K T J,k M T E,k E G S,k D R D,k K D K,k F I D,k E M F,k I R F]),
  ([N F G L,P F I K,P R S T,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k M O K,k O A G,k O B F,k E R L,k B E O,k D I M,k D J I,k D Q L,k G O M,k G S R,k L I D,k L I I,k B L J,k D I S,k F D S,k E D F,k K D M,k G Q B,k B M M,k M D E,k K B K,k L K E,k M I Q,k D L R,k A J R]), ([P F I K,N L M Q,P R S T],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A O,k O A G,k O B F,k O D Q,k E T L,k F B F,k F D B,k A A L,k D Q F,k D J I,k L I D,k B F A,k A R B,k A I G,k G F E,k G F S,k G G G,k B B A,k A I F,k B B D,k D S T,k F G M,k L T L,k I J F,k D R D,k L E E,k F K F,k E I A,k J G L]),
  ([P F G L,N L M Q,P R S T,P G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M O K,k O A G,k O B M,k O D R,k F F R,k D I M,k A A L,k D Q F,k L J B,k D J I,k G Q M,k L I D,k B E Q,k G O O,k F D S,k A I G,k G F L,k G F S,k D F F,k A I F,k K K D,k K Q L,k K J L,k F G M,k L I B,k F E O,k D R D,k E S O,k L J Q,k K K B,k F A L,k K S K,k G E Q,k E Q F]), ([P D F I,N L M Q,P K O Q,P R S T,N J K Q,N F G L],[k A A B,k A A E,k A A G,k A A J,k A A K,k M O K,k O A G,k O B M,k E R L,k D A K,k F F R,k D I M,k D J I,k D Q L,k G O M,k G S R,k L I D,k L I I,k B L J,k D D I,k G O O,k D I S,k G Q B,k D F F,k M D E,k M I Q,k L J Q,k K S K]),
  ([P F J K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k M O K,k O A G,k O B M,k O D O,k D I M,k K S Q,k A A L,k D Q F,k L J B,k A E L,k D J I,k D Q L,k G O M,k G Q I,k G S R,k L I I,k F B F,k F F R,k O D R,k D I S,k F D S,k D D E,k A Q T,k D R A,k G Q B,k G F E,k L I L,k B M M,k A S O,k B D F,k D D Q,k D Q J,k O D S,k K B L,k K D M,k M D E,k F E O,k E S O,k O D T,k J J F,k E D K,k M G R,k M G Q]), ([P R S T],[k A A J,k A A O,k O A G,k O E A,k D Q L,k A S E,k A S D])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P J K Q,P B D F,P A B D,P G I L,P L Q R,N F G L],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k O E B,k B B O,k G T K,k F G J,k E B S,k D E K,k F G T,k K S S,k K G R,k E I E,k K D M,k F S E,k A D K,k I D L,k I B J,k J F A,k D S J]), ([P G L Q,P E J K,P B D F,P A B D,P L Q R,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k O E B,k F I M,k F S E,k G Q A,k A E I,k D I M,k A A L,k F F L,k I Q M,k I D L,k J R Q,k D I O,k A I F,k D Q O,k D Q J,k D B T,k F G T,k J T R,k K G R,k A J L,k J T L,k A I R]),
  ([N K Q R,N D F I,N F G L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k K B A,k E D L,k D I M,k D Q F,k F A F,k F F L,k D R D,k E D I,k B B J,k B B M,k D I O,k K T I,k K T O,k A J T,k E B S,k D B T,k O E D,k D R M,k F G S,k E M O,k E S G,k O E E,k F J F,k K D J,k K D Q,k J Q D,k I O O,k A S K,k D Q O]), ([P E J K,N J M Q,N F G L,N G L M,P A B D,N D F I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k E D D,k O E F,k K B A,k D I M,k D Q F,k J R K,k F A F,k F F L,k A J R,k G Q E,k D R D,k E D I,k D I O,k B G B,k D R M,k E I F,k F G S,k F G T,k K T O,k D B T,k F I D,k E S G,k K G O,k K G Q,k O E E,k F J F,k K D Q,k J Q D,k A S K,k D Q O,k I O O,k K B D,k K S F,k B I B,k L F O,k I R G,k E O A]),
  ([N G L Q,N D F I,P A B D,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k O E B,k E D F,k O E F,k K B A,k E D L,k D I M,k F F L,k F G K,k G T K,k L F G,k D L J,k D R D,k E D G,k E D I,k D I O,k E I F,k A A R,k F G T,k D B T,k D G K,k F L A,k K G L,k K G O,k K T B,k K S J,k E A O,k B M F,k K D O,k K B E,k O E G,k B A D,k E M K,k E O A,k L F O]), ([N D F I,N F G L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O E F,k O E I,k B Q A,k K B A,k E D L,k D I M,k F F L,k F G K,k G T K,k L F G,k B O T,k D R D,k E D G,k E D I,k B B J,k B B M,k D I O,k L F L,k E I F,k B F B,k K T O,k A J T,k E B S,k D B T,k D G K,k D B G,k F I D,k F S E,k D R M,k F G T,k K T B,k A D K,k I D L,k O E E,k K G L,k K G O,k K G Q,k K G R,k I B J,k D Q L,k K S J,k D S J,k D S M,k B I D,k J E T,k I R J,k I R K,k E O A,k E M K,k L F O]),
  ([P G L Q,N E J K,N F G L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O E J,k A T O,k D I M,k B K A,k A A L,k D Q F,k F F L,k F G J,k F G K,k E L Q,k D I O,k B K B,k G E T,k D B T,k D E M,k D G K,k E Q A,k K S S,k K T O,k B A I,k D M T,k D T Q,k E I E,k B O A,k F S E,k G M D,k K M Q,k B A G,k A D I,k B M T,k A D K,k A L T,k I Q O,k I Q Q,k I B I,k I B J,k I B K,k D L R,k D R M,k D R G,k D S J,k D K T,k F O J,k F I S,k K E K,k A L A,k I D R,k I T G,k A K T,k E G M,k K S J,k I D M,k K T D,k E M J,k I S J,k J I O,k G S M,k E O J,k L A A,k I K E,k J I G,k J I M,k E G S]), ([N M Q R,P B D G,P A B D,N F G L,N E J K],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k O E B,k O E K,k F F R,k D I M,k A A L,k A S A,k F G J,k F G K,k E D F,k B M F,k D I O,k A R D,k D G J,k D E M,k E L D,k K D T,k K S S,k F I J,k E I E,k K B E,k K D M,k B A D,k E M O,k A S F,k E O A,k E J O,k K D O,k E I M,k K T B,k E E B,k E O T,k F I I,k F G L,k K L T,k D R K,k J F F]),
  ([P D F J,P B D G,N F G L,N E J K,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k O E B,k O E L,k D I M,k F G J,k D I O,k D E M,k K S S,k E I E,k G K G,k I Q Q,k L F O,k F I L,k E M K,k K B E]), ([P B D G,N E J K,P A B D,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k O E B,k O E J,k O E K,k O E L,k O E M,k D I M,k F F L,k F G J,k E D F,k D I O,k D B T,k D E M,k K D Q,k K S S,k D R G,k E D Q,k F G L,k F G T,k F I B,k I B I,k K D M,k E Q K,k K G O,k E M O,k L F O,k L F G,k E M K,k F R Q,k K B F]),
  ([P J K M,P L M S,P D G I,P B E F,P A B D,N G L Q,P D F J,N F G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k O E B,k E G I,k D I M,k F F L,k F G J,k D I O,k D B T,k D E M,k K S S,k E I E,k I R B,k J A A,k K B E,k F K E,k B M F,k A F T,k I I F,k E Q A,k E Q K,k K S J,k G L B]), ([N E J K,N F G L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k O E B,k O E K,k O E O,k A T O,k D I M,k A A L,k F F L,k F G J,k F G K,k E A J,k D R M,k E L Q,k D I O,k A E M,k D B T,k D E M,k D G K,k K D Q,k K S S,k K D T,k D M M,k D R G,k D T E,k E I E,k D R K,k G K G,k I R B,k K D M,k E M O,k L F G,k O E Q,k B A D,k E M J,k E M K,k A S F,k L F O,k E J M,k E J O,k E O A,k L G E,k K D O,k E I M,k K T B,k E O T,k I B G,k I I F,k F O M,k F J I,k L B G,k J F T]),
  ([P F G I,N J K Q,P G M Q,N B D G,P D I L,P A B D,P K M Q,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k B Q A,k D I M,k A A L,k D Q F,k F D A,k F F L,k F G K,k B O T,k D I O,k A G G,k G B R,k I I F,k G D K,k D B T,k D G K,k A G F,k K J S,k F J I,k F J M,k K J R,k K K A,k A E M,k I Q B,k B D K,k D S A,k E R D,k D R G,k J G A,k K T D,k L B G,k I S O,k L E G,k E I M]), ([P B D I,P B E F,N B D G,P K M Q,N F K M,P L Q R,P D F J,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k B G E,k B Q A,k D I M,k A A L,k D Q F,k F G K,k I R B,k B O T,k D I O,k A F T,k F J I,k D G K,k F K J,k I Q B,k I S O,k K T D,k E J F,k E R D,k I I K,k J K K]),
  ([N D I K,N F K M,P B E F,N B D I],[k A A G,k A A K,k A A M,k O E B,k D S D,k I I Q,k D I M,k F G K,k E J F,k D I O,k K T D,k D G K]), ([P I K M,P A E F,P L Q R,N F K M,P K M Q,P D I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k O E B,k J K T,k B Q A,k F G K,k F Q A,k G T Q,k G M O,k E I L,k E J F,k B G B,k I D J])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N G L Q,P K M Q,P A B D,N B D G,N M Q R,N F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k O E B,k D O J,k E A J,k E G I,k E R R,k K D R,k O E R,k B Q A,k D R M,k D I M,k K S R,k F F L,k F G K,k A E M,k B G T,k B O T,k D I O,k E I D,k D G J,k B D T,k D B T,k K D M,k E S B,k K D Q,k A S L,k D M M,k D R G,k D T E,k A S K,k A D G,k I R B,k O E S,k E O T,k E Q A,k K T B,k L A A,k E I M,k K D O,k O E T,k E O A,k O F A,k O F B,k E Q E,k F M I,k F R F,k I B B,k D K S,k I J L,k I K D,k F K J,k J K G,k J L B,k E K G]), ([P G L Q,P D G I],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k B K A,k A A L,k D Q F,k F F L,k B K B,k G E T,k A L T,k E Q A,k G M D,k K T O]),
  ([P K M Q,N B D G,P A B D,N F G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O E B,k D R M,k D I M,k K S R,k F F L,k O F E,k D I O,k E I D,k E A J,k O F D,k D B T,k A E M,k L F O,k K D Q,k G K G,k D R G]), ([N D L Q,P I K M,N F G L,N J K M,P D G I,P D G L,N F G I,P D I K],[k A A D,k A A E,k A A G,k A A I,k A A K,k O E B,k E Q A,k D I M,k F F L,k F G J,k D I O,k F D S,k D E M,k A Q I,k J L A,k E Q F,k G K R,k J A B,k J K F,k F E M,k A Q B,k K T I,k E R K,k L F G,k G L T]),
  ([P D L Q,P B E F,N E J O,P D G L,P E J K,P L Q R,P A B D],[k A A B,k A A G,k A A M,k F K J,k F Q A,k A A L,k I J L,k A B S,k D K S,k I B B]), ([P D I K,P D G I,N J K M,N F G L,P D G L,P G K M,P M R S,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O E B,k A L K,k O F E,k O E R,k B Q A,k D I M,k A A L,k F F L,k F I K,k E R R,k B O T,k D I O,k O F F,k F J I,k D B T,k K D Q,k A S L,k D T E,k A S K,k I I F,k O F I,k E Q A,k O F G,k K S F]),
  ([P A D G,P I J O,P M Q R,N B D G,P G I L],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k D R M,k D I M,k A A L,k D Q F,k F F L,k F M J,k F M K,k D I O,k G E Q,k L B I,k D B T,k E Q O,k K S J,k I E J,k F S J]), ([N F G I,P D F J,P A B D,P M Q R,P E J K,N D I K,N E J O,P B E F,N B D G],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A O,k E G D,k E Q A,k E Q B,k E Q K,k D Q O,k D I M,k O F K,k I R A,k E O E,k I B B,k D K S,k I I R,k F J K,k F J M,k K S J,k L B E,k L B I,k F S J,k E J D,k I E G,k J G J]),
  ([N B D G,N J K M,P A B D,N F G L],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O E B,k O E R,k O F F,k D R M,k D I M,k A A L,k E I D,k F F L,k J R K,k E B M,k F E J,k F E K,k O F E,k D I O,k B G B,k I J A,k I J E,k D I D,k D B T,k B D L,k A E M,k K D Q,k E R E,k A S L,k D R G,k D T E,k O F J,k A S K,k I R B,k O F L,k B B J,k B B O,k I I F,k F J K,k F J M,k E S T,k K L J,k L B I,k F S J,k L E K,k I E G,k E J D,k J G J]), ([P M Q R,P Q R T,N J K M,N I L T,N G I L,P D F J,N D G M,N G I S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k L E D,k E E J,k E Q L,k K O F,k L D E,k K M A,k D I M,k A A L,k D Q F,k E I D,k E O S,k A M A,k B O K,k L G T,k J F Q,k L I L,k A Q T,k G E O,k I R B,k D S I,k J M E,k E J D,k L E F,k F A J,k D J L,k L E K,k E K S,k F J M,k L D M,k K L G,k L E R]),
  ([P F G I,P B E F,N J K M,P A B D,N F G L,N D I K],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k B B J,k B B O,k O F M,k D I M,k A A L,k D Q F,k E I D,k E O S,k F F L,k F G K,k B F Q,k K E G,k A E I,k D I O,k G B S,k G B T,k I I F,k F L S,k I Q B,k K E I,k B F O,k B K A,k A I F,k D B T,k D G K,k F B B,k E R B,k B E D,k F G L,k K D Q,k K D T,k F J T,k F I J,k D R G,k D R K,k I Q Q,k I R B,k J Q E,k F I L,k F J M,k F J O,k F F D,k E R K,k K L M,k K L K,k E S F,k J M A,k I E R,k I E F,k O F O,k F E J,k K J S,k I R S,k I S B,k E J O,k E I M,k J F F,k L E G,k B M B]), ([P D F J,P K M Q,P A B D,P B D G,N D I K,P F J M,N D G I],[k A A A,k A A B,k A A M,k I S O,k K S R,k B G G,k I O S,k I Q Q,k K K G,k F I M]),
  ([N G L Q,N M Q R,P A B D,N D F J,P K M Q,N F G L,P F J M],[k A A B,k A A G,k A A J,k A A K,k A A O,k O E B,k K D R,k O E R,k K D O,k D I M,k F F L,k J R K,k E O A,k D I O,k B G B,k D B T,k K D Q,k A S L,k D R G,k A S K,k F I D,k D Q O,k I R G]), ([N M Q R,P F J M,N J K M,N F G L,P A B D,N D I K,N D G I,P I J O],[k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k F E J,k O E J,k O E R,k O F M,k E F E,k D I M,k D Q F,k F F L,k F G K,k O F R,k D I O,k K T O,k L A A,k D G J,k O F S,k D B T,k F I M,k K M R,k O E E,k I Q M,k I Q O,k F J D,k D R G,k D Q O,k J I G,k K E K,k I Q J,k E G M,k E G S,k J T K,k K A B,k K T D,k G K F,k F E I,k L B T,k L D B,k K R T,k J R A,k F J G]),
  ([P G L Q,P M Q R,P D F I,P I J O,P A B D,P B D G,P E J K],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k F I M,k D I M,k D Q F,k F F L,k I Q M,k D I O,k A I I,k K T O,k A I L,k D Q O,k D B T,k K M Q,k O E E,k J T R,k F I S,k D R G,k I T E,k K E K,k K S J,k I Q J,k G S M,k J T K,k I S F,k G K F,k K A F,k B T T]), ([N F G I,N D I K,P A B D,N F G L,N J K M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O E J,k O E R,k O F M,k E O T,k E Q A,k E Q K,k D I M,k F F L,k F G K,k F I G,k D I O,k D B T,k D G K,k K T B,k E I M,k O F T,k O G A,k K D Q,k A S L,k A S K,k D Q O,k G I Q,k I O R,k I Q M,k L F O,k F I L,k F I Q,k E F G,k E R L,k K M M,k K M B,k F S J,k L E K,k I E F,k I E O,k E J D,k I B I,k J F Q,k D R G])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N D I K,N J K M,P A B D,N F G L],[k A A G,k A A K,k A A O,k O E B,k O E J,k O G B,k D I M,k F F L,k A J S,k O F Q,k D I O,k O F E,k D T E,k D B T,k K D Q]), ([N F J O,N J K M,P A B D,N F G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O E J,k O E R,k O F M,k O G D,k B Q A,k D I M,k E T J,k A S L,k F G K,k J R K,k A K O,k B O T,k D I O,k A S K,k B D G,k B G B,k F J I,k D G K,k D Q O,k B K T,k F I D,k A F D,k G I O,k I Q M,k F I J,k D R G,k E A T,k E B A,k E B B,k E B E,k F G B,k A F K,k F I L,k F I Q,k F I R,k K T B,k K T O,k F K L,k E R L,k E R T,k E I M,k F K J,k K Q E,k I S B,k J Q G,k L B E,k F F K,k E J D,k K M K,k K T E,k J K T,k F E J,k F S J,k K M M,k I E F,k J F Q]),
  ([N J K M,N F G L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O E J,k O F M,k O G D,k O G E,k B Q A,k D I M,k D Q F,k F F L,k F G J,k B O T,k D I O,k K F K,k F J I,k D B T,k D E M,k F I O,k A F D,k K E K,k I Q O,k E B A,k I Q J,k K T O,k E G O,k B M T,k J I L,k F J B]), ([P F J O,N F G L,P A B D],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O E J,k O E R,k O G F,k D I M,k D Q F,k F F L,k D I O,k K F K,k D B T,k K D Q,k K E K,k O F E,k D R M,k E E D,k F I M,k K T O,k O G A,k I Q J,k B M T,k L A A,k J R R,k F J B,k J I G]),
  ([P I J O,N D M Q,P A B D,N B D G,P E J K,P D F J,P M Q R,P B E F,N E J O,N D L Q,N K Q R,N L M R],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k B A E,k D R M,k D Q O,k D I M,k E O F,k A A L,k I R A,k E O L,k K T I,k K T K,k J K F,k F J K,k I I F,k E Q F,k O F L,k J L A]), ([N F G L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O E R,k O G F,k O G G,k D I M,k A A L,k K S E,k A S L,k D T E,k J S J,k F G E,k A S K,k A G G,k E I E,k D Q O,k A G F,k K B E,k G I T,k I Q M,k I R A,k I T S,k F G I,k F I L,k G L Q,k G L S,k A E M,k D R M,k D R G,k O F E,k B M F,k E R R,k O E Q,k F F R,k O F I,k L F G,k A Q D,k O G I,k E Q A,k B B J,k I I F,k E S S,k F J K]),
  ([P M Q R,P D F J,N G I L,P A B D,P B D I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G J,k B Q A,k D I M,k A A L,k D Q F,k F G J,k B O T,k D I O,k A Q T,k I Q S,k F J I,k D E M,k F J K,k F J M,k I Q B,k K S S,k F A M,k L B D,k L B I,k E K K,k F S J,k L F O,k K J G,k I E G,k E R E,k J G J,k K L J,k E J D,k L E K]), ([N I J O,N B D G,P A B D],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G J,k B Q I,k B I M,k E Q A,k D I M,k A A L,k D Q F,k E B R,k F D A,k B I L,k D I O,k A Q T,k A R B,k G E Q,k I Q S,k G G E,k D R O,k A I D,k E K K,k F A Q,k B D K,k A K B,k K J O,k D M M,k D T E,k I D B,k I I F,k F L O,k F J K,k O G K,k A I A,k F A L,k K J G,k A G S,k F E J,k I L A,k O E S,k E S B]),
  ([N F J O,P D F J,N B D G,N M Q R,P K M Q,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O F F,k O G L,k D R M,k F F R,k E T J,k K S R,k A A L,k A S L,k D M M,k D Q F,k D T E,k F G K,k K T O,k L A A,k E I D,k A S K,k I D I,k I Q S,k F K R,k I J F,k D G J,k A L E,k F Q A,k D K S,k F K D,k J K A,k J K E,k J K G,k I T K,k E S B,k O E S,k E O T,k E Q M,k K T B,k J L B,k E I M,k J K B,k O E T,k E O A,k I K D]), ([P D F J,N J K M,P A B D,N B D G,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G F,k O G L,k F E J,k B Q A,k D I M,k A A L,k D Q F,k F D A,k F F L,k F G K,k O G M,k B O T,k D I O,k A R I,k A I G,k G F Q,k G G E,k K T O,k L A A,k D G J,k J Q I,k D B T,k A R G,k F B R,k B D K,k J K D,k F K L,k K J R,k F Q A,k I J F,k G E Q,k D K L,k K F D,k I D F,k D T J,k G G R,k G G T,k G I B,k E Q E,k E Q M,k K T D,k L D B,k F E I]),
  ([P E G I,N J K M,N F G I,P G I R,P I M Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k B Q A,k E B S,k D I M,k D Q F,k F G K,k B O T,k D I O,k A I E,k D G K,k G G R,k G G T,k G I B,k E Q E,k E Q M,k K T D,k L D B,k F E I]), ([N B E F,P F I Q,P L Q R,P E G L,P B E G],[k A A D,k A A G,k A A J,k A A O,k A G E,k D K L,k D Q F,k I I I,k I D F,k B B A,k F Q A,k D S T,k J I T]),
  ([N J K M,N M Q R,N B D G,P A B D],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O F M,k O G L,k O G O,k D A G,k D R M,k D I M,k A A L,k D Q F,k F F L,k F G K,k D I O,k A Q T,k A R B,k A R I,k A I G,k G F Q,k G F R,k K T O,k L A A,k D G J,k D B T,k E K O,k A K B,k A R G,k A I F,k F B R,k B K T,k D R O,k A E O,k A J R,k G F E,k K J R,k D R G,k G E Q,k K D I,k K D E,k K F D,k K M L,k A M E,k G L G,k O G Q,k K T I,k K G E,k D T J,k O G R,k I J F,k F K J,k F K L,k J I S,k J I T,k J J R,k J J S,k J Q F,k K F S,k E G M,k E G S,k E S G,k J R D,k K T D,k B K R,k F K M,k F E I,k B K D,k L B L]), ([N M Q R,N B D G,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G J,k O G L,k O G S,k D R M,k F F R,k D I M,k A A L,k D Q F,k F F L,k F G J,k B T D,k D I O,k A Q T,k A R I,k A I G,k K T O,k L A A,k D E M,k A R G,k K S S,k E I E,k E K K,k K J G,k G E Q,k K B B,k G G T,k J K G,k D T J,k F K J,k F Q A,k I J F,k I D F,k D K L]),
  ([N B E F,P F I L,P I J O,N G M Q,P M Q R],[k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k D I M,k A A L,k D K L,k D Q F,k D T E,k F D A,k F F L,k D I O,k A A Q,k G G E,k D B T,k O G G,k B D K,k K E D,k G F L,k I T K,k K K E,k G O K]), ([P J K M,P B D L,P A B D,N G M Q,P I J O,N F G I],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G J,k E B S,k E G D,k D I M,k D Q F,k F F L,k F G J,k F G M,k D I O,k G F L,k K T O,k D B T,k D E M,k F K J,k K S S,k E I E,k K B B,k B J R,k K S J,k A Q F,k I T K,k J A A,k K E D,k D R G])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P D I K,P A D L,P M R S,P I J O,N G L M,P D G I,P I K M,N F G I,N D L Q],[k A A G,k A A K,k O E B,k A O K,k D G Q,k D I M,k F F L,k F G J,k D G L,k D I O,k J L B,k D B T,k D E M,k E Q M,k J L A,k B J R,k E Q F,k K S J,k J A B,k A Q F]), ([N F J O,N F G I,N B D G,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O E B,k O G J,k O G L,k O G T,k D R M,k E A G,k E G D,k D I M,k E T J,k A S L,k D M M,k D T E,k E I S,k F G J,k D I E,k A E M,k D I O,k K T O,k A S K,k F Q L,k F Q Q,k I D I,k I J F,k D I D,k D R G,k D E M,k K M M,k F Q A,k K S S,k O I B,k E I E,k G K G,k L F O,k E M K,k K S F,k O F L,k O I D]),
  ([N F G I,N B D G,P A B D],[k A A D,k A A G,k A A J,k A A K,k A A O,k O E B,k O G J,k O G L,k O G T,k O I E,k E G D,k D I M,k D Q F,k F D A,k F F L,k B B K,k D I O,k G F L,k G F R,k G G E,k D B T,k K M M,k B D K,k K E D,k O I A,k K K E,k I L A,k G E K]), ([N B D G,P A B D],[k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G T,k O I F,k D I M,k A A L,k D Q F,k F D A,k F F L,k D I O,k A I G,k G E Q,k G G E,k D B T,k A I F,k K J R,k A E O,k B D K,k D R G,k D T E,k O G K,k I I F]),
  ([P F G I,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G J,k O I G,k D I M,k A A L,k D Q F,k F D A,k F F L,k F G J,k F G K,k A E I,k D I O,k A Q T,k G E Q,k I O L,k I Q S,k G G E,k A I F,k D B T,k D E M,k D G K,k J R L,k A F F,k F G L,k K J R,k K S S,k K K A,k B K T,k F J K,k F J L,k F J M,k B D K,k E K K,k B E I,k F I J,k D R G,k K J G,k K J O,k K K M,k D R K,k O G K,k F F D,k F E J,k K L K,k K J S,k I R S,k I S B,k E J O,k E I M,k J F F,k L E G,k B M B]), ([N F J O,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O E B,k O G J,k O I G,k O I I,k B Q A,k D I M,k E T J,k A A L,k D M M,k D T E,k E I S,k F G J,k F G K,k B B Q,k E B S,k E O T,k E Q A,k B O T,k D I O,k F Q L,k F Q M,k F Q O,k F Q Q,k I J F,k F I G,k F G M,k K T O,k B I R,k D E M,k D G K,k F B R,k D R G,k F K J,k F I J,k K S S,k K T B,k F K L,k E I E,k E I M,k I O S,k I R O,k I S B,k J Q G,k B J R,k F F K,k K S J,k K M K,k A Q F,k K T E,k J A A,k K K G,k K M B,k F E J,k L E K,k F S J,k K M M,k E J D,k I E F,k J F Q]),
  ([P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O G J,k O I G,k O I I,k O I J,k B Q A,k D I M,k A A L,k D Q F,k F D A,k F F L,k F G J,k F G K,k A E G,k B B B,k B B Q,k E B S,k E Q A,k B O T,k D I O,k A R I,k G F L,k G F O,k G F Q,k G F R,k I Q I,k G G E,k K F D,k B B A,k F I G,k F G M,k K T O,k B I R,k D B T,k D E M,k D G K,k A R G,k F B R,k A F K,k B D K,k D R D,k G F E,k K D E,k K S S,k F K J,k F K L,k K K E,k K D I,k K M F,k J I S,k J K D,k J Q F,k A Q F,k K M L,k K G E,k K F S,k A F A,k E S G,k I T K,k K T I,k J I T,k O G R,k F J B,k D S J,k B K R,k K E D,k J J R,k F K R,k B K D,k K M M,k E G M,k O B R,k L A A,k K T D,k J I G,k E G S,k K K J,k I R Q,k I R R,k E M J,k F E I,k I I J,k L B L,k L D B,k D K S,k F K M,k K A B,k J R B]), ([N G I K,N J K M,N D G I],[k A A G,k A A J,k A A K,k A A M,k O E B,k O I K,k E E E,k D I M,k F G K,k D J I,k D I O,k I O R,k D G K,k E M J,k K T D]),
  ([P I K M,N J K M,P L Q R,P K M Q,P G I K],[k A A B,k A A G,k A A J,k A A K,k O E B,k O I K,k K K G,k F G K,k D J I,k G M D,k G R K,k I Q M,k E M J]), ([P E J K,P G I K,P B D I,N D G Q,P F J O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k B I F,k B Q A,k D I M,k A A L,k D Q F,k E O S,k F F L,k A A Q,k D J I,k D J L,k D K B,k B L A,k B O T,k D I O,k A R B,k G E O,k D K L,k I Q M,k J I D,k F T I,k B K T,k F T A,k B A T,k D B T,k B B A,k E Q A,k A O E,k G D B,k J F B,k J F D,k K T O,k K D Q,k K D I,k G D I,k K M F,k K M J,k K M L,k K G E,k D B I,k K T I,k J G R,k F F D,k D M J,k K M D,k I D B,k J M Q,k F L O,k I M E]),
  ([P F G L,P G I K,P I J O,P B D I,P K R S,P G K Q,P A E F],[k A A G,k A A J,k A A K,k A A M,k O E B,k O I K,k A A L,k E O S,k F F L,k D J L,k F Q Q,k I D B,k K T O,k K M D,k K M L,k F L O,k J M Q,k K T I,k I M E]), ([N J K M,P B D I,P F J O,N D G Q,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k F E J,k B Q A,k D A G,k D I M,k A A L,k D Q F,k E O S,k F D A,k F F L,k F G K,k A A Q,k D J F,k D J J,k D J L,k B O T,k D I O,k A Q T,k A R B,k G G E,k D G J,k D K L,k A I F,k J I E,k B A T,k D B T,k E K O,k B B A,k B D K,k J I I,k K E K,k B K T,k K J R,k D J O,k G D B,k G B R,k K D I,k E O T,k E Q A,k K D E,k K T B,k K T O,k A M E,k B G R,k O I L,k O I M,k O I O,k B A B,k D M S,k E M J,k E M T,k E O A,k A D I,k L G O,k O I Q,k K D O,k A O E,k G E G,k I Q J,k I J Q,k I J R,k E G M,k D L J,k J F S,k J M Q,k G Q O,k K G K,k L G M,k F M F,k K R T]),
  ([N F G L,P B D I,P I M Q,P E K M,P Q R T,P L M R,P F J O,P J K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k B T A,k B T B,k K S R,k A A L,k E O S,k F F L,k F G J,k L I S,k A A Q,k D J J,k D J L,k K F K,k D B T,k D E M,k D K L,k I S S,k K D Q,k K E K,k K S S,k A F T,k O F E,k B G I,k A F S,k D L R,k E E D,k I R M,k K B E,k K T O,k G S E,k F M S,k B M T,k G E G,k K R T,k D E E,k I Q Q,k A G Q,k G D L,k F G I,k D J O,k D L D,k I J Q,k F L G,k I R E,k I L R,k K G M,k J M T]), ([P B D G,N M Q R,P F J O],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k F F R,k D I M,k A A L,k D Q F,k E O S,k F D A,k F F L,k F G J,k A A Q,k D J I,k D J L,k B T D,k D I O,k G G E,k D K L,k J Q A,k B A T,k D B T,k D E M,k B D K,k J G B,k K S S,k F T J,k K J R,k B G I,k A L I,k G B R,k D K D,k E Q A,k A F T,k K T K,k K T O,k L A A,k D G F,k G B J,k D G E,k J I S,k G A R,k K F S,k G A G,k A O G,k O I R,k I T F,k K B B,k K E R,k L A K,k D M T,k E O J,k F G G,k F G I,k A D I,k O I S,k F Q Q,k I D B,k K M E,k F L O,k J M T,k I M F]),
  ([N B D G,P F I L,P G J O],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k D R M,k D I M,k A A L,k F F L,k A A Q,k D J S,k O F E,k D I O,k A R B,k I B A,k D K L,k K K S,k D B T,k B B A,k J K J,k D M J,k G B J,k I J G]), ([P E J K,P F J O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k D I M,k A A L,k D Q F,k F D A,k F F L,k A A Q,k D J I,k D I O,k G G E,k D K L,k G I O,k I Q M,k D B T,k B D K,k F G B,k K E K,k K J R,k O J A,k G B R,k A F K,k G A D,k O I T,k E Q A,k K F K,k K T O,k G D E,k G D I,k G B J,k K K E,k K M M,k A Q F,k K E D,k I T K])
]
private def rs32 : List (List Lit × List Cid) := [
  ([P F G L,P F J O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J B,k D I M,k A A L,k D Q F,k F D A,k F F L,k F G J,k A A Q,k A S A,k D I O,k G F L,k G F O,k G F R,k G G E,k D K L,k A R E,k D B T,k D E M,k B D K,k I J F,k K D I,k K E K,k K S S,k K K E,k K K S,k K M L,k O J A,k B G I,k G B J,k E M O,k O I T,k A Q F,k K M M,k I T K,k K E B]), ([P F J O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J B,k O J D,k B Q A,k D I M,k A A L,k D Q F,k E O S,k F D A,k F F L,k F G J,k D J L,k B O T,k D I O,k G G E,k B A T,k D B T,k D E M,k B D K,k J G B,k K D Q,k K E K,k K S S,k K J R,k O F E,k O J A,k B G I,k D M T,k A L J,k E E B,k E E D,k O I T,k A D I,k A L I,k K T O,k G T T,k D K D,k G E G,k K M Q,k A G R,k I J R,k F Q S,k D L D,k J F S,k K E D,k F L F,k I K O,k K S J,k G S M,k K B E,k D B A,k O I L,k E M O,k G R R]),
  ([N J K M,N E J K,P M Q R,P G I K],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k O E B,k O I K,k E M K,k E M L,k A T O,k D I M,k E O S,k D J L,k L F O,k D E B,k E L Q,k D I O,k G M J,k G R R,k B A T,k D K D,k J F S,k G A J]), ([N E J K,P M Q R,N F G L,P L Q R,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O J F,k A T O,k B I F,k D I M,k A A L,k E O S,k F G J,k D J L,k D M M,k E I S,k K S A,k D I O,k J R G,k I B A,k B A T,k D E M,k E Q A,k F T A,k F T I,k J G B,k K S S,k D L R,k A L I,k E I E,k D K D,k K B E,k G S M,k K S J,k G A O,k I K O,k F G A,k L F G,k G E I,k E M O,k J F M,k K D M,k F O I,k K M Q]),
  ([P G L M,P I K Q,P K R S,P G I K,P M Q R,P D G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k A M O,k B I F,k B R K,k A A L,k E O S,k D J L,k D M M,k I B A,k F T A,k F T I,k F T R,k D L R,k A L I,k F G A,k I E B,k D K D,k F O I,k F L Q,k K M O,k I O A,k J M Q]), ([N K Q R,P K R S,P G I K,P D G L,P I K M,P M Q R,N F G L,N J K Q],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k F B D,k F F B,k B R I,k A A L,k E O S,k F F L,k D J L,k D M M,k K A T,k I B A,k E Q A,k F T A,k F T I,k K T I,k D L R,k A L I,k O J I,k D K D,k E R L,k G E K,k L I J,k I K T,k F O F,k J M Q,k K M D]),
  ([P M Q R,P G I K,N F G L,P L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O J G,k B I F,k B Q A,k D G F,k D I M,k A A L,k D Q F,k E O S,k D J I,k D J L,k D M M,k E I S,k J S J,k B O T,k D G E,k D I O,k G E O,k G I Q,k I Q M,k I B A,k E I E,k B A T,k E Q A,k L F O,k G M D,k F T A,k F T I,k G A D,k K S F,k K D M,k D L R,k A L I,k K F I,k D K D,k F F D,k O J J,k G R R,k L F G,k J F S,k F M T,k I K T,k E R L,k G E K]), ([N I K Q,N D G I,P L Q R,N M Q R,N F G L,P F J M,P I J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k O E B,k O I K,k B Q A,k A L J,k D L R,k E E I,k D I M,k E O S,k F F L,k D J I,k D J L,k B O T,k A L I,k D I O,k K T I,k L A A,k B I R,k D K D,k B A T,k D E D,k J F S,k G A J,k I J R,k G E G,k J F I,k K D O,k D B R,k E O A,k F F J,k F F K,k I R L,k L G F,k F O F,k K M E,k K M K,k J M T,k I R T,k I M F,k I D A,k F L O]),
  ([P D I K,N M Q R,N F G L,P A D G,P I K Q,P F J M,P L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k B Q A,k F F R,k G M T,k B R K,k J G I,k A A L,k F G J,k F G K,k D J G,k D J I,k K S T,k A Q T,k D E K,k D G J,k E K O,k K S S,k B K T,k E I E,k E K K,k F M M,k A L I,k D K D,k A F T,k I J R,k I M E,k G B J,k G E G,k F L O,k J J F,k B M F,k K D O,k I D A,k K B E,k E O A,k F E J,k I R T,k G A L,k K K K,k E L R]), ([N I K M,P F J M,N F G L,P L Q R,N K Q R,N M Q R,N F M O,N D I K,N E I K],[k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k E F F,k I S O,k A A L,k D Q F,k E O S,k D J F,k D J I,k D J L,k D L M,k I S L,k A I F,k I S M,k J M Q,k E J M,k A B L,k E O A,k L G M,k L G O,k K D O,k K E J,k F O D,k K R T,k I Q J,k F M F,k E G M,k K G K]),
  ([N D G L,P I M Q,P L Q R,N M Q R,P G I L,N K M O,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k I Q R,k D I M,k B T A,k A A L,k E O S,k F G J,k D J F,k D J I,k D J J,k D J L,k D K D,k D I O,k D E K,k A I F,k I Q M,k J M D,k B A T,k K S S,k E M J,k B M T,k J F I,k E I E,k K S R,k G E G,k I Q Q,k K B F,k D E A,k E O J,k F G G,k A G R,k D J O,k D L M,k F G I,k K R T,k D L D,k I J Q,k F M F,k F L G,k I R E,k I L R,k K G M,k J M T]), ([P G I K,P L Q R,N F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O J K,k B Q A,k D I M,k A A L,k D Q F,k F F L,k F G J,k F G K,k D J J,k D M M,k F F R,k B O T,k D I O,k G E O,k D G J,k I B A,k B I S,k D E M,k E O T,k E Q A,k F T A,k K S S,k K T B,k L A A,k D L R,k E I E,k B G Q,k E I M,k O J L,k G R R,k O J M,k A J I,k O J O,k G R J,k O J Q,k F M S,k F O D,k K B E,k K K G,k F E J]),
  ([P I K M,P K M Q,P M R S,P L Q R,P D G I,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k B Q A,k D G Q,k D I M,k A A L,k D Q F,k E O S,k D J L,k D M M,k G T Q,k D G L,k I B A,k O F B,k E I L,k K T D,k I Q B,k B G B,k E J F,k E R D,k I B L,k I D D,k K J S,k F L O,k F T D,k I M I,k L B F,k J O G]), ([P D G L,N K Q R,N M Q R,N F G L,P L Q R],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k D D K,k O J R,k F F R,k G M D,k D I M,k A A L,k E O S,k F G J,k F G K,k D J I,k D J L,k D M M,k F G B,k F A K,k B M F,k D I O,k D E K,k I B A,k B A T,k K S S,k A F K,k G A D,k J G B,k E I E,k A F S,k K B E,k K D M,k F E J,k O I L,k L E G,k K D R,k A F F,k E I M,k K D O,k K F J,k E O A,k F F K,k O J S,k E Q E,k I S M,k I B E,k I M E,k A B F,k F L O]),
  ([N K Q R,N M Q R,P L Q R,N F G L],[k A A D,k A A G,k A A J,k A A K,k A A M,k O E B,k O I K,k O J R,k O J T,k D I M,k E O S,k F F L,k F G K,k D J L,k D I O,k D G J,k B A T,k J F I,k J G B,k O F E,k A L S,k E E D,k E E E,k L A A,k K T D,k O J Q]), ([P I K M,P D G I,P K M Q,P K Q R,P I M Q],[k A A G,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k B S A,k I A F,k A A L,k F G K,k D M M,k F S G,k L B G,k D G J,k I B A,k I B O,k K T D,k F T D,k E R D,k K J S])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N M Q R,P L Q R,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O J R,k O K A,k B Q A,k F F R,k D G F,k D I M,k A A L,k E O S,k F G K,k D J F,k D J L,k D M M,k E I S,k D E D,k D F E,k G T K,k G T Q,k D G E,k D I O,k A Q T,k D G J,k I B A,k D E E,k D F D,k E I L,k B A T,k E K L,k D B B,k B G B,k J G B,k F T I,k O I L,k B D L,k J L T,k A F F,k A L Q,k O F E,k B B F,k A F T,k G A R,k F T Q,k K D R,k A F S,k G B J,k B E A,k B F E,k E S B,k E T E,k J J D,k O K B,k E Q E,k E S J,k B B O,k F Q I,k I B E,k K J R,k K K A,k K K O,k K L S,k A B F,k D L S,k E L M,k J F E,k F L O,k L G E,k F M R,k I M B,k F L J,k J M E,k K L I,k K L L,k L F A,k F F K,k E I M,k K F E]), ([N I K M,P M Q R,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k E Q E,k F A I,k F A J,k A A L,k D Q F,k K S E,k L F O,k A Q T,k G F B,k E K J,k K L S]),
  ([P K Q R,P D G I,N I L R,P I K M,P M Q R,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k L A M,k L F G,k D I M,k L I M,k A A L,k E O S,k D J L,k D M M,k D A J,k D I O,k L A O,k J M S,k I B A,k E I L,k B A T,k A L Q,k A F F,k B G B,k F T R,k B D L,k E R L,k E R D,k G E K,k I K S,k I K T,k J F E,k J F S,k K K O,k L B G,k F T D]), ([P G I L,P D G I,P M Q R],[k A A D,k A A G,k A A J,k A A M,k A A O,k O I K,k O J E,k A A L,k D Q F,k D M M,k E I S,k G E Q,k I B A,k E Q A,k F T B,k F T D,k K S J,k L B I,k G E K,k E Q O,k I K R]),
  ([P D G I,P L Q R,N F G L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O F E,k O J R,k O K D,k B Q A,k D G F,k D I M,k A A L,k E O S,k F G J,k D J L,k D M M,k E I S,k O K E,k O K G,k G T Q,k D G E,k D I O,k A Q T,k I B A,k E Q K,k K J R,k E I L,k B A T,k D E M,k F Q G,k I B E,k I B G,k B G B,k J F I,k J G B,k K S S,k B D L,k A F K,k G A D,k F O L,k E I E,k E K K,k A F S,k O K F,k K D M,k K F I,k F T I,k A B F,k E R I,k J O I,k F F B,k F F D,k A M J,k D L S,k F L O,k A O T,k A M I,k I M A,k D K G,k J M A,k K L K,k K L O,k F L J,k L I J,k B T B,k E R L,k I L M,k F M T,k F L K,k F G A]), ([P L Q R,N F G L],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O J R,k O K D,k O K I,k D I M,k E O S,k F G J,k D J I,k D J L,k E I S,k D L R,k E E D,k I O T,k O I L,k D I O,k I O R,k D K D,k B A T,k D E M,k J G B,k K S S,k E I E,k K B E,k G S M,k K S J,k G A O,k I K O,k F G A,k L F G,k G E I,k E M O,k J F M,k K D M,k F O I,k K M Q]),
  ([N F G L],[k A A D,k A A K,k A A M,k O E B,k O K J,k F F L,k E R R,k K T O,k O F E,k E E D]), ([P M Q R,N D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k B Q A,k A L J,k D L R,k E E D,k D I E,k E E I,k D I M,k A A L,k D Q F,k E O S,k F F L,k F G J,k D J I,k D J L,k D M M,k D T E,k E I S,k E J B,k B O T,k A L I,k D I D,k D I O,k G F L,k G F R,k I Q S,k K T O,k J L S,k I D B,k L D A,k B I R,k D K D,k B A T,k D E M,k K M M,k F L O,k B K S,k K L Q,k F Q K,k K S S,k J F M,k B K D,k G A O,k E I E,k F O G,k L B D,k K S J,k L F O,k A G T,k F S J,k E R E,k K S F,k I L A,k I E K,k I K T,k K E B,k K F M,k J F E,k J M Q,k F F D,k K M L,k K M D,k E M O,k I O R]),
  ([P J K M,P I M R,N F G I],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k E G D,k E Q A,k D I M,k D Q F,k F G J,k A A Q,k B B K,k A R I,k J S I,k D I O,k G F Q,k G F R,k A R S,k D K O,k D E M,k F B R,k K S S,k G E B,k E I E,k L A K,k K B B,k F G I,k K M E]), ([N K Q R,N F M O,N I K M,P I J O,P G I K,P K M Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k B I F,k A A L,k D Q F,k F F L,k A A Q,k D M M,k J S I,k K T I,k K T O,k I B A,k I D B,k D K O,k B J K,k F T I,k F L O,k B J J,k A L I,k I M L,k D K D,k E L R,k I M E,k O I Q,k I S L,k L G O,k E J M]),
  ([N D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k O K L,k B Q A,k A L J,k E E B,k E E D,k E E I,k D I M,k A A L,k D Q F,k E O S,k F F L,k F G K,k D J I,k D J L,k D M M,k B O T,k A L I,k D I O,k G E Q,k G F O,k G F R,k K T O,k L A A,k D G J,k I D B,k B I R,k D K D,k B A T,k K T B,k F L O,k F Q K,k J F D,k B G Q,k E I M,k I M F,k K M J,k J M T,k O K M,k F E J,k O I L,k K K G,k O K O,k K M L,k K D G,k D B Q,k E O A,k F F K,k I R L,k K M E]), ([P L M Q,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k O K Q,k B Q A,k D F E,k G T K,k D I M,k K S Q,k A A L,k D Q F,k E O S,k F G K,k D J L,k D M M,k D T E,k B O T,k K S T,k D F D,k E I F,k D I O,k L F J,k A Q T,k G F R,k I B A,k I D B,k I K A,k B A T,k D G K,k D G E,k E K L,k E K O,k K M L,k F T A,k G Q T,k F T I,k K M G,k B K T,k J F E,k D D L,k J L T,k F Q K,k F T O,k F L O,k A G T,k I K S,k I L A,k E R D,k E R E,k K T D,k L F O,k E Q E,k E S B,k F Q F,k I B E,k I M B,k K K A,k J M E,k E F A,k L G E,k F L J,k K L I,k K L L,k L F A,k F F K,k E I M,k K F E]),
  ([P K Q R],[k A A E,k A A G,k A A J,k A A M,k A A O,k O I K,k O J E,k O K K,k O K Q,k O K R,k L F G,k A A L,k D Q F,k D M M,k F F R,k I Q S,k I B A,k O K G,k A F F,k F A M,k G A O]), ([P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k O K Q,k O K S,k K S Q,k A A L,k D Q F,k E O S,k F G J,k D J L,k D M M,k D T E,k O K G,k D D J,k A Q T,k G F L,k I Q S,k D E K,k I B A,k I D B,k I K A,k B B Q,k F A Q,k F G B,k J R L,k K S S,k A F F,k A Q R,k I B E,k F L O,k B K T,k E K K,k G A R,k F Q K,k K J O,k K K M,k E R I,k F F B,k F F D,k I M A,k J M A,k K L K,k K L R,k F L J,k F R D,k F L I,k L I J,k E S T]),
  ([N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k O K S,k O K T,k B Q A,k F A O,k F A Q,k A A L,k F G J,k F G K,k D J I,k D M M,k F F R,k K T A,k A Q T,k D E K,k I B A,k I D B,k B T D,k E K Q,k K S S,k F L O,k B K T,k E K K,k F Q K,k F T I,k K J G,k K J O,k E R I,k F E J,k L E G,k I M A,k K J S,k E E M,k I R T,k K J Q,k E O A]), ([],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A O,k O E B,k O I K,k O J E,k O K K,k O K Q,k O K S,k O K T,k O L A,k B Q A,k A A L,k D Q F,k F F L,k F G J,k F G K,k D M M,k E J B,k B O T,k G E Q,k D E K,k D G J,k I B A,k I D B,k E O T,k E Q A,k K S S,k F T A,k K T B,k K T O,k L A A,k L D A,k E I E,k E Q E,k E I M,k F L O,k F T F,k F T G,k I L T,k K B B,k K F B,k F E J,k F F K,k K D F,k O J S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))) (.node (.node (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24)))) (.node (.node (.node (.leaf rs25) (.leaf rs26)) (.node (.leaf rs27) (.leaf rs28))) (.node (.node (.leaf rs29) (.leaf rs30)) (.node (.leaf rs31) (.node (.leaf rs32) (.leaf rs33))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7.1⟩
  have he8 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p7.2⟩
  have he9 : EvalCl fn [N I L Q,N E F G] := by by_contra hne; exact p8 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 3 4 5 <;> first | rfl | exact absurd ⟨N E F G, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p9⟩
  have he11 : EvalCl fn [P E F J] := ⟨P E F J, List.Mem.head _, p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1.main
