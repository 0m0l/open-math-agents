import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2310 original clauses, 443
learned clauses, 13729 unit-propagation hints, max 93 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [P D E F], [N R S T]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m3F A B D F, .m3T A B D G, .m3F A B D I, .m1F A B D J, .m2F A B E F,
  .m3F A B E F, .m3F A B E J, .m1F A B E K, .m3F A B E K, .m3F A B E O, .m1T A B F G, .m3F A B F K, .m1T A D E F,
  .m3T A D E F, .m1T A D F G, .m3T A D F G, .m3T A D G I, .m3F A D G J, .m2T A E F G, .m3T A E F G, .m1F A E F J,
  .m3F A E F J, .m3F A E F K, .m3F A E J K, .m3F A E J M, .m3F A E J O, .m3F A F J K, .m3F A F J O, .m3F A K L M
]
private def sp1 : List (OrigSpec) := [
  .m3F A K M O, .m1F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E I, .m2F B D E J, .m3F B D E J,
  .m1F B D E K, .m2F B D E K, .m3F B D E K, .m3F B D E M, .m1T B D F G, .m3T B D F G, .m1F B D F I, .m3T B D F I,
  .m3F B D F J, .m1F B D G I, .m2F B D G I, .m3F B D G I, .m3T B D G I, .m3F B D G J, .m1F B D I J, .m3F B D I J,
  .m3F B D I K, .m1T B D J L, .m1T B E F G, .m3F B E F G, .m3T B E F G, .m1T B E F J, .m3F B E F J, .m3T B E F J
]
private def sp2 : List (OrigSpec) := [
  .m2F B E F K, .m3F B E F K, .m2F B E F M, .m3F B E F M, .m3T B E F M, .m3T B E F R, .m1F B E G J, .m3T B E G J,
  .m3F B E G O, .m1F B E I J, .m1F B E J K, .m3F B E J K, .m2T B E J M, .m3F B E J M, .m3F B E J O, .m2T B E K M,
  .m2F B E M O, .m3F B E M O, .m3F B E O R, .m3F B F G J, .m3F B F G K, .m1F B F I J, .m2F B F J K, .m3F B F J K,
  .m1T B F J M, .m3T B F J M, .m2T B F K M, .m1F B F M O, .m3F B F M R, .m1F B G I J, .m2F B G J K, .m1F B G J M
]
private def sp3 : List (OrigSpec) := [
  .m3T B G J M, .m1F B G K M, .m3T B I K L, .m3F B K L M, .m3F B K M O, .m1T D E F G, .m2T D E F G, .m3T D E F G,
  .m1T D E F I, .m1T D E F J, .m2F D E F J, .m3T D E F J, .m1T D E F K, .m3T D E F K, .m2T D E F L, .m1T D E F M,
  .m3T D E F M, .m3T D E F R, .m1F D E G I, .m2T D E G I, .m1F D E G J, .m2T D E G J, .m3F D E G J, .m1F D E G L,
  .m1T D E G L, .m2T D E G L, .m1F D E I J, .m2T D E I L, .m3F D E J K, .m1T D E K L, .m2T D E K L, .m3T D E K L
]
private def sp4 : List (OrigSpec) := [
  .m1F D E M O, .m3F D E O R, .m2F D F G I, .m3F D F G I, .m2F D F G J, .m2T D F G L, .m1F D F I J, .m2T D F I L,
  .m2F D F I M, .m2F D F J K, .m3F D F J K, .m3F D F J M, .m3T D F J M, .m1T D F J O, .m1T D F L O, .m1F D G I J,
  .m1T D G I J, .m3T D G I J, .m2F D G I K, .m3F D G I K, .m1F D G I L, .m2F D G I L, .m2T D G I L, .m3F D G I L,
  .m3T D G I L, .m1F D G I M, .m1F D G I O, .m2T D G I O, .m1T D G J K, .m2F D G J K, .m3F D G J K, .m1T D G J L
]
private def sp5 : List (OrigSpec) := [
  .m2T D G J L, .m3T D G J L, .m1T D G J M, .m3T D G J M, .m3T D G J O, .m1T D G K L, .m3T D G K M, .m1F D G L M,
  .m1T D G L O, .m3T D G L O, .m3T D G M O, .m2T D I J L, .m1T D I K L, .m2T D I K L, .m3T D I K M, .m3T D I L M,
  .m2T D I L O, .m3T D I L O, .m3T D I M O, .m3F D K L M, .m3F D K M O, .m3F D K O Q, .m3F D K Q R, .m3F D M O Q,
  .m3F D M Q R, .m1F E F G I, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m3T E F G J, .m3F E F G M, .m1F E F I J
]
private def sp6 : List (OrigSpec) := [
  .m2F E F I L, .m3F E F I M, .m1F E F J K, .m2F E F J K, .m3F E F J K, .m1F E F J M, .m2F E F J M, .m3F E F J M,
  .m3T E F J M, .m2F E F J O, .m3F E F J O, .m1F E F K M, .m1T E F K M, .m2F E F K M, .m3F E F K M, .m1F E F K O,
  .m3F E F K O, .m2F E F K R, .m3F E F K R, .m3F E F L M, .m1F E F M O, .m2F E F M O, .m3F E F M O, .m2F E F M R,
  .m3F E F M R, .m2F E F M T, .m3F E F M T, .m3F E F O R, .m3F E F Q R, .m1F E G I M, .m3F E G I M, .m1F E G I O
]
private def sp7 : List (OrigSpec) := [
  .m2F E G J K, .m3T E G J M, .m1T E G K M, .m2T E G K M, .m2F E G K R, .m3F E G K R, .m2F E I L M, .m1F E J K M,
  .m2F E J K M, .m2T E J K M, .m3F E J K M, .m1F E J K O, .m2F E J K O, .m3F E J K O, .m1F E J M O, .m2F E J M O,
  .m3F E J M O, .m1F E K L M, .m3F E K L M, .m1F E K L O, .m1F E K M O, .m2F E K M O, .m3F E K M O, .m3T E M O R,
  .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M
]
private def sp8 : List (OrigSpec) := [
  .m3F F G I M, .m1F F G I O, .m2T F G J K, .m1F F G J L, .m1F F G J M, .m2F F G J M, .m2F F G L M, .m2T F I J K,
  .m1F F I J L, .m1F F I J M, .m2T F I J M, .m1F F I K M, .m2F F I K M, .m2F F I L M, .m2T F I L O, .m2T F I M Q,
  .m3T F I M Q, .m3F F I M R, .m2T F I O Q, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O,
  .m3F F J K O, .m1F F J K Q, .m2F F J K R, .m3F F J K R, .m2F F J K T, .m3F F J K T, .m2F F J L M, .m3F F J L M
]
private def sp9 : List (OrigSpec) := [
  .m2T F J L Q, .m1F F J M O, .m1T F J M O, .m2F F J M O, .m2T F J M O, .m3F F J M O, .m2T F J M Q, .m3T F J M Q,
  .m2T F J O Q, .m2F F J Q R, .m3F F K L M, .m3F F K L O, .m3F F K L R, .m1F F K M O, .m2F F K M O, .m2T F K M O,
  .m3F F K M O, .m3T F K M O, .m2F F K M Q, .m3F F K M Q, .m3F F K M R, .m2F F K O Q, .m3F F K O Q, .m1F F K O R,
  .m3F F K O R, .m3T F K O R, .m3F F K Q R, .m2F F K R S, .m3F F K R S, .m1T F L M O, .m2T F L M O, .m3T F L M O
]
private def sp10 : List (OrigSpec) := [
  .m1F F M O Q, .m2T F M O Q, .m3F F M O R, .m1F F M Q R, .m1F F O Q R, .m3F F O Q R, .m3F F O Q S, .m2F F O R S,
  .m2T F O R S, .m3F F O R S, .m3T F O R S, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m1F G I J L, .m2T G I J L,
  .m2F G I J O, .m3F G I J O, .m1T G I K L, .m3T G I K L, .m1F G I L M, .m3T G I L O, .m2T G I L Q, .m3F G I L Q,
  .m3T G I L Q, .m1T G I L R, .m1T G I M O, .m2T G I M O, .m3T G I M O, .m3T G I M Q, .m1T G I O Q, .m2T G I O Q
]
private def sp11 : List (OrigSpec) := [
  .m3T G I O Q, .m2T G I Q S, .m3T G I Q S, .m2T G I R S, .m3T G I R S, .m2T G J K L, .m3T G J K L, .m1F G J K M,
  .m3F G J K M, .m3T G J K M, .m1T G J K O, .m3T G J K O, .m1T G J K Q, .m2F G J K R, .m3F G J K R, .m3T G J K R,
  .m1F G J L M, .m2T G J L O, .m2T G J M O, .m2F G K L M, .m1T G L M O, .m3T G L M O, .m3T G L M Q, .m3T G L Q R,
  .m3T G M O Q, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O
]
private def sp12 : List (OrigSpec) := [
  .m1T I J K Q, .m3T I J K Q, .m2T I J K R, .m3T I J K R, .m2T I J K S, .m3T I J K S, .m1T I J L O, .m2T I J L O,
  .m2T I J L Q, .m3T I J L Q, .m1T I J M O, .m3T I J M O, .m1T I J M Q, .m3T I J O Q, .m2F I K L M, .m3T I K M O,
  .m1T I K M Q, .m2F I K M Q, .m3F I K M Q, .m3T I K M Q, .m3F I K O R, .m3F I K O S, .m3F I K Q R, .m2T I L M O,
  .m3T I L M O, .m1T I L M Q, .m1T I L O Q, .m3T I L O Q, .m1T I O Q R, .m3F I O Q R, .m1T J K L M, .m3T J K L M
]
private def sp13 : List (OrigSpec) := [
  .m1T J K L Q, .m1T J K L R, .m1F J K M O, .m1T J K M O, .m2F J K M O, .m1F J K M Q, .m3F J K M Q, .m1T J K M R,
  .m2F J K M R, .m3F J K M R, .m3T J K M R, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O R, .m1T J K O R,
  .m2F J K O R, .m3F J K O R, .m3T J K O R, .m3F J K O S, .m3F J K O T, .m3F J K Q R, .m3F J K R T, .m1F J L M Q,
  .m1F J M O Q, .m1T J M O Q, .m3T J M O Q, .m1F J M O R, .m1T J M O R, .m2F J M O R, .m3F J M O R, .m2F J M Q R
]
private def sp14 : List (OrigSpec) := [
  .m1F J O Q R, .m3F J O Q R, .m2F J O R S, .m3F J O R S, .m2F K L M Q, .m2F K L R S, .m2T K M O Q, .m3T K M O Q,
  .m2F K M O R, .m2T K M O R, .m1T K M O S, .m2T K M O T, .m2F K M Q R, .m2F K M Q S, .m2F K M R S, .m2T K M R S,
  .m2F K O Q R, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m3T K O R S, .m3F K O S T, .m2T K Q R S, .m2F K R S T,
  .m1T L M O Q, .m2F L M O Q, .m2T L M O Q, .m3T L M O Q, .m3T L M O R, .m3T L M O S, .m2T L M Q R, .m2T L M Q S
]
private def sp15 : List (OrigSpec) := [
  .m2T L M R S, .m2F L O Q R, .m3F L O Q R, .m2T L O R S, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m2F M O Q S,
  .m3F M O Q S, .m1F M O R S, .m2F M O R S, .m3F M O R S, .m2T M Q R S, .m3T M Q R T, .m3F M Q S T, .m2F M R S T,
  .m1F O Q R S, .m1T O Q R S, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m3F O Q S T, .m2F O R S T, .m1F Q R S T,
  .m2F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F L, .k5 A B D G I, .k5 A B D G L, .k5 A B D G M, .k5 A B D G O
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D I L, .k5 A B D I O, .k5 A B D K L, .k5 A B D K M, .k5 A B E F G, .k5 A B E F I, .k5 A B E F M, .k5 A B E F O,
  .k5 A B E F R, .k5 A B E G I, .k5 A B E G J, .k5 A B E G L, .k5 A B E J L, .k5 A B E J M, .k5 A B F G L, .k5 A B G I L,
  .k5 A B G K L, .k5 A B G M Q, .k5 A D E F G, .k5 A D E J M, .k5 A D F G L, .k5 A D F J L, .k5 A D F L Q, .k5 A D G I L,
  .k5 A D G I O, .k5 A D G I Q, .k5 A D G J K, .k5 A D G K L, .k5 A D G K O, .k5 A D G L Q, .k5 A D G O Q, .k5 A D I K L
]
private def sp17 : List (OrigSpec) := [
  .k5 A D I L S, .k5 A D J K L, .k5 A D J L Q, .k5 A E F G L, .k5 A E F G M, .k5 A E F I L, .k5 A E F J M, .k5 A E F O Q,
  .k5 A E G L O, .k5 A F G L R, .k5 A F G O Q, .k5 A F J M Q, .k5 A G I K L, .k5 A G I L O, .k5 A G I M Q, .k5 A G I O Q,
  .k5 A I J K L, .k5 B D F G L, .k5 B D F J L, .k5 B D F J M, .k5 B D F K L, .k5 B D F K M, .k5 B D F K R, .k5 B D F M O,
  .k5 B D F M Q, .k5 B D G I K, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q, .k5 B D G I S, .k5 B D G J L, .k5 B D G J M
]
private def sp18 : List (OrigSpec) := [
  .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q, .k5 B D G L R, .k5 B D G L S, .k5 B D G M O, .k5 B D G M Q, .k5 B D I J K,
  .k5 B D I K L, .k5 B D I L O, .k5 B D I L Q, .k5 B D I L S, .k5 B D I M O, .k5 B D I M Q, .k5 B D I O Q, .k5 B D I O R,
  .k5 B D J K L, .k5 B D J L O, .k5 B D J L Q, .k5 B D J O Q, .k5 B D L M O, .k5 B D L O Q, .k5 B D M O Q, .k5 B E F G J,
  .k5 B E F G K, .k5 B E F G L, .k5 B E F G M, .k5 B E F G O, .k5 B E F I L, .k5 B E F I O, .k5 B E F I Q, .k5 B E F J L
]
private def sp19 : List (OrigSpec) := [
  .k5 B E F J M, .k5 B E F J O, .k5 B E F K L, .k5 B E F K M, .k5 B E F K O, .k5 B E F K R, .k5 B E F L O, .k5 B E F L Q,
  .k5 B E F M O, .k5 B E F M Q, .k5 B E F O Q, .k5 B E G I L, .k5 B E G J L, .k5 B E G J M, .k5 B E G K M, .k5 B E G K O,
  .k5 B E G K R, .k5 B E G M Q, .k5 B E G Q S, .k5 B E I M Q, .k5 B E I O Q, .k5 B E I Q S, .k5 B E J K L, .k5 B E J K O,
  .k5 B E J L O, .k5 B E J M O, .k5 B E J M Q, .k5 B E J O Q, .k5 B F I L O, .k5 B F I M O, .k5 B F I M Q, .k5 B F I O Q
]
private def sp20 : List (OrigSpec) := [
  .k5 B F J M Q, .k5 B F M O Q, .k5 B G I K L, .k5 B G I M Q, .k5 B G I O Q, .k5 B G J K L, .k5 B G J K M, .k5 B G J K O,
  .k5 B G K M O, .k5 B G M O Q, .k5 B G M Q S, .k5 B I J K L, .k5 B I J K R, .k5 B I K R S, .k5 B I L O Q, .k5 B I L Q S,
  .k5 B I L R S, .k5 B J K M Q, .k5 B J K O Q, .k5 B J L O Q, .k5 B J M O Q, .k5 B K M O Q, .k5 B O Q S T, .k5 D E F G J,
  .k5 D E F G K, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O, .k5 D E F I L, .k5 D E F I M, .k5 D E F I Q, .k5 D E F J L
]
private def sp21 : List (OrigSpec) := [
  .k5 D E F J M, .k5 D E F J O, .k5 D E F J Q, .k5 D E F J R, .k5 D E F K L, .k5 D E F K M, .k5 D E F K O, .k5 D E F K Q,
  .k5 D E F K R, .k5 D E F K S, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M O, .k5 D E F M Q, .k5 D E F M R, .k5 D E F M T,
  .k5 D E F O Q, .k5 D E F O R, .k5 D E F O T, .k5 D E F R S, .k5 D E G I L, .k5 D E G I O, .k5 D E G J L, .k5 D E G J M,
  .k5 D E G J O, .k5 D E G J Q, .k5 D E G K M, .k5 D E G K O, .k5 D E G K R, .k5 D E G L Q, .k5 D E G M O, .k5 D E G M Q
]
private def sp22 : List (OrigSpec) := [
  .k5 D E G O Q, .k5 D E G O R, .k5 D E G Q S, .k5 D E I K L, .k5 D E I L Q, .k5 D E I M O, .k5 D E I M Q, .k5 D E I O Q,
  .k5 D E J K L, .k5 D E J K R, .k5 D E J L O, .k5 D E J M O, .k5 D E J M Q, .k5 D E J M R, .k5 D E J O Q, .k5 D E J O R,
  .k5 D E K M O, .k5 D E K O R, .k5 D E L M O, .k5 D E L O Q, .k5 D E M O Q, .k5 D E M O R, .k5 D F G O Q, .k5 D F G R S,
  .k5 D F I J K, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F I Q S, .k5 D F J L O
]
private def sp23 : List (OrigSpec) := [
  .k5 D F J M O, .k5 D F J M Q, .k5 D F J O Q, .k5 D F K O R, .k5 D F L M O, .k5 D F L O Q, .k5 D F L R S, .k5 D F M O Q,
  .k5 D F O Q S, .k5 D F O R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I K Q, .k5 D G I K R, .k5 D G I K S, .k5 D G I L O,
  .k5 D G I L Q, .k5 D G I L R, .k5 D G I L S, .k5 D G I M O, .k5 D G I M Q, .k5 D G I O Q, .k5 D G I Q S, .k5 D G I R S,
  .k5 D G J K L, .k5 D G J K M, .k5 D G J L O, .k5 D G J L Q, .k5 D G J M O, .k5 D G J M Q, .k5 D G J O Q, .k5 D G J Q S
]
private def sp24 : List (OrigSpec) := [
  .k5 D G K M O, .k5 D G L M O, .k5 D G L M R, .k5 D G L O Q, .k5 D G L O R, .k5 D G L Q R, .k5 D G L R S, .k5 D G M O Q,
  .k5 D G M Q S, .k5 D G O Q S, .k5 D G O R S, .k5 D I J K L, .k5 D I J K O, .k5 D I J K Q, .k5 D I J K R, .k5 D I J K S,
  .k5 D I K R S, .k5 D I L M O, .k5 D I L O Q, .k5 D I L Q S, .k5 D I L R S, .k5 D I L S T, .k5 D I M O Q, .k5 D I M O R,
  .k5 D I M Q S, .k5 D I M R S, .k5 D I O Q S, .k5 D I O R S, .k5 D J K M O, .k5 D J K M Q, .k5 D J K O Q, .k5 D J K O R
]
private def sp25 : List (OrigSpec) := [
  .k5 D J L O Q, .k5 D J L Q S, .k5 D J L R S, .k5 D J M O Q, .k5 D L M O Q, .k5 D M Q S T, .k5 E F J L Q, .k5 E F J M Q,
  .k5 E F M O Q, .k5 E G I M Q, .k5 E G I Q S, .k5 E G J K L, .k5 E I J K L, .k5 E I J K R, .k5 E I M O Q, .k5 E J M O Q,
  .k5 E K M Q S, .k5 E K M R S, .k5 E K O R S, .k5 E L M O R, .k5 F G J K L, .k5 F G L R S, .k5 F G O R S, .k5 F G Q R S,
  .k5 F I J K L, .k5 F I J K M, .k5 F I J K Q, .k5 F I J K R, .k5 F I J K T, .k5 F I L M O, .k5 F I L O Q, .k5 F I M O Q
]
private def sp26 : List (OrigSpec) := [
  .k5 F I M Q S, .k5 F I O Q S, .k5 F J M O Q, .k5 F J M Q S, .k5 F J M R S, .k5 F J Q R T, .k5 F K M O Q, .k5 F K O R S,
  .k5 F K Q R S, .k5 F L M O Q, .k5 F L M O R, .k5 F L O R S, .k5 F L Q R S, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O,
  .k5 G I J K R, .k5 G I J K T, .k5 G I J M O, .k5 G I J M Q, .k5 G I K R S, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q,
  .k5 G I L Q S, .k5 G I L R S, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q S, .k5 G I M R S, .k5 G I O Q S, .k5 G I O R S
]
private def sp27 : List (OrigSpec) := [
  .k5 G I Q R S, .k5 G I Q R T, .k5 G I Q S T, .k5 G J K L O, .k5 G J K L Q, .k5 G J K L R, .k5 G J K L S, .k5 G J K M O,
  .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S, .k5 G J K M T, .k5 G J K O Q, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q S,
  .k5 G J K R S, .k5 G J K R T, .k5 G J L M O, .k5 G J L O Q, .k5 G J L O R, .k5 G J L Q R, .k5 G J L Q S, .k5 G J L R S,
  .k5 G J M O Q, .k5 G J M O R, .k5 G J M Q S, .k5 G J M R S, .k5 G J O Q S, .k5 G J O R S, .k5 G J Q R S, .k5 G K M O Q
]
private def sp28 : List (OrigSpec) := [
  .k5 G K O R S, .k5 G K Q R S, .k5 G L M O Q, .k5 G L M O R, .k5 G L M Q S, .k5 G L M R S, .k5 G L O R S, .k5 G L Q R S,
  .k5 G L Q R T, .k5 G L Q S T, .k5 G M O Q R, .k5 G M O R S, .k5 G M Q S T, .k5 G O Q S T, .k5 I J K L M, .k5 I J K L O,
  .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S,
  .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K R T
]
private def sp29 : List (OrigSpec) := [
  .k5 I J L M O, .k5 I J L M Q, .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S, .k5 I J L Q S, .k5 I J L R S, .k5 I J M O Q,
  .k5 I J M O R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q S, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T,
  .k5 I K M O Q, .k5 I K M O R, .k5 I K M Q S, .k5 I K M R S, .k5 I K O Q S, .k5 I K O R S, .k5 I K Q R S, .k5 I K Q R T,
  .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M Q S, .k5 I L M R S, .k5 I L O Q S, .k5 I L O R S, .k5 I L Q R S
]
private def sp30 : List (OrigSpec) := [
  .k5 I L Q R T, .k5 I L Q S T, .k5 I M O R S, .k5 I M Q S T, .k5 I O Q S T, .k5 J K M Q S, .k5 J M O Q S, .k5 J M O Q T,
  .k5 J M O R S, .k5 J M Q R S, .k5 J M Q R T, .k5 J O Q S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O R S, .k5 K M O R T,
  .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M Q R S,
  .k5 L M Q R T, .k5 L M Q S T, .k5 L O Q S T, .k5 M O Q S T, .k6 A B D E I J, .k6 A B D E J K, .k6 A B D E K M, .k6 A B D E K O
]
private def sp31 : List (OrigSpec) := [
  .k6 A B D E K R, .k6 A B D E K T, .k6 A B D E L R, .k6 A B D E M O, .k6 A B D E M R, .k6 A B D E M T, .k6 A B D E O R, .k6 A B D E O T,
  .k6 A B D E R S, .k6 A B D E R T, .k6 A B D F I J, .k6 A B D F J K, .k6 A B D F K M, .k6 A B D F K O, .k6 A B D F K R, .k6 A B D G I J,
  .k6 A B D G I K, .k6 A B D G J M, .k6 A B D I J Q, .k6 A B D I J R, .k6 A B D I J T, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J K R,
  .k6 A B D J K T, .k6 A B E F G I, .k6 A B E F I J, .k6 A B E F J K, .k6 A B E F K M, .k6 A B E F K O, .k6 A B E F K R, .k6 A B E F K T
]
private def sp32 : List (OrigSpec) := [
  .k6 A B E F M O, .k6 A B E F M R, .k6 A B E F M S, .k6 A B E F M T, .k6 A B E F O R, .k6 A B E F O S, .k6 A B E F O T, .k6 A B E F Q R,
  .k6 A B E F R S, .k6 A B E F R T, .k6 A B E F S T, .k6 A B E G I J, .k6 A B E J K M, .k6 A B E J K O, .k6 A B E J K R, .k6 A B E J K T,
  .k6 A B E J M O, .k6 A B E K M O, .k6 A B E K R S, .k6 A B E M O R, .k6 A B E M O T, .k6 A B E M R S, .k6 A B E M R T, .k6 A B E O R S,
  .k6 A B E R S T, .k6 A B F J K O, .k6 A B F J K R, .k6 A B F M Q R, .k6 A B F M R T, .k6 A B F O R T, .k6 A B F R S T, .k6 A B J M O R
]
private def sp33 : List (OrigSpec) := [
  .k6 A B J M O T, .k6 A B K M O R, .k6 A B K M Q R, .k6 A B K R S T, .k6 A B M O Q R, .k6 A B M R S T, .k6 A B O R S T, .k6 A D E J K R,
  .k6 A D E J M O, .k6 A D E K R S, .k6 A D E M O R, .k6 A D E M O T, .k6 A D E M Q R, .k6 A D E O R S, .k6 A D E R S T, .k6 A D F J K M,
  .k6 A D F J K R, .k6 A D F J K T, .k6 A D F R S T, .k6 A D G J K M, .k6 A D G J K R, .k6 A D G J M R, .k6 A D G J O R, .k6 A D J K M R,
  .k6 A D J O Q R, .k6 A E F I K R, .k6 A E F J K M, .k6 A E F J K O, .k6 A E F J K R, .k6 A E F J K T, .k6 A E F J M O, .k6 A E F K M O
]
private def sp34 : List (OrigSpec) := [
  .k6 A E F K M R, .k6 A E F K M T, .k6 A E F K O T, .k6 A E F K R S, .k6 A E F K R T, .k6 A E F M O R, .k6 A E F M O T, .k6 A E F M Q R,
  .k6 A E F M R T, .k6 A E F O R T, .k6 A E F Q R T, .k6 A E F R S T, .k6 A E J M O R, .k6 A E J M Q R, .k6 A E J O Q R, .k6 A E K M O R,
  .k6 A E K M Q R, .k6 A E K M Q S, .k6 A E K O Q R, .k6 A E K R S T, .k6 A E M O Q R, .k6 A E M Q S T, .k6 A E M R S T, .k6 A E O Q S T,
  .k6 A E O R S T, .k6 A F J M O R, .k6 A F J M Q R, .k6 A F J O Q R, .k6 A F K O Q R, .k6 A F K O Q S, .k6 A F K R S T, .k6 A F M O Q R
]
private def sp35 : List (OrigSpec) := [
  .k6 A F M R S T, .k6 A F O Q R T, .k6 A F O Q S T, .k6 A F O R S T, .k6 A K M O Q R, .k6 A K M Q S T, .k6 A K O Q R T, .k6 A K O Q S T,
  .k6 A K O R S T, .k6 A M O Q S T, .k6 A M O R S T, .k6 B D E G I J, .k6 B D E G J K, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K R,
  .k6 B D E J K T, .k6 B D E J L M, .k6 B D E J M O, .k6 B D E J M R, .k6 B D E K M O, .k6 B D E K O S, .k6 B D E K O T, .k6 B D E K R S,
  .k6 B D E M O R, .k6 B D E M O T, .k6 B D E M R S, .k6 B D E M R T, .k6 B D E O R S, .k6 B D E O R T, .k6 B D E R S T, .k6 B D F G I J
]
private def sp36 : List (OrigSpec) := [
  .k6 B D F G I K, .k6 B D F I M R, .k6 B D F J K M, .k6 B D F J K O, .k6 B D F J K R, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F J L M,
  .k6 B D F J M O, .k6 B D F K Q S, .k6 B D F K R S, .k6 B D F M O R, .k6 B D G I J M, .k6 B D G I J Q, .k6 B D G I J R, .k6 B D G J K M,
  .k6 B D G J K O, .k6 B D G J K R, .k6 B D G J K T, .k6 B D K M O R, .k6 B D K M Q R, .k6 B D K Q S T, .k6 B D K R S T, .k6 B D M R S T,
  .k6 B E F G I J, .k6 B E F G I K, .k6 B E F G I L, .k6 B E F J K M, .k6 B E F J K O, .k6 B E F J K Q, .k6 B E F J K R, .k6 B E F J K T
]
private def sp37 : List (OrigSpec) := [
  .k6 B E F J L M, .k6 B E F J Q R, .k6 B E F K M O, .k6 B E F K M R, .k6 B E F K M T, .k6 B E F K O R, .k6 B E F K O T, .k6 B E F K Q R,
  .k6 B E F K R S, .k6 B E F K R T, .k6 B E F M O Q, .k6 B E F M O R, .k6 B E F M O T, .k6 B E F M Q R, .k6 B E F M R S, .k6 B E F M R T,
  .k6 B E F O Q R, .k6 B E F O R S, .k6 B E F O R T, .k6 B E F Q R T, .k6 B E F R S T, .k6 B E J K M O, .k6 B E J K M R, .k6 B E J K M T,
  .k6 B E J K O R, .k6 B E J K O T, .k6 B E J K Q R, .k6 B E J M O R, .k6 B E J M O T, .k6 B E J M Q R, .k6 B E K M O R, .k6 B E K M Q R
]
private def sp38 : List (OrigSpec) := [
  .k6 B E K O Q R, .k6 B E K O Q S, .k6 B E K R S T, .k6 B E M O Q R, .k6 B E M Q S T, .k6 B E M R S T, .k6 B E O R S T, .k6 B F G J K M,
  .k6 B F J M O R, .k6 B F J M Q R, .k6 B F J O Q R, .k6 B F J Q R T, .k6 B F K M Q R, .k6 B F K O Q R, .k6 B F K R S T, .k6 B F M O Q R,
  .k6 B F M R S T, .k6 B F O Q S T, .k6 B F O R S T, .k6 B G I K Q S, .k6 B G I K S T, .k6 B J L M Q R, .k6 B K M O Q R, .k6 B K M Q R T,
  .k6 B K M Q S T, .k6 B K M R S T, .k6 B K O Q R T, .k6 B K O Q S T, .k6 B K O R S T, .k6 B M O Q R T, .k6 B M O Q S T, .k6 B M O R S T
]
private def sp39 : List (OrigSpec) := [
  .k6 D F G I J M, .k6 D F G I K T, .k6 D F G J K M, .k6 D F G J K O, .k6 D F G J K R, .k6 D F G J K T, .k6 D F J M Q R, .k6 D F K M Q R,
  .k6 D F K R S T, .k6 D G I K O S, .k6 D G I K Q S, .k6 D G J K M O, .k6 D G J K M S, .k6 D G J K M T, .k6 D G J K O T, .k6 D G J K R T,
  .k6 D G J K S T, .k6 D I L M Q R, .k6 D J K M O T, .k6 D J L M Q R, .k6 D K M O Q R, .k6 D K O Q S T, .k6 D K O R S T, .k6 D M O Q S T,
  .k6 E F G I J M, .k6 E F G I J R, .k6 E F G I K M, .k6 E F G I K R, .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I L Q, .k6 E F G I M O
]
private def sp40 : List (OrigSpec) := [
  .k6 E F G I M R, .k6 E F G I O R, .k6 E F G J K M, .k6 E F G J K O, .k6 E F G J K R, .k6 E F G J K T, .k6 E F G J L M, .k6 E F G K M O,
  .k6 E F G M O R, .k6 E F I K Q S, .k6 E F I M O R, .k6 E F I M Q R, .k6 E F J K M O, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S,
  .k6 E F J K M T, .k6 E F J K O R, .k6 E F J K O S, .k6 E F J K O T, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K R S, .k6 E F J K R T,
  .k6 E F J K S T, .k6 E F J L O R, .k6 E F J M O Q, .k6 E F J M O R, .k6 E F J M O T, .k6 E F J M Q R, .k6 E F J M Q S, .k6 E F J M R S
]
private def sp41 : List (OrigSpec) := [
  .k6 E F J M R T, .k6 E F J O Q R, .k6 E F J O Q S, .k6 E F J O R T, .k6 E F J Q R T, .k6 E F J Q S T, .k6 E F J R S T, .k6 E F K M O R,
  .k6 E F K M O T, .k6 E F K M Q R, .k6 E F K O Q R, .k6 E F K Q R T, .k6 E F K Q S T, .k6 E F K R S T, .k6 E F L M Q R, .k6 E F M O Q R,
  .k6 E F M O R T, .k6 E F M O S T, .k6 E F M Q R T, .k6 E F M Q S T, .k6 E F M R S T, .k6 E F O Q R T, .k6 E F O Q S T, .k6 E F O R S T,
  .k6 E G I J M O, .k6 E G I J O R, .k6 E G I K M O, .k6 E G I M O R, .k6 E G I M Q R, .k6 E G J K M O, .k6 E G J K M T, .k6 E G J K O R
]
private def sp42 : List (OrigSpec) := [
  .k6 E G J K O T, .k6 E G J K Q R, .k6 E G J K R T, .k6 E G J M O R, .k6 E G J M O T, .k6 E G J M Q R, .k6 E G J M R T, .k6 E G L M Q R,
  .k6 E G M O R T, .k6 E J K M O R, .k6 E J K M Q R, .k6 E J K M S T, .k6 E J K O Q R, .k6 E J K O S T, .k6 E J K R S T, .k6 E J L M Q R,
  .k6 E J L O Q R, .k6 E J M O Q R, .k6 E J M O R T, .k6 E J M O S T, .k6 E J M Q R T, .k6 E J M Q S T, .k6 E J M R S T, .k6 E J O Q S T,
  .k6 E J O R S T, .k6 E K L O Q R, .k6 E K M O Q R, .k6 E K M O Q S, .k6 E K M O R S, .k6 E K M Q R T, .k6 E K M Q S T, .k6 E K M R S T
]
private def sp43 : List (OrigSpec) := [
  .k6 E K O Q R T, .k6 E K O Q S T, .k6 E K O R S T, .k6 E M O Q R T, .k6 E M O Q S T, .k6 E M O R S T, .k6 F G I J M O, .k6 F G I J M R,
  .k6 F G I J M T, .k6 F G I J Q R, .k6 F G I K M O, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M T, .k6 F G I K O T, .k6 F G I K Q R,
  .k6 F G I K R T, .k6 F G I K S T, .k6 F G I L Q R, .k6 F G I M O R, .k6 F G I M Q R, .k6 F G I O Q R, .k6 F G J K M O, .k6 F G J K M R,
  .k6 F G J K M T, .k6 F G J K O R, .k6 F G J K O T, .k6 F G J K Q R, .k6 F G J K R T, .k6 F G J K S T, .k6 F G J L O R, .k6 F G J M O R
]
private def sp44 : List (OrigSpec) := [
  .k6 F G J M O T, .k6 F G J M Q R, .k6 F G J O Q R, .k6 F G J Q R T, .k6 F G K M Q R, .k6 F G K O Q R, .k6 F G K Q S T, .k6 F G K R S T,
  .k6 F G L M Q R, .k6 F G L O Q R, .k6 F G M O Q R, .k6 F G M Q R T, .k6 F G O Q S T, .k6 F G O R S T, .k6 F I L Q R T, .k6 F I M O Q R,
  .k6 F I M Q R T, .k6 F J K M O R, .k6 F J K M O T, .k6 F J K M Q R, .k6 F J K M R T, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J L M Q R,
  .k6 F J L O Q R, .k6 F J L O R T, .k6 F J L Q R T, .k6 F J L Q S T, .k6 F J L R S T, .k6 F J M O Q R, .k6 F J M O R T, .k6 F J M O S T
]
private def sp45 : List (OrigSpec) := [
  .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J O Q R T, .k6 F J O Q S T, .k6 F J O R S T, .k6 F K L O Q R, .k6 F K L Q R T, .k6 F K L R S T,
  .k6 F K M O Q R, .k6 F K M Q R T, .k6 F K M Q S T, .k6 F K M R S T, .k6 F K O Q S T, .k6 F K O R S T, .k6 F M O Q R T, .k6 F M O Q S T,
  .k6 F M O R S T, .k6 G J K M Q R, .k6 J M O Q S T, .k6 J M O R S T, .k6 K L O Q R T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K L Q R S T,
  .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .k6 K M Q R S T, .k6 K O Q R S T, .k6 M O Q R S T, .j44 A G B F B D, .j44 A G E F B D
]
private def sp46 : List (OrigSpec) := [
  .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I E F B D, .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I,
  .j44 A J B F D G, .j44 A J B F G I, .j44 A J D F B G, .j44 A J E F B D, .j44 A J E F B G, .j44 A J E F D G, .j44 A J E G B D, .j44 A J E G D I,
  .j35 A J B D E I, .j35 A J B D G I, .j35 A J E B D G, .j35 A J E B D I, .j35 A J E B F I, .j35 A J E B G I, .j35 A J E F G I, .j35 A J F B D G,
  .j35 A J F B E G, .j35 A J F F G I, .j44 A K B E D G, .j35 A K B D E J, .j35 A K B D F I, .j35 A K B E F J, .j35 A K E B D F, .j35 A K E B D G
]
private def sp47 : List (OrigSpec) := [
  .j35 A K E B D I, .j35 A K E B D J, .j35 A K E B F J, .j35 A K E B G J, .j35 A K E D F J, .j35 A K E E F J, .j35 A K E F G I, .j35 A K F B D G,
  .j35 A K F B E G, .j35 A K F B E I, .j35 A K F B E J, .j35 A K F E G J, .j44 A L E F B D, .j44 A L E J B D, .j44 A L E J D G, .j44 A L E K B D,
  .j44 A L E K G I, .j44 A L F J B D, .j35 A L K B D I, .j35 A L K D E I, .j44 A M B D I J, .j44 A M B E D G, .j44 A M B F D G, .j44 A M B K E F,
  .j44 A M D F B G, .j44 A M E F D G, .j44 A M E G B D, .j44 A M E K B E, .j44 A M E K D G, .j44 A M F J B G, .j35 A M B E F K, .j35 A M E B D F
]
private def sp48 : List (OrigSpec) := [
  .j35 A M E B F K, .j35 A M E D F K, .j35 A M E F J K, .j35 A M F B E G, .j35 A M F B E K, .j35 A M F E G K, .j35 A M F E J K, .j35 A M K B D E,
  .j35 A M K B D I, .j35 A M K B E F, .j35 A M K B E I, .j35 A M K B E J, .j35 A M K B I L, .j35 A M K B J L, .j35 A M K D E J, .j35 A M K D F I,
  .j35 A M K E F J, .j35 A M K E F L, .j35 A M K E J L, .j35 A M K G I L, .j35 A O B E F K, .j35 A O B E F M, .j35 A O E B D F, .j35 A O E B F K,
  .j35 A O E B F M, .j35 A O E B G J, .j35 A O E D F K, .j35 A O E D G J, .j35 A O E E J K, .j35 A O E F J K, .j35 A O F B E G, .j35 A O F B E K
]
private def sp49 : List (OrigSpec) := [
  .j35 A O F B J K, .j35 A O F E G K, .j35 A O F E G M, .j35 A O F E J K, .j35 A O K B D E, .j35 A O K B D I, .j35 A O K B E F, .j35 A O K B E J,
  .j35 A O K B F J, .j35 A O K D E I, .j35 A O K E F J, .j35 A O K E F M, .j35 A O K E J M, .j35 A O M B D E, .j35 A O M B E F, .j35 A O M E F K,
  .j44 B G E F D E, .j44 B I E F D G, .j44 B J D F G I, .j44 B J E F D E, .j44 B J E F D G, .j44 B J E F D I, .j44 B J E G D I, .j35 B J E D F I,
  .j35 B J E D G I, .j35 B J E F G I, .j35 B J F D G I, .j44 B K E F D G, .j44 B K E F D I, .j44 B K E F D J, .j44 B K I J E F, .j35 B K D D E J
]
private def sp50 : List (OrigSpec) := [
  .j35 B K E D F J, .j35 B K E D G I, .j35 B K E E F J, .j35 B K E F G I, .j35 B K F E G J, .j44 B L E F D I, .j44 B L E F G I, .j44 B L E J D G,
  .j44 B L E J D I, .j44 B L E J G I, .j44 B L E K D G, .j44 B L F J D G, .j44 B L J K D E, .j35 B L K D F I, .j35 B L K E F I, .j35 B L K F G I,
  .j44 B M D F G I, .j44 B M D G I J, .j44 B M D J G I, .j44 B M D J I K, .j44 B M E F D G, .j44 B M E F D I, .j44 B M E F D J, .j44 B M E F I J,
  .j44 B M E F I K, .j44 B M E F I L, .j44 B M E J D G, .j44 B M E J D I, .j44 B M E J G I, .j44 B M E K D G, .j44 B M E K D I, .j44 B M E K G I
]
private def sp51 : List (OrigSpec) := [
  .j44 B M F J D G, .j44 B M F J D I, .j44 B M F J G I, .j44 B M F K D I, .j35 B M E D F K, .j35 B M E D G J, .j35 B M E D G L, .j35 B M E D I J,
  .j35 B M E D I K, .j35 B M E D J K, .j35 B M E F J K, .j35 B M E G I J, .j35 B M E G I K, .j35 B M E G J K, .j35 B M F D G J, .j35 B M F D I K,
  .j35 B M F E G K, .j35 B M F E J K, .j35 B M J D G I, .j35 B M J D G L, .j35 B M J E G I, .j35 B M J E I L, .j35 B M K D E I, .j35 B M K D E J,
  .j35 B M K D E L, .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D F L, .j35 B M K D G I, .j35 B M K D G L, .j35 B M K D I L, .j35 B M K D J L
]
private def sp52 : List (OrigSpec) := [
  .j35 B M K E F I, .j35 B M K E F J, .j35 B M K E F L, .j35 B M K E J L, .j44 B O E J D G, .j44 B O E J D I, .j44 B O E K D G, .j44 B O E K D I,
  .j44 B O E M D I, .j44 B O F J D G, .j44 B O F K D I, .j44 B O G J D I, .j44 B O J L D F, .j44 B O J L E F, .j35 B O E D F K, .j35 B O E D I M,
  .j35 B O E D J M, .j35 B O E E J K, .j35 B O E F J K, .j35 B O E G I J, .j35 B O F E G K, .j35 B O F E J K, .j35 B O K D E J, .j35 B O K D F I,
  .j35 B O K D F J, .j35 B O K D I M, .j35 B O K E F J, .j35 B O K E F M, .j35 B O K E I M, .j35 B O K E J M, .j35 B O K I J M, .j35 B O M D J L
]
private def sp53 : List (OrigSpec) := [
  .j35 B O M E F K, .j35 B O M E J K, .j35 B O M F J L, .j44 B Q F M G K, .j44 B R E F J K, .j44 B R E F J L, .j44 B R E F K L, .j44 B R E F O Q,
  .j35 B R E D I J, .j35 B R E D J O, .j35 B R E D M O, .j35 B R E F J K, .j35 B R E F M O, .j35 B R E G M O, .j35 B R E J M O, .j35 B R F E J K,
  .j35 B R F E M O, .j35 B R K D E J, .j35 B R K D F J, .j35 B R K D F L, .j35 B R K D F M, .j35 B R K D I O, .j35 B R K E I O, .j35 B R K E J O,
  .j35 B R K E M O, .j35 B R K J M O, .j35 B R M E F K, .j35 B R O E J K, .j35 B R O E J M, .j35 B R O K M Q, .j44 D I E F F G, .j44 D J E F E I
]
private def sp54 : List (OrigSpec) := [
  .j44 D J E F G I, .j35 D J E F G I, .j35 D J G F G I, .j44 D K E F F J, .j44 D K E F G I, .j44 D K E F G J, .j44 D K I J G J, .j35 D K E F G I,
  .j44 D L E F G I, .j44 D L E J G I, .j44 D L E K G I, .j44 D L E K G J, .j44 D L F J G I, .j44 D L J K G I, .j35 D L K F G I, .j44 D M E F F L,
  .j44 D M E F G I, .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F G L, .j44 D M E F I J, .j44 D M E F I K, .j44 D M E F I L, .j44 D M E F J K,
  .j44 D M E J F I, .j44 D M E J G I, .j44 D M E J G L, .j44 D M E J I L, .j44 D M E K F J, .j44 D M E K G I, .j44 D M E K G L, .j44 D M E K I L
]
private def sp55 : List (OrigSpec) := [
  .j44 D M E K J L, .j44 D M F J G I, .j44 D M F J G L, .j44 D M F J I L, .j44 D M F K G I, .j44 D M F K G L, .j44 D M G J I K, .j44 D M G J I L,
  .j44 D M G K I L, .j44 D M J K G L, .j35 D M E F J K, .j35 D M E G I J, .j35 D M E G I K, .j35 D M E G J K, .j35 D M E G J L, .j35 D M K F G I,
  .j35 D M K F G L, .j35 D M K F I L, .j44 D O E F G J, .j44 D O E F I J, .j44 D O E F I K, .j44 D O E F I L, .j44 D O E F J K, .j44 D O E F J M,
  .j44 D O E J G I, .j44 D O E J I M, .j44 D O E K F J, .j44 D O E K G I, .j44 D O E K I M, .j44 D O E K J L, .j44 D O E M G I, .j44 D O E M I L
]
private def sp56 : List (OrigSpec) := [
  .j44 D O E M J K, .j44 D O E M J L, .j44 D O F J G I, .j44 D O F J G L, .j44 D O F J I L, .j44 D O F K G I, .j44 D O F K G L, .j44 D O F K I M,
  .j44 D O F M G K, .j44 D O F M I L, .j44 D O J K I L, .j44 D O J L F G, .j35 D O E F J K, .j35 D O E G I J, .j35 D O E G I K, .j35 D O E G J K,
  .j35 D O E J K M, .j35 D O I G J K, .j35 D O K F G I, .j35 D O K F J M, .j35 D O M G I L, .j35 D O M G J K, .j35 D O M G J L, .j44 D Q E F G J,
  .j44 D Q E F I K, .j44 D Q E F I L, .j44 D Q E K I M, .j44 D Q E K L M, .j44 D Q E M J L, .j44 D Q E O J K, .j44 D Q F J G L, .j44 D Q F J G O
]
private def sp57 : List (OrigSpec) := [
  .j44 D Q F J I L, .j44 D Q F K I L, .j44 D Q I M F L, .j44 D Q J K I L, .j44 D Q J M G L, .j44 D Q J O G L, .j44 D Q M O G L, .j44 D Q M O I L,
  .j35 D Q K F G I, .j44 D R E F G K, .j44 D R E F I K, .j44 D R E F J K, .j44 D R E F K L, .j44 D R E F L O, .j44 D R E F M O, .j44 D R E F M Q,
  .j44 D R E K F M, .j44 D R E K I M, .j44 D R E K I O, .j44 D R E K J L, .j44 D R E K L O, .j44 D R E M I O, .j44 D R E M J K, .j44 D R E M J O,
  .j44 D R E M L O, .j44 D R E O I L, .j44 D R E O I M, .j44 D R E O J K, .j44 D R F K I M, .j44 D R F K I O, .j44 D R F K L O, .j44 D R F M I O
]
private def sp58 : List (OrigSpec) := [
  .j44 D R F M L O, .j44 D R F O I K, .j44 D R F O I M, .j44 D R G K M O, .j44 D R I O F I, .j44 D R J K L O, .j44 D R J L I O, .j35 D R E F J K,
  .j35 D R E F M O, .j35 D R E G I J, .j35 D R E G J K, .j35 D R E G M O, .j35 D R E G O Q, .j35 D R E I M Q, .j35 D R E J K M, .j35 D R E J K O,
  .j35 D R E J K Q, .j35 D R E J M O, .j35 D R E L M Q, .j35 D R F J M O, .j35 D R K F J M, .j35 D R K G I O, .j35 D R K G L M, .j35 D R K G O Q,
  .j35 D R K I L O, .j35 D R K L O Q, .j35 E J F F G I, .j35 E K F F G I, .j35 E L J F G I, .j35 E L K F G I, .j44 E M F K F J, .j35 E M F F J K
]
private def sp59 : List (OrigSpec) := [
  .j35 E M F F J L, .j35 E M F G I K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M J F G I, .j35 E M J F I L, .j35 E M J F J K, .j35 E M K F G I,
  .j35 E M K F G L, .j35 E M K F I L, .j35 E M K F J K, .j35 E M K F J L, .j35 E M K G I J, .j35 E M K G I L, .j35 E M K G J K, .j44 E O F K G I,
  .j44 E O I M F G, .j44 E O J M F G, .j44 E O J M F L, .j44 E O K M J K, .j35 E O F F J K, .j35 E O F F J M, .j35 E O F G I K, .j35 E O F G I L,
  .j35 E O F G J K, .j35 E O F G J M, .j35 E O F J K M, .j35 E O J F J K, .j35 E O K F G I, .j35 E O K F I M, .j35 E O K F J K, .j35 E O K F J M
]
private def sp60 : List (OrigSpec) := [
  .j35 E O K G I M, .j35 E O M F G I, .j35 E O M F J K, .j35 E O M F J L, .j35 E O M G I J, .j35 E O M G J K, .j44 E Q J M F G, .j44 E Q J O G L,
  .j44 E Q M O G L, .j35 E Q F G I K, .j35 E Q F G I L, .j35 E Q M F J K, .j35 E Q O F J K, .j44 E R I O F G, .j44 E R J K F I, .j44 E R J K I M,
  .j44 E R J L I O, .j44 E R J M F O, .j44 E R J M G O, .j44 E R J M I L, .j44 E R J M I O, .j44 E R J O F G, .j44 E R J O F L, .j44 E R J O G L,
  .j44 E R J O G Q, .j44 E R J O I Q, .j44 E R K M J K, .j44 E R L M G O, .j44 E R M O J K, .j44 E R M O K M, .j35 E R F F J K, .j35 E R F F M O
]
private def sp61 : List (OrigSpec) := [
  .j35 E R F G I K, .j35 E R F G I M, .j35 E R F G I O, .j35 E R F G J K, .j35 E R F G J O, .j35 E R F G M O, .j35 E R F I M O, .j35 E R F J K M,
  .j35 E R F J K O, .j35 E R F J K Q, .j35 E R F J L O, .j35 E R F J M O, .j35 E R F J M Q, .j35 E R F J O Q, .j35 E R F K M Q, .j35 E R F K O Q,
  .j35 E R J G M O, .j35 E R K F I M, .j35 E R K F I O, .j35 E R K F I Q, .j35 E R K F J K, .j35 E R K F J M, .j35 E R K F J O, .j35 E R K F J Q,
  .j35 E R K F L M, .j35 E R K F L O, .j35 E R K F M O, .j35 E R K F M Q, .j35 E R K G J M, .j35 E R K G M O, .j35 E R K G O Q, .j35 E R K J L M
]
private def sp62 : List (OrigSpec) := [
  .j35 E R K J L O, .j35 E R K J M O, .j35 E R K J M Q, .j35 E R K J O Q, .j35 E R K M O Q, .j35 E R L F J K, .j35 E R M F J K, .j35 E R M F J O,
  .j35 E R M F J Q, .j35 E R M F L O, .j35 E R M F O Q, .j35 E R M J K M, .j35 E R M J L O, .j35 E R M J O Q, .j35 E R M K O Q, .j35 E R O F J K,
  .j35 E R O F J L, .j35 E R O F J M, .j35 E R O F M O, .j35 E R O F M Q, .j35 E R O J M Q, .j35 E R O K M Q, .j35 E S F J K O, .j35 E S F J K Q,
  .j35 E S R F J K, .j35 E S R F J Q, .j35 E S R F M Q, .j35 E S R J M Q, .j35 E S R K M Q, .j35 E S R K O Q, .j35 E S R M O Q, .j35 E T K F J K
]
private def sp63 : List (OrigSpec) := [
  .j35 E T K F M O, .j35 E T K J M O, .j35 E T K M R S, .j35 E T K O R S, .j35 E T M F K M, .j35 E T M F M R, .j35 E T M K R S, .j35 E T M O R S,
  .j35 E T O K R S, .j35 E T O M R S, .j35 E T R F K M, .j35 E T R F M R, .j35 E T R F R S, .j35 E T R J K O, .j35 E T R K Q S, .j35 E T R M Q S,
  .j35 E T R O Q S, .j35 F M J G I J, .j35 F M J G I L, .j35 F M K G I J, .j35 F M K G I L, .j35 F M K G J L, .j44 F O I M G L, .j44 F O J L G I,
  .j44 F O J M G I, .j44 F O J M G L, .j44 F O J M I L, .j44 F O K M G I, .j44 F O K M J L, .j44 F O L M G I, .j35 F O J G I L, .j35 F O K G I L
]
private def sp64 : List (OrigSpec) := [
  .j35 F O K G I M, .j35 F O K G J M, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L, .j44 F Q I M G L,
  .j44 F Q J M G I, .j44 F Q J M G L, .j44 F Q J O G I, .j44 F Q J O G L, .j44 F Q K O G I, .j44 F Q K O G L, .j44 F Q K O J L, .j44 F Q L M G I,
  .j44 F Q L O G I, .j44 F Q M O G I, .j44 F Q M O G L, .j44 F Q M O J L, .j44 F Q M O K L, .j35 F Q K G I L, .j35 F Q M G I J, .j35 F Q M G I K,
  .j35 F Q M G I L, .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G J K, .j35 F Q O G J L, .j35 F Q O G K L, .j44 F R I O G L, .j44 F R J L G I
]
private def sp65 : List (OrigSpec) := [
  .j44 F R J L I O, .j44 F R J M G L, .j44 F R J M I O, .j44 F R J M O Q, .j44 F R J O G I, .j44 F R J O G L, .j44 F R J O I Q, .j44 F R J O L Q,
  .j44 F R K M G L, .j44 F R K O G L, .j44 F R K O J Q, .j44 F R M O J K, .j44 F R M O J Q, .j35 F R J I L Q, .j35 F R K G I M, .j35 F R K G I O,
  .j35 F R K G J K, .j35 F R K G J L, .j35 F R K G J M, .j35 F R K G J O, .j35 F R K G J Q, .j35 F R K G L O, .j35 F R K G M O, .j35 F R K G M Q,
  .j35 F R K G O Q, .j35 F R K I L M, .j35 F R K I L O, .j35 F R K I M O, .j35 F R K J L M, .j35 F R K J L O, .j35 F R K J L Q, .j35 F R K J M O
]
private def sp66 : List (OrigSpec) := [
  .j35 F R K J M Q, .j35 F R K J O Q, .j35 F R K K M O, .j35 F R K K M Q, .j35 F R K L M Q, .j35 F R K L O Q, .j35 F R K M O Q, .j35 F R M G I J,
  .j35 F R M G I O, .j35 F R M G J K, .j35 F R M G L O, .j35 F R M G O Q, .j35 F R M J K M, .j35 F R M J K O, .j35 F R M J L O, .j35 F R M J L Q,
  .j35 F R M J O Q, .j35 F R M K L Q, .j35 F R M K O Q, .j35 F R O G I J, .j35 F R O G I K, .j35 F R O G I L, .j35 F R O G J K, .j35 F R O G M Q,
  .j35 F R O J K M, .j35 F R O J K Q, .j35 F R O J L Q, .j35 F R O J M Q, .j35 F R O K L Q, .j35 F R O K M Q, .j44 F S I R G L, .j44 F S L R I Q
]
private def sp67 : List (OrigSpec) := [
  .j44 F S M R G L, .j44 F S M R I Q, .j44 F S O Q I L, .j44 F S O Q K L, .j44 F S O R G I, .j44 F S O R K L, .j44 F S Q R I L, .j44 F S Q R J Q,
  .j44 F S Q R K L, .j35 F S M K O Q, .j35 F S R G I L, .j35 F S R I M Q, .j35 F S R J L Q, .j35 F S R J M Q, .j35 F S R K L Q, .j35 F S R K M Q,
  .j35 F S R K O Q, .j35 F S R M O Q, .j44 F T M O J K, .j44 F T Q R K L, .j44 F T Q R K R, .j44 F T Q R R S, .j35 F T K J Q R, .j35 F T K M Q S,
  .j35 F T K O R S, .j35 F T M J Q R, .j35 F T M K R S, .j35 F T M O Q S, .j35 F T M O R S, .j35 F T O J K M, .j35 F T O J Q R, .j35 F T O K Q S
]
private def sp68 : List (OrigSpec) := [
  .j35 F T O K R S, .j35 F T O M R S, .j35 F T O O R S, .j35 F T R K L S, .j35 F T R K R S, .j35 F T R M Q S, .j35 F T R O Q S, .j35 F T R O R S,
  .j35 F T S K R S, .j44 G M J K I L, .j44 G O J K I L, .j44 G O J M I L, .j44 G O K M I L, .j44 G Q J K I L, .j44 G Q J K L M, .j44 G Q J M I L,
  .j44 G Q J O I L, .j44 G Q K M I L, .j44 G Q M O I L, .j44 G R I O L Q, .j44 G R J K I L, .j44 G R J K L O, .j44 G R J K M O, .j44 G R J K M Q,
  .j44 G R J K O Q, .j44 G R J M I O, .j44 G R J M L O, .j44 G R J M O Q, .j44 G R J O I L, .j44 G R J O I M, .j44 G R J O M Q, .j44 G R K O I L
]
private def sp69 : List (OrigSpec) := [
  .j44 G R K O J K, .j35 G R J M O Q, .j35 G R K M O Q, .j44 G S K R I L, .j44 G S O Q K O, .j44 G T J K M O, .j44 G T J K Q S, .j44 I Q J K L M,
  .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q,
  .j44 I R J M L O, .j44 I R J M O Q, .j44 I R J O M Q, .j44 I R K M O Q, .j35 I R J L M Q, .j35 I R J M O Q, .j35 I R K M O Q, .j44 I S J K L M,
  .j44 I S J K L O, .j44 I S J K L R, .j44 I S J K M Q, .j44 I S J K O R, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K R M Q, .j44 I S K R O Q
]
private def sp70 : List (OrigSpec) := [
  .j44 I T J K M O, .j44 I T J K Q R, .j44 I T J K Q S, .j44 I T J K R S, .j35 I T J O R S, .j35 I T K O R S, .j44 J Q M O K M, .j44 J R M O L Q,
  .j35 J R K K M Q, .j35 J R K L M Q, .j35 J R K L O Q, .j35 J R K M O Q, .j35 J T K L Q S, .j35 J T K L R S, .j35 J T K M O R, .j35 J T K M Q R,
  .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K O Q S, .j35 J T K O R S, .j35 J T K Q R S, .j44 K R M O L Q, .j44 K R M O O Q, .j35 K R M L O Q,
  .j35 K R Q M O Q, .j44 K S M O L Q, .j44 K S M Q L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S O R L Q, .j44 K S O R M Q, .j44 K S Q R M Q
]
private def sp71 : List (OrigSpec) := [
  .j35 K S R L O Q, .j35 K S R M O Q, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M R Q S, .j44 K T M R R S, .j44 K T O R Q S,
  .j44 K T O R R S, .j44 K T Q R R S, .j44 K T Q S R S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q R, .j35 K T M O Q S,
  .j35 K T M O R S, .j35 K T O L R S, .j35 K T O M Q R, .j35 K T O M Q S, .j35 K T O M R S, .j35 K T R L Q R, .j35 K T R M Q R, .j35 K T R M Q S,
  .j35 K T R O Q S, .j35 K T R O R S, .j44 L R M O M Q, .j44 L R M O O Q, .j44 L S M R O Q, .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S
]
private def sp72 : List (OrigSpec) := [
  .j44 L T O R Q S, .j44 L T Q R R S, .j44 M T Q R Q S, .j44 M T Q R R S, .j35 M T R O Q S, .j44 O T Q S R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30))) (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))))))) (.node (.node (.node (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39))) (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))) (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.node (.leaf sp52) (.leaf sp53)))))) (.node (.node (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))) (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62))))) (.node (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67)))) (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L Q S,P E F K,N D J L,N G J L,P F K M,N E F J,P Q S T],[k A A A,k A A B,k A A M,k E G L,k E L Q,k D M O,k I Q Q,k K T K,k G M J,k F F R,k F O A,k D G S,k E A J,k G R J,k I F A,k D A K]), ([P G J K,P E G J,N F M O,P J K M,P Q R T],[k A A A,k A A B,k A A G,k A A M,k G F M,k E F F,k A A L,k B A F,k K T M,k K B B,k E M G]),
  ([N K M T,P D G J,P E F M,N E F J,N B M O,P Q R T],[k A A A,k A A B,k A A G,k A A M,k A A O,k E G L,k E L O,k E L Q,k A A F,k A J J,k D M S,k A A L,k I Q Q,k K T J,k D R F,k G Q A,k K T M,k A A E,k B S F,k E M G,k E Q O,k E S E,k I M R,k G E S,k K D D,k K D F,k E O L,k D D E,k D F I,k K K G,k G R B,k I F A,k F A T]), ([P B E F,N G J K,P Q R T,N D G I,N B E J,P F K M,P K M T,P E F M,P F M T],[k A A B,k A A M,k A A O,k F O A,k F A T,k D L B,k E A F,k E J A,k E J D,k A A L,k D O A,k A G D,k G R B,k A A E,k G O D,k D B G,k D D E,k K J F,k E Q O,k F O T,k J L I]),
  ([N E F J,N D J L,P Q S T,P Q R T,P J K M,N B M O,N F M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E F F,k E G L,k E L O,k E L Q,k B D B,k A J J,k D M O,k D M R,k D M S,k D O K,k A A L,k B A F,k I Q Q,k J I I,k K A S,k B D A,k D R F,k B D T,k G M S,k G Q A,k A A E,k A J E,k B L L,k B Q G,k E D Q,k E O L,k E R G,k K B D,k K K G,k G E S,k D Q D,k L B E,k E A F,k L B F,k F Q E,k L B G,k I F A,k D F I,k K D F,k E Q O,k G M I,k G O D,k E D R,k D I S,k L B D]), ([P E F J,N F M O,P Q R T,P J K M,N E M O],[k A A A,k A A K,k A A M,k G B Q,k J K S,k A A L,k E M G,k K T M]),
  ([P M O R,P O R S,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B K I,k E F F,k E G L,k E L O,k A A L,k F S O,k G J B,k G O Q,k G Q I,k B A F,k G Q D,k B T B,k A A E,k D O K,k E M A,k E M T,k G E S,k L B J,k K B D,k K D D,k D M S,k I Q Q,k L B I,k E O L,k A M Q,k I M O,k J A R,k K K G,k A M R,k A S I,k A F B,k A S G,k D A K,k E T B]), ([P J K M,N G J K,N E F J,P Q R T,P K M O,P K M T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E A F,k E G L,k A A F,k G L S,k K K L,k A J J,k A A L,k I Q Q,k L A L,k D R F,k A A E,k F Q B,k J K I,k E Q O,k G F B,k K D I,k D D E,k D F I,k G R B,k I F A,k F B D]),
  ([N G J K,P J M O,P Q R T,N E F J,P I L M,P K M O,P K M T],[k A A A,k A A B,k A A G,k A A M,k A A O,k L B L,k E A F,k E F A,k E F F,k E G L,k A A F,k A J J,k D M O,k D M Q,k D M S,k A A L,k E J F,k K L G,k I Q Q,k B A T,k B B F,k G M L,k A A E,k A M F,k D D E,k D F I,k D T Q,k D T S,k B S J,k G R L,k I F A,k G L M,k K J D,k E S E,k E B B,k F G I,k G M Q,k G O G,k K T S,k J D E,k D R K,k D O B,k E K M,k F F S,k K K D,k K B L,k F A O,k F S I,k G R B,k I M L]), ([P K M T,N E F J,P Q R T,P I L M,N M O Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k B K I,k E F F,k E G L,k A A F,k A J J,k D M Q,k D M S,k A A L,k B K G,k B A F,k I Q Q,k J I I,k B S J,k B B G,k A A E,k D T J,k A J E,k E S E,k G J L,k G L Q,k G M Q,k B K J,k E O Q,k B L Q,k D R K,k B L K,k E O E,k E Q D,k E O L,k L B M,k G K T,k K K D,k G K D,k D Q G,k E M B,k G O G,k K T S,k D O B,k K A A,k G F Q,k G E J,k D D E,k D F I,k E M G,k B F D,k F S I,k K A R,k I M L,k E A L,k G R B,k I F A,k F A O]),
  ([N B D G,P I K M,P Q R T,P I L Q,N D G I],[k A A A,k A A B,k A A G,k A A M,k A A O,k A F A,k D F G,k D F I,k B K I,k A A L,k G J J,k K D F,k B K G,k A A E,k D G F,k E R Q,k I S B,k G E S]), ([P G I L,P I K M,P E G M,P J K M,P G J K,P Q R T,N M O Q,P I L Q],[k A A A,k A A B,k A A G,k A A M,k B I E,k K L S,k B K I,k E B J,k K D I,k A A L,k K B R,k B K G,k F I R,k G F B,k I D S,k A S D,k I S B,k J I T,k D D O,k G R O]),
  ([P G J K,N E F J,P Q R T,N M O R],[k A A A,k A A B,k A A G,k A A M,k A A O,k B G K,k E B J,k E F F,k E G L,k E L Q,k A A F,k D M O,k D M Q,k A A L,k B A F,k I Q Q,k J I I,k E Q G,k B T D,k A A E,k B A T,k B B A,k A J E,k B S J,k L B O,k E S E,k E M F,k K T J,k G L J,k G K D,k E L E,k E Q O,k D Q O,k E O Q,k K B S,k L B Q,k L B R,k A M F,k D Q A,k A M D,k J I R,k G E S,k K D E,k E Q D,k K S S,k F G D,k F O K,k G Q O,k I F B,k D A Q]), ([P E F M,P A D G,P E J K,P D G J,P J K M,P K Q R,P Q R T,P F M O,P B E F,P A E F],[k F A Q,k F O K,k G R B,k K S S,k F Q B]),
  ([N G I L,P D G J,P J K M,N M O Q,P Q R T,P F M O,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k B K I,k E F F,k E G L,k A A F,k A J J,k D M O,k D M S,k A A L,k B K G,k I Q Q,k B S J,k A K A,k D R F,k B B F,k A A E,k D D E,k D F I,k D T J,k D T S,k D Q A,k E S E,k G R L,k I F A,k K J D,k F G I,k J D E,k J L G,k E K M,k E Q D,k F R J,k K K M,k L B T,k G R F,k D O L,k J I R,k F D J,k E O Q,k I J R,k J K I,k G R B,k F B D]), ([N E F J,N M O R,P Q R T],[k A A A,k A A B,k A A G,k A A M,k A A O,k L B S,k E L Q,k A A F,k D M O,k D M Q,k A A L,k B J D,k E A F,k E Q G,k B T D,k A A E,k B S J,k L B O,k E S E,k E J J,k K T J,k G M Q,k E K B,k E Q O,k K B T,k L D A,k K D F,k K L O,k G E S,k I R R])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P J K M,N M O R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L D B,k E B J,k E G L,k E L Q,k B D B,k A A L,k F F I,k F M J,k G B K,k G B L,k J I O,k B T D,k A A E,k K S B,k K S D,k E R Q,k E Q O,k E M G,k G E S,k J K S,k K D D,k K D F,k E O L,k G E A,k B D G,k E G F,k K S S,k F K G,k G D K,k I T I,k E O E,k J D Q,k G A F,k I T J,k D B A,k D F I,k F D A,k G Q O,k I J E,k D A Q]), ([P G I M,P G L Q,P E F M,P Q R T,P B D G,N M O R],[k A A A,k A A G,k A A K,k A A M,k A A O,k L D B,k L D D,k A A F,k A A L,k A R A,k B K L,k E M B,k E M D,k E K T,k E Q G,k B T D,k A A E,k A Q T,k E O F,k B S J,k E S E,k B R K,k F S E,k G E G,k G I L,k K T S,k G E J,k I K L,k K A A,k J J E,k G B T,k A M D,k D M G,k E M G,k K B S,k B F D,k F J D,k F S I,k G I Q,k K A Q,k I E J,k I M J,k J K O,k E D D,k G Q O,k D B A,k K B G,k D A Q,k G I A,k K R O,k I I J,k F B O]),
  ([N L Q R,P B D G,P Q R T,P E F M,N M O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L D B,k L D D,k E B J,k E G L,k A A F,k A A L,k A R A,k E M B,k B T D,k A A E,k A Q T,k B S J,k E G K,k E L E,k E S E,k L D E,k K T S,k L A D,k E I I,k G B T,k G D E,k E M G,k K O M,k F S I,k G I Q,k B I L,k D K T,k E A A,k E I Q,k A E R,k E T O,k I F F,k K Q R,k I M G,k F B O,k F M O,k J D S,k D B B,k D A J,k J K L,k F L D,k D S K,k A L D]), ([P B D G,P E F M,P Q R T,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k L D B,k L D D,k L D F,k E B J,k E G L,k E L Q,k A A F,k A R A,k B K L,k E M A,k E M B,k G Q E,k L A B,k B S K,k E K T,k E Q G,k L A L,k A Q T,k E O F,k G D E,k B S M,k G E F,k K O K,k F S E,k K A A,k I K L,k B I F,k D T Q,k B I D,k E I Q,k I F F,k D D L,k K Q R,k G R R,k F B O,k F J Q,k F D Q,k G Q S,k A K I,k I K B,k D R A]),
  ([P E F G,P E G I,N I M Q,P Q R T,N E K O,N M O Q,N E K M,P G L M,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A Q G,k J J F,k E B J,k E G L,k J J E,k A A L,k B I L,k E I I,k A A E,k J K L,k E I Q,k D S K,k K Q R,k A L D,k F J Q,k F E R,k I Q R,k D D A]), ([P D G L,P E K T,N D F G,P J K T,N E K M,P G L M,N F J M],[k A A J,k A A K,k I S M,k I S S,k E S R,k F L D,k D A G]),
  ([P J K T,P D G I,N E K O,N M O Q,N E K M,N I M Q,P F G L,N B D G,N D F G,P G L M,N F J M,P E F J],[k A A J,k A A K,k F F L,k J S O,k L D J,k D A L,k D F S,k E S R,k K B E,k I S L,k E I I,k J A K,k J K L,k D G L,k G Q T]), ([N J K T,N F J M,P Q R T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K Q R,k E L O,k A A F,k A A L,k G Q A,k A A E,k B S F,k E I Q,k E S E,k K B F,k K R O]),
  ([N B D G,N E K O,N M O Q,N E K M,N I M Q,P J K T,P F G L,P G L M,N F J M,P E F J,N G I L],[k A A J,k J J F,k D F I,k A D T,k L D K,k A J D]), ([N M O R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L D B,k L D D,k E F F,k E G L,k A A F,k A A L,k A R A,k B K L,k E M B,k B A F,k E K T,k E Q G,k B T D,k A A E,k A Q T,k E O F,k A Q K,k B S J,k E S E,k G E G,k G I L,k K T S,k L A D,k K A A,k G B T,k G D E,k E M G,k K O M,k G I Q,k J K O,k L D L,k F F L,k F J Q,k F M O,k J S O,k A K D,k I Q R,k D Q A,k L D J,k L D I,k A M D,k D B A,k D D T,k F B O,k L D M,k G Q O,k I F F,k L D G,k D A Q,k E A A,k I I B,k J K Q,k E D D]),
  ([N F J M,P J K T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L D O,k E B J,k E F F,k A A F,k B B T,k B D B,k D M Q,k A A L,k B A F,k D O B,k E M A,k E M B,k E M D,k F M O,k B T B,k B T T,k A Q K,k A Q T,k G Q F,k B R F,k G I L,k L A D,k B T S,k F J Q,k E F S,k E K S,k E Q F,k G B R,k G D E,k A K D,k A K I,k G G S,k J T S,k E M G,k K O L,k K O M,k D Q A,k G I Q,k D R B,k E I I,k L D I,k A S L,k I S G,k D B A,k G G F,k D F I,k F B O,k E B E,k I I I]), ([N M O Q,N E K M,N J M O],[k A A A,k E E O,k E O E,k A T F,k B K L]),
  ([N E K M,P F J M,P Q R T],[k A A A,k A A M,k L D O,k A A L,k B T T,k B T S,k G M M,k L D R,k G O M,k G Q F,k D O K,k E M A,k A R D,k A T F]), ([P M O Q,P J K M,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A M,k L D D,k B K I,k E F F,k E G L,k E L O,k A A L,k L B K,k B A F,k B T T,k F S L,k G I T,k G O M,k G Q A,k B T S,k L B J,k E M S,k D M O,k I Q Q,k L B I,k K B D,k G M G,k A M Q,k E Q M,k A M F,k K B A]),
  ([P J K T,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k L D O,k L D Q,k E B J,k E G L,k E L Q,k A A L,k L D S,k B T B,k B T T,k A A E,k G I L,k B T S,k E M B,k G M M,k L D T,k E O E,k G A F,k G J F,k I S A,k D M G,k B O K,k G E Q,k K T J,k K B S,k E L E]), ([P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k L D O,k L E A,k E B J,k A A L,k K Q R,k L D L,k B T B,k B T T,k A A E,k L D S,k B T S,k E I Q,k G I L,k G M M,k E M B,k L D T,k E O E,k K B R,k I S A,k G E Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N E F J,N M O R,P E F M,P F M O,N K M O,P Q S T,N J M O,N E F G,N G I L,N F O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L D B,k A S D,k E R M,k B K I,k E B J,k E G L,k D A E,k G F E,k B K G,k I Q Q,k A M F,k D F I,k D T J,k A M D,k K D G,k E Q D,k K I G,k E M L,k K S T,k F G D,k F O K,k G Q O,k I F B,k D A Q]), ([N D G I,P A B E,P Q S T,P E M O,N K M O,P I J M,N J M O,N M O R,N A E F,N G I L,N F O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k L E B,k E R F,k A M F,k D F I,k D E E,k D T I,k B K I,k E B J,k D A E,k A M D,k G F E,k G A F,k B K G,k G Q O,k D T J,k D A Q,k K D G,k I J E,k E Q D,k F D A,k K I G,k K S T,k E M L]),
  ([N M O R,N F O Q,P Q S T,P M Q R,P I J M,N J M O,N K M O,P J K M,P F M O,P J L Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k L D O,k K R E,k E B J,k E G L,k D O Q,k E Q Q,k I S A,k G A F,k A S B,k K D I,k D B S,k L E D,k F F I,k F M J,k D B A,k L E E,k I T J,k F E J,k F E K,k K S T,k J L J,k E M L]), ([P E F J,N O R T,P Q S T,P K Q R,P J K O],[k A A A,k A A K,k G B R,k G D A,k K T E,k E M L]),
  ([P K Q S,N E F J,P J K O,N A E F,N D G I,N B E F,P E G J,P E F M,P F M R,N O R T,P Q S T,N K M R],[k A A B,k A A J,k K T E,k K T B,k G F O,k J T J,k E A F,k I F A,k D A K,k E T G,k G R J,k J G O,k D G Q]), ([P F M O,N K O T,P Q S T,P J K O,P I J M,P O Q S,P M Q R,N J M O,P J K M,P J L Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E B,k D A B,k B O A,k B K I,k E B J,k E F F,k E G L,k D A E,k D A A,k B K G,k I S A,k B A F,k F S Q,k G A F,k G J E,k B S B,k A S D,k G E R,k A J B,k D B S,k B R I,k A S B,k G F D,k K D K,k L E F,k D Q D,k B F S,k B T G,k F E I,k F G B,k F O J,k G E Q,k J R S,k B R O,k I T J,k E M M,k D T J,k B O F,k K D G,k E Q D,k L E G,k L E I,k E M L,k G F R,k E A F,k I F A,k D A K,k E T D,k G R J,k D G Q,k J D L,k J G Q,k J T Q,k E T G]),
  ([N J K T,N J M O,P Q S T,N M O Q,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k L E B,k B Q I,k E O E,k E R D,k B O L,k E G R,k K Q S,k B K I,k E L Q,k D A E,k E R I,k K T O,k G A F,k K T K,k E M G,k D B S,k D M G,k E O B,k B Q A,k L E J,k K B R,k K B S,k K B T,k E A D,k E L E,k D M O,k I T J,k K R E,k J K S,k F E I]), ([P E F J,N J M O,P Q S T,N M O Q,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k L E B,k B Q I,k E K F,k E O E,k E R D,k K R D,k L E K,k B K I,k E F F,k E G L,k E L Q,k F M J,k G B Q,k E R I,k B R D,k B A F,k G A F,k K T K,k E M G,k D B A,k D B S,k E O B,k G B T,k J K S,k L E J,k K B B,k K B R,k K J S,k E A F,k F D A,k F E J,k I J B,k I T J,k D F K]),
  ([N J M O,P J K M,P Q S T,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E B,k B Q I,k E O E,k E R D,k E R E,k K R D,k L E K,k L E L,k B K I,k E B J,k E F F,k E G L,k E L Q,k E R I,k D A A,k B R D,k A J J,k D M O,k B K G,k I S A,k B A F,k G J F,k I Q Q,k E M G,k D R F,k B O K,k D T J,k B O A,k K T K,k E O B,k K B T,k A S D,k G E R,k L E J,k G F D,k B R J,k G J M,k G K I,k J T L,k L E F,k F G D,k F O K,k E A F,k B T J,k I F A,k E Q B,k D A K,k E T G,k G R J,k J G O,k D G Q]), ([N K M O,P J L Q,P Q S T,N E F J,P J K O,N B E F,P F J M,P J M O,P A B D,P G I L,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E B,k A F O,k D I O,k E O Q,k E R L,k B K I,k E B J,k E F F,k E G L,k E L Q,k D A E,k D K D,k G M J,k K B T,k B K G,k I F B,k B A F,k I F G,k I Q Q,k A T L,k B G T,k D G F,k A F I,k A T O,k G J K,k I S B,k A S A,k G F D,k K D I,k K D K,k D L O,k E Q O,k D J K,k A I S,k K G O,k K S B,k F G B,k G E Q,k J R S,k G R J,k L E I,k E T D,k D G Q,k I G T,k E M L,k J G R,k J D L,k E T G,k J T Q]),
  ([P J L Q,P G I L,P Q S T,P J K M,N E F J,N B E F,P F J M,P A B D,N M O Q],[k A A B,k A A G,k A A O,k L E B,k A F O,k D I O,k L E M,k A A F,k D A E,k D K D,k B M S,k E R T,k L E O,k G G G,k J K I,k E S B,k G F D,k G F E,k K D I,k K I I,k E Q O]), ([P L Q S,P J K M,N M O S,P Q S T],[k A A A,k A A B,k A A G,k A A K,k E L Q,k A A F,k K S G,k L A M,k G L S]),
  ([P K M O,N E F J,P F K M,P Q S T,P J L Q,P O Q S,N K M Q,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E B,k B K I,k E F F,k E G L,k A A F,k G L R,k A J J,k D M O,k D A E,k B K G,k B A F,k I Q Q,k E S B,k D R F,k G K D,k D T J,k F Q B,k J K I,k E A F,k G J I,k G F D,k G F E,k B L T,k K I I,k E Q D,k E Q O,k K I G,k K D I,k E J O,k D D E,k D F I,k G R B,k G R L,k I F A,k F F O,k F B D,k D O E,k K K O]), ([N F O Q,P O R T,P Q S T,P B E F,P F M O,P G I K,P I K M,N D E G,N K M O,P I L Q],[k A A A,k A A G,k A A K,k A A M,k L E B,k K D G,k K D I,k D O Q,k E Q E,k D Q A,k F O S,k J I R,k K I G,k F O K,k E M L,k K S T]),
  ([N M O R,P B E F,P E J M,N D E G,P J M O,P G I K,P J K O,P E J K,P Q S T,N M O Q,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L D O,k B R E,k E O Q,k E R K,k E R L,k E R M,k E R O,k B K I,k E B J,k E L Q,k F M G,k B D F,k D A E,k E R R,k B K G,k K S B,k D M J,k B D T,k E Q O,k G L K,k L E T,k D Q Q,k B F Q,k B G D,k F I S,k F O Q,k F R R,k F O L,k B G E,k I M B,k I S B,k J I R,k F Q A,k D D O,k D G F,k D Q A,k J O K,k G R D,k K L O,k I D M,k J K G,k I F D]), ([P B E F,N D E G,N L Q S,P J K M,P G I K,P E J M,P E M O,P E J K,P Q S T,N M O Q,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A T M,k L E M,k E K O,k E O Q,k E R L,k B G L,k B M O,k B D B,k B M S,k G I E,k B A G,k B J T,k B L M,k B E B,k L F A,k B D T,k B Q M,k G K O,k F O J,k B Q L,k B J E,k B J Q,k I R S,k I S D,k J I R,k E A F,k B J B,k E B T,k D Q A,k D D J,k K L Q,k F F D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P G I L,N B E F,N E F J,P Q S T,P J K M,P F J M,N M O Q],[k A A A,k A A B,k A A G,k A A M,k A F O,k L E B,k B D A,k L E M,k B K I,k E B J,k E F F,k E G L,k E L Q,k A A F,k D K D,k D A E,k B M S,k B K G,k I F B,k B A F,k I Q Q,k B S J,k E Q F,k E R T,k E S A,k A T I,k A T L,k D G F,k E S E,k D A A,k A T O,k G G I,k G G T,k L E R,k E O B,k L E Q,k L E S,k D A K,k D A Q,k E O Q,k I F A,k I S D,k I T D,k A S A,k G K O,k G F D,k K S B,k K D I,k E Q O]), ([N E F J,P J K M,P Q S T,P F J M,N M O Q,P E K M],[k A A A,k A A B,k A A G,k A A M,k L E B,k B D A,k L E M,k B K I,k E B J,k E F F,k E G L,k A A F,k A J J,k D A E,k B M S,k B K G,k B A F,k I Q Q,k J I I,k B S J,k E R T,k E S A,k D R F,k D T J,k A J E,k E S E,k D A A,k A T E,k A T L,k G G I,k G M O,k A T O,k L E R,k E O B,k L E S,k E O Q,k L F B,k A F K,k I F B,k L F D,k D G F,k B G M,k D F I,k I S B,k D J K,k I F A,k A S A,k E A F,k I T D,k G F D,k G G A,k K D J,k K S T,k E M L]),
  ([P J K M,N M O Q,P F J M,P Q S T,P E K M],[k A A A,k A A B,k A A G,k A A K,k L E B,k L E M,k L F E,k B K I,k E G L,k E L Q,k A A F,k B B E,k D A E,k B E B,k A R E,k G B K,k G B L,k G D K,k J J D,k J K B,k B K G,k G J D,k E R T,k B A I,k B D T,k E R Q,k K S T,k G F D,k G D L,k E M L,k K D L,k E O G,k G D A,k J L J,k J L K,k G E T,k E K R,k E Q D,k F I B,k F R A,k F I E,k K D E,k A D J,k I J I,k D E K,k D K S,k G R G,k G S B,k I D F,k D B Q,k I M T]), ([N G J K,N B E F,N E F J,P I L M,N J K M],[k A A A,k A A M,k E A G,k K L G,k E G M,k I F A,k I Q Q,k D F I]),
  ([P G J K,P K M R,P F O R,P J K O,P E G J],[k A A G,k A A O,k G F O,k J K F,k A A F,k B R F,k G F E,k E S B]), ([N M O Q,P F J M,P Q S T,P E K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k L E B,k L F F,k E F F,k E G L,k A A F,k B B E,k D A E,k A T G,k B K L,k E M A,k E M B,k E M D,k B A F,k B S J,k E Q F,k E R T,k B A I,k B A D,k G I M,k E S E,k G I R,k E O G,k G L A,k J O M,k E M G,k F Q L,k G D L,k G K R,k K I J,k A S T,k I Q Q,k A S R,k L F I,k E A F,k K L G,k L F G,k D D E,k G R B,k F B A,k F B G,k D O Q,k K L D]),
  ([P J K O,P A D G,P D G J,P B E F,P E J K,P F O Q,P Q S T,P M O Q,N I K O],[k A A M,k A A L,k G G K,k E Q A,k F R R,k G O O,k K K J,k I M B,k D O K,k G R B,k F A T]), ([P O Q S,P A E F,P F K M,P K O Q,P Q S T],[k A A M,k G O K,k K T O,k D O D,k F F R]),
  ([N B E J,N O Q S,P B D I,P J O Q,P J K M,P B E F,P Q S T,N K M Q,P E G I,P D G J,P A D G],[k A A A,k A A B,k A A M,k A F M,k G R B,k B K I,k D K D,k E G L,k A A L,k D M R,k B K G,k I Q Q,k K G Q,k D T J,k F A R,k D O L,k J I R,k E O S,k K L B,k F B G,k J O E,k J O L,k K O T,k I L B,k E D I]), ([N G I L,N E F O,P J K M,P B E F,P D G J,P F K M,P M O Q,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k B K I,k E G L,k F M J,k D O Q,k I T S,k A A L,k B K G,k F M F,k A J J,k D M R,k I Q Q,k B T D,k A J E,k D R F,k A M F,k D D E,k D F I,k D T J,k B T B,k D Q A,k A M D,k F E T,k G R L,k G G I,k J K D,k L F K,k E J K,k E J L,k L F L,k B R Q,k E K K,k F I J,k F R I,k K G Q,k G S E,k G R F,k D A Q,k L F M,k F Q D,k F Q I,k I J R,k E J O,k F D K,k K T B]),
  ([P I L O,P G I L,P D G J,P M O Q,N J M O],[k A A G,k A A M,k K L J,k K B A,k A A L,k I R R,k G E O]), ([P L O Q,P B E F,P F K M],[k A A A,k A A B,k A A M,k E L O,k A A L,k G O B,k K S E,k D O A,k F M T]),
  ([P K M R,N O Q S,P J K M,P F K M,P M O Q,P Q S T,P B E F,N J M O],[k A A A,k A A B,k A A G,k A A M,k F M T,k L F R,k E F F,k E L S,k A A L,k D O A,k E Q L,k B A F,k K I T,k G K E,k F O Q,k E A F,k L F O,k L F Q]), ([N G I L,N K M R,P Q S T,P B E F,P J K M,N O Q S,P F K M,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k B K I,k E B J,k E E K,k E G L,k F M J,k A A L,k B G O,k B K G,k F M F,k A Q O,k D M R,k I Q Q,k B T Q,k A J E,k D M K,k D T J,k D T S,k D Q A,k D Q D,k K I S,k F O Q,k I T T,k J K D,k L F O,k E O J,k E Q B,k E A F,k K G Q,k B R Q,k J I T,k G F R,k F O O,k E M L,k K T B]),
  ([N O Q S,P B E F,P J K M,P M O Q,P Q S T,N J M O,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k L F R,k L F S,k E B J,k E F F,k E G L,k B B E,k A A L,k E Q L,k L F T,k B A F,k F M F,k B B J,k K B A,k L F Q,k A J E,k G L O,k F O I,k E A F,k I S A,k J I T,k B L I,k D Q F,k E O J,k G K S]), ([P G J K,P O Q S,P Q S T,N E M O,P E G J,P J K M],[k A A A,k J L B,k G F M,k E M G,k K T O])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P L Q R,P B E F,P F K M,P Q S T,N F M R,P F J L],[k A A A,k A A B,k A A M,k K G O,k B K I,k E L Q,k E O B,k K G R,k K T K,k D O A,k F O A]), ([P B E F,P F K M,P Q S T,P J K M,P M O Q,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k L F R,k L E B,k L G A,k B K I,k E F F,k E G L,k F M J,k B S G,k D A E,k F J G,k F S M,k G J A,k G O O,k L B A,k E M S,k B A F,k F M F,k A J J,k D M O,k I Q Q,k E S F,k D O K,k K B D,k A J E,k D R F,k F O L,k F O O,k D Q D,k L G D,k L G B,k E Q O,k E A F,k K D F,k D D E,k L F O,k G R L,k I E M,k L F L,k G R B,k E J K,k I M R]),
  ([N E F J,N G I L,N B E F,P D G J],[k A A A,k A A B,k A A M,k I F A,k E G L,k D F I,k I Q Q]), ([P E F J,P O Q S,P Q S T,P J K M,N E M O],[k A A A,k A A K,k G B Q,k J K S,k K T O,k E M G]),
  ([P K O Q,P L Q R,P E F M,N E F J,P A B D,N D E K,P O Q S,N K M R,P F K M,P Q S T],[k A A A,k A A B,k A A M,k A A O,k K S K,k G I R,k L F L,k B K I,k E L O,k D M O,k G F A,k G R J,k G Q B,k K G O,k E M S,k D G S,k J A L]), ([N F M R,P A B D,N E M O,P J L O,P F K O,P F K M,N G J L,N E F J,P Q S T,P L Q R],[k A A A,k A A B,k A A J,k A A M,k E L Q,k D M O,k K G R,k K G O,k D O A,k E K D,k K T K,k L B D,k J T A,k J A R,k E T B]),
  ([P O Q S,P D G J,P Q S T,P E K M,N B E F,P F K M,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L E B,k B T F,k G A E,k G I J,k G J A,k G O O,k L B A,k B K I,k E G L,k E L O,k D A E,k B T E,k E M A,k D J F,k G Q B,k G M A,k L G G,k G E T,k E M S,k A J J,k I F A,k I Q Q,k L G F,k J D D,k A K B,k D A K,k D F K,k K D F,k L G B,k E S M,k E Q O,k L G I,k E J K,k K B K,k L G J,k F G F,k J T B,k G R J,k E T B,k D G Q,k J A Q]), ([N E F J,N O Q S,P F K M,P J K M,P Q S T,P D G J,P M O Q,N J M O],[k A A A,k A A B,k A A J,k A A M,k L G A,k B K I,k E G L,k E L O,k E L Q,k A J J,k D M O,k A A L,k I F A,k L G F,k I Q Q,k D R F,k D R J,k B T D,k L F Q,k D A K,k A T F,k B T B,k E Q L,k E S M,k G G I,k G I G,k G M F,k G O B,k K S E,k I R J,k E O A,k D I S,k J R J,k K S I,k F F Q,k E T A,k G R J,k D G Q,k D G R,k J G M,k E T G,k J T I,k J T O,k K T K,k J D K,k E K D]),
  ([P A B D,P B D G,N O Q S,N J M R,P J O Q,P J K M,P E J K,P D G J,P A D E],[k A A M,k E T R,k G R S,k A A Q,k A A L,k F B K,k F G M,k K M J,k I L A,k E B G]), ([N G J M,N B E J,P J O Q,N F J O,P B D G,P J K M,N O Q S,N J M R],[k A A K,k A A M,k A A O,k E K J,k A A L,k K M J,k E B G,k I L A,k I L G,k J R L,k I J I,k F R B]),
  ([P A B E,P B D I,N O Q S,P J O Q,P E F J,P M R T,P D G J,P B D G,P J K M,N J M R],[k A A K,k A A M,k F L O,k A R A,k A A L,k A Q T,k G D R,k F B K,k L G O,k I J B,k F D D,k J R D,k J R L,k K M F,k I L A,k E B G]), ([N D G I,N J M R,P D G J,N B E F,N O Q S,P J O Q,P E F J,P M R T,P J K M,N G I L],[k A A G,k A A K,k A A M,k A A O,k A L R,k A M F,k D D E,k D F I,k A K S,k A R A,k F F I,k J J D,k A A L,k A M D,k A D A,k A K T,k A Q T,k F F F,k A B S,k A B O,k F E O,k L G M,k A L L,k D A Q,k D T F,k L G Q,k D B A,k D B E,k G R B,k G A F,k J R I,k A G L,k E O I,k F R B]),
  ([N D E M,N O Q S,N J M R,N F J O,P D G I,P J K M],[k A A A,k A A B,k A A K,k A A M,k E G L,k I T I,k A A L,k I T J,k J A S,k K O R,k E I M]), ([P D G J,P F J M,P Q S T,P E K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L F J,k E G L,k E L O,k A A L,k G I I,k G M L,k E M A,k B D A,k L G E,k L G K,k B T Q,k L G L,k A R A,k A R E,k G B M,k A Q T,k G E O,k K S E,k F J L,k K A S,k E Q L,k E O J,k K B A,k G D R,k B D D,k E G E,k B R Q,k G D A,k E M L,k K T B,k G D Q,k L G R,k L G S,k F K J,k J R D,k J R L,k K O O,k J A F,k E I M]),
  ([N E F M,N O Q S,N D E G,N J M O,P J K M,P G J K],[k A A A,k A A B,k A A G,k A A M,k J I T,k E B J,k E F F,k A A L,k D Q F,k I S A,k B A F,k B L J,k G K S,k E O J]), ([N O Q S,P A B E,P Q S T,N D G J,P M O Q,N J M O,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E A K,k B K I,k E A F,k E B J,k E F F,k E G L,k E L O,k B D B,k A A L,k B G K,k A L O,k B A F,k I Q S,k B D A,k B T Q,k F R E,k G A S,k G K E,k A J B,k L G A,k D M J,k K S E,k L I A,k A F I,k E M S,k E Q L,k G E O,k K A S,k K A T,k K B A,k K B D,k E O J,k E Q B,k A M F,k D F I,k D J K,k G K S,k B R Q,k A M D,k A O A,k G F R,k E B G,k E M L,k K G J,k K T B,k A S F,k G F A,k F G F,k G G D,k A S E,k G Q O,k E O I,k F D D,k D A Q,k I J E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P F J M,P E K M,P Q S T],[k A A A,k A A B,k A A G,k A A M,k L F J,k L G T,k E F F,k A A L,k E A F,k B A F,k G I I,k G M L,k E M A,k B D A,k G A S,k G K F,k L G E,k D B A,k L I B,k G O O,k K T O,k K B B,k E M G]), ([N D G J,N F O R,P M Q R,N M Q S,P J K O,N G J M],[k A A A,k A A B,k A A G,k A A M,k A M T,k E A F,k E F F,k E B F,k B A F,k K I E,k G A T,k D M I]),
  ([P B G I,N J O R,P M Q R,N M Q S,N B E O,N F J M,N B F J],[k A A A,k A A B,k I I S,k E G L,k E I K,k I L T,k K O S]), ([P E K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E B,k L I D,k E F F,k A A F,k A A L,k D A E,k B B T,k B D B,k D M Q,k B A F,k D O B,k A T G,k E M A,k E M B,k E M D,k A Q K,k B A D,k G I I,k G I M,k A R O,k B S J,k E Q F,k E R T,k E F T,k E S E,k J T S,k G I R,k B R K,k G G B,k J S A,k E M G,k B D F,k G B R,k L E G,k B R F,k F K L,k G D T,k E S B,k F I F,k F R D,k G F E,k I D L,k I L S,k L I E,k L I F,k J B O,k D B O,k D L B,k I A L,k I D G,k D L I,k K M M]),
  ([N B F J,P G I M,N E K M,P E K O,N G I L,N F J M,P D G M],[k A A J,k I I S,k I I Q,k D B O,k D F I,k A B A,k I S L,k E S O]), ([N I M Q,P J M Q,P M Q R,N G I L,P O R S,P J K O,N E K M,N F J M,N M Q S],[k A A G,k A A K,k A A M,k A A O,k E F Q,k E I K,k B B T,k B D F,k D M Q,k B A O,k J J E,k D O B,k A R I,k F F J,k F M K,k J K M,k A Q T,k G F E,k A D D,k D B A,k K I E,k A D B,k F B L,k E B F,k L I I,k F D G,k I L S,k A B L,k F D E,k D B O,k J S A,k I I K]),
  ([N F J M,P J K O,P M Q R,N G I L,P D G J,N I J M,P K M R,P K M Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B R K,k L I G,k E G L,k A A F,k B D F,k D M Q,k G B R,k G B T,k L E G,k B R F,k K T T,k G D T,k E S B,k E F T,k L I J,k K O M,k K O S,k J R O,k B G R,k F I F,k F K K,k B G Q,k J B L,k I D J,k D D E]), ([P O R T,P B D I,N E K M,N M Q S,P D G J,P A D G,P M Q R,P F O R,P E J O,P J K O,P E J K,P A B F,P A E F,P J M O,P F J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k A T K,k F D L,k F G G,k F F M,k G M M,k E G L,k A A F,k I M B,k I T S,k I Q Q,k E S B,k G R B,k A F A,k F I T,k G I F,k I D O,k K M M,k I I L,k E B F]),
  ([N M Q S,P J K O,P Q S T,P D G J,P O Q S,N J K M,N G J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k L E B,k L I G,k B T E,k B M T,k E R B,k B J G,k E J G,k B K L,k E G M,k A A F,k B D F,k D A E,k B T F,k E K I,k E Q I,k G M T,k B S J,k K L G,k E S E,k L I K,k F I I,k F R G,k F T D,k G D L,k K I J,k A J G,k I Q Q,k L F G,k D R F,k D R M,k A M F,k D D E,k D F I,k A M D,k G R F,k G R L,k G S E,k D A Q,k L I L,k E S D,k B R F,k F Q F,k J O F,k G R B,k F B A,k F B G,k D O Q,k K L D]), ([P J K O,N J K M,N G J K,P Q S T,P D G J,P O Q S],[k A A G,k A A K,k A A M,k B M T,k E J F,k L I M,k A A F,k B D F,k G O S,k G O I,k K T T,k B D E,k E Q F,k D O B,k G B T,k F O D,k L F G]),
  ([P F J M,P M Q S,P E F K,P Q S T,P D G J,N B K O,P J M O,N J K M,P I L M,N G J K,N E K O,N D K O],[k A A A,k A A M,k G M R,k B E B,k K L G,k J K O,k E G M,k B D T,k A J J,k L F G,k I Q Q,k D R K,k I M J,k D D E,k I M L,k D O L,k G R B,k K K E,k F A O]), ([P B E F,N J K R,P Q S T,N G I L,P O Q S,N B K M,P F L M,P E F J,N B K O,P J Q R],[k A A A,k A A G,k A A K,k A A M,k L E B,k I K S,k I M I,k F M R,k E G Q,k F M O,k D A E,k D O J,k F M F,k K R S,k B D Q,k D M G,k K R K,k K B J,k E I F,k E L E,k K O K]),
  ([N A B E,N J M Q,P Q S T,N B K O,P E J K,N G J K,P J M O,N J K R,N I M Q,N M O Q,N B E F],[k A A A,k A A G,k A A J,k A A O,k L E B,k L I G,k D B A,k D B B,k E G Q,k A A F,k D A E,k J J E,k A Q I,k D E M,k E I I,k F J J,k G R E,k K O L,k I M L,k E S B,k D R K,k J L D,k F J Q,k I M D,k E F E,k K O D,k K R T,k D Q S,k J M F]), ([P E F G,N J K T,N E J O,P E G Q,N J K R,N M O Q,N J M Q,N E J M,N E K M],[k A A A,k A A G,k A A M,k A A O,k J L D,k J J A,k A A F,k A A L,k E I I,k A A E,k K O L,k E F E,k E S B,k J M F,k K R T]),
  ([P B E J,N J M Q,N M O Q,P J M O,N L O R,P Q S T,N G I L,N J K R,N F J M,N A K M,N G J K,P A B E,N A K O,P E J K,N B K O],[k A A A,k A A G,k A A K,k A A O,k L E B,k L I G,k E E E,k F B Q,k I E E,k F B O,k E G Q,k K B F,k A A F,k D A E,k F A J,k K O D,k K Q S,k E I R,k E E I,k F B J,k D J S,k L I T,k D I G,k K B G,k E L E,k K O K,k E I F,k L A M,k L A Q,k K O B,k K Q Q,k K R M,k E E M,k E L J,k I B I,k K R T,k D K B,k J M G]), ([P F G L,N B E J,N F J O,N D F G,P Q S T,P J M O,N M O Q,N E K O,N I M Q,N F J M,N L O R,N G I L,N J K R,N J M Q],[k A A A,k A A G,k A A J,k A A O,k L E B,k L I G,k B Q F,k D K I,k E E E,k K B G,k E F J,k E G Q,k K B F,k A A F,k D K J,k E L F,k E I R,k E K S,k K O K,k D T Q,k E I F,k I F F,k L A M,k L A Q,k D F S,k L D K,k J S R,k G G S,k I S M,k K Q S,k E S B,k E S R,k G I F,k D A G,k K E D,k I F E,k D S M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N J M Q,N F J O,N I M Q,P Q S T,P J M O,N M O Q,N E K O,N F J M,N L O R,N G I L,N J K R,N A K O,N A K M,N G J K,P E J K,N B K O,N B E F],[k A A A,k A A G,k A A J,k L I G,k D E J,k L I S,k E F J,k E G Q,k A A R,k L J A,k D K I,k I F G,k F E F,k I E K,k I Q R,k A D E,k L J B,k B A K,k D B M,k D D T,k D E B,k G S A,k J J E,k D K M,k E I I,k J K L]), ([P E F G,N B E J,N I M Q,N E K O,N D F G,N M O Q,N E K M,P E G I],[k A A A,k A A B,k A A G,k A Q G,k E F F,k J J E,k A A F,k E I I,k E K S,k J K L,k J J F,k D S K,k D E R,k I F E]),
  ([N B E J,N E J M,N M O Q,N J K O,N G J K,N D I L,N I M Q,N E K M,N E K O,P J K T,N F J M,N G I L,N D F G,P E G I],[k A A A,k A A G,k A A K,k A A M,k L J E,k E G O,k A A F,k D M Q,k D M G,k E K S,k F F L,k L D M,k G Q O,k I F F,k D A Q,k E A A,k I I J,k J K Q,k E D D]), ([P J M Q,N I M Q,N B K O,N M O Q,N E K O,P I L O,N B E F,P E J K,N J K O,N G J K,N F J M,N G I L,P D G J,P M Q S,P Q S T],[k A A A,k A A G,k A A J,k A A K,k G I B,k K R Q,k L I G,k E B K,k E G O,k A A F,k F J Q,k B M F,k A K A,k D B T,k I Q R,k I S J,k D Q A,k L J F,k F B O,k A A Q,k D B A,k D B B,k D A G,k J J A,k F L D,k E I I,k A L D,k J K L,k D S K]),
  ([P M Q S,N J K M,N G J K,P D G J,P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B J G,k E J E,k E J F,k E J I,k B T M,k L E B,k L I O,k E G M,k E I T,k A A F,k B A S,k G Q G,k F J B,k F S F,k G O I,k L A E,k B R L,k B T L,k D A E,k E J K,k G Q B,k E G G,k E K F,k E Q F,k D O B,k G L D,k F J E,k F S J,k G A B,k G I R,k K A A,k A Q T,k B J K,k L I Q,k E I E,k E K M,k D M Q,k G D E,k K O J,k K O M,k L I R,k L J G,k B E E,k D K Q,k D S R,k L I S,k L J D,k B E D,k A A R,k L J A,k B D S,k I E F,k I M F,k J A I,k D J G,k D K I,k I F G,k F E F,k D B M,k I Q R,k K B G,k D A G,k E L E,k E S R,k K O K,k J S Q,k E I F,k L A M]), ([P E K R,P D G M,N E K M,N G I L,P G I M,P K R S,P K R T],[k A A J,k A A O,k F K E,k F G T,k I S L,k I A K,k D D E]),
  ([N J K T,N B E J,N G I L,P J M Q,P K R T,N M Q S,N B K O,N G J K,P O Q S,P Q S T],[k A A A,k A A G,k A A J,k B Q D,k B T E,k K R S,k L E B,k L I G,k A A F,k E J Q,k B T F,k D K J,k D A E,k B S J,k I M D,k E S E,k K M E,k K O M,k E B F,k E I K,k L J J,k J Q S,k I I I,k I S G,k D F I]), ([N D G I,P G I M,N E K M,P K R T,N M Q S,P M Q R,N G J K,N M O Q,N J K O,N B E J,P J K T,N E K O,N J K M,P E F K,P D G J],[k A A G,k A A K,k E E Q,k D L E,k B J G,k A K S,k G K A,k A A F,k B D L,k G E G,k A G D,k E K I,k A K T,k E Q F,k B D K,k K A A,k A M F,k D D E,k D F I,k D J J,k A M D,k G R B,k F A O,k I F A,k G D E,k G D L,k E J Q,k K M E,k L J F,k E B F,k J Q S,k L J J]),
  ([P G I M,P J K T,N E K O,N E K M,N M O Q,N B E J,P K R T,N M Q S,P M Q R,N G J K,N J K O,N J K M,P E F K,P D G J],[k A A A,k A A G,k A A J,k A A M,k D K E,k B J G,k L J L,k E G M,k G K A,k J J E,k A A F,k F J Q,k E K I,k I F F,k I Q Q,k D M G,k E K S,k I Q R,k G D L,k L D K]), ([P J K R,N J K M,P I L M,N G J K,P K R T,P E F K],[k A A K,k B D J,k G D E,k B D I,k L F G,k F O G]),
  ([N B E J,N J K M,N G J K,P D G J,P O Q S,P Q S T],[k A A A,k A A G,k A A M,k B J G,k E J E,k L E B,k L I G,k L I O,k L J I,k A A F,k G Q G,k D A E,k E J K,k E K I,k B S J,k E Q F,k F S J,k G I R,k G O K,k L A F,k E S E,k K L G,k D O D,k L J K,k L J O,k L J M,k K O M,k E I K]), ([N J K M,N G J K,P Q S T,P O Q S,P D G J],[k A A A,k A A G,k A A K,k A A M,k A A O,k B J G,k E J E,k L E B,k L I O,k L J I,k L J Q,k A A F,k G Q G,k D A E,k E J K,k B T E,k E K I,k B S J,k E G G,k E K F,k E Q F,k B T K,k F J E,k F S J,k G O K,k L A F,k B S L,k E S E,k K L G,k E K J,k A J A,k I M L,k D O D,k B S O,k B Q O,k A Q T,k L J O,k E I F,k A G J,k E J Q,k K O M,k K O K,k F Q S,k G E L,k E I K,k E L E,k K F Q,k J J A,k D M Q,k D M G,k J Q E,k L I R,k D B A,k F B O,k I E E,k K R S,k B E F,k K B J,k D J I,k A R G]),
  ([P J K M,P M Q R,N E K M],[k A A B,k A A K,k A A M,k A T F,k J J I,k A T I,k A J J,k D R F]), ([N G J K,P O Q S,P Q S T],[k A A B,k A A G,k L E B,k L I G,k E A F,k E I T,k A A F,k D A E,k L J R,k G Q B,k L J S,k B S F,k E S E]),
  ([P F J M,N F K R,P O Q S,P Q S T,P B E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L E B,k L I D,k L J T,k E F F,k E L O,k A A F,k D O F,k D A E,k B A F,k G Q B,k A Q T,k K E Q,k B S F,k A G J,k E M M,k E S E,k A E F,k B S D,k K F Q,k L J S,k F M B,k B K L,k E M A,k E M B,k E O G,k G Q G,k K T T,k E O E,k F Q G,k E M G,k A Q B,k F S J,k J B T,k I M L,k A J G,k D R K]), ([N J M Q,N B K M,N M O Q,N L O R,P Q S T,N G I L,N J K R,N F J M,N D E G,N E J M,N B K O,P E J K,N F J Q],[k A A A,k A A G,k A A J,k A A O,k L E B,k L I G,k E E E,k E F S,k E F T,k D R K,k A T I,k K B F,k A A F,k D A E,k E G B,k F J Q,k I M D,k E M B,k E I R,k E G G,k E R T,k K Q S,k F J B,k L I R,k B I S,k B I R,k D Q S,k L I T,k D B A,k D I G,k K B G,k E L E,k K O K,k E I F,k L A M,k L A Q,k K Q Q,k K R M,k E E M,k E Q S,k I B I,k K R T,k D K B,k J M G])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N E F G,N J K R,N G I L,N F J Q,P J L Q,P Q S T,P O Q S,P B E J,N A K O,P E J K,N B E F],[k A A A,k L E B,k D B A,k D I G,k D A E,k F B O,k I E E,k K R K,k K R S,k E I F,k B E F,k K O K,k D J I,k E L E,k A R G,k K B J]), ([N J K R,P B E J,P O Q S,P Q S T,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E B,k L J T,k B K T,k E F J,k E G Q,k E M M,k B K I,k E L O,k A A F,k D A E,k I R B,k B K S,k B A F,k K T G,k G Q B,k E M Q,k A Q T,k G E L,k B M D,k B S F,k A G J,k L K A,k B K Q,k E S E,k F Q S,k B D B,k D M Q,k J T R,k E O L,k K O M,k E M A,k E M B,k E M D,k A Q K,k J Q E,k G Q G,k F J K,k E F S,k E G G,k E Q F,k J T S,k E I E,k L I K,k K O J,k E M G,k F J E,k F S J,k A J A,k I M L,k L I R,k L K B,k B Q E,k L K D,k G B B,k J J A,k K R Q,k E I K]),
  ([P B E J,P D G J,P Q S T,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L I G,k L J T,k L K E,k E F F,k I R B,k F L R,k F T O,k B A F,k A Q T,k A D S,k L A F,k K I D,k J M I,k A G E,k E M G,k L F I]), ([P B E F,N B K O,P E F K,P D G J,N B E J,P Q S T,N G I L,P J M O,N F K R,P M Q R],[k A A A,k A A B,k A A M,k A F M,k I F M,k E G L,k D M Q,k D M R,k I M M,k I Q Q,k K F Q,k B D T,k D D E,k E O G,k I M J,k G R B,k D O L,k F A O,k K K E]),
  ([N J M Q,N J K R,N G I L,P Q S T,N E K O,N B K O,N B E J,N M O Q,N I M Q,N L O R,P E G I,P E F J],[k A A A,k A A G,k A A J,k L E B,k L I G,k D K I,k A F M,k E G Q,k A A F,k D A E,k L D R,k A R B,k F J S,k J K O,k I Q R,k D S R,k L J E,k D I G,k K B G,k L J B,k E L E,k B D S,k I M F,k J A I,k K O K,k D A G,k E I F,k E S R,k L A M,k J S Q]), ([P E J M,N G M Q,P K R S,P K R T,N G I L,N I M Q,P J M Q,P M Q R,P Q S T],[k J Q S,k G I B,k L I G,k E B F,k E I K,k L J J]),
  ([N M Q S,N E J M,P E J K,N G I L,N B E J,N G M Q,N I M Q],[k A A J,k E B F,k E I K,k I I I,k D F I,k I S G,k A E D,k A E E]), ([N E F G,N E K O,N M O Q,P E F J,P G J K,P D G J,P J M Q,P Q S T,N B E J,P K R T,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L I G,k F T O,k G D L,k D K D,k A A F,k A R A,k D M G,k D M I,k E M M,k K O M,k E K S,k E Q F,k G E L,k J T S,k K F E,k L K J,k L K K,k K R Q,k F L S,k L D M]),
  ([P K O Q,P D G J,P Q S T,P O Q S],[k A A A,k A A B,k A A G,k A A M,k A A O,k L E B,k L I G,k F S J,k G I R,k G O K,k K T O,k L A F,k L J T,k L K F,k E F F,k E G L,k E L O,k A A F,k D A E,k D O D,k F T L,k F T O,k B A F,k I F G,k G Q B,k B K L,k E M A,k E M M,k B S F,k B E Q,k G Q G,k G E L,k E S E,k E O E,k E Q F,k K O M,k K A A,k E I E,k L K G,k K O J,k A F I,k L G F,k D J J,k L K I,k L K L,k G B B,k J J E,k K R Q,k E I K]), ([P D G J,P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E B,k L I G,k L J T,k L K F,k L K M,k E G L,k E L O,k A A F,k D A E,k I R B,k D K D,k E M G,k G Q B,k F J M,k F T M,k J D B,k J J T,k B S F,k A K B,k G A E,k B O A,k F T J,k E S E,k E Q F,k G J D,k E M B,k E M D,k G E G,k K T T,k L F I,k K A A,k E O G,k L I K,k K I J]),
  ([P F G M,P E F K,P Q S T,P E G J,P O Q S,P G M Q],[k A A A,k A A B,k A A G,k A A O,k L E B,k L I G,k L J T,k E L O,k A A F,k D A E,k J J M,k G Q B,k E M D,k B S F,k E S E,k K F E,k K I E,k G E L,k L F I,k E M M,k E M G,k G F S,k L A F]), ([N F G M,P M Q R,P G J K,N D F I],[k A A A,k A A G,k A A M,k D S F,k B A O,k D M I,k B A F,k D S K,k G B A,k K O M]),
  ([P E F G,P M Q R,N D G I,P G J K,N E K M],[k A A A,k A A G,k D T I,k J J E,k B A G,k E A A,k G B A,k K O M]), ([N M Q S,P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A M,k B T E,k L E B,k L I G,k L J T,k L K O,k E B J,k E F F,k E G L,k A A F,k B T F,k D A E,k A L O,k B A F,k I Q S,k B S J,k L D R,k B T K,k A K S,k A J B,k E S E,k G J D,k E E R,k L K R,k E O G,k G K R,k A M T,k D Q E,k E B F,k K I E,k L K Q,k L F I,k D O D,k E M G,k G O K]),
  ([P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E B,k L I G,k L J T,k L K O,k L K T,k B K I,k E B J,k E F F,k E G L,k A A F,k D A E,k B G K,k L A S,k A L O,k B A F,k I Q S,k E M Q,k L J S,k L K S,k A L A,k A J B,k B K L,k E M A,k E M B,k E M E,k A J G,k G Q G,k G O I,k K S O,k K T T,k L A E,k B R L,k D R F,k E O E,k E Q F,k D O B,k K A B,k G J O,k G K I,k G K K,k K A A,k G E K,k A M R,k D F M,k E A J,k B K Q,k E M G,k E M M,k K O M,k D Q A,k A M D,k E O L,k B F D,k F J E,k G I R,k G E L,k E A A,k K A R,k K F A,k J K Q,k E A L,k E A O,k E D D,k G I B,k G M R,k K R Q,k D M Q,k F F L,k F M O,k G E B,k G Q O,k L K D,k D A Q,k I I J]), ([P K R T,P G J K,N O Q S,N E K M],[k A A A,k A A B,k A A G,k A A M,k A A O,k B G K,k B K I,k E F F,k A A F,k A A L,k B S E,k B A J,k G J Q,k B A F,k E M Q,k E R T,k B T Q,k G J R,k G K K,k B T D,k K Q D,k E M M,k K O O,k K R J,k B T B,k B R S,k G L E,k E F R,k E I M,k L J S,k B M B,k K M S,k B A R,k B I K,k K A F,k E M A,k B K M,k J J E,k F J A,k F S D,k G O F,k E O J,k D B S,k D O B,k G E L,k K F F,k K F R,k K G D,k E B G,k D M R,k D O K,k A O I,k I K R,k J J J,k A R D,k D B A,k K A E,k I B M,k I B J,k K R I,k E Q L,k K A M,k L J J,k J Q T,k I L A,k J A F,k D F I])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D G I,P D I M,N B E J,P M O Q,N G J M,N A E F,P G J K,P J K R,N G I L],[k A A A,k A A G,k A A M,k A M F,k D D E,k D F I,k D T I,k A A L,k A M D,k F F A,k B A G,k E A K,k G B A,k G G R,k G Q O,k I I J,k D A Q]), ([P G I M,N F J M,N E K M,P J K R,N B E J,P M O Q,N A E F,P G J K,N G I L,N M Q S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k D E D,k D K D,k E G L,k B A Q,k G K A,k J Q A,k F J O,k B B B,k E D F,k I Q R,k L L D,k I S L,k I S R,k E S Q,k F L A,k D A G]),
  ([N A B D,N F J M,P G L M,P J K R,N B D G,N D F G],[k A A K,k D A L,k D A G,k I S S,k F L A]), ([P E F J,N G I L,P G J K,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L I G,k L L A,k B G K,k D L J,k E B J,k E F F,k E G L,k A A F,k A R A,k A A L,k J J I,k L L B,k B A F,k E I B,k E R T,k A Q T,k B K L,k E M A,k E M B,k E M O,k B T D,k K S F,k L A E,k F F K,k F M M,k F T A,k G B A,k J Q A,k B T B,k G D A,k E O G,k D B A,k E M L,k K O E,k K O G,k G D L,k F B M,k E L A,k L L E,k D T T,k E I K,k A L O,k A L T,k I F F,k J G I,k A M L,k L L F,k E S Q,k E T G,k F A E,k J T M,k A F D,k J D I,k D G K]),
  ([N G I L,P G J K,P Q S T],[k A A A,k A A B,k A A G,k A A M,k L I G,k L L A,k L L G,k B K I,k E F F,k E G L,k A A F,k A A L,k L L B,k A J J,k D M Q,k B G O,k B A F,k I Q Q,k J I I,k E R T,k E M O,k D R F,k D D E,k A J E,k B T D,k G M L,k J M I,k F F A,k D Q A,k D Q D,k B T B,k G K E,k E A K,k J J K,k E M B,k G G B,k L A E,k E O G]), ([P G J K,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k L I G,k L L A,k L L I,k B K I,k E F F,k E L M,k A A F,k A A L,k L L B,k B A M,k B A F,k A T S,k E M Q,k E R T,k E M O,k J I L,k B T D,k B J M,k A J E,k D B S,k D M I,k B T B,k B J L,k G L I,k L J S,k D Q M,k B O I,k E M A,k E M B,k A S S,k B R K,k G A A,k G O F,k L A E,k A S Q,k A T B,k G K J,k A O T,k K A A,k F E E,k A T A,k E M L,k E Q J,k F S B,k F T T,k G G O,k G L F,k I R G,k E A R,k A M O,k A O B,k F L R,k J G I,k A M L,k D A K,k E S Q,k E T G,k F A E,k J T M,k A F G,k J D J,k D I A]),
  ([P E F J,P F L M,P A B D,P Q S T,N I L M,P J K R],[k A A G,k A A J,k A A K,k A A M,k L I G,k L L J,k A A F,k F F K,k G D E,k J Q A,k A A L,k J J I,k E Q F,k E Q G,k E S Q,k E J E,k E J F,k B T B,k K S F,k L A E,k G D A,k E Q J,k E J O,k G E M,k G T K,k D I A,k J D J,k J G S,k J T M,k E T G]), ([N B D G,P A B D,P Q S T,P L O Q,N I L M,P J K R,N G L O,N D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L I G,k L L J,k D F J,k B K I,k E L O,k A A F,k B D J,k A A L,k E M Q,k E Q G,k K A L,k B D I,k G O B,k B T B,k L L K,k D O A,k L J S,k D M O,k A R S,k E J F,k G M E,k G M F,k A R R,k E Q J,k E S Q,k L A E,k I S Q,k F G A,k D G R,k G R J]),
  ([P A B D,N D G I,N E F G,P Q S T,P L O Q,N I L M,N G L O,P J K R],[k A A A,k A A B,k A A J,k A A K,k A A M,k L L J,k L L L,k E L O,k A A S,k B D J,k A A L,k E A F,k G Q O,k B D I,k G O B,k F F K,k D O A,k I F A,k F A M]), ([P E F J,P B D G,P F G L,N I L M,P J K R,P L O Q,P Q S T,N E F G,N D F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k L I G,k L L J,k A J I,k B K I,k A A F,k F F K,k F M M,k G D E,k A A L,k J J I,k D R F,k E M Q,k E Q G,k A D D,k D B A,k G L G,k E J F,k J J J,k B T B,k F B M,k D E F,k L A E,k D S O,k E Q J,k G G Q,k G G E,k I G E,k E A R]),
  ([N D G I,N I L M,P Q S T,P F G L,P J K R,P L O Q,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k L I G,k L L J,k B K I,k E L O,k A K S,k A A F,k B D J,k A A L,k E A F,k A K T,k E M Q,k E Q G,k B D I,k G L G,k G O B,k B T B,k L L M,k D O A,k L J S,k D A G,k D A K,k E J F,k F L A,k L L O,k D M O,k I F A,k G M E,k F O G,k E Q J,k L A E]), ([P G I L,P J K R,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k L I G,k L L A,k L L J,k B K I,k E G L,k E L M,k B A M,k A A F,k A A L,k A T S,k E M Q,k E R T,k J I L,k B T D,k D B S,k B T B,k L J S,k E J E,k E J F,k K L G,k G O F,k B M F,k D O B,k E Q L,k A Q T,k L L Q,k F E E,k I Q Q,k I R G,k G D E,k G G O,k L A E,k E Q J]),
  ([N E F G,P D G I,P Q S T,N I M O,N A E F,P G L M,P K Q S,N F J M,P J K R,N B E F],[k A A A,k A A B,k A A J,k A A K,k L E B,k L I G,k L L J,k D D T,k D E D,k D B A,k E G L,k I E Q,k B D B,k G M B,k D A E,k A R A,k G D E,k J Q A,k A J D,k E J F,k K L M,k A Q T,k L A E,k E S E,k F B M,k I F F,k L L F,k E S Q,k I S L,k I S M,k E I K,k D F R,k K A D,k G B J,k G Q T,k D G K,k J D I,k J G L,k J T M,k E T G]), ([P E F G,N I M O,P J K R,P M Q R,N D F G,N M Q S,N E K M,P G L M],[k A A A,k A A B,k A A G,k A A K,k J J F,k E B J,k A Q J,k J J E,k D D A,k E I K,k F E Q,k G B J,k A L D,k D S J]),
  ([P E F J,P J K R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L I G,k L L A,k L L J,k L L R,k E G L,k A A F,k A R A,k F F K,k F M M,k G D E,k A A L,k J J I,k E A F,k E I B,k E R T,k A Q T,k B J G,k E J E,k E J F,k B T D,k F J O,k K S F,k L A E,k B T B,k A K A,k I Q R,k G D A,k E K I,k D Q A,k E J O,k K O E,k K O G,k G D L,k E L A,k L L T,k A D D,k D B A,k L L S,k A D B,k F B M,k A M F,k D D E,k D F I,k D T T,k A M D,k A B R,k G Q O,k G F K,k F E Q,k D A Q,k E D F,k D S Q,k I I J,k G G R]), ([P J K R,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k L I G,k L L A,k L L J,k L L R,k L M A,k E G L,k A A F,k B D J,k A A L,k E A F,k A J J,k D M Q,k I Q Q,k E R T,k B D I,k L G F,k D R F,k D D E,k B T D,k G M L,k J M I,k G R L,k B T B,k D R J,k B O F,k L J S,k F F B,k E J E,k E J F,k G O F,k D O B,k F A M,k F G A,k G R B,k L A E,k F Q L,k E K I])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P Q S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k L I G,k L L A,k L L J,k L M B,k B K I,k A A F,k A A L,k B J O,k E J Q,k E J R,k E M Q,k E R T,k B T Q,k K M F,k K O O,k B T D,k K M R,k K R J,k B R S,k E B G,k E I M,k B T B,k K O A,k A O I,k B I I,k K A F,k L J S,k B J I,k J J E,k E J E,k E K K,k D B S,k F J A,k F S D,k G O F,k D O B,k G E L,k K F R,k K G D,k D M R,k D O K,k I K R,k J J J,k A R D,k D B A,k K A E,k I B M,k I B J,k K R I,k E Q L,k K A M,k L J J,k J Q T,k I L A,k J A F,k D F I]), ([P M O Q,P G L Q,P E F J,P A B E,N B E J,N E K M,N D I L,P B D G,N E F G,N I O R,P F J M,N I J M,P K M O,N J K R],[k A A A,k A A G,k A A M,k A A O,k G D I,k B B I,k E G Q,k E M M,k A A L,k B L J,k E O F,k I F G,k F J A,k F S D,k G L O,k G Q I,k A E K,k I B Q,k E D J,k E O K,k I K I,k G Q O,k A O S,k D A Q,k I I M,k I L B,k F B S,k J Q D,k J Q T,k D S S]),
  ([N G I L,P F J M,N E K M,P E F J,N I M R,N I J M,P K M R,N E F G,P A B E,N B E J,P K M O,N J K R,N D G I],[k A A A,k A A G,k A A K,k A A M,k A A O,k A M F,k D F I,k D T Q,k E M M,k A A F,k A R A,k A A L,k A M D,k K O K,k G E L,k K O O,k E B B,k E A B,k K E O,k L M E,k E O E,k F F M,k G D J,k J K O,k G Q O,k E S B,k D A Q,k G I S,k E M I,k G B T,k L A A,k E D G,k E O I,k I I M,k J Q B,k F B S]), ([P B D G,P L O R,P J L O,P K R S,P D G L,N E K L,N B E J],[k A A O,k I G I,k I G E,k F Q S,k J Q Q]),
  ([P E K R,P L O R,N F K R,P A B D,N L O Q,N F J L,N E K M,P F J M,P K R S],[k A A A,k A A B,k A A J,k A A O,k E L M,k E S Q,k F G T,k A T S,k I S K,k G T O,k D E S,k D I B,k G S M,k J F M]), ([P F J M,N I J M,P E F J,N E K M,N D G I,N B E J,P K M O,N F K M,N I M R,P K M R,N E F G,P A B E,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J I M,k L M F,k E M M,k B K I,k E L M,k A A F,k D M G,k A A L,k K A A,k G E L,k A T S,k E M Q,k K O O,k B M F,k E Q F,k E Q G,k J J J,k E A B,k F J A,k G Q I,k K A E,k I B Q,k E Q M,k K R I,k K F B,k E A T,k L M G,k D A K,k D F K,k I B E,k L M I,k K B Q,k J Q B,k J Q G,k E O I,k G T K,k D I B,k J F A,k J F F,k E S R,k J S S]),
  ([P A E F,P O R S,P G L R,P F G L,P E F J],[k A A A,k A A K,k A A O,k F F J,k F F L,k E M I,k K R T,k F J F,k K E B,k I E I]), ([N E J M,P K M R,P E F J,P G I M,N M O Q,N B E J,N D I L,P B D G,N E F G,P G L R,N F K R],[k A A A,k A A G,k A A K,k A A M,k A A O,k A F M,k I I I,k B F A,k B A Q,k K E M,k A A F,k D M G,k A F K,k E B E,k E B R,k K F D,k K A A,k E S B,k D J J,k L M K,k G Q O,k D A Q,k I I J,k E D D,k E D G,k J K Q,k L A A,k G I S,k G B T,k E M I]),
  ([N E K M,N B E J,P E F J,P A B E,P M Q R,N E F G,N D G I,N J K R],[k A A A,k A A G,k A A K,k A A M,k A A O,k L J S,k E M M,k E M O,k K O M,k A A F,k A R A,k D M G,k A A L,k B K L,k E M A,k E M B,k E M D,k B S E,k E A A,k G E L,k K O O,k G E G,k G D F,k K E M,k E A B,k L M J,k K A F,k K R J,k E Q F,k J T S,k A M F,k D F I,k D T Q,k D T R,k A M D,k K O K,k K Q G,k E B B,k E B D,k K B G,k K D R,k L M L,k F G L,k G I D,k J Q S,k A D F,k E D G,k F B S,k G Q O,k I I M,k D A Q]), ([N F J M,N M O Q,N F K R,P F G M,P F G L,N A B D,N I M R,P A B E,N J K S,P E K M,P M Q S,P M Q R,N D G I,P G I O],[k A A A,k A A G,k A A K,k A A O,k K F E,k B L B,k A K S,k A A F,k B B T,k B D B,k B L A,k D A I,k E Q F,k E G D,k E M B,k E M D,k D T M,k J T S,k B A D,k F B R,k F G Q,k J S B,k J S K,k G I O,k A M F,k D D E,k I F Q,k G T D,k F D F,k E D G,k A M D,k A L K,k A G S,k D A Q,k D T E,k I I R,k I L O,k G S S,k I L S,k A B L,k E M I,k D B R,k G I S,k E Q S,k I O K,k I O L,k I A D,k E B E]),
  ([N O R S,N M O Q,N I K Q,P E F J,P F J M,P K R S],[k A A A,k A A G,k A A K,k B R S,k A A F,k G B S,k E S B,k E M G,k G D J,k B R D,k E O E,k B L S,k B K J]), ([P M O R,N M O Q,P E F J,P O R S],[k A A A,k A A K,k A A O,k G J B,k G Q I,k J K S,k B R E,k E M G,k B R D]),
  ([N J K O,P O R S,P E K M,N M O R],[k A A A,k A A O,k E M I,k B R G,k G I S,k J M L,k B A A]), ([P K M O,P F J M,N F K R,N A B D,N D G I,N I M R,P O R S,P I L M,P E K M,P M Q R,P J K O,P E F J],[k A A A,k A A G,k A A K,k A A O,k K F Q,k B O A,k D T I,k A R A,k B D F,k G B K,k B A G,k G J D,k B D E,k E M B,k E M D,k G E G,k J S B,k G I O,k K A A,k F I F,k F R D,k E D G,k E O I,k A M F,k D D E,k I L S,k K E S,k A M D,k E A L,k D A Q,k G R F,k I I T,k I D E]),
  ([N M O Q,N A B D,P B D G,P A B E,P E F J,P K R S,N D G I,N I M R,P E K M,P M Q R,N I K Q,P F G M,P F G L,N J K S,P M Q S,P G I O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k E B O,k E L Q,k A K S,k A A F,k A R A,k A A L,k D A F,k D A I,k E Q F,k G E L,k A A E,k E Q E,k L M O,k B F I,k L M Q,k L M R,k L M S,k J K S,k L M T,k E G D,k K S B,k K T A,k E Q O,k F D A,k G D K,k I J A,k E O E,k J D R,k I J E,k D A Q]), ([P O R S,N K M T,P E F J,P M O R],[k A A A,k A A K,k A A O,k G J B,k K T Q,k J K S,k E M I])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N D G L,P D I L,N F K R,P F G L,N F K O,N L O Q,N O R S],[k A A G,k A M D,k E A T,k K A O,k K F B,k E Q M]), ([P D G L,P J K M,P M R T,P A B E,P B D G,P J L O,N F K R,N O R S,N F K O,N B E J,N D G I],[k A A G,k A A K,k I G E,k A M F,k K A O,k E Q M,k J R K,k K F L,k F D D,k I G J,k I J I]),
  ([N E M R,P G L Q,P F G L,P E J O,P J O R,P E F J],[k A A M,k J R E,k A A L,k K B J,k J R L]), ([P B D G,N A E F,P E F J,N D G I,N B E J,N J K R,P M Q R,P A B E,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k A Q L,k D D T,k D E A,k G Q O,k L M M,k B K T,k D T I,k E M M,k E M O,k K O M,k B K I,k E L O,k E L R,k A R A,k A A L,k D A F,k B K S,k B S E,k E A A,k E Q T,k A R J,k G E L,k K O O,k K T G,k D T L,k G D F,k K E M,k E A B,k B M D,k K E O,k L O A,k B T A,k G E O,k G I I,k K A S,k K A T,k E M A,k K A J,k B O G,k B O J,k G B Q,k K S E,k K T D,k B R O,k K T L,k L O B,k E M S,k E D J,k E O K,k E Q B,k K E T,k B F F,k L O E,k E B D,k L O D,k A O R,k D A Q,k K A O,k I L B,k I L I,k I L J,k D D E,k D T Q,k K O K,k B K E,k L O F,k F D B,k F I D,k I J I,k I J L,k I A Q,k E A F,k G R F]),
  ([N K M O,P E M R,P L O R,P A B D,N F K R,P L Q S,N J K R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E M A,k B K I,k E L O,k E L Q,k K A J,k E T A,k A A L,k B O G,k I T I,k K S E,k K S J,k E M S,k F I D,k K F L,k I A S,k D D B,k G T R,k I A R,k D I B,k J F M]), ([P K M O,P M O R,N F K R,P G I L,P E K M],[k A A G,k A A M,k K F S,k A A F,k A A L,k K A A,k G I I,k E Q F]),
  ([N O R S,P A B D,N A E F,P G I Q,N J K R,N F K R,P G I O,P G I L,P E K M,P G I S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L M D,k E M M,k E L O,k K E O,k K J A,k A A F,k E S M,k A A L,k B F E,k E S B,k B M L,k K A O,k L O J,k B M I,k E Q M,k E M A,k E Q R,k B O G,k L O I,k K S E,k K B Q,k J R G,k G T K,k D I B,k J F A,k J F F,k J T D,k E T B]), ([N K M O,P O R S,P E F J,P L Q R],[k A A A,k A A B,k A A K,k E M A,k E L Q,k G B Q,k K S B,k L O B]),
  ([N A E F,N B E J,P E F J,N J K R,N D G I,P M Q R,P A B E,N E F G],[k A A A,k A A G,k A A K,k A A M,k A A O,k L M D,k L M M,k L O G,k E M M,k A A F,k A R A,k A A L,k D A F,k D A K,k D F I,k D F J,k D F K,k D F L,k G E L,k A A E,k K T G,k L O K,k B F I,k K D B,k E Q O,k L O L,k G B K,k G I I,k E M B,k E Q F,k B E T,k K A A]), ([N B E J,P A B E,P E F J,N J K R,N D G I,P M Q R,N E F G],[k A A A,k A A K,k L M M,k L O M,k F F I,k G T B,k E M B,k F G Q]),
  ([P O R S,P A B E,P E F J,P B E J,P G I R],[k A A A,k A A G,k A A K,k A A O,k A R A,k A Q T,k F B L,k F B O,k E M I,k K R T,k F J F,k K E A,k I E E,k A R I,k A R G]), ([P M O Q,P A B E,P B E J,P G I O,P K M O,N F K R,N J K R],[k A A G,k A A M,k A A L,k F J A,k K G D,k K R J,k I B J,k D O K,k K A F,k A R D]),
  ([N E F G,P E F J,N D G I,N J K R,N B E F,P M Q R],[k A A A,k A A G,k A A K,k A A M,k A A O,k L M D,k A F K,k D B A,k D I G,k D I I,k E M M,k K O M,k A A F,k A R A,k A A L,k D A F,k L O O,k E A A,k A Q T,k G E L,k K O O,k K T G,k A G J,k F B K,k F B L,k F B O,k K F E,k E A B,k B F I,k F B S,k E M A,k E M B,k E M G,k K Q T,k D J R,k L O R,k B E T,k B F D,k E A E,k E Q F,k K A Q,k L O Q,k K A A,k E Q S,k B I G,k D F I,k D T Q,k J Q L,k K O K,k E B E,k B K E,k I I A,k K B S,k J Q I]), ([P K M O,N O R S,P E F J,P K R S,N D G I,N I M R,P M Q R,N I K Q,P F G M,N J K S,P M Q S,P G I O,P E K M,P E F G],[k A A G,k A A K,k A A M,k A A O,k D T K,k A A F,k A R A,k A A L,k B A J,k E S B,k G E L,k G I I,k G B E,k F G O,k F Q M,k G B F,k L O J,k L M Q,k I F T,k E B E,k D D E,k D F I,k A O D,k I I Q,k G S I,k G S O,k G S S,k L M O,k D B M]),
  ([N G I L,P D I O,N F K O,P F K M,N A E M,N A E J,P D G J,N B F J,N D G I],[k A M F,k D D E,k D F I,k A M D,k G R F,k G R S,k I A Q,k D A Q,k I L I]), ([N O R S,P E F G,N J K R,N D G I,P E F J,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k B K T,k D T I,k E M M,k E M O,k K O M,k B K I,k E L O,k A Q J,k A A F,k A R A,k B B E,k A A L,k B K S,k B A G,k B R S,k K T I,k B S E,k E A A,k E Q T,k E M Q,k A Q T,k G E L,k K O O,k D T L,k B S A,k G B S,k G B G,k G D F,k B A Q,k G A O,k G A Q,k J J E,k G B D,k E A B,k G A I,k B F F,k E M G,k G A R,k J K K,k J K R,k L O T,k E D J,k F G S,k J R M,k E M A,k E O Q,k K A J,k A O S,k A D I,k B O G,k G A S,k F I A,k F Q T,k K S E,k E A F,k I J I,k E J T,k L Q A,k B A M,k G A K,k G A L,k G A M,k A O O,k E Q M,k E Q R,k L O D,k G D G,k L O I,k I G J,k D A K])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P E F J,N D G I,P M Q R,N J K R,N B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L O S,k B K T,k D T I,k E M M,k K O M,k A A F,k A R A,k A A L,k L Q B,k B K S,k B A G,k E A A,k A Q T,k G E L,k K O O,k D T L,k G A O,k G A Q,k J J E,k E A B,k G A I,k J K K,k J K R,k G I S,k G J B,k E M I,k E D E,k E O R,k E Q G,k G A T,k G B K,k G A K,k E A F,k E J F,k A M F,k D F I,k F G Q,k J S B,k A M D,k A D I,k F R D,k G R S,k I L S,k D A Q,k L M T,k I I R]), ([N F K R,P K M R,N I J M,P A E F,P J M O,N D G J,P F J M,P M Q R],[k A A A,k A A B,k A A G,k A A M,k A A O,k K F Q,k E F F,k D O F,k E A L,k B A F,k K A R,k K E S,k F F S,k E O I,k L A A]),
  ([P K M O,P O R S,P E G J,P M Q R,P K R S,P A E F,N D G J,P F J M,P G I K],[k A A A,k A A B,k A A G,k A A M,k A A O,k E A F,k G J I,k G Q I,k G F L,k B K J,k E M B,k E M D,k E O F,k L Q E,k F F T,k D O B,k D O D,k K I L,k G O L,k L F I,k E M I]), ([P O R S,P A E F,P E G J,P K R S,P M Q R,N D G J,P F J M,P G I K],[k A A A,k A A B,k A A G,k A A O,k L Q F,k B G L,k E A F,k E M A,k K T A,k B A G,k G F M,k J I T,k K T Q,k F G D,k E M I,k K B B]),
  ([P F K R,P B D G,N B E F,P G J K,P E G J,P M O R,P E G M,P A E F,P K O Q,P K R S],[k A A A,k A A M,k A A O,k B F K,k F F T,k A A L,k B F J,k D I T,k D J A,k F G J,k K G S,k J O B,k A S F,k I I A,k J I T,k E B E,k E M A,k G O F]), ([N G I L,P G I M,P K R S,P M Q R,P K S T,N B E F,N E F J,N D G I],[k A A A,k A A B,k A A G,k A A M,k A F O,k D I Q,k D I R,k L G F,k A M F,k D F I,k D T I,k D L J,k E B J,k G K A,k A A F,k A A L,k E A F,k A M D,k B A G,k B G M,k I F G,k J I I,k A G G,k I F B,k B G J,k G K L,k A F I,k D J T,k D A Q,k G J R,k D J J,k D J K,k G Q O,k A S L,k L Q G,k B R S,k E S B,k B M B,k B O T,k B K M,k E M G,k E O K,k L Q I,k K E T,k K F R,k E A M]),
  ([N D G J,N F K R,P M Q R,N J L Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k E A J,k B K I,k B M Q,k E A F,k E F F,k E G L,k E L R,k A A F,k D A F,k B L G,k E M K,k B A F,k I Q S,k E M Q,k E O M,k B F I,k K E R,k A J B,k K A B,k K F A,k E O D,k B E T,k D Q G,k K T L,k E M B,k G F M]), ([N J K M,P A B D,N J L Q,N E F J,P F L M,N F K R,P G I L,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E E D,k K G A,k E F G,k E M A,k E M B,k B K I,k A A F,k A A S,k D M R,k A A L,k B A F,k K F T,k E M R,k K F R,k K A A,k K A B,k K F K,k B M F,k E Q F,k E Q G,k E Q K,k B L D,k F J A,k G I I,k K G D,k G Q I,k I B E,k D O K,k E O K,k E Q M,k I B G,k K F L,k E J T,k K G B,k D J D,k I B R,k G R J,k D G R,k D G T,k I S Q,k J F E,k E S R,k J S S]),
  ([N J K O,N J L Q,P A B D,N E F J,P J L O,N D E K,P F K M,P G I L,N F K R],[k A A A,k A A G,k A A M,k A A O,k E E D,k E M I,k D O F,k K F L,k B F F,k K A O,k E Q M,k G I S,k K T Q,k J A L,k F F R,k D G S,k G R J]), ([N E M T,P D J L,N D E K,P K R S,P E F K,P F K M],[k A A A,k A A B,k A A O,k J T A,k B K I,k E L R,k J T D,k K T L,k J E T,k E O D]),
  ([N B D J,P M R S,P A B D,P J K M,P L Q R,P O R S,P J L O,N D E K,P K R S,P E F K,P F K M,N J L Q],[k A A A,k A A B,k A A G,k A A J,k A A O,k L M D,k D G S,k B M M,k D G Q,k E L Q,k A A F,k G E L,k D A F,k L Q O,k L A T,k E T B,k L Q K,k J A R,k I T M,k G J B,k K S B,k F T S,k J B Q,k L A O,k E T E,k E K E,k J T F,k J E T]), ([N F K R,N D G I,P M Q R,N J K R,N B E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L M D,k D J B,k L Q D,k E M M,k E M O,k K O M,k B K I,k E L O,k E L Q,k A A F,k A A L,k D A F,k A F O,k D I O,k D I Q,k D I R,k B S E,k E A A,k E M Q,k A A E,k K T G,k K F Q,k L Q J,k B D M,k B F I,k D K I,k K D B,k E Q O,k E Q R,k K F M,k L Q K,k I F A,k D A K,k L Q L,k A T F,k B D A,k B O G,k E S M,k K S E,k K S J,k E M S,k L Q M,k B D E,k B O R,k K S L,k L Q Q,k G R J,k F F O,k I E O,k K S B,k F J I]),
  ([P L Q R,P O R S,P J K M,P E J K,P M R S,P F K L],[k A A A,k A A B,k A A M,k A A O,k E L Q,k K G R,k K I K,k G F A,k G F E,k D O K,k J K I,k G O Q,k K S B]), ([P J K O,P B D J,N B E F,P J K M,P M Q R,P G I L,P E J K,P F K L,N J K R],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k B O G,k B O R,k E B M,k E F J,k E M M,k B K I,k E L R,k E L T,k A A L,k D A F,k B A F,k K T D,k K T F,k B K G,k B E K,k K O O,k A A E,k K J T,k K T G,k B T O,k D A D,k G E L,k B Q B,k G G J,k G G L,k A Q S,k B R O,k B R S,k I F B,k L Q S,k D G F,k E Q O,k B M I,k K D F,k K L L,k K B A,k B F T,k G K D,k G O Q,k G F A,k E O R,k I S B]),
  ([P I L Q,P B D J,N B D I,P E G K,N A F M,P J K M,N E F M,N D J K,N J K Q,P G I L,N K M Q],[k J D T,k K L L,k K L R,k D A Q,k J I T,k I B B,k G R M]), ([P B D J,P J K M,N B E F,N D G I,N J K R,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k B O G,k K R F,k L Q D,k L Q R,k D T I,k E B M,k E M M,k E M O,k K O M,k B K I,k E L O,k B B E,k A A L,k D A F,k A F O,k B A G,k J I I,k I F B,k B F K,k G E L,k K T D,k B S E,k E A A,k B A I,k K S E,k K T G,k D K D,k A F K,k B F J,k D I S,k D J A,k I F L,k B T O,k L Q J,k G L E,k E M S,k B Q B,k G G J,k L Q T,k D J Q,k B R O,k E D M,k E D O,k K G S,k G O L,k F I Q,k G F A,k I B D,k L R A,k D G I,k J B I,k E Q M,k G K M,k J G B,k D J K,k D I B,k J I T,k E A F,k I F A,k D A K,k G R J,k G T L,k F G J,k J O I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N F M R,P G I L,P F K L,P F Q R],[k A A A,k A A B,k A A G,k A A O,k L M D,k B F T,k E L Q,k D A F,k K D F,k K G R,k E Q Q]), ([P J K M,P L Q S,N B E F,N D G I,N J K R,P M Q R],[k A A A,k A A B,k A A M,k A A O,k L M D,k B O G,k L Q D,k L Q R,k L R B,k E M M,k E M O,k K O M,k E L Q,k D A F,k D G Q,k G E L,k B S E,k E A A,k K S J,k K K A,k I S E,k D I S,k L Q J,k G F A,k L R D]),
  ([N I L Q,N D G I,N B E F,N J K R,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k D T Q,k L Q D,k L Q R,k D T I,k E B M,k E M M,k E L Q,k A A F,k B B E,k A A L,k D A F,k E Q R,k B A G,k I F B,k G E L,k B A I,k E Q Q,k L R E,k D G I,k D I S,k D I T,k D J A,k B K L,k E M A,k E M B,k K I K,k B E M,k G O F,k G L A,k E O E,k E Q F,k I S D,k I T F,k K L G,k A S D,k I F J,k I R B,k G F E,k D F O,k E S B,k G K O]), ([P E F M,P J M O,N B D I,N D G J,P I L M,N E F G,P F O R,P F M Q,P M Q R,P F M O],[k A A G,k A A M,k A A O,k F G E,k A S D,k A A F,k D M E,k G F E,k E S B,k G K O,k D F O,k I T E,k G Q O,k D A Q]),
  ([N O R S,P A B D,N M O Q,N B E F,P F K R,P G J K,P K R S,N E F G,N D E G,N J K S,P J M O],[k A A A,k A A G,k A A M,k A A O,k B R S,k A F K,k D I E,k D I F,k A A F,k F I M,k G E L,k B O T,k G L E,k E S B,k I R B,k E M G,k G K O,k D F O,k D J L,k G Q O,k G T E,k G T J,k L Q I,k J F T,k I A I,k D I D]), ([N J K M,P G J K,P G I L,P F O R,N B E F,P F K R,P K R S,N E F G,N D E G,N J K S,N B D I,P I L M,P F M Q,P M Q R,P F M O],[k A A A,k A A B,k A A G,k A A M,k A A O,k A F K,k D I F,k B K L,k E M A,k E M D,k K Q E,k K A A,k A A L,k G E L,k G L E,k B E L,k G O J,k G O F,k I R B,k D J Q,k B S Q,k E O E,k L R G,k I I G,k I S D,k D L Q,k D A Q,k L R I,k F I T,k G F E,k G O L,k E M I,k K M O,k J A D,k J K F,k I D R,k D G Q,k G R M]),
  ([N D G I,N B E F,N J K R,P M Q R],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k L Q D,k L Q R,k L R F,k D T I,k E B M,k E M M,k E M O,k K O M,k A A L,k D A F,k B A G,k J I I,k I F B,k G E L,k B S E,k B M G,k E A A,k K O O,k K K A,k K T G,k A J E,k D I S,k L Q J,k B M I,k B Q B,k K D F,k K D I,k L R D,k K B A,k K L L,k B G A,k G K L,k L R J,k B O J,k L R B,k B R O,k D G Q,k G F A,k I S E]), ([P G I L,N O R S,P J L O,N E M R,P D G I,N D M O,N D E J],[k J D A,k I R G,k E Q M,k J R K]),
  ([N A B D,N F J O,P G L O,P J K M,N B D G,N D F G],[k A A K,k D A L,k D A G,k J A T,k F K S]), ([P J K M,P G J K,N J K R,P D G I,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B O G,k G O R,k L J S,k B G K,k D L K,k E B M,k E F J,k E G Q,k E M M,k B K I,k E L O,k A A L,k A L T,k I R A,k A L O,k B A F,k I Q Q,k K T D,k K O O,k K S E,k A M L,k A Q T,k F L O,k F T J,k F T K,k F T L,k I T L,k F S S,k E M S,k F J L,k K T A,k B R O,k A E J,k F K J,k A K I,k F K G,k F M E,k A J T,k J K S,k A Q F,k J L A,k E M G,k E M I,k B R D,k J R M,k K T Q,k A Q E,k E O K,k L R L,k J R E,k E I E,k K O J,k E L D,k L R M,k E S M,k E T B,k F A B,k J A J,k J T D,k A F D,k E I O,k D G M,k J E S]),
  ([P E K M,N B D J,N G I L,P G J K,P M O R,P D G M,P A B E,N I J M,N I M O,P M Q S,P K M Q,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F G R,k J S K,k E F F,k A A L,k F K M,k B A F,k G I I,k J G J,k E I I,k E O E,k D L G,k G K O,k J G R,k A I Q,k I G S,k G S T,k D B O]), ([P J M O,N E K M,P D G M,N G I L,P M O R,P D G I,N D E J,N J K R],[k A A A,k A A M,k E M M,k E M O,k K O L,k A A L,k K R J,k E I I,k I S G,k L J J,k J Q R]),
  ([N E K R,N J M O,N O R S,P A B D,N J K R,N G I L,N I J M,N D E M,P D I O,P D G I,P M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k E G S,k A A F,k A A L,k I Q Q,k E I B,k J R A,k K O O,k A R A,k K O I,k J A M,k E R A,k A Q T,k E I O,k E S L,k J E S,k J F B,k I Q R,k E S R,k J S S,k E O I,k L A K,k J Q B,k E I E,k D S Q,k K O J,k E T J,k E L D,k D E R,k K A G]), ([N E K M,P D I O,N O R S,P A B D,N J K R,P D G M,N G I L,N I J M,P D G I,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E F J,k E G Q,k E M M,k E M O,k B K I,k A A F,k A A L,k B A F,k I Q Q,k B R S,k E I B,k E M Q,k E S B,k A R A,k G B S,k J J J,k A Q T,k G E L,k B K O,k E S L,k E O K,k I Q R,k L R R,k K E T,k E O E,k B J S,k F J A,k I B E,k L R S,k E S Q,k F G T,k L J J,k I S O,k B I I,k A O R,k E I O,k K O J,k J F L,k E L D,k G S M,k D E R,k D E S,k K A G,k I S K]),
  ([N B D I,N O R S,N G I L,P G J K,N I J M,P M Q S,P K M Q,P K M O,P A B D,N J K R,P D G I,N I M Q],[k A A A,k A A G,k A A J,k A A M,k D G L,k B G K,k A A F,k A A S,k A A L,k A M G,k A L T,k E S B,k K O O,k A M L,k K O L,k D G M,k L R T,k F G O,k L R Q,k G S R]), ([N D F J,P B D I,P A B D,P I O R,N E K R,P E F J,N A K M,N I O Q,N J M Q],[k A A A,k A A B,k D S R,k E B J,k I B Q,k A L D,k G Q T,k D S L,k J O S])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N O R S,N G I L,N J K R,P A B D,P M Q R,P D G I,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k L R O,k B G K,k E B M,k E E L,k E G Q,k E M M,k K O M,k B K I,k A A F,k A A S,k A A L,k B K L,k E M A,k E M B,k A L T,k E T Q,k I R A,k E S K,k I Q Q,k B R S,k E Q T,k E I B,k E M Q,k E S B,k K O O,k A L S,k A Q T,k A J T,k D R D,k F T G,k L S A,k K O L,k E S L,k A S L,k B K M,k A B B,k G R T,k G S Q,k I Q R,k E O K,k F G O,k F G T,k J Q D,k J Q L,k D G B,k L R R,k L R T,k B E A,k D R J,k E O E,k E D J,k F G L,k F J A,k I B F,k I B J,k I B K,k I B S,k L S B,k D K F,k E T J,k K R I,k D E R,k D F E,k D L M,k A L F,k K O J,k K A D,k E L D]), ([N D I O,N B D F,N D E J,P G L M,P J M O,P O R S,N I O R,P A B D,N B D G,P G J K,P D G J,N I O Q],[k A A A,k A A B,k A A G,k A A O,k D G O,k A M M,k J B R,k I R D,k E G L,k A E O,k A M L,k E M I,k A F E,k G R T,k I Q R,k J G A,k F J F,k F A F,k D E R,k I E K,k K Q T,k I S I,k K I M,k D G A]),
  ([P B D I,P D I O,P D J K,P A B D,P O R S],[k A A A,k A A B,k A A O,k I E B,k D L J,k F J F,k A F D,k E M I,k F A D]), ([P D E K,P E J M,N D E O,N J K R,N G I L,P F G L,N F J M,P O R S,P J M O,N B D I,P M Q R,P A B D],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A F,k E S Q,k E S R,k A A L,k J Q S,k J S R,k J S T,k A A E,k K B G,k L A O,k E L E,k E I G,k K O K,k J F G,k D G I]),
  ([N D E K,N E K O,N M O Q,P D I M,P D G I,N E K M],[k J A K,k I S L,k E I I]), ([P K O R,N E K M,P O R S,N J K R,N G I L,P F G L,P J M O,N B D I,P M Q R,P A B D,N M O Q,P D G I,P G L M],[k A A A,k A A J,k A A K,k A A M,k A A O,k A E T,k J J F,k E G Q,k K O M,k F J F,k G I S,k G O L,k A D T,k I Q Q,k D G L,k I E A,k D O D,k A J D,k J K O,k L S I,k A Q T,k L D K,k E S R,k L S G,k E S L,k J S T,k D R L,k I S G,k J F I,k K R R,k E I L]),
  ([N E K M,P F G L,P A B D,P G J K,N J K R,N G I L,P D G I,N B D I,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L J S,k L S D,k D G E,k E G Q,k E M M,k K O M,k A A F,k B K L,k E M A,k E M D,k A L O,k I Q Q,k D G L,k G Q I,k B T A,k E K T,k E O F,k L S J,k E M I,k F T M,k J B O,k J K M,k L A A,k E T E,k E S O,k J T F,k I S L,k J E R,k E I L]), ([P E K M,P O R S,P G J K,P A B D,P D G J,N M O R,P M Q R,P K M Q],[k A A J,k L M S,k J S B,k J B O,k E T D]),
  ([P J K O,N G I L,P G J K,N J K R,P A B D,P D G I,P M Q R],[k A A A,k A A G,k A A M,k A A O,k L R O,k L S D,k B G K,k E B M,k E F J,k B M T,k E M B,k A L T,k A L O,k B A F,k G O T,k A M L,k J B R,k G A T,k L S L,k L S F,k D M G,k L S K]), ([N B D I,N G I L,P G J K,N J K R,P A B D,P D G I,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L R O,k L S D,k L S M,k B G K,k E G Q,k K O M,k A A F,k A A S,k A E B,k B K L,k E M A,k E M I,k I R A,k I Q Q,k D G L,k A J T,k G Q I,k F J F,k G I S,k A Q T,k F A J,k B T A,k E K T,k E O F,k L M S,k E S L,k L S I,k L S J,k I Q R,k E S R,k D I G,k J S O,k L J E,k K R T,k I E E,k D R O]),
  ([N G I L,P A B D,P E F M,P G J K,N J K R,P D G I,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k L R O,k L S D,k L S M,k L S O,k B G K,k D L K,k E B M,k E F J,k E G Q,k K O M,k A A F,k A A L,k D A F,k B K L,k E M A,k E M I,k A L T,k E T Q,k I R A,k A F D,k A L O,k E T S,k F A A,k I Q Q,k K O O,k G Q I,k F J F,k G I S,k A M L,k A Q T,k E O M,k K R A,k B T A,k E K T,k E O F,k A D Q,k I E B,k F A F,k E S L,k I B F,k K R T,k L S E,k E D D,k B Q Q,k E T I,k E T J,k D S K,k D S S,k J K L,k I E I,k G Q T]), ([P A B D,P G J K,P E F M,P D G I,N J K R,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L R O,k L S Q,k B G K,k E G Q,k B K I,k E L M,k A A F,k A A L,k E M A,k E M B,k A M E,k I R A,k I Q Q,k E M Q,k K O O,k A M B,k A Q T,k G E G,k E S L,k K A A,k I R G,k B M F,k E Q F,k E Q G,k F J A,k G I I,k G Q I,k A D O,k I B E,k A T S,k J J J,k E Q M,k G T S,k I R I,k D G M,k E S Q,k E S R,k J Q O,k J Q Q,k E Q K,k K A E,k J S S,k E I O,k J F B]),
  ([P G I L,N O R S,P D I O,N A B D,N B E F,N D E G,P D G I,P K M O,N J K R,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k A M I,k E G Q,k E M M,k B K I,k E L M,k B A M,k K A A,k A A F,k I R F,k A A L,k I Q Q,k B A L,k E M Q,k E Q F,k K O O,k F S D,k G A A,k G I I,k K R J,k A I T,k A O T,k D A T,k A T S,k J J J,k I R M,k F M D,k I R I,k J I L,k I R K,k D A G,k J I E,k A E G,k F K E,k D B A,k A E Q,k F L D,k I G L,k I K I,k A B J,k I K O,k D S L,k K A F,k F D T,k B I M,k E I O,k E I S,k J G D,k J O S,k K D S,k K R L,k D I M,k K R R,k K I O,k E Q K,k I O T,k J Q F,k D T A]), ([N D F J,N F J L,N G I L,N J K R,P D I L,N F J O],[k A A M,k D S O,k J B A,k A A L,k E I E,k K R I]),
  ([N I L O,P D F J,N B D I,N A B D,P F G O,P K M O,N O R S,N J K R,N L M Q,N G I L],[k A A A,k A A B,k A A K,k A A M,k A A O,k B I B,k D E L,k E I D,k E I E,k E G Q,k B K I,k A A L,k E I O,k K O I,k B S I,k G R A,k E M R,k K O O,k K R I,k F S D,k E I M,k I K O,k L A K,k J B J,k D A G,k A E M,k F L D,k I K I,k D K O,k K R R,k K D S]), ([N J M R,N B K M,P I L O,P F L M,P D I L,P D F J,N A B D,P M O R,P E I L,P I L R],[k A A A,k A A B,k A A G,k A A J,k B Q M,k J L T,k E G L,k I K E,k I Q R,k D A G,k I K I,k I K J,k K A I,k A L E])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P M R S,N E K M,P D G L,P G L M,P G J K,P E F J,N E K R,P I L O,P F L M,P D I L,P D F J,N A B D,P M O R,P I L R,P E L M,P K M R],[k A A J,k A A K,k A A O,k A R A,k F S G,k A Q T,k I K F,k A K J,k L T B,k G I D,k K R R,k I S I,k F J Q]), ([P B D F,N B K M,N F M O,N J K R,N B E F,P I L O,N F J M,P I L M,N E K M,P D I L,P F L M,N M R S],[k A A A,k A A G,k A A K,k A A M,k A A O,k L M D,k I S T,k J B G,k I K J,k E M M,k A A L,k I F Q,k A L E,k J J G,k K A I,k D B B,k D I M,k K R J,k A B J,k K B R,k F D T,k E I S,k I Q A,k K I R]),
  ([N B K M,P F L O,N J K R,N I M O,N D K M,N A B D,N F M O,N B E F,P I L O,N F J M,P I L M,N E K M,P D I L,N M R S,P E L M],[k A A A,k A A G,k A A J,k A A M,k B F L,k E G A,k E G Q,k I K F,k A A L,k L T E,k D A G,k D A J,k I Q R,k I T O,k A J M,k F J T,k E I I,k J J S,k K R J]), ([N E K M,N O R S,N J K R,P G J K,N B E F,N B D I,P M Q R,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L J S,k L R K,k A R L,k B G K,k D G E,k E G Q,k E M M,k E M O,k K O M,k B K I,k A A F,k A E A,k A E B,k A A L,k B K L,k E M A,k E M D,k A E T,k L S R,k A L O,k I Q Q,k B R S,k B S E,k E M Q,k E S B,k D J T,k A J S,k A J T,k K O O,k D A L,k D A Q,k D A R,k G Q Q,k F T G,k F T Q,k J J J,k K R G,k K O L,k A S L,k D K A,k L S S,k B K M,k A S O,k E I B,k E O K,k A T D,k I S O,k A E I,k F K E,k A E G,k F L T,k F M D,k J Q D,k J Q I,k J Q L,k J Q M,k L S T,k D E I,k L T A,k J I F,k K Q F,k E G J,k E L D,k B S T,k B F L,k B K A,k E I G,k L T D,k E O I,k J I A,k L T F,k F D R,k F S D,k A B J,k E I I,k D B A,k J J E]),
  ([N O R S,N B D I,P M Q R,N J K R,N B E F,P G J K,P E F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k L R K,k L T G,k B G K,k E G Q,k E M M,k A A F,k A A L,k L R O,k L S R,k I Q Q,k K T I,k E S B,k E M A,k F T I,k K O L,k F K A,k F Q M,k G I I,k I R E,k E I I,k L M Q,k D A G,k I S R,k I F Q]), ([P B K M,N F J M,P G J K,P O R S,N B E F,P K M Q,P M Q R,N F K M,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k I Q L,k A I I,k A J A,k E F F,k F E D,k A I G,k F S K,k B A F,k E M I,k G A T,k I L S,k D B A,k A B K]),
  ([P E K M,P O R S,P G J K,P D G J,N M O R,P M Q R,P K M Q],[k A A J,k L M S,k J S B,k J B O,k F K K]), ([P J K O,P D F J,N A B D,P G J K],[k A A A,k A A B,k A A G,k A A K,k E F F,k F K T,k B A F,k D A G,k F S T]),
  ([P D F G,P E G L,N A F G,N B K O,P O R S,P G L M,N D K M,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A O,k I T Q,k E F F,k E G L,k D E G,k B A F,k I Q R,k F T B,k I M D,k K R T,k J M E]), ([N F J M,N E K M,P J Q R,P D I L,P O R S,N A B D,N A F G,P G J K,P D G L,N B E F,P K M Q,P M Q R,N F K M,P K M O],[k A A A,k A A G,k A A J,k A A K,k A A O,k L T J,k A A F,k G Q I,k G Q J,k E E T,k E G I,k E K T,k E Q G,k I K F,k I S M,k I S S,k A K G,k A E I,k L T L,k F M A,k E M I,k F S K,k L T M,k D A G,k F L D,k I K J,k I M F,k K R T,k A L E,k B Q Q,k J J G,k K B I,k D I M,k E I Q,k K E D]),
  ([N B D I,P G J K,N B E F,P M Q R,N J K R,P E F M],[k A A A,k A A G,k A A J,k A A M,k A A O,k L R K,k L T I,k B G K,k D G E,k E G Q,k E M M,k K O M,k A A F,k A A L,k A E T,k L R O,k L S R,k I R A,k A L O,k I Q Q,k A A E,k B K L,k E M A,k E M B,k E M D,k D A L,k D A Q,k G Q Q,k B L K,k G Q I,k G E G,k E O L,k E K T,k E O F,k L T K,k I S M,k L T O,k F K E,k J K O,k J Q B,k F K D,k E O I,k L A A]), ([P F J M,P B D F,N I J M,P K M R,P D G J,P G J K,N F J L,P O R S,P J M O,P E F J],[k A A A,k A A O,k F L F,k F F M,k J K O,k D D B,k G I S,k A B O,k E M I,k F T M,k J B O,k L A A,k F E L,k E O I,k J R R]),
  ([P J K O,N F J M,P G L M,N A B D,P B D F,P D G J,P G J K],[k F L Q,k L T L,k D A L,k I S S]), ([N D F J,N E K O,P D G I,N B E F,N M O Q,N A B D,N I M Q,N F J M,P G L M],[k A A A,k A A B,k I S R,k I S S,k E B J,k E I I,k D A L,k A L D,k I E R,k D S K,k J K L]),
  ([N D G L,N B K O,N I M Q,N A K O,N I O R,N J O R,N D F G,N F J O,P E F I,N E K O,N J K T,N M O Q,P D G I,N B K M,N A B D],[k A A A,k A A G,k A A M,k A A O,k D A G,k D A L,k E G R,k K E A,k A A F,k K Q T,k I K K,k I F F,k B J A,k E I I,k B I T,k J K L,k K Q Q,k D S E,k D S K,k L A O,k I M E,k E B D,k K D M,k D D A,k D M G,k A B Q,k J L L,k J M B,k I E G,k I E E,k D R D,k G Q R,k I M K]), ([N D F G,P O R S,N B E F,N E K M,N A B D,N J K R,P G J K,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D A G,k L J S,k L R K,k B G K,k E B M,k E F J,k E G Q,k E M O,k K O M,k B K I,k A A F,k A A L,k B K L,k E M A,k E M B,k E M D,k I R A,k A L O,k I Q Q,k B S E,k E M Q,k A A E,k B L K,k G Q I,k G E G,k F T Q,k J J J,k E O L,k B T A,k E G I,k E K T,k E O F,k E Q G,k K Q J,k L T R,k L T J,k L T S,k I K J,k E M I,k F J F,k F S K,k G I S,k A D Q,k L T T,k F L D,k I M F,k K R T,k B Q Q,k K B I,k E I Q,k K E D,k D I M,k J J G,k M A A,k A L B,k J J F,k K B J,k D B A,k E L E,k K E E,k K O K,k D D D,k D J E,k D S I,k I B O,k I F E,k E F O,k I E E,k K Q Q,k J M D,k L A O,k D T D])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P O R S,N E K M,P G J K,N D K Q,N D K M,N B E F,N A B D,N J K R,P M Q R],[k A A A,k A A G,k A A J,k A A M,k A A O,k L J S,k M A B,k B G K,k E F J,k E G Q,k K O M,k A A F,k A A L,k E M A,k I Q M,k I T O,k F K Q,k F S R,k B A F,k I Q R,k A A E,k G Q I,k A Q I,k D A J,k K R B,k F S T,k F T B,k E G I,k E I J,k E K T,k F J J,k E M G,k E M I,k K R T,k I R O,k K Q Q,k I T Q,k A Q B,k F S K,k L T Q,k L A O,k J B S,k I M D,k I M G,k E F B,k J D S,k J M E,k E G K,k D Q L,k K L T]), ([P D F G,N G I L,N J K T,N J K R,N O R S,N D E G,P K M O,N D E L,N A B D,N D K Q,N D K M],[k A A A,k A A G,k A A J,k A A M,k A A O,k L M D,k A J D,k E G Q,k A K T,k I T O,k J E F,k A A F,k A A L,k F K O,k I Q R,k E I B,k E S B,k K O O,k D A J,k I T R,k K O I,k K O L,k B I O,k E R A,k A J M,k E I I,k D Q Q,k F S D,k K R J,k I K E,k J J R,k J J S,k E F D,k E G J,k J L S,k K O J,k K R R,k E F M,k L A K]),
  ([P E F G,P I O R,P K R S,P D F I,N I O Q,P B E J,N A K M,N B K M,N D F G,P F G O,N J M O,N I M O,P G L M,N E K M],[k A A A,k A A J,k A A K,k A A O,k J J R,k J J Q,k J J F,k B B E,k I B J,k I K D,k D D A,k D R E,k G Q R,k G S K,k I Q D,k F D T]), ([P M O Q,N J K T,N O R S,N L M R,N D G L,P B E J,N F J M,N B E F,N D F G,N E K M,N D E G,P E F I,N E K R,P K M O,N J K R],[k A A A,k A A G,k A A M,k A A O,k L M D,k E A S,k B K T,k E M M,k A A L,k F J A,k F S D,k K O O,k K Q B,k K R J,k E R A,k K A F,k B I Q,k E I O,k B I O,k J O S,k D Q Q,k D S D,k D S L,k M A F,k D B A,k D I G,k I B J,k K A G,k A O G,k E A T,k E B I,k L A K,k J L S,k K R R]),
  ([N D G L,N F J M,N E K M,P M Q R,N B E F,N J K R,N A B D,N D K Q,N D K M,P G J K],[k A A A,k A A G,k A A J,k A A O,k L J S,k L R K,k D A L,k M A D,k B G K,k E B M,k E G Q,k E M M,k A A F,k E M A,k A M A,k A M E,k I E R,k I F R,k A L O,k I F F,k E S B,k E B R,k A Q I,k F Q S,k F L S,k K O L,k K O I,k F J J,k A K F,k M A E,k M A G,k E F S,k E I I,k I J S,k J J E,k F D O,k D B A,k A B G]), ([P B K M,P A B E,N E K M,P K M Q,P M Q R],[k A G O,k F D S,k I A J,k A B I]),
  ([N M O Q,P F G L,N J K R,P B D F,N E K M,P D G L,N O R S,P A B E,P E F M,P B G I,N B K M,N F K M,N F J M,N G M O,N I J M,N L M Q],[k A A A,k A A G,k A A J,k A A K,k A A O,k L M D,k L D R,k A R F,k E L I,k E L J,k E M M,k A A F,k A A R,k F A J,k A A E,k B Q M,k K O L,k E K S,k E Q F,k E F O,k E I I,k I S M,k I S S,k I K G,k I I O,k F E G,k F L D,k A B J,k J Q I,k J Q R,k K R R,k F D T,k D T E,k K B R,k K B S,k I Q A,k E I S,k E L E,k K I R,k K O K,k D I M,k D S I,k J J B]), ([P E F I,P F O R,N J K T,N L M R,P A B E,N A K M,N D F L,P B D F,N I O Q,N I L O,N E K R,P I O R],[k A A A,k A A O,k L M D,k B M K,k J O S,k E F K,k E R A,k J O T,k B B M,k D S L,k F A I,k B B S,k D T B,k I F E,k D J I,k L A K,k I B J,k K R R,k J L R]),
  ([P G L M,N I L O,P D G I,N B K R,P B D J,N J K T,N F J M,P I O R,P A B E,N A K M,P B D F,N I O Q,N E K R,N O R S,N D L O,N B K M,P F G M,N D K R,P D G L],[k A A K,k A A M,k A A O,k L M D,k B B D,k J I B,k J I D,k D M Q,k E R A,k I K J,k D E O,k F A J,k A L M,k D T G,k M A L,k D I L,k K D S,k K R R,k E Q K,k L A K,k I B T,k E I E]), ([N E F I,N E K R,P B D I,N B E F,N B K R,P B D F,N J K R,P I Q S,N G L M,N J K T,N F J L,P I O R,N F J M],[k A A A,k A A G,k A A K,k A A O,k D I K,k D I L,k D I M,k D I O,k E M M,k A A F,k K D Q,k K D S,k A R A,k K R L,k K R R,k G E L,k K I O,k E L B,k I O T,k K F G,k D T A,k E B R,k J Q F,k I G B]),
  ([N E F G,P B D F,N O R S,N J K R,P B D I,N B E F,N F J M,N D K R,P D G L,P K M O,N E K M,P E F M,N I J M,P K M Q,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k D B A,k D I G,k D I I,k D I J,k A R K,k A R L,k L R K,k D L K,k E F J,k E M M,k B K I,k E L M,k A A F,k A A L,k G Q J,k M A J,k A E S,k A F D,k G E L,k E M Q,k E S B,k K O O,k A I T,k K F F,k B D O,k K R G,k K F D,k M A K,k F J A,k K R J,k D S Q,k K A F,k K A G,k F L D,k I F Q,k B I M,k E I O,k E L D,k A B J,k F B S,k E I Q,k E I S,k K O J,k F D T,k I Q B,k A O Q,k M A M,k M A O,k J O S,k J O T,k D S L,k B B S,k I F E,k I G L,k D J I,k A B G,k I B J,k E F L,k E F M,k I B L,k K O I,k K R I,k E L B,k I L K,k K R R,k D T G,k J L R]), ([N D F G,N F J M,N O R S,N E K M,N J K R,P K M O,P B D I,N B E F,N D K R,P D G L,P E F M,N I J M,P K M Q,P M Q R,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D A G,k E F J,k E M M,k K O M,k B K I,k E L M,k A A F,k A A L,k M A Q,k A T S,k E M Q,k E S B,k K O O,k A Q J,k J J E,k J I L,k K O L,k B I L,k E I B,k B I K,k E I I,k B I O,k B I J,k E I O,k F J A,k F S D,k K R J,k D S D,k I K M,k D S Q,k J J R,k I F Q,k I K E,k F Q S,k J O S,k D S L,k I F E,k I K T,k M A F,k D R I,k B K A,k K R I,k E L D,k E B S,k K O J]),
  ([P D F G,N O R S,N D E G,P K M O,N J K R,N A B D,N D K Q,N D K M,N D K L,P G J K],[k A A A,k A A G,k A A J,k A A M,k A J D,k E F J,k E G Q,k I R M,k I T O,k J E F,k A A F,k A A L,k B A F,k I Q R,k E I B,k E S B,k K O O,k F T B,k K O I,k K O L,k B I O,k M A E,k E I I,k D Q Q,k F S D,k K R J,k I K E,k I K F,k J J R,k J M J,k E F D]), ([N G L M,N B K M,N J K R,N O R S,N E K M,P K M O,P B D I,N B E F,N D K R,N D F G,P E F M,N I J M,P K M Q,P M Q R,N A B D],[k A A A,k A A B,k A A G,k A A M,k L R K,k D A G,k E B M,k B K I,k A A F,k A A L,k I F B,k B K B,k E A R,k E M Q,k E L D,k M A R,k J J J,k K O J,k I K I,k D S O,k I R K,k K R I,k E I E]),
  ([P D G L,P G L O,P J O R,P K R S,P E F J,N D F J,N E K M,P G L M],[k A A J,k J A T,k I S M,k J Q D,k F K E]), ([P F J M,P E F I,N O R S,P D G I,N B K M,P G J K,N A B D,P J O R,N E K M,P G L M,N J K R,P B D F],[k A A A,k A A B,k A A G,k A A M,k A A O,k I K I,k B G K,k E B M,k E E L,k E F J,k E M M,k B K I,k A A F,k A A L,k I R A,k A L D,k A Q O,k B A F,k E M Q,k E S B,k K O O,k G E L,k B B A,k J J J,k D S L,k K F D,k D S O,k I R K,k K R I,k E I E,k K O J,k E L D,k M B A,k D A L,k I F R,k I K K,k F Q S,k B I I,k J O S,k E I O])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N F J M,N E K M,N J K R,N B E F,P E F M,P M Q R,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A O,k L M D,k D I Q,k L J S,k L R K,k L T Q,k B G K,k E F J,k E M M,k E L M,k D A F,k B K L,k E M A,k E M B,k L S R,k A L T,k B A F,k K T G,k A L S,k A Q K,k A F F,k F J K,k F M A,k F M D,k A O T,k A Q D,k M A D,k M A I,k M A S,k M A R]), ([N E K M,P G J K,N B E F,N J K R,P E F M,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L M D,k A R K,k L J S,k L R K,k L T Q,k M B D,k B G K,k E B M,k E F J,k E M M,k E M O,k K O M,k B K I,k E L M,k A A F,k A A L,k D A F,k B K L,k E M A,k E M B,k L S R,k A E S,k A L T,k I F B,k B A F,k G E L,k B S E,k E M Q,k K T G,k B L R,k A L S,k A Q K,k F S A,k J J J,k A F F,k F J K,k F M A,k F M D,k A O T,k A Q D,k M A D,k B R S,k L M Q,k M A S,k B M B,k F J A,k F S D,k D A G,k B K M,k I B Q,k M A T,k I K I,k E O K,k D S O,k I R K,k M B B,k K R I,k D E B,k I E R,k E I E,k D A L,k K F I,k M B A,k E L D]),
  ([P G J K,P E F M,N B E F,N J K R,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k L R K,k L T Q,k M B E,k B G K,k E B M,k E M M,k K O M,k A A F,k A A L,k L R O,k L S R,k A E S,k A L O,k I F B,k K T I,k E Q T,k E M A,k E M B,k F R T,k B A D,k F K A,k G I I,k F Q O,k J S B,k J S K,k I R E,k E K S,k I F R,k F K M,k D A G,k D A L,k A K R,k I F Q,k J B O,k I S S,k E M I,k L M Q,k G I S]), ([P K M O,P B D F,P O R S,P D G L,P G L M,P F J M,P M Q R,P E K M,P E F J],[k A A A,k A A K,k A A O,k G I K,k A R A,k G B K,k L M S,k E M B,k B D F,k G E G,k J S B,k B D E,k I T B,k F R D,k I L M]),
  ([P B D F,P F J M,P D G L,P E F J,P O R S,P M Q R,P K R S,P G L M,P J Q R,P E K M],[k A A A,k A A B,k A A J,k A A K,k A A O,k L M D,k M B G,k E G L,k G D D,k D A F,k E M A,k K T A,k L O L,k F K S,k F M J,k G B O,k G B Q,k G D K,k E L F,k L Q D,k B R O,k L O B,k J D M,k E O F,k J R F,k I T J,k F K I]), ([N K M O,N D E J,P J Q R,P D G I,P D G L,P O R S,P F J M,P K R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E M A,k E G L,k K T A,k I Q Q,k G B Q,k G D K,k K T Q,k L O B,k E M I,k E O F,k J K S,k I T J,k F K G]),
  ([P F J M,P G L M,P O R S,P M Q R,P E K M,P J Q R,P D G I,P D G L,P K R S,N D F G,P B G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E G L,k A A F,k I R T,k A A L,k G M D,k I Q Q,k A R A,k M B I,k A Q T,k G E L,k A D R,k D A G,k D F D,k M B F,k E S L,k M B J,k G B K,k G I I,k G I K,k E J F,k E Q F,k L M S,k J S B,k K L G,k B D F,k E T D,k F I F,k B D E,k J B K,k I D I,k I E S,k G R I,k D B O]), ([P G L M,N D F G,P E K M,P M Q R,P D G L,P J Q R,P D G I,P K R S,P O R S,P B G J],[k A A A,k A A J,k A A K,k M B K,k B D B,k I S S,k E M A,k E M B,k G I K,k J S B,k L M S,k F K K,k J B K]),
  ([N G L M,P E K M,P O R S,P E F J,N L M Q],[k A A G,k A A M,k A A O,k L M D,k B K D,k A A F,k A A L,k D A F,k E K S,k E L F,k G I I,k L O L]), ([P E K M,P D G L,P M Q R,P J Q R,P D G I,P K R S,P O R S,P B G J,N L M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E G L,k I Q Q,k A R A,k M B M,k A Q T,k M B L,k I Q R,k A K K,k F J L,k F K A,k E M A]),
  ([P D F G,P E G L,P O R S,N M O Q,N B K O,P E J K,P G L M,N D K M],[k A A A,k A A B,k A A G,k A A J,k A A O,k I T Q,k E G L,k I T O,k A A F,k I Q R,k E I I,k F J Q,k I M D,k K Q Q,k K R T,k L A O,k J M E,k E F B]), ([P D E J,N A K M,N M O Q,P I L M,N E K M,N J K R,N D F G,N B K M,P F L M,P E G L,P E F O,P O R S,N B K O,P E J K],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A F,k E S L,k F J Q,k I K E,k I M D,k A A L,k D A G,k K R T,k A R G,k A A E,k I K J,k B Q R,k J L E,k K B I,k E L E,k E I Q,k K E E,k K O K,k K E D,k D D D,k D O J,k D M M,k J M D,k J J B,k D T D,k D S I,k L A O,k I B O,k K Q Q,k E F O]),
  ([P B D F,N I L Q,N E K M,P I L M,N J O R,P I Q R,N B E J,P D F J,N B K O],[k A A A,k A A B,k A A M,k I M F,k E F F,k K E D,k I F E,k D M M,k D S I,k J J G]), ([N J K O,N E K M,N J K R,P O R S,N G I L,P M Q R,P D G I,P D G L,P E F O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L J S,k E B K,k E G O,k E M G,k E M I,k E M M,k K O M,k A A F,k A A L,k B K L,k E M A,k I Q Q,k F J F,k F S K,k G A D,k G I S,k E I B,k G Q K,k G Q I,k A R A,k A D Q,k A J A,k A Q A,k B T A,k E E T,k E G I,k E K T,k E O F,k A Q T,k I K F,k I S M,k J K O,k A K E,k A K G,k F K E,k I S S,k D Q A,k M B Q,k M B R,k I S I,k A T Q,k I E K,k I M L,k J Q S,k G I F,k A D F,k L J E,k K B F,k D D T,k E I Q,k K B G,k E L E,k K O K,k M B S,k D A G,k G R T,k L S J]),
  ([P D G L,P O R S,N J K R,P M Q R,P D G I,P E F M,P B G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k E G Q,k E M M,k B K I,k A A F,k A A L,k I Q Q,k K T I,k E M Q,k A A E,k A R A,k G D B,k K R G,k A Q T,k B K R,k E O L,k M B O,k A R L,k J J I,k J T T,k E M A,k E M D,k G Q I,k B T A,k E K T,k E Q G,k I S M,k K A A,k F K E,k J Q J,k B F R,k D O Q,k M B T,k F J M,k G B T,k J K M,k I Q R,k I S I,k L A A,k E S O,k J Q S,k E O I,k D A G,k J Q B,k F K T,k D S R]), ([P B D G,P I M R,P F I M,P K R S,P D G I,N B E F],[k A A A,k A A B,k A A K,k A A O,k B B R,k I E R,k E G L,k G M D,k J O R,k I F F,k J L M,k F Q S,k A G J])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P I M R,N A E F,P F I M,P K R S,N I M Q,P B D F,P F K O,N D G L,P D G I,N B E F],[k A A A,k A A B,k A A K,k A A M,k A A O,k F K R,k M D B,k E B J,k E G L,k G M D,k A J F,k D A L,k I Q Q,k D R D,k E T L,k A R A,k J L O,k G E L,k J F K,k D G L,k G Q T,k G R T,k J O R,k A D I,k F G T]), ([P J K O,N D F J,P D G I,N E K M,P K R S,P K R T,N I M Q,P B D F,N D G L,N B E F,P K M R],[k A A A,k A A B,k A A K,k A A M,k A A O,k A M E,k E B J,k E G L,k B D F,k G M D,k A L D,k I Q Q,k B D E,k B O G,k D S K,k F F J,k G B T,k B K L,k M D D,k L A A,k E D G,k E I L,k E O I,k A M G,k I S R,k L J J,k J Q B]),
  ([N D F J,N E K M,N J K R,P O R S,P M Q R,P E F M,N B E F,P B D F],[k A A A,k A A B,k A A G,k A A M,k A A O,k L J S,k L R K,k M B E,k E B M,k E G Q,k E M M,k E M O,k K O M,k A A F,k A J G,k E M A,k E M D,k B J G,k D L B,k A L D,k I Q Q,k A K I,k G Q I,k M D A,k D S K,k A J T,k B T A,k E K G,k E K T,k A M E,k M D E,k E J L,k F J F,k G I S,k J K O,k A L K,k I S R,k L T T,k D T E,k E I I,k I E J,k J K L,k A Q G,k G Q T,k D D T,k L S J]), ([N E K M,P B D F,N B E F,P O R S,N J K R,P M Q R,P E F M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L J S,k L R K,k M B E,k M D F,k E G Q,k K O M,k A A L,k E M A,k D L B,k E T J,k F K T,k F L B,k F L D,k I F Q,k F K O,k G Q I,k M D A,k E J K,k E J L,k K Q J,k K R T,k B T A,k D A L,k F Q Q,k F J F,k F S K,k I E R,k A J A,k I M F,k M A A]),
  ([P B D G,P E K M,P K R S,P M Q R,P O R S,P D G I],[k A A A,k A A B,k A A K,k A A M,k A A O,k E G L,k F L K,k I F F,k I F I,k I Q Q,k A I E,k A R A,k A I D,k A Q T,k A G I,k A T E,k F Q O,k E M B,k F Q B,k F Q E,k K T A,k L O B,k F Q K,k E O F]), ([P J K M,P A B D,P D G I,P O R S,P K R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E G L,k B D B,k I Q Q,k G B K,k G B Q,k K T A,k K T Q,k L O B,k G D K,k E M I,k E O F,k J K S,k I T J,k E S T]),
  ([P B D F,P O R S,N B E F,P M Q R,N J K R,P E F M],[k A A A,k A A B,k A A K,k A A M,k A A O,k L M D,k L R K,k M B F,k M D G,k E F J,k E G Q,k E M M,k K O M,k D A F,k D L B,k I Q Q,k M D I,k K T G,k M D A,k A R A,k D A L,k G E L,k E T I,k M D J,k B F I,k D S K,k E J E,k E J F,k E J G,k B A D,k B E T,k F G Q,k G I O,k G I S,k A D G,k G S M,k D S T,k I T A,k M D D,k E I L]), ([P E O R,P J K O,P B G J,N B D F,P D F K,N G I L,P O R S],[k A A A,k A A B,k A A J,k A A K,k A A O,k E G L,k F K K,k B D F,k F I F,k J B K,k B D E,k I E S,k I D I,k D B O,k G R I]),
  ([P J K O,P K M R,N B D F,P E F M,P M Q R,P E F J,P B G J,N G I L,P O R S,N D G L,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A M D,k B K I,k E G L,k E L R,k A R A,k G B T,k J K M,k A O J,k A Q T,k G E L,k K T R,k L A A,k F J M,k D F D,k E D S,k I Q R,k M D L,k A E L,k D A G,k D E R,k J R Q,k J R T,k D G A,k E S O,k D E S,k D F F,k K I Q,k J B K,k J E Q,k E T E,k J T F]), ([P A B D,N A K M,N B D F,P K O R,N J K R,P O R S,N E K M,P J M O,P M Q R,N M O Q,P D G I,N D G L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A M E,k E B M,k E G Q,k K O M,k A A F,k A D R,k G I S,k G O L,k E T O,k I Q Q,k E A R,k D J A,k D F S,k J K O,k A Q T,k E S L,k I Q R,k D E R,k K B E,k K B G,k L S J,k A E O,k G R T,k I S F,k F G L]),
  ([N J K M,P O R S,N J K R,N G J K,N B D F,P M Q R,P D G I,P E F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k B J G,k D L D,k E J E,k E J F,k E J G,k E J Q,k E J R,k E G M,k K O M,k A A F,k M D A,k G Q I,k G Q J,k B S E,k I Q Q,k A M A,k A M E,k E A R,k B T A,k E K G,k A R A,k G D F,k M D M,k A Q T,k K Q J,k E J L,k L M S,k F J F,k F S K,k G A D,k A D Q,k A Q A,k M D O,k D A G,k D A J,k D A Q,k I Q M,k I T O,k J B S,k M B Q,k A Q I,k E I I,k F J J,k I M G,k D Q L,k J D S,k K L T,k E G K]), ([P O R S,P E F M,P M Q R,N J K R,N B E F],[k A A A,k A A B,k L R K,k M B F,k M D K,k E M M,k D L B,k M D Q,k M D A,k L J S,k M D J,k M D I,k D A L]),
  ([P D F G,N A B D,N J K R,N O R S,N G O Q,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L M D,k E G Q,k E M M,k B K I,k A A F,k I Q M,k A A L,k D A F,k I Q R,k B R S,k E M Q,k E S B,k A Q I,k K T G,k A K K,k F J L,k F J Q,k I F O,k F J R,k K O L,k F J J,k F K B,k E M A,k F M D,k A J D,k D Q Q,k B A D,k F L T,k A Q D,k J I K,k J J E,k E I B,k M A E,k E I I,k K O I,k F S D,k K R J,k I K E,k I K F,k J J R,k J M J,k E F D]), ([P M O Q,P D E J,P K M O,N J K R,P E F M,N I J M,P K M Q,P M Q R,N A B D,N G I L,N B E F],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M B F,k M D R,k B K T,k E M M,k A A F,k I E T,k A J G,k A A L,k E I B,k A R A,k F S D,k G A A,k G I I,k K M F,k K R J,k K O I,k K Q A,k A Q T,k I K E,k D A T,k E L L,k F J Q,k M D S,k A R D,k F M D,k A J B,k D A G,k D S D,k D Q Q,k J J R,k D I G,k K A G,k E L D,k K O J,k E I E,k L T A,k J I G,k L A K,k M A Q,k K R R,k A O F,k J L S,k E B I]),
  ([P D E J,N G I L,P K M O,N B E F,P E F M,N I J M,P K M Q,P M Q R,N A B D,N J K R],[k A A A,k A A G,k A A J,k A A K,k A A M,k K R F,k L R K,k M B F,k M D R,k M D T,k E M M,k K O M,k A A F,k I E T,k A A L,k E O E,k B L R,k B S J,k E S B,k A R A,k K M F,k F J S,k L M Q,k K M D,k K O L,k A Q T,k G E E,k A T G,k E I I,k M D S,k J J A,k D A G,k D B A,k D I G,k M A J,k I K K,k A B A,k D A L,k D B O,k M A K]), ([P B D I,N E K M,N G I L,P D G L,N J K R,N B K M,P K M O,N B E F,P E F M,N I J M,P K M Q,P M Q R,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M B E,k M D R,k M E A,k E B M,k E G Q,k E M M,k B K I,k A A F,k A A L,k I F B,k I Q R,k B R S,k B K G,k E I B,k E M Q,k D A G,k G B S,k I K M,k J J J,k B J J,k A O L,k E K L,k D A S,k F M D,k M A R,k M A T,k I K I,k D S O,k M B A,k K R I,k E L D,k E B S,k K O J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N E K M,N B K M,P K M O,N J K R,N G I L,N A B D,P D G L,N B E F,P E F M,N I J M,P K M Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A M F,k M B E,k M D R,k M E A,k M E B,k E G Q,k E M M,k B K I,k A A F,k A A L,k A E T,k D A Q,k G Q Q,k I Q Q,k I Q R,k B R S,k E I B,k E M Q,k E S B,k K M F,k D A M,k D A G,k G B S,k F T R,k I S O,k J J J,k K O L,k D E I,k L R R,k A E M,k B J J,k F K E,k D K L,k E K L,k B B L,k J Q D,k I K J,k L S T,k A L E,k I K I,k L T A,k K A I]), ([P E K M,P D G L,N I K Q,P E F J,N O R S,P K R S,P B D F,P K M O],[k A A G,k A A K,k A A M,k A A F,k A A L,k E S B,k G I I,k F Q M,k E K S,k L M Q,k I F Q,k I S S]),
  ([P D G L,N G I L,P K M O,P K M Q,P M Q R,N J K R,N B E F,N A B D,P E F M,N I J M],[k A A A,k A A G,k A A M,k A M F,k K R F,k M B F,k M D R,k M E A,k E G Q,k E M M,k K O M,k A A F,k A A L,k B J G,k I Q Q,k I Q R,k B L R,k E S B,k D A G,k K M D,k M E E,k M E D,k F S D,k E B E,k E K F,k L R R]), ([P B K M,N E K M,N I M O,N B E F,P K M O,P K M Q,P M Q R],[k A A G,k A A M,k M A J,k A A L,k D B A,k F S D,k J J E,k E I I]),
  ([N G I L,P K M O,N B E F,N J K R,P K M Q,P M Q R,N A B D,P E F M,N I J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k L R K,k M B F,k M D R,k M E A,k M E F,k E G Q,k E M M,k A A F,k A A L,k D R F,k D A L,k I Q R,k E A R,k E S B,k K M F,k K O O,k I E R,k I F F,k K M D,k K O L,k D S D,k A G J,k F Q M,k F Q S,k M E G,k I K K,k B I I,k E I I,k E I O,k F J A,k K R J,k J O S,k D R J,k D S L,k I B J,k M A F,k D B A]), ([N J K M,N A B D,N B E F,P E F M,P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L R K,k M B F,k M D R,k B K L,k E G M,k E M A,k E M B,k E M M,k B K I,k E L M,k A A F,k A A L,k I Q Q,k M E I,k E M Q,k E S B,k K M F,k A R A,k A M E,k K L G,k A Q T,k G E E,k G E L,k E Q F,k M D S,k L O J,k F S D,k G A A,k A J B,k D A G,k A T S,k J J J,k D A T,k L S S,k J I L,k I R K,k F M D,k D A R,k I K I,k M A Q]),
  ([P G L O,P D G L,P B D F,P F K M,P E F J,P J O R,N F K O,P M R S,N D F J],[k A A O,k J B D,k J A T,k I J A,k J R E,k F R B]), ([P L O R,N D F J,P D G I,N L O Q,N J K R],[k A A A,k A A B,k A A M,k E G Q,k K O J,k B K I,k I Q Q,k E I E,k E M S,k I R K,k G D G]),
  ([N A B D,P E F M,N J K R,N B E F,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L R K,k M B F,k M D R,k M E J,k E B M,k E G Q,k E M M,k E L O,k A A L,k B D B,k B O G,k I Q Q,k B R S,k K M F,k K O O,k B D A,k K S E,k A R A,k G B O,k B S A,k G B S,k A Q T,k G E L,k B R O,k B J J,k E J K,k M D S,k B F F,k E K L,k D A G,k F K S,k A L D,k M E L,k D S L,k E L D,k M E K,k D A L,k I E R,k I F F,k A G J,k F B K,k F Q Q,k F Q S,k D B A,k J O S,k J K K,k E I O]), ([P F K M,P B D F,P F I O,P A B D,N I O Q,N O R S,P D G I,P K R S,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E T K,k B R S,k E B J,k E G L,k A A F,k E T J,k A A L,k G M D,k B S A,k I Q Q,k E S B,k A J G,k B O R,k A R A,k D R F,k E M G,k G E E,k G E L,k G E I,k E M A,k J B B,k F F I,k E I O,k J F L,k D G M,k G Q T,k G R T,k J O S,k A D I,k F G T]),
  ([P J K M,N F K M],[k A A K,k B D A,k B D B]), ([P F J M,N I J M,N D F J,N O R S,N J K R,N G I L,P D G M,P A B D,P D G I,P K M O,P M Q R],[k A A A,k A A B,k A A G,k A A M,k A A O,k E B M,k E G Q,k E M M,k A A F,k A J G,k A A L,k I Q Q,k E S B,k D R F,k K O O,k G D L,k G D J,k E O E,k F J A,k G I I,k L R T,k D G M,k E D J,k G R T,k L S B,k A D I,k F G T]),
  ([N F J M,N D F J,N J K R,P D G I,N I M O],[k A A M,k D S Q,k I S R,k A A L,k E I I,k K R J]), ([P F K M,N D F J,P B G J,P M O Q,N G I L,P J L O,P A B D,N I O Q,N O R S,P D G I,P K R S,P M Q R],[k A A A,k A A B,k A A K,k A A M,k A A O,k E B J,k E G L,k A A L,k A L D,k I Q Q,k D S L,k A R A,k M E O,k G E L,k D E S,k I E S,k D F D,k J K T,k D B O,k F I A,k G R I,k I A R]),
  ([N D F J,N G I L,N J K R,N O R S,P D G M,P A B D,P D G I,P M Q R,P B G J,P J L O],[k A A A,k A A G,k A A M,k A A O,k L M D,k L S D,k B K T,k E G Q,k E M M,k A A F,k A A L,k D A F,k B K S,k I Q Q,k E S B,k K O O,k K T G,k K O L,k B M D,k M E S,k L M Q,k M E T,k B D A,k J T T,k E J E,k M E R]), ([P F K M,P D F J,P D G I,N I O Q,P K R S,P K O Q,P A B D,N O R S,P E F M,P M Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A R L,k D L J,k A L I,k A A L,k E S M,k A L G,k F T E,k E M B,k F A B,k I T I,k A F D,k E T A,k E T B,k D G M,k J R M,k J T D,k J A J,k J E S,k E I O])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P M O Q,P F I M,N B D F,P A B D,N O R S,N J K R,N G I L,P D G M,P D G I,N F K M,P G L O],[k A A A,k A A M,k A A O,k B B K,k D F B,k M E Q,k E M M,k A A L,k B K J,k E M A,k F T F,k K O O,k F J A,k G I I,k K G D,k L R T,k D F E,k D G M,k A L F,k I B F]), ([N D G L,P D G M,P M Q R,P D G I,N J K R,N G M O,N O R S,P A B D,P E F M,P B G J,N G J O],[k A A A,k A A G,k A A J,k A A K,k A A M,k L M D,k A M E,k E L J,k L S R,k E K L,k E G Q,k E M M,k K O M,k A A L,k K O L,k B O M,k E T O,k I Q Q,k E Q T,k K O O,k E J K,k D F R,k D F S,k A R A,k B J R,k A Q T,k M F A,k E S L,k E T J,k M F B,k I Q R,k M E Q,k D E R,k B J G,k E J E,k E J F,k K A D,k M F D,k D L G,k E I I,k E K F,k K B S,k L R R,k F G O,k J S K,k G T A,k E T F,k J G F,k I A F,k I G Q,k D B O]),
  ([N M O Q,N F K M,P A B D,P M Q R,P D G M,P D G I,P D G L,N J K R,N G M O,N O R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k E G D,k M E Q,k B K F,k D L G,k E L J,k E G Q,k A A F,k A A S,k D O B,k B K L,k E M B,k E L K,k K O L,k I Q Q,k E K S,k E Q F,k A Q T,k E O E,k E I I,k I T G,k K A A,k E S L,k G D J,k I S G,k L R R,k I S R,k F G K,k F G O,k J S K,k G S D,k G S R,k G T A,k E T F,k F D F,k J G R,k I O M,k I G S,k D B O,k A B L,k I A F,k G S S,k J G F,k A I F,k D K R]), ([N G I L,N I L O,P A B D,N J K R,N A K M,N O R S,N E K M,P D G M,N I J M,P D G I,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E I E,k L R T,k E B M,k E G Q,k B K I,k A A F,k A A L,k I Q Q,k E M Q,k K O O,k K R I,k A R A,k D G M,k A Q T,k G R T,k E S L,k I B S,k D R I]),
  ([N F J M,N F K M,P D G I,P D G L,P A B D,N J K R,N A K M,N O R S,N E K M,P D G M,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M E Q,k D S Q,k E G Q,k E M M,k B K I,k E L M,k K A F,k A A F,k A A S,k I B E,k D O B,k A A L,k B K L,k E M A,k E T J,k A D O,k A T S,k E I O,k E M Q,k A Q T,k K O O,k E S L,k D E O,k D L A,k D R J,k I Q R,k I B J,k D E R,k K A G,k E L D,k K O J,k M F G,k A M B,k G T Q,k I B T,k I G G,k I R I,k G T S,k F G T,k E S R,k D G M,k J Q O,k J F B,k E Q K,k J S S]), ([P G I L,P M O Q,P D G I,N O R S,N I O Q,P A B D,P K R S,P D G L,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A M B,k M E Q,k B K I,k E G L,k E L M,k K A A,k A A F,k D O B,k A A L,k E M A,k I Q Q,k B M F,k E M Q,k A Q T,k F J A,k G I I,k E Q M,k E S L,k A D O,k I B E,k A T S,k J J J,k I R G,k G T S,k I R I,k D G M,k E S Q,k E S R,k J Q O,k J Q Q,k E Q K,k K A E,k J S S,k E I O,k J F B]),
  ([N F K M,P A B D,N O R S,N J K R,P D G M,P D G I,P M Q R,P D G L,N G M O],[k A A A,k A A M,k M E Q,k M F F,k E F J,k E M M,k A A L,k B K L,k E M A,k K O O,k K R J,k F J A,k G I I,k M F J,k M F I,k L R T,k B B G,k M E R,k D G M,k A L J,k I B F,k A L F]), ([P E F M,N B E F,P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k L R K,k M B F,k M D R,k M E M,k B K T,k E G Q,k E M M,k E L O,k A A F,k A A L,k D A F,k B J D,k D L B,k K M E,k B K S,k E T O,k I Q Q,k B R S,k E S B,k K O O,k K T G,k D G D,k A R A,k B S A,k G B S,k K M D,k B M D,k G E L,k B J J,k E J K,k B F F,k M F E,k M F K,k B B T,k B F A,k M F B,k L M Q,k K S E,k E J T,k M E L,k M E T,k E Q M,k K A O]),
  ([N B E F,P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L R K,k M F L,k E G Q,k E M M,k K O M,k B K I,k A A F,k A A L,k A G A,k D J F,k D J G,k I R Q,k I Q Q,k E M Q,k B F M,k B B O,k D K T,k E E G,k A R A,k A R B,k J I O,k J I Q,k B F O,k B B Q,k A Q T,k A R J,k G E L,k A G K,k E M D,k A R T,k A Q R,k K G D,k I G D,k A Q G,k I E R,k D M A,k E I I,k E K S,k D I G,k K F J,k I R T,k E S B,k D A L,k D F T,k E S L,k L M K,k G Q T,k D G L,k L S J,k J A G,k E M I,k K E G,k A T K,k G B T,k E S O,k L A A,k E I L,k J E R,k M D D,k J T F,k D E S,k E T E,k J B K]), ([P O R S,P E F J,P B E F,P J Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E G L,k A A F,k F M J,k F M K,k F M O,k F M F,k E M A,k E M I,k K R T,k K S A,k D M G,k G Q I,k F S K,k B Q Q,k E G I,k A J A,k I M I,k I K S,k K B J,k D O J,k E L E,k K E E]),
  ([N M O Q,P B D G,P D G I,P M Q R,N G I L,N J K R],[k A A A,k A A G,k A A K,k A A M,k A A O,k L M D,k M F M,k E G Q,k E M M,k A A F,k D A F,k F L K,k F L L,k F M F,k I F I,k I Q Q,k E O E,k E O M,k D B S,k D M I,k A I E,k A R A,k F M J,k I F S,k M F O,k F R M,k A Q T,k E M A,k E M B,k E S B,k F Q O,k K F D,k K O L,k E B E,k E I I,k L R R,k I K K,k G S J,k F D R]), ([N D G L,N G I L,P D G I,P M Q R,N J K R],[k A A A,k A A G,k A A K,k A A M,k M F M,k E G Q,k E M M,k A A F,k A A L,k F M F,k I Q Q,k E A R,k D B S,k D M G,k D M I,k A R A,k F A J,k F M J,k B B D,k F O F,k A A Q,k E M A,k D A L,k M F Q,k F S D,k K R J,k I K R,k I K S,k K A G,k D O I,k E A T,k K G B]),
  ([P M O Q,N G I L,N J K R,P B E F,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k A F M,k E E L,k E G Q,k B K I,k A A F,k F M J,k F M O,k A A L,k F M F,k E I B,k E M Q,k E M A,k B T D,k K O O,k K R J,k D B S,k D M G,k K O I,k F J A,k F S D,k G Q I,k E R A,k I K R,k I K T,k K A F,k K A G,k E I O,k E L D,k K O J,k E I E,k K R I,k L A K,k D R I,k K R R,k I B M,k K D T,k J M A,k D O Q,k D R E,k I L L,k G R Q,k I B L]), ([N G I L,P D G I,P M Q R,N J K R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M F M,k M F R,k E G Q,k E M M,k A A F,k A A L,k A D R,k F M F,k I Q Q,k A A E,k D B S,k A R A,k F M J,k F M K,k F M L,k F M O,k I F S,k M F S,k A Q T,k B K L,k E M A,k E M B,k B K O,k B K R,k E E A,k E K S,k E O E,k F Q O,k E O L,k A O E,k I R T,k M F O,k E O K,k E S B,k B Q J,k F O J,k K O L,k L R R,k K R R,k D T E,k K B R,k E F O,k G S J,k E I S,k F D R,k F D T,k I K Q,k I Q A,k D M M,k K I R]),
  ([P D G I,P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M F M,k M F T,k E G Q,k E M M,k B K I,k E L M,k A A F,k A A L,k A D R,k B A M,k F M I,k I R F,k I Q Q,k E M Q,k K O O,k A A E,k B A L,k D B S,k A F M,k A R A,k F M J,k F M L,k F M O,k F M Q,k K R G,k A Q Q,k A Q T,k E M A,k B K R,k I R K,k F M S,k E O L,k K A A,k M F O,k E Q F,k F J A,k F S D,k K R J,k A D O,k A I T,k I K I,k I K S,k I K T,k G T T,k I G M,k K A F,k D T A,k K B O,k I R G,k D R E,k D M M,k E I O,k E I S,k G S J,k J L Q,k F D T,k K R L,k I O T,k K I O]), ([P D E J,P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M F M,k M G A,k E G Q,k E M M,k K O M,k B K I,k A A F,k A J G,k A J J,k A A L,k A D R,k A K S,k F M F,k K T I,k E A A,k E M Q,k A L I,k I Q T,k F A J,k F M J,k F M K,k F M L,k F M O,k K O O,k A A E,k E T J,k D S K,k A J E,k D B S,k D M I,k F L E,k F L G,k F L I,k A Q T,k E M B,k E M G,k B K R,k K Q T,k E A B,k D A K,k K F E,k G S J,k B F D,k E O L,k E A E,k D Q O,k F D S,k F D T,k K A Q,k M F O,k K D O,k I K I,k I K Q,k I O R,k I O S,k E Q S,k K R L,k K A F,k D M K,k J O Q,k I Q G,k K R J,k E B E,k E K S,k E Q F,k I J T,k J T S,k E B D,k D D E,k D Q A,k D T Q,k I A B,k I K A,k K E L,k I Q F,k D B J,k B K E,k J L F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P E F J,P J M O,P A D G,N M O Q,N D E J,P F M O,P K R S,P B E F,P J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M F O,k E G L,k A A F,k A D R,k A R A,k F A J,k F M F,k E S B,k F O F,k D M I,k F L J,k F O J,k K F D,k A J O,k E B E,k D S A,k I A B,k I A G,k I Q F,k G S L,k F D T]), ([P M O R,P J M O,P E J K,P B D G,N M O Q,P E G M,P A D G,P B E F,N J K R,P F J M,P F M O],[k A A A,k A A G,k A A M,k A A O,k F I G,k F R F,k K F O,k F O J,k E G Q,k E M M,k A J Q,k G S G,k B F K,k F I M,k D S A,k A B R,k B F J,k F E S,k F Q A,k J G T,k J O B,k J O J,k E B E,k A M S,k I I I,k G R F,k G T I,k F D M,k I A B,k I O Q]),
  ([N J K M,P E K O,N D I L,P A D G,P B D G,P J K O,P E J K,N I M R,P E G J,P O R S,P F K M,P M Q R,N E F R],[k A A A,k A A B,k A A O,k E M B,k E M D,k J O M,k K I L,k G O J,k F I T,k F R S,k L F I,k E D G,k I D T,k I M B,k E A F,k G R B,k G R S,k I D O,k D A Q,k I I M]), ([P A B E,P J K M,N M O Q,P E J K,P G I K,P E G I,P B E F,P F O T,P F M T],[k F B D,k F A T,k J K I,k J I R,k E O Q]),
  ([N D G J,P J K M,P J M O,P K R S,N J M Q],[k A A A,k A A B,k A A G,k A A O,k E A L,k E A F,k E F F,k B A F,k G K D,k G K Q,k K T A]), ([P F K R,P J M O,P K R S,P E J K,P A D G,N M O Q,P G I K,P E G I,P B E F,N J K Q,N D I L,P B D G,P E G J,P O R S,P M Q R,P G I M],[k A A A,k A A M,k A A O,k B F K,k F O F,k K K I,k K K Q,k B F J,k A J L,k D O B,k D O D,k F Q A,k G O L,k J M R,k D R R,k E M I,k M G F,k A T I,k B O B,k M G G,k M G I,k G R B,k F Q B,k F Q K,k K T A]),
  ([P F K M,P E F K,P F M O,P K R S,P B E F],[k A A O,k A R M,k F M S,k F O K,k K T A]), ([P B E J,P A E F,P O R S,P K M R,P E F K,P E J M,P E J K,P G L R,P F G L,P J M O],[k A A A,k A A O,k F Q D,k I M L,k B K L,k F S K,k E M I,k K E G,k F Q G,k I D A,k L A A,k F E D,k E O I,k I Q K]),
  ([P A B E,P O R S,P B E F,P G L R,P E F K],[k A A G,k A A M,k A A O,k F A L,k F A O,k F A G,k K K F,k D M G,k D O R,k K E G,k I E D,k F J F]), ([P K O R,N J M Q,P A D G,N A B E,P J M O,P E J M,P O R S],[k A A A,k A A B,k A A G,k A A O,k E F F,k F S K,k G O L,k B A F,k I M L,k K A R,k G R B,k E A L]),
  ([P J M O,P F M O,P A D G,P G L R,P M Q R,N M O Q,P E G I,N D I L,P B D G,P E G J,N J K R],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M F M,k M G A,k M G B,k B K T,k E G Q,k E M M,k K O M,k A A F,k A A L,k D A F,k D R F,k B K S,k F M F,k G F F,k E A A,k A A E,k K T G,k D T L,k D M G,k B L K,k A S M,k B Q B,k E O L,k M G D,k D M Q,k M G E,k E S B,k M G J,k D O F,k K F Q,k A F R,k M G K,k M G M,k D R K,k F Q S,k K E F,k M G O,k K E G,k F O D,k L A A,k E O I,k J Q K,k E A L,k G R B,k G R L,k M G L]), ([N M O Q,P A D G,P G L R,P M Q R,P E G I,N D I L,P B D G,P E G J,N J K R,P G L Q],[k A A A,k A A G,k A A M,k A A O,k M F M,k M G A,k B K T,k E B M,k E G Q,k E M M,k B K S,k F M F,k D T L,k D M G,k K B S,k M G Q,k E O E,k B K J,k I S A,k G F I,k F O K,k K T A]),
  ([N K O R,N A B E,P A D G,P E J K,P M O R,P K R S],[k A A A,k A A B,k A A G,k A A O,k E M I,k E F F,k K T F,k B A F,k D A D,k G G L,k B R S,k F S O,k G O Q,k I M R,k K B B,k G R B,k E A F]), ([P O R S,P K O R,P G L O,P B E F,P M O R],[k A A A,k A A M,k A A O,k G O L,k G Q I,k K T Q,k D O D,k E M A,k F O A,k M E Q]),
  ([P E F K,P J O R,P G L O,P J L O,P A D G,P K R S,P M O Q,N A B E,N E F J,N D E J,P B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A F R,k F O F,k E F F,k E G L,k D M O,k D M R,k A A L,k G M D,k A F Q,k B A F,k I Q Q,k K F R,k K G D,k K O O,k K E T,k D R M,k D O K,k E A B,k E A M,k G R B,k G R L,k I Q E,k F D T,k A B M,k I A E,k G R F,k F S D,k I M S,k K A J,k F E A,k I A M]), ([N A B E,P A D G,P E G J,N J K R,P B E F,P M O Q,P G L O,P J L O,N E F J,N D E J],[k A A A,k A A B,k A A M,k A A O,k L M D,k D R G,k B K T,k E M M,k D M O,k A A L,k B K S,k B T D,k G M F,k M G S,k E S I,k B M A,k B O R,k M G T,k B K M,k E M G,k E O K,k M I A,k D O B,k D O D,k G O F,k K G S,k K J Q,k E M A,k F Q A,k B O G,k A S F,k K S K,k J I T,k F R Q,k E A F,k I J R,k G R B])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N E F K,N O R S,P B D G,P A B E,P M O Q,N D I L,P E G J,P K O Q,P G I O,P E G I,P B E F,P O Q S],[k A A A,k A A B,k A A K,k A A M,k J J O,k B T R,k A J L,k D O B,k F I L,k K J G,k K J Q,k G O F,k A D L,k F A S,k F B F,k D R Q,k E M A,k D O K,k J M S,k J O O,k J I T,k F I O,k E D J,k E A F,k I B A,k G S E,k I L E,k D A Q]), ([P E F K,P A B E,P B E F,P M O Q,P F J L,P J L O,P K R S],[k A A M,k F A K,k F A M,k A A L,k K A K,k K G D,k F J A,k D O K,k I B G]),
  ([N G I L,P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M F M,k M F T,k M G B,k E G Q,k E M M,k A A L,k D A F,k A M F,k D D E,k D F I,k D T O,k D T Q,k D R F,k B G M,k F M F,k K O O,k A M D,k K O J,k K O K,k A J E,k E A B,k E R A,k E B A,k E K A,k E B B,k L A R,k D Q A,k D Q D,k E B D,k M G R,k B T A,k M F S,k D M O,k M I B,k M I E,k D O B,k D O F,k G O F,k K K I,k K L F,k E M A,k F A T,k F B I,k D O K,k I S E,k G O Q,k B R S,k M I D,k J S D,k E D M]), ([N G J K,P A D G,N A E J,N L O Q,N E F R,N J K R,N O R S,P G I L,N J K O],[k A A B,k K L I,k B J D,k E Q M,k E J T,k K M B,k J O I,k E A T,k G T M]),
  ([N E G J,N O R S,N E F O,P G I L,P E G K,P J K M,N A F M,N E F M,N J K Q,N K M Q,P J L O,N B E G,N D E G],[k A A A,k A A B,k A A G,k A A M,k D J K,k E B L,k E F I,k I S E,k I F D,k B A F,k D G Q,k G K M,k L R A,k E Q M,k D G I,k J A B]), ([P M O Q,N L O Q,N E F R,N J K R,N E F M,N E F O,N B E G,N E F S,P M Q R,P A B E,N D E K,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k B T A,k M F M,k M G A,k M G B,k M I F,k E M M,k B K I,k B B E,k D O K,k A A L,k A F J,k D R F,k K T I,k E M S,k B A I,k G O Q,k F I O,k G O F,k A J E,k J S E,k G L E,k B R S,k D R Q,k E M A,k D J Q,k J S D,k I B A,k J O M,k I B D,k E M G,k M I I,k J O O,k J I T,k K L I,k K M F,k M I G,k E Q M,k D D M,k J E L,k J O I,k I L D,k D I B,k D A K,k G T L]),
  ([P M O R,N D I L,P G J K,N A F K,N M O Q,N B E J,N D E G,N E F R,P J M O,P G M O,N J K R],[k A A A,k A A G,k A A M,k J O J,k J O B,k E F J,k K O L,k J E M,k B A F,k E D D,k D I D,k G K O,k I I J,k D Q E,k D A Q,k G T J,k I A I]), ([N E F K,P A B E,N J K R,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M F M,k M G A,k M G B,k M I F,k B K T,k E B M,k E M M,k E L R,k A A F,k A R A,k B B E,k A J L,k D O A,k D O B,k D O D,k D O F,k A B F,k F A G,k D R F,k B K S,k D M Q,k B A I,k G O E,k L F R,k F I M,k K K I,k K K Q,k K L A,k K L F,k A B E,k A J E,k D T L,k G L E,k G T I,k F A T,k F B D,k F B G,k F B I,k D Q K,k I S A,k D O R,k G T F,k M I J,k E O E,k E Q F,k J A E,k I S D,k E D A,k K M A,k I R B,k A M S,k E B E,k M I K,k E S B,k F I T,k G O L,k L Q G,k E M I,k K M O,k I F D,k J A D,k I D R,k D A Q,k D G Q,k G R M]),
  ([P A B E,P M Q R,N J K R],[k A A A,k A A G,k A A M,k M F M,k M I F,k M I L,k A A F,k A A L,k F A K,k F A M,k K A A,k M E Q,k E Q F,k E M A,k K G D,k F J A,k D O K,k I B G]), ([N F K M,P F J M,P B E F,P M O Q,P K R S,P G I L,P G I O],[k A A A,k A A B,k A A G,k A A M,k A A O,k B K I,k E F F,k K A A,k K A J,k A A F,k D O B,k A A L,k B A F,k B M F,k E M Q,k E Q G,k K A L,k F O F,k F S D,k K A B,k G Q I,k I K R,k I K S,k E Q M,k D M O,k D O I,k K F L,k K G B,k E J T]),
  ([P E F K,N O R S,P G I L,P F J L,P F K M,P K R S,P B E F],[k A A A,k A A B,k A A G,k F O F,k L F R,k M G K,k B K I,k K B A,k E M S,k E Q M,k K F L]), ([N O R S,P M O Q,P G I L,N A B E,P E J K,P B E F,P F K M,N J K R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k L F R,k B K T,k E M M,k B K I,k F M I,k A A L,k D A F,k E S I,k B K S,k B R S,k E M S,k A J E,k D M F,k G O F,k G Q L,k K T G,k B S A,k G L E,k E M A,k B M D,k B O R,k D Q K,k B O G,k F M J,k B K Q,k E M G,k D M O,k D M T,k E O L,k K S K,k M I Q,k B E G,k D O A,k D O D,k D O E,k L R D,k K J Q,k B F B,k F R Q,k F Q A,k F O Q,k I J R,k D B K,k J O I,k E Q M,k J K E,k K L K,k D B G,k I J Q]),
  ([P M O Q,P B E F,P G I L,N A B E,P E J K,N J K R,P G I O],[k A A A,k A A G,k A A M,k A A O,k L M D,k B K T,k E M M,k A A L,k D A F,k B K S,k B T D,k G K B,k G Q L,k K R J,k K T G,k E R A,k K A F,k B M D,k B T F,k M I O,k B K Q,k M I R,k E O L,k E O O,k B T I,k F S O,k G O Q,k M F O,k D O K,k D M S,k F O M,k K J E,k L R D,k D O A,k F O A,k I M Q,k K T Q,k K E I]), ([P E F K,P O R S,P E J K,P K R S,N D G I,N A B E,N M O Q,P J Q R,P B E F,P F K M],[k A A G,k A A M,k A A O,k M F O,k F O A,k M G K,k D M S,k K T Q,k K B R,k K E K,k D D G,k M G S]),
  ([P O R S,P G I L,N A B E,P B E F,P K R S,P E J K,N D G I,N M O Q,P J Q R,P J Q S],[k A A A,k A A B,k A A G,k A A M,k A A O,k M F O,k E L R,k F M I,k A A F,k D M T,k A J E,k D M F,k E Q F,k B E G,k G L E,k K A A,k D Q K,k M I T,k D O A,k D O D,k D O G,k G O E,k L R D,k G O L,k B F J,k F Q A,k A S F,k I S D,k J I S,k E D A,k D B G,k K I B,k K M O,k F R S,k I M A]), ([P M Q R,N J K R],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M F M,k M G A,k M G B,k M I F,k M I M,k B K T,k E F J,k E M M,k E L Q,k A A F,k A A L,k D A F,k D R F,k F M I,k B K S,k B A F,k K O O,k A A E,k K T G,k A J E,k E A B,k B M D,k B Q B,k M I S,k B K Q,k E Q F,k E O L,k E O O,k J T S,k K A A,k M J A,k B R S,k E S B,k L M Q,k B S A,k D M O,k B O R,k M I Q,k E M G,k D O A,k D O D,k B R D,k K D A,k F R L,k B L S,k B O D,k F O J,k B K J,k K L G,k J I S,k E O E,k D B G,k G K O,k I G A,k D Q E])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N M Q R],[k A A G,k A A M,k A A O,k L M D,k A A F,k A A L,k D A F,k B T B,k E S F,k L A J,k B S F]), ([N E F M,P G I L,N D E G,N A B E,P E J K,P O R S,P F G M,N J O R,N M O R,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k M J D,k D B D,k A Q M,k J I S,k B K I,k E B J,k E L S,k A A S,k A J Q,k I S D,k B T A,k M J B,k D M E,k D M F,k D M J,k D B G,k B K G,k D S B,k D A Q,k B O O,k B O Q,k G G M,k G L L,k B R B,k D Q R,k E D A,k A G F,k K I B,k K M K,k K M O,k A G Q,k F O R,k F R S,k I T S,k J A D,k A I J,k I M A,k I M B,k E A F,k D Q I,k G R D,k G L A,k D D O,k E D L,k I J O,k G K D,k E O Q]),
  ([P G I L,N A B E,P B E F,P F M O,P F K L,P O R S,P F G M,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k E L Q,k F M I,k J T S,k A D R,k A A L,k G O Q,k M J B,k A J E,k B D R,k A A E,k F L A,k G O A,k A J G,k D R F,k J M K,k M J E,k A S A,k F O L,k F O R,k K D F,k K I K,k E Q O]), ([P E F M,N A B E,P F M O,P O R S,P A D G,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k A S D,k E F F,k A D R,k M J B,k F O R,k B A F,k F L A,k F M M,k K I D,k A J G,k E A F,k D R F,k G R B,k G R L,k I Q J,k I D B,k F E D]),
  ([N F O R,P K M O,P E J K,N A B E,P A D G,P F K M],[k A A A,k A A B,k A A G,k M J D,k E F F,k K I L,k M J B,k B A F,k E M B,k K I D,k F Q B,k E A F,k G R B]), ([N A B E,N M O Q,P F K M,P O R S,P B E F,P F K L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k B K I,k E F F,k E G L,k E L O,k E L Q,k A A F,k A D R,k B B T,k M J B,k B K G,k B A F,k F M F,k B E J,k K D A,k E Q F,k F L A,k F M M,k B B A,k A J E,k G O L,k A J G,k I Q Q,k M J F,k B O S,k D R F,k D T J,k B G M,k D D E,k D Q A,k D Q D,k M J G,k J I R,k E O Q,k M J I,k F O R,k F R S,k J K F,k I M B,k E A F,k G R B]),
  ([N G J K,P F O T,P A B E,P B E F,N M O Q,P F M T,P O R S,N E F R,P F K M,N D I L,N E F O],[k A A A,k A A B,k A A K,k A A M,k A A O,k M J D,k F A K,k B K I,k E A F,k E B J,k E E J,k E G L,k E J B,k F A J,k D O R,k M I M,k A J L,k D O A,k D O D,k B K G,k I T S,k I T T,k A J J,k D M R,k I Q Q,k F I T,k G O E,k G O L,k D R F,k G O A,k D T J,k A D M,k E D A,k B O S,k D R R,k K O S,k G S F,k K M K,k E A A,k D D E,k D F I,k D J J,k K M L,k M G G,k M G F]), ([P F O R,N M O Q,N E F M,P A B E,P B E F,P O R S,P F K M],[k A A A,k A A B,k A A G,k A A M,k A A O,k M J D,k E E F,k F B A,k B K I,k E B J,k E F F,k F A G,k A A F,k D O O,k F I T,k K K S,k K L E,k M I M,k B E L,k B K G,k B A F,k A J E,k D M F,k D M J,k E Q F,k F B G,k G O L,k G L L,k I S D,k J E J,k B O S,k D Q R,k M J K,k D D R,k D G Q,k I D M,k J K F,k K M Q,k I F D,k D A Q,k D G F,k A B D,k G R M,k I S B,k I D Q,k I D R,k E O Q,k D J M,k G K D,k G L A,k D L R]),
  ([N M O Q,P F K L,P B E F,P F K M,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M J D,k M J J,k B K I,k E F F,k E G L,k E L Q,k M J B,k F A J,k B K G,k B A F,k K D A,k G M D,k I Q Q,k F A Q,k D T J,k D O M,k M J L,k D O R,k K I A,k K I D,k K I L,k F B D,k E B Q,k E J F,k K K R,k I S B,k K I F,k E O T]), ([P F K L,P O R S,P B E F,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M J M,k E F F,k E G L,k E L O,k E L T,k A D R,k D A F,k L B B,k M J B,k B T A,k B A F,k B E J,k K J T,k B T F,k F L A,k F M M,k F J I,k F S O,k G O Q,k G O L,k B T I,k A J G,k I Q Q,k D O K,k B O S,k D R F,k F O M,k K B B,k I M R,k L R D,k E A F,k D D E,k G R B,k F A T,k I E M,k K K K,k D O R]),
  ([P O R S,P B E F,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M J D,k M J O,k B K I,k E G L,k E L Q,k A A L,k M J B,k D O A,k B K G,k A A E,k B D J,k F M M,k A R M,k F A K,k F M S,k F O A,k B D I,k I Q Q,k F O L,k K T Q,k D T J,k B F G,k K D E,k I M Q,k E Q D,k F S O,k F O E,k K E J,k K S B,k M J G,k E Q O,k D D E,k K D B]), ([P G I L,P E F M,P F K M,P B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k L F R,k M J Q,k B K I,k E L Q,k A A F,k F O L,k M J B,k E M S,k E S B,k K D F,k F M M,k F O J,k E Q R,k D M O,k K B A,k E Q M,k K G M,k A S F,k F O M,k F Q A,k K S J,k K J M,k F M T,k D O A]),
  ([P E F K,P A D G,P F K M,P B F M,P I L Q,P B E F,P K O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k A R M,k F M T,k L F R,k F O B,k E F F,k E G L,k M J B,k F O L,k E S I,k B A F,k B D J,k F M M,k K D D,k B D I,k D M O,k B L F,k I Q I,k K B M,k K S K,k F E B,k F O M,k I A M,k K G G,k G R L,k E A F]), ([N F M R,P K O R,P F K O],[k A A A,k A A K,k A A M,k K G L,k A A L,k E M G,k K G S]),
  ([P E F M,N A B E,P B E F,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k A F T,k L F R,k M J Q,k M J R,k B K I,k E G L,k A A F,k A D R,k M J B,k A F S,k E S I,k B G O,k B K G,k F M F,k E S B,k F L A,k F M M,k A J E,k F O J,k A J G,k I Q Q,k D Q D,k D R F,k D D E,k D T J,k D T Q,k K A T,k E Q B,k M J S,k D O D,k M J T,k A S F,k F Q A,k K J Q,k E M G,k F Q F,k G F O,k G R B,k E A F]), ([P K O R,P J K O,P A D G,N A B E,P E J K],[k A A A,k A A B,k A A G,k F Q F,k E F F,k G R B,k B A F,k E A F,k G K G])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N K O R,N A B E,P E J K,N E F M,N O R S,P M Q S],[k A A A,k A A B,k A A G,k A A M,k E Q B,k K S M,k B K I,k E B J,k A A F,k D O K,k A A L,k E M B,k B K G,k I S A,k E S B,k A T I,k G G G,k B L O,k I S B,k D D O,k G R D,k F Q J,k I J R,k E O E,k F R O]), ([P B E J,N E F R,P F M O,P F K M,N I J M,P M O R,N D E G,P E J K,P A D G,N B F J,P F R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k J M O,k E F F,k B B E,k A A L,k G O Q,k J E O,k M J B,k B A F,k B A I,k E E B,k F B M,k I O O,k J E J,k M K D,k F D M,k F Q F,k G R F,k E D M,k A M K,k E A F,k G L B,k J M T,k D Q J,k A G E,k D Q E,k G K O,k E O E,k F R O,k G O F,k I J Q,k E A Q]),
  ([P A D G,N A B E,P F K M,P B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k L F R,k M J Q,k M K A,k E B J,k E G L,k A A F,k B B E,k B B T,k A A L,k M J B,k E S I,k A R M,k D O K,k I S A,k F M F,k B S F,k E S B,k B A I,k A R E,k D O D,k A J E,k E S G,k A J J,k D R F,k M K D,k M K B,k E M G,k F R L,k G L B,k K J Q,k A I E,k D Q J,k F Q A,k J E J,k M K E,k D B L,k G R B,k J O J,k A M K,k E A F,k E O E,k J M T,k F R O,k G O F,k D B I,k E A Q,k I J Q]), ([N J K O,N A B E,P F K M,P B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k L F R,k M J Q,k M K A,k M K F,k E G O,k E M G,k B K I,k A A F,k B B E,k B B T,k A A L,k M J B,k E S I,k A R M,k D O K,k E M S,k B A I,k A R E,k G M D,k D O D,k G L B,k A J J,k I Q Q,k K J Q,k D D K,k D R F,k A B T,k D D E,k F Q A,k J E G,k J E J,k K M T,k A M L,k D D Q,k K L I,k I S D,k E Q M,k E Q F,k J O I,k F R O,k G O F,k D B K,k E D K,k I J R]),
  ([N A B E,P B E F,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k L F R,k M J Q,k M K A,k M K F,k M K G,k E F F,k E G L,k E L Q,k A A F,k B B T,k A R M,k F M K,k B A F,k B S F,k D O A,k A J J,k I Q Q,k E S G,k D R F,k D D E,k M K D,k G K G,k J O F,k D D I,k F Q A,k I R R,k K J L,k K J M,k K L O,k E Q R]), ([P E F R,P B E F,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k L F R,k M J Q,k M K I,k B K I,k E G L,k E L Q,k E L S,k A A F,k A A L,k F Q A,k E S I,k F A G,k F A J,k F A K,k F B G,k B K G,k B S F,k A A E,k A J E,k A J J,k I Q Q,k D O A,k D O D,k E S G,k D R F,k D T J,k K J B,k K J F,k K J M,k K K T,k K J Q,k K J O,k F B A,k F B E,k E Q R,k E M G,k E M B,k D O S,k J D G,k E D B,k K J I,k D Q A,k J K D,k E Q B,k K G L,k F A R,k D O K,k D O O,k K J R,k M G G]),
  ([N G I L,N I J M,N E F R,N O R S,P A B E,P K O Q,N E F K,P B E F,P O Q S,P M Q S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M J D,k A B F,k B T R,k B K I,k E E K,k E G L,k F A G,k A A F,k A R A,k D O D,k D O T,k M I F,k B G O,k B K G,k A J E,k E S B,k A J J,k I Q O,k I Q Q,k F I K,k K G S,k F D M,k G M D,k D Q A,k D Q D,k D R F,k D Q T,k A M F,k D F I,k D T J,k A D L,k A I K,k J M T,k F B M,k G T G,k A M D,k J M Q,k E A F,k K Q M,k K Q O,k G S E,k I J M,k D J T,k E A B,k D A Q,k J O D,k M I D,k E D D,k E K F,k I I J,k J O J]), ([P D G J,N E K L,N L O Q,N D G I,N E F R,P E J K,P A B E,N D E K,P F K M,N E F M,N O R S,N J K Q,P G I L,N J K O],[k A A G,k A A K,k A A M,k A A O,k M J D,k A K O,k I R J,k A R M,k A A F,k B B T,k D O K,k I R R,k A A L,k M I M,k A K M,k E J T,k I R B,k F B M,k J E J,k K L I,k E B S,k E Q M,k A O K,k I S D,k J E L,k J O I,k I S B,k E Q F,k D I B,k F I O,k G M L,k G O F,k D K G,k E D K,k I B D,k J O E,k G T L,k E O T,k D A K,k G I D,k I G E,k K M I,k E A T]),
  ([P K O R,P B E F,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k L M D,k M J D,k L F R,k M J Q,k M K I,k M K J,k B K I,k E B J,k E F F,k E G L,k E L R,k A A F,k B B E,k A A L,k M J B,k E S I,k F A G,k F A J,k F A K,k D O T,k J E O,k E M S,k B A F,k J E K,k E S B,k B A I,k B R Q,k J E J,k A J E,k A J J,k I Q Q,k A J L,k D O D,k B G F,k E E B,k D G Q,k D R F,k A K L,k M J T,k F B B,k J O F,k J O G,k D R T,k A S F,k E D M,k D O K,k I S A,k F I K,k G L B,k J O O,k M K K,k D Q J,k A T T,k G T F,k M K L,k A M K,k E A F,k J M T,k D J K,k D J L,k I F D,k G K M,k G K O,k E Q M,k E O E,k J A B,k F I O,k G O F,k D A Q,k E A Q,k G R M,k I B B]), ([P B E F,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k L M D,k M J D,k M J Q,k M K I,k M K J,k M K M,k B K I,k E B J,k E G L,k E L Q,k A A F,k A A L,k M J B,k F A G,k F A J,k D O T,k E E S,k E Q B,k B K G,k K S L,k E S B,k A J E,k D M I,k A J J,k I Q Q,k B G F,k E Q R,k B R F,k D R F,k D T J,k F B B,k B O I,k A T J,k K A T,k I T T,k J A A,k J K D,k A T I,k J O L,k A S D,k E O K,k D G F,k D Q A,k J O J,k I S A,k K L Q,k E O E,k J O A,k F I O,k G L I,k I F D,k D Q M,k I A T]),
  ([P G I L,N O R S,P F K M,N E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M K O,k B K I,k E B J,k E F F,k E L O,k E L R,k A A F,k B B E,k A J R,k D O T,k A A L,k D A F,k M J B,k D B F,k B K G,k B A F,k I O D,k E S B,k B A I,k B G F,k I O E,k A A E,k K K B,k B D J,k B M R,k G M D,k I O A,k J E J,k J G E,k J M M,k I G O,k B G I,k D M D,k A S K,k B D I,k I O B,k I G K,k A L G,k D G Q,k I R L,k A J G,k I F B,k A F I,k A S J,k K S Q,k A R S,k A J K,k D R F,k D G F,k D L T,k D R T,k D I S,k J A A,k J D F,k L R D,k E Q B,k E Q D,k A S F,k J O F,k J O G,k D J F,k I I D,k D L S,k G L B,k J O O,k D J O,k A T T,k M K L,k E A F,k A I M,k J M T,k D J K,k D J L,k G K M,k G K O,k E Q M,k E D T,k J A B,k F I O,k G O F,k D A Q,k D L F,k G R M,k I B B]), ([N G I L,N E F R,N B E F],[k A A A,k A A B,k A A G,k A A K,k M J D,k A G B,k B K I,k E F F,k M F M,k B G O,k B A F,k I O J,k J M M,k A G T,k L G F,k A F I,k E A F,k D J K,k J M T]),
  ([N E F R,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k M K O,k B K I,k E B J,k E F F,k E L R,k E L S,k A A F,k B B E,k A J R,k D O T,k A A L,k D A F,k M J B,k M K R,k B K G,k B A F,k I O D,k B A I,k A A E,k K K B,k B D J,k G M D,k I O A,k J E J,k J G E,k J M M,k M K Q,k I G O,k A S K,k B D I,k B R B,k D G Q,k A J G,k I F B,k B R R,k A F I,k A R S,k D R F,k D G F,k B R T,k D I S,k J D F,k J E I,k L R D,k E Q D,k D L L,k A S F,k J O G,k D J F,k I I F,k G O Q,k E O R,k E Q G,k I I G,k I S D,k D L Q,k D A Q,k D G I,k K I B,k K M O,k K L L,k F I T,k G K D,k J M T,k D L R,k G R M,k G L A,k I D R,k D J M]), ([P O R S,P G J K,N B E F,P E F R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k M J D,k E B J,k E F F,k A A F,k M F M,k B A F,k G M D,k K I D,k B R R,k B G G,k G F E,k E M J,k B G E,k J A D,k J K A,k K B B,k F G J,k D G Q,k I F B,k A S D,k G O Q,k G R J,k E Q G,k D A Q,k I S D]),
  ([N I L M,N E F M,P G J K,P F K M],[k A A A,k A A B,k A A G,k A A M,k A R M,k M K O,k M K S,k B G K,k B K I,k E F F,k E L O,k A A F,k A A L,k D O A,k M K T,k J I J,k B A F,k B M F,k E Q F,k G O B,k A F K,k E Q M,k G O F,k E M S,k E M A,k G K M,k J I T,k D J K]), ([N E F M,P F K O,P G J K,P F K M,P G I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A R M,k M K O,k M K S,k M L A,k D L J,k E B J,k E F F,k A A F,k A A L,k A R A,k I R B,k M K T,k G A K,k I S D,k I I E,k B A F,k I F B,k E S B,k D A Q,k D G J,k K J I,k F G J,k G Q O,k G R J,k D F O,k D G Q,k G K O,k I S E,k E O E,k E M A,k G O F])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N J K M,P E F M,P F M O,P G J K,P D I M,P F K M],[k A A A,k A A G,k A A M,k M J D,k M K O,k B K L,k E F G,k E M B,k A A F,k A A L,k M J B,k B K K,k B A F,k B E T,k G E G,k K I L,k G E O,k A O M,k G B A,k B E S,k I R B,k E O E,k E Q F,k I F K,k L R G]), ([P F M O,P G J K,P G I L,P F K M],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M J D,k B E L,k M K O,k M K S,k D E Q,k D L J,k E B J,k E F F,k E L Q,k A A F,k A A L,k M J B,k M L B,k M K T,k B A F,k A S D,k G E O,k E S B,k G B A,k K G G,k A S B,k B S J,k E K S,k F G B,k D B A,k D B S,k G F A,k E S G,k B I A,k F B T,k G J T,k E D D,k M L D,k B J F,k G K E,k G K O,k K S J,k E O E,k E Q R,k I J E,k K D F,k K L S,k J S I,k F D F,k F E M,k J G J,k I G R,k G Q O,k D A Q,k I A A,k J E E,k I O I]),
  ([P G J K,P G I L,P F K M],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M J D,k M K O,k M K S,k M L E,k E F F,k E L Q,k A A L,k M J B,k M K T,k D J F,k K B A,k B A F,k E Q M,k K G G,k B S R,k G F A,k G J S,k E Q R,k K S J,k G K E,k E M A,k B E M,k B E Q]), ([N J K M,P G I L,P F K M],[k A A A,k A A G,k A A M,k M L F,k E M A,k A A F,k A A L,k K L G,k G O F,k E Q F]),
  ([P K M O,P E F M,P G I L,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k A R L,k B E Q,k M J R,k M L F,k M L G,k B K I,k E G L,k E L Q,k A A F,k A A L,k M J B,k B A D,k B E M,k E A F,k G B K,k G L R,k B K G,k A A E,k B A B,k A S D,k I F A,k I Q Q,k E S B,k B G T,k D A K,k G F E,k G J I,k E S T,k B G B,k K I F,k K D I,k E O T,k E Q O,k K I K,k D I S,k F F O,k G R J,k D G Q,k J B Q,k J F D,k E T E,k J T G]), ([P O R S,P F M O,N K M O,P G I L,P E F O],[k A A A,k A A B,k A A G,k A A M,k A A O,k E L Q,k A A L,k G F E,k G O Q,k A A E,k B G B,k K S B,k K D I,k E Q O]),
  ([P F M O,P E F M,P F J M,N G K L,P G I L,P D G J,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k A S D,k B G S,k B E O,k E M A,k E L Q,k A A L,k M L J,k B E R,k G L T,k G E O,k E R M,k M J R,k M L E,k E R S,k D M B,k E O Q,k B F S,k F G B,k D L B,k G A I,k G J K,k G F A,k D B A,k K S J,k E Q R,k K D F,k K L S,k J S I,k F D F,k I O L,k A I O,k A I R,k D M A,k D B Q,k G D J,k G R K]), ([N K M R,P L O R,P G I L,P J K M,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M E Q,k B K I,k E L O,k E L Q,k B A M,k A A L,k M J B,k M J R,k B S R,k K S E,k G J S,k E M S,k E Q R,k K S J,k G F A,k K G I,k K G M,k E A T,k D I O,k J R D,k F I D,k F K I,k F R B,k I A S,k I T I,k I J I,k D E S,k I R K,k I G J,k D A K,k G T R,k I A O,k D I B,k J F Q]),
  ([N B D J,P L Q S,P E F R,P O Q S,P M O Q,P A B D,P J K M,P K M R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B O G,k B K I,k D G Q,k E L O,k G B M,k K G K,k G M D,k F F E,k J G M,k D M O,k A S E,k K S Q,k E T F,k E T G,k E T A,k E M S,k J S M,k J T K,k J A R,k K J K,k D D S]), ([N O R S,P E F M,P G I L,P F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J R,k M K Q,k M L F,k M L G,k M L I,k B K I,k E G L,k E L Q,k B B T,k A A L,k B J D,k E A F,k B K G,k B J B,k B G T,k M L K,k K B A,k E Q M,k B S R,k M L L,k G J S,k G B M,k G J K,k E Q R,k I F A,k I Q Q,k E O Q,k D A K,k D F J,k G K B,k E R A,k M L M,k G R J,k F F Q,k F G J,k D I S,k K J M]),
  ([P E F M,P G I L,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k M J R,k M L F,k M L I,k M L O,k E G L,k E L O,k E L Q,k B B T,k A A L,k M J B,k B J D,k E A F,k G Q D,k A A E,k B D J,k G M D,k B J B,k B S S,k B D I,k B R R,k M L K,k B R T,k E J M,k K B A,k K E J,k B F G,k B M J,k B T J,k F J I,k G J B,k E Q O,k B T I,k J K S,k G F A,k I F A,k I Q Q,k K G R,k D A K,k D I S,k I E L,k I E O,k G R J,k D G Q,k J A Q,k J F J,k E T B,k J T E]), ([P G I L,P F K M],[k A A A,k A A B,k A A K,k A A M,k A A O,k L M D,k M J D,k M K O,k M K S,k M L F,k M L G,k M L Q,k E L Q,k B J D,k E A F,k G L T,k A R M,k I S E,k J I O,k B J B,k D I S,k D G Q,k I R L,k I F A,k D A K,k D F Q,k G R J,k I R S,k F G J,k K L R,k K J M,k E Q R]),
  ([N E F M,P J K M,N B E F,N G I L,P F G M,P F J M],[k A A A,k A A B,k A Q M,k A R E,k B K I,k A F K,k L G F,k B G O,k E A F,k D J K,k J I T]), ([N D G J,P E F M,N B E F,N G I L,P J K M,P E F R],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M J D,k B K I,k E A F,k E B J,k E F F,k E G L,k E L O,k A A F,k A A L,k M F L,k B G O,k B J F,k M K T,k B A F,k I Q S,k A M R,k D F M,k E S B,k G A S,k G K E,k K G G,k A J B,k A M D,k G K O,k D B A,k K S E,k G F A,k D Q D,k E S I,k K S K,k E M G,k J L B,k K B B,k F B T,k F G B,k G E O,k G Q O,k E O E,k D A Q,k I J E]),
  ([N M O Q,P M O R,N B E F,P E F J,P D G J,P B D G,N J M O,N K M Q],[k A A A,k A A B,k A A G,k A A K,k E K F,k E O E,k B R D,k E G L,k I J B,k E M G,k G A F,k J K S,k D B A,k F B T]), ([P E M O,N O R S,P F K M,N A B D,P B D G,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k M K O,k M K S,k M L R,k B K I,k E B J,k E F F,k E G L,k E L O,k A A F,k B B T,k A A L,k G L T,k M J B,k B K G,k B A F,k E S B,k B D J,k B B A,k M L S,k A R D,k M L T,k A F B,k I F A,k A R A,k G B M,k G D J,k G E D,k K S E,k M M A,k E S I,k F I A,k F Q T,k G E O,k J S M,k A G L,k I J B,k I J G,k I J I,k I F F,k A M F,k D D E,k D T J,k A M D,k G R B,k G R F,k K A T,k D A Q,k F D F,k I A Q,k E Q B,k I O F,k G B R,k K Q L,k E D M,k E A B,k G E I,k K S K,k I L I,k G D O,k E D J,k K M G])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N O R S,P B D G,P F K M,P J K M,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M K O,k M K S,k M L R,k M M B,k E F F,k E G L,k E L O,k B B T,k A A L,k M J B,k B A F,k B D J,k B B A,k M L S,k A R D,k M L T,k F L O,k I F A,k G B M,k G E D,k J K S,k J R D,k K S E,k E J K,k E I E,k E S I,k K S K,k F K I,k F R B,k G F A,k J A O,k A G L,k K G E,k D A Q,k I F F,k K Q L,k I L F,k E A B,k E D J,k K G F]), ([P B D G,N A B D,P F K M,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A O,k M J D,k M K O,k M K S,k M L R,k M M D,k B K I,k E G L,k E L Q,k G L T,k L J S,k M J B,k M K T,k B K G,k B R A,k G M D,k E A F,k B R R,k I F A,k E J M,k G B K,k G B Q,k J R O,k M B M,k J K A,k J K J,k J K S,k L O B,k F R D,k G F E,k E O R,k A G M,k A G R,k I F F,k I J D,k D T J,k A M D,k K I A,k D A Q,k E B Q,k I J F]),
  ([P O R S,N I J M,N J M Q,P D G L,P D G I,P E M O,N A B D,N K M O,P E F J,N K M T],[k A A A,k A A B,k A A J,k A A K,k A A O,k L M D,k M J D,k E G T,k L O L,k L O B,k B K I,k D A F,k M G A,k B T A,k E O F,k E O R,k B K G,k E L F,k J R O,k J E A,k J E D,k F K K,k F R D,k A K Q,k I L Q,k I T K,k G R A,k D E K]), ([N B E M,N J O Q,P O Q S,P E M O,P D G L,N A B D,P D G I,N K M O,P F J M,P E F J,N K O R,N K M T,P B G I,P E J M],[k A A A,k A A B,k A A O,k L M D,k M J D,k A G L,k B K I,k E G L,k E L Q,k G D L,k B K G,k I J J,k M M F,k E Q B,k E R M,k K S L,k B L O,k G D J,k E L G,k I J K,k B L J,k E O E,k J E B,k D E K,k E O K,k J S M,k G R A,k G R E,k I O G,k F D F]),
  ([P B E M,P E M O,P D G I,P F J M,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k A G R,k E G L,k A A F,k A A L,k M G A,k F Q T,k J R O,k F R D,k E S B,k F K F,k G D J,k I T J,k E O E]), ([P J K O,P E M O,P O Q S,P D G L,N A B D,P D G I,N K M O,P F J M,P E F J,N K M T,P B G I,P E J M],[k A A K,k M M I,k B D F,k G B R,k G D S,k M M G]),
  ([P E M O,P D G L,N K M R,N A B D,P D G I,N K M O,P E F J,N K M T,P B G I,P E J M,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L M D,k M J D,k M L R,k E M A,k D L J,k E G L,k E L O,k A R A,k B B T,k A A L,k A I L,k A Q T,k G D L,k M M I,k K S E,k F J L,k I J J,k I J L,k E I E,k E S I,k I Q R,k M M F,k M M J,k D A G,k E J K,k I J A,k G E I,k K S K,k J B D,k G D O,k E L D,k K O Q]), ([N A B D,P J K M,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L M D,k M J D,k M L R,k M M E,k E G L,k E L O,k B B T,k A A L,k M J B,k A B A,k D A K,k D A L,k D B O,k I Q Q,k A R A,k G B K,k G B M,k G B Q,k J J D,k J R D,k A Q T,k K S E,k M M K,k F J L,k E I E,k E S I,k B A E,k J K S,k I Q R,k L O B,k B O O,k E M G,k D A G,k G E I,k K S K,k F K S,k F K I,k G D O,k M E K,k I T J,k E L D,k K O Q]),
  ([N E M O,N O R S,N G I L,P D G J,P A B D,P E J M,P E F M,N K M R,N D F J,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k B K I,k E B J,k E G L,k E L O,k J K S,k A A L,k M I F,k B G O,k E M G,k K S E,k B D J,k J R D,k E J T,k E S I,k G E D,k E T A,k J K T,k K S K,k D E S,k F I D,k G F A,k A D J,k I A O,k K G E,k G R S,k G R T,k K Q L,k D F I,k D G M,k J A M,k J F O,k E I O]), ([N B D F,N F K L,N D F J,N A E M,P F K M,P B G J],[k A A A,k A A B,k D F A,k M L R,k E G L,k I A R,k I E S,k G R I,k D B O]),
  ([P K O Q,P D I O,N O R S,P D G I,P A B D,N A E M,P F K M,N D F J,P B G J,P E F M,N K M R,P E F K],[k A A A,k A A B,k A A M,k A A O,k L M D,k E L O,k A A L,k G E I,k K S E,k B E J,k E S I,k M M O,k K S K,k E T K,k I A O,k G F A,k J B B,k J F O,k E I O]), ([P D G I,N O R S,P A B D,N D F J,P E F J,P F K M,P B G J,P E F M,N K M R,P E M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M K O,k M K S,k M L R,k E M D,k B K I,k E B J,k E G L,k E L O,k A A F,k E S T,k A R A,k B B T,k A A L,k M G A,k J J D,k M L T,k B G O,k B K G,k E T O,k E S B,k I T J,k K S E,k B D J,k J R O,k I T L,k B J B,k G D J,k E S I,k G E D,k E T D,k D F Q,k E O E,k F I A,k G E O,k J S M,k A D J,k E T F,k G R T,k J G G,k K Q L,k D G M,k M M Q,k E J K,k G B R,k E K Q,k E Q B,k J B F,k J B M,k I A O,k D K S,k I E S]),
  ([N O R S,P J K M,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k M J D,k M K O,k M K S,k M L R,k M M L,k E F F,k A A F,k B B T,k A A L,k G L T,k M J B,k B A F,k E S B,k B B A,k M L S,k A R D,k M L T,k L G F,k G B M,k G D J,k J R D,k E T A,k I T I,k I T L,k M M M,k D L B,k M M R,k D F I,k G R S,k M M A,k A D J,k F I A]), ([P J K M],[k A A A,k A A B,k A A J,k A A K,k A A O,k M J D,k M E Q,k B K I,k E B J,k E G L,k M J B,k M K O,k M K S,k M L R,k M M L,k M M S,k B K G,k G M D,k M K T,k B R R,k E A F,k E J M,k L G F,k G B K,k G B Q,k J K A,k J K J,k J K S,k J R O,k L O B,k G F E,k E S T,k F I F,k E O R,k I T I,k A D K,k G R S,k G R T,k D F I,k D G F,k I T K,k D K S,k E I A,k I E S,k J F R,k I D D]),
  ([P F K M,P O R S],[k A A A,k A A G,k A A K,k M J D,k M M T,k M K O,k M K S,k M L R,k A A F,k E M B,k M K T,k E I B,k G E G,k L F G,k A R A]), ([N E F J,P O R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k M J D,k M M T,k M O A,k E F F,k E G L,k A A F,k A J J,k D M O,k D M Q,k D M R,k M J B,k E M A,k E M D,k D O B,k B A F,k I Q Q,k D R F,k G O A,k B M R,k B O E,k G Q I,k B A T,k B O O,k G M K,k B Q K,k E Q G,k B D E,k K A A,k A R Q,k A M F,k D D E,k G F E,k E B D,k K I D,k K I J,k E A F,k L F G,k D R K,k G R L,k F A L,k M G L,k G R B])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N D G I,N F K M,N A E O,P F K O,N J O R,N G I L,P D G J,N A F J,N B F J,N I M Q],[k A A A,k A A K,k A A O,k M J D,k M M T,k A M F,k D D E,k D F I,k E A A,k M I F,k E M E,k A M D,k G R F,k I D J,k G S E,k G M D,k I D E,k K M L,k D A Q,k B R M,k I I T,k E D G]), ([N A B D,P G L M,N F K M,N B E O,P F K O,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k M J D,k D A L,k E G L,k D O B,k M J B,k I T B,k A Q T,k I L M,k F J O,k D A G,k I Q R]),
  ([P B D F,N F O R,P D I M,N F K M,P D G I,P A B D,N A E O,N B E O,P F K O],[k A A A,k A A K,k A A O,k M J D,k M M T,k I D D,k E T L,k M G A,k E M E,k J F S,k I T A,k G M D,k E I L,k B R M]), ([P O R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k M O A,k M O B,k E B J,k E G L,k E L M,k A A F,k M J B,k E M A,k D O B,k B E I,k B D J,k F M M,k G D D,k G D E,k J M M,k J R O,k G Q I,k A Q T,k B D I,k G E D,k B R R,k L A G,k M K T,k F I F,k F R D,k E K T,k E Q G,k L A I,k B Q S,k E M J,k B F G,k D L B,k E A F,k K A A,k E S G,k B Q T,k I D K,k I D L,k I L R,k I L S,k J K A,k G F E,k K G T,k K Q K,k M O D,k I F F,k M O E,k G R T,k D G L,k M O F,k D F A,k M D L]),
  ([P O Q S,P D I M,P D G I,N D E K,P M Q S,P A D E,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M J D,k M M T,k M O G,k E G L,k A A F,k M G A,k B K L,k E M A,k E M B,k I Q Q,k E S B,k G M D,k K S M,k A R A,k K S R,k G B R,k A Q T,k E O E,k E M G,k A K K,k G D J,k I Q R,k D E T,k D A G,k J G E,k E T F,k J S K,k J S L,k L S I]), ([N O Q S,P I L M,N D E K,N B D I,N J K Q],[k A A A,k A A M,k L M D,k M M T,k A A L,k E S I,k E S J,k E M A,k K O F,k G I I,k D G G,k I S O]),
  ([P I L M,N B D I,P D G I,N D E K,P A D E,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k E G L,k M G A,k E M D,k I Q Q,k B D J,k B R K,k A R A,k G E D,k G D A,k A Q T,k K O E,k M O J,k A K K,k E S G,k I Q R,k M O I,k D A G,k D G L,k K Q I,k K Q K,k J S F,k J G G,k E T F]), ([N I L M,P D G I,P E L M,N D E K],[k A A A,k A A G,k A A M,k M M T,k A A F,k A A L,k E M A,k E I B,k E Q F,k I R I,k G I I,k A T R]),
  ([N B D F,P D G I,P A B D,N D E K,P I L M,N F K L],[k A A A,k A A B,k A A J,k A A K,k M J D,k D F A,k D L J,k A A S,k M G A,k A L G,k A A R,k F A E,k M O K,k A F D]), ([P B D I,N J K Q,N D F I,N G I M,P I L M,N B F I,P K O Q,N J R S,P E J K,P A B D,N A E F],[k A A A,k A A G,k A A O,k L M D,k M J D,k M M T,k M O G,k G Q T,k E B L,k K O E,k A A F,k M J B,k E M A,k E T T,k G R T,k E S G,k E S B,k G G M,k A D I,k K Q K,k F G O,k D K M,k J J G,k G B I,k D K K,k E I I,k K O F,k K S R,k E S I]),
  ([P D G I,P A B D,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k M O G,k D L J,k E F F,k E G L,k E L M,k A A F,k D O B,k A A L,k M G A,k E M A,k E M D,k I Q Q,k B E I,k E S B,k A Q T,k B D J,k G M D,k B R K,k F F K,k J Q A,k J R B,k B R F,k B D I,k G E D,k G D A,k E S Q,k E S S,k G B R,k D R S,k E M G,k M O L,k G E I,k K O E,k M O M,k E S G,k A A T,k E T I,k E T M,k F D I,k I T A,k A I B,k M O O,k M O J,k K S R,k E I I,k J B E,k D G L,k K Q I,k K Q K,k J S F,k J G G,k E T F]), ([P I M Q,P M Q S,P E F R,P B D G,P A B D,P G I K],[k A A A,k A A G,k A A K,k A A M,k A A O,k M J D,k B B E,k K O M,k G M D,k K Q M,k G A J,k G Q O,k F F G,k F G J,k D M L,k K J J]),
  ([N E F J,P M Q S,P E F R,N G J M,P B D G,P A B D,N B E F,N G I L],[k A A A,k A A B,k A A G,k A A O,k D I Q,k I F A,k E G L,k E A L,k J I I,k K J L,k G Q O,k F G J]), ([P O Q S,P B D G,N B F J,P A B D,P E F R,N B E F,N G I L,P G I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k L M D,k M J D,k M M T,k M O G,k A F L,k B G L,k D L J,k E L O,k A A F,k M F M,k B K L,k E M A,k B G M,k I F G,k A I B,k E S B,k G M D,k A F I,k K S Q,k K S R,k D J K,k B S F,k E O E,k E S G,k G F T,k M O R,k M O S,k D K M,k F F K,k G D J,k B A O,k G Q O,k I I Q,k G B F,k E B E]),
  ([N G I L,P A B D,P E F R,N B E F,N B F G,N D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k L M D,k M J D,k M M T,k M O G,k A F I,k D F I,k D T O,k D T I,k B K I,k A A F,k A A L,k L R K,k E M D,k D J J,k G Q M,k B K G,k E S B,k B O E,k B R K,k F D I,k D T J,k B Q L,k M O T,k G F G,k E S I,k B L E,k K O F,k G M F,k G D A,k D I O]), ([P A B D,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k M O Q,k B K I,k E F F,k E G L,k A A F,k A A S,k D O B,k A A L,k M J B,k E M A,k B A F,k E M Q,k A Q T,k B D J,k G M D,k K A B,k F B M,k B D I,k I F G,k A R S,k F A M,k M Q A,k K A A,k B M F,k E Q F,k B M E,k G I I,k K S R,k D T T,k E Q L,k E R A,k J J E,k G K B,k D F J,k G Q O,k F F K,k D I O,k I F A,k G M F,k E A I])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N O Q S,N E F J,P E F K,P B D G,N G J L],[k A A A,k A A B,k A A G,k A A M,k L M D,k M M T,k E G L,k A A F,k A J J,k D M O,k D M R,k A A L,k E R A,k E R J,k E S I,k E S J,k E M A,k I Q Q,k E J S,k G K B,k K F R,k G M F,k F S D,k D D F,k D R I,k E A I,k I K T,k I F A,k G R B,k F A M]), ([N E F J,N F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k M O G,k M Q B,k B K I,k E B J,k E F F,k E G L,k A A F,k A J J,k D M O,k D M Q,k D M T,k D O B,k M J B,k B K L,k E M A,k B A F,k I Q Q,k J I I,k E M Q,k E S B,k B D I,k G M D,k D A K,k A J E,k G M E,k K A B,k A R S,k E S G,k D Q D,k M Q D,k K S R,k E O E,k E Q F,k G F T,k K A A,k A M F,k D D E,k A M D,k D A Q,k I F B,k F A M,k F Q A,k K J L,k D R K,k E A L,k F Q J,k G R B]),
  ([P D I M,P A B E,P M Q S,P J M Q,P B D I,N B E J,N F J M],[k A A K,k A A O,k M J D,k I I J,k I I R,k M I M,k J S J,k I O J,k F D F]), ([N B E J,P D G J,P E F J,P M Q S,N D G I,N F K O,N M O Q,P J M Q,P A D G,P B D I],[k A A A,k A A G,k A A K,k A A O,k M J D,k M O G,k A L Q,k G D M,k G R B,k A A F,k M J B,k M Q F,k E S B,k B D J,k E D D,k G E D,k G J T,k E A A,k K Q I,k K Q K,k J S F,k I O F,k F D F]),
  ([P B E J,N D G I,N J R S,P O Q S,N B E F,P K O Q,P E J K],[k A A A,k A A G,k M J D,k A G J,k D T I,k L R K,k F Q R,k F B M,k D B A,k G A G,k J K K,k K Q L,k E A B]), ([N D G I,P B D I,P E F J,N F K O,P J M Q,P O Q S,P E J K,N G I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k M O G,k D D E,k D T I,k E B J,k E L O,k A K S,k A A F,k G D L,k M I F,k E M A,k E G E,k B A G,k A K T,k E S B,k B D J,k F M M,k G D D,k G B R,k A J B,k G E D,k K S Q,k K S R,k E M G,k D Q A,k B S F,k M Q I,k E S G,k M Q G,k E A F,k G B A,k D B A,k M Q F,k E D D,k G F J,k E A A,k K Q I,k K Q K,k J S F,k I O F,k F D F]),
  ([P O Q S,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L M D,k M J D,k M M T,k M O G,k M Q B,k M Q E,k E G L,k E L O,k A A F,k D O B,k A A L,k M J B,k B K L,k E M A,k E M D,k E S B,k A Q T,k B D J,k F M M,k G D D,k B R F,k F J O,k G E D,k K S Q,k K S R,k G B R,k I Q R,k B S F,k E K S,k E O E,k E Q F,k E M G,k D A G,k E S G,k G D J,k K A A,k G E I,k F L A,k L L F,k D S R,k I S T,k D A Q,k M Q J,k F L M,k I F F,k K Q K,k A G J,k L T T,k F Q Q]), ([N A B E,P F I L,N E K M,N E K L,N B E F],[k A A G,k D B A,k D B B,k A A F,k J I L,k J J G,k E I B]),
  ([P D G O,P E F J,P A D E,P G O Q,N D F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k L M D,k M J D,k M M T,k J D O,k E G L,k A A L,k M J B,k J G K,k B O E,k F E M,k B Q O,k J S G,k G J G,k E O O]), ([N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L M D,k M J D,k M M T,k M Q B,k M Q E,k M Q K,k B K I,k E B J,k E F F,k E G L,k E L O,k A A F,k D O B,k A A L,k M J B,k E M A,k E M D,k E L L,k E R A,k E S I,k E S J,k B A F,k E M Q,k A Q T,k F F K,k F M M,k B R K,k G K B,k G I G,k G I I,k A Q K,k F J O,k G D A,k J J J,k A K D,k I Q R,k K O F,k D Q B,k D A G,k F L A,k A L D,k D D B,k D S O,k D S G,k A B O,k G G Q,k M Q L,k M Q M,k F B M,k A M J,k D A O,k D A R,k I F F,k I G F,k D T O,k E B R,k J J L]),
  ([],[k A A A,k A A B,k A A G,k A A K,k A A M,k M J D,k M M T,k M O G,k M Q O,k E B J,k E F F,k E G L,k A A F,k B B E,k A A L,k B K L,k E M A,k E M B,k M K O,k M K S,k M L G,k B A F,k E S B,k B A I,k G O F,k F R K,k G E G,k E I B,k E O E,k A I A,k A R A,k G K O,k I F B,k I Q Q,k L G F,k M Q A,k I T E,k D A Q])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))) (.node (.node (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16))) (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20)))) (.node (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23))) (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.leaf rs27)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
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
  have he10 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [N R S T] := ⟨N R S T, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 13 14 15 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2.main
