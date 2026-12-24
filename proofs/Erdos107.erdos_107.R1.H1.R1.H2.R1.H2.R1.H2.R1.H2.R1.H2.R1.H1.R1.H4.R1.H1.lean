import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1962 original clauses, 387
learned clauses, 12598 unit-propagation hints, max 89 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [N D J K], [N J K M], [P F M Q]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m2F A B D J, .m2T A B D J, .m3T A B D J, .m1F A B D M,
  .m2F A B D M, .m3F A B D M, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m1T A B E G, .m3T A B E G, .m3T A B E I,
  .m3T A B F G, .m1F A B F J, .m1F A B F M, .m2T A B G I, .m1F A B G J, .m3F A B J M, .m3F A B M Q, .m3F A D E F,
  .m3F A D E J, .m3T A D E J, .m1T A D E K, .m1T A D F G, .m3T A D F G, .m1F A D F J, .m3F A D F J, .m3T A D F J
]
private def sp1 : List (OrigSpec) := [
  .m2F A D F K, .m2F A D F M, .m3F A D F M, .m1F A D G J, .m3F A D G J, .m1F A D I J, .m2F A D J K, .m3F A D J K,
  .m3T A D J L, .m3F A D J M, .m3F A D M Q, .m3T A E F G, .m3T A E F I, .m3T A E F K, .m1T A F G L, .m2T A F G O,
  .m3T A F G O, .m1F A F I J, .m3T A G I K, .m3T A G I L, .m3T A G I O, .m3T A G K L, .m3F A G L O, .m3F A J K Q,
  .m1T B D E F, .m3T B D E F, .m1T B D E G, .m1T B D E J, .m3T B D E J, .m1T B D F G, .m3T B D F G, .m1F B D F J
]
private def sp2 : List (OrigSpec) := [
  .m3F B D F J, .m3F B D F M, .m2T B D G I, .m1F B D G J, .m3F B D G J, .m3F B D G K, .m1F B D I J, .m3F B D J K,
  .m3T B D J L, .m2F B D J M, .m3F B D J M, .m3F B D J Q, .m3F B D M O, .m1F B D M Q, .m3F B D M Q, .m3F B D M R,
  .m3T B E F G, .m2F B E F J, .m3T B E F J, .m1F B E G J, .m1F B E I J, .m2F B F G J, .m3T B F G L, .m3T B F G M,
  .m1F B F I J, .m2T B F I L, .m3T B F I M, .m3T B F I O, .m3T B F J O, .m3T B G I L, .m3T B G I O, .m2F B J M Q
]
private def sp3 : List (OrigSpec) := [
  .m3F B J M Q, .m1F D E F G, .m1F D E F I, .m3F D E F I, .m1F D E F J, .m2F D E F J, .m3F D E F J, .m2F D E F K,
  .m1F D E F M, .m2F D E F M, .m2T D E G I, .m1F D E G J, .m3F D E G L, .m1F D E I J, .m1F D E I Q, .m1F D E J K,
  .m1F D E J M, .m3F D E J M, .m1F D E K M, .m1F D E M Q, .m2F D E M Q, .m1F D F G I, .m3F D F G I, .m2F D F G J,
  .m3T D F G J, .m3T D F G K, .m2T D F G L, .m3T D F G L, .m3T D F G O, .m1F D F I J, .m1F D F I K, .m3T D F I K
]
private def sp4 : List (OrigSpec) := [
  .m2T D F I L, .m3T D F I L, .m2T D F I O, .m3T D F I O, .m1F D F J K, .m3F D F J K, .m2T D F J L, .m1F D F J M,
  .m1T D F J M, .m3T D F J M, .m3T D F J Q, .m3T D F J R, .m1F D F K M, .m3F D F K M, .m1F D F K Q, .m3T D F M Q,
  .m1F D F M R, .m1F D G I J, .m2T D G I L, .m2T D G I O, .m3T D G I O, .m2T D G J K, .m3T D G J L, .m2T D G J O,
  .m3T D G J O, .m1F D G K M, .m2T D I J K, .m2T D I J L, .m1F D I J O, .m1F D I J Q, .m2F D J K M, .m3F D J K M
]
private def sp5 : List (OrigSpec) := [
  .m1F D J K O, .m3F D J K O, .m2F D J K Q, .m3F D J K Q, .m2F D J M O, .m3F D J M O, .m2F D J M Q, .m3F D J M Q,
  .m2F D J O Q, .m2F D J O R, .m3F D J O R, .m2F D J Q R, .m2T D K M Q, .m1F D M O Q, .m3F D M O Q, .m3F D M O R,
  .m3F D M O S, .m1F D M Q R, .m2F D M Q R, .m3F D M Q R, .m2F E F G I, .m3F E F G I, .m3T E F G J, .m2T E F G L,
  .m3T E F G L, .m2T E F G O, .m3T E F G O, .m1F E F I J, .m1F E F I K, .m2T E F I L, .m3T E F I L, .m1T E F I M
]
private def sp6 : List (OrigSpec) := [
  .m3T E F I M, .m1T E F J K, .m2F E F J K, .m3F E F J K, .m2T E F J L, .m2F E F J M, .m3F E F J M, .m3T E F J M,
  .m2T E F K L, .m3F E F K M, .m2T E F M Q, .m1F E G I J, .m3F E G I J, .m1F E G I L, .m1T E G I L, .m2T E G I L,
  .m3T E G I L, .m2T E G I O, .m3T E G I O, .m2T E G J L, .m3T E G J L, .m3T E G L O, .m2T E I J K, .m3F E I L O,
  .m3T E I L O, .m3F E J K M, .m3F E J K O, .m3F E J K Q, .m3T E L O R, .m3T E L Q R, .m3F E M O Q, .m3F E M O R
]
private def sp7 : List (OrigSpec) := [
  .m2F E M Q R, .m3T E O Q R, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L,
  .m3F F G I L, .m1F F G I O, .m3F F G I O, .m1T F G K L, .m2F F G K L, .m3F F G K O, .m3F F G L O, .m1F F I J K,
  .m2T F I J K, .m1F F I J L, .m1F F I J M, .m2F F I J M, .m1F F I J O, .m1F F I J Q, .m2F F I K M, .m3F F I K M,
  .m3F F I L O, .m2F F I M Q, .m2F F I O Q, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M
]
private def sp8 : List (OrigSpec) := [
  .m1F F J K O, .m3F F J K O, .m2F F J K Q, .m3F F J K Q, .m2F F J K S, .m3F F J K S, .m1T F J M Q, .m2F F J M Q,
  .m3F F J M Q, .m2F F J M T, .m3F F J M T, .m1F F J O Q, .m2F F J O Q, .m3F F J O Q, .m2F F K M Q, .m3F F K M Q,
  .m2F F K M S, .m3F F K M S, .m3T F K O S, .m3F F K Q R, .m2F F L M Q, .m1F F M O Q, .m3F F M O Q, .m3F F M O R,
  .m2T F M Q R, .m3T F M Q R, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m2T G I J L, .m3F G I J M, .m1F G I J O
]
private def sp9 : List (OrigSpec) := [
  .m3F G I J O, .m1T G I K L, .m2T G I K L, .m3T G I K L, .m2F G I K M, .m1F G I K O, .m2T G I K O, .m1F G I L O,
  .m1T G I L O, .m2T G I L O, .m3F G I L O, .m3T G I L O, .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m2T G I L R,
  .m3T G I L R, .m2T G I O R, .m2T G J K L, .m3T G J K L, .m3T G J K O, .m1T G K L O, .m3F G K L O, .m1T G K M O,
  .m2T G K M O, .m2T G K O R, .m1T G L M O, .m3T G L M O, .m3T G L M Q, .m3T G L O Q, .m2T G L O R, .m3T G L O R
]
private def sp10 : List (OrigSpec) := [
  .m3T G L Q R, .m2T G M O R, .m3T G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m1T I J K O, .m3T I J K O,
  .m3T I J K Q, .m3T I J K R, .m1T I J L O, .m2T I J L O, .m1T I J L Q, .m2T I J L R, .m1F I J O Q, .m3F I J O Q,
  .m2T I J O R, .m2F I K L M, .m2F I K L O, .m2F I K L Q, .m1F I K M Q, .m2T I K O R, .m3T I K O R, .m2F I L M Q,
  .m3T I L M R, .m1F I L O Q, .m1T I L O Q, .m2F I L O Q, .m2T I L O Q, .m1T I L O R, .m2F I L O R, .m2T I L O R
]
private def sp11 : List (OrigSpec) := [
  .m3T I L O R, .m2T I L O S, .m3T I L O S, .m1T I L Q R, .m2T I L Q R, .m2T I L R S, .m3T I L R S, .m2T I M Q R,
  .m2T I O Q R, .m3T I O Q R, .m1F I O Q S, .m2F I O R S, .m1T J K L M, .m1T J K L Q, .m1F J K M O, .m3F J K M O,
  .m1F J K M Q, .m3F J K M Q, .m2F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O R,
  .m1F J K Q R, .m3F J K Q R, .m2F J L O Q, .m3F J M O Q, .m1F J M O R, .m2T J M Q R, .m3F J M Q R, .m3F J M R S
]
private def sp12 : List (OrigSpec) := [
  .m2F J O R S, .m2F K L M R, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m2T K M O R,
  .m1T K M O T, .m2F K M O T, .m3T K M O T, .m2T K M Q R, .m3T K M Q R, .m1T K M Q T, .m3F K M Q T, .m2T K M S T,
  .m2F K O Q S, .m2T K O Q T, .m3T K O Q T, .m2F K O R S, .m2T K O R S, .m2F K Q S T, .m1T L M O R, .m2T L M Q R,
  .m1F L O Q R, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m1F L O Q S, .m2T L O R S, .m2F L Q R S, .m3F L Q R S
]
private def sp13 : List (OrigSpec) := [
  .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O Q T, .m3F M O Q T, .m3F M O R S, .m2F M O R T,
  .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m1T O Q R S, .m2F O Q R S,
  .m1T O Q R T, .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m1F O R S T, .m1T O R S T, .m2F O R S T, .m2T O R S T,
  .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G
]
private def sp14 : List (OrigSpec) := [
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E L, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D G I,
  .k5 A B D G L, .k5 A B D I L, .k5 A B D I O, .k5 A B D J L, .k5 A B D J O, .k5 A B D J Q, .k5 A B D J R, .k5 A B D M R,
  .k5 A B E F G, .k5 A B E G I, .k5 A B E G L, .k5 A B E G O, .k5 A B E I L, .k5 A B E I O, .k5 A B E J L, .k5 A B F G L,
  .k5 A B F G O, .k5 A B F I L, .k5 A B F J L, .k5 A B F K L, .k5 A B G I L, .k5 A B G I O, .k5 A B G K L, .k5 A B G L O
]
private def sp15 : List (OrigSpec) := [
  .k5 A B G L R, .k5 A D E F G, .k5 A D E F I, .k5 A D E F L, .k5 A D E G L, .k5 A D E I L, .k5 A D E I O, .k5 A D F G L,
  .k5 A D F G O, .k5 A D F I L, .k5 A D F I O, .k5 A D F I R, .k5 A D F J L, .k5 A D F J O, .k5 A D F O S, .k5 A D G I L,
  .k5 A D G I O, .k5 A D G J L, .k5 A D G L O, .k5 A D G O R, .k5 A D I J K, .k5 A D I L O, .k5 A D J M O, .k5 A D J M Q,
  .k5 A D J O R, .k5 A D L O R, .k5 A E F G K, .k5 A E F G L, .k5 A E F G O, .k5 A E F I L, .k5 A E F K L, .k5 A E G I L
]
private def sp16 : List (OrigSpec) := [
  .k5 A E G I O, .k5 A E G I R, .k5 A E G K L, .k5 A E G L O, .k5 A E G L R, .k5 A E I L O, .k5 A E I O R, .k5 A E J K L,
  .k5 A F G K L, .k5 A F G L O, .k5 A F G M O, .k5 A F G O R, .k5 A F I L O, .k5 A F J K L, .k5 A F J K Q, .k5 A F L O R,
  .k5 A G I K L, .k5 A G I L O, .k5 A G I L Q, .k5 A G I L R, .k5 A G I O R, .k5 A G I Q R, .k5 A G I R S, .k5 A G J K L,
  .k5 A G J L O, .k5 A G J M O, .k5 A G K R S, .k5 A G L O S, .k5 A G L R S, .k5 A G O R S, .k5 A I J K L, .k5 A I J K Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F L, .k5 B D E F O, .k5 B D E G I, .k5 B D E G L, .k5 B D E G O,
  .k5 B D E I L, .k5 B D E I O, .k5 B D E J L, .k5 B D E J M, .k5 B D E J O, .k5 B D E K L, .k5 B D E M Q, .k5 B D F G J,
  .k5 B D F G L, .k5 B D F G O, .k5 B D F I L, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O, .k5 B D F J Q,
  .k5 B D F K L, .k5 B D F K O, .k5 B D F M O, .k5 B D F M Q, .k5 B D F Q R, .k5 B D G I L, .k5 B D G I O, .k5 B D G J L
]
private def sp18 : List (OrigSpec) := [
  .k5 B D G J O, .k5 B D G L O, .k5 B D I L O, .k5 B D I L Q, .k5 B D I O R, .k5 B D J L O, .k5 B D J O R, .k5 B D J Q R,
  .k5 B D K O R, .k5 B D L O S, .k5 B D O Q R, .k5 B E F G L, .k5 B E F G O, .k5 B E F I L, .k5 B E F I O, .k5 B E F I R,
  .k5 B E F J L, .k5 B E F J M, .k5 B E F J O, .k5 B E F K L, .k5 B E F K O, .k5 B E F M Q, .k5 B E G I L, .k5 B E G I O,
  .k5 B E G J L, .k5 B E G L O, .k5 B E I K L, .k5 B E I L O, .k5 B E I L R, .k5 B E I O R, .k5 B E J K L, .k5 B E J L O
]
private def sp19 : List (OrigSpec) := [
  .k5 B E J O R, .k5 B E L O R, .k5 B F G K L, .k5 B F G L O, .k5 B F G L Q, .k5 B F G L R, .k5 B F I K L, .k5 B F I L O,
  .k5 B F I L R, .k5 B F I O R, .k5 B F I O S, .k5 B F I Q R, .k5 B F J K L, .k5 B F J O R, .k5 B F L O R, .k5 B F M Q R,
  .k5 B F M Q T, .k5 B F O R S, .k5 B G I J K, .k5 B G I K L, .k5 B G I L O, .k5 B G I L Q, .k5 B G I L R, .k5 B G I O R,
  .k5 B G I O S, .k5 B G I Q R, .k5 B G J K L, .k5 B G J L O, .k5 B G J O R, .k5 B G K R S, .k5 B G L O R, .k5 B G L O S
]
private def sp20 : List (OrigSpec) := [
  .k5 B G L R S, .k5 B G O R S, .k5 B I J K L, .k5 B I J K O, .k5 B I J K R, .k5 B I L O R, .k5 B J K O R, .k5 B J K O S,
  .k5 D E J K L, .k5 D F G K L, .k5 D F G L O, .k5 D F G L R, .k5 D F I J K, .k5 D F I L O, .k5 D F J K L, .k5 D F J K O,
  .k5 D F K L O, .k5 D F K L Q, .k5 D F M Q R, .k5 D G J K L, .k5 D G L R S, .k5 D G O R S, .k5 D I J K L, .k5 D K O Q R,
  .k5 D K O R S, .k5 D M O Q R, .k5 D M R S T, .k5 E F G K L, .k5 E F G L O, .k5 E F G L R, .k5 E F I K L, .k5 E F I L O
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K L, .k5 E F J K O,
  .k5 E F J L O, .k5 E F J M O, .k5 E F J O R, .k5 E F J Q R, .k5 E F K M S, .k5 E F L O R, .k5 E F L Q R, .k5 E F M Q R,
  .k5 E F M Q S, .k5 E G I J K, .k5 E G I K L, .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G I O R,
  .k5 E G I O S, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K L, .k5 E G J L O, .k5 E G J O R, .k5 E G K R S, .k5 E G L O R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G L Q R, .k5 E G L Q S, .k5 E G L R S, .k5 E G O Q R, .k5 E G O R S, .k5 E I J K L, .k5 E I J K O, .k5 E I J K Q,
  .k5 E I J K R, .k5 E I K O R, .k5 E I K Q S, .k5 E I L O R, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L R S, .k5 E I O Q R,
  .k5 E J K O R, .k5 E J K O S, .k5 E J L O T, .k5 E J O Q R, .k5 E J O R S, .k5 E L O Q R, .k5 E L O R S, .k5 E L R S T,
  .k5 E M O Q R, .k5 E M O R S, .k5 E O Q R T, .k5 E O R S T, .k5 F I J K L, .k5 F I J K O, .k5 F I J K Q, .k5 F I J M S
]
private def sp23 : List (OrigSpec) := [
  .k5 F I K M O, .k5 F I K O R, .k5 F I K Q R, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F J K L O, .k5 F J K L Q,
  .k5 F J K L R, .k5 F J K L S, .k5 F J K O R, .k5 F J K O S, .k5 F J K Q R, .k5 F J K R S, .k5 F J M Q R, .k5 F J O Q R,
  .k5 F K M O R, .k5 F K M Q R, .k5 F K O Q R, .k5 F K O Q T, .k5 F K O R S, .k5 F L O Q R, .k5 F L O R S, .k5 F M Q R S,
  .k5 F M Q R T, .k5 F M Q S T, .k5 F M R S T, .k5 F O Q R T, .k5 F O R S T, .k5 G I J K L, .k5 G I J K O, .k5 G I J K Q
]
private def sp24 : List (OrigSpec) := [
  .k5 G I J K R, .k5 G I K M O, .k5 G I K O R, .k5 G I K O S, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O,
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L R S, .k5 G I L R T,
  .k5 G I M Q R, .k5 G I O Q R, .k5 G I O R S, .k5 G I O S T, .k5 G I Q S T, .k5 G I R S T, .k5 G J K L O, .k5 G J K L Q,
  .k5 G J K L S, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q T, .k5 G J K R S, .k5 G J L O R, .k5 G J L Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 G J L Q S, .k5 G J L R S, .k5 G J M Q R, .k5 G J O Q R, .k5 G J O R T, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R,
  .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q T, .k5 G K O R S, .k5 G K Q R S, .k5 G K Q S T, .k5 G L O Q R, .k5 G L O R S,
  .k5 G L O R T, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q S T, .k5 G L R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T,
  .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K O Q, .k5 I J K O R
]
private def sp26 : List (OrigSpec) := [
  .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K S T, .k5 I J L O R, .k5 I J L O S, .k5 I J L Q R,
  .k5 I J L Q S, .k5 I J L R S, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M Q T, .k5 I J M R S, .k5 I J M S T,
  .k5 I J O Q R, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q R T, .k5 I J R S T, .k5 I K M O R, .k5 I K M Q R, .k5 I K M Q T,
  .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O R S, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T
]
private def sp27 : List (OrigSpec) := [
  .k5 I L O Q R, .k5 I L O R S, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O R S,
  .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 J K O Q T, .k5 J K O R S, .k5 J L O Q R, .k5 J M O Q R,
  .k5 J O Q R T, .k5 J O R S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O Q S T, .k5 L M O Q R, .k5 L M O R S,
  .k5 L M O R T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 O Q R S T
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D F K M, .k6 A B D F K S, .k6 A B D F M O, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F S T,
  .k6 A B D G K M, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J K Q, .k6 A B D K M Q, .k6 A B D K M R, .k6 A B D K M S, .k6 A B D K M T,
  .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D O Q S,
  .k6 A B D O Q T, .k6 A B D O R T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F J M, .k6 A B E F K M, .k6 A B E F L M
]
private def sp29 : List (OrigSpec) := [
  .k6 A B E F M S, .k6 A B E F O Q, .k6 A B E J K M, .k6 A B E J M Q, .k6 A B E J M T, .k6 A B E J O Q, .k6 A B F J K M, .k6 A B F J M Q,
  .k6 A B F J M S, .k6 A B F J M T, .k6 A B G J K M, .k6 A B G J L M, .k6 A B J M Q S, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M Q S T,
  .k6 A B M R S T, .k6 A B Q R S T, .k6 A D E F J M, .k6 A D E F K M, .k6 A D E F M S, .k6 A D E F M T, .k6 A D E I J M, .k6 A D E J K M,
  .k6 A D E J M S, .k6 A D E Q R S, .k6 A D F G I J, .k6 A D F G I O, .k6 A D F J K M, .k6 A D F K M R, .k6 A D F K M S, .k6 A D F K M T
]
private def sp30 : List (OrigSpec) := [
  .k6 A D F M S T, .k6 A D J K M Q, .k6 A D J K M R, .k6 A D J K M S, .k6 A D J K M T, .k6 A D J K O Q, .k6 A D J K O S, .k6 A D J K Q R,
  .k6 A D J K Q S, .k6 A D J K R S, .k6 A D J L O Q, .k6 A D J L Q R, .k6 A D J M O Q, .k6 A D J M O R, .k6 A D J M Q R, .k6 A D J M Q S,
  .k6 A D J M Q T, .k6 A D J M R S, .k6 A D J M S T, .k6 A D J O Q S, .k6 A D J O Q T, .k6 A D J O R S, .k6 A D J Q R S, .k6 A D J Q R T,
  .k6 A D K L O Q, .k6 A D K O R S, .k6 A D M O Q T, .k6 A D M O R S, .k6 A D M Q R S, .k6 A D M Q R T, .k6 A D M Q S T, .k6 A D M R S T
]
private def sp31 : List (OrigSpec) := [
  .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F G I M, .k6 A E F J K M, .k6 A E F J M T, .k6 A E G J K M, .k6 A E J O Q T, .k6 A E M O R S,
  .k6 A E M Q R S, .k6 A E M R S T, .k6 A F J M R T, .k6 A F J Q R T, .k6 A F K Q R S, .k6 A F M R S T, .k6 A I M O R S, .k6 A J Q R S T,
  .k6 A M O R S T, .k6 A M Q R S T, .k6 B D F G I J, .k6 B D F I K M, .k6 B D F J K M, .k6 B D F J M Q, .k6 B D F K L M, .k6 B D F K M R,
  .k6 B D F K M S, .k6 B D F K M T, .k6 B D F K R S, .k6 B D F M R S, .k6 B D F M R T, .k6 B D F M S T, .k6 B D G I J M, .k6 B D J K M Q
]
private def sp32 : List (OrigSpec) := [
  .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K O R, .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K Q T,
  .k6 B D J K R S, .k6 B D J K S T, .k6 B D J M O Q, .k6 B D J M Q R, .k6 B D J M Q S, .k6 B D J M Q T, .k6 B D J M R S, .k6 B D J M R T,
  .k6 B D J M S T, .k6 B D J O Q S, .k6 B D J O Q T, .k6 B D J O R T, .k6 B D J Q R T, .k6 B D K L O Q, .k6 B D K O R S, .k6 B D K O S T,
  .k6 B D K Q S T, .k6 B D M O R S, .k6 B D M O R T, .k6 B D M O S T, .k6 B D M Q R S, .k6 B D M Q R T, .k6 B D M Q S T, .k6 B D M R S T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D Q R S T, .k6 B E F G I J, .k6 B E F J K M, .k6 B E F J M S, .k6 B E F J O Q, .k6 B E F K M T, .k6 B E G I J M, .k6 B E G J L M,
  .k6 B E I O Q T, .k6 B F J K M Q, .k6 B F J O R S, .k6 B F M R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E F G I J, .k6 D E F I J M,
  .k6 D E F I K M, .k6 D E F I K Q, .k6 D E F I L M, .k6 D E F I L R, .k6 D E F J K M, .k6 D E F J L M, .k6 D E F J M O, .k6 D E F J M Q,
  .k6 D E F J M R, .k6 D E F J M S, .k6 D E F J M T, .k6 D E F J O Q, .k6 D E F K M R, .k6 D E F K M S, .k6 D E F K M T, .k6 D E F K Q R
]
private def sp34 : List (OrigSpec) := [
  .k6 D E F M S T, .k6 D E G I J M, .k6 D E G I J R, .k6 D E G I J T, .k6 D E G I K M, .k6 D E G I K O, .k6 D E G I K R, .k6 D E G I O R,
  .k6 D E G J K M, .k6 D E I J M T, .k6 D E I K M Q, .k6 D E I K M R, .k6 D E I K O Q, .k6 D E I K Q R, .k6 D E I K Q S, .k6 D E I L M Q,
  .k6 D E I L M S, .k6 D E I L Q S, .k6 D E I O Q S, .k6 D E I O Q T, .k6 D E J K M Q, .k6 D E J K M R, .k6 D E J K M S, .k6 D E J K M T,
  .k6 D E J K O Q, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J K R S, .k6 D E J L O Q, .k6 D E J M O Q, .k6 D E J M Q R, .k6 D E J M Q S
]
private def sp35 : List (OrigSpec) := [
  .k6 D E J M Q T, .k6 D E J M S T, .k6 D E J O Q S, .k6 D E J O Q T, .k6 D E J O R S, .k6 D E J Q R S, .k6 D E J Q R T, .k6 D E K L O Q,
  .k6 D E L O R T, .k6 D E L O S T, .k6 D E M O Q T, .k6 D E M O R S, .k6 D E M O R T, .k6 D E M O S T, .k6 D E M Q R S, .k6 D E M Q R T,
  .k6 D E M Q S T, .k6 D E M R S T, .k6 D E Q R S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q, .k6 D F G I J S, .k6 D F G I J T,
  .k6 D F G I K M, .k6 D F G I K O, .k6 D F G I L O, .k6 D F G I L R, .k6 D F G I M S, .k6 D F G I O Q, .k6 D F G I R S, .k6 D F G J K M
]
private def sp36 : List (OrigSpec) := [
  .k6 D F G J L M, .k6 D F G J M S, .k6 D F G K M T, .k6 D F G K R S, .k6 D F G L O Q, .k6 D F G L Q R, .k6 D F G M R S, .k6 D F G O R T,
  .k6 D F I J M R, .k6 D F I K M R, .k6 D F I K M S, .k6 D F I K M T, .k6 D F I K O Q, .k6 D F I K Q R, .k6 D F I K Q S, .k6 D F I L M Q,
  .k6 D F I L M S, .k6 D F I M Q R, .k6 D F I M R S, .k6 D F I O Q T, .k6 D F I O R S, .k6 D F I O R T, .k6 D F J K M Q, .k6 D F J K M R,
  .k6 D F J K M S, .k6 D F J K M T, .k6 D F J K O Q, .k6 D F J K Q R, .k6 D F J K Q S, .k6 D F J K R S, .k6 D F J L O Q, .k6 D F J L Q R
]
private def sp37 : List (OrigSpec) := [
  .k6 D F J M O Q, .k6 D F J M Q R, .k6 D F J M S T, .k6 D F J O Q S, .k6 D F J O Q T, .k6 D F J O R S, .k6 D F J O R T, .k6 D F J Q R S,
  .k6 D F J Q R T, .k6 D F J Q S T, .k6 D F K L O Q, .k6 D F K O R S, .k6 D F K Q R S, .k6 D F K Q S T, .k6 D F M O R S, .k6 D F M O R T,
  .k6 D F M R S T, .k6 D F Q R S T, .k6 D G I K M T, .k6 D G I L R S, .k6 D G J K M R, .k6 D G J K M S, .k6 D G J K M T, .k6 D G J K Q S,
  .k6 D G M O R T, .k6 D I L Q R T, .k6 D I O R S T, .k6 D I Q R S T, .k6 D J K M O Q, .k6 D J K M O R, .k6 D J K M Q R, .k6 D J K M Q S
]
private def sp38 : List (OrigSpec) := [
  .k6 D J K M Q T, .k6 D J K M R S, .k6 D J K M R T, .k6 D J K M S T, .k6 D J K O Q S, .k6 D J K O Q T, .k6 D J K O R S, .k6 D J K O R T,
  .k6 D J K O S T, .k6 D J K Q R S, .k6 D J K Q R T, .k6 D J K Q S T, .k6 D J K R S T, .k6 D J M O Q S, .k6 D J M O Q T, .k6 D J M O R S,
  .k6 D J M O R T, .k6 D J M O S T, .k6 D J M Q R S, .k6 D J M Q R T, .k6 D J M Q S T, .k6 D J M R S T, .k6 D J O Q S T, .k6 D J O R S T,
  .k6 D J Q R S T, .k6 D K L O R S, .k6 D K L O S T, .k6 D K L Q S T, .k6 D K L R S T, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G I J M
]
private def sp39 : List (OrigSpec) := [
  .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I K M, .k6 E F G I K O, .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I L Q, .k6 E F G I O Q,
  .k6 E F G J K M, .k6 E F G J L M, .k6 E F G K O T, .k6 E F G O R S, .k6 E F I O R S, .k6 E F J K M R, .k6 E F J K M T, .k6 E F J K Q R,
  .k6 E F J L O Q, .k6 E F J L Q R, .k6 E F J M O Q, .k6 E F J Q R T, .k6 E F K L O Q, .k6 E F K L Q S, .k6 E F K O R S, .k6 E F M O R S,
  .k6 E F M R S T, .k6 E G I J M T, .k6 E G I J R S, .k6 E G J K M T, .k6 E I L O Q T, .k6 E I O R S T, .k6 E J L O Q T, .k6 E J M O R S
]
private def sp40 : List (OrigSpec) := [
  .k6 E J O Q S T, .k6 E K L O R S, .k6 E K L Q R S, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G I J M S, .k6 F G I J M T, .k6 F G I J O Q,
  .k6 F G I J O R, .k6 F G I K M S, .k6 F G I K M T, .k6 F G I L O Q, .k6 F G I L R S, .k6 F G I O Q T, .k6 F G I O R T, .k6 F G J K M R,
  .k6 F G J K M S, .k6 F G J K M T, .k6 F G J L O Q, .k6 F G J L Q R, .k6 F G J M S T, .k6 F G K L O Q, .k6 F G L O R T, .k6 F G M R S T,
  .k6 F G O R S T, .k6 F I L O R S, .k6 F I Q R S T, .k6 F J L Q R S, .k6 F J O R S T, .k6 F K O R S T, .k6 J K O R S T, .k6 J L M Q R T
]
private def sp41 : List (OrigSpec) := [
  .k6 J M O R S T, .k6 J M Q R S T, .k6 K L M R S T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K L Q R S T, .j44 A G D F B E, .j44 A I B D E F,
  .j44 A I D E B F, .j44 A I D F B E, .j44 A I D F E G, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B D E I, .j44 A J B D G I, .j44 A J B E G I,
  .j44 A J B F E G, .j44 A J D E B G, .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F E G, .j44 A J D F G I, .j44 A J E F B G, .j44 A J E F G I,
  .j35 A J B E F I, .j35 A J D B E F, .j35 A J D B E G, .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I, .j35 A J D D E I, .j35 A J D E F I
]
private def sp42 : List (OrigSpec) := [
  .j35 A J D E G I, .j35 A J D F G I, .j35 A J F B E G, .j35 A J F B G I, .j44 A L D F B E, .j44 A L F J B E, .j35 A M B D F K, .j35 A M B D J K,
  .j35 A M B E F J, .j35 A M B G I J, .j35 A M D B D K, .j35 A M D B E F, .j35 A M D B E J, .j35 A M D B F K, .j35 A M D D J K, .j35 A M D E F K,
  .j35 A M D E G J, .j35 A M D F J K, .j35 A M D G I J, .j35 A M D G I K, .j35 A M E B F J, .j35 A M E B J K, .j35 A M E D F K, .j35 A M E D J K,
  .j35 A M F B D G, .j35 A M I D J K, .j44 A O D J G L, .j44 A O F G E F, .j44 A O G I E G, .j35 A O M D J K, .j44 A Q F J G K, .j35 A Q B D J K
]
private def sp43 : List (OrigSpec) := [
  .j35 A Q D B E J, .j35 A Q D D J K, .j35 A Q M B D F, .j35 A Q M B D O, .j35 A Q M B E F, .j35 A Q M B J K, .j35 A Q M D E F, .j35 A Q M D F K,
  .j35 A Q M D F O, .j35 A Q M D J K, .j44 B J D E F I, .j44 B J D E G I, .j44 B J D F E F, .j44 B J D F E G, .j44 B J D F E I, .j44 B J D F G I,
  .j44 B J E F G I, .j35 B J D D F I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B J F E G I, .j44 B K D E E F, .j44 B K D E G I,
  .j44 B L D I E F, .j44 B L D J E G, .j44 B L D J E I, .j44 B L D J G I, .j44 B L D K E F, .j44 B L D K E G, .j44 B L D K E I, .j44 B L D K G I
]
private def sp44 : List (OrigSpec) := [
  .j44 B L F J E G, .j44 B L F J E I, .j44 B L F J G I, .j44 B L F K E G, .j44 B L F K E I, .j44 B M D E G K, .j44 B M D E G L, .j44 B M D J G L,
  .j44 B M E J G K, .j44 B M E J G L, .j35 B M D D J K, .j35 B M D E F J, .j35 B M D E F K, .j35 B M D E I J, .j35 B M D E I K, .j35 B M D E J K,
  .j35 B M D F I K, .j35 B M D F J K, .j35 B M D G I J, .j35 B M D G I K, .j35 B M D G J K, .j35 B M F D J K, .j35 B M J D J K, .j44 B O D J E I,
  .j44 B O D K F I, .j44 B O D M E I, .j44 B O F J G L, .j44 B O F K E I, .j44 B O G J E I, .j44 B O J M G L, .j35 B O D F G L, .j35 B O M D J K
]
private def sp45 : List (OrigSpec) := [
  .j35 B O M E I J, .j44 B Q D J G L, .j35 B Q D D J K, .j35 B Q D E J O, .j35 B Q M D F K, .j35 B Q M D I K, .j35 B Q M D I L, .j35 B Q M D I O,
  .j35 B Q M D J K, .j35 B Q M D J L, .j35 B Q M D J O, .j35 B Q M E F K, .j35 B R D E F M, .j35 B R D F K M, .j35 B R M D I L, .j35 B R M D J K,
  .j35 B R M D J L, .j35 B R Q D J K, .j35 B R Q D J O, .j35 D J E F G I, .j35 D J F E G I, .j35 D J F F G I, .j44 D L F I E F, .j44 D L F J E I,
  .j44 D L F J G I, .j44 D L F K E F, .j44 D L F K E G, .j44 D L F K E I, .j44 D L F K G I, .j35 D L K E G I, .j35 D L K F G I, .j44 D M F G J K
]
private def sp46 : List (OrigSpec) := [
  .j44 D M F J J K, .j35 D M E F J K, .j35 D M F E I J, .j35 D M F G I K, .j35 D M F G I L, .j35 D M J E F J, .j44 D O F G E L, .j44 D O F I E L,
  .j44 D O F J E L, .j44 D O F J G I, .j44 D O F J G L, .j44 D O F J J L, .j44 D O F K E G, .j44 D O F K E I, .j44 D O F K E L, .j44 D O F K G I,
  .j44 D O F K J L, .j44 D O F M E I, .j44 D O F M E L, .j44 D O G J E L, .j44 D O G J J L, .j35 D O F G I K, .j35 D O J E G I, .j35 D O K E G L,
  .j35 D O K F G I, .j35 D O K F I L, .j35 D O M E F J, .j35 D O M E F K, .j35 D O M E F L, .j35 D O M E G I, .j35 D O M E G K, .j35 D O M E G L
]
private def sp47 : List (OrigSpec) := [
  .j35 D O M E I L, .j35 D O M F G I, .j35 D O M F G K, .j35 D O M F G L, .j35 D O M F I K, .j35 D O M F J K, .j35 D O M F J L, .j35 D O M F K L,
  .j35 D O M G I K, .j44 D Q F J J K, .j44 D Q F K G I, .j44 D Q F K I L, .j44 D Q F K J O, .j44 D Q F M E F, .j44 D Q F M E L, .j44 D Q F M E O,
  .j44 D Q F M G I, .j44 D Q F M G L, .j44 D Q F M G O, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q F M J K, .j44 D Q F M J L, .j44 D Q F M J O,
  .j44 D Q F M L O, .j44 D Q I L E O, .j44 D Q J L E O, .j35 D Q E J K O, .j35 D Q F G I K, .j35 D Q F J M O, .j35 D Q J J K M, .j35 D Q K E G O
]
private def sp48 : List (OrigSpec) := [
  .j35 D Q M E F J, .j35 D Q M E F K, .j35 D Q M E G J, .j35 D Q M E I L, .j35 D Q M E I O, .j35 D Q M E J K, .j35 D Q M E J L, .j35 D Q M E J O,
  .j35 D Q M E L O, .j35 D Q M F G I, .j35 D Q M F G L, .j35 D Q M F G O, .j35 D Q M F I K, .j35 D Q M F I L, .j35 D Q M F I O, .j35 D Q M F J K,
  .j35 D Q M F J L, .j35 D Q M F J O, .j35 D Q M F K L, .j35 D Q M F K O, .j35 D Q M F L O, .j35 D Q M G I K, .j35 D Q M G I L, .j35 D Q M G J K,
  .j35 D Q M J K M, .j35 D Q M J K O, .j35 D Q M J L O, .j35 D Q M K L O, .j44 D R F J E L, .j44 D R F O I K, .j44 D R F Q G I, .j44 D R F Q G L
]
private def sp49 : List (OrigSpec) := [
  .j44 D R F Q I L, .j44 D R F Q J K, .j44 D R F Q J O, .j44 D R F Q L O, .j44 D R G M I L, .j44 D R I L E O, .j44 D R I O E L, .j44 D R J L E O,
  .j44 D R J O E L, .j44 D R M O F I, .j44 D R M O I K, .j44 D R M Q J O, .j44 D R M Q L O, .j35 D R M E I J, .j35 D R M E I L, .j35 D R M E J K,
  .j35 D R M E J L, .j35 D R M E J Q, .j35 D R M E K Q, .j35 D R M F G I, .j35 D R M F I L, .j35 D R M F J L, .j35 D R M F J Q, .j35 D R M G J L,
  .j35 D R M J K Q, .j35 D R M J L O, .j35 D R Q E I L, .j35 D R Q E J K, .j35 D R Q E J O, .j35 D R Q F G K, .j35 D R Q F I K, .j35 D R Q J K O
]
private def sp50 : List (OrigSpec) := [
  .j35 D R Q J M O, .j35 D S F J K M, .j35 D S M F J K, .j35 D S M F J R, .j35 D S M J K Q, .j35 D S M J K R, .j35 D S M J O Q, .j35 D S M J O R,
  .j35 D S Q J K M, .j35 D S Q K O R, .j35 D S R J K Q, .j35 D S R J M Q, .j35 E J F F G I, .j35 E K J F G I, .j44 E L F J G I, .j44 E L F K G I,
  .j44 E L J K F G, .j44 E L J K G I, .j35 E L J F G I, .j35 E L K F G I, .j44 E M F J G I, .j44 E M F J J K, .j35 E M F G I K, .j35 E M F G J K,
  .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K G L
]
private def sp51 : List (OrigSpec) := [
  .j44 E O F K J L, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M F G,
  .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G K, .j44 E O J M G L, .j44 E O J M I K, .j44 E O J M I L, .j35 E O F G I K, .j35 E O J F G K,
  .j35 E O M F G I, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F J L, .j44 E Q F J G L, .j44 E Q F J G O, .j44 E Q F J I O, .j44 E Q F K G L,
  .j44 E Q F K G O, .j44 E Q F K I L, .j44 E Q F M G I, .j44 E Q F M G O, .j44 E Q F M I L, .j44 E Q F M I O, .j44 E Q F M L O, .j44 E Q I L F O
]
private def sp52 : List (OrigSpec) := [
  .j44 E Q J K F O, .j44 E Q J K G O, .j44 E Q J M I L, .j35 E Q J F G K, .j35 E Q J F G L, .j35 E Q J F G O, .j35 E Q K F G O, .j35 E Q M F G I,
  .j35 E Q M F G K, .j35 E Q M F G L, .j35 E Q M F G O, .j35 E Q M F I K, .j35 E Q M F I L, .j35 E Q M F I O, .j35 E Q M F J K, .j35 E Q M G L O,
  .j35 E Q M J K O, .j35 E Q M K L O, .j44 E R F I G L, .j44 E R F I I M, .j44 E R F J G L, .j44 E R F J G O, .j44 E R F J I O, .j44 E R F K G L,
  .j44 E R F M I L, .j44 E R F Q G L, .j44 E R F Q J L, .j44 E R I L F O, .j44 E R J K G L, .j44 E R J K G O, .j44 E R J M F K, .j44 E R J M I L
]
private def sp53 : List (OrigSpec) := [
  .j44 E R J O G L, .j44 E R J O I K, .j44 E R J O I L, .j44 E R J Q I K, .j44 E R J Q I L, .j35 E R M F G O, .j35 E R M F I L, .j35 E R M F J K,
  .j35 E R M K L O, .j35 E R Q F J K, .j44 F L J K G I, .j35 F M J G I J, .j35 F M J G I K, .j44 F O J K G I, .j44 F O J K G L, .j44 F O J K I L,
  .j44 F O J K K L, .j44 F O J M G I, .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O K M G I, .j44 F O K M G L,
  .j44 F O L M G I, .j35 F O J G I K, .j35 F O J G I L, .j35 F O K G I J, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L
]
private def sp54 : List (OrigSpec) := [
  .j35 F O M G J L, .j44 F Q I L G O, .j44 F Q J K G L, .j44 F Q J K G O, .j44 F Q J K I L, .j44 F Q J M G I, .j44 F Q J M G L, .j44 F Q J M G O,
  .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q K M G O, .j44 F Q K M J K, .j35 F Q J G K M, .j35 F Q J I K M, .j35 F Q M G I J,
  .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q M G I M, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G J L, .j35 F Q M G J O, .j35 F Q M G L O,
  .j35 F Q M G M O, .j35 F Q M I J M, .j35 F Q M I K M, .j35 F Q M I K O, .j35 F Q M I L O, .j35 F Q M I M O, .j35 F Q M J K M, .j35 F Q M J K O
]
private def sp55 : List (OrigSpec) := [
  .j35 F Q M J L O, .j35 F Q M J M O, .j35 F Q M K L O, .j44 F R J K G I, .j44 F R J K G L, .j44 F R J K G O, .j44 F R J K I L, .j44 F R J K I O,
  .j44 F R J M I L, .j44 F R J M I O, .j44 F R J O G L, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J O K L, .j44 F R J Q I K, .j44 F R J Q I L,
  .j44 F R J Q I O, .j44 F R K Q G O, .j44 F R K Q I O, .j44 F R M O I K, .j44 F R M Q G I, .j44 F R M Q G K, .j44 F R M Q G L, .j44 F R M Q G O,
  .j44 F R M Q I K, .j44 F R M Q I L, .j44 F R M Q I M, .j44 F R M Q I O, .j44 F R M Q J K, .j44 F R M Q J L, .j44 F R M Q J O, .j44 F R M Q K M
]
private def sp56 : List (OrigSpec) := [
  .j44 F R O Q J O, .j35 F R J I L O, .j35 F R K G I O, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I L, .j35 F R M G J L, .j35 F R M G L O,
  .j35 F R M I L Q, .j35 F R M J K Q, .j35 F R M J L Q, .j44 F S K R I O, .j44 F S M Q I R, .j44 F S M Q J K, .j44 F S M Q J R, .j44 F S M R K Q,
  .j35 F S K J K M, .j35 F S M G I K, .j35 F S M G J K, .j35 F S M I O R, .j35 F S M J K M, .j35 F S M J K Q, .j35 F S M J K R, .j35 F S M J L R,
  .j35 F S M J O Q, .j35 F S M J O R, .j35 F S M J Q R, .j35 F S M K O R, .j35 F S M K Q R, .j44 F T M Q J K, .j44 F T M Q K M, .j44 F T M Q O R
]
private def sp57 : List (OrigSpec) := [
  .j44 F T M Q O S, .j35 F T M I O Q, .j35 F T M J K M, .j35 F T M J K Q, .j35 F T M J K S, .j35 F T M J O Q, .j35 F T M J O R, .j35 F T M J Q R,
  .j35 F T M J Q S, .j35 F T M K O S, .j35 F T M K Q S, .j35 F T M K R S, .j35 F T M O R S, .j35 F T M Q R S, .j35 F T S J K M, .j35 F T S K Q R,
  .j44 G Q I M L O, .j44 G Q J M L O, .j44 G Q K M L O, .j44 G R I O I J, .j44 G R I Q L O, .j44 G R J Q L O, .j44 G R K Q L O, .j44 G S I O O R,
  .j44 G S K O O R, .j44 G T O R K M, .j44 I Q J K L O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J M L O
]
private def sp58 : List (OrigSpec) := [
  .j44 I R J M L Q, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O, .j44 I R O Q K M, .j44 I S J K L R, .j44 I S J K O R,
  .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J O O R, .j44 I S J Q L R, .j44 I S J Q O R, .j44 I S K M L R, .j44 I S K M O Q,
  .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S L Q Q R, .j44 I S M Q L R,
  .j44 I S M Q O R, .j44 I S O Q L R, .j35 I S J L O R, .j35 I S J M O R, .j44 I T J K O Q, .j44 I T J K O R, .j44 I T K M O R, .j44 I T K M O S
]
private def sp59 : List (OrigSpec) := [
  .j44 I T K M Q R, .j44 I T K M R S, .j44 I T K Q O R, .j44 I T K Q O S, .j44 I T K Q R S, .j44 I T K S Q R, .j44 I T M Q O S, .j44 I T M Q R S,
  .j44 I T M S Q R, .j35 I T J L O Q, .j35 I T J O Q S, .j35 I T J O R S, .j35 I T J Q R S, .j44 J R M Q K M, .j44 J R M Q K O, .j44 J S M R L O,
  .j35 J S M L O R, .j44 J T M O K M, .j44 J T M S O Q, .j44 J T M S Q R, .j44 J T O Q K M, .j44 J T O R K M, .j44 K R M Q L O, .j44 K S M O L R,
  .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S M R L Q, .j44 K S O Q L R, .j44 K S Q R L O, .j35 K S M L O Q
]
private def sp60 : List (OrigSpec) := [
  .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M Q L O, .j44 K T M Q L R, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S,
  .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S L R, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q R S,
  .j44 K T O R R S, .j44 K T Q R L O, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S O R, .j44 K T R S L O, .j35 K T M L O Q, .j35 K T M L O R,
  .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S, .j44 L S M Q O R
]
private def sp61 : List (OrigSpec) := [
  .j44 L T M Q O R, .j44 L T M Q O S, .j44 L T M Q R S, .j44 L T M S Q R, .j44 L T O Q R S, .j44 M S O Q Q R, .j44 M S O R Q R, .j35 M T Q O R S,
  .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))) (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.leaf sp53)))) (.node (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))) (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.leaf sp61))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E G I,N D J O,N K M S,P O Q S,N E I L,P K M T,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D I D,k D O R,k B G A,k E R A,k F A S,k A S T,k B F T,k G B R,k D O S,k D Q J,k G B I,k G F I,k J G O,k B S A,k D R O,k G M E]), ([P O Q S,N K M S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E A L,k E F I,k A A F,k G D T,k E K D,k E E M,k E I Q,k B D D,k I Q L,k I Q O,k E G Q,k F S D,k G A Q,k A M Q,k A M R,k D E K,k D M E,k J M K,k E R A,k F I E,k A D F,k I J B,k I J D,k B T A,k J O I,k F F T,k G S D,k J J I,k E B R]),
  ([N I O Q,N E I L,P K M T,P E G I,N J M O,N D M O,N E M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D M D,k D R B,k D E F,k D M G,k D R O,k E B R,k B K D,k A J L,k B D D,k G S L,k I J G,k I J Q,k I O R,k B K B,k F I E,k G R R,k B Q O,k D D Q,k B B I,k D I M,k F F I,k B B G,k E O A,k D O D,k E L B,k B S A,k F M G,k G J M]), ([P D J O,P B E I,P K M T,P I L O,P A B D,P I O Q,P O Q T,N E J K,N E J O,P E G L,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F E F,k F S E,k J I K,k D M D,k D R B,k D S K,k E A L,k A A F,k D R T,k A M O,k E L G,k E R A,k I M Q,k B K B,k A M K,k E K D,k I A E,k G K A,k G F J,k F Q I,k F R M,k D J B,k D B D,k I G Q,k B R Q,k G J S,k A E K,k D M T,k F L T,k J D R,k E L B,k D E S,k G J M,k I Q B,k F M G,k E T A,k D O D]),
  ([N D J O,P E G L,N I J M,P Q S T,N K M Q,P O R S,N E J K,P I L O,N B D K],[k A A J,k A A L,k A A M,k A M Q,k A M R,k A M O,k D G F,k I J B,k J K I,k E E M,k F S A,k J F J]), ([N D E G,N E I O,P O R S,P R S T,P K M T,P I L O,P I O Q,P O Q T,N E J K,N E J O,P Q S T,N A D E],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T A,k B T D,k J I K,k D M D,k D R B,k A A F,k B Q O,k A M O,k B K B,k E K D,k A M M,k F G G,k B O B,k E L O,k B O A,k F Q Q,k J O M,k A M K,k J O L,k F Q I,k D I L]),
  ([N E I L,P K M T,P R S T,P O Q T,P E G I,P O R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D M D,k D R B,k E A L,k E F I,k A A F,k D E F,k A M O,k B K D,k E R A,k F A S,k G E A,k E K D,k A J L,k B K B,k G F M,k G J T,k D R J,k B D D,k F R M,k A J Q,k F I E,k F G G,k I Q L,k F J I,k D B E,k E G I,k E G Q,k F S L,k E T D,k J O K,k F G T,k J O O,k F F T,k J J G,k J J J,k E E M,k D I L,k G S O,k G F J,k B R S]), ([N I L O,P K M T,P O Q T,P E G I,N L O R],[k A A A,k A A B,k A A I,k A A J,k A A M,k E B G,k B G A,k E I Q,k I G R,k E G B,k F I E,k G A M,k D E I]),
  ([N D E J,P E F M,P J M T,N E M O,N J M O,P B G J,N I O R,N G I L],[k A A A,k A A B,k A A G,k A A I,k E A L,k G J J,k B S K,k D K E,k G E R,k I J Q,k I O R,k D D Q,k B B I,k E Q B,k B B G]), ([P K M T,P E G I,P O R S,P R S T,P O Q T,P Q S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J O Q,k D R B,k E A L,k E F I,k E F K,k A A F,k A M O,k B K D,k A R L,k A R J,k G E A,k E K D,k A M M,k B K B,k G A J,k J O R,k B D D,k B O B,k F R M,k G A G,k D K I,k A S E,k G A K,k I I T,k I Q L,k I Q O,k B O A,k E G I,k G A L,k E E M,k E G Q,k F Q Q,k F S L,k G A T,k G S O,k J O S,k B Q O,k F I E,k F I T,k E L O,k I J B,k J O M,k F R B,k F S E,k J K L,k I M S,k E B M]),
  ([P B D F,N J O R,P O Q T,P A B D,P D F M,N B D J],[k A A A,k A A B,k A A G,k A A J,k E K S,k E L B,k A F O,k E A L,k D J L,k I Q L,k J E B,k E G Q]), ([P B E F,P D F I,P I K O,N B D O,P E F J,P F J M,N B D J],[k A A A,k A A B,k G L J,k B G A,k D S K,k A G K,k B F T,k G J S,k G T A,k D M M]),
  ([P E G I,P O Q T,P O R S,P R S T,P Q R S,P Q S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J O T,k B G A,k D S K,k E A L,k E F I,k E F J,k E F K,k A A F,k A M O,k J M L,k J M M,k B F T,k A S S,k J M D,k G E B,k J M J,k E K D,k E F O,k E F R,k E I Q,k E G E,k B D D,k F R M,k A M R,k F R B,k A M T,k I A B,k I S B,k I Q L,k I Q O,k F S E,k D T S,k E E G,k E I I,k B E S,k E G Q,k E B M,k I Q M,k A O F,k E S A,k F B S,k D B Q,k D J T,k G F Q,k G F R,k G E M,k G J J,k D A S,k D B F,k E M F,k J Q A,k A D F,k F I T,k I J I,k I O S,k G J O,k D I Q,k I J O,k A D M,k F O A,k B S R,k D O I,k I T K,k I T L,k B T G,k J Q B,k B R Q,k D G T,k G G K,k G S J,k E S I]), ([N B D F,N D F J,P F K M,P K M T,N E G I,N F K O],[k A A A,k A A B,k A A G,k A A I,k A A M,k D F G,k D O R,k D E B,k E Q O,k A S T,k G B R,k D L T,k D Q J,k A J J,k G J L,k F I E,k B R R,k D I M,k G E S]),
  ([P O Q T,P O R S,P R S T,P Q R S,P Q S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k A A F,k B F T,k A S S,k E K D,k B D D,k B O B,k F Q K,k B O G,k F Q T,k J O J,k J Q D,k A Q A,k D E B,k D O S,k I Q M,k E I I,k F R B,k E F O,k G D L,k J M L,k E R A,k G B I,k G B R,k J G Q,k D D E,k D M T,k D Q E,k A D T,k A T G,k G B L,k I O L,k I Q D,k G D F,k D R O,k F M G,k J D S,k B T T,k J Q E,k F A G,k G R K,k G R L,k D Q T,k B Q Q,k G T S,k E L B]), ([P K M T,N D F J,P O R S,P B D F,P R S T,P O S T,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B O T,k B G A,k D L M,k D S K,k E A L,k E F I,k A F F,k B K D,k E R A,k F A S,k G Q Q,k J K A,k B F T,k I S M,k J D S,k A S S,k G E A,k J D L,k B A M,k B L L,k G B R,k E G B,k B O L,k F A G,k F E B,k B L R,k D D E,k F Q T,k B L S,k A D T,k I S O,k E D G,k G D L,k G R Q,k I I Q,k A E F,k B R J,k D E I,k D A G,k E L B,k A D F,k I A E,k I A F,k D A F,k E E M,k E I Q,k G D K,k I I O,k I Q K,k B T A,k B T O,k G Q A,k G R G,k D O S,k D Q E,k F O S,k J G Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N D F J,P B D F,P R S T,P O R S,P Q R S,N O Q T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k J Q G,k B G A,k D L M,k D S K,k E A L,k A A F,k A M I,k J M L,k J M M,k B F T,k A S S,k E K D,k E F O,k E F R,k B D D,k I S O,k B A T,k I A B,k I S A,k I Q L,k E I I,k J L O,k E G Q,k I Q M,k E D L,k B B K,k D B Q,k D O S,k E B D,k J A K,k G F B,k G Q A,k E T R,k B Q O,k G J F,k E L B,k I D L,k J E K]), ([P B D J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k E A L,k A A F,k A M O,k E L G,k F A S,k B F T,k E K D,k B Q O,k J M L,k B D D,k F B I,k E F O,k F A T,k G M O,k E I I,k F E K,k I Q M,k E G I,k D O S,k F F R]),
  ([P B D F,P O R S,P R S T,P Q R S,N O Q T,P O S T],[k J Q J,k J Q I,k A F Q]), ([N A B D,P E G I,P R S T,P O R S,N I O R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J Q J,k B G A,k E A L,k A A F,k B Q O,k B F T,k G E M,k E K D,k D B Q,k D D A,k F Q K,k F G A,k G S L,k E I B,k F S L]),
  ([N I K M,N M Q R,P O R S,P R S T,N K M T],[k A A G,k A A J,k A A L,k A A M,k A A O,k E I D,k A A F,k B B M,k B L M,k E K D,k B B O,k J O E,k F Q K,k D T Q]), ([P G I K,P A B D,P O R S,P R S T,N B D F,N K M T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k J M L,k E F K,k A T D,k A A F,k I R Q,k E F O,k J M J,k A T B,k E K D,k B D D,k I Q M,k E I I,k E R B,k I D G,k I S O,k F S M,k D B L,k D O D,k I O I,k J Q M,k A D L,k E B M,k B I A,k F S S,k I O K,k J A G,k D D Q,k B T G,k F E Q,k D G L,k G L J,k E L Q,k E L T,k J J E,k J O E,k D O B,k I E G]),
  ([P K O Q,P D F I,P I K O,N B D J,P J K O,P D E J],[k A A A,k A A B,k A A G,k A A L,k F L K,k F I F,k B G A,k D R B,k D S K,k E A L,k E R B,k B F T,k G K A,k A D F,k D J D,k D M M,k G F K,k G J S,k B S E,k I G Q,k B R Q,k B S R,k G F J,k A I S,k D I I,k F G K]), ([N M O R,P A B D,P F G K,N B D J,N J O R,N G I K,N O Q T,P R S T,P I K O,P J K O,N B D F,P I L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D R B,k D S K,k E A L,k A A F,k B M S,k A M I,k A M O,k B F T,k E K D,k J A B,k J A G,k D J T,k B D D,k F Q K,k D E S,k G J J,k I Q L,k E E B,k J Q Q,k E G Q,k J L O,k D K L,k E B D,k I E I,k I T T,k E L Q,k D M M,k G L S,k G J S,k E G I,k E R K,k F I L,k G L F,k I I G,k B R Q,k E O B,k G F J,k I M R,k D I I]),
  ([N K O Q,N D M O,N J O R,N B D J,P D F J,P A B D,P M Q T,N G I K,N E M O,P F G K,P B G K,N O Q T,P R S T],[k A A A,k A A B,k A A I,k A A L,k D T T,k E E I,k E J K,k J L O,k B G A,k D S K,k E F I,k A L A,k I J R,k G T B,k E B D,k B F T,k G T E,k D D Q,k D O D,k G S J,k G S I,k D G T,k I T J,k G J S,k D M M]), ([P A B D,N K M T,N O Q T,P R S T,P O R S,N B D F,P D F J,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J M L,k J Q J,k J Q O,k B G A,k E A L,k E F K,k A L A,k A M O,k E F O,k B D J,k E A S,k B F T,k G K A,k J M J,k A M R,k B E T,k B D T,k D J T,k F S E,k B E S,k E B M,k G J J,k D I S,k A J Q,k J Q R,k E T Q,k F J J,k F S L,k J O E,k G I L,k G F L,k B S M,k J Q S,k I S J,k J Q Q,k A K O]),
  ([N K M T,P D F J,P R S T,N B D F,N O Q T,P O R S,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q J,k J Q T,k B G A,k E A L,k A A F,k B R A,k B F T,k G E M,k E K D,k F K E,k D B Q,k F Q K,k J J J,k F K F,k D D A,k E I B,k G S R,k F S L]), ([N A B D,N G I L,P R S T,P O R S,P E F J,N B D F],[k A A A,k A A B,k A A G,k A A I,k J Q J,k B R A,k E A L,k B Q M,k G E J,k F K E,k F E M,k J J J,k A E J,k J Q L,k D A O]),
  ([P J K O,N J M O,N B D F,P K O Q,P K M T,P D F J,P M Q T,N E M O,P O R S,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k F M I,k G D M,k J Q J,k D M D,k D S K,k A L A,k A M R,k I D G,k B K D,k F Q Q,k D J K,k I O I,k A S S,k A M K,k F S M,k B K B,k A I B,k F Q I,k D O O,k E I D,k J O S,k G B I,k E A S,k I S J,k J Q Q,k A K O]), ([P M O R,P K O Q,P R S T,P Q R S,P Q S T,N B D F,P O R S,P K M T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G A T,k G D Q,k J O E,k J Q J,k D S K,k E A L,k E F I,k A M O,k B K D,k E R A,k F M G,k F Q Q,k J R D,k G K A,k G E A,k B K B,k A D M,k I O I,k D T I,k I O L,k G B D,k E B G,k J K I,k E B R,k I O O,k F S A,k B T G,k E G K,k J F J,k F S M,k E E M,k I B M,k I O M,k B S E,k B T E,k G F K,k F K E,k D J G,k J J J]),
  ([P D F J,P O R S,P R S T,P O S T,P Q R S,P Q S T,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q J,k J Q F,k B G A,k D S K,k E A L,k E F J,k E F K,k A A F,k A M O,k A F Q,k A S S,k G E B,k E K D,k J R A,k A K E,k E G E,k F Q K,k B K D,k E R A,k F M G,k I S B,k B L F,k B L I,k B K B,k A E A,k G F R,k D O D,k I O I,k B E S,k B L S,k B O E,k G B D,k B T O,k J R B,k D B F,k J R E,k F Q S,k E G I,k E I B,k B L E,k A O B,k B J M,k F R R,k F O S,k F S E,k J K E,k E A S,k E B M,k J Q R]), ([P O R S,P O R T,P Q R S,P O S T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q F,k J R F,k B G A,k D S K,k E A L,k E F I,k A A F,k J Q K,k D L M,k G Q Q,k B F T,k A S S,k G E A,k E K D,k B R D,k D F A,k G J O,k B A M,k E G B,k B D D,k D J T,k I S Q,k I Q M,k J Q O,k E I Q,k E I I,k G B R,k I Q O,k I S O,k D K I,k B S K,k E D G,k G E T,k G D L,k E Q O,k D F G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N G I L,P G I Q,N J K O,P K M T,N D F J,P F I L,N B E G,N B G I],[k A A A,k A A B,k A A I,k A A M,k A A O,k B E K,k D L O,k D I D,k B S K,k D K A,k D J S,k F T M,k J D S,k I K I,k I S K,k A R K,k G Q A,k D D S,k B F L,k G A J,k D E D,k E Q B,k D K I,k I J B,k G E R,k F I E]), ([N D F J,N J K O,P K M T,N B D F,P Q R S,P R S T,P J O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D L O,k D F A,k D F B,k D F D,k D F E,k D S L,k E A M,k E F M,k E F I,k F T M,k B A M,k J A M,k J A Q,k A S S,k A T R,k B A B,k G J O,k D D S,k F S M,k B D B,k G B R,k G D I,k F F M,k D Q J,k D K G,k G J L,k J R I,k I Q O,k E I Q,k I S S,k D F F,k I G O,k I B T,k J Q E]),
  ([P F I L,N J M R,P L O R,P O R T,P K M T,P D F I,N F J M,P I L Q,P I L M],[k A A A,k A A B,k A A L,k A A M,k I R G,k F L O,k E F I,k B K M,k J M Q,k J K D,k F Q Q]), ([N I L O,P I L Q,P O R T,P K M T,N F K L,N B D F,P I O R,P E F J,P R S T,N K M R,N G I O,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B E G,k D K A,k E B G,k E B I,k J I L,k D R B,k D S K,k E A L,k E F I,k A A F,k A M O,k E R A,k F A S,k B K B,k G J J,k G J O,k J K J,k E B E,k G F R,k A D F,k F I E,k A D M,k F S B,k D B G,k D I M,k I G Q,k B S R,k F F I,k I T G,k B T I,k A I S,k J R K,k D M O,k G F O,k G J S,k D A M,k B R Q,k F F M,k E O A,k G F J,k D I J,k F G O,k I K S,k J M Q,k B K M,k F Q Q,k D T R]),
  ([N M Q R,N F J M,P O R T,P K M T,N A D F,P I O R,N O R S,P I L O,P Q R S,P R S T,N B D K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D T M,k B G A,k D S K,k E A L,k G B M,k A A F,k A G E,k A M O,k E R A,k J A J,k B F T,k I R O,k B E I,k E K E,k G K A,k A O E,k G F R,k B D S,k F R Q,k F S F,k D B F,k J F S,k E E O,k I O T,k B S E,k B T E,k G F K,k F K S,k A I J,k E E E,k D J R,k F Q Q,k J D O]), ([N F J M,P E F J,N J K O,P K M T,P D F I,P Q R S,P R S T,N A D F,P I L O,P O R T,P I O R,N O R S,N B D K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J R M,k D S L,k E A M,k B G A,k A G E,k B A O,k B J O,k E R A,k G D R,k I O J,k B F T,k G K A,k I R B,k J F J,k E E M,k I O M,k B S E,k B T E,k G F K,k F K E,k G O T,k D J D,k J J K,k F I E,k F L J,k D Q G,k I J B,k E A R,k G J T,k I G L,k B R S,k D G J,k G F G]),
  ([N J K O,N B D K,P Q R S,P R S T,P O R T,N O R S,P K M T,N B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G E,k E A M,k E F I,k E F J,k A G E,k B J M,k B K D,k E R A,k E G R,k G E B,k G K A,k J J R,k B K B,k J R J,k B O E,k G B D,k A D M,k F M G,k F Q S,k D B L,k D J K,k D O D,k I O I,k I O L,k I O Q,k E B K,k E B S,k J R L,k I O O,k B T G,k J R O,k E O G,k E T I,k B S E,k J F O,k I O M,k E E O]), ([N K O R,N B D F,P K M T,P F G K,N J M O,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k E E J,k E I J,k B G A,k E A L,k E J O,k B K D,k J J R,k I O S,k B F T,k B D D,k B K B,k B L G,k I Q M,k F T I,k D J T,k D D Q,k G J O,k F F I,k F M G,k D O D]),
  ([N B D F,P K M T,P O R T,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D S K,k E A L,k A A F,k A M O,k E R A,k F A S,k A S S,k E K D,k E K E,k A M M,k G F R,k G K A,k G B R,k B D D,k F R Q,k B E T,k I Q L,k B E S,k E G R,k D B F,k J R R,k F R E,k J R J,k J R Q,k A D M,k F M G,k E L O,k I O L,k A A R,k B R A,k G E M,k B S F,k A F A,k F L E,k D D L]), ([N A B D,N G I L,N D F J,N B D J,P E G J],[k A A A,k A A B,k A A I,k G E K,k E A L,k B Q O,k D A O,k G Q A]),
  ([P I L O,P K M T,P Q R S,N K M S,P R S T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k E A L,k A A F,k E R A,k F A S,k B F T,k A S S,k E K D,k A F O,k A F Q,k G B R,k B D D,k D J K,k D D E,k D Q J,k I Q O,k J D S,k A D T,k J R T,k B T O,k E L B,k D L S,k G T Q,k I A B,k G B A,k J F I,k D E M,k E E M,k A J G,k I I S,k D E D,k G Q A,k D O S,k D Q G,k F O S,k J G R]), ([N D F M,N D F K,N F K L,N E F K,N L Q R,P D G L,P D I L],[k A A I,k A A O,k G T R,k G T T,k D Q Q,k E B K,k G Q I,k I G O,k D E B]),
  ([P K M T,N K M S,P Q R S,P R S T,P O R T,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R S,k D D M,k D S K,k E F I,k E F J,k E R A,k F A S,k A F F,k J S A,k A S S,k G E B,k A E B,k A F O,k A F Q,k G J R,k E I Q,k E I R,k G B R,k D A B,k D J K,k G Q Q,k D L L,k I S S,k D D E,k D K I,k D Q J,k J D S,k B A M,k A T E,k A D T,k A F T,k F A G,k F E B,k G D D,k B T S,k J S B,k E L B,k B R E,k J R T,k G Q K]), ([N B D J,P B D F,N G I L,N A B D,P E G J],[k A F Q,k J R T]),
  ([P B D F,N A B D,N O R S,P E L O,P Q R S,P R S T,P J K Q,N G I L,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B Q B,k D S K,k E A L,k A A F,k B Q O,k B Q S,k A M O,k I A B,k A S S,k E T S,k E K D,k E K E,k F J F,k F J G,k A F R,k I S A,k G R D,k B D D,k E E O,k B M L,k F D I,k D Q J,k I Q L,k G S O,k J S E,k E G R,k D Q S,k F A O,k G O F,k F B T,k F E L,k A M Q,k A M R,k J A D,k J A E,k J A M,k D M F,k A K J,k B T E,k D M B,k G R F,k J L B,k A K I,k E Q K,k F B L,k B R F,k I O L,k E G K,k A M A,k F A M]), ([P B D J,N I J M,N O R S,P O R T,P Q R S,P R S T,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B J L,k D S K,k E A L,k A A F,k E L J,k G O F,k A M O,k F A O,k A S S,k E K D,k B Q M,k F E L,k I S B,k F B I,k F E M,k E G K,k B E S,k B B E,k F B L,k D M J,k B B F,k J L B,k I O S,k E E J])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B D,N L R S,P R S T,P Q R S,N G I L,N O R S,P O R T,P J K Q,P E L O],[k A A A,k A A B,k A A G,k A A L,k A A O,k J S F,k D M D,k E A L,k A M T,k A A T,k B R A,k A M L,k F J T,k F Q J,k J S G,k G E M,k G K A,k A E T,k D D B,k B S E,k D D K,k I B G,k J A D,k F S M]), ([N J K O,N A D F,N D M Q,N K M T,P O R T,N A D J,N B D F,N O R S,N B F G,N K Q R,N F J K],[k A A A,k A A B,k A A G,k D S L,k B G A,k D T D,k I O I,k I O L,k B F T,k J M E,k E B S,k E B G,k E E O,k J I M,k I O O,k I O M,k B T G,k B S E,k B T E,k G F K,k F K F,k D J D,k E B A,k I B K]),
  ([P D F J,N D M Q,N J Q R,N B D J,N E M O,P F G K,N O R S,P O S T,P O R T,N K M T,N A D J,N B D F,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D S G,k B Q G,k A D M,k E F R,k E A L,k E F I,k E F J,k E F K,k D S F,k A L A,k A M O,k I B O,k G F R,k G K A,k I R O,k J M E,k J M J,k A O M,k B D D,k I B S,k F R Q,k D O D,k I O I,k A D J,k J S J,k E G S,k D S D,k I Q L,k B T O,k A M R,k F R E,k F R F,k J S I,k E G R,k E A A,k E E J,k E I J,k B M A,k A O I,k I J R,k I O S,k G T F,k A O G,k D D Q,k E B D,k E M G,k G S J,k I A Q,k D G T,k I T M,k J Q B,k A K O]), ([P M Q R,N B D F,P O R T,N O R S,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B O O,k J O D,k E T R,k F E L,k F S M,k G B A,k J R S,k B G A,k D M D,k D S K,k E A L,k E F I,k D F J,k J O B,k J M M,k B F T,k A S S,k J M E,k F O O,k A O M,k A S M,k E F R,k E E O,k E G B,k E I R,k I Q L,k A M T,k G J G,k G O F,k I S A,k I Q Q,k I Q O,k E G R,k A M L,k F S F,k G F R,k G K A,k D K I,k D Q J,k B E S,k F Q J,k A F L,k D B F,k D F L,k J S K,k D E T,k D F D,k G J L,k G J O,k I L M,k J E D,k D I D,k B S K,k D J T,k D K G,k D D S,k G Q A,k G T F,k I K I,k D E D,k E I I,k E Q B,k I D G,k G E R,k I J B,k I B B]),
  ([N D M Q,N B D F,P G L O,P J O R,N M Q R,P D F J,P J K Q],[k A A A,k A A B,k A A G,k A A L,k I E J,k I B O,k E A L,k A M T,k A M R,k A O D,k I O M,k E G K,k D E Q,k F J T]), ([P A D J,P J M Q,P O R T,P K O R],[k A A L,k A A M,k A M O,k E Q R,k E R Q,k J L B]),
  ([N F J K,N J K O,N M Q R,P O S T,P D F I,N I Q R,P O R T,N B D J,N K M T,N B D F,N O R S,P F G K],[k A A A,k A A B,k A A G,k A A M,k A A O,k D O E,k D T I,k D S L,k E A M,k B G A,k D T D,k I O L,k B J M,k G K A,k B F T,k J M E,k E B S,k E E O,k F M B,k J I M,k I O M,k B S E,k D E Q,k F J T,k F K F,k G O T,k E G K,k D O S,k J S O,k G J T,k G F K,k A I J,k D J J,k D J R,k B A G,k J D O,k E B Q,k F I Q,k I I F,k I J J,k D G J,k B R S,k G F G]), ([N J K O,N M Q R,N L R S,N B D F,P A B D,P O R T,P J K Q,P O S T,N I Q R,N K M T,N O R S,P F G K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E J L,k B G E,k E A M,k E F I,k E L J,k E G R,k J M E,k J A M,k E E O,k E I R,k D F D,k I Q I,k J S M,k E B M,k J A G,k D E S,k J S Q,k B A T,k E Q K,k F M D,k B B E,k J L B,k E G K,k E L T,k F J T,k G L R,k B T E,k G M I,k J A D,k D K Q]),
  ([N B D F,P O R T,N O R S,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R S,k J S L,k B G A,k D M D,k D S K,k E A L,k E F I,k E F J,k E F K,k A A F,k A M O,k J M M,k A S S,k J M E,k G E B,k J M J,k E K D,k E K E,k A M M,k E F R,k D S D,k E I R,k E G E,k E G G,k B D D,k F R Q,k A M T,k I S A,k I S B,k J A L,k I Q L,k I Q O,k A M L,k A M B,k B E S,k D F A,k E G R,k E B M,k J S I,k F Q J,k A M G,k F O D,k J A G,k E L G,k F Q F,k D E S,k G K A,k D I S,k J A B,k J S R,k A M R,k B A R,k B K E,k F R E,k A O I,k D O D,k F R K,k E E J,k E I J,k A O G,k D K L,k B F E,k I O S,k E M G,k G L B,k J Q B,k F J K,k D G L,k I J R,k D D Q,k F E O,k F F E,k E G K]), ([P O R T,P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R G,k B G A,k D S K,k E A L,k E F I,k A A F,k J S S,k B F T,k A S S,k E K D,k E K E,k A F F,k B D D,k B O F,k I Q L,k B O G,k E G R,k F Q T,k J S D,k J M E,k J M M,k D S D,k E E O,k E I R,k E F R,k I Q O,k I A B,k I S A,k J S F,k A F R,k D K I,k A A S,k E L B,k E L G,k A B J,k J E D,k A F O,k A F Q,k A F T,k A I K,k D J K,k D F L,k D J R,k E S T,k J D T,k G R G,k J D O,k I I K,k E B S,k E L T,k D E D,k J I S,k G Q A,k I D B,k D O S]),
  ([P G L O,N F K O,N D F K,N B D G,N K Q T,P O S T,N O R S,N J Q R,N D F J,N D M Q,P E G J,N E F K],[k A A A,k A A B,k A A G,k A A I,k A A O,k I I O,k B G A,k E A L,k D E D,k B F T,k G Q A,k I A S,k D O S,k J F B,k I R Q,k E I R,k J I T,k I Q K,k D Q F,k D F L,k G R O]), ([P K O S,P A B D,P B D F,P Q R S,P R S T,N O R S,N D F K,N B D G,N K Q T,P O S T,N J Q R,P E G J,N L O S,P F K Q,N B D J,P B D M,N F M T],[k A A A,k A A B,k A A I,k A A O,k A F Q,k J E G,k J E L,k B G A,k A F G,k B B M,k E G D,k J L D,k G R Q,k E L T,k A G F,k I A R,k D G G,k J T A,k E E O,k I D T,k I E K,k G I S,k E T R]),
  ([P A B D,N B D J,P R S T,P B D F,P J O R,N O R S,P O S T,N L O S,P Q R S,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A F O,k A F Q,k D S K,k A M T,k I A B,k D J K,k G Q Q,k G T G,k A S S,k F S F,k A F R,k E L B,k B A M,k B A S,k I S A,k J D T,k J E L,k E K Q,k D K I,k D Q J,k A F T,k J T B,k B M A,k E D L,k I D R,k J A K,k G I S,k E T R]), ([N B D J,P B D F,P R S T,P J O R,N O R S,P O S T,N L O S,P Q R S,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A F Q,k J T D,k B G A,k D S K,k A A F,k I A B,k B R J,k E G D,k A S S,k E K D,k A F R,k G R J,k I S A,k B D D,k J A M,k D Q J,k F D K,k J R T,k I D I,k I Q O,k E I Q]),
  ([P J K O,P B M Q,P B D M,P Q S T,P Q R S,P R S T,N G K R,P B D J,N E J O,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F E L,k J Q J,k J S T,k E A L,k A A F,k A M R,k E L I,k F A T,k F B A,k A M O,k D S A,k E K D,k B Q O,k E E G,k E I I,k J L Q,k G O S,k J A M,k F B I,k D D I,k D Q M,k E O R,k I Q G,k G S M,k A D D,k A E S,k F D J,k G G G,k E G J]), ([P B D F,P J K Q,P Q S T,P Q R S,P R S T,P O S T,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J S T,k B J L,k D S K,k E A L,k E F I,k A A F,k A M T,k A M O,k I A B,k B Q A,k A S S,k E T S,k E K D,k A F R,k I S A,k I S B,k B D D,k B E S,k I Q L,k D L G,k E G R,k J T E,k A F K,k A G E,k A G J,k E L G,k F A O,k G O F,k F D Q,k A A Q,k B Q O,k B Q S,k F E L,k I F K,k J A B,k J A M,k J K D,k J T F,k D S D,k E E O,k E D I,k G R D,k G R F,k F D E,k J L D,k J A E,k F A A,k G S E,k F B L,k D R A,k I O L,k B R S,k E G K,k A R S,k F E D])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P B D J,N B D F,P Q S T,P Q R S,P R S T,P O S T,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J Q J,k B J L,k D S K,k E A L,k A F K,k E L J,k G M S,k G O F,k A M O,k F A O,k G L I,k A S S,k B Q M,k B R A,k F D Q,k F E L,k I S B,k F E M,k F J T,k F K A,k B E S,k E G K,k E G R,k D M J,k B B E,k F B L,k I F K,k I F L,k B A T,k J L D,k J T F,k D T J]), ([N A B D,N K M T,P R S T,P Q R S,N B D J,N B D F],[k A A A,k A A B,k A A G,k A A O,k B R L,k B R A,k B G A,k D M D,k E A L,k B F T,k A M L,k G E M,k F Q J,k D B Q,k D D B,k F K F,k I B G,k J I R,k F S M,k D D D,k J A A]),
  ([P K M Q,N F I O,P O S T,N K M T,N I M O,P A B F],[k A A A,k A A B,k A A L,k A A M,k A A O,k B L M,k D S K,k E Q R,k B B M,k D J Q,k G F K,k B B O,k A I I,k D J I,k B A D,k J I O]), ([P D F G,N J K O,P F G K,P O S T,N M Q R,N K M T,N I M O,N O R S,N J Q R,N B D J,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E A M,k E F Q,k B G A,k E F I,k A M O,k B J M,k F J T,k F K B,k G K A,k G O T,k B F T,k J M F,k E G K,k B B E,k B A T,k D O J,k I O I,k I O L,k E B I,k E B S,k J F S,k I T Q,k E E O,k I O M,k B S E,k J T K,k E E E,k E I D,k J L D,k F K F,k E R Q,k F I Q,k D O S,k I I G,k I J J,k G J T,k D G J,k B R S,k G F G]),
  ([N K M Q,P B G L,P A B D,N J K O,P F G L,N B D F,P J O R,N M Q R,P D F J,P J K Q,N O R S,P O S T],[k A A A,k A A B,k A A M,k A A O,k E F Q,k E F I,k J A M,k J L D,k J K D,k E E O,k G M I,k I O M,k J S M,k G L R,k E L T]), ([N J K O,N M Q R,N O R S,P A B D,N B D F,P J O R,N J Q R,P J K Q,P O S T,N L R S,P F G K,N K M T,N I M O,N B D J],[k A A A,k A A B,k A A G,k A A M,k A A O,k J T L,k E A M,k E F I,k J A M,k D E Q,k I R O,k J M F,k D F D,k J A D,k D K Q,k J T M,k F M D,k I O I,k I O M,k E B I,k E E O,k J F S]),
  ([P K M Q,N M Q R,N K M T,N I M O,P O S T,N B F G,N O R S,P G L O],[k A A G,k A A L,k A A M,k A A O,k E J E,k B J R,k B B M,k E A E,k F Q L,k B B O,k F R G,k I Q D,k I Q E,k E B S,k B S E,k I T S,k J T K]), ([N F G L,N M Q R,N O R S,P F G K,N J Q R,P B F J,N K O S,P I K M,N B F G,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B M A,k B S E,k D E Q,k B G A,k D S K,k E A L,k A A F,k A M O,k F K F,k B F T,k F J T,k F K B,k E K D,k E A T,k E B D,k E G K,k J F R,k J A F,k E O E,k E E J,k D J D,k I O S,k G F K,k E R K]),
  ([N F J M,N M Q R,N B D J,N J Q R,P B G L,P G L M,P G K M,P Q R S,P R S T,N K R S,P D E J,P M O R,P I K M,P G L O,P F G L],[k A A A,k A A B,k A A G,k A A O,k G L E,k B M R,k I O T,k B G A,k D R B,k D S K,k I O K,k B B D,k E R K,k F I L,k I F Q,k B F T,k E B D,k G L G,k I I I,k E S Q,k I T M,k D M M,k G J S,k B R Q,k G F J,k G I Q,k D I I,k I M T]), ([P D E F,P E F I,N M Q R,P E F J,P F J M],[k A A A,k A A B,k F F E,k D S K,k E G K,k F E O]),
  ([N G I K,P D E M,P O S T,P F G K,N M Q R,P E F J,P F J M,N O R S,N J Q R,N K O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k B M A,k E A T,k B G A,k E A L,k A A F,k E B D,k B F T,k I R O,k E K D,k J A F,k J F R,k F T S,k D M M,k E E J,k J T T,k D D Q,k F S O,k I J R,k E G J,k F J L]), ([N M Q R,N B D J,P O S T,N O R S,P Q R S,P R S T,P M O R,N B D F,N K M T,P J O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k B M R,k J M M,k J T J,k D S K,k E A L,k E F I,k E F K,k D J O,k J A M,k E F R,k A S S,k G K A,k I R O,k J M F,k J M J,k A M T,k B J L,k A I E,k F S F,k I S B,k I S F,k J F T,k B E S,k D I S,k J A B,k J T O,k A M R,k B A R,k B K E,k F R F,k I E J,k D J K,k D O D,k I O I,k F R K,k E B I,k D K L,k J F S,k E E O,k B F I,k J T Q,k E E E,k E I D,k G L B,k J T R,k J A D,k D D K,k D K Q,k A E T,k A I L,k G J J,k J T S,k K A A,k G G T,k I Q G,k A E I,k E I J,k E S Q,k I F O]),
  ([N G L O,N D M Q,P J K Q,N L O S,N B D F,N J Q R,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A O,k E E O,k B G A,k E A L,k E E M,k E G D,k I R O,k I S Q,k J F S,k D F A,k E B I,k I B O,k I O I]), ([N F J K,P D E F,N B D J,N B D O,N B D F,P I L R,N J Q R,N D M Q,P G L O,P F G L],[k A A B,k A A G,k A A J,k A A L,k D G E,k I O M,k B A K,k D O D,k A A F,k D G I,k A O D,k I D G,k B A J,k I A Q,k E K D,k A O L,k D T S,k E E G,k E I I,k A T J,k I T O,k B K J,k G S J,k D E S,k I O S,k D G T,k J Q B]),
  ([P F G L,N D M Q,P J K Q,P O S T,P G L O,N B D F,N A M Q,N I Q R,N B D J,N B D O,N J Q R,N L R S,N O R S,N E M O,N F M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k G M M,k D S G,k I J S,k J B E,k B G A,k D S K,k E A L,k D G I,k A F L,k B D E,k D D Q,k E I R,k B F T,k A S S,k A O L,k I Q O,k I S A,k D F L,k E B M,k D D E,k D K I,k D Q J,k K A E,k B A T,k I B O,k B A S,k G J L,k G J O,k I A R,k D I D,k B S K,k D J T,k D K G,k G Q A,k A D A,k G T F,k I K I,k D E D,k G J B,k E I I,k I I O,k I D G,k D L E,k I J B,k J E G,k I B B,k E Q B,k G E R]), ([N K M T,P O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M M,k J S T,k B G A,k D M D,k D S K,k E A L,k E F I,k E F K,k A A F,k E F R,k B Q A,k B F T,k J M F,k J M J,k E K D,k E K F,k A M T,k I A B,k J T G,k B D D,k A M L,k F S F,k J T I,k I Q L,k F Q J,k G K A,k J T J,k E G Q,k E G R,k A O F,k K A B,k B O J,k E T R,k F S M,k G B A,k B O I,k G I T,k G J G,k A O L,k K A D,k A S M,k F O Q,k K A F,k A T E,k B S E,k D E Q,k D E S,k G F K,k G S R,k D J D,k E B R,k I B K,k I B M,k E B A,k D J I,k F K F,k J I O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N F G L,P O S T,P R S T,P Q R S,P K M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k E A L,k A T E,k A T F,k A A F,k A M O,k B K D,k E R A,k F A S,k B F T,k A T R,k E K D,k B K B,k G F R,k G K A,k B D S,k F Q K,k B S E,k D B F,k B L I,k G F K,k B O G,k D J D,k D J E,k F Q T,k J S A,k D E Q,k D E S,k D F A,k F K E,k F K S,k G O T,k F L J,k F M G,k J J K,k E E D,k F I E,k E A R,k D J K,k D O D,k D J J,k F R R,k I G L,k E O G,k B A G,k A Q F,k D G J,k I O R,k A Q E,k G F G,k B R S,k G J T,k D Q F,k D Q G,k J J D,k I B G,k F Q Q,k F S M,k E E E]), ([N M Q R,P F G O,P K M T,N O R T,N K M Q],[k A A O,k E E E,k J A E,k J F G]),
  ([P G L O,N B D F,P F G L,P K M T,P Q R S,P R S T,P K O Q,N O R T],[k A A G,k A A J,k A A L,k A A M,k A A O,k A T M,k A A F,k J K B,k E K D,k F Q K,k I Q E,k J D M,k F Q Q,k K A J,k F S M,k I D G,k I O M,k J R J,k F M G]), ([P M Q R,N B D F,P F G L,P K M T,P Q R S,P R S T,P J O R,P L O Q,P K O Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k F S M,k G D R,k D R B,k D S K,k E A L,k E F J,k B K D,k E R A,k F A S,k I D G,k G E B,k B K B,k J R J,k G B D,k A D M,k F M G,k J F J,k D O D,k I O I,k D K A,k E B K,k G J J,k A D F,k F I E,k I G Q,k B S R,k F F I,k I R G,k B T G,k D M O,k A I S,k G J S,k I A T,k B R Q,k D I J,k G F J]),
  ([N B D F,P K M T,P O S T,P Q R S,P R S T,P K O Q,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K A I,k B Q A,k D R B,k E A L,k E F I,k E F J,k A A F,k A M O,k B K D,k E R A,k F A S,k J K B,k K A K,k I R O,k G E B,k E K D,k A M M,k B K B,k E E M,k E E O,k F Q K,k G B D,k K A L,k E G K,k J A M,k J K D,k A O E,k B B E,k D F D,k B B M,k F Q Q,k I S M,k F S F,k A D M,k B B O,k J D Q,k I O I,k J F S,k I Q D,k B T M,k E B E,k D B R,k D K A,k E B I,k E B S,k G E M,k G J J,k F S I,k J M R,k I T Q,k E L K,k A D F,k F I A,k B D A,k A K T,k I G Q,k D O M,k B S R,k G K K,k A I S,k B R Q,k F G O,k G F J,k D I J]), ([P O S T,P Q R S,P R S T,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J S T,k K A G,k D D M,k D S K,k E F I,k E F J,k A A F,k B O Q,k E R A,k F A S,k K A I,k A S S,k G E B,k E K D,k A E B,k G B R,k F Q K,k D D E,k D K I,k D Q J,k B L F,k B L I,k A D T,k A F T,k B L S,k B O G,k K A M,k F Q T,k A F F,k A F O,k A F Q,k J S A,k D J K,k G Q Q,k D A B,k E I Q,k J D S,k B A M,k I S E,k I S S,k F A G,k F E B,k B T S,k J S B,k E L B,k B R E,k J R T,k G Q K]),
  ([P K M T,N G L O,P B D F,N L Q R,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D D M,k D S K,k E F I,k A F F,k E E M,k E R A,k F A S,k A S S,k I S S,k A E B,k A F O,k A F Q,k G B R,k D A B,k D J K,k G Q Q,k D D E,k D K I,k D Q J,k J D S,k B A M,k A D T,k A F T,k F A G,k F E B,k B T S,k J S B,k E L B,k B R E,k J R T,k G Q K]), ([N A B D,N D F K,N G L O,N F K L,N B D J,P E G J],[k A A I,k G E K,k B Q O,k D A T,k G Q I]),
  ([P F J K,N G L O,P R S T,P B D F,P Q R S,N I L O,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D D M,k D S K,k E F I,k E F J,k E F K,k A F F,k B M J,k I S M,k A S S,k G E B,k I S S,k J K D,k K A Q,k E T R,k F E L,k J M J,k J M M,k E F R,k B A T,k G J G,k G O F,k I A B,k I S A,k B A S,k A E B,k D D E,k D Q J,k G O A,k G O J,k D A B,k A D T,k K A R,k B T S,k E L B,k G I S,k J E L,k I D O,k I D Q,k D Q S,k E B M,k G Q I,k I G O,k D E B]), ([N I L O,P B D F,P R S T,P Q R S,P F G L,N O R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k E I R,k E F I,k E F J,k E I Q,k G E B,k I S E,k K A Q,k K A S,k J M M,k D J K,k D T K,k A F O,k F A O,k G O F,k J K D,k F E L]),
  ([N G L O,P I L O,P R S T,P Q R S,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E E O,k E A L,k E E M,k I R O,k J F I,k J F S,k A M T,k F S F]), ([P B D J,P B D F,N L R S,P I L R,P F G L,P J O R,P Q R S,P R S T,P G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E A L,k A A F,k A M O,k E L G,k F A S,k I S E,k E K D,k B Q O,k B Q Q,k B Q S,k J M M,k D S B,k F B I,k E F R,k I O T,k G M S,k G O F,k F D Q,k F E L,k I F I,k J A D,k J A M,k D Q S,k G R F,k A R M,k F A B,k F F R,k E G K]),
  ([N M Q R,N L R S,P G L O,N D F J,P F G L,P J O R],[k A A O,k J A D,k J A M,k D M A,k G R I]), ([P B D F,P F G L,P J O R,P Q R S,P R S T,N O Q T,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K A T,k B G A,k D S K,k E A L,k A A F,k A F F,k K B A,k B F T,k A S S,k E K D,k I S E,k B D D,k J O A,k I Q O,k E B M,k K B B,k A F O,k A F Q,k D J K,k K B D,k E T R,k F E L,k J O F,k F Q T,k J S A,k J M M,k E F R,k B A T,k G J G,k I A B,k I S A,k B A S,k D D E,k D Q J,k G O J,k A D T,k J R T,k B T O,k E L B,k G I S,k J D T,k J E L,k I D M,k I D R,k I D S,k E D L,k G I I,k J E J,k D D K,k I M E,k D E D,k G Q A,k D O S,k D Q I,k I A K,k J J A]),
  ([P M Q R,P A B D,P R S T,P J L R,P J K Q,P G L O,N B D F,P F G L,P I L R,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B O J,k B Q K,k E T R,k F S M,k G B A,k B G A,k D M D,k D S K,k E A L,k A A F,k A M T,k E L J,k D F J,k I S E,k B O I,k B Q J,k B F T,k A S S,k E K D,k A M L,k F S F,k G K A,k F O Q,k K A O,k I S A,k A O M,k A S M,k B D D,k F Q J,k A F L,k J B B,k B O S,k D K I,k D Q J,k I J S,k I Q L,k D F L,k J O A,k D D Q,k E G Q,k A O F,k G I T,k K A E,k I B O,k G J L,k G J O,k D I D,k A I L,k B S K,k D J T,k D K G,k G Q A,k D K Q,k G T F,k I K I,k D E D,k E I I,k I D G,k I J B,k I B B,k G E R,k E Q B,k G J D,k J E L,k I M G]), ([P F J K,P D M Q,P R S T,P A B D,N G J K,P B F J,P E F J,N E Q R],[k A A M,k I O G,k F E G,k G L R,k E D L,k E L T,k J L E])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J M Q,P F J M],[k A A O,k B B F,k B B E]), ([P F J M,P D F I,P E F J,N M Q R,P A B D,N O R S,P B G I,P J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k K B I,k B G A,k D S K,k E A L,k A A F,k E G K,k J J M,k B F T,k E K D,k F S O,k G L S,k E I J,k D D Q,k E L Q,k F E O,k G T A,k D M M]),
  ([P A B D,P J K Q,P R S T,P M O R,P G L O,P F G L,N O R S,P J O R,N B D F,N L R S,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k E A L,k A A F,k B M T,k A M T,k E L J,k A M O,k F Q L,k I S E,k E G G,k A S S,k B F J,k B D D,k F S F,k I Q E,k E I Q,k I S A,k I Q O,k E B M,k K B F,k J A D,k J A G,k J A M,k J A O,k K B D,k D K Q,k D Q S,k D E S,k J S M,k A I L,k G L D,k G M I,k I I K,k G J J,k A J T,k F J S,k K B G,k I O M,k B K E,k K B J,k F R K,k I O T,k B K K,k F S B,k E E F,k E I F,k J T S]), ([N K M T,P G L O,P F G L,P Q S T,P R S T,P Q R S,N B D F,P M O R,N O R S,P J O R,N L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J M M,k E A L,k B M T,k A M O,k E F R,k K B K,k B R A,k J T J,k F J T,k F B I,k G O F,k I O T,k F E L,k K B I,k E G K]),
  ([P G L O,P F G L,N O Q T,P Q R S,P R S T,N O R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B Q F,k E A L,k A A F,k I S E,k E K D,k E K E,k J O A,k B D D,k F Q K,k I Q L,k E G R,k K B E,k K B L,k B L F,k K A K,k B L S]), ([P M Q R,N A B D,P Q R S,N B D F,P R S T,P F G L,P J O R,P L O Q,P K O Q],[k A A A,k A A L,k F E L,k K A L,k J M M,k J T J,k E F R,k G O F]),
  ([N A B D,N I L O,P L O R,P Q R S,N B D F,P R S T,P F G L,P J O R,P L O Q,P K O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k B R D,k K B O,k E A L,k E F I,k J K D,k F A O,k F M D,k G E M,k I O I,k D B R]), ([P I L R,P B E J,P Q R S,P R S T,N J Q R,P D E I,N I L O,N A D J,N E F G,N B D J,N M Q R],[k A A A,k A A B,k A A O,k D R B,k D S K,k J A G,k D M O,k G J S,k B R Q,k G F J,k D I J,k I F I,k I O A,k E S Q,k G I Q]),
  ([N M Q R,N I L O,P R S T,P Q R S,P F G L,N B D F,N O R S,P A B D,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D R B,k E A L,k E F I,k E F J,k E F K,k A A F,k A M O,k E L G,k J K D,k G E B,k E K D,k A M M,k B B M,k B J R,k E Q R,k F Q Q,k I A M,k I S M,k F Q K,k E L K,k B B O,k B A S,k F S F,k D B L,k I O I,k I Q D,k A D L,k D K A,k E B E,k E B S,k G J J,k I T Q,k A D F,k F I A,k B T I,k D I M,k I G Q,k B S R,k A I S,k K B R,k E B M,k F S K,k J M S,k B D A,k F G O,k D O M,k D I J,k G K K,k G F J,k B R Q]), ([N F J K,N A D J,N I L O,N D M Q,N B D J,N B D F,N J Q R,P F G L,P J K Q,N L R S,N L Q R],[k A A A,k A A B,k A A G,k A A I,k D E T,k D O D,k D R B,k D S K,k E A L,k I O I,k A D M,k D K A,k E B K,k E B M,k G J J,k A D F,k I B B,k I G Q,k B S R,k I A Q,k I T O,k B T G,k D M O,k A I S,k G J S,k I A T,k B R Q,k D I J,k G F J]),
  ([P F G L,P Q R S,P R S T,N O Q T,N O R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B Q F,k K B M,k B G A,k D S K,k E A L,k E F I,k E F J,k E F K,k E E M,k E E O,k K B A,k A S S,k G E B,k B K S,k I S S,k B G I,k K A T,k E G E,k E G R,k D F F,k I S B,k K B Q,k E L G,k K B S,k G K A,k E T R,k F S M,k G B A,k K A L,k A F L,k J M J,k J M M,k D F O,k E D R,k E F R,k A M T,k G J G,k I D E,k A M S,k F S F,k D Q J,k A L M,k K B T,k F O R,k B A T,k I B O,k I L M,k B A S,k D F A,k G J L,k G J O,k D D S,k G J E,k I S Q,k D K A,k I A R,k D G T,k I G O,k B R R,k G E S,k G J A,k D I O,k I M I]), ([N B D F,P F J K,P Q R S,P R S T,N F G L],[k A A A,k A A B,k A A G,k A A M,k D E Q,k D S K,k E A L,k B A O,k A S S,k F J T,k G Q B,k K B I,k F K O,k F M G,k E G K,k J M M,k F S M,k E D J,k I B O]),
  ([P M Q R,N E G I,P R S T,N G I L,P F J K,P Q R S,P B D F,P A B D,P I L O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E T R,k J O F,k D O R,k B G A,k G I S,k F Q T,k A S T,k B F T,k J S A,k D O S,k J M M,k I R Q,k E F R,k G J G,k I A B,k I S A,k E L B,k D D E,k J D T,k J E L,k A D T,k J J A,k B T O,k D Q I,k I D M]), ([P F J K,N B D J,P Q R S,N F G L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K D B,k B G A,k D K S,k D S K,k E A L,k A T E,k A T F,k I S M,k A F G,k A F Q,k B F T,k A G D,k G J R,k A K R,k D L L,k G Q D,k A K Q,k A Q E,k B R G,k D E D,k G Q A,k D O S,k K D D,k I R Q,k B L K,k D L S,k J A A,k B L J,k E L B,k D Q I,k E F R,k J J A,k J D T]),
  ([P A D J,N M Q R,N B D J,N F G L,N O R S,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K D E,k B G A,k D S K,k E A L,k E F I,k A T E,k A T F,k A E E,k A M O,k E Q R,k E Q S,k D J K,k B F T,k G K A,k A E D,k E I D,k J K D,k B L J,k A F O,k B D S,k E A D,k D T K,k D E Q,k D E S,k D I S,k A F E,k G I R,k F J T,k F K F,k G O T,k E T O,k E S Q,k E G K,k J T R,k E R Q,k E R D,k J L E,k D T L,k E B D,k I F J,k I F M,k I J A,k D M M,k D D T,k G J S,k F E M,k D G J]), ([N K M Q,N M Q T,P D F G,N I K R,P R S T,N M Q R],[k A A G,k E I E,k J L E,k F K F,k E B D])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N E F G,N B E G,P E F J,N A D J,N F G L],[k A Q F,k D G J,k A Q E,k G F G,k B R S]), ([P E F G,N I K R,P D F G,P R S T,N M Q R,P A B F,P G I M],[k A A A,k A A B,k A A G,k A A M,k E A L,k E S S,k I I F,k F J T,k G O T,k A B I,k E G K,k E M T,k F I Q,k D I M,k K D G,k F I A]),
  ([N M Q R,N B D J,P R S T,N F G L,N O R S,P Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D E,k K D F,k B G A,k D S K,k E A L,k J A A,k D B L,k D O D,k B F T,k G K A,k A D L,k B S E,k B T E,k G F K,k F K E,k D J D,k J J K,k J A F,k D J J,k B A G,k E B Q,k K D J,k K D I,k G J T,k D O S,k D Q I,k F K F,k J J E,k E I D,k F Q Q]), ([P A D J,N G J K,P Q R S,P R S T,N A M Q],[k A A L,k A A M,k G J G,k E R A,k E D J,k J M M]),
  ([N B D J,P Q R S,P R S T,N F G L,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K D E,k B O O,k K D K,k B G A,k D S K,k E A L,k A T F,k D J K,k D O D,k E T R,k F S M,k J O B,k B F T,k A S S,k G K A,k A F O,k A O M,k B D S,k A I D,k D I T,k D E Q,k D I S,k F K E,k F K O,k G O T,k I B G,k G S S,k J J K,k K D L,k E E G,k D Q G,k J F A,k A D F,k I D G,k G J T,k D J M,k K D I,k F E M,k B S T,k I J A,k F I E,k I B B,k J M M,k D T K]), ([N A D J,P B D J,P R S T,N M Q R,N D Q R,N F G L,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A B A,k A D M,k B G A,k D S K,k E A L,k A T E,k A M O,k E L G,k F A O,k B T E,k B F T,k B T G,k B Q M,k F J T,k F E M,k E G K,k D A J,k F B L,k G F F,k K D G,k D M M,k I F M]),
  ([P Q R S,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K A O,k B G A,k D S K,k E A L,k E F I,k A A F,k A M O,k B O S,k B Q D,k B F T,k A S S,k E K D,k B Q F,k K D A,k B D D,k K D M,k I Q L,k E L G,k F A O,k F A S,k E G R,k A A Q,k B Q M,k B Q S,k J M M,k F E M,k E F R,k A Q F,k F B E,k G M S,k G O F,k I S A,k A Q E,k F D Q,k F E L,k B R S,k J A A,k J A M,k J K D,k D S D,k G R F,k K D O,k G I O,k E O R,k G O R,k E D L,k J L E,k E R Q,k E G K,k F E D,k D O S,k D Q I,k I R Q,k J J A]), ([N A B D,P G L Q,N J K Q,N D M Q,N G L O,P E G I],[k A A A,k A A G,k A A I,k A A M,k E A O,k B Q M,k B Q O,k F E M,k G Q A,k D M K,k I B I,k I Q S,k B R A,k F A A]),
  ([P A D J,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E A L,k E F J,k E J F,k E K I,k E R A,k G G M,k E A E,k I R O,k I R T,k J M G,k E S L,k E G S,k E E S,k E I T,k E S E,k I R R,k A M T,k J F I,k B E G,k D K A,k D O T,k G J J,k K D R,k F J D,k E L G,k G J T,k G K A,k G M R,k D I G,k D I T,k B S O,k I L A,k I Q S,k G F T,k D D Q,k E T J,k F F A,k I K A]), ([N L Q R,P D E F,N B D J,P E G L,P Q R T,P D G L,P F G L,N J K Q,N Q R S],[k A A A,k A A G,k A A J,k A A M,k A A O,k E E S,k E I T,k B G F,k E A O,k E K I,k G T R,k I Q S,k I R R,k E G S,k J F I,k F F A,k D B R,k D K A,k I K A,k G E M,k F O F,k J E E,k G J O,k E L B]),
  ([P F J K,P K M T,N I L Q,P G O Q,N J K Q,N F K L,P E G I,P D E F],[k A A A,k A A I,k A A M,k E A O,k B A O,k F M G,k B A M,k G Q A,k F F M,k D E E,k I G O,k I K R,k D K B,k F I E,k G J J]), ([N E F G,P E G I,N J K Q,P Q R T,N B D J,P F G L,N Q R S],[k A A A,k A A B,k A A I,k A A J,k A A O,k K D S,k D D O,k E A O,k E F I,k E F J,k D D Q,k E F B,k E K I,k A E B,k G F Q,k G J T,k I S E,k I S S,k J F I,k A F I,k D A T,k D A B,k D F R,k K D T,k F Q G,k J M G,k K E A,k D O D,k I Q T,k A Q I,k D G K,k A Q G,k G F G,k B R T]),
  ([N F J K,P E J K,P Q R T,N Q R S,P F G L,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k K D S,k D B M,k I Q S,k E A O,k D T E,k E F B,k A D L,k E E S,k I Q T,k J M G,k B T F,k F I E,k G O T]), ([P E G I,N J K Q,N Q R S,P Q R T,P F G L,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K E B,k B G F,k E A O,k E F J,k E A E,k I G Q,k E G S,k F D R,k I G K,k K E D,k A F F,k F T T,k F T M,k D F E,k J M G,k G Q R,k E E S,k F J O,k I L G]),
  ([N J K Q,N B D J,P Q R T,N Q R S,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D S,k K E E,k D S M,k E F I,k E F J,k E J F,k E K I,k A S S,k I R T,k I S S,k J F I,k D A Q,k D O T,k I O I,k I R R,k B A O,k E I T,k B A M,k J M G,k F M G,k G B R,k D D E,k D Q J,k A D T,k G F A,k B T Q,k E Q O,k G Q K]), ([N B D J,P F G L,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D S,k K E F,k B G A,k D S K,k E A L,k E F I,k E F K,k E K I,k A M O,k B J K,k E A E,k F R I,k I A B,k B F T,k I R O,k I S E,k I S S,k F R T,k G D O,k B L A,k E E K,k E I K,k J K M,k E G S,k A T J,k A T K,k E E S,k E I T,k I R Q,k D D J,k D K O,k B F K,k I R R,k D B Q,k D J T,k A F B,k G L D,k E B I,k G E M,k G J J,k F J O,k I S K,k J F J,k A D F,k I L F,k G G S,k B S R,k E S L,k F E O,k D M M,k I B K,k B T G,k D E S,k A D L,k E L B,k G I M,k J E E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F G L,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E G,k E A L,k E F J,k E K I,k E A E,k E L G,k F A S,k G L I,k I R O,k I S E,k J M G,k F D L,k E G S,k E E S,k E I T,k F D A,k I R R,k A M T,k J F I,k K D R,k D O T]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D Q,k B G A,k E A L,k A M O,k E A E,k E J F,k E K I,k K D S,k K E I,k B F T,k F R T,k I R T,k G F R,k D B G,k B E G,k J F I,k J F J,k F R I,k F S O,k E I K,k A Q F,k I R Q,k A Q E,k D O S,k D E D,k F F R]),
  ([N D F J,N A D I,N F G L,P J K Q,P L O Q,P I L O,P A B D,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k D A A,k B G A,k D K S,k D L M,k E A L,k A T E,k E L J,k G T G,k I A B,k A K L,k B F T,k A G D,k B B E,k A K R,k D E S,k J F J,k A K Q,k A F F,k E K T,k G K F,k J B G,k A Q E,k E I K,k D E D,k I R Q,k F F R,k D O S]), ([N A D J,P I L O,P M Q R,P L O Q,N F G L,P A B D,P J K Q,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G A,k D D M,k D S K,k E A L,k A T E,k A T F,k E L J,k F Q M,k B F T,k A E B,k G F R,k G K A,k J F K,k B D S,k K E K,k D B G,k B S E,k D B F,k A D M,k J E S,k G F K,k B T E,k B T G,k D J D,k F J T,k F K F,k G O T,k B A E,k J F J,k D O S,k F L R,k F I M,k F M R,k G J T,k J E Q,k I I G,k I I A,k K D I]),
  ([P A B D,P J K Q,N Q R S,P L O Q,N F G L,P M Q R,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k B G A,k E A L,k E L J,k A M O,k B F T,k G K A,k D I T,k B E G,k K E L,k E R E,k E R M,k E I K,k J F J,k I R Q,k F S O,k D O S,k A Q F,k F F R,k A Q E,k D E D]), ([P I J M,P J K Q,N Q R S,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k B G A,k D S K,k E A L,k A T F,k B Q O,k B F T,k A S S,k F F R,k I S A,k D A O,k D O S,k D Q J,k I R Q,k G E K,k E I K,k F B B]),
  ([P J K Q,N F G L,P Q S T,P L O Q,N Q R S,P M Q R,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K E M,k E A L,k A M O,k B Q M,k K E O,k F E M,k D A J,k D M K,k B E G,k J F J,k B B E,k F B J,k B A T,k G E J,k D O D]), ([N F G L,N G I O,P L O Q,P Q S T,N Q R S,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K E Q,k E A L,k J F I,k B E G,k D I T,k D M K,k G K A,k F E M,k E L G,k B Q M]),
  ([P E G I,N I J M,N J M R,N Q R S,N L Q S,N D M Q,N A B D,N G L O,N J K Q,N D K L],[k A A I,k K D R,k B Q O,k E E S,k G Q L,k J F Q,k E B L]), ([N I J M,N I L O,N L Q S,N Q R S,N D K L,N A B D,N J M R,N D M Q,N G L O,N J K Q,P D F M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k E G M,k K E S,k B G A,k B Q Q,k F O Q,k D O T,k E G F,k G Q M,k I O I,k I R R,k B R A,k D R L,k E I T,k F A A,k J B I,k G Q E]),
  ([N J K Q,P B D J,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k E A O,k E F S,k B G A,k E F I,k E F J,k A G E,k A M O,k B J R,k E L G,k F A Q,k F A S,k B Q I,k D S I,k E F D,k E J G,k E K J,k F D F,k A A Q,k B Q O,k B Q Q,k B Q T,k J L G,k J M I,k I R T,k F D B,k J F I,k A O K,k I A O,k G T O,k F B O,k E G F,k B E G,k B R T,k K E T,k F E D,k F J T,k D O T,k B R A,k I O I,k I R R,k F A K,k F A A,k D R L,k E I T,k G Q E,k J B I]), ([P B D J,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K E J,k K F A,k E F I,k B Q I,k E A F,k E J G,k E K A,k E K J,k F B B,k I R T,k F A T,k J K M,k K E Q,k E F Q,k I S E,k J L S,k E E R]),
  ([N A B D,P J K Q,P L O Q,N K M Q,N Q R S,N G I O,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A O,k B G A,k D S K,k E A L,k B Q O,k B Q R,k B F T,k A S S,k G E M,k I S A,k D B Q,k D Q J,k I R Q,k G E K,k E I K,k D A Q,k F I G,k F G A,k I G R,k J F K,k D B R]), ([P G I L,P E G I,N Q R S,N F K L,P J K Q,N G K L],[k A A B,k A A G,k A A I,k A A O,k I G O,k B D R,k I O I,k I R Q,k B A T,k E I K,k B A S,k F T O,k F F O,k D D S]),
  ([P F J K,P B G I,P A B D,P J K Q,P K Q R],[k A A A,k A A B,k A A L,k A A O,k F M J,k J B G,k E A L,k I A B,k G J O,k E K T]), ([N F J M,N A D J,N E F G,N I L O,P G O Q,N J M Q,P I L Q],[k A A A,k A A B,k I R E,k I R G,k D S K,k D A K,k D M O,k G F O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N G I L,N I L O,P R S T,P J K Q,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k B E J,k D B R,k D K A,k E B F,k E B I,k E B J,k K E J,k K F B,k E A L,k E F I,k E F L,k F R J,k A M O,k B Q I,k E A F,k E F D,k G E M,k G J J,k J L R,k B L B,k F Q M,k K E Q,k B K G,k E R E,k F I G,k I F F,k K F F,k E B L,k J K F,k A D F,k D I M,k I G Q,k D O D,k F S A,k B S R,k K F G,k A R D,k F F F,k A R B,k B J S,k J K J,k E M A,k E S O,k G L J,k G G K,k B R Q]), ([P G I L,P J K Q,N Q R S,N G I O,P A B D,N K M Q,N F K L,N G K L,P D G I],[k A A A,k A A B,k A A G,k A A O,k B D R,k K F E,k G Q K,k D S K,k I O I,k I R Q,k D I E,k A S S,k I R K,k E I K,k I S A,k E K Q,k F M J,k D Q J,k G J L]),
  ([P K Q R,P F J K,N F J L,P J K Q,P A B D],[k A A L,k A A O,k F M J,k J B G,k I A B,k D F A,k E K T]), ([P F J K,N F J L,N Q R S,N Q R T,N G L O,P J K Q,P A B D],[k A A A,k A A B,k A A J,k A A O,k K F K,k E F I,k E J T,k J K M,k I S O,k E E R,k E F Q,k J L S]),
  ([N K Q R,P D F I,N B D J,N Q R T,N G L O,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k E I L,k B G A,k E A L,k E F I,k E J T,k I R Q,k B F T,k J K M,k B D I,k D J T,k E E R,k G J J,k J L S,k E A T,k E D I,k J Q Q]), ([P I K Q,N E F G,N A D J,N B D J,P K Q R,P D F I],[k A A A,k A A B,k A A I,k F L L,k B G A,k D R B,k D S K,k D D Q,k B F T,k A I S,k D M M,k F G L,k G J S,k D I I,k B R Q,k G F J]),
  ([N L O S,P A B D,P K O Q,P M Q R,P I K M,P D F I,N K Q S,N B D J,P K Q R,P F G L,P J K Q,N G I L,N G L O],[k A A A,k A A B,k A A I,k A A L,k D K O,k E E R,k E A L,k E R E,k I F F,k A I L,k G J J,k A D F,k F I G,k I G Q,k B S R,k K F O,k A I S,k D R I,k E B B,k F G J,k G L T,k E L R,k E M B,k I D G,k J L F,k D R R]), ([P J K Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k B J L,k D S K,k E A L,k E F I,k F R J,k A M O,k B Q I,k E A F,k E J G,k E J Q,k E K A,k E K J,k A S S,k F Q M,k I R T,k G B E,k I S S,k I S A,k I S B,k K E Q,k K F D,k D K I,k B E S,k I S E,k A F T,k D F M,k K F J,k K F I,k B G J,k I S K,k J F K,k I S Q,k K F L,k D J K,k A F O,k D E S,k K F M,k E R E,k K F Q,k J G S,k J K F,k K F O,k F S A,k F S O,k J F J]),
  ([N F J K,N A D J,P Q S T,N I L O,P E J K,N J K Q,N B F G,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k I Q T,k D S M,k E A O,k D T E,k I O I,k B S F,k D K A,k G F K,k G J J,k D J E,k F I E,k I R A,k J M I,k E B L]), ([P F J K,P D F J,P R S T,P L O S,P Q S T,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E J,k E A L,k E F I,k E F J,k F M D,k F M E,k F M G,k G Q R,k B Q I,k E A F,k E J G,k E K J,k I G K,k J K F,k J K J,k J M I,k F T E,k F J Q,k F J R,k K E R,k I L R,k I O E,k I L G,k I G T,k E E S,k E B L,k J F M]),
  ([N F J K,P L O S,P R S T,P Q S T,N I J M,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k D T D,k D T E,k E A L,k I O I,k A M O,k B Q I,k E A F,k E F D,k E J G,k E K J,k B J Q,k G K A,k I R T,k J F I,k E G L,k K E R,k K F S,k B O L,k I Q S,k E Q S,k E R A,k E R S,k E E S,k J K J,k J M I,k B K O,k E B L,k J F Q]), ([P L O S,P E F G,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K E J,k K F R,k D S K,k E A L,k E F J,k B J K,k B Q I,k E A J,k E K J,k A S S,k F D R,k F E M,k F S O,k I G K,k J F I,k F T G,k A F F,k D E A,k I K Q,k K G A,k F T M,k K F T,k J M I,k D F A,k G J O,k E D Q,k D K A,k F T R,k F T D,k E I T]),
  ([P E F G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k K E J,k K F R,k K G B,k B G A,k E A L,k E J G,k E K J,k E G D,k F T E,k J F I,k B I S,k E B I,k B I R,k I G S,k D K F,k F I K,k G J J]), ([N L O S,N E F J,N G I O,P G I L,P L O Q,N I L O],[k A A A,k A A B,k A A O,k B I S,k B G A,k B I R,k E G D,k D Q F,k I S Q,k I G M]),
  ([N F J L,P D J L,P Q S T,P L O Q,P M Q S,P G I L,P B G I,N E F J],[k A A B,k A A M,k G K S,k D O F,k D O D,k I D I,k G L R,k F D M]), ([P J L Q,P D F K,P F K M,P L O S,P R S T,P B G I,P F J L,P L Q R],[k A A A,k A A B,k A L L,k F M O,k J B I,k E A L,k E F I,k F O Q,k G J O,k J K J,k F A E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P B G I,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G D,k B G A,k D K S,k E F I,k E F J,k I O I,k A M O,k I R R,k E J G,k E K J,k G K J,k B J R,k D D Q,k A G D,k B A O,k A M M,k E J A,k B I G,k I R T,k I S S,k F F A,k A F S,k B A M,k K G E,k G Q K,k J K F,k K G F,k K G G,k E G F,k F S J,k J M I,k G K O,k G Q M,k F A G,k E L O,k B R A]), ([P K M T,P A D F,N F K L,P G I L,N G I O],[k A A A,k A A B,k A A G,k A A L,k A A M,k D S K,k I O I,k E R A,k A S S,k B A O,k G B R,k B A M,k D D E,k E Q O,k A D T,k G Q K,k B T Q]),
  ([P D F J,P F J L,P Q S T,P L Q R,P F J K],[k A A A,k A A B,k A A M,k F M O,k B G A,k E F J,k F M G,k E G F,k J M I]), ([P J L Q,N D F J,P G I L,P L O S,N G I O,P A B G,N F K L,P R S T,N J L O,P F J L,P L Q R,P D J L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J B I,k E R J,k D S K,k E F I,k G Q Q,k I A D,k A S S,k B A M,k F O Q,k G B T,k J K J,k D D F,k D K J,k A D T,k G E T,k B T Q,k E Q L,k G Q K]),
  ([P F J L,P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E J,k K F B,k K G I,k B A K,k B G A,k D S K,k E F I,k E F J,k I R R,k E J G,k E K J,k A S S,k E J A,k I R T,k I S Q,k I S S,k K G K,k B S L,k D G B,k E G D,k K G L,k E G F,k J M I,k G B R,k K G J,k D K I,k G E T]), ([P K M T,N F J L,N F K L,P G I L,N G I O],[k A A B,k A A G,k A A M,k K G J,k I O I,k B T K,k F M G]),
  ([P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K E J,k K F B,k K G D,k K G I,k K G M,k E A L,k E F J,k A T F,k I O I,k I R R,k E J G,k D D Q,k B A J,k G K A,k E J A,k I R T,k F F A,k B S L,k K G O,k I G M,k A B Q,k J M I,k A R S,k D I E,k E O D,k D R L,k A R R,k G K Q,k G K R,k D E G,k D Q R,k B S B,k G Q E,k F L B,k E Q K,k G E D]), ([P F J K,P L Q R,P I L Q,P D F M,P R S T,N I L O,P L O S,P D F J,P D E F],[k A A A,k A A B,k A A M,k D R B,k E F I,k F F A,k F M E,k A Q J,k J K J,k D M O,k F O Q,k J B F]),
  ([N F J K,P I L Q,N I L O,N E F G,N J K Q,N B D J,P G O Q],[k A A A,k I R A,k I Q T,k D S M,k D M O,k D G K,k G J S]), ([P D F J,P I L Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G D,k K G Q,k E A L,k E F I,k A L A,k A M O,k B Q I,k E F D,k E J G,k E K J,k B G F,k E F S,k D D Q,k A L E,k I R T,k J F I,k E G S,k F O L,k B E G,k D B R,k D K A,k D O T,k E B I,k K G S,k G E M,k G J T,k B A O,k F F A,k F M E,k K G R,k D I G,k B A M,k G J Q,k J K J,k E E S,k I K A,k I K E,k I F D,k G L K,k E M A]),
  ([P I L Q,P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G Q,k K G T,k D K S,k E A L,k E K J,k E F S,k G Q Q,k A G D,k J F I,k B A M,k D B R,k D F S,k D K A,k G E M,k G T T,k G J O,k E K Q,k E L B,k G T J,k J E I]), ([P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G D,k K G Q,k K I A,k E A L,k E F I,k E F J,k E F D,k E K J,k D D Q,k D K B,k D Q A,k E B L,k I S S,k G J J,k G J T,k J M I,k E R A,k F I E,k K E A,k I K R,k D O D,k I Q T,k B R T,k D G K,k G F G]),
  ([N F G O,N E F G,P R S T,P E F J,N I L O,N B E G,N B D J,N G I L],[k A A A,k A A B,k A A L,k A A M,k A Q I,k D G K,k E B I,k D S K,k E F I,k E F K,k A M O,k A Q G,k G J S,k B R T,k D M O,k E M L,k G F G,k E Q S,k E R A,k J K J,k J M J,k E R R,k E B M,k I T F]), ([P B E F,N B D R,P K Q S,P R S T,P I L R,P F I L,N B E G,N B D M,P F K M,P E F J,N A D J],[k A A J,k A A L,k A A M,k A A O,k K I B,k G L K,k G L J,k G F G,k A M O,k B Q J,k I T F,k B R T,k E F D,k F S B,k I K F,k I K J,k J B O,k G O K]),
  ([P D E F,N B D J,N I L Q,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I B,k B A K,k B G A,k D L M,k D O D,k D T D,k D T E,k D T G,k E A L,k I O I,k A A F,k A M O,k B Q J,k E A G,k E J B,k B A J,k B G K,k A J A,k B G T,k F E M,k B E M,k D B S,k D Q A,k E B E,k E F D,k E J G,k E K J,k F Q O,k B L B,k E G T,k E I L,k E D A,k G E M,k G J T,k B I G,k B M K,k B J I,k K I D,k I Q R,k I Q T,k I R J,k F E S,k B K F,k E R E,k F I G,k I F F,k I G I,k F R K,k D I M,k E M K,k B L D,k A G O,k E B M,k K I E,k B R Q,k D G M,k D G T,k J B J,k F F K,k J K J,k E S O,k F S B,k G G K,k I M M]), ([N B D J,N I L Q,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I B,k K I F,k D S K,k D T D,k D T E,k D T F,k E A L,k I O I,k A M O,k B Q J,k E J B,k D D Q,k D D R,k D E A,k B G T,k G K A,k B E M,k D K B,k E A J,k E F D,k E J G,k E K J,k E I L,k B E L,k G J J,k I K O,k B I G,k B M K,k D J A,k A J Q,k I G Q,k E Q E,k F I B,k F I E,k F I G,k J K J,k J M J,k I Q T,k F J R,k E B M,k B S F,k I O D,k D J E,k G E F,k G F K,k I E M,k A E G,k E S O])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N B M R,N I L Q,P A E F,N F J K,P I L R,P D I L,P B D J],[k A A L,k A A M,k G O M,k G O O,k E L G,k I T D,k G E E,k D M Q]), ([N I L Q,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I B,k K I G,k D O D,k D S K,k D T E,k D T F,k D T G,k E A L,k I O I,k A M O,k B Q J,k E J B,k E L G,k F A Q,k F A S,k G M D,k D S I,k E F D,k E J G,k B L B,k B Q M,k B Q T,k J K K,k J M J,k B I G,k F B D,k F E M,k I A G,k F B M,k E B M,k I Q T,k D A K,k K I I,k E O Q,k A D B,k G G F,k G F F,k I T F,k D M O]),
  ([P I L O,P B D J,N Q S T,P L O Q,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J F J,k J F I,k B G A,k E A L,k E L G,k F B D,k B F T,k B Q O,k E I M,k F F R,k I R Q,k D O S]), ([P B D J,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J Q J,k K F B,k K I J,k D T D,k E A L,k I O I,k A M O,k E L G,k F A Q,k B O M,k B Q J,k E A G,k B Q M,k B Q O,k E J I,k E K K,k B Q K,k F B K,k F E M,k I R T,k K I K,k B E G,k D O T,k E B I,k D M K,k F F R,k J K J,k J K M,k F B M,k F B B,k J F Q,k I Q S,k E E S]),
  ([N J K Q,N I L O,P R S T,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I B,k K I J,k K I L,k D S M,k E A O,k D T D,k I O I,k A M O,k B Q J,k I R A,k G K A,k B E J,k D K A,k E B I,k B Q K,k E F D,k D J E,k B E G,k G J J,k I Q T,k K G S,k D I T,k B S F,k F S O,k I G Q,k I Q S,k G F K,k F I B,k E E S,k J K J,k J F Q,k E R R]), ([P E F I,P B E J,P I L R,P D M R,P R S T,N I L O,N A D J,P F K M,N E F G,N B D J],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k D R B,k D S K,k E F I,k D D Q,k E I Q,k A M O,k G F O,k G J S,k F E T,k I S S,k B R Q,k D T A,k D A M,k G F J,k F F K,k D I J,k J K J,k E S O,k F S B,k G G K,k I M O]),
  ([N I L O,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I L,k K I M,k B A K,k D O D,k D T D,k D T G,k E A L,k I O I,k A M O,k B Q J,k E A G,k B A J,k G K A,k I R O,k B E J,k D B R,k D K A,k D O T,k E B I,k E B J,k B O R,k E F D,k F Q O,k E G T,k B E G,k G E M,k G J J,k G J T,k J L R,k J L T,k B O T,k B K F,k D I T,k E R E,k F I G,k I F F,k I G I,k E B T,k F R K,k A D F,k D I M,k I G Q,k E M K,k B L D,k B S R,k K I D,k A G O,k E B M,k I R J,k K I O,k D M O,k K I E,k B R Q,k D G M,k D G T,k J B J,k F F K,k J K J,k E S O,k F S B,k G G K,k I M M]), ([P M R S,P I K R,P I L O,P L O R,P D M R,P R S T,P D F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k E S O,k F O Q,k B G A,k E A L,k A M O,k J B A,k B F T,k F S B,k D B Q,k J F O,k G G S]),
  ([N F J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I B,k K I L,k K I Q,k B A K,k B G A,k D J K,k D L M,k D S K,k D T D,k E A L,k A M O,k B Q J,k E A G,k B A J,k B F T,k A F O,k G K A,k I R O,k A L E,k B O R,k B Q K,k E A F,k E F D,k E J G,k E K J,k J O G,k F Q O,k E G T,k B O T,k B G M,k I R T,k I S K,k J F I,k J F K,k B G J,k D E S,k B K F,k K F D,k F R K,k K E M,k I S E,k E E O,k E E R,k K F M,k J I B,k E R E,k I F F,k K I R,k J J O,k J K J,k F L F,k F L G,k J F J,k D J D,k I G J,k G F K,k E M K,k B S F,k B S J,k I R J,k G O L]), ([P I L O,N Q R S,N Q R T,P F J K,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D S K,k E J F,k E K I,k B A O,k E A E,k I S M,k I R T,k I S K,k J F I,k K B I,k A T R,k K I K,k K F D,k K E M,k K F L,k I S E]),
  ([P J K Q,N B D J,N G I O,N K M Q,N I L O,P F J K,P K Q R,P L O Q,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A O,k J B G,k K F D,k A T Q,k E A L,k E F I,k I A B,k K F F,k A T A,k G K A,k I S S,k E K T,k D K A,k G D B,k A F L,k K F J,k D F M]), ([P G I L,N D F J,P E G J,N G I O,P A B D,P F K M,N F K L,N E F K,P D G I],[k I G O,k G Q K,k D I E,k E K Q,k G J L]),
  ([P K M R,P A B D,N J K Q,N I L O,N G I O,P G O Q,N F K L,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D S M,k E A O,k A M O,k B A O,k F M E,k F T L,k A S S,k A M M,k B A M,k D D S,k G B O,k E L L,k F F K,k A M B,k D Q J,k A G B,k D F M,k K J B,k D K A,k D O T,k G J J,k G Q A,k F I B,k D E E,k I K R]), ([N D F J,N E F K,P A B D,P R S T,N J K Q,P B G I,P A G I,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k E A O,k E F R,k E F I,k A M O,k B Q J,k G F B,k G J J,k G J O,k G Q A,k B O R,k B Q K,k E F D,k E J G,k E K J,k A J Q,k D E E,k B O T,k K I T,k I R T,k I S S,k I K F,k I K J,k I K R,k E I S,k K J D,k B B T,k A J G,k J K J,k A D S,k E L B,k E S O,k J E J,k I E O,k E F T]),
  ([N D M R,P I L R,N I L O,N A D F,N B E G,P I O Q,N E F J,P G O Q,P F I L,P J Q R,P D F J],[k A A I,k I F A,k I F D,k I K B,k I K D,k B R T,k D E G,k G E G,k I E M,k D I J]), ([P A B E,P I L R,N I L O,N F M R,P B E F,N A D M],[k A A A,k A A B,k A A L,k A A M,k G G J,k D R B,k G G M,k I M F,k G F J,k D I J])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E F K,N B E G,N J K Q,P R S T,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k D I D,k B G F,k D R E,k E A O,k E F I,k E F K,k A M O,k B Q J,k A Q T,k B Q K,k E F D,k E G T,k E J G,k E K J,k A Q J,k K I T,k I R T,k I S S,k D B R,k D K A,k D M O,k E B I,k D G T,k K J D,k K J E,k J K J,k A L E,k E Q K,k F M G,k F O Q,k J M J,k E B M,k K J F,k E M A,k E S O,k K J G,k B R T,k G E O,k I K R,k G L O]), ([N B D M,P I L R,N E M R,P F J K,N I L O,P B G I,P E F K],[k A A A,k A A B,k A A I,k A A M,k A Q S,k D K S,k E A L,k B A O,k G L R,k G J J,k B A M,k A I F,k E Q E,k G L K,k D J E,k G J Q,k I O D,k F F A,k B S S]),
  ([P A B E,P I L R,N B F G,N I L O,N E M R,P G O Q,N E K Q,N D M R,P F J K,P B G I,P E F K],[k A A A,k A A B,k A A I,k A A M,k A Q S,k D K S,k E A L,k B A O,k E M S,k G J J,k B A M,k A I A,k E Q E,k E M M,k D I J,k G J Q,k I E M,k F F A,k B S R,k B S S,k I L D,k I O D,k B S F,k D J E,k G E F]), ([N G I L,P A B D,P R S T,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k B G A,k E A L,k E F I,k E F K,k A M O,k B Q J,k B A O,k B D L,k G K A,k I R O,k B Q K,k E F D,k E J G,k E K J,k B A M,k E G T,k K I T,k I R T,k I S S,k D K A,k D O T,k E B I,k G J J,k G J T,k J K M,k A J O,k A J Q,k K F F,k K J D,k K J I,k J K J,k A J E,k A Q S,k F J R,k E K Q,k F I E,k G J O,k J M J,k E B M,k E D R,k K J J,k E M A,k I E Q,k I E R,k I E S,k I F D,k K J K,k B R T,k B S D,k I K B,k A G R,k F D S,k E O D,k B R Q,k B S F,k I L B]),
  ([P I L R,P A B D,P G I L,P M R S,P R S T,P D I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K G Q,k E F G,k F K J,k J B B,k B Q J,k G D S,k G Q O,k E T L,k F O Q,k E J G,k B I F,k G D E,k I R T,k G R A,k I E A,k D F M,k G I F]), ([P K M T,P A E G,N F K L,P G I L,N G I O,P F J K],[k A A A,k A A B,k A A G,k A A M,k K G J,k D S K,k F M G,k A S S,k G F A,k G B R,k D Q J]),
  ([N D F J,N G J L,P L O Q,P E I L,P D E I,P B E G,N B D F],[k A A O,k G Q E,k G J L,k I S Q,k D Q K]), ([N D M R,P E I L,N B D J,P L O R,N E I O,N E F J,P B E G,N A D F,P D F J,P J L R,P G I R],[k A A G,k I F B,k I E T,k D O F,k G E D,k I F G,k B S B,k G K I]),
  ([P A B E,P B E G,N A D J,N A D F],[k A A A,k A A B,k A A G,k A A M,k G F I,k G E D,k D S K,k D Q J,k A S S,k F K O]), ([N E F K,P A B D,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K J L,k B G A,k D K S,k D S K,k E F I,k E F J,k E F K,k A M O,k B Q J,k A Q T,k B A O,k I S M,k I R R,k A G D,k A S S,k A M M,k B Q K,k E F D,k E J G,k E K J,k B A M,k B G T,k E J A,k E J B,k D F T,k K I T,k I R T,k I S S,k E I K,k B M F,k B M K,k I G O,k K J A,k A R S,k D A Q,k D I E,k K J D,k A R R,k K J O,k J K J,k D E G,k J M J,k K J M,k E G G,k B J D,k D R M,k B J B,k G Q J,k D Q I,k A L K,k E K Q,k F O Q,k J B D,k K J Q,k E Q K,k K J R,k E M A,k E S O,k G L R,k A E G,k K J S,k B S B,k G K R,k G L A,k F M M,k G G L,k D Q K,k G E Q]),
  ([N A B E,P D F J,N B D J,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K I B,k K I S,k K J L,k K J T,k B G A,k D K S,k E A L,k E F I,k E F J,k E F K,k B Q J,k B A O,k F M E,k F M G,k G Q R,k I R R,k A G D,k I R O,k E A F,k E J G,k E K J,k B A M,k J M J,k E J A,k E J B,k D F T,k E G T,k E G G,k B M F,k J K K,k F J R,k K J M,k I O F,k D R M,k I G T,k B R Q,k F D S,k G L K,k E L R,k E M A,k I F B,k I F D,k D O F,k I K D,k I D I,k B S B,k G K I]), ([P D F J,P A B D,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A F Q,k K I B,k K I S,k K J L,k K J T,k K K A,k B G A,k D S K,k E A L,k E F I,k E F J,k E F K,k D F J,k B Q J,k B A O,k F M E,k F M G,k G Q R,k I R R,k A S S,k E J G,k E K J,k B A M,k J M J,k E J A,k E J B,k I R T,k E M M,k E G G,k B M F,k J K K,k F J R,k F O Q,k I O F,k J B D,k I G T,k D D Q,k F F A,k D G Q,k G J Q,k F M M,k I F B,k B S L,k D K J,k E S O,k G F D,k G G O]),
  ([N B G J,P D G J,N F M R,P R S T,N J L O],[k A A A,k A A B,k A A G,k A A M,k D K J,k B G A,k D K I,k D S K,k E F K,k F Q D,k A S S,k J M J,k J B D,k E G G]), ([P A B E,P E F K,P M R S,P R S T,P G I L,N D F J,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k D S K,k E A L,k E F J,k E F K,k A A F,k B J K,k G Q Q,k I R R,k B Q J,k A Q S,k A S S,k G Q B,k E K D,k B A M,k E J B,k E J G,k E J Q,k E K J,k J O G,k E M S,k B D D,k A R G,k E M M,k G A B,k I R T,k I S D,k G A F,k A F F,k A F L,k D E R,k D F A,k D F F,k D F I,k G J O,k D F Q,k I S Q,k A I M,k B S L,k D I O,k K K D,k D K R,k E O J,k G E T,k A D S,k E Q O,k G I D,k E S O,k J M J,k E T G,k E D R,k I O B,k I E Q,k D D Q,k G E R,k E O T]),
  ([N B D F,N A B E,N G I O,N D F J],[k A A A,k A A B,k D R B,k E A L,k G J M,k G J O,k A B O,k B S B,k B S L,k A B T,k A R R,k A B L,k G I K]), ([P A B D,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K I B,k K I S,k K J L,k K J T,k K K B,k E A L,k E F I,k E F J,k B Q J,k B A O,k I S M,k I R R,k G K A,k B Q K,k E F D,k E J G,k E K J,k B A M,k B G T,k E J B,k K I T,k I R T,k G A A,k E I K,k B M K,k K J A,k K J D,k J K J,k K K E,k K K F,k A F F,k E K Q,k G K D,k A J E])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D F J,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K K G,k B G A,k D M D,k D R B,k D S K,k E A L,k E F I,k E F K,k G Q Q,k B Q J,k B Q O,k B Q Q,k B Q T,k B R D,k B R K,k G E L,k A S S,k G E M,k B A M,k B O R,k B Q K,k D S I,k E J G,k E J Q,k E K J,k G Q A,k A M K,k B O T,k K I T,k G T O,k I R T,k I S D,k I S S,k D B B,k D B R,k E I S,k A F R,k A L T,k D A Q,k G Q E,k G Q J,k A M F,k G E K,k K J O,k I S Q,k F A E,k J M J,k D Q K,k J K J,k E G G,k F D O,k I F E]), ([N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K K G,k K K I,k B G A,k D S K,k E A L,k E F I,k B Q J,k B A O,k A A Q,k B Q M,k B R M,k A F Q,k A L A,k F M E,k B F T,k A S S,k G E M,k G K A,k I R O,k B Q K,k E F D,k E J G,k E K J,k B A M,k F E M,k A A T,k B R A,k D B Q,k E G T,k K I T,k I R T,k F O I,k B R Q,k B S F,k F K O,k F K F,k A O J,k D B R,k I B J,k D Q J,k E I F,k A O R,k G E K,k F D O,k D A Q,k G L K,k I G O]),
  ([N B D F,N L R S,P F I L,N D M R,N D K L,N A B D],[k A A G,k B R A,k B R B,k G Q M,k I F A,k E B M]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K K J,k B G A,k D R B,k D S K,k E A L,k E F I,k E F K,k B Q J,k B A O,k A G E,k E L G,k F A Q,k F A S,k G L I,k G M B,k A S S,k B O R,k B Q K,k D S I,k E J G,k E K J,k B A M,k B Q M,k B Q O,k B Q Q,k B Q T,k J M J,k B O T,k K I T,k I R T,k F D B,k I S S,k F F A,k E G G,k E I S,k A Q J,k J K J,k D M O,k F D O,k F E J,k K K K,k J B D,k F A A,k G Q A,k D A Q,k D O T,k I R R,k J B B,k E I T,k D R M,k G Q E,k G Q J,k I S Q,k J B I,k D Q K,k I A I,k G F A,k G O Q,k G G D,k E O Q]),
  ([N L R S,N I L Q],[k A A J,k K K L,k E J D,k E K O,k B I T,k B M M,k J I D]), ([P B D J,P A E G,P B D F,N D F J,P D E O,P L O Q,P D E I,N I L Q,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K K M,k B G A,k D S K,k E F I,k E F J,k A F K,k F A O,k F A R,k G L I,k G Q Q,k E K O,k A S S,k I S S,k J K D,k J K Q,k B A M,k J K R,k F D K,k D S J,k D R K,k E G E,k A S R,k G Q E,k G Q J,k I B D,k I S B,k G T O,k I S Q,k D Q K,k D R S,k G F A,k J L I,k G G D,k E Q Q,k E O M,k J D E,k G O G,k I E E]),
  ([N G I O,P L O Q,N A B D,P B D F,N D F J,N D M R,N I L Q,N I L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k B G A,k D L M,k D S K,k E A L,k E F I,k E F J,k B Q O,k B Q Q,k B Q T,k E K O,k I S M,k A S S,k G Q A,k D A Q,k D Q E,k B I O,k J K D,k K K O,k A O T,k B R J,k G E K,k I D I,k D Q J,k D Q K,k G B Q,k I S B,k J K R,k E G E]), ([P G I L,N D M R,N D F J,N A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B G A,k E F I,k A A F,k B Q Q,k G Q Q,k I R R,k E K D,k B A M,k K K M,k B D D,k G B K,k I Q O,k E I Q,k I S S,k K K Q,k I R T,k B J G,k D R O,k E J J,k A S F,k G Q E,k G Q J,k I S Q,k F A F,k E G B,k J K Q]),
  ([P L O Q,P K Q S,N A B D,N D F I,P I L O],[k A A A,k A A L,k A A O,k D L K,k J F I,k I S K,k F B D,k A K R,k A T R,k B R J,k A L D]), ([P G J K,P Q R T,P B D F,P D F M,P J K S,P D G J],[k A A A,k A A B,k A A G,k A A M,k A A O,k D S K,k F Q B,k A S S,k I S A,k J B S,k E F R,k F A L,k J L L]),
  ([P L R S,N G I L,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D M D,k D S K,k E A L,k A A F,k B Q O,k B Q S,k B F T,k A K L,k A S S,k E K D,k G Q A,k B D D,k D A O,k D O S,k D O T,k D Q B,k I Q L,k I R Q,k J G D,k E G Q,k J G T,k I S D,k K K S,k D S B,k E K J,k G R F,k G R S,k G R T,k K K T,k D Q J,k G E K,k G F A,k F A R,k F B D,k F B G,k E D J,k E D K,k J L L,k B M B,k E Q Q,k E K K,k J D F]), ([N F M S,N L O Q,P A D F,P F K M,P B D J,P M Q S,P D E L,P E L O,P E L R,P F J O,P K O R,P O R S],[k A A A,k A A B,k A A G,k A A J,k J D G,k J D J,k E A L,k I E F,k G R M,k I Q J,k G G D,k E G Q,k F B R,k G O I,k E K K,k E O O]),
  ([N L O Q,P E G J,P A E G,N I K Q,P B D J,P O R S,P F J O,P K O R,P B D F,P D F M,P A D F,P F K M,P M Q S,P D E L,P E L O,P E L R],[k A A J,k A A L,k A A M,k A A O,k A D S,k K L B,k E K I,k E K J,k F B A,k E T B,k F A R,k A D R,k E Q Q,k B F A,k J L K,k J L L,k E E A,k E D J,k F E I,k J A M,k G O F,k G E Q,k E O M,k A B S]), ([P L O Q,P B D J,P B D M,P I L O,P M Q S,N J M Q,P E L O,P D E L],[k K I K,k I B F,k F D M]),
  ([N F M S,N L O Q,P A E G,N D F J,P B D J,P M Q S,P D E L,P E L O,P E L R,P K O R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k G R F,k J D J,k D S K,k E A L,k G Q Q,k J D G,k A S S,k I Q J,k B A M,k E G Q,k K L B,k I S D,k G F A,k D Q L]), ([P B D J,P D F M,P K O R,P B D F,N I K Q,P A E G,N D F J,P M Q S,P D E L,P E L R,P B D M,P I L O,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k A L F,k A L G,k D S K,k F B A,k F B F,k F A S,k F B K,k B A M,k A S S,k B G E,k J F L,k E G Q,k A S K,k E K L,k I S D,k G R F,k K L E,k G R T,k E K J,k K L F,k F A L,k B L O,k E G A,k K K T,k D Q J,k G F A,k K L D])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D M R,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k B R O,k K K R,k B G A,k D L M,k D R B,k D S K,k E A L,k A A F,k B Q O,k B Q Q,k B Q S,k D M I,k E K O,k K L A,k B F T,k A S S,k E K D,k G Q A,k I E L,k B M M,k D S E,k B D D,k D A O,k D O S,k D O T,k E I A,k B M O,k I D K,k I Q L,k I Q M,k I R Q,k A S L,k J B M,k B G J,k E G Q,k E I I,k G T M,k I S D,k I S O,k F A J,k E F O,k J B A,k E I O,k K L G,k B R J,k G E K,k G R J,k G S A,k I F G,k D Q J,k D Q L,k E K L,k F Q B,k I S A,k J D G,k E F R,k J F I,k F A L,k E K J,k J L L]), ([N L O Q,N B D J,N A B D,P B D F,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k B R J,k B G A,k D S K,k E A L,k A A F,k B Q S,k B M J,k D S B,k E I Q,k E J M,k E K J,k A M J,k A S S,k E K D,k E K L,k G R F,k B D D,k G R S,k I Q L,k I Q O,k I Q Q,k E G Q,k A L S,k J R T,k I S D,k A M D,k D Q J,k D Q L,k F Q B,k I S A,k J D G,k E F R,k F A L,k J L L]),
  ([N E G J,P L O Q,P D J L,P B D M,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K L,k B G A,k D Q J,k D S K,k E F J,k E K O,k F Q A,k F Q B,k A S S,k J K R,k I S A,k E G E,k E F R,k I S B,k B L J,k D Q K,k F D K,k I D I]), ([N B D J,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B R J,k B R K,k K L J,k D L M,k D S K,k E A L,k E F I,k E F J,k A A Q,k B Q O,k B J K,k G Q Q,k A T Q,k A S S,k I S S,k B K S,k G Q A,k B A M,k I S J,k B R R,k B G D,k E G Q,k I A E,k I S D,k A F R,k A M E,k A M F,k A G A,k K L K,k B R E,k F E E,k G E K,k J R T,k D A Q,k G Q F,k G Q K,k I R T,k I S Q,k F A F,k B J G,k E D M,k E J J,k J K Q]),
  ([N I L Q,P L O Q,N E G I,P B D F,N D F J,P D E O,P B D J,P D E I,N G J K],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K K M,k B E T,k E D D,k E D E,k E D F,k F A R,k E K O,k I S S,k B L D,k J K R,k D R K,k G Q E,k G Q J,k I S Q,k F A I,k E D M,k J K Q,k K K O,k E J J,k D A Q,k J A S]), ([P L O Q,N G J K,P B D F,N D F J,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k K K L,k K L L,k B G A,k D M D,k E A L,k B Q O,k B Q Q,k B Q T,k B F T,k A K L,k G Q A,k D O S,k K L M,k I R Q,k B I J,k I R R,k I R T,k D O T,k D Q E,k J F I,k K K S,k F B B,k J I A,k J G A,k E K L]),
  ([N L O Q,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L I,k K L J,k B G A,k E A L,k A A F,k B Q O,k B Q S,k D S B,k E I Q,k F A Q,k G L I,k B F T,k E K D,k G Q A,k E J S,k B D D,k D O S,k G R S,k I Q O,k I Q M,k I R Q,k A L Q,k F A J,k D A O,k K L A,k E I I,k A L J,k J A T,k J B A,k D S E,k F A T,k E I A,k E I O,k E F O,k J B M,k K L G]), ([N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L L,k K L Q,k B G A,k D S K,k E A L,k E F J,k B Q O,k B Q Q,k E K O,k F A R,k K L O,k A S S,k G Q A,k J K R,k F G F,k I S A,k E G E,k J F I,k I S B,k D O T,k D Q K,k I R R,k I S Q,k D R K,k G Q E]),
  ([N K M S,N E G O,N D F K,N F K L,N I L R,N I L Q,P L O R],[k A A G,k A A I,k A A J,k A A O,k K K L,k D L Q,k D L R,k E K O,k J K Q,k J K R,k E J J,k D R K,k B J G,k G Q J,k I R T,k D E G,k A R R]), ([P G I L,P L O Q,P A B D,P B D F,P F K M,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E K Q,k D K S,k D S K,k E F I,k E F J,k A T F,k G B J,k A F G,k A M O,k E L G,k I R R,k A S S,k I S S,k I S E,k A M M,k A G D,k K K M,k G Q G,k G Q K,k D F S,k G B K,k A R F,k D E L,k A J E,k I G O,k D E B,k G Q I,k A S B,k D Q O,k K L S,k E L M,k G B Q,k I F R,k J D A,k A M B,k E L E,k E L A,k A G B,k J E M,k D F M,k D F R,k I R T,k J S B,k E J G,k J M G]),
  ([P L Q R,P L O Q,N D F J,P B D F],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k D L M,k E A L,k E F J,k E F K,k A M O,k G Q Q,k E K O,k B L A,k A M M,k B A M,k G A S,k J K R,k F R G,k K L T,k D E L,k I F R,k J D A,k J F I,k A J S,k E L E,k E L A,k D O T,k J E M,k A J G,k G Q A,k J M G,k D E E,k E F D,k I K J]), ([P K M S,P L O Q,N J M Q,P I L Q,P A B D,P B D F,P F K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B B R,k D D M,k E A L,k B K A,k E Q T,k B B Q,k B J T,k A E B,k E L A,k G B B,k G T T,k J F J,k D A B]),
  ([N I L O,N K M S,P B D F,P I L Q,N D F J,N G I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k D B R,k D K A,k D O T,k E B G,k E B J,k D K S,k D L M,k E A L,k E F I,k G Q Q,k E K O,k E L G,k I S M,k G F B,k G J J,k G Q A,k J K Q,k J M B,k B A M,k A G D,k J K D,k D E E,k E F F,k E K Q,k D F S,k G T J,k G T T,k A D S,k E L A,k E S K,k J D D,k J D K,k I M L,k E F R,k I B B]), ([P E G L,N F M T,P F J Q,P I L R,N K Q S,P K O R,N L O R,N E J K,N J K R,P L O Q,N E M Q],[k A A A,k A A G,k A A O,k K K L,k I M K,k I L O,k E A Q,k E F A,k E E Q,k I R O,k J M A,k J G K,k J E F]),
  ([P L O Q,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k K M A,k B G A,k D K S,k D L M,k D M D,k D R B,k D S K,k E A L,k E F I,k E F J,k A F G,k G Q Q,k E K O,k A A S,k E L G,k B F T,k E G E,k I S M,k A S S,k I R O,k I S S,k B K S,k B A M,k K B I,k E O D,k B K I,k I S O,k E K Q,k K L T,k A I F,k B G O,k E F O,k E F Q,k G Q G,k E B K,k B I J,k K M B,k I R T,k K M D,k B G J,k I S K,k J F I,k J F J,k I S Q,k A Q L,k D J F,k A M T,k B A T,k I A B,k I S A,k A R A,k D E F,k A M L,k A F R,k E L A,k E L B,k D K I,k D E I,k E Q D,k A J M,k J D B,k J D I,k A F T,k J F S,k D F L,k E K L,k B L T,k J K I,k J D D,k E L S,k A K A,k I B B,k K M E,k B T A,k F F R,k D O S,k D Q E,k I D B,k J I A]), ([N E G I,N F M S,N G I L,N B D J,N D F K,P Q R T,N F M T,P F J K,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k A R Q,k A L B,k D O R,k B G A,k D S K,k A A F,k B A O,k J D A,k B Q L,k A R O,k A S T,k B F T,k E K D,k A T S,k D E F,k D O S,k B D D,k I S L,k I R Q,k J B R,k I Q M,k D Q D,k E I I,k I S O,k E F O,k J D J,k D F G,k G R L,k K L L,k D R O,k I R T,k D Q E,k J G E,k J G Q,k J I A,k J B S,k J E A,k B E A,k J D B,k A M B,k J J B,k E D J,k E L F,k D Q G,k J D K,k D F L,k G T I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P K O R,P F K Q,P D E F,P G L O,P E G L,P A B D,P B D M,P O R S,N F M S,N K M Q],[k J D J,k J K I,k I I O,k E L S,k I A R]), ([P D F M,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k A L G,k A F R,k K L R,k K M F,k B G A,k D L M,k E A L,k E F K,k A A F,k A F F,k A F G,k B A M,k E K S,k E K T,k E L A,k E L B,k E L G,k B M J,k E A B,k E E M,k E I Q,k E K J,k B F T,k I S M,k E K D,k F D S,k E K Q,k I Q L,k E A I,k E K L,k I Q O,k E L Q,k E G Q,k E M A,k K M G,k G S K,k G J T,k G Q A,k A F I,k D E D,k D F L,k A Q E,k I I K,k B B L,k J D F,k J D G,k B B K,k D G D,k E L D,k G T K,k K M I,k E F O,k I S O,k E I I,k J K L,k G S B,k E F A,k D J T,k I M Q,k J A D,k G J J,k A O T,k I B E]),
  ([P K M S,N E G I,P Q R T,N D F M,P F J K,N G I L,P A B D,P B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D O R,k B G A,k A M O,k I F R,k J B Q,k I A B,k A S T,k B F T,k A M M,k E L E,k E K R,k E F R,k G B Q,k D O S,k E L M,k J E M,k J E O,k A M B,k G B G,k A G B,k J I Q,k D F L,k D Q G,k G T I]), ([N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k K M F,k K M J,k B G A,k D K S,k D L M,k D R B,k D S K,k E A L,k A A F,k A F G,k A M O,k E L G,k B M J,k E E M,k E I Q,k E K J,k A L O,k I A B,k B F T,k A S S,k E K D,k G T L,k A G D,k E K L,k E F R,k B D D,k I A L,k A R I,k I Q O,k D E M,k A J G,k I I S,k I I T,k D E D,k D E F,k G Q A,k G Q S,k G R R,k D O S,k K M K,k D R O,k J L L,k I A A,k D G A,k J G I,k J G Q,k E R S,k G D A,k G Q T,k D D G,k B T O,k A D T]),
  ([N E G I,N D F G,N F J K,P B D J,N F M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B G A,k A Q A,k I O I,k A A F,k E L G,k F A R,k B F T,k D O T,k E K D,k B Q S,k B R A,k D M M,k D O S,k B D D,k I R Q,k J B A,k I Q M,k E I O,k E I I,k F B F,k F A T,k J F L,k I O L,k E K L,k D Q E,k I T E,k J G Q,k J I A,k E T T,k G R E,k K K S,k D S B]), ([P G I K,P O R S,N D F G,N E F G,N F J K,P E G I,P B D M,P B D J,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k B D K,k D B L,k D T D,k I O I,k A A F,k A M O,k E L G,k F A O,k F A R,k E K O,k E K D,k B Q O,k B Q S,k J K Q,k F B I,k F F R,k F G A,k F G B,k F G D,k E B G,k E G I,k E I D,k E I G,k J G Q,k E I I,k E I O,k J F K,k F D G,k F B Q,k F A T,k F B F,k E E M,k G S L,k I O O,k I S T,k I O M,k E B R,k A K J,k B T E,k D L J,k A K Q,k A D L,k B E O,k B R G,k G G E,k J G F,k E O M,k D S E,k G O E,k I E D]),
  ([P J K O,N D M O,N F K L,P F G K,P D E F,P E F J,P O R S,P M O R,P B D J],[k A A J,k A A L,k A M R,k F A T,k G M O,k A O A,k D T S,k E E G,k E O L,k G S J,k I O S,k D A M,k G G F]), ([P O R S,P D F J,P B D J,N D F G,N E F G,N F J K,N F K L,P D E F,P E G I,P B D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M O,k D B L,k D O D,k D T D,k E A L,k I O I,k A A F,k A L A,k A M I,k A M O,k E L G,k F A O,k F A R,k E K O,k E K D,k A K G,k B Q O,k B Q S,k J K Q,k F B I,k F F R,k E B G,k E G I,k F D G,k G S L,k K M Q,k E B R,k D T I,k D T J,k I O O,k J K I,k B L T,k F B K,k F B F,k E G K,k J F J,k I S T,k E E M,k E K J,k I O M,k A K J,k B T E,k D L J,k A K Q,k A D L,k B E O,k B R G,k G G E,k E O M,k G O B,k G O E,k E B A,k J L L,k E R S,k J G F,k J G I,k D S E,k I E D]),
  ([P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M L,k E A L,k E F G,k E F I,k E F J,k A F F,k A F G,k A M O,k E K O,k A F Q,k A L A,k F A A,k E T S,k F D R,k A L E,k A G I,k E L G,k F A O,k F A Q,k F A R,k F A D,k D B L,k I O I,k B Q O,k B Q T,k E J S,k J K R,k F A J,k F B M,k E B K,k K M M,k F F R,k K M R,k D S J,k E F F,k E J J,k E K L,k F G E,k J F O,k J K D,k B E G,k E B J,k D L I,k J L I,k J M B,k F B Q,k F B F,k I T A,k I T B,k I T E,k E F A,k A K K,k B T F,k J G F,k A K S,k A D L,k I E B,k B R I,k G G E,k G O D,k E O M]), ([P B D J,P E O R,N G I O,P G O Q,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k D S K,k E A L,k E F I,k E F J,k B M J,k A G E,k A M O,k E L G,k F A O,k F A R,k G L I,k G M D,k E K O,k F D B,k B Q M,k B Q T,k B R A,k B R B,k J K D,k J K R,k F E M,k F J T,k G Q M,k F B J,k F D K,k E B K,k J F J,k I B J,k I B L,k B E G,k E B J,k D A K,k D M O,k D M K,k J L I,k G E E,k G F F,k I B I,k F B Q,k A D B,k B F Q,k E O M,k E F A,k G O D,k J G F,k I E B]),
  ([P D F G,N E F G,N I L O,N B D J,P I L Q,N D M Q,P G O Q,P D G I],[k A A A,k A A B,k I B J,k A K B,k D S K,k D G K,k I B L,k G J S,k D M O]), ([N D M S,N A D F,N D F I,N D M Q,P I L Q,P D I L,N B E G,N E F J,P G O R,P I O R,P E G L,P D F J,P J R S],[k A A I,k B T G,k I F T,k I M A,k I M B,k I M D,k B F M,k B R T,k D E G,k J A R,k G E G,k I A T,k D I J]),
  ([P D E F,N B E G,N I L O,P I L Q,P A B D,P M S T,N D M Q,P G O R,P I O R,P A D K,P D F K,P B G I,N K M R,N J K R,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k B I I,k A D Q,k B G G,k D L A,k D R F,k E A Q,k J F M,k B G A,k A F I,k B F S,k I D F,k I R R,k E K O,k I R T,k E I A,k A G D,k F E M,k G J O,k E G E,k D F L,k B E G,k D F S,k I B Q,k K O A,k D I G,k D E R,k I R J,k I T B,k E Q K,k F F A,k I B O,k A Q J,k D G Q,k E F R,k D M O,k E T K,k I B L,k K O B,k E M D,k G L K,k I K F,k I K G,k B R T,k D I J,k G E G]), ([N G I L,N D M Q,P F O R,N I L O,N E M Q,P G O R,P I O R,P D F K,N B D J,P A D J,N K M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k B E J,k D K A,k D O T,k E B J,k A B B,k E A L,k E F I,k E F J,k B F S,k A E E,k A M O,k E Q S,k E K O,k B E G,k A B D,k G J J,k G J T,k G K A,k J L I,k J M B,k J K R,k D I T,k E R S,k E R G,k E B K,k K O D,k D D Q,k D D R,k D E A,k F S O,k I G Q,k I L G,k I L I,k I L K,k E Q E,k B F Q,k B S F,k D J E,k E F A,k G E F,k J G F,k I A T,k I M J]),
  ([P D F J,P E I L,N B D J,P I O Q,N D M Q,N D F G,P A D J,P G O R,P G I L,N E F J,P J L Q],[k A A B,k A A G,k A A M,k A A O,k I B Q,k D O D,k I R R,k I R T,k D O F,k I G M,k E Q K,k B I K,k A R S,k D I E,k E R I,k A R R,k G E D,k G K I,k B S B]), ([P A D J,N K M S,P G O R,P F O R,N I L O,P I O R,N B D J,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k A B B,k B G A,k D S K,k E A L,k E F I,k E F J,k B F S,k B J G,k B M J,k A E E,k E Q R,k G G M,k G I E,k E K O,k A B D,k A S S,k G K A,k I R T,k I S S,k E S F,k J K D,k J K R,k A F L,k D F F,k E S K,k E T F,k E G E,k D F M,k I L R,k K O E,k I S B,k G Q M,k I D D,k I G T,k I O I,k D E R,k D R K,k D D Q,k I R J,k F F A,k K O F,k D F A,k K K F,k I S Q,k D Q K,k K J B,k A Q R,k E O T,k E M S,k A D G,k D I O,k I B D])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D F J,P G I L,N D M Q,P J L Q,P G O Q,P F G O,P M Q R,P A B E,N G I O,P D G I,P F K M,P L O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k K M S,k I B J,k G Q F,k I D D,k D L M,k E A L,k E F I,k A A Q,k E K O,k D E O,k I S Q,k K K M,k G J O,k I S S,k G D J,k I S B,k F O T,k B S L,k D F F,k D K J,k D Q K,k B J A,k G E T,k K J B,k D K G,k G I D,k A Q S,k E T F,k E M S,k I L E,k D I O,k D D Q,k I B D,k E O T,k G E R]), ([P G I L,N D F G,N G I O,P M Q R,P G O Q,P A B E,P J L Q,N D M Q,P D G I,P F K M,P L O Q],[k A A B,k A A G,k A A I,k A A J,k A A M,k K K L,k K M S,k I O I,k E K O,k D E R,k K O I,k E Q K,k G Q R,k I B Q,k G E D,k F J M,k D I E,k I L I,k I G M,k D D Q,k F F A]),
  ([P D F G,N D M Q,N A D J,N I L O,N B F G,N L Q R,P G O Q,N D K L,P D G I],[k A A A,k A A B,k A A G,k I B J,k A K B,k D S K,k G Q M,k B S F,k E B K,k G F K,k I B L,k D J E]), ([N F J K,N D M Q,N F K L,P A B D,P F G O,P G O R,N K M S,P M Q R,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k I T B,k D O D,k D T D,k E A L,k I O I,k B F S,k A M O,k E K O,k D K A,k E B J,k I B J,k I Q T,k F R S,k G J J,k J L I,k J M B,k D E Q,k F R G,k I R E,k I B B,k I G B,k I T R,k I G Q,k E M D,k D D Q,k G L J,k I A R,k D G T]),
  ([N G I L,P F K M,N I L O,N A D J,P A B D,N D M Q,P G O R,P I O R,P F J K,P D F K,P F G O,P M Q R,N K M S,N B D J],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k B E J,k D K A,k D O T,k E B J,k B G A,k D D M,k D R B,k E A L,k E F I,k E F J,k B F S,k A M O,k E K O,k B E G,k B D L,k A E B,k G F Q,k G J J,k G J O,k G J T,k J L I,k J M B,k J K R,k D A B,k D A T,k A D F,k A J Q,k A D M,k I B O,k F M L,k E B K,k E D O,k F J M,k E F R,k B G G,k I B Q,k I L I,k F O K,k E I A,k B S R,k F F A,k A Q J,k D G Q,k D M O,k I B L,k K O B,k E M D,k G L K,k I K F,k I K G,k B R T,k D I J,k G E G]), ([N D M Q,N A D J,N I L O,N B D J,P G O R,P I O R,N K M S,P L O S,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k B G A,k E A L,k E F I,k E F J,k B F S,k B J G,k B M J,k I D F,k E K O,k G K A,k I R T,k I D J,k I S S,k J K D,k J K R,k A F L,k D F F,k E G E,k D F M,k K O K,k B R A,k D E R,k I R J,k K O L,k K O M,k I D D,k K O J,k D R K,k K K F,k G Q R,k I B Q,k F J M,k I L I,k B R Q,k F D S,k D O F,k I G M,k I D I,k A J I,k G K I,k I B A,k B S B]),
  ([P G I L,N B F J,N A D M,P F K M,P L O Q,N A B E,N G I O,N B D M,N L Q R,N E K L],[k A A A,k A A B,k A A G,k A A O,k K M S,k B G A,k D S K,k E F I,k I G T,k I R R,k K K F,k E G E,k A S S,k I S S,k B R Q,k D R K,k I S B,k G L K,k I G O,k A R S,k D A Q,k A R R,k B S B,k G K R,k G L A,k F M M,k G G L,k D Q K,k G E Q]), ([P F J K,N A B E,P G O R,N B D J,N I L O,N G I O,N L Q R,P D M Q,P L O R],[k A A A,k A A B,k A A M,k A A O,k K K L,k K M S,k B M G,k E A L,k E F I,k B A O,k I S M,k E K M,k K K F,k B A M,k J K D,k G Q R,k E S K,k F D K,k F J M,k G L R,k I L R,k K O Q,k D B R,k D O T,k E B J,k G E O,k G J T,k J M B,k G L O,k B R T,k F M L,k I M L]),
  ([P M Q R,P E F J,N A B E,N A D J,N I L O,P G O Q,P I L Q,P F G L,P B E J,P D M Q],[k A A B,k A A J,k A A L,k A A M,k K K L,k A M O,k E K O,k F D K,k F R S,k G L O,k I G Q,k B R Q,k K F G,k G L J]), ([N A B E,N A D J,P G O R,N I L O,P D M Q,N B D J,N L Q R,N G I O,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A O,k B E G,k K O R,k E A L,k B F S,k D O D,k I O I,k G F R,k G K A,k D B R,k D O T,k E B K,k D B G,k G E O,k G J T,k K O S,k B R T,k J A E,k A Q G,k B S F,k G I J,k A B I]),
  ([N M Q R,P D E J,P A B E,P F G L,N A D J,P G O R,P L O R],[k A A A,k A A B,k A A M,k A A O,k E F I,k J A E,k J K D,k F I A,k I S M,k I G Q,k D O D,k D G K,k G F G]), ([N F J K,N J M S,N I J M,P I L Q,N E M Q,N A D J,N B E F,N B F G,P F G L,N J K R,P I O R,P G O R],[k A A A,k D S O,k I T A,k I T E,k I T B,k B F M,k D G M,k B S F,k J F L,k I L K,k G F K,k D J E]),
  ([N G I L,N A D J,N I L O,N B F G,P I O R,P G O R,P A B E,P D M Q,P L O R,N K M S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B E J,k D K A,k E B J,k D D M,k D R B,k E A L,k E F I,k E F J,k A A Q,k A M O,k E K O,k B E G,k G F J,k G J J,k J L I,k J M B,k J K R,k D I T,k D I J,k A D F,k A J Q,k E B K,k K Q A,k I K K,k E L R,k E S K,k F J M,k F R S,k G L S,k G G J,k I K S,k G J Q,k F I R,k G G K,k D I M,k F I J,k K Q B,k F F A,k G G R,k B S S,k A E R,k I L K,k D B K]), ([P E F G,N A D F,N G I O,P M Q R,P G I K,P L O Q,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K K L,k B D K,k E F I,k I G T,k I O I,k E K O,k A S T,k F J E,k I L R,k F T F,k G K E,k F J M,k D K I,k B S L,k G Q R,k G E T]),
  ([N K M S,N I L O,P L O R,P I O R,P G O R,N B D J,P L O S,P F O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k K M S,k K O G,k B G A,k D S K,k E A L,k E F I,k E F J,k B J G,k B M J,k E K O,k D F J,k K O O,k A S S,k G K A,k B G S,k I R T,k I S S,k J K R,k B E D,k E G E,k K O T,k B F D,k I S B,k K Q D,k B D R,k I O I,k B A O,k I S M,k B A M,k J K D,k E S K,k A D S,k K J S,k K Q E,k D I E,k D D Q,k I G O,k F F A,k E M M,k G G O,k I G M,k G J Q,k I S Q,k B S L,k D K J,k G F D]), ([P F J K,N I L O,P D G I,N F K L,N G I O,P K M S],[k A A A,k A A B,k A A M,k K M S,k D M D,k E A L,k B A O,k F M F,k D F F,k A L R,k B A M,k G J O,k F Q B,k E Q M,k B S L,k D K I,k G E T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F G O,N B E G,N A D J,P E F J,N E F G],[k A Q I,k D G K,k A Q G,k G F G,k B R T]), ([N I L O,P G O R,N B D J,P L O R,P I O R,P F O R,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k E I S,k E A L,k E F I,k B F S,k B J G,k B M J,k A M O,k E K O,k K Q F,k G K A,k I R T,k I S S,k B K A,k E Q T,k A F L,k B E G,k B J T,k D F M,k D I T,k K Q G,k D O D,k I O I,k D K A,k D O T,k G J J,k G J T,k A D F,k F I D,k I G Q,k B S R,k K Q I,k F F G,k J A E,k I R E,k F R S]),
  ([N E F G,P I K Q,P I L O,P L O Q,P G O R,N A D J,P E F J,N B E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q I,k B G A,k D S K,k E A L,k D D Q,k A M O,k I R Q,k I S K,k E K O,k J A E,k B F T,k D E S,k F R S,k D B Q,k J F J,k F E O,k G G S,k D M M,k E S K,k I B K]), ([N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K K L,k K M S,k B G A,k E A L,k B Q G,k D S J,k E A K,k E F F,k E J J,k E J R,k E K L,k E K O,k B F T,k I R O,k B Q E,k B F S,k B J G,k G B F,k B M J,k I R T,k K M T,k G K A,k K Q J,k B E I,k B G J,k J F I,k J F S,k B D S,k I S Q,k A M T,k F R G,k D I S,k D F A,k E S D,k J G A,k F O E,k G F R,k I R Q,k B A T,k D J T,k D O S,k D O D,k G J J,k G J T,k F J B,k K Q K,k A S J,k I K T,k I G Q,k J F D,k D B G]),
  ([P G O R,P I L O,N A D J,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k B G A,k D S K,k E A L,k A Q B,k F T B,k A A F,k A M O,k E K O,k F T J,k B F T,k A S S,k F E M,k F S O,k F S R,k G F R,k E K D,k A T I,k D E R,k B D S,k B Q M,k D D T,k J I I,k A E Q,k F Q K,k J F E,k G O T,k D B F,k E L G,k B F M,k B M D,k A E O,k B J J,k A J Q,k A T L,k G K A,k B F O,k E K G,k F K M,k B F F,k J F F,k B S F,k A F D,k B E R,k D B I,k B L T,k G F K,k A E M,k J G I,k F L D,k F K T,k D J D,k D B O,k F K R,k B F R,k B F G,k F R O,k F R D,k I J F,k I J A,k F I R,k F I A,k F I D,k J K I,k E I G,k F I O,k F K F,k E D S,k J E R,k F J M,k E K J,k I L J,k J L L,k E B A]), ([P D E J,P E J K,P F G K,P E F G,P Q R T,P M Q R,P E J M,P J M S],[k A A A,k A A M,k B O K,k A J R,k F I R,k F I D,k F J O,k B O L,k J L L,k I L F,k E F R,k E E L,k F I I]),
  ([N D E J,P B F J,P J M S,P G L O,N J M O,N F I L],[k A A A,k A A B,k A A G,k A A I,k K M S,k D S K,k E A L,k G J I,k G O T,k B S G,k D E Q,k E O F,k I O T]), ([P D E J,P J M S,P E F G,P F G K,P M Q R,P E J M,N L O Q,P J O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k K Q L,k E Q F,k F I R,k E A L,k E A B,k E K J,k F J A,k F E M,k B O K,k K Q O,k I J O,k B S T,k B O L,k E E G,k I J A,k E K K,k F R A]),
  ([P I O R,P M Q R,P F G K,P E F G,P E J M,P I L O,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k B G A,k D S K,k E A L,k A Q B,k B M S,k A M O,k E K O,k B F T,k F S O,k F S Q,k F T K,k G A O,k F R S,k J G I,k B G Q,k B A A,k B A F,k J F J,k D F D,k E E M,k K Q R,k G J J,k K Q Q,k D J T,k D J K,k F S S,k F M F,k J G Q]), ([N D E J,P M Q R,P G L O,P E F G,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k B G A,k D L F,k D S K,k E A L,k A Q B,k A F K,k D E J,k B M S,k E K O,k B F T,k A S D,k A S S,k G J J,k G O T,k G K A,k F Q L,k G A O,k A Q K,k F T F,k B S K,k D J T,k D E Q,k D D E,k D K I,k A B Q,k F S T,k I J S,k I O T,k I Q E,k A D A,k G E R,k E I I,k A S O,k E T E,k F J J,k A S Q,k G I A,k G I B,k E Q G,k D J K,k I A J,k G Q R,k D L D,k G E T,k G A D,k G I D,k D F G]),
  ([P M Q R,P I L O,P E F G,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K Q L,k K Q M,k B G A,k D S K,k E A L,k A Q B,k F T B,k B M S,k A M O,k E K O,k B F T,k F E M,k F S O,k G F R,k F R O,k F R S,k B D S,k B Q M,k D B J,k J F J,k D B F,k E L G,k I J E,k E E M,k G K A,k K Q S,k K Q T,k A J Q,k F J J,k F J M,k I J Q,k I J S,k E B R,k B S E,k I L L,k G F K,k D J G]), ([N F G L,P D E J,P E F G,N M Q R,N K Q R,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k E F R,k B G A,k D S K,k E A L,k A T E,k A T F,k A A F,k B D G,k D J O,k B F T,k E S R,k F E M,k F S O,k G F R,k D E S,k E K D,k E A I,k B D S,k B Q M,k E G K,k D B F,k E L G,k B B E,k K B I,k G K A,k B A T,k B S E,k A B I,k G F K,k A I I,k F L S,k B J E,k D J J,k B A G,k E B Q,k I I F,k E M T,k F I L,k F I O,k D I M,k I O S,k F I A,k E E G,k J K I,k F I F,k D T I]),
  ([P D E J,N M Q R,P E F G,N K Q R,N A D J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K K L,k K R B,k E A L,k E F K,k I G Q,k J A D,k F S O,k A S G,k F I A,k E F A,k E G K,k J K G,k F I O]), ([P I L O,P E F G,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k K R A,k B G A,k E A L,k F T B,k A A F,k A M O,k B D G,k B F T,k F S O,k F S R,k E K D,k B D F,k E A I,k E G K,k J I I,k F Q K,k D F K,k F Q R,k B B E,k K B I,k B L J,k A L I,k K R D,k A D M,k G J J,k G O T,k A I L,k D J T,k B T E,k D K M,k F S S,k I O T,k E I B,k F R O]),
  ([N B G I,P E F G,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K L,k K M S,k K Q L,k D K A,k D J S,k B G A,k E F G,k E F I,k E I Q,k E K O,k F T A,k I G T,k I O I,k I G K,k B G R,k G A R,k I L R,k I S M,k E G B,k E I D,k F T Q,k F J M,k D F A,k G Q R]), ([P E F G,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q L,k K R E,k E A L,k E F I,k E I Q,k K R F,k G F R,k G J J,k A J O,k F J E,k I G T,k B E J,k E B G,k B E G,k J K Q,k D B G,k F I D,k I G Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N A B E,P Q R T,N M S T,P D F I,P I L M,N J M Q,N F J M,N I L O,N B D K,N D K L,N B D J,N E I O,N E F G],[k A A A,k A A B,k B S B,k B R Q,k D S K,k G K M,k G J S,k D M O,k F L Q,k I R G,k J M T,k D R K]), ([N I L O,P F G L,P E F J,N J M Q,N A D J,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K Q L,k D A E,k K R G,k D R B,k E A L,k E F I,k A A F,k E I Q,k A M M,k D D Q,k I S E,k A J D,k F F A,k A J B,k I O I,k A D M,k B E F,k D B R,k D O T,k E B E,k E B G,k E B J,k E B R,k F S G,k J K Q,k J K T,k B K A,k F A R,k F Q T,k B J T,k G E M,k G J T,k B O L,k F F G,k E L M,k K Q I,k I R D,k I R I,k I R E,k E E T,k B T I,k E F D,k E F E,k A I S,k F G S,k K R I,k G F G,k G F J,k D G M,k D I J,k F E S,k F G Q,k F G R,k J M T,k D T B]),
  ([N F J M,P I L O,N J M Q,N J M O,P F G L],[k A A A,k A A B,k A A G,k A A J,k I O T,k E A L,k E E M,k I O J,k J F J]), ([P A D M,P J K O,P D E F,P E F K,P M Q R],[k A A J,k A A L,k K K L,k K Q L,k B M S,k E K O,k E S J,k E S K,k G S J,k I D G,k D T S]),
  ([P J K O,P A B E,P F G L,P D E J,P E J M,N F J O,P D E F,P E F K,P M Q R],[k A A A,k A A B,k A A J,k K K L,k K Q L,k K R L,k E F K,k D T O,k G G K,k D I M,k A S I,k F I F,k F I S,k F J A,k J K L,k I T I,k E F A]), ([P A B E,P F G L,P M Q R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k G F G,k K R G,k D S K,k E A L,k B M S,k A M O,k B J K,k F Q M,k E K O,k D F J,k D I B,k D D Q,k F R O,k F R S,k F O M,k A J D,k F F A,k F F B,k K R J,k I Q L,k B A J,k K R K,k E G Q,k D G T,k A R B,k F F J,k K R M,k I O M,k I O O,k E E M,k D G L,k J F J,k F E O]),
  ([N J K O,P B D M,N D M Q,P D E F,N J M Q,P I L O,N K M Q,N L O R,N F J K,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K L,k K M S,k D T I,k I O O,k I O M,k D S L,k E A M,k B G A,k I O I,k D E S,k B F O,k D Q O,k E E M,k E E Q,k B F T,k E F A,k A R Q,k J F I,k J F J,k J F K,k F E O,k F F R,k D M M,k D M R,k B Q O,k F L I,k I B K,k J L K,k J G T,k E M D,k I G A]), ([N D M S,P F G L,N F J O,N K O Q,P D J O],[k A A A,k A A B,k A A J,k K K L,k K Q L,k E F K,k D T O,k I G E,k I G D,k I T I,k J K L,k E F A]),
  ([P F G L,P M Q R,P E F J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k K R G,k K R O,k B G A,k D S K,k E A L,k E F K,k B M S,k A M O,k B J K,k F Q M,k E K O,k D F J,k D D Q,k B R Q,k B F T,k F R O,k F R S,k F O M,k F F A,k F F B,k G J K,k K R J,k I Q L,k I O I,k B A J,k A D M,k K R K,k B G J,k E G Q,k A T J,k F D T,k G L J,k F E A,k J J Q,k F D G,k F D K,k I A Q,k K R Q,k A M R,k I D G,k K M Q,k E E G,k E I I,k E K A,k K R R,k G J S,k G S S,k D M M,k B R A,k G T A,k E M D,k B T G,k J J S,k J J T,k J L M,k I T O,k E B O]), ([P F J M,P J K O,P E F J,P D E F,P F G K,P M O R,P A E F,P D M S,N I J M,P B E F],[k A A L,k K Q L,k F F G,k G G F,k G L J,k E G O,k E O L,k E M D,k G M O,k G E J]),
  ([P J K O,P D M S,N J M Q,P E F J,P D E F,P F G K,P M O R,P A E F,N E F I,N I J M,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k K Q L,k K R T,k B G A,k B M T,k F R D,k B F T,k B K J,k D M M,k I O R,k I Q A,k E B R,k B I D,k I R I,k B I B,k D M T]), ([N E G I,P I O R,P Q R T,P D F G,N F J M,N G I Q,N I M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K Q L,k D Q G,k D Q D,k B G A,k F K K,k B F T,k J J F,k D O S,k F Q T,k F K F,k J G Q]),
  ([N F J M,P I O Q,P B E G,P D F G,N I M O,N E F I,N J M Q,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k K Q L,k D M S,k I R I,k B G A,k E A L,k I R B,k A M O,k B A O,k A T T,k D M T,k B F T,k J G I,k K S B,k D M M,k G J T,k I R F,k F A R,k F B Q,k J I A,k J L L,k F B D,k D T K]), ([P I O Q,P D F I,N E F I,P M Q R,P E F J,P B E F,P D E F,P B E G,P D F G,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k E A L,k B M S,k A M O,k B Q L,k F J T,k F K D,k F R T,k J I J,k K S D,k F D T,k G L J,k J G I,k F D K,k D M T,k I B M]),
  ([P M Q R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K R G,k K R S,k B G A,k D S K,k E A L,k B M S,k A M O,k E K O,k D D Q,k A T E,k A T F,k D A J,k D E Q,k D G J,k K D I,k B F T,k G F R,k B O D,k F R S,k F F A,k D E S,k G F O,k F J T,k B D S,k D M O,k D B F,k J F J,k E K J,k K S E,k E B R,k G S R,k I O L,k A O Q,k K S A]), ([P B D M,P G L O,P F G L,P D E F,N F J K,N J Q R,N J M S,P A B D,P D O Q,P L R S,N F J O,P J K O,P M Q S],[k A A B,k A A G,k A A J,k A A L,k K M S,k E L S,k D T F,k I O I,k D T O,k A M R,k E L I,k I D G,k J K L,k K R R,k E M E,k E M D,k K A E,k J J S,k E B O,k J L M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N B D M,N E F I,N M Q R,N G I L,P E F J,P F J M],[k A A A,k A A B,k A A O,k G L J,k K B I,k E A L,k D G L,k E G K,k J A G,k G L S,k D K D]), ([P F J M,P D E F,N M Q R,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K B I,k F F D,k F F F,k F F G,k J T T,k B G A,k E A L,k E F I,k E F K,k F F A,k E G K,k J J L,k E J O,k B K L,k B F T,k I O I,k B G B,k F J T,k B L J,k B D D,k D M M,k B D S,k K S I,k B R A,k D E Q,k D T K,k I Q L,k I S I,k E L Q,k J A D,k A M T,k E G Q,k J K D,k G S I,k E F A,k A O F,k E B G,k J K G,k E L S,k K R Q,k I D G,k K S G,k E E G,k B F B]),
  ([N G L O,P J K O,P B D M,N I M Q,N E F I,P D M Q,N I O R,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K K L,k K Q L,k B E F,k E A L,k E F J,k E F K,k A Q B,k E E M,k E K O,k F R D,k D D A,k D M K,k B K S,k F D K,k B K T,k F A T,k J A D,k E B G,k G E M,k E F A,k I S K,k E L S,k D M R,k J I E]), ([P A B D,N I O R,P E F J,N A D J,P G L O,P D J O,P B D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K R G,k K S F,k E A L,k A A F,k E L G,k D D Q,k E K D,k K S J,k E L Q,k A O A,k I O R,k I O T,k D Q E,k K D I,k G J T]),
  ([N B D J,N A B D,N G I L,N E F I,N M Q R,P E F J],[k A A A,k A A B,k A A O,k G E J,k E A L,k D A L,k G E M,k J A G,k D B T]), ([P J K O,N E F I,P E F J,N A D J,P B D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K Q L,k K S F,k B G A,k A A F,k D D R,k A M R,k A M O,k F R D,k D O O,k B F T,k E K D,k F F A,k K S J,k A Q Q,k D M M,k I O I,k D T M,k J A I,k A T A,k J A F,k A O E,k B J E,k B I B,k A O D,k D O A,k B A G,k K S K,k K S L,k K S M,k F A T,k F B I,k E E G,k I O S]),
  ([P B D J,P K O R,P J M Q],[k A A L,k A A M,k K Q L,k A M O,k F A O,k F B K,k J K I]), ([N E F I,P B D M,P E F J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K K L,k K Q L,k K S F,k K S O,k B G A,k E A L,k E F K,k D D R,k A M O,k B D G,k D O O,k J A A,k E F O,k B F T,k A J D,k F F A,k K S J,k A G G,k A M M,k E A I,k A Q Q,k E D B,k D M M,k A J B,k I O I,k I O L,k B B D,k D T M,k F Q R,k J A I,k A D M,k A I Q,k A O E,k K S Q,k B K R,k B J E,k A I O,k A O D,k K S M,k B M E,k D O A,k A G L,k E L S,k E B K,k B A G,k E A G,k J B K,k J K I,k B I E,k J I F,k E M J,k B T J,k D G O,k E L K,k I R M,k J M O,k D M T,k D Q E,k I G F,k I G G,k G F G,k E B G,k G J T,k G M F,k G S G,k B R S,k D J F,k I L S,k J G M,k E F A]),
  ([P A B E,P D E I,P L R S,N G I L,P J K Q,P B D M,P D M Q,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K Q L,k A G M,k B G A,k D R B,k E F I,k E F K,k A A F,k A A Q,k B F T,k G F J,k E K D,k E L S,k D I I,k E L Q,k E A G,k J K G,k E M J,k F R J,k F G I,k I G F,k J K S,k J G M,k E B G,k D I K,k G S Q]), ([P B D M,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K K L,k K R G,k K S F,k K S R,k D S K,k E F K,k A M O,k D D Q,k G F O,k A I T,k F E O,k F F A,k D A J,k E G K,k I O I,k J A D,k A O E,k B J Q,k E F A,k A O D,k K S S,k B R Q,k G J S,k F A O,k F B K,k J K G]),
  ([N M Q S,N B E I,P L R S,P D E F,P E F I,P J M Q,P A B E,N G I L,P D E J,P F G K,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K Q L,k A I T,k B G A,k E F I,k E F K,k A A F,k A M O,k B B E,k E A G,k B F T,k J K G,k E B E,k E K D,k F R J,k D I I,k F I A,k I R L,k F E S,k F Q K,k J K S,k F G I,k D I M,k E E B,k D S T,k D S Q,k E M T,k F R O,k F E R,k I J L,k J G T,k D I K]), ([N J M O,N Q S T,N K Q S,N F I K,N L O R,N E J M,P E I K,N F J M,P F G L],[k I J K,k I O T,k D S R,k E E Q,k J M A]),
  ([P E F I,N F J M,N M Q R,P D E J,N G I L,N A D J,N E F G,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k D T M,k B G A,k D R B,k D S K,k E F I,k A A F,k D D Q,k A M O,k E A E,k B J Q,k B F T,k G F O,k G J S,k E K D,k A I T,k F R G,k D A I,k D A J,k B R Q,k J A D,k G F J,k E F A,k D I I,k K T A,k F I O,k F Q O,k F S A,k E I D,k J K D,k F E Q,k D S S,k F G M,k K T B,k B J M,k F R L,k F R D,k E K B,k D S R,k F G K]), ([P F I L,N Q S T,P I L O,N F J M],[k A A G,k A A J,k A A L,k A A M,k A A O,k I Q B,k A A F,k A M O,k I S K,k E K D,k E K K,k F R L]),
  ([P J M O,P D F I,N B D J,P D E J,N E I K,P L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q L,k E F K,k A A F,k A M O,k B J M,k E K D,k F R D,k F R L,k D R G,k J K L,k J Q Q]), ([P M Q S,N L O R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K K L,k K R G,k K S F,k K S T,k B G A,k E A L,k A M O,k F Q O,k D D Q,k G L I,k B F T,k B L K,k E I D,k A J D,k F F A,k K S J,k B L J,k A J B,k D B L,k I O I,k D T M,k I O K,k A D M,k E B G,k K T D,k F S A,k D J T,k D O S,k E B A,k D M M,k K T E,k G F L,k G J T,k G L Q,k A Q M,k B T G,k D G L,k K D I,k B S G,k A Q L,k F L M,k G F G,k J A D,k A B R,k B S A,k B S Q,k E F A,k E O K,k G L M,k K T F,k G M L,k I Q A,k E E Q,k D R G,k J M A])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N J M O,N M Q S,P E F J,N A D J,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k K K L,k K Q L,k D A D,k K R G,k K S F,k K S T,k E A L,k E J O,k D O Q,k D D Q,k J A A,k A G I,k B D D,k A J D,k K S J,k E D B,k I Q O,k I O R,k I Q B,k J B K,k K T D,k A Q O,k D G L,k D M R,k I L T,k G F G,k B J E,k D O A,k B A G,k J I E,k J I F,k E F A,k D Q E,k I L S,k G J T,k B R S]), ([N L O R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k K R G,k K S F,k K S T,k K T G,k B G A,k E A L,k E F K,k A A F,k B M I,k A M O,k A Q D,k D D Q,k J A A,k G L I,k B F T,k G F R,k E K D,k E G E,k A J D,k F F A,k K S J,k E D B,k F Q K,k I S B,k I O I,k B B D,k J B K,k B E S,k E B G,k K T D,k D B F,k K T I,k D G O,k F R O,k G F G,k E E B,k E I B,k I R L,k I O K,k J K G,k D O S,k E F A,k G J T,k I L S,k B R S]),
  ([N A D J,P E F J],[k A A A,k A A B,k A A L,k A A M,k A A O,k K Q L,k K S F,k K T J,k E F I,k J K D,k J K S,k B J R,k F Q O,k F R J,k E A G]), ([N E F I,N F J M,P A D J,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K M S,k K Q L,k D T M,k B G A,k E A L,k E F I,k D D R,k A M O,k B A O,k E Q T,k G I G,k B M S,k B F T,k I O J,k I O I,k J K Q,k E R L,k E T M,k D M M,k E B G,k I O R,k I R F,k J F J,k K R K,k E B R,k E K J,k D E Q,k I R I,k A I R,k K S D,k D M T,k D I D,k J G I,k J G Q,k E R S,k F G A,k J L L,k E B A]),
  ([N F J M,N B D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K T K,k B G A,k D K S,k D S K,k E A L,k E F I,k A A F,k A M O,k B A O,k E K O,k E Q R,k E Q T,k G G M,k B F T,k G K A,k I O J,k E K D,k I O I,k J K Q,k E R K,k B D S,k E B G,k I O R,k D I S,k E B R,k I O S,k E E G,k E R B,k D T I,k J K I,k E R O,k D T M,k I R I,k J F J,k K R K,k K T L,k E S K,k E A B,k B S E,k D E Q,k G J S,k G O T,k A B K,k D G J,k F E M,k D D T,k I J A,k I J F,k E M S,k E Q E,k K Q S,k A I A,k D J G,k D I L,k G E F,k I B A]), ([N F G L,P E F I,P E J M,P E F J,N J M Q,N B E F,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K T K,k D G J,k A I D,k B S E,k B G A,k D K S,k E A L,k E F I,k A T E,k A T F,k A A F,k E K O,k D E Q,k E Q T,k G G M,k A B K,k B F T,k F E M,k F S O,k A I G,k D E S,k E K D,k G O T,k J K Q,k B D S,k D D T,k E G K,k D J M,k D L B,k D I S,k B M Q,k E S K,k K Q S,k E S J,k G S R,k G S S,k E B R,k E E G,k I B M,k E R B,k D J G,k I J A,k E M S,k E Q E,k A I A,k G E F,k D I L,k I B A]),
  ([P E F G,N E M Q,N J M Q,N L O R,P F G L,N E M O],[k A A A,k A A B,k A A G,k A A J,k I J S,k E A L,k E F I,k E E M,k F S O,k I L R,k J F J,k I G T,k E B G]), ([P M Q R,P F G L,N J M Q,P E F I,P E F J,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K Q L,k K R S,k B G A,k D S K,k E F I,k B M S,k E K O,k E Q T,k G G M,k G I E,k J K Q,k E T E,k E T F,k E G B,k K T Q,k I J T,k D D Q,k B A J,k F E O,k F F A,k D G T,k I O I,k K R L,k E B G,k I O M,k J F J,k E E M]),
  ([N M Q R,P F J M,P E F J],[k A A A,k A A B,k A A G,k A A I,k K B I,k K S J,k E A L,k E G K,k D D Q,k F S O]), ([N J K O,N E F I,P F J M,P E F J,P D E F,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k K B I,k K T K,k K T S,k E A M,k E F I,k F F A,k E K O,k E Q R,k E Q T,k G G M,k I O I,k I O M,k J K Q,k E S K,k E E M,k D K M,k E B G,k A I L,k J F J,k K R Q,k G L S]),
  ([P I J M,P D E F,P E F J,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k K T K,k F F D,k K S J,k D S K,k E A L,k E F K,k G G M,k E J O,k B M S,k F E O,k F J T,k B D D,k E S J,k D E Q,k I Q L,k G S I,k K T T,k E G Q,k A M R,k E R B,k E R T,k E S B,k J K L,k I T I,k E F A]), ([P F G L,P D E F,P F J M,P F G K,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q L,k K B I,k E O S,k G R B,k K S J,k K T K,k L A A,k E F I,k B J K,k F F A,k B M S,k A E E,k A E G,k E Q T,k F F B,k I O I,k A D I,k E S J,k J K Q,k B A J,k G S I,k E B G,k J F J,k E E M,k I O M,k A M R,k E R B,k K R L,k K R R,k A E L,k D G T,k K R T]),
  ([N E F G,N B D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K M S,k K Q L,k K T K,k K T M,k B G A,k E A L,k D D Q,k G G M,k K T S,k B F T,k G K A,k F F A,k F F G,k L A A,k B M S,k I O I,k J G I,k E S J,k B D S,k D I S,k L A B,k A Q F,k D E Q,k D G J,k A Q E,k G S R,k E M L,k D Q E,k B R S,k G J T]), ([N B D J,P E F J],[k A A A,k A A B,k A A G,k K T M,k L A D,k E A L,k A R D,k K B I,k K T S,k A Q B,k F D R,k G K A,k A R B,k K T R,k K T O]),
  ([P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K T K,k L A E,k E A L,k E F I,k A A F,k A M O,k E K O,k A E E,k E Q R,k E Q T,k G G E,k G G M,k E L G,k G L I,k E K D,k J K Q,k A A Q,k B Q M,k B Q O,k B Q S,k B R A,k B R B,k E R K,k F E M,k F F A,k F J T,k B R Q,k I O I,k E G I,k E B G,k E O L,k E S J,k G M O,k G S R,k D T I,k D T J,k E B R,k E S G,k K S Q,k B L T,k E G K,k J F J,k E R G,k E O M,k E S K,k E E M,k E K J,k I S T,k G O F,k K R Q,k G S E,k D T K,k D A J,k D M L,k B R S,k J L L,k B E O,k K S E,k E R S,k G E E,k J G F,k J G I,k G O E,k D S E,k I E D]), ([P B D J,P K O R,P D F I,P D F J,P D F G,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k L A F,k K S Q,k D R B,k D S K,k E A L,k A G E,k A M O,k F A R,k G L I,k B Q L,k D O D,k A Q J,k A S S,k F J T,k F D D,k F K O,k E G K,k G S F,k F D K,k E B R,k I B O,k I B M,k E D J,k D M T,k J L L,k J G I,k F B Q])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N D M Q,N B F I,P D F J,P D F I,P Q R T,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k K Q L,k L A F,k E A L,k A A F,k D O D,k F J T,k E K D,k B A O,k F M F,k I B O,k A O M,k E F R,k G S R,k J L L,k E B R,k F M S,k I B M,k J G I,k D J G]), ([N G I O,N I O R,P B E F,N A D M,N E G L,N B D J],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k D Q E,k D R B,k E A L,k E B R,k G G M,k G J T,k B R S,k G F J,k G G J,k D I L,k I K L]),
  ([P G I O,N A F J,P E G J,N E I L,N F K O,N B F K,N G I L,N E F K],[k A A G,k A A J,k A A O,k I I M,k I R T,k D I D,k D R O,k G F S,k G M J,k B S A]), ([N J K O,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k L A F,k D K T,k D R D,k D S L,k E A M,k E F O,k E F Q,k A T E,k A T F,k A M I,k B J M,k E K O,k D E Q,k D O D,k A Q J,k A S S,k D E S,k D O G,k E Q I,k F J T,k G Q B,k A T O,k A Q M,k D G L,k D M O,k F K O,k A K M,k B A M,k K B I,k F M F,k A Q E,k A Q L,k D Q J,k F O J,k E G K,k E G L,k J F J,k E K J,k L A G,k G K A,k B S E,k A A R,k E O D,k A I F,k L A I,k E L R,k E S K,k G L K,k G G L,k G G R,k L A K,k L A J,k J G I,k J G Q,k F M S,k F K F,k B O L,k J L L,k E K K,k E B A,k B L Q,k F L M]),
  ([N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L A L,k B G A,k D R B,k D S K,k E A L,k A T E,k A A F,k A M O,k D E Q,k D O D,k B F T,k A Q J,k D E S,k E K D,k F J T,k G Q B,k B A O,k B A R,k I S O,k A Q M,k D G L,k B D D,k G T B,k F M Q,k B A A,k E I I,k A Q E,k E G I,k F M A,k F K G,k E S J,k F D G,k D O S,k A G I,k G J T,k L A J,k B R S,k I I R,k G G J]), ([N A B E,N E G L,N E F K,N A D M,N K M S,N B F J,P D F G,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k L A M,k B R S,k D O K,k B G A,k D J K,k D K S,k D S K,k E A L,k E F I,k A K D,k F K L,k A M I,k E K O,k B F T,k B A L,k G G R,k A I F,k A S S,k F J T,k G K B,k G Q B,k J K Q,k E J G,k A K M,k K B I,k F K O,k D O S,k D Q O,k L A I,k E G K,k D K I,k D Q J,k F K G,k F L A,k F D K,k A G T,k E I I,k E I Q,k G L O,k F M I,k F K I,k D R Q,k I J D,k D A O,k F O J,k G E Q,k L A K,k G G L]),
  ([N E G L,N A D M,P B E F,P G I O,N E F K,N K M S,N B F J,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K Q L,k L A M,k L A O,k E F I,k E Q J,k A A F,k G G M,k G G J,k J K Q,k E K D,k K J S,k D Q O,k B D D,k F L A,k I I R,k E I Q,k D I D,k F K I]), ([P A B E,N L O R,P E G L,P B E F,N A D M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A F,k G G J,k B G A,k A A F,k D O D,k E G B,k E K D,k G G R,k B D D,k I I S,k E E M,k I K M,k I S Q,k D I R,k G G B]),
  ([P E G I,P D Q R,N A B E,N B D J,P E G L,P D F J,P D F K,P G I O,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K L,k K Q L,k L A F,k I I M,k B G A,k E A L,k E F K,k A A F,k E K O,k D O D,k I I J,k F O J,k B F T,k E K D,k F O B,k E F O,k B D D,k F M I,k I Q L,k E I I,k E G Q,k I Q M,k F M T,k D B Q,k J K L,k G E M,k G E O,k E F A,k E M I,k I M Q,k G M T]), ([P D F G,P B E F,P G I O,N B D J,P M Q R,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q L,k L A F,k D S K,k E A L,k E F I,k A K D,k G S R,k A M I,k B J K,k F Q L,k D O D,k A S S,k G Q B,k A O O,k E S J,k F D G,k A K M,k I Q D,k F K Q,k F M F,k A O S,k G L R,k G L K,k J K Q,k L A Q,k E D M,k L A R,k L A S,k A R Q,k B R R,k F K I,k G K Q,k E I Q,k F M M]),
  ([N A D M,P L O Q,P M Q R,P B E G,P E G L,P A B D],[k A A A,k A A B,k A A L,k A A M,k A A O,k K Q L,k L A F,k B G A,k E F I,k A M O,k D O D,k I S S,k A M M,k B A O,k G K T,k G G I,k B A M,k G K L,k G G L,k F S G,k I D J,k E G B,k E L R,k I S Q,k G L R,k B S I]), ([N E G I,N A B E,P E G L,P M Q R,N B D J,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k B R R,k A R Q,k B G A,k E F I,k B M S,k A M O,k E K O,k D F J,k G K G,k A M M,k F O M,k I Q O,k E I Q,k L B A,k E S K,k I D I,k I D J,k E G B,k G K L,k J K Q,k E L M]),
  ([N D F J,P E G I,N A B G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k B G A,k E A L,k E F I,k A A F,k G Q Q,k D F A,k D D S,k G J O,k E K D,k B A M,k B S K,k B D D,k I Q O,k E I Q,k I S Q,k I S S,k E G B,k I G O,k J K Q,k F F L]), ([N A B E,P E G L,N B D J,P G I O,P M Q R,P B E F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L B B,k E A L,k B M S,k D F J,k I I J,k G J T,k F Q L,k F O M,k A B M,k I Q D,k I Q L,k L B D,k E G Q,k A L A,k I B R,k A O T,k E L R,k A O S,k G L K,k L A S]),
  ([P E G I,P A B E,P B E F,P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k L A F,k B G A,k E A L,k B M S,k E K O,k D F J,k I I J,k B F T,k F Q L,k F O M,k I Q D,k I I R,k I Q L,k E M M,k E M Q,k G G J,k E G Q,k I I M,k E S K,k B B L,k J D J,k I B R,k B B K,k E F O,k G J O,k E M R,k I D G,k D J T,k E I I,k I J M]), ([N D F J,P A B E,P D E J,P L O Q],[k A A A,k A A B,k A A L,k A A M,k A A O,k K M S,k K Q L,k B G A,k E F I,k G Q Q,k D F A,k I S S,k B A M,k I S Q,k D F F,k E G B,k J K Q,k E Q M,k F I D,k G E S,k D I M])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P E G L,P B E F,P M Q R,P G I O,N B D J,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k K M S,k K Q L,k L A F,k L B E,k D S K,k E A L,k E F I,k A A F,k B M S,k E K O,k D F J,k D O D,k L B F,k A S S,k G K A,k I Q F,k F O M,k A R Q,k D E B,k A F L,k E M O,k I Q L,k I Q O,k A J K,k E G Q,k E I Q,k I S D,k D F Q,k A J J,k L B G,k E Q K,k F M F,k J K Q,k D O L,k L A R,k E S K,k I B F,k I D A,k D I R,k G G A]), ([P A B E,N G I L,N D F G,N A D F,P B E F,P M Q R,P G I O],[k G E D,k L B F,k D I D]),
  ([P A D M,P D J O,P Q R T,P A B D,P D F J,P E I O,P B E I,P M Q R,P M O R],[k A A A,k A A B,k A A J,k A A M,k K Q L,k L A F,k A B E,k E S L,k D R B,k E S J,k D O D,k E O L,k G M G,k F M F,k I B O,k G M Q,k E F R,k E G Q,k J L L,k I B R,k E M D,k D O I,k I G E]), ([P B D M,N A D M,P A B D],[k A B F,k A B G]),
  ([P D F J,P B E F,P M O R,N B D J,P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L A M,k L A T,k B G A,k E A L,k E F I,k B M T,k A L A,k F Q L,k I R T,k D O D,k A K F,k B R A,k B F T,k B D D,k I Q D,k D R O,k E J G,k E Q K,k F M F,k L B I,k I Q L,k J K Q,k E G Q,k D Q O,k E G B,k I S D,k I S E,k I Q Q,k E I Q,k A R T,k I Q O,k A R O,k L B J,k B R S,k B S A,k B S D,k G J T,k G M E,k G M K,k D A O,k D O S,k L B K,k I Q M,k L B L,k E I I,k G L O,k G L R,k G M A,k F M I,k D Q J,k D R Q,k G E Q,k F O J,k G G L,k G M J]), ([N A B E,N E G L,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k K Q L,k L A M,k B R S,k D R B,k D S K,k E F I,k A A F,k G J L,k G J M,k A S S,k E K D,k D Q J,k B S A,k B D D,k G B Q,k A R O,k J K Q,k I Q O,k D Q O,k E I Q,k I S E]),
  ([P B E F,N B D J,P G I O,P M O R,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K M S,k K Q L,k L A T,k L B M,k E A L,k B M T,k I R T,k D F J,k A F M,k B R A,k D E O,k D F D,k B D D,k E J G,k L B I,k I Q L,k D E D,k L B O,k E G Q,k G Q A,k I S D,k D F Q,k A J J,k L B G,k E I Q,k I Q O,k D I D,k L B J,k G J L,k D Q J,k D Q L,k F Q B,k I S A,k J D G,k E F R,k E Q Q,k J L L]), ([P G J K,N K M S,P F J O,P E F M,P Q R T,P A B G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K Q L,k L A F,k D S K,k E A L,k A A F,k E O I,k D D S,k A S S,k E K D,k I S A,k B D D,k E F R,k I Q L,k J L L,k E G Q,k F F Q,k I S D,k J D G,k D K K]),
  ([N F M S,P B G J,P A B G,N D M Q,N B E J,P G I O,P E G I,P F J O,P K O R],[k A A B,k A A I,k A A J,k A A L,k A A M,k K Q L,k L A F,k D I M,k E O I,k F R D,k J D G,k J D J,k D D S,k I I B,k B F A,k D I Q,k I I M,k B A M,k E D T,k E O T,k I B E,k G E R]), ([N K M S,N D F J,P E F M,N B E J,P G I O,P E G I,P F J O,P K O R,P M Q R,P A B G],[k A A B,k A A G,k A A I,k A A J,k A A O,k K K L,k K M S,k L A F,k D I M,k I R T,k E K O,k D F J,k D D S,k E J G,k L B R,k D K I,k G E T,k A D S,k E S K,k L B S,k E Q A,k E Q Q,k G E R,k J L L,k I B B,k E D J]),
  ([P K M S,P A B G,P E F M,P E J K],[k A A A,k A A B,k A A G,k A A I,k A A M,k L A F,k D S K,k F I D,k D D S,k D O D,k A S S,k J D A,k G B Q,k E Q A,k D K I,k G E R]), ([N L O Q,P F J L,P M Q R,P G I O,P E F M,N B E J,P F J O,N B E G,N B G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k B G A,k D I M,k A F J,k B M S,k E I Q,k E J M,k E K I,k E K J,k D F J,k A R E,k D D S,k B F T,k G A E,k L B Q,k B A M,k A J F,k D J T,k I Q O,k F J M,k I Q M,k B S K,k D I D,k E I I,k L D A,k I L Q,k L B R,k E F O,k D K I,k L B T,k G F D,k A L A,k G T D,k F O J,k E S J,k D I A,k G G O]),
  ([N B E F,P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K Q L,k L A F,k B G A,k E A L,k E F I,k D I B,k A G S,k D D S,k D G Q,k D G R,k D G S,k G J Q,k I G K,k B A M,k A G Q,k L D B,k I S Q,k I S S,k E G B,k D G T,k J K Q,k F F L]), ([N I J M,P G I O],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k A A F,k A M O,k D O D,k E K D,k B A O,k I S R,k K B I,k E G I,k E G K,k L D D,k L B Q,k A G I,k E L G,k F D G,k B R A,k G S R]),
  ([P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M S,k L D D,k L D E,k E A L,k B M S,k F J T,k L B Q,k B R A,k E L G]), ([P L O Q,N K M S,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K L,k K M S,k K Q L,k L A F,k L A M,k L D E,k L D F,k B G A,k D S K,k E F I,k E F K,k I R T,k D O D,k I S E,k B G B,k J A A,k J A D,k A S S,k I S G,k J K O,k J K Q,k I S M,k B E F,k J G B,k E F A,k E D S,k E J I,k D Q O,k E G B,k B L J,k J K G,k G B S,k I S Q,k E F R,k A S A,k D F A,k I G M,k I B O,k D A R,k E S M,k G G Q])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N E G I,N G I L,P L R S,P J K Q,N G I R],[k A A A,k A A B,k A A G,k A A O,k K M S,k L A F,k D I D,k D Q B,k D O R,k B G A,k D O D,k A S T,k B F T,k I S A,k D O S,k D Q J,k I R Q,k G J L,k J G T,k F M K]), ([P D F J,N G I L,P I J M,N I O Q,P L R S,P F J O,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k L A F,k E A L,k E F K,k A A F,k D O D,k F J T,k E K D,k F M D,k I B O,k B R A,k B D D,k J K G,k I Q L,k E L S,k E G Q,k G L S,k F M T,k D K D,k J I G]),
  ([N G I L,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K L,k K M S,k L A F,k L A M,k L D E,k L D F,k D M D,k E A L,k I R T,k B G B,k J A A,k J A D,k J G B,k E F A,k B L J,k E F R,k L D I,k I I J,k L D J,k A K L,k G J O,k D E S,k D K D,k J A G]), ([P G I O],[k A A A,k A A B,k A A G,k A A J,k A A O,k L D E,k L D K,k B G A,k A A F,k B G B,k B F T,k E K D,k B D T,k B D D,k G B G,k I Q O,k L D G,k E I Q]),
  ([N D F J,N I L O,N I L R],[k A A A,k A A B,k A A G,k A A J,k A A O,k K M S,k K Q L,k L D L,k B G A,k D L M,k E A L,k E F I,k E I Q,k D F A,k G Q B,k I S S,k I S Q,k A F M,k E G B,k D F M,k J K Q,k K Q G]), ([P G I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K Q L,k L A F,k L D L,k B G A,k E F I,k I O I,k I R R,k B E E,k B E I,k K K M,k E E M,k G B K,k L D M,k F M F,k J K Q,k B I O,k E G B,k D Q E,k F M M,k I G M]),
  ([P I J M,P G L O,P D F J,P M Q T,P B G I,P E G I],[k A A A,k A A B,k A A I,k A A J,k L A F,k L D L,k E A L,k B D O,k F F R,k G L S,k E D T,k B Q O,k D E D,k E L T,k I I K,k I B R]), ([P D M Q,P G L O,N F K O,N I O R,P B E F,P M Q R,P M Q S,P Q S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k L A F,k L A M,k L D L,k E S M,k F D M,k E A L,k B M S,k D D A,k G L I,k F Q L,k G F E,k L A J,k I Q E,k I I O,k G G O]),
  ([N I L R,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k L A F,k L D L,k L D O,k D R B,k E A L,k E F I,k E F J,k E F K,k A L A,k E J D,k E K O,k D O D,k E B R,k B E Q,k D K D,k D Q B,k E B O,k A Q J,k B D O,k B A O,k E Q K,k F M D,k F M F,k B E O,k G J Q,k D M R,k E D T,k K B I,k J K G,k J L A,k J K Q,k J K R,k J L J,k B I O,k E B G,k E B K,k F M S,k I S K,k E E M,k L D Q,k E G K,k J G G,k E K K,k J K L,k F M I,k E F O,k F O J,k L D R,k I B L,k I B R,k G E I,k I I K,k D B A]), ([P E G I,N D M Q,N A D F,N E I O,N E G L,N J M S,N B D J],[k A A A,k A A B,k A A I,k A A J,k K Q L,k L A F,k D R B,k E A L,k D E D,k D R O,k A Q J,k G J T,k F F R,k B R S,k J G I,k D I L,k D M T,k G E G,k I B M]),
  ([N D M Q,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K M S,k K Q L,k L A F,k L A M,k L D L,k L D O,k L D S,k D R B,k E A L,k E F I,k A A F,k D D S,k D O D,k E B R,k B D O,k E K D,k B A O,k E Q K,k F M F,k I B O,k E D T,k A O M,k A D E,k J K Q,k E F R,k I B R,k B I Q,k I I L,k J F I,k B T B,k E E M,k E K J,k I B A,k G S T,k I I K,k J L L,k B R A,k F M S,k E L G,k L D T,k D I D,k D Q E,k G E D,k J G E,k J G I,k B S A,k I F S,k G L L,k E M D]), ([N E G I,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k K Q L,k L A F,k L A M,k L D L,k L D O,k L E A,k B G A,k D R B,k E F I,k D O D,k D I E,k D Q E,k A R Q,k B F T,k B A O,k E Q K,k F M F,k J G E,k A R O,k D O S,k J G Q,k J K Q,k J B L,k I R Q,k F K F,k D Q O,k J I A,k B R A,k G E D,k I S E,k F M K,k E L S,k B S A,k E K J,k E F R,k G L L,k J L L,k J G I,k F M S]),
  ([N E G L,P I O R,P D F J],[k A A A,k A A B,k A A I,k A A J,k A A M,k K Q L,k L A F,k L D S,k L E B,k D R B,k E A L,k E F I,k D E D,k J G E,k D O D,k A R J,k F F R,k F F S,k B A O,k B B B,k F M F,k F G F,k J G I,k B G Q,k K B I,k B B A,k J K Q,k F M S,k F O B,k E G L,k B I Q,k B A Q,k B O L,k J F J,k B B S,k E K J,k E K K,k J L L,k B L Q,k E D J,k F M K]), ([P I O R,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K Q L,k L A F,k L D L,k L D S,k L E B,k L E D,k E A L,k E F I,k D O D,k B D Q,k I R O,k F M F,k J G J,k J G L,k J K Q,k B K Q,k B I Q,k G A I,k B G Q,k F O B,k B A R,k I I K,k E F O,k E E M,k E E Q,k J F I,k B A T,k F M K,k F O G,k J M A]),
  ([P I J M,P J L R,P D M Q,P B G I,P A G I],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K L,k K M S,k L A M,k E A L,k E K O,k B D M,k F J T,k G G S,k G J O,k G L S,k I R S,k B R A,k E S K,k L D S,k E L S,k J A D,k J I E,k E F A]), ([P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k L A F,k L D L,k L D S,k L E A,k L E E,k D R B,k E A L,k A M O,k E K O,k D O D,k E B R,k B I L,k B I M,k B J F,k D D A,k D K E,k A Q J,k B D O,k I R O,k J E T,k B A O,k G J Q,k D O A,k E D T,k B G L,k K B I,k B A I,k L E F,k E G K,k J F J,k A O T,k E S K,k F D K,k E E M,k A O S,k A G I,k G E M,k L A J,k E M I,k I I K,k L A R,k B B J,k F M T,k F O B,k G E O,k E K K,k G M T,k F O G,k I M Q,k J G K,k E F A])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N A D F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k L D L,k L D O,k L E G,k B G A,k D S K,k E A L,k A D O,k B T K,k B T L,k K K F,k B D L,k G F B,k G J O,k G Q B,k A T R,k K J S,k D B R,k B S K,k A D K,k D I F,k I S K,k G E T,k B T R,k E K J,k D K I,k F Q B,k I I E,k L B R]), ([N K M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K M S,k K Q L,k L A F,k L D L,k L D O,k L E G,k L E I,k B G A,k D S K,k E A L,k E F I,k D F J,k D D S,k D O D,k D F A,k D F D,k K K F,k B D L,k B F T,k E Q I,k G J O,k J K Q,k A T R,k B A A,k A F M,k A I L,k B S K,k D J T,k D K A,k D K E,k D F O,k D K M,k B E B,k I R Q,k I S K,k J B T,k J G Q,k E E G,k J I A,k E K J,k E Q Q,k I S O,k J L L,k E F R,k E R F,k F Q E,k D K I,k D Q J,k G F I,k D I D,k F G A,k I I D,k D E D,k E Q A,k I J B,k G E R,k F I I]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L D L,k L D O,k L E G,k L E J,k B G A,k D S K,k E A L,k A A F,k D O D,k D F A,k K K F,k E Q T,k B F T,k A S S,k G J O,k E K D,k A T R,k G B Q,k A I L,k B S K,k D J T,k D K A,k B D D,k D Q J,k B E B,k G D G,k G F I,k E E G,k D K M,k D I D,k I S O,k G Q A,k D E D,k I I S,k I J B,k L D A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [N D J K,N I K M] := by by_contra hne; exact p7 ⟨(by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne), (by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [N D J K] := ⟨N D J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he10 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p9⟩
  have he11 : EvalCl fn [P F M Q] := ⟨P F M Q, List.Mem.head _, p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1.main
