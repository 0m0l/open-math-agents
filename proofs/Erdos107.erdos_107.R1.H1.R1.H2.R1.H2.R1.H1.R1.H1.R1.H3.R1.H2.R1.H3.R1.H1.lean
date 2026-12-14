import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1254 original clauses, 222
learned clauses, 7482 unit-propagation hints, max 87 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [P K O R], [P I L Q], [P F G I]]

private def sp0 : List (OrigSpec) := [
  .m2T A B D E, .m3T A B D E, .m1T A B D G, .m3F A B D G, .m2F A B D L, .m3F A B D L, .m1T A B E F, .m2F A B E G,
  .m2F A B E L, .m3T A B F K, .m2T A D E F, .m3F A D E G, .m3F A D E M, .m1F A D F G, .m1F A D F L, .m1F A D G L,
  .m3F A D L M, .m3F A G L M, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m1T B D E L, .m3T B D E L,
  .m1F B D F G, .m1F B D F L, .m3F B D F L, .m3T B D F L, .m2F B D G L, .m2T B D G L, .m3F B D G L, .m1F B D I K
]
private def sp1 : List (OrigSpec) := [
  .m1F B D I L, .m3F B D I L, .m1F B D K L, .m3F B D K L, .m3F B D L M, .m3T B D L Q, .m3T B E G K, .m2F B E G L,
  .m3F B E G L, .m3F B F I L, .m3T B F J M, .m3F B F K L, .m2F B J K L, .m3F B J K L, .m3T B J M R, .m1F D E F G,
  .m3F D E F G, .m1F D E F I, .m2T D E F I, .m1F D E F K, .m1F D E F L, .m2F D E G I, .m3F D E G I, .m2F D E G K,
  .m2F D E G L, .m2F D E G O, .m1F D E I K, .m2F D E I K, .m3F D E I K, .m2F D E I L, .m1F D E L M, .m2F D E L M
]
private def sp2 : List (OrigSpec) := [
  .m2F D E L O, .m2T D F G I, .m3T D F G I, .m2F D F G K, .m3F D F G K, .m1F D F G O, .m2F D F G O, .m3T D F I K,
  .m3F D F I L, .m2F D F K L, .m2T D G I J, .m1F D G I K, .m3F D G I K, .m2F D G I L, .m3F D G I L, .m1F D G I M,
  .m3F D G I M, .m2F D G I O, .m3F D G I O, .m3F D G I Q, .m1F D G J K, .m3F D G K L, .m3T D G K M, .m3F D G K O,
  .m1F D G L M, .m2F D G L M, .m2T D G L M, .m3F D G L M, .m1T D G L Q, .m2F D G L Q, .m1T D G L S, .m3F D G M Q
]
private def sp3 : List (OrigSpec) := [
  .m3F D G Q S, .m2F D I J K, .m3T D I K M, .m1F D I L M, .m2T D I L M, .m2T D I L O, .m1F D I L Q, .m2T D I L Q,
  .m3T D I L Q, .m2F D J K L, .m3F D J K L, .m2T D K L M, .m3F D L M O, .m2F D L M Q, .m3F D L M Q, .m2T D L M R,
  .m3F D L O Q, .m3F D M Q R, .m2T E F G I, .m3T E F G I, .m1F E F G J, .m2T E F G J, .m1F E F G L, .m2T E F I J,
  .m1T E F I K, .m3T E F I K, .m1F E F I L, .m1F E F J K, .m2T E F J M, .m3T E F J M, .m2T E G I J, .m3T E G I J
]
private def sp4 : List (OrigSpec) := [
  .m1F E G I K, .m3F E G I L, .m1F E G J K, .m3F E G K L, .m2F E G K O, .m3F E G L M, .m2T E G O R, .m2F E I J K,
  .m3F E I J K, .m2T E I L O, .m2F E J K L, .m3F E J K L, .m1T E J O R, .m3T E J O R, .m2T E K O R, .m3T E K O R,
  .m2T E L M O, .m3F E L M Q, .m3F E M Q R, .m2T F G I J, .m3T F G I J, .m1T F G I K, .m2T F G I K, .m3T F G I K,
  .m3F F G K L, .m3T F G L S, .m3F F G M Q, .m2T F G O R, .m3F F G Q S, .m2F F I J K, .m3F F I J K, .m2F F I J M
]
private def sp5 : List (OrigSpec) := [
  .m2F F I K L, .m2T F I K M, .m3T F I K M, .m3F F I K O, .m3T F I L Q, .m2F F I M Q, .m3F F I M Q, .m2F F I Q S,
  .m3F F I Q S, .m2F F J K L, .m3F F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m3T F J K O,
  .m3T F J L M, .m3F F J M O, .m3T F J M O, .m3T F J M R, .m2F F K O Q, .m2T F K O R, .m3T F K O R, .m2T F L M O,
  .m1F F L M Q, .m2F F L M Q, .m2F F L Q S, .m2F G I J K, .m2F G I K L, .m3F G I K M, .m2F G I K O, .m3F G I K O
]
private def sp6 : List (OrigSpec) := [
  .m2F G I L M, .m3F G I L M, .m3T G I L O, .m2F G I L S, .m2F G I L T, .m3F G I L T, .m1F G I M O, .m2T G I M O,
  .m3F G I M R, .m3T G I M R, .m1F G I O Q, .m2F G I O Q, .m2F G J K L, .m3F G J K L, .m1F G J K O, .m2T G J K O,
  .m2T G K L M, .m3T G K L M, .m1F G K L S, .m3T G K M O, .m2F G K M S, .m2F G K O Q, .m3F G K O Q, .m1F G L M O,
  .m2F G L M Q, .m3F G L M Q, .m2F G L M S, .m2F G L O Q, .m3F G L O Q, .m2F G L Q S, .m3F G L Q S, .m2F I J K L
]
private def sp7 : List (OrigSpec) := [
  .m3F I J K L, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m2F I J L O, .m2F I J M Q, .m2F I J O Q, .m2F I J R S,
  .m1T I K L O, .m2F I K M Q, .m2T I K M R, .m3T I K M R, .m2F I K O Q, .m3F I K O Q, .m2T I K O R, .m3T I K O R,
  .m1T I K Q R, .m2T I K Q R, .m2F I K Q S, .m2F I K R S, .m2T I L M O, .m3F I L M O, .m3F I L M Q, .m2T I L Q R,
  .m2F I M O Q, .m2T I M O R, .m3T I M O R, .m2T I M Q R, .m1F J K L M, .m1F J K L O, .m1T J K M Q, .m3T J K M Q
]
private def sp8 : List (OrigSpec) := [
  .m3T J K M R, .m2T J K O R, .m3T J K O R, .m1T J M O R, .m3T J M O R, .m2T K L M O, .m3T K L M O, .m2T K L M Q,
  .m1T K L O R, .m2T K M O Q, .m1T K M O R, .m2F K M O R, .m3F K M O R, .m1F K O Q R, .m3F K O Q R, .m2F L M O Q,
  .m3F L M O Q, .m3F L M O R, .m2F L M Q R, .m3F L M Q R, .m2T L O Q S, .m2F L Q R S, .m3F L Q R S, .m2F L Q S T,
  .m3F L Q S T, .m1F M O Q R, .m3F M O Q R, .m2F M O R S, .m3F M O R S, .m2T O Q R T, .m2T O Q S T, .m2F O R S T
]
private def sp9 : List (OrigSpec) := [
  .m3F O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M,
  .k5 A B D F J, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D I J, .k5 A B D I K, .k5 A B D L M, .k5 A B D L Q,
  .k5 A B E F J, .k5 A B E I J, .k5 A B E J M, .k5 A B E J O, .k5 A B F I J, .k5 A B F J M, .k5 A B F J R, .k5 A B G I J,
  .k5 A B K O R, .k5 A D E F J, .k5 A D F I J, .k5 A D F K O, .k5 A D G I J, .k5 A E F I J, .k5 A E F J M, .k5 A E F O R
]
private def sp10 : List (OrigSpec) := [
  .k5 A E G I J, .k5 A F G I J, .k5 A F J R S, .k5 A F L M O, .k5 A G L M O, .k5 A J K O R, .k5 B D E F I, .k5 B D E F J,
  .k5 B D E F M, .k5 B D E G J, .k5 B D E G K, .k5 B D E I J, .k5 B D E I K, .k5 B D E J M, .k5 B D E J O, .k5 B D E L M,
  .k5 B D E L O, .k5 B D E M O, .k5 B D E O R, .k5 B D F I J, .k5 B D F I K, .k5 B D F J M, .k5 B D F K M, .k5 B D F K R,
  .k5 B D F O R, .k5 B D G I J, .k5 B D G K M, .k5 B D G M O, .k5 B D I K M, .k5 B D I K O, .k5 B D I K Q, .k5 B D I K R
]
private def sp11 : List (OrigSpec) := [
  .k5 B D I M O, .k5 B D I M R, .k5 B D I O R, .k5 B D K M R, .k5 B D K O R, .k5 B D L M O, .k5 B D L M R, .k5 B D L Q R,
  .k5 B E F I J, .k5 B E F J M, .k5 B E F K O, .k5 B E F M O, .k5 B E G I J, .k5 B E G J M, .k5 B E G K M, .k5 B E I O R,
  .k5 B E I Q R, .k5 B E J O R, .k5 B E K O R, .k5 B F G I J, .k5 B F I K M, .k5 B F I M O, .k5 B F I O R, .k5 B F J M O,
  .k5 B F J M R, .k5 B F J O R, .k5 B F J R S, .k5 B F K M R, .k5 B F K O R, .k5 B F L Q R, .k5 B F M R S, .k5 B I K O R
]
private def sp12 : List (OrigSpec) := [
  .k5 B I L Q S, .k5 B J K O R, .k5 B J R S T, .k5 D F G I J, .k5 D F I K M, .k5 D F I L O, .k5 D F I M O, .k5 D F J M O,
  .k5 D F K O R, .k5 D F L M O, .k5 D G I K M, .k5 D G I K R, .k5 D G I M O, .k5 D G K M O, .k5 D G K O R, .k5 D G K Q R,
  .k5 D G L M O, .k5 D I K O R, .k5 D I K Q R, .k5 D I L M O, .k5 D J K M R, .k5 D J K O R, .k5 D K L M Q, .k5 D L M O R,
  .k5 D L O Q R, .k5 D L Q S T, .k5 E F G I J, .k5 E F I K M, .k5 E F I K Q, .k5 E F I K R, .k5 E F I K S, .k5 E F I L O
]
private def sp13 : List (OrigSpec) := [
  .k5 E F I M O, .k5 E F I M R, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K O, .k5 E F J L O, .k5 E F J M O,
  .k5 E F J M R, .k5 E F J M S, .k5 E F J O R, .k5 E F K M O, .k5 E F K M R, .k5 E F K O R, .k5 E F K Q R, .k5 E F K R S,
  .k5 E F L Q R, .k5 E G I K R, .k5 E G I M R, .k5 E G I O R, .k5 E G K O R, .k5 E G L M O, .k5 E G O Q R, .k5 E I K M O,
  .k5 E I K M R, .k5 E I K O R, .k5 E I K Q R, .k5 E I L Q R, .k5 E I M O R, .k5 E I M Q R, .k5 E I M R S, .k5 E I O Q R
]
private def sp14 : List (OrigSpec) := [
  .k5 E I O S T, .k5 E J K M R, .k5 E J K O R, .k5 E J M O R, .k5 E J M R S, .k5 E J R S T, .k5 E L M O R, .k5 E M R S T,
  .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I J S, .k5 F G I K L, .k5 F G I K M, .k5 F G I K O,
  .k5 F G I K Q, .k5 F G I K R, .k5 F G I K S, .k5 F G I L M, .k5 F G I L O, .k5 F G I M O, .k5 F G I M R, .k5 F G I O R,
  .k5 F G I Q R, .k5 F G I R S, .k5 F G J M R, .k5 F G K L M, .k5 F G K M O, .k5 F G K M R, .k5 F G K O R, .k5 F G K Q R
]
private def sp15 : List (OrigSpec) := [
  .k5 F G L M O, .k5 F G L M R, .k5 F G L O R, .k5 F G M O R, .k5 F G M Q R, .k5 F G Q S T, .k5 F I K M O, .k5 F I K O R,
  .k5 F I K Q R, .k5 F I L M O, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L Q T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R,
  .k5 F J K M R, .k5 F J K O R, .k5 F J M O R, .k5 F J M R S, .k5 F J M R T, .k5 F J O Q R, .k5 F J O S T, .k5 F J R S T,
  .k5 F L M O R, .k5 F M O Q S, .k5 G I J M R, .k5 G J K O R, .k5 G K L M O, .k5 G K L M Q, .k5 G K L Q R, .k5 G K M O R
]
private def sp16 : List (OrigSpec) := [
  .k5 I K L M O, .k5 I K L M Q, .k5 I K M O R, .k5 I K M Q R, .k5 I K O R T, .k5 I K R S T, .k5 I L M O R, .k5 I L O Q R,
  .k5 I L O Q S, .k5 I L Q S T, .k5 I M O Q R, .k5 I M O Q S, .k5 I M Q S T, .k5 I O Q S T, .k5 J K M O R, .k5 J K M Q R,
  .k5 J K M R S, .k5 J K M S T, .k5 J K O R T, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J L M Q R, .k5 J L M S T,
  .k5 J M O Q R, .k5 J M O Q S, .k5 J M R S T, .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M Q R, .k5 K L M Q S
]
private def sp17 : List (OrigSpec) := [
  .k5 K L M Q T, .k5 K L M S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M Q S T, .k5 K M R S T, .k5 M O Q S T, .k6 A B D F G L,
  .k6 A B D F G M, .k6 A B D F G Q, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F K L, .k6 A B D F O Q, .k6 A B D F Q S,
  .k6 A B D G I L, .k6 A B D G I Q, .k6 A B D G K L, .k6 A B D G L M, .k6 A B D G L O, .k6 A B D G L Q, .k6 A B D G L S, .k6 A B D G L T,
  .k6 A B D G M Q, .k6 A B D G M T, .k6 A B D G O Q, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G S T, .k6 A B D I K L, .k6 A B D I O Q
]
private def sp18 : List (OrigSpec) := [
  .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L M S, .k6 A B D L M T, .k6 A B D L O Q, .k6 A B D L O S, .k6 A B D L Q S, .k6 A B D L Q T,
  .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M Q T, .k6 A B D M S T, .k6 A B E F G S, .k6 A B E F G T, .k6 A B E F L M, .k6 A B E G L M,
  .k6 A B E G O Q, .k6 A B E I K L, .k6 A B E I L M, .k6 A B E L M Q, .k6 A B E L O Q, .k6 A B E L Q S, .k6 A B F G K L, .k6 A B G L Q S,
  .k6 A B G Q S T, .k6 A B L M Q S, .k6 A B L O Q T, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M Q R S, .k6 A D E G I L, .k6 A D E I K L
]
private def sp19 : List (OrigSpec) := [
  .k6 A D E L M Q, .k6 A D E L O Q, .k6 A D E L Q S, .k6 A D E L Q T, .k6 A D F I K L, .k6 A D G I K L, .k6 A D G I L M, .k6 A D G I L S,
  .k6 A D G I L T, .k6 A D G K O Q, .k6 A D G L M Q, .k6 A D G L M T, .k6 A D G L O Q, .k6 A D G L Q S, .k6 A D G L S T, .k6 A D G M Q R,
  .k6 A D G M Q S, .k6 A D G Q S T, .k6 A D L M O Q, .k6 A D L M Q S, .k6 A D L M Q T, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M Q R S,
  .k6 A E F G K L, .k6 A E F G L Q, .k6 A E F G L S, .k6 A E F G L T, .k6 A E F G M S, .k6 A E F G M T, .k6 A E F G Q S, .k6 A E F J K L
]
private def sp20 : List (OrigSpec) := [
  .k6 A E G J K L, .k6 A E G L Q S, .k6 A E L M Q R, .k6 A E L M Q T, .k6 A F G K L T, .k6 A F G K O Q, .k6 A F G L M S, .k6 A F G L Q S,
  .k6 A F G L S T, .k6 A F L Q S T, .k6 A G I K O Q, .k6 A G L M O Q, .k6 A G L M Q S, .k6 A G L M Q T, .k6 A G L Q R S, .k6 A G L Q S T,
  .k6 A G M Q R S, .k6 A L M O R S, .k6 A L M Q R S, .k6 A L M Q S T, .k6 A L O R S T, .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D F G L T,
  .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I O Q, .k6 B D G J K L, .k6 B D G K O Q, .k6 B D G L M Q, .k6 B D G L M S
]
private def sp21 : List (OrigSpec) := [
  .k6 B D G L M T, .k6 B D G L O Q, .k6 B D G L Q S, .k6 B D G L Q T, .k6 B D G L S T, .k6 B D G M Q T, .k6 B D G Q S T, .k6 B D I L S T,
  .k6 B D K M O Q, .k6 B D L M O Q, .k6 B D L M O R, .k6 B D L M Q S, .k6 B D L M Q T, .k6 B D L O Q T, .k6 B D L O R S, .k6 B D L Q R S,
  .k6 B D L Q S T, .k6 B D M Q R S, .k6 B E F G L Q, .k6 B E F G L T, .k6 B E F G O Q, .k6 B E F I K L, .k6 B E F J K L, .k6 B E G J K L,
  .k6 B E G K O Q, .k6 B E I L M S, .k6 B E I L S T, .k6 B E L M Q S, .k6 B E L Q S T, .k6 B F I K O Q, .k6 B G I K O Q, .k6 B G L M Q S
]
private def sp22 : List (OrigSpec) := [
  .k6 B G L Q S T, .k6 B L M O R S, .k6 D E F G K L, .k6 D E F G K M, .k6 D E F G L M, .k6 D E F G L Q, .k6 D E F G L S, .k6 D E F G L T,
  .k6 D E F G M S, .k6 D E F G M T, .k6 D E F G S T, .k6 D E F I K L, .k6 D E F I K M, .k6 D E F I L M, .k6 D E F I L T, .k6 D E F J K L,
  .k6 D E F L M Q, .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I M Q, .k6 D E G I O Q, .k6 D E G I Q S,
  .k6 D E G I R S, .k6 D E G J K L, .k6 D E G K O Q, .k6 D E G L Q S, .k6 D E I J K L, .k6 D E I K L S, .k6 D E I K O Q, .k6 D E I O R S
]
private def sp23 : List (OrigSpec) := [
  .k6 D E K M O Q, .k6 D E L M O Q, .k6 D E L M Q S, .k6 D E L M Q T, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E M Q R S, .k6 D E M R S T,
  .k6 D F G L Q S, .k6 D F I J K L, .k6 D F I K O Q, .k6 D F I L S T, .k6 D F I M O Q, .k6 D F I M Q S, .k6 D F I M Q T, .k6 D F I M R S,
  .k6 D F I O Q T, .k6 D F I Q R S, .k6 D F L M Q S, .k6 D F O R S T, .k6 D G I K O Q, .k6 D G I L M S, .k6 D G I L M T, .k6 D G I L R S,
  .k6 D G I L S T, .k6 D G I M O Q, .k6 D G I M Q S, .k6 D G I M Q T, .k6 D G I O Q S, .k6 D G I O Q T, .k6 D G K M O Q, .k6 D G K M Q S
]
private def sp24 : List (OrigSpec) := [
  .k6 D G K O Q S, .k6 D G K O Q T, .k6 D G K O S T, .k6 D G L M O Q, .k6 D G L M Q S, .k6 D G L M Q T, .k6 D G L O Q T, .k6 D G L Q R S,
  .k6 D G L Q S T, .k6 D G M Q R S, .k6 D G M Q S T, .k6 D G O R S T, .k6 D I O R S T, .k6 D L M O R S, .k6 D L M Q S T, .k6 D L O R S T,
  .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F J K L S, .k6 E G I K O Q, .k6 E G K M O Q, .k6 E G K O Q S, .k6 E G L M R S, .k6 E G M Q R S,
  .k6 E L M O R S, .k6 E L M Q S T, .k6 E M O R S T, .k6 F G L M O Q, .k6 F G L Q S T, .k6 G I K M O Q, .k6 G I K M Q S, .k6 G I K O Q S
]
private def sp25 : List (OrigSpec) := [
  .k6 G I K O Q T, .k6 G I K Q S T, .k6 G I M O R S, .k6 G I O R S T, .k6 G K O Q R S, .k6 G K O Q S T, .k6 G L M O R S, .k6 G L M Q R S,
  .k6 G L M Q S T, .k6 G L O R S T, .k6 G L Q R S T, .k6 G M O R S T, .k6 G M Q R S T, .k6 I J K L Q S, .k6 I J K L S T, .k6 I J K M O Q,
  .k6 I J K O Q S, .k6 I J L M O Q, .k6 I J M R S T, .k6 I J O R S T, .k6 I K M Q S T, .k6 I M O R S T, .k6 K O Q R S T, .k6 L M O R S T,
  .k6 L M Q R S T, .k6 M O Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j35 A G D B E F, .j35 A I G B D F, .j44 A K B D E F, .j44 A K D E B F
]
private def sp26 : List (OrigSpec) := [
  .j44 A K D G B E, .j44 A K D G B F, .j44 A K D G E F, .j44 A L B D J K, .j44 A L B E J K, .j44 A L D E J K, .j44 A L D G E F, .j44 A L D G J K,
  .j35 A L B E F G, .j35 A L B E F K, .j35 A L B F G K, .j35 A L D B E F, .j35 A L D B E G, .j35 A L D B E K, .j35 A L D B F K, .j35 A L G B D F,
  .j35 A L G B D I, .j35 A L G B D K, .j35 A L G B E F, .j35 A L G B E I, .j35 A L G B E K, .j35 A L G B F I, .j44 A M B L D G, .j44 A M D K F J,
  .j44 A M F L J K, .j44 A M G L J K, .j35 A M B D G L, .j35 A M G B D L, .j35 A M L B D G, .j35 A M L D G I, .j35 A O L F J M, .j35 A Q L D K O
]
private def sp27 : List (OrigSpec) := [
  .j35 A Q M B D G, .j35 A Q M B D L, .j44 B I D E E G, .j44 B K D E F G, .j44 B K D E F I, .j44 B K D G E F, .j44 B K D G E J, .j44 B K D G F J,
  .j44 B K G I E F, .j44 B L D E J K, .j44 B L D G E I, .j44 B L D G J K, .j35 B L D D F I, .j35 B L D D G I, .j35 B L D D G K, .j35 B L D E F G,
  .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G K, .j35 B L D F I K, .j35 B L D F J K,
  .j44 B M D E J K, .j44 B M D G J K, .j44 B M D I J K, .j44 B M D L E G, .j44 B M D L F G, .j44 B M D L G I, .j44 B M D L J K, .j44 B M F L J K
]
private def sp28 : List (OrigSpec) := [
  .j35 B M D E F G, .j35 B M D E I L, .j35 B M L D G I, .j35 B M L D I K, .j44 B O D E J M, .j35 B O L F J M, .j44 B Q D L J K, .j44 B Q D L K O,
  .j35 B Q D F K O, .j35 B Q G E F I, .j35 B Q L D K O, .j35 B Q M D K O, .j44 D J G I E F, .j44 D K F I E J, .j44 D K G I E F, .j44 D K G I E J,
  .j44 D K G I F J, .j35 D K I E F G, .j35 D L E G I K, .j35 D L G E F G, .j35 D L G E F I, .j35 D L G E F K, .j35 D L G E I K, .j35 D L G E J K,
  .j35 D L G F J K, .j35 D L I E J K, .j44 D M F L J K, .j44 D M G I J K, .j44 D M G K E I, .j44 D M G K E J, .j44 D M G L E F, .j44 D M G L F I
]
private def sp29 : List (OrigSpec) := [
  .j44 D M G L J K, .j44 D M I L J K, .j35 D M E G I L, .j35 D M G E F I, .j35 D M G E I L, .j35 D M G F I L, .j35 D M L E F G, .j35 D M L E F I,
  .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G K, .j35 D M L F I K, .j35 D M L G J K,
  .j44 D O G I K M, .j44 D O G M E I, .j44 D O G M E J, .j44 D O G M F I, .j44 D O L M E F, .j44 D O L M E J, .j44 D O L M E K, .j44 D O L M E L,
  .j44 D O L M F I, .j44 D O L M F J, .j44 D O L M F K, .j44 D O L M F L, .j44 D O L M G I, .j44 D O L M G K, .j35 D O G E I M, .j35 D O G F I M
]
private def sp30 : List (OrigSpec) := [
  .j35 D O L E F M, .j35 D O L E I M, .j35 D O L E J M, .j35 D O L F I M, .j35 D O L G I M, .j44 D Q F L I M, .j44 D Q F L K O, .j44 D Q G L F I,
  .j44 D Q G L K M, .j44 D Q I L K M, .j44 D Q I L K O, .j44 D Q L M G I, .j44 D Q L M K O, .j35 D Q F J K M, .j35 D Q G E I O, .j35 D Q G F I M,
  .j35 D Q G F I O, .j35 D Q G F K O, .j35 D Q G I K O, .j35 D Q G I M O, .j35 D Q G J K M, .j35 D Q G L M O, .j35 D Q L E F G, .j35 D Q L E F I,
  .j35 D Q L E F M, .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E I O, .j35 D Q L E K O, .j35 D Q L E L O, .j35 D Q L F I M, .j35 D Q L F I O
]
private def sp31 : List (OrigSpec) := [
  .j35 D Q L F K O, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G K O, .j35 D Q L G L O, .j35 D Q L G M O, .j35 D Q L I K O, .j35 D Q L I M O,
  .j35 D Q L K M O, .j35 D Q M E I K, .j35 D Q M E K O, .j35 D Q M G I O, .j35 D Q M G K O, .j35 D Q M G L O, .j44 D R F K E M, .j44 D R F O I M,
  .j44 D R G K E J, .j44 D R G O E G, .j44 D R G O F G, .j44 D R G O F I, .j44 D R G O F K, .j44 D R G O I M, .j44 D R K M E J, .j44 D R K O E J,
  .j44 D R K O E M, .j44 D R K O G I, .j44 D R L O F I, .j44 D R L O G I, .j44 D R L Q E J, .j44 D R L Q G I, .j44 D S F L I O, .j44 D S G L F G
]
private def sp32 : List (OrigSpec) := [
  .j44 D S G L L Q, .j35 D S G E F G, .j35 D S G E I Q, .j35 D S G E L Q, .j35 D S G F I L, .j35 D S G F I Q, .j35 D S G I Q R, .j35 D S G L Q R,
  .j35 D S G M Q R, .j35 D S L E K M, .j35 D S L E L Q, .j35 D S L F I Q, .j35 D S L G I Q, .j35 D S L G L Q, .j35 D S M E F G, .j35 D S M F I Q,
  .j35 D S M G I Q, .j35 D S M G L Q, .j44 E K G I F J, .j44 E K G I I J, .j35 E L G F I K, .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F J K,
  .j44 E M F I J K, .j44 E M F L J K, .j44 E M G I J K, .j44 E M G K F J, .j44 E M G L J K, .j44 E M I K F J, .j35 E M L F J K, .j44 E O F I J M
]
private def sp33 : List (OrigSpec) := [
  .j44 E O G L J M, .j44 E O K M F I, .j44 E O L M F I, .j44 E O L M F J, .j44 E O L M G J, .j44 E O L M I J, .j35 E O G F J M, .j35 E O I F J M,
  .j35 E O L F J M, .j35 E O L G J M, .j35 E O L G K M, .j35 E O L I J M, .j44 E Q F I J O, .j44 E Q F L J O, .j44 E Q F L K O, .j44 E Q F M J O,
  .j44 E Q G L J O, .j44 E Q G L K O, .j44 E Q G M K O, .j44 E Q I L J O, .j44 E Q I L K O, .j35 E Q L F J O, .j35 E Q L F K O, .j35 E Q L G K O,
  .j35 E Q L I K O, .j35 E Q M G K O, .j44 E R G O F J, .j44 E R I M F J, .j44 E R I O F J, .j44 E R K M F J, .j44 E R K M I J, .j44 E R K O F J
]
private def sp34 : List (OrigSpec) := [
  .j44 E R K O F M, .j44 E R K O I J, .j44 E R L O F J, .j44 E R L Q F J, .j44 F K G I I J, .j35 F L G I J K, .j44 F M G I J K, .j44 F M G L J K,
  .j44 F M I L J K, .j44 F O G I I K, .j44 F O G I J M, .j44 F O G I K M, .j44 F O G L J M, .j44 F O I L J M, .j44 F O L M I K, .j44 F Q G I I O,
  .j44 F Q G I J O, .j44 F Q G I K O, .j44 F Q G L I M, .j44 F Q G L I O, .j44 F Q G L J O, .j44 F Q G L K O, .j44 F Q G M J O, .j44 F Q G M K O,
  .j44 F Q I L J O, .j44 F Q I L K O, .j44 F Q I M K O, .j44 F Q L M J O, .j35 F Q G I K O, .j35 F Q G K M O, .j35 F Q G L M O, .j44 F R G O J M
]
private def sp35 : List (OrigSpec) := [
  .j44 F R G O K M, .j44 F S G I K R, .j44 F S G Q K R, .j44 F S I Q K R, .j44 F S M Q K R, .j35 F S G I L R, .j35 F S G I M Q, .j35 F S G I O Q,
  .j35 F S G I O R, .j35 F S G K M Q, .j35 F S G K O Q, .j35 F S G L M Q, .j35 F S G L Q R, .j35 F S G M Q R, .j44 F T G S L Q, .j35 F T G I O Q,
  .j35 F T G L M Q, .j35 F T G L Q S, .j35 F T G O R S, .j44 G O L M I K, .j44 G Q I L K O, .j44 G Q I M K O, .j44 G Q L M I O, .j44 G Q L M J O,
  .j44 G Q L M K O, .j35 G Q L I K O, .j35 G Q L I M O, .j35 G Q L K M O, .j35 G Q M I K O, .j35 G Q O L M O, .j44 G R K O I K, .j44 G R L O K M
]
private def sp36 : List (OrigSpec) := [
  .j44 G R L Q J M, .j44 G S L Q K R, .j35 G S L I M Q, .j35 G S L I M R, .j35 G S L I O R, .j35 G S L I Q R, .j35 G S L K M Q, .j35 G S L K O Q,
  .j35 G S L M O R, .j35 G S L M Q R, .j35 G S M I Q R, .j35 G S Q M Q R, .j44 G T L S M Q, .j35 G T L I L S, .j35 G T L I M Q, .j35 G T L I Q S,
  .j35 G T L K M Q, .j35 G T L K O Q, .j35 G T L K O S, .j35 G T L K Q S, .j35 G T L M Q S, .j35 G T L O R S, .j35 G T M L M Q, .j35 G T M L Q S,
  .j35 G T Q L M O, .j35 G T Q L Q S, .j35 G T Q O R S, .j35 G T S I O R, .j35 G T S K O Q, .j35 G T S L M Q, .j35 G T S L Q R, .j35 G T S L Q S
]
private def sp37 : List (OrigSpec) := [
  .j35 G T S M O R, .j35 G T S M Q R, .j35 I O L J K L, .j44 I Q K M J O, .j44 I Q L M J O, .j44 I Q L M K O, .j44 I Q L O K O, .j35 I Q L J K L,
  .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J M O, .j35 I Q L K M O, .j35 I Q M J K O, .j44 I R K O J M, .j44 I R K O J O, .j44 I R L O K M,
  .j44 I R L Q J K, .j44 I R L Q J M, .j44 I R L Q K M, .j44 I R L Q M O, .j44 I R O Q J M, .j44 I S K M J R, .j44 I S K O J R, .j44 I S K Q J O,
  .j44 I S K Q J R, .j44 I S K Q M R, .j44 I S L Q J M, .j44 I S L Q J R, .j44 I S L Q K R, .j44 I S L Q M R, .j44 I S L Q O R, .j44 I S M Q K R
]
private def sp38 : List (OrigSpec) := [
  .j44 I S M Q O R, .j44 I S O Q J R, .j44 I S O Q M R, .j35 I S L J M R, .j35 I S L K M Q, .j35 I S L K O Q, .j35 I S L M O R, .j44 I T L Q O R,
  .j44 I T L Q R S, .j44 I T L S O R, .j44 I T M O R S, .j44 I T M Q O R, .j44 I T O Q R S, .j44 I T Q S M R, .j44 I T Q S O R, .j35 I T L K R S,
  .j35 I T L M O R, .j35 I T L O R S, .j44 K R M O O Q, .j44 K S L M O Q, .j44 K S L Q M R, .j35 K S L M O Q, .j35 K S L M O R, .j35 K S Q M O R,
  .j44 K T L M O Q, .j44 K T L M Q S, .j44 K T L S M R, .j35 K T L M O Q, .j35 K T L O Q S, .j35 L S Q M O R, .j35 L T M O R S, .j35 L T Q O R S
]
private def sp39 : List (OrigSpec) := [
  .j35 L T S M O R, .j35 L T S M Q R, .j35 L T S M Q S, .j44 M T O Q R S, .j44 M T Q S O R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.leaf sp6)) (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))))) (.node (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14)))) (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19)))))) (.node (.node (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.node (.leaf sp23) (.leaf sp24)))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))))) (.node (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34)))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,P Q S T],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k A S S,k E E E,k F S M,k B F T,k B S D,k A S R,k B S Q,k A Q M,k D L D]), ([P M Q R,P D G I,P R S T,P B D L,P A B D,P G I Q,P G I O],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k D M F,k E B T,k E F I,k A A J,k E F F,k E I T,k E T L,k E R L,k D B G,k D G B,k A J S,k F S I,k F S Q,k F R M,k F A L,k B S J]),
  ([P M O Q,P A F J,N A D K,N M O R,P K M O,N D L Q],[k A A D,k A A Q,k A A R,k E T I,k B R I,k E I G,k F O K,k D A A]), ([N I R S,N J M R,P E F J,P D G I,N M O R,P K M O,P R S T,P G I O,P D E K,P B D L,P A B D],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B E A,k A A J,k E F F,k B R M,k B S J,k B D T,k D B G,k A T G,k F A J,k F T F,k D G D,k F A L,k D M D,k F S R,k D G G,k E S M,k E T A,k F A O,k F F R,k D M E,k B G A,k E I R,k F T I,k D B K,k D D I,k E R D,k E I Q,k A R J,k D A B,k F R A]),
  ([P F G K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A S S,k B E A,k A A J,k E F F,k B B O,k A M D,k A M E,k A M G,k B F T,k B K B,k B L B,k B M K,k B R I,k B S D,k A S R,k B D T,k D B G,k A M B,k D L E,k E J B,k A Q M,k F T F,k B L Q,k F K Q,k D I F,k D L D,k D R A,k E G K,k E K E,k A T Q,k A T T,k B F D,k B E B,k B G G,k B S G,k B S I,k D Q O,k D F A,k D G D,k F O O,k B I J,k F T G,k D D Q,k D F T,k E O O,k E Q M,k E F G,k D A R,k F T J,k F R I,k D G G,k E S M,k E T A,k F F R,k F R M,k B F F,k D I K,k F S L,k D B K,k D D I,k E R D,k E L E,k B S F,k D A B,k F R A]), ([P M R S,P D G L,P A B D,N D G K,N F J M,N M O Q,P R S T],[k A A A,k A A D,k A A M,k A A O,k A A Q,k A A R,k F T B,k B L Q,k F O J,k B R I,k F L T,k B T T,k E F A,k D F G,k B K I,k E J G]),
  ([P E F J,N D G K,N F J M,P R S T,N M O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A A J,k E F F,k B L Q,k F O J,k B R I,k B S D,k B K T,k B T T,k E J J,k D Q F,k D R R,k F D E,k A D A,k B E B,k A F I,k B I E,k F T L,k D A B,k F O O,k F O T,k F Q D,k D T D,k E B G,k E B S,k F F G,k F K J,k B G K,k E L S,k F D A,k E T A,k D S D,k B S G,k F R T]), ([N D L Q,N M O Q,N F J M,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k A A J,k E F F,k F O J,k B M K,k B R I,k B S D,k B S Q,k B R A,k E T B,k F T M,k A K O,k B J J,k B O I,k A K M,k F O O,k F O T,k F Q D,k B G O,k E E K,k F K J,k E L R,k E T A,k B S G,k F R T,k D J I,k D M K,k E F M,k E J F,k B F A]),
  ([N M O Q,N F J M,P R S T],[k A A D,k A A G,k A A M,k A A O,k A A Q,k A A R,k F T K,k F T O,k B R I,k B S Q,k E B S,k F O T,k B O I,k D A B,k F T M,k F T B,k E A T]), ([P D G K,P M Q T,P A B D,P B D L,P G K O,N L M O],[k A A M,k E Q O,k E T M,k A E D,k D G K]),
  ([N F J M,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k F T Q,k A A J,k E F F,k F O J,k B R I,k B S Q,k B T T,k A M R,k F O K,k A R R,k A Q A,k B K G,k B L G,k B O G,k D A A,k D A E,k E K G,k E M I,k D R R,k E F E,k E F G,k F T E,k B E B,k B S E,k F T R,k E J G,k D F B,k D F G,k F K G,k F L Q,k E F I,k B T Q]), ([P B D G,P B D L,P E F J,P M O Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k F T S,k A D D,k A D G,k A A J,k F O J,k B S D,k B S Q,k B T T,k D A L,k D Q I,k D R R,k F D E,k D Q G,k F D L,k B E B,k A F I,k A K Q,k D E S,k D F B,k D F E,k D F G,k B G L,k F K I,k F K L,k A F E,k D F T,k E F I,k F D A,k F K J,k B Q J,k E O L,k D B A,k D B B,k F T E,k F L S]),
  ([N M O R,N K M O,P M O Q,P E F J],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A Q,k D B Q,k D D O,k F O J,k B K T,k B T T,k E J J,k F D Q,k D S T]), ([P B D L,P E F J,P R S T,P M O Q,N D G K],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T T,k A D F,k A A J,k B L Q,k F O J,k B R J,k B S D,k B E L,k B I J,k B T T,k E F B,k A B E,k A G L,k A G M,k E J G,k A B I,k B L T,k B R Q,k F D A,k B K J,k F O L,k G A A,k B D M,k E D K,k E F G,k F T E,k B D L,k B G T,k F E B,k D T G,k D L B,k D D Q,k F O E,k A M A,k D S A,k F F J,k B G K]),
  ([P E F J,P M O Q,P R S T,N D G K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G A B,k A A J,k B L Q,k F O J,k B R J,k B S D,k B K T,k B T T,k E F B,k E J J,k E K G,k F D E,k F D G,k B K J,k A F I,k A F O,k A D Q,k A D T,k B I J,k A G L,k A G M,k B I M,k B I O,k F D A,k F O L,k G A A,k B D M,k E D K,k E F G,k F T E,k B D L,k B G T,k F E B,k D T G,k D T B,k D D Q,k F O E,k A M A,k D S A,k F F J,k B G K]), ([P M Q R,P D G I,P R S T,P D E F,P I K O,P D G L],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k F T K,k E B T,k E F I,k A A J,k F O F,k B M K,k B S D,k B S Q,k F O E,k E T O,k F K I,k E A F,k D R D,k F S Q,k B T A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N B D G,N B D L,N E F J,N L M O,P M Q T,P R S T,P G I M,N D G K],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B J E,k B I J,k B E A,k B G G,k A A J,k B B O,k B L B,k B M K,k B S D,k A G L,k E A L,k B D T,k A E R,k A G Q,k B L T,k B M A,k G A E,k A T M,k D D Q,k D K D,k E B E,k E B Q,k B Q E,k B S S,k F Q S,k E J R,k B S G,k B E S,k D S F,k E G M,k B J M]), ([N D F I,P L M Q,P M Q T,N L M O,P A B D,N A D L],[k A A D,k A A R,k A M D,k B L B,k A M B,k B F K,k B I B,k A B Q,k D E L,k B G B,k F J S]),
  ([P L M Q,N E F I,N G M O,P F I M,P M Q T,N L M O,P A B D,P B D G,P G L M,P D L M,P Q S T],[k A A K,k F M F,k D K D,k E B Q,k A A J,k D F J,k G A G,k D T Q,k E Q B,k F Q S,k B O A]), ([P A B D,P B D G,P D E F,N G M Q,P D E I,P G L M,P Q S T,N A M Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k D F B,k E I S,k A S S,k A A J,k B B O,k F O J,k A M D,k B L B,k B M K,k A S R,k B T T,k A M B,k D R D,k E M F,k A O K,k B Q K,k A O J,k A T M,k E M E,k B O O,k F I E,k F I G,k F I J,k D E I,k D R J,k E M D,k B I B,k F M G,k E R S,k F Q Q,k B O A]),
  ([P B D G,P G L M,P R S T,P D E F,N G M Q,P D E I,N A M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B E A,k A A J,k E F F,k F O J,k B M K,k B D T,k D B G,k B R A,k D R D,k G A J,k B E E,k E M G,k D M S,k D M T,k F S Q,k B T A]), ([N L M Q,P D E F,P R S T,N D G K,P D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A Q,k D D Q,k B L Q,k F O J,k D M F,k E E M,k F K I,k B K T,k G A K,k B I J,k E J L,k A G L,k G A E,k B L T]),
  ([P G L M,P D G L,P L M Q,P R S T,P M O Q],[k A A E,k A A K,k E B E,k E B B,k A A J,k D D O,k F T E]), ([N L M O,N B D G,P R S T,N E F J,N D G K],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k B E L,k B I J,k D D O,k B E A,k B A D,k B G G,k A A J,k B L B,k B M K,k B S D,k A F T,k A G L,k B D T,k B S E,k F T E,k A E R,k A G Q,k A E T,k B L T,k A G S,k E A L,k G A F,k G A L,k G A E,k D F T,k E O F,k E O K,k E Q M,k B T D,k B Q B,k E B K,k F Q S]),
  ([N B D L,P E G L,P B E G,P M O Q,P L M O,N E F J,P J K M,P F G L],[k A A A,k A A D,k A A M,k A A O,k A A Q,k A A R,k F O J,k B M K,k B K T,k E J R,k E K Q,k B E S,k D K A,k E G M]), ([N B D G,P M O Q,P R S T,N D G K],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B E L,k G A D,k B I J,k E F J,k A A J,k B B O,k F O J,k B L B,k B S D,k B G G,k G A O,k A F T,k A G L,k A G M,k D B G,k B O E,k B R A,k A G Q,k A E R,k E F G,k B M A,k B R Q,k E B B,k A T M,k F O L,k D B Q,k F D M,k F G F,k F G G,k E A J,k B A K,k B T O,k B A J,k B S G,k D S F,k E T A,k B J M,k G A Q,k D F S,k D G D,k D G G,k E O G,k F R I,k F S R,k B O D,k F A K]),
  ([P J K M,N I O R,P A B D,P R S T,P D F I,N F I R,P B D L,N D L M,P D E F,N M O R,P D E I,P M O Q,N G L Q],[k A A A,k A A M,k A A O,k A A Q,k A A R,k A T A,k B B O,k F O J,k A S T,k B T T,k E O L,k F G F,k B Q K,k F K K,k A T M,k B T O,k E O G,k B O A,k B O D,k E S R,k F R I,k D G G]), ([N I O R,P D F I,P A B D,P R S T,P B D L,N F I R,P M O Q,N G L Q,N D G K,N M O R,N D L M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G A B,k G A R,k B D J,k A S S,k B S D,k B G G,k A S R,k D E S,k A E T,k G A S,k D B Q,k F K L,k F O L,k E M M,k B L K,k B Q O,k F K J,k B A I,k B T G,k D R L,k B O A,k B O D,k E S R,k F R I,k D G G]),
  ([P I L T,N G L T],[k A A I,k A A R,k A R D,k B S D,k A R E]), ([P D F I,P A B D,P R S T,P B D L,N I O R,P M O Q,N G L Q,N D G K,N M O R,N D L M,N G O R],[k A A M,k A A O,k G A R,k G A T,k B B O,k F A B,k B L R,k D F K,k A S E]),
  ([P A B D,P D G L,P B D L,P M O Q,N D G K,N M O R,N D L M,P R S T],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k B M G,k F T S,k G A R,k A S S,k A A J,k A M D,k B L B,k D F E,k D F G,k E E T,k A M B,k F M E,k G B A,k A O S,k F R T,k A O J,k G B B,k B I B,k D E G,k D E O,k F I E,k B L I]), ([P D G L,N M O R,P M O Q,P R S T,N D L M,N D G K,P B D L],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B D K,k G A D,k G A R,k G B D,k A A J,k F O J,k B M K,k B R I,k D B G,k A A T,k B E E,k B R A,k F O K,k D M T,k B E S,k E O M,k B R B,k D B Q,k E M O,k F K L,k D O B,k D Q A,k F S R,k B T A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P B D F,P A B D,P M O Q,P L M O,N E G L,N M O R,N E F I,P I K O],[k A A A,k A A D,k A A I,k A A M,k A A O,k A A Q,k A A R,k A T I,k B M R,k F O J,k B K B,k B L B,k A M S,k D E M,k B M E,k A D I,k D E G,k D E J,k D E O,k F I M,k F I Q,k B L I,k B L D,k F I E,k F O L,k D F E,k D B Q,k E M K,k E M S,k E G R,k D L L]), ([P L M O,P B D L,P R S T,P M O Q,N D G K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T S,k B B S,k D O J,k G A B,k A S S,k A D G,k A A J,k B B O,k F O J,k A M D,k B M K,k B S D,k B B R,k B G G,k A S R,k E E T,k E F G,k B M E,k B R A,k A K E,k A M B,k E O F,k A O S,k G B E,k A K Q,k B T B,k A O J,k A F I,k A G Q,k E M G,k B G L,k E M E,k B E E,k E M F,k B O O,k D G D,k B Q J,k B Q K,k F I J,k A T M,k E M D,k G B F,k B I B,k D T K,k B M L,k F O L,k D B Q,k E M L,k E M S,k A R F,k A S G,k E E B,k E E J,k B O A,k F A K,k E S R,k B O D,k D G G,k F R I]),
  ([P E F I,P A B D,P M Q T,P B D G,P G I M,N M Q R,P D E F,P F I L,N D L M],[k E M D,k E O G,k D F G,k B T Q,k F L Q]), ([P D G L,N E F I,N D L M,N L M O,P R S T,P A B D,P B D G],[k A A D,k A A K,k A A R,k D F B,k D F G,k A A J,k A M D,k B L B,k B S S,k G B A,k A M B,k D E G,k F R T,k B I B,k B O A,k E Q I]),
  ([P D F I,N M Q S,N E F I,P M Q T,N L M O,N D L M],[k A A I,k A A K,k E Q I,k B A D,k A A J,k B O A,k B M S,k F Q S,k D T Q]), ([P A B D,N L M O,P L M Q,N D L M,P R S T,P B D G,P D E F],[k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k B M G,k B E A,k E F I,k B A D,k A A J,k B A F,k A M D,k B L B,k B D T,k B S E,k F T E,k B T J,k A M B,k G B I,k G B J,k B L S,k D L O,k E E I,k G B K,k B I B,k D E L,k E G R,k F J S,k B L J]),
  ([P B D L,P M O Q,P R S T,N D G K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G A B,k G A R,k G B G,k F O A,k A A J,k B L Q,k F O J,k A M D,k B L B,k B M K,k B R J,k B G G,k D D O,k B B E,k B R A,k A K E,k E F B,k F T E,k A S B,k A K Q,k B O K,k B G L,k G A L,k D O M,k E F I,k E O F,k E Q J,k G B L,k B T D,k B E E,k B E I,k D O E,k E M G,k E O M,k A I L,k D B R,k B S S,k F L S,k D M G]), ([N D L M,N E F I,N D G L,P M O Q,P I K O,P R S T,N B D L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k B E Q,k B J E,k A A J,k F O J,k A M D,k E F G,k B K T,k A M B,k E J J,k E K Q,k A F I,k D B Q,k G B F,k F O L,k B I B,k B M L,k D T K]),
  ([P L M O,P M O Q,P R S T,N E F I,P D I M,P G L M,P A B D,P B D G,P D L M,N E G L,P I K O],[k A A A,k A A B,k A A K,k E D L,k F K O,k E S E,k A A J,k F G E,k D F K,k D F M,k E B O,k F M I,k F M K,k G B F,k F A E,k B I B,k B M T,k F A B,k D T M,k B O D,k F R K]), ([P M O Q,N D G K,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G A D,k G A R,k G B M,k A S S,k B E A,k A A J,k F O J,k A M D,k B M K,k B G G,k A D Q,k A S R,k B D T,k B A O,k B G E,k B K T,k A K E,k E M B,k B O F,k E G B,k A E O,k E J J,k A K Q,k A O J,k A E M,k A F I,k B G L,k E M E,k A E A,k E M F,k G A L,k B O O,k B J D,k B Q J,k B A F,k F I E,k F I J,k E R K,k A S I,k E M D,k D F I,k G B O,k A I K,k A J B,k G B Q,k B A D,k D B F,k B M S,k E E L,k F T E,k G A I]),
  ([P D F I,P B D G,P D I M,P A B D,P R S T,N E F I,P F I O,P I O Q,P I M O],[k A A K,k A A R,k E R S,k A A J,k F G R,k D F M,k A R L,k F M K,k D F K,k E Q R,k F A E,k B M T]), ([N D G L,N E F I,P R S T,P D L M,P A B D,N M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A S S,k A J L,k D D M,k B M R,k B G F,k A A J,k B B J,k E F F,k B B O,k F O J,k A K A,k A M D,k B L B,k A S R,k A J M,k B A E,k E R I,k D B G,k D B K,k B K T,k A K R,k A M B,k A M S,k A J E,k A J D,k A S L,k E J L,k A K Q,k E M E,k E B M,k D F K,k B G L,k B O Q,k B O A,k E M F,k E Q Q,k A Q D,k B Q K,k A T M,k G B S,k B I B,k D E L,k D E Q,k F J R,k F K A,k F T B,k E T R,k B Q Q]),
  ([N E F I,P A B D,P R S T,P D L M,N D G K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k G B R,k A J L,k A A J,k E F F,k A M D,k B M K,k B B J,k D D M,k G B T,k D B G,k A M B,k E R J,k F O I,k A J M,k D F S,k B J I,k A J B,k E B R,k A D Q,k E J R,k B I J,k B T A,k A G L,k E B F,k A J A,k F T B,k F O R,k D B S]), ([P D G I,N B D I,N L Q R,P R S T,N D G K],[k A A A,k A A G,k A A M,k A A Q,k A A R,k F T S,k A G L,k G B R,k E F F,k B I M,k B I Q,k B B J,k D D I,k F Q A,k A T M,k F O I,k F G K,k D B S,k E A O,k F T B]),
  ([P A B D,P D L M,N D G K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k F T S,k G B R,k G D A,k A J L,k E F F,k F O G,k F O J,k B B J,k D D M,k D D I,k B K T,k B T T,k B B G,k E R J,k D F S,k F G O,k E J J,k A J Q,k A D T,k E B S,k G D B,k B I J,k A D Q,k A F I,k E M D,k F D E,k B G G]), ([P D L M,N D G K,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k G B R,k G D D,k A A J,k E F F,k F O J,k B B J,k D D M,k B E E,k B E L,k D B G,k B G E,k B R A,k F O I,k A J M,k E G B,k E M G,k E B R,k D O O,k A I I,k D M T,k F T B,k A I F,k D B S,k F K R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B D,N D G K,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B E L,k F T S,k G B R,k G D E,k A A T,k B E B,k B E E,k A A J,k E F F,k B B O,k B L Q,k F O J,k B M K,k B B J,k B E Q,k E O I,k D B G,k D D I,k B L R,k B R A,k F O I,k B E S,k A S E,k E M G,k D Q D,k D M T,k F G M,k D Q B,k F L T,k F M E,k F T B,k F I R,k D B S,k B R D,k E M O,k E R A,k F K R,k D O Q]), ([N G I K,N F K R,N I L T,P R S T,P D E F,N D G I],[k B L L,k E L Q,k F R R,k B O R]),
  ([P D G L,P B D G,P R S T,N M O Q,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A D Q,k F T K,k F T S,k D F D,k D F E,k D F G,k A S S,k A D E,k A A J,k B B J,k E F F,k B B O,k A M D,k B L B,k B S D,k B S Q,k G B A,k A S R,k F M E,k F O I,k D D I,k B S R,k A M B,k D E S,k F L T,k F R T,k F G M,k A S E,k F T B,k D E G,k D F K,k D B S,k B I B,k E T T,k F A A,k F A B,k A L F,k A M L,k B I A,k B I I,k A F J,k A G F,k F E F,k F I S,k B G G,k B I F,k F A D,k G D G,k F K J,k B T G,k D R L,k B O A,k B O D,k F R I,k F R M,k D G G,k E S R]), ([P F I K,P I K O,P A B D],[k A A D,k A A M,k A A R,k D T K,k F I M,k A M D,k B L B,k A M B,k D E J,k B I B]),
  ([P B D G,P A B D,N M O Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A B B,k F T Q,k G D I,k A S S,k A D D,k A A J,k B B J,k E F F,k B B O,k F O J,k A M D,k B L B,k A S R,k A B G,k F O I,k D D I,k B K T,k B R A,k B T T,k D A L,k A M B,k F G K,k F G O,k E J J,k E M G,k D K S,k E E B,k A F I,k B G O,k A K Q,k F D E,k F D S,k B G L,k B G G,k E E J,k E M F,k E M D,k B Q J,k B Q K,k B O A,k G D J,k A T M,k B M L,k F O R,k D B S,k F T B,k D T S,k F J R,k B I B,k D E L]), ([N D G K,P R S T],[k A A D,k A A G,k A A M,k A A O,k A A R,k F T S,k G B R,k G D F,k E F F,k B B O,k G D K,k D D I,k B I J,k F G K,k A G L,k A I A,k B M A,k A G T,k A T M,k D F R,k E T A,k G D B,k E B S]),
  ([P B D L,P A B D,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k G D L,k A A J,k E F F,k B S L,k B S Q,k D B G,k D F A,k E T B,k D G D,k B I J,k D G G,k F R I,k F S R,k B S J,k F A L]), ([P D E F,N B E I,N A D G,P F I K],[k A A A,k A A B,k A A D,k A A R,k A M O,k A S S,k A M D,k B M K,k D R R,k A S R,k A M B,k D R L,k A K G,k B J I,k B E T,k E F M]),
  ([N M O Q,N B D L,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k F T Q,k G D L,k A S S,k B B J,k E F F,k B B O,k F O J,k A M D,k B F T,k B K B,k B S L,k B S Q,k A S R,k F O I,k D B G,k D D I,k B S R,k B K T,k A M B,k E J Q,k D J J,k E A T,k E T B,k A S E,k E J J,k B I J,k A B O,k F T B,k E B S,k D B S,k F Q A,k B R Q,k E A D,k B Q J,k B T G,k E K B,k E K F,k G D O,k B F D,k A B K,k B G G,k A B F,k F E F,k F E I,k D G S,k D I T,k B J M,k E F L,k D R T]), ([P F I K,P E F J,P R S T,N A E F,N B D L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k G D L,k A M O,k A S S,k A A J,k E F F,k B B O,k F O J,k A M D,k B K B,k B R L,k A M F,k B S Q,k D R R,k E K G,k A S R,k B D S,k D B G,k B S R,k B K T,k A M B,k A I G,k E T B,k B E B,k E K F,k B D R,k A S E,k E J J,k E B L,k E B S,k G D J,k B F D,k E B A,k A B F,k F Q F,k B K K,k F F K,k F G B,k D G S,k B J M,k D R T,k E F L,k D I T,k D J B,k F G A,k F S R]),
  ([N D E F,N B D L,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k G D L,k G D Q,k B E B,k B G G,k A A J,k F O J,k B R J,k B S L,k B S Q,k B K T,k B T T,k E F B,k D F A,k E T M,k E J J,k D K R,k E K G,k B I J,k E B T,k G D R,k B K J,k D D Q,k B T G,k E A D,k B R Q,k F O L,k G A A,k E F G,k F T E,k F E B,k D T B]), ([P M O R,P B E G,P A B E,N B D L,P R S T],[k A A E,k A A G,k A A K,k A A M,k A A O,k F T K,k G D L,k A A J,k B S L,k B S Q,k E F G,k F T E,k A I E,k E T M,k B J E,k E B T,k D D Q,k D K D,k E B E,k E G M,k B Q E]),
  ([P E F I,N K M O,N B D L,P R S T,P I O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k G D L,k G D Q,k G D S,k A A J,k F O J,k A K B,k B S L,k B S Q,k B K T,k B R A,k B T T,k A E S,k A I E,k E T B,k E T M,k D R R,k E B S,k E B T,k B Q L,k B T K,k D D Q,k A K K,k D R Q,k E J S,k G A M,k D R S,k F R T,k B E S,k B S G,k D S F,k B J M,k G D T,k D A I,k D B Q,k E K Q,k F D M,k D K A,k E G M]), ([N F I K,N B D L,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k G D L,k G D Q,k A M Q,k A A J,k B B O,k B T G,k F O J,k B M K,k B S L,k B S Q,k B T I,k B T T,k A I E,k E J Q,k E T M,k A T M,k B I J,k E B T,k E A D,k D D Q,k B R Q,k G A M,k F O L,k G E A,k B J I,k E J R,k B S S,k F G G,k E F G,k D B Q]),
  ([N B D L,P R S T],[k A A A,k A A B,k A A M,k A A O,k A A Q,k F T K,k G D L,k G D S,k G E B,k A S S,k F O J,k B S Q,k A S R,k B G E,k D J J,k E G B,k G D O,k G D J,k E K B,k B Q J]), ([P M O Q,N M O R,P D G J,P I K M,P B D L],[k A A A,k A A E,k A A M,k A A O,k A A Q,k D D O,k F O J,k F O L,k D O J,k D A L,k D B Q,k E O R])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N M O Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T K,k G D L,k G D Q,k A S S,k B B J,k A M D,k B M K,k B S Q,k G D M,k A S R,k F O I,k A M B,k D J J,k D M O,k E A T,k E T B,k B E B,k A B A,k E F K,k F T B,k D O R,k B F G,k B F O,k D B S,k D R L,k F Q A,k B T G,k B R Q,k D Q Q]), ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k F T K,k G D L,k G E D,k G E F,k A S S,k A A J,k A M D,k B L B,k B M K,k B S Q,k G D M,k A S R,k A M B,k A I G,k D J J,k D M O,k E T M,k B E B,k A G E,k A B A,k B E K,k E F K,k E B T,k E A B,k B F G,k B F O,k D D Q,k B F R,k D R L,k B T G,k D Q Q,k B R Q,k G E E,k E F G,k F T E,k E Q D,k D O M]),
  ([P D G K,P B D M,P D E F,P E F I,N J K M,P M O R,P I K M,P B D L,P L Q S,P G K O],[k A A A,k A A G,k A A M,k A A O,k A A Q,k A A R,k D R M,k E T B,k E T M,k B B L,k F O J,k A M E,k D O S,k D O T,k D D A,k B S O,k D B R,k F T D,k E A R]), ([P D L Q,P D L M,P I K O,P B D L,P D E F,P E F I,P M O R,P L Q S],[k A A A,k A A G,k A A M,k A A O,k A A Q,k D O S,k D O R,k F O J,k B T K,k D D A,k D R O,k F T D,k F O E,k D O L]),
  ([P D L M,P E F I,P D G I,P D E F,P I K O,P B D L,P M O R,N J K M,P I K M,P G K O],[k A A B,k A A D,k A A M,k A A O,k A A Q,k A A R,k G E G,k A E D,k E A D,k B B L,k F K D,k B F T,k B R T,k B A S,k B T S,k D D E,k D R R,k F Q M,k G E I,k G E J,k A J Q,k F O E,k D J F,k D M I,k D R O,k A B O,k F I J,k B F L,k B O O,k A F B,k E J E,k E S M,k B E S,k B K A,k E F S]), ([N I M Q,N E F O,N D G K,P D G I,P G I M,P L M Q,N F I M],[k A A G,k A A M,k A A O,k B T Q,k F I K,k D M A,k A Q F,k B O O,k E I O,k A Q E,k E G A,k B F R]),
  ([P I M Q,P L Q S,P B D L,P M O R,P D G I,P G I M],[k A A A,k A A M,k A A O,k A A Q,k E A K,k E S T,k F O J,k D O S,k D D A,k F T D]), ([P D L Q,P D G I,P D E F,P I K O,P M Q R,N J K Q,P B D L],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k A A R,k G E G,k D O R,k E A D,k B M K,k B S D,k B D A,k B T K,k F O S,k B R T,k F G D,k B D B,k D D E,k F O E,k F Q M,k D M I,k D R O,k D G F,k B F O,k E F K]),
  ([N L M Q,N D G K,N F I K,P D G I,P D E F,P B D L,P M O R,N J K M,P D G M],[k A A B,k A A D,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k A G M,k B A M,k B B L,k B L Q,k B T G,k A F T,k B M K,k B S D,k B R Q,k B R T,k B A S,k B M D,k F K I,k F O E,k A E T,k A G Q,k D D E,k A I D,k A I J,k D R D,k D M I,k E A E,k D S Q,k F Q M,k A E D,k G E K,k B E K,k D D G,k A K I,k D G L,k B O O,k F B T,k F I E]), ([P D G I,P D E F,N F I K,N L M O,P B D L,P M O R,N J K M],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k B A D,k B B L,k B B O,k B T G,k A F T,k A M E,k B M K,k B R K,k B S E,k B A S,k B T I,k E A D,k A E T,k B S Q,k A G S,k D D E,k B R T,k D S Q,k F Q M,k G E M,k A T E,k A T J,k B A Q,k D B R,k E B J,k G E O,k E T B,k G E Q,k A J Q,k E O F,k E Q D,k F I G,k G E L,k B O O,k E O G,k A K I]),
  ([N I M Q,P G M Q,P A D G,P L M Q,N L M O,N J K M,P I K Q],[k A A G,k A A M,k A A O,k A T J,k B B O,k B A R,k D B R,k D D B,k E E G,k F L J,k F S T,k B L S,k D J Q]), ([N E F I,P L M Q,N L M O,P L Q S,P M O R,N F I K,N D L Q,P A D G,N J K M,N F G M],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A K J,k B M M,k A M Q,k B A D,k B B L,k F O J,k B L B,k B O O,k B M S,k B Q T,k D D A,k F I G,k G E S,k A O F,k E S Q,k A O E,k B I B,k E L O,k B E E,k D E G,k D E K,k D E L,k F I A,k F J F,k F T D,k D L R,k F J T,k E G R,k A Q I,k B L J]),
  ([P L M Q,P L Q S,N D L Q,P D E F,N D G I,N L M O,P M O R,N F I K,N J K M],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k A J Q,k B F M,k B A D,k B B L,k B T G,k B A F,k F O J,k B L B,k B M K,k B L M,k B A S,k B Q T,k B T J,k D D A,k E O F,k D D E,k G E T,k E M D,k E O G,k E S G,k D J K,k B S S,k F K B,k D R F,k D R G,k E L Q,k E L R,k B O O,k B E E,k E Q K,k F G T,k F I K,k D E G,k F L A,k B I G,k F T D,k F J B,k F L R]), ([P E F K,P L Q S,P I K O,P D E F,N D G I],[k A A A,k A A B,k A A D,k A A I,k A A M,k E L Q,k A T B,k B F M,k E L M,k F K J,k A T D,k D J O,k B O F,k E M E,k A O J]),
  ([N A G M,N L M Q,P A B D,P B D L,P G L M],[k A A E,k A A M,k A A O,k E I L,k A B T,k B M F,k E R M,k E G T,k B J D]), ([P L Q S,N D L Q,P D E F,P B D L,N F I K,N J K M,N L M O,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E R,k A M Q,k B A M,k E E O,k D A M,k B B L,k B T G,k A M E,k B L B,k B M K,k B F M,k G F A,k B Q T,k G F B,k B S Q,k B B G,k D D F,k F O E,k B O O,k F K I,k B A R,k F G T,k F I J,k D R D,k D R O,k F I E,k B F O,k B J I,k B M Q,k A S Q,k D J O,k A S A,k E M G,k B E E,k G F D,k D L S,k F I G,k D E I,k D K M,k D K O,k E K S,k B I B,k A S D,k F L K,k F M G,k D B T,k B O B,k D D D,k D G L,k B A A,k F B R])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D L Q,P D E F,N L M O,N F I K,P B D L,N J K M,P M O R],[k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k G E G,k G E R,k G F E,k B B L,k B T G,k B R L,k B I J,k B D F,k B T L,k B A S,k F Q L,k D D E,k B R E,k F Q M,k F A M,k B L L,k B M O,k B E E,k F K B,k E M D,k D F B]), ([N I K R,P B D G,P F I L,P D E F,N L M O,N F I K],[k A A M,k A A O,k A A R,k B M O,k B T G,k B R T,k D R O,k E M D,k F K B,k F O E,k D M Q]),
  ([P D E F,N J K M,N L M O,N F I K,P B D L,P M O R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k G E G,k G E R,k G F F,k B B L,k B T G,k B F M,k B I J,k D O R,k B A S,k B Q T,k B T K,k D D E,k G F G,k F Q M,k D G F,k B E E,k E L R,k E M G,k F K J,k D J O]), ([P G I K,P L Q S,P D G L,P I K O,N D G K],[k A A D,k A A M,k A G M,k F K J,k B F M,k D J O]),
  ([N D G I,P E G I],[k A A D,k A A K,k A F E,k B I J,k E J A,k A D D]), ([P L Q S,P E F J,P G K O,N L M O,P I K O,N J K M,P I K Q,P A B D,P B D L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A B E,k D G F,k B A D,k A D F,k A D G,k F O F,k F K D,k F O J,k E T B,k B S E,k A B I,k E S O,k B B A,k B T T,k A L S,k B A T,k F D E,k B G T,k A F I,k G F J,k F D A,k G F K,k D E S,k E S T,k E J G,k A T J,k B K J,k D B R,k F E B,k D T F,k D L A,k F F J,k F O E,k B G K,k D S A]),
  ([N J K M,N F I K,P B D L,N L M O,P M O R],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G F I,k A D G,k B B L,k B B O,k B T G,k A M E,k B E B,k B G G,k B A S,k B T S,k B T I,k B S Q,k D D E,k F D E,k G F L,k A F I,k F Q M,k B R T,k E A D,k F K B,k B I J,k D F B]), ([P D G L,P G M Q,P G L M,P B D G,P A D G,P G L Q],[k A A E,k A I L,k D M Q,k D J R,k D D Q]),
  ([N L M Q,P G M Q,P A B D,P B D L,P G L M],[k A A E,k A A G,k G F D,k D D Q,k D L S]), ([P Q S T,P A B D,P F I M,N D L Q,N I M O,P I K R,P D I L,P L M Q,P G L M,P G L Q],[k A A A,k A A D,k A A M,k A A O,k A A Q,k A A R,k G E G,k E E I,k A I O,k F O J,k A M D,k B L B,k B B A,k A M B,k D D E,k F Q M,k F Q R,k D L R,k E R R,k E G S,k B I B,k B I S,k D E L,k E G R,k F J T,k E R E]),
  ([P B D F,P L M Q,P J K M,P M Q S,N A G L,P A B D],[k A A A,k A A D,k A A M,k A A O,k A A Q,k A A R,k E G R,k F O J,k B L B,k B M E,k D E K,k E M K,k F J L]), ([P G I K,P B D G,P M O R,N L M O,P B D L,N F I K,P A D G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k G E G,k G F M,k A M Q,k B A D,k A D G,k B T G,k F O J,k F O I,k A Q R,k E D R,k F K B,k F K J,k F K M,k B B A,k B R A,k B T T,k D D A,k G F O,k D D E,k A F I,k E M G,k F D E,k B E E,k B G Q,k B G G,k G F Q,k B A F,k D F T,k B M B,k B T J,k E M D,k G F G,k B M S,k F Q M,k D G F,k G F R,k D D L,k D E D,k F E M,k D L M,k G F S,k B I B,k E Q I,k B O A,k F M L,k F R Q,k D F O,k F B E]),
  ([N D G L,P M Q S,P A B D,P B D G,P L M Q,P M R S,P D F I,N D L Q,N F I O,P F I L,P D E F,N L M O],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k E M D,k B L S,k B A D,k F O J,k B O A,k E E G,k E E I,k B M S,k D D A,k D T O,k D T R,k F R Q,k F R L,k B A L,k F M O,k B O B,k D F O,k F B E]), ([P M Q S,P D F I,P B D L,P A B D,N F I O,P D E F,P G M Q,P G I Q,P G I S,P B D G,P L M Q,P M R S,N D L Q,P F I L,N L M O],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k D E T,k D F I,k G G A,k B A D,k F O J,k D F F,k D F G,k B L M,k D D A,k A R B,k F L E,k F L J,k F M D,k F L A,k B T Q,k E O B,k B O A,k B O B,k F R J,k F R Q,k D G J,k F B L]),
  ([N B D F,P G M Q,P B D G,P A B D,P D E F,P F I L,P I K R,P M O R,P B D L,P G I Q,P L M Q,P M R S,N L M O,P I O Q,N D F K],[k A A A,k A A D,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k A B B,k A D L,k D F T,k B I G,k B A D,k A T R,k F O J,k B M K,k E Q L,k G D J,k B B A,k A Q G,k B I D,k G F I,k D D E,k E Q I,k F O I,k F I T,k F Q M,k D G F,k E S F,k G G B,k F J A,k D E D,k F J D,k F Q R,k D I I,k E S I,k E S Q,k B J L,k B M S,k E L J,k E M D,k F J B,k D F G,k F L R]), ([P L M Q,P A B D,P J K M,P M O R,P I K R,P F K O,N L M O,P B D G,P D E F,P B D L,P M R S,P I O Q],[k A A A,k A A D,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k D F T,k B A D,k B A F,k F I J,k F O I,k F O J,k B L B,k B M K,k F G T,k E Q K,k B M B,k B B A,k E O F,k D D E,k F I G,k F Q M,k G G D,k D G F,k D E G,k D E M,k B S S,k F I E,k B L F,k G F R,k D E D,k D L M,k G F S])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D G I,N F I K,P M O R,N L M O,P M R S,P B D L],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G F K,k G F M,k A M Q,k B F M,k B I J,k B B O,k B T G,k F O J,k A M E,k B L B,k B M K,k G F T,k B T I,k B B A,k B R A,k B T T,k D D A,k B S Q,k B L L,k A T M,k D D E,k E L R,k F D A,k F Q M,k B E E,k B G G,k D G F,k E L Q,k B O O,k F G T,k F I J,k G G E,k F K I,k F O E,k D F B,k D R D,k G F Q,k D R O,k A I M,k F I E,k F I G,k B J I,k A S Q,k D E I,k D R I,k D R J,k E K S,k B I B,k A S K,k F L K,k F M G,k E R S,k D D T,k B O B,k B O A,k D G L,k F R Q,k F B R]), ([N L M Q,N Q S T,P G K O,P B D L,P D G I,P D G M,P D E M,P I K O],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k D D Q,k A T O,k E A D,k F K I,k F O E,k F K D,k F O J,k D T F,k A T M,k A I J,k D M I,k E A E,k B B A,k B T T,k D D A,k F F J,k A E D,k D D T,k F S B,k B A T,k B G K,k D O T,k D D L,k D S A,k E T L,k E T M,k F D A,k B Q B,k B E L,k B O K,k F R Q,k D G L,k F G S,k F B S]),
  ([N Q S T,P D G I,P B D L,N I M Q,N L M O,P J K M,P G K O,P I K O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k D B M,k A D F,k F K E,k F O M,k F K D,k B M K,k A G S,k B K T,k B R A,k B T T,k D D A,k A G Q,k E K I,k A O O,k A D M,k G G G,k A O M,k D O L,k D Q L,k D Q R,k E O M,k E Q M,k F D Q,k B S S,k B E E,k B S G,k B G G,k F R L,k F R Q,k D R F,k E O F,k E O J,k B O O,k F G T,k F I G,k F B M,k F L M,k D G J]), ([P L M Q,N G M Q,P J K M,P M Q S,P B D L],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k D O L,k A D F,k F O J,k B M K,k D Q L,k B T T,k A O O,k F D Q,k A O M,k B G G,k E O F,k E O J,k F I G,k B O O]),
  ([N F I K,N L M O,P B D L,P M O R,P M R S],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G F M,k G G F,k B A D,k A D F,k B T G,k F O J,k A M E,k B F T,k B M K,k B S D,k B S E,k E A D,k B B A,k B T T,k B S Q,k A G Q,k A G S,k B R T,k D D E,k A D M,k F Q M,k G E M,k F Q R,k G G I,k D O S,k D Q M,k D Q S,k E B K,k E T B,k F F G,k G G J,k B G K,k F K I,k F O E,k D J F,k D M I,k D S A,k A B L,k A B O,k F D A,k B F J,k D R D,k F I E,k B F L,k B O O,k A F B,k E J E,k E S M,k B E S,k B K A,k E F S]), ([N I K O,P G L M,P Q S T,P M Q R,P D E I,P G K O,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k G E G,k A S S,k B K R,k B L T,k B Q J,k B R L,k A S R,k A I T,k E M F,k A I L,k A I J,k A E D,k D O T,k E T J,k E T M,k A G L,k A I D,k B F M,k B I J,k A G K,k D J L,k E I K,k D F B,k F S J,k D I O,k B E E,k B E M,k F Q I,k A D R,k B R E,k E L L,k F A G]),
  ([P D E F,P Q S T,P F I K,N L M Q,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A M O,k D A O,k D A T,k D D Q,k A M D,k B M K,k D R R,k D R L,k A M B,k D R A,k A K G,k B F O,k A M F,k B S Q,k B G L,k F K I,k G G L,k F I M,k F K M,k D K Q,k F L L]), ([P G L M,P E F J,N O Q S,P G I O,P G I K,P M Q R,N D L R,P A B D,P M R S,P E G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k A L E,k E D F,k F O J,k B K B,k B R L,k E D G,k A J R,k B K T,k F K M,k A J T,k E J J,k B L T,k A F I,k D F B,k B I J,k A G L,k E T L,k E T M,k F Q T,k B S Q,k D A G,k E J B,k F F R,k E T K]),
  ([P Q S T,N L M Q,N L M O,P B D L,P M R S,P F I K],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k G E G,k F T F,k G G M,k B B F,k D A S,k D D Q,k B B Q,k A M D,k B K B,k B R L,k A D B,k B E B,k B G F,k B G G,k B B I,k A M B,k A B E,k G D J,k F D D,k D E A,k B I B,k A B D,k A T R,k B R R,k D G I,k A T Q,k B S G,k G G O,k F K F,k F K I,k B T R,k F Q T,k B S Q,k E Q I,k D A G,k E J B,k A B S,k F F R,k D K G,k E T K]), ([N G L M,N Q S T,P B D L,N L M O,N L M Q],[k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k D A M,k B A D,k F K I,k B M K,k B R J,k B S E,k B L Q,k B S Q,k A Q S,k A M G,k D R A,k F O D,k F K Q,k B E B,k D D L,k A T Q,k D F A,k F S B,k B S G,k B I J,k D G A,k E Q M]),
  ([N G K O,P G L M,P M Q R,P M R S,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k G E G,k A R S,k F O A,k B Q D,k B S Q,k B F T,k B M K,k A R T,k B B I,k A M G,k D R B,k A L B,k A M I,k D E A,k F K Q,k B E B,k B G G,k D L F,k A T Q,k D G I,k F S B,k B S G,k G G O]), ([P A B D,P G L M,P M Q T,P B D L,P G K O,N L M O,P F I K],[k A A D,k A A E,k A A K,k A A O,k F T R,k G D J,k D A S,k B L T,k B Q J,k A G L,k B I J,k G F K,k D F B,k A K R,k E M F,k A K Q,k B G L]),
  ([N L M Q,P F I K,P B D L,N L M O,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A Q,k A A R,k G G Q,k A M O,k D A S,k D D Q,k D D S,k F O J,k A M D,k B M K,k D B J,k G G R,k B B A,k B R A,k A M B,k G G S,k B A T,k G G T,k B E B,k B E E,k D R D,k D R L,k D R R,k E M G,k B F O,k B O K,k E F K,k D M R,k D O A,k F S B,k F I D,k D D L]), ([N A B D,P G L M,P L M Q,P F I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k A S S,k B E B,k B E E,k F O J,k A M D,k B M K,k A S R,k B R A,k A M B,k D R L,k E M G,k B F O,k D M Q,k E F K]),
  ([P G L M,P L M Q,P B D L,P F I K],[k A A A,k A A B,k A A K,k A A O,k G I B,k A S S,k A D G,k D F T,k G D J,k A S R,k A I J,k B Q J,k A I L,k A F I,k E M F,k F D F,k B G L]), ([P A B D,N L M O,P B D L,P M O R,P F I K,P L M Q],[k A A D,k A A E,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G D J,k D F T,k G I D,k B B F,k D A M,k D A S,k A D G,k B B O,k B B Q,k A M D,k B L B,k B R J,k B R L,k A T R,k B Q J,k D B D,k B L S,k B S S,k B B E,k E Q G,k A M B,k A T Q,k D E G,k A L S,k B S G,k B I B,k B G T,k E Q M,k E O Q,k E Q I,k A F R,k B I J,k B K F,k B O A,k F E E,k D F A,k D F F,k D F G,k E J D,k D R L,k B G L,k B L O,k B L Q,k B L R,k E Q F,k B G G,k F E B,k F F R,k D A E,k D A G,k F O B,k F Q F,k F Q L,k F L F,k F M A,k D G F,k F T D,k D A F,k E S J,k F M B,k F Q G])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P J R S,P Q S T,P E I K,P B D L,P D E I,N K Q S],[k A A D,k A A Q,k A A R,k B R L,k F Q I,k F Q L,k E S J,k D O S]), ([P Q S T,P L M Q,P B D L,N G L Q,N L M O,P D E J,N D G K,P E I K,P D E I,P G K Q,N G L T],[k A A D,k A A M,k A A O,k A A R,k G E G,k A S J,k A F M,k F M B,k D S Q,k B R J,k B G D,k A F L,k G I F,k A T R,k F O Q,k A G L,k B R E,k D B E,k B F M,k A L O,k E T S,k A B R,k E Q E,k F K T,k A J Q,k D K F]),
  ([N L M O,P M O R,P B D L,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A Q,k A A R,k G G K,k B B F,k D A M,k D A S,k B B O,k F O J,k A M D,k B M K,k B R J,k G I A,k B B E,k D A L,k D D A,k A M B,k G I D,k G I E,k B Q E,k B S S,k B E B,k B E D,k B E E,k A K F,k D R A,k D R E,k D R F,k D R G,k D R L,k D R S,k B S M,k B S Q,k B S R,k B F O,k F G Q,k F L G,k E F K,k E G I,k B L T,k B Q J,k D M M,k D M O,k A G K,k G I G,k B E M,k D D L,k F T D,k D I J,k F L F,k E L B,k F O B]), ([N A B D,N I K M,N Q S T,P M Q S,P L S T,P D G L,N K M R,P F I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A S S,k B E B,k A M D,k B M K,k B R J,k B S D,k A S R,k A M B,k A Q M,k D R L,k D R A,k B F O,k B S O,k B S Q,k E F K,k D O D,k F L F,k F L G,k F O B,k D D L]),
  ([N F G K,N I K M,N Q S T,P M Q S,P L S T,P D G L,P D I K,N D L Q,N K M R],[k A A D,k A A M,k A A O,k A A R,k B S O,k B S Q,k B R J,k E T B,k A G L,k B F M,k D J Q,k F L F,k F L G,k F O B,k D D L]), ([P E I K,P D E I,P M Q S,N K M O,P L S T,N K M R,P B D L,P L Q S,N D L M,N Q S T],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k G E G,k A F M,k E O L,k A S S,k B B Q,k A M D,k B L B,k B M K,k B R L,k B S D,k A F L,k A T L,k B T F,k A S R,k A M B,k A T Q,k A Q M,k D I R,k E M F,k B S G,k G I J,k D G F,k D G J,k E S M,k G I K,k A G D,k D K I,k D R A,k A G B,k B F O,k B F J,k D F A,k F F R,k B I J,k D A G,k E T A,k F Q E,k B T R,k F B J,k F D T]),
  ([P E F J,N G I K,N D L M,P D E G,P L S T,P D E I,P M O R],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A A J,k F O J,k B S D,k B T T,k F D A,k D S B,k E O K,k F R F,k B S E]), ([P D G I,P F J O,N D L S,N Q S T,P I K O,P L S T,P I O Q,N D L Q],[k A A A,k A A I,k A A M,k A A O,k A A Q,k A A R,k E T A,k F O J,k B S D,k B S G,k D D A,k E A I,k F R Q,k F R E,k F B M,k D D L,k F G S]),
  ([P D G L,N D L S,N Q S T,N D L M,P A B D,P M O R,P L S T,P L Q S,P I K O,P I O Q,N D L Q,P D E I],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F B O,k G D J,k E S L,k A A J,k F O J,k B L B,k B M K,k B S D,k F K J,k A M E,k A M Q,k A L J,k B B A,k D D A,k B S Q,k B G S,k B A T,k F T D,k F B K,k F F G,k B G K,k G I M,k B G G,k B O K,k E O F,k E S F,k G I O,k B T E,k B F M,k B I J,k E L Q,k D J Q,k D F G,k D F L,k B O O,k F L I,k F L O,k F G T,k F I E,k F I G,k F R F,k F L E,k D E G,k A I R,k F L J,k B L M,k B I B,k F L A,k E Q B,k B T Q,k E O B,k B O A,k B O B,k F R Q,k F B L]), ([P A B D,P D E I,N G L M,N D L M,P M O R,P L S T,P L Q S,N Q S T,P B D L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k D G F,k D G J,k E E Q,k A D G,k A A J,k B B L,k B B O,k F O J,k B M K,k F S F,k B M E,k B R A,k B T T,k D D A,k A O K,k F T D,k A O J,k G I L,k B Q J,k B Q K,k A T M,k G I Q,k A F I,k A I Q,k E M G,k E M S,k F D E,k B G Q,k B G G,k E M E,k E M Q,k F A T,k B O L,k B O O,k F J J,k F J K,k D B R,k D D L,k F J O,k F E R]),
  ([N D L Q,P I K O,P M O R,P L S T,P L Q S,N B L M,N A B D],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k B E B,k B E E,k A A J,k E T F,k F O J,k B M K,k B E O,k B R A,k E L T,k E M G,k E M J,k B S Q,k D O G,k E T B,k F R F,k B E L,k G F J,k B S E,k E L R,k E L A]), ([P D E I,N Q S T,P L M R,P B D L,P M O R,P L Q S,N B L M,N D L M,N G L M,P L S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k G I R,k D S M,k E E Q,k A A J,k B B L,k F O J,k A A T,k B E E,k F S F,k B R A,k D D A,k B E T,k E O M,k F T D,k G I L,k B Q G,k B Q J,k G I S,k D O R,k B D A,k B Q L,k D B R,k D Q K,k F R D]),
  ([N D E I,P L Q S,P L S T,P B D L],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k A D G,k B E D,k B G L,k B G M,k B K B,k B R L,k D G F,k D G J,k A K Q,k A L G,k F F T,k F B K,k A L A,k E S M,k F F G,k E J B,k B S Q]), ([N G K O,N E K O,N O Q S,P G I O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k G E G,k A S S,k A R A,k B L Q,k B S Q,k B M K,k B R L,k A S R,k A Q M,k D F A,k D R A,k B I J,k B G G,k E T A,k F F R,k F Q T,k D A G]),
  ([N I K O,P A B D,P Q S T,P D E I,P M O R,N A L M,P L S T,N D L Q,P L Q S],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k G E G,k F T F,k A S S,k A A J,k A T R,k B B Q,k B L T,k B Q J,k B T G,k A M D,k B L B,k B R L,k A S R,k A T Q,k A F K,k E S J,k A M B,k E M F,k B S G,k E S M,k E B I,k G J B,k A S F,k E T B,k A G L,k B F M,k B I J,k D J Q,k D F G,k E I M,k F L I,k F M B,k E O T,k F Q I,k B J R,k B Q R,k D A G,k D G T,k F F M,k B E S,k D Q E,k B O A,k E Q B,k F I B,k B I B,k D E G]), ([P D G L,P D E F,N D L Q,P M O R,P A B D,P Q S T,P G M Q,P F K O,P B D G,P L Q S,P I K O],[k A A A,k A A D,k A A M,k A A O,k A A Q,k A A R,k G E G,k D F E,k D F G,k G D J,k E S S,k F O J,k B L B,k F G T,k F I E,k F K J,k F M D,k G B A,k A M Q,k B B A,k D D A,k F L R,k D E G,k B R T,k D D E,k F R S,k B I B,k B I G,k F Q R,k F J B,k E S Q,k E S G,k B M S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P B D F,N A G L,P Q S T,P A B D,P L Q S],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A Q,k A A R,k E G R,k F O J,k B L B,k B M E,k D E L,k A J K,k F J T,k A J J,k E R F,k E G T,k B J D]), ([P D E F,N D G I,N G L M,N D L S,P Q S T,P A B D,P L Q S,N D L Q,P I K O,P M O R,N D L M],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k B D I,k G D J,k G F B,k B I J,k A A J,k B M K,k B D G,k A M Q,k B O O,k E O F,k F I J,k F I G,k G J E,k E M B,k E M D,k F I E,k D L R,k G J F,k B I B,k D T L,k E M R,k F R F,k B M S]),
  ([P E F J,P I K O,P L Q S,P Q S T,N D L M,P D E G,P L S T,P D E I,P M O R],[k A A A,k A A B,k A A M,k A A O,k A A Q,k G I M,k F O J,k F K J,k B T T,k D S L,k F D E]), ([P A B D,P Q S T,N A L M,P B D L,P M O R,P L Q S,P L S T,N G L M,N D L M],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k D G F,k D G J,k G J A,k A D F,k A A J,k F O J,k B F T,k B M K,k B S D,k G J D,k D Q M,k B B A,k A T O,k G D J,k D D E,k A T M,k A M E,k B S Q,k E T B,k F F G,k B G K,k G J I,k B G G,k E O F,k G J G,k A G M,k D E S,k E A I,k E T A,k B R T,k F R F,k A R G,k B S E,k B I L,k E I O,k E S T,k A B O,k F Q R,k E B K,k F I G,k B F L,k B O O,k A F B,k E J E,k E S M,k B E S,k B K A,k E F S]),
  ([P J R S,P A E F,N G L Q,P F I O,P Q S T,P G K Q,P B D L,P D E I,P E I K],[k A A D,k A A R,k F T F,k G I F,k B M K,k B R L,k F M B,k F Q T,k D K L,k F I B]), ([P M O R,P M R S,P B D L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G I I,k A S S,k A A J,k B B O,k F O J,k A M D,k B M K,k B S D,k B B T,k D O K,k A S R,k D L T,k D Q T,k E E F,k F S O,k B M E,k B R A,k D D A,k A M B,k A Q M,k F S S,k G J A,k G I T,k D O S,k G J J,k B E B,k B E E,k B E F,k G I S,k D R A,k E M G,k E S M,k A T R,k B K R,k B L T,k B Q J,k B T G,k B S Q,k B S R,k E B I,k A L R,k A T Q,k D R L,k E T B,k A L Q,k B F O,k B O A,k A G L,k A I D,k B E L,k G J K,k B F M,k A G K,k D O D,k B R E,k B E M,k F L I,k A L M,k F A G,k F A M,k A D R,k E Q A,k E L K,k E I F,k D I L]),
  ([N A B D,N D L Q,N G K M,P E J M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A S S,k B E B,k B E E,k B M K,k B S D,k A S R,k E M O,k A Q M,k E T B,k D R A,k B S Q]), ([P L Q S,P G I O,P M O Q,P Q S T,P E I K,P D I K,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k B D I,k F T F,k D O S,k A S S,k B R I,k B D G,k D B I,k E T F,k A S R,k F O K,k G J A,k A J S,k F O O,k A F K,k E M F,k E S J,k D D K,k E S M,k E B I,k G J L,k B R B,k D D O,k A J M,k E O L,k D B A,k F K L,k G J M,k D F Q,k G J B,k A S F,k E T B,k B I K,k E M M,k D F G,k B Q M,k F M B,k E T G,k F Q J,k B I T]),
  ([P D E I,P A B D,P D I K,P M O Q,N K M R,P F J R,N M O R,N D L M,P E I K],[k A A A,k A A B,k A A D,k A A I,k A A R,k A F K,k E O L,k A S S,k B M K,k B S D,k D B A,k A S R,k D S S,k A Q M,k D I R,k E M F,k F F O,k B F J,k D R A,k B S O,k E A Q,k F K L,k A G L,k D F E,k B I J]), ([P E I J,N K M R,P M O Q,N M O R],[k A A A,k A A D,k A A K,k A A R,k A L I,k A K Q,k A M D,k B K B,k B R L,k A L G,k A K E,k F F Q,k A L A,k G A A,k D S S,k E D D,k E J B,k B S O]),
  ([N I K O,P Q S T,P M O Q,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k G E G,k A S S,k A T R,k B K R,k B L T,k B Q J,k F O G,k B M K,k B R I,k B R L,k B S D,k A S R,k A T Q,k A I T,k F O O,k A Q M,k B S G,k D D K,k G J O,k G J L,k F Q L,k F S D,k D D O,k B R E,k D A G,k G J R,k D O J,k B G L,k E O L,k G J Q,k D B A,k B E B,k B E E,k D R A,k F A F,k B S O,k D O I,k E A Q,k A D R,k A I D,k B E M,k A G K]), ([N A B D,P I K O,P M O Q,N M O R,N D L M],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k B E Q,k B E D,k B E E,k F O G,k F O J,k B R I,k D S Q,k B R A,k F O K,k E M G,k E O M,k B B D,k A D M,k D B Q,k D D K,k F O L,k B Q I,k B R Q,k F S D,k D Q Q,k F K J,k B F G,k D I G]),
  ([N I K M,N E I K,P B D L,P Q S T,P A B D,P M R S,P F J M,P I K O],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k B Q I,k F D O,k G D J,k F O G,k B R Q,k B G G,k A O A,k B L D,k F S D,k D L K,k E A D,k F K J,k A M T,k D G F,k E F O,k G F B,k A I O,k B I F,k B O O,k E R T]), ([P G I K,N F L Q,P M O Q,P L M Q,N D L Q,P Q S T,P A B D,P D I L,P J K M,P F I L,P D E F,P I K O,P L Q S],[k A A A,k A A M,k A A O,k A A Q,k E T F,k F K J,k F O J,k A I O,k D L R,k E B I,k B G E,k B K T,k B R A,k E G S,k E M D,k E I J,k B I R,k E K K,k F D I,k E S B,k G F R]),
  ([N D G L,P I K R,P J K M,P Q S T,P M O Q,N M O R,P A B D,P I K O,P D E F,N D L Q],[k A A A,k A A E,k A A I,k A A M,k A A O,k A A Q,k G E G,k B D J,k G D J,k A I M,k D D O,k F O J,k D D Q,k A M Q,k B A E,k B B A,k B M E,k B R A,k B T T,k D D E,k E M S,k F G I,k F Q M,k D L L,k E E I,k E M D,k G J F,k F Q R,k F D I,k B I B,k E R R]), ([P L Q S,P J K M,P M O Q,P Q S T,P D E F,P B D L],[k A A A,k A A D,k A A E,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k B D I,k F T F,k D O S,k G J S,k E E R,k F O J,k B L B,k B M K,k B D G,k D B I,k B B K,k B B A,k B G E,k B K T,k B M E,k B T T,k A E R,k E S F,k G J A,k A J S,k D E E,k D D E,k F G F,k G J L,k B D J,k D D O,k D D Q,k A J M,k B A E,k F I Q,k E O F,k E O K,k G J T,k E M T,k F G I,k E I I,k B T B,k B T D,k D L J,k E T E,k G K B,k E K J,k B O T,k G K D,k D F E,k D F G,k F K K,k F M D,k B Q M,k F Q R,k E S K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N K M O,P Q S T,P M O Q,P B D L],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G J S,k B B K,k F O J,k B M K,k D E E,k B B A,k B T T,k G J L,k D D E,k D B Q,k D D O,k G A A,k F G F,k B A E,k D O J,k A K D,k B G G,k F G I,k G J T,k B G J,k G K E,k G D J,k E O K,k F Q M,k B M O,k B O T,k E M D,k E A D,k F K J,k B I J,k D F E]), ([P Q S T,P M O Q,P B D L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G J S,k G K F,k F O A,k A A J,k F O J,k B R I,k A T O,k F O L,k B B E,k B B A,k F O K,k B R Q,k D O J,k B A T,k E D B,k E D T,k B B B,k A K R,k F S G,k D D K,k A K Q,k D A A,k G J T,k B G L,k G K A,k D S Q]),
  ([N D G L,P I K O,N D L Q,P M O Q,P A B D,N M O R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k A I M,k G D J,k D D O,k A T O,k F O J,k B R I,k A M Q,k A T M,k B K T,k B R A,k B T T,k F O K,k E J J,k A O K,k B B D,k A F I,k A O J,k D D K,k F D E,k B G G,k E M E,k B O O,k F I J,k E M D,k B M L,k G B F,k F O L,k B I B,k D B Q,k E R S,k F D I,k B O A,k D T R,k B A J]), ([P I K O,N D L Q,N D L M,N M O R,P A B D,N Q S T,P M O Q],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k B M G,k G D J,k B M J,k G K I,k A T O,k F O J,k B F T,k B L B,k B M K,k B R I,k A M E,k A M Q,k E B B,k A T M,k B T T,k F O K,k B S Q,k B B D,k E T B,k D D K,k G F J,k B R Q,k F O L,k D B Q,k G A A,k F G F,k F G G,k B G G,k D E G,k D L G,k D R F,k B I B,k F K K,k F L B,k E S R,k B T O,k B A J,k E O G,k B O A]),
  ([N E F J,P A B D,N D L Q,N Q S T,P M O Q,N M O R,N D L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k B M J,k G K J,k A S S,k B G G,k A M D,k B L B,k B M K,k B S D,k A T R,k B L T,k B Q J,k B T G,k A S R,k A K E,k A M B,k A T Q,k A Q M,k D R L,k A K Q,k D R A,k B O A,k B G L,k B S Q,k D S O,k E M F,k E O L,k E T B,k D B A,k A G L,k F S E,k B F M,k D B O,k D J O,k E S R,k F I B,k B I B,k D E G]), ([P A B D,P M O Q,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G K G,k A S S,k A D G,k B B Q,k F O J,k A M D,k B R I,k B S D,k D B J,k A S R,k D B G,k B B A,k B T T,k A M B,k F O K,k D G F,k A Q M,k D G D,k B A T,k B B B,k D D K,k G J L,k D A A,k D D O,k A J M,k G K J,k G K K,k A T R,k B T G,k D Q F,k E D A,k F D E,k G A A,k A T Q,k A D A,k A F I,k F S E,k B S G,k B I B,k D B O,k E S R,k E T A,k B K F,k B F M,k B I J,k E J D,k D J O,k D F A,k F K L,k A F G,k F D L]),
  ([P M O Q,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G K G,k G K L,k A S S,k F O J,k A M D,k B M K,k B R I,k B S D,k D B J,k A A T,k B E B,k B E E,k A S R,k B B A,k B R A,k B T T,k A M B,k F O K,k A Q M,k B A T,k E M G,k D R R,k D R A,k B B B,k B E S,k B S Q,k D D K,k G J L,k B R B,k D D O,k D O J,k E O M,k G J T,k D B Q,k B T G,k D Q E,k B F O,k E F K,k D M O,k D O A,k E M O,k F K L]), ([N A B D,P E I K,P B D L,P D I K,N I O R,N J M R,P F I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G K M,k A L G,k A M O,k A S S,k B E B,k B E D,k B E E,k B B O,k B B Q,k F O J,k A M D,k B M K,k B S D,k A S R,k D R R,k D S Q,k E M G,k D B G,k D D I,k B B A,k D A L,k A M B,k A Q M,k D R L,k B O I,k B K R,k D D E,k D R A,k B F O,k B O A,k B S Q,k B S R,k E F K,k D M M,k D M O,k D M T,k A G K,k F G M,k B E M,k D K J,k D K K,k E G I,k A D R,k F L G,k D E F,k G J K,k B R E,k E T S,k F A G,k F K T,k E L K,k D I M]),
  ([P L Q S,P Q S T,P A B D,N J M R,P F I K,P D G L,P D I K,P G I O,P E I K,P B D L],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k G E G,k B D I,k F T F,k E B I,k D G F,k G J O,k A S S,k B B Q,k A M D,k B L B,k B R L,k D D K,k B D G,k B D D,k D B I,k D B L,k D D J,k A S R,k A M B,k G J A,k D G E,k A S M,k A F K,k D I R,k E S J,k E Q T,k E S M,k G J B,k A L D,k A S F,k E T B,k B Q F,k A G L,k B I J,k D F G,k D F K,k F M B,k F Q I,k F Q J,k D A G,k A Q B,k F F L,k F G M,k B F J,k D E G,k D R L,k B I B,k B M T,k E Q R]), ([N L Q S,P D G L,N D L O,P F I K,P A B D,P J M O,P I M O,N J M R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k A S S,k B B Q,k A M D,k B L B,k B R L,k D D K,k A S R,k B M I,k A M B,k F Q L,k F Q O,k B L A,k D A G,k B S F,k A E Q,k A Q B,k E R D,k E L D,k B F M,k A F S,k D J M,k F E I,k F G M,k B G G,k D E G,k D R L,k B I B,k B M T,k E R B]),
  ([P D E F,N G L O,P J M O,P O Q S,N J M R,P F I K],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k A M O,k A S S,k B M K,k B S D,k D R R,k A S R,k B O I,k A Q M,k F G M,k D R A,k D R F,k B S Q,k F L G]), ([P G K O,P D G L,P A B D,P B F J,P O Q S,N D L Q],[k A A A,k A A M,k A A O,k E A S,k E E S,k F L G,k B T T,k D F F,k E J G]),
  ([P D G L,N I K R,P B D L,N J M R,P F I K,P E I K,P D I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k G K M,k A S S,k D A K,k A D G,k A T Q,k B B O,k B B Q,k A M D,k B R T,k B S D,k A S R,k B S G,k G K O,k A T T,k D B G,k D B K,k D D I,k B S K,k A Q M,k B S I,k D G D,k G K R,k D G F,k G K Q,k E S O,k E T D,k D E F,k F E J,k F E L,k G K S,k B G J,k B G L,k B G G,k D R T,k D S O,k F E I,k B K I,k D A D,k G K T,k B L Q,k D F A,k B I J,k E R D,k B Q A,k A T K,k F R O,k F S K,k F B M,k D G J]), ([N I K O,P B D L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A S S,k A D G,k A T R,k B L T,k B Q J,k B T G,k B R I,k A S R,k F O O,k G L A,k A F I,k E M F,k F D F,k B G L]),
  ([N D G L,P B D L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G K M,k G L B,k A D G,k B B Q,k F O J,k A M D,k B L B,k A T O,k F O F,k A F I,k D D I,k B B A,k B R A,k B T T,k A M B,k A T M,k D D E,k E M G,k A O K,k F D E,k B E E,k B G O,k A O J,k B G G,k G D J,k F D S,k E M E,k A S M,k B O O,k F I J,k E M D,k B M O,k F D R,k F Q M,k D G F,k E S R,k B I B,k D E K,k F J G,k D E F,k D L R,k G J F]), ([P F J M,N D L Q,P D E F,P Q S T,P I K O,P L Q S,P A B D,P G O Q,P J M O,N G L O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G D J,k F G M,k A A J,k A T O,k F O J,k B L B,k B M K,k F G K,k A M Q,k E D M,k A T M,k B B A,k D E G,k D R F,k D R G,k A R K,k F K J,k E T A,k D D E,k B I B,k F L D,k F L R,k E L Q,k E S R,k B O O,k B O A,k E S S,k E S G,k B I G,k F J B])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P L Q S,N D G K,P A B D,P D E F,P Q S T,P G O Q,P B D L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k F T F,k D G F,k G K G,k G L B,k G L D,k F O J,k B K B,k B S D,k B D D,k D B I,k D A J,k D D J,k G F J,k B R A,k B T T,k D G E,k E T D,k D R R,k E Q S,k G L E,k A K M,k A O L,k B J J,k B G O,k E L R,k D E S,k A D I,k E J E,k B I F,k B O O,k E S S]), ([P G I K,P A B D,P D G L,P I K O],[k A A D,k A A M,k E A D,k F K J,k B I J,k D F E]),
  ([N D G I,P A B D,P G O Q,P B D L,P G K O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k G E G,k G F K,k G K L,k G L B,k G L D,k B F M,k B I J,k F O J,k G L G,k D J J,k D F F,k B B A,k B T T,k B L L,k F L G,k D D E,k F D A,k D E F,k F Q M,k B G G,k G L F]), ([P A B D,P G O Q,P B D L,P G K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G K L,k G L B,k G L D,k G L I,k A D G,k E E D,k F K D,k F O J,k B K B,k B R I,k A T O,k F O F,k G L G,k D D I,k D E B,k D E S,k B B A,k B T T,k A T M,k B R T,k A D I,k D D E,k F Q M,k D G F,k E S O,k E T A,k E T B,k F G K,k F G L,k B I K,k E J G,k B I F,k F E K,k A E K,k B F E,k B K I,k E S S,k B G K,k B K M,k B O O,k E F T,k E J E,k D J G,k B J J,k F R B,k D R R,k F D A,k B K Q,k B G I,k D I Q,k F F S,k E F R,k E S M]),
  ([P D G K,P L Q S,P B D L,P G K O],[k A A M,k G K M,k E A S,k E T B,k D E F,k D O S]), ([P E F K,P D K O,P L Q S,P Q S T,N A B D,P A E F],[k A A A,k A A B,k A A M,k A A O,k A A Q,k E F Q,k F O J,k E L K,k B T T,k D I M,k A O K,k E G J,k A O J]),
  ([P D G I,N A B D,P B D L,P G K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G K M,k G L B,k B E B,k B E G,k E E D,k F K D,k F O J,k B M K,k B R I,k A T O,k E A D,k D D I,k B B A,k B T T,k A T M,k B R T,k D D E,k D R R,k F Q M,k G L K,k B E L,k D M J,k D M L,k F R E,k F G K,k D E F,k B F Q,k B O I,k D O S,k F R B,k E S F,k B R G,k F A I,k G L L,k B O O,k E S S,k F G T,k E T Q,k A I B,k F J A,k D O F]), ([N F G K,P B D L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G K M,k G L B,k G L D,k B B O,k B B Q,k B S Q,k F O J,k B M K,k B R I,k F O F,k B S R,k D D I,k B R A,k B T T,k A S E,k G L J,k A A T,k B E B,k B E E,k G L M,k D R R,k B E J,k E L R,k B E S,k D M O,k D M T,k F K J,k G F J,k D Q A,k F Q K,k F G M,k B O J]),
  ([P B D L],[k A A D,k A A M,k A A R,k G L B,k G L O,k B F T,k A M E,k D L E,k F G J,k A Q Q]), ([P I K O,P F I L,N I K R],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k F O J,k B R T,k B G E,k B K T,k B T T,k E G B,k E J J,k G D J,k G L G,k B M O,k A F I,k E M D,k F D E,k B G G]),
  ([N D G L,P E I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k A S S,k B S D,k A S R,k A G Q,k E M F,k G F K,k B G L,k A K R,k A K Q]), ([P J M O,P G I K,P A B F,P A B E,P F J M,P E F J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A O T,k F E I,k A S S,k B B Q,k F O J,k B K B,k A S R,k D B G,k A O R,k B K T,k D I D,k F D E,k E J J,k A E I,k D I T,k B J M,k E F L,k D R T]),
  ([P E G I,P E L M,P D E M,P A B F,P G I K,P E I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k G F K,k A Q L,k A S S,k B K B,k A G M,k A R O,k A S R,k A R M,k D R T,k E M A,k D I F,k E F L,k B S Q,k A B M,k D I S,k E T M,k D D Q,k D K G]), ([N L Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G L Q,k A S S,k B D F,k A A J,k B B Q,k B K S,k B T L,k F O G,k F O J,k A M D,k B K B,k B R I,k A S R,k F O S,k F Q Q,k A D S,k D A Q,k B K T,k B T T,k A M B,k F O T,k D D E,k E K E,k E J J,k E K G,k D D K,k F Q M,k B S Q,k B K I,k F S D,k B I R,k B R T,k G L R,k B S O,k B Q J,k B T G,k E K B,k G L S,k E K F,k A D Q,k B F D,k B K F,k A D I,k B I J,k B I B,k A G L,k D J E,k D J D,k G D O,k A B K,k B G F,k B G G,k A B F,k F D D,k G L T,k D D I,k E A Q,k G A A,k F S O,k B J E,k F E A,k A F Q,k G M A,k B J M,k A E I,k D G R,k D I B,k F K I]),
  ([P B E G,N O Q S,P E F J,P D L Q,P A B E],[k A A A,k A A B,k A A M,k A A O,k A A Q,k G L Q,k G M B,k F O J,k B B A,k B T T,k B A T,k E K G,k F D E,k B K J,k A E I,k E G M,k D I E,k D K F,k F F E,k D D L]), ([P E F J,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k A Q L,k A S S,k F O J,k A M D,k B K B,k A R O,k A S R,k B G E,k B K T,k B T T,k A M B,k A R M,k E G B,k E J J,k D K R,k F D E,k E K E,k A F I,k B S Q,k A D Q,k G L G,k B I J,k B Q J,k B T G,k A G M,k E K F,k E A S,k E T B,k B F D,k A B F,k G M D,k B J M,k A K S,k D R T,k F F G,k E F L,k D J A])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P D G L,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k G L Q,k G M E,k A S S,k A D Q,k B G G,k A S R,k B I J,k D J E,k E A D,k B Q J,k B T G,k E K B,k G D O]), ([N B E I,P D L Q,P A B E,P G L Q,P D E I,P B E F,P B D G,P G I O,N E I O],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G M B,k B J R,k A A T,k A J G,k F O J,k B M K,k D D A,k D G O,k F M L,k D F O,k F B F,k F B G,k B J S,k F B A,k F R Q,k D K F,k F J T,k E G L,k B O S]),
  ([N A G L,P B E I,P A B E],[k A A A,k A A B,k A A M,k A A O,k A A Q,k E I B,k F O J,k F F D,k B R A,k B K A,k A L L,k E I D,k A L K]), ([P M Q S,N M Q R,N B F L,P G I K,P L M Q,N F G S],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k F J L,k F O J,k B S D,k B G G,k G L S,k B G E,k B K T,k A G Q,k B Q J,k E G B,k E K R,k G F B,k G D J,k D B R,k B O O,k E D Q,k F I J,k B K D,k A E J]),
  ([P I O R,N Q S T,P G I K,P L M Q,N F G S,P D M Q,P F I Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M E,k G M F,k A A J,k A T Q,k A O D,k F O J,k A M D,k B G G,k F J I,k A T R,k B G E,k B K T,k B M E,k D D A,k A M B,k E M D,k A O B,k A Q R,k E D R,k E G B,k E J L,k F R Q,k B M L,k F M L,k D E F,k A O I,k D F O,k E D O,k A O G,k F B E,k F B I,k B I B,k A D J,k D E R,k G M J,k D E D,k F T D,k E R O,k D B Q]), ([P D L Q,P A B E,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k A A T,k B B O,k A J G,k F O J,k A M D,k B M K,k B R J,k B S D,k B D E,k B G G,k F A S,k G L S,k A J I,k B K T,k B M E,k D D A,k A M B,k A G Q,k A S O,k B G M,k B Q J,k B Q K,k A D T,k E J L,k A Q R,k E D R,k E D S,k F K J,k G F B,k A T M,k D F L,k B O O,k E R Q,k E S A,k F I J,k B I M,k E M D,k B J I,k D G M,k G M G,k F J E,k G M I,k D L Q,k D L R,k B A G,k B Q L,k B D Q,k D D L,k D E F,k B O B,k D I A,k B Q S,k E D O,k F O D,k A J O,k G M K,k B J A,k B O A,k E R S,k B I B,k A D J,k A D K,k B K O,k F A Q,k A Q J,k A Q K,k F J O,k D E R,k G M J,k D E D,k F T D,k E R O,k D B Q]),
  ([P A B E,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k G M L,k B B O,k F O J,k A M D,k B M K,k B S D,k B G G,k G L S,k B J G,k B K T,k B R A,k A M B,k A G Q,k B Q J,k E L F,k A L L,k F K J,k G F B,k D D B,k A L K,k D L Q,k B O O,k F M Q,k E I D,k F I J,k D R K,k B K A,k E M D,k F J M,k B J I,k F E Q,k E I A]), ([N D L Q,N F G S,N D G L,P F I L,N D G M,P Q R T,N E F I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k A I M,k G L S,k B G F,k A A J,k B B O,k B B Q,k F O J,k A M D,k B M K,k A E E,k B E R,k B J G,k E L G,k A K I,k B Q J,k B Q K,k B K T,k B R A,k A M B,k E M B,k F J M,k B F I,k B O O,k A T M,k A E O,k E J L,k E M G,k E L I,k F I E,k A E M,k B G O,k A B J,k D L Q,k F M Q,k A E A,k E I E,k D F O,k B J D,k E R F,k A D K,k B I B,k E O E,k E R S,k F B D,k F O E,k F D R,k A J Q,k D D I,k B J E,k G K I,k E E F,k F R F,k E M R,k B K E]),
  ([P F I M,P Q S T,P L M Q,P I K R,N D G L,P D F I],[k A A A,k A A B,k A A M,k A A O,k A A Q,k G E G,k G L Q,k G M B,k E M R,k F O J,k A S J,k E E I,k B B A,k B G E,k B K T,k F M J,k D D E,k E G B,k E J L,k F Q R,k D F M,k E R R]), ([P D F I,N D G S,N E F I,P L M Q,P I K R,N D G L,P F I Q,P G I M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G L S,k E R G,k F B E,k D T T,k B M R,k B G F,k A A J,k B B Q,k F O J,k B M K,k A K I,k A S Q,k A T S,k E J M,k B R A,k D D A,k F A T,k B O O,k A S O,k A T M,k E M G,k A I S,k A M M,k B G O,k E R S,k E R T,k B O A,k F D R,k B I F,k F R Q,k D D I,k G M Q,k F I O,k B M S,k F D I,k E E A,k D B Q]),
  ([N D G S,N A G L,N F G S,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k G M M,k F O J,k A M D,k B S D,k B G G,k A D O,k G L S,k A A S,k B E S,k B G E,k B K T,k D D A,k A M B,k A G Q,k B G M,k B Q J,k E G B,k E G D,k E G E,k A E O,k E J L,k E D R,k E D S,k F K M,k G F B,k G D J,k A E G,k F B B,k A E M,k B D O,k D F I,k B O O,k A E A,k F I J,k B J D,k E J S,k G L R,k E R K,k B M L,k G M O,k A Q O,k A J F,k F B G,k F B F,k B Q L,k B O B,k E O D,k F O E,k A J O,k A L T,k G M R,k F B I,k B I B,k A D J,k G J F,k G M J,k D E F,k F T D,k B R F,k G B F]), ([N G S T,N F G S,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k G M M,k B B O,k F O J,k A M D,k B S D,k B G G,k G L S,k B E S,k B G E,k B K T,k B M E,k D D A,k A M B,k A G Q,k B Q J,k B Q K,k E G B,k E J L,k A Q R,k E D R,k E D S,k F K J,k F K M,k G F B,k A T M,k G D J,k F M L,k B D O,k A S Q,k F M R,k B O O,k F M T,k A S O,k D E F,k F I J,k D D Q,k D F L,k E J S,k B M L,k B O A,k E D O,k E R S,k B I B,k A D J,k G M J,k D E D,k F T D,k E S D,k D B Q]),
  ([N F G S,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k G M M,k G M T,k F O J,k A M D,k B R J,k B S D,k B G G,k G L S,k B E S,k B G E,k B K T,k B M E,k B R A,k D D A,k A M B,k A G Q,k B G M,k B Q J,k E G B,k E J L,k E K D,k E D R,k F K J,k F K M,k G F B,k G D J,k D F O,k B F B,k A S Q,k D F I,k B O O,k G M S,k A S O,k F I J,k D L Q,k D L R,k A I S,k E J S,k G L R,k B J G,k B Q L,k D D L,k D E F,k B M L,k E O D,k F E M,k A Q O,k E D O,k F O D,k A J O,k G M R,k F B I,k B I B,k A D J,k G M J,k D E D,k F T D,k E S D,k D B Q]), ([P G I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G M E,k G M F,k G M M,k G O A,k B B O,k F O J,k A M D,k B L B,k B M K,k B S D,k B G G,k G L S,k B E S,k B G E,k B K T,k D D A,k A M B,k F A R,k A G Q,k D R K,k B Q J,k B Q K,k E G B,k E J L,k A S O,k A Q R,k G F B,k A T M,k D E K,k D F L,k F M L,k B O O,k B I B,k F I J,k E R S,k E J S,k B O A]),
  ([N M Q S,N K M O,N Q S T],[k A A A,k A A M,k A A O,k A A Q,k D E D,k F O J,k F O I,k D D A,k D B Q,k F T D]), ([P I L M,P D M S,P E I L,P B E I,P D E I],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A Q,k G L Q,k D Q J,k E K T,k F O J,k D D T,k B G E,k D G L,k E G B])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P M O R,P L M Q,N E F I,P D F I,N G S T],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k D T J,k B M R,k F O J,k A K A,k B M K,k A M G,k B R S,k B F O,k B J I,k A G I,k B R A,k D D A,k B F S,k A M F,k B S Q,k E J R,k F M S,k A K J,k F M M,k B O O,k B D O,k F I E,k A S I,k D K T,k F M Q,k F M R,k F M T,k F Q B,k F T D,k B M S,k E A A,k D T O,k A T J,k D B R,k F D J,k F D M,k E B D,k F M O,k E G F,k F R L,k D J S,k B O A,k E Q B]), ([P B D G,N M O R,N G S T,N E F I,P D F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G L Q,k G M B,k G O B,k B M R,k B G F,k F O J,k B M K,k B R I,k B S D,k A D Q,k A M G,k B R O,k B R Q,k B R S,k A G I,k B G E,k B R A,k D D A,k E J O,k E M B,k B S Q,k A M S,k A T M,k E G B,k E L Q,k F M M,k A G J,k B O O,k B D O,k A E B,k F I E,k A S Q,k F M Q,k A S O,k F O T,k F Q A,k D F L,k D D K,k B J B,k E R S,k B O A,k B A J,k F M L,k D T R,k E O S,k F D I,k D B Q]),
  ([N G I O,N M O R,N E G I,P G M O,P F K M],[k A A A,k A A M,k A A O,k A A Q,k A A R,k A R F,k F O J,k F G L,k B R A,k D B Q,k F D K]), ([P F G S,N E F I,P D F I],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k A F A,k D T J,k B G F,k F O J,k A K A,k B M K,k A M G,k B R Q,k B R R,k B R S,k D S M,k B F O,k B J I,k B R A,k D D A,k B F S,k D R K,k F B Q,k A M F,k B S Q,k A T M,k D G M,k E J R,k A K J,k F M M,k B E T,k A M J,k B O O,k B D O,k A S O,k F I E,k D K Q,k D K T,k F M Q,k F M R,k B Q L,k F Q A,k G O E,k B O M,k F O E,k A S I,k G O F,k A M K,k D B F,k G O G,k B T B,k B I J,k E J K,k G O I,k E A M,k D E F,k E B B,k F I O,k F D M,k D B Q]),
  ([N K M O,N M O R,N E G L,P G Q S],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A Q,k G L Q,k D B Q,k D D O,k F S A,k F O J,k D E B,k B G E,k B K T,k B R A,k E G B,k E K Q,k F D M,k E S E,k E B B,k D F L,k E J L]), ([N M O Q,N E F I,P D F I],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k G O J,k D T J,k B B Q,k F O J,k B M K,k A M G,k B R S,k B J I,k D D I,k B G E,k B R A,k A M F,k A T M,k E J R,k A K J,k B O O,k F I E,k F J K,k A S Q,k D E F,k A S O,k E B I,k E G G,k E M G,k D J T,k B G O,k E R S,k F D R]),
  ([P Q S T,N D G L,P D F I,N E F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k G L S,k G O L,k B M R,k B G F,k A A J,k F O J,k B M K,k B D I,k B R Q,k B R R,k B R T,k A K I,k A G I,k B G E,k B K T,k E M B,k B D G,k F O L,k B O O,k A F D,k E G B,k E J L,k D T L,k F I E,k A F I,k A S Q,k F M G,k A S O,k D F J,k G O K,k E O E,k F R F,k F O E,k B M S,k G M Q]), ([N D G L,N E F I,P D F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k G L S,k A F A,k G O J,k G O L,k G O M,k D T J,k B M R,k B G F,k F O J,k B M K,k B R J,k B R Q,k B R S,k A K I,k A L I,k B J I,k A G I,k B B A,k B G E,k B K T,k B R A,k B T T,k D D A,k E M B,k F O L,k A T M,k B O O,k A F D,k B A T,k E G B,k E J L,k E K D,k A O Q,k F I E,k F J K,k A F I,k B J T,k A S Q,k D D L,k A S O,k F E M,k F F B,k D F L,k G O K,k E R S,k B O A,k F R G,k F R Q,k F B E,k F B R,k D F O,k F J Q,k G O F,k F E O,k F I L,k F O D,k D G Q,k G O E,k B E T]),
  ([N E F I,P D F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k A F A,k G O J,k G O L,k G O O,k D T J,k F O J,k A K A,k B M K,k B R J,k B S D,k A M G,k B R Q,k D S M,k A D Q,k B J I,k B R A,k B F S,k A G O,k A M F,k F O L,k B I J,k E J R,k A D T,k A K J,k B O L,k B O O,k F I E,k F J K,k A S Q,k D J O,k D K T,k E B G,k E B I,k F B T,k A S O,k E F M,k B Q L,k D D L,k G O D,k G O K,k B E T,k F J J,k F Q B,k G O E,k B I S,k F O D,k A G R,k A S I,k E B D,k E B J,k F D M,k D B R]), ([P G L Q,P F I L,P D F I,P M Q S,P M O R,N G L M,P D G L],[k A A A,k A A D,k A A G,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k E B G,k F O J,k A G A,k A D Q,k B R S,k F Q B,k B T T,k D T I,k B I J,k B S E,k B S T,k F G G,k E A K,k B D A,k A T J,k D B R]),
  ([P L M O,P J O Q,P M Q S,P F G L,P D F I,P M O R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G O B,k A A J,k B B L,k F O J,k B F T,k B K B,k A M G,k E B O,k B B A,k B K T,k B T T,k D D A,k B S O,k E K M,k B A T,k E K Q,k E K G,k F S S,k B K J,k D L I,k F I F,k F L F,k F L J,k D B R]), ([P J O Q,N Q S T,P L M Q,P D F I,P M O R,P D G L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G O B,k G O Q,k B B L,k F O J,k B R K,k A M G,k B B M,k B B A,k B K T,k B R A,k B T T,k D A L,k D D A,k A T F,k B S Q,k G O D,k B A T,k E J J,k E K D,k E K G,k A R Q,k E B D,k D T A,k B J T,k B K J,k F G S,k F I I,k E J S,k G O R,k F E S,k F I D,k G O S,k B J E,k F E B,k F E D,k D K B,k B E S,k B G J,k E G M,k B J M,k D S F,k D S G,k B S G,k F R Q]),
  ([N Q S T,N I L M,P M O R,P D F I,P D G L],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G O B,k B B L,k F O J,k B M K,k B S B,k A D Q,k A M G,k B R R,k B B M,k B T T,k D D A,k B I J,k B S Q,k F O E,k G O D,k G O T,k E B D,k D D L,k E D E,k F L G,k F R E,k B G K,k D J G,k E A I,k D S B,k A B L,k F S S,k F D A,k B S S,k B F J,k D R F]), ([P M Q S,P Q S T,P M O R,P D G I,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k D M B,k E B Q,k E D J,k F T A,k A A J,k F O J,k B K B,k B S D,k A M G,k B R Q,k B R R,k B J F,k B G R,k B K T,k B R A,k E K M,k E A I,k B S Q,k E F D,k D T E,k E K Q,k A L L,k F R F,k F F G,k F F I,k D B R,k A L K,k B S E,k B G K,k B G M,k B D A,k A G S,k E I O,k E K O,k E O K,k G I M,k E B J,k B J M,k F I G,k E K L,k B O O,k F F A,k E J I,k B K A,k B E S,k E F S,k E G O,k E T B,k D K E]),
  ([P A B E,N G L Q,N A D L,P B E G],[k A A A,k A A B,k A A M,k A A O,k A A Q,k E G M,k F O J,k F E T,k B R A,k B K A,k A L L,k E G O,k A L K]), ([P B E F,P E F I],[k A A A,k A A B,k A A M,k A A O,k A A Q,k G L Q,k F O J,k E J S,k B T T,k F I J,k A O K,k B O O,k A O J,k E J T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F I L,P Q S T,P I M Q,P M O R,N B E F,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k G O B,k B T J,k A A J,k B T K,k B T M,k F I J,k F O J,k B S B,k A M G,k B R R,k E B O,k E D I,k B D G,k B J K,k B T T,k B S Q,k B G R,k A O K,k D T D,k A O J,k F F G,k F F I,k B G K,k B G M,k G I M,k B E S,k B G G,k E L Q,k E M E,k E A I,k E B G,k F R F,k B S E,k D S E,k E S T,k B J M,k D K E,k G Q D]), ([N M Q S,P M O R,P D F I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G L Q,k G M B,k G O B,k G O Q,k D D R,k A A J,k B B L,k F O J,k A M G,k B R T,k G Q E,k B A F,k B B M,k B B A,k B K T,k B T T,k B S Q,k G O D,k D D E,k E J J,k B D I,k F Q R,k D T E,k B D G,k G Q F,k F F G,k D T L,k B G K,k F R F,k B S E,k D S E,k B J M,k F D A,k B E S,k B G G,k E M D,k A D Q,k E B I,k B I J,k G Q D,k E S T,k D K F]),
  ([N I L M,P D G I,P M O R,P D F I],[k A A M,k A A R,k G O B,k G Q G,k B S B,k B R R,k A G Q,k F O E,k G Q A,k G Q B]), ([P D G I,P A D L,P A B E,P D E F,P D E G,P M O R,P D F I],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k G O B,k G O Q,k G Q I,k B S D,k A M G,k D R O,k A G Q,k A Q T,k D J F,k D S A,k B S Q,k B T K,k A Q S,k B J M,k D K E,k E B G,k D G R,k E T B,k F E T,k E F S,k B K A]),
  ([N D G I,P D E F,P E F I],[k A A D,k A A M,k A A Q,k G L Q,k G O B,k G Q E,k B I J,k E L Q,k A D Q,k B J K,k E M D,k F I J]), ([N E F J,P M O R,P D F I],[k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k G O Q,k B G G,k A G A,k B S D,k G Q E,k G Q K,k A E R,k B E S,k A G Q,k G Q I,k G Q J,k D R O,k D S A,k B T K,k B J M,k E B G,k G Q D]),
  ([P M O R,P D F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G O B,k G Q L,k F O J,k B S D,k A M G,k B T T,k B S Q,k F D A,k G F K,k G Q I,k B A F,k D S A,k E O A,k D D Q,k B G K,k D T F,k F F J]), ([N D E G,N M O R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k G M B,k G O B,k B G J,k B G K,k F O J,k A M D,k A M G,k B R Q,k B K T,k A K E,k B S Q,k E J J,k E D E,k F F G,k D T E,k D E F,k F O L,k G A A]),
  ([P E F J,N I L R,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G E G,k G L Q,k G M B,k G O B,k G Q O,k A A J,k B B Q,k F O J,k B S D,k A M G,k B R R,k B R S,k B S A,k B B A,k B K T,k B R A,k B T T,k D A L,k B S Q,k A T M,k D D E,k E J J,k A K L,k A O K,k E K G,k F D A,k F D E,k D S J,k D S K,k B A B,k A O J,k A F F,k D I Q,k D S B,k D S F,k E K A,k D S L,k D S I,k F R E,k B S G,k A E F,k B J O,k B J Q,k B A J,k D S R,k B K A,k A R I,k F G F,k D B Q,k F K L,k D D I,k D E F,k F E G,k D T E,k B F E,k B K I,k F F F,k F K S,k B K M,k E F R,k E G Q,k E S M,k D K E]), ([P E G I,P F J M,N M O R],[k A A A,k A A I,k A A M,k A A O,k A A Q,k A A R,k G E G,k G L Q,k G M B,k G O B,k G Q O,k B B Q,k F O J,k B S D,k A M G,k B R S,k B S A,k B B A,k B T T,k A K T,k E K A,k B S Q,k A T M,k D D E,k D S L,k D S K,k D S F,k B A B,k B J Q,k B S G,k F G K,k D S I,k B A J,k D D I,k A R I,k F K L,k F G F,k D B Q]),
  ([N K M O,P B E G,N E F J,P D G L,N M O R],[k A A A,k A A E,k A A M,k A A O,k A A Q,k G L Q,k D B Q,k D D O,k F S A,k F O J,k D E B,k B O E,k B R A,k E B B,k F D M,k F G G,k G A Q]), ([P D G I,N M O R,N B E F],[k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k G M B,k G O B,k B B Q,k B S D,k B D E,k B R Q,k B R S,k A G Q,k E A G,k A T M,k G Q Q,k B E S,k B J J,k G Q R,k B J M,k G Q S,k F O L,k D D I,k F G K,k E A M,k E T A,k D E F,k D K F,k E B I,k G Q D]),
  ([P D F I],[k A A A,k A A K,k A A M,k A A O,k A A Q,k G O B,k G O Q,k G Q M,k F O J,k G Q E,k B T T,k G Q T,k G F K,k G Q K,k F D A,k B G G]), ([],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L Q,k G M B,k G O B,k G R A,k F O J,k B L B,k B R J,k A M G,k B R O,k B R Q,k F G D,k A F T,k B L E,k B G E,k B K T,k A M F,k B I B,k B I J,k G F K,k A M S,k E G B,k A E O,k A G G,k A D J,k A D K,k F D B,k D E I,k D E K,k D E L,k A E M,k B L I,k A E L,k B G L,k A E A,k F I G,k F J K,k B J D,k D F I,k E R F,k F J M,k F J T,k B Q L,k F Q A,k D D L,k D E F,k E O D,k B K L,k F O L,k F O D,k G O D,k A Q J,k F J J,k F J L,k F J O,k E K R,k D B R])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have he9 : EvalCl fn [N K O Q,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 8 11 12 <;> first | rfl | exact absurd ⟨N K O Q, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N K O Q] := ⟨N K O Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 12 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p12.1⟩
  have he13 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, p12.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1.main
