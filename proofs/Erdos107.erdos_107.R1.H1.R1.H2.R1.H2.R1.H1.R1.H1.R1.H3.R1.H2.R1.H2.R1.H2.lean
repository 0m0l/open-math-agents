import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1542 original clauses, 228
learned clauses, 8675 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [P K O Q], [N M Q R,N J K M], [P M Q R]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m3F A B D F, .m1F A B D G, .m2F A B D I, .m3F A B D I, .m1T A B D L,
  .m3F A B D L, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m1F A B E G, .m2F A B E I, .m2F A B E L, .m2F A B G I,
  .m1F A B L O, .m3F A B L O, .m1F A D E F, .m3F A D E F, .m3F A D E L, .m3F A D F I, .m1F A D F L, .m3F A D F L,
  .m3F A D F O, .m2F A D G I, .m1F A D G L, .m3F A D G L, .m3F A D G O, .m1T A D I J, .m1F A D I L, .m3F A D I Q
]
private def sp1 : List (OrigSpec) := [
  .m1F A D L O, .m1T A D L O, .m2F A D L O, .m3F A D L O, .m2F A D O Q, .m3T A E F J, .m2F A E F L, .m3F A E G L,
  .m1F A F I L, .m2T A F I O, .m1F A F L O, .m2T A F L O, .m1F A G I O, .m2T A G I O, .m1F A G L O, .m2F A G L O,
  .m3F A G L O, .m2T A I L O, .m2T A I O Q, .m3T A I O Q, .m2T A J K Q, .m3T A J K Q, .m3T A J M R, .m2T A J O Q,
  .m2T A J O R, .m2T A K O Q, .m3F A L M O, .m3F A L M Q, .m2F A L O Q, .m2T A L O Q, .m3T A L O Q, .m3F A O Q R
]
private def sp2 : List (OrigSpec) := [
  .m1T B D E F, .m2T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m2F B D E I, .m3T B D E I, .m1T B D E L,
  .m3T B D E L, .m1F B D F G, .m3F B D F G, .m3T B D F G, .m1F B D F I, .m1T B D F I, .m3F B D F I, .m3T B D F I,
  .m3F B D F J, .m1F B D F L, .m2F B D F L, .m3F B D F L, .m3T B D F L, .m1F B D G I, .m2F B D G I, .m3F B D G I,
  .m1T B D G J, .m3T B D G J, .m1F B D G L, .m2F B D G L, .m3F B D G L, .m3T B D I J, .m1F B D I L, .m3F B D I L
]
private def sp3 : List (OrigSpec) := [
  .m3T B D I L, .m1F B D L O, .m3T B E F G, .m3F B F G J, .m3T B F G K, .m3T B F G L, .m3T B F I L, .m3F B L M O,
  .m1F D E F G, .m1T D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G, .m1F D E F I, .m2F D E F I, .m2T D E F I,
  .m3F D E F I, .m2F D E F J, .m2T D E F J, .m3F D E F J, .m3T D E F J, .m2F D E F L, .m2F D E F O, .m2F D E F S,
  .m2F D E G I, .m1F D E G J, .m1T D E G J, .m2F D E G J, .m3T D E G J, .m2F D E G L, .m2F D E G M, .m1T D E I J
]
private def sp4 : List (OrigSpec) := [
  .m1F D E I L, .m2F D E I L, .m1F D E I O, .m2F D E I O, .m3F D E I O, .m2F D E L M, .m1F D E L O, .m1T D E L O,
  .m3F D E L S, .m2F D F G I, .m3F D F G I, .m1F D F G J, .m2F D F G J, .m2T D F G J, .m2T D F G K, .m3T D F G K,
  .m1F D F G L, .m3T D F G L, .m1T D F I J, .m3T D F I J, .m1F D F I L, .m2F D F I L, .m1T D F I M, .m1F D F I O,
  .m2F D F I O, .m3F D F I O, .m1F D F I Q, .m1F D F L M, .m2F D F L M, .m3F D F L M, .m1F D F L O, .m1T D F L O
]
private def sp5 : List (OrigSpec) := [
  .m3F D F L O, .m1T D F L Q, .m1F D F M O, .m1F D G I L, .m2F D G I L, .m3F D G I L, .m1F D G I O, .m2F D G I O,
  .m2T D G I O, .m3F D G I O, .m1F D G J Q, .m1F D G L O, .m1T D G L O, .m2T D G O Q, .m2F D I J L, .m2T D I L O,
  .m3T D I L O, .m2T D I L Q, .m2F D I L S, .m3F D I L S, .m3F D I M O, .m2T D I O Q, .m3T D J K Q, .m2F D L M O,
  .m3F D L M O, .m2F D L M Q, .m3F D L M Q, .m2F D L O Q, .m2T D L O Q, .m3F D L O Q, .m3F D L O S, .m3F D L R S
]
private def sp6 : List (OrigSpec) := [
  .m1F E F G I, .m1T E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J, .m1T E F G J,
  .m2F E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m2T E F G K, .m1T E F G L, .m2F E F G L, .m1T E F I J,
  .m2T E F I J, .m3T E F I J, .m1T E F I K, .m1F E F I L, .m1T E F J K, .m2T E F J K, .m3T E F J K, .m3T E F J L,
  .m2T E F O Q, .m1F E G I J, .m2T E G I J, .m3T E G I J, .m3T E G I K, .m1F E G I L, .m2F E G I L, .m3F E G I L
]
private def sp7 : List (OrigSpec) := [
  .m2F E G I O, .m3F E G I O, .m2T E G J K, .m3T E G J K, .m2F E I J K, .m2T E I K R, .m3T E I K R, .m1T E I M O,
  .m2T E I M R, .m2T E I O Q, .m2T E I O R, .m3F E J K M, .m3T E J K M, .m2T E J K R, .m3T E J M R, .m3T E J Q R,
  .m3F E L M O, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M,
  .m1F F G I O, .m2T F G J K, .m1T F G L M, .m2F F G L O, .m3F F G L S, .m2T F G Q R, .m3T F G Q R, .m2F F I J K
]
private def sp8 : List (OrigSpec) := [
  .m3F F I J K, .m3F F I J O, .m1T F I K L, .m2T F I K R, .m3T F I K R, .m2T F I L O, .m3T F I L O, .m1F F I L Q,
  .m2F F I L T, .m1F F I M Q, .m3F F I M Q, .m2F F I O Q, .m2T F I O Q, .m2F F J K L, .m3T F J K Q, .m2T F J K R,
  .m3T F J L O, .m2T F J L Q, .m3T F J M R, .m3T F J Q R, .m1T F K Q R, .m3T F K Q R, .m1F F L M O, .m3F F L M O,
  .m3F F L M Q, .m3F F L M S, .m1T F L O Q, .m2F F L O S, .m2F F L O T, .m3F F L O T, .m2F F L S T, .m2T F M Q R
]
private def sp9 : List (OrigSpec) := [
  .m3T F M Q R, .m1T G I J M, .m2T G I K R, .m1T G I L M, .m3T G I L M, .m3T G I L O, .m1F G I L R, .m2F G I L S,
  .m3F G I L S, .m1F G I M O, .m1T G I M O, .m3T G I M O, .m1F G I M Q, .m2T G I O Q, .m3T G I O Q, .m3T G I O R,
  .m2T G I Q R, .m2F G J K M, .m3T G J K M, .m1F G J K Q, .m3T G J K Q, .m2T G J K R, .m3T G J M R, .m3T G J O R,
  .m2T G J Q R, .m3T G J Q R, .m3T G K O Q, .m1T G K Q R, .m1F G L M O, .m3F G L M O, .m3F G L M Q, .m3F G L M R
]
private def sp10 : List (OrigSpec) := [
  .m3F G L M S, .m2F G L O Q, .m2F G L O S, .m3F G L O S, .m2F G L S T, .m3F G L S T, .m2T G M Q R, .m3T G M Q R,
  .m2F I J K L, .m3F I J K L, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m3F I J K O, .m1F I J K Q, .m3F I J K Q,
  .m2F I J K R, .m2F I J L O, .m1F I J M O, .m2F I J M O, .m1F I J M Q, .m2F I J O Q, .m2T I K M Q, .m2T I K M R,
  .m2T I K O Q, .m3T I K O Q, .m2F I K Q S, .m3F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q
]
private def sp11 : List (OrigSpec) := [
  .m2F I L M Q, .m3F I L M Q, .m2T I L M R, .m1T I L O Q, .m3T I L O Q, .m2T I L Q R, .m2F I L S T, .m3F I L S T,
  .m1T I M O Q, .m2F I M O Q, .m3T I M O R, .m2T I M Q R, .m3T I M Q R, .m3T I M Q S, .m2T I M R S, .m2F I O Q R,
  .m3F I O Q R, .m2F I Q R S, .m3F I Q R S, .m1F J K L Q, .m1F J K M Q, .m3F J K M Q, .m3F J K M R, .m1T J K O Q,
  .m2T J K O Q, .m3T J K O Q, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m3F J L M Q, .m1T J L O Q, .m2F J L O Q
]
private def sp12 : List (OrigSpec) := [
  .m1T J M O Q, .m3F J M O R, .m2T J M Q R, .m3T J M Q R, .m2F J O Q R, .m3T K L M R, .m2T K L Q R, .m1T K M O Q,
  .m1T K M O R, .m3T K M O R, .m2T K M Q R, .m1T K O Q R, .m1T L M O Q, .m2T L M O R, .m2T L M Q R, .m2F L O Q R,
  .m3F L O Q R, .m2F M O Q R, .m3F M O Q R, .m2F M O Q S, .m2F M O R S, .m1T M Q R S, .m1F O Q R S, .m2F Q R S T,
  .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E J, .k5 A B D E K, .k5 A B D F G, .k5 A B D F J, .k5 A B D G J
]
private def sp13 : List (OrigSpec) := [
  .k5 A B D G K, .k5 A B D I J, .k5 A B D L M, .k5 A B E F J, .k5 A B E F K, .k5 A B E G J, .k5 A B E G K, .k5 A B E I J,
  .k5 A B E J K, .k5 A B F G J, .k5 A B F G K, .k5 A B F I J, .k5 A B F J K, .k5 A B G I J, .k5 A B L O Q, .k5 A D E F J,
  .k5 A D E F K, .k5 A D E G J, .k5 A D E I J, .k5 A D E J K, .k5 A D F G I, .k5 A D F G J, .k5 A D F I J, .k5 A D F I Q,
  .k5 A D F J K, .k5 A D G I J, .k5 A D J K Q, .k5 A D L O Q, .k5 A E F G J, .k5 A E F G K, .k5 A E F I J, .k5 A E F J K
]
private def sp14 : List (OrigSpec) := [
  .k5 A E F Q R, .k5 A E G I J, .k5 A E G J R, .k5 A E J M R, .k5 A F G J K, .k5 A F I K R, .k5 A F L M R, .k5 A F L O Q,
  .k5 A G J Q R, .k5 A I L O Q, .k5 A J K Q R, .k5 A L O Q R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K,
  .k5 B D E G J, .k5 B D E G K, .k5 B D E I J, .k5 B D E I O, .k5 B D E J K, .k5 B D E K R, .k5 B D E L O, .k5 B D E M R,
  .k5 B D E O Q, .k5 B D E O R, .k5 B D F G J, .k5 B D F G K, .k5 B D F G Q, .k5 B D F I J, .k5 B D F J K, .k5 B D F K R
]
private def sp15 : List (OrigSpec) := [
  .k5 B D F L O, .k5 B D F M R, .k5 B D F O Q, .k5 B D G I J, .k5 B D G J K, .k5 B D G K R, .k5 B D G M R, .k5 B D G O Q,
  .k5 B D I J O, .k5 B D I J Q, .k5 B D I K R, .k5 B D I L O, .k5 B D I M R, .k5 B D I O Q, .k5 B D J K Q, .k5 B D J K R,
  .k5 B D J M R, .k5 B D J Q R, .k5 B D L M O, .k5 B D L O Q, .k5 B E F G J, .k5 B E F G K, .k5 B E F I J, .k5 B E F I K,
  .k5 B E F J K, .k5 B E F K R, .k5 B E F O Q, .k5 B E F Q R, .k5 B E G I J, .k5 B E G J K, .k5 B E G K R, .k5 B E G O Q
]
private def sp16 : List (OrigSpec) := [
  .k5 B E I K R, .k5 B E J K Q, .k5 B E J M R, .k5 B E J Q R, .k5 B E K Q R, .k5 B F G I J, .k5 B F G I M, .k5 B F G J K,
  .k5 B F G K R, .k5 B F G M R, .k5 B F G O Q, .k5 B F G Q R, .k5 B F I K R, .k5 B F I L O, .k5 B F I M R, .k5 B F J M R,
  .k5 B F J Q R, .k5 B F K Q R, .k5 B F K R S, .k5 B F L O Q, .k5 B G I L O, .k5 B G J M R, .k5 B G J Q R, .k5 B J K O Q,
  .k5 B J K Q R, .k5 B L M Q R, .k5 D E F G J, .k5 D E F Q R, .k5 D E G I J, .k5 D F G I J, .k5 D F G J K, .k5 D F I K R
]
private def sp17 : List (OrigSpec) := [
  .k5 D F I L M, .k5 D F I L O, .k5 D F I L S, .k5 D F I M R, .k5 D F I O Q, .k5 D F J K Q, .k5 D F J L M, .k5 D F J L O,
  .k5 D F J M R, .k5 D F J O Q, .k5 D F L M R, .k5 D F L O Q, .k5 D F M O R, .k5 D F M Q R, .k5 D G I O Q, .k5 D G J K R,
  .k5 D G J M R, .k5 D G J O Q, .k5 D G J Q R, .k5 D G L O Q, .k5 D I J M R, .k5 D I J O Q, .k5 D I K O Q, .k5 D I K Q R,
  .k5 D I L O Q, .k5 D I M O R, .k5 D I M Q R, .k5 D I O Q R, .k5 D J K O Q, .k5 D J K Q R, .k5 D J M O Q, .k5 D J M O R
]
private def sp18 : List (OrigSpec) := [
  .k5 D J M Q R, .k5 D L M O R, .k5 D L M Q R, .k5 E F G I J, .k5 E F G J K, .k5 E F G K R, .k5 E F G L M, .k5 E F G O Q,
  .k5 E F G Q R, .k5 E F G R S, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I M R, .k5 E F I O Q, .k5 E F I Q R,
  .k5 E F I R S, .k5 E F J K Q, .k5 E F J K R, .k5 E F J K T, .k5 E F J M R, .k5 E F J O Q, .k5 E F J Q R, .k5 E F K Q R,
  .k5 E F L O Q, .k5 E F M O Q, .k5 E G I J M, .k5 E G I J O, .k5 E G I J Q, .k5 E G I J R, .k5 E G I K Q, .k5 E G I K R
]
private def sp19 : List (OrigSpec) := [
  .k5 E G I K S, .k5 E G I L M, .k5 E G I L O, .k5 E G I M O, .k5 E G I M R, .k5 E G I O Q, .k5 E G I Q R, .k5 E G I R S,
  .k5 E G J K M, .k5 E G J K Q, .k5 E G J K R, .k5 E G J M R, .k5 E G J O Q, .k5 E G J Q R, .k5 E G K O Q, .k5 E G K Q R,
  .k5 E G L O Q, .k5 E G M O Q, .k5 E I K Q R, .k5 E I L O Q, .k5 E I M O R, .k5 E I M Q R, .k5 E I Q S T, .k5 E J K O Q,
  .k5 E J K Q R, .k5 E J M O Q, .k5 E J M O R, .k5 E J M Q R, .k5 E J R S T, .k5 E K M O R, .k5 E K R S T, .k5 E L M O R
]
private def sp20 : List (OrigSpec) := [
  .k5 E L M Q R, .k5 F G I J M, .k5 F G I J O, .k5 F G I K R, .k5 F G I L M, .k5 F G I L O, .k5 F G I M Q, .k5 F G I M R,
  .k5 F G I O Q, .k5 F G I Q R, .k5 F G J K Q, .k5 F G J K R, .k5 F G J L M, .k5 F G J M R, .k5 F G J O Q, .k5 F G J Q R,
  .k5 F G K Q R, .k5 F G K R S, .k5 F G L M R, .k5 F G L O Q, .k5 F G M O Q, .k5 F G M O R, .k5 F G M Q R, .k5 F I J O Q,
  .k5 F I K O Q, .k5 F I K Q R, .k5 F I L O Q, .k5 F I L O R, .k5 F I M O Q, .k5 F I M O R, .k5 F I M Q R, .k5 F J K O Q
]
private def sp21 : List (OrigSpec) := [
  .k5 F J K Q R, .k5 F J M O Q, .k5 F J M O R, .k5 F J M Q R, .k5 F J R S T, .k5 F K L O Q, .k5 F K M O Q, .k5 F K M O R,
  .k5 F K R S T, .k5 F L M O R, .k5 F L M Q R, .k5 F L O Q R, .k5 F L R S T, .k5 G I J O Q, .k5 G I K O Q, .k5 G I K Q R,
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I M O R, .k5 G I M Q R, .k5 G I R S T, .k5 G J K O Q, .k5 G J K Q R,
  .k5 G J M O Q, .k5 G J M O R, .k5 G J M Q R, .k5 G J Q R T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M Q R, .k5 G K Q S T
]
private def sp22 : List (OrigSpec) := [
  .k5 G K R S T, .k5 G L M O R, .k5 G L M Q R, .k5 I L O Q R, .k5 I L R S T, .k5 J K Q S T, .k5 J K R S T, .k5 J M Q R T,
  .k5 J M Q S T, .k5 J M R S T, .k5 K L M O R, .k5 K L M Q R, .k5 K L M R S, .k5 K L R S T, .k5 K M O Q T, .k5 K M O S T,
  .k5 K M Q R T, .k5 K M R S T, .k6 A B D F G I, .k6 A B D F G L, .k6 A B D F G O, .k6 A B D F G S, .k6 A B D F G T, .k6 A B D F I L,
  .k6 A B D F I T, .k6 A B D F J M, .k6 A B D F L M, .k6 A B D F L O, .k6 A B D F L Q, .k6 A B D F L R, .k6 A B D F L S, .k6 A B D F L T
]
private def sp23 : List (OrigSpec) := [
  .k6 A B D F O S, .k6 A B D F O T, .k6 A B D F Q S, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G L S, .k6 A B D G L T, .k6 A B D G M O,
  .k6 A B D G O S, .k6 A B D G O T, .k6 A B D G S T, .k6 A B D I J K, .k6 A B D I J Q, .k6 A B D I K L, .k6 A B D I L S, .k6 A B D I L T,
  .k6 A B D I M O, .k6 A B D I O S, .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L O S, .k6 A B D L O T, .k6 A B D L Q R, .k6 A B D L Q S,
  .k6 A B D L R S, .k6 A B D L S T, .k6 A B D O Q R, .k6 A B E G I L, .k6 A B E G L M, .k6 A B F G I L, .k6 A B F L S T, .k6 A B G L O T
]
private def sp24 : List (OrigSpec) := [
  .k6 A B G L S T, .k6 A B I L S T, .k6 A B O Q R S, .k6 A D E G I L, .k6 A D F G I L, .k6 A D F L M O, .k6 A D F L S T, .k6 A D G L S T,
  .k6 A D G O S T, .k6 A D I L S T, .k6 A D L M O S, .k6 A D L M Q S, .k6 A D L M R S, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D O Q R S,
  .k6 A E F G I L, .k6 A E F G L O, .k6 A E F G L S, .k6 A E F I K Q, .k6 A E F L O S, .k6 A E F L S T, .k6 A E G L S T, .k6 A E I L S T,
  .k6 A E L O Q R, .k6 A F I L S T, .k6 A F L M Q S, .k6 A F O Q R S, .k6 A G I L S T, .k6 A G L M Q S, .k6 A G L M R S, .k6 A G L O Q R
]
private def sp25 : List (OrigSpec) := [
  .k6 A G O Q R S, .k6 A I O Q R S, .k6 A L M Q S T, .k6 A L O Q R S, .k6 A O Q R S T, .k6 B D G I K L, .k6 B D G L S T, .k6 B D I L S T,
  .k6 B D L M O S, .k6 B D L M Q S, .k6 B D L O Q R, .k6 B D L O S T, .k6 B D O Q R S, .k6 B E F G I L, .k6 B E F G L O, .k6 B E F I K L,
  .k6 B E G J R S, .k6 B F G I K L, .k6 B L O Q R S, .k6 B O Q R S T, .k6 D E F G I L, .k6 D E F G I T, .k6 D E F G L O, .k6 D E F G L S,
  .k6 D E F G L T, .k6 D E F I K L, .k6 D E F I L R, .k6 D E F I L T, .k6 D E F I S T, .k6 D E F J K L, .k6 D E F L M O, .k6 D E F L O S
]
private def sp26 : List (OrigSpec) := [
  .k6 D E F L S T, .k6 D E G I K L, .k6 D E G I L S, .k6 D E G I M O, .k6 D E G I M Q, .k6 D E G I Q S, .k6 D E G I S T, .k6 D E I J K L,
  .k6 D E I L S T, .k6 D E I M R S, .k6 D E I Q R S, .k6 D E J K M R, .k6 D E J M R S, .k6 D E L M O S, .k6 D E L M Q S, .k6 D E L M R S,
  .k6 D E L O S T, .k6 D E O Q R S, .k6 D F G I K L, .k6 D F G I L Q, .k6 D F G I L R, .k6 D F G I L S, .k6 D F G I L T, .k6 D F G I M O,
  .k6 D F G I S T, .k6 D F G J K L, .k6 D F G L O S, .k6 D F G L S T, .k6 D F I J K L, .k6 D F I L S T, .k6 D F I M O S, .k6 D F I M R S
]
private def sp27 : List (OrigSpec) := [
  .k6 D F L M O S, .k6 D F L M Q S, .k6 D F L O Q R, .k6 D F L O R S, .k6 D F L O S T, .k6 D F L Q S T, .k6 D F O Q R S, .k6 D F Q R S T,
  .k6 D G I L S T, .k6 D G I M R S, .k6 D G J O Q R, .k6 D G L M Q S, .k6 D G L O S T, .k6 D G O Q R S, .k6 D I L Q R S, .k6 D I O Q R S,
  .k6 D I Q R S T, .k6 D L M Q S T, .k6 D L M R S T, .k6 D L O Q R S, .k6 D L O R S T, .k6 D O Q R S T, .k6 E F G J K L, .k6 E F I J K L,
  .k6 E F L O Q R, .k6 E F L O R S, .k6 E G I L S T, .k6 E G I M R S, .k6 E I O Q R S, .k6 E L O Q R S, .k6 E M O Q R S, .k6 F G I L S T
]
private def sp28 : List (OrigSpec) := [
  .k6 F G I M R S, .k6 F G L M O S, .k6 F G L O R S, .k6 F G L O S T, .k6 F G O Q R S, .k6 F I J K M Q, .k6 F I J K M R, .k6 F I J Q R S,
  .k6 F I Q R S T, .k6 F L M Q S T, .k6 F L O Q R S, .k6 F L Q R S T, .k6 F O Q R S T, .k6 G I M R S T, .k6 G I Q R S T, .k6 G L O Q R S,
  .k6 G M O Q R S, .k6 G O Q R S T, .k6 I J K M R S, .k6 I J K O R S, .k6 I J K Q R S, .k6 I J L O Q R, .k6 I J O Q R S, .k6 I M O Q R S,
  .k6 I O Q R S T, .k6 L M O Q R S, .k6 L O Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A G D F B E, .j35 A G B B D F, .j35 A G D B E F
]
private def sp29 : List (OrigSpec) := [
  .j44 A I D F B E, .j35 A I D B E F, .j35 A I D B E G, .j35 A I D B F G, .j35 A I F B D G, .j35 A I G B D F, .j44 A J B D E F, .j44 A J D E B F,
  .j44 A J D F B E, .j44 A J D G B E, .j44 A J D I B F, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I B E, .j44 A J G I B D, .j35 A J I B D F,
  .j35 A J I B D G, .j44 A L B D J K, .j44 A L B E J K, .j44 A L D G J K, .j44 A L E F J K, .j35 A L B B D F, .j35 A L B E F G, .j35 A L D B E F,
  .j35 A L D B E G, .j35 A L D B E I, .j35 A L D B F G, .j35 A L D B F I, .j35 A L D E F I, .j35 A L D E F K, .j35 A L D E G I, .j35 A L D F G I
]
private def sp30 : List (OrigSpec) := [
  .j35 A L D G J K, .j35 A L D I J K, .j35 A L E B D F, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B D J, .j35 A L G B D F, .j35 A L G B D I,
  .j35 A L G B E F, .j35 A L G B E I, .j35 A L I B D F, .j44 A M D G J K, .j44 A M D L J K, .j44 A M F L J K, .j44 A M G L J K, .j35 A M L B D F,
  .j35 A M L B D J, .j35 A M L B E K, .j35 A M L E F J, .j35 A M L I J K, .j44 A O D L J M, .j35 A O B D L M, .j35 A O D B D M, .j35 A O D B E F,
  .j35 A O D B E G, .j35 A O D B F L, .j35 A O D E F G, .j35 A O D G L M, .j35 A O D J K M, .j35 A O F B D G, .j35 A O F B D L, .j35 A O F E L M
]
private def sp31 : List (OrigSpec) := [
  .j35 A O G B D F, .j35 A O L B D F, .j35 A O L B D G, .j35 A O L B D I, .j35 A O L B D L, .j35 A O L B E G, .j35 A O L B E I, .j35 A O L B E J,
  .j35 A O L B F I, .j35 A O L B F J, .j35 A O L B G I, .j35 A O L B G M, .j35 A O L D E I, .j35 A O L D F I, .j35 A O L D F J, .j35 A O L D G I,
  .j35 A O L D I M, .j35 A O L E F G, .j35 A O L E F I, .j35 A O L F G I, .j35 A O L F I M, .j35 A O L G I M, .j35 A O L I J K, .j35 A Q D B D I,
  .j35 A Q O B D F, .j35 A Q O B D G, .j35 A Q O B D I, .j35 A Q O B D L, .j35 A Q O B D M, .j35 A Q O B L M, .j35 A Q O D G M, .j35 A Q O D L M
]
private def sp32 : List (OrigSpec) := [
  .j35 A Q O E L M, .j35 A Q O F I M, .j35 A Q O F L M, .j35 A Q O G I K, .j35 A Q O G L M, .j35 A Q O I J K, .j35 A Q O I L M, .j44 A S L O G L,
  .j44 B I D E F G, .j35 B I D E F G, .j44 B J D E E F, .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J F I E G,
  .j35 B J I E F G, .j44 B L D E F I, .j44 B L D E J K, .j44 B L D F J K, .j44 B L D G E F, .j44 B L D G J K, .j44 B L E F J K, .j35 B L D E F G,
  .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E I K, .j35 B L D F G I, .j35 B L D F I K, .j35 B L D G J K
]
private def sp33 : List (OrigSpec) := [
  .j35 B L G E F I, .j35 B L I E G J, .j44 B M D E J K, .j44 B M D F E J, .j44 B M D F J K, .j44 B M D G J K, .j44 B M D I E G, .j44 B M D I E J,
  .j44 B M D I F J, .j44 B M D I J K, .j44 B M D L E G, .j44 B M D L E J, .j44 B M D L F G, .j44 B M D L F J, .j44 B M D L F K, .j44 B M D L G I,
  .j44 B M D L J K, .j44 B M E I F J, .j44 B M F I J K, .j44 B M F L J K, .j44 B M G I E J, .j44 B M G L J K, .j35 B M G E F K, .j35 B M L D G J,
  .j35 B M L E F I, .j35 B M L E F J, .j35 B M L E F K, .j35 B M L G I K, .j35 B M L G J K, .j44 B O D L E G, .j44 B O D L F G, .j44 B O D L F J
]
private def sp34 : List (OrigSpec) := [
  .j44 B O D L G J, .j44 B O I L F G, .j35 B O D D L M, .j35 B O D E F L, .j35 B O D E L M, .j35 B O L D F I, .j35 B O L D G I, .j35 B O L D G K,
  .j35 B O L D G M, .j35 B O L D I M, .j35 B O L D J M, .j35 B O L D L M, .j35 B O L E F G, .j35 B O L E F J, .j35 B O L E G I, .j35 B O L E J M,
  .j35 B O L I J K, .j35 B Q O D L M, .j35 B Q O E L M, .j44 D J F I E F, .j44 D J F I E G, .j44 D J G I E F, .j35 D J I E F G, .j35 D L E F G I,
  .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F G I K, .j35 D L G E F I, .j35 D L G E F K, .j35 D L G E J K
]
private def sp35 : List (OrigSpec) := [
  .j35 D L G F I K, .j35 D L I E F J, .j35 D L I E G J, .j44 D M F I E J, .j44 D M F I E K, .j44 D M F I G J, .j44 D M F I J K, .j44 D M F L E G,
  .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L F J, .j44 D M G L J K,
  .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E J, .j44 D M I L E K, .j35 D M F E G I, .j35 D M F E G K, .j35 D M I E F G, .j35 D M I E F K,
  .j35 D M I E G J, .j35 D M I E J K, .j35 D M I F G J, .j35 D M I F J K, .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F J, .j35 D M L E F K
]
private def sp36 : List (OrigSpec) := [
  .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F G K,
  .j35 D M L F I K, .j35 D M L F J K, .j35 D M L G I K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O F G L M, .j44 D O F L G J, .j44 D O F L G M,
  .j44 D O F L J M, .j44 D O G L F I, .j44 D O G L F J, .j44 D O I L E F, .j44 D O I L E G, .j44 D O I L F G, .j44 D O I L F J, .j44 D O I L F M,
  .j44 D O I L G M, .j44 D O L M F G, .j44 D O L M F J, .j35 D O E F I M, .j35 D O E F L M, .j35 D O F E G I, .j35 D O F F L M, .j35 D O G E F L
]
private def sp37 : List (OrigSpec) := [
  .j35 D O G E L M, .j35 D O G F I M, .j35 D O G F L M, .j35 D O I E G I, .j35 D O I E G J, .j35 D O L E F G, .j35 D O L E F I, .j35 D O L E F J,
  .j35 D O L E G I, .j35 D O L E G J, .j35 D O L E I K, .j35 D O L E I M, .j35 D O L E J K, .j35 D O L E J M, .j35 D O L F G I, .j35 D O L F G J,
  .j35 D O L F G M, .j35 D O L F I M, .j35 D O L F J K, .j35 D O L F J M, .j35 D O L G I M, .j35 D O L G J K, .j35 D O L G J M, .j35 D O L I J K,
  .j44 D Q F O E F, .j44 D Q F O E I, .j44 D Q F O E J, .j44 D Q F O G I, .j44 D Q F O G J, .j44 D Q F O I K, .j44 D Q F O I M, .j44 D Q F O J K
]
private def sp38 : List (OrigSpec) := [
  .j44 D Q F O J M, .j44 D Q F O L M, .j44 D Q G O E K, .j44 D Q G O F I, .j44 D Q G O F J, .j44 D Q G O F K, .j44 D Q G O I K, .j44 D Q G O J K,
  .j44 D Q G O L M, .j44 D Q I O E I, .j44 D Q I O E J, .j44 D Q I O F G, .j44 D Q I O F I, .j44 D Q I O F J, .j44 D Q I O F K, .j44 D Q I O F M,
  .j44 D Q I O G I, .j44 D Q I O G J, .j44 D Q I O G K, .j44 D Q I O J K, .j44 D Q I O L M, .j44 D Q L O E F, .j44 D Q L O F G, .j44 D Q L O F I,
  .j44 D Q L O F M, .j44 D Q L O G M, .j44 D Q L O I K, .j44 D Q L O L M, .j44 D Q M O L M, .j35 D Q F E G I, .j35 D Q F E I M, .j35 D Q F G I M
]
private def sp39 : List (OrigSpec) := [
  .j35 D Q G F I M, .j35 D Q I E L M, .j35 D Q L E I M, .j35 D Q L E J M, .j35 D Q L E L M, .j35 D Q L F G I, .j35 D Q L F G J, .j35 D Q L F I M,
  .j35 D Q L F L M, .j35 D Q L G J M, .j35 D Q O E G I, .j35 D Q O E G L, .j35 D Q O E I K, .j35 D Q O E L M, .j35 D Q O F G I, .j35 D Q O F G J,
  .j35 D Q O F G M, .j35 D Q O F I K, .j35 D Q O F I M, .j35 D Q O F J M, .j35 D Q O F L M, .j35 D Q O G I K, .j35 D Q O G I M, .j35 D Q O G L M,
  .j35 D Q O I L M, .j44 D R F Q G I, .j44 D R G M E K, .j44 D R G M F I, .j44 D R G Q F I, .j44 D R I M E K, .j44 D R J M E K, .j44 D R L M F I
]
private def sp40 : List (OrigSpec) := [
  .j44 D R L Q F G, .j44 D R L Q F I, .j44 D R L Q G I, .j35 D R L E G I, .j35 D R L E G J, .j35 D R L F G I, .j35 D R L F G K, .j35 D S F G I Q,
  .j35 D S G L M Q, .j35 D S L E F G, .j35 D S L E I L, .j35 D S L E I R, .j35 D S L F G I, .j35 D S L F I L, .j35 D S L G M O, .j35 D S L G M R,
  .j35 D S L G Q R, .j35 D S L I M O, .j35 D S L I M R, .j35 D S L O Q R, .j44 E J G I F G, .j44 E K G I F J, .j44 E L G I J K, .j35 E L F G I K,
  .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F J K, .j44 E M F G J K, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G J
]
private def sp41 : List (OrigSpec) := [
  .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G L F K, .j44 E M G L J K, .j44 E M I L F K, .j44 E M I L G K,
  .j44 E M I L J K, .j35 E M G F J K, .j35 E M I F J K, .j35 E M I G J K, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K,
  .j35 E M L G J K, .j35 E M L I J K, .j44 E O I L F G, .j44 E O I L F L, .j44 E O I L G J, .j35 E O L F J K, .j35 E O L G I M, .j35 E O L G J K,
  .j35 E O L G J M, .j35 E O L I J K, .j44 E Q F O I K, .j44 E Q F O J K, .j44 E Q G O F J, .j44 E Q G O I K, .j44 E Q G O J K, .j44 E Q G O L M
]
private def sp42 : List (OrigSpec) := [
  .j44 E Q I O F G, .j44 E Q I O F J, .j44 E Q I O F K, .j44 E Q I O G I, .j44 E Q I O G K, .j44 E Q I O J K, .j44 E Q J O F G, .j35 E Q O F I K,
  .j35 E Q O F I M, .j35 E Q O F L M, .j35 E Q O G I K, .j35 E Q O G I M, .j35 E Q O G L M, .j44 E R G M F K, .j44 E R I M F K, .j44 E R I M G K,
  .j44 E R J M F K, .j44 E R J M G K, .j44 E R J Q G K, .j35 E S F O Q R, .j35 E S L O Q R, .j44 E T F L O Q, .j35 F L G I J K, .j44 F M G I J K,
  .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M I G J K, .j35 F M J I J K, .j35 F M L G I K, .j35 F M L G J K
]
private def sp43 : List (OrigSpec) := [
  .j35 F M L I J K, .j44 F O G L I M, .j44 F O G L J M, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J M, .j35 F O G J K M,
  .j35 F O L G I M, .j35 F O L G J M, .j35 F O L I J K, .j35 F O L J K M, .j44 F Q G O I K, .j44 F Q G O I M, .j44 F Q G O J K, .j44 F Q G O J M,
  .j44 F Q G O L M, .j44 F Q I O G J, .j44 F Q I O G K, .j44 F Q I O J K, .j44 F Q I O J M, .j44 F Q J O G K, .j44 F Q L O G I, .j44 F Q L O G J,
  .j44 F Q L O I J, .j44 F Q L O I K, .j44 F Q L O I M, .j35 F Q L G I M, .j35 F Q L G J M, .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G I M
]
private def sp44 : List (OrigSpec) := [
  .j35 F Q O G L M, .j35 F Q O I J K, .j35 F Q O I L M, .j44 F R I K G J, .j44 F R I M G K, .j44 F R I M J K, .j44 F R J O G K, .j44 F R J Q G K,
  .j44 F R M Q J K, .j35 F R L G I L, .j44 F S I O K R, .j44 F S J L M R, .j44 F S J O K R, .j44 F S J Q K R, .j44 F S L O G L, .j44 F S L O K R,
  .j35 F S G L M O, .j35 F S G L M R, .j35 F S G O Q R, .j35 F S I O Q R, .j35 F S L G I L, .j35 F S L G I Q, .j35 F S L G Q R, .j35 F S L I L R,
  .j35 F S L I M O, .j35 F S L I M R, .j35 F S L I O R, .j35 F S L I Q R, .j35 F S L O Q R, .j35 F S O I K R, .j35 F S O J Q R, .j35 F S O L M O
]
private def sp45 : List (OrigSpec) := [
  .j35 F S Q O Q R, .j35 F T G I L S, .j35 F T G L O S, .j35 F T I G I S, .j35 F T I J L S, .j35 F T L I L S, .j35 F T L I O S, .j35 F T L J L S,
  .j35 F T L M Q S, .j35 F T O L O S, .j35 F T O Q R S, .j35 F T S O Q R, .j44 G M I L J K, .j44 G O I L J K, .j44 G O I L J M, .j35 G O I J K M,
  .j44 G Q I O J K, .j44 G Q I O J M, .j44 G Q L O I K, .j44 G Q L O I M, .j44 G Q L O J K, .j44 G Q L O L M, .j44 G Q M O I K, .j35 G Q O I L M,
  .j44 G R I O J K, .j44 G R I Q J K, .j44 G R J M O Q, .j35 G R Q J K M, .j44 G S I L K R, .j44 G S I L M R, .j44 G S I L Q R, .j44 G S I O K R
]
private def sp46 : List (OrigSpec) := [
  .j44 G S J L M R, .j44 G S J O K R, .j44 G S L Q K R, .j44 G S M O K R, .j35 G S I O Q R, .j35 G S L I M O, .j35 G S L I M R, .j35 G S L O Q R,
  .j44 G T M Q R S, .j35 G T I J L S, .j35 G T L I L S, .j35 G T L I O S, .j35 G T O I R S, .j35 G T O L M Q, .j35 G T O M R S, .j35 G T O Q R S,
  .j35 G T S O Q R, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j44 I Q L O J K, .j44 I Q L O J M, .j44 I Q L O L M, .j44 I Q M O J K,
  .j35 I Q L J K M, .j35 I Q O J K M, .j44 I R L M J K, .j44 I R L O J K, .j44 I R L O K Q, .j44 I R L Q J K, .j44 I R M O J K, .j44 I R M Q J K
]
private def sp47 : List (OrigSpec) := [
  .j44 I R M Q O Q, .j35 I R K J K M, .j35 I R L J K M, .j35 I R M J K M, .j35 I R Q J K L, .j35 I R Q J K M, .j44 I S L M K R, .j44 I S L O K R,
  .j44 I S L O M R, .j44 I S L O Q R, .j44 I S L Q K R, .j44 I S M O K R, .j44 I S M Q K R, .j44 I S M Q Q R, .j35 I S L J K Q, .j35 I S L J K R,
  .j35 I S L J M O, .j35 I S L J M R, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L O Q R, .j44 I T L O M Q, .j44 I T L O R S, .j44 I T L S J K,
  .j44 I T L S Q R, .j44 I T M Q R S, .j35 I T L J O S, .j35 I T L J Q S, .j35 I T L Q R S, .j35 I T S O Q R, .j44 J R M Q K M, .j44 K S L O Q R
]
private def sp48 : List (OrigSpec) := [
  .j44 K S M O Q R, .j44 K S M Q Q R, .j35 L S R O Q R, .j35 L T O M R S, .j35 L T O Q R S, .j35 L T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))))) (.node (.node (.node (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))) (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29)))) (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))))) (.node (.node (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))) (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41)))) (.node (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P B D F,P M Q S,P Q S T,P A B D,P D F L],[k A A E,k A A Q,k D S Q,k D R K,k G O G,k E D T,k D E M,k E R Q]), ([N E F Q,P F G L,P R S T,P M R S,P A B D,P E F G,P D F I,N F Q R],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k B Q R,k D A K,k D D K,k A A L,k D R K,k A A O,k E B S,k E Q E,k F D F,k E E B,k E M J,k E L T,k E A A,k F A M,k D O R,k G S B,k B L J,k F K L,k E B R,k D M R,k D M E,k G I F,k B E L,k G Q A,k E L O,k D M O,k F F G,k D G Q,k F S F,k E A D,k I A E,k I B A,k D G R,k G A Q]),
  ([N D L M,P D L O,P R S T,P M R S,P A B D,P D F I,P F I M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A L,k D F T,k A A O,k E K A,k E K D,k E L T,k G S B,k B L J,k D D G,k D M R,k F B T,k F E R,k F T M,k E A D,k G E O,k I A E,k I B A,k B R O,k G A Q,k F K M,k D G R]), ([P F G L,P A B D,P R S T,P M R S,P E F G,P D F I,N F Q R,P E F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I B F,k A R O,k A A L,k D R K,k A A O,k B L S,k E E B,k E K D,k E M J,k E L T,k D R J,k D O R,k G S B,k B L J,k D D G,k D M R,k D Q F,k F B T,k F T M,k G E O,k G E R,k B R O,k B R R,k E F B,k E F E,k F S D,k G I F,k E L M,k G Q A,k B J K,k D M O,k D L I,k I B G,k F T J,k D T T,k F A Q,k D A L,k F D F,k E Q G,k B O A]),
  ([P A B D,P D F I,P R S T,P M R S,N F L M,P E F G,N F Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A L,k D O J,k A A O,k E E B,k E K D,k E L S,k E M J,k E L T,k D M J,k G S B,k B L J,k B R J,k D D G,k D K G,k D M R,k F B T,k G D S,k F T M,k I B I,k G E O,k B A B,k B A J,k G I G,k B R O,k G I F,k D M E,k G A F,k E L M,k E Q A,k F D D,k F I M,k B J K,k F A O,k F A I,k D G M,k D G Q,k F S R,k F R A,k D T I,k G R M,k G R O,k I A I,k G A K,k D G R]), ([N A B D,N B O Q,P E J K,P A J K],[k A A B,k A A E,k A A K,k A A Q,k E O S,k B M K,k D R K,k A A O,k F G S,k F L B]),
  ([P D F I,P M R S,P R S T,P E F G,P D I Q],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k A M J,k A A L,k D R K,k A A O,k E J F,k E F A,k E K D,k E M J,k E L T,k D F G,k G S B,k B L J,k A M B,k B R J,k D K G,k G A B,k I B K,k I B J]), ([P M R S,P D L M,P E F G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k E J T,k A A L,k D R K,k A A O,k B L D,k B L O,k E E B,k E F A,k E K D,k E L S,k E M G,k E M J,k A Q J,k B L E,k F A Q,k F G S,k B J A,k G S B,k A O S,k B R J,k D D G,k D Q F,k I B L,k E O S,k F B T,k E K E,k A D B,k F T M,k A T T,k G E R,k B Q E,k B S M,k B O S,k A D E,k A J J,k B R E,k D S B,k G J R]),
  ([N D F I,N A D L,P A J K,P A B D,P D F G,N G O Q,N F I J],[k A A E,k A A Q,k B Q E,k B S M,k D R K,k A A O,k A D E,k D S B,k E R M,k G J R]), ([N D G L,N I R S,P D F I,P D G O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A O L,k B J S,k A A J,k A A L,k A A O,k A O Q,k B J T,k E K B,k E E B,k E F A,k E K A,k A O R,k G T D,k D M K,k G S B,k A O A,k B L J,k B T A,k B R J,k D D G,k D K G,k D M R,k F B T,k I B K,k A K M,k D T I,k F A I,k G D J,k G R Q,k B R O,k G A L,k F I M,k D G R]),
  ([N G L M,N B D L,P E F G,N E F J,N A D L,P B E G,P F J K,P E J K],[k A A Q,k A A O,k G E D,k G I G,k E Q G,k F D F,k B O A]), ([P D L M,P E F G,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I B M,k A A J,k A A L,k D R K,k A A O,k D R L,k B M B,k E E B,k E F A,k E K D,k E L S,k E M G,k E M J,k A Q J,k G R T,k F A Q,k F G S,k F R G,k B J A,k D O R,k G S B,k I A R,k A O S,k B R J,k D D G,k D K G,k D M R,k D Q F,k E J R,k E O S,k F B T,k E K E,k A D B,k F T M,k A T T,k G E O,k G E R,k B O Q,k B O S,k E F B,k A J J,k D L I,k I B O,k F T J,k D A L,k I B R,k B F Q,k G A F,k B E E,k F D D,k I B Q,k D T I,k G R L]),
  ([P I R S,P D F I,P E F G,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I B S,k I A E,k A A L,k D R K,k A A O,k B L S,k E F A,k E K D,k E M J,k G R T,k D F G,k D M J,k D O R,k G S B,k B L I,k A M B,k B L J,k G A B,k B R J,k D D G,k D K G,k D M R,k F B T,k F E R,k I B K,k F T M,k D S F,k E A D,k G E O,k F E B,k F S F,k B R O,k F S G,k E F B,k F K L,k F S D,k B D R,k G I F,k D M E,k B D Q,k B E L,k F S I,k D A K,k I B J,k E L O,k E R K,k B J O,k B M D,k D G Q,k A B B,k B J M,k F D R,k G Q A,k E A Q]), ([N E F I,P D F I,P B D L,P R S T,N I R S,N I Q R],[k A A A,k A A G,k A A I,k A A M,k A A Q,k D G R,k D G Q,k A A L,k A A O,k E E B,k E F A,k E M J,k G T D,k F S F,k G S B,k B L J,k B R J,k D K G,k I B K,k E A D,k F A K,k I B B,k G A S]),
  ([P E F I,P E F G,N L O Q,N D O Q,N D L M],[k A A A,k A A B,k A A I,k A A K,k A A Q,k D M J,k D O R,k G S B,k D F T,k A A O,k B K B,k I A O,k B L J,k D D G,k D M R,k F B T,k F T M,k G E O,k B R O,k E F B,k F I M,k F K M,k G I F,k G A F,k D M O,k G I G,k G Q A,k E F E]), ([P D F I,P E F G,P R S T],[k A A A,k A A G,k A A I,k A A M,k A A Q,k I B S,k I B T,k A A L,k A A O,k B J S,k B L S,k E K D,k E M J,k G R T,k B J T,k G S B,k I D B,k B L I,k I D A,k B L J,k F E R,k D D G])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P E F G,P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I B S,k I D D,k A A L,k D R K,k A A O,k B L S,k E E B,k E F A,k E K D,k E L S,k E M J,k F L L,k G R T,k G S B,k I D B,k A L T,k B L I,k A Q R,k A R B,k D E D,k B L J,k G D B,k D D M,k B R J,k D F M,k D K G,k A T T,k I B K,k B S M,k D S A,k D S B,k G I G,k G J R,k F B B,k F J J,k E R E]), ([N F L O,N D L M,P D E G,N I Q R,P F G I,N L O Q,P F I M],[k A A Q,k G K E,k G K J,k D J E,k D Q B,k F K R]),
  ([N F L M,P F L O,P A B D,N D F G,P D J K,P G J K],[k A A Q,k A A O,k F J J,k G I Q,k D S K,k B S J]), ([P B D L,N I R S,P R S T,N D F G,P F I M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k D D M,k B J S,k A G F,k A A L,k D R K,k A A O,k B J T,k E E B,k E F A,k E L L,k E M J,k G T D,k F G S,k F G T,k D M J,k D O R,k G S B,k B L J,k B A B,k B R J,k D F M,k D K G,k D Q F,k G K R,k I B K,k G E R,k F J Q,k F A K,k B R R,k I D F,k I D G,k B D G,k F A T,k F T G,k E L K,k E R A,k F I G,k B T A,k D J F,k G A T]),
  ([N D F L,P D G I,P R S T,P D F O,N I R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A M Q,k B J S,k A A J,k A A L,k A A O,k B J T,k E K B,k E E B,k E F A,k E K A,k G T D,k D O S,k G S B,k B L J,k B R J,k D D G,k D K G,k D Q F,k F B T,k F D A,k I B K,k A K D,k D S S,k F A G,k G D G,k G O J,k B R R,k G A I,k F I G,k D J F]), ([N I R S,N D F G,P R S T,P F I M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D I,k D D M,k B J S,k A A L,k D R K,k A A O,k B J T,k E E B,k E K D,k E L L,k E M J,k G T D,k D M J,k G S B,k B L J,k B A B,k D D G,k D Q F,k G K R,k F E R,k F F D,k F A Q,k F Q S,k A I J,k B T A,k I D J,k A D F,k G A B,k B Q D,k G I Q]),
  ([P D F L,P F I M,P Q S T,P A B D,P F G I,N L O Q,N A O Q,N D F G,N D O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k G S B,k D R K,k A A O,k G A B,k B K B,k I A O,k B L J,k B R J,k D D G,k D F M,k D Q F,k E R M,k F B T,k G I Q,k I D G,k F T M,k B Q D,k B S J,k G K J,k G E R,k A D E,k I B E,k B R R,k F A Q,k G T M,k I D F]), ([N D F I,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D E,k B M G,k D D S,k A A L,k D R K,k A A O,k D G A,k B M F,k B L S,k E E B,k E F A,k E K D,k E L L,k E M J,k G R T,k A L J,k B A B,k D O R,k G S B,k B L I,k G K R,k B L J,k B R J,k D D G,k D F M,k D K G,k D Q F,k F B T,k F J E,k F J Q,k I B K,k F T M,k I D K,k I D L,k G E R,k I A E,k D E K,k F D A,k F J J,k B R R,k B D M,k B D G,k F A T,k F I G,k B D L,k B B F,k E R A,k D S S,k E L G,k B T A,k D J E,k F Q K]),
  ([P D L M,N E G J,P E G I,P G I L,P E F L,P B E F,N B O Q,N A O Q],[k A A E,k A A Q,k D R K,k F A Q,k F G S,k E Q F,k F D K,k B O D]), ([P R S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D E,k I D M,k A A L,k D R K,k A A O,k B R L,k D G A,k B L S,k E E B,k E F A,k E K D,k E M J,k G R T,k A J M,k D F G,k D M J,k D O R,k G S B,k B L I,k A K R,k A M B,k B L J,k F T M,k G A B,k B R J,k D D G,k D K G,k D Q F,k G D K,k G D S,k I B K,k G E R,k G I Q,k D S F,k B R R,k D A B,k B S J,k E I E,k F T O,k F T R,k I A L,k B G F,k D J E,k B G E,k I D O,k D G G,k F E R,k F K R,k F S E,k F A K,k D Q B,k E A D,k I A D,k I B B,k G R G,k G A R,k D G I]),
  ([N L O Q,P B D L,P A B D,P D F G,N D L Q,P G I L,N I Q R,N D L M,P E G I,N E L M],[k A A A,k A A B,k A A I,k A A K,k A A Q,k I D Q,k G T B,k G S B,k A A O,k D R M,k B K D,k G T D,k E A G,k D Q O,k B L J,k F L F,k B K L,k D M R,k D Q F,k D R E,k G E O,k G E R,k B R O,k B R R,k F K R,k G B A,k G I F,k B E R,k E F B,k D G D,k D G G,k B D T,k F S E,k G T F,k E A B]), ([P G J K,P I M Q,P D F G,N D L S,N D L Q,N G Q R,N F G K,P F G I,P G I L,N E L M,P E G I,N G I O,N I Q R],[k A A A,k A A G,k A A K,k A A M,k A A Q,k I D Q,k A L J,k F T D,k E I D,k A A L,k D K R,k A A O,k F T F,k G Q I,k B L S,k I A B,k A Q J,k G E R,k G E S,k G Q K,k D R E,k D M M,k G O R,k B R R,k B R T,k B L J,k E B A,k F S T,k D D G,k D K G,k D M R,k F E R,k F L B,k G E J,k B M K,k B O Q,k I D R,k E F B,k A Q M,k D G D,k D G G,k G D K,k G Q Q,k F R K,k F O R,k D T S,k G R A,k F E I,k G B S]),
  ([N E G J,N A D E,N D L S,N E I M,P F G I,P G I L,N E J K,P A B D,N A L O,N G J K,P E G I,P D G J,N I O Q,N D L Q,N D L M,P D F G,N I L S,N J Q R],[k A A A,k I D Q,k D A M,k D J G,k D J J,k E I B,k D J M,k E A K,k B G K,k G T Q,k G S T,k F R S,k F T E,k B O G,k D O G,k D R S,k E T A,k D G B,k G T S,k E E M,k B O B,k G G O,k G G R,k G B T,k F E F]), ([N G K R,P E G J,N A L O,P G K Q,N I O Q,N D I J,P A B D,N B D G,N E G K],[k B T D,k D A O,k F R T,k F B M,k E T A]),
  ([P D E G,N G Q R,N A L O,P D F G,N I O Q,P A B D,P F G I,P G I L,N B D G,P I J O,N D L O,N I L S,N D L M,N D L S,N E I M,N G J K,P E G I,N D L Q,N J Q R],[k A A A,k A A I,k A A M,k A A Q,k I D Q,k E I B,k B T B,k E B A,k D Q E,k D K D,k A A O,k D R B,k A K I,k A L K,k F Q F,k B J I,k B G K,k G R T,k G S T,k A Q Q,k F L B,k D Q L,k B L J,k D R S,k I D T,k F K T,k F L F,k G T S,k F K S,k G B B,k D J Q,k D Q G,k I E A,k F O M,k F Q A,k B F D,k D I B,k G T Q,k D O G,k G G R,k B O R,k E F B,k D A D,k D G G,k F B L,k F R K,k E T A]), ([N E J K,P E J M,P G I L,N G J K,N D L M,P D F G,N E I M,N A L O,P E I O,N D L Q,P F G I,N B E J],[k A A A,k A A K,k A A Q,k A T L,k E I A,k B O G,k B S B,k G S G,k E T E,k F T A,k D Q O,k D O A,k D Q J,k F L F,k F E S,k F L E,k B A I,k D B F,k B O L,k E A M])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G J M,N D I M,N B D I,P F G I,P G I L,N G J K,N D L Q,P D G J,N D L M,P D F G],[k A A Q,k B E T,k F T I,k A L K,k F K J,k D O A,k F K K,k D B F,k F E G,k E A M,k B O L]), ([P G K R,N A D E,N J M R,N D L O,N B D I,P F G I,P G I L,N G J K,N D L Q,P D G J,N D L M,P D F G,N E I M,N A L O,P E I O,N D L S,P E G K],[k A A A,k A A G,k A A M,k A A Q,k I D Q,k A L K,k E I B,k A T F,k G G Q,k G G S,k D Q E,k A A L,k A A O,k D R I,k D R B,k F Q F,k E K O,k G B T,k A Q Q,k F E F,k I E E,k G B E,k I E D,k D L M,k D Q G,k F K I,k F B O,k F Q A,k B O J,k D B Q,k E O F]),
  ([P F G I,N I L S,N D L O,P G I L,N D L Q,N D L M,P D F G,N A L O,N D L S,P A B D,P I J O,P E G I,N J Q R,N E L M,N I Q R,N D L R],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A L J,k E I B,k F L D,k F O O,k G B D,k A A L,k A A O,k A L I,k D Q B,k B E R,k D Q D,k B J Q,k B L S,k I A B,k B G K,k F L L,k G E S,k G R T,k G S T,k D T B,k D Q A,k B R T,k D Q M,k B L J,k D R S,k F O K,k G B K,k F L F,k G T S,k A T J,k D L R,k I D S,k B S I,k B T B,k I E B,k B R S,k G G B,k A L A,k E T L,k E T A,k I E F,k D B G,k D L S,k F B O,k G T Q,k D L K]), ([P B D L,N I Q R,P A B D,P E G I,N F I J,P G I L,N D L M,P I J O,P D F G,P I J Q,N D O Q,N A O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A B G,k A S Q,k F A K,k G T B,k A G F,k A G G,k A A L,k D F T,k A A O,k A S O,k D R M,k A B O,k B J Q,k B L S,k F T B,k B G K,k G R T,k G T D,k E A G,k B J R,k B L T,k G E S,k I D R,k B L F,k D R S,k B R T,k A Q M,k E D G,k E E A,k D R R,k A K G,k I B D,k E A I,k E G G,k G T S,k I A A,k I E G,k A T S,k D B D,k D L G,k D L I,k D L M,k D L Q,k F O G,k F R R,k G G A,k A J G,k B R R,k E T A,k E T L,k B R O,k G E R,k G F G,k E M L,k G E O,k B F B,k D M S,k B O L,k G S F,k F E G,k F Q B,k G B T,k D L F]),
  ([N F G I,N B D L,N D L M,P E G O,P E G I,N J M R,N G I M,N I O Q,N F I J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k D B E,k D L E,k D L G,k A T S,k A A L,k A A O,k D R I,k B J I,k A S R,k D L M,k F E R,k G I F,k E L T,k D D F,k B L J,k D D G,k G S B,k E E A,k E K A,k E K M,k F O G,k G F I,k B R R,k B R T,k G F G,k E T L,k D M S,k E M L,k F E M,k B O L]), ([N I Q R,N D O Q,N D L M,P G I L,P E G I,N F I J,P D F G,P A B D,P I J O,P I J Q,N A O Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I E I,k A A L,k A A O,k B T T,k F D K,k B J Q,k B L S,k B G K,k F E R,k F L L,k G R T,k G T D,k E M I,k A G A,k B J R,k D D F,k B L F,k D O F,k D Q M,k B L J,k D R S,k B T A,k D R R,k F E O,k F L F,k D D G,k A O D,k G S B,k G S F,k A O B,k E E A,k E K A,k E K M,k I B D,k A I Q,k F Q B,k G F I,k E J G,k B T M,k B R T,k G T S,k A O E,k E J M,k D A Q,k I E J,k E B B,k F D M,k F O O,k B O J,k D B G,k B E Q,k G O R,k B E R,k B A I,k D B F,k D B K,k B Q G,k F L E,k B F E,k D Q G,k B F D,k F Q A,k G T Q,k D B Q,k D I B,k D B T,k F B L,k D A D,k E F B,k G F R,k B R Q,k E T L,k G G R,k E O F,k F O M]),
  ([N B F G,P J M Q,P B F J,N J M R,P D E I,N A L O,N J O Q,N I O Q,N F G K,N D I J,P E F J,P A B D,P I Q R,P D F G,N G Q R],[k A A G,k A A I,k A A M,k B K R,k B O J,k D F B,k D B K,k A A L,k G S D,k F R K,k E K A,k E T A,k F B L,k A B K,k D A D,k G F R,k G G E,k E T L,k E T F,k E O F,k D A T,k F O M]), ([P F G J,N G J K,P A B D,P F G I,P G I L,N B D G,P I J O,N D L M,P D F G,P E G I,N J Q R,P I Q R,P D F J,N D O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k E I B,k E I D,k F I F,k F L E,k F T Q,k A A L,k B J K,k D F T,k A A O,k D Q J,k B F I,k D Q K,k B L S,k E M E,k I A B,k F T M,k B G K,k F L L,k G R T,k G S T,k G A A,k B F G,k I A G,k G E S,k G S D,k D Q M,k B L J,k D R S,k B R T,k A Q K,k E E A,k E K A,k F L F,k G T S,k E G I,k E G J,k D L R,k D B Q,k D I B,k A T I,k I E L,k B S G,k F B O,k F D M,k E T A,k E A I,k A L A,k I E B,k G G B,k B R S]),
  ([N G J K,P F G I,P A B D,P G I L,N J Q R,N B D G,P I J O,N D L M,P D F G,P E G I,P I Q R,N D O Q,N B D F],[k A A A,k A A G,k A A I,k A A M,k A A Q,k I D Q,k B T B,k E I A,k E I B,k E I D,k A A L,k B J K,k A A O,k A L K,k B J D,k I A B,k B G K,k G S G,k G S T,k I E M,k D R R,k D R S,k B R B,k D B F,k D L J,k D L Q,k I A G,k G T S,k E Q Q,k F D M,k G S B,k F R S,k D L M,k E B M,k E A I,k E E A,k G B T,k E T A,k I E E]), ([P B D L,P F G I,P D F G,N F G K,P A B D,P G I L,N E L M,N B D G,P G J K,P I M R,P L O S,P L S T],[k A A A,k A A G,k A A K,k A A M,k A A Q,k I D Q,k E I B,k E I D,k E A B,k E A I,k A A L,k A A O,k F O O,k B L S,k I A B,k G E R,k G E S,k G S T,k B J J,k D J D,k G O R,k B R R,k B R T,k B L J,k D R S,k E B A,k F O K,k B K L,k D D G,k D M R,k G B T,k D R E,k F E D,k G E J,k F E I,k G B Q,k B O Q,k B G E,k E F B,k D G D,k D G G,k G Q Q,k F R K,k D T S]),
  ([P F G I,P I Q R,N D L M,P A B D,P G I L,P E G I,P D F G,N D O Q,N B D F,P D F I],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B A E,k E I A,k E I B,k E I D,k F I F,k F L D,k A L I,k G T I,k A A L,k B J K,k D F T,k A A O,k D Q B,k D T B,k E I J,k B L S,k I A B,k F T M,k B G K,k G R T,k G S G,k G S T,k B J J,k G E S,k B I B,k D Q M,k D R R,k B L J,k D R S,k B G T,k B R T,k I A A,k F L F,k I A G,k E G I,k I E O,k G E K,k I E Q,k B R R,k F E R,k D D G,k G O R,k G Q B,k F O G,k E K A]), ([N D O Q,P G I L,N D L M,P E G I,N F I J,P A B D,P D F G,N B D F,N A O Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B S M,k A A L,k A A O,k B L S,k B G K,k G R T,k B L T,k B G J,k B L F,k B L I,k F L G,k D R R,k B L J,k D R S,k D M G,k D M I,k B G L,k B G O,k I E K,k B J K,k I E R,k E K K,k A R A,k A T S,k D B D,k D G A,k G I F,k I D B,k D M Q,k E E A,k E K A,k E K M,k I B D,k G F I,k E K J,k B R T,k G T S,k I A B,k A K G,k D L M,k D L G,k A O I,k A S S,k F O G,k A O F,k A S R,k I E J,k B R R,k E T A,k E T L,k E A I,k G F G,k E M L,k G B T,k D M S,k B O L,k F E G]),
  ([P B D L,P D O Q,P A B D,N A O Q],[k A A A,k A A G,k A A I,k A A M,k A A Q,k F A K,k A A L,k A A O,k A Q L,k G D A,k G R T,k E A I,k B L F,k I B D,k D R R]), ([P G I L,P D F G,N D L M,N B D F,P E G I,N F I J,P A B D,N A O Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B S M,k I E S,k A A L,k A A O,k A E B,k I E T,k B L S,k B G K,k F L L,k G R T,k F D K,k F E R,k B L T,k B L F,k B L I,k D Q M,k A G A,k D R R,k B L J,k D R S,k F L F,k B T A,k D D G,k A O D,k G S B,k G S F,k A O B,k E K A,k I B D,k A I Q,k F Q B,k E J G,k G T S,k I A B,k A Q D,k B T M,k A D Q,k A O E,k A D D,k E J M,k D A Q,k I E J,k F D M,k F O O,k B O J,k G O R,k E O J,k B A I,k D B F,k D B Q,k B Q G,k F L E,k F Q A,k D Q G]),
  ([N B F G,N A D I,P L S T,P D F I,P D E I,N B D I,N D L O,P D F J,P D F G,N D L M,N G J K,N G O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k D B F,k D B J,k A A J,k D Q E,k A A L,k A A O,k F L E,k F O Q,k F M I,k B G M,k E M A,k F Q F,k B L S,k B G K,k G R T,k B I O,k E M E,k D Q I,k B L G,k D Q M,k D J L,k F Q A,k D R S,k F L F,k F B M,k B O J,k E O J,k D B Q,k G T S,k E G G,k E I M,k G E F,k G E T,k D G K,k B O E,k D A D,k E M S]), ([P D O Q,N G O Q,P D E I,P L S T,N D L O,N D L M,N B D L,P F G I,P E G I,P D F I,P D F J,P D F G,N G J K,N A O Q,P A B D,N I O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A O M,k B T T,k A E B,k A Q D,k A A J,k D Q E,k A A L,k A A O,k F A I,k B I O,k A D Q,k F A F,k B G M,k E M A,k F O T,k F Q F,k E M I,k B G K,k G R T,k B T B,k I F B,k E M E,k B L G,k D O E,k E O A,k F B O,k D R S,k B O L,k D G B,k D L O,k F E M,k F B I,k F F R,k D M S,k F Q E,k D D D,k G T S,k E G G,k G E E,k G F B,k B O B,k D A M,k E M T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J M R,N B E F,P E G I,P G J O,P D E I,P L S T,P D I L,P D G J],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k A A L,k B L A,k A A O,k B L S,k E J J,k B G K,k B K B,k G R T,k D R J,k G S D,k B K F,k B L I,k D O F,k B I O,k E K A,k D R S,k F Q D,k G T S,k E B I,k E G G,k G E E,k G F B,k B O B,k D A M,k E M T]), ([N B D I,P B F G,N D O Q,N B D L,N G I L,N I O Q,N F J K,N D L M,P E G I,N J O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k B T M,k B T T,k F E L,k B E D,k B J A,k B T K,k D D B,k D L D,k D O R,k D M Q,k A A L,k A A O,k A O G,k A I D,k B A F,k F B G,k G O M,k B L S,k E E A,k E K A,k E M I,k F L L,k G S G,k E J M,k B T B,k D M M,k A F J,k F F O,k F B O,k D R R,k D G F,k D L O,k I B D,k F B I,k F F R,k D A G,k I F E,k B K T,k D D D,k F Q E,k D M S,k E R T,k F E M,k B O L,k D B R,k A B I,k E O A,k G F L,k G F S,k E T R,k E T D,k E T L,k D A M,k E M L,k F K G]),
  ([P B F G,N I O Q,N J O Q,N B D F,N B D L,N D O Q,N G I L,N F J K,N D L M,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B S O,k B M T,k B T T,k I F F,k B G I,k B E D,k B J A,k D L D,k D O R,k A A J,k D M Q,k A A L,k A A O,k B I O,k A I O,k A I Q,k D T K,k G S A,k B E O,k E M A,k E K M,k E M I,k G R T,k G S G,k F F S,k F M E,k B E M,k B S E,k B L G,k D O E,k D R R,k D I D,k D G F,k A K S,k D R S,k I B D,k G E E,k B R Q,k E F D,k F I E,k F I S,k F J R,k D L L,k D I I,k G R I,k F M F,k G L K,k B S S]), ([N I O Q,N B D L,P D F I,P D F G,N D L M,N G I L,N B D F,P E G I,N A O Q,P A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B T T,k B E D,k B J A,k D D B,k D L D,k D O R,k A A L,k A A O,k B I O,k B E O,k F E Q,k B L S,k E E A,k E K A,k E K M,k E M I,k B G K,k F L L,k G R T,k G S G,k G O L,k B E M,k D Q B,k A T R,k B L I,k D O E,k D Q L,k D R R,k B I B,k G E S,k D R S,k F E O,k F L F,k I B D,k B I D,k B R T,k B A I,k B S O,k I F D,k I F G,k B O J,k D B F,k D B G,k D B J,k F L E,k F M D,k D Q G,k A I Q,k F Q A,k I F B,k E B I,k G Q L,k G Q O,k G T S,k D B T,k D B K,k D B Q,k D I B,k F B L,k D A D,k F I E,k G F R,k B R Q,k E T L,k G G R,k E O F,k F O M]),
  ([N B F G,N G O Q,P D F I,P D E I,N D L O,P D F J,P D F G,N D L M,N G J K,P L S T,P I L S,N B D L],[k A A I,k D B J,k F M D,k A I Q,k E B I,k I F B]), ([N B D I,P B E G,P E G I,N E F K,P I L S,P L S T,P E F G,P F G I],[k A A I,k F B I,k B T K,k B O B,k E B I,k E M T]),
  ([N B D L,P D F G,P E G I,P D F I,N B D F,N D L M,N G I L,N A O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B T T,k I F I,k B G I,k D L D,k D O R,k A A L,k A A O,k B I O,k B I G,k G S A,k B L S,k E J Q,k E K A,k E K L,k E M I,k I A B,k F L L,k G R T,k G O L,k B I I,k B S A,k B L F,k B L I,k D O E,k D Q L,k B G L,k D R R,k D R S,k F L F,k E M E,k I A M,k I B D,k B A I,k E I G,k E G G,k E I M,k B S O,k G R B,k G E E,k G E F,k D G K,k I F J,k B R Q,k B R S,k F F O,k E F L,k D G F,k G M A,k E F D,k F I E,k D L L,k D L O,k G R I,k F O B,k D A M,k I F K,k A I Q,k F J R,k F M A,k F M E,k D I I,k D A J,k D I D,k F M F,k F D I,k B S S,k G L K]), ([P I L S,P B D I,P L S T,P F G I,N D I J,N J O Q,N G O Q,P D F J,P D F G,N B D F,P A B D,P D E I],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A Q,k I D Q,k E E F,k E G G,k A A L,k D R K,k A A O,k D F G,k F M D,k F M E,k B L S,k G R T,k B K Q,k D G F,k D I D,k B L T,k D R J,k B L I,k D O F,k B K M,k B I O,k D R S,k G E E,k B R Q,k E F D,k F I E,k F I S,k F J R,k D L L,k D I I,k G R I,k F M F,k G L K,k B S S]),
  ([P D E F,N J M R,N G I L,N D L M,P E F J,P E F G],[k A A A,k A A I,k A A M,k A A Q,k F K O,k A A L,k A A O,k B L S,k F L L,k D M T,k F I E,k G O O,k D L M]), ([P B D I,N G I L,P A B D,N D L M,P D F G,P I J Q,N J O Q,N G O Q,N B D F],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k D T L,k D L D,k D O R,k A G E,k A A L,k A A O,k B L S,k E E A,k B G K,k G R T,k D F S,k E T A,k B L F,k B L I,k D Q M,k A F J,k B I O,k D R R,k B L J,k D R S,k F L F,k E S A,k G O L,k I B D,k D L R,k B A I,k B S O,k I F M,k G Q O,k G T S,k I A A,k I A B,k F R I,k F R K,k F R M,k F R T,k A T I,k B A O,k D G G,k D I E,k B S G,k B A M,k I F O,k A L A,k B R Q,k G F T,k B D B,k D O G,k G Q L,k G T Q,k B T D,k D E Q,k E O R]),
  ([P F G J,P E F K,P E F G,N G I L,P D F J,N B D I,N D L M,P D F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k F L E,k E I I,k B T K,k D O R,k D O S,k A A L,k A A O,k B D S,k D Q J,k D Q E,k B L Q,k B L S,k E E A,k E K A,k E K M,k B G K,k F L L,k G R T,k D Q B,k B K B,k E J O,k D Q I,k G F I,k F B O,k B L F,k B L I,k D O F,k D Q M,k E M B,k B I Q,k F Q A,k B R T,k D R R,k D R S,k F L F,k G E E,k I B D,k A J B,k B O J,k D B G,k E G G,k D B S,k G Q L,k G T S,k I A B,k D B T,k D B Q,k G F T,k G G R,k E T L,k F O M,k E O F]), ([N D E F,N B D I,N D L S,N G I L,P D F J,N D L M,P D F G],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B T K,k D D B,k D I T,k D L D,k D O R,k D O T,k A F T,k B R L,k B R Q,k A A L,k D F T,k A A O,k A I D,k F L D,k A Q O,k A F S,k I F R,k B L S,k E E A,k E K M,k G D A,k F L I,k F L L,k G R T,k B L T,k D Q A,k G A G,k D M Q,k B T G,k B L F,k B L I,k D O F,k G O L,k G F I,k E M E,k D R R,k B L J,k D R S,k G E E,k B T B,k D B F,k D L K,k B R T,k D L O,k I B D,k F O K,k G B J,k I F E,k G Q M,k G T Q,k I A B,k D L M,k D O G,k F Q E,k B D D,k G G M,k G G O,k D M S,k G F T,k G B T,k E T L,k F E E,k F E G,k D A M,k B O L,k F K G,k E M L]),
  ([P E F G,N G I L,P E G I,N D L M,P D E F,N J O Q,N F J K,N B D I],[k A A A,k A A I,k A A M,k A A Q,k A Q R,k B T K,k D D B,k D L D,k D O R,k D M Q,k A A L,k A A O,k A J R,k A I D,k F B I,k G O M,k F L L,k G R T,k D A G,k B T B,k F I E,k B L F,k I F O,k D L O,k D R R,k I F E,k I B D]), ([P D F G,N B D F,P E G I,P A B D,N D L M,N A O Q,N F I J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k B S M,k I F A,k A A L,k D F T,k A A O,k D L D,k D O R,k I F L,k B L S,k B G K,k F L L,k G R T,k F L D,k E E A,k E K A,k A G G,k F A K,k B L T,k D F S,k B L F,k B L I,k D Q M,k D Q A,k D Q B,k F T B,k B I O,k D R R,k D R S,k F L F,k B G T,k B I B,k G E S,k G O L,k I B D,k E M E,k B R T,k B A I,k E A I,k B S O,k G B L,k G R B,k I F Q,k A I R,k I F S,k I F T,k D A D,k D G B,k F B L,k F B O,k F L E,k D I D,k B O J,k I F B,k D Q G,k E T I,k E B I,k F Q A,k G T S,k D B Q]),
  ([N E F J,P D F J,N D L M,N B D I,N D F G,N G J K,N F I M,P F G K,N G Q R,P A B D,N I L S,N J O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A J T,k D I D,k A A J,k D Q E,k A A L,k A A O,k F M J,k E M A,k I A B,k B G K,k F L B,k F L I,k G R T,k E M I,k B Q Q,k D G S,k D G T,k D I A,k B L G,k G S B,k G T Q,k I A F,k D R S,k E E A,k E K A,k D Q R,k G T S,k E T O,k B F K,k G L B,k D I B,k G J T,k F Q A,k E T T,k D K I,k D Q G,k G D L,k D A M,k E M M,k B O G,k F E F,k F E K,k G B T,k E A I]), ([P E F J,N B D I,P F G K,N D L M,P D E F,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k F K O,k E F M,k A A J,k A A L,k A A O,k D O A,k D M Q,k B L S,k B G K,k F L L,k G I M,k G R T,k B G M,k D F S,k D M T,k G S D,k F B L,k A R S,k D O F,k D Q M,k G T T,k B I O,k G T R,k E K A,k F K Q,k G I J,k D R Q,k F O F,k D A I,k E F K,k G L E,k I A J,k D Q R,k G L L])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D F J,P D G Q,P E G I,N F L M,P A B D,N G J K,P F G Q,N I L S,N D L M,N B D I,N D F G,N F I M,P F G K,N J O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A A J,k D Q E,k A A L,k A A O,k E M A,k B L S,k I A B,k B G K,k F L I,k G R T,k B L T,k D F S,k G S I,k B L G,k D Q M,k D R R,k B L J,k D R S,k D M R,k G T S,k G S B,k E K A,k E K M,k I B D,k A T R,k G E L,k B R L,k I G D,k B Q Q,k D I B,k I G B,k F Q A,k G B R,k G M E,k G Q O,k D Q G,k E A I,k E D D,k F D K,k G D Q,k D A M]), ([N B E G,P D E J,N J M R,N D F J,N A D F,N D L M,N E G K,N G J K],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k B O E,k A S T,k D A M,k B R S,k A A L,k E O G,k F K S,k B L S,k D A S,k D A T,k D Q I,k G S B,k F O M,k E K A]),
  ([N B D I,N D F G,N D L M,P A B D,N B D F,P E G I,N F L M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A G K,k B S J,k B S K,k B S L,k A A L,k A A O,k B L S,k B G K,k F L L,k G I Q,k G I R,k G R T,k B L T,k D F S,k A I M,k B T G,k B T I,k B T B,k B S M,k B L F,k B L I,k D Q M,k B I O,k E M E,k D R R,k B L J,k D R S,k G I J,k D Q F,k G S B,k G S F,k E E A,k E K A,k E K M,k I B D,k F O S,k A T R,k E I M,k G E L,k G T S,k I A A,k I A B,k B R L,k B T S,k A O J,k I G E,k B S O,k G K A,k E T M,k F O E,k A D A,k D G M,k G D M,k G D O,k B Q A,k I G F,k E M M,k F B K,k B O G,k D J K,k F Q E,k D K I,k F E F,k F E K,k G B T,k E A I]), ([N B D F,N F L M,N D L M,P E G I,P A B D,P D F L,N A O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A A L,k D F T,k A A O,k B L S,k B G K,k G I R,k G R T,k B L T,k D F S,k B G J,k B S M,k I G A,k B L I,k D O F,k D Q M,k B I O,k F L G,k A G K,k B S J,k B S K,k I G G,k B L J,k G I Q,k G I J,k A G M,k F A J,k D M I,k B T B,k D Q F,k A M D,k F B S,k B G O,k G S B,k G S F,k D T O,k D T Q,k F S S,k E E A,k D T R,k G T O,k I A A,k I A B,k G E L,k E T A,k B R L,k F R L,k F R S,k F K F,k B B L,k B F I,k D I F,k B S T,k B F G,k F R O,k A M G,k B S Q,k G J T,k G K A,k B F K,k D Q Q,k B S O,k D Q R,k I A K,k F R M,k G L M]),
  ([P E G K,N I L S,N F I J,N A O Q,P I M Q,N D J K,P A B D,P B D F,N E J Q,N J Q R,N E I O,N E F K],[k A A A,k A A I,k A A K,k A A M,k A A Q,k I D Q,k F A G,k A T Q,k G G T,k A R L,k B S A,k A A L,k A A O,k D Q R,k F S O,k B L S,k G R T,k G T Q,k D K B,k D K M,k D Q M,k A T M,k B T Q,k B I L,k B S D,k E O L,k G I J,k F A S,k D S F,k F J B]), ([N D F I,P B E J,P A B D,P D G I,N A O Q,N G J K,N D I O,N I O Q,P F G J,N F L O,N J Q R,N J M R,P A B F,P D E G,N F I J],[k A A A,k A A G,k A A I,k A A K,k A A Q,k D F K,k F I B,k B L S,k A T A,k D J I,k D J J,k D J K,k D J M,k B L T,k A S T,k G S B,k G S O,k G J I,k F R S,k B S B,k E E A,k D K I,k B T B,k F J A,k E O B,k F A B]),
  ([N I L S,N G J K,P B D F,P D G I,N A O Q,P A B D,N D I O,N F L O,N F I J,P E G I,N D J K,N E J Q,N E I O,N E F K,P I J Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A B A,k I A A,k A A J,k D F L,k A A L,k A A O,k D B A,k E M A,k B L S,k I A B,k B G K,k G R T,k B L T,k D R J,k B L G,k B I O,k B L J,k D R S,k D F M,k G T S,k F B D,k G S B,k G S F,k E O Q,k E E A,k A Q B,k D E G,k E S S,k D F J,k I G J,k B R S,k F M M,k D L G,k D R T,k D D O,k I G K,k A M I,k D S F,k G K B,k G I I,k D Q J]), ([N G J K,P B D I,P A B D,P B D F,N F L T,N J O Q,P D E I,N A O Q,N F L O,N F I J,P E G I,N E F K,P I J Q,N F O Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A B E,k A B A,k A G D,k D M F,k A K G,k A F T,k A A J,k D Q E,k A A L,k D R K,k A A O,k A B D,k A B M,k B G S,k E M A,k B L S,k G R T,k A D I,k B K O,k B L T,k D R J,k B L F,k B L G,k D Q M,k B K M,k B I O,k D R R,k B L J,k D R S,k D Q F,k F B D,k G S B,k E O Q,k E E A,k I B D,k D E E,k D E I,k E S S,k E T A,k G O F,k E T I,k F Q G,k F Q Q,k A S G,k B S G,k A K E,k A L A,k G F K,k B S B,k F Q J,k I G L,k B J F,k D T O,k E A S,k E D F,k E D L,k G O D,k B B G,k B J E,k G E F,k D L B,k B R S,k D R T,k G O A,k F J S,k F M B,k D D O,k G R B,k D J S,k A J A,k G J A,k D A Q,k G J D,k D J L,k D B I,k F D S,k G Q R]),
  ([N D I O,P I M Q,N F L S,N I O Q,N D F I,N B D G,P G J K,P G K Q,P D E G,P E G I],[k A A I,k A A K,k A A Q,k I D Q,k B J G,k B T M,k D E B,k B F A,k F R T,k F O A,k A A J,k A A O,k B I L,k A G Q,k F R S,k B M R,k B T D,k G O R,k G M J,k G O Q,k G O L,k A I I,k G Q G,k F I G,k B T O,k D R E,k D S Q,k F J E,k G Q Q,k G M G,k G O E,k D R Q]), ([P B D I,P B D F,P E G I,P A B D,P D F L,N D L M,N A O Q,N F I J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k A I A,k D S K,k D S O,k D S Q,k E Q D,k E Q T,k E R J,k F A G,k B G I,k A F R,k A G E,k A A L,k D F T,k A A O,k A G T,k B G G,k A K G,k B L S,k G M L,k F A M,k F A R,k F B E,k G R T,k D T M,k B L I,k D O F,k D Q M,k D F E,k B L J,k F F J,k B G L,k D F F,k E M E,k B G O,k I G M,k F F L,k G E R,k G O L,k B R R,k D T B,k E F T,k F K R,k F K T,k F S M,k A G I,k A I G,k I A A,k I A B,k D Q B,k D J Q,k A J D,k B T S,k B E M,k B A D,k D B J,k D S F,k B A K,k I G O,k E T A,k E E A,k G K J,k G Q B,k F J E,k A Q E]),
  ([P F I M,P I M Q,P A B D,P B D F,N B D I,N F L S,N F L O],[k A A A,k A A G,k A A M,k A A Q,k I D Q,k B B J,k G K J,k A A L,k A A O,k G M K,k E E A,k G M L,k G T D,k E S S,k D R S,k F Q O,k G M I,k B T L]), ([P G J K,P B D L,P E G I,P A B D,P B D F,N B D I,N F L S,N F L O,N B D J,N D L M,N E L M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A G L,k A A L,k D F T,k A A O,k D B M,k B L S,k G M L,k G E R,k G R T,k G K T,k B R R,k B L I,k G O L,k F K R,k B L J,k D R S,k E F T,k D Q B,k I A B,k I G R,k D B O,k F E T,k G T G,k D D G,k E A B,k G O R,k F O G]),
  ([N F L M,N D L M,P E G I,P A B D,P D F L,N A O Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I G I,k A A L,k D F T,k A A O,k A I A,k D S K,k D S O,k D S Q,k E Q T,k B L S,k B G K,k F L L,k G I R,k G R T,k A G T,k G M L,k F A R,k B L T,k I G Q,k B L F,k B L I,k G E S,k A G L,k A G O,k A I M,k D R R,k B L J,k D R S,k B R T,k A J E,k I G S,k A J O,k A K G,k D Q F,k A R A,k A I F,k G S B,k G S F,k B T B,k E E A,k I B D,k G J G,k E S S,k G O D,k D Q B,k G T S,k I G R,k B T R,k F J D,k F Q R,k D Q J]), ([N D L M,P D F L,P E G I,P A B D,N A O Q],[k I G T,k A M L,k A M M]),
  ([N D F I,P I K Q,N F O Q,N A D F,P K R S,N B E G,P D F L,P F L O,P B J K,P G J K,N E O Q,P A B D,P D J K,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A Q,k B Q E,k B Q F,k A L J,k A A L,k D R K,k A A O,k G K S,k B B K,k I D G,k B K B,k B J A,k B D G,k E I S,k G A B,k G G I,k D R G,k E B Q,k F D E,k G D G,k E J D,k B O D,k G T J,k E M R,k E S F,k D A R,k G F J]), ([P I M Q,P F I M,N A D L,N B E G,P D F L,N F O Q,N E O Q,P A B D,N L O Q,P E G I,N I O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A Q,k I D Q,k A D F,k G G G,k G K J,k B J G,k E Q S,k B R I,k D K A,k D R A,k G S B,k A A J,k A A O,k A R A,k A D O,k E J A,k B K B,k B K D,k G R T,k A D M,k G S K,k I A O,k B I E,k B Q J,k D R E,k B L J,k D D G,k D Q F,k I I B,k E I L,k E I O,k F T T,k D A E,k D R Q,k E A J,k E B Q,k E J B,k F G A,k G T F,k G D G,k B O D,k E Q I,k E S F,k D A R,k G F J])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N I K R,N B F G,P F I O,P G J R,N E O Q,P I K Q,N F I J,P A B E,P D E I,N F O Q,N B E I],[k A A G,k A A I,k A A M,k D A R,k B B E,k B I I,k A A L,k F T L,k G F J,k F O J,k E B Q,k A E A,k E S F,k D A E,k G G F,k D B L,k G L A,k E Q K,k B O I]), ([P I K R,N I M O,P E J K,P F J K,P D F L,P D E L,P K R S,P F L O],[k A A E,k A A I,k A A K,k A A M,k A A Q,k G T K,k G T F,k A A L,k A A O,k B L S,k D R J,k E G M,k E I R,k G E O,k G D S,k B R O,k E F Q]),
  ([N E G J,P F L O,N B D L,N E O Q,N F I J,N F O Q,P E J K,P F J K,P D F L,P D E L,P K R S,P G I L,N A D L,P E I L,P G I M,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A Q,k A D B,k A S I,k E Q O,k F D K,k G G K,k B G I,k B B D,k B R R,k A A O,k B O T,k B Q T,k B O D,k B J L,k B G G,k E G A,k E Q I,k G T A,k E F S,k I I F,k B L J,k D L A,k D O Q,k F D M,k I I E]), ([P F L O,N F I J,N B D L,N L O Q,N I M Q,N E O Q,N F O Q,P D F L,N A D L,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k I D Q,k B G I,k D K A,k D O R,k D R A,k G S B,k D Q B,k D R K,k G S Q,k A A O,k B G G,k D R E,k B K E,k B L J,k D D G,k D K G,k D M R,k D Q F,k F B T,k I I G,k G D G,k G E R,k G G I,k E G O,k F T M,k F F A,k G I Q,k G T L,k E B Q,k E S I,k B O I,k B O K,k F D M,k F D O,k D L A,k D M I,k G G J]),
  ([P B F G,N I K R,P E G I,N E O Q,N F I J,N B D L,N A D L,P F G L,P G I L],[k A A A,k A A B,k A A Q,k E Q J,k F D M,k B G I,k A A O,k B O K,k D L A,k B G G,k G S S,k G G J,k F D O,k B L J,k D M I]), ([N I K R,N F L O,N L O Q,N A D L,N F G J,P E G I,N E O Q,N F I J,N B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A Q,k B R F,k B G I,k D K A,k D M J,k D O R,k G S B,k D R K,k A A O,k A D E,k B G G,k A S M,k G S S,k B Q D,k G G L,k B L J,k D M R,k G I G,k I I J,k B O I,k D B D,k E Q K,k E G T,k D B L,k D O Q,k G K I]),
  ([N F I J,N I M Q,P E G I,P D L M,N A D L,N B D L,P G J Q,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A D F,k A A L,k B J L,k D Q B,k D R K,k G S Q,k A A O,k B Q E,k B L S,k G S R,k B J K,k B I R,k D R E,k B K E,k D R J,k F S B,k B I S,k B L J,k A Q G,k A M F,k B E B,k E K A,k E J E,k F D K,k G S B,k B F B,k D D G,k D M R,k F B T,k A D B,k A L E,k E G S,k I I I,k D I G,k G K F,k I I K,k B I K,k G T L,k E G O,k E J S,k G E O,k G E R,k D R D,k B O Q,k B O D,k B O S,k B I J,k E Q F,k E G D,k D A B,k D L I,k E F B]), ([P F I J,N E O Q,P E G I,N F O Q,N A D F,N B E G,P D F L,P A B D,N L O Q],[k A A A,k A A B,k A A E,k A A K,k A A Q,k I D Q,k G K S,k B G I,k E I L,k E K F,k D R K,k A A O,k B G G,k A R A,k B R M,k B L L,k E L E,k G I R,k B L J,k B D F,k E F O,k B K L,k D D G,k D F M,k D Q F,k G D F,k D R E,k D O Q,k I I B]),
  ([P D F L,P E G I,P A B D,N A O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I I A,k A A L,k D R K,k A A O,k A M K,k B L S,k E A A,k F A Q,k G R T,k B L T,k D R J,k A D F,k B L I,k F S L,k A Q G,k B L J,k A M T,k A O Q,k E K A,k E J E,k E J Q,k D M J,k D O R,k G S B,k F D K,k B K L,k D D G,k D M R,k D Q F,k B K K,k F B T,k E Q R,k A L E,k B R G,k E G S,k I I M,k I I L,k G G K,k I I D,k G I F,k F E T,k G I L,k F D M,k E Q K,k B O I]), ([N L O Q,P F G I,N F I J,N D F L,P A B D,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A Q,k D O R,k G S B,k A A O,k F I G,k B K B,k B R R,k I A O,k B L J,k D D G,k D Q F,k F B T,k G D G,k A K D]),
  ([N I K R,P E K R,N E I K],[k A T D,k A T E]), ([P E G J,N D G M,P L S T,N A I J,P A B D,P B D F,P D E J,P D E G,N F I J,N D F L],[k A A A,k A A B,k A A I,k A A M,k A A Q,k I D Q,k E O Q,k A K K,k F I B,k F I I,k B G I,k A A L,k A A O,k E O R,k A M B,k D S G,k B L S,k G R T,k B T E,k D F G,k B L I,k E M D,k D R S,k D E F,k G Q R,k G O B]),
  ([P F G I,P D E O,N D F L,N F I J,P E G I,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I I Q,k A A L,k A A O,k B L S,k E E A,k E K A,k E K M,k E L J,k B G K,k G R T,k B L T,k D R J,k A L F,k B S R,k B G J,k B L F,k B L I,k D Q M,k A F J,k A T R,k B D F,k B I O,k A K D,k D R T,k D R R,k D R S,k E S A,k G E Q,k G E S,k G D R,k G D S,k I B D,k D O O,k B R T,k B R S,k B S B,k B G L,k A K G,k F I G,k F J F,k F J G,k E M E,k G O L,k D J S,k D K I,k D D O,k F L Q,k G O O,k I I S,k D J K,k D J L,k G T S,k F L O,k G J A,k B T B,k E D I,k E O B]), ([N F G I,P E G I,N D F L],[k A A D,k A A I,k A A K,k D D M,k D L D,k A L R,k F I G,k A O D,k A G B,k B T A]),
  ([N F I J,N D F L,P A B D,P E G I],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I J A,k A A L,k A A O,k I I Q,k I I T,k B L S,k G R T,k E K M,k E L J,k B S G,k B L T,k B L F,k B S E,k B S R,k G I A,k G I B,k D R O,k D R R,k A K D,k A L G,k I B D,k G I D,k A K F,k B D O,k D T A]), ([P E G I,P A B D,N A O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I I O,k A A L,k A A O,k I J B,k B L S,k E K F,k E L E,k G I R,k D R J,k B R M,k B L J,k B D F,k E F O,k E L J,k D O R,k G S B,k F I G,k D Q F,k B R R,k G D G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P B D G,N G O Q,P I K Q,P F G L,P A B D,N L O Q,N A F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A Q,k I D Q,k E R A,k B G I,k D F G,k D R A,k G S B,k A A J,k D R K,k A A O,k D F A,k A O O,k E R B,k B L L,k G R T,k E K T,k E R D,k G S K,k B T O,k D R E,k F J Q,k E K S,k G K R,k D R Q,k E D K,k E L A,k E S M,k G T F,k F R E,k B T J]), ([P F I J,N D F L,P A B D,N A O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I J D,k B A R,k B G I,k G I E,k A T T,k A A L,k D R K,k A A O,k A S K,k D I K,k D I L,k B G G,k B A A,k B L S,k E L D,k E L E,k G I R,k A S J,k B A S,k E L F,k D R J,k D R R,k B L J,k D R S,k F A T,k B R T,k B A G,k B D F,k F I J,k E L B,k E L J,k D J T,k G S B,k I J E,k B K J,k D D G,k D K G,k B T A,k D R E,k F D A,k G E A,k F I L,k F A G,k E J I,k D I Q,k D I R,k F S Q,k B J K,k G M M,k G T L,k D J E,k D S R,k E L I,k F Q K,k D R D,k G O K,k B I J,k D T A,k G B F]),
  ([P D G I,N D F O,P B D F,N J K Q,P A B D,P F L M,N E G I,P I K R,N D F Q],[k A A A,k A A B,k A A E,k A A M,k A A Q,k I D Q,k D S J,k B G I,k A A L,k D R K,k A A O,k B G G,k B K B,k F I L,k B L A,k D R F,k I A O,k D I R,k B K T,k D R I,k B L J,k B K J,k D K G,k D R E,k G E A,k E J I,k F S Q,k B J K,k G T L,k D J E,k E L I,k F Q K,k D R D,k G O K,k B I J,k D T A,k G B F]), ([N D F G,P B D G,P I K Q,P A B D,N L O Q,N A F L,P F I O,P D E I],[k A A D,k A A G,k A A I,k D D M,k B B E,k D R A,k B A G,k B A B,k E L B,k I J E]),
  ([P I K R,P F L M,P F L O,P A B D,P B D F,P I K Q,N L O Q,N A F L,P F I O,N E G I,N D F Q],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A Q,k I D Q,k A S K,k D I J,k B J B,k G S B,k D R K,k A A O,k A S J,k G S D,k B I S,k B L L,k G R T,k B R T,k B L A,k B K T,k B K J,k D R E,k G T E,k G T F,k B D I,k B D K,k D S R,k I J G,k B T A,k I J I,k D S D,k D S E,k G L R,k G M T,k D R Q]), ([N L O Q,N D F L,N A O Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k D E K,k I J D,k I J F,k B G I,k B R I,k D F G,k D R A,k G S B,k D R K,k A A O,k B B D,k A S K,k B G G,k A M B,k B K B,k A S J,k B S M,k I A O,k B R T,k F A G,k B L J,k F I J,k D F M,k D J T,k F J J,k F A T,k A E G,k E R B,k I J J,k B R D,k B T J,k D I Q,k F I L,k B T A,k I J I,k D S B,k D S D,k G J L,k G L T,k E D R,k F Q M,k E S R]),
  ([P D F G,P B D F,P A B D,P L S T,P G I L,N D F J,N G L O,P J M O,N D F L],[k A A A,k A A D,k A A I,k A A M,k A A Q,k I D Q,k D R T,k D S A,k D S E,k A A L,k A A O,k D K S,k D K T,k G I T,k B L S,k G R T,k B I A,k D E G,k B L I,k B I L,k D R S,k G T S,k E D L,k G M S,k E O D,k D D R]), ([N D F L,P A B D,N A O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I J D,k I J K,k A A L,k D R K,k A A O,k A S K,k D I J,k D I K,k D I T,k A F L,k B L S,k E E A,k E K M,k E L J,k E L Q,k G R T,k E M E,k A F K,k B L T,k D R J,k B S E,k B S R,k B L F,k B L I,k D J L,k E S A,k B D F,k A K D,k D R R,k D R S,k F L O,k E O Q,k G D S,k I B D,k B S B,k F J G,k D K I,k F L R,k I J L,k D D M,k E K Q,k G T S,k I A B,k B T R,k D E R,k D J D,k G J I,k F A A,k E O K]),
  ([N E J M,N A F G,P A B D,N J M R,N F O Q,N D F O,N F L O,P G J M],[k A A Q,k B D J,k D K K,k F Q R,k G K L,k B T R,k E O K]), ([P E J K,N E I Q,P F G I,P B D F,P A B D,P D F L,N E G I,P F M Q,N E F O],[k A A B,k A A D,k A A G,k A A M,k A A Q,k I D Q,k D S J,k D S L,k D S O,k D S Q,k A Q T,k G D E,k D I J,k D I L,k A A L,k A A O,k G M B,k G M L,k B G J,k G D O,k G E A,k I A A,k G F K,k G I O,k B B I,k G K K,k B K J,k D I Q,k G M K,k D R E,k D J E,k G T L,k G M D,k G O G,k D K E]),
  ([N A L O,N D F I,P F G I,N E G I,P B D F,P A B D,P D F L,P D E F],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k E S S,k D S J,k D S K,k D S M,k D S O,k A S K,k D I J,k D I T,k A A L,k A A O,k A S J,k G L I,k G M B,k B L S,k G M L,k B R T,k G S T,k I A B,k B L T,k D O I,k F Q G,k F Q I,k B L J,k D R S,k D J D,k A F J,k A S G,k G T S,k F A A,k E R Q,k B S G,k D J K,k D E M,k A K E,k I J O,k I J Q,k B S B,k D K G,k F J A,k G S F,k G M I,k G J G,k D J B]), ([P B D F,P F G I,N E G I,P A B D,P D F L,P D E F,P F I L],[k A A A,k A A G,k A A I,k A A M,k A A Q,k I D Q,k D S K,k D S M,k D S F,k D I T,k A A L,k A A O,k I J R,k G L I,k E E A,k G S T,k G K E,k G S B,k B L J,k D R S,k D J E,k D K G,k B J K,k G E A,k E K R]),
  ([N F L O,N D F G,P A B D,P D F L,N E G I],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k A L S,k A S K,k D A L,k D D L,k D D M,k D I J,k D I L,k D I T,k A A L,k A A O,k A J I,k A Q T,k B A D,k B L S,k B G J,k G R T,k I J S,k B L T,k D R J,k B L F,k B L I,k A G K,k B S J,k B D F,k D R R,k D R S,k G I O,k G I Q,k G I R,k A S L,k B T B,k D J I,k B S M,k A S T,k G S B,k G S F,k E E A,k E K A,k I B D,k G J G,k A Q G,k E I M,k D J B,k G T S,k I A A,k I A B,k D J K,k D J M,k D G O,k F Q E,k F R S,k E T M,k D K I,k E T A,k E M M,k B O G,k F E F,k F E K,k G B T,k E A I]), ([N D F G,P A B D,N A O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I J D,k I J M,k B G I,k D D M,k A A J,k A A L,k D R K,k A A O,k A S K,k D A L,k I J T,k B G G,k B L S,k G R T,k A S J,k A M R,k D S K,k E I T,k E J A,k D R J,k B L I,k E J E,k B S J,k G S B,k G S K,k B L J,k D J I,k D R E,k D K G,k G I Q,k G E A,k E B D,k E I S,k F T G,k G K Q,k E M M,k F A K,k G T L,k B O F,k D I Q,k F D L,k G K M,k D J T]),
  ([P F G I,P F L O,P D F L,N E G I,P D F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A Q T,k B G I,k A S K,k D I T,k A A J,k A A L,k A A O,k A R B,k B G G,k E I B,k F I F,k E J A,k E I T,k A R F,k E G T,k G S T,k G S K,k G S B,k D I Q,k B L J,k D G T,k D R E,k D K G,k G E A,k I I F,k E I F]), ([P F L M,P E F G,P A J K,N E O Q,P D F L],[k A A B,k A A E,k A A G,k A A M,k A A Q,k A A L,k D R K,k B L S,k G A B,k G G I,k D R J,k E B Q,k E Q B,k F M T,k E S J,k E J M,k G J R])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N G I K,P F L O,P E F L,P K R S,N E G I],[k A A A,k A A I,k A A K,k A A M,k D I O,k D I Q,k A A J,k A A L,k G T F,k E K I,k E K G,k E F Q,k G S L,k G S B,k B R O,k D M R,k G D D]), ([P E F J,P F J K,N A O Q,P A E G],[k A A B,k A A E,k A A Q,k G D J,k D R K,k A A O,k A E F,k G E O,k F A R]),
  ([N G L M,P E F G,P A B D,N A O Q,N L O Q,P G I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A Q,k I J D,k B G I,k G S B,k D Q T,k A A O,k A S K,k B Q S,k D I J,k G D B,k B G G,k B L L,k B K B,k A S J,k B G J,k A T T,k I A O,k B R T,k B L J,k D M R,k G I G,k I K F,k B R O,k E F E,k G O T,k D J T,k D M I,k F L A,k E F I,k D T T,k D A E,k F D F]), ([N I K Q,N B D L,N A G L,N F I J,N E I J,P D E F,P E F L],[k A A A,k A A B,k A A I,k A A M,k A A Q,k B G I,k A A L,k A A O,k B G G,k B L S,k G R T,k B L I,k B L J,k D J T,k D M I,k F D L,k E F I,k B O F,k D A E,k E R G]),
  ([P E I K,P I K Q,N E I J,N G O Q,P B E G,N B D L],[k A A A,k A A B,k A A G,k A A K,k A A M,k G F M,k B G I,k B R T,k A A L,k B G G,k F T L,k F D L,k E B Q,k B O F,k E S G]), ([N B D L,P D F I,P A B D,N I K R,P E F L,P F L O,N E F J,N A G L,N E I J,P B E G,N F I J],[k A A G,k A A I,k A A K,k A A M,k B B D,k G F A,k B R O,k A A L,k B B E,k F M Q,k I K I,k E J M,k I K J,k D A R,k E R I,k B O A,k F D G,k F G A,k D G J,k E A J,k F T S]),
  ([P F L O,N B D F,N A O Q,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I J D,k I J M,k I K A,k B B D,k A A J,k A A L,k D R K,k A A O,k A S K,k B Q S,k D A L,k D I J,k A M R,k I K B,k E J A,k B L S,k E I T,k G R T,k A S J,k B G J,k A M G,k B A A,k D G A,k G S K,k D R J,k G S B,k B L I,k B R T,k A T T,k D R E,k B L J,k A K T,k B S M,k B R J,k D K G,k D M R,k E G S,k I K F,k I K D,k B R O,k G D S,k E F Q,k I K E,k G T F,k I K G,k F B B,k I K K,k D T T,k I E T,k F L G,k I D B,k D G J]), ([N I K R,N B L M,N A O Q,P A B D,N B D F,N D O Q,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I J D,k I J M,k I K A,k B G I,k A A L,k D D I,k A A O,k A S K,k D I J,k D I M,k D I Q,k B G G,k B L S,k G A B,k G R T,k G S S,k A S J,k B G J,k B G R,k E G T,k B L T,k G I R,k D K M,k D O F,k B I F,k B L J,k B R T,k F F K,k F L J,k D G A,k B S M,k F L A,k B O M,k B T A,k F L G,k A T E,k D J T,k I I R,k B B B,k D G J,k A T G,k F B A,k G Q E,k B S D,k B B A,k I D B,k B S F,k E O O,k D T F,k B S Q,k A F L,k E E A,k E L Q,k B T Q,k A K O,k A F K,k E S T,k E T K,k B F L,k F J M,k D T D,k G R F,k F Q T,k F R D,k F R F,k D B B,k D I F,k D M R,k E R S,k F F E,k G E I,k B O A]),
  ([N D G O,N G O Q,P G I L,P L S T,N E F J,P D G L,P A B D,P I J Q,P D F J],[k A A G,k B T F,k F R B,k D T E,k D I E,k G R J,k I A A]), ([P D G I,N E J K,P E F G,P B E F,P A B D,N A L O,P D F J,N F I O,N E G I,N E F J,N D L S,P L S T,P I M Q,N D O Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k G A E,k D I J,k D I L,k D I T,k A A J,k D K F,k A A L,k A A O,k D J A,k D J B,k E E M,k E J G,k E M A,k G R T,k E M F,k G I F,k I A A,k I A B,k B L G,k D G S,k D I E,k D J D,k D R S,k G S B,k F R M,k E T Q,k G B T,k G T S,k E K A,k E T A,k E M Q,k D I B,k B O G,k F Q A,k F E F,k D K I]),
  ([N F J K,P L S T,N E F J,P A B D,N A L O,P E F G,N F I O,N E G I,N D L S,P I M Q,N D O Q,N G L O,N E F K,N B D F],[k A A D,k A A G,k A A I,k A A M,k D A G,k A S D,k B S O,k D I K,k D I L,k D I T,k A A L,k I K Q,k E M E,k B T A,k D I D,k E S T,k F L T,k D T D,k I K O,k G R F]), ([P E F I,N E F J,P A B D,N B D F,N E G I,N D O Q,P B D L,N D L Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A Q S,k A Q T,k B R O,k A A L,k D R K,k A A O,k B L S,k A Q J,k G R T,k B L T,k F K L,k F K M,k I D B,k B L F,k B L I,k D O F,k D M B,k D M L,k D M O,k A Q M,k E E A,k E L Q,k D R R,k B L J,k D R S,k F K Q,k F O E,k B F L,k I B D,k D I F,k E A I,k G B I,k I K R,k G I F,k G I G,k B E I,k F Q B,k B A L,k E F G,k B T A,k G R D,k G R E,k G R F,k E S T,k D R Q,k G L D,k F R D,k G R K,k D R E,k B S Q,k G L J]),
  ([N A L O,N G O Q,P D F I,P A B D,N D L S,P G M O,N E F I,P I K R,P F J K,P A E F,P E F G,P B D L],[k A A D,k A A G,k A A I,k A A M,k A A Q,k I D Q,k A Q R,k E T S,k E T B,k D G L,k A A L,k A A O,k D I L,k G J O,k G B M,k B L S,k G J F,k I A A,k B L I,k B K J,k B L J,k D R S,k D R E,k D D G,k D K G,k G D O,k E I Q,k F O S,k B J K,k G T K,k D G Q,k G B O,k F R A,k F E D,k E S T]), ([N L O Q,N E F I,P D F I,P B D L,P A B D,P I K R],[k A A A,k A A I,k A A Q,k I D Q,k G S B,k A A O,k B K B,k B L A,k I A O,k B K T,k D R I,k B L J,k B K J,k D K G,k D R E,k G D O,k G T F,k E I Q,k E A B,k B J K,k F S F,k D G Q]),
  ([P F J K,P E F G,P D E F,P D F I,P A B D,N E F I,P I K R,P A E F,P B D L],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I L A,k A A L,k D R K,k A A O,k B L S,k E E A,k E L Q,k E A A,k G R T,k B L T,k D R J,k F K L,k B L F,k B F M,k D M B,k D R R,k G I G,k I B D,k E B T,k E A I,k G R F,k I K T]), ([N E F J,N D L Q,N B D F,P A B D,P I K R,P B D L,P D F G,N E G I,N F I J,N D O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A R R,k B S M,k I K S,k B Q S,k D I J,k D I L,k B R O,k A A L,k D R K,k A A O,k B R T,k B Q O,k D A E,k D G L,k I L A,k B L S,k A Q J,k B G J,k G R T,k A Q M,k E E A,k E L Q,k B L T,k F L A,k B L F,k B L I,k A R T,k D R R,k D R S,k I B D,k E A I,k E I M,k G T S,k I A A,k I A B,k D I B,k D I E,k D G O,k D J D,k A M I,k E T M,k F L S,k F O O,k A M G,k A B T,k A I K,k D G A,k E T A,k I L B,k A S D,k B B O,k B Q G,k B Q A,k G S F,k F Q A,k F O S,k D K I,k D G M,k G B T,k F E F,k B O G,k A B L,k E M Q,k E A R,k E T Q,k G R E,k F J K])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D E F,P D E J,N A L O,N D L O,N E G I,P E F J,P L S T,P A B D,N D L M],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k I D Q,k F K O,k A S K,k D I J,k F I D,k D I T,k A A L,k A A O,k E J G,k B L S,k F L L,k G R T,k I A B,k D M T,k B L I,k D O F,k D J D,k F O M,k D R S,k F K Q,k A O I,k E T Q,k G T S,k A O F,k D A T,k D J K,k E T A,k F Q E,k F B L,k E O I,k B O B]), ([P E F K,N G L S,P A B D,N A L O,P L S T,P J K Q,N D L O,N E G I],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A S K,k E M B,k D I T,k A A L,k D R K,k A A O,k A S J,k B L K,k B L S,k G R F,k G R T,k B R T,k B L T,k G Q F,k B L G,k D O F,k G S F,k D R S,k G D T,k G E E,k F O K,k F A D,k F Q B,k G R E,k E G G,k E O O,k B T A,k G G O,k E S T,k D O G,k F R F,k G T Q,k B T Q]),
  ([P D E F,N A L O,N D L O,N E G I,P E F J,P L S T,P A B D,N D L M],[k A K A,k I L E]), ([P B D L,N B D F,P A B D,N A O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A I B,k A B G,k F A K,k I E T,k I J D,k I K A,k A G G,k A A L,k D R K,k A A O,k A S K,k B Q S,k B L S,k A Q J,k F A M,k F T B,k F T G,k G R T,k A S J,k D R J,k I K M,k G I R,k B L F,k B L I,k D O F,k I L D,k D R R,k B L J,k A R F,k A R Q,k G E O,k I D B,k D M R,k A Q M,k E E A,k E L Q,k I B D,k B F M,k I L G,k B R Q,k G E B,k I L F,k E D E]),
  ([N D E F,N A L O,P A B D,N A O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I J D,k B R O,k B R Q,k A A L,k A A O,k B Q S,k B L S,k G R T,k I K F,k D R J,k B L F,k B L I,k D O F,k D R R,k B L J,k D M R,k G S B,k E K A,k E L Q,k I B D,k B F M,k I L F,k G E B,k E D E]), ([N D L O,P G L S,N B D L,N B D F,N A L O,N E G I,P D E F,P A B D,P D F G],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k D A A,k B Q S,k D I J,k D I K,k D I T,k A A L,k A A O,k B L S,k E L Q,k E M E,k G R T,k B L T,k D R J,k B L F,k B L I,k A Q G,k B F M,k D R R,k D R S,k I B D,k E D E,k E I K,k I L G,k G E D,k D G E,k G I G,k D I D,k B S O,k D A G,k F F Q,k F L T,k A I L,k E B F,k B T A,k E M Q,k E J G,k B O G,k G T S,k F E K,k D B Q,k D K I,k F Q A]),
  ([N L O S,N E F K,P F I L,N B D L,N F I K,N F L O,P K R S],[k A A I,k G L Q,k G T F,k D A I,k D G J,k F D G]), ([P M Q S,P G S T,P A B D,P B J K,P G L M,P D L M],[k A A B,k A A E,k A A Q,k D R K,k E J K,k G B G,k F D D,k D T J]),
  ([P L O S,N M Q S,P K R S,P D F I,P E J K,N F I K,P F I L,P D E F,P A J K,P G L S,P G L O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A Q,k B F T,k A A J,k A A L,k A A O,k B M E,k G R T,k B M A,k D R Q,k E J L,k E Q A,k F I M,k E B G,k D G J,k G D O,k G T K,k F M S]), ([P L S T,N A D L,N A L O,P D M O,N B D L,N F L O,P D F I,P G L S,P A B D,N L O Q,N A O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A Q,k I D Q,k A D S,k B G D,k B Q K,k B R K,k D I G,k I J D,k I K A,k I L J,k E I L,k D K A,k D M J,k G R S,k G S B,k A A O,k B G B,k A S K,k D A L,k D I L,k E I K,k E I M,k D O D,k B K B,k A S J,k D M A,k I A A,k I A O,k A E Q,k B K J,k B L J,k A E R,k D R E,k B R J,k D D G,k D K G,k D M R,k I K I,k E R L,k E R O,k E F M,k G K I,k I L M,k I L O,k G T F,k I L L,k F D J,k F I O,k B O A,k A O K,k E Q I,k E S G,k E J M,k D A R,k G F M]),
  ([P E F K,P E F L,N F I J,N E I J,P D E F,N B D L,P D F I,P G L S,N A L O,P B E G,N A D L,N A O Q,N L O Q,P D M O,N E F J,N B D M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A Q,k I D Q,k A D S,k B Q K,k B R K,k A S B,k A S E,k A S F,k B G I,k D K A,k D M J,k G S B,k D R K,k A A O,k B B M,k B G G,k B K B,k E Q M,k F D J,k F I O,k B L A,k I A O,k B Q O,k A I T,k B O A,k A O K,k B K T,k B L J,k E F I,k E F F,k I B R,k E Q I,k E S G,k E J M,k B K J,k B R J,k D M I,k D M A,k E J K,k D R E,k G F M,k I L O,k D A R,k G T F]), ([N L O S,N L O Q,N F L O,N B D L,N E I J,P D E F,N E F K,N A L O,P G L S],[k A A A,k A A B,k A A G,k A A I,k I D Q,k D I G,k F B F,k G L O,k D M J,k G R S,k G S B,k G I E,k I A Q,k I K I,k B K L,k G K I,k D R E,k I L L]),
  ([P G L M,N F I K,N A D O,P A J K,P A B D,P B J K,P K R S,P D F I,P E J K,P L O S,P F I L,P D E F,P G L S,P D L M],[k A A B,k A A E,k A A M,k A A Q,k A A L,k D R K,k A A O,k B L S,k E S L,k D R J,k B L F,k B F M,k D R R,k I L O,k E J K,k I L M,k E Q A,k G R R,k A D L,k F R G]), ([P F G I,N L S T,N E G I,N F L O,N L O Q,P D F G],[k A A D,k A A I,k A A Q,k G K E,k D I J,k D I T,k D J E,k G S D,k E I D,k D R F,k I A G]),
  ([P G L S,N A L O,N A O Q,P A B D,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I J D,k I J M,k I K A,k I L J,k I K L,k I L I,k A A L,k A A O,k A S K,k D A L,k D I L,k I L K,k B L S,k G R T,k A S J,k A D T,k A M O,k E K A,k D R J,k B L I,k A E A,k A D G,k D I G,k D M J,k G K G,k G S B,k A Q F,k B L J,k B Q E,k E S E,k B K L,k B R J,k D D G,k D K G,k D M R,k I L Q,k D R E,k E R L,k E F M,k I M A,k I L R,k D G A,k I L S,k I B R,k E S K,k I L T,k I K I,k G K I]), ([P F I K,P D E F,N E I J,N F L O,N A O Q,P D F I,N B D L],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A Q,k B A Q,k B G I,k E I L,k A A L,k D R K,k A A O,k B G G,k B L S,k B G K,k G J K,k E F I,k D R J,k B G J,k B L I,k D A E,k F L G,k B L J,k A Q G,k F A Q,k E K A,k D I G,k G K I,k E Q F,k D J T,k B O F,k F D L])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N L O Q,N F I K,N B D L,N F L O,N G L S,P A B D,N A L O,N A O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k I D Q,k D A A,k D O K,k I J D,k I L J,k B J B,k D K A,k D M J,k G S B,k D R K,k A A O,k A D T,k G R F,k A S K,k D A L,k B A T,k B I S,k B L L,k B K B,k A E A,k A S J,k B L A,k I A O,k B K T,k D R I,k B L J,k B K J,k D K G,k D M I,k D M R,k D R E,k G E A,k I K J,k E F M,k G R E,k B J K,k D J E,k G K E,k D G A,k I B R,k B F M,k B F R,k B G A,k G T E,k I L L,k D A R,k F D J,k E Q I,k B O A]), ([P I L S,N G L S,P G I L],[k B E F,k B E G]),
  ([N A L O,N B D F,P A B D,N A O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I J D,k I K A,k I K L,k I L I,k I L J,k I M B,k A A L,k D R K,k A A O,k A S K,k D A L,k D I J,k D I T,k B L S,k G R F,k G R T,k A S J,k I M F,k D R J,k B L F,k B L I,k I A B,k B D F,k D R R,k B L J,k D R S,k D J D,k G I R,k G T S,k B S M,k I M D,k I M E,k B F S,k E K A,k I B D,k B F O,k A Q G,k F F M,k F O O,k F E R,k I L G,k D B D,k D G A,k D D G,k D I B,k F F O,k G F O,k G J O,k G J Q,k B S O,k D A G,k D K K,k F J O,k F E K,k A I L,k B O G,k B T A,k E M Q,k E T Q]), ([N G L S,N E F J,N A D L,N B D M,N F I K,N B D L,N F L O,N L O Q,N E G I],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A Q,k I D Q,k D O K,k B A R,k D A L,k D I J,k D I L,k B J B,k D I T,k D K A,k D M J,k G S B,k D R K,k A A O,k G R F,k A R R,k G S D,k I M F,k B A T,k D G S,k B I S,k B L L,k B L A,k I A O,k I A A,k D R I,k B L J,k B K J,k D K G,k D M I,k D R E,k G E A,k I K J,k G R E,k B J K,k D J E,k G K E,k D G A,k I B R,k B F M,k B F R,k B G A,k G T E,k I L L,k D A R,k F D J,k E Q I,k B O A]),
  ([N B E F,P G L M,N E I J,P B E G,N B D L,P E J K,P D F I,N F I K,P F I L,P A J K,P G L S,P K R S,P D L O,P E I L,N A D L,N E F J,N F I J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k D A F,k B O A,k B R O,k A A L,k D R K,k A A O,k E A L,k E Q I,k E F J,k F I M,k E K A,k G S T,k A O K,k E J K,k D J R,k B L J,k E J M,k I L O,k D M I,k G T F,k I K J,k D A R]), ([P G L M,P B J K,P A B D,P G L S,P E J K,P D F I,N F I K,P K R S,P F I L,P A J K,N B D L,N F L O,N E I J,P B E G,P D L O,P E I L,N A D L,N E F J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k B A T,k B A R,k A O Q,k B R O,k A A L,k D R K,k A A O,k I M J,k E J Q,k E K A,k E R L,k F D J,k G S I,k D I G,k G Q D,k I L L,k D R R,k B F T,k I L O,k E J K,k I L M,k F D B,k G R R,k D T G,k F R G]),
  ([N B D F,P A B D,N A O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I J D,k I K A,k I K L,k I L I,k I M G,k A A L,k D R K,k A A O,k A S K,k B Q S,k D A L,k D I L,k B L S,k E E A,k G R T,k A S J,k D A A,k D K A,k D M J,k G K G,k G S B,k B L I,k B S M,k B L J,k B K L,k B R J,k D D G,k D K G,k D M R,k D R E,k F E R,k I K F,k A Q J,k F A Q,k B R O,k A Q I,k I M D,k F A L,k I M I,k I M K,k G E D,k I B R,k E D E,k D G A,k I M A]), ([P I L S,P A B D,P B D F,N F G T,P L S T,P G I L],[k A A I,k G M S,k E D L,k D D S,k E O D]),
  ([P A B D,N A O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I J D,k I J M,k I K A,k I M L,k A A L,k D R K,k A A O,k D I J,k D I K,k D I L,k D I T,k A B A,k A F R,k A F T,k A G J,k D S A,k D S D,k D S E,k E M O,k E Q D,k E R E,k B L S,k G R T,k E M E,k D T B,k G L T,k F A M,k F B B,k B L T,k B L F,k B L I,k D O F,k F I D,k G I G,k D R R,k D R S,k F F J,k D I D,k D G S,k A S D,k G S B,k G S F,k B S B,k E D Q,k E E A,k I B D,k G I S,k E S S,k E T I,k I M M,k F Q J,k G T S,k I A A,k I A B,k D B Q,k D B A,k D E O,k G I T,k E T J,k D K I,k F F B,k F J A,k F A D,k E O D]), ([N E F G,N F I L,N F G J,N G L M],[k A A I,k A A M,k A A Q,k D G B,k D G E,k A A L,k A A O,k B A D,k B L S,k B E A,k G O L,k D Q A,k B I L]),
  ([N G L S,P E F G,N I L S,N D I M,N A B D,N E F J,P J K Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k E M B,k G S B,k A A R,k B M I,k B M K,k B M L,k A A L,k A A O,k B L K,k B O A,k F K E,k B L S,k E E T,k G R F,k I A B,k B G K,k G R T,k D M D,k F G L,k B L G,k G J O,k D R S,k B Q Q,k D G T,k G T S,k E M K,k G T Q,k D I B,k F G G,k D K O,k G J Q,k G A J,k G A M,k D K K,k G Q M,k G R E,k E B R,k F J K,k D L G,k F G E]), ([P E F G,N I L S,N G L M,N A B D,N E F J,N D I M,P J K Q],[k A A A,k A A I,k A A K,k A A M,k A A Q,k I M R,k B M I,k B M L,k A A L,k A A O,k E F F,k B L S,k G R T,k G I G,k D K M,k B Q Q,k D I A,k F J M,k E M K,k I A F,k E E E]),
  ([P B D F,P D G K,P G K Q,N I O Q,P D F I,N B L O],[k A A M,k F G D,k B F J,k G J T,k F G F,k A L O,k A G J,k A L Q]), ([N B D G,N D L O,P F J M,N A B D,N I O Q,P D F I,N B L O,N E F G],[k A A A,k A A E,k A A I,k A A K,k A A M,k A A Q,k B M Q,k B M R,k B M J,k A A L,k A A O,k B L S,k G R T,k B L T,k D R J,k B L I,k D Q M,k A Q G,k B L J,k F K T,k F L K,k D J Q,k D G B,k I M T,k B M M,k B M O,k F L E,k F Q A,k D Q G]),
  ([N B D F,N D L O,P F J M,P F G J,N A B D],[k A A E,k A A M,k A A Q,k B M M,k B M O,k A A L,k F Q A,k B L S,k D Q I,k D R J,k F L E,k A Q G]), ([N E J K,N G L M,N A B D,P D F I,N E F J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A T B,k B M L,k A A J,k D K F,k A A L,k A A O,k E M A,k B L S,k B G K,k G R T,k B L T,k D Q S,k B L F,k B L G,k D K M,k B I O,k D R R,k B L J,k D R S,k F K A,k D J T,k D K G,k B G O,k G S B,k G S F,k E E T,k E K A,k I B D,k A J F,k F Q F,k B M S,k E E F,k F G I,k G T S,k I A A,k I A B,k I M S,k D I B,k D G A,k I O A,k A L I,k F G E,k G O R,k D G B,k I O B,k F G D,k G J S,k G K B,k D E T,k D Q J,k F F F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N G I K,N A D L,P F I L,N F G J,N I K R,P G I L,P D E F,P D F I,N D O Q],[k A A A,k A A Q,k D L A,k A A O,k E F B,k G S S,k B Q L,k B L J,k E Q L,k D O Q,k D G J,k F T S]), ([N G L M,P D F I,N A O Q,N E F J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I M O,k B G I,k E I L,k B R O,k A A L,k D Q T,k A A O,k A A R,k B M K,k I O D,k B G G,k B L S,k G R T,k B O A,k A T K,k E G K,k F I K,k F I Q,k F L B,k D Q S,k B L J,k D R S,k F A Q,k A Q G,k E G L,k A B F,k A D F,k A D K,k E K A,k B K T,k A A T,k B Q I,k B O O,k D M J,k D O R,k G S B,k B K J,k B R J,k D Q F,k D R E,k E O S,k A I S,k E E G,k E E L,k D R Q,k G A B,k E E K,k G I Q,k G T F,k B O I,k I O E,k E E D,k E E S,k G A D,k D G A,k D M I,k E M K,k E E Q,k B Q O]),
  ([P G L M,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k B M K,k A A L,k D R K,k A A O,k B L S,k G R T,k D R J,k B L I,k B F M,k B L J,k E L Q,k G S B,k B R J,k D K G,k E O S,k F I Q,k F L B,k G A F,k F F T,k E E L]), ([P D L M,N A O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I M O,k A A L,k D R K,k A A O,k B M I,k B M K,k I O G,k B L S,k F A Q,k G R T,k D Q S,k A B F,k B L I,k A Q G,k B L J,k E K A,k B O O,k G S B,k B R J,k D K G,k D M R,k E O S,k F I K,k E F M,k A I S,k A D F,k I O F,k E E L,k B Q E,k G A B,k G I R]),
  ([N D F I,P J K Q,P B E G,N I L S,N D I M,N A B D,N F I J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A M E,k I O G,k B Q E,k E M B,k G S B,k B M I,k B M J,k B M L,k A A L,k A A O,k B L K,k F I A,k F I B,k B L S,k E E T,k E L J,k I A B,k G R T,k I M S,k D E L,k D F I,k G S I,k B L G,k D K M,k D G A,k B D E,k D R R,k D R S,k F J B,k G J G,k F J I,k I B D,k E B E,k G M I,k D J B,k G A M,k F G O,k D K O,k G O R,k G T Q,k D J J]), ([N E F G,N I L S,N B L O,P J M O,N A B D,P E F J,P B E G,P J R S,N F G K],[k A A A,k A A I,k A A K,k A A M,k A A Q,k I D Q,k A R F,k B Q M,k D G D,k B M L,k A A L,k A A O,k E E R,k E O E,k B L S,k B G K,k G R T,k B F D,k F G J,k B L I,k G T Q,k D R S,k D K O,k G T S,k G A O]),
  ([N A O Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I M O,k I O I,k A A L,k A A O,k A A R,k B M I,k B M J,k B M K,k B M L,k I O G,k B M T,k B L S,k B G K,k F L L,k G R T,k F L B,k B L T,k D F S,k B M S,k B L F,k B L I,k D K M,k D O F,k D Q M,k D K F,k B I O,k D R R,k B L J,k D R S,k F K Q,k F K T,k B G M,k F K A,k D K G,k B O B,k B O E,k D J Q,k E M E,k G S B,k G S F,k E E J,k E E T,k E L J,k I B D,k A J F,k F G I,k F G R,k G J J,k E E F,k G T S,k I A B,k I O J,k I O D,k F F I,k F G M,k F I D,k B B T,k D M S,k D O A,k G K D,k D O B,k I O K,k F B R,k D L M,k F Q E,k G O S,k B M Q,k F G E]), ([P E F J,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O G,k A A R,k B M I,k B M J,k B M K,k B M L,k A A L,k A A O,k E F M,k F I D,k B L S,k B G K,k G R T,k D M Q,k B L T,k D Q S,k B L F,k B L I,k D K M,k D O F,k D Q M,k B G M,k B I O,k D R R,k B L J,k D R S,k E M E,k F K A,k D M R,k G S B,k E E T,k E K A,k I B D,k F G R,k A Q G,k F O F,k F O L,k F Q F,k F K O,k F K Q,k F K T,k B O G,k B M S,k D M S,k D O A,k B O B,k B O E,k D J Q,k E E F,k F G Q,k G K D,k G T S,k I A B,k A T O,k D K L,k I O K,k F B R,k D L M,k F Q E,k G O S,k B M Q,k F G E]),
  ([P J K Q,P E F G,N A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O G,k I O M,k G S B,k B M L,k B K I,k A A L,k A A O,k B L S,k E E T,k E K A,k G R T,k B L T,k D Q S,k F Q F,k B L F,k D K M,k G S F,k B I O,k B M S,k D R R,k F K A,k F G I,k I B D,k I M S,k E E F]), ([P E F G,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O L,k I O G,k I O M,k I O O,k B G I,k A A R,k B M K,k A A L,k D R K,k A A O,k A F I,k A R E,k A R J,k D G S,k B G G,k B O A,k B L S,k B K B,k A F B,k D J I,k A T T,k G I G,k D Q S,k B L A,k I A O,k A F D,k E E O,k F D F,k B I O,k B K T,k B L J,k E R O,k G O L,k B K J,k D K G,k E E M,k D R E,k F L B,k I B K,k G I F,k A Q G,k E E I,k F F T,k F G K,k E A T,k E E J,k E E L,k A B S,k E S D,k G Q A,k E Q E,k A D J,k G T L,k B Q O,k B Q I,k D L A,k E E Q,k G A D,k D M I]),
  ([N J K Q,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O L,k I O G,k I O M,k I O Q,k B M I,k B M K,k B K G,k A A L,k D R K,k A A O,k D G S,k D G A,k A F F,k B L S,k B G K,k B K B,k G R T,k A F D,k D Q S,k B G J,k B L A,k I A O,k E O S,k B I O,k B K T,k B L J,k G I K,k B K J,k D K G,k D Q F,k D R E,k F I K,k F L B,k I B K,k G O L,k A Q G,k E E G,k F F T,k E A T,k D R Q,k E E L,k E S D,k E E K,k G A B,k A D F,k G T F,k G I O,k G I Q,k G I R,k I O E,k B Q E]), ([N A B D],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O G,k I O M,k I O R,k A A R,k B M J,k B M K,k B M L,k A A L,k A A O,k B K I,k G S B,k B L S,k G R T,k E E T,k E K A,k E L J,k B L T,k D Q S,k B L F,k D K M,k D Q M,k F O L,k F Q F,k G J J,k G S F,k A Q G,k B I O,k D R R,k I O D,k B M S,k F K T,k F K A,k I B D,k F G I,k B O E,k E E F,k I O J]),
  ([N F G J,N E F G,P D E J,P F I L,P B D F,P J K Q,N I O Q,N J M R,N E F J],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I O S,k D D J,k D G B,k A R I,k D G A,k G S B,k A A L,k D S F,k G O R,k A K L,k B L S,k E E A,k E K A,k E L J,k B L T,k D R J,k F A A,k F O G,k B D F,k E O K,k I J R,k B T R,k F J G,k F L R,k D K I]), ([N D F L,P F G J,N F L O,N J M R,N F I J,P D E J],[k A A D,k A A E,k A A M,k A A Q,k I O S,k A A L,k I J B,k B L S,k A S K,k B L T,k D R J,k D J K,k B D F,k G J I,k F J G,k D K I]),
  ([P J M O,P F G J,N A L O,N E F I,N F I J,N J M R,N D F I,N F L O,P I M O,N D L O,P D E J],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k B K S,k B S M,k G J I,k I Q A,k A A L,k A A O,k E S S,k D J K,k D Q J,k D S O,k B L T,k G R T,k F I B,k G M L,k D Q L,k B R S,k F Q R,k G D M,k B T R,k F A B,k E O L]), ([N E F G,N D F I,N I L S,P D E J,P J K Q,N E F J],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O S,k D D T,k A K B,k B G Q,k D G A,k E M B,k G S B,k B K I,k A A L,k A A O,k I A A,k B L K,k B L S,k E E A,k E K A,k E L J,k I A B,k B G K,k G R T,k B L T,k D R J,k F Q F,k G J J,k D E B,k B L G,k G S F,k A F J,k B D F,k A K Q,k B Q E,k B S M,k F O E,k D R S,k F O K,k A A S,k E S S,k G T S,k E T G,k I O T,k G I Q,k I Q A,k I Q B,k D S O,k I J R,k D F O,k D K I,k G M L,k A K G,k E R R,k F J A,k F Q J,k F Q Q,k F A B,k G M I,k D B A,k B T Q,k E O B,k E O M,k G T Q,k B T B,k D Q R,k F Q L,k G G Q,k D J M,k B O E,k F B Q])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D F I,N I L S,P D E J,P J K Q,N E F J],[k A A A,k A A D,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O S,k A K B,k I Q D,k E M B,k G S B,k A A L,k A A O,k A J L,k A R J,k B L K,k B L S,k E L Q,k B G K,k G R T,k A J J,k A T T,k B L T,k B L G,k A M A,k B S M,k G S F,k D R S,k D S A,k G T S,k G I S,k D E G,k F J A,k G I T,k D K I]), ([P B D F,P G I L,P D E J,P E J M,P I M O,N A L O,P D F G,P D F I],[k I O S,k A G J,k E O D,k D T B,k F A D,k F J K]),
  ([N D G I,N B D F,P J K Q,N F G O,P F J Q,P D G L],[k A A A,k A A D,k A A G,k A A I,k A A M,k I O S,k B T A,k G S B,k A A L,k D T D,k E E A,k G R F,k E S T,k G J O,k F R B,k B S O]), ([N E G I,P E J M,N E F J,P J K Q,P F J Q,P D E J,P D F I,N I O Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O S,k A K B,k D J D,k E M B,k B J A,k D I T,k G S B,k B K I,k A A L,k D R K,k A A O,k B L K,k B L S,k E E A,k E K A,k E L J,k E L Q,k B I S,k G R T,k G S G,k B L T,k D R J,k F O L,k F J T,k B L G,k D R R,k G S F,k A Q G,k B F M,k A M B,k D R S,k I B D,k F J L,k I J T,k F O O,k I Q F,k D G A,k F O D,k I Q G,k A O I,k E T Q,k F Q B,k A O F,k D J B,k G I F,k E T A,k D A G,k E M Q,k B O G,k F E F,k F E K,k G B T,k E A I]),
  ([P D F G,N B D F,P D E F,P E G I,N I O Q,P J K Q,P G J M],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I O L,k I O S,k A J G,k B G Q,k G S B,k A A L,k A A O,k A E T,k B I D,k B L S,k E K A,k B E S,k A F A,k D R J,k F O G,k A Q G,k A E M,k D L G,k G O R,k F L E,k F L F,k E D R,k D G B,k B A I,k E F B,k I F Q,k I F T]), ([N B D F,P E J M,N I O Q,N J Q R,N B D J,P F J Q,P D E J,P J K Q,P E G I,P D E F,P G J M],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I O S,k I Q J,k G S B,k A A L,k B L S,k E E A,k E K A,k E L J,k D R J,k A Q G,k B D F,k I G G,k E T A,k F R J,k F R M,k F S A,k D B A,k B S O,k B T Q,k F E A,k G L G,k F R Q]),
  ([N J M O,N I O Q,P D F I,N J Q R,P D E J,P J K Q,N E F J],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I O S,k A K B,k D I E,k B J A,k G S B,k A A L,k D R K,k B L S,k E E A,k E L Q,k B I S,k D F Q,k D K J,k D Q I,k D R J,k I Q I,k A F J,k B F M,k E R R,k I Q K,k A G R,k D S F,k E S S,k G I I,k A L M,k I M Q,k A K J,k A J J,k F M M,k D R T,k D L G]), ([N I L S,P D E J,N E F J,P J K Q],[k A A A,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O S,k I Q E,k B G Q,k E M B,k G S B,k A A L,k A A O,k I A A,k B L K,k B L S,k E E A,k E K A,k E L J,k E L Q,k I A B,k B G K,k G R T,k B L T,k G S I,k I Q L,k B L G,k D Q M,k G S F,k D R R,k F O M,k D R S,k F O S,k I B D,k D K K,k G T S,k B R A,k D A T,k D I B,k A E D,k F Q A,k G I T,k G J E,k G K B,k D S F,k E T M,k E T T,k B S O,k E O G,k D G M,k G D M,k B O E,k F B K,k D J K,k G J I,k G O S,k B Q D,k E I K,k F O O,k G R E,k G I F]),
  ([N B D F,P I L S,N J O Q,P L S T,N D L M,N D I J,N E G K,N G L O,N E F J,N F I J],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k D I D,k B S M,k B R O,k D J O,k A A L,k A A O,k E I M,k B L S,k D G L,k D M J,k G J B,k D F S,k E K A,k B S K,k B F M,k B I O,k G I K,k B S O,k D A G,k F L T,k F M E,k A Q A,k D T O,k E B I,k A O T,k E M S,k E A I,k B O E,k A I L,k F B M,k B T A,k D J L,k E J G,k F O Q,k D I S,k I M Q,k I F T]), ([P D F G,P I L S,P L S T,P B D F],[k A A I,k I O S,k D R T,k D S E,k D L D,k I M M]),
  ([P I L S,N E F J,P L S T,N F I J,N D L M,N D I J,N G L O,N J O Q,P D E I],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k D F D,k D I D,k E G G,k A A L,k A A O,k B G S,k D K A,k B L S,k G R T,k B B R,k E E A,k B L T,k D F S,k B L I,k D Q M,k A F J,k B I O,k D R S,k E S A,k G E F,k B R S,k I Q O,k I Q Q,k D D M,k E K Q,k D I S,k G O L,k I J B,k D D O,k A I A,k D S Q,k E A I,k G O D,k G O F,k A O T,k G J A,k A Q A,k D E S,k D J L,k F J S,k E O R,k F I T,k D J S,k G Q R,k F M G,k B T E]), ([N E F J,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k G S B,k B R O,k B K I,k A A L,k A A O,k B G M,k B L S,k E E A,k E K A,k E K M,k E L J,k E L Q,k G R T,k E M E,k B L T,k D R J,k F Q F,k G F I,k G J J,k B L F,k D O F,k G S F,k A Q G,k B D F,k B R T,k D R R,k F K Q,k F O K,k I B D,k D K D,k I Q R,k I A B,k I Q M,k B S B,k A S D,k G D S,k G G D,k G K A,k E F R,k A L B,k F O E,k A L A,k G D O,k E T A,k F O S,k I G R,k B S M]),
  ([N D F G,N I L S,N B D F,N J Q R,P D F J,N A L O,P I M Q,N E L M,N D L M,N F L O],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k B S K,k B S R,k A A L,k A A O,k I J T,k B L S,k I A B,k G R T,k D F S,k B L I,k D O F,k D Q M,k B D F,k B L J,k G E L,k I G G,k B R L,k E T A,k F K Q,k F R M,k D I F,k B D A,k G L F,k F R O,k D Q R,k B S Q,k G T Q,k B B Q]), ([N E F G,P D F G,N I O Q,N J Q R,N A L O,N J O R,N D I J,P E F J,N D L O],[k A A A,k A A E,k A A I,k A A M,k A A Q,k I O S,k A J K,k A R F,k A A L,k A A O,k F O I,k B L S,k G R T,k B F F,k D R J,k D Q M,k B F G,k A Q G,k D G G,k F L F,k F R K,k D A D,k E T A,k F B L]),
  ([P D E F,N J M R,N B D F,N I O Q,P D F G,P J K Q,P E F G],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I O S,k I Q S,k B J A,k G S B,k B K I,k A A L,k A A O,k A K A,k B L S,k E E A,k E K A,k G S G,k D R J,k F Q F,k D R R,k A Q G,k F I E,k I B D,k D L M,k I L E,k I Q J]), ([P B D I,P G J Q,N I O Q,P D G I,N B D F,P D F G,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A Q,k I O L,k I O S,k A I E,k B G Q,k G S B,k A A L,k A E T,k A B E,k B I D,k B L S,k E E A,k E K A,k A F A,k A B Q,k D R J,k E T A,k A E L,k A Q G,k F R S,k E D R,k I F Q,k D T B,k B T B,k B T F,k G O R,k A O F])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P G I O,N B D I,N F J K,P D E I,N A L O,P L S T,P G J M,N E L O,P E G I,N J M R,N G I M,N I O Q,N F I J,P D F G,N D L O],[k A A D,k A A G,k A A I,k A A K,k A A M,k I D Q,k I O S,k A S S,k B E J,k B E K,k F O G,k F O O,k A A L,k D R I,k A S R,k B I M,k B R R,k D B D,k D L F,k E L R,k E T L,k A Q G,k G F G,k E M L,k I E J,k D M S,k B O L,k E A I,k F E G,k G B T]), ([P G I L,P I M R,N B D I,P F G I,N G J K,P G J M,P D G J,N D L M,P D F G,P L S T,P L Q R,P B F G,P A F G],[k A A A,k I D Q,k I O S,k B E T,k E I B,k F D M,k G S T,k E A E,k E A I,k D R S,k I E E,k G B T]),
  ([N F G J,P E G I,P J K Q,N I L S,N B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I Q S,k B S J,k B G Q,k A T T,k E M B,k G S B,k B K I,k A A L,k A A O,k A R K,k I A A,k B L K,k B L R,k B L S,k E E A,k E K A,k E K M,k I A B,k B G K,k G R T,k D L Q,k B L Q,k B L T,k D R J,k G F D,k G F I,k G S I,k B L G,k G S F,k A Q G,k B S O,k B R T,k D R R,k D R S,k G F E,k A K G,k F O K,k I B D,k G T S,k I R D,k D L M,k I R B,k A I F,k I R E,k B R Q,k D L G,k G O R,k G O S,k B R B,k B T B,k D B F,k D L K,k D O A,k G T Q,k D O G,k B D D,k G G O,k G F T,k I R F,k E T L,k G Q M,k I F S,k G G M,k E A I,k F E J,k F E M,k D A M,k B O L,k F K S,k E M L]), ([N G I L,P F G J,P E F K,P D F J,P E F G,N D L M,P D F G,N B D F,P I J Q,N J O Q,N G O Q],[k I O S,k I F R,k I F Q]),
  ([N B F G,P J M O,N D L O,P B F J,P E F K,N J M R,P D E I,N A L O,N I O Q,P E F G,N G J O,N J O S,N G Q R,N F G K],[k D B K,k A J B,k B O J,k D B G,k G F R,k G Q S,k E T L,k D B T,k E O F,k G G R,k F O M]), ([P E G I,N I L S,N B D F,P J K Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O L,k I O S,k I Q S,k I R G,k B G Q,k E M B,k G S B,k B K I,k A A L,k A A O,k A R G,k B A A,k I A A,k B L K,k B G M,k A F Q,k B L R,k B L S,k E E A,k E K A,k E K M,k E L J,k I A B,k I A T,k B G K,k G R T,k B L B,k E M E,k B L Q,k B L T,k D R J,k F A E,k F Q F,k G F D,k G F F,k G F I,k G S I,k B L G,k D Q M,k A F G,k G S F,k A Q G,k A T R,k B S O,k B R T,k D R R,k D R S,k G F E,k A L L,k I B D,k G T S,k D Q B,k E O R,k A F E,k I Q T,k F L E,k F L F,k F O Q,k I R A,k B F E,k D Q G,k G Q J,k F I E,k B F G,k E S B,k F Q A,k G T R,k B R Q,k E B M,k D B Q,k D R Q,k I R I,k E I E,k I A J,k I R J,k F D M,k E A G,k E A I,k G D A,k I E G,k I E M]),
  ([N I L S,N B D F,P J K Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k I Q S,k I R K,k G S B,k A A L,k A A O,k B Q S,k B L S,k E E A,k E K A,k E L Q,k I A B,k G R T,k D R J,k G S I,k D O F,k A Q G,k B F M,k D R R,k I B D,k I L G,k B R Q,k G E B,k I L F,k E D E]), ([N B D F,P J K Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k I Q S,k I R L,k G S B,k B K I,k A A L,k A A O,k B G M,k B L S,k E E A,k E K A,k E K M,k E L J,k G R T,k E M E,k D R J,k F Q F,k G F D,k G F I,k G J J,k B L F,k D O F,k D Q M,k A Q G,k B I O,k B S O,k B R T,k B S M,k D R R,k I B D,k B J F,k E G G,k E I M,k B J E,k G E E,k G E F,k G I J,k B R Q,k B R S,k B S K,k F I D,k I L G,k E J G,k E G E,k D L B,k G R B,k I F M,k F B L,k I F T,k D A D]),
  ([P J K Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k I O S,k I Q S,k I R M,k G S B,k B K I,k A A L,k A F R,k E E A,k F B J,k F A E,k A J S,k E O Q]), ([P D F G,P B D F,P L M R],[k A A Q,k I D Q,k I O S,k I R O,k A A O,k D S A,k D S D,k B K B,k B L A,k D O A,k I A O,k D R I,k D S I,k B L J,k G L S,k D E D,k D F M,k G I G,k F J J,k E D O,k E R E]),
  ([N L O Q,N A L O],[k I O L,k A F O,k A F M]), ([P B D F,N A L O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k I R O,k I R R,k A F R,k A F T,k A A L,k A A O,k A B A,k B K G,k B L R,k B L S,k E K A,k E K M,k E L J,k E L Q,k B K B,k B K D,k A B J,k B L M,k D R J,k D F R,k D O A,k D R F,k I A O,k D Q O,k I R Q,k A F J,k A Q G,k A T R,k B D F,k B I O,k D S I,k I B D,k B L J,k D D M,k E R Q,k E R R,k E R T,k F L L,k G E S,k G I R,k D E D,k D D G,k D F M,k D Q F,k B R T,k G I K,k F E R,k F F A,k F J J,k G E R,k G O L,k I Q R,k D S F,k E A O,k I J S,k B R R,k I A B,k A K G,k I G S,k F K B,k F K D,k D T B,k E T A,k D Q B,k D J Q,k I G O]),
  ([P E G I,N A L O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O L,k I O S,k I R O,k I R R,k I R S,k A A L,k A A O,k A F I,k B K G,k B L R,k B L S,k E K A,k E K M,k E L J,k I A T,k B K B,k A F B,k D O M,k B L Q,k D R J,k B L A,k D R F,k I A O,k A F D,k A Q G,k A T R,k B D F,k B I O,k B K T,k I B D,k B L J,k E R L,k G E S,k G I R,k D D G,k D K G,k D M R,k D Q F,k E B M,k B R T,k B S M,k F E R,k G E G,k G E R,k G I Q,k G O L,k E A G,k E A I,k E G G,k B R R,k B S J,k G D A,k F K R,k G I F,k I E G,k I E R]), ([N A L O],[k A A A,k A A D,k A A E,k A A G,k A A M,k A A Q,k I O L,k I O S,k I R O,k I R R,k I R S,k I R T,k A A L,k A A O,k A F I,k D I J,k B L R,k B L S,k E K A,k E K M,k E L J,k B K B,k A F B,k B G J,k B L Q,k D R J,k B S R,k D R F,k I A O,k A F D,k A Q G,k A T R,k B D F,k I J T,k I B D,k B L J,k E R L,k G I R,k D D G,k D M R,k E B M,k B S M,k F E R,k G E O,k F L G,k E A I,k G D A,k I K S,k I L D,k D G J]),
  ([N E F I,P B D L,P D F I,N F I K],[k A A G,k A A M,k I O S,k I S A,k D G J,k A A L,k I L A,k E E A]), ([N D L M,P D F G,N B D F],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O L,k I O S,k I R O,k I S A,k A A L,k A A O,k A F I,k E E A,k B G K,k B K B,k B K D,k A F B,k D O R,k B G J,k B L A,k D Q J,k I A O,k D Q O,k A F D,k B K T,k F L E,k B L J,k F L F,k E R L,k B K J,k A T T,k D L J,k D D G,k D K G,k A D R,k D R E,k B S M,k F D T,k F E B,k F E R,k E B Q,k F L G,k A L D,k A M L,k I S B,k G E R,k G D S,k I D B,k B R R,k A Q S,k A R D,k A R M,k D G D,k I E R,k F T K,k I D R,k G Q T,k E A F])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N E L M,P E G I,N F I J,P D L M,P G J Q,P D F L,P E F G],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k A A L,k D K R,k A A O,k B F B,k B L S,k E E A,k E A A,k B G K,k B K B,k G E R,k D K Q,k D O R,k B G J,k B L A,k I A O,k B R R,k G E Q,k B K T,k B L J,k E B A,k B K J,k D M R,k D R E,k G E O,k B O Q,k E F B,k D L A,k G I F,k E G A,k E G B,k G T K,k I I L,k E B J]), ([P E G I,P B F L,N F G J,P D L M,P D F L,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k A T T,k A A L,k D R K,k A A O,k D L J,k B L S,k E E A,k E A A,k B K B,k G R T,k D R J,k D K A,k D O R,k F S K,k F D Q,k B L A,k I A O,k A S M,k B K T,k D R I,k B L J,k B K J,k D D E,k D D G,k D R E,k I S E,k F B T,k A T R,k A L E,k E G M,k E G Q,k F T M,k E G S,k D R Q,k E B Q,k G G L,k E G R,k A D R,k D L T,k G T F,k I I J,k I I K,k B O I,k E S I]),
  ([P E L M,P B E G],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A Q,k I O L,k I O S,k I R O,k A A L,k D R K,k A A O,k A F I,k B L S,k B K B,k A F B,k D R J,k I A O,k A F D,k B L J,k D D G,k F B T,k F M R,k F T M,k E J M,k E A J,k E B Q,k G F Q,k F G B,k E S G,k E O T]), ([N A D L,N E I K,N B E F,P B E G,N B D L,P D F I,N E I J,N F I K,P D L O,N F I J,P E F G],[k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O L,k I R O,k I S A,k I S G,k A A L,k D R K,k A A O,k A F I,k E E A,k B K B,k A F B,k D K A,k D M J,k G S E,k B L A,k I A O,k A F D,k B K T,k B L J,k B K J,k D K G,k D M R,k D R E,k G E O,k B O A,k I B R,k E Q I,k I M J,k D A R,k B F R,k G T E]),
  ([P E F I,P D L M,P D F I,N F G J,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k E I L,k A A L,k D R K,k A A O,k E E A,k E A A,k B G K,k B K B,k D K A,k D M J,k F S K,k B G J,k B L A,k I A O,k A S A,k F D G,k B K T,k B L J,k D A B,k B K J,k D D G,k D K G,k D M R,k D R E,k F B T,k A L E,k E G S,k G G I,k F F A,k I S F,k A S K,k D A L,k G E A,k A S J,k I S G,k G E M,k G E O,k D M I,k B R O,k F I M,k A I L,k A O K,k B T A,k E J M,k I K J,k I S I,k A D R,k E B K,k E B Q,k G A D,k G A E,k D I Q,k G T L]), ([P A D L,P B E F,P D F I,N E F I,P D F L,P D L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k B G I,k D G L,k A A L,k D R K,k A A O,k A D R,k B G G,k D S F,k E E A,k A Q J,k E A A,k E B K,k B K B,k B K D,k E B Q,k B J B,k E B M,k B L A,k D R G,k I A S,k G A B,k G S M,k D R I,k E B O,k D Q F,k D R E,k E B L,k G I Q,k G T J,k B S J,k D G J,k F I R,k F T S,k G A F,k D O Q,k D L T,k E G T,k F D F,k D G A]),
  ([P E G I,P F I M,N A D L,P D F L,P D L M,N F I J,P G J Q],[k A A E,k A A G,k A A I,k A A M,k A A Q,k I O S,k I S A,k A D F,k A A L,k D R K,k A E S,k B Q E,k E E A,k E A A,k E D S,k B Q K,k D O R,k I I L,k A M O,k F D K,k B J G,k E J E,k F M K,k I I D,k E G S]), ([P F G I,P G I Q,P D F L,N E G I,P D F G],[k A A G,k A A M,k I S A,k I K B,k A A L,k G K E,k E E A]),
  ([P F I K,P A E F,P E F L,P I K Q,P D F I],[k A A A,k A A B,k A A G,k A A M,k I O S,k I S A,k E D A,k F T S,k E I L,k A A L,k D A E,k E A J,k E E A,k F G A,k G K I]), ([P D F G,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O L,k I O S,k I R O,k I S A,k I S D,k B G I,k A A L,k D R K,k A A O,k A F I,k B G G,k E E A,k E A A,k B K B,k A F B,k D K A,k D M J,k F S K,k G S E,k B L A,k I A O,k A F D,k B K T,k D R I,k B L J,k B K J,k D D G,k D K G,k D M R,k D Q F,k D R E,k F B T,k F D A,k E I I,k A L E,k A T T,k D L Q,k E G S,k B S M,k I S J,k A J Q,k A R S,k B Q O,k D A E,k G D O,k E G F,k I S K,k E I Q,k I S L,k B J K,k D A L,k D J E,k I S M,k D G A,k I B R,k I K D,k G D S,k E Q F,k B O F,k F D L,k D J T,k I S O,k D G J,k G T E,k G T F,k B F R,k E D B,k I M K]),
  ([N E G I,N B D L,N E I J,N F O Q,N D F G,N A D F,N I K R],[k A A A,k A A B,k A A D,k A A Q,k B Q B,k D I Q,k B G I,k D A L,k A A O,k G K M,k B G G,k E M M,k G S S,k B O F,k B L J,k F D L,k D J T]), ([N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k I S Q,k A A L,k D R K,k A A O,k B S J,k B L S,k E E A,k B K B,k G R T,k D R J,k D O R,k B L A,k I A O,k B K T,k B L J,k B K J,k D D G,k D Q F,k D R E,k F D A,k F E B,k E K E,k G I L,k G I Q,k B R L,k A M L,k B D F,k E B D,k E I R,k F M L,k F M O,k G A B,k E F O,k D T T,k D R Q,k E G S,k E J E,k E B Q,k G D G,k G D I,k E J B,k A D R,k D J M,k G T F,k I S R,k F D K,k I S L,k I I M]),
  ([P D F G,P D L M,P F L M],[k A A E,k A A G,k A A M,k A A Q,k I O S,k I S S,k A A L,k D R K,k D S B,k D S D,k G J R,k G L T,k E D R,k F Q S,k E S R]), ([N F O Q,P F L M,N E G I,P I K Q,P D L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k I S S,k I S T,k D A L,k A A L,k D R K,k A A O,k B K A,k D S J,k D D M,k I S G,k B L S,k E E A,k B D G,k F Q S,k G R T,k G K M,k D K Q,k D E K,k B B S,k D S R,k D S S,k D I Q,k G M O,k G M Q,k B K J,k D R Q,k D R E,k G O I,k G T F]),
  ([N B D L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k I R O,k I S A,k I S S,k B G I,k A A L,k D R K,k A A O,k A G S,k A I A,k B G G,k B L S,k E E A,k B K B,k D R J,k D D A,k D O R,k I A O,k B B D,k B L J,k D D G,k D Q F,k F B T,k F E R,k F F A,k A K D,k I S T,k G D G,k G D I,k F L M,k B R R,k B R T,k E L B,k F I G,k F I J,k F R G,k D J T,k I T A,k E D K,k G M R,k A E J,k E S M,k D S T,k B T A,k I J J,k F I L,k D I Q]), ([P F O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O L,k I O S,k I R O,k I S A,k I S S,k I T B,k B G I,k A A L,k A A O,k A F I,k A E S,k A B G,k A G F,k B G G,k B L S,k E D K,k E E A,k G M L,k G M R,k B K B,k A F B,k A B O,k D R J,k A E I,k A E J,k A E K,k E S O,k D F G,k D O R,k D S O,k D S T,k I A O,k A F D,k E S Q,k A E E,k E R B,k B L J,k E R M,k G E S,k D Q F,k B R T,k G D G,k F I J,k B R R,k D J T,k F I G,k F S J,k I J J,k B T J])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N E G I,P F G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k I S S,k I T B,k I T D,k A Q T,k B G I,k A S K,k D I T,k A A L,k D R K,k A A O,k A E S,k A F T,k D G L,k B G G,k A S J,k G K O,k E E A,k B K B,k E D S,k I J S,k B R T,k B L A,k I A O,k D G O,k D E K,k F I J,k B K T,k B L J,k B K J,k D F M,k D J T,k D K G,k D R E,k F J J,k G K M,k G E A,k D I Q,k G K Q,k G T J,k G T L,k E A F,k E D J,k A M S,k I J J]), ([P E G I],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I O S,k I R O,k I S A,k I S S,k I T B,k A A L,k D R K,k A A O,k A B G,k A G F,k E E A,k E A A,k B K B,k A B R,k D M J,k D O R,k I A O,k E A T,k D S F,k B L J,k F G T,k D F M,k D Q F,k F J E,k G E R,k B R R,k F I G,k F K R,k D S K,k D Q B,k G K J]),
  ([P D F L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k I S S,k I T B,k I T F,k A A L,k D R K,k A A O,k D S K,k D S M,k D S O,k E R E,k A S K,k D I J,k E E A,k E A A,k B K B,k I J T,k D O L,k A E O,k A S J,k B G J,k D M J,k G S E,k I A O,k D S A,k D S B,k I R Q,k E D R,k B R T,k D S F,k G M F,k B L J,k D L T,k G S J,k F L A,k B I T,k E D M,k D R E,k D J T,k D E A,k G J L,k G J M,k D D Q,k G T L]), ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k I D Q,k I O S,k I R O,k I S A,k I S S,k I T D,k I T F,k I T G,k B G I,k A A L,k D R K,k A A O,k A S K,k I T E,k B G G,k B L S,k E E A,k B K B,k G R T,k A S J,k D D M,k D R J,k D E K,k D F G,k G S E,k I A O,k B R T,k D S B,k D S D,k D S E,k I R Q,k B L J,k F I J,k D E J,k G S J,k D J T,k G J R,k G L R,k D R E,k E D R,k D R Q,k A E O,k E S R,k G M T,k E R F,k F Q M,k G T F,k B T J])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have he10 : EvalCl fn [P K O Q] := ⟨P K O Q, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [N M Q R,N J K M] := by by_contra hne; exact p11 ⟨(by cases hv : fn 10 12 13 <;> first | rfl | exact absurd ⟨N M Q R, by simp, hv⟩ hne), (by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [P M Q R] := ⟨P M Q R, List.Mem.head _, p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2.main
