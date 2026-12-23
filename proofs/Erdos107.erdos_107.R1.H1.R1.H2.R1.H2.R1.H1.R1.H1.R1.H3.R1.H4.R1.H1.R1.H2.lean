import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1741 original clauses, 307
learned clauses, 10174 unit-propagation hints, max 93 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [N J K O], [P G I L], [P O R S], [N J L Q]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1F A B D F, .m3F A B D F, .m3F A B E F, .m1F A B E I, .m3F A B E L, .m3F A B E Q,
  .m3F A B F Q, .m1F A B G I, .m1T A D E F, .m2F A D E F, .m3T A D E F, .m3T A D E G, .m1F A D E I, .m3F A D E I,
  .m3T A D E J, .m1T A D F G, .m3F A D F I, .m1F A D G I, .m1T A D I J, .m1T A D J M, .m3F A E F I, .m3F A E F J,
  .m3F A E F L, .m1F A E G I, .m1T A E I J, .m3F A E I Q, .m1T A E J K, .m3F A F I Q, .m3F A I J Q, .m3F A I L Q
]
private def sp1 : List (OrigSpec) := [
  .m1F B D E F, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m2F B D E I, .m3F B D E I,
  .m1F B D E J, .m3F B D E J, .m2F B D E L, .m3F B D E L, .m2F B D E Q, .m3F B D E Q, .m1F B D F G, .m1T B D F G,
  .m3F B D F G, .m3T B D F G, .m2F B D F Q, .m3F B D F Q, .m1F B D G I, .m1F B D G J, .m3T B D G K, .m1T B D I J,
  .m3T B D I J, .m2F B D I Q, .m3F B D I Q, .m1F B D J Q, .m2F B E F I, .m1F B E F J, .m3F B E F J, .m3T B E F J
]
private def sp2 : List (OrigSpec) := [
  .m3F B E F Q, .m1F B E G J, .m1T B E I J, .m2T B E I J, .m3F B E I L, .m2F B E I Q, .m3F B E I Q, .m3F B E I R,
  .m3F B E J Q, .m3F B E L Q, .m2F B F I Q, .m3F B F Q R, .m1F B G I Q, .m3F B G I Q, .m2F B G J Q, .m3F B I J Q,
  .m3F B I L Q, .m3F B I M Q, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I,
  .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2F D E F J, .m2T D E F J, .m3T D E F J
]
private def sp3 : List (OrigSpec) := [
  .m2T D E F K, .m3F D E F L, .m2T D E F O, .m3T D E F O, .m1F D E G I, .m1F D E G J, .m1T D E G J, .m2T D E G J,
  .m3F D E G J, .m3T D E G J, .m2T D E G K, .m3T D E G K, .m1T D E G L, .m3F D E G L, .m2T D E G M, .m3T D E G M,
  .m2T D E G O, .m3T D E G O, .m1T D E I J, .m2T D E I J, .m3F D E I L, .m2T D E I M, .m3T D E I M, .m3F D E I Q,
  .m2T D E J K, .m3T D E J K, .m1T D E J Q, .m2T D E K O, .m3F D E L Q, .m3F D E M Q, .m3F D F G I, .m2F D F G J
]
private def sp4 : List (OrigSpec) := [
  .m3F D F G J, .m2T D F G K, .m3F D F G K, .m3T D F G K, .m2F D F G L, .m3F D F G L, .m2T D F G O, .m3T D F G O,
  .m1F D F I L, .m2F D F I L, .m3F D F I L, .m3T D F I M, .m2T D F J K, .m3T D F J K, .m1T D F J L, .m2F D F J L,
  .m3F D F J L, .m3T D G I J, .m2T D G I L, .m1F D G I Q, .m3F D G I Q, .m2T D G J K, .m3T D G J K, .m2F D G J L,
  .m3F D G J L, .m3T D G J L, .m2F D G J Q, .m3F D G J Q, .m2T D G K M, .m2T D G K O, .m1T D G L O, .m1T D I J L
]
private def sp5 : List (OrigSpec) := [
  .m2F D I J L, .m2T D I L O, .m3T D I L O, .m1F D I L Q, .m3F D I L Q, .m2T D J K M, .m3T D J K M, .m2T D J L M,
  .m2F D J L Q, .m3F D J L Q, .m3T D J M O, .m1F E F G I, .m1F E F G J, .m2F E F G J, .m2F E F G K, .m2F E F I L,
  .m2T E F I L, .m3F E F I L, .m2F E F I Q, .m2F E F I T, .m1F E F J L, .m1T E F J L, .m1F E F J Q, .m1T E F J Q,
  .m2F E F Q R, .m3T E G I J, .m1F E G I K, .m2T E G I L, .m1F E G I M, .m2T E G I M, .m2F E G I Q, .m3F E G I Q
]
private def sp6 : List (OrigSpec) := [
  .m2T E G J K, .m3F E G J K, .m3T E G J K, .m1F E G J L, .m2F E G J L, .m3F E G J L, .m1F E G J M, .m3T E G K M,
  .m1F E G L Q, .m2F E I J K, .m3F E I J K, .m1F E I J L, .m2F E I J L, .m1F E I J M, .m3F E I J M, .m1T E I J Q,
  .m2F E I J Q, .m2T E I J Q, .m1T E I J R, .m2F E I L M, .m3F E I L M, .m3T E I L M, .m2T E I L O, .m3T E I L O,
  .m1F E I L Q, .m2F E I L Q, .m3F E I L Q, .m3F E I M Q, .m3F E I M R, .m3F E I O Q, .m2F E I Q R, .m2T E I Q R
]
private def sp7 : List (OrigSpec) := [
  .m3F E I Q R, .m3F E J K L, .m1F E J K O, .m3T E J L M, .m3T E J L O, .m2F E J L Q, .m3F E J L Q, .m3T E J L R,
  .m2T E J M O, .m2F E J M Q, .m1F E J M R, .m2T E J Q R, .m3T E J Q R, .m3F E L M O, .m2F E Q R S, .m3F E Q R S,
  .m3T F G I J, .m1F F G I K, .m2T F G I L, .m3F F G I Q, .m3F F G I R, .m1F F G J K, .m2T F G J K, .m3T F G J K,
  .m2F F G J L, .m1F F G J Q, .m2F F G L Q, .m1T F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L, .m2T F I L M
]
private def sp8 : List (OrigSpec) := [
  .m3T F I L M, .m1F F I L Q, .m2F F I L Q, .m3F F I L Q, .m3F F I L T, .m2F F I M T, .m2F F I Q T, .m3F F I Q T,
  .m1F F J K O, .m3T F J L M, .m2T F J L O, .m3T F J L O, .m2F F J L Q, .m3F F J L Q, .m2T F J M O, .m3T F K M O,
  .m1T G I J Q, .m1T G I J R, .m2T G I K M, .m2T G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O, .m1T G I L Q,
  .m2T G I M O, .m2T G I Q R, .m3F G J K L, .m2F G J K O, .m1T G J L M, .m2T G J L M, .m3T G J L M, .m3T G J L O
]
private def sp9 : List (OrigSpec) := [
  .m2F G J L Q, .m3F G J L Q, .m3T G J L S, .m2T G J M O, .m3T G J M O, .m2F G J M Q, .m3F G J M Q, .m2F G J O Q,
  .m2T G J O S, .m2T G J Q R, .m2T G J R S, .m3T G J R S, .m1T G K L O, .m2T G K L O, .m3T G K L O, .m1T G K M O,
  .m2F G K M O, .m2T G K M O, .m3T G K M O, .m2T G K O S, .m3T G K O S, .m2T G K R S, .m2T G L M O, .m3F G L M O,
  .m2F G L M Q, .m3T G L Q R, .m3T G O Q R, .m3F I J K L, .m1F I J K M, .m3F I J K M, .m2F I J K O, .m3F I J K O
]
private def sp10 : List (OrigSpec) := [
  .m2F I J L M, .m3F I J L M, .m2F I J L O, .m2F I J L Q, .m3F I J L Q, .m2F I J M O, .m3F I J M Q, .m2F I J M R,
  .m1F I J O R, .m3T I K M O, .m3T I K M R, .m1F I K O R, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m2F I L M Q,
  .m3F I L M Q, .m3T I L Q R, .m2T I L Q T, .m3T I L Q T, .m1F I M O S, .m2F I Q R S, .m3F I Q R S, .m1F J K L M,
  .m1F J K L Q, .m1T J K M O, .m2F J K M O, .m3T J K M O, .m1F J K M R, .m1T J K M R, .m1F J K O R, .m3F J K O R
]
private def sp11 : List (OrigSpec) := [
  .m2F J L M O, .m3F J L M O, .m1T J L M Q, .m2F J L M Q, .m3T J L M Q, .m2F J L M R, .m3F J L M R, .m2F J L O Q,
  .m1F J L Q R, .m3F J L Q R, .m2F J L Q T, .m3F J L Q T, .m2F J L R T, .m1T J M O Q, .m3T J M O Q, .m1F J M O R,
  .m1T J M O R, .m3F J M O R, .m3T J M O R, .m2F J O R T, .m3F J O R T, .m3T K L M Q, .m3T K L M R, .m1T K L Q R,
  .m3T K L Q R, .m2F K M O R, .m2F K M O S, .m2F K M R S, .m2T K M R S, .m3T K O Q R, .m2T K O R S, .m3T K O R T
]
private def sp12 : List (OrigSpec) := [
  .m2T K O S T, .m1F L M O R, .m2F L O S T, .m2F L Q R T, .m3T M O Q R, .m2T M O R S, .m2F M Q R S, .m2F O Q R S,
  .m3F O Q R S, .m1T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M,
  .k5 A B D F O, .k5 A B D G K, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I M, .k5 A B D J K, .k5 A B D J M,
  .k5 A B D K M, .k5 A B D K O, .k5 A B D L M, .k5 A B D L O, .k5 A B E F G, .k5 A B E G K, .k5 A B E G M, .k5 A B E I J
]
private def sp13 : List (OrigSpec) := [
  .k5 A B E I M, .k5 A B E J K, .k5 A B E L M, .k5 A B F G K, .k5 A B F I J, .k5 A B F J K, .k5 A B G J K, .k5 A B G K M,
  .k5 A B I J M, .k5 A B I L O, .k5 A D E F G, .k5 A D E F K, .k5 A D E F M, .k5 A D E F O, .k5 A D E G K, .k5 A D E G M,
  .k5 A D E G O, .k5 A D E I J, .k5 A D E I M, .k5 A D E J K, .k5 A D E K M, .k5 A D E M O, .k5 A D F G K, .k5 A D F G O,
  .k5 A D F G R, .k5 A D F J K, .k5 A D F M O, .k5 A D G J K, .k5 A D G K M, .k5 A D G L M, .k5 A D J K M, .k5 A D J L M
]
private def sp14 : List (OrigSpec) := [
  .k5 A D J M O, .k5 A D M O S, .k5 A E F G K, .k5 A E F G O, .k5 A E F I J, .k5 A E F J K, .k5 A E G J K, .k5 A E G K M,
  .k5 A E I L M, .k5 A E I L O, .k5 A E I M O, .k5 A E J K M, .k5 A E J O S, .k5 A E K M O, .k5 A F G J K, .k5 A F G J O,
  .k5 A F G K M, .k5 A F G K O, .k5 A F G M O, .k5 A G I L O, .k5 A G J K M, .k5 A G J M O, .k5 A G K O S, .k5 A J M R S,
  .k5 A J O R S, .k5 B D F G K, .k5 B D F G O, .k5 B D F I J, .k5 B D F J K, .k5 B D F K M, .k5 B D G J K, .k5 B D G K M
]
private def sp15 : List (OrigSpec) := [
  .k5 B D G K O, .k5 B D G M O, .k5 B D I L M, .k5 B D J K M, .k5 B D J L M, .k5 B D J L O, .k5 B D J M O, .k5 B D K M O,
  .k5 B E F G K, .k5 B E F I J, .k5 B E F J K, .k5 B E F K O, .k5 B E G J K, .k5 B E G M O, .k5 B E I J M, .k5 B E I J O,
  .k5 B E I J Q, .k5 B E I J R, .k5 B E I L M, .k5 B E I L O, .k5 B E I Q R, .k5 B E J K M, .k5 B E J L M, .k5 B E J L O,
  .k5 B E J M O, .k5 B F G J K, .k5 B F G K M, .k5 B F I L O, .k5 B F I Q R, .k5 B F J K M, .k5 B F J L M, .k5 B F J M O
]
private def sp16 : List (OrigSpec) := [
  .k5 B G I L O, .k5 B G J K M, .k5 B G J L M, .k5 B G J L O, .k5 B G K R S, .k5 B I J M O, .k5 B I L M O, .k5 B I L M R,
  .k5 B J K R S, .k5 D E F G J, .k5 D E F G K, .k5 D E F G M, .k5 D E F G O, .k5 D E F I J, .k5 D E F J K, .k5 D E F J Q,
  .k5 D E F K M, .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F M O, .k5 D E F Q R, .k5 D E G J K, .k5 D E G J M,
  .k5 D E G K M, .k5 D E G K O, .k5 D E G K R, .k5 D E G L M, .k5 D E G L O, .k5 D E G M O, .k5 D E G O S, .k5 D E G Q R
]
private def sp17 : List (OrigSpec) := [
  .k5 D E G R S, .k5 D E I J M, .k5 D E I J Q, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I Q R, .k5 D E J K M,
  .k5 D E J K R, .k5 D E J L M, .k5 D E J L O, .k5 D E J L R, .k5 D E J M O, .k5 D E J O S, .k5 D E J Q R, .k5 D E K M O,
  .k5 D E K O S, .k5 D E M O S, .k5 D E M R S, .k5 D F G I J, .k5 D F G J K, .k5 D F G K M, .k5 D F G K O, .k5 D F G L M,
  .k5 D F G L O, .k5 D F G M O, .k5 D F G O S, .k5 D F G Q R, .k5 D F G R S, .k5 D F I J M, .k5 D F I L M, .k5 D F I L O
]
private def sp18 : List (OrigSpec) := [
  .k5 D F I M O, .k5 D F I Q R, .k5 D F J K M, .k5 D F J L M, .k5 D F J L O, .k5 D F J M O, .k5 D F J R S, .k5 D F K L M,
  .k5 D F K M O, .k5 D F K O S, .k5 D F K Q R, .k5 D F K R S, .k5 D F L M O, .k5 D F L Q R, .k5 D F M O S, .k5 D F M R S,
  .k5 D G I L M, .k5 D G I L O, .k5 D G J K M, .k5 D G J K R, .k5 D G J L M, .k5 D G J L O, .k5 D G J L R, .k5 D G J M O,
  .k5 D G J O S, .k5 D G J R S, .k5 D G K L M, .k5 D G K M O, .k5 D G K O S, .k5 D G K Q R, .k5 D G K R S, .k5 D G L M O
]
private def sp19 : List (OrigSpec) := [
  .k5 D G L Q R, .k5 D G M O S, .k5 D G M R S, .k5 D G O R S, .k5 D I J M O, .k5 D I L M O, .k5 D I L M Q, .k5 D I L M R,
  .k5 D I L Q R, .k5 D J L M O, .k5 D J L M R, .k5 D J M R S, .k5 D K M O R, .k5 D K M R S, .k5 D K O R S, .k5 E F G J K,
  .k5 E F G J L, .k5 E F G K M, .k5 E F G K O, .k5 E F G M O, .k5 E F I J O, .k5 E F I L M, .k5 E F I L O, .k5 E F I M O,
  .k5 E F J K M, .k5 E F J L M, .k5 E F J L O, .k5 E F J M O, .k5 E F J Q R, .k5 E G I L M, .k5 E G I L O, .k5 E G J K M
]
private def sp20 : List (OrigSpec) := [
  .k5 E G J L M, .k5 E G J L O, .k5 E G J L R, .k5 E G J M O, .k5 E G J R S, .k5 E G K R S, .k5 E G M O S, .k5 E G M R S,
  .k5 E I L M O, .k5 E I L M R, .k5 E I L O R, .k5 E I L Q R, .k5 E I O R S, .k5 E J K R S, .k5 E J L M O, .k5 E J L M R,
  .k5 E J M R S, .k5 E J O R S, .k5 E K L M O, .k5 E K L Q R, .k5 E K O Q R, .k5 E K O R S, .k5 F G I L M, .k5 F G I L O,
  .k5 F G J K M, .k5 F G J L M, .k5 F G J L O, .k5 F G J L R, .k5 F G J M O, .k5 F G J O R, .k5 F G J O S, .k5 F G J Q R
]
private def sp21 : List (OrigSpec) := [
  .k5 F G J R S, .k5 F G K L M, .k5 F G K M O, .k5 F G K O S, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L Q R,
  .k5 F G M O S, .k5 F G M O T, .k5 F G M R S, .k5 F G O R S, .k5 F I J M O, .k5 F I K M R, .k5 F I L M O, .k5 F I L M R,
  .k5 F I L Q R, .k5 F J K R S, .k5 F J L M O, .k5 F J M O S, .k5 F J M R S, .k5 F J O R S, .k5 F K L M O, .k5 F K L Q R,
  .k5 F K M O S, .k5 F K M O T, .k5 F K M R S, .k5 F K O Q R, .k5 F K O R S, .k5 F M O Q R, .k5 F M O R S, .k5 F O R S T
]
private def sp22 : List (OrigSpec) := [
  .k5 G I J M O, .k5 G I J Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S,
  .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I L R S, .k5 G I M O S, .k5 G I O Q S, .k5 G I O R S,
  .k5 G I O S T, .k5 G J K M R, .k5 G J K M S, .k5 G J K R S, .k5 G J K S T, .k5 G J L M O, .k5 G J L M R, .k5 G J L R S,
  .k5 G J L R T, .k5 G J M O S, .k5 G J M R S, .k5 G J M S T, .k5 G J O R S, .k5 G K L M O, .k5 G K L M R, .k5 G K L Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 G K M O S, .k5 G K M O T, .k5 G K M Q R, .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O R S, .k5 G L R S T,
  .k5 G M O Q S, .k5 G M O R S, .k5 G O R S T, .k5 I L M O S, .k5 I L M R S, .k5 J L M O S, .k5 J L M R S, .k5 J L R S T,
  .k5 J M O Q S, .k5 J M O R S, .k5 J M O S T, .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M R S,
  .k5 K L Q R T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O R S, .k5 K M R S T, .k5 K O R S T, .k5 M O R S T
]
private def sp24 : List (OrigSpec) := [
  .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F L, .k6 A B D E F M, .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E G I,
  .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E I Q, .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E J Q, .k6 A B D E J T,
  .k6 A B D E L Q, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T, .k6 A B D F G I,
  .k6 A B D F I L, .k6 A B D F J L, .k6 A B D F J Q, .k6 A B D F L Q, .k6 A B D G J Q, .k6 A B D G L Q, .k6 A B D I L Q, .k6 A B D J L Q
]
private def sp25 : List (OrigSpec) := [
  .k6 A B D J M Q, .k6 A B E F I Q, .k6 A B E F I S, .k6 A B E F I T, .k6 A B E F L Q, .k6 A B E F Q T, .k6 A B E I L Q, .k6 A B E I S T,
  .k6 A B E J L Q, .k6 A B E L O Q, .k6 A B E Q R S, .k6 A B E R S T, .k6 A B F I L Q, .k6 A B F J L Q, .k6 A B F Q S T, .k6 A B F R S T,
  .k6 A B I J K L, .k6 A B I J K M, .k6 A B I L M Q, .k6 A B I L M R, .k6 A B I L R S, .k6 A B I Q R S, .k6 A B I R S T, .k6 A B L O S T,
  .k6 A B Q R S T, .k6 A D E F G I, .k6 A D E F I M, .k6 A D E F I Q, .k6 A D E F I S, .k6 A D E F I T, .k6 A D E F L Q, .k6 A D E F M Q
]
private def sp26 : List (OrigSpec) := [
  .k6 A D E F Q T, .k6 A D E F S T, .k6 A D E G I S, .k6 A D E G I T, .k6 A D E G L Q, .k6 A D E I M T, .k6 A D E I Q T, .k6 A D E I S T,
  .k6 A D E J L Q, .k6 A D E Q R S, .k6 A D F G L Q, .k6 A D F I L Q, .k6 A D F I Q T, .k6 A D G I S T, .k6 A D G J L Q, .k6 A D I L M Q,
  .k6 A D I Q R S, .k6 A D J L Q T, .k6 A E F I L Q, .k6 A E F I Q T, .k6 A E F J L Q, .k6 A E I J K L, .k6 A E I L M Q, .k6 A E I L Q T,
  .k6 A E I Q R S, .k6 A E J L M Q, .k6 A E L O S T, .k6 A E Q R S T, .k6 A F G I Q R, .k6 A F G J M Q, .k6 A F I J K L, .k6 A F I O R T
]
private def sp27 : List (OrigSpec) := [
  .k6 A F I Q R S, .k6 A F L O S T, .k6 A F Q R S T, .k6 A G I Q R S, .k6 A G Q R S T, .k6 A I J K O Q, .k6 A I J K O R, .k6 A I J L M Q,
  .k6 A I J L Q T, .k6 A I J O R T, .k6 A I J Q S T, .k6 A I J R S T, .k6 A I M Q R S, .k6 A I Q R S T, .k6 A M Q R S T, .k6 B D E F G I,
  .k6 B D E F G J, .k6 B D E F I L, .k6 B D E F I Q, .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J O, .k6 B D E F L Q, .k6 B D E F L R,
  .k6 B D E F M T, .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E G I M, .k6 B D E G I Q, .k6 B D E G I S, .k6 B D E G I T, .k6 B D E G J L
]
private def sp28 : List (OrigSpec) := [
  .k6 B D E G J Q, .k6 B D E G K O, .k6 B D E G L Q, .k6 B D E G M O, .k6 B D E G M Q, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L T,
  .k6 B D E I M Q, .k6 B D E I M R, .k6 B D E I M S, .k6 B D E I M T, .k6 B D E I Q R, .k6 B D E I Q T, .k6 B D E I S T, .k6 B D E J K L,
  .k6 B D E J L M, .k6 B D E J L Q, .k6 B D E J M Q, .k6 B D E J O Q, .k6 B D E J Q T, .k6 B D E J R T, .k6 B D E L M O, .k6 B D E L M Q,
  .k6 B D E L O Q, .k6 B D E Q S T, .k6 B D F G I M, .k6 B D F G I Q, .k6 B D F G I T, .k6 B D F G J O, .k6 B D F G J Q, .k6 B D F G K L
]
private def sp29 : List (OrigSpec) := [
  .k6 B D F G K R, .k6 B D F G L Q, .k6 B D F G O Q, .k6 B D F I L Q, .k6 B D F I M Q, .k6 B D F I M T, .k6 B D F I Q T, .k6 B D F I S T,
  .k6 B D F J L Q, .k6 B D F J M Q, .k6 B D F J Q T, .k6 B D G I M T, .k6 B D G J L Q, .k6 B D G J M Q, .k6 B D I J K L, .k6 B D I L M Q,
  .k6 B D I L Q T, .k6 B D I L R S, .k6 B D I Q R S, .k6 B D J L M Q, .k6 B D J L Q S, .k6 B D J L Q T, .k6 B D J L R S, .k6 B D J Q R S,
  .k6 B D K O S T, .k6 B D L O S T, .k6 B D Q R S T, .k6 B E F I L Q, .k6 B E F J L Q, .k6 B E G J L Q, .k6 B E G J M Q, .k6 B E I J K L
]
private def sp30 : List (OrigSpec) := [
  .k6 B E I L M Q, .k6 B E I L Q T, .k6 B E I L R S, .k6 B E I Q R S, .k6 B E J L R S, .k6 B E J Q R S, .k6 B E L O S T, .k6 B E L Q R S,
  .k6 B E Q R S T, .k6 B F G J L Q, .k6 B F I J K L, .k6 B F I L M Q, .k6 B F I L Q T, .k6 B F I L R S, .k6 B F I Q R S, .k6 B F L M O Q,
  .k6 B F L O S T, .k6 B F Q R S T, .k6 B G J L R S, .k6 B G Q R S T, .k6 B I J K L Q, .k6 B I J K O Q, .k6 B I J K O R, .k6 B I J L M Q,
  .k6 B I J L Q T, .k6 B I J L R S, .k6 B I J O R T, .k6 B I M Q R S, .k6 B I Q R S T, .k6 B J Q R S T, .k6 B L M R S T, .k6 B M Q R S T
]
private def sp31 : List (OrigSpec) := [
  .k6 D E I Q R S, .k6 D E J L M Q, .k6 D E Q R S T, .k6 D F G J L Q, .k6 D G Q R S T, .k6 D I J K O R, .k6 D I J L M Q, .k6 D I J L Q T,
  .k6 D I J L R S, .k6 D I J O R T, .k6 D I Q R S T, .k6 D J K O S T, .k6 D J L Q R S, .k6 D M Q R S T, .k6 E F G J L Q, .k6 E F G J M Q,
  .k6 E F G J Q T, .k6 E F G J R T, .k6 E F I J K L, .k6 E F I J K R, .k6 E F I L M Q, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I O R T,
  .k6 E F I Q R S, .k6 E F J L M Q, .k6 E F J L M R, .k6 E F J L Q T, .k6 E F J L R S, .k6 E F J O R T, .k6 E F L M O Q, .k6 E F L O S T
]
private def sp32 : List (OrigSpec) := [
  .k6 E F Q R S T, .k6 E G J L M Q, .k6 E G J L Q T, .k6 E G J L R S, .k6 E G Q R S T, .k6 E I J K O Q, .k6 E I J K O R, .k6 E I J L M Q,
  .k6 E I J L Q T, .k6 E I J L R S, .k6 E I J O R T, .k6 E I M Q R S, .k6 E I Q R S T, .k6 E J K O S T, .k6 E J L M O T, .k6 E J L Q R S,
  .k6 E J Q R S T, .k6 E L M O S T, .k6 E L Q R S T, .k6 E M Q R S T, .k6 F G J L M Q, .k6 F G Q R S T, .k6 F I J K O R, .k6 F I J L M Q,
  .k6 F I J L Q T, .k6 F I J O R T, .k6 F I M Q R S, .k6 F I M R S T, .k6 F I Q R S T, .k6 F J L Q R S, .k6 F L M R S T, .k6 F L Q R S T
]
private def sp33 : List (OrigSpec) := [
  .k6 F M Q R S T, .k6 G I Q R S T, .k6 G J L Q R S, .k6 G L M R S T, .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K M O Q, .k6 I J K M O R,
  .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L M O Q, .k6 I J L M O R, .k6 I J L M Q T, .k6 I J L M R S,
  .k6 I J L O R T, .k6 I J L O S T, .k6 I J L Q R S, .k6 I J L Q S T, .k6 I J M O S T, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J Q R S T,
  .k6 I M Q R S T, .k6 J L Q R S T, .k6 J M Q R S T, .k6 L M Q R S T, .j35 A F B B D E, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D
]
private def sp34 : List (OrigSpec) := [
  .j44 A I B D F G, .j44 A I D E F G, .j35 A I B D E F, .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E D F G, .j35 A I F B D E,
  .j44 A J B D F G, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I D G, .j44 A J B I F G, .j44 A J D I B F,
  .j44 A J D I B G, .j44 A J D I E F, .j44 A J D I E G, .j44 A J E F B D, .j44 A J E F B G, .j44 A J E I B D, .j44 A J E I D F, .j44 A J F I B D,
  .j44 A J F I D E, .j44 A J F I D G, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E F, .j35 A J I D E F, .j35 A J I D E G
]
private def sp35 : List (OrigSpec) := [
  .j35 A J I E F G, .j44 A K B D F G, .j44 A K D F I J, .j44 A K E J B D, .j44 A K F J D E, .j44 A K G J D E, .j35 A L F I J K, .j35 A L I D F K,
  .j44 A M E F D G, .j44 A M I L D E, .j44 A M I L G K, .j35 A M I B D E, .j35 A M I E J L, .j44 A Q B D J M, .j44 A Q B D J O, .j35 A Q B B I L,
  .j35 A Q B D E F, .j35 A Q B D E I, .j35 A Q B D E L, .j35 A Q B D F I, .j35 A Q B D F L, .j35 A Q B D I L, .j35 A Q B E I L, .j35 A Q B F I L,
  .j35 A Q E B D F, .j35 A Q E B D I, .j35 A Q E B D J, .j35 A Q E B F L, .j35 A Q E B I L, .j35 A Q E D G I, .j35 A Q E D G M, .j35 A Q E D I L
]
private def sp36 : List (OrigSpec) := [
  .j35 A Q E F G L, .j35 A Q E F I L, .j35 A Q E G J L, .j35 A Q F B D E, .j35 A Q F B E L, .j35 A Q F B I L, .j35 A Q F D G I, .j35 A Q F D I L,
  .j35 A Q F E I L, .j35 A Q G I J K, .j35 A Q I B D E, .j35 A Q I B D J, .j35 A Q I B G L, .j35 A Q I D E F, .j35 A Q I D E G, .j35 A Q I D E J,
  .j35 A Q I D J L, .j35 A Q I E J L, .j35 A Q I F J L, .j35 A Q I G J L, .j35 A Q I I J K, .j35 A Q I I J L, .j35 A Q I J K O, .j35 A Q I J M O,
  .j35 A Q M B D E, .j35 A Q M B I L, .j35 A Q M E I L, .j35 A Q M I J K, .j35 B I E D F G, .j35 B I F D E G, .j35 B I F D F G, .j44 B J D I F G
]
private def sp37 : List (OrigSpec) := [
  .j44 B J E I D F, .j44 B J E I D G, .j44 B J F I D E, .j44 B J F I D G, .j35 B J E D F G, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G,
  .j44 B K E F D E, .j44 B K E F D G, .j44 B K E G D E, .j44 B K E J D F, .j44 B K E J D G, .j44 B K F J D G, .j44 B K G J D E, .j44 B K G J D F,
  .j35 B L E D E K, .j35 B L E D F I, .j35 B L E D J K, .j35 B L E I J K, .j35 B L F D J K, .j35 B L F E G K, .j35 B L F I J K, .j35 B L I D E K,
  .j35 B L I D F K, .j35 B L I D G K, .j35 B L J D F K, .j44 B M E I D E, .j44 B M E I D J, .j44 B M E L D J, .j44 B M G L D K, .j44 B M I L D E
]
private def sp38 : List (OrigSpec) := [
  .j44 B M I L D F, .j44 B M I L D G, .j44 B M I L D K, .j35 B M I D E F, .j35 B M I D E G, .j35 B M I D E J, .j35 B M I D J L, .j35 B M I G J L,
  .j35 B M L I J K, .j44 B O E L D K, .j44 B O F L D K, .j44 B O I L D E, .j44 B O I L D G, .j44 B O I L D K, .j44 B O I L G K, .j44 B O I L J K,
  .j35 B O L I J K, .j35 B Q E D E L, .j35 B Q E D F I, .j35 B Q E D G I, .j35 B Q E D I L, .j35 B Q E D J L, .j35 B Q E D J M, .j35 B Q E F I L,
  .j35 B Q E F J L, .j35 B Q E G J M, .j35 B Q E I J K, .j35 B Q F D E I, .j35 B Q F D I L, .j35 B Q F D J L, .j35 B Q F E I L, .j35 B Q I D E F
]
private def sp39 : List (OrigSpec) := [
  .j35 B Q I D E G, .j35 B Q I D E J, .j35 B Q I D F G, .j35 B Q I D F I, .j35 B Q I D F J, .j35 B Q I D F K, .j35 B Q I D F L, .j35 B Q I D G J,
  .j35 B Q I D G L, .j35 B Q I D I L, .j35 B Q I D J L, .j35 B Q I D K L, .j35 B Q I D L M, .j35 B Q I E F L, .j35 B Q I E G L, .j35 B Q I E I L,
  .j35 B Q I E J L, .j35 B Q I F I L, .j35 B Q I F J L, .j35 B Q I G J L, .j35 B Q I G J O, .j35 B Q I I J L, .j35 B Q I J L M, .j35 B Q J D E I,
  .j35 B Q M D E I, .j35 B Q M D E J, .j35 B Q M D G J, .j35 B Q M D I L, .j35 B Q M E I L, .j35 B Q M F I L, .j35 B Q M I J K, .j35 B Q M I J L
]
private def sp40 : List (OrigSpec) := [
  .j44 B R I Q E G, .j35 B R I D E J, .j35 B R Q D E F, .j35 B R Q D E L, .j35 B R Q D I L, .j35 B R Q D I M, .j35 B R Q D I O, .j35 B R Q D J M,
  .j35 B R Q E I L, .j35 B R Q E I M, .j35 B R Q E I O, .j35 B R Q E J M, .j35 B R Q F I L, .j35 B R Q F J M, .j35 B R Q I J K, .j35 B R Q I J O,
  .j44 D J E I F G, .j44 D J F I E G, .j44 D K E J F G, .j44 D K G J F G, .j44 D L E F G K, .j44 D L E F J K, .j35 D L E F G K, .j35 D L E I J K,
  .j35 D L I F G K, .j35 D L I I J K, .j44 D M E I F G, .j44 D M E I F J, .j44 D M E I F K, .j44 D M E I G I, .j44 D M E I G J, .j44 D M E I G K
]
private def sp41 : List (OrigSpec) := [
  .j44 D M E I J K, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M F I G J, .j44 D M F L G J, .j44 D M G L F K,
  .j44 D M I L E G, .j44 D M I L F G, .j44 D M I L F K, .j44 D M I L G J, .j44 D M I L G K, .j44 D M I L J K, .j44 D O E I G J, .j44 D O E I G M,
  .j44 D O E I J K, .j44 D O E L G J, .j44 D O E L G K, .j44 D O E L J K, .j44 D O F I G J, .j44 D O F I G K, .j44 D O F I G M, .j44 D O F I J M,
  .j44 D O I L E K, .j44 D O I L F J, .j44 D O I L F K, .j44 D O I L F M, .j44 D O I L G K, .j44 D O I L G M, .j44 D O I L J K, .j44 D O I M F K
]
private def sp42 : List (OrigSpec) := [
  .j44 D O I M G K, .j44 D O J L G K, .j44 D O J M G K, .j35 D O E I J K, .j35 D O J I J K, .j35 D O L F G K, .j44 D Q E F J L, .j44 D Q E F J M,
  .j44 D Q E I J L, .j44 D Q E J J L, .j44 D Q E M G K, .j44 D Q F I G O, .j44 D Q F I J L, .j35 D Q E F G I, .j35 D Q E F G L, .j35 D Q E F G M,
  .j35 D Q E F I L, .j35 D Q E F J L, .j35 D Q E G J L, .j35 D Q E I J L, .j35 D Q E I L M, .j35 D Q E J K O, .j35 D Q E J L M, .j35 D Q I F G J,
  .j35 D Q I F G K, .j35 D Q I F G L, .j35 D Q I F K L, .j35 D Q I G J L, .j35 D Q I G K L, .j35 D Q I G K O, .j35 D Q I G M O, .j35 D Q I J K O
]
private def sp43 : List (OrigSpec) := [
  .j35 D Q I J L M, .j35 D Q I J M O, .j35 D Q I K M O, .j35 D Q M I J K, .j35 D Q M I J L, .j44 D R E F J M, .j44 D R E L J K, .j44 D R E L J M,
  .j44 D R E M G J, .j44 D R E Q G K, .j44 D R E Q G M, .j44 D R E Q J K, .j44 D R E Q J M, .j44 D R E Q K M, .j44 D R E Q M O, .j44 D R F L G O,
  .j44 D R F Q G K, .j44 D R F Q J K, .j44 D R F Q J M, .j44 D R G L F O, .j44 D R I Q G M, .j44 D R J L F O, .j44 D R J L G O, .j44 D R K L F O,
  .j44 D R L M F O, .j35 D R Q F G K, .j35 D R Q I J K, .j44 D S I O J M, .j35 D S E J L R, .j44 D T E F F I, .j44 E L G J J K, .j35 E L F I J K
]
private def sp44 : List (OrigSpec) := [
  .j35 E L I F G K, .j35 E L J F G K, .j35 E L J I J K, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F L G J, .j44 E M F L G K, .j44 E M G L F J,
  .j44 E M G L F K, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K, .j44 E M I L J L,
  .j44 E M J L F G, .j44 E M J L G K, .j35 E M I F G J, .j35 E M I F J K, .j35 E M I F J L, .j35 E M I G J L, .j44 E O F I G J, .j44 E O F I G K,
  .j44 E O F L G J, .j44 E O F L G K, .j44 E O F L J K, .j44 E O G L F J, .j44 E O I J G M, .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L F K
]
private def sp45 : List (OrigSpec) := [
  .j44 E O I L F M, .j44 E O I L G J, .j44 E O I L G K, .j44 E O I L G M, .j44 E O I L J K, .j44 E O I L K M, .j44 E O I L L M, .j44 E O I M G K,
  .j44 E O J L G K, .j44 E O J L G M, .j44 E O J L L M, .j44 E O J M G K, .j44 E O K L G M, .j35 E O L F G K, .j35 E O L I J K, .j44 E Q F I G J,
  .j44 E Q F I G L, .j44 E Q F I J L, .j44 E Q F J G L, .j44 E Q F M G K, .j44 E Q F M I L, .j44 E Q F M J L, .j44 E Q G M F K, .j44 E Q I J J L,
  .j44 E Q I M F G, .j44 E Q I M G L, .j44 E Q I M J L, .j44 E Q J M F L, .j44 E Q J M G K, .j35 E Q F G J L, .j35 E Q F G J M, .j35 E Q F I J L
]
private def sp46 : List (OrigSpec) := [
  .j35 E Q F I L M, .j35 E Q F J K L, .j35 E Q F J L M, .j35 E Q I F G I, .j35 E Q I F G J, .j35 E Q I F G L, .j35 E Q I F G M, .j35 E Q I F I L,
  .j35 E Q I F J L, .j35 E Q I F K L, .j35 E Q I F L M, .j35 E Q I G J L, .j35 E Q I G J M, .j35 E Q I G J O, .j35 E Q I G K L, .j35 E Q I G L M,
  .j35 E Q I I J L, .j35 E Q I I L M, .j35 E Q I J K M, .j35 E Q I J K O, .j35 E Q I J L M, .j35 E Q J F J L, .j35 E Q L G J L, .j35 E Q M F I L,
  .j35 E Q M F J L, .j35 E Q M G J L, .j35 E Q M I J L, .j44 E R F L I M, .j44 E R F L I O, .j44 E R F L J K, .j44 E R F M G J, .j44 E R F Q G M
]
private def sp47 : List (OrigSpec) := [
  .j44 E R F Q I M, .j44 E R F Q I O, .j44 E R F Q J K, .j44 E R F Q J M, .j44 E R F Q K M, .j44 E R G Q F M, .j44 E R G Q K M, .j44 E R G Q M O,
  .j44 E R I L J M, .j44 E R I M F G, .j44 E R I M F J, .j44 E R I M G J, .j44 E R I M G O, .j44 E R I M J O, .j44 E R I Q F G, .j44 E R I Q G I,
  .j44 E R I Q G J, .j44 E R I Q G K, .j44 E R I Q G M, .j44 E R I Q G O, .j44 E R I Q J M, .j44 E R I Q J O, .j44 E R J L F O, .j44 E R J L G O,
  .j44 E R J Q F G, .j44 E R J Q F K, .j44 E R J Q F M, .j44 E R J Q G J, .j44 E R J Q G K, .j44 E R J Q G M, .j44 E R J Q G O, .j44 E R J Q K O
]
private def sp48 : List (OrigSpec) := [
  .j44 E R J Q M O, .j35 E R F I M O, .j35 E R L F I O, .j35 E R L F J M, .j35 E R Q F I L, .j35 E R Q F I M, .j35 E R Q F I O, .j35 E R Q F J K,
  .j35 E R Q F J M, .j35 E R Q F L O, .j35 E R Q F M O, .j35 E R Q G J M, .j35 E R Q G M O, .j35 E R Q I J K, .j35 E R Q I L M, .j35 E R Q I M O,
  .j35 E R Q J K O, .j35 E R Q L M O, .j44 E S F R I M, .j44 E S J Q G J, .j44 E S L Q Q R, .j35 E S F I Q R, .j35 E S F J L R, .j35 E S I F G K,
  .j35 E S I F L R, .j35 E S I G L R, .j35 E S I J L R, .j35 E S I J Q R, .j35 E S I M Q R, .j35 E S Q I M O, .j35 E S Q I Q R, .j35 E T F J L Q
]
private def sp49 : List (OrigSpec) := [
  .j35 E T F J O R, .j35 E T F L O S, .j35 E T F Q R S, .j35 E T I J L Q, .j35 E T I Q R S, .j35 E T J Q R S, .j35 E T L Q R S, .j35 E T Q F I L,
  .j35 E T Q F I Q, .j35 E T Q I L M, .j35 E T Q I L Q, .j35 E T Q I O R, .j35 E T Q L O S, .j35 E T Q L R S, .j35 E T Q M R S, .j35 E T S I Q R,
  .j35 F L I I J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M I G J L, .j35 F M L I J K, .j44 F O I L G J, .j44 F O I L G K,
  .j44 F O I L G M, .j44 F O I L J K, .j44 F O I L K M, .j44 F O J L G K, .j44 F O J M G K, .j35 F O I G K M, .j35 F O L G K M, .j35 F O L I J K
]
private def sp50 : List (OrigSpec) := [
  .j44 F Q I M G L, .j44 F Q I M J L, .j35 F Q I G J L, .j35 F Q I G K L, .j35 F Q I G K O, .j35 F Q I J K L, .j35 F Q I J K M, .j35 F Q I J K O,
  .j35 F Q I J L M, .j35 F Q I K M O, .j35 F Q I L M O, .j35 F Q L G J M, .j35 F Q M G J L, .j35 F Q M I J K, .j35 F Q M I J L, .j44 F R G Q M O,
  .j44 F R I L J M, .j44 F R I M G J, .j44 F R I Q G M, .j44 F R I Q J M, .j44 F R J L G O, .j44 F R J L K O, .j44 F R J Q G O, .j44 F R J Q K O,
  .j44 F R J Q M O, .j44 F R K L G O, .j44 F R K Q G L, .j44 F R L Q G O, .j35 F R Q G J M, .j35 F R Q G J O, .j35 F R Q G M O, .j35 F R Q G M Q
]
private def sp51 : List (OrigSpec) := [
  .j35 F R Q I J K, .j35 F R Q I J O, .j35 F R Q I L M, .j35 F R Q I M O, .j35 F R Q L M O, .j44 F S J Q G J, .j35 F S I J L R, .j35 F S I J Q R,
  .j35 F S I M Q R, .j35 F S Q I L R, .j35 F S Q I Q R, .j35 F T I J L Q, .j35 F T I Q R S, .j35 F T Q I L M, .j35 F T Q I O R, .j35 F T Q I O S,
  .j35 F T Q L O S, .j35 F T Q L R S, .j35 F T Q M R S, .j35 F T S I Q R, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M,
  .j44 G Q I L J L, .j44 G Q I L J M, .j44 G Q I M J L, .j44 G Q J M K O, .j35 G Q I J L M, .j44 G R I Q J M, .j44 G R I Q J O, .j44 G R I Q K O
]
private def sp52 : List (OrigSpec) := [
  .j44 G R I Q L M, .j44 G R I Q M O, .j44 G R J L K O, .j44 G R J M K O, .j44 G R J Q K M, .j44 G R J Q K O, .j44 G R J Q M O, .j44 G R K L M O,
  .j44 G R K Q M O, .j44 G R L Q K M, .j44 G R L Q K O, .j35 G S I J L R, .j35 G S I J Q R, .j35 G S I M Q R, .j44 G T I Q L M, .j44 G T I Q O R,
  .j44 G T I Q O S, .j44 G T L Q O R, .j44 G T L Q O S, .j44 G T L Q R S, .j44 G T M Q O S, .j44 G T M Q R S, .j35 G T I J L Q, .j35 G T I Q R S,
  .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j35 I Q M J K O, .j44 I R L O J K, .j44 I R M Q J K, .j35 I R L J K O
]
private def sp53 : List (OrigSpec) := [
  .j35 I R M J K O, .j35 I R Q J K M, .j35 I R Q J K O, .j35 I R Q J L M, .j35 I R Q J L O, .j35 I R Q J M O, .j44 I S L O Q R, .j44 I S M R J K,
  .j35 I S M J L R, .j35 I T L J L Q, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L Q R S, .j35 I T M J L Q, .j35 I T M J O R, .j35 I T M J O S,
  .j35 I T M Q R S, .j35 I T Q J L Q, .j35 I T Q J L S, .j35 I T Q J O R, .j35 I T Q J O S, .j35 I T Q J R S, .j35 I T Q M R S, .j35 I T S J Q R,
  .j35 I T S M Q R, .j35 I T S Q R S, .j44 J S K M M R, .j44 J S M R K M, .j44 J S M R L Q, .j44 J T L M O R, .j44 J T L M O S, .j44 J T L M R S
]
private def sp54 : List (OrigSpec) := [
  .j44 K R L Q M O, .j44 K S O R M O, .j44 K T O R M S, .j44 K T O R R S, .j44 L T Q R M O, .j44 L T Q S M O, .j44 L T R S M O, .j35 L T Q M O R,
  .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T R M O S, .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))))) (.node (.node (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15))) (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19)))) (.node (.node (.leaf sp20) (.node (.leaf sp21) (.leaf sp22))) (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26)))))) (.node (.node (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))))) (.node (.node (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47)))) (.node (.node (.leaf sp48) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N D E F,N E F G,P L Q T,P G K O,N F I J],[k A A A,k A A B,k A A I,k A A Q,k D B J,k D B M,k B F K,k I F F,k B G B,k F A D,k B G A]), ([P G J L,P L Q T],[k A A I,k A A K,k A A L,k A A M,k A A Q,k D K O,k I K B,k F A T,k I M E,k D D E,k E K O]),
  ([P L Q T,N E F G,N D I J,P D G J,N F I J,N B I J,P G K O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k I R M,k B F K,k B F Q,k F O D,k B G B,k B F T,k B G A,k D K J,k I J K,k E K B,k D K E,k E R L,k F M T,k F O A,k D E J,k I D Q,k E B E,k B L S,k B M B,k G F L,k E O R]), ([N D E I,P B D I,P D G J,N F I J,P R S T,P O R T,N E F Q,P J K R,N E F I,N L Q T,N E F M,N D I J],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A J T,k D E B,k F E G,k B D E,k D R K,k A J D,k D T E,k D R Q,k G Q B,k F D R,k E A D,k G Q R,k D Q T,k I R F,k E A L,k I K E,k I M J,k D D G,k D E F,k G M F,k G S T,k E I Q,k E R S,k F I I,k F S L,k B Q L,k G F L]),
  ([N A B D,P F I L,P R S T,P D G J,N F I J,N L Q T,P O R T,N D E G,N E F Q,P J K R,N E F I,N E F M,N D I J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B M B,k F E G,k D R K,k I R R,k D T E,k E L E,k G M T,k A J K,k D D G,k A J J,k I K E,k B L S,k E A L,k F O A,k I R F,k G A M,k D L G,k E S Q,k E R K,k E A D]), ([P F I L,P D E F,N L Q T,P O R T,P R S T,N G J L,P J K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k B F K,k I M M,k E J S,k B F Q,k F E G,k F E R,k D M D,k B D Q,k D I D,k D K S,k D S L,k E J I,k E S J,k E T I,k F D I,k I O J,k I O O,k I Q A,k F O E,k B B B,k B B D,k B B E,k E K G,k E K J,k I R S,k E B E,k F I J,k I D R,k D E J,k A S T,k G Q D,k D E F,k F D R,k I M J,k E A D,k E A L,k G Q T,k I R F,k D S D]),
  ([P D E F,N E F G,P O R T,P R S T,N G J L,P J K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D J R,k B F K,k I M M,k A D T,k B F Q,k F E G,k F E R,k D T E,k B D Q,k D I D,k D S L,k E S J,k E T I,k F D I,k I O O,k I Q A,k F O D,k F O F,k I R Q,k D K J,k I R T,k D F Q,k I F F,k E O D,k E O E,k D F D,k I F S,k I K E,k F F G,k E A L,k E A D,k I R F,k I G G,k D S D]), ([N E F G,N G J L,P R S T,P O R T,P J K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I S A,k B F K,k I M M,k B F Q,k F E G,k B D E,k F F I,k A I B,k D B J,k F E R,k D T E,k D R Q,k D R I,k A I A,k B D Q,k D I D,k I F F,k D S L,k F B J,k F D I,k I O J,k D B M,k I R M,k A O S,k E Q K,k F A F,k G S F,k I E F,k A O Q,k B M L,k F D A,k E E E,k E A D,k F M S,k F A B,k D Q T,k I R F,k E A L,k I F M,k B S Q,k G F D,k E O A,k G G R,k B L L,k E D D]),
  ([P F I L,N L Q T,N F J K,P O R T,P E F I,N E I J,P F G J,P R S T,P I Q T,P I L T,N F I J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A O S,k B I A,k I E F,k B A M,k A O Q,k G S F,k E L E,k F D A,k G B R,k E A D,k F A B,k D Q T,k I R F,k E A L,k I M J,k D F T,k E O G,k G G S,k B L L,k E D D]), ([N G K M,N F G K,P F G J,P G K O,N E I J,N D E G],[k A A A,k A A B,k A A I,k A A K,k A A Q,k D F D,k D D G,k B F K,k G B R,k G M T,k B G B,k E L E,k B G A]),
  ([P D E I,P L M Q,N L Q T,P O R T,N L M O,P E G L,P E F G,P I Q T],[k A A I,k A A K,k A A O,k B G T,k E L M,k E L F,k G R Q,k G M M,k D O E,k D O K,k G R D,k I L S]), ([P L M Q,N F G K,N E I J,P F G J,N L Q T,P O R T,N L M O,P E G L,P E F G,P I Q T,P E F J,P J L M],[k A A A,k A A I,k A A L,k I S F,k F A I,k B F Q,k I M G,k D E B,k G B R,k B F T,k E I E,k B Q E,k D G B,k F I E]),
  ([N D E I,P D F J,N E I J,N F G K,N A M Q,P F G J],[k A A I,k A A Q,k D D T,k G B R,k D E B,k B G A,k B Q E,k F M J,k F I E]), ([N L Q T,P E F G,P O R T,P R S T,N G J L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B F Q,k F E G,k B D E,k D K O,k B F T,k D Q L,k D T E,k B D D,k A O K,k B D Q,k D K S,k D M J,k E T T,k D S L,k A O L,k E S J,k F B J,k I O J,k I O O,k I Q A,k F A M,k F O E,k B B G,k D D L,k I S D,k I F F,k I S E,k I K E,k E A L,k I R F,k D O O,k D S D,k I S G,k E A D,k E J O,k F D A,k F F G,k G S G,k D G B,k I S I,k E L D,k E L K,k G M M,k G Q I,k D O K,k I L S]),
  ([N I M Q,N D F K,N B I J,P F G J,N A I J,N G Q R,P E F G,N E I M],[k A A A,k A A I,k A A K,k A A L,k A A Q,k G Q G,k B F Q,k G Q J,k D F K,k B F T,k F O F,k D E J,k B L O,k F I J]), ([P A B D,P D E I,P L Q T,N A I J],[k A A A,k A A I,k A A K,k A A L,k A A Q,k E B L,k F I J,k B F Q,k I E A,k B F T,k D E J])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P D E I,N G J L,P O S T,P E F G,N G M O,N B I J,P L Q T,N A I J,P R S T,N G Q R,P F K O,P I Q T,P I M T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k I S L,k B F K,k A E F,k E L K,k E L M,k B F Q,k F F I,k I O I,k B F T,k D R I,k E L F,k D M J,k E O R,k G M M,k G F J,k G F O,k B L O,k I S K,k B M E,k F O F,k F F G,k E Q D,k D F I,k D F J,k E A D,k G L I,k G R E,k B G O,k I M B,k D J I,k F E O]), ([N G J L,P O R T,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B D J,k B F K,k B F Q,k F E G,k F E I,k D K O,k F F I,k B G B,k B F T,k D Q L,k D T E,k B K O,k D R I,k F F F,k B D Q,k D K S,k D M J,k D S A,k D S L,k I S B,k B K B,k E J I,k E S J,k F B J,k I O O,k I Q A,k A O K,k A O L,k I S J,k B K A,k F O E,k B J K,k F A D,k F A K,k E T S,k B J J,k I F F,k D G B,k B E I,k E T R,k I S E,k I K E,k E A L,k I L E,k I S M,k D E B,k G B R,k E I F,k B Q E,k F I E]),
  ([P I Q T,N A B D,P O R T,P G J L,P L M Q,N F I J,P E F Q,P F I Q,P B D F],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I R O,k B B F,k E O E,k F E G,k B D E,k I K B,k B B E,k D F Q,k D T E,k D R Q,k E K J,k D B M,k F A B,k F A F,k D Q T,k G F D,k I R F,k B L S,k E A L,k E O L,k I M J,k D G T]), ([P F I O,P E F Q,N F I J,P O R T],[k A A I,k A A K,k A A M,k A A O,k B D E,k D R Q,k F A F,k I J O,k D B M,k E K J]),
  ([N E F I,P L M Q,P G J L,P O R T,N F I J,P E G J],[k A A K,k A A O,k A A Q,k B T I,k D B M,k D K B,k B D S,k G Q M,k A D R,k G O Q,k E B B,k I S R,k I S Q,k G M E,k I Q A,k D S L]), ([P F I L,P B D F,P O R T,N F I O,P G J O,P L M Q,P E F I,N L Q T],[k A A A,k A A I,k A A L,k A A M,k A A O,k F A B,k D R K,k I K B,k D Q T,k E O A,k I R F,k G F B,k E A L,k D G T,k I M J]),
  ([P B D F,N I Q T,P O R T,P G O Q,N F I O,P L M Q,P E F I,N L Q T],[k A A A,k A A I,k A A L,k A A M,k A A O,k B F Q,k D M F,k I K B,k I Q A,k D S L,k I S T,k I F E,k D F B,k E M K,k E M T,k I L Q,k D O K]), ([N I Q T,N A B D,P L M Q,P G J L,P O R T,N F I O,P E F I,P J K R,P R S T],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k I R O,k B F Q,k D R D,k I K B,k B D S,k I Q A,k B J F,k B S G,k D Q D,k B E F,k F J O,k I T A,k E Q J,k B L L,k B L M,k G K J,k E T A,k G F I,k B M B,k D M G,k E O Q,k I M J,k D Q T,k E A L,k I R F]),
  ([N B D F,N A B D,P L M Q,P O R T,P G J L],[k A A A,k A A I,k A A L,k A A M,k A A O,k A A Q,k B L L,k B L O,k I R O,k F E G,k D M F,k I K B,k E T A,k D Q L,k B R O,k D M G,k G F J,k F F R,k I M J,k E O Q,k E A L,k D Q T,k I R F]), ([N A B D,P E I L,P O R T,P L M Q,P G J L,P E F Q,P E F I,P J K R,P R S T],[k A A A,k A A I,k A A L,k A A M,k A A O,k A A Q,k I R O,k I T D,k F A A,k D M F,k I K B,k I K G,k I S R,k I T B,k I S Q,k B B A,k I F T,k D F B,k D M G,k F M L,k I M J,k E Q R,k E A L,k D O O,k I R F]),
  ([P B D F,P A B D,P G J L,P E F I,P E I Q,P O R T,N F I O,P L M Q],[k A A I,k A A K,k A A L,k A A M,k A A Q,k I R O,k D M F,k D R D,k I K B,k B D S,k E D F,k B J F,k D F B,k B E F,k E T O,k I F T,k I T A,k E I A,k I E G,k F F Q,k E D D,k B S O,k G G T]), ([P F G J,N D E I,P O R T,P E F I,P A B D,P D F I,N B D F,P G J L],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B F Q,k F E G,k B D E,k I K B,k E R I,k E T A,k D T E,k D R Q,k A E Q,k B S I,k B S O,k I F F,k G G T,k E D D,k I E F,k I E K,k I O J,k G E O,k D S L]),
  ([N D E I,P O R T,P G J L,P J K R,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I R O,k D E B,k B D E,k D G S,k I K B,k I K G,k D R Q,k A J B,k A S J,k D D E,k G Q M,k G S I,k F A R,k F D A,k I I R,k E A D,k I S R,k F A S,k I S S,k I T E,k I T F,k B S K,k I T G,k B A F,k D M G,k B A E,k I M J,k B S L,k E A L,k I R F,k D O T,k D Q T,k G G S,k E I E,k E D D,k F G D,k I E I,k I E K,k B S O,k I Q M,k G E O,k D M M]), ([P A B D,P G J L,P D E I],[k A A I,k A A K,k A A L,k A A M,k A A Q,k E B J,k D K O,k I K B,k G R K,k E B F,k D D E]),
  ([N B D F,N E F K,N A B D],[k A A K,k B L O,k A D R,k A I R,k F O G]), ([N F G J,N F J K,P D E I,P O R T,P R S T,P G J L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I R O,k I T J,k F E G,k D M F,k I K B,k I K G,k D Q L,k D F B,k D J Q,k D M G,k E L E,k E J Q,k I M J,k G M M,k G M Q,k D B O,k E A L,k D O K,k B O K,k I T K,k I R F,k E M J,k E M K,k I K J,k I L Q,k F F G,k E G E,k E A D,k G R G,k I K L,k D O T])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P E F I,P G J L,P D E I,P O R T,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A I F,k I T J,k F E G,k I K G,k D Q L,k D T E,k E L E,k G M Q,k I T K,k E O A,k I F F,k I F I,k I T L,k E T O,k I F T,k D B J,k E J T]), ([P E G J,P O R T,P G J L,N E F I,P L M Q,N E I L],[k A A A,k A A I,k A A L,k A A O,k I S S,k G M S,k B F Q,k D S L,k F D I]),
  ([P O R T,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I S O,k F E I,k D K O,k I K B,k I K G,k I R O,k B K O,k D S A,k I T I,k E L E,k I T M,k A O K,k D K E,k D J Q,k I G L,k F D R,k E A D,k I T O,k D D E,k D K Q,k F M M,k I M J,k E R K,k E A L,k D L G,k I R F]), ([N E G J,N I Q R,P O S T,N L Q T,P F I L,P L M Q,P G M Q],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A O,k D G S,k D K O,k D R K,k I K B,k D D E,k D K Q,k A J B,k E K L,k E L B,k F M M,k I M J,k E L E,k E R K,k E A L,k D L G,k I K S,k I R G,k D L E]),
  ([N E F I,P G J L,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I R O,k D K E,k B F Q,k F E I,k D K O,k D R F,k I K B,k B D S,k I K G,k B K O,k A O K,k B D R,k B B A,k D S A,k D J Q,k B A T,k F D L,k I G L,k I M T,k F D R,k D T E,k E A D,k B F G,k I T R,k E K Q,k G Q M,k F A R,k I I R,k D B M,k E B B,k E K E,k E K J,k I J R,k G M G,k G M I,k A J K,k A J J,k B L S,k E O L,k D I G,k I O K,k I Q B,k B B B,k B B E]), ([N D F I,P M O R,P R S T,P D G M,P G M Q,N A E F,N M O S,N F I M,P G J M],[k A A G,k A A I,k A A L,k A A M,k A L K,k G E D,k I K B,k D G O,k B Q K,k F J G,k F K O,k I B J,k E I K]),
  ([P M O R,N B F G,P I M O,P F I L,P R S T,P G M Q,N M O S,N I Q R,N M R S,P F G M,N F Q R,P E F I],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k I I O,k I I Q,k I J A,k A O S,k E J S,k I M T,k I K B,k F F I,k D I S,k E A D,k A O Q,k B K I,k D A I,k D R I,k B J A,k D R S,k E G T,k E L E,k B F M,k I O D,k D S I,k E I M,k E T Q,k I T T,k B O J,k E G K,k G G R,k A B S,k E G I,k B Q K,k I B Q,k G D O]), ([P F G J,P F I L,P E L Q,P O S T,P R S T,P G J L,P I M O,P G M Q,N M O S,N I Q R,N M R S,N F Q R],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I T S,k I M T,k B D E,k D R F,k I K B,k E R I,k E T A,k E T O,k I K G,k A O S,k E J S,k D T E,k D R Q,k F A Q,k D B J,k D B K,k J A A,k E A L,k I F O,k I M J,k B S B,k D G T,k F K T,k E G O,k G G T,k E I K,k B Q L,k I B E,k G F D,k E O A,k B L L,k E B R,k E D D,k G E T,k I E L]),
  ([P F I L,P E L Q,P R S T,P O S T,P G J L,N I Q R,N F Q R,P L M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I R O,k I T S,k A T T,k I K B,k B D S,k B J A,k I K G,k A O S,k F A B,k B D R,k B E D,k A O Q,k B D B,k D Q T,k D R B,k E L E,k I R G,k I R I,k D R M,k J A B,k B A F,k B R O,k D F B,k D M G,k B A E,k F K R,k E G J,k B F M,k I M J,k E I K,k B Q I,k E A L,k I B Q,k I O D,k G D K,k D Q A]), ([N E Q R,N D E I,P D F G,N M O S,P M O R,P E G M],[k A A E,k A A I,k A A M,k I B L,k E A A,k D O G,k B G O,k G D J,k B D B,k I B Q,k D R M]),
  ([N M O S,P M O R,N I Q R,P G M Q,P R S T,P E G M,N F I L,P E G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k I E R,k E A A,k I F I,k I M T,k D M F,k I K B,k F F I,k B G O,k B A K,k B K I,k D O R,k D O M,k B F L,k I O D,k D S I,k G L L,k I E S,k E L E,k B R O,k D F B,k F F S,k J A E,k E G I,k G G M,k G G Q,k I K S,k D O G]), ([P E Q R,P I L M,P L M Q,P G J L,P D J L,P E I Q,P R S T],[k A A G,k A A I,k A A L,k A A M,k A A Q,k E I K,k E R G,k E S T,k D G S,k I K B,k A D K,k F S D,k G G T,k G I B,k B S O,k G F O,k F G D,k B M E]),
  ([N D G J,N B D F,P F K O,P I L M,P L M Q,N A E I],[k A A I,k A A L,k A A M,k B S A,k D G S,k I K B,k B Q K,k B S O,k A D A,k F G D,k E G Q,k B L O,k G F J]), ([N A B D,N B D F,P L M Q,P F K O,N D I J,P I L M],[k A A I,k B L O,k B M B,k G F J,k E O Q]),
  ([P E I L,N F G J,N J L M,P O S T,P I L M,P L M Q,P F K O,N D I J,P F J L,N F J K],[k A A I,k A A K,k A A L,k A A M,k A A Q,k A S B,k E I E,k E Q R,k D M F,k D R F,k I K B,k A S A,k D F B,k E M F,k F G E,k F M L,k B Q I,k J A I,k J A J,k G G S,k E D D,k I E I,k I E L,k I Q O,k G E S,k D M O]), ([N F G J,P I L M,P E I Q,P E G J,N J L M,P O S T,P L M Q,P F K O,N D I J,P F J L,N F J K],[k A A A,k A A I,k A A K,k A A L,k J A K,k B F Q,k D E B,k G M S,k E L M,k D M O,k I Q B])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P F G J,N F G K,P E F I,P G J L],[k A A K,k A A Q,k E T O,k I F T,k D B J,k E J T]), ([P E G J,P G J L,P O S T,P R S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A R D,k I R O,k I T S,k F E I,k I K B,k B D S,k G Q M,k G R K,k G S E,k G S I,k A R B,k B K O,k B D R,k F A R,k F B L,k F D A,k E L S,k D S A,k I M T,k E A D,k D Q L,k D T E,k B F G,k F A S,k J A D,k I F F,k I F I,k J A M,k D M G,k B F M,k I M J,k E A L,k I O D,k D E L,k A R E,k J A F,k I R G,k D J I,k D O O,k D O T,k J A G,k J A L,k I B M,k A K A]),
  ([N L M O,P J O R,P O S T,N E G J,P R S T,P E F J,P B D J,N J L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D J I,k D L O,k D O T,k B F Q,k D G S,k D K O,k I K B,k F T J,k E L S,k G R G,k D D E,k E S L,k A J F,k A J B,k E K L,k E L M,k I K O,k I Q B,k D I G]), ([N F G J,N E G L,P R S T,N E G M,N L Q T,P O S T,N E G J,P B D J,N J L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k B D E,k D K O,k D M F,k D R K,k I K B,k B D D,k B A F,k D D E,k D J Q,k D K Q,k B A E,k E K L,k E K O,k E J Q,k I M J,k I M F,k D B O,k E A L,k G M K,k D Q D,k J A Q,k B F F,k B G O,k I R G,k D L E,k D Q G,k I K S,k G L G,k E J M,k E S L,k B O K,k A D Q,k F S R,k F J I,k G T F,k D E S]),
  ([P G J L,P O S T,P R S T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k I R O,k I T S,k J A O,k D K O,k I K B,k B D S,k B T L,k D D E,k B D R,k A E A,k E B F,k E K K,k E K L,k E K T,k E O L,k I K J,k A M E,k F F G,k A M D,k E A D,k B M E,k B F G,k I K L,k E L B,k J A R,k E T A,k I F T,k A G T,k E J T]), ([P D E G,P F G K,P E G J,N E F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A I B,k B F K,k A Q I,k F O E,k B L F,k A D T,k B G B,k F M M,k E S D,k B G A,k E R J,k D T D,k G B S,k I F F,k E O A]),
  ([N F I L,P D E F,P G M O,P A D E,P F G K],[k A A A,k A A B,k A A I,k A A K,k A A L,k D K E,k I F F,k I F I,k F F T,k B E S,k E E R,k I M J,k F O D,k D K G]), ([P D E F,N D E G,P R S T,N E G M,P O S T,P B D J,N G I Q,P G M O,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B O Q,k J A S,k B F Q,k F E I,k B D E,k D R F,k I K B,k F F I,k J B A,k B F T,k B K O,k B D D,k D R I,k D I D,k D S A,k B B A,k B A T,k F D L,k E F O,k I K S,k I M T,k G K Q,k E A L,k D T E,k I K E,k I M J,k B E L,k D D G,k G M I,k G M T,k G O G,k E I S,k E R R,k I J R,k E G G,k F J E,k F Q B,k F Q D,k E F R,k D E F,k B Q O,k B M O,k G S T,k A D B,k E E E,k E I T,k F M S,k F L F,k B S Q,k G F L]),
  ([P A B D,N B E I,P D G J,N G K M,P G K O,P B D J],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A Q,k A L S,k B F Q,k E D Q,k B F T,k G F S,k B S Q,k F G D,k F M S,k E I D]), ([N B E I,N B I J,P R S T,P J K R,N E I M,P D K O,P D G J,N D K M,N D G M,N G K M,P G K O,P B D J],[k A A A,k A A G,k A A I,k A A M,k A A Q,k J B D,k F F I,k B L T,k B M G,k D R I,k F M S,k F R M,k A R O,k I B M,k B O G,k E I K,k F K L]),
  ([P B E I,N D E F,P F I L,P J K R,N E F G,P R S T,P E I L],[k A A A,k A A G,k A A M,k A A Q,k F F I,k D R I,k E E E,k F S O,k B M L,k E R S,k E Q K,k I I R,k D B M]), ([P F G K,N E F G,P R S T,P B D J,P O S T,N G I Q,P G M O,N E G M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J A S,k B F Q,k F E I,k D K O,k D R F,k I K B,k F F I,k B F T,k B K O,k A Q L,k D R I,k D I D,k D K S,k D S A,k J A T,k A J Q,k J B B,k A J O,k D B K,k I F G,k B B A,k F D L,k I K S,k I M T,k E A L,k D J O,k D T E,k I K E,k A M L,k D D G,k G M T,k J B F,k B M R,k J B E,k F Q A,k F R R,k A B E,k E F F]),
  ([N K M O,P G M O,P B D J,P D G J,P R S T,N G I Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k B F K,k B L F,k E A L,k B G B,k E A K,k I K S,k F F F,k E J M,k E S L,k E T J,k I L E,k G I O,k A M K,k F T F,k A M J,k B L T,k F L K]), ([N G K O,P B E I,P R S T,P B D J,P O S T,N G I Q,P G M O,N E G M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B E S,k B F K,k F E I,k I K B,k B L F,k D T E,k F F I,k I M J,k B G B,k B F B,k D O A,k D T D,k E S E,k I M T,k D R I,k D K Q,k F F F,k B F A,k J B G,k E J M,k E R A,k F O E,k A S J,k G S A,k B O Q,k D D O,k G M M,k D E F,k D O K,k F L Q,k I A O]),
  ([N D E G,P B E I,P O S T,P R S T,P B D J,N G I Q,P G M O,N E G M],[k A A A,k A A B,k A A I,k A A L,k A A M,k J A S,k J B J,k E Q Q,k B F Q,k D R F,k B F T,k D I D,k D M J,k J B I,k I K E,k D D G,k I S E,k G M T,k J B G,k A G B,k G O M,k E R E]), ([P B E I,P G M O,P O S T,P B D J,N G I Q,P R S T,N E G M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k J B J,k J B K,k B F K,k A E D,k B F Q,k F E I,k D G S,k D K O,k I K B,k F F I,k E K S,k B G B,k E O O,k B F T,k B K O,k A J B,k D R I,k F F F,k D I D,k D K S,k D S A,k E L E,k J B I,k E K R,k F O E,k G O D,k I K E,k I L D,k E E R,k G B O,k B R F,k D M D,k F G A,k E F G,k F G T,k B Q B,k F K D,k G F G])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N E G M,P B D J,P R S T,P O S T,N I L M,N G I Q,N M O S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k D L E,k D T K,k B F K,k F E I,k B D B,k D R D,k I K B,k F F I,k J B L,k I M K,k B K O,k A Q M,k D R I,k B T T,k D I B,k D S A,k B M R,k F Q K,k A R L,k A S J,k J B I,k A J O,k E E G,k F B L,k I K E,k I M T,k A M L,k D J O,k D T E,k J B E,k A G A,k F Q A,k G O O,k E E I]), ([P B I J,N B E I,P O S T],[k A A A,k A A B,k A A I,k A A L,k A A M,k F Q A,k F R R,k D R F,k E F F,k E R E,k A B E,k G O O,k B M Q]),
  ([P B E L,P G M O,P E G M,P O S T,P R S T,N D E I,P G K O,P E L Q,N A B D,N G K M,N B E I],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A G I,k A R F,k B E T,k J B O,k E R F,k E L A,k F E I,k B D E,k D R F,k I K B,k I M J,k A F T,k D R I,k B K O,k D R Q,k E R E,k D G T,k D M G,k D A D,k D S A,k G O O,k B M Q,k F M S,k G B R,k I S E,k A B F,k F L B,k B L S,k B L L,k I F F,k E F G,k E I T,k G E T,k B B A,k E O A,k G S T,k I I R,k G B A,k B A T,k G F D,k I A T,k B T I,k E E B,k E E D,k G M I,k I J R]), ([N E I J,N D F I,P E G M,P G M O,P E L O,P R S T,P B D J,P O S T,N A B D,N B E I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k G M L,k J A S,k B M Q,k B T R,k J B O,k A S E,k D A A,k I M I,k F E I,k B D E,k D R D,k D R F,k I K B,k B F T,k B G A,k A F F,k G O L,k B K O,k D R Q,k E E I,k E I J,k D I D,k A S J,k D S A,k F O R,k F M S,k F B L,k B L S,k B L T,k I M T,k A J J,k G F E,k G F M,k D T E,k F S B,k F S L,k E E J,k E R S,k I B E,k G S S,k I I R,k B R B,k B T I,k A D G,k E E D,k G M I,k I J R]),
  ([P F G K,P B D K,P D K O,P R S T,P O S T,P E G M,P G M O,P E L O,P B D J,N A B D,N B E I,P G K O,N D L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k E Q G,k G G D,k B F K,k I F F,k D R F,k I K B,k F F I,k B K O,k B L L,k B A O,k E R E,k D R I,k D S A,k B B M,k F O S,k B B L,k J B R,k G K Q,k I B M,k F A Q,k E I K,k E R G,k F R J,k I F Q,k F S F,k F K K,k B O B]), ([P G M O,N B E I,P O S T,P E G M,P B D J,P R S T,N J L M,N G I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J B O,k J A S,k B F K,k D A A,k E L A,k F E I,k D R F,k I K B,k F F I,k A F F,k D I B,k D M I,k A R L,k B K O,k D R I,k A E E,k J B I,k A T E,k D S A,k A S J,k I K E,k I M J,k A T D,k F B L,k I M T,k D J O,k D T E,k J B D,k J B Q,k F O T,k A O E,k A O D,k A O F,k B M G,k B M J,k F R I,k F R M,k E Q I,k J B S,k B R R,k I S E,k F G O,k I B M,k F K L,k E I K]),
  ([N B E I,P E G M,P O S T,P J M O,P B D J,P R S T,N J L M,N G I Q],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J B T,k D A A,k B F Q,k B D E,k F F I,k D T I,k B F O,k D R Q,k D R I,k B G K,k A S J,k F B L,k I M T,k I O D,k B K I,k B F L,k B G J]), ([P G K O,P F G M,N I L M,P D G M,P B E I,P R S T,P J M O,N G M O],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k B E Q,k B E R,k A E D,k D T I,k F F I,k B I K,k D R I,k B F M,k I O D,k E O T,k E R A,k E S L,k F D L,k A O B,k A S J,k A G R,k B B A,k G E L,k G L I,k F Q S,k D K D,k I E T,k B L S,k D B J,k E A S]),
  ([N G M O,P B E I,N I L M,P R S T,N K O S,N M O S,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k D I S,k D O G,k B F K,k B L F,k D T I,k F F I,k J D B,k B G B,k D T G,k D R I,k B S E,k D T D,k D T E,k F F F,k I M T,k E J M,k E R A,k E S L,k A D Q,k G S A,k A G R,k F J J,k F Q Q,k D S R,k D E S,k F E E,k I A R,k D E F,k F S S]), ([P B D J,N G I Q,P R S T,P O S T,N M O S,N J L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k D T M,k B F Q,k F E I,k D R F,k I K B,k F F I,k B D O,k D I B,k D M I,k B G O,k B F T,k B K O,k D R I,k D S I,k J B M,k D S A,k J D A,k E Q Q,k J D D,k G O A,k G O I,k J B I,k A G B,k A S J,k E L E,k F S O,k E L S,k I K E,k I M J,k E R E,k E R A,k B O S,k G B R,k E R S,k A R F,k D E F,k I M T,k D F D,k G S T,k D T E,k G O M,k I F F,k B B A,k J B F,k B A T,k E F R,k E F O,k I J R,k G M I]),
  ([P B E I,P D J K,P E L Q,P R S T,P O S T,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A G B,k E Q Q,k F B T,k B D E,k D R F,k D R I,k D R Q,k E R E,k E L E,k G F A,k B O S,k G E R,k F J T,k G B J,k E F G]), ([P D E L,P G K O,N B E G,P O S T,P R S T,P G M O,N D E I,P E L Q,N B E I,N G K M,N B D G],[k A A K,k A E B,k A E K,k E B R,k A E J,k B L T,k J B Q,k A J O,k A J Q]),
  ([P A B D,P D J K,P R S T,N G K M,P O S T,N D I J,P D J L,P D G K,P E Q T,P E F T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I T Q,k J A S,k E B E,k E D D,k B F Q,k E T K,k G F O,k D R F,k I K B,k E T L,k I R K,k G D D,k G G E,k G I D,k B F T,k B K O,k D R I,k F A Q,k F A R,k D T B,k D M J,k D S A,k E D O,k I F Q,k G J K,k G J S,k F M Q,k E I K,k D A J,k F K G,k I F F,k B S K,k G G R]), ([P K M O,N B D J,P R S T,P O S T,P D J L,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I T Q,k I M J,k A E G,k A E I,k F E I,k B D E,k D R F,k I K B,k I K D,k I K E,k A O I,k E T L,k B T A,k D A D,k G G I,k B K O,k B D D,k D R Q,k D A S,k D M G,k D R S,k D R T,k A O G,k D R I,k A M D,k G F O,k G O B,k A T D,k D S A,k A F D,k A F S,k A O A,k E L E,k J D F,k E T J,k G E R,k I M T,k B K I,k D T E,k I Q T,k D T I,k B E L,k D S K,k J D G,k G D F,k G E T,k I D S,k I E L,k J D I,k B M B,k B M F,k F G G,k F S B,k F S L,k B R R,k E R G,k E R S,k G D E,k I F F,k I B M,k G S S,k I I R,k B L L,k B M Q,k E O A,k A B F,k G F D,k E F G,k I B E,k G B E,k B T I,k G K K,k E E D,k I J Q]),
  ([N B D J,N M O S,P R S T,P O S T,N J L M],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A Q,k I T Q,k J A S,k B T B,k B F Q,k I R K,k B D O,k B F O,k D S I,k J D J,k B G I,k E A J,k E A L,k B F L,k I O D,k E J M,k E T J,k F B L,k F L R,k F M F,k G I S,k G G G,k A D D,k B M F,k B Q S,k E B L,k F L J,k I E B,k G J O]), ([P A B D,P J M O,N I Q R,P J K R,P R S T,P B D J,P D J Q,P D G J,P G J Q,P E I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k F K J,k E D L,k B F K,k I M M,k E B J,k I M T,k E D Q,k E I K,k I O B,k D T E,k I B M,k G F S,k D D S,k B S Q,k I O D,k I K E,k E A L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N K M O,P J M O,N I Q R],[k A A A,k A A L,k A A O,k B I K,k E A L,k B F M,k I O D]), ([P E Q R,N G K M,P B D J,P G I Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B F K,k E I K,k E R G,k F D S,k D G S,k F S D,k I M T,k F K M,k A M R,k D T E,k B Q L,k G F L]),
  ([P D E F,P E F Q,P E J K,P O S T,P A D E,P F L Q],[k A A I,k A A L,k A A M,k E F R,k E F O,k D R F,k G M J,k I J R]), ([N F Q R,N A B D,P G M O,N E Q R,P F I L,N E F G,P R S T,P E I L,P E J K,P O S T,P F L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J A S,k F D Q,k E L Q,k B F Q,k F B M,k I B R,k B D E,k I K B,k G K O,k D R I,k B F T,k B K O,k D T E,k D R Q,k A J G,k E L E,k D I D,k D S A,k A I A,k G S T,k I B M,k I I R,k B L L,k B O S,k E O A,k J D Q,k D B M,k J B F,k I B E,k F M S,k G F D,k B L S]),
  ([N M O S,N J L M,P O S T,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k J D K,k B F Q,k F E I,k B S A,k D A R,k D G S,k D K O,k D M F,k I K B,k F F I,k B D O,k D I B,k D K R,k D M I,k J D E,k B F T,k B K O,k D R I,k D S I,k A G M,k A M B,k A Q Q,k B A A,k B B R,k B D F,k E J A,k E K L,k D S A,k A Q O,k A G O,k A M J,k B A J,k I M T,k J D M,k A F K,k J D L,k D T E,k I K E,k I M J,k E Q J,k B E R,k D D G,k J D O,k G K J,k G M T,k G O G,k I B M,k A F G,k E L E,k E L S,k I S E,k G B R,k D E F,k I F F,k I F K,k B L L,k E O G,k D F T,k I B F,k A O L,k J D R,k E I T,k E R S,k F L E,k F S L,k B Q L,k G F L]), ([P G K O,N A B D,N G M O,P L Q T,P R S T,P O S T,N E Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k I R O,k B F K,k B L K,k B F Q,k B J K,k F F I,k B G B,k E J G,k E S G,k E T F,k F B G,k F D G,k I O M,k I O S,k B L A,k B F T,k B J J,k D R I,k F F F,k B M B,k B J L,k D I D,k D M J,k E O R,k I R Q,k G F L,k E T R,k E T S,k B L S,k I L D,k B E I,k F M S,k D Q L,k E Q S,k I S M,k D E B]),
  ([N A B D,N E Q R,P R S T,P O S T,N J L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k J D S,k B F K,k B F Q,k F E I,k I K B,k B I T,k F F I,k D S D,k B G B,k B F T,k B K J,k F F J,k D R I,k B G O,k I R G,k F F F,k B D Q,k D R T,k B J K,k E T F,k F E B,k B F M,k B J J,k B M B,k D M A,k D Q F,k D S Q,k F F B,k E O R,k B E A,k G E M,k J D T,k B M E,k D I L,k D O A,k D T E,k E Q D,k G E L,k G D G,k I M T,k B Q Q,k D S T,k B L L,k E S L,k F D L,k A G R,k B B A,k I G E,k F Q F,k F Q G,k D K D,k D E R,k D G I,k I A Q,k I I F,k E M B,k E O J,k A B R,k D G A,k F A K,k I J K,k D B O,k E F M]), ([P A B D,P L Q T,P R S T,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B F K,k B F Q,k F F I,k E J G,k F B G,k F D G,k B F T,k D R I,k F I J,k I S L,k D E J,k D E B,k G B R,k I D Q,k A S J,k E I F,k E B E,k F B L,k D B M,k I M T,k F A D,k D T E,k D F Q,k I F F,k F G B,k B S I]),
  ([P E I L,N J M O,N D J M,N A B D,P D G J,P R S T,P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k A O J,k B Q R,k B F K,k F F I,k G G B,k E G S,k F B G,k D R I,k A M Q,k A S J,k E Q S,k F B L,k F M S,k I M T,k B L S,k D T E,k G F L]), ([P G K O,N G M O,P O S T,P L Q T,P R S T,P D E I,N G Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k I R O,k B F K,k B F Q,k B J K,k B G B,k E J G,k E S G,k E T F,k F D G,k I O M,k I O S,k B F T,k B J J,k F F F,k D I D,k D M J,k I R Q,k E T R,k I S M,k I L D,k D Q L]),
  ([N J L M,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k I T Q,k J A S,k J D S,k B F K,k B L K,k B F Q,k F E I,k I K B,k F F I,k I R K,k B D O,k D I B,k D K R,k D M I,k D S D,k B G B,k B L J,k B F T,k B K J,k D R I,k B D M,k B G O,k F B S,k I R G,k I R J,k F F F,k F F A,k B D Q,k D R T,k B J K,k E S G,k E T F,k J E B,k B F M,k B J J,k B J L,k F O E,k B M B,k J E A,k F F B,k D D K,k E O R,k A T K,k A T Q,k E R G,k I D B,k B E A,k G E M,k A T L,k E M D,k A T O,k A G I,k A R G,k B M E,k A G G,k D E I,k B M T,k F B B,k F Q M,k E E K,k J E D,k B T T,k D E A,k G L O,k A G F,k J E E,k A S Q,k D O A,k D T B,k D T E,k F D L,k G B T,k G O S,k I G F,k B L L,k F O K,k D G I,k I I F,k E O J,k D G A,k F A K,k I J K,k B T J,k E E A]), ([N G K O,N K O S,P J L M,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B F K,k B F Q,k B L F,k D T E,k F F I,k B G B,k I M K,k B F T,k D T D,k I M T,k D R I,k F F F,k D L T,k I M L,k E S L,k F B L,k F F G,k A G R,k E A D,k F Q F,k G S B,k D E R,k D E J,k I A Q,k F S S]),
  ([P K O R,P J L M,P R S T,P E G J,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B F K,k B F Q,k E S E,k F E G,k I M T,k B D E,k F F I,k B G B,k B F T,k F O E,k I R K,k E S L,k E T J,k F B L,k F D L,k B D D,k I L J,k F F F,k B K M,k G R K,k D D L,k I L D,k G I M,k I G B,k D I D,k D M J,k G O R,k F T F,k G R B,k B L S,k D B J,k E A S]), ([P E J L,N E I M,P R S T,P J L M,N E I Q],[k A A E,k A A G,k A A Q,k G S B,k G Q J,k E A D,k F F G]),
  ([P I Q R,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k J E F,k B F K,k B I E,k E J M,k E S L,k E T J,k F B L,k I O R,k I O E,k F E I,k B D E,k F F I,k B G B,k I M K,k B I D,k F M D,k G A D,k F E S,k J E G,k B D D,k D R I,k F F F,k D K S,k B F E,k A G R,k A O B,k A S J,k F O E,k B O I,k G F L,k D E B,k G M T,k D D L,k E F E,k E L K,k B O O,k J E J,k D E J,k F I J,k F L Q,k G A S,k B L S,k A T K,k F R L,k J D T,k D J A,k I A O,k D D O,k I L T,k F T G,k G Q I,k D I Q,k F F G,k G R Q,k E A D]), ([P L M Q,P D E J,P G K O,N E I Q,P O S T,N L Q T,N I Q R,P J L M,P F G J,P F K O,P E G J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k E S S,k G T R,k B F K,k A E I,k B F Q,k B D E,k B B S,k A R L,k B F S,k E J F,k E S F,k F D F,k E Q A,k B F T,k B D D,k B D I,k G M Q,k G M T,k B F R,k F I J,k F O E,k F M T,k G F S,k I T K,k B O O,k D D Q,k E R K,k B L S,k F O F,k F G K,k A Q O,k D F Q,k I F F,k D F G,k E E T,k B Q E,k F R L,k D J A,k I A A,k D D O,k I L R,k I L T,k E G L,k G R D,k I G G,k D B J,k D K J,k F I O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D E J,N E I Q,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k J E F,k J E K,k B F K,k B F Q,k F E I,k B D E,k D K O,k B I G,k E L S,k F F I,k D A B,k D E E,k I M T,k I M K,k B F T,k J E G,k B D D,k G T Q,k A R L,k D R I,k A E D,k D Q L,k D K S,k D M J,k G O G,k B F E,k B D I,k G M Q,k J E E,k J E L,k E A D,k E J O,k E S Q,k F D R,k F F G,k F M K,k G A K,k G A O,k I G M,k F I J,k G F L,k F O E,k F M T,k I T K,k B L S,k B O O,k G A M,k F O F,k F G K,k D K E,k I F F,k D F G,k F M I,k F R L,k D J A,k I A A,k D D O,k I L T,k G R D,k I F R,k D B J,k E F J]), ([N E I Q,P O S T,P R S T],[k A A A,k A A I,k A A K,k A A L,k A A O,k J A S,k J E F,k J E K,k J E M,k B F Q,k D E E,k B F T,k B D Q,k D E J,k D S L,k J E J,k I A D,k E L K,k D E M,k I O Q]),
  ([N A B D,N B M Q,P G K O,N B D G,N D I J],[k A A A,k A A B,k A A I,k A A Q,k B L S,k B M B,k B F K,k G F L,k B G B,k G A K,k B G A]), ([P M Q R,P E J L,P D G J,P F G J,P G K O,P E I Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k B F K,k E J O,k E S Q,k E T M,k F D A,k F D R,k F B Q,k G A G,k G J B,k G S J,k G Q D,k I G O,k D R I,k D E B,k G B R,k F M J,k G A L,k F M S,k J E Q,k E B A,k D B M,k G S F,k D F Q,k I F F,k F G B,k B S I]),
  ([P A B D,P L M Q,P I L M,P G K O,N F I J,P F G J,N E I J,P E F Q,P E I Q],[k A A I,k A A K,k E B B,k E B J,k D B M,k D E B,k G B R,k F A B,k E I E,k D F Q,k I F F,k F G B,k B S I]), ([N D E J,P O S T,P R S T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k J A S,k J E F,k J E K,k J E O,k B F K,k B F Q,k F E I,k I K B,k B F S,k I O A,k B F T,k B K O,k J E G,k B F R,k E A F,k B D Q,k D E J,k D I D,k D M J,k D S A,k D S L,k J E R,k E A D,k I M O,k E I I,k E T E,k F B F,k F D F,k G Q T,k J E S,k B M B,k E O Q,k G F L,k B L S,k F M S,k E Q R,k D E B,k E L G,k E L M,k I Q B,k I Q E,k B R L,k G T M]),
  ([P O S T,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J A S,k J E F,k J E K,k J E O,k J E T,k B F K,k B F Q,k F E I,k D R G,k E L Q,k E L R,k B F S,k B G B,k I O A,k B F T,k B K O,k J E G,k B K T,k A R L,k B F R,k A R R,k E A F,k D K S,k D L M,k G O G,k D A A,k D E B,k E B O,k G A I,k A E D,k E L M,k E S Q,k I O T,k I Q B,k I Q E,k E A D,k I M O,k B D T,k E O Q,k E S F,k E L G,k B E G,k G F L,k F O E,k B L S,k B O O,k D D O,k F G K,k G T L,k E E T,k D J A,k F R L]), ([P F G J,P J L M,P L M Q,P E F I,N F G K,N I M R,N E I M,N E G K,N J R S,N F I M,P B D F],[k A A A,k A A B,k A A I,k A A K,k A A L,k I G S,k B F K,k B F Q,k B E K,k D L B,k E J F,k E S F,k B F T,k B E J,k F O E,k F O F,k B O O,k D F L,k G T I,k D B J,k E F K,k F I O,k I G G,k D K J]),
  ([P J L M,P B F I,P B D F,N E I M,N E G K,P I M Q,N I Q T,P R S T,P G K O,P L M Q,N I Q R],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k B F K,k B F Q,k B D E,k D M F,k I K B,k B F S,k I O A,k B F T,k D R Q,k B F R,k E A F,k B G G,k E R K,k I Q E,k I Q D,k D F Q,k D K E,k I F F,k E O B,k J F B,k D F B,k D M J,k E M K,k I K L]), ([N F G J,P J M R,N I Q R,P B D G,P B D F],[k A A A,k A A I,k A A L,k A A M,k A A Q,k B F Q,k D M F,k I K B,k B F T,k D F B,k D M G,k D M J,k E M K,k I M J,k E O L,k I K M,k J D M,k D I F]),
  ([P D F G,N I L M,P B D J,P R S T,P E I Q,P D E I,P B D F,P F G J,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k A K R,k E M M,k E M O,k F O F,k E M Q,k A T R,k A E F,k B F Q,k F F I,k I R L,k A K Q,k E O G,k D S L,k B B R,k E S D,k E O O,k B F T,k D R I,k G B Q,k D Q K,k D K J,k E L E,k E F G,k G M Q,k F J S,k B O K,k E J Q,k B Q T,k D J S,k F G S,k I K E,k F K D,k J B I,k G E I,k D K A]), ([N A B Q,P F G M,N I L M,N M R S,N I Q R,P A D F,P E G J,N F I J,N E G K,P E I Q,P D E I],[k A A A,k A A B,k A A Q,k F J S,k B F K,k B O O,k B G B,k G B S,k B G A,k A B T,k F K A,k F K D,k I G T,k G E G,k D L F]),
  ([N F G K,P E G J,N E G K,P R S T,P E I Q,P D E I,N E J L,N J L M,N D F G,N G J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A Q S,k A T A,k D E I,k D L O,k D L Q,k B Q E,k D F D,k B F K,k D F A,k E S R,k E L M,k D S L,k F F I,k B A E,k B G O,k I K E,k A R L,k A T S,k I O S,k B I O,k D R I,k J D M,k B A L,k I R I,k B E A,k F M T,k D L R,k D F I,k G L I,k J F G,k D B J,k E F G,k G B O,k F O D,k F O E,k D K K,k B O O,k G B M,k I I A,k B O D,k E F K,k E E L,k D K D]), ([P E G J,N E J L,P R S T,P E I Q,P D E I,P G K O,N J L M,N D F G,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A T A,k D E I,k D L Q,k B F K,k E S R,k I M I,k E B J,k E L M,k F S K,k B F Q,k D S L,k F F I,k A R L,k B E O,k B L L,k I O S,k E R S,k B F T,k D R I,k G M T,k I R I,k I I S,k J F I,k D L R,k F M T,k G K R,k I F F,k I F K,k J A T,k E E L,k E O G,k B O O,k D D G,k F G J,k F J S,k I K E,k E F G,k J D M,k G B M,k D G D]),
  ([N E J L,P B D G,P E I Q,P D E I,P G K O,P B D F,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k A S S,k B F K,k E S R,k I M I,k E L M,k F S K,k G A G,k B F Q,k I K B,k F F I,k B L I,k A R L,k I M T,k B E O,k I O S,k E R S,k E S Q,k B F T,k D R I,k G M T,k I R A,k E A D,k A T B,k D A F,k D E J,k D L M,k B G Q,k B J A,k D L S,k A E G,k I I R,k E L G,k E L T,k F M T,k J F D,k D L O,k D L Q,k B G O,k I R I,k D L R,k J F E,k I I L,k I I M,k J F F,k J F J,k D K Q,k D L A,k I M J,k J D M]), ([N E G J,N D F G,P A D E],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A Q,k B F K,k B F Q,k D K O,k I K B,k B G B,k B F T,k D D E,k D F B,k B G A,k D K S,k A G T,k F M M,k E R I,k I F T,k F F O,k E F K,k E E L,k D K E])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N I L M,P B F I,N D E J,P G K O,N B Q R,N I Q R,N E I L,N L Q T,P R S T,P F G M,P E G J],[k A A I,k A A L,k A A M,k D L I,k G L I,k A J G,k G L L,k G M T,k G O B,k I R I,k D D G,k D S J,k I K E,k J D M,k D E L,k G B K,k G T G,k B M S,k G B L,k D K D,k I E T,k B T G,k A F M,k E D S,k D A Q,k I I A]), ([P B F I,P F G J,P G K O,P L M Q,N D E J,N B Q R,N I Q R,N E I L,P R S T,P F G M,P E G J,P B D F,N E I M,P I M Q,N I Q T],[k A A A,k A A B,k A A I,k A A Q,k B F K,k G M T,k I O S,k J F D,k J F M,k B G O,k E R K,k D S D,k D K E,k I F F,k J A M]),
  ([N D F G,P B D G,N F Q R,N E I M,N E I L,P R S T,P B E I,P G K O,P L M Q,N D E J,N B Q R,N I Q R,P B D F,P I M Q,N I Q T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k B F K,k A S F,k D L J,k B F Q,k G O B,k I K B,k D L L,k I O B,k B Q A,k D E F,k D E G,k D F B,k B G G,k J F L,k I M J,k I I R,k I Q D,k G M S,k J D M,k B E A,k D F I,k J F O,k A F L,k D A K,k F O A,k D I D,k D I F,k D I I,k F A S,k G L A,k G L L,k G T K,k I I T,k F D K,k D T O]), ([N L M O,P E F J,P R S T,N I Q T,N E I M,N I Q R,N G I Q,P B D F,N F G L,N J L M],[k A A Q,k D O E,k D O T,k I K R,k I L O,k E O G,k D T O,k I Q Q,k I Q E,k D G E,k G T J]),
  ([P B D G,P B D F,P R S T,P G K O,P E I Q,P D E I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F K,k B F K,k E S R,k A E F,k E L M,k F S K,k G A F,k G A G,k D M F,k D R E,k I K B,k F F I,k B L I,k E L S,k I M T,k A E E,k I O S,k E R S,k E S M,k E S Q,k D R I,k D Q L,k I R A,k E A D,k E L E,k D S A,k B G Q,k G M Q,k G M T,k G O B,k E L G,k A K I,k B Q A,k A I R,k F J S,k E F G,k G B O,k J F Q,k A K T,k E M K,k F M O,k F O F,k B A E,k J F D,k D J Q,k D M Q,k J F E,k E F I,k B D R,k D B O,k E M S,k J F R,k B G O,k B K S,k G L J,k I R I,k D Q B]), ([P D E I,P E I Q,P R S T,P G K O,N A B D],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E S R,k F F I,k I M T,k D R I,k D Q L,k E L E,k G M Q,k G M T,k I T K,k J F S,k A E A,k B L S,k F O J,k A J J]),
  ([N J M R,N E G K,P E I L,P B D J,N E I M,P E G J,N M R S],[k A A M,k A A Q,k A S B,k D J K,k D S J,k I Q L,k D R A,k F Q L,k D R J,k B J A,k E E E,k E Q O,k B M M]), ([P G J M,P F G J,P E G J,P J M Q,P R S T,P J M R],[k A A G,k G Q O,k I I L,k F A R]),
  ([N F J M,N A E I,N E I J,N D F G,N J M O,P G K O],[k D G D,k I F L,k F I E,k B Q E]), ([N E G K,N E I M,P G K O,P E I Q,P B D F,P R S T,N M R S,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F T,k B F K,k B L E,k F B L,k D G S,k D K O,k I K B,k F F I,k B L I,k B O T,k D E B,k E A E,k I M T,k A J B,k A Q J,k A Q R,k D R I,k A R L,k A S B,k B J A,k I R A,k A J K,k D D E,k D D G,k A R J,k E G G,k D L M,k A J J,k A K G,k I K E,k D E F,k B L S,k B M E,k J D M,k J G A,k D E L,k J F E,k G B R,k J G B,k D I F,k F M S,k A G E,k E E E,k F S O,k E R G,k B M S,k E R S,k G B K,k G T A,k I I R,k E F G,k F J R,k F K E,k D B M,k J G D,k A D E,k I B G,k A F Q,k B R D,k E Q K,k I F A]),
  ([N E F J,P J K M,N I L M,P E I L,P J K R,P B E I,P R S T,N D E F,P E G J],[k D B O,k A O L,k I F A,k J B F]), ([N J M O,P F G J,P J M R,P G K O,P E G K,P E I Q,N A B D,P R S T,N E I M,N G J M],[k A A G,k A A I,k A A L,k A A M,k A A Q,k B J R,k B J T,k G O K,k J F T,k G O F,k D I F,k D L A,k G M T,k B I I,k B I J,k F F I,k B I O,k A R M,k B G L,k B E T,k D R I,k G B R,k G D Q,k B L S,k F M S,k A G E,k E E E,k F S O,k E R G,k E R S,k I J A,k G L B,k A I I,k J G F,k I B G,k D G D,k I F L,k J G D,k B Q E,k F K E,k F G I,k E F G,k G B K]),
  ([N F G K,N G K M,N D E G,P B D F,P G K O,P F G J],[k A A A,k A A B,k A A D,k D F D,k I S E,k A T R,k E Q Q,k F M L]), ([P E I J,N D F I,P J K R,P R S T,N E I M],[k A A A,k A A B,k A A G,k A A Q,k A R O,k B F K,k D F M,k G Q Q,k I I R,k F A R]),
  ([N B E I,P E J K,P R S T,P J K R,P F L Q,P B D I,P G M O,N D F I,N A B D,P D G J,N E I M],[k A A A,k A A G,k A A I,k A A M,k A A O,k A E E,k B M R,k J G J,k F D Q,k B D E,k F M S,k D R I,k D R Q,k B L T,k G E Q,k G F E,k G F M,k F S B,k F S L,k A B F,k E E J,k E R S,k E F G,k I B E,k G S S,k I I R,k G B B,k B T I,k D R L,k E E B,k E E D,k G S L,k I J S]), ([P F G J,N G J M,P E I Q,N A B D,N E I M,P B D F,P G K O,P J M R,P E G K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F T,k J G G,k B F K,k F B L,k G M T,k E K S,k B F Q,k I K B,k F F I,k B L I,k A K E,k B O T,k I M T,k J D M,k A R L,k D D F,k B F T,k D R I,k A K D,k I R A,k B E R,k I K E,k I M J,k E G G,k B M D,k D S A,k J G I,k D G T,k D E F,k I F F,k I F K,k B B A,k E O A,k E O G,k B A T,k D F T,k J G K,k A G E,k F S O,k E R G,k E R S,k I B F,k G S T,k A O L,k J B F,k E F O,k E F R,k F J R,k G S M,k E F G,k I J S,k G B G,k D R L])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F G J,P J M R,N I Q R,P B D F],[k A A I,k A A L,k A A M,k J F E,k I K B,k A E O,k D A I]), ([P J M R,N E I M,N A B D,P E I Q,P B D F,P G K O,P E G K,P R S T,P J M Q],[k A A G,k A A I,k A A L,k A A M,k F B L,k I K B,k J G M,k A Q T,k J G L,k J G B]),
  ([N E I M,N M R S,N A B D,P R S T,P E I Q,P B D F,P G K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F T,k J G E,k B F K,k E A F,k B L E,k F B L,k D G S,k I K B,k F F I,k B L I,k D E B,k D E D,k E A E,k I M T,k I O A,k G D M,k A Q T,k D R I,k A S B,k B J A,k I R A,k B D A,k J G O,k D S A,k D J K,k D Q B,k D S J,k B I M,k B B I,k E O I,k B D L,k E Q O,k G Q O,k I K D,k G D R,k F A R,k D T S,k B M E,k I J A,k F Q L,k G L A,k E E E,k A I I,k J G F,k E Q L,k G M A,k B M L,k B Q I,k E T O,k F F M,k D F B]), ([N F G J,N M R S,P E I L,P B D F,P E G J,N I Q R],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A Q,k J G M,k B F K,k E A F,k D M F,k I K B,k D Q B,k I Q L,k B J D,k I O A,k B A F,k D F B,k D R J,k D M K,k B B I,k B A E,k F M L,k E Q M,k E O G,k E E E,k B Q I,k F F M]),
  ([P D E F,P M O R,N F Q R,P L M R,P G J M,P F L Q,N D E I],[k A A I,k A A K,k A A L,k A A M,k A I D,k E K E,k D G S,k I K B,k D F Q,k A J B,k I I T,k D D E,k D Q T,k G L D,k I J B]), ([N B E Q,P D J M,N A B D,P J M Q,P B D I],[k A A A,k A A B,k A A I,k A A L,k A A Q,k F S E,k B F K,k B M E,k B G B,k G F O,k B G A,k F S B]),
  ([N J M R,P I M R,P E I M,P R S T,N A B D,P B D F,P G K O,N D E I,P J K R,P F G J,N M R S],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B I M,k B S F,k D J K,k D S J,k E A F,k B L E,k D G S,k I K B,k F F I,k I M J,k E A E,k A J B,k D R I,k E A L,k B J A,k D D E,k E T Q,k F J M,k I G K,k G Q O,k E Q J,k F A R,k G K J,k I I R,k J G S,k B M B,k D B J,k D B M,k J G T,k I F F,k E R G,k E O A,k I B D,k I B Q,k D F R]), ([N D F I,N E Q S,P E I M,N O S T,N F I M,P D J M,N F I O],[k D F R,k G F F,k I D M,k D T T]),
  ([P D J M,N D E F,P R S T,N D F G,P G K O,P J M R,N I Q R,N A B D,N E Q R,N D E G,P B D F,P F G J,P E I L,P E I M,P I M R,P J M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k G J D,k G J L,k B L K,k I M T,k B D E,k I K B,k F F I,k B L I,k A Q G,k B L J,k D R Q,k D R I,k I R A,k E M I,k D S A,k I B M,k I I R,k D B M,k I B D,k I B E,k J I B,k E O A,k I F F,k I F I,k A L A,k D F D,k D B O,k A L L,k I K E,k I B G,k B M E,k J D M,k G B F,k J G D,k E F G,k F K E]), ([P D F I,N D E F,P E I M,P I M R,P G K O,N I Q R,N A B D,P J M R,N E Q R,P B D F,P F G J,P R S T,N D E I],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k D E B,k I M T,k D G S,k I K B,k F F I,k B L I,k A J B,k D R I,k I R A,k E O A,k D S A,k I F F,k I F I,k I B M,k J G I,k D B O,k G B R,k I K E,k I B G,k J D M,k D G D,k J G D,k F M R,k F K E,k G B I,k E F G]),
  ([N J M O,N D E F,P E I L,P J K R,P R S T,N I L M,P E G J,N A B D,P J M R,N E Q R,N G J M,N D J M,P G K O,N D F J],[k A A A,k A A L,k D I F,k G F T,k D G D,k I B M,k B I I,k B L S,k I B G,k F M S,k J G F]), ([N D E F,N E Q R,N A B D,P R S T,P G K O,N I Q R,N I L M,P J M R,P E I M,P I M R,P B D F,P F G J,N D E I,P J M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k A S D,k J I E,k B F K,k A T R,k I M I,k I M T,k B D E,k D G R,k D R E,k I K B,k F F I,k B L I,k D F O,k D F S,k A K O,k B E O,k D R Q,k A J B,k D R I,k I R A,k B A O,k D D E,k J I D,k B A T,k D S A,k E O G,k I B K,k I B M,k J I F,k J D M,k I M J,k A O D,k D F T,k D G T,k B M G,k I B F,k A O L,k J B F,k B M Q,k F M S,k A F E,k G D B,k G F D,k E E B,k I B I,k I B E,k I F Q,k B T I]),
  ([P K M O,N B Q R,P F L R,P R S T,P J K R,P D E F,N A B D,N B E I,N E I J,N D E J,P G K O],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k J F A,k B M Q,k B T O,k B T Q,k B T R,k B T S,k A K A,k D A A,k I M J,k A D T,k G A T,k B I J,k B D E,k I K B,k B G A,k B M B,k B I M,k A D S,k B G D,k D R R,k D G T,k A S J,k B G F,k F F E,k A B B,k B I B,k F M S,k J G Q,k B L S,k I B T,k G F L,k E E Q,k F S L,k G B B,k A G K,k D R L,k G S R,k I J S,k E E D]), ([N B E I,P F L R,P G K O,N G J M,P E I M,N I Q R,N A B D,P R S T,P D E F,N D E J,P I M R,P B E Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J F A,k E K F,k I M T,k I K B,k B L I,k G K Q,k I R A,k A K A,k B M Q,k D S A,k B M B,k A B F,k E F G,k G A T,k G B D,k J I I,k E A L,k J D M,k I A S,k D I F,k G F R,k F M S,k B L S]),
  ([P B E Q,P E I M,P I M R,P R S T,P G K O,N I Q R,N A B D,N D E I,P J M R,P B D F,P F G J,P J M Q,P L M R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k B F K,k E R G,k D E B,k I M T,k D G S,k I K B,k F F I,k B L I,k A R L,k I B O,k A J B,k D R I,k I R A,k E L S,k J I G,k D D E,k D S A,k A I D,k I B K,k I B M,k D F S,k B O S,k B A T,k E F O,k G S K,k J I J,k F S O,k G B I,k E R S,k E F G,k G S R,k F J R]), ([N E F Q,N B E I,P B D G,P E G J],[k A A A,k A A B,k A A I,k A A L,k A A Q,k B F K,k B F Q,k G Q M,k G Q Q,k B F T,k F M S,k D I D])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N D G J,N G J M,N I Q R],[k A A A,k A A I,k A A L,k A A M,k D I F,k I K B,k J D M,k D G T,k I M J]), ([N M R S,P B D F,P R S T,P G K O,N A B D,P E I Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F T,k J G Q,k B F K,k E A F,k B L E,k F B L,k D G S,k D M F,k I K B,k B I G,k F F I,k B L I,k D E B,k E A E,k I M T,k I O A,k A J B,k D R I,k B J A,k B K Q,k I R A,k D D E,k A S I,k B K R,k D S A,k J G R,k D S B,k I O F,k J I A,k J G B,k J I K,k J I M,k A G E,k F R S,k F S J,k F M L,k G D F,k B M B,k F S B,k J G T,k G F L,k B M F,k B L S,k F S D,k F M S,k F S A,k J I L,k D J I,k I B M,k F A R,k B G O,k E I K,k I I R,k F O A,k F S F,k D F O,k I F F,k F R T,k B Q E,k D F D,k I I A,k I K E,k J B I,k J D M,k D F I,k D G D,k I G T,k F G L,k D I T,k F K L,k F Q S]),
  ([P E I J,P A G J,P R S T,P M R S,P J K R,P L M Q],[k A A A,k A A B,k A A G,k A A Q,k I B M,k B F K,k E I K,k F B F,k F B G,k F K T,k I R I,k D S E]), ([P D I L,P B D I,P R S T,P M R S,P L M Q],[k A A G,k A A M,k A A Q,k E O Q,k F F I,k D R B,k D R I,k I R I,k E O R]),
  ([N G J M,P D G J,P R S T,P M R S,N A B D,P G K O,P E I Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F T,k B F K,k F B L,k I K B,k B L D,k F F I,k B L I,k D E B,k I M T,k D R I,k A R L,k I Q S,k I R A,k E L S,k J D M,k D S A,k B S D,k D M L,k J E R,k E A D,k J I Q,k A K A,k B M B,k J I R,k G F L,k B L S,k F M S,k E Q R,k E Q S,k D J F,k I R I]), ([P L M R,P G J M,P M R S,P R S T],[k F E A,k I R I,k B D L,k I R O]),
  ([P B D G,P D G J,P E J L,P G K O,P E I Q,P R S T,P G J M],[k A A A,k A A E,k A A I,k A A L,k A A Q,k E O M,k B F Q,k E O L,k B J A,k B F T,k E A D,k D M J,k J E R]), ([P D G J,P B D F,P R S T,P G K O,P E I Q,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k J F T,k J I O,k B F K,k I K B,k D E B,k J I S,k A R L,k G D O,k J I T,k J J A,k D R B,k A E O,k B L S,k A S A,k D A I,k G F L,k J E R,k E A D,k E M F,k E O Q,k G D F,k B M B]),
  ([N D E F,P I L M,P G K O,P L M Q,N E F G,N F I J],[k A A I,k D B J,k D B M,k I F F,k F A B]), ([P B D F,P E I Q,P G K O,P R S T,N A B D],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k J F T,k J I O,k J J B,k F B L,k B F Q,k D G S,k D M F,k I K B,k D E B,k J I M,k B F T,k A J B,k B Q K,k D I A,k J I T,k D I D,k D D E,k A B M,k D R B,k G Q M,k G S I,k F A R,k F D A,k I I R,k E A D,k E Q R,k F A S,k F M L,k D F B,k E T O,k I G L,k J J D,k A I D,k E F Q,k E F R,k D F Q,k I J T,k I J M,k G S O,k I Q Q,k D I I]),
  ([P L M Q,P E L M,N B D F,N A B D,P I L M,P F K O],[k A A A,k A A B,k A A K,k J A J,k E M F,k G D F]), ([P M Q R,P D I L,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A Q,k B F K,k E S Q,k E T M,k F F I,k G J B,k D R I,k B M B,k G A K]),
  ([P I L M,N B D F,N A B D,P L M Q,P F K O,P E I L],[k J J F,k A S B,k A S A]), ([P E L M,N D E I,P D F G,P L M O,P J K R,P R S T,P D I L,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k E M E,k I K B,k F F I,k G D F,k D R I,k B M B,k F S B,k E R G,k I B M,k I B S,k G B R,k E A L,k D M G,k I M J]),
  ([P B D I,P D F K,P R S T,P F K O,P E L Q,N E L M,N D E I,P D F G,P J K R,P J K S,P L M Q],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k F B T,k G F J,k I K B,k D R I,k J I R,k F S B,k I O F,k E R G,k I B M,k B O S,k G B R,k D M G,k I M J,k B B Q,k E A L,k G D L,k G D T,k I B Q,k F J T,k G F Q,k E F G,k G B D]), ([P E I Q,P G K O,P R S T,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J F T,k J J E,k B F K,k F B L,k D R D,k I K B,k F F I,k B L I,k D E B,k B L L,k B L O,k I M T,k D R I,k A R L,k B K Q,k D Q L,k I R A,k A S I,k E L S,k B K R,k G F J,k D S A,k D S B,k J J G,k E A D,k J J I,k D Q T,k J J J,k J J K,k B M B,k A K A,k G D F,k G O O,k E M G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P F G J,N F G K,N E F K,N D I J,P A E I,P D I L,P R S T,P B D F,P D F G],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A K R,k E M M,k F O F,k A T R,k B F Q,k F F I,k E O G,k D S L,k B F T,k D R I,k G B Q,k D K J,k E F G,k F K D,k A B O,k F G S,k B O K,k B Q T,k E J Q]), ([P D F G,N M R S,P J M Q,N E I Q,P B D F,P D I L,P R S T,P G K R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A E R,k E M R,k B L E,k D A R,k D M F,k I K B,k F F I,k E A E,k A F B,k B A E,k D R I,k E O O,k E O Q,k A O B,k A S J,k E O T,k B R G,k I M T,k D Q L,k G M Q,k J J M,k D J Q,k J F E,k E J Q,k D Q B,k D B O,k G L J]),
  ([N D E F,N D F G,N I L M,N I Q R,N E I Q,P G K O,P F G Q,P B D F,P D I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D A B,k D E E,k B F K,k I M G,k I M T,k A E D,k A I E,k B G B,k I K F,k E A O,k B G A,k D F F,k E O A,k E O R,k I F F,k D B J,k G R D,k G T O,k I M A,k D F L]), ([P E F J,P A E F,P D I L,P R S T,N D I J,P D E F],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k F G S,k E K D,k F O D,k B F Q,k F F I,k D Q D,k D R I,k G B Q,k F K D,k E F G]),
  ([N A B Q,N J M O,N F I J,N E G K,P F G J,P J M Q,P A E I,N F G K,P D I L,P B F Q,P A D F,P F L Q],[k A A A,k A A I,k A A L,k A A Q,k D O L,k A B G,k F K B,k B F Q,k B G E,k B O A,k A L G,k B F T,k B G A,k E R I,k F K D,k D K S,k A B O,k G B S,k B O O]), ([N A D E,N J M O,N M R S,N I Q R,P J M Q,N B I J,N E J K,N E G K],[k A A I,k A A K,k A A M,k B Q A,k B O O,k D K O,k E L T,k F O E,k E K L,k D L R,k D L A,k I K M]),
  ([N F G K,N M R S,N I L M,P R S T,P G K O,P J M Q,P D I L,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J J L,k B F K,k I M G,k D G R,k D M E,k I K B,k F F I,k B L I,k A M R,k B G B,k A T S,k B A E,k D R I,k G G G,k F F F,k B A L,k A O B,k A S J,k A E F,k A M A,k E T J,k B R G,k G M T,k G O B,k E O O,k F S L,k E T B,k I M T,k E R S,k D Q L,k I R A,k G M Q,k D L D,k D L M,k I T K,k J J O,k A L A,k B Q E,k D F B,k D F D,k D F K,k A K S,k I K E,k J J Q,k B L S,k E A L,k J D M,k A B K,k I J B,k J J R,k D K K,k D K L,k B B L,k E K E,k J J S,k E F G,k G B B,k G B O,k J J T,k J F L,k G L D,k D I F,k D S J,k F O A,k G B M,k I G R,k B O D,k E E L]), ([P A D E,P F G K,P G K O,N A B D,N M R S,P R S T,N I L M,P D I L,N D F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J J L,k B L L,k J F L,k B F K,k I F F,k B F Q,k I M G,k A L T,k F F I,k G R K,k A M R,k B A O,k B F T,k I K F,k D R I,k A M I,k G G G,k E O G,k G R G,k B D Q,k B D L,k A O B,k A S J,k A B Q,k A O L,k D S L,k D S J,k E T J,k G M T,k F K D,k F L F,k J A T,k B I O,k I A B,k E F G,k E I T,k A J K,k D D G,k I I R,k A J J,k I K E,k B L S,k J D M,k F O A,k D E L,k D G D,k E E L,k G B M,k F G J]),
  ([P D I L,N I L M,N A B D,P R S T,P G K O,P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J J L,k B F K,k I M G,k I K B,k B J A,k F F I,k B L I,k A M R,k I M K,k D R I,k G G G,k A O B,k A S J,k A E F,k E T J,k G M T,k G O B,k A F J,k F S L,k J I R,k I M T,k E Q J,k E R S,k J K A,k I R A,k A O O,k B A F,k I F F,k D L D,k D L M,k I T K,k G K I,k I I R,k E O A,k J K B,k B O O,k B Q A,k A E B,k G B S,k E L T,k D K R,k D L R,k E O L,k I I L,k J I M]), ([N A D E,N G I Q,N I L M,P R S T,P G J M,N J M O,P J M Q,N E J K],[k A A G,k A A K,k A A M,k B J M,k B Q A,k D R B,k I K I,k E L T,k E M A,k J I T,k A T G,k D L R,k B Q D,k I K M,k F Q Q,k E S L,k A G R]),
  ([N E G J,N J M O,N A B D,P R S T,N I L M,N D I O,P G K O,P J M Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D L A,k D Q R,k B I J,k I M G,k B D E,k D K M,k D M E,k D R A,k D R B,k I K B,k B E E,k I K I,k B F R,k I K F,k B D D,k J K D,k J I T,k A Q T,k B T L,k D D E,k B D R,k B D O,k G E K,k A Q R,k A E A,k E K L,k E K O,k E K T,k J K E,k I M F,k F G A,k J F L,k E T A,k G D A,k D J Q,k B A E,k E F I,k D B O,k G L F,k G M K,k D Q B,k B B O,k I K M,k D D B,k E F D,k A G R,k F S R,k F T G,k G A A,k G T D,k F O O,k D G Q,k D E Q,k F Q R,k G T E,k B L O,k D Q J,k G E F]), ([P D F G,N M R S,P R S T,P F G J,N A B D,P G K O,N G M O,N D I L,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k J J L,k B E Q,k G E I,k B F K,k A T R,k D K M,k F F I,k D K A,k D O J,k B G B,k D J G,k E J Q,k G R B,k F F F,k A S J,k I L B,k D Q J,k G E J,k G L K,k B L O,k B O K,k F O F,k A G Q,k E E R,k E S L,k F G A,k G T T,k D D M]),
  ([N D E F,P B D F,P G K O,N E F G,P D E I],[k A A A,k A A B,k A A I,k A A Q,k D B J,k A I E,k B F K,k I F F,k B G B,k E O A,k B G A]), ([P B I J,P F I L,P D E J,P A D E,P J K M,P R S T,P M O Q,P L M O,P J K R],[k A A A,k A A B,k A A G,k A A M,k A A Q,k G B O,k F Q E,k F F I,k E F G,k E R Q,k D R I,k I F D,k F K F,k F I G]),
  ([N B I J,P B F I,P A D E,P D E J,P D E F,P J M R,N I Q R,P R S T,N J M O,P B I L],[k A A E,k A A G,k A A K,k A A M,k A A Q,k F G K,k D B D,k F O D,k F F I,k F F E,k D K K,k D R I,k E A F,k I I A,k F J Q,k E F A,k E F K,k E F G,k D K D,k G B M,k E E L,k F G J]), ([P B I J,P D E J,P A D E,P D E F,P J K M,P R S T,P M O Q,P L M O,P J K R],[k A A A,k A A I,k J K J,k E E S,k D K E,k F F T])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N I Q R,P A D E,P D E F,P R S T,N J M O,P B D G,P G K O,N I L M,N M R S,N E I Q,P E G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k D T L,k B F K,k B F Q,k B I I,k I M G,k I M T,k I K B,k B L F,k F F I,k G R K,k B L I,k I O A,k B F T,k D T R,k D R I,k I R A,k B D O,k B D Q,k D S A,k D S J,k B E A,k I A B,k D E L,k J K L,k F G K,k F O E,k D D M,k G T T,k D I T,k F Q S,k F L D,k J K K,k E I T,k F M T,k I I R]), ([P A D E,P D E F,P R S T,N M R S,N I L M,P B D G,P E G J,N J M O,P G K O,N E I Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A Q,k J K M,k B F Q,k B I G,k F F I,k G R K,k E J M,k E S L,k F D L,k B F T,k D R I,k F L M,k F M B,k B D Q,k A G R,k B B A,k F I Q,k B E A,k F Q S,k D K D,k D D M,k D I T,k E F M,k G S Q,k I J L]),
  ([N M R S,P E G J,P R S T,N D I L,N I L M,N J M O,P G K O,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k D J D,k D J E,k J J L,k B F K,k A Q I,k G F L,k B I I,k B I J,k F F I,k B I R,k B J A,k G R K,k B G B,k B L S,k B E T,k D J G,k G R L,k B D Q,k D M J,k A S J,k D S J,k B E A,k D E A,k G L M,k B I L,k J K G,k A E S,k D F I,k G L I,k J K I,k J K O,k B O O,k F M M,k F O E,k G E G,k J A T,k E R J,k A G Q,k G B O,k D L F,k B Q E,k G B S,k E S L,k E F G,k I G T,k F K A]), ([N J M O,N I L M,N A B D,P G K O,P R S T,N D I L,P J M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k J J L,k D J D,k D J F,k B J M,k B J O,k B F K,k G D I,k D Q R,k A M T,k B I I,k F F I,k F E L,k J K F,k D J G,k G R K,k G R L,k G R M,k J K Q,k A S J,k D I B,k D M I,k B E A,k E S O,k F D O,k F F E,k I R I,k F R G,k I F D,k I L A,k I R Q,k D Q L,k G L I,k G F J,k D F I,k B L O,k F O F]),
  ([P M R S,P J M R,P R S T,N K R S],[k A A A,k F F E,k B K K,k B F M,k I Q J]), ([P E G J,P B D F,N G I Q,P R S T,N F G M,P B D J,N B I J,N E G K,N E I Q],[k A A A,k A A I,k A A K,k A A L,k A A M,k A A Q,k F O E,k B F Q,k G R K,k D D G,k B F T,k I K E,k D I D,k D M J,k J B I,k F O F,k D F I]),
  ([P B D F,P A D E,N I L M,N D E F,P R S T,P J M R,N G I Q,N F G M,P B D J,N B I J,N E G K,N E I Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J K T,k D K M,k D M E,k I K B,k F F I,k J F L,k D D E,k D K Q,k D R I,k A E R,k E M L,k F O F,k F G A,k B F M,k I M J,k I M F,k J F E,k F F E,k E A L,k E F D,k A G R,k F S R,k F S T,k F Q R,k I G Q,k D G Q,k D D B,k G T D]), ([P A D E,N D E F,P G K O,N I L M,N A B D,P R S T,P J M R,P B D J,N B I J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k J J L,k B F K,k I M G,k D K M,k D M E,k D R A,k I K B,k F F I,k I R L,k B G B,k I M K,k J K D,k D R I,k F F F,k A S J,k D E A,k G M T,k A I J,k G R F,k I F F,k I F I,k D B J,k D B O,k G L I,k G R A,k G M O,k J L A,k D Q D,k B L O,k B L Q,k B I O,k G E J,k G F J,k G F K,k F E K,k D Q L,k D Q M,k J K S,k I K Q,k I L D,k D Q J,k E J M,k G R B,k D M G,k D M I,k F E E,k F M A,k G R K,k F J D,k D D E,k D E Q,k E G A,k F L O,k I M F,k G T E]),
  ([N D E F,N B I J,P R S T,N I L M,P G K O,N A B D,P B D J,P J M O],[k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J J L,k D K M,k D M E,k F F I,k D R I,k A S J,k D E A,k G M T,k A I J,k G R F,k I F F,k I F I,k D B J,k D B O,k G R A,k G M O,k D Q D,k B J Q,k J L B,k B O K,k B O L,k B O O,k G M Q,k G M R,k E K O,k D Q L,k D Q O,k I M F,k I K Q,k E S L,k A G R,k F S R,k F Q Q,k G T F,k B Q D]), ([N E G J,P F G J,P J M O,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B F Q,k D K O,k I K B,k B F T,k D D E,k D K Q,k D K S,k F M M,k I M J,k I F T,k J D M,k E R O]),
  ([N B I J,P B D G,P R S T,P G K O,N I L M,P J M O,P B D J,N G I M,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J J L,k J L D,k B F K,k I M G,k D M E,k I K B,k F F I,k A D T,k F O D,k B G B,k I M K,k E J Q,k D R I,k F F F,k D J Q,k A S J,k D K L,k J L E,k B T T,k G M T,k B A I,k B B L,k F O E,k G M S,k G R K,k F D D,k B O O,k D D G,k D S L,k D I B,k D D Q,k B B T,k I K E,k B J Q,k A Q O,k B F L,k J D M,k J B I,k J K T,k F F E,k E J M,k F D L,k D D M,k J D B,k F L M,k B A S,k D I T,k D K D,k G S Q,k E F M,k I J L]), ([N I L M,P L M Q,P G K O,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A Q,k J F A,k J J L,k J K D,k B F K,k B D B,k D K M,k B J A,k F F I,k I R L,k G F L,k G F O,k B G B,k J K R,k D J G,k B L S,k B M E,k A S J,k J L F,k G M T,k A G Q,k E E R,k E S D,k E S L,k D M B,k J D M,k G F G,k G O D,k I K E,k B Q B,k D D G,k F G A]),
  ([N G J L,N I Q R,N E I Q,P R S T,P L M Q,P B D F,P G K O,P I L M,P B D G],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k B G R,k G R S,k B F K,k B G L,k B G O,k B F Q,k B D E,k B G Q,k G M T,k D S D,k B F T,k B D G,k A S K,k E J F,k E S F,k F D F,k F E O,k D I D,k D K S,k D M J,k F O A,k F O E,k F O F,k E R K,k J F D,k B O O,k D F I,k D F Q,k I F F,k E O E,k I G G,k D K J,k F I O,k D B J,k G R E,k G T O,k I M D,k D F L]), ([P G J L,P I L M,P G K O,N E I Q,P L M Q],[k A A I,k A A K,k A A L,k A A M,k A A Q,k G R S,k B G O,k D K O,k D M F,k I K B,k G R K,k G O B,k D D E,k E K L,k F M M,k I K L,k E R K,k D L O,k D O T,k D K E,k I F F,k I F I,k E L S,k G R G,k J A M,k B Q A,k D B O,k D J Q,k E F I]),
  ([P L M Q,P G K O,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J J L,k J L G,k B F K,k B F Q,k B D E,k B G L,k B G O,k G R S,k J L J,k B G B,k B F T,k B D G,k D A A,k G M T,k D S D,k F F F,k D K S,k D M J,k A E D,k E J F,k E S F,k E T E,k F D F,k F E O,k G S B,k J E I,k E O Q,k F O E,k D E J,k D Q L,k G F L,k B O O,k F M T,k J A J,k B L S,k F G K,k F I G,k E R K,k F O F,k J L I,k I F F,k D F I,k E F D,k E I R,k F S S,k I G G,k D K J,k F I O,k D B J,k G R E,k I A G,k I M D,k D F L]), ([P I Q R,P G K O,P B D F,P D E I,N B I J,N I M Q,N A I J,N D F K,P B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B F K,k E S L,k F D L,k I O L,k I O R,k B F Q,k D G S,k F F I,k B G B,k E L F,k E L K,k B F T,k E O K,k D R I,k F F F,k G M T,k G Q J,k I K J,k B B A,k D E J,k D K S,k D M J,k D F Q,k I F F,k F S S,k F O E,k E O D,k I A K,k B O O,k I F S,k B E I,k D K J,k I S K,k F I O,k D B J])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P E F G,N D F G,P R S T,N G J Q,N E I Q,N I Q R,N I M Q,P F G J,N B I J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A Q,k D E E,k G T O,k B F K,k A T R,k E J R,k B D E,k B Q G,k D F L,k B A B,k B D D,k A B L,k B D I,k D F G,k D F K,k G R D,k G Q G,k I M A,k E G D,k I O M]), ([P F G J,N I M Q,P G K O,P B D F,P R S T,N E I Q,N I Q R,N B M Q,P B D G,N F M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D E E,k B F K,k B F Q,k F F I,k I G L,k G A Q,k I G O,k B F T,k D R I,k F O F,k D I D,k D K S,k A S J,k F O A,k G A J,k F O E,k G M T,k G A M,k J L M,k B O O,k D K E,k J K I,k E F J,k F O D,k I F S,k D K J]),
  ([P G K O,N A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k J F A,k J J L,k J L K,k B F Q,k D M F,k I K B,k B I G,k F F I,k I R L,k E A D,k B F T,k D R I,k E J O,k E S Q,k E T M,k F D R,k F F G,k J J G,k A S J,k F M K,k G A O,k G J A,k I M L,k D E B,k J E Q,k D Q K,k G F J,k B L O,k J L L,k J L O,k D F B,k D M J,k E M J,k I K J]), ([N F G J,N D J L,P R S T,N G K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B F K,k I M I,k B D K,k B F Q,k D K O,k D M F,k I K B,k B L F,k D T E,k F F I,k A M R,k B G B,k B E M,k B R Q,k B F T,k D M G,k D T D,k I M T,k D R I,k A M T,k F F F,k D M J,k I M J,k I M L,k E I L,k E J M,k E S L,k F B L,k A M S,k D M Q,k A M F,k I R O,k F F G,k G A A,k A S J,k G R K,k B D R,k A M O,k E A D,k B O E,k F O O,k D E B,k D D E,k A M M,k I K L,k F L L,k D E Q,k I T J,k E K O,k F S R,k D J I,k D J J,k B M I,k I M F,k B F F,k I R I,k G T E,k F Q O,k D J M]),
  ([P B D F,P E F G,N A I Q,N J Q R,N B I Q,N E J K,N K R S,N E I S,N A B D,N F G O,N G K O,P D F J,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A Q,k A R I,k B F K,k D Q S,k B F Q,k A R J,k F M D,k G A D,k B G A,k B F T,k F M R,k F I R,k F O F,k F T Q,k A L F,k B Q F,k D F E,k A L E,k A B J,k G K R,k I D F,k B M A,k D I J,k D S M,k B F D,k F O L,k B I S,k D F L,k F T R,k I A G,k D E I,k F L Q]), ([N D E J,N G K M,N E J K,P D F G],[k A A A,k A A I,k D E F,k G B T,k I M J,k D M T]),
  ([N I L M,P B D G,P R S T,N K R S,P E G M,P E G K,N B I Q,N E J K,P D F G,N E I L],[k A A A,k A A B,k A A G,k A A K,k A A Q,k D L I,k G L M,k B F K,k F F I,k J L T,k B G B,k D L K,k F S S,k F F F,k A G R,k I A L,k I A M,k F Q S,k D I O,k D I T,k F Q I,k I R I,k D S Q,k F E B]), ([N L M O,P E F G,P E G K,N J Q R,N K R S,N E I Q,P L M Q,N B I Q,N D J L],[k A A A,k A A E,k A A I,k A A K,k A A L,k D J I,k D S M,k B F Q,k G S B,k B F T,k G K S,k D E J,k D O D,k F S S,k I A L]),
  ([P E F G,N A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L Q,k B F K,k B F Q,k D K O,k D M F,k B L F,k F F I,k D T E,k B G B,k B F T,k A O K,k E J Q,k D T D,k D R I,k B I Q,k E S E,k E T D,k I M T,k F F F,k I M L,k F E K,k B M B,k E J M,k E S L,k E T J,k F A G,k F B L,k I Q I,k F F G,k A G R,k F T I,k G I Q,k I G F,k A S J,k G S A,k E A D,k F R K,k B M E,k D B O,k D E B,k G M M,k F T J,k G R G,k E L O,k D O K,k J L R,k D G B,k A O M,k G R B,k J L S,k F O E,k B L L,k B L Q,k D D I,k G F K,k J M B,k D Q O,k B G O,k I L E,k G L M,k D D M,k J L T,k J M A,k F S S,k B M A,k I A O,k A J R]), ([P E F J,P L M R,P R S T,P B D F,N D F M,P M O R,P K O R,P D E J,N B I J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A I M,k B F K,k F O D,k B I Q,k I M Q,k I M T,k F F I,k B G B,k F E K,k E J M,k E S L,k B G S,k F F F,k F S S,k F T B,k A D Q,k I I F,k I I G,k D B S,k B Q J,k D D B,k I A I,k I A J,k D G K,k D G Q,k F J F,k I R I,k D Q F,k F E B]),
  ([N I L M,P M O R,N F J K,P B D F,P R S T,P K O R,P D E J,N B I J,P B D K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k J F A,k B F K,k I M G,k I M Q,k I M T,k D R B,k F F I,k I R L,k B G B,k F E M,k E J M,k E S L,k F D L,k B G S,k B L B,k F F F,k F S S,k A G R,k B B A,k I A R,k F Q Q,k F Q R,k F Q T,k D K D,k B Q D,k J M E,k A I Q,k A Q F,k D K G,k D K I,k E F M,k F E E,k F L T,k I J K,k I J L,k F J B,k I R I,k D E Q,k D J M,k G T B]), ([N L M O,N E J Q,P K O R,N B I J,P B D F,N B I Q,N J Q R,N K R S,P L M Q,N F I Q,N D J L],[k A A A,k A A E,k A A I,k A A K,k A A L,k D J I,k D Q E,k B F Q,k G A E,k I G G,k B F T,k F Q J,k D G B,k D K J,k D G K,k F T B,k F O D,k I A I,k I I F,k D B S]),
  ([P D E J,N A B D,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J L Q,k J M D,k B F K,k A E I,k B F Q,k I K B,k B L F,k F F I,k D T E,k B G B,k B F T,k D J Q,k D T D,k D R I,k B I Q,k E S E,k F D E,k I M T,k F F F,k I M L,k F E K,k F M T,k E S L,k F D L,k F F G,k A G R,k F S S,k F T J,k F T S,k I F T,k I G F,k E A D,k F R K,k I A Q,k D K S,k A K K,k F O E,k B M I,k A I A,k B L L,k J M G,k B G O,k F Q T,k J M F,k D J L,k D T I,k I M J,k I F G,k D K G,k D B K,k F O D]), ([P D E F,N G K M,P L M R,P R S T,P E K M,N B I Q,P E F I,N B I J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k E K B,k F O D,k F S Q,k B F Q,k I J L,k B F T,k G T B,k D K J,k D T A,k I J K,k I R I]),
  ([N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J L Q,k J M D,k J M I,k B F K,k B F Q,k I K B,k B L F,k F F I,k D T E,k D J T,k B G B,k B F T,k D J Q,k D T D,k D R I,k E S E,k I M T,k F F F,k D E J,k I M L,k E J M,k E S L,k F B L,k F D L,k F L S,k F M E,k F T R,k A S J,k A S K,k G S A,k B B A,k G O S,k I F T,k I G F,k A D L,k J E J,k B R K,k G B T,k D S D,k D S E,k I M J,k B L L,k B G O,k B R M,k F O K,k I E T,k D G G,k J M J,k G L K,k D B O,k D B S,k G R G,k I I F,k D G A,k F T B]), ([N F J L,N B E F,N B I Q,P B D F,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k B F K,k B L K,k B F Q,k B D E,k D M F,k I K B,k F F I,k I R L,k A A S,k B A O,k B G B,k B L J,k B F T,k D R Q,k E D F,k D R I,k D F Q,k D G B,k B G G,k D F B,k F G B,k E D J,k F I K,k E I D,k A D O,k E J D,k E J J,k E J K,k F M R,k E J M,k D T B,k I J D,k E E E,k I F F,k B E J,k D E B,k B T G,k D F L,k E B J,k G T O])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F I L,P J M R,N D F J,N I Q R,N B I Q,P B D F],[k A A A,k A A I,k A A L,k D F Q,k I F I,k F T A,k D F T,k I I A,k I M J,k D G D,k J D M]), ([N J M O,P J M R,N F Q R,N F I J,P B D F,P F I L,P R S T,P E F J,N D F J],[k A A G,k A A M,k A A Q,k J M K,k D G D,k F F I,k I B G,k D R I,k E I K,k F K G,k F K S,k G J T,k F I F,k B T E]),
  ([P E F G,P E F J,P R S T,N B F J,N I Q R,N F Q R,P B D F,N D F J,N B I Q,N J L M,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M D,k D A O,k I M T,k D K O,k D M F,k I K B,k F F I,k B L I,k A B A,k B B M,k F A K,k D T E,k A O K,k E D F,k D R I,k I R A,k B B L,k E T T,k D F B,k A G R,k E T O,k E T Q,k F R O,k D I B,k D S E,k D B B,k I R I,k D S J,k J M M,k B A S,k E E L,k J M O,k A G J,k F O A,k J D M,k I K E,k B S Q,k G J R,k A E T,k A F A]), ([P K M O,P G K O,N D I J,P R S T,P E F J,P J K R,N B G K,N B D G,N B F J],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A Q,k I M J,k I K B,k I K E,k F F I,k D A M,k D A S,k B O F,k B S Q,k D R I,k I B F,k F G R,k G F L,k E I K,k F K Q]),
  ([P E F J,P B D F,P R S T,N D E F,N B I Q,P E J Q,P E J L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k A Q E,k A Q B,k D M F,k I K B,k A T D,k F B Q,k F T R,k B L I,k I R L,k A B A,k F A R,k E D F,k E B R,k D R I,k A F O,k D F B,k G D F,k A G R,k J M L,k J E B,k F R Q,k B B M,k E D I,k E E M,k E I B,k G R G,k G S G,k B B L,k F B L,k F D A,k E D K,k I M T,k E A D,k D T E,k I R A,k B J A,k F A I,k F R O,k D B G,k J M Q,k I I R,k B Q T,k F F Q,k J J D,k I F F,k B S O,k J M R,k D B E,k D B F,k E A J,k J D M,k I R I,k F A O,k J M O,k G E E,k D S J]), ([N I L M,N J M R,P F I L,N D F L,N D E F,P M O R,P R S T,N E F G,N L Q T],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A Q,k B J S,k J M K,k I M G,k D R A,k D R B,k D R K,k I K B,k B I I,k B J A,k I R I,k D J K,k D S J,k I Q K,k G G F,k B K L,k F A R,k D S A,k I J B,k I I R,k G E E,k D B M,k B S O,k E G T,k F F Q]),
  ([P A E I,P I L M,P E I L,P R S T],[k A A E,k A A G,k A A M,k A A Q,k E I E,k F F I,k E A D,k D R I,k E J O,k F M J]), ([P I L M,P J K R,P R S T,P E I L,N D E F,N E F G,P G K O,P E J L,P F G J,P E I Q],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k J M K,k J O A,k D G S,k I K B,k F G D,k B S O,k J E R,k E A D,k G Q R,k J J D,k F A R,k I I R]),
  ([P F Q R,P E I L,N D E F,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A Q,k J M K,k B F K,k E I T,k F A R,k B F Q,k F F I,k G G E,k G Q Q,k B F T,k D R I,k B T D,k F L G,k F I D]), ([N K M O,P B D F,N B I Q,N B D J,P F I L,N D F L,N D E F,N I L M,P R S T,N E F G],[k A A A,k A A G,k A A L,k A A O,k A A Q,k A L J,k J M K,k D B I,k B I K,k E A L,k F F I,k A I E,k J E B,k B F M,k D G M,k D E A,k J M T,k B A S,k J O D,k A G J,k F D L,k I O D,k B T E,k G J T,k A E T,k A F A]),
  ([P B D F,P E J L,N D E F,P R S T,N B I Q,P E J Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k J M S,k D K O,k D M F,k I K B,k F B Q,k B L I,k D B O,k D B Q,k E B F,k E D F,k D R I,k I F I,k B B L,k D D E,k D F B,k A G R,k B B A,k E D G,k E D K,k A O L,k F R Q,k F D L,k A I E,k I M T,k D E B,k D E E,k D T E,k I R A,k J O D,k F R O,k D B G,k I I R,k J O B,k D B M,k E G T,k F I A,k J O E,k I K E,k I M J,k B O F,k D A S,k F I B]), ([N J K M,P F G K,N B I Q,N B D F,P R S T,N F Q R,N D E J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k D E F,k B F Q,k D R D,k I K B,k F F I,k G O B,k B J F,k D A S,k D R I,k G A B,k A S J,k D S L,k A G D,k F B L,k I I S,k I M T,k B S K,k D T E,k I F F,k G G R,k A E L,k A E M]),
  ([P F I L,P D F I,N B I Q],[k A A A,k A A B,k A A K,k A A Q,k A L J,k B F K,k A L I,k B G B,k B G A,k A O B,k G G R,k A F I,k A E M]), ([N E F G,N I L M,P R S T,N B I Q,N F Q R,N D E J,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J M K,k D B I,k D B J,k B F K,k B F Q,k I M G,k D R A,k D R B,k J E B,k B G B,k B F T,k F F K,k I R I,k F F F,k D E J,k D E O,k A T D,k J O F,k J O G,k I M J,k E A L,k I J B,k I F D,k B S K,k J O I,k I E T,k D S T,k D T A,k I M S,k E J M,k F B L,k F L J,k F L S,k A S G,k G R T,k D E A,k F J A,k E B L,k B T F,k I E B,k G J M]),
  ([N E I L,P M O R,P R S T,P E F G,P E J L,N I L M],[k A A G,k A A K,k A A Q,k J M K,k A R K,k D E A,k D L I,k G L I,k G L Q,k A T E,k A A S,k G Q F,k E B J,k E B L,k I T J,k F B R,k E E G,k I E A,k I E B,k D A T,k D I B,k D M I,k I R I,k A F S,k G R B,k D O J,k I L E,k B T M,k G T T,k E J M,k A D O,k F L J,k F I L,k G J J,k B S S]), ([N D I Q,P D G M,P D F G,N I L M,N M R S,N I Q R],[k A A A,k A A B,k A A Q,k G K B,k B F K,k D O J,k B G B,k G E I,k B G A,k A O B])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D E Q,N M R S,N F G K,N I L M,P D F G,N D I J,N I Q R,P R S T,N D E I,N J M O,P M O R,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k D J B,k I M T,k D G R,k D M E,k I K B,k F F I,k G G S,k B L I,k B F R,k G G M,k B A E,k D R I,k I R A,k B B I,k D A O,k I K S,k D O S,k D Q B,k I K M,k D M L,k G B R,k E I D,k I B M,k F G D,k E I K,k B S S,k J O L,k F K I,k B S T,k F M Q,k F K Q,k B O A,k F G Q]), ([P D E Q,N B E Q],[k A A K,k A E L,k A E M]),
  ([N K M O,N I L M,P R S T,N B D F,N B I Q,P E F G,P E J L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J M K,k B I K,k D K M,k D R B,k E A L,k A T E,k B F M,k A O K,k J O K,k A T D,k E T T,k E B G,k A S G,k E B R,k B S K,k A G D,k F B L,k G D F,k J O I,k J O O,k I M T,k I O D,k I F A,k D T E,k B S L,k I F F,k B S I,k J O M,k I R I,k J I T,k J E B,k D M L]), ([N I L M,N F Q R,P R S T,N B I Q,N D E J,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J F A,k J M K,k J O J,k B F K,k B F Q,k D K M,k I K B,k F F I,k I R L,k A A S,k B G B,k B F T,k A O K,k D R I,k F F F,k D E J,k E T T,k A G R,k D E O,k E E G,k F R K,k A T D,k J O F,k G G A,k E B R,k B S K,k J O Q,k J O I,k I K E,k I M J,k I F J,k D A D,k D M G,k J O G,k B S M,k G O B,k B S I,k D A J,k A K B,k F M Q,k G B R,k E D O,k F B D,k G F J,k D Q K]),
  ([P I Q R,P J L M,P E J L,P R S T],[k A A G,k A A I,k A A K,k A A Q,k J M K,k F B L,k A T E,k J E J,k A T D,k E B I,k A S G,k D E B]), ([N E I Q,P J L M,P E J L,P R S T],[k A A K,k J E J,k J M K,k J O S,k E B I,k D E E]),
  ([N D E Q,N F I L,P R S T,P I L M,N B I Q,N B D F,P E J L],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A M,k A A O,k A A Q,k J M K,k B F K,k B G O,k B F Q,k I F I,k D G S,k I K B,k B F T,k B S L,k G G S,k D O T,k J O S,k J O T,k I M T,k A K F,k D T E,k D E B,k I F F,k J O A,k B S I,k F G D,k B S O,k G G T,k D M J,k G B R,k J E R,k F B F,k E A D]), ([N E I Q,N L M O,P E J L,P R S T],[k A A Q,k J M K,k J O T,k D J I,k D S D,k G G G,k I T J]),
  ([N F Q R,N D E J,N B I Q,P R S T,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J E T,k J O R,k B F K,k B F Q,k F F I,k B L I,k B G O,k B G B,k B F T,k D R I,k F F F,k D E J,k A G R,k D E O,k J Q B,k F R Q,k J O F,k A G D,k F B L,k J O O,k I M T,k J Q A,k I R A,k G G R,k D B G,k B S K,k I I R]), ([N D E J,N D E F,P R S T,N B I Q],[k A A G,k A A I,k A A K,k J M K,k J Q D,k I J L,k J O D,k D E B,k A I E,k E B L,k G K M,k A Q A]),
  ([N D E F,N B I Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k J Q E,k B F K,k B L K,k B F Q,k B D E,k D K O,k B I G,k I R L,k A E I,k A I Q,k E B M,k E B O,k F I J,k B G B,k B L J,k D R Q,k E B F,k E D Q,k A R L,k G S D,k E J D,k E J G,k F L I,k F M B,k F M K,k A R R,k E J J,k B G G,k A J E,k A J I,k B A O,k D Q K,k D T B,k E J B,k E J M,k E J O,k E J K,k I D A,k G M Q,k I F F,k D D Q,k E A D,k B E J,k D B R,k D B J,k A Q O,k E J F,k D D R,k I F J,k D J J,k G L R,k G A R,k J B I,k I R I,k B T M,k D O J,k G T T]), ([N E I Q,N L Q T,P R S T,N G J L,N I Q R,N B F I,P G K R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k J M K,k D E E,k D A L,k G T S,k B F Q,k D K O,k E B I,k F G F,k A O T,k B F T,k E B F,k A D M,k E I O,k D D G,k E I T,k F M T,k I K E,k D E J,k J D M,k J E J,k D E L,k B D O,k D S E,k G T A,k I R I,k D S J]),
  ([N B I Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k J Q F,k B F Q,k D K O,k I K B,k F F I,k B L I,k E A R,k E A S,k E A T,k E B B,k E B E,k F F L,k B F T,k E B F,k D R I,k D J Q,k D K E,k G K Q,k I D T,k D D E,k A G R,k J E B,k B B A,k E E L,k G Q M,k F D L,k D B A,k D I D,k I M T,k D T E,k I R A,k F R O,k D B B,k J Q G,k A G D,k A R Q,k E B J,k A G E,k J O O,k A G G,k D E B,k F M S,k G J I,k D A F,k B S Q,k J E R,k I K E,k E A D,k J D M,k B J A,k G Q R,k D A G,k F S I,k D B F,k I R I,k D S J,k G J L,k G T A,k B T E,k E I T,k F I D,k F L G]), ([P D E F,P J M R,N J M O,P E I L,P R S T,P E J M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k J M K,k F F I,k E A T,k E B B,k E B E,k D R I,k G K Q,k G T A,k I D T,k E I T,k F L A,k F L G,k G J L,k F I D,k B T E]),
  ([N D E Q,P J M R,P R S T,N F Q R,N J M O,N A E F,N F I J,P F I L],[k A A G,k A A M,k A A Q,k J M K,k B A M,k F F I,k G G S,k D R I,k G G R,k B S K,k J M O,k F I A,k B T E,k G J L,k G J T,k E I K,k F K G]), ([N G J L,P F I L,N D E L,P R S T,N J M O,P E I L,P E J M,N J L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k J M K,k B D O,k D M I,k D S E,k B F K,k F F I,k B E B,k J E B,k B A O,k D R I,k D S L,k I R I,k B I O,k D S J,k J Q J,k J O D,k I I R,k D B M,k E G T,k J Q K,k E D A,k E D D,k I B B,k D R L,k I E M,k G J F,k B T E,k E D Q,k F I A,k A L Q,k I B A,k A L R,k D G D])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P B D J,N E Q R,N J M O,P G J L,N M R S,P A B D,P J M Q],[k A A I,k A A L,k A A M,k A A Q,k I T J,k E D R,k D G S,k I K B,k E D Q,k D J K,k A J B,k A M F,k D D E,k A M G,k I B K,k D I F]), ([P D E Q,N M R S,N D E L,N J M O,P G J L,P J M Q,P R S T,P E J R,P F I L,P L M O,P M O R],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k J M K,k E S T,k B I I,k A T T,k D K O,k I K B,k B D S,k I K G,k E D D,k F L A,k I B S,k J Q M,k E B F,k B D R,k E I T,k B T E,k D D E,k I J B,k G Q M,k I F D,k E B B,k D B M,k E G T,k I B B,k D R L,k I E M,k G J F,k D S J,k G E A,k B S O,k E D M,k F F Q,k A L B,k E T O,k A L D,k D F B]),
  ([P F I L,N J M O,N D E L,P R S T,P M O R,P E J M,N D E M,P E I L,N J L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k J Q I,k J Q L,k A Q K,k A T T,k I K B,k B I T,k B J B,k B L I,k E S L,k B D S,k I K G,k I R O,k A J M,k I M T,k B D R,k D D E,k I R A,k G Q M,k D S A,k E B B,k F A R,k I I R,k D B M,k E G T,k F A B,k D Q T,k D R B,k I R I,k D E T,k A T J,k J Q O,k G G O,k G G T,k D F B,k B S O,k E T O,k F F Q]), ([P G J L,N D E Q,N D E I,N F G K,N J M O,N D I J,P R S T,P M O R,P L M Q,N F J K,P E F I],[k A A G,k A A I,k A A L,k A A M,k A A Q,k I R O,k J M K,k J Q I,k J A M,k D E B,k D A R,k D G S,k D M F,k I K B,k G G T,k I K G,k E S L,k D F B,k B S O,k E D F,k A F B,k F G D,k B S L,k E D O,k E I E,k D J F,k J O M,k I R I]),
  ([P B D G,P D G J,N B E I,P A B D],[k A A A,k A A B,k A A D,k F M S,k A L S,k E I D,k F G D]), ([P A E I,P J M R,P E F J,N J M O,N F G K,P R S T,P F G J,P E I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A Q,k J M K,k A D K,k E I D,k F F I,k A A S,k E B J,k E I K,k D R I,k D E B,k G B R,k I B G,k E E E,k B S I,k D G D,k F M R]),
  ([N D E Q,N J M O,P R S T,P M O R,P E I Q,N J L M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k J M K,k A K F,k B F K,k F B L,k B I T,k B J B,k F F I,k D E B,k B G B,k G I A,k I M T,k D R I,k A R R,k A J T,k D T E,k A S I,k A T I,k D E L,k A K L,k A K M,k J Q Q,k A O R,k D F Q,k D K E,k I F F,k I F I,k A I S,k J Q R,k D B O,k B D O,k D M I,k D S D,k D S E,k J E B,k B G O,k I R I,k D S J,k J Q T,k F G B,k B S I,k B S L,k J O M]), ([P F G J,N J M O,P D F I,N E I J,N L Q T,P R S T,N F G K,N J L M,N D E I],[k A A I,k A A M,k A A Q,k J M K,k B A D,k A I D,k A I G,k G B R,k D E B,k D R K,k B I T,k D B J,k D B O,k J A M,k B S I,k A S J,k E T Q,k D S E,k F G B,k I R I,k J Q T,k D S J]),
  ([N M R S,N E Q R,P M O R,N D E L,P D F J,P E I L,N J M R],[k A A E,k A A M,k D Q B,k E A F,k G D S,k I B O,k I B S,k D Q T]), ([N K M O,N J L M,P R S T,P E I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J E F,k J M K,k B F K,k F B L,k D K O,k D M F,k I K B,k E A L,k B I T,k B J B,k F F I,k B L I,k E B J,k B G B,k I M T,k J D M,k E B F,k D R I,k D E B,k A R R,k D Q L,k D T E,k I R A,k J R A,k D D E,k A S I,k A T I,k E B O,k D S A,k E D A,k E D D,k E B R,k E B T,k D E L,k I B M,k I E J,k J Q Q,k D F Q,k I F F,k I F I,k J R B,k D F B,k D M L,k E D F,k I B K,k B S L,k J R D,k I E O,k I R I,k D O Q,k E I E,k I E I,k J A I,k I Q Q,k G J G,k D M R]),
  ([N E Q R,P F I L,P E J K,P R S T,P E L R,P D J K],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J F A,k J M K,k G O B,k I B R,k B D E,k I K B,k B L I,k E B G,k D R Q,k I R A,k G E R,k D S A,k G J K,k E D D,k F L A,k I E M,k E I T,k D R L,k G S S,k I I R,k I B B,k E B B,k D B M]), ([P K M O,P E I L,P R S T,N D E L,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k J Q I,k G D F,k I M J,k I K B,k I K E,k F F I,k B L I,k A A S,k E S L,k D E F,k D G T,k D M G,k D R I,k I M T,k E E E,k D T E,k I R A,k J Q S,k J B D,k D S A,k B S Q,k B T A,k G F L,k G J E,k E D O,k F M Q,k D A J,k I F F,k J R F,k E D A,k E I K,k I D T,k G G R,k E B E,k J O D,k G J S,k I I R,k F K G,k B S K]),
  ([P E Q R,P E I Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k B F K,k E I K,k E S T,k F B L,k I D T,k I E D,k I E E,k B F Q,k D G S,k I K B,k B L I,k E B J,k A D K,k I M T,k E B E,k E B Q,k E B S,k B F O,k B F T,k D E B,k F G D,k D T E,k I R A,k D E J,k J O D,k J R G,k B S O,k D S A,k D D D,k B G I,k J R E,k G G T,k I I R,k B F L,k D M J,k B F R,k J E R,k E A D,k F B F,k J E S]), ([N D E Q,P E I Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A K F,k J F A,k J M K,k J R I,k B F K,k F B L,k B F Q,k D G S,k I K B,k F F I,k D E B,k B L I,k A A S,k G I A,k I M T,k B F T,k D R I,k A R L,k A J T,k D T E,k I R A,k A S I,k E E E,k D S A,k A K L,k I B M,k J R G,k B T O,k J R E,k B F R,k J O A,k F G D,k F I D,k B S O,k B T D,k G G T,k G I E,k D M J,k E A D,k J E R]),
  ([P E I Q,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J F A,k J M K,k J R I,k J R J,k B F K,k F B L,k B F Q,k D K O,k I K B,k F F I,k B L I,k A A S,k E B J,k F L A,k F M G,k B G B,k I M T,k B F T,k E B F,k D R I,k D E B,k E I T,k E J O,k A R R,k D T E,k I R A,k D D E,k A S I,k A R L,k E E E,k E A D,k E B O,k D S A,k E B R,k I B M,k I I R,k J R G,k B T O,k J R E,k B F R,k F A S,k G Q T,k D M J,k J E S]), ([P J L M,P L M Q,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k J M K,k J R K,k B F K,k B F Q,k G S B,k E J F,k B F T,k F I J,k D E J])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N J L M,P R S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J M K,k J Q I,k J R K,k D A R,k D K O,k I K B,k B I T,k F F I,k E S L,k A G L,k E B F,k D R I,k D A B,k D E E,k I M T,k E S A,k D D E,k A S J,k A E D,k I T J,k D Q L,k D T E,k D D Q,k G R L,k E D O,k D M I,k D S D,k D S E,k G M T,k A Q O,k G F J,k J E B,k B G O,k D D G,k D D J,k I R I,k I K E,k J Q G,k D S J,k E A L,k J D M,k I A B,k I K S,k D E L,k D D M,k F I J,k G T T,k F I T,k D O J,k A A T,k G L I,k E E L,k D K D,k I E T,k E A S,k D B J]), ([P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k J M K,k J R K,k J R M,k B F Q,k B I G,k J O T,k J R L,k B F T,k E A D,k D E J,k E J O,k F I J,k F M K]),
  ([N E I Q,P J L M,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k B F K,k B F Q,k D K O,k I K B,k B L F,k B I G,k D T J,k E A O,k B G B,k I M K,k B F T,k E B F,k B L G,k F E J,k E J E,k I M T,k B G A,k D S M,k D D E,k B K M,k F I J,k A S J,k G R K,k I M L,k D E J,k D E B,k D I D,k A S K,k G S B,k E B K,k F G F,k F I L,k B K D,k E A D,k E I R,k B K F,k E J L,k I D L,k G O S,k I G F,k E A I,k F J K,k F J L,k E A S,k I D J,k D B O,k I K T,k A D F,k G M B,k B S R,k I I B,k G G J,k B R A,k D O B,k G K R]), ([P J L M,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k J R O,k J R Q,k B F K,k B F Q,k B L F,k E A O,k E B J,k B F S,k B F T,k B L G,k F B E,k I M T,k D E B,k B F R,k B K M,k E I G,k I D O,k A S B,k I M L,k F I D,k E D B,k F B K,k B T D,k E A D,k G I E]),
  ([P E I Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J R R,k B F K,k E B J,k D G S,k I K B,k B L F,k D T J,k E A O,k E A Q,k B G B,k F E T,k B L G,k F B E,k F D E,k I M T,k B G A,k B K M,k B L B,k E I G,k I D D,k I D O,k F G D,k F I D,k E B D,k E D B,k B S O,k B T B,k D B M,k G I D,k G G T,k F A G,k B T A,k D M I,k D S D,k B B A,k G G L,k I G F,k F E E,k G B R,k B G O,k F G B,k B S I,k B S J,k B S L,k I E T,k G G S,k D S S,k I I B,k I R B,k I R E,k I E Q,k G K L,k E D E]), ([P F G K,N E I S,N F J L,P L M O,N B D F,N D E J,N E J K,N F I L],[k A A A,k A A B,k A A I,k A A O,k J R O,k D E F,k G B T,k B F K,k B G O,k D T J,k I M J,k B S J,k I M K,k I E T,k I I B,k D E I,k D S S,k I D J,k I R E]),
  ([P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J R R,k J R S,k B F K,k A A S,k B D E,k D K O,k I K B,k B L F,k E A O,k E A Q,k B G B,k A A R,k E B F,k B L G,k D R O,k E J E,k I M T,k B G A,k D D E,k B K M,k B L B,k A S M,k F I J,k A S J,k G R K,k G S A,k A S E,k D E I,k B R I,k D E B,k D I B,k D M I,k D S D,k D E F,k A T E,k A B O,k E B K,k F G F,k F I L,k A T M,k F E E,k A T D,k E G R,k I D K,k E I R,k E B R,k B B A,k G O S,k I G F,k E A S,k D B O,k G R G,k D G A,k F I K,k J R T,k B S I,k D M T,k G I F,k G E B,k I L D,k B S R]), ([N G J L,P E F G,N E I Q,P L M O,P E J Q,N E G K,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k J R O,k J S A,k A R S,k B D J,k B F K,k B G O,k I K F,k A T D,k E A O,k E A Q,k A Q R,k F E T,k I M K,k A S G,k A K I,k B Q A,k D E F,k D I B,k D M I,k D E A,k G O E,k A K G,k F E F,k A J D,k G R B,k B M E,k D D I,k I L D,k I L J,k E Q F,k E R D,k I D K,k G R D,k A K J,k E G F,k D F F,k A K L,k I Q F,k F O B,k I R B,k B L O,k D Q I,k G D T]),
  ([N B D F,P G J L,P L M O,N G I S,N K M O,N D J L,N E I L],[k A A I,k A A M,k A A O,k J R O,k J S A,k A M F,k I K F,k D Q Q,k B L O,k B L R,k G E F,k G K D,k D Q I,k I L K,k I R E]), ([P D F J,P L M O,P E J L,N E I Q,N F G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k B F K,k B G O,k D K O,k I K B,k I K F,k B L F,k A T E,k E L S,k F B Q,k E A O,k E A Q,k I M K,k B L G,k A T D,k A I K,k A I O,k E T D,k I M T,k B K M,k B L B,k A S G,k D B J,k G R G,k B M B,k G S A,k D A O,k E O T,k B Q A,k D E F,k G I Q,k F E E,k B M E,k D M T,k G L M,k J S B,k B A G,k B D S,k G R K,k D O F,k D D E,k E F T,k E G B,k F G A,k I L L,k E F D,k F T J,k F T R,k J S D,k A F M,k F O K,k F T B,k D G G,k I I F,k G L G,k B T K]),
  ([P L M O,N F G K,N E I Q,P E J L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k J S E,k B F K,k D M F,k I K B,k B L F,k E L S,k F B Q,k E A O,k I M K,k B A E,k B L G,k F D E,k I M T,k D G A,k A L M,k B K M,k B B M,k G R G,k A K S,k G S A,k D B O,k B L S,k B Q A,k E J Q,k D J Q,k D J T,k A K R,k I L J,k J F L,k A R A,k G R K,k D I B,k F O A,k E R O,k G O R,k E F L,k F F T,k I J F,k E F D,k I L D,k F T F]), ([N F G K,P E J L,N J L M,N E I Q],[k A A I,k A A K,k A A L,k A A M,k A A Q,k J S F,k D M F,k I K B,k B J B,k D O T,k D Q T,k D S D,k B A E,k G R G,k J L J,k D B O,k D J T,k E J Q]),
  ([P F I L,P B F Q,P Q S T,P L R S,P L R T],[k A A A,k A A L,k A A O,k J R O,k E A O,k F D E,k I M Q,k E R M,k I J I,k B O B,k E E O]), ([P D J L,N E F J,P A D E,N G J L,P L M O,P M O T],[k A A A,k A A G,k A A I,k A A L,k A A O,k A A Q,k J R O,k J S A,k B G O,k E A O,k I R E,k E T D,k I M Q,k I M T,k B M B,k E O S,k G F O,k B M E,k E Q B,k E Q E,k F S M,k F T J,k I R D,k D S G,k E F D,k J S I,k D K D,k I F I,k F F T,k D B O]),
  ([N F I L,N D J L,N E J K,P D G K,P E J L,P L R S,P F J L,N E F J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k D K E,k I F I,k E L S,k D T J,k E A O,k D B O,k B Q A,k I M T,k E K A,k F F T,k I J E,k E F D,k G K E,k F T R,k B M A,k F O L]), ([P F J L,P D G K,P E J L,N G J L,P L M O,P M O T,N E I Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k F B O,k B G O,k B L F,k A T E,k B B M,k E L S,k F B Q,k G R G,k D T J,k E A O,k I R E,k D I B,k B L G,k A T D,k B B L,k I R B,k A I O,k F D E,k I M Q,k I M T,k B K M,k A S G,k G S A,k D E A,k B Q A,k J S J,k A L O,k J S K,k A L J,k B A S,k E R M,k A I E,k I K A,k F O A,k E F S,k B M A,k I D E,k G K E])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N G K O,P E J L,P L M O,N E I Q,N D F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k B F K,k B G O,k B L F,k D T E,k A T E,k E L S,k F B Q,k D T J,k E A Q,k B L L,k B G B,k I M K,k B L G,k D T D,k I M T,k A T D,k B L B,k G S A,k A S G,k B Q A,k D E F,k B R G,k D E A,k J F L,k F E E,k A J G,k G R K,k B E S,k D D I,k D F I,k G L M,k G L I,k D I K,k D S S,k I R B,k I R E,k J S L,k D G A,k A I K,k D B L,k I I B,k E R B,k I D J,k B M S,k E G F,k A B D,k I Q F,k E F D,k I I E,k F T B]), ([P E J L,N E I Q,N J L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k J S G,k B L F,k E L S,k F B Q,k E A O,k B L G,k D R I,k E T D,k F D E,k I M T,k B K M,k B M B,k G S A,k E O T,k B Q A,k G B T,k A O B,k J F L,k G R K,k D I B,k D S D,k J S M,k G F L,k I G B,k B L S,k E R O,k F O A]),
  ([P D E F,P L R S,N I L M,N D G K,N G J L,N F I L,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k J R O,k B A R,k D F O,k D K D,k D O O,k B F K,k B L F,k E A O,k E A Q,k B A Q,k A I D,k E K A,k I M K,k B L G,k E S E,k I M T,k D K R,k B L B,k F O D,k E L L,k F O E,k D K G,k D K I,k J S O,k F E E,k I J E,k A Q D,k D I K,k I K T,k G L E,k D D I]), ([P E G K,N D G K,N E I Q,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k J R O,k B F K,k D I J,k I M G,k E A Q,k F E T,k G R O,k I M K,k I Q R,k J S O,k D I K,k G L S]),
  ([P L R S,P J Q R,P L M O,N D G L,N E I Q,N D G K,N G J L,N F I L,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k B F K,k B G O,k B F Q,k I K F,k B J G,k D Q Q,k E A O,k B L S,k B G B,k F E T,k G R R,k I M K,k J S Q,k J S R,k B F T,k B Q M,k E S I,k I M T,k D I R,k D I B,k D K R,k D M I,k J S O,k F G M,k F M S,k F O E,k G O J,k E F D,k A J L,k D D G,k D D K,k I E T,k I K E,k F T O,k D B J,k B M M,k G R D,k D F F,k F O F,k B L O,k B L R,k G D T,k G K A,k D Q I,k I D I,k I R B,k E E F,k I Q F]), ([N D G K,N G J L,P L M O,N E I Q,P D E J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k B F K,k B G O,k B F Q,k I K F,k B L F,k E L S,k E A O,k B L S,k B G B,k F E T,k I M K,k J S R,k B F T,k B L G,k E J E,k E S E,k F D E,k I M T,k B G A,k D I B,k D K R,k D M I,k G O J,k B K M,k F M T,k F O E,k E R O,k B O O,k D D G,k D D I,k D D K,k B B A,k I G F,k F G K,k I K E,k I G B,k I L J,k D K D,k E F D,k F T F,k F T G,k F T O,k I L D,k A J L,k B M M,k J S S,k I R E,k D Q I,k G D T,k B L O,k F O F,k D F F,k G R D,k B T G,k E D T,k F I M,k I J F,k G O T]),
  ([P D E F,P L R S,N D E G,N E J L,P D G K],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k B F Q,k D T J,k E A O,k B F T,k E S E,k F D E,k I M Q,k I M T,k D E J,k F O D,k F M T,k D K J,k E R M,k D K E,k I F I,k E K A,k I J E,k I A F,k A J S,k B O R,k A J R,k F F T,k B M A,k E F D,k F O M,k F T T]), ([P B D F,P L R S,P E F L,P D G K,P Q R T,N E I L,N I L M,N K M O,P D E J,N D E F,P F G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k B T T,k A I L,k B F K,k F E D,k D T J,k E A O,k A E D,k B G B,k F E T,k E S E,k I M Q,k I M T,k F O F,k E O S,k G F L,k B E S,k D F I,k G L I,k B O J,k D B L,k F G K,k I I I,k I I K,k E F B,k E F D,k F Q G,k F T B,k F T E,k F T M,k D G G,k I I E,k B M L,k G L K,k I Q F,k F O I,k E E F,k B M A,k I D G,k G J Q]),
  ([N K M O,P F G J,P D G K,N E I L,N D E G,N E J L,P L M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k B F K,k B G O,k D A A,k B L F,k D Q Q,k E A O,k B G B,k F E T,k I M K,k A E D,k B L G,k E A K,k E S E,k F D E,k I M T,k B G A,k D E I,k B K M,k E O T,k F M T,k A O B,k G I M,k E R O,k G E L,k B E S,k I G J,k D M T,k D S S,k I R B,k I R E,k F E D,k J T A,k D B T,k J T B,k B L L,k B L R,k G D G,k G E I,k G K F,k D S Q,k B R T,k F G O,k F I S,k E F D,k F T K]), ([N K L R,P B D K,P K L Q,P F G J,N J L M,N E J L,N D E F,N F K L,N G K L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k J R O,k J S A,k D L O,k B F K,k E S B,k D Q Q,k D T J,k E A O,k E A Q,k B G O,k A R L,k I I I,k I M T,k I L F,k D B L,k G L I,k B R T,k D F I,k F G O,k F O F,k E F D,k B L R,k F T K,k G K F]),
  ([P D F G,N M O T,N J K M,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k B F K,k E A B,k I K B,k B I G,k E A O,k E A Q,k B G B,k B G O,k B A F,k D K Q,k F E J,k E S E,k E T D,k F B E,k I M T,k B G A,k F O E,k B M B,k G B R,k A I A,k E O T,k E L E,k G I G,k G L I,k I L G,k D O I]), ([N G J L,N E I Q,N J L M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k J R O,k J S A,k B D O,k D K R,k D M I,k D S D,k J S O,k B F K,k B L F,k B I G,k E A O,k E A Q,k B D M,k D E I,k A R L,k F E T,k B L G,k F E J,k E S E,k E T D,k F D E,k I M T,k J S T,k B K M,k B L B,k F O E,k B M B,k F M T,k J T D,k E O T,k E R O,k F E E,k I Q R,k G I T,k I G F,k I G I,k G I L,k B M G,k D K G,k D M S,k F O D,k D B R,k G R I,k D G F,k J T E,k F E D,k D T F,k I R E,k B F I,k J T F,k B L L,k D F F,k G R D,k I I J,k B O J,k F T D,k F G K,k E F D]),
  ([N A B I,P L M O,P G J L,N K M O,N E J L,N E I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k A R B,k B S A,k D K O,k D M F,k I K B,k I K F,k D Q Q,k E A O,k A B I,k D D K,k I M T,k B O E,k F G A,k F M M,k E R O,k I F T,k D J Q,k E J Q,k B O K,k B O M,k G L G,k I A E,k D Q I,k E R T,k I R E]), ([N E I Q,N J L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S O,k J T G,k B F K,k D K O,k D M F,k I K B,k E A O,k E A Q,k D A E,k D E I,k D L O,k A R B,k B D S,k G R K,k A R L,k F D E,k I M T,k A E G,k I K F,k A J I,k D K Q,k F M T,k E K M,k F E F,k E R O,k I L L,k J T I,k I F T,k E F D,k D J Q,k F T J,k G A A,k E J Q,k J S D,k A I L,k F O Q,k F T B,k D G G,k I I F,k G L G,k D B S]),
  ([N B D F,P L M O,N D E I,N D J L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J R O,k J S A,k B F K,k B G O,k D G S,k I K B,k B L F,k D Q Q,k E A O,k E A Q,k B L L,k B L O,k B L R,k A M R,k I M K,k A J B,k B L G,k F B E,k G K D,k G E J,k D D E,k B L B,k G B R,k D M G,k D M I,k F E E,k F B A,k D Q I,k I R E]), ([P G J L,N B E Q,P E G J,P F G J],[k A A A,k A A G,k A A L,k A A O,k A A Q,k J R O,k G Q M,k I F T,k E A O,k A F R,k F D E,k I M T,k B T I,k F A G])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N D E F,P L R S,N E F J],[k A A A,k A A I,k A A L,k A A O,k J R O,k D B O,k E A O,k I F I,k F D E,k I M Q,k D B M,k F A E]), ([P M O T,P D G O,P E F S,N D E I,P F J L,P J L R,P L M O],[k A A A,k A A G,k A A L,k A A O,k A A Q,k J R O,k B L F,k F D M,k D T J,k E A O,k I R E,k B L G,k I R B,k F B E,k I M T,k F A L,k B F J,k B O S,k J T M,k A I D,k E F S,k G G K,k I K A]),
  ([N J L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k J T J,k B F K,k B S A,k D M F,k I K B,k B L F,k D T J,k E A O,k E A Q,k B G B,k F E T,k B L G,k E J E,k E T D,k F B E,k F D E,k I M T,k B G A,k B K M,k B L B,k B M B,k A S R,k E I G,k E L L,k E R A,k I D D,k E O T,k A S O,k A D I,k A D J,k B M Q,k A O B,k G I Q,k B R E,k E E J,k B M E,k F S D,k D J I,k B G O,k J T K,k F M L,k F M R,k D F B,k D G A,k J T L,k F S G,k D I B,k F M S,k B L S,k B M A,k G E L,k G K E,k J T O,k D S S,k F E E,k I Q R,k B R K,k D A M,k G Q S,k I G D,k A F R,k F A G,k B T I]), ([P E J L,P D E I,N E I Q,P L R S,P J L R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A Q,k J T Q,k I D J,k B F K,k F B Q,k G S B,k E L O,k I O G,k B K D,k E A D,k E L J,k E A G,k G Q J,k I Q G]),
  ([P E F G,N D F G,N E J L,N E I Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k J R O,k J T Q,k B F K,k B D E,k E A O,k A R L,k F E T,k I M K,k B D D,k D S M,k D F G,k G K R,k G R D,k D F E,k I L J]), ([P B D F,P J L R,P L R S,N D E F,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k J R O,k J T Q,k J T M,k B F K,k B F Q,k B L F,k D T J,k E A O,k F A L,k B F S,k E S I,k F B I,k F E T,k I M K,k B F T,k B L G,k I M Q,k I M T,k F O F,k B B K,k D G B,k B K M,k B B J,k F M R,k I M L,k D D A,k E Q T,k E R A,k D E B,k J T R,k D E J,k J T S,k B O J,k D B L,k F G K,k I I K,k E F D,k A G S,k F T E,k F R D,k D G L,k G Q K,k G R J,k F F D,k E A D]),
  ([P M Q R,P G K Q,N D E G,P D E J,N G J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k J R O,k J T Q,k B F K,k B L F,k E A O,k B F S,k B L G,k F F D,k B K M,k I K K,k I M L,k D D I,k E S K,k G Q L,k F R D]), ([P J L R,P L R S,N D E G,P F G J,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k J T Q,k J T T,k B F K,k B F Q,k B D E,k B I G,k D Q Q,k E A O,k E A Q,k B I F,k B L L,k B L R,k E S I,k E T G,k F B I,k F E T,k I M K,k B F T,k B D D,k F E J,k I M Q,k I M R,k I M T,k F E F,k A I A,k B M B,k G B R,k D S M,k D D L,k E O S,k E O T,k E L I,k E L L,k A M T,k G D G,k G L T,k J T R,k A M S,k D M T,k D O B,k D E J,k B M K,k K A A,k E A D,k G R Q,k D O E,k G I I,k I L I,k I L J,k E A M,k B R S,k F E Q,k F G O,k G K G,k E F D,k F T L]),
  ([N E J L,N J L R,N D E F,P F G J],[k A A A,k A A B,k A A L,k A A O,k J R O,k J S A,k J T Q,k A T F,k D E K,k G K T,k D Q Q,k D T J,k E A O,k A I Q,k A R T,k I A E,k E S E,k I M R,k I M T,k A J A,k A S L,k A S R,k A I T,k G M B,k B L R,k I I B,k F O F,k D B L,k J T S]), ([P D F G,N J L R,P F G J,N G K O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k J R O,k J S A,k J T Q,k B L F,k D T E,k D Q Q,k D T Q,k D T D,k E S E,k E T D,k F B E,k I M Q,k I M T,k I M L,k F O F,k B M B,k G B R,k A D T,k B L R,k E O S,k E L L,k K A D,k G K D,k G F O,k G S B,k B M E,k E A D,k F R E,k E S K]),
  ([N E I Q,N J L R,N D E F,P F G K],[k A A E,k A A M,k A A O,k A A Q,k J R O,k J T Q,k B J I,k D T J,k D T Q,k B J E,k D R I,k J T M,k D S O,k A S J,k G R G,k G K R,k I I B,k D B L]), ([N J L R,N G J L,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k J R O,k J S A,k J T Q,k D M K,k D S F,k B F K,k B F Q,k B L F,k E A O,k J T M,k I M K,k B F T,k B L G,k F B E,k I K T,k I M T,k B G M,k B K M,k K A E,k I M L,k B L L,k D F E,k K A F,k E I G,k E R A,k B R J,k F M R,k F B K,k D G B,k E A D,k F A I]),
  ([N G J L,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k J T Q,k K A G,k B F K,k B F Q,k B D E,k B L F,k B I G,k E A O,k F E T,k I M K,k B F T,k B D D,k B L G,k F E J,k E S E,k E T D,k F B E,k F D E,k I M T,k D Q E,k D S M,k D K S,k D M J,k B K M,k B M B,k D B M,k F O E,k E O T,k F A G,k K A B,k I G F,k D T F,k E A I,k D B O,k B F I,k B K E,k B K F,k F A J,k G I J,k I G A,k D G B,k B L O,k D B J,k F M R,k F O F,k E R A,k D F G,k G R D]), ([N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k J S A,k J T Q,k K A I,k B S A,k D G S,k I K B,k B L F,k B I G,k D Q Q,k E A O,k F D T,k B L G,k F E J,k E T D,k F D E,k I M T,k B K M,k B M B,k D B M,k E J A,k I M L,k E O T,k F A G,k I K L,k G I K,k G I Q,k I G F,k B K D,k E A D,k B Q K,k B M E,k D B O,k B K F,k E A G,k E S K,k F B K,k E A I,k I Q G,k F R E,k F R F,k G M B,k G M D,k E G M,k D D E,k I L K,k I L M,k F R B,k G K D,k I I D,k B L R,k D B S,k F O Q,k G Q E,k D G J]),
  ([P G J L],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k J R O,k J T Q,k K A J,k D M F,k I K B,k B L F,k E A O,k E J Q,k B L G,k D J Q,k B K M,k F D B,k I F B,k I M L,k E A D,k F D J]), ([N L M Q,N J L R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k K A J,k K A K,k B K D,k E A D,k D R A,k B L F,k B I G,k B J I,k D T Q,k E A O,k A D T,k D K T,k B G L,k B L G,k F E J,k E A G,k E S E,k I K T,k B K M,k F O E,k I M L,k D D I,k E S K,k F D J,k I Q G,k F R A,k D F R,k E O F,k I J G,k G Q A,k G Q D,k D I M,k J T A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N J L R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k J R O,k J S A,k J T Q,k K A J,k K A K,k K A L,k B F K,k B F Q,k D T J,k E A O,k D I E,k E S F,k E T E,k F D F,k B F T,k I M T,k F O D,k B M B,k D K J,k E O T,k I G G,k G I R,k E R O,k G K E,k F O A,k B M A]), ([P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k J R O,k J T Q,k K A J,k B F K,k B F Q,k E A O,k E S F,k F D F,k B F T,k I M T,k F O D,k D K J,k I G G,k E R O,k I J J,k F M T,k E K I,k D E J,k G Q T]),
  ([],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k J R O,k K A J,k K A M,k K A O,k B F K,k B F Q,k B L F,k E A O,k B K D,k D R A,k E A D,k F E T,k B F T,k B L G,k E S E,k B G L,k B K G,k B K M,k F O D,k E A I,k I M L,k D K J,k F D J,k I J E,k D K F,k E K A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19)))))

set_option maxRecDepth 8192 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N J K O] := ⟨N J K O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 11 <;> first | rfl | exact absurd hv p9⟩
  have he10 : EvalCl fn [P G I L] := ⟨P G I L, List.Mem.head _, p10.1⟩
  have he11 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p10.2⟩
  have he12 : EvalCl fn [N J L Q] := ⟨N J L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 9 12 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2.main
