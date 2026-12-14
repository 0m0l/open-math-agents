import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1945 original clauses, 359
learned clauses, 10953 unit-propagation hints, max 95 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [N K O R], [P M O R], [P E F G]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m3T A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D I,
  .m1T A B D I, .m2F A B D I, .m3F A B D I, .m3T A B D I, .m3F A B D L, .m1F A B E F, .m2F A B E F, .m3F A B E F,
  .m1T A B E G, .m1F A B E I, .m2F A B F I, .m3F A D E F, .m1T A D E G, .m3F A D E L, .m3T A D F G, .m2F A D F I,
  .m3F A D F I, .m3F A D F L, .m3F A D G L, .m3F A D I K, .m3F A D I L, .m1T A E F I, .m3T A E F M, .m3T A E G M
]
private def sp1 : List (OrigSpec) := [
  .m3F A F G I, .m3T A G K O, .m3F A I J L, .m3T A J K M, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G,
  .m1T B D E I, .m3T B D E I, .m1T B D E L, .m1T B D F G, .m3T B D F G, .m1F B D F I, .m1T B D F I, .m2F B D F I,
  .m2T B D F I, .m3F B D F I, .m3T B D F I, .m3F B D F J, .m1F B D F L, .m2F B D F L, .m3F B D F L, .m3F B D G I,
  .m1F B D G J, .m1F B D G M, .m3F B D G Q, .m1T B D I J, .m3F B D I J, .m1F B D I K, .m3F B D I K, .m1F B D I L
]
private def sp2 : List (OrigSpec) := [
  .m3F B D I L, .m3T B D I M, .m3F B D J L, .m1F B D K L, .m3F B D K L, .m1T B D K M, .m2F B D K M, .m3T B D K M,
  .m3T B E F G, .m1T B E F I, .m3T B E F M, .m2F B E G I, .m1F B E G J, .m2F B E G J, .m3F B E I J, .m1T B E I M,
  .m3T B E I M, .m1T B E K M, .m1F B F G I, .m3F B F G I, .m1F B F G J, .m2F B F I L, .m3F B F I L, .m3T B F I L,
  .m3T B G J M, .m3T B G K M, .m2T B I K M, .m3T B I L Q, .m2F B J K L, .m1T B J K M, .m3T B J K M, .m3T B J L M
]
private def sp3 : List (OrigSpec) := [
  .m2T D E F G, .m3T D E F G, .m1F D E F I, .m2F D E F I, .m3F D E F I, .m1F D E F J, .m2T D E F J, .m1F D E F K,
  .m2F D E F K, .m1F D E F L, .m2F D E F L, .m3F D E F L, .m1F D E G I, .m2F D E G I, .m3F D E G I, .m1F D E G J,
  .m1F D E G K, .m1F D E G M, .m2F D E G M, .m3F D E G M, .m2F D E I K, .m3F D E I K, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m1F D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J
]
private def sp4 : List (OrigSpec) := [
  .m2F D F G L, .m3F D F G L, .m3T D F G L, .m1F D F G M, .m2T D F G M, .m3T D F G M, .m1F D F I J, .m1T D F I J,
  .m2T D F I J, .m3F D F I J, .m3T D F I J, .m1F D F I K, .m2F D F I K, .m3F D F I K, .m3T D F I K, .m1F D F I L,
  .m1T D F I L, .m2F D F I L, .m2T D F I L, .m3F D F I L, .m2T D F I M, .m1T D F I Q, .m2F D F I S, .m3F D F I S,
  .m2F D F J K, .m3F D F J K, .m1F D F J L, .m2T D F J M, .m3T D F J M, .m1F D F K L, .m3T D F K M, .m1T D F K O
]
private def sp5 : List (OrigSpec) := [
  .m2T D F K Q, .m2F D F L Q, .m2T D F L Q, .m3F D F L Q, .m3T D F L Q, .m2T D G I J, .m3T D G I J, .m2F D G I K,
  .m2T D G I K, .m3T D G I K, .m1F D G I L, .m2F D G I L, .m1F D G I M, .m3T D G J L, .m1F D G J M, .m3T D G J M,
  .m3F D G K M, .m3T D G K M, .m2T D G L Q, .m1F D I J K, .m2F D I J K, .m3F D I J K, .m2F D I J L, .m3F D I J Q,
  .m2F D I K L, .m3F D I K L, .m3T D I K M, .m3F D I K Q, .m2T D I L M, .m2F D I L Q, .m2T D I L Q, .m3F D I L Q
]
private def sp6 : List (OrigSpec) := [
  .m3T D I L Q, .m2F D I L S, .m3F D I L S, .m2F D I Q S, .m3F D I Q S, .m2F D J K L, .m3T D J K M, .m3T D J K O,
  .m1T D J L M, .m2T D K L M, .m2T D K L O, .m2T D K L Q, .m3T D K L Q, .m2F D K Q R, .m3F D K Q R, .m3F D L O Q,
  .m2F D L Q S, .m3F D L Q S, .m1T E F G I, .m1T E F G J, .m2T E F G J, .m1T E F G M, .m2T E F G M, .m3T E F G M,
  .m1T E F G O, .m1F E F I J, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m2F E F I L, .m3F E F I L, .m2T E F I M
]
private def sp7 : List (OrigSpec) := [
  .m3T E F I M, .m1T E F J M, .m3T E F J M, .m3F E F K L, .m1T E F K M, .m2T E F K M, .m3F E F K Q, .m2T E F L M,
  .m1T E F L O, .m1T E G I J, .m2T E G I J, .m3T E G I J, .m2F E G I K, .m3F E G I K, .m1T E G I M, .m2T E G I M,
  .m1F E G I O, .m1T E G I O, .m1T E G J K, .m3T E G J K, .m1F E G J M, .m1T E G J M, .m2T E G J M, .m3T E G J M,
  .m1F E G J O, .m1T E G J O, .m3T E G J O, .m3F E G K L, .m1T E G K M, .m2T E G K M, .m3T E G K M, .m1T E G K O
]
private def sp8 : List (OrigSpec) := [
  .m2F E G K O, .m2T E G K O, .m2T E G K R, .m3T E G K R, .m1F E G M O, .m2T E G O R, .m3T E G O R, .m1F E I J M,
  .m1T E I J M, .m2T E I J M, .m3T E I J M, .m2T E I K M, .m3T E I K M, .m2T E I K O, .m3F E I K Q, .m2T E I L O,
  .m3F E I L Q, .m1F E I M O, .m2F E J K L, .m3T E J K M, .m1T E J K O, .m3T E J K O, .m3T E J K Q, .m1T E J K R,
  .m3T E J K R, .m3T E J L M, .m2T E J M R, .m3T E J M R, .m1T E J O R, .m3T E J O R, .m3F E K M O, .m3T E M O Q
]
private def sp9 : List (OrigSpec) := [
  .m3T E M O R, .m1F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L,
  .m1F F G I M, .m1F F G I O, .m2F F G J K, .m2F F G J L, .m1F F G J M, .m2T F G J M, .m1F F G J O, .m2F F G K L,
  .m1F F I J K, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L, .m1F F I J M, .m1T F I J M,
  .m2T F I J M, .m3T F I J M, .m1F F I J O, .m3F F I J Q, .m1F F I K L, .m2F F I K L, .m3F F I K L, .m2T F I K M
]
private def sp10 : List (OrigSpec) := [
  .m2F F I K O, .m2T F I K O, .m2F F I K Q, .m3F F I K Q, .m2T F I L M, .m2T F I L O, .m2F F I L Q, .m2T F I L Q,
  .m3F F I L Q, .m3T F I L Q, .m2F F I L S, .m3F F I L S, .m2F F I Q S, .m2F F J K L, .m3F F J K L, .m3T F J K M,
  .m3T F J K O, .m2F F J K Q, .m3F F J K Q, .m3T F J L M, .m2F F J M O, .m3F F J M O, .m2T F J M Q, .m3T F J O Q,
  .m2T F K L M, .m1F F K M O, .m3F F K M O, .m3F F L O Q, .m1T F L Q S, .m2F F L Q S, .m3F F L Q S, .m3F F L Q T
]
private def sp11 : List (OrigSpec) := [
  .m2F F L S T, .m3T F M O R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m3T G I J M,
  .m1F G I K L, .m2F G I K L, .m1T G I K M, .m2T G I K M, .m1T G I K O, .m2T G I K O, .m3T G I K O, .m2T G I L M,
  .m2T G I L O, .m3T G I L O, .m2T G I M O, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2T G J K M, .m3T G J K M,
  .m1T G J K O, .m3T G J K O, .m3T G J K R, .m1T G J L M, .m2T G J L M, .m3T G J L M, .m3T G J L O, .m1F G J M O
]
private def sp12 : List (OrigSpec) := [
  .m2F G J M O, .m2T G J M O, .m3F G J M O, .m2T G J M R, .m2T G J O R, .m2T G K L O, .m1F G K L R, .m1F G K M O,
  .m3F G K M O, .m3F G K M R, .m2F G K O R, .m3F G K O R, .m3F G L M O, .m3T G M O Q, .m2T G M O R, .m3T G M O R,
  .m2F G O Q S, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m3F I J K M, .m1F I J L Q, .m1F I J M O, .m2F I J M O,
  .m3F I J M O, .m2T I K L M, .m1F I K L Q, .m2T I K L Q, .m2F I K L S, .m2T I K L S, .m3T I K L S, .m1F I K M O
]
private def sp13 : List (OrigSpec) := [
  .m3F I K M O, .m2F I K M Q, .m2F I K O Q, .m3F I K O Q, .m2F I K O R, .m3F I K O R, .m2T I K Q R, .m1F I K Q S,
  .m3F I K Q S, .m2T I L M O, .m3F I L M O, .m3T I L O Q, .m1T I L O S, .m3T I L O S, .m1T I L Q S, .m2F I L Q S,
  .m2T I L Q S, .m3F I L Q S, .m3T I L Q S, .m1F I L S T, .m2T I M O R, .m2T I O Q R, .m3F I Q R S, .m2F I Q S T,
  .m3F I Q S T, .m1F J K L Q, .m2F J K L Q, .m3F J K L Q, .m2F J K L T, .m3F J K L T, .m1F J K M O, .m2T J K M O
]
private def sp14 : List (OrigSpec) := [
  .m3F J K M O, .m3F J K M R, .m2F J K O R, .m2F J M O Q, .m2T J M O Q, .m3F J M O Q, .m3T J M O Q, .m2T J M O R,
  .m3T J M O R, .m2T J O Q R, .m2T K L O Q, .m2T K L O R, .m2T K L Q R, .m1T K L Q S, .m3F K L Q S, .m3T K L Q S,
  .m1F K L R S, .m3F K L R S, .m3F K L S T, .m3T K L S T, .m1F K M O Q, .m2T K M O Q, .m3T K M O Q, .m2T K M O R,
  .m3T K M O R, .m1T K M Q R, .m3T K M Q R, .m2F K O Q R, .m2F K O Q S, .m3F K O Q S, .m3F K O Q T, .m2F K O R S
]
private def sp15 : List (OrigSpec) := [
  .m3F K O R S, .m2F K O R T, .m3F K O R T, .m2F L O Q S, .m2F L O R S, .m2F L O S T, .m2F L Q R S, .m3F L Q R T,
  .m2F L Q S T, .m2T L Q S T, .m3F L Q S T, .m1F M O Q R, .m2T M O Q R, .m2T M O R T, .m3T M O R T, .m3T M R S T,
  .m2F O Q R T, .m2F O R S T, .m3F O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G,
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F M
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D F O, .k5 A B D G J, .k5 A B D G M, .k5 A B D I J, .k5 A B D I K, .k5 A B D I M, .k5 A B D J M, .k5 A B D L M,
  .k5 A B E F G, .k5 A B E F I, .k5 A B E G J, .k5 A B E G M, .k5 A B E G O, .k5 A B E I J, .k5 A B E J M, .k5 A B F G M,
  .k5 A B F I J, .k5 A B F I M, .k5 A B G I J, .k5 A B G J M, .k5 A B G K M, .k5 A B I J M, .k5 A B J O R, .k5 A D E G J,
  .k5 A D E G M, .k5 A D E I J, .k5 A D E I M, .k5 A D E J M, .k5 A D F G J, .k5 A D F G M, .k5 A D F I J, .k5 A D F J M
]
private def sp17 : List (OrigSpec) := [
  .k5 A D G I J, .k5 A D G J M, .k5 A D G J O, .k5 A D G M Q, .k5 A D G M R, .k5 A D I J M, .k5 A D I K O, .k5 A D I L M,
  .k5 A D I L O, .k5 A D J M Q, .k5 A D J M R, .k5 A E F G J, .k5 A E F G M, .k5 A E F G O, .k5 A E F I J, .k5 A E F J M,
  .k5 A E F K M, .k5 A E G I J, .k5 A E G J M, .k5 A E G J O, .k5 A E G K M, .k5 A E G K O, .k5 A E G M R, .k5 A E G O R,
  .k5 A E I J M, .k5 A E M O Q, .k5 A E M O R, .k5 A F G J K, .k5 A F G J M, .k5 A F I J M, .k5 A G J O Q, .k5 A G J O R
]
private def sp18 : List (OrigSpec) := [
  .k5 A G O R T, .k5 A J M O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K,
  .k5 B D E G M, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K, .k5 B D E I M, .k5 B D E J M, .k5 B D E J O, .k5 B D E K M,
  .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E M R, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F I J,
  .k5 B D F I K, .k5 B D F I M, .k5 B D F I Q, .k5 B D F I R, .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K O
]
private def sp19 : List (OrigSpec) := [
  .k5 B D F L M, .k5 B D F L O, .k5 B D F M Q, .k5 B D F M R, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O, .k5 B D G K M,
  .k5 B D G K O, .k5 B D G L M, .k5 B D G M R, .k5 B D G O R, .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O,
  .k5 B D I L M, .k5 B D I L O, .k5 B D I M R, .k5 B D J K M, .k5 B D J K O, .k5 B D J M Q, .k5 B D J M T, .k5 B D J O R,
  .k5 B D L Q R, .k5 B D L Q T, .k5 B D M O R, .k5 B E F G J, .k5 B E F G M, .k5 B E F I J, .k5 B E F I M, .k5 B E F I R
]
private def sp20 : List (OrigSpec) := [
  .k5 B E F J M, .k5 B E F K M, .k5 B E G I J, .k5 B E G J M, .k5 B E G K M, .k5 B E G M R, .k5 B E G O R, .k5 B E I J M,
  .k5 B E I K M, .k5 B E I K O, .k5 B E I M R, .k5 B E J K M, .k5 B E J K O, .k5 B E J O R, .k5 B E M O R, .k5 B F G J M,
  .k5 B F G J O, .k5 B F G M R, .k5 B F G O R, .k5 B F I J M, .k5 B F I J O, .k5 B F I K M, .k5 B F I K O, .k5 B F I L Q,
  .k5 B F I Q R, .k5 B F J O R, .k5 B F L S T, .k5 B G I J M, .k5 B G I J R, .k5 B G I K M, .k5 B G J K M, .k5 B G J K O
]
private def sp21 : List (OrigSpec) := [
  .k5 B G J O R, .k5 B G J R S, .k5 B G M O R, .k5 B I J O R, .k5 B I Q S T, .k5 B J M O R, .k5 B K M O R, .k5 D E F I J,
  .k5 D E I K O, .k5 D F G I J, .k5 D F G J M, .k5 D F G J R, .k5 D F G K M, .k5 D F G K O, .k5 D F G M Q, .k5 D F G O R,
  .k5 D F I J M, .k5 D F I J O, .k5 D F I K M, .k5 D F I K O, .k5 D F I L M, .k5 D F I L O, .k5 D F J K M, .k5 D F J K O,
  .k5 D F J L M, .k5 D F L Q R, .k5 D F M O R, .k5 D F O R T, .k5 D G I J M, .k5 D G I J O, .k5 D G I K M, .k5 D G I L M
]
private def sp22 : List (OrigSpec) := [
  .k5 D G I L O, .k5 D G I L Q, .k5 D G J K M, .k5 D G J K O, .k5 D G J K Q, .k5 D G K L M, .k5 D G M O Q, .k5 D G M O R,
  .k5 D I J O R, .k5 D I K L M, .k5 D I K L S, .k5 D I K Q S, .k5 D I L O R, .k5 D I L Q T, .k5 D I M O R, .k5 D J M O Q,
  .k5 D J M O R, .k5 D J O R T, .k5 E F G I J, .k5 E F G J K, .k5 E F G J M, .k5 E F G J O, .k5 E F G J R, .k5 E F G K M,
  .k5 E F G K O, .k5 E F G K R, .k5 E F G L M, .k5 E F G L O, .k5 E F G L R, .k5 E F G M O, .k5 E F G M Q, .k5 E F G M R
]
private def sp23 : List (OrigSpec) := [
  .k5 E F G O Q, .k5 E F G O R, .k5 E F G O S, .k5 E F G Q R, .k5 E F I J L, .k5 E F I J M, .k5 E F I J O, .k5 E F I J R,
  .k5 E F I K M, .k5 E F I K O, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M R, .k5 E F I O R, .k5 E F I Q R,
  .k5 E F J K M, .k5 E F J K O, .k5 E F J K R, .k5 E F J L M, .k5 E F J M R, .k5 E F J O R, .k5 E F J Q R, .k5 E F J R S,
  .k5 E F K L M, .k5 E F K M O, .k5 E F K Q R, .k5 E F M O Q, .k5 E F M O R, .k5 E F M R S, .k5 E F O Q R, .k5 E G I J M
]
private def sp24 : List (OrigSpec) := [
  .k5 E G I J O, .k5 E G I J R, .k5 E G I K M, .k5 E G I K O, .k5 E G I L M, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M R,
  .k5 E G I O R, .k5 E G I Q R, .k5 E G J K M, .k5 E G J K O, .k5 E G J M R, .k5 E G J M S, .k5 E G J M T, .k5 E G J O R,
  .k5 E G J Q R, .k5 E G J R S, .k5 E G K L M, .k5 E G K Q R, .k5 E G M O Q, .k5 E G M O R, .k5 E G O Q R, .k5 E G O R T,
  .k5 E I J M R, .k5 E I J O R, .k5 E I J Q R, .k5 E I K L M, .k5 E I K Q R, .k5 E I M O R, .k5 E I M R T, .k5 E I O Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 E I O R T, .k5 E J K Q R, .k5 E J M O R, .k5 E J M R S, .k5 E J M R T, .k5 E J O Q R, .k5 E J O R T, .k5 E J R S T,
  .k5 E K M O R, .k5 E M O Q R, .k5 E M O Q S, .k5 E M O R T, .k5 E M Q R T, .k5 E M R S T, .k5 F G M O Q, .k5 F G M O R,
  .k5 F I K L M, .k5 F I K Q R, .k5 F I L Q T, .k5 F I L S T, .k5 F I M O Q, .k5 F I M O R, .k5 F I Q S T, .k5 F J K Q R,
  .k5 F J M O Q, .k5 F J M O R, .k5 F J O Q R, .k5 F K L S T, .k5 F K M O R, .k5 F L Q S T, .k5 F M O Q R, .k5 F M O R T
]
private def sp26 : List (OrigSpec) := [
  .k5 F M R S T, .k5 G I J M Q, .k5 G I J M R, .k5 G I J O R, .k5 G I J Q R, .k5 G I K L M, .k5 G I K L Q, .k5 G I K Q R,
  .k5 G I L Q R, .k5 G I L Q T, .k5 G I L S T, .k5 G I M O R, .k5 G I M Q R, .k5 G I M R S, .k5 G I M R T, .k5 G I O Q R,
  .k5 G I O R T, .k5 G I R S T, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q S, .k5 G J L Q R, .k5 G J M O Q, .k5 G J M O R,
  .k5 G J M Q R, .k5 G J M R S, .k5 G J M R T, .k5 G J O Q R, .k5 G J O R T, .k5 G J R S T, .k5 G K L Q R, .k5 G K L Q T
]
private def sp27 : List (OrigSpec) := [
  .k5 G K L S T, .k5 G K M O Q, .k5 G K Q S T, .k5 G M O Q R, .k5 G M O Q T, .k5 G M O R T, .k5 G M Q R T, .k5 G M R S T,
  .k5 G O Q R T, .k5 G O Q S T, .k5 I K L S T, .k5 I K M O R, .k5 I L O Q R, .k5 I L O Q T, .k5 I L O R T, .k5 I M O Q R,
  .k5 I M O R T, .k5 I O Q S T, .k5 J K Q S T, .k5 J L Q S T, .k5 J M O Q R, .k5 J M O Q T, .k5 J M O R T, .k5 J M Q R T,
  .k5 J M R S T, .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K M O Q R, .k5 K M O R T, .k5 M O Q R T, .k5 M O Q S T
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D F G I, .k6 A B D F I L, .k6 A B D F I Q, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F K L, .k6 A B D F L Q,
  .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F O Q, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G I Q,
  .k6 A B D G I S, .k6 A B D G K L, .k6 A B D I J K, .k6 A B D I K L, .k6 A B D I K Q, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I L T,
  .k6 A B D I M O, .k6 A B D I Q S, .k6 A B D I S T, .k6 A B D J K L, .k6 A B D L O Q, .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L S T
]
private def sp29 : List (OrigSpec) := [
  .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F I L, .k6 A B E F K L, .k6 A B E F L T, .k6 A B E G K L, .k6 A B E I K L, .k6 A B E L Q S,
  .k6 A B F G I L, .k6 A B F G K L, .k6 A B F I K L, .k6 A B F I K Q, .k6 A B F I L Q, .k6 A B F I L S, .k6 A B F J K L, .k6 A B F L Q S,
  .k6 A B F L S T, .k6 A B I J K L, .k6 A B I L Q S, .k6 A B I L S T, .k6 A B I M O Q, .k6 A B I Q S T, .k6 A B L M O Q, .k6 A B L O R S,
  .k6 A B L Q R S, .k6 A B L Q S T, .k6 A D E F I L, .k6 A D E F K L, .k6 A D E F L S, .k6 A D E I L S, .k6 A D F I K L, .k6 A D F I L Q
]
private def sp30 : List (OrigSpec) := [
  .k6 A D F I L S, .k6 A D F I S T, .k6 A D F J K L, .k6 A D F K L Q, .k6 A D F K L S, .k6 A D F L Q S, .k6 A D F L S T, .k6 A D G I K L,
  .k6 A D G K L Q, .k6 A D G K L S, .k6 A D G K L T, .k6 A D I J K L, .k6 A D I K L Q, .k6 A D I K L S, .k6 A D I K L T, .k6 A D I K Q S,
  .k6 A D I L Q S, .k6 A D I L S T, .k6 A D I Q S T, .k6 A D J K L Q, .k6 A D J K L S, .k6 A D K Q R S, .k6 A D L M O Q, .k6 A D L O R S,
  .k6 A D L Q R S, .k6 A D L Q S T, .k6 A E F I L S, .k6 A E F I S T, .k6 A E F J K L, .k6 A E F K L R, .k6 A E F L O Q, .k6 A E G I K L
]
private def sp31 : List (OrigSpec) := [
  .k6 A E G I L T, .k6 A E G I Q T, .k6 A E G I S T, .k6 A E G J K L, .k6 A E G J L Q, .k6 A E G J L T, .k6 A F G I K L, .k6 A F G I L Q,
  .k6 A F G I L S, .k6 A F G I S T, .k6 A F G K L T, .k6 A F I J K L, .k6 A F I K L Q, .k6 A F I K L S, .k6 A F I K Q S, .k6 A F I L Q S,
  .k6 A F I L S T, .k6 A F I O R S, .k6 A F I Q S T, .k6 A F L O R S, .k6 A F L Q R S, .k6 A F L Q S T, .k6 A G J K L Q, .k6 A G J K L S,
  .k6 A I J K L Q, .k6 A I J K L S, .k6 A I J K L T, .k6 A I J K Q S, .k6 A I J L Q S, .k6 A I J L S T, .k6 A I J M O Q, .k6 A I L Q S T
]
private def sp32 : List (OrigSpec) := [
  .k6 B D F G I L, .k6 B D F G J R, .k6 B D F G K L, .k6 B D F G O Q, .k6 B D F I K L, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T,
  .k6 B D F I S T, .k6 B D F J K L, .k6 B D F K Q S, .k6 B D F L O Q, .k6 B D F L Q S, .k6 B D F L S T, .k6 B D F M O Q, .k6 B D G I K L,
  .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G J L Q, .k6 B D I J K L, .k6 B D I K L Q, .k6 B D I K L R, .k6 B D I K L S, .k6 B D I K L T,
  .k6 B D I K Q S, .k6 B D I L Q S, .k6 B D I L S T, .k6 B D I M O Q, .k6 B D I Q S T, .k6 B D J K L Q, .k6 B D J K L S, .k6 B D J K Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 B D K O R S, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B E F I J K, .k6 B E F I K L, .k6 B E F I L S, .k6 B E F I Q S,
  .k6 B E F I S T, .k6 B E F J K L, .k6 B E F K L R, .k6 B E F L S T, .k6 B E G I K L, .k6 B E G I L S, .k6 B E G I O S, .k6 B E G J K L,
  .k6 B E G K L Q, .k6 B E G K L T, .k6 B E G L S T, .k6 B E I L Q S, .k6 B E I Q S T, .k6 B F I J K L, .k6 B F I K L S, .k6 B F I L Q S,
  .k6 B F I L S T, .k6 B F I O R S, .k6 B F L O R S, .k6 B F L Q S T, .k6 B G K O R S, .k6 B I J K L Q, .k6 B I J K L S, .k6 B I J K L T
]
private def sp34 : List (OrigSpec) := [
  .k6 B I J O R S, .k6 B I K L R S, .k6 B I K O R S, .k6 D E F I J K, .k6 D E F I K L, .k6 D E F I L Q, .k6 D E F I L S, .k6 D E F I L T,
  .k6 D E F I Q S, .k6 D E F I Q T, .k6 D E F I S T, .k6 D E F J K L, .k6 D E F J L Q, .k6 D E F J L T, .k6 D E F K L Q, .k6 D E F K L S,
  .k6 D E F K Q S, .k6 D E F L O Q, .k6 D E F L Q S, .k6 D E F L S T, .k6 D E F M O Q, .k6 D E F Q S T, .k6 D E G I K L, .k6 D E G I L Q,
  .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I S T, .k6 D E G J K L, .k6 D E G J L T, .k6 D E G K L Q, .k6 D E G K L S, .k6 D E G K L T
]
private def sp35 : List (OrigSpec) := [
  .k6 D E G M O Q, .k6 D E G O R S, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K L S, .k6 D E I K L T, .k6 D E I K Q S, .k6 D E I L Q S,
  .k6 D E I L S T, .k6 D E I O R S, .k6 D E I Q S T, .k6 D E J K L Q, .k6 D E J K L S, .k6 D E J K L T, .k6 D E J K Q S, .k6 D E J M O Q,
  .k6 D E J O Q S, .k6 D E J O R S, .k6 D E K M R S, .k6 D E K O R S, .k6 D E L Q S T, .k6 D F G I K L, .k6 D F G I L Q, .k6 D F G I L S,
  .k6 D F G J K L, .k6 D F G K L Q, .k6 D F G K L S, .k6 D F G K L T, .k6 D F G K Q S, .k6 D F G L Q S, .k6 D F G M O Q, .k6 D F G O Q S
]
private def sp36 : List (OrigSpec) := [
  .k6 D F G O R S, .k6 D F I J K L, .k6 D F I J M O, .k6 D F I K L Q, .k6 D F I K L S, .k6 D F I K L T, .k6 D F I K Q S, .k6 D F I K R S,
  .k6 D F I L Q S, .k6 D F I L S T, .k6 D F I M O Q, .k6 D F I O Q S, .k6 D F I O R S, .k6 D F I Q S T, .k6 D F J K L Q, .k6 D F J K L S,
  .k6 D F J K L T, .k6 D F J K O Q, .k6 D F J K Q S, .k6 D F J K R S, .k6 D F J L S T, .k6 D F K O R S, .k6 D F L O R S, .k6 D F L Q R S,
  .k6 D F L Q S T, .k6 D G I K L T, .k6 D G J K L Q, .k6 D G J K L S, .k6 D G J K L T, .k6 D G J M O Q, .k6 D G K M O Q, .k6 D G K O R S
]
private def sp37 : List (OrigSpec) := [
  .k6 D G L M O Q, .k6 D G L Q S T, .k6 D I J K L Q, .k6 D I J K L R, .k6 D I J K L S, .k6 D I J K L T, .k6 D I J K M R, .k6 D I J K O Q,
  .k6 D I J K Q S, .k6 D I J L Q S, .k6 D I J L S T, .k6 D I J O R S, .k6 D I K L R S, .k6 D I K M O Q, .k6 D I K O Q S, .k6 D I K O R S,
  .k6 D I K Q R S, .k6 D I K Q S T, .k6 D I L Q R S, .k6 D I L Q S T, .k6 D J K O R S, .k6 D K O Q R S, .k6 D L O Q R S, .k6 E F I J K L,
  .k6 E G I K L Q, .k6 E G J K L Q, .k6 E G J K L S, .k6 E G J K L T, .k6 E G J M O Q, .k6 E G K O R S, .k6 E I J K L Q, .k6 E I J K L S
]
private def sp38 : List (OrigSpec) := [
  .k6 E I J K L T, .k6 E I K O R S, .k6 E K O Q R S, .k6 E K O R S T, .k6 F G I K L Q, .k6 F G I K L S, .k6 F G I K L T, .k6 F G I K M R,
  .k6 F G I K Q S, .k6 F G I L Q S, .k6 F G I L S T, .k6 F G I O Q S, .k6 F G I O R S, .k6 F G I Q S T, .k6 F G J K L Q, .k6 F G J K L S,
  .k6 F G J K L T, .k6 F G J K Q S, .k6 F G J O R S, .k6 F G K M O Q, .k6 F G K O R S, .k6 F G L M O Q, .k6 F G L Q R S, .k6 F G L Q S T,
  .k6 F I J K L Q, .k6 F I J K L R, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K O Q, .k6 F I J K Q S, .k6 F I J L Q S, .k6 F I J L S T
]
private def sp39 : List (OrigSpec) := [
  .k6 F I J M O Q, .k6 F I J O R S, .k6 F I K O Q S, .k6 F I K O R S, .k6 F I K Q R S, .k6 F I K Q S T, .k6 F I L Q R S, .k6 F I L Q S T,
  .k6 F J K L R S, .k6 F J K O R S, .k6 F K O Q R S, .k6 F M O Q R S, .k6 G J K L R S, .k6 G J K O R S, .k6 G J K O R T, .k6 G K O Q R S,
  .k6 G K O R S T, .k6 I J K L O Q, .k6 I J K L Q S, .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K L S T, .k6 I J K M O Q, .k6 I J K O Q R,
  .k6 I J K O R S, .k6 I J K Q R S, .k6 I J K Q S T, .k6 I J L M O Q, .k6 I J L Q S T, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I K M O Q S
]
private def sp40 : List (OrigSpec) := [
  .k6 I K O Q R S, .k6 I K O R S T, .k6 I L Q R S T, .k6 K O Q R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B G,
  .j44 A I D F B E, .j44 A I D F E G, .j35 A I D B E F, .j35 A I F B D G, .j35 A I F D E G, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B I E F,
  .j44 A J B I E G, .j44 A J D F B E, .j44 A J D F E G, .j44 A J D I B E, .j44 A J D I E F, .j44 A J D I E G, .j44 A J F G B D, .j44 A J F I B D,
  .j44 A J F I B E, .j44 A J F I E G, .j44 A J G I B D, .j35 A J I B D F, .j35 A J I B D G, .j44 A K F I D G, .j44 A L B D F I, .j44 A L B D G K
]
private def sp41 : List (OrigSpec) := [
  .j44 A L B D J K, .j35 A L B D F K, .j35 A L B D I K, .j35 A L B E F I, .j35 A L B E F K, .j35 A L B E G K, .j35 A L B E I K, .j35 A L D B E F,
  .j35 A L D B E I, .j35 A L D B E K, .j35 A L D B G I, .j35 A L D B G K, .j35 A L D B I K, .j35 A L D E F I, .j35 A L D E F K, .j35 A L D E G K,
  .j35 A L D F I K, .j35 A L D G J K, .j35 A L D I J K, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B D K, .j35 A L F D I K, .j35 A L F G I K,
  .j35 A L F I J K, .j35 A L I B D F, .j35 A L I D F K, .j44 A M B D E F, .j44 A M B D E G, .j44 A M D E B G, .j44 A M D F B E, .j44 A M D I B E
]
private def sp42 : List (OrigSpec) := [
  .j44 A M D I B J, .j44 A M F G B D, .j44 A M F I B D, .j44 A M I J B D, .j44 A M I J B E, .j44 A M I L B D, .j44 B I D F E G, .j44 B J D F E G,
  .j44 B J D I E F, .j44 B J D I E G, .j44 B J F I E G, .j35 B J I D F G, .j44 B K D F E I, .j44 B K D F G J, .j44 B K D I E G, .j44 B K D I E J,
  .j44 B K D I G J, .j44 B L D E E I, .j44 B L D E J K, .j44 B L D F J K, .j44 B L E F J K, .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K,
  .j35 B L D E G I, .j35 B L D E G J, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F I K, .j35 B L D F J K, .j35 B L D G I K
]
private def sp43 : List (OrigSpec) := [
  .j35 B L D G J K, .j35 B L D I J K, .j35 B L F D I K, .j35 B L F E G J, .j35 B L F E G K, .j35 B L F E I K, .j35 B L I E F J, .j44 B M D E G I,
  .j44 B M D F E G, .j44 B M D F G I, .j44 B M D I E F, .j44 B M D I E G, .j44 B M D K E F, .j44 B M D K E I, .j44 B M D K G I, .j44 B M D L E F,
  .j44 B M D L E G, .j44 B M D L E J, .j44 B M D L G J, .j44 B M E F G I, .j44 B M I J E F, .j35 B M L E G I, .j44 B O D F E J, .j44 B O D F G J,
  .j44 B O D I E J, .j44 B O D J E G, .j44 B O D L E G, .j44 B O D L I M, .j44 B O F I E G, .j44 B O F J E G, .j44 B O I K E G, .j44 B O I L E G
]
private def sp44 : List (OrigSpec) := [
  .j35 B O L E G I, .j44 B Q D L J O, .j44 B Q D L M O, .j35 B Q D I J K, .j35 B Q D J K L, .j35 B Q D K M O, .j35 B Q I D G K, .j35 B Q L D I K,
  .j35 B Q L D I O, .j35 B Q L D J O, .j35 B Q L D M O, .j35 B Q L E F M, .j35 B Q L E F O, .j35 B Q L E G I, .j35 B Q L F G O, .j35 B Q L K M O,
  .j44 B R M O K M, .j44 B S F I D F, .j44 D J F I E G, .j44 D K F I E G, .j44 D K F I E J, .j44 D K F I G J, .j35 D K F E G I, .j35 D K F E G J,
  .j35 D K I E G J, .j44 D L F G J K, .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F F J K
]
private def sp45 : List (OrigSpec) := [
  .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G E J K, .j35 D L G I J K, .j35 D L I E F I, .j35 D L I E F J, .j35 D L I E F K,
  .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G K, .j35 D L I F J K, .j35 D L K E F K, .j44 D M F G E J, .j44 D M F G F I,
  .j44 D M F I E G, .j44 D M F I E J, .j44 D M F J E G, .j44 D M F K E G, .j44 D M F K E J, .j44 D M F K G J, .j44 D M F L E G, .j44 D M I J E F,
  .j44 D M I J E G, .j44 D M I J E I, .j44 D M I K E F, .j44 D M I K E G, .j44 D M I K E I, .j44 D M I K E J, .j44 D M I K F G, .j44 D M I L E F
]
private def sp46 : List (OrigSpec) := [
  .j44 D M I L E G, .j44 D M I L E J, .j44 D M I L F I, .j44 D M I L G I, .j44 D M J K E F, .j35 D M K E F I, .j35 D M K E G I, .j35 D M K F G I,
  .j44 D O F G E J, .j44 D O F G E M, .j44 D O F I E G, .j44 D O F I E M, .j44 D O F J E G, .j44 D O F K E G, .j44 D O F K E J, .j44 D O F K E M,
  .j44 D O F K G J, .j44 D O F K G M, .j44 D O F K I J, .j44 D O F K J M, .j44 D O F L E G, .j44 D O F L E M, .j44 D O G I E M, .j44 D O G J E M,
  .j44 D O G K E M, .j44 D O G K J M, .j44 D O I J E G, .j44 D O I J E M, .j44 D O I J F M, .j44 D O I K E G, .j44 D O I K E I, .j44 D O I K E M
]
private def sp47 : List (OrigSpec) := [
  .j44 D O I K F G, .j44 D O I K F I, .j44 D O I K F J, .j44 D O I K F M, .j44 D O I K J M, .j44 D O I L E G, .j44 D O I L E M, .j44 D O I L F G,
  .j44 D O I L F I, .j44 D O I L F M, .j44 D O I L G M, .j44 D O J K E G, .j44 D O J K E M, .j35 D O F E G M, .j35 D O F E I M, .j35 D O K F G M,
  .j35 D O L E F M, .j35 D O L E G I, .j35 D O L E G M, .j35 D O L E J M, .j35 D O L F I M, .j35 D O L F J M, .j35 D O L G I M, .j35 D O L G J M,
  .j35 D O L I J M, .j44 D Q F I G K, .j44 D Q F I J O, .j44 D Q F J M O, .j44 D Q F K G J, .j44 D Q F K G O, .j44 D Q F K J O, .j44 D Q F K M O
]
private def sp48 : List (OrigSpec) := [
  .j44 D Q F L G O, .j44 D Q F L J K, .j44 D Q F L J O, .j44 D Q F L M O, .j44 D Q G L J O, .j44 D Q G L M O, .j44 D Q I K F G, .j44 D Q I K M O,
  .j44 D Q I L F G, .j44 D Q I L F O, .j44 D Q I L G O, .j44 D Q I L M O, .j35 D Q F E I L, .j35 D Q F E I O, .j35 D Q F J K L, .j35 D Q I E F J,
  .j35 D Q I E F K, .j35 D Q I E G J, .j35 D Q I E G K, .j35 D Q I E M O, .j35 D Q I F G K, .j35 D Q I F G L, .j35 D Q I F I L, .j35 D Q I F J K,
  .j35 D Q I F K L, .j35 D Q I F M O, .j35 D Q I L M O, .j35 D Q K F G O, .j35 D Q K F J O, .j35 D Q L E F I, .j35 D Q L E F K, .j35 D Q L E F M
]
private def sp49 : List (OrigSpec) := [
  .j35 D Q L E F O, .j35 D Q L E G I, .j35 D Q L E G K, .j35 D Q L E G M, .j35 D Q L E G O, .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E I O,
  .j35 D Q L E J O, .j35 D Q L E M O, .j35 D Q L F G K, .j35 D Q L F G O, .j35 D Q L F I K, .j35 D Q L F I O, .j35 D Q L F J K, .j35 D Q L F J O,
  .j35 D Q L F M O, .j35 D Q L G I M, .j35 D Q L G M O, .j35 D Q L I J K, .j35 D Q L I J O, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q L J K L,
  .j35 D Q L K M O, .j35 D Q L L M O, .j44 D R I O E M, .j44 D R J O E M, .j44 D R J O F M, .j44 D R L Q E M, .j44 D R M O E J, .j44 D R M O F J
]
private def sp50 : List (OrigSpec) := [
  .j44 D R M O I J, .j44 D S F I I L, .j35 D S F E I L, .j35 D S F G K Q, .j35 D S F I K Q, .j35 D S F I L Q, .j35 D S F J K L, .j35 D S F J K Q,
  .j35 D S F K Q R, .j35 D S F L Q R, .j35 D S I F G L, .j35 D S I F G Q, .j35 D S I F K Q, .j35 D S I J K L, .j35 D S L E F K, .j35 D S L F G K,
  .j35 D S L F G Q, .j35 D S L F I Q, .j35 D S L F J K, .j35 D S L F J Q, .j35 D S L F L Q, .j35 D S L F O R, .j35 D S L I J K, .j35 D S L I J Q,
  .j35 D S L I K Q, .j35 D S L I O R, .j35 D S L J O R, .j35 D S L K O R, .j35 D S L K Q R, .j35 D S Q J K L, .j44 E K F G G I, .j44 E L F G J K
]
private def sp51 : List (OrigSpec) := [
  .j44 E L F J J K, .j44 E L G J J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L I G J K, .j44 E M F G G J, .j44 E M F I G J,
  .j44 E M F K G I, .j44 E M F K G J, .j44 E M I K G J, .j44 E M I L G J, .j44 E O F G J M, .j44 E O F I G M, .j44 E O F I J M, .j44 E O F J G M,
  .j44 E O F K G M, .j44 E O F K J M, .j44 E O F K K M, .j44 E O F L G M, .j44 E O G I J M, .j44 E O G K J M, .j44 E O I J G M, .j44 E O I K G I,
  .j44 E O I K G M, .j44 E O I K J M, .j44 E O I L G M, .j44 E O I L J M, .j44 E O J K G M, .j35 E O I G J M, .j44 E Q F G J O, .j44 E Q F I G O
]
private def sp52 : List (OrigSpec) := [
  .j44 E Q F I I L, .j44 E Q F I J O, .j44 E Q F J I M, .j44 E Q F K M O, .j44 E Q F L J M, .j44 E Q F L J O, .j44 E Q F L M O, .j44 E Q G K J O,
  .j44 E Q I K J O, .j44 E Q I K M O, .j44 E Q I L M O, .j44 E Q J K G O, .j44 E Q J K M O, .j35 E Q F J K L, .j35 E Q I J K L, .j35 E Q J F M O,
  .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I M O, .j35 E Q L J M O, .j35 E Q L K M O, .j44 E R F O G M, .j44 E R G K K O, .j44 E R M O G I,
  .j44 E R M O G J, .j35 F L G G I K, .j35 F L I G J K, .j35 F L K G I K, .j35 F L K G J K, .j35 F L K I J K, .j44 F M I K G J, .j44 F O I J J M
]
private def sp53 : List (OrigSpec) := [
  .j44 F O I K G J, .j44 F O I K G M, .j44 F O I K J M, .j44 F O I L G I, .j44 F O I L G M, .j44 F O I L J M, .j44 F O I L K M, .j44 F O I L L M,
  .j44 F O J K G M, .j44 F O K L G M, .j35 F O I G J M, .j35 F O K G J M, .j35 F O K I J M, .j35 F O L G I M, .j35 F O L G J M, .j35 F O L I J M,
  .j44 F Q I J M O, .j44 F Q I K G O, .j44 F Q I K J O, .j44 F Q I K M O, .j44 F Q I L G K, .j44 F Q I L G O, .j44 F Q I L J K, .j44 F Q I L J O,
  .j44 F Q I L M O, .j44 F Q J K M O, .j44 F Q J L G O, .j44 F Q J L M O, .j44 F Q K L M O, .j35 F Q I G J K, .j35 F Q I G J O, .j35 F Q I G K L
]
private def sp54 : List (OrigSpec) := [
  .j35 F Q I G M O, .j35 F Q I J K L, .j35 F Q I J M O, .j35 F Q K I M O, .j35 F Q L G I K, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J O,
  .j35 F Q L G M O, .j35 F Q L I J K, .j35 F Q L I J O, .j35 F Q L I M O, .j35 F Q L J M O, .j35 F Q L K M O, .j35 F Q L L M O, .j44 F R J K M Q,
  .j44 F R K Q I M, .j44 F R L Q G M, .j44 F R L Q G O, .j44 F R L Q I O, .j44 F R M O G I, .j44 F R M O G J, .j44 F R O Q I M, .j44 F S I L O R,
  .j44 F S I Q M R, .j44 F S J L M R, .j44 F S J Q M R, .j44 F S K Q M R, .j44 F S M Q I R, .j35 F S I G K Q, .j35 F S I J K L, .j35 F S I J K Q
]
private def sp55 : List (OrigSpec) := [
  .j35 F S I J L Q, .j35 F S I K O R, .j35 F S I K Q R, .j35 F S I M O Q, .j35 F S I M Q R, .j35 F S K I M R, .j35 F S L G I Q, .j35 F S L G J K,
  .j35 F S L G J Q, .j35 F S L G O Q, .j35 F S L G O R, .j35 F S L I J K, .j35 F S L I J Q, .j35 F S L I J R, .j35 F S L I K Q, .j35 F S L I L Q,
  .j35 F S L I M R, .j35 F S L I O Q, .j35 F S L I O R, .j35 F S L I Q R, .j35 F S L J K L, .j35 F S L J O R, .j35 F S L J Q R, .j35 F S L K O R,
  .j35 F S L K Q R, .j35 F S Q G I L, .j35 F S Q K O R, .j35 F T I G K L, .j35 F T I J K L, .j35 F T I J L S, .j35 F T I L Q S, .j35 F T L G L S
]
private def sp56 : List (OrigSpec) := [
  .j35 F T L I K S, .j35 F T L I L S, .j35 F T L I Q S, .j35 F T L K Q S, .j35 F T Q I L S, .j35 F T Q I Q S, .j35 F T S G I L, .j35 F T S I K R,
  .j35 F T S I L Q, .j35 F T S I L S, .j35 F T S J K L, .j35 F T S K Q R, .j35 F T S L Q R, .j44 G O I J J M, .j44 G O I K J M, .j44 G O I K K M,
  .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M, .j44 G O J K K M, .j44 G O J K L M, .j44 G Q I J M O, .j44 G Q I K J O, .j44 G Q I K M O,
  .j44 G Q I L J K, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q J K M O, .j44 G Q J L M O, .j44 G Q K L M O
]
private def sp57 : List (OrigSpec) := [
  .j44 G Q M O K M, .j35 G Q I J K L, .j35 G Q L K M O, .j44 G R I K M Q, .j44 G R J K M Q, .j44 G R K L O Q, .j44 G R M O K M, .j44 G R M O K O,
  .j44 G R O Q J M, .j35 G R O J K L, .j44 G S I K O R, .j44 G S I L M R, .j44 G S I L O Q, .j44 G S I L O R, .j44 G S I Q M R, .j44 G S J K O R,
  .j44 G S J L M R, .j44 G S J L O Q, .j44 G S J L O R, .j44 G S J Q M R, .j44 G S K L O Q, .j44 G S K L O R, .j44 G S K Q M R, .j44 G S K Q O R,
  .j44 G S L Q O R, .j44 G S M Q J R, .j44 G S O Q J R, .j44 G S O Q M R, .j35 G S I J K L, .j35 G S I M Q R, .j35 G S L J O R, .j35 G S L K O R
]
private def sp58 : List (OrigSpec) := [
  .j44 G T K L Q R, .j44 G T K S Q R, .j44 G T L S Q R, .j44 G T Q S O R, .j35 I O K J K L, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M,
  .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R K Q J M, .j44 I R L O J M, .j44 I R L Q J M,
  .j44 I R L Q K O, .j44 I R O Q J M, .j35 I R Q J K M, .j44 I S K Q M R, .j44 I S M Q J R, .j44 I S O Q J M, .j44 I S O Q M R, .j35 I S L J K L,
  .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M R, .j35 I S L K O R, .j35 I S L K Q R
]
private def sp59 : List (OrigSpec) := [
  .j35 I S L M O Q, .j35 I S Q J K L, .j35 I S Q J M R, .j35 I S Q K M R, .j35 I S Q K O R, .j44 I T L S J M, .j44 I T L S M R, .j44 I T Q S M R,
  .j44 I T Q S O R, .j35 I T L J K L, .j35 I T L J K S, .j35 I T L J Q S, .j35 I T L K M R, .j35 I T L K O R, .j35 I T L K Q R, .j35 I T L K Q S,
  .j35 I T Q J L S, .j35 I T S J K L, .j35 I T S J K R, .j35 I T S J L Q, .j35 I T S K O R, .j35 I T S K Q R, .j35 I T S L Q R, .j35 I T S L Q S,
  .j44 J Q M O K L, .j44 J Q M O K M, .j44 J R M O K L, .j44 J R M O K M, .j44 J R M O K O, .j44 J R M O L O, .j44 J R M O O Q, .j44 J S K Q M R
]
private def sp60 : List (OrigSpec) := [
  .j44 J S K Q O R, .j44 J S O Q M R, .j44 J T K S O R, .j44 J T K S Q R, .j44 J T Q S M R, .j44 J T Q S O R, .j44 K R M O O Q, .j44 K S L O O R,
  .j44 K S L Q M R, .j44 K S L Q O R, .j35 K S L M O Q, .j35 K S L O Q R, .j44 K T L O O R, .j44 K T L Q O R, .j44 K T L S M R, .j44 K T L S O R,
  .j44 K T L S Q R, .j44 K T Q S O R, .j35 K T L M Q S, .j35 K T L O Q R, .j35 K T L O Q S, .j35 K T L O R S, .j44 L T Q S O R, .j35 L T Q O R S,
  .j35 L T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))) (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56))) (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P D F G,P K L T,N I K O,N K L S,P F G L,P F G K],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k A K T,k F K L,k B M A,k F O E,k A A J,k B S G,k A I S,k A K S,k B K B,k B L T,k G A I,k J F E,k B S I,k A O O,k D S T,k B Q S,k A J R,k A K M,k G S S,k F J O,k F L S,k E R Q,k F D G,k D L L,k D T S,k G D B,k G G I,k D B I]), ([N G J L,P D E G,N D F G,N O Q R,N B D I,P K L T,N I L Q,N I K O,N G L M],[k A A A,k A A B,k A A M,k A A Q,k D J R,k B K L,k B K D,k B M A,k F O E,k F S L,k J G K,k E I G,k B L T,k D J M,k E B L,k E R Q,k J G L,k G M A,k E J B,k A D I,k F L E,k D D O,k I M T]),
  ([P D E G,N I L Q,N I K O,N O Q R,P K L T,N E K M,N D F G,N B D I,N G L M],[k A A A,k A A B,k A A D,k A A M,k A A Q,k D J R,k J M K,k B M A,k B Q O,k J J J,k D O J,k J G K,k E E I,k B K B,k B L T,k B Q M,k B M S,k B Q S,k F I R,k F R F,k F I M,k B A M,k A O I,k E B A,k E B K,k E D E,k E R K,k F I J,k F M M,k J D M,k D D T,k E K D,k J B Q]), ([N B D I,N O Q R,N I K O,P K L T,N E K M,N D F G,N G L M,P L Q S,P Q S T],[k A A A,k A A B,k A A I,k A A K,k A A Q,k B M A,k F O E,k F Q S,k D J T,k E E I,k B L T,k D J M,k D G K,k F Q B,k B M S,k F J E,k J M L,k D G F,k D G I,k I J K,k I K I,k E I G,k E J B,k J G L]),
  ([N I L Q,P J M O,P I L T,N F I J,P M O Q,P F M O],[k A A K,k A A R,k J G L,k I Q I,k D G A,k D T E,k F G G]), ([N D E G,P L Q S,P Q S T,P F M O,P K L T,N O Q R,N I K O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k B M A,k B Q O,k F Q S,k F S L,k J J J,k D A G,k D G F,k D G G,k D G I,k A A J,k B S G,k E K L,k D G A,k B L T,k G A M,k B Q M,k D G K,k F Q L,k F Q O,k G A I,k B S I,k B O K,k F J E,k B L I,k B Q S,k I K I,k B K E,k E J B,k E I G,k I Q L,k J M O,k F G O,k F T G,k D T S,k D Q D,k I O E,k F L S,k J A M,k D I M,k E L D]),
  ([P M O Q,N D F G,N I K O,P K L T,P G M O,P F G K,P D E G,P Q S T,N K L Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k J D R,k B M A,k B Q O,k J J J,k D O J,k A A J,k B S G,k E K L,k E T K,k F I R,k J A L,k B L T,k B Q M,k F S D,k G A I,k J L J,k B S I,k B O K,k F R F,k D F E,k G A M,k B Q S,k E B B,k J D Q,k E S S,k E T E,k J D M,k E B K,k F T G,k F R S,k D Q D,k I O D,k D F M,k D I D,k J B Q,k E L D,k E E A,k D A J,k G O Q]), ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B M A,k D A E,k J G E,k A A J,k G B B,k B S G,k E K L,k D G A,k D S A,k B L T,k D A D,k D A A,k F R B,k F T S,k G A I,k G A T,k J L G,k J M E,k B S I,k B T T,k J L M,k B L E,k D S I,k B T D,k B Q O,k F A K,k F R F,k F S L,k J J J,k B D Q,k B M S,k B Q S,k B T E,k B L M,k D S L,k G A D,k B Q M,k G A E,k B R L,k J M J,k J M G,k G A B,k J L J,k G A M,k J M M,k F D G,k G Q K,k E A M,k J M Q,k G Q L,k G S O,k E D E,k E D F,k J M R,k E E J,k E K D,k G S R,k J B Q,k D A L,k D O K,k E M G,k F R S,k D R A,k E B K,k G D M,k F I M,k G M A,k E I E,k F L E,k G B A,k I M T,k I B K,k D I F,k D J L,k E L D,k J F E,k J A L]),
  ([N K L S,P B D F,P K L T,P D F I,N I L Q,N D I K,N I K O,N E G O,N M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k D R K,k J J J,k A A J,k B S E,k J L L,k D S A,k F B G,k B S F,k E D F,k E E J,k F R F,k I Q E,k G S R,k J B R,k D S T,k D A L,k D S G,k J F E,k E L D,k J A L]), ([N D F G,N F G M,N I K O,P K L T,P D F I,N I L Q,P D E G,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k D D O,k D I F,k D O Q,k A K J,k G O R,k B M A,k F A K,k J G I,k J J T,k B S E,k A D I,k E F D,k B L T,k B R K,k E Q T,k J G J,k B M R,k E R Q,k F M J,k G S O,k E B A,k J M T,k F I K,k G A E,k I S Q,k J F O,k D Q F,k G D L,k D A L,k G S R,k B D R,k E E J,k E E M,k J M I]),
  ([P G M O,N I K O,N I L Q,N M O Q,P K L T,P F G J,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k B M A,k F F R,k F O E,k F Q S,k F R S,k F S L,k J G D,k J J T,k E K K,k A A J,k B S E,k J G K,k B L T,k D G K,k B J A,k J L G,k B S F,k J G J,k D R B,k E B L,k J D D,k F J E,k B T D,k J B R,k G M A,k D S K,k I K I,k G A D,k D S G,k F L E,k A S E,k I M T,k E A L,k D E M,k D K M,k J O A,k A K M,k F K L,k G G L,k J M J,k F L S,k G A E,k J I G,k D T S,k G D D,k G G I,k E R O,k G S S,k G T B,k D S S,k D A R,k J E E,k E M F,k E M K,k E K Q,k I B I,k I G K,k D T B,k J G A]), ([N I K O,P K L T,P D E G,N M O Q,N I L Q,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k B M A,k F O E,k F Q S,k F S L,k J J T,k B S E,k A I T,k D S A,k B L T,k D G K,k B S F,k J G J,k F R F,k F J E,k B M S,k J B Q,k I K J,k D S D,k D G O,k F R S,k J O B,k F J O,k E B K,k E D D,k E J B,k D L L,k G M A,k G Q L,k J L L,k F L E,k E R Q,k F D G,k D T I,k G D B,k F G K,k D B I,k I S Q,k G G I,k D T S]),
  ([P E G M,P K L S,P J M O,P D E G,P I L T,P G M O,N E I M],[k A A A,k A A B,k A A I,k A A K,k A A O,k A K B,k A T Q,k A A J,k A K A,k F I J,k G A I,k J B S,k I K M,k A O R,k F J M,k A J R]), ([N F J K,N B D I,N D I J,P G M O],[k A A A,k A A K,k A A O,k A A R,k A A J,k G A I,k D T T,k I O I,k G G I,k D K M]),
  ([N B D I,P B E J,P I S T,P D F I,P K L S,N D I J,P G M O,N E G M,P E G J],[k A A B,k J O F,k G G J,k F L R,k I S Q,k D B L,k E Q T,k G B T]), ([P F J K,P B D I,P I S T,P D F I,P D G J,P K L S],[k A A B,k F L R,k I S Q,k A K M,k A M G,k F B I,k A M F,k D A M,k E M K])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P A B D,P D F G,P Q R T,P F G L,N L S T,N I L Q,P B D I,P I S T,P I L S],[k A A R,k E M K,k E M F,k I G K,k I B I,k J G A,k D T B]), ([N A B D,P A E F,P E M O,P K L S,P E F J],[k A A A,k A A B,k A A K,k A A O,k G B O,k D A L,k A A J,k F D Q,k G A I,k G T M]),
  ([N G J M,P D F I,P F G L,N I L Q,P I L S,P E M O,P K L S,P G M O,P Q R T,N E G M,P K L T],[k A A A,k A A B,k A A K,k A A M,k A A Q,k A A R,k B A F,k F A J,k F O D,k G A E,k J J T,k J G K,k E I G,k D S D,k D G O,k B Q Q,k F R R,k F J M,k D R A,k E B K,k D L L,k J O G,k J O I,k D Q F,k D T S,k I O I,k D E M,k J O K,k G D L,k J O J,k D I F]), ([P D F I,P K L S,P J M O,N I L Q,P E M O,P I L S,P G M O,P Q R T,N E G M,P K L T,P I O R],[k A A D,k A A I,k A A K,k A A R,k A A J,k D S A,k F L M,k F R M,k B J S,k D S L,k J O L,k I O K,k J B S,k B E F,k F K G,k E Q S,k D D M]),
  ([P A B D,P K L S,P F S T,P B D F,N F G J,N A F G],[k A A B,k A A K,k A A O,k E L O,k D F L,k G D F,k A A J,k I G F,k F T O,k D K D]), ([P K L S,P I L S,P E M O,P J M O,P K L T,P D E G,N I L Q,P G M O,P Q R T,P I O R],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A R,k F O D,k F Q R,k F S K,k J J J,k J J T,k A A J,k J G K,k D S A,k D G K,k B Q Q,k F R M,k F J J,k B B T,k J O E,k J O M,k A K L,k A L G,k D I G,k G M A,k D Q F,k E B K,k J B K,k F M L,k F R R,k J F M,k D O K,k E T J,k J B S,k J O O,k D A L,k D A T,k G S F,k F B T]),
  ([N A B D,P L S T,P I L S,P E M O,N D I J],[k A A I,k A A K,k D B B,k D A L,k F D K,k G T F]), ([P B D F,P K L T,P A B D,P D F I],[k A A A,k A A B,k A A K,k A A O,k E L D,k F A K,k A A J,k J A M,k G D L,k G A I,k D Q G]),
  ([P K L T,P D E G,P J M O,N I L Q,N M O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J O D,k F O E,k F S L,k A A J,k B S E,k D S A,k B O E,k G A S,k J I Q,k B S F,k J G J,k B O D,k E E J,k E J B,k E K Q,k J O Q,k B S B,k F R K,k J O R,k J B S,k J B T,k D S D,k D S G,k F R S,k E B K,k G M A,k F L J,k J O S,k I O D,k I O E,k D I F,k D I M,k F K L,k F L S,k J F E,k J O F,k D S T,k E M F,k G T G]), ([N D I L,P D F G,N K L S,P F G K],[k A A I,k A A K,k A A R,k G O L,k G T G,k A A J,k D S T,k J F E]),
  ([N F J K,P Q R T,P A B D,N K L S,P L Q S,P B D I,P D E G,N D L M,N B D F,P G M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k B F A,k A A J,k B S G,k E E S,k G A I,k B S I,k E M B,k D T T,k I O I,k A S B,k D I F,k F I L,k J D B,k D S G,k J Q A,k A F S,k E M F,k E M G,k E M Q,k J I Q,k I E K,k G S S,k D S T,k J E R,k J F G,k J J K,k J I I,k E F G,k J I R,k J L S,k I B F,k E M R,k D T B,k I G R,k J F T]), ([P D I L,P F J K,P A B D,N K L S,P Q R T,N B D F,P J M O,P G M O,P I M O,P L Q S,P B D I],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k B R Q,k A F A,k A F S,k E M F,k B M A,k A A J,k D S A,k B R K,k E M Q,k B L T,k J I Q,k A K K,k E M M,k E M B,k B M R,k I A D,k I A F,k B F R,k B J L,k D I Q,k D S G,k A L M,k B E B,k I M T,k I O A,k J B Q,k D I F,k D I M,k D S D,k G S S,k I E Q,k F K I,k D S T,k E I B,k J E R,k J L S,k I I A,k E M R]),
  ([N K L S,P B D I,N B D F,N I L Q,P A B D,P J M O,P D E G,N M O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A F A,k J G I,k E K K,k A A J,k J L L,k B O K,k J L J,k E J B,k E J R,k E K Q,k E M I,k A Q M,k J Q B,k J Q D,k G O M,k G R A,k D I M,k B G D,k I O E,k D I S,k A L T]), ([P B D I,N B D F,N I L Q,N M O Q,P D E G,P A B D,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A R,k A F A,k J O T,k J Q E,k J G I,k E K K,k B S E,k D S A,k J I G,k B R R,k B O K,k B S F,k A K K,k E M F,k B T F,k G Q S,k G R A,k G R B,k G A D,k E D D,k B G D,k B J R,k D I S,k D S K,k A L T,k B E F,k I O D,k J B T,k D I F,k D S G,k G T G,k I B I,k F K K,k D S S,k D T B,k J E E,k J F S,k E K Q]),
  ([N F J K,P K L S,N B D I,N M O Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k B F A,k F O D,k A A J,k B S E,k D G A,k E E S,k J O F,k G A I,k B S F,k E J B,k D Q G,k D T T,k B Q S,k G A S,k A J E,k G G I,k D J R,k F J M,k D B I,k E R O,k D L L,k G D B]), ([P K L S,N B D F,P J M O,N M O Q,N B D I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J Q G,k B M A,k F S K,k J I G,k A A J,k D G A,k D S A,k F L R,k B L T,k D I G,k F T J,k D I M,k A K K,k F L D,k B Q Q,k I O E,k A F G,k I O A,k E Q S,k F G F,k B O E,k G A S,k A D B,k B O D,k E J B,k F L M,k I J O,k I J Q,k D D L,k F J M,k D L L,k G B T,k D B L,k G G G,k E B K,k F M L,k F R R,k D J E,k D D M,k J B S,k F K G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D F G,N B D G,P J M O,N D F J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A K M,k B M A,k A A J,k D S A,k D J E,k B L T,k J B S,k F K E,k F K G,k J B Q,k J I Q]), ([P G J K,N E J M,N A D F,N D F G,N B D I,N D I K,N G J M,N K Q R,P D E G,P F G J,P K Q S],[k G M I,k F R T,k D L B,k E D T,k G B D,k G G R,k D B Q]),
  ([P I L S,P F G J,N B D I,P D E G,N D F J,P F G M,P J M O,P D F I,N M O Q,N I L Q,N K L S,P F I L],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A K Q,k A E T,k A L F,k A M B,k E Q S,k F L J,k A A J,k B S E,k J L L,k B S G,k A I T,k D J M,k A D F,k J L R,k B S S,k J G J,k E J B,k E K Q,k J L Q,k F G F,k E J Q,k J L S,k F M F,k I O Q,k D D T,k E I K,k A J R,k J G O,k J G R,k J G T,k B T G,k B T I,k E K R,k B S M,k F L L,k F L F,k I J O,k I J Q,k D T J,k F O Q,k J Q K,k E B K,k E I B,k G G G,k F J Q,k D B L,k D L L,k G B T]), ([P E G M,P A E F,P F K L,P G M O,P D E G,N F K O],[k A A K,k A A O,k I A A,k I J S,k A A J,k E S O,k G E Q,k B R L,k E S G]),
  ([N G J K,P B E F,P D E J,N I L Q,P D F L,N D F J,N A D F,N M O Q,N E G M,P I J O,N I L S,N B D I,N D I J,N O Q R,N G K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D D R,k B K I,k J G I,k A A J,k J G K,k D S B,k E I L,k J I L,k J L J,k E B L,k B E M,k J I K,k G D A,k G G J,k E K R,k D F F,k D B L,k F M I,k G B T,k I R T,k D L O,k I E I,k I L E,k E S I,k G E G]), ([P D F I,N D F J,N I L Q,P D E G,P A B D,N M O Q,P F K L,P J M O,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A L F,k A L J,k D I M,k J Q F,k B M A,k A A J,k A I T,k D S A,k I M R,k I O E,k D J M,k J Q I,k B L T,k B S S,k A K K,k A M B,k J L L,k B S R,k A F G,k E J B,k B R S,k J Q J,k B R L,k D I D,k D I E,k D I F,k F M F,k F S D,k J Q L,k I O Q,k D J I,k J I L,k J I Q,k D J E,k A J S,k D J R,k I M T,k A J R,k F K B,k A L L,k E Q Q,k F G D,k F M E,k D E Q,k D K O,k J Q M,k B A F,k J Q O,k F I L,k D L B,k E B M,k E B Q,k E B R,k G B D,k J G R,k J G T,k J J E,k D B Q,k F M G,k I R G,k E E E,k B D D,k G K I,k G I M,k E M O,k E M R,k I E O,k I I J,k D T Q]),
  ([N E G I,P D G I,P F I J,P J M O,N I K M],[k A A A,k A A B,k A A D,k A A K,k A A O,k E B A,k B M A,k F S J,k E A R,k A A J,k B L T,k B R L,k I O R,k G M S,k F M F]), ([P F L O,P A B E,P D E J,P D I K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k A Q D,k B M A,k J G E,k A A J,k B S G,k B L T,k F Q D,k J L G,k B S I,k B T D,k B Q S,k F O M,k B R L,k F A B,k F M F,k G F F,k G M Q,k G O A,k D L L,k G D B]),
  ([P A B E,P F J O,N K L S,P Q R T,N G J K,P L Q S,N D F I,N E I J,N B D F,P J M O,P D E J,P D I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k D I G,k J Q S,k A A J,k J L L,k F S M,k D I T,k I O R,k B K J,k D F I,k D L G,k E I L,k A B T,k G B I,k E O T,k E R E,k I R J,k I R K,k E I B,k D O B,k J L S,k J A E,k E R F]), ([N D F J,P F K L,N B D F,P J M O,N I L Q,P A B D,N M O Q,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D I O,k J Q F,k J Q Q,k B M A,k J G I,k A A J,k B S E,k D S A,k J Q I,k D I G,k D I I,k B L T,k B R K,k J L J,k B S F,k A K L,k J L L,k F T B,k A E M,k E J B,k E K Q,k B M S,k D J R,k D J D,k A J M,k J Q R,k F J A,k F I F,k G G F,k J B Q,k D J E,k D L B,k A J R,k F I L,k J Q T,k D B L,k D B O,k I A A,k I K I,k E M M,k G I L]),
  ([P F I J,N E I J,P G M O,P D E G,N F K O,N A B E,P F K L,N B D F,P E G I,P J M O],[k A A A,k A A B,k I O M,k E T L,k F K T,k D F I,k G G F,k A D O,k D B L,k J Q M]), ([P E G M,P B E F,P F K L,N F K O,P G M O,P D E G],[k A A K,k A A O,k I J S,k I A A,k A A J,k F E K,k G I G,k B R L,k F D T]),
  ([N B D L,P E F I,P D I K,N K L S,P Q R T,P B E G,P J O Q,N I L Q,P F J K,P E G J,P B E J,P D I J,P B E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k G I J,k A G O,k G I E,k F E D,k B G Q,k G I M,k G I Q,k A A J,k J L L,k I Q F,k I Q G,k A L I,k B G O,k A I D,k E D T,k G K O,k B F M,k F O S,k J L S,k E D F,k F M D,k I O T,k J F A,k D M A]), ([P E F I,N G J K,P B E G,P F J K,P D F J,P A B D,N K L S,P Q R T,N E I J,P D I J,N I L Q,P B E F,N B D F,P G M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A M J,k A Q E,k B J B,k E R A,k F E J,k F L Q,k A A J,k F L T,k J L L,k A M I,k E G E,k F O R,k J L J,k B K J,k D M R,k E B L,k E M L,k F E E,k E I L,k A G M,k I M T,k J R E,k D D O,k E M Q,k I E Q,k I E R,k E I B,k E A E,k J L S,k E M R,k I I A,k I I K,k I I M,k J E R,k G K J,k D S T,k E D F,k I D L]),
  ([N G J K,N F I J,P J M O,P A B D,P B E G,P F J K,P D F J,N K L S,P Q R T,N E I J,N I L Q,P B E F,N B D F,P G M O,N B D I],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A M J,k B J B,k F L Q,k A A J,k F L T,k A M I,k E G E,k B R K,k E B L,k G G J,k G G K,k A Q B,k J R F,k F O R,k D T E,k D T J,k I A I,k G I O,k E M M]), ([P B D L,P F I K,N B D I,N E F J,P I J O,N E F I,P D F I,P A B D,N K L S,P Q R T,P I J M,N A B E,P D F J,P J M O,P L Q S,P L O Q],[k A A G,k A A I,k A A K,k A A M,k A J F,k E M Q,k E M M,k D T L,k A A J,k J L L,k I E M,k I A B,k I A E,k D B Q,k E A D,k J G O,k J G T,k J L S,k I E O,k E M R,k F L J,k D T Q,k I I M,k J I L,k I I J,k E A E,k G K I,k I D M,k E E E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N I L S,N I K M,P D F J,P J O Q,N B D L,P B E G,P D F L,N I L Q,N M O Q,N E G J,P I J O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k J I K,k B M A,k J G I,k A A J,k D S A,k E K R,k B L T,k J I L,k J L J,k E B R,k F M I,k J D J,k I R G,k G I I,k A K R,k E B A,k F K E]), ([N I K O,N E F I,P D F I,N M O Q,P I J M,N K L S,P D F J,P B E G,P D F L,N I L Q,N E G J,P I J O,N E K O,N A B E,P J M O,P B E I,N B D I,N E F J,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D T J,k D T M,k D B J,k B M G,k F L A,k B M A,k J G I,k A A J,k J L L,k A L O,k B M R,k B F D,k B L T,k B R K,k B S S,k J L J,k E K Q,k F M E,k B G O,k B S R,k J R I,k F L G,k G I G,k G I L,k G I O,k I J T,k D B Q,k G I M,k B D D,k E E E,k J R J,k B O Q,k F L J,k J L S,k B O F,k E D M,k D M I,k F L F,k F L O,k B S M,k E K R]),
  ([N E F I,P D F I,P F J K,N B D I,N M O Q,N A B E,N K L S,P J M O,P D F J,N I L Q,P B E G,N E G J,P B E I,P A B D,N F I J],[k A A B,k A A G,k A A K,k A A M,k A A O,k A M J,k D T M,k A S M,k D O G,k D T E,k D T F,k G M R,k A A J,k J L L,k A J G,k B S S,k F M E,k E K Q,k F K B,k J R K,k B F S,k F O R,k J G S,k J I Q,k I J Q,k B T G,k F L J,k D B Q,k B T I,k J L S,k G G R,k E K R,k E D T,k B S M,k F M A]), ([P I L S,P G J K,P J M O,P D E G,P E F I],[k A A B,k A A I,k A A R,k A I T,k A S A,k F G F,k F I I,k I M K,k J B S,k D S D]),
  ([N F I J,N A B E,P J M O,P D E G,P F J K,N M O Q,N B D F,N I L Q,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D I G,k J Q F,k B G Q,k B M A,k A A J,k A I T,k D B I,k J Q I,k B G O,k B L T,k A J A,k J L L,k J Q Q,k F J A,k E J B,k E K Q,k A M J,k E R A,k D B O,k F M E,k J R D,k D B L,k J R G,k F E R,k J R L,k A S A,k F E E,k J R M,k F E M,k J I Q,k I M T,k J B Q,k D D O,k D S D,k F K I]), ([N A B E,P F J K,N B D F,P J M O,P D E G,N M O Q,N I L Q,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k J Q F,k J R O,k A A J,k B S E,k D S A,k J Q I,k B E S,k F F E,k I M O,k B S F,k J L L,k F T B,k A I B,k J R A,k E J B,k B M S,k A E L,k A M J,k D J D,k F M E,k A J M,k J Q R,k F J A,k J R B]),
  ([N E G I,N I K M,P A B E,N A D F],[k A A A,k A A B,k A A D,k A A R,k E B A,k B M A,k D L A,k D S A,k B L T,k G B D,k F K E]), ([P B E G,N E I J,P A B D,P F J K,P D F J,N K L S,P Q R T,P J M O,N I L Q,N B D F,P G M O,N B D I,P F G J,P E G I,P A B E],[k A A A,k A A B,k A A R,k G G F,k E R A,k A G I,k F K T,k G B D,k J R G,k F K I]),
  ([N E F I,P B E F,P A B E,N F I J,P J O Q,P D F J,N M O Q,N E F J,P D F L,N I L S,N I L Q,P J M R],[k A A B,k A A G,k A A K,k A A O,k D T D,k D T E,k D T F,k A A J,k B L T,k J G R,k J I L,k J I Q,k F M G,k E A E,k D T J,k I E R,k E S I,k G E G,k G E S,k I L E,k G D I,k D L O]), ([P B E F,N F I J,N B D I,N E F J,P J O Q,N I L Q,P A B E,N I L S,P D F J,N M O Q,P D F L,N G J R,N B E G,P F K L,N F K O,P G M O,P D E G],[k A A A,k A A B,k A A K,k A A M,k A B R,k J R D,k A A J,k J G K,k D L E,k D T T,k B L B,k E O Q,k J R T,k E O A,k G B K,k I Q G,k E R L,k D M J,k D J O,k J I L]),
  ([N F I J,P J O Q,N B D I,N E F J,P G M O,N I L Q,P A B E,N I L S,P D F J,N M O Q,P D F L,N G J R,N B E G,P F K L,N F K O,P D E G],[k A A A,k A A B,k A A K,k A A O,k A A R,k J S A,k B M A,k D G D,k A A J,k D K M,k D K O,k B L T,k J I Q,k F G D,k I M T]), ([N I L S,P F J K,N I L Q,N M O Q,P D E G,P A B D,P J M O,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J Q F,k J R Q,k B G Q,k B M A,k J I G,k A A J,k B S E,k A I T,k D J T,k B G O,k B L T,k J L L,k B S S,k J I Q,k B S F,k F G L,k A Q F,k J R A,k E J B,k E K Q,k B S R,k D J R,k B M S,k A M J,k A M K,k E R A,k F M B,k F M E,k J R R,k A J Q,k F I F,k F J A,k A O I,k J B Q,k F M R,k D S D,k J R S,k D L B,k F I L,k B K I,k B K K,k E I L,k J S B,k F K T,k I O M,k G B I,k D L G]),
  ([P F I J,N A D F,P D E G,P A B E,N F K O,P J M O],[k A A A,k A A B,k A A D,k I O M,k F K T,k D Q M,k G B I,k A J M,k D L G,k F J A]), ([N L S T,N G J K,P F J K,N M O Q,P D F J,P L Q T,N K L S],[k A A G,k A A K,k A A M,k A A O,k B T I,k A A J,k J L L,k E K R,k B S S,k E K Q,k B S M,k J L S,k F M A,k E I B]),
  ([P L S T,N E F J,P A B E,P J M O,P I L S,P D I L,P D F I],[k A A I,k E R T,k F L J,k D T L,k I O E,k G B K,k D K S]), ([P E F I,P F J K,N M O Q,P D F J,N L S T,N K L S,N I L Q,P J M O,P D E G,P I L S],[k A A R,k J R M,k A I T,k J S F,k F G F,k E F A])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N B E G,P I L S,P J M O,P D E G,N E G J],[k A A D,k A A I,k D L B,k D L A,k J B S,k F I I]), ([P F J K,N B D F,P D E G,N M O Q,N I L Q,P J M O,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J Q F,k J R Q,k J S D,k B G Q,k E K K,k A A J,k B S G,k A I T,k D S A,k D J T,k J Q I,k B G O,k B O K,k F G L,k J L L,k J R A,k E K Q,k A M J,k E R A,k F M E,k J S E,k A L K,k J S G,k J L Q,k J S I,k D E Q,k D K O,k D T E,k D T K,k A B O,k E O B,k E O O,k I J T,k A I B,k E E D,k J G R,k B T G,k J S F,k F I L,k J S J,k G B D,k F K G,k F K I,k J B S,k D L R]),
  ([N L S T,N G K Q,P D I J,N F J K,P L Q T,N K L S,P Q R T],[k A A A,k B T I,k J L S,k E J A,k E F G,k F O I]), ([P I L S,P B E G,N I L Q,P A E F,P A B D,P D I J,N F J K,N K L S,P Q R T,P F G K,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B E K,k A R A,k A Q E,k B F A,k B M A,k A A J,k F O G,k J L L,k A Q T,k F O R,k D T T,k E B L,k D T J,k E S K,k E F A,k I Q D,k J S L,k E M R,k F O K,k G I J,k G I T,k J F A,k G B R,k D S T,k E Q B,k I Q E,k G K R,k E D F]),
  ([P D L O,P B I K,P A E F,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k B M A,k E S M,k J G E,k A A J,k B L T,k B F A,k A R K,k F G A,k J L G,k F D S,k F Q E,k D T J,k B T D,k A F O,k E J M,k F F T,k G B E,k B R L,k E M M,k E S G,k G I T,k G E M,k G B R]), ([P E G O,P L S T,P D I J,P J O Q,N E I J,P A B D,P L Q S,P B E G,P A E F,P E F J],[k A A A,k A A B,k A A K,k A A O,k A Q E,k A A J,k A Q D,k F O R,k E M L,k G K Q,k G K J,k J S O,k G K K,k E M Q,k E M R,k I F D,k I I K,k E D J]),
  ([P B D L,P G O Q,P D I J,P D F G,N G J K,P L S T,P A B D,P L Q S],[k A A A,k A A K,k A A R,k E M R,k E M Q,k A A J,k I I F,k I E L,k J E R,k D S T]), ([P L S T,P B E G,P E F J,P B E F,P D I J,P D F G,N G J K,P A B D,P L Q S,N O Q R,P J O Q,N E I J,P A E F],[k A A A,k A A B,k A A K,k A A R,k J S Q,k B M A,k A A J,k A S B,k E D F,k F O J,k F O K,k J S R,k G I F,k G I J,k I Q K,k J F A,k D S T]),
  ([N B D F,P A B D,N I L Q,P D E G,N M O Q,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J Q F,k J S K,k J G I,k A A J,k B S E,k J G K,k A I T,k D J T,k J Q I,k B F A,k J L J,k B S F,k B G S,k D T T,k J L L,k B F B,k D I I,k A S B,k E F K,k E J B,k E K Q,k A S M,k A J A,k F I L,k I O I,k J O F,k F J A,k J D B,k A S G,k D E M,k D I F,k D K M,k E R L,k D S G,k A S F,k G B K,k D B L,k J S M,k J S S,k E F B,k J L S,k G I E,k E F G,k E M Q,k I F B]), ([P E G I,P F I K,N D F K,P G J K,N O R T,P B D F,P L Q S,P A B D,P G I L,N K Q R,P J M O,N I K O,P D E G],[k A A K,k A A O,k A A R,k A J Q,k G M F,k G M G,k G M K,k A A J,k A J O,k E G G,k J B Q,k E L G,k E L I,k E L Q,k D S D,k I T Q,k J A G,k D J E,k I R F,k G R S,k J K S,k E B R]),
  ([N I L S,P G J K,P B D F,P G K L,P J M O,N D F K,N O R T,N L S T,P A B D,P L Q S,N K Q R,P D E G],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k E F B,k E G K,k B O T,k B M A,k A A J,k E J S,k D S A,k E K T,k J G K,k B L T,k J I Q,k B M R,k D Q B,k B E A,k J T A,k F S D,k E A R,k E A S,k E B A,k J J E,k J I L,k D R T,k A R G,k E M L,k D K F,k G S B,k G S J,k J A G,k E L T,k E L I,k D J D,k G M S]), ([N E G I,N D F L,P B D F,P Q R T,P A B D,P G J K,N M O Q,N L S T,N K Q R,N I L Q,N M R T,P I L S,N G I O,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k E B F,k I K D,k E A R,k A A J,k B S E,k D S A,k D G O,k E E D,k B S S,k J G J,k E T I,k G M Q,k J G R,k E D T,k B T G,k B T I,k E K R,k B S M,k F R T,k G D F,k D K B,k I A T,k I G G,k J B M,k E L O]),
  ([P G J K,N K Q R,P J M O,N I L Q,P D E G,P Q R T,P A B D,N M O Q,N L S T,N M R T,N O R T,N D L Q,P G K L,N D F K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J S T,k B T S,k G M G,k B M A,k J G I,k E K K,k A A J,k E J E,k D S A,k E J O,k A T K,k B L T,k B O K,k J L J,k A R R,k D G K,k J T B,k I A A,k B O Q,k J R M,k J S J,k D T K,k B G L,k B G K,k B G M,k E L I,k E L L,k G M O,k E D M,k B O A,k I B O,k E D S,k F R M,k J T D,k F E O,k J B S,k J D I,k B A F,k E D T,k D G O,k G M Q]), ([P I L S,P J K Q,N I L Q,P B D F,P A B D,P D E G,P E G J,N M O Q,N L S T],[k A A A,k A A D,k A A K,k A A M,k A A O,k A T L,k A A J,k B S E,k F I I,k B S S,k J G J,k E G J,k B T I,k E K R,k B S M,k F A L,k F S O,k G D L,k G M A,k D Q F,k E K T,k I Q F]),
  ([N K L S,N D L Q,P A B D,N L S T,N I L Q,N M O Q,P J M O,P D E G],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k E F L,k E I S,k J S T,k A A J,k B S E,k J G K,k J L L,k J L R,k B S G,k E L F,k J G J,k E K Q,k J L Q,k J L S,k J T E,k B K J,k E B K,k E I B,k E I M,k A T L,k J T F,k E F B,k E G K,k J I L,k E K T,k G M K,k D O T,k E L G,k I R J]), ([N D L Q,N L S T,N I L Q,P D E G,P A B D,N M O Q,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J S T,k J T G,k B M A,k E K K,k A A J,k B S E,k B S G,k D S A,k A B E,k F A J,k F S K,k J I G,k B L T,k B O K,k J G J,k G D L,k F R E,k D Q F,k I S Q,k J A D,k E L B,k E L I,k D Q D,k G M A,k E O O,k E B K,k J S J,k A I B,k F R R,k D L R,k J B Q,k J B S,k B O B,k B O E,k F T B,k G A S,k E T I,k F E O,k B O D,k D M E,k E K Q,k J O O,k F R M,k J B F,k J J M,k J J Q,k J T D])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N O R T,N K Q R,N D F L,P A B D,P G J K,N M O Q,N L S T,N E G I,N I L Q,P B D F,P I L S,P J M O,N E I O],[k A A D,k A A K,k A A O,k A A Q,k A A R,k E D S,k A A J,k B S L,k B T Q,k D S A,k E K Q,k B T O,k F R M,k J T D]), ([P O R T,P G I L,P A B D,P B D F,N E G I,P D J K,N L S T],[k A A A,k A A B,k A A D,k A A O,k A A R,k B M A,k J L R,k D S A,k B L T,k I G F,k F R E,k E L O,k E B B,k J B F,k J J O]),
  ([N K Q R,P G J K,N D F Q,N D F L,P A B D,P D E I,N M O Q,N L S T,N E G I,N I L Q,P B D F,P I L S,P J M O,N O R T],[k A A A,k A A B,k A A M,k J T J,k B M A,k I B O,k B L T,k B O A,k G M O,k E D M]), ([P G I L,P I L S,N M O Q,P A B D,N L S T,N I L Q,P J M O,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k B O Q,k B Q A,k F I I,k J S T,k J T I,k B M A,k J G I,k B S E,k J G K,k D S A,k B T F,k A T L,k A Q Q,k E M Q,k B L T,k A R L,k J G J,k B E G,k J A J,k G A D,k A T K,k E B L,k E M J,k A F F,k G I T,k E L L,k D G K,k A F L,k A M S,k D K B,k J T K,k J T L,k A R Q,k B R M,k I G I,k A R O,k F S F,k E L O,k E M S,k A Q A,k J B L,k A F K,k E K Q,k D J D,k G A S,k G M S,k E B B]),
  ([N G I L,P F L Q,N M O Q,P D E G,P A B D,P D L Q,N I L Q,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A Q Q,k B G G,k D Q T,k E G I,k J S T,k J B S,k B S E,k A Q S,k E S I,k F M G,k I G J,k E L A,k J G J,k A O K,k A D M,k G O A,k E L O,k A D K,k D E E,k J B M,k D D T,k E K Q,k G M T,k F T K,k E B K,k I O M,k G M A]), ([N L S T,P A B D,N M O Q,P J M O,N I L Q,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k J S T,k J T I,k B M A,k J G I,k A A J,k B S E,k A Q Q,k B L T,k A R L,k J L J,k J G J,k A Q S,k A R M,k E M Q,k A Q F,k A F D,k A F F,k A G A,k D M K,k A M O,k D K B,k B I O,k E L L,k A O A,k J T O,k B J D,k B J J,k G M K,k J T M,k G M L,k J T K,k J I G,k E B K,k J L L,k J T B,k E K Q,k J L S]),
  ([P G I L,N D F L,P J M O,N O R T,P D E G,P L S T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k G M K,k B M A,k A A J,k D S A,k A T L,k E A S,k B L T,k G A I,k F R K,k A T K,k J I L,k J I Q,k D G K,k E E F,k G M O,k B D E,k I K J,k G M Q,k D G O]), ([N I L S,N D I J,P D E G,N O R T,P J O R,N G I L],[k A A K,k A A J,k J E O,k J I L,k E D G,k G S K]),
  ([P G J K,P D G I,P A B D,P I L S,P L S T,N G J O,P F G J,N D F L],[k A A B,k G M T,k I M K,k D J F,k E T S,k G B L]), ([P J L S,P E G J,P B D F,P A B D,P D E G,P L S T],[k A A A,k A A B,k A A E,k A A I,k A A Q,k B M A,k E K L,k F A O,k F S R,k J G G,k G D L,k G M A,k D Q I,k E L D,k J A O]),
  ([N D F L,N O R T,P D E G,P B D F,P A B D,P L S T,P G M O,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J T R,k G A E,k G O A,k A A J,k E K O,k B J T,k D Q S,k J B S,k J L L,k G A I,k J G F,k E G S,k A J M,k D S D,k F J J,k B B R,k D I A,k A J K,k A T I,k E A Q,k E L K,k G T O,k B A F,k D G O,k G M Q,k B D E,k E E F,k F S A,k J T S,k J T T,k E B K,k G M L,k K A A,k J F A,k E D G,k G S K,k G T E,k F S T,k A L R,k G M A]), ([P I L S,N O R T,P B D F,P A B D,P L S T,P D E G,P J M O,N D L S,N F L T],[k A A A,k A A I,k A A K,k A A Q,k A Q T,k J A T,k A A J,k E K O,k A R A,k D T L,k J G F,k G T E,k J R M,k E D G,k E B K,k G O I,k K A A,k J F A]),
  ([N G I L,N F I O,P A B D,P D E G,P B D F,N O R T,N I L S,P J O R],[k A A A,k A A K,k J T S,k A A J,k E M A,k J E O,k A E T,k E D G,k G R K]), ([N G J K,N O R T,N F L S,P D E G,P B D F,P A B D,P F G L,N I L S],[k A A A,k A A K,k A A O,k A A Q,k B J B,k A A J,k E J S,k G A I,k J I Q,k B K J,k B J Q,k E I M,k E G S,k J I L,k J A A,k B M F,k K A E,k B E F,k E K T,k D O S,k G R K,k I T L,k E D G,k J E R]),
  ([N O R T,P Q R T,P B D F,P L Q S,P A B D,P J M O,P D E G,P L S T,P F M O,P L O Q,P G M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A B E,k K A B,k B M A,k A E E,k A A J,k E J S,k D S A,k A F F,k E L I,k E L J,k B L T,k E K S,k E M M,k E M R,k J A G,k A L A,k G T S,k I I L,k K A D,k B I J,k J A R,k J I Q,k K A F,k A T E,k J F R,k B M R,k B K D,k F I L,k D G R,k D O O,k B E L,k B K B,k B G O,k E O J,k E L F,k A J I,k A M R,k G R O,k I J T,k D Q L,k E D G,k D G O,k I S G,k J E O,k G R Q,k E K T,k E E F,k D Q A,k J F Q,k J I L,k B K R,k D F B,k D L S,k D Q O,k E A S,k I T G,k E L Q,k E S R,k J T A,k D J E,k J E K,k J A I,k J A S,k I A M,k J L B,k E B S]), ([P J O R,P G O R,P G J K,P A B D,P B D F,P O R T,P G I L,P D E G,P J M O,N I L S],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A B E,k B M A,k A A J,k F T Q,k D S A,k B L T,k J I L,k J I Q,k B Q R,k B E G,k E O I,k E A S,k J B O,k B M S,k B E F,k F I F,k G M K,k D L R,k E K T,k J E K,k E L I,k E L J,k D Q A,k I T G,k J A S,k J L A])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D F L,N J O R,N D F K,P A B D,N O Q R,P J M O,N I K O,N B F I,P F J O,N E F K,P E M O,P G O R,P B D F,P L Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k E L G,k E L I,k B M A,k A A J,k D S A,k B L T,k I T K,k J A G,k A I B,k E K S,k B E J,k B E Q,k I J M,k G R R,k B F K,k D L R,k D G O,k D I B,k D M B,k J B Q,k G R I,k E T F,k I R D,k B D O,k E E E,k G D F,k B D K,k D K G,k J G O,k I A Q,k J A I]), ([P D J O,P L Q R,P A B D,P B D G,N D F L,P J O Q,N G L Q],[k A A G,k I B A,k I B D,k F A D,k G F B]),
  ([P G O R,P G I L,N I L Q,N M O Q,N I L S,P J M O,P A B D,P D E G,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k J S T,k J T Q,k B K D,k B M A,k F I L,k J G I,k J I G,k A A J,k B S E,k J G K,k B L Q,k D S A,k A B E,k B K B,k B L T,k A S B,k A T K,k B R K,k J L L,k B S S,k F I T,k J I Q,k J L J,k B S F,k B L R,k B E G,k D T T,k D G K,k E E J,k E F Q,k E J R,k E K Q,k B S R,k A S I,k B M S,k B E F,k B E R,k E O Q,k K A G,k J I J,k E A Q,k E K T,k E L F,k K A I,k E L K,k D Q A,k D M J,k E B R,k E D J,k G T Q,k B E A,k E O K,k B B L,k F S D,k D G R,k B A T,k A J I,k K A J,k G M K,k G M M,k E A R,k E B A,k I K E,k E T F,k G M S,k D G O,k D J D,k G M Q,k E L T,k B D D,k B D I,k G S I,k E E E,k D I B,k J I K,k B D K,k E K R,k J G R,k F S G,k K A K,k D K G,k G D F,k G D K,k I R G,k G F G,k F A D]), ([N D F L,N G K R,N I L Q,N M O Q,N I L S,P G K L,N E G J,P A B D,P J M O,P D E G,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B L F,k G M M,k G M K,k B M A,k J G I,k J I G,k A A J,k B L L,k D S A,k D S M,k B B B,k I M F,k E A R,k E A S,k B L T,k J L L,k J I Q,k J L J,k I K E,k B B A,k J I L,k E E J,k E B B,k D G O,k E B R,k E T F,k G M S,k G M Q,k D J D,k B D D,k B D G,k E L T,k E E E,k G S I,k J I K,k D I B,k E K R,k B D K,k F S G,k J G R,k K A K,k D K G,k G D F,k G D K,k I R G,k G F G,k F A D]),
  ([N J O R,N D J O,N I K O,P A B D,N F L Q,P J O Q,P J M O,N E G J],[k A A A,k A A B,k A A D,k A A R,k D K G,k E B R,k B M A,k D S A,k I R G,k B L T,k D S D,k G D F,k J B Q,k E T F]), ([P J O R,N F L T,P Q S T,N D F K,P G O Q,N G O R,N F L Q,P G I L,P A B D,N D F I,N I L S],[k A A A,k A A D,k A A K,k A A J,k J I L,k D O T,k D Q O,k I R J,k E L Q,k J K S,k D J L,k J B B,k I A O]),
  ([P G I L,N I L S,P A B D,P J M O,N M O Q,P D E G,N I L Q,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k J S T,k K A L,k B K D,k B M A,k F I L,k J I G,k A A J,k B S E,k B S G,k D S A,k A B E,k B L K,k D S T,k J E J,k B K B,k B L T,k A T K,k J L L,k J I Q,k B S F,k B E G,k A B D,k E O I,k B L J,k B R L,k K A M,k E E J,k E J B,k B M S,k B E F,k B E R,k A D J,k E L G,k E L I,k E L J,k E K T,k E L F,k E S G,k J A G,k D Q A,k I A A,k G R O,k G R R,k E O K,k B A O,k B B F,k E D F,k D I B,k D G R,k B B E,k I T J,k A J I,k E K R,k I J T,k K A Q,k D G O,k E B R,k E D J,k G R Q,k B D M,k E E E,k B D K,k I R G,k I R K,k K A O,k D L R,k D M B,k I A Q,k J B Q,k J A I,k I R D,k J G O]), ([P E J O,P D E J,P B D F,P A B D,N D F K,N E K O],[k A A B,k A A K,k A A O,k G R Q,k B D D,k A A J,k G M Q,k J A G,k E L I]),
  ([N I L S,P G J K,P A B D,N M O Q,N I L Q,P J M O,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J S T,k K A R,k B K D,k B M A,k F I L,k J I G,k A A J,k B S E,k A B E,k D Q S,k J B S,k J D I,k B K B,k B L T,k J L L,k J E O,k J I Q,k B S F,k J D K,k B A G,k D S D,k B J I,k B M S,k B A F,k B A O,k I M K,k I M M,k D G O,k D G R,k E K T,k E L F,k F K B,k D Q A,k K A S,k E O K,k B A J,k E E E,k E D F,k J D J,k J E M,k E B R,k E K R,k J I L,k J K S,k D M D,k F T E,k E T L,k E G G,k G B L,k D J E,k D J L,k G M T,k I A O,k E L I,k J A I]), ([P G J K,P A B D,P J M O,P D E G,N M O Q,N I L Q],[k A A B,k A A D,k A A E,k A A I,k A A R,k J S T,k J T Q,k K A T,k E K K,k D S A,k J R M,k B O K,k F R K,k D T L,k D Q R,k J B S,k E T S,k J A T,k G B L,k E L J,k D J E,k G M T]),
  ([N I J O,P L Q R,P A B D,N D F L,N I L Q,N G O R,P D G I,P D E G,P E G J,P B D F,N O Q R],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A R,k G O A,k E G B,k D S T,k D J O,k G S K,k B R G,k E D F,k B R I,k I Q E,k B M I,k A M B,k D O S,k E T L,k G B L,k D J L,k I A S,k I B K,k F A D,k G F D]), ([N E G O,N A F L,P A B D,P E G J,N D I J,N I L Q,P D G O,N G O R,N O Q R],[k D L F,k E D F,k G G J,k I B K,k G F D]),
  ([P F I L,P D G O,P E G J,P D E J,P A B D,P D E G,N D F L,N I L Q,N E G M,N G O R,N O Q R,P L Q R,P I J O,P J O Q,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A O,k A M B,k B M A,k G O A,k A A J,k G M A,k B L T,k B F B,k I R K,k F T B,k F A D,k K B D,k G S D,k G S O,k E M B,k J Q S,k G G J,k D B L]), ([N F I L,N D F L,P D E G,N O Q R,P F G O,N I L Q],[k A A I,k A M A,k I Q E,k G T E,k E D F]),
  ([N D F L,P A B D,P D G I,P D E G,P E G J,P D E J,N I L Q,N O Q R,P J O Q,P B D F,P G M O,N J L S],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A R,k G M L,k G M Q,k A A J,k J G K,k B J D,k J F A,k I K M,k E G I,k D S T,k K B B,k K B F,k A M B,k K B E,k G M A,k D J L,k E T L,k G B L]), ([P F I L,N F L T,N M O Q,N G J K,P A B D,N O Q R,N F L Q,N F L S,P D E G,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k E K M,k E K T,k B J B,k A A J,k J G F,k E G E,k J A G,k D R A,k E B K,k B F O,k A O F,k G M A,k E L F,k E T L,k I R J,k I T L,k G R O,k G B L,k E I B,k J E R,k E D F,k J A I,k D J L,k I A O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P E G O,P B D F,P A B D,P D E G,N F J O],[k A A A,k A A B,k A A K,k A A O,k G R M,k A A J,k A F B,k G A I,k E M L,k G T L]), ([P A B D,P D E G,N I L Q,N M O Q,P J M O],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k J O T,k J S T,k J T Q,k K B A,k E K K,k A A J,k J G K,k D S A,k B S A,k B K J,k D R B,k E B L,k J D D,k E K S,k J L L,k A J R,k A O F,k K A A,k D S K,k E I L,k E J B,k K B G,k A F F,k E L G,k E L I,k E L J,k A F E,k K B I,k A I G,k B E F,k I Q G,k A E O,k K B J,k E D F,k I Q E,k D O R,k J E O,k J F A,k E M F,k G O I]),
  ([N O Q R,P B D F,P F G J,N F I L,P D E M,N I L Q,N E G O,N M O Q],[k A A A,k A A B,k A A K,k A A R,k D M G,k E D F,k E E J,k A A J,k A E O,k I Q E,k F D B,k D S T,k G R J,k G S L,k F A T,k G G L,k B L D,k F F S]), ([P B D F,N F I L,P D E G,N M O Q,P D E M,N K L T,P F G J,N I L Q,N E G O],[k A A A,k A A B,k A A G,k A A M,k A A Q,k A A R,k D M G,k D T M,k K B L,k B M A,k I M K,k J G K,k A E O,k A S A,k G A S,k J L F,k J L L,k J M B,k B L T,k E I A,k B M S,k F F Q,k B F Q,k F D F,k G G L,k G Q L,k G S R,k E D D,k B D R,k D F J,k E E L,k I M T,k E E M,k A D R,k B S T,k D O Q,k J E D,k J F O,k J K A,k E T A]),
  ([P O Q R,P D F M,P J M O,N M O Q,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k B M A,k G A S,k J L L,k J L F,k D G A,k B L T,k J Q I,k B M S,k F D F,k G Q K,k G T B,k E A L]), ([P K L S,P E M O,N A B D,P A E F,P D F J],[k A A A,k A A B,k A A K,k A A O,k J O K,k F L R,k A A J,k D T T,k G A I]),
  ([N F I L,N E G O,N I L Q,P J M O,P D E G,N M O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A R,k D T M,k E F A,k J O T,k K B K,k A A J,k B S E,k J G K,k A S I,k D S A,k D A L,k B S F,k J G J,k I O B,k B J S,k D S L,k B E F,k J B S,k J B T,k D S D,k D S G,k I M K,k K B M,k I Q D,k D A Q,k D A R,k D A S,k K B O,k E A Q,k E D F,k E E J,k E K Q,k I B J,k I Q E,k G T M,k D E O,k D S T,k G B E,k K B Q,k J E O,k J F G,k F D K,k J L S,k J S F,k E I B,k D T S,k F D R,k G B O]), ([N F J K,N A B F,P L Q S,N M O Q,N A B D,P F I L,P D E G,P G O Q,N F I J,N O Q R],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k E E J,k E J B,k E K M,k A A T,k D A I,k D A L,k A A J,k J G F,k D B I,k F J A,k B S S,k G A I,k D T S,k B S R,k B G S,k I O I,k A S B,k A S K,k E F K,k D B R,k D E M,k F I L,k F E F,k G B E,k G E B,k J I J,k F D B,k B K K,k G S L,k J I K,k J I L,k E K R,k B L D,k E Q J,k D S T,k G L Q]),
  ([P F G O,P B D L,P L Q S,N M O Q,P G O Q,P D F G],[k F K R,k I E L,k E K R,k F E B]), ([P G J M,P D F G,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k B M A,k J B S,k A A J,k D S A,k B L T,k F K G,k F K E,k J I Q,k J B Q]),
  ([P I L S,P F J K,N M O Q,N K L S,P D F J,N G J K,N I L Q,P F I L,P B F I,P D E G],[k A A D,k A A M,k F F I,k F L T,k J S F,k E B L,k E G J,k A T L,k F I I]), ([N F G O,N F I J,N A B D,P D F M,P F M O,N I L S,N G J R],[k A A A,k A A B,k A A K,k A A R,k A A J,k D E O,k D S T,k B L D,k J I L,k D T F,k G S M,k G B E,k F D B]),
  ([N B D F,N K L S,N M O Q,N E G O,N I L Q,P D E G,P J M O,N O Q R],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k J S T,k K B R,k E D F,k E F Q,k E K M,k J G I,k A A J,k A B F,k D A I,k D A M,k D A O,k D A Q,k D A R,k J G F,k B S S,k J L J,k F J A,k K D A,k F K T,k B S R,k D S D,k D B S,k K B S,k F K I,k A I F,k F M B,k E B K,k K D B,k A I E,k B K K,k A T J,k K D D,k F K S,k K B T,k D F G,k A F R,k G B F]), ([N B D I,N D F J,N K L S,P B D F,P F G O,P D E G,N E G O,N A B D,P J M O,N I K M,P L Q S,P Q R T],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A R,k D B B,k B R Q,k A A T,k A A J,k D S A,k A L I,k A O E,k G O A,k B R K,k D B M,k B D T,k A O F,k F B M,k F B L,k J Q R,k I R J,k I O Q,k G B F,k D F A,k D F G,k F E R,k I T K,k E I B,k F B O,k J L S]),
  ([P G O R,N G I K,P D I K,P B D I,P F G J,N F L Q,P Q R T,N K L S,P B D F,P D F L,N J O R,P F G O],[k A A K,k A A O,k B L D,k I S A,k A A J,k B R A,k B T G,k I T K,k B K K,k F B O,k I R F,k B T I,k J L S,k E K A,k E G G,k F D I]), ([N E G J,P I O Q,P B D I,P D E M,N D L Q,P F K L,N F L S,P A E G,P E G I,P E M O,N O Q S,P B D F,N F L Q,N I K O,N J O R,N G J M],[k A A A,k A A B,k A A K,k A A O,k A A R,k J M S,k I E J,k G S R,k E B R,k E B M,k B M A,k A A J,k D S D,k E K R,k A Q D,k B L T,k J A G,k I M S,k I R G,k I F G,k G R R,k F B D,k J K T,k J L J,k G B J,k G R L,k E E O,k G D T,k J A A,k E Q J,k I F K,k G L I])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P E G I,P B D I,P B D F,P F G O,P D E G,P L Q S,N O Q R,N E G O,P D E M,P F K L,N I K O,N J O R,N M O Q,N K L S,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A T S,k E D F,k E E J,k E K Q,k B M A,k F D B,k E G B,k B T F,k A A J,k E D R,k F B B,k G S R,k G T F,k B L T,k B R T,k A F S,k F I F,k G J A,k B R L,k J B Q,k F F K,k D O K,k G S E,k F B M,k K D G,k D F G,k E D G,k J L R,k F B O,k I T J,k E K R,k F E B,k K D I,k B A I,k G D E,k E E E,k G E A,k I R K,k E Q J,k G M A,k G L G,k F B D,k I O T]), ([N F L S,N E J M,P I M R,N O Q R,N F L Q,N E G I,P F I O,P F G O,P G O Q],[k A A D,k A A K,k A A R,k I T J,k E A R,k A A J,k D S A,k J A A,k E B I,k I R E,k J G T,k J I F,k E E B]),
  ([P B D I,P F G O,P B D F,N O Q R,N K L S,P D E M,P D E G,P L Q S,N E G O,P F K L,N M O Q,P J M O,P D E J,N I L S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k E D F,k E E J,k E J R,k E K Q,k B M A,k F D B,k B T F,k A A J,k D S A,k G T F,k B L T,k G S L,k B R T,k J I Q,k A F S,k J I L,k B R L,k B M R,k G S R,k K D J,k F D T,k G J A,k A S A,k E A R,k E B A,k I A B,k F F K,k D T I,k G S E,k I O O,k I O R,k F B D,k F B M,k E B G,k D D Q,k G R L,k I R D,k K D K,k E R F,k J J F,k J L S,k E E D,k J G O]), ([P F G O,N I L S,N K L S,P D E G,N E G O,N A B D,P J M O,P L Q S,N O Q R,P F K L,N M O Q,P B D F],[k A A A,k A A B,k A A K,k A A O,k E J R,k E K Q,k D A J,k D A L,k A A J,k K D L,k J I Q,k A E O,k B M R,k D M F,k K D F,k B F A,k F B J]),
  ([N I L S,P B D F,N K L S,P D E G,N E G O,N A B D,P J M O,P L Q S,N O Q R,P F K L,N M O Q],[k A A D,k A A K,k A A R,k E E J,k K D M,k D A L,k A A J,k D S A,k D S T,k G R J,k J E O,k F A S]), ([N E G I,P B D I,N A B D,P I L S,N D F I,N M O Q,N I L Q,P J M R,N O Q R,N K Q R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k E B F,k E E J,k E K Q,k F D B,k A T L,k E A R,k D A L,k A A J,k J G K,k D S A,k J O R,k J G O,k J G R,k J G T,k B S S,k E B L,k B T G,k B T I,k E K R,k B S M,k F R L,k F D I,k G S F,k G S R,k F B T,k F T A,k D A T,k G M E]),
  ([P B D I,P I L S,N M O Q,N I L Q,P J M O,P B E G,P D E G,N D F I,N O Q R,N K L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k B Q A,k K B K,k E E J,k E K M,k E K Q,k B M O,k F D B,k B O M,k A A J,k B S G,k B T F,k D A J,k D A L,k J G F,k B M Q,k A L G,k J O R,k B S S,k B R T,k G R L,k G T F,k D Q F,k J L Q,k J L R,k J L S,k B R L,k A F S,k F D T,k I A B,k E E D,k K D Q,k F E M,k F E O,k F E Q,k E G G,k E G J,k J B S,k J D L,k E G S,k B T I,k G S I,k E T T,k F F J,k E K R,k B S M,k F D I,k G S R,k F T A,k B E S,k G D O,k G G K,k D D T,k E B K,k G M E]), ([N K L S,N O Q R,N E G O,P J M O,N M O Q,N I L Q,P D E G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k E E J,k E J R,k E K M,k E K Q,k K B K,k K B R,k K D E,k B M A,k J G I,k A A J,k D S A,k B B D,k J G F,k A A T,k D A I,k D A L,k A E D,k B F E,k J L J,k D B L,k F J A,k B G O,k K D O,k F B F,k F E F,k A K L,k K D R,k A S K,k G R J,k D B D,k D T S,k F O R,k F B J,k B M R,k K D F]),
  ([N O Q R,N E G O,P D E G,P J M O,N M O Q,N I L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k E E J,k E K M,k K B K,k K B R,k K D S,k B M A,k A A J,k J G K,k A I T,k D S A,k J G F,k D A J,k D A L,k F O D,k F S K,k J I G,k B L T,k F J M,k D B B,k F G F,k B D E,k F D F,k D E Q,k E E E,k G S R,k K B Q,k B O E,k D A Q,k B O D,k F B F,k F R M,k G M A,k G S F,k E B K,k F M L,k D A T,k G S G,k F B T,k J D J]), ([N E G O,P D E G,P J M O,N M O Q,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A Q,k A A R,k K B K,k K B R,k K D T,k B M A,k B S E,k D S A,k A A T,k G A S,k J L F,k J L L,k B L T,k J G J,k D B I,k D B M,k B M S,k F S K,k J I G,k F R E,k F E F,k J B Q,k D T I,k D S D,k F F F,k F R R,k G G K,k E B K]),
  ([P O Q R,N A B D,P D E G,P E G O],[k A A A,k A A B,k A A G,k A A M,k B M A,k G A S,k J L L,k B L T,k G S O,k F O D,k F D F,k D B B]), ([N D F J,P D F I,P I L S,P J O Q,N I L Q,N A B D,P D E G,P E G O],[k D A Q,k G R M,k F B F,k I Q G]),
  ([P K L S,P G M O,N A B D,P E M O,N I L Q,P D E G,P E G O],[k A A A,k A A B,k A A K,k A A M,k A A R,k K E B,k F S K,k J I G,k D A J,k J G K,k F J M,k B D E,k B A J,k E E E,k G M A,k K E D,k F L R,k K B Q,k I O I,k D E M]), ([N G J K,N K Q R,P D J K,P G M O,N A B D,N K L S,N M O Q,P D F J,P L Q T,N L S T],[k A A K,k A A O,k A A R,k E I B,k B T I,k J S F,k A A J,k E K R,k B S S,k F Q D,k B S M,k D T T,k I O I,k F D R,k D E M,k G B O]),
  ([P I K O,P D F J,P I L S,N M O Q,P D F I,P J M O,P D E G,N I L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K B K,k K E A,k A A J,k G A S,k J G K,k B O E,k J G S,k D A I,k F I T,k F O R,k E E J,k E J B,k E K Q,k G T L,k B O D,k B L K,k A Q E,k K E E,k B T G,k F J J,k D S J,k J O R,k A T T,k J L S,k F I I,k K E F,k J B S,k B E K,k D S D,k F B J,k F K I,k D A M]), ([P G J K,P D F J,N A B D,P J M O,P F G K],[k A A B,k A A R,k B E K,k F B J,k D A M,k F K I,k K D A,k D S D])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P F J K,P D F J,P J M O,P D F I,P I L S,P D I L,N K L S,N M O Q,N A B D,N G J K,P L Q T],[k A A B,k A A I,k A A K,k J S F,k D A F,k F D K,k F L J,k F G L,k D T L,k I O E,k G B E,k D E R]), ([P D F J,P D F I,P I L S,P J M O,N M O Q,N I L Q,P D E G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K B K,k K E A,k K E G,k F K T,k A A J,k B S E,k J G K,k D A I,k D A K,k G T E,k K E B,k F I T,k B S F,k G T L,k F J A,k F K B,k E E J,k E J B,k E K Q,k B L K,k B M S,k B A R,k K E E,k D S J,k K E I,k B A B,k A T J,k F I I,k E G J,k K E J,k B E T,k I O I,k D T I,k D E M,k G B E,k F D K,k J L S,k K E F]),
  ([P D F I,P I L S,P D E G,P J M O,N I L Q,N M O Q],[k A A A,k A A E,k A A I,k A A M,k K B K,k K E A,k K E K,k E K K,k J G K,k K E B,k D A Q,k K E D,k B O K,k F B F,k E I L,k D T K,k B K J,k J R M]), ([P G J K,P I L S,N M O Q,N I L Q,P D E G,P J M O],[k A A B,k A A D,k A A G,k A A K,k A A O,k B Q A,k K B A,k K E A,k K E L,k B K D,k F I L,k A A J,k B T F,k D A K,k K E B,k B K B,k J S J,k F T M,k F K B,k E E J,k E J B,k B R L,k B A R,k K E E,k G I K,k K D R,k F D T,k D B B,k A O E,k I A I,k I A G,k E A R,k D F A,k G B F]),
  ([N L S T,P F I J,P B D F,P L Q S,N G J K,P D E G,P E G K,P Q R T,N K L S],[k A A A,k E I S,k J L S,k G M M,k E I B,k F B M,k I R J]), ([P I L S,P D E G,N M O Q,N I L Q,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B Q A,k K B K,k K E A,k K E L,k K E M,k A A J,k J G K,k D A K,k G T E,k K E B,k D A O,k E B L,k F K B,k I F T,k E E J,k E J B,k E K Q,k G M A,k B A R,k B G K,k K E E,k K E O,k F B O,k J O R,k G O A]),
  ([P D F L,P F J O,N E I J,P J O Q,P F I J,P L S T,P B D F,P L Q S],[k A A K,k F B O,k F B M,k A A J,k I R K,k J A E,k E D J]), ([N D F L,P D I K,N A B D,P E M O],[k A A A,k A A B,k A A K,k A A O,k B M A,k G O A,k D A L,k A A J,k B L T,k D B B,k G S E,k F D E,k G J A,k B R L,k F F K]),
  ([N D F J,N F I K,P Q S T,P D I K,P B D I,P D F K,P L Q S,P J O Q,N F J M,P D E G,P E G O],[k A A E,k A L Q,k D D R,k G R M,k E E S,k A D I,k I Q A,k G E A,k G L G,k E Q J]), ([P B D F,N D I J,P J O Q,P Q S T,P B D I,P L Q S,P D E G,P E G O,P D E M,N J O R,N O Q S,N I K O,P J M O,P G M O,P D F I],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k A A R,k J M S,k G S O,k B M A,k G T E,k B R A,k B S G,k A L L,k B L T,k A F S,k B Q T,k F B D,k F E B,k I M T,k I O A,k I E D,k D E M,k D S R,k K E T,k J F L,k A F B,k F B J,k E E O,k D T S,k I F L,k I F O,k G D D,k G L J,k G E A,k E Q I]),
  ([N D I J,P J O Q,P L Q S,N A B D,P D E G,P E G O,P J M O,P E G J,N M O Q,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k D B B,k G S K,k K E B,k B M A,k J I G,k B T F,k G T E,k D A F,k D A L,k A A J,k J I K,k E F Q,k E J B,k B L T,k B R T,k A F S,k J I L,k J I Q,k E K R,k B R L,k G S O,k F E B,k F D T,k A F Q,k G J A,k I E D,k G T S,k F D S,k F F L,k I R K,k G M A,k K F A,k D A M,k D A Q,k D A R,k G T R,k I E R,k D E M,k D S R,k E A E,k J F L,k G B O,k G D D,k E A O,k G E A,k I F M,k E Q J,k G L J]), ([N F I K,N B D I,N A B D,P G M O,N I K O],[k A A R,k D T J,k I M T,k G B E,k D E M]),
  ([P F I J,P J O Q,P E G O,P D F L,P D E G,P L S T,P L Q S,P F J K,N A B D],[k A A A,k A A B,k A A K,k F K T,k D A I,k D A O,k F J A,k F B J,k K E R,k G R M]), ([N G J K,P L S T,P J M O,P D E G,P E G O,N A B D,P L Q S,N M O Q,N I L S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K E B,k B O T,k B J B,k G A E,k B T F,k A A T,k A A J,k E E J,k E J B,k J G K,k E G E,k B R T,k D B I,k J I Q,k B K J,k E B L,k B R L,k G S O,k E I L,k K E S,k K F B,k F D B,k K F D,k B F A,k F E E,k K F E,k A L I,k D T E,k E R A,k I A I,k A B B,k F D T,k D B S,k G I O]),
  ([P J O Q,P B D L,P L Q S,N M O Q,P E J O,P D E J,N G L S,P G J O],[k F J S,k I E I,k E K R,k F E B]), ([N G J M,N O Q S,N E G J,P D E M,P B D I,P E G O,N D L Q,N F L S,P E M O,P F K L,P B D F,N F L Q,N I K O,N J O R,P I J M],[k A A K,k D F A,k E B O,k A E J,k J I E,k I E G,k K D I,k A T T])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P Q S T,P I J M,N F L O,P J M O,N O Q R,N E G J,P D E M,P B D I,P E G O,N F L S,P E M O,P F K L,P B D F,N F L Q,N I K O,N J O R,N E J M,P D E G,P L Q S,P B D L,N K L T],[k A A K,k A A M,k A A O,k A A R,k J M S,k F E B,k A A J,k J M D,k I E D,k J A G,k K F I,k I O L,k J E I,k D S F,k B D L,k J F K,k E E G]), ([P F I K,P B D I,N E J M,P D E G,N O Q R,N M O Q,N F L O,P J M O,N E G J,P D E M,N F L S,P E G O,P F K L,P B D F,N F L Q,N I K O,N J O R,P L Q S,P B D L,N K L T,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k E E J,k E J R,k B F M,k B E T,k B M A,k B T F,k A A J,k D S A,k I T R,k B L T,k F T I,k J A G,k I O O,k K B K,k F B D,k B R L,k G R O,k A A T,k D D Q,k D O S,k G R K,k D B K,k G D T,k K F J,k J A A,k E Q G,k E K R,k B Q E,k I T T,k E G R,k J G T,k G K S,k E E D,k E B G,k E B J,k J J G,k I T F]),
  ([N F I K,P G J O,N I K O,P J M O,P F G K],[k A A R,k I M S,k B E B,k D S D,k J B Q]), ([P I J M,N E G J,P D E G,N M O Q,P J M O,N A B D,N F L S,P E G O,P F K L,P B D F,N I K O,N J O R,P L Q S,P B D L,N K L T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k B A K,k K E B,k B I Q,k B T F,k D A J,k D A L,k A A J,k B R A,k A S B,k E J M,k G A D,k F I T,k J A G,k E A A,k B I L,k B R L,k B L K,k I O M,k F B J,k F D T,k D S J,k A L I,k I A B,k K F L,k D B B,k K F K]),
  ([P L S T,N A B D,N M O Q,P L Q S,P D E G,P J M O,P E G O,N K L T,N I L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k K E B,k B S A,k K F F,k B M A,k E K K,k B T F,k A A T,k D A J,k D A K,k D A L,k A A J,k D S A,k E E J,k E J R,k B K D,k F I L,k B L T,k J G G,k B R T,k F I T,k F K B,k J I Q,k B K B,k A S B,k B A J,k B A K,k D B K,k B R L,k B L K,k B A R,k E A B,k F J T,k D S J,k B A L,k G I K,k G J D,k G M M,k B G O,k K E I,k K F L,k F F A,k F D T,k F F K,k D A Q,k K F G,k I O O,k F B D,k F B M,k F B O,k G R K,k K F M,k B J F,k E A R,k D F A,k G T T,k G B F,k G E R,k E G R,k I T T,k E K J,k K D I,k E S J]), ([N I J M,N E F I,N A B D,N L S T,P Q R T,P D E G,P L Q S,N K L S,P D F L,P B E G,P E G O,P D I K,N G I M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k D T E,k E I S,k E J K,k J L S,k B J F,k E A R,k D A K,k A A J,k J L R,k F F E,k F K T,k F E M,k F K B,k F O R,k G K M,k D A O,k E G G,k B A R,k B J Q,k F B M,k K E O,k E G S,k F E R,k I S B,k D F A,k G B F,k G E E,k G L G,k E Q I]),
  ([P I J M,P D E G,P E G K,N L S T,P D I K,P B D L,P Q R T,N A B D,N K Q R,P J M R,N I L Q,P J M O],[k A A G,k A A I,k A A K,k J G O,k J G R,k J G Q,k A A J,k B T G,k F E A,k F D T,k B T I,k I E A,k I A I,k E J A,k D B B,k F D I]), ([P D E G,N I L Q,N M O Q,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k J O T,k K B K,k K E A,k K E Q,k B M A,k J G I,k A A J,k B S G,k D S A,k A A T,k D A J,k D A K,k K E B,k J I G,k B L T,k B S S,k F I T,k J I Q,k J L J,k D B I,k F K B,k E E J,k E J B,k E J R,k E K Q,k B S R,k G S O,k K F O,k B A R,k B A S,k B R S,k K E S,k E I S,k J L Q,k J L R,k J L S,k B R L,k D F S,k F M F,k A D T,k I O O,k G D R,k F D T,k I A A,k I A B,k D B L,k E E D,k K F R,k B J F,k K F Q,k D S D,k F E E,k I M S,k K F D,k B A K,k E I L,k F D B,k K F B]),
  ([P G M O,P D E J,P B D I,P A B D,P E G M,N E I K],[k A A I,k A A K,k A A O,k I K I,k I K K,k A E I,k A A J,k G G T,k J I Q,k A K G,k E M F]), ([P B D F,P K L S,P A B D,P D F I],[k A A A,k A A B,k A A K,k A A O,k E L B,k F A J,k A A J,k I S Q,k G D L,k G A I,k D Q G]),
  ([N I J M,P B D I,P A B D,P L O Q,N M O Q,P E G M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k B M B,k E M A,k B M A,k A E J,k D G A,k B L T,k G Q J,k G Q G,k E M B,k B B J,k B B L,k E A L,k D G O,k D G R,k A K D,k K F T,k B L O,k E J B,k E J D,k E J E,k G A S,k J L L,k B S Q,k G T B,k F S K,k G A E,k B S T,k B F J,k D O S,k D T E,k J M I,k B F I,k K G A,k E J F,k D I M,k D J A,k F L R,k I T D,k I R R,k F G K,k J K A]), ([N I K O,N B D F,P L O Q,N D I K,P I J O,P I J M,N M O Q,P J M O,P E G M,P D F I,P D E I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k B M G,k G S T,k D G A,k B M R,k B F T,k G Q K,k D I R,k A S F,k E A L,k A L M,k G T B,k I M T,k I O A,k D J A,k B L O,k E J B,k D I M,k G A Q,k J L L,k G T A,k G A E,k B I G,k J M I,k B I F,k E J F,k G A O]),
  ([N B D F,P B D I,P A B D,P E G M,N M O Q,P L O Q,P I J O,P J M O,N D F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A F A,k K G B,k B M A,k A E J,k A A J,k B L T,k E M B,k K G D,k G A S,k J I Q,k E J B,k E M F,k I K K,k A K G,k A K I]), ([P I K O,P B D I,P A B D,P E G M,N M O Q],[k A A G,k A A I,k A A K,k A A M,k A A O,k A E J,k A A J,k G A S,k J I Q,k E J B,k E M F,k I K K,k A K G,k A K I]),
  ([P B D I,P A B D,P L O Q,P J M O,N M O Q,P E G M,N D F G,N G K M,P D G K],[k A A A,k A A B,k A A G,k A A K,k A A M,k K G B,k K G F,k E I T,k B M A,k A E J,k B M I,k B M S,k B L T,k K G E,k E M B,k G Q M,k G T D,k B B L,k D G R,k A K D,k I K I,k B L O,k E J B,k F T K,k J L L,k I O M,k G A E,k K G A,k J M I,k D Q A,k E J F,k E T O,k G A O,k G D G,k D K E]), ([P O Q R,P F K L,N M O Q,P J M O,P E G M,P A B D,N B D J,N B D I,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k F T K,k G A G,k J L L,k D G A,k D K D,k F O D,k G A E,k J Q I,k F G R,k E S D,k D J M,k J M I,k E L F,k I J S,k G S B,k B L O,k D E J,k E J F,k G A O])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P K L S,P E I K],[k A A A,k A A B,k A A K,k B M A,k F Q R,k B L T,k D G K,k F J D]), ([P E I J,P I J M,P L O Q,P A E F,P J M O,N E F J],[k A A A,k A A B,k A S L,k I J D,k I O R,k E S Q]),
  ([P D E I,P B D F,P G M O,P A B D,P E G M,N D F K,P E I K,P D I K],[k A A A,k A A B,k A A K,k A A O,k A K E,k B M A,k A A J,k A J I,k B L T,k I J S,k G M O,k J A G,k E L I]), ([P B D F,N E F J,N B D I,P L O Q,P J M O,P A B D,P G M O,P E G M,P E I K,P D I K,P F K L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A B E,k I J R,k E L F,k A E D,k A E E,k A A J,k K G L,k A B Q,k D G K,k I J D,k K G K,k A J L,k D J M,k A J K,k E L I,k J A E,k J A G,k E G B,k G S A]),
  ([N L S T,N F K Q,P F I M,N G I M,P Q R T,N K L S],[k A A O,k A A Q,k J L S,k B S G,k I R S,k J L Q,k E G Q]), ([N K Q R,N J Q S,P J M R,N K L T,N J O Q,N G I M,P F I M,N F K Q,P F G M],[k A A M,k I R S,k E G O,k E G Q,k J K T,k J L D,k J M D]),
  ([P M R T,N J O Q,N K L T,P J M R,N J Q S],[k A A M,k J M S,k J L D,k B T R,k J M D,k J K T]), ([N F L S,P E F K,P F I M,N O Q R,N G I M,P J M R,P A B D,P Q R T,N K L S,P E I M,P L Q S,P B G J,N B D F,N G K O,P F I J,N F L Q,P F J Q,P F J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A R,k J M S,k A T R,k F S L,k J A F,k A A J,k D G A,k E G D,k J A E,k I T M,k E G B,k I R K,k E I L,k K G R,k B K I,k G K G,k E G Q,k G I S,k I S F,k I T S,k E M Q,k E J G,k I D Q,k I D S,k K G O,k I M E,k E M R,k I I E]),
  ([P E F K,P F J Q,N G I M,P Q R T,N K L S,P E F L,P L Q S,N O Q R,P J M R,P A B D,N B D F,N G K O,P F I J,P F I M,P F J O,N G J M,N D E I,P B G I,P F K L],[k A A A,k A A K,k A A R,k D G M,k D G A,k E Q L,k F I A,k G B G,k I R J,k D D B,k K G S,k B I M,k F I B,k K G O,k A T F,k F G S,k F I E,k E K A]), ([N D E I,N G J M,N B D F,P Q R T,N K L S,P B G I,P E F L,P E G M,P G M O,N G I M,P L Q S,N O Q R,P J M R,P A B D,N G K O,P F I J,P F I M,P F K L,N E F J],[k A A A,k A A K,k A A O,k A A Q,k I J R,k D G D,k D G M,k A A J,k B T M,k F I A,k E G M,k I R J,k I L A,k K G T,k I J S,k F M E,k J A G,k E Q M,k F I B,k G B G,k J L S,k D D B,k E I B,k G G O]),
  ([N I J M,P F I M,P E G M,N O Q R,P F G M,P F I J,P A B D,P Q R T,P G M O,N B D F,P L Q S,P E I K,N B F I,N G K O,P F K L,N E F J,N B D I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k J M S,k K G J,k D J M,k B M A,k F S J,k F S L,k B J G,k D M L,k E G A,k D G D,k A A J,k G O A,k B L T,k B R L,k B J F,k F M F,k I K B,k F I A,k K I A,k F J A,k B B K,k D F I,k D L G,k I K F,k B B J,k G E F,k A G J,k E O F,k G G M,k G I L,k F O L,k I R K,k D B Q,k F M E,k E M Q,k B R J,k E E E,k I J S,k E D K,k G K F,k I D Q,k K G O,k E M R,k I G Q,k I I E,k I I G,k K G Q,k K G R,k B R M,k E D Q,k E Q I,k I S F,k I T E,k G L M,k E J G,k I M E]), ([N D F I,N I K O,P E G M,P A B D,P L Q S,N G K O,N B D I,N D F G,P L O Q,P J M O,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k D Q B,k A E S,k D J R,k B M A,k B T F,k D Q E,k A A J,k D G A,k B F A,k A Q D,k B L T,k G A D,k F G L,k E M L,k B F O,k B R L,k K G I,k E J B,k E K Q,k I K I,k K G M,k D I F,k D I G,k D I J,k K I B,k I O R,k F G T,k F M F,k I J D,k G M O,k D G K]),
  ([N I K O,P A B D,P L Q S,P E G M,N M O Q,P J M O,N B D I,N D F G,N G K O,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k D J R,k K I D,k B M A,k F T T,k B T F,k A A J,k B S G,k D G A,k A E T,k A L L,k F K T,k B L T,k G A D,k A J A,k D I D,k D I F,k J Q I,k F M E,k B R L,k J L L,k I O L,k E J B,k E J R,k I J S,k I K I,k I M T,k I O J,k F J E,k F G D,k D E Q,k D K O,k D T E,k I J O,k G E Q,k G I G,k F L M,k E S G,k E M Q,k B Q E,k I A D,k I E O,k D T R,k D T O,k J G T,k E I J,k E I K,k J I F,k J L Q,k J M D,k E M R,k J J G,k I G T]), ([N B D F,P E G M,P G M O,P I L S,P I O Q,P O Q S,N F I J,N D F G],[k A A I,k A A K,k A A R,k D I G,k D I F,k D G A,k F L L,k I O D,k I J O,k F G F]),
  ([N I L Q,N M O Q,P J M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k K F S,k J G I,k E K K,k A A J,k B S E,k J G K,k A E G,k A I S,k D A G,k D G F,k D G G,k D G I,k B R K,k B O K,k J L J,k B S F,k F Q O,k B L I,k D J I,k K G G,k D J S,k K I E,k B O B,k B O E,k F Q T,k F T B,k G A S,k J G S,k J I Q,k B O A,k B O D,k D G L,k B F B,k B T M,k E J B,k E K Q,k A K F,k F J J,k I K K,k I K M,k B T G,k I K O,k E Q O,k F J I,k I G A,k E I I,k B T I,k E K R,k K I F,k A E O,k A E T,k E L O,k G L T,k G M D,k J B M,k B G K,k D D L,k E L I,k I L D,k A J K]), ([P D E I,P E G M,P G M O,N M O Q,P I L Q],[k A A A,k A A B,k A A I,k A A K,k A A O,k B M A,k I K K,k J G E,k A A J,k B L T,k B B S,k F J G,k J L G,k J L J,k B T B,k F J B,k E K R,k I K I,k F J K,k J J D])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D E I,N F I J],[k A A K,k A A R,k D G K,k D G A,k A S L,k A J D,k A S M]), ([N L Q S,P G J K,P J M O,N M O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k B M A,k J G E,k A A J,k D S A,k B L T,k J L G,k J L J,k B T B,k F R D,k F R Q,k J D T,k E K R,k D S D,k F R O,k J B Q,k J J D]),
  ([N D F I,P D E G,N M O Q,P B D F,P J M O,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k K F S,k A L K,k D D Q,k G M A,k K I J,k D Q E,k J G E,k A A J,k D S A,k B G I,k F T F,k B S S,k G A I,k J L G,k B G F,k D Q G,k E B L,k B T D,k K I K,k F T I,k E R E,k E T R,k F J G,k F R J,k F T G,k B R M,k A D S,k I K L,k J B S,k E K R,k D G O,k D F M,k B S M,k G M Q,k F R T,k E D T]), ([N O Q R,P O Q S,N D I L,P F G K,P D F I,P B D F,P E G J,P D E G,N M O Q],[k A A I,k A A K,k A A M,k G O I,k E E J,k E K Q,k G T E,k B S O,k G T F,k E D F,k B S M,k D A L,k J E T,k E L B,k K G A,k K A A,k I S O,k J F D,k J L S,k G O J,k E D B]),
  ([P O Q R,N D I K,P E G I,P G M Q,N G J K,N M O Q,P D E G,P L O Q,P D F I,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k B L O,k F Q F,k G A G,k G A S,k J L L,k I A A,k E I A,k G A E,k K G A,k J M I,k D A L,k G S R,k B D R,k D F J,k E E L,k E E M,k A D R,k B S T,k J E D,k J F O,k J K A,k E T A]), ([P L Q S,P D E G,P B D F,P D F I,P I L Q,N M O Q,P G M Q,N G J K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A E T,k F B E,k B J B,k B M A,k B O L,k A A J,k B S E,k F D J,k D T L,k E G E,k G A I,k B S F,k G T E,k A S A,k A Q J,k D R B,k E B L,k J D B,k K I O,k G O I,k D S G,k E D F,k E E J,k K I M,k G T F,k E K R,k D A L,k B T K,k F A R,k E L D,k B T I,k A E A,k G F J,k J A Q,k K A A,k G D M,k I A S,k J F A,k D J L]),
  ([P A B D,P K L Q,P B D F,P D F I],[k A A A,k A A B,k A A K,k A A O,k E L A,k F A I,k A A J,k I Q T,k G D L,k G A I,k D Q G]), ([P G M O,N F I J,N M O Q,P J M O,P B D F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k K I J,k K I G,k E K K,k J G E,k A A J,k K I I,k B O K,k G A I,k J L G,k D G I,k K I L,k F B E,k D T K,k I O D,k I O E,k A S A,k D S Q,k F I G,k J B S,k D S D,k I M K,k K I Q,k B T B,k J L J,k E E K,k F F O,k K I R,k G G L,k D A L,k A L E,k G T M,k A M L,k F D O,k D B F]),
  ([N G M O,N M O Q,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k D R F,k E D D,k E E Q,k E J B,k K I G,k B M A,k B S E,k B S L,k G A S,k J L F,k B O L,k B L T,k J D S,k B M S,k B M K,k A O T,k F O S,k D J Q,k G Q L,k G Q Q,k D A G,k K G G]), ([P B D F,N A B D,N M O Q,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K I G,k K I T,k B M A,k D A L,k A A J,k K I S,k B M E,k B F B,k F S I,k F S K,k B F L,k F T B,k J L J,k J L L,k B G F,k E E J,k F B M,k G S R,k K E S]),
  ([P L Q S,N A B D,P G M O,P I L Q,P D I L,P D F I],[k A A I,k A A R,k F D J,k F L I,k D T L,k I O D,k G B E,k D E M]), ([N A B D,N M O Q,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k K I G,k K I T,k K J A,k D A L,k A A J,k D A O,k D A Q,k D A R,k G A I,k K B O,k B Q Q,k E E J,k G T F,k G T M,k K J B,k J L J,k F D O,k F L Q,k D T S,k I O I,k G B O,k D E M]),
  ([N B D I,N B D F,P I L Q,P J M O,P B E J,P K L Q,N E G M,P G M O,P E G J],[k A A A,k A A B,k A A I,k F O A,k F S I,k G G J,k J O F,k D I G,k D B L,k F L Q,k D I M,k G B T,k I O E,k E Q R]), ([N L Q S,N M O Q,P J M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k K I G,k K I K,k K I T,k K J D,k E K K,k J G E,k A A J,k B S E,k B O K,k G A I,k J L G,k J L J,k B S F,k B Q Q,k E B L,k B T B,k B Q L,k F Q Q,k F S I,k J D B,k E K R,k D G K,k K I S,k D S G,k G A K,k K I I,k D I G,k B A D,k D G I,k D G O,k F J L,k D L L,k K J E,k E M E,k G R A,k B G D,k D I S,k A L T,k I O D,k D I F,k F K J,k G T G,k J Q A,k E D A,k D S T,k J I T,k J F G,k E M J,k I D A]),
  ([P B D I,P D F G,P A B D,P I L Q,N M O Q,P L Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A R,k E M E,k G A A,k E K K,k B T F,k B S E,k D S A,k G T G,k G A D,k B S F,k F K F,k D S S,k D T A,k J B T,k J D A,k D S G,k D S K,k G O L,k J Q A,k E I Q,k E I R,k J E E,k G A E,k E K Q,k B T I,k J K F,k E K R,k E M K,k B L S,k I G K,k I G L,k J G A,k D T B]), ([P D F I,N E G M,N M O Q,P J M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k E D D,k K I G,k K J D,k K J F,k F K T,k E K K,k D G I,k A A J,k B O T,k B T F,k F L I,k K I S,k B O K,k B S S,k G A I,k G A D,k D T L,k I O D,k B Q Q,k J R M,k D I F,k D K M,k E B K,k K J G,k D J S,k E R S,k F Q A,k F Q B,k G B K,k B R M,k E K R,k D B L,k E I B,k B S M,k G G J,k F O I])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N B D F,P D E G,N K Q R,N G J M,P K Q S,P E G I,N D F I],[k A A A,k A A B,k D I G,k G G F,k F S O,k D L B,k E I B,k F I L]), ([N E G M,N M O Q,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k K I G,k K J D,k K J F,k K J I,k E K K,k D G I,k A A J,k D S A,k B T F,k D Q E,k B O K,k B S S,k F R J,k G A D,k B G I,k E T R,k F T F,k F T G,k E B D,k J B S,k B G F,k B R M,k E K R,k G B M,k B A F,k B S M,k D D L,k K J J,k E L G,k K I L,k G M Q,k F S O,k E D T]),
  ([N M O Q,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A R,k K I G,k K I T,k K J F,k K J K,k D G A,k I K K,k K I I,k A J D,k D G K,k I K S,k I J D,k B G F,k F I A]), ([P L Q S,P E G M,N D F I,P I L Q,P A B D,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k G A A,k B T F,k D Q E,k A A J,k D G A,k D S A,k G A D,k B G I,k E T R,k F T F,k F T G,k G A I,k F R J,k B G F,k B R M,k B Q Q,k J B S,k F I A,k B A G,k I J D,k I J B,k D G K,k E I B,k F J G,k I K K,k E J E,k J L O,k J L T,k J B I,k F S O,k D I G,k G D G,k E L O,k D K B,k I G G]),
  ([N B D J,P M R S,P I J M,P J M O,N D F K,P Q S T,P F I Q,P A B D,P B D F,P K L Q],[k A A A,k A A B,k A A K,k A A O,k A A J,k G A I,k D K D,k E S B,k I B Q,k E L L,k E L M,k J A K,k J B E,k G S B,k J J A,k D E K]), ([N G M O,N L Q S,P F I Q,P A B D,P J M O,N D F I],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k J M S,k B M A,k D Q E,k J G E,k A A J,k B L R,k B S G,k E J E,k B L T,k J L G,k J L J,k E J G,k B F O,k B T D,k F S I,k J G I,k G A D,k D D Q,k D I G,k D O S,k B R L,k A B A,k E R B,k J M F,k E O M,k K J O,k G D G,k E T M,k F A A,k D M E,k J J B]),
  ([P E G M,P I L Q,P J M O,N D F I,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k K J M,k B M A,k D Q E,k A A J,k D G A,k B L T,k B G I,k J L J,k B F O,k K J Q,k F Q Q,k F S I,k F G Q,k I K K,k D G K,k D I G,k I J S,k I B M,k J A K,k E L L]), ([P K L Q,P B D F,P A B D,P J M O,P D E G,N D F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A B E,k B M A,k F S I,k J G I,k D Q E,k A A J,k D S A,k B L T,k G M A,k E O M,k G A I,k F R D,k A I B,k B Q Q,k E B L,k F R Q,k D L R,k J B Q,k J B S,k J I Q,k E T G,k J A J,k G D F,k E L L,k D K B,k I B Q]),
  ([P B D F,P I L Q,P A B D,P J M O,N D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k A B E,k K J R,k B M A,k D Q E,k A A J,k B S G,k E K L,k D S A,k D G I,k B G I,k F T F,k G A I,k B S I,k B O K,k K J S,k B G F,k B Q Q,k E I Q,k J L J,k E L G,k E O R,k E T R,k F R J,k G M M,k D Q R,k J B S,k J B T,k G B L,k D F D,k D L D,k D J E,k G M T,k E B K,k G D J,k G J B,k F S Q,k E I E]), ([P I L Q,P A B D,P J M O,N D F I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k K J L,k K J R,k K J T,k A A J,k D G A,k A F A,k D I G,k D I K,k F S I,k F S S,k B G F,k J L J,k D J M,k E A R,k F I A,k G O A,k G G F,k I J D,k E R E,k D B L,k D L G,k G B I]),
  ([N B D F,N I J M,N D F I,P L Q S,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k A F A,k D I G,k D I J,k B J G,k E A R,k A A J,k D G A,k D J M,k F S J,k B J F,k E G L,k G G F,k G O A,k B R L,k I R L,k D L B,k F M F,k E R E,k F I A,k F M G,k F M I,k I J B,k I J D,k B R M,k D L G,k E I B,k G B I,k F O I,k D B L,k J L T,k I K B,k E J E]), ([P G M O,N D F L,P E G I,N I K O,N E I K,P M O Q,N I L Q],[k A A K,k I K I,k J D M,k D G I,k G M K]),
  ([P G I L,N G J K,P O R T,P L Q S,P F L Q,P A B D,P B D I,P L S T,P D G L],[k A A A,k A A B,k A A G,k A A O,k A O L,k G A E,k B T F,k E M F,k G F D,k B R T,k F A D,k F A E,k B R M,k J L T,k E I B,k J I I]), ([P F L Q,N I L Q,P M O Q,N I J M,P A B D,P D G L,N K L S,N I K O,P D G J,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A B E,k E L G,k B M A,k J G I,k E A R,k A A J,k G M T,k G O A,k B L T,k J L J,k D J M,k E O R,k A E I,k G J E,k K K D,k E J E,k J L R,k K K E,k E G I,k F A D,k G F D,k G F I,k I B L,k G G B,k D K K]),
  ([P A B D,N D F I,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K A,k B M A,k D Q E,k A A J,k E K L,k D G A,k D S A,k B R E,k J G I,k J G L,k B L T,k B F E,k B E E,k B R B,k J L J,k B J G,k B M B,k D O S,k D Q M,k E A R,k B F O,k F S E,k K K B,k B J F,k E G L,k D Q A,k E T L,k F G B,k F S K,k A E D,k E L E,k E L F,k B F A,k F T B,k G B L,k F E J,k D J E,k D J J,k K K F,k I R J,k I R K,k I R L,k E G B,k A S S,k G G A,k J K S,k A S R,k D K K,k D G M,k I A L,k I A R,k I B B,k F J A,k E L I,k E L J,k D L G,k I T Q,k J A E,k J A F,k J A I,k J B B,k E D K,k E D M,k E G G,k I T M,k E O F,k F E M,k J L E,k D B L,k E J E,k I J R]), ([P D F L,N F L Q,N D F I,P J M O,P L Q S],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A L S,k K J L,k K K G,k B M A,k A A J,k B S G,k B R E,k I R M,k D A G,k D A I,k D A J,k D A L,k D A O,k B L T,k G A I,k B S I,k B R B,k A J B,k F J A,k F J R,k A F F,k B Q Q,k A S K,k B B I,k A F E,k A S T,k D T S,k E D O,k E A M,k F B J,k I R L,k F B Q,k G Q A,k A M D,k E D E,k D B E,k I R I,k F D B,k F D J,k A L D,k J G L,k J G M,k D B A,k D O S,k D Q M,k D Q A,k F F E,k F S K,k I R J,k I R K,k F B R,k D B T,k D R I,k G S L,k J D G,k J K S,k E E L,k I T Q,k J L R,k E O S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F L Q,P L Q S,N D F I,P J M O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k K J L,k K K G,k K K I,k D Q E,k E K L,k D A G,k D Q J,k I R Q,k F T F,k G Q F,k J G L,k E D E,k E A R,k J D M,k G M K]), ([N I L Q,P G M O,N D F L,P D E G,P J M O],[k A A D,k K F S,k J D M,k J G L,k G M K,k E A R]),
  ([P G M O,P L Q S,P J M O,N A B D,P F I L,N D F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k G A A,k G O A,k B T F,k D A G,k D A J,k D A L,k A A J,k B S G,k D S A,k J D R,k D B B,k G A D,k K K K,k G M Q,k G A I,k B S I,k G M M,k E T R,k F D J,k F R J,k F T F,k F T G,k B Q Q,k A D S,k G T F,k J B S,k J B T,k B R M,k E E L,k D F M,k D F D,k E D T,k J L T,k F R T,k F S O,k E B K,k G D J]), ([P L Q S,N D F I,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A Q,k K J L,k K K G,k K K J,k D Q E,k D A G,k D A J,k D A O,k F J R,k F B M,k G O A,k K K L,k E D E,k B A E,k G Q I,k G M A,k F S S]),
  ([N D F I,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A R,k K K G,k K K M,k B M A,k J G E,k A A J,k D S A,k D A G,k D A L,k B L T,k G A I,k J L G,k J L J,k A K L,k B Q Q,k B T D,k F R D,k F S I,k J G I,k G A D,k G M A,k B R L,k E B K,k F M K,k F R Q,k J D T,k D A T,k D O K,k J B Q,k J B S,k B O E,k J J D,k F B S,k B O D,k F R O,k F R M,k J M F,k G S F,k E E L]), ([P I Q S,P B D G,P G K Q,P K L Q,P F G K,P Q S T,P A B I,P D F I],[k A A E,k E Q E,k F L O,k G L F,k I Q R,k D R E]),
  ([N D F L,P G M O,N L Q S,P J M O,P D E G],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k J M S,k K J F,k K K O,k K K K,k B M A,k A A J,k B S G,k E K L,k F I S,k A L R,k A M B,k G A I,k J L J,k B S I,k D R M,k G T I,k G T K,k D T L,k I O D,k I O G,k B Q Q,k B Q L,k F F O,k B G E,k A S A,k D S R,k D I S,k B Q K,k F I G,k K I R,k J B S,k J B T,k D A L,k D B A,k D S D,k D S G,k G S E,k F R Q,k B D S,k D F K,k E E L,k D R A,k E B K,k E E O,k A D R,k J M F,k F D A,k G B S,k G A K,k J E S,k J F F,k K K Q,k J E Q,k J I T,k E S T,k J L R,k J J S]), ([N I Q S,P D E M,P K L Q,P D E G,N D I K,P J M O,P G M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k J M S,k K J L,k K K O,k B M A,k B Q L,k J I T,k D R J,k B Q F,k A A J,k B S G,k D S A,k F I S,k B Q K,k F L B,k J J D,k J I A,k F R D,k G S R,k I M T,k E B B,k J B Q,k B D S,k D F K,k E E L,k D S R,k D S D,k E E O,k A D R,k J L R,k F R Q,k J E Q,k E B K,k E S T,k E T D,k J J S,k J E S]),
  ([P Q S T,P F G K,P M O Q,P D E M,P K L Q,P D E G,P G M O,P I Q S,P B D I,P D F I],[k A A A,k A A B,k A A E,k A A Q,k A A R,k J M S,k F D M,k F L O,k B Q L,k I D B,k I Q R,k I Q S,k G A K,k B D S,k E D A,k D S R,k E E O,k I D A,k J F F]), ([N F G M,P E M O,N A B D,P K L S,P D G M,N G J M],[k A A R,k A L D,k B E O,k D E M,k A M M,k K B Q]),
  ([N G J M,N A B D,P D F I,P G M O,N D L O,P D E G,N L Q S,P M O Q,P I Q S],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k A A R,k I A A,k B O S,k A A T,k D A L,k A A J,k E I G,k D S D,k B O O,k B Q A,k D B L,k G A I,k J L J,k B T D,k B Q Q,k F O A,k F R Q,k G A B,k G A D,k B K F,k D B B,k D M Q,k E B K,k B R L,k D S G,k K K T,k B T J,k J M F,k E E L,k G T M,k F D O,k A F I,k G B Q,k D B A,k D F D,k F E S,k E I S,k K L A,k F K Q,k I O D,k D A M,k F B E]), ([N A B D,P G M O,P J M O,P D E G,N L Q S],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J D,k K K O,k B M A,k J G E,k D A I,k D A J,k D A L,k A A J,k E K L,k D S A,k B L T,k F J A,k F J R,k J L G,k J L J,k B O K,k A K K,k B B I,k B T D,k F O A,k J G I,k E D O,k G A D,k D B B,k B R L,k F D D,k F D L,k K K S,k A Q M,k D B G,k F D T,k K L B,k F M O,k J B S,k D A T,k F B S]),
  ([P G J M,N B D F,P J M O,N F L O],[k K D A,k I O Q,k D I D]), ([P G M O,P D E G,P J M O,N L Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K O,k K K R,k K L D,k B M A,k J G E,k A A J,k E K L,k F I S,k G A I,k J L G,k J L J,k G A L,k B Q Q,k B T D,k J G I,k K I R,k G A D,k B R L,k F M F,k K L E,k B A F,k B K F,k B K M,k D S D,k D G O,k D S G,k D S K,k F R Q,k F J L,k E B K,k D L L,k K J E,k E M E,k A L T,k I O D,k D I F,k G T G,k J Q A,k D S T,k J I T,k J F I,k E M J,k I D E]),
  ([P I Q S,P B E J,P K L Q,P Q S T,P D I Q,P D F I],[k A A A,k A A B,k A A K,k A A O,k A A R,k E S A,k F D M,k F L O,k F O A,k A A J,k I Q T,k G D B,k G A I,k D B I,k D T T,k G G I]), ([P D E G,N L Q S,P J M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k J M S,k K K O,k K L F,k B M A,k J G E,k A A J,k B S G,k E K L,k B K S,k B L R,k D R G,k E D E,k E J E,k B L T,k G A I,k J L G,k J L J,k B O K,k B L A,k E J G,k B Q Q,k B T D,k F L B,k F O A,k J G I,k G Q S,k A O R,k G A D,k G Q I,k A Q R,k A J R,k B R L,k F J L,k J M F,k D L L,k K L G,k J J A,k J J B,k J J D,k G Q L,k I O A,k E R M,k F D D,k E A D,k G D B,k G G I,k D B I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N B D I,P B E J,P K L Q,P E F J,N I K O],[k A A A,k A A B,k A A R,k D J R,k B M A,k F O A,k B L T,k G G I,k E R M,k D B I,k G D B]), ([N I Q S,N B D F,P K L Q,P J M O,P F G M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k J M S,k K K O,k B M A,k B Q L,k F Q Q,k G A A,k J I T,k B Q F,k A A J,k B S G,k D G A,k B L T,k B Q K,k D G K,k K L I,k J J D,k B S I,k J I A,k F L B,k F J B,k D A G,k B M S,k D T J,k I M T,k I O A,k I K J,k B L R,k E J E,k D I M,k D G O,k E J G,k J L R,k F L Q,k F J L,k D T S,k D L L,k F G M,k K L J,k E M B,k G Q K,k E A M,k G T B,k D J B,k I S I,k I S J,k F G J,k J J S]),
  ([P B D I,N L Q S,N B D F,P F G M,P D F L,P A B D,P I Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k J M S,k A F A,k B O S,k E M J,k A A J,k B S G,k E K L,k D G A,k B Q A,k E M F,k J L J,k B S I,k B O K,k I D F,k D R M,k B Q L,k G Q R,k I O D,k I O F,k E A M,k B L R,k E J E,k D I Q,k G T J,k E J G,k J M F,k I D I,k D J B,k G A K,k E A I,k I S L,k I B S]), ([P Q S T,P K L Q,P I Q S,P D I Q,P D F I],[k A A A,k A A B,k A A K,k A A O,k K L G,k F K T,k A A J,k K I J,k G A I,k F J K,k D L M,k I L Q]),
  ([N L Q S,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J F,k K K O,k K L I,k B M A,k J G E,k A A J,k E K L,k D G A,k A I S,k D A G,k D G E,k D G F,k D G G,k D G I,k B L T,k J L G,k J L J,k B O K,k F Q M,k F Q O,k B T D,k F Q I,k J G I,k K I R,k B J E,k G A D,k B J M,k D I F,k E G L,k B R L,k K L K,k F L K,k B G D,k D I S,k K L L,k D J S,k A Q R,k K L M,k J M F,k E G S,k E J E,k F L M,k I O D,k I J O,k F G E]), ([P F G M,P G M O,P I Q S,P J M O],[k A A A,k A A B,k A A I,k A A K,k A A R,k K J L,k K K O,k K L O,k I O D,k D G A,k I Q S,k F K T,k F L I,k F G I,k J G L,k D T E]),
  ([N I L Q,P J K Q,N B D I,P A E F,P B E F,P F M O,P J M O],[k A A A,k A A B,k K I G,k K K O,k K L O,k I Q I,k J G L,k F K T,k D J M,k D T E,k I F B,k G B E,k G I E,k E M Q]), ([P G M O,P D I Q,N B D I,P J M O,P I Q S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K O,k K L O,k K L Q,k B M A,k D J T,k A A J,k E K L,k A E T,k A S G,k D E M,k D K M,k G A I,k B O K,k D I F,k A S F,k E A M,k B Q Q,k K D A,k D S D,k F K I,k E B K,k J D O,k K L R,k A Q O,k E R S,k F L I,k F Q A,k K J B,k D T K,k E M Q,k G B K,k D B L,k G G J,k G I J,k F O J,k E I E]),
  ([P I L Q,P K Q S,N B D I,P J M O,P E G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k K J L,k K K O,k K L O,k D J T,k A A J,k D G A,k F Q M,k A E T,k B T F,k F L I,k E R S,k F Q A,k G A I,k D S D,k G A D,k I O E,k B Q Q,k I M K,k B R M,k D I M,k E I B,k A J E,k F M A,k F O I,k F J Q,k D T S,k D L L,k G G I,k G D B,k D B I]), ([N G M O,N Q S T,P J M O,N B D I],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k B K S,k K I T,k K K O,k B M A,k B L R,k B S G,k D O A,k E D E,k E J E,k J E G,k D G A,k B L A,k F K T,k B L T,k B L Q,k B S I,k J L T,k D S I,k A I I,k B A G,k D S T,k K L T,k J G L,k J G M,k D J M,k D T E,k D J Q,k A L F,k F O D,k F O I,k F G D,k J L K,k J L R,k E J J,k I O T,k F O S,k I I I,k E I B,k G I S,k K E I,k E M R]),
  ([P G M O,N B D I,P J M O,P I Q S],[k A A D,k A A I,k K J L,k K L S,k D J T,k J D E,k A Q R,k A Q G,k J G L,k D J M]), ([P A B E,P L Q R,P M O Q,P I M O,N I J M,N A D I,N I K Q,P B E I],[k A A A,k A A B,k A A G,k A A Q,k B M A,k B L T,k E O F,k I L J,k D L Q,k G F R,k G G D,k I F F,k G F A,k E S I]),
  ([N I K Q,P A B D,P L S T,P M R S,N B D J,N I J M,P M O Q,P I M O,N A D I,P B E I,N F I K],[k A A A,k A A B,k A A Q,k A A R,k D E E,k E E T,k I Q B,k A F M,k F O B,k E A M,k B R M,k K M D,k D B I,k G J K,k G K D,k I F F,k G I T,k E M O]), ([P B E F,N B D L,N I L Q,P E F I,P M O Q,N I J M,N B I J],[k A A Q,k G I E,k G K D,k I Q I,k E A M]),
  ([P A B D,N I L Q,P M O Q,P B E I,N I J M,P E F I,P L Q S,P Q S T,P D I J,P I Q S,P M R S,P D I K,P L S T,P I M O],[k A A A,k A A B,k A A D,k A A K,k A A Q,k A A R,k A Q D,k B M A,k E R L,k E G A,k D G A,k E M L,k B L T,k F G D,k K M E,k A Q L,k F O T,k A R D,k J K R,k A R B,k I F B,k E M T,k E M Q,k E S J,k G L B,k G F A,k K M F,k D B I,k G E I,k G G D,k I L K,k D L Q]), ([N B D I,P I Q S,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A R,k J M S,k K J L,k K K O,k K L O,k K M B,k D J T,k B S G,k D G A,k F K T,k G A A,k B K S,k B L R,k E J E,k K M A,k B S I,k A J A,k B L A,k E J G,k J L O,k F Q B,k F J A,k B J E,k B T I,k J G L,k J G M,k E G L,k D J M,k D L G,k D T E,k D J Q,k E R L,k K M G,k A B I,k D B E,k D D E,k I F F,k G I T,k F E B])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N A B D,N D L Q,N J Q S,N K Q S,P I Q S,P J M O,N D I K,N I K O,N I J M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k J M S,k K K O,k D R L,k D E F,k A Q E,k B M D,k B J G,k E G A,k A A T,k D A G,k D A L,k F K T,k I E M,k B J F,k D B I,k G Q I,k G S R,k D T E,k D S D,k E D E,k B D S,k E E L,k F E G,k I M T,k E E O,k J L T,k D S R,k J K R,k E S A,k J F B,k I Q O,k I B T,k E B K]), ([P M R S,N D I Q,P D F J,N J Q S,P F M R,N K Q S,P J M R],[k A A A,k A A K,k A A O,k A A R,k I S K,k J K R,k A A J,k D G A,k I D G,k G A I,k I B R,k D T T]),
  ([P Q S T,P F I L,P J M O,P I Q S,N I J M,N I L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k J M S,k K J L,k K K O,k K L O,k B Q I,k K M I,k B M A,k J J J,k B J G,k E G A,k D A B,k A A J,k E K L,k D G A,k A M B,k F K T,k F L O,k B T K,k F L I,k B Q G,k A E I,k F D B,k F D M,k B L T,k E G L,k A L T,k D T E,k I R A,k B T I,k B Q B,k F F D,k G Q G,k A Q Q,k I D K,k E Q K,k F G D,k B S A,k J I Q,k E A M,k I D J,k I O S,k I Q B,k J J L,k A Q L,k B B Q,k J J R,k K M J,k E K T,k D I M,k D J B,k K M K,k E J G,k B L R,k I K I,k J Q D,k D D I,k J Q B]), ([P A B D,N F G M,N Q S T,N K Q R,P F G K,P F G J,N I L S,P D F I,P F I L,P B D I,P I Q S],[k A A A,k A A B,k E K T,k E M J,k D I F,k F K I,k I D D,k E I B,k E J A,k J I I]),
  ([N O R T,P D E M,N I L S,N D I J,N G J O],[k A A K,k A A Q,k E I M,k A A J,k E E L,k J I L,k G S L]), ([N A B D,N Q S T,N G J O,N J Q R,P M O Q,N I L S,P E F L,N D I J,N I J M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k J I G,k A A T,k D A G,k D A L,k D S E,k D B I,k G Q I,k K M O,k D B L,k E D E,k J L R,k J L T,k F E L,k J I I,k J D O,k F E R,k E B R,k E B S,k J L E,k I T I]),
  ([N I L Q,N I J M,P J M O,P I Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k K I G,k K K O,k K M I,k B M B,k B M A,k B J G,k E F T,k A A J,k D G A,k F K T,k F D B,k B L T,k B J F,k B J L,k B R B,k B F J,k D T E,k G Q G,k D S D,k D S G,k B F I,k F G D,k F G I,k E A M,k I Q Q,k I O S,k I Q B,k I Q I,k J M O,k B O G,k A S Q,k F G F,k G O E,k K M L,k B M M,k J I M,k J I Q,k J I R,k A F S,k K M Q,k E K T,k E M B,k K M M,k D I M,k I M T,k G T A,k E J E,k J L R,k J L T,k E M R,k J I I,k E F G,k F G L,k E A E,k E A F,k J L E,k I I B]), ([N J K Q,P E G O,P D G J,P B D I,P M O Q,P I L Q,N Q S T,N E J K,P D F I,P F M O],[k A A B,k A A E,k A A G,k A A I,k A A Q,k B D F,k E D T,k I L L,k I L M,k A E R,k B Q J,k B Q L,k F T L,k E K L,k I L R,k E J J,k D F K,k E K B,k B M L,k E J I,k B O K,k I T B,k A D Q,k F F G,k J K E,k D T K,k E S L]),
  ([N B D F,P F K Q,P F M O,P L Q T,N D I L,P B D I,P A B D,P M O Q,P K Q S,N F K M,N F J M],[k A A A,k A A B,k A A K,k A A O,k A A R,k D I Q,k D I M,k B M A,k A A J,k D G A,k I G M,k G O M,k G A I,k E M K,k D T T,k J K B,k G O F,k I Q L]), ([P J K Q,P L Q T,P D F I,P A B D,P F M O,P K Q S,N D I L,P B D I,P M O Q,N F K M,N F J M,N E F K],[k A A A,k A A G,k E A J,k F A L,k G A J,k G A F,k E A K,k K M T,k E L B,k G D L,k I S R,k D Q F]),
  ([N J K Q,N Q S T,N D I L,P B D I,P M O Q,P I L Q,N F J M,N E J K,P D F I,P F M O,N G J K],[k A A B,k A A K,k A A Q,k I Q J,k D R D,k J D O,k G O M,k K M S,k E D E,k D G J,k G Q A]), ([P J K Q,P K Q S,P A B D,P I Q S,P J M O,N D I L,P F G K,P F M O,N F K M,N F J M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K G,k K L O,k K M I,k B I I,k G A J,k D E I,k D G A,k G A A,k A D G,k F I D,k I Q M,k A T G,k G O G,k D G T,k K O A,k A K G,k D R O,k E I R,k J L O,k E T R,k G O L,k E J E,k I K K,k I O D,k D G I,k D I F,k G O J,k E L B,k E D B,k I S O]),
  ([N J K Q,P A B D,P E F I,N F J M,P M O Q,N I K M,P L Q S,P I L Q,P I Q S,N D I L,P B D I,N E J K,P D F I,P F M O,N G J K],[k A A B,k A A E,k A A G,k A A K,k A A Q,k A A R,k E D T,k I Q J,k K O B,k B Q L,k B M J,k D G A,k G O M,k F A R,k J K G,k I Q M,k D D R,k G G E,k F G K,k G F K,k D K K,k I T A,k I A R]), ([P Q S T,P B D F,P A B D,P M O Q,P L Q S,N F I T,P I L Q],[k A A E,k A A I,k A A Q,k J A Q,k F A R,k E K L,k G F J,k B O K,k I B B,k G G E,k D K K]),
  ([P F J K,N K Q S,P E G J,P M O Q,N D I L,P A B D,P L Q S,P I L Q,P D F I,N F J M,N D I Q,P J K Q],[k A A B,k A A K,k A A O,k A A Q,k A A R,k B I A,k I D G,k B G Q,k A A J,k D G A,k B G T,k D I M,k I B S,k E L B,k E L D,k I S S,k I S T,k K O F,k J L T,k E J E,k I J S,k J D Q,k D G I,k G O I]), ([P A B D,P F M O,P J M O,P I Q S,N D I L,P I L Q,N F J M,P F G K,N F K M,P E F I,N I K M,N E J K,N G J K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K G,k K L O,k K M I,k B M A,k A A J,k E F M,k D G A,k F L I,k G A A,k A B K,k E M J,k K O E,k G A I,k G A F,k I Q M,k E Q A,k K O D,k E B L,k G O G,k B R O,k K O G,k D K T,k J Q A,k D Q F,k D T S,k G J F,k I Q L,k F A M,k G A M,k G D L,k J L T,k D I F,k E J E,k I O D])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N I J M,P I Q S,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K O,k K L O,k K M I,k K M R,k B M B,k B M D,k B M A,k B J G,k D G A,k F K T,k G A A,k A E I,k F D B,k F D J,k F L I,k E J L,k B J F,k B J L,k D T E,k F F B,k G Q G,k I O E,k I O F,k D S D,k D S G,k I K L,k E A M,k I M K,k D G O,k I Q M,k E B K,k G O K,k G O G,k K O I,k D E S,k D A G,k D A L,k G O I,k G Q I,k G T F,k E D E,k E E L,k J D O,k J D Q,k J D R,k J L O,k G A J,k G A M,k G O J,k J K B,k J L T,k E D B,k E S L,k I S O]), ([N A B D,N K Q R,P E F I,P F G K,P L Q S,N D I L,P M O Q,P E G J],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k B M A,k G A A,k D A F,k D A G,k D A L,k E K L,k G O I,k G T F,k B O K,k D F K,k E E L,k G Q R,k G Q S,k J L O,k A D Q,k E D E,k J D Q,k J D R,k G A M,k J K B,k G O J,k J L T,k E S L,k E D B,k I S O]),
  ([P J K Q,P I Q S,P J M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K O,k K L O,k K M I,k K O J,k B M A,k G A J,k A A J,k B S G,k E K L,k D G A,k D S A,k G A A,k A E R,k F A Q,k J G L,k G A I,k B S I,k B O K,k F D J,k F F G,k F R J,k B Q Q,k D E G,k G Q R,k D T K,k I O E,k I O F,k J B S,k J B T,k E A M,k D S D,k D S G,k I Q M,k I M K,k G O G,k E B K,k D K T,k K O K,k A B G,k E M J,k K O D,k E Q A,k B R O,k K O G,k J Q A,k D Q F,k D T S,k G D L,k G J F,k D I F,k I Q L,k I O D,k G A M,k E J E,k J L T]), ([P I Q S,P J M O],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A Q,k A A R,k K J L,k K K O,k K L O,k K M I,k K O J,k K O L,k E K L,k D G A,k D S A,k A E I,k A E R,k J G L,k B O K,k F D J,k F F B,k F F G,k F R J,k G Q R,k I K L,k I O E,k J B S,k E A M,k D G O,k D S D,k I Q J,k G O K,k I M K,k G O M,k J D O,k K O B,k D I M,k E D E,k G Q A,k D A G,k E L D,k K O F]),
  ([N J K Q,N K Q S,N F L Q,N B D F,P F G J,P M O Q,P J M R],[k A A B,k A A Q,k J M S,k E I D,k J K R,k F K I,k E J G,k D I F,k B L R,k I R I]), ([P G M O,P Q R T,P A B D,P J M O,P F M O,P J K Q,N E L Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k K J L,k K K G,k K L O,k K O M,k I L T,k B M A,k A A J,k E K L,k D G A,k I L S,k I M B,k F K T,k B O R,k J I T,k B L T,k J J D,k D G I,k B B I,k B O T,k E D O,k I Q I,k J G L,k K K K,k E K T,k D T E,k A L T,k F G D,k I M T,k D E M,k D K M,k G E O,k K L R,k E S F,k J Q D,k J Q B]),
  ([P B D I,P M R S,N I Q S,P E F I,N B D F,P L Q S,P A B D,P F M O,P D I L],[k A A A,k A A B,k A A K,k A A O,k A A R,k B O R,k A F S,k B M A,k A A J,k D G A,k E M Q,k B L T,k J I Q,k I D O,k E M B,k I S I,k G T B,k D J B]), ([P Q S T,P A B D,P F M O,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A R,k J M S,k K J L,k K K G,k K L O,k K O M,k B M A,k D A B,k D G A,k F K T,k B O R,k B L T,k A J A,k B O T,k F J A,k I Q I,k J G L,k J M O,k A M B,k E K T,k B J G,k D L G,k D T E,k E D I,k A J J,k A L T,k F M I,k B J F,k A S Q,k F G D,k F K D,k D S D,k A S O,k I Q B,k J J R,k K O O,k K O Q,k B L R,k E J G,k K O R,k D J M,k I F B,k E M Q,k E S J,k G I E,k G E I,k D B I]),
  ([P A B D,P F M O,P J M O],[k A A A,k A A B,k A A K,k A A O,k A A R,k K J L,k K K G,k K L O,k K O M,k K O S,k B M A,k A A J,k D G A,k F K T,k B O R,k D O D,k E F F,k B L T,k J J D,k B O T,k A I L,k B G J,k J G L,k D T E,k F G D,k I D O,k E M Q,k A F R,k G I E,k K M A,k D K M,k I M T]), ([P G M O,P B D L,P M O Q,P L Q S,N I Q S,N J Q R,N A B D,N I J M,P E F I,P F I L,P F K L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k J M S,k B O R,k A S Q,k B M A,k B J G,k E A R,k A A T,k D A F,k D A G,k D A L,k A A J,k B L T,k B J F,k F I A,k F I S,k J I Q,k F G D,k D S D,k I R I,k D B L,k K F D,k I M S,k D E M,k D S R,k F D B,k G E B,k G E O,k K M Q,k E Q J,k E S J,k G L O,k I E J,k J E Q,k B D S,k E E O]),
  ([P F M O,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A A R,k K J L,k K K O,k K L O,k K O M,k K O T,k B M A,k F K T,k G A A,k B O R,k A A T,k D A G,k D A J,k B L T,k I O S,k I Q M,k B O T,k D B I,k F J R,k J I M,k I Q I,k J G L,k D F O,k D T E,k G D Q,k F E E,k K Q A,k I Q B,k E D E,k J I R,k B A E,k G Q I,k F I L,k F D B,k E I B,k K M A,k I F B,k F E B]), ([N A B D,P L Q S,P Q S T,P M O Q,N I J M,N B D I,N A D I],[k A A A,k A A B,k A A D,k A A Q,k A B L,k D B E,k B J G,k D D E,k E G L,k G I T,k I F F,k F E B]),
  ([P J M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k J M S,k K J L,k K K O,k K L O,k K O M,k K Q B,k B M A,k A A J,k B S G,k D G A,k F K T,k B O R,k B Q F,k J I T,k B I D,k B I T,k E A M,k E F R,k B L T,k G A I,k J J D,k B S I,k A J A,k B O T,k J I A,k B I E,k E F S,k A S G,k J L R,k B M S,k F J A,k J G L,k G R D,k A T A,k B F G,k G Q K,k D L G,k D T E,k G Q G,k F G L,k E F E,k F G D,k E R L,k F D B,k I O I,k K M A,k K Q D,k E M L,k K M E,k F O S,k E F G,k I F B,k E M Q,k E S J,k G I T,k G F A,k G K D,k D B I,k G E I,k G G D,k I L K,k D L Q]), ([P E F I,N A D I,N B E G,N I K O,P G J O],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k K Q E,k B M A,k B S G,k D G A,k E F J,k B L T,k J K L,k F G D,k B G R,k I M S,k F G L,k D K L,k A S D,k G B K,k D B K]),
  ([N A B E,N E I J,N B D L,N B E G,N I K M],[k A A A,k A A B,k A A Q,k K Q E,k D B O,k D B K,k B M A,k E I G,k B L T,k I J K,k G I L]), ([P D L Q,N B D L,P L Q S,P Q S T,P M O Q,N B E G,N I K O,P A B D,P B G K,P D I L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k K Q E,k A R T,k E S J,k F Q B,k B M A,k A A J,k B S G,k E K L,k B R I,k D O E,k E E A,k E I G,k A R S,k A D M,k B L T,k F F M,k B S I,k J K L,k G A L,k B R G,k E M T,k B L I,k B M S,k A I Q,k B K G,k B D J,k B K O,k G L E,k G I A,k G E T,k B D A,k B K B,k A D E,k F K D,k D F R,k G E L,k K Q F,k D D A,k G I R,k B J K,k E G L,k I M A,k B B G,k D D K,k K Q G,k G E J,k A G T,k D L Q,k I L K,k G E I,k D L I,k G M O,k F M I,k I L F,k I R L,k G E G,k D K Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D F L,N B E I,N D L Q,P M O Q,P D G M,N E F K,P E G I,N B D L,P L Q S,P Q S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k K Q E,k F M I,k G A A,k B S G,k E I G,k B R K,k B S I,k A R R,k I R O,k I J I,k I J J,k E G L,k D G F,k G K L,k A J T,k A G R,k I E J,k D L Q]), ([N B E I,N E F K,P M O Q,P D G M,N D L Q,P E G I,N B D L,P L Q S,P Q S T,N I K M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k K Q E,k G L A,k K Q J,k D L I,k B M A,k B S G,k D O E,k B L T,k G L S,k G M O,k A I O,k D G K,k G I A,k I J D,k A J K]),
  ([P B E F,P A B E,P E G M,P F I K,P M O Q,P L Q S,P Q S T,N D L Q,P D G M,N I K O,N B D L,N I K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k K Q E,k I F A,k D K I,k B F A,k B M A,k B S G,k E J L,k E K L,k D O E,k E I G,k B G Q,k B L T,k J E F,k I F I,k G A L,k I F J,k B G O,k B A Q,k A I R,k B K O,k G J R,k G J S,k E O B,k A I M,k B K B,k E A M,k D L A,k A G B,k I E S,k K Q K,k E O F,k G J O,k I J K,k E D O,k D G F,k A J T,k G M M,k I E J,k A F F,k F M G,k D L Q,k I R L,k G F Q,k D I J,k E Q Q]), ([N B E F,N B F I,N D L Q,P B G M,P E G I,P D G M,N B D L,P L Q S,P Q S T,N I K M,P M O Q,N E F I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A Q,k K Q E,k A G J,k D K J,k D K O,k D K Q,k D G B,k E J L,k E K L,k E I G,k K Q K,k B T I,k I M O,k I F I,k I F J,k I D Q,k A T B,k E Q L,k G O O,k G K A,k I R B,k F I B,k A G D,k E G L,k G J Q,k G R F,k D D A,k D M M,k D D G,k G F O,k I T O,k I E J,k D M T,k I M I]),
  ([N E F I,N B D L,N I K M,P M O Q,P D G M,N D L Q,P L Q S,P Q S T,P E G M,N I K O,P B G M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A Q,k K Q E,k D T I,k B M A,k D T L,k E K L,k E E A,k B L T,k I F J,k B F O,k G I O,k G J S,k G J T,k D L A,k K Q M,k G I G,k K Q L,k K Q K,k K Q G,k A G Q]), ([N B D L,P D G M,N I K O,P M O Q,P L Q S,P Q S T,P E G M,P B G M,P A B D,P D I L],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k K Q E,k F Q B,k B M A,k B S G,k E K L,k D G A,k D O E,k E E A,k E F J,k E I G,k A Q F,k B L T,k B S I,k J K L,k G A L,k A R E,k B M S,k A I Q,k B D B,k B G R,k B K O,k A G D,k G I A,k I I R,k F G L,k B K B,k F K D,k F S G,k I M D,k J E A,k B A M,k A I J,k G I K,k K Q I,k I F I,k K Q O,k A S J,k F G D,k K Q G,k I M Q,k D K L,k E O A,k G J M,k I Q I,k E A M]),
  ([P E F I,N D L Q,P M O Q,P F G M,N B D I,N I K M],[k A A A,k A A B,k A A K,k A A Q,k A A R,k K Q E,k B M A,k F Q G,k E J L,k D G A,k E I G,k B L T,k K I J,k I F I,k I D O,k F G D,k A J B,k G R E,k I Q S,k I M Q,k A E T,k E F E,k D R G,k D K L,k D I D,k I F F,k A L B,k G J K,k I E S,k E A M]), ([N E I K,P A B E,P E G M,P F I K,N D F M,P M O Q,P L Q S,P Q S T,N D L Q,P D G M,N I K M],[k A A A,k A A B,k A A E,k A A K,k A A Q,k K Q E,k B B M,k B M A,k E D L,k E K L,k E I G,k B B L,k E D O,k G A L,k I J K,k B A M,k B K O,k D G F,k B K B,k A J T,k G M M,k I E J,k F M I,k D L Q,k I R L,k G F Q,k G O S,k E Q Q]),
  ([N E I M,P A B E,P B E F,P Q S T,P M O Q,P L Q S,N D L Q,P E I K],[k A A A,k A A B,k A A E,k A A K,k A A Q,k J M S,k K Q E,k B M A,k D G M,k E K L,k B R I,k E F J,k B L T,k I E E,k G A L,k E K I,k E O F,k G M O,k B I B,k A G S,k D L K,k F M I,k B G O,k D L Q,k J I B,k E O B,k I L F,k I L B,k E O D,k J B B]), ([P A B E,P B E F,P M O Q,P L Q S,P Q S T,N D L Q,P E G M,P F I K,P D G M,N I K M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k K Q E,k I F A,k B F A,k B M A,k A A T,k A A J,k B S G,k E J L,k E K L,k E I G,k B G Q,k B L T,k F T B,k J E F,k G A L,k B G O,k K Q L,k A O T,k B A Q,k B K O,k E O B,k A E K,k B K B,k E O G,k E L T,k E O E,k I M D,k D J D,k D L A,k A T D,k E A M,k I E S,k K Q S,k K Q T,k I M A,k E G L,k B J K,k I J I,k G M S,k I R O,k F M I]),
  ([P F L Q,P E G K,P L Q S,N D L S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K Q E,k I I D,k B M A,k B S G,k E K L,k D G A,k E I G,k J K L,k J G G,k F I A,k B K G,k B K O,k I J B,k B K B,k D G F,k G M M]), ([N E G J,N A B E,N B L M,P M O Q,P E G M,P A B D,P Q S T,N B D I,N F K M,P E G K,N D L Q],[k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k D B K,k A A S,k B A A,k A T K,k D G F,k B S G,k B T L,k E F M,k A S B,k D S A,k G J L,k I I T,k D D J,k G Q B,k B S K,k I F I,k I I S,k I F F,k B K B,k B G O,k E D O,k E G L,k F E T,k E L F,k I E F,k G K E,k G R G,k J M A,k G J I,k E A T,k D I D,k I E S,k J I D,k I S E,k E B T]),
  ([N A B E,N E F I,N D L Q,P M O Q,P A B D,P Q S T,P D E K,N F L Q,N B K M,N B L M,P E G M,N B D I,P E G K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k J M S,k K Q E,k D B J,k A A S,k B M A,k D T L,k B S G,k B T L,k D O F,k B R I,k D R S,k E I G,k B L T,k J K L,k B S K,k I R O,k E K I,k B F O,k A R F,k B K G,k K R D,k I F G,k A T L,k E T B,k F Q L,k I J G,k I J J,k J L I,k A B S,k A D D,k J M A,k I R L,k A J I,k G I G,k D D A,k D D S,k E G L,k E L F,k A B M,k G J G,k I E T,k G J J,k E Q J,k I E J,k I E S,k I M G,k I M I,k E A M,k E G T,k E I O,k G L L,k J I D,k I S M,k D T G,k D I L,k F K T]), ([N F M O,P F I R,N M Q S,N D L Q],[k A A D,k A A K,k A A Q,k A A R,k J M S,k E A M,k D G A,k D S A,k I D R,k I S D,k I S M,k E G T]),
  ([N G M O,P Q S T,P M O Q,P L Q S,P A B D,N B D I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K Q E,k B T K,k B M A,k D J T,k A A J,k B S G,k B T L,k D O A,k D R G,k E D E,k E E R,k E K L,k D G A,k D O E,k E F J,k E I G,k B T I,k F Q B,k B S I,k J E F,k J K L,k B S K,k G A L,k J G M,k B A Q,k B K E,k A I Q,k B I B,k D J Q,k G I A,k B G O,k F O R,k F K D,k K Q Q,k I M D,k A B M,k E M Q,k E M R,k D G R,k E Q F,k E Q J,k K Q R,k K R B,k G L R,k D T I,k I R O,k K R E,k K R A,k D K L,k D K Q,k D K R,k D K T,k F R S,k I R L,k E Q L,k J M A,k E G L,k K R F,k F I D,k A G K,k G K B,k D L Q,k D D A,k I E J,k G F O]), ([P E G K,N E I K,P D I K,P M O Q,P G M O,P G M R,P Q S T,P D E G,N D L Q],[k A A Q,k J M S,k K Q E,k A T M,k I E A,k B R I,k J D G,k E K I,k F O T,k J F F])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N G I K,N E G K,P D F L,P A B D,N F G M,N D L Q,P F G K,P Q S T,P D I K,N I L S,P D E G,P M O Q,P G M O],[k A A G,k A A M,k A A Q,k A A R,k J M S,k K Q E,k A O I,k J D G,k I F E,k D S R,k B R I,k E F J,k E M D,k F O S,k E B B,k E K I,k B E M,k E D B,k I D T,k I E K,k J E Q,k D I D,k A E T,k E L J,k I A J,k J B A]), ([P G I K,P D M O,P M O Q,P Q S T,P A B D,P I M R,N F G M,N F L Q],[k A A A,k A A B,k A A D,k A A Q,k A A R,k J M S,k K Q E,k I B B,k B M A,k D S A,k B R I,k E F J,k B L T,k I R D,k E K I,k B E M,k F K E,k I M L,k J I B,k D I D,k E L F,k E L J,k I A R,k J B B]),
  ([N F L Q,N D L Q,P M O Q,P G M O,P Q S T,P D E G,P D I K,P D E I,P A B D,P F G K,N I L S,N B D I,N D F M],[k A A D,k A A Q,k A A R,k I R I,k D S A,k D S R,k B E I,k A M D,k A F T,k D K A,k D K K,k I B B,k K R K,k J D G,k K R J,k I E E,k K R I]), ([N D L Q,P Q S T,P M O Q,P L Q S,P A B D,N B D I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A R,k K Q E,k B T K,k K R G,k B M A,k D J T,k B S G,k D S A,k D O E,k E E A,k B T I,k B L T,k F Q B,k B S I,k J K L,k A Q I,k J D M,k I F I,k J G M,k A I Q,k B E G,k F R K,k D J Q,k G I A,k F S G,k F K D,k J E A,k I L S,k D S G,k A S E,k B A D,k D G I,k E A M,k A T K,k I E S,k D G K,k K R L,k F A E,k F M I,k G F E,k G M K,k A G G,k E B A,k D K K,k G M S,k I B E,k D J D,k G F B]),
  ([P G I K,P G M O,P M O Q,N A D L,P L Q S,P Q S T,P D G I],[k A A A,k A A B,k A A D,k A A R,k B M A,k D S A,k B L T,k F K E,k G M S,k A D J,k F M I,k D D O,k I R I]), ([P Q S T,P L Q S,P M O Q,P A B D,N B D I],[k A A D,k A A I,k A A K,k A A O,k A A Q,k A A R,k B T K,k K R G,k K R M,k D J T,k A A J,k B S G,k D S A,k B T I,k A R T,k E M Q,k E S J,k F Q B,k B S I,k A R S,k J D M,k J G M,k E M T,k B E G,k F R K,k F S G,k J I Q,k A Q A,k J E A,k A F K,k D J D,k K R O,k D M O,k E B A,k G E K,k G I I,k D D D,k K Q I]),
  ([P D I K,N B E G,P G J O,N F I K,P I K Q,P K Q S],[k A A K,k A A O,k E R R,k A A J,k F O R,k D T J,k K Q F]), ([N F L Q,P D L Q,N B D I,P I K Q,P L Q S,N B D L,N Q S T,P M O Q,P G M O],[k A A A,k A A B,k A A D,k A A I,k A A O,k A A Q,k A A R,k K Q E,k A O A,k I R I,k G A A,k D J T,k B S G,k D S A,k B K T,k B R I,k E E A,k E F J,k E I G,k E K F,k A O D,k D K M,k J D R,k B S I,k J K L,k B E I,k B R G,k B E M,k I J F,k J L T,k A F F,k B D B,k D I D,k D I J,k G I M,k I I R,k F L F,k D L O,k F K O,k J E A,k D S G,k F K K,k F K M,k J L K,k E K J,k I L G,k G I K,k D B K,k K R R,k D J Q,k J G M,k B G F,k E R S,k I K T,k G B K]),
  ([N D I K,P E J O,N B D I,N E G J,P B E F,P A B D,P F L T,P L Q S,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A R,k K Q E,k D J Q,k D J R,k K R Q,k D J T,k D G F,k A A J,k B S G,k E K L,k D S A,k E K F,k J K K,k J K M,k F T B,k B S I,k B O K,k J K D,k J L T,k E B L,k B F B,k J G M,k E R S,k F Q A,k F R J,k I G E,k B R M,k E B D,k J B T,k F I K,k D S G,k J F M,k J L R,k B I S,k E L O,k D I G,k F L I,k D T K,k F E I,k G B K,k I S O,k D B K,k E D B,k G G Q]), ([P E F I,N D F G,N B D I,N I K O,P G J O,P D E I],[k A A A,k A A B,k A A K,k A A R,k A J B,k B M A,k D G A,k A E T,k B L T,k D I D,k F G D,k I M S]),
  ([P B E G,P D F S,P A B D,P E G I,P L Q S,N B D I,N I K O,P D E I,P F G K,P M O Q,P G M O,N K Q R,N B D L],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k K Q E,k K R Q,k G I I,k G A A,k B S G,k E K L,k B K T,k E K F,k J D M,k J D R,k B S I,k B O K,k J L O,k J L T,k B M L,k G I K,k B M S,k E D B,k F K M,k K S A,k D T I,k D T K,k F L F,k J B I,k G G F,k E L O]), ([P D L Q,P G M O,P A B D,N B D I,P M O Q,P L Q S,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A R,k K Q E,k E M Q,k K R Q,k J D G,k G A A,k A A J,k B S G,k D G A,k B K T,k B R I,k D O E,k E E A,k E K F,k J K M,k K R S,k J D R,k B S I,k J K L,k B R G,k J L O,k J L T,k B K J,k F I A,k A I Q,k B D B,k B I R,k I J B,k I J D,k G I D,k G I M,k D G F,k D G K,k D L O,k F J F,k K R T,k A O I,k F O O,k F O R,k F O S,k I G D,k F M Q,k D L I,k E B A,k D S G,k K S B,k D B K,k D L D,k K R R,k G M M,k F L F,k E R E,k G B I]),
  ([P F L Q,P E G K,N D L Q,P L Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K Q E,k A M T,k B M A,k B S G,k E K L,k D G A,k E I G,k A O B,k J K L,k J G G,k F I A,k B K G,k B K O,k I J B,k B K B,k D G F,k G M M]), ([P F L Q,P E G I,P G I L,N G K M,N D L Q,P L Q S],[k A A K,k A M T,k K S E,k A O B,k D G G,k G M K]),
  ([P D I K,N D L Q,P A B D,N Q S T,P M O Q,P G M O,P L Q S,N G I K],[k A A K,k A A M,k A A O,k A A Q,k A A R,k K Q E,k I F A,k A O I,k J D G,k I F E,k B R I,k D O E,k E I G,k E K F,k A O J,k A O S,k A Q L,k B J Q,k E B B,k B R G,k J L T,k A O M,k A Q O,k B K A,k B O I,k E R R,k I I I,k J D M,k G F S,k K S F,k D D F,k I R I,k I J F,k D G F,k F I I,k B M M,k J I S,k J L R,k E K J,k E M R,k G K T]), ([P G M O,N G I K,N B D I,P A B D,P L Q S,P M O Q],[k A A I,k A A O,k A A Q,k K R Q,k K S D,k D J T,k B S G,k K S G,k B S I,k D J Q,k J G M,k A Q O,k A Q R])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N D I K,N F L Q,P L Q S,P D E I,N Q S T,N G O R,P M O Q,N B D I,P E G K],[k A A B,k A A I,k A A O,k A A Q,k A A R,k K Q E,k D J Q,k G G Q,k D J T,k B L K,k B S G,k B R I,k E I G,k D L F,k B L J,k B S I,k B R G,k B K E,k G A R,k J G M,k G G S,k E J J,k E K J,k B G F,k E R S,k F J G,k D M S,k I K R,k I J E,k I Q Q,k D B K,k D K L,k G B K]), ([P B E G,P I M O,P A B D,P M O Q,P L Q S,P E G K,N B D I,P E G M],[k A A A,k A A B,k A A I,k A A Q,k K Q E,k G J L,k B M A,k B O J,k E I G,k I F F,k G A L,k E M Q,k B K O,k G I K,k B K B]),
  ([P I K Q,P D F I,P K Q S,N B E G,P D I K,P G J O],[k F L F,k K R R]), ([P D L Q,P D I K,P M O Q,N Q S T,N G I K,N B E G,P F G K,N F I J,N F L Q,P L Q S,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k K Q E,k A O A,k E M Q,k G A A,k E G E,k A A J,k B S G,k B R I,k E I G,k E K F,k A O D,k A R L,k F O R,k B S I,k J K L,k B R G,k J L T,k A F F,k B M S,k B K G,k D I G,k G I S,k D M S,k K S L,k E G G,k J D F,k E S E,k E K J,k A D L,k J L K,k K Q F,k F L D,k D T I]),
  ([N F L Q,N G I K,N B D I,P M O Q,P L Q S,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k K Q E,k K R Q,k K S I,k B M A,k B S G,k E K L,k E F J,k E I G,k B L R,k D S O,k E D E,k J E G,k B S I,k J E F,k G A L,k B L Q,k D S I,k B A Q,k B J K,k B K O,k E G L,k B K B,k I R L,k K S K,k B F F,k D L F,k K I J,k K S J,k F O O,k K S M,k K Q R,k I J G,k D G F,k F I Q,k I E D,k J L K,k E J J]), ([N G I K,P L Q S,N B D I,P A B D,P M O Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k K Q E,k K R Q,k K S I,k K S O,k B M A,k G A A,k B S G,k E K L,k D G A,k B R I,k D O E,k E E A,k E I G,k E K F,k E D E,k B S I,k J E F,k J K L,k G A L,k F I A,k B R G,k J L O,k J L T,k B A Q,k B J K,k B K E,k A I Q,k B D B,k B K O,k I J D,k B I R,k K S E,k E G L,k I J B,k G I D,k B K B,k D G K,k E M Q,k K S K,k D G F,k E B R,k G I M,k D B K,k F I Q,k G M M,k D L O,k J L K,k E R E,k K R T,k E K J,k F O O,k J D F,k F J F,k K S L,k D L I,k G B I]),
  ([P E G I,P I O Q,P L Q S,P A B D,P J O Q,P M O Q,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k J M S,k K Q E,k A T O,k B J B,k B M A,k B S G,k D G A,k D S A,k I I Q,k B R I,k E I G,k E K F,k A T M,k B L T,k B S I,k B E B,k B E K,k B R G,k E K I,k K G J,k F E M,k F I F,k I J A,k I M L,k F G D,k F G L,k E G B,k J L R,k A E F,k D G F,k F I A,k F I B,k D J D,k A S D,k I J G,k I R K,k I R O,k E R G,k I R G,k I T S,k D K O,k I J J,k D E A,k B Q D,k G I G,k G Q E,k D T Q,k E M Q,k E L F,k I E O,k D I G]), ([N F L Q,N E G I,P J O Q,P A B D,N B D I,N Q S T,N D F G,P I O Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A R,k K Q E,k E F O,k B M A,k A T L,k D O J,k E B E,k B S G,k A S A,k B R I,k D R S,k E K F,k J K Q,k B L T,k I R E,k F R J,k B S I,k J K L,k B R G,k E K D,k E B I,k A R F,k E B R,k J G M,k J J I,k E M L,k I R G,k D T I,k D K G,k D D M,k D I D,k I B A,k E Q Q,k E L I,k I A K,k I T F,k J A B,k E B J]),
  ([N D F L,N I K Q,P J O Q,P D E I],[k A A A,k A A B,k A A K,k A A O,k A A Q,k K Q E,k B M A,k B S G,k E E A,k B L T,k J K L,k G M O,k B D B,k I L I,k G M Q,k D G Q]), ([P L Q S,P A B D,N B D I,P M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A R,k K Q E,k K R Q,k K S Q,k B M A,k B S G,k D S A,k E K F,k J K K,k B L T,k B S I,k J L T,k F K E,k F R E,k F R I,k J L K,k J L R,k E J T,k E K J,k K S R,k A T L,k D L A,k K S S,k A T K,k D G K,k K S T,k E R E,k F M G,k I I D,k G B D,k B R M,k E M R,k D B O,k E D M,k G I L]),
  ([P A B D,P M O Q,N B D I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T A,k B M A,k A A J,k B S G,k E K L,k D G A,k D S A,k B R I,k D O E,k D R S,k E E A,k E F J,k E I G,k E K F,k J K K,k B L T,k J L J,k B S I,k J K L,k B O K,k G A L,k B R G,k E K I,k B R L,k F Q Q,k F R D,k J G I,k A I Q,k A R F,k B D B,k B K G,k B I B,k B K O,k J M F,k D G K,k G L D,k I B Q,k I L O,k I L Q,k F A F,k F Q J,k F R Q,k B G O,k B K B,k E M T,k F I E,k F J K,k D F R,k D G F,k F G Q,k I I O,k J A K,k J J B,k J J D,k F I O,k J L R,k I K A,k D J Q,k E B A,k J B R,k B A M,k A O I,k F I G,k D S G,k E D E,k E R I,k F K J,k D D M,k D I D,k K S A,k E R B,k E L M,k D T K,k G R T,k J B D,k D E D,k J E L]), ([P F I K,P K Q S,N A B D,P I K Q],[k A A B,k A A G,k A A K,k A A O,k A A Q,k K Q E,k B G B,k F L F,k F T E,k F T D,k D A J,k B S G,k E E A,k E K F,k J K K,k B G A,k D A O,k B S L,k B S I,k J K L,k B R L,k F B K,k E K D,k B D B,k J M F,k G Q D,k G M Q,k I R O,k F B M]),
  ([N F I K,N A B D,N B D I],[k A A K,k A A O,k A A Q,k A A R,k K Q E,k D B D,k A A J,k B S G,k E I G,k F O R,k B S I,k D T J,k B M S,k G B E,k I M Q,k D E L]), ([P I K Q,P M O Q,P D I M,N A B D,P F I K],[k A A B,k A A G,k A A K,k A A O,k A A Q,k J M S,k K Q E,k K T D,k F T D,k D A I,k D A J,k B S G,k B R I,k D F T,k E E A,k E K F,k B S J,k J K L,k E K I,k J L T,k B M T,k A E B,k B D B,k G D S,k F J L,k J L I,k F E B,k I E F,k I F F,k E D O]),
  ([P Q S T,P M O Q,P D I J,N A B D,P D I M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A Q,k K Q E,k F O A,k G O D,k A O E,k D A G,k D A K,k A A J,k B S G,k E K L,k D F T,k D R S,k E I G,k F K B,k J L J,k B S I,k F O F,k F M S,k A O Q,k B D Q,k A E B,k B K L,k G D S,k B K B,k F E B,k I F A,k I F F,k I F I,k E D E,k E G L,k B A M,k G R F,k D E T,k E A T,k G E E,k G F M,k I F S,k E Q J,k G L K]), ([P M O Q,N B D I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T B,k B M A,k B S G,k D S A,k B R I,k E I G,k E K F,k A A T,k D A G,k D A I,k D B B,k D B E,k K T E,k B L T,k B S I,k J K L,k B R G,k E K I,k D B I,k F J A,k F O A,k F O D,k G O A,k K T G,k B F A,k K T F,k B K G,k J L I,k J L K,k J L R,k F E J,k F I L,k E K J,k E A E,k E B R,k J D F,k F K E,k D A M,k F B J,k K E R,k A L I])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k K Q E,k K T I,k B M A,k B S G,k E K L,k D S A,k D R S,k E F J,k E I G,k E K F,k B R F,k E K D,k J K I,k B L T,k B S I,k J K L,k J G G,k B T A,k B R D,k F R A,k F T K,k F T R,k G A S,k J L L,k B R K,k A R F,k B K G,k B I B,k B K O,k B S T,k B D Q,k D S I,k B M S,k D J R,k F O D,k F Q R,k F R E,k G A E,k I G F,k F A G,k F Q K,k F R R,k B G O,k B K B,k D B B,k D G K,k A O I,k J M I,k D F Q,k D G F,k F K K,k E R J,k E K G,k F I Q,k D D M,k D I D,k K S A,k B A M,k E R D,k E L O,k D T I,k E D D,k J B G,k G R T,k J E B,k D E B]), ([N M O Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k K Q E,k K T J,k B M A,k E K K,k B S E,k D S A,k B R F,k D R R,k E F I,k E I F,k E K D,k E K E,k E K F,k J K I,k B L T,k J G G,k B S F,k J K J,k F T K,k F T R,k G A S,k J L L,k B S Q,k B R K,k E M B,k B I B,k B K O,k A R F,k B G R,k B K G,k B L I,k D S I,k B M S,k F R E,k G A E,k B S T,k B G O,k B K B,k I G F,k I S Q,k F Q K,k F R R,k J F M,k D Q Q,k J M I,k F K K,k D G F,k E L S,k E K G,k D D M,k D I D,k G Q L,k D J G,k E R D,k E L B,k E L O,k E D D,k E R J,k D Q A,k G R T,k J B G,k D E B,k J E B]),
  ([P K L S,N G I K,P D E G,P A B D,P B D F],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k K Q E,k K T J,k K G J,k K T K,k K G A,k J I G,k J I T,k B S G,k E K L,k D R S,k E K F,k D Q E,k E M F,k E M J,k J K L,k B O K,k A L S,k A M E,k A R F,k G Q S,k I B Q,k I G F,k I G O,k E D E,k J L O,k E L O,k E M K,k J B I,k J K D,k E B B,k K K D]), ([N D F L,N G K O,P A B D,P B D F,P L Q S,P F I L,P L Q T,N K Q R,P G M O,N E I K,P E G I,N I K O,P D E G],[k A A A,k A A B,k A A O,k A A Q,k K Q E,k K T K,k B L G,k D O I,k G A A,k E K F,k K K D,k A J O,k J D R,k E T R,k F T G,k J B I,k G M M,k G B L,k J L T,k E L O,k E D B,k D J G,k I G B]),
  ([N I K O,N E I K,P E G I,P G M O,P I K Q,P L Q T,P A B D,P B D F,P L S T,P L Q S,P D E G,N D F I],[k A A G,k A A I,k A A O,k A A Q,k J M S,k K Q E,k D L J,k I K G,k K T K,k A B E,k D Q B,k D Q E,k B R I,k E K F,k A G L,k B J O,k B G B,k E O L,k F T D,k E K I,k A I A,k K T M,k A F F,k E L G,k E L I,k E L J,k E M Q,k I R I,k I T Q,k I D T,k D L T,k J L T,k J E Q,k J B A]), ([P I K O,P L Q S,P A B D,P D E G,P E G I,P L S T,N D F I],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k K Q E,k K T J,k K T K,k A J Q,k D Q E,k A A J,k B S G,k E K F,k J K K,k A F A,k A J O,k F T B,k J I Q,k B S I,k D Q A,k G M B,k E T S,k F I I,k J B J,k J G M,k G B L,k J B T,k E L O,k F T F,k F T G,k D J G,k B R M,k J L T,k E D B,k I G B]),
  ([N K L Q,N D F I,P A B D,P B D F,P D E G,P E G I,N G I K],[k A A K,k A A O,k A A Q,k K Q E,k K T J,k K T K,k A J Q,k E G F,k K T L,k A A J,k B S G,k E K F,k E M B,k J L J,k B S I,k J L O,k J L R,k K T Q,k B M S,k G S Q,k G Q L,k B B O,k E D E,k D G S,k J D G,k A K D,k K T O]), ([N D F I,P E G I,P A B D,P B D F,P D E G,N G I K],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k J M S,k K Q E,k K T J,k A J Q,k K T L,k K T R,k D Q E,k B S G,k E K L,k B R I,k D R S,k E I G,k E K F,k A J O,k J G I,k J K L,k B O K,k E K I,k J L R,k E M E,k F I G,k A R F,k B K G,k G Q S,k I B Q,k J D T,k E D E,k E L M,k E L R,k G T K,k J B D,k D J K,k J E L]),
  ([P D F I,N O Q S,P D E G,P A B D,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A R,k K Q E,k K T J,k K T K,k E K T,k E L B,k E L D,k K I R,k B M A,k A A J,k B S G,k E K L,k D S A,k D R S,k E E A,k E F J,k E I G,k E K F,k I S T,k J L J,k B S I,k J K L,k G A L,k E K S,k B I K,k A R F,k B I B,k B K O,k G M J,k B G O,k B K B,k B E F,k E L F,k J B T,k A M Q,k G Q D,k D O M,k D Q K,k D G Q,k I Q I,k E M E,k K O F,k G O J,k E K J,k J L T,k I L G,k I S O]), ([N G I K,P B D F,P A B D,P D E G],[k A A D,k A A E,k A A I,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T K,k K T L,k B S G,k E K L,k D S A,k B R I,k E K F,k B S I,k B O K,k E K I,k J L R,k J L K,k K T T,k K T S,k E B A,k E B D,k J I O,k F R K]),
  ([N Q S T,P E J O,N E I K,P G I K,N O Q S],[k A A D,k A A O,k A A Q,k A A R,k K Q E,k E K J,k D S A,k E K F,k I L I,k J L T,k F R I]), ([P B D M,P L Q S,P Q S T,P G M O,P A B D,N A F G,N B K M],[k A A B,k A A E,k A A Q,k K Q E,k K T K,k G F T,k A G E,k A G F,k D R S,k I R I,k A R J,k F A E,k A R I,k G F E,k A R E]),
  ([P G I K,P D E G,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T J,k K T K,k B M A,k B S G,k D S A,k B R I,k E E A,k A B K,k B L T,k B S I,k B E D,k F R G,k E K I,k E M B,k E T F,k F R D,k F R E,k I M J,k F S B,k A O G,k A Q K,k G Q L,k G Q O,k J L I,k J L K,k D J G,k D R Q,k B A O,k E D E,k D G Q,k E Q D,k D G R,k A I K,k A K D,k L A B,k F S G,k L A D,k D K K,k I B E,k I B G,k G F B,k I R D,k F A E]), ([P G M O,P F G K,P Q S T,P L Q T,P A B D,N B D F,N F L Q,N G I K],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T J,k K T K,k G A B,k A A J,k B R I,k A B K,k I R I,k J D G,k J D R,k J L J,k E K I,k A B J,k D I F,k D S R,k G O L,k A D M,k E M G,k E S J,k J J R,k I E K,k J F F]),
  ([P E G M,P D E G,P A B D],[k A A E,k A A I,k A A O,k A A Q,k K T J,k K T K,k L A E,k B S G,k E K L,k E G E,k B S I,k B O K,k E M B,k G Q S,k G Q L,k E M E,k J G M]), ([P D I L,P Q S T,P G M O,P A B D,N B D F,N G I K],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T J,k A A J,k B S G,k B R I,k E K F,k E M E,k E M F,k G F D,k B S I,k E K I,k J G I,k J I Q,k J L I,k J L O,k J B R,k F A E,k D S G,k L A F])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N D I L,N B D F,P G J O],[k A A B,k A A I,k A A O,k A A Q,k A A R,k K Q E,k D R M,k B S G,k D O E,k E E A,k J K M,k J K O,k B S I,k J K L,k B K J,k B K Q,k A I Q,k B D B,k B K B,k G I B,k I I R,k A L T,k B E F,k I M K,k J B T,k D I D,k D S G,k G O L]), ([P D E G,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A Q,k A A R,k K Q E,k K T J,k K T K,k L A E,k L A G,k A A J,k B S G,k E E A,k E I G,k E K F,k A B K,k E G E,k L A A,k E D E,k B S I,k E M B,k A E Q,k B K R,k J D G,k A D A,k L A J,k A F S,k E M E,k E M F,k L A I,k J G M,k J I G,k J I Q,k J L T,k G Q O,k J L K,k J L R,k E T Q,k D G Q,k E K J,k E M R,k I M Q,k I K Q,k D I D,k G S S,k I G S,k D S T,k J G B]),
  ([P A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k K Q E,k K T J,k K T K,k L A K,k B M A,k B S G,k E K L,k D O E,k E I G,k A E J,k D G F,k B L T,k B S I,k J K L,k B O K,k E M B,k A I Q,k I J L,k G I A,k A K G,k E M E,k J G M,k I J K,k A K D,k A K E]), ([N Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T J,k L A L,k B M A,k B S G,k E K L,k D S A,k B R I,k E E A,k E F J,k E I G,k E K F,k J K K,k A A T,k D A G,k D A J,k B L T,k B S I,k J K L,k B O K,k B R G,k E K I,k J L T,k B R L,k D B I,k B D B,k B G R,k B K G,k G Q T,k J M F,k F J M,k G M Q,k F E J,k F I L,k F D J,k J L L,k J L R,k E A E,k D B K,k E B R,k E K D,k J G M,k J L K,k G Q O,k E J T,k E K J,k F D I,k I Q A,k J D F,k F E M,k F K E,k D A M,k F B D,k F B M,k F B O,k G O T,k I R E,k I T S,k E B I,k B Q D]),
  ([N E G I,P E G M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k J M S,k K Q E,k K T J,k L A L,k L A M,k A T Q,k B M A,k D E T,k E A T,k E B E,k B S G,k B R I,k D F T,k E E A,k A E J,k D A J,k D A K,k B L T,k G F M,k B S I,k J K L,k E K I,k B J J,k B S D,k A E B,k B D B,k F K A,k G D S,k F J L,k F J M,k F J O,k B A M,k J L I,k J L L,k J M A,k G E E,k F E B,k E K D,k E Q J,k I E F,k G L K,k J I D,k I F Q,k E E G]), ([P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J M S,k K Q E,k K T J,k L A L,k L A M,k B M A,k B S G,k E K L,k B R I,k D F T,k E E A,k E F J,k E I G,k D A G,k D A J,k B L T,k B S I,k J K L,k B O K,k J G G,k E K I,k B S D,k A E B,k B D B,k B G R,k G Q T,k B I B,k B K O,k G D S,k F J L,k F J M,k F J O,k G M Q,k G O B,k F B J,k B G O,k B K B,k J L I,k J L L,k J M A,k F B M,k F D J,k F E B,k F M T,k E K D,k I F I,k I R O,k J E A,k J G M,k G Q D,k D S G,k F B A,k G O Q,k I R I,k D O A,k E D E,k I E B,k L A O,k G R F,k E G L,k I R L,k G O S,k F B D,k I M Q,k A K O,k D D M,k D O L,k D A T,k G D T,k J F J,k A F J,k E Q J,k E E G,k G L K,k I F Q]),
  ([],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k J M S,k K Q E,k L A L,k L A M,k L A Q,k B M A,k B S G,k E K L,k B R I,k D F T,k E E A,k E F J,k E I G,k A A T,k D A G,k D A J,k D A K,k D A M,k D A Q,k D A R,k B S I,k J K L,k J G G,k E K I,k D B I,k B S D,k A E B,k B D B,k B G R,k B K G,k B I B,k F K A,k G D S,k F J L,k F J M,k F J O,k F E J,k F K I,k B G O,k J L I,k J L L,k J M A,k D E L,k D S F,k F E B,k E K D,k I E S,k E A M,k A S E,k A T D,k G F L,k I E B,k G E D,k J F J,k E Q J,k E A G,k G L K,k I F R])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13))) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))) (.node (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19))) (.node (.leaf rs20) (.node (.leaf rs21) (.leaf rs22)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have he11 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [P M O R] := ⟨P M O R, List.Mem.head _, p12.1⟩
  have he13 : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, p12.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1.main
