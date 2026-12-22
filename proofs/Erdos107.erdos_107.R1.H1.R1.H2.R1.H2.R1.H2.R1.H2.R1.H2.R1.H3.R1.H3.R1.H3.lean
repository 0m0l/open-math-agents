import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1175 original clauses, 171
learned clauses, 6156 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [N Q R S], [P K M O], [N G L O,N B D F], [N G L O], [P F G L]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D F, .m1T A B D F, .m1T A B E J, .m1F A B F J, .m3F A B J K, .m1F A B J M, .m3F A B J M, .m3F A B J O,
  .m1F A B J Q, .m3F A B J Q, .m1T A D E F, .m3T A D E F, .m3T A D E G, .m1F A D F I, .m2F A E J M, .m3F A E J M,
  .m2F A E J Q, .m3F A E J Q, .m3F A J K M, .m3F A J M Q, .m1F B D E F, .m3F B D E F, .m3F B D E G, .m1F B D E I,
  .m3F B D E I, .m1F B D E J, .m2F B D F G, .m1F B D F J, .m1F B D G I, .m1F B D K M, .m1F B E I J, .m1F B E J M
]
private def sp1 : List (OrigSpec) := [
  .m3F B E J M, .m3F B E J O, .m3F B F G I, .m3T B F G L, .m2T B F J K, .m3F B J K M, .m3F B J M O, .m3F B J M Q,
  .m1T D E F G, .m1F D E F J, .m2T D E F L, .m3T D E F L, .m2T D E G L, .m3T D E G L, .m1F D E I J, .m3F D E J M,
  .m1T D E K L, .m3T D E K L, .m2F D F G I, .m3F D F G I, .m2T D F G L, .m3T D F G L, .m2T D F I L, .m3T D F K L,
  .m2T D G I K, .m3T D G I K, .m2T D I J L, .m1F D I J M, .m1F D I K M, .m1F D I L M, .m2T D J K L, .m3T D J K L
]
private def sp2 : List (OrigSpec) := [
  .m3F D J L M, .m3F D J M Q, .m2F E F G I, .m2T E F G L, .m3T E F G L, .m1F E F G Q, .m2T E F I L, .m2F E F J M,
  .m3T E F K L, .m1F E G I K, .m2T E G I K, .m3T E G I K, .m2F E G K Q, .m2F E G L Q, .m2F E I K M, .m3F E I K M,
  .m3F E I K S, .m2F E I M Q, .m3F E I M Q, .m2F E I M S, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m3F E J K M,
  .m3F E J K O, .m1F E J L M, .m3F E J L M, .m1T E J M O, .m1T E J M Q, .m3F E J M Q, .m3T E J M Q, .m3F E J M S
]
private def sp3 : List (OrigSpec) := [
  .m3F E J O Q, .m3F E J Q R, .m3T E J Q R, .m3F E J Q S, .m3T E L O Q, .m3F E M O Q, .m3F E M Q R, .m2F F G I K,
  .m3F F G I K, .m1F F G I L, .m1F F G I M, .m2F F G J M, .m2T F G K O, .m3T F G O Q, .m2T F G O R, .m3T F G O R,
  .m1F F I K M, .m2F F I K M, .m3F F I K M, .m2T F I O Q, .m2T F J K L, .m3T F J K L, .m2T F J K M, .m1T F J M O,
  .m1T F K L Q, .m2T F K M Q, .m3T F L M Q, .m1T F L O Q, .m1T F L O R, .m3T F L O R, .m1T F L Q R, .m3T F L Q R
]
private def sp4 : List (OrigSpec) := [
  .m2T G I J K, .m3T G I J K, .m1F G I J M, .m1T G I J M, .m1F G I J O, .m3F G I J O, .m2T G I K L, .m1F G I K M,
  .m1T G I K M, .m1F G I K O, .m1T G I K O, .m2T G I K O, .m3F G I K O, .m2T G I L O, .m3T G I L O, .m2T G I L Q,
  .m2T G I L R, .m3T G I M O, .m1T G I M Q, .m2T G I M R, .m2T G I O R, .m2T G I Q R, .m3T G I Q R, .m1T G I Q S,
  .m3T G I Q S, .m2T G I R S, .m2T G J K L, .m3T G J K L, .m2F G J K M, .m2T G J M O, .m1F G K L O, .m2T G K M O
]
private def sp5 : List (OrigSpec) := [
  .m3T G K M O, .m1T G K M R, .m3T G K M S, .m3T G K O R, .m2T G K R S, .m2F G M Q R, .m2T I J K L, .m3T I J K L,
  .m1T I J K M, .m2T I J M O, .m2T I J M Q, .m2T I J M S, .m2T I J M T, .m3F I J S T, .m2T I K M O, .m3T I K M O,
  .m1F I K M Q, .m2F I K M Q, .m2T I K M Q, .m3F I K M Q, .m1F I K M R, .m2F I K M S, .m2T I K M S, .m3F I K M S,
  .m2F I K O Q, .m2T I K O Q, .m3F I K O Q, .m2F I K O S, .m2F I K Q S, .m2F I L M R, .m1F I M O Q, .m2F I M O Q
]
private def sp6 : List (OrigSpec) := [
  .m3F I M O Q, .m3F I M O R, .m2F I M O S, .m3F I M O S, .m3F I M Q R, .m1T I M Q S, .m2F I M Q T, .m3F I M Q T,
  .m3T I O Q R, .m2F I O Q S, .m2F I O R S, .m2T I O R S, .m2F I Q R S, .m1T J K L T, .m3T J K M O, .m1F J K M Q,
  .m2F J K M Q, .m3F J K M Q, .m2F J K M S, .m3F J K M S, .m1F J K O Q, .m2F J K O S, .m1F J M O Q, .m3F J M O Q,
  .m3F J M O R, .m2F J M Q R, .m2F J M Q T, .m2F J Q S T, .m3F J Q S T, .m2F K L M Q, .m2F K L O Q, .m2F K L R S
]
private def sp7 : List (OrigSpec) := [
  .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m1T K M O S, .m3T K M O S,
  .m2T K M Q R, .m3F K M Q R, .m1T K M Q S, .m3T K M Q S, .m1T K M R S, .m2T K M R S, .m3F K M R S, .m2F K O Q R,
  .m3T K O Q S, .m2F K O R S, .m2F K Q S T, .m3T L M O Q, .m1T L M O R, .m1T L O Q R, .m3T L O Q R, .m1T M O Q R,
  .m2F M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O R S, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m2F M Q R T
]
private def sp8 : List (OrigSpec) := [
  .m3F M Q R T, .m1T M Q S T, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m2T M R S T, .m2F O Q R S, .m3F O Q R S,
  .m2F O Q S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F K, .k5 A B D F L, .k5 A B D G L,
  .k5 A B D I L, .k5 A B D K L, .k5 A B E F L, .k5 A B F G L, .k5 A B F I L, .k5 A B F K L, .k5 A B J K L, .k5 A D E G L,
  .k5 A D E I L, .k5 A D E K L, .k5 A D F G L, .k5 A D F K L, .k5 A D G L R, .k5 A D I K L, .k5 A D J K L, .k5 A E F L R
]
private def sp9 : List (OrigSpec) := [
  .k5 A E F M Q, .k5 A E G L R, .k5 A E J K L, .k5 A F G K L, .k5 A F G O R, .k5 A F G Q R, .k5 A F G R S, .k5 A F I K L,
  .k5 A F J K L, .k5 B D F G L, .k5 B D F K L, .k5 B D G K L, .k5 B D G O R, .k5 B D I K L, .k5 B E F K L, .k5 B E I K L,
  .k5 B E I M Q, .k5 B E J K L, .k5 B F G K L, .k5 B F I K L, .k5 B F I O R, .k5 B F J K L, .k5 B F L O R, .k5 B G I K L,
  .k5 B I J K L, .k5 B J K L Q, .k5 B K M O R, .k5 D E F G K, .k5 D E F G L, .k5 D E F I L, .k5 D E F K L, .k5 D E G I L
]
private def sp10 : List (OrigSpec) := [
  .k5 D E G K L, .k5 D E G L Q, .k5 D E G L R, .k5 D E G O R, .k5 D E G Q R, .k5 D E I K L, .k5 D E I M O, .k5 D E I M Q,
  .k5 D E I M R, .k5 D E I O R, .k5 D E J K L, .k5 D E J M Q, .k5 D E J Q R, .k5 D F G K L, .k5 D F G M O, .k5 D F G M R,
  .k5 D F G O Q, .k5 D F G O R, .k5 D F G Q R, .k5 D F G R S, .k5 D F I K L, .k5 D F I L O, .k5 D F I O R, .k5 D F J K L,
  .k5 D F J M Q, .k5 D F L O Q, .k5 D G I K L, .k5 D G I K M, .k5 D G I M O, .k5 D G I O Q, .k5 D G I O R, .k5 D G I O S
]
private def sp11 : List (OrigSpec) := [
  .k5 D G I Q R, .k5 D G I R S, .k5 D G K O Q, .k5 D G K O R, .k5 D G K Q R, .k5 D G K R S, .k5 D G O Q R, .k5 D I J K L,
  .k5 D I K O R, .k5 D I K Q R, .k5 D I M O R, .k5 D I O Q R, .k5 D J K Q R, .k5 D K M O R, .k5 D K M Q S, .k5 E F I K L,
  .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F J K L, .k5 E F K M O, .k5 E G I K L, .k5 E G I K O,
  .k5 E G I K Q, .k5 E G I K R, .k5 E G I M O, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G I R S, .k5 E G K M O
]
private def sp12 : List (OrigSpec) := [
  .k5 E G K O Q, .k5 E G K O R, .k5 E I J K L, .k5 E I K M O, .k5 E J K O Q, .k5 E J K Q R, .k5 E J M O R, .k5 E J M Q R,
  .k5 E J M R S, .k5 E K M O Q, .k5 E K M O R, .k5 E K M Q R, .k5 E L M O Q, .k5 E L M O R, .k5 F G K M O, .k5 F G K O Q,
  .k5 F G K O R, .k5 F G K Q R, .k5 F G K R S, .k5 F G L Q R, .k5 F G L R S, .k5 F G O Q R, .k5 F G Q R T, .k5 F I J K L,
  .k5 F I K O Q, .k5 F I K O R, .k5 F I K Q R, .k5 F I L Q R, .k5 F J K M O, .k5 F J K O Q, .k5 F J K O R, .k5 F J K O S
]
private def sp13 : List (OrigSpec) := [
  .k5 F J K Q R, .k5 F J K R S, .k5 F J M Q R, .k5 F J M Q S, .k5 F J M Q T, .k5 F J O Q R, .k5 F K M O Q, .k5 F K M O R,
  .k5 F K M O T, .k5 F K M Q R, .k5 F K O Q R, .k5 F K Q S T, .k5 F L M Q R, .k5 F L O Q R, .k5 F L O R S, .k5 F L O R T,
  .k5 F L O S T, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T, .k5 G I J K L, .k5 G I K M O, .k5 G I K O Q, .k5 G I K O R,
  .k5 G I K Q R, .k5 G I K Q T, .k5 G I K R S, .k5 G I L M O, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q R, .k5 G I M Q T
]
private def sp14 : List (OrigSpec) := [
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R T, .k5 G I Q R T, .k5 G I R S T, .k5 G J M O Q, .k5 G J M Q R, .k5 G K M O Q,
  .k5 G K M O R, .k5 G K M Q R, .k5 G K M R S, .k5 G K M R T, .k5 G K M S T, .k5 G K O Q R, .k5 G K O S T, .k5 G K Q R T,
  .k5 G K Q S T, .k5 G K R S T, .k5 G M R S T, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M R,
  .k5 I J K M S, .k5 I J L M O, .k5 I J M O Q, .k5 I J M Q R, .k5 I J M Q T, .k5 I J M S T, .k5 I J O Q R, .k5 I J O S T
]
private def sp15 : List (OrigSpec) := [
  .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M Q R, .k5 I K M Q T, .k5 I K M S T, .k5 I K O Q R, .k5 I M Q S T,
  .k5 I M R S T, .k5 I O R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T,
  .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 L M Q R T, .k5 L M R S T, .k5 L O Q R T, .k5 L O Q S T,
  .k5 L O R S T, .k6 A B D E I J, .k6 A B D E J M, .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E L M
]
private def sp16 : List (OrigSpec) := [
  .k6 A B D E M S, .k6 A B D F I J, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D G I J, .k6 A B D I M O, .k6 A B D J K M,
  .k6 A B E J K M, .k6 A B E J S T, .k6 A B E M O Q, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B F G I J, .k6 A B F I K M, .k6 A B F J M Q,
  .k6 A B J K M Q, .k6 A B J K M S, .k6 A B J K M T, .k6 A B J M O Q, .k6 A B J M O S, .k6 A B J M Q R, .k6 A B J M Q S, .k6 A B J M Q T,
  .k6 A B J M R S, .k6 A B J M S T, .k6 A B J O S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B K Q R S, .k6 A B M O R S, .k6 A B M Q R S
]
private def sp17 : List (OrigSpec) := [
  .k6 A B O Q R S, .k6 A B Q R S T, .k6 A D E I K M, .k6 A D E I M Q, .k6 A D E I M S, .k6 A D E I O S, .k6 A D E I Q T, .k6 A D E J M O,
  .k6 A D E J M Q, .k6 A D E J O S, .k6 A D E J Q S, .k6 A D E J Q T, .k6 A D E J S T, .k6 A D F G I J, .k6 A D F J M O, .k6 A D F J M Q,
  .k6 A D F J M S, .k6 A D I M O Q, .k6 A D I M Q S, .k6 A D J Q R S, .k6 A E F G I J, .k6 A E J K M Q, .k6 A E J K M R, .k6 A E J K M S,
  .k6 A E J K M T, .k6 A E J K O Q, .k6 A E J M O Q, .k6 A E J M O S, .k6 A E J M Q R, .k6 A E J M Q S, .k6 A E J M Q T, .k6 A E J M S T
]
private def sp18 : List (OrigSpec) := [
  .k6 A E J O Q R, .k6 A E J Q R S, .k6 A E M O R S, .k6 A E Q R S T, .k6 A F G I J M, .k6 A F G I J Q, .k6 A F J M O Q, .k6 A J M O R S,
  .k6 A J M Q R S, .k6 A J O Q R S, .k6 A J Q R S T, .k6 A M O Q R S, .k6 A M Q R S T, .k6 B D E F G I, .k6 B D E F I J, .k6 B D E F J M,
  .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T, .k6 B D E F K M, .k6 B D E G I J, .k6 B D E G K M,
  .k6 B D E I J S, .k6 B D E I M Q, .k6 B D E I M S, .k6 B D E J K M, .k6 B D E J L T, .k6 B D E J M O, .k6 B D E J M Q, .k6 B D E J M S
]
private def sp19 : List (OrigSpec) := [
  .k6 B D E J M T, .k6 B D E J O Q, .k6 B D E J O S, .k6 B D E J Q S, .k6 B D E J Q T, .k6 B D E J R S, .k6 B D E J S T, .k6 B D E K M S,
  .k6 B D E M R S, .k6 B D E M S T, .k6 B D F G I J, .k6 B D F I K M, .k6 B D F J M O, .k6 B D G I K M, .k6 B D G I K Q, .k6 B D G I M S,
  .k6 B D G K M S, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I M O Q, .k6 B D I M O S, .k6 B D I M Q S, .k6 B D I M Q T, .k6 B D J K M S,
  .k6 B D J M Q T, .k6 B E F G I J, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O Q, .k6 B E J K Q S
]
private def sp20 : List (OrigSpec) := [
  .k6 B E J K R S, .k6 B E J M O Q, .k6 B E J M O S, .k6 B E J M Q S, .k6 B E J M Q T, .k6 B E J M S T, .k6 B E M Q R S, .k6 B E O Q R S,
  .k6 B E Q R S T, .k6 B F G I M S, .k6 B F G K M S, .k6 B F K M R T, .k6 B J K M Q S, .k6 B J K M Q T, .k6 B J K M R S, .k6 B J K M R T,
  .k6 B J K M S T, .k6 B J K Q R S, .k6 B J K Q S T, .k6 B J M O R S, .k6 B J M Q R S, .k6 B J O Q R S, .k6 B J Q R S T, .k6 B M O Q R S,
  .k6 B M Q R S T, .k6 D E F G I K, .k6 D E F G I M, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q, .k6 D F G I J S, .k6 D F G I M Q
]
private def sp21 : List (OrigSpec) := [
  .k6 D F G I M S, .k6 D F G I O Q, .k6 D F G I O R, .k6 D F G I O S, .k6 D F G K M S, .k6 D F I Q R S, .k6 D J Q R S T, .k6 D M Q R S T,
  .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K M, .k6 E F G I K O,
  .k6 E F G I K Q, .k6 E F G I M Q, .k6 E F G I M R, .k6 E F G I M S, .k6 E F G I O Q, .k6 E F G I O R, .k6 E F G I O S, .k6 E F G I R S,
  .k6 E F G K M Q, .k6 E F G K M S, .k6 E F G K O S, .k6 E F G Q S T, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K M T, .k6 E F I K O Q
]
private def sp22 : List (OrigSpec) := [
  .k6 E F K Q R S, .k6 E J K M Q S, .k6 E J K M Q T, .k6 E J K M R S, .k6 E J K M S T, .k6 E J K Q R S, .k6 E J M O R S, .k6 E J M Q R S,
  .k6 E J O Q R S, .k6 E J Q R S T, .k6 E M O Q R S, .k6 E M Q R S T, .k6 F G I K M S, .k6 F G I M O S, .k6 F J Q R S T, .k6 G K O Q R S,
  .k6 I M O Q R S, .k6 I M Q R S T, .k6 J K M Q R S, .k6 J K Q R S T, .k6 J M O Q R S, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L Q R S T,
  .j44 A I B D F G, .j44 A I B E D F, .j35 A J B D E F, .j35 A J B D F I, .j35 A J B F G I, .j35 A J E B D F, .j35 A J E B F I, .j35 A J E D F I
]
private def sp23 : List (OrigSpec) := [
  .j35 A K J D E G, .j35 A M B E J K, .j35 A M E D F J, .j35 A M J B D E, .j35 A M J B E K, .j35 A M J B F K, .j35 A M J D E I, .j35 A M J D F I,
  .j35 A M J D I K, .j35 A O J B D E, .j35 A O J D E F, .j35 A O J D E I, .j35 A O M B J K, .j35 A O M D E J, .j35 A O M E G K, .j35 A O M E J K,
  .j35 A Q E B F J, .j35 A Q J B D E, .j35 A Q J D E I, .j35 A Q M B J K, .j35 A Q M B J O, .j35 A Q M E J K, .j35 B J E D F I, .j35 B J E D G I,
  .j35 B J E F G I, .j35 B K F D E G, .j35 B K J D E F, .j35 B K J D E I, .j35 B K J D G I, .j35 B K J F G I, .j44 B L F G D F, .j44 B L J K D E
]
private def sp24 : List (OrigSpec) := [
  .j44 B L J K D F, .j44 B M E I F K, .j35 B M E D F J, .j35 B M J D E F, .j35 B M J D E I, .j35 B M J D E J, .j35 B M J D E K, .j35 B M J D E L,
  .j35 B M J D G I, .j35 B M J D G K, .j35 B M J D I K, .j35 B M J E I K, .j35 B M J E J K, .j35 B M J F I K, .j44 B O E K D G, .j44 B O F I D G,
  .j44 B O F K D G, .j44 B O F K D I, .j44 B O J K D G, .j44 B O J M D G, .j35 B O E E J K, .j35 B O J D G K, .j35 B O J D I M, .j35 B O J E J K,
  .j35 B O M D E J, .j35 B O M D E L, .j35 B O M D I K, .j35 B O M E J K, .j35 B Q E D F J, .j35 B Q E E J M, .j35 B Q J D E F, .j35 B Q J D E K
]
private def sp25 : List (OrigSpec) := [
  .j35 B Q J D E M, .j35 B Q J D I M, .j35 B Q J D I O, .j35 B Q J D K M, .j35 B Q J D M O, .j35 B Q J E J M, .j35 B Q J F K M, .j35 B Q K E I O,
  .j35 B Q M D E J, .j35 B Q M D I K, .j35 B Q M D I O, .j35 B Q M E I O, .j35 B Q M E J K, .j35 B Q O D I M, .j35 B Q O E J K, .j35 B Q O E J M,
  .j35 B R Q D I M, .j35 B R Q E J K, .j44 D I E F F G, .j35 D J E F G I, .j44 D K I J G I, .j44 D M E I F K, .j44 D M E I F L, .j44 D M E I I K,
  .j44 D M E J F L, .j44 D M E J G K, .j35 D M E F G K, .j35 D M I F G I, .j35 D M I F G K, .j35 D M J F G K, .j44 D O E G F L, .j44 D O E I F K
]
private def sp26 : List (OrigSpec) := [
  .j44 D O E I F L, .j44 D O E K F G, .j44 D O E K F L, .j44 D O E M F K, .j44 D O E M G K, .j44 D O G K F L, .j44 D O I K F L, .j44 D O I K G L,
  .j44 D O I M F K, .j44 D O I M F L, .j44 D O I M G L, .j44 D O K M F L, .j44 D Q E M G K, .j44 D Q E M G O, .j44 D Q E O F L, .j44 D Q E O G K,
  .j44 D Q I K F L, .j44 D Q I M F L, .j44 D Q I M G L, .j44 D Q L M F L, .j35 D Q J F G K, .j35 D Q J G K M, .j35 D Q M F G I, .j44 D R E I F L,
  .j44 D R E Q G K, .j44 D R I K F L, .j44 D R I K G L, .j44 D R I M F L, .j44 D R I O F L, .j44 D R J M F L, .j44 D R M O F L, .j35 E K J F G I
]
private def sp27 : List (OrigSpec) := [
  .j35 E M I F G K, .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F I K, .j44 E O F M G I, .j44 E O F M G K, .j44 E O I K F G, .j44 E O I M F G,
  .j44 E O I M F K, .j44 E O I M F L, .j44 E O I M G L, .j44 E O J K F G, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J M F G, .j44 E O J M F K,
  .j44 E O J M F L, .j44 E O J M G K, .j44 E O J M G L, .j44 E O J M I K, .j44 E O K M F G, .j35 E O J F G I, .j35 E O J F G K, .j35 E O J F I K,
  .j35 E O M F G I, .j35 E O M F G K, .j35 E O M F I K, .j44 E Q F K G O, .j44 E Q F M G K, .j44 E Q F M G O, .j44 E Q F O G K, .j44 E Q I M F G
]
private def sp28 : List (OrigSpec) := [
  .j44 E Q I M G O, .j44 E Q I O F L, .j44 E Q J M F G, .j44 E Q J M F L, .j44 E Q J M G K, .j44 E Q J M G L, .j44 E Q J M G O, .j44 E Q J M I K,
  .j44 E Q J O F G, .j44 E Q J O F L, .j44 E Q J O G K, .j44 E Q J O G L, .j44 E Q K M G O, .j35 E Q I F G M, .j35 E Q J F G I, .j35 E Q J F G K,
  .j35 E Q J F G M, .j35 E Q J F K M, .j35 E Q J G K M, .j35 E Q J G K O, .j35 E Q J G L O, .j35 E Q J I K M, .j35 E Q J I K O, .j35 E Q J I M O,
  .j35 E Q M F G I, .j35 E Q M F G K, .j35 E Q M F I K, .j35 E Q M F I O, .j35 E Q O F I K, .j44 E R F Q G I, .j44 E R F Q G K, .j44 E R I M G K
]
private def sp29 : List (OrigSpec) := [
  .j44 E R I Q F G, .j44 E R I Q G K, .j44 E R J K F G, .j44 E R J M F G, .j44 E R J M I K, .j44 E R J O G K, .j44 E R J Q F G, .j44 E R J Q F L,
  .j44 E R J Q G K, .j44 E R J Q G L, .j44 E R J Q I K, .j44 E R J Q I O, .j35 E R J F G I, .j35 E R J F G M, .j35 E R J F M O, .j35 E R J G K M,
  .j35 E R Q F G I, .j35 E R Q F I K, .j35 E R Q J M O, .j44 E S J Q I R, .j35 E S J F G M, .j35 E S J F K M, .j35 E S J F K O, .j35 E S J G K M,
  .j35 E S J G K O, .j35 E S J G K Q, .j35 E S J G O R, .j35 E S J I K M, .j35 E S J I M O, .j35 E S J I M Q, .j35 E S J I M R, .j35 E S J I O Q
]
private def sp30 : List (OrigSpec) := [
  .j35 E S J I O R, .j35 E S J K O R, .j35 E S J M O R, .j35 E S J M Q R, .j35 E S J O Q R, .j35 E S M F Q R, .j35 E S Q J K M, .j35 E T J I K M,
  .j35 E T J I M Q, .j35 E T J I M S, .j35 E T J Q R S, .j44 F L J K G I, .j44 F M J K G I, .j35 F M J G I J, .j35 F M J G I K, .j44 F O J K G I,
  .j44 F O J M G I, .j44 F O J M G K, .j44 F O J M I K, .j44 F O K M G I, .j35 F O J G I K, .j44 F Q I M G O, .j44 F Q J K G I, .j44 F Q J M G I,
  .j44 F Q J M I K, .j44 F Q J M I O, .j44 F Q J M L O, .j44 F Q J O I K, .j35 F Q J G I K, .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G K M
]
private def sp31 : List (OrigSpec) := [
  .j35 F Q J G K O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I M O, .j44 F R J K G I, .j44 F R J Q G I, .j44 F R J Q I K, .j35 F R J G I M,
  .j35 F R J G I O, .j35 F R J I K M, .j35 F S J G I J, .j35 F S J G I M, .j35 F S J G I Q, .j35 F S J I K M, .j35 F S J I K Q, .j35 F S J I M O,
  .j35 F S J I M Q, .j35 F S J I M R, .j35 F S J I O Q, .j35 F S J K M Q, .j35 F S J K M R, .j35 F S J K O R, .j35 F S J K Q R, .j35 F S J M O R,
  .j35 F S J M Q R, .j35 F S J O Q R, .j35 F T J G I J, .j35 F T J I K M, .j35 F T J I K S, .j35 F T J I M Q, .j35 F T J I M R, .j35 F T J I M S
]
private def sp32 : List (OrigSpec) := [
  .j35 F T J K M Q, .j35 F T J K M R, .j35 F T J K M S, .j35 F T J M Q S, .j35 F T J Q R S, .j44 G Q I K K M, .j44 G Q I K L O, .j44 G Q I M L O,
  .j44 G Q J M L O, .j44 G Q K M L O, .j44 G R I K K L, .j44 G R I K L O, .j44 G R I M L O, .j44 G R I M O Q, .j44 G R I Q L O, .j44 G R J M L O,
  .j44 G R K M L O, .j44 G R K M O Q, .j44 G R K Q L O, .j44 G S I K K M, .j44 G S I K O R, .j44 G S I M L R, .j44 G S I M O Q, .j44 G S I M O R,
  .j44 G S I O L R, .j44 G S I Q L R, .j44 G S K M I J, .j44 G S K M L R, .j44 G S K M M Q, .j44 G S K M O R, .j44 G S K M Q R, .j44 G S K O L R
]
private def sp33 : List (OrigSpec) := [
  .j44 G S K O Q R, .j44 G S K Q L O, .j44 G S M Q O R, .j44 G T K M Q R, .j44 G T K M R S, .j44 G T M Q R S, .j44 G T M S Q R, .j44 I Q J M K O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J Q K M, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L O,
  .j44 I R M Q L O, .j44 I S J K K O, .j44 I S J K O R, .j44 I S J M K O, .j44 I S J M K R, .j44 I S J M L Q, .j44 I S J M O Q, .j44 I S J M O R,
  .j44 I S J M Q R, .j44 I S J O M O, .j44 I S J O M R, .j44 I S J Q K M, .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S K M O Q
]
private def sp34 : List (OrigSpec) := [
  .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q O R, .j44 I S M Q O R, .j35 I S J K M Q, .j35 I S J K M R, .j35 I S J K O Q, .j35 I S J K O R,
  .j35 I S J K Q R, .j35 I S J L Q R, .j35 I S J M O Q, .j35 I S J M O R, .j35 I S J M Q R, .j35 I S J O Q R, .j44 I T J K M Q, .j44 I T J M K M,
  .j44 I T J M O Q, .j44 I T J M O S, .j44 I T J M Q S, .j44 I T J M R S, .j44 I T J Q K M, .j44 I T J Q M O, .j44 I T J Q M Q, .j44 I T J S K M,
  .j44 I T J S M O, .j44 I T J S M Q, .j44 I T J S M R, .j44 I T J S O R, .j44 I T J S Q R, .j44 I T J S Q S, .j44 I T M Q R S, .j44 I T M S Q R
]
private def sp35 : List (OrigSpec) := [
  .j44 I T M S R S, .j35 I T J K M Q, .j35 I T J K M R, .j35 I T J K M S, .j35 I T J K Q S, .j35 I T J K R S, .j35 I T J L M Q, .j35 I T J L M R,
  .j35 I T J M O Q, .j35 I T J M O S, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O R S, .j35 I T J Q R S, .j35 J S M K O R,
  .j35 J S M O Q R, .j35 J S O M Q R, .j35 J S Q K O R, .j35 J S Q M O R, .j35 J S Q M Q R, .j44 J T M Q Q R, .j35 J T M Q R S, .j35 J T Q K R S,
  .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T S K M S, .j35 J T S K Q R, .j35 J T S M O R, .j35 J T S M Q R, .j35 J T S O Q R, .j44 K R M O L Q
]
private def sp36 : List (OrigSpec) := [
  .j44 K R M Q L O, .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S O Q L R, .j35 K S M L O R, .j35 K S M L Q R,
  .j35 K S M M Q R, .j35 K S M O Q R, .j44 K T M O Q R, .j44 K T M O R S, .j44 K T M Q O R, .j44 K T M Q R S, .j44 K T M S Q R, .j44 K T O Q R S,
  .j44 K T O S Q R, .j44 K T Q S O R, .j35 K T M L R S, .j35 K T M Q R S, .j44 M T Q S O R, .j35 M T Q O R S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I J T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k B Q E,k B K E,k D O Q,k F A L,k B F O,k D I E]), ([P K M S,P M S T,P D E F],[k A A B,k A A J,k A A K,k A A O,k B K E,k B M O,k D I E,k D L T,k F B B,k E A L,k B K F]),
  ([P R S T,P M Q R,P F I K,P B D G,N B J K,N F J M,N F J T],[k A A G,k A A M,k A A O,k F M I,k D S G,k F J R,k E S I,k E S J,k B I T,k E A O,k B Q F,k B Q J,k F A M,k F M D]), ([N I K Q,P K O R,P M S T,P B D G,N J M O,N B J K,N O Q R,N E F K,N G I K,N R S T,N F J T,P F I K,N F J S,N L Q R,P Q S T],[k A A A,k A A B,k A A J,k A A M,k A A R,k B K J,k B Q J,k B Q K,k B D G,k B Q E,k F B G,k F A G,k B A B,k D I G,k B A F,k F A O,k D A J,k F D E,k B G D,k E K M,k B J G,k E D B,k E D D,k F J S,k D D K]),
  ([N G I K,P M Q R,N I M R,N J M O,P D E F,P Q S T,N O Q R,P M S T,N B J K,N E F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A R,k A A S,k B A K,k F M J,k A O I,k B D G,k B F K,k B M I,k B Q E,k A D F,k A A D,k B K E,k A R A,k A O G,k F L I,k D G R,k E A T,k D G S,k D I D,k D I E,k B I L,k B K G,k B J S,k B K B,k A F E,k F A J,k D I G,k E S B,k F A S,k B B S,k B Q I,k F M K,k F M L,k E S J,k D D F,k E B D,k E B J,k E D D,k F B O,k B J G,k D A J,k E K Q,k F D I,k B G D]), ([P M Q R,N B J K,N K M R,N G I O,N I M R,N J M O,P D E F,P Q S T,N O Q R,P M S T,N E F K],[k A A B,k A A G,k A A J,k A A K,k A A R,k A A S,k F M J,k F M M,k A D F,k A A D,k B K E,k A L Q,k A J J,k E A T,k D G S,k D I E,k A J I,k A F E,k E R R,k B B S,k F E R,k E A O,k F M K,k B I R,k D A J,k F F T]),
  ([N B J K,N E F K,N G I O,N J M O,P D E F,P Q S T,N O Q R,P M Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k B B B,k A O I,k B D G,k B M I,k A D F,k A A D,k B K E,k B B K,k B K F,k A O G,k D G R,k E A T,k D G S,k D I E,k B A S,k B J S,k A F E,k F A T,k F B A,k A J T,k B B S,k F A Q,k F A R,k F M O,k B O B,k B Q R,k B T D,k D D I,k E R R,k E B J,k B I L]), ([N G I K,N R S T,N G J M,P I O Q,P B J M,P M S T,P M R S,P M Q T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k A O I,k B M I,k B Q E,k A D F,k D G Q,k B K E,k B Q F,k A O G,k D G R,k A G E,k D G S,k B K G,k B J S,k A G D,k E R Q,k D I G,k D J M,k B D I,k D S L,k D D I,k D D J,k D D K,k E S K,k F B S,k B I G,k D A J,k F F I]),
  ([N R S T,P B J M,P I O Q,N K M R,N K M Q,N G J M,P M S T,P M Q T,P D E F,N L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A S,k D A B,k F M J,k B M I,k B K E,k A J K,k F M R,k D G R,k D G S,k B J T,k E R R,k B T D,k F E R,k D M E,k D A J,k E S K,k F F T,k B K D]), ([P M Q R,P R S T,P B J K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k B Q E,k D G Q,k B I I,k B K E,k D G O,k D S G,k B M O,k F J R,k A G E,k A E K,k D G S,k A G D,k D I M,k E S I,k B K Q,k D I G,k B D I,k D S L,k D D B,k E A D,k F M D,k B L F]),
  ([N E F K,P M Q T,P D E F,N G I O,N J M O,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k B B B,k B R A,k F M Q,k A O I,k B Q E,k A A F,k A D F,k D G Q,k B K E,k E R M,k B B K,k B K F,k B M O,k A E E,k A O G,k A L E,k D J L,k A G E,k D G S,k B Q M,k B A S,k A E F,k D L Q,k A M Q,k A G D,k D L M,k F J I,k B G R,k A J M,k F M S,k F M T,k B O B,k B T D,k D D I,k E R R,k D S L,k B K G,k B D I,k D I G]), ([P M Q T,N J M O,N G I O,P D E F,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F M I,k B B B,k B R A,k F O A,k B Q E,k A A F,k A D F,k B K E,k E R M,k B B K,k B M O,k D I F,k E A L,k A L E,k D J L,k D G S,k B Q M,k B A S,k A E F,k D L Q,k A M Q,k D L S,k F J I,k B O K,k B G R,k F M T,k A J M,k F M S]),
  ([N E G I,N G I R,P R S T,N F J Q,N M Q T,N I M O],[k A A G,k B K R,k B K L,k F I R,k E S Q]), ([N K M Q,N I K R,N F J M,N M Q T,P R S T],[k A A G,k B T E,k F L Q,k E R R,k B Q L]),
  ([N J Q R,P R S T,N M Q T,N I M O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B M O,k A O G,k D G R,k D J L,k A G E,k D G S,k D I A,k B J S,k A F F,k A G D,k E T F,k E T G,k A F E,k F O D,k F O E,k B B S,k D I G,k E T A,k B D I,k B Q F,k D S L,k D B T,k E A O,k B I O,k B J A,k E S Q,k F I R]), ([P G I K,N F Q R,N E F Q,N M Q T,P R S T,N F J Q,N B J Q,P F K M,P F G K,N I M O,N M Q R,P B D G,N F J M],[k A A B,k A A G,k A A J,k A A K,k A A O,k A K G,k B O B,k E R R,k E R M,k A E I,k B T D,k A E F,k E E G,k E S S,k E A O,k B K S,k B I O,k E A K,k E S Q,k B F S,k F I R,k E M Q,k B J A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P R S T,N M Q T,N I M O,N M Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F O F,k A O I,k B M I,k B Q E,k A D F,k A A D,k B K E,k E R M,k B B M,k B M O,k D M G,k D R R,k A O G,k D G R,k D J L,k D G S,k D I E,k F K F,k E D R,k A L G,k B J S,k A F F,k F B E,k A E I,k B G Q,k A F E,k A E F,k B B S,k E A L,k B K F,k F O G,k B K G,k B Q F,k D I G,k E T A,k B F T,k B R K,k F L Q,k E M R,k E B K,k B J F]), ([N G I K,N R S T,N M Q S,N M Q R,N F J Q,P F I K,N I K O],[k A A A,k A A B,k A A O,k B Q I,k B S D,k B Q F,k E T A,k F K T,k F L E,k D A J]),
  ([N D G I,N R S T,P I L O,N M Q R,N M Q S,N F J Q,N G I O,N I M O],[k A A G,k B I R,k B I O,k E S Q,k F E T,k F G D,k D A J]), ([N J M O,N G I O,P D E F,P Q S T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F O B,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B B K,k B M O,k A L Q,k B B E,k A O G,k D G R,k A L F,k D J L,k A G E,k D G S,k D I A,k B A T,k B J S,k A O K,k A F F,k A G D,k B O D,k E S B,k F O I,k A F E,k A R S,k F O J,k F O K,k B B S,k E R R,k E S O,k E A O,k B T D,k D M A,k D M B,k D B T,k F E S,k D S L,k D A J,k B D I,k F G B,k D I G,k B K O]),
  ([P B J K,N I K Q,P I L O,N R S T,P J M O,P M O R,P J K Q],[k A A K,k A A M,k A A O,k D M A,k B M O,k F E S,k A E F,k D A J,k D M D]), ([P G I K,N R S T,P Q S T,N G I O,P D E F,P J M O,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k A L O,k A L A,k A D F,k A A D,k B I I,k B K E,k A L Q,k A O R,k D J L,k D J O,k D I A,k D I B,k D I D,k D I E,k A F F,k E R R,k E S O,k A F E,k B T B,k B B S,k F O M,k E A L,k E A O,k B K F,k B I O,k B I R,k E S Q,k E T I,k B T J,k F A E,k F E R,k D A J,k F F T,k F G D,k F B B,k B B E,k B B B]),
  ([N R S T,N G I O,N O Q R,P D E F,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F O L,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k E R M,k B M O,k B T L,k A J K,k A O G,k D G R,k D J L,k A G E,k D I A,k D I B,k D I D,k D I E,k A S I,k A L G,k B J S,k A F F,k A G D,k A R S,k A F E,k A F G,k F O O,k B B S,k B B T,k B I L,k B K G,k B Q F,k D I G,k A K B,k E T A,k E T K,k B D I,k B F T,k A K A,k E T D,k D A B,k D S L,k F A A,k D D D,k E B D,k E B J,k E B L,k E B Q,k B Q Q,k F B O,k B D E,k D A J,k D G I,k F A I,k D T F,k E J F,k B R Q,k E T B,k B J J,k F A F,k F L E,k E B T,k B B E,k F B D,k B J G,k B B B,k E K Q,k F A S,k B G D,k F D I]), ([N G I K,N M Q R,P J M O,P M O Q,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B Q F,k A O G,k D G R,k D J L,k A G E,k D I A,k D I E,k B I L,k B K G,k B J S,k A F F,k A G D,k D I G,k A K B,k A F E,k B D I,k E T D,k B B S,k D S L,k F O I,k D D D,k F A Q,k E B J,k B Q R]),
  ([N G I O,P Q S T,N O Q R,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F O L,k F O Q,k A D F,k B I I,k B K E,k B M O,k B T L,k D J O,k D I E,k A S I,k D S G,k F O R,k A L O,k E R R,k A O R,k B T D,k F O I,k D L Q,k F A T,k E A L,k B K F]), ([P R S T,N K M Q,P J M O,P M O Q,P D E F,P J M Q],[k A A B,k A A G,k A A K,k A A M,k B E J,k D S G,k D G G,k B T D,k F O R,k E R R]),
  ([P G I K,N R S T,P D E F,P G I O,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k A L A,k A J J,k D M K,k A D F,k A A D,k B K E,k E R M,k E R S,k B M O,k E S D,k A J K,k A G E,k D J L,k D G S,k D G T,k D I A,k D I B,k D I D,k A L R,k A G G,k A F F,k E R R,k E R T,k B O F,k E S E,k E S O,k E S R,k E T J,k A F G,k B L D,k B T B,k A S E,k B T G,k B J M,k B T K,k B B T,k F O M,k E S T,k D G I,k D M D,k F A I,k E A M,k E A Q,k A D B,k E B D,k B D J,k B D D,k E J E,k D T F,k B F S,k E D A,k D S T,k F A F,k B L A]), ([N G I K,P J M O,P D E F,P M O Q,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k A O I,k B Q E,k D M L,k A D F,k A A D,k B K E,k A O G,k A G E,k D J L,k B I L,k B K G,k A G D,k A F F,k D I G,k A F E,k B D I,k B B S,k D S L,k E B J,k D D D]),
  ([P G I O,N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A O I,k B M I,k B K E,k B T L,k E S D,k A O G,k D G R,k D G S,k D I A,k D I E,k B J S,k E R T,k A J T,k A S I,k E T D,k A M A,k F Q B,k F Q A,k D S G,k F O T,k F O I,k F A T]), ([P R S T,N Q S T],[k A A M,k B B L,k B B M]),
  ([N B J K,P G I K,N O Q R,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q D,k E A Q,k A D F,k E A L,k A A D,k B K E,k A L O,k A L Q,k B R A,k F O S,k E A R,k B K F,k D G S,k D I A,k D I D,k D I E,k A O R,k A F E,k E R R,k B B S,k E A O,k B I O,k B I S,k E S Q,k E T M,k B T I,k F A D,k F E K,k D A G,k D A I,k A R K,k F F S,k E T O,k F B B,k B I T,k F I S]), ([P G I M,P B J K,P D E F,N I K M,N O Q R,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k F Q D,k A L D,k B M I,k D M L,k B K E,k E R O,k A J K,k A L Q,k B R A,k F O S,k D G R,k A G E,k D G S,k D I A,k D I B,k D I D,k A E F,k F Q E,k B K A,k A G D,k E S Q,k E T I,k E T M,k B T I,k A Q Q,k B T J,k D L O,k D L R,k B T D,k B T E,k F E K,k D M E,k F M S,k D A G,k E S I,k B T F,k F I S,k D D A,k B K Q,k D S L,k D I G,k B D I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G I K,N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q D,k F Q F,k A L A,k D M K,k A D F,k B K E,k B M O,k A L K,k A L O,k B R A,k F O S,k A G E,k D J L,k D G S,k A M S,k A O R,k A G D,k E R R,k B G R,k A J M,k F Q G,k A L I,k B K L,k D I G,k B D I,k D S L,k D B T,k D D A,k F B K,k F F S,k D A I]), ([P B J M,N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q D,k F Q I,k A O I,k B M I,k B Q E,k D G Q,k B K E,k B R A,k F O S,k B Q F,k A O G,k D G R,k A G E,k D G S,k D I A,k D I B,k D I D,k F Q E,k B K G,k B J S,k A G D,k D I G,k A K B,k E T A,k E T K,k E T Q,k B D I,k A J L,k D A A,k D A B,k D S L,k A J M,k D D G,k B O E,k E S J,k F B J,k F M R,k B Q J,k D A G,k F L R]),
  ([N O Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q D,k F Q I,k F Q J,k A O I,k B M I,k B Q E,k A D F,k A A D,k B K E,k E R M,k A J K,k B R A,k F O S,k B Q F,k E B D,k A O G,k D G R,k D J L,k D I A,k D I D,k D I E,k A L G,k B I L,k B K G,k B J S,k A F F,k D I G,k A K B,k E B Q,k E T A,k E T Q,k A F E,k A F G,k B F T,k D A A,k B B S,k B B T,k E T T,k E B J,k E B L,k B Q R,k F B I,k F A J,k D A G,k D A I,k E K O,k F A B,k B R T,k E B S,k E T R,k B J G,k B J K,k F D G,k F L R,k F A S]), ([N K Q R,N G I K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k B Q J,k F Q K,k A K T,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k A T S,k A M M,k A O G,k D G R,k D J L,k A G E,k D G S,k D G T,k D I D,k B Q I,k A M L,k B K G,k B J S,k A F F,k A G D,k F A K,k D I G,k E S B,k E S M,k A F E,k B D I,k B F T,k D S E,k D G K,k D M F,k B B S,k B R I,k D T L,k A E G,k E K R,k E B K,k B J E]),
  ([N G I K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q K,k F Q L,k A O I,k B M I,k B Q E,k A D F,k D G Q,k A A D,k B K E,k B Q F,k F L B,k A O G,k D G R,k D J L,k A G E,k D G S,k D I D,k B I L,k B K G,k B J S,k A F F,k A G D,k D I G,k A K B,k E T Q,k A F E,k B D I,k E T S,k F L K,k B B S,k D S L,k B Q G,k E S B,k D D E,k D S E,k E B J,k B Q O]), ([P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q K,k F Q M,k B Q E,k A D F,k D G Q,k A A D,k B I I,k B K E,k B M O,k D J L,k A G E,k A E K,k D G S,k D I D,k A F F,k A G D,k D I M,k E R R,k E T L,k A F E,k B T A,k F G Q,k B B S,k D G M,k D S E,k E R T,k B I Q,k B K M,k E A O,k D I G,k B D I,k D S L,k D D A,k D T O,k F L K,k B L E]),
  ([P J K O,P A B J,P G I K,N A M O,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k D T O,k A L A,k B I I,k A R R,k B F O,k E A O,k E I S,k D I M,k D T S,k E F D,k A F F,k B E K,k A F E,k D S Q,k B B S]), ([P A B J,P O Q R,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k A L A,k B I I,k B M O,k B F O,k D O O,k D O R,k E I S,k F G Q,k B T A,k D I M,k D G M,k D R L,k E F D,k E K J,k A F F,k B E K,k B I Q,k A F E,k F Q Q,k B M Q,k F L K,k D D A,k D F I,k E A O,k D S Q,k B B S]),
  ([P O Q R,P G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F Q O,k F Q R,k A L A,k B E J,k B M O,k B F O,k A B D,k D O R,k E I S,k B D D,k B T A,k E A J,k D M I,k D K O,k E D M,k F L K,k B M Q]), ([N A B J,P E J K,N O Q R,N I K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k A O J,k B D G,k B M I,k B Q E,k B E J,k B M O,k A J K,k A B D,k A E F,k A I I,k D I M,k B F Q,k B D D,k E F D,k E A J,k B D L,k A D S,k D K L,k D K M,k D K O,k D K Q,k D K R,k D S M,k B T D,k B T F,k E R S,k B I F,k D L G,k D L F,k B R A,k F E R,k E M M,k B I G,k F F I,k D A J,k D M J,k F M D,k E E O,k B M T]),
  ([P D G I,P B D G,N K M S,P I L O,P I O Q,P G I K],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A S,k F Q O,k D J Q,k D J R,k E A O,k F Q S,k A L A,k B S J,k E F E,k A J K,k B F O,k A O J,k B T F,k A Q K,k E A I,k A E F,k B F Q,k E I S,k A D S,k A I I,k D B J,k D I M,k D K L,k D K M,k D K Q,k F Q T,k D L F,k A E R,k E F D,k B T D,k F E R,k A B E,k A B G,k B D L,k D L G,k D D S,k E M M,k E E O,k B M T,k D D Q,k F M D,k D A J,k F F I,k B G K,k B I G,k E E I,k D S K]), ([N D G I,N G I O,N I K M,N I K Q,N K M S,P E J K,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k F Q O,k B I Q,k B I R,k B I M,k B I O,k B S J,k B F F,k F G A,k A L Q,k B F O,k A Q K,k F F T,k F Q S,k B I T,k D Q A,k F Q T,k E L R,k E M J,k E S G,k D R F,k F E S,k D A J,k D R K,k D R M,k B T D,k D B T,k D R B,k E A Q,k F I R,k B D D,k B J A,k E O T,k E T F,k D G D,k D T T]),
  ([N G I O,N K M S,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k A L O,k F Q S,k A L A,k B S J,k B M I,k B F F,k B I I,k A L Q,k B F O,k A O R,k B R A,k D O J,k D O R,k D O T,k E I S,k B T F,k A I I,k D I M,k F R B,k E F D,k F R A,k A F F,k B E K,k A F E,k A D M,k B B S,k D B A,k D B B,k D B I,k D S Q,k D F F,k D F G,k D F J,k D F S,k B T D,k F E R,k D F O,k E S K,k B I G,k F F I,k D A J,k D G O,k F M D,k E A F,k B J O]), ([N K M S,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F Q S,k F R D,k A L A,k B S J,k B I I,k B F O,k B T L,k E R S,k D O K,k D O R,k D O S,k D Q F,k D Q G,k E I S,k E K F,k E K J,k B S R,k B T B,k B T G,k A I I,k D I M,k A I T,k D F K,k D K R,k F Q T,k E F D,k A B B,k A F F,k B E K,k D B L,k A F E,k D S Q,k E B B,k B B S,k E R T,k E A I,k D R G,k E Q B,k A R M,k B T K,k D B M,k B J A,k D R K,k E D O,k E T F]),
  ([P R S T,P B D F,N D G I,P A B E,P E Q S,N M S T,N I M S],[k A A B,k A A G,k A A K,k A A M,k A A S,k F M I,k F Q O,k F Q E,k F I T,k B I I,k F J R,k B F O,k D B O,k B J A,k B I T,k E D O,k E L R,k E T F,k D R K]), ([P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F Q S,k F R E,k A L A,k A J J,k B I I,k B M O,k B F O,k D R O,k A S D,k D O S,k D Q K,k E I S,k B T B,k A S B,k A O R,k B T G,k A I I,k D F I,k D I M,k D K O,k D R E,k E R G,k F Q T,k E F D,k A B B,k A F F,k B D L,k B E K,k A F E,k D E T,k D S Q,k B B S,k E A I,k B I O,k D Q A,k D Q B,k D Q D,k F R F,k B T J,k D R D,k F B T,k D A J,k D R G,k E R T,k B I R,k F G D,k D R A,k B R K,k F B K,k D R I,k D A G,k E S I,k F I S,k B I T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E J K,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k A O I,k B M I,k B Q E,k B M O,k A J K,k B Q F,k A O G,k D F I,k D I M,k B F Q,k E F D,k D Q Q,k B D L,k B I E,k D S S]), ([N O Q R,P M Q R,P O R S,P D F L,P D E J,P A D E,P I O R,P E F L,P J M O,P O Q S,N L O Q],[k A A O,k F M I,k B A K,k A R J,k B O Q,k D A G,k B T L,k D G I,k F J L,k A S I,k A Q R,k F K Q,k E J K,k D E O,k D T G,k E Q S,k E F T]),
  ([N M O Q,P I O R,P O R S,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R I,k F F B,k B Q E,k A K F,k B L K,k B O G,k B F O,k A I F,k B G L,k A S B,k A K E,k D J I,k D O O,k A I E,k D I S,k B F R,k B D K,k E J A,k E Q F,k B Q O,k D E O,k F G M,k F I M,k B T R]), ([P I M O,P M O Q,P K O S,P O R S,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k E M I,k A O I,k B Q E,k E R M,k A O R,k B F O,k A O G,k D O O,k A L G,k B K G,k F G I,k F G L,k F G M,k D I G,k A T T,k B R J,k B F T,k E I T,k E M D,k B L T]),
  ([N E I M,N I M O,N B D G],[k A A A,k A A B,k A A J,k A A R,k B G G,k B L B,k A D G,k E J L,k D A K,k A E Q,k B B S,k A E O]), ([P I O R,P O R S,P K M S,N B D F,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R I,k F R K,k F F B,k A O I,k B Q E,k E R M,k A T G,k B M O,k B E K,k B F O,k B Q F,k A I F,k B F A,k B G L,k A S B,k A O G,k D E Q,k D M Q,k D M R,k A Q I,k A I E,k A D K,k D I S,k A L G,k F F M,k A Q F,k D K I,k E J A,k D J D,k A F S,k F R L,k A F R,k F R M,k A G R,k D I L,k D J I,k B G F,k A E T,k B D K,k E M F,k E Q M,k A T L,k A T M,k D A Q,k D E O,k A Q O,k A B A,k B B R,k B B S,k F I Q,k B D D,k A E L,k A E O,k E G L,k E K B,k E M E,k D S E,k D A I,k F R J,k B Q R,k B R K,k D K F,k D L L,k D S J,k B E D]),
  ([N I M O,P O R T,N B D G,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R M,k F R I,k A O I,k B M O,k B F O,k B Q F,k A I F,k B G L,k A O G,k A S D,k A G R,k A Q I,k A I E,k A S B,k D J I,k A Q F,k D I S,k A F A,k B D K,k D I L,k D Q D,k B G F,k B Q Q,k E Q M,k D A Q,k D E O,k B B S,k F K O,k A E O,k E K B]), ([P O R S,N B D G,P K M S,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F R G,k F R I,k F R O,k A O I,k B Q E,k B S E,k A D E,k A K F,k E R M,k A T G,k A T I,k B M O,k B E K,k B Q F,k B F A,k B G L,k A O G,k A K E,k A S D,k D M Q,k D M R,k A Q I,k A D K,k A L G,k B E R,k A S F,k F F M,k A Q M,k D K I,k D J B,k D J D,k D O D,k A F S,k B R B,k A F R,k F R Q,k F G M,k F R L,k B L L,k B O I,k B R J,k F K S,k A T B,k B T L,k D J I,k E Q F,k D O E,k B M D,k A E T,k D A Q,k D J G,k B E D,k B B S,k D S J,k A E O,k D K E,k E L M,k E I B,k F K R,k F G O,k B T T]),
  ([N B D G,N B D F,P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F R G,k F R I,k F R R,k A O I,k B Q E,k B S D,k E R M,k B M O,k B E K,k B Q F,k B F A,k B B G,k B T K,k D A J,k A O G,k D M Q,k D M R,k A Q I,k A D K,k B B I,k D O B,k A L G,k A Q F,k D K I,k B A G,k A L Q,k B E M,k D M T,k B D R,k F B G,k F E O,k F B I,k F G J,k D F D,k F G O,k F D B,k F K T,k E I E,k E I F,k B L R]), ([N O R S,P I M O,P B D G,P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R I,k D A D,k D A J,k A O I,k B Q E,k B S D,k E R M,k B B G,k A O R,k A T G,k B F O,k B E B,k A O G,k B T M,k A T T,k D O L,k D O O,k A L G,k B K G,k A Q T,k A Q L,k F E M,k D I G,k F G O,k F G J,k D G A,k B F T,k F K T,k F D B,k E M B,k E L S,k B L R]),
  ([N M Q R,P O Q R,N E J O,N J S T,N F G K,N L M Q,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k D A E,k A T J,k A O I,k B Q E,k E R M,k F K R,k B M A,k A O G,k E L L,k A L G,k B K G,k B F T,k D I G]), ([P I M O,P D F L,P K M S,P B D G,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k F R I,k F R T,k A O I,k B Q E,k B S E,k A A F,k A K F,k E R M,k A O R,k A T G,k A T I,k A F F,k B Q F,k B G L,k A O G,k A K E,k F F A,k B A M,k A D L,k D M Q,k D M R,k A L G,k B F I,k B K G,k B F R,k A S B,k A S F,k F F M,k F G F,k F G M,k A D O,k D I G,k D I S,k D J B,k D J D,k B O I,k B R J,k F K S,k D K E,k B F T,k F R L,k E Q F,k D J T,k D L L,k B A D,k B T L,k D J G,k F I J,k F S A,k F G O,k E I A,k B Q A,k F K Q,k F L L,k E L E,k B J E]),
  ([P O Q R,P D F L,N D I K,N G I Q,N E J M,N M S T,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A R,k A A S,k F R G,k F M G,k A O I,k B Q E,k D S E,k A F F,k B R D,k A O G,k E K B,k A F D,k D M R,k B K G,k D O F,k F G Q,k D I G,k A K D,k A E Q,k B G A,k A E L,k A L S,k E J T,k F G K,k A K M,k B Q A]), ([P M Q R,P M O Q,P D E J,P K O S,N E J M,N O Q R,P D F L,N D I K,N M S T,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k F Q O,k B Q E,k A K F,k A F F,k A K E,k D M O,k D M R,k B F R,k B S R,k F G O,k B Q S,k F B I,k B B B,k B O Q,k D A G,k D A I,k E G G,k F G G,k B O L,k E J S,k E Q G,k A S G,k D J G,k F K Q]),
  ([P G K M,N M Q T,N L O R,P D F L,N I M O,P D F K,P K M S,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k F R I,k D J T,k A O I,k B Q E,k E R M,k B M O,k A F F,k B F O,k B Q F,k F D D,k B G L,k A F J,k A O G,k A S D,k A D L,k D M Q,k F J D,k A Q F,k A L G,k B D Q,k B K G,k A S B,k F F M,k D L K,k D I G,k D I S,k D J D,k B Q O,k B Q S,k B F T,k E L R,k E M B,k F S D,k A T M,k D F B,k E G J,k E G K,k B O L,k B O S,k E M D,k F L O,k B J D]), ([N J S T,P Q R T,P D F L,P D F K,P K M S,P B D G,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q O,k F R G,k F R I,k F S B,k A O I,k B Q E,k A T G,k B M O,k A F F,k B F O,k B Q F,k B G L,k A O G,k A S D,k F K L,k D M Q,k D M R,k A Q I,k B F I,k B I L,k B K G,k A S B,k F F M,k F I O,k A Q F,k A D O,k D I G,k D I S,k D J D,k D J S,k D K B,k E L R,k B Q O,k B Q Q,k F B R,k F M G,k F S E,k B Q R,k F I K,k F S F,k B R K,k E M F,k F G E,k B G F,k D I K,k E J L,k A E Q,k A E L,k E J K,k B O S,k F M E,k A S M,k A S O])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N E J S,N I M O,P D F L,N M Q R,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k A O I,k B Q E,k A K F,k E R M,k A F F,k B F O,k B Q F,k A O G,k A K E,k D M Q,k D M R,k A Q I,k E Q M,k F J D,k A L G,k B K G,k B F R,k F F M,k A Q F,k B G F,k D I G,k E Q F,k A J D,k D I L,k B F T,k B O I,k B O J,k B O K,k E J L,k E Q I,k B A O,k A Q D,k F G E,k A E Q,k B L R,k F G J,k A E L,k E L S,k E J K,k F D B,k B O T,k B O S,k F E A,k F M E,k F J E]), ([N B D F,P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k F R I,k F R S,k A O I,k B Q E,k A K F,k E R M,k A T G,k B M O,k B E K,k B F O,k B Q F,k B G L,k A O G,k A K E,k A S D,k D M Q,k D M R,k A Q I,k F J D,k A L G,k B F I,k B I L,k B K G,k B E L,k A S B,k F F M,k A Q F,k A D O,k D B F,k D I G,k D I S,k D J D,k D J S,k D K B,k B B R,k B F T,k E L R,k F S B,k B Q O,k F S D,k F S E,k B Q R,k F S I,k A O T,k D J G,k F G J,k F S G,k B R S,k B T T,k E L S,k E M B,k B L R]),
  ([N M Q R,N D F G,N G M Q,P O R S,N E J Q,N G K M,N G I M],[k A A A,k A A B,k A A G,k A A O,k A A S,k F Q O,k F R G,k B R K,k B Q R,k A O I,k B Q E,k B R J,k B D L,k B F O,k B Q F,k A O G,k A B M,k D O O,k E M F,k F G E,k F G M,k B G F,k F E B,k D E D,k B I A,k E J I]), ([N E I M,P F G M,P D E J,N M S T,N L O Q,N G I R,N G K M,N K M R,N D F G,N I M Q,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A S,k F Q O,k B E T,k B G I,k B F J,k B L B,k B Q E,k A F F,k B F O,k A D R,k D I J,k B I K,k D K K,k E J I,k E K S,k E J K,k B G T,k B I B,k B D B,k F D A,k A M F,k D A G,k F E G,k F I O,k E Q E,k D B K]),
  ([P Q R T,N E J M,N D F G,P M Q R,N J S T,N G K M],[k A A A,k A A B,k A A G,k A A O,k A A S,k F Q O,k F R G,k F K Q,k B Q E,k B F O,k B Q F,k D O O,k E L B,k F I I,k B I B,k F E D]), ([P K M S,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k F R I,k F S J,k A O I,k B Q E,k E R M,k A T G,k B M O,k B F O,k B Q F,k B G L,k A O G,k D J L,k A S D,k D F E,k D O L,k D O M,k D O O,k A Q I,k F J D,k A L G,k B D L,k A S B,k F F M,k B S T,k A Q F,k B G Q,k A B L,k D I S,k D J D,k D J F,k D Q D,k D Q K,k D Q L,k E O O,k B R I,k B R J,k A M S,k B G R,k E L T,k E O Q,k B S B,k F G F,k B R M,k F B T,k D A J,k F G M,k F S K,k A T K,k F G O,k F B K,k F S L,k D E E,k B G F,k E Q M,k D E O,k F I L,k F S M,k D A G,k D S E,k F B Q,k E J R,k B G T]),
  ([N Q R T,N G I Q,N K M R,N K M S,N G K M,N L O Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F Q O,k F R G,k B R D,k B R O,k D A G,k A O I,k B M I,k B Q E,k F D R,k B R I,k A J K,k B F O,k F D A,k F L K,k A O G,k B M G,k D R L,k D S E,k B F Q,k D O J,k B Q G,k A J Q,k F F J,k E K L,k E J R,k B F D,k D F S,k D L F,k D S R,k E A J,k B D D]), ([P O Q R,P F G Q,P A D F,P M S T,P B D F,P F G O,P M O Q,N K M S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A S,k F Q O,k F R G,k A O I,k B M I,k D G M,k D R L,k D S E,k F L K,k A J K,k A B M,k B F O,k A O G,k B M Q,k B Q G,k B F Q,k E J R,k E K L,k B I E,k D S S,k D F S,k D T S,k F J T,k B G L,k E L J,k D T Q]),
  ([P D F I,P E I O,P I O Q,P A D F,P M Q R,P E J K,P B D F],[k A A A,k A A B,k A A K,k A A M,k A A O,k B M I,k B M O,k D S S,k E A G,k D T A,k D B J,k D D S,k D S K,k E E M]), ([P F I O,N J M Q,P M Q R,P I O Q,P B D F],[k A A B,k A A G,k A A K,k A A M,k A A S,k F Q O,k E S K,k B I I,k A J K,k E B B,k B F Q,k D L G,k E M M]),
  ([P J M S,P E J M,P B D F,P M S T,N D G L],[k A A A,k A A B,k A A K,k F R G,k D F S,k D L F,k A O I,k B Q E,k B I I,k A O G,k D S Q,k B I L,k B B S,k E A I]), ([P E J M,P I O Q,P A D F,P M Q R,P B D F,P F G O,P O R S,P M S T,N D G L,P K O Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F Q O,k F R G,k F T A,k B Q E,k D R I,k A B M,k B F O,k B Q F,k F S T,k D O J,k F E I,k F F I,k B Q I,k E J G,k B I G,k F J S,k D E B,k E J M,k B G K,k F S S]),
  ([N D F G,P M Q R,P O R S,P Q R T,N G K M,N K M S],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k B R O,k F D Q,k A O I,k B M I,k F D R,k A M T,k B R I,k B R J,k A F F,k A J K,k B D L,k B E K,k F J L,k B F O,k B Q F,k B I A,k A O G,k B I B,k A L L,k A F E,k B F Q,k A B M,k E K E,k E K S,k F S R,k B R A,k B R Q,k F T B,k A I G,k E J D,k E J R,k F S M,k B G L,k B E I,k B I E,k D G I,k D M D,k F K D,k D E O,k A B Q,k D B A,k D T G,k D T I,k D E L,k D T J,k B B S,k B G F,k E S F,k E B M,k E M G,k B J G,k D S K,k B J J,k D T E,k E R A,k E B R]), ([P F G O,P K O Q,P O R S,P D F G,P M Q R,P Q R T,P M O R,P M O Q,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A S,k F M I,k F Q O,k F R G,k A O I,k B Q E,k F J L,k B F O,k E F B,k B Q F,k A O G,k E F D,k A Q T,k E J R,k E K E,k E J D,k E J I,k A S I,k D M D,k F K D,k F K Q,k E B E,k E B G,k D J D,k D J G,k B G F,k E G A,k E M G,k E R A,k B M K]),
  ([N O Q R,N E J M,P O R S,P M Q R,P Q R T,N G O R,P D F G,P M O R,P M O Q,N L O Q,N G K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F M I,k F Q O,k F R G,k B O Q,k B R Q,k A O I,k B Q E,k A F D,k B M O,k F J L,k E F B,k B Q F,k F T E,k A O G,k D J L,k E F D,k A F B,k D S B,k A G B,k E J D,k B E E,k B M F,k D I G,k D S O,k B G D,k E K T,k E L G,k E L O,k D D F,k D G J,k F K E,k F K Q,k E B E,k E B G,k D J D,k D J G,k B G F,k E R D,k E M G,k B M K,k E R A,k E G B,k B B R,k D B F,k D T D,k B E O,k E G Q]), ([N E J M,P M Q R,N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F S O,k A O I,k B L B,k B Q E,k B S E,k B A R,k A M T,k B K S,k B R I,k B R J,k A J K,k B F O,k A L J,k B Q F,k F D R,k F L J,k A O G,k F L I,k B A Q,k F D O,k A G M,k B F Q,k F B K,k B M D,k A T R,k A M B,k D I G,k E J D,k B A F,k F S Q,k B G E,k D A J,k A G Q,k F D Q,k F T D,k A J E,k D J L,k F T F,k D M I,k D S E,k F L K,k E D K,k E J R,k E K B,k B M J,k A J S,k B G B,k E K D,k A J R,k F D M,k B G F,k B Q D,k D A K,k A K O,k B B R,k E J T,k A E L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N K O Q,N E J O,N J M T,N R S T,N I K R,P D F L,N F K O,N J M S,P B D I,N B M O,N G K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A S,k F R G,k F S O,k B O L,k B Q E,k B S E,k A F F,k B K K,k B Q G,k F J T,k F L I,k D M M,k D I G,k E D L,k B M D,k F F D,k E I K,k E L M,k B Q D,k B G B,k F D S]), ([N F G O,N J M S,P O R S,N L O Q,N J M Q,P Q R T,N J M T,N R S T,N I K R,P D F L,N G K O,P D E J,P E L Q,P M O R,P M Q R,P B J M,N A B D,N G O R,P F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F R G,k F S O,k A J O,k A J E,k B E E,k B Q E,k B M O,k D S J,k D G E,k D S O,k D I M,k A B G,k D D R,k E D J,k E D K,k F T I,k A E L,k F E I,k F L K,k B Q I,k B O Q,k F J S,k E J O]),
  ([P M Q R,N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k F S O,k F T G,k B Q E,k B S E,k B A R,k A M T,k B K S,k B L R,k B M O,k B R I,k B R J,k B F O,k A L J,k B R O,k F D R,k F L J,k D R I,k F D L,k F L I,k B A Q,k F D O,k A G M,k D O J,k A O F,k F B K,k B M D,k A T R,k A M B,k D I G,k A O A,k B A F,k F S Q,k B G E,k B S A,k D A J,k A G F,k A G Q,k F D Q,k F T D,k A J E,k D J L,k E F D,k A E S,k D A L,k D I M,k D I S,k D I T,k E B F,k D J K,k B B R,k A O M,k F F E,k E R F,k F T J,k E J M,k F J S,k B Q I,k F E I,k B R Q,k D M I,k F J T,k E D J,k E D K,k E L M,k A E L,k B G B,k E L K,k F D F,k A K R,k B Q D]), ([P F G O,P D E J,P K M Q,P O R S,P M O R,P I M Q,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A S,k F Q O,k F R G,k A O I,k B Q E,k B F O,k B Q F,k A O G,k D O O,k E J R,k F G M,k F K D,k E J I,k D J D,k D I K,k E M F,k B G F]),
  ([P E I K,P D E J,P M O R,P O R S,P Q S T,P I K O,N E J M,P K M Q],[k A A J,k A A O,k E K D,k A O S,k F K D,k E M F,k D J D]), ([P D F L,P I K O,N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F M I,k F R G,k F S O,k F T K,k A O I,k B Q E,k A O S,k B K S,k B M O,k B R J,k A F F,k A L J,k B R O,k B R K,k A O G,k F D L,k A G M,k A M O,k E F D,k B Q R,k B B F,k F J A,k D I G,k B R G,k F J B,k B B D,k D I R,k F B T,k D A J,k F D Q,k F G M,k F T L,k F T M,k A J S,k B E E,k B G F,k A J R,k D S O,k D I K,k D B T,k E J L,k E A S,k B G B,k A E L,k F D M,k E J K,k B Q D,k A K O]),
  ([P D F G,P I K O,P O R S,P Q S T,P M O R,P K M Q,P J M Q,N D F L],[k A A A,k A A B,k A A G,k A A J,k A O I,k B L B,k B Q E,k A O G,k D J L,k E F D,k B B R,k D I R,k D A K,k F T M,k B G F]), ([N D F G,P K M Q,P O R S,P M O R,P I M Q,P J M Q,N G O R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k F Q O,k F R G,k B I A,k A O I,k B M I,k B M O,k A J K,k B D L,k B Q F,k A O G,k B F Q,k A B M,k D Q O,k B I E,k D S S,k D F F,k B G L,k D E J,k F T L]),
  ([P I K O,N G K M,N R S T],[k A A K,k A A O,k A A R,k F M I,k F R G,k F S O,k F T K,k F T O,k A O S,k B M O,k B R J,k A L J,k B R O,k B R K,k A M O,k B Q R,k B B F,k F J A,k B R G,k F J B,k B B D,k F B T,k D A J,k F D Q,k F T Q,k F T R]), ([P A B D,P K M Q,P D E J],[k A A A,k A A B,k A A J,k A A O,k F R G,k A O I,k B L B,k D A O,k B Q F,k A O G,k D A K,k E M F,k B G F]),
  ([N G K M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k F M I,k F R G,k F S O,k F T K,k F T S,k B Q E,k B M O,k B R J,k A L J,k B Q F,k B R O,k B R K,k B K I,k B Q I,k A M O,k B A J,k B Q R,k B B F,k D I G,k B R G,k F J B,k F B T,k D A J,k F D Q,k F T R,k D J L,k E F D,k D I M,k D I R,k F T T,k F T L,k B B R,k A J S,k B E E,k A J R,k D S J,k D K A,k E G G,k E G I,k A K O,k B O Q,k B Q D,k F D M,k B D O,k B G B,k A B O,k E J Q,k E M E,k F K B,k D E L]), ([N J M O,N J Q S,N R S T,N G I R,N L O R,P E F L,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A R,k A A S,k F R G,k E J T,k A O I,k B Q E,k E K B,k A G E,k A K Q,k A O G,k D O L,k B Q D,k B K G,k F F O,k D I G,k A L T,k B G B]),
  ([P K M Q,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F Q O,k F R G,k G A A,k A O I,k B Q E,k B S F,k E R M,k A S T,k A T B,k B M O,k B F O,k B Q F,k F B F,k A O G,k A S A,k D O L,k D O M,k D Q J,k A Q A,k A Q J,k A L G,k B K G,k A R T,k B S T,k D Q A,k D Q E,k B E D,k B G Q,k D I G,k A L Q,k D S O,k D J L,k E F D,k B F T,k D B T,k D I R,k D J F,k F T T,k E M B,k E A S,k E O O,k E O S,k B B R,k D S J,k A J A,k D J D,k D A B,k A E L,k D K A,k F E O,k F F R,k B D Q,k D A J,k G A B,k F K D,k B Q Q,k D F A,k F F Q,k E I M,k F L A,k B Q D]), ([P B D I,P I M Q,P A B J,P D I M,P I M O],[k A A M,k A A O,k E E Q,k D K D,k E D G,k B T L,k A B I,k D D T]),
  ([N J Q S,P D F L,P D E J,P F L R,P I R S,P A F G,P I M O,N G I M,P M R S,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k B Q E,k F K E,k D G F,k D S O,k B Q R,k F F R,k E I M,k G A E,k A D J,k D S J,k E I I,k D A O,k E Q D]), ([N B D I,P D F L,P F L Q,N E J Q,P I M O,P E L M,P D E J,P B F K,P F K M,P A F G],[k A A G,k A A J,k A A M,k A A O,k D S J,k A D I,k D A M,k D A Q,k D A S,k E B A,k A E L,k E M I,k E L K,k B T L,k D G K,k E R E,k D T K,k E G R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P A B D,P D F L,P F L R,P M R S,P F L M,P B D I,P I M O,P D E J],[k A A A,k A A B,k A A J,k D B G,k B L B,k D A Q,k E I M,k D A K,k E Q R,k E F G]), ([N D I M,P D F L,P F L M,P M R S,P D E J,N F G K,N L M Q,P D M O,P F L R,N E J Q,N E K L,P B K M,P E K M,P E L M,N A B D,P F L Q,P D L M,P D K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F R G,k E I M,k E I A,k A F Q,k A F O,k A O I,k B J I,k B Q E,k A K F,k E R M,k A F F,k F J O,k E G T,k A F L,k A O G,k A F M,k A K E,k D M O,k D M R,k G A D,k A F R,k A L G,k B K G,k E I Q,k A F I,k F F L,k F G J,k F G O,k B D A,k B E D,k D I G,k D J B,k B M A,k B O K,k B T T,k A D Q,k D S O,k B F T,k D D J,k E L L,k E B G,k E B I,k B D K,k A E L,k E O I,k D D M,k E E E,k B T L,k D G K,k F G Q,k F K R,k E L A,k D E O,k D T M,k E Q R,k E F F]),
  ([P D F L,P F L R,N G I M,P M R S,P D E J,N F G K,N L M Q,P J M Q,N E K L,P E K M,P E L M,P F L Q,P I R S,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A K L,k E I D,k B Q Q,k E I R,k A O I,k B Q E,k A K F,k E R M,k B F L,k B J Q,k B O I,k A O G,k A K E,k A L G,k B E D,k B F B,k D S O,k G A F,k D B Q,k D J D,k B D F,k G A G,k G A I,k G A J,k D K E,k E D G,k G A E,k B T S,k B Q R,k D D L,k F K A]), ([P A B D,P I M O,N F G K,P F K M,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k F R G,k A O I,k B L B,k B Q E,k D A M,k D A O,k D A Q,k E R M,k B Q F,k A O G,k D A K,k A L G,k B I L,k B K G,k B G F,k D B F,k A G K,k A G S,k B E M,k E M I,k E Q O,k B T L,k F L B,k E R E,k B M A,k E G S,k E L L,k D T K,k D G K]),
  ([N E F L,P D F L],[k F Q O,k A E L,k A E M]), ([P F L R,N M O R,P M R S,N F G K,N L M Q,P E K M,P E L M,P I R S,N E J M,N L Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k F Q O,k A I G,k A I K,k A K S,k A O I,k B Q E,k E R M,k B O I,k B F M,k B G L,k A I E,k A O G,k E J A,k A L G,k B Q Q,k B G Q,k G A L,k D J L,k B B R,k G A K,k G A M,k E L D]),
  ([P F L Q,P I M O,P M O S,P D E J,P F K M,P O Q R,N F G K,N L M Q,N K M R,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k F M I,k F Q O,k A R D,k G A L,k A O I,k B Q E,k B S E,k D R Q,k A A F,k A K F,k E R M,k B B I,k D R T,k A A E,k F J K,k B F M,k A R B,k A O G,k A L B,k A K E,k B B G,k B L K,k B L O,k D A B,k F S O,k D F E,k D O K,k D O O,k A L G,k B R F,k A R L,k F L I,k B S S,k F G M,k F G Q,k B E D,k B G Q,k D E I,k D E K,k D S J,k D E Q,k D J L,k G A O,k D K E,k B D M,k B B R,k B D S,k E I A,k E L A,k F G O,k D E F,k F S A,k E F F,k D E O,k E Q O]), ([N M Q R,P K Q S,P D E J,N F G K,N E J O,P O Q R,N L M Q,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k A T J,k F S A,k A O I,k B Q E,k E R M,k B M A,k D J G,k A O G,k E Q K,k A L G,k B K G,k B F T,k D I G]),
  ([N E J S,N O S T,N F G K,P Q R T,P K Q S,P G K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k A O I,k B Q E,k E R M,k A O G,k A L G,k B K G,k D I G,k B F T,k E Q J,k E Q K,k F L T,k B M A]), ([N M O R,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k B L G,k G A A,k G A D,k A O I,k B Q E,k B S E,k B S F,k A A F,k A K F,k E R M,k A T F,k B L L,k B O I,k B F O,k A O G,k A S Q,k F K S,k B L Q,k A K E,k A T E,k D A B,k A I G,k D O K,k D O L,k D O M,k D O O,k E J A,k E J B,k A L G,k B K G,k A I K,k B G L,k B S T,k B Q Q,k B L T,k B E D,k D I G,k A I E,k D J F,k D S O,k B F T,k E O O,k B R E,k G A O,k B Q D,k F L A,k D D E,k F F K,k F F Q,k F J K,k E B G,k D J B,k D J D,k B D K,k E M D,k F L F,k F G L,k B T L,k B T O,k G A Q,k B B J,k A K J,k B Q A,k B O M,k G A R,k G A S,k D E O,k F I J,k F K Q,k F L L,k E L E,k B M A]),
  ([P O Q R,P M O Q,N E J M,N K M S,N F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F R G,k A O I,k B Q E,k E R M,k D S E,k F L K,k A O G,k B L S,k A L G,k B K G,k E K A,k D I G,k B F T]), ([P K Q R,P E F L,N J S T,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F R G,k F S O,k G A A,k G A D,k G A T,k B Q E,k B S E,k A K F,k B M O,k A G E,k F L I,k A K E,k A I I,k D F E,k D O M,k D O O,k E J A,k E J B,k A G J,k B G L,k B S T,k F G J,k D Q T,k D J F,k F B G,k A K K,k B A F,k B D T,k D A J,k A G I,k E O R,k F G M,k A K I,k B Q O,k G B A,k B O F,k B O Q,k D A G,k E J O,k F K M,k A S E]),
  ([P K O R,P I M Q,N I M O,P B D I,P D F L,N L O R,N K M Q,P O R S,N M Q T],[k F L E,k F L O,k D K F,k B O S,k E G K]), ([N M Q R,P K O Q,N E J M,N I M O,P B D I,P D F L,N R S T,N J S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k F Q O,k F R G,k G A A,k G A D,k G A T,k A O I,k B Q E,k B S D,k E R M,k A F F,k B F O,k A O G,k F K T,k D M R,k E F D,k E J A,k E J B,k A L G,k B K G,k D A J,k B Q R,k D I G,k F I K,k B F T,k G B D,k B L T,k E K A,k E M D,k F K D,k D J D]),
  ([P M Q R,N O Q R,N G I M,N J S T,P J M Q],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k F K Q,k B Q E,k B F O,k D A G,k D O O,k F B I,k F G O]), ([N O Q R,P B D I,N E J M,P D F L,N R S T,N J S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k F Q O,k F R G,k G A M,k G A A,k G A D,k G A T,k A O I,k B Q E,k B S D,k A K F,k E R M,k A F F,k B F O,k G B B,k A O G,k A K E,k D M R,k E J A,k E J B,k A L G,k B K G,k A F I,k B M A,k B E D,k D I G,k D S O,k B F T,k E L E,k G B F,k B Q R,k F K T,k F I K,k D A J,k F G M,k G B D,k G B E,k B L T,k B O L,k E K A,k E G J,k F K D,k D K F,k E E A,k D A A,k D D O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P O Q R,P M O R,N E J M,N K M S,N F G K],[k A A A,k A A B,k A A G,k A A M,k F Q O,k G B A,k B Q E,k B B I,k B F M,k B B G,k D O O,k E J A,k F G M,k B Q O]), ([P I M O,P M O Q,N R S T,P M O R],[k A A A,k A A B,k A A G,k A A M,k A A S,k F Q O,k A Q T,k G A D,k B Q E,k B S D,k B F O,k D O O,k F G M,k F G O,k D A J,k F K T]),
  ([P L O R,N G I M,N K M Q,N O Q R],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k B A G,k B Q E,k B S D,k B F O,k F B I,k F K T,k D O O,k F G O]), ([N B D I,P K O Q,P O R S,N F G K,P I M Q,N K M Q,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k F R G,k A O I,k A D I,k A D J,k E R M,k B Q F,k A O G,k A L G,k B E Q,k B E S,k B E D,k E F I,k A G L,k D S J,k D A O,k D A Q,k E M D,k E Q Q,k B L T,k F L E]),
  ([P K O Q,N J S T,N E J M,N R S T,P I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k F S O,k G A A,k G A D,k G A T,k A O I,k B L B,k B Q E,k E R M,k B M O,k B F O,k F L K,k A T A,k A O G,k A I I,k D O O,k D Q A,k E J B,k G B J,k A L G,k B K G,k B G L,k F G O,k G B K,k B G Q,k D I G,k D A J,k D J L,k B F T,k G B L,k G B E,k B B R,k D A K,k D A O,k D A Q,k B G G,k E M D,k E Q Q,k B L T,k F L E]), ([N J S T,P I M Q,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F S O,k G A A,k G A T,k G B M,k A O I,k B Q E,k B S E,k A K F,k E R M,k B M O,k B F O,k A O G,k A S R,k F L I,k A K E,k A I I,k D O O,k D Q A,k E J B,k A L G,k B A F,k B F R,k B G L,k G B I,k B E D,k B G Q,k D A J,k B O L,k D S O,k D E Q,k F G M,k E J S,k B D M,k A M A,k E J J,k F K D,k F K O,k E G J,k D I K,k D J D,k B R B,k E F S,k E O M,k E Q T,k D D M,k D A Q,k E E A,k D S J]),
  ([N K O Q,P I M Q,N K M Q,N E J S,P M O R,P O R S,N I M O,N E J M,N O Q R,N F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k F Q O,k E R B,k B O L,k A O I,k B Q E,k A K F,k E R M,k A O G,k A K E,k A L G,k B F R,k B E D,k B G Q,k E J J,k E J S,k D S O,k D E Q,k A I B,k E Q Q,k F K D,k B D M,k A I A,k D A A,k E G D,k D D O,k E D T]), ([P G K O,P K O Q,P M O R,P O R S,P D E J,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k F R G,k A O I,k B Q E,k E R M,k A O G,k A L G,k B K G,k D I G,k B F T,k E K A,k E M D,k F K D,k D J D]),
  ([P I M Q,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k F S O,k G A A,k G A D,k G A T,k G B O,k A O I,k B L B,k B Q E,k B S D,k E R M,k B M O,k B F O,k A Q B,k A O Q,k A O G,k A I I,k D O L,k E J B,k F G J,k F G O,k A L G,k B K G,k B G L,k A O L,k G B I,k B M A,k B A I,k B L M,k F K T,k B E D,k B G Q,k D I G,k D J G,k G B J,k D A J,k D S O,k D J L,k B F T,k G B Q,k E Q K,k G B R,k B L T,k E R A,k F L E,k D D G,k E Q Q,k F J M,k E B G,k B G G,k F M A,k D A K,k B O S,k B B R,k E G B]), ([N E J S,P I M S,N F G K,N K M S,P Q R T,N I M Q,P D E J,P F L O,P G O R,P O R S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F M I,k F Q O,k F R G,k A Q G,k A R F,k E Q L,k A O I,k B L B,k B Q E,k E R M,k E R D,k B F M,k A R O,k A O G,k D O O,k D Q I,k A L G,k B I L,k B K G,k A O M,k A M E,k B G Q,k D I G,k A I S,k F J Q,k D J L,k E F R,k G A T,k B B R,k F G M,k D A K,k D A R,k D B F,k B G F,k B G G,k B E M,k A G T,k E R K,k A I D,k F L R,k D A T,k B M A,k E G O]),
  ([P E J S,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F S O,k G A A,k G A T,k A O I,k B Q E,k E R M,k B M O,k B F O,k A O G,k A I I,k E J B,k A L G,k B G L,k G B I,k B E D,k B G Q,k D A Q,k D J G,k D J L,k D S J,k B B R,k G B G]), ([N A B D,N E J M,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A R,k A A S,k F Q O,k F R G,k F S O,k G A A,k G A T,k G B S,k G D A,k A O I,k B Q E,k B S E,k B S F,k E R M,k B F O,k A O G,k F L I,k E J A,k E J B,k A L G,k B K G,k B Q R,k F B I,k G B I,k B E D,k B G Q,k D I G,k E R D,k B A F,k B A L,k B O Q,k D A G,k D S J,k D S O,k D J L,k B F T,k A I O,k D A J,k A J F,k A Q T,k B B R,k E K J,k E F R,k G A M,k B R A,k E Q L,k E J K,k E J T,k F T F,k A S J,k D D D,k E M D,k A S K,k E B E,k D D M,k E F T,k E E B,k E Q S,k E Q T,k F L F,k E I O,k B Q D]),
  ([P G K O,P A B D,P M O R,P O R S,N E M O,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A S,k F Q O,k F R G,k A I M,k A O I,k B L B,k B Q E,k E R M,k B F O,k A O G,k D A K,k E K F,k A L G,k B I L,k B G F,k A L M,k D B F,k E K D,k B E M,k D G I,k E G E,k D T D]), ([N E J M,N R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F S O,k G A A,k G A T,k G B S,k G D A,k G D B,k A O I,k B S E,k E R M,k B M O,k B F O,k A O G,k F L I,k A I I,k E J A,k E J B,k A L G,k B G L,k B Q R,k F B I,k G B I,k B G Q,k E R D,k B A F,k B A L,k B O Q,k D A G,k D A J,k A J F,k G D D,k F T F,k F D I,k G B T]),
  ([N I K O,P A E J,P E J M,N K M S,P O R S,N B F I,N F J M,P F I K,N G I O,N K M Q],[k A A A,k A A B,k A A G,k A A M,k A A S,k F R G,k B Q E,k B S D,k A E B,k B Q G,k B Q I,k E R Q,k F L G,k A E D,k F L K,k F L E,k B F G,k B R A,k D F Q,k E S J,k E S K,k E S L,k B Q J,k B F E,k D A G,k F F I,k F L R,k D F S]), ([P A B D,P O R S,N G K O,N K M S,P E J M,N K M Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k A O I,k B M I,k B Q E,k D A L,k B I I,k A J K,k A L L,k B Q F,k A O G,k E F D,k B F Q,k B D L,k B E K,k A A T,k D B A,k D B B,k D B D,k D S Q,k B I E,k D B R,k G D F,k D Q S,k E K I,k E S B,k B R Q,k D F M,k D F T,k F L B,k E S M,k B Q J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D E J,P O Q R,N G K O,P J K O,P G K M,P D G K,N A B D,N L Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k E F K,k A O I,k B G L,k B M I,k B Q E,k A J K,k B F O,k A F K,k A O G,k A I J,k E F D,k B F Q,k D O J,k A F F,k B D L,k A F E,k B B S,k E A I,k A E A,k E D I,k E D M,k D L I,k D M I,k B S L,k D L B,k F L B,k B M T,k B Q J,k E E R,k E M O,k D D T,k B I E,k A B I,k D S M]), ([P O Q R,P O R S,N G K O,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A S,k F Q O,k F R G,k F S O,k G A A,k G A D,k G D E,k B Q E,k B S D,k B S E,k A A F,k B F O,k A L L,k F L K,k F L G,k F L I,k D O J,k D O O,k B J B,k B K T,k B M Q,k B Q G,k B A E,k B M D,k D I I,k F G I,k D A F,k A O D,k G D G,k B S A,k G D I,k D I Q,k D I S,k D I T,k B S L,k F F D,k F F E,k F J T,k D M I,k B R R,k F D T,k E D J,k F I A,k E L J,k E L M,k B E F,k B I B,k B G B,k D S J,k D J L,k F D J,k E D L,k B B R,k B Q D,k E I K]),
  ([P D E J,N A B D,P O R S,N O Q R,P K O Q,P I L O,P E J M,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k B Q E,k D I R,k D I S,k D J F,k B M O,k B F O,k D I M,k D O J,k E O O,k F E I,k F E J,k F F I,k B Q I,k B O Q,k A M E,k F J S,k E J M,k E J O,k B I A,k G A M,k D J L,k B B R]), ([N J M S,N D F G,N G I R,P E J M,P I O Q,P O R S,P M Q R,P K O Q],[k A A A,k A A B,k A A G,k A A S,k F Q O,k B Q E,k A F F,k B D L,k B E K,k B F O,k A F E,k D O J,k B S Q,k F F I,k F T B,k A M E,k B I A]),
  ([P O R S,N G K O,N R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k F Q O,k F R G,k F S O,k G A D,k G D E,k G D J,k A O I,k B Q E,k B S D,k A A F,k A M R,k B F O,k A L L,k B R Q,k A O G,k F L G,k D O J,k D O M,k A L Q,k B R A,k B I L,k B A E,k B S T,k D A F,k G D G,k G D K,k B G L,k E F D,k A F F,k B G Q,k A F E,k B B S,k E A I,k A D T,k D K R,k B M R,k B M S,k F L E,k B A A,k D L D,k D K T,k B S M,k B S O,k F E J,k E T E,k D L G,k D A G,k G D L,k E M K,k D L F,k B B B,k F L R,k B R T,k B M T,k D K S]), ([N G K O,N R S T],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k F R G,k F S O,k G A D,k G D E,k G D M,k B Q E,k B S D,k B S E,k B F O,k A L L,k D A J,k F L I,k D O J,k A L Q,k F K T,k B A F,k D R I,k F E J]),
  ([N O R S,N R S T],[k A A A,k A A B,k A A G,k A A M,k A A R,k A A S,k F Q O,k B T K,k D A J,k F S O,k G A D,k G D E,k B Q E,k B S D,k B S E,k B F O,k F K T,k F L I,k D O J,k D Q F,k D R I,k B A F,k A L Q,k F E J]), ([P D F G,P I O Q,P M Q R,N R S T,P J O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k G D E,k G D O,k G D Q,k A O I,k B Q E,k B S F,k D O A,k E R M,k B M O,k B F O,k D R I,k A O G,k D J L,k D M M,k E F D,k A L M,k A L G,k D A L,k D I M,k D I S,k D J A,k F E I,k B B R,k B E B,k F F G,k F F I,k E K G,k A B S,k F L F,k B E D,k A B R,k B Q D,k D S J,k D S O,k E I O,k A B F,k E E L,k D D S]),
  ([N D F G,P M O R,P O R S,P G K O,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A S,k F Q O,k A O I,k B I I,k E R M,k B D L,k B F O,k A O G,k A L G,k B G Q,k E K K,k E S A,k D G B,k D T B]), ([P M Q R,N O Q R,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A S,k F Q O,k B A K,k G D E,k G D O,k G D Q,k B Q E,k B F O,k D R G,k D O K,k G D S,k B S R,k E F D,k G D R,k D J A,k B R A,k E K F]),
  ([N O Q R,N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F Q O,k F R G,k G D E,k G D O,k G D T,k A O I,k B Q E,k B I I,k E R M,k B T L,k B F O,k A O G,k D O J,k A L G,k B I L,k B S M,k D I R,k E F D,k A F F,k B D L,k B E K,k B G Q,k A F E,k D E S,k E S A,k D F L,k D L A,k D S Q,k E A I,k B B S]), ([P B E J,P I K Q,P A D F,P O Q R,P J K O,P E J K,P E J M,P J M Q],[k A A A,k A A B,k A A G,k A A M,k A A S,k F Q O,k E D E,k E D I,k E E S,k A O I,k B M I,k A J K,k D L I,k D D T,k A O G,k B F Q,k A B I,k E M O,k D S M,k B I E]),
  ([N M Q R,N J O Q,P B D F,N D G L,P A D F,P O Q R,P J K O,P E J K,P E J M,N K M R],[k A A A,k A A B,k A A G,k A A K,k A A S,k F Q O,k F R G,k A T J,k A O I,k B M I,k B Q E,k B I I,k B F O,k B Q J,k A O G,k D O J,k B I L,k B S M,k G E B,k E A G,k E A I,k B I E,k B B S,k E S M,k D B D]), ([N B E J,P J M O,P E J M,N J M Q,N F J M,P B D F,N D G L],[k A A A,k A A B,k A A M,k A A O,k F R G,k B I J,k A O I,k B M I,k B Q E,k A O G,k E A G,k B I L,k B I E,k E A I,k E S J,k B B S,k B Q J,k D S Q,k F L B,k D F M]),
  ([N D F G,P E J M,P O Q R,P J K O,N K M R,P G K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k B S I,k A O I,k B M I,k B Q E,k B I I,k E R M,k A F F,k A J K,k B D L,k B E K,k B F O,k A O G,k A F E,k B F Q,k A B M,k D O J,k A L G,k B G Q,k E K G,k E K K,k D R J,k D R L,k B S L,k D E I,k D E R,k B G L,k G E D,k D R I,k G E E,k A D T,k D L B,k E B O,k D L G,k F L B,k B M T,k B Q J,k E E O,k E M L,k D D S,k B I E,k A B G,k D S M]), ([N R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k F S O,k G D E,k G D O,k G D Q,k G E A,k A O I,k B Q E,k B S D,k B S E,k A A F,k E R M,k A J K,k B F O,k D R S,k A O G,k F L G,k F L I,k D O J,k D O O,k B M Q,k B Q G,k A L G,k B K G,k B A E,k B M D,k B M M,k F G I,k D I G,k D A F,k A T D,k B F T,k G E F,k D J L,k E F D,k A E S,k D A L,k D I Q,k D I R,k D I S,k D I T,k D J J,k B B R,k B S L,k B S M,k F F F,k F J T,k G A M,k D G M,k D M I,k A J G,k D T R,k E D J,k E M J,k E L K,k E L M,k A K S,k B Q B,k B E A,k B Q D,k F I B,k F D K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N B D F,N J M Q,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k G E G,k A O I,k B Q E,k B S F,k E R M,k B E K,k B F O,k B Q F,k A A E,k F Q E,k A O G,k D M M,k D M O,k E F D,k A L G,k B K G,k B S M,k B S R,k D A L,k D I T,k D I G,k D G O,k D M J,k D O I,k D J A,k B B R,k F G S,k F I B,k F I D,k F K G,k B F T,k E E J,k E I G,k E K F,k F M B,k F M D,k E O G,k E O J,k A M J,k A L Q,k B R A,k B M E,k B Q J,k A M K,k F E J,k F G T,k E O K,k B E G,k B O Q,k A E Q,k D S J,k D S O,k A E O,k E E K,k E A E,k B B S,k E G G,k F E I,k B R Q,k F L S,k E D F,k B J F]), ([P D E J,N D F G,N G I S,N B M Q,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A S,k F Q O,k G E G,k B Q E,k D I T,k E E J,k B F O,k F K G,k D O J,k E O G,k F I D,k B I D,k A M K]),
  ([P B E J,N B M Q,P E J K],[k A A K,k A A M,k A A O,k G E G,k E E O,k B M O,k B M T,k D K Q,k F M D]), ([N J M Q,P E J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E I,k A O I,k B M I,k B Q E,k A J K,k B F O,k B Q F,k F J R,k F Q E,k A O G,k D J L,k B F Q,k D O J,k B S M,k D M J,k D R M,k E M J,k A M G,k A M F,k B I B,k D Q M,k A M I,k G E J,k B G L,k G E K,k E A G,k B I E,k D Q R,k E M L,k F M D,k B Q J]),
  ([N B E J,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k G E G,k G E L,k A O I,k B M I,k B Q E,k B F F,k B I I,k A J K,k B Q F,k A I Q,k D I R,k A O G,k E A J,k B F Q,k D R K,k E F D,k B I L,k B D D,k A F F,k B E K,k E A I,k D B S,k A F E,k E A G,k B B S,k B I E,k D B E,k D S Q,k D Q O,k E T G,k D F R,k F O E]), ([P E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F Q O,k F R G,k G E G,k G E L,k G E M,k A O I,k B M I,k B Q E,k B M O,k A J K,k D I R,k D L E,k E D Q,k E E F,k A O G,k B F Q,k B G L,k E F D,k D L J,k D K L,k B D L,k F L Q,k B O A,k B Q L,k E F A,k E Q A,k D E A,k B I E,k A B K,k D S M]),
  ([N J Q R,N K R S,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k E R M,k B M O,k B D L,k B F O,k B Q F,k A O G,k A I I,k A B M,k D O L,k A L G,k B G L,k F E L,k B G Q,k A T O,k E J B,k A O B,k B R L,k A O E,k B I D,k E O D,k E O G,k F K J,k D E M]), ([P J Q R,N D F G,P K M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k A O I,k E R M,k A S T,k B D L,k A E J,k B F O,k B Q F,k D G L,k D R K,k F J R,k A O G,k A B M,k F J A,k E M F,k A L G,k B G F,k B F T,k E A B,k E M D,k E M T,k A M S,k B I D,k B G R,k F E F,k E L Q]),
  ([N E J Q,N D F G,N M Q T,N J Q R],[k A A G,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k A J B,k G E Q,k B F O,k B Q F,k F J F,k E O G,k E O O,k A Q E,k B I D,k A M D,k F E F,k B G S,k E L T]), ([N D F G,N M Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k E R M,k B M O,k B D L,k B F O,k B Q F,k A O G,k A I I,k A B M,k D O L,k A L G,k B G L,k B G Q,k E J B,k B R K,k F J A,k G E R,k G E Q,k G E S,k D E M,k F I E,k F K I,k F E E,k E O B,k B I D]),
  ([P K R S,P E F L,N L O R,N M Q T,N J Q T,N K M S],[k A A A,k A A B,k A A G,k A A O,k A A S,k G E G,k G E O,k A T Q,k B Q E,k A G E,k F L M,k F K J,k D O L,k E J A,k F I F,k B Q Q,k A S J,k F M F,k E J T,k B O R]), ([N J M R,P E F L,N M Q T,N J Q R,P I M Q,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k G E Q,k A O I,k B Q E,k E R M,k A G E,k B Q L,k B L J,k D M S,k E F B,k A O G,k E O E,k F J O,k A G B,k A L G,k B G F,k F B O,k D I G,k D I K,k B F T,k E M S,k B M B,k E I T,k B R J,k A R A,k F M F,k E J K,k B O R]),
  ([P E J Q,N M Q T,N J Q R,P I M Q,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k E R M,k B M O,k B E K,k B F O,k B Q F,k A A E,k A O G,k A I I,k D M O,k D M Q,k D M S,k E F D,k B T L,k A L G,k B K G,k B E B,k B S R,k F E L,k D A O,k D J D,k D J E,k A Q S,k D I G,k A D A,k D J A,k B B R,k F F M,k D O A,k B F T,k A B T,k G A M,k A L Q,k F E O,k G F A,k G F B,k F K J,k B Q T,k B R L,k E J B,k B E D,k B M B,k D S J,k D S O,k E O F,k A B J,k F K K,k D E A,k B O R,k B T Q,k E E T,k F E Q,k E G K]), ([N K R S,N M Q T,N B D F,N J Q R,P I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E Q,k G F D,k A O I,k B L B,k B Q E,k B S G,k E R M,k B F O,k B Q L,k F J R,k E F B,k A O G,k D M Q,k A S S,k E L R,k E O L,k A G B,k A L G,k B M E,k F B R,k B G F,k D I G,k E O K,k D A K,k D I K,k B F T,k A E Q,k B B R,k E O J,k A E L,k B M B,k E I T,k B R J,k F E Q,k F M F,k E J K,k B O R]),
  ([N M Q T,N J Q R,P I M Q,N B D F],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A R,k F M I,k F R G,k G E G,k G F D,k G F E,k A O I,k A D E,k A K F,k B Q F,k B G O,k F J F,k F L Q,k A O G,k A K E,k A Q E,k F B M,k E M F,k F T T,k B E R,k B G F,k B B R,k E M A,k D I K,k G A M,k B O I,k A R A,k F M F,k E J K,k B O R]), ([N O R S,N D I M,P D F L,N J Q R],[k A A A,k A A B,k A A G,k A A O,k A A R,k A A S,k B Q E,k B T Q,k A F F,k D M Q,k E F M,k F E Q,k A M A,k E G K,k A L Q,k B O R,k F E O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N A B D,P D F L,P D F K,N J Q R,P G K M,N B J M,P I M Q,P M Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A R I,k A O I,k B Q E,k E R M,k A F F,k B F O,k B Q F,k A A E,k F Q E,k A O O,k A O G,k E F D,k E J B,k F J A,k B T L,k F J M,k A S L,k A L G,k B K G,k D J E,k B E D,k D I G,k D S J,k B F T,k D K G,k E O J,k G F G,k B M B,k F L E,k B L T,k E K A,k E M D,k D S F,k F L S,k B J L,k F J J]), ([P A B D,P M Q T,P I M Q,N I M R],[k A A A,k A A B,k A A G,k A A J,k A R E,k B L B,k B Q E,k G E T,k D A K,k E F D,k B G J,k D A R,k E R J]),
  ([N J Q R,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A O I,k B Q E,k A K F,k E R M,k B M O,k B F O,k B Q F,k D S G,k F Q E,k A O G,k A K E,k A I I,k D O L,k E J A,k G E T,k A L G,k B K G,k B F A,k B G L,k B Q R,k D E Q,k D J L,k D I G,k A D K,k F J M,k B D M,k G F F,k B F T,k B B A,k D K J,k F I G,k F J A,k F J D,k D J E,k B R K,k E O J,k E F Q,k B E D,k B M B,k D S O,k A T Q,k D D I,k F J O,k G F J,k B B R,k G F I]), ([N K O Q,P K R S,N D I M,P D F K],[k A A M,k A A O,k F M I,k G E G,k F L S,k A A E,k B O L,k B T L,k E G J,k F J J]),
  ([P K R S,P D F L,N K M Q,N M Q S,N E J Q,N D I M,P D F K,P G K M,N B J M,N A B D],[k A A A,k A A B,k A A J,k A A M,k A A S,k F M I,k F R G,k G E G,k B J R,k G F L,k B Q E,k B S D,k B S F,k B A R,k A F F,k F J F,k A F O,k F L D,k F K T,k E F O,k B K K,k F B L,k B M E,k D I G,k E I L,k B F T,k B B S,k E M D,k E B K,k B L T,k E G F,k F L E,k B O R]), ([N A B D,P F L M,P D F K,N E J Q,N B J Q,P G K M,N B J M,P I M Q,P M Q T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k A R I,k B B O,k B B R,k F G R,k A O I,k B Q E,k E R M,k B F O,k B Q F,k D S A,k F J R,k A A E,k F Q E,k A R G,k E F B,k E F J,k A R Q,k A O G,k E J B,k E L R,k F J A,k B T L,k F J M,k A G B,k D I O,k A L G,k F B R,k B L M,k B O K,k D I G,k A I E,k B E D,k E B G,k B F T,k D S J,k B D K,k D K G,k G F M,k B M B,k E O A,k D E G,k E F F,k E M I,k E G J,k E G K,k B O L,k B O R,k E M D,k F L E,k A O D]),
  ([P M Q T,N E J Q,N B J Q,N B J M,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A S,k F M I,k F Q O,k F R G,k G E O,k G E T,k B L B,k B Q E,k A A F,k A K F,k E R M,k B F O,k B Q F,k D E Q,k D J L,k E F D,k A K E,k B Q M,k E J A,k F J A,k B D M,k F J G,k B Q R,k B O K,k B R K,k B O O,k G F O,k D A K,k D A R,k E F F,k E R J]), ([P A B D,N M Q T,N M Q R,N A J M,N A J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k G E G,k G E T,k A O I,k B Q E,k D T D,k E A A,k E R M,k A F D,k A O G,k E F D,k A F B,k A L G,k D A R,k F T T,k D B F,k E R L,k B R K,k F L Q,k B E M,k E F L,k E I J,k B M B]),
  ([P G K M,N M Q T,N E J Q,N B J Q,N M Q R,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k G E G,k G E O,k G E T,k A O I,k B Q E,k A A F,k E R M,k B M O,k B F O,k F J R,k A A E,k B L I,k E F B,k A O G,k D J L,k B S K,k E J A,k E J B,k E L R,k B T L,k A R S,k G F K,k A G B,k A L G,k B B Q,k B B R,k A I L,k B Q R,k A M G,k F B R,k D S D,k D G L,k D I G,k B E D,k A I E,k A M F,k B M A,k B F T,k D S J,k B G E,k E M B,k E E A,k A G O,k B O K,k F L Q,k E D S,k B M B,k B D K,k E O A,k E A B,k E F F,k E M I,k B J L,k E G K,k F M F,k B O R]), ([P J M Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k G E G,k G F K,k A O I,k B Q E,k A A F,k B F O,k D S G,k F J R,k D G L,k D M G,k D O G,k D R K,k B S K,k G E T,k A D D,k A E I,k A G A,k E L R,k D J L,k G F Q,k A F T,k F B R,k G F R,k A F R,k B B R,k G F S,k B D A,k B R J,k B R K,k F M F,k E E D,k B O R,k E G M]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A R,k A A S,k F M I,k F Q O,k F R G,k G E G,k G E O,k G F T,k A O I,k B L B,k B Q E,k B S E,k A J K,k B F O,k B Q F,k F J R,k A A E,k A I R,k B G M,k B L I,k A O G,k D S I,k B F Q,k E J A,k E L B,k B T L,k E L R,k D S A,k B K G,k B M D,k E J D,k A S I,k A M G,k F B I,k D I G,k E L F,k A M F,k B O Q,k A E Q,k B I B,k E J T,k D J L,k A E L,k B B R,k D A K,k D A R,k B G F,k E L I,k E R I,k B M L,k F M D])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N G L O,N B D F] := by by_contra hne; exact p12 ⟨(by cases hv : fn 5 9 11 <;> first | rfl | exact absurd ⟨N G L O, by simp, hv⟩ hne), (by cases hv : fn 1 2 4 <;> first | rfl | exact absurd ⟨N B D F, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N G L O] := ⟨N G L O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 9 11 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [P F G L] := ⟨P F G L, List.Mem.head _, p14⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3.main
