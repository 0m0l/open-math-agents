import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3

namespace OMA.P_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3_H1

private inductive Arg
  | const (b : Bool)
  | wire (neg : Bool) (idx : ℕ)
  deriving DecidableEq

private def Arg.xor (a : Arg) (b : Bool) : Arg :=
  match a with
  | .const c => .const (c ^^ b)
  | .wire neg idx => .wire (neg ^^ b) idx

private def Arg.eval (w : List Bool) : Arg → Bool
  | .const b => b
  | .wire neg idx => (w[idx]?.getD false) ^^ neg

private def Arg.lt (bound : ℕ) : Arg → Prop
  | .const _ => True
  | .wire _ idx => idx < bound

private def Arg.uses (k : ℕ) : Arg → Prop
  | .const _ => False
  | .wire _ idx => idx = k

private def Arg.isConst : Arg → Prop
  | .const _ => True
  | .wire _ _ => False

private def Arg.subst (a : Arg) (target : ℕ) (repl : Arg) : Arg :=
  match a with
  | .const b => .const b
  | .wire neg idx => if idx = target then repl.xor neg else .wire neg idx

private def Arg.shiftDown (cut : ℕ) : Arg → Arg
  | .const b => .const b
  | .wire neg idx => if cut < idx then .wire neg (idx - 1) else .wire neg idx

private structure GGate where
  op : Bool → Bool → Bool
  a : Arg
  b : Arg

private structure GCircuit where
  gates : List GGate
  out : Arg

private def gstep (w : List Bool) (g : GGate) : List Bool :=
  w ++ [g.op (g.a.eval w) (g.b.eval w)]

private def gevals (gs : List GGate) (x : List Bool) : List Bool :=
  gs.foldl gstep x

private def GCircuit.eval (gc : GCircuit) (x : List Bool) : Bool :=
  gc.out.eval (gevals gc.gates x)

private def GValid (L : ℕ) (gc : GCircuit) : Prop :=
  gc.out.lt (L + gc.gates.length) ∧
  ∀ i (hi : i < gc.gates.length),
    (gc.gates[i]).a.lt (L + i) ∧ (gc.gates[i]).b.lt (L + i)

private lemma arg_xor_eval (w : List Bool) (a : Arg) (b : Bool) :
    (a.xor b).eval w = (a.eval w ^^ b) := by
  cases a with
  | const c => rfl
  | wire neg idx =>
    simp only [Arg.xor, Arg.eval]
    cases w[idx]?.getD false <;> cases neg <;> cases b <;> rfl

private lemma arg_xor_lt {bound : ℕ} {a : Arg} (ha : a.lt bound) (b : Bool) :
    (a.xor b).lt bound := by
  cases a with
  | const _ => trivial
  | wire _ _ => exact ha

private lemma arg_subst_const_lt {bound : ℕ} {a : Arg} (ha : a.lt bound) (k : ℕ) (c : Bool) :
    (a.subst k (.const c)).lt bound := by
  cases a with
  | const _ => trivial
  | wire neg idx =>
    simp only [Arg.subst]
    split_ifs
    · trivial
    · exact ha

private lemma arg_subst_const_isConst {a : Arg} {k : ℕ} (ha : a.uses k) (c : Bool) :
    (a.subst k (.const c)).isConst := by
  cases a with
  | const _ => cases ha
  | wire neg idx =>
    have heq : idx = k := ha
    simp [Arg.subst, Arg.xor, Arg.isConst, heq]

private lemma arg_shiftDown_isConst {a : Arg} (ha : a.isConst) (cut : ℕ) :
    (a.shiftDown cut).isConst := by
  cases a with
  | const _ => trivial
  | wire _ _ => cases ha

private lemma arg_subst_shift_lt {target bound : ℕ} {repl a : Arg}
    (ht : target < bound) (hrepl : repl.lt target) (ha : a.lt bound) :
    ((a.subst target repl).shiftDown target).lt (bound - 1) := by
  cases a with
  | const _ => trivial
  | wire neg idx =>
    simp only [Arg.subst]
    split_ifs with hEq
    · cases repl with
      | const _ => trivial
      | wire rn ri =>
        simp only [Arg.xor, Arg.shiftDown]
        have hlt : ri < target := hrepl
        have hnot : ¬ target < ri := by omega
        rw [if_neg hnot]
        change ri < bound - 1
        omega
    · simp only [Arg.shiftDown]
      have hidx : idx < bound := ha
      split_ifs with hgt
      · change idx - 1 < bound - 1
        omega
      · change idx < bound - 1
        omega

private lemma arg_eval_congr {a : Arg} {bound : ℕ} (ha : a.lt bound)
    {w₁ w₂ : List Bool} (h : ∀ t < bound, w₁[t]? = w₂[t]?) :
    a.eval w₁ = a.eval w₂ := by
  cases a with
  | const _ => rfl
  | wire neg idx =>
    simp only [Arg.eval, h idx ha]

private lemma arg_eval_congr_off_bad {a : Arg} {bad : ℕ → Prop}
    (hnb : ∀ t, bad t → ¬ a.uses t)
    {w₁ w₂ : List Bool} (h : ∀ t, ¬ bad t → w₁[t]? = w₂[t]?) :
    a.eval w₁ = a.eval w₂ := by
  cases a with
  | const _ => rfl
  | wire neg idx =>
    have hni : ¬ bad idx := fun hb => hnb idx hb rfl
    simp only [Arg.eval, h idx hni]

private lemma gstep_length (w : List Bool) (g : GGate) :
    (gstep w g).length = w.length + 1 := by
  simp [gstep]

private lemma gevals_nil (x : List Bool) : gevals [] x = x := rfl

private lemma gevals_append (gs₁ gs₂ : List GGate) (x : List Bool) :
    gevals (gs₁ ++ gs₂) x = gevals gs₂ (gevals gs₁ x) :=
  List.foldl_append

private lemma gevals_length (gs : List GGate) (x : List Bool) :
    (gevals gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [gevals]
  | cons g gs ih =>
    simp only [gevals, List.foldl_cons, List.length_cons]
    change (gevals gs (gstep x g)).length = x.length + (gs.length + 1)
    rw [ih (gstep x g), gstep_length]
    omega

private lemma gstep_getElem?_lt (w : List Bool) (g : GGate) {t : ℕ} (ht : t < w.length) :
    (gstep w g)[t]? = w[t]? :=
  List.getElem?_append_left ht

private lemma gstep_getElem?_self (w : List Bool) (g : GGate) :
    (gstep w g)[w.length]? = some (g.op (g.a.eval w) (g.b.eval w)) := by
  unfold gstep
  rw [List.getElem?_append_right (le_refl _)]
  simp

private lemma gevals_getElem?_lt (gs : List GGate) (x : List Bool) {t : ℕ} (ht : t < x.length) :
    (gevals gs x)[t]? = x[t]? := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [gevals, List.foldl_cons]
    change (gevals gs (gstep x g))[t]? = x[t]?
    rw [ih (gstep x g) (by rw [gstep_length]; omega), gstep_getElem?_lt x g ht]

private lemma gevals_agree_off_bad (bad : ℕ → Prop) (gs : List GGate)
    (w₁ w₂ : List Bool) (hlen : w₁.length = w₂.length)
    (hagree : ∀ t, ¬ bad t → w₁[t]? = w₂[t]?)
    (hgates : ∀ j (hj : j < gs.length),
      bad (w₁.length + j) ∨
      (∀ t, bad t → ¬ (gs[j]).a.uses t ∧ ¬ (gs[j]).b.uses t)) :
    ∀ t, ¬ bad t → (gevals gs w₁)[t]? = (gevals gs w₂)[t]? := by
  induction gs generalizing w₁ w₂ with
  | nil => exact hagree
  | cons g gs ih =>
    simp only [gevals, List.foldl_cons]
    have h0 := hgates 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hstep_agree : ∀ t, ¬ bad t → (gstep w₁ g)[t]? = (gstep w₂ g)[t]? := by
      intro t ht
      by_cases hlt : t < w₁.length
      · rw [gstep_getElem?_lt w₁ g hlt, gstep_getElem?_lt w₂ g (by omega)]
        exact hagree t ht
      · by_cases heq : t = w₁.length
        · subst heq
          rcases h0 with hbad | hno
          · exact absurd hbad ht
          · have ha : g.a.eval w₁ = g.a.eval w₂ :=
              arg_eval_congr_off_bad (fun u hu => (hno u hu).1) hagree
            have hb : g.b.eval w₁ = g.b.eval w₂ :=
              arg_eval_congr_off_bad (fun u hu => (hno u hu).2) hagree
            rw [gstep_getElem?_self, hlen, gstep_getElem?_self, ha, hb]
        · have hge1 : (gstep w₁ g).length ≤ t := by rw [gstep_length]; omega
          have hge2 : (gstep w₂ g).length ≤ t := by rw [gstep_length]; omega
          rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
    apply ih (gstep w₁ g) (gstep w₂ g) (by simp [gstep_length, hlen]) hstep_agree
    intro j hj
    have hspec := hgates (j + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at hspec
    have heq : (gstep w₁ g).length + j = w₁.length + (j + 1) := by rw [gstep_length]; omega
    rwa [heq]

private def toGGates : ℕ → List ((Bool → Bool → Bool) × ℕ × ℕ) → List GGate
  | _, [] => []
  | base, g :: gs =>
    { op := g.1
      a := if g.2.1 < base then .wire false g.2.1 else .const false
      b := if g.2.2 < base then .wire false g.2.2 else .const false } ::
    toGGates (base + 1) gs

private lemma toGGates_length (base : ℕ) (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    (toGGates base gs).length = gs.length := by
  induction gs generalizing base with
  | nil => rfl
  | cons g gs ih => simp [toGGates, ih]

private lemma toGGates_valid (base : ℕ) (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) :
    ∀ i (hi : i < (toGGates base gs).length),
      ((toGGates base gs)[i]).a.lt (base + i) ∧ ((toGGates base gs)[i]).b.lt (base + i) := by
  induction gs generalizing base with
  | nil =>
    intro i hi
    simp [toGGates] at hi
  | cons g gs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [toGGates, List.getElem_cons_zero, Nat.add_zero]
      constructor
      · split_ifs with h
        · exact h
        · trivial
      · split_ifs with h
        · exact h
        · trivial
    | succ i =>
      simp only [toGGates, List.getElem_cons_succ]
      have hi' : i < (toGGates (base + 1) gs).length := by
        simp [toGGates] at hi; omega
      have hspec := ih (base + 1) i hi'
      have heq : base + 1 + i = base + (i + 1) := by omega
      rwa [heq] at hspec

private lemma toGGates_eval (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (w : List Bool) :
    gevals (toGGates w.length gs) w =
      gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [toGGates, gevals, List.foldl_cons]
    have harg_eq : ∀ idx : ℕ,
        (if idx < w.length then Arg.wire false idx else Arg.const false).eval w =
          w[idx]?.getD false := by
      intro idx
      split_ifs with h
      · simp [Arg.eval]
      · have hge : w.length ≤ idx := Nat.le_of_not_lt h
        simp [Arg.eval, List.getElem?_eq_none hge]
    have hstep : gstep w (GGate.mk g.1
        (if g.2.1 < w.length then .wire false g.2.1 else .const false)
        (if g.2.2 < w.length then .wire false g.2.2 else .const false)) =
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)] := by
      unfold gstep
      dsimp only
      rw [harg_eq g.2.1, harg_eq g.2.2]
    rw [hstep]
    set w' := w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]
    have hw' : w'.length = w.length + 1 := by simp [w']
    rw [← hw']
    exact ih w'

private def toGCircuit (L : ℕ) (d : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ) : GCircuit :=
  { gates := toGGates L d.1
    out := if d.2 < L + d.1.length then .wire false d.2 else .const false }

private lemma toGCircuit_length (L : ℕ) (d : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ) :
    (toGCircuit L d).gates.length = d.1.length :=
  toGGates_length L d.1

private lemma toGCircuit_valid (L : ℕ) (d : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ) :
    GValid L (toGCircuit L d) := by
  constructor
  · simp only [toGCircuit, toGGates_length]
    split_ifs with h
    · exact h
    · trivial
  · exact toGGates_valid L d.1

private lemma toGCircuit_eval (L : ℕ) (d : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ)
    (x : List Bool) (hx : x.length = L) :
    (toGCircuit L d).eval x =
      (d.1.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[d.2]?.getD false := by
  simp only [GCircuit.eval, toGCircuit]
  rw [← hx, toGGates_eval]
  set w := d.1.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
  have hw_len : w.length = x.length + d.1.length := by
    simp only [w]
    rw [← toGGates_eval d.1 x, gevals_length, toGGates_length]
  split_ifs with h
  · simp [Arg.eval]
  · have hge : w.length ≤ d.2 := by omega
    simp [Arg.eval, List.getElem?_eq_none hge]

private def eraseGate (L : ℕ) (gc : GCircuit) (i : ℕ) (repl : Arg) : GCircuit :=
  let pre := gc.gates.take i
  let suf := (gc.gates.drop (i + 1)).map fun g =>
    { g with
      a := (g.a.subst (L + i) repl).shiftDown (L + i)
      b := (g.b.subst (L + i) repl).shiftDown (L + i) }
  { gates := pre ++ suf
    out := (gc.out.subst (L + i) repl).shiftDown (L + i) }

private lemma eraseGate_length (L : ℕ) (gc : GCircuit) {i : ℕ} (hi : i < gc.gates.length)
    (repl : Arg) :
    (eraseGate L gc i repl).gates.length = gc.gates.length - 1 := by
  simp only [eraseGate, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

private lemma eraseGate_getElem_lt (L : ℕ) (gc : GCircuit) {i j : ℕ}
    (hji : j < i) (hi : i < gc.gates.length) (repl : Arg) :
    (eraseGate L gc i repl).gates[j]'(by rw [eraseGate_length L gc hi]; omega) =
      gc.gates[j]'(by omega) := by
  simp only [eraseGate]
  have htake_len : (gc.gates.take i).length = i := by simp [List.length_take]; omega
  rw [List.getElem_append_left (by omega), List.getElem_take]

private lemma eraseGate_getElem_ge (L : ℕ) (gc : GCircuit) {i j : ℕ}
    (hij : i ≤ j) (hj : j + 1 < gc.gates.length) (repl : Arg) :
    (eraseGate L gc i repl).gates[j]'(by rw [eraseGate_length L gc (by omega)]; omega) =
      let g := gc.gates[j + 1]'hj
      { g with
        a := (g.a.subst (L + i) repl).shiftDown (L + i)
        b := (g.b.subst (L + i) repl).shiftDown (L + i) } := by
  simp only [eraseGate]
  have htake_len : (gc.gates.take i).length = i := by simp [List.length_take]; omega
  rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_drop]
  have hidx : i + 1 + (j - (gc.gates.take i).length) = j + 1 := by omega
  simp only [hidx]

private lemma eraseGate_valid (L : ℕ) (gc : GCircuit) (hvalid : GValid L gc)
    {i : ℕ} (hi : i < gc.gates.length) {repl : Arg} (hrepl : repl.lt (L + i)) :
    GValid L (eraseGate L gc i repl) := by
  constructor
  · rw [eraseGate_length L gc hi repl]
    have hlt := arg_subst_shift_lt (bound := L + gc.gates.length) (by omega) hrepl hvalid.1
    have heq : L + gc.gates.length - 1 = L + (gc.gates.length - 1) := by omega
    simpa [eraseGate, heq] using hlt
  · intro j hj
    have hj_len : j < gc.gates.length - 1 := by
      rwa [eraseGate_length L gc hi repl] at hj
    by_cases hji : j < i
    · rw [eraseGate_getElem_lt L gc hji hi repl]
      exact hvalid.2 j (by omega)
    · rw [eraseGate_getElem_ge L gc (by omega) (by omega) repl]
      dsimp only
      have hspec := hvalid.2 (j + 1) (by omega)
      have ha : ((gc.gates[j + 1]'(by omega)).a).lt (L + j + 1) := by
        simpa [Nat.add_assoc] using hspec.1
      have hb : ((gc.gates[j + 1]'(by omega)).b).lt (L + j + 1) := by
        simpa [Nat.add_assoc] using hspec.2
      constructor
      · simpa using arg_subst_shift_lt (bound := L + j + 1) (by omega) hrepl ha
      · simpa using arg_subst_shift_lt (bound := L + j + 1) (by omega) hrepl hb

private def WireRel (cut : ℕ) (val : Bool) (wOld wNew : List Bool) : Prop :=
  wOld.length = wNew.length + 1 ∧
  cut ≤ wNew.length ∧
  (∀ t < cut, wOld[t]? = wNew[t]?) ∧
  wOld[cut]? = some val ∧
  (∀ t, cut < t → wOld[t]? = wNew[t - 1]?)

private lemma wireRel_eval {cut : ℕ} {val : Bool} {repl : Arg} {wOld wNew : List Bool}
    (hrel : WireRel cut val wOld wNew)
    (hrepl_lt : repl.lt cut) (hrepl_val : repl.eval wNew = val)
    (a : Arg) :
    ((a.subst cut repl).shiftDown cut).eval wNew = a.eval wOld := by
  cases a with
  | const b => rfl
  | wire neg idx =>
    simp only [Arg.subst]
    split_ifs with hEq
    · subst hEq
      have hno_shift : (repl.xor neg).shiftDown idx = repl.xor neg := by
        cases repl with
        | const _ => rfl
        | wire rn ri =>
          simp only [Arg.xor, Arg.shiftDown]
          have hlt : ri < idx := hrepl_lt
          rw [if_neg (by omega)]
      rw [hno_shift, arg_xor_eval, hrepl_val]
      simp [Arg.eval, hrel.2.2.2.1]
    · simp only [Arg.shiftDown]
      split_ifs with hgt
      · simp only [Arg.eval, hrel.2.2.2.2 idx hgt]
      · have hlt : idx < cut := by omega
        simp only [Arg.eval, hrel.2.2.1 idx hlt]

private lemma wireRel_step {cut : ℕ} {val : Bool} {repl : Arg} {wOld wNew : List Bool}
    (hrel : WireRel cut val wOld wNew)
    (hrepl_lt : repl.lt cut) (hrepl_val : repl.eval wNew = val)
    (g : GGate) :
    let g' : GGate :=
      { g with
        a := (g.a.subst cut repl).shiftDown cut
        b := (g.b.subst cut repl).shiftDown cut }
    WireRel cut val (gstep wOld g) (gstep wNew g') ∧ repl.eval (gstep wNew g') = val := by
  dsimp only
  have ⟨hrel_len, hrel_cut, _, _, _⟩ := hrel
  set g' : GGate :=
    { g with
      a := (g.a.subst cut repl).shiftDown cut
      b := (g.b.subst cut repl).shiftDown cut }
  have ha : g'.a.eval wNew = g.a.eval wOld := wireRel_eval hrel hrepl_lt hrepl_val g.a
  have hb : g'.b.eval wNew = g.b.eval wOld := wireRel_eval hrel hrepl_lt hrepl_val g.b
  have hbit : g'.op (g'.a.eval wNew) (g'.b.eval wNew) = g.op (g.a.eval wOld) (g.b.eval wOld) := by
    simp only [g', ha, hb]
  have hlenOld : (gstep wOld g).length = wOld.length + 1 := gstep_length wOld g
  have hlenNew : (gstep wNew g').length = wNew.length + 1 := gstep_length wNew g'
  have hrepl_next : repl.eval (gstep wNew g') = val := by
    rw [← hrepl_val]
    apply arg_eval_congr hrepl_lt
    intro t ht
    exact gstep_getElem?_lt wNew g' (by omega)
  refine ⟨⟨by omega, by omega, ?_, ?_, ?_⟩, hrepl_next⟩
  · intro t ht
    rw [gstep_getElem?_lt wOld g (by omega), gstep_getElem?_lt wNew g' (by omega)]
    exact hrel.2.2.1 t ht
  · rw [gstep_getElem?_lt wOld g (by omega)]
    exact hrel.2.2.2.1
  · intro t ht
    by_cases hlt : t < wOld.length
    · rw [gstep_getElem?_lt wOld g hlt, gstep_getElem?_lt wNew g' (by omega)]
      exact hrel.2.2.2.2 t ht
    · by_cases heq : t = wOld.length
      · subst heq
        have ht1 : wOld.length - 1 = wNew.length := by omega
        rw [ht1, gstep_getElem?_self, gstep_getElem?_self, hbit]
      · have hgeOld : (gstep wOld g).length ≤ t := by omega
        have hgeNew : (gstep wNew g').length ≤ t - 1 := by omega
        rw [List.getElem?_eq_none hgeOld, List.getElem?_eq_none hgeNew]

private lemma wireRel_fold {cut : ℕ} {val : Bool} {repl : Arg} (gs : List GGate)
    (wOld wNew : List Bool)
    (hrel : WireRel cut val wOld wNew)
    (hrepl_lt : repl.lt cut) (hrepl_val : repl.eval wNew = val) :
    let gs' := gs.map fun g =>
      { g with
        a := (g.a.subst cut repl).shiftDown cut
        b := (g.b.subst cut repl).shiftDown cut }
    WireRel cut val (gevals gs wOld) (gevals gs' wNew) ∧
      repl.eval (gevals gs' wNew) = val := by
  induction gs generalizing wOld wNew with
  | nil => exact ⟨hrel, hrepl_val⟩
  | cons g gs ih =>
    dsimp only
    simp only [List.map_cons, gevals, List.foldl_cons]
    obtain ⟨hrel', hval'⟩ := wireRel_step hrel hrepl_lt hrepl_val g
    exact ih (gstep wOld g) (gstep wNew _) hrel' hval'

private lemma eraseGate_eval (L : ℕ) (gc : GCircuit)
    {i : ℕ} (hi : i < gc.gates.length) {repl : Arg} (hrepl : repl.lt (L + i))
    (x : List Bool) (hx : x.length = L)
    (hagree : repl.eval (gevals (gc.gates.take i) x) =
      (gc.gates[i]).op ((gc.gates[i]).a.eval (gevals (gc.gates.take i) x))
                       ((gc.gates[i]).b.eval (gevals (gc.gates.take i) x))) :
    (eraseGate L gc i repl).eval x = gc.eval x := by
  have hsplit : gc.gates = gc.gates.take i ++ [gc.gates[i]] ++ gc.gates.drop (i + 1) := by
    have h1 : gc.gates.take i ++ gc.gates.drop i = gc.gates := List.take_append_drop i gc.gates
    have h2 : gc.gates.drop i = gc.gates[i] :: gc.gates.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [List.append_assoc, List.singleton_append, ← h2, h1]
  set wPre := gevals (gc.gates.take i) x
  have hwPre_len : wPre.length = L + i := by
    simp only [wPre, gevals_length, hx, List.length_take]
    omega
  set val := repl.eval wPre
  set wOld0 := gstep wPre gc.gates[i]
  have hrel0 : WireRel (L + i) val wOld0 wPre := by
    refine ⟨by simp [wOld0, gstep_length], by omega, ?_, ?_, ?_⟩
    · intro t ht
      exact gstep_getElem?_lt wPre gc.gates[i] (by omega)
    · rw [← hwPre_len]
      simp only [wOld0, gstep_getElem?_self, val, hagree]
    · intro t ht
      have hge1 : wOld0.length ≤ t := by simp [wOld0, gstep_length]; omega
      have hge2 : wPre.length ≤ t - 1 := by omega
      rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  obtain ⟨hrelF, hvalF⟩ := wireRel_fold (gc.gates.drop (i + 1)) wOld0 wPre hrel0 hrepl rfl
  simp only [GCircuit.eval, eraseGate]
  rw [gevals_append]
  have hgc : gevals gc.gates x = gevals (gc.gates.drop (i + 1)) wOld0 := by
    conv_lhs => rw [hsplit]
    rw [gevals_append, gevals_append]
    rfl
  rw [hgc]
  exact wireRel_eval hrelF hrepl hvalF gc.out

private def unaryRep (h : Bool → Bool) (arg : Arg) : Arg :=
  if h true = h false then .const (h false) else arg.xor (h false)

private lemma unaryRep_lt {bound : ℕ} (h : Bool → Bool) {arg : Arg} (ha : arg.lt bound) :
    (unaryRep h arg).lt bound := by
  unfold unaryRep
  split_ifs
  · trivial
  · exact arg_xor_lt ha _

private lemma unaryRep_eval (h : Bool → Bool) (arg : Arg) (w : List Bool) :
    (unaryRep h arg).eval w = h (arg.eval w) := by
  unfold unaryRep
  split_ifs with heq
  · cases hval : arg.eval w
    · rfl
    · exact heq.symm
  · rw [arg_xor_eval]
    cases hval : arg.eval w <;> cases hf : h false <;> cases ht : h true <;> simp_all

private lemma erase_of_hasConst (L : ℕ) (gc : GCircuit) (hvalid : GValid L gc)
    {i : ℕ} (hi : i < gc.gates.length)
    (hconst : (gc.gates[i]).a.isConst ∨ (gc.gates[i]).b.isConst) :
    ∃ (gc' : GCircuit) (hlen : gc'.gates.length = gc.gates.length - 1), GValid L gc' ∧
      (∀ j (hj : j < i), gc'.gates[j]'(by omega) = gc.gates[j]'(by omega)) ∧
      ∀ x : List Bool, x.length = L → gc'.eval x = gc.eval x := by
  set g := gc.gates[i]
  have hgv := hvalid.2 i hi
  rcases hconst with ha | hb
  · cases hga : g.a with
    | wire _ _ => rw [hga] at ha; cases ha
    | const c =>
      let repl := unaryRep (fun b => g.op c b) g.b
      have hrepl_lt : repl.lt (L + i) := unaryRep_lt _ hgv.2
      refine ⟨eraseGate L gc i repl, eraseGate_length L gc hi repl,
        eraseGate_valid L gc hvalid hi hrepl_lt, ?_, ?_⟩
      · intro j hj
        exact eraseGate_getElem_lt L gc hj hi repl
      · intro x hx
        apply eraseGate_eval L gc hi hrepl_lt x hx
        change (unaryRep (fun b => g.op c b) g.b).eval _ = g.op (g.a.eval _) (g.b.eval _)
        rw [unaryRep_eval, hga]
        rfl
  · cases hgb : g.b with
    | wire _ _ => rw [hgb] at hb; cases hb
    | const c =>
      let repl := unaryRep (fun a => g.op a c) g.a
      have hrepl_lt : repl.lt (L + i) := unaryRep_lt _ hgv.1
      refine ⟨eraseGate L gc i repl, eraseGate_length L gc hi repl,
        eraseGate_valid L gc hvalid hi hrepl_lt, ?_, ?_⟩
      · intro j hj
        exact eraseGate_getElem_lt L gc hj hi repl
      · intro x hx
        apply eraseGate_eval L gc hi hrepl_lt x hx
        change (unaryRep (fun a => g.op a c) g.a).eval _ = g.op (g.a.eval _) (g.b.eval _)
        rw [unaryRep_eval, hgb]
        rfl

private def substInput (gc : GCircuit) (k : ℕ) (c : Bool) : GCircuit :=
  { gates := gc.gates.map fun g =>
      { g with a := g.a.subst k (.const c), b := g.b.subst k (.const c) }
    out := gc.out.subst k (.const c) }

private lemma substInput_length (gc : GCircuit) (k : ℕ) (c : Bool) :
    (substInput gc k c).gates.length = gc.gates.length := by
  simp [substInput]

private lemma substInput_valid (L : ℕ) (gc : GCircuit) (hvalid : GValid L gc) (k : ℕ) (c : Bool) :
    GValid L (substInput gc k c) := by
  constructor
  · rw [substInput_length]
    exact arg_subst_const_lt hvalid.1 k c
  · intro i hi
    have hi' : i < gc.gates.length := by simpa [substInput] using hi
    simp only [substInput, List.getElem_map]
    exact ⟨arg_subst_const_lt (hvalid.2 i hi').1 k c, arg_subst_const_lt (hvalid.2 i hi').2 k c⟩

private lemma substInput_eval (L : ℕ) (gc : GCircuit) (k : ℕ) (hk : k < L) (c : Bool)
    (x : List Bool) (hx : x.length = L) (hxk : x[k]? = some c) :
    (substInput gc k c).eval x = gc.eval x := by
  have harg : ∀ (w : List Bool) (a : Arg), w[k]? = some c →
      (a.subst k (.const c)).eval w = a.eval w := by
    intro w a hwk
    cases a with
    | const _ => rfl
    | wire neg idx =>
      simp only [Arg.subst]
      split_ifs with hEq
      · subst hEq
        simp [Arg.xor, Arg.eval, hwk]
      · rfl
  have hgevals : ∀ (gs : List GGate) (w : List Bool), k < w.length → w[k]? = some c →
      gevals (gs.map fun g =>
        { g with a := g.a.subst k (.const c), b := g.b.subst k (.const c) }) w =
      gevals gs w := by
    intro gs
    induction gs with
    | nil => intro _ _ _; rfl
    | cons g gs ih =>
      intro w hkw hwk
      simp only [List.map_cons, gevals, List.foldl_cons]
      have hstep : gstep w { g with a := g.a.subst k (.const c), b := g.b.subst k (.const c) } =
          gstep w g := by
        unfold gstep
        rw [harg w g.a hwk, harg w g.b hwk]
      rw [hstep]
      exact ih (gstep w g) (by rw [gstep_length]; omega) (by rw [gstep_getElem?_lt w g hkw, hwk])
  simp only [GCircuit.eval, substInput]
  rw [hgevals gc.gates x (by omega) hxk]
  apply harg
  rw [gevals_getElem?_lt gc.gates x (by omega), hxk]

private lemma exists_const_fix_left (op : Bool → Bool → Bool) (hdep : ∃ b, op true b ≠ op false b) :
    ∃ (f : Bool → Bool) (c : Bool), ∀ b : Bool, op (f b) b = c := by
  revert op hdep
  decide

private lemma exists_const_fix_right (op : Bool → Bool → Bool) (hdep : ∃ a, op a true ≠ op a false) :
    ∃ (f : Bool → Bool) (c : Bool), ∀ a : Bool, op a (f a) = c := by
  revert op hdep
  decide

private def HasSelectors (L : ℕ) (S : Finset (Fin L)) (gc : GCircuit) : Prop :=
  ∀ k ∈ S, ∃ sel : Fin L → Bool,
    ∀ y : Fin L → Bool, (∀ t : Fin L, t ∉ S → y t = sel t) →
      gc.eval (List.ofFn y) = y k

private lemma gate_elim :
    ∀ (N : ℕ) (L : ℕ) (S : Finset (Fin L)) (gc : GCircuit),
      GValid L gc → gc.gates.length = N → HasSelectors L S gc →
      2 * S.card ≤ N + 2 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro L S gc hvalid hlen hsel
    by_cases hcard : S.card ≤ 1
    · omega
    have hS2 : 2 ≤ S.card := by omega
    -- Step 1: Check for any degenerate gate (const arg, dummy input, or identical wires)
    by_cases hdeg : ∃ (i : ℕ) (hi : i < gc.gates.length),
        let g := gc.gates[i]
        g.a.isConst ∨ g.b.isConst ∨
        (∀ b, g.op true b = g.op false b) ∨
        (∀ a, g.op a true = g.op a false) ∨
        (∃ n₁ n₂ u, g.a = .wire n₁ u ∧ g.b = .wire n₂ u)
    · obtain ⟨i, hi, hgi⟩ := hdeg
      set g := gc.gates[i]
      have hgv := hvalid.2 i hi
      have hrepl_ex : ∃ repl : Arg, repl.lt (L + i) ∧
          ∀ w : List Bool, repl.eval w = g.op (g.a.eval w) (g.b.eval w) := by
        rcases hgi with ha | hb | higa | higb | ⟨n₁, n₂, u, hga, hgb⟩
        · cases hga : g.a with
          | wire _ _ => rw [hga] at ha; cases ha
          | const c =>
            refine ⟨unaryRep (fun b => g.op c b) g.b, unaryRep_lt _ hgv.2, fun w => ?_⟩
            rw [unaryRep_eval]
            rfl
        · cases hgb : g.b with
          | wire _ _ => rw [hgb] at hb; cases hb
          | const c =>
            refine ⟨unaryRep (fun a => g.op a c) g.a, unaryRep_lt _ hgv.1, fun w => ?_⟩
            rw [unaryRep_eval]
            rfl
        · refine ⟨unaryRep (fun b => g.op false b) g.b, unaryRep_lt _ hgv.2, fun w => ?_⟩
          rw [unaryRep_eval]
          cases g.a.eval w
          · rfl
          · exact (higa _).symm
        · refine ⟨unaryRep (fun a => g.op a false) g.a, unaryRep_lt _ hgv.1, fun w => ?_⟩
          rw [unaryRep_eval]
          cases g.b.eval w
          · rfl
          · exact (higb _).symm
        · have hu : u < L + i := by
            have := hgv.1
            rw [hga] at this
            exact this
          refine ⟨unaryRep (fun v => g.op (v ^^ n₁) (v ^^ n₂)) (.wire false u),
            unaryRep_lt _ hu, fun w => ?_⟩
          rw [unaryRep_eval]
          simp [hga, hgb, Arg.eval]
      obtain ⟨repl, hrepl_lt, hrepl_ev⟩ := hrepl_ex
      set gc' := eraseGate L gc i repl
      have hvalid' : GValid L gc' := eraseGate_valid L gc hvalid hi hrepl_lt
      have hlen' : gc'.gates.length = N - 1 := by
        rw [eraseGate_length L gc hi repl, hlen]
      have hsel' : HasSelectors L S gc' := by
        intro k hk
        obtain ⟨sel, hsel_k⟩ := hsel k hk
        refine ⟨sel, fun y hy => ?_⟩
        rw [eraseGate_eval L gc hi hrepl_lt (List.ofFn y) List.length_ofFn (hrepl_ev _)]
        exact hsel_k y hy
      have hbound := ih (N - 1) (by omega) L S gc' hvalid' hlen' hsel'
      omega
    -- Now gc is completely reduced!
    push Not at hdeg
    -- Every active wire k in S is not gc.out (since |S| >= 2)
    have hnot_out_S : ∀ k ∈ S, ¬ gc.out.uses k.val := by
      intro k hk hout
      have hne_ex : ∃ k' ∈ S, k' ≠ k := by
        have hpos : 0 < (S.erase k).card := by
          rw [Finset.card_erase_of_mem hk]; omega
        obtain ⟨k', hk'⟩ := Finset.card_pos.mp hpos
        exact ⟨k', Finset.mem_of_mem_erase hk', Finset.ne_of_mem_erase hk'⟩
      obtain ⟨k', hk', hne⟩ := hne_ex
      obtain ⟨sel, hsel_k'⟩ := hsel k' hk'
      let y0 : Fin L → Bool := Function.update sel k' false
      let y1 : Fin L → Bool := Function.update sel k' true
      have hy0_out : ∀ t : Fin L, t ∉ S → y0 t = sel t := by
        intro t ht
        have htk : t ≠ k' := fun h => ht (h ▸ hk')
        simp [y0, htk]
      have hy1_out : ∀ t : Fin L, t ∉ S → y1 t = sel t := by
        intro t ht
        have htk : t ≠ k' := fun h => ht (h ▸ hk')
        simp [y1, htk]
      have hev0 : gc.eval (List.ofFn y0) = false := by
        simpa [y0] using hsel_k' y0 hy0_out
      have hev1 : gc.eval (List.ofFn y1) = true := by
        simpa [y1] using hsel_k' y1 hy1_out
      cases hgout : gc.out with
      | const _ => rw [hgout] at hout; cases hout
      | wire neg idx =>
        have hidx : idx = k.val := by rw [hgout] at hout; exact hout
        subst hidx
        have hsame : gc.eval (List.ofFn y0) = gc.eval (List.ofFn y1) := by
          simp only [GCircuit.eval, hgout, Arg.eval]
          rw [gevals_getElem?_lt gc.gates (List.ofFn y0) (by simp),
              gevals_getElem?_lt gc.gates (List.ofFn y1) (by simp)]
          rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)]
          simp only [List.getElem_ofFn, y0, y1, Function.update_of_ne hne.symm]
        rw [hev0, hev1] at hsame
        cases hsame
    -- Every active wire k in S must be used by some gate
    have hused_S : ∀ k ∈ S, ∃ (i : ℕ) (hi : i < gc.gates.length),
        (gc.gates[i]).a.uses k.val ∨ (gc.gates[i]).b.uses k.val := by
      intro k hk
      by_contra hnone
      push Not at hnone
      obtain ⟨sel, hsel_k⟩ := hsel k hk
      let y0 : Fin L → Bool := Function.update sel k false
      let y1 : Fin L → Bool := Function.update sel k true
      have hy0_out : ∀ t : Fin L, t ∉ S → y0 t = sel t := by
        intro t ht
        have htk : t ≠ k := fun h => ht (h ▸ hk)
        simp [y0, htk]
      have hy1_out : ∀ t : Fin L, t ∉ S → y1 t = sel t := by
        intro t ht
        have htk : t ≠ k := fun h => ht (h ▸ hk)
        simp [y1, htk]
      have hev0 : gc.eval (List.ofFn y0) = false := by
        simpa [y0] using hsel_k y0 hy0_out
      have hev1 : gc.eval (List.ofFn y1) = true := by
        simpa [y1] using hsel_k y1 hy1_out
      have hbad : ∀ t, t ≠ k.val → (gevals gc.gates (List.ofFn y0))[t]? =
          (gevals gc.gates (List.ofFn y1))[t]? := by
        apply gevals_agree_off_bad (fun t => t = k.val) gc.gates (List.ofFn y0) (List.ofFn y1)
          (by simp)
        · intro t ht
          by_cases hlt : t < L
          · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
            simp only [List.getElem_ofFn]
            have hne : (⟨t, hlt⟩ : Fin L) ≠ k := fun h => ht (congrArg Fin.val h)
            simp [y0, y1, hne]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        · intro j hj
          right
          intro t ht
          subst ht
          exact hnone j hj
      have hsame : gc.eval (List.ofFn y0) = gc.eval (List.ofFn y1) :=
        arg_eval_congr_off_bad (fun t ht => by subst ht; exact hnot_out_S k hk) hbad
      rw [hev0, hev1] at hsame
      cases hsame
    -- Helper: if ANY k in S has fanout >= 2, eliminate 2 gates and finish by IH
    have hfanout2 : ∀ k ∈ S, ∀ (i₀ i₁ : ℕ) (hi₀ : i₀ < gc.gates.length) (hi₁ : i₁ < gc.gates.length),
        i₀ < i₁ →
        ((gc.gates[i₀]).a.uses k.val ∨ (gc.gates[i₀]).b.uses k.val) →
        ((gc.gates[i₁]).a.uses k.val ∨ (gc.gates[i₁]).b.uses k.val) →
        2 * S.card ≤ N + 2 := by
      intro k hk i₀ i₁ hi₀ hi₁ hlt hu₀ hu₁
      set gc1 := substInput gc k.val false
      have hv1 : GValid L gc1 := substInput_valid L gc hvalid k.val false
      have hlen1 : gc1.gates.length = gc.gates.length := substInput_length gc k.val false
      have hc1 : (gc1.gates[i₁]'(by omega)).a.isConst ∨ (gc1.gates[i₁]'(by omega)).b.isConst := by
        simp only [gc1, substInput, List.getElem_map]
        rcases hu₁ with h | h
        · exact Or.inl (arg_subst_const_isConst h false)
        · exact Or.inr (arg_subst_const_isConst h false)
      have hc0 : (gc1.gates[i₀]'(by omega)).a.isConst ∨ (gc1.gates[i₀]'(by omega)).b.isConst := by
        simp only [gc1, substInput, List.getElem_map]
        rcases hu₀ with h | h
        · exact Or.inl (arg_subst_const_isConst h false)
        · exact Or.inr (arg_subst_const_isConst h false)
      obtain ⟨gc2, hlen2, hv2, hpre2, hev2⟩ := erase_of_hasConst L gc1 hv1 (by omega) hc1
      have hc0' : (gc2.gates[i₀]'(by omega)).a.isConst ∨ (gc2.gates[i₀]'(by omega)).b.isConst := by
        rw [hpre2 i₀ hlt]
        exact hc0
      obtain ⟨gc3, hlen3, hv3, _, hev3⟩ := erase_of_hasConst L gc2 hv2 (by omega) hc0'
      have hlen3' : gc3.gates.length = N - 2 := by omega
      have hsel3 : HasSelectors L (S.erase k) gc3 := by
        intro k' hk'
        have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
        have hk'S : k' ∈ S := Finset.mem_of_mem_erase hk'
        obtain ⟨sel, hsel_k'⟩ := hsel k' hk'S
        refine ⟨Function.update sel k false, fun y hy => ?_⟩
        have hyk : y k = false := by
          have := hy k (Finset.notMem_erase k S)
          simpa using this
        have hy_out : ∀ t : Fin L, t ∉ S → y t = sel t := by
          intro t ht
          have htk : t ≠ k := fun h => ht (h ▸ hk)
          have htne : t ∉ S.erase k := fun h => ht (Finset.mem_of_mem_erase h)
          simpa [htk] using hy t htne
        have hxk : (List.ofFn y)[k.val]? = some false := by
          rw [List.getElem?_eq_getElem (by simp)]
          simp only [List.getElem_ofFn, hyk]
        rw [hev3 (List.ofFn y) List.length_ofFn, hev2 (List.ofFn y) List.length_ofFn,
            substInput_eval L gc k.val k.isLt false (List.ofFn y) List.length_ofFn hxk]
        exact hsel_k' y hy_out
      have hbound := ih (N - 2) (by omega) L (S.erase k) gc3 hv3 hlen3' hsel3
      have hcard_er : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
      omega
    -- Pick the minimum gate index i₀ that uses at least one wire in S
    have hex_act : ∃ i : ℕ, ∃ (hi : i < gc.gates.length),
        ∃ k ∈ S, (gc.gates[i]).a.uses k.val ∨ (gc.gates[i]).b.uses k.val := by
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨i, hi, hu⟩ := hused_S k0 hk0
      exact ⟨i, hi, k0, hk0, hu⟩
    classical
    let P_act : ℕ → Prop := fun i =>
      ∃ (hi : i < gc.gates.length),
        ∃ k ∈ S, (gc.gates[i]).a.uses k.val ∨ (gc.gates[i]).b.uses k.val
    let i₀ : ℕ := Nat.find hex_act
    have hi₀_spec : P_act i₀ := Nat.find_spec hex_act
    have hi₀_min : ∀ j < i₀, ¬ P_act j := fun j hj => Nat.find_min hex_act hj
    obtain ⟨hi₀, k, hk, huk⟩ := hi₀_spec
    -- If k is also used by any other gate j ≠ i₀ (necessarily j > i₀), apply hfanout2!
    by_cases hfo_k : ∃ (i₁ : ℕ) (hi₁ : i₁ < gc.gates.length), i₁ ≠ i₀ ∧
        ((gc.gates[i₁]).a.uses k.val ∨ (gc.gates[i₁]).b.uses k.val)
    · obtain ⟨i₁, hi₁, hne, hu₁⟩ := hfo_k
      have hlt : i₀ < i₁ := by
        by_contra hle
        have hlt' : i₁ < i₀ := by omega
        exact hi₀_min i₁ hlt' ⟨hi₁, k, hk, hu₁⟩
      exact hfanout2 k hk i₀ i₁ hi₀ hi₁ hlt huk hu₁
    push Not at hfo_k
    -- Gate i₀ is non-degenerate, so both a and b are distinct wires
    set g₀ := gc.gates[i₀]
    have hga_nc : ¬ g₀.a.isConst := fun h => hdeg i₀ hi₀ (Or.inl h)
    have hgb_nc : ¬ g₀.b.isConst := fun h => hdeg i₀ hi₀ (Or.inr (Or.inl h))
    have hdep_a : ¬ ∀ b, g₀.op true b = g₀.op false b :=
      fun h => hdeg i₀ hi₀ (Or.inr (Or.inr (Or.inl h)))
    have hdep_b : ¬ ∀ a, g₀.op a true = g₀.op a false :=
      fun h => hdeg i₀ hi₀ (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hdiff : ¬ ∃ n₁ n₂ u, g₀.a = .wire n₁ u ∧ g₀.b = .wire n₂ u :=
      fun h => hdeg i₀ hi₀ (Or.inr (Or.inr (Or.inr (Or.inr h))))
    cases hga : g₀.a with
    | const _ => rw [hga] at hga_nc; exact (hga_nc trivial).elim
    | wire n₁ u₁ =>
      cases hgb : g₀.b with
      | const _ => rw [hgb] at hgb_nc; exact (hgb_nc trivial).elim
      | wire n₂ u₂ =>
        have hu_ne : u₁ ≠ u₂ := fun h => by
          subst h
          exact hdiff ⟨n₁, n₂, u₁, hga, hgb⟩
        have hgv₀ := hvalid.2 i₀ hi₀
        have hu₁_lt : u₁ < L + i₀ := by have := hgv₀.1; rw [hga] at this; exact this
        have hu₂_lt : u₂ < L + i₀ := by have := hgv₀.2; rw [hgb] at this; exact this
        -- Identify which of u₁, u₂ is k.val and let v be the other wire
        have hkv : (u₁ = k.val ∧ u₂ ≠ k.val) ∨ (u₂ = k.val ∧ u₁ ≠ k.val) := by
          rcases huk with h | h
          · rw [hga] at h; change u₁ = k.val at h; exact Or.inl ⟨h, by omega⟩
          · rw [hgb] at h; change u₂ = k.val at h; exact Or.inr ⟨h, by omega⟩
        -- Define the other wire v
        let v : ℕ := if u₁ = k.val then u₂ else u₁
        have hv_lt : v < L + i₀ := by
          dsimp only [v]; split_ifs <;> omega
        have hv_ne_k : v ≠ k.val := by
          dsimp only [v]; rcases hkv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1]; exact h2
          · rw [if_neg h2]; exact h2
        -- Check whether v is also an active wire in S
        by_cases hvS : ∃ k₂ ∈ S, v = k₂.val
        · obtain ⟨k₂, hk₂, hvk₂⟩ := hvS
          have hk₂_ne : k₂ ≠ k := fun h => hv_ne_k (by rw [hvk₂, h])
          have huk₂ : (gc.gates[i₀]).a.uses k₂.val ∨ (gc.gates[i₀]).b.uses k₂.val := by
            rcases hkv with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have hv_eq : v = u₂ := by simp [v, h1]
              exact Or.inr (by change g₀.b.uses k₂.val; rw [hgb]; change u₂ = k₂.val; omega)
            · have hv_eq : v = u₁ := by simp [v, h2]
              exact Or.inl (by change g₀.a.uses k₂.val; rw [hga]; change u₁ = k₂.val; omega)
          -- If k₂ has fanout >= 2, apply hfanout2 to k₂!
          by_cases hfo_k₂ : ∃ (i₁ : ℕ) (hi₁ : i₁ < gc.gates.length), i₁ ≠ i₀ ∧
              ((gc.gates[i₁]).a.uses k₂.val ∨ (gc.gates[i₁]).b.uses k₂.val)
          · obtain ⟨i₁, hi₁, hne, hu₁⟩ := hfo_k₂
            have hlt : i₀ < i₁ := by
              by_contra hle
              have hlt' : i₁ < i₀ := by omega
              exact hi₀_min i₁ hlt' ⟨hi₁, k₂, hk₂, hu₁⟩
            exact hfanout2 k₂ hk₂ i₀ i₁ hi₀ hi₁ hlt huk₂ hu₁
          -- Otherwise BOTH k and k₂ have fanout 1 (only used at i₀) -> contradiction!
          push Not at hfo_k₂
          exfalso
          -- Find a₀ : Bool such that flipping k₂ flips g₀'s output when k = a₀
          have hflip_ex : ∃ a₀ : Bool,
              let evalG := fun (bk bk₂ : Bool) =>
                if u₁ = k.val then g₀.op (bk ^^ n₁) (bk₂ ^^ n₂)
                else g₀.op (bk₂ ^^ n₁) (bk ^^ n₂)
              evalG a₀ true ≠ evalG a₀ false := by
            rcases hkv with ⟨h1, _⟩ | ⟨h1, h2⟩
            · simp only [if_pos h1]
              obtain ⟨a, ha⟩ : ∃ a, g₀.op a true ≠ g₀.op a false := by
                by_contra h; push Not at h; exact hdep_b h
              refine ⟨a ^^ n₁, ?_⟩
              have hax : ((a ^^ n₁) ^^ n₁) = a := by cases a <;> cases n₁ <;> rfl
              rw [hax]
              cases n₂
              · simpa using ha
              · simpa using ha.symm
            · simp only [if_neg h2]
              obtain ⟨b, hb⟩ : ∃ b, g₀.op true b ≠ g₀.op false b := by
                by_contra h; push Not at h; exact hdep_a h
              refine ⟨b ^^ n₂, ?_⟩
              have hbx : ((b ^^ n₂) ^^ n₂) = b := by cases b <;> cases n₂ <;> rfl
              rw [hbx]
              cases n₁
              · simpa using hb
              · simpa using hb.symm
          obtain ⟨a₀, ha₀⟩ := hflip_ex
          obtain ⟨sel, hsel_k⟩ := hsel k hk
          let mkY : Bool → Bool → (Fin L → Bool) := fun bk bk₂ =>
            Function.update (Function.update sel k bk) k₂ bk₂
          have hmkY_eval : ∀ bk bk₂, gc.eval (List.ofFn (mkY bk bk₂)) = bk := by
            intro bk bk₂
            have hout : ∀ t : Fin L, t ∉ S → mkY bk bk₂ t = sel t := by
              intro t ht
              have h1 : t ≠ k := fun h => ht (h ▸ hk)
              have h2 : t ≠ k₂ := fun h => ht (h ▸ hk₂)
              simp [mkY, h1, h2]
            have hspec := hsel_k (mkY bk bk₂) hout
            simpa [mkY, hk₂_ne.symm] using hspec
          have hg₀_val : ∀ bk bk₂,
              let wPre := gevals (gc.gates.take i₀) (List.ofFn (mkY bk bk₂))
              g₀.op (g₀.a.eval wPre) (g₀.b.eval wPre) =
                if u₁ = k.val then g₀.op (bk ^^ n₁) (bk₂ ^^ n₂)
                else g₀.op (bk₂ ^^ n₁) (bk ^^ n₂) := by
            intro bk bk₂
            dsimp only
            set wPre := gevals (gc.gates.take i₀) (List.ofFn (mkY bk bk₂))
            have hwk : wPre[k.val]?.getD false = bk := by
              simp only [wPre]
              rw [gevals_getElem?_lt _ _ (by simp), List.getElem?_eq_getElem (by simp)]
              simp [mkY, hk₂_ne.symm]
            have hwk₂ : wPre[k₂.val]?.getD false = bk₂ := by
              simp only [wPre]
              rw [gevals_getElem?_lt _ _ (by simp), List.getElem?_eq_getElem (by simp)]
              simp [mkY]
            rcases hkv with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have hv_eq : u₂ = k₂.val := by
                have : v = u₂ := by simp [v, h1]
                omega
              rw [if_pos h1]
              simp only [hga, hgb, Arg.eval, h1, hv_eq, hwk, hwk₂]
            · have hv_eq : u₁ = k₂.val := by
                have : v = u₁ := by simp [v, h2]
                omega
              rw [if_neg h2]
              simp only [hga, hgb, Arg.eval, h1, hv_eq, hwk, hwk₂]
          -- Helper: if two (bk, bk₂) pairs give the same gate i₀ output, gc.eval is equal!
          have hsame_out : ∀ bk₁ bk₂₁ bk₁' bk₂₂,
              (let w1 := gevals (gc.gates.take i₀) (List.ofFn (mkY bk₁ bk₂₁))
               let w2 := gevals (gc.gates.take i₀) (List.ofFn (mkY bk₁' bk₂₂))
               g₀.op (g₀.a.eval w1) (g₀.b.eval w1) = g₀.op (g₀.a.eval w2) (g₀.b.eval w2)) →
              gc.eval (List.ofFn (mkY bk₁ bk₂₁)) = gc.eval (List.ofFn (mkY bk₁' bk₂₂)) := by
            intro bk₁ bk₂₁ bk₁' bk₂₂ hgeq
            let bad : ℕ → Prop := fun t => t = k.val ∨ t = k₂.val
            have hsplit : gc.gates = gc.gates.take i₀ ++ [g₀] ++ gc.gates.drop (i₀ + 1) := by
              have h1 := List.take_append_drop i₀ gc.gates
              have h2 := List.drop_eq_getElem_cons hi₀
              rw [List.append_assoc, List.singleton_append, ← h2, h1]
            have hinit : ∀ t, ¬ bad t →
                (List.ofFn (mkY bk₁ bk₂₁))[t]? = (List.ofFn (mkY bk₁' bk₂₂))[t]? := by
              intro t ht
              by_cases hlt : t < L
              · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
                simp only [List.getElem_ofFn]
                have hne1 : (⟨t, hlt⟩ : Fin L) ≠ k := fun h => ht (Or.inl (congrArg Fin.val h))
                have hne2 : (⟨t, hlt⟩ : Fin L) ≠ k₂ := fun h => ht (Or.inr (congrArg Fin.val h))
                simp [mkY, hne1, hne2]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            set w1_pre := gevals (gc.gates.take i₀) (List.ofFn (mkY bk₁ bk₂₁))
            set w2_pre := gevals (gc.gates.take i₀) (List.ofFn (mkY bk₁' bk₂₂))
            have hpre_ag : ∀ t, ¬ bad t → w1_pre[t]? = w2_pre[t]? := by
              apply gevals_agree_off_bad bad (gc.gates.take i₀) _ _ (by simp) hinit
              intro j hj
              have hji : j < i₀ := by rw [List.length_take] at hj; omega
              right
              intro t ht
              rw [List.getElem_take]
              rcases ht with rfl | rfl
              · exact hfo_k j (by omega) (by omega)
              · exact hfo_k₂ j (by omega) (by omega)
            have hw1_len : w1_pre.length = L + i₀ := by
              simp [w1_pre, gevals_length, List.length_take]; omega
            have hw2_len : w2_pre.length = L + i₀ := by
              simp [w2_pre, gevals_length, List.length_take]; omega
            have hmid_ag : ∀ t, ¬ bad t → (gstep w1_pre g₀)[t]? = (gstep w2_pre g₀)[t]? := by
              intro t ht
              by_cases hlt : t < L + i₀
              · rw [gstep_getElem?_lt w1_pre g₀ (by omega), gstep_getElem?_lt w2_pre g₀ (by omega)]
                exact hpre_ag t ht
              · by_cases heq : t = L + i₀
                · subst heq
                  rw [← hw1_len, gstep_getElem?_self, hw1_len, ← hw2_len, gstep_getElem?_self, hgeq]
                · rw [List.getElem?_eq_none (by rw [gstep_length]; omega),
                      List.getElem?_eq_none (by rw [gstep_length]; omega)]
            have hfin_ag : ∀ t, ¬ bad t →
                (gevals (gc.gates.drop (i₀ + 1)) (gstep w1_pre g₀))[t]? =
                (gevals (gc.gates.drop (i₀ + 1)) (gstep w2_pre g₀))[t]? := by
              apply gevals_agree_off_bad bad (gc.gates.drop (i₀ + 1)) _ _
                (by simp [gstep_length, hw1_len, hw2_len]) hmid_ag
              intro j hj
              right
              intro t ht
              rw [List.getElem_drop]
              have hidx_lt : i₀ + 1 + j < gc.gates.length := by rw [List.length_drop] at hj; omega
              rcases ht with rfl | rfl
              · exact hfo_k (i₀ + 1 + j) hidx_lt (by omega)
              · exact hfo_k₂ (i₀ + 1 + j) hidx_lt (by omega)
            simp only [GCircuit.eval]
            have hge1 : gevals gc.gates (List.ofFn (mkY bk₁ bk₂₁)) =
                gevals (gc.gates.drop (i₀ + 1)) (gstep w1_pre g₀) := by
              conv_lhs => rw [hsplit]
              rw [gevals_append, gevals_append]; rfl
            have hge2 : gevals gc.gates (List.ofFn (mkY bk₁' bk₂₂)) =
                gevals (gc.gates.drop (i₀ + 1)) (gstep w2_pre g₀) := by
              conv_lhs => rw [hsplit]
              rw [gevals_append, gevals_append]; rfl
            rw [hge1, hge2]
            apply arg_eval_congr_off_bad _ hfin_ag
            intro t ht
            rcases ht with rfl | rfl
            · exact hnot_out_S k hk
            · exact hnot_out_S k₂ hk₂
          -- Now compare (!a₀, false) against (a₀, true) and (a₀, false): by pigeonhole on Bool, one matches!
          set eT := if u₁ = k.val then g₀.op (a₀ ^^ n₁) (true ^^ n₂)
                    else g₀.op (true ^^ n₁) (a₀ ^^ n₂)
          set eF := if u₁ = k.val then g₀.op (a₀ ^^ n₁) (false ^^ n₂)
                    else g₀.op (false ^^ n₁) (a₀ ^^ n₂)
          set eX := if u₁ = k.val then g₀.op ((!a₀) ^^ n₁) (false ^^ n₂)
                    else g₀.op (false ^^ n₁) ((!a₀) ^^ n₂)
          have hTF_ne : eT ≠ eF := ha₀
          have hpig : eX = eT ∨ eX = eF := by
            cases hT : eT <;> cases hF : eF
            · exact (hTF_ne (hT.trans hF.symm)).elim
            · cases hX : eX
              · exact Or.inl rfl
              · exact Or.inr rfl
            · cases hX : eX
              · exact Or.inr rfl
              · exact Or.inl rfl
            · exact (hTF_ne (hT.trans hF.symm)).elim
          rcases hpig with hXT | hXF
          · have heq := hsame_out (!a₀) false a₀ true
              ((hg₀_val (!a₀) false).trans (hXT.trans (hg₀_val a₀ true).symm))
            rw [hmkY_eval, hmkY_eval] at heq
            cases a₀ <;> cases heq
          · have heq := hsame_out (!a₀) false a₀ false
              ((hg₀_val (!a₀) false).trans (hXF.trans (hg₀_val a₀ false).symm))
            rw [hmkY_eval, hmkY_eval] at heq
            cases a₀ <;> cases heq
        -- Subcase 3: v ∉ S!
        push Not at hvS
        -- First: wire L + i₀ cannot be gc.out (since |S| >= 2, another k' ∈ S doesn't affect wire L + i₀)
        have hnot_out_i₀ : ¬ gc.out.uses (L + i₀) := by
          intro hout
          have hne_ex : ∃ k' ∈ S, k' ≠ k := by
            have hpos : 0 < (S.erase k).card := by
              rw [Finset.card_erase_of_mem hk]; omega
            obtain ⟨k', hk'⟩ := Finset.card_pos.mp hpos
            exact ⟨k', Finset.mem_of_mem_erase hk', Finset.ne_of_mem_erase hk'⟩
          obtain ⟨k', hk', hne⟩ := hne_ex
          obtain ⟨sel, hsel_k'⟩ := hsel k' hk'
          let y0 : Fin L → Bool := Function.update sel k' false
          let y1 : Fin L → Bool := Function.update sel k' true
          have hy0_out : ∀ t : Fin L, t ∉ S → y0 t = sel t := by
            intro t ht; have htk : t ≠ k' := fun h => ht (h ▸ hk'); simp [y0, htk]
          have hy1_out : ∀ t : Fin L, t ∉ S → y1 t = sel t := by
            intro t ht; have htk : t ≠ k' := fun h => ht (h ▸ hk'); simp [y1, htk]
          have hev0 : gc.eval (List.ofFn y0) = false := by simpa [y0] using hsel_k' y0 hy0_out
          have hev1 : gc.eval (List.ofFn y1) = true := by simpa [y1] using hsel_k' y1 hy1_out
          -- Show wire L + i₀ gets the same value on y0 and y1
          have hsplit : gc.gates = gc.gates.take i₀ ++ [g₀] ++ gc.gates.drop (i₀ + 1) := by
            have h1 := List.take_append_drop i₀ gc.gates
            have h2 := List.drop_eq_getElem_cons hi₀
            rw [List.append_assoc, List.singleton_append, ← h2, h1]
          let badS : ℕ → Prop := fun t => ∃ s ∈ S, t = s.val ∧ s ≠ k
          have hinitS : ∀ t, ¬ badS t → (List.ofFn y0)[t]? = (List.ofFn y1)[t]? := by
            intro t ht
            by_cases hlt : t < L
            · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
              simp only [List.getElem_ofFn]
              have hne' : (⟨t, hlt⟩ : Fin L) ≠ k' := fun h => ht ⟨k', hk', congrArg Fin.val h, hne⟩
              simp [y0, y1, hne']
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          have hpre_ag : ∀ t, ¬ badS t →
              (gevals (gc.gates.take i₀) (List.ofFn y0))[t]? =
              (gevals (gc.gates.take i₀) (List.ofFn y1))[t]? := by
            apply gevals_agree_off_bad badS (gc.gates.take i₀) _ _ (by simp) hinitS
            intro j hj
            have hji : j < i₀ := by rw [List.length_take] at hj; omega
            right
            intro t ⟨s, hs, hts, _⟩
            rw [List.getElem_take]
            subst hts
            have hnot := hi₀_min j hji
            constructor
            · intro hu; exact hnot ⟨by omega, s, hs, Or.inl hu⟩
            · intro hu; exact hnot ⟨by omega, s, hs, Or.inr hu⟩
          have hu₁_nb : ¬ badS u₁ := by
            rintro ⟨s, hs, hsu, hsk⟩
            rcases hkv with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hsk (Fin.ext (by omega))
            · have hv_eq : v = u₁ := by simp [v, h2]
              exact hvS s hs (by omega)
          have hu₂_nb : ¬ badS u₂ := by
            rintro ⟨s, hs, hsu, hsk⟩
            rcases hkv with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have hv_eq : v = u₂ := by simp [v, h1]
              exact hvS s hs (by omega)
            · exact hsk (Fin.ext (by omega))
          set w0_pre := gevals (gc.gates.take i₀) (List.ofFn y0)
          set w1_pre := gevals (gc.gates.take i₀) (List.ofFn y1)
          have hw0_len : w0_pre.length = L + i₀ := by
            simp [w0_pre, gevals_length, List.length_take]; omega
          have hw1_len : w1_pre.length = L + i₀ := by
            simp [w1_pre, gevals_length, List.length_take]; omega
          have hga_eq : g₀.a.eval w0_pre = g₀.a.eval w1_pre := by
            simp only [hga, Arg.eval, hpre_ag u₁ hu₁_nb]
          have hgb_eq : g₀.b.eval w0_pre = g₀.b.eval w1_pre := by
            simp only [hgb, Arg.eval, hpre_ag u₂ hu₂_nb]
          have hwire_eq : (gevals gc.gates (List.ofFn y0))[L + i₀]? =
              (gevals gc.gates (List.ofFn y1))[L + i₀]? := by
            have hge0 : gevals gc.gates (List.ofFn y0) =
                gevals (gc.gates.drop (i₀ + 1)) (gstep w0_pre g₀) := by
              conv_lhs => rw [hsplit]
              rw [gevals_append, gevals_append]; rfl
            have hge1 : gevals gc.gates (List.ofFn y1) =
                gevals (gc.gates.drop (i₀ + 1)) (gstep w1_pre g₀) := by
              conv_lhs => rw [hsplit]
              rw [gevals_append, gevals_append]; rfl
            rw [hge0, hge1,
                gevals_getElem?_lt _ _ (by rw [gstep_length]; omega),
                gevals_getElem?_lt _ _ (by rw [gstep_length]; omega),
                ← hw0_len, gstep_getElem?_self, hw0_len, ← hw1_len, gstep_getElem?_self,
                hga_eq, hgb_eq]
          cases hgout : gc.out with
          | const _ => rw [hgout] at hout; cases hout
          | wire neg idx =>
            have hidx : idx = L + i₀ := by rw [hgout] at hout; exact hout
            subst hidx
            have hsame : gc.eval (List.ofFn y0) = gc.eval (List.ofFn y1) := by
              simp only [GCircuit.eval, hgout, Arg.eval, hwire_eq]
            rw [hev0, hev1] at hsame
            cases hsame
        -- Second: wire L + i₀ MUST be used by some later gate i₁ > i₀ (otherwise k never affects output!)
        have hused_i₀ : ∃ (i₁ : ℕ) (hi₁ : i₁ < gc.gates.length), i₀ < i₁ ∧
            ((gc.gates[i₁]).a.uses (L + i₀) ∨ (gc.gates[i₁]).b.uses (L + i₀)) := by
          by_contra hnone
          push Not at hnone
          obtain ⟨sel, hsel_k⟩ := hsel k hk
          let y0 : Fin L → Bool := Function.update sel k false
          let y1 : Fin L → Bool := Function.update sel k true
          have hy0_out : ∀ t : Fin L, t ∉ S → y0 t = sel t := by
            intro t ht; have htk : t ≠ k := fun h => ht (h ▸ hk); simp [y0, htk]
          have hy1_out : ∀ t : Fin L, t ∉ S → y1 t = sel t := by
            intro t ht; have htk : t ≠ k := fun h => ht (h ▸ hk); simp [y1, htk]
          have hev0 : gc.eval (List.ofFn y0) = false := by simpa [y0] using hsel_k y0 hy0_out
          have hev1 : gc.eval (List.ofFn y1) = true := by simpa [y1] using hsel_k y1 hy1_out
          let bad : ℕ → Prop := fun t => t = k.val ∨ t = L + i₀
          have hfin : ∀ t, ¬ bad t →
              (gevals gc.gates (List.ofFn y0))[t]? = (gevals gc.gates (List.ofFn y1))[t]? := by
            apply gevals_agree_off_bad bad gc.gates (List.ofFn y0) (List.ofFn y1) (by simp)
            · intro t ht
              by_cases hlt : t < L
              · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
                simp only [List.getElem_ofFn]
                have hne : (⟨t, hlt⟩ : Fin L) ≠ k := fun h => ht (Or.inl (congrArg Fin.val h))
                simp [y0, y1, hne]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            · intro j hj
              by_cases hji : j = i₀
              · left; simp [bad, hji]
              · right
                intro t ht
                rcases ht with rfl | rfl
                · exact hfo_k j hj hji
                · by_cases hlt : i₀ < j
                  · exact hnone j hj hlt
                  · have hgvj := hvalid.2 j hj
                    constructor
                    · intro hu
                      cases hgja : (gc.gates[j]).a with
                      | const _ => rw [hgja] at hu; cases hu
                      | wire _ idx =>
                        have h1 : idx = L + i₀ := by rw [hgja] at hu; exact hu
                        have h2 : idx < L + j := by have := hgvj.1; rw [hgja] at this; exact this
                        omega
                    · intro hu
                      cases hgjb : (gc.gates[j]).b with
                      | const _ => rw [hgjb] at hu; cases hu
                      | wire _ idx =>
                        have h1 : idx = L + i₀ := by rw [hgjb] at hu; exact hu
                        have h2 : idx < L + j := by have := hgvj.2; rw [hgjb] at this; exact this
                        omega
          have hsame : gc.eval (List.ofFn y0) = gc.eval (List.ofFn y1) := by
            apply arg_eval_congr_off_bad _ hfin
            intro t ht
            rcases ht with rfl | rfl
            · exact hnot_out_S k hk
            · exact hnot_out_i₀
          rw [hev0, hev1] at hsame
          cases hsame
        obtain ⟨i₁, hi₁, hlt_i, hu_i₁⟩ := hused_i₀
        -- Third: unified constant-fixing map f : Bool → Bool and constant c : Bool!
        have hconst_fix : ∃ (f : Bool → Bool) (c : Bool),
            ∀ w : List Bool, w[k.val]?.getD false = f (w[v]?.getD false) →
              g₀.op (g₀.a.eval w) (g₀.b.eval w) = c := by
          rcases hkv with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have hv_eq : v = u₂ := by simp [v, h1]
            have hdep : ∃ b, g₀.op true b ≠ g₀.op false b := by
              by_contra h; push Not at h; exact hdep_a h
            obtain ⟨f0, c, hf0⟩ := exists_const_fix_left g₀.op hdep
            refine ⟨fun bv => f0 (bv ^^ n₂) ^^ n₁, c, fun w hw => ?_⟩
            simp only [hga, hgb, Arg.eval, h1, ← hv_eq, hw]
            have hcancel : ((f0 (w[v]?.getD false ^^ n₂) ^^ n₁) ^^ n₁) = f0 (w[v]?.getD false ^^ n₂) := by
              cases f0 (w[v]?.getD false ^^ n₂) <;> cases n₁ <;> rfl
            rw [hcancel]
            exact hf0 _
          · have hv_eq : v = u₁ := by simp [v, h2]
            have hdep : ∃ a, g₀.op a true ≠ g₀.op a false := by
              by_contra h; push Not at h; exact hdep_b h
            obtain ⟨f0, c, hf0⟩ := exists_const_fix_right g₀.op hdep
            refine ⟨fun bv => f0 (bv ^^ n₁) ^^ n₂, c, fun w hw => ?_⟩
            simp only [hga, hgb, Arg.eval, h1, ← hv_eq, hw]
            have hcancel : ((f0 (w[v]?.getD false ^^ n₁) ^^ n₂) ^^ n₂) = f0 (w[v]?.getD false ^^ n₁) := by
              cases f0 (w[v]?.getD false ^^ n₁) <;> cases n₂ <;> rfl
            rw [hcancel]
            exact hf0 _
        obtain ⟨f, c, hfc⟩ := hconst_fix
        -- Erase gate i₀ with repl = .const c, then erase gate i₁ - 1 (which now has a .const arg!)
        set gc1 := eraseGate L gc i₀ (.const c)
        have hv1 : GValid L gc1 := eraseGate_valid L gc hvalid hi₀ trivial
        have hlen1 : gc1.gates.length = N - 1 := by
          rw [eraseGate_length L gc hi₀, hlen]
        have hi₁' : i₁ - 1 < gc1.gates.length := by omega
        have hc_i₁ : (gc1.gates[i₁ - 1]'hi₁').a.isConst ∨ (gc1.gates[i₁ - 1]'hi₁').b.isConst := by
          have hge := eraseGate_getElem_ge L gc (i := i₀) (j := i₁ - 1) (by omega)
            (by omega) (.const c)
          have hidx_eq : i₁ - 1 + 1 = i₁ := by omega
          have h1 : gc1.gates[i₁ - 1]'hi₁' =
              let g := gc.gates[i₁]'hi₁
              { g with
                a := (g.a.subst (L + i₀) (.const c)).shiftDown (L + i₀)
                b := (g.b.subst (L + i₀) (.const c)).shiftDown (L + i₀) } := by
            simpa [gc1, hidx_eq] using hge
          rw [h1]
          dsimp only
          rcases hu_i₁ with h | h
          · exact Or.inl (arg_shiftDown_isConst (arg_subst_const_isConst h c) (L + i₀))
          · exact Or.inr (arg_shiftDown_isConst (arg_subst_const_isConst h c) (L + i₀))
        obtain ⟨gc2, hlen2, hv2, _, hev2⟩ := erase_of_hasConst L gc1 hv1 hi₁' hc_i₁
        have hlen2' : gc2.gates.length = N - 2 := by omega
        -- Verify HasSelectors for (S.erase k) on gc2!
        have hsel2 : HasSelectors L (S.erase k) gc2 := by
          intro k' hk'
          have hk'S : k' ∈ S := Finset.mem_of_mem_erase hk'
          obtain ⟨sel, hsel_k'⟩ := hsel k' hk'S
          let val_v : Bool := (gevals (gc.gates.take i₀) (List.ofFn sel))[v]?.getD false
          refine ⟨Function.update sel k (f val_v), fun y hy => ?_⟩
          have hyk : y k = f val_v := by
            have := hy k (Finset.notMem_erase k S)
            simpa using this
          have hy_out : ∀ t : Fin L, t ∉ S → y t = sel t := by
            intro t ht
            have htk : t ≠ k := fun h => ht (h ▸ hk)
            have htne : t ∉ S.erase k := fun h => ht (Finset.mem_of_mem_erase h)
            simpa [htk] using hy t htne
          -- Show wire v at time i₀ agrees between y and sel!
          have hv_agree : (gevals (gc.gates.take i₀) (List.ofFn y))[v]? =
              (gevals (gc.gates.take i₀) (List.ofFn sel))[v]? := by
            let badS : ℕ → Prop := fun t => ∃ s ∈ S, t = s.val
            have hv_nb : ¬ badS v := fun ⟨s, hs, hvs⟩ => hvS s hs hvs
            apply gevals_agree_off_bad badS (gc.gates.take i₀) (List.ofFn y) (List.ofFn sel) (by simp)
            · intro t ht
              by_cases hlt : t < L
              · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
                simp only [List.getElem_ofFn]
                have hnt : (⟨t, hlt⟩ : Fin L) ∉ S := fun hs => ht ⟨⟨t, hlt⟩, hs, rfl⟩
                rw [hy_out ⟨t, hlt⟩ hnt]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            · intro j hj
              have hji : j < i₀ := by rw [List.length_take] at hj; omega
              right
              intro t ⟨s, hs, hts⟩
              rw [List.getElem_take]
              subst hts
              have hnot := hi₀_min j hji
              exact ⟨fun hu => hnot ⟨by omega, s, hs, Or.inl hu⟩,
                     fun hu => hnot ⟨by omega, s, hs, Or.inr hu⟩⟩
            · exact hv_nb
          have hagree_g₀ : (Arg.const c).eval (gevals (gc.gates.take i₀) (List.ofFn y)) =
              g₀.op (g₀.a.eval (gevals (gc.gates.take i₀) (List.ofFn y)))
                    (g₀.b.eval (gevals (gc.gates.take i₀) (List.ofFn y))) := by
            symm
            apply hfc
            rw [hv_agree]
            rw [gevals_getElem?_lt _ _ (by simp), List.getElem?_eq_getElem (by simp)]
            simp only [List.getElem_ofFn, Option.getD_some, hyk]
            rfl
          rw [hev2 (List.ofFn y) List.length_ofFn,
              eraseGate_eval L gc hi₀ (repl := .const c) trivial (List.ofFn y) List.length_ofFn hagree_g₀]
          exact hsel_k' y hy_out
        have hbound := ih (N - 2) (by omega) L (S.erase k) gc2 hv2 hlen2' hsel2
        have hcard_er : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
        omega

end OMA.P_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3_H1

open OMA.P_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3_H1 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R3.H1 := by
  intro B m hB hm d hsolves
  set L := B * m + B + m + 1
  set gc := toGCircuit L d
  have hv : GValid L gc := toGCircuit_valid L d
  have hlen : gc.gates.length = d.1.length := toGCircuit_length L d
  let S : Finset (Fin L) := Finset.univ.filter fun t : Fin L => t.val < B * m
  have hScard : S.card = B * m := by
    have hbij : S.card = (Finset.univ : Finset (Fin (B * m))).card := by
      apply Finset.card_bij (fun (t : Fin L) (ht : t ∈ S) =>
        (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (B * m)))
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (by injection hab)
      · intro b _
        refine ⟨⟨b.val, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
        · exact Fin.ext rfl
    simpa using hbij
  have hsel : HasSelectors L S gc := by
    intro k hk
    have hk_lt : k.val < B * m := (Finset.mem_filter.mp hk).2
    let i : Fin B := ⟨k.val / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk_lt)⟩
    let j : Fin m := ⟨k.val % m, Nat.mod_lt _ hm⟩
    have hij : i.val * m + j.val = k.val := by
      dsimp only [i, j]
      have := Nat.div_add_mod k.val m
      linarith
    let sel : Fin L → Bool := fun t =>
      decide (t.val = B * m + i.val ∨ t.val = B * m + B + j.val)
    refine ⟨sel, fun y hy => ?_⟩
    let x : ℕ → Bool := fun n => if h : n < L then y ⟨n, h⟩ else false
    have hofFn : (List.ofFn fun t : Fin L => x t.val) = List.ofFn y := by
      congr 1
      ext t
      simp [x, t.isLt]
    have hi_oh : ∀ a : Fin B, x (B * m + a.val) = true ↔ a = i := by
      intro a
      have hlt : B * m + a.val < L := by omega
      have hnotS : (⟨B * m + a.val, hlt⟩ : Fin L) ∉ S := by
        simp [S]
      have hxval : x (B * m + a.val) = sel ⟨B * m + a.val, hlt⟩ := by
        simp only [x, dif_pos hlt]
        exact hy ⟨B * m + a.val, hlt⟩ hnotS
      rw [hxval]
      simp only [sel, decide_eq_true_eq]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Fin.ext (by omega)
        · omega
      · intro h
        left
        rw [h]
    have hmode : x (B * m + B + m) = false := by
      have hlt : B * m + B + m < L := by omega
      have hnotS : (⟨B * m + B + m, hlt⟩ : Fin L) ∉ S := by
        simp [S]; omega
      have hxval : x (B * m + B + m) = sel ⟨B * m + B + m, hlt⟩ := by
        simp only [x, dif_pos hlt]
        exact hy ⟨B * m + B + m, hlt⟩ hnotS
      rw [hxval]
      simp only [sel, decide_eq_false_iff_not]
      omega
    have hj_oh : ∀ b : Fin m, x (B * m + B + b.val) = true ↔ b = j := by
      intro b
      have hlt : B * m + B + b.val < L := by omega
      have hnotS : (⟨B * m + B + b.val, hlt⟩ : Fin L) ∉ S := by
        simp [S]; omega
      have hxval : x (B * m + B + b.val) = sel ⟨B * m + B + b.val, hlt⟩ := by
        simp only [x, dif_pos hlt]
        exact hy ⟨B * m + B + b.val, hlt⟩ hnotS
      rw [hxval]
      simp only [sel, decide_eq_true_eq]
      constructor
      · intro h
        rcases h with h1 | h2
        · omega
        · exact Fin.ext (by omega)
      · intro h
        right
        rw [h]
    have hrun := (hsolves x i hi_oh).2 j hmode hj_oh
    dsimp only at hrun
    rw [toGCircuit_eval L d (List.ofFn y) List.length_ofFn, ← hofFn]
    rw [hrun]
    have hkx : x (i.val * m + j.val) = y k := by
      rw [hij]
      simp [x, k.isLt]
    exact hkx
  have hbound := gate_elim d.1.length L S gc hv hlen hsel
  rw [hScard] at hbound
  exact hbound
