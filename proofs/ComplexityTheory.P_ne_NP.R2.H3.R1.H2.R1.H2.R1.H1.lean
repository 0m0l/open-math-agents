import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H1`

Unrolls `N` sequential applications of a multi-output Boolean circuit `upd` followed by a readout
circuit `read` into a single `MultiCircuit` of size `2 + N * upd.1.length + read.1.length`.
The first two gates compute constant `false` (at wire `N`) and constant `true` (at wire `N + 1`);
each step embeds `upd.1` with wire indices remapped to the current state wires, input bit `i`,
the newly appended local wires, or the constant `false` wire for out-of-bounds indices.
-/

namespace CircuitUnroll

private abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
private abbrev MultiCircuit := List Gate × List ℕ

private def evalGates (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) init

private def runCircuit (c : MultiCircuit) (x : List Bool) : List Bool :=
  let wires := evalGates c.1 x
  c.2.map (fun i => wires[i]?.getD false)

private lemma evalGates_append (gs₁ gs₂ : List Gate) (init : List Bool) :
    evalGates (gs₁ ++ gs₂) init = evalGates gs₂ (evalGates gs₁ init) :=
  List.foldl_append

private lemma evalGates_prefix (gs : List Gate) (init : List Bool) :
    ∃ suf : List Bool, suf.length = gs.length ∧ evalGates gs init = init ++ suf := by
  induction gs using List.reverseRecOn with
  | nil =>
    exact ⟨[], rfl, by simp [evalGates]⟩
  | append_singleton gs g ih =>
    obtain ⟨suf, hsuf_len, hsuf⟩ := ih
    rw [evalGates_append, hsuf]
    simp only [evalGates, List.foldl_cons, List.foldl_nil]
    refine ⟨suf ++ [g.1 ((init ++ suf)[g.2.1]?.getD false) ((init ++ suf)[g.2.2]?.getD false)],
      by simp [hsuf_len], by simp [List.append_assoc]⟩

private lemma length_evalGates (gs : List Gate) (init : List Bool) :
    (evalGates gs init).length = init.length + gs.length := by
  obtain ⟨suf, hsuf_len, hsuf⟩ := evalGates_prefix gs init
  rw [hsuf, List.length_append, hsuf_len]

private lemma evalGates_drop_init (gs : List Gate) (init : List Bool) :
    init ++ (evalGates gs init).drop init.length = evalGates gs init := by
  obtain ⟨suf, _, hsuf⟩ := evalGates_prefix gs init
  rw [hsuf, List.drop_left]

private def remap (falseWire : ℕ) (inp : List ℕ) (off M u : ℕ) : ℕ :=
  if h : u < inp.length then inp[u]
  else if u < inp.length + M then off + (u - inp.length)
  else falseWire

private def embedGates (falseWire : ℕ) (inp : List ℕ) (off M : ℕ) (gs : List Gate) : List Gate :=
  gs.map (fun g => (g.1, remap falseWire inp off M g.2.1, remap falseWire inp off M g.2.2))

private lemma length_embedGates (falseWire : ℕ) (inp : List ℕ) (off M : ℕ) (gs : List Gate) :
    (embedGates falseWire inp off M gs).length = gs.length :=
  List.length_map _

private lemma remap_lt (falseWire : ℕ) (inp : List ℕ) (off M u : ℕ)
    (hfalse : falseWire < off) (hinp : ∀ k (hk : k < inp.length), inp[k] < off) :
    remap falseWire inp off M u < off + M := by
  unfold remap
  split_ifs with h1 h2
  · have := hinp u h1; omega
  · omega
  · omega

private lemma evalGates_embed (falseWire : ℕ) (inp : List ℕ) (M : ℕ)
    (W x : List Bool)
    (hfalse : W[falseWire]? = some false)
    (hlen : inp.length = x.length)
    (hinp_lt : ∀ k (hk : k < inp.length), inp[k] < W.length)
    (hinp_val : ∀ k (hk : k < x.length), W[inp[k]'(by omega)]? = some x[k])
    (gs : List Gate) (hM : gs.length ≤ M) :
    evalGates (embedGates falseWire inp W.length M gs) W =
      W ++ (evalGates gs x).drop x.length := by
  induction gs using List.reverseRecOn with
  | nil =>
    simp [embedGates, evalGates]
  | append_singleton gs g ih =>
    have hM1 : gs.length ≤ M := by simp at hM; omega
    have hih := ih hM1
    simp only [embedGates, List.map_append, List.map_singleton]
    unfold embedGates at hih
    rw [evalGates_append, hih]
    set w₁ := evalGates gs x
    set suf := w₁.drop x.length
    have hw₁_len : w₁.length = x.length + gs.length := length_evalGates gs x
    have hw₁_eq : x ++ suf = w₁ := evalGates_drop_init gs x
    have hlookup : ∀ u : ℕ,
        (W ++ suf)[remap falseWire inp W.length M u]?.getD false = w₁[u]?.getD false := by
      intro u
      unfold remap
      split_ifs with h1 h2
      · have hlt : inp[u] < W.length := hinp_lt u h1
        have hux : u < x.length := by omega
        rw [List.getElem?_append_left hlt, hinp_val u hux]
        rw [← hw₁_eq, List.getElem?_append_left hux, List.getElem?_eq_getElem hux]
      · by_cases h3 : u < x.length + gs.length
        · have hsuf_len : suf.length = gs.length := by
            simp only [suf, List.length_drop, hw₁_len]
            omega
          have hsub : u - inp.length < suf.length := by omega
          rw [List.getElem?_append_right (by omega : W.length ≤ W.length + (u - inp.length))]
          simp only [Nat.add_sub_cancel_left, suf, List.getElem?_drop]
          have hidx : x.length + (u - inp.length) = u := by omega
          rw [hidx]
        · have hsuf_len : suf.length = gs.length := by
            simp only [suf, List.length_drop, hw₁_len]
            omega
          rw [List.getElem?_eq_none (by rw [List.length_append, hsuf_len]; omega),
              List.getElem?_eq_none (by omega)]
      · have hflt : falseWire < W.length := by
          by_contra hge
          have hnone : W[falseWire]? = none := List.getElem?_eq_none (by omega)
          rw [hnone] at hfalse
          cases hfalse
        rw [List.getElem?_append_left hflt, hfalse,
            List.getElem?_eq_none (by omega)]
        rfl
    have hstep_r :
        (evalGates (gs ++ [g]) x).drop x.length =
          suf ++ [g.1 (w₁[g.2.1]?.getD false) (w₁[g.2.2]?.getD false)] := by
      rw [evalGates_append]
      change (w₁ ++ [g.1 (w₁[g.2.1]?.getD false) (w₁[g.2.2]?.getD false)]).drop x.length = _
      rw [List.drop_append_of_le_length (by omega)]
    rw [hstep_r]
    simp only [evalGates, List.foldl_cons, List.foldl_nil, hlookup, List.append_assoc]

private lemma lookup_after_embed (falseWire : ℕ) (inp : List ℕ)
    (gs : List Gate) (W x : List Bool)
    (hfalse : W[falseWire]? = some false)
    (hlen : inp.length = x.length)
    (hinp_lt : ∀ k (hk : k < inp.length), inp[k] < W.length)
    (hinp_val : ∀ k (hk : k < x.length), W[inp[k]'(by omega)]? = some x[k]) (u : ℕ) :
    (evalGates (embedGates falseWire inp W.length gs.length gs) W)[remap falseWire inp W.length gs.length u]?.getD false =
      (evalGates gs x)[u]?.getD false := by
  rw [evalGates_embed falseWire inp gs.length W x hfalse hlen hinp_lt hinp_val gs (le_refl _)]
  set w := evalGates gs x
  set suf := w.drop x.length
  have hw_len : w.length = x.length + gs.length := length_evalGates gs x
  have hw_eq : x ++ suf = w := evalGates_drop_init gs x
  unfold remap
  split_ifs with h1 h2
  · have hlt : inp[u] < W.length := hinp_lt u h1
    have hux : u < x.length := by omega
    rw [List.getElem?_append_left hlt, hinp_val u hux,
        ← hw_eq, List.getElem?_append_left hux, List.getElem?_eq_getElem hux]
  · rw [List.getElem?_append_right (by omega : W.length ≤ W.length + (u - inp.length))]
    simp only [Nat.add_sub_cancel_left, suf, List.getElem?_drop]
    have hidx : x.length + (u - inp.length) = u := by omega
    rw [hidx]
  · have hflt : falseWire < W.length := by
      by_contra hge
      have hnone : W[falseWire]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hfalse
      cases hfalse
    rw [List.getElem?_append_left hflt, hfalse, List.getElem?_eq_none (by omega)]
    rfl

private def buildSteps (N : ℕ) (upd : MultiCircuit) :
    ℕ → List Gate → List ℕ → List Gate × List ℕ
  | 0, gs, cur => (gs, cur)
  | k + 1, gs, cur =>
    let (gs', cur') := buildSteps N upd k gs cur
    let off := N + gs'.length
    let inp := cur' ++ [k]
    let stepGs := embedGates N inp off upd.1.length upd.1
    let nextCur := upd.2.map (remap N inp off upd.1.length)
    (gs' ++ stepGs, nextCur)

private lemma buildSteps_prefix (N : ℕ) (upd : MultiCircuit) (initGs : List Gate)
    (initCur : List ℕ) (k : ℕ) :
    ∃ tail, (buildSteps N upd k initGs initCur).1 = initGs ++ tail := by
  induction k with
  | zero => exact ⟨[], by simp [buildSteps]⟩
  | succ m ihm =>
    obtain ⟨tail, htail⟩ := ihm
    refine ⟨tail ++ embedGates N ((buildSteps N upd m initGs initCur).2 ++ [m])
        (N + (buildSteps N upd m initGs initCur).1.length) upd.1.length upd.1, ?_⟩
    simp only [buildSteps, htail, List.append_assoc]

private lemma buildSteps_spec (N : ℕ) (start : List Bool) (upd : MultiCircuit)
    (k : ℕ) (hk : k ≤ N) :
    let initGs : List Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
    let initCur : List ℕ := start.map (fun b => if b then N + 1 else N)
    let res := buildSteps N upd k initGs initCur
    res.1.length = 2 + k * upd.1.length ∧
    (∀ idx ∈ res.2, idx < N + res.1.length) ∧
    ∀ table : List Bool, table.length = N →
      let W := evalGates res.1 table
      let s := (table.take k).foldl (fun s b => runCircuit upd (s ++ [b])) start
      ∃ _ : res.2.length = s.length,
        ∀ j (hj : j < s.length), W[res.2[j]'(by omega)]? = some s[j] := by
  induction k with
  | zero =>
    refine ⟨by simp [buildSteps], ?_, ?_⟩
    · intro idx hidx
      simp only [buildSteps, List.mem_map] at hidx
      rcases hidx with ⟨b, _, rfl⟩
      simp only [buildSteps, List.length_cons, List.length_nil]
      cases b <;> simp <;> omega
    · intro table hlen
      refine ⟨by simp [buildSteps], ?_⟩
      intro j hj
      have hW : evalGates [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)] table =
          table ++ [false, true] := by
        simp [evalGates]
      simp only [buildSteps, List.take_zero, List.foldl_nil] at hj ⊢
      rw [hW, List.getElem_map]
      cases hbj : start[j]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem?_append_right (by omega : table.length ≤ N)]
        simp [hlen]
      · simp only [↓reduceIte]
        rw [List.getElem?_append_right (by omega : table.length ≤ N + 1)]
        have hsub : N + 1 - table.length = 1 := by omega
        rw [hsub]
        rfl
  | succ k ih =>
    obtain ⟨hlen_gs, hcur_lt, hspec⟩ := ih (by omega)
    set initGs : List Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
    set initCur : List ℕ := start.map (fun b => if b then N + 1 else N)
    set gs' := (buildSteps N upd k initGs initCur).1
    set cur' := (buildSteps N upd k initGs initCur).2
    set off := N + gs'.length
    set inp := cur' ++ [k]
    set stepGs := embedGates N inp off upd.1.length upd.1
    set nextCur := upd.2.map (remap N inp off upd.1.length)
    have hstep_len : stepGs.length = upd.1.length := length_embedGates _ _ _ _ _
    change (gs' ++ stepGs).length = 2 + (k + 1) * upd.1.length ∧
      (∀ idx ∈ nextCur, idx < N + (gs' ++ stepGs).length) ∧
      ∀ table : List Bool, table.length = N →
        ∃ _ : nextCur.length =
          ((table.take (k + 1)).foldl (fun s b => runCircuit upd (s ++ [b])) start).length,
        ∀ j (hj : j < ((table.take (k + 1)).foldl (fun s b => runCircuit upd (s ++ [b])) start).length),
          (evalGates (gs' ++ stepGs) table)[nextCur[j]'(by omega)]? =
            some ((table.take (k + 1)).foldl (fun s b => runCircuit upd (s ++ [b])) start)[j]
    have hnew_len : (gs' ++ stepGs).length = 2 + (k + 1) * upd.1.length := by
      rw [List.length_append, hlen_gs, hstep_len, Nat.succ_mul]
      omega
    have hinp_lt : ∀ m (hm : m < inp.length), inp[m] < off := by
      intro m hm
      by_cases hmc : m < cur'.length
      · have heq : inp[m] = cur'[m] := List.getElem_append_left hmc
        rw [heq]
        exact hcur_lt _ (List.getElem_mem hmc)
      · have hmeq : m = cur'.length := by simp [inp] at hm; omega
        have heq : inp[m] = k := by
          simp only [inp, hmeq, List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton]
        rw [heq]
        omega
    refine ⟨hnew_len, ?_, ?_⟩
    · intro idx hidx
      simp only [nextCur, List.mem_map] at hidx
      rcases hidx with ⟨u, _, rfl⟩
      have hlt := remap_lt N inp off upd.1.length u (by omega) hinp_lt
      rw [List.length_append, hstep_len]
      omega
    · intro table hlen
      obtain ⟨hcur_len, hcur_val⟩ := hspec table hlen
      set W' := evalGates gs' table
      set s := (table.take k).foldl (fun s b => runCircuit upd (s ++ [b])) start
      have hcur_len' : cur'.length = s.length := hcur_len
      have hW'_len : W'.length = off := by
        rw [length_evalGates, hlen]
      have hgs'_prefix : ∃ tail, gs' = initGs ++ tail :=
        buildSteps_prefix N upd initGs initCur k
      have hfalseW' : W'[N]? = some false := by
        obtain ⟨tail, htail⟩ := hgs'_prefix
        have hW'eq : W' = evalGates tail (table ++ [false, true]) := by
          simp only [W', htail, evalGates_append]
          congr 1
          simp [initGs, evalGates]
        obtain ⟨suf, _, hsuf⟩ := evalGates_prefix tail (table ++ [false, true])
        rw [hW'eq, hsuf, List.getElem?_append_left (by simp [hlen])]
        rw [List.getElem?_append_right (by omega : table.length ≤ N)]
        simp [hlen]
      have htake : table.take (k + 1) = table.take k ++ [table[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hs_next :
          (table.take (k + 1)).foldl (fun s b => runCircuit upd (s ++ [b])) start =
            runCircuit upd (s ++ [table[k]'(by omega)]) := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hs_next]
      refine ⟨by simp [nextCur, runCircuit], ?_⟩
      intro j hj
      have hj_upd : j < upd.2.length := by simpa [runCircuit] using hj
      have hinp_xlen : inp.length = (s ++ [table[k]'(by omega)]).length := by
        simp [inp, hcur_len']
      have hinp_ltW' : ∀ m (hm : m < inp.length), inp[m] < W'.length := by
        intro m hm; rw [hW'_len]; exact hinp_lt m hm
      have hinp_valW' : ∀ m (hm : m < (s ++ [table[k]'(by omega)]).length),
          W'[inp[m]'(by omega)]? = some (s ++ [table[k]'(by omega)])[m] := by
        intro m hm
        by_cases hms : m < s.length
        · have hm' : m < cur'.length := by omega
          have h1 : inp[m]'(by omega) = cur'[m]'hm' := List.getElem_append_left hm'
          have h2 : (s ++ [table[k]'(by omega)])[m] = s[m] := List.getElem_append_left hms
          rw [h1, h2]
          exact hcur_val m hms
        · have hmeq : m = s.length := by simp at hm; omega
          have h1 : inp[m]'(by omega) = k := by
            have : m = cur'.length := by omega
            simp [inp, this]
          have h2 : (s ++ [table[k]'(by omega)])[m] = table[k]'(by omega) := by
            simp [hmeq]
          rw [h1, h2]
          obtain ⟨suf, _, hsuf⟩ := evalGates_prefix gs' table
          rw [show W' = table ++ suf from hsuf,
              List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)]
      have hW_eq : evalGates (gs' ++ stepGs) table =
          evalGates (embedGates N inp W'.length upd.1.length upd.1) W' := by
        rw [evalGates_append, hW'_len]
      rw [hW_eq]
      have hlook := lookup_after_embed N inp upd.1 W' (s ++ [table[k]'(by omega)])
        hfalseW' hinp_xlen hinp_ltW' hinp_valW' upd.2[j]
      have hidx_lt :
          remap N inp W'.length upd.1.length upd.2[j] <
            (evalGates (embedGates N inp W'.length upd.1.length upd.1) W').length := by
        calc remap N inp W'.length upd.1.length upd.2[j]
            < W'.length + upd.1.length := remap_lt N inp W'.length upd.1.length upd.2[j] (by omega) hinp_ltW'
          _ = (evalGates (embedGates N inp W'.length upd.1.length upd.1) W').length := by
              rw [length_evalGates (embedGates N inp W'.length upd.1.length upd.1) W',
                length_embedGates]
      have hget : nextCur[j]'(by simp [nextCur, hj_upd]) =
          remap N inp W'.length upd.1.length upd.2[j] := by
        simp [nextCur, hW'_len]
      rw [hget, List.getElem?_eq_getElem hidx_lt]
      simp only [runCircuit, List.getElem_map]
      congr 1
      simpa [List.getElem?_eq_getElem hidx_lt] using hlook

end CircuitUnroll

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro N start upd read
  let initGs : List CircuitUnroll.Gate := [(fun _ _ => false, 0, 0), (fun _ _ => true, 0, 0)]
  let initCur : List ℕ := start.map (fun b => if b then N + 1 else N)
  let built := CircuitUnroll.buildSteps N upd N initGs initCur
  let offRead := N + built.1.length
  let readGs := CircuitUnroll.embedGates N built.2 offRead read.1.length read.1
  let outWires := read.2.map (CircuitUnroll.remap N built.2 offRead read.1.length)
  refine ⟨(built.1 ++ readGs, outWires), ?_, ?_⟩
  · obtain ⟨hlen_gs, _, _⟩ := CircuitUnroll.buildSteps_spec N start upd N (le_refl N)
    rw [List.length_append, hlen_gs, CircuitUnroll.length_embedGates]
  · intro table hlen
    obtain ⟨hlen_gs, hcur_lt, hspec⟩ := CircuitUnroll.buildSteps_spec N start upd N (le_refl N)
    obtain ⟨hcur_len, hcur_val⟩ := hspec table hlen
    set W' := CircuitUnroll.evalGates built.1 table
    set s := (table.take N).foldl (fun s b => CircuitUnroll.runCircuit upd (s ++ [b])) start
    have htakeN : table.take N = table := by rw [← hlen, List.take_length]
    have hW'_len : W'.length = offRead := by
      rw [CircuitUnroll.length_evalGates, hlen]
    have hbuilt_prefix : ∃ tail, built.1 = initGs ++ tail :=
      CircuitUnroll.buildSteps_prefix N upd initGs initCur N
    have hfalseW' : W'[N]? = some false := by
      obtain ⟨tail, htail⟩ := hbuilt_prefix
      have hW'eq : W' = CircuitUnroll.evalGates tail (table ++ [false, true]) := by
        simp only [W', htail, CircuitUnroll.evalGates_append]
        congr 1
        simp [initGs, CircuitUnroll.evalGates]
      obtain ⟨suf, _, hsuf⟩ := CircuitUnroll.evalGates_prefix tail (table ++ [false, true])
      rw [hW'eq, hsuf, List.getElem?_append_left (by simp [hlen])]
      rw [List.getElem?_append_right (by omega : table.length ≤ N)]
      simp [hlen]
    have hinp_ltW' : ∀ m (hm : m < built.2.length), built.2[m] < W'.length := by
      intro m hm
      rw [hW'_len]
      exact hcur_lt _ (List.getElem_mem hm)
    change CircuitUnroll.runCircuit (built.1 ++ readGs, outWires) table =
      CircuitUnroll.runCircuit read
        (table.foldl (fun s b => CircuitUnroll.runCircuit upd (s ++ [b])) start)
    have hs_eq : table.foldl (fun s b => CircuitUnroll.runCircuit upd (s ++ [b])) start = s := by
      simp only [s, htakeN]
    rw [hs_eq]
    simp only [CircuitUnroll.runCircuit, CircuitUnroll.evalGates_append, outWires, List.map_map]
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    have hlook := CircuitUnroll.lookup_after_embed N built.2 read.1 W' s
      hfalseW' hcur_len hinp_ltW' hcur_val u
    simpa [readGs, hW'_len, W'] using hlook
