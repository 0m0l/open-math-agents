import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1

-- Step ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1.H3: hypothesis H3 of reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R2.H2.R1
-- Credit: @Sy-Zhang

/-!
# Machines to circuits

A polynomial-time verifier `R`, with its first argument `x` fixed, is computed on second
arguments `z` of length `|x|` by a NAND circuit with at most `|x| ^ d + d` gates.

The machine model is Mathlib's `FinTM2`: finitely many stacks, a finite control, and
statements built from `push`, `peek`, `pop`, `load`, `branch`, `goto` and `halt`. Only the
input stack has a finite alphabet by assumption.

## Outline

* **Gate lists (part 1).** A circuit under construction is a list of gates; running it
  appends one wire per gate, so wires never move. A function is *available* when some wire
  computes it. Any Boolean function of `c` available functions costs at most `5 * 2 ^ c`
  gates (Shannon expansion with a four-gate multiplexer), and "a function determined by `c`
  available functions" is such a Boolean function. The theorem `layered` turns this into a
  layer-by-layer construction for any transition system whose tracked bits at time `t + 1`
  are each determined by at most `c` tracked bits at time `t`.
* **Locality of a machine step (part 2).** A statement with at most `D` stack operations
  reads only the top `D` cells of each stack and leaves the rest in place (`stepAux_append`).
  So with stacks written top first, cell `i` after a step is determined by the control, the
  top `D` cells of every stack and cells `i - D .. i + D` of its own stack. The tracked bits
  are one-hot: "the control is `a`" and "cell `i` of stack `k` holds `s`", for `s` in a
  finite list that contains every symbol the machine can push (`pushSet`).
* **Assembly (part 3).** The stacks stay below `9 n + 1 + D * T + D` cells during
  `T = time (9 n + 1)` steps, where `9 n + 1` is the length of the encoded pair. Each bit
  of the start configuration depends on at most one bit of `z`. After `T` steps the bit
  "the top of the output stack is the symbol for `true`" is `R (x, z)`. Two more gates move
  it to the last wire. The number of gates is polynomial in `n` because `T` is.
-/

namespace OMA.TMCircuit

open Turing

/- Part 1: NAND gate lists -/

/-- Run a list of NAND gates on a list of wire values: each gate appends one wire. -/
def run : List (ℕ × ℕ) → List Bool → List Bool
  | [], ws => ws
  | g :: p, ws => run p (ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)])

lemma run_append (p q : List (ℕ × ℕ)) : ∀ ws, run (p ++ q) ws = run q (run p ws) := by
  induction p with
  | nil => intro ws; rfl
  | cons g p ih => intro ws; exact ih _

lemma length_run (p : List (ℕ × ℕ)) : ∀ ws, (run p ws).length = ws.length + p.length := by
  induction p with
  | nil => intro ws; rfl
  | cons g p ih =>
    intro ws
    show (run p _).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma getD_append_lt (ws ws' : List Bool) (i : ℕ) (hi : i < ws.length) :
    (ws ++ ws').getD i false = ws.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_length (ws : List Bool) (b : Bool) :
    (ws ++ [b]).getD ws.length false = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

lemma getD_run (p : List (ℕ × ℕ)) :
    ∀ (ws : List Bool) (i : ℕ), i < ws.length → (run p ws).getD i false = ws.getD i false := by
  induction p with
  | nil => intro ws i _; rfl
  | cons g p ih =>
    intro ws i hi
    show (run p _).getD i false = _
    rw [ih _ i (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    exact getD_append_lt ws _ i hi

/-- Well-formed gate list over `L` existing wires: every gate reads earlier wires. -/
def WF : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | L, g :: p => g.1 < L ∧ g.2 < L ∧ WF (L + 1) p

lemma WF_append (p q : List (ℕ × ℕ)) :
    ∀ L, WF L (p ++ q) ↔ WF L p ∧ WF (L + p.length) q := by
  induction p with
  | nil => intro L; simp [WF]
  | cons g p ih =>
    intro L
    show (g.1 < L ∧ g.2 < L ∧ WF (L + 1) (p ++ q)) ↔ (g.1 < L ∧ g.2 < L ∧ WF (L + 1) p) ∧ _
    rw [ih (L + 1), List.length_cons, show L + 1 + p.length = L + (p.length + 1) by omega]
    tauto

lemma WF_getD (p : List (ℕ × ℕ)) : ∀ (L j : ℕ), WF L p → j < p.length →
    (p.getD j (0, 0)).1 < L + j ∧ (p.getD j (0, 0)).2 < L + j := by
  induction p with
  | nil => intro L j _ hj; simp at hj
  | cons g p ih =>
    intro L j h hj
    obtain ⟨h1, h2, h3⟩ := h
    cases j with
    | zero => exact ⟨h1, h2⟩
    | succ j =>
      have := ih (L + 1) j h3 (by simpa using hj)
      rw [show L + (j + 1) = L + 1 + j by omega]
      exact this

lemma run_gate (p : List (ℕ × ℕ)) : ∀ (ws : List Bool) (j : ℕ), WF ws.length p → j < p.length →
    (run p ws).getD (ws.length + j) false =
      !((run p ws).getD (p.getD j (0, 0)).1 false && (run p ws).getD (p.getD j (0, 0)).2 false) := by
  induction p with
  | nil => intro ws j _ hj; simp at hj
  | cons g p ih =>
    intro ws j h hj
    obtain ⟨h1, h2, h3⟩ := h
    have hlen : (ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)]).length = ws.length + 1 := by
      simp
    cases j with
    | zero =>
      show (run p _).getD (ws.length + 0) false =
        !((run p _).getD g.1 false && (run p _).getD g.2 false)
      rw [getD_run p _ (ws.length + 0) (by omega), getD_run p _ g.1 (by omega),
        getD_run p _ g.2 (by omega), getD_append_lt ws _ g.1 h1, getD_append_lt ws _ g.2 h2,
        Nat.add_zero, getD_append_length]
    | succ j =>
      have := ih (ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)]) j (by rw [hlen]; exact h3)
        (by simpa using hj)
      rw [hlen, show ws.length + 1 + j = ws.length + (j + 1) by omega] at this
      exact this

/-- All wires of the gate list `p` on input `z`: wire `0` is `true`, wires `1..n` the input. -/
def wires (n : ℕ) (p : List (ℕ × ℕ)) (z : Fin n → Bool) : List Bool :=
  run p (true :: List.ofFn z)

lemma length_wires (n : ℕ) (p : List (ℕ × ℕ)) (z : Fin n → Bool) :
    (wires n p z).length = n + 1 + p.length := by
  simp [wires, length_run]

/-- The function `y` is computed at wire `i` of `p`. -/
def At (n : ℕ) (p : List (ℕ × ℕ)) (y : (Fin n → Bool) → Bool) (i : ℕ) : Prop :=
  i < n + 1 + p.length ∧ ∀ z, (wires n p z).getD i false = y z

/-- The function `y` is computed at some wire of `p`. -/
def Av (n : ℕ) (p : List (ℕ × ℕ)) (y : (Fin n → Bool) → Bool) : Prop :=
  ∃ i, At n p y i

lemma At.mono {n : ℕ} {p : List (ℕ × ℕ)} {y : (Fin n → Bool) → Bool} {i : ℕ}
    (h : At n p y i) (q : List (ℕ × ℕ)) : At n (p ++ q) y i := by
  refine ⟨by have := h.1; simp only [List.length_append]; omega, fun z => ?_⟩
  have h1 : wires n (p ++ q) z = run q (wires n p z) := run_append p q _
  rw [h1, getD_run q _ i (by rw [length_wires]; exact h.1)]
  exact h.2 z

lemma av_true (n : ℕ) (p : List (ℕ × ℕ)) : Av n p (fun _ => true) :=
  ⟨0, by omega, fun z => by
    show (run p _).getD 0 false = true
    rw [getD_run p _ 0 (by simp)]; rfl⟩

lemma av_input (n : ℕ) (p : List (ℕ × ℕ)) (i : Fin n) : Av n p (fun z => z i) :=
  ⟨i.val + 1, by omega, fun z => by
    show (run p _).getD (i.val + 1) false = z i
    rw [getD_run p _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD]⟩

lemma at_nand {n : ℕ} {p : List (ℕ × ℕ)} {a b : (Fin n → Bool) → Bool} {i j : ℕ}
    (hp : WF (n + 1) p) (ha : At n p a i) (hb : At n p b j) :
    WF (n + 1) (p ++ [(i, j)]) ∧
      At n (p ++ [(i, j)]) (fun z => !(a z && b z)) (n + 1 + p.length) := by
  refine ⟨(WF_append p _ _).2 ⟨hp, ha.1, hb.1, trivial⟩, by simp, fun z => ?_⟩
  have h1 : wires n (p ++ [(i, j)]) z =
      wires n p z ++ [!((wires n p z).getD i false && (wires n p z).getD j false)] :=
    run_append p [(i, j)] _
  rw [h1, ← length_wires n p z, getD_append_length, ha.2 z, hb.2 z]

/-- `p'` extends the well-formed `p` by at most `k` gates and is well-formed. -/
def Ext (n : ℕ) (p p' : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  WF (n + 1) p' ∧ ∃ q, p' = p ++ q ∧ q.length ≤ k

lemma Ext.refl {n : ℕ} {p : List (ℕ × ℕ)} (hp : WF (n + 1) p) : Ext n p p 0 :=
  ⟨hp, [], by simp, le_refl _⟩

lemma Ext.trans {n : ℕ} {p p' p'' : List (ℕ × ℕ)} {k k' : ℕ}
    (h1 : Ext n p p' k) (h2 : Ext n p' p'' k') : Ext n p p'' (k + k') := by
  obtain ⟨_, q, rfl, hq⟩ := h1
  obtain ⟨hw, q', rfl, hq'⟩ := h2
  exact ⟨hw, q ++ q', by simp, by simp only [List.length_append]; omega⟩

lemma Ext.av {n : ℕ} {p p' : List (ℕ × ℕ)} {k : ℕ} {y : (Fin n → Bool) → Bool}
    (h : Ext n p p' k) (hy : Av n p y) : Av n p' y := by
  obtain ⟨_, q, rfl, _⟩ := h
  obtain ⟨i, hi⟩ := hy
  exact ⟨i, hi.mono q⟩

lemma Ext.mono {n : ℕ} {p p' : List (ℕ × ℕ)} {k k' : ℕ} (h : Ext n p p' k) (hk : k ≤ k') :
    Ext n p p' k' := by
  obtain ⟨hw, q, rfl, hq⟩ := h
  exact ⟨hw, q, rfl, hq.trans hk⟩

lemma Ext.length_le {n : ℕ} {p p' : List (ℕ × ℕ)} {k : ℕ} (h : Ext n p p' k) :
    p'.length ≤ p.length + k := by
  obtain ⟨_, q, rfl, hq⟩ := h
  simp only [List.length_append]; omega

lemma ext_nand {n : ℕ} {p : List (ℕ × ℕ)} {a b : (Fin n → Bool) → Bool}
    (hp : WF (n + 1) p) (ha : Av n p a) (hb : Av n p b) :
    ∃ p', Ext n p p' 1 ∧ Av n p' (fun z => !(a z && b z)) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨h1, h2⟩ := at_nand hp hi hj
  exact ⟨_, ⟨h1, _, rfl, by simp⟩, _, h2⟩

lemma ext_mux {n : ℕ} {p : List (ℕ × ℕ)} {c a b : (Fin n → Bool) → Bool}
    (hp : WF (n + 1) p) (hc : Av n p c) (ha : Av n p a) (hb : Av n p b) :
    ∃ p', Ext n p p' 4 ∧ Av n p' (fun z => if c z = true then a z else b z) := by
  obtain ⟨p1, e1, h1⟩ := ext_nand hp hc ha
  obtain ⟨p2, e2, h2⟩ := ext_nand e1.1 (e1.av hc) (e1.av hc)
  obtain ⟨p3, e3, h3⟩ := ext_nand e2.1 h2 (e2.av (e1.av hb))
  obtain ⟨p4, e4, h4⟩ := ext_nand e3.1 (e3.av (e2.av h1)) h3
  refine ⟨p4, ((e1.trans e2).trans e3).trans e4, ?_⟩
  have key : (fun z => if c z = true then a z else b z) =
      (fun z => !(!(c z && a z) && !(!(c z && c z) && b z))) := by
    funext z; cases c z <;> cases a z <;> cases b z <;> rfl
  rw [key]; exact h4

/-- Any Boolean function of available functions can be made available (Shannon expansion). -/
lemma ext_fun (n : ℕ) : ∀ (ys : List ((Fin n → Bool) → Bool)) (F : List Bool → Bool)
    (p : List (ℕ × ℕ)), WF (n + 1) p → (∀ y ∈ ys, Av n p y) →
    ∃ p' k, Ext n p p' k ∧ k + 4 ≤ 5 * 2 ^ ys.length ∧
      Av n p' (fun z => F (ys.map fun y => y z)) := by
  intro ys
  induction ys with
  | nil =>
    intro F p hp _
    cases hF : F [] with
    | true => exact ⟨p, 0, Ext.refl hp, by simp, by simpa [hF] using av_true n p⟩
    | false =>
      obtain ⟨p', e, h⟩ := ext_nand hp (av_true n p) (av_true n p)
      exact ⟨p', 1, e, by simp, by simpa [hF] using h⟩
  | cons y ys ih =>
    intro F p hp hys
    obtain ⟨p1, k1, e1, hk1, h1⟩ := ih (fun l => F (true :: l)) p hp
      (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy'))
    obtain ⟨p2, k2, e2, hk2, h2⟩ := ih (fun l => F (false :: l)) p1 e1.1
      (fun y' hy' => e1.av (hys y' (List.mem_cons_of_mem _ hy')))
    obtain ⟨p3, e3, h3⟩ := ext_mux e2.1 (e2.av (e1.av (hys y (List.mem_cons_self ..))))
      (e2.av h1) h2
    refine ⟨p3, k1 + k2 + 4, (e1.trans e2).trans e3, ?_, ?_⟩
    · rw [List.length_cons, pow_succ]; omega
    · have key : (fun z => F ((y :: ys).map fun y => y z)) =
          fun z => if y z = true then F (true :: ys.map fun y => y z)
            else F (false :: ys.map fun y => y z) := by
        funext z
        rw [List.map_cons]
        cases y z <;> simp
      rw [key]; exact h3

/-- A function determined by a list of functions is a Boolean function of their values. -/
lemma exists_fun_of_det {Z : Type} (ys : List (Z → Bool)) (y : Z → Bool)
    (h : ∀ z z', (∀ f ∈ ys, f z = f z') → y z = y z') :
    ∃ F : List Bool → Bool, ∀ z, y z = F (ys.map fun f => f z) := by
  classical
  refine ⟨fun l => if hl : ∃ z, (ys.map fun f => f z) = l then y (Classical.choose hl) else false,
    fun z => ?_⟩
  have hz : ∃ z', (ys.map fun f => f z') = (ys.map fun f => f z) := ⟨z, rfl⟩
  beta_reduce
  rw [dif_pos hz]
  have hs := Classical.choose_spec hz
  refine h _ _ fun f hf => ?_
  exact ((List.map_inj_left.1 hs) f hf).symm

/-- A function determined by at most `c` available functions costs at most `5 * 2 ^ c` gates. -/
lemma ext_det {n : ℕ} {p : List (ℕ × ℕ)} (hp : WF (n + 1) p) (c : ℕ)
    (ys : List ((Fin n → Bool) → Bool)) (hc : ys.length ≤ c) (hys : ∀ f ∈ ys, Av n p f)
    (y : (Fin n → Bool) → Bool) (h : ∀ z z', (∀ f ∈ ys, f z = f z') → y z = y z') :
    ∃ p', Ext n p p' (5 * 2 ^ c) ∧ Av n p' y := by
  obtain ⟨F, hF⟩ := exists_fun_of_det ys y h
  obtain ⟨p', k, e, hk, hav⟩ := ext_fun n ys F p hp hys
  have hy : y = fun z => F (ys.map fun f => f z) := funext hF
  refine ⟨p', e.mono ?_, hy ▸ hav⟩
  have : 2 ^ ys.length ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  omega

/-- Many targets, each determined by at most `c` available functions. -/
lemma ext_targets (n c : ℕ) (ts : List ((Fin n → Bool) → Bool)) : ∀ (p : List (ℕ × ℕ)),
    WF (n + 1) p →
    (∀ y ∈ ts, ∃ ys : List ((Fin n → Bool) → Bool), ys.length ≤ c ∧ (∀ f ∈ ys, Av n p f) ∧
      ∀ z z', (∀ f ∈ ys, f z = f z') → y z = y z') →
    ∃ p', Ext n p p' (ts.length * (5 * 2 ^ c)) ∧ ∀ y ∈ ts, Av n p' y := by
  induction ts with
  | nil => intro p hp _; exact ⟨p, by simpa using Ext.refl hp, by simp⟩
  | cons y ts ih =>
    intro p hp h
    obtain ⟨p1, e1, h1⟩ := ih p hp (fun y' hy' => h y' (List.mem_cons_of_mem _ hy'))
    obtain ⟨ys, hc, hys, hdet⟩ := h y (List.mem_cons_self ..)
    obtain ⟨p2, e2, h2⟩ := ext_det e1.1 c ys hc (fun f hf => e1.av (hys f hf)) y hdet
    refine ⟨p2, ?_, ?_⟩
    · have := e1.trans e2
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact this
    · intro y' hy'
      rcases List.mem_cons.1 hy' with rfl | hy'
      · exact h2
      · exact e2.av (h1 y' hy')

/-- Layered circuits: if every observable bit of the next state is determined by at most `c`
tracked bits of the current state, then `T` steps cost `T * (#bits * 5 * 2 ^ c)` gates. -/
theorem layered {n : ℕ} {St B : Type} (obs : St → B → Bool) (nxt : St → St)
    (I : ℕ → St → Prop) (bits : List B) (c T : ℕ)
    (hI : ∀ t s, t < T → I t s → I (t + 1) (nxt s))
    (hloc : ∀ t, t < T → ∀ b ∈ bits, ∃ nb : List B, nb.length ≤ c ∧ (∀ b' ∈ nb, b' ∈ bits) ∧
      ∀ s₁ s₂, I t s₁ → I t s₂ → (∀ b' ∈ nb, obs s₁ b' = obs s₂ b') →
        obs (nxt s₁) b = obs (nxt s₂) b)
    (init : (Fin n → Bool) → St) (hinit : ∀ z, I 0 (init z))
    (p₀ : List (ℕ × ℕ)) (hp₀ : WF (n + 1) p₀)
    (h0 : ∀ b ∈ bits, Av n p₀ (fun z => obs (init z) b)) :
    ∀ t, t ≤ T → ∃ p, Ext n p₀ p (t * (bits.length * (5 * 2 ^ c))) ∧
      (∀ z, I t (nxt^[t] (init z))) ∧ ∀ b ∈ bits, Av n p (fun z => obs (nxt^[t] (init z)) b) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨p₀, by simpa using Ext.refl hp₀, hinit, h0⟩
  | succ t ih =>
    intro ht
    obtain ⟨p, e, hIt, hav⟩ := ih (by omega)
    obtain ⟨p', e', h'⟩ := ext_targets n c
      (bits.map fun b z => obs (nxt^[t + 1] (init z)) b) p e.1 (by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        obtain ⟨nb, hnb, hsub, hdet⟩ := hloc t (by omega) b hb
        refine ⟨nb.map fun b' z => obs (nxt^[t] (init z)) b', by simpa using hnb, ?_, ?_⟩
        · intro f hf
          obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hf
          exact hav b' (hsub b' hb')
        · intro z z' hzz
          show obs (nxt^[t + 1] (init z)) b = obs (nxt^[t + 1] (init z')) b
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hdet _ _ (hIt z) (hIt z') fun b' hb' =>
            hzz _ (List.mem_map.2 ⟨b', hb', rfl⟩))
    refine ⟨p', ?_, ?_, ?_⟩
    · have := e.trans e'
      rw [List.length_map] at this
      rw [Nat.add_mul, Nat.one_mul]
      exact this
    · intro z
      rw [Function.iterate_succ_apply']
      exact hI t _ (by omega) (hIt z)
    · intro b hb
      exact h' _ (List.mem_map.2 ⟨b, hb, rfl⟩)

/-- From an available function to a circuit in the format of the hypothesis: the output is
moved to the last wire by two more gates. -/
lemma circuit_of_prog (n : ℕ) (p : List (ℕ × ℕ)) (hp : WF (n + 1) p) :
    (∀ t, n < t → t ≤ n + p.length →
      (p.getD (t - (n + 1)) (0, 0)).1 < t ∧ (p.getD (t - (n + 1)) (0, 0)).2 < t) ∧
    ∀ (z : Fin n → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin n, v (i.val + 1) = z i) →
      (∀ t, n < t → t ≤ n + p.length →
        v t = !(v (p.getD (t - (n + 1)) (0, 0)).1 && v (p.getD (t - (n + 1)) (0, 0)).2)) →
      ∀ t, t ≤ n + p.length → v t = (wires n p z).getD t false := by
  have hwf : ∀ t, n < t → t ≤ n + p.length →
      (p.getD (t - (n + 1)) (0, 0)).1 < t ∧ (p.getD (t - (n + 1)) (0, 0)).2 < t := by
    intro t h1 h2
    have := WF_getD p (n + 1) (t - (n + 1)) hp (by omega)
    rw [show n + 1 + (t - (n + 1)) = t by omega] at this
    exact this
  refine ⟨hwf, fun z v hv0 hvz hvg t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [hv0]
      show true = (run p _).getD 0 false
      rw [getD_run p _ 0 (by simp)]; rfl
    · rcases Nat.lt_or_ge n t with hnt | hnt
      · have hlt := hwf t hnt ht
        have hg := run_gate p (true :: List.ofFn z) (t - (n + 1)) (by simpa using hp) (by omega)
        rw [show (true :: List.ofFn z).length + (t - (n + 1)) = t by simp; omega] at hg
        rw [hvg t hnt ht, ih _ hlt.1 (by omega), ih _ hlt.2 (by omega)]
        exact hg.symm
      · have h1 := hvz ⟨t - 1, by omega⟩
        simp only [Nat.sub_add_cancel hpos] at h1
        rw [h1]
        show z _ = (run p _).getD t false
        rw [getD_run p _ t (by simp; omega)]
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simp [List.getD_eq_getElem?_getD, show t' < n by omega]

lemma av_to_circuit (n : ℕ) (p : List (ℕ × ℕ)) (hp : WF (n + 1) p)
    (y : (Fin n → Bool) → Bool) (hy : Av n p y) :
    ∃ (s : ℕ) (g : ℕ → ℕ × ℕ), s ≤ p.length + 2 ∧
      (∀ t, n < t → t ≤ n + s → (g t).1 < t ∧ (g t).2 < t) ∧
      ∀ (z : Fin n → Bool) (v : ℕ → Bool), v 0 = true → (∀ i : Fin n, v (i.val + 1) = z i) →
        (∀ t, n < t → t ≤ n + s → v t = !(v (g t).1 && v (g t).2)) → v (n + s) = y z := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨hw1, h1⟩ := at_nand hp hi hi
  obtain ⟨hw2, h2⟩ := at_nand hw1 h1 h1
  obtain ⟨hwf, hrun⟩ := circuit_of_prog n _ hw2
  have hlen : (p ++ [(i, i)] ++ [(n + 1 + p.length, n + 1 + p.length)]).length = p.length + 2 := by
    simp
  refine ⟨p.length + 2, fun t => (p ++ [(i, i)] ++ [(n + 1 + p.length, n + 1 + p.length)]).getD
    (t - (n + 1)) (0, 0), le_refl _, ?_, ?_⟩
  · intro t h1 h2; exact hwf t h1 (by rw [hlen]; exact h2)
  · intro z v hv0 hvz hvg
    have := hrun z v hv0 hvz (fun t h1 h2 => hvg t h1 (by rw [← hlen]; exact h2)) (n + (p.length + 2))
      (by rw [hlen])
    rw [this]
    have h3 := h2.2 z
    rw [show n + 1 + (p ++ [(i, i)]).length = n + (p.length + 2) by simp; omega] at h3
    rw [h3]
    show (!(!(y z && y z) && !(y z && y z))) = y z
    cases y z <;> rfl

/- Part 2: one step of a stack machine is local -/

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- The largest number of stack operations on a path through a statement. -/
def depth : TM2.Stmt Γ Λ σ → ℕ
  | TM2.Stmt.push _ _ q => depth q + 1
  | TM2.Stmt.peek _ _ q => depth q + 1
  | TM2.Stmt.pop _ _ q => depth q + 1
  | TM2.Stmt.load _ q => depth q
  | TM2.Stmt.branch _ q₁ q₂ => max (depth q₁) (depth q₂)
  | TM2.Stmt.goto _ => 0
  | TM2.Stmt.halt => 0

/-- Frame property: a statement of depth at most the height of the visible parts `P` of the
stacks does not see the hidden parts `R`, and leaves them in place. -/
lemma stepAux_append [DecidableEq K] (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (P R : ∀ k, List (Γ k)),
    (∀ k, depth q ≤ (P k).length ∨ R k = []) →
    TM2.stepAux q v (fun k => P k ++ R k) =
      ⟨(TM2.stepAux q v P).l, (TM2.stepAux q v P).var,
        fun k => (TM2.stepAux q v P).stk k ++ R k⟩ := by
  induction q with
  | push k f q ih =>
    intro v P R h
    have hupd : Function.update (fun k => P k ++ R k) k (f v :: (P k ++ R k)) =
        fun k' => Function.update P k (f v :: P k) k' ++ R k' := by
      funext k'
      by_cases hk : k' = k
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    simp only [TM2.stepAux]
    rw [hupd]
    apply ih
    intro k'
    by_cases hk : k' = k
    · subst hk
      rcases h k' with h1 | h1
      · left
        simp only [depth] at h1
        rw [Function.update_self, List.length_cons]; omega
      · right; exact h1
    · rw [Function.update_of_ne hk]
      rcases h k' with h1 | h1
      · left; simp only [depth] at h1; omega
      · right; exact h1
  | peek k f q ih =>
    intro v P R h
    have hhead : (P k ++ R k).head? = (P k).head? := by
      rcases h k with h1 | h1
      · have hne : P k ≠ [] := by
          intro h0; rw [h0] at h1; simp [depth] at h1
        exact List.head?_append_of_ne_nil _ hne
      · rw [h1, List.append_nil]
    simp only [TM2.stepAux]
    rw [hhead]
    apply ih
    intro k'
    rcases h k' with h1 | h1
    · left; simp only [depth] at h1; omega
    · right; exact h1
  | pop k f q ih =>
    intro v P R h
    have hhead : (P k ++ R k).head? = (P k).head? := by
      rcases h k with h1 | h1
      · have hne : P k ≠ [] := by
          intro h0; rw [h0] at h1; simp [depth] at h1
        exact List.head?_append_of_ne_nil _ hne
      · rw [h1, List.append_nil]
    have htail : (P k ++ R k).tail = (P k).tail ++ R k := by
      rcases h k with h1 | h1
      · have hne : P k ≠ [] := by
          intro h0; rw [h0] at h1; simp [depth] at h1
        exact List.tail_append_of_ne_nil hne
      · rw [h1, List.append_nil, List.append_nil]
    have hupd : Function.update (fun k => P k ++ R k) k ((P k ++ R k).tail) =
        fun k' => Function.update P k (P k).tail k' ++ R k' := by
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [htail]
      · simp [Function.update_of_ne hk]
    simp only [TM2.stepAux]
    rw [hhead, hupd]
    apply ih
    intro k'
    by_cases hk : k' = k
    · subst hk
      rcases h k' with h1 | h1
      · left
        simp only [depth] at h1
        rw [Function.update_self, List.length_tail]; omega
      · right; exact h1
    · rw [Function.update_of_ne hk]
      rcases h k' with h1 | h1
      · left; simp only [depth] at h1; omega
      · right; exact h1
  | load a q ih =>
    intro v P R h
    simp only [TM2.stepAux]
    exact ih _ P R (fun k => by simpa only [depth] using h k)
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v P R h
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v P R (fun k => (h k).imp (fun h1 => le_trans (le_max_right _ _) h1) id)
    · exact ih₁ v P R (fun k => (h k).imp (fun h1 => le_trans (le_max_left _ _) h1) id)
  | goto f => intro v P R h; rfl
  | halt => intro v P R h; rfl

/-- A statement of depth `d` lengthens no stack by more than `d`. -/
lemma length_stepAux [DecidableEq K] (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (P : ∀ k, List (Γ k)) (k : K),
    ((TM2.stepAux q v P).stk k).length ≤ (P k).length + depth q := by
  induction q with
  | push k' f q ih =>
    intro v P k
    simp only [TM2.stepAux, depth]
    refine (ih _ _ k).trans ?_
    by_cases hk : k = k'
    · subst hk; rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne hk]; omega
  | peek k' f q ih =>
    intro v P k
    simp only [TM2.stepAux, depth]
    exact (ih _ _ k).trans (by omega)
  | pop k' f q ih =>
    intro v P k
    simp only [TM2.stepAux, depth]
    refine (ih _ _ k).trans ?_
    by_cases hk : k = k'
    · subst hk; rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne hk]; omega
  | load a q ih =>
    intro v P k
    simp only [TM2.stepAux, depth]
    exact ih _ _ k
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v P k
    simp only [TM2.stepAux, depth]
    cases f v
    · exact (ih₂ v P k).trans (by have := le_max_right (depth q₁) (depth q₂); omega)
    · exact (ih₁ v P k).trans (by have := le_max_left (depth q₁) (depth q₂); omega)
  | goto f => intro v P k; simp [TM2.stepAux, depth]
  | halt => intro v P k; simp [TM2.stepAux, depth]

/-- The symbols a statement can push. -/
def pushSet : TM2.Stmt Γ Λ σ → Set (Sigma Γ)
  | TM2.Stmt.push k f q => Set.range (fun v => (⟨k, f v⟩ : Sigma Γ)) ∪ pushSet q
  | TM2.Stmt.peek _ _ q => pushSet q
  | TM2.Stmt.pop _ _ q => pushSet q
  | TM2.Stmt.load _ q => pushSet q
  | TM2.Stmt.branch _ q₁ q₂ => pushSet q₁ ∪ pushSet q₂
  | TM2.Stmt.goto _ => ∅
  | TM2.Stmt.halt => ∅

lemma pushSet_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSet q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek k f q ih => exact ih
  | pop k f q ih => exact ih
  | load a q ih => exact ih
  | branch f q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto f => exact Set.finite_empty
  | halt => exact Set.finite_empty

lemma stepAux_syms [DecidableEq K] (X : Set (Sigma Γ)) (q : TM2.Stmt Γ Λ σ) : pushSet q ⊆ X →
    ∀ (v : σ) (S : ∀ k, List (Γ k)), (∀ k, ∀ g ∈ S k, (⟨k, g⟩ : Sigma Γ) ∈ X) →
    ∀ k, ∀ g ∈ (TM2.stepAux q v S).stk k, (⟨k, g⟩ : Sigma Γ) ∈ X := by
  induction q with
  | push k' f q ih =>
    intro hX v S hS
    simp only [TM2.stepAux]
    apply ih (fun s hs => hX (Or.inr hs))
    intro k g hg
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hX (Or.inl ⟨v, rfl⟩)
      · exact hS k g hg
    · rw [Function.update_of_ne hk] at hg; exact hS k g hg
  | peek k' f q ih =>
    intro hX v S hS
    simp only [TM2.stepAux]
    exact ih hX _ S hS
  | pop k' f q ih =>
    intro hX v S hS
    simp only [TM2.stepAux]
    apply ih hX
    intro k g hg
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self] at hg
      exact hS k g (List.mem_of_mem_tail hg)
    · rw [Function.update_of_ne hk] at hg; exact hS k g hg
  | load a q ih =>
    intro hX v S hS
    simp only [TM2.stepAux]
    exact ih hX _ S hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hX v S hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ (fun s hs => hX (Or.inr hs)) v S hS
    · exact ih₁ (fun s hs => hX (Or.inl hs)) v S hS
  | goto f => intro hX v S hS; exact hS
  | halt => intro hX v S hS; exact hS

/-- One step of the machine; a halted configuration stays where it is. -/
def step' [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  (TM2.step M c).getD c

lemma step'_none [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    step' M ⟨none, v, S⟩ = ⟨none, v, S⟩ := rfl

lemma step'_some [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    step' M ⟨some l, v, S⟩ = TM2.stepAux (M l) v S := rfl

/-- The part of a configuration that one step can see: control and the top `D` cells. -/
def topc (D : ℕ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).take D⟩

lemma step'_glue [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, depth (M l) ≤ D)
    (c : TM2.Cfg Γ Λ σ) :
    step' M c = ⟨(step' M (topc D c)).l, (step' M (topc D c)).var,
      fun k => (step' M (topc D c)).stk k ++ (c.stk k).drop D⟩ := by
  obtain ⟨l, v, S⟩ := c
  have hS : S = fun k => (S k).take D ++ (S k).drop D :=
    funext fun k => (List.take_append_drop D (S k)).symm
  cases l with
  | none =>
    show (⟨none, v, S⟩ : TM2.Cfg Γ Λ σ) = ⟨none, v, fun k => (S k).take D ++ (S k).drop D⟩
    rw [← hS]
  | some l =>
    show TM2.stepAux (M l) v S =
      ⟨(TM2.stepAux (M l) v fun k => (S k).take D).l, (TM2.stepAux (M l) v fun k => (S k).take D).var,
        fun k => (TM2.stepAux (M l) v fun k => (S k).take D).stk k ++ (S k).drop D⟩
    conv_lhs => rw [hS]
    exact stepAux_append (M l) v _ _ (fun k => by
      rcases Nat.le_total D (S k).length with h | h
      · left; rw [List.length_take, min_eq_left h]; exact hD l
      · right; exact List.drop_eq_nil_of_le h)

lemma length_step' [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, depth (M l) ≤ D)
    (c : TM2.Cfg Γ Λ σ) (k : K) : ((step' M c).stk k).length ≤ (c.stk k).length + D := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => show (S k).length ≤ (S k).length + D; omega
  | some l =>
    show ((TM2.stepAux (M l) v S).stk k).length ≤ (S k).length + D
    exact (length_stepAux (M l) v S k).trans (by have := hD l; omega)

lemma syms_step' [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (X : Set (Sigma Γ)) (hX : ∀ l, pushSet (M l) ⊆ X)
    (c : TM2.Cfg Γ Λ σ) (hc : ∀ k, ∀ g ∈ c.stk k, (⟨k, g⟩ : Sigma Γ) ∈ X) :
    ∀ k, ∀ g ∈ (step' M c).stk k, (⟨k, g⟩ : Sigma Γ) ∈ X := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => exact hc
  | some l => exact stepAux_syms X (M l) (hX l) v S hc

lemma topc_ext (D : ℕ) (c₁ c₂ : TM2.Cfg Γ Λ σ) (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, ∀ j < D, (c₁.stk k)[j]? = (c₂.stk k)[j]?) : topc D c₁ = topc D c₂ := by
  obtain ⟨l₁, v₁, S₁⟩ := c₁
  obtain ⟨l₂, v₂, S₂⟩ := c₂
  have hl' : l₁ = l₂ := hl
  have hv' : v₁ = v₂ := hv
  subst hl' hv'
  have hst : (fun k => (S₁ k).take D) = fun k => (S₂ k).take D := by
    funext k
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hj
    · exact hs k j hj
    · rfl
  show (⟨l₁, v₁, fun k => (S₁ k).take D⟩ : TM2.Cfg Γ Λ σ) = ⟨l₁, v₁, fun k => (S₂ k).take D⟩
  rw [hst]

lemma local_ctl [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, depth (M l) ≤ D)
    (c₁ c₂ : TM2.Cfg Γ Λ σ) (h : topc D c₁ = topc D c₂) :
    (step' M c₁).l = (step' M c₂).l ∧ (step' M c₁).var = (step' M c₂).var := by
  rw [step'_glue M D hD c₁, step'_glue M D hD c₂, h]
  exact ⟨rfl, rfl⟩

lemma local_sym [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, depth (M l) ≤ D)
    (c₁ c₂ : TM2.Cfg Γ Λ σ) (h : topc D c₁ = topc D c₂) (k : K) (i : ℕ)
    (hw : ∀ j, i ≤ j + D → j ≤ i + D → (c₁.stk k)[j]? = (c₂.stk k)[j]?) :
    ((step' M c₁).stk k)[i]? = ((step' M c₂).stk k)[i]? := by
  rw [step'_glue M D hD c₁, step'_glue M D hD c₂, h]
  show ((step' M (topc D c₂)).stk k ++ (c₁.stk k).drop D)[i]? =
    ((step' M (topc D c₂)).stk k ++ (c₂.stk k).drop D)[i]?
  have hU : ((step' M (topc D c₂)).stk k).length ≤ 2 * D := by
    have h1 := length_step' M D hD (topc D c₂) k
    have h2 : ((topc D c₂).stk k).length ≤ D := by
      show ((c₂.stk k).take D).length ≤ D
      rw [List.length_take]; exact min_le_left _ _
    omega
  rcases Nat.lt_or_ge i ((step' M (topc D c₂)).stk k).length with hi | hi
  · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · rw [List.getElem?_append_right hi, List.getElem?_append_right hi, List.getElem?_drop,
      List.getElem?_drop]
    exact hw _ (by omega) (by omega)

/- Observable bits -/

/-- Equality test by excluded middle. -/
noncomputable def beqc {α : Type} (a b : α) : Bool :=
  @decide (a = b) (Classical.propDecidable _)

lemma beqc_iff {α : Type} (a b : α) : beqc a b = true ↔ a = b := by
  unfold beqc
  exact @decide_eq_true_iff (a = b) (Classical.propDecidable _)

lemma eq_of_beqc_all {α : Type} (L : List α) (a b : α) (ha : a ∈ L)
    (h : ∀ x ∈ L, beqc a x = beqc b x) : a = b := by
  have h1 := h a ha
  rw [(beqc_iff a a).2 rfl] at h1
  exact ((beqc_iff b a).1 h1.symm).symm

/-- Index of a tracked bit: a value of the control, or a value of cell `i` of stack `k`. -/
abbrev Bit (K : Type) (Γ : K → Type) (Λ σ : Type) : Type :=
  (Option Λ × σ) ⊕ (K × ℕ × Option (Sigma Γ))

/-- The one-hot observables of a configuration. -/
noncomputable def obs (c : TM2.Cfg Γ Λ σ) : Bit K Γ Λ σ → Bool
  | Sum.inl a => beqc (c.l, c.var) a
  | Sum.inr x => beqc (((c.stk x.1)[x.2.1]?).map (Sigma.mk x.1)) x.2.2

/-- All control bits and the stack bits of the cells below `W`. -/
def topBits (ctlL : List (Option Λ × σ)) (KL : List K) (symL : List (Option (Sigma Γ)))
    (W : ℕ) : List (Bit K Γ Λ σ) :=
  ctlL.map Sum.inl ++ (KL ×ˢ (List.range W ×ˢ symL)).map Sum.inr

/-- The stack bits of stack `k` in the cells `i - D .. i + D` below `W`. -/
def winBits (k : K) (i D W : ℕ) (symL : List (Option (Sigma Γ))) : List (Bit K Γ Λ σ) :=
  ((((List.range (2 * D + 1)).map fun j => i + j - D).filter fun j => j < W) ×ˢ symL).map
    fun x => Sum.inr (k, x.1, x.2)

lemma mem_topBits_inl (ctlL : List (Option Λ × σ)) (KL : List K)
    (symL : List (Option (Sigma Γ))) (W : ℕ) (a : Option Λ × σ) :
    (Sum.inl a : Bit K Γ Λ σ) ∈ topBits ctlL KL symL W ↔ a ∈ ctlL := by
  simp [topBits]

lemma mem_topBits_inr (ctlL : List (Option Λ × σ)) (KL : List K)
    (symL : List (Option (Sigma Γ))) (W : ℕ) (k : K) (j : ℕ) (s : Option (Sigma Γ)) :
    (Sum.inr (k, j, s) : Bit K Γ Λ σ) ∈ topBits ctlL KL symL W ↔ k ∈ KL ∧ j < W ∧ s ∈ symL := by
  simp [topBits]

lemma length_topBits (ctlL : List (Option Λ × σ)) (KL : List K)
    (symL : List (Option (Sigma Γ))) (W : ℕ) :
    (topBits ctlL KL symL W : List (Bit K Γ Λ σ)).length =
      ctlL.length + KL.length * (W * symL.length) := by
  simp [topBits, List.length_product]

lemma topBits_mono (ctlL : List (Option Λ × σ)) (KL : List K)
    (symL : List (Option (Sigma Γ))) {D W : ℕ} (hDW : D ≤ W) (b : Bit K Γ Λ σ)
    (hb : b ∈ topBits ctlL KL symL D) : b ∈ topBits ctlL KL symL W := by
  rcases b with a | ⟨k, j, s⟩
  · rw [mem_topBits_inl] at hb ⊢; exact hb
  · rw [mem_topBits_inr] at hb ⊢; exact ⟨hb.1, by omega, hb.2.2⟩

lemma length_winBits (k : K) (i D W : ℕ) (symL : List (Option (Sigma Γ))) :
    (winBits k i D W symL : List (Bit K Γ Λ σ)).length ≤ (2 * D + 1) * symL.length := by
  unfold winBits
  rw [List.length_map, List.length_product]
  refine Nat.mul_le_mul_right _ ?_
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map, List.length_range]

lemma mem_winBits (k : K) (i D W : ℕ) (symL : List (Option (Sigma Γ))) (j : ℕ)
    (s : Option (Sigma Γ)) (h1 : i ≤ j + D) (h2 : j ≤ i + D) (h3 : j < W) (hs : s ∈ symL) :
    (Sum.inr (k, j, s) : Bit K Γ Λ σ) ∈ winBits k i D W symL := by
  unfold winBits
  refine List.mem_map.2 ⟨(j, s), ?_, rfl⟩
  refine List.pair_mem_product.2 ⟨?_, hs⟩
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨j + D - i, List.mem_range.2 (by omega), by omega⟩, ?_⟩
  simpa using h3

lemma winBits_sub (ctlL : List (Option Λ × σ)) (KL : List K) (hKL : ∀ k, k ∈ KL)
    (symL : List (Option (Sigma Γ))) (k : K) (i D W : ℕ) (b : Bit K Γ Λ σ)
    (hb : b ∈ winBits k i D W symL) : b ∈ topBits ctlL KL symL W := by
  unfold winBits at hb
  obtain ⟨⟨j, s⟩, hjs, rfl⟩ := List.mem_map.1 hb
  obtain ⟨hj, hs⟩ := List.pair_mem_product.1 hjs
  have hjW : j < W := by simpa using (List.mem_filter.1 hj).2
  exact (mem_topBits_inr ctlL KL symL W k j s).2 ⟨hKL k, hjW, hs⟩

lemma sym_mem (X : Set (Sigma Γ)) (XL : List (Sigma Γ)) (hXL : ∀ s ∈ X, s ∈ XL)
    (c : TM2.Cfg Γ Λ σ) (hc : ∀ k, ∀ g ∈ c.stk k, (⟨k, g⟩ : Sigma Γ) ∈ X) (k : K) (j : ℕ) :
    ((c.stk k)[j]?).map (Sigma.mk k) ∈ none :: XL.map some := by
  cases hg : (c.stk k)[j]? with
  | none => simp
  | some g =>
    have hmem : g ∈ c.stk k := List.mem_of_getElem? hg
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hXL _ (hc k g hmem), rfl⟩)

/-- Agreement on the control bits and the bits of the top `D` cells gives equal visible parts. -/
lemma topc_of_bits (D : ℕ) (X : Set (Sigma Γ)) (ctlL : List (Option Λ × σ))
    (hctl : ∀ a, a ∈ ctlL) (KL : List K) (hKL : ∀ k, k ∈ KL) (XL : List (Sigma Γ))
    (hXL : ∀ s ∈ X, s ∈ XL) (c₁ c₂ : TM2.Cfg Γ Λ σ)
    (hc₁ : ∀ k, ∀ g ∈ c₁.stk k, (⟨k, g⟩ : Sigma Γ) ∈ X)
    (h : ∀ b' ∈ topBits ctlL KL (none :: XL.map some) D, obs c₁ b' = obs c₂ b') :
    topc D c₁ = topc D c₂ := by
  have hc : (c₁.l, c₁.var) = (c₂.l, c₂.var) :=
    eq_of_beqc_all ctlL _ _ (hctl _) (fun a _ =>
      h (Sum.inl a) ((mem_topBits_inl ctlL KL _ D a).2 (hctl a)))
  have hsym : ∀ k, ∀ j < D, (c₁.stk k)[j]? = (c₂.stk k)[j]? := by
    intro k j hj
    have h1 := eq_of_beqc_all (none :: XL.map some) (((c₁.stk k)[j]?).map (Sigma.mk k))
      (((c₂.stk k)[j]?).map (Sigma.mk k)) (sym_mem X XL hXL c₁ hc₁ k j)
      (fun s hs => h (Sum.inr (k, j, s)) ((mem_topBits_inr ctlL KL _ D k j s).2 ⟨hKL k, hj, hs⟩))
    exact Option.map_injective sigma_mk_injective h1
  exact topc_ext D c₁ c₂ (congrArg Prod.fst hc) (congrArg Prod.snd hc) hsym

/-- Locality of one machine step at the level of tracked bits. -/
theorem tm_hloc [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, depth (M l) ≤ D)
    (X : Set (Sigma Γ)) (ctlL : List (Option Λ × σ)) (hctl : ∀ a, a ∈ ctlL) (KL : List K)
    (hKL : ∀ k, k ∈ KL) (XL : List (Sigma Γ)) (hXL : ∀ s ∈ X, s ∈ XL) (W : ℕ) (hDW : D ≤ W)
    (b : Bit K Γ Λ σ) (hb : b ∈ topBits ctlL KL (none :: XL.map some) W) :
    ∃ nb : List (Bit K Γ Λ σ),
      nb.length ≤ ctlL.length + KL.length * (D * (XL.length + 1)) + (2 * D + 1) * (XL.length + 1) ∧
      (∀ b' ∈ nb, b' ∈ topBits ctlL KL (none :: XL.map some) W) ∧
      ∀ c₁ c₂ : TM2.Cfg Γ Λ σ,
        ((∀ k, (c₁.stk k).length ≤ W) ∧ ∀ k, ∀ g ∈ c₁.stk k, (⟨k, g⟩ : Sigma Γ) ∈ X) →
        ((∀ k, (c₂.stk k).length ≤ W) ∧ ∀ k, ∀ g ∈ c₂.stk k, (⟨k, g⟩ : Sigma Γ) ∈ X) →
        (∀ b' ∈ nb, obs c₁ b' = obs c₂ b') → obs (step' M c₁) b = obs (step' M c₂) b := by
  have hlenS : (none :: XL.map some : List (Option (Sigma Γ))).length = XL.length + 1 := by simp
  rcases b with a | ⟨k, i, s⟩
  · refine ⟨topBits ctlL KL (none :: XL.map some) D, ?_, fun b' hb' =>
      topBits_mono ctlL KL _ hDW b' hb', fun c₁ c₂ h₁ _ hag => ?_⟩
    · rw [length_topBits, hlenS]; omega
    · have ht := topc_of_bits D X ctlL hctl KL hKL XL hXL c₁ c₂ h₁.2 hag
      obtain ⟨e1, e2⟩ := local_ctl M D hD c₁ c₂ ht
      show beqc ((step' M c₁).l, (step' M c₁).var) a = beqc ((step' M c₂).l, (step' M c₂).var) a
      rw [e1, e2]
  · refine ⟨topBits ctlL KL (none :: XL.map some) D ++ winBits k i D W (none :: XL.map some),
      ?_, fun b' hb' => ?_, fun c₁ c₂ h₁ h₂ hag => ?_⟩
    · have h1 := length_winBits (Λ := Λ) (σ := σ) k i D W (none :: XL.map some)
      rw [List.length_append, length_topBits, hlenS]
      rw [hlenS] at h1
      omega
    · rcases List.mem_append.1 hb' with hb' | hb'
      · exact topBits_mono ctlL KL _ hDW b' hb'
      · exact winBits_sub ctlL KL hKL _ k i D W b' hb'
    · have ht := topc_of_bits D X ctlL hctl KL hKL XL hXL c₁ c₂ h₁.2
        (fun b' hb' => hag b' (List.mem_append_left _ hb'))
      have hs := local_sym M D hD c₁ c₂ ht k i (fun j hj1 hj2 => by
        rcases Nat.lt_or_ge j W with hjW | hjW
        · have h1 := eq_of_beqc_all (none :: XL.map some) (((c₁.stk k)[j]?).map (Sigma.mk k))
            (((c₂.stk k)[j]?).map (Sigma.mk k)) (sym_mem X XL hXL c₁ h₁.2 k j)
            (fun s' hs' => hag (Sum.inr (k, j, s'))
              (List.mem_append_right _ (mem_winBits k i D W _ j s' hj1 hj2 hjW hs')))
          exact Option.map_injective sigma_mk_injective h1
        · rw [List.getElem?_eq_none (by have := h₁.1 k; omega),
            List.getElem?_eq_none (by have := h₂.1 k; omega)])
      show beqc ((((step' M c₁).stk k)[i]?).map (Sigma.mk k)) s =
        beqc ((((step' M c₂).stk k)[i]?).map (Sigma.mk k)) s
      rw [hs]

/- Part 3: the simulation -/

/-- `T` steps of a stack machine, started from configurations whose bits each depend on at
most one input, are computed by a gate list of the stated size. -/
theorem sim_circuit {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (D : ℕ) (hD : ∀ l, depth (M l) ≤ D)
    (X : Set (Sigma Γ)) (hX : ∀ l, pushSet (M l) ⊆ X)
    (ctlL : List (Option Λ × σ)) (hctl : ∀ a, a ∈ ctlL) (KL : List K) (hKL : ∀ k, k ∈ KL)
    (XL : List (Sigma Γ)) (hXL : ∀ s ∈ X, s ∈ XL)
    (n : ℕ) (init : (Fin n → Bool) → TM2.Cfg Γ Λ σ) (H₀ T : ℕ)
    (hlen : ∀ z k, ((init z).stk k).length ≤ H₀)
    (hsym : ∀ z k, ∀ g ∈ (init z).stk k, (⟨k, g⟩ : Sigma Γ) ∈ X)
    (hinit : ∀ b : Bit K Γ Λ σ, ∃ ys : List ((Fin n → Bool) → Bool), ys.length ≤ 1 ∧
      (∀ f ∈ ys, ∃ i : Fin n, f = fun z => z i) ∧
      ∀ z z', (∀ f ∈ ys, f z = f z') → obs (init z) b = obs (init z') b)
    (bout : Bit K Γ Λ σ)
    (hbout : bout ∈ topBits ctlL KL (none :: XL.map some) (H₀ + D * T + D)) :
    ∃ p, WF (n + 1) p ∧
      p.length ≤ (T + 1) * ((ctlL.length + KL.length * ((H₀ + D * T + D) * (XL.length + 1))) *
        (5 * 2 ^ (ctlL.length + KL.length * (D * (XL.length + 1)) +
          (2 * D + 1) * (XL.length + 1) + 1))) ∧
      Av n p (fun z => obs ((step' M)^[T] (init z)) bout) := by
  generalize hW : H₀ + D * T + D = W at hbout ⊢
  generalize hc : ctlL.length + KL.length * (D * (XL.length + 1)) +
    (2 * D + 1) * (XL.length + 1) = c
  have hlenS : (none :: XL.map some : List (Option (Sigma Γ))).length = XL.length + 1 := by simp
  obtain ⟨p₀, e₀, h₀⟩ := ext_targets n (c + 1)
    ((topBits ctlL KL (none :: XL.map some) W).map fun b z => obs (init z) b) [] trivial (by
      intro y hy
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
      obtain ⟨ys, hys1, hys2, hys3⟩ := hinit b
      refine ⟨ys, by omega, fun f hf => ?_, hys3⟩
      obtain ⟨i, rfl⟩ := hys2 f hf
      exact av_input n [] i)
  obtain ⟨p, e, _, hav⟩ := layered (n := n) obs (step' M)
    (fun t c' => (∀ k, (c'.stk k).length ≤ H₀ + D * t) ∧
      ∀ k, ∀ g ∈ c'.stk k, (⟨k, g⟩ : Sigma Γ) ∈ X)
    (topBits ctlL KL (none :: XL.map some) W) (c + 1) T
    (fun t s _ hs => ⟨fun k => by
        have h1 := length_step' M D hD s k
        have h2 := hs.1 k
        rw [Nat.mul_add, Nat.mul_one]; omega, syms_step' M X hX s hs.2⟩)
    (fun t ht b hb => by
      obtain ⟨nb, hnb1, hnb2, hnb3⟩ :=
        tm_hloc M D hD X ctlL hctl KL hKL XL hXL W (by omega) b hb
      have hle : H₀ + D * t ≤ W := by
        have : D * t ≤ D * T := Nat.mul_le_mul_left D (by omega)
        omega
      exact ⟨nb, by omega, hnb2, fun s₁ s₂ hs₁ hs₂ hag =>
        hnb3 s₁ s₂ ⟨fun k => (hs₁.1 k).trans hle, hs₁.2⟩ ⟨fun k => (hs₂.1 k).trans hle, hs₂.2⟩
          hag⟩)
    init (fun z => ⟨fun k => by simpa using hlen z k, hsym z⟩) p₀ e₀.1
    (fun b hb => h₀ _ (List.mem_map.2 ⟨b, hb, rfl⟩)) T (le_refl _)
  refine ⟨p, e.1, ?_, hav bout hbout⟩
  have h1 := e₀.length_le
  have h2 := e.length_le
  rw [List.length_map, length_topBits, hlenS] at h1
  rw [length_topBits, hlenS] at h2
  rw [List.length_nil, Nat.zero_add] at h1
  rw [Nat.add_mul, Nat.one_mul]
  calc p.length ≤ p₀.length + T * ((ctlL.length + KL.length * (W * (XL.length + 1))) *
        (5 * 2 ^ (c + 1))) := h2
    _ ≤ (ctlL.length + KL.length * (W * (XL.length + 1))) * (5 * 2 ^ (c + 1)) +
        T * ((ctlL.length + KL.length * (W * (XL.length + 1))) * (5 * 2 ^ (c + 1))) :=
      Nat.add_le_add_right h1 _
    _ = _ := Nat.add_comm _ _

/- Running to the halting configuration -/

lemma iterate_bind_none {C : Type} (f : C → Option C) (m : ℕ) :
    (flip bind f)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_reach {C : Type} (f : C → C) (c c' : C) (m T : ℕ) (hm : m ≤ T)
    (h1 : f^[m] c = c') (hfix : f c' = c') : f^[T] c = c' := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + m := ⟨T - m, by omega⟩
  rw [Function.iterate_add_apply, h1, Function.iterate_fixed hfix]

lemma iterate_getD {C : Type} (f : C → Option C) : ∀ (m : ℕ) (c c' : C),
    (flip bind f)^[m] (some c) = some c' → (fun c => (f c).getD c)^[m] c = c' := by
  intro m
  induction m with
  | zero => intro c c' h; exact Option.some.inj h
  | succ m ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h ⊢
    have hb : flip bind f (some c) = f c := rfl
    rw [hb] at h
    cases hf : f c with
    | none => rw [hf, iterate_bind_none] at h; cases h
    | some c₁ =>
      rw [hf] at h
      have h3 := ih c₁ c' h
      simp only [Option.getD_some]
      exact h3

/- Polynomially bounded functions -/

/-- `f n ≤ C * (n + 1) ^ d` for some constants. -/
def PB (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ n, f n ≤ C * (n + 1) ^ d

lemma PB.const (c : ℕ) : PB (fun _ => c) := ⟨c, 0, fun n => by simp⟩

lemma PB.id : PB (fun n => n) := ⟨1, 1, fun n => by simp⟩

lemma PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n + g n) := by
  obtain ⟨C, d, hf⟩ := hf
  obtain ⟨C', d', hg⟩ := hg
  refine ⟨C + C', d + d', fun n => ?_⟩
  have h1 : (n + 1) ^ d ≤ (n + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 1) ^ d' ≤ (n + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  calc f n + g n ≤ C * (n + 1) ^ d + C' * (n + 1) ^ d' := Nat.add_le_add (hf n) (hg n)
    _ ≤ C * (n + 1) ^ (d + d') + C' * (n + 1) ^ (d + d') :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + C') * (n + 1) ^ (d + d') := by ring

lemma PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun n => f n * g n) := by
  obtain ⟨C, d, hf⟩ := hf
  obtain ⟨C', d', hg⟩ := hg
  refine ⟨C * C', d + d', fun n => ?_⟩
  calc f n * g n ≤ (C * (n + 1) ^ d) * (C' * (n + 1) ^ d') := Nat.mul_le_mul (hf n) (hg n)
    _ = C * C' * (n + 1) ^ (d + d') := by rw [pow_add]; ring

lemma PB.pow {f : ℕ → ℕ} (hf : PB f) (k : ℕ) : PB (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using PB.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

lemma PB.comp_poly (p : Polynomial ℕ) {f : ℕ → ℕ} (hf : PB f) : PB (fun n => p.eval (f n)) := by
  refine Polynomial.induction_on' p (fun p q hp hq => ?_) (fun k a => ?_)
  · simpa [Polynomial.eval_add] using hp.add hq
  · simpa [Polynomial.eval_monomial] using (PB.const a).mul (hf.pow k)

lemma PB.final {f : ℕ → ℕ} (hf : PB f) : ∃ d : ℕ, ∀ n, f n ≤ n ^ d + d := by
  obtain ⟨C, d, hf⟩ := hf
  refine ⟨C + 2 * d + C * 2 ^ d, fun n => (hf n).trans ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : (n + 1) ^ d ≤ 2 ^ d := Nat.pow_le_pow_left (by omega) d
    exact (Nat.mul_le_mul_left C h1).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have h1 : C ≤ n ^ C := (Nat.lt_two_pow_self (n := C)).le.trans (Nat.pow_le_pow_left hn C)
    have h2 : n + 1 ≤ n ^ 2 := by nlinarith
    have h3 : (n + 1) ^ d ≤ n ^ (2 * d) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h2 d
    calc C * (n + 1) ^ d ≤ n ^ C * n ^ (2 * d) := Nat.mul_le_mul h1 h3
      _ = n ^ (C + 2 * d) := (pow_add n C (2 * d)).symm
      _ ≤ n ^ (C + 2 * d + C * 2 ^ d) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      _ ≤ _ := Nat.le_add_right _ _

/- The encoding of the input -/

lemma enc_list (l : List Bool) :
    (BitstringEncoding.bitEncode l : List Bool) = l.flatMap fun b => [true, b, false] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h1 : (BitstringEncoding.bitEncode (b :: l) : List Bool) =
        [true, b, false] ++ BitstringEncoding.bitEncode l := rfl
    rw [h1, ih, List.flatMap_cons]

lemma enc_pair (x w : List Bool) :
    (BitstringEncoding.bitEncode (x, w) : List Bool) =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++
        w.flatMap fun b => [true, b, false] := by
  rw [← enc_list w]; rfl

lemma length_triple (l : List Bool) :
    (l.flatMap fun b => [true, b, false]).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

lemma enc_length (x : List Bool) (z : Fin x.length → Bool) :
    (BitstringEncoding.bitEncode (x, List.ofFn z) : List Bool).length = 9 * x.length + 1 := by
  rw [enc_pair, List.length_append, BitstringEncoding.length_delimit, enc_list, length_triple,
    length_triple, List.length_ofFn]
  omega

lemma getElem?_triple (l : List Bool) : ∀ j : ℕ,
    (l.flatMap fun b => [true, b, false])[j]? =
      (l[j / 3]?).map fun b => if j % 3 = 0 then true else if j % 3 = 1 then b else false := by
  induction l with
  | nil => intro j; simp
  | cons b l ih =>
    intro j
    rw [List.flatMap_cons]
    rcases j with _ | _ | _ | j
    · simp
    · simp
    · simp
    · have h1 : ([true, b, false] ++ l.flatMap fun b => [true, b, false])[j + 1 + 1 + 1]? =
          (l.flatMap fun b => [true, b, false])[j]? := by
        rw [List.getElem?_append_right (by simp)]; simp
      rw [h1, ih j, show j + 1 + 1 + 1 = j + 3 by omega, Nat.add_div_right j (by norm_num),
        Nat.add_mod_right, List.getElem?_cons_succ]

/-- Every position of the encoded input depends on at most one bit of the random string. -/
lemma input_dep (x : List Bool) (n j : ℕ) :
    ∃ ys : List ((Fin n → Bool) → Bool), ys.length ≤ 1 ∧
      (∀ f ∈ ys, ∃ i : Fin n, f = fun z => z i) ∧
      ∀ z z' : Fin n → Bool, (∀ f ∈ ys, f z = f z') →
        (BitstringEncoding.bitEncode (x, List.ofFn z) : List Bool)[j]? =
          (BitstringEncoding.bitEncode (x, List.ofFn z') : List Bool)[j]? := by
  rcases Nat.lt_or_ge j (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length with
    hj | hj
  · refine ⟨[], by simp, by simp, fun z z' _ => ?_⟩
    rw [enc_pair, enc_pair, List.getElem?_append_left hj, List.getElem?_append_left hj]
  · by_cases hi : (j - (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)).length) / 3 < n
    · refine ⟨[fun z => z ⟨_, hi⟩], by simp, fun f hf => ⟨⟨_, hi⟩, by simpa using hf⟩,
        fun z z' hzz => ?_⟩
      have hz : z ⟨_, hi⟩ = z' ⟨_, hi⟩ := hzz _ (List.mem_singleton.2 rfl)
      rw [enc_pair, enc_pair, List.getElem?_append_right hj, List.getElem?_append_right hj,
        getElem?_triple, getElem?_triple, List.getElem?_ofFn, List.getElem?_ofFn, dif_pos hi,
        dif_pos hi, hz]
    · refine ⟨[], by simp, by simp, fun z z' _ => ?_⟩
      rw [enc_pair, enc_pair, List.getElem?_append_right hj, List.getElem?_append_right hj,
        getElem?_triple, getElem?_triple, List.getElem?_ofFn, List.getElem?_ofFn, dif_neg hi,
        dif_neg hi]

/- Start and halting configurations -/

lemma initList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    TM2.Cfg.stk (initList tm s) tm.k₀ = s := by
  show dite (tm.k₀ = tm.k₀) _ _ = s
  rw [dif_pos rfl]; rfl

lemma initList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) (hk : k ≠ tm.k₀) :
    TM2.Cfg.stk (initList tm s) k = [] := by
  show dite (k = tm.k₀) _ _ = []
  rw [dif_neg hk]

lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    TM2.Cfg.stk (haltList tm s) tm.k₁ = s := by
  show dite (tm.k₁ = tm.k₁) _ _ = s
  rw [dif_pos rfl]; rfl

/-- After the time bound the tracked bit "the top of the output stack is the symbol for
`true`" is the output of the machine. -/
lemma final_obs (tm : FinTM2) (oA : tm.Γ tm.k₁ ≃ Bool) (T : ℕ) (r : Bool)
    (s : List (tm.Γ tm.k₀))
    (E : TM2OutputsInTime tm s (some (List.map oA.invFun (BitstringEncoding.bitEncode r))) T) :
    obs ((step' tm.m)^[T] (initList tm s))
      (Sum.inr (tm.k₁, 0, some ⟨tm.k₁, oA.invFun true⟩)) = r := by
  have E' : StateTransition.EvalsToInTime tm.step (initList tm s)
      (some (haltList tm (List.map oA.invFun [r]))) T := E
  have h1 : (step' tm.m)^[E'.steps] (initList tm s) = haltList tm (List.map oA.invFun [r]) :=
    iterate_getD tm.step E'.steps _ _ E'.evals_in_steps
  have hfix : step' tm.m (haltList tm (List.map oA.invFun [r])) =
      haltList tm (List.map oA.invFun [r]) := rfl
  have h2 : (step' tm.m)^[T] (initList tm s) = haltList tm (List.map oA.invFun [r]) :=
    iterate_reach (step' tm.m) _ _ E'.steps T E'.steps_le_m h1 hfix
  rw [h2]
  show beqc ((TM2.Cfg.stk (haltList tm (List.map oA.invFun [r])) tm.k₁)[0]?.map (Sigma.mk tm.k₁))
    (some ⟨tm.k₁, oA.invFun true⟩) = r
  rw [haltList_stk_self]
  show beqc (some (⟨tm.k₁, oA.invFun r⟩ : Sigma tm.Γ)) (some ⟨tm.k₁, oA.invFun true⟩) = r
  cases r
  · rw [Bool.eq_false_iff]
    intro hb
    rw [beqc_iff] at hb
    have h3 := sigma_mk_injective (Option.some.inj hb)
    have h4 : false = true := oA.symm.injective h3
    cases h4
  · exact (beqc_iff _ _).2 rfl

/-- The start configuration on `x` with random string `z`. -/
def startCfg (tm : FinTM2) (iA : tm.Γ tm.k₀ ≃ Bool) (x : List Bool) (n : ℕ)
    (z : Fin n → Bool) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
  initList tm (List.map iA.invFun (BitstringEncoding.bitEncode (x, List.ofFn z)))

/-- A polynomial-time machine for `R` gives, for every `x`, a gate list of polynomial
length computing `z ↦ R (x, z)` on strings of length `|x|`. -/
theorem fin_circuit (tm : FinTM2) (iA : tm.Γ tm.k₀ ≃ Bool) (oA : tm.Γ tm.k₁ ≃ Bool)
    (time : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hout : ∀ a : List Bool × List Bool,
      TM2OutputsInTime tm (List.map iA.invFun (BitstringEncoding.bitEncode a))
        (some (List.map oA.invFun (BitstringEncoding.bitEncode (R a))))
        (time.eval (BitstringEncoding.bitEncode a : List Bool).length)) :
    ∃ F : ℕ → ℕ, PB F ∧ ∀ x : List Bool, ∃ p, WF (x.length + 1) p ∧ p.length ≤ F x.length ∧
      Av x.length p (fun z => R (x, List.ofFn z)) := by
  have : Fintype tm.K := tm.kFin
  have : Fintype tm.Λ := tm.ΛFin
  have : Fintype tm.σ := tm.σFin
  have : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  obtain ⟨KL, hKL⟩ : ∃ KL : List tm.K, ∀ k, k ∈ KL :=
    ⟨Finset.univ.toList, fun k => Finset.mem_toList.2 (Finset.mem_univ k)⟩
  obtain ⟨ctlL, hctl⟩ : ∃ L : List (Option tm.Λ × tm.σ), ∀ a, a ∈ L :=
    ⟨Finset.univ.toList, fun a => Finset.mem_toList.2 (Finset.mem_univ a)⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ l, depth (tm.m l) ≤ D :=
    ⟨Finset.univ.sup fun l => depth (tm.m l), fun l =>
      Finset.le_sup (f := fun l => depth (tm.m l)) (Finset.mem_univ l)⟩
  obtain ⟨X, hX1, hX2, hX3, hXfin⟩ : ∃ X : Set (Sigma tm.Γ), (∀ l, pushSet (tm.m l) ⊆ X) ∧
      (∀ g : tm.Γ tm.k₀, (⟨tm.k₀, g⟩ : Sigma tm.Γ) ∈ X) ∧
      (⟨tm.k₁, oA.invFun true⟩ : Sigma tm.Γ) ∈ X ∧ X.Finite :=
    ⟨(⋃ l, pushSet (tm.m l)) ∪ Set.range (fun g : tm.Γ tm.k₀ => (⟨tm.k₀, g⟩ : Sigma tm.Γ)) ∪
        {⟨tm.k₁, oA.invFun true⟩},
      fun l s hs => Or.inl (Or.inl (Set.mem_iUnion.2 ⟨l, hs⟩)), fun g => Or.inl (Or.inr ⟨g, rfl⟩),
      Or.inr rfl,
      ((Set.finite_iUnion fun l => pushSet_finite (tm.m l)).union (Set.finite_range _)).union
        (Set.finite_singleton _)⟩
  obtain ⟨XL, hXL⟩ : ∃ XL : List (Sigma tm.Γ), ∀ s ∈ X, s ∈ XL :=
    ⟨hXfin.toFinset.toList, fun s hs => Finset.mem_toList.2 (hXfin.mem_toFinset.2 hs)⟩
  refine ⟨fun n => (time.eval (9 * n + 1) + 1) *
      ((ctlL.length + KL.length * ((9 * n + 1 + D * time.eval (9 * n + 1) + D) * (XL.length + 1))) *
        (5 * 2 ^ (ctlL.length + KL.length * (D * (XL.length + 1)) +
          (2 * D + 1) * (XL.length + 1) + 1))), ?_, fun x => ?_⟩
  · have hlin : PB (fun n => 9 * n + 1) := ((PB.const 9).mul PB.id).add (PB.const 1)
    have hT : PB (fun n => time.eval (9 * n + 1)) := PB.comp_poly time hlin
    exact (hT.add (PB.const 1)).mul (((PB.const _).add ((PB.const _).mul
      (((hlin.add ((PB.const D).mul hT)).add (PB.const D)).mul (PB.const _)))).mul (PB.const _))
  · have hlen0 : ∀ (z : Fin x.length → Bool) (k : tm.K),
        ((startCfg tm iA x x.length z).stk k).length ≤ 9 * x.length + 1 := by
      intro z k
      by_cases hk : k = tm.k₀
      · subst hk
        show (TM2.Cfg.stk (initList tm _) tm.k₀).length ≤ _
        rw [initList_stk_self, List.length_map, enc_length]
      · show (TM2.Cfg.stk (initList tm _) k).length ≤ _
        rw [initList_stk_ne tm _ k hk]; simp
    have hsym0 : ∀ (z : Fin x.length → Bool) (k : tm.K),
        ∀ g ∈ (startCfg tm iA x x.length z).stk k, (⟨k, g⟩ : Sigma tm.Γ) ∈ X := by
      intro z k g hg
      by_cases hk : k = tm.k₀
      · subst hk; exact hX2 g
      · have hg' : g ∈ TM2.Cfg.stk (initList tm (List.map iA.invFun
            (BitstringEncoding.bitEncode (x, List.ofFn z)))) k := hg
        rw [initList_stk_ne tm _ k hk] at hg'
        simp at hg'
    have hinit0 : ∀ b : Bit tm.K tm.Γ tm.Λ tm.σ, ∃ ys : List ((Fin x.length → Bool) → Bool),
        ys.length ≤ 1 ∧ (∀ f ∈ ys, ∃ i : Fin x.length, f = fun z => z i) ∧
        ∀ z z', (∀ f ∈ ys, f z = f z') →
          obs (startCfg tm iA x x.length z) b = obs (startCfg tm iA x x.length z') b := by
      intro b
      rcases b with a | ⟨k, j, s⟩
      · exact ⟨[], by simp, by simp, fun z z' _ => rfl⟩
      · by_cases hk : k = tm.k₀
        · subst hk
          obtain ⟨ys, h1, h2, h3⟩ := input_dep x x.length j
          refine ⟨ys, h1, h2, fun z z' hzz => ?_⟩
          show beqc ((TM2.Cfg.stk (initList tm (List.map iA.invFun
              (BitstringEncoding.bitEncode (x, List.ofFn z)))) tm.k₀)[j]?.map (Sigma.mk tm.k₀)) s =
            beqc ((TM2.Cfg.stk (initList tm (List.map iA.invFun
              (BitstringEncoding.bitEncode (x, List.ofFn z')))) tm.k₀)[j]?.map (Sigma.mk tm.k₀)) s
          rw [initList_stk_self, initList_stk_self, List.getElem?_map, List.getElem?_map,
            h3 z z' hzz]
        · refine ⟨[], by simp, by simp, fun z z' _ => ?_⟩
          show beqc ((TM2.Cfg.stk (initList tm (List.map iA.invFun
              (BitstringEncoding.bitEncode (x, List.ofFn z)))) k)[j]?.map (Sigma.mk k)) s =
            beqc ((TM2.Cfg.stk (initList tm (List.map iA.invFun
              (BitstringEncoding.bitEncode (x, List.ofFn z')))) k)[j]?.map (Sigma.mk k)) s
          rw [initList_stk_ne tm _ k hk, initList_stk_ne tm _ k hk]
    have hbout : (Sum.inr (tm.k₁, 0, some ⟨tm.k₁, oA.invFun true⟩) : Bit tm.K tm.Γ tm.Λ tm.σ) ∈
        topBits ctlL KL (none :: XL.map some)
          (9 * x.length + 1 + D * time.eval (9 * x.length + 1) + D) :=
      (mem_topBits_inr ctlL KL _ _ _ _ _).2 ⟨hKL _, by omega,
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hXL _ hX3, rfl⟩)⟩
    obtain ⟨p, hp, hlen, hav⟩ := sim_circuit tm.m D hD X hX1 ctlL hctl KL hKL XL hXL x.length
      (startCfg tm iA x x.length) (9 * x.length + 1) (time.eval (9 * x.length + 1)) hlen0 hsym0
      hinit0 _ hbout
    refine ⟨p, hp, hlen, ?_⟩
    have hfun : (fun z => obs ((step' tm.m)^[time.eval (9 * x.length + 1)]
        (startCfg tm iA x x.length z)) (Sum.inr (tm.k₁, 0, some ⟨tm.k₁, oA.invFun true⟩))) =
        fun z => R (x, List.ofFn z) := by
      funext z
      have E := hout (x, List.ofFn z)
      rw [enc_length] at E
      exact final_obs tm oA _ _ _ E
    rw [hfun] at hav
    exact hav

end OMA.TMCircuit

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R2_H2_R1.H3 := by
  intro R hR
  obtain ⟨h⟩ := hR
  obtain ⟨F, hF, hcirc⟩ := OMA.TMCircuit.fin_circuit h.tm h.inputAlphabet h.outputAlphabet h.time R
    h.outputsFun
  obtain ⟨d, hd⟩ := OMA.TMCircuit.PB.final (hF.add (OMA.TMCircuit.PB.const 2))
  refine ⟨d, fun x => ?_⟩
  obtain ⟨p, hp, hlen, hav⟩ := hcirc x
  obtain ⟨s, g, hs, hwf, hrun⟩ := OMA.TMCircuit.av_to_circuit x.length p hp _ hav
  exact ⟨s, g, (hs.trans (Nat.add_le_add_right hlen 2)).trans (hd x.length), hwf, hrun⟩
