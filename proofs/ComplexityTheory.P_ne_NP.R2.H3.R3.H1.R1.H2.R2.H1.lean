import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2
import Mathlib

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R2.H1`

Constructs the `|c| + |d| + 3n`-gate multiplexer circuit `e` on `x ++ y ++ z`
(`|x| = n`, `|y| = m`, `|z| = n`) evaluating `run d (if run c y then z else x)`:
1. Embed `c` on the middle slice `y` (`|c|` gates), producing selector wire `s`.
2. For each `i < n`, emit 3 binary gates computing `(s && z[i]) || (!s && x[i])` (`3n` gates).
3. Embed `d` reading its `n` inputs from the `n` mux outputs (`|d|` gates).
-/

namespace OMA.MuxCircuitProof

abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ
abbrev Circ := List Gate × ℕ

def evalStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

def runWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl evalStep w

lemma runWires_length (gs : List Gate) (w : List Bool) :
    (runWires gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runWires]
  | cons g rest ih =>
    simp only [runWires, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]
    simp [evalStep]
    omega

lemma runWires_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    runWires (gs₁ ++ gs₂) w = runWires gs₂ (runWires gs₁ w) := by
  simp [runWires, List.foldl_append]

lemma runWires_getElem?_lt (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < w.length) :
    (runWires gs w)[j]? = w[j]? := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [runWires, List.foldl_cons] at ih ⊢
    have hlt : j < (evalStep w g).length := by simp [evalStep]; omega
    rw [ih (evalStep w g) hlt]
    simp [evalStep, List.getElem?_append_left hj]

lemma runWires_sim (k : ℕ) (gs : List Gate) (inp w₀ : List Bool) (mapW : ℕ → ℕ)
    (hinp : inp.length = k)
    (hvalid : ∀ i (hi : i < gs.length), gs[i].2.1 < k + i ∧ gs[i].2.2 < k + i)
    (hmap_lt : ∀ j < k, mapW j < w₀.length ∧ w₀[mapW j]? = inp[j]?)
    (hmap_ge : ∀ j, k ≤ j → mapW j = w₀.length + (j - k)) :
    ∀ j < k + gs.length,
      (runWires (gs.map fun g => (g.1, mapW g.2.1, mapW g.2.2)) w₀)[mapW j]? =
        (runWires gs inp)[j]? := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro j hj
    simp only [List.length_nil, Nat.add_zero] at hj
    simp only [List.map_nil, runWires, List.foldl_nil]
    exact (hmap_lt j hj).2
  | append_singleton gs g ih =>
    have hvalid_gs : ∀ i (hi : i < gs.length), gs[i].2.1 < k + i ∧ gs[i].2.2 < k + i := by
      intro i hi
      have h := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using h
    have hg : g.2.1 < k + gs.length ∧ g.2.2 < k + gs.length := by
      have h := hvalid gs.length (by simp)
      simpa using h
    have hih := ih hvalid_gs
    set ws := runWires gs inp
    set ws' := runWires (gs.map fun g => (g.1, mapW g.2.1, mapW g.2.2)) w₀
    have hws_len : ws.length = k + gs.length := by
      rw [runWires_length, hinp]
    have hws'_len : ws'.length = w₀.length + gs.length := by
      rw [runWires_length, List.length_map]
    have hbit : g.1 (ws'[mapW g.2.1]?.getD false) (ws'[mapW g.2.2]?.getD false) =
        g.1 (ws[g.2.1]?.getD false) (ws[g.2.2]?.getD false) := by
      rw [hih g.2.1 hg.1, hih g.2.2 hg.2]
    intro j hj
    simp only [List.map_append, List.map_singleton, runWires_append]
    change (evalStep ws' (g.1, mapW g.2.1, mapW g.2.2))[mapW j]? = (evalStep ws g)[j]?
    dsimp only [evalStep]
    rw [hbit]
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < k + gs.length
    · have hmap_j : mapW j < ws'.length := by
        by_cases hjk : j < k
        · exact lt_of_lt_of_le (hmap_lt j hjk).1 (by omega)
        · rw [hmap_ge j (by omega), hws'_len]; omega
      rw [List.getElem?_append_left hmap_j, List.getElem?_append_left (by omega : j < ws.length)]
      exact hih j hlt
    · have hj_eq : j = k + gs.length := by omega
      subst hj_eq
      rw [hmap_ge (k + gs.length) (by omega), show k + gs.length - k = gs.length by omega,
        ← hws'_len, ← hws_len]
      simp

def muxGates (base s m n : ℕ) : ℕ → List Gate
  | 0 => []
  | k + 1 =>
    muxGates base s m n k ++
      [ (fun u v => u && v, s, n + m + k)
      , (fun u v => !u && v, s, k)
      , (fun u v => u || v, base + 3 * k, base + 3 * k + 1) ]

lemma muxGates_length (base s m n k : ℕ) :
    (muxGates base s m n k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [muxGates, ih]
    omega

lemma muxGates_valid (base s m n k : ℕ) (hs : s < base) (hbm : n + m + k ≤ base) :
    ∀ i (hi : i < (muxGates base s m n k).length),
      (muxGates base s m n k)[i].2.1 < base + i ∧
      (muxGates base s m n k)[i].2.2 < base + i := by
  induction k with
  | zero => intro i hi; simp [muxGates] at hi
  | succ k ih =>
    intro i hi
    simp only [muxGates] at hi ⊢
    by_cases hlt : i < (muxGates base s m n k).length
    · rw [List.getElem_append_left hlt]
      exact ih (by omega) i hlt
    · have hlen := muxGates_length base s m n k
      rw [List.getElem_append_right (by omega)]
      have hd : i - (muxGates base s m n k).length < 3 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        omega
      have hi_eq : i = 3 * k + (i - (muxGates base s m n k).length) := by omega
      rcases (show i - (muxGates base s m n k).length = 0 ∨
          i - (muxGates base s m n k).length = 1 ∨
          i - (muxGates base s m n k).length = 2 by omega) with h | h | h
      · simp [h]; omega
      · simp [h]; omega
      · simp [h]; omega

lemma muxGates_eval (base s m n k : ℕ) (w : List Bool) (x z : List Bool) (b : Bool)
    (hw : w.length = base) (hs : s < base) (hws : w[s]? = some b)
    (hxlen : x.length = n) (hzlen : z.length = n) (hkn : k ≤ n) (hbm : n + m + n ≤ base)
    (hwx : ∀ i < n, w[i]? = x[i]?)
    (hwz : ∀ i < n, w[n + m + i]? = z[i]?) :
    ∀ i < k, (runWires (muxGates base s m n k) w)[base + 3 * i + 2]? =
      (if b then z else x)[i]? := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hih := ih (by omega)
    set w1 := runWires (muxGates base s m n k) w
    have hw1_len : w1.length = base + 3 * k := by
      rw [runWires_length, hw, muxGates_length]
    have h_s : w1[s]? = some b := by
      rw [runWires_getElem?_lt _ _ s (by omega), hws]
    have h_zk : w1[n + m + k]? = z[k]? := by
      rw [runWires_getElem?_lt _ _ (n + m + k) (by omega), hwz k (by omega)]
    have h_xk : w1[k]? = x[k]? := by
      rw [runWires_getElem?_lt _ _ k (by omega), hwx k (by omega)]
    have hzk_some : z[k]? = some (z[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hxk_some : x[k]? = some (x[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    set b1 : Bool := b && z[k]'(by omega)
    set b2 : Bool := !b && x[k]'(by omega)
    have hrun3 : runWires (muxGates base s m n (k + 1)) w = w1 ++ [b1, b2, b1 || b2] := by
      simp only [muxGates, runWires_append]
      change runWires _ w1 = _
      simp only [runWires, List.foldl_cons, List.foldl_nil, evalStep]
      rw [h_s, h_zk, hzk_some]
      simp only [Option.getD_some]
      have h1_s : (w1 ++ [b1])[s]? = some b := by
        rw [List.getElem?_append_left (by omega), h_s]
      have h1_xk : (w1 ++ [b1])[k]? = some (x[k]'(by omega)) := by
        rw [List.getElem?_append_left (by omega), h_xk, hxk_some]
      rw [h1_s, h1_xk]
      simp only [Option.getD_some]
      have h2_0 : (w1 ++ [b1] ++ [b2])[base + 3 * k]? = some b1 := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hw1_len]
        simp
      have h2_1 : (w1 ++ [b1] ++ [b2])[base + 3 * k + 1]? = some b2 := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), hw1_len]
        simp only [show base + 3 * k + 1 - (base + 3 * k) = 1 by omega,
          List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [h2_0, h2_1]
      simp [List.append_assoc, b1, b2]
    intro i hi
    rw [hrun3]
    by_cases hik : i < k
    · rw [List.getElem?_append_left (by omega : base + 3 * i + 2 < w1.length)]
      exact hih i hik
    · have hieq : i = k := by omega
      subst i
      rw [List.getElem?_append_right (by omega), hw1_len]
      simp only [show base + 3 * k + 2 - (base + 3 * k) = 2 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      cases b
      · simp [b1, b2, hxk_some]
      · simp [b1, b2, hzk_some]

theorem mux_exists :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2.H1 := by
  intro m n c d vc vd
  let L0 := n + m + n
  let mapC : ℕ → ℕ := fun j => if j < m then n + j else L0 + (j - m)
  let cGates : List Gate := c.1.map fun g => (g.1, mapC g.2.1, mapC g.2.2)
  let s : ℕ := mapC c.2
  let base : ℕ := L0 + c.1.length
  let mGates : List Gate := muxGates base s m n n
  let mapD : ℕ → ℕ := fun j => if j < n then base + 3 * j + 2 else base + 3 * n + (j - n)
  let dGates : List Gate := d.1.map fun g => (g.1, mapD g.2.1, mapD g.2.2)
  let e : Circ := (cGates ++ mGates ++ dGates, mapD d.2)
  have hlen_c : cGates.length = c.1.length := List.length_map _
  have hlen_m : mGates.length = 3 * n := muxGates_length base s m n n
  have hlen_d : dGates.length = d.1.length := List.length_map _
  have hs_lt : s < base := by
    dsimp only [s, mapC, base, L0]
    split_ifs <;> omega
  have he_len : e.1.length = c.1.length + 3 * n + d.1.length := by
    simp [e, hlen_c, hlen_m, hlen_d]; omega
  refine ⟨e, ?_, by omega, ?_⟩
  · -- Validity of `e`
    constructor
    · dsimp only [e, mapD]
      rw [he_len]
      split_ifs <;> omega
    · intro i hi
      dsimp only [e] at hi ⊢
      by_cases h1 : i < cGates.length
      · have h1' : i < (cGates ++ mGates).length := by simp; omega
        rw [List.getElem_append_left h1', List.getElem_append_left h1]
        have hci := vc.2 i (by omega)
        simp only [cGates, List.getElem_map, mapC, L0]
        constructor <;> (split_ifs <;> omega)
      · by_cases h2 : i < (cGates ++ mGates).length
        · rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
          have hm := muxGates_valid base s m n n hs_lt (by dsimp only [base, L0]; omega)
            (i - cGates.length) (by
              rw [muxGates_length]
              simp only [List.length_append, hlen_m] at h2
              omega)
          dsimp only [mGates, base, L0] at hm ⊢
          omega
        · rw [List.getElem_append_right (by omega)]
          have hi' : i - (cGates ++ mGates).length < d.1.length := by
            simp only [List.length_append, hlen_c, hlen_m, hlen_d] at hi h2 ⊢; omega
          have hdi := vd.2 (i - (cGates ++ mGates).length) hi'
          simp only [dGates, List.getElem_map, mapD, base, L0]
          have hsub : (cGates ++ mGates).length = c.1.length + 3 * n := by
            simp [hlen_c, hlen_m]
          constructor <;> (split_ifs <;> omega)
  · -- Semantics of `e`
    intro x y z hx hy hz
    set w0 := x ++ y ++ z
    have hw0_len : w0.length = L0 := by simp [w0, L0, hx, hy, hz]; omega
    have hw0_x : ∀ i < n, w0[i]? = x[i]? := by
      intro i hi
      simp only [w0, List.append_assoc]
      rw [List.getElem?_append_left (by omega)]
    have hw0_y : ∀ i < m, w0[n + i]? = y[i]? := by
      intro i hi
      simp only [w0, List.append_assoc]
      rw [List.getElem?_append_right (by omega), hx, show n + i - n = i by omega,
        List.getElem?_append_left (by omega)]
    have hw0_z : ∀ i < n, w0[n + m + i]? = z[i]? := by
      intro i hi
      simp only [w0]
      rw [List.getElem?_append_right (by simp [hx, hy])]
      simp [hx, hy]
    set w1 := runWires cGates w0
    have hw1_len : w1.length = base := by rw [runWires_length, hw0_len, hlen_c]
    have hsimC := runWires_sim m c.1 y w0 mapC hy vc.2
      (fun j hj => by
        dsimp only [mapC]; rw [if_pos hj, hw0_len]
        exact ⟨by dsimp only [L0]; omega, hw0_y j hj⟩)
      (fun j hj => by
        dsimp only [mapC]; rw [if_neg (by omega), hw0_len])
    have hc_out : w1[s]? = (runWires c.1 y)[c.2]? := hsimC c.2 vc.1
    set b : Bool := (runWires c.1 y)[c.2]?.getD false
    have hcy_len : (runWires c.1 y).length = m + c.1.length := by rw [runWires_length, hy]
    have hw1_s : w1[s]? = some b := by
      rw [hc_out]
      have hlt : c.2 < (runWires c.1 y).length := by rw [hcy_len]; exact vc.1
      rw [List.getElem?_eq_getElem hlt]
      simp [b, List.getElem?_eq_getElem hlt]
    have hw1_x : ∀ i < n, w1[i]? = x[i]? := fun i hi => by
      rw [runWires_getElem?_lt _ _ i (by omega), hw0_x i hi]
    have hw1_z : ∀ i < n, w1[n + m + i]? = z[i]? := fun i hi => by
      rw [runWires_getElem?_lt _ _ (n + m + i) (by omega), hw0_z i hi]
    set w2 := runWires mGates w1
    have hw2_len : w2.length = base + 3 * n := by rw [runWires_length, hw1_len, hlen_m]
    have hmux := muxGates_eval base s m n n w1 x z b hw1_len hs_lt hw1_s hx hz le_rfl
      (by dsimp only [base, L0]; omega) hw1_x hw1_z
    have hinp_len : (if b then z else x).length = n := by split_ifs <;> assumption
    have hsimD := runWires_sim n d.1 (if b then z else x) w2 mapD hinp_len vd.2
      (fun j hj => by
        dsimp only [mapD]; rw [if_pos hj, hw2_len]
        exact ⟨by omega, hmux j hj⟩)
      (fun j hj => by
        dsimp only [mapD]; rw [if_neg (by omega), hw2_len])
    have hd_out := hsimD d.2 vd.1
    change (runWires (cGates ++ mGates ++ dGates) w0)[mapD d.2]?.getD false =
      (runWires d.1 (if b then z else x))[d.2]?.getD false
    rw [runWires_append, runWires_append]
    exact congrArg (fun o => o.getD false) hd_out

end OMA.MuxCircuitProof

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R2.H1 :=
  OMA.MuxCircuitProof.mux_exists
