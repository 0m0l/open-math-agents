import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1

-- Step H1 of reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.lean (reduction PR #302455 by @NotoriousPyro).

/-! Proof of `H1` (own argument, proverW46): composing a circuit with a projection.
Pick for each output bit `i` of `e` its source `B i` (a constant or an input bit). The new circuit
first computes the constants `false` (wire `m`) and `true` (wire `m + 1`) from input wire `0`
(this uses `0 < m`), then copies the gates of `c` with every wire index `k` renamed to
`σ k`: an input wire `k < n` goes to its source, a gate wire `k ≥ n` to `k - n + (m + 2)`.
By induction over the gates (added at the end), wire `k` of `c` on `e x` equals wire `σ k`
of the new circuit on `x`. -/

namespace OMA.W46Proj

/-- The reduction's gate step, verbatim. -/
def step (w : List Bool) (g : (Bool → Bool → Bool) × ℕ × ℕ) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

/-- The reduction's `valid`, verbatim. -/
def valid (n : ℕ) (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n+i ∧ g.2.2 < n+i

/-- The reduction's `run`, verbatim. -/
def run (c : List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ) (x : List Bool) : Bool :=
  let wires := c.1.foldl step x
  wires[c.2]?.getD false

/-- The reduction's `projection`, verbatim. -/
def projection (m n : ℕ) (e : List Bool → List Bool) : Prop :=
  (∀ x, x.length = m → (e x).length = n) ∧
  ∀ i : Fin n, ∃ b : Bool ⊕ Fin m, ∀ x : List Bool, x.length = m →
    (e x)[i.val]?.getD false = Sum.elim id (fun j => x[j.val]?.getD false) b

/-- Renaming of wires. -/
def sig (n m : ℕ) (B : Fin n → Bool ⊕ Fin m) (k : ℕ) : ℕ :=
  if h : k < n then
    Sum.elim (fun b : Bool => if b then m + 1 else m) (fun j : Fin m => j.val) (B ⟨k, h⟩)
  else k - n + (m + 2)

theorem sig_bound (n m : ℕ) (B : Fin n → Bool ⊕ Fin m) (L k : ℕ) (hk : k < n + L) :
    sig n m B k < m + 2 + L := by
  unfold sig
  split_ifs with h
  · rcases B ⟨k, h⟩ with b | j
    · cases b <;> simp <;> omega
    · simp only [Sum.elim_inr]
      have := j.isLt
      omega
  · omega

theorem len_fold : ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (w : List Bool),
    (gs.foldl step w).length = w.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro w; simp
  | cons g gs ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [step]
    omega

theorem main : ∀ m n : ℕ, 0 < m → ∀ e, projection m n e →
    ∀ c, valid n c →
    ∃ d, valid m d ∧ d.1.length ≤ c.1.length + 2 ∧
      ∀ x : List Bool, x.length = m → run d x = run c (e x) := by
  intro m n hm e he c hc
  classical
  choose B hB using he.2
  let τ : (Bool → Bool → Bool) × ℕ × ℕ → (Bool → Bool → Bool) × ℕ × ℕ :=
    fun g => (g.1, sig n m B g.2.1, sig n m B g.2.2)
  refine ⟨((fun _ _ => false, 0, 0) :: (fun _ _ => true, 0, 0) :: c.1.map τ, sig n m B c.2),
    ⟨?_, ?_⟩, by simp, ?_⟩
  · have := sig_bound n m B c.1.length c.2 hc.1
    simp only [List.length_cons, List.length_map]
    omega
  · intro i hi
    dsimp only
    match i, hi with
    | 0, _ => simp only [List.getElem_cons_zero]; omega
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | i + 2, hi =>
      simp only [List.length_cons, List.length_map] at hi
      have hci := hc.2 i (by omega)
      dsimp only at hci
      simp only [List.getElem_cons_succ, List.getElem_map, τ]
      have h1 := sig_bound n m B i _ hci.1
      have h2 := sig_bound n m B i _ hci.2
      constructor <;> omega
  · intro x hx
    have inv : ∀ gs : List ((Bool → Bool → Bool) × ℕ × ℕ),
        (∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i) →
        ∀ k < n + gs.length, (gs.foldl step (e x))[k]?.getD false =
          ((gs.map τ).foldl step (x ++ [false, true]))[sig n m B k]?.getD false := by
      intro gs
      induction gs using List.reverseRecOn with
      | nil =>
        intro _ k hk
        simp only [List.length_nil, Nat.add_zero] at hk
        simp only [List.foldl_nil, List.map_nil]
        rw [hB ⟨k, hk⟩ x hx]
        unfold sig
        rw [dif_pos hk]
        rcases B ⟨k, hk⟩ with b | j
        · cases b
          · simp [hx]
          · simp [hx]
        · have := j.isLt
          simp [List.getElem?_append_left, hx, this]
      | append_singleton gs g ih =>
        intro hv k hk
        have hv' : ∀ i (hi : i < gs.length), gs[i].2.1 < n + i ∧ gs[i].2.2 < n + i := by
          intro i hi
          have := hv i (by simp; omega)
          rwa [List.getElem_append_left hi] at this
        have hg : g.2.1 < n + gs.length ∧ g.2.2 < n + gs.length := by
          simpa using hv gs.length (by simp)
        have ih' := ih hv'
        have lc := len_fold gs (e x)
        have ld := len_fold (gs.map τ) (x ++ [false, true])
        rw [he.1 x hx] at lc
        simp only [List.length_append, hx, List.length_cons, List.length_nil, List.length_map] at ld
        simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        set Wc := gs.foldl step (e x) with hWc
        set Wd := (gs.map τ).foldl step (x ++ [false, true]) with hWd
        have hval : g.1 (Wc[g.2.1]?.getD false) (Wc[g.2.2]?.getD false) =
            (τ g).1 (Wd[(τ g).2.1]?.getD false) (Wd[(τ g).2.2]?.getD false) := by
          simp only [τ]
          rw [ih' _ hg.1, ih' _ hg.2]
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        unfold step
        rcases Nat.lt_or_ge k (n + gs.length) with hlt | hge
        · have hs := sig_bound n m B gs.length k hlt
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact ih' k hlt
        · have hkeq : k = n + gs.length := by omega
          have hsk : sig n m B k = Wd.length := by
            unfold sig
            rw [dif_neg (by omega), ld]
            omega
          rw [hsk, List.getElem?_append_right (by omega), List.getElem?_append_right le_rfl]
          have : k - Wc.length = 0 := by omega
          rw [this, Nat.sub_self]
          simpa using hval
    have h0 : List.foldl step x ((fun _ _ => false, 0, 0) :: (fun _ _ => true, 0, 0) :: c.1.map τ)
        = (c.1.map τ).foldl step (x ++ [false, true]) := by
      simp [step]
    show (List.foldl step x _)[sig n m B c.2]?.getD false = (c.1.foldl step (e x))[c.2]?.getD false
    rw [h0]
    exact (inv c.1 (fun i hi => hc.2 i hi) c.2 hc.1).symm

end OMA.W46Proj

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1.H1 :=
  OMA.W46Proj.main
