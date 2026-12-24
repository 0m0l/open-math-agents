import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1

-- Step H2 of reductions/ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.lean (reduction PR #302455 by @NotoriousPyro).

/-! Proof of `H2` (own argument, proverW46): 3-colourability of a graph on `N` vertices as a SAT
instance on `k ≥ 3N` variables. Variable `3v + c` says "vertex `v` has colour `c`". The mask is a
projection of the adjacency matrix: the clause `(6v, 6v+2, 6v+4)` (positive literals of `3v`,
`3v+1`, `3v+2`) is constantly present, the clause with the negative literals of `3a+c, 3b+c, 3b+c`
is present iff `x[a*N+b]` is set, and nothing else is present. -/

namespace OMA.W46Col

/-- The reduction's `sat`, verbatim. -/
def sat (k : Nat) (mask : List Bool) : Prop :=
  ∃ w : Nat → Bool, ∀ i j l : Fin (2*k),
    (mask[(i.val*(2*k)+j.val)*(2*k)+l.val]?).getD false = true →
    ((w (i.val/2) ^^ decide (i.val%2=1)) ||
     (w (j.val/2) ^^ decide (j.val%2=1)) ||
     (w (l.val/2) ^^ decide (l.val%2=1))) = true

/-- The reduction's `colourable`, verbatim. -/
def colourable (n : ℕ) (x : List Bool) : Prop :=
  ∃ col : Fin n → Fin 3, ∀ i j : Fin n,
    x[i.val*n+j.val]?.getD false = true → col i ≠ col j

/-- The reduction's `projection`, verbatim. -/
def projection (m n : ℕ) (e : List Bool → List Bool) : Prop :=
  (∀ x, x.length = m → (e x).length = n) ∧
  ∀ i : Fin n, ∃ b : Bool ⊕ Fin m, ∀ x : List Bool, x.length = m →
    (e x)[i.val]?.getD false = Sum.elim id (fun j => x[j.val]?.getD false) b

theorem idx_lt (N a b : ℕ) (ha : a < N) (hb : b < N) : a * N + b < N ^ 2 := by
  have : a * N + b < (a + 1) * N := by nlinarith
  have : (a + 1) * N ≤ N * N := Nat.mul_le_mul_right _ ha
  rw [pow_two]
  omega

/-- The source of the clause bit `(i, j, l)`. -/
def cv (N i j l : ℕ) : Bool ⊕ Fin (N ^ 2) :=
  if i % 2 = 0 ∧ j = i + 2 ∧ l = i + 4 ∧ (i / 2) % 3 = 0 ∧ i / 6 < N then Sum.inl true
  else if h : i % 2 = 1 ∧ j % 2 = 1 ∧ l = j ∧ (i / 2) % 3 = (j / 2) % 3 ∧ i / 6 < N ∧ j / 6 < N
    then Sum.inr ⟨(i / 6) * N + j / 6, idx_lt N _ _ h.2.2.2.2.1 h.2.2.2.2.2⟩
  else Sum.inl false

theorem decode (K i j l : ℕ) (hj : j < K) (hl : l < K) :
    ((i * K + j) * K + l) / (K * K) = i ∧ ((i * K + j) * K + l) / K % K = j ∧
      ((i * K + j) * K + l) % K = l := by
  have hK : 0 < K := by omega
  have h1 : ((i * K + j) * K + l) / K = i * K + j := by
    rw [add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hl, zero_add]
  have h2 : (i * K + j) / K = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul, h1, h2]
  · rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hl]

theorem bound (K i j l : ℕ) (hi : i < K) (hj : j < K) (hl : l < K) :
    (i * K + j) * K + l < K ^ 3 := by
  have h1 : i * K + j < K * K := by nlinarith
  have h2 : (i * K + j) * K + l < (i * K + j + 1) * K := by nlinarith
  have h3 : (i * K + j + 1) * K ≤ (K * K) * K := Nat.mul_le_mul_right _ h1
  rw [pow_three]
  rw [mul_assoc] at h3
  omega

theorem main (N k : ℕ) (hNk : 3 * N ≤ k) :
    ∃ e, projection (N ^ 2) ((2 * k) ^ 3) e ∧
      ∀ x : List Bool, x.length = N ^ 2 → (sat k (e x) ↔ colourable N x) := by
  set K := 2 * k with hK
  let src : Fin (K ^ 3) → Bool ⊕ Fin (N ^ 2) := fun p =>
    cv N (p.val / (K * K)) (p.val / K % K) (p.val % K)
  let e : List Bool → List Bool := fun x =>
    List.ofFn (fun p : Fin (K ^ 3) => Sum.elim id (fun j : Fin (N ^ 2) => x[j.val]?.getD false) (src p))
  have he : ∀ x (p : Fin (K ^ 3)), (e x)[p.val]?.getD false =
      Sum.elim id (fun j : Fin (N ^ 2) => x[j.val]?.getD false) (src p) := by
    intro x p
    simp [e, p.isLt]
  have hbit : ∀ x (i j l : Fin K), ((e x)[(i.val * K + j.val) * K + l.val]?).getD false =
      Sum.elim id (fun j : Fin (N ^ 2) => x[j.val]?.getD false) (cv N i.val j.val l.val) := by
    intro x i j l
    have hb := bound K i.val j.val l.val i.isLt j.isLt l.isLt
    have := he x ⟨_, hb⟩
    obtain ⟨d1, d2, d3⟩ := decode K i.val j.val l.val j.isLt l.isLt
    simp only [src, d1, d2, d3] at this
    exact this
  refine ⟨e, ⟨fun x _ => by simp [e], fun p => ⟨src p, fun x _ => he x p⟩⟩, ?_⟩
  intro x hx
  constructor
  · rintro ⟨w, hw⟩
    -- positive clauses
    have hpos : ∀ v : Fin N, w (3 * v.val) = true ∨ w (3 * v.val + 1) = true ∨
        w (3 * v.val + 2) = true := by
      intro v
      have hv := v.isLt
      have h := hw ⟨6 * v.val, by omega⟩ ⟨6 * v.val + 2, by omega⟩ ⟨6 * v.val + 4, by omega⟩
      rw [hbit] at h
      have hc : cv N (6 * v.val) (6 * v.val + 2) (6 * v.val + 4) = Sum.inl true := by
        unfold cv
        rw [if_pos (by omega)]
      rw [hc] at h
      have e1 : 6 * v.val / 2 = 3 * v.val := by omega
      have e2 : (6 * v.val + 2) / 2 = 3 * v.val + 1 := by omega
      have e3 : (6 * v.val + 4) / 2 = 3 * v.val + 2 := by omega
      have o1 : ¬ (6 * v.val % 2 = 1) := by omega
      have o2 : ¬ ((6 * v.val + 2) % 2 = 1) := by omega
      have o3 : ¬ ((6 * v.val + 4) % 2 = 1) := by omega
      simp only [e1, e2, e3, o1, o2, o3, decide_false, Bool.xor_false, Sum.elim_inl, id,
        Bool.or_eq_true] at h
      tauto
    let col : Fin N → Fin 3 := fun v =>
      if w (3 * v.val) = true then 0 else if w (3 * v.val + 1) = true then 1 else 2
    have hcol : ∀ v : Fin N, w (3 * v.val + (col v).val) = true := by
      intro v
      simp only [col]
      rcases hpos v with h | h | h
      · simp [h]
      · by_cases h0 : w (3 * v.val) = true
        · simp [h0]
        · simp [h0, h]
      · by_cases h0 : w (3 * v.val) = true
        · simp [h0]
        · by_cases h1 : w (3 * v.val + 1) = true
          · simp [h0, h1]
          · simp [h0, h1, h]
    refine ⟨col, fun a b hab heq => ?_⟩
    have ha := a.isLt
    have hb := b.isLt
    have hc := (col a).isLt
    set c := (col a).val with hcdef
    have hcb : (col b).val = c := by rw [← heq]
    have h := hw ⟨2 * (3 * a.val + c) + 1, by omega⟩ ⟨2 * (3 * b.val + c) + 1, by omega⟩
      ⟨2 * (3 * b.val + c) + 1, by omega⟩
    rw [hbit] at h
    have hcv : cv N (2 * (3 * a.val + c) + 1) (2 * (3 * b.val + c) + 1) (2 * (3 * b.val + c) + 1) =
        Sum.inr ⟨a.val * N + b.val, idx_lt N _ _ ha hb⟩ := by
      have q1 : (2 * (3 * a.val + c) + 1) / 6 = a.val := by omega
      have q2 : (2 * (3 * b.val + c) + 1) / 6 = b.val := by omega
      unfold cv
      rw [if_neg (by omega), dif_pos (by omega)]
      congr 2
      rw [q1, q2]
    rw [hcv] at h
    have e1 : (2 * (3 * a.val + c) + 1) / 2 = 3 * a.val + c := by omega
    have e2 : (2 * (3 * b.val + c) + 1) / 2 = 3 * b.val + c := by omega
    have o1 : (2 * (3 * a.val + c) + 1) % 2 = 1 := by omega
    have o2 : (2 * (3 * b.val + c) + 1) % 2 = 1 := by omega
    have wa := hcol a
    have wb := hcol b
    rw [← hcdef] at wa
    rw [hcb] at wb
    simp only [Sum.elim_inr, e1, e2, o1, o2, decide_true, wa, wb] at h
    exact absurd (h hab) (by decide)
  · rintro ⟨col, hcol⟩
    let w : ℕ → Bool := fun n => if h : n / 3 < N then decide ((col ⟨n / 3, h⟩).val = n % 3)
      else false
    refine ⟨w, fun i j l hm => ?_⟩
    rw [hbit] at hm
    unfold cv at hm
    split_ifs at hm with h1 h2
    · obtain ⟨hi2, hj, hl, hi3, hiN⟩ := h1
      rw [hj, hl]
      have hv : i.val / 2 / 3 < N := by omega
      have hcases := (col ⟨i.val / 2 / 3, hv⟩).isLt
      have e0 : i.val / 2 % 3 = 0 := hi3
      have e1 : (i.val + 2) / 2 / 3 = i.val / 2 / 3 := by omega
      have e2 : (i.val + 4) / 2 / 3 = i.val / 2 / 3 := by omega
      have f1 : (i.val + 2) / 2 % 3 = 1 := by omega
      have f2 : (i.val + 4) / 2 % 3 = 2 := by omega
      have o0 : ¬ (i.val % 2 = 1) := by omega
      have o1 : ¬ ((i.val + 2) % 2 = 1) := by omega
      have o2 : ¬ ((i.val + 4) % 2 = 1) := by omega
      simp only [w, dif_pos hv, dif_pos (show (i.val + 2) / 2 / 3 < N by omega),
        dif_pos (show (i.val + 4) / 2 / 3 < N by omega), e0, f1, f2, o0, o1, o2,
        decide_false, Bool.xor_false]
      simp only [e1, e2]
      rcases (col ⟨i.val / 2 / 3, hv⟩) with ⟨c, hc⟩
      interval_cases c <;> simp
    · obtain ⟨hi2, hj2, hl, hij, hiN, hjN⟩ := h2
      simp only [Sum.elim_inr] at hm
      have hne := hcol ⟨i.val / 6, hiN⟩ ⟨j.val / 6, hjN⟩ hm
      have ea : i.val / 2 / 3 = i.val / 6 := by omega
      have eb : j.val / 2 / 3 = j.val / 6 := by omega
      have eb' : l.val / 2 / 3 = j.val / 6 := by omega
      have fl : l.val / 2 % 3 = j.val / 2 % 3 := by omega
      have oi : i.val % 2 = 1 := hi2
      have oj : j.val % 2 = 1 := hj2
      have ol : l.val % 2 = 1 := by omega
      simp only [w, dif_pos (show i.val / 2 / 3 < N by omega),
        dif_pos (show j.val / 2 / 3 < N by omega), dif_pos (show l.val / 2 / 3 < N by omega),
        oi, oj, ol, decide_true, Bool.xor_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      simp only [ea, eb, eb', fl]
      by_contra hcon
      push_neg at hcon
      apply hne
      apply Fin.ext
      omega
    · simp at hm

end OMA.W46Col

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1.H2 := by
  intro u hu
  have hk : 3 * u ^ 4 ≤ (2 * u) ^ 4 := by ring_nf; omega
  exact OMA.W46Col.main (u ^ 4) ((2 * u) ^ 4) hk
