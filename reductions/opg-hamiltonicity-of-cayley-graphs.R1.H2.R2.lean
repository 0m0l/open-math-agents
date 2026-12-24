import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R2

open OMA.S_opg_hamiltonicity_of_cayley_graphs

/-- Non-abelian solvable groups of composite order `≥ 3`: every connected Cayley graph on a
finite non-abelian solvable group of composite order is Hamiltonian. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime →
    (¬ ∀ x y : G, x * y = y * x) →
    Group.IsSolvable G →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (cayley S).IsHamiltonian

/-- Non-abelian non-solvable groups of composite order `≥ 3`: every connected Cayley graph on a
finite non-abelian non-solvable group of composite order is Hamiltonian. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime →
    (¬ ∀ x y : G, x * y = y * x) →
    ¬ Group.IsSolvable G →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (cayley S).IsHamiltonian

section

/-- Adjacency predicate on `Fin k × Fin m` corresponding to `P_k □ C_m` (no wrap-around in `Fin k`). -/
private lemma grid_step_adj {k m : ℕ} (_hk : 2 ≤ k) (hm : 2 ≤ m)
    {G : Type} [Group G] (hcomm : ∀ x y : G, x * y = y * x)
    {S : Set G} {s : G} (hs : s ∈ S)
    {h : Fin m → G}
    (hh_adj : ∀ i : Fin m, (cayley S).Adj (h i) (h ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hbij : Function.Injective (fun p : Fin k × Fin m => s ^ p.1.1 * h p.2))
    {p q : Fin k × Fin m}
    (hstep :
      (p.1 = q.1 ∧ (q.2.1 = (p.2.1 + 1) % m ∨ p.2.1 = (q.2.1 + 1) % m)) ∨
      (p.2 = q.2 ∧ (q.1.1 = p.1.1 + 1 ∨ p.1.1 = q.1.1 + 1))) :
    (cayley S).Adj (s ^ p.1.1 * h p.2) (s ^ q.1.1 * h q.2) := by
  have hne_pq : p ≠ q := by
    intro heq
    subst heq
    rcases hstep with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
    · have hp2 := p.2.2
      by_cases hlast : p.2.1 + 1 = m
      · rw [hlast, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · have hp2 := p.2.2
      by_cases hlast : p.2.1 + 1 = m
      · rw [hlast, Nat.mod_self] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · omega
    · omega
  have hne : s ^ p.1.1 * h p.2 ≠ s ^ q.1.1 * h q.2 := fun heq => hne_pq (hbij heq)
  unfold cayley
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  rcases hstep with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have hq2 : q.2 = ⟨(p.2.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
    have hadj := hh_adj p.2
    rw [← hq2] at hadj
    unfold cayley at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    have hmul1 : (s ^ p.1.1 * h p.2)⁻¹ * (s ^ q.1.1 * h q.2) = (h p.2)⁻¹ * h q.2 := by
      rw [h1, mul_inv_rev, mul_assoc, ← mul_assoc (s ^ q.1.1)⁻¹, inv_mul_cancel, one_mul]
    have hmul2 : (s ^ q.1.1 * h q.2)⁻¹ * (s ^ p.1.1 * h p.2) = (h q.2)⁻¹ * h p.2 := by
      rw [h1, mul_inv_rev, mul_assoc, ← mul_assoc (s ^ q.1.1)⁻¹, inv_mul_cancel, one_mul]
    rw [hmul1, hmul2]
    exact hadj.2
  · have hp2 : p.2 = ⟨(q.2.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
    have hadj := hh_adj q.2
    rw [← hp2] at hadj
    unfold cayley at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    have hmul1 : (s ^ p.1.1 * h p.2)⁻¹ * (s ^ q.1.1 * h q.2) = (h p.2)⁻¹ * h q.2 := by
      rw [h1, mul_inv_rev, mul_assoc, ← mul_assoc (s ^ q.1.1)⁻¹, inv_mul_cancel, one_mul]
    have hmul2 : (s ^ q.1.1 * h q.2)⁻¹ * (s ^ p.1.1 * h p.2) = (h q.2)⁻¹ * h p.2 := by
      rw [h1, mul_inv_rev, mul_assoc, ← mul_assoc (s ^ q.1.1)⁻¹, inv_mul_cancel, one_mul]
    rw [hmul1, hmul2]
    exact hadj.2.symm
  · left
    rw [h1, ← h2, pow_succ]
    have hc : (s ^ p.1.1 * h p.2)⁻¹ * (s ^ p.1.1 * s * h p.2) = s := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc (s ^ p.1.1)⁻¹, ← mul_assoc (s ^ p.1.1)⁻¹,
        inv_mul_cancel, one_mul, hcomm s (h p.2), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hc]
    exact hs
  · right
    rw [h1, h2, pow_succ]
    have hc : (s ^ q.1.1 * h q.2)⁻¹ * (s ^ q.1.1 * s * h q.2) = s := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc (s ^ q.1.1)⁻¹, ← mul_assoc (s ^ q.1.1)⁻¹,
        inv_mul_cancel, one_mul, hcomm s (h q.2), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hc]
    exact hs

/-- Explicit Hamiltonian cycle on `P_k □ C_m` for even `k ≥ 2` and any `m ≥ 2`. -/
private lemma exists_grid_cycle_even {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (heven : k % 2 = 0) :
    ∃ g : Fin (k * m) → Fin k × Fin m,
      Function.Injective g ∧
      ∀ t : Fin (k * m),
        let p := g t
        let q := g ⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩
        (p.1 = q.1 ∧ (q.2.1 = (p.2.1 + 1) % m ∨ p.2.1 = (q.2.1 + 1) % m)) ∨
        (p.2 = q.2 ∧ (q.1.1 = p.1.1 + 1 ∨ p.1.1 = q.1.1 + 1)) := by
  have hkm : m + (k - 1) * (m - 1) + (k - 1) = k * m := by
    have : (k - 1) * (m - 1) + (k - 1) = (k - 1) * m := by
      have hm1 : m - 1 + 1 = m := by omega
      calc
        (k - 1) * (m - 1) + (k - 1) = (k - 1) * ((m - 1) + 1) := by ring
        _ = (k - 1) * m := by rw [hm1]
    have hk1 : 1 + (k - 1) = k := by omega
    calc
      m + (k - 1) * (m - 1) + (k - 1) = 1 * m + ((k - 1) * (m - 1) + (k - 1)) := by ring
      _ = 1 * m + (k - 1) * m := by rw [this]
      _ = (1 + (k - 1)) * m := by ring
      _ = k * m := by rw [hk1]
  have hm1_pos : 0 < m - 1 := by omega
  let b1 : ℕ := m
  let b2 : ℕ := m + (k - 1) * (m - 1)
  let g : Fin (k * m) → Fin k × Fin m := fun t =>
    if h1 : t.1 < b1 then
      (⟨0, by omega⟩, ⟨t.1, by omega⟩)
    else if h2 : t.1 < b2 then
      let u := t.1 - b1
      let q := u / (m - 1)
      let r := u % (m - 1)
      have hq_lt : q < k - 1 := by
        exact (Nat.div_lt_iff_lt_mul hm1_pos).mpr (by omega)
      have hr_lt : r < m - 1 := Nat.mod_lt u hm1_pos
      if q % 2 = 0 then
        (⟨q + 1, by omega⟩, ⟨m - 1 - r, by omega⟩)
      else
        (⟨q + 1, by omega⟩, ⟨r + 1, by omega⟩)
    else
      let v := t.1 - b2
      (⟨k - 1 - v, by omega⟩, ⟨0, by omega⟩)
  -- Prove `g` is surjective (hence bijective & injective on finite types of equal cardinality!).
  have hg_surj : Function.Surjective g := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨⟨i, by nlinarith⟩, ?_⟩
      dsimp only [g]
      rw [dif_pos (by omega : i < b1)]
    · by_cases hi0 : i = 0
      · subst hi0
        let v := k - 1 - j
        let tval := b2 + v
        have ht_lt : tval < k * m := by dsimp [tval, v, b2]; omega
        refine ⟨⟨tval, ht_lt⟩, ?_⟩
        dsimp only [g]
        rw [dif_neg (by dsimp [tval, b1, b2]; omega), dif_neg (by dsimp [tval]; omega)]
        ext
        · dsimp [tval, v]; omega
        · rfl
      · let q := j - 1
        have hq_lt : q < k - 1 := by omega
        let r := if q % 2 = 0 then m - 1 - i else i - 1
        have hr_lt : r < m - 1 := by dsimp [r]; split_ifs <;> omega
        let u := q * (m - 1) + r
        have hu_lt : u < (k - 1) * (m - 1) := by
          have : (q + 1) * (m - 1) ≤ (k - 1) * (m - 1) := Nat.mul_le_mul_right _ (by omega)
          have hmul : q * (m - 1) + (m - 1) = (q + 1) * (m - 1) := by ring
          omega
        let tval := b1 + u
        have ht_lt : tval < k * m := by dsimp [tval, b1]; omega
        refine ⟨⟨tval, ht_lt⟩, ?_⟩
        dsimp only [g]
        rw [dif_neg (by dsimp [tval, b1]; omega), dif_pos (by dsimp [tval, b1, b2]; omega)]
        have hsub : tval - b1 = u := by dsimp [tval]; omega
        have hdiv : u / (m - 1) = q := by
          dsimp [u]
          rw [mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt hr_lt, add_zero]
        have hmod : u % (m - 1) = r := by
          dsimp [u]
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [hsub, hdiv, hmod]
        by_cases hqp : q % 2 = 0
        · rw [if_pos hqp]
          apply Prod.ext
          · apply Fin.ext; dsimp [q]; omega
          · apply Fin.ext; dsimp [r]; rw [if_pos hqp]; omega
        · rw [if_neg hqp]
          apply Prod.ext
          · apply Fin.ext; dsimp [q]; omega
          · apply Fin.ext; dsimp [r]; rw [if_neg hqp]; omega
  have hg_inj : Function.Injective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by simp [Fintype.card_prod]⟩ |>.1
  refine ⟨g, hg_inj, ?_⟩
  intro t
  dsimp only
  by_cases ht_last : t.1 + 1 = k * m
  · -- Wrap-around: `t = k * m - 1` -> `0`: `(1, 0) -> (0, 0)`.
    have hnext0 : (⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩ : Fin (k * m)) =
        ⟨0, by nlinarith⟩ := Fin.ext (by show (t.1 + 1) % (k * m) = 0; rw [ht_last, Nat.mod_self])
    rw [hnext0]
    right
    dsimp only [g]
    rw [dif_neg (by dsimp [b1]; omega), dif_neg (by dsimp [b2]; omega)]
    rw [dif_pos (by dsimp [b1]; omega)]
    refine ⟨rfl, Or.inr ?_⟩
    dsimp [b2]; omega
  · have hnext1 : (⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩ : Fin (k * m)) =
        ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hnext1]
    by_cases h1 : t.1 < b1
    · by_cases h1' : t.1 + 1 < b1
      · left
        dsimp only [g]
        rw [dif_pos h1, dif_pos h1']
        refine ⟨rfl, Or.inl ?_⟩
        exact (Nat.mod_eq_of_lt (by dsimp [b1] at h1'; omega)).symm
      · -- `t = m - 1` -> `m`: `(0, m - 1) -> (1, m - 1)`.
        have htm : t.1 = b1 - 1 := by omega
        have h2' : t.1 + 1 < b2 := by
          have : 1 ≤ (k - 1) * (m - 1) := Nat.mul_pos (by omega) hm1_pos
          dsimp [b1, b2] at *; omega
        right
        dsimp only [g]
        rw [dif_pos h1, dif_neg h1', dif_pos h2']
        have hsub0 : t.1 + 1 - b1 = 0 := by omega
        simp only [hsub0, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
        refine ⟨Fin.ext (by dsimp only [b1] at htm ⊢; omega), Or.inl trivial⟩
    · by_cases h2 : t.1 < b2
      · by_cases h2' : t.1 + 1 < b2
        · -- Both `t` and `t + 1` in middle segment.
          set u := t.1 - b1
          have hu1 : t.1 + 1 - b1 = u + 1 := by omega
          set q := u / (m - 1)
          set r := u % (m - 1)
          have hr_lt : r < m - 1 := Nat.mod_lt u hm1_pos
          by_cases hrlast : r + 1 = m - 1
          · -- End of row `q`: `u + 1 = (q + 1) * (m - 1)` -> step `j` by `+1`, `i` unchanged!
            have hu_eq : u + 1 = (q + 1) * (m - 1) := by
              have hdm : (m - 1) * q + r = u := Nat.div_add_mod u (m - 1)
              have hcomm_m : (m - 1) * q = q * (m - 1) := mul_comm _ _
              linarith
            have hdiv1 : (u + 1) / (m - 1) = q + 1 := by
              rw [hu_eq, Nat.mul_div_cancel _ hm1_pos]
            have hmod1 : (u + 1) % (m - 1) = 0 := by
              rw [hu_eq, Nat.mul_mod_left]
            right
            dsimp only [g]
            rw [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_pos h2']
            have hq_def : (t.1 - b1) / (m - 1) = q := rfl
            have hr_def : (t.1 - b1) % (m - 1) = r := rfl
            simp only [hu1, hdiv1, hmod1, hq_def, hr_def]
            by_cases hqp : q % 2 = 0
            · have hqp1 : (q + 1) % 2 ≠ 0 := by omega
              rw [if_pos hqp, if_neg hqp1]
              exact ⟨Fin.ext (by dsimp only; omega), Or.inl rfl⟩
            · have hqp1 : (q + 1) % 2 = 0 := by omega
              rw [if_neg hqp, if_pos hqp1]
              exact ⟨Fin.ext (by dsimp only; omega), Or.inl rfl⟩
          · -- Within row `q`: `q` unchanged, `r` increases by `1`.
            have hu_eq : u + 1 = q * (m - 1) + (r + 1) := by
              have hdm : (m - 1) * q + r = u := Nat.div_add_mod u (m - 1)
              have hcomm_m : (m - 1) * q = q * (m - 1) := mul_comm _ _
              linarith
            have hdiv1 : (u + 1) / (m - 1) = q := by
              rw [hu_eq, mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt (by omega : r + 1 < m - 1), add_zero]
            have hmod1 : (u + 1) % (m - 1) = r + 1 := by
              rw [hu_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r + 1 < m - 1)]
            left
            dsimp only [g]
            rw [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_pos h2']
            have hq_def : (t.1 - b1) / (m - 1) = q := rfl
            have hr_def : (t.1 - b1) % (m - 1) = r := rfl
            simp only [hu1, hdiv1, hmod1, hq_def, hr_def]
            by_cases hqp : q % 2 = 0
            · rw [if_pos hqp, if_pos hqp]
              refine ⟨rfl, Or.inr ?_⟩
              dsimp only
              have hlt_m : m - 1 - (r + 1) + 1 < m := by omega
              rw [Nat.mod_eq_of_lt hlt_m]; omega
            · rw [if_neg hqp, if_neg hqp]
              refine ⟨rfl, Or.inl ?_⟩
              dsimp only
              have hlt_m : r + 1 + 1 < m := by omega
              rw [Nat.mod_eq_of_lt hlt_m]
        · -- Exit middle segment (`t = b2 - 1`) -> `b2`: `(k - 1, 1) -> (k - 1, 0)`.
          have htb2 : t.1 = b2 - 1 := by omega
          have hu_eq : t.1 - b1 = (k - 2) * (m - 1) + (m - 2) := by
            have h1' : (k - 1) * (m - 1) = (k - 2) * (m - 1) + (m - 1) := by
              have : k - 1 = (k - 2) + 1 := by omega
              rw [this]; ring
            dsimp [b1, b2] at htb2 ⊢
            omega
          have hdiv : (t.1 - b1) / (m - 1) = k - 2 := by
            rw [hu_eq, mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt (by omega : m - 2 < m - 1), add_zero]
          have hmod : (t.1 - b1) % (m - 1) = m - 2 := by
            rw [hu_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 2 < m - 1)]
          have hk2_even : (k - 2) % 2 = 0 := by omega
          left
          dsimp only [g]
          rw [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_neg h2']
          simp only [hdiv, hmod, if_pos hk2_even]
          have hv0 : t.1 + 1 - b2 = 0 := by omega
          refine ⟨Fin.ext (by dsimp only; omega), Or.inr ?_⟩
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
          omega
      · -- Both `t` and `t + 1` in column-0 segment.
        right
        dsimp only [g]
        rw [dif_neg h1, dif_neg h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_neg (by omega : ¬ t.1 + 1 < b2)]
        refine ⟨rfl, Or.inr ?_⟩
        have ht_lt : t.1 + 1 < k * m := by omega
        dsimp [b2] at ht_lt h2 ⊢
        omega

/-- Explicit Hamiltonian cycle on `P_k □ C_m` for odd `k ≥ 3` and any `m ≥ 2`. -/
private lemma exists_grid_cycle_odd {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) (hodd : k % 2 = 1) :
    ∃ g : Fin (k * m) → Fin k × Fin m,
      Function.Injective g ∧
      ∀ t : Fin (k * m),
        let p := g t
        let q := g ⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩
        (p.1 = q.1 ∧ (q.2.1 = (p.2.1 + 1) % m ∨ p.2.1 = (q.2.1 + 1) % m)) ∨
        (p.2 = q.2 ∧ (q.1.1 = p.1.1 + 1 ∨ p.1.1 = q.1.1 + 1)) := by
  have hkm : k + (k - 1) * (m - 1) + (m - 1) = k * m := by
    have : (k - 1) * (m - 1) + (m - 1) = k * (m - 1) := by
      have hk1 : k - 1 + 1 = k := by omega
      calc
        (k - 1) * (m - 1) + (m - 1) = ((k - 1) + 1) * (m - 1) := by ring
        _ = k * (m - 1) := by rw [hk1]
    have hm1 : 1 + (m - 1) = m := by omega
    calc
      k + (k - 1) * (m - 1) + (m - 1) = k * 1 + ((k - 1) * (m - 1) + (m - 1)) := by ring
      _ = k * 1 + k * (m - 1) := by rw [this]
      _ = k * (1 + (m - 1)) := by ring
      _ = k * m := by rw [hm1]
  have hm1_pos : 0 < m - 1 := by omega
  let b1 : ℕ := k
  let b2 : ℕ := k + (k - 1) * (m - 1)
  let g : Fin (k * m) → Fin k × Fin m := fun t =>
    if h1 : t.1 < b1 then
      (⟨t.1, by omega⟩, ⟨0, by omega⟩)
    else if h2 : t.1 < b2 then
      let u := t.1 - b1
      let q := u / (m - 1)
      let r := u % (m - 1)
      have hq_lt : q < k - 1 := (Nat.div_lt_iff_lt_mul hm1_pos).mpr (by dsimp [u, b1, b2] at h2 ⊢; omega)
      have hr_lt : r < m - 1 := Nat.mod_lt u hm1_pos
      if q % 2 = 0 then
        (⟨k - 1 - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩, ⟨r + 1, by omega⟩)
      else
        (⟨k - 1 - q, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩, ⟨m - 1 - r, by omega⟩)
    else
      let v := t.1 - b2
      (⟨0, by omega⟩, ⟨v + 1, by dsimp [v, b2] at h2 ⊢; have := t.2; omega⟩)
  have hg_surj : Function.Surjective g := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨⟨j, by nlinarith⟩, ?_⟩
      dsimp only [g]
      rw [dif_pos (by omega : j < b1)]
    · by_cases hj0 : j = 0
      · subst hj0
        let v := i - 1
        let tval := b2 + v
        have ht_lt : tval < k * m := by dsimp [tval, v, b2]; omega
        refine ⟨⟨tval, ht_lt⟩, ?_⟩
        dsimp only [g]
        rw [dif_neg (by dsimp [tval, b1, b2]; omega), dif_neg (by dsimp [tval]; omega)]
        ext
        · rfl
        · dsimp [tval, v]; omega
      · let q := k - 1 - j
        have hq_lt : q < k - 1 := by omega
        let r := if q % 2 = 0 then i - 1 else m - 1 - i
        have hr_lt : r < m - 1 := by dsimp [r]; split_ifs <;> omega
        let u := q * (m - 1) + r
        have hu_lt : u < (k - 1) * (m - 1) := by
          have : (q + 1) * (m - 1) ≤ (k - 1) * (m - 1) := Nat.mul_le_mul_right _ (by omega)
          have hmul : q * (m - 1) + (m - 1) = (q + 1) * (m - 1) := by ring
          omega
        let tval := b1 + u
        have ht_lt : tval < k * m := by dsimp [tval, b1]; omega
        refine ⟨⟨tval, ht_lt⟩, ?_⟩
        dsimp only [g]
        rw [dif_neg (by dsimp [tval, b1]; omega), dif_pos (by dsimp [tval, b1, b2]; omega)]
        have hsub : tval - b1 = u := by dsimp [tval]; omega
        have hdiv : u / (m - 1) = q := by
          dsimp [u]
          rw [mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt hr_lt, add_zero]
        have hmod : u % (m - 1) = r := by
          dsimp [u]
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [hsub, hdiv, hmod]
        by_cases hqp : q % 2 = 0
        · rw [if_pos hqp]
          apply Prod.ext
          · apply Fin.ext; dsimp [q]; omega
          · apply Fin.ext; dsimp [r]; rw [if_pos hqp]; omega
        · rw [if_neg hqp]
          apply Prod.ext
          · apply Fin.ext; dsimp [q]; omega
          · apply Fin.ext; dsimp [r]; rw [if_neg hqp]; omega
  have hg_inj : Function.Injective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by simp [Fintype.card_prod]⟩ |>.1
  refine ⟨g, hg_inj, ?_⟩
  intro t
  dsimp only
  by_cases ht_last : t.1 + 1 = k * m
  · -- Wrap-around: `t = k * m - 1` -> `0`: `(0, m - 1) -> (0, 0)`.
    have hnext0 : (⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩ : Fin (k * m)) =
        ⟨0, by nlinarith⟩ := Fin.ext (by show (t.1 + 1) % (k * m) = 0; rw [ht_last, Nat.mod_self])
    rw [hnext0]
    left
    dsimp only [g]
    rw [dif_neg (by dsimp [b1]; omega), dif_neg (by dsimp [b2]; omega)]
    rw [dif_pos (by dsimp [b1]; omega)]
    refine ⟨rfl, Or.inl ?_⟩
    dsimp only
    have hvm : t.1 - b2 + 1 = m - 1 := by dsimp [b2]; omega
    rw [hvm, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hnext1 : (⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩ : Fin (k * m)) =
        ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hnext1]
    by_cases h1 : t.1 < b1
    · by_cases h1' : t.1 + 1 < b1
      · right
        dsimp only [g]
        rw [dif_pos h1, dif_pos h1']
        exact ⟨rfl, Or.inl rfl⟩
      · -- `t = k - 1` -> `k`: `(k - 1, 0) -> (k - 1, 1)`.
        have htk : t.1 = b1 - 1 := by omega
        have h2' : t.1 + 1 < b2 := by
          have : 1 ≤ (k - 1) * (m - 1) := Nat.mul_pos (by omega) hm1_pos
          dsimp [b1, b2] at *; omega
        left
        dsimp only [g]
        rw [dif_pos h1, dif_neg h1', dif_pos h2']
        have hsub0 : t.1 + 1 - b1 = 0 := by omega
        simp only [hsub0, Nat.zero_div, Nat.zero_mod, ↓reduceIte]
        refine ⟨Fin.ext (by dsimp [b1] at htk ⊢; omega), Or.inl ?_⟩
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
    · by_cases h2 : t.1 < b2
      · by_cases h2' : t.1 + 1 < b2
        · set u := t.1 - b1
          have hu1 : t.1 + 1 - b1 = u + 1 := by omega
          set q := u / (m - 1)
          set r := u % (m - 1)
          have hr_lt : r < m - 1 := Nat.mod_lt u hm1_pos
          by_cases hrlast : r + 1 = m - 1
          · have hu_eq : u + 1 = (q + 1) * (m - 1) := by
              have hdm : (m - 1) * q + r = u := Nat.div_add_mod u (m - 1)
              have hcomm_m : (m - 1) * q = q * (m - 1) := mul_comm _ _
              linarith
            have hdiv1 : (u + 1) / (m - 1) = q + 1 := by
              rw [hu_eq, Nat.mul_div_cancel _ hm1_pos]
            have hmod1 : (u + 1) % (m - 1) = 0 := by
              rw [hu_eq, Nat.mul_mod_left]
            have hq_lt' : q + 1 < k - 1 := by
              rw [← hdiv1]
              exact (Nat.div_lt_iff_lt_mul hm1_pos).mpr (by dsimp [u, b1, b2] at h2' ⊢; omega)
            right
            dsimp only [g]
            rw [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_pos h2']
            have hq_def : (t.1 - b1) / (m - 1) = q := rfl
            have hr_def : (t.1 - b1) % (m - 1) = r := rfl
            simp only [hu1, hdiv1, hmod1, hq_def, hr_def]
            by_cases hqp : q % 2 = 0
            · have hqp1 : (q + 1) % 2 ≠ 0 := by omega
              rw [if_pos hqp, if_neg hqp1]
              exact ⟨Fin.ext (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
            · have hqp1 : (q + 1) % 2 = 0 := by omega
              rw [if_neg hqp, if_pos hqp1]
              exact ⟨Fin.ext (by dsimp only; omega), Or.inr (by dsimp only; omega)⟩
          · have hu_eq : u + 1 = q * (m - 1) + (r + 1) := by
              have hdm : (m - 1) * q + r = u := Nat.div_add_mod u (m - 1)
              have hcomm_m : (m - 1) * q = q * (m - 1) := mul_comm _ _
              linarith
            have hdiv1 : (u + 1) / (m - 1) = q := by
              rw [hu_eq, mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt (by omega : r + 1 < m - 1), add_zero]
            have hmod1 : (u + 1) % (m - 1) = r + 1 := by
              rw [hu_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r + 1 < m - 1)]
            left
            dsimp only [g]
            rw [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_pos h2']
            have hq_def : (t.1 - b1) / (m - 1) = q := rfl
            have hr_def : (t.1 - b1) % (m - 1) = r := rfl
            simp only [hu1, hdiv1, hmod1, hq_def, hr_def]
            by_cases hqp : q % 2 = 0
            · rw [if_pos hqp, if_pos hqp]
              refine ⟨rfl, Or.inl ?_⟩
              dsimp only
              rw [Nat.mod_eq_of_lt (by omega : r + 1 + 1 < m)]
            · rw [if_neg hqp, if_neg hqp]
              refine ⟨rfl, Or.inr ?_⟩
              dsimp only
              rw [Nat.mod_eq_of_lt (by omega : m - 1 - (r + 1) + 1 < m)]; omega
        · -- Exit middle segment (`t = b2 - 1`) -> `b2`: `(1, 1) -> (0, 1)`.
          have htb2 : t.1 = b2 - 1 := by omega
          have hu_eq : t.1 - b1 = (k - 2) * (m - 1) + (m - 2) := by
            have h1' : (k - 1) * (m - 1) = (k - 2) * (m - 1) + (m - 1) := by
              have : k - 1 = (k - 2) + 1 := by omega
              rw [this]; ring
            dsimp [b1, b2] at htb2 ⊢
            omega
          have hdiv : (t.1 - b1) / (m - 1) = k - 2 := by
            rw [hu_eq, mul_comm, Nat.mul_add_div hm1_pos, Nat.div_eq_of_lt (by omega : m - 2 < m - 1), add_zero]
          have hmod : (t.1 - b1) % (m - 1) = m - 2 := by
            rw [hu_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 2 < m - 1)]
          have hk2_odd : (k - 2) % 2 ≠ 0 := by omega
          right
          dsimp only [g]
          rw [dif_neg h1, dif_pos h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_neg h2']
          simp only [hdiv, hmod, if_neg hk2_odd]
          have hv0 : t.1 + 1 - b2 = 0 := by omega
          refine ⟨Fin.ext (by dsimp only; omega), Or.inr (by omega)⟩
      · -- Both `t` and `t + 1` in row-0 segment.
        left
        dsimp only [g]
        rw [dif_neg h1, dif_neg h2, dif_neg (by omega : ¬ t.1 + 1 < b1), dif_neg (by omega : ¬ t.1 + 1 < b2)]
        refine ⟨rfl, Or.inl ?_⟩
        dsimp only
        have ht_lt : t.1 + 1 < k * m := by omega
        have hlt_m : t.1 - b2 + 1 + 1 < m := by dsimp [b2] at ht_lt h2 ⊢; omega
        rw [Nat.mod_eq_of_lt hlt_m]
        dsimp only [b2] at h2 ⊢
        omega

/-- Strong induction on `|G|`: every finite abelian group `G` of order `N ≥ 2` with generating
set `S` has a cyclic ordering `f : Fin N → G` whose consecutive steps are edges of `cayley S`. -/
private lemma abelian_cayley_ordering :
    ∀ (N : ℕ), ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Fintype.card G = N → (hN : 2 ≤ N) → (∀ x y : G, x * y = y * x) →
      ∀ S : Set G, Subgroup.closure S = ⊤ →
      ∃ f : Fin N → G, Function.Injective f ∧
        ∀ i : Fin N, (cayley S).Adj (f i) (f ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro G _ _ _ hcard hN2 hcomm S hS
    classical
    -- Pick a minimum-cardinality generating `Finset T ⊆ S`.
    let P : ℕ → Prop := fun c =>
      ∃ T : Finset G, T.card = c ∧ (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = ⊤
    have hP_ex : ∃ c, P c := by
      let T0 : Finset G := Finset.univ.filter (· ∈ S)
      refine ⟨T0.card, T0, rfl, ?_, ?_⟩
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · have hT0 : (T0 : Set G) = S := by ext x; simp [T0]
        rw [hT0]; exact hS
    let cmin := Nat.find hP_ex
    rcases Nat.find_spec hP_ex with ⟨T, hTcard, hTS, hTgen⟩
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      rw [hTe, Finset.coe_empty, Subgroup.closure_empty] at hTgen
      have h1 : Fintype.card G = 1 := by
        have htop : (⊤ : Subgroup G) = ⊥ := hTgen.symm
        have hsub : Subsingleton G := ⟨fun x y => by
          have hx : x ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top x
          have hy : y ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top y
          rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]⟩
        let _ : Unique G := uniqueOfSubsingleton (1 : G)
        exact Fintype.card_unique
      omega
    rcases hT_ne with ⟨s, hsT⟩
    have hsS : s ∈ S := hTS hsT
    let T' : Finset G := T.erase s
    let H : Subgroup G := Subgroup.closure (T' : Set G)
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hlt : T'.card < cmin := by
        dsimp only [cmin]
        rw [← hTcard]
        exact Finset.card_erase_lt_of_mem hsT
      have hsub' : (T' : Set G) ⊆ S := Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset s T)) hTS
      exact Nat.find_min hP_ex hlt ⟨T', rfl, hsub', htop⟩
    let _ : H.Normal := ⟨fun x hx g => by rw [hcomm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
    let m : ℕ := Fintype.card H
    let k : ℕ := Fintype.card (G ⧸ H)
    have hkm : k * m = N := by
      have hlag := Subgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, hcard, mul_comm] at hlag
      exact hlag
    have hm_pos : 0 < m := Fintype.card_pos
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by have : 0 < k := Fintype.card_pos; omega
      have hmN : m = N := by rw [hk1, one_mul] at hkm; exact hkm
      apply hH_ne_top
      exact Subgroup.eq_top_of_card_eq H (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]; exact hmN)
    -- The coset `q := QuotientGroup.mk s` generates `G ⧸ H`.
    let q : G ⧸ H := QuotientGroup.mk s
    have hq_gen : ∀ x : G ⧸ H, x ∈ Subgroup.zpowers q := by
      intro x
      rcases QuotientGroup.mk_surjective x with ⟨g, rfl⟩
      have hg : g ∈ Subgroup.closure (T : Set G) := by rw [hTgen]; exact Subgroup.mem_top g
      refine Subgroup.closure_induction (p := fun y _ => (QuotientGroup.mk y : G ⧸ H) ∈ Subgroup.zpowers q)
        ?_ ?_ ?_ ?_ hg
      · intro y hy
        by_cases hys : y = s
        · subst hys; exact Subgroup.mem_zpowers q
        · have hyH : y ∈ H := Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hys, hy⟩)
          have h1 : (QuotientGroup.mk y : G ⧸ H) = 1 := (QuotientGroup.eq_one_iff y).mpr hyH
          rw [h1]; exact Subgroup.one_mem _
      · exact Subgroup.one_mem _
      · intro y z _ _ hy hz
        rw [QuotientGroup.mk_mul]
        exact Subgroup.mul_mem _ hy hz
      · intro y _ hy
        rw [QuotientGroup.mk_inv]
        exact Subgroup.inv_mem _ hy
    have hq_ord : orderOf q = k := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hq_gen, Nat.card_eq_fintype_card]
    by_cases hm1 : m = 1
    · -- `H = ⊥`, so `s` generates `G` (`orderOf s = N`).
      have hkN : k = N := by rw [hm1, mul_one] at hkm; exact hkm
      have hHbot : H = ⊥ := by
        ext x
        simp only [Subgroup.mem_bot]
        constructor
        · intro hx
          have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1)
        · rintro rfl; exact H.one_mem
      have hs_ord : orderOf s = N := by
        have hord_eq : orderOf s = orderOf q := by
          apply dvd_antisymm
          · rw [orderOf_dvd_iff_pow_eq_one]
            have h1 : (QuotientGroup.mk (s ^ orderOf q) : G ⧸ H) = 1 := by
              rw [QuotientGroup.mk_pow]; exact pow_orderOf_eq_one q
            have hmemH : s ^ orderOf q ∈ H := (QuotientGroup.eq_one_iff _).mp h1
            have hmemBot : s ^ orderOf q ∈ (⊥ : Subgroup G) := hHbot ▸ hmemH
            exact Subgroup.mem_bot.mp hmemBot
          · rw [orderOf_dvd_iff_pow_eq_one]
            rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]
        omega
      let f : Fin N → G := fun i => s ^ i.1
      have hf_inj : Function.Injective f := fun i j hij => by
        have := i.2; have := j.2
        exact Fin.ext (pow_injOn_Iio_orderOf (show i.1 < orderOf s by omega)
          (show j.1 < orderOf s by omega) hij)
      refine ⟨f, hf_inj, ?_⟩
      intro i
      have hne : f i ≠ f ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ := fun heq => by
        have h1 := congrArg Fin.val (hf_inj heq)
        dsimp only at h1
        have hi := i.2
        by_cases hlast : i.1 + 1 = N
        · rw [hlast, Nat.mod_self] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hmul : (f i)⁻¹ * f ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ = s := by
        dsimp only [f]
        have hmod : (i.1 + 1) % N = (i.1 + 1) % orderOf s := by rw [hs_ord]
        rw [hmod, pow_mod_orderOf, pow_succ, inv_mul_cancel_left]
      unfold cayley
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl (by rw [hmul]; exact hsS)⟩
    · -- `2 ≤ m < N`: apply IH to `H` and lift via `P_k □ C_m`!
      have hm2 : 2 ≤ m := by omega
      have hm_lt : m < N := by nlinarith
      let S' : Set H := {x : H | x.1 ∈ T'}
      have hS'_gen : Subgroup.closure S' = ⊤ := by
        ext ⟨x, hx⟩
        simp only [Subgroup.mem_top, iff_true]
        refine Subgroup.closure_induction (p := fun y (hy : y ∈ H) => (⟨y, hy⟩ : H) ∈ Subgroup.closure S')
          ?_ ?_ ?_ ?_ hx
        · intro y hy
          exact Subgroup.subset_closure hy
        · exact Subgroup.one_mem _
        · intro y z hy hz ihy ihz
          exact Subgroup.mul_mem _ ihy ihz
        · intro y hy ihy
          exact Subgroup.inv_mem _ ihy
      have hHcomm : ∀ x y : H, x * y = y * x := fun x y => Subtype.ext (hcomm x.1 y.1)
      rcases ih m hm_lt H rfl hm2 hHcomm S' hS'_gen with ⟨hH, hhH_inj, hhH_adj⟩
      let h : Fin m → G := fun i => (hH i).1
      have hh_adj : ∀ i : Fin m, (cayley S).Adj (h i) (h ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
        intro i
        have hadj := hhH_adj i
        unfold cayley at hadj ⊢
        rw [SimpleGraph.fromRel_adj] at hadj ⊢
        refine ⟨fun heq => hadj.1 (Subtype.ext heq), ?_⟩
        rcases hadj.2 with h1 | h1
        · left; exact hTS (Finset.erase_subset s T h1)
        · right; exact hTS (Finset.erase_subset s T h1)
      have hbij_prod : Function.Injective (fun p : Fin k × Fin m => s ^ p.1.1 * h p.2) := by
        rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
        have hq_eq : q ^ j₁.1 = q ^ j₂.1 := by
          have hm1 : (QuotientGroup.mk (s ^ j₁.1 * h i₁) : G ⧸ H) =
              QuotientGroup.mk (s ^ j₂.1 * h i₂) := congrArg QuotientGroup.mk heq
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow] at hm1
          have h1 : (QuotientGroup.mk (h i₁) : G ⧸ H) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hH i₁).2
          have h2 : (QuotientGroup.mk (h i₂) : G ⧸ H) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (hH i₂).2
          simpa [q, h1, h2] using hm1
        have hj : j₁ = j₂ := by
          have := j₁.2; have := j₂.2
          exact Fin.ext (pow_injOn_Iio_orderOf (show j₁.1 < orderOf q by omega)
            (show j₂.1 < orderOf q by omega) hq_eq)
        subst hj
        have hi_val : h i₁ = h i₂ := mul_left_cancel heq
        have hi : i₁ = i₂ := hhH_inj (Subtype.ext hi_val)
        exact Prod.ext rfl hi
      -- Choose `gridEven` or `gridOdd` according to parity of `k`.
      have hgrid : ∃ g : Fin (k * m) → Fin k × Fin m,
          Function.Injective g ∧
          ∀ t : Fin (k * m),
            let p := g t
            let q := g ⟨(t.1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩
            (p.1 = q.1 ∧ (q.2.1 = (p.2.1 + 1) % m ∨ p.2.1 = (q.2.1 + 1) % m)) ∨
            (p.2 = q.2 ∧ (q.1.1 = p.1.1 + 1 ∨ p.1.1 = q.1.1 + 1)) := by
        by_cases hev : k % 2 = 0
        · exact exists_grid_cycle_even hk_ge2 hm2 hev
        · exact exists_grid_cycle_odd (by omega) hm2 (by omega)
      rcases hgrid with ⟨g, hg_inj, hg_step⟩
      let eN : Fin N ≃ Fin (k * m) := finCongr hkm.symm
      let f : Fin N → G := fun i => s ^ (g (eN i)).1.1 * h (g (eN i)).2
      refine ⟨f, hbij_prod.comp (hg_inj.comp eN.injective), ?_⟩
      intro i
      have hstep := hg_step (eN i)
      have hnext : eN ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ =
          ⟨((eN i).1 + 1) % (k * m), Nat.mod_lt _ (by nlinarith)⟩ := by
        apply Fin.ext
        simp [eN, hkm]
      dsimp only [f]
      rw [hnext]
      exact grid_step_adj hk_ge2 hm2 hcomm hsS hh_adj hbij_prod hstep

/-- Every connected Cayley graph on a finite abelian group of order `≥ 3` is Hamiltonian. -/
private lemma abelian_cayley_isHamiltonian {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (h3 : 3 ≤ Fintype.card G) (hcomm : ∀ x y : G, x * y = y * x)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    (cayley S).IsHamiltonian := by
  let k : ℕ := Fintype.card G - 2
  have hk : k + 2 = Fintype.card G := by omega
  rcases abelian_cayley_ordering (k + 2) G hk.symm (by omega) hcomm S hS with ⟨f, hf_inj, hf_adj⟩
  have hstep : ∀ a b : Fin (k + 2), b - a = 1 → (cayley S).Adj (f a) (f b) := by
    intro a b hab
    have hba : b = a + 1 := sub_eq_iff_eq_add'.mp hab
    have hb_eq : b = ⟨(a.1 + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ := by
      rw [hba]
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    rw [hb_eq]
    exact hf_adj a
  have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (k + 2)) (cayley S) :=
    ⟨⟨⟨f, fun {a b} hab => (SimpleGraph.cycleGraph_adj.mp hab).elim
      (fun h => (hstep b a h).symm) (hstep a b)⟩, hf_inj⟩⟩
  obtain ⟨v, c, hc, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcopy
  exact fun _ => ⟨v, c,
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen.trans hk⟩⟩

end

theorem main : H1 → H2 → OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H2 := by
  intro h1 h2 G _ _ _ h3 hnp S hS
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · exact abelian_cayley_isHamiltonian h3 hcomm S hS
  · by_cases hsol : Group.IsSolvable G
    · exact h1 G h3 hnp hcomm hsol S hS
    · exact h2 G h3 hnp hcomm hsol S hS

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R2
