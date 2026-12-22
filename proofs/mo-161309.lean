import OMAStatements.S_mo_161309

-- Problem: Monodromy of the hyperelliptic family: the full twist acts trivially on homology
-- Upstream: formal-conjectures statements/mo-161309.lean:0 (declaration OMA.S_mo_161309.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof idea. The vanishing cycles `c_0, …, c_{2g}` form a chain for the form
`ω(x, y) = x ⬝ (J y)`: `ω(c_a, c_b) = 1` if `b = a + 1`, `-1` if `a = b + 1`, `0` otherwise
(the key computation is `J c_{2g} = e_{2g-1}`). Hence, for `P = T_0 T_1 ⋯ T_{2g}`,
`T_{j+1} c_j = c_j + c_{j+1}`, `T_j (c_j + c_{j+1}) = c_{j+1}` and all other twists fix the
relevant cycles, so `P c_j = c_{j+1}` for `j < 2g`. Thus `P^j e_0 = e_j` for `j < 2g`,
`P^{2g} e_0 = c_{2g} = -(e_0 + e_2 + ⋯)`, `P c_{2g} = -(e_1 + e_3 + ⋯)` and
`P (e_1 + e_3 + ⋯) = -e_0`, so `P^{2g+2} e_0 = e_0`; since `e_0` is a cyclic vector,
`P^{2g+2} = 1`.
-/

namespace OMA.MO161309

open OMA.S_mo_161309
open scoped Matrix

/-- `E g k` is the `k`-th standard basis vector (zero when `k ≥ 2g`). -/
def E (g k : ℕ) : Fin (2 * g) → ℤ := fun i => if (i : ℕ) = k then 1 else 0

/-- the last vanishing cycle `c_{2g} = -(e_0 + e_2 + ⋯ + e_{2g-2})` -/
def C (g : ℕ) : Fin (2 * g) → ℤ := fun i => if (i : ℕ) % 2 = 0 then -1 else 0

lemma cyc_lt {g k : ℕ} (hk : k < 2 * g) : cyc g k = E g k := by
  funext i; simp [cyc, E, hk]

lemma cyc_top (g : ℕ) : cyc g (2 * g) = C g := by
  funext i; simp [cyc, C]

/-- the intersection form `ω(x, y) = x ⬝ (J y)` -/
def om (g : ℕ) (x y : Fin (2 * g) → ℤ) : ℤ := x ⬝ᵥ (J g *ᵥ y)

lemma twist_mulVec (g : ℕ) (c x : Fin (2 * g) → ℤ) :
    twist g c *ᵥ x = x + om g x c • c := by
  unfold twist om
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp [dotProduct_comm]

lemma J_transpose (g : ℕ) : (J g)ᵀ = -J g := by
  ext i j
  simp only [J, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> omega

lemma om_anti (g : ℕ) (x y : Fin (2 * g) → ℤ) : om g x y = - om g y x := by
  unfold om
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, J_transpose, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

lemma om_self (g : ℕ) (x : Fin (2 * g) → ℤ) : om g x x = 0 := by
  have := om_anti g x x
  linarith

lemma om_add_left (g : ℕ) (x y z : Fin (2 * g) → ℤ) : om g (x + y) z = om g x z + om g y z := by
  unfold om; rw [add_dotProduct]

/-- action of `J` on a vector given by a function of the index -/
lemma J_mulVec (g : ℕ) (Y : ℕ → ℤ) (i : Fin (2 * g)) :
    (J g *ᵥ (fun j : Fin (2 * g) => Y j)) i =
      (if (i : ℕ) + 1 < 2 * g then Y (i + 1) else 0) - (if 1 ≤ (i : ℕ) then Y (i - 1) else 0) := by
  have key : (J g *ᵥ (fun j : Fin (2 * g) => Y j)) i =
      ∑ m ∈ Finset.range (2 * g), ((if m = (i : ℕ) + 1 then Y m else 0) -
        (if m = (i : ℕ) - 1 then (if 1 ≤ (i : ℕ) then Y m else 0) else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => (if m = (i : ℕ) + 1 then Y m else 0) -
        (if m = (i : ℕ) - 1 then (if 1 ≤ (i : ℕ) then Y m else 0) else 0)) (2 * g)]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    simp only [J, Matrix.of_apply]
    split_ifs <;> omega
  rw [key, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  by_cases h1 : 1 ≤ (i : ℕ)
  · have : (i : ℕ) - 1 < 2 * g := by omega
    simp [h1, this]
  · simp [h1]

lemma E_eq (g k : ℕ) : E g k = fun j : Fin (2 * g) => (fun m : ℕ => if m = k then (1 : ℤ) else 0) j := rfl

lemma C_eq (g : ℕ) : C g = fun j : Fin (2 * g) => (fun m : ℕ => if m % 2 = 0 then (-1 : ℤ) else 0) j := rfl

lemma J_C (g : ℕ) : J g *ᵥ C g = E g (2 * g - 1) := by
  ext i
  have h := J_mulVec g (fun m => if m % 2 = 0 then (-1 : ℤ) else 0) i
  rw [show (J g *ᵥ C g) i = _ from h]
  simp only [E]
  have hi := i.isLt
  rcases Nat.even_or_odd (i : ℕ) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h1 : ((i : ℕ) + 1) % 2 = 1 := by omega
    by_cases h0 : 1 ≤ (i : ℕ)
    · have h2 : ((i : ℕ) - 1) % 2 = 1 := by omega
      simp [h1, h2, h0]; omega
    · simp [h1, h0]; omega
  · have h1 : ((i : ℕ) + 1) % 2 = 0 := by omega
    have h0 : 1 ≤ (i : ℕ) := by omega
    have h2 : ((i : ℕ) - 1) % 2 = 0 := by omega
    by_cases h3 : (i : ℕ) + 1 < 2 * g
    · simp [h1, h2, h0, h3]; omega
    · simp [h2, h0, h3]; omega

lemma om_E (g a : ℕ) (ha : a < 2 * g) (y : Fin (2 * g) → ℤ) :
    om g (E g a) y = (J g *ᵥ y) ⟨a, ha⟩ := by
  unfold om dotProduct E
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma om_E_E (g a b : ℕ) (ha : a < 2 * g) (hb : b < 2 * g) :
    om g (E g a) (E g b) = if b = a + 1 then 1 else if a = b + 1 then -1 else 0 := by
  rw [om_E g a ha]
  have h := J_mulVec g (fun m => if m = b then (1 : ℤ) else 0) ⟨a, ha⟩
  rw [show (J g *ᵥ E g b) ⟨a, ha⟩ = _ from h]
  simp only
  split_ifs <;> omega

lemma om_E_C (g a : ℕ) (ha : a < 2 * g) :
    om g (E g a) (C g) = if a = 2 * g - 1 then 1 else 0 := by
  rw [om_E g a ha, J_C]
  simp [E]

lemma om_C_E (g b : ℕ) (hb : b < 2 * g) :
    om g (C g) (E g b) = if b = 2 * g - 1 then -1 else 0 := by
  rw [om_anti, om_E_C g b hb]
  split_ifs <;> simp

lemma om_cyc (g a b : ℕ) (ha : a ≤ 2 * g) (hb : b ≤ 2 * g) :
    om g (cyc g a) (cyc g b) = if b = a + 1 then 1 else if a = b + 1 then -1 else 0 := by
  rcases Nat.lt_or_ge a (2 * g) with ha' | ha'
  · rcases Nat.lt_or_ge b (2 * g) with hb' | hb'
    · rw [cyc_lt ha', cyc_lt hb', om_E_E g a b ha' hb']
    · have hb2 : b = 2 * g := by omega
      subst hb2
      rw [cyc_lt ha', cyc_top, om_E_C g a ha']
      split_ifs <;> omega
  · have ha2 : a = 2 * g := by omega
    subst ha2
    rcases Nat.lt_or_ge b (2 * g) with hb' | hb'
    · rw [cyc_top, cyc_lt hb', om_C_E g b hb']
      split_ifs <;> omega
    · have hb2 : b = 2 * g := by omega
      subst hb2
      rw [cyc_top, om_self]
      split_ifs <;> omega

lemma T_fix (g k m : ℕ) (hk : k ≤ 2 * g) (hm : m ≤ 2 * g) (h : m + 2 ≤ k ∨ k + 2 ≤ m) :
    twist g (cyc g k) *ᵥ cyc g m = cyc g m := by
  rw [twist_mulVec, om_cyc g m k hm hk]
  have h1 : ¬ k = m + 1 := by omega
  have h2 : ¬ m = k + 1 := by omega
  simp [h1, h2]

lemma T_up (g j : ℕ) (hj : j + 1 ≤ 2 * g) :
    twist g (cyc g (j + 1)) *ᵥ cyc g j = cyc g j + cyc g (j + 1) := by
  rw [twist_mulVec, om_cyc g j (j + 1) (by omega) hj]
  simp

lemma T_down (g j : ℕ) (hj : j + 1 ≤ 2 * g) :
    twist g (cyc g j) *ᵥ (cyc g j + cyc g (j + 1)) = cyc g (j + 1) := by
  rw [twist_mulVec, om_add_left, om_cyc g j j (by omega) (by omega),
    om_cyc g (j + 1) j hj (by omega)]
  have h1 : ¬ j = j + 1 := by omega
  have h2 : ¬ j = j + 1 + 1 := by omega
  simp only [h1, h2, if_false, if_true]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- prefix products `T_0 T_1 ⋯ T_{m-1}` -/
def Q (g m : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  ((List.range m).map fun k => twist g (cyc g k)).prod

lemma Q_succ (g m : ℕ) : Q g (m + 1) = Q g m * twist g (cyc g m) := by
  simp [Q, List.range_succ, List.prod_append]

lemma Q_fix (g : ℕ) (x : Fin (2 * g) → ℤ) : ∀ m, (∀ k < m, twist g (cyc g k) *ᵥ x = x) →
    Q g m *ᵥ x = x := by
  intro m
  induction m with
  | zero => intro _; simp [Q]
  | succ m ih =>
    intro hx
    rw [Q_succ, ← Matrix.mulVec_mulVec, hx m (by omega), ih (fun k hk => hx k (by omega))]

lemma Q_shift (g j : ℕ) (hj : j + 1 ≤ 2 * g) : ∀ m, j + 2 ≤ m → m ≤ 2 * g + 1 →
    Q g m *ᵥ cyc g j = cyc g (j + 1) := by
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _
    rw [show j + 2 = j + 1 + 1 by ring, Q_succ, Q_succ, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, T_up g j hj, T_down g j hj]
    apply Q_fix
    intro k hk
    exact T_fix g k (j + 1) (by omega) hj (by omega)
  | succ m hm ih =>
    intro hm2
    rw [Q_succ, ← Matrix.mulVec_mulVec, T_fix g m j (by omega) (by omega) (by omega),
      ih (by omega)]


lemma C_sum (g : ℕ) : C g = -∑ m ∈ Finset.range g, E g (2 * m) := by
  ext i
  simp only [C, E, Pi.neg_apply, Finset.sum_apply]
  have hi := i.isLt
  rcases Nat.even_or_odd (i : ℕ) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h1 : (i : ℕ) % 2 = 0 := by omega
    have h2 : ∀ m, ((i : ℕ) = 2 * m ↔ m = r) := fun m => by omega
    simp only [h1, if_true, h2]
    rw [Finset.sum_ite_eq']
    have : r ∈ Finset.range g := Finset.mem_range.2 (by omega)
    simp [this]
  · have h1 : ¬ (i : ℕ) % 2 = 0 := by omega
    simp only [h1, if_false]
    rw [Finset.sum_eq_zero (fun m _ => if_neg (by omega))]
    simp

lemma col_E (g : ℕ) (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (i j : Fin (2 * g)) :
    (M *ᵥ E g j) i = M i j := by
  simp only [Matrix.mulVec, dotProduct, E]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem solution_main : ∀ g : ℕ,
    ((List.range (2 * g + 1)).map fun k => twist g (cyc g k)).prod ^ (2 * g + 2) = 1 := by
  intro g
  change Q g (2 * g + 1) ^ (2 * g + 2) = 1
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · ext i j; exact absurd i.isLt (by simp)
  set P := Q g (2 * g + 1) with hP
  have hA : ∀ j, j + 1 ≤ 2 * g → P *ᵥ cyc g j = cyc g (j + 1) :=
    fun j hj => Q_shift g j hj (2 * g + 1) (by omega) le_rfl
  have hstep : ∀ j, j + 1 < 2 * g → P *ᵥ E g j = E g (j + 1) := by
    intro j hj
    have := hA j (by omega)
    rwa [cyc_lt (by omega), cyc_lt hj] at this
  have htop : P *ᵥ E g (2 * g - 1) = C g := by
    have := hA (2 * g - 1) (by omega)
    rwa [cyc_lt (by omega), show 2 * g - 1 + 1 = 2 * g by omega, cyc_top] at this
  have hpow : ∀ j, j < 2 * g → P ^ j *ᵥ E g 0 = E g j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), hstep j hj]
  have h2g : P ^ (2 * g) *ᵥ E g 0 = C g := by
    have e : P ^ (2 * g) = P * P ^ (2 * g - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e, ← Matrix.mulVec_mulVec, hpow (2 * g - 1) (by omega), htop]
  have hrange : Finset.range g = Finset.range ((g - 1) + 1) := by
    congr 1; omega
  have hPC : P *ᵥ C g = -∑ m ∈ Finset.range g, E g (2 * m + 1) := by
    rw [C_sum, Matrix.mulVec_neg, Matrix.mulVec_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    exact hstep (2 * m) (by simp at hm; omega)
  have hPO : P *ᵥ (∑ m ∈ Finset.range g, E g (2 * m + 1)) = -E g 0 := by
    rw [Matrix.mulVec_sum, hrange, Finset.sum_range_succ]
    have hlast : P *ᵥ E g (2 * (g - 1) + 1) = C g := by
      rw [show 2 * (g - 1) + 1 = 2 * g - 1 by omega]; exact htop
    rw [hlast, C_sum, hrange, Finset.sum_range_succ']
    have hmid : ∀ m ∈ Finset.range (g - 1), P *ᵥ E g (2 * m + 1) = E g (2 * (m + 1)) := by
      intro m hm
      rw [hstep (2 * m + 1) (by simp at hm; omega)]
      congr 1
    rw [Finset.sum_congr rfl hmid]
    simp only [mul_zero]
    abel
  have h22 : P ^ (2 * g + 2) *ᵥ E g 0 = E g 0 := by
    rw [show 2 * g + 2 = 2 * g + 1 + 1 by ring, pow_succ', pow_succ', ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h2g, hPC, Matrix.mulVec_neg, hPO, neg_neg]
  have hall : ∀ j, j < 2 * g → P ^ (2 * g + 2) *ᵥ E g j = E g j := by
    intro j hj
    rw [← hpow j hj, Matrix.mulVec_mulVec, pow_mul_comm, ← Matrix.mulVec_mulVec, h22]
  ext i j
  have h := congrFun (hall j j.isLt) i
  rw [col_E] at h
  rw [h, Matrix.one_apply]
  simp only [E, Fin.ext_iff]

end OMA.MO161309

theorem OMA.solution : type_of% @OMA.S_mo_161309.main := OMA.MO161309.solution_main
