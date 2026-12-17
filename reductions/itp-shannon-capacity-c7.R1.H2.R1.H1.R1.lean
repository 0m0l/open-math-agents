import OMAReductions.R_itp_shannon_capacity_c7_R1_H2_R1
import Mathlib

/-!
# Shannon Capacity of Odd Cycles: Analytic Lovász-Theta Floor Bound, `α(C_7^⊠2) ≥ 10`, and `C_7` (`m ≥ 2`) vs `k ≥ 4` Split

Refines `itp-shannon-capacity-c7.R1.H2.R1.H1` by proving unconditionally:
1. For every `k ≥ 3`, `0 < lovaszThetaOddCycle (2 * k + 1) < k + 1 / 2`, and hence
   `⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k`.
2. Explicit 10-vertex independent set in `strongPow (cycleGraph 7) 2`, proving
   `10 ≤ (strongPow (cycleGraph 7) 2).indepNum`.
3. Supermultiplicativity on strong powers yields `(strongPow G a).indepNum ^ b ≤ (strongPow G (a * b)).indepNum`;
   combining this with `10 ≤ α(C_7^⊠2)` and `⌊θ(C_7)⌋₊ ≤ 3` proves that `m = 1` is impossible for
   `C_7` (every valid block length `m` for `k = 3` necessarily satisfies `2 ≤ m`).

We split `R1.H2.R1.H1` into `H1` (`k = 3`, the flagship `C_7` case with `2 ≤ m`) and `H2`
(`4 ≤ k`, all larger odd cycles `C_9, C_{11}, ...`, carrying `⌊θ(C_{2k+1})⌋₊ ≤ k`).
-/

namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1

open OMA.S_itp_shannon_capacity_c7 SimpleGraph

private lemma lovaszTheta_bounds (k : ℕ) (hk : 3 ≤ k) :
    0 < lovaszThetaOddCycle (2 * k + 1) ∧ lovaszThetaOddCycle (2 * k + 1) < (k : ℝ) + 1 / 2 := by
  unfold lovaszThetaOddCycle
  set n : ℕ := 2 * k + 1
  have hn7 : (7 : ℝ) ≤ (n : ℝ) := by
    have : 7 ≤ n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have harg_pos : 0 < Real.pi / (n : ℝ) := div_pos hpi_pos hn_pos
  have harg_lt_half : Real.pi / (n : ℝ) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left hpi_pos (by norm_num) (by linarith)
  have harg_lt_pi : Real.pi / (n : ℝ) < Real.pi := by linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt_half⟩
  have hcos_lt_one : Real.cos (Real.pi / (n : ℝ)) < 1 := by
    have hanti := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨harg_pos.le, harg_lt_pi.le⟩ harg_pos
    simpa [Real.cos_zero] using hanti
  have hden_pos : 0 < 1 + Real.cos (Real.pi / (n : ℝ)) := by linarith
  constructor
  · exact div_pos (mul_pos hn_pos hcos_pos) hden_pos
  · rw [div_lt_iff₀ hden_pos]
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by
      simp only [n]
      push_cast
      ring
    rw [hn_cast] at hcos_lt_one hn_pos ⊢
    nlinarith

private lemma lovaszTheta_floor_le (k : ℕ) (hk : 3 ≤ k) :
    ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k := by
  have hlt : lovaszThetaOddCycle (2 * k + 1) < ((k + 1 : ℕ) : ℝ) := by
    have hb := (lovaszTheta_bounds k hk).2
    push_cast
    linarith
  have hfloor : ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ < k + 1 :=
    (Nat.floor_lt (lovaszTheta_bounds k hk).1.le).mpr hlt
  omega

private def c7PairPts : Fin 10 → Fin 2 → Fin 7
  | ⟨0, _⟩ => ![0, 0]
  | ⟨1, _⟩ => ![0, 2]
  | ⟨2, _⟩ => ![1, 4]
  | ⟨3, _⟩ => ![2, 0]
  | ⟨4, _⟩ => ![2, 2]
  | ⟨5, _⟩ => ![3, 4]
  | ⟨6, _⟩ => ![4, 1]
  | ⟨7, _⟩ => ![4, 6]
  | ⟨8, _⟩ => ![5, 3]
  | ⟨9, _⟩ => ![6, 5]

private lemma c7PairPts_inj : Function.Injective c7PairPts := by
  decide

private lemma c7PairPts_indep :
    ∀ i j : Fin 10, i ≠ j →
      ¬ ((c7PairPts i 0 = c7PairPts j 0 ∨
            c7PairPts i 0 - c7PairPts j 0 = 1 ∨ c7PairPts j 0 - c7PairPts i 0 = 1) ∧
         (c7PairPts i 1 = c7PairPts j 1 ∨
            c7PairPts i 1 - c7PairPts j 1 = 1 ∨ c7PairPts j 1 - c7PairPts i 1 = 1)) := by
  decide

private lemma ten_le_c7_sq_indepNum :
    10 ≤ (strongPow (cycleGraph 7) 2).indepNum := by
  let S : Finset (Fin 2 → Fin 7) := Finset.univ.image c7PairPts
  have hcard : S.card = 10 := by
    rw [Finset.card_image_of_injective _ c7PairPts_inj, Finset.card_fin]
  have hind : (strongPow (cycleGraph 7) 2).IsIndepSet (S : Set (Fin 2 → Fin 7)) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hxy (congrArg c7PairPts h)
    have h0 := hadj.2 0
    have h1 := hadj.2 1
    have h0' : c7PairPts i 0 = c7PairPts j 0 ∨
        c7PairPts i 0 - c7PairPts j 0 = 1 ∨ c7PairPts j 0 - c7PairPts i 0 = 1 := by
      rcases h0 with heq | hadj0
      · exact Or.inl heq
      · right
        simpa [SimpleGraph.cycleGraph_adj] using hadj0
    have h1' : c7PairPts i 1 = c7PairPts j 1 ∨
        c7PairPts i 1 - c7PairPts j 1 = 1 ∨ c7PairPts j 1 - c7PairPts i 1 = 1 := by
      rcases h1 with heq | hadj1
      · exact Or.inl heq
      · right
        simpa [SimpleGraph.cycleGraph_adj] using hadj1
    exact c7PairPts_indep i j hij ⟨h0', h1'⟩
  exact hcard ▸ hind.card_le_indepNum

private lemma tensor_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℕ) :
    (strongPow G a).indepNum ^ b ≤ (strongPow G (a * b)).indepNum := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := (strongPow G a).exists_isNIndepSet_indepNum
  let Φ : (Fin b → S) → (Fin (a * b) → V) := fun f idx =>
    (f ⟨idx.val / a, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).1
      ⟨idx.val % a, Nat.mod_lt idx.val (by
        by_contra h0
        have ha0 : a = 0 := by omega
        have hlt : idx.val < a * b := idx.isLt
        have hzero : a * b = 0 := by rw [ha0, zero_mul]
        omega)⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    ext j k
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => by have := k.isLt; omega)
    have hidx : j.val * a + k.val < a * b := by
      have hj : j.val + 1 ≤ b := j.isLt
      have hk : k.val < a := k.isLt
      nlinarith
    have hval := congrFun hfg ⟨j.val * a + k.val, hidx⟩
    have hdiv : (j.val * a + k.val) / a = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha_pos, Nat.div_eq_of_lt k.isLt, zero_add]
    have hmod : (j.val * a + k.val) % a = k.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    simpa [Φ, hdiv, hmod] using hval
  let T : Finset (Fin (a * b) → V) := Finset.univ.image Φ
  have hT_card : T.card = (strongPow G a).indepNum ^ b := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, hS_card]
  have hT_ind : (strongPow G (a * b)).IsIndepSet (T : Set (Fin (a * b) → V)) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨f, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨g, _, rfl⟩
    have hfg : f ≠ g := fun h => hxy (congrArg Φ h)
    have hex : ∃ j : Fin b, f j ≠ g j := by
      by_contra hall
      push Not at hall
      exact hfg (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hne_val : (f j).1 ≠ (g j).1 := fun h => hj (Subtype.ext h)
    have hadj_a : (strongPow G a).Adj (f j).1 (g j).1 := by
      refine ⟨hne_val, fun k => ?_⟩
      have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => by have := k.isLt; omega)
      have hidx : j.val * a + k.val < a * b := by
        have hj' : j.val + 1 ≤ b := j.isLt
        have hk' : k.val < a := k.isLt
        nlinarith
      have hstep := hadj.2 ⟨j.val * a + k.val, hidx⟩
      have hdiv : (j.val * a + k.val) / a = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha_pos, Nat.div_eq_of_lt k.isLt, zero_add]
      have hmod : (j.val * a + k.val) % a = k.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      simpa [Φ, hdiv, hmod] using hstep
    exact hS_ind (f j).2 (g j).2 hne_val hadj_a
  exact hT_card ▸ hT_ind.card_le_indepNum

/-- Necessary-condition theorem: no `m = 1` witness can satisfy the `C_7` packing bound, so
any valid witness for `C_7` necessarily has `2 ≤ m`. -/
lemma c7_block_length_ge_two (m : ℕ) (hm : 0 < m)
    (hpack : ∀ J : ℕ, ∃ j ≥ J,
      (strongPow (cycleGraph 7) (m * j.factorial)).indepNum ≤
        ⌊lovaszThetaOddCycle 7 ^ m⌋₊ ^ j.factorial) :
    2 ≤ m := by
  by_contra hm2
  have hm1 : m = 1 := by omega
  subst hm1
  obtain ⟨j, hj2, hbound⟩ := hpack 2
  have hdvd : 2 ∣ j.factorial := Nat.dvd_factorial (by decide) hj2
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    have hpos := Nat.factorial_pos j
    omega
  have hlow : 10 ^ q ≤ (strongPow (cycleGraph 7) (1 * j.factorial)).indepNum := by
    rw [one_mul, hq]
    calc 10 ^ q
        ≤ (strongPow (cycleGraph 7) 2).indepNum ^ q :=
          Nat.pow_le_pow_left ten_le_c7_sq_indepNum q
      _ ≤ (strongPow (cycleGraph 7) (2 * q)).indepNum :=
          tensor_indepNum (cycleGraph 7) 2 q
  have hfl3 : ⌊lovaszThetaOddCycle 7 ^ 1⌋₊ ≤ 3 := by
    simpa only [pow_one] using lovaszTheta_floor_le 3 le_rfl
  have hup : ⌊lovaszThetaOddCycle 7 ^ 1⌋₊ ^ j.factorial ≤ 9 ^ q := by
    rw [hq, pow_mul]
    have hsq : ⌊lovaszThetaOddCycle 7 ^ 1⌋₊ ^ 2 ≤ 9 := by
      have : ⌊lovaszThetaOddCycle 7 ^ 1⌋₊ ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hfl3 2
      omega
    exact Nat.pow_le_pow_left hsq q
  have hlt : 9 ^ q < 10 ^ q := Nat.pow_lt_pow_left (by decide) hq_pos.ne'
  omega

/-- Flagship `C_7` case (`k = 3`), with `2 ≤ m` (proved necessary by `c7_block_length_ge_two`). -/
def H1 : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∀ J : ℕ, ∃ j ≥ J,
    (strongPow (cycleGraph 7) (m * j.factorial)).indepNum ≤
      ⌊lovaszThetaOddCycle 7 ^ m⌋₊ ^ j.factorial

/-- Higher odd cycles `C_{2k+1}` (`4 ≤ k`), carrying the proved floor bound
`⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k →
    ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, ∃ j ≥ J,
      (strongPow (cycleGraph (2 * k + 1)) (m * j.factorial)).indepNum ≤
        ⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ ^ j.factorial

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨m, hm2, hpack⟩ := h1
    exact ⟨m, by omega, hpack⟩
  · exact h2 k (by omega) (lovaszTheta_floor_le k hk)

end OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1
