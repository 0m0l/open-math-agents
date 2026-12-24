import OMAStatements.S_mo_261335
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242w2C

open OMA.S_mo_261335 Polynomial Filter

def good (m : ℕ) (v : Exponent) : Prop :=
  0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 2 * v.1 + v.2.1 ≤ (m : ℤ) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ (m : ℤ)

theorem allowed_of_good {m : ℕ} {v : Exponent} (h : good m v) (c : Chart) : allowed m c v := by
  obtain ⟨a, b, c'⟩ := c
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a <;> cases b <;> cases c' <;> simp only [allowed] <;> simp <;> omega

theorem exists_not_allowed {m : ℕ} {v : Exponent} (h : ¬ good m v) : ∃ c, ¬ allowed m c v := by
  by_contra hc
  push Not at hc
  have e1 := hc (false, false, false)
  have e2 := hc (false, true, false)
  have e3 := hc (false, false, true)
  simp only [allowed] at e1 e2 e3
  simp at e1 e2 e3
  exact h ⟨by omega, by omega, by omega, by omega, by omega⟩

def S (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p => 2 * p.1 + p.2.1 ≤ m)

theorem mem_S {m : ℕ} (p : ℕ × ℕ × ℕ) :
    p ∈ S m ↔ 2 * p.1 + p.2.1 ≤ m ∧ p.2.2 ≤ m := by
  obtain ⟨a, b, c⟩ := p
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

def ι (p : ℕ × ℕ × ℕ) : Exponent := ((p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ))

def τ (v : Exponent) : ℕ × ℕ × ℕ := (v.1.toNat, v.2.1.toNat, v.2.2.toNat)

theorem good_ι {m : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ S m) : good m (ι p) := by
  rw [mem_S] at hp
  simp only [good, ι]
  omega

theorem τ_mem {m : ℕ} {v : Exponent} (h : good m v) : τ v ∈ S m := by
  rw [mem_S]
  simp only [τ]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  omega

theorem ι_τ {m : ℕ} {v : Exponent} (h : good m v) : ι (τ v) = v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a, b, c⟩ := v
  simp only [ι, τ, Prod.mk.injEq]
  simp at h1 h2 h4
  omega

theorem τ_ι (p : ℕ × ℕ × ℕ) : τ (ι p) = p := by
  obtain ⟨a, b, c⟩ := p
  simp [ι, τ]

def c0 : Chart := (false, false, false)

noncomputable def equivS (K : Type) [Field K] (m : ℕ) : sections K m ≃ₗ[K] (S m → K) := by
  classical
  exact
  { toFun := fun f p => f.1 c0 (ι p.1)
    invFun := fun g => ⟨fun _ v => if h : good m v then g ⟨τ v, τ_mem h⟩ else 0, by
      refine ⟨?_, ?_⟩
      · intro c v hv
        show (if h : good m v then g ⟨τ v, τ_mem h⟩ else 0) = 0
        rw [dif_neg]
        intro hg
        exact hv (allowed_of_good hg c)
      · intro c d v
        rfl⟩
    map_add' := fun f g => rfl
    map_smul' := fun r f => rfl
    left_inv := by
      intro f
      apply Subtype.ext
      funext c v
      simp only
      by_cases hg : good m v
      · rw [dif_pos hg]
        simp only [ι_τ hg]
        exact f.2.2 c0 c v
      · rw [dif_neg hg]
        obtain ⟨c', hc'⟩ := exists_not_allowed hg
        rw [f.2.2 c c' v, f.2.1 c' v hc']
    right_inv := by
      intro g
      funext p
      simp only
      rw [dif_pos (good_ι p.2)]
      congr 1 }

def F (m : ℕ) : ℕ := ∑ a ∈ Finset.range (m + 1), (m + 1 - 2 * a)

theorem F_add_two (m : ℕ) : F (m + 2) = F m + (m + 3) := by
  unfold F
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have : ∀ a ∈ Finset.range (m + 1), (m + 2 + 1 - 2 * (a + 1)) = m + 1 - 2 * a := by
    intro a _
    omega
  rw [Finset.sum_congr rfl this]
  omega

theorem F_formula (m : ℕ) : 4 * F m + m % 2 = (m + 2) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [F]
    | 1, _ => simp [F, Finset.sum_range_succ]
    | k + 2, ih =>
      rw [F_add_two]
      have := ih k (by omega)
      have h2 : (k + 2) % 2 = k % 2 := by omega
      rw [h2]
      nlinarith

theorem card_S (m : ℕ) : (S m).card = F m * (m + 1) := by
  rw [S, Finset.card_filter, Finset.sum_product, F, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product]
  have hc : ∀ x ∈ Finset.range (m + 1), (∑ y ∈ Finset.range (m + 1),
      (if 2 * (a, x, y).1 + (a, x, y).2.1 ≤ m then 1 else 0)) =
      (if 2 * a + x ≤ m then 1 else 0) * (m + 1) := by
    intro x _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hc]
  rw [← Finset.sum_mul, ← Finset.card_filter]
  have : (Finset.range (m + 1)).filter (fun b => 2 * a + b ≤ m) = Finset.range (m + 1 - 2 * a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem h_eq (K : Type) [Field K] (m : ℕ) : h K m = F m * (m + 1) := by
  unfold h
  rw [(equivS K m).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_S]

theorem part1 (K : Type) [Field K] (m : ℕ) : 4 * h K m = ((m + 2)^2 - m % 2) * (m + 1) := by
  rw [h_eq, ← F_formula m]
  rw [Nat.add_sub_cancel]
  ring

theorem h_even (K : Type) [Field K] (k : ℕ) :
    (h K (2 * k) : ℝ) = ((2 * k : ℕ) + 1) * ((2 * k : ℕ) + 2) ^ 2 / 4 := by
  have e := part1 K (2 * k)
  have h2 : (2 * k) % 2 = 0 := by omega
  rw [h2, Nat.sub_zero] at e
  have e' : (4 : ℝ) * (h K (2 * k) : ℝ) = (((2 * k : ℕ) : ℝ) + 2) ^ 2 * (((2 * k : ℕ) : ℝ) + 1) := by
    exact_mod_cast e
  linarith

theorem h_odd (K : Type) [Field K] (k : ℕ) :
    (h K (2 * k + 1) : ℝ) = ((2 * k + 1 : ℕ) + 1) * ((2 * k + 1 : ℕ) + 2) ^ 2 / 4
      - (((2 * k + 1 : ℕ) : ℝ) + 1) / 4 := by
  have e := part1 K (2 * k + 1)
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  rw [h2] at e
  have h3 : (2 * k + 1 + 2) ^ 2 - 1 = 4 * ((k + 1) * (k + 2)) := by
    have : (2 * k + 1 + 2) ^ 2 = 4 * ((k + 1) * (k + 2)) + 1 := by ring
    omega
  rw [h3] at e
  have e' : (4 : ℝ) * (h K (2 * k + 1) : ℝ) =
      4 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((2 * (k : ℝ) + 1) + 1) := by
    exact_mod_cast e
  push_cast
  nlinarith

noncomputable def R : ℝ[X] := C (1 / 4 : ℝ) * (X + 1) * (X + 2) ^ 2

theorem eval_R (x : ℝ) : R.eval x = (x + 1) * (x + 2) ^ 2 / 4 := by
  simp [R]
  ring

theorem part2 (K : Type) [Field K] (P : ℝ[X]) (B : ℝ) :
    ∃ m : ℕ, B < |(h K m : ℝ) - P.eval (m : ℝ)| := by
  by_contra hcon
  push Not at hcon
  set T := P - R with hT
  have heven : ∀ k : ℕ, |T.eval ((2 * k : ℕ) : ℝ)| ≤ B := by
    intro k
    have := hcon (2 * k)
    rw [h_even] at this
    rw [hT, eval_sub, eval_R, abs_sub_comm]
    convert this using 2
  have hdeg : T.degree ≤ 0 := by
    by_contra hd
    push Not at hd
    have ht := Polynomial.abs_tendsto_atTop T hd
    obtain ⟨N, hN⟩ := (ht.eventually_gt_atTop B).exists_forall_of_atTop
    have := hN ((2 * ⌈N⌉₊ : ℕ) : ℝ) (by
      have := Nat.le_ceil N
      push_cast
      have : (0 : ℝ) ≤ ⌈N⌉₊ := by positivity
      linarith)
    linarith [heven ⌈N⌉₊]
  have hTc := eq_C_of_degree_le_zero hdeg
  set c := T.coeff 0
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (B + |c|))
  have := hcon (2 * k + 1)
  rw [h_odd] at this
  have hP : P = R + C c := by rw [← hTc, hT]; ring
  rw [hP, eval_add, eval_C, eval_R] at this
  have e : ((2 * k + 1 : ℕ) + 1) * ((2 * k + 1 : ℕ) + 2) ^ 2 / 4 - (((2 * k + 1 : ℕ) : ℝ) + 1) / 4
      - ((((2 * k + 1 : ℕ) : ℝ) + 1) * (((2 * k + 1 : ℕ) : ℝ) + 2) ^ 2 / 4 + c)
      = -(((k : ℝ) + 1) / 2 + c) := by
    push_cast; ring
  rw [e, abs_neg] at this
  have := le_abs_self ((k + 1 : ℝ) / 2 + c)
  have := neg_abs_le c
  linarith

end OMA.X242w2C

theorem OMA.solution : type_of% @OMA.S_mo_261335.main :=
  fun K _ => ⟨OMA.X242w2C.part1 K, OMA.X242w2C.part2 K⟩
