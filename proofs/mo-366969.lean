import OMAStatements.S_mo_366969
import Mathlib

open OMA.S_mo_366969

namespace OMA.P366969

variable {n : ℕ}

lemma sw_sw (i : Fin n) (x : Fin (n + 1) → Bool) : sw i (sw i x) = x := by
  funext j; simp [sw]

lemma sw_eq_iff (i : Fin n) (x : Fin (n + 1) → Bool) :
    sw i x = x ↔ x i.castSucc = x i.succ := by
  constructor
  · intro h
    have := congrFun h i.castSucc
    simp [sw] at this
    exact this.symm
  · intro h
    funext j
    simp only [sw]
    rcases eq_or_ne j i.castSucc with rfl | h1
    · simp [h]
    rcases eq_or_ne j i.succ with rfl | h2
    · simp [h]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma acc_of_eq (p : Fin (n + 1) → ℝ) (i : Fin n) (x : Fin (n + 1) → Bool)
    (h : x i.castSucc = x i.succ) : acc p i x = 0 := by
  unfold acc
  rw [h]
  cases x i.succ <;> simp

lemma sum_K (p : Fin (n + 1) → ℝ) (i : Fin n) (x : Fin (n + 1) → Bool) :
    ∑ y, K p i x y = 1 := by
  unfold K
  rw [Finset.sum_add_distrib]
  by_cases hs : sw i x = x
  · have h0 := acc_of_eq p i x ((sw_eq_iff i x).mp hs)
    simp [hs, h0]
  · have : ∑ y : Fin (n + 1) → Bool, (if y = sw i x ∧ y ≠ x then acc p i x else 0) = acc p i x := by
      rw [Finset.sum_eq_single (sw i x)]
      · simp [hs]
      · intro b _ hb; simp [hb]
      · simp
    rw [this]
    simp

/-- the factor of position j -/
def f (p : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (v : Bool) : ℝ := if v then 1 - p j else p j

lemma w_split (p : Fin (n + 1) → ℝ) (i : Fin n) (x : Fin (n + 1) → Bool) :
    w p x = (∏ j ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))ᶜ, f p j (x j)) *
      (f p i.castSucc (x i.castSucc) * f p i.succ (x i.succ)) := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [w, ← Finset.prod_compl_mul_prod ({i.castSucc, i.succ} : Finset (Fin (n + 1))),
    Finset.prod_pair hne]
  rfl

lemma C_sw (p : Fin (n + 1) → ℝ) (i : Fin n) (x : Fin (n + 1) → Bool) :
    (∏ j ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))ᶜ, f p j (sw i x j)) =
      ∏ j ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))ᶜ, f p j (x j) := by
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp only [sw, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]

lemma mul_min_div (a b : ℝ) (ha : 0 < a) : a * min 1 (b / a) = min a b := by
  rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']

lemma core (p : Fin (n + 1) → ℝ) (hp : ∀ j, 0 < p j ∧ p j < 1) (i : Fin n)
    (x : Fin (n + 1) → Bool) : w p (sw i x) * acc p i (sw i x) = w p x * acc p i x := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hsa : sw i x i.castSucc = x i.succ := by simp [sw]
  have hsb : sw i x i.succ = x i.castSucc := by simp [sw]
  rw [w_split p i (sw i x), w_split p i x, C_sw]
  set C := ∏ j ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1)))ᶜ, f p j (x j)
  have pa := hp i.castSucc
  have pb := hp i.succ
  unfold acc
  rw [hsa, hsb]
  cases hx1 : x i.castSucc <;> cases hx2 : x i.succ <;> simp [f]
  · -- x = (0, 1): swapped state is (1, 0)
    have h1 : 0 < (1 - p i.castSucc) * p i.succ := by nlinarith
    have h2 : 0 < p i.castSucc * (1 - p i.succ) := by nlinarith
    rw [show C * ((1 - p i.castSucc) * p i.succ) *
          min 1 (p i.castSucc * (1 - p i.succ) / (p i.succ * (1 - p i.castSucc))) =
        C * (((1 - p i.castSucc) * p i.succ) *
          min 1 (p i.castSucc * (1 - p i.succ) / ((1 - p i.castSucc) * p i.succ))) by ring_nf,
      mul_min_div _ _ h1,
      show C * (p i.castSucc * (1 - p i.succ)) *
          min 1 (p i.succ * (1 - p i.castSucc) / (p i.castSucc * (1 - p i.succ))) =
        C * ((p i.castSucc * (1 - p i.succ)) *
          min 1 (p i.succ * (1 - p i.castSucc) / (p i.castSucc * (1 - p i.succ)))) by ring,
      mul_min_div _ _ h2, min_comm]
    ring_nf
  · have h1 : 0 < (1 - p i.castSucc) * p i.succ := by nlinarith
    have h2 : 0 < p i.castSucc * (1 - p i.succ) := by nlinarith
    rw [show C * (p i.castSucc * (1 - p i.succ)) *
          min 1 (p i.succ * (1 - p i.castSucc) / (p i.castSucc * (1 - p i.succ))) =
        C * ((p i.castSucc * (1 - p i.succ)) *
          min 1 (p i.succ * (1 - p i.castSucc) / (p i.castSucc * (1 - p i.succ)))) by ring,
      mul_min_div _ _ h2,
      show C * ((1 - p i.castSucc) * p i.succ) *
          min 1 (p i.castSucc * (1 - p i.succ) / (p i.succ * (1 - p i.castSucc))) =
        C * (((1 - p i.castSucc) * p i.succ) *
          min 1 (p i.castSucc * (1 - p i.succ) / ((1 - p i.castSucc) * p i.succ))) by ring_nf,
      mul_min_div _ _ h1, min_comm]
    ring_nf

lemma db_K (p : Fin (n + 1) → ℝ) (hp : ∀ j, 0 < p j ∧ p j < 1) (i : Fin n)
    (x y : Fin (n + 1) → Bool) : w p x * K p i x y = w p y * K p i y x := by
  by_cases hyx : y = x
  · subst hyx; rfl
  by_cases hy : y = sw i x
  · subst hy
    have h1 : ¬ x = sw i x := fun h => hyx h.symm
    have k1 : K p i x (sw i x) = acc p i x := by simp [K, hyx]
    have k2 : K p i (sw i x) x = acc p i (sw i x) := by simp [K, sw_sw, h1]
    rw [k1, k2]
    exact (core p hp i x).symm
  · have hx : ¬ x = sw i y := by
      intro h; apply hy; rw [h, sw_sw]
    simp [K, hy, hyx, hx, Ne.symm hyx]

end OMA.P366969

open OMA.P366969

theorem OMA.solution : type_of% @OMA.S_mo_366969.main := by
  intro n p hn hp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hrow : ∀ x, ∑ y, P p x y = 1 := by
    intro x
    unfold P
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [sum_K, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hn'
  have hdb : ∀ x y, w p x * P p x y = w p y * P p y x := by
    intro x y
    unfold P
    rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => db_K p hp i x y
  refine ⟨hrow, hdb, fun y => ?_⟩
  rw [Finset.sum_congr rfl fun x _ => hdb x y, ← Finset.mul_sum, hrow, mul_one]
