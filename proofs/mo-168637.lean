import OMAStatements.S_mo_168637
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace OMA.S_mo_168637.DimerMix

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := Bool × Bits n
abbrev Face (n : ℕ) := Option (Bool × Fin n)

def zeroBits (n : ℕ) : Bits n := fun _ => false

def flip {n : ℕ} (i : Fin n) (x : Bits n) : Bits n :=
  Function.update x i (!x i)

theorem flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, Function.update_of_ne h]

def turn (n : ℕ) : Face n → State n → State n
  | none, (b, x) => if x = zeroBits n then (!b, x) else (b, x)
  | some (b, i), (c, x) => (c, if c = b then flip i x else x)

theorem turn_involutive (n : ℕ) (a : Face n) : Function.Involutive (turn n a) := by
  rintro ⟨c, x⟩
  cases a with
  | none =>
    by_cases h : x = zeroBits n <;> simp [turn, h]
  | some a =>
    obtain ⟨b, i⟩ := a
    by_cases h : c = b <;> simp [turn, h, flip_involutive i x]

theorem face_card (n : ℕ) : Fintype.card (Face n) = 2 * n + 1 := by
  simp [Face, Fintype.card_option, Fintype.card_prod]

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

theorem state_card (n : ℕ) : Fintype.card (State n) = 2 ^ (n + 1) := by
  change Fintype.card (Bool × Bits n) = _
  rw [Fintype.card_prod, bits_card, pow_succ]
  simp [Nat.mul_comm]

noncomputable def step (n : ℕ) (f : State n → ℚ) (s : State n) : ℚ :=
  ((∑ a : Bool × Fin n, f (turn n (some a) s)) + f (turn n none s)) /
    (2 * (n : ℚ) + 1)

theorem step_eq_uniform (n : ℕ) (f : State n → ℚ) (s : State n) :
    step n f s = (∑ a : Face n, f (turn n a s)) / (Fintype.card (Face n) : ℚ) := by
  rw [Fintype.sum_option, face_card]
  push_cast
  simp [step, add_comm]

/-- One transition chooses a uniformly random bounded face, including faces
which act as the identity at the current state. -/
noncomputable def kernel (n : ℕ) (s y : State n) : ℚ :=
  (∑ a : Face n, if turn n a s = y then (1 : ℚ) else 0) /
    (Fintype.card (Face n) : ℚ)

theorem step_eq_kernel (n : ℕ) (f : State n → ℚ) (s : State n) :
    step n f s = ∑ y : State n, kernel n s y * f y := by
  classical
  simp only [step_eq_uniform, kernel, div_mul_eq_mul_div, Finset.sum_mul,
    ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

theorem kernel_symm (n : ℕ) (s y : State n) : kernel n s y = kernel n y s := by
  unfold kernel
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have h (x z : State n) (hx : turn n a x = z) : turn n a z = x := by
    rw [← hx, turn_involutive n a x]
  by_cases hx : turn n a s = y
  · simp [hx, h s y hx]
  · have hy : turn n a y ≠ s := fun hz => hx (h y s hz)
    simp [hx, hy]

theorem kernel_row_sum (n : ℕ) (s : State n) : ∑ y : State n, kernel n s y = 1 := by
  have hd : (Fintype.card (Face n) : ℚ) ≠ 0 := by
    rw [face_card]
    positivity
  have h := step_eq_kernel n (fun _ => 1) s
  simp only [step_eq_uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, div_self hd] at h
  exact h.symm

/-- Backward recurrence for the probability of being in the event after the
specified number of steps. -/
noncomputable def prob (n : ℕ) (A : Finset (State n)) : ℕ → State n → ℚ
  | 0, s => if s ∈ A then 1 else 0
  | t + 1, s => step n (prob n A t) s

def trueSheet (n : ℕ) : Finset (State n) :=
  Finset.univ.filter (fun s => s.1 = true)

noncomputable def probTrue (n : ℕ) (t : ℕ) (s : State n) : ℚ :=
  prob n (trueSheet n) t s

theorem step_bounds (n : ℕ) (f : State n → ℚ) (s : State n)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ step n f s ∧ step n f s ≤ 1 := by
  have hd : 0 < (Fintype.card (Face n) : ℚ) := by
    rw [face_card]
    positivity
  rw [step_eq_uniform]
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun a _ => (hf _).1)) hd.le
  · apply (div_le_iff₀ hd).2
    rw [one_mul]
    calc
      (∑ a : Face n, f (turn n a s)) ≤ ∑ _a : Face n, (1 : ℚ) :=
        Finset.sum_le_sum (fun a _ => (hf _).2)
      _ = _ := by simp

theorem prob_bounds (n : ℕ) (A : Finset (State n)) (t : ℕ) (s : State n) :
    0 ≤ prob n A t s ∧ prob n A t s ≤ 1 := by
  induction t generalizing s with
  | zero => simp only [prob]; split <;> norm_num
  | succ t ih => exact step_bounds n _ s ih

theorem turn_sum (n : ℕ) (a : Face n) (f : State n → ℚ) :
    ∑ s : State n, f (turn n a s) = ∑ s : State n, f s := by
  let e : State n ≃ State n :=
    ⟨turn n a, turn n a, turn_involutive n a, turn_involutive n a⟩
  exact e.sum_comp f

theorem step_sum (n : ℕ) (f : State n → ℚ) :
    ∑ s : State n, step n f s = ∑ s : State n, f s := by
  have hd : (Fintype.card (Face n) : ℚ) ≠ 0 := by
    rw [face_card]
    positivity
  simp only [step_eq_uniform, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [turn_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hd

noncomputable def uniform (n : ℕ) (_ : State n) : ℚ := 1 / (2 : ℚ) ^ (n + 1)

theorem uniform_total (n : ℕ) : ∑ s : State n, uniform n s = 1 := by
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    state_card, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  exact div_self (by positivity)

theorem uniform_stationary (n : ℕ) : step n (uniform n) = uniform n := by
  have hd : (Fintype.card (Face n) : ℚ) ≠ 0 := by
    rw [face_card]
    positivity
  funext s
  rw [step_eq_uniform]
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hd

theorem trueSheet_card (n : ℕ) : (trueSheet n).card = 2 ^ n := by
  have h : trueSheet n = (Finset.univ : Finset (Bits n)).map
      ⟨fun x => (true, x), fun _ _ h => congrArg Prod.snd h⟩ := by
    ext ⟨b, x⟩
    rw [Finset.mem_map]
    simp only [trueSheet, Finset.mem_filter, Finset.mem_univ, true_and]
    change (b = true) ↔ ∃ y : Bits n, (true, y) = (b, x)
    cases b <;> simp
  rw [h, Finset.card_map, Finset.card_univ, bits_card]

theorem uniform_trueSheet (n : ℕ) : ∑ s ∈ trueSheet n, uniform n s = (1/2 : ℚ) := by
  simp only [uniform, Finset.sum_const, nsmul_eq_mul, trueSheet_card, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [pow_succ]
  have h : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp

theorem some_sum_false (n : ℕ) (a : Bool × Fin n) (f : State n → ℚ) :
    ∑ x : Bits n, f (turn n (some a) (false, x)) = ∑ x : Bits n, f (false, x) := by
  obtain ⟨b, i⟩ := a
  cases b
  · let e : Bits n ≃ Bits n := ⟨flip i, flip i, flip_involutive i, flip_involutive i⟩
    have h := e.sum_comp (fun x => f (false, x))
    change (∑ x : Bits n, f (false, flip i x)) = _ at h
    simpa only [turn, if_true] using h
  · simp [turn]

theorem none_sum_false (n : ℕ) (f : State n → ℚ) :
    ∑ x : Bits n, f (turn n none (false, x)) =
      (∑ x : Bits n, f (false, x)) + (f (true, zeroBits n) - f (false, zeroBits n)) := by
  classical
  have h (x : Bits n) : f (turn n none (false, x)) =
      f (false, x) + (if x = zeroBits n then
        f (true, zeroBits n) - f (false, zeroBits n) else 0) := by
    by_cases hx : x = zeroBits n
    · subst x
      simp [turn]
    · simp [turn, hx]
  simp only [h, Finset.sum_add_distrib]
  simp

theorem step_sum_false (n : ℕ) (f : State n → ℚ) :
    ∑ x : Bits n, step n f (false, x) =
      (∑ x : Bits n, f (false, x)) +
        (f (true, zeroBits n) - f (false, zeroBits n)) / (2 * (n : ℚ) + 1) := by
  have hd : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  simp only [step, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm, none_sum_false]
  simp only [some_sum_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem probTrue_sum_false_le (n t : ℕ) :
    ∑ x : Bits n, probTrue n t (false, x) ≤ (t : ℚ) / (2 * (n : ℚ) + 1) := by
  have hd : 0 < 2 * (n : ℚ) + 1 := by positivity
  induction t with
  | zero =>
    simp [probTrue, prob, trueSheet]
  | succ t ih =>
    change (∑ x : Bits n, step n (prob n (trueSheet n) t) (false, x)) ≤ _
    rw [step_sum_false]
    calc
      _ ≤ (t : ℚ) / (2 * (n : ℚ) + 1) + 1 / (2 * (n : ℚ) + 1) := by
        apply add_le_add ih ((div_le_div_iff_of_pos_right hd).2 _)
        linarith [(prob_bounds n (trueSheet n) t (true, zeroBits n)).2,
          (prob_bounds n (trueSheet n) t (false, zeroBits n)).1]
      _ = _ := by push_cast; ring

theorem probTrue_exists_lt (n t : ℕ) (hn : 2 ≤ n) (ht : t ≤ 2 ^ (n - 2)) :
    ∃ x : Bits n, probTrue n t (false, x) < (1/4 : ℚ) := by
  have ht' : (t : ℚ) ≤ (2 : ℚ) ^ (n - 2) := by exact_mod_cast ht
  have hpow : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 2) * 4 := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    norm_num
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * (n : ℚ) + 1 := by positivity
  have hm : (t : ℚ) / (2 * (n : ℚ) + 1) < (2 : ℚ) ^ n * (1/4 : ℚ) := by
    apply (div_lt_iff₀ hd).2
    rw [hpow]
    have hp : 0 < (2 : ℚ) ^ (n - 2) := by positivity
    nlinarith [mul_pos hp (show 0 < 2 * (n : ℚ) by linarith)]
  by_contra! hc
  have hs : (∑ _x : Bits n, (1/4 : ℚ)) ≤ ∑ x : Bits n, probTrue n t (false, x) :=
    Finset.sum_le_sum (fun x _ => hc x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bits_card,
    Nat.cast_pow, Nat.cast_ofNat] at hs
  exact (not_lt_of_ge (hs.trans (probTrue_sum_false_le n t))) hm

theorem probTrue_exists_le (n t : ℕ) (hn : 2 ≤ n) (ht : t ≤ 2 ^ (n - 2)) :
    ∃ x : Bits n, probTrue n t (false, x) ≤ (1/4 : ℚ) := by
  obtain ⟨x, hx⟩ := probTrue_exists_lt n t hn ht
  exact ⟨x, hx.le⟩

theorem event_total_variation_gt (n t : ℕ) (hn : 2 ≤ n) (ht : t ≤ 2 ^ (n - 2)) :
    ∃ (s : State n) (A : Finset (State n)),
      (1/4 : ℚ) < |prob n A t s - ∑ y ∈ A, uniform n y| := by
  obtain ⟨x, hx⟩ := probTrue_exists_lt n t hn ht
  change prob n (trueSheet n) t (false, x) < _ at hx
  refine ⟨(false, x), trueSheet n, ?_⟩
  rw [uniform_trueSheet, abs_of_neg] <;> linarith

end OMA.S_mo_168637.DimerMix

namespace OMA.S_mo_168637

def geoRotate (n : ℕ) (v : GeoVertex) : GeoVertex :=
  (2 * (n : ℤ) - v.1, -1 - v.2.1, v.2.2 + 2)

private theorem geoRotate_rotate (n : ℕ) (v : GeoVertex) :
    geoRotate n (geoRotate n v) = v := by
  rcases v with ⟨x, y, d⟩
  change (2 * (n : ℤ) - (2 * (n : ℤ) - x), -1 - (-1 - y), d + 2 + 2) = (x, y, d)
  suffices h : 2 * (n : ℤ) - (2 * (n : ℤ) - x) = x ∧
      -1 - (-1 - y) = y ∧ d + 2 + 2 = d by
    rw [h.1, h.2.1, h.2.2]
  refine ⟨by omega, by omega, ?_⟩
  apply Fin.ext
  change ((d.val + 2) % 4 + 2) % 4 = d.val
  have hd := d.isLt
  omega

private theorem geoRotate_injective (n : ℕ) : Function.Injective (geoRotate n) := by
  intro a b h
  simpa [geoRotate_rotate] using congrArg (geoRotate n) h

private theorem geoRotate_step (n : ℕ) {a b : GeoVertex} (h : GeoStep a b) :
    GeoAdj (geoRotate n a) (geoRotate n b) := by
  rcases a with ⟨x, y, d⟩
  rcases b with ⟨u, v, e⟩
  simp only [GeoStep] at h
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, rfl, rfl⟩ | ⟨h₁, h₂, rfl, rfl⟩
  · left
    left
    refine ⟨?_, ?_, ?_⟩
    · change x = u at h₁
      change 2 * (n : ℤ) - x = 2 * (n : ℤ) - u
      omega
    · change y = v at h₂
      change -1 - y = -1 - v
      omega
    · change d + 1 = e at h₃
      change (d + 2) + 1 = e + 2
      rw [← h₃]
      apply Fin.ext
      change ((d.val + 2) % 4 + 1) % 4 = ((d.val + 1) % 4 + 2) % 4
      omega
  · right
    right
    left
    refine ⟨?_, ?_, (by decide : (2 : Fin 4) + 2 = 0), (by decide : (0 : Fin 4) + 2 = 2)⟩
    · change 2 * (n : ℤ) - u + 1 = 2 * (n : ℤ) - x
      change x + 1 = u at h₁
      omega
    · change y = v at h₂
      change -1 - v = -1 - y
      omega
  · right
    right
    right
    refine ⟨?_, ?_, (by decide : (3 : Fin 4) + 2 = 1), (by decide : (1 : Fin 4) + 2 = 3)⟩
    · change x = u at h₁
      change 2 * (n : ℤ) - u = 2 * (n : ℤ) - x
      omega
    · change -1 - v + 1 = -1 - y
      change y + 1 = v at h₂
      omega

private theorem geoRotate_adj (n : ℕ) {a b : GeoVertex} (h : GeoAdj a b) :
    GeoAdj (geoRotate n a) (geoRotate n b) := by
  rcases h with h | h
  · exact geoRotate_step n h
  · rcases geoRotate_step n h with hs | hs
    · exact Or.inr hs
    · exact Or.inl hs

def geoHalfLength (n : ℕ) : ℕ := 8 * n + 3

private def geoBlock (q r : ℕ) : GeoVertex :=
  match r with
  | 0 => (2 * (q : ℤ), 0, if q = 0 then 3 else 1)
  | 1 => (2 * (q : ℤ), 0, 0)
  | 2 => (2 * (q : ℤ) + 1, 0, 2)
  | 3 => (2 * (q : ℤ) + 1, 0, 1)
  | 4 => (2 * (q : ℤ) + 1, 1, 3)
  | 5 => (2 * (q : ℤ) + 1, 1, 0)
  | 6 => (2 * (q : ℤ) + 2, 1, 2)
  | _ => (2 * (q : ℤ) + 2, 1, 3)

private def geoTail (n r : ℕ) : GeoVertex :=
  (2 * (n : ℤ), 0, if r = 0 then 1 else if r = 1 then 0 else 3)

private def geoFirst (n k : ℕ) : GeoVertex :=
  if k < 8 * n then geoBlock (k / 8) (k % 8) else geoTail n (k - 8 * n)

def geoVertex (n k : ℕ) : GeoVertex :=
  if k < geoHalfLength n then geoFirst n k else geoRotate n (geoFirst n (k - geoHalfLength n))

private def geoSelect (n : ℕ) (b : Bool) (v : GeoVertex) : GeoVertex :=
  if b then geoRotate n v else v

def geoEar {n : ℕ} (b : Bool) (i : Fin n) (j : Bool) : GeoVertex :=
  geoSelect n b (2 * (i.val : ℤ) + 1, 1, if j then 1 else 2)

def geoEarIndex (n : ℕ) (b : Bool) (i : Fin n) : ℕ :=
  8 * i.val + 4 + (if b then geoHalfLength n else 0)

private theorem geoFirst_block (n q r : ℕ) (hq : q < n) (hr : r < 8) :
    geoFirst n (8 * q + r) = geoBlock q r := by
  have hk : 8 * q + r < 8 * n := by omega
  have hdiv : (8 * q + r) / 8 = q := by omega
  have hmod : (8 * q + r) % 8 = r := by omega
  simp [geoFirst, hk, hdiv, hmod]

private theorem geoFirst_tail (n r : ℕ) :
    geoFirst n (8 * n + r) = geoTail n r := by
  have hh : ¬ 8 * n + r < 8 * n := by omega
  simp [geoFirst, hh]

private theorem geoFirst_nonneg (n k : ℕ) : 0 ≤ (geoFirst n k).2.1 := by
  unfold geoFirst
  split
  · have hmod := Nat.mod_lt k (by decide : 0 < 8)
    generalize k % 8 = r at *
    interval_cases r <;> simp [geoBlock]
  · simp [geoTail]

private def geoDecode (v : GeoVertex) : ℕ :=
  let x := v.1.toNat
  let d := v.2.2
  if v.2.1 = 0 then
    if x % 2 = 0 then
      4 * x + (if d = 0 then 1 else if d = 3 ∧ x ≠ 0 then 2 else 0)
    else
      4 * x - (if d = 2 then 2 else 1)
  else
    if x % 2 = 0 then
      4 * x - (if d = 2 then 2 else 1)
    else
      4 * x + (if d = 3 then 0 else 1)

private theorem geoDecode_first (n k : ℕ) (hn : 0 < n) (hk : k < geoHalfLength n) :
    geoDecode (geoFirst n k) = k := by
  by_cases h : k < 8 * n
  · have hrepr : k = 8 * (k / 8) + k % 8 := by omega
    have hq : k / 8 < n := by omega
    have hr : k % 8 < 8 := by omega
    generalize heq : k / 8 = q at *
    generalize her : k % 8 = r at *
    rw [hrepr, geoFirst_block n q r hq hr]
    have hx : (2 * (q : ℤ)).toNat = 2 * q := by omega
    have hy : (2 * (q : ℤ) + 1).toNat = 2 * q + 1 := by omega
    have hz : (2 * (q : ℤ) + 2).toNat = 2 * q + 2 := by omega
    by_cases hzero : q = 0 <;>
      interval_cases r <;> simp [geoBlock, geoDecode, hx, hy, hz, hzero] <;> omega
  · have hrepr : k = 8 * n + (k - 8 * n) := by omega
    have hr : k - 8 * n < 3 := by unfold geoHalfLength at hk; omega
    generalize her : k - 8 * n = r at *
    rw [hrepr, geoFirst_tail]
    have hx : (2 * (n : ℤ)).toNat = 2 * n := by omega
    interval_cases r <;> simp [geoTail, geoDecode, hx, Nat.ne_of_gt hn] <;> omega

theorem geoVertex_injective {n k l : ℕ} (hn : 0 < n)
    (hk : k < 2 * geoHalfLength n) (hl : l < 2 * geoHalfLength n)
    (h : geoVertex n k = geoVertex n l) : k = l := by
  unfold geoVertex at h
  split at h <;> split at h
  · have hd := congrArg geoDecode h
    rwa [geoDecode_first n k hn (by omega), geoDecode_first n l hn (by omega)] at hd
  · have hy := congrArg (fun a : GeoVertex => a.2.1) h
    change (geoFirst n k).2.1 = -1 - (geoFirst n (l - geoHalfLength n)).2.1 at hy
    have hky := geoFirst_nonneg n k
    have hly := geoFirst_nonneg n (l - geoHalfLength n)
    omega
  · have hy := congrArg (fun a : GeoVertex => a.2.1) h
    change -1 - (geoFirst n (k - geoHalfLength n)).2.1 = (geoFirst n l).2.1 at hy
    have hky := geoFirst_nonneg n (k - geoHalfLength n)
    have hly := geoFirst_nonneg n l
    omega
  · have hd := congrArg geoDecode (geoRotate_injective n h)
    rw [geoDecode_first n _ hn (by omega), geoDecode_first n _ hn (by omega)] at hd
    omega

private def geoMarked (v : GeoVertex) : Prop :=
  v.2.1 = 1 ∧ v.1 % 2 = 1 ∧ (v.2.2 = 1 ∨ v.2.2 = 2)

private theorem geoFirst_unmarked (n k : ℕ) : ¬ geoMarked (geoFirst n k) := by
  unfold geoFirst
  split
  · have hmod := Nat.mod_lt k (by decide : 0 < 8)
    generalize k % 8 = r at *
    interval_cases r <;> simp [geoBlock, geoMarked] <;> omega
  · simp [geoTail, geoMarked]

private theorem geoEar_marked {n : ℕ} (i : Fin n) (j : Bool) :
    geoMarked (geoEar false i j) := by
  cases j <;> simp [geoEar, geoSelect, geoMarked] <;> omega

theorem geoEar_disjoint {n : ℕ} (b : Bool) (i : Fin n) (j : Bool) (k : ℕ) :
    geoEar b i j ≠ geoVertex n k := by
  intro h
  have hy := geoFirst_nonneg n k
  have hyl := geoFirst_nonneg n (k - geoHalfLength n)
  have hm := geoEar_marked i j
  unfold geoVertex at h
  cases b <;> split at h
  · exact geoFirst_unmarked n k (h ▸ hm)
  · have he := congrArg (fun a : GeoVertex => a.2.1) h
    change (1 : ℤ) = -1 - (geoFirst n (k - geoHalfLength n)).2.1 at he
    omega
  · have he := congrArg (fun a : GeoVertex => a.2.1) h
    change (-2 : ℤ) = (geoFirst n k).2.1 at he
    omega
  · have he : geoEar false i j = geoFirst n (k - geoHalfLength n) :=
      geoRotate_injective n h
    exact geoFirst_unmarked n _ (he ▸ hm)

theorem geoEar_injective {n : ℕ} {b c : Bool} {i l : Fin n} {j k : Bool}
    (h : geoEar b i j = geoEar c l k) : b = c ∧ i = l ∧ j = k := by
  have hy := congrArg (fun a : GeoVertex => a.2.1) h
  have hx := congrArg Prod.fst h
  have hd := congrArg (fun a : GeoVertex => a.2.2) h
  cases b <;> cases c <;> simp [geoEar, geoSelect, geoRotate] at hy hx hd ⊢
  · refine ⟨Fin.ext (by omega), ?_⟩
    cases j <;> cases k <;> simp_all
  · refine ⟨Fin.ext (by omega), ?_⟩
    cases j <;> cases k <;> simp_all

private theorem geoBlock_adj (q r : ℕ) (hr : r < 7) :
    GeoAdj (geoBlock q r) (geoBlock q (r + 1)) := by
  by_cases hq : q = 0 <;> interval_cases r <;>
    simp [GeoAdj, GeoStep, geoBlock, hq] <;> omega

private theorem geoFirst_adj (n k : ℕ) (hk : k + 1 < geoHalfLength n) :
    GeoAdj (geoFirst n k) (geoFirst n (k + 1)) := by
  by_cases h : k < 8 * n
  · have hrepr : k = 8 * (k / 8) + k % 8 := by omega
    have hq : k / 8 < n := by omega
    have hr : k % 8 < 8 := by omega
    generalize heq : k / 8 = q at *
    generalize her : k % 8 = r at *
    by_cases hr' : r < 7
    · rw [hrepr, geoFirst_block n q r hq hr]
      rw [show 8 * q + r + 1 = 8 * q + (r + 1) by omega,
        geoFirst_block n q (r + 1) hq (by omega)]
      exact geoBlock_adj q r hr'
    · have hr7 : r = 7 := by omega
      have hnext : k + 1 = 8 * (q + 1) := by omega
      rw [hnext, hrepr, geoFirst_block n q r hq hr, hr7]
      by_cases hqn : q + 1 < n
      · rw [show 8 * (q + 1) = 8 * (q + 1) + 0 by omega,
          geoFirst_block n (q + 1) 0 hqn (by decide)]
        simp [GeoAdj, GeoStep, geoBlock] <;> omega
      · rw [show 8 * (q + 1) = 8 * n + 0 by omega, geoFirst_tail]
        simp [GeoAdj, GeoStep, geoBlock, geoTail] <;> omega
  · have hrepr : k = 8 * n + (k - 8 * n) := by omega
    have hr : k - 8 * n < 2 := by unfold geoHalfLength at hk; omega
    generalize her : k - 8 * n = r at *
    rw [hrepr, geoFirst_tail, show 8 * n + r + 1 = 8 * n + (r + 1) by omega,
      geoFirst_tail]
    interval_cases r <;> simp [GeoAdj, GeoStep, geoTail]

private theorem geoFirst_join (n : ℕ) (hn : 0 < n) :
    GeoAdj (geoFirst n (geoHalfLength n - 1)) (geoRotate n (geoFirst n 0)) := by
  rw [show geoHalfLength n - 1 = 8 * n + 2 by unfold geoHalfLength; omega, geoFirst_tail]
  have hzero : geoFirst n 0 = geoBlock 0 0 := by
    simpa using geoFirst_block n 0 0 hn (by decide)
  rw [hzero]
  simp [GeoAdj, GeoStep, geoBlock, geoTail, geoRotate] <;> omega

theorem geoVertex_adj {n k : ℕ} (hn : 0 < n) (hk : k < 2 * geoHalfLength n) :
    GeoAdj (geoVertex n k)
      (geoVertex n (if k + 1 < 2 * geoHalfLength n then k + 1 else 0)) := by
  have hp : 0 < geoHalfLength n := by unfold geoHalfLength; omega
  by_cases hnext : k + 1 < 2 * geoHalfLength n
  · rw [if_pos hnext]
    by_cases hsecond : k + 1 < geoHalfLength n
    · simpa [geoVertex, hsecond, show k < geoHalfLength n by omega] using
        geoFirst_adj n k hsecond
    · by_cases hfirst : k < geoHalfLength n
      · rw [geoVertex, if_pos hfirst, geoVertex, if_neg hsecond,
          show k + 1 - geoHalfLength n = 0 by omega,
          show k = geoHalfLength n - 1 by omega]
        exact geoFirst_join n hn
      · rw [geoVertex, if_neg hfirst, geoVertex, if_neg hsecond,
          show k + 1 - geoHalfLength n = (k - geoHalfLength n) + 1 by omega]
        exact geoRotate_adj n (geoFirst_adj n _ (by omega))
  · rw [if_neg hnext, geoVertex, if_neg (show ¬ k < geoHalfLength n by omega),
      geoVertex, if_pos hp, show k - geoHalfLength n = geoHalfLength n - 1 by omega]
    simpa only [geoRotate_rotate] using geoRotate_adj n (geoFirst_join n hn)

theorem geoEar_adj {n : ℕ} (b : Bool) (i : Fin n) :
    GeoAdj (geoVertex n (geoEarIndex n b i)) (geoEar b i false) ∧
    GeoAdj (geoEar b i false) (geoEar b i true) ∧
    GeoAdj (geoEar b i true) (geoVertex n (geoEarIndex n b i + 1)) := by
  have h4 : 8 * i.val + 4 < geoHalfLength n := by
    have hi := i.isLt
    unfold geoHalfLength
    omega
  have h5 : 8 * i.val + 5 < geoHalfLength n := by
    have hi := i.isLt
    unfold geoHalfLength
    omega
  have hA : geoFirst n (8 * i.val + 4) = geoBlock i.val 4 :=
    geoFirst_block n i.val 4 i.isLt (by decide)
  have hB : geoFirst n (8 * i.val + 5) = geoBlock i.val 5 :=
    geoFirst_block n i.val 5 i.isLt (by decide)
  have hleft : GeoAdj (geoBlock i.val 4) (geoEar false i false) := by
    simp [GeoAdj, GeoStep, geoBlock, geoEar, geoSelect]
  have hmiddle : GeoAdj (geoEar false i false) (geoEar false i true) := by
    simp [GeoAdj, GeoStep, geoEar, geoSelect]
  have hright : GeoAdj (geoEar false i true) (geoBlock i.val 5) := by
    simp [GeoAdj, GeoStep, geoBlock, geoEar, geoSelect]
  cases b
  · change GeoAdj (geoVertex n (8 * i.val + 4)) (geoEar false i false) ∧
        GeoAdj (geoEar false i false) (geoEar false i true) ∧
        GeoAdj (geoEar false i true) (geoVertex n (8 * i.val + 5))
    simpa [geoVertex, h4, h5, hA, hB] using And.intro hleft (And.intro hmiddle hright)
  · have ha : geoVertex n (geoEarIndex n true i) = geoRotate n (geoBlock i.val 4) := by
      change geoVertex n (8 * i.val + 4 + geoHalfLength n) = _
      rw [geoVertex, if_neg (by omega), show 8 * i.val + 4 + geoHalfLength n -
        geoHalfLength n = 8 * i.val + 4 by omega, hA]
    have hb : geoVertex n (geoEarIndex n true i + 1) = geoRotate n (geoBlock i.val 5) := by
      change geoVertex n (8 * i.val + 4 + geoHalfLength n + 1) = _
      rw [geoVertex, if_neg (by omega), show 8 * i.val + 4 + geoHalfLength n + 1 -
        geoHalfLength n = 8 * i.val + 5 by omega, hB]
    rw [ha, hb]
    exact ⟨geoRotate_adj n hleft, geoRotate_adj n hmiddle, geoRotate_adj n hright⟩

private theorem geoFirst_height (n k : ℕ) :
    -1 ≤ geoHeight (geoFirst n k) ∧ geoHeight (geoFirst n k) ≤ 4 := by
  unfold geoFirst
  split
  · have hmod := Nat.mod_lt k (by decide : 0 < 8)
    generalize k % 8 = r at *
    by_cases hzero : k / 8 = 0 <;> interval_cases r <;>
      norm_num [geoHeight, geoBlock, hzero] <;> decide
  · by_cases hzero : k - 8 * n = 0 <;> by_cases hone : k - 8 * n = 1 <;>
      norm_num [geoHeight, geoTail, hzero, hone] <;> decide

private theorem geoRotate_height (n : ℕ) (v : GeoVertex) :
    geoHeight (geoRotate n v) = -4 - geoHeight v := by
  rcases v with ⟨x, y, d⟩
  have hd : d.val < 4 := d.isLt
  interval_cases h : d.val <;> (
    have hh : d = ⟨_, by omega⟩ := Fin.ext h
    subst d
    norm_num [geoHeight, geoRotate] <;> omega)

theorem geoVertex_height (n k : ℕ) :
    -8 ≤ geoHeight (geoVertex n k) ∧ geoHeight (geoVertex n k) ≤ 4 := by
  unfold geoVertex
  split
  · have h := geoFirst_height n k
    omega
  · rw [geoRotate_height]
    have h := geoFirst_height n (k - geoHalfLength n)
    omega

/-- The north port of a top ear and the south port of a bottom ear lie beyond the cycle's
vertical bounds, giving vertical rays from the two ears into the unbounded component. -/
theorem geoEar_height {n : ℕ} (b : Bool) (i : Fin n) :
    geoHeight (geoEar b i true) = if b then -9 else 5 := by
  cases b
  · norm_num [geoHeight, geoEar, geoSelect]
  · change geoHeight (geoRotate n (geoEar false i true)) = -9
    rw [geoRotate_height]
    norm_num [geoHeight, geoEar, geoSelect]

end OMA.S_mo_168637

namespace OMA.S_mo_168637

private theorem earBase_injective {n : ℕ} : Function.Injective (@earBase n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have he := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  cases a <;> cases b <;> simp [earBase] at he <;>
    first | (congr 1; apply Fin.ext; omega) | omega

@[simp] private theorem extra_at {n : ℕ} (d : Ears n → Bool) (j : Ears n) :
    extra d (earBase j) = d j := by
  classical
  have h : (∃ k, earBase k = earBase j ∧ d k = true) ↔ d j = true := by
    simp [earBase_injective.eq_iff]
  cases hj : d j <;> simp_all [extra]

@[simp] private theorem selected_at {n : ℕ} (b : Bool) (j : Ears n) :
    selected b (earBase j) = decide (j.1 = b) := by
  rcases j with ⟨a,i⟩
  cases a <;> cases b <;> simp [selected, earBase, bit] <;> omega

private theorem selected_next {n : ℕ} (b : Bool) (i : Rim n) :
    selected b (cycleNext i) = !(selected b i) := by
  have hi : i.val < 2 * (8 * n + 3) := i.isLt
  by_cases h : i.val + 1 < CycleLength n
  · have hv : (cycleNext i).val = i.val + 1 := by simp [cycleNext, h]
    have hp : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hp with hp | hp <;> cases b <;> simp [selected, hv, bit, hp] <;> omega
  · have hn : ¬ i.val + 1 < 2 * (8 * n + 3) := h
    have hv : (cycleNext i).val = 0 := by simp [cycleNext, h, rimZero]
    have hl : i.val = 16 * n + 5 := by omega
    have hp : i.val % 2 = 1 := by omega
    cases b <;> simp [selected, hv, bit, hp]

private theorem extra_selected {n : ℕ} (s : Bool × (Fin n → Bool)) {i : Rim n}
    (h : extra (encode s).detour i = true) : selected s.1 i = true := by
  classical
  simp only [extra, decide_eq_true_eq] at h
  obtain ⟨j, rfl, hj⟩ := h
  simpa [encode] using (Bool.and_eq_true_iff.mp hj).1

private theorem coverage_encode {n : ℕ} (s : Bool × (Fin n → Bool)) (i : Rim n) :
    coverage (encode s) i = bit (selected s.1 i) := by
  unfold coverage
  change bit (selected s.1 i && !(extra (encode s).detour i)) +
    bit (extra (encode s).detour i) = _
  cases h : extra (encode s).detour i
  · simp [bit]
  · simp [bit, extra_selected s h]

private theorem perfect_encode {n : ℕ} (s : Bool × (Fin n → Bool)) : (encode s).Perfect := by
  intro i
  rw [coverage_encode, coverage_encode, selected_next]
  cases selected s.1 i <;> rfl

private theorem coverage_eq {n : ℕ} (m : Matching n) (hm : m.Perfect)
    (b : Bool) (hb : coverage m (rimZero n) = bit (selected b (rimZero n))) :
    ∀ i, coverage m i = bit (selected b i) := by
  suffices H : ∀ k : ℕ, ∀ hk : k < CycleLength n,
      coverage m ⟨k,hk⟩ = bit (selected b ⟨k,hk⟩) by
    rintro ⟨k,hk⟩
    exact H k hk
  intro k
  induction k with
  | zero => exact fun _ => hb
  | succ k ih =>
    intro hk
    let j : Rim n := ⟨k, by omega⟩
    have hnext : cycleNext j = ⟨k+1,hk⟩ := by simp [cycleNext, j, hk]
    have h := hm j
    have hj : coverage m j = bit (selected b j) := ih j.isLt
    rw [hj, hnext] at h
    have hs := selected_next b j
    rw [hnext] at hs
    change coverage m ⟨k+1,hk⟩ = bit (selected b ⟨k+1,hk⟩)
    rw [hs]
    have hh : bit (!(selected b j)) + bit (selected b j) = 1 := by
      cases selected b j <;> rfl
    omega

private theorem zero_extra {n : ℕ} (m : Matching n) {i : Rim n}
    (h : coverage m i = 0) : extra m.detour i = false := by
  cases he : extra m.detour i <;> simp [coverage, he, bit] at h ⊢

private theorem encode_surjective {n : ℕ} (m : Matching n) (hm : m.Perfect) :
    ∃ s, encode s = m := by
  classical
  let z : Rim n := rimZero n
  let b : Bool := decide (coverage m z = 0)
  have hz : coverage m z ≤ 1 := by have := hm z; omega
  have hzero : coverage m z = bit (selected b z) := by
    have hzv : z.val = 0 := rfl
    by_cases h : coverage m z = 0
    · simp [selected, b, bit, hzv, h]
    · have h1 : coverage m z = 1 := by omega
      simp [selected, b, bit, hzv, h1]
  have hc := coverage_eq m hm b hzero
  let s := (b, fun i => m.detour (b,i))
  have hd : (encode s).detour = m.detour := by
    funext j
    rcases j with ⟨a,i⟩
    by_cases ha : a = b
    · subst a
      simp [encode, s]
    · have hs : selected b (earBase (a,i)) = false := by simp [ha]
      have hz' : coverage m (earBase (a,i)) = 0 := by simp [hc, hs, bit]
      have hj : m.detour (a,i) = false := by simpa using zero_extra m hz'
      simp [encode, s, ha, hj]
  refine ⟨s, ?_⟩
  have hb : (encode s).base = m.base := by
    funext i
    have h := hc i
    change (selected b i && !(extra (encode s).detour i)) = m.base i
    rw [hd]
    cases hs : selected b i <;> cases he : extra m.detour i <;>
      cases hi : m.base i <;> simp_all [coverage, bit]
  rcases m with ⟨base,d⟩
  rcases he : encode s with ⟨base',d'⟩
  simp only [he] at hb hd
  simp [hb, hd]

private theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro s t h
  have hb : s.1 = t.1 := by
    have hx := congrArg (fun m => coverage m (rimZero n)) h
    simp only [coverage_encode] at hx
    cases hs : s.1 <;> cases ht : t.1 <;> simp_all [selected, bit, rimZero]
  have hbits : s.2 = t.2 := by
    funext i
    have hx := congrArg (fun m => Matching.detour m (s.1,i)) h
    simpa [encode, hb] using hx
  exact Prod.ext hb hbits

private theorem blocked_elsewhere {n : ℕ} (s : Bool × (Fin n → Bool)) (j : Ears n)
    (h : j.1 ≠ s.1) :
    (encode s).base (earBase j) = false ∧ (encode s).detour j = false := by
  simp [encode, h]

private theorem square_project {n : ℕ} (s : Bool × (Fin n → Bool)) (j : Ears n)
    (h : j.1 = s.1) :
    (encode s).base (earBase j) = !(s.2 j.2) ∧ (encode s).detour j = s.2 j.2 := by
  constructor
  · change (selected s.1 (earBase j) && !(extra (encode s).detour (earBase j))) = _
    simp [selected_at, extra_at, encode, h]
  · simp [encode, h]

private theorem square_turn {n : ℕ} (s : Bool × (Fin n → Bool)) (j : Ears n)
    (h : j.1 = s.1) :
    rotate (some j) (encode s) =
      encode (s.1, Function.update s.2 j.2 (!(s.2 j.2))) := by
  classical
  let t := (s.1, Function.update s.2 j.2 (!(s.2 j.2)))
  have hgo : ((encode s).base (earBase j) || (encode s).detour j) = true := by
    rcases square_project s j h with ⟨hb, hd⟩
    rw [hb, hd]
    cases s.2 j.2 <;> rfl
  have hd : Function.update (encode s).detour j (!(encode s).detour j) =
      (encode t).detour := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [t, encode, h]
    · have hdiff : k.1 ≠ s.1 ∨ k.2 ≠ j.2 := by
        by_cases hp : k.1 = s.1
        · right
          exact fun hq => hk (Prod.ext (hp.trans h.symm) hq)
        · exact Or.inl hp
      rcases hdiff with hp | hq
      · simp [Function.update_of_ne hk, t, encode, hp]
      · simp [Function.update_of_ne hk, Function.update_of_ne hq, t, encode]
  have hb : Function.update (encode s).base (earBase j) (!((encode s).base (earBase j))) =
      (encode t).base := by
    funext i
    by_cases hi : i = earBase j
    · subst i
      rw [Function.update_self, (square_project s j h).1, (square_project t j h).1]
      simp [t]
    · rw [Function.update_of_ne hi]
      change (selected s.1 i && !(extra (encode s).detour i)) =
        (selected s.1 i && !(extra (encode t).detour i))
      rw [← hd]
      have he : extra (Function.update (encode s).detour j (!(encode s).detour j)) i =
          extra (encode s).detour i := by
        unfold extra
        congr 1
        apply propext
        constructor <;> rintro ⟨k,hk,hval⟩ <;>
          have hk' : k ≠ j := by rintro rfl; exact hi hk.symm
        · exact ⟨k,hk,by simpa [Function.update_of_ne hk'] using hval⟩
        · exact ⟨k,hk,by simpa [Function.update_of_ne hk'] using hval⟩
      rw [he]
  simp only [rotate, hgo, if_true]
  change Matching.mk _ _ = encode t
  exact congrArg₂ Matching.mk hb hd

private theorem central_condition {n : ℕ} (s : Bool × (Fin n → Bool)) :
    (∀ j, (encode s).detour j = false) ↔ s.2 = fun _ => false := by
  constructor
  · intro h
    funext i
    simpa [encode] using h (s.1,i)
  · intro h j
    simp [encode, h]

private theorem central_turn {n : ℕ} (b : Bool) :
    rotate none (encode (n := n) (b, fun _ => false)) =
      encode (!b, fun _ => false) := by
  classical
  have noDetour : ∀ (a : Bool) j, (encode (n := n) (a, fun _ => false)).detour j = false := by
    simp [encode]
  have noExtra (a : Bool) (k : Rim n) :
      extra (encode (n := n) (a, fun _ => false)).detour k = false := by
    simp [extra, noDetour]
  have hgo : ∀ j, (encode (n := n) (b, fun _ => false)).detour j = false := noDetour b
  simp only [rotate, if_pos hgo]
  have hb : (fun i => !((encode (n := n) (b, fun _ => false)).base i)) =
      (encode (!b, fun _ => false)).base := by
    funext i
    change (!(selected b i && !(extra (encode (b, fun _ => false)).detour i))) =
      (selected (!b) i && !(extra (encode (!b, fun _ => false)).detour i))
    rw [noExtra, noExtra]
    have hp : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
    rcases hp with hp | hp <;> cases b <;> simp [selected, bit, hp]
  have hd : (encode (n := n) (b, fun _ => false)).detour =
      (encode (!b, fun _ => false)).detour := by
    funext j
    rw [noDetour, noDetour]
  exact congrArg₂ Matching.mk hb hd

end OMA.S_mo_168637

namespace OMA.S_mo_168637

private theorem encode_turn {n : ℕ} (f : DimerMix.Face n) (s : DimerMix.State n) :
    rotate f (encode s) = encode (DimerMix.turn n f s) := by
  classical
  rcases s with ⟨b,x⟩
  cases f with
  | none =>
    by_cases hx : x = DimerMix.zeroBits n
    · rw [hx]
      simp only [DimerMix.turn]
      exact central_turn (n := n) b
    · have hfalse : ¬ ∀ j, (encode (b,x)).detour j = false :=
        fun h => hx ((central_condition (b,x)).1 h)
      simp only [DimerMix.turn, rotate, if_neg hx, if_neg hfalse]
  | some j =>
    rcases j with ⟨a,i⟩
    by_cases h : a = b
    · subst a
      simpa [DimerMix.turn, DimerMix.flip] using square_turn (b,x) (b,i) rfl
    · have h' : b ≠ a := Ne.symm h
      rcases blocked_elsewhere (b,x) (a,i) h with ⟨hb,hd⟩
      simp [DimerMix.turn, rotate, h', hb, hd]

private theorem oddProbability_encode {n t : ℕ} (s : DimerMix.State n) :
    oddProbability n t (encode s) = DimerMix.probTrue n t s := by
  induction t generalizing s with
  | zero =>
    rcases s with ⟨b,x⟩
    cases b <;>
      simp [oddProbability, DimerMix.probTrue, DimerMix.prob, DimerMix.trueSheet,
        coverage_encode, selected, bit, rimZero]
  | succ t ih =>
    have ht (f : DimerMix.Face n) :
        oddProbability n t (rotate f (encode s)) =
          DimerMix.prob n (DimerMix.trueSheet n) t (DimerMix.turn n f s) := by
      rw [encode_turn]
      exact ih _
    simp [oddProbability, DimerMix.probTrue, DimerMix.prob, DimerMix.step, ht]

private theorem has_lattice_realization {n : ℕ} (hn : 2 ≤ n) : LatticeRealization n := by
  refine ⟨fun i => geoVertex n i.val, fun j b => geoEar j.1 j.2 b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k h
    exact Fin.ext (geoVertex_injective (by omega) i.isLt k.isLt h)
  · rintro ⟨⟨a,i⟩,b⟩ ⟨⟨c,k⟩,d⟩ h
    obtain ⟨rfl,rfl,rfl⟩ := geoEar_injective h
    rfl
  · intro i j b h
    exact geoEar_disjoint j.1 j.2 b i.val h.symm
  · intro i
    have he := geoVertex_adj (show 0 < n by omega)
      (show i.val < 2 * geoHalfLength n from i.isLt)
    change GeoAdj (geoVertex n i.val)
      (geoVertex n (if i.val + 1 < CycleLength n then i.val + 1 else 0)) at he
    by_cases hi : i.val + 1 < CycleLength n
    · simpa only [cycleNext, dif_pos hi, if_pos hi] using he
    · simpa only [cycleNext, dif_neg hi, if_neg hi, rimZero] using he
  · intro j
    have hs : (earBase j).val + 1 < CycleLength n := by
      have hi := j.2.isLt
      unfold earBase CycleLength
      dsimp
      split <;> omega
    have hv : (cycleNext (earBase j)).val = (earBase j).val + 1 := by
      simp only [cycleNext, dif_pos hs]
    change GeoAdj (geoVertex n (earBase j).val) (geoEar j.1 j.2 false) ∧
      GeoAdj (geoEar j.1 j.2 false) (geoEar j.1 j.2 true) ∧
      GeoAdj (geoEar j.1 j.2 true) (geoVertex n (cycleNext (earBase j)).val)
    rw [hv]
    exact geoEar_adj j.1 j.2
  · intro i
    exact geoVertex_height n i.val
  · intro j
    exact geoEar_height j.1 j.2

end OMA.S_mo_168637

open OMA.S_mo_168637 in
theorem OMA.solution : type_of% @OMA.S_mo_168637.main := by
  intro n hn
  refine ⟨has_lattice_realization hn, encode_injective, ?_, ?_, ?_⟩
  · intro m
    constructor
    · exact encode_surjective m
    · rintro ⟨s,rfl⟩
      exact perfect_encode s
  · intro f m hm
    obtain ⟨s,rfl⟩ := encode_surjective m hm
    simp only [encode_turn]
    exact ⟨perfect_encode _, congrArg encode (DimerMix.turn_involutive n f s)⟩
  · intro t ht
    obtain ⟨x,hx⟩ := DimerMix.probTrue_exists_lt n t hn ht
    exact ⟨encode (false,x), perfect_encode _, (oddProbability_encode (false,x)).trans_lt hx⟩
