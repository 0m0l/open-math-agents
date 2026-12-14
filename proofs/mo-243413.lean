/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by James Reed (@jwr404), statement commit ee531de61f1c74f54d9d27a6b24ea26ed160eaad, based on the MathOverflow question by Kevin Beanland (https://mathoverflow.net/questions/243413).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #182320.
Source: https://github.com/xor2k/open-math-agents/blob/4781b3d7a48dfb1d0e8a21cf55835775e83c79c4/proofs/mo-243413.lean
Source commit: 4781b3d7a48dfb1d0e8a21cf55835775e83c79c4
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_243413

/-!
The obstruction is to a complementably universal separable Banach space, as in the
theorem of Johnson and Szankowski. The finite matrices below use characters of
binary vector spaces. A quadratic phase makes the changes in normalized traces
summable, while two disjoint sets of columns distinguish the branches.
-/

open scoped BigOperators ENNReal
open TopologicalSpace

namespace OMA.P243413

noncomputable section

private abbrev Bit := ZMod 2
private abbrev V (n : ℕ) := Fin n → Bit
private abbrev J (n : ℕ) := V n × V n
private abbrev R (n : ℕ) := J n × (Bit × Bit)

private def sign (a : Bit) : ℝ := if a = 0 then 1 else -1

@[simp] private lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] private lemma sign_one : sign 1 = -1 := by norm_num [sign]
private lemma bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sign_add (a b : Bit) : sign (a + b) = sign a * sign b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [show (1 + 1 : Bit) = 0 by decide]
@[simp] private lemma abs_sign (a : Bit) : |sign a| = 1 := by
  unfold sign
  split <;> norm_num

private lemma bit_add_self (a : Bit) : a + a = 0 := by
  rw [← two_mul]
  rw [show (2 : Bit) = 0 by decide, zero_mul]

private lemma bit_add_eq_zero (a b : Bit) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = (a + b) + b := by rw [add_assoc, bit_add_self, add_zero]
      _ = b := by rw [h, zero_add]
  · rintro rfl
    exact bit_add_self a

private def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

@[simp] private lemma avg_const {I : Type} [Fintype I] [Nonempty I] (a : ℝ) :
    avg (fun _ : I => a) = a := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp [avg, hc]

private lemma abs_avg_le {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {a : ℝ}
    (h : ∀ i, |f i| ≤ a) : |avg f| ≤ a := by
  have hc : (0 : ℝ) < Fintype.card I := by positivity
  rw [avg, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, a := Finset.sum_le_sum fun i _ => h i
    _ = a * Fintype.card I := by simp [mul_comm]

private lemma avg_sub {I : Type} [Fintype I] (f g : I → ℝ) :
    avg f - avg g = avg (fun i => f i - g i) := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

private lemma avg_swap {I K : Type} [Fintype I] [Fintype K] (f : I → K → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card K : ℝ)]

private def dot {n : ℕ} (a x : V n) : Bit := ∑ i, a i * x i

private lemma dot_add {n : ℕ} (a b x : V n) : dot a x + dot b x = dot (a + b) x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right {n : ℕ} (a x y : V n) :
    dot a x + dot a y = dot a (x + y) := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma sign_sum {I : Type} [Fintype I] (f : I → Bit) :
    sign (∑ i, f i) = ∏ i, sign (f i) := by
  classical
  have aux (s : Finset I) : sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, sign_add, ih]
  exact aux Finset.univ

private lemma avg_dot {n : ℕ} (a : V n) :
    avg (fun x => sign (dot a x)) = if a = 0 then 1 else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, dot]
  · simp only [ha, if_false, avg, dot, sign_sum]
    suffices h : (∑ x : V n, ∏ i, sign (a i * x i)) = 0 by rw [h, zero_div]
    have hprod : (∑ x : V n, ∏ i, sign (a i * x i)) = ∏ i, ∑ b : Bit, sign (a i * b) := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bit)
          (fun i b => sign (a i * b)))
    rw [hprod]
    have hex : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h1 : a i = 1 := by
      rcases (bit_cases (a i)) with h | h
      · exact (hi h).elim
      · exact h
    rw [h1]
    have hu : (Finset.univ : Finset Bit) = {0, 1} := by decide
    rw [hu, Finset.sum_pair (by decide : (0 : Bit) ≠ 1)]
    norm_num

/- Averaging a binary quadratic phase factors into one average per coordinate.
A coordinate with nonzero quadratic coefficient contributes at most one half. -/
private def phase {n : ℕ} (a b c : V n) (x y : V n) : Bit :=
  ∑ i, (a i * x i + b i * y i + c i * x i * y i)

private def weight (a b c : Bit) : ℝ :=
  avg (fun p : Bit × Bit => sign (a * p.1 + b * p.2 + c * p.1 * p.2))

private lemma abs_weight (a b c : Bit) :
    |weight a b c| ≤ if c = 1 then 1 / 2 else 1 := by
  have hu : (Finset.univ : Finset Bit) = {0, 1} := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    norm_num [weight, avg, Fintype.sum_prod_type, hu, Fintype.card_prod, ZMod.card,
      Finset.sum_insert, show (0 : Bit) ∉ ({1} : Finset Bit) by decide,
      show (1 + 1 : Bit) = 0 by decide, show (0 : Bit) ≠ 1 by decide,
      show (1 : Bit) ≠ 0 by decide, show (2 : Bit) = 0 by decide,
      show (3 : Bit) = 1 by decide]
  all_goals norm_num [show sign (2 : Bit) = 1 by rw [show (2 : Bit) = 0 by decide, sign_zero],
    show sign (3 : Bit) = -1 by rw [show (3 : Bit) = 1 by decide, sign_one]]

private lemma avg_phase {n : ℕ} (a b c : V n) :
    avg (fun p : J n => sign (phase a b c p.1 p.2)) = ∏ i, weight (a i) (b i) (c i) := by
  classical
  let e : (Fin n → Bit × Bit) ≃ J n :=
    ⟨fun f => (fun i => (f i).1, fun i => (f i).2), fun p i => (p.1 i, p.2 i),
      fun f => funext fun _ => Prod.eta _, fun _ => rfl⟩
  have he (f : Fin n → Bit × Bit) : e f = (fun i => (f i).1, fun i => (f i).2) := rfl
  unfold avg
  rw [← Equiv.sum_comp e, ← Fintype.card_congr e, Fintype.card_fun]
  simp only [he, phase, sign_sum]
  rw [show (∑ f : Fin n → Bit × Bit,
      ∏ i, sign (a i * (f i).1 + b i * (f i).2 + c i * (f i).1 * (f i).2)) =
      ∏ i, ∑ p : Bit × Bit, sign (a i * p.1 + b i * p.2 + c i * p.1 * p.2) by
        simpa only [Fintype.piFinset_univ] using
          (Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset (Bit × Bit))
            (fun i p => sign (a i * p.1 + b i * p.2 + c i * p.1 * p.2)))]
  simp [weight, avg, Finset.prod_div_distrib]

private lemma abs_avg_phase_le {n k : ℕ} (a b c : V n) (f : Fin k ↪ Fin n)
    (hf : ∀ i, c (f i) = 1) :
    |avg (fun p : J n => sign (phase a b c p.1 p.2))| ≤ (1 / 2 : ℝ) ^ k := by
  classical
  rw [avg_phase, Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin n, if i ∈ Finset.univ.map f then (1 / 2 : ℝ) else 1 := by
      refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
      split
      · rename_i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
        simpa [hf j] using abs_weight (a (f j)) (b (f j)) (c (f j))
      · exact (abs_weight _ _ _).trans (by split <;> norm_num)
    _ = _ := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp

private lemma avg_prod {I K : Type} [Fintype I] [Fintype K] (f : I × K → ℝ) :
    avg f = avg (fun i => avg (fun k => f (i, k))) := by
  simp [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div,
    div_div, mul_comm (Fintype.card I : ℝ)]

private lemma avg_mul_left {I : Type} [Fintype I] (a : ℝ) (f : I → ℝ) :
    avg (fun i => a * f i) = a * avg f := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc, avg]

private lemma avg_mul_right {I : Type} [Fintype I] (a : ℝ) (f : I → ℝ) :
    avg (fun i => f i * a) = avg f * a := by
  simp only [mul_comm _ a, avg_mul_left]

private lemma avg_mul_prod {I K : Type} [Fintype I] [Fintype K] (f : I → ℝ) (g : K → ℝ) :
    avg (fun p : I × K => f p.1 * g p.2) = avg f * avg g := by
  rw [avg_prod]
  simp only [avg_mul_left, avg_mul_right]

private lemma avg_phase_linear {n : ℕ} (a b : V n) (h : a ≠ 0 ∨ b ≠ 0) :
    avg (fun p : J n => sign (phase a b 0 p.1 p.2)) = 0 := by
  have hh (p : J n) : phase a b 0 p.1 p.2 = dot a p.1 + dot b p.2 := by
    simp [phase, dot, Finset.sum_add_distrib]
  simp_rw [hh, sign_add]
  rw [avg_mul_prod (fun x => sign (dot a x)) (fun y => sign (dot b y)), avg_dot, avg_dot]
  rcases h with ha | hb
  · simp [ha]
  · simp [hb]

private def mask {n : ℕ} (g : ℕ) : V n := fun i => if i.val % 5 = g then 1 else 0
private def prefixMask {n : ℕ} (g : ℕ) : V (n + 1) := Fin.snoc (mask g) 0

private def groupIndex (n : ℕ) (g : Fin 5) : Fin (n / 5) ↪ Fin n where
  toFun i := ⟨5 * i.val + g.val, by have := i.isLt; have := g.isLt; omega⟩
  inj' i j h := by
    have hh := congrArg Fin.val h
    apply Fin.ext
    dsimp at hh
    omega

private lemma mask_group (n : ℕ) (g : Fin 5) (k : ℕ) (i : Fin (n / 5)) :
    mask k (groupIndex n g i) = if g.val = k then 1 else 0 := by
  have hg := g.isLt
  have h : (5 * i.val + g.val) % 5 = g.val := by omega
  change (if (5 * i.val + g.val) % 5 = k then 1 else 0) = _
  rw [h]

private lemma prefixMask_group (n : ℕ) (g : Fin 5) (k : ℕ) (i : Fin (n / 5)) :
    prefixMask k (groupIndex n g i).castSucc = if g.val = k then 1 else 0 := by
  rw [prefixMask, Fin.snoc_castSucc, mask_group]

private def err (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n / 5)

private lemma err_nonneg (n : ℕ) : 0 ≤ err n := by unfold err; positivity

private lemma err_anti {m n : ℕ} (h : m ≤ n) : err n ≤ err m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private def quad {n : ℕ} (c : V n) (p : J n) : Bit := dot c (p.1 * p.2)

private lemma phase_eq {n : ℕ} (a b c : V n) (p : J n) :
    phase a b c p.1 p.2 = dot a p.1 + dot b p.2 + quad c p := by
  simp [phase, dot, quad, Finset.sum_add_distrib, mul_assoc]

private lemma phase_add {n : ℕ} (a b c a' b' c' : V n) (p : J n) :
    phase a b c p.1 p.2 + phase a' b' c' p.1 p.2 =
      phase (a + a') (b + b') (c + c') p.1 p.2 := by
  rw [phase_eq, phase_eq, phase_eq]
  unfold quad
  rw [← dot_add, ← dot_add, ← dot_add]
  abel

private lemma dot_snoc_right {n : ℕ} (a : V (n + 1)) (x : V n) (b : Bit) :
    dot a (Fin.snoc x b) = dot (Fin.init a) x + a (Fin.last n) * b := by
  rw [dot, Fin.sum_univ_castSucc]
  simp [dot, Fin.init]

private lemma quad_prefix {n : ℕ} (g : ℕ) (p : J (n + 1)) :
    quad (prefixMask g) p = quad (mask g) (Fin.init p.1, Fin.init p.2) := by
  rw [quad, dot, Fin.sum_univ_castSucc]
  simp [prefixMask, quad, dot, Fin.init]

private lemma quad_smul {n : ℕ} (a : Bit) (c : V n) (p : J n) :
    quad (a • c) p = a * quad c p := by
  simp [quad, dot, Finset.mul_sum, mul_assoc]

private lemma quad_add {n : ℕ} (c d : V n) (p : J n) :
    quad (c + d) p = quad c p + quad d p := (dot_add _ _ _).symm

private def word {m : ℕ} (r f : R m) : Bit :=
  dot r.1.1 f.1.1 + dot r.1.2 f.1.2 + r.2.1 * f.2.1 + r.2.2 * f.2.2

private lemma word_row_add {m : ℕ} (r s f : R m) :
    word r f + word s f = word (r + s) f := by
  simp only [word, Prod.fst_add, Prod.snd_add, add_mul, ← dot_add]
  abel

private lemma word_col_add {m : ℕ} (r f g : R m) :
    word r f + word r g = word r (f + g) := by
  simp only [word, Prod.fst_add, Prod.snd_add, mul_add, ← dot_add_right]
  abel

private lemma add_eq_zero_iff_eq {m : ℕ} (r s : R m) : r + s = 0 ↔ r = s := by
  rcases r with ⟨⟨a, b⟩,c,d⟩
  rcases s with ⟨⟨a', b'⟩,c',d'⟩
  simp [Prod.mk_add_mk, Prod.ext_iff, funext_iff, bit_add_eq_zero]

private lemma avg_word {m : ℕ} (f : R m) :
    avg (fun r : R m => sign (word r f)) = if f = 0 then 1 else 0 := by
  classical
  have hbit (a : Bit) : avg (fun b : Bit => sign (b * a)) = if a = 0 then 1 else 0 := by
    rcases bit_cases a with rfl | rfl
    · simp
    · have h : (Finset.univ : Finset Bit) = {0, 1} := by decide
      norm_num [avg, h, Finset.sum_pair, show (0 : Bit) ≠ 1 by decide,
        show (1 : Bit) ≠ 0 by decide]
  have hdot (a : V m) : avg (fun b : V m => sign (dot b a)) =
      if a = 0 then 1 else 0 := by
    simpa [dot, mul_comm] using avg_dot a
  simp only [word, sign_add]
  rw [show (fun r : R m => sign (dot r.1.1 f.1.1) * sign (dot r.1.2 f.1.2) *
      sign (r.2.1 * f.2.1) * sign (r.2.2 * f.2.2)) =
      fun r => (sign (dot r.1.1 f.1.1) * sign (dot r.1.2 f.1.2)) *
        (sign (r.2.1 * f.2.1) * sign (r.2.2 * f.2.2)) by
          funext r; ring]
  rw [avg_mul_prod (fun p : J m => sign (dot p.1 f.1.1) * sign (dot p.2 f.1.2))
    (fun p : Bit × Bit => sign (p.1 * f.2.1) * sign (p.2 * f.2.2)),
    avg_mul_prod (fun a => sign (dot a f.1.1)) (fun a => sign (dot a f.1.2)),
    avg_mul_prod (fun a => sign (a * f.2.1)) (fun a => sign (a * f.2.2)),
    hdot, hdot, hbit, hbit]
  simp only [show f = 0 ↔ f.1.1 = 0 ∧ f.1.2 = 0 ∧ f.2.1 = 0 ∧ f.2.2 = 0 by
    rcases f with ⟨⟨a, b⟩,c,d⟩
    simp [and_assoc]]
  split_ifs <;> simp_all

private lemma avg_columns {m : ℕ} (f g : R m) :
    avg (fun r : R m => sign (word r f) * sign (word r g)) = if f = g then 1 else 0 := by
  simp_rw [← sign_add, word_col_add]
  simp only [avg_word, add_eq_zero_iff_eq]

private def bit : Bool → Bit
  | false => 0
  | true => 1

private lemma bit_injective : Function.Injective bit := by
  intro b c h
  cases b <;> cases c <;> first | rfl | simp [bit] at h

/- The columns are distinct Walsh characters. The two outgoing families
and the incoming family are distinguished by shifts in the last two coordinates. -/
private def outFreq {n : ℕ} (b : Bool) (p : J (n + 1)) : R (n + 1) :=
  (p, quad (prefixMask 2) p + bit b, quad (prefixMask 3) p)

private def inFreq {n : ℕ} (p : J n) : R (n + 1) :=
  ((Fin.snoc p.1 (quad (mask 0) p), Fin.snoc p.2 (quad (mask 1) p)),
    quad (mask 2) p, quad (mask 3) p + 1)

private lemma outFreq_eq_iff {n : ℕ} {b c : Bool} {p q : J (n + 1)} :
    outFreq b p = outFreq c q ↔ b = c ∧ p = q := by
  constructor
  · intro h
    have hp : p = q := congrArg Prod.fst h
    subst q
    have hh : quad (prefixMask 2) p + bit b = quad (prefixMask 2) p + bit c :=
      congrArg (fun r : R (n + 1) => r.2.1) h
    exact ⟨bit_injective (add_left_cancel hh), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma inFreq_injective (n : ℕ) : Function.Injective (@inFreq n) := by
  intro p q h
  apply Prod.ext
  · simpa [inFreq] using congrArg (fun r : R (n + 1) => Fin.init r.1.1) h
  · simpa [inFreq] using congrArg (fun r : R (n + 1) => Fin.init r.1.2) h

private lemma outFreq_ne_inFreq {n : ℕ} (b : Bool) (p : J (n + 1)) (q : J n) :
    outFreq b p ≠ inFreq q := by
  intro h
  have hx : Fin.init p.1 = q.1 := by
    simpa [outFreq, inFreq] using congrArg (fun r : R (n + 1) => Fin.init r.1.1) h
  have hy : Fin.init p.2 = q.2 := by
    simpa [outFreq, inFreq] using congrArg (fun r : R (n + 1) => Fin.init r.1.2) h
  have hz : quad (mask 3) q = quad (mask 3) q + 1 := by
    simpa [outFreq, inFreq, quad_prefix, hx, hy] using
      congrArg (fun r : R (n + 1) => r.2.2) h
  have hh : quad (mask 3) q + 1 = quad (mask 3) q + 0 := by simpa using hz.symm
  exact one_ne_zero (add_left_cancel hh)

private def outMat {n : ℕ} (b : Bool) (r : R (n + 1)) (p : J (n + 1)) : ℝ :=
  sign (word r (outFreq b p))

private def inMat {n : ℕ} (r : R (n + 1)) (p : J n) : ℝ :=
  sign (word r (inFreq p) + quad (mask 4) p)

@[simp] private lemma abs_outMat {n : ℕ} (b : Bool) (r : R (n + 1)) (p : J (n + 1)) :
    |outMat b r p| = 1 := abs_sign _

@[simp] private lemma abs_inMat {n : ℕ} (r : R (n + 1)) (p : J n) :
    |inMat r p| = 1 := abs_sign _

private lemma out_orth {n : ℕ} (b c : Bool) (p q : J (n + 1)) :
    avg (fun r => outMat b r p * outMat c r q) = if b = c ∧ p = q then 1 else 0 := by
  classical
  simp only [outMat, avg_columns, outFreq_eq_iff]

private lemma in_orth {n : ℕ} (p q : J n) :
    avg (fun r => inMat r p * inMat r q) = if p = q then 1 else 0 := by
  classical
  have hh (r : R (n + 1)) :
      inMat r p * inMat r q =
        (sign (word r (inFreq p)) * sign (word r (inFreq q))) *
          (sign (quad (mask 4) p) * sign (quad (mask 4) q)) := by
    simp only [inMat, sign_add]
    ring
  simp only [hh, avg_mul_right, avg_columns, (inFreq_injective n).eq_iff]
  by_cases h : p = q
  · subst q
    rw [if_pos rfl, one_mul, ← sign_add, bit_add_self, sign_zero]
  · simp [h]

private lemma out_in_orth {n : ℕ} (b : Bool) (p : J (n + 1)) (q : J n) :
    avg (fun r => outMat b r p * inMat r q) = 0 := by
  classical
  simp only [outMat, inMat, sign_add, ← mul_assoc, avg_mul_right, avg_columns,
    outFreq_ne_inFreq, if_false, zero_mul]

private lemma in_out_orth {n : ℕ} (p : J n) (b : Bool) (q : J (n + 1)) :
    avg (fun r => inMat r p * outMat b r q) = 0 := by
  simp_rw [mul_comm (inMat _ _)]
  exact out_in_orth b q p

/- Four disjoint groups of coordinates provide the quadratic coefficients
for the column graphs. The fifth group provides the sign twist that controls
the product of rows from adjacent blocks. -/
private def outCoeffs {n : ℕ} (r : R (n + 1)) : V (n + 1) :=
  r.2.1 • prefixMask 2 + r.2.2 • prefixMask 3

private def inCoeffs {n : ℕ} (r : R (n + 1)) : V n :=
  r.1.1 (Fin.last n) • mask 0 + r.1.2 (Fin.last n) • mask 1 +
    r.2.1 • mask 2 + r.2.2 • mask 3

private lemma out_word {n : ℕ} (b : Bool) (r : R (n + 1)) (p : J (n + 1)) :
    word r (outFreq b p) = r.2.1 * bit b + phase r.1.1 r.1.2 (outCoeffs r) p.1 p.2 := by
  simp only [word, outFreq, outCoeffs, phase_eq, quad_add, quad_smul, mul_add]
  abel

private lemma in_word {n : ℕ} (r : R (n + 1)) (p : J n) :
    word r (inFreq p) = r.2.2 +
      phase (Fin.init r.1.1) (Fin.init r.1.2) (inCoeffs r) p.1 p.2 := by
  simp only [word, inFreq, inCoeffs, dot_snoc_right, phase_eq, quad_add, quad_smul, mul_add,
    mul_one]
  abel

private lemma abs_avg_shift_phase {n : ℕ} (d : Bit) (a b c : V n) :
    |avg (fun p : J n => sign (d + phase a b c p.1 p.2))| =
      |avg (fun p : J n => sign (phase a b c p.1 p.2))| := by
  simp only [sign_add, avg_mul_left, abs_mul, abs_sign, one_mul]

private lemma bit_one_of_ne_zero {a : Bit} (h : a ≠ 0) : a = 1 :=
  (bit_cases a).resolve_left h

private lemma out_small {n : ℕ} (b : Bool) (r : R (n + 1)) (hr : r ≠ 0) :
    |avg (fun p => outMat b r p)| ≤ err n := by
  simp only [outMat, out_word, abs_avg_shift_phase]
  by_cases h₁ : r.2.1 = 0
  · by_cases h₂ : r.2.2 = 0
    · have h : r.1.1 ≠ 0 ∨ r.1.2 ≠ 0 := by
        by_contra! h
        exact hr (Prod.ext (Prod.ext h.1 h.2) (Prod.ext h₁ h₂))
      simpa [outCoeffs, h₁, h₂, avg_phase_linear _ _ h] using err_nonneg n
    · apply abs_avg_phase_le _ _ _ ((groupIndex n 3).trans ⟨Fin.castSucc, Fin.castSucc_injective _⟩)
      intro i
      change outCoeffs r (groupIndex n 3 i).castSucc = 1
      simp [outCoeffs, prefixMask_group, bit_one_of_ne_zero h₂]
  · apply abs_avg_phase_le _ _ _ ((groupIndex n 2).trans ⟨Fin.castSucc, Fin.castSucc_injective _⟩)
    intro i
    change outCoeffs r (groupIndex n 2 i).castSucc = 1
    simp [outCoeffs, prefixMask_group, bit_one_of_ne_zero h₁]

private lemma in_small {n : ℕ} (r : R (n + 1)) (hr : r ≠ 0) :
    |avg (fun p : J n => sign (word r (inFreq p)))| ≤ err n := by
  simp only [in_word, abs_avg_shift_phase]
  by_cases ha : r.1.1 (Fin.last n) = 0
  · by_cases hb : r.1.2 (Fin.last n) = 0
    · by_cases hc : r.2.1 = 0
      · by_cases hd : r.2.2 = 0
        · have h : Fin.init r.1.1 ≠ 0 ∨ Fin.init r.1.2 ≠ 0 := by
            by_contra! h
            have hz (x : V (n + 1)) (h₁ : Fin.init x = 0) (h₂ : x (Fin.last n) = 0) :
                x = 0 := by
              funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · exact h₂
              · exact congrFun h₁ j
            exact hr (Prod.ext (Prod.ext (hz _ h.1 ha) (hz _ h.2 hb)) (Prod.ext hc hd))
          simpa [inCoeffs, ha, hb, hc, hd, avg_phase_linear _ _ h] using err_nonneg n
        · apply abs_avg_phase_le _ _ _ (groupIndex n 3)
          intro i
          simp [inCoeffs, mask_group, bit_one_of_ne_zero hd]
      · apply abs_avg_phase_le _ _ _ (groupIndex n 2)
        intro i
        simp [inCoeffs, mask_group, bit_one_of_ne_zero hc]
    · apply abs_avg_phase_le _ _ _ (groupIndex n 1)
      intro i
      simp [inCoeffs, mask_group, bit_one_of_ne_zero hb]
  · apply abs_avg_phase_le _ _ _ (groupIndex n 0)
    intro i
    simp [inCoeffs, mask_group, bit_one_of_ne_zero ha]

private lemma out_rows {n : ℕ} (b : Bool) {r s : R (n + 1)} (h : r ≠ s) :
    |avg (fun p => outMat b r p * outMat b s p)| ≤ err n := by
  simpa only [outMat, ← sign_add, word_row_add] using
    out_small b (r + s) (mt (add_eq_zero_iff_eq r s).1 h)

private lemma in_rows {n : ℕ} {r s : R (n + 1)} (h : r ≠ s) :
    |avg (fun p : J n => inMat r p * inMat s p)| ≤ err n := by
  have hw (p : J n) :
      word r (inFreq p) + quad (mask 4) p + (word s (inFreq p) + quad (mask 4) p) =
        word (r + s) (inFreq p) := by
    rw [← word_row_add]
    rw [show word r (inFreq p) + quad (mask 4) p + (word s (inFreq p) + quad (mask 4) p) =
      (word r (inFreq p) + word s (inFreq p)) + (quad (mask 4) p + quad (mask 4) p) by abel,
      bit_add_self, add_zero]
  simpa only [inMat, ← sign_add, hw] using
    in_small (r + s) (mt (add_eq_zero_iff_eq r s).1 h)

private lemma link_rows {n : ℕ} (b : Bool) (r : R (n + 1)) (s : R (n + 2)) :
    |avg (fun p => outMat b r p * inMat s p)| ≤ err n := by
  have hw (p : J (n + 1)) :
      word r (outFreq b p) + (word s (inFreq p) + quad (mask 4) p) =
        (r.2.1 * bit b + s.2.2) +
          phase (r.1.1 + Fin.init s.1.1) (r.1.2 + Fin.init s.1.2)
            (outCoeffs r + inCoeffs s + mask 4) p.1 p.2 := by
    simp only [out_word, in_word, phase_eq, quad_add, ← dot_add]
    abel
  simp only [outMat, inMat, ← sign_add, hw, abs_avg_shift_phase]
  apply abs_avg_phase_le _ _ _ ((groupIndex n 4).trans ⟨Fin.castSucc, Fin.castSucc_injective _⟩)
  intro i
  have hm (g : ℕ) :
      (mask g : V (n + 1)) (groupIndex n 4 i).castSucc = if (4 : ℕ) = g then 1 else 0 := by
    have hh : (5 * i.val + 4) % 5 = 4 := by omega
    change (if (5 * i.val + 4) % 5 = g then 1 else 0) = _
    rw [hh]
  change ((outCoeffs r + inCoeffs s + mask 4 : V (n + 1))) (groupIndex n 4 i).castSucc = 1
  simp [outCoeffs, inCoeffs, hm, prefixMask_group]

/- Each generator occupies two consecutive blocks. The two coefficient
functionals are defined by the orthogonal columns on those blocks. -/
private abbrev Coord := Σ n : ℕ, R (n + 1)
private abbrev Column := Σ n : ℕ, J (n + 1)
private abbrev Ambient := lp (fun _ : Coord => ℝ) ∞
private abbrev Branch := ℕ → Bool

private def zValue (α : Branch) (n : ℕ) (p : J (n + 1)) (i : Coord) : ℝ :=
  if h : i.1 = n then
    outMat (α n) (h ▸ i.2) p
  else if h : i.1 = n + 1 then
    inMat (h ▸ i.2) p
  else 0

private lemma abs_zValue_le (α : Branch) (n : ℕ) (p : J (n + 1)) (i : Coord) :
    |zValue α n p i| ≤ 1 := by
  unfold zValue
  split
  · simp
  · split <;> simp

private def zAmbient (α : Branch) (n : ℕ) (p : J (n + 1)) : Ambient :=
  ⟨zValue α n p, memℓp_infty ⟨1, by
    rintro - ⟨i, rfl⟩
    exact abs_zValue_le α n p i⟩⟩

private def space (α : Branch) : Submodule ℝ Ambient :=
  (Submodule.span ℝ (Set.range fun i : Column => zAmbient α i.1 i.2)).topologicalClosure

private lemma z_mem (α : Branch) (n : ℕ) (p : J (n + 1)) : zAmbient α n p ∈ space α :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨n, p⟩, rfl⟩)

private def z (α : Branch) (n : ℕ) (p : J (n + 1)) : space α :=
  ⟨zAmbient α n p, z_mem α n p⟩

private instance (α : Branch) : CompleteSpace (space α) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private instance (α : Branch) : SeparableSpace (space α) :=
  (IsSeparable.closure (IsSeparable.span (R := ℝ)
    (Set.countable_range (fun i : Column => zAmbient α i.1 i.2)).isSeparable)).separableSpace

private def coord (i : Coord) : Ambient →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : Coord => ℝ) ∞ i

private lemma coord_apply (i : Coord) (x : Ambient) : coord i x = x i := rfl

private lemma abs_coord_le (i : Coord) (x : Ambient) : |coord i x| ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x i

private lemma coord_z_out (α : Branch) (n : ℕ) (r : R (n + 1)) (p : J (n + 1)) :
    coord ⟨n, r⟩ (zAmbient α n p) = outMat (α n) r p := by
  simp [coord_apply, zAmbient, zValue]

private lemma coord_z_in (α : Branch) (n : ℕ) (r : R (n + 2)) (p : J (n + 1)) :
    coord ⟨n + 1, r⟩ (zAmbient α n p) = inMat r p := by
  simp [coord_apply, zAmbient, zValue]

private lemma coord_z_zero (α : Branch) {m n : ℕ} (hm : m ≠ n) (hn : m ≠ n + 1)
    (r : R (m + 1)) (p : J (n + 1)) :
    coord ⟨m, r⟩ (zAmbient α n p) = 0 := by
  simp [coord_apply, zAmbient, zValue, hm, hn]

private def linAvg {I M : Type} [Fintype I] [AddCommGroup M] [Module ℝ M]
    (f : I → M) : M :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, f i

private lemma map_linAvg {I M N : Type} [Fintype I] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (L : M →ₗ[ℝ] N) (f : I → M) :
    L (linAvg f) = linAvg (fun i => L (f i)) := by
  rw [linAvg, map_smul, map_sum, linAvg]

private lemma linAvg_real {I : Type} [Fintype I] (f : I → ℝ) :
    linAvg f = avg f := by
  rw [linAvg, avg, smul_eq_mul, div_eq_mul_inv, mul_comm]

private def dual {n : ℕ} (a : R (n + 1) → ℝ) : Ambient →L[ℝ] ℝ :=
  linAvg (fun r => a r • coord ⟨n, r⟩)

private lemma dual_apply {n : ℕ} (a : R (n + 1) → ℝ) (x : Ambient) :
    dual a x = avg (fun r => a r * coord ⟨n, r⟩ x) := by
  simp only [dual, linAvg, smul_apply, sum_apply,
    smul_eq_mul, avg, div_eq_mul_inv, mul_comm _ (Fintype.card (R (n + 1)) : ℝ)⁻¹]

private lemma dual_bound {n : ℕ} {a : R (n + 1) → ℝ} (ha : ∀ r, |a r| = 1)
    (x : Ambient) :
    |dual a x| ≤ ‖x‖ := by
  rw [dual_apply]
  apply abs_avg_le
  intro r
  rw [abs_mul, ha, one_mul]
  exact abs_coord_le _ _

private def outDual (b : Bool) (n : ℕ) (p : J (n + 1)) : Ambient →L[ℝ] ℝ :=
  dual (fun r => outMat b r p)

private def inDual (n : ℕ) (p : J (n + 1)) : Ambient →L[ℝ] ℝ :=
  dual (n := n + 1) (fun r => inMat r p)

private lemma outDual_z (α : Branch) (b : Bool) (n : ℕ) (p : J (n + 1))
    (m : ℕ) (q : J (m + 1)) :
    outDual b n p (zAmbient α m q) = if h : m = n then
      if b = α n ∧ p = (h ▸ q) then 1 else 0 else 0 := by
  classical
  by_cases hm : m = n
  · subst m
    simp only [outDual, dual_apply, coord_z_out, dite_true, out_orth]
  · by_cases hm' : n = m + 1
    · subst n
      simp only [outDual, dual_apply, coord_z_in, out_in_orth, hm, dite_false]
    · simp only [outDual, dual_apply, coord_z_zero α (Ne.symm hm) hm', mul_zero,
        avg_const, hm, dite_false]

private lemma inDual_z (α : Branch) (n : ℕ) (p : J (n + 1)) (m : ℕ) (q : J (m + 1)) :
    inDual n p (zAmbient α m q) = if h : m = n then
      if p = (h ▸ q) then 1 else 0 else 0 := by
  classical
  by_cases hm : m = n
  · subst m
    simp only [inDual, dual_apply, coord_z_in, dite_true, in_orth]
  · by_cases hm' : m = n + 1
    · subst m
      simp only [inDual, dual_apply, coord_z_out, in_out_orth, hm, dite_false]
    · have hne : n + 1 ≠ m + 1 := by omega
      simp only [inDual, dual_apply, coord_z_zero α (Ne.symm hm') hne, mul_zero,
        avg_const, hm, dite_false]

private lemma vanish (α : Branch) (L : Ambient →L[ℝ] ℝ)
    (h : ∀ n p, L (zAmbient α n p) = 0) (x : space α) : L (x : Ambient) = 0 := by
  have hh : space α ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro - ⟨⟨n, p⟩, rfl⟩
      exact h n p
    · exact L.isClosed_ker
  exact hh x.property

private lemma outDual_wrong (α : Branch) (b : Bool) (n : ℕ) (p : J (n + 1))
    (h : b ≠ α n) (x : space α) :
    outDual b n p (x : Ambient) = 0 := by
  apply vanish
  intro m q
  rw [outDual_z]
  split <;> simp [h]

private lemma outDual_eq_inDual (α : Branch) (n : ℕ) (p : J (n + 1)) (x : space α) :
    outDual (α n) n p (x : Ambient) = inDual n p (x : Ambient) := by
  apply sub_eq_zero.mp
  change (outDual (α n) n p - inDual n p) (x : Ambient) = 0
  apply vanish
  intro m q
  rw [sub_apply, outDual_z, inDual_z]
  split <;> simp

/- Rewriting two successive trace averages on their common block gives
vectors in which the contribution at the central coordinate cancels exactly. -/
private def balance (α : Branch) (n : ℕ) (r : R (n + 2)) : space α :=
  linAvg (fun p => outMat (α (n + 1)) r p • z α (n + 1) p) -
    linAvg (fun p => inMat r p • z α n p)

private def evalSpace (α : Branch) (i : Coord) : space α →L[ℝ] ℝ :=
  (coord i).domRestrict (space α)

private lemma balance_eval {α β : Branch} (T : space α →L[ℝ] space β)
    (n : ℕ) (r : R (n + 2)) (i : Coord) :
    evalSpace β i (T (balance α n r)) =
      avg (fun p => outMat (α (n + 1)) r p * evalSpace β i (T (z α (n + 1) p))) -
        avg (fun p => inMat r p * evalSpace β i (T (z α n p))) := by
  let L : space α →ₗ[ℝ] ℝ := ((evalSpace β i).comp T).toLinearMap
  change L (balance α n r) =
    avg (fun p => outMat (α (n + 1)) r p * L (z α (n + 1) p)) -
      avg (fun p => inMat r p * L (z α n p))
  simp only [balance, map_sub, map_linAvg, map_smul, smul_eq_mul, linAvg_real]

private lemma balance_coord (α : Branch) (n : ℕ) (r : R (n + 2)) (i : Coord) :
    coord i (balance α n r : Ambient) =
      avg (fun p => outMat (α (n + 1)) r p * coord i (zAmbient α (n + 1) p)) -
        avg (fun p => inMat r p * coord i (zAmbient α n p)) :=
  balance_eval (ContinuousLinearMap.id ℝ (space α)) n r i

private lemma norm_balance (α : Branch) (n : ℕ) (r : R (n + 2)) :
    ‖balance α n r‖ ≤ 2 * err n := by
  classical
  change ‖(balance α n r : Ambient)‖ ≤ 2 * err n
  apply lp.norm_le_of_forall_le (by have := err_nonneg n; positivity)
  rintro ⟨m, s⟩
  change |coord ⟨m, s⟩ (balance α n r : Ambient)| ≤ _
  rw [balance_coord]
  by_cases hn : m = n
  · subst m
    have hz (p : J (n + 2)) : coord ⟨n, s⟩ (zAmbient α (n + 1) p) = 0 :=
      coord_z_zero α (by omega) (by omega) s p
    simp only [hz, mul_zero, avg_const, coord_z_out, zero_sub, abs_neg]
    calc
      _ ≤ err n := by simpa only [mul_comm (inMat r _)] using link_rows (α n) s r
      _ ≤ 2 * err n := by linarith [err_nonneg n]
  · by_cases hn' : m = n + 1
    · subst m
      simp only [coord_z_out, coord_z_in]
      by_cases h : r = s
      · subst s
        have hout (p : J (n + 2)) : outMat (α (n + 1)) r p * outMat (α (n + 1)) r p = 1 := by
          rw [← pow_two, ← sq_abs, abs_outMat, one_pow]
        have hin (p : J (n + 1)) : inMat r p * inMat r p = 1 := by
          rw [← pow_two, ← sq_abs, abs_inMat, one_pow]
        simp [hout, hin, err_nonneg]
      · calc
          _ ≤ |avg (fun p => outMat (α (n + 1)) r p * outMat (α (n + 1)) s p)| +
              |avg (fun p => inMat r p * inMat s p)| := by
                simpa only [sub_eq_add_neg, abs_neg] using
                  abs_add_le (avg (fun p => outMat (α (n + 1)) r p * outMat (α (n + 1)) s p))
                    (-avg (fun p => inMat r p * inMat s p))
          _ ≤ err (n + 1) + err (n + 1) := add_le_add (out_rows (α (n + 1)) h) (in_rows h)
          _ ≤ 2 * err n := by linarith [err_anti (Nat.le_succ n)]
    · by_cases hn'' : m = n + 2
      · subst m
        have hz (p : J (n + 1)) : coord ⟨n + 2, s⟩ (zAmbient α n p) = 0 :=
          coord_z_zero α (by omega) (by omega) s p
        simp only [hz, mul_zero, avg_const, coord_z_in, sub_zero]
        calc
          _ ≤ err (n + 1) := link_rows (α (n + 1)) r s
          _ ≤ 2 * err n := by linarith [err_anti (Nat.le_succ n), err_nonneg n]
      · simp [coord_z_zero α hn hn', coord_z_zero α hn' hn'', err_nonneg]

private def trace {α β : Branch} (T : space α →L[ℝ] space β) (n : ℕ) : ℝ :=
  avg (fun p => outDual (α n) n p (T (z α n p) : Ambient))

private lemma trace_zero {α β : Branch} (T : space α →L[ℝ] space β) (n : ℕ)
    (h : α n ≠ β n) : trace T n = 0 := by
  simp [trace, outDual_wrong β (α n) n _ h]

private lemma trace_diff {α β : Branch} (T : space α →L[ℝ] space β) (n : ℕ)
    (h : α n = β n) :
    trace T (n + 1) - trace T n =
      avg (fun r : R (n + 2) => evalSpace β ⟨n + 1, r⟩ (T (balance α n r))) := by
  have he (p : J (n + 1)) :
      outDual (α n) n p (T (z α n p) : Ambient) =
        inDual n p (T (z α n p) : Ambient) := by
    rw [h, outDual_eq_inDual]
  have h₁ : trace T n = avg (fun r : R (n + 2) =>
      avg (fun p : J (n + 1) => inMat r p * evalSpace β ⟨n + 1, r⟩ (T (z α n p)))) := by
    simp only [trace, he, inDual, dual_apply, evalSpace, ContinuousLinearMap.domRestrict_apply]
    exact avg_swap _
  have h₂ : trace T (n + 1) = avg (fun r : R (n + 2) =>
      avg (fun p : J (n + 2) => outMat (α (n + 1)) r p * evalSpace β ⟨n + 1, r⟩ (T (z α (n + 1) p)))) := by
    simp only [trace, outDual, dual_apply, evalSpace, ContinuousLinearMap.domRestrict_apply]
    exact avg_swap _
  rw [h₂, h₁, avg_sub]
  simp only [balance_eval]

private lemma trace_step {α β : Branch} (T : space α →L[ℝ] space β) (n : ℕ)
    (h : α n = β n) : |trace T (n + 1) - trace T n| ≤ ‖T‖ * (2 * err n) := by
  rw [trace_diff T n h]
  apply abs_avg_le
  intro r
  calc
    _ ≤ ‖T (balance α n r)‖ := abs_coord_le _ _
    _ ≤ ‖T‖ * ‖balance α n r‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (2 * err n) := mul_le_mul_of_nonneg_left (norm_balance α n r) (norm_nonneg T)

/- A tail bound for the trace changes, evaluated as a geometric series
with five consecutive terms of each size. -/
private def tail (n : ℕ) : ℝ := 2 * (10 - ((n % 5 : ℕ) : ℝ)) * err n

private lemma tail_nonneg (n : ℕ) : 0 ≤ tail n := by
  have hn : ((n % 5 : ℕ) : ℝ) ≤ 10 := by
    exact_mod_cast (show n % 5 ≤ 10 by omega)
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hn)) (err_nonneg n)

private lemma tail_step (n : ℕ) : tail n - tail (n + 1) = 2 * err n := by
  by_cases h : n % 5 = 4
  · have h₁ : (n + 1) % 5 = 0 := by omega
    have h₂ : (n + 1) / 5 = n / 5 + 1 := by omega
    simp only [tail, err, h, h₁, h₂, pow_succ]
    push_cast
    ring
  · have h₁ : (n + 1) % 5 = n % 5 + 1 := by omega
    have h₂ : (n + 1) / 5 = n / 5 := by omega
    simp only [tail, err, h₁, h₂, Nat.cast_add, Nat.cast_one]
    ring

private lemma tail_small (c : ℝ) (hc : 0 ≤ c) : ∃ n, c * tail n < 1 / 2 := by
  have he : 0 < (1 / 2 : ℝ) / (20 * (c + 1)) := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨5*k, ?_⟩
  have h₁ : (5*k) % 5 = 0 := by omega
  have h₂ : (5*k) / 5 = k := by omega
  rw [tail, err, h₁, h₂, Nat.cast_zero, sub_zero]
  have hh := (lt_div_iff₀ (show 0 < 20 * (c + 1) by positivity)).mp hk
  calc
    _ ≤ (1 / 2 : ℝ)^k * (20 * (c + 1)) := by
      nlinarith only [show 0 ≤ (1 / 2 : ℝ)^k by positivity]
    _ < 1 / 2 := hh

private lemma trace_bound {α β : Branch} (T : space α →L[ℝ] space β) {m n : ℕ}
    (hmn : m ≤ n) (h : ∀ j, m ≤ j → j < n → α j = β j) :
    |trace T n - trace T m| ≤ ‖T‖ * (tail m - tail n) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h₁ := ih (fun j hj hjn => h j hj (by omega))
    have h₂ := trace_step T n (h n hmn (by omega))
    calc
      _ = |(trace T (n + 1) - trace T n) + (trace T n - trace T m)| := by
        congr 1
        ring
      _ ≤ |trace T (n + 1) - trace T n| + |trace T n - trace T m| := abs_add_le _ _
      _ ≤ ‖T‖ * (2 * err n) + ‖T‖ * (tail m - tail n) := add_le_add h₂ h₁
      _ = _ := by rw [← tail_step n]; ring

private instance : Uncountable Branch := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨i, hi⟩ := hf (fun n => !(f n n))
  have h : f i i = !(f i i) := congrFun hi i
  cases hfi : f i i <;> rw [hfi] at h <;> contradiction

/- The norm bounds and finite approximations in a countable dense set
force two distinct branches to have nearly the same trace at a common level.
The trace is zero at their first disagreement. -/
private theorem no_common_space (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeparableSpace Y]
    (h : ∀ α : Branch, ∃ (e : space α →L[ℝ] Y) (p : Y →L[ℝ] space α),
      p.comp e = ContinuousLinearMap.id ℝ (space α)) : False := by
  classical
  choose e p hp using h
  let Families (k : ℕ) := {α : Branch // ‖e α‖ ≤ (k : ℝ) ∧ ‖p α‖ ≤ (k : ℝ)}
  have hu : ∃ k : ℕ, Uncountable (Families k) := by
    by_contra! hcount
    let (k : ℕ) : Countable (Families k) := hcount k
    apply not_surjective_countable_uncountable
      (fun a : Σ k : ℕ, Families k => (a.2 : Branch))
    intro α
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖e α‖ ‖p α‖)
    exact ⟨⟨k, α, (le_max_left _ _).trans hk.le, (le_max_right _ _).trans hk.le⟩, rfl⟩
  obtain ⟨k, hk⟩ := hu
  let _ : Uncountable (Families k) := hk
  obtain ⟨N, hN⟩ := tail_small ((k : ℝ) * k) (by positivity)
  let δ : ℝ := 1 / (8 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨d, hd⟩ := exists_dense_seq Y
  have happrox (α : Families k) (j : J (N + 1)) :
      ∃ i : ℕ, dist (e α (z α N j)) (d i) < δ :=
    Metric.denseRange_iff.mp hd _ _ hδ
  choose ix hix using happrox
  let label (α : Families k) : (Fin (N + 1) → Bool) × (J (N + 1) → ℕ) :=
    (fun j => α.val j.val, ix α)
  have hni := not_injective_uncountable_countable label
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨α, β, hlabel, hne⟩ := hni
  have hbits : ∀ j : ℕ, j ≤ N → α.val j = β.val j := by
    intro j hj
    exact congrFun (congrArg Prod.fst hlabel) ⟨j, by omega⟩
  have hdist (j : J (N + 1)) :
      ‖e α (z α N j) - e β (z β N j)‖ ≤ 2 * δ := by
    have hi : ix α j = ix β j := congrFun (congrArg Prod.snd hlabel) j
    rw [← dist_eq_norm]
    have ha := hix α j
    have hb := hix β j
    rw [← hi, dist_comm] at hb
    linarith [dist_triangle (e α (z α N j)) (d (ix α j)) (e β (z β N j))]
  let T := (p β).comp (e α)
  have hclose : |trace T N - 1| ≤ 1 / 4 := by
    have hdiff : trace T N - 1 = avg (fun j =>
        outDual (α.val N) N j (T (z α N j) : Ambient) - 1) := by
      rw [trace, ← avg_sub, avg_const]
    rw [hdiff]
    apply abs_avg_le
    intro j
    let L : Y →L[ℝ] ℝ := ((outDual (α.val N) N j).domRestrict (space β)).comp (p β)
    have hL : L (e β (z β N j)) = 1 := by
      change outDual (α.val N) N j (((p β).comp (e β) (z β N j) : space β) : Ambient) = 1
      rw [hp β]
      change outDual (α.val N) N j (zAmbient β N j) = 1
      simp [outDual_z, hbits N le_rfl]
    change |L (e α (z α N j)) - 1| ≤ _
    rw [show L (e α (z α N j)) - 1 = L (e α (z α N j) - e β (z β N j)) by
      rw [map_sub, hL]]
    calc
      _ ≤ ‖p β (e α (z α N j) - e β (z β N j))‖ :=
        dual_bound (fun r => abs_outMat (α.val N) r j) _
      _ ≤ ‖p β‖ * ‖e α (z α N j) - e β (z β N j)‖ := (p β).le_opNorm _
      _ ≤ (k : ℝ) * (2 * δ) :=
        mul_le_mul β.property.2 (hdist j) (norm_nonneg _) (by positivity)
      _ = (2 * (k : ℝ)) / (8 * ((k : ℝ) + 1)) := by
        simp only [δ, div_eq_mul_inv]
        ring
      _ ≤ 1 / 4 := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
  have he : ∃ j, α.val j ≠ β.val j := by
    by_contra! he
    exact hne (Subtype.ext (funext he))
  let m := Nat.find he
  have hm : α.val m ≠ β.val m := Nat.find_spec he
  have hNm : N < m := by
    by_contra! hle
    exact hm (hbits m hle)
  have htrace := trace_bound T hNm.le (fun j _ hj => not_not.mp (Nat.find_min he hj))
  rw [trace_zero T m hm, zero_sub, abs_neg] at htrace
  have hT : ‖T‖ ≤ (k : ℝ) * k :=
    (ContinuousLinearMap.opNorm_comp_le (p β) (e α)).trans
      (mul_le_mul β.property.2 α.property.1 (norm_nonneg (e α)) (by positivity))
  have hsmall : |trace T N| < 1 / 2 := calc
    _ ≤ ‖T‖ * (tail N - tail m) := htrace
    _ ≤ ‖T‖ * tail N :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (tail_nonneg m)) (norm_nonneg T)
    _ ≤ ((k : ℝ) * k) * tail N := mul_le_mul_of_nonneg_right hT (tail_nonneg N)
    _ < 1 / 2 := hN
  linarith [neg_abs_le (trace T N - 1), le_abs_self (trace T N)]

end

end OMA.P243413

open OMA.P243413 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243413.main) := by
  intro h
  rcases h with ⟨X, Y, nx, sx, cx, sepX, ny, sy, cy, sepY, hU⟩
  let _ := nx
  let _ := sx
  let _ := cx
  let _ := sepX
  let _ := ny
  let _ := sy
  let _ := cy
  let _ := sepY
  obtain ⟨U, hU⟩ := hU
  apply no_common_space Y
  intro α
  obtain ⟨C, B, hA⟩ := hU (space α) (space α) (ContinuousLinearMap.id ℝ (space α))
  exact ⟨U.comp C, B, hA.symm⟩
