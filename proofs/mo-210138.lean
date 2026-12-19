import OMAStatements.S_mo_210138
import Mathlib

-- Problem: mo-210138
-- Upstream: https://mathoverflow.net/questions/210138
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_210138
open OMA.S_mo_210138 MeasureTheory ProbabilityTheory

variable {m n : ℕ}

local instance prob (s : Slot m n) : IsProbabilityMeasure (siteLaw s) := by
  rcases s with a | b | c <;> simp only [siteLaw] <;> infer_instance

abbrev X (a : Fin m) : Slot m n := .inl a
abbrev Y (b : Fin n) : Slot m n := .inr (.inl b)
abbrev Z (a : Fin m) (b : Fin n) : Slot m n := .inr (.inr (a,b))

def flip (a : Fin m) (b : Fin n) (w : Weights m n) : Weights m n :=
  fun s => if s = X a then w (Z a b) + (w (X a) - w (Y b))
    else if s = Y b then w (Z a b) + (w (Y b) - w (X a))
    else if s = Z a b then min (w (X a)) (w (Y b)) else w s

lemma twice (a : Fin m) (b : Fin n) (w : Weights m n) :
    flip a b (flip a b w) = w := by
  funext s
  by_cases hx : s = X a
  · subst s
    simp [flip, X, Y, Z]
    omega
  by_cases hy : s = Y b
  · subst s
    simp [flip, X, Y, Z]
    omega
  by_cases hz : s = Z a b
  · subst s
    simp [flip, X, Y, Z]
    omega
  simp [flip, hx, hy, hz]

lemma mass (x y z : ℕ) :
    geometricMeasure boundaryProb {z + (x-y)} *
      (geometricMeasure boundaryProb {z + (y-x)} * geometricMeasure bulkProb {min x y}) =
    geometricMeasure boundaryProb {x} *
      (geometricMeasure boundaryProb {y} * geometricMeasure bulkProb {z}) := by
  have hb : boundaryProb ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [boundaryProb] at this
  have hc : bulkProb ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [bulkProb] at this
  simp only [geometricMeasure_singleton hb, geometricMeasure_singleton hc]
  simp only [boundaryProb, bulkProb]
  rw [show (1 - 3 / 4 : ℝ) = (1 - 1 / 2)^2 by norm_num]
  simp only [← pow_mul]
  have h (u v t : ℕ) :
      ENNReal.ofReal ((1 - 1 / 2 : ℝ)^u * (1/2)) *
        (ENNReal.ofReal ((1 - 1 / 2 : ℝ)^v * (1/2)) *
        ENNReal.ofReal ((1 - 1 / 2 : ℝ)^t * (3/4))) =
      ENNReal.ofReal ((1 - 1 / 2 : ℝ)^(u+v+t) * (1/2 * (1/2 * (3/4)))) := by
    rw [pow_add, pow_add, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [h, h, show z + (x-y) + (z + (y-x)) + 2 * min x y = x+y+2*z by omega]

lemma preserve (a : Fin m) (b : Fin n) :
    MeasurePreserving (flip a b) (rectangleLaw m n) (rectangleLaw m n) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun w => ?_⟩
  have he : flip a b ⁻¹' {w} = {flip a b w} := by
    ext v
    change flip a b v = w ↔ v = flip a b w
    constructor <;> intro e
    · rw [← e, twice]
    · rw [e, twice]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), he,
    rectangleLaw, Measure.pi_singleton, Measure.pi_singleton]
  let s : Finset (Slot m n) := {X a, Y b, Z a b}
  rw [← Finset.prod_mul_prod_compl s, ← Finset.prod_mul_prod_compl s (fun i => siteLaw i {w i})]
  congr 1
  · simpa [s, X, Y, Z, flip, siteLaw] using mass (w (X a)) (w (Y b)) (w (Z a b))
  · apply Finset.prod_congr rfl
    intro i hi
    simp [s] at hi
    rw [show flip a b w i = w i by simp [flip, hi.1, hi.2.1, hi.2.2]]

abbrev G (w : Weights m n) (x y : ℕ) : ℤ := lastPassage w x y

lemma cell (w : Weights m n) (a : Fin m) (b : Fin n) :
    G w (a.val+1) (b.val+1) =
    max (G w a (b.val+1)) (G w (a.val+1) b) + w (Z a b) := by
  simp [G, lastPassage, passage, OMA.S_mo_210138.interior, a.isLt, b.isLt, Z]

def Good (T : Weights m n → Weights m n) :=
  MeasurePreserving T (rectangleLaw m n) (rectangleLaw m n)

lemma row (b : Fin n) (T : Weights m n → Weights m n) (ht : Good T)
    (hv : ∀ w, T w (Y b) = w (Y b))
    (hz : ∀ w a, T w (Z a b) = w (Z a b))
    (k : ℕ) (hk : k ≤ m)
    (hh : ∀ w (a : Fin m), a.val < k →
      (T w (X a) : ℤ) = G w (a.val+1) b - G w a b) :
    ∃ U : Weights m n → Weights m n, Good U ∧
      (∀ w (a : Fin m), (U w (X a) : ℤ) = if a.val < k then
        G w (a.val+1) (b.val+1) - G w a (b.val+1) else T w (X a)) ∧
      (∀ w, (U w (Y b) : ℤ) = G w k (b.val+1) - G w k b) ∧
      (∀ w c, c ≠ b → U w (Y c) = T w (Y c)) ∧
      (∀ w a c, c ≠ b ∨ k ≤ a.val → U w (Z a c) = T w (Z a c)) := by
  induction k with
  | zero =>
    refine ⟨T, ht, by simp, ?_, by simp, by simp⟩
    intro w
    rw [hv]
    simp [G, lastPassage, passage, axisV, b.isLt, Y]
  | succ k ih =>
    obtain ⟨U, hu, ux, uy, uv, uz⟩ := ih (by omega) (fun w a h => hh w a (by omega))
    let p : Fin m := ⟨k, hk⟩
    have step (w : Weights m n) :
        (flip p b (U w) (X p) : ℤ) = G w (k+1) (b.val+1) - G w k (b.val+1) ∧
        (flip p b (U w) (Y b) : ℤ) = G w (k+1) (b.val+1) - G w (k+1) b := by
      have ex := ux w p
      rw [if_neg (by simp [p]), hh w p (by simp [p])] at ex
      have ey := uy w
      have ez := uz w p b (.inr le_rfl)
      rw [hz] at ez
      have ec := cell w p b
      simp only [flip, X, Y, Z, p, ↓reduceIte, reduceCtorEq] at *
      omega
    refine ⟨flip p b ∘ U, (preserve p b).comp hu, ?_, fun w => (step w).2, ?_, ?_⟩
    · intro w a
      by_cases e : a = p
      · subst a
        rw [if_pos (by simp [p])]
        exact (step w).1
      have h : a.val ≠ k := fun he => e (Fin.ext he)
      rw [show (flip p b ∘ U) w (X a) = U w (X a) by simp [flip, X, Y, Z, e],
        ux]
      split_ifs <;> omega
    · intro w c h
      simpa [flip, X, Y, Z, h] using uv w c h
    · intro w a c h
      have e : ¬ (a = p ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        simp [p] at h
      simp only [Function.comp_apply, flip, X, Y, Z, reduceCtorEq, Sum.inr.injEq,
        Prod.mk.injEq, e, ↓reduceIte]
      exact uz w a c (by omega)

lemma sweep (i j : ℕ) (hi : i ≤ m) (r : ℕ) (hr : r ≤ n) :
    ∃ T : Weights m n → Weights m n, Good T ∧
      (∀ w (a : Fin m), (T w (X a) : ℤ) =
        G w (a.val+1) (if a.val < i then r else min r j) -
        G w a (if a.val < i then r else min r j)) ∧
      (∀ w (b : Fin n), j ≤ b.val → b.val < r →
        (T w (Y b) : ℤ) = G w i (b.val+1) - G w i b) ∧
      (∀ w (b : Fin n), r ≤ b.val → T w (Y b) = w (Y b)) ∧
      (∀ w a (b : Fin n), r ≤ b.val → T w (Z a b) = w (Z a b)) := by
  induction r with
  | zero =>
    refine ⟨id, MeasurePreserving.id _, ?_, by simp, by simp, by simp⟩
    intro w a
    simp [G, lastPassage, passage, axisH, a.isLt, X]
  | succ r ih =>
    obtain ⟨T, ht, tx, ty, tv, tz⟩ := ih (by omega)
    let b : Fin n := ⟨r, hr⟩
    let k := if r < j then m else i
    have hh (w : Weights m n) (a : Fin m) (ha : a.val < k) :
        (T w (X a) : ℤ) = G w (a.val+1) b - G w a b := by
      rw [tx, show (if a.val < i then r else min r j) = r by unfold k at ha; split_ifs at * <;> omega]
    obtain ⟨U, hu, ux, uy, uv, uz⟩ := row b T ht (fun w => tv w b le_rfl)
      (fun w a => tz w a b le_rfl) k (by unfold k; split <;> omega) hh
    refine ⟨U, hu, ?_, ?_, ?_, ?_⟩
    · intro w a
      rw [ux, tx]
      by_cases h : r < j
      · simp [k, h, a.isLt, b]
      · simp [k, h, b, min_eq_right (le_of_not_gt h),
          min_eq_right (show j ≤ r+1 by omega)]
        split <;> rfl
    · intro w c hj hc
      by_cases e : c = b
      · subst c
        have h : ¬ r < j := Nat.not_lt.mpr hj
        simpa [k, h] using uy w
      rw [uv w c e, ty w c hj (by have hn : c.val ≠ r := fun h => e (Fin.ext h); omega)]
    · intro w c hc
      rw [uv w c (by intro e; subst c; simp [b] at hc), tv w c (by omega)]
    · intro w a c hc
      rw [uz w a c (.inl (by intro e; subst c; simp [b] at hc)), tz w a c (by omega)]

def pick (i j d : ℕ) : Fin d ⊕ Fin d → Slot (i+d) (j+d)
  | .inl a => X ⟨i+a.val, by omega⟩
  | .inr b => Y ⟨j+b.val, by omega⟩

lemma marginal (i j d : ℕ) :
    (rectangleLaw (i+d) (j+d)).map (fun w => w ∘ pick i j d) =
      Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb) := by
  have inj : Function.Injective (pick i j d) := by
    rintro (a|a) (b|b) <;> simp [pick, X, Y, Fin.ext_iff]
  have h : iIndepFun (fun s (w : Weights (i+d) (j+d)) => w s) (Measure.pi siteLaw) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun _ => (measurable_of_countable _).aemeasurable)).mp (h.precomp inj)
  refine he.trans ?_
  congr 1
  funext s
  exact (measurePreserving_eval siteLaw (pick i j d s)).map_eq.trans (by cases s <;> rfl)

lemma telescope (d : ℕ) (f : Fin d → ℤ) (g : ℕ → ℤ)
    (h : ∀ a : Fin d, f a = g (a.val+1) - g a.val) :
    ∑ a, f a = g d - g 0 := by
  rw [← Finset.sum_range_sub g, ← Fin.sum_univ_eq_sum_range (fun x => g (x+1) - g x)]
  exact Finset.sum_congr rfl fun a _ => h a

end OMA.Aux_mo_210138

open OMA.S_mo_210138 OMA.Aux_mo_210138 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_210138.main := by
  intro i j d
  obtain ⟨T, ht, tx, ty, _, _⟩ := sweep (m := i+d) (n := j+d) i j (by omega) (j+d) le_rfl
  have he (w : Weights (i+d) (j+d)) :
      signedSum d (T w ∘ pick i j d) = G w (i+d) j - G w i (j+d) := by
    unfold signedSum
    rw [telescope d _ (fun x => G w (i+x) j) ?_,
        telescope d _ (fun y => G w i (j+y)) ?_]
    · simp only [Nat.add_zero]
      ring
    · intro a
      exact ty w ⟨j+a.val, by omega⟩ (by simp) (by simp)
    · intro a
      simpa [pick, Nat.add_assoc, min_eq_right (show j ≤ j+d by omega)] using
        tx w ⟨i+a.val, by omega⟩
  unfold Good at ht
  rw [differenceLaw, ← marginal, Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _)]
  conv_rhs => rw [← ht.map_eq, Measure.map_map (measurable_of_countable _) ht.measurable]
  exact congrArg (fun f => (rectangleLaw (i+d) (j+d)).map f) (funext fun w => (he w).symm)
