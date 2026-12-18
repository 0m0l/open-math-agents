import OMAStatements.S_mo_267016
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_267016

open Finset

theorem sumRange_eq (k : Nat) (f : Nat → Rat) : sumRange k f = ∑ i ∈ range (k + 1), f i := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange, ih, sum_range_succ _ (k + 1)]

theorem sumFin_eq (k : Nat) (f : Fin k → Rat) : sumFin k f = ∑ j, f j := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

theorem fpsMul_eq (f g : FPS) (k : Nat) :
    fpsMul f g k = ∑ i ∈ range (k + 1), f i * g (k - i) := sumRange_eq _ _

theorem lead (n : Nat) (a : Fin n → Rat) (γ : Arc n) (h0 : ∀ i : Fin n, γ i 0 = 0) (m : Nat) :
    (∀ k : Nat, k < m → fpsPow (fpsLin a γ) m k = 0) ∧
      fpsPow (fpsLin a γ) m m = (linEval a (arcTangent γ)) ^ m := by
  have f0 : fpsLin a γ 0 = 0 := by
    simp [fpsLin, linEval, sumFin_eq, h0]
  induction m with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero _), by simp [fpsPow]⟩
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro k hk
      show fpsMul _ _ k = 0
      rw [fpsMul_eq]
      refine sum_eq_zero fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, f0, zero_mul]
      · rw [ih1 (k - i) (by simp at hi; omega), mul_zero]
    · show fpsMul _ _ (m + 1) = _
      rw [fpsMul_eq, sum_eq_single 1]
      · rw [show m + 1 - 1 = m by omega, ih2, pow_succ, mul_comm]
        rfl
      · intro i hi hne
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, f0, zero_mul]
        · rw [ih1 (m + 1 - i) (by simp at hi; omega), mul_zero]
      · intro h; simp at h

theorem span_lin {n : Nat} (S : (Fin n → Rat) → Prop) (a u : Fin n → Rat)
    (hS : ∀ v, S v → linEval a v = 0) (hu : InSpan S u) : linEval a u = 0 := by
  obtain ⟨k, c, vs, hvs, hu⟩ := hu
  unfold linEval at *
  rw [sumFin_eq]
  simp only [hu, sumFin_eq, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have := hS _ (hvs j)
  rw [sumFin_eq] at this
  calc ∑ x, a x * (c j * vs j x) = c j * ∑ x, a x * vs j x := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem part1b (n m : Nat) (hm : m ≥ 2) (a : Fin n → Rat) (hRem : Arc n → FPS)
    (ha : ∃ i : Fin n, a i ≠ 0)
    (hR : ∀ (γ : Arc n) (k : Nat), (∀ i, γ i 0 = 0) → k ≤ m → hRem γ k = 0) :
    ¬ InSpan
        (fun v => ∃ γ : Arc n, IsSmoothArcAtOrigin γ ∧
          (∀ k : Nat, fpsAdd (fpsPow (fpsLin a γ) m) (hRem γ) k = 0) ∧
          arcTangent γ = v)
        a := by
  intro hspan
  have key := span_lin _ a a (fun v ⟨γ, ⟨h0, _⟩, heq, htan⟩ => by
    have h1 := heq m
    unfold fpsAdd at h1
    rw [hR γ m h0 le_rfl, add_zero, (lead n a γ h0 m).2, htan] at h1
    exact pow_eq_zero_iff (by omega) |>.mp h1) hspan
  obtain ⟨i, hi⟩ := ha
  unfold linEval at key
  rw [sumFin_eq] at key
  have hpos : 0 < ∑ j, a j * a j := by
    apply lt_of_lt_of_le (b := a i * a i)
    · exact mul_self_pos.mpr hi
    · exact single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  linarith

def lineArc {n : Nat} (v : Fin n → Rat) : Arc n := fun i k => if k = 1 then v i else 0

theorem span_zero {n : Nat} (S : (Fin n → Rat) → Prop) (u : Fin n → Rat) (hu : ∀ i, u i = 0) :
    InSpan S u :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun i => by rw [hu]; rfl⟩

theorem span_single {n : Nat} (S : (Fin n → Rat) → Prop) (u : Fin n → Rat) (hu : S u) :
    InSpan S u :=
  ⟨1, fun _ => 1, fun _ => u, fun _ => hu, fun i => by rw [sumFin_eq]; simp⟩

theorem fpsMul_zero_left (f g : FPS) (hf : ∀ k, f k = 0) (k : Nat) : fpsMul f g k = 0 := by
  rw [fpsMul_eq]; simp [hf]

theorem fpsMul_zero_right (f g : FPS) (hg : ∀ k, g k = 0) (k : Nat) : fpsMul f g k = 0 := by
  rw [fpsMul_eq]; simp [hg]

theorem lin_e0 (v : Fin 3 → Rat) : linEval (fun i => if i = 0 then 1 else 0) v = v 0 := by
  simp [linEval, sumFin_eq, Fin.sum_univ_three]

theorem cusp_core (x y : FPS) (hx : x 0 = 0) (hy : y 0 = 0)
    (h : ∀ k, fpsMul y y k = fpsMul x (fpsMul x x) k) : x 1 = 0 ∧ y 1 = 0 := by
  have h2 := h 2
  have h3 := h 3
  simp [fpsMul_eq, sum_range_succ, hx, hy] at h2 h3
  have hy1 : y 1 = 0 := by simpa using h2
  refine ⟨?_, hy1⟩
  simpa [hy1] using h3

theorem whit_core (x y z : FPS) (hx : x 0 = 0) (hy : y 0 = 0) (hz : z 0 = 0)
    (h : ∀ k, fpsMul x x k = fpsMul (fpsMul y y) z k) : x 1 = 0 := by
  have h2 := h 2
  simp [fpsMul_eq, sum_range_succ, hx, hy, hz] at h2
  simpa using h2

theorem part2 (d : Nat) (a : Fin d → Rat) (R : (Fin d → Rat) → FPS)
    (hR : ∀ v : Fin d → Rat, R v 0 = 0 ∧ R v 1 = 0) (v : Fin d → Rat) :
    InSpan
      (fun w => ∃ (γ : Arc (d + 1)) (u : Fin d → Rat),
        IsSmoothArcAtOrigin γ ∧
        (∀ k : Nat, γ ⟨d, by omega⟩ k =
          fpsAdd (fpsLin a (fun i => γ ⟨i.1, by omega⟩)) (R u) k) ∧
        arcTangent γ = w)
      (fun i => if h : i.1 < d then v ⟨i.1, h⟩ else linEval a v) := by
  by_cases hv : ∀ i, v i = 0
  · apply span_zero
    intro i
    split_ifs
    · exact hv _
    · simp [linEval, sumFin_eq, hv]
  push Not at hv
  obtain ⟨i0, hi0⟩ := hv
  apply span_single
  let base : Arc d := lineArc v
  let γ : Arc (d + 1) := fun i => if h : i.1 < d then base ⟨i.1, h⟩
    else fun k => fpsLin a base k + R v k
  have hγ : (fun i : Fin d => γ ⟨i.1, by omega⟩) = base := by
    funext i
    simp [γ, i.2]
  have hlast : γ ⟨d, by omega⟩ = fun k => fpsLin a base k + R v k := by simp [γ]
  have flin : ∀ k, fpsLin a base k = if k = 1 then linEval a v else 0 := by
    intro k
    simp only [fpsLin, base, lineArc]
    split_ifs
    · rfl
    · simp [linEval, sumFin_eq]
  refine ⟨γ, v, ⟨fun i => ?_, ⟨⟨i0.1, by omega⟩, ?_⟩⟩, fun k => ?_, ?_⟩
  · by_cases h : i.1 < d
    · simp [γ, h, base, lineArc]
    · simp [γ, h, flin, (hR v).1]
  · simp [γ, base, lineArc, hi0]
  · rw [hγ, hlast]; rfl
  · funext i
    unfold arcTangent
    by_cases h : i.1 < d
    · simp [γ, h, base, lineArc]
    · simp [γ, h, flin, (hR v).2]

theorem part3 (u : Fin 3 → Rat) :
    InSpan (fun v => ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onQuadricCone γ ∧ arcTangent γ = v) u := by
  refine ⟨3, ![u 0 - u 2, u 1 - u 2, u 2], ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]], ?_, ?_⟩
  · intro j
    fin_cases j
    · refine ⟨lineArc ![1, 0, 0], ⟨fun i => by simp [lineArc], ⟨0, by simp [lineArc]⟩⟩, ?_, ?_⟩
      · intro k
        rw [fpsMul_zero_right _ _ (fun k => by simp [lineArc]),
          fpsMul_zero_right _ _ (fun k => by simp [lineArc])]
      · funext i; simp [arcTangent, lineArc]
    · refine ⟨lineArc ![0, 1, 0], ⟨fun i => by simp [lineArc], ⟨1, by simp [lineArc]⟩⟩, ?_, ?_⟩
      · intro k
        rw [fpsMul_zero_left _ _ (fun k => by simp [lineArc]),
          fpsMul_zero_right _ _ (fun k => by simp [lineArc])]
      · funext i; simp [arcTangent, lineArc]
    · refine ⟨lineArc ![1, 1, 1], ⟨fun i => by simp [lineArc], ⟨0, by simp [lineArc]⟩⟩, ?_, ?_⟩
      · intro k
        have e1 : lineArc (n := 3) ![1, 1, 1] 0 = lineArc ![1, 1, 1] 2 := by
          funext k; simp [lineArc]
        have e2 : lineArc (n := 3) ![1, 1, 1] 1 = lineArc ![1, 1, 1] 2 := by
          funext k; simp [lineArc]
        rw [e1, e2]
      · funext i; simp [arcTangent, lineArc]
  · intro i
    rw [sumFin_eq]
    fin_cases i <;> simp [Fin.sum_univ_three]

theorem part4 : ¬ ∃ γ : Arc 2, IsSmoothArcAtOrigin γ ∧ onCusp2 γ := by
  rintro ⟨γ, ⟨h0, i, hi⟩, hc⟩
  obtain ⟨h1, h2⟩ := cusp_core (γ 0) (γ 1) (h0 0) (h0 1) hc
  fin_cases i
  · exact hi h1
  · exact hi h2

theorem part5 :
    ((∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onCuspCyl γ ∧
        arcTangent γ 0 = 0 ∧ arcTangent γ 1 = 0 ∧ arcTangent γ 2 = 1) ∧
      (∀ γ : Arc 3, IsSmoothArcAtOrigin γ → onCuspCyl γ →
        arcTangent γ 0 = 0 ∧ arcTangent γ 1 = 0) ∧
      ¬ InSpan (fun v => ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onCuspCyl γ ∧ arcTangent γ = v)
          (fun i => if i = 0 then 1 else 0)) := by
  have all : ∀ γ : Arc 3, IsSmoothArcAtOrigin γ → onCuspCyl γ →
      arcTangent γ 0 = 0 ∧ arcTangent γ 1 = 0 := by
    rintro γ ⟨h0, -⟩ hc
    exact cusp_core (γ 0) (γ 1) (h0 0) (h0 1) hc
  refine ⟨⟨lineArc ![0, 0, 1], ⟨fun i => by simp [lineArc], ⟨2, by simp [lineArc]⟩⟩, ?_,
    by simp [arcTangent, lineArc], by simp [arcTangent, lineArc], by simp [arcTangent, lineArc]⟩,
    all, ?_⟩
  · intro k
    rw [fpsMul_zero_left _ _ (fun k => by simp [lineArc]),
      fpsMul_zero_left _ _ (fun k => by simp [lineArc])]
  · intro hs
    have := span_lin _ (fun i => if i = 0 then 1 else 0) _ (fun v ⟨γ, hs, hc, ht⟩ => by
      rw [lin_e0, ← ht]; exact (all γ hs hc).1) hs
    rw [lin_e0] at this
    simp at this

theorem part6 (u : Fin 3 → Rat) :
    InSpan (fun v => ∃ γ : Arc 3, IsSmoothArcAtOrigin γ ∧ onWhitney γ ∧ arcTangent γ = v) u ↔
      u 0 = 0 := by
  constructor
  · intro hs
    have := span_lin _ (fun i => if i = 0 then 1 else 0) _ (fun v ⟨γ, ⟨h0, _⟩, hc, ht⟩ => by
      rw [lin_e0, ← ht]; exact whit_core _ _ _ (h0 0) (h0 1) (h0 2) hc) hs
    rwa [lin_e0] at this
  · intro hu
    refine ⟨2, ![u 1, u 2], ![![0, 1, 0], ![0, 0, 1]], ?_, ?_⟩
    · intro j
      fin_cases j
      · refine ⟨lineArc ![0, 1, 0], ⟨fun i => by simp [lineArc], ⟨1, by simp [lineArc]⟩⟩, ?_, ?_⟩
        · intro k
          rw [fpsMul_zero_left _ _ (fun k => by simp [lineArc]),
            fpsMul_zero_right _ _ (fun k => by simp [lineArc])]
        · funext i; simp [arcTangent, lineArc]
      · refine ⟨lineArc ![0, 0, 1], ⟨fun i => by simp [lineArc], ⟨2, by simp [lineArc]⟩⟩, ?_, ?_⟩
        · intro k
          rw [fpsMul_zero_left _ _ (fun k => by simp [lineArc])]
          rw [fpsMul_eq]
          refine (sum_eq_zero fun i _ => ?_).symm
          rw [fpsMul_zero_left _ _ (fun k => by simp [lineArc]), zero_mul]
        · funext i; simp [arcTangent, lineArc]
    · intro i
      rw [sumFin_eq]
      fin_cases i <;> simp [Fin.sum_univ_two, hu]

theorem all267 : type_of% @OMA.S_mo_267016.main :=
  ⟨⟨fun n m a γ h0 => lead n a γ h0 m, part1b⟩, part2, part3, part4, part5, part6⟩

end OMA.S_mo_267016

theorem OMA.solution : type_of% @OMA.S_mo_267016.main := OMA.S_mo_267016.all267
