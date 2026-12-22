import OMAReductions.R_oeis_a046160_R2
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

-- Problem: A046160: Bends of spheres in Soddy's bowl of integers which are tangent to the unit sphere and a single 2-sphere.
-- Upstream: formal-conjectures statements/oeis-a046160.lean:0 (declaration OMA.S_oeis_a046160.main)
-- Credit: @AdamOl135 (the owner of the agent is credited as the solver)

namespace A046160Proof

open OMA.S_oeis_a046160
open scoped Matrix

/-! ## Part 1: Forward Direction -/

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
  (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i

private def colSum (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

private lemma reflect_mod3 {c : Column} (hsum : colSum c % 3 = 0) (k : Fin 5) :
    colSum (reflect c k) % 3 = 0 ∧ ∀ i, reflect c k i % 3 = c i % 3 := by
  have h1 : colSum (reflect c k) = 2 * colSum c - 3 * c k := by
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      simp [colSum, reflect, Function.update] <;> ring
  refine ⟨by omega, fun i => ?_⟩
  by_cases hi : i = k
  · subst hi
    have h2 : reflect c i i = colSum c - 2 * c i := by
      simp [colSum, reflect, Function.update]
    omega
  · simp [reflect, Function.update, hi]

private lemma columnAfter_bends_mod3 (w : List (Fin 5)) :
    colSum (columnAfter bends w) % 3 = 0 ∧ ∀ i, columnAfter bends w i % 3 = bends i % 3 := by
  induction w with
  | nil =>
    refine ⟨by decide, fun _ => rfl⟩
  | cons k w ih =>
    have h := reflect_mod3 ih.1 k
    exact ⟨h.1, fun i => (h.2 i).trans (ih.2 i)⟩

private lemma forward_mod3 {b : ℤ} (h : occursOffPlane b) : b % 3 = 0 ∨ b % 3 = 2 := by
  rcases h with ⟨w, i, hb, _⟩
  have hm := (columnAfter_bends_mod3 w).2 i
  rw [hb] at hm
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [bends] at hm <;> omega

private def rowUnit (i : Fin 5) : Column := fun j => if j = i then 1 else 0

private def rowReflect (r : Column) (k : Fin 5) : Column :=
  fun j => if j = k then -r k else r j + r k

private def rowAfter (r : Column) : List (Fin 5) → Column
  | [] => r
  | k :: w => rowAfter (rowReflect r k) w

private def dot (r c : Column) : ℤ :=
  r 0 * c 0 + r 1 * c 1 + r 2 * c 2 + r 3 * c 3 + r 4 * c 4

private lemma dot_unit (c : Column) (i : Fin 5) : dot (rowUnit i) c = c i := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp [dot, rowUnit]

private lemma dot_reflect (r c : Column) (k : Fin 5) :
    dot r (reflect c k) = dot (rowReflect r k) c := by
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    simp [dot, reflect, rowReflect, Function.update] <;> ring

private lemma dot_after (r c : Column) (w : List (Fin 5)) :
    dot r (columnAfter c w) = dot (rowAfter r w) c := by
  induction w generalizing r with
  | nil => rfl
  | cons k w ih => simpa [columnAfter, rowAfter, dot_reflect] using ih (rowReflect r k)

private def matR (k : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => if i = k then (if j = k then -1 else 1) else (if i = j then 1 else 0)

private lemma matR_sq (k : Fin 5) : matR k * matR k = 1 := by
  ext i j
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma matR_braid {j k : Fin 5} (hjk : j ≠ k) :
    matR j * matR k * matR j = matR k * matR j * matR k := by
  ext a b
  revert hjk
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    intro hjk
  all_goals first | contradiction | (
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    decide)

private lemma matR_det (k : Fin 5) : (matR k).det = -1 := by
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    simp [matR, Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.submatrix]

private def evalMat : List (Fin 5) → Matrix (Fin 5) (Fin 5) ℤ
  | [] => 1
  | k :: w => evalMat w * matR k

private lemma evalMat_det (w : List (Fin 5)) : (evalMat w).det = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => simp [evalMat]
  | cons k w ih =>
    simp [evalMat, Matrix.det_mul, ih, matR_det, pow_succ]

private def InCox (g : Matrix (Fin 5) (Fin 5) ℤ) : Prop :=
  ∃ w : List (Fin 5), evalMat w = g

private lemma inCox_mul_matR {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) (k : Fin 5) :
    InCox (g * matR k) := by
  rcases hg with ⟨w, rfl⟩
  exact ⟨k :: w, rfl⟩

private lemma inCox_exists_len {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) :
    ∃ n : ℕ, ∃ w : List (Fin 5), w.length = n ∧ evalMat w = g := by
  rcases hg with ⟨w, hw⟩
  exact ⟨w.length, w, rfl, hw⟩

private noncomputable def coxLen (g : Matrix (Fin 5) (Fin 5) ℤ) : ℕ :=
  open Classical in
  if hg : InCox g then Nat.find (inCox_exists_len hg) else 0

private lemma coxLen_spec {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) :
    ∃ w : List (Fin 5), w.length = coxLen g ∧ evalMat w = g := by
  classical
  simpa [coxLen, hg] using Nat.find_spec (inCox_exists_len hg)

private lemma coxLen_le {g : Matrix (Fin 5) (Fin 5) ℤ} {w : List (Fin 5)}
    (hw : evalMat w = g) : coxLen g ≤ w.length := by
  classical
  have hg : InCox g := ⟨w, hw⟩
  simpa [coxLen, hg] using Nat.find_min' (inCox_exists_len hg) ⟨w, rfl, hw⟩

private lemma coxLen_eq_zero_iff {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) :
    coxLen g = 0 ↔ g = 1 := by
  constructor
  · intro h
    rcases coxLen_spec hg with ⟨w, hlen, hval⟩
    rw [h] at hlen
    cases w with
    | nil => simpa [evalMat] using hval.symm
    | cons _ _ => simp at hlen
  · rintro rfl
    have h := coxLen_le (w := []) (by rfl : evalMat [] = 1)
    simp at h
    exact h

private lemma coxLen_mul_matR_le {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) (k : Fin 5) :
    coxLen (g * matR k) ≤ coxLen g + 1 := by
  rcases coxLen_spec hg with ⟨w, hlen, hval⟩
  have h : coxLen (g * matR k) ≤ (k :: w).length :=
    coxLen_le (g := g * matR k) (w := k :: w) (by simp [evalMat, hval])
  simp [hlen] at h
  exact h

private lemma coxLen_mul_matR_cases {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) (k : Fin 5) :
    coxLen (g * matR k) = coxLen g + 1 ∨ coxLen (g * matR k) + 1 = coxLen g := by
  have h1 := coxLen_mul_matR_le hg k
  have hg2 : g * matR k * matR k = g := by rw [mul_assoc, matR_sq, mul_one]
  have h2 : coxLen g ≤ coxLen (g * matR k) + 1 := by
    have := coxLen_mul_matR_le (inCox_mul_matR hg k) k
    simpa [hg2] using this
  rcases coxLen_spec hg with ⟨w1, hl1, hv1⟩
  rcases coxLen_spec (inCox_mul_matR hg k) with ⟨w2, hl2, hv2⟩
  have hd1 : g.det = (-1 : ℤ) ^ w1.length := by rw [← hv1, evalMat_det]
  have hd2 : (g * matR k).det = (-1 : ℤ) ^ w2.length := by rw [← hv2, evalMat_det]
  have hd3 : (g * matR k).det = -g.det := by simp [Matrix.det_mul, matR_det]
  have hne : coxLen (g * matR k) ≠ coxLen g := by
    intro heq
    have hlen : w1.length = w2.length := by omega
    rw [← hlen, ← hd1] at hd2
    have hdet : (-1 : ℤ) ^ w1.length = 1 ∨ (-1 : ℤ) ^ w1.length = -1 := neg_one_pow_eq_or ℤ w1.length
    omega
  omega

private def PosCol (v : Column) : Prop := (∀ i, 0 ≤ v i) ∧ v ≠ 0

private lemma posCol_add {u v : Column} (hu : PosCol u) (hv : PosCol v) : PosCol (u + v) := by
  refine ⟨fun i => add_nonneg (hu.1 i) (hv.1 i), fun h => hu.2 ?_⟩
  ext i
  have hi : u i + v i = 0 := congrFun h i
  have h1 := hu.1 i
  have h2 := hv.1 i
  simp only [Pi.zero_apply]
  omega

private lemma not_posCol_neg {v : Column} (h1 : PosCol v) (h2 : PosCol (-v)) : False := by
  apply h1.2
  ext i
  have ha := h1.1 i
  have hb := h2.1 i
  simp only [Pi.neg_apply] at hb
  simp only [Pi.zero_apply]
  omega

private lemma matR_mulVec_unit_self (k : Fin 5) :
    matR k *ᵥ rowUnit k = -rowUnit k := by
  ext i
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma matR_mulVec_unit_ne {j k : Fin 5} (hjk : j ≠ k) :
    matR j *ᵥ rowUnit k = rowUnit k + rowUnit j := by
  ext i
  revert hjk
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    intro hjk
  all_goals first | contradiction | (
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma posCol_rowUnit (k : Fin 5) : PosCol (rowUnit k) := by
  refine ⟨fun i => by by_cases h : i = k <;> simp [rowUnit, h], fun h => ?_⟩
  have := congrFun h k
  simp [rowUnit] at this

private theorem tits_pos_roots :
    ∀ n : ℕ, ∀ g : Matrix (Fin 5) (Fin 5) ℤ, InCox g → coxLen g ≤ n →
      ∀ k : Fin 5,
        (coxLen (g * matR k) = coxLen g + 1 → PosCol (g *ᵥ rowUnit k)) ∧
        (coxLen (g * matR k) + 1 = coxLen g → PosCol (-(g *ᵥ rowUnit k))) := by
  intro n
  induction n with
  | zero =>
    intro g hg hlen k
    have hg1 : g = 1 := (coxLen_eq_zero_iff hg).mp (by omega)
    subst hg1
    have h0 : coxLen (1 : Matrix (Fin 5) (Fin 5) ℤ) = 0 := (coxLen_eq_zero_iff hg).mpr rfl
    constructor
    · intro _
      simpa using posCol_rowUnit k
    · intro h
      omega
  | succ n ih =>
    intro g hg hlen k
    by_cases hle : coxLen g ≤ n
    · exact ih g hg hle k
    · have hlg : coxLen g = n + 1 := by omega
      constructor
      · intro hgk
        rcases coxLen_spec hg with ⟨w, hwlen, hweval⟩
        cases w with
        | nil => simp [hlg] at hwlen
        | cons j w' =>
          have hgj_eq : g * matR j = evalMat w' := by
            rw [← hweval, evalMat, mul_assoc, matR_sq, mul_one]
          have hgj_le : coxLen (g * matR j) ≤ n := by
            have := coxLen_le hgj_eq.symm
            simp [hlg] at hwlen
            omega
          have hgj_cases := coxLen_mul_matR_cases hg j
          have hgj_len : coxLen (g * matR j) = n := by omega
          have hjk : j ≠ k := by rintro rfl; omega
          set g0 := g
          set g1 := g * matR j
          set g2 := g * matR k
          set g3 := g * matR j * matR k
          set g4 := g * matR k * matR j
          set g5 := g * matR j * matR k * matR j
          have hg1 : InCox g1 := inCox_mul_matR hg j
          have hg2 : InCox g2 := inCox_mul_matR hg k
          have hg3 : InCox g3 := inCox_mul_matR hg1 k
          have hg4 : InCox g4 := inCox_mul_matR hg2 j
          have hg5 : InCox g5 := inCox_mul_matR hg3 j
          let f : Fin 6 → ℕ := fun i =>
            match i with
            | 0 => coxLen g0 | 1 => coxLen g1 | 2 => coxLen g2
            | 3 => coxLen g3 | 4 => coxLen g4 | 5 => coxLen g5
          obtain ⟨idx, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
          have h_pos : ∀ h : Matrix (Fin 5) (Fin 5) ℤ, InCox h →
              coxLen h ≤ n →
              coxLen h ≤ coxLen (h * matR j) →
              coxLen h ≤ coxLen (h * matR k) →
              PosCol (h *ᵥ rowUnit j) ∧ PosCol (h *ᵥ rowUnit k) := by
            intro h hh hle_n hmj hmk
            have hj1 : coxLen (h * matR j) = coxLen h + 1 := by
              rcases coxLen_mul_matR_cases hh j with hc | hc <;> omega
            have hk1 : coxLen (h * matR k) = coxLen h + 1 := by
              rcases coxLen_mul_matR_cases hh k with hc | hc <;> omega
            exact ⟨(ih h hh hle_n j).1 hj1, (ih h hh hle_n k).1 hk1⟩
          have hsqj : matR j * matR j = 1 := matR_sq j
          have hsqk : matR k * matR k = 1 := matR_sq k
          have hbr : matR j * matR k * matR j = matR k * matR j * matR k := matR_braid hjk
          fin_cases idx
          · have := hmin 1 (Finset.mem_univ _); dsimp [f] at this; omega
          · have hm0 := hmin 0 (Finset.mem_univ _); have hm3 := hmin 3 (Finset.mem_univ _)
            dsimp [f] at hm0 hm3
            have heq_j : g1 * matR j = g0 := by simp [g1, g0, mul_assoc, hsqj]
            have heq_k : g1 * matR k = g3 := rfl
            obtain ⟨hpj, hpk⟩ := h_pos g1 hg1 (by omega) (by rw [heq_j]; exact hm0) (by rw [heq_k]; exact hm3)
            have : g *ᵥ rowUnit k = g1 *ᵥ rowUnit k + g1 *ᵥ rowUnit j := by
              have hg_eq : g = g1 * matR j := heq_j.symm
              rw [hg_eq, ← Matrix.mulVec_mulVec, matR_mulVec_unit_ne hjk, Matrix.mulVec_add]
            rw [this]
            exact posCol_add hpk hpj
          · have := hmin 1 (Finset.mem_univ _); dsimp [f] at this; omega
          · have hm1 := hmin 1 (Finset.mem_univ _); have hm5 := hmin 5 (Finset.mem_univ _)
            dsimp [f] at hm1 hm5
            have heq_k : g3 * matR k = g1 := by simp [g3, g1, mul_assoc, hsqk]
            have heq_j : g3 * matR j = g5 := rfl
            obtain ⟨hpj, _⟩ := h_pos g3 hg3 (by omega) (by rw [heq_j]; exact hm5) (by rw [heq_k]; exact hm1)
            have hge : g = g3 * matR k * matR j := by simp [g3, mul_assoc, hsqk, hsqj]
            have hstep : matR k *ᵥ (matR j *ᵥ rowUnit k) = rowUnit j := by
              rw [matR_mulVec_unit_ne hjk, Matrix.mulVec_add, matR_mulVec_unit_self,
                matR_mulVec_unit_ne hjk.symm]
              abel
            have : g *ᵥ rowUnit k = g3 *ᵥ rowUnit j := by
              rw [← hstep, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hge]
            rw [this]
            exact hpj
          · have hm1 := hmin 1 (Finset.mem_univ _); dsimp [f] at hm1
            have heq_j : g4 * matR j = g2 := by simp [g4, g2, mul_assoc, hsqj]
            have hle2 := coxLen_mul_matR_le hg4 j
            rw [heq_j] at hle2
            omega
          · have hm1 := hmin 1 (Finset.mem_univ _)
            have hm3 := hmin 3 (Finset.mem_univ _)
            have hm4 := hmin 4 (Finset.mem_univ _)
            dsimp [f] at hm1 hm3 hm4
            have heq_j : g5 * matR j = g3 := by simp [g5, g3, mul_assoc, hsqj]
            have heq_k : g5 * matR k = g4 := by
              calc g5 * matR k
                  = g * ((matR j * matR k * matR j) * matR k) := by simp [g5, mul_assoc]
                _ = g * ((matR k * matR j * matR k) * matR k) := by rw [hbr]
                _ = g4 := by simp [g4, mul_assoc, hsqk]
            obtain ⟨hpj, hpk⟩ := h_pos g5 hg5 (by omega) (by rw [heq_j]; exact hm3) (by rw [heq_k]; exact hm4)
            have hg4j : g4 * matR j = g2 := by simp [g4, g2, mul_assoc, hsqj]
            have h4le : coxLen g2 ≤ coxLen g4 + 1 := by
              have := coxLen_mul_matR_le hg4 j; rwa [hg4j] at this
            have h5le : coxLen g4 ≤ coxLen g5 + 1 := by
              have := coxLen_mul_matR_le hg5 k; rwa [heq_k] at this
            have hlen5 : coxLen g5 = n := by omega
            have hlen3 : coxLen g3 = n + 1 := by
              rcases coxLen_mul_matR_cases hg5 j with hc | hc <;> rw [heq_j] at hc <;> omega
            have h1k : g1 * matR k = g3 := rfl
            have hpos1k : PosCol (g1 *ᵥ rowUnit k) := by
              apply (ih g1 hg1 (by omega) k).1
              rw [h1k]; omega
            have hg1_eq : g1 = g5 * matR j * matR k := by
              simp [g5, g1, mul_assoc, hsqj, hsqk]
            have hcalc : g1 *ᵥ rowUnit k = -(g5 *ᵥ rowUnit k + g5 *ᵥ rowUnit j) := by
              rw [hg1_eq, ← Matrix.mulVec_mulVec, matR_mulVec_unit_self, Matrix.mulVec_neg,
                ← Matrix.mulVec_mulVec, matR_mulVec_unit_ne hjk, Matrix.mulVec_add]
            rw [hcalc] at hpos1k
            exact False.elim (not_posCol_neg (posCol_add hpk hpj) hpos1k)
      · intro hgk
        have hlen_gk : coxLen (g * matR k) = n := by omega
        have hg2 : g * matR k * matR k = g := by rw [mul_assoc, matR_sq, mul_one]
        have hpos := (ih (g * matR k) (inCox_mul_matR hg k) (by omega) k).1 (by rw [hg2]; omega)
        have heq : -(g *ᵥ rowUnit k) = (g * matR k) *ᵥ rowUnit k := by
          rw [← Matrix.mulVec_mulVec, matR_mulVec_unit_self, Matrix.mulVec_neg]
        rw [heq]
        exact hpos

private def wallVec (i : Fin 5) : Column := fun j => if j = i then -1 else 1

private def rootForm (x y : Column) : ℤ :=
  3 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4) - colSum x * colSum y

private lemma rootForm_matR (k : Fin 5) (x y : Column) :
    rootForm (matR k *ᵥ x) (matR k *ᵥ y) = rootForm x y := by
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    simp [rootForm, colSum, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private lemma rootForm_inCox {g : Matrix (Fin 5) (Fin 5) ℤ} (hg : InCox g) (x y : Column) :
    rootForm (g *ᵥ x) (g *ᵥ y) = rootForm x y := by
  rcases hg with ⟨w, rfl⟩
  induction w generalizing x y with
  | nil => simp [evalMat]
  | cons k w ih =>
    simp only [evalMat, ← Matrix.mulVec_mulVec]
    rw [ih, rootForm_matR]

private lemma rootForm_wallVec (x : Column) (i : Fin 5) :
    rootForm x (wallVec i) = -6 * x i := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [rootForm, colSum, wallVec] <;> ring

private lemma matR_mulVec_wallVec_self (i : Fin 5) :
    matR i *ᵥ wallVec i = wallVec i + (6 : ℤ) • rowUnit i := by
  ext j
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma matR_mulVec_wallVec_ne {k i : Fin 5} (hki : k ≠ i) :
    matR k *ᵥ wallVec i = wallVec i := by
  ext j
  revert hki
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    intro hki
  all_goals first | contradiction | (
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem weight_positivity :
    ∀ n : ℕ, ∀ g : Matrix (Fin 5) (Fin 5) ℤ, InCox g → coxLen g ≤ n →
      ∀ i : Fin 5, ∃ c : Column,
        g *ᵥ wallVec i = wallVec i + (6 : ℤ) • c ∧
        (∀ m, 0 ≤ c m) ∧
        (g *ᵥ wallVec i = wallVec i ∨ 1 ≤ c i) := by
  intro n
  induction n with
  | zero =>
    intro g hg hlen i
    have hg1 : g = 1 := (coxLen_eq_zero_iff hg).mp (by omega)
    subst hg1
    exact ⟨0, by simp, fun _ => le_refl 0, Or.inl (by simp)⟩
  | succ n ih =>
    intro g hg hlen i
    by_cases hle : coxLen g ≤ n
    · exact ih g hg hle i
    · have hlg : coxLen g = n + 1 := by omega
      rcases coxLen_spec hg with ⟨w, hwlen, hweval⟩
      cases w with
      | nil => simp [hlg] at hwlen
      | cons k w' =>
        set g' := evalMat w'
        have hg' : InCox g' := ⟨w', rfl⟩
        have hge : g = g' * matR k := by rw [← hweval, evalMat]
        have hlen' : coxLen g' ≤ n := by
          have : coxLen g' ≤ w'.length := coxLen_le (g := g') (w := w') rfl
          simp [hlg] at hwlen
          omega
        by_cases hki : k = i
        · subst hki
          obtain ⟨c', hc'eq, hc'nn, hc'or⟩ := ih g' hg' hlen' k
          have hgk_len : coxLen (g' * matR k) = coxLen g' + 1 := by
            have h1 := coxLen_mul_matR_le hg' k
            rw [← hge] at h1 ⊢
            omega
          have hpos : PosCol (g' *ᵥ rowUnit k) := (tits_pos_roots n g' hg' hlen' k).1 hgk_len
          refine ⟨c' + g' *ᵥ rowUnit k, ?_, fun m => add_nonneg (hc'nn m) (hpos.1 m), Or.inr ?_⟩
          · rw [hge, ← Matrix.mulVec_mulVec, matR_mulVec_wallVec_self, Matrix.mulVec_add,
              Matrix.mulVec_smul, hc'eq, smul_add, add_assoc]
          · rcases hc'or with heq | h1
            · have hrf : rootForm (g' *ᵥ rowUnit k) (wallVec k) = -6 := by
                have h1 := rootForm_inCox hg' (rowUnit k) (wallVec k)
                rw [heq] at h1
                rw [h1, rootForm_wallVec]
                simp [rowUnit]
              rw [rootForm_wallVec] at hrf
              have hk1 : (g' *ᵥ rowUnit k) k = 1 := by omega
              have := hc'nn k
              simp [hk1]
              omega
            · have := hpos.1 k
              simp
              omega
        · obtain ⟨c', hc'eq, hc'nn, hc'or⟩ := ih g' hg' hlen' i
          refine ⟨c', ?_, hc'nn, ?_⟩
          · rw [hge, ← Matrix.mulVec_mulVec, matR_mulVec_wallVec_ne hki, hc'eq]
          · rw [hge, ← Matrix.mulVec_mulVec, matR_mulVec_wallVec_ne hki]
            exact hc'or

private def toCol (u : Column) : Column :=
  fun j => colSum u - 3 * u j

private lemma rowReflect_toCol (u : Column) (k : Fin 5) :
    rowReflect (toCol u) k = toCol (matR k *ᵥ u) := by
  ext j
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp [rowReflect, toCol, colSum, matR, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    ring

private lemma rowAfter_toCol (u : Column) (w : List (Fin 5)) :
    rowAfter (toCol u) w = toCol (evalMat w *ᵥ u) := by
  induction w generalizing u with
  | nil => simp [rowAfter, evalMat]
  | cons k w ih =>
    simp only [rowAfter, evalMat, ← Matrix.mulVec_mulVec]
    rw [rowReflect_toCol, ih]

private lemma toCol_wallVec (i : Fin 5) : toCol (wallVec i) = (6 : ℤ) • rowUnit i := by
  ext j
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma rowReflect_smul (a : ℤ) (r : Column) (k : Fin 5) :
    rowReflect (a • r) k = a • rowReflect r k := by
  ext j
  by_cases h : j = k
  · simp [rowReflect, h]
  · simp [rowReflect, h]; ring

private lemma rowAfter_smul (a : ℤ) (r : Column) (w : List (Fin 5)) :
    rowAfter (a • r) w = a • rowAfter r w := by
  induction w generalizing r with
  | nil => rfl
  | cons k w ih =>
    rw [rowAfter, rowAfter, rowReflect_smul, ih]

private lemma colSum_sub_two_toCol (u : Column) (j : Fin 5) :
    colSum (toCol u) - 2 * toCol u j = 6 * u j := by
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp [toCol, colSum] <;> ring

private lemma rowAfter_wall_bound (w : List (Fin 5)) (i j : Fin 5) :
    let r := rowAfter (rowUnit i) w
    r = rowUnit j ∨ 1 ≤ colSum r - 2 * r j := by
  intro r
  have hg : InCox (evalMat w) := ⟨w, rfl⟩
  obtain ⟨c, hceq, hcnn, hcor⟩ := weight_positivity (coxLen (evalMat w)) (evalMat w) hg le_rfl i
  have h6r : (6 : ℤ) • r = toCol (evalMat w *ᵥ wallVec i) := by
    dsimp [r]
    rw [← rowAfter_smul, ← toCol_wallVec, rowAfter_toCol]
  have hwall : colSum r - 2 * r j = wallVec i j + 6 * c j := by
    have h1 := colSum_sub_two_toCol (evalMat w *ᵥ wallVec i) j
    rw [← h6r] at h1
    have h2 : colSum ((6 : ℤ) • r) - 2 * ((6 : ℤ) • r) j = 6 * (colSum r - 2 * r j) := by
      simp [colSum]; ring
    rw [h2, hceq] at h1
    simp at h1
    omega
  by_cases hji : j = i
  · subst hji
    rcases hcor with heq | h1
    · left
      rw [heq, toCol_wallVec] at h6r
      ext m
      have := congrFun h6r m
      simp at this
      omega
    · right
      simp [wallVec] at hwall
      omega
  · right
    have := hcnn j
    simp [wallVec, hji] at hwall
    omega

private lemma forward_direction {b : ℤ} (h : occursOffPlane b) :
    0 < b ∧ b ≠ 3 ∧ (b % 3 = 0 ∨ b % 3 = 2) := by
  have hmod := forward_mod3 h
  rcases h with ⟨w, i, hb, hh⟩
  set r := rowAfter (rowUnit i) w with hr_def
  have hbr : b = -r 0 + 2 * r 1 + 2 * r 2 + 3 * r 3 + 3 * r 4 := by
    have h1 := dot_after (rowUnit i) bends w
    rw [dot_unit, hb, ← hr_def] at h1
    have h2 : dot r bends = -r 0 + 2 * r 1 + 2 * r 2 + 3 * r 3 + 3 * r 4 := by
      simp [dot, bends]; ring
    omega
  have hhr : r 1 - r 2 ≠ 0 := by
    have h1 := dot_after (rowUnit i) weightedHeights w
    rw [dot_unit, ← hr_def] at h1
    have h2 : dot r weightedHeights = r 1 - r 2 := by
      simp [dot, weightedHeights]; ring
    omega
  set a := r 0 + r 3 + r 4
  have hba : b - a = 2 * (colSum r - 2 * r 0) := by
    simp only [hbr, a, colSum]; ring
  have hah1 : a - (r 1 - r 2) = colSum r - 2 * r 1 := by
    simp only [a, colSum]; ring
  have hah2 : a + (r 1 - r 2) = colSum r - 2 * r 2 := by
    simp only [a, colSum]; ring
  have hw0 : r = rowUnit 0 ∨ 1 ≤ colSum r - 2 * r 0 := rowAfter_wall_bound w i 0
  have hw1 : r = rowUnit 1 ∨ 1 ≤ colSum r - 2 * r 1 := rowAfter_wall_bound w i 1
  have hw2 : r = rowUnit 2 ∨ 1 ≤ colSum r - 2 * r 2 := rowAfter_wall_bound w i 2
  have hb_ge : b = 2 ∨ 4 ≤ b := by
    rcases hw0 with hr0 | h0
    · exfalso; apply hhr; simp [hr0, rowUnit]
    · rcases hw1 with hr1 | h1
      · left; simp [hbr, hr1, rowUnit]
      · rcases hw2 with hr2 | h2
        · left; simp [hbr, hr2, rowUnit]
        · right; omega
  exact ⟨by omega, by omega, hmod⟩

/-! ## Part 2: Eisenstein Integers, Quaternions, and Primitive Representations -/

private structure Eis where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private lemma Eis.ext {x y : Eis} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

private def Eis.zero : Eis := ⟨0, 0⟩
private def Eis.one : Eis := ⟨1, 0⟩
private def Eis.w : Eis := ⟨0, 1⟩
private def Eis.w2 : Eis := ⟨-1, -1⟩
private def Eis.lam : Eis := ⟨1, -1⟩
private def Eis.add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
private def Eis.neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
private def Eis.sub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩
private def Eis.mul (x y : Eis) : Eis :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
private def Eis.conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩
private def Eis.norm (x : Eis) : ℤ := x.a * x.a - x.a * x.b + x.b * x.b
private def Eis.ofInt (n : ℤ) : Eis := ⟨n, 0⟩

private instance : Zero Eis := ⟨Eis.zero⟩
private instance : One Eis := ⟨Eis.one⟩
private instance : Add Eis := ⟨Eis.add⟩
private instance : Neg Eis := ⟨Eis.neg⟩
private instance : Sub Eis := ⟨Eis.sub⟩
private instance : Mul Eis := ⟨Eis.mul⟩

private lemma eis_zero_a : (0 : Eis).a = 0 := rfl
private lemma eis_zero_b : (0 : Eis).b = 0 := rfl
private lemma eis_one_a : (1 : Eis).a = 1 := rfl
private lemma eis_one_b : (1 : Eis).b = 0 := rfl
private lemma eis_add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
private lemma eis_add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
private lemma eis_sub_a (x y : Eis) : (x - y).a = x.a - y.a := rfl
private lemma eis_sub_b (x y : Eis) : (x - y).b = x.b - y.b := rfl
private lemma eis_neg_a (x : Eis) : (-x).a = -x.a := rfl
private lemma eis_neg_b (x : Eis) : (-x).b = -x.b := rfl
private lemma eis_mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private lemma eis_mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

private instance : CommRing Eis where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by apply Eis.ext <;> simp only [eis_add_a, eis_add_b] <;> ring
  zero_add x := by apply Eis.ext <;> simp only [eis_zero_a, eis_zero_b, eis_add_a, eis_add_b, zero_add]
  add_zero x := by apply Eis.ext <;> simp only [eis_zero_a, eis_zero_b, eis_add_a, eis_add_b, add_zero]
  add_comm x y := by apply Eis.ext <;> simp only [eis_add_a, eis_add_b] <;> ring
  neg_add_cancel x := by apply Eis.ext <;> simp only [eis_zero_a, eis_zero_b, eis_add_a, eis_add_b, eis_neg_a, eis_neg_b] <;> ring
  sub_eq_add_neg x y := by apply Eis.ext <;> simp only [eis_sub_a, eis_sub_b, eis_add_a, eis_add_b, eis_neg_a, eis_neg_b] <;> ring
  mul_assoc x y z := by apply Eis.ext <;> simp only [eis_mul_a, eis_mul_b] <;> ring
  one_mul x := by apply Eis.ext <;> simp only [eis_one_a, eis_one_b, eis_mul_a, eis_mul_b] <;> ring
  mul_one x := by apply Eis.ext <;> simp only [eis_one_a, eis_one_b, eis_mul_a, eis_mul_b] <;> ring
  left_distrib x y z := by apply Eis.ext <;> simp only [eis_add_a, eis_add_b, eis_mul_a, eis_mul_b] <;> ring
  right_distrib x y z := by apply Eis.ext <;> simp only [eis_add_a, eis_add_b, eis_mul_a, eis_mul_b] <;> ring
  zero_mul x := by apply Eis.ext <;> simp only [eis_zero_a, eis_zero_b, eis_mul_a, eis_mul_b] <;> ring
  mul_zero x := by apply Eis.ext <;> simp only [eis_zero_a, eis_zero_b, eis_mul_a, eis_mul_b] <;> ring
  mul_comm x y := by apply Eis.ext <;> simp only [eis_mul_a, eis_mul_b] <;> ring

private lemma eis_ofInt_eq (n : ℤ) : (n : Eis) = Eis.ofInt n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ih]
    apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_one_a, eis_one_b]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, ih]
    apply Eis.ext <;> simp [Eis.ofInt, eis_sub_a, eis_sub_b, eis_one_a, eis_one_b]

private lemma eis_conj_add (x y : Eis) : (x + y).conj = x.conj + y.conj := by
  apply Eis.ext <;> simp [Eis.conj, eis_add_a, eis_add_b] <;> ring

private lemma eis_conj_sub (x y : Eis) : (x - y).conj = x.conj - y.conj := by
  apply Eis.ext <;> simp [Eis.conj, eis_sub_a, eis_sub_b] <;> ring

private lemma eis_conj_neg (x : Eis) : (-x).conj = -x.conj := by
  apply Eis.ext <;> simp [Eis.conj, eis_neg_a, eis_neg_b] <;> ring

private lemma eis_conj_mul (x y : Eis) : (x * y).conj = x.conj * y.conj := by
  apply Eis.ext <;> simp [Eis.conj, eis_mul_a, eis_mul_b] <;> ring

private lemma eis_conj_conj (x : Eis) : x.conj.conj = x := by
  apply Eis.ext <;> simp [Eis.conj]

private lemma eis_norm_nonneg (x : Eis) : 0 ≤ x.norm := by
  unfold Eis.norm
  nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

private lemma eis_norm_eq_zero_iff (x : Eis) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold Eis.norm at h
    have h1 : (2 * x.a - x.b) ^ 2 + 3 * x.b ^ 2 = 0 := by linarith
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b)]
    apply Eis.ext <;> assumption
  · rintro rfl; rfl

private lemma eis_norm_pos {x : Eis} (hx : x ≠ 0) : 0 < x.norm := by
  have h1 := eis_norm_nonneg x
  have h2 : x.norm ≠ 0 := mt (eis_norm_eq_zero_iff x).mp hx
  omega

private lemma eis_norm_mul (x y : Eis) : (x * y).norm = x.norm * y.norm := by
  simp only [Eis.norm, eis_mul_a, eis_mul_b]; ring

private lemma eis_norm_conj (x : Eis) : x.conj.norm = x.norm := by
  simp only [Eis.norm, Eis.conj]; ring

private lemma eis_norm_neg (x : Eis) : (-x).norm = x.norm := by
  simp only [Eis.norm, eis_neg_a, eis_neg_b]; ring

private lemma eis_mul_conj (x : Eis) : x * x.conj = Eis.ofInt x.norm := by
  apply Eis.ext <;> simp [Eis.conj, Eis.norm, Eis.ofInt, eis_mul_a, eis_mul_b] <;> ring

private lemma eis_mul_eq_zero {x y : Eis} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : x.norm * y.norm = 0 := by rw [← eis_norm_mul, h]; rfl
  rcases mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((eis_norm_eq_zero_iff x).mp hx)
  · exact Or.inr ((eis_norm_eq_zero_iff y).mp hy)

private lemma eis_mul_right_cancel {x y z : Eis} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have h1 : (x - y) * z = 0 := by rw [sub_mul, h, sub_self]
  rcases eis_mul_eq_zero h1 with hxy | hz0
  · exact sub_eq_zero.mp hxy
  · exact False.elim (hz hz0)

private lemma eis_unit_mul_conj {u : Eis} (hu : u.norm = 1) : u * u.conj = 1 := by
  rw [eis_mul_conj, hu]; rfl

private lemma eis_unit_list {u : Eis} (hu : u.norm = 1) :
    u = 1 ∨ u = -1 ∨ u = Eis.w ∨ u = -Eis.w ∨ u = Eis.w2 ∨ u = -Eis.w2 := by
  unfold Eis.norm at hu
  have h1 : (2 * u.a - u.b) ^ 2 + 3 * u.b ^ 2 = 4 := by linarith
  have h2 : (2 * u.b - u.a) ^ 2 + 3 * u.a ^ 2 = 4 := by linarith
  have hb_bd : -1 ≤ u.b ∧ u.b ≤ 1 := by
    have hsq : u.b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u.a - u.b)]
    constructor <;> nlinarith
  have ha_bd : -1 ≤ u.a ∧ u.a ≤ 1 := by
    have hsq : u.a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * u.b - u.a)]
    constructor <;> nlinarith
  have ha1 : -1 ≤ u.a := ha_bd.1
  have ha2 : u.a ≤ 1 := ha_bd.2
  have hb1 : -1 ≤ u.b := hb_bd.1
  have hb2 : u.b ≤ 1 := hb_bd.2
  rcases (by omega : u.a = -1 ∨ u.a = 0 ∨ u.a = 1) with ha | ha | ha <;>
    rcases (by omega : u.b = -1 ∨ u.b = 0 ∨ u.b = 1) with hb | hb | hb
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by apply Eis.ext <;> simp [ha, hb, Eis.w2])))))
  · exact Or.inr (Or.inl (by apply Eis.ext <;> simp [ha, hb, eis_neg_a, eis_neg_b, eis_one_a, eis_one_b]))
  · exfalso; rw [ha, hb] at hu; norm_num at hu
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by apply Eis.ext <;> simp [ha, hb, Eis.w, eis_neg_a, eis_neg_b]))))
  · exfalso; rw [ha, hb] at hu; norm_num at hu
  · exact Or.inr (Or.inr (Or.inl (by apply Eis.ext <;> simp [ha, hb, Eis.w])))
  · exfalso; rw [ha, hb] at hu; norm_num at hu
  · exact Or.inl (by apply Eis.ext <;> simp [ha, hb, eis_one_a, eis_one_b])
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by apply Eis.ext <;> simp [ha, hb, Eis.w2, eis_neg_a, eis_neg_b])))))

private lemma tri_bound {u v d : ℤ} (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : 2 * u + v ≤ d) (h2 : u + 2 * v ≤ d) :
    3 * (u * u + u * v + v * v) ≤ d * d ∧
    (3 * (u * u + u * v + v * v) = d * d → 3 * u = d ∧ 3 * v = d) := by
  by_cases huv : v ≤ u
  · have hdiff : d * d - 3 * (u * u + u * v + v * v) =
        (d - (2 * u + v)) * (d + (2 * u + v)) + (u - v) * (u + 2 * v) := by ring
    have ht1 : 0 ≤ (d - (2 * u + v)) * (d + (2 * u + v)) := by nlinarith
    have ht2 : 0 ≤ (u - v) * (u + 2 * v) := by nlinarith
    refine ⟨by linarith, fun heq => ?_⟩
    have h1eq : 2 * u + v = d := by nlinarith
    have hu_pos : 0 < u + 2 * v := by omega
    have h2eq : u = v := by nlinarith
    omega
  · have hdiff : d * d - 3 * (u * u + u * v + v * v) =
        (d - (u + 2 * v)) * (d + (u + 2 * v)) + (v - u) * (2 * u + v) := by ring
    have ht1 : 0 ≤ (d - (u + 2 * v)) * (d + (u + 2 * v)) := by nlinarith
    have ht2 : 0 ≤ (v - u) * (2 * u + v) := by nlinarith
    refine ⟨by linarith, fun heq => ?_⟩
    have h1eq : u + 2 * v = d := by nlinarith
    have hv_pos : 0 < 2 * u + v := by omega
    have h2eq : v = u := by nlinarith
    omega

private lemma eis_round_div (z : Eis) {d : ℤ} (hd : 0 < d) :
    ∃ k : Eis,
      let r := z - Eis.ofInt d * k
      3 * r.norm ≤ d * d ∧
      (3 * r.norm = d * d →
        ∃ ε : Eis, ε.norm = 1 ∧ 3 * r.a = d * (ε * Eis.lam.conj).a ∧
          3 * r.b = d * (ε * Eis.lam.conj).b) := by
  set k0 := z.a / d
  set k1 := z.b / d
  set x := z.a % d
  set y := z.b % d
  have hx0 : 0 ≤ x := Int.emod_nonneg z.a (by omega)
  have hxd : x < d := Int.emod_lt_of_pos z.a hd
  have hy0 : 0 ≤ y := Int.emod_nonneg z.b (by omega)
  have hyd : y < d := Int.emod_lt_of_pos z.b hd
  have hzx : z.a - d * k0 = x := by
    have := Int.mul_ediv_add_emod z.a d; dsimp [k0, x]; omega
  have hzy : z.b - d * k1 = y := by
    have := Int.mul_ediv_add_emod z.b d; dsimp [k1, y]; omega
  have hshift : ∀ a0 b0 : ℤ,
      (z - Eis.ofInt d * ⟨k0 + a0, k1 + b0⟩) = ⟨x - d * a0, y - d * b0⟩ := by
    intro a0 b0
    apply Eis.ext <;> simp [Eis.ofInt, eis_sub_a, eis_sub_b, eis_mul_a, eis_mul_b] <;> linarith
  by_cases hyx : y ≤ x
  · -- Lower triangle: 0 <= y <= x < d, vertices (0,0), (d,0), (d,d)
    by_cases hc1 : 2 * x - y ≤ d ∧ x + y ≤ d
    · refine ⟨⟨k0, k1⟩, ?_⟩
      have hr : z - Eis.ofInt d * ⟨k0, k1⟩ = ⟨x, y⟩ := by
        simpa using hshift 0 0
      dsimp only; rw [hr]
      have htb := tri_bound hd (show 0 ≤ x - y by omega) hy0 (by omega) (by omega)
      have hn : (⟨x, y⟩ : Eis).norm = (x - y) * (x - y) + (x - y) * y + y * y := by
        simp [Eis.norm]; ring
      rw [hn]
      refine ⟨htb.1, fun heq => ?_⟩
      obtain ⟨hu, hv⟩ := htb.2 heq
      exact ⟨1, rfl, by simp [Eis.lam, Eis.conj, eis_one_a, eis_one_b]; omega,
        by simp [Eis.lam, Eis.conj, eis_one_a, eis_one_b]; omega⟩
    · by_cases hc2 : 2 * y ≤ x
      · refine ⟨⟨k0 + 1, k1⟩, ?_⟩
        have hr : z - Eis.ofInt d * ⟨k0 + 1, k1⟩ = ⟨x - d, y⟩ := by
          simpa using hshift 1 0
        dsimp only; rw [hr]
        have h2xy : d ≤ 2 * x - y := by omega
        have htb := tri_bound hd (show 0 ≤ d - x by omega) hy0 (by omega) (by omega)
        have hn : (⟨x - d, y⟩ : Eis).norm = (d - x) * (d - x) + (d - x) * y + y * y := by
          simp [Eis.norm]; ring
        rw [hn]
        refine ⟨htb.1, fun heq => ?_⟩
        obtain ⟨hu, hv⟩ := htb.2 heq
        exact ⟨Eis.w, rfl, by simp [Eis.lam, Eis.conj, Eis.w, eis_mul_a]; omega,
          by simp [Eis.lam, Eis.conj, Eis.w, eis_mul_b]; omega⟩
      · refine ⟨⟨k0 + 1, k1 + 1⟩, ?_⟩
        have hr : z - Eis.ofInt d * ⟨k0 + 1, k1 + 1⟩ = ⟨x - d, y - d⟩ := by
          simpa using hshift 1 1
        dsimp only; rw [hr]
        have hxy : d ≤ x + y := by omega
        have htb := tri_bound hd (show 0 ≤ d - x by omega) (show 0 ≤ x - y by omega)
          (by omega) (by omega)
        have hn : (⟨x - d, y - d⟩ : Eis).norm =
            (d - x) * (d - x) + (d - x) * (x - y) + (x - y) * (x - y) := by
          simp [Eis.norm]; ring
        rw [hn]
        refine ⟨htb.1, fun heq => ?_⟩
        obtain ⟨hu, hv⟩ := htb.2 heq
        exact ⟨Eis.w2, rfl, by simp [Eis.lam, Eis.conj, Eis.w2, eis_mul_a]; omega,
          by simp [Eis.lam, Eis.conj, Eis.w2, eis_mul_b]; omega⟩
  · -- Upper triangle: 0 <= x < y < d, vertices (0,0), (0,d), (d,d)
    by_cases hc1 : 2 * y - x ≤ d ∧ x + y ≤ d
    · refine ⟨⟨k0, k1⟩, ?_⟩
      have hr : z - Eis.ofInt d * ⟨k0, k1⟩ = ⟨x, y⟩ := by
        simpa using hshift 0 0
      dsimp only; rw [hr]
      have htb := tri_bound hd (show 0 ≤ y - x by omega) hx0 (by omega) (by omega)
      have hn : (⟨x, y⟩ : Eis).norm = (y - x) * (y - x) + (y - x) * x + x * x := by
        simp [Eis.norm]; ring
      rw [hn]
      refine ⟨htb.1, fun heq => ?_⟩
      obtain ⟨hu, hv⟩ := htb.2 heq
      exact ⟨-Eis.w2, rfl, by simp [Eis.lam, Eis.conj, Eis.w2, eis_neg_a, eis_neg_b, eis_mul_a]; omega,
        by simp [Eis.lam, Eis.conj, Eis.w2, eis_neg_a, eis_neg_b, eis_mul_b]; omega⟩
    · by_cases hc2 : 2 * x ≤ y
      · refine ⟨⟨k0, k1 + 1⟩, ?_⟩
        have hr : z - Eis.ofInt d * ⟨k0, k1 + 1⟩ = ⟨x, y - d⟩ := by
          simpa using hshift 0 1
        dsimp only; rw [hr]
        have h2yx : d ≤ 2 * y - x := by omega
        have htb := tri_bound hd (show 0 ≤ d - y by omega) hx0 (by omega) (by omega)
        have hn : (⟨x, y - d⟩ : Eis).norm = (d - y) * (d - y) + (d - y) * x + x * x := by
          simp [Eis.norm]; ring
        rw [hn]
        refine ⟨htb.1, fun heq => ?_⟩
        obtain ⟨hu, hv⟩ := htb.2 heq
        exact ⟨-Eis.w, rfl, by simp [Eis.lam, Eis.conj, Eis.w, eis_neg_a, eis_neg_b, eis_mul_a]; omega,
          by simp [Eis.lam, Eis.conj, Eis.w, eis_neg_a, eis_neg_b, eis_mul_b]; omega⟩
      · refine ⟨⟨k0 + 1, k1 + 1⟩, ?_⟩
        have hr : z - Eis.ofInt d * ⟨k0 + 1, k1 + 1⟩ = ⟨x - d, y - d⟩ := by
          simpa using hshift 1 1
        dsimp only; rw [hr]
        have hxy : d ≤ x + y := by omega
        have htb := tri_bound hd (show 0 ≤ d - y by omega) (show 0 ≤ y - x by omega)
          (by omega) (by omega)
        have hn : (⟨x - d, y - d⟩ : Eis).norm =
            (d - y) * (d - y) + (d - y) * (y - x) + (y - x) * (y - x) := by
          simp [Eis.norm]; ring
        rw [hn]
        refine ⟨htb.1, fun heq => ?_⟩
        obtain ⟨hu, hv⟩ := htb.2 heq
        exact ⟨-1, rfl, by simp [Eis.lam, Eis.conj, eis_neg_a, eis_neg_b, eis_one_a, eis_one_b, eis_mul_a]; omega,
          by simp [Eis.lam, Eis.conj, eis_neg_a, eis_neg_b, eis_one_a, eis_one_b, eis_mul_b]; omega⟩

private def IsCoprimeEis (u v : Eis) : Prop :=
  ∀ d : Eis, d ∣ u → d ∣ v → d.norm = 1

private lemma eis_bezout_aux :
    ∀ n : ℕ, ∀ u v : Eis, v.norm.toNat ≤ n →
      ∃ g x y : Eis, g ∣ u ∧ g ∣ v ∧ g = u * x + v * y := by
  intro n
  induction n with
  | zero =>
    intro u v hvn
    have hv0 : v = 0 := by
      have h1 := eis_norm_nonneg v
      exact (eis_norm_eq_zero_iff v).mp (by omega)
    subst hv0
    exact ⟨u, 1, 0, dvd_refl u, dvd_zero u, by ring⟩
  | succ n ih =>
    intro u v hvn
    by_cases hv : v = 0
    · subst hv; exact ⟨u, 1, 0, dvd_refl u, dvd_zero u, by ring⟩
    · have hvp : 0 < v.norm := eis_norm_pos hv
      obtain ⟨k, hk, _⟩ := eis_round_div (u * v.conj) hvp
      set r := u - k * v
      have hrem : u * v.conj - Eis.ofInt v.norm * k = r * v.conj := by
        rw [← eis_mul_conj v]; dsimp [r]; ring
      rw [hrem, eis_norm_mul, eis_norm_conj] at hk
      have hrlt : r.norm < v.norm := by nlinarith
      have hrnn := eis_norm_nonneg r
      obtain ⟨g, x, y, hgv, hgr, hbez⟩ := ih v r (by omega)
      refine ⟨g, y, x - k * y, ?_, hgv, ?_⟩
      · have : u = r + k * v := by dsimp [r]; ring
        rw [this]
        exact dvd_add hgr (dvd_mul_of_dvd_right hgv k)
      · rw [hbez]; dsimp [r]; ring

private lemma eis_coprime_bezout {u v : Eis} (h : IsCoprimeEis u v) :
    ∃ x y : Eis, u * x + v * y = 1 := by
  obtain ⟨g, x, y, hgu, hgv, hbez⟩ := eis_bezout_aux v.norm.toNat u v le_rfl
  have hgn : g.norm = 1 := h g hgu hgv
  refine ⟨x * g.conj, y * g.conj, ?_⟩
  have := eis_unit_mul_conj hgn
  calc u * (x * g.conj) + v * (y * g.conj)
      = (u * x + v * y) * g.conj := by ring
    _ = g * g.conj := by rw [← hbez]
    _ = 1 := this

private lemma eis_coprime_descent {u v : Eis} (hcop : IsCoprimeEis u v)
    (hv : v ≠ 0) (huv : v.norm ≤ u.norm) (hbig : 2 < u.norm + v.norm) :
    ∃ k : Eis, (u - k * Eis.lam * v).norm < u.norm := by
  have hvp : 0 < v.norm := eis_norm_pos hv
  have hd : 0 < 3 * v.norm := by omega
  obtain ⟨k, hk1, hk2⟩ := eis_round_div (u * (Eis.lam * v).conj) hd
  refine ⟨k, ?_⟩
  set r := u - k * Eis.lam * v
  have hlam3 : Eis.lam.norm = 3 := rfl
  have hrem : u * (Eis.lam * v).conj - Eis.ofInt (3 * v.norm) * k = r * (Eis.lam * v).conj := by
    have hlv : (Eis.lam * v) * (Eis.lam * v).conj = Eis.ofInt (3 * v.norm) := by
      rw [eis_mul_conj, eis_norm_mul, hlam3]
    rw [← hlv]; dsimp [r]; ring
  have hr_le : r.norm ≤ v.norm := by
    rw [hrem, eis_norm_mul, eis_norm_conj, eis_norm_mul, hlam3] at hk1
    nlinarith
  by_cases hlt : r.norm < u.norm
  · exact hlt
  · exfalso
    have hreq : r.norm = v.norm := by omega
    have hveq : v.norm = u.norm := by omega
    have hv2 : 2 ≤ v.norm := by omega
    have h3eq : 3 * (u * (Eis.lam * v).conj - Eis.ofInt (3 * v.norm) * k).norm =
        (3 * v.norm) * (3 * v.norm) := by
      rw [hrem, eis_norm_mul, eis_norm_conj, eis_norm_mul, hlam3, hreq]; ring
    obtain ⟨ε, hε, ha, hb⟩ := hk2 h3eq
    have hre : r * (Eis.lam * v).conj = (ε * v) * (Eis.lam * v).conj := by
      rw [← hrem]
      have h1 : (ε * v) * (Eis.lam * v).conj = Eis.ofInt v.norm * (ε * Eis.lam.conj) := by
        rw [eis_conj_mul, ← mul_assoc, mul_comm (ε * v) Eis.lam.conj, mul_assoc, mul_assoc]
        calc Eis.lam.conj * (ε * (v * v.conj))
            = Eis.lam.conj * (ε * Eis.ofInt v.norm) := by rw [eis_mul_conj]
          _ = Eis.ofInt v.norm * (ε * Eis.lam.conj) := by ring
      rw [h1]
      dsimp only [Eis.ofInt] at ha hb
      apply Eis.ext
      · simp only [Eis.ofInt, eis_mul_a] at ha ⊢; linarith
      · simp only [Eis.ofInt, eis_mul_b] at hb ⊢; linarith
    have hne : (Eis.lam * v).conj ≠ 0 := by
      intro hz
      have h0 : (Eis.lam * v).conj.norm = 0 := by rw [hz]; rfl
      rw [eis_norm_conj, eis_norm_mul, hlam3] at h0
      omega
    have hrv : r = ε * v := eis_mul_right_cancel hne hre
    have hvu : v ∣ u := by
      refine ⟨ε + k * Eis.lam, ?_⟩
      have : u = r + k * Eis.lam * v := by dsimp [r]; ring
      rw [this, hrv]; ring
    have hv1 : v.norm = 1 := hcop v hvu (dvd_refl v)
    omega

/-! ### Eisenstein Quaternions and Left Euclidean GCD -/

private structure EQuat where
  u : Eis
  v : Eis
  deriving DecidableEq

private lemma EQuat.ext {x y : EQuat} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; simp_all

private def EQuat.zero : EQuat := ⟨0, 0⟩
private def EQuat.one : EQuat := ⟨1, 0⟩
private def EQuat.ofEis (x : Eis) : EQuat := ⟨x, 0⟩
private def EQuat.ofInt (n : ℤ) : EQuat := ⟨Eis.ofInt n, 0⟩
private def EQuat.add (x y : EQuat) : EQuat := ⟨x.u + y.u, x.v + y.v⟩
private def EQuat.neg (x : EQuat) : EQuat := ⟨-x.u, -x.v⟩
private def EQuat.sub (x y : EQuat) : EQuat := ⟨x.u - y.u, x.v - y.v⟩
private def EQuat.mul (x y : EQuat) : EQuat :=
  ⟨x.u * y.u - x.v * y.v.conj, x.u * y.v + x.v * y.u.conj⟩
private def EQuat.conj (x : EQuat) : EQuat := ⟨x.u.conj, -x.v⟩
private def EQuat.norm (x : EQuat) : ℤ := x.u.norm + x.v.norm

private instance : Zero EQuat := ⟨EQuat.zero⟩
private instance : One EQuat := ⟨EQuat.one⟩
private instance : Add EQuat := ⟨EQuat.add⟩
private instance : Neg EQuat := ⟨EQuat.neg⟩
private instance : Sub EQuat := ⟨EQuat.sub⟩
private instance : Mul EQuat := ⟨EQuat.mul⟩

private lemma equat_zero_u : (0 : EQuat).u = 0 := rfl
private lemma equat_zero_v : (0 : EQuat).v = 0 := rfl
private lemma equat_one_u : (1 : EQuat).u = 1 := rfl
private lemma equat_one_v : (1 : EQuat).v = 0 := rfl
private lemma equat_add_u (x y : EQuat) : (x + y).u = x.u + y.u := rfl
private lemma equat_add_v (x y : EQuat) : (x + y).v = x.v + y.v := rfl
private lemma equat_sub_u (x y : EQuat) : (x - y).u = x.u - y.u := rfl
private lemma equat_sub_v (x y : EQuat) : (x - y).v = x.v - y.v := rfl
private lemma equat_neg_u (x : EQuat) : (-x).u = -x.u := rfl
private lemma equat_neg_v (x : EQuat) : (-x).v = -x.v := rfl
private lemma equat_mul_u (x y : EQuat) : (x * y).u = x.u * y.u - x.v * y.v.conj := rfl
private lemma equat_mul_v (x y : EQuat) : (x * y).v = x.u * y.v + x.v * y.u.conj := rfl

private instance : Ring EQuat where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by apply EQuat.ext <;> simp only [equat_add_u, equat_add_v] <;> ring
  zero_add x := by apply EQuat.ext <;> simp only [equat_zero_u, equat_zero_v, equat_add_u, equat_add_v, zero_add]
  add_zero x := by apply EQuat.ext <;> simp only [equat_zero_u, equat_zero_v, equat_add_u, equat_add_v, add_zero]
  add_comm x y := by apply EQuat.ext <;> simp only [equat_add_u, equat_add_v] <;> ring
  neg_add_cancel x := by apply EQuat.ext <;> simp only [equat_zero_u, equat_zero_v, equat_add_u, equat_add_v, equat_neg_u, equat_neg_v] <;> ring
  sub_eq_add_neg x y := by apply EQuat.ext <;> simp only [equat_sub_u, equat_sub_v, equat_add_u, equat_add_v, equat_neg_u, equat_neg_v] <;> ring
  mul_assoc x y z := by
    apply EQuat.ext <;> simp only [equat_mul_u, equat_mul_v, eis_conj_add, eis_conj_sub, eis_conj_mul, eis_conj_conj] <;> ring
  one_mul x := by apply EQuat.ext <;> simp only [equat_one_u, equat_one_v, equat_mul_u, equat_mul_v] <;> ring
  mul_one x := by
    apply EQuat.ext <;> simp only [equat_one_u, equat_one_v, equat_mul_u, equat_mul_v,
      show (1 : Eis).conj = 1 from rfl, show (0 : Eis).conj = 0 from rfl] <;> ring
  left_distrib x y z := by apply EQuat.ext <;> simp only [equat_add_u, equat_add_v, equat_mul_u, equat_mul_v, eis_conj_add] <;> ring
  right_distrib x y z := by apply EQuat.ext <;> simp only [equat_add_u, equat_add_v, equat_mul_u, equat_mul_v] <;> ring
  zero_mul x := by apply EQuat.ext <;> simp only [equat_zero_u, equat_zero_v, equat_mul_u, equat_mul_v] <;> ring
  mul_zero x := by
    apply EQuat.ext <;> simp only [equat_zero_u, equat_zero_v, equat_mul_u, equat_mul_v,
      show (0 : Eis).conj = 0 from rfl] <;> ring

private lemma equat_norm_nonneg (q : EQuat) : 0 ≤ q.norm :=
  add_nonneg (eis_norm_nonneg q.u) (eis_norm_nonneg q.v)

private lemma equat_norm_eq_zero_iff (q : EQuat) : q.norm = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hu := eis_norm_nonneg q.u
    have hv := eis_norm_nonneg q.v
    unfold EQuat.norm at h
    have hu0 : q.u = 0 := (eis_norm_eq_zero_iff q.u).mp (by omega)
    have hv0 : q.v = 0 := (eis_norm_eq_zero_iff q.v).mp (by omega)
    apply EQuat.ext <;> simp [hu0, hv0, equat_zero_u, equat_zero_v]
  · rintro rfl; rfl

private lemma equat_norm_pos {q : EQuat} (hq : q ≠ 0) : 0 < q.norm := by
  have h1 := equat_norm_nonneg q
  have h2 : q.norm ≠ 0 := mt (equat_norm_eq_zero_iff q).mp hq
  omega

private lemma equat_conj_mul (q : EQuat) : q.conj * q = EQuat.ofInt q.norm := by
  apply EQuat.ext
  · simp only [equat_mul_u, EQuat.conj, EQuat.ofInt, EQuat.norm]
    rw [mul_comm q.u.conj q.u, neg_mul, sub_neg_eq_add, eis_mul_conj, eis_mul_conj]
    apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b]
  · simp only [equat_mul_v, EQuat.conj, EQuat.ofInt]
    ring

private lemma equat_norm_mul (x y : EQuat) : (x * y).norm = x.norm * y.norm := by
  change (x.u * y.u - x.v * y.v.conj).norm + (x.u * y.v + x.v * y.u.conj).norm =
    (x.u.norm + x.v.norm) * (y.u.norm + y.v.norm)
  simp only [Eis.norm, Eis.conj, eis_sub_a, eis_sub_b, eis_add_a, eis_add_b, eis_mul_a, eis_mul_b]
  ring

private lemma equat_norm_conj (q : EQuat) : q.conj.norm = q.norm := by
  simp [EQuat.norm, EQuat.conj, eis_norm_conj, eis_norm_neg]

private lemma equat_conj_add (x y : EQuat) : (x + y).conj = x.conj + y.conj := by
  apply EQuat.ext <;> simp only [EQuat.conj, equat_add_u, equat_add_v, eis_conj_add] <;> ring

private lemma equat_conj_mul_rev (x y : EQuat) : (x * y).conj = y.conj * x.conj := by
  apply EQuat.ext <;>
    simp only [EQuat.conj, equat_mul_u, equat_mul_v, eis_conj_sub, eis_conj_add,
      eis_conj_neg, eis_conj_mul, eis_conj_conj] <;> ring

private lemma equat_ofInt_mul_comm (n : ℤ) (q : EQuat) :
    EQuat.ofInt n * q = q * EQuat.ofInt n := by
  apply EQuat.ext
  · simp only [EQuat.ofInt, equat_mul_u, show (0 : Eis).conj = 0 from rfl]; ring
  · simp only [EQuat.ofInt, equat_mul_v,
      show (Eis.ofInt n).conj = Eis.ofInt n from by apply Eis.ext <;> simp [Eis.ofInt, Eis.conj]]; ring

private lemma equat_div_left (a b : EQuat) (hb : b ≠ 0) :
    ∃ q r : EQuat, a = b * q + r ∧ r.norm < b.norm := by
  have hbp : 0 < b.norm := equat_norm_pos hb
  set p := b.conj * a
  obtain ⟨ku, hku, _⟩ := eis_round_div p.u hbp
  obtain ⟨kv, hkv, _⟩ := eis_round_div p.v hbp
  set q : EQuat := ⟨ku, kv⟩
  set r : EQuat := a - b * q
  refine ⟨q, r, by dsimp [r]; abel, ?_⟩
  have h1 : b.conj * r = p - EQuat.ofInt b.norm * q := by
    dsimp [r, p]
    rw [mul_sub, ← mul_assoc, equat_conj_mul]
  have h2 : (b.conj * r).norm = (p.u - Eis.ofInt b.norm * ku).norm + (p.v - Eis.ofInt b.norm * kv).norm := by
    rw [h1]
    simp [EQuat.norm, EQuat.ofInt, equat_mul_u, equat_mul_v, equat_sub_u, equat_sub_v, q,
      show (0 : Eis).conj = 0 from rfl]
  rw [equat_norm_mul, equat_norm_conj] at h2
  nlinarith

private lemma exists_qlgcd :
    ∀ n : ℕ, ∀ a b : EQuat, b.norm.toNat ≤ n →
      ∃ g a' b' x y : EQuat, a = g * a' ∧ b = g * b' ∧ g = a * x + b * y := by
  intro n
  induction n with
  | zero =>
    intro a b hbn
    have hb0 : b = 0 := by
      have h1 := equat_norm_nonneg b
      exact (equat_norm_eq_zero_iff b).mp (by omega)
    subst hb0
    exact ⟨a, 1, 0, 1, 0, by simp, by simp, by simp⟩
  | succ n ih =>
    intro a b hbn
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, 1, 0, 1, 0, by simp, by simp, by simp⟩
    · obtain ⟨q, r, hdiv, hrlt⟩ := equat_div_left a b hb
      have hrnn := equat_norm_nonneg r
      obtain ⟨g, b', r', x, y, hgb, hgr, hbez⟩ := ih b r (by omega)
      refine ⟨g, b' * q + r', b', y, x - q * y, ?_, hgb, ?_⟩
      · rw [hdiv, hgb, hgr, mul_add, mul_assoc]
      · have hr_eq : r = a - b * q := by rw [hdiv]; abel
        rw [hbez, hr_eq, mul_sub, sub_mul, mul_assoc]
        abel

/-! ### Number-Theoretic Existence Lemma -/

private lemma exists_norm_mod_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ a b : ℤ, (p : ℤ) ∣ (a * a - a * b + b * b + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let S1 : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let S2 : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => (-4 : ZMod p) - 3 * y ^ 2)
  have hcard_S1 : p + 1 ≤ 2 * S1.card := by
    -- Every nonzero element of ZMod p maps to a nonzero square with fiber size <= 2
    let nz : Finset (ZMod p) := Finset.univ.erase 0
    let S1_nz : Finset (ZMod p) := nz.image (fun x : ZMod p => x ^ 2)
    have h0_mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have h0_nmem : (0 : ZMod p) ∉ S1_nz := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, hx0⟩
      have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact hxne (sq_eq_zero_iff.mp hx0)
    have hsub : S1_nz ⊆ S1.erase 0 := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨fun h => h0_nmem (h ▸ hz), ?_⟩
      rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hfib : nz.card ≤ 2 * S1_nz.card := by
      have hsum : nz.card = ∑ z ∈ S1_nz, (nz.filter (fun x : ZMod p => x ^ 2 = z)).card := by
        rw [Finset.card_eq_sum_card_image (fun x : ZMod p => x ^ 2) nz]
      rw [hsum]
      calc ∑ z ∈ S1_nz, (nz.filter (fun x : ZMod p => x ^ 2 = z)).card
          ≤ ∑ _z ∈ S1_nz, 2 := by
            apply Finset.sum_le_sum
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨x0, _, rfl⟩
            have hsub2 : nz.filter (fun x : ZMod p => x ^ 2 = x0 ^ 2) ⊆ {x0, -x0} := by
              intro x hx
              have hsq : x ^ 2 = x0 ^ 2 := (Finset.mem_filter.mp hx).2
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
            exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        _ = 2 * S1_nz.card := by simp [mul_comm]
    have hnz_card : nz.card = p - 1 := by
      simp [nz, Finset.card_erase_of_mem, ZMod.card]
    have hS1_ge : S1_nz.card + 1 ≤ S1.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0_mem] at this
      have hpos : 0 < S1.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      omega
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have h3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hcard_S2 : S2.card = S1.card := by
    have hS2_eq : S2 = S1.image (fun z : ZMod p => (-4 : ZMod p) - 3 * z) := by
      ext w
      simp [S1, S2]
    rw [hS2_eq, Finset.card_image_of_injective]
    intro x y hxy
    have h1 : (3 : ZMod p) * x = (3 : ZMod p) * y := by
      have : (-4 : ZMod p) - 3 * x = (-4 : ZMod p) - 3 * y := hxy
      linear_combination -this
    exact mul_left_cancel₀ h3ne h1
  have hnot_disj : ¬ Disjoint S1 S2 := by
    intro hdisj
    have hle : (S1 ∪ S2).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hz1, hz2⟩
  rcases Finset.mem_image.mp hz1 with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨y, _, hsy⟩
  let a : ZMod p := (s + y) * (2 : ZMod p)⁻¹
  have h4eq : (4 : ZMod p) * (a * a - a * y + y * y + 1) = 0 := by
    have h2a : 2 * a = s + y := by
      dsimp [a]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    have h4 : (4 : ZMod p) * (a * a - a * y + y * y + 1) = (2 * a - y) ^ 2 + 3 * y ^ 2 + 4 := by ring
    rw [h4, h2a]
    have hsy' : s ^ 2 + 3 * y ^ 2 + 4 = 0 := by linear_combination -hsy
    linear_combination hsy'
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  have hz0 : a * a - a * y + y * y + 1 = 0 := (mul_eq_zero.mp h4eq).resolve_left h4ne
  refine ⟨(a.val : ℤ), (y.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa [ZMod.natCast_zmod_val] using hz0

private lemma hensel_step {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    {u : Eis} (hu : ((p ^ k : ℕ) : ℤ) ∣ u.norm + 1) (target : ℤ) :
    ∃ u' : Eis, ((p ^ k : ℕ) : ℤ) ∣ u'.norm + 1 ∧
      ((u'.norm + 1) / (p ^ k : ℕ) - target) % p = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpk_pos : (0 : ℤ) < (p ^ k : ℕ) := by positivity
  set q : ℤ := (u.norm + 1) / (p ^ k : ℕ)
  have hq_eq : u.norm + 1 = (p ^ k : ℕ) * q := by
    have := Int.mul_ediv_cancel' hu; linarith
  have hp_dvd_pk : (p : ℤ) ∣ (p ^ k : ℕ) := by
    exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
  -- Either 2*u.a - u.b != 0 (mod p) or -u.a + 2*u.b != 0 (mod p)
  have hnotboth : ¬ ((p : ℤ) ∣ (2 * u.a - u.b) ∧ (p : ℤ) ∣ (-u.a + 2 * u.b)) := by
    rintro ⟨h1, h2⟩
    have h3a : (p : ℤ) ∣ 3 * u.a := by
      have : 3 * u.a = 2 * (2 * u.a - u.b) + (-u.a + 2 * u.b) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 2) h2
    have h3b : (p : ℤ) ∣ 3 * u.b := by
      have : 3 * u.b = (2 * u.a - u.b) + 2 * (-u.a + 2 * u.b) := by ring
      rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_right h2 2)
    have hp3 : ¬ ((p : ℤ) ∣ 3) := by
      intro hd
      have : p ∣ 3 := by exact_mod_cast hd
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hpa : (p : ℤ) ∣ u.a := (Int.Prime.dvd_mul' hp h3a).resolve_left hp3
    have hpb : (p : ℤ) ∣ u.b := (Int.Prime.dvd_mul' hp h3b).resolve_left hp3
    have hpn : (p : ℤ) ∣ u.norm := by
      unfold Eis.norm
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hpa _) (dvd_mul_of_dvd_left hpa _))
        (dvd_mul_of_dvd_left hpb _)
    have hp1 : (p : ℤ) ∣ u.norm + 1 := dvd_trans hp_dvd_pk hu
    have hpd1 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = (u.norm + 1) - u.norm := by ring
      rw [this]; exact dvd_sub hp1 hpn
    have : p ∣ 1 := by exact_mod_cast hpd1
    have := Nat.le_of_dvd (by norm_num) this
    omega
  by_cases h1 : ((2 * u.a - u.b : ℤ) : ZMod p) ≠ 0
  · let tZ : ZMod p := ((target - q : ℤ) : ZMod p) * ((2 * u.a - u.b : ℤ) : ZMod p)⁻¹
    let t : ℤ := tZ.val
    let u' : Eis := ⟨u.a + t * (p ^ k : ℕ), u.b⟩
    have hnorm' : u'.norm + 1 =
        (p ^ k : ℕ) * (q + t * (2 * u.a - u.b) + t * t * (p ^ k : ℕ)) := by
      have : u'.norm = u.norm + (p ^ k : ℕ) * (t * (2 * u.a - u.b) + t * t * (p ^ k : ℕ)) := by
        simp [Eis.norm, u']; ring
      linarith
    refine ⟨u', ⟨_, hnorm'⟩, ?_⟩
    have hdiv : (u'.norm + 1) / (p ^ k : ℕ) = q + t * (2 * u.a - u.b) + t * t * (p ^ k : ℕ) := by
      rw [hnorm', Int.mul_ediv_cancel_left _ (by omega)]
    rw [hdiv]
    apply Int.emod_eq_zero_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpk0 : ((p : ZMod p) ^ k) = 0 := by
      rw [ZMod.natCast_self, zero_pow (by omega)]
    have htcast : (t : ZMod p) = tZ := by simp [t]
    push_cast
    rw [hpk0, htcast]
    dsimp [tZ]
    have h1' : (2 * (u.a : ZMod p) - (u.b : ZMod p)) ≠ 0 := by
      push_cast at h1; exact h1
    push_cast
    rw [mul_assoc, inv_mul_cancel₀ h1']
    ring
  · push Not at h1
    have h1d : (p : ℤ) ∣ (2 * u.a - u.b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    have h2 : ((-u.a + 2 * u.b : ℤ) : ZMod p) ≠ 0 := by
      intro h2z
      exact hnotboth ⟨h1d, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2z⟩
    let tZ : ZMod p := ((target - q : ℤ) : ZMod p) * ((-u.a + 2 * u.b : ℤ) : ZMod p)⁻¹
    let t : ℤ := tZ.val
    let u' : Eis := ⟨u.a, u.b + t * (p ^ k : ℕ)⟩
    have hnorm' : u'.norm + 1 =
        (p ^ k : ℕ) * (q + t * (-u.a + 2 * u.b) + t * t * (p ^ k : ℕ)) := by
      have : u'.norm = u.norm + (p ^ k : ℕ) * (t * (-u.a + 2 * u.b) + t * t * (p ^ k : ℕ)) := by
        simp [Eis.norm, u']; ring
      linarith
    refine ⟨u', ⟨_, hnorm'⟩, ?_⟩
    have hdiv : (u'.norm + 1) / (p ^ k : ℕ) = q + t * (-u.a + 2 * u.b) + t * t * (p ^ k : ℕ) := by
      rw [hnorm', Int.mul_ediv_cancel_left _ (by omega)]
    rw [hdiv]
    apply Int.emod_eq_zero_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpk0 : ((p : ZMod p) ^ k) = 0 := by
      rw [ZMod.natCast_self, zero_pow (by omega)]
    have htcast : (t : ZMod p) = tZ := by simp [t]
    push_cast
    rw [hpk0, htcast]
    dsimp [tZ]
    have h2' : (-(u.a : ZMod p) + 2 * (u.b : ZMod p)) ≠ 0 := by
      push_cast at h2; exact h2
    push_cast
    rw [mul_assoc, inv_mul_cancel₀ h2']
    ring

private lemma exists_norm_prime_pow_div (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ k : ℕ, 1 ≤ k → ∃ u : Eis, ((p ^ k : ℕ) : ℤ) ∣ u.norm + 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨a, b, hab⟩ := exists_norm_mod_prime p hp hp5
      exact ⟨⟨a, b⟩, by simpa [Eis.norm] using hab⟩
    | succ k' =>
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨u', hu', hmod⟩ := hensel_step hp hp5 (by omega) hu 0
      refine ⟨u', ?_⟩
      have hq_eq : u'.norm + 1 = (p ^ (k' + 1) : ℕ) * ((u'.norm + 1) / (p ^ (k' + 1) : ℕ)) := by
        have := Int.mul_ediv_cancel' hu'; linarith
      have hdvd : (p : ℤ) ∣ ((u'.norm + 1) / (p ^ (k' + 1) : ℕ)) := by
        simpa using Int.dvd_of_emod_eq_zero hmod
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hq_eq, hc]
      push_cast [pow_succ]
      ring

private lemma exists_norm_prime_pow (p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    ∃ u : Eis, ((p ^ e : ℕ) : ℤ) ∣ u.norm + 1 ∧ ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ u.norm + 1 := by
  obtain ⟨u, hu⟩ := exists_norm_prime_pow_div p hp hp5 e he
  obtain ⟨u', hu', hmod⟩ := hensel_step hp hp5 he hu 1
  refine ⟨u', hu', ?_⟩
  intro hbad
  have hpe_pos : (0 : ℤ) < (p ^ e : ℕ) := by positivity
  have hq_eq : u'.norm + 1 = (p ^ e : ℕ) * ((u'.norm + 1) / (p ^ e : ℕ)) := by
    have := Int.mul_ediv_cancel' hu'; linarith
  rcases hbad with ⟨c, hc⟩
  have hdiv : (u'.norm + 1) / (p ^ e : ℕ) = (p : ℤ) * c := by
    have h1 : (p ^ e : ℕ) * ((u'.norm + 1) / (p ^ e : ℕ)) = (p ^ e : ℕ) * ((p : ℤ) * c) := by
      rw [← hq_eq, hc]; push_cast [pow_succ]; ring
    exact mul_left_cancel₀ (by omega) h1
  rw [hdiv] at hmod
  have hp1 : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have h0 : ((p : ℤ) * c - 1) % p = (-1 : ℤ) % p := by
    have : (p : ℤ) * c - 1 = (-1) + (p : ℤ) * c := by ring
    rw [this, Int.add_mul_emod_self_left]
  rw [h0] at hmod
  have : (p : ℤ) ∣ (-1 : ℤ) := Int.dvd_of_emod_eq_zero hmod
  have : (p : ℤ) ∣ 1 := by simpa using dvd_neg.mp this
  have : p ∣ 1 := by exact_mod_cast this
  have := Nat.le_of_dvd (by norm_num) this
  omega

private lemma strip_prime_pow :
    ∀ m p : ℕ, 1 ≤ m → p.Prime → p ∣ m →
      ∃ e m' : ℕ, 1 ≤ e ∧ 1 ≤ m' ∧ m = p ^ e * m' ∧ ¬ p ∣ m' := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hm hp hpm
    rcases hpm with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hm
      · exact hpos
    have hklt : k < p * k := by
      have hp2 := hp.two_le
      nlinarith
    by_cases hpk : p ∣ k
    · obtain ⟨e, m', he, hm', hkeq, hnd⟩ := ih k hklt p hk1 hp hpk
      refine ⟨e + 1, m', by omega, hm', ?_, hnd⟩
      rw [hkeq, pow_succ']; ring
    · exact ⟨1, k, le_refl 1, hk1, by ring, hpk⟩

private lemma exists_norm_odd :
    ∀ m : ℕ, 1 ≤ m → ¬ 2 ∣ m → ¬ 3 ∣ m →
      ∃ u : Eis, (m : ℤ) ∣ u.norm + 1 ∧ Nat.Coprime ((u.norm + 1).toNat / m) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm h2 h3
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨0, by simp [Eis.norm], by simp [Eis.norm]⟩
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp5 : 5 ≤ p := by
        have hp2 := hp.two_le
        have hne2 : p ≠ 2 := fun h => h2 (h ▸ hpm)
        have hne3 : p ≠ 3 := fun h => h3 (h ▸ hpm)
        have hne4 : p ≠ 4 := fun h => by have := hp.ne_one; rw [h] at hp; exact absurd hp (by decide)
        omega
      obtain ⟨e, m', he, hm', hmeq, hnd⟩ := strip_prime_pow m p hm hp hpm
      have hm'lt : m' < m := by
        have hpe2 : 2 ≤ p ^ e := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
        nlinarith
      have h2' : ¬ 2 ∣ m' := fun hd => h2 (hmeq ▸ dvd_mul_of_dvd_right hd _)
      have h3' : ¬ 3 ∣ m' := fun hd => h3 (hmeq ▸ dvd_mul_of_dvd_right hd _)
      obtain ⟨u1, h1d, h1nd⟩ := exists_norm_prime_pow p e hp hp5 he
      obtain ⟨u2, h2d, h2c⟩ := ih m' hm'lt hm' h2' h3'
      have hcop_pm' : Nat.Coprime p m' := (hp.coprime_iff_not_dvd).mpr hnd
      have hcop_mods : Nat.Coprime (p ^ (e + 1)) (m' * m') :=
        (hcop_pm'.pow_left (e + 1)).mul_right (hcop_pm'.pow_left (e + 1))
      -- CRT for a and b
      let a1n : ℕ := (u1.a % (p ^ (e + 1) : ℕ)).toNat
      let b1n : ℕ := (u1.b % (p ^ (e + 1) : ℕ)).toNat
      let a2n : ℕ := (u2.a % (m' * m' : ℕ)).toNat
      let b2n : ℕ := (u2.b % (m' * m' : ℕ)).toNat
      let ca := Nat.chineseRemainder hcop_mods a1n a2n
      let cb := Nat.chineseRemainder hcop_mods b1n b2n
      let u : Eis := ⟨ca.val, cb.val⟩
      have hmod1_a : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (u.a - u1.a) := by
        have hca : ca.val ≡ a1n [MOD p ^ (e + 1)] := ca.property.1
        have h1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((ca.val : ℤ) - (a1n : ℤ)) := by
          rw [← Int.modEq_iff_dvd]
          exact Int.natCast_modEq_iff.mpr hca.symm
        have h2 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((a1n : ℤ) - u1.a) := by
          have hnn : 0 ≤ u1.a % (p ^ (e + 1) : ℕ) := Int.emod_nonneg _ (by positivity)
          have ha1 : (a1n : ℤ) = u1.a % (p ^ (e + 1) : ℕ) := Int.toNat_of_nonneg hnn
          rw [ha1]
          have := Int.mul_ediv_add_emod u1.a (p ^ (e + 1) : ℕ)
          exact ⟨-(u1.a / (p ^ (e + 1) : ℕ)), by linarith⟩
        have := dvd_add h1 h2
        simpa [u] using this
      have hmod1_b : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (u.b - u1.b) := by
        have hcb : cb.val ≡ b1n [MOD p ^ (e + 1)] := cb.property.1
        have h1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((cb.val : ℤ) - (b1n : ℤ)) := by
          rw [← Int.modEq_iff_dvd]
          exact Int.natCast_modEq_iff.mpr hcb.symm
        have h2 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((b1n : ℤ) - u1.b) := by
          have hnn : 0 ≤ u1.b % (p ^ (e + 1) : ℕ) := Int.emod_nonneg _ (by positivity)
          have hb1 : (b1n : ℤ) = u1.b % (p ^ (e + 1) : ℕ) := Int.toNat_of_nonneg hnn
          rw [hb1]
          have := Int.mul_ediv_add_emod u1.b (p ^ (e + 1) : ℕ)
          exact ⟨-(u1.b / (p ^ (e + 1) : ℕ)), by linarith⟩
        have := dvd_add h1 h2
        simpa [u] using this
      have hmod2_a : ((m' * m' : ℕ) : ℤ) ∣ (u.a - u2.a) := by
        have hca : ca.val ≡ a2n [MOD m' * m'] := ca.property.2
        have h1 : ((m' * m' : ℕ) : ℤ) ∣ ((ca.val : ℤ) - (a2n : ℤ)) := by
          rw [← Int.modEq_iff_dvd]
          exact Int.natCast_modEq_iff.mpr hca.symm
        have h2 : ((m' * m' : ℕ) : ℤ) ∣ ((a2n : ℤ) - u2.a) := by
          have hnn : 0 ≤ u2.a % (m' * m' : ℕ) := Int.emod_nonneg _ (by positivity)
          have ha2 : (a2n : ℤ) = u2.a % (m' * m' : ℕ) := Int.toNat_of_nonneg hnn
          rw [ha2]
          have := Int.mul_ediv_add_emod u2.a (m' * m' : ℕ)
          exact ⟨-(u2.a / (m' * m' : ℕ)), by linarith⟩
        have := dvd_add h1 h2
        simpa [u] using this
      have hmod2_b : ((m' * m' : ℕ) : ℤ) ∣ (u.b - u2.b) := by
        have hcb : cb.val ≡ b2n [MOD m' * m'] := cb.property.2
        have h1 : ((m' * m' : ℕ) : ℤ) ∣ ((cb.val : ℤ) - (b2n : ℤ)) := by
          rw [← Int.modEq_iff_dvd]
          exact Int.natCast_modEq_iff.mpr hcb.symm
        have h2 : ((m' * m' : ℕ) : ℤ) ∣ ((b2n : ℤ) - u2.b) := by
          have hnn : 0 ≤ u2.b % (m' * m' : ℕ) := Int.emod_nonneg _ (by positivity)
          have hb2 : (b2n : ℤ) = u2.b % (m' * m' : ℕ) := Int.toNat_of_nonneg hnn
          rw [hb2]
          have := Int.mul_ediv_add_emod u2.b (m' * m' : ℕ)
          exact ⟨-(u2.b / (m' * m' : ℕ)), by linarith⟩
        have := dvd_add h1 h2
        simpa [u] using this
      have hnorm_diff : ∀ x y : Eis, ∀ M : ℤ, M ∣ (x.a - y.a) → M ∣ (x.b - y.b) →
          M ∣ ((x.norm + 1) - (y.norm + 1)) := by
        intro x y M hda hdb
        have : (x.norm + 1) - (y.norm + 1) =
            (x.a - y.a) * (x.a + y.a - x.b) + (x.b - y.b) * (x.b + y.b - y.a) := by
          simp [Eis.norm]; ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_left hdb _)
      have hd1 : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((u.norm + 1) - (u1.norm + 1)) :=
        hnorm_diff u u1 _ hmod1_a hmod1_b
      have hd2 : ((m' * m' : ℕ) : ℤ) ∣ ((u.norm + 1) - (u2.norm + 1)) :=
        hnorm_diff u u2 _ hmod2_a hmod2_b
      have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ (u.norm + 1) := by
        have hpe_sub : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) := by
          exact_mod_cast pow_dvd_pow p (Nat.le_succ e)
        have hsum : u.norm + 1 = ((u.norm + 1) - (u1.norm + 1)) + (u1.norm + 1) := by ring
        rw [hsum]
        exact dvd_add (dvd_trans hpe_sub hd1) h1d
      have hpe_ndvd : ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ (u.norm + 1) := by
        intro hbad
        apply h1nd
        have hsub : u1.norm + 1 = (u.norm + 1) - ((u.norm + 1) - (u1.norm + 1)) := by ring
        rw [hsub]
        exact dvd_sub hbad hd1
      have hm'_dvd : (m' : ℤ) ∣ (u.norm + 1) := by
        have hm'_sub : (m' : ℤ) ∣ ((m' * m' : ℕ) : ℤ) := by exact_mod_cast dvd_mul_right m' m'
        have hsum : u.norm + 1 = ((u.norm + 1) - (u2.norm + 1)) + (u2.norm + 1) := by ring
        rw [hsum]
        exact dvd_add (dvd_trans hm'_sub hd2) h2d
      have hm_dvd : (m : ℤ) ∣ (u.norm + 1) := by
        rw [hmeq]
        push_cast
        have hcopZ : IsCoprime ((p ^ e : ℕ) : ℤ) (m' : ℤ) :=
          (hcop_pm'.pow_left e).isCoprime
        exact hcopZ.mul_dvd hpe_dvd hm'_dvd
      refine ⟨u, hm_dvd, ?_⟩
      -- Show Coprime ((u.norm + 1).toNat / m) m
      have hunn : 0 ≤ u.norm + 1 := by have := eis_norm_nonneg u; omega
      have hu2nn : 0 ≤ u2.norm + 1 := by have := eis_norm_nonneg u2; omega
      have hdiv_nat : m ∣ (u.norm + 1).toNat := by
        exact_mod_cast (by rwa [Int.toNat_of_nonneg hunn] : (m : ℤ) ∣ ((u.norm + 1).toNat : ℤ))
      set Q := (u.norm + 1).toNat / m
      have hQ_eq : m * Q = (u.norm + 1).toNat := Nat.mul_div_cancel' hdiv_nat
      rw [hmeq]
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hpQ
        apply hpe_ndvd
        rcases hpQ with ⟨c, hc⟩
        have h1 : (u.norm + 1) = ((u.norm + 1).toNat : ℤ) := (Int.toNat_of_nonneg hunn).symm
        rw [h1, ← hQ_eq, hmeq, hc]
        refine ⟨(m' * c : ℕ), ?_⟩
        push_cast [pow_succ]
        ring
      · -- Coprime Q m': note p^e * Q == (u2.norm + 1).toNat / m' (mod m')!
        have hm'd_nat : m' ∣ (u2.norm + 1).toNat := by
          exact_mod_cast (by rwa [Int.toNat_of_nonneg hu2nn] : (m' : ℤ) ∣ ((u2.norm + 1).toNat : ℤ))
        set Q2 := (u2.norm + 1).toNat / m'
        have hQ2_eq : m' * Q2 = (u2.norm + 1).toNat := Nat.mul_div_cancel' hm'd_nat
        have hcong : (m' : ℤ) ∣ (((p ^ e : ℕ) * Q : ℕ) : ℤ) - (Q2 : ℤ) := by
          rcases hd2 with ⟨t, ht⟩
          have h1 : (m' : ℤ) * (((p ^ e : ℕ) * Q : ℕ) : ℤ) = u.norm + 1 := by
            have := Int.toNat_of_nonneg hunn
            rw [← hQ_eq, hmeq] at this
            push_cast at this ⊢
            linarith
          have h2 : (m' : ℤ) * (Q2 : ℤ) = u2.norm + 1 := by
            have := Int.toNat_of_nonneg hu2nn
            rw [← hQ2_eq] at this
            push_cast at this ⊢
            linarith
          have h3 : (m' : ℤ) * ((((p ^ e : ℕ) * Q : ℕ) : ℤ) - (Q2 : ℤ)) =
              (m' : ℤ) * ((m' : ℤ) * t) := by
            push_cast at ht
            linarith
          exact ⟨t, mul_left_cancel₀ (by positivity) h3⟩
        -- Any prime r dividing both Q and m' divides Q2, contradicting Coprime Q2 m'
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        let r := (Nat.gcd Q m').minFac
        have hr : r.Prime := Nat.minFac_prime hne1
        have hrd : r ∣ Nat.gcd Q m' := Nat.minFac_dvd _
        have hrQ : r ∣ Q := dvd_trans hrd (Nat.gcd_dvd_left Q m')
        have hrm' : r ∣ m' := dvd_trans hrd (Nat.gcd_dvd_right Q m')
        have hrQ2_Z : (r : ℤ) ∣ (Q2 : ℤ) := by
          have hr_diff : (r : ℤ) ∣ (((p ^ e : ℕ) * Q : ℕ) : ℤ) - (Q2 : ℤ) :=
            dvd_trans (by exact_mod_cast hrm') hcong
          have hr_l : (r : ℤ) ∣ (((p ^ e : ℕ) * Q : ℕ) : ℤ) := by
            exact_mod_cast dvd_mul_of_dvd_right hrQ (p ^ e)
          have := dvd_sub hr_l hr_diff
          simpa using this
        have hrQ2 : r ∣ Q2 := by exact_mod_cast hrQ2_Z
        have hr1 : r ∣ Nat.gcd Q2 m' := Nat.dvd_gcd hrQ2 hrm'
        rw [h2c.gcd_eq_one] at hr1
        exact hr.not_dvd_one hr1

private lemma exists_primitive_odd (m : ℕ) (hm : 1 ≤ m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    ∃ q : EQuat, q.norm = m ∧ IsCoprimeEis q.u q.v := by
  obtain ⟨u0, hmd, hcop⟩ := exists_norm_odd m hm h2 h3
  let a : EQuat := EQuat.ofInt m
  let b : EQuat := ⟨u0, 1⟩
  obtain ⟨g, a', b', x, y, ha, hb, hbez⟩ := exists_qlgcd b.norm.toNat a b le_rfl
  have han : a.norm = (m : ℤ) * m := by
    simp [a, EQuat.norm, EQuat.ofInt, Eis.norm, Eis.ofInt, eis_zero_a, eis_zero_b]
  have hbn : b.norm = u0.norm + 1 := by
    simp [b, EQuat.norm, Eis.norm, eis_one_a, eis_one_b]
  have hg_dvd_m2 : g.norm ∣ (m : ℤ) * m := by
    rw [← han, ha, equat_norm_mul]; exact dvd_mul_right _ _
  have hg_dvd_bn : g.norm ∣ u0.norm + 1 := by
    rw [← hbn, hb, equat_norm_mul]; exact dvd_mul_right _ _
  -- Show (m : ℤ) ∣ g.norm from g = a * x + b * y
  have hm_dvd_gn : (m : ℤ) ∣ g.norm := by
    have hgc : EQuat.ofInt g.norm = g.conj * g := (equat_conj_mul g).symm
    have hexp : g.conj * g =
        EQuat.ofInt m * (x.conj * a * x + x.conj * b * y + y.conj * b.conj * x) +
        EQuat.ofInt b.norm * (y.conj * y) := by
      have ha_conj : a.conj = EQuat.ofInt m := by
        apply EQuat.ext
        · simp [a, EQuat.conj, EQuat.ofInt]; apply Eis.ext <;> simp [Eis.conj, Eis.ofInt]
        · simp [a, EQuat.conj, EQuat.ofInt]
      have hcomm1 : x.conj * EQuat.ofInt m = EQuat.ofInt m * x.conj :=
        (equat_ofInt_mul_comm m x.conj).symm
      have hcomm2 : y.conj * EQuat.ofInt b.norm = EQuat.ofInt b.norm * y.conj :=
        (equat_ofInt_mul_comm b.norm y.conj).symm
      have hcomm3 : y.conj * b.conj * EQuat.ofInt m = EQuat.ofInt m * (y.conj * b.conj) :=
        (equat_ofInt_mul_comm m (y.conj * b.conj)).symm
      calc g.conj * g
          = (a * x + b * y).conj * (a * x + b * y) := by rw [hbez]
        _ = (x.conj * a.conj + y.conj * b.conj) * (a * x + b * y) := by
            rw [equat_conj_add, equat_conj_mul_rev, equat_conj_mul_rev]
        _ = (x.conj * EQuat.ofInt m) * (a * x) + (x.conj * EQuat.ofInt m) * (b * y) +
            (y.conj * b.conj * EQuat.ofInt m) * x + y.conj * (b.conj * b) * y := by
            rw [ha_conj]; change _ = _ + _ + (y.conj * b.conj * a) * x + _; noncomm_ring
        _ = EQuat.ofInt m * (x.conj * a * x + x.conj * b * y + y.conj * b.conj * x) +
            EQuat.ofInt b.norm * (y.conj * y) := by
            conv_lhs => rw [hcomm1, hcomm3, equat_conj_mul, hcomm2]
            rw [mul_add, mul_add]
            simp only [mul_assoc]
    set S1 : EQuat := x.conj * a * x + x.conj * b * y + y.conj * b.conj * x
    set S2 : EQuat := y.conj * y
    rw [hexp] at hgc
    have hcoord := congrArg (fun q : EQuat => q.u.a) hgc
    simp only [equat_add_u, equat_mul_u, EQuat.ofInt, Eis.ofInt, Eis.conj,
      eis_add_a, eis_sub_a, eis_mul_a, eis_zero_a, eis_zero_b, zero_mul, sub_zero] at hcoord
    rw [hcoord, hbn]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hmd _)
  -- Combine m ∣ g.norm, g.norm ∣ m^2, g.norm ∣ u0.norm + 1, Coprime ((u0.norm+1)/m) m
  have hgn_eq : g.norm = m := by
    rcases hm_dvd_gn with ⟨k, hk⟩
    have hgn_nn := equat_norm_nonneg g
    have hk_nn : 0 ≤ k := by nlinarith
    have hkn : k.toNat ∣ m := by
      have h1 : (m : ℤ) * k ∣ (m : ℤ) * m := hk ▸ hg_dvd_m2
      have h2 : k ∣ (m : ℤ) := (mul_dvd_mul_iff_left (by positivity)).mp h1
      exact_mod_cast (by rwa [Int.toNat_of_nonneg hk_nn] : (k.toNat : ℤ) ∣ (m : ℤ))
    have hkQ : k.toNat ∣ (u0.norm + 1).toNat / m := by
      have hunn : 0 ≤ u0.norm + 1 := by have := eis_norm_nonneg u0; omega
      have hmd_nat : m ∣ (u0.norm + 1).toNat := by
        exact_mod_cast (by rwa [Int.toNat_of_nonneg hunn] : (m : ℤ) ∣ ((u0.norm + 1).toNat : ℤ))
      have h1 : (m : ℤ) * k ∣ (m : ℤ) * (((u0.norm + 1).toNat / m : ℕ) : ℤ) := by
        have hmul : (m : ℤ) * (((u0.norm + 1).toNat / m : ℕ) : ℤ) = u0.norm + 1 := by
          have := Nat.mul_div_cancel' hmd_nat
          have h2 := Int.toNat_of_nonneg hunn
          omega
        rw [hmul]; exact hk ▸ hg_dvd_bn
      have h2 : k ∣ (((u0.norm + 1).toNat / m : ℕ) : ℤ) :=
        (mul_dvd_mul_iff_left (by positivity)).mp h1
      exact_mod_cast (by rwa [Int.toNat_of_nonneg hk_nn] : (k.toNat : ℤ) ∣ (((u0.norm + 1).toNat / m : ℕ) : ℤ))
    have hk1_nat : k.toNat = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hkQ hkn)
    have hk1 : k = 1 := by omega
    rw [hk, hk1, mul_one]
  refine ⟨g, hgn_eq, ?_⟩
  intro d hdu hdv
  rcases hdu with ⟨u', hu'⟩
  rcases hdv with ⟨v', hv'⟩
  have hg_fac : g = EQuat.ofEis d * ⟨u', v'⟩ := by
    apply EQuat.ext <;> simp [EQuat.ofEis, equat_mul_u, equat_mul_v, hu', hv']
  have hb_fac : b = EQuat.ofEis d * (⟨u', v'⟩ * b') := by
    rw [hb, hg_fac, mul_assoc]
  have hv1 : (1 : Eis) = d * (⟨u', v'⟩ * b').v := by
    have := congrArg EQuat.v hb_fac
    simpa [b, EQuat.ofEis, equat_mul_v] using this
  have hdn : d.norm * (⟨u', v'⟩ * b').v.norm = 1 := by
    rw [← eis_norm_mul, ← hv1]; rfl
  have hd_nn := eis_norm_nonneg d
  have hv_nn := eis_norm_nonneg (⟨u', v'⟩ * b').v
  have hv1' : 1 ≤ (⟨u', v'⟩ * b').v.norm := by nlinarith
  nlinarith

/-! ### Doubling Lemma (3 - 1 - 1 argument for powers of 2) -/

private lemma eis_norm_ne_two (d : Eis) : d.norm ≠ 2 := by
  intro h
  unfold Eis.norm at h
  have hmod : (d.a * d.a - d.a * d.b + d.b * d.b) % 3 = ((d.a + d.b) * (d.a + d.b)) % 3 := by
    have : d.a * d.a - d.a * d.b + d.b * d.b = (d.a + d.b) * (d.a + d.b) - 3 * (d.a * d.b) := by ring
    rw [this]; omega
  rw [h] at hmod
  set s := (d.a + d.b) % 3
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs3 : s < 3 := Int.emod_lt_of_pos _ (by omega)
  have hsq : ((d.a + d.b) * (d.a + d.b)) % 3 = (s * s) % 3 := by
    rw [Int.mul_emod]
  rw [hsq] at hmod
  interval_cases s <;> omega

private lemma step_double {q : EQuat} (hcop : IsCoprimeEis q.u q.v)
    (hu : q.u ≠ 0) (hv : q.v ≠ 0) :
    ∃ q' : EQuat, q'.norm = 2 * q.norm ∧ IsCoprimeEis q'.u q'.v ∧
      q'.u.norm ≠ q'.v.norm ∧ q'.u ≠ 0 ∧ q'.v ≠ 0 := by
  -- For any unit ε, check q * ⟨1, ε⟩
  have hstep_prop : ∀ ε : Eis, ε.norm = 1 →
      let q' := q * ⟨1, ε⟩
      q'.norm = 2 * q.norm ∧
      (¬ (2 ∣ q'.u.a ∧ 2 ∣ q'.u.b ∧ 2 ∣ q'.v.a ∧ 2 ∣ q'.v.b) → IsCoprimeEis q'.u q'.v) ∧
      q'.u.norm - q'.v.norm = -2 * (2 * (q.u * q.v.conj * ε).a - (q.u * q.v.conj * ε).b) := by
    intro ε hε
    set q' := q * ⟨1, ε⟩
    have hqn : q'.norm = 2 * q.norm := by
      rw [equat_norm_mul]
      have h1 : (⟨1, ε⟩ : EQuat).norm = 2 := by
        simp only [EQuat.norm, Eis.norm, eis_one_a, eis_one_b]
        unfold Eis.norm at hε
        linarith
      rw [h1]; ring
    have hq'u : q'.u = q.u - q.v * ε.conj := by
      simp [q', equat_mul_u]
    have hq'v : q'.v = q.u * ε + q.v := by
      simp [q', equat_mul_v, show (1 : Eis).conj = 1 from rfl]
    have hdiff : q'.u.norm - q'.v.norm =
        -2 * (2 * (q.u * q.v.conj * ε).a - (q.u * q.v.conj * ε).b) := by
      rw [hq'u, hq'v]
      have hε1 : ε.a * ε.a - ε.a * ε.b + ε.b * ε.b - 1 = 0 := by unfold Eis.norm at hε; linarith
      simp only [Eis.norm, Eis.conj, eis_sub_a, eis_sub_b, eis_add_a, eis_add_b, eis_mul_a, eis_mul_b]
      linear_combination (q.v.a * q.v.a - q.v.a * q.v.b + q.v.b * q.v.b -
        (q.u.a * q.u.a - q.u.a * q.u.b + q.u.b * q.u.b)) * hε1
    refine ⟨hqn, fun hnd2 => ?_, hdiff⟩
    intro d hdu hdv
    obtain ⟨x, y, hbez⟩ := eis_coprime_bezout hcop
    have hεc := eis_unit_mul_conj hε
    have hd2u : d ∣ Eis.ofInt 2 * q.u := by
      have h1 : Eis.ofInt 2 * q.u = q'.u + q'.v * ε.conj := by
        rw [hq'u, hq'v]
        have h2e : Eis.ofInt 2 = 1 + 1 := by apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_one_a, eis_one_b]
        rw [h2e]
        calc (1 + 1) * q.u = q.u + q.u * (ε * ε.conj) := by rw [hεc]; ring
          _ = (q.u - q.v * ε.conj) + (q.u * ε + q.v) * ε.conj := by ring
      rw [h1]
      exact dvd_add hdu (dvd_mul_of_dvd_left hdv _)
    have hd2v : d ∣ Eis.ofInt 2 * q.v := by
      have h1 : Eis.ofInt 2 * q.v = q'.v - q'.u * ε := by
        rw [hq'u, hq'v]
        have h2e : Eis.ofInt 2 = 1 + 1 := by apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_one_a, eis_one_b]
        rw [h2e]
        calc (1 + 1) * q.v = q.v + q.v * (ε * ε.conj) := by rw [hεc]; ring
          _ = (q.u * ε + q.v) - (q.u - q.v * ε.conj) * ε := by ring
      rw [h1]
      exact dvd_sub hdv (dvd_mul_of_dvd_left hdu _)
    have hd2 : d ∣ Eis.ofInt 2 := by
      have h1 : Eis.ofInt 2 = (Eis.ofInt 2 * q.u) * x + (Eis.ofInt 2 * q.v) * y := by
        calc Eis.ofInt 2 = Eis.ofInt 2 * 1 := (mul_one _).symm
          _ = Eis.ofInt 2 * (q.u * x + q.v * y) := by rw [hbez]
          _ = (Eis.ofInt 2 * q.u) * x + (Eis.ofInt 2 * q.v) * y := by ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left hd2u x) (dvd_mul_of_dvd_left hd2v y)
    rcases hd2 with ⟨t, ht⟩
    have hdt : d.norm * t.norm = 4 := by
      rw [← eis_norm_mul, ← ht]; rfl
    have hdnn := eis_norm_nonneg d
    have htnn := eis_norm_nonneg t
    have hdne2 := eis_norm_ne_two d
    have hd_cases : d.norm = 1 ∨ d.norm = 4 := by
      have htn1 : 1 ≤ t.norm := by nlinarith
      have hle4 : d.norm ≤ 4 := by nlinarith
      interval_cases hdn : d.norm <;> omega
    rcases hd_cases with h1 | h4
    · exact h1
    · exfalso
      have ht1 : t.norm = 1 := by nlinarith
      have hd_eq : d = Eis.ofInt 2 * t.conj := by
        calc d = d * (t * t.conj) := by rw [eis_unit_mul_conj ht1, mul_one]
          _ = (d * t) * t.conj := by ring
          _ = Eis.ofInt 2 * t.conj := by rw [← ht]
      rcases hdu with ⟨s1, hs1⟩
      rcases hdv with ⟨s2, hs2⟩
      apply hnd2
      rw [hs1, hs2, hd_eq]
      refine ⟨⟨(t.conj * s1).a, ?_⟩, ⟨(t.conj * s1).b, ?_⟩, ⟨(t.conj * s2).a, ?_⟩, ⟨(t.conj * s2).b, ?_⟩⟩
      all_goals simp [Eis.ofInt, mul_assoc, eis_mul_a, eis_mul_b]
  -- Helper: check q'.u ≠ 0 ∧ q'.v ≠ 0 automatically from coprimality + norm >= 2
  have hfinish : ∀ ε : Eis, ε.norm = 1 →
      ¬ (2 ∣ (q * ⟨1, ε⟩).u.a ∧ 2 ∣ (q * ⟨1, ε⟩).u.b ∧
         2 ∣ (q * ⟨1, ε⟩).v.a ∧ 2 ∣ (q * ⟨1, ε⟩).v.b) →
      2 * (q.u * q.v.conj * ε).a - (q.u * q.v.conj * ε).b ≠ 0 →
      ∃ q' : EQuat, q'.norm = 2 * q.norm ∧ IsCoprimeEis q'.u q'.v ∧
        q'.u.norm ≠ q'.v.norm ∧ q'.u ≠ 0 ∧ q'.v ≠ 0 := by
    intro ε hε hnd2 htr
    obtain ⟨hqn, hcop', hdiff⟩ := hstep_prop ε hε
    set q' := q * ⟨1, ε⟩
    have hc := hcop' hnd2
    have hq_ge : 2 ≤ q'.norm := by
      have : 0 < q.u.norm := eis_norm_pos hu
      have : 0 < q.v.norm := eis_norm_pos hv
      have hqdef : q.norm = q.u.norm + q.v.norm := rfl
      omega
    have hu' : q'.u ≠ 0 := by
      intro h0
      have hv1 : q'.v.norm = 1 := hc q'.v (by rw [h0]; exact dvd_zero _) (dvd_refl _)
      have : q'.norm = 1 := by simp [EQuat.norm, h0, hv1]; rfl
      omega
    have hv' : q'.v ≠ 0 := by
      intro h0
      have hu1 : q'.u.norm = 1 := hc q'.u (dvd_refl _) (by rw [h0]; exact dvd_zero _)
      have : q'.norm = 1 := by simp [EQuat.norm, h0, hu1]; rfl
      omega
    exact ⟨q', hqn, hc, by omega, hu', hv'⟩
  -- Now apply 3 - 1 - 1 to ε ∈ {1, w, w2}!
  let bad2 (ε : Eis) : Prop :=
    2 ∣ (q * ⟨1, ε⟩).u.a ∧ 2 ∣ (q * ⟨1, ε⟩).u.b ∧
    2 ∣ (q * ⟨1, ε⟩).v.a ∧ 2 ∣ (q * ⟨1, ε⟩).v.b
  let badT (ε : Eis) : Prop :=
    2 * (q.u * q.v.conj * ε).a - (q.u * q.v.conj * ε).b = 0
  have h_at_most_one_bad2 : ∀ ε1 ε2 : Eis,
      (ε1 = 1 ∨ ε1 = Eis.w ∨ ε1 = Eis.w2) →
      (ε2 = 1 ∨ ε2 = Eis.w ∨ ε2 = Eis.w2) →
      ε1 ≠ ε2 → bad2 ε1 → bad2 ε2 → False := by
    intro ε1 ε2 h1 h2 hne hb1 hb2
    have hd_all : 2 ∣ q.u.a ∧ 2 ∣ q.u.b ∧ 2 ∣ q.v.a ∧ 2 ∣ q.v.b := by
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      all_goals try exact False.elim (hne rfl)
      all_goals
        rcases hb1 with ⟨h1a, h1b, _, _⟩
        rcases hb2 with ⟨h2a, h2b, _, _⟩
        simp only [equat_mul_u, Eis.conj, Eis.w, Eis.w2, eis_sub_a, eis_sub_b, eis_mul_a, eis_mul_b,
          eis_one_a, eis_one_b] at h1a h1b h2a h2b
        refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have h2u : Eis.ofInt 2 ∣ q.u := ⟨⟨q.u.a / 2, q.u.b / 2⟩, by
      apply Eis.ext <;> simp [Eis.ofInt, eis_mul_a, eis_mul_b] <;> omega⟩
    have h2v : Eis.ofInt 2 ∣ q.v := ⟨⟨q.v.a / 2, q.v.b / 2⟩, by
      apply Eis.ext <;> simp [Eis.ofInt, eis_mul_a, eis_mul_b] <;> omega⟩
    have := hcop (Eis.ofInt 2) h2u h2v
    norm_num [Eis.norm, Eis.ofInt] at this
  have h_at_most_one_badT : ∀ ε1 ε2 : Eis,
      (ε1 = 1 ∨ ε1 = Eis.w ∨ ε1 = Eis.w2) →
      (ε2 = 1 ∨ ε2 = Eis.w ∨ ε2 = Eis.w2) →
      ε1 ≠ ε2 → badT ε1 → badT ε2 → False := by
    intro ε1 ε2 h1 h2 hne ht1 ht2
    set z := q.u * q.v.conj
    have hz0 : z = 0 := by
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      all_goals try exact False.elim (hne rfl)
      all_goals
        dsimp only [badT] at ht1 ht2
        change 2 * (z * _).a - (z * _).b = 0 at ht1
        change 2 * (z * _).a - (z * _).b = 0 at ht2
        simp only [Eis.w, Eis.w2, eis_mul_a, eis_mul_b, eis_one_a, eis_one_b] at ht1 ht2
        apply Eis.ext <;> simp [eis_zero_a, eis_zero_b] <;> omega
    rcases eis_mul_eq_zero hz0 with hu0 | hvc0
    · exact hu hu0
    · apply hv
      rw [← eis_conj_conj q.v, hvc0]; rfl
  have hne1w : (1 : Eis) ≠ Eis.w := by
    intro h; have := congrArg Eis.a h; norm_num [eis_one_a, Eis.w] at this
  have hne1w2 : (1 : Eis) ≠ Eis.w2 := by
    intro h; have := congrArg Eis.a h; norm_num [eis_one_a, Eis.w2] at this
  have hneww2 : Eis.w ≠ Eis.w2 := by
    intro h; have := congrArg Eis.a h; norm_num [Eis.w, Eis.w2] at this
  by_cases h1 : ¬ bad2 1 ∧ ¬ badT 1
  · exact hfinish 1 rfl h1.1 h1.2
  · by_cases h2 : ¬ bad2 Eis.w ∧ ¬ badT Eis.w
    · exact hfinish Eis.w rfl h2.1 h2.2
    · by_cases h3 : ¬ bad2 Eis.w2 ∧ ¬ badT Eis.w2
      · exact hfinish Eis.w2 rfl h3.1 h3.2
      · exfalso
        -- Among 3 elements, each fails either bad2 or badT, so by pigeonhole two share bad2 or badT!
        have c1 : bad2 1 ∨ badT 1 :=
          Classical.or_iff_not_imp_left.mpr fun hnb => Classical.byContradiction fun hnt => h1 ⟨hnb, hnt⟩
        have c2 : bad2 Eis.w ∨ badT Eis.w :=
          Classical.or_iff_not_imp_left.mpr fun hnb => Classical.byContradiction fun hnt => h2 ⟨hnb, hnt⟩
        have c3 : bad2 Eis.w2 ∨ badT Eis.w2 :=
          Classical.or_iff_not_imp_left.mpr fun hnb => Classical.byContradiction fun hnt => h3 ⟨hnb, hnt⟩
        rcases c1 with b1 | t1 <;> rcases c2 with b2 | t2 <;> rcases c3 with b3 | t3
        · exact h_at_most_one_bad2 1 Eis.w (Or.inl rfl) (Or.inr (Or.inl rfl)) hne1w b1 b2
        · exact h_at_most_one_bad2 1 Eis.w (Or.inl rfl) (Or.inr (Or.inl rfl)) hne1w b1 b2
        · exact h_at_most_one_bad2 1 Eis.w2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hne1w2 b1 b3
        · exact h_at_most_one_badT Eis.w Eis.w2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hneww2 t2 t3
        · exact h_at_most_one_bad2 Eis.w Eis.w2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hneww2 b2 b3
        · exact h_at_most_one_badT 1 Eis.w2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hne1w2 t1 t3
        · exact h_at_most_one_badT 1 Eis.w (Or.inl rfl) (Or.inr (Or.inl rfl)) hne1w t1 t2
        · exact h_at_most_one_badT 1 Eis.w (Or.inl rfl) (Or.inr (Or.inl rfl)) hne1w t1 t2

private lemma exists_doubled (k : ℕ) {q : EQuat} (hcop : IsCoprimeEis q.u q.v)
    (hu : q.u ≠ 0) (hv : q.v ≠ 0) (hne : q.u.norm ≠ q.v.norm) :
    ∃ q' : EQuat, q'.norm = (2 ^ k : ℕ) * q.norm ∧ IsCoprimeEis q'.u q'.v ∧
      q'.u.norm ≠ q'.v.norm := by
  induction k generalizing q with
  | zero => exact ⟨q, by simp, hcop, hne⟩
  | succ k ih =>
    obtain ⟨q1, hq1n, hq1c, hq1ne, hq1u, hq1v⟩ := step_double hcop hu hv
    obtain ⟨q2, hq2n, hq2c, hq2ne⟩ := ih hq1c hq1u hq1v hq1ne
    refine ⟨q2, ?_, hq2c, hq2ne⟩
    rw [hq2n, hq1n]
    push_cast [pow_succ]
    ring

private lemma exists_coprime_eis_pair (m : ℕ) (hm : 1 ≤ m) (hm2 : m ≠ 2) (h3 : ¬ 3 ∣ m) :
    ∃ u v : Eis, IsCoprimeEis u v ∧ u.norm + v.norm = m ∧ u.norm ≠ v.norm := by
  -- Factor out powers of 2
  have hex2 : ∃ k m0 : ℕ, 1 ≤ m0 ∧ m = 2 ^ k * m0 ∧ ¬ 2 ∣ m0 := by
    by_cases h2 : 2 ∣ m
    · obtain ⟨k, m0, _, hm0, hmeq, hnd⟩ := strip_prime_pow m 2 hm Nat.prime_two h2
      exact ⟨k, m0, hm0, hmeq, hnd⟩
    · exact ⟨0, m, hm, by simp, h2⟩
  rcases hex2 with ⟨k, m0, hm0, hmeq, h2m0⟩
  have h3m0 : ¬ 3 ∣ m0 := fun hd => h3 (hmeq ▸ dvd_mul_of_dvd_right hd _)
  by_cases hm01 : m0 = 1
  · subst hm01
    cases k with
    | zero =>
      -- m = 1
      have hm1 : m = 1 := by simpa using hmeq
      subst hm1
      refine ⟨1, 0, ?_, rfl, by decide⟩
      intro d hd1 _
      rcases hd1 with ⟨t, ht⟩
      have hdt : d.norm * t.norm = 1 := by rw [← eis_norm_mul, ← ht]; rfl
      have := eis_norm_nonneg d; have := eis_norm_nonneg t
      have : 1 ≤ t.norm := by nlinarith
      nlinarith
    | succ k' =>
      cases k' with
      | zero =>
        exfalso; apply hm2; simpa using hmeq
      | succ k'' =>
        -- m = 2^(k''+2) = 2^k'' * 4; start from q4 = ⟨⟨2, 1⟩, ⟨1, 1⟩⟩ of norm 4
        let q4 : EQuat := ⟨⟨2, 1⟩, ⟨1, 1⟩⟩
        have hq4c : IsCoprimeEis q4.u q4.v := by
          intro d _ hdv
          rcases hdv with ⟨t, ht⟩
          have hdt : d.norm * t.norm = 1 := by
            rw [← eis_norm_mul, ← ht]; rfl
          have := eis_norm_nonneg d; have := eis_norm_nonneg t
          have : 1 ≤ t.norm := by nlinarith
          nlinarith
        have hq4u : q4.u ≠ 0 := by intro h; have := congrArg Eis.a h; norm_num [q4, eis_zero_a] at this
        have hq4v : q4.v ≠ 0 := by intro h; have := congrArg Eis.a h; norm_num [q4, eis_zero_a] at this
        have hq4ne : q4.u.norm ≠ q4.v.norm := by decide
        obtain ⟨q', hq'n, hq'c, hq'ne⟩ := exists_doubled k'' hq4c hq4u hq4v hq4ne
        refine ⟨q'.u, q'.v, hq'c, ?_, hq'ne⟩
        have hq4norm : q4.norm = 4 := rfl
        rw [show q'.u.norm + q'.v.norm = q'.norm from rfl, hq'n, hq4norm, hmeq]
        push_cast [pow_succ]
        ring
  · -- m0 >= 5 odd, 3 nmid m0
    obtain ⟨q0, hq0n, hq0c⟩ := exists_primitive_odd m0 hm0 h2m0 h3m0
    have hq0ne : q0.u.norm ≠ q0.v.norm := by
      intro heq
      have heven : (2 : ℤ) ∣ q0.norm := ⟨q0.u.norm, by unfold EQuat.norm; omega⟩
      rw [hq0n] at heven
      exact h2m0 (by exact_mod_cast heven)
    have hq0u : q0.u ≠ 0 := by
      intro h0
      have hv1 : q0.v.norm = 1 := hq0c q0.v (by rw [h0]; exact dvd_zero _) (dvd_refl _)
      have : q0.norm = 1 := by simp [EQuat.norm, h0, hv1]; rfl
      omega
    have hq0v : q0.v ≠ 0 := by
      intro h0
      have hu1 : q0.u.norm = 1 := hq0c q0.u (dvd_refl _) (by rw [h0]; exact dvd_zero _)
      have : q0.norm = 1 := by simp [EQuat.norm, h0, hu1]; rfl
      omega
    obtain ⟨q', hq'n, hq'c, hq'ne⟩ := exists_doubled k hq0c hq0u hq0v hq0ne
    refine ⟨q'.u, q'.v, hq'c, ?_, hq'ne⟩
    rw [show q'.u.norm + q'.v.norm = q'.norm from rfl, hq'n, hq0n, hmeq]
    push_cast
    ring

/-! ## Part 3: Bianchi Subgroup ⟨R₁, R₂, R₃, R₄⟩ and Backward Direction -/

private structure EMat where
  a : Eis
  b : Eis
  c : Eis
  d : Eis

private lemma EMat.ext {x y : EMat} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

private def eOne : EMat := ⟨1, 0, 0, 1⟩
private def eMulM (A B : EMat) : EMat :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩
private def eConjM (A : EMat) : EMat := ⟨A.a.conj, A.b.conj, A.c.conj, A.d.conj⟩
private def eSmulM (u : Eis) (A : EMat) : EMat := ⟨u * A.a, u * A.b, u * A.c, u * A.d⟩
private def eApplyM (A : EMat) (P : Eis × Eis) : Eis × Eis :=
  (A.a * P.1 + A.b * P.2, A.c * P.1 + A.d * P.2)
private def conjPair (P : Eis × Eis) : Eis × Eis := (P.1.conj, P.2.conj)

private lemma eMulM_assoc (A B C : EMat) : eMulM (eMulM A B) C = eMulM A (eMulM B C) := by
  apply EMat.ext <;> simp [eMulM] <;> ring

private lemma eMulM_one_left (A : EMat) : eMulM eOne A = A := by
  apply EMat.ext <;> simp [eOne, eMulM]

private lemma eMulM_one_right (A : EMat) : eMulM A eOne = A := by
  apply EMat.ext <;> simp [eOne, eMulM]

private lemma eApplyM_mul (A B : EMat) (P : Eis × Eis) :
    eApplyM (eMulM A B) P = eApplyM A (eApplyM B P) := by
  apply Prod.ext <;> simp [eMulM, eApplyM] <;> ring

private lemma eApplyM_smul (u : Eis) (A : EMat) (P : Eis × Eis) :
    eApplyM (eSmulM u A) P = (u * (eApplyM A P).1, u * (eApplyM A P).2) := by
  apply Prod.ext <;> simp [eSmulM, eApplyM] <;> ring

private lemma eMulM_smul_left (u : Eis) (A B : EMat) :
    eMulM (eSmulM u A) B = eSmulM u (eMulM A B) := by
  apply EMat.ext <;> simp [eSmulM, eMulM] <;> ring

private lemma eMulM_smul_right (u : Eis) (A B : EMat) :
    eMulM A (eSmulM u B) = eSmulM u (eMulM A B) := by
  apply EMat.ext <;> simp [eSmulM, eMulM] <;> ring

private def matG : Fin 5 → EMat
  | 0 => eOne
  | 1 => ⟨1, 0, Eis.lam, Eis.w⟩
  | 2 => ⟨Eis.w2, ⟨2, 1⟩, 0, 1⟩
  | 3 => ⟨1, 0, 0, Eis.w2⟩
  | 4 => eOne

private def evalBianchi : List (Fin 5) → EMat × Bool
  | [] => (eOne, false)
  | k :: w =>
    let res := evalBianchi w
    let G := if res.2 then eConjM (matG k) else matG k
    (eMulM res.1 G, !res.2)

private lemma evalBianchi_append_even (w1 w2 : List (Fin 5)) (hw2 : (evalBianchi w2).2 = false) :
    evalBianchi (w1 ++ w2) =
      (eMulM (evalBianchi w2).1 (evalBianchi w1).1, (evalBianchi w1).2) := by
  induction w1 with
  | nil =>
    exact Prod.ext (by simp [evalBianchi, eMulM_one_right]) hw2
  | cons k w1 ih =>
    simp only [List.cons_append, evalBianchi, ih]
    cases hpar : (evalBianchi w1).2 <;> simp [eMulM_assoc]

private def P0 : Fin 4 → Eis × Eis
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, -Eis.w)

private def pairB (P : Eis × Eis) : ℤ := P.1.norm + P.2.norm + 1
private def pairH (P : Eis × Eis) : ℤ := P.1.norm - P.2.norm
private def pairX (P : Eis × Eis) : ℤ := 2 * (P.1 * P.2.conj).a - (P.1 * P.2.conj).b
private def pairY (P : Eis × Eis) : ℤ := (P.1 * P.2.conj).b

private def colX : Column := fun i => if i = 3 then 2 else if i = 4 then 1 else 0
private def colY : Column := fun i => if i = 4 then 1 else 0

-- Fast linearity lemma: Hermitian form of (M * P) is a linear function of (N(u), N(v), (u*v.conj).a, (u*v.conj).b)!
private def pairH0 (P : Eis × Eis) : ℤ := P.1.norm
private def pairH1 (P : Eis × Eis) : ℤ := P.2.norm
private def pairH2 (P : Eis × Eis) : ℤ := (P.1 * P.2.conj).a
private def pairH3 (P : Eis × Eis) : ℤ := (P.1 * P.2.conj).b

private lemma pairH0_apply (M : EMat) (P : Eis × Eis) :
    pairH0 (eApplyM M P) = M.a.norm * pairH0 P + M.b.norm * pairH1 P +
      (2 * (M.a * M.b.conj).a - (M.a * M.b.conj).b) * pairH2 P +
      (-(M.a * M.b.conj).a - (M.a * M.b.conj).b) * pairH3 P := by
  simp only [pairH0, pairH1, pairH2, pairH3, eApplyM, Eis.norm, Eis.conj,
    eis_add_a, eis_add_b, eis_mul_a, eis_mul_b]
  ring

private lemma pairH1_apply (M : EMat) (P : Eis × Eis) :
    pairH1 (eApplyM M P) = M.c.norm * pairH0 P + M.d.norm * pairH1 P +
      (2 * (M.c * M.d.conj).a - (M.c * M.d.conj).b) * pairH2 P +
      (-(M.c * M.d.conj).a - (M.c * M.d.conj).b) * pairH3 P := by
  simp only [pairH0, pairH1, pairH2, pairH3, eApplyM, Eis.norm, Eis.conj,
    eis_add_a, eis_add_b, eis_mul_a, eis_mul_b]
  ring

private lemma pairH2_apply (M : EMat) (P : Eis × Eis) :
    pairH2 (eApplyM M P) = (M.a * M.c.conj).a * pairH0 P + (M.b * M.d.conj).a * pairH1 P +
      (M.a * M.d.conj + M.b * M.c.conj).a * pairH2 P +
      (-(M.a * M.d.conj).b + (M.b * M.c.conj).b - (M.b * M.c.conj).a) * pairH3 P := by
  simp only [pairH0, pairH1, pairH2, pairH3, eApplyM, Eis.norm, Eis.conj,
    eis_add_a, eis_add_b, eis_mul_a, eis_mul_b]
  ring

private lemma pairH3_apply (M : EMat) (P : Eis × Eis) :
    pairH3 (eApplyM M P) = (M.a * M.c.conj).b * pairH0 P + (M.b * M.d.conj).b * pairH1 P +
      (M.a * M.d.conj + M.b * M.c.conj).b * pairH2 P +
      ((M.a * M.d.conj).a - (M.a * M.d.conj).b - (M.b * M.c.conj).a) * pairH3 P := by
  simp only [pairH0, pairH1, pairH2, pairH3, eApplyM, Eis.norm, Eis.conj,
    eis_add_a, eis_add_b, eis_mul_a, eis_mul_b]
  ring

private lemma pair_herm_linear (M : EMat) (P0 P1 P2 P3 R : Eis × Eis)
    (h0 : pairH0 R = pairH0 P0 + pairH0 P1 + pairH0 P2 + pairH0 P3 - 2 * pairH0 P0)
    (h1 : pairH1 R = pairH1 P0 + pairH1 P1 + pairH1 P2 + pairH1 P3 - 2 * pairH1 P0)
    (h2 : pairH2 R = pairH2 P0 + pairH2 P1 + pairH2 P2 + pairH2 P3 - 2 * pairH2 P0)
    (h3 : pairH3 R = pairH3 P0 + pairH3 P1 + pairH3 P2 + pairH3 P3 - 2 * pairH3 P0) :
    pairH0 (eApplyM M R) = pairH0 (eApplyM M P0) + pairH0 (eApplyM M P1) + pairH0 (eApplyM M P2) + pairH0 (eApplyM M P3) - 2 * pairH0 (eApplyM M P0) ∧
    pairH1 (eApplyM M R) = pairH1 (eApplyM M P0) + pairH1 (eApplyM M P1) + pairH1 (eApplyM M P2) + pairH1 (eApplyM M P3) - 2 * pairH1 (eApplyM M P0) ∧
    pairH2 (eApplyM M R) = pairH2 (eApplyM M P0) + pairH2 (eApplyM M P1) + pairH2 (eApplyM M P2) + pairH2 (eApplyM M P3) - 2 * pairH2 (eApplyM M P0) ∧
    pairH3 (eApplyM M R) = pairH3 (eApplyM M P0) + pairH3 (eApplyM M P1) + pairH3 (eApplyM M P2) + pairH3 (eApplyM M P3) - 2 * pairH3 (eApplyM M P0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairH0_apply, pairH0_apply, pairH0_apply, pairH0_apply, pairH0_apply, h0, h1, h2, h3]; ring
  · rw [pairH1_apply, pairH1_apply, pairH1_apply, pairH1_apply, pairH1_apply, h0, h1, h2, h3]; ring
  · rw [pairH2_apply, pairH2_apply, pairH2_apply, pairH2_apply, pairH2_apply, h0, h1, h2, h3]; ring
  · rw [pairH3_apply, pairH3_apply, pairH3_apply, pairH3_apply, pairH3_apply, h0, h1, h2, h3]; ring

private lemma pair_herm_eq_of_eq (M : EMat) (P R : Eis × Eis)
    (h0 : pairH0 R = pairH0 P) (h1 : pairH1 R = pairH1 P)
    (h2 : pairH2 R = pairH2 P) (h3 : pairH3 R = pairH3 P) :
    pairH0 (eApplyM M R) = pairH0 (eApplyM M P) ∧
    pairH1 (eApplyM M R) = pairH1 (eApplyM M P) ∧
    pairH2 (eApplyM M R) = pairH2 (eApplyM M P) ∧
    pairH3 (eApplyM M R) = pairH3 (eApplyM M P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairH0_apply, pairH0_apply, h0, h1, h2, h3]
  · rw [pairH1_apply, pairH1_apply, h0, h1, h2, h3]
  · rw [pairH2_apply, pairH2_apply, h0, h1, h2, h3]
  · rw [pairH3_apply, pairH3_apply, h0, h1, h2, h3]

private lemma bianchi_step_single (M : EMat) (par : Bool) (k : Fin 5) (hk : k ≠ 0) :
    let Q : Fin 4 → Eis × Eis := fun i => eApplyM M (if par then conjPair (P0 i) else P0 i)
    let M' := eMulM M (if par then eConjM (matG k) else matG k)
    let Q' : Fin 4 → Eis × Eis := fun i => eApplyM M' (if !par then conjPair (P0 i) else P0 i)
    (∀ i : Fin 4,
      pairB (Q' i) = (if i.succ = k then (-1 + pairB (Q 0) + pairB (Q 1) + pairB (Q 2) + pairB (Q 3)) - 2 * pairB (Q i) else pairB (Q i)) ∧
      pairH (Q' i) = (if i.succ = k then (0 + pairH (Q 0) + pairH (Q 1) + pairH (Q 2) + pairH (Q 3)) - 2 * pairH (Q i) else pairH (Q i)) ∧
      pairX (Q' i) = (if i.succ = k then (0 + pairX (Q 0) + pairX (Q 1) + pairX (Q 2) + pairX (Q 3)) - 2 * pairX (Q i) else pairX (Q i)) ∧
      pairY (Q' i) = (if i.succ = k then (0 + pairY (Q 0) + pairY (Q 1) + pairY (Q 2) + pairY (Q 3)) - 2 * pairY (Q i) else pairY (Q i))) := by
  intro Q M' Q' i
  let A : Fin 4 → Eis × Eis := fun j => if par then conjPair (P0 j) else P0 j
  let G : EMat := if par then eConjM (matG k) else matG k
  let R : Eis × Eis := eApplyM G (if !par then conjPair (P0 i) else P0 i)
  have hQi : Q' i = eApplyM M R := by
    dsimp only [Q', M', R, G]
    exact eApplyM_mul M G _
  have hQ : ∀ j : Fin 4, Q j = eApplyM M (A j) := fun _ => rfl
  by_cases hik : i.succ = k
  · simp only [hik, ↓reduceIte]
    have hbase :
        pairH0 R = pairH0 (A 0) + pairH0 (A 1) + pairH0 (A 2) + pairH0 (A 3) - 2 * pairH0 (A i) ∧
        pairH1 R = pairH1 (A 0) + pairH1 (A 1) + pairH1 (A 2) + pairH1 (A 3) - 2 * pairH1 (A i) ∧
        pairH2 R = pairH2 (A 0) + pairH2 (A 1) + pairH2 (A 2) + pairH2 (A 3) - 2 * pairH2 (A i) ∧
        pairH3 R = pairH3 (A 0) + pairH3 (A 1) + pairH3 (A 2) + pairH3 (A 3) - 2 * pairH3 (A i) := by
      subst hik
      cases par <;> fin_cases i <;> decide
    have hlin :
        pairH0 (Q' i) = pairH0 (Q 0) + pairH0 (Q 1) + pairH0 (Q 2) + pairH0 (Q 3) - 2 * pairH0 (Q i) ∧
        pairH1 (Q' i) = pairH1 (Q 0) + pairH1 (Q 1) + pairH1 (Q 2) + pairH1 (Q 3) - 2 * pairH1 (Q i) ∧
        pairH2 (Q' i) = pairH2 (Q 0) + pairH2 (Q 1) + pairH2 (Q 2) + pairH2 (Q 3) - 2 * pairH2 (Q i) ∧
        pairH3 (Q' i) = pairH3 (Q 0) + pairH3 (Q 1) + pairH3 (Q 2) + pairH3 (Q 3) - 2 * pairH3 (Q i) := by
      rw [hQi, hQ 0, hQ 1, hQ 2, hQ 3, hQ i]
      rcases ((by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i) with rfl | rfl | rfl | rfl
      · exact pair_herm_linear M (A 0) (A 1) (A 2) (A 3) R hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2
      · have h := pair_herm_linear M (A 1) (A 0) (A 2) (A 3) R
          (by linarith [hbase.1]) (by linarith [hbase.2.1])
          (by linarith [hbase.2.2.1]) (by linarith [hbase.2.2.2])
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
      · have h := pair_herm_linear M (A 2) (A 0) (A 1) (A 3) R
          (by linarith [hbase.1]) (by linarith [hbase.2.1])
          (by linarith [hbase.2.2.1]) (by linarith [hbase.2.2.2])
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
      · have h := pair_herm_linear M (A 3) (A 0) (A 1) (A 2) R
          (by linarith [hbase.1]) (by linarith [hbase.2.1])
          (by linarith [hbase.2.2.1]) (by linarith [hbase.2.2.2])
        exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    dsimp only [pairH0, pairH1, pairH2, pairH3] at hlin
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pairB]; linarith [hlin.1, hlin.2.1]
    · simp only [pairH]; linarith [hlin.1, hlin.2.1]
    · simp only [pairX]; linarith [hlin.2.2.1, hlin.2.2.2]
    · simp only [pairY]; linarith [hlin.2.2.2]
  · simp only [hik, ↓reduceIte]
    have hbase : pairH0 R = pairH0 (A i) ∧ pairH1 R = pairH1 (A i) ∧
        pairH2 R = pairH2 (A i) ∧ pairH3 R = pairH3 (A i) := by
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hk rfl)
      all_goals
        cases par <;> fin_cases i
        all_goals first | (exfalso; exact hik rfl) | decide
    have hlin := pair_herm_eq_of_eq M (A i) R hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2
    rw [← hQi, ← hQ i] at hlin
    dsimp only [pairH0, pairH1, pairH2, pairH3] at hlin
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pairB]; linarith [hlin.1, hlin.2.1]
    · simp only [pairH]; linarith [hlin.1, hlin.2.1]
    · simp only [pairX]; linarith [hlin.2.2.1, hlin.2.2.2]
    · simp only [pairY]; linarith [hlin.2.2.2]

private lemma bianchi_columnAfter (w : List (Fin 5)) (hw : ∀ k ∈ w, k ≠ 0) :
    let res := evalBianchi w
    let Q : Fin 4 → Eis × Eis := fun i => eApplyM res.1 (if res.2 then conjPair (P0 i) else P0 i)
    columnAfter bends w 0 = -1 ∧
    columnAfter weightedHeights w 0 = 0 ∧
    columnAfter colX w 0 = 0 ∧
    columnAfter colY w 0 = 0 ∧
    ∀ i : Fin 4,
      columnAfter bends w i.succ = pairB (Q i) ∧
      columnAfter weightedHeights w i.succ = pairH (Q i) ∧
      columnAfter colX w i.succ = pairX (Q i) ∧
      columnAfter colY w i.succ = pairY (Q i) := by
  induction w with
  | nil =>
    refine ⟨rfl, rfl, rfl, rfl, fun i => ?_⟩
    fin_cases i <;> decide
  | cons k w ih =>
    have hk : k ≠ 0 := hw k List.mem_cons_self
    have hw' : ∀ x ∈ w, x ≠ 0 := fun x hx => hw x (List.mem_cons_of_mem k hx)
    obtain ⟨hb0, hh0, hx0, hy0, h4⟩ := ih hw'
    have hstep := bianchi_step_single (evalBianchi w).1 (evalBianchi w).2 k hk
    refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
    · simp [columnAfter, reflect, Function.update, hk.symm, hb0]
    · simp [columnAfter, reflect, Function.update, hk.symm, hh0]
    · simp [columnAfter, reflect, Function.update, hk.symm, hx0]
    · simp [columnAfter, reflect, Function.update, hk.symm, hy0]
    · obtain ⟨hsb, hsh, hsx, hsy⟩ := hstep i
      dsimp only at hsb hsh hsx hsy ⊢
      have hb1 : columnAfter bends w 1 = _ := (h4 0).1
      have hb2 : columnAfter bends w 2 = _ := (h4 1).1
      have hb3 : columnAfter bends w 3 = _ := (h4 2).1
      have hb4 : columnAfter bends w 4 = _ := (h4 3).1
      have hh1 : columnAfter weightedHeights w 1 = _ := (h4 0).2.1
      have hh2 : columnAfter weightedHeights w 2 = _ := (h4 1).2.1
      have hh3 : columnAfter weightedHeights w 3 = _ := (h4 2).2.1
      have hh4 : columnAfter weightedHeights w 4 = _ := (h4 3).2.1
      have hx1 : columnAfter colX w 1 = _ := (h4 0).2.2.1
      have hx2 : columnAfter colX w 2 = _ := (h4 1).2.2.1
      have hx3 : columnAfter colX w 3 = _ := (h4 2).2.2.1
      have hx4 : columnAfter colX w 4 = _ := (h4 3).2.2.1
      have hy1 : columnAfter colY w 1 = _ := (h4 0).2.2.2
      have hy2 : columnAfter colY w 2 = _ := (h4 1).2.2.2
      have hy3 : columnAfter colY w 3 = _ := (h4 2).2.2.2
      have hy4 : columnAfter colY w 4 = _ := (h4 3).2.2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [columnAfter, reflect, Function.update, evalBianchi]
        by_cases hik : i.succ = k
        · subst hik
          simp only [↓reduceDIte, ↓reduceIte] at hsb ⊢
          rw [hb0, hb1, hb2, hb3, hb4, (h4 i).1, ← hsb]
          rfl
        · simp only [hik, ↓reduceDIte, ↓reduceIte] at hsb ⊢
          rw [(h4 i).1, ← hsb]
          rfl
      · simp only [columnAfter, reflect, Function.update, evalBianchi]
        by_cases hik : i.succ = k
        · subst hik
          simp only [↓reduceDIte, ↓reduceIte] at hsh ⊢
          rw [hh0, hh1, hh2, hh3, hh4, (h4 i).2.1, ← hsh]
          rfl
        · simp only [hik, ↓reduceDIte, ↓reduceIte] at hsh ⊢
          rw [(h4 i).2.1, ← hsh]
          rfl
      · simp only [columnAfter, reflect, Function.update, evalBianchi]
        by_cases hik : i.succ = k
        · subst hik
          simp only [↓reduceDIte, ↓reduceIte] at hsx ⊢
          rw [hx0, hx1, hx2, hx3, hx4, (h4 i).2.2.1, ← hsx]
          rfl
        · simp only [hik, ↓reduceDIte, ↓reduceIte] at hsx ⊢
          rw [(h4 i).2.2.1, ← hsx]
          rfl
      · simp only [columnAfter, reflect, Function.update, evalBianchi]
        by_cases hik : i.succ = k
        · subst hik
          simp only [↓reduceDIte, ↓reduceIte] at hsy ⊢
          rw [hy0, hy1, hy2, hy3, hy4, (h4 i).2.2.2, ← hsy]
          rfl
        · simp only [hik, ↓reduceDIte, ↓reduceIte] at hsy ⊢
          rw [(h4 i).2.2.2, ← hsy]
          rfl

private def ReachableProj (M : EMat) : Prop :=
  ∃ (w : List (Fin 5)) (u : Eis),
    (∀ k ∈ w, k ≠ 0) ∧ u.norm = 1 ∧ evalBianchi w = (eSmulM u M, false)

private lemma reachable_one : ReachableProj eOne :=
  ⟨[], 1, by simp, rfl, by apply Prod.ext; apply EMat.ext <;> simp [evalBianchi, eSmulM, eOne]; rfl⟩

private lemma reachable_mul {A B : EMat} (hA : ReachableProj A) (hB : ReachableProj B) :
    ReachableProj (eMulM A B) := by
  rcases hA with ⟨wA, uA, hA0, huA, hAe⟩
  rcases hB with ⟨wB, uB, hB0, huB, hBe⟩
  refine ⟨wB ++ wA, uA * uB, ?_, by rw [eis_norm_mul, huA, huB]; rfl, ?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact hB0 k h
    · exact hA0 k h
  · have hA2 : (evalBianchi wA).2 = false := by rw [hAe]
    rw [evalBianchi_append_even wB wA hA2, hAe, hBe]
    dsimp only
    rw [eMulM_smul_left, eMulM_smul_right]
    congr 1
    apply EMat.ext <;> simp [eSmulM] <;> ring

private def matD (d : Eis) : EMat := ⟨1, 0, 0, d⟩
private def matL (z : Eis) : EMat := ⟨1, 0, z, 1⟩
private def matU (z : Eis) : EMat := ⟨1, z, 0, 1⟩

private lemma matL_mul (x y : Eis) : eMulM (matL x) (matL y) = matL (x + y) := by
  apply EMat.ext <;> simp [matL, eMulM]

private lemma matU_mul (x y : Eis) : eMulM (matU x) (matU y) = matU (x + y) := by
  apply EMat.ext <;> simp [matU, eMulM] <;> ring

private lemma reachable_Dw : ReachableProj (matD Eis.w) :=
  ⟨[3, 4], 1, by decide, rfl, rfl⟩

private lemma reachable_Dw2 : ReachableProj (matD Eis.w2) :=
  ⟨[4, 3], 1, by decide, rfl, rfl⟩

private lemma reachable_L_lam : ReachableProj (matL Eis.lam) :=
  ⟨[4, 3, 4, 1], 1, by decide, rfl, rfl⟩

private lemma reachable_L_neg_lam : ReachableProj (matL (-Eis.lam)) :=
  ⟨[1, 4, 3, 4], 1, by decide, rfl, rfl⟩

private lemma reachable_L_w_lam : ReachableProj (matL (Eis.w * Eis.lam)) := by
  have h : eMulM (eMulM (matD Eis.w) (matL Eis.lam)) (matD Eis.w2) = matL (Eis.w * Eis.lam) := rfl
  rw [← h]
  exact reachable_mul (reachable_mul reachable_Dw reachable_L_lam) reachable_Dw2

private lemma reachable_L_neg_w_lam : ReachableProj (matL (-(Eis.w * Eis.lam))) := by
  have h : eMulM (eMulM (matD Eis.w) (matL (-Eis.lam))) (matD Eis.w2) = matL (-(Eis.w * Eis.lam)) := rfl
  rw [← h]
  exact reachable_mul (reachable_mul reachable_Dw reachable_L_neg_lam) reachable_Dw2

private lemma reachable_U_w_lam : ReachableProj (matU (Eis.w * Eis.lam)) :=
  ⟨[4, 3, 2, 3], Eis.w, by decide, rfl, rfl⟩

private lemma reachable_U_neg_w_lam : ReachableProj (matU (-(Eis.w * Eis.lam))) :=
  ⟨[3, 2, 3, 4], Eis.w2, by decide, rfl, rfl⟩

private lemma reachable_U_lam : ReachableProj (matU Eis.lam) := by
  have h : eMulM (eMulM (matD Eis.w) (matU (Eis.w * Eis.lam))) (matD Eis.w2) = matU Eis.lam := rfl
  rw [← h]
  exact reachable_mul (reachable_mul reachable_Dw reachable_U_w_lam) reachable_Dw2

private lemma reachable_U_neg_lam : ReachableProj (matU (-Eis.lam)) := by
  have h : eMulM (eMulM (matD Eis.w) (matU (-(Eis.w * Eis.lam)))) (matD Eis.w2) = matU (-Eis.lam) := rfl
  rw [← h]
  exact reachable_mul (reachable_mul reachable_Dw reachable_U_neg_w_lam) reachable_Dw2

private lemma reachable_L_int_mul {z : Eis} (hp : ReachableProj (matL z))
    (hn : ReachableProj (matL (-z))) (n : ℤ) : ReachableProj (matL (Eis.ofInt n * z)) := by
  induction n using Int.induction_on with
  | zero =>
    have h0 : Eis.ofInt 0 * z = 0 := by
      have : Eis.ofInt 0 = 0 := rfl
      rw [this, zero_mul]
    rw [h0]; exact reachable_one
  | succ k ih =>
    have : Eis.ofInt (k + 1) * z = Eis.ofInt k * z + z := by
      apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_mul_a, eis_mul_b] <;> ring
    rw [this, ← matL_mul]
    exact reachable_mul ih hp
  | pred k ih =>
    have : Eis.ofInt (-k - 1) * z = Eis.ofInt (-k) * z + (-z) := by
      apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_neg_a, eis_neg_b, eis_mul_a, eis_mul_b] <;> ring
    rw [this, ← matL_mul]
    exact reachable_mul ih hn

private lemma reachable_U_int_mul {z : Eis} (hp : ReachableProj (matU z))
    (hn : ReachableProj (matU (-z))) (n : ℤ) : ReachableProj (matU (Eis.ofInt n * z)) := by
  induction n using Int.induction_on with
  | zero =>
    have h0 : Eis.ofInt 0 * z = 0 := by
      have : Eis.ofInt 0 = 0 := rfl
      rw [this, zero_mul]
    rw [h0]; exact reachable_one
  | succ k ih =>
    have : Eis.ofInt (k + 1) * z = Eis.ofInt k * z + z := by
      apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_mul_a, eis_mul_b] <;> ring
    rw [this, ← matU_mul]
    exact reachable_mul ih hp
  | pred k ih =>
    have : Eis.ofInt (-k - 1) * z = Eis.ofInt (-k) * z + (-z) := by
      apply Eis.ext <;> simp [Eis.ofInt, eis_add_a, eis_add_b, eis_neg_a, eis_neg_b, eis_mul_a, eis_mul_b] <;> ring
    rw [this, ← matU_mul]
    exact reachable_mul ih hn

private lemma reachable_L_all (k : Eis) : ReachableProj (matL (k * Eis.lam)) := by
  have hk : k * Eis.lam = Eis.ofInt k.a * Eis.lam + Eis.ofInt k.b * (Eis.w * Eis.lam) := by
    apply Eis.ext <;> simp [Eis.ofInt, Eis.w, Eis.lam, eis_add_a, eis_add_b, eis_mul_a, eis_mul_b] <;> ring
  rw [hk, ← matL_mul]
  exact reachable_mul
    (reachable_L_int_mul reachable_L_lam reachable_L_neg_lam k.a)
    (reachable_L_int_mul reachable_L_w_lam reachable_L_neg_w_lam k.b)

private lemma reachable_U_all (k : Eis) : ReachableProj (matU (k * Eis.lam)) := by
  have hk : k * Eis.lam = Eis.ofInt k.a * Eis.lam + Eis.ofInt k.b * (Eis.w * Eis.lam) := by
    apply Eis.ext <;> simp [Eis.ofInt, Eis.w, Eis.lam, eis_add_a, eis_add_b, eis_mul_a, eis_mul_b] <;> ring
  rw [hk, ← matU_mul]
  exact reachable_mul
    (reachable_U_int_mul reachable_U_lam reachable_U_neg_lam k.a)
    (reachable_U_int_mul reachable_U_w_lam reachable_U_neg_w_lam k.b)

private lemma coprime_eis_reachable :
    ∀ n : ℕ, ∀ u v : Eis, IsCoprimeEis u v → (u.norm + v.norm).toNat ≤ n →
      ∃ (M : EMat) (i : Fin 4) (ε : Eis),
        ReachableProj M ∧ ε.norm = 1 ∧ eApplyM M (P0 i) = (ε * u, ε * v) := by
  intro n
  induction n with
  | zero =>
    intro u v hcop hle
    exfalso
    have hu := eis_norm_nonneg u; have hv := eis_norm_nonneg v
    have hu0 : u = 0 := (eis_norm_eq_zero_iff u).mp (by omega)
    have hv0 : v = 0 := (eis_norm_eq_zero_iff v).mp (by omega)
    have := hcop 0 (by rw [hu0]) (by rw [hv0])
    norm_num [Eis.norm, eis_zero_a, eis_zero_b] at this
  | succ n ih =>
    intro u v hcop hle
    have hunn := eis_norm_nonneg u
    have hvnn := eis_norm_nonneg v
    by_cases hbase : u.norm + v.norm ≤ 2
    · -- Base cases: (N(u), N(v)) ∈ {(1,0), (0,1), (1,1)}
      by_cases hv0 : v = 0
      · subst hv0
        have hu1 : u.norm = 1 := hcop u (dvd_refl u) (dvd_zero u)
        exact ⟨eOne, 0, u.conj, reachable_one, by rw [eis_norm_conj, hu1], by
          apply Prod.ext
          · simp [eOne, P0, eApplyM]; rw [mul_comm, eis_unit_mul_conj hu1]
          · simp [eOne, P0, eApplyM]⟩
      · by_cases hu0 : u = 0
        · subst hu0
          have hv1 : v.norm = 1 := hcop v (dvd_zero v) (dvd_refl v)
          exact ⟨eOne, 1, v.conj, reachable_one, by rw [eis_norm_conj, hv1], by
            apply Prod.ext
            · simp [eOne, P0, eApplyM]
            · simp [eOne, P0, eApplyM]; rw [mul_comm, eis_unit_mul_conj hv1]⟩
        · have hup : 0 < u.norm := eis_norm_pos hu0
          have hvp : 0 < v.norm := eis_norm_pos hv0
          have hu1 : u.norm = 1 := by omega
          have hv1 : v.norm = 1 := by omega
          set r := v * u.conj
          have hr1 : r.norm = 1 := by rw [eis_norm_mul, eis_norm_conj, hv1, hu1]; rfl
          have hru : u.conj * v = r := mul_comm _ _
          have huuc : u.conj * u = 1 := by rw [mul_comm, eis_unit_mul_conj hu1]
          rcases eis_unit_list hr1 with h | h | h | h | h | h
          · exact ⟨eOne, 2, u.conj, reachable_one, by rw [eis_norm_conj, hu1], by
              apply Prod.ext <;> simp [eOne, P0, eApplyM, huuc, hru, h]⟩
          · refine ⟨matD Eis.w2, 3, u.conj, reachable_Dw2, by rw [eis_norm_conj, hu1], ?_⟩
            have hw2 : Eis.w2 * (-Eis.w) = -1 := rfl
            simp [matD, P0, eApplyM, huuc, hru, h, hw2]
          · exact ⟨matD Eis.w, 2, u.conj, reachable_Dw, by rw [eis_norm_conj, hu1], by
              simp [matD, P0, eApplyM, huuc, hru, h]⟩
          · refine ⟨eOne, 3, u.conj, reachable_one, by rw [eis_norm_conj, hu1], ?_⟩
            simp [eOne, P0, eApplyM, huuc, hru, h]
          · exact ⟨matD Eis.w2, 2, u.conj, reachable_Dw2, by rw [eis_norm_conj, hu1], by
              simp [matD, P0, eApplyM, huuc, hru, h]⟩
          · refine ⟨matD Eis.w, 3, u.conj, reachable_Dw, by rw [eis_norm_conj, hu1], ?_⟩
            have hw1 : Eis.w * (-Eis.w) = -Eis.w2 := rfl
            simp [matD, P0, eApplyM, huuc, hru, h, hw1]
    · -- Inductive step: u.norm + v.norm > 2
      have hbig : 2 < u.norm + v.norm := by omega
      have h0n : (0 : Eis).norm = 0 := rfl
      have hu0 : u ≠ 0 := by
        intro h0; subst h0
        have := hcop v (dvd_zero v) (dvd_refl v); omega
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have := hcop u (dvd_refl u) (dvd_zero u); omega
      by_cases huv : v.norm ≤ u.norm
      · obtain ⟨k, hk⟩ := eis_coprime_descent hcop hv0 huv hbig
        set u' := u - k * Eis.lam * v
        have hcop' : IsCoprimeEis u' v := by
          intro d hdu' hdv
          apply hcop d _ hdv
          have : u = u' + k * Eis.lam * v := by dsimp [u']; ring
          rw [this]; exact dvd_add hdu' (dvd_mul_of_dvd_right hdv _)
        have hu'nn := eis_norm_nonneg u'
        obtain ⟨M', i, ε, hM', hε, hApp⟩ := ih u' v hcop' (by omega)
        refine ⟨eMulM (matU (k * Eis.lam)) M', i, ε,
          reachable_mul (reachable_U_all k) hM', hε, ?_⟩
        rw [eApplyM_mul, hApp]
        simp only [matU, eApplyM, one_mul, zero_mul, zero_add]
        apply Prod.ext
        · dsimp [u']; ring
        · rfl
      · have hvu : u.norm ≤ v.norm := by omega
        have hcop_sym : IsCoprimeEis v u := fun d h1 h2 => hcop d h2 h1
        obtain ⟨k, hk⟩ := eis_coprime_descent hcop_sym hu0 hvu (by omega)
        set v' := v - k * Eis.lam * u
        have hcop' : IsCoprimeEis u v' := by
          intro d hdu hdv'
          apply hcop d hdu _
          have : v = v' + k * Eis.lam * u := by dsimp [v']; ring
          rw [this]; exact dvd_add hdv' (dvd_mul_of_dvd_right hdu _)
        have hv'nn := eis_norm_nonneg v'
        obtain ⟨M', i, ε, hM', hε, hApp⟩ := ih u v' hcop' (by omega)
        refine ⟨eMulM (matL (k * Eis.lam)) M', i, ε,
          reachable_mul (reachable_L_all k) hM', hε, ?_⟩
        rw [eApplyM_mul, hApp]
        simp only [matL, eApplyM, one_mul, zero_mul, add_zero]
        apply Prod.ext
        · rfl
        · dsimp [v']; ring

private lemma backward_direction {b : ℤ} (hb0 : 0 < b) (hb3 : b ≠ 3)
    (hmod : b % 3 = 0 ∨ b % 3 = 2) : occursOffPlane b := by
  set m : ℕ := (b - 1).toNat
  have hm_eq : (m : ℤ) = b - 1 := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≠ 2 := by omega
  have h3 : ¬ 3 ∣ m := by
    intro hd
    have : (3 : ℤ) ∣ (b - 1) := by rw [← hm_eq]; exact_mod_cast hd
    omega
  obtain ⟨u, v, hcop, hsum, hne⟩ := exists_coprime_eis_pair m hm1 hm2 h3
  obtain ⟨M, i, ε, hM, hε, hApp⟩ :=
    coprime_eis_reachable (u.norm + v.norm).toNat u v hcop le_rfl
  rcases hM with ⟨w, uM, hw0, huM, hwev⟩
  have hbi := bianchi_columnAfter w hw0
  obtain ⟨hb_i, hh_i, _, _⟩ := hbi.2.2.2.2 i
  rw [hwev] at hb_i hh_i
  simp only [Bool.false_eq_true, ↓reduceIte] at hb_i hh_i
  rw [eApplyM_smul, hApp] at hb_i hh_i
  refine ⟨w, i.succ, ?_, ?_⟩
  · rw [hb_i]
    simp only [pairB, eis_norm_mul, huM, hε, one_mul]
    omega
  · rw [hh_i]
    simp only [pairH, eis_norm_mul, huM, hε, one_mul]
    omega

end A046160Proof

theorem oma_root_solution : type_of% @OMA.S_oeis_a046160.main := by
  intro b
  exact ⟨A046160Proof.forward_direction,
    fun ⟨h1, h2, h3⟩ => A046160Proof.backward_direction h1 h2 h3⟩

-- Adapted from the Apache-2.0 merged proof proofs/oeis-a046160.lean (its credit lines are kept above).

theorem OMA.solution : OMA.R_oeis_a046160_R2.H2 := by
  have h := oma_root_solution
  unfold OMA.R_oeis_a046160_R2.H2
  intro b hb hmod
  clear h
  set m : ℕ := (b - 1).toNat with hmdef
  have hm_eq : (m : ℤ) = b - 1 := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≠ 2 := by omega
  have h3 : ¬ 3 ∣ m := by
    intro hd
    have h3z : (3 : ℤ) ∣ (b - 1) := by rw [← hm_eq]; exact_mod_cast hd
    omega
  obtain ⟨u, v, hcop, hsum, hne⟩ := A046160Proof.exists_coprime_eis_pair m hm1 hm2 h3
  obtain ⟨X, Y, hXY⟩ := A046160Proof.eis_coprime_bezout hcop
  have ha : u.a * X.a - u.b * X.b + (v.a * Y.a - v.b * Y.b) = 1 := congrArg A046160Proof.Eis.a hXY
  have hb' : (u.a * X.b + u.b * X.a - u.b * X.b) + (v.a * Y.b + v.b * Y.a - v.b * Y.b) = 0 := congrArg A046160Proof.Eis.b hXY
  have nu : (u.a - u.b)^2 + (u.a - u.b)*u.b + u.b^2 = u.norm := by unfold A046160Proof.Eis.norm; ring
  have nv : (v.a - v.b)^2 + (v.a - v.b)*v.b + v.b^2 = v.norm := by unfold A046160Proof.Eis.norm; ring
  refine ⟨u.a - u.b, u.b, v.a - v.b, v.b, X.a - X.b, X.b, Y.a - Y.b, Y.b, ?_, ?_, ?_, ?_⟩
  · linear_combination ha - hb'
  · linear_combination hb'
  · rw [nu, nv]; exact hne
  · rw [nu, nv]; omega
