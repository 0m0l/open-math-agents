import OMAStatements.S_mo_37632

open OMA.S_mo_37632 MvPolynomial Matrix

namespace OMA.P_mo_37632

noncomputable section

abbrev K2 : Type := AlgebraicClosure (ZMod 2)

lemma k2_two : (2 : K2) = 0 := CharP.cast_eq_zero K2 2

lemma k2_add_self (a : K2) : a + a = 0 := by
  rw [← two_mul, k2_two, zero_mul]

lemma k2_neg (a : K2) : -a = a :=
  (eq_neg_of_add_eq_zero_left (k2_add_self a)).symm

lemma k2_sub (a b : K2) : a - b = a + b := by
  rw [sub_eq_add_neg, k2_neg]

lemma k2_add_sq (a b : K2) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h : (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
  rw [h, k2_add_self, add_zero]

lemma k2_four : (4 : K2) = 0 := by
  calc (4 : K2) = 2 * 2 := by norm_num
    _ = 0 := by rw [k2_two, zero_mul]

lemma k2_six : (6 : K2) = 0 := by
  calc (6 : K2) = 2 * 3 := by norm_num
    _ = 0 := by rw [k2_two, zero_mul]

lemma k2_ten : (10 : K2) = 0 := by
  calc (10 : K2) = 2 * 5 := by norm_num
    _ = 0 := by rw [k2_two, zero_mul]

lemma k2_eq_of_add_eq_zero {a b : K2} (h : a + b = 0) : a = b := by
  have := eq_neg_of_add_eq_zero_left h
  rwa [k2_neg] at this

lemma mat_eq_of_mulVec {n : ℕ} {A B : Mat K2 n}
    (h : ∀ x : Fin n → K2, A.mulVec x = B.mulVec x) : A = B := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

lemma mulVec_single_one {n : ℕ} (M : Mat K2 n) (j : Fin n) :
    M.mulVec (Pi.single j 1) = fun i => M i j := by
  ext i; simp [Matrix.mulVec_single]

/-! ### Module 1: Zorn split octonions over K2 and Chevalley generators of G2 -/

/-- Zorn split octonion multiplication in weight-ordered basis
    0: u1, 1: v3, 2: v2, 3: e0, 4: e7, 5: u2, 6: u3, 7: v1. -/
def zornMul (x y : Fin 8 → K2) : Fin 8 → K2 :=
  ![x 3 * y 0 + y 4 * x 0 + x 2 * y 1 + x 1 * y 2,
    y 3 * x 1 + x 4 * y 1 + x 0 * y 5 + x 5 * y 0,
    y 3 * x 2 + x 4 * y 2 + x 6 * y 0 + x 0 * y 6,
    x 3 * y 3 + x 0 * y 7 + x 5 * y 2 + x 6 * y 1,
    x 4 * y 4 + x 7 * y 0 + x 2 * y 5 + x 1 * y 6,
    x 3 * y 5 + y 4 * x 5 + x 1 * y 7 + x 7 * y 1,
    x 3 * y 6 + y 4 * x 6 + x 7 * y 2 + x 2 * y 7,
    y 3 * x 7 + x 4 * y 7 + x 5 * y 6 + x 6 * y 5]

def G2 : Subgroup (SL K2 8) where
  carrier := {g | ∀ x y : Fin 8 → K2,
    g.1.mulVec (zornMul x y) = zornMul (g.1.mulVec x) (g.1.mulVec y)}
  one_mem' x y := by simp
  mul_mem' {g₁ g₂} h₁ h₂ x y := by
    show (g₁.1 * g₂.1).mulVec (zornMul x y) =
      zornMul ((g₁.1 * g₂.1).mulVec x) ((g₁.1 * g₂.1).mulVec y)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h₂ x y, h₁]
  inv_mem' {g} hg x y := by
    have hinv : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have hinvL : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have h1 := hg ((g⁻¹).1.mulVec x) ((g⁻¹).1.mulVec y)
    simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
    have h2 := congrArg ((g⁻¹).1.mulVec) h1
    simp only [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec] at h2
    exact h2.symm

def B2 : Subgroup (SL K2 8) where
  carrier := {g | g ∈ G2 ∧ ∀ i j : Fin 8, j < i → g.1 i j = 0}
  one_mem' := ⟨G2.one_mem, fun i j hij => by simp [ne_of_gt hij]⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨G2.mul_mem h₁.1 h₂.1, fun i j hij => ?_⟩
    change (g₁.1 * g₂.1) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [h₁.2 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
      rw [h₂.2 k j hjk, mul_zero]
  inv_mem' {g} hg := by
    refine ⟨G2.inv_mem hg.1, ?_⟩
    have hmul : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    have hdiag : ∀ i : Fin 8, g.1 i i ≠ 0 := by
      intro i hi
      have hdet : g.1.det = 1 := g.2
      have htri : g.1.BlockTriangular id := fun a b hab => hg.2 a b hab
      rw [Matrix.det_of_isUpperTriangular htri] at hdet
      have hprod : ∏ j : Fin 8, g.1 j j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod] at hdet
      exact zero_ne_one hdet
    intro i j hij
    suffices ∀ m : ℕ, ∀ i j : Fin 8, 7 - i.val = m → j < i → (g⁻¹).1 i j = 0 from
      this (7 - i.val) i j rfl hij
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i j hm hij
      have h0 : (g.1 * (g⁻¹).1) i j = 0 := by
        rw [hmul, Matrix.one_apply, if_neg (ne_of_gt hij)]
      rw [Matrix.mul_apply] at h0
      have hsum : (∑ k : Fin 8, g.1 i k * (g⁻¹).1 k j) = g.1 i i * (g⁻¹).1 i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          by_cases hlt : k < i
          · rw [hg.2 i k hlt, zero_mul]
          · have hik : i < k := lt_of_le_of_ne (not_lt.mp hlt) hki.symm
            have hjk : j < k := lt_trans hij hik
            have hltm : 7 - k.val < m := by omega
            rw [ih (7 - k.val) hltm k j rfl hjk, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hdiag i)

/-- Explicit 8x8 Chevalley root unipotent matrices over K2. -/
def matExpE1 (t : K2) : Mat K2 8 :=
  Matrix.of fun i j =>
    if i = j then 1
    else match i.1, j.1 with
      | 0, 1 => t | 2, 3 => t | 2, 4 => t | 3, 5 => t | 4, 5 => t | 6, 7 => t
      | 2, 5 => t ^ 2
      | _, _ => 0

def matExpE2 (t : K2) : Mat K2 8 :=
  Matrix.of fun i j =>
    if i = j then 1
    else match i.1, j.1 with
      | 1, 2 => t | 5, 6 => t
      | _, _ => 0

def matExpF1 (t : K2) : Mat K2 8 := (matExpE1 t).transpose
def matExpF2 (t : K2) : Mat K2 8 := (matExpE2 t).transpose

def matH1 (t : K2ˣ) : Mat K2 8 :=
  Matrix.diagonal ![t.1, t⁻¹.1, t.1 ^ 2, 1, 1, t⁻¹.1 ^ 2, t.1, t⁻¹.1]

def matH2 (t : K2ˣ) : Mat K2 8 :=
  Matrix.diagonal ![1, t.1, t⁻¹.1, 1, 1, t.1, t⁻¹.1, 1]

lemma det_eq_one_of_upperUni (M : Mat K2 8)
    (htri : ∀ i j : Fin 8, j < i → M i j = 0)
    (hdiag : ∀ i : Fin 8, M i i = 1) : M.det = 1 := by
  have hbt : M.BlockTriangular id := fun i j hij => htri i j hij
  rw [Matrix.det_of_isUpperTriangular hbt]
  simp [hdiag]

lemma det_matExpE1 (t : K2) : (matExpE1 t).det = 1 :=
  det_eq_one_of_upperUni _
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [matExpE1])
    (fun i => by fin_cases i <;> simp [matExpE1])

lemma det_matExpE2 (t : K2) : (matExpE2 t).det = 1 :=
  det_eq_one_of_upperUni _
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [matExpE2])
    (fun i => by fin_cases i <;> simp [matExpE2])

lemma det_matH1 (t : K2ˣ) : (matH1 t).det = 1 := by
  rw [matH1, Matrix.det_diagonal]
  simp [Fin.prod_univ_eight]

lemma det_matH2 (t : K2ˣ) : (matH2 t).det = 1 := by
  rw [matH2, Matrix.det_diagonal]
  simp [Fin.prod_univ_eight]

def expE1 (t : K2) : SL K2 8 := ⟨matExpE1 t, det_matExpE1 t⟩
def expE2 (t : K2) : SL K2 8 := ⟨matExpE2 t, det_matExpE2 t⟩
def expF1 (t : K2) : SL K2 8 := ⟨matExpF1 t, by rw [matExpF1, Matrix.det_transpose]; exact det_matExpE1 t⟩
def expF2 (t : K2) : SL K2 8 := ⟨matExpF2 t, by rw [matExpF2, Matrix.det_transpose]; exact det_matExpE2 t⟩
def h1 (t : K2ˣ) : SL K2 8 := ⟨matH1 t, det_matH1 t⟩
def h2 (t : K2ˣ) : SL K2 8 := ⟨matH2 t, det_matH2 t⟩
def hT (t₁ t₂ : K2ˣ) : SL K2 8 := h1 t₁ * h2 t₂

lemma mulVec_expE1 (t : K2) (x : Fin 8 → K2) :
    (expE1 t).1.mulVec x =
      ![x 0 + t * x 1, x 1, x 2 + t * x 3 + t * x 4 + t ^ 2 * x 5,
        x 3 + t * x 5, x 4 + t * x 5, x 5, x 6 + t * x 7, x 7] := by
  ext i; fin_cases i <;>
    simp [expE1, matExpE1, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

lemma mulVec_expE2 (t : K2) (x : Fin 8 → K2) :
    (expE2 t).1.mulVec x =
      ![x 0, x 1 + t * x 2, x 2, x 3, x 4, x 5 + t * x 6, x 6, x 7] := by
  ext i; fin_cases i <;>
    simp [expE2, matExpE2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

lemma mulVec_expF1 (t : K2) (x : Fin 8 → K2) :
    (expF1 t).1.mulVec x =
      ![x 0, t * x 0 + x 1, x 2, t * x 2 + x 3, t * x 2 + x 4,
        t ^ 2 * x 2 + t * x 3 + t * x 4 + x 5, x 6, t * x 6 + x 7] := by
  ext i; fin_cases i <;>
    simp [expF1, matExpF1, matExpE1, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

lemma mulVec_expF2 (t : K2) (x : Fin 8 → K2) :
    (expF2 t).1.mulVec x =
      ![x 0, x 1, t * x 1 + x 2, x 3, x 4, x 5, t * x 5 + x 6, x 7] := by
  ext i; fin_cases i <;>
    simp [expF2, matExpF2, matExpE2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

lemma expE1_mem_G2 (t : K2) : expE1 t ∈ G2 := by
  intro x y; ext k; apply k2_eq_of_add_eq_zero
  fin_cases k <;> (simp [mulVec_expE1, zornMul]; ring_nf; simp [k2_two]; try exact k2_add_self _)

lemma expE2_mem_G2 (t : K2) : expE2 t ∈ G2 := by
  intro x y; ext k; apply k2_eq_of_add_eq_zero
  fin_cases k <;> (simp [mulVec_expE2, zornMul]; ring_nf; simp [k2_two]; try exact k2_add_self _)

lemma expF1_mem_G2 (t : K2) : expF1 t ∈ G2 := by
  intro x y; ext k; apply k2_eq_of_add_eq_zero
  fin_cases k <;> (simp [mulVec_expF1, zornMul]; ring_nf; simp [k2_two]; try exact k2_add_self _)

lemma expF2_mem_G2 (t : K2) : expF2 t ∈ G2 := by
  intro x y; ext k; apply k2_eq_of_add_eq_zero
  fin_cases k <;> (simp [mulVec_expF2, zornMul]; ring_nf; simp [k2_two]; try exact k2_add_self _)

lemma h1_mem_G2 (t : K2ˣ) : h1 t ∈ G2 := by
  intro x y; ext k
  have ht0 : (t : K2) ≠ 0 := t.ne_zero
  fin_cases k <;>
    (simp [h1, matH1, zornMul, Matrix.mulVec_diagonal]; field_simp [ht0])

lemma h2_mem_G2 (t : K2ˣ) : h2 t ∈ G2 := by
  intro x y; ext k
  have ht0 : (t : K2) ≠ 0 := t.ne_zero
  fin_cases k <;>
    (simp [h2, matH2, zornMul, Matrix.mulVec_diagonal]; field_simp [ht0])

lemma hT_mem_G2 (t₁ t₂ : K2ˣ) : hT t₁ t₂ ∈ G2 := G2.mul_mem (h1_mem_G2 t₁) (h2_mem_G2 t₂)

def s1 : SL K2 8 := expE1 1 * expF1 1 * expE1 1
def s2 : SL K2 8 := expE2 1 * expF2 1 * expE2 1
def w0 : SL K2 8 := (s1 * s2) ^ 3

lemma s1_mem_G2 : s1 ∈ G2 := G2.mul_mem (G2.mul_mem (expE1_mem_G2 1) (expF1_mem_G2 1)) (expE1_mem_G2 1)
lemma s2_mem_G2 : s2 ∈ G2 := G2.mul_mem (G2.mul_mem (expE2_mem_G2 1) (expF2_mem_G2 1)) (expE2_mem_G2 1)
lemma w0_mem_G2 : w0 ∈ G2 := G2.pow_mem (G2.mul_mem s1_mem_G2 s2_mem_G2) 3

def expE3 (t : K2) : SL K2 8 := s2 * expE1 t * s2
def expE4 (t : K2) : SL K2 8 := s1 * expE3 t * s1
def expE5 (t : K2) : SL K2 8 := s1 * expE2 t * s1
def expE6 (t : K2) : SL K2 8 := s2 * expE5 t * s2

def expF3 (t : K2) : SL K2 8 := s2 * expF1 t * s2
def expF4 (t : K2) : SL K2 8 := s1 * expF3 t * s1
def expF5 (t : K2) : SL K2 8 := s1 * expF2 t * s1
def expF6 (t : K2) : SL K2 8 := s2 * expF5 t * s2

lemma expE3_mem_G2 (t : K2) : expE3 t ∈ G2 := G2.mul_mem (G2.mul_mem s2_mem_G2 (expE1_mem_G2 t)) s2_mem_G2
lemma expE4_mem_G2 (t : K2) : expE4 t ∈ G2 := G2.mul_mem (G2.mul_mem s1_mem_G2 (expE3_mem_G2 t)) s1_mem_G2
lemma expE5_mem_G2 (t : K2) : expE5 t ∈ G2 := G2.mul_mem (G2.mul_mem s1_mem_G2 (expE2_mem_G2 t)) s1_mem_G2
lemma expE6_mem_G2 (t : K2) : expE6 t ∈ G2 := G2.mul_mem (G2.mul_mem s2_mem_G2 (expE5_mem_G2 t)) s2_mem_G2

lemma expF3_mem_G2 (t : K2) : expF3 t ∈ G2 := G2.mul_mem (G2.mul_mem s2_mem_G2 (expF1_mem_G2 t)) s2_mem_G2
lemma expF4_mem_G2 (t : K2) : expF4 t ∈ G2 := G2.mul_mem (G2.mul_mem s1_mem_G2 (expF3_mem_G2 t)) s1_mem_G2
lemma expF5_mem_G2 (t : K2) : expF5 t ∈ G2 := G2.mul_mem (G2.mul_mem s1_mem_G2 (expF2_mem_G2 t)) s1_mem_G2
lemma expF6_mem_G2 (t : K2) : expF6 t ∈ G2 := G2.mul_mem (G2.mul_mem s2_mem_G2 (expF5_mem_G2 t)) s2_mem_G2

def permS1 : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 7 | 7 => 6

def permS2 : Fin 8 → Fin 8
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | 7 => 7

def permW0 : Fin 8 → Fin 8
  | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | 7 => 0

lemma mulVec_s1 (x : Fin 8 → K2) : s1.1.mulVec x = fun i => x (permS1 i) := by
  have h : s1.1.mulVec x = (expE1 1).1.mulVec ((expF1 1).1.mulVec ((expE1 1).1.mulVec x)) := by
    simp [s1, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_expE1, mulVec_expF1, mulVec_expE1]
  ext i; apply k2_eq_of_add_eq_zero
  fin_cases i <;> (simp [permS1]; ring_nf; simp [k2_two, k2_four, k2_six, k2_ten]; try exact k2_add_self _)

lemma mulVec_s2 (x : Fin 8 → K2) : s2.1.mulVec x = fun i => x (permS2 i) := by
  have h : s2.1.mulVec x = (expE2 1).1.mulVec ((expF2 1).1.mulVec ((expE2 1).1.mulVec x)) := by
    simp [s2, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_expE2, mulVec_expF2, mulVec_expE2]
  ext i; apply k2_eq_of_add_eq_zero
  fin_cases i <;> (simp [permS2]; ring_nf; simp [k2_two, k2_four]; try exact k2_add_self _)

lemma mulVec_w0 (x : Fin 8 → K2) : w0.1.mulVec x = fun i => x (permW0 i) := by
  have h : w0.1.mulVec x =
      s1.1.mulVec (s2.1.mulVec (s1.1.mulVec (s2.1.mulVec (s1.1.mulVec (s2.1.mulVec x))))) := by
    simp [w0, pow_succ, pow_zero, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s2, mulVec_s1, mulVec_s2, mulVec_s1, mulVec_s2, mulVec_s1]
  ext i; fin_cases i <;> rfl

lemma s1_sq : s1 * s1 = 1 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  show (s1.1 * s1.1).mulVec x = (1 : Mat K2 8).mulVec x
  rw [← Matrix.mulVec_mulVec, mulVec_s1, mulVec_s1, Matrix.one_mulVec]
  ext i; fin_cases i <;> rfl

lemma s2_sq : s2 * s2 = 1 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  show (s2.1 * s2.1).mulVec x = (1 : Mat K2 8).mulVec x
  rw [← Matrix.mulVec_mulVec, mulVec_s2, mulVec_s2, Matrix.one_mulVec]
  ext i; fin_cases i <;> rfl

lemma w0_sq : w0 * w0 = 1 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  show (w0.1 * w0.1).mulVec x = (1 : Mat K2 8).mulVec x
  rw [← Matrix.mulVec_mulVec, mulVec_w0, mulVec_w0, Matrix.one_mulVec]
  ext i; fin_cases i <;> rfl

lemma s1_val : s1.1 = Matrix.of (fun i j : Fin 8 => if permS1 i = j then (1 : K2) else 0) := by
  apply mat_eq_of_mulVec; intro x; rw [mulVec_s1]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, permS1]

lemma s2_val : s2.1 = Matrix.of (fun i j : Fin 8 => if permS2 i = j then (1 : K2) else 0) := by
  apply mat_eq_of_mulVec; intro x; rw [mulVec_s2]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, permS2]

lemma w0_val : w0.1 = Matrix.of (fun i j : Fin 8 => if permW0 i = j then (1 : K2) else 0) := by
  apply mat_eq_of_mulVec; intro x; rw [mulVec_w0]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, permW0]

lemma perm_conj_apply (p : Fin 8 → Fin 8) (hp : ∀ i, p (p i) = i)
    (P M : Mat K2 8) (hP : ∀ x, P.mulVec x = fun i => x (p i)) (i j : Fin 8) :
    (P * M * P) i j = M (p i) (p j) := by
  have h1 : ((P * M * P).mulVec (Pi.single j 1)) i = (P * M * P) i j := by
    simp [Matrix.mulVec_single]
  rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hP]
  have h2 : (fun k => Pi.single (M := fun _ => K2) j (1 : K2) (p k)) =
      Pi.single (M := fun _ => K2) (p j) (1 : K2) := by
    ext k
    by_cases hk : k = p j
    · subst hk; simp [hp]
    · have hpk : p k ≠ j := fun h => hk (by rw [← h, hp])
      simp [hk, hpk]
  rw [h2, Matrix.mulVec_single]
  simp

lemma s1_conj_apply (M : Mat K2 8) (i j : Fin 8) :
    (s1.1 * M * s1.1) i j = M (permS1 i) (permS1 j) :=
  perm_conj_apply permS1 (fun i => by fin_cases i <;> rfl) s1.1 M mulVec_s1 i j

lemma s2_conj_apply (M : Mat K2 8) (i j : Fin 8) :
    (s2.1 * M * s2.1) i j = M (permS2 i) (permS2 j) :=
  perm_conj_apply permS2 (fun i => by fin_cases i <;> rfl) s2.1 M mulVec_s2 i j

lemma w0_conj_apply (M : Mat K2 8) (i j : Fin 8) :
    (w0.1 * M * w0.1) i j = M (permW0 i) (permW0 j) :=
  perm_conj_apply permW0 (fun i => by fin_cases i <;> rfl) w0.1 M mulVec_w0 i j

lemma expE1_mem_B2 (t : K2) : expE1 t ∈ B2 :=
  ⟨expE1_mem_G2 t, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [expE1, matExpE1]⟩

lemma expE2_mem_B2 (t : K2) : expE2 t ∈ B2 :=
  ⟨expE2_mem_G2 t, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [expE2, matExpE2]⟩

lemma expE3_mem_B2 (t : K2) : expE3 t ∈ B2 :=
  ⟨expE3_mem_G2 t, fun i j hij => by
    change (s2.1 * (expE1 t).1 * s2.1) i j = 0; rw [s2_conj_apply]
    fin_cases i <;> fin_cases j <;> simp_all [expE1, matExpE1, permS2]⟩

lemma expE4_mem_B2 (t : K2) : expE4 t ∈ B2 :=
  ⟨expE4_mem_G2 t, fun i j hij => by
    change (s1.1 * (s2.1 * (expE1 t).1 * s2.1) * s1.1) i j = 0
    rw [s1_conj_apply, s2_conj_apply]
    fin_cases i <;> fin_cases j <;> simp_all [expE1, matExpE1, permS1, permS2]⟩

lemma expE5_mem_B2 (t : K2) : expE5 t ∈ B2 :=
  ⟨expE5_mem_G2 t, fun i j hij => by
    change (s1.1 * (expE2 t).1 * s1.1) i j = 0; rw [s1_conj_apply]
    fin_cases i <;> fin_cases j <;> simp_all [expE2, matExpE2, permS1]⟩

lemma expE6_mem_B2 (t : K2) : expE6 t ∈ B2 :=
  ⟨expE6_mem_G2 t, fun i j hij => by
    change (s2.1 * (s1.1 * (expE2 t).1 * s1.1) * s2.1) i j = 0
    rw [s2_conj_apply, s1_conj_apply]
    fin_cases i <;> fin_cases j <;> simp_all [expE2, matExpE2, permS1, permS2]⟩

lemma h1_mem_B2 (t : K2ˣ) : h1 t ∈ B2 :=
  ⟨h1_mem_G2 t, fun i j hij => by simp [h1, matH1, Matrix.diagonal_apply_ne _ (ne_of_gt hij)]⟩

lemma h2_mem_B2 (t : K2ˣ) : h2 t ∈ B2 :=
  ⟨h2_mem_G2 t, fun i j hij => by simp [h2, matH2, Matrix.diagonal_apply_ne _ (ne_of_gt hij)]⟩

lemma hT_mem_B2 (t₁ t₂ : K2ˣ) : hT t₁ t₂ ∈ B2 := B2.mul_mem (h1_mem_B2 t₁) (h2_mem_B2 t₂)

/-! ### Module 2: Generation, B2 factorization, Bruhat, ClosedConnected, Semisimple, BorelSubgroup -/

def ChevGen : Subgroup (SL K2 8) :=
  Subgroup.closure
    (Set.range expE1 ∪ Set.range expE2 ∪ Set.range expF1 ∪
      Set.range expF2 ∪ Set.range h1 ∪ Set.range h2)

lemma expE1_mem_ChevGen (t : K2) : expE1 t ∈ ChevGen :=
  Subgroup.subset_closure (by simp)
lemma expE2_mem_ChevGen (t : K2) : expE2 t ∈ ChevGen :=
  Subgroup.subset_closure (by simp)
lemma expF1_mem_ChevGen (t : K2) : expF1 t ∈ ChevGen :=
  Subgroup.subset_closure (by simp)
lemma expF2_mem_ChevGen (t : K2) : expF2 t ∈ ChevGen :=
  Subgroup.subset_closure (by simp)
lemma h1_mem_ChevGen (t : K2ˣ) : h1 t ∈ ChevGen :=
  Subgroup.subset_closure (by simp)
lemma h2_mem_ChevGen (t : K2ˣ) : h2 t ∈ ChevGen :=
  Subgroup.subset_closure (by simp)
lemma hT_mem_ChevGen (t₁ t₂ : K2ˣ) : hT t₁ t₂ ∈ ChevGen :=
  ChevGen.mul_mem (h1_mem_ChevGen t₁) (h2_mem_ChevGen t₂)
lemma s1_mem_ChevGen : s1 ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem (expE1_mem_ChevGen 1) (expF1_mem_ChevGen 1)) (expE1_mem_ChevGen 1)
lemma s2_mem_ChevGen : s2 ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem (expE2_mem_ChevGen 1) (expF2_mem_ChevGen 1)) (expE2_mem_ChevGen 1)
lemma expE3_mem_ChevGen (t : K2) : expE3 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s2_mem_ChevGen (expE1_mem_ChevGen t)) s2_mem_ChevGen
lemma expE4_mem_ChevGen (t : K2) : expE4 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s1_mem_ChevGen (expE3_mem_ChevGen t)) s1_mem_ChevGen
lemma expE5_mem_ChevGen (t : K2) : expE5 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s1_mem_ChevGen (expE2_mem_ChevGen t)) s1_mem_ChevGen
lemma expE6_mem_ChevGen (t : K2) : expE6 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s2_mem_ChevGen (expE5_mem_ChevGen t)) s2_mem_ChevGen
lemma expF3_mem_ChevGen (t : K2) : expF3 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s2_mem_ChevGen (expF1_mem_ChevGen t)) s2_mem_ChevGen
lemma expF4_mem_ChevGen (t : K2) : expF4 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s1_mem_ChevGen (expF3_mem_ChevGen t)) s1_mem_ChevGen
lemma expF5_mem_ChevGen (t : K2) : expF5 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s1_mem_ChevGen (expF2_mem_ChevGen t)) s1_mem_ChevGen
lemma expF6_mem_ChevGen (t : K2) : expF6 t ∈ ChevGen :=
  ChevGen.mul_mem (ChevGen.mul_mem s2_mem_ChevGen (expF5_mem_ChevGen t)) s2_mem_ChevGen

lemma ChevGen_le_G2 : ChevGen ≤ G2 := by
  rw [ChevGen, Subgroup.closure_le]
  rintro g (((((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
  · exact expE1_mem_G2 t
  · exact expE2_mem_G2 t
  · exact expF1_mem_G2 t
  · exact expF2_mem_G2 t
  · exact h1_mem_G2 t
  · exact h2_mem_G2 t

-- Explicit mulVec formulas for expE3..6, expF5, expF6, hT
lemma mulVec_expE3 (t : K2) (x : Fin 8 → K2) :
    (expE3 t).1.mulVec x =
      ![x 0 + t * x 2, x 1 + t * x 3 + t * x 4 + t ^ 2 * x 6, x 2,
        x 3 + t * x 6, x 4 + t * x 6, x 5 + t * x 7, x 6, x 7] := by
  have h : (expE3 t).1.mulVec x = s2.1.mulVec ((expE1 t).1.mulVec (s2.1.mulVec x)) := by
    simp [expE3, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s2, mulVec_expE1, mulVec_s2]
  ext i; fin_cases i <;> simp [permS2]

lemma mulVec_expE4 (t : K2) (x : Fin 8 → K2) :
    (expE4 t).1.mulVec x =
      ![x 0 + t * x 3 + t * x 4 + t ^ 2 * x 7, x 1 + t * x 5, x 2 + t * x 6,
        x 3 + t * x 7, x 4 + t * x 7, x 5, x 6, x 7] := by
  have h : (expE4 t).1.mulVec x = s1.1.mulVec ((expE3 t).1.mulVec (s1.1.mulVec x)) := by
    simp [expE4, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s1, mulVec_expE3, mulVec_s1]
  ext i; fin_cases i <;> simp [permS1] <;> ring

lemma mulVec_expE5 (t : K2) (x : Fin 8 → K2) :
    (expE5 t).1.mulVec x =
      ![x 0 + t * x 5, x 1, x 2 + t * x 7, x 3, x 4, x 5, x 6, x 7] := by
  have h : (expE5 t).1.mulVec x = s1.1.mulVec ((expE2 t).1.mulVec (s1.1.mulVec x)) := by
    simp [expE5, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s1, mulVec_expE2, mulVec_s1]
  ext i; fin_cases i <;> simp [permS1]

lemma mulVec_expE6 (t : K2) (x : Fin 8 → K2) :
    (expE6 t).1.mulVec x =
      ![x 0 + t * x 6, x 1 + t * x 7, x 2, x 3, x 4, x 5, x 6, x 7] := by
  have h : (expE6 t).1.mulVec x = s2.1.mulVec ((expE5 t).1.mulVec (s2.1.mulVec x)) := by
    simp [expE6, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s2, mulVec_expE5, mulVec_s2]
  ext i; fin_cases i <;> simp [permS2]

lemma mulVec_expF5 (t : K2) (x : Fin 8 → K2) :
    (expF5 t).1.mulVec x =
      ![x 0, x 1, x 2, x 3, x 4, t * x 0 + x 5, x 6, t * x 2 + x 7] := by
  have h : (expF5 t).1.mulVec x = s1.1.mulVec ((expF2 t).1.mulVec (s1.1.mulVec x)) := by
    simp [expF5, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s1, mulVec_expF2, mulVec_s1]
  ext i; fin_cases i <;> simp [permS1]

lemma mulVec_expF6 (t : K2) (x : Fin 8 → K2) :
    (expF6 t).1.mulVec x =
      ![x 0, x 1, x 2, x 3, x 4, x 5, t * x 0 + x 6, t * x 1 + x 7] := by
  have h : (expF6 t).1.mulVec x = s2.1.mulVec ((expF5 t).1.mulVec (s2.1.mulVec x)) := by
    simp [expF6, ← Matrix.mulVec_mulVec]
  rw [h, mulVec_s2, mulVec_expF5, mulVec_s2]
  ext i; fin_cases i <;> simp [permS2]

lemma mulVec_hT (t₁ t₂ : K2ˣ) (x : Fin 8 → K2) :
    (hT t₁ t₂).1.mulVec x =
      ![t₁.1 * x 0, t₁⁻¹.1 * t₂.1 * x 1, t₁.1 ^ 2 * t₂⁻¹.1 * x 2, x 3, x 4,
        t₁⁻¹.1 ^ 2 * t₂.1 * x 5, t₁.1 * t₂⁻¹.1 * x 6, t₁⁻¹.1 * x 7] := by
  have h : (hT t₁ t₂).1.mulVec x = (h1 t₁).1.mulVec ((h2 t₂).1.mulVec x) := by
    simp [hT, ← Matrix.mulVec_mulVec]
  rw [h]
  ext i; fin_cases i <;> simp [h1, h2, matH1, matH2, Matrix.mulVec_diagonal] <;> ring

-- Involution properties expE_k(t) * expE_k(t) = 1
lemma expE1_sq (t : K2) : expE1 t * expE1 t = 1 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, mulVec_expE1, mulVec_expE1]
  ext i; apply k2_eq_of_add_eq_zero
  fin_cases i <;> (simp; ring_nf; simp [k2_two, k2_four]; try exact k2_add_self _)

lemma expE2_sq (t : K2) : expE2 t * expE2 t = 1 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, mulVec_expE2, mulVec_expE2]
  ext i; apply k2_eq_of_add_eq_zero
  fin_cases i <;> (simp; ring_nf; simp [k2_two]; try exact k2_add_self _)

lemma expE3_sq (t : K2) : expE3 t * expE3 t = 1 := by
  calc expE3 t * expE3 t = s2 * expE1 t * (s2 * s2) * expE1 t * s2 := by simp [expE3, mul_assoc]
    _ = s2 * (expE1 t * expE1 t) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = s2 * s2 := by rw [expE1_sq, mul_one]
    _ = 1 := s2_sq

lemma expE4_sq (t : K2) : expE4 t * expE4 t = 1 := by
  calc expE4 t * expE4 t = s1 * expE3 t * (s1 * s1) * expE3 t * s1 := by simp [expE4, mul_assoc]
    _ = s1 * (expE3 t * expE3 t) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = s1 * s1 := by rw [expE3_sq, mul_one]
    _ = 1 := s1_sq

lemma expE5_sq (t : K2) : expE5 t * expE5 t = 1 := by
  calc expE5 t * expE5 t = s1 * expE2 t * (s1 * s1) * expE2 t * s1 := by simp [expE5, mul_assoc]
    _ = s1 * (expE2 t * expE2 t) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = s1 * s1 := by rw [expE2_sq, mul_one]
    _ = 1 := s1_sq

lemma expE6_sq (t : K2) : expE6 t * expE6 t = 1 := by
  calc expE6 t * expE6 t = s2 * expE5 t * (s2 * s2) * expE5 t * s2 := by simp [expE6, mul_assoc]
    _ = s2 * (expE5 t * expE5 t) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = s2 * s2 := by rw [expE5_sq, mul_one]
    _ = 1 := s2_sq

-- Zorn identity 1_O and idempotent e0 = basis 3
def e0Vec : Fin 8 → K2 := ![0, 0, 0, 1, 0, 0, 0, 0]
def e7Vec : Fin 8 → K2 := ![0, 0, 0, 0, 1, 0, 0, 0]
def oneO : Fin 8 → K2 := ![0, 0, 0, 1, 1, 0, 0, 0]

lemma zornMul_oneO_left (x : Fin 8 → K2) : zornMul oneO x = x := by
  ext i; fin_cases i <;> simp [zornMul, oneO]

lemma zornMul_oneO_right (x : Fin 8 → K2) : zornMul x oneO = x := by
  ext i; fin_cases i <;> simp [zornMul, oneO]

lemma zornMul_e0_e0 : zornMul e0Vec e0Vec = e0Vec := by
  ext i; fin_cases i <;> simp [zornMul, e0Vec]

lemma G2_fix_oneO {g : SL K2 8} (hg : g ∈ G2) : g.1.mulVec oneO = oneO := by
  have hinv : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have h1 := hg oneO ((g⁻¹).1.mulVec oneO)
  rw [zornMul_oneO_left, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
  rw [zornMul_oneO_right] at h1
  exact h1.symm

lemma zorn_quadratic (x : Fin 8 → K2) :
    zornMul x x = (x 3 + x 4) • x +
      (x 3 * x 4 + x 0 * x 7 + x 5 * x 2 + x 6 * x 1) • oneO := by
  ext i; apply k2_eq_of_add_eq_zero
  fin_cases i <;> (simp [zornMul, oneO]; ring_nf; simp [k2_two]; try exact k2_add_self _)

lemma G2_e0_props {g : SL K2 8} (hg : g ∈ G2) :
    let x := g.1.mulVec e0Vec
    x 3 + x 4 = 1 ∧ x 3 * x 4 + x 0 * x 7 + x 5 * x 2 + x 6 * x 1 = 0 := by
  intro x
  have hxx : zornMul x x = x := by
    dsimp [x]; rw [← hg e0Vec e0Vec, zornMul_e0_e0]
  have hq := zorn_quadratic x
  rw [hxx] at hq
  -- x is not a scalar multiple of oneO (else g⁻¹(x) = e0 is a scalar multiple of oneO, impossible!)
  have hnot : ∀ c : K2, x ≠ c • oneO := by
    intro c hc
    have hinvL : (g⁻¹ : SL K2 8).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h1 : (g⁻¹ : SL K2 8).1.mulVec x = (g⁻¹ : SL K2 8).1.mulVec (c • oneO) := congrArg _ hc
    change (g⁻¹ : SL K2 8).1.mulVec (g.1.mulVec e0Vec) = _ at h1
    rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec, Matrix.mulVec_smul,
      G2_fix_oneO (G2.inv_mem hg)] at h1
    have h3 := congrFun h1 3
    have h4 := congrFun h1 4
    simp [e0Vec, oneO] at h3 h4
    rw [← h4] at h3; exact one_ne_zero h3
  set t := x 3 + x 4
  set n := x 3 * x 4 + x 0 * x 7 + x 5 * x 2 + x 6 * x 1
  by_cases ht : t = 1
  · refine ⟨ht, ?_⟩
    rw [ht, one_smul] at hq
    have hn : n • oneO = 0 := by
      have h0 : x + (x + n • oneO) = x + x := congrArg (x + ·) hq.symm
      ext i
      have hi := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have hl : x i + (x i + n * oneO i) = n * oneO i := by
        rw [← add_assoc, k2_add_self, zero_add]
      rw [hl, k2_add_self] at hi; exact hi
    have h3 := congrFun hn 3
    simpa [oneO] using h3
  · exfalso
    have h1t : 1 + t ≠ 0 := fun h => ht (k2_eq_of_add_eq_zero h).symm
    apply hnot ((1 + t)⁻¹ * n)
    ext i
    have hi := congrFun hq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have hmul : (1 + t) * x i = n * oneO i := by
      apply k2_eq_of_add_eq_zero
      calc (1 + t) * x i + n * oneO i = x i + (t * x i + n * oneO i) := by ring
        _ = x i + x i := by rw [← hi]
        _ = 0 := k2_add_self _
    calc x i = (1 + t)⁻¹ * ((1 + t) * x i) := by field_simp [h1t]
      _ = (1 + t)⁻¹ * (n * oneO i) := by rw [hmul]
      _ = (1 + t)⁻¹ * n * oneO i := by ring

-- Action of SL_3 subgroup inside ChevGen on u = (x 0, x 5, x 6) and v = (x 7, x 2, x 1), fixing e0 and e7!
def uPart (x : Fin 8 → K2) : Fin 3 → K2 := ![x 0, x 5, x 6]
def vPart (x : Fin 8 → K2) : Fin 3 → K2 := ![x 7, x 2, x 1]

-- Extract 3x3 matrix of an element g ∈ G2 on (0, 5, 6)
def uIdx : Fin 3 → Fin 8 | 0 => 0 | 1 => 5 | 2 => 6

def uMat (M : Mat K2 8) : Mat K2 3 := Matrix.of fun i j => M (uIdx i) (uIdx j)

-- Basic SL_3 generators inside ChevGen, fixing e0Vec, with explicit action on uPart!
lemma expE2_fix_e0 (t : K2) : (expE2 t).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_expE2]; ext i; fin_cases i <;> simp [e0Vec]
lemma expE5_fix_e0 (t : K2) : (expE5 t).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_expE5]; ext i; fin_cases i <;> simp [e0Vec]
lemma expE6_fix_e0 (t : K2) : (expE6 t).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_expE6]; ext i; fin_cases i <;> simp [e0Vec]
lemma expF2_fix_e0 (t : K2) : (expF2 t).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_expF2]; ext i; fin_cases i <;> simp [e0Vec]
lemma expF5_fix_e0 (t : K2) : (expF5 t).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_expF5]; ext i; fin_cases i <;> simp [e0Vec]
lemma expF6_fix_e0 (t : K2) : (expF6 t).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_expF6]; ext i; fin_cases i <;> simp [e0Vec]
lemma hT_fix_e0 (t₁ t₂ : K2ˣ) : (hT t₁ t₂).1.mulVec e0Vec = e0Vec := by
  rw [mulVec_hT]; ext i; fin_cases i <;> simp [e0Vec]

-- Any element g ∈ G2 fixing e0Vec preserves U-space (0, 5, 6) and V-space (7, 2, 1)
lemma G2_fix_e0_fix_e7 {g : SL K2 8} (hg : g ∈ G2) (he0 : g.1.mulVec e0Vec = e0Vec) :
    g.1.mulVec e7Vec = e7Vec := by
  have h1 : e7Vec = oneO + e0Vec := by ext i; fin_cases i <;> simp [e7Vec, oneO, e0Vec, k2_add_self]
  rw [h1, Matrix.mulVec_add, G2_fix_oneO hg, he0]

lemma G2_fix_e0_preserves_U {g : SL K2 8} (hg : g ∈ G2) (he0 : g.1.mulVec e0Vec = e0Vec)
    (x : Fin 8 → K2) (hx : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 7 = 0) :
    let y := g.1.mulVec x
    y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 7 = 0 := by
  have hL : zornMul e0Vec x = x := by
    ext i; fin_cases i <;> simp [zornMul, e0Vec, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
  have hR : zornMul x e0Vec = 0 := by
    ext i; fin_cases i <;> simp [zornMul, e0Vec, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
  have hyL : zornMul e0Vec (g.1.mulVec x) = g.1.mulVec x := by
    rw [← he0, ← hg e0Vec x, hL]
  have hyR : zornMul (g.1.mulVec x) e0Vec = 0 := by
    rw [← he0, ← hg x e0Vec, hR, Matrix.mulVec_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrFun hyL 1; simpa [zornMul, e0Vec] using this.symm
  · have := congrFun hyL 2; simpa [zornMul, e0Vec] using this.symm
  · have := congrFun hyR 3; simpa [zornMul, e0Vec] using this
  · have := congrFun hyL 4; simpa [zornMul, e0Vec] using this.symm
  · have := congrFun hyL 7; simpa [zornMul, e0Vec] using this.symm

lemma G2_fix_e0_unique {g : SL K2 8} (hg : g ∈ G2) (he0 : g.1.mulVec e0Vec = e0Vec)
    (hu : ∀ i : Fin 3, g.1.mulVec (Pi.single (uIdx i) 1) = Pi.single (uIdx i) 1) :
    g = 1 := by
  have he7 := G2_fix_e0_fix_e7 hg he0
  have h0 := hu 0; have h5 := hu 1; have h6 := hu 2
  dsimp [uIdx] at h0 h5 h6
  have hz7 : zornMul (Pi.single (5 : Fin 8) 1) (Pi.single (6 : Fin 8) 1) = Pi.single (7 : Fin 8) 1 := by
    ext i; fin_cases i <;> simp [zornMul, Pi.single_apply]
  have hz2 : zornMul (Pi.single (6 : Fin 8) 1) (Pi.single (0 : Fin 8) 1) = Pi.single (2 : Fin 8) 1 := by
    ext i; fin_cases i <;> simp [zornMul, Pi.single_apply]
  have hz1 : zornMul (Pi.single (0 : Fin 8) 1) (Pi.single (5 : Fin 8) 1) = Pi.single (1 : Fin 8) 1 := by
    ext i; fin_cases i <;> simp [zornMul, Pi.single_apply]
  have h7 : g.1.mulVec (Pi.single 7 1) = Pi.single 7 1 := by
    rw [← hz7, hg, h5, h6, hz7]
  have h2 : g.1.mulVec (Pi.single 2 1) = Pi.single 2 1 := by
    rw [← hz2, hg, h6, h0, hz2]
  have h1 : g.1.mulVec (Pi.single 1 1) = Pi.single 1 1 := by
    rw [← hz1, hg, h0, h5, hz1]
  have h3 : g.1.mulVec (Pi.single 3 1) = Pi.single 3 1 := by
    have he : Pi.single (3 : Fin 8) (1 : K2) = e0Vec := by
      ext i; fin_cases i <;> simp [e0Vec, Pi.single_apply]
    rw [he, he0]
  have h4 : g.1.mulVec (Pi.single 4 1) = Pi.single 4 1 := by
    have he : Pi.single (4 : Fin 8) (1 : K2) = e7Vec := by
      ext i; fin_cases i <;> simp [e7Vec, Pi.single_apply]
    rw [he, he7]
  apply Subtype.ext
  ext i j
  have hj : g.1.mulVec (Pi.single j 1) = Pi.single j 1 := by
    fin_cases j <;> assumption
  have hij := congrFun hj i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hij

lemma G2_fix_e0_uMat_det {g : SL K2 8} (hg : g ∈ G2) (he0 : g.1.mulVec e0Vec = e0Vec) :
    (uMat g.1).det = 1 := by
  have he7 := G2_fix_e0_fix_e7 hg he0
  have hpres : ∀ k : Fin 3,
      let y := g.1.mulVec (Pi.single (uIdx k) 1)
      y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 7 = 0 := fun k =>
    G2_fix_e0_preserves_U hg he0 _ (by fin_cases k <;> simp [uIdx, Pi.single_apply])
  have hz : zornMul (zornMul (Pi.single (0 : Fin 8) 1) (Pi.single (5 : Fin 8) 1))
      (Pi.single (6 : Fin 8) 1) = e7Vec := by
    ext i; fin_cases i <;> simp [zornMul, e7Vec, Pi.single_apply]
  have hgz : zornMul (zornMul (g.1.mulVec (Pi.single 0 1)) (g.1.mulVec (Pi.single 5 1)))
      (g.1.mulVec (Pi.single 6 1)) = e7Vec := by
    rw [← hg (Pi.single 0 1) (Pi.single 5 1), ← hg _ (Pi.single 6 1), hz, he7]
  have hgx := congrFun hgz 4
  have hp0 := hpres 0; have hp1 := hpres 1; have hp2 := hpres 2
  dsimp [uIdx] at hp0 hp1 hp2
  simp only [mulVec_single_one] at hgx hp0 hp1 hp2
  simp only [zornMul, e7Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2,
    hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2,
    hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2.2.2.2.2] at hgx
  have hdet_eq : (uMat g.1).det =
      0 * 0 + (0 * 0 + 0 * 0 + g.1 5 0 * g.1 6 5 + g.1 6 0 * g.1 5 5) * g.1 0 6 +
        (0 * 0 + 0 * 0 + g.1 6 0 * g.1 0 5 + g.1 0 0 * g.1 6 5) * g.1 5 6 +
        (0 * 0 + 0 * 0 + g.1 0 0 * g.1 5 5 + g.1 5 0 * g.1 0 5) * g.1 6 6 := by
    rw [Matrix.det_fin_three]
    simp only [uMat, uIdx, Matrix.of_apply, k2_sub]
    ring
  have hgx' : 0 * 0 + (0 * 0 + 0 * 0 + g.1 5 0 * g.1 6 5 + g.1 6 0 * g.1 5 5) * g.1 0 6 +
      (0 * 0 + 0 * 0 + g.1 6 0 * g.1 0 5 + g.1 0 0 * g.1 6 5) * g.1 5 6 +
      (0 * 0 + 0 * 0 + g.1 0 0 * g.1 5 5 + g.1 5 0 * g.1 0 5) * g.1 6 6 = 1 := by
    simpa [mul_zero, zero_mul, zero_add, add_zero] using hgx
  rw [hdet_eq]
  exact hgx'

lemma uMat_one : uMat (1 : Mat K2 8) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uMat, uIdx, Matrix.one_apply]

lemma uMat_mul_of_fix_e0 {g₁ g₂ : SL K2 8} (hg₁ : g₁ ∈ G2) (hg₂ : g₂ ∈ G2)
    (he₁ : g₁.1.mulVec e0Vec = e0Vec) (he₂ : g₂.1.mulVec e0Vec = e0Vec) :
    uMat (g₁.1 * g₂.1) = uMat g₁.1 * uMat g₂.1 := by
  ext i j
  simp only [uMat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_eight]
  have hp := G2_fix_e0_preserves_U hg₂ he₂ (Pi.single (uIdx j) 1)
    (by fin_cases j <;> simp [uIdx])
  simp only [mulVec_single_one] at hp
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, mul_zero, add_zero, zero_add]
  fin_cases i <;> fin_cases j <;> simp [uIdx] <;> ring

-- 3x3 Gaussian elimination in SL_3(K2) using expE5, expE6, expE2, expF5, expF6, expF2, hT!
def sl3Sub : Subgroup (SL K2 8) where
  carrier := {g | g ∈ ChevGen ∧ g.1.mulVec e0Vec = e0Vec}
  one_mem' := ⟨ChevGen.one_mem, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := ⟨ChevGen.mul_mem h₁.1 h₂.1, by
    show (g₁.1 * g₂.1).mulVec e0Vec = e0Vec
    rw [← Matrix.mulVec_mulVec, h₂.2, h₁.2]⟩
  inv_mem' {g} hg := ⟨ChevGen.inv_mem hg.1, by
    have hinvL : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have h := congrArg ((g⁻¹).1.mulVec) hg.2
    rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec] at h
    exact h.symm⟩

lemma uMat_expE5 (t : K2) : uMat (expE5 t).1 = Matrix.of ![![1, t, 0], ![0, 1, 0], ![0, 0, 1]] := by
  ext i j
  have h := congrFun (mulVec_expE5 t (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx] using h

lemma uMat_expE6 (t : K2) : uMat (expE6 t).1 = Matrix.of ![![1, 0, t], ![0, 1, 0], ![0, 0, 1]] := by
  ext i j
  have h := congrFun (mulVec_expE6 t (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx] using h

lemma uMat_expE2 (t : K2) : uMat (expE2 t).1 = Matrix.of ![![1, 0, 0], ![0, 1, t], ![0, 0, 1]] := by
  ext i j
  have h := congrFun (mulVec_expE2 t (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx] using h

lemma uMat_expF5 (t : K2) : uMat (expF5 t).1 = Matrix.of ![![1, 0, 0], ![t, 1, 0], ![0, 0, 1]] := by
  ext i j
  have h := congrFun (mulVec_expF5 t (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx] using h

lemma uMat_expF6 (t : K2) : uMat (expF6 t).1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![t, 0, 1]] := by
  ext i j
  have h := congrFun (mulVec_expF6 t (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx] using h

lemma uMat_expF2 (t : K2) : uMat (expF2 t).1 = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, t, 1]] := by
  ext i j
  have h := congrFun (mulVec_expF2 t (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx] using h

lemma uMat_hT (t₁ t₂ : K2ˣ) :
    uMat (hT t₁ t₂).1 = Matrix.diagonal ![t₁.1, t₁⁻¹.1 ^ 2 * t₂.1, t₁.1 * t₂⁻¹.1] := by
  ext i j
  have h := congrFun (mulVec_hT t₁ t₂ (Pi.single (uIdx j) 1)) (uIdx i)
  rw [mulVec_single_one] at h
  fin_cases i <;> fin_cases j <;> simpa [uMat, uIdx, Matrix.diagonal] using h

-- Every upper triangular 3x3 matrix of det 1 is uMat of hT * expE5 * expE6 * expE2!
lemma sl3_upper_factor (A : Mat K2 3) (hdet : A.det = 1)
    (h10 : A 1 0 = 0) (h20 : A 2 0 = 0) (h21 : A 2 1 = 0) :
    ∃ (t₁ t₂ : K2ˣ) (y₅ y₆ y₂ : K2),
      uMat (hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂).1 = A := by
  have hprod : A 0 0 * A 1 1 * A 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    simp [h10, h20, h21] at hdet
    exact hdet
  have hd0 : A 0 0 ≠ 0 := fun h => by simp [h] at hprod
  have hd1 : A 1 1 ≠ 0 := fun h => by simp [h] at hprod
  let t₁ : K2ˣ := Units.mk0 (A 0 0) hd0
  let t₂ : K2ˣ := Units.mk0 (A 0 0 ^ 2 * A 1 1) (mul_ne_zero (pow_ne_zero 2 hd0) hd1)
  set y₅ := (A 0 0)⁻¹ * A 0 1
  set y₆ := (A 0 0)⁻¹ * (A 0 2 + A 0 1 * (A 1 1)⁻¹ * A 1 2)
  set y₂ := (A 1 1)⁻¹ * A 1 2
  refine ⟨t₁, t₂, y₅, y₆, y₂, ?_⟩
  have hm1 : hT t₁ t₂ ∈ G2 ∧ (hT t₁ t₂).1.mulVec e0Vec = e0Vec := ⟨hT_mem_G2 _ _, hT_fix_e0 _ _⟩
  have hm2 : expE5 y₅ ∈ G2 ∧ (expE5 y₅).1.mulVec e0Vec = e0Vec := ⟨expE5_mem_G2 _, expE5_fix_e0 _⟩
  have hm3 : expE6 y₆ ∈ G2 ∧ (expE6 y₆).1.mulVec e0Vec = e0Vec := ⟨expE6_mem_G2 _, expE6_fix_e0 _⟩
  have hm4 : expE2 y₂ ∈ G2 ∧ (expE2 y₂).1.mulVec e0Vec = e0Vec := ⟨expE2_mem_G2 _, expE2_fix_e0 _⟩
  have h12 : (hT t₁ t₂ * expE5 y₅).1.mulVec e0Vec = e0Vec := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hm2.2, hm1.2]
  have h123 : (hT t₁ t₂ * expE5 y₅ * expE6 y₆).1.mulVec e0Vec = e0Vec := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hm3.2, h12]
  rw [Matrix.SpecialLinearGroup.coe_mul,
    uMat_mul_of_fix_e0 (G2.mul_mem (G2.mul_mem hm1.1 hm2.1) hm3.1) hm4.1 h123 hm4.2,
    Matrix.SpecialLinearGroup.coe_mul,
    uMat_mul_of_fix_e0 (G2.mul_mem hm1.1 hm2.1) hm3.1 h12 hm3.2,
    Matrix.SpecialLinearGroup.coe_mul,
    uMat_mul_of_fix_e0 hm1.1 hm2.1 hm1.2 hm2.2,
    uMat_hT, uMat_expE5, uMat_expE6, uMat_expE2]
  have hd2 : A 2 2 = (A 0 0 * A 1 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa [mul_assoc] using hprod
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, t₁, t₂, y₅, y₆, y₂, h10, h20, h21, hd2] <;>
    (try field_simp [hd0, hd1]) <;>
    (try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]))

lemma sl3_surj (A : Mat K2 3) (hdet : A.det = 1) :
    ∃ g ∈ sl3Sub, uMat g.1 = A := by
  suffices hred : ∀ B : Mat K2 3, B.det = 1 → ∃ L ∈ sl3Sub,
      let C := uMat L.1 * B
      C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 2 1 = 0 by
    obtain ⟨L, hL, h10, h20, h21⟩ := hred A hdet
    have hLG2 : L ∈ G2 := ChevGen_le_G2 hL.1
    have hdetL : (uMat L.1).det = 1 := G2_fix_e0_uMat_det hLG2 hL.2
    have hdetC : (uMat L.1 * A).det = 1 := by rw [Matrix.det_mul, hdetL, hdet, one_mul]
    obtain ⟨t₁, t₂, y₅, y₆, y₂, hU⟩ := sl3_upper_factor (uMat L.1 * A) hdetC h10 h20 h21
    set U := hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂
    have hUsub : U ∈ sl3Sub :=
      sl3Sub.mul_mem (sl3Sub.mul_mem (sl3Sub.mul_mem ⟨hT_mem_ChevGen _ _, hT_fix_e0 _ _⟩
        ⟨expE5_mem_ChevGen _, expE5_fix_e0 _⟩) ⟨expE6_mem_ChevGen _, expE6_fix_e0 _⟩)
        ⟨expE2_mem_ChevGen _, expE2_fix_e0 _⟩
    refine ⟨L⁻¹ * U, sl3Sub.mul_mem (sl3Sub.inv_mem hL) hUsub, ?_⟩
    have hL' := sl3Sub.inv_mem hL
    have hinv : uMat (L⁻¹ : SL K2 8).1 * uMat L.1 = 1 := by
      rw [← uMat_mul_of_fix_e0 (ChevGen_le_G2 hL'.1) hLG2 hL'.2 hL.2,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, uMat_one]
    rw [Matrix.SpecialLinearGroup.coe_mul,
      uMat_mul_of_fix_e0 (ChevGen_le_G2 hL'.1) (ChevGen_le_G2 hUsub.1) hL'.2 hUsub.2,
      hU, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  intro B hdetB
  have hcol0 : B 0 0 ≠ 0 ∨ B 1 0 ≠ 0 ∨ B 2 0 ≠ 0 := by
    by_contra h; push Not at h
    rw [Matrix.det_fin_three, h.1, h.2.1, h.2.2] at hdetB
    simp at hdetB
  have hstep1 : ∃ L₁ ∈ sl3Sub, (uMat L₁.1 * B) 0 0 ≠ 0 := by
    rcases hcol0 with h0 | h1 | h2
    · refine ⟨1, sl3Sub.one_mem, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_one, uMat_one, Matrix.one_mul]; exact h0
    · by_cases h0 : B 0 0 = 0
      · refine ⟨expE5 1, ⟨expE5_mem_ChevGen 1, expE5_fix_e0 1⟩, ?_⟩
        rw [uMat_expE5, Matrix.mul_apply, Fin.sum_univ_three]
        simpa [h0] using h1
      · refine ⟨1, sl3Sub.one_mem, ?_⟩
        rw [Matrix.SpecialLinearGroup.coe_one, uMat_one, Matrix.one_mul]; exact h0
    · by_cases h0 : B 0 0 = 0
      · refine ⟨expE6 1, ⟨expE6_mem_ChevGen 1, expE6_fix_e0 1⟩, ?_⟩
        rw [uMat_expE6, Matrix.mul_apply, Fin.sum_univ_three]
        simpa [h0] using h2
      · refine ⟨1, sl3Sub.one_mem, ?_⟩
        rw [Matrix.SpecialLinearGroup.coe_one, uMat_one, Matrix.one_mul]; exact h0
  obtain ⟨L₁, hL₁, hB1_00⟩ := hstep1
  set B₁ := uMat L₁.1 * B
  set c₁ := B₁ 1 0 * (B₁ 0 0)⁻¹
  set c₂ := B₁ 2 0 * (B₁ 0 0)⁻¹
  set L₂ := expF6 c₂ * expF5 c₁ * L₁
  have hL₂ : L₂ ∈ sl3Sub :=
    sl3Sub.mul_mem (sl3Sub.mul_mem ⟨expF6_mem_ChevGen _, expF6_fix_e0 _⟩
      ⟨expF5_mem_ChevGen _, expF5_fix_e0 _⟩) hL₁
  have hF65_e0 : (expF6 c₂ * expF5 c₁).1.mulVec e0Vec = e0Vec := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, expF5_fix_e0, expF6_fix_e0]
  have huL₂ : uMat L₂.1 = uMat (expF6 c₂).1 * uMat (expF5 c₁).1 * uMat L₁.1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul,
      uMat_mul_of_fix_e0 (G2.mul_mem (expF6_mem_G2 _) (expF5_mem_G2 _)) (ChevGen_le_G2 hL₁.1) hF65_e0 hL₁.2,
      Matrix.SpecialLinearGroup.coe_mul,
      uMat_mul_of_fix_e0 (expF6_mem_G2 _) (expF5_mem_G2 _) (expF6_fix_e0 _) (expF5_fix_e0 _)]
  set B₂ := uMat L₂.1 * B
  have hB₂_eq : B₂ = uMat (expF6 c₂).1 * (uMat (expF5 c₁).1 * B₁) := by
    simp [B₂, huL₂, B₁, Matrix.mul_assoc]
  have hB₂_10 : B₂ 1 0 = 0 := by
    rw [hB₂_eq, uMat_expF6, uMat_expF5]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp [c₁, inv_mul_cancel_right₀ hB1_00, k2_add_self]
  have hB₂_20 : B₂ 2 0 = 0 := by
    rw [hB₂_eq, uMat_expF6, uMat_expF5]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp [c₂, inv_mul_cancel_right₀ hB1_00, k2_add_self]
  have hB₂_det : B₂.det = 1 := by
    rw [Matrix.det_mul, G2_fix_e0_uMat_det (ChevGen_le_G2 hL₂.1) hL₂.2, hdetB, one_mul]
  have hB₂_col1 : B₂ 1 1 ≠ 0 ∨ B₂ 2 1 ≠ 0 := by
    by_contra h; push Not at h
    rw [Matrix.det_fin_three, hB₂_10, hB₂_20, h.1, h.2] at hB₂_det
    simp at hB₂_det
  have hstep3 : ∃ L₃ ∈ sl3Sub,
      let B₃ := uMat L₃.1 * B
      B₃ 1 0 = 0 ∧ B₃ 2 0 = 0 ∧ B₃ 1 1 ≠ 0 := by
    by_cases h11 : B₂ 1 1 = 0
    · have h21 : B₂ 2 1 ≠ 0 := hB₂_col1.resolve_left (not_not.mpr h11)
      refine ⟨expE2 1 * L₂, sl3Sub.mul_mem ⟨expE2_mem_ChevGen 1, expE2_fix_e0 1⟩ hL₂, ?_⟩
      have heq : uMat (expE2 1 * L₂).1 * B = uMat (expE2 1).1 * B₂ := by
        rw [Matrix.SpecialLinearGroup.coe_mul,
          uMat_mul_of_fix_e0 (expE2_mem_G2 1) (ChevGen_le_G2 hL₂.1) (expE2_fix_e0 1) hL₂.2,
          Matrix.mul_assoc]
      rw [heq, uMat_expE2]
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hB₂_10, hB₂_20, h11, h21]
    · exact ⟨L₂, hL₂, hB₂_10, hB₂_20, h11⟩
  obtain ⟨L₃, hL₃, hB₃_10, hB₃_20, hB₃_11⟩ := hstep3
  set B₃ := uMat L₃.1 * B
  set c₃ := B₃ 2 1 * (B₃ 1 1)⁻¹
  refine ⟨expF2 c₃ * L₃, sl3Sub.mul_mem ⟨expF2_mem_ChevGen _, expF2_fix_e0 _⟩ hL₃, ?_⟩
  have heq : uMat (expF2 c₃ * L₃).1 * B = uMat (expF2 c₃).1 * B₃ := by
    rw [Matrix.SpecialLinearGroup.coe_mul,
      uMat_mul_of_fix_e0 (expF2_mem_G2 _) (ChevGen_le_G2 hL₃.1) (expF2_fix_e0 _) hL₃.2,
      Matrix.mul_assoc]
  rw [heq, uMat_expF2]
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hB₃_10]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, hB₃_10, hB₃_20]
  · simp [Matrix.mul_apply, Fin.sum_univ_three, c₃, inv_mul_cancel_right₀ hB₃_11, k2_add_self]

lemma G2_fix_e0_eq_of_uMat {g g' : SL K2 8} (hg : g ∈ G2) (hg' : g' ∈ G2)
    (he0 : g.1.mulVec e0Vec = e0Vec) (he0' : g'.1.mulVec e0Vec = e0Vec)
    (hu : uMat g'.1 = uMat g.1) : g = g' := by
  have hg'inv_e0 : (g'⁻¹ : SL K2 8).1.mulVec e0Vec = e0Vec := by
    have hL : (g'⁻¹ : SL K2 8).1 * g'.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h := congrArg ((g'⁻¹ : SL K2 8).1.mulVec) he0'
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at h; exact h.symm
  have hprod_e0 : (g'⁻¹ * g).1.mulVec e0Vec = e0Vec := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, he0, hg'inv_e0]
  have hinv : g'⁻¹ * g = 1 := by
    apply G2_fix_e0_unique (G2.mul_mem (G2.inv_mem hg') hg) hprod_e0
    intro i
    have h1 : uMat (g'⁻¹ * g).1 = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul,
        uMat_mul_of_fix_e0 (G2.inv_mem hg') hg hg'inv_e0 he0, ← hu,
        ← uMat_mul_of_fix_e0 (G2.inv_mem hg') hg' hg'inv_e0 he0',
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, uMat_one]
    have hpres := G2_fix_e0_preserves_U (G2.mul_mem (G2.inv_mem hg') hg) hprod_e0
      (Pi.single (uIdx i) 1) (by fin_cases i <;> simp [uIdx])
    have h1' : ∀ a : Fin 3, (g'⁻¹ * g).1 (uIdx a) (uIdx i) = (1 : Mat K2 3) a i := fun a =>
      congrFun (congrFun h1 a) i
    ext k
    rw [mulVec_single_one]
    fin_cases k
    · have := h1' 0; fin_cases i <;> simpa [uIdx, Matrix.one_apply] using this
    · simpa [show (1 : Fin 8) ≠ uIdx i by fin_cases i <;> decide, mulVec_single_one] using hpres.1
    · simpa [show (2 : Fin 8) ≠ uIdx i by fin_cases i <;> decide, mulVec_single_one] using hpres.2.1
    · simpa [show (3 : Fin 8) ≠ uIdx i by fin_cases i <;> decide, mulVec_single_one] using hpres.2.2.1
    · simpa [show (4 : Fin 8) ≠ uIdx i by fin_cases i <;> decide, mulVec_single_one] using hpres.2.2.2.1
    · have := h1' 1; fin_cases i <;> simpa [uIdx, Matrix.one_apply] using this
    · have := h1' 2; fin_cases i <;> simpa [uIdx, Matrix.one_apply] using this
    · simpa [show (7 : Fin 8) ≠ uIdx i by fin_cases i <;> decide, mulVec_single_one] using hpres.2.2.2.2
  exact (eq_of_inv_mul_eq_one hinv).symm

lemma G2_fix_e0_mem_ChevGen {g : SL K2 8} (hg : g ∈ G2) (he0 : g.1.mulVec e0Vec = e0Vec) :
    g ∈ sl3Sub := by
  obtain ⟨g', hg', hu⟩ := sl3_surj (uMat g.1) (G2_fix_e0_uMat_det hg he0)
  have hgg' := G2_fix_e0_eq_of_uMat hg (ChevGen_le_G2 hg'.1) he0 hg'.2 hu
  rwa [hgg']

-- Helper: SL_3 transitivity on nonzero u-vectors AND nonzero v-vectors!
lemma sl3_move_u_to_e1 (u₀ u₁ u₂ : K2) (h : u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0) :
    ∃ g ∈ sl3Sub,
      ∀ x : Fin 8 → K2, x 0 = u₀ → x 5 = u₁ → x 6 = u₂ →
        (g.1.mulVec x) 0 = 0 ∧ (g.1.mulVec x) 5 = 1 ∧ (g.1.mulVec x) 6 = 0 := by
  -- Construct invertible 3x3 matrix M with det 1 sending (u₀, u₁, u₂) ↦ (0, 1, 0),
  -- equivalently M⁻¹ has col 1 = (u₀, u₁, u₂)!
  have hex : ∃ M : Mat K2 3, M.det = 1 ∧ M.mulVec ![u₀, u₁, u₂] = ![0, 1, 0] := by
    rcases h with h0 | h1 | h2
    · -- M⁻¹ has cols ![0, 1, 0], ![u₀, u₁, u₂], ![0, 0, u₀⁻¹] -> det = u₀ * u₀⁻¹ = 1!
      let N : Mat K2 3 := ![![0, u₀, 0], ![1, u₁, 0], ![0, u₂, u₀⁻¹]]
      have hdetN : N.det = 1 := by rw [Matrix.det_fin_three]; simp [N, k2_neg, mul_inv_cancel₀ h0]
      let M := N.adjugate
      have hMN : M * N = 1 := by rw [Matrix.adjugate_mul, hdetN, one_smul]
      refine ⟨M, by rw [Matrix.det_adjugate, hdetN, one_pow], ?_⟩
      have hcol : N.mulVec ![0, 1, 0] = ![u₀, u₁, u₂] := by
        ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [← hcol, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    · let N : Mat K2 3 := ![![1, u₀, 0], ![0, u₁, 0], ![0, u₂, u₁⁻¹]]
      have hdetN : N.det = 1 := by rw [Matrix.det_fin_three]; simp [N, k2_neg, mul_inv_cancel₀ h1]
      let M := N.adjugate
      have hMN : M * N = 1 := by rw [Matrix.adjugate_mul, hdetN, one_smul]
      refine ⟨M, by rw [Matrix.det_adjugate, hdetN, one_pow], ?_⟩
      have hcol : N.mulVec ![0, 1, 0] = ![u₀, u₁, u₂] := by
        ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [← hcol, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    · let N : Mat K2 3 := ![![1, u₀, 0], ![0, u₁, u₂⁻¹], ![0, u₂, 0]]
      have hdetN : N.det = 1 := by
        rw [Matrix.det_fin_three]; simp [N, k2_neg, inv_mul_cancel₀ h2]
      let M := N.adjugate
      have hMN : M * N = 1 := by rw [Matrix.adjugate_mul, hdetN, one_smul]
      refine ⟨M, by rw [Matrix.det_adjugate, hdetN, one_pow], ?_⟩
      have hcol : N.mulVec ![0, 1, 0] = ![u₀, u₁, u₂] := by
        ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [← hcol, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  obtain ⟨M, hdetM, hMv⟩ := hex
  obtain ⟨g, hg, hu⟩ := sl3_surj M hdetM
  refine ⟨g, hg, fun x hx0 hx5 hx6 => ?_⟩
  -- For g ∈ sl3Sub, (g.mulVec x) at (0, 5, 6) depends ONLY on x at (0, 5, 6)!
  -- Because g fixes e0, e7 AND preserves V-space (7, 2, 1)!
  have hV : ∀ j : Fin 8, (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 7) →
      g.1 0 j = 0 ∧ g.1 5 j = 0 ∧ g.1 6 j = 0 := by
    intro j hj
    have hV_spec : ∀ y : Fin 8 → K2, (y 0 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0) →
        let z := g.1.mulVec y; z 0 = 0 ∧ z 5 = 0 ∧ z 6 = 0 := by
      intro y hy
      have hL : zornMul e0Vec y = 0 := by
        ext i; fin_cases i <;> simp [zornMul, e0Vec, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2]
      have hzL : zornMul e0Vec (g.1.mulVec y) = 0 := by
        rw [← hg.2, ← ChevGen_le_G2 hg.1 e0Vec y, hL, Matrix.mulVec_zero]
      refine ⟨?_, ?_, ?_⟩
      · have := congrFun hzL 0; simpa [zornMul, e0Vec] using this
      · have := congrFun hzL 5; simpa [zornMul, e0Vec] using this
      · have := congrFun hzL 6; simpa [zornMul, e0Vec] using this
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · simpa [Matrix.mulVec_single] using hV_spec (Pi.single 1 1) (by simp [Pi.single_apply])
    · simpa [Matrix.mulVec_single] using hV_spec (Pi.single 2 1) (by simp [Pi.single_apply])
    · have h3 := hg.2
      refine ⟨by simpa [e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congrFun h3 0,
        by simpa [e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congrFun h3 5,
        by simpa [e0Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congrFun h3 6⟩
    · have h4 := G2_fix_e0_fix_e7 (ChevGen_le_G2 hg.1) hg.2
      refine ⟨by simpa [e7Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congrFun h4 0,
        by simpa [e7Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congrFun h4 5,
        by simpa [e7Vec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] using congrFun h4 6⟩
    · simpa [Matrix.mulVec_single] using hV_spec (Pi.single 7 1) (by simp [Pi.single_apply])
  have hrow : ∀ i : Fin 3, (g.1.mulVec x) (uIdx i) = (M.mulVec ![u₀, u₁, u₂]) i := by
    intro i
    rw [← hu, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three]
    have h1 := hV 1 (Or.inl rfl); have h2 := hV 2 (Or.inr (Or.inl rfl))
    have h3 := hV 3 (Or.inr (Or.inr (Or.inl rfl))); have h4 := hV 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have h7 := hV 7 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    fin_cases i <;>
      simp [uMat, uIdx, hx0, hx5, hx6, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
        h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h7.1, h7.2.1, h7.2.2]
  refine ⟨by simpa [uIdx, hMv] using hrow 0, by simpa [uIdx, hMv] using hrow 1,
    by simpa [uIdx, hMv] using hrow 2⟩

-- Transitivity of ChevGen on {g(e0) : g ∈ G2}, hence G2 = ChevGen!
lemma G2_eq_ChevGen (g : SL K2 8) (hg : g ∈ G2) : g ∈ ChevGen := by
  -- First reduce to moving x = g(e0) to e0 by left multiplication by ChevGen!
  suffices hmove : ∀ h ∈ G2, ∃ c ∈ ChevGen, (c * h).1.mulVec e0Vec = e0Vec by
    obtain ⟨c, hc, hce⟩ := hmove g hg
    have hcg : c * g ∈ sl3Sub := G2_fix_e0_mem_ChevGen (G2.mul_mem (ChevGen_le_G2 hc) hg) hce
    have : g = c⁻¹ * (c * g) := by simp
    rw [this]; exact ChevGen.mul_mem (ChevGen.inv_mem hc) hcg.1
  -- Step A3: from a = 1, b = 0, u = 0 to e0!
  have hStepA3 : ∀ h ∈ G2, (h.1.mulVec e0Vec) 3 = 1 → (h.1.mulVec e0Vec) 4 = 0 →
      (h.1.mulVec e0Vec) 0 = 0 → (h.1.mulVec e0Vec) 5 = 0 → (h.1.mulVec e0Vec) 6 = 0 →
      ∃ c ∈ ChevGen, (c * h).1.mulVec e0Vec = e0Vec := by
    intro h hh h3 h4 h0 h5 h6
    set x := h.1.mulVec e0Vec
    by_cases hv : x 7 = 0 ∧ x 2 = 0 ∧ x 1 = 0
    · refine ⟨1, ChevGen.one_mem, ?_⟩
      rw [one_mul]
      ext i; fin_cases i <;>
        (try exact h0) <;> (try exact h3) <;> (try exact h4) <;> (try exact h5) <;> (try exact h6) <;>
        (try exact hv.1) <;> (try exact hv.2.1) <;> (try exact hv.2.2)
    · have huw : (w0.1.mulVec x) 0 ≠ 0 ∨ (w0.1.mulVec x) 5 ≠ 0 ∨ (w0.1.mulVec x) 6 ≠ 0 := by
        rw [mulVec_w0]; simp only [permW0]
        by_contra hc; push Not at hc; exact hv ⟨hc.1, hc.2.1, hc.2.2⟩
      obtain ⟨s, hs, hsu⟩ := sl3_move_u_to_e1 _ _ _ huw
      have hw0c : w0 ∈ ChevGen := ChevGen.pow_mem (ChevGen.mul_mem s1_mem_ChevGen s2_mem_ChevGen) 3
      set y := (s * w0 * h).1.mulVec e0Vec
      have hy_eq : y = s.1.mulVec (w0.1.mulVec x) := by
        simp [y, x, ← Matrix.mulVec_mulVec]
      have hyu := hsu (w0.1.mulVec x) rfl rfl rfl
      rw [← hy_eq] at hyu
      -- Also s fixes e7Vec and e0Vec, and w0*x has v = 0, a = 0, b = 1, so y has a = 0, b = 1, v = 0, u = (0,1,0)!
      have hwx : w0.1.mulVec x = ![(x 7), 0, 0, 0, 1, (x 2), (x 1), 0] := by
        rw [mulVec_w0]; ext i; fin_cases i <;> simp [permW0, h0, h3, h4, h5, h6, x]
      have hy_vec : y = ![0, 0, 0, 0, 1, 1, 0, 0] := by
        have hdecomp : w0.1.mulVec x = e7Vec + (x 7 • Pi.single 0 1 + x 2 • Pi.single 5 1 + x 1 • Pi.single 6 1) := by
          rw [hwx]; ext i; fin_cases i <;> simp [e7Vec, Pi.single_apply]
        have hU : ∀ z : Fin 8 → K2, (z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 4 = 0 ∧ z 7 = 0) →
            (s.1.mulVec z) 1 = 0 ∧ (s.1.mulVec z) 2 = 0 ∧ (s.1.mulVec z) 3 = 0 ∧
            (s.1.mulVec z) 4 = 0 ∧ (s.1.mulVec z) 7 = 0 :=
          G2_fix_e0_preserves_U (ChevGen_le_G2 hs.1) hs.2
        have hup := hU (x 7 • Pi.single 0 1 + x 2 • Pi.single 5 1 + x 1 • Pi.single 6 1)
          (by simp [Pi.single_apply])
        have hse7 := G2_fix_e0_fix_e7 (ChevGen_le_G2 hs.1) hs.2
        have hy_vec0 : y 0 = 0 := hyu.1
        have hy_vec5 : y 5 = 1 := hyu.2.1
        have hy_vec6 : y 6 = 0 := hyu.2.2
        have hyeq2 : y = e7Vec + s.1.mulVec (x 7 • Pi.single 0 1 + x 2 • Pi.single 5 1 + x 1 • Pi.single 6 1) := by
          rw [hy_eq, hdecomp, Matrix.mulVec_add, hse7]
        ext i; fin_cases i
        · exact hy_vec0
        · rw [hyeq2]; simp [e7Vec, hup.1]
        · rw [hyeq2]; simp [e7Vec, hup.2.1]
        · rw [hyeq2]; simp [e7Vec, hup.2.2.1]
        · rw [hyeq2]; simp [e7Vec, hup.2.2.2.1]
        · exact hy_vec5
        · exact hy_vec6
        · rw [hyeq2]; simp [e7Vec, hup.2.2.2.2]
      -- Now apply expF1 1 to y = ![0,0,0,0,1,1,0,0] -> ![0,0,0,0,1,0,0,0] = e7Vec, then s1 -> e0Vec!!
      refine ⟨s1 * expF1 1 * s * w0,
        ChevGen.mul_mem (ChevGen.mul_mem (ChevGen.mul_mem s1_mem_ChevGen (expF1_mem_ChevGen 1)) hs.1) hw0c, ?_⟩
      have hcomp : (s1 * expF1 1 * s * w0 * h).1.mulVec e0Vec = s1.1.mulVec ((expF1 1).1.mulVec y) := by
        simp [y, ← Matrix.mulVec_mulVec, mul_assoc]
      rw [hcomp, hy_vec, mulVec_expF1, mulVec_s1]
      ext i; fin_cases i <;> simp [permS1, e0Vec, k2_add_self]
  -- Step A2: from a = 1, b = 0 (with arbitrary u, v) to e0!
  have hStepA2 : ∀ h ∈ G2, (h.1.mulVec e0Vec) 3 = 1 → (h.1.mulVec e0Vec) 4 = 0 →
      ∃ c ∈ ChevGen, (c * h).1.mulVec e0Vec = e0Vec := by
    intro h hh h3 h4
    set x := h.1.mulVec e0Vec
    by_cases hu : x 0 = 0 ∧ x 5 = 0 ∧ x 6 = 0
    · exact hStepA3 h hh h3 h4 hu.1 hu.2.1 hu.2.2
    · have hu' : x 0 ≠ 0 ∨ x 5 ≠ 0 ∨ x 6 ≠ 0 := by
        by_contra hc; push Not at hc; exact hu ⟨hc.1, hc.2.1, hc.2.2⟩
      obtain ⟨s, hs, hsu⟩ := sl3_move_u_to_e1 (x 0) (x 5) (x 6) hu'
      set h₁ := s * h
      have hh₁ : h₁ ∈ G2 := G2.mul_mem (ChevGen_le_G2 hs.1) hh
      have hyu := hsu x rfl rfl rfl
      set y := h₁.1.mulVec e0Vec
      have hy_eq : y = s.1.mulVec x := by simp [y, h₁, x, ← Matrix.mulVec_mulVec]
      rw [← hy_eq] at hyu
      -- s fixes 3 and 4 coordinates? WAIT: check if s ∈ sl3Sub preserves a=1, b=0!
      -- YES! Because s preserves U-space (0,5,6), V-space (7,2,1), e0Vec (3), e7Vec (4)!
      set uVec : Fin 8 → K2 := ![x 0, 0, 0, 0, 0, x 5, x 6, 0]
      set vVec : Fin 8 → K2 := ![0, x 1, x 2, 0, 0, 0, 0, x 7]
      have hdecomp : x = e0Vec + uVec + vVec := by
        ext i; fin_cases i <;> simp [e0Vec, uVec, vVec, h3, h4]
      have hU := G2_fix_e0_preserves_U (ChevGen_le_G2 hs.1) hs.2 uVec (by simp [uVec])
      have hV34 : ∀ z : Fin 8 → K2, (z 0 = 0 ∧ z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0) →
          (s.1.mulVec z) 3 = 0 ∧ (s.1.mulVec z) 4 = 0 := by
        intro z hz
        have hL : zornMul e0Vec z = 0 := by
          ext i; fin_cases i <;> simp [zornMul, e0Vec, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
        have hR : zornMul z e0Vec = z := by
          ext i; fin_cases i <;> simp [zornMul, e0Vec, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
        have hzL : zornMul e0Vec (s.1.mulVec z) = 0 := by
          rw [← hs.2, ← ChevGen_le_G2 hs.1 e0Vec z, hL, Matrix.mulVec_zero]
        have hzR : zornMul (s.1.mulVec z) e0Vec = s.1.mulVec z := by
          rw [← hs.2, ← ChevGen_le_G2 hs.1 z e0Vec, hR]
        exact ⟨by simpa [zornMul, e0Vec] using congrFun hzL 3,
          by simpa [zornMul, e0Vec] using (congrFun hzR 4).symm⟩
      have hV := hV34 vVec (by simp [vVec])
      have hy_decomp : y = e0Vec + s.1.mulVec uVec + s.1.mulVec vVec := by
        rw [hy_eq, hdecomp, Matrix.mulVec_add, Matrix.mulVec_add, hs.2]
      have hy3 : y 3 = 1 := by
        have := congrFun hy_decomp 3
        simp only [Pi.add_apply] at this
        rw [this, hU.2.2.1, hV.1]; simp [e0Vec]
      have hy4 : y 4 = 0 := by
        have := congrFun hy_decomp 4
        simp only [Pi.add_apply] at this
        rw [this, hU.2.2.2.1, hV.2]; simp [e0Vec]
      have hy_prop := G2_e0_props hh₁
      dsimp only at hy_prop
      have hy2 : y 2 = 0 := by
        have := hy_prop.2; simp [y, hy3, hy4, hyu.1, hyu.2.1, hyu.2.2] at this; exact this
      -- Now apply expF1 1 to h₁: it kills y 5 = 1 and keeps a=1, b=0, u=(0,0,0)!
      have hh₂ := G2.mul_mem (expF1_mem_G2 1) hh₁
      have hz_eq : (expF1 1 * h₁).1.mulVec e0Vec = (expF1 1).1.mulVec y := by
        simp [y, ← Matrix.mulVec_mulVec]
      obtain ⟨c', hc', hc'e⟩ := hStepA3 (expF1 1 * h₁) hh₂
        (by rw [hz_eq, mulVec_expF1]; simp [hy2, hy3])
        (by rw [hz_eq, mulVec_expF1]; simp [hy2, hy4])
        (by rw [hz_eq, mulVec_expF1]; simp [hyu.1])
        (by rw [hz_eq, mulVec_expF1]; simp [hy2, hy3, hy4, hyu.2.1, k2_add_self])
        (by rw [hz_eq, mulVec_expF1]; simp [hyu.2.2])
      refine ⟨c' * expF1 1 * s, ChevGen.mul_mem (ChevGen.mul_mem hc' (expF1_mem_ChevGen 1)) hs.1, ?_⟩
      simpa [h₁, mul_assoc] using hc'e
  intro h hh
  have hprop := G2_e0_props hh
  dsimp only at hprop
  set x := h.1.mulVec e0Vec
  by_cases ha : x 3 = 1
  · have hb : x 4 = 0 := by
      have := hprop.1; rw [ha] at this
      have := congrArg (1 + ·) this; simpa [← add_assoc, k2_add_self] using this
    exact hStepA2 h hh ha hb
  · by_cases hu : x 0 ≠ 0 ∨ x 5 ≠ 0 ∨ x 6 ≠ 0
    · obtain ⟨s, hs, hsu⟩ := sl3_move_u_to_e1 (x 0) (x 5) (x 6) hu
      set h₁ := s * h
      have hh₁ : h₁ ∈ G2 := G2.mul_mem (ChevGen_le_G2 hs.1) hh
      have hyu := hsu x rfl rfl rfl
      set y := h₁.1.mulVec e0Vec
      have hy_eq : y = s.1.mulVec x := by simp [y, h₁, x, ← Matrix.mulVec_mulVec]
      rw [← hy_eq] at hyu
      set t := y 3 + 1
      have hz3 : ((expE1 t * h₁).1.mulVec e0Vec) 3 = 1 := by
        have : (expE1 t * h₁).1.mulVec e0Vec = (expE1 t).1.mulVec y := by
          simp [y, ← Matrix.mulVec_mulVec]
        rw [this, mulVec_expE1]; simp [t, hyu.2.1, ← add_assoc, k2_add_self]
      have hz4 : ((expE1 t * h₁).1.mulVec e0Vec) 4 = 0 := by
        have hprop2 := G2_e0_props (G2.mul_mem (expE1_mem_G2 t) hh₁)
        dsimp only at hprop2
        have := hprop2.1; rw [hz3] at this
        have := congrArg (1 + ·) this; simpa [← add_assoc, k2_add_self] using this
      obtain ⟨c', hc', hc'e⟩ := hStepA2 (expE1 t * h₁) (G2.mul_mem (expE1_mem_G2 t) hh₁) hz3 hz4
      refine ⟨c' * expE1 t * s, ChevGen.mul_mem (ChevGen.mul_mem hc' (expE1_mem_ChevGen t)) hs.1, ?_⟩
      simpa [h₁, mul_assoc] using hc'e
    · push Not at hu
      have hx34 : x 3 = 0 ∨ x 4 = 0 := by
        have := hprop.2; simp [hu.1, hu.2.1, hu.2.2] at this; exact this
      have hx3 : x 3 = 0 := by
        rcases hx34 with h3 | h4
        · exact h3
        · exfalso; apply ha; simpa [h4] using hprop.1
      have hx4 : x 4 = 1 := by simpa [hx3] using hprop.1
      have hs1_3 : ((s1 * h).1.mulVec e0Vec) 3 = 1 := by
        have : (s1 * h).1.mulVec e0Vec = s1.1.mulVec x := by simp [x, ← Matrix.mulVec_mulVec]
        rw [this, mulVec_s1]; simpa [permS1] using hx4
      have hs1_4 : ((s1 * h).1.mulVec e0Vec) 4 = 0 := by
        have : (s1 * h).1.mulVec e0Vec = s1.1.mulVec x := by simp [x, ← Matrix.mulVec_mulVec]
        rw [this, mulVec_s1]; simpa [permS1] using hx3
      obtain ⟨c', hc', hc'e⟩ := hStepA2 (s1 * h) (G2.mul_mem s1_mem_G2 hh) hs1_3 hs1_4
      refine ⟨c' * s1, ChevGen.mul_mem hc' s1_mem_ChevGen, ?_⟩
      simpa [mul_assoc] using hc'e

lemma B2_factor (b : SL K2 8) (hb : b ∈ B2) :
    ∃ (y₁ y₃ y₄ : K2) (t₁ t₂ : K2ˣ) (y₅ y₆ y₂ : K2),
      b = expE1 y₁ * expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂ := by
  have hbe0_lower : ∀ i : Fin 8, (3 : Fin 8) < i → (b.1.mulVec e0Vec) i = 0 := by
    intro i hi
    have : (b.1.mulVec e0Vec) i = b.1 i 3 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, e0Vec]
    rw [this]; exact hb.2 i 3 hi
  have hprop := G2_e0_props hb.1
  dsimp only at hprop
  have h4 : (b.1.mulVec e0Vec) 4 = 0 := hbe0_lower 4 (by decide)
  have h3 : (b.1.mulVec e0Vec) 3 = 1 := by simpa [h4] using hprop.1
  have h5 : (b.1.mulVec e0Vec) 5 = 0 := hbe0_lower 5 (by decide)
  have h6 : (b.1.mulVec e0Vec) 6 = 0 := hbe0_lower 6 (by decide)
  have h7 : (b.1.mulVec e0Vec) 7 = 0 := hbe0_lower 7 (by decide)
  set y₁ := (b.1.mulVec e0Vec) 2
  set y₃ := (b.1.mulVec e0Vec) 1
  set y₄ := (b.1.mulVec e0Vec) 0 + y₁ * y₃
  set b₁ := expE4 y₄ * expE3 y₃ * expE1 y₁ * b
  have hb₁_B2 : b₁ ∈ B2 :=
    B2.mul_mem (B2.mul_mem (B2.mul_mem (expE4_mem_B2 _) (expE3_mem_B2 _)) (expE1_mem_B2 _)) hb
  have hb₁_e0 : b₁.1.mulVec e0Vec = e0Vec := by
    have hc : b₁.1.mulVec e0Vec =
        (expE4 y₄).1.mulVec ((expE3 y₃).1.mulVec ((expE1 y₁).1.mulVec (b.1.mulVec e0Vec))) := by
      simp [b₁, ← Matrix.mulVec_mulVec, mul_assoc]
    rw [hc, mulVec_expE1, mulVec_expE3, mulVec_expE4]
    ext i
    fin_cases i <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      rw [h3, h4, h5, h6, h7] <;>
      simp [e0Vec, y₁, y₃, y₄, k2_add_self]
  have hdet : (uMat b₁.1).det = 1 := G2_fix_e0_uMat_det hb₁_B2.1 hb₁_e0
  have h10 : uMat b₁.1 1 0 = 0 := hb₁_B2.2 5 0 (by decide)
  have h20 : uMat b₁.1 2 0 = 0 := hb₁_B2.2 6 0 (by decide)
  have h21 : uMat b₁.1 2 1 = 0 := hb₁_B2.2 6 5 (by decide)
  obtain ⟨t₁, t₂, y₅, y₆, y₂, hU⟩ := sl3_upper_factor (uMat b₁.1) hdet h10 h20 h21
  set g' := hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂
  have hg'_G2 : g' ∈ G2 :=
    G2.mul_mem (G2.mul_mem (G2.mul_mem (hT_mem_G2 _ _) (expE5_mem_G2 _)) (expE6_mem_G2 _)) (expE2_mem_G2 _)
  have hg'_e0 : g'.1.mulVec e0Vec = e0Vec := by
    have : g'.1.mulVec e0Vec = (hT t₁ t₂).1.mulVec ((expE5 y₅).1.mulVec ((expE6 y₆).1.mulVec ((expE2 y₂).1.mulVec e0Vec))) := by
      simp [g', ← Matrix.mulVec_mulVec, mul_assoc]
    rw [this, expE2_fix_e0, expE6_fix_e0, expE5_fix_e0, hT_fix_e0]
  have hb₁_eq : b₁ = g' := G2_fix_e0_eq_of_uMat hb₁_B2.1 hg'_G2 hb₁_e0 hg'_e0 hU
  refine ⟨y₁, y₃, y₄, t₁, t₂, y₅, y₆, y₂, ?_⟩
  have : expE1 y₁ * expE3 y₃ * expE4 y₄ * b₁ = b := by
    calc expE1 y₁ * expE3 y₃ * expE4 y₄ * b₁
        = expE1 y₁ * expE3 y₃ * (expE4 y₄ * expE4 y₄) * expE3 y₃ * expE1 y₁ * b := by simp [b₁, mul_assoc]
      _ = expE1 y₁ * (expE3 y₃ * expE3 y₃) * expE1 y₁ * b := by rw [expE4_sq, mul_one]; simp [mul_assoc]
      _ = (expE1 y₁ * expE1 y₁) * b := by rw [expE3_sq, mul_one]
      _ = b := by rw [expE1_sq, one_mul]
  rw [← this, hb₁_eq]
  simp [g', mul_assoc]

/-! ### Module 2b: Bruhat decomposition, ClosedConnected, Solvable, BorelSubgroup, Semisimple -/

-- Generic lemma: a subgroup H ≤ SL K2 8 admitting a surjective Laurent-polynomial parameterization has prime Vanishes H!
lemma vanishes_prime_of_laurent_param {L M : ℕ} (H : Subgroup (SL K2 8))
    (Φ : (Fin L → K2ˣ) → (Fin M → K2) → SL K2 8)
    (hmem : ∀ t z, Φ t z ∈ H)
    (hsurj : ∀ h ∈ H, ∃ t z, Φ t z = h)
    (D : ℕ) (P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2)
    (hP : ∀ ij t z,
      (∏ r : Fin L, (t r : K2)) ^ D * entries (Φ t z) ij =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij)) :
    ∀ a b : MvPolynomial (Index 8) K2, Vanishes H (a * b) → Vanishes H a ∨ Vanishes H b := by
  let U : MvPolynomial (Fin L ⊕ Fin M) K2 := ∏ r : Fin L, X (Sum.inl r)
  have hU_eval : ∀ (t : Fin L → K2ˣ) (z : Fin M → K2),
      eval (Sum.elim (fun r => (t r : K2)) z) U = ∏ r : Fin L, (t r : K2) := fun t z => by
    simp [U]
  let clearPoly : MvPolynomial (Index 8) K2 → MvPolynomial (Fin L ⊕ Fin M) K2 := fun a =>
    ∑ m ∈ a.support, C (a.coeff m) * U ^ (D * (a.totalDegree - m.sum fun _ e => e)) *
      ∏ ij ∈ m.support, P ij ^ (m ij)
  have hclear : ∀ a t z,
      eval (Sum.elim (fun r => (t r : K2)) z) (clearPoly a) =
        (∏ r : Fin L, (t r : K2)) ^ (D * a.totalDegree) * eval (entries (Φ t z)) a := by
    intro a t z
    conv_rhs => rw [MvPolynomial.eval_eq']
    simp only [clearPoly, map_sum, map_mul, map_pow, map_prod, eval_C, hU_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : (m.sum fun _ e => e) ≤ a.totalDegree := MvPolynomial.le_totalDegree hm
    have hprod : (∏ r : Fin L, (t r : K2)) ^ (D * (m.sum fun _ e => e)) *
        ∏ ij ∈ m.support, entries (Φ t z) ij ^ m ij =
        ∏ ij ∈ m.support, eval (Sum.elim (fun r => (t r : K2)) z) (P ij) ^ m ij := by
      have h1 : ∏ ij ∈ m.support, eval (Sum.elim (fun r => (t r : K2)) z) (P ij) ^ m ij =
          ∏ ij ∈ m.support, ((∏ r : Fin L, (t r : K2)) ^ D) ^ m ij * entries (Φ t z) ij ^ m ij := by
        refine Finset.prod_congr rfl fun ij _ => ?_
        rw [← hP ij t z, mul_pow]
      rw [h1, Finset.prod_mul_distrib]
      congr 1
      simp only [← pow_mul, Finsupp.sum]
      rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    have hpow : (∏ r : Fin L, (t r : K2)) ^ (D * a.totalDegree) =
        (∏ r : Fin L, (t r : K2)) ^ (D * (a.totalDegree - m.sum fun _ e => e)) *
        (∏ r : Fin L, (t r : K2)) ^ (D * (m.sum fun _ e => e)) := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel hdeg]
    have hprod_eq : (∏ ij ∈ m.support, entries (Φ t z) ij ^ m ij) =
        ∏ ij : Index 8, entries (Φ t z) ij ^ m ij :=
      Finset.prod_subset (Finset.subset_univ _) fun ij _ hij => by
        rw [Finsupp.notMem_support_iff.mp hij, pow_zero]
    rw [hpow, ← hprod_eq, ← hprod]
    ring
  have hvan_iff : ∀ a, Vanishes H a ↔ U * clearPoly a = 0 := by
    intro a
    constructor
    · intro ha
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_zero]
      by_cases hx : ∃ r : Fin L, x (Sum.inl r) = 0
      · rcases hx with ⟨r, hr⟩
        have hU0 : eval x U = 0 := by
          simp only [U, map_prod, eval_X]
          exact Finset.prod_eq_zero (Finset.mem_univ r) hr
        rw [hU0, zero_mul]
      · push Not at hx
        let t : Fin L → K2ˣ := fun r => Units.mk0 (x (Sum.inl r)) (hx r)
        let z : Fin M → K2 := fun j => x (Sum.inr j)
        have hxeq : x = Sum.elim (fun r => (t r : K2)) z := by
          ext s; cases s <;> rfl
        rw [hxeq, hclear, ha (Φ t z) (hmem t z), mul_zero, mul_zero]
    · intro h0 h hh
      obtain ⟨t, z, rfl⟩ := hsurj h hh
      have hev := congrArg (eval (Sum.elim (fun r => (t r : K2)) z)) h0
      simp only [map_mul, map_zero, hU_eval, hclear] at hev
      have hU_ne : (∏ r : Fin L, (t r : K2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => (t r).ne_zero
      have hne : (∏ r : Fin L, (t r : K2)) * (∏ r : Fin L, (t r : K2)) ^ (D * a.totalDegree) ≠ 0 :=
        mul_ne_zero hU_ne (pow_ne_zero _ hU_ne)
      rw [← mul_assoc] at hev
      exact (mul_eq_zero.mp hev).resolve_left hne
  intro a b hab
  have hprod0 : (U * clearPoly a) * (U * clearPoly b) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_zero]
    by_cases hx : ∃ r : Fin L, x (Sum.inl r) = 0
    · rcases hx with ⟨r, hr⟩
      have hU0 : eval x U = 0 := by
        simp only [U, map_prod, eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ r) hr
      rw [hU0, zero_mul, zero_mul]
    · push Not at hx
      let t : Fin L → K2ˣ := fun r => Units.mk0 (x (Sum.inl r)) (hx r)
      let z : Fin M → K2 := fun j => x (Sum.inr j)
      have hxeq : x = Sum.elim (fun r => (t r : K2)) z := by ext s; cases s <;> rfl
      rw [hxeq, hclear, hclear]
      have hmul : eval (entries (Φ t z)) a * eval (entries (Φ t z)) b = 0 := by
        simpa [map_mul] using hab (Φ t z) (hmem t z)
      calc _ = (eval (Sum.elim (fun r => (t r : K2)) z) U) ^ 2 *
              (∏ r : Fin L, (t r : K2)) ^ (D * a.totalDegree) *
              (∏ r : Fin L, (t r : K2)) ^ (D * b.totalDegree) *
              (eval (entries (Φ t z)) a * eval (entries (Φ t z)) b) := by ring
        _ = 0 := by rw [hmul, mul_zero]
  rcases mul_eq_zero.mp hprod0 with ha | hb
  · exact Or.inl ((hvan_iff a).mpr ha)
  · exact Or.inr ((hvan_iff b).mpr hb)

-- Polynomial representation of matrix products and generators
lemma clear_mul {L M : ℕ} (D₁ D₂ : ℕ)
    (A B : (Fin L → K2ˣ) → (Fin M → K2) → Mat K2 8)
    (PA PB : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2)
    (hA : ∀ ij t z, (∏ r : Fin L, (t r : K2)) ^ D₁ * A t z ij.1 ij.2 =
      eval (Sum.elim (fun r => (t r : K2)) z) (PA ij))
    (hB : ∀ ij t z, (∏ r : Fin L, (t r : K2)) ^ D₂ * B t z ij.1 ij.2 =
      eval (Sum.elim (fun r => (t r : K2)) z) (PB ij)) :
    ∃ PC : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij t z, (∏ r : Fin L, (t r : K2)) ^ (D₁ + D₂) * (A t z * B t z) ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (PC ij) := by
  refine ⟨fun ij => ∑ k : Fin 8, PA (ij.1, k) * PB (k, ij.2), fun ij t z => ?_⟩
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hA (ij.1, k) t z, ← hB (k, ij.2) t z, pow_add]
  ring

lemma clear_const {L M : ℕ} (C0 : Mat K2 8) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 0 * C0 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) :=
  ⟨fun ij => C (C0 ij.1 ij.2), fun ij _ _ => by simp⟩

lemma clear_expE1 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 0 * (expE1 (z idx)).1 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  refine ⟨fun ij => if ij.1 = ij.2 then 1 else match ij.1.1, ij.2.1 with
    | 0, 1 => X (Sum.inr idx) | 2, 3 => X (Sum.inr idx) | 2, 4 => X (Sum.inr idx)
    | 3, 5 => X (Sum.inr idx) | 4, 5 => X (Sum.inr idx) | 6, 7 => X (Sum.inr idx)
    | 2, 5 => X (Sum.inr idx) ^ 2 | _, _ => 0, fun ij t z => ?_⟩
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [expE1, matExpE1]

lemma clear_expE2 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 0 * (expE2 (z idx)).1 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  refine ⟨fun ij => if ij.1 = ij.2 then 1 else match ij.1.1, ij.2.1 with
    | 1, 2 => X (Sum.inr idx) | 5, 6 => X (Sum.inr idx) | _, _ => 0, fun ij t z => ?_⟩
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [expE2, matExpE2]

lemma clear_expF1 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 0 * (expF1 (z idx)).1 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  obtain ⟨P, hP⟩ := clear_expE1 (L := L) (M := M) idx
  exact ⟨fun ij => P (ij.2, ij.1), fun ij t z => hP (ij.2, ij.1) t z⟩

lemma clear_expF2 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 0 * (expF2 (z idx)).1 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  obtain ⟨P, hP⟩ := clear_expE2 (L := L) (M := M) idx
  exact ⟨fun ij => P (ij.2, ij.1), fun ij t z => hP (ij.2, ij.1) t z⟩

lemma clear_h1 {L M : ℕ} (r0 : Fin L) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 2 * (h1 (t r0)).1 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  let rest : MvPolynomial (Fin L ⊕ Fin M) K2 := ∏ r ∈ Finset.univ.erase r0, X (Sum.inl r)
  let x0 : MvPolynomial (Fin L ⊕ Fin M) K2 := X (Sum.inl r0)
  let diagP : Fin 8 → MvPolynomial (Fin L ⊕ Fin M) K2 :=
    ![x0 ^ 3, x0, x0 ^ 4, x0 ^ 2, x0 ^ 2, 1, x0 ^ 3, x0]
  refine ⟨fun ij => if ij.1 = ij.2 then rest ^ 2 * diagP ij.1 else 0, fun ij t z => ?_⟩
  have hprod : (∏ r : Fin L, (t r : K2)) = (t r0 : K2) * ∏ r ∈ Finset.univ.erase r0, (t r : K2) :=
    (Finset.mul_prod_erase Finset.univ (fun r => (t r : K2)) (Finset.mem_univ r0)).symm
  have hrest : eval (Sum.elim (fun r => (t r : K2)) z) rest =
      ∏ r ∈ Finset.univ.erase r0, (t r : K2) := by simp [rest]
  rcases ij with ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    have ht0 : (t r0 : K2) ≠ 0 := (t r0).ne_zero
    fin_cases i <;>
      (simp [h1, matH1, diagP, x0, hrest, hprod, mul_pow]; field_simp [ht0])
  · simp [h1, matH1, hij, Matrix.diagonal_apply_ne _ hij]

lemma clear_h2 {L M : ℕ} (r0 : Fin L) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2,
      ∀ ij (t : Fin L → K2ˣ) (z : Fin M → K2),
        (∏ r : Fin L, (t r : K2)) ^ 1 * (h2 (t r0)).1 ij.1 ij.2 =
          eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  let rest : MvPolynomial (Fin L ⊕ Fin M) K2 := ∏ r ∈ Finset.univ.erase r0, X (Sum.inl r)
  let x0 : MvPolynomial (Fin L ⊕ Fin M) K2 := X (Sum.inl r0)
  let diagP : Fin 8 → MvPolynomial (Fin L ⊕ Fin M) K2 :=
    ![x0, x0 ^ 2, 1, x0, x0, x0 ^ 2, 1, x0]
  refine ⟨fun ij => if ij.1 = ij.2 then rest * diagP ij.1 else 0, fun ij t z => ?_⟩
  have hprod : (∏ r : Fin L, (t r : K2)) = (t r0 : K2) * ∏ r ∈ Finset.univ.erase r0, (t r : K2) :=
    (Finset.mul_prod_erase Finset.univ (fun r => (t r : K2)) (Finset.mem_univ r0)).symm
  have hrest : eval (Sum.elim (fun r => (t r : K2)) z) rest =
      ∏ r ∈ Finset.univ.erase r0, (t r : K2) := by simp [rest]
  rcases ij with ⟨i, j⟩
  by_cases hij : i = j
  · subst hij
    have ht0 : (t r0 : K2) ≠ 0 := (t r0).ne_zero
    fin_cases i <;>
      (simp [h2, matH2, diagP, x0, hrest, hprod]; field_simp [ht0])
  · simp [h2, matH2, hij, Matrix.diagonal_apply_ne _ hij]

-- Helper to chain clear_mul over SL K2 8 products
lemma clear_sl_mul {L M D₁ D₂ : ℕ}
    {A B : (Fin L → K2ˣ) → (Fin M → K2) → SL K2 8}
    (hA : ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) t z,
      (∏ r : Fin L, (t r : K2)) ^ D₁ * (A t z).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij))
    (hB : ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) t z,
      (∏ r : Fin L, (t r : K2)) ^ D₂ * (B t z).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij)) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) t z,
      (∏ r : Fin L, (t r : K2)) ^ (D₁ + D₂) * (A t z * B t z).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
  obtain ⟨PA, hPA⟩ := hA; obtain ⟨PB, hPB⟩ := hB
  exact clear_mul D₁ D₂ (fun t z => (A t z).1) (fun t z => (B t z).1) PA PB hPA hPB

lemma clear_expE3 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) (t : Fin L → K2ˣ) (z : Fin M → K2),
      (∏ r : Fin L, (t r : K2)) ^ 0 * (expE3 (z idx)).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij) :=
  clear_sl_mul (clear_sl_mul (clear_const s2.1) (clear_expE1 idx)) (clear_const s2.1)

lemma clear_expE4 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) (t : Fin L → K2ˣ) (z : Fin M → K2),
      (∏ r : Fin L, (t r : K2)) ^ 0 * (expE4 (z idx)).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij) :=
  clear_sl_mul (clear_sl_mul (clear_const s1.1) (clear_expE3 idx)) (clear_const s1.1)

lemma clear_expE5 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) (t : Fin L → K2ˣ) (z : Fin M → K2),
      (∏ r : Fin L, (t r : K2)) ^ 0 * (expE5 (z idx)).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij) :=
  clear_sl_mul (clear_sl_mul (clear_const s1.1) (clear_expE2 idx)) (clear_const s1.1)

lemma clear_expE6 {L M : ℕ} (idx : Fin M) :
    ∃ P : Index 8 → MvPolynomial (Fin L ⊕ Fin M) K2, ∀ (ij : Index 8) (t : Fin L → K2ˣ) (z : Fin M → K2),
      (∏ r : Fin L, (t r : K2)) ^ 0 * (expE6 (z idx)).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij) :=
  clear_sl_mul (clear_sl_mul (clear_const s2.1) (clear_expE5 idx)) (clear_const s2.1)

-- Explicit polynomial equations defining G2!
def zornPoly (a b c : Fin 8) : MvPolynomial (Index 8) K2 :=
  (∑ k : Fin 8, X (c, k) * C (zornMul (Pi.single a 1) (Pi.single b 1) k)) +
  match c.1 with
  | 0 => X (3, a) * X (0, b) + X (4, b) * X (0, a) + X (2, a) * X (1, b) + X (1, a) * X (2, b)
  | 1 => X (3, b) * X (1, a) + X (4, a) * X (1, b) + X (0, a) * X (5, b) + X (5, a) * X (0, b)
  | 2 => X (3, b) * X (2, a) + X (4, a) * X (2, b) + X (6, a) * X (0, b) + X (0, a) * X (6, b)
  | 3 => X (3, a) * X (3, b) + X (0, a) * X (7, b) + X (5, a) * X (2, b) + X (6, a) * X (1, b)
  | 4 => X (4, a) * X (4, b) + X (7, a) * X (0, b) + X (2, a) * X (5, b) + X (1, a) * X (6, b)
  | 5 => X (3, a) * X (5, b) + X (4, b) * X (5, a) + X (1, a) * X (7, b) + X (7, a) * X (1, b)
  | 6 => X (3, a) * X (6, b) + X (4, b) * X (6, a) + X (7, a) * X (2, b) + X (2, a) * X (7, b)
  | _ => X (3, b) * X (7, a) + X (4, a) * X (7, b) + X (5, a) * X (6, b) + X (6, a) * X (5, b)

lemma eval_zornPoly (g : SL K2 8) (a b c : Fin 8) :
    eval (entries g) (zornPoly a b c) =
      g.1.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) c +
      zornMul (g.1.mulVec (Pi.single a 1)) (g.1.mulVec (Pi.single b 1)) c := by
  have hL : eval (entries g) (∑ k : Fin 8, X (c, k) * C (zornMul (Pi.single a 1) (Pi.single b 1) k)) =
      g.1.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) c := by
    simp [Matrix.mulVec, dotProduct, entries]
  unfold zornPoly
  rw [map_add, hL]
  congr 1
  fin_cases c <;> simp [zornMul, entries, mulVec_single_one]

lemma zornPoly_vanishes_G2 (a b c : Fin 8) : Vanishes G2 (zornPoly a b c) := by
  intro g hg
  rw [eval_zornPoly, hg, k2_add_self]

lemma zornMul_add_left (u v w : Fin 8 → K2) :
    zornMul (u + v) w = zornMul u w + zornMul v w := by
  ext k; fin_cases k <;> simp [zornMul] <;> ring

lemma zornMul_add_right (u v w : Fin 8 → K2) :
    zornMul u (v + w) = zornMul u v + zornMul u w := by
  ext k; fin_cases k <;> simp [zornMul] <;> ring

lemma zornMul_zero_left (w : Fin 8 → K2) : zornMul 0 w = 0 := by
  ext k; fin_cases k <;> simp [zornMul]

lemma zornMul_zero_right (u : Fin 8 → K2) : zornMul u 0 = 0 := by
  ext k; fin_cases k <;> simp [zornMul]

lemma mem_G2_of_zornPoly {g : SL K2 8}
    (h : ∀ a b c : Fin 8, eval (entries g) (zornPoly a b c) = 0) : g ∈ G2 := by
  have hbasis : ∀ a b : Fin 8,
      g.1.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) =
        zornMul (g.1.mulVec (Pi.single a 1)) (g.1.mulVec (Pi.single b 1)) := by
    intro a b; ext c; exact k2_eq_of_add_eq_zero (by rw [← eval_zornPoly]; exact h a b c)
  intro x y
  have hsumL : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Fin 8 → K2) (v : Fin 8 → K2),
      zornMul (∑ i ∈ s, f i) v = ∑ i ∈ s, zornMul (f i) v := by
    intro s f v
    induction s using Finset.cons_induction with
    | empty => simp [zornMul_zero_left]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, zornMul_add_left, ih]
  have hsumR : ∀ (s : Finset (Fin 8)) (v : Fin 8 → K2) (f : Fin 8 → Fin 8 → K2),
      zornMul v (∑ i ∈ s, f i) = ∑ i ∈ s, zornMul v (f i) := by
    intro s v f
    induction s using Finset.cons_induction with
    | empty => simp [zornMul_zero_right]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, zornMul_add_right, ih]
  have hsmulL : ∀ (c : K2) (u v : Fin 8 → K2), zornMul (c • u) v = c • zornMul u v := by
    intro c u v; ext k; fin_cases k <;> (dsimp [zornMul]; ring)
  have hsmulR : ∀ (c : K2) (u v : Fin 8 → K2), zornMul u (c • v) = c • zornMul u v := by
    intro c u v; ext k; fin_cases k <;> (dsimp [zornMul]; ring)
  have hdecomp : ∀ u : Fin 8 → K2, u = ∑ i : Fin 8, u i • Pi.single i (1 : K2) := by
    intro u; ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_apply, Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h1 : g.1.mulVec (zornMul x y) =
      ∑ i : Fin 8, ∑ j : Fin 8, (x i * y j) • g.1.mulVec (zornMul (Pi.single i 1) (Pi.single j 1)) := by
    conv_lhs => rw [hdecomp x, hdecomp y]
    rw [hsumL, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumR, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulL, hsmulR, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, mul_comm]
  have h2 : zornMul (g.1.mulVec x) (g.1.mulVec y) =
      ∑ i : Fin 8, ∑ j : Fin 8, (x i * y j) • zornMul (g.1.mulVec (Pi.single i 1)) (g.1.mulVec (Pi.single j 1)) := by
    conv_lhs => rw [hdecomp x, hdecomp y]
    rw [Matrix.mulVec_sum, hsumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_sum, hsumR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hsmulL, hsmulR, smul_smul, mul_comm]
  rw [h1, h2]
  simp_rw [hbasis]

lemma G2_closed : ∀ g : SL K2 8, (∀ a, Vanishes G2 a → eval (entries g) a = 0) → g ∈ G2 := by
  intro g hg
  exact mem_G2_of_zornPoly fun a b c => hg (zornPoly a b c) (zornPoly_vanishes_G2 a b c)

lemma B2_closed : ∀ g : SL K2 8, (∀ a, Vanishes B2 a → eval (entries g) a = 0) → g ∈ B2 := by
  intro g hg
  refine ⟨mem_G2_of_zornPoly fun a b c => hg (zornPoly a b c) (fun h hh => zornPoly_vanishes_G2 a b c h hh.1), ?_⟩
  intro i j hij
  have hvan : Vanishes B2 (X (i, j)) := fun h hh => by simpa [entries] using hh.2 i j hij
  simpa [entries] using hg (X (i, j)) hvan

lemma ClosedConnected_B2 : ClosedConnected B2 := by
  refine ⟨B2_closed, ?_⟩
  let Φ : (Fin 2 → K2ˣ) → (Fin 6 → K2) → SL K2 8 := fun t z =>
    expE1 (z 0) * expE3 (z 1) * expE4 (z 2) * hT (t 0) (t 1) * expE5 (z 3) * expE6 (z 4) * expE2 (z 5)
  have hmem : ∀ t z, Φ t z ∈ B2 := fun t z =>
    B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem
      (expE1_mem_B2 _) (expE3_mem_B2 _)) (expE4_mem_B2 _)) (hT_mem_B2 _ _))
      (expE5_mem_B2 _)) (expE6_mem_B2 _)) (expE2_mem_B2 _)
  have hsurj : ∀ b ∈ B2, ∃ t z, Φ t z = b := by
    intro b hb
    obtain ⟨y₁, y₃, y₄, t₁, t₂, y₅, y₆, y₂, rfl⟩ := B2_factor b hb
    exact ⟨![t₁, t₂], ![y₁, y₃, y₄, y₅, y₆, y₂], rfl⟩
  have hclear : ∃ P : Index 8 → MvPolynomial (Fin 2 ⊕ Fin 6) K2, ∀ (ij : Index 8) t z,
      (∏ r : Fin 2, (t r : K2)) ^ 3 * (Φ t z).1 ij.1 ij.2 =
        eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
    have := clear_sl_mul (clear_sl_mul (clear_sl_mul (clear_sl_mul
      (clear_sl_mul (clear_sl_mul (clear_expE1 (L := 2) (M := 6) 0) (clear_expE3 1)) (clear_expE4 2))
      (clear_sl_mul (clear_h1 (L := 2) (M := 6) 0) (clear_h2 1)))
      (clear_expE5 3)) (clear_expE6 4)) (clear_expE2 5)
    simpa [Φ, hT] using this
  obtain ⟨P, hP⟩ := hclear
  exact vanishes_prime_of_laurent_param B2 Φ hmem hsurj 3 P hP

-- Solvability of B2: diagonal homomorphism + upper-unitriangular nilpotency!
lemma B2_solvable : Group.IsSolvable B2 := by
  -- Define strictly upper triangular band U_k = {b ∈ B2 | ∀ i j, j ≤ i + k → b i j = (if i=j then 1 else 0)}
  -- Better: directly show derivedSeries B2 8 = ⊥!
  -- First: for any g₁, g₂ ∈ B2, their commutator has diagonal 1!
  have hdiag_one : ∀ x ∈ derivedSeries B2 1, ∀ i : Fin 8, (x : SL K2 8).1 i i = 1 := by
    intro x hx
    rw [derivedSeries_succ, derivedSeries_zero] at hx
    -- Show every commutator [a, b] in B2 has diagonal 1, and subgroup of diag-1 elements contains it!
    let U : Subgroup B2 := {
      carrier := {b | ∀ i : Fin 8, (b : SL K2 8).1 i i = 1}
      one_mem' := fun i => by simp
      mul_mem' := fun {a b} ha hb i => by
        show (a.1.1 * b.1.1) i i = 1
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [ha i, hb i, mul_one]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [a.2.2 i k hlt, zero_mul]
          · rw [b.2.2 k i hgt, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      inv_mem' := fun {a} ha i => by
        have hmul : a.1.1 * (a⁻¹).1.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]; exact congrArg Subtype.val (mul_inv_cancel a.1)
        have hi := congrFun (congrFun hmul i) i
        rw [Matrix.mul_apply, Finset.sum_eq_single i, ha i, one_mul] at hi
        · simpa using hi
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [a.2.2 i k hlt, zero_mul]
          · rw [(a⁻¹).2.2 k i hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h }
    suffices hle : ⁅(⊤ : Subgroup B2), (⊤ : Subgroup B2)⁆ ≤ U from hle hx
    rw [Subgroup.commutator_le]
    intro a _ b _ i
    -- (a * b * a⁻¹ * b⁻¹) i i = a i i * b i i * (a⁻¹) i i * (b⁻¹) i i = 1!
    have htri_mul : ∀ c d : B2, (c * d).1.1 i i = c.1.1 i i * d.1.1 i i := by
      intro c d
      show (c.1.1 * d.1.1) i i = _
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [c.2.2 i k hlt, zero_mul]
        · rw [d.2.2 k i hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hinv_diag : ∀ c : B2, c.1.1 i i * (c⁻¹).1.1 i i = 1 := by
      intro c; rw [← htri_mul c c⁻¹, mul_inv_cancel]; simp
    show (a * b * a⁻¹ * b⁻¹).1.1 i i = 1
    rw [htri_mul, htri_mul, htri_mul]
    calc a.1.1 i i * b.1.1 i i * (a⁻¹).1.1 i i * (b⁻¹).1.1 i i
        = (a.1.1 i i * (a⁻¹).1.1 i i) * (b.1.1 i i * (b⁻¹).1.1 i i) := by ring
      _ = 1 * 1 := by rw [hinv_diag, hinv_diag]
      _ = 1 := one_mul 1
  -- Band subgroup: entries (i, j) with 0 < j - i ≤ k vanish (and diag = 1)
  let band : ℕ → Subgroup B2 := fun k => {
    carrier := {b | (∀ i : Fin 8, b.1.1 i i = 1) ∧ ∀ i j : Fin 8, i < j → j.1 - i.1 ≤ k → b.1.1 i j = 0}
    one_mem' := ⟨fun i => by simp, fun i j hij _ => by simp [ne_of_lt hij]⟩
    mul_mem' := fun {a b} ha hb => by
      refine ⟨fun i => ?_, fun i j hij hle => ?_⟩
      · show (a.1.1 * b.1.1) i i = 1
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [ha.1 i, hb.1 i, mul_one]
        · intro m _ hmi
          rcases lt_or_gt_of_ne hmi with hlt | hgt
          · rw [a.2.2 i m hlt, zero_mul]
          · rw [b.2.2 m i hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      · show (a.1.1 * b.1.1) i j = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hmi : m < i
        · rw [a.2.2 i m hmi, zero_mul]
        · by_cases hjm : j < m
          · rw [b.2.2 m j hjm, mul_zero]
          · by_cases h1 : i = m
            · subst h1; rw [hb.2 i j hij hle, mul_zero]
            · have him : i < m := lt_of_le_of_ne (not_lt.mp hmi) h1
              have hle1 : m.1 - i.1 ≤ k := by omega
              rw [ha.2 i m him hle1, zero_mul]
    inv_mem' := fun {a} ha => by
      have hdiag : ∀ i : Fin 8, (a⁻¹).1.1 i i = 1 := by
        intro i
        have hmul : a.1.1 * (a⁻¹).1.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]; exact congrArg Subtype.val (mul_inv_cancel a.1)
        have hi := congrFun (congrFun hmul i) i
        rw [Matrix.mul_apply, Finset.sum_eq_single i, ha.1 i, one_mul] at hi
        · simpa using hi
        · intro m _ hmi
          rcases lt_or_gt_of_ne hmi with hlt | hgt
          · rw [a.2.2 i m hlt, zero_mul]
          · rw [(a⁻¹).2.2 m i hgt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      refine ⟨hdiag, fun i j hij hle => ?_⟩
      -- Induct on j.1 - i.1!
      suffices ∀ d : ℕ, ∀ i j : Fin 8, j.1 - i.1 = d → i < j → d ≤ k → (a⁻¹).1.1 i j = 0 from
        this (j.1 - i.1) i j rfl hij hle
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro i j hd hij hdk
        have hmul : a.1.1 * (a⁻¹).1.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul]; exact congrArg Subtype.val (mul_inv_cancel a.1)
        have hij0 := congrFun (congrFun hmul i) j
        rw [Matrix.mul_apply, Matrix.one_apply, if_neg (ne_of_lt hij)] at hij0
        have hsum : (∑ m : Fin 8, a.1.1 i m * (a⁻¹).1.1 m j) = (a⁻¹).1.1 i j := by
          rw [Finset.sum_eq_single i]
          · rw [ha.1 i, one_mul]
          · intro m _ hmi
            by_cases hlt : m < i
            · rw [a.2.2 i m hlt, zero_mul]
            · by_cases hjm : j < m
              · rw [(a⁻¹).2.2 m j hjm, mul_zero]
              · have him : i < m := lt_of_le_of_ne (not_lt.mp hlt) hmi.symm
                rw [ha.2 i m him (by omega), zero_mul]
          · intro h; exact absurd (Finset.mem_univ i) h
        rwa [hsum] at hij0 }
  -- [band k, band k] ≤ band (2 * k + 1) (in particular ≤ band (k + 1)!)
  have hstep : ∀ k : ℕ, ⁅band k, band k⁆ ≤ band (k + 1) := by
    intro k
    rw [Subgroup.commutator_le]
    intro a ha b hb
    -- Show a * b * a⁻¹ * b⁻¹ ∈ band (k + 1) by showing (a * b) i j = (b * a) i j for j - i ≤ k + 1!
    have hab_eq : ∀ i j : Fin 8, i < j → j.1 - i.1 ≤ k + 1 → (a * b).1.1 i j = (b * a).1.1 i j := by
      intro i j hij hle
      show (a.1.1 * b.1.1) i j = (b.1.1 * a.1.1) i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hterm : ∀ c d : B2, c ∈ band k → d ∈ band k →
          (∑ m : Fin 8, c.1.1 i m * d.1.1 m j) = c.1.1 i j + d.1.1 i j := by
        intro c d hc hd
        rw [Finset.sum_eq_add i j (ne_of_lt hij)]
        · rw [hc.1 i, one_mul, hd.1 j, mul_one, add_comm]
        · rintro m _ ⟨hmi, hmj⟩
          by_cases hlt : m < i
          · rw [c.2.2 i m hlt, zero_mul]
          · by_cases hgt : j < m
            · rw [d.2.2 m j hgt, mul_zero]
            · have him : i < m := lt_of_le_of_ne (not_lt.mp hlt) hmi.symm
              have hmj' : m < j := lt_of_le_of_ne (not_lt.mp hgt) hmj
              rw [hc.2 i m him (by omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hterm a b ha hb, hterm b a hb ha, add_comm]
    have hmemk : a * b * a⁻¹ * b⁻¹ ∈ band k :=
      (band k).mul_mem ((band k).mul_mem ((band k).mul_mem ha hb) ((band k).inv_mem ha)) ((band k).inv_mem hb)
    refine ⟨hmemk.1, fun i j hij hle => ?_⟩
    -- (a*b*a⁻¹*b⁻¹) * (b*a) = a*b, expand at (i, j)!
    have hprod : (a * b * a⁻¹ * b⁻¹) * (b * a) = a * b := by group
    have hij_eq : ((a * b * a⁻¹ * b⁻¹) * (b * a)).1.1 i j = (a * b).1.1 i j := by rw [hprod]
    rw [hab_eq i j hij hle] at hij_eq
    have hba_k : b * a ∈ band k := (band k).mul_mem hb ha
    change ((a * b * a⁻¹ * b⁻¹).1.1 * (b * a).1.1) i j = (b * a).1.1 i j at hij_eq
    rw [Matrix.mul_apply] at hij_eq
    have hsum : (∑ m : Fin 8, (a * b * a⁻¹ * b⁻¹).1.1 i m * (b * a).1.1 m j) =
        (a * b * a⁻¹ * b⁻¹).1.1 i j + (b * a).1.1 i j := by
      rw [Finset.sum_eq_add i j (ne_of_lt hij)]
      · rw [hmemk.1 i, one_mul, hba_k.1 j, mul_one, add_comm]
      · rintro m _ ⟨hmi, hmj⟩
        by_cases hlt : m < i
        · rw [(a * b * a⁻¹ * b⁻¹).2.2 i m hlt, zero_mul]
        · by_cases hgt : j < m
          · rw [(b * a).2.2 m j hgt, mul_zero]
          · have him : i < m := lt_of_le_of_ne (not_lt.mp hlt) hmi.symm
            have hmj' : m < j := lt_of_le_of_ne (not_lt.mp hgt) hmj
            rw [hmemk.2 i m him (by omega), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum] at hij_eq
    have := congrArg (· + (b * a).1.1 i j) hij_eq
    rw [add_assoc, k2_add_self, add_zero] at this
    exact this
  have hds : ∀ k : ℕ, derivedSeries B2 (k + 1) ≤ band k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact ⟨hdiag_one x hx, fun i j hij hle => by omega⟩
    | succ k ih =>
      rw [derivedSeries_succ]
      exact (Subgroup.commutator_mono ih ih).trans (hstep k)
  refine ⟨8, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hx7 : x ∈ band 7 := hds 7 hx
  apply Subtype.ext; apply Subtype.ext
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hx7.2 i j hij (by omega)]; simp [ne_of_lt hij]
  · rw [hx7.1 i]; simp
  · rw [x.2.2 i j hij]; simp [ne_of_gt hij]

-- S1 and S2 Bruhat factorizations of B2 and SL2 identities!
lemma s1_conj_B2_of_factors (y₃ y₄ : K2) (t₁ t₂ : K2ˣ) (y₅ y₆ y₂ : K2) :
    s1 * (expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂) * s1 ∈ B2 := by
  have hE3 : s1 * expE3 y₃ * s1 ∈ B2 := by simpa [expE4] using expE4_mem_B2 y₃
  have hE4 : s1 * expE4 y₄ * s1 ∈ B2 := by
    have : s1 * expE4 y₄ * s1 = expE3 y₄ := by
      simp [expE4, ← mul_assoc, s1_sq]; simp [mul_assoc, s1_sq]
    rw [this]; exact expE3_mem_B2 y₄
  have hE5 : s1 * expE5 y₅ * s1 ∈ B2 := by
    have : s1 * expE5 y₅ * s1 = expE2 y₅ := by
      simp [expE5, ← mul_assoc, s1_sq]; simp [mul_assoc, s1_sq]
    rw [this]; exact expE2_mem_B2 y₅
  have hE2 : s1 * expE2 y₂ * s1 ∈ B2 := by simpa [expE5] using expE5_mem_B2 y₂
  have hE6 : s1 * expE6 y₆ * s1 ∈ B2 := by
    refine ⟨G2.mul_mem (G2.mul_mem s1_mem_G2 (expE6_mem_G2 y₆)) s1_mem_G2, fun i j hij => ?_⟩
    change (s1.1 * (s2.1 * (s1.1 * (expE2 y₆).1 * s1.1) * s2.1) * s1.1) i j = 0
    rw [s1_conj_apply, s2_conj_apply, s1_conj_apply]
    fin_cases i <;> fin_cases j <;> simp_all [expE2, matExpE2, permS1, permS2]
  have hHT : s1 * hT t₁ t₂ * s1 ∈ B2 := by
    refine ⟨G2.mul_mem (G2.mul_mem s1_mem_G2 (hT_mem_G2 t₁ t₂)) s1_mem_G2, fun i j hij => ?_⟩
    change (s1.1 * (hT t₁ t₂).1 * s1.1) i j = 0
    rw [s1_conj_apply, hT, Matrix.SpecialLinearGroup.coe_mul]
    have : permS1 i ≠ permS1 j := fun h => by
      have : i = j := by fin_cases i <;> fin_cases j <;> simp_all [permS1]
      exact ne_of_gt hij this
    simp [h1, h2, matH1, matH2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ this]
  have hsplit : s1 * (expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂) * s1 =
      (s1 * expE3 y₃ * s1) * (s1 * expE4 y₄ * s1) * (s1 * hT t₁ t₂ * s1) *
      (s1 * expE5 y₅ * s1) * (s1 * expE6 y₆ * s1) * (s1 * expE2 y₂ * s1) := by
    simp only [mul_assoc]
    have hs : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
    simp only [hs]
  rw [hsplit]
  exact B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem hE3 hE4) hHT) hE5) hE6) hE2

lemma s2_conj_B2_of_factors (y₁ y₃ y₄ : K2) (t₁ t₂ : K2ˣ) (y₅ y₆ : K2) :
    s2 * (expE1 y₁ * expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆) * s2 ∈ B2 := by
  have hE1 : s2 * expE1 y₁ * s2 ∈ B2 := by simpa [expE3] using expE3_mem_B2 y₁
  have hE3 : s2 * expE3 y₃ * s2 ∈ B2 := by
    have : s2 * expE3 y₃ * s2 = expE1 y₃ := by
      simp [expE3, ← mul_assoc, s2_sq]; simp [mul_assoc, s2_sq]
    rw [this]; exact expE1_mem_B2 y₃
  have hE5 : s2 * expE5 y₅ * s2 ∈ B2 := by simpa [expE6] using expE6_mem_B2 y₅
  have hE6 : s2 * expE6 y₆ * s2 ∈ B2 := by
    have : s2 * expE6 y₆ * s2 = expE5 y₆ := by
      simp [expE6, ← mul_assoc, s2_sq]; simp [mul_assoc, s2_sq]
    rw [this]; exact expE5_mem_B2 y₆
  have hE4 : s2 * expE4 y₄ * s2 ∈ B2 := by
    refine ⟨G2.mul_mem (G2.mul_mem s2_mem_G2 (expE4_mem_G2 y₄)) s2_mem_G2, fun i j hij => ?_⟩
    change (s2.1 * (s1.1 * (s2.1 * (expE1 y₄).1 * s2.1) * s1.1) * s2.1) i j = 0
    rw [s2_conj_apply, s1_conj_apply, s2_conj_apply]
    fin_cases i <;> fin_cases j <;> simp_all [expE1, matExpE1, permS1, permS2]
  have hHT : s2 * hT t₁ t₂ * s2 ∈ B2 := by
    refine ⟨G2.mul_mem (G2.mul_mem s2_mem_G2 (hT_mem_G2 t₁ t₂)) s2_mem_G2, fun i j hij => ?_⟩
    change (s2.1 * (hT t₁ t₂).1 * s2.1) i j = 0
    rw [s2_conj_apply, hT, Matrix.SpecialLinearGroup.coe_mul]
    have : permS2 i ≠ permS2 j := fun h => by
      have : i = j := by fin_cases i <;> fin_cases j <;> simp_all [permS2]
      exact ne_of_gt hij this
    simp [h1, h2, matH1, matH2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ this]
  have hsplit : s2 * (expE1 y₁ * expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆) * s2 =
      (s2 * expE1 y₁ * s2) * (s2 * expE3 y₃ * s2) * (s2 * expE4 y₄ * s2) *
      (s2 * hT t₁ t₂ * s2) * (s2 * expE5 y₅ * s2) * (s2 * expE6 y₆ * s2) := by
    simp only [mul_assoc]
    have hs : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
    simp only [hs]
  rw [hsplit]
  exact B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem hE1 hE3) hE4) hHT) hE5) hE6

lemma B2_s1_factor (b : SL K2 8) (hb : b ∈ B2) :
    ∃ u ∈ B2, ∃ t : K2, s1 * u * s1 ∈ B2 ∧ b = u * expE1 t := by
  obtain ⟨y₁, y₃, y₄, t₁, t₂, y₅, y₆, y₂, hbinv⟩ := B2_factor b⁻¹ (B2.inv_mem hb)
  set v := expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂
  have hv_B2 : v ∈ B2 :=
    B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (expE3_mem_B2 _) (expE4_mem_B2 _))
      (hT_mem_B2 _ _)) (expE5_mem_B2 _)) (expE6_mem_B2 _)) (expE2_mem_B2 _)
  have hv_conj : s1 * v * s1 ∈ B2 := s1_conj_B2_of_factors y₃ y₄ t₁ t₂ y₅ y₆ y₂
  refine ⟨v⁻¹, B2.inv_mem hv_B2, y₁, ?_, ?_⟩
  · have : s1 * v⁻¹ * s1 = (s1 * v * s1)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc (s1 * v⁻¹ * s1) * (s1 * v * s1)
          = s1 * v⁻¹ * (s1 * s1) * v * s1 := by simp [mul_assoc]
        _ = s1 * (v⁻¹ * v) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
        _ = s1 * s1 := by rw [inv_mul_cancel, mul_one]
        _ = 1 := s1_sq
    rw [this]; exact B2.inv_mem hv_conj
  · have hb' : b⁻¹ = expE1 y₁ * v := by simpa [v, mul_assoc] using hbinv
    have h1 : b = (expE1 y₁ * v)⁻¹ := by rw [← hb', inv_inv]
    rw [h1, _root_.mul_inv_rev]
    have hE1inv : (expE1 y₁)⁻¹ = expE1 y₁ := (eq_inv_of_mul_eq_one_left (expE1_sq y₁)).symm
    rw [hE1inv]

lemma B2_s2_factor (b : SL K2 8) (hb : b ∈ B2) :
    ∃ u ∈ B2, ∃ t : K2, s2 * u * s2 ∈ B2 ∧ b = u * expE2 t := by
  obtain ⟨y₁, y₃, y₄, t₁, t₂, y₅, y₆, y₂, hbf⟩ := B2_factor b hb
  set u := expE1 y₁ * expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆
  have hu_B2 : u ∈ B2 :=
    B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (B2.mul_mem (expE1_mem_B2 _) (expE3_mem_B2 _))
      (expE4_mem_B2 _)) (hT_mem_B2 _ _)) (expE5_mem_B2 _)) (expE6_mem_B2 _)
  exact ⟨u, hu_B2, y₂, s2_conj_B2_of_factors y₁ y₃ y₄ t₁ t₂ y₅ y₆, by simpa [u, mul_assoc] using hbf⟩

lemma mulVec_h1 (t : K2ˣ) (x : Fin 8 → K2) :
    (h1 t).1.mulVec x = ![(t : K2) * x 0, (t : K2)⁻¹ * x 1, (t : K2) ^ 2 * x 2, x 3, x 4,
      ((t : K2) ^ 2)⁻¹ * x 5, (t : K2) * x 6, (t : K2)⁻¹ * x 7] := by
  ext i; fin_cases i <;> simp [h1, matH1, Matrix.mulVec_diagonal]

lemma mulVec_h2 (t : K2ˣ) (x : Fin 8 → K2) :
    (h2 t).1.mulVec x = ![x 0, (t : K2) * x 1, (t : K2)⁻¹ * x 2, x 3, x 4,
      (t : K2) * x 5, (t : K2)⁻¹ * x 6, x 7] := by
  ext i; fin_cases i <;> simp [h2, matH2, Matrix.mulVec_diagonal]

lemma sl2_bruhat_1 {c : K2} (hc : c ≠ 0) :
    s1 * expE1 c * s1 = expE1 c⁻¹ * h1 (Units.mk0 c⁻¹ (inv_ne_zero hc)) * s1 * expE1 c⁻¹ := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (s1.1 * (expE1 c).1 * s1.1).mulVec x =
    ((expE1 c⁻¹).1 * (h1 (Units.mk0 c⁻¹ (inv_ne_zero hc))).1 * s1.1 * (expE1 c⁻¹).1).mulVec x
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_s1, mulVec_expE1, mulVec_s1, mulVec_expE1, mulVec_s1, mulVec_h1, mulVec_expE1]
  ext i
  fin_cases i <;>
    (simp [permS1]; field_simp [hc];
     apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four])

lemma sl2_bruhat_2 {c : K2} (hc : c ≠ 0) :
    s2 * expE2 c * s2 = expE2 c⁻¹ * h2 (Units.mk0 c⁻¹ (inv_ne_zero hc)) * s2 * expE2 c⁻¹ := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (s2.1 * (expE2 c).1 * s2.1).mulVec x =
    ((expE2 c⁻¹).1 * (h2 (Units.mk0 c⁻¹ (inv_ne_zero hc))).1 * s2.1 * (expE2 c⁻¹).1).mulVec x
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_s2, mulVec_expE2, mulVec_s2, mulVec_expE2, mulVec_s2, mulVec_h2, mulVec_expE2]
  ext i
  fin_cases i <;>
    (simp [permS2]; try (field_simp [hc]; apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]))

-- The 12 Weyl group elements indexed by Fin 12!
-- 0: 1, 1: s1, 2: s2, 3: s1s2, 4: s2s1, 5: s1s2s1, 6: s2s1s2,
-- 7: s1s2s1s2, 8: s2s1s2s1, 9: s1s2s1s2s1, 10: s2s1s2s1s2, 11: w0
def weylEl : Fin 12 → SL K2 8
  | 0 => 1
  | 1 => s1
  | 2 => s2
  | 3 => s1 * s2
  | 4 => s2 * s1
  | 5 => s1 * s2 * s1
  | 6 => s2 * s1 * s2
  | 7 => s1 * s2 * s1 * s2
  | 8 => s2 * s1 * s2 * s1
  | 9 => s1 * s2 * s1 * s2 * s1
  | 10 => s2 * s1 * s2 * s1 * s2
  | 11 => w0

def weylMulS1 : Fin 12 → Fin 12
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10

def weylMulS2 : Fin 12 → Fin 12
  | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 6 | 4 => 1 | 5 => 8
  | 6 => 3 | 7 => 10 | 8 => 5 | 9 => 11 | 10 => 7 | 11 => 9

lemma s1_mul_weylEl (k : Fin 12) : s1 * weylEl k = weylEl (weylMulS1 k) := by
  have h1 : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
  fin_cases k <;> simp only [weylEl, weylMulS1, mul_one, mul_assoc, s1_sq, h1]
  · simp [w0, pow_succ, pow_zero, mul_assoc]
  · simp [w0, pow_succ, pow_zero, mul_assoc, h1]

lemma s2_mul_weylEl (k : Fin 12) : s2 * weylEl k = weylEl (weylMulS2 k) := by
  have h2 : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
  have hw0_alt : w0 = s2 * s1 * s2 * s1 * s2 * s1 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x
    rw [mulVec_w0]; simp only [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    rw [mulVec_s1, mulVec_s2, mulVec_s1, mulVec_s2, mulVec_s1, mulVec_s2]
    ext i; fin_cases i <;> rfl
  fin_cases k <;> simp only [weylEl, weylMulS2, mul_one, mul_assoc, s2_sq, h2]
  · rw [hw0_alt]; simp [mul_assoc]
  · rw [hw0_alt]; simp [mul_assoc, h2]

-- Permutation of each weylEl k
def weylPerm : Fin 12 → (Fin 8 → Fin 8)
  | 0 => id
  | 1 => permS1
  | 2 => permS2
  | 3 => permS2 ∘ permS1
  | 4 => permS1 ∘ permS2
  | 5 => permS1 ∘ permS2 ∘ permS1
  | 6 => permS2 ∘ permS1 ∘ permS2
  | 7 => permS2 ∘ permS1 ∘ permS2 ∘ permS1
  | 8 => permS1 ∘ permS2 ∘ permS1 ∘ permS2
  | 9 => permS1 ∘ permS2 ∘ permS1 ∘ permS2 ∘ permS1
  | 10 => permS2 ∘ permS1 ∘ permS2 ∘ permS1 ∘ permS2
  | 11 => permW0

lemma mulVec_weylEl (k : Fin 12) (x : Fin 8 → K2) :
    (weylEl k).1.mulVec x = fun i => x (weylPerm k i) := by
  fin_cases k <;>
    simp [weylEl, weylPerm, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      mulVec_s1, mulVec_s2, mulVec_w0]

lemma s1_inv_eq : s1⁻¹ = s1 := (eq_inv_of_mul_eq_one_left s1_sq).symm
lemma s2_inv_eq : s2⁻¹ = s2 := (eq_inv_of_mul_eq_one_left s2_sq).symm

lemma s2_conj_expE4 (t : K2) : s2 * expE4 t * s2 = expE4 t := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (s2.1 * (s1.1 * (s2.1 * (expE1 t).1 * s2.1) * s1.1) * s2.1).mulVec x =
    (s1.1 * (s2.1 * (expE1 t).1 * s2.1) * s1.1).mulVec x
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_s2, mulVec_s1, mulVec_s2, mulVec_expE1, mulVec_s2, mulVec_s1, mulVec_s2]
  rw [mulVec_s1, mulVec_s2, mulVec_expE1, mulVec_s2, mulVec_s1]
  ext i; fin_cases i <;> (simp [permS1, permS2]; try ring)

lemma s1_conj_expE6 (t : K2) : s1 * expE6 t * s1 = expE6 t := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (s1.1 * (s2.1 * (s1.1 * (expE2 t).1 * s1.1) * s2.1) * s1.1).mulVec x =
    (s2.1 * (s1.1 * (expE2 t).1 * s1.1) * s2.1).mulVec x
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_s1, mulVec_s2, mulVec_s1, mulVec_expE2, mulVec_s1, mulVec_s2, mulVec_s1]
  rw [mulVec_s2, mulVec_s1, mulVec_expE2, mulVec_s1, mulVec_s2]
  ext i; fin_cases i <;> simp [permS1, permS2]

lemma weylEl_inv_mul_eq (k : Fin 12) :
    (∀ t : K2, (weylEl k)⁻¹ * expE1 t * weylEl k ∈ B2) ∨
    (∀ t : K2, (weylEl (weylMulS1 k))⁻¹ * expE1 t * weylEl (weylMulS1 k) ∈ B2) := by
  have h1 : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
  have h2 : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
  have h0 : ∀ t, (weylEl 0)⁻¹ * expE1 t * weylEl 0 ∈ B2 := fun t => by simpa [weylEl] using expE1_mem_B2 t
  have h2_ : ∀ t, (weylEl 2)⁻¹ * expE1 t * weylEl 2 ∈ B2 := fun t => by
    simpa [weylEl, s2_inv_eq, expE3] using expE3_mem_B2 t
  have h4 : ∀ t, (weylEl 4)⁻¹ * expE1 t * weylEl 4 ∈ B2 := fun t => by
    have : (weylEl 4)⁻¹ * expE1 t * weylEl 4 = expE4 t := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
    rw [this]; exact expE4_mem_B2 t
  have h6 : ∀ t, (weylEl 6)⁻¹ * expE1 t * weylEl 6 ∈ B2 := fun t => by
    have : (weylEl 6)⁻¹ * expE1 t * weylEl 6 = s2 * expE4 t * s2 := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
    rw [this, s2_conj_expE4]; exact expE4_mem_B2 t
  have h8 : ∀ t, (weylEl 8)⁻¹ * expE1 t * weylEl 8 ∈ B2 := fun t => by
    have : (weylEl 8)⁻¹ * expE1 t * weylEl 8 = s1 * (s2 * expE4 t * s2) * s1 := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
    rw [this, s2_conj_expE4]
    have : s1 * expE4 t * s1 = expE3 t := by simp only [expE4, mul_assoc, h1, s1_sq, mul_one]
    rw [this]; exact expE3_mem_B2 t
  have h10 : ∀ t, (weylEl 10)⁻¹ * expE1 t * weylEl 10 ∈ B2 := fun t => by
    have : (weylEl 10)⁻¹ * expE1 t * weylEl 10 = s2 * (s1 * (s2 * expE4 t * s2) * s1) * s2 := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
    rw [this, s2_conj_expE4]
    have : s2 * (s1 * expE4 t * s1) * s2 = expE1 t := by
      simp only [expE4, expE3, mul_assoc, h1, h2, s1_sq, s2_sq, mul_one]
    rw [this]; exact expE1_mem_B2 t
  fin_cases k
  · exact Or.inl h0
  · exact Or.inr h0
  · exact Or.inl h2_
  · exact Or.inr h2_
  · exact Or.inl h4
  · exact Or.inr h4
  · exact Or.inl h6
  · exact Or.inr h6
  · exact Or.inl h8
  · exact Or.inr h8
  · exact Or.inl h10
  · exact Or.inr h10

lemma weylEl_inv_mul_eq_2 (k : Fin 12) :
    (∀ t : K2, (weylEl k)⁻¹ * expE2 t * weylEl k ∈ B2) ∨
    (∀ t : K2, (weylEl (weylMulS2 k))⁻¹ * expE2 t * weylEl (weylMulS2 k) ∈ B2) := by
  have h1 : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
  have h2 : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
  have h0 : ∀ t, (weylEl 0)⁻¹ * expE2 t * weylEl 0 ∈ B2 := fun t => by simpa [weylEl] using expE2_mem_B2 t
  have h1_ : ∀ t, (weylEl 1)⁻¹ * expE2 t * weylEl 1 ∈ B2 := fun t => by
    simpa [weylEl, s1_inv_eq, expE5] using expE5_mem_B2 t
  have h3 : ∀ t, (weylEl 3)⁻¹ * expE2 t * weylEl 3 ∈ B2 := fun t => by
    have : (weylEl 3)⁻¹ * expE2 t * weylEl 3 = expE6 t := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
    rw [this]; exact expE6_mem_B2 t
  have h5 : ∀ t, (weylEl 5)⁻¹ * expE2 t * weylEl 5 ∈ B2 := fun t => by
    have : (weylEl 5)⁻¹ * expE2 t * weylEl 5 = s1 * expE6 t * s1 := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
    rw [this, s1_conj_expE6]; exact expE6_mem_B2 t
  have h7 : ∀ t, (weylEl 7)⁻¹ * expE2 t * weylEl 7 ∈ B2 := fun t => by
    have : (weylEl 7)⁻¹ * expE2 t * weylEl 7 = s2 * (s1 * expE6 t * s1) * s2 := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
    rw [this, s1_conj_expE6]
    have : s2 * expE6 t * s2 = expE5 t := by simp only [expE6, mul_assoc, h2, s2_sq, mul_one]
    rw [this]; exact expE5_mem_B2 t
  have h9 : ∀ t, (weylEl 9)⁻¹ * expE2 t * weylEl 9 ∈ B2 := fun t => by
    have : (weylEl 9)⁻¹ * expE2 t * weylEl 9 = s1 * (s2 * (s1 * expE6 t * s1) * s2) * s1 := by
      simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
    rw [this, s1_conj_expE6]
    have : s1 * (s2 * expE6 t * s2) * s1 = expE2 t := by
      simp only [expE6, expE5, mul_assoc, h1, h2, s1_sq, s2_sq, mul_one]
    rw [this]; exact expE2_mem_B2 t
  fin_cases k
  · exact Or.inl h0
  · exact Or.inl h1_
  · exact Or.inr h0
  · exact Or.inl h3
  · exact Or.inr h1_
  · exact Or.inl h5
  · exact Or.inr h3
  · exact Or.inl h7
  · exact Or.inr h5
  · exact Or.inl h9
  · exact Or.inr h7
  · exact Or.inr h9

lemma tits_s1 (k : Fin 12) {b : SL K2 8} (hb : b ∈ B2) :
    (∃ b₁ ∈ B2, ∃ b₂ ∈ B2, s1 * b * weylEl k = b₁ * weylEl (weylMulS1 k) * b₂) ∨
    (∃ b₁ ∈ B2, ∃ b₂ ∈ B2, s1 * b * weylEl k = b₁ * weylEl k * b₂) := by
  obtain ⟨u, hu, t, hsu, rfl⟩ := B2_s1_factor b hb
  have heq1 : s1 * (u * expE1 t) * weylEl k = (s1 * u * s1) * (s1 * expE1 t * weylEl k) := by
    simp only [mul_assoc]; rw [← mul_assoc s1 s1, s1_sq, one_mul]
  rw [heq1]
  rcases weylEl_inv_mul_eq k with hpos | hneg
  · left
    refine ⟨s1 * u * s1, hsu, (weylEl k)⁻¹ * expE1 t * weylEl k, hpos t, ?_⟩
    rw [← s1_mul_weylEl]; simp [mul_assoc]
  · by_cases ht : t = 0
    · left
      have h0 : expE1 (0 : K2) = 1 := by
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [expE1, matExpE1]
      refine ⟨s1 * u * s1, hsu, 1, B2.one_mem, ?_⟩
      rw [ht, h0, mul_one, mul_one, s1_mul_weylEl]
    · right
      have hwk : weylEl k = s1 * weylEl (weylMulS1 k) := by
        rw [← s1_mul_weylEl, ← mul_assoc, s1_sq, one_mul]
      refine ⟨(s1 * u * s1) * expE1 t⁻¹ * h1 (Units.mk0 t⁻¹ (inv_ne_zero ht)),
        B2.mul_mem (B2.mul_mem hsu (expE1_mem_B2 _)) (h1_mem_B2 _),
        (weylEl (weylMulS1 k))⁻¹ * expE1 t⁻¹ * weylEl (weylMulS1 k), hneg t⁻¹, ?_⟩
      conv_lhs => rw [hwk]
      have hbru := sl2_bruhat_1 ht
      calc (s1 * u * s1) * (s1 * expE1 t * (s1 * weylEl (weylMulS1 k)))
          = (s1 * u * s1) * ((s1 * expE1 t * s1) * weylEl (weylMulS1 k)) := by simp [mul_assoc]
        _ = (s1 * u * s1) * ((expE1 t⁻¹ * h1 (Units.mk0 t⁻¹ (inv_ne_zero ht)) * s1 * expE1 t⁻¹) *
              weylEl (weylMulS1 k)) := by rw [hbru]
        _ = (s1 * u * s1) * expE1 t⁻¹ * h1 (Units.mk0 t⁻¹ (inv_ne_zero ht)) * (s1 * weylEl (weylMulS1 k)) *
              ((weylEl (weylMulS1 k))⁻¹ * expE1 t⁻¹ * weylEl (weylMulS1 k)) := by simp [mul_assoc]
        _ = _ := by rw [← hwk]

lemma tits_s2 (k : Fin 12) {b : SL K2 8} (hb : b ∈ B2) :
    (∃ b₁ ∈ B2, ∃ b₂ ∈ B2, s2 * b * weylEl k = b₁ * weylEl (weylMulS2 k) * b₂) ∨
    (∃ b₁ ∈ B2, ∃ b₂ ∈ B2, s2 * b * weylEl k = b₁ * weylEl k * b₂) := by
  obtain ⟨u, hu, t, hsu, rfl⟩ := B2_s2_factor b hb
  have heq2 : s2 * (u * expE2 t) * weylEl k = (s2 * u * s2) * (s2 * expE2 t * weylEl k) := by
    simp only [mul_assoc]; rw [← mul_assoc s2 s2, s2_sq, one_mul]
  rw [heq2]
  rcases weylEl_inv_mul_eq_2 k with hpos | hneg
  · left
    refine ⟨s2 * u * s2, hsu, (weylEl k)⁻¹ * expE2 t * weylEl k, hpos t, ?_⟩
    rw [← s2_mul_weylEl]; simp [mul_assoc]
  · by_cases ht : t = 0
    · left
      have h0 : expE2 (0 : K2) = 1 := by
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [expE2, matExpE2]
      refine ⟨s2 * u * s2, hsu, 1, B2.one_mem, ?_⟩
      rw [ht, h0, mul_one, mul_one, s2_mul_weylEl]
    · right
      have hwk : weylEl k = s2 * weylEl (weylMulS2 k) := by
        rw [← s2_mul_weylEl, ← mul_assoc, s2_sq, one_mul]
      refine ⟨(s2 * u * s2) * expE2 t⁻¹ * h2 (Units.mk0 t⁻¹ (inv_ne_zero ht)),
        B2.mul_mem (B2.mul_mem hsu (expE2_mem_B2 _)) (h2_mem_B2 _),
        (weylEl (weylMulS2 k))⁻¹ * expE2 t⁻¹ * weylEl (weylMulS2 k), hneg t⁻¹, ?_⟩
      conv_lhs => rw [hwk]
      have hbru := sl2_bruhat_2 ht
      calc (s2 * u * s2) * (s2 * expE2 t * (s2 * weylEl (weylMulS2 k)))
          = (s2 * u * s2) * ((s2 * expE2 t * s2) * weylEl (weylMulS2 k)) := by simp [mul_assoc]
        _ = (s2 * u * s2) * ((expE2 t⁻¹ * h2 (Units.mk0 t⁻¹ (inv_ne_zero ht)) * s2 * expE2 t⁻¹) *
              weylEl (weylMulS2 k)) := by rw [hbru]
        _ = (s2 * u * s2) * expE2 t⁻¹ * h2 (Units.mk0 t⁻¹ (inv_ne_zero ht)) * (s2 * weylEl (weylMulS2 k)) *
              ((weylEl (weylMulS2 k))⁻¹ * expE2 t⁻¹ * weylEl (weylMulS2 k)) := by simp [mul_assoc]
        _ = _ := by rw [← hwk]

lemma expF1_eq_conj (t : K2) : expF1 t = s1 * expE1 t * s1 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change (expF1 t).1.mulVec v = (s1.1 * (expE1 t).1 * s1.1).mulVec v
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_s1, mulVec_expE1, mulVec_s1, mulVec_expF1]
  ext i; fin_cases i <;> simp [permS1] <;> ring

lemma expF2_eq_conj (t : K2) : expF2 t = s2 * expE2 t * s2 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change (expF2 t).1.mulVec v = (s2.1 * (expE2 t).1 * s2.1).mulVec v
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_s2, mulVec_expE2, mulVec_s2, mulVec_expF2]
  ext i; fin_cases i <;> simp [permS2] <;> ring

-- Bruhat decomposition of G2!
lemma bruhat_decomp (g : SL K2 8) (hg : g ∈ G2) :
    ∃ (k : Fin 12) (b₁ : SL K2 8) (_ : b₁ ∈ B2) (b₂ : SL K2 8) (_ : b₂ ∈ B2),
      g = b₁ * weylEl k * b₂ := by
  let S : Set (SL K2 8) := {x | ∃ (k : Fin 12) (b₁ : SL K2 8) (_ : b₁ ∈ B2) (b₂ : SL K2 8) (_ : b₂ ∈ B2),
    x = b₁ * weylEl k * b₂}
  have hleft_B2 : ∀ b ∈ B2, ∀ x ∈ S, b * x ∈ S := by
    rintro b hb x ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨k, b * b₁, B2.mul_mem hb hb₁, b₂, hb₂, by simp [mul_assoc]⟩
  have hleft_s1 : ∀ x ∈ S, s1 * x ∈ S := by
    rintro x ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩
    rcases tits_s1 k hb₁ with ⟨c₁, hc₁, c₂, hc₂, heq⟩ | ⟨c₁, hc₁, c₂, hc₂, heq⟩
    · refine ⟨weylMulS1 k, c₁, hc₁, c₂ * b₂, B2.mul_mem hc₂ hb₂, ?_⟩
      calc s1 * (b₁ * weylEl k * b₂) = (s1 * b₁ * weylEl k) * b₂ := by simp [mul_assoc]
        _ = c₁ * weylEl (weylMulS1 k) * (c₂ * b₂) := by rw [heq]; simp [mul_assoc]
    · refine ⟨k, c₁, hc₁, c₂ * b₂, B2.mul_mem hc₂ hb₂, ?_⟩
      calc s1 * (b₁ * weylEl k * b₂) = (s1 * b₁ * weylEl k) * b₂ := by simp [mul_assoc]
        _ = c₁ * weylEl k * (c₂ * b₂) := by rw [heq]; simp [mul_assoc]
  have hleft_s2 : ∀ x ∈ S, s2 * x ∈ S := by
    rintro x ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩
    rcases tits_s2 k hb₁ with ⟨c₁, hc₁, c₂, hc₂, heq⟩ | ⟨c₁, hc₁, c₂, hc₂, heq⟩
    · refine ⟨weylMulS2 k, c₁, hc₁, c₂ * b₂, B2.mul_mem hc₂ hb₂, ?_⟩
      calc s2 * (b₁ * weylEl k * b₂) = (s2 * b₁ * weylEl k) * b₂ := by simp [mul_assoc]
        _ = c₁ * weylEl (weylMulS2 k) * (c₂ * b₂) := by rw [heq]; simp [mul_assoc]
    · refine ⟨k, c₁, hc₁, c₂ * b₂, B2.mul_mem hc₂ hb₂, ?_⟩
      calc s2 * (b₁ * weylEl k * b₂) = (s2 * b₁ * weylEl k) * b₂ := by simp [mul_assoc]
        _ = c₁ * weylEl k * (c₂ * b₂) := by rw [heq]; simp [mul_assoc]
  have hgen : ∀ y, y ∈ (Set.range expE1 ∪ Set.range expE2 ∪ Set.range expF1 ∪ Set.range expF2 ∪
      Set.range h1 ∪ Set.range h2) → ∀ x ∈ S, y * x ∈ S := by
    rintro y (((((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) x hx
    · exact hleft_B2 _ (expE1_mem_B2 t) x hx
    · exact hleft_B2 _ (expE2_mem_B2 t) x hx
    · rw [expF1_eq_conj, mul_assoc, mul_assoc]
      exact hleft_s1 _ (hleft_B2 _ (expE1_mem_B2 t) _ (hleft_s1 _ hx))
    · rw [expF2_eq_conj, mul_assoc, mul_assoc]
      exact hleft_s2 _ (hleft_B2 _ (expE2_mem_B2 t) _ (hleft_s2 _ hx))
    · exact hleft_B2 _ (h1_mem_B2 t) x hx
    · exact hleft_B2 _ (h2_mem_B2 t) x hx
  have hpres : ∀ a ∈ ChevGen, (∀ x ∈ S, a * x ∈ S) ∧ (∀ x ∈ S, a⁻¹ * x ∈ S) := by
    intro a ha
    refine Subgroup.closure_induction
      (p := fun a _ => (∀ x ∈ S, a * x ∈ S) ∧ (∀ x ∈ S, a⁻¹ * x ∈ S)) ?_ ?_ ?_ ?_ ha
    · intro y hy
      refine ⟨hgen y hy, fun x hx => ?_⟩
      rcases hy with (((((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · rw [show (expE1 t)⁻¹ = expE1 t from (eq_inv_of_mul_eq_one_left (expE1_sq t)).symm]
        exact hleft_B2 _ (expE1_mem_B2 t) x hx
      · rw [show (expE2 t)⁻¹ = expE2 t from (eq_inv_of_mul_eq_one_left (expE2_sq t)).symm]
        exact hleft_B2 _ (expE2_mem_B2 t) x hx
      · have hsq : expF1 t * expF1 t = 1 := by
          rw [expF1_eq_conj]
          calc s1 * expE1 t * s1 * (s1 * expE1 t * s1)
              = s1 * expE1 t * (s1 * s1) * expE1 t * s1 := by simp [mul_assoc]
            _ = s1 * (expE1 t * expE1 t) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
            _ = 1 := by rw [expE1_sq, mul_one, s1_sq]
        rw [show (expF1 t)⁻¹ = expF1 t from (eq_inv_of_mul_eq_one_left hsq).symm, expF1_eq_conj, mul_assoc, mul_assoc]
        exact hleft_s1 _ (hleft_B2 _ (expE1_mem_B2 t) _ (hleft_s1 _ hx))
      · have hsq : expF2 t * expF2 t = 1 := by
          rw [expF2_eq_conj]
          calc s2 * expE2 t * s2 * (s2 * expE2 t * s2)
              = s2 * expE2 t * (s2 * s2) * expE2 t * s2 := by simp [mul_assoc]
            _ = s2 * (expE2 t * expE2 t) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
            _ = 1 := by rw [expE2_sq, mul_one, s2_sq]
        rw [show (expF2 t)⁻¹ = expF2 t from (eq_inv_of_mul_eq_one_left hsq).symm, expF2_eq_conj, mul_assoc, mul_assoc]
        exact hleft_s2 _ (hleft_B2 _ (expE2_mem_B2 t) _ (hleft_s2 _ hx))
      · exact hleft_B2 _ (B2.inv_mem (h1_mem_B2 t)) x hx
      · exact hleft_B2 _ (B2.inv_mem (h2_mem_B2 t)) x hx
    · exact ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
    · intro a b _ _ iha ihb
      refine ⟨fun x hx => by rw [mul_assoc]; exact iha.1 _ (ihb.1 x hx),
        fun x hx => by rw [_root_.mul_inv_rev, mul_assoc]; exact ihb.2 _ (iha.2 x hx)⟩
    · intro a _ iha
      exact ⟨iha.2, fun x hx => by simpa using iha.1 x hx⟩
  have h1S : (1 : SL K2 8) ∈ S := ⟨0, 1, B2.one_mem, 1, B2.one_mem, by simp [weylEl]⟩
  have hgS : g ∈ S := by
    have := (hpres g (G2_eq_ChevGen g hg)).1 1 h1S
    simpa using this
  exact hgS

-- Connectedness of G2: surjective polynomial/Laurent parametrization covering B2 * W * B2!
lemma ClosedConnected_G2 : ClosedConnected G2 := by
  refine ⟨G2_closed, ?_⟩
  let slot1 : K2 → K2 → K2 → SL K2 8 := fun a b c => expE1 a * expF1 b * expE1 c
  let slot2 : K2 → K2 → K2 → SL K2 8 := fun a b c => expE2 a * expF2 b * expE2 c
  let bParam : K2ˣ → K2ˣ → K2 → K2 → K2 → K2 → K2 → K2 → SL K2 8 :=
    fun t₁ t₂ y₁ y₃ y₄ y₅ y₆ y₂ =>
      expE1 y₁ * expE3 y₃ * expE4 y₄ * hT t₁ t₂ * expE5 y₅ * expE6 y₆ * expE2 y₂
  let Φ : (Fin 4 → K2ˣ) → (Fin 30 → K2) → SL K2 8 := fun t z =>
    bParam (t 0) (t 1) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) *
    slot1 (z 6) (z 7) (z 8) * slot2 (z 9) (z 10) (z 11) *
    slot1 (z 12) (z 13) (z 14) * slot2 (z 15) (z 16) (z 17) *
    slot1 (z 18) (z 19) (z 20) * slot2 (z 21) (z 22) (z 23) *
    bParam (t 2) (t 3) (z 24) (z 25) (z 26) (z 27) (z 28) (z 29)
  have hmem : ∀ t z, Φ t z ∈ G2 := by
    intro t z
    have hslot1 : ∀ a b c, slot1 a b c ∈ G2 := fun a b c =>
      G2.mul_mem (G2.mul_mem (expE1_mem_G2 a) (expF1_mem_G2 b)) (expE1_mem_G2 c)
    have hslot2 : ∀ a b c, slot2 a b c ∈ G2 := fun a b c =>
      G2.mul_mem (G2.mul_mem (expE2_mem_G2 a) (expF2_mem_G2 b)) (expE2_mem_G2 c)
    have hbp : ∀ t₁ t₂ y₁ y₃ y₄ y₅ y₆ y₂, bParam t₁ t₂ y₁ y₃ y₄ y₅ y₆ y₂ ∈ G2 :=
      fun t₁ t₂ y₁ y₃ y₄ y₅ y₆ y₂ =>
        G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem
          (expE1_mem_G2 _) (expE3_mem_G2 _)) (expE4_mem_G2 _)) (hT_mem_G2 _ _))
          (expE5_mem_G2 _)) (expE6_mem_G2 _)) (expE2_mem_G2 _)
    exact G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem
      (hbp _ _ _ _ _ _ _ _) (hslot1 _ _ _)) (hslot2 _ _ _)) (hslot1 _ _ _)) (hslot2 _ _ _))
      (hslot1 _ _ _)) (hslot2 _ _ _)) (hbp _ _ _ _ _ _ _ _)
  have hE1_0 : expE1 0 = 1 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x; rw [mulVec_expE1]; ext i; fin_cases i <;> simp
  have hF1_0 : expF1 0 = 1 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x; rw [mulVec_expF1]; ext i; fin_cases i <;> simp
  have hE2_0 : expE2 0 = 1 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x; rw [mulVec_expE2]; ext i; fin_cases i <;> simp
  have hF2_0 : expF2 0 = 1 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x; rw [mulVec_expF2]; ext i; fin_cases i <;> simp
  have hs1_0 : slot1 0 0 0 = 1 := by simp [slot1, hE1_0, hF1_0]
  have hs2_0 : slot2 0 0 0 = 1 := by simp [slot2, hE2_0, hF2_0]
  have hs1_1 : slot1 1 1 1 = s1 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x
    change ((expE1 1).1 * (expF1 1).1 * (expE1 1).1).mulVec x = s1.1.mulVec x
    simp only [← Matrix.mulVec_mulVec]
    rw [mulVec_expE1, mulVec_expF1, mulVec_expE1, mulVec_s1]
    ext i; fin_cases i <;>
      (simp [permS1]; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four, k2_six, k2_ten]))
  have hs2_1 : slot2 1 1 1 = s2 := by
    apply Subtype.ext; apply mat_eq_of_mulVec; intro x
    change ((expE2 1).1 * (expF2 1).1 * (expE2 1).1).mulVec x = s2.1.mulVec x
    simp only [← Matrix.mulVec_mulVec]
    rw [mulVec_expE2, mulVec_expF2, mulVec_expE2, mulVec_s2]
    ext i; fin_cases i <;>
      (simp [permS2]; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))
  have hsurj : ∀ g ∈ G2, ∃ t z, Φ t z = g := by
    intro g hg
    obtain ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩ := bruhat_decomp g hg
    obtain ⟨a₁, a₃, a₄, u₁, u₂, a₅, a₆, a₂, rfl⟩ := B2_factor b₁ hb₁
    obtain ⟨c₁, c₃, c₄, v₁, v₂, c₅, c₆, c₂, rfl⟩ := B2_factor b₂ hb₂
    -- Choose 6-bit pattern for each Weyl element k!
    let bits : Fin 12 → Fin 6 → K2
      | 0 => ![0, 0, 0, 0, 0, 0]
      | 1 => ![1, 0, 0, 0, 0, 0]
      | 2 => ![0, 1, 0, 0, 0, 0]
      | 3 => ![1, 1, 0, 0, 0, 0]
      | 4 => ![0, 1, 1, 0, 0, 0]
      | 5 => ![1, 1, 1, 0, 0, 0]
      | 6 => ![0, 1, 1, 1, 0, 0]
      | 7 => ![1, 1, 1, 1, 0, 0]
      | 8 => ![0, 1, 1, 1, 1, 0]
      | 9 => ![1, 1, 1, 1, 1, 0]
      | 10 => ![0, 1, 1, 1, 1, 1]
      | 11 => ![1, 1, 1, 1, 1, 1]
    have hw_eq : slot1 (bits k 0) (bits k 0) (bits k 0) * slot2 (bits k 1) (bits k 1) (bits k 1) *
        slot1 (bits k 2) (bits k 2) (bits k 2) * slot2 (bits k 3) (bits k 3) (bits k 3) *
        slot1 (bits k 4) (bits k 4) (bits k 4) * slot2 (bits k 5) (bits k 5) (bits k 5) = weylEl k := by
      fin_cases k <;> simp [bits, hs1_0, hs2_0, hs1_1, hs2_1, weylEl, w0, pow_succ, pow_zero, mul_assoc]
    let z : Fin 30 → K2 := fun i =>
      match i.1 with
      | 0 => a₁ | 1 => a₃ | 2 => a₄ | 3 => a₅ | 4 => a₆ | 5 => a₂
      | 6 | 7 | 8 => bits k 0
      | 9 | 10 | 11 => bits k 1
      | 12 | 13 | 14 => bits k 2
      | 15 | 16 | 17 => bits k 3
      | 18 | 19 | 20 => bits k 4
      | 21 | 22 | 23 => bits k 5
      | 24 => c₁ | 25 => c₃ | 26 => c₄ | 27 => c₅ | 28 => c₆ | _ => c₂
    refine ⟨![u₁, u₂, v₁, v₂], z, ?_⟩
    show bParam u₁ u₂ a₁ a₃ a₄ a₅ a₆ a₂ *
      slot1 (bits k 0) (bits k 0) (bits k 0) * slot2 (bits k 1) (bits k 1) (bits k 1) *
      slot1 (bits k 2) (bits k 2) (bits k 2) * slot2 (bits k 3) (bits k 3) (bits k 3) *
      slot1 (bits k 4) (bits k 4) (bits k 4) * slot2 (bits k 5) (bits k 5) (bits k 5) *
      bParam v₁ v₂ c₁ c₃ c₄ c₅ c₆ c₂ = _
    rw [show bParam u₁ u₂ a₁ a₃ a₄ a₅ a₆ a₂ *
        slot1 (bits k 0) (bits k 0) (bits k 0) * slot2 (bits k 1) (bits k 1) (bits k 1) *
        slot1 (bits k 2) (bits k 2) (bits k 2) * slot2 (bits k 3) (bits k 3) (bits k 3) *
        slot1 (bits k 4) (bits k 4) (bits k 4) * slot2 (bits k 5) (bits k 5) (bits k 5) =
        bParam u₁ u₂ a₁ a₃ a₄ a₅ a₆ a₂ *
        (slot1 (bits k 0) (bits k 0) (bits k 0) * slot2 (bits k 1) (bits k 1) (bits k 1) *
        slot1 (bits k 2) (bits k 2) (bits k 2) * slot2 (bits k 3) (bits k 3) (bits k 3) *
        slot1 (bits k 4) (bits k 4) (bits k 4) * slot2 (bits k 5) (bits k 5) (bits k 5)) by simp [mul_assoc]]
    rw [hw_eq]
  have hclear_bp : ∀ (r₁ r₂ : Fin 4) (j₀ j₁ j₂ j₃ j₄ j₅ : Fin 30),
      ∃ P : Index 8 → MvPolynomial (Fin 4 ⊕ Fin 30) K2,
        ∀ (ij : Index 8) (t : Fin 4 → K2ˣ) (z : Fin 30 → K2),
          (∏ r : Fin 4, (t r : K2)) ^ 3 *
            (bParam (t r₁) (t r₂) (z j₀) (z j₁) (z j₂) (z j₃) (z j₄) (z j₅)).1 ij.1 ij.2 =
            eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := by
    intro r₁ r₂ j₀ j₁ j₂ j₃ j₄ j₅
    simpa [bParam, hT] using clear_sl_mul (clear_sl_mul (clear_sl_mul (clear_sl_mul
      (clear_sl_mul (clear_sl_mul (clear_expE1 (L := 4) (M := 30) j₀) (clear_expE3 j₁)) (clear_expE4 j₂))
      (clear_sl_mul (clear_h1 (L := 4) (M := 30) r₁) (clear_h2 r₂)))
      (clear_expE5 j₃)) (clear_expE6 j₄)) (clear_expE2 j₅)
  have hclear_s1 : ∀ (j₀ j₁ j₂ : Fin 30),
      ∃ P : Index 8 → MvPolynomial (Fin 4 ⊕ Fin 30) K2,
        ∀ (ij : Index 8) (t : Fin 4 → K2ˣ) (z : Fin 30 → K2),
          (∏ r : Fin 4, (t r : K2)) ^ 0 * (slot1 (z j₀) (z j₁) (z j₂)).1 ij.1 ij.2 =
            eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := fun j₀ j₁ j₂ =>
    clear_sl_mul (clear_sl_mul (clear_expE1 (L := 4) (M := 30) j₀) (clear_expF1 j₁)) (clear_expE1 j₂)
  have hclear_s2 : ∀ (j₀ j₁ j₂ : Fin 30),
      ∃ P : Index 8 → MvPolynomial (Fin 4 ⊕ Fin 30) K2,
        ∀ (ij : Index 8) (t : Fin 4 → K2ˣ) (z : Fin 30 → K2),
          (∏ r : Fin 4, (t r : K2)) ^ 0 * (slot2 (z j₀) (z j₁) (z j₂)).1 ij.1 ij.2 =
            eval (Sum.elim (fun r => (t r : K2)) z) (P ij) := fun j₀ j₁ j₂ =>
    clear_sl_mul (clear_sl_mul (clear_expE2 (L := 4) (M := 30) j₀) (clear_expF2 j₁)) (clear_expE2 j₂)
  obtain ⟨P, hP⟩ := clear_sl_mul (clear_sl_mul (clear_sl_mul (clear_sl_mul (clear_sl_mul
    (clear_sl_mul (clear_sl_mul (hclear_bp 0 1 0 1 2 3 4 5) (hclear_s1 6 7 8))
    (hclear_s2 9 10 11)) (hclear_s1 12 13 14)) (hclear_s2 15 16 17))
    (hclear_s1 18 19 20)) (hclear_s2 21 22 23)) (hclear_bp 2 3 24 25 26 27 28 29)
  exact vanishes_prime_of_laurent_param G2 Φ hmem hsurj 6 P hP

-- Non-solvability of the two SL_2 subgroups in G2 (using cube root of unity ω in K2)!
lemma exists_omega : ∃ ω : K2, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 0 ∧ ω ≠ 1 := by
  have hnd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K2).natDegree = 2 := by
    compute_degree!
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K2).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]; decide
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K2) hdeg
  have hrel : ω ^ 2 + ω + 1 = 0 := by simpa [Polynomial.IsRoot] using hω
  refine ⟨ω, hrel, ?_, ?_⟩
  · rintro rfl; simp at hrel
  · rintro rfl; simp [k2_add_self] at hrel

lemma expE1_mul (a b : K2) : expE1 a * expE1 b = expE1 (a + b) := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((expE1 a).1 * (expE1 b).1).mulVec x = (expE1 (a + b)).1.mulVec x
  rw [← Matrix.mulVec_mulVec, mulVec_expE1, mulVec_expE1, mulVec_expE1]
  ext i; fin_cases i <;> (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma expE2_mul (a b : K2) : expE2 a * expE2 b = expE2 (a + b) := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((expE2 a).1 * (expE2 b).1).mulVec x = (expE2 (a + b)).1.mulVec x
  rw [← Matrix.mulVec_mulVec, mulVec_expE2, mulVec_expE2, mulVec_expE2]
  ext i; fin_cases i <;> (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]))

lemma h1_conj_expE1 (t : K2ˣ) (x : K2) :
    h1 t * expE1 x * (h1 t)⁻¹ = expE1 ((t : K2) ^ 2 * x) := by
  have hinv : (h1 t)⁻¹ = h1 t⁻¹ := by
    apply (eq_inv_of_mul_eq_one_left _).symm
    apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h1, matH1, Matrix.diagonal_mul_diagonal, (t : K2ˣ).ne_zero, mul_inv_cancel₀, inv_mul_cancel₀]
  rw [hinv]
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((h1 t).1 * (expE1 x).1 * (h1 t⁻¹).1).mulVec v = (expE1 ((t : K2) ^ 2 * x)).1.mulVec v
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_h1, mulVec_expE1, mulVec_h1, mulVec_expE1]
  have ht : (t : K2) ≠ 0 := t.ne_zero
  ext i; fin_cases i <;> (simp; try field_simp [ht])

lemma h2_conj_expE2 (t : K2ˣ) (x : K2) :
    h2 t * expE2 x * (h2 t)⁻¹ = expE2 ((t : K2) ^ 2 * x) := by
  have hinv : (h2 t)⁻¹ = h2 t⁻¹ := by
    apply (eq_inv_of_mul_eq_one_left _).symm
    apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h2, matH2, Matrix.diagonal_mul_diagonal, (t : K2ˣ).ne_zero, mul_inv_cancel₀, inv_mul_cancel₀]
  rw [hinv]
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((h2 t).1 * (expE2 x).1 * (h2 t⁻¹).1).mulVec v = (expE2 ((t : K2) ^ 2 * x)).1.mulVec v
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_h2, mulVec_expE2, mulVec_h2, mulVec_expE2]
  have ht : (t : K2) ≠ 0 := t.ne_zero
  ext i; fin_cases i <;> (simp; try field_simp [ht])

lemma sl2_1_in_derived {H : Subgroup (SL K2 8)} (hB : B2 ≤ H) (hs1 : s1 ∈ H) :
    ∀ n : ℕ, (∀ x : K2, (⟨expE1 x, hB (expE1_mem_B2 x)⟩ : H) ∈ derivedSeries H n) ∧
      (∀ x : K2, (⟨expF1 x, by rw [expF1_eq_conj]; exact H.mul_mem (H.mul_mem hs1 (hB (expE1_mem_B2 x))) hs1⟩ : H) ∈ derivedSeries H n) ∧
      (∀ t : K2ˣ, (⟨h1 t, hB (h1_mem_B2 t)⟩ : H) ∈ derivedSeries H n) := by
  letI : Bracket H H := commutatorElement
  obtain ⟨ω, hω, hω0, _⟩ := exists_omega
  let uω : K2ˣ := Units.mk0 ω hω0
  have hω2 : ω ^ 2 + 1 = ω := k2_eq_of_add_eq_zero (by linear_combination hω)
  have hF1_mem : ∀ x, expF1 x ∈ H := fun x => by
    rw [expF1_eq_conj]; exact H.mul_mem (H.mul_mem hs1 (hB (expE1_mem_B2 x))) hs1
  intro n
  induction n with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | succ n ih =>
    rcases ih with ⟨ihE, ihF, ihH⟩
    have hE : ∀ y : K2, (⟨expE1 y, hB (expE1_mem_B2 y)⟩ : H) ∈ derivedSeries H (n + 1) := by
      intro y
      have hcomm : (⟨expE1 y, hB (expE1_mem_B2 y)⟩ : H) =
          ⁅(⟨h1 uω, hB (h1_mem_B2 uω)⟩ : H), (⟨expE1 (ω⁻¹ * y), hB (expE1_mem_B2 _)⟩ : H)⁆ := by
        apply Subtype.ext
        change expE1 y = h1 uω * expE1 (ω⁻¹ * y) * (h1 uω)⁻¹ * (expE1 (ω⁻¹ * y))⁻¹
        rw [h1_conj_expE1, show (expE1 (ω⁻¹ * y))⁻¹ = expE1 (ω⁻¹ * y) from
          (eq_inv_of_mul_eq_one_left (expE1_sq _)).symm, expE1_mul]
        congr 1; simp only [uω, Units.val_mk0]
        calc y = (ω ^ 2 + 1) * (ω⁻¹ * y) := by rw [hω2]; field_simp [hω0]
          _ = ω ^ 2 * (ω⁻¹ * y) + ω⁻¹ * y := by ring
      rw [hcomm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (ihH uω) (ihE (ω⁻¹ * y))
    have hF : ∀ y : K2, (⟨expF1 y, hF1_mem y⟩ : H) ∈ derivedSeries H (n + 1) := by
      intro y
      have hcomm : (⟨expF1 y, hF1_mem y⟩ : H) =
          ⁅(⟨h1 uω⁻¹, hB (h1_mem_B2 uω⁻¹)⟩ : H), (⟨expF1 (ω⁻¹ * y), hF1_mem _⟩ : H)⁆ := by
        apply Subtype.ext
        change expF1 y = h1 uω⁻¹ * expF1 (ω⁻¹ * y) * (h1 uω⁻¹)⁻¹ * (expF1 (ω⁻¹ * y))⁻¹
        have hs1_h1 : s1 * h1 uω⁻¹ * s1 = h1 uω := by
          apply Subtype.ext; ext i j
          rw [show (s1 * h1 uω⁻¹ * s1).1 = s1.1 * (h1 uω⁻¹).1 * s1.1 from rfl, s1_conj_apply]
          fin_cases i <;> fin_cases j <;> simp [h1, matH1, permS1, uω]
        have hconjF : h1 uω⁻¹ * expF1 (ω⁻¹ * y) * (h1 uω⁻¹)⁻¹ = expF1 (ω ^ 2 * (ω⁻¹ * y)) := by
          rw [expF1_eq_conj, expF1_eq_conj]
          have hinv_s1 : (h1 uω⁻¹)⁻¹ = s1 * (h1 uω)⁻¹ * s1 := by
            have h1s : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
            rw [← hs1_h1]; simp only [_root_.mul_inv_rev, s1_inv_eq, mul_assoc, h1s, s1_sq, mul_one]
          have hmain : h1 uω⁻¹ * (s1 * expE1 (ω⁻¹ * y) * s1) * (h1 uω⁻¹)⁻¹ =
              s1 * (h1 uω * expE1 (ω⁻¹ * y) * (h1 uω)⁻¹) * s1 := by
            rw [hinv_s1, ← hs1_h1]
            have h1s : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
            simp only [mul_assoc, h1s]
          rw [hmain, h1_conj_expE1]; simp [uω]
        have hFsq : (expF1 (ω⁻¹ * y))⁻¹ = expF1 (ω⁻¹ * y) := by
          apply (eq_inv_of_mul_eq_one_left _).symm
          rw [expF1_eq_conj]
          calc s1 * expE1 (ω⁻¹ * y) * s1 * (s1 * expE1 (ω⁻¹ * y) * s1)
              = s1 * expE1 (ω⁻¹ * y) * (s1 * s1) * expE1 (ω⁻¹ * y) * s1 := by simp [mul_assoc]
            _ = s1 * (expE1 (ω⁻¹ * y) * expE1 (ω⁻¹ * y)) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
            _ = 1 := by rw [expE1_sq, mul_one, s1_sq]
        have hFmul : ∀ a b, expF1 a * expF1 b = expF1 (a + b) := fun a b => by
          rw [expF1_eq_conj, expF1_eq_conj, expF1_eq_conj]
          calc s1 * expE1 a * s1 * (s1 * expE1 b * s1)
              = s1 * expE1 a * (s1 * s1) * expE1 b * s1 := by simp [mul_assoc]
            _ = s1 * (expE1 a * expE1 b) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
            _ = s1 * expE1 (a + b) * s1 := by rw [expE1_mul]
        rw [hconjF, hFsq, hFmul]
        congr 1
        calc y = (ω ^ 2 + 1) * (ω⁻¹ * y) := by rw [hω2]; field_simp [hω0]
          _ = ω ^ 2 * (ω⁻¹ * y) + ω⁻¹ * y := by ring
      rw [hcomm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (ihH uω⁻¹) (ihF (ω⁻¹ * y))
    have hs1_in : (⟨s1, hs1⟩ : H) ∈ derivedSeries H (n + 1) := by
      have heq : (⟨s1, hs1⟩ : H) = ⟨expE1 1, hB (expE1_mem_B2 1)⟩ * ⟨expF1 1, hF1_mem 1⟩ *
          ⟨expE1 1, hB (expE1_mem_B2 1)⟩ := by
        apply Subtype.ext; apply Subtype.ext; apply mat_eq_of_mulVec; intro v
        change s1.1.mulVec v = ((expE1 1).1 * (expF1 1).1 * (expE1 1).1).mulVec v
        simp only [← Matrix.mulVec_mulVec]
        rw [mulVec_s1, mulVec_expE1, mulVec_expF1, mulVec_expE1]
        ext i; fin_cases i <;>
          (simp [permS1]; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four, k2_six, k2_ten]))
      rw [heq]
      exact (derivedSeries H (n + 1)).mul_mem ((derivedSeries H (n + 1)).mul_mem (hE 1) (hF 1)) (hE 1)
    have hH : ∀ t : K2ˣ, (⟨h1 t, hB (h1_mem_B2 t)⟩ : H) ∈ derivedSeries H (n + 1) := by
      intro t
      have ht_eq : (⟨h1 t, hB (h1_mem_B2 t)⟩ : H) =
          ⟨expE1 (t : K2), hB (expE1_mem_B2 _)⟩ * ⟨expF1 (t : K2)⁻¹, hF1_mem _⟩ *
          ⟨expE1 (t : K2), hB (expE1_mem_B2 _)⟩ * ⟨s1, hs1⟩ := by
        apply Subtype.ext
        change h1 t = expE1 (t : K2) * expF1 (t : K2)⁻¹ * expE1 (t : K2) * s1
        have hbru := sl2_bruhat_1 (inv_ne_zero t.ne_zero)
        have hu : Units.mk0 (t : K2)⁻¹⁻¹ (inv_ne_zero (inv_ne_zero t.ne_zero)) = t := Units.ext (inv_inv _)
        rw [hu, inv_inv, ← expF1_eq_conj] at hbru
        calc h1 t = (expE1 (t : K2) * expE1 (t : K2)) * h1 t * (s1 * (expE1 (t : K2) * expE1 (t : K2)) * s1) := by
                rw [expE1_sq, one_mul, mul_one, s1_sq, mul_one]
          _ = expE1 (t : K2) * (expE1 (t : K2) * h1 t * s1 * expE1 (t : K2)) * expE1 (t : K2) * s1 := by
                simp [mul_assoc]
          _ = expE1 (t : K2) * expF1 (t : K2)⁻¹ * expE1 (t : K2) * s1 := by rw [← hbru]
      rw [ht_eq]
      exact (derivedSeries H (n + 1)).mul_mem ((derivedSeries H (n + 1)).mul_mem
        ((derivedSeries H (n + 1)).mul_mem (hE _) (hF _)) (hE _)) hs1_in
    exact ⟨hE, hF, hH⟩

lemma sl2_2_in_derived {H : Subgroup (SL K2 8)} (hB : B2 ≤ H) (hs2 : s2 ∈ H) :
    ∀ n : ℕ, (∀ x : K2, (⟨expE2 x, hB (expE2_mem_B2 x)⟩ : H) ∈ derivedSeries H n) ∧
      (∀ x : K2, (⟨expF2 x, by rw [expF2_eq_conj]; exact H.mul_mem (H.mul_mem hs2 (hB (expE2_mem_B2 x))) hs2⟩ : H) ∈ derivedSeries H n) ∧
      (∀ t : K2ˣ, (⟨h2 t, hB (h2_mem_B2 t)⟩ : H) ∈ derivedSeries H n) := by
  letI : Bracket H H := commutatorElement
  obtain ⟨ω, hω, hω0, _⟩ := exists_omega
  let uω : K2ˣ := Units.mk0 ω hω0
  have hω2 : ω ^ 2 + 1 = ω := k2_eq_of_add_eq_zero (by linear_combination hω)
  have hF2_mem : ∀ x, expF2 x ∈ H := fun x => by
    rw [expF2_eq_conj]; exact H.mul_mem (H.mul_mem hs2 (hB (expE2_mem_B2 x))) hs2
  intro n
  induction n with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | succ n ih =>
    rcases ih with ⟨ihE, ihF, ihH⟩
    have hE : ∀ y : K2, (⟨expE2 y, hB (expE2_mem_B2 y)⟩ : H) ∈ derivedSeries H (n + 1) := by
      intro y
      have hcomm : (⟨expE2 y, hB (expE2_mem_B2 y)⟩ : H) =
          ⁅(⟨h2 uω, hB (h2_mem_B2 uω)⟩ : H), (⟨expE2 (ω⁻¹ * y), hB (expE2_mem_B2 _)⟩ : H)⁆ := by
        apply Subtype.ext
        change expE2 y = h2 uω * expE2 (ω⁻¹ * y) * (h2 uω)⁻¹ * (expE2 (ω⁻¹ * y))⁻¹
        rw [h2_conj_expE2, show (expE2 (ω⁻¹ * y))⁻¹ = expE2 (ω⁻¹ * y) from
          (eq_inv_of_mul_eq_one_left (expE2_sq _)).symm, expE2_mul]
        congr 1; simp only [uω, Units.val_mk0]
        calc y = (ω ^ 2 + 1) * (ω⁻¹ * y) := by rw [hω2]; field_simp [hω0]
          _ = ω ^ 2 * (ω⁻¹ * y) + ω⁻¹ * y := by ring
      rw [hcomm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (ihH uω) (ihE (ω⁻¹ * y))
    have hF : ∀ y : K2, (⟨expF2 y, hF2_mem y⟩ : H) ∈ derivedSeries H (n + 1) := by
      intro y
      have hcomm : (⟨expF2 y, hF2_mem y⟩ : H) =
          ⁅(⟨h2 uω⁻¹, hB (h2_mem_B2 uω⁻¹)⟩ : H), (⟨expF2 (ω⁻¹ * y), hF2_mem _⟩ : H)⁆ := by
        apply Subtype.ext
        change expF2 y = h2 uω⁻¹ * expF2 (ω⁻¹ * y) * (h2 uω⁻¹)⁻¹ * (expF2 (ω⁻¹ * y))⁻¹
        have hs2_h2 : s2 * h2 uω⁻¹ * s2 = h2 uω := by
          apply Subtype.ext; ext i j
          rw [show (s2 * h2 uω⁻¹ * s2).1 = s2.1 * (h2 uω⁻¹).1 * s2.1 from rfl, s2_conj_apply]
          fin_cases i <;> fin_cases j <;> simp [h2, matH2, permS2, uω]
        have hconjF : h2 uω⁻¹ * expF2 (ω⁻¹ * y) * (h2 uω⁻¹)⁻¹ = expF2 (ω ^ 2 * (ω⁻¹ * y)) := by
          rw [expF2_eq_conj, expF2_eq_conj]
          have hinv_s2 : (h2 uω⁻¹)⁻¹ = s2 * (h2 uω)⁻¹ * s2 := by
            have h2s : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
            rw [← hs2_h2]; simp only [_root_.mul_inv_rev, s2_inv_eq, mul_assoc, h2s, s2_sq, mul_one]
          have hmain : h2 uω⁻¹ * (s2 * expE2 (ω⁻¹ * y) * s2) * (h2 uω⁻¹)⁻¹ =
              s2 * (h2 uω * expE2 (ω⁻¹ * y) * (h2 uω)⁻¹) * s2 := by
            rw [hinv_s2, ← hs2_h2]
            have h2s : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
            simp only [mul_assoc, h2s]
          rw [hmain, h2_conj_expE2]; simp [uω]
        have hFsq : (expF2 (ω⁻¹ * y))⁻¹ = expF2 (ω⁻¹ * y) := by
          apply (eq_inv_of_mul_eq_one_left _).symm
          rw [expF2_eq_conj]
          calc s2 * expE2 (ω⁻¹ * y) * s2 * (s2 * expE2 (ω⁻¹ * y) * s2)
              = s2 * expE2 (ω⁻¹ * y) * (s2 * s2) * expE2 (ω⁻¹ * y) * s2 := by simp [mul_assoc]
            _ = s2 * (expE2 (ω⁻¹ * y) * expE2 (ω⁻¹ * y)) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
            _ = 1 := by rw [expE2_sq, mul_one, s2_sq]
        have hFmul : ∀ a b, expF2 a * expF2 b = expF2 (a + b) := fun a b => by
          rw [expF2_eq_conj, expF2_eq_conj, expF2_eq_conj]
          calc s2 * expE2 a * s2 * (s2 * expE2 b * s2)
              = s2 * expE2 a * (s2 * s2) * expE2 b * s2 := by simp [mul_assoc]
            _ = s2 * (expE2 a * expE2 b) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
            _ = s2 * expE2 (a + b) * s2 := by rw [expE2_mul]
        rw [hconjF, hFsq, hFmul]
        congr 1
        calc y = (ω ^ 2 + 1) * (ω⁻¹ * y) := by rw [hω2]; field_simp [hω0]
          _ = ω ^ 2 * (ω⁻¹ * y) + ω⁻¹ * y := by ring
      rw [hcomm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator (ihH uω⁻¹) (ihF (ω⁻¹ * y))
    have hs2_in : (⟨s2, hs2⟩ : H) ∈ derivedSeries H (n + 1) := by
      have heq : (⟨s2, hs2⟩ : H) = ⟨expE2 1, hB (expE2_mem_B2 1)⟩ * ⟨expF2 1, hF2_mem 1⟩ *
          ⟨expE2 1, hB (expE2_mem_B2 1)⟩ := by
        apply Subtype.ext; apply Subtype.ext; apply mat_eq_of_mulVec; intro v
        change s2.1.mulVec v = ((expE2 1).1 * (expF2 1).1 * (expE2 1).1).mulVec v
        simp only [← Matrix.mulVec_mulVec]
        rw [mulVec_s2, mulVec_expE2, mulVec_expF2, mulVec_expE2]
        ext i; fin_cases i <;>
          (simp [permS2]; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))
      rw [heq]
      exact (derivedSeries H (n + 1)).mul_mem ((derivedSeries H (n + 1)).mul_mem (hE 1) (hF 1)) (hE 1)
    have hH : ∀ t : K2ˣ, (⟨h2 t, hB (h2_mem_B2 t)⟩ : H) ∈ derivedSeries H (n + 1) := by
      intro t
      have ht_eq : (⟨h2 t, hB (h2_mem_B2 t)⟩ : H) =
          ⟨expE2 (t : K2), hB (expE2_mem_B2 _)⟩ * ⟨expF2 (t : K2)⁻¹, hF2_mem _⟩ *
          ⟨expE2 (t : K2), hB (expE2_mem_B2 _)⟩ * ⟨s2, hs2⟩ := by
        apply Subtype.ext
        change h2 t = expE2 (t : K2) * expF2 (t : K2)⁻¹ * expE2 (t : K2) * s2
        have hbru := sl2_bruhat_2 (inv_ne_zero t.ne_zero)
        have hu : Units.mk0 (t : K2)⁻¹⁻¹ (inv_ne_zero (inv_ne_zero t.ne_zero)) = t := Units.ext (inv_inv _)
        rw [hu, inv_inv, ← expF2_eq_conj] at hbru
        calc h2 t = (expE2 (t : K2) * expE2 (t : K2)) * h2 t * (s2 * (expE2 (t : K2) * expE2 (t : K2)) * s2) := by
                rw [expE2_sq, one_mul, mul_one, s2_sq, mul_one]
          _ = expE2 (t : K2) * (expE2 (t : K2) * h2 t * s2 * expE2 (t : K2)) * expE2 (t : K2) * s2 := by
                simp [mul_assoc]
          _ = expE2 (t : K2) * expF2 (t : K2)⁻¹ * expE2 (t : K2) * s2 := by rw [← hbru]
      rw [ht_eq]
      exact (derivedSeries H (n + 1)).mul_mem ((derivedSeries H (n + 1)).mul_mem
        ((derivedSeries H (n + 1)).mul_mem (hE _) (hF _)) (hE _)) hs2_in
    exact ⟨hE, hF, hH⟩

lemma not_solvable_of_s1 {H : Subgroup (SL K2 8)} (hB : B2 ≤ H) (hs1 : s1 ∈ H) :
    ¬ Group.IsSolvable H := by
  rintro ⟨n, hn⟩
  have hmem := (sl2_1_in_derived hB hs1 n).1 1
  rw [hn, Subgroup.mem_bot] at hmem
  have h01 := congrArg (fun x : H => x.1.1 0 1) hmem
  simp [expE1, matExpE1] at h01

lemma not_solvable_of_s2 {H : Subgroup (SL K2 8)} (hB : B2 ≤ H) (hs2 : s2 ∈ H) :
    ¬ Group.IsSolvable H := by
  rintro ⟨n, hn⟩
  have hmem := (sl2_2_in_derived hB hs2 n).1 1
  rw [hn, Subgroup.mem_bot] at hmem
  have h12 := congrArg (fun x : H => x.1.1 1 2) hmem
  simp [expE2, matExpE2] at h12

-- Key parabolic step: any odd Weyl element in P forces s1 ∈ P; any nonzero even forces s2 ∈ P!
lemma parabolic_odd_gives_s1 {P : Subgroup (SL K2 8)} (hB : B2 ≤ P) {k : Fin 12}
    (hodd : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11) (hw : weylEl k ∈ P) : s1 ∈ P := by
  have hneg : (weylEl (weylMulS1 k))⁻¹ * expE1 1 * weylEl (weylMulS1 k) ∈ B2 := by
    have h1 : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
    have h2 : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
    rcases hodd with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [weylMulS1, weylEl] using expE1_mem_B2 1
    · simpa [weylMulS1, weylEl, s2_inv_eq, expE3] using expE3_mem_B2 1
    · have : (weylEl 4)⁻¹ * expE1 1 * weylEl 4 = expE4 1 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
      rw [show weylMulS1 5 = 4 from rfl, this]; exact expE4_mem_B2 1
    · have : (weylEl 6)⁻¹ * expE1 1 * weylEl 6 = s2 * expE4 1 * s2 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
      rw [show weylMulS1 7 = 6 from rfl, this, s2_conj_expE4]; exact expE4_mem_B2 1
    · have : (weylEl 8)⁻¹ * expE1 1 * weylEl 8 = s1 * (s2 * expE4 1 * s2) * s1 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
      rw [show weylMulS1 9 = 8 from rfl, this, s2_conj_expE4]
      have : s1 * expE4 1 * s1 = expE3 1 := by simp only [expE4, mul_assoc, h1, s1_sq, mul_one]
      rw [this]; exact expE3_mem_B2 1
    · have : (weylEl 10)⁻¹ * expE1 1 * weylEl 10 = s2 * (s1 * (s2 * expE4 1 * s2) * s1) * s2 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE4, expE3, mul_assoc]
      rw [show weylMulS1 11 = 10 from rfl, this, s2_conj_expE4]
      have : s2 * (s1 * expE4 1 * s1) * s2 = expE1 1 := by
        simp only [expE4, expE3, mul_assoc, h1, h2, s1_sq, s2_sq, mul_one]
      rw [this]; exact expE1_mem_B2 1
  have hbru := sl2_bruhat_1 (one_ne_zero : (1 : K2) ≠ 0)
  have hh1 : h1 (Units.mk0 (1 : K2)⁻¹ (inv_ne_zero one_ne_zero)) = 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, matH1]
  rw [hh1, mul_one, inv_one] at hbru
  have hwk : weylEl k = s1 * weylEl (weylMulS1 k) := by
    rw [← s1_mul_weylEl, ← mul_assoc, s1_sq, one_mul]
  have hprod : s1 * expE1 1 * weylEl k =
      expE1 1 * weylEl k * ((weylEl (weylMulS1 k))⁻¹ * expE1 1 * weylEl (weylMulS1 k)) := by
    conv_lhs => rw [hwk]
    calc s1 * expE1 1 * (s1 * weylEl (weylMulS1 k))
        = (s1 * expE1 1 * s1) * weylEl (weylMulS1 k) := by simp [mul_assoc]
      _ = (expE1 1 * s1 * expE1 1) * weylEl (weylMulS1 k) := by rw [hbru]
      _ = expE1 1 * (s1 * weylEl (weylMulS1 k)) * ((weylEl (weylMulS1 k))⁻¹ * expE1 1 * weylEl (weylMulS1 k)) := by
          simp [mul_assoc]
      _ = _ := by rw [← hwk]
  have hmem : s1 * expE1 1 * weylEl k ∈ P := by
    rw [hprod]; exact P.mul_mem (P.mul_mem (hB (expE1_mem_B2 1)) hw) (hB hneg)
  have hs1eq : s1 = (s1 * expE1 1 * weylEl k) * (weylEl k)⁻¹ * (expE1 1)⁻¹ := by group
  rw [hs1eq]
  exact P.mul_mem (P.mul_mem hmem (P.inv_mem hw)) (P.inv_mem (hB (expE1_mem_B2 1)))

lemma parabolic_even_gives_s2 {P : Subgroup (SL K2 8)} (hB : B2 ≤ P) {k : Fin 12}
    (heven : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10) (hw : weylEl k ∈ P) : s2 ∈ P := by
  have hneg : (weylEl (weylMulS2 k))⁻¹ * expE2 1 * weylEl (weylMulS2 k) ∈ B2 := by
    have h1 : ∀ g : SL K2 8, s1 * (s1 * g) = g := fun g => by rw [← mul_assoc, s1_sq, one_mul]
    have h2 : ∀ g : SL K2 8, s2 * (s2 * g) = g := fun g => by rw [← mul_assoc, s2_sq, one_mul]
    rcases heven with rfl | rfl | rfl | rfl | rfl
    · simpa [weylMulS2, weylEl] using expE2_mem_B2 1
    · simpa [weylMulS2, weylEl, s1_inv_eq, expE5] using expE5_mem_B2 1
    · have : (weylEl 3)⁻¹ * expE2 1 * weylEl 3 = expE6 1 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
      rw [show weylMulS2 6 = 3 from rfl, this]; exact expE6_mem_B2 1
    · have : (weylEl 5)⁻¹ * expE2 1 * weylEl 5 = s1 * expE6 1 * s1 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
      rw [show weylMulS2 8 = 5 from rfl, this, s1_conj_expE6]; exact expE6_mem_B2 1
    · have : (weylEl 7)⁻¹ * expE2 1 * weylEl 7 = s2 * (s1 * expE6 1 * s1) * s2 := by
        simp only [weylEl, _root_.mul_inv_rev, s1_inv_eq, s2_inv_eq, expE6, expE5, mul_assoc]
      rw [show weylMulS2 10 = 7 from rfl, this, s1_conj_expE6]
      have : s2 * expE6 1 * s2 = expE5 1 := by simp only [expE6, mul_assoc, h2, s2_sq, mul_one]
      rw [this]; exact expE5_mem_B2 1
  have hbru := sl2_bruhat_2 (one_ne_zero : (1 : K2) ≠ 0)
  have hh2 : h2 (Units.mk0 (1 : K2)⁻¹ (inv_ne_zero one_ne_zero)) = 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h2, matH2]
  rw [hh2, mul_one, inv_one] at hbru
  have hwk : weylEl k = s2 * weylEl (weylMulS2 k) := by
    rw [← s2_mul_weylEl, ← mul_assoc, s2_sq, one_mul]
  have hprod : s2 * expE2 1 * weylEl k =
      expE2 1 * weylEl k * ((weylEl (weylMulS2 k))⁻¹ * expE2 1 * weylEl (weylMulS2 k)) := by
    conv_lhs => rw [hwk]
    calc s2 * expE2 1 * (s2 * weylEl (weylMulS2 k))
        = (s2 * expE2 1 * s2) * weylEl (weylMulS2 k) := by simp [mul_assoc]
      _ = (expE2 1 * s2 * expE2 1) * weylEl (weylMulS2 k) := by rw [hbru]
      _ = expE2 1 * (s2 * weylEl (weylMulS2 k)) * ((weylEl (weylMulS2 k))⁻¹ * expE2 1 * weylEl (weylMulS2 k)) := by
          simp [mul_assoc]
      _ = _ := by rw [← hwk]
  have hmem : s2 * expE2 1 * weylEl k ∈ P := by
    rw [hprod]; exact P.mul_mem (P.mul_mem (hB (expE2_mem_B2 1)) hw) (hB hneg)
  have hs2eq : s2 = (s2 * expE2 1 * weylEl k) * (weylEl k)⁻¹ * (expE2 1)⁻¹ := by group
  rw [hs2eq]
  exact P.mul_mem (P.mul_mem hmem (P.inv_mem hw)) (P.inv_mem (hB (expE2_mem_B2 1)))

-- BorelSubgroup G2 B2!
lemma BorelSubgroup_G2_B2 : BorelSubgroup G2 B2 := by
  refine ⟨fun _ h => h.1, ClosedConnected_B2, B2_solvable, fun H hBH hHG _ hHsolv => ?_⟩
  apply le_antisymm _ hBH
  intro g hg
  obtain ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩ := bruhat_decomp g (hHG hg)
  have hwH : weylEl k ∈ H := by
    have : weylEl k = b₁⁻¹ * (b₁ * weylEl k * b₂) * b₂⁻¹ := by group
    rw [this]; exact H.mul_mem (H.mul_mem (H.inv_mem (hBH hb₁)) hg) (H.inv_mem (hBH hb₂))
  by_cases hk : k = 0
  · subst hk; simpa [weylEl] using B2.mul_mem hb₁ hb₂
  · exfalso
    have hcase : (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11) ∨
        (k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10) := by
      fin_cases k <;> simp_all
    rcases hcase with hodd | heven
    · exact not_solvable_of_s1 hBH (parabolic_odd_gives_s1 hBH hodd hwH) hHsolv
    · exact not_solvable_of_s2 hBH (parabolic_even_gives_s2 hBH heven hwH) hHsolv

-- Helper: block-upper-triangular zeros for P1 = B2 ∪ B2*s1*B2 and P2 = B2 ∪ B2*s2*B2!
lemma P1_zero_entries {g : SL K2 8}
    (hg : g ∈ B2 ∨ ∃ b₁ ∈ B2, ∃ b₂ ∈ B2, g = b₁ * s1 * b₂)
    {i j : Fin 8} (hij : (2 ≤ i.1 ∧ j.1 ≤ 1) ∨ (6 ≤ i.1 ∧ j.1 ≤ 5)) : g.1 i j = 0 := by
  rcases hg with hb | ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  · exact hb.2 i j (by omega)
  · change (b₁.1 * s1.1 * b₂.1) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hjm : j < m
    · rw [hb₂.2 m j hjm, mul_zero]
    · rw [Matrix.mul_apply]
      have h0 : (∑ r : Fin 8, b₁.1 i r * s1.1 r m) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : r < i
        · rw [hb₁.2 i r hri, zero_mul]
        · have hne : m ≠ permS1 r := by
            fin_cases r <;> fin_cases m <;> simp_all [permS1] <;> omega
          have hs0 : s1.1 r m = 0 := by
            have hmv := congrFun (mulVec_s1 (Pi.single m 1)) r
            rw [mulVec_single_one] at hmv; dsimp only at hmv
            rw [hmv, Pi.single_apply, if_neg (Ne.symm hne)]
          rw [hs0, mul_zero]
      rw [h0, zero_mul]

lemma P2_zero_entries {g : SL K2 8}
    (hg : g ∈ B2 ∨ ∃ b₁ ∈ B2, ∃ b₂ ∈ B2, g = b₁ * s2 * b₂)
    {i j : Fin 8} (hij : (1 ≤ i.1 ∧ j.1 = 0) ∨ (3 ≤ i.1 ∧ j.1 ≤ 2) ∨
      (5 ≤ i.1 ∧ j.1 ≤ 4) ∨ (i.1 = 7 ∧ j.1 ≤ 6)) : g.1 i j = 0 := by
  rcases hg with hb | ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  · exact hb.2 i j (by omega)
  · change (b₁.1 * s2.1 * b₂.1) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hjm : j < m
    · rw [hb₂.2 m j hjm, mul_zero]
    · rw [Matrix.mul_apply]
      have h0 : (∑ r : Fin 8, b₁.1 i r * s2.1 r m) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : r < i
        · rw [hb₁.2 i r hri, zero_mul]
        · have hne : m ≠ permS2 r := by
            fin_cases r <;> fin_cases m <;> simp_all [permS2] <;> omega
          have hs0 : s2.1 r m = 0 := by
            have hmv := congrFun (mulVec_s2 (Pi.single m 1)) r
            rw [mulVec_single_one] at hmv; dsimp only at hmv
            rw [hmv, Pi.single_apply, if_neg (Ne.symm hne)]
          rw [hs0, mul_zero]
      rw [h0, zero_mul]

lemma weylPerm_bijective (k : Fin 12) : Function.Bijective (weylPerm k) := by
  have hs1 : Function.Bijective permS1 :=
    Function.Involutive.bijective fun i => by fin_cases i <;> rfl
  have hs2 : Function.Bijective permS2 :=
    Function.Involutive.bijective fun i => by fin_cases i <;> rfl
  have hw0 : Function.Bijective permW0 :=
    Function.Involutive.bijective fun i => by fin_cases i <;> rfl
  fin_cases k
  · exact Function.bijective_id
  · exact hs1
  · exact hs2
  · exact hs2.comp hs1
  · exact hs1.comp hs2
  · exact hs1.comp (hs2.comp hs1)
  · exact hs2.comp (hs1.comp hs2)
  · exact hs2.comp (hs1.comp (hs2.comp hs1))
  · exact hs1.comp (hs2.comp (hs1.comp hs2))
  · exact hs1.comp (hs2.comp (hs1.comp (hs2.comp hs1)))
  · exact hs2.comp (hs1.comp (hs2.comp (hs1.comp hs2)))
  · exact hw0

lemma weylEl_entry (k : Fin 12) (a b : Fin 8) :
    (weylEl k).1 a b = if b = weylPerm k a then 1 else 0 := by
  have hmv := congrFun (mulVec_weylEl k (Pi.single b 1)) a
  rw [mulVec_single_one] at hmv; dsimp only at hmv
  rw [hmv, Pi.single_apply]
  by_cases h : b = weylPerm k a
  · subst h; simp
  · simp [h, Ne.symm h]

lemma weylEl_conj_apply (k : Fin 12) (M : Mat K2 8) (i j : Fin 8) :
    ((weylEl k).1 * M * (weylEl k)⁻¹.1) i j = M (weylPerm k i) (weylPerm k j) := by
  have hbij := weylPerm_bijective k
  have hinv_t : (weylEl k)⁻¹.1 = (weylEl k).1.transpose := by
    have hmul : (weylEl k).1.transpose * (weylEl k).1 = 1 := by
      apply mat_eq_of_mulVec; intro x
      ext a
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weylEl_entry]
      obtain ⟨r, rfl⟩ := hbij.2 a
      rw [Finset.sum_eq_single r]
      · simp only [if_pos rfl, one_mul]
        rw [Finset.sum_eq_single (weylPerm k r)]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hsr
        have hne : weylPerm k r ≠ weylPerm k s := fun h => hsr (hbij.1 h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul' : (weylEl k).1.transpose * (weylEl k).1 = (weylEl k)⁻¹.1 * (weylEl k).1 := by
      rw [hmul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
    have := congrArg (· * (weylEl k)⁻¹.1) hmul'
    simp only [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel] at this
    simpa using this.symm
  rw [hinv_t]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, weylEl_entry]
  rw [Finset.sum_eq_single (weylPerm k j)]
  · rw [if_pos rfl, mul_one, Finset.sum_eq_single (weylPerm k i)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P1_W_covers : ∀ i j : Fin 8, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
    ∃ k : Fin 12, ∃ a b : Fin 8, weylPerm k a = i ∧ weylPerm k b = j ∧
      ((2 ≤ a.1 ∧ b.1 ≤ 1) ∨ (6 ≤ a.1 ∧ b.1 ≤ 5)) := by decide

lemma P2_W_covers : ∀ i j : Fin 8, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) →
    ∃ k : Fin 12, ∃ a b : Fin 8, weylPerm k a = i ∧ weylPerm k b = j ∧
      ((1 ≤ a.1 ∧ b.1 = 0) ∨ (3 ≤ a.1 ∧ b.1 ≤ 2) ∨ (5 ≤ a.1 ∧ b.1 ≤ 4) ∨ (a.1 = 7 ∧ b.1 ≤ 6)) := by decide

lemma weylEl_mem_G2 (k : Fin 12) : weylEl k ∈ G2 := by
  have h1 := s1_mem_G2; have h2 := s2_mem_G2
  fin_cases k
  · exact G2.one_mem
  · exact h1
  · exact h2
  · exact G2.mul_mem h1 h2
  · exact G2.mul_mem h2 h1
  · exact G2.mul_mem (G2.mul_mem h1 h2) h1
  · exact G2.mul_mem (G2.mul_mem h2 h1) h2
  · exact G2.mul_mem (G2.mul_mem (G2.mul_mem h1 h2) h1) h2
  · exact G2.mul_mem (G2.mul_mem (G2.mul_mem h2 h1) h2) h1
  · exact G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem h1 h2) h1) h2) h1
  · exact G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem h2 h1) h2) h1) h2
  · exact w0_mem_G2

-- Semisimple G2!
lemma Semisimple_G2 : Semisimple G2 := by
  refine ⟨ClosedConnected_G2, fun H hHG _ hHsolv hHnorm => ?_⟩
  have hconj : ∀ g ∈ G2, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g hg h hh
    exact hHnorm.conj_mem ⟨h, hHG hh⟩ hh ⟨g, hg⟩
  let P : Subgroup (SL K2 8) := H ⊔ B2
  have hBP : B2 ≤ P := le_sup_right
  have hHP : H ≤ P := le_sup_left
  have hPG : P ≤ G2 := sup_le hHG (fun _ h => h.1)
  by_cases hs12 : s1 ∈ P ∧ s2 ∈ P
  · -- Case 1: P = G2, impossible since G2 is not solvable!
    exfalso
    have hChevP : ChevGen ≤ P := by
      rw [ChevGen, Subgroup.closure_le]
      rintro y (((((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · exact hBP (expE1_mem_B2 t)
      · exact hBP (expE2_mem_B2 t)
      · rw [expF1_eq_conj]; exact P.mul_mem (P.mul_mem hs12.1 (hBP (expE1_mem_B2 t))) hs12.1
      · rw [expF2_eq_conj]; exact P.mul_mem (P.mul_mem hs12.2 (hBP (expE2_mem_B2 t))) hs12.2
      · exact hBP (h1_mem_B2 t)
      · exact hBP (h2_mem_B2 t)
    have hHB : ∀ g ∈ G2, ∃ h ∈ H, ∃ b ∈ B2, g = h * b := by
      let HB : Subgroup (SL K2 8) := {
        carrier := {g | ∃ h ∈ H, ∃ b ∈ B2, g = h * b}
        one_mem' := ⟨1, H.one_mem, 1, B2.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, b₁, hb₁, rfl⟩ ⟨h₂, hh₂, b₂, hb₂, rfl⟩
          refine ⟨h₁ * (b₁ * h₂ * b₁⁻¹), H.mul_mem hh₁ (hconj b₁ hb₁.1 h₂ hh₂),
            b₁ * b₂, B2.mul_mem hb₁ hb₂, by group⟩
        inv_mem' := by
          rintro _ ⟨h, hh, b, hb, rfl⟩
          refine ⟨b⁻¹ * h⁻¹ * b, by simpa using hconj b⁻¹ (G2.inv_mem hb.1) h⁻¹ (H.inv_mem hh),
            b⁻¹, B2.inv_mem hb, by group⟩ }
      have hP_le : P ≤ HB := sup_le
        (fun h hh => ⟨h, hh, 1, B2.one_mem, by simp⟩)
        (fun b hb => ⟨1, H.one_mem, b, hb, by simp⟩)
      intro g hg
      exact hP_le (hChevP (G2_eq_ChevGen g hg))
    -- Show derivedSeries G2 n ⊆ H * derivedSeries B2 n by induction on n!
    have hds : ∀ n : ℕ, ∀ x : G2, x ∈ derivedSeries G2 n →
        ∃ h ∈ H, ∃ b : B2, b ∈ derivedSeries B2 n ∧ x.1 = h * b.1 := by
      intro n
      induction n with
      | zero =>
        intro x _
        obtain ⟨h, hh, b, hb, heq⟩ := hHB x.1 x.2
        exact ⟨h, hh, ⟨b, hb⟩, trivial, heq⟩
      | succ n ih =>
        let S : Subgroup G2 := {
          carrier := {x | ∃ h ∈ H, ∃ b : B2, b ∈ derivedSeries B2 (n + 1) ∧ x.1 = h * b.1}
          one_mem' := ⟨1, H.one_mem, 1, (derivedSeries B2 (n + 1)).one_mem, by simp⟩
          mul_mem' := by
            rintro x y ⟨h₁, hh₁, b₁, hb₁, hx⟩ ⟨h₂, hh₂, b₂, hb₂, hy⟩
            refine ⟨h₁ * (b₁.1 * h₂ * b₁.1⁻¹), H.mul_mem hh₁ (hconj b₁.1 b₁.2.1 h₂ hh₂),
              b₁ * b₂, (derivedSeries B2 (n + 1)).mul_mem hb₁ hb₂, ?_⟩
            change x.1 * y.1 = _
            rw [hx, hy]; simp only [Subgroup.coe_mul]; group
          inv_mem' := by
            rintro x ⟨h, hh, b, hb, hx⟩
            refine ⟨b.1⁻¹ * h⁻¹ * b.1, by simpa using hconj b.1⁻¹ (G2.inv_mem b.2.1) h⁻¹ (H.inv_mem hh),
              b⁻¹, (derivedSeries B2 (n + 1)).inv_mem hb, ?_⟩
            change x.1⁻¹ = _
            rw [hx]; simp only [Subgroup.coe_inv]; group }
        intro x hx
        suffices hle : derivedSeries G2 (n + 1) ≤ S from hle hx
        rw [derivedSeries_succ, Subgroup.commutator_le]
        intro a ha c hc
        obtain ⟨h₁, hh₁, b₁, hb₁, haeq⟩ := ih a ha
        obtain ⟨h₂, hh₂, b₂, hb₂, hceq⟩ := ih c hc
        have hcommH : (a * c * a⁻¹ * c⁻¹).1 * (b₁.1 * b₂.1 * b₁.1⁻¹ * b₂.1⁻¹)⁻¹ ∈ H := by
          change a.1 * c.1 * a.1⁻¹ * c.1⁻¹ * _ ∈ H
          rw [haeq, hceq]
          have h1 : h₁ * b₁.1 * (h₂ * b₂.1) * (h₁ * b₁.1)⁻¹ * (h₂ * b₂.1)⁻¹ *
              (b₁.1 * b₂.1 * b₁.1⁻¹ * b₂.1⁻¹)⁻¹ =
              h₁ * (b₁.1 * h₂ * b₁.1⁻¹) * ((b₁.1 * b₂.1 * b₁.1⁻¹) * h₁⁻¹ * (b₁.1 * b₂.1 * b₁.1⁻¹)⁻¹) *
              ((b₁.1 * b₂.1 * b₁.1⁻¹ * b₂.1⁻¹) * h₂⁻¹ * (b₁.1 * b₂.1 * b₁.1⁻¹ * b₂.1⁻¹)⁻¹) := by group
          rw [h1]
          exact H.mul_mem (H.mul_mem (H.mul_mem hh₁ (hconj _ b₁.2.1 _ hh₂))
            (hconj _ (G2.mul_mem (G2.mul_mem b₁.2.1 b₂.2.1) (G2.inv_mem b₁.2.1)) _ (H.inv_mem hh₁)))
            (hconj _ (G2.mul_mem (G2.mul_mem (G2.mul_mem b₁.2.1 b₂.2.1) (G2.inv_mem b₁.2.1))
              (G2.inv_mem b₂.2.1)) _ (H.inv_mem hh₂))
        letI : Bracket B2 B2 := commutatorElement
        refine ⟨_, hcommH, ⁅b₁, b₂⁆, ?_, ?_⟩
        · rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hb₁ hb₂
        · change (a * c * a⁻¹ * c⁻¹).1 = _
          simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
          group
    -- Since B2 is solvable, derivedSeries G2 8 ≤ H!
    obtain ⟨m, hm⟩ := hHsolv
    obtain ⟨k, hk⟩ := B2_solvable
    have hG2_le_H : ∀ x : G2, x ∈ derivedSeries G2 k → x.1 ∈ H := by
      intro x hx
      obtain ⟨h, hh, b, hb, heq⟩ := hds k x hx
      rw [hk, Subgroup.mem_bot] at hb
      rw [heq, hb]; simpa using hh
    have hG2_solv : ∀ j : ℕ, ∀ x : G2, x ∈ derivedSeries G2 (k + j) →
        ∃ y : H, y ∈ derivedSeries H j ∧ y.1 = x.1 := by
      intro j
      induction j with
      | zero =>
        intro x hx
        exact ⟨⟨x.1, hG2_le_H x hx⟩, trivial, rfl⟩
      | succ j ih =>
        let T : Subgroup G2 := {
          carrier := {x | ∃ y : H, y ∈ derivedSeries H (j + 1) ∧ y.1 = x.1}
          one_mem' := ⟨1, (derivedSeries H (j + 1)).one_mem, rfl⟩
          mul_mem' := by
            rintro x z ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩
            exact ⟨y₁ * y₂, (derivedSeries H (j + 1)).mul_mem hy₁ hy₂, by change y₁.1 * y₂.1 = x.1 * z.1; rw [h1, h2]⟩
          inv_mem' := by
            rintro x ⟨y, hy, h1⟩
            exact ⟨y⁻¹, (derivedSeries H (j + 1)).inv_mem hy, by change y.1⁻¹ = x.1⁻¹; rw [h1]⟩ }
        intro x hx
        suffices hle : derivedSeries G2 (k + (j + 1)) ≤ T from hle hx
        rw [show k + (j + 1) = (k + j) + 1 by omega, derivedSeries_succ, Subgroup.commutator_le]
        intro a ha c hc
        obtain ⟨y₁, hy₁, h1⟩ := ih a ha
        obtain ⟨y₂, hy₂, h2⟩ := ih c hc
        letI : Bracket H H := commutatorElement
        refine ⟨⁅y₁, y₂⁆, ?_, ?_⟩
        · rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hy₁ hy₂
        · change y₁.1 * y₂.1 * y₁.1⁻¹ * y₂.1⁻¹ = a.1 * c.1 * a.1⁻¹ * c.1⁻¹
          rw [h1, h2]
    have hbot : derivedSeries G2 (k + m) = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      obtain ⟨y, hy, hyx⟩ := hG2_solv m x hx
      rw [hm, Subgroup.mem_bot] at hy
      rw [Subgroup.mem_bot]; apply Subtype.ext; rw [← hyx, hy]; rfl
    exact not_solvable_of_s1 (fun _ h => h.1) s1_mem_G2 ⟨k + m, hbot⟩
  · -- Case 2: s1 ∉ P or s2 ∉ P! Then every h ∈ H is diagonal!
    have hdiag_all : ∀ h ∈ H, ∀ i j : Fin 8, i ≠ j → h.1 i j = 0 := by
      intro h hh
      have hoff : ∀ i j : Fin 8, i ≠ j → ¬ (i = 3 ∧ j = 4) → ¬ (i = 4 ∧ j = 3) → h.1 i j = 0 := by
        rcases not_and_or.mp hs12 with hs1_not | hs2_not
        · -- s1 ∉ P, so P ≤ P2!
          have hP2 : ∀ g ∈ P, g ∈ B2 ∨ ∃ b₁ ∈ B2, ∃ b₂ ∈ B2, g = b₁ * s2 * b₂ := by
            intro g hg
            obtain ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩ := bruhat_decomp g (hPG hg)
            have hwP : weylEl k ∈ P := by
              have : weylEl k = b₁⁻¹ * (b₁ * weylEl k * b₂) * b₂⁻¹ := by group
              rw [this]; exact P.mul_mem (P.mul_mem (P.inv_mem (hBP hb₁)) hg) (P.inv_mem (hBP hb₂))
            fin_cases k
            · exact Or.inl (by simpa [weylEl] using B2.mul_mem hb₁ hb₂)
            · exact absurd (parabolic_odd_gives_s1 hBP (by simp) hwP) hs1_not
            · exact Or.inr ⟨b₁, hb₁, b₂, hb₂, rfl⟩
            · exact absurd (parabolic_odd_gives_s1 hBP (by simp) hwP) hs1_not
            · have hs2 : s2 ∈ P := parabolic_even_gives_s2 hBP (by simp) hwP
              have hw1 : weylEl 1 ∈ P := by
                simpa [weylMulS2, s2_mul_weylEl] using P.mul_mem hs2 hwP
              exact absurd (parabolic_odd_gives_s1 hBP (by simp) hw1) hs1_not
            · exact absurd (parabolic_odd_gives_s1 hBP (by simp) hwP) hs1_not
            · have hs2 : s2 ∈ P := parabolic_even_gives_s2 hBP (by simp) hwP
              have hw3 : weylEl 3 ∈ P := by
                simpa [weylMulS2, s2_mul_weylEl] using P.mul_mem hs2 hwP
              exact absurd (parabolic_odd_gives_s1 hBP (by simp) hw3) hs1_not
            · exact absurd (parabolic_odd_gives_s1 hBP (by simp) hwP) hs1_not
            · have hs2 : s2 ∈ P := parabolic_even_gives_s2 hBP (by simp) hwP
              have hw5 : weylEl 5 ∈ P := by
                simpa [weylMulS2, s2_mul_weylEl] using P.mul_mem hs2 hwP
              exact absurd (parabolic_odd_gives_s1 hBP (by simp) hw5) hs1_not
            · exact absurd (parabolic_odd_gives_s1 hBP (by simp) hwP) hs1_not
            · have hs2 : s2 ∈ P := parabolic_even_gives_s2 hBP (by simp) hwP
              have hw7 : weylEl 7 ∈ P := by
                simpa [weylMulS2, s2_mul_weylEl] using P.mul_mem hs2 hwP
              exact absurd (parabolic_odd_gives_s1 hBP (by simp) hw7) hs1_not
            · exact absurd (parabolic_odd_gives_s1 hBP (by simp) hwP) hs1_not
          have hW0 : ∀ (k : Fin 12) (a b : Fin 8),
              ((1 ≤ a.1 ∧ b.1 = 0) ∨ (3 ≤ a.1 ∧ b.1 ≤ 2) ∨ (5 ≤ a.1 ∧ b.1 ≤ 4) ∨ (a.1 = 7 ∧ b.1 ≤ 6)) →
              h.1 (weylPerm k a) (weylPerm k b) = 0 := fun k a b hab => by
            rw [← weylEl_conj_apply k h.1 a b]
            exact P2_zero_entries (hP2 _ (hHP (hconj _ (weylEl_mem_G2 k) h hh))) hab
          intro i j hij h34 h43
          obtain ⟨k, a, b, rfl, rfl, hab⟩ := P2_W_covers i j hij h34 h43
          exact hW0 k a b hab
        · -- s2 ∉ P, so P ≤ P1!
          have hP1 : ∀ g ∈ P, g ∈ B2 ∨ ∃ b₁ ∈ B2, ∃ b₂ ∈ B2, g = b₁ * s1 * b₂ := by
            intro g hg
            obtain ⟨k, b₁, hb₁, b₂, hb₂, rfl⟩ := bruhat_decomp g (hPG hg)
            have hwP : weylEl k ∈ P := by
              have : weylEl k = b₁⁻¹ * (b₁ * weylEl k * b₂) * b₂⁻¹ := by group
              rw [this]; exact P.mul_mem (P.mul_mem (P.inv_mem (hBP hb₁)) hg) (P.inv_mem (hBP hb₂))
            fin_cases k
            · exact Or.inl (by simpa [weylEl] using B2.mul_mem hb₁ hb₂)
            · exact Or.inr ⟨b₁, hb₁, b₂, hb₂, rfl⟩
            · exact absurd (parabolic_even_gives_s2 hBP (by simp) hwP) hs2_not
            · have hs1 : s1 ∈ P := parabolic_odd_gives_s1 hBP (by simp) hwP
              have hw2 : weylEl 2 ∈ P := by
                simpa [weylMulS1, s1_mul_weylEl] using P.mul_mem hs1 hwP
              exact absurd (parabolic_even_gives_s2 hBP (by simp) hw2) hs2_not
            · exact absurd (parabolic_even_gives_s2 hBP (by simp) hwP) hs2_not
            · have hs1 : s1 ∈ P := parabolic_odd_gives_s1 hBP (by simp) hwP
              have hw4 : weylEl 4 ∈ P := by
                simpa [weylMulS1, s1_mul_weylEl] using P.mul_mem hs1 hwP
              exact absurd (parabolic_even_gives_s2 hBP (by simp) hw4) hs2_not
            · exact absurd (parabolic_even_gives_s2 hBP (by simp) hwP) hs2_not
            · have hs1 : s1 ∈ P := parabolic_odd_gives_s1 hBP (by simp) hwP
              have hw6 : weylEl 6 ∈ P := by
                simpa [weylMulS1, s1_mul_weylEl] using P.mul_mem hs1 hwP
              exact absurd (parabolic_even_gives_s2 hBP (by simp) hw6) hs2_not
            · exact absurd (parabolic_even_gives_s2 hBP (by simp) hwP) hs2_not
            · have hs1 : s1 ∈ P := parabolic_odd_gives_s1 hBP (by simp) hwP
              have hw8 : weylEl 8 ∈ P := by
                simpa [weylMulS1, s1_mul_weylEl] using P.mul_mem hs1 hwP
              exact absurd (parabolic_even_gives_s2 hBP (by simp) hw8) hs2_not
            · exact absurd (parabolic_even_gives_s2 hBP (by simp) hwP) hs2_not
            · have hs1 : s1 ∈ P := parabolic_odd_gives_s1 hBP (by simp) hwP
              have hw10 : weylEl 10 ∈ P := by
                simpa [weylMulS1, s1_mul_weylEl] using P.mul_mem hs1 hwP
              exact absurd (parabolic_even_gives_s2 hBP (by simp) hw10) hs2_not
          have hW0 : ∀ (k : Fin 12) (a b : Fin 8),
              ((2 ≤ a.1 ∧ b.1 ≤ 1) ∨ (6 ≤ a.1 ∧ b.1 ≤ 5)) →
              h.1 (weylPerm k a) (weylPerm k b) = 0 := fun k a b hab => by
            rw [← weylEl_conj_apply k h.1 a b]
            exact P1_zero_entries (hP1 _ (hHP (hconj _ (weylEl_mem_G2 k) h hh))) hab
          intro i j hij h34 h43
          obtain ⟨k, a, b, rfl, rfl, hab⟩ := P1_W_covers i j hij h34 h43
          exact hW0 k a b hab
      -- Now deduce h 3 4 = 0 and h 4 3 = 0 from h ∈ G2!
      have h00_ne : h.1 0 0 ≠ 0 := by
        intro h0
        have hdet := h.2
        have hcol0 : ∀ i : Fin 8, h.1 i 0 = 0 := fun i => by
          by_cases hi : i = 0
          · subst hi; exact h0
          · exact hoff i 0 hi (by omega) (by omega)
        have hzero : h.1.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
        rw [hdet] at hzero; exact one_ne_zero hzero
      have h33_43 : h.1 3 3 = 1 ∧ h.1 4 3 = 0 ∧ h.1 3 4 = 0 ∧ h.1 4 4 = 1 := by
        have hfix := G2_fix_oneO (hHG hh)
        have hm0 := congrFun (hHG hh e0Vec (Pi.single 0 1)) 0
        have he0u : zornMul e0Vec (Pi.single 0 1) = Pi.single 0 1 := by
          ext i; fin_cases i <;> simp [zornMul, e0Vec]
        rw [he0u] at hm0
        have hmv0 : h.1.mulVec (Pi.single 0 1) = fun i => if i = 0 then h.1 0 0 else 0 := by
          ext i; rw [mulVec_single_one]
          by_cases hi : i = 0
          · subst hi; simp
          · simp [hi, hoff i 0 hi (by omega) (by omega)]
        have he0_single : e0Vec = Pi.single 3 (1 : K2) := by
          ext j; fin_cases j <;> simp [e0Vec]
        have hmve0 : h.1.mulVec e0Vec = fun i => if i = 3 then h.1 3 3 else if i = 4 then h.1 4 3 else 0 := by
          ext i; rw [he0_single, mulVec_single_one]
          by_cases hi3 : i = 3
          · subst hi3; simp
          · by_cases hi4 : i = 4
            · subst hi4; simp
            · simp [hi3, hi4, hoff i 3 hi3 (by omega) (by omega)]
        rw [hmv0, hmve0] at hm0
        simp [zornMul] at hm0
        have h33 : h.1 3 3 = 1 := mul_right_cancel₀ h00_ne (by simpa using hm0.symm)
        have hfix3 := congrFun hfix 3
        have hfix4 := congrFun hfix 4
        have hmv1 : ∀ a : Fin 8, h.1.mulVec oneO a = h.1 a 3 + h.1 a 4 := fun a => by
          simp [Matrix.mulVec, dotProduct, oneO, Fin.sum_univ_eight]
        rw [hmv1] at hfix3 hfix4
        simp only [oneO, Matrix.cons_val] at hfix3 hfix4
        have h34 : h.1 3 4 = 0 := by
          rw [h33] at hfix3
          have := congrArg (· + 1) hfix3
          rw [add_comm (1 + h.1 3 4), ← add_assoc, k2_add_self, zero_add] at this
          exact this
        have hm4 := congrFun (hHG hh (Pi.single 0 1) e0Vec) 0
        have hu0e : zornMul (Pi.single 0 1) e0Vec = 0 := by
          ext i; fin_cases i <;> simp [zornMul, e0Vec]
        rw [hu0e, Matrix.mulVec_zero, hmv0, hmve0] at hm4
        simp [zornMul] at hm4
        have h43 : h.1 4 3 = 0 := hm4.resolve_right h00_ne
        have h44 : h.1 4 4 = 1 := by simpa [h43] using hfix4
        exact ⟨h33, h43, h34, h44⟩
      intro i j hij
      by_cases h1 : i = 3 ∧ j = 4
      · rw [h1.1, h1.2]; exact h33_43.2.2.1
      · by_cases h2 : i = 4 ∧ j = 3
        · rw [h2.1, h2.2]; exact h33_43.2.1
        · exact hoff i j hij h1 h2
    -- Every h ∈ H is diagonal; commutators with expE1 1 and expE2 1 force h = 1!
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    have hdiag := hdiag_all h hh
    have hinv_diag : ∀ i j : Fin 8, i ≠ j → (h⁻¹).1 i j = 0 := hdiag_all h⁻¹ (H.inv_mem hh)
    have hinv_ii : ∀ i : Fin 8, h.1 i i * (h⁻¹).1 i i = 1 := fun i => by
      have hm : (h.1 * (h⁻¹).1) i i = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hm
      · exact hm
      · intro k _ hk; rw [hdiag i k hk.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcomm_entry : ∀ (g : SL K2 8), g ∈ G2 → ∀ i j : Fin 8, i ≠ j →
        (h * g * h⁻¹ * g⁻¹).1 i j = 0 := fun g hg i j hij => by
      have hm : h * g * h⁻¹ * g⁻¹ ∈ H := by
        have := H.mul_mem hh (hconj g hg h⁻¹ (H.inv_mem hh))
        simpa [mul_assoc] using this
      exact hdiag_all _ hm i j hij
    have hc1_01 : (h * expE1 1 * h⁻¹ * (expE1 1)⁻¹).1 0 1 = 0 :=
      hcomm_entry _ (expE1_mem_G2 1) 0 1 (by decide)
    have hc1_23 : (h * expE1 1 * h⁻¹ * (expE1 1)⁻¹).1 2 3 = 0 :=
      hcomm_entry _ (expE1_mem_G2 1) 2 3 (by decide)
    have hc2_12 : (h * expE2 1 * h⁻¹ * (expE2 1)⁻¹).1 1 2 = 0 :=
      hcomm_entry _ (expE2_mem_G2 1) 1 2 (by decide)
    have hdiag_conj_entry : ∀ (M : Mat K2 8) (i j : Fin 8),
        (h.1 * M * (h⁻¹).1) i j = h.1 i i * M i j * (h⁻¹).1 j j := fun M i j => by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · intro k _ hk; rw [hdiag i k hk.symm, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hk; rw [hinv_diag k j hk, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h33_1 : h.1 3 3 = 1 := by
      have hfix := congrFun (G2_fix_oneO (hHG hh)) 3
      have hmv : h.1.mulVec oneO 3 = h.1 3 3 := by
        simp [Matrix.mulVec, dotProduct, oneO, Fin.sum_univ_eight, hdiag 3 4 (by decide)]
      rw [hmv] at hfix; simpa [oneO] using hfix
    have h44_1 : h.1 4 4 = 1 := by
      have hfix := congrFun (G2_fix_oneO (hHG hh)) 4
      have hmv : h.1.mulVec oneO 4 = h.1 4 4 := by
        simp [Matrix.mulVec, dotProduct, oneO, Fin.sum_univ_eight, hdiag 4 3 (by decide)]
      rw [hmv] at hfix; simpa [oneO] using hfix
    have hinv33 : (h⁻¹).1 3 3 = 1 := by simpa [h33_1] using hinv_ii 3
    have hE1_inv : (expE1 (1 : K2))⁻¹ = expE1 1 := (eq_inv_of_mul_eq_one_left (expE1_sq 1)).symm
    have hE2_inv : (expE2 (1 : K2))⁻¹ = expE2 1 := (eq_inv_of_mul_eq_one_left (expE2_sq 1)).symm
    have h22_1 : h.1 2 2 = 1 := by
      rw [hE1_inv] at hc1_23
      change ((h.1 * (expE1 1).1 * (h⁻¹).1) * (expE1 1).1) 2 3 = 0 at hc1_23
      rw [Matrix.mul_apply, Fin.sum_univ_eight] at hc1_23
      simp only [hdiag_conj_entry, expE1, matExpE1, Matrix.of_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
        show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
        show (7 : Fin 8).1 = 7 from rfl, decide_eq_true_eq, decide_eq_false_iff_not,
        ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        hinv_ii 2, hinv33] at hc1_23
      exact k2_eq_of_add_eq_zero (by simpa [add_comm] using hc1_23)
    have hinv22 : (h⁻¹).1 2 2 = 1 := by simpa [h22_1] using hinv_ii 2
    have h11_1 : h.1 1 1 = 1 := by
      rw [hE2_inv] at hc2_12
      change ((h.1 * (expE2 1).1 * (h⁻¹).1) * (expE2 1).1) 1 2 = 0 at hc2_12
      rw [Matrix.mul_apply, Fin.sum_univ_eight] at hc2_12
      simp only [hdiag_conj_entry, expE2, matExpE2, Matrix.of_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
        show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
        show (7 : Fin 8).1 = 7 from rfl, decide_eq_true_eq, decide_eq_false_iff_not,
        ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        hinv_ii 1, hinv22] at hc2_12
      exact k2_eq_of_add_eq_zero (by simpa [add_comm] using hc2_12)
    have hinv11 : (h⁻¹).1 1 1 = 1 := by simpa [h11_1] using hinv_ii 1
    have h00_1 : h.1 0 0 = 1 := by
      rw [hE1_inv] at hc1_01
      change ((h.1 * (expE1 1).1 * (h⁻¹).1) * (expE1 1).1) 0 1 = 0 at hc1_01
      rw [Matrix.mul_apply, Fin.sum_univ_eight] at hc1_01
      simp only [hdiag_conj_entry, expE1, matExpE1, Matrix.of_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
        show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
        show (7 : Fin 8).1 = 7 from rfl, decide_eq_true_eq, decide_eq_false_iff_not,
        ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
        hinv_ii 0, hinv11] at hc1_01
      exact k2_eq_of_add_eq_zero (by simpa [add_comm] using hc1_01)
    have hmv_single : ∀ a : Fin 8, h.1.mulVec (Pi.single a 1) = fun i => if i = a then h.1 a a else 0 := by
      intro a; ext i; rw [mulVec_single_one]
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi, hdiag i a hi]
    have h77_1 : h.1 7 7 = 1 := by
      have hm := congrFun (hHG hh (Pi.single 0 1) (Pi.single 7 1)) 3
      have hz : zornMul (Pi.single 0 1) (Pi.single 7 1) = Pi.single 3 1 := by
        ext i; fin_cases i <;> simp [zornMul]
      rw [hz, hmv_single, hmv_single, hmv_single] at hm
      simp [zornMul, h33_1, h00_1] at hm; exact hm.symm
    have h55_1 : h.1 5 5 = 1 := by
      have hm := congrFun (hHG hh (Pi.single 5 1) (Pi.single 2 1)) 3
      have hz : zornMul (Pi.single 5 1) (Pi.single 2 1) = Pi.single 3 1 := by
        ext i; fin_cases i <;> simp [zornMul]
      rw [hz, hmv_single, hmv_single, hmv_single] at hm
      simp [zornMul, h33_1, h22_1] at hm; exact hm.symm
    have h66_1 : h.1 6 6 = 1 := by
      have hm := congrFun (hHG hh (Pi.single 6 1) (Pi.single 1 1)) 3
      have hz : zornMul (Pi.single 6 1) (Pi.single 1 1) = Pi.single 3 1 := by
        ext i; fin_cases i <;> simp [zornMul]
      rw [hz, hmv_single, hmv_single, hmv_single] at hm
      simp [zornMul, h33_1, h11_1] at hm; exact hm.symm
    apply Subtype.ext; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [h00_1, h11_1, h22_1, h33_1, h44_1, h55_1, h66_1, h77_1]
    · simp [hdiag i j hij, hij]

/-! ### Module 3: Lie algebras LieSpace G2 and LieSpace B2 -/

def derivAtOne (a : MvPolynomial (Index 8) K2) (X : Mat K2 8) : K2 :=
  ∑ ij : Index 8, eval (entries (1 : SL K2 8)) (pderiv ij a) * X ij.1 ij.2

lemma derivAtOne_C (c : K2) (X : Mat K2 8) : derivAtOne (C c) X = 0 := by
  simp [derivAtOne]

lemma derivAtOne_X (kl : Index 8) (X : Mat K2 8) : derivAtOne (MvPolynomial.X kl) X = X kl.1 kl.2 := by
  unfold derivAtOne
  rw [Finset.sum_eq_single kl]
  · simp [pderiv_X_self]
  · intro ij _ hij; simp [pderiv_X_of_ne (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ kl) h

lemma derivAtOne_add (a b : MvPolynomial (Index 8) K2) (X : Mat K2 8) :
    derivAtOne (a + b) X = derivAtOne a X + derivAtOne b X := by
  simp [derivAtOne, map_add, add_mul, Finset.sum_add_distrib]

lemma derivAtOne_mul (a b : MvPolynomial (Index 8) K2) (X : Mat K2 8) :
    derivAtOne (a * b) X = eval (entries 1) a * derivAtOne b X + eval (entries 1) b * derivAtOne a X := by
  have h1 : ∀ ij : Index 8,
      eval (entries 1) (pderiv ij (a * b)) * X ij.1 ij.2 =
        eval (entries 1) a * (eval (entries 1) (pderiv ij b) * X ij.1 ij.2) +
        eval (entries 1) b * (eval (entries 1) (pderiv ij a) * X ij.1 ij.2) := fun ij => by
    rw [pderiv_mul, map_add, map_mul, map_mul]; ring
  unfold derivAtOne
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma derivAtOne_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Index 8) K2) (X : Mat K2 8) :
    derivAtOne (∑ k ∈ s, f k) X = ∑ k ∈ s, derivAtOne (f k) X := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    unfold derivAtOne
    refine Finset.sum_eq_zero fun ij _ => by rw [map_zero, map_zero, zero_mul]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, derivAtOne_add, ih]

lemma lieSpace_add {H : Subgroup (SL K2 8)} {X Y : Mat K2 8}
    (hX : LieSpace H X) (hY : LieSpace H Y) : LieSpace H (X + Y) := by
  intro a ha
  change ∑ ij : Index 8, eval (entries 1) (pderiv ij a) * (X ij.1 ij.2 + Y ij.1 ij.2) = 0
  simp only [mul_add, Finset.sum_add_distrib, hX a ha, hY a ha, add_zero]

lemma lieSpace_smul {H : Subgroup (SL K2 8)} (c : K2) {X : Mat K2 8}
    (hX : LieSpace H X) : LieSpace H (c • X) := by
  intro a ha
  change ∑ ij : Index 8, eval (entries 1) (pderiv ij a) * (c * X ij.1 ij.2) = 0
  have : (∑ ij : Index 8, eval (entries 1) (pderiv ij a) * (c * X ij.1 ij.2)) =
      c * ∑ ij : Index 8, eval (entries 1) (pderiv ij a) * X ij.1 ij.2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ij _ => by ring
  rw [this, hX a ha, mul_zero]

lemma lieSpace_mono {H₁ H₂ : Subgroup (SL K2 8)} (hle : H₁ ≤ H₂) {X : Mat K2 8}
    (hX : LieSpace H₁ X) : LieSpace H₂ X :=
  fun a ha => hX a (fun h hh => ha h (hle hh))

lemma eval_aeval_poly (P : Index 8 → Polynomial K2) (t0 : K2)
    (a : MvPolynomial (Index 8) K2) :
    (aeval P a).eval t0 = eval (fun kl => (P kl).eval t0) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p kl ih => simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]

lemma eval_aeval_mv (lin : Index 8 → MvPolynomial (Index 8) K2) (v : Index 8 → K2)
    (a : MvPolynomial (Index 8) K2) :
    eval v (aeval lin a) = eval (fun ij => eval v (lin ij)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p kl ih => simp only [map_mul, aeval_X, eval_X, ih]

lemma poly_chain_rule (P : Index 8 → Polynomial K2) (t0 : K2)
    (a : MvPolynomial (Index 8) K2) :
    (aeval P a).derivative.eval t0 =
      ∑ ij : Index 8, eval (fun kl => (P kl).eval t0) (pderiv ij a) * (P ij).derivative.eval t0 := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, add_mul, Finset.sum_add_distrib, ihp, ihq]
  | mul_X p kl ih =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_mul, Polynomial.eval_add,
      pderiv_mul, map_add, eval_X, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ ij : Index 8, eval (fun x => (P x).eval t0) p * eval (fun x => (P x).eval t0) (pderiv ij (MvPolynomial.X kl)) *
        (P ij).derivative.eval t0) = eval (fun x => (P x).eval t0) p * (P kl).derivative.eval t0 := by
      rw [Finset.sum_eq_single kl]
      · simp
      · intro ij _ hij; simp [pderiv_X_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ kl) h
    have h2 : (∑ ij : Index 8, eval (fun x => (P x).eval t0) (pderiv ij p) * (P kl).eval t0 * (P ij).derivative.eval t0) =
        (aeval P p).derivative.eval t0 * (P kl).eval t0 := by
      rw [ih, Finset.sum_mul]; refine Finset.sum_congr rfl fun ij _ => by ring
    rw [h1, h2, eval_aeval_poly P t0 p]

lemma lieSpace_of_poly_curve {H : Subgroup (SL K2 8)} (γ : K2 → SL K2 8)
    (hγ : ∀ t, γ t ∈ H) (P : Index 8 → Polynomial K2) (X : Mat K2 8)
    (hP : ∀ ij t, entries (γ t) ij = (P ij).eval t)
    (h0 : ∀ ij, (P ij).eval 0 = entries (1 : SL K2 8) ij)
    (hd : ∀ ij, (P ij).derivative.eval 0 = X ij.1 ij.2) :
    LieSpace H X := by
  intro a ha
  let f : Polynomial K2 := aeval P a
  have hf_root : ∀ t : K2, f.eval t = 0 := by
    intro t
    rw [show f.eval t = eval (fun ij => (P ij).eval t) a from eval_aeval_poly P t a,
      show (fun ij => (P ij).eval t) = entries (γ t) from funext fun ij => (hP ij t).symm]
    exact ha (γ t) (hγ t)
  have hf0 : f = 0 := Polynomial.funext fun t => by simp [hf_root t]
  have hd0 : f.derivative.eval 0 = 0 := by rw [hf0]; simp
  rw [poly_chain_rule P 0 a] at hd0
  simpa [h0, hd] using hd0

lemma lieSpace_of_conj {H : Subgroup (SL K2 8)} {g : SL K2 8} (hg : g ∈ H)
    {X : Mat K2 8} (hX : LieSpace H X) : LieSpace H (g.1 * X * (g⁻¹).1) := by
  intro a ha
  let lin : Index 8 → MvPolynomial (Index 8) K2 := fun ij =>
    ∑ r : Fin 8, ∑ s : Fin 8, C (g.1 ij.1 r * (g⁻¹).1 s ij.2) * MvPolynomial.X (r, s)
  let a' : MvPolynomial (Index 8) K2 := aeval lin a
  have hlin_eval : ∀ h : SL K2 8, (fun ij => eval (entries h) (lin ij)) = entries (g * h * g⁻¹) := by
    intro h; ext ⟨i, j⟩
    simp only [lin, map_sum, map_mul, eval_C, eval_X, entries, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
  have ha'_van : Vanishes H a' := fun h hh => by
    rw [show eval (entries h) a' = eval (fun ij => eval (entries h) (lin ij)) a from eval_aeval_mv lin (entries h) a,
      hlin_eval h]
    exact ha _ (H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg))
  have hlin_1 : ∀ ij : Index 8, eval (entries (1 : SL K2 8)) (lin ij) = entries (1 : SL K2 8) ij := by
    intro ij
    have := congrFun (hlin_eval 1) ij
    simpa [mul_one, mul_inv_cancel] using this
  have hlin_d : ∀ ij : Index 8, derivAtOne (lin ij) X = (g.1 * X * (g⁻¹).1) ij.1 ij.2 := by
    rintro ⟨i, j⟩
    simp only [lin, derivAtOne_sum, derivAtOne_mul, derivAtOne_C, derivAtOne_X, mul_zero, add_zero, eval_C]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
  have hchain : ∀ p : MvPolynomial (Index 8) K2,
      derivAtOne (aeval lin p) X = derivAtOne p (g.1 * X * (g⁻¹).1) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C, MvPolynomial.algebraMap_eq, derivAtOne_C, derivAtOne_C]
    | add p q ihp ihq => simp only [map_add, derivAtOne_add, ihp, ihq]
    | mul_X p ij ih =>
      have hev1 : eval (entries (1 : SL K2 8)) (aeval lin p) = eval (entries (1 : SL K2 8)) p := by
        rw [eval_aeval_mv lin (entries 1) p, funext hlin_1]
      simp only [map_mul, aeval_X, eval_X, derivAtOne_mul, hev1, hlin_1, hlin_d, ih, derivAtOne_X]
  have h0 := hX a' ha'_van
  change derivAtOne (aeval lin a) X = 0 at h0
  rw [hchain] at h0
  exact h0

lemma lieSpace_of_diag_curve {H : Subgroup (SL K2 8)} (γ : K2ˣ → SL K2 8)
    (hγ : ∀ t, γ t ∈ H) (d : Fin 8 → ℕ)
    (hdiag : ∀ (i j : Fin 8) (t : K2ˣ),
      (t : K2) ^ 2 * (γ t).1 i j = if i = j then (t : K2) ^ (d i) else 0) :
    LieSpace H (Matrix.diagonal fun i => (d i : K2)) := by
  intro a ha
  let P : Index 8 → Polynomial K2 := fun ij => if ij.1 = ij.2 then Polynomial.X ^ (d ij.1) else 0
  let clearP : Polynomial K2 :=
    ∑ m ∈ a.support, Polynomial.C (a.coeff m) * (Polynomial.X ^ 2) ^ (a.totalDegree - m.sum fun _ e => e) *
      ∏ ij ∈ m.support, P ij ^ (m ij)
  have hclear_eval : ∀ t : K2ˣ, clearP.eval (t : K2) =
      ((t : K2) ^ 2) ^ a.totalDegree * eval (entries (γ t)) a := by
    intro t
    conv_rhs => rw [MvPolynomial.eval_eq']
    simp only [clearP, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : (m.sum fun _ e => e) ≤ a.totalDegree := MvPolynomial.le_totalDegree hm
    have hP_eval : ∀ ij : Index 8, (P ij).eval (t : K2) = (t : K2) ^ 2 * entries (γ t) ij := by
      rintro ⟨i, j⟩
      simp only [entries]
      rw [hdiag i j t]
      by_cases hij : i = j <;> simp [P, hij]
    have hprod : ((t : K2) ^ 2) ^ (m.sum fun _ e => e) * ∏ ij ∈ m.support, entries (γ t) ij ^ m ij =
        ∏ ij ∈ m.support, (P ij).eval (t : K2) ^ m ij := by
      have h1 : ∏ ij ∈ m.support, (P ij).eval (t : K2) ^ m ij =
          ∏ ij ∈ m.support, ((t : K2) ^ 2) ^ m ij * entries (γ t) ij ^ m ij :=
        Finset.prod_congr rfl fun ij _ => by rw [hP_eval ij, mul_pow]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
    have hprod_eq : (∏ ij ∈ m.support, entries (γ t) ij ^ m ij) =
        ∏ ij : Index 8, entries (γ t) ij ^ m ij :=
      Finset.prod_subset (Finset.subset_univ _) fun ij _ hij => by
        rw [Finsupp.notMem_support_iff.mp hij, pow_zero]
    have hpow : ((t : K2) ^ 2) ^ a.totalDegree =
        ((t : K2) ^ 2) ^ (a.totalDegree - m.sum fun _ e => e) * ((t : K2) ^ 2) ^ (m.sum fun _ e => e) := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    rw [hpow, ← hprod_eq, ← hprod]; ring
  have hXc0 : Polynomial.X * clearP = 0 := by
    apply Polynomial.funext; intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases ht : t = 0
    · simp [ht]
    · let u : K2ˣ := Units.mk0 t ht
      change (u : K2) * clearP.eval (u : K2) = 0
      rw [hclear_eval u, ha (γ u) (hγ u), mul_zero, mul_zero]
  have hc0 : clearP = 0 := (mul_eq_zero.mp hXc0).resolve_left Polynomial.X_ne_zero
  have hd0 : clearP.derivative.eval 1 = 0 := by rw [hc0]; simp
  have hX2_deriv : (Polynomial.X ^ 2 : Polynomial K2).derivative = 0 := by
    simp [Polynomial.derivative_pow, k2_two]
  have hX2p_deriv : ∀ n : ℕ, ((Polynomial.X ^ 2 : Polynomial K2) ^ n).derivative = 0 := fun n => by
    rw [Polynomial.derivative_pow, hX2_deriv, mul_zero]
  have hP1 : ∀ ij : Index 8, (P ij).eval 1 = entries (1 : SL K2 8) ij := by
    rintro ⟨i, j⟩; by_cases hij : i = j <;> simp [P, hij, entries, Matrix.one_apply]
  have hPd1 : ∀ ij : Index 8, (P ij).derivative.eval 1 =
      (Matrix.diagonal fun i => (d i : K2)) ij.1 ij.2 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij; simp [P, Polynomial.derivative_pow]
    · simp [P, hij, Matrix.diagonal_apply_ne _ hij]
  -- Compare clearP.derivative.eval 1 with (aeval P a).derivative.eval 1!
  have hclear_d : clearP.derivative.eval 1 = (aeval P a).derivative.eval 1 := by
    have ha_sum : aeval P a = ∑ m ∈ a.support, Polynomial.C (a.coeff m) * ∏ ij ∈ m.support, P ij ^ m ij := by
      conv_lhs => rw [a.as_sum]
      simp only [map_sum, aeval_monomial, Finsupp.prod]
      rfl
    rw [ha_sum]
    simp only [clearP, Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hX2p_deriv,
      mul_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
  rw [hclear_d, poly_chain_rule P 1 a] at hd0
  simpa [hP1, hPd1] using hd0

-- The 14 Lie algebra basis matrices of G2 over K2!
def matLieH1 : Mat K2 8 := Matrix.diagonal ![1, 1, 0, 0, 0, 0, 1, 1]
def matLieH2 : Mat K2 8 := Matrix.diagonal ![0, 1, 1, 0, 0, 1, 1, 0]

def matLieE1 : Mat K2 8 := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 1 | 2, 3 | 2, 4 | 3, 5 | 4, 5 | 6, 7 => 1
  | _, _ => 0

def matLieE2 : Mat K2 8 := Matrix.of fun i j =>
  match i.1, j.1 with
  | 1, 2 | 5, 6 => 1
  | _, _ => 0

def matLieE3 : Mat K2 8 := s2.1 * matLieE1 * s2.1
def matLieE4 : Mat K2 8 := s1.1 * matLieE3 * s1.1
def matLieE5 : Mat K2 8 := s1.1 * matLieE2 * s1.1
def matLieE6 : Mat K2 8 := s2.1 * matLieE5 * s2.1

def matLieF1 : Mat K2 8 := s1.1 * matLieE1 * s1.1
def matLieF2 : Mat K2 8 := s2.1 * matLieE2 * s2.1
def matLieF3 : Mat K2 8 := s2.1 * matLieF1 * s2.1
def matLieF4 : Mat K2 8 := s1.1 * matLieF3 * s1.1
def matLieF5 : Mat K2 8 := s1.1 * matLieF2 * s1.1
def matLieF6 : Mat K2 8 := s2.1 * matLieF5 * s2.1

lemma lieSpace_B2_H1 : LieSpace B2 matLieH1 := by
  have h := lieSpace_of_diag_curve h1 h1_mem_B2 ![3, 1, 4, 2, 2, 0, 3, 1] fun i j t => by
    have ht : (t : K2) ≠ 0 := t.ne_zero
    by_cases hij : i = j
    · subst hij; fin_cases i <;> (simp [h1, matH1]; try field_simp [ht])
    · simp [h1, matH1, Matrix.diagonal_apply_ne _ hij, hij]
  convert h using 1
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [matLieH1, k2_two, k2_four]
    · rw [show (3 : K2) = 2 + 1 by norm_num, k2_two, zero_add]
    · rw [show (3 : K2) = 2 + 1 by norm_num, k2_two, zero_add]
  · simp [matLieH1, Matrix.diagonal_apply_ne _ hij]

lemma lieSpace_B2_H2 : LieSpace B2 matLieH2 := by
  have h := lieSpace_of_diag_curve h2 h2_mem_B2 ![2, 3, 1, 2, 2, 3, 1, 2] fun i j t => by
    have ht : (t : K2) ≠ 0 := t.ne_zero
    by_cases hij : i = j
    · subst hij; fin_cases i <;> (simp [h2, matH2]; try field_simp [ht])
    · simp [h2, matH2, Matrix.diagonal_apply_ne _ hij, hij]
  convert h using 1
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [matLieH2, k2_two]
    · rw [show (3 : K2) = 2 + 1 by norm_num, k2_two, zero_add]
    · rw [show (3 : K2) = 2 + 1 by norm_num, k2_two, zero_add]
  · simp [matLieH2, Matrix.diagonal_apply_ne _ hij]

def polyE1 (ij : Index 8) : Polynomial K2 :=
  if ij.1 = ij.2 then 1 else
  match ij.1.1, ij.2.1 with
  | 0, 1 | 2, 3 | 2, 4 | 3, 5 | 4, 5 | 6, 7 => Polynomial.X
  | 2, 5 => Polynomial.X ^ 2
  | _, _ => 0

def polyE2 (ij : Index 8) : Polynomial K2 :=
  if ij.1 = ij.2 then 1 else
  match ij.1.1, ij.2.1 with
  | 1, 2 | 5, 6 => Polynomial.X
  | _, _ => 0

lemma lieSpace_B2_E1 : LieSpace B2 matLieE1 :=
  lieSpace_of_poly_curve expE1 expE1_mem_B2 polyE1 matLieE1
    (fun ⟨i, j⟩ t => by fin_cases i <;> fin_cases j <;> simp [entries, expE1, matExpE1, polyE1])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [entries, polyE1, Matrix.one_apply])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [polyE1, matLieE1, Polynomial.derivative_pow, k2_two])

lemma lieSpace_B2_E2 : LieSpace B2 matLieE2 :=
  lieSpace_of_poly_curve expE2 expE2_mem_B2 polyE2 matLieE2
    (fun ⟨i, j⟩ t => by fin_cases i <;> fin_cases j <;> simp [entries, expE2, matExpE2, polyE2])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [entries, polyE2, Matrix.one_apply])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [polyE2, matLieE2])

lemma lieSpace_B2_E3 : LieSpace B2 matLieE3 :=
  lieSpace_of_poly_curve expE3 expE3_mem_B2 (fun ij => polyE1 (permS2 ij.1, permS2 ij.2)) matLieE3
    (fun ⟨i, j⟩ t => by
      change (s2.1 * (expE1 t).1 * s2.1) i j = _
      rw [s2_conj_apply]
      generalize permS2 i = a; generalize permS2 j = b
      fin_cases a <;> fin_cases b <;> simp [expE1, matExpE1, polyE1])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [entries, polyE1, permS2, Matrix.one_apply])
    (fun ⟨i, j⟩ => by
      change (polyE1 (permS2 i, permS2 j)).derivative.eval 0 = (s2.1 * matLieE1 * s2.1) i j
      rw [s2_conj_apply]
      generalize permS2 i = a; generalize permS2 j = b
      fin_cases a <;> fin_cases b <;> simp [polyE1, matLieE1, Polynomial.derivative_pow, k2_two])

lemma lieSpace_B2_E4 : LieSpace B2 matLieE4 :=
  lieSpace_of_poly_curve expE4 expE4_mem_B2 (fun ij => polyE1 (permS2 (permS1 ij.1), permS2 (permS1 ij.2))) matLieE4
    (fun ⟨i, j⟩ t => by
      change (s1.1 * (s2.1 * (expE1 t).1 * s2.1) * s1.1) i j = _
      rw [s1_conj_apply, s2_conj_apply]
      generalize permS2 (permS1 i) = a; generalize permS2 (permS1 j) = b
      fin_cases a <;> fin_cases b <;> simp [expE1, matExpE1, polyE1])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [entries, polyE1, permS1, permS2, Matrix.one_apply])
    (fun ⟨i, j⟩ => by
      change (polyE1 (permS2 (permS1 i), permS2 (permS1 j))).derivative.eval 0 =
        (s1.1 * (s2.1 * matLieE1 * s2.1) * s1.1) i j
      rw [s1_conj_apply, s2_conj_apply]
      generalize permS2 (permS1 i) = a; generalize permS2 (permS1 j) = b
      fin_cases a <;> fin_cases b <;> simp [polyE1, matLieE1, Polynomial.derivative_pow, k2_two])

lemma lieSpace_B2_E5 : LieSpace B2 matLieE5 :=
  lieSpace_of_poly_curve expE5 expE5_mem_B2 (fun ij => polyE2 (permS1 ij.1, permS1 ij.2)) matLieE5
    (fun ⟨i, j⟩ t => by
      change (s1.1 * (expE2 t).1 * s1.1) i j = _
      rw [s1_conj_apply]
      generalize permS1 i = a; generalize permS1 j = b
      fin_cases a <;> fin_cases b <;> simp [expE2, matExpE2, polyE2])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [entries, polyE2, permS1, Matrix.one_apply])
    (fun ⟨i, j⟩ => by
      change (polyE2 (permS1 i, permS1 j)).derivative.eval 0 = (s1.1 * matLieE2 * s1.1) i j
      rw [s1_conj_apply]
      generalize permS1 i = a; generalize permS1 j = b
      fin_cases a <;> fin_cases b <;> simp [polyE2, matLieE2])

lemma lieSpace_B2_E6 : LieSpace B2 matLieE6 :=
  lieSpace_of_poly_curve expE6 expE6_mem_B2 (fun ij => polyE2 (permS1 (permS2 ij.1), permS1 (permS2 ij.2))) matLieE6
    (fun ⟨i, j⟩ t => by
      change (s2.1 * (s1.1 * (expE2 t).1 * s1.1) * s2.1) i j = _
      rw [s2_conj_apply, s1_conj_apply]
      generalize permS1 (permS2 i) = a; generalize permS1 (permS2 j) = b
      fin_cases a <;> fin_cases b <;> simp [expE2, matExpE2, polyE2])
    (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> simp [entries, polyE2, permS1, permS2, Matrix.one_apply])
    (fun ⟨i, j⟩ => by
      change (polyE2 (permS1 (permS2 i), permS1 (permS2 j))).derivative.eval 0 =
        (s2.1 * (s1.1 * matLieE2 * s1.1) * s2.1) i j
      rw [s2_conj_apply, s1_conj_apply]
      generalize permS1 (permS2 i) = a; generalize permS1 (permS2 j) = b
      fin_cases a <;> fin_cases b <;> simp [polyE2, matLieE2])

lemma B2_le_G2 : B2 ≤ G2 := fun _ h => h.1

lemma lieSpace_G2_H1 : LieSpace G2 matLieH1 := lieSpace_mono B2_le_G2 lieSpace_B2_H1
lemma lieSpace_G2_H2 : LieSpace G2 matLieH2 := lieSpace_mono B2_le_G2 lieSpace_B2_H2
lemma lieSpace_G2_E1 : LieSpace G2 matLieE1 := lieSpace_mono B2_le_G2 lieSpace_B2_E1
lemma lieSpace_G2_E2 : LieSpace G2 matLieE2 := lieSpace_mono B2_le_G2 lieSpace_B2_E2
lemma lieSpace_G2_E3 : LieSpace G2 matLieE3 := lieSpace_mono B2_le_G2 lieSpace_B2_E3
lemma lieSpace_G2_E4 : LieSpace G2 matLieE4 := lieSpace_mono B2_le_G2 lieSpace_B2_E4
lemma lieSpace_G2_E5 : LieSpace G2 matLieE5 := lieSpace_mono B2_le_G2 lieSpace_B2_E5
lemma lieSpace_G2_E6 : LieSpace G2 matLieE6 := lieSpace_mono B2_le_G2 lieSpace_B2_E6

lemma lieSpace_G2_F1 : LieSpace G2 matLieF1 := by
  simpa [matLieF1, s1_inv_eq] using lieSpace_of_conj s1_mem_G2 lieSpace_G2_E1
lemma lieSpace_G2_F2 : LieSpace G2 matLieF2 := by
  simpa [matLieF2, s2_inv_eq] using lieSpace_of_conj s2_mem_G2 lieSpace_G2_E2
lemma lieSpace_G2_F3 : LieSpace G2 matLieF3 := by
  simpa [matLieF3, s2_inv_eq] using lieSpace_of_conj s2_mem_G2 lieSpace_G2_F1
lemma lieSpace_G2_F4 : LieSpace G2 matLieF4 := by
  simpa [matLieF4, s1_inv_eq] using lieSpace_of_conj s1_mem_G2 lieSpace_G2_F3
lemma lieSpace_G2_F5 : LieSpace G2 matLieF5 := by
  simpa [matLieF5, s1_inv_eq] using lieSpace_of_conj s1_mem_G2 lieSpace_G2_F2
lemma lieSpace_G2_F6 : LieSpace G2 matLieF6 := by
  simpa [matLieF6, s2_inv_eq] using lieSpace_of_conj s2_mem_G2 lieSpace_G2_F5

-- Characterization of LieSpace G2 and LieSpace B2 via derivations of Zorn's algebra!
def isDerO (X : Mat K2 8) : Prop :=
  ∀ a b c : Fin 8,
    X.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) c +
    zornMul (X.mulVec (Pi.single a 1)) (Pi.single b 1) c +
    zornMul (Pi.single a 1) (X.mulVec (Pi.single b 1)) c = 0

lemma zornMul_apply (u v : Fin 8 → K2) :
    zornMul u v 0 = u 3 * v 0 + v 4 * u 0 + u 2 * v 1 + u 1 * v 2 ∧
    zornMul u v 1 = v 3 * u 1 + u 4 * v 1 + u 0 * v 5 + u 5 * v 0 ∧
    zornMul u v 2 = v 3 * u 2 + u 4 * v 2 + u 6 * v 0 + u 0 * v 6 ∧
    zornMul u v 3 = u 3 * v 3 + u 0 * v 7 + u 5 * v 2 + u 6 * v 1 ∧
    zornMul u v 4 = u 4 * v 4 + u 7 * v 0 + u 2 * v 5 + u 1 * v 6 ∧
    zornMul u v 5 = u 3 * v 5 + v 4 * u 5 + u 1 * v 7 + u 7 * v 1 ∧
    zornMul u v 6 = u 3 * v 6 + v 4 * u 6 + u 7 * v 2 + u 2 * v 7 ∧
    zornMul u v 7 = v 3 * u 7 + u 4 * v 7 + u 5 * v 6 + u 6 * v 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma derivAtOne_zornPoly (X : Mat K2 8) (a b c : Fin 8) :
    derivAtOne (zornPoly a b c) X =
      X.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) c +
      zornMul (X.mulVec (Pi.single a 1)) (Pi.single b 1) c +
      zornMul (Pi.single a 1) (X.mulVec (Pi.single b 1)) c := by
  have hL : derivAtOne (∑ k : Fin 8, MvPolynomial.X (c, k) * C (zornMul (Pi.single a 1) (Pi.single b 1) k)) X =
      X.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) c := by
    simp only [derivAtOne_sum, derivAtOne_mul, derivAtOne_C, derivAtOne_X, eval_C, mul_zero, zero_add,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hpair : ∀ r s u v : Fin 8,
      derivAtOne (MvPolynomial.X (r, u) * MvPolynomial.X (s, v)) X =
        (Pi.single u (1 : K2) : Fin 8 → K2) r * X s v + X r u * (Pi.single v (1 : K2) : Fin 8 → K2) s := by
    intro r s u v
    rw [derivAtOne_mul, derivAtOne_X, derivAtOne_X]
    simp only [eval_X, entries, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Pi.single_apply]
    by_cases hru : r = u <;> by_cases hsv : s = v <;> simp [hru, hsv] <;> ring
  have hmv_s : ∀ u v : Fin 8, (X.mulVec (Pi.single u 1)) v = X v u := fun u v =>
    congrFun (mulVec_single_one X u) v
  unfold zornPoly
  rw [derivAtOne_add, hL]
  conv_rhs => rw [add_assoc]
  apply congrArg (X.mulVec (zornMul (Pi.single a 1) (Pi.single b 1)) c + ·)
  rcases c with ⟨cv, hcv⟩
  interval_cases cv
  · change derivAtOne (MvPolynomial.X (3, a) * MvPolynomial.X (0, b) + MvPolynomial.X (4, b) * MvPolynomial.X (0, a) +
        MvPolynomial.X (2, a) * MvPolynomial.X (1, b) + MvPolynomial.X (1, a) * MvPolynomial.X (2, b)) X =
        zornMul _ _ 0 + zornMul _ _ 0
    rw [(zornMul_apply _ _).1, (zornMul_apply _ _).1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (3, b) * MvPolynomial.X (1, a) + MvPolynomial.X (4, a) * MvPolynomial.X (1, b) +
        MvPolynomial.X (0, a) * MvPolynomial.X (5, b) + MvPolynomial.X (5, a) * MvPolynomial.X (0, b)) X =
        zornMul _ _ 1 + zornMul _ _ 1
    rw [(zornMul_apply _ _).2.1, (zornMul_apply _ _).2.1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (3, b) * MvPolynomial.X (2, a) + MvPolynomial.X (4, a) * MvPolynomial.X (2, b) +
        MvPolynomial.X (6, a) * MvPolynomial.X (0, b) + MvPolynomial.X (0, a) * MvPolynomial.X (6, b)) X =
        zornMul _ _ 2 + zornMul _ _ 2
    rw [(zornMul_apply _ _).2.2.1, (zornMul_apply _ _).2.2.1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (3, a) * MvPolynomial.X (3, b) + MvPolynomial.X (0, a) * MvPolynomial.X (7, b) +
        MvPolynomial.X (5, a) * MvPolynomial.X (2, b) + MvPolynomial.X (6, a) * MvPolynomial.X (1, b)) X =
        zornMul _ _ 3 + zornMul _ _ 3
    rw [(zornMul_apply _ _).2.2.2.1, (zornMul_apply _ _).2.2.2.1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (4, a) * MvPolynomial.X (4, b) + MvPolynomial.X (7, a) * MvPolynomial.X (0, b) +
        MvPolynomial.X (2, a) * MvPolynomial.X (5, b) + MvPolynomial.X (1, a) * MvPolynomial.X (6, b)) X =
        zornMul _ _ 4 + zornMul _ _ 4
    rw [(zornMul_apply _ _).2.2.2.2.1, (zornMul_apply _ _).2.2.2.2.1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (3, a) * MvPolynomial.X (5, b) + MvPolynomial.X (4, b) * MvPolynomial.X (5, a) +
        MvPolynomial.X (1, a) * MvPolynomial.X (7, b) + MvPolynomial.X (7, a) * MvPolynomial.X (1, b)) X =
        zornMul _ _ 5 + zornMul _ _ 5
    rw [(zornMul_apply _ _).2.2.2.2.2.1, (zornMul_apply _ _).2.2.2.2.2.1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (3, a) * MvPolynomial.X (6, b) + MvPolynomial.X (4, b) * MvPolynomial.X (6, a) +
        MvPolynomial.X (7, a) * MvPolynomial.X (2, b) + MvPolynomial.X (2, a) * MvPolynomial.X (7, b)) X =
        zornMul _ _ 6 + zornMul _ _ 6
    rw [(zornMul_apply _ _).2.2.2.2.2.2.1, (zornMul_apply _ _).2.2.2.2.2.2.1]
    simp only [derivAtOne_add, hpair, hmv_s]; ring
  · change derivAtOne (MvPolynomial.X (3, b) * MvPolynomial.X (7, a) + MvPolynomial.X (4, a) * MvPolynomial.X (7, b) +
        MvPolynomial.X (5, a) * MvPolynomial.X (6, b) + MvPolynomial.X (6, a) * MvPolynomial.X (5, b)) X =
        zornMul _ _ 7 + zornMul _ _ 7
    rw [(zornMul_apply _ _).2.2.2.2.2.2.2, (zornMul_apply _ _).2.2.2.2.2.2.2]
    simp only [derivAtOne_add, hpair, hmv_s]; ring

lemma lieSpace_G2_imp_isDerO {X : Mat K2 8} (hX : LieSpace G2 X) : isDerO X :=
  fun a b c => by
    have h0 := hX (zornPoly a b c) (zornPoly_vanishes_G2 a b c)
    change derivAtOne (zornPoly a b c) X = 0 at h0
    rwa [derivAtOne_zornPoly] at h0

lemma isDerO_add {X Y : Mat K2 8} (hX : isDerO X) (hY : isDerO Y) : isDerO (X + Y) := by
  intro a b c
  have h1 := hX a b c
  have h2 := hY a b c
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, zornMul_add_left, zornMul_add_right]
  simp only [Pi.add_apply]
  linear_combination h1 + h2

lemma isDerO_smul (c : K2) {X : Mat K2 8} (hX : isDerO X) : isDerO (c • X) := by
  intro a b d
  have h1 := hX a b d
  have hsmulL : ∀ (u v : Fin 8 → K2), zornMul (c • u) v = c • zornMul u v := by
    intro u v; ext k; fin_cases k <;> (dsimp [zornMul]; ring)
  have hsmulR : ∀ (u v : Fin 8 → K2), zornMul u (c • v) = c • zornMul u v := by
    intro u v; ext k; fin_cases k <;> (dsimp [zornMul]; ring)
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hsmulL, hsmulR]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * h1

lemma isDerO_eq_zero {X : Mat K2 8} (hX : isDerO X)
    (h00 : X 0 0 = 0) (h22 : X 2 2 = 0)
    (h01 : X 0 1 = 0) (h12 : X 1 2 = 0) (h02 : X 0 2 = 0) (h03 : X 0 3 = 0)
    (h05 : X 0 5 = 0) (h06 : X 0 6 = 0)
    (h10 : X 1 0 = 0) (h21 : X 2 1 = 0) (h20 : X 2 0 = 0) (h30 : X 3 0 = 0)
    (h50 : X 5 0 = 0) (h60 : X 6 0 = 0) : X = 0 := by
  have der : ∀ a b c : Fin 8,
      (∑ k : Fin 8, X c k * zornMul (Pi.single a 1) (Pi.single b 1) k) +
      zornMul (fun i => X i a) (Pi.single b 1) c +
      zornMul (Pi.single a 1) (fun i => X i b) c = 0 := by
    intro a b c
    have h := hX a b c
    rw [mulVec_single_one, mulVec_single_one] at h
    exact h
  have h40 : X 4 0 = 0 := by have := der 0 0 0; simp [zornMul, Fin.sum_univ_eight, h00, h30, h10, h20] at this; exact this
  have h70 : X 7 0 = 0 := by have := der 0 0 3; simp [zornMul, Fin.sum_univ_eight, h00, h30, h50, h60] at this; exact this
  have h41 : X 4 1 = 0 := by have := der 0 1 0; simp [zornMul, Fin.sum_univ_eight, h01, h30, h20, h10, h00, h21, h12] at this; exact this
  have h51 : X 5 1 = 0 := by have := der 0 1 1; simp [zornMul, Fin.sum_univ_eight, h10, h12, h01, h00, h30, h40, h50] at this; exact this
  have h61 : X 6 1 = 0 := by have := der 0 1 2; simp [zornMul, Fin.sum_univ_eight, h20, h01, h00, h60, h40] at this; exact this
  have h71 : X 7 1 = 0 := by have := der 0 1 3; simp [zornMul, Fin.sum_univ_eight, h30, h01, h00, h50, h60, h21, h10] at this; exact this
  have h42 : X 4 2 = 0 := by have := der 0 2 0; simp [zornMul, Fin.sum_univ_eight, h02, h30, h20, h10, h00, h22, h12] at this; exact this
  have h52 : X 5 2 = 0 := by have := der 0 2 1; simp [zornMul, Fin.sum_univ_eight, h10, h02, h00, h50, h40] at this; exact this
  have h62 : X 6 2 = 0 := by have := der 0 2 2; simp [zornMul, Fin.sum_univ_eight, h20, h02, h00, h60, h40, h22] at this; exact this
  have h72 : X 7 2 = 0 := by have := der 0 2 3; simp [zornMul, Fin.sum_univ_eight, h30, h02, h00, h50, h60, h22, h12] at this; exact this
  have h43 : X 4 3 = 0 := by have := der 0 3 0; simp [zornMul, Fin.sum_univ_eight, h03, h30, h20, h10, h00] at this; exact this
  have h53 : X 5 3 = 0 := by have := der 0 3 1; simp [zornMul, Fin.sum_univ_eight, h10, h03, h00, h50, h40] at this; exact this
  have h63 : X 6 3 = 0 := by have := der 0 3 2; simp [zornMul, Fin.sum_univ_eight, h20, h03, h00, h60, h40] at this; exact this
  have h73 : X 7 3 = 0 := by have := der 0 3 3; simp [zornMul, Fin.sum_univ_eight, h30, h03, h00, h50, h60] at this; exact this
  have h44 : X 4 4 = 0 := by have := der 0 4 0; simp [zornMul, Fin.sum_univ_eight, h00, h30, h20, h10, h40] at this; exact this
  have h54 : X 5 4 = 0 := by have := der 0 4 1; simp [zornMul, Fin.sum_univ_eight, h10, h00, h50, h40] at this; exact this
  have h64 : X 6 4 = 0 := by have := der 0 4 2; simp [zornMul, Fin.sum_univ_eight, h20, h00, h60, h40] at this; exact this
  have h74 : X 7 4 = 0 := by have := der 0 4 3; simp [zornMul, Fin.sum_univ_eight, h30, h00, h50, h60, h70] at this; exact this
  have h45 : X 4 5 = 0 := by have := der 0 5 0; simp [zornMul, Fin.sum_univ_eight, h05, h01, h30, h20, h10, h00] at this; exact this
  have h65 : X 6 5 = 0 := by have := der 0 5 2; simp [zornMul, Fin.sum_univ_eight, h21, h20, h05, h00, h60, h40] at this; exact this
  have h46 : X 4 6 = 0 := by have := der 0 6 0; simp [zornMul, Fin.sum_univ_eight, h06, h02, h30, h20, h10, h00] at this; exact this
  have h56 : X 5 6 = 0 := by have := der 0 6 1; simp [zornMul, Fin.sum_univ_eight, h12, h10, h06, h00, h50, h40] at this; exact this
  have h66 : X 6 6 = 0 := by have := der 0 6 2; simp [zornMul, Fin.sum_univ_eight, h22, h20, h06, h00, h60, h40] at this; exact this
  have h47 : X 4 7 = 0 := by have := der 0 7 0; simp [zornMul, Fin.sum_univ_eight, h03, h30, h20, h10, h00] at this; exact this
  have h31 : X 3 1 = 0 := by have := der 1 0 0; simp [zornMul, Fin.sum_univ_eight, h00, h40, h21, h10, h20, h01] at this; exact this
  have h75 : X 7 5 = 0 := by have := der 0 5 3; simp [zornMul, Fin.sum_univ_eight, h31, h30, h05, h00, h50, h60] at this; exact this
  have h11 : X 1 1 = 0 := by have := der 1 2 0; simp [zornMul, Fin.sum_univ_eight, h00, h31, h02, h42, h01, h21, h22, h12] at this; exact this
  have h55 : X 5 5 = 0 := by have := der 0 5 1; simp [zornMul, Fin.sum_univ_eight, h11, h10, h05, h00, h50, h40] at this; exact this
  have h32 : X 3 2 = 0 := by have := der 1 2 1; simp [zornMul, Fin.sum_univ_eight, h10, h11, h41, h12, h01, h52, h51, h02] at this; exact this
  have h76 : X 7 6 = 0 := by have := der 0 6 3; simp [zornMul, Fin.sum_univ_eight, h32, h30, h06, h00, h50, h60] at this; exact this
  have h23 : X 2 3 = 0 := by have := der 1 3 0; simp [zornMul, Fin.sum_univ_eight, h01, h31, h03, h43, h21, h11, h12] at this; exact this
  have h67 : X 6 7 = 0 := by have := der 0 7 2; simp [zornMul, Fin.sum_univ_eight, h23, h20, h00, h60, h40] at this; exact this
  have h33 : X 3 3 = 0 := by have := der 1 3 1; simp [zornMul, Fin.sum_univ_eight, h11, h41, h01, h53, h51, h03] at this; exact this
  have h77 : X 7 7 = 0 := by have := der 0 7 3; simp [zornMul, Fin.sum_univ_eight, h33, h30, h00, h50, h60] at this; exact this
  have h24 : X 2 4 = 0 := by have := der 1 4 0; simp [zornMul, Fin.sum_univ_eight, h31, h44, h01, h21, h11] at this; exact this
  have h34 : X 3 4 = 0 := by have := der 1 4 1; simp [zornMul, Fin.sum_univ_eight, h11, h41, h01, h54, h51] at this; exact this
  have h25 : X 2 5 = 0 := by have := der 1 5 0; simp [zornMul, Fin.sum_univ_eight, h31, h05, h45, h01, h21, h11] at this; exact this
  have h35 : X 3 5 = 0 := by have := der 1 5 1; simp [zornMul, Fin.sum_univ_eight, h11, h41, h01, h55, h51, h05] at this; exact this
  have h27 : X 2 7 = 0 := by have := der 1 7 0; simp [zornMul, Fin.sum_univ_eight, h05, h31, h47, h01, h21, h11] at this; exact this
  have h13 : X 1 3 = 0 := by have := der 2 3 0; simp [zornMul, Fin.sum_univ_eight, h02, h32, h03, h43, h22, h12] at this; exact this
  have h57 : X 5 7 = 0 := by have := der 0 7 1; simp [zornMul, Fin.sum_univ_eight, h13, h10, h00, h50, h40] at this; exact this
  have h14 : X 1 4 = 0 := by have := der 2 4 0; simp [zornMul, Fin.sum_univ_eight, h32, h44, h02, h22, h12] at this; exact this
  have h36 : X 3 6 = 0 := by have := der 1 6 1; simp [zornMul, Fin.sum_univ_eight, h11, h41, h01, h56, h51, h06, h14] at this; exact this
  have h16 : X 1 6 = 0 := by have := der 2 6 0; simp [zornMul, Fin.sum_univ_eight, h32, h06, h46, h02, h22, h12] at this; exact this
  have h17 : X 1 7 = 0 := by have := der 2 7 0; simp [zornMul, Fin.sum_univ_eight, h06, h32, h47, h02, h22, h12] at this; exact this
  have h04 : X 0 4 = 0 := by have := der 3 4 0; simp [zornMul, Fin.sum_univ_eight, h33, h44, h03, h23, h14, h13, h24] at this; exact this
  have h26 : X 2 6 = 0 := by have := der 1 6 0; simp [zornMul, Fin.sum_univ_eight, h31, h06, h46, h01, h21, h11, h16, h04] at this; exact this
  have h15 : X 1 5 = 0 := by have := der 2 5 0; simp [zornMul, Fin.sum_univ_eight, h32, h05, h45, h02, h22, h12, h25, h04] at this; exact this
  have h37 : X 3 7 = 0 := by have := der 1 7 1; simp [zornMul, Fin.sum_univ_eight, h15, h11, h41, h01, h57, h51, h17] at this; exact this
  have h07 : X 0 7 = 0 := by have := der 3 7 0; simp [zornMul, Fin.sum_univ_eight, h33, h47, h03, h23, h17, h13, h27] at this; exact this
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma lieSpace_G2_decomp {X : Mat K2 8} (hX : LieSpace G2 X) :
    X = X 0 0 • matLieH1 + X 2 2 • matLieH2 +
        X 0 1 • matLieE1 + X 1 2 • matLieE2 + X 0 2 • matLieE3 +
        X 0 3 • matLieE4 + X 0 5 • matLieE5 + X 0 6 • matLieE6 +
        X 1 0 • matLieF1 + X 2 1 • matLieF2 + X 2 0 • matLieF3 +
        X 3 0 • matLieF4 + X 5 0 • matLieF5 + X 6 0 • matLieF6 := by
  let B : Mat K2 8 :=
    X 0 0 • matLieH1 + X 2 2 • matLieH2 +
    X 0 1 • matLieE1 + X 1 2 • matLieE2 + X 0 2 • matLieE3 +
    X 0 3 • matLieE4 + X 0 5 • matLieE5 + X 0 6 • matLieE6 +
    X 1 0 • matLieF1 + X 2 1 • matLieF2 + X 2 0 • matLieF3 +
    X 3 0 • matLieF4 + X 5 0 • matLieF5 + X 6 0 • matLieF6
  have hB : LieSpace G2 B :=
    lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add
      (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add
        (lieSpace_smul _ lieSpace_G2_H1) (lieSpace_smul _ lieSpace_G2_H2))
        (lieSpace_smul _ lieSpace_G2_E1)) (lieSpace_smul _ lieSpace_G2_E2))
        (lieSpace_smul _ lieSpace_G2_E3)) (lieSpace_smul _ lieSpace_G2_E4))
        (lieSpace_smul _ lieSpace_G2_E5)) (lieSpace_smul _ lieSpace_G2_E6))
        (lieSpace_smul _ lieSpace_G2_F1)) (lieSpace_smul _ lieSpace_G2_F2))
        (lieSpace_smul _ lieSpace_G2_F3)) (lieSpace_smul _ lieSpace_G2_F4))
        (lieSpace_smul _ lieSpace_G2_F5)) (lieSpace_smul _ lieSpace_G2_F6)
  have hder : isDerO (X + B) := lieSpace_G2_imp_isDerO (lieSpace_add hX hB)
  have hzero : X + B = 0 := by
    apply isDerO_eq_zero hder <;>
      simp [B, matLieH1, matLieH2, matLieE1, matLieE2, matLieE3, matLieE4, matLieE5, matLieE6,
        matLieF1, matLieF2, matLieF3, matLieF4, matLieF5, matLieF6,
        s1_conj_apply, s2_conj_apply, permS1, permS2, k2_add_self]
  ext i j
  have hij := congrFun (congrFun hzero i) j
  exact k2_eq_of_add_eq_zero hij

lemma lieSpace_B2_iff {X : Mat K2 8} :
    LieSpace B2 X ↔ LieSpace G2 X ∧ ∀ i j : Fin 8, j < i → X i j = 0 := by
  constructor
  · intro hX
    refine ⟨lieSpace_mono B2_le_G2 hX, fun i j hij => ?_⟩
    have hvan : Vanishes B2 (MvPolynomial.X (i, j)) := fun b hb => by simpa [entries] using hb.2 i j hij
    have h0 := hX (MvPolynomial.X (i, j)) hvan
    change derivAtOne (MvPolynomial.X (i, j)) X = 0 at h0
    rwa [derivAtOne_X] at h0
  · rintro ⟨hG, hup⟩
    rw [lieSpace_G2_decomp hG, hup 1 0 (by decide), hup 2 1 (by decide), hup 2 0 (by decide),
      hup 3 0 (by decide), hup 5 0 (by decide), hup 6 0 (by decide)]
    simp only [zero_smul, add_zero]
    exact lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add
      (lieSpace_smul _ lieSpace_B2_H1) (lieSpace_smul _ lieSpace_B2_H2))
      (lieSpace_smul _ lieSpace_B2_E1)) (lieSpace_smul _ lieSpace_B2_E2))
      (lieSpace_smul _ lieSpace_B2_E3)) (lieSpace_smul _ lieSpace_B2_E4))
      (lieSpace_smul _ lieSpace_B2_E5)) (lieSpace_smul _ lieSpace_B2_E6)

lemma lieSpace_B2_of_G2_six {X : Mat K2 8} (hG : LieSpace G2 X)
    (h10 : X 1 0 = 0) (h21 : X 2 1 = 0) (h20 : X 2 0 = 0)
    (h30 : X 3 0 = 0) (h50 : X 5 0 = 0) (h60 : X 6 0 = 0) : LieSpace B2 X := by
  rw [lieSpace_G2_decomp hG, h10, h21, h20, h30, h50, h60]
  simp only [zero_smul, add_zero]
  exact lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add
    (lieSpace_smul _ lieSpace_B2_H1) (lieSpace_smul _ lieSpace_B2_H2))
    (lieSpace_smul _ lieSpace_B2_E1)) (lieSpace_smul _ lieSpace_B2_E2))
    (lieSpace_smul _ lieSpace_B2_E3)) (lieSpace_smul _ lieSpace_B2_E4))
    (lieSpace_smul _ lieSpace_B2_E5)) (lieSpace_smul _ lieSpace_B2_E6)

/-! ### Module 4: Big cell, affine charts U0/U1/U2, SectionOn, Nullstellensatz & transitions -/

lemma expF1_sq (t : K2) : expF1 t * expF1 t = 1 := by
  rw [expF1_eq_conj]
  calc s1 * expE1 t * s1 * (s1 * expE1 t * s1)
      = s1 * expE1 t * (s1 * s1) * expE1 t * s1 := by simp [mul_assoc]
    _ = s1 * (expE1 t * expE1 t) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [expE1_sq, mul_one, s1_sq]

lemma expF2_sq (t : K2) : expF2 t * expF2 t = 1 := by
  rw [expF2_eq_conj]
  calc s2 * expE2 t * s2 * (s2 * expE2 t * s2)
      = s2 * expE2 t * (s2 * s2) * expE2 t * s2 := by simp [mul_assoc]
    _ = s2 * (expE2 t * expE2 t) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [expE2_sq, mul_one, s2_sq]

lemma expF3_sq (t : K2) : expF3 t * expF3 t = 1 := by
  unfold expF3
  calc s2 * expF1 t * s2 * (s2 * expF1 t * s2)
      = s2 * expF1 t * (s2 * s2) * expF1 t * s2 := by simp [mul_assoc]
    _ = s2 * (expF1 t * expF1 t) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [expF1_sq, mul_one, s2_sq]

lemma expF4_sq (t : K2) : expF4 t * expF4 t = 1 := by
  unfold expF4
  calc s1 * expF3 t * s1 * (s1 * expF3 t * s1)
      = s1 * expF3 t * (s1 * s1) * expF3 t * s1 := by simp [mul_assoc]
    _ = s1 * (expF3 t * expF3 t) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [expF3_sq, mul_one, s1_sq]

lemma expF5_sq (t : K2) : expF5 t * expF5 t = 1 := by
  unfold expF5
  calc s1 * expF2 t * s1 * (s1 * expF2 t * s1)
      = s1 * expF2 t * (s1 * s1) * expF2 t * s1 := by simp [mul_assoc]
    _ = s1 * (expF2 t * expF2 t) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [expF2_sq, mul_one, s1_sq]

lemma expF6_sq (t : K2) : expF6 t * expF6 t = 1 := by
  unfold expF6
  calc s2 * expF5 t * s2 * (s2 * expF5 t * s2)
      = s2 * expF5 t * (s2 * s2) * expF5 t * s2 := by simp [mul_assoc]
    _ = s2 * (expF5 t * expF5 t) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = 1 := by rw [expF5_sq, mul_one, s2_sq]

lemma expF1_mul (a b : K2) : expF1 a * expF1 b = expF1 (a + b) := by
  rw [expF1_eq_conj, expF1_eq_conj, expF1_eq_conj]
  calc s1 * expE1 a * s1 * (s1 * expE1 b * s1)
      = s1 * expE1 a * (s1 * s1) * expE1 b * s1 := by simp [mul_assoc]
    _ = s1 * (expE1 a * expE1 b) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = s1 * expE1 (a + b) * s1 := by rw [expE1_mul]

lemma expF2_mul (a b : K2) : expF2 a * expF2 b = expF2 (a + b) := by
  rw [expF2_eq_conj, expF2_eq_conj, expF2_eq_conj]
  calc s2 * expE2 a * s2 * (s2 * expE2 b * s2)
      = s2 * expE2 a * (s2 * s2) * expE2 b * s2 := by simp [mul_assoc]
    _ = s2 * (expE2 a * expE2 b) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = s2 * expE2 (a + b) * s2 := by rw [expE2_mul]

lemma expF3_mul (a b : K2) : expF3 a * expF3 b = expF3 (a + b) := by
  unfold expF3
  calc s2 * expF1 a * s2 * (s2 * expF1 b * s2)
      = s2 * expF1 a * (s2 * s2) * expF1 b * s2 := by simp [mul_assoc]
    _ = s2 * (expF1 a * expF1 b) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = s2 * expF1 (a + b) * s2 := by rw [expF1_mul]

lemma expF4_mul (a b : K2) : expF4 a * expF4 b = expF4 (a + b) := by
  unfold expF4
  calc s1 * expF3 a * s1 * (s1 * expF3 b * s1)
      = s1 * expF3 a * (s1 * s1) * expF3 b * s1 := by simp [mul_assoc]
    _ = s1 * (expF3 a * expF3 b) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = s1 * expF3 (a + b) * s1 := by rw [expF3_mul]

lemma expF5_mul (a b : K2) : expF5 a * expF5 b = expF5 (a + b) := by
  unfold expF5
  calc s1 * expF2 a * s1 * (s1 * expF2 b * s1)
      = s1 * expF2 a * (s1 * s1) * expF2 b * s1 := by simp [mul_assoc]
    _ = s1 * (expF2 a * expF2 b) * s1 := by rw [s1_sq, mul_one]; simp [mul_assoc]
    _ = s1 * expF2 (a + b) * s1 := by rw [expF2_mul]

lemma expF6_mul (a b : K2) : expF6 a * expF6 b = expF6 (a + b) := by
  unfold expF6
  calc s2 * expF5 a * s2 * (s2 * expF5 b * s2)
      = s2 * expF5 a * (s2 * s2) * expF5 b * s2 := by simp [mul_assoc]
    _ = s2 * (expF5 a * expF5 b) * s2 := by rw [s2_sq, mul_one]; simp [mul_assoc]
    _ = s2 * expF5 (a + b) * s2 := by rw [expF5_mul]

lemma mulVec_expF3 (t : K2) (x : Fin 8 → K2) :
    (expF3 t).1.mulVec x = ![x 0, x 1, x 2 + t * x 0, x 3 + t * x 1, x 4 + t * x 1,
      x 5, x 6 + t * x 3 + t * x 4 + t ^ 2 * x 1, x 7 + t * x 5] := by
  change (s2.1 * (expF1 t).1 * s2.1).mulVec x = _
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_s2, mulVec_expF1, mulVec_s2]
  ext i; fin_cases i <;> (simp [permS2]; try ring)

lemma mulVec_expF4 (t : K2) (x : Fin 8 → K2) :
    (expF4 t).1.mulVec x = ![x 0, x 1, x 2, x 3 + t * x 0, x 4 + t * x 0,
      x 5 + t * x 1, x 6 + t * x 2, x 7 + t * x 3 + t * x 4 + t ^ 2 * x 0] := by
  change (s1.1 * (expF3 t).1 * s1.1).mulVec x = _
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_s1, mulVec_expF3, mulVec_s1]
  ext i; fin_cases i <;> (simp [permS1]; try ring)

lemma w0_conj_expE1 (t : K2) : w0 * expE1 t * w0 = expF1 t := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (w0.1 * (expE1 t).1 * w0.1).mulVec x = (expF1 t).1.mulVec x
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_w0, mulVec_expE1, mulVec_w0, mulVec_expF1]
  ext i; fin_cases i <;> (simp [permW0]; try ring)

lemma w0_conj_expE2 (t : K2) : w0 * expE2 t * w0 = expF2 t := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (w0.1 * (expE2 t).1 * w0.1).mulVec x = (expF2 t).1.mulVec x
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_w0, mulVec_expE2, mulVec_w0, mulVec_expF2]
  ext i; fin_cases i <;> (simp [permW0]; try ring)

lemma w0_comm_s1 : w0 * s1 = s1 * w0 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (w0.1 * s1.1).mulVec x = (s1.1 * w0.1).mulVec x
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_w0, mulVec_s1, mulVec_w0, mulVec_s1]
  ext i; fin_cases i <;> rfl

lemma w0_comm_s2 : w0 * s2 = s2 * w0 := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change (w0.1 * s2.1).mulVec x = (s2.1 * w0.1).mulVec x
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_w0, mulVec_s2, mulVec_w0, mulVec_s2]
  ext i; fin_cases i <;> rfl

lemma w0_conj_expE3 (t : K2) : w0 * expE3 t * w0 = expF3 t := by
  unfold expE3 expF3
  calc w0 * (s2 * expE1 t * s2) * w0
      = (w0 * s2) * expE1 t * (s2 * w0) := by simp [mul_assoc]
    _ = (s2 * w0) * expE1 t * (w0 * s2) := by rw [w0_comm_s2]
    _ = s2 * (w0 * expE1 t * w0) * s2 := by simp [mul_assoc]
    _ = s2 * expF1 t * s2 := by rw [w0_conj_expE1]

lemma w0_conj_expE4 (t : K2) : w0 * expE4 t * w0 = expF4 t := by
  unfold expE4 expF4
  calc w0 * (s1 * expE3 t * s1) * w0
      = (w0 * s1) * expE3 t * (s1 * w0) := by simp [mul_assoc]
    _ = (s1 * w0) * expE3 t * (w0 * s1) := by rw [w0_comm_s1]
    _ = s1 * (w0 * expE3 t * w0) * s1 := by simp [mul_assoc]
    _ = s1 * expF3 t * s1 := by rw [w0_conj_expE3]

lemma w0_conj_expE5 (t : K2) : w0 * expE5 t * w0 = expF5 t := by
  unfold expE5 expF5
  calc w0 * (s1 * expE2 t * s1) * w0
      = (w0 * s1) * expE2 t * (s1 * w0) := by simp [mul_assoc]
    _ = (s1 * w0) * expE2 t * (w0 * s1) := by rw [w0_comm_s1]
    _ = s1 * (w0 * expE2 t * w0) * s1 := by simp [mul_assoc]
    _ = s1 * expF2 t * s1 := by rw [w0_conj_expE2]

lemma w0_conj_expE6 (t : K2) : w0 * expE6 t * w0 = expF6 t := by
  unfold expE6 expF6
  calc w0 * (s2 * expE5 t * s2) * w0
      = (w0 * s2) * expE5 t * (s2 * w0) := by simp [mul_assoc]
    _ = (s2 * w0) * expE5 t * (w0 * s2) := by rw [w0_comm_s2]
    _ = s2 * (w0 * expE5 t * w0) * s2 := by simp [mul_assoc]
    _ = s2 * expF5 t * s2 := by rw [w0_conj_expE5]

def Ux (x : Fin 6 → K2) : SL K2 8 :=
  expF6 (x 5) * expF5 (x 4) * expF4 (x 3) * expF3 (x 2) * expF2 (x 1) * expF1 (x 0)

def Uz (z : Fin 6 → K2) : SL K2 8 :=
  expF6 (z 5) * expF5 (z 4) * expF4 (z 3) * expF3 (z 2) * expF1 (z 0) * expF2 (z 1)

lemma Ux_mem_G2 (x : Fin 6 → K2) : Ux x ∈ G2 :=
  G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (expF6_mem_G2 _) (expF5_mem_G2 _))
    (expF4_mem_G2 _)) (expF3_mem_G2 _)) (expF2_mem_G2 _)) (expF1_mem_G2 _)

lemma Uz_mem_G2 (z : Fin 6 → K2) : Uz z ∈ G2 :=
  G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (expF6_mem_G2 _) (expF5_mem_G2 _))
    (expF4_mem_G2 _)) (expF3_mem_G2 _)) (expF1_mem_G2 _)) (expF2_mem_G2 _)

lemma Ux_inv_eq (x : Fin 6 → K2) :
    (Ux x)⁻¹ = expF1 (x 0) * expF2 (x 1) * expF3 (x 2) * expF4 (x 3) * expF5 (x 4) * expF6 (x 5) := by
  unfold Ux
  simp only [_root_.mul_inv_rev, mul_assoc,
    show (expF1 (x 0))⁻¹ = expF1 (x 0) from (eq_inv_of_mul_eq_one_left (expF1_sq _)).symm,
    show (expF2 (x 1))⁻¹ = expF2 (x 1) from (eq_inv_of_mul_eq_one_left (expF2_sq _)).symm,
    show (expF3 (x 2))⁻¹ = expF3 (x 2) from (eq_inv_of_mul_eq_one_left (expF3_sq _)).symm,
    show (expF4 (x 3))⁻¹ = expF4 (x 3) from (eq_inv_of_mul_eq_one_left (expF4_sq _)).symm,
    show (expF5 (x 4))⁻¹ = expF5 (x 4) from (eq_inv_of_mul_eq_one_left (expF5_sq _)).symm,
    show (expF6 (x 5))⁻¹ = expF6 (x 5) from (eq_inv_of_mul_eq_one_left (expF6_sq _)).symm]

lemma hT_mul_expE2 (t₁ t₂ : K2ˣ) (a : K2) :
    hT t₁ t₂ * expE2 a = expE2 ((t₁ : K2)⁻¹ ^ 3 * (t₂ : K2) ^ 2 * a) * hT t₁ t₂ := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((h1 t₁).1 * (h2 t₂).1 * (expE2 a).1).mulVec x =
    ((expE2 _).1 * ((h1 t₁).1 * (h2 t₂).1)).mulVec x
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expE2, mulVec_h2, mulVec_h1, mulVec_h2, mulVec_h1, mulVec_expE2]
  have h1ne : (t₁ : K2) ≠ 0 := t₁.ne_zero
  have h2ne : (t₂ : K2) ≠ 0 := t₂.ne_zero
  ext i; fin_cases i <;> (simp; try field_simp [h1ne, h2ne])

lemma hT_mul_expE5 (t₁ t₂ : K2ˣ) (a : K2) :
    hT t₁ t₂ * expE5 a = expE5 ((t₁ : K2) ^ 3 * (t₂ : K2)⁻¹ * a) * hT t₁ t₂ := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((h1 t₁).1 * (h2 t₂).1 * (s1.1 * (expE2 a).1 * s1.1)).mulVec x =
    ((s1.1 * (expE2 _).1 * s1.1) * ((h1 t₁).1 * (h2 t₂).1)).mulVec x
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_s1, mulVec_expE2, mulVec_s1, mulVec_h2, mulVec_h1, mulVec_h2, mulVec_h1,
    mulVec_s1, mulVec_expE2, mulVec_s1]
  have h1ne : (t₁ : K2) ≠ 0 := t₁.ne_zero
  have h2ne : (t₂ : K2) ≠ 0 := t₂.ne_zero
  ext i; fin_cases i <;> (simp [permS1]; try field_simp [h1ne, h2ne])

lemma hT_mul_expE6 (t₁ t₂ : K2ˣ) (a : K2) :
    hT t₁ t₂ * expE6 a = expE6 ((t₂ : K2) * a) * hT t₁ t₂ := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((h1 t₁).1 * (h2 t₂).1 * (s2.1 * (s1.1 * (expE2 a).1 * s1.1) * s2.1)).mulVec x =
    ((s2.1 * (s1.1 * (expE2 _).1 * s1.1) * s2.1) * ((h1 t₁).1 * (h2 t₂).1)).mulVec x
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_s2, mulVec_s1, mulVec_expE2, mulVec_s1, mulVec_s2, mulVec_h2, mulVec_h1,
    mulVec_h2, mulVec_h1, mulVec_s2, mulVec_s1, mulVec_expE2, mulVec_s1, mulVec_s2]
  have h1ne : (t₁ : K2) ≠ 0 := t₁.ne_zero
  have h2ne : (t₂ : K2) ≠ 0 := t₂.ne_zero
  ext i; fin_cases i <;> (simp [permS1, permS2]; try field_simp [h1ne, h2ne])

-- 2-variable Chevalley commutator relations in U^- mod 2 (instant compile!)
lemma expF6_comm_1 (a b : K2) : expF6 a * expF1 b = expF1 b * expF6 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF6 a).1 * (expF1 b).1).mulVec v = ((expF1 b).1 * (expF6 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF1, mulVec_expF6, mulVec_expF6, mulVec_expF1]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF6_comm_2 (a b : K2) : expF6 a * expF2 b = expF2 b * expF6 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF6 a).1 * (expF2 b).1).mulVec v = ((expF2 b).1 * (expF6 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF2, mulVec_expF6, mulVec_expF6, mulVec_expF2]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF6_comm_3 (a b : K2) : expF6 a * expF3 b = expF3 b * expF6 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF6 a).1 * (expF3 b).1).mulVec v = ((expF3 b).1 * (expF6 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF3, mulVec_expF6, mulVec_expF6, mulVec_expF3]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF6_comm_4 (a b : K2) : expF6 a * expF4 b = expF4 b * expF6 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF6 a).1 * (expF4 b).1).mulVec v = ((expF4 b).1 * (expF6 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF4, mulVec_expF6, mulVec_expF6, mulVec_expF4]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF6_comm_5 (a b : K2) : expF6 a * expF5 b = expF5 b * expF6 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF6 a).1 * (expF5 b).1).mulVec v = ((expF5 b).1 * (expF6 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF5, mulVec_expF6, mulVec_expF6, mulVec_expF5]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF5_comm_1 (a b : K2) : expF5 a * expF1 b = expF1 b * expF5 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF5 a).1 * (expF1 b).1).mulVec v = ((expF1 b).1 * (expF5 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF1, mulVec_expF5, mulVec_expF5, mulVec_expF1]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF5_comm_3 (a b : K2) : expF5 a * expF3 b = expF3 b * expF5 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF5 a).1 * (expF3 b).1).mulVec v = ((expF3 b).1 * (expF5 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF3, mulVec_expF5, mulVec_expF5, mulVec_expF3]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF5_comm_4 (a b : K2) : expF5 a * expF4 b = expF4 b * expF5 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF5 a).1 * (expF4 b).1).mulVec v = ((expF4 b).1 * (expF5 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF4, mulVec_expF5, mulVec_expF5, mulVec_expF4]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF5_mul_2 (a b : K2) : expF5 a * expF2 b = expF6 (a * b) * expF2 b * expF5 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF5 a).1 * (expF2 b).1).mulVec v = ((expF6 (a * b)).1 * (expF2 b).1 * (expF5 a).1).mulVec v
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF2, mulVec_expF5, mulVec_expF5, mulVec_expF2, mulVec_expF6]
  ext i; fin_cases i <;> (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma expF4_comm_2 (a b : K2) : expF4 a * expF2 b = expF2 b * expF4 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF4 a).1 * (expF2 b).1).mulVec v = ((expF2 b).1 * (expF4 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF2, mulVec_expF4, mulVec_expF4, mulVec_expF2]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF4_mul_3 (a b : K2) : expF4 a * expF3 b = expF6 (a * b) * expF3 b * expF4 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF4 a).1 * (expF3 b).1).mulVec v = ((expF6 (a * b)).1 * (expF3 b).1 * (expF4 a).1).mulVec v
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF3, mulVec_expF4, mulVec_expF4, mulVec_expF3, mulVec_expF6]
  ext i; fin_cases i <;> (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma expF3_comm_2 (a b : K2) : expF3 a * expF2 b = expF2 b * expF3 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF3 a).1 * (expF2 b).1).mulVec v = ((expF2 b).1 * (expF3 a).1).mulVec v
  simp only [← Matrix.mulVec_mulVec]; rw [mulVec_expF2, mulVec_expF3, mulVec_expF3, mulVec_expF2]
  ext i; fin_cases i <;> (simp; try ring)

lemma expF1_mul_4 (a b : K2) : expF1 a * expF4 b = expF5 (a * b) * expF4 b * expF1 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF1 a).1 * (expF4 b).1).mulVec v = ((expF5 (a * b)).1 * (expF4 b).1 * (expF1 a).1).mulVec v
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF4, mulVec_expF1, mulVec_expF1, mulVec_expF4, mulVec_expF5]
  ext i; fin_cases i <;> (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma expF1_mul_3 (a b : K2) :
    expF1 a * expF3 b = expF6 (a * b ^ 2) * expF5 (a ^ 2 * b) * expF3 b * expF1 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF1 a).1 * (expF3 b).1).mulVec v =
    ((expF6 (a * b ^ 2)).1 * (expF5 (a ^ 2 * b)).1 * (expF3 b).1 * (expF1 a).1).mulVec v
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF3, mulVec_expF1, mulVec_expF1, mulVec_expF3, mulVec_expF5, mulVec_expF6]
  ext i; fin_cases i <;> (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma expF1_mul_2 (a b : K2) :
    expF1 a * expF2 b =
      expF6 (a ^ 3 * b ^ 2) * expF5 (a ^ 3 * b) * expF4 (a ^ 2 * b) * expF3 (a * b) * expF2 b * expF1 a := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((expF1 a).1 * (expF2 b).1).mulVec v =
    ((expF6 (a ^ 3 * b ^ 2)).1 * (expF5 (a ^ 3 * b)).1 * (expF4 (a ^ 2 * b)).1 *
      (expF3 (a * b)).1 * (expF2 b).1 * (expF1 a).1).mulVec v
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF2, mulVec_expF1, mulVec_expF1, mulVec_expF2, mulVec_expF3, mulVec_expF4,
    mulVec_expF5, mulVec_expF6]
  ext i; fin_cases i <;>
    (simp; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four, k2_six]))

lemma expF6_lc_1 (a b : K2) (c : SL K2 8) : expF1 b * (expF6 a * c) = expF6 a * (expF1 b * c) := by
  rw [← mul_assoc, ← expF6_comm_1, mul_assoc]
lemma expF6_lc_2 (a b : K2) (c : SL K2 8) : expF2 b * (expF6 a * c) = expF6 a * (expF2 b * c) := by
  rw [← mul_assoc, ← expF6_comm_2, mul_assoc]
lemma expF6_lc_3 (a b : K2) (c : SL K2 8) : expF3 b * (expF6 a * c) = expF6 a * (expF3 b * c) := by
  rw [← mul_assoc, ← expF6_comm_3, mul_assoc]
lemma expF6_lc_4 (a b : K2) (c : SL K2 8) : expF4 b * (expF6 a * c) = expF6 a * (expF4 b * c) := by
  rw [← mul_assoc, ← expF6_comm_4, mul_assoc]
lemma expF6_lc_5 (a b : K2) (c : SL K2 8) : expF5 b * (expF6 a * c) = expF6 a * (expF5 b * c) := by
  rw [← mul_assoc, ← expF6_comm_5, mul_assoc]
lemma expF5_lc_1 (a b : K2) (c : SL K2 8) : expF1 b * (expF5 a * c) = expF5 a * (expF1 b * c) := by
  rw [← mul_assoc, ← expF5_comm_1, mul_assoc]
lemma expF5_lc_3 (a b : K2) (c : SL K2 8) : expF3 b * (expF5 a * c) = expF5 a * (expF3 b * c) := by
  rw [← mul_assoc, ← expF5_comm_3, mul_assoc]
lemma expF5_lc_4 (a b : K2) (c : SL K2 8) : expF4 b * (expF5 a * c) = expF5 a * (expF4 b * c) := by
  rw [← mul_assoc, ← expF5_comm_4, mul_assoc]
lemma expF4_lc_2 (a b : K2) (c : SL K2 8) : expF2 b * (expF4 a * c) = expF4 a * (expF2 b * c) := by
  rw [← mul_assoc, ← expF4_comm_2, mul_assoc]
lemma expF3_lc_2 (a b : K2) (c : SL K2 8) : expF2 b * (expF3 a * c) = expF3 a * (expF2 b * c) := by
  rw [← mul_assoc, ← expF3_comm_2, mul_assoc]
lemma expF6_mul_lc (a b : K2) (c : SL K2 8) : expF6 a * (expF6 b * c) = expF6 (a + b) * c := by
  rw [← mul_assoc, expF6_mul]
lemma expF5_mul_lc (a b : K2) (c : SL K2 8) : expF5 a * (expF5 b * c) = expF5 (a + b) * c := by
  rw [← mul_assoc, expF5_mul]
lemma expF4_mul_lc (a b : K2) (c : SL K2 8) : expF4 a * (expF4 b * c) = expF4 (a + b) * c := by
  rw [← mul_assoc, expF4_mul]
lemma expF3_mul_lc (a b : K2) (c : SL K2 8) : expF3 a * (expF3 b * c) = expF3 (a + b) * c := by
  rw [← mul_assoc, expF3_mul]

lemma Uz_eq_Ux (z : Fin 6 → K2) :
    Uz z = Ux ![z 0, z 1, z 0 * z 1 + z 2, z 0 ^ 2 * z 1 + z 3, z 0 ^ 3 * z 1 + z 4,
      z 0 ^ 3 * z 1 ^ 2 + z 0 ^ 2 * z 1 * z 2 + z 5] := by
  unfold Uz Ux
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h34 : expF3 (z 2) * expF4 (z 0 ^ 2 * z 1) =
      expF6 (z 0 ^ 2 * z 1 * z 2) * expF4 (z 0 ^ 2 * z 1) * expF3 (z 2) := by
    have := expF4_mul_3 (z 0 ^ 2 * z 1) (z 2)
    have h6sq := expF6_sq (z 0 ^ 2 * z 1 * z 2)
    calc expF3 (z 2) * expF4 (z 0 ^ 2 * z 1)
        = expF6 (z 0 ^ 2 * z 1 * z 2) * (expF6 (z 0 ^ 2 * z 1 * z 2) * expF3 (z 2) * expF4 (z 0 ^ 2 * z 1)) := by
            simp only [← mul_assoc, h6sq, one_mul]
      _ = expF6 (z 0 ^ 2 * z 1 * z 2) * (expF4 (z 0 ^ 2 * z 1) * expF3 (z 2)) := by rw [← this]
      _ = _ := by simp [mul_assoc]
  have h34_lc : ∀ c : SL K2 8, expF3 (z 2) * (expF4 (z 0 ^ 2 * z 1) * c) =
      expF6 (z 0 ^ 2 * z 1 * z 2) * (expF4 (z 0 ^ 2 * z 1) * (expF3 (z 2) * c)) := fun c => by
    rw [← mul_assoc, h34]; simp [mul_assoc]
  simp only [mul_assoc]
  rw [expF1_mul_2]
  simp only [mul_assoc, expF6_lc_3, expF6_lc_4, expF6_lc_5, expF6_mul_lc,
    expF5_lc_3, expF5_lc_4, expF5_mul_lc, h34_lc, expF4_mul_lc, expF3_mul_lc]
  rw [show z 5 + (z 0 ^ 3 * z 1 ^ 2 + z 0 ^ 2 * (z 1 * z 2)) = z 0 ^ 3 * z 1 ^ 2 + z 0 ^ 2 * (z 1 * z 2) + z 5 by ring,
    show z 4 + z 0 ^ 3 * z 1 = z 0 ^ 3 * z 1 + z 4 by ring,
    show z 3 + z 0 ^ 2 * z 1 = z 0 ^ 2 * z 1 + z 3 by ring,
    show z 2 + z 0 * z 1 = z 0 * z 1 + z 2 by ring]

lemma expF_reorder (y₁ y₃ y₄ y₅ y₆ y₂ : K2) :
    expF1 y₁ * expF3 y₃ * expF4 y₄ * expF5 y₅ * expF6 y₆ * expF2 y₂ =
      Ux ![y₁, y₂, y₁ * y₂ + y₃, y₁ ^ 2 * y₂ + y₄,
        y₁ ^ 3 * y₂ + y₁ ^ 2 * y₃ + y₁ * y₄ + y₅,
        y₁ ^ 3 * y₂ ^ 2 + y₁ ^ 2 * y₂ * y₃ + y₁ * y₃ ^ 2 + y₃ * y₄ + y₆] := by
  have hstep1 : expF1 y₁ * expF3 y₃ * expF4 y₄ * expF5 y₅ * expF6 y₆ =
      expF6 (y₆ + y₁ * y₃ ^ 2 + y₃ * y₄) * expF5 (y₅ + y₁ ^ 2 * y₃ + y₁ * y₄) *
      expF4 y₄ * expF3 y₃ * expF1 y₁ := by
    have h34 : expF3 y₃ * expF4 y₄ = expF6 (y₄ * y₃) * expF4 y₄ * expF3 y₃ := by
      have := expF4_mul_3 y₄ y₃
      calc expF3 y₃ * expF4 y₄
          = expF6 (y₄ * y₃) * (expF6 (y₄ * y₃) * expF3 y₃ * expF4 y₄) := by
              simp only [← mul_assoc, expF6_sq, one_mul]
        _ = expF6 (y₄ * y₃) * (expF4 y₄ * expF3 y₃) := by rw [← this]
        _ = _ := by simp [mul_assoc]
    have h34_lc : ∀ c : SL K2 8, expF3 y₃ * (expF4 y₄ * c) =
        expF6 (y₄ * y₃) * (expF4 y₄ * (expF3 y₃ * c)) := fun c => by
      rw [← mul_assoc, h34]; simp [mul_assoc]
    have h14_lc : ∀ c : SL K2 8, expF1 y₁ * (expF4 y₄ * c) =
        expF5 (y₁ * y₄) * (expF4 y₄ * (expF1 y₁ * c)) := fun c => by
      rw [← mul_assoc, expF1_mul_4]; simp [mul_assoc]
    rw [expF1_mul_3]
    simp only [mul_assoc, h14_lc, ← expF6_comm_1, ← expF5_comm_1,
      expF6_lc_1, expF6_lc_3, expF6_lc_4, expF6_lc_5, expF6_mul_lc,
      expF5_lc_1, expF5_lc_3, expF5_lc_4, expF5_mul_lc, h34_lc]
    rw [show y₁ * y₃ ^ 2 + y₄ * y₃ + y₆ = y₆ + y₁ * y₃ ^ 2 + y₃ * y₄ by ring,
      show y₁ ^ 2 * y₃ + (y₁ * y₄ + y₅) = y₅ + y₁ ^ 2 * y₃ + y₁ * y₄ by ring]
  rw [hstep1]
  have h := Uz_eq_Ux ![y₁, y₂, y₃, y₄, y₅ + y₁ ^ 2 * y₃ + y₁ * y₄, y₆ + y₁ * y₃ ^ 2 + y₃ * y₄]
  unfold Uz at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [h]
  unfold Ux
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show y₁ ^ 3 * y₂ ^ 2 + y₁ ^ 2 * y₂ * y₃ + (y₆ + y₁ * y₃ ^ 2 + y₃ * y₄) =
        y₁ ^ 3 * y₂ ^ 2 + y₁ ^ 2 * y₂ * y₃ + y₁ * y₃ ^ 2 + y₃ * y₄ + y₆ by ring,
    show y₁ ^ 3 * y₂ + (y₅ + y₁ ^ 2 * y₃ + y₁ * y₄) =
        y₁ ^ 3 * y₂ + y₁ ^ 2 * y₃ + y₁ * y₄ + y₅ by ring]

lemma Ux_col0 (x : Fin 6 → K2) :
    (Ux x).1.mulVec (Pi.single 0 1) =
      ![1, x 0, x 0 * x 1 + x 2, x 0 * x 2 + x 3, x 0 * x 2 + x 3, x 0 * x 3 + x 4,
        x 0 * x 1 * x 3 + x 0 * x 2 ^ 2 + x 2 * x 3 + x 5,
        x 0 * x 1 * x 4 + x 0 * x 5 + x 2 * x 4 + x 3 ^ 2] := by
  change ((expF6 (x 5)).1 * (expF5 (x 4)).1 * (expF4 (x 3)).1 * (expF3 (x 2)).1 * (expF2 (x 1)).1 * (expF1 (x 0)).1).mulVec _ = _
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF1, mulVec_expF2, mulVec_expF3, mulVec_expF4, mulVec_expF5, mulVec_expF6]
  ext i; fin_cases i <;>
    (simp [Pi.single_apply]; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma Ux_col1 (x : Fin 6 → K2) :
    (Ux x).1.mulVec (Pi.single 1 1) =
      ![0, 1, x 1, x 2, x 2, x 3, x 1 * x 3 + x 2 ^ 2, x 1 * x 4 + x 5] := by
  change ((expF6 (x 5)).1 * (expF5 (x 4)).1 * (expF4 (x 3)).1 * (expF3 (x 2)).1 * (expF2 (x 1)).1 * (expF1 (x 0)).1).mulVec _ = _
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [mulVec_expF1, mulVec_expF2, mulVec_expF3, mulVec_expF4, mulVec_expF5, mulVec_expF6]
  ext i; fin_cases i <;>
    (simp [Pi.single_apply]; try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

-- Big cell polynomial & characterization
def minor01 (g : SL K2 8) (i j : Fin 8) : K2 := g.1 i 0 * g.1 j 1 + g.1 j 0 * g.1 i 1
def delta0 (g : SL K2 8) : K2 := g.1 0 0 * minor01 g 0 1

def minorPoly (i j : Fin 8) : CoordPoly K2 8 :=
  MvPolynomial.X (Sum.inl (i, 0)) * MvPolynomial.X (Sum.inl (j, 1)) +
  MvPolynomial.X (Sum.inl (j, 0)) * MvPolynomial.X (Sum.inl (i, 1))

def delta0Poly : CoordPoly K2 8 := MvPolynomial.X (Sum.inl (0, 0)) * minorPoly 0 1
def delta1Poly : CoordPoly K2 8 := MvPolynomial.X (Sum.inl (1, 0)) * minorPoly 0 1
def delta2Poly : CoordPoly K2 8 := MvPolynomial.X (Sum.inl (0, 0)) * minorPoly 0 2

lemma atPair_delta0Poly (p : Pair K2 8) : atPair delta0Poly p = delta0 p.1 := by
  simp [atPair, delta0Poly, minorPoly, delta0, minor01, entries]

lemma atPair_delta1Poly (p : Pair K2 8) : atPair delta1Poly p = delta0 (s1 * p.1) := by
  have hs : ∀ i j : Fin 8, (s1 * p.1).1 i j = p.1.1 (permS1 i) j := fun i j => by
    have h := congrFun (mulVec_s1 (p.1.1.mulVec (Pi.single j 1))) i
    rw [Matrix.mulVec_mulVec] at h
    simpa [mulVec_single_one] using h
  simp only [atPair, delta1Poly, minorPoly, delta0, minor01, map_mul, map_add, eval_X,
    Sum.elim_inl, entries, hs, permS1]
  ring

lemma atPair_delta2Poly (p : Pair K2 8) : atPair delta2Poly p = delta0 (s2 * p.1) := by
  have hs : ∀ i j : Fin 8, (s2 * p.1).1 i j = p.1.1 (permS2 i) j := fun i j => by
    have h := congrFun (mulVec_s2 (p.1.1.mulVec (Pi.single j 1))) i
    rw [Matrix.mulVec_mulVec] at h
    simpa [mulVec_single_one] using h
  simp only [atPair, delta2Poly, minorPoly, delta0, minor01, map_mul, map_add, eval_X,
    Sum.elim_inl, entries, hs, permS2]

lemma B2_diag_ne_zero {b : SL K2 8} (hb : b ∈ B2) (i : Fin 8) : b.1 i i ≠ 0 := by
  have hdet : b.1.det = ∏ k : Fin 8, b.1 k k :=
    Matrix.det_of_isUpperTriangular fun r c hrc => hb.2 r c hrc
  rw [b.2] at hdet
  intro h0
  have hp : (∏ k : Fin 8, b.1 k k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hp] at hdet; exact one_ne_zero hdet

lemma mul_B2_col0 (g : SL K2 8) {b : SL K2 8} (hb : b ∈ B2) (i : Fin 8) :
    (g * b).1 i 0 = g.1 i 0 * b.1 0 0 := by
  change (g.1 * b.1) i 0 = _
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · intro k _ hk; rw [hb.2 k 0 (Fin.pos_iff_ne_zero.mpr hk), mul_zero]
  · intro h; exact absurd (Finset.mem_univ 0) h

lemma mul_B2_col1 (g : SL K2 8) {b : SL K2 8} (hb : b ∈ B2) (i : Fin 8) :
    (g * b).1 i 1 = g.1 i 0 * b.1 0 1 + g.1 i 1 * b.1 1 1 := by
  change (g.1 * b.1) i 1 = _
  rw [Matrix.mul_apply, Finset.sum_eq_add 0 1 (by decide)]
  · rintro k _ ⟨hk0, hk1⟩
    have hgt : (1 : Fin 8) < k := by
      have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
      have : k.1 ≠ 1 := fun h => hk1 (Fin.ext h)
      show (1 : ℕ) < k.1; omega
    rw [hb.2 k 1 hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ 0) h
  · intro h; exact absurd (Finset.mem_univ 1) h

lemma minor01_mul_B2 (g : SL K2 8) {b : SL K2 8} (hb : b ∈ B2) (i j : Fin 8) :
    minor01 (g * b) i j = b.1 0 0 * b.1 1 1 * minor01 g i j := by
  simp only [minor01, mul_B2_col0 g hb, mul_B2_col1 g hb]
  apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]

lemma delta0_mul_B2 (g : SL K2 8) {b : SL K2 8} (hb : b ∈ B2) :
    delta0 (g * b) = (b.1 0 0) ^ 2 * b.1 1 1 * delta0 g := by
  simp only [delta0, mul_B2_col0 g hb, minor01_mul_B2 g hb]; ring

lemma bigCell_factor {g : SL K2 8} (hg : g ∈ G2) (hd : delta0 g ≠ 0) :
    ∃ x : Fin 6 → K2, ∃ b ∈ B2, g = Ux x * b := by
  obtain ⟨k, b₁, hb₁, b₂, hb₂, hwg⟩ := bruhat_decomp (w0 * g) (G2.mul_mem w0_mem_G2 hg)
  -- g = (w0 * b₁ * w0) * (w0 * weylEl k) * b₂
  let weylMulW0 : Fin 12 → Fin 12 := fun k =>
    weylMulS1 (weylMulS2 (weylMulS1 (weylMulS2 (weylMulS1 (weylMulS2 k)))))
  have hw0_mul : w0 * weylEl k = weylEl (weylMulW0 k) := by
    have : w0 = s1 * s2 * s1 * s2 * s1 * s2 := by simp [w0, pow_succ, pow_zero, mul_assoc]
    rw [this]; simp only [mul_assoc, s1_mul_weylEl, s2_mul_weylEl, weylMulW0]
  set k' := weylMulW0 k
  set l := w0 * b₁ * w0
  have hg_eq : g = l * weylEl k' * b₂ := by
    have h1 := congrArg (w0 * ·) hwg
    rw [← mul_assoc, w0_sq, one_mul] at h1
    rw [h1, ← hw0_mul]
    simp only [l, mul_assoc]
    rw [← mul_assoc w0 w0, w0_sq, one_mul]
  have hl_low : ∀ i j : Fin 8, i < j → l.1 i j = 0 := by
    intro i j hij
    change (w0.1 * b₁.1 * w0.1) i j = 0
    rw [w0_conj_apply]
    have hgt : permW0 j < permW0 i := by
      revert i j hij; decide
    exact hb₁.2 (permW0 i) (permW0 j) hgt
  have hd' : delta0 (l * weylEl k') ≠ 0 := by
    rw [hg_eq, delta0_mul_B2 _ hb₂] at hd
    exact right_ne_zero_of_mul hd
  have hlw : ∀ i j : Fin 8, (l * weylEl k').1 i j =
      ∑ r : Fin 8, l.1 i r * (if j = weylPerm k' r then 1 else 0) := fun i j => by
    change (l.1 * (weylEl k').1) i j = _; simp only [Matrix.mul_apply, weylEl_entry]
  have hlw00 : (l * weylEl k').1 0 0 = if 0 = weylPerm k' 0 then l.1 0 0 else 0 := by
    rw [hlw 0 0, Finset.sum_eq_single 0]
    · by_cases h : (0 : Fin 8) = weylPerm k' 0
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    · intro r _ hr; rw [hl_low 0 r (Fin.pos_iff_ne_zero.mpr hr), zero_mul]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hwp0 : weylPerm k' 0 = 0 := by
    by_contra hne
    have h0 : (l * weylEl k').1 0 0 = 0 := by rw [hlw00, if_neg (Ne.symm hne)]
    exact hd' (by simp [delta0, h0])
  have hlw01 : (l * weylEl k').1 0 1 = 0 := by
    rw [hlw 0 1, Finset.sum_eq_single 0]
    · rw [hwp0]; simp
    · intro r _ hr; rw [hl_low 0 r (Fin.pos_iff_ne_zero.mpr hr), zero_mul]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hlw11 : (l * weylEl k').1 1 1 = if 1 = weylPerm k' 1 then l.1 1 1 else 0 := by
    rw [hlw 1 1, Finset.sum_eq_add 0 1 (by decide)]
    · rw [hwp0]
      have h10 : (1 : Fin 8) ≠ 0 := by decide
      rw [if_neg h10, mul_zero, zero_add]
      by_cases h : (1 : Fin 8) = weylPerm k' 1
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    · rintro r _ ⟨hr0, hr1⟩
      have hgt : (1 : Fin 8) < r := by
        have : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
        have : r.1 ≠ 1 := fun h => hr1 (Fin.ext h)
        show (1 : ℕ) < r.1; omega
      rw [hl_low 1 r hgt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ 0) h
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hwp1 : weylPerm k' 1 = 1 := by
    by_contra hne
    have h0 : (l * weylEl k').1 1 1 = 0 := by rw [hlw11, if_neg (Ne.symm hne)]
    exact hd' (by simp [delta0, minor01, h0, hlw01])
  have hk'0_aux : ∀ j : Fin 12, weylPerm j 0 = 0 → weylPerm j 1 = 1 → j = 0 := by decide
  have hk'0 : k' = 0 := hk'0_aux k' hwp0 hwp1
  rw [hk'0, weylEl, mul_one] at hg_eq
  -- Factor l = w0 * b₁ * w0 using B2_factor on b₁!
  obtain ⟨y₁, y₃, y₄, t₁, t₂, y₅, y₆, y₂, hb1f⟩ := B2_factor b₁ hb₁
  have hb1' : b₁ = expE1 y₁ * expE3 y₃ * expE4 y₄ *
      expE5 ((t₁ : K2) ^ 3 * (t₂ : K2)⁻¹ * y₅) *
      expE6 ((t₂ : K2) * y₆) *
      expE2 ((t₁ : K2)⁻¹ ^ 3 * (t₂ : K2) ^ 2 * y₂) * hT t₁ t₂ := by
    rw [hb1f]
    simp only [mul_assoc]
    rw [← mul_assoc (hT t₁ t₂) (expE5 y₅), hT_mul_expE5, mul_assoc,
      ← mul_assoc (hT t₁ t₂) (expE6 y₆), hT_mul_expE6]
    simp only [mul_assoc, hT_mul_expE2]
  have hl_eq : l = expF1 y₁ * expF3 y₃ * expF4 y₄ *
      expF5 ((t₁ : K2) ^ 3 * (t₂ : K2)⁻¹ * y₅) *
      expF6 ((t₂ : K2) * y₆) *
      expF2 ((t₁ : K2)⁻¹ ^ 3 * (t₂ : K2) ^ 2 * y₂) * (w0 * hT t₁ t₂ * w0) := by
    have hw : ∀ a b : SL K2 8, w0 * (a * b) * w0 = (w0 * a * w0) * (w0 * b * w0) := fun a b => by
      simp only [mul_assoc]; rw [← mul_assoc w0 w0, w0_sq, one_mul]
    change w0 * b₁ * w0 = _
    rw [hb1', hw, hw, hw, hw, hw, hw, w0_conj_expE1, w0_conj_expE3, w0_conj_expE4,
      w0_conj_expE5, w0_conj_expE6, w0_conj_expE2]
  have hT_B2 : w0 * hT t₁ t₂ * w0 ∈ B2 := by
    refine ⟨G2.mul_mem (G2.mul_mem w0_mem_G2 (hT_mem_G2 t₁ t₂)) w0_mem_G2, fun i j hij => ?_⟩
    change (w0.1 * (hT t₁ t₂).1 * w0.1) i j = 0
    rw [w0_conj_apply, hT, Matrix.SpecialLinearGroup.coe_mul]
    have hne : permW0 i ≠ permW0 j := by revert i j hij; decide
    simp [h1, h2, matH1, matH2, Matrix.diagonal_apply_ne _ hne]
  rw [hl_eq, expF_reorder] at hg_eq
  exact ⟨_, (w0 * hT t₁ t₂ * w0) * b₂, B2.mul_mem hT_B2 hb₂, by simpa [mul_assoc] using hg_eq⟩

-- TangentOpen for U0, U1, U2, U01, U02!
def U0 : Set (Pair K2 8) := { p | p.1 ∈ G2 ∧ LieSpace G2 p.2 ∧ atPair delta0Poly p ≠ 0 }
def U1 : Set (Pair K2 8) := { p | p.1 ∈ G2 ∧ LieSpace G2 p.2 ∧ atPair delta1Poly p ≠ 0 }
def U2 : Set (Pair K2 8) := { p | p.1 ∈ G2 ∧ LieSpace G2 p.2 ∧ atPair delta2Poly p ≠ 0 }
def U01 : Set (Pair K2 8) := U0 ∩ U1
def U02 : Set (Pair K2 8) := U0 ∩ U2

lemma tangentOpen_of_poly {a : CoordPoly K2 8}
    (hinv : ∀ x y : Pair K2 8, SameTangent B2 x y → (atPair a x ≠ 0 ↔ atPair a y ≠ 0)) :
    TangentOpen G2 B2 { p | p.1 ∈ G2 ∧ LieSpace G2 p.2 ∧ atPair a p ≠ 0 } := by
  rintro x ⟨hxG, hxL, hxa⟩
  refine ⟨hxG, hxL, fun y hyG hyL hxy => ⟨hyG, hyL, (hinv x y hxy).mp hxa⟩,
    a, hxa, fun y hyG hyL hya => ⟨hyG, hyL, hya⟩⟩

lemma sameTangent_delta0 {s : SL K2 8} {x y : Pair K2 8} (hxy : SameTangent B2 x y) :
    delta0 (s * x.1) ≠ 0 ↔ delta0 (s * y.1) ≠ 0 := by
  rcases hxy with ⟨b, hb, hy1, _⟩
  rw [hy1, ← mul_assoc, delta0_mul_B2 (s * x.1) hb]
  have hne : (b.1 0 0) ^ 2 * b.1 1 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (B2_diag_ne_zero hb 0)) (B2_diag_ne_zero hb 1)
  exact ⟨fun h => mul_ne_zero hne h, fun h => right_ne_zero_of_mul h⟩

lemma tangentOpen_U0 : TangentOpen G2 B2 U0 :=
  tangentOpen_of_poly fun x y hxy => by
    simp only [atPair_delta0Poly]
    simpa using sameTangent_delta0 (s := 1) hxy

lemma tangentOpen_U1 : TangentOpen G2 B2 U1 :=
  tangentOpen_of_poly fun x y hxy => by
    simp only [atPair_delta1Poly]; exact sameTangent_delta0 (s := s1) hxy

lemma tangentOpen_U2 : TangentOpen G2 B2 U2 :=
  tangentOpen_of_poly fun x y hxy => by
    simp only [atPair_delta2Poly]; exact sameTangent_delta0 (s := s2) hxy

lemma tangentOpen_U01 : TangentOpen G2 B2 U01 := by
  have heq : U01 = { p | p.1 ∈ G2 ∧ LieSpace G2 p.2 ∧ atPair (delta0Poly * delta1Poly) p ≠ 0 } := by
    ext p; simp [U01, U0, U1, atPair, mul_ne_zero_iff]; tauto
  rw [heq]
  exact tangentOpen_of_poly fun x y hxy => by
    simp only [atPair, map_mul, mul_ne_zero_iff]
    have h0 := sameTangent_delta0 (s := 1) hxy
    have h1 := sameTangent_delta0 (s := s1) hxy
    simp only [one_mul, ← atPair_delta0Poly] at h0
    simp only [← atPair_delta1Poly] at h1
    exact ⟨fun ⟨a, b⟩ => ⟨h0.mp a, h1.mp b⟩, fun ⟨a, b⟩ => ⟨h0.mpr a, h1.mpr b⟩⟩

lemma tangentOpen_U02 : TangentOpen G2 B2 U02 := by
  have heq : U02 = { p | p.1 ∈ G2 ∧ LieSpace G2 p.2 ∧ atPair (delta0Poly * delta2Poly) p ≠ 0 } := by
    ext p; simp [U02, U0, U2, atPair, mul_ne_zero_iff]; tauto
  rw [heq]
  exact tangentOpen_of_poly fun x y hxy => by
    simp only [atPair, map_mul, mul_ne_zero_iff]
    have h0 := sameTangent_delta0 (s := 1) hxy
    have h2 := sameTangent_delta0 (s := s2) hxy
    simp only [one_mul, ← atPair_delta0Poly] at h0
    simp only [← atPair_delta2Poly] at h2
    exact ⟨fun ⟨a, b⟩ => ⟨h0.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h0.mpr a, h2.mpr b⟩⟩

-- SectionOn algebra lemmas
lemma sectionOn_const {U : Set (Pair K2 8)} (c : K2) : SectionOn B2 U (fun _ => c) :=
  ⟨fun _ _ _ => rfl, fun _ => ⟨C c, 1, by simp [atPair], fun _ _ => by simp [atPair]⟩⟩

lemma sectionOn_add {U : Set (Pair K2 8)} {f g : U → K2}
    (hf : SectionOn B2 U f) (hg : SectionOn B2 U g) : SectionOn B2 U (f + g) := by
  refine ⟨fun x y hxy => by simp [hf.1 x y hxy, hg.1 x y hxy], fun x => ?_⟩
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf.2 x
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg.2 x
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [atPair, map_mul]; exact mul_ne_zero hb₁ hb₂, fun y hy => ?_⟩
  simp only [atPair, map_mul, map_add] at hy ⊢
  have hy₁ : atPair b₁ y.1 ≠ 0 := left_ne_zero_of_mul hy
  have hy₂ : atPair b₂ y.1 ≠ 0 := right_ne_zero_of_mul hy
  have e1 := h₁ y hy₁; have e2 := h₂ y hy₂
  simp only [Pi.add_apply]
  calc (f y + g y) * (atPair b₁ y.1 * atPair b₂ y.1)
      = (f y * atPair b₁ y.1) * atPair b₂ y.1 + (g y * atPair b₂ y.1) * atPair b₁ y.1 := by ring
    _ = atPair a₁ y.1 * atPair b₂ y.1 + atPair a₂ y.1 * atPair b₁ y.1 := by rw [e1, e2]

lemma sectionOn_mul {U : Set (Pair K2 8)} {f g : U → K2}
    (hf : SectionOn B2 U f) (hg : SectionOn B2 U g) : SectionOn B2 U (f * g) := by
  refine ⟨fun x y hxy => by simp [hf.1 x y hxy, hg.1 x y hxy], fun x => ?_⟩
  obtain ⟨a₁, b₁, hb₁, h₁⟩ := hf.2 x
  obtain ⟨a₂, b₂, hb₂, h₂⟩ := hg.2 x
  refine ⟨a₁ * a₂, b₁ * b₂, by rw [atPair, map_mul]; exact mul_ne_zero hb₁ hb₂, fun y hy => ?_⟩
  simp only [atPair, map_mul] at hy ⊢
  have hy₁ : atPair b₁ y.1 ≠ 0 := left_ne_zero_of_mul hy
  have hy₂ : atPair b₂ y.1 ≠ 0 := right_ne_zero_of_mul hy
  simp only [Pi.mul_apply]
  calc (f y * g y) * (atPair b₁ y.1 * atPair b₂ y.1)
      = (f y * atPair b₁ y.1) * (g y * atPair b₂ y.1) := by ring
    _ = atPair a₁ y.1 * atPair a₂ y.1 := by rw [h₁ y hy₁, h₂ y hy₂]

lemma sectionOn_eval_mvPoly {U : Set (Pair K2 8)} {cs : Fin 12 → U → K2}
    (hcs : ∀ i, SectionOn B2 U (cs i)) (P : MvPolynomial (Fin 12) K2) :
    SectionOn B2 U (fun x => eval (fun i => cs i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using sectionOn_const (U := U) c
  | add p q ihp ihq => simpa [Pi.add_def] using sectionOn_add ihp ihq
  | mul_X p i ih => simpa [Pi.mul_def] using sectionOn_mul ih (hcs i)

-- Generic Weak Nullstellensatz extraction lemma for ANY polynomial chart Φ : K2^12 → U!
lemma extract_poly_of_sectionOn {U : Set (Pair K2 8)}
    (Φ : (Fin 12 → K2) → Pair K2 8) (hΦ : ∀ q, Φ q ∈ U)
    (Pg : Index 8 → MvPolynomial (Fin 12) K2) (PX : Index 8 → MvPolynomial (Fin 12) K2)
    (hPg : ∀ ij q, entries (Φ q).1 ij = eval q (Pg ij))
    (hPX : ∀ ij q, (Φ q).2 ij.1 ij.2 = eval q (PX ij))
    {f : U → K2} (hf : SectionOn B2 U f) :
    ∃ P : MvPolynomial (Fin 12) K2, ∀ q, f ⟨Φ q, hΦ q⟩ = eval q P := by
  let pull : CoordPoly K2 8 → MvPolynomial (Fin 12) K2 := aeval (Sum.elim Pg PX)
  have hpull : ∀ (h : CoordPoly K2 8) (q : Fin 12 → K2), eval q (pull h) = atPair h (Φ q) := by
    intro h q
    induction h using MvPolynomial.induction_on with
    | C c => simp [pull, atPair]
    | add p₁ p₂ ih₁ ih₂ => simp only [pull, atPair, map_add, ih₁, ih₂]
    | mul_X p₁ s ih =>
      simp only [pull, atPair, map_mul, aeval_X, eval_X]
      rw [ih]; congr 1
      cases s with
      | inl ij => exact (hPg ij q).symm
      | inr ij => exact (hPX ij q).symm
  have hloc : ∀ q : Fin 12 → K2, ∃ A B : MvPolynomial (Fin 12) K2,
      eval q B ≠ 0 ∧ ∀ r, eval r B ≠ 0 → f ⟨Φ r, hΦ r⟩ * eval r B = eval r A := by
    intro q
    obtain ⟨a, b, hbq, hab⟩ := hf.2 ⟨Φ q, hΦ q⟩
    refine ⟨pull a, pull b, by rwa [hpull], fun r hbr => ?_⟩
    rw [hpull, hpull]
    exact hab ⟨Φ r, hΦ r⟩ (by rwa [← hpull])
  choose A B hBq hAB using hloc
  have hcompat : ∀ q₁ q₂ : Fin 12 → K2, A q₁ * B q₂ = A q₂ * B q₁ := by
    intro q₁ q₂
    have hmul0 : B q₁ * B q₂ * (A q₁ * B q₂ - A q₂ * B q₁) = 0 := by
      apply MvPolynomial.funext; intro r
      simp only [map_mul, map_sub, map_zero]
      by_cases h1 : eval r (B q₁) = 0
      · simp [h1]
      · by_cases h2 : eval r (B q₂) = 0
        · simp [h2]
        · have e1 := hAB q₁ r h1; have e2 := hAB q₂ r h2
          have hsub : eval r (A q₁) * eval r (B q₂) - eval r (A q₂) * eval r (B q₁) = 0 := by
            rw [← e1, ← e2]; ring
          rw [hsub, mul_zero]
    have hB1 : B q₁ ≠ 0 := fun h => hBq q₁ (by rw [h, map_zero])
    have hB2 : B q₂ ≠ 0 := fun h => hBq q₂ (by rw [h, map_zero])
    have hdiff0 : A q₁ * B q₂ - A q₂ * B q₁ = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hB1 hB2)
    exact sub_eq_zero.mp hdiff0
  let I : Ideal (MvPolynomial (Fin 12) K2) := Ideal.span (Set.range B)
  have hzero : MvPolynomial.zeroLocus K2 I = ∅ := by
    ext q; simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    exact hBq q (hq (B q) (Ideal.subset_span ⟨q, rfl⟩))
  have h1rad : (1 : MvPolynomial (Fin 12) K2) ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := K2) (K := K2) I, hzero]
    intro q hq; exact hq.elim
  obtain ⟨m, hm⟩ := h1rad
  rw [one_pow] at hm
  have h1mem : (1 : MvPolynomial (Fin 12) K2) ∈ Submodule.span (MvPolynomial (Fin 12) K2) (Set.range B) := hm
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1mem
  obtain ⟨c, hc⟩ := h1mem
  refine ⟨c.sum fun q p => p * A q, fun r => ?_⟩
  have hr : eval r (B r) ≠ 0 := hBq r
  apply mul_right_cancel₀ hr
  rw [hAB r r hr]
  simp only [Finsupp.sum, map_sum, map_mul, Finset.sum_mul]
  calc eval r (A r) = eval r (A r) * eval r 1 := by simp
    _ = eval r (A r) * eval r (c.sum fun q p => p • B q) := by rw [← hc]
    _ = ∑ q ∈ c.support, eval r (c q) * (eval r (A r) * eval r (B q)) := by
        simp only [Finsupp.sum, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ q ∈ c.support, eval r (c q) * eval r (A q) * eval r (B r) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hcr := congrArg (eval r) (hcompat r q)
        simp only [map_mul] at hcr
        rw [hcr]; ring

-- Second half of Module 4: Coordinates coord0/1/2, chart maps Φ0/1/2, overlap transitions!
def sumF (y : Fin 6 → K2) : Mat K2 8 :=
  y 0 • matLieF1 + y 1 • matLieF2 + y 2 • matLieF3 + y 3 • matLieF4 + y 4 • matLieF5 + y 5 • matLieF6

lemma lieSpace_G2_sumF (y : Fin 6 → K2) : LieSpace G2 (sumF y) :=
  lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add (lieSpace_add
    (lieSpace_smul _ lieSpace_G2_F1) (lieSpace_smul _ lieSpace_G2_F2))
    (lieSpace_smul _ lieSpace_G2_F3)) (lieSpace_smul _ lieSpace_G2_F4))
    (lieSpace_smul _ lieSpace_G2_F5)) (lieSpace_smul _ lieSpace_G2_F6)

lemma sumF_lower_entries (y : Fin 6 → K2) :
    sumF y 1 0 = y 0 ∧ sumF y 2 1 = y 1 ∧ sumF y 2 0 = y 2 ∧
    sumF y 3 0 = y 3 ∧ sumF y 5 0 = y 4 ∧ sumF y 6 0 = y 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sumF, matLieF1, matLieF2, matLieF3, matLieF4, matLieF5, matLieF6,
      matLieE1, matLieE2, s1_conj_apply, s2_conj_apply, permS1, permS2]

def xCoord0 (g : SL K2 8) : Fin 6 → K2 :=
  ![g.1 1 0 / g.1 0 0,
    minor01 g 0 2 / minor01 g 0 1,
    minor01 g 0 3 / minor01 g 0 1,
    minor01 g 0 5 / minor01 g 0 1,
    minor01 g 1 5 / minor01 g 0 1,
    (minor01 g 0 7 * minor01 g 0 1 + minor01 g 0 2 * minor01 g 1 5) / minor01 g 0 1 ^ 2]

lemma xCoord0_mul_B2 (g : SL K2 8) {b : SL K2 8} (hb : b ∈ B2) :
    xCoord0 (g * b) = xCoord0 g := by
  have hb0 : b.1 0 0 ≠ 0 := B2_diag_ne_zero hb 0
  have hb1 : b.1 1 1 ≠ 0 := B2_diag_ne_zero hb 1
  have hb01 : b.1 0 0 * b.1 1 1 ≠ 0 := mul_ne_zero hb0 hb1
  ext i; fin_cases i
  · change (g * b).1 1 0 / (g * b).1 0 0 = g.1 1 0 / g.1 0 0
    rw [mul_B2_col0 g hb, mul_B2_col0 g hb, mul_div_mul_right _ _ hb0]
  · change minor01 (g * b) 0 2 / minor01 (g * b) 0 1 = minor01 g 0 2 / minor01 g 0 1
    rw [minor01_mul_B2 g hb, minor01_mul_B2 g hb, mul_div_mul_left _ _ hb01]
  · change minor01 (g * b) 0 3 / minor01 (g * b) 0 1 = minor01 g 0 3 / minor01 g 0 1
    rw [minor01_mul_B2 g hb, minor01_mul_B2 g hb, mul_div_mul_left _ _ hb01]
  · change minor01 (g * b) 0 5 / minor01 (g * b) 0 1 = minor01 g 0 5 / minor01 g 0 1
    rw [minor01_mul_B2 g hb, minor01_mul_B2 g hb, mul_div_mul_left _ _ hb01]
  · change minor01 (g * b) 1 5 / minor01 (g * b) 0 1 = minor01 g 1 5 / minor01 g 0 1
    rw [minor01_mul_B2 g hb, minor01_mul_B2 g hb, mul_div_mul_left _ _ hb01]
  · change (minor01 (g * b) 0 7 * minor01 (g * b) 0 1 + minor01 (g * b) 0 2 * minor01 (g * b) 1 5) /
        minor01 (g * b) 0 1 ^ 2 =
      (minor01 g 0 7 * minor01 g 0 1 + minor01 g 0 2 * minor01 g 1 5) / minor01 g 0 1 ^ 2
    simp only [minor01_mul_B2 g hb]
    have : (b.1 0 0 * b.1 1 1 * minor01 g 0 7 * (b.1 0 0 * b.1 1 1 * minor01 g 0 1) +
        b.1 0 0 * b.1 1 1 * minor01 g 0 2 * (b.1 0 0 * b.1 1 1 * minor01 g 1 5)) /
        (b.1 0 0 * b.1 1 1 * minor01 g 0 1) ^ 2 =
        ((b.1 0 0 * b.1 1 1) ^ 2 * (minor01 g 0 7 * minor01 g 0 1 + minor01 g 0 2 * minor01 g 1 5)) /
        ((b.1 0 0 * b.1 1 1) ^ 2 * minor01 g 0 1 ^ 2) := by ring
    rw [this, mul_div_mul_left _ _ (pow_ne_zero 2 hb01)]

lemma xCoord0_Ux (x : Fin 6 → K2) : xCoord0 (Ux x) = x := by
  have hc0 : ∀ i : Fin 8, (Ux x).1 i 0 =
      (![1, x 0, x 0 * x 1 + x 2, x 0 * x 2 + x 3, x 0 * x 2 + x 3, x 0 * x 3 + x 4,
        x 0 * x 1 * x 3 + x 0 * x 2 ^ 2 + x 2 * x 3 + x 5,
        x 0 * x 1 * x 4 + x 0 * x 5 + x 2 * x 4 + x 3 ^ 2] : Fin 8 → K2) i := fun i => by
    have := congrFun (Ux_col0 x) i; rwa [mulVec_single_one] at this
  have hc1 : ∀ i : Fin 8, (Ux x).1 i 1 =
      (![0, 1, x 1, x 2, x 2, x 3, x 1 * x 3 + x 2 ^ 2, x 1 * x 4 + x 5] : Fin 8 → K2) i := fun i => by
    have := congrFun (Ux_col1 x) i; rwa [mulVec_single_one] at this
  ext i; fin_cases i <;>
    (dsimp only [xCoord0, minor01]; simp [hc0, hc1];
     try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma delta0_Ux (x : Fin 6 → K2) : delta0 (Ux x) = 1 := by
  have hc0 : ∀ i : Fin 8, (Ux x).1 i 0 =
      (![1, x 0, x 0 * x 1 + x 2, x 0 * x 2 + x 3, x 0 * x 2 + x 3, x 0 * x 3 + x 4,
        x 0 * x 1 * x 3 + x 0 * x 2 ^ 2 + x 2 * x 3 + x 5,
        x 0 * x 1 * x 4 + x 0 * x 5 + x 2 * x 4 + x 3 ^ 2] : Fin 8 → K2) i := fun i => by
    have := congrFun (Ux_col0 x) i; rwa [mulVec_single_one] at this
  have hc1 : ∀ i : Fin 8, (Ux x).1 i 1 =
      (![0, 1, x 1, x 2, x 2, x 3, x 1 * x 3 + x 2 ^ 2, x 1 * x 4 + x 5] : Fin 8 → K2) i := fun i => by
    have := congrFun (Ux_col1 x) i; rwa [mulVec_single_one] at this
  simp [delta0, minor01, hc0, hc1]

lemma Ux_xCoord0_inv_mul_mem_B2 {g : SL K2 8} (hg : g ∈ G2) (hd : delta0 g ≠ 0) :
    (Ux (xCoord0 g))⁻¹ * g ∈ B2 := by
  obtain ⟨x, b, hb, rfl⟩ := bigCell_factor hg hd
  rw [xCoord0_mul_B2 _ hb, xCoord0_Ux, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hb

def YMat0 (p : Pair K2 8) : Mat K2 8 :=
  (Ux (xCoord0 p.1))⁻¹.1 * p.1.1 * p.2 * (p.1⁻¹).1 * (Ux (xCoord0 p.1)).1

def yCoord0 (p : Pair K2 8) : Fin 6 → K2 :=
  ![YMat0 p 1 0, YMat0 p 2 1, YMat0 p 2 0, YMat0 p 3 0, YMat0 p 5 0, YMat0 p 6 0]

lemma upperTri_mul {A B : Mat K2 8}
    (hA : ∀ i j : Fin 8, j < i → A i j = 0) (hB : ∀ i j : Fin 8, j < i → B i j = 0) :
    ∀ i j : Fin 8, j < i → (A * B) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]

lemma YMat0_lower_eq (u : SL K2 8) {x y : Pair K2 8} {c : SL K2 8}
    (hb : u⁻¹ * x.1 ∈ B2) (hc : c ∈ B2)
    (hy1 : y.1 = x.1 * c) (hZ : LieSpace B2 (y.2 - (c⁻¹).1 * x.2 * c.1)) :
    ∀ i j : Fin 8, j < i →
      (u⁻¹.1 * x.1.1 * x.2 * (x.1⁻¹).1 * u.1) i j =
      (u⁻¹.1 * y.1.1 * y.2 * (y.1⁻¹).1 * u.1) i j := by
  have hbc : u⁻¹ * y.1 ∈ B2 := by rw [hy1, ← mul_assoc]; exact B2.mul_mem hb hc
  set Z := y.2 - (c⁻¹).1 * x.2 * c.1
  have hy2 : y.2 = (c⁻¹).1 * x.2 * c.1 + Z := by
    ext i j; simp only [Z, Matrix.add_apply, Matrix.sub_apply, k2_sub]
    rw [add_comm (y.2 i j), ← add_assoc, k2_add_self, zero_add]
  have hterm1 : u⁻¹.1 * y.1.1 * ((c⁻¹).1 * x.2 * c.1) * (y.1⁻¹).1 * u.1 =
      u⁻¹.1 * x.1.1 * x.2 * (x.1⁻¹).1 * u.1 := by
    have h1 : y.1.1 * (c⁻¹).1 = x.1.1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, hy1, mul_inv_cancel_right]
    have h2 : c.1 * (y.1⁻¹).1 = (x.1⁻¹).1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, hy1, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    calc u⁻¹.1 * y.1.1 * ((c⁻¹).1 * x.2 * c.1) * (y.1⁻¹).1 * u.1
        = u⁻¹.1 * (y.1.1 * (c⁻¹).1) * x.2 * (c.1 * (y.1⁻¹).1) * u.1 := by simp [Matrix.mul_assoc]
      _ = u⁻¹.1 * x.1.1 * x.2 * (x.1⁻¹).1 * u.1 := by rw [h1, h2]
  have hterm2 : u⁻¹.1 * y.1.1 * Z * (y.1⁻¹).1 * u.1 = (u⁻¹ * y.1).1 * Z * ((u⁻¹ * y.1)⁻¹).1 := by
    have hinv : ((u⁻¹ * y.1)⁻¹).1 = (y.1⁻¹).1 * u.1 := by
      rw [_root_.mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.SpecialLinearGroup.coe_mul, hinv]; simp [Matrix.mul_assoc]
  have hYdiff : u⁻¹.1 * y.1.1 * y.2 * (y.1⁻¹).1 * u.1 =
      u⁻¹.1 * x.1.1 * x.2 * (x.1⁻¹).1 * u.1 + (u⁻¹ * y.1).1 * Z * ((u⁻¹ * y.1)⁻¹).1 := by
    rw [hy2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hterm1, hterm2]
  have hZup : ∀ i j : Fin 8, j < i → Z i j = 0 := (lieSpace_B2_iff.mp hZ).2
  have hconj_up : ∀ i j : Fin 8, j < i → ((u⁻¹ * y.1).1 * Z * ((u⁻¹ * y.1)⁻¹).1) i j = 0 :=
    upperTri_mul (upperTri_mul hbc.2 hZup) (B2.inv_mem hbc).2
  intro i j hij
  rw [hYdiff, Matrix.add_apply, hconj_up i j hij, add_zero]

lemma sl_mat_inv_eq (b : SL K2 8) : (b : Mat K2 8)⁻¹ = (b⁻¹).1 :=
  Matrix.inv_eq_left_inv (by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl)

lemma YMat0_eq_of_xCoord0_eq {x y : Pair K2 8} (h : xCoord0 y.1 = xCoord0 x.1) :
    YMat0 y = (Ux (xCoord0 x.1))⁻¹.1 * y.1.1 * y.2 * (y.1⁻¹).1 * (Ux (xCoord0 x.1)).1 := by
  dsimp only [YMat0]; rw [h]

lemma yCoord0_sameTangent {x y : Pair K2 8} (hx : x ∈ U0) (hxy : SameTangent B2 x y) :
    yCoord0 x = yCoord0 y := by
  rcases hxy with ⟨c, hc, hy1, hZ⟩
  rw [sl_mat_inv_eq] at hZ
  have hxc : xCoord0 y.1 = xCoord0 x.1 := by rw [hy1, xCoord0_mul_B2 x.1 hc]
  have hd : delta0 x.1 ≠ 0 := by rw [← atPair_delta0Poly]; exact hx.2.2
  have hlow := YMat0_lower_eq (Ux (xCoord0 x.1)) (Ux_xCoord0_inv_mul_mem_B2 hx.1 hd) hc hy1 hZ
  have hY : ∀ i j : Fin 8, j < i → YMat0 x i j = YMat0 y i j := fun i j hij => by
    have hYx : YMat0 x = (Ux (xCoord0 x.1))⁻¹.1 * x.1.1 * x.2 * (x.1⁻¹).1 * (Ux (xCoord0 x.1)).1 := rfl
    rw [hYx, YMat0_eq_of_xCoord0_eq hxc]
    exact hlow i j hij
  ext i; fin_cases i
  · change YMat0 x 1 0 = YMat0 y 1 0; exact hY 1 0 (by decide)
  · change YMat0 x 2 1 = YMat0 y 2 1; exact hY 2 1 (by decide)
  · change YMat0 x 2 0 = YMat0 y 2 0; exact hY 2 0 (by decide)
  · change YMat0 x 3 0 = YMat0 y 3 0; exact hY 3 0 (by decide)
  · change YMat0 x 5 0 = YMat0 y 5 0; exact hY 5 0 (by decide)
  · change YMat0 x 6 0 = YMat0 y 6 0; exact hY 6 0 (by decide)

-- Rational function helper on U0: denominator = power of delta0Poly
def HasDeltaDenom (f : Pair K2 8 → K2) : Prop :=
  ∃ (d : ℕ) (a : CoordPoly K2 8), ∀ p ∈ U0, f p * (atPair delta0Poly p) ^ d = atPair a p

lemma hasDeltaDenom_const (c : K2) : HasDeltaDenom (fun _ => c) :=
  ⟨0, C c, fun _ _ => by simp [atPair]⟩

lemma hasDeltaDenom_add {f g : Pair K2 8 → K2} (hf : HasDeltaDenom f) (hg : HasDeltaDenom g) :
    HasDeltaDenom (fun p => f p + g p) := by
  obtain ⟨d₁, a₁, h₁⟩ := hf; obtain ⟨d₂, a₂, h₂⟩ := hg
  refine ⟨d₁ + d₂, a₁ * delta0Poly ^ d₂ + a₂ * delta0Poly ^ d₁, fun p hp => ?_⟩
  simp only [atPair, map_add, map_mul, map_pow]
  calc (f p + g p) * (atPair delta0Poly p) ^ (d₁ + d₂)
      = (f p * (atPair delta0Poly p) ^ d₁) * (atPair delta0Poly p) ^ d₂ +
        (g p * (atPair delta0Poly p) ^ d₂) * (atPair delta0Poly p) ^ d₁ := by rw [pow_add]; ring
    _ = atPair a₁ p * (atPair delta0Poly p) ^ d₂ + atPair a₂ p * (atPair delta0Poly p) ^ d₁ := by
        rw [h₁ p hp, h₂ p hp]

lemma hasDeltaDenom_mul {f g : Pair K2 8 → K2} (hf : HasDeltaDenom f) (hg : HasDeltaDenom g) :
    HasDeltaDenom (fun p => f p * g p) := by
  obtain ⟨d₁, a₁, h₁⟩ := hf; obtain ⟨d₂, a₂, h₂⟩ := hg
  refine ⟨d₁ + d₂, a₁ * a₂, fun p hp => ?_⟩
  simp only [atPair, map_mul]
  calc (f p * g p) * (atPair delta0Poly p) ^ (d₁ + d₂)
      = (f p * (atPair delta0Poly p) ^ d₁) * (g p * (atPair delta0Poly p) ^ d₂) := by rw [pow_add]; ring
    _ = atPair a₁ p * atPair a₂ p := by rw [h₁ p hp, h₂ p hp]

lemma hasDeltaDenom_sum {ι : Type*} (s : Finset ι) (f : ι → Pair K2 8 → K2)
    (hf : ∀ k ∈ s, HasDeltaDenom (f k)) : HasDeltaDenom (fun p => ∑ k ∈ s, f k p) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDeltaDenom_const 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact hasDeltaDenom_add (hf a (Finset.mem_cons_self a s))
      (ih fun k hk => hf k (Finset.mem_cons.mpr (Or.inr hk)))

lemma hasDeltaDenom_matMul {A B : Pair K2 8 → Mat K2 8}
    (hA : ∀ i j, HasDeltaDenom (fun p => A p i j))
    (hB : ∀ i j, HasDeltaDenom (fun p => B p i j)) (i j : Fin 8) :
    HasDeltaDenom (fun p => (A p * B p) i j) := by
  simp only [Matrix.mul_apply]
  exact hasDeltaDenom_sum Finset.univ _ fun k _ => hasDeltaDenom_mul (hA i k) (hB k j)

lemma hasDeltaDenom_xCoord0 (k : Fin 6) : HasDeltaDenom (fun p => xCoord0 p.1 k) := by
  have hm : ∀ i j : Fin 8, ∀ p : Pair K2 8, minor01 p.1 i j = atPair (minorPoly i j) p := fun i j p => by
    simp [atPair, minorPoly, minor01, entries]
  have hd : ∀ p ∈ U0, p.1.1 0 0 ≠ 0 ∧ minor01 p.1 0 1 ≠ 0 := fun p hp => by
    have h0 : delta0 p.1 ≠ 0 := by simpa [atPair_delta0Poly] using hp.2.2
    exact ⟨left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩
  fin_cases k
  · refine ⟨1, MvPolynomial.X (Sum.inl (1, 0)) * minorPoly 0 1, fun p hp => ?_⟩
    dsimp only [xCoord0]
    rw [pow_one, atPair_delta0Poly, delta0, atPair, map_mul, eval_X, Sum.elim_inl]
    change (p.1.1 1 0 / p.1.1 0 0) * (p.1.1 0 0 * minor01 p.1 0 1) = p.1.1 1 0 * atPair (minorPoly 0 1) p
    rw [← hm]; field_simp [(hd p hp).1]
  · refine ⟨1, MvPolynomial.X (Sum.inl (0, 0)) * minorPoly 0 2, fun p hp => ?_⟩
    dsimp only [xCoord0]
    rw [pow_one, atPair_delta0Poly, delta0, atPair, map_mul, eval_X, Sum.elim_inl]
    change (minor01 p.1 0 2 / minor01 p.1 0 1) * (p.1.1 0 0 * minor01 p.1 0 1) = p.1.1 0 0 * atPair (minorPoly 0 2) p
    rw [← hm]; field_simp [(hd p hp).2]
  · refine ⟨1, MvPolynomial.X (Sum.inl (0, 0)) * minorPoly 0 3, fun p hp => ?_⟩
    dsimp only [xCoord0]
    rw [pow_one, atPair_delta0Poly, delta0, atPair, map_mul, eval_X, Sum.elim_inl]
    change (minor01 p.1 0 3 / minor01 p.1 0 1) * (p.1.1 0 0 * minor01 p.1 0 1) = p.1.1 0 0 * atPair (minorPoly 0 3) p
    rw [← hm]; field_simp [(hd p hp).2]
  · refine ⟨1, MvPolynomial.X (Sum.inl (0, 0)) * minorPoly 0 5, fun p hp => ?_⟩
    dsimp only [xCoord0]
    rw [pow_one, atPair_delta0Poly, delta0, atPair, map_mul, eval_X, Sum.elim_inl]
    change (minor01 p.1 0 5 / minor01 p.1 0 1) * (p.1.1 0 0 * minor01 p.1 0 1) = p.1.1 0 0 * atPair (minorPoly 0 5) p
    rw [← hm]; field_simp [(hd p hp).2]
  · refine ⟨1, MvPolynomial.X (Sum.inl (0, 0)) * minorPoly 1 5, fun p hp => ?_⟩
    dsimp only [xCoord0]
    rw [pow_one, atPair_delta0Poly, delta0, atPair, map_mul, eval_X, Sum.elim_inl]
    change (minor01 p.1 1 5 / minor01 p.1 0 1) * (p.1.1 0 0 * minor01 p.1 0 1) = p.1.1 0 0 * atPair (minorPoly 1 5) p
    rw [← hm]; field_simp [(hd p hp).2]
  · refine ⟨2, MvPolynomial.X (Sum.inl (0, 0)) ^ 2 * (minorPoly 0 7 * minorPoly 0 1 + minorPoly 0 2 * minorPoly 1 5),
      fun p hp => ?_⟩
    dsimp only [xCoord0]
    rw [atPair_delta0Poly, delta0, atPair, map_mul, map_add, map_mul, map_mul, map_pow, eval_X, Sum.elim_inl]
    change ((minor01 p.1 0 7 * minor01 p.1 0 1 + minor01 p.1 0 2 * minor01 p.1 1 5) / minor01 p.1 0 1 ^ 2) *
        (p.1.1 0 0 * minor01 p.1 0 1) ^ 2 =
      p.1.1 0 0 ^ 2 * (atPair (minorPoly 0 7) p * atPair (minorPoly 0 1) p +
        atPair (minorPoly 0 2) p * atPair (minorPoly 1 5) p)
    rw [← hm, ← hm, ← hm, ← hm]; field_simp [(hd p hp).2]

lemma hasDeltaDenom_g_entry (i j : Fin 8) : HasDeltaDenom (fun p => p.1.1 i j) :=
  ⟨0, MvPolynomial.X (Sum.inl (i, j)), fun _ _ => by simp [atPair, entries]⟩

lemma hasDeltaDenom_X_entry (i j : Fin 8) : HasDeltaDenom (fun p => p.2 i j) :=
  ⟨0, MvPolynomial.X (Sum.inr (i, j)), fun _ _ => by simp [atPair]⟩

lemma hasDeltaDenom_ginv_entry (i j : Fin 8) : HasDeltaDenom (fun p => (p.1⁻¹).1 i j) := by
  have hadj : ∀ p : Pair K2 8, (p.1⁻¹).1 i j =
      ∑ σ : Equiv.Perm (Fin 8), (Equiv.Perm.sign σ : K2) *
        ∏ k : Fin 8, (p.1.1.updateRow j (Pi.single i 1)) (σ k) k := fun p => by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hadj]
  refine hasDeltaDenom_sum Finset.univ _ fun σ _ => hasDeltaDenom_mul (hasDeltaDenom_const _) ?_
  have hprod : ∀ (s : Finset (Fin 8)) (F : Fin 8 → Pair K2 8 → K2),
      (∀ k ∈ s, HasDeltaDenom (F k)) → HasDeltaDenom (fun p => ∏ k ∈ s, F k p) := by
    intro s F hF
    induction s using Finset.cons_induction with
    | empty => simpa using hasDeltaDenom_const 1
    | cons a s ha ih =>
      simp only [Finset.prod_cons]
      exact hasDeltaDenom_mul (hF a (Finset.mem_cons_self a s))
        (ih fun k hk => hF k (Finset.mem_cons.mpr (Or.inr hk)))
  refine hprod Finset.univ _ fun k _ => ?_
  by_cases hσ : σ k = j
  · simp only [hσ, Matrix.updateRow_self]; exact hasDeltaDenom_const _
  · simp only [Matrix.updateRow_ne hσ]; exact hasDeltaDenom_g_entry (σ k) k

lemma hasDeltaDenom_expF1 {f : Pair K2 8 → K2} (hf : HasDeltaDenom f) (i j : Fin 8) :
    HasDeltaDenom (fun p => (expF1 (f p)).1 i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [expF1, matExpF1, matExpE1, Matrix.transpose_apply, Matrix.of_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
      show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
      show (7 : Fin 8).1 = 7 from rfl, decide_eq_true_eq, decide_eq_false_iff_not,
      ite_true, ite_false] <;>
    first | exact hasDeltaDenom_const _ | exact hf | exact (by simpa [sq] using hasDeltaDenom_mul hf hf)

lemma hasDeltaDenom_expF2 {f : Pair K2 8 → K2} (hf : HasDeltaDenom f) (i j : Fin 8) :
    HasDeltaDenom (fun p => (expF2 (f p)).1 i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [expF2, matExpF2, matExpE2, Matrix.transpose_apply, Matrix.of_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 from rfl, show (4 : Fin 8).1 = 4 from rfl,
      show (5 : Fin 8).1 = 5 from rfl, show (6 : Fin 8).1 = 6 from rfl,
      show (7 : Fin 8).1 = 7 from rfl, decide_eq_true_eq, decide_eq_false_iff_not,
      ite_true, ite_false] <;>
    first | exact hasDeltaDenom_const _ | exact hf

lemma hasDeltaDenom_expF3 {f : Pair K2 8 → K2} (hf : HasDeltaDenom f) (i j : Fin 8) :
    HasDeltaDenom (fun p => (expF3 (f p)).1 i j) := by
  have : ∀ p, (expF3 (f p)).1 i j = (expF1 (f p)).1 (permS2 i) (permS2 j) := fun p => s2_conj_apply _ i j
  simp_rw [this]; exact hasDeltaDenom_expF1 hf _ _

lemma hasDeltaDenom_expF4 {f : Pair K2 8 → K2} (hf : HasDeltaDenom f) (i j : Fin 8) :
    HasDeltaDenom (fun p => (expF4 (f p)).1 i j) := by
  have : ∀ p, (expF4 (f p)).1 i j = (expF3 (f p)).1 (permS1 i) (permS1 j) := fun p => s1_conj_apply _ i j
  simp_rw [this]; exact hasDeltaDenom_expF3 hf _ _

lemma hasDeltaDenom_expF5 {f : Pair K2 8 → K2} (hf : HasDeltaDenom f) (i j : Fin 8) :
    HasDeltaDenom (fun p => (expF5 (f p)).1 i j) := by
  have : ∀ p, (expF5 (f p)).1 i j = (expF2 (f p)).1 (permS1 i) (permS1 j) := fun p => s1_conj_apply _ i j
  simp_rw [this]; exact hasDeltaDenom_expF2 hf _ _

lemma hasDeltaDenom_expF6 {f : Pair K2 8 → K2} (hf : HasDeltaDenom f) (i j : Fin 8) :
    HasDeltaDenom (fun p => (expF6 (f p)).1 i j) := by
  have : ∀ p, (expF6 (f p)).1 i j = (expF5 (f p)).1 (permS2 i) (permS2 j) := fun p => s2_conj_apply _ i j
  simp_rw [this]; exact hasDeltaDenom_expF5 hf _ _

lemma hasDeltaDenom_Ux (i j : Fin 8) : HasDeltaDenom (fun p => (Ux (xCoord0 p.1)).1 i j) := by
  unfold Ux
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  exact hasDeltaDenom_matMul (hasDeltaDenom_matMul (hasDeltaDenom_matMul (hasDeltaDenom_matMul
    (hasDeltaDenom_matMul (hasDeltaDenom_expF6 (hasDeltaDenom_xCoord0 5))
      (hasDeltaDenom_expF5 (hasDeltaDenom_xCoord0 4)))
    (hasDeltaDenom_expF4 (hasDeltaDenom_xCoord0 3)))
    (hasDeltaDenom_expF3 (hasDeltaDenom_xCoord0 2)))
    (hasDeltaDenom_expF2 (hasDeltaDenom_xCoord0 1)))
    (hasDeltaDenom_expF1 (hasDeltaDenom_xCoord0 0)) i j

lemma hasDeltaDenom_Ux_inv (i j : Fin 8) : HasDeltaDenom (fun p => (Ux (xCoord0 p.1))⁻¹.1 i j) := by
  simp_rw [Ux_inv_eq]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  exact hasDeltaDenom_matMul (hasDeltaDenom_matMul (hasDeltaDenom_matMul (hasDeltaDenom_matMul
    (hasDeltaDenom_matMul (hasDeltaDenom_expF1 (hasDeltaDenom_xCoord0 0))
      (hasDeltaDenom_expF2 (hasDeltaDenom_xCoord0 1)))
    (hasDeltaDenom_expF3 (hasDeltaDenom_xCoord0 2)))
    (hasDeltaDenom_expF4 (hasDeltaDenom_xCoord0 3)))
    (hasDeltaDenom_expF5 (hasDeltaDenom_xCoord0 4)))
    (hasDeltaDenom_expF6 (hasDeltaDenom_xCoord0 5)) i j

lemma hasDeltaDenom_YMat0 (i j : Fin 8) : HasDeltaDenom (fun p => YMat0 p i j) :=
  hasDeltaDenom_matMul (hasDeltaDenom_matMul (hasDeltaDenom_matMul (hasDeltaDenom_matMul
    hasDeltaDenom_Ux_inv hasDeltaDenom_g_entry) hasDeltaDenom_X_entry) hasDeltaDenom_ginv_entry)
    hasDeltaDenom_Ux i j

lemma sectionOn_U0_of_hasDeltaDenom {f : Pair K2 8 → K2}
    (hinv : ∀ x y : U0, SameTangent B2 x.1 y.1 → f x.1 = f y.1) (hd : HasDeltaDenom f) :
    SectionOn B2 U0 (fun x => f x.1) := by
  obtain ⟨d, a, ha⟩ := hd
  refine ⟨hinv, fun x => ⟨a, delta0Poly ^ d, ?_, fun y _ => ?_⟩⟩
  · rw [atPair, map_pow]; exact pow_ne_zero d x.2.2.2
  · rw [atPair, map_pow]; exact ha y.1 y.2

def coord0 (i : Fin 12) (p : U0) : K2 :=
  if h : i.1 < 6 then xCoord0 p.1.1 ⟨i.1, h⟩ else yCoord0 p.1 ⟨i.1 - 6, by omega⟩

lemma sectionOn_coord0 (i : Fin 12) : SectionOn B2 U0 (coord0 i) := by
  by_cases h : i.1 < 6
  · have heq : coord0 i = fun p => xCoord0 p.1.1 ⟨i.1, h⟩ := by ext p; simp [coord0, h]
    rw [heq]
    exact sectionOn_U0_of_hasDeltaDenom
      (fun x y ⟨b, hb, hy1, _⟩ => by rw [hy1, xCoord0_mul_B2 x.1.1 hb])
      (hasDeltaDenom_xCoord0 ⟨i.1, h⟩)
  · have heq : coord0 i = fun p => yCoord0 p.1 ⟨i.1 - 6, by omega⟩ := by ext p; simp [coord0, h]
    rw [heq]
    refine sectionOn_U0_of_hasDeltaDenom (f := fun p => yCoord0 p ⟨i.1 - 6, by omega⟩)
      (fun x y hxy => by rw [yCoord0_sameTangent x.2 hxy]) ?_
    have hk : ∀ k : Fin 6, HasDeltaDenom (fun p => yCoord0 p k) := fun k => by
      fin_cases k <;> exact hasDeltaDenom_YMat0 _ _
    exact hk ⟨i.1 - 6, by omega⟩

-- Left shift of SectionOn by s1 and s2!
lemma sectionOn_shift_s1 {f : U0 → K2} (hf : SectionOn B2 U0 f) :
    SectionOn B2 U1 (fun p => f ⟨(s1 * p.1.1, p.1.2),
      G2.mul_mem s1_mem_G2 p.2.1, p.2.2.1, by rw [atPair_delta0Poly, ← atPair_delta1Poly]; exact p.2.2.2⟩) := by
  refine ⟨fun x y ⟨b, hb, hy1, hZ⟩ => hf.1 _ _ ⟨b, hb, by simp [hy1, mul_assoc], hZ⟩, fun x => ?_⟩
  let shift : CoordPoly K2 8 →ₐ[K2] CoordPoly K2 8 :=
    aeval (Sum.elim (fun ij => MvPolynomial.X (Sum.inl (permS1 ij.1, ij.2))) (fun ij => MvPolynomial.X (Sum.inr ij)))
  have hshift : ∀ (h : CoordPoly K2 8) (p : Pair K2 8), atPair (shift h) p = atPair h (s1 * p.1, p.2) := by
    intro h p
    have hs : ∀ i j : Fin 8, (s1 * p.1).1 i j = p.1.1 (permS1 i) j := fun i j => by
      have hm := congrFun (mulVec_s1 (p.1.1.mulVec (Pi.single j 1))) i
      rw [Matrix.mulVec_mulVec] at hm; simpa [mulVec_single_one] using hm
    induction h using MvPolynomial.induction_on with
    | C c => simp [shift, atPair]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]; simp only [atPair, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂
    | mul_X p₁ s ih =>
      rw [map_mul]; simp only [atPair, map_mul]
      refine congrArg₂ (· * ·) ih ?_
      cases s with
      | inl ij => simp [shift, entries, hs]
      | inr ij => simp [shift]
  obtain ⟨a, b, hbx, hab⟩ := hf.2 ⟨(s1 * x.1.1, x.1.2), G2.mul_mem s1_mem_G2 x.2.1, x.2.2.1,
    by rw [atPair_delta0Poly, ← atPair_delta1Poly]; exact x.2.2.2⟩
  refine ⟨shift a, shift b, by rwa [hshift], fun y hby => ?_⟩
  rw [hshift, hshift]
  exact hab _ (by rwa [← hshift])

lemma sectionOn_shift_s2 {f : U0 → K2} (hf : SectionOn B2 U0 f) :
    SectionOn B2 U2 (fun p => f ⟨(s2 * p.1.1, p.1.2),
      G2.mul_mem s2_mem_G2 p.2.1, p.2.2.1, by rw [atPair_delta0Poly, ← atPair_delta2Poly]; exact p.2.2.2⟩) := by
  refine ⟨fun x y ⟨b, hb, hy1, hZ⟩ => hf.1 _ _ ⟨b, hb, by simp [hy1, mul_assoc], hZ⟩, fun x => ?_⟩
  let shift : CoordPoly K2 8 →ₐ[K2] CoordPoly K2 8 :=
    aeval (Sum.elim (fun ij => MvPolynomial.X (Sum.inl (permS2 ij.1, ij.2))) (fun ij => MvPolynomial.X (Sum.inr ij)))
  have hshift : ∀ (h : CoordPoly K2 8) (p : Pair K2 8), atPair (shift h) p = atPair h (s2 * p.1, p.2) := by
    intro h p
    have hs : ∀ i j : Fin 8, (s2 * p.1).1 i j = p.1.1 (permS2 i) j := fun i j => by
      have hm := congrFun (mulVec_s2 (p.1.1.mulVec (Pi.single j 1))) i
      rw [Matrix.mulVec_mulVec] at hm; simpa [mulVec_single_one] using hm
    induction h using MvPolynomial.induction_on with
    | C c => simp [shift, atPair]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]; simp only [atPair, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂
    | mul_X p₁ s ih =>
      rw [map_mul]; simp only [atPair, map_mul]
      refine congrArg₂ (· * ·) ih ?_
      cases s with
      | inl ij => simp [shift, entries, hs]
      | inr ij => simp [shift]
  obtain ⟨a, b, hbx, hab⟩ := hf.2 ⟨(s2 * x.1.1, x.1.2), G2.mul_mem s2_mem_G2 x.2.1, x.2.2.1,
    by rw [atPair_delta0Poly, ← atPair_delta2Poly]; exact x.2.2.2⟩
  refine ⟨shift a, shift b, by rwa [hshift], fun y hby => ?_⟩
  rw [hshift, hshift]
  exact hab _ (by rwa [← hshift])

-- The three chart parameterizations Φ0, Φ1, Φ2!
def Φ0 (q : Fin 12 → K2) : Pair K2 8 :=
  (Ux (fun i => q ⟨i.1, by omega⟩), sumF (fun i => q ⟨i.1 + 6, by omega⟩))

def Φ1 (q : Fin 12 → K2) : Pair K2 8 :=
  (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF2 (q 1) * s1 * expF1 (q 0),
   sumF (fun i => q ⟨i.1 + 6, by omega⟩))

def Φ2 (q : Fin 12 → K2) : Pair K2 8 :=
  (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF1 (q 0) * s2 * expF2 (q 1),
   sumF (fun i => q ⟨i.1 + 6, by omega⟩))

lemma s1_mul_Phi1 (q : Fin 12 → K2) :
    s1 * (Φ1 q).1 = Ux ![q 0, q 4, q 3, q 2, q 1, q 1 * q 4 + q 2 * q 3 + q 5] := by
  have hs1 : ∀ a b : SL K2 8, s1 * (a * b) * s1 = (s1 * a * s1) * (s1 * b * s1) := fun a b => by
    simp only [mul_assoc]; rw [← mul_assoc s1 s1, s1_sq, one_mul]
  have hF6 : s1 * expF6 (q 5) * s1 = expF6 (q 5) := by
    rw [← w0_conj_expE6]
    calc s1 * (w0 * expE6 (q 5) * w0) * s1
        = w0 * (s1 * expE6 (q 5) * s1) * w0 := by
            simp only [mul_assoc]; rw [← w0_comm_s1]; simp only [← mul_assoc, w0_comm_s1]
      _ = w0 * expE6 (q 5) * w0 := by rw [s1_conj_expE6]
  have hF5 : s1 * expF5 (q 4) * s1 = expF2 (q 4) := by
    unfold expF5; simp only [mul_assoc, ← mul_assoc s1 s1, s1_sq, one_mul, mul_one]
  have hF4 : s1 * expF4 (q 3) * s1 = expF3 (q 3) := by
    unfold expF4; simp only [mul_assoc, ← mul_assoc s1 s1, s1_sq, one_mul, mul_one]
  have hF3 : s1 * expF3 (q 2) * s1 = expF4 (q 2) := rfl
  have hF2 : s1 * expF2 (q 1) * s1 = expF5 (q 1) := rfl
  have h1 : s1 * (Φ1 q).1 = expF6 (q 5) * expF2 (q 4) * expF3 (q 3) * expF4 (q 2) * expF5 (q 1) * expF1 (q 0) := by
    dsimp [Φ1]
    calc s1 * (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF2 (q 1) * s1 * expF1 (q 0))
        = (s1 * (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF2 (q 1)) * s1) * expF1 (q 0) := by
            simp [mul_assoc]
      _ = _ := by rw [hs1, hs1, hs1, hs1, hF6, hF5, hF4, hF3, hF2]
  rw [h1]
  have h25 : expF2 (q 4) * expF5 (q 1) = expF6 (q 1 * q 4) * expF5 (q 1) * expF2 (q 4) := by
    have := expF5_mul_2 (q 1) (q 4)
    calc expF2 (q 4) * expF5 (q 1)
        = expF6 (q 1 * q 4) * (expF6 (q 1 * q 4) * expF2 (q 4) * expF5 (q 1)) := by
            simp only [← mul_assoc, expF6_sq, one_mul]
      _ = expF6 (q 1 * q 4) * (expF5 (q 1) * expF2 (q 4)) := by rw [← this]
      _ = _ := by simp [mul_assoc]
  have h34 : expF3 (q 3) * expF4 (q 2) = expF6 (q 2 * q 3) * expF4 (q 2) * expF3 (q 3) := by
    have := expF4_mul_3 (q 2) (q 3)
    calc expF3 (q 3) * expF4 (q 2)
        = expF6 (q 2 * q 3) * (expF6 (q 2 * q 3) * expF3 (q 3) * expF4 (q 2)) := by
            simp only [← mul_assoc, expF6_sq, one_mul]
      _ = expF6 (q 2 * q 3) * (expF4 (q 2) * expF3 (q 3)) := by rw [← this]
      _ = _ := by simp [mul_assoc]
  have h25_lc : ∀ c : SL K2 8, expF2 (q 4) * (expF5 (q 1) * c) =
      expF6 (q 1 * q 4) * (expF5 (q 1) * (expF2 (q 4) * c)) := fun c => by
    rw [← mul_assoc, h25]; simp [mul_assoc]
  have h34_lc : ∀ c : SL K2 8, expF3 (q 3) * (expF4 (q 2) * c) =
      expF6 (q 2 * q 3) * (expF4 (q 2) * (expF3 (q 3) * c)) := fun c => by
    rw [← mul_assoc, h34]; simp [mul_assoc]
  unfold Ux
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_assoc,
    expF5_lc_3, expF5_lc_4, h25_lc, h34_lc, expF6_lc_2, expF6_lc_3, expF6_lc_4, expF6_lc_5, expF6_mul_lc,
    expF4_lc_2, expF3_lc_2]
  rw [show q 5 + q 2 * q 3 + q 1 * q 4 = q 1 * q 4 + q 2 * q 3 + q 5 by ring]

lemma s2_mul_Phi2 (q : Fin 12 → K2) :
    s2 * (Φ2 q).1 = Ux ![q 2, q 1, q 1 * q 2 + q 0, q 1 * q 2 ^ 2 + q 3,
      q 1 * q 2 ^ 3 + q 0 * q 2 ^ 2 + q 5,
      q 1 ^ 2 * q 2 ^ 3 + q 1 * q 0 * q 2 ^ 2 + q 0 ^ 2 * q 2 + q 4] := by
  have hs2 : ∀ a b : SL K2 8, s2 * (a * b) * s2 = (s2 * a * s2) * (s2 * b * s2) := fun a b => by
    simp only [mul_assoc]; rw [← mul_assoc s2 s2, s2_sq, one_mul]
  have hF6 : s2 * expF6 (q 5) * s2 = expF5 (q 5) := by
    unfold expF6; simp only [mul_assoc, ← mul_assoc s2 s2, s2_sq, one_mul, mul_one]
  have hF5 : s2 * expF5 (q 4) * s2 = expF6 (q 4) := rfl
  have hF4 : s2 * expF4 (q 3) * s2 = expF4 (q 3) := by
    rw [← w0_conj_expE4]
    calc s2 * (w0 * expE4 (q 3) * w0) * s2
        = w0 * (s2 * expE4 (q 3) * s2) * w0 := by
            simp only [mul_assoc]; rw [← w0_comm_s2]; simp only [← mul_assoc, w0_comm_s2]
      _ = w0 * expE4 (q 3) * w0 := by rw [s2_conj_expE4]
  have hF3 : s2 * expF3 (q 2) * s2 = expF1 (q 2) := by
    unfold expF3; simp only [mul_assoc, ← mul_assoc s2 s2, s2_sq, one_mul, mul_one]
  have hF1 : s2 * expF1 (q 0) * s2 = expF3 (q 0) := rfl
  have h1 : s2 * (Φ2 q).1 = expF5 (q 5) * expF6 (q 4) * expF4 (q 3) * expF1 (q 2) * expF3 (q 0) * expF2 (q 1) := by
    dsimp [Φ2]
    calc s2 * (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF1 (q 0) * s2 * expF2 (q 1))
        = (s2 * (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF1 (q 0)) * s2) * expF2 (q 1) := by
            simp [mul_assoc]
      _ = _ := by rw [hs2, hs2, hs2, hs2, hF6, hF5, hF4, hF3, hF1]
  rw [h1]
  have h13_lc : ∀ c : SL K2 8, expF1 (q 2) * (expF3 (q 0) * c) =
      expF6 (q 2 * q 0 ^ 2) * (expF5 (q 2 ^ 2 * q 0) * (expF3 (q 0) * (expF1 (q 2) * c))) := fun c => by
    rw [← mul_assoc, expF1_mul_3]; simp [mul_assoc]
  have h2 : expF5 (q 5) * expF6 (q 4) * expF4 (q 3) * expF1 (q 2) * expF3 (q 0) * expF2 (q 1) =
      Uz ![q 2, q 1, q 0, q 3, q 5 + q 2 ^ 2 * q 0, q 4 + q 2 * q 0 ^ 2] := by
    unfold Uz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_assoc,
      h13_lc, expF6_lc_4, expF6_lc_5, expF6_mul_lc, expF5_lc_4, expF5_mul_lc]
  rw [h2, Uz_eq_Ux]
  unfold Ux
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show q 2 ^ 3 * q 1 ^ 2 + q 2 ^ 2 * q 1 * q 0 + (q 4 + q 2 * q 0 ^ 2) =
        q 1 ^ 2 * q 2 ^ 3 + q 1 * q 0 * q 2 ^ 2 + q 0 ^ 2 * q 2 + q 4 by ring,
    show q 2 ^ 3 * q 1 + (q 5 + q 2 ^ 2 * q 0) = q 1 * q 2 ^ 3 + q 0 * q 2 ^ 2 + q 5 by ring,
    show q 2 ^ 2 * q 1 + q 3 = q 1 * q 2 ^ 2 + q 3 by ring,
    show q 2 * q 1 + q 0 = q 1 * q 2 + q 0 by ring]

lemma Phi0_mem_U0 (q : Fin 12 → K2) : Φ0 q ∈ U0 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Φ0]; exact Ux_mem_G2 _
  · dsimp only [Φ0]; exact lieSpace_G2_sumF (fun i => q ⟨i.1 + 6, by omega⟩)
  · rw [atPair_delta0Poly]; dsimp only [Φ0]; rw [delta0_Ux]; exact one_ne_zero

lemma Phi1_mem_U1 (q : Fin 12 → K2) : Φ1 q ∈ U1 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Φ1]
    exact G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem
      (expF6_mem_G2 _) (expF5_mem_G2 _)) (expF4_mem_G2 _)) (expF3_mem_G2 _))
      (expF2_mem_G2 _)) s1_mem_G2) (expF1_mem_G2 _)
  · dsimp only [Φ1]; exact lieSpace_G2_sumF (fun i => q ⟨i.1 + 6, by omega⟩)
  · rw [atPair_delta1Poly, s1_mul_Phi1, delta0_Ux]; exact one_ne_zero

lemma Phi2_mem_U2 (q : Fin 12 → K2) : Φ2 q ∈ U2 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Φ2]
    exact G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem (G2.mul_mem
      (expF6_mem_G2 _) (expF5_mem_G2 _)) (expF4_mem_G2 _)) (expF3_mem_G2 _))
      (expF1_mem_G2 _)) s2_mem_G2) (expF2_mem_G2 _)
  · dsimp only [Φ2]; exact lieSpace_G2_sumF (fun i => q ⟨i.1 + 6, by omega⟩)
  · rw [atPair_delta2Poly, s2_mul_Phi2, delta0_Ux]; exact one_ne_zero

lemma YMat0_Phi0 (u : SL K2 8) (y : Fin 6 → K2) (hux : Ux (xCoord0 u) = u) :
    YMat0 (u, sumF y) = sumF y := by
  unfold YMat0; dsimp only; rw [hux]
  have h1 : u⁻¹.1 * u.1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]

lemma coord0_Phi0 (q : Fin 12 → K2) (i : Fin 12) : coord0 i ⟨Φ0 q, Phi0_mem_U0 q⟩ = q i := by
  have hY : YMat0 (Ux (fun j => q ⟨j.1, by omega⟩), sumF (fun j => q ⟨j.1 + 6, by omega⟩)) =
      sumF (fun j => q ⟨j.1 + 6, by omega⟩) :=
    YMat0_Phi0 _ _ (by rw [xCoord0_Ux])
  have hs := sumF_lower_entries (fun j => q ⟨j.1 + 6, by omega⟩)
  fin_cases i <;>
    simp [coord0, Φ0, xCoord0_Ux, yCoord0, hY, hs]

-- Coordinates on U1 and U2 via left shift + polynomial T1_inv, T2_inv!
def shift1U (p : U1) : U0 :=
  ⟨(s1 * p.1.1, p.1.2), G2.mul_mem s1_mem_G2 p.2.1, p.2.2.1,
    by rw [atPair_delta0Poly, ← atPair_delta1Poly]; exact p.2.2.2⟩

def shift2U (p : U2) : U0 :=
  ⟨(s2 * p.1.1, p.1.2), G2.mul_mem s2_mem_G2 p.2.1, p.2.2.1,
    by rw [atPair_delta0Poly, ← atPair_delta2Poly]; exact p.2.2.2⟩

def coord1 (i : Fin 12) (p : U1) : K2 :=
  let c := fun j => coord0 j (shift1U p)
  match i.1 with
  | 0 => c 0
  | 1 => c 4
  | 2 => c 3
  | 3 => c 2
  | 4 => c 1
  | 5 => c 1 * c 4 + c 2 * c 3 + c 5
  | _ => c i

def coord2 (i : Fin 12) (p : U2) : K2 :=
  let c := fun j => coord0 j (shift2U p)
  match i.1 with
  | 0 => c 2 + c 0 * c 1
  | 1 => c 1
  | 2 => c 0
  | 3 => c 3 + c 0 ^ 2 * c 1
  | 4 => c 5 + c 0 ^ 3 * c 1 ^ 2 + c 0 ^ 2 * c 1 * c 2 + c 0 * c 2 ^ 2
  | 5 => c 4 + c 0 ^ 2 * c 2
  | _ => c i

lemma sectionOn_coord1 (i : Fin 12) : SectionOn B2 U1 (coord1 i) := by
  have hc : ∀ j : Fin 12, SectionOn B2 U1 (fun p => coord0 j (shift1U p)) := fun j =>
    sectionOn_shift_s1 (sectionOn_coord0 j)
  fin_cases i <;> dsimp [coord1]
  · exact hc 0
  · exact hc 4
  · exact hc 3
  · exact hc 2
  · exact hc 1
  · exact sectionOn_add (sectionOn_add (sectionOn_mul (hc 1) (hc 4)) (sectionOn_mul (hc 2) (hc 3))) (hc 5)
  · exact hc 6
  · exact hc 7
  · exact hc 8
  · exact hc 9
  · exact hc 10
  · exact hc 11

lemma sectionOn_coord2 (i : Fin 12) : SectionOn B2 U2 (coord2 i) := by
  have hc : ∀ j : Fin 12, SectionOn B2 U2 (fun p => coord0 j (shift2U p)) := fun j =>
    sectionOn_shift_s2 (sectionOn_coord0 j)
  have hsq : ∀ {f : U2 → K2}, SectionOn B2 U2 f → SectionOn B2 U2 (fun p => f p ^ 2) := fun hf => by
    simpa [Pi.mul_def, sq] using sectionOn_mul hf hf
  have hcb : ∀ {f : U2 → K2}, SectionOn B2 U2 f → SectionOn B2 U2 (fun p => f p ^ 3) := fun hf => by
    simpa [Pi.mul_def, pow_succ, sq] using sectionOn_mul (sectionOn_mul hf hf) hf
  fin_cases i <;> dsimp [coord2]
  · exact sectionOn_add (hc 2) (sectionOn_mul (hc 0) (hc 1))
  · exact hc 1
  · exact hc 0
  · exact sectionOn_add (hc 3) (sectionOn_mul (hsq (hc 0)) (hc 1))
  · exact sectionOn_add (sectionOn_add (sectionOn_add (hc 5)
      (sectionOn_mul (hcb (hc 0)) (hsq (hc 1))))
      (sectionOn_mul (sectionOn_mul (hsq (hc 0)) (hc 1)) (hc 2)))
      (sectionOn_mul (hc 0) (hsq (hc 2)))
  · exact sectionOn_add (hc 4) (sectionOn_mul (hsq (hc 0)) (hc 2))
  · exact hc 6
  · exact hc 7
  · exact hc 8
  · exact hc 9
  · exact hc 10
  · exact hc 11

lemma coord1_Phi1 (q : Fin 12 → K2) (i : Fin 12) : coord1 i ⟨Φ1 q, Phi1_mem_U1 q⟩ = q i := by
  let q' : Fin 12 → K2 := fun j =>
    match j.1 with
    | 0 => q 0 | 1 => q 4 | 2 => q 3 | 3 => q 2 | 4 => q 1
    | 5 => q 1 * q 4 + q 2 * q 3 + q 5 | _ => q j
  have hsh : shift1U ⟨Φ1 q, Phi1_mem_U1 q⟩ = ⟨Φ0 q', Phi0_mem_U0 q'⟩ := by
    apply Subtype.ext; apply Prod.ext
    · dsimp [shift1U, Φ0]; rw [s1_mul_Phi1]; congr 1; ext j; fin_cases j <;> rfl
    · dsimp [shift1U, Φ1, Φ0]; congr 1
  have hc : ∀ j, coord0 j (shift1U ⟨Φ1 q, Phi1_mem_U1 q⟩) = q' j := fun j => by
    rw [hsh, coord0_Phi0]
  fin_cases i <;>
    (simp [coord1, hc, q'];
     try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma coord2_Phi2 (q : Fin 12 → K2) (i : Fin 12) : coord2 i ⟨Φ2 q, Phi2_mem_U2 q⟩ = q i := by
  let q' : Fin 12 → K2 := fun j =>
    match j.1 with
    | 0 => q 2 | 1 => q 1 | 2 => q 1 * q 2 + q 0 | 3 => q 1 * q 2 ^ 2 + q 3
    | 4 => q 1 * q 2 ^ 3 + q 0 * q 2 ^ 2 + q 5
    | 5 => q 1 ^ 2 * q 2 ^ 3 + q 1 * q 0 * q 2 ^ 2 + q 0 ^ 2 * q 2 + q 4 | _ => q j
  have hsh : shift2U ⟨Φ2 q, Phi2_mem_U2 q⟩ = ⟨Φ0 q', Phi0_mem_U0 q'⟩ := by
    apply Subtype.ext; apply Prod.ext
    · dsimp [shift2U, Φ0]; rw [s2_mul_Phi2]; congr 1; ext j; fin_cases j <;> rfl
    · dsimp [shift2U, Φ2, Φ0]; congr 1
  have hc : ∀ j, coord0 j (shift2U ⟨Φ2 q, Phi2_mem_U2 q⟩) = q' j := fun j => by
    rw [hsh, coord0_Phi0]
  fin_cases i <;>
    (simp [coord2, hc, q'];
     try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

-- Polynomiality of Φ0, Φ1, Φ2 and Nullstellensatz extraction on U0, U1, U2!
lemma poly_mat_mul {A B : (Fin 12 → K2) → Mat K2 8}
    (hA : ∃ PA : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, A q ij.1 ij.2 = eval q (PA ij))
    (hB : ∃ PB : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, B q ij.1 ij.2 = eval q (PB ij)) :
    ∃ PC : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (A q * B q) ij.1 ij.2 = eval q (PC ij) := by
  obtain ⟨PA, hPA⟩ := hA; obtain ⟨PB, hPB⟩ := hB
  refine ⟨fun ij => ∑ k : Fin 8, PA (ij.1, k) * PB (k, ij.2), fun ij q => ?_⟩
  simp only [Matrix.mul_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => by rw [hPA (ij.1, k) q, hPB (k, ij.2) q]

lemma poly_expF1 (idx : Fin 12) :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (expF1 (q idx)).1 ij.1 ij.2 = eval q (P ij) := by
  refine ⟨fun ij => if ij.1 = ij.2 then 1 else match ij.2.1, ij.1.1 with
    | 0, 1 | 2, 3 | 2, 4 | 3, 5 | 4, 5 | 6, 7 => MvPolynomial.X idx
    | 2, 5 => MvPolynomial.X idx ^ 2 | _, _ => 0, fun ⟨i, j⟩ q => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [expF1, matExpF1, matExpE1]

lemma poly_expF2 (idx : Fin 12) :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (expF2 (q idx)).1 ij.1 ij.2 = eval q (P ij) := by
  refine ⟨fun ij => if ij.1 = ij.2 then 1 else match ij.2.1, ij.1.1 with
    | 1, 2 | 5, 6 => MvPolynomial.X idx | _, _ => 0, fun ⟨i, j⟩ q => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [expF2, matExpF2, matExpE2]

lemma poly_expF3 (idx : Fin 12) :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (expF3 (q idx)).1 ij.1 ij.2 = eval q (P ij) := by
  obtain ⟨P, hP⟩ := poly_expF1 idx
  exact ⟨fun ij => P (permS2 ij.1, permS2 ij.2), fun ⟨i, j⟩ q => by rw [← hP]; exact s2_conj_apply _ i j⟩

lemma poly_expF4 (idx : Fin 12) :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (expF4 (q idx)).1 ij.1 ij.2 = eval q (P ij) := by
  obtain ⟨P, hP⟩ := poly_expF3 idx
  exact ⟨fun ij => P (permS1 ij.1, permS1 ij.2), fun ⟨i, j⟩ q => by rw [← hP]; exact s1_conj_apply _ i j⟩

lemma poly_expF5 (idx : Fin 12) :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (expF5 (q idx)).1 ij.1 ij.2 = eval q (P ij) := by
  obtain ⟨P, hP⟩ := poly_expF2 idx
  exact ⟨fun ij => P (permS1 ij.1, permS1 ij.2), fun ⟨i, j⟩ q => by rw [← hP]; exact s1_conj_apply _ i j⟩

lemma poly_expF6 (idx : Fin 12) :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q, (expF6 (q idx)).1 ij.1 ij.2 = eval q (P ij) := by
  obtain ⟨P, hP⟩ := poly_expF5 idx
  exact ⟨fun ij => P (permS2 ij.1, permS2 ij.2), fun ⟨i, j⟩ q => by rw [← hP]; exact s2_conj_apply _ i j⟩

lemma poly_sumF :
    ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij q,
      (sumF (fun i => q ⟨i.1 + 6, by omega⟩)) ij.1 ij.2 = eval q (P ij) :=
  ⟨fun ij =>
    MvPolynomial.X 6 * C (matLieF1 ij.1 ij.2) + MvPolynomial.X 7 * C (matLieF2 ij.1 ij.2) +
    MvPolynomial.X 8 * C (matLieF3 ij.1 ij.2) + MvPolynomial.X 9 * C (matLieF4 ij.1 ij.2) +
    MvPolynomial.X 10 * C (matLieF5 ij.1 ij.2) + MvPolynomial.X 11 * C (matLieF6 ij.1 ij.2),
   fun ⟨i, j⟩ q => by simp [sumF]⟩

lemma extract_poly_U0 {f : U0 → K2} (hf : SectionOn B2 U0 f) :
    ∃ P : MvPolynomial (Fin 12) K2, ∀ q, f ⟨Φ0 q, Phi0_mem_U0 q⟩ = eval q P := by
  obtain ⟨Pg, hPg⟩ := poly_mat_mul (poly_mat_mul (poly_mat_mul (poly_mat_mul (poly_mat_mul
    (poly_expF6 5) (poly_expF5 4)) (poly_expF4 3)) (poly_expF3 2)) (poly_expF2 1)) (poly_expF1 0)
  obtain ⟨PX, hPX⟩ := poly_sumF
  exact extract_poly_of_sectionOn Φ0 Phi0_mem_U0 Pg PX hPg hPX hf

lemma extract_poly_U1 {f : U1 → K2} (hf : SectionOn B2 U1 f) :
    ∃ P : MvPolynomial (Fin 12) K2, ∀ q, f ⟨Φ1 q, Phi1_mem_U1 q⟩ = eval q P := by
  have hs1 : ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij (q : Fin 12 → K2), s1.1 ij.1 ij.2 = eval q (P ij) :=
    ⟨fun ij => C (s1.1 ij.1 ij.2), fun _ _ => by simp⟩
  obtain ⟨Pg, hPg⟩ := poly_mat_mul (poly_mat_mul (poly_mat_mul (poly_mat_mul (poly_mat_mul
    (poly_mat_mul (poly_expF6 5) (poly_expF5 4)) (poly_expF4 3)) (poly_expF3 2)) (poly_expF2 1))
    hs1) (poly_expF1 0)
  obtain ⟨PX, hPX⟩ := poly_sumF
  exact extract_poly_of_sectionOn Φ1 Phi1_mem_U1 Pg PX hPg hPX hf

lemma extract_poly_U2 {f : U2 → K2} (hf : SectionOn B2 U2 f) :
    ∃ P : MvPolynomial (Fin 12) K2, ∀ q, f ⟨Φ2 q, Phi2_mem_U2 q⟩ = eval q P := by
  have hs2 : ∃ P : Index 8 → MvPolynomial (Fin 12) K2, ∀ ij (q : Fin 12 → K2), s2.1 ij.1 ij.2 = eval q (P ij) :=
    ⟨fun ij => C (s2.1 ij.1 ij.2), fun _ _ => by simp⟩
  obtain ⟨Pg, hPg⟩ := poly_mat_mul (poly_mat_mul (poly_mat_mul (poly_mat_mul (poly_mat_mul
    (poly_mat_mul (poly_expF6 5) (poly_expF5 4)) (poly_expF4 3)) (poly_expF3 2)) (poly_expF1 0))
    hs2) (poly_expF2 1)
  obtain ⟨PX, hPX⟩ := poly_sumF
  exact extract_poly_of_sectionOn Φ2 Phi2_mem_U2 Pg PX hPg hPX hf

-- Overlap transition maps psi1_eval and psi2_eval and SameTangent B2 proofs!
def psi1_eval (q : Fin 12 → K2) : Fin 12 → K2 :=
  ![(q 0)⁻¹, q 1, q 2, q 3, q 4, q 5,
    q 6 / q 0 ^ 2,
    q 0 ^ 3 * q 7 + q 0 ^ 2 * q 8 + q 0 * q 9 + q 10,
    q 0 * q 8 + q 10 / q 0,
    q 9 / q 0 + q 10 / q 0 ^ 2,
    q 10 / q 0 ^ 3,
    q 11]

def psi2_eval (q : Fin 12 → K2) : Fin 12 → K2 :=
  ![q 0, (q 1)⁻¹,
    q 0 / q 1 + q 2,
    q 0 ^ 2 / q 1 + q 3,
    q 0 ^ 3 / q 1 + q 4,
    q 0 ^ 3 / q 1 ^ 2 + q 0 ^ 2 * q 2 / q 1 + q 5,
    q 1 * q 6 + q 8,
    q 7 / q 1 ^ 2,
    q 8 / q 1,
    q 9,
    q 1 * q 10 + q 11,
    q 11 / q 1]

lemma expF1_inv_mul_b1 {u : K2} (hu : u ≠ 0) :
    expF1 u⁻¹ * (expE1 u * h1 (Units.mk0 u hu)) = s1 * expF1 u := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((expF1 u⁻¹).1 * ((expE1 u).1 * (h1 (Units.mk0 u hu)).1)).mulVec x =
    (s1.1 * (expF1 u).1).mulVec x
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_h1, mulVec_expE1, mulVec_expF1, mulVec_expF1, mulVec_s1]
  ext i; fin_cases i <;>
    (simp [permS1, mul_inv_cancel_left₀ hu, mul_inv_cancel_left₀ (pow_ne_zero 2 hu)];
     try (field_simp [hu]; apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma expF2_inv_mul_b2 {u : K2} (hu : u ≠ 0) :
    expF2 u⁻¹ * (expE2 u * h2 (Units.mk0 u hu)) = s2 * expF2 u := by
  apply Subtype.ext; apply mat_eq_of_mulVec; intro x
  change ((expF2 u⁻¹).1 * ((expE2 u).1 * (h2 (Units.mk0 u hu)).1)).mulVec x =
    (s2.1 * (expF2 u).1).mulVec x
  simp only [← Matrix.mulVec_mulVec]
  rw [mulVec_h2, mulVec_expE2, mulVec_expF2, mulVec_expF2, mulVec_s2]
  ext i; fin_cases i <;>
    (simp [permS2, mul_inv_cancel_left₀ hu];
     try (field_simp [hu]; apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]))

lemma sumF_mulVec (y : Fin 6 → K2) (v : Fin 8 → K2) :
    (sumF y).mulVec v =
      ![0, y 0 * v 0, y 2 * v 0 + y 1 * v 1,
        y 3 * v 0 + y 2 * v 1 + y 0 * v 2,
        y 3 * v 0 + y 2 * v 1 + y 0 * v 2,
        y 4 * v 0 + y 3 * v 1 + y 0 * v 3 + y 0 * v 4,
        y 5 * v 0 + y 3 * v 2 + y 2 * v 3 + y 2 * v 4 + y 1 * v 5,
        y 5 * v 1 + y 4 * v 2 + y 3 * v 3 + y 3 * v 4 + y 2 * v 5 + y 0 * v 6] := by
  ext r; fin_cases r <;>
    (simp [sumF, Matrix.mulVec, dotProduct, Fin.sum_univ_eight,
      matLieF1, matLieF2, matLieF3, matLieF4, matLieF5, matLieF6,
      matLieE1, matLieE2, s1_conj_apply, s2_conj_apply, permS1, permS2]; try ring)

lemma lieSpace_B2_sub_conj {b : SL K2 8} {X0 X1 : Mat K2 8}
    (hb : b ∈ B2) (hX0 : LieSpace G2 X0) (hX1 : LieSpace G2 X1)
    (h10 : (b.1 * X1 * (b⁻¹).1 + X0) 1 0 = 0)
    (h21 : (b.1 * X1 * (b⁻¹).1 + X0) 2 1 = 0)
    (h20 : (b.1 * X1 * (b⁻¹).1 + X0) 2 0 = 0)
    (h30 : (b.1 * X1 * (b⁻¹).1 + X0) 3 0 = 0)
    (h50 : (b.1 * X1 * (b⁻¹).1 + X0) 5 0 = 0)
    (h60 : (b.1 * X1 * (b⁻¹).1 + X0) 6 0 = 0) :
    LieSpace B2 (X1 - (b⁻¹).1 * X0 * b.1) := by
  have hsub : X1 - (b⁻¹).1 * X0 * b.1 = X1 + (b⁻¹).1 * X0 * b.1 := by
    ext i j; simp [k2_sub]
  have hZG2 : LieSpace G2 (X1 - (b⁻¹).1 * X0 * b.1) := by
    have h1 : LieSpace G2 ((b⁻¹).1 * X0 * b.1) := by
      have h := lieSpace_of_conj (G2.inv_mem hb.1) hX0; rwa [inv_inv] at h
    rw [hsub]; exact lieSpace_add hX1 h1
  have hconj_eq : b.1 * (X1 - (b⁻¹).1 * X0 * b.1) * (b⁻¹).1 = b.1 * X1 * (b⁻¹).1 + X0 := by
    have h1 : b.1 * (b⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    rw [hsub, Matrix.mul_add, Matrix.add_mul]
    congr 1
    calc b.1 * ((b⁻¹).1 * X0 * b.1) * (b⁻¹).1
        = (b.1 * (b⁻¹).1) * X0 * (b.1 * (b⁻¹).1) := by simp [Matrix.mul_assoc]
      _ = X0 := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hB : LieSpace B2 (b.1 * (X1 - (b⁻¹).1 * X0 * b.1) * (b⁻¹).1) := by
    have hG2_conj : LieSpace G2 (b.1 * (X1 - (b⁻¹).1 * X0 * b.1) * (b⁻¹).1) :=
      lieSpace_of_conj hb.1 hZG2
    apply lieSpace_B2_of_G2_six hG2_conj <;> rw [hconj_eq]
    · exact h10
    · exact h21
    · exact h20
    · exact h30
    · exact h50
    · exact h60
  have hres := lieSpace_of_conj (B2.inv_mem hb) hB
  rw [inv_inv] at hres
  have heq : (b⁻¹).1 * (b.1 * (X1 - (b⁻¹).1 * X0 * b.1) * (b⁻¹).1) * b.1 = X1 - (b⁻¹).1 * X0 * b.1 := by
    have h1 : (b⁻¹).1 * b.1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
    calc (b⁻¹).1 * (b.1 * (X1 - (b⁻¹).1 * X0 * b.1) * (b⁻¹).1) * b.1
        = ((b⁻¹).1 * b.1) * (X1 - (b⁻¹).1 * X0 * b.1) * ((b⁻¹).1 * b.1) := by simp [Matrix.mul_assoc]
      _ = X1 - (b⁻¹).1 * X0 * b.1 := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rwa [heq] at hres

lemma h1_inv_eq (t : K2ˣ) : (h1 t)⁻¹ = h1 t⁻¹ := by
  apply (eq_inv_of_mul_eq_one_left _).symm
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((h1 t⁻¹).1 * (h1 t).1).mulVec v = (1 : Mat K2 8).mulVec v
  rw [← Matrix.mulVec_mulVec, mulVec_h1, mulVec_h1, Matrix.one_mulVec]
  ext i; fin_cases i <;> simp [Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ t.ne_zero,
    mul_inv_cancel_left₀ (pow_ne_zero 2 t.ne_zero), inv_mul_cancel_left₀ t.ne_zero,
    inv_mul_cancel_left₀ (pow_ne_zero 2 t.ne_zero)]

lemma h2_inv_eq (t : K2ˣ) : (h2 t)⁻¹ = h2 t⁻¹ := by
  apply (eq_inv_of_mul_eq_one_left _).symm
  apply Subtype.ext; apply mat_eq_of_mulVec; intro v
  change ((h2 t⁻¹).1 * (h2 t).1).mulVec v = (1 : Mat K2 8).mulVec v
  rw [← Matrix.mulVec_mulVec, mulVec_h2, mulVec_h2, Matrix.one_mulVec]
  ext i; fin_cases i <;> simp [Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ t.ne_zero,
    inv_mul_cancel_left₀ t.ne_zero]

lemma conj_entry_of_prod {a b : SL K2 8} (X : Mat K2 8) (i j : Fin 8)
    (ha : a⁻¹ = a) (hb : b⁻¹ = b') :
    ((a * b).1 * X * ((a * b)⁻¹).1) i j =
      (a.1.mulVec (b.1.mulVec (X.mulVec (b'.1.mulVec (a.1.mulVec (Pi.single j 1)))))) i := by
  have hinv : (a * b)⁻¹ = b' * a := by rw [_root_.mul_inv_rev, ha, hb]
  rw [hinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  have h := congrFun (show (a.1 * b.1 * X * (b'.1 * a.1)).mulVec (Pi.single j 1) =
      a.1.mulVec (b.1.mulVec (X.mulVec (b'.1.mulVec (a.1.mulVec (Pi.single j 1))))) by
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]) i
  rwa [mulVec_single_one] at h

lemma conj_b1_sumF_lower {u : K2} (hu : u ≠ 0) (y : Fin 6 → K2) :
    let b := expE1 u * h1 (Units.mk0 u hu)
    (b.1 * sumF y * (b⁻¹).1) 1 0 = y 0 / u ^ 2 ∧
    (b.1 * sumF y * (b⁻¹).1) 2 1 = u ^ 3 * y 1 + u ^ 2 * y 2 + u * y 3 + y 4 ∧
    (b.1 * sumF y * (b⁻¹).1) 2 0 = u * y 2 + y 4 / u ∧
    (b.1 * sumF y * (b⁻¹).1) 3 0 = y 3 / u + y 4 / u ^ 2 ∧
    (b.1 * sumF y * (b⁻¹).1) 5 0 = y 4 / u ^ 3 ∧
    (b.1 * sumF y * (b⁻¹).1) 6 0 = y 5 := by
  intro b
  have ha : (expE1 u)⁻¹ = expE1 u := (eq_inv_of_mul_eq_one_left (expE1_sq u)).symm
  have hentry : ∀ i j : Fin 8, (b.1 * sumF y * (b⁻¹).1) i j =
      ((expE1 u).1.mulVec ((h1 (Units.mk0 u hu)).1.mulVec
        ((sumF y).mulVec ((h1 (Units.mk0 u hu)⁻¹).1.mulVec
          ((expE1 u).1.mulVec (Pi.single j 1)))))) i :=
    fun i j => conj_entry_of_prod _ i j ha (h1_inv_eq _)
  have hc0_1 : (expE1 u).1.mulVec (Pi.single 0 1) = ![1, 0, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_expE1]; ext i; fin_cases i <;> simp
  have hc0_2 : (h1 (Units.mk0 u hu)⁻¹).1.mulVec ![1, 0, 0, 0, 0, 0, 0, 0] = ![u⁻¹, 0, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_h1]; ext i; fin_cases i <;> simp
  have hc0_3 : (sumF y).mulVec ![u⁻¹, 0, 0, 0, 0, 0, 0, 0] =
      ![0, y 0 * u⁻¹, y 2 * u⁻¹, y 3 * u⁻¹, y 3 * u⁻¹, y 4 * u⁻¹, y 5 * u⁻¹, 0] := by
    rw [sumF_mulVec]; ext i; fin_cases i <;> simp
  have hc0_4 : (h1 (Units.mk0 u hu)).1.mulVec
        ![0, y 0 * u⁻¹, y 2 * u⁻¹, y 3 * u⁻¹, y 3 * u⁻¹, y 4 * u⁻¹, y 5 * u⁻¹, 0] =
      ![0, u⁻¹ * (y 0 * u⁻¹), u ^ 2 * (y 2 * u⁻¹), y 3 * u⁻¹, y 3 * u⁻¹,
        (u ^ 2)⁻¹ * (y 4 * u⁻¹), u * (y 5 * u⁻¹), 0] := by
    rw [mulVec_h1]; ext i; fin_cases i <;> simp
  have hc0 : ∀ i : Fin 8, (b.1 * sumF y * (b⁻¹).1) i 0 =
      ((expE1 u).1.mulVec ![0, u⁻¹ * (y 0 * u⁻¹), u ^ 2 * (y 2 * u⁻¹), y 3 * u⁻¹, y 3 * u⁻¹,
        (u ^ 2)⁻¹ * (y 4 * u⁻¹), u * (y 5 * u⁻¹), 0]) i := fun i => by
    rw [hentry, hc0_1, hc0_2, hc0_3, hc0_4]
  have hc1_1 : (expE1 u).1.mulVec (Pi.single 1 1) = ![u, 1, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_expE1]; ext i; fin_cases i <;> simp
  have hc1_2 : (h1 (Units.mk0 u hu)⁻¹).1.mulVec ![u, 1, 0, 0, 0, 0, 0, 0] = ![1, u, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_h1]; ext i; fin_cases i <;> simp [inv_mul_cancel₀ hu]
  have hc1_3 : (sumF y).mulVec ![1, u, 0, 0, 0, 0, 0, 0] =
      ![0, y 0, y 2 + y 1 * u, y 3 + y 2 * u, y 3 + y 2 * u, y 4 + y 3 * u, y 5, y 5 * u] := by
    rw [sumF_mulVec]; ext i; fin_cases i <;> simp
  have hc1_4 : (h1 (Units.mk0 u hu)).1.mulVec
        ![0, y 0, y 2 + y 1 * u, y 3 + y 2 * u, y 3 + y 2 * u, y 4 + y 3 * u, y 5, y 5 * u] =
      ![0, u⁻¹ * y 0, u ^ 2 * (y 2 + y 1 * u), y 3 + y 2 * u, y 3 + y 2 * u,
        (u ^ 2)⁻¹ * (y 4 + y 3 * u), u * y 5, u⁻¹ * (y 5 * u)] := by
    rw [mulVec_h1]; ext i; fin_cases i <;> simp
  have hc1 : ∀ i : Fin 8, (b.1 * sumF y * (b⁻¹).1) i 1 =
      ((expE1 u).1.mulVec ![0, u⁻¹ * y 0, u ^ 2 * (y 2 + y 1 * u), y 3 + y 2 * u, y 3 + y 2 * u,
        (u ^ 2)⁻¹ * (y 4 + y 3 * u), u * y 5, u⁻¹ * (y 5 * u)]) i := fun i => by
    rw [hentry, hc1_1, hc1_2, hc1_3, hc1_4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0, mulVec_expE1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hu]
  · rw [hc1, mulVec_expE1]; simp; field_simp [hu]; apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]
  · rw [hc0, mulVec_expE1]; simp; field_simp [hu]; apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]
  · rw [hc0, mulVec_expE1]; simp; field_simp [hu]
  · rw [hc0, mulVec_expE1]; simp; field_simp [hu]
  · rw [hc0, mulVec_expE1]; simp; field_simp [hu]

lemma conj_b2_sumF_lower {u : K2} (hu : u ≠ 0) (y : Fin 6 → K2) :
    let b := expE2 u * h2 (Units.mk0 u hu)
    (b.1 * sumF y * (b⁻¹).1) 1 0 = u * y 0 + y 2 ∧
    (b.1 * sumF y * (b⁻¹).1) 2 1 = y 1 / u ^ 2 ∧
    (b.1 * sumF y * (b⁻¹).1) 2 0 = y 2 / u ∧
    (b.1 * sumF y * (b⁻¹).1) 3 0 = y 3 ∧
    (b.1 * sumF y * (b⁻¹).1) 5 0 = u * y 4 + y 5 ∧
    (b.1 * sumF y * (b⁻¹).1) 6 0 = y 5 / u := by
  intro b
  have ha : (expE2 u)⁻¹ = expE2 u := (eq_inv_of_mul_eq_one_left (expE2_sq u)).symm
  have hentry : ∀ i j : Fin 8, (b.1 * sumF y * (b⁻¹).1) i j =
      ((expE2 u).1.mulVec ((h2 (Units.mk0 u hu)).1.mulVec
        ((sumF y).mulVec ((h2 (Units.mk0 u hu)⁻¹).1.mulVec
          ((expE2 u).1.mulVec (Pi.single j 1)))))) i :=
    fun i j => conj_entry_of_prod _ i j ha (h2_inv_eq _)
  have hc0_1 : (expE2 u).1.mulVec (Pi.single 0 1) = ![1, 0, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_expE2]; ext i; fin_cases i <;> simp
  have hc0_2 : (h2 (Units.mk0 u hu)⁻¹).1.mulVec ![1, 0, 0, 0, 0, 0, 0, 0] = ![1, 0, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_h2]; ext i; fin_cases i <;> simp
  have hc0_3 : (sumF y).mulVec ![1, 0, 0, 0, 0, 0, 0, 0] = ![0, y 0, y 2, y 3, y 3, y 4, y 5, 0] := by
    rw [sumF_mulVec]; ext i; fin_cases i <;> simp
  have hc0_4 : (h2 (Units.mk0 u hu)).1.mulVec ![0, y 0, y 2, y 3, y 3, y 4, y 5, 0] =
      ![0, u * y 0, u⁻¹ * y 2, y 3, y 3, u * y 4, u⁻¹ * y 5, 0] := by
    rw [mulVec_h2]; ext i; fin_cases i <;> simp
  have hc0 : ∀ i : Fin 8, (b.1 * sumF y * (b⁻¹).1) i 0 =
      ((expE2 u).1.mulVec ![0, u * y 0, u⁻¹ * y 2, y 3, y 3, u * y 4, u⁻¹ * y 5, 0]) i := fun i => by
    rw [hentry, hc0_1, hc0_2, hc0_3, hc0_4]
  have hc1_1 : (expE2 u).1.mulVec (Pi.single 1 1) = ![0, 1, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_expE2]; ext i; fin_cases i <;> simp
  have hc1_2 : (h2 (Units.mk0 u hu)⁻¹).1.mulVec ![0, 1, 0, 0, 0, 0, 0, 0] = ![0, u⁻¹, 0, 0, 0, 0, 0, 0] := by
    rw [mulVec_h2]; ext i; fin_cases i <;> simp
  have hc1_3 : (sumF y).mulVec ![0, u⁻¹, 0, 0, 0, 0, 0, 0] =
      ![0, 0, y 1 * u⁻¹, y 2 * u⁻¹, y 2 * u⁻¹, y 3 * u⁻¹, 0, y 5 * u⁻¹] := by
    rw [sumF_mulVec]; ext i; fin_cases i <;> simp
  have hc1_4 : (h2 (Units.mk0 u hu)).1.mulVec
        ![0, 0, y 1 * u⁻¹, y 2 * u⁻¹, y 2 * u⁻¹, y 3 * u⁻¹, 0, y 5 * u⁻¹] =
      ![0, 0, u⁻¹ * (y 1 * u⁻¹), y 2 * u⁻¹, y 2 * u⁻¹, u * (y 3 * u⁻¹), 0, y 5 * u⁻¹] := by
    rw [mulVec_h2]; ext i; fin_cases i <;> simp
  have hc1 : ∀ i : Fin 8, (b.1 * sumF y * (b⁻¹).1) i 1 =
      ((expE2 u).1.mulVec ![0, 0, u⁻¹ * (y 1 * u⁻¹), y 2 * u⁻¹, y 2 * u⁻¹, u * (y 3 * u⁻¹), 0, y 5 * u⁻¹]) i :=
    fun i => by rw [hentry, hc1_1, hc1_2, hc1_3, hc1_4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0, mulVec_expE2]; simp [mul_inv_cancel_left₀ hu]
  · rw [hc1, mulVec_expE2]; simp; field_simp [hu]
  · rw [hc0, mulVec_expE2]; simp; field_simp [hu]
  · rw [hc0, mulVec_expE2]; simp
  · rw [hc0, mulVec_expE2]; simp [mul_inv_cancel_left₀ hu]
  · rw [hc0, mulVec_expE2]; simp; field_simp [hu]

lemma sameTangent_psi1 {q : Fin 12 → K2} (hq : q 0 ≠ 0) :
    SameTangent B2 (Φ0 (psi1_eval q)) (Φ1 q) := by
  set u := q 0
  set b : SL K2 8 := expE1 u * h1 (Units.mk0 u hq)
  have hb : b ∈ B2 := B2.mul_mem (expE1_mem_B2 u) (h1_mem_B2 _)
  refine ⟨b, hb, ?_, ?_⟩
  · have hstep : expF1 u⁻¹ * b = s1 * expF1 u := expF1_inv_mul_b1 hq
    change expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF2 (q 1) * s1 * expF1 (q 0) =
      (expF6 (q 5) * expF5 (q 4) * expF4 (q 3) * expF3 (q 2) * expF2 (q 1) * expF1 (q 0)⁻¹) * b
    simp only [mul_assoc]
    rw [show expF1 (q 0)⁻¹ * b = s1 * expF1 (q 0) from hstep]
  · dsimp only [Φ0, Φ1]
    rw [sl_mat_inv_eq]
    have hc := conj_b1_sumF_lower hq (fun i => q ⟨i.1 + 6, by omega⟩)
    have h0 := sumF_lower_entries (fun j => psi1_eval q ⟨j.1 + 6, by omega⟩)
    apply lieSpace_B2_sub_conj hb
      (lieSpace_G2_sumF (fun j => psi1_eval q ⟨j.1 + 6, by omega⟩))
      (lieSpace_G2_sumF (fun i => q ⟨i.1 + 6, by omega⟩))
    · rw [Matrix.add_apply, hc.1, h0.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.1, h0.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.1, h0.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.2.1, h0.2.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.2.2.1, h0.2.2.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.2.2.2, h0.2.2.2.2.2]; exact k2_add_self _

lemma sameTangent_psi2 {q : Fin 12 → K2} (hq : q 1 ≠ 0) :
    SameTangent B2 (Φ0 (psi2_eval q)) (Φ2 q) := by
  set u := q 1
  set b : SL K2 8 := expE2 u * h2 (Units.mk0 u hq)
  have hb : b ∈ B2 := B2.mul_mem (expE2_mem_B2 u) (h2_mem_B2 _)
  refine ⟨b, hb, ?_, ?_⟩
  · dsimp only [Φ2, Φ0]
    have hz := Uz_eq_Ux ![q 0, u⁻¹, q 2, q 3, q 4, q 5]
    have hux : Ux (fun i => psi2_eval q ⟨i.1, by omega⟩) = Uz ![q 0, u⁻¹, q 2, q 3, q 4, q 5] := by
      rw [hz]; congr 1; ext i; fin_cases i
      · rfl
      · rfl
      · change q 0 / q 1 + q 2 = q 0 * u⁻¹ + q 2; rw [div_eq_mul_inv]
      · change q 0 ^ 2 / q 1 + q 3 = q 0 ^ 2 * u⁻¹ + q 3; rw [div_eq_mul_inv]
      · change q 0 ^ 3 / q 1 + q 4 = q 0 ^ 3 * u⁻¹ + q 4; rw [div_eq_mul_inv]
      · change q 0 ^ 3 / u ^ 2 + q 0 ^ 2 * q 2 / u + q 5 =
          q 0 ^ 3 * u⁻¹ ^ 2 + q 0 ^ 2 * u⁻¹ * q 2 + q 5
        field_simp [hq]
    rw [hux]; unfold Uz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_assoc]
    rw [show expF2 u⁻¹ * b = s2 * expF2 u from expF2_inv_mul_b2 hq]
  · dsimp only [Φ0, Φ2]
    rw [sl_mat_inv_eq]
    have hc := conj_b2_sumF_lower hq (fun i => q ⟨i.1 + 6, by omega⟩)
    have h0 := sumF_lower_entries (fun j => psi2_eval q ⟨j.1 + 6, by omega⟩)
    apply lieSpace_B2_sub_conj hb
      (lieSpace_G2_sumF (fun j => psi2_eval q ⟨j.1 + 6, by omega⟩))
      (lieSpace_G2_sumF (fun i => q ⟨i.1 + 6, by omega⟩))
    · rw [Matrix.add_apply, hc.1, h0.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.1, h0.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.1, h0.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.2.1, h0.2.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.2.2.1, h0.2.2.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hc.2.2.2.2.2, h0.2.2.2.2.2]; exact k2_add_self _


lemma k2_natCast_mod_two (n : ℕ) : (n : K2) = ((n % 2 : ℕ) : K2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2]
  push_cast
  rw [k2_two, zero_mul, zero_add]

abbrev Poly12 : Type := MvPolynomial (Fin 12) K2

lemma fin12_sum {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ, add_assoc]

lemma fin12_prod {M : Type*} [CommMonoid M] (f : Fin 12 → M) :
    ∏ i : Fin 12, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 := by
  simp [Fin.prod_univ_succ, mul_assoc]

def oneVec : Fin 12 →₀ ℕ := ∑ i : Fin 12, Finsupp.single i 1

lemma oneVec_apply (i : Fin 12) : oneVec i = 1 := by
  simp [oneVec, Finsupp.finsetSum_apply, Finsupp.single_apply]

def boolVec (ε : Fin 12 → Bool) : Fin 12 →₀ ℕ :=
  ∑ i : Fin 12, if ε i then Finsupp.single i 1 else 0

lemma boolVec_apply (ε : Fin 12 → Bool) (i : Fin 12) :
    boolVec ε i = if ε i then 1 else 0 := by
  rw [boolVec, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · cases h : ε i <;> simp
  · intro j _ hji; cases ε j <;> simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

def mBool (ε : Fin 12 → Bool) : Poly12 := monomial (boolVec ε) 1

def halfVec (d : Fin 12 →₀ ℕ) : Fin 12 →₀ ℕ := d.mapRange (· / 2) rfl

lemma halfVec_apply (d : Fin 12 →₀ ℕ) (i : Fin 12) : halfVec d i = d i / 2 := rfl

lemma poly12_add_self (P : Poly12) : P + P = 0 := by
  ext d; simp [k2_add_self]

lemma poly12_add_sq (P Q : Poly12) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  have h : (P + Q) ^ 2 = P ^ 2 + (P * Q + P * Q) + Q ^ 2 := by ring
  rw [h, poly12_add_self, add_zero]

lemma poly12_sum_sq {ι : Type*} (s : Finset ι) (f : ι → Poly12) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, poly12_add_sq, ih]

lemma poly12_monomial_sq (d : Fin 12 →₀ ℕ) (c : K2) :
    (monomial d c) ^ 2 = monomial (2 • d) (c ^ 2) := by
  rw [sq, sq, monomial_mul, two_smul]

lemma poly12_sq_eq_sum (P : Poly12) :
    P ^ 2 = ∑ m ∈ P.support, monomial (2 • m) ((coeff m P) ^ 2) := by
  conv_lhs => rw [P.as_sum]
  rw [poly12_sum_sq]
  refine Finset.sum_congr rfl fun m _ => poly12_monomial_sq m (coeff m P)

def oddPart (P : Poly12) : Poly12 :=
  ∑ d ∈ P.support, if ∀ i : Fin 12, d i % 2 = 1 then monomial (d - oneVec) (coeff d P) else 0

lemma coeff_oddPart (P : Poly12) (b : Fin 12 →₀ ℕ) :
    coeff b (oddPart P) = if ∀ i : Fin 12, b i % 2 = 0 then coeff (b + oneVec) P else 0 := by
  unfold oddPart
  rw [coeff_sum]
  by_cases hb : ∀ i : Fin 12, b i % 2 = 0
  · rw [if_pos hb]
    have hbo : ∀ i : Fin 12, (b + oneVec) i % 2 = 1 := fun i => by
      have := hb i; simp [oneVec_apply]; omega
    have hsub : b + oneVec - oneVec = b := by ext i; simp
    by_cases hmem : b + oneVec ∈ P.support
    · rw [Finset.sum_eq_single (b + oneVec)]
      · rw [if_pos hbo, hsub, coeff_monomial, if_pos rfl]
      · intro d _ hne
        split_ifs with hd
        · rw [coeff_monomial, if_neg]
          intro heq; apply hne; ext i
          have h1 := DFunLike.congr_fun heq i; have h2 := hd i
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, oneVec_apply] at h1 ⊢; omega
        · simp
      · intro h; exact absurd hmem h
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d _ => ?_
      split_ifs with hodd
      · rw [coeff_monomial, if_neg]
        intro heq; apply hmem
        have hdeq : d = b + oneVec := by
          ext i; have h1 := DFunLike.congr_fun heq i; have h2 := hodd i
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, oneVec_apply] at h1 ⊢; omega
        rwa [← hdeq]
      · simp
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hodd
    · rw [coeff_monomial, if_neg]
      intro heq; apply hb; intro i
      have h1 := DFunLike.congr_fun heq i; have h2 := hodd i
      simp only [Finsupp.tsub_apply, oneVec_apply] at h1; omega
    · simp

lemma oddPart_zero : oddPart 0 = 0 := by
  ext b; simp [coeff_oddPart]

lemma oddPart_add (P Q : Poly12) : oddPart (P + Q) = oddPart P + oddPart Q := by
  ext b; simp only [coeff_add, coeff_oddPart]; split_ifs <;> simp

lemma oddPart_sum {ι : Type*} (s : Finset ι) (f : ι → Poly12) :
    oddPart (∑ i ∈ s, f i) = ∑ i ∈ s, oddPart (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [oddPart_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, oddPart_add, ih]

lemma oddPart_monomial (d : Fin 12 →₀ ℕ) (c : K2) :
    oddPart (monomial d c) = if ∀ i : Fin 12, d i % 2 = 1 then monomial (d - oneVec) c else 0 := by
  ext b
  simp only [coeff_oddPart]
  split_ifs with hb hd hd
  · simp only [coeff_monomial]
    by_cases h : d = b + oneVec
    · subst h; rw [if_pos rfl, if_pos (by ext i; simp)]
    · rw [if_neg h, if_neg]
      intro heq; apply h; ext i
      have h1 := DFunLike.congr_fun heq i; have h2 := hd i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, oneVec_apply] at h1 ⊢; omega
  · rw [coeff_monomial, coeff_zero, if_neg]
    intro h; apply hd; intro i; rw [h]; have := hb i; simp [oneVec_apply]; omega
  · rw [coeff_monomial, if_neg]
    intro heq; apply hb; intro i
    have h1 := DFunLike.congr_fun heq i; have h2 := hd i
    simp only [Finsupp.tsub_apply, oneVec_apply] at h1; omega
  · simp

lemma oddPart_monomial_sq_mul (m : Fin 12 →₀ ℕ) (c : K2) (B : Poly12) :
    oddPart (monomial (2 • m) c * B) = monomial (2 • m) c * oddPart B := by
  have hcm : ∀ (P : Poly12) (d : Fin 12 →₀ ℕ),
      coeff d (monomial (2 • m) c * P) = if 2 • m ≤ d then c * coeff (d - 2 • m) P else 0 := by
    intro P d
    conv_lhs => rw [P.as_sum, Finset.mul_sum]
    rw [coeff_sum]
    split_ifs with hle
    · by_cases hmem : d - 2 • m ∈ P.support
      · rw [Finset.sum_eq_single (d - 2 • m)]
        · rw [monomial_mul, coeff_monomial, if_pos (add_tsub_cancel_of_le hle)]
        · intro k _ hne; rw [monomial_mul, coeff_monomial, if_neg]
          intro heq; apply hne; ext i
          have hi := DFunLike.congr_fun heq i; simp at hi ⊢; omega
        · intro h; exact absurd hmem h
      · rw [notMem_support_iff.mp hmem, mul_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [monomial_mul, coeff_monomial, if_neg]
        intro heq; apply hmem
        have : k = d - 2 • m := by ext i; have hi := DFunLike.congr_fun heq i; simp at hi ⊢; omega
        rwa [← this]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [monomial_mul, coeff_monomial, if_neg]
      intro heq; apply hle; rw [← heq]; exact le_self_add
  ext b
  rw [coeff_oddPart, hcm (oddPart B) b]
  split_ifs with hb hle hle
  · rw [hcm B (b + oneVec), if_pos (le_trans hle le_self_add)]
    have hsub_even : ∀ i : Fin 12, (b - 2 • m) i % 2 = 0 := fun i => by
      have := hb i; simp only [Finsupp.tsub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; omega
    rw [coeff_oddPart, if_pos hsub_even]
    have hsub_eq : b + oneVec - 2 • m = (b - 2 • m) + oneVec := by
      ext i; have := hle i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, oneVec_apply] at this ⊢
      omega
    rw [hsub_eq]
  · rw [hcm B (b + oneVec), if_neg]
    intro hle'
    apply hle; intro i
    have h1 := hle' i; have h2 := hb i
    simp only [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, oneVec_apply] at h1 ⊢
    omega
  · rw [coeff_oddPart, if_neg, mul_zero]
    intro hsub; apply hb; intro i
    have h1 := hsub i; have h2 := hle i
    simp only [Finsupp.tsub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
    omega
  · rfl

lemma oddPart_sq_mul (A B : Poly12) : oddPart (A ^ 2 * B) = A ^ 2 * oddPart B := by
  rw [poly12_sq_eq_sum, Finset.sum_mul, oddPart_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => oddPart_monomial_sq_mul m _ B

lemma oddPart_C_mul (c : K2) (B : Poly12) : oddPart (C c * B) = C c * oddPart B := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
  rw [← hr, map_pow]
  exact oddPart_sq_mul (C r) B

lemma oddPart_eq_zero_of_no_var (P : Poly12) (i : Fin 12)
    (hi : ∀ d ∈ P.support, d i = 0) : oddPart P = 0 := by
  ext b
  rw [coeff_oddPart, coeff_zero]
  split_ifs with hb
  · by_contra hne
    have hmem : b + oneVec ∈ P.support := mem_support_iff.mpr hne
    have h0 := hi (b + oneVec) hmem
    simp [oneVec_apply] at h0
  · rfl

lemma oddPart_mBool_mul_compl (ε δ : Fin 12 → Bool) :
    oddPart (mBool (fun i => !(ε i)) * mBool δ) = if ε = δ then 1 else 0 := by
  unfold mBool
  rw [monomial_mul, mul_one, oddPart_monomial]
  by_cases h : ε = δ
  · subst h
    have h1 : boolVec (fun i => !(ε i)) + boolVec ε = oneVec := by
      ext i; simp only [Finsupp.add_apply, boolVec_apply, oneVec_apply]; cases ε i <;> simp
    rw [h1, if_pos (fun i => by simp [oneVec_apply]), if_pos rfl, tsub_self]
    rfl
  · rw [if_neg h, if_neg]
    intro hall; apply h; ext i
    have hi := hall i
    simp only [Finsupp.add_apply, boolVec_apply] at hi
    cases h1 : ε i <;> cases h2 : δ i <;> simp [h1, h2] at hi ⊢

lemma eq_of_oddPart_mul_mBool {A B : Poly12}
    (h : ∀ ε : Fin 12 → Bool, oddPart (A * mBool ε) = oddPart (B * mBool ε)) : A = B := by
  have hcm : ∀ (P : Poly12) (d : Fin 12 →₀ ℕ) (ε : Fin 12 → Bool),
      coeff (d + boolVec ε) (P * mBool ε) = coeff d P := fun P d ε => by
    unfold mBool
    conv_lhs => rw [P.as_sum, Finset.sum_mul]
    rw [coeff_sum]
    by_cases hmem : d ∈ P.support
    · rw [Finset.sum_eq_single d]
      · rw [monomial_mul, mul_one, coeff_monomial, if_pos rfl]
      · intro k _ hne; rw [monomial_mul, mul_one, coeff_monomial, if_neg]
        intro heq; exact hne (add_right_cancel heq)
      · intro hm; exact absurd hmem hm
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [monomial_mul, mul_one, coeff_monomial, if_neg]
      intro heq; exact hmem (add_right_cancel heq ▸ hk)
  ext d
  let ε : Fin 12 → Bool := fun i => decide (d i % 2 = 0)
  let b : Fin 12 →₀ ℕ := (d + boolVec ε) - oneVec
  have hodd : ∀ i : Fin 12, (d + boolVec ε) i % 2 = 1 := fun i => by
    simp only [Finsupp.add_apply, boolVec_apply, ε]
    by_cases h0 : d i % 2 = 0 <;> simp [h0] <;> omega
  have hb_even : ∀ i : Fin 12, b i % 2 = 0 := fun i => by
    have := hodd i; simp only [b, Finsupp.tsub_apply, oneVec_apply]; omega
  have hb_add : b + oneVec = d + boolVec ε := by
    ext i; have := hodd i
    simp only [b, Finsupp.add_apply, Finsupp.tsub_apply, oneVec_apply] at this ⊢
    omega
  have hcoeff := congrArg (coeff b) (h ε)
  rw [coeff_oddPart, coeff_oddPart, if_pos hb_even, if_pos hb_even, hb_add, hcm, hcm] at hcoeff
  exact hcoeff

lemma oddPart_splitting_poly (S : Poly12 → Poly12)
    (hadd : ∀ P Q, S (P + Q) = S P + S Q)
    (hmod : ∀ P Q, S (P ^ 2 * Q) = P * S Q) :
    let h := ∑ ε : Fin 12 → Bool, (S (mBool ε)) ^ 2 * mBool (fun i => !(ε i))
    ∀ Q : Poly12, oddPart (h * Q) = (S Q) ^ 2 := by
  intro h Q
  have hSsum : ∀ (s : Finset (Fin 12 →₀ ℕ)) (f : (Fin 12 →₀ ℕ) → Poly12),
      S (∑ i ∈ s, f i) = ∑ i ∈ s, S (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : S 0 + S 0 = S 0 := by rw [← hadd, add_zero]
      have h00 : S 0 = 0 := by
        have := congrArg (· + S 0) h0
        simp only [poly12_add_self, zero_add] at this
        exact this
      simpa using h00
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hadd, ih]
  conv_lhs => rw [Q.as_sum, Finset.mul_sum]
  conv_rhs => rw [Q.as_sum, hSsum, poly12_sum_sq]
  rw [oddPart_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (coeff d Q) (by norm_num : 0 < 2)
  let q := halfVec d
  let δ : Fin 12 → Bool := fun i => decide (d i % 2 = 1)
  have hd_eq : 2 • q + boolVec δ = d := by
    ext i; simp only [q, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, halfVec_apply,
      boolVec_apply, δ]
    by_cases h1 : d i % 2 = 1 <;> simp [h1] <;> omega
  have hmon : monomial d (coeff d Q) = (monomial q r) ^ 2 * mBool δ := by
    rw [poly12_monomial_sq, hr, mBool, monomial_mul, mul_one, hd_eq]
  rw [hmon, hmod, mul_pow, ← mul_assoc, mul_comm h, mul_assoc, oddPart_sq_mul]
  congr 1
  simp only [h, Finset.sum_mul, oddPart_sum]
  rw [Finset.sum_eq_single δ]
  · rw [mul_assoc, oddPart_sq_mul, oddPart_mBool_mul_compl, if_pos rfl, mul_one]
  · intro ε _ hne
    rw [mul_assoc, oddPart_sq_mul, oddPart_mBool_mul_compl, if_neg hne, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ δ) hm

/-! ### Cleared-denominator transition operators -/

def d1 : Fin 12 → ℕ := ![1, 0, 0, 0, 0, 0, 2, 0, 1, 2, 3, 0]
def d2 : Fin 12 → ℕ := ![0, 1, 1, 1, 1, 2, 0, 2, 1, 0, 0, 1]
def d2inv : Fin 12 → ℕ := ![0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1]

def deg1 (m : Fin 12 →₀ ℕ) : ℕ := ∑ i : Fin 12, m i * d1 i
def deg2 (m : Fin 12 →₀ ℕ) : ℕ := ∑ i : Fin 12, m i * d2 i
def deg2inv (m : Fin 12 →₀ ℕ) : ℕ := ∑ i : Fin 12, m i * d2inv i

def psi1_num : Fin 12 → Poly12 :=
  ![1, X 1, X 2, X 3, X 4, X 5, X 6,
    X 0 ^ 3 * X 7 + X 0 ^ 2 * X 8 + X 0 * X 9 + X 10,
    X 0 ^ 2 * X 8 + X 10,
    X 0 * X 9 + X 10,
    X 10, X 11]

def psi2_num : Fin 12 → Poly12 :=
  ![X 0, 1,
    X 0 + X 1 * X 2,
    X 0 ^ 2 + X 1 * X 3,
    X 0 ^ 3 + X 1 * X 4,
    X 0 ^ 3 + X 0 ^ 2 * X 1 * X 2 + X 1 ^ 2 * X 5,
    X 1 * X 6 + X 8,
    X 7, X 8, X 9,
    X 1 * X 10 + X 11,
    X 11]

def psi2_inv_eval (x : Fin 12 → K2) : Fin 12 → K2 :=
  ![x 0, (x 1)⁻¹,
    x 0 * x 1 + x 2,
    x 0 ^ 2 * x 1 + x 3,
    x 0 ^ 3 * x 1 + x 4,
    x 0 ^ 2 * x 1 * x 2 + x 5,
    x 1 * x 6 + x 8,
    x 7 / x 1 ^ 2,
    x 8 / x 1,
    x 9,
    x 1 * x 10 + x 11,
    x 11 / x 1]

def psi2_inv_num : Fin 12 → Poly12 :=
  ![X 0, 1,
    X 0 * X 1 + X 2,
    X 0 ^ 2 * X 1 + X 3,
    X 0 ^ 3 * X 1 + X 4,
    X 0 ^ 2 * X 1 * X 2 + X 5,
    X 1 * X 6 + X 8,
    X 7, X 8, X 9,
    X 1 * X 10 + X 11,
    X 11]

lemma psi1_eval_invol {q : Fin 12 → K2} (hq : q 0 ≠ 0) : psi1_eval (psi1_eval q) = q := by
  ext i; fin_cases i <;>
    (dsimp [psi1_eval]; try (field_simp [hq]); try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma psi2_inv_psi2 {q : Fin 12 → K2} (hq : q 1 ≠ 0) : psi2_inv_eval (psi2_eval q) = q := by
  ext i; fin_cases i <;>
    (dsimp [psi2_inv_eval, psi2_eval]; try (field_simp [hq]); try (apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]))

lemma eval_psi1_num {q : Fin 12 → K2} (hq : q 0 ≠ 0) (i : Fin 12) :
    eval q (psi1_num i) = (q 0) ^ (d1 i) * psi1_eval q i := by
  fin_cases i <;>
    (dsimp [psi1_num, psi1_eval, d1]; simp [eval_X]; try (field_simp [hq]; try ring))

lemma eval_psi2_num {q : Fin 12 → K2} (hq : q 1 ≠ 0) (i : Fin 12) :
    eval q (psi2_num i) = (q 1) ^ (d2 i) * psi2_eval q i := by
  fin_cases i <;>
    (dsimp [psi2_num, psi2_eval, d2]; simp [eval_X]; try (field_simp [hq]; try ring))

lemma eval_psi2_inv_num {x : Fin 12 → K2} (hx : x 1 ≠ 0) (i : Fin 12) :
    eval x (psi2_inv_num i) = (x 1) ^ (d2inv i) * psi2_inv_eval x i := by
  fin_cases i <;>
    (dsimp [psi2_inv_num, psi2_inv_eval, d2inv]; simp [eval_X]; try (field_simp [hx]; try ring))

def clear1_raw (D : ℕ) (P : Poly12) : Poly12 :=
  ∑ m ∈ P.support, C (coeff m P) * X 0 ^ (D - deg1 m) * ∏ i : Fin 12, (psi1_num i) ^ (m i)

def clear2_raw (D : ℕ) (P : Poly12) : Poly12 :=
  ∑ m ∈ P.support, C (coeff m P) * X 1 ^ (D - deg2 m) * ∏ i : Fin 12, (psi2_num i) ^ (m i)

def clear2_inv_raw (D : ℕ) (P : Poly12) : Poly12 :=
  ∑ m ∈ P.support, C (coeff m P) * X 1 ^ (D - deg2inv m) * ∏ i : Fin 12, (psi2_inv_num i) ^ (m i)

lemma poly12_eq_of_eval_ne_zero {A B : Poly12} (j : Fin 12)
    (h : ∀ q : Fin 12 → K2, q j ≠ 0 → eval q A = eval q B) : A = B := by
  have hmul : X j * A = X j * B := by
    apply MvPolynomial.funext; intro q
    simp only [map_mul, eval_X]
    by_cases hq : q j = 0
    · simp [hq]
    · rw [h q hq]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero j) hmul

lemma eval_clear1_raw {D : ℕ} {P : Poly12} (hD : ∀ m ∈ P.support, deg1 m ≤ D)
    {q : Fin 12 → K2} (hq : q 0 ≠ 0) :
    eval q (clear1_raw D P) = (q 0) ^ D * eval (psi1_eval q) P := by
  unfold clear1_raw
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_X, map_prod, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hprod : (∏ i : Fin 12, eval q (psi1_num i) ^ m i) =
      (q 0) ^ (deg1 m) * m.prod (fun i k => psi1_eval q i ^ k) := by
    simp_rw [eval_psi1_num hq, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1; unfold deg1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [hprod]
  have hle := hD m hm
  calc coeff m P * q 0 ^ (D - deg1 m) * (q 0 ^ deg1 m * m.prod fun i k => psi1_eval q i ^ k)
      = (q 0 ^ (D - deg1 m) * q 0 ^ deg1 m) * (coeff m P * m.prod fun i k => psi1_eval q i ^ k) := by ring
    _ = q 0 ^ D * (coeff m P * m.prod fun i k => psi1_eval q i ^ k) := by rw [← pow_add, Nat.sub_add_cancel hle]

lemma eval_clear2_raw {D : ℕ} {P : Poly12} (hD : ∀ m ∈ P.support, deg2 m ≤ D)
    {q : Fin 12 → K2} (hq : q 1 ≠ 0) :
    eval q (clear2_raw D P) = (q 1) ^ D * eval (psi2_eval q) P := by
  unfold clear2_raw
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_X, map_prod, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hprod : (∏ i : Fin 12, eval q (psi2_num i) ^ m i) =
      (q 1) ^ (deg2 m) * m.prod (fun i k => psi2_eval q i ^ k) := by
    simp_rw [eval_psi2_num hq, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1; unfold deg2; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [hprod]
  have hle := hD m hm
  calc coeff m P * q 1 ^ (D - deg2 m) * (q 1 ^ deg2 m * m.prod fun i k => psi2_eval q i ^ k)
      = (q 1 ^ (D - deg2 m) * q 1 ^ deg2 m) * (coeff m P * m.prod fun i k => psi2_eval q i ^ k) := by ring
    _ = q 1 ^ D * (coeff m P * m.prod fun i k => psi2_eval q i ^ k) := by rw [← pow_add, Nat.sub_add_cancel hle]

lemma eval_clear2_inv_raw {D : ℕ} {P : Poly12} (hD : ∀ m ∈ P.support, deg2inv m ≤ D)
    {x : Fin 12 → K2} (hx : x 1 ≠ 0) :
    eval x (clear2_inv_raw D P) = (x 1) ^ D * eval (psi2_inv_eval x) P := by
  unfold clear2_inv_raw
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, map_mul, map_pow, eval_C, eval_X, map_prod, eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hprod : (∏ i : Fin 12, eval x (psi2_inv_num i) ^ m i) =
      (x 1) ^ (deg2inv m) * m.prod (fun i k => psi2_inv_eval x i ^ k) := by
    simp_rw [eval_psi2_inv_num hx, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    · congr 1; unfold deg2inv; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [hprod]
  have hle := hD m hm
  calc coeff m P * x 1 ^ (D - deg2inv m) * (x 1 ^ deg2inv m * m.prod fun i k => psi2_inv_eval x i ^ k)
      = (x 1 ^ (D - deg2inv m) * x 1 ^ deg2inv m) * (coeff m P * m.prod fun i k => psi2_inv_eval x i ^ k) := by ring
    _ = x 1 ^ D * (coeff m P * m.prod fun i k => psi2_inv_eval x i ^ k) := by rw [← pow_add, Nat.sub_add_cancel hle]

lemma support_add_subset {P Q : Poly12} {d : Fin 12 →₀ ℕ} (hd : d ∈ (P + Q).support) :
    d ∈ P.support ∨ d ∈ Q.support := by
  rw [mem_support_iff, coeff_add] at hd
  by_contra h
  have h1 : d ∉ P.support := fun hm => h (Or.inl hm)
  have h2 : d ∉ Q.support := fun hm => h (Or.inr hm)
  rw [notMem_support_iff.mp h1, notMem_support_iff.mp h2, add_zero] at hd
  exact hd rfl

lemma support_mul_decomp {P Q : Poly12} {d : Fin 12 →₀ ℕ} (hd : d ∈ (P * Q).support) :
    ∃ a ∈ P.support, ∃ b ∈ Q.support, a + b = d := by
  rw [mem_support_iff, coeff_mul] at hd
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact ⟨a, mem_support_iff.mpr (left_ne_zero_of_mul hne),
    b, mem_support_iff.mpr (right_ne_zero_of_mul hne), Finset.HasAntidiagonal.mem_antidiagonal.mp hab⟩

lemma deg1_add (a b : Fin 12 →₀ ℕ) : deg1 (a + b) = deg1 a + deg1 b := by
  simp only [deg1, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

lemma deg2_add (a b : Fin 12 →₀ ℕ) : deg2 (a + b) = deg2 a + deg2 b := by
  simp only [deg2, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

lemma deg1_two_smul (a : Fin 12 →₀ ℕ) : deg1 (2 • a) = 2 * deg1 a := by
  rw [two_smul, deg1_add, two_mul]

lemma deg2_two_smul (a : Fin 12 →₀ ℕ) : deg2 (2 • a) = 2 * deg2 a := by
  rw [two_smul, deg2_add, two_mul]

lemma deg1_boolVec_le (ε : Fin 12 → Bool) : deg1 (boolVec ε) ≤ 10 := by
  unfold deg1; rw [fin12_sum]
  dsimp [d1]; simp only [boolVec_apply]
  cases ε 0 <;> cases ε 6 <;> cases ε 8 <;> cases ε 9 <;> cases ε 10 <;> decide

lemma deg2_boolVec_le (ε : Fin 12 → Bool) : deg2 (boolVec ε) ≤ 10 := by
  unfold deg2; rw [fin12_sum]
  dsimp [d2]; simp only [boolVec_apply]
  cases ε 1 <;> cases ε 2 <;> cases ε 3 <;> cases ε 4 <;> cases ε 5 <;>
    cases ε 7 <;> cases ε 8 <;> cases ε 11 <;> decide

lemma oddPart_drop_right {A B C : Poly12} (i : Fin 12)
    (hB : ∀ d ∈ B.support, d i = 0) (hC : ∀ d ∈ C.support, d i = 0) :
    oddPart ((A + B) * C) = oddPart (A * C) := by
  rw [add_mul, oddPart_add]
  have h0 : oddPart (B * C) = 0 := oddPart_eq_zero_of_no_var (B * C) i fun d hd => by
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hd
    simp [hB a ha, hC b hb]
  rw [h0, add_zero]

lemma support_X_pow (j : Fin 12) (k : ℕ) {d : Fin 12 →₀ ℕ} (hd : d ∈ (X j ^ k : Poly12).support) :
    d = Finsupp.single j k := by
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hd
  by_contra hne; exact hd (if_neg (Ne.symm hne))

lemma support_var_zero_one (i : Fin 12) : ∀ d ∈ (1 : Poly12).support, d i = 0 := by
  intro d hd
  have : d = 0 := by
    rw [show (1 : Poly12) = monomial 0 1 from rfl, mem_support_iff, coeff_monomial] at hd
    by_contra hne; exact hd (if_neg (Ne.symm hne))
  simp [this]

lemma support_var_zero_pow {P : Poly12} (i : Fin 12) (k : ℕ)
    (hP : ∀ d ∈ P.support, d i = 0) : ∀ d ∈ (P ^ k).support, d i = 0 := by
  induction k with
  | zero => rw [pow_zero]; exact support_var_zero_one i
  | succ n ih =>
    intro d hd; rw [pow_succ] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hd
    simp [ih a ha, hP b hb]

lemma support_var_zero_mul {P Q : Poly12} (i : Fin 12)
    (hP : ∀ d ∈ P.support, d i = 0) (hQ : ∀ d ∈ Q.support, d i = 0) :
    ∀ d ∈ (P * Q).support, d i = 0 := fun d hd => by
  obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hd; simp [hP a ha, hQ b hb]

lemma support_var_zero_add {P Q : Poly12} (i : Fin 12)
    (hP : ∀ d ∈ P.support, d i = 0) (hQ : ∀ d ∈ Q.support, d i = 0) :
    ∀ d ∈ (P + Q).support, d i = 0 := fun d hd =>
  (support_add_subset hd).elim (hP d) (hQ d)

lemma support_var_zero_X {i j : Fin 12} (hij : j ≠ i) :
    ∀ d ∈ (X j : Poly12).support, d i = 0 := fun d hd => by
  have := support_X_pow j 1 (by simpa using hd); subst this; simp [hij]

lemma clear1_raw_mBool (ε : Fin 12 → Bool) :
    clear1_raw 10 (mBool ε) =
      X 0 ^ (10 - deg1 (boolVec ε)) * ∏ i : Fin 12, (psi1_num i) ^ (boolVec ε i) := by
  classical
  unfold clear1_raw mBool
  rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl, map_one, one_mul]

lemma clear2_raw_mBool (ε : Fin 12 → Bool) :
    clear2_raw 10 (mBool ε) =
      X 1 ^ (10 - deg2 (boolVec ε)) * ∏ i : Fin 12, (psi2_num i) ^ (boolVec ε i) := by
  classical
  unfold clear2_raw mBool
  rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl, map_one, one_mul]

lemma noVar_of_eval_indep (i : Fin 12) (P : Poly12)
    (h : ∀ q : Fin 12 → K2, eval (Function.update q i 0) P = eval q P) :
    ∀ d ∈ P.support, d i = 0 := by
  let kill : Poly12 →ₐ[K2] Poly12 := aeval (fun j => if j = i then 0 else X j)
  have heval : ∀ (Q : Poly12) (q : Fin 12 → K2), eval q (kill Q) = eval (Function.update q i 0) Q := by
    intro Q q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [kill]
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p₁ j ih =>
      simp only [kill, map_mul, aeval_X, eval_X, Function.update_apply]
      rw [← ih]
      by_cases hji : j = i <;> simp [hji, kill]
  have hPeq : P = kill P := by
    apply MvPolynomial.funext; intro q; rw [heval, h]
  have hkill_zero : ∀ (Q : Poly12) (d : Fin 12 →₀ ℕ), d ∈ (kill Q).support → d i = 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      intro d hd; simp only [kill, aeval_C, algebraMap_eq] at hd
      by_cases hc : c = 0
      · subst hc; simp at hd
      · rw [show C c = monomial 0 c from rfl, mem_support_iff, coeff_monomial] at hd
        have : d = 0 := by by_contra hne; exact hd (if_neg (Ne.symm hne))
        simp [this]
    | add p₁ p₂ ih₁ ih₂ =>
      intro d hd; rw [map_add] at hd
      exact (support_add_subset hd).elim (ih₁ d) (ih₂ d)
    | mul_X p₁ j ih =>
      intro d hd; rw [map_mul] at hd
      obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hd
      simp only [kill, aeval_X] at hb
      by_cases hji : j = i
      · simp [hji] at hb
      · rw [if_neg hji] at hb
        simp [ih a ha, support_var_zero_X hji b hb]
  intro d hd; rw [hPeq] at hd; exact hkill_zero P d hd

lemma oddPart_eq_zero_of_eval_indep (i : Fin 12) (P : Poly12)
    (h : ∀ q : Fin 12 → K2, eval (Function.update q i 0) P = eval q P) : oddPart P = 0 :=
  oddPart_eq_zero_of_no_var P i (noVar_of_eval_indep i P h)

lemma oddPart_drop_right_eval {A B C : Poly12} (i : Fin 12)
    (hB : ∀ q : Fin 12 → K2, eval (Function.update q i 0) B = eval q B)
    (hC : ∀ q : Fin 12 → K2, eval (Function.update q i 0) C = eval q C) :
    oddPart ((A + B) * C) = oddPart (A * C) :=
  oddPart_drop_right i (noVar_of_eval_indep i B hB) (noVar_of_eval_indep i C hC)

lemma prod_X_eq_monomial_oneVec :
    (X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 * X 11 : Poly12) =
      monomial oneVec 1 := by
  simp only [X, oneVec, fin12_sum, monomial_mul, mul_one]

lemma oddPart_clear1_mBool (ε : Fin 12 → Bool) :
    oddPart (X 0 ^ 4 * clear1_raw 10 (mBool ε)) = if ε = fun _ => true then X 0 ^ 10 else 0 := by
  rw [clear1_raw_mBool, fin12_prod]
  dsimp only [psi1_num, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  simp only [boolVec_apply, one_pow, one_mul]
  have hne_all : ∀ (i : Fin 12), ε i = false → (if ε = fun _ => true then (X 0 : Poly12) ^ 10 else 0) = 0 := by
    intro i hi; rw [if_neg (fun h => by rw [h] at hi; cases hi)]
  by_cases h1 : ε 1 = false
  · rw [hne_all 1 h1]; exact oddPart_eq_zero_of_eval_indep 1 _ fun q => by simp only [h1, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h1t : ε 1 = true := Bool.eq_true_of_not_eq_false h1
  by_cases h2 : ε 2 = false
  · rw [hne_all 2 h2]; exact oddPart_eq_zero_of_eval_indep 2 _ fun q => by simp only [h2, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h2t : ε 2 = true := Bool.eq_true_of_not_eq_false h2
  by_cases h3 : ε 3 = false
  · rw [hne_all 3 h3]; exact oddPart_eq_zero_of_eval_indep 3 _ fun q => by simp only [h3, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h3t : ε 3 = true := Bool.eq_true_of_not_eq_false h3
  by_cases h4 : ε 4 = false
  · rw [hne_all 4 h4]; exact oddPart_eq_zero_of_eval_indep 4 _ fun q => by simp only [h4, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h4t : ε 4 = true := Bool.eq_true_of_not_eq_false h4
  by_cases h5 : ε 5 = false
  · rw [hne_all 5 h5]; exact oddPart_eq_zero_of_eval_indep 5 _ fun q => by simp only [h5, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h5t : ε 5 = true := Bool.eq_true_of_not_eq_false h5
  by_cases h6 : ε 6 = false
  · rw [hne_all 6 h6]; exact oddPart_eq_zero_of_eval_indep 6 _ fun q => by simp only [h6, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h6t : ε 6 = true := Bool.eq_true_of_not_eq_false h6
  by_cases h11 : ε 11 = false
  · rw [hne_all 11 h11]; exact oddPart_eq_zero_of_eval_indep 11 _ fun q => by simp only [h11, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h11t : ε 11 = true := Bool.eq_true_of_not_eq_false h11
  by_cases h7 : ε 7 = false
  · rw [hne_all 7 h7]; exact oddPart_eq_zero_of_eval_indep 7 _ fun q => by simp only [h7, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h7t : ε 7 = true := Bool.eq_true_of_not_eq_false h7
  simp only [h1t, h2t, h3t, h4t, h5t, h6t, h7t, h11t, ite_true, pow_one]
  set R7 : Poly12 := X 0 ^ 4 * X 0 ^ (10 - deg1 (boolVec ε)) * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 *
    (X 0 ^ 2 * X 8 + X 10) ^ (if ε 8 = true then 1 else 0) *
    (X 0 * X 9 + X 10) ^ (if ε 9 = true then 1 else 0) *
    X 10 ^ (if ε 10 = true then 1 else 0) * X 11
  have hrew7 : X 0 ^ 4 * (X 0 ^ (10 - deg1 (boolVec ε)) *
      (X 1 * X 2 * X 3 * X 4 * X 5 * X 6 *
      (X 0 ^ 3 * X 7 + X 0 ^ 2 * X 8 + X 0 * X 9 + X 10) *
      (X 0 ^ 2 * X 8 + X 10) ^ (if ε 8 = true then 1 else 0) *
      (X 0 * X 9 + X 10) ^ (if ε 9 = true then 1 else 0) *
      X 10 ^ (if ε 10 = true then 1 else 0) * X 11)) =
      (X 0 ^ 3 * X 7 + (X 0 ^ 2 * X 8 + X 0 * X 9 + X 10)) * R7 := by ring
  rw [hrew7, oddPart_drop_right_eval 7 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [R7, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  by_cases h8 : ε 8 = false
  · rw [hne_all 8 h8]; exact oddPart_eq_zero_of_eval_indep 8 _ fun q => by simp only [R7, h8, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h8t : ε 8 = true := Bool.eq_true_of_not_eq_false h8
  set R8 : Poly12 := X 0 ^ 3 * X 7 * X 0 ^ 4 * X 0 ^ (10 - deg1 (boolVec ε)) * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 *
    (X 0 * X 9 + X 10) ^ (if ε 9 = true then 1 else 0) *
    X 10 ^ (if ε 10 = true then 1 else 0) * X 11
  have hrew8 : X 0 ^ 3 * X 7 * R7 = (X 0 ^ 2 * X 8 + X 10) * R8 := by
    dsimp only [R7, R8]; simp only [h8t, ite_true, pow_one]; ring
  rw [hrew8, oddPart_drop_right_eval 8 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [R8, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  by_cases h9 : ε 9 = false
  · rw [hne_all 9 h9]; exact oddPart_eq_zero_of_eval_indep 9 _ fun q => by simp only [R8, h9, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h9t : ε 9 = true := Bool.eq_true_of_not_eq_false h9
  set R9 : Poly12 := X 0 ^ 2 * X 8 * X 0 ^ 3 * X 7 * X 0 ^ 4 * X 0 ^ (10 - deg1 (boolVec ε)) *
    X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 10 ^ (if ε 10 = true then 1 else 0) * X 11
  have hrew9 : X 0 ^ 2 * X 8 * R8 = (X 0 * X 9 + X 10) * R9 := by
    dsimp only [R8, R9]; simp only [h9t, ite_true, pow_one]; ring
  rw [hrew9, oddPart_drop_right_eval 9 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [R9, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  by_cases h10 : ε 10 = false
  · rw [hne_all 10 h10]; exact oddPart_eq_zero_of_eval_indep 10 _ fun q => by simp only [R9, h10, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h10t : ε 10 = true := Bool.eq_true_of_not_eq_false h10
  by_cases h0 : ε 0 = false
  · rw [hne_all 0 h0]
    have hdeg : deg1 (boolVec ε) = 8 := by
      unfold deg1; rw [fin12_sum]; dsimp [d1]
      simp [boolVec_apply, h0, h6t, h8t, h9t, h10t]
    have hmon : X 0 * X 9 * R9 = monomial (Finsupp.single 0 11 + oneVec) (1 : K2) := by
      rw [show X 0 * X 9 * R9 =
          X 0 ^ 11 * (X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 * X 11) by
        dsimp only [R9]; simp only [h10t, ite_true, pow_one, hdeg]; ring]
      rw [X_pow_eq_monomial, prod_X_eq_monomial_oneVec, monomial_mul, mul_one]
    rw [hmon, oddPart_monomial, if_neg]
    intro hall; have := hall 0; simp [oneVec_apply] at this
  · have h0t : ε 0 = true := Bool.eq_true_of_not_eq_false h0
    have hall : ε = fun _ => true := by ext j; fin_cases j <;> assumption
    rw [if_pos hall]
    have hdeg : deg1 (boolVec ε) = 9 := by
      unfold deg1; rw [fin12_sum]; dsimp [d1]
      simp [boolVec_apply, h0t, h6t, h8t, h9t, h10t]
    have hmon : X 0 * X 9 * R9 = monomial (Finsupp.single 0 10 + oneVec) (1 : K2) := by
      rw [show X 0 * X 9 * R9 =
          X 0 ^ 10 * (X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 * X 11) by
        dsimp only [R9]; simp only [h10t, ite_true, pow_one, hdeg]; ring]
      rw [X_pow_eq_monomial, prod_X_eq_monomial_oneVec, monomial_mul, mul_one]
    rw [hmon, oddPart_monomial, if_pos (fun j => by simp [oneVec_apply, Finsupp.single_apply]; split_ifs <;> omega)]
    rw [add_tsub_cancel_right, X_pow_eq_monomial]

lemma oddPart_clear2_mBool (ε : Fin 12 → Bool) :
    oddPart (X 1 ^ 4 * clear2_raw 10 (mBool ε)) = if ε = fun _ => true then X 1 ^ 10 else 0 := by
  rw [clear2_raw_mBool, fin12_prod]
  dsimp only [psi2_num, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  simp only [boolVec_apply, one_pow, mul_one]
  have hne_all : ∀ (i : Fin 12), ε i = false → (if ε = fun _ => true then (X 1 : Poly12) ^ 10 else 0) = 0 := by
    intro i hi; rw [if_neg (fun h => by rw [h] at hi; cases hi)]
  by_cases h9 : ε 9 = false
  · rw [hne_all 9 h9]; exact oddPart_eq_zero_of_eval_indep 9 _ fun q => by simp only [h9, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h9t : ε 9 = true := Bool.eq_true_of_not_eq_false h9
  by_cases h7 : ε 7 = false
  · rw [hne_all 7 h7]; exact oddPart_eq_zero_of_eval_indep 7 _ fun q => by simp only [h7, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h7t : ε 7 = true := Bool.eq_true_of_not_eq_false h7
  by_cases h6 : ε 6 = false
  · rw [hne_all 6 h6]; exact oddPart_eq_zero_of_eval_indep 6 _ fun q => by simp only [h6, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h6t : ε 6 = true := Bool.eq_true_of_not_eq_false h6
  by_cases h10 : ε 10 = false
  · rw [hne_all 10 h10]; exact oddPart_eq_zero_of_eval_indep 10 _ fun q => by simp only [h10, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h10t : ε 10 = true := Bool.eq_true_of_not_eq_false h10
  by_cases h5 : ε 5 = false
  · rw [hne_all 5 h5]; exact oddPart_eq_zero_of_eval_indep 5 _ fun q => by simp only [h5, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h5t : ε 5 = true := Bool.eq_true_of_not_eq_false h5
  by_cases h4 : ε 4 = false
  · rw [hne_all 4 h4]; exact oddPart_eq_zero_of_eval_indep 4 _ fun q => by simp only [h4, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h4t : ε 4 = true := Bool.eq_true_of_not_eq_false h4
  by_cases h3 : ε 3 = false
  · rw [hne_all 3 h3]; exact oddPart_eq_zero_of_eval_indep 3 _ fun q => by simp only [h3, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h3t : ε 3 = true := Bool.eq_true_of_not_eq_false h3
  simp only [h9t, h7t, h6t, h10t, h5t, h4t, h3t, ite_true, pow_one]
  set S6 : Poly12 := X 1 ^ 4 * X 1 ^ (10 - deg2 (boolVec ε)) * X 0 ^ (if ε 0 = true then 1 else 0) *
    (X 0 + X 1 * X 2) ^ (if ε 2 = true then 1 else 0) * (X 0 ^ 2 + X 1 * X 3) * (X 0 ^ 3 + X 1 * X 4) *
    (X 0 ^ 3 + X 0 ^ 2 * X 1 * X 2 + X 1 ^ 2 * X 5) * X 7 * X 8 ^ (if ε 8 = true then 1 else 0) * X 9 *
    (X 1 * X 10 + X 11) * X 11 ^ (if ε 11 = true then 1 else 0)
  have hrew6 : X 1 ^ 4 * (X 1 ^ (10 - deg2 (boolVec ε)) *
      (X 0 ^ (if ε 0 = true then 1 else 0) * (X 0 + X 1 * X 2) ^ (if ε 2 = true then 1 else 0) *
      (X 0 ^ 2 + X 1 * X 3) * (X 0 ^ 3 + X 1 * X 4) *
      (X 0 ^ 3 + X 0 ^ 2 * X 1 * X 2 + X 1 ^ 2 * X 5) * (X 1 * X 6 + X 8) *
      X 7 * X 8 ^ (if ε 8 = true then 1 else 0) * X 9 *
      (X 1 * X 10 + X 11) * X 11 ^ (if ε 11 = true then 1 else 0))) =
      (X 1 * X 6 + X 8) * S6 := by ring
  rw [hrew6, oddPart_drop_right_eval 6 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [S6, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  set S10 : Poly12 := X 1 * X 6 * X 1 ^ 4 * X 1 ^ (10 - deg2 (boolVec ε)) * X 0 ^ (if ε 0 = true then 1 else 0) *
    (X 0 + X 1 * X 2) ^ (if ε 2 = true then 1 else 0) * (X 0 ^ 2 + X 1 * X 3) * (X 0 ^ 3 + X 1 * X 4) *
    (X 0 ^ 3 + X 0 ^ 2 * X 1 * X 2 + X 1 ^ 2 * X 5) * X 7 * X 8 ^ (if ε 8 = true then 1 else 0) * X 9 *
    X 11 ^ (if ε 11 = true then 1 else 0)
  have hrew10 : X 1 * X 6 * S6 = (X 1 * X 10 + X 11) * S10 := by dsimp only [S6, S10]; ring
  rw [hrew10, oddPart_drop_right_eval 10 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [S10, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  by_cases h8 : ε 8 = false
  · rw [hne_all 8 h8]; exact oddPart_eq_zero_of_eval_indep 8 _ fun q => by simp only [S10, h8, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h8t : ε 8 = true := Bool.eq_true_of_not_eq_false h8
  by_cases h11 : ε 11 = false
  · rw [hne_all 11 h11]; exact oddPart_eq_zero_of_eval_indep 11 _ fun q => by simp only [S10, h11, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h11t : ε 11 = true := Bool.eq_true_of_not_eq_false h11
  set S5 : Poly12 := X 1 * X 10 * X 1 * X 6 * X 1 ^ 4 * X 1 ^ (10 - deg2 (boolVec ε)) * X 0 ^ (if ε 0 = true then 1 else 0) *
    (X 0 + X 1 * X 2) ^ (if ε 2 = true then 1 else 0) * (X 0 ^ 2 + X 1 * X 3) * (X 0 ^ 3 + X 1 * X 4) *
    X 7 * X 8 * X 9 * X 11
  have hrew5 : X 1 * X 10 * S10 = (X 1 ^ 2 * X 5 + (X 0 ^ 3 + X 0 ^ 2 * X 1 * X 2)) * S5 := by
    dsimp only [S10, S5]; simp only [h8t, h11t, ite_true, pow_one]; ring
  rw [hrew5, oddPart_drop_right_eval 5 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [S5, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  set S4 : Poly12 := X 1 ^ 2 * X 5 * X 1 * X 10 * X 1 * X 6 * X 1 ^ 4 * X 1 ^ (10 - deg2 (boolVec ε)) *
    X 0 ^ (if ε 0 = true then 1 else 0) * (X 0 + X 1 * X 2) ^ (if ε 2 = true then 1 else 0) *
    (X 0 ^ 2 + X 1 * X 3) * X 7 * X 8 * X 9 * X 11
  have hrew4 : X 1 ^ 2 * X 5 * S5 = (X 1 * X 4 + X 0 ^ 3) * S4 := by dsimp only [S5, S4]; ring
  rw [hrew4, oddPart_drop_right_eval 4 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [S4, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  set S3 : Poly12 := X 1 * X 4 * X 1 ^ 2 * X 5 * X 1 * X 10 * X 1 * X 6 * X 1 ^ 4 * X 1 ^ (10 - deg2 (boolVec ε)) *
    X 0 ^ (if ε 0 = true then 1 else 0) * (X 0 + X 1 * X 2) ^ (if ε 2 = true then 1 else 0) *
    X 7 * X 8 * X 9 * X 11
  have hrew3 : X 1 * X 4 * S4 = (X 1 * X 3 + X 0 ^ 2) * S3 := by dsimp only [S4, S3]; ring
  rw [hrew3, oddPart_drop_right_eval 3 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [S3, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  by_cases h2 : ε 2 = false
  · rw [hne_all 2 h2]; exact oddPart_eq_zero_of_eval_indep 2 _ fun q => by simp only [S3, h2, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h2t : ε 2 = true := Bool.eq_true_of_not_eq_false h2
  set S2 : Poly12 := X 1 * X 3 * X 1 * X 4 * X 1 ^ 2 * X 5 * X 1 * X 10 * X 1 * X 6 * X 1 ^ 4 *
    X 1 ^ (10 - deg2 (boolVec ε)) * X 0 ^ (if ε 0 = true then 1 else 0) * X 7 * X 8 * X 9 * X 11
  have hrew2 : X 1 * X 3 * S3 = (X 1 * X 2 + X 0) * S2 := by
    dsimp only [S3, S2]; simp only [h2t, ite_true, pow_one]; ring
  rw [hrew2, oddPart_drop_right_eval 2 (fun q => by simp only [Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])
    (fun q => by simp only [S2, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq])]
  by_cases h0 : ε 0 = false
  · rw [hne_all 0 h0]; exact oddPart_eq_zero_of_eval_indep 0 _ fun q => by simp only [S2, h0, Bool.false_eq_true, ite_false, pow_zero, map_mul, map_add, map_pow, map_one, eval_X, Function.update_apply, Fin.reduceEq]
  have h0t : ε 0 = true := Bool.eq_true_of_not_eq_false h0
  by_cases h1 : ε 1 = false
  · rw [hne_all 1 h1]
    have hdeg : deg2 (boolVec ε) = 9 := by
      unfold deg2; rw [fin12_sum]; dsimp [d2]
      simp [boolVec_apply, h1, h2t, h3t, h4t, h5t, h7t, h8t, h11t]
    have hmon : X 1 * X 2 * S2 = monomial (Finsupp.single 1 11 + oneVec) (1 : K2) := by
      rw [show X 1 * X 2 * S2 =
          X 1 ^ 11 * (X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 * X 11) by
        dsimp only [S2]; simp only [h0t, ite_true, pow_one, hdeg]; ring]
      rw [X_pow_eq_monomial, prod_X_eq_monomial_oneVec, monomial_mul, mul_one]
    rw [hmon, oddPart_monomial, if_neg]
    intro hall; have := hall 1; simp [oneVec_apply] at this
  · have h1t : ε 1 = true := Bool.eq_true_of_not_eq_false h1
    have hall : ε = fun _ => true := by ext j; fin_cases j <;> assumption
    rw [if_pos hall]
    have hdeg : deg2 (boolVec ε) = 10 := by
      unfold deg2; rw [fin12_sum]; dsimp [d2]
      simp [boolVec_apply, h1t, h2t, h3t, h4t, h5t, h7t, h8t, h11t]
    have hmon : X 1 * X 2 * S2 = monomial (Finsupp.single 1 10 + oneVec) (1 : K2) := by
      rw [show X 1 * X 2 * S2 =
          X 1 ^ 10 * (X 0 * X 1 * X 2 * X 3 * X 4 * X 5 * X 6 * X 7 * X 8 * X 9 * X 10 * X 11) by
        dsimp only [S2]; simp only [h0t, ite_true, pow_one, hdeg]; ring]
      rw [X_pow_eq_monomial, prod_X_eq_monomial_oneVec, monomial_mul, mul_one]
    rw [hmon, oddPart_monomial, if_pos (fun j => by simp [oneVec_apply, Finsupp.single_apply]; split_ifs <;> omega)]
    rw [add_tsub_cancel_right, X_pow_eq_monomial]

-- Full oddPart commutation with clear1_raw (2*M) and clear2_raw (2*M)!
lemma clear1_raw_add {D : ℕ} {P Q : Poly12}
    (hP : ∀ m ∈ P.support, deg1 m ≤ D) (hQ : ∀ m ∈ Q.support, deg1 m ≤ D) :
    clear1_raw D (P + Q) = clear1_raw D P + clear1_raw D Q := by
  have hPQ : ∀ m ∈ (P + Q).support, deg1 m ≤ D := fun m hm =>
    (support_add_subset hm).elim (hP m) (hQ m)
  apply poly12_eq_of_eval_ne_zero 0; intro q hq
  rw [map_add, eval_clear1_raw hPQ hq, eval_clear1_raw hP hq, eval_clear1_raw hQ hq, map_add, mul_add]

lemma clear1_raw_mul {D₁ D₂ : ℕ} {P Q : Poly12}
    (hP : ∀ m ∈ P.support, deg1 m ≤ D₁) (hQ : ∀ m ∈ Q.support, deg1 m ≤ D₂) :
    clear1_raw (D₁ + D₂) (P * Q) = clear1_raw D₁ P * clear1_raw D₂ Q := by
  have hPQ : ∀ m ∈ (P * Q).support, deg1 m ≤ D₁ + D₂ := fun m hm => by
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hm
    rw [deg1_add]; exact Nat.add_le_add (hP a ha) (hQ b hb)
  apply poly12_eq_of_eval_ne_zero 0; intro q hq
  rw [map_mul, eval_clear1_raw hPQ hq, eval_clear1_raw hP hq, eval_clear1_raw hQ hq, map_mul, pow_add]; ring

lemma clear1_raw_shift {D k : ℕ} {P : Poly12} (hP : ∀ m ∈ P.support, deg1 m ≤ D) :
    clear1_raw (D + k) P = X 0 ^ k * clear1_raw D P := by
  have hP' : ∀ m ∈ P.support, deg1 m ≤ D + k := fun m hm => le_trans (hP m hm) (Nat.le_add_right D k)
  apply poly12_eq_of_eval_ne_zero 0; intro q hq
  rw [map_mul, map_pow, eval_X, eval_clear1_raw hP' hq, eval_clear1_raw hP hq, pow_add]; ring

lemma clear2_raw_add {D : ℕ} {P Q : Poly12}
    (hP : ∀ m ∈ P.support, deg2 m ≤ D) (hQ : ∀ m ∈ Q.support, deg2 m ≤ D) :
    clear2_raw D (P + Q) = clear2_raw D P + clear2_raw D Q := by
  have hPQ : ∀ m ∈ (P + Q).support, deg2 m ≤ D := fun m hm =>
    (support_add_subset hm).elim (hP m) (hQ m)
  apply poly12_eq_of_eval_ne_zero 1; intro q hq
  rw [map_add, eval_clear2_raw hPQ hq, eval_clear2_raw hP hq, eval_clear2_raw hQ hq, map_add, mul_add]

lemma clear2_raw_mul {D₁ D₂ : ℕ} {P Q : Poly12}
    (hP : ∀ m ∈ P.support, deg2 m ≤ D₁) (hQ : ∀ m ∈ Q.support, deg2 m ≤ D₂) :
    clear2_raw (D₁ + D₂) (P * Q) = clear2_raw D₁ P * clear2_raw D₂ Q := by
  have hPQ : ∀ m ∈ (P * Q).support, deg2 m ≤ D₁ + D₂ := fun m hm => by
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hm
    rw [deg2_add]; exact Nat.add_le_add (hP a ha) (hQ b hb)
  apply poly12_eq_of_eval_ne_zero 1; intro q hq
  rw [map_mul, eval_clear2_raw hPQ hq, eval_clear2_raw hP hq, eval_clear2_raw hQ hq, map_mul, pow_add]; ring

lemma clear2_raw_shift {D k : ℕ} {P : Poly12} (hP : ∀ m ∈ P.support, deg2 m ≤ D) :
    clear2_raw (D + k) P = X 1 ^ k * clear2_raw D P := by
  have hP' : ∀ m ∈ P.support, deg2 m ≤ D + k := fun m hm => le_trans (hP m hm) (Nat.le_add_right D k)
  apply poly12_eq_of_eval_ne_zero 1; intro q hq
  rw [map_mul, map_pow, eval_X, eval_clear2_raw hP' hq, eval_clear2_raw hP hq, pow_add]; ring

lemma oddPart_clear1_raw {M : ℕ} {P : Poly12} (hM : ∀ m ∈ P.support, deg1 m ≤ 2 * M) :
    oddPart (X 0 ^ 4 * clear1_raw (2 * M) P) = clear1_raw (2 * M) (oddPart P) := by
  have hsum_clear : ∀ (s : Finset (Fin 12 →₀ ℕ)) (f : (Fin 12 →₀ ℕ) → Poly12),
      (∀ x ∈ s, ∀ m ∈ (f x).support, deg1 m ≤ 2 * M) →
      clear1_raw (2 * M) (∑ x ∈ s, f x) = ∑ x ∈ s, clear1_raw (2 * M) (f x) := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp [clear1_raw]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, clear1_raw_add (hf a (Finset.mem_cons_self a s))]
      · rw [ih (fun x hx => hf x (Finset.mem_cons.mpr (Or.inr hx)))]
      · intro m hm
        have hmem : ∃ x ∈ s, m ∈ (f x).support := by
          rw [mem_support_iff, coeff_sum] at hm
          obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          exact ⟨x, hx, mem_support_iff.mpr hne⟩
        obtain ⟨x, hx, hmx⟩ := hmem
        exact hf x (Finset.mem_cons.mpr (Or.inr hx)) m hmx
  have hmon_deg : ∀ m ∈ P.support, ∀ d ∈ (monomial m (coeff m P)).support, deg1 d ≤ 2 * M := by
    intro m hm d hd
    have hdm : d = m := by
      rw [mem_support_iff, coeff_monomial] at hd; by_contra hne; exact hd (if_neg (Ne.symm hne))
    rw [hdm]; exact hM m hm
  have hodd_deg : ∀ m ∈ P.support, ∀ d ∈ (oddPart (monomial m (coeff m P))).support, deg1 d ≤ 2 * M := by
    intro m hm d hd
    rw [oddPart_monomial] at hd
    split_ifs at hd with hodd
    · have hdm : d = m - oneVec := by
        rw [mem_support_iff, coeff_monomial] at hd; by_contra hne; exact hd (if_neg (Ne.symm hne))
      rw [hdm]
      have hle : deg1 (m - oneVec) ≤ deg1 m := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact le_trans hle (hM m hm)
    · simp at hd
  conv_lhs => rw [P.as_sum, hsum_clear P.support _ hmon_deg, Finset.mul_sum, oddPart_sum]
  conv_rhs => rw [P.as_sum, oddPart_sum, hsum_clear P.support _ hodd_deg]
  refine Finset.sum_congr rfl fun m hm => ?_
  apply mul_left_cancel₀ (pow_ne_zero 10 (MvPolynomial.X_ne_zero (0 : Fin 12) : (X 0 : Poly12) ≠ 0))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (coeff m P) (by norm_num : 0 < 2)
  let q := halfVec m
  let δ : Fin 12 → Bool := fun i => decide (m i % 2 = 1)
  have hm_eq : 2 • q + boolVec δ = m := by
    ext i; simp only [q, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, halfVec_apply,
      boolVec_apply, δ]
    by_cases h1 : m i % 2 = 1 <;> simp [h1] <;> omega
  have hq_le : deg1 q ≤ M := by
    have h1 := hM m hm; rw [← hm_eq, deg1_add, deg1_two_smul] at h1; omega
  have hmon_eq : monomial m (coeff m P) = (monomial q r) ^ 2 * mBool δ := by
    rw [poly12_monomial_sq, hr, mBool, monomial_mul, mul_one, hm_eq]
  have hq_deg : ∀ d ∈ (monomial q r).support, deg1 d ≤ deg1 q := by
    intro d hd; rw [mem_support_iff, coeff_monomial] at hd
    have : d = q := by by_contra hne; exact hd (if_neg (Ne.symm hne))
    subst this; exact le_rfl
  have hq2_deg : ∀ d ∈ ((monomial q r) ^ 2).support, deg1 d ≤ 2 * deg1 q := by
    intro d hd; rw [poly12_monomial_sq, mem_support_iff, coeff_monomial] at hd
    have : d = 2 • q := by by_contra hne; exact hd (if_neg (Ne.symm hne))
    subst this; rw [deg1_two_smul]
  have hδ_deg : ∀ d ∈ (mBool δ).support, deg1 d ≤ 10 := by
    intro d hd; unfold mBool at hd; rw [mem_support_iff, coeff_monomial] at hd
    have : d = boolVec δ := by by_contra hne; exact hd (if_neg (Ne.symm hne))
    subst this; exact deg1_boolVec_le δ
  have hcl_sq : clear1_raw (2 * deg1 q) ((monomial q r) ^ 2) = (clear1_raw (deg1 q) (monomial q r)) ^ 2 := by
    rw [two_mul, sq, sq, clear1_raw_mul hq_deg hq_deg]
  have hX10_sq : (X 0 : Poly12) ^ 10 = (X 0 ^ 5) ^ 2 := by ring
  have h2M10 : 2 * M + 10 = (2 * deg1 q + 10) + 2 * (M - deg1 q) := by omega
  have hLHS_mul : X 0 ^ 10 * oddPart (X 0 ^ 4 * clear1_raw (2 * M) (monomial m (coeff m P))) =
      (X 0 ^ (M - deg1 q) * clear1_raw (deg1 q) (monomial q r)) ^ 2 *
        oddPart (X 0 ^ 4 * clear1_raw 10 (mBool δ)) := by
    rw [hX10_sq, ← oddPart_sq_mul, ← hX10_sq]
    have hshift : X 0 ^ 10 * (X 0 ^ 4 * clear1_raw (2 * M) (monomial m (coeff m P))) =
        X 0 ^ 4 * clear1_raw (2 * M + 10) (monomial m (coeff m P)) := by
      rw [clear1_raw_shift (hmon_deg m hm)]; ring
    rw [hshift, h2M10, clear1_raw_shift (by
      rw [hmon_eq]; intro d hd; obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hd
      rw [deg1_add]; exact Nat.add_le_add (hq2_deg a ha) (hδ_deg b hb))]
    rw [hmon_eq, clear1_raw_mul hq2_deg hδ_deg, hcl_sq]
    have hrearr : X 0 ^ 4 * (X 0 ^ (2 * (M - deg1 q)) *
        (clear1_raw (deg1 q) (monomial q r) ^ 2 * clear1_raw 10 (mBool δ))) =
        (X 0 ^ (M - deg1 q) * clear1_raw (deg1 q) (monomial q r)) ^ 2 *
          (X 0 ^ 4 * clear1_raw 10 (mBool δ)) := by
      rw [mul_pow, ← pow_mul, mul_comm (M - deg1 q) 2]; ring
    rw [hrearr, oddPart_sq_mul]
  rw [hLHS_mul, oddPart_clear1_mBool]
  by_cases hδ : δ = fun _ => true
  · rw [if_pos hδ]
    have hm_odd : ∀ i : Fin 12, m i % 2 = 1 := fun i => by
      have hi := congrFun hδ i; simp [δ] at hi; exact hi
    have hsub : m - oneVec = 2 • q := by
      ext i; have := hm_odd i; simp [q, halfVec_apply, oneVec_apply]; omega
    rw [oddPart_monomial, if_pos hm_odd, hsub, ← hr, ← poly12_monomial_sq]
    have h2M : 2 * M = 2 * deg1 q + 2 * (M - deg1 q) := by omega
    rw [h2M, clear1_raw_shift hq2_deg, hcl_sq, mul_pow, ← pow_mul, mul_comm (M - deg1 q) 2]; ring
  · rw [if_neg hδ, mul_zero]
    have hm_not : ¬ ∀ i : Fin 12, m i % 2 = 1 := fun hall => hδ (funext fun i => by simp [δ, hall i])
    rw [oddPart_monomial, if_neg hm_not]
    simp [clear1_raw]

lemma oddPart_clear2_raw {M : ℕ} {P : Poly12} (hM : ∀ m ∈ P.support, deg2 m ≤ 2 * M) :
    oddPart (X 1 ^ 4 * clear2_raw (2 * M) P) = clear2_raw (2 * M) (oddPart P) := by
  have hsum_clear : ∀ (s : Finset (Fin 12 →₀ ℕ)) (f : (Fin 12 →₀ ℕ) → Poly12),
      (∀ x ∈ s, ∀ m ∈ (f x).support, deg2 m ≤ 2 * M) →
      clear2_raw (2 * M) (∑ x ∈ s, f x) = ∑ x ∈ s, clear2_raw (2 * M) (f x) := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp [clear2_raw]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, clear2_raw_add (hf a (Finset.mem_cons_self a s))]
      · rw [ih (fun x hx => hf x (Finset.mem_cons.mpr (Or.inr hx)))]
      · intro m hm
        have hmem : ∃ x ∈ s, m ∈ (f x).support := by
          rw [mem_support_iff, coeff_sum] at hm
          obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          exact ⟨x, hx, mem_support_iff.mpr hne⟩
        obtain ⟨x, hx, hmx⟩ := hmem
        exact hf x (Finset.mem_cons.mpr (Or.inr hx)) m hmx
  have hmon_deg : ∀ m ∈ P.support, ∀ d ∈ (monomial m (coeff m P)).support, deg2 d ≤ 2 * M := by
    intro m hm d hd
    have hdm : d = m := by
      rw [mem_support_iff, coeff_monomial] at hd; by_contra hne; exact hd (if_neg (Ne.symm hne))
    rw [hdm]; exact hM m hm
  have hodd_deg : ∀ m ∈ P.support, ∀ d ∈ (oddPart (monomial m (coeff m P))).support, deg2 d ≤ 2 * M := by
    intro m hm d hd
    rw [oddPart_monomial] at hd
    split_ifs at hd with hodd
    · have hdm : d = m - oneVec := by
        rw [mem_support_iff, coeff_monomial] at hd; by_contra hne; exact hd (if_neg (Ne.symm hne))
      rw [hdm]
      have hle : deg2 (m - oneVec) ≤ deg2 m := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      exact le_trans hle (hM m hm)
    · simp at hd
  conv_lhs => rw [P.as_sum, hsum_clear P.support _ hmon_deg, Finset.mul_sum, oddPart_sum]
  conv_rhs => rw [P.as_sum, oddPart_sum, hsum_clear P.support _ hodd_deg]
  refine Finset.sum_congr rfl fun m hm => ?_
  apply mul_left_cancel₀ (pow_ne_zero 10 (MvPolynomial.X_ne_zero (1 : Fin 12) : (X 1 : Poly12) ≠ 0))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (coeff m P) (by norm_num : 0 < 2)
  let q := halfVec m
  let δ : Fin 12 → Bool := fun i => decide (m i % 2 = 1)
  have hm_eq : 2 • q + boolVec δ = m := by
    ext i; simp only [q, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, halfVec_apply,
      boolVec_apply, δ]
    by_cases h1 : m i % 2 = 1 <;> simp [h1] <;> omega
  have hq_le : deg2 q ≤ M := by
    have h1 := hM m hm; rw [← hm_eq, deg2_add, deg2_two_smul] at h1; omega
  have hmon_eq : monomial m (coeff m P) = (monomial q r) ^ 2 * mBool δ := by
    rw [poly12_monomial_sq, hr, mBool, monomial_mul, mul_one, hm_eq]
  have hq_deg : ∀ d ∈ (monomial q r).support, deg2 d ≤ deg2 q := by
    intro d hd; rw [mem_support_iff, coeff_monomial] at hd
    have : d = q := by by_contra hne; exact hd (if_neg (Ne.symm hne))
    subst this; exact le_rfl
  have hq2_deg : ∀ d ∈ ((monomial q r) ^ 2).support, deg2 d ≤ 2 * deg2 q := by
    intro d hd; rw [poly12_monomial_sq, mem_support_iff, coeff_monomial] at hd
    have : d = 2 • q := by by_contra hne; exact hd (if_neg (Ne.symm hne))
    subst this; rw [deg2_two_smul]
  have hδ_deg : ∀ d ∈ (mBool δ).support, deg2 d ≤ 10 := by
    intro d hd; unfold mBool at hd; rw [mem_support_iff, coeff_monomial] at hd
    have : d = boolVec δ := by by_contra hne; exact hd (if_neg (Ne.symm hne))
    subst this; exact deg2_boolVec_le δ
  have hcl_sq : clear2_raw (2 * deg2 q) ((monomial q r) ^ 2) = (clear2_raw (deg2 q) (monomial q r)) ^ 2 := by
    rw [two_mul, sq, sq, clear2_raw_mul hq_deg hq_deg]
  have hX10_sq : (X 1 : Poly12) ^ 10 = (X 1 ^ 5) ^ 2 := by ring
  have h2M10 : 2 * M + 10 = (2 * deg2 q + 10) + 2 * (M - deg2 q) := by omega
  have hLHS_mul : X 1 ^ 10 * oddPart (X 1 ^ 4 * clear2_raw (2 * M) (monomial m (coeff m P))) =
      (X 1 ^ (M - deg2 q) * clear2_raw (deg2 q) (monomial q r)) ^ 2 *
        oddPart (X 1 ^ 4 * clear2_raw 10 (mBool δ)) := by
    rw [hX10_sq, ← oddPart_sq_mul, ← hX10_sq]
    have hshift : X 1 ^ 10 * (X 1 ^ 4 * clear2_raw (2 * M) (monomial m (coeff m P))) =
        X 1 ^ 4 * clear2_raw (2 * M + 10) (monomial m (coeff m P)) := by
      rw [clear2_raw_shift (hmon_deg m hm)]; ring
    rw [hshift, h2M10, clear2_raw_shift (by
      rw [hmon_eq]; intro d hd; obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hd
      rw [deg2_add]; exact Nat.add_le_add (hq2_deg a ha) (hδ_deg b hb))]
    rw [hmon_eq, clear2_raw_mul hq2_deg hδ_deg, hcl_sq]
    have hrearr : X 1 ^ 4 * (X 1 ^ (2 * (M - deg2 q)) *
        (clear2_raw (deg2 q) (monomial q r) ^ 2 * clear2_raw 10 (mBool δ))) =
        (X 1 ^ (M - deg2 q) * clear2_raw (deg2 q) (monomial q r)) ^ 2 *
          (X 1 ^ 4 * clear2_raw 10 (mBool δ)) := by
      rw [mul_pow, ← pow_mul, mul_comm (M - deg2 q) 2]; ring
    rw [hrearr, oddPart_sq_mul]
  rw [hLHS_mul, oddPart_clear2_mBool]
  by_cases hδ : δ = fun _ => true
  · rw [if_pos hδ]
    have hm_odd : ∀ i : Fin 12, m i % 2 = 1 := fun i => by
      have hi := congrFun hδ i; simp [δ] at hi; exact hi
    have hsub : m - oneVec = 2 • q := by
      ext i; have := hm_odd i; simp [q, halfVec_apply, oneVec_apply]; omega
    rw [oddPart_monomial, if_pos hm_odd, hsub, ← hr, ← poly12_monomial_sq]
    have h2M : 2 * M = 2 * deg2 q + 2 * (M - deg2 q) := by omega
    rw [h2M, clear2_raw_shift hq2_deg, hcl_sq, mul_pow, ← pow_mul, mul_comm (M - deg2 q) 2]; ring
  · rw [if_neg hδ, mul_zero]
    have hm_not : ¬ ∀ i : Fin 12, m i % 2 = 1 := fun hall => hδ (funext fun i => by simp [δ, hall i])
    rw [oddPart_monomial, if_neg hm_not]
    simp [clear2_raw]


end

structure Vec12 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  deriving DecidableEq

def targetVec : Vec12 := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

def certW2 : List Vec12 := [
  ⟨8, 7, 3, 1, 1, 1, 1, 4, 1, 0, 0, 0⟩,
  ⟨7, 9, 3, 1, 0, 1, 2, 3, 1, 0, 0, 0⟩,
  ⟨6, 3, 3, 1, 1, 1, 0, 3, 1, 1, 0, 1⟩,
  ⟨5, 3, 1, 1, 1, 1, 1, 0, 4, 0, 0, 1⟩,
  ⟨5, 3, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1⟩,
  ⟨5, 3, 3, 1, 1, 1, 0, 2, 2, 2, 0, 0⟩
]

def w1B_0_1 : List Vec12 := [⟨10, 0, 3, 1, 1, 1, 1, 0, 0, 0, 5, 0⟩, ⟨9, 0, 3, 1, 1, 1, 1, 0, 0, 1, 4, 0⟩, ⟨8, 0, 3, 1, 1, 1, 1, 0, 0, 2, 3, 0⟩, ⟨8, 0, 3, 1, 1, 1, 1, 0, 1, 0, 4, 0⟩, ⟨7, 0, 3, 1, 1, 1, 1, 0, 0, 3, 2, 0⟩, ⟨7, 0, 3, 1, 1, 1, 1, 0, 1, 1, 3, 0⟩, ⟨7, 0, 3, 1, 1, 1, 1, 1, 0, 0, 4, 0⟩, ⟨6, 0, 3, 1, 1, 1, 1, 0, 0, 4, 1, 0⟩, ⟨6, 0, 3, 1, 1, 1, 1, 0, 1, 2, 2, 0⟩, ⟨6, 0, 3, 1, 1, 1, 1, 1, 0, 1, 3, 0⟩, ⟨5, 0, 3, 1, 1, 1, 1, 0, 0, 5, 0, 0⟩, ⟨5, 0, 3, 1, 1, 1, 1, 0, 1, 3, 1, 0⟩, ⟨5, 0, 3, 1, 1, 1, 1, 1, 0, 2, 2, 0⟩]
def w1B_0_2 : List Vec12 := [⟨7, 0, 1, 1, 0, 3, 2, 0, 0, 3, 1, 0⟩, ⟨7, 0, 1, 1, 0, 3, 2, 0, 1, 1, 2, 0⟩, ⟨7, 0, 1, 1, 0, 3, 2, 1, 0, 0, 3, 0⟩, ⟨5, 0, 1, 1, 0, 3, 2, 0, 1, 3, 0, 0⟩, ⟨5, 0, 1, 1, 0, 3, 2, 0, 2, 1, 1, 0⟩, ⟨5, 0, 1, 1, 0, 3, 2, 1, 0, 2, 1, 0⟩, ⟨5, 0, 1, 1, 0, 3, 2, 1, 1, 0, 2, 0⟩, ⟨5, 0, 3, 1, 2, 1, 2, 0, 0, 3, 1, 0⟩, ⟨5, 0, 3, 1, 2, 1, 2, 0, 1, 1, 2, 0⟩, ⟨5, 0, 3, 1, 2, 1, 2, 1, 0, 0, 3, 0⟩, ⟨7, 0, 3, 3, 0, 1, 2, 0, 0, 3, 1, 0⟩, ⟨7, 0, 3, 3, 0, 1, 2, 0, 1, 1, 2, 0⟩, ⟨7, 0, 3, 3, 0, 1, 2, 1, 0, 0, 3, 0⟩, ⟨5, 0, 3, 3, 0, 1, 2, 0, 1, 3, 0, 0⟩, ⟨5, 0, 3, 3, 0, 1, 2, 0, 2, 1, 1, 0⟩, ⟨5, 0, 3, 3, 0, 1, 2, 1, 0, 2, 1, 0⟩, ⟨5, 0, 3, 3, 0, 1, 2, 1, 1, 0, 2, 0⟩]
def w1B_0_3 : List Vec12 := [⟨7, 0, 1, 1, 1, 3, 3, 0, 0, 1, 2, 0⟩, ⟨6, 0, 1, 1, 1, 3, 3, 0, 0, 2, 1, 0⟩, ⟨6, 0, 1, 1, 1, 3, 3, 0, 1, 0, 2, 0⟩, ⟨6, 0, 3, 1, 3, 1, 3, 0, 0, 0, 3, 0⟩, ⟨7, 0, 3, 3, 1, 1, 3, 0, 0, 1, 2, 0⟩, ⟨6, 0, 3, 3, 1, 1, 3, 0, 0, 2, 1, 0⟩, ⟨6, 0, 3, 3, 1, 1, 3, 0, 1, 0, 2, 0⟩]
def w1B_1_1 : List Vec12 := [⟨9, 1, 1, 1, 1, 1, 1, 0, 0, 0, 4, 1⟩, ⟨8, 1, 1, 1, 1, 1, 1, 0, 0, 1, 3, 1⟩, ⟨7, 1, 1, 1, 1, 1, 1, 0, 0, 2, 2, 1⟩, ⟨7, 1, 1, 1, 1, 1, 1, 0, 1, 0, 3, 1⟩, ⟨6, 1, 1, 1, 1, 1, 1, 0, 0, 3, 1, 1⟩, ⟨6, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2, 1⟩, ⟨6, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 1⟩, ⟨5, 1, 1, 1, 1, 1, 1, 0, 0, 4, 0, 1⟩, ⟨5, 1, 1, 1, 1, 1, 1, 1, 0, 1, 2, 1⟩]
def w1B_1_2 : List Vec12 := [⟨8, 1, 3, 1, 1, 1, 2, 0, 0, 3, 1, 0⟩, ⟨8, 1, 3, 1, 1, 1, 2, 0, 1, 1, 2, 0⟩, ⟨8, 1, 3, 1, 1, 1, 2, 1, 0, 0, 3, 0⟩, ⟨7, 1, 3, 1, 1, 1, 2, 0, 1, 2, 1, 0⟩, ⟨7, 1, 3, 1, 1, 1, 2, 0, 2, 0, 2, 0⟩, ⟨7, 1, 3, 1, 1, 1, 2, 1, 0, 1, 2, 0⟩, ⟨6, 1, 3, 1, 1, 1, 2, 0, 1, 3, 0, 0⟩, ⟨6, 1, 3, 1, 1, 1, 2, 0, 2, 1, 1, 0⟩, ⟨6, 1, 3, 1, 1, 1, 2, 1, 0, 2, 1, 0⟩, ⟨6, 1, 3, 1, 1, 1, 2, 1, 1, 0, 2, 0⟩, ⟨5, 1, 3, 1, 1, 1, 2, 0, 2, 2, 0, 0⟩, ⟨5, 1, 3, 1, 1, 1, 2, 0, 3, 0, 1, 0⟩, ⟨5, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 0⟩, ⟨5, 1, 3, 1, 1, 1, 2, 2, 0, 0, 2, 0⟩]
def w1B_1_3 : List Vec12 := [⟨10, 1, 1, 1, 0, 3, 3, 0, 0, 1, 2, 0⟩, ⟨6, 1, 1, 1, 0, 3, 3, 0, 2, 1, 0, 0⟩, ⟨6, 1, 1, 1, 0, 3, 3, 1, 0, 2, 0, 0⟩, ⟨6, 1, 1, 1, 0, 3, 3, 1, 1, 0, 1, 0⟩, ⟨9, 1, 3, 1, 1, 1, 3, 0, 0, 0, 2, 1⟩, ⟨8, 1, 3, 1, 1, 1, 3, 0, 0, 1, 1, 1⟩, ⟨7, 1, 3, 1, 1, 1, 3, 0, 0, 2, 0, 1⟩, ⟨8, 1, 3, 1, 2, 1, 3, 0, 0, 1, 2, 0⟩, ⟨6, 1, 3, 1, 2, 1, 3, 0, 0, 3, 0, 0⟩, ⟨6, 1, 3, 1, 2, 1, 3, 0, 1, 1, 1, 0⟩, ⟨6, 1, 3, 1, 2, 1, 3, 1, 0, 0, 2, 0⟩, ⟨10, 1, 3, 3, 0, 1, 3, 0, 0, 1, 2, 0⟩, ⟨6, 1, 3, 3, 0, 1, 3, 0, 2, 1, 0, 0⟩, ⟨6, 1, 3, 3, 0, 1, 3, 1, 0, 2, 0, 0⟩, ⟨6, 1, 3, 3, 0, 1, 3, 1, 1, 0, 1, 0⟩]
def w1B_2_1 : List Vec12 := [⟨12, 2, 1, 1, 1, 1, 1, 0, 0, 0, 5, 0⟩, ⟨11, 2, 1, 1, 1, 1, 1, 0, 0, 1, 4, 0⟩, ⟨10, 2, 1, 1, 1, 1, 1, 0, 0, 2, 3, 0⟩, ⟨10, 2, 1, 1, 1, 1, 1, 0, 1, 0, 4, 0⟩, ⟨9, 2, 1, 1, 1, 1, 1, 0, 0, 3, 2, 0⟩, ⟨9, 2, 1, 1, 1, 1, 1, 0, 1, 1, 3, 0⟩, ⟨9, 2, 1, 1, 1, 1, 1, 1, 0, 0, 4, 0⟩, ⟨8, 2, 1, 1, 1, 1, 1, 0, 0, 4, 1, 0⟩, ⟨8, 2, 1, 1, 1, 1, 1, 0, 1, 2, 2, 0⟩, ⟨8, 2, 1, 1, 1, 1, 1, 1, 0, 1, 3, 0⟩, ⟨7, 2, 1, 1, 1, 1, 1, 0, 0, 5, 0, 0⟩, ⟨7, 2, 1, 1, 1, 1, 1, 0, 1, 3, 1, 0⟩, ⟨7, 2, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0⟩, ⟨6, 2, 1, 1, 1, 1, 1, 0, 1, 4, 0, 0⟩, ⟨6, 2, 1, 1, 1, 1, 1, 1, 0, 3, 1, 0⟩, ⟨5, 2, 1, 1, 1, 1, 1, 1, 0, 4, 0, 0⟩]
def w1B_2_2 : List Vec12 := [⟨13, 2, 3, 1, 0, 1, 2, 0, 0, 1, 3, 0⟩, ⟨11, 2, 3, 1, 0, 1, 2, 0, 0, 3, 1, 0⟩, ⟨11, 2, 3, 1, 0, 1, 2, 0, 1, 1, 2, 0⟩, ⟨11, 2, 3, 1, 0, 1, 2, 1, 0, 0, 3, 0⟩, ⟨9, 2, 3, 1, 0, 1, 2, 0, 1, 3, 0, 0⟩, ⟨9, 2, 3, 1, 0, 1, 2, 0, 2, 1, 1, 0⟩, ⟨9, 2, 3, 1, 0, 1, 2, 1, 0, 2, 1, 0⟩, ⟨9, 2, 3, 1, 0, 1, 2, 1, 1, 0, 2, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 0, 3, 1, 0, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 1, 1, 2, 0, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 1, 2, 0, 1, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 2, 0, 1, 1, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 1, 3, 0, 0, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 2, 1, 1, 0, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 3, 0, 0, 1, 0⟩]
def w1B_2_3 : List Vec12 := [⟨12, 2, 3, 1, 1, 1, 3, 0, 0, 0, 3, 0⟩, ⟨9, 2, 3, 1, 1, 1, 3, 0, 0, 3, 0, 0⟩, ⟨9, 2, 3, 1, 1, 1, 3, 0, 1, 1, 1, 0⟩, ⟨9, 2, 3, 1, 1, 1, 3, 1, 0, 0, 2, 0⟩, ⟨8, 2, 3, 1, 1, 1, 3, 0, 1, 2, 0, 0⟩, ⟨8, 2, 3, 1, 1, 1, 3, 1, 0, 1, 1, 0⟩, ⟨7, 2, 3, 1, 1, 1, 3, 0, 2, 1, 0, 0⟩, ⟨7, 2, 3, 1, 1, 1, 3, 1, 1, 0, 1, 0⟩, ⟨6, 2, 3, 1, 1, 1, 3, 0, 3, 0, 0, 0⟩, ⟨6, 2, 3, 1, 1, 1, 3, 1, 1, 1, 0, 0⟩, ⟨6, 2, 3, 1, 1, 1, 3, 2, 0, 0, 1, 0⟩]
def w1B_3_3 : List Vec12 := [⟨11, 3, 1, 1, 1, 1, 3, 0, 0, 0, 2, 1⟩, ⟨10, 3, 1, 1, 1, 1, 3, 0, 0, 1, 1, 1⟩, ⟨9, 3, 1, 1, 1, 1, 3, 0, 0, 2, 0, 1⟩, ⟨9, 3, 1, 1, 1, 1, 3, 0, 1, 0, 1, 1⟩, ⟨8, 3, 1, 1, 1, 1, 3, 0, 1, 1, 0, 1⟩, ⟨8, 3, 1, 1, 1, 1, 3, 1, 0, 0, 1, 1⟩, ⟨7, 3, 1, 1, 1, 1, 3, 1, 0, 1, 0, 1⟩, ⟨6, 3, 3, 1, 0, 1, 3, 3, 0, 0, 0, 0⟩]
def w1B_3_5 : List Vec12 := [⟨11, 3, 3, 1, 1, 1, 5, 0, 0, 0, 0, 1⟩]
def w1B_4_3 : List Vec12 := [⟨14, 4, 1, 1, 1, 1, 3, 0, 0, 0, 3, 0⟩, ⟨13, 4, 1, 1, 1, 1, 3, 0, 0, 1, 2, 0⟩, ⟨12, 4, 1, 1, 1, 1, 3, 0, 0, 2, 1, 0⟩, ⟨12, 4, 1, 1, 1, 1, 3, 0, 1, 0, 2, 0⟩, ⟨11, 4, 1, 1, 1, 1, 3, 0, 0, 3, 0, 0⟩, ⟨11, 4, 1, 1, 1, 1, 3, 0, 1, 1, 1, 0⟩, ⟨11, 4, 1, 1, 1, 1, 3, 1, 0, 0, 2, 0⟩, ⟨10, 4, 1, 1, 1, 1, 3, 0, 1, 2, 0, 0⟩, ⟨10, 4, 1, 1, 1, 1, 3, 1, 0, 1, 1, 0⟩, ⟨9, 4, 1, 1, 1, 1, 3, 1, 0, 2, 0, 0⟩]
def w1B_4_5 : List Vec12 := [⟨14, 4, 3, 1, 1, 1, 5, 0, 0, 0, 1, 0⟩, ⟨13, 4, 3, 1, 1, 1, 5, 0, 0, 1, 0, 0⟩, ⟨12, 4, 3, 1, 1, 1, 5, 0, 1, 0, 0, 0⟩, ⟨11, 4, 3, 1, 1, 1, 5, 1, 0, 0, 0, 0⟩]
def w1B_5_5 : List Vec12 := [⟨13, 5, 1, 1, 1, 1, 5, 0, 0, 0, 0, 1⟩]
def w1B_6_5 : List Vec12 := [⟨16, 6, 1, 1, 1, 1, 5, 0, 0, 0, 1, 0⟩, ⟨15, 6, 1, 1, 1, 1, 5, 0, 0, 1, 0, 0⟩, ⟨14, 6, 1, 1, 1, 1, 5, 0, 1, 0, 0, 0⟩, ⟨13, 6, 1, 1, 1, 1, 5, 1, 0, 0, 0, 0⟩]

def lookupW1 (c1 c6 : ℕ) : List (ℕ × ℕ × List Vec12) → List Vec12
  | [] => []
  | (a, b, L) :: rest => if c1 == a && c6 == b then L else lookupW1 c1 c6 rest


def allW1Buckets : List (ℕ × ℕ × List Vec12) := [
  (0, 1, w1B_0_1),
  (0, 2, w1B_0_2),
  (0, 3, w1B_0_3),
  (1, 1, w1B_1_1),
  (1, 2, w1B_1_2),
  (1, 3, w1B_1_3),
  (2, 1, w1B_2_1),
  (2, 2, w1B_2_2),
  (2, 3, w1B_2_3),
  (3, 3, w1B_3_3),
  (3, 5, w1B_3_5),
  (4, 3, w1B_4_3),
  (4, 5, w1B_4_5),
  (5, 5, w1B_5_5),
  (6, 5, w1B_6_5)
]

def w1Bucket (c1 c6 : ℕ) : List Vec12 := lookupW1 c1 c6 allW1Buckets

def certW1 : List Vec12 := (allW1Buckets.map fun t => t.2.2).flatten

def actB_0_0 : List Vec12 := [⟨0, 0, 1, 1, 0, 3, 2, 1, 0, 3, 0, 0⟩, ⟨0, 0, 1, 1, 0, 3, 2, 1, 1, 1, 1, 0⟩, ⟨0, 0, 1, 1, 1, 3, 3, 1, 2, 0, 0, 0⟩, ⟨0, 0, 1, 1, 1, 3, 3, 2, 0, 1, 0, 0⟩, ⟨0, 0, 3, 1, 1, 1, 1, 0, 2, 3, 0, 0⟩, ⟨0, 0, 3, 1, 1, 1, 1, 0, 3, 1, 1, 0⟩, ⟨0, 0, 3, 1, 1, 1, 1, 1, 0, 4, 0, 0⟩, ⟨0, 0, 3, 1, 1, 1, 1, 1, 1, 2, 1, 0⟩, ⟨0, 0, 3, 1, 1, 1, 1, 1, 2, 0, 2, 0⟩, ⟨0, 0, 3, 1, 1, 1, 1, 2, 0, 1, 2, 0⟩, ⟨0, 0, 3, 1, 2, 1, 2, 1, 2, 1, 0, 0⟩, ⟨0, 0, 3, 1, 3, 1, 3, 3, 0, 0, 0, 0⟩, ⟨0, 0, 3, 3, 0, 1, 2, 1, 0, 3, 0, 0⟩, ⟨0, 0, 3, 3, 0, 1, 2, 1, 1, 1, 1, 0⟩, ⟨0, 0, 3, 3, 1, 1, 3, 1, 2, 0, 0, 0⟩, ⟨0, 0, 3, 3, 1, 1, 3, 2, 0, 1, 0, 0⟩]
def actB_0_1 : List Vec12 := [⟨0, 1, 1, 1, 1, 1, 1, 0, 1, 3, 0, 1⟩, ⟨0, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1⟩, ⟨0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1⟩, ⟨0, 1, 3, 1, 1, 1, 2, 0, 1, 3, 0, 0⟩, ⟨0, 1, 3, 1, 1, 1, 2, 0, 2, 1, 1, 0⟩, ⟨0, 1, 3, 1, 1, 1, 2, 1, 0, 2, 1, 0⟩, ⟨0, 1, 3, 1, 1, 1, 2, 1, 1, 0, 2, 0⟩, ⟨0, 1, 3, 1, 1, 1, 3, 0, 1, 1, 0, 1⟩, ⟨0, 1, 3, 1, 1, 1, 3, 1, 0, 0, 1, 1⟩, ⟨0, 1, 3, 1, 2, 1, 3, 1, 1, 1, 0, 0⟩]
def actB_0_2 : List Vec12 := [⟨0, 2, 1, 1, 1, 1, 1, 0, 0, 5, 0, 0⟩, ⟨0, 2, 1, 1, 1, 1, 1, 0, 1, 3, 1, 0⟩, ⟨0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 2, 0⟩, ⟨0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0⟩, ⟨0, 2, 1, 1, 1, 1, 1, 1, 1, 0, 3, 0⟩, ⟨0, 2, 3, 1, 1, 1, 3, 0, 0, 3, 0, 0⟩, ⟨0, 2, 3, 1, 1, 1, 3, 0, 1, 1, 1, 0⟩, ⟨0, 2, 3, 1, 1, 1, 3, 1, 0, 0, 2, 0⟩]
def actB_0_3 : List Vec12 := [⟨0, 3, 1, 1, 1, 1, 3, 0, 0, 1, 1, 1⟩]
def actB_0_4 : List Vec12 := [⟨0, 4, 1, 1, 1, 1, 3, 0, 0, 1, 2, 0⟩]
def actB_1_0 : List Vec12 := [⟨1, 0, 1, 1, 0, 3, 2, 0, 3, 1, 0, 0⟩, ⟨1, 0, 1, 1, 0, 3, 2, 1, 1, 2, 0, 0⟩, ⟨1, 0, 1, 1, 0, 3, 2, 1, 2, 0, 1, 0⟩, ⟨1, 0, 1, 1, 0, 3, 2, 2, 0, 1, 1, 0⟩, ⟨1, 0, 1, 1, 1, 3, 3, 2, 1, 0, 0, 0⟩, ⟨1, 0, 3, 1, 1, 1, 1, 0, 3, 2, 0, 0⟩, ⟨1, 0, 3, 1, 1, 1, 1, 0, 4, 0, 1, 0⟩, ⟨1, 0, 3, 1, 1, 1, 1, 1, 1, 3, 0, 0⟩, ⟨1, 0, 3, 1, 1, 1, 1, 1, 2, 1, 1, 0⟩, ⟨1, 0, 3, 1, 1, 1, 1, 2, 0, 2, 1, 0⟩, ⟨1, 0, 3, 1, 1, 1, 1, 2, 1, 0, 2, 0⟩, ⟨1, 0, 3, 1, 2, 1, 2, 1, 3, 0, 0, 0⟩, ⟨1, 0, 3, 1, 2, 1, 2, 2, 1, 1, 0, 0⟩, ⟨1, 0, 3, 1, 2, 1, 2, 3, 0, 0, 1, 0⟩, ⟨1, 0, 3, 3, 0, 1, 2, 0, 3, 1, 0, 0⟩, ⟨1, 0, 3, 3, 0, 1, 2, 1, 1, 2, 0, 0⟩, ⟨1, 0, 3, 3, 0, 1, 2, 1, 2, 0, 1, 0⟩, ⟨1, 0, 3, 3, 0, 1, 2, 2, 0, 1, 1, 0⟩, ⟨1, 0, 3, 3, 1, 1, 3, 2, 1, 0, 0, 0⟩]
def actB_1_1 : List Vec12 := [⟨1, 1, 1, 1, 0, 3, 3, 0, 2, 1, 0, 0⟩, ⟨1, 1, 1, 1, 0, 3, 3, 1, 0, 2, 0, 0⟩, ⟨1, 1, 1, 1, 0, 3, 3, 1, 1, 0, 1, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 0, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 3, 0, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 1, 0, 3, 0, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 2, 1⟩, ⟨1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 0, 0⟩, ⟨1, 1, 3, 1, 1, 1, 2, 0, 3, 0, 1, 0⟩, ⟨1, 1, 3, 1, 1, 1, 2, 1, 0, 3, 0, 0⟩, ⟨1, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 0⟩, ⟨1, 1, 3, 1, 1, 1, 2, 2, 0, 0, 2, 0⟩, ⟨1, 1, 3, 1, 1, 1, 3, 0, 2, 0, 0, 1⟩, ⟨1, 1, 3, 1, 1, 1, 3, 1, 0, 1, 0, 1⟩, ⟨1, 1, 3, 1, 2, 1, 3, 1, 2, 0, 0, 0⟩, ⟨1, 1, 3, 1, 2, 1, 3, 2, 0, 1, 0, 0⟩, ⟨1, 1, 3, 3, 0, 1, 3, 0, 2, 1, 0, 0⟩, ⟨1, 1, 3, 3, 0, 1, 3, 1, 0, 2, 0, 0⟩, ⟨1, 1, 3, 3, 0, 1, 3, 1, 1, 0, 1, 0⟩]
def actB_1_2 : List Vec12 := [⟨1, 2, 1, 1, 1, 1, 1, 0, 1, 4, 0, 0⟩, ⟨1, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 0⟩, ⟨1, 2, 1, 1, 1, 1, 1, 0, 3, 0, 2, 0⟩, ⟨1, 2, 1, 1, 1, 1, 1, 1, 0, 3, 1, 0⟩, ⟨1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0⟩, ⟨1, 2, 1, 1, 1, 1, 1, 2, 0, 0, 3, 0⟩, ⟨1, 2, 3, 1, 0, 1, 2, 0, 0, 3, 1, 0⟩, ⟨1, 2, 3, 1, 0, 1, 2, 0, 1, 1, 2, 0⟩, ⟨1, 2, 3, 1, 0, 1, 2, 1, 0, 0, 3, 0⟩, ⟨1, 2, 3, 1, 1, 1, 3, 0, 1, 2, 0, 0⟩, ⟨1, 2, 3, 1, 1, 1, 3, 0, 2, 0, 1, 0⟩, ⟨1, 2, 3, 1, 1, 1, 3, 1, 0, 1, 1, 0⟩]
def actB_1_3 : List Vec12 := [⟨1, 3, 1, 1, 1, 1, 3, 0, 0, 2, 0, 1⟩, ⟨1, 3, 1, 1, 1, 1, 3, 0, 1, 0, 1, 1⟩, ⟨1, 3, 3, 1, 1, 1, 5, 0, 0, 0, 0, 1⟩]
def actB_1_4 : List Vec12 := [⟨1, 4, 1, 1, 1, 1, 3, 0, 0, 2, 1, 0⟩, ⟨1, 4, 1, 1, 1, 1, 3, 0, 1, 0, 2, 0⟩, ⟨1, 4, 3, 1, 1, 1, 5, 0, 0, 0, 1, 0⟩]
def actB_2_0 : List Vec12 := [⟨2, 0, 1, 1, 0, 3, 2, 1, 2, 1, 0, 0⟩, ⟨2, 0, 1, 1, 1, 3, 3, 3, 0, 0, 0, 0⟩, ⟨2, 0, 3, 1, 1, 1, 1, 0, 4, 1, 0, 0⟩, ⟨2, 0, 3, 1, 1, 1, 1, 1, 2, 2, 0, 0⟩, ⟨2, 0, 3, 1, 1, 1, 1, 1, 3, 0, 1, 0⟩, ⟨2, 0, 3, 1, 1, 1, 1, 2, 0, 3, 0, 0⟩, ⟨2, 0, 3, 1, 1, 1, 1, 2, 1, 1, 1, 0⟩, ⟨2, 0, 3, 1, 1, 1, 1, 3, 0, 0, 2, 0⟩, ⟨2, 0, 3, 1, 2, 1, 2, 3, 0, 1, 0, 0⟩, ⟨2, 0, 3, 3, 0, 1, 2, 1, 2, 1, 0, 0⟩, ⟨2, 0, 3, 3, 1, 1, 3, 3, 0, 0, 0, 0⟩]
def actB_2_1 : List Vec12 := [⟨2, 1, 1, 1, 0, 3, 3, 1, 1, 1, 0, 0⟩, ⟨2, 1, 1, 1, 1, 1, 1, 0, 3, 1, 0, 1⟩, ⟨2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1⟩, ⟨2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1⟩, ⟨2, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1⟩, ⟨2, 1, 3, 1, 1, 1, 2, 0, 3, 1, 0, 0⟩, ⟨2, 1, 3, 1, 1, 1, 2, 1, 1, 2, 0, 0⟩, ⟨2, 1, 3, 1, 1, 1, 2, 1, 2, 0, 1, 0⟩, ⟨2, 1, 3, 1, 1, 1, 2, 2, 0, 1, 1, 0⟩, ⟨2, 1, 3, 1, 1, 1, 3, 1, 1, 0, 0, 1⟩, ⟨2, 1, 3, 3, 0, 1, 3, 1, 1, 1, 0, 0⟩]
def actB_2_2 : List Vec12 := [⟨2, 2, 1, 1, 1, 1, 1, 0, 2, 3, 0, 0⟩, ⟨2, 2, 1, 1, 1, 1, 1, 0, 3, 1, 1, 0⟩, ⟨2, 2, 1, 1, 1, 1, 1, 1, 0, 4, 0, 0⟩, ⟨2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0⟩, ⟨2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 0⟩, ⟨2, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 0⟩, ⟨2, 2, 3, 1, 0, 1, 2, 1, 0, 1, 2, 0⟩, ⟨2, 2, 3, 1, 1, 1, 3, 0, 2, 1, 0, 0⟩, ⟨2, 2, 3, 1, 1, 1, 3, 1, 0, 2, 0, 0⟩, ⟨2, 2, 3, 1, 1, 1, 3, 1, 1, 0, 1, 0⟩]
def actB_2_3 : List Vec12 := [⟨2, 3, 1, 1, 1, 1, 3, 0, 1, 1, 0, 1⟩, ⟨2, 3, 1, 1, 1, 1, 3, 1, 0, 0, 1, 1⟩]
def actB_2_4 : List Vec12 := [⟨2, 4, 1, 1, 1, 1, 3, 0, 0, 3, 0, 0⟩, ⟨2, 4, 1, 1, 1, 1, 3, 0, 1, 1, 1, 0⟩, ⟨2, 4, 1, 1, 1, 1, 3, 1, 0, 0, 2, 0⟩, ⟨2, 4, 3, 1, 1, 1, 5, 0, 0, 1, 0, 0⟩]
def actB_3_0 : List Vec12 := [⟨3, 0, 1, 1, 0, 3, 2, 1, 3, 0, 0, 0⟩, ⟨3, 0, 1, 1, 0, 3, 2, 2, 1, 1, 0, 0⟩, ⟨3, 0, 1, 1, 0, 3, 2, 3, 0, 0, 1, 0⟩, ⟨3, 0, 3, 1, 1, 1, 1, 0, 5, 0, 0, 0⟩, ⟨3, 0, 3, 1, 1, 1, 1, 1, 3, 1, 0, 0⟩, ⟨3, 0, 3, 1, 1, 1, 1, 2, 1, 2, 0, 0⟩, ⟨3, 0, 3, 1, 1, 1, 1, 2, 2, 0, 1, 0⟩, ⟨3, 0, 3, 1, 1, 1, 1, 3, 0, 1, 1, 0⟩, ⟨3, 0, 3, 1, 2, 1, 2, 3, 1, 0, 0, 0⟩, ⟨3, 0, 3, 3, 0, 1, 2, 1, 3, 0, 0, 0⟩, ⟨3, 0, 3, 3, 0, 1, 2, 2, 1, 1, 0, 0⟩, ⟨3, 0, 3, 3, 0, 1, 2, 3, 0, 0, 1, 0⟩]
def actB_3_1 : List Vec12 := [⟨3, 1, 1, 1, 0, 3, 3, 1, 2, 0, 0, 0⟩, ⟨3, 1, 1, 1, 0, 3, 3, 2, 0, 1, 0, 0⟩, ⟨3, 1, 1, 1, 1, 1, 1, 0, 4, 0, 0, 1⟩, ⟨3, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1⟩, ⟨3, 1, 1, 1, 1, 1, 1, 2, 0, 2, 0, 1⟩, ⟨3, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1⟩, ⟨3, 1, 3, 1, 1, 1, 2, 1, 2, 1, 0, 0⟩, ⟨3, 1, 3, 1, 1, 1, 2, 2, 0, 2, 0, 0⟩, ⟨3, 1, 3, 1, 1, 1, 2, 2, 1, 0, 1, 0⟩, ⟨3, 1, 3, 1, 1, 1, 3, 2, 0, 0, 0, 1⟩, ⟨3, 1, 3, 1, 2, 1, 3, 3, 0, 0, 0, 0⟩, ⟨3, 1, 3, 3, 0, 1, 3, 1, 2, 0, 0, 0⟩, ⟨3, 1, 3, 3, 0, 1, 3, 2, 0, 1, 0, 0⟩]
def actB_3_2 : List Vec12 := [⟨3, 2, 1, 1, 1, 1, 1, 0, 3, 2, 0, 0⟩, ⟨3, 2, 1, 1, 1, 1, 1, 0, 4, 0, 1, 0⟩, ⟨3, 2, 1, 1, 1, 1, 1, 1, 1, 3, 0, 0⟩, ⟨3, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0⟩, ⟨3, 2, 1, 1, 1, 1, 1, 2, 0, 2, 1, 0⟩, ⟨3, 2, 1, 1, 1, 1, 1, 2, 1, 0, 2, 0⟩, ⟨3, 2, 3, 1, 0, 1, 2, 0, 1, 3, 0, 0⟩, ⟨3, 2, 3, 1, 0, 1, 2, 0, 2, 1, 1, 0⟩, ⟨3, 2, 3, 1, 0, 1, 2, 1, 0, 2, 1, 0⟩, ⟨3, 2, 3, 1, 0, 1, 2, 1, 1, 0, 2, 0⟩, ⟨3, 2, 3, 1, 1, 1, 3, 0, 3, 0, 0, 0⟩, ⟨3, 2, 3, 1, 1, 1, 3, 1, 1, 1, 0, 0⟩, ⟨3, 2, 3, 1, 1, 1, 3, 2, 0, 0, 1, 0⟩]
def actB_3_3 : List Vec12 := [⟨3, 3, 1, 1, 1, 1, 3, 0, 2, 0, 0, 1⟩, ⟨3, 3, 1, 1, 1, 1, 3, 1, 0, 1, 0, 1⟩]
def actB_3_4 : List Vec12 := [⟨3, 4, 1, 1, 1, 1, 3, 0, 1, 2, 0, 0⟩, ⟨3, 4, 1, 1, 1, 1, 3, 0, 2, 0, 1, 0⟩, ⟨3, 4, 1, 1, 1, 1, 3, 1, 0, 1, 1, 0⟩, ⟨3, 4, 3, 1, 1, 1, 5, 0, 1, 0, 0, 0⟩]
def actB_3_5 : List Vec12 := [⟨3, 5, 1, 1, 1, 1, 5, 0, 0, 0, 0, 1⟩]
def actB_3_6 : List Vec12 := [⟨3, 6, 1, 1, 1, 1, 5, 0, 0, 0, 1, 0⟩]
def actB_4_0 : List Vec12 := [⟨4, 0, 1, 1, 0, 3, 2, 3, 0, 1, 0, 0⟩, ⟨4, 0, 3, 1, 1, 1, 1, 1, 4, 0, 0, 0⟩, ⟨4, 0, 3, 1, 1, 1, 1, 2, 2, 1, 0, 0⟩, ⟨4, 0, 3, 1, 1, 1, 1, 3, 0, 2, 0, 0⟩, ⟨4, 0, 3, 1, 1, 1, 1, 3, 1, 0, 1, 0⟩, ⟨4, 0, 3, 3, 0, 1, 2, 3, 0, 1, 0, 0⟩]
def actB_4_1 : List Vec12 := [⟨4, 1, 1, 1, 1, 1, 1, 1, 3, 0, 0, 1⟩, ⟨4, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 1⟩, ⟨4, 1, 1, 1, 1, 1, 1, 3, 0, 0, 1, 1⟩, ⟨4, 1, 3, 1, 1, 1, 2, 1, 3, 0, 0, 0⟩, ⟨4, 1, 3, 1, 1, 1, 2, 2, 1, 1, 0, 0⟩, ⟨4, 1, 3, 1, 1, 1, 2, 3, 0, 0, 1, 0⟩]
def actB_4_2 : List Vec12 := [⟨4, 2, 1, 1, 1, 1, 1, 0, 4, 1, 0, 0⟩, ⟨4, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0⟩, ⟨4, 2, 1, 1, 1, 1, 1, 1, 3, 0, 1, 0⟩, ⟨4, 2, 1, 1, 1, 1, 1, 2, 0, 3, 0, 0⟩, ⟨4, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0⟩, ⟨4, 2, 1, 1, 1, 1, 1, 3, 0, 0, 2, 0⟩, ⟨4, 2, 3, 1, 0, 1, 2, 1, 0, 3, 0, 0⟩, ⟨4, 2, 3, 1, 0, 1, 2, 1, 1, 1, 1, 0⟩, ⟨4, 2, 3, 1, 1, 1, 3, 1, 2, 0, 0, 0⟩, ⟨4, 2, 3, 1, 1, 1, 3, 2, 0, 1, 0, 0⟩]
def actB_4_3 : List Vec12 := [⟨4, 3, 1, 1, 1, 1, 3, 1, 1, 0, 0, 1⟩]
def actB_4_4 : List Vec12 := [⟨4, 4, 1, 1, 1, 1, 3, 0, 2, 1, 0, 0⟩, ⟨4, 4, 1, 1, 1, 1, 3, 1, 0, 2, 0, 0⟩, ⟨4, 4, 1, 1, 1, 1, 3, 1, 1, 0, 1, 0⟩, ⟨4, 4, 3, 1, 1, 1, 5, 1, 0, 0, 0, 0⟩]
def actB_4_6 : List Vec12 := [⟨4, 6, 1, 1, 1, 1, 5, 0, 0, 1, 0, 0⟩]
def actB_5_0 : List Vec12 := [⟨5, 0, 1, 1, 0, 3, 2, 3, 1, 0, 0, 0⟩, ⟨5, 0, 3, 1, 1, 1, 1, 2, 3, 0, 0, 0⟩, ⟨5, 0, 3, 1, 1, 1, 1, 3, 1, 1, 0, 0⟩, ⟨5, 0, 3, 1, 1, 1, 1, 4, 0, 0, 1, 0⟩, ⟨5, 0, 3, 3, 0, 1, 2, 3, 1, 0, 0, 0⟩]
def actB_5_1 : List Vec12 := [⟨5, 1, 1, 1, 0, 3, 3, 3, 0, 0, 0, 0⟩, ⟨5, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0, 1⟩, ⟨5, 1, 1, 1, 1, 1, 1, 3, 0, 1, 0, 1⟩, ⟨5, 1, 3, 1, 1, 1, 2, 2, 2, 0, 0, 0⟩, ⟨5, 1, 3, 1, 1, 1, 2, 3, 0, 1, 0, 0⟩, ⟨5, 1, 3, 3, 0, 1, 3, 3, 0, 0, 0, 0⟩]
def actB_5_2 : List Vec12 := [⟨5, 2, 1, 1, 1, 1, 1, 0, 5, 0, 0, 0⟩, ⟨5, 2, 1, 1, 1, 1, 1, 1, 3, 1, 0, 0⟩, ⟨5, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 0⟩, ⟨5, 2, 1, 1, 1, 1, 1, 2, 2, 0, 1, 0⟩, ⟨5, 2, 1, 1, 1, 1, 1, 3, 0, 1, 1, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 0, 3, 1, 0, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 1, 1, 2, 0, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 1, 2, 0, 1, 0⟩, ⟨5, 2, 3, 1, 0, 1, 2, 2, 0, 1, 1, 0⟩, ⟨5, 2, 3, 1, 1, 1, 3, 2, 1, 0, 0, 0⟩]
def actB_5_3 : List Vec12 := [⟨5, 3, 1, 1, 1, 1, 3, 2, 0, 0, 0, 1⟩]
def actB_5_4 : List Vec12 := [⟨5, 4, 1, 1, 1, 1, 3, 0, 3, 0, 0, 0⟩, ⟨5, 4, 1, 1, 1, 1, 3, 1, 1, 1, 0, 0⟩, ⟨5, 4, 1, 1, 1, 1, 3, 2, 0, 0, 1, 0⟩]
def actB_5_6 : List Vec12 := [⟨5, 6, 1, 1, 1, 1, 5, 0, 1, 0, 0, 0⟩]
def actB_6_0 : List Vec12 := [⟨6, 0, 3, 1, 1, 1, 1, 3, 2, 0, 0, 0⟩, ⟨6, 0, 3, 1, 1, 1, 1, 4, 0, 1, 0, 0⟩]
def actB_6_1 : List Vec12 := [⟨6, 1, 1, 1, 1, 1, 1, 3, 1, 0, 0, 1⟩, ⟨6, 1, 3, 1, 1, 1, 2, 3, 1, 0, 0, 0⟩]
def actB_6_2 : List Vec12 := [⟨6, 2, 1, 1, 1, 1, 1, 1, 4, 0, 0, 0⟩, ⟨6, 2, 1, 1, 1, 1, 1, 2, 2, 1, 0, 0⟩, ⟨6, 2, 1, 1, 1, 1, 1, 3, 0, 2, 0, 0⟩, ⟨6, 2, 1, 1, 1, 1, 1, 3, 1, 0, 1, 0⟩, ⟨6, 2, 3, 1, 0, 1, 2, 1, 2, 1, 0, 0⟩, ⟨6, 2, 3, 1, 1, 1, 3, 3, 0, 0, 0, 0⟩]
def actB_6_4 : List Vec12 := [⟨6, 4, 1, 1, 1, 1, 3, 1, 2, 0, 0, 0⟩, ⟨6, 4, 1, 1, 1, 1, 3, 2, 0, 1, 0, 0⟩]
def actB_6_6 : List Vec12 := [⟨6, 6, 1, 1, 1, 1, 5, 1, 0, 0, 0, 0⟩]
def actB_7_0 : List Vec12 := [⟨7, 0, 3, 1, 1, 1, 1, 4, 1, 0, 0, 0⟩]
def actB_7_1 : List Vec12 := [⟨7, 1, 1, 1, 1, 1, 1, 4, 0, 0, 0, 1⟩]
def actB_7_2 : List Vec12 := [⟨7, 2, 1, 1, 1, 1, 1, 2, 3, 0, 0, 0⟩, ⟨7, 2, 1, 1, 1, 1, 1, 3, 1, 1, 0, 0⟩, ⟨7, 2, 1, 1, 1, 1, 1, 4, 0, 0, 1, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 1, 3, 0, 0, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 2, 1, 1, 0, 0⟩, ⟨7, 2, 3, 1, 0, 1, 2, 3, 0, 0, 1, 0⟩]
def actB_7_4 : List Vec12 := [⟨7, 4, 1, 1, 1, 1, 3, 2, 1, 0, 0, 0⟩]
def actB_8_0 : List Vec12 := [⟨8, 0, 3, 1, 1, 1, 1, 5, 0, 0, 0, 0⟩]
def actB_8_2 : List Vec12 := [⟨8, 2, 1, 1, 1, 1, 1, 3, 2, 0, 0, 0⟩, ⟨8, 2, 1, 1, 1, 1, 1, 4, 0, 1, 0, 0⟩, ⟨8, 2, 3, 1, 0, 1, 2, 3, 0, 1, 0, 0⟩]
def actB_8_4 : List Vec12 := [⟨8, 4, 1, 1, 1, 1, 3, 3, 0, 0, 0, 0⟩]
def actB_9_2 : List Vec12 := [⟨9, 2, 1, 1, 1, 1, 1, 4, 1, 0, 0, 0⟩, ⟨9, 2, 3, 1, 0, 1, 2, 3, 1, 0, 0, 0⟩]
def actB_9_3 : List Vec12 := [⟨9, 3, 3, 1, 0, 1, 3, 3, 0, 0, 0, 0⟩]
def actB_10_2 : List Vec12 := [⟨10, 2, 1, 1, 1, 1, 1, 5, 0, 0, 0, 0⟩]

def actBucket (c0 c1 : ℕ) : List Vec12 :=
  match c0, c1 with
  | 0, 0 => actB_0_0
  | 0, 1 => actB_0_1
  | 0, 2 => actB_0_2
  | 0, 3 => actB_0_3
  | 0, 4 => actB_0_4
  | 1, 0 => actB_1_0
  | 1, 1 => actB_1_1
  | 1, 2 => actB_1_2
  | 1, 3 => actB_1_3
  | 1, 4 => actB_1_4
  | 2, 0 => actB_2_0
  | 2, 1 => actB_2_1
  | 2, 2 => actB_2_2
  | 2, 3 => actB_2_3
  | 2, 4 => actB_2_4
  | 3, 0 => actB_3_0
  | 3, 1 => actB_3_1
  | 3, 2 => actB_3_2
  | 3, 3 => actB_3_3
  | 3, 4 => actB_3_4
  | 3, 5 => actB_3_5
  | 3, 6 => actB_3_6
  | 4, 0 => actB_4_0
  | 4, 1 => actB_4_1
  | 4, 2 => actB_4_2
  | 4, 3 => actB_4_3
  | 4, 4 => actB_4_4
  | 4, 6 => actB_4_6
  | 5, 0 => actB_5_0
  | 5, 1 => actB_5_1
  | 5, 2 => actB_5_2
  | 5, 3 => actB_5_3
  | 5, 4 => actB_5_4
  | 5, 6 => actB_5_6
  | 6, 0 => actB_6_0
  | 6, 1 => actB_6_1
  | 6, 2 => actB_6_2
  | 6, 4 => actB_6_4
  | 6, 6 => actB_6_6
  | 7, 0 => actB_7_0
  | 7, 1 => actB_7_1
  | 7, 2 => actB_7_2
  | 7, 4 => actB_7_4
  | 8, 0 => actB_8_0
  | 8, 2 => actB_8_2
  | 8, 4 => actB_8_4
  | 9, 2 => actB_9_2
  | 9, 3 => actB_9_3
  | 10, 2 => actB_10_2
  | _, _ => []

def allActBuckets : List (List Vec12) := [
  actB_0_0, actB_0_1, actB_0_2, actB_0_3, actB_0_4, actB_1_0, actB_1_1, actB_1_2, actB_1_3, actB_1_4, actB_2_0, actB_2_1, actB_2_2, actB_2_3, actB_2_4, actB_3_0, actB_3_1, actB_3_2, actB_3_3, actB_3_4, actB_3_5, actB_3_6, actB_4_0, actB_4_1, actB_4_2, actB_4_3, actB_4_4, actB_4_6, actB_5_0, actB_5_1, actB_5_2, actB_5_3, actB_5_4, actB_5_6, actB_6_0, actB_6_1, actB_6_2, actB_6_4, actB_6_6, actB_7_0, actB_7_1, actB_7_2, actB_7_4, actB_8_0, actB_8_2, actB_8_4, actB_9_2, actB_9_3, actB_10_2
]

def inActive (m : Vec12) : Bool := (actBucket m.c0 m.c1).contains m

def c1_nat (m w : Vec12) : ℕ :=
  if m.c1 == w.c1 && m.c2 == w.c2 && m.c3 == w.c3 && m.c4 == w.c4 &&
     m.c5 == w.c5 && m.c6 == w.c6 && m.c11 == w.c11 &&
     w.c7 ≤ m.c7 && m.c10 ≤ w.c10 &&
     m.c7 + m.c8 + m.c9 + m.c10 == w.c7 + w.c8 + w.c9 + w.c10 then
    (List.range (w.c8 + 1)).foldl (fun acc a8 =>
      (List.range (w.c9 + 1)).foldl (fun acc2 a9 =>
        let b8 := w.c8 - a8
        let c9 := w.c9 - a9
        if w.c7 + a8 + a9 ≤ m.c7 && b8 ≤ m.c8 && c9 ≤ m.c9 &&
           w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 ==
             m.c0 + 2 * m.c6 + m.c8 + 2 * m.c9 + 3 * m.c10 then
          acc2 + Nat.choose m.c7 w.c7 * Nat.choose (m.c7 - w.c7) a8 *
            Nat.choose (m.c7 - w.c7 - a8) a9 * Nat.choose m.c8 b8 * Nat.choose m.c9 c9
        else acc2) acc) 0
  else 0

def c2_nat (m w : Vec12) : ℕ :=
  if m.c7 == w.c7 && m.c9 == w.c9 &&
     w.c3 ≤ m.c3 && w.c4 ≤ m.c4 && w.c5 ≤ m.c5 &&
     w.c6 ≤ m.c6 && w.c10 ≤ m.c10 &&
     (m.c6 - w.c6) + m.c8 == w.c8 &&
     (m.c10 - w.c10) + m.c11 == w.c11 then
    let f0 := m.c3 - w.c3
    let g0 := m.c4 - w.c4
    let base := Nat.choose m.c3 w.c3 * Nat.choose m.c4 w.c4 *
                Nat.choose m.c6 w.c6 * Nat.choose m.c10 w.c10
    (List.range (w.c2 + 1)).foldl (fun acc h2 =>
      let e2 := w.c2 - h2
      if w.c5 + h2 ≤ m.c5 && e2 ≤ m.c2 then
        let h0 := m.c5 - w.c5 - h2
        let e0 := m.c2 - e2
        if m.c0 + e0 + 2 * f0 + 3 * g0 + 3 * h0 + 2 * h2 == w.c1 &&
           w.c0 + e2 + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 ==
             m.c1 + m.c2 + m.c3 + m.c4 + 2 * m.c5 + 2 * m.c7 + m.c8 + m.c11 then
          acc + base * Nat.choose m.c2 e2 * Nat.choose m.c5 w.c5 * Nat.choose (m.c5 - w.c5) h2
        else acc
      else acc) 0
  else 0

def checkW1Keys : Bool :=
  allW1Buckets.all fun t => t.2.2.all fun w => w.c1 == t.1 && w.c6 == t.2.1 && 5 ≤ w.c0 && w.c0 ≤ 20

def checkW2Bounds : Bool :=
  certW2.all fun w => 5 ≤ w.c0 && w.c0 ≤ 20

def checkActive : Bool :=
  allActBuckets.all fun bucket =>
    bucket.all fun m =>
      let s1 := (w1Bucket m.c1 m.c6).foldl (fun acc w => acc + c1_nat m w) 0
      let s2 := certW2.foldl (fun acc w => acc + c2_nat m w) 0
      (s1 + s2) % 2 == if m == targetVec then 1 else 0

def checkPre1 : Bool :=
  certW1.all fun w =>
    (List.range (w.c8 + 1)).all fun a8 =>
      (List.range (w.c9 + 1)).all fun a9 =>
        (List.range (w.c10 + 1)).all fun a10 =>
          (List.range (w.c10 - a10 + 1)).all fun b10 =>
            (List.range (w.c10 - a10 - b10 + 1)).all fun c10 =>
              let d10 := w.c10 - a10 - b10 - c10
              let b8 := w.c8 - a8
              let c9 := w.c9 - a9
              let m7 := w.c7 + a8 + a9 + a10
              let m8 := b8 + b10
              let m9 := c9 + c10
              let lhs := w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9
              let rhs := 2 * w.c6 + m8 + 2 * m9 + 3 * d10
              if rhs ≤ lhs then
                let m : Vec12 := ⟨lhs - rhs, w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, m7, m8, m9, d10, w.c11⟩
                if c1_nat m w % 2 == 1 then inActive m else true
              else true

def checkPre2 : Bool :=
  certW2.all fun w =>
    (List.range (w.c2 + 1)).all fun h2 =>
      let e2 := w.c2 - h2
      (List.range (w.c1 / 3 + 1)).all fun h0 =>
        (List.range (w.c1 / 3 + 1)).all fun g0 =>
          (List.range (w.c1 / 2 + 1)).all fun f0 =>
            (List.range (w.c1 + 1)).all fun e0 =>
              let used := e0 + 2 * f0 + 3 * g0 + 3 * h0 + 2 * h2
              if used ≤ w.c1 then
                let m0 := w.c1 - used
                (List.range (w.c8 + 1)).all fun p8 =>
                  (List.range (w.c11 + 1)).all fun r11 =>
                    let m2 := e0 + e2
                    let m3 := f0 + w.c3
                    let m4 := g0 + w.c4
                    let m5 := h0 + h2 + w.c5
                    let m6 := w.c6 + p8
                    let m8 := w.c8 - p8
                    let m10 := w.c10 + r11
                    let m11 := w.c11 - r11
                    let lhs := w.c0 + e2 + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10
                    let rhs := m2 + m3 + m4 + 2 * m5 + 2 * w.c7 + m8 + m11
                    if rhs ≤ lhs then
                      let m : Vec12 := ⟨m0, lhs - rhs, m2, m3, m4, m5, m6, w.c7, m8, w.c9, m10, m11⟩
                      if c2_nat m w % 2 == 1 then inActive m else true
                    else true
              else true

def listNodup {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | a :: t => !t.contains a && listNodup t

def checkW1Nodup : Bool :=
  listNodup (allW1Buckets.map fun t => (t.1, t.2.1))

theorem test_checkW1Keys : checkW1Keys = true := by decide
theorem test_checkW1Nodup : checkW1Nodup = true := by decide
theorem test_checkW2Bounds : checkW2Bounds = true := by decide
theorem test_targetInActive : inActive targetVec = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem test_checkActive : checkActive = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem test_checkPre1 : checkPre1 = true := by decide
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem test_checkPre2 : checkPre2 = true := by decide

lemma list_foldl_add_init {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

lemma list_foldl_add_zero {α : Type*} (L : List α) (f : α → ℕ) :
    L.foldl (fun acc x => acc + f x) 0 = (L.map f).sum := by
  rw [list_foldl_add_init, zero_add]

lemma list_foldl_ite_init {α : Type*} (L : List α) (p : α → Bool) (f : α → ℕ) (init : ℕ) :
    L.foldl (fun acc x => if p x then acc + f x else acc) init =
      init + (L.map fun x => if p x then f x else 0).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih] <;> omega

lemma list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma exists_mem_of_map_sum_ne_zero {α : Type*} {L : List α} {f : α → ℕ}
    (h : (L.map f).sum ≠ 0) : ∃ x ∈ L, f x ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  exact List.sum_eq_zero fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hall x hx

lemma c1_nat_eq_zero_of_ne (m w : Vec12) (h : w.c1 ≠ m.c1 ∨ w.c6 ≠ m.c6) : c1_nat m w = 0 := by
  unfold c1_nat
  have hcond : (m.c1 == w.c1 && m.c2 == w.c2 && m.c3 == w.c3 && m.c4 == w.c4 &&
      m.c5 == w.c5 && m.c6 == w.c6 && m.c11 == w.c11 &&
      w.c7 ≤ m.c7 && m.c10 ≤ w.c10 &&
      m.c7 + m.c8 + m.c9 + m.c10 == w.c7 + w.c8 + w.c9 + w.c10) = false := by
    rcases h with h1 | h6
    · simp [beq_eq_false_iff_ne.mpr h1.symm]
    · simp [beq_eq_false_iff_ne.mpr h6.symm]
  rw [if_neg (by simp [hcond])]

lemma sum_buckets_eq_lookup (m : Vec12) (bs : List (ℕ × ℕ × List Vec12))
    (hkeys : ∀ t ∈ bs, ∀ w ∈ t.2.2, w.c1 = t.1 ∧ w.c6 = t.2.1)
    (hnodup : (bs.map fun t => (t.1, t.2.1)).Nodup) :
    (((bs.map fun t => t.2.2).flatten).map (c1_nat m)).sum =
      ((lookupW1 m.c1 m.c6 bs).map (c1_nat m)).sum := by
  induction bs with
  | nil => simp [lookupW1]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, L⟩
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, lookupW1]
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hL : ∀ w ∈ L, w.c1 = a ∧ w.c6 = b := hkeys (a, b, L) (List.mem_cons_self)
    have htl_keys : ∀ t ∈ tl, ∀ w ∈ t.2.2, w.c1 = t.1 ∧ w.c6 = t.2.1 :=
      fun t ht => hkeys t (List.mem_cons_of_mem _ ht)
    by_cases hab : m.c1 = a ∧ m.c6 = b
    · have hbeq : (m.c1 == a && m.c6 == b) = true := by simp [hab.1, hab.2]
      rw [if_pos hbeq]
      have htl_zero : (((tl.map fun t => t.2.2).flatten).map (c1_nat m)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        rw [List.mem_flatten] at hw
        obtain ⟨L', hL'mem, hwL'⟩ := hw
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL'mem
        have hwt := htl_keys t ht w hwL'
        have hne : (t.1, t.2.1) ≠ (a, b) := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
        apply c1_nat_eq_zero_of_ne
        rw [hwt.1, hwt.2, hab.1, hab.2]
        by_contra hnot
        push Not at hnot
        exact hne (Prod.ext hnot.1 hnot.2)
      rw [htl_zero, add_zero]
    · have hbeq : (m.c1 == a && m.c6 == b) = false := by
        by_contra h
        have h' : (m.c1 == a && m.c6 == b) = true := Bool.eq_true_of_not_eq_false h
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        exact hab h'
      rw [if_neg (by simp [hbeq])]
      have hL_zero : (L.map (c1_nat m)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        have hwt := hL w hw
        apply c1_nat_eq_zero_of_ne
        rw [hwt.1, hwt.2]
        by_contra hnot; push Not at hnot; exact hab ⟨hnot.1.symm, hnot.2.symm⟩
      rw [hL_zero, zero_add]
      exact ih htl_keys hnodup.2

lemma allW1Buckets_keys : ∀ t ∈ allW1Buckets, ∀ w ∈ t.2.2,
    w.c1 = t.1 ∧ w.c6 = t.2.1 ∧ 5 ≤ w.c0 ∧ w.c0 ≤ 20 := by
  have h := test_checkW1Keys
  unfold checkW1Keys at h
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro t ht w hw
  have htw := h t ht w hw
  exact ⟨htw.1.1.1, htw.1.1.2, htw.1.2, htw.2⟩

lemma certW1_c0_bounds : ∀ w ∈ certW1, 5 ≤ w.c0 ∧ w.c0 ≤ 20 := by
  intro w hw
  unfold certW1 at hw
  rw [List.mem_flatten] at hw
  obtain ⟨L, hL, hwL⟩ := hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL
  have h := allW1Buckets_keys t ht w hwL
  exact ⟨h.2.2.1, h.2.2.2⟩

lemma certW2_c0_bounds : ∀ w ∈ certW2, 5 ≤ w.c0 ∧ w.c0 ≤ 20 := by
  have h := test_checkW2Bounds
  unfold checkW2Bounds at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

lemma listNodup_imp_nodup {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ L : List α, listNodup L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodup_imp_nodup t h.2⟩
    intro hmem
    have hct : t.contains a = true := List.contains_iff_mem.mpr hmem
    rw [hct] at h; exact Bool.noConfusion h.1

lemma allW1Buckets_nodup : (allW1Buckets.map fun t => (t.1, t.2.1)).Nodup := by
  have h := test_checkW1Nodup
  unfold checkW1Nodup at h
  exact listNodup_imp_nodup _ h

lemma sum_certW1_eq_bucket (m : Vec12) :
    (certW1.map (c1_nat m)).sum = ((w1Bucket m.c1 m.c6).map (c1_nat m)).sum :=
  sum_buckets_eq_lookup m allW1Buckets
    (fun t ht w hw => let h := allW1Buckets_keys t ht w hw; ⟨h.1, h.2.1⟩)
    allW1Buckets_nodup

lemma actBucket_mem_allActBuckets {c0 c1 : ℕ} {m : Vec12} (hm : m ∈ actBucket c0 c1) :
    actBucket c0 c1 ∈ allActBuckets := by
  unfold actBucket at hm ⊢
  split at hm
  all_goals first
    | exact absurd hm List.not_mem_nil
    | simp only [allActBuckets, List.mem_cons, true_or, or_true]

lemma c1_nat_odd_mem_active (m w : Vec12) (hw : w ∈ certW1) (hodd : c1_nat m w % 2 = 1) :
    inActive m = true := by
  have hne : c1_nat m w ≠ 0 := by omega
  unfold c1_nat at hne
  split_ifs at hne with houter
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houter
    rcases houter with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc11⟩, h7le⟩, h10le⟩, hsum⟩
    have hrew : ∀ acc a8,
        (List.range (w.c9 + 1)).foldl (fun acc2 a9 =>
          let b8 := w.c8 - a8
          let c9 := w.c9 - a9
          if (w.c7 + a8 + a9 ≤ m.c7 && b8 ≤ m.c8 && c9 ≤ m.c9 &&
              w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 ==
                m.c0 + 2 * m.c6 + m.c8 + 2 * m.c9 + 3 * m.c10) = true then
            acc2 + Nat.choose m.c7 w.c7 * Nat.choose (m.c7 - w.c7) a8 *
              Nat.choose (m.c7 - w.c7 - a8) a9 * Nat.choose m.c8 b8 * Nat.choose m.c9 c9
          else acc2) acc =
        acc + ((List.range (w.c9 + 1)).map fun a9 =>
          let b8 := w.c8 - a8
          let c9 := w.c9 - a9
          if (w.c7 + a8 + a9 ≤ m.c7 && b8 ≤ m.c8 && c9 ≤ m.c9 &&
              w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 ==
                m.c0 + 2 * m.c6 + m.c8 + 2 * m.c9 + 3 * m.c10) = true then
            Nat.choose m.c7 w.c7 * Nat.choose (m.c7 - w.c7) a8 *
              Nat.choose (m.c7 - w.c7 - a8) a9 * Nat.choose m.c8 b8 * Nat.choose m.c9 c9
          else 0).sum := fun acc a8 => list_foldl_ite_init _ _ _ acc
    simp_rw [hrew] at hne
    rw [list_foldl_add_zero] at hne
    obtain ⟨a8, ha8, hne8⟩ := exists_mem_of_map_sum_ne_zero hne
    obtain ⟨a9, ha9, hne9⟩ := exists_mem_of_map_sum_ne_zero hne8
    rw [List.mem_range] at ha8 ha9
    split_ifs at hne9 with hinner
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hinner
      rcases hinner with ⟨⟨⟨h7a, hb8le⟩, hc9le⟩, hdeg⟩
      set b8 := w.c8 - a8
      set c9 := w.c9 - a9
      set a10 := m.c7 - (w.c7 + a8 + a9)
      set b10 := m.c8 - b8
      set c10 := m.c9 - c9
      have hpre := test_checkPre1
      unfold checkPre1 at hpre
      simp only [List.all_eq_true] at hpre
      have hstep := hpre w hw
        a8 (List.mem_range.mpr ha8)
        a9 (List.mem_range.mpr ha9)
        a10 (List.mem_range.mpr (by omega))
        b10 (List.mem_range.mpr (by omega))
        c10 (List.mem_range.mpr (by omega))
      have hd10 : w.c10 - a10 - b10 - c10 = m.c10 := by omega
      have hm7 : w.c7 + a8 + a9 + a10 = m.c7 := by omega
      have hm8 : b8 + b10 = m.c8 := by omega
      have hm9 : c9 + c10 = m.c9 := by omega
      have hrhs : 2 * w.c6 + (b8 + b10) + 2 * (c9 + c10) + 3 * (w.c10 - a10 - b10 - c10) ≤
          w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 := by omega
      have hm0 : w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 -
          (2 * w.c6 + (b8 + b10) + 2 * (c9 + c10) + 3 * (w.c10 - a10 - b10 - c10)) = m.c0 := by omega
      have hvec : (⟨w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 -
          (2 * w.c6 + (b8 + b10) + 2 * (c9 + c10) + 3 * (w.c10 - a10 - b10 - c10)),
          w.c1, w.c2, w.c3, w.c4, w.c5, w.c6,
          w.c7 + a8 + a9 + a10, b8 + b10, c9 + c10, w.c10 - a10 - b10 - c10, w.c11⟩ : Vec12) = m := by
        cases m; simp_all
      rw [if_pos hrhs] at hstep
      change (if (c1_nat ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ w % 2 == 1) = true then inActive _ else true) = true at hstep
      rw [hvec, if_pos (by simp [hodd])] at hstep
      exact hstep
    · exact absurd rfl hne9
  · exact absurd rfl hne

lemma c2_nat_odd_mem_active (m w : Vec12) (hw : w ∈ certW2) (hodd : c2_nat m w % 2 = 1) :
    inActive m = true := by
  have hne : c2_nat m w ≠ 0 := by omega
  unfold c2_nat at hne
  split_ifs at hne with houter
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at houter
    rcases houter with ⟨⟨⟨⟨⟨⟨⟨⟨hc7, hc9⟩, h3le⟩, h4le⟩, h5le⟩, h6le⟩, h10le⟩, h8eq⟩, h11eq⟩
    have hfold : ∀ (L : List ℕ) (p q : ℕ → Bool) (f : ℕ → ℕ),
        L.foldl (fun acc x => if p x then if q x then acc + f x else acc else acc) 0 =
        (L.map fun x => if (p x && q x) = true then f x else 0).sum := by
      intro L p q f
      have hfn : (fun acc x => if p x = true then if q x = true then acc + f x else acc else acc) =
          (fun acc x => if (p x && q x) = true then acc + f x else acc) := by
        funext acc x; cases p x <;> cases q x <;> rfl
      rw [hfn, list_foldl_ite_init, zero_add]
    rw [hfold] at hne
    obtain ⟨h2, hh2, hne2⟩ := exists_mem_of_map_sum_ne_zero hne
    rw [List.mem_range] at hh2
    split_ifs at hne2 with hinner
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hinner
      rcases hinner with ⟨⟨h5h2, he2le⟩, hdeg0, hdeg1⟩
      set e2 := w.c2 - h2
      set h0 := m.c5 - w.c5 - h2
      set e0 := m.c2 - e2
      set f0 := m.c3 - w.c3
      set g0 := m.c4 - w.c4
      set p8 := m.c6 - w.c6
      set r11 := m.c10 - w.c10
      have hpre := test_checkPre2
      unfold checkPre2 at hpre
      simp only [List.all_eq_true] at hpre
      have hstep := hpre w hw
        h2 (List.mem_range.mpr hh2)
        h0 (List.mem_range.mpr (by omega))
        g0 (List.mem_range.mpr (by omega))
        f0 (List.mem_range.mpr (by omega))
        e0 (List.mem_range.mpr (by omega))
      have hused : e0 + 2 * f0 + 3 * g0 + 3 * h0 + 2 * h2 ≤ w.c1 := by omega
      rw [if_pos hused] at hstep
      simp only [List.all_eq_true] at hstep
      have hstep2 := hstep p8 (List.mem_range.mpr (by omega)) r11 (List.mem_range.mpr (by omega))
      have hrhs : (e0 + e2) + (f0 + w.c3) + (g0 + w.c4) + 2 * (h0 + h2 + w.c5) + 2 * w.c7 +
          (w.c8 - p8) + (w.c11 - r11) ≤
          w.c0 + e2 + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 := by omega
      have hvec : (⟨w.c1 - (e0 + 2 * f0 + 3 * g0 + 3 * h0 + 2 * h2),
          w.c0 + e2 + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 -
            ((e0 + e2) + (f0 + w.c3) + (g0 + w.c4) + 2 * (h0 + h2 + w.c5) + 2 * w.c7 +
              (w.c8 - p8) + (w.c11 - r11)),
          e0 + e2, f0 + w.c3, g0 + w.c4, h0 + h2 + w.c5,
          w.c6 + p8, w.c7, w.c8 - p8, w.c9, w.c10 + r11, w.c11 - r11⟩ : Vec12) = m := by
        cases m; simp_all only [e2, h0, e0, f0, g0, p8, r11]; congr 1 <;> omega
      rw [if_pos hrhs] at hstep2
      change (if (c2_nat ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ w % 2 == 1) = true then inActive _ else true) = true at hstep2
      rw [hvec, if_pos (by simp [hodd])] at hstep2
      exact hstep2
    · exact absurd rfl hne2
  · exact absurd rfl hne

lemma dual_cert_sum_mod_two (m : Vec12) :
    ((certW1.map (c1_nat m)).sum + (certW2.map (c2_nat m)).sum) % 2 =
      if m = targetVec then 1 else 0 := by
  by_cases hact : inActive m = true
  · have hmem : m ∈ actBucket m.c0 m.c1 := by
      unfold inActive at hact; simpa [List.contains_iff_mem] using hact
    have hbm : actBucket m.c0 m.c1 ∈ allActBuckets := actBucket_mem_allActBuckets hmem
    have hchk := test_checkActive
    unfold checkActive at hchk
    simp only [List.all_eq_true, beq_iff_eq] at hchk
    have hm := hchk (actBucket m.c0 m.c1) hbm m hmem
    rw [list_foldl_add_zero, list_foldl_add_zero, ← sum_certW1_eq_bucket] at hm
    exact hm
  · have hnt : m ≠ targetVec := fun h => hact (h ▸ test_targetInActive)
    rw [if_neg hnt]
    have hlist_even : ∀ (L : List Vec12) (f : Vec12 → ℕ),
        (∀ w ∈ L, f w % 2 = 0) → (L.map f).sum % 2 = 0 := by
      intro L f hf
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hf a (List.mem_cons_self)
        have ht := ih (fun w hw => hf w (List.mem_cons_of_mem _ hw))
        omega
    have h1 : (certW1.map (c1_nat m)).sum % 2 = 0 := hlist_even certW1 (c1_nat m) fun w hw => by
      by_contra hne
      have hodd : c1_nat m w % 2 = 1 := by omega
      exact hact (c1_nat_odd_mem_active m w hw hodd)
    have h2 : (certW2.map (c2_nat m)).sum % 2 = 0 := hlist_even certW2 (c2_nat m) fun w hw => by
      by_contra hne
      have hodd : c2_nat m w % 2 = 1 := by omega
      exact hact (c2_nat_odd_mem_active m w hw hodd)
    omega

noncomputable section

def toVec12 (m : Fin 12 →₀ ℕ) : Vec12 :=
  ⟨m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, m 9, m 10, m 11⟩

def ofVec12 (v : Vec12) : Fin 12 →₀ ℕ :=
  Finsupp.single 0 v.c0 + Finsupp.single 1 v.c1 + Finsupp.single 2 v.c2 +
  Finsupp.single 3 v.c3 + Finsupp.single 4 v.c4 + Finsupp.single 5 v.c5 +
  Finsupp.single 6 v.c6 + Finsupp.single 7 v.c7 + Finsupp.single 8 v.c8 +
  Finsupp.single 9 v.c9 + Finsupp.single 10 v.c10 + Finsupp.single 11 v.c11

lemma ofVec12_apply (v : Vec12) :
    ofVec12 v 0 = v.c0 ∧ ofVec12 v 1 = v.c1 ∧ ofVec12 v 2 = v.c2 ∧ ofVec12 v 3 = v.c3 ∧
    ofVec12 v 4 = v.c4 ∧ ofVec12 v 5 = v.c5 ∧ ofVec12 v 6 = v.c6 ∧ ofVec12 v 7 = v.c7 ∧
    ofVec12 v 8 = v.c8 ∧ ofVec12 v 9 = v.c9 ∧ ofVec12 v 10 = v.c10 ∧ ofVec12 v 11 = v.c11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ofVec12, Finsupp.single_apply]

def shiftW1 (N : ℕ) (w : Vec12) : Fin 12 →₀ ℕ :=
  ofVec12 ⟨2 * N - w.c0, w.c1, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.c8, w.c9, w.c10, w.c11⟩

def shiftW2 (N : ℕ) (w : Vec12) : Fin 12 →₀ ℕ :=
  ofVec12 ⟨w.c1, 2 * N - w.c0, w.c2, w.c3, w.c4, w.c5, w.c6, w.c7, w.c8, w.c9, w.c10, w.c11⟩

lemma shiftW1_apply (N : ℕ) (w : Vec12) :
    shiftW1 N w 0 = 2 * N - w.c0 ∧ shiftW1 N w 1 = w.c1 ∧ shiftW1 N w 2 = w.c2 ∧
    shiftW1 N w 3 = w.c3 ∧ shiftW1 N w 4 = w.c4 ∧ shiftW1 N w 5 = w.c5 ∧
    shiftW1 N w 6 = w.c6 ∧ shiftW1 N w 7 = w.c7 ∧ shiftW1 N w 8 = w.c8 ∧
    shiftW1 N w 9 = w.c9 ∧ shiftW1 N w 10 = w.c10 ∧ shiftW1 N w 11 = w.c11 :=
  ofVec12_apply _

lemma shiftW2_apply (N : ℕ) (w : Vec12) :
    shiftW2 N w 0 = w.c1 ∧ shiftW2 N w 1 = 2 * N - w.c0 ∧ shiftW2 N w 2 = w.c2 ∧
    shiftW2 N w 3 = w.c3 ∧ shiftW2 N w 4 = w.c4 ∧ shiftW2 N w 5 = w.c5 ∧
    shiftW2 N w 6 = w.c6 ∧ shiftW2 N w 7 = w.c7 ∧ shiftW2 N w 8 = w.c8 ∧
    shiftW2 N w 9 = w.c9 ∧ shiftW2 N w 10 = w.c10 ∧ shiftW2 N w 11 = w.c11 :=
  ofVec12_apply _

lemma toVec12_eq_targetVec_iff (m : Fin 12 →₀ ℕ) : toVec12 m = targetVec ↔ m = oneVec := by
  constructor
  · intro h
    ext i; fin_cases i <;>
      simp [oneVec_apply] <;>
      first
      | exact congrArg Vec12.c0 h
      | exact congrArg Vec12.c1 h
      | exact congrArg Vec12.c2 h
      | exact congrArg Vec12.c3 h
      | exact congrArg Vec12.c4 h
      | exact congrArg Vec12.c5 h
      | exact congrArg Vec12.c6 h
      | exact congrArg Vec12.c7 h
      | exact congrArg Vec12.c8 h
      | exact congrArg Vec12.c9 h
      | exact congrArg Vec12.c10 h
      | exact congrArg Vec12.c11 h
  · rintro rfl
    simp [toVec12, targetVec, oneVec_apply]

lemma monomial_one_pow (d : Fin 12 →₀ ℕ) (n : ℕ) :
    (monomial d (1 : K2)) ^ n = monomial (n • d) 1 := by
  induction n with
  | zero => simp [monomial_zero']
  | succ n ih => rw [pow_succ, ih, monomial_mul, mul_one, add_smul, one_smul]

lemma add_pow_monomial (d₁ d₂ : Fin 12 →₀ ℕ) (n : ℕ) :
    (monomial d₁ (1 : K2) + monomial d₂ 1) ^ n =
      ∑ k ∈ Finset.range (n + 1), monomial (k • d₁ + (n - k) • d₂) ((Nat.choose n k : ℕ) : K2) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [monomial_one_pow, monomial_one_pow, monomial_mul, mul_one, ← map_natCast C, mul_comm,
    C_mul_monomial, mul_one]

lemma add3_pow_monomial (d₁ d₂ d₃ : Fin 12 →₀ ℕ) (n : ℕ) :
    (monomial d₁ (1 : K2) + monomial d₂ 1 + monomial d₃ 1) ^ n =
      ∑ k₃ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n - k₃ + 1),
        monomial ((n - k₃ - k₂) • d₁ + k₂ • d₂ + k₃ • d₃)
          ((Nat.choose n k₃ * Nat.choose (n - k₃) k₂ : ℕ) : K2) := by
  rw [add_comm (monomial d₁ (1 : K2) + monomial d₂ 1) (monomial d₃ 1), add_pow]
  refine Finset.sum_congr rfl fun k₃ _ => ?_
  rw [add_comm (monomial d₁ (1 : K2)) (monomial d₂ 1), add_pow_monomial, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [monomial_one_pow, monomial_mul, one_mul, ← map_natCast C, mul_comm _ (C _), C_mul_monomial]
  congr 1
  · abel
  · push_cast; ring

lemma add4_pow_monomial (d₁ d₂ d₃ d₄ : Fin 12 →₀ ℕ) (n : ℕ) :
    (monomial d₁ (1 : K2) + monomial d₂ 1 + monomial d₃ 1 + monomial d₄ 1) ^ n =
      ∑ a7 ∈ Finset.range (n + 1), ∑ a8 ∈ Finset.range (n - a7 + 1),
        ∑ a9 ∈ Finset.range (n - a7 - a8 + 1),
          monomial (a7 • d₁ + a8 • d₂ + a9 • d₃ + (n - a7 - a8 - a9) • d₄)
            ((Nat.choose n a7 * Nat.choose (n - a7) a8 * Nat.choose (n - a7 - a8) a9 : ℕ) : K2) := by
  rw [show monomial d₁ (1 : K2) + monomial d₂ 1 + monomial d₃ 1 + monomial d₄ 1 =
      monomial d₁ 1 + (monomial d₄ 1 + monomial d₃ 1 + monomial d₂ 1) by abel, add_pow]
  refine Finset.sum_congr rfl fun a7 _ => ?_
  rw [add3_pow_monomial, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a8 _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a9 _ => ?_
  rw [monomial_one_pow, monomial_mul, one_mul, ← map_natCast C, mul_comm _ (C _), C_mul_monomial]
  congr 1
  · abel
  · push_cast; ring

lemma sum_range_eq_ite {α : Type*} [AddCommMonoid α] (M t : ℕ) (f : ℕ → α)
    (h : ∀ x ∈ Finset.range (M + 1), x ≠ t → f x = 0) :
    ∑ x ∈ Finset.range (M + 1), f x = if t ≤ M then f t else 0 := by
  split_ifs with ht
  · rw [Finset.sum_eq_single t]
    · exact fun x hx hne => h x hx hne
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · exact Finset.sum_eq_zero fun x hx => h x hx (by have := Finset.mem_range.mp hx; omega)

lemma finsupp12_eq_iff (a b : Fin 12 →₀ ℕ) :
    a = b ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 ∧ a 5 = b 5 ∧
      a 6 = b 6 ∧ a 7 = b 7 ∧ a 8 = b 8 ∧ a 9 = b 9 ∧ a 10 = b 10 ∧ a 11 = b 11 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; ext i; fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.2

lemma deg1_explicit (m : Fin 12 →₀ ℕ) :
    deg1 m = m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10 := by
  unfold deg1; rw [fin12_sum]; dsimp [d1]; ring

lemma deg2_explicit (m : Fin 12 →₀ ℕ) :
    deg2 m = m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11 := by
  unfold deg2; rw [fin12_sum]; dsimp [d2]; ring

lemma clear1_raw_monomial (D : ℕ) (m : Fin 12 →₀ ℕ) :
    clear1_raw D (monomial m 1) = X 0 ^ (D - deg1 m) * ∏ i : Fin 12, psi1_num i ^ m i := by
  classical
  unfold clear1_raw
  rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    map_one, one_mul]

lemma clear2_raw_monomial (D : ℕ) (m : Fin 12 →₀ ℕ) :
    clear2_raw D (monomial m 1) = X 1 ^ (D - deg2 m) * ∏ i : Fin 12, psi2_num i ^ m i := by
  classical
  unfold clear2_raw
  rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    map_one, one_mul]

lemma c1_nat_cast (m : Fin 12 →₀ ℕ) (w : Vec12) :
    (c1_nat (toVec12 m) w : K2) =
      if m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
         w.c7 ≤ m 7 ∧ m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10 then
        ∑ a8 ∈ Finset.range (w.c8 + 1), ∑ a9 ∈ Finset.range (w.c9 + 1),
          if w.c7 + a8 + a9 ≤ m 7 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
             w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
               m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10 then
            (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
              (Nat.choose (m 8) (w.c8 - a8) : K2) * (Nat.choose (m 9) (w.c9 - a9) : K2))
          else 0
      else 0 := by
  unfold c1_nat
  have hrew : ∀ acc a8,
      (List.range (w.c9 + 1)).foldl (fun acc2 a9 =>
        let b8 := w.c8 - a8
        let c9 := w.c9 - a9
        if (w.c7 + a8 + a9 ≤ (toVec12 m).c7 && b8 ≤ (toVec12 m).c8 && c9 ≤ (toVec12 m).c9 &&
            w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 ==
              (toVec12 m).c0 + 2 * (toVec12 m).c6 + (toVec12 m).c8 + 2 * (toVec12 m).c9 + 3 * (toVec12 m).c10) = true then
          acc2 + Nat.choose (toVec12 m).c7 w.c7 * Nat.choose ((toVec12 m).c7 - w.c7) a8 *
            Nat.choose ((toVec12 m).c7 - w.c7 - a8) a9 * Nat.choose (toVec12 m).c8 b8 * Nat.choose (toVec12 m).c9 c9
        else acc2) acc =
      acc + ((List.range (w.c9 + 1)).map fun a9 =>
        let b8 := w.c8 - a8
        let c9 := w.c9 - a9
        if (w.c7 + a8 + a9 ≤ (toVec12 m).c7 && b8 ≤ (toVec12 m).c8 && c9 ≤ (toVec12 m).c9 &&
            w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * b8 + c9 ==
              (toVec12 m).c0 + 2 * (toVec12 m).c6 + (toVec12 m).c8 + 2 * (toVec12 m).c9 + 3 * (toVec12 m).c10) = true then
          Nat.choose (toVec12 m).c7 w.c7 * Nat.choose ((toVec12 m).c7 - w.c7) a8 *
            Nat.choose ((toVec12 m).c7 - w.c7 - a8) a9 * Nat.choose (toVec12 m).c8 b8 * Nat.choose (toVec12 m).c9 c9
        else 0).sum := fun acc a8 => list_foldl_ite_init _ _ _ acc
  simp_rw [hrew, list_foldl_add_zero, list_range_map_sum]
  split_ifs with h1 h2 h2
  · push_cast
    refine Finset.sum_congr rfl fun a8 _ => Finset.sum_congr rfl fun a9 _ => ?_
    split_ifs with g1 g2 g2
    · simp only [toVec12]
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g1; simp only [toVec12] at g1
      exact absurd ⟨g1.1.1.1, g1.1.1.2, g1.1.2, g1.2⟩ g2
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g1; simp only [toVec12] at g1
      exact absurd ⟨⟨⟨g2.1, g2.2.1⟩, g2.2.2.1⟩, g2.2.2.2⟩ g1
    · rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; simp only [toVec12] at h1
    rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a11⟩, a7⟩, a10⟩, asum⟩
    exact absurd ⟨a1, a2, a3, a4, a5, a6, a11, a7, a10, asum⟩ h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; simp only [toVec12] at h1
    rcases h2 with ⟨a1, a2, a3, a4, a5, a6, a11, a7, a10, asum⟩
    exact absurd ⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a11⟩, a7⟩, a10⟩, asum⟩ h1
  · simp

lemma c2_nat_cast (m : Fin 12 →₀ ℕ) (w : Vec12) :
    (c2_nat (toVec12 m) w : K2) =
      if m 7 = w.c7 ∧ m 9 = w.c9 ∧ w.c3 ≤ m 3 ∧ w.c4 ≤ m 4 ∧ w.c5 ≤ m 5 ∧
         w.c6 ≤ m 6 ∧ w.c10 ≤ m 10 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11 then
        ∑ h2 ∈ Finset.range (w.c2 + 1),
          if w.c5 + h2 ≤ m 5 ∧ w.c2 - h2 ≤ m 2 ∧
             m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
               3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
             w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
               m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11 then
            ((Nat.choose (m 2) (w.c2 - h2) : K2) * (Nat.choose (m 3) w.c3 : K2) * (Nat.choose (m 4) w.c4 : K2) *
              ((Nat.choose (m 5) w.c5 * Nat.choose (m 5 - w.c5) h2 : ℕ) : K2) *
              (Nat.choose (m 6) w.c6 : K2) * (Nat.choose (m 10) w.c10 : K2))
          else 0
      else 0 := by
  unfold c2_nat
  have hfold : ∀ (L : List ℕ) (p q : ℕ → Bool) (f : ℕ → ℕ),
      L.foldl (fun acc x => if p x then if q x then acc + f x else acc else acc) 0 =
      (L.map fun x => if (p x && q x) = true then f x else 0).sum := by
    intro L p q f
    have hfn : (fun acc x => if p x = true then if q x = true then acc + f x else acc else acc) =
        (fun acc x => if (p x && q x) = true then acc + f x else acc) := by
      funext acc x; cases p x <;> cases q x <;> rfl
    rw [hfn, list_foldl_ite_init, zero_add]
  split_ifs with h1 h2 h2
  · rw [hfold, list_range_map_sum]; push_cast
    refine Finset.sum_congr rfl fun h2 _ => ?_
    split_ifs with g1 g2 g2
    · simp only [toVec12]; push_cast; ring
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g1; simp only [toVec12] at g1
      exact absurd ⟨g1.1.1, g1.1.2, g1.2.1, g1.2.2⟩ g2
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at g1; simp only [toVec12] at g1
      exact absurd ⟨⟨g2.1, g2.2.1⟩, ⟨g2.2.2.1, g2.2.2.2⟩⟩ g1
    · rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; simp only [toVec12] at h1
    rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨a7, a9⟩, a3⟩, a4⟩, a5⟩, a6⟩, a10⟩, a8⟩, a11⟩
    exact absurd ⟨a7, a9, a3, a4, a5, a6, a10, a8, a11⟩ h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; simp only [toVec12] at h1
    rcases h2 with ⟨a7, a9, a3, a4, a5, a6, a10, a8, a11⟩
    exact absurd ⟨⟨⟨⟨⟨⟨⟨⟨a7, a9⟩, a3⟩, a4⟩, a5⟩, a6⟩, a10⟩, a8⟩, a11⟩ h1
  · simp

lemma coeff_shiftW1_clear1_monomial {N : ℕ} {m : Fin 12 →₀ ℕ} {w : Vec12}
    (hm : deg1 m ≤ 2 * N) (hw : w.c0 ≤ 2 * N) :
    coeff (shiftW1 N w) (clear1_raw (2 * N) (monomial m 1)) = (c1_nat (toVec12 m) w : K2) := by
  rw [clear1_raw_monomial, fin12_prod]
  dsimp only [psi1_num, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  rw [one_pow, one_mul]
  let dFixed : Fin 12 →₀ ℕ :=
    Finsupp.single 0 (2 * N - deg1 m) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
    Finsupp.single 3 (m 3) + Finsupp.single 4 (m 4) + Finsupp.single 5 (m 5) +
    Finsupp.single 6 (m 6) + Finsupp.single 10 (m 10) + Finsupp.single 11 (m 11)
  have hfixed : X 0 ^ (2 * N - deg1 m) *
      (X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4 * X 5 ^ m 5 * X 6 ^ m 6 *
       (X 0 ^ 3 * X 7 + X 0 ^ 2 * X 8 + X 0 * X 9 + X 10) ^ m 7 *
       (X 0 ^ 2 * X 8 + X 10) ^ m 8 * (X 0 * X 9 + X 10) ^ m 9 * X 10 ^ m 10 * X 11 ^ m 11) =
      (monomial (Finsupp.single 0 3 + Finsupp.single 7 1) (1 : K2) +
       monomial (Finsupp.single 0 2 + Finsupp.single 8 1) 1 +
       monomial (Finsupp.single 0 1 + Finsupp.single 9 1) 1 +
       monomial (Finsupp.single 10 1) 1) ^ m 7 *
      ((monomial (Finsupp.single 0 2 + Finsupp.single 8 1) 1 +
        monomial (Finsupp.single 10 1) 1) ^ m 8 *
       ((monomial (Finsupp.single 0 1 + Finsupp.single 9 1) 1 +
         monomial (Finsupp.single 10 1) 1) ^ m 9 * monomial dFixed 1)) := by
    have hmul : ∀ a b : Fin 12 →₀ ℕ, monomial (a + b) (1 : K2) = monomial a 1 * monomial b 1 := fun a b => by
      rw [monomial_mul, mul_one]
    have hX : ∀ i k, monomial (Finsupp.single i k) (1 : K2) = (X i : Poly12) ^ k := fun i k => (X_pow_eq_monomial (R := K2)).symm
    simp only [dFixed, hmul, hX, pow_one]
    ring
  rw [hfixed, add4_pow_monomial, add_pow_monomial, add_pow_monomial]
  simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul, mul_one, coeff_sum, coeff_monomial]
  have hnorm : ∀ (a7 a8 a9 b8 c9 : ℕ),
      (a7 • (Finsupp.single 0 3 + Finsupp.single 7 1) +
        a8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
        a9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
        (m 7 - a7 - a8 - a9) • Finsupp.single 10 1) +
      ((b8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
        (m 8 - b8) • Finsupp.single 10 1) +
       ((c9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
        (m 9 - c9) • Finsupp.single 10 1) + dFixed)) =
      dFixed + (a7 • (Finsupp.single 0 3 + Finsupp.single 7 1) +
        a8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
        a9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
        (m 7 - a7 - a8 - a9) • Finsupp.single 10 1) +
      (b8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
        (m 8 - b8) • Finsupp.single 10 1) +
      (c9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
        (m 9 - c9) • Finsupp.single 10 1) := fun _ _ _ _ _ => by abel
  simp_rw [hnorm, ← mul_assoc]
  -- Collapse a7 = w.c7
  have ha7 : ∀ a7 ∈ Finset.range (m 7 + 1), a7 ≠ w.c7 →
      (∑ a8 ∈ Finset.range (m 7 - a7 + 1), ∑ a9 ∈ Finset.range (m 7 - a7 - a8 + 1),
        ∑ b8 ∈ Finset.range (m 8 + 1), ∑ c9 ∈ Finset.range (m 9 + 1),
          if dFixed + (a7 • (Finsupp.single 0 3 + Finsupp.single 7 1) +
              a8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              a9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 7 - a7 - a8 - a9) • Finsupp.single 10 1) +
            (b8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              (m 8 - b8) • Finsupp.single 10 1) +
            (c9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 9 - c9) • Finsupp.single 10 1) = shiftW1 N w then
            (((Nat.choose (m 7) a7 * Nat.choose (m 7 - a7) a8 * Nat.choose (m 7 - a7 - a8) a9 : ℕ) : K2) *
              (Nat.choose (m 8) b8 : K2) * (Nat.choose (m 9) c9 : K2)) else 0) = 0 := by
    intro a7 _ hne
    refine Finset.sum_eq_zero fun a8 _ => Finset.sum_eq_zero fun a9 _ =>
      Finset.sum_eq_zero fun b8 _ => Finset.sum_eq_zero fun c9 _ => if_neg fun heq => ?_
    have h7 := congrArg (fun f : Fin 12 →₀ ℕ => f 7) heq
    simp [dFixed, shiftW1, (ofVec12_apply _).2.2.2.2.2.2.2.1, Finsupp.single_apply] at h7
    exact hne h7
  rw [sum_range_eq_ite (m 7) w.c7 _ ha7]
  rw [c1_nat_cast]
  by_cases h7le : w.c7 ≤ m 7
  · rw [if_pos h7le]
    -- Collapse b8 and c9 inside LHS
    have hinner_eval : ∀ a8 ∈ Finset.range (m 7 - w.c7 + 1),
        ∀ a9 ∈ Finset.range (m 7 - w.c7 - a8 + 1),
        (∑ b8 ∈ Finset.range (m 8 + 1), ∑ c9 ∈ Finset.range (m 9 + 1),
          if dFixed + (w.c7 • (Finsupp.single 0 3 + Finsupp.single 7 1) +
              a8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              a9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 7 - w.c7 - a8 - a9) • Finsupp.single 10 1) +
            (b8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              (m 8 - b8) • Finsupp.single 10 1) +
            (c9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 9 - c9) • Finsupp.single 10 1) = shiftW1 N w then
            (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
              (Nat.choose (m 8) b8 : K2) * (Nat.choose (m 9) c9 : K2)) else 0) =
        if m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
           m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10 ∧
           a8 ≤ w.c8 ∧ a9 ≤ w.c9 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
           w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
             m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10 then
          (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
            (Nat.choose (m 8) (w.c8 - a8) : K2) * (Nat.choose (m 9) (w.c9 - a9) : K2))
        else 0 := by
      intro a8 ha8 a9 ha9
      rw [Finset.mem_range] at ha8 ha9
      rw [sum_range_eq_ite (m 8) (w.c8 - a8)]
      swap
      · intro b8 _ hne
        refine Finset.sum_eq_zero fun c9 _ => if_neg fun heq => ?_
        have h8 := congrArg (fun f : Fin 12 →₀ ℕ => f 8) heq
        simp [dFixed, shiftW1, (ofVec12_apply _).2.2.2.2.2.2.2.2.1] at h8
        omega
      have hc9 : ∀ c9 ∈ Finset.range (m 9 + 1), c9 ≠ w.c9 - a9 →
          (if dFixed + (w.c7 • (Finsupp.single 0 3 + Finsupp.single 7 1) +
              a8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              a9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 7 - w.c7 - a8 - a9) • Finsupp.single 10 1) +
            ((w.c8 - a8) • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              (m 8 - (w.c8 - a8)) • Finsupp.single 10 1) +
            (c9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 9 - c9) • Finsupp.single 10 1) = shiftW1 N w then
            (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
              (Nat.choose (m 8) (w.c8 - a8) : K2) * (Nat.choose (m 9) c9 : K2)) else 0) = 0 := by
        intro c9 _ hne
        refine if_neg fun heq => ?_
        have h9 := congrArg (fun f : Fin 12 →₀ ℕ => f 9) heq
        simp [dFixed, shiftW1, (ofVec12_apply _).2.2.2.2.2.2.2.2.2.1, Finsupp.single_apply] at h9
        omega
      rw [sum_range_eq_ite (m 9) (w.c9 - a9) _ hc9]
      have heq_iff :
          (w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
           dFixed + (w.c7 • (Finsupp.single 0 3 + Finsupp.single 7 1) +
              a8 • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              a9 • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 7 - w.c7 - a8 - a9) • Finsupp.single 10 1) +
            ((w.c8 - a8) • (Finsupp.single 0 2 + Finsupp.single 8 1) +
              (m 8 - (w.c8 - a8)) • Finsupp.single 10 1) +
            ((w.c9 - a9) • (Finsupp.single 0 1 + Finsupp.single 9 1) +
              (m 9 - (w.c9 - a9)) • Finsupp.single 10 1) = shiftW1 N w) ↔
          (m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
           m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10 ∧
           a8 ≤ w.c8 ∧ a9 ≤ w.c9 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
           w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
             m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10) := by
        rw [finsupp12_eq_iff]
        have hd1 := deg1_explicit m
        have hof := shiftW1_apply N w
        rw [hof.1, hof.2.1, hof.2.2.1, hof.2.2.2.1, hof.2.2.2.2.1,
          hof.2.2.2.2.2.1, hof.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.2.1,
          hof.2.2.2.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.2.2.2.2]
        simp only [dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one,
          add_zero, zero_add]
        constructor
        · rintro ⟨hb8, hc9, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h11, by omega, by omega, by omega, by omega, hb8, hc9, by omega⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6, h11, h10le, hsum, ha8le, ha9le, hb8, hc9, hdeg⟩
          exact ⟨hb8, hc9, by omega, h1, h2, h3, h4, h5, h6, trivial, by omega, by omega, by omega, h11⟩
      by_cases hcond : m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
           m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10 ∧
           a8 ≤ w.c8 ∧ a9 ≤ w.c9 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
           w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
             m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10
      · have hL := heq_iff.mpr hcond
        rw [if_pos hL.1, if_pos hL.2.1, if_pos hL.2.2, if_pos hcond]
      · rw [if_neg hcond]
        split_ifs with g1 g2 g3
        · exact absurd (heq_iff.mp ⟨g1, g2, g3⟩) hcond
        · rfl
        · rfl
        · rfl
    rw [Finset.sum_congr rfl fun a8 ha8 => Finset.sum_congr rfl fun a9 ha9 => hinner_eval a8 ha8 a9 ha9]
    by_cases houter : m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
        m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10
    · have hR : m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
          w.c7 ≤ m 7 ∧ m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10 :=
        ⟨houter.1, houter.2.1, houter.2.2.1, houter.2.2.2.1, houter.2.2.2.2.1,
         houter.2.2.2.2.2.1, houter.2.2.2.2.2.2.1, h7le, houter.2.2.2.2.2.2.2.1, houter.2.2.2.2.2.2.2.2⟩
      rw [if_pos hR]
      -- Match the two double sums over Finset.range by extending both to max ranges!
      let f : ℕ → ℕ → K2 := fun a8 a9 =>
        if w.c7 + a8 + a9 ≤ m 7 ∧ a8 ≤ w.c8 ∧ a9 ≤ w.c9 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
           w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
             m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10 then
          (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
            (Nat.choose (m 8) (w.c8 - a8) : K2) * (Nat.choose (m 9) (w.c9 - a9) : K2))
        else 0
      have hLHS : (∑ a8 ∈ Finset.range (m 7 - w.c7 + 1), ∑ a9 ∈ Finset.range (m 7 - w.c7 - a8 + 1),
          if m 1 = w.c1 ∧ m 2 = w.c2 ∧ m 3 = w.c3 ∧ m 4 = w.c4 ∧ m 5 = w.c5 ∧ m 6 = w.c6 ∧ m 11 = w.c11 ∧
             m 10 ≤ w.c10 ∧ m 7 + m 8 + m 9 + m 10 = w.c7 + w.c8 + w.c9 + w.c10 ∧
             a8 ≤ w.c8 ∧ a9 ≤ w.c9 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
             w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
               m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10 then
            (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
              (Nat.choose (m 8) (w.c8 - a8) : K2) * (Nat.choose (m 9) (w.c9 - a9) : K2))
          else 0) =
          ∑ a8 ∈ Finset.range (max (m 7 - w.c7) w.c8 + 1),
            ∑ a9 ∈ Finset.range (max (m 7 - w.c7) w.c9 + 1), f a8 a9 := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m 7 - w.c7 + 1 ≤ max (m 7 - w.c7) w.c8 + 1))]
        · refine Finset.sum_congr rfl fun a8 ha8 => ?_
          rw [Finset.mem_range] at ha8
          rw [← Finset.sum_subset (Finset.range_mono (by omega : m 7 - w.c7 - a8 + 1 ≤ max (m 7 - w.c7) w.c9 + 1))]
          · refine Finset.sum_congr rfl fun a9 ha9 => ?_
            rw [Finset.mem_range] at ha9
            dsimp only [f]
            by_cases hc : a8 ≤ w.c8 ∧ a9 ≤ w.c9 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
              w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
                m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10
            · rw [if_pos ⟨houter.1, houter.2.1, houter.2.2.1, houter.2.2.2.1, houter.2.2.2.2.1,
                houter.2.2.2.2.2.1, houter.2.2.2.2.2.2.1, houter.2.2.2.2.2.2.2.1,
                houter.2.2.2.2.2.2.2.2, hc⟩, if_pos ⟨by omega, hc⟩]
            · rw [if_neg (fun h => hc h.2.2.2.2.2.2.2.2.2), if_neg (fun h => hc h.2)]
          · intro a9 _ hnot
            rw [Finset.mem_range] at hnot
            dsimp only [f]; rw [if_neg (by omega)]
        · intro a8 _ hnot
          rw [Finset.mem_range] at hnot
          refine Finset.sum_eq_zero fun a9 _ => ?_
          dsimp only [f]; rw [if_neg (by omega)]
      have hRHS : (∑ a8 ∈ Finset.range (w.c8 + 1), ∑ a9 ∈ Finset.range (w.c9 + 1),
          if w.c7 + a8 + a9 ≤ m 7 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
             w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
               m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10 then
            (((Nat.choose (m 7) w.c7 * Nat.choose (m 7 - w.c7) a8 * Nat.choose (m 7 - w.c7 - a8) a9 : ℕ) : K2) *
              (Nat.choose (m 8) (w.c8 - a8) : K2) * (Nat.choose (m 9) (w.c9 - a9) : K2))
          else 0) =
          ∑ a8 ∈ Finset.range (max (m 7 - w.c7) w.c8 + 1),
            ∑ a9 ∈ Finset.range (max (m 7 - w.c7) w.c9 + 1), f a8 a9 := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : w.c8 + 1 ≤ max (m 7 - w.c7) w.c8 + 1))]
        · refine Finset.sum_congr rfl fun a8 ha8 => ?_
          rw [Finset.mem_range] at ha8
          rw [← Finset.sum_subset (Finset.range_mono (by omega : w.c9 + 1 ≤ max (m 7 - w.c7) w.c9 + 1))]
          · refine Finset.sum_congr rfl fun a9 ha9 => ?_
            rw [Finset.mem_range] at ha9
            dsimp only [f]
            by_cases hc : w.c7 + a8 + a9 ≤ m 7 ∧ w.c8 - a8 ≤ m 8 ∧ w.c9 - a9 ≤ m 9 ∧
              w.c0 + 3 * w.c7 + 2 * a8 + a9 + 2 * (w.c8 - a8) + (w.c9 - a9) =
                m 0 + 2 * m 6 + m 8 + 2 * m 9 + 3 * m 10
            · rw [if_pos hc, if_pos ⟨hc.1, by omega, by omega, hc.2⟩]
            · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2.2⟩)]
          · intro a9 _ hnot
            rw [Finset.mem_range] at hnot
            dsimp only [f]; rw [if_neg (by omega)]
        · intro a8 _ hnot
          rw [Finset.mem_range] at hnot
          refine Finset.sum_eq_zero fun a9 _ => ?_
          dsimp only [f]; rw [if_neg (by omega)]
      rw [hLHS, hRHS]
    · rw [if_neg (fun h => houter ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)]
      refine Finset.sum_eq_zero fun a8 _ => Finset.sum_eq_zero fun a9 _ =>
        if_neg (fun h => houter ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
  · rw [if_neg h7le, if_neg (fun h => h7le h.2.2.2.2.2.2.2.1)]

set_option maxHeartbeats 800000 in
lemma coeff_shiftW2_clear2_monomial {N : ℕ} {m : Fin 12 →₀ ℕ} {w : Vec12}
    (hm : deg2 m ≤ 2 * N) (hw : w.c0 ≤ 2 * N) :
    coeff (shiftW2 N w) (clear2_raw (2 * N) (monomial m 1)) = (c2_nat (toVec12 m) w : K2) := by
  rw [clear2_raw_monomial, fin12_prod]
  dsimp only [psi2_num, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  rw [one_pow, mul_one]
  let dFixed : Fin 12 →₀ ℕ :=
    Finsupp.single 0 (m 0) + Finsupp.single 1 (2 * N - deg2 m) +
    Finsupp.single 7 (m 7) + Finsupp.single 8 (m 8) + Finsupp.single 9 (m 9) +
    Finsupp.single 11 (m 11)
  have hfixed : X 1 ^ (2 * N - deg2 m) *
      (X 0 ^ m 0 * (X 0 + X 1 * X 2) ^ m 2 * (X 0 ^ 2 + X 1 * X 3) ^ m 3 *
       (X 0 ^ 3 + X 1 * X 4) ^ m 4 * (X 0 ^ 3 + X 0 ^ 2 * X 1 * X 2 + X 1 ^ 2 * X 5) ^ m 5 *
       (X 1 * X 6 + X 8) ^ m 6 * X 7 ^ m 7 * X 8 ^ m 8 * X 9 ^ m 9 *
       (X 1 * X 10 + X 11) ^ m 10 * X 11 ^ m 11) =
      (monomial (Finsupp.single 1 1 + Finsupp.single 2 1) (1 : K2) + monomial (Finsupp.single 0 1) 1) ^ m 2 *
      ((monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 1 + monomial (Finsupp.single 0 2) 1) ^ m 3 *
       ((monomial (Finsupp.single 1 1 + Finsupp.single 4 1) 1 + monomial (Finsupp.single 0 3) 1) ^ m 4 *
        ((monomial (Finsupp.single 0 3) 1 +
          monomial (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 +
          monomial (Finsupp.single 1 2 + Finsupp.single 5 1) 1) ^ m 5 *
         ((monomial (Finsupp.single 1 1 + Finsupp.single 6 1) 1 + monomial (Finsupp.single 8 1) 1) ^ m 6 *
          ((monomial (Finsupp.single 1 1 + Finsupp.single 10 1) 1 + monomial (Finsupp.single 11 1) 1) ^ m 10 *
           monomial dFixed 1))))) := by
    have hmul : ∀ a b : Fin 12 →₀ ℕ, monomial (a + b) (1 : K2) = monomial a 1 * monomial b 1 := fun a b => by
      rw [monomial_mul, mul_one]
    have hX : ∀ i k, monomial (Finsupp.single i k) (1 : K2) = (X i : Poly12) ^ k := fun i k =>
      (X_pow_eq_monomial (R := K2)).symm
    simp only [dFixed, hmul, hX, pow_one]
    ring
  rw [hfixed, add_pow_monomial, add_pow_monomial, add_pow_monomial, add3_pow_monomial,
    add_pow_monomial, add_pow_monomial]
  simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul, mul_one, coeff_sum, coeff_monomial]
  let E2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (Fin 12 →₀ ℕ) := fun e2 f3 g4 h5 h2 p6 r10 =>
    dFixed + (e2 • (Finsupp.single 1 1 + Finsupp.single 2 1) + (m 2 - e2) • Finsupp.single 0 1) +
      (f3 • (Finsupp.single 1 1 + Finsupp.single 3 1) + (m 3 - f3) • Finsupp.single 0 2) +
      (g4 • (Finsupp.single 1 1 + Finsupp.single 4 1) + (m 4 - g4) • Finsupp.single 0 3) +
      ((m 5 - h5 - h2) • Finsupp.single 0 3 +
        h2 • (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1) +
        h5 • (Finsupp.single 1 2 + Finsupp.single 5 1)) +
      (p6 • (Finsupp.single 1 1 + Finsupp.single 6 1) + (m 6 - p6) • Finsupp.single 8 1) +
      (r10 • (Finsupp.single 1 1 + Finsupp.single 10 1) + (m 10 - r10) • Finsupp.single 11 1)
  let C2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K2 := fun e2 f3 g4 h5 h2 p6 r10 =>
    (Nat.choose (m 2) e2 : K2) * (Nat.choose (m 3) f3 : K2) * (Nat.choose (m 4) g4 : K2) *
      ((Nat.choose (m 5) h5 * Nat.choose (m 5 - h5) h2 : ℕ) : K2) *
      (Nat.choose (m 6) p6 : K2) * (Nat.choose (m 10) r10 : K2)
  have hnorm : ∀ (e2 f3 g4 h5 h2 p6 r10 : ℕ),
      (e2 • (Finsupp.single 1 1 + Finsupp.single 2 1) + (m 2 - e2) • Finsupp.single 0 1) +
      ((f3 • (Finsupp.single 1 1 + Finsupp.single 3 1) + (m 3 - f3) • Finsupp.single 0 2) +
       ((g4 • (Finsupp.single 1 1 + Finsupp.single 4 1) + (m 4 - g4) • Finsupp.single 0 3) +
        (((m 5 - h5 - h2) • Finsupp.single 0 3 +
          h2 • (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1) +
          h5 • (Finsupp.single 1 2 + Finsupp.single 5 1)) +
         ((p6 • (Finsupp.single 1 1 + Finsupp.single 6 1) + (m 6 - p6) • Finsupp.single 8 1) +
          ((r10 • (Finsupp.single 1 1 + Finsupp.single 10 1) + (m 10 - r10) • Finsupp.single 11 1) +
           dFixed))))) = E2 e2 f3 g4 h5 h2 p6 r10 := fun _ _ _ _ _ _ _ => by dsimp only [E2]; abel
  have hcnorm : ∀ (e2 f3 g4 h5 h2 p6 r10 : ℕ),
      (Nat.choose (m 2) e2 : K2) * ((Nat.choose (m 3) f3 : K2) * ((Nat.choose (m 4) g4 : K2) *
        (((Nat.choose (m 5) h5 * Nat.choose (m 5 - h5) h2 : ℕ) : K2) *
          ((Nat.choose (m 6) p6 : K2) * (Nat.choose (m 10) r10 : K2))))) =
      C2 e2 f3 g4 h5 h2 p6 r10 := fun _ _ _ _ _ _ _ => by dsimp only [C2]; ring
  simp_rw [hnorm, hcnorm]
  have hE2_coords : ∀ e2 f3 g4 h5 h2 p6 r10,
      E2 e2 f3 g4 h5 h2 p6 r10 2 = e2 + h2 ∧
      E2 e2 f3 g4 h5 h2 p6 r10 3 = f3 ∧
      E2 e2 f3 g4 h5 h2 p6 r10 4 = g4 ∧
      E2 e2 f3 g4 h5 h2 p6 r10 5 = h5 ∧
      E2 e2 f3 g4 h5 h2 p6 r10 6 = p6 ∧
      E2 e2 f3 g4 h5 h2 p6 r10 10 = r10 := fun e2 f3 g4 h5 h2 p6 r10 => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add]
  have collapse_inner : ∀ e2 ∈ Finset.range (m 2 + 1),
      (∑ f3 ∈ Finset.range (m 3 + 1), ∑ g4 ∈ Finset.range (m 4 + 1),
        ∑ h5 ∈ Finset.range (m 5 + 1), ∑ h2 ∈ Finset.range (m 5 - h5 + 1),
          ∑ p6 ∈ Finset.range (m 6 + 1), ∑ r10 ∈ Finset.range (m 10 + 1),
            if E2 e2 f3 g4 h5 h2 p6 r10 = shiftW2 N w then C2 e2 f3 g4 h5 h2 p6 r10 else 0) =
      if w.c3 ≤ m 3 ∧ w.c4 ≤ m 4 ∧ w.c5 ≤ m 5 ∧ w.c6 ≤ m 6 ∧ w.c10 ≤ m 10 then
        ∑ h2 ∈ Finset.range (m 5 - w.c5 + 1),
          if E2 e2 w.c3 w.c4 w.c5 h2 w.c6 w.c10 = shiftW2 N w then
            C2 e2 w.c3 w.c4 w.c5 h2 w.c6 w.c10 else 0
      else 0 := by
    intro e2 _
    rw [sum_range_eq_ite (m 3) w.c3]
    · by_cases h3 : w.c3 ≤ m 3
      · rw [if_pos h3, sum_range_eq_ite (m 4) w.c4]
        · by_cases h4 : w.c4 ≤ m 4
          · rw [if_pos h4, sum_range_eq_ite (m 5) w.c5]
            · by_cases h5 : w.c5 ≤ m 5
              · rw [if_pos h5]
                have hp6_step : ∀ h2 ∈ Finset.range (m 5 - w.c5 + 1),
                    (∑ p6 ∈ Finset.range (m 6 + 1), ∑ r10 ∈ Finset.range (m 10 + 1),
                      if E2 e2 w.c3 w.c4 w.c5 h2 p6 r10 = shiftW2 N w then C2 e2 w.c3 w.c4 w.c5 h2 p6 r10 else 0) =
                    if w.c6 ≤ m 6 ∧ w.c10 ≤ m 10 then
                      if E2 e2 w.c3 w.c4 w.c5 h2 w.c6 w.c10 = shiftW2 N w then
                        C2 e2 w.c3 w.c4 w.c5 h2 w.c6 w.c10 else 0
                    else 0 := by
                  intro h2 _
                  rw [sum_range_eq_ite (m 6) w.c6]
                  · by_cases h6 : w.c6 ≤ m 6
                    · rw [if_pos h6, sum_range_eq_ite (m 10) w.c10]
                      · by_cases h10 : w.c10 ≤ m 10
                        · rw [if_pos h10]; conv_rhs => rw [if_pos (And.intro h6 h10)]
                        · rw [if_neg h10, if_neg (by omega)]
                      · intro r10 _ hne; refine if_neg fun heq => ?_
                        have h10 := congrArg (fun f : Fin 12 →₀ ℕ => f 10) heq
                        rw [(hE2_coords _ _ _ _ _ _ _).2.2.2.2.2, shiftW2, (ofVec12_apply _).2.2.2.2.2.2.2.2.2.2.1] at h10
                        exact hne h10
                    · rw [if_neg h6, if_neg (by omega)]
                  · intro p6 _ hne
                    refine Finset.sum_eq_zero fun r10 _ => if_neg fun heq => ?_
                    have h6 := congrArg (fun f : Fin 12 →₀ ℕ => f 6) heq
                    rw [(hE2_coords _ _ _ _ _ _ _).2.2.2.2.1, shiftW2, (ofVec12_apply _).2.2.2.2.2.2.1] at h6
                    exact hne h6
                rw [Finset.sum_congr rfl hp6_step]
                by_cases h610 : w.c6 ≤ m 6 ∧ w.c10 ≤ m 10
                · simp_rw [if_pos h610]; have h5all : w.c3 ≤ m 3 ∧ w.c4 ≤ m 4 ∧ w.c5 ≤ m 5 ∧ w.c6 ≤ m 6 ∧ w.c10 ≤ m 10 := ⟨h3, h4, h5, h610.1, h610.2⟩; rw [if_pos h5all]
                · simp_rw [if_neg h610]; rw [Finset.sum_const_zero, if_neg (by omega)]
              · rw [if_neg h5, if_neg (by omega)]
            · intro h5 _ hne
              refine Finset.sum_eq_zero fun h2 _ => Finset.sum_eq_zero fun p6 _ =>
                Finset.sum_eq_zero fun r10 _ => if_neg fun heq => ?_
              have h5' := congrArg (fun f : Fin 12 →₀ ℕ => f 5) heq
              rw [(hE2_coords _ _ _ _ _ _ _).2.2.2.1, shiftW2, (ofVec12_apply _).2.2.2.2.2.1] at h5'
              exact hne h5'
          · rw [if_neg h4, if_neg (by omega)]
        · intro g4 _ hne
          refine Finset.sum_eq_zero fun h5 _ => Finset.sum_eq_zero fun h2 _ =>
            Finset.sum_eq_zero fun p6 _ => Finset.sum_eq_zero fun r10 _ => if_neg fun heq => ?_
          have h4 := congrArg (fun f : Fin 12 →₀ ℕ => f 4) heq
          rw [(hE2_coords _ _ _ _ _ _ _).2.2.1, shiftW2, (ofVec12_apply _).2.2.2.2.1] at h4
          exact hne h4
      · rw [if_neg h3, if_neg (by omega)]
    · intro f3 _ hne
      refine Finset.sum_eq_zero fun g4 _ => Finset.sum_eq_zero fun h5 _ =>
        Finset.sum_eq_zero fun h2 _ => Finset.sum_eq_zero fun p6 _ =>
        Finset.sum_eq_zero fun r10 _ => if_neg fun heq => ?_
      have h3 := congrArg (fun f : Fin 12 →₀ ℕ => f 3) heq
      rw [(hE2_coords _ _ _ _ _ _ _).2.1, shiftW2, (ofVec12_apply _).2.2.2.1] at h3
      exact hne h3
  rw [Finset.sum_congr rfl collapse_inner]
  rw [c2_nat_cast]
  by_cases h5b : w.c3 ≤ m 3 ∧ w.c4 ≤ m 4 ∧ w.c5 ≤ m 5 ∧ w.c6 ≤ m 6 ∧ w.c10 ≤ m 10
  · simp_rw [if_pos h5b]
    rw [Finset.sum_comm]
    have he2_col : ∀ h2 ∈ Finset.range (m 5 - w.c5 + 1),
        (∑ e2 ∈ Finset.range (m 2 + 1),
          if E2 e2 w.c3 w.c4 w.c5 h2 w.c6 w.c10 = shiftW2 N w then
            C2 e2 w.c3 w.c4 w.c5 h2 w.c6 w.c10 else 0) =
        if m 7 = w.c7 ∧ m 9 = w.c9 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11 ∧
           h2 ≤ w.c2 ∧ w.c2 - h2 ≤ m 2 ∧
           m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
             3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
           w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
             m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11 then
          C2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10
        else 0 := by
      intro h2 hh2
      rw [Finset.mem_range] at hh2
      rw [sum_range_eq_ite (m 2) (w.c2 - h2)]
      swap
      · intro e2 _ hne
        refine if_neg fun heq => ?_
        have h2' := congrArg (fun f : Fin 12 →₀ ℕ => f 2) heq
        rw [(hE2_coords _ _ _ _ _ _ _).1, shiftW2, (ofVec12_apply _).2.2.1] at h2'
        dsimp only at h2'; omega
      have heq_iff :
          (w.c2 - h2 ≤ m 2 ∧ E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 = shiftW2 N w) ↔
          (m 7 = w.c7 ∧ m 9 = w.c9 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11 ∧
           h2 ≤ w.c2 ∧ w.c2 - h2 ≤ m 2 ∧
           m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
             3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
           w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
             m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11) := by
        have hE0 : E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 0 =
            m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
              (3 * (m 5 - w.c5 - h2) + 2 * h2) := by
          simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one,
            add_zero, zero_add]; ring
        have hE1 : E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 1 =
            (2 * N - deg2 m) + (w.c2 - h2) + w.c3 + w.c4 + (h2 + 2 * w.c5) + w.c6 + w.c10 := by
          simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one,
            add_zero, zero_add]; ring
        have hE7 : E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 7 = m 7 := by
          simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add]
        have hE8 : E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 8 = m 8 + (m 6 - w.c6) := by
          simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add]
        have hE9 : E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 9 = m 9 := by
          simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add]
        have hE11 : E2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10 11 = m 11 + (m 10 - w.c10) := by
          simp only [E2, dFixed, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add]
        have hEc := hE2_coords (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10
        have hd2 := deg2_explicit m
        have hof := shiftW2_apply N w
        rw [finsupp12_eq_iff, hE0, hE1, hEc.1, hEc.2.1, hEc.2.2.1, hEc.2.2.2.1, hEc.2.2.2.2.1,
          hE7, hE8, hE9, hEc.2.2.2.2.2, hE11]
        rw [hof.1, hof.2.1, hof.2.2.1, hof.2.2.2.1, hof.2.2.2.2.1,
          hof.2.2.2.2.2.1, hof.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.2.1,
          hof.2.2.2.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.2.2.2.1, hof.2.2.2.2.2.2.2.2.2.2.2]
        constructor
        · rintro ⟨he2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
          exact ⟨h7, h9, by omega, by omega, by omega, he2, by omega, by omega⟩
        · rintro ⟨h7, h9, h8, h11, hh2le, he2, hdeg0, hdeg1⟩
          exact ⟨he2, by omega, by omega, by omega, rfl, rfl, rfl, rfl, h7, by omega, h9, rfl, by omega⟩
      by_cases hcond : m 7 = w.c7 ∧ m 9 = w.c9 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11 ∧
           h2 ≤ w.c2 ∧ w.c2 - h2 ≤ m 2 ∧
           m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
             3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
           w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
             m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11
      · have hL := heq_iff.mpr hcond
        rw [if_pos hL.1, if_pos hL.2, if_pos hcond]
      · rw [if_neg hcond]
        split_ifs with g1 g2
        · exact absurd (heq_iff.mp ⟨g1, g2⟩) hcond
        · rfl
        · rfl
    rw [Finset.sum_congr rfl he2_col]
    by_cases hrest : m 7 = w.c7 ∧ m 9 = w.c9 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11
    · have hR : m 7 = w.c7 ∧ m 9 = w.c9 ∧ w.c3 ≤ m 3 ∧ w.c4 ≤ m 4 ∧ w.c5 ≤ m 5 ∧
          w.c6 ≤ m 6 ∧ w.c10 ≤ m 10 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11 :=
        ⟨hrest.1, hrest.2.1, h5b.1, h5b.2.1, h5b.2.2.1, h5b.2.2.2.1, h5b.2.2.2.2,
         hrest.2.2.1, hrest.2.2.2⟩
      rw [if_pos hR]
      let f : ℕ → K2 := fun h2 =>
        if w.c5 + h2 ≤ m 5 ∧ h2 ≤ w.c2 ∧ w.c2 - h2 ≤ m 2 ∧
           m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
             3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
           w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
             m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11 then
          C2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10
        else 0
      have hLHS : (∑ h2 ∈ Finset.range (m 5 - w.c5 + 1),
          if m 7 = w.c7 ∧ m 9 = w.c9 ∧ (m 6 - w.c6) + m 8 = w.c8 ∧ (m 10 - w.c10) + m 11 = w.c11 ∧
             h2 ≤ w.c2 ∧ w.c2 - h2 ≤ m 2 ∧
             m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
               3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
             w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
               m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11 then
            C2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10
          else 0) =
          ∑ h2 ∈ Finset.range (max (m 5 - w.c5) w.c2 + 1), f h2 := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : m 5 - w.c5 + 1 ≤ max (m 5 - w.c5) w.c2 + 1))]
        · refine Finset.sum_congr rfl fun h2 hh2 => ?_
          rw [Finset.mem_range] at hh2
          dsimp only [f]
          by_cases hc : h2 ≤ w.c2 ∧ w.c2 - h2 ≤ m 2 ∧
            m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
              3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
            w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
              m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11
          · rw [if_pos ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2, hc⟩, if_pos ⟨by omega, hc⟩]
          · rw [if_neg (fun h => hc h.2.2.2.2), if_neg (fun h => hc h.2)]
        · intro h2 _ hnot; rw [Finset.mem_range] at hnot; dsimp only [f]; rw [if_neg (by omega)]
      have hRHS : (∑ h2 ∈ Finset.range (w.c2 + 1),
          if w.c5 + h2 ≤ m 5 ∧ w.c2 - h2 ≤ m 2 ∧
             m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
               3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
             w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
               m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11 then
            C2 (w.c2 - h2) w.c3 w.c4 w.c5 h2 w.c6 w.c10
          else 0) =
          ∑ h2 ∈ Finset.range (max (m 5 - w.c5) w.c2 + 1), f h2 := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : w.c2 + 1 ≤ max (m 5 - w.c5) w.c2 + 1))]
        · refine Finset.sum_congr rfl fun h2 hh2 => ?_
          rw [Finset.mem_range] at hh2
          dsimp only [f]
          by_cases hc : w.c5 + h2 ≤ m 5 ∧ w.c2 - h2 ≤ m 2 ∧
            m 0 + (m 2 - (w.c2 - h2)) + 2 * (m 3 - w.c3) + 3 * (m 4 - w.c4) +
              3 * (m 5 - w.c5 - h2) + 2 * h2 = w.c1 ∧
            w.c0 + (w.c2 - h2) + w.c3 + w.c4 + h2 + 2 * w.c5 + w.c6 + w.c10 =
              m 1 + m 2 + m 3 + m 4 + 2 * m 5 + 2 * m 7 + m 8 + m 11
          · rw [if_pos hc, if_pos ⟨hc.1, by omega, hc.2⟩]
          · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.2⟩)]
        · intro h2 _ hnot; rw [Finset.mem_range] at hnot; dsimp only [f]; rw [if_neg (by omega)]
      rw [hLHS, ← hRHS]
    · rw [if_neg (fun h => hrest ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)]
      refine Finset.sum_eq_zero fun h2 _ =>
        if_neg (fun h => hrest ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  · simp_rw [if_neg h5b]
    rw [Finset.sum_const_zero, if_neg (fun h => h5b ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)]

theorem dual_cert_contradiction (h0 : Poly12) (N : ℕ) (hN : 20 ≤ N)
    (h1 : coeff oneVec h0 = 1)
    (hdeg : ∀ m ∈ h0.support, deg1 m ≤ 2 * N ∧ deg2 m ≤ 2 * N)
    (hvan1 : ∀ v : Fin 12 →₀ ℕ, v 0 + 5 ≤ 2 * N → coeff v (clear1_raw (2 * N) h0) = 0)
    (hvan2 : ∀ v : Fin 12 →₀ ℕ, v 1 + 5 ≤ 2 * N → coeff v (clear2_raw (2 * N) h0) = 0) : False := by
  have hS1_zero : (certW1.map fun w => coeff (shiftW1 N w) (clear1_raw (2 * N) h0)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    have hb := certW1_c0_bounds w hw
    apply hvan1
    rw [shiftW1, (ofVec12_apply _).1]; dsimp only
    omega
  have hS2_zero : (certW2.map fun w => coeff (shiftW2 N w) (clear2_raw (2 * N) h0)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    have hb := certW2_c0_bounds w hw
    apply hvan2
    rw [shiftW2, (ofVec12_apply _).2.1]; dsimp only
    omega
  have hclear1_lin : ∀ w ∈ certW1,
      coeff (shiftW1 N w) (clear1_raw (2 * N) h0) =
        ∑ m ∈ h0.support, coeff m h0 * (c1_nat (toVec12 m) w : K2) := by
    intro w hw
    have hb := certW1_c0_bounds w hw
    unfold clear1_raw
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmul : C (coeff m h0) * X 0 ^ (2 * N - deg1 m) * ∏ i : Fin 12, psi1_num i ^ m i =
        C (coeff m h0) * clear1_raw (2 * N) (monomial m 1) := by
      rw [clear1_raw_monomial, mul_assoc]
    rw [hmul, coeff_C_mul, coeff_shiftW1_clear1_monomial (hdeg m hm).1 (by omega)]
  have hclear2_lin : ∀ w ∈ certW2,
      coeff (shiftW2 N w) (clear2_raw (2 * N) h0) =
        ∑ m ∈ h0.support, coeff m h0 * (c2_nat (toVec12 m) w : K2) := by
    intro w hw
    have hb := certW2_c0_bounds w hw
    unfold clear2_raw
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmul : C (coeff m h0) * X 1 ^ (2 * N - deg2 m) * ∏ i : Fin 12, psi2_num i ^ m i =
        C (coeff m h0) * clear2_raw (2 * N) (monomial m 1) := by
      rw [clear2_raw_monomial, mul_assoc]
    rw [hmul, coeff_C_mul, coeff_shiftW2_clear2_monomial (hdeg m hm).2 (by omega)]
  have hlist_swap : ∀ (L : List Vec12) (f : (Fin 12 →₀ ℕ) → Vec12 → K2),
      (L.map fun w => ∑ m ∈ h0.support, f m w).sum =
        ∑ m ∈ h0.support, (L.map fun w => f m w).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have hS1_eq : (certW1.map fun w => coeff (shiftW1 N w) (clear1_raw (2 * N) h0)).sum =
      ∑ m ∈ h0.support, coeff m h0 * ((certW1.map (c1_nat (toVec12 m))).sum : K2) := by
    rw [List.map_congr_left hclear1_lin, hlist_swap]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    rfl
  have hS2_eq : (certW2.map fun w => coeff (shiftW2 N w) (clear2_raw (2 * N) h0)).sum =
      ∑ m ∈ h0.support, coeff m h0 * ((certW2.map (c2_nat (toVec12 m))).sum : K2) := by
    rw [List.map_congr_left hclear2_lin, hlist_swap]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    rfl
  have htot : (0 : K2) = coeff oneVec h0 := by
    calc (0 : K2)
        = (certW1.map fun w => coeff (shiftW1 N w) (clear1_raw (2 * N) h0)).sum +
          (certW2.map fun w => coeff (shiftW2 N w) (clear2_raw (2 * N) h0)).sum := by
            rw [hS1_zero, hS2_zero, add_zero]
      _ = ∑ m ∈ h0.support, coeff m h0 *
            (((certW1.map (c1_nat (toVec12 m))).sum + (certW2.map (c2_nat (toVec12 m))).sum : ℕ) : K2) := by
            rw [hS1_eq, hS2_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => by push_cast; ring
      _ = ∑ m ∈ h0.support, if m = oneVec then coeff m h0 else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [k2_natCast_mod_two, dual_cert_sum_mod_two]
            by_cases hm : m = oneVec
            · rw [if_pos ((toVec12_eq_targetVec_iff m).mpr hm), if_pos hm]; simp
            · rw [if_neg (fun h => hm ((toVec12_eq_targetVec_iff m).mp h)), if_neg hm]; simp
      _ = coeff oneVec h0 := by
            have hmem : oneVec ∈ h0.support := mem_support_iff.mpr (by rw [h1]; exact one_ne_zero)
            rw [Finset.sum_ite_eq' h0.support oneVec (fun m => coeff m h0), if_pos hmem]
  rw [h1] at htot
  exact zero_ne_one htot


lemma deg2inv_boolVec_le (ε : Fin 12 → Bool) : deg2inv (boolVec ε) ≤ 10 := by
  unfold deg2inv; rw [fin12_sum]
  dsimp [d2inv]; simp only [boolVec_apply]
  cases ε 1 <;> cases ε 7 <;> cases ε 8 <;> cases ε 11 <;> decide

lemma poly12_eq_of_eval {A B : Poly12} (h : ∀ q : Fin 12 → K2, eval q A = eval q B) : A = B :=
  poly12_eq_of_eval_ne_zero 0 (fun q _ => h q)

lemma sameTangent_left_mul (g : SL K2 8) {x y : Pair K2 8} (h : SameTangent B2 x y) :
    SameTangent B2 (g * x.1, x.2) (g * y.1, y.2) := by
  rcases h with ⟨b, hb, hy1, hZ⟩
  exact ⟨b, hb, by dsimp only; rw [hy1, mul_assoc], hZ⟩

lemma sameTangent_Phi0_of_mem_U0 (p : U0) :
    SameTangent B2 (Φ0 (fun i => coord0 i p)) p.1 := by
  have hd : delta0 p.1.1 ≠ 0 := by rw [← atPair_delta0Poly]; exact p.2.2.2
  set u := Ux (xCoord0 p.1.1)
  set b := u⁻¹ * p.1.1
  have hb : b ∈ B2 := Ux_xCoord0_inv_mul_mem_B2 p.2.1 hd
  have hx : (fun i : Fin 6 => coord0 ⟨i.1, by omega⟩ p) = xCoord0 p.1.1 := by
    ext i; simp [coord0, i.2]
  have hy : (fun i : Fin 6 => coord0 ⟨i.1 + 6, by omega⟩ p) = yCoord0 p.1 := by
    ext i; simp [coord0, show ¬ (i.1 + 6 < 6) by omega]
  refine ⟨b, hb, ?_, ?_⟩
  · dsimp only [Φ0]; rw [hx]; exact (mul_inv_cancel_left u p.1.1).symm
  · dsimp only [Φ0]; rw [hy, sl_mat_inv_eq]
    have hconj : b.1 * p.1.2 * (b⁻¹).1 = YMat0 p.1 := by
      have hinv : b⁻¹ = p.1.1⁻¹ * u := by simp [b, _root_.mul_inv_rev]
      rw [hinv]; simp only [b, u, Matrix.SpecialLinearGroup.coe_mul, YMat0, Matrix.mul_assoc]
    have h0 := sumF_lower_entries (yCoord0 p.1)
    apply lieSpace_B2_sub_conj hb (lieSpace_G2_sumF (yCoord0 p.1)) p.2.2.1
    · rw [Matrix.add_apply, hconj, h0.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hconj, h0.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hconj, h0.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hconj, h0.2.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hconj, h0.2.2.2.2.1]; exact k2_add_self _
    · rw [Matrix.add_apply, hconj, h0.2.2.2.2.2]; exact k2_add_self _

lemma sameTangent_Phi1_of_mem_U1 (p : U1) :
    SameTangent B2 (Φ1 (fun i => coord1 i p)) p.1 := by
  let q := fun i => coord1 i p
  let c := fun i => coord0 i (shift1U p)
  have h1 : (s1 * (Φ1 q).1, (Φ1 q).2) = Φ0 c := by
    ext : 1
    · dsimp only [Φ0]; rw [s1_mul_Phi1]; congr 1
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · change c 4 * c 1 + c 3 * c 2 + (c 1 * c 4 + c 2 * c 3 + c 5) = c 5
        apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]
    · rfl
  have hst := sameTangent_left_mul s1 (sameTangent_Phi0_of_mem_U0 (shift1U p))
  rw [← h1] at hst
  simpa [shift1U, ← mul_assoc, s1_sq] using hst

lemma sameTangent_Phi2_of_mem_U2 (p : U2) :
    SameTangent B2 (Φ2 (fun i => coord2 i p)) p.1 := by
  let q := fun i => coord2 i p
  let c := fun i => coord0 i (shift2U p)
  have h1 : (s2 * (Φ2 q).1, (Φ2 q).2) = Φ0 c := by
    ext : 1
    · dsimp only [Φ0]; rw [s2_mul_Phi2]; congr 1
      ext i; fin_cases i
      · rfl
      · rfl
      · change c 1 * c 0 + (c 2 + c 0 * c 1) = c 2
        apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]
      · change c 1 * c 0 ^ 2 + (c 3 + c 0 ^ 2 * c 1) = c 3
        apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]
      · change c 1 * c 0 ^ 3 + (c 2 + c 0 * c 1) * c 0 ^ 2 + (c 4 + c 0 ^ 2 * c 2) = c 4
        apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two]
      · change c 1 ^ 2 * c 0 ^ 3 + c 1 * (c 2 + c 0 * c 1) * c 0 ^ 2 + (c 2 + c 0 * c 1) ^ 2 * c 0 +
          (c 5 + c 0 ^ 3 * c 1 ^ 2 + c 0 ^ 2 * c 1 * c 2 + c 0 * c 2 ^ 2) = c 5
        apply k2_eq_of_add_eq_zero; ring_nf; simp [k2_two, k2_four]
    · rfl
  have hst := sameTangent_left_mul s2 (sameTangent_Phi0_of_mem_U0 (shift2U p))
  rw [← h1] at hst
  simpa [shift2U, ← mul_assoc, s2_sq] using hst

lemma coord1_zero_ne_zero_of_mem_U01 (p : U01) : coord1 0 ⟨p.1, p.2.2⟩ ≠ 0 := by
  intro h0
  set q := fun i => coord1 i ⟨p.1, p.2.2⟩
  have hst : SameTangent B2 (Φ1 q) p.1 := sameTangent_Phi1_of_mem_U1 ⟨p.1, p.2.2⟩
  have hd : delta0 (Φ1 q).1 ≠ 0 := by
    have h := (sameTangent_delta0 (s := 1) hst).mpr (by simpa [atPair_delta0Poly] using p.2.1.2.2)
    simpa [atPair_delta0Poly] using h
  set v : Fin 6 → K2 := ![q 0, q 4, q 3, q 2, q 1, q 1 * q 4 + q 2 * q 3 + q 5]
  have hmul : (Φ1 q).1 = s1 * Ux v := by rw [← s1_mul_Phi1, ← mul_assoc, s1_sq, one_mul]
  have hs : (s1 * Ux v).1 0 0 = (Ux v).1 1 0 := by
    have h1 := congrFun (mulVec_s1 ((Ux v).1.mulVec (Pi.single 0 1))) 0
    rw [Matrix.mulVec_mulVec] at h1
    simpa [mulVec_single_one, permS1] using h1
  have hc : (Ux v).1 1 0 = q 0 := by
    have h1 := congrFun (Ux_col0 v) 1
    rw [mulVec_single_one] at h1
    simpa [v] using h1
  have h00 : ((Φ1 q).1).1 0 0 = 0 := by rw [hmul, hs, hc]; exact h0
  exact hd (by simp [delta0, h00])

lemma coord2_one_ne_zero_of_mem_U02 (p : U02) : coord2 1 ⟨p.1, p.2.2⟩ ≠ 0 := by
  intro h0
  set q := fun i => coord2 i ⟨p.1, p.2.2⟩
  have hst : SameTangent B2 (Φ2 q) p.1 := sameTangent_Phi2_of_mem_U2 ⟨p.1, p.2.2⟩
  have hd : delta0 (Φ2 q).1 ≠ 0 := by
    have h := (sameTangent_delta0 (s := 1) hst).mpr (by simpa [atPair_delta0Poly] using p.2.1.2.2)
    simpa [atPair_delta0Poly] using h
  set v : Fin 6 → K2 := ![q 2, q 1, q 1 * q 2 + q 0, q 1 * q 2 ^ 2 + q 3,
    q 1 * q 2 ^ 3 + q 0 * q 2 ^ 2 + q 5,
    q 1 ^ 2 * q 2 ^ 3 + q 1 * q 0 * q 2 ^ 2 + q 0 ^ 2 * q 2 + q 4]
  have hmul : (Φ2 q).1 = s2 * Ux v := by rw [← s2_mul_Phi2, ← mul_assoc, s2_sq, one_mul]
  have hs : ∀ i j : Fin 8, (s2 * Ux v).1 i j = (Ux v).1 (permS2 i) j := fun i j => by
    have h1 := congrFun (mulVec_s2 ((Ux v).1.mulVec (Pi.single j 1))) i
    rw [Matrix.mulVec_mulVec] at h1
    simpa [mulVec_single_one] using h1
  have hc01 : (Ux v).1 0 1 = 0 := by
    have h1 := congrFun (Ux_col1 v) 0
    rw [mulVec_single_one] at h1; simpa using h1
  have hc21 : (Ux v).1 2 1 = q 1 := by
    have h1 := congrFun (Ux_col1 v) 2
    rw [mulVec_single_one] at h1; simpa [v] using h1
  have hmin : minor01 (Φ2 q).1 0 1 = 0 := by
    rw [hmul, minor01, hs 0 1, hs 1 1]
    simp [permS2, hc01, hc21]
    exact Or.inr h0
  exact hd (by simp [delta0, hmin])

lemma Phi1_mem_U01 {q : Fin 12 → K2} (hq : q 0 ≠ 0) : Φ1 q ∈ U01 :=
  ⟨(tangentOpen_U0 (Φ0 (psi1_eval q)) (Phi0_mem_U0 _)).2.2.1 (Φ1 q)
    (Phi1_mem_U1 q).1 (Phi1_mem_U1 q).2.1 (sameTangent_psi1 hq), Phi1_mem_U1 q⟩

lemma Phi2_mem_U02 {q : Fin 12 → K2} (hq : q 1 ≠ 0) : Φ2 q ∈ U02 :=
  ⟨(tangentOpen_U0 (Φ0 (psi2_eval q)) (Phi0_mem_U0 _)).2.2.1 (Φ2 q)
    (Phi2_mem_U2 q).1 (Phi2_mem_U2 q).2.1 (sameTangent_psi2 hq), Phi2_mem_U2 q⟩

lemma sectionOn_restrict {U V : Set (Pair K2 8)} {f : U → K2}
    (i : V ⊆ U) (hf : SectionOn B2 U f) : SectionOn B2 V (f ∘ Set.inclusion i) := by
  refine ⟨fun x y hxy => hf.1 ⟨x.1, i x.2⟩ ⟨y.1, i y.2⟩ hxy, fun x => ?_⟩
  obtain ⟨a, b, hb, hab⟩ := hf.2 ⟨x.1, i x.2⟩
  exact ⟨a, b, hb, fun y hy => hab ⟨y.1, i y.2⟩ hy⟩

lemma coeff_X_pow_mul (j : Fin 12) (k : ℕ) (v : Fin 12 →₀ ℕ) (P : Poly12) :
    coeff (Finsupp.single j k + v) (X j ^ k * P) = coeff v P := by
  conv_lhs => rw [P.as_sum, X_pow_eq_monomial, Finset.mul_sum]
  rw [coeff_sum]
  by_cases hmem : v ∈ P.support
  · rw [Finset.sum_eq_single v]
    · rw [monomial_mul, one_mul, coeff_monomial, if_pos rfl]
    · intro m _ hne; rw [monomial_mul, one_mul, coeff_monomial, if_neg]
      intro heq; exact hne (add_left_cancel heq)
    · intro hnot; exact absurd hmem hnot
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [monomial_mul, one_mul, coeff_monomial, if_neg]
    intro heq; exact hmem (add_left_cancel heq ▸ hm)

lemma coeff_X_pow_mul_eq_zero {j : Fin 12} {k : ℕ} {d : Fin 12 →₀ ℕ} (hd : d j < k) (P : Poly12) :
    coeff d (X j ^ k * P) = 0 := by
  conv_lhs => rw [P.as_sum, X_pow_eq_monomial, Finset.mul_sum]
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [monomial_mul, one_mul, coeff_monomial, if_neg]
  intro heq
  have hj := congrArg (fun f : Fin 12 →₀ ℕ => f j) heq
  simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hj
  omega

set_option maxHeartbeats 800000 in
theorem not_frobeniusSplit_G2_B2 (hfs : FrobeniusSplit 2 G2 B2) : False := by
  obtain ⟨σ, hσ⟩ := hfs
  let sec0 : Poly12 → U0 → K2 := fun P p => eval (fun i => coord0 i p) P
  let sec1 : Poly12 → U1 → K2 := fun P p => eval (fun i => coord1 i p) P
  let sec2 : Poly12 → U2 → K2 := fun P p => eval (fun i => coord2 i p) P
  have hsec0 : ∀ P, SectionOn B2 U0 (sec0 P) := fun P => sectionOn_eval_mvPoly sectionOn_coord0 P
  have hsec1 : ∀ P, SectionOn B2 U1 (sec1 P) := fun P => sectionOn_eval_mvPoly sectionOn_coord1 P
  have hsec2 : ∀ P, SectionOn B2 U2 (sec2 P) := fun P => sectionOn_eval_mvPoly sectionOn_coord2 P
  have hsec0_Phi0 : ∀ P q, sec0 P ⟨Φ0 q, Phi0_mem_U0 q⟩ = eval q P := fun P q => by
    simp [sec0, coord0_Phi0]
  have hsec1_Phi1 : ∀ P q, sec1 P ⟨Φ1 q, Phi1_mem_U1 q⟩ = eval q P := fun P q => by
    simp [sec1, coord1_Phi1]
  have hsec2_Phi2 : ∀ P q, sec2 P ⟨Φ2 q, Phi2_mem_U2 q⟩ = eval q P := fun P q => by
    simp [sec2, coord2_Phi2]
  let S0 : Poly12 → Poly12 := fun P =>
    Classical.choose (extract_poly_U0 (hσ U0 tangentOpen_U0 (sec0 P) (hsec0 P)).1)
  have hS0 : ∀ P q, σ U0 (sec0 P) ⟨Φ0 q, Phi0_mem_U0 q⟩ = eval q (S0 P) := fun P =>
    Classical.choose_spec (extract_poly_U0 (hσ U0 tangentOpen_U0 (sec0 P) (hsec0 P)).1)
  let S1 : Poly12 → Poly12 := fun P =>
    Classical.choose (extract_poly_U1 (hσ U1 tangentOpen_U1 (sec1 P) (hsec1 P)).1)
  have hS1 : ∀ P q, σ U1 (sec1 P) ⟨Φ1 q, Phi1_mem_U1 q⟩ = eval q (S1 P) := fun P =>
    Classical.choose_spec (extract_poly_U1 (hσ U1 tangentOpen_U1 (sec1 P) (hsec1 P)).1)
  let S2 : Poly12 → Poly12 := fun P =>
    Classical.choose (extract_poly_U2 (hσ U2 tangentOpen_U2 (sec2 P) (hsec2 P)).1)
  have hS2 : ∀ P q, σ U2 (sec2 P) ⟨Φ2 q, Phi2_mem_U2 q⟩ = eval q (S2 P) := fun P =>
    Classical.choose_spec (extract_poly_U2 (hσ U2 tangentOpen_U2 (sec2 P) (hsec2 P)).1)
  have hS0_add : ∀ P Q, S0 (P + Q) = S0 P + S0 Q := fun P Q => by
    apply poly12_eq_of_eval; intro q
    rw [map_add, ← hS0, ← hS0, ← hS0]
    have hadd : sec0 (P + Q) = sec0 P + sec0 Q := by ext p; simp [sec0]
    rw [hadd, ((hσ U0 tangentOpen_U0 (sec0 P) (hsec0 P)).2.2.1 (sec0 Q) (hsec0 Q)).1]; rfl
  have hS0_mod : ∀ P Q, S0 (P ^ 2 * Q) = P * S0 Q := fun P Q => by
    apply poly12_eq_of_eval; intro q
    rw [map_mul, ← hS0, ← hS0, ← hsec0_Phi0 P q]
    have hmul : sec0 (P ^ 2 * Q) = sec0 P ^ 2 * sec0 Q := by ext p; simp [sec0]
    rw [hmul, ((hσ U0 tangentOpen_U0 (sec0 P) (hsec0 P)).2.2.1 (sec0 Q) (hsec0 Q)).2]; rfl
  have hS0_one : S0 1 = 1 := by
    apply poly12_eq_of_eval; intro q
    rw [map_one, ← hS0]
    have h1 : sec0 1 = sec0 1 ^ 2 := by ext p; simp [sec0]
    rw [h1, (hσ U0 tangentOpen_U0 (sec0 1) (hsec0 1)).2.1]; simp [sec0]
  have hS1_add : ∀ P Q, S1 (P + Q) = S1 P + S1 Q := fun P Q => by
    apply poly12_eq_of_eval; intro q
    rw [map_add, ← hS1, ← hS1, ← hS1]
    have hadd : sec1 (P + Q) = sec1 P + sec1 Q := by ext p; simp [sec1]
    rw [hadd, ((hσ U1 tangentOpen_U1 (sec1 P) (hsec1 P)).2.2.1 (sec1 Q) (hsec1 Q)).1]; rfl
  have hS1_mod : ∀ P Q, S1 (P ^ 2 * Q) = P * S1 Q := fun P Q => by
    apply poly12_eq_of_eval; intro q
    rw [map_mul, ← hS1, ← hS1, ← hsec1_Phi1 P q]
    have hmul : sec1 (P ^ 2 * Q) = sec1 P ^ 2 * sec1 Q := by ext p; simp [sec1]
    rw [hmul, ((hσ U1 tangentOpen_U1 (sec1 P) (hsec1 P)).2.2.1 (sec1 Q) (hsec1 Q)).2]; rfl
  have hS2_add : ∀ P Q, S2 (P + Q) = S2 P + S2 Q := fun P Q => by
    apply poly12_eq_of_eval; intro q
    rw [map_add, ← hS2, ← hS2, ← hS2]
    have hadd : sec2 (P + Q) = sec2 P + sec2 Q := by ext p; simp [sec2]
    rw [hadd, ((hσ U2 tangentOpen_U2 (sec2 P) (hsec2 P)).2.2.1 (sec2 Q) (hsec2 Q)).1]; rfl
  have hS2_mod : ∀ P Q, S2 (P ^ 2 * Q) = P * S2 Q := fun P Q => by
    apply poly12_eq_of_eval; intro q
    rw [map_mul, ← hS2, ← hS2, ← hsec2_Phi2 P q]
    have hmul : sec2 (P ^ 2 * Q) = sec2 P ^ 2 * sec2 Q := by ext p; simp [sec2]
    rw [hmul, ((hσ U2 tangentOpen_U2 (sec2 P) (hsec2 P)).2.2.1 (sec2 Q) (hsec2 Q)).2]; rfl
  let h0 : Poly12 := ∑ ε : Fin 12 → Bool, (S0 (mBool ε)) ^ 2 * mBool (fun i => !(ε i))
  let h1 : Poly12 := ∑ ε : Fin 12 → Bool, (S1 (mBool ε)) ^ 2 * mBool (fun i => !(ε i))
  let h2 : Poly12 := ∑ ε : Fin 12 → Bool, (S2 (mBool ε)) ^ 2 * mBool (fun i => !(ε i))
  have hh0 : ∀ Q, oddPart (h0 * Q) = (S0 Q) ^ 2 := oddPart_splitting_poly S0 hS0_add hS0_mod
  have hh1 : ∀ Q, oddPart (h1 * Q) = (S1 Q) ^ 2 := oddPart_splitting_poly S1 hS1_add hS1_mod
  have hh2 : ∀ Q, oddPart (h2 * Q) = (S2 Q) ^ 2 := oddPart_splitting_poly S2 hS2_add hS2_mod
  have hc1 : coeff oneVec h0 = 1 := by
    have hodd1 : oddPart h0 = 1 := by simpa [hS0_one] using hh0 1
    have hc0 := congrArg (coeff 0) hodd1
    rw [coeff_oddPart, if_pos (fun _ => by simp), zero_add, coeff_one, if_pos rfl] at hc0
    exact hc0
  set N : ℕ := max 20 (h0.support.sup fun m => max (deg1 m) (deg2 m))
  have hN20 : 20 ≤ N := le_max_left _ _
  have hdeg_h0 : ∀ m ∈ h0.support, deg1 m ≤ 2 * N ∧ deg2 m ≤ 2 * N := fun m hm => by
    have hle : max (deg1 m) (deg2 m) ≤ N :=
      le_trans (Finset.le_sup (f := fun m => max (deg1 m) (deg2 m)) hm) (le_max_right _ _)
    have h1 := le_trans (le_max_left _ _) hle
    have h2 := le_trans (le_max_right _ _) hle
    omega
  -- Gluing on U01: X 0 ^ 4 * clear1_raw (2 * N) h0 = X 0 ^ (2 * N) * h1
  have hgl1 : X 0 ^ 4 * clear1_raw (2 * N) h0 = X 0 ^ (2 * N) * h1 := by
    apply eq_of_oddPart_mul_mBool; intro ε
    let Q : Poly12 := clear1_raw 10 (mBool ε)
    have hmb_deg : ∀ m ∈ (mBool ε).support, deg1 m ≤ 10 := fun m hm => by
      unfold mBool at hm; rw [mem_support_iff, coeff_monomial] at hm
      have : m = boolVec ε := by by_contra hne; exact hm (if_neg (Ne.symm hne))
      subst this; exact deg1_boolVec_le ε
    have hQ_eval : ∀ q : Fin 12 → K2, q 0 ≠ 0 →
        eval (psi1_eval q) Q = ((q 0)⁻¹ ^ 5) ^ 2 * eval q (mBool ε) := fun q hq => by
      have hq' : psi1_eval q 0 ≠ 0 := by simpa [psi1_eval] using inv_ne_zero hq
      rw [eval_clear1_raw hmb_deg hq', psi1_eval_invol hq]
      have h0q : psi1_eval q 0 = (q 0)⁻¹ := rfl
      rw [h0q]; ring
    let i0 : U01 ⊆ U0 := Set.inter_subset_left
    let i1 : U01 ⊆ U1 := Set.inter_subset_right
    have hU01_eq : (sec0 (X 0 ^ 5) ∘ Set.inclusion i0) ^ 2 * (sec1 (mBool ε) ∘ Set.inclusion i1) =
        sec0 Q ∘ Set.inclusion i0 := by
      ext p
      set q := fun i => coord1 i ⟨p.1, p.2.2⟩
      have hq0 : q 0 ≠ 0 := coord1_zero_ne_zero_of_mem_U01 p
      have hst1 : SameTangent B2 (Φ1 q) p.1 := sameTangent_Phi1_of_mem_U1 ⟨p.1, p.2.2⟩
      have hst0 : SameTangent B2 (Φ0 (psi1_eval q)) (Φ1 q) := sameTangent_psi1 hq0
      have h0_eq : ∀ R, sec0 R ⟨p.1, p.2.1⟩ = eval (psi1_eval q) R := fun R => by
        rw [← (hsec0 R).1 ⟨Φ1 q, (Phi1_mem_U01 hq0).1⟩ ⟨p.1, p.2.1⟩ hst1,
            ← (hsec0 R).1 ⟨Φ0 (psi1_eval q), Phi0_mem_U0 _⟩ ⟨Φ1 q, (Phi1_mem_U01 hq0).1⟩ hst0,
            hsec0_Phi0]
      have h1_eq : sec1 (mBool ε) ⟨p.1, p.2.2⟩ = eval q (mBool ε) := by
        rw [← (hsec1 (mBool ε)).1 ⟨Φ1 q, Phi1_mem_U1 q⟩ ⟨p.1, p.2.2⟩ hst1, hsec1_Phi1]
      simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Set.inclusion]
      rw [h0_eq (X 0 ^ 5), h0_eq Q, h1_eq, hQ_eval q hq0]
      simp [psi1_eval]
    have hσ_eq := congrArg (σ U01) hU01_eq
    have hres0 := (hσ U0 tangentOpen_U0 (sec0 Q) (hsec0 Q)).2.2.2 U01 tangentOpen_U01 i0
    have hres1 := (hσ U1 tangentOpen_U1 (sec1 (mBool ε)) (hsec1 (mBool ε))).2.2.2 U01 tangentOpen_U01 i1
    have hmod := ((hσ U01 tangentOpen_U01 _ (sectionOn_restrict i0 (hsec0 (X 0 ^ 5)))).2.2.1
      _ (sectionOn_restrict i1 (hsec1 (mBool ε)))).2
    rw [hmod, hres0, hres1] at hσ_eq
    have heval_S : ∀ q : Fin 12 → K2, q 0 ≠ 0 →
        (q 0)⁻¹ ^ 5 * eval q (S1 (mBool ε)) = eval (psi1_eval q) (S0 Q) := fun q hq => by
      have hp := congrFun hσ_eq ⟨Φ1 q, Phi1_mem_U01 hq⟩
      simp only [Pi.mul_apply, Function.comp_apply, Set.inclusion] at hp
      have hst0 := sameTangent_psi1 hq
      have hx5 : sec0 (X 0 ^ 5) ⟨Φ1 q, (Phi1_mem_U01 hq).1⟩ = (q 0)⁻¹ ^ 5 := by
        rw [← (hsec0 (X 0 ^ 5)).1 ⟨Φ0 (psi1_eval q), Phi0_mem_U0 _⟩ ⟨Φ1 q, (Phi1_mem_U01 hq).1⟩ hst0,
            hsec0_Phi0]; simp [psi1_eval]
      have hσQ : σ U0 (sec0 Q) ⟨Φ1 q, (Phi1_mem_U01 hq).1⟩ = eval (psi1_eval q) (S0 Q) := by
        rw [← (hσ U0 tangentOpen_U0 (sec0 Q) (hsec0 Q)).1.1
          ⟨Φ0 (psi1_eval q), Phi0_mem_U0 _⟩ ⟨Φ1 q, (Phi1_mem_U01 hq).1⟩ hst0, hS0]
      rw [hx5, hS1, hσQ] at hp
      exact hp
    set L : ℕ := max 5 (max (Q.support.sup deg1) (((S0 Q) ^ 2).support.sup deg1))
    have hL5 : 5 ≤ L := le_max_left _ _
    have hdeg_Q : ∀ m ∈ Q.support, deg1 m ≤ 2 * L := fun m hm => by
      have hle : deg1 m ≤ L :=
        le_trans (Finset.le_sup (f := deg1) hm) (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    have hdeg_S0Q2 : ∀ m ∈ ((S0 Q) ^ 2).support, deg1 m ≤ 2 * (N + L) := fun m hm => by
      have hle : deg1 m ≤ L :=
        le_trans (Finset.le_sup (f := deg1) hm) (le_trans (le_max_right _ _) (le_max_right _ _))
      omega
    have hdeg_h0Q : ∀ m ∈ (h0 * Q).support, deg1 m ≤ 2 * (N + L) := fun m hm => by
      obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hm
      rw [deg1_add]
      have h1 := (hdeg_h0 a ha).1; have h2 := hdeg_Q b hb; omega
    have hcl_S0Q2 : clear1_raw (2 * (N + L)) ((S0 Q) ^ 2) =
        X 0 ^ (2 * (N + L - 5)) * (S1 (mBool ε)) ^ 2 := by
      apply poly12_eq_of_eval_ne_zero 0; intro q hq
      rw [eval_clear1_raw hdeg_S0Q2 hq, map_mul, map_pow, map_pow, map_pow, eval_X,
          ← heval_S q hq, mul_pow]
      have hsub : 2 * (N + L) = 2 * (N + L - 5) + 10 := by omega
      rw [hsub, pow_add]
      field_simp [hq]
    have hcl_Q : clear1_raw (2 * L) Q = X 0 ^ (2 * (L - 5)) * mBool ε := by
      apply poly12_eq_of_eval_ne_zero 0; intro q hq
      rw [eval_clear1_raw hdeg_Q hq, hQ_eval q hq, map_mul, map_pow, eval_X]
      have hsub : 2 * L = 2 * (L - 5) + 10 := by omega
      rw [hsub, pow_add]
      field_simp [hq]
    have hchain : X 0 ^ (2 * (L - 5)) * oddPart ((X 0 ^ 4 * clear1_raw (2 * N) h0) * mBool ε) =
        X 0 ^ (2 * (L - 5)) * oddPart ((X 0 ^ (2 * N) * h1) * mBool ε) := by
      have hsqL : (X 0 : Poly12) ^ (2 * (L - 5)) = (X 0 ^ (L - 5)) ^ 2 := by
        rw [← pow_mul, mul_comm]
      have hsqN : (X 0 : Poly12) ^ (2 * N) = (X 0 ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
      calc X 0 ^ (2 * (L - 5)) * oddPart ((X 0 ^ 4 * clear1_raw (2 * N) h0) * mBool ε)
          = oddPart (X 0 ^ (2 * (L - 5)) * ((X 0 ^ 4 * clear1_raw (2 * N) h0) * mBool ε)) := by
              rw [hsqL, oddPart_sq_mul]
        _ = oddPart (X 0 ^ 4 * (clear1_raw (2 * N) h0 * clear1_raw (2 * L) Q)) := by
              rw [hcl_Q]; ring_nf
        _ = oddPart (X 0 ^ 4 * clear1_raw (2 * (N + L)) (h0 * Q)) := by
              rw [show 2 * (N + L) = 2 * N + 2 * L by omega,
                  clear1_raw_mul (fun m hm => (hdeg_h0 m hm).1) hdeg_Q]
        _ = clear1_raw (2 * (N + L)) (oddPart (h0 * Q)) := oddPart_clear1_raw hdeg_h0Q
        _ = clear1_raw (2 * (N + L)) ((S0 Q) ^ 2) := by rw [hh0]
        _ = X 0 ^ (2 * (N + L - 5)) * oddPart (h1 * mBool ε) := by rw [hcl_S0Q2, hh1]
        _ = X 0 ^ (2 * (L - 5)) * (X 0 ^ (2 * N) * oddPart (h1 * mBool ε)) := by
              rw [show 2 * (N + L - 5) = 2 * (L - 5) + 2 * N by omega, pow_add, mul_assoc]
        _ = X 0 ^ (2 * (L - 5)) * oddPart ((X 0 ^ (2 * N) * h1) * mBool ε) := by
              rw [hsqN, ← oddPart_sq_mul, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero (0 : Fin 12) : (X 0 : Poly12) ≠ 0)) hchain
  -- Gluing on U02: X 1 ^ 4 * clear2_raw (2 * N) h0 = X 1 ^ (2 * N) * h2
  have hgl2 : X 1 ^ 4 * clear2_raw (2 * N) h0 = X 1 ^ (2 * N) * h2 := by
    apply eq_of_oddPart_mul_mBool; intro ε
    let Q : Poly12 := clear2_inv_raw 10 (mBool ε)
    have hmb_deg : ∀ m ∈ (mBool ε).support, deg2inv m ≤ 10 := fun m hm => by
      unfold mBool at hm; rw [mem_support_iff, coeff_monomial] at hm
      have : m = boolVec ε := by by_contra hne; exact hm (if_neg (Ne.symm hne))
      subst this; exact deg2inv_boolVec_le ε
    have hQ_eval : ∀ q : Fin 12 → K2, q 1 ≠ 0 →
        eval (psi2_eval q) Q = ((q 1)⁻¹ ^ 5) ^ 2 * eval q (mBool ε) := fun q hq => by
      have hq' : psi2_eval q 1 ≠ 0 := by simpa [psi2_eval] using inv_ne_zero hq
      rw [eval_clear2_inv_raw hmb_deg hq', psi2_inv_psi2 hq]
      have h1q : psi2_eval q 1 = (q 1)⁻¹ := rfl
      rw [h1q]; ring
    let i0 : U02 ⊆ U0 := Set.inter_subset_left
    let i2 : U02 ⊆ U2 := Set.inter_subset_right
    have hU02_eq : (sec0 (X 1 ^ 5) ∘ Set.inclusion i0) ^ 2 * (sec2 (mBool ε) ∘ Set.inclusion i2) =
        sec0 Q ∘ Set.inclusion i0 := by
      ext p
      set q := fun i => coord2 i ⟨p.1, p.2.2⟩
      have hq1 : q 1 ≠ 0 := coord2_one_ne_zero_of_mem_U02 p
      have hst2 : SameTangent B2 (Φ2 q) p.1 := sameTangent_Phi2_of_mem_U2 ⟨p.1, p.2.2⟩
      have hst0 : SameTangent B2 (Φ0 (psi2_eval q)) (Φ2 q) := sameTangent_psi2 hq1
      have h0_eq : ∀ R, sec0 R ⟨p.1, p.2.1⟩ = eval (psi2_eval q) R := fun R => by
        rw [← (hsec0 R).1 ⟨Φ2 q, (Phi2_mem_U02 hq1).1⟩ ⟨p.1, p.2.1⟩ hst2,
            ← (hsec0 R).1 ⟨Φ0 (psi2_eval q), Phi0_mem_U0 _⟩ ⟨Φ2 q, (Phi2_mem_U02 hq1).1⟩ hst0,
            hsec0_Phi0]
      have h2_eq : sec2 (mBool ε) ⟨p.1, p.2.2⟩ = eval q (mBool ε) := by
        rw [← (hsec2 (mBool ε)).1 ⟨Φ2 q, Phi2_mem_U2 q⟩ ⟨p.1, p.2.2⟩ hst2, hsec2_Phi2]
      simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Set.inclusion]
      rw [h0_eq (X 1 ^ 5), h0_eq Q, h2_eq, hQ_eval q hq1]
      simp [psi2_eval]
    have hσ_eq := congrArg (σ U02) hU02_eq
    have hres0 := (hσ U0 tangentOpen_U0 (sec0 Q) (hsec0 Q)).2.2.2 U02 tangentOpen_U02 i0
    have hres2 := (hσ U2 tangentOpen_U2 (sec2 (mBool ε)) (hsec2 (mBool ε))).2.2.2 U02 tangentOpen_U02 i2
    have hmod := ((hσ U02 tangentOpen_U02 _ (sectionOn_restrict i0 (hsec0 (X 1 ^ 5)))).2.2.1
      _ (sectionOn_restrict i2 (hsec2 (mBool ε)))).2
    rw [hmod, hres0, hres2] at hσ_eq
    have heval_S : ∀ q : Fin 12 → K2, q 1 ≠ 0 →
        (q 1)⁻¹ ^ 5 * eval q (S2 (mBool ε)) = eval (psi2_eval q) (S0 Q) := fun q hq => by
      have hp := congrFun hσ_eq ⟨Φ2 q, Phi2_mem_U02 hq⟩
      simp only [Pi.mul_apply, Function.comp_apply, Set.inclusion] at hp
      have hst0 := sameTangent_psi2 hq
      have hx5 : sec0 (X 1 ^ 5) ⟨Φ2 q, (Phi2_mem_U02 hq).1⟩ = (q 1)⁻¹ ^ 5 := by
        rw [← (hsec0 (X 1 ^ 5)).1 ⟨Φ0 (psi2_eval q), Phi0_mem_U0 _⟩ ⟨Φ2 q, (Phi2_mem_U02 hq).1⟩ hst0,
            hsec0_Phi0]; simp [psi2_eval]
      have hσQ : σ U0 (sec0 Q) ⟨Φ2 q, (Phi2_mem_U02 hq).1⟩ = eval (psi2_eval q) (S0 Q) := by
        rw [← (hσ U0 tangentOpen_U0 (sec0 Q) (hsec0 Q)).1.1
          ⟨Φ0 (psi2_eval q), Phi0_mem_U0 _⟩ ⟨Φ2 q, (Phi2_mem_U02 hq).1⟩ hst0, hS0]
      rw [hx5, hS2, hσQ] at hp
      exact hp
    set L : ℕ := max 5 (max (Q.support.sup deg2) (((S0 Q) ^ 2).support.sup deg2))
    have hL5 : 5 ≤ L := le_max_left _ _
    have hdeg_Q : ∀ m ∈ Q.support, deg2 m ≤ 2 * L := fun m hm => by
      have hle : deg2 m ≤ L :=
        le_trans (Finset.le_sup (f := deg2) hm) (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    have hdeg_S0Q2 : ∀ m ∈ ((S0 Q) ^ 2).support, deg2 m ≤ 2 * (N + L) := fun m hm => by
      have hle : deg2 m ≤ L :=
        le_trans (Finset.le_sup (f := deg2) hm) (le_trans (le_max_right _ _) (le_max_right _ _))
      omega
    have hdeg_h0Q : ∀ m ∈ (h0 * Q).support, deg2 m ≤ 2 * (N + L) := fun m hm => by
      obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_decomp hm
      rw [deg2_add]
      have h1 := (hdeg_h0 a ha).2; have h2 := hdeg_Q b hb; omega
    have hcl_S0Q2 : clear2_raw (2 * (N + L)) ((S0 Q) ^ 2) =
        X 1 ^ (2 * (N + L - 5)) * (S2 (mBool ε)) ^ 2 := by
      apply poly12_eq_of_eval_ne_zero 1; intro q hq
      rw [eval_clear2_raw hdeg_S0Q2 hq, map_mul, map_pow, map_pow, map_pow, eval_X,
          ← heval_S q hq, mul_pow]
      have hsub : 2 * (N + L) = 2 * (N + L - 5) + 10 := by omega
      rw [hsub, pow_add]
      field_simp [hq]
    have hcl_Q : clear2_raw (2 * L) Q = X 1 ^ (2 * (L - 5)) * mBool ε := by
      apply poly12_eq_of_eval_ne_zero 1; intro q hq
      rw [eval_clear2_raw hdeg_Q hq, hQ_eval q hq, map_mul, map_pow, eval_X]
      have hsub : 2 * L = 2 * (L - 5) + 10 := by omega
      rw [hsub, pow_add]
      field_simp [hq]
    have hchain : X 1 ^ (2 * (L - 5)) * oddPart ((X 1 ^ 4 * clear2_raw (2 * N) h0) * mBool ε) =
        X 1 ^ (2 * (L - 5)) * oddPart ((X 1 ^ (2 * N) * h2) * mBool ε) := by
      have hsqL : (X 1 : Poly12) ^ (2 * (L - 5)) = (X 1 ^ (L - 5)) ^ 2 := by
        rw [← pow_mul, mul_comm]
      have hsqN : (X 1 : Poly12) ^ (2 * N) = (X 1 ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
      calc X 1 ^ (2 * (L - 5)) * oddPart ((X 1 ^ 4 * clear2_raw (2 * N) h0) * mBool ε)
          = oddPart (X 1 ^ (2 * (L - 5)) * ((X 1 ^ 4 * clear2_raw (2 * N) h0) * mBool ε)) := by
              rw [hsqL, oddPart_sq_mul]
        _ = oddPart (X 1 ^ 4 * (clear2_raw (2 * N) h0 * clear2_raw (2 * L) Q)) := by
              rw [hcl_Q]; ring_nf
        _ = oddPart (X 1 ^ 4 * clear2_raw (2 * (N + L)) (h0 * Q)) := by
              rw [show 2 * (N + L) = 2 * N + 2 * L by omega,
                  clear2_raw_mul (fun m hm => (hdeg_h0 m hm).2) hdeg_Q]
        _ = clear2_raw (2 * (N + L)) (oddPart (h0 * Q)) := oddPart_clear2_raw hdeg_h0Q
        _ = clear2_raw (2 * (N + L)) ((S0 Q) ^ 2) := by rw [hh0]
        _ = X 1 ^ (2 * (N + L - 5)) * oddPart (h2 * mBool ε) := by rw [hcl_S0Q2, hh2]
        _ = X 1 ^ (2 * (L - 5)) * (X 1 ^ (2 * N) * oddPart (h2 * mBool ε)) := by
              rw [show 2 * (N + L - 5) = 2 * (L - 5) + 2 * N by omega, pow_add, mul_assoc]
        _ = X 1 ^ (2 * (L - 5)) * oddPart ((X 1 ^ (2 * N) * h2) * mBool ε) := by
              rw [hsqN, ← oddPart_sq_mul, mul_assoc]
    exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero (1 : Fin 12) : (X 1 : Poly12) ≠ 0)) hchain
  -- Extract vanishing of all pole coefficients
  have hvan1 : ∀ v : Fin 12 →₀ ℕ, v 0 + 5 ≤ 2 * N → coeff v (clear1_raw (2 * N) h0) = 0 := fun v hv => by
    have hc := congrArg (coeff (Finsupp.single 0 4 + v)) hgl1
    rw [coeff_X_pow_mul, coeff_X_pow_mul_eq_zero (by simp; omega)] at hc
    exact hc
  have hvan2 : ∀ v : Fin 12 →₀ ℕ, v 1 + 5 ≤ 2 * N → coeff v (clear2_raw (2 * N) h0) = 0 := fun v hv => by
    have hc := congrArg (coeff (Finsupp.single 1 4 + v)) hgl2
    rw [coeff_X_pow_mul, coeff_X_pow_mul_eq_zero (by simp; omega)] at hc
    exact hc
  exact dual_cert_contradiction h0 N hN20 hc1 hdeg_h0 hvan1 hvan2

end

end OMA.P_mo_37632

open OMA.S_mo_37632 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37632.main) := by
  intro hmain
  exact OMA.P_mo_37632.not_frobeniusSplit_G2_B2
    (hmain OMA.P_mo_37632.K2 2 Nat.prime_two 8 OMA.P_mo_37632.G2 OMA.P_mo_37632.B2
      OMA.P_mo_37632.Semisimple_G2 OMA.P_mo_37632.BorelSubgroup_G2_B2)
