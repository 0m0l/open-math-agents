import OMAStatements.S_mo_60793
import Mathlib

-- Credit: @pankajarm

open Matrix

namespace X151w2S

open OMA.S_mo_60793

theorem isU_mul {n : ℕ} {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsUnimodular A) (hB : IsUnimodular B) : IsUnimodular (A * B) := by
  unfold IsUnimodular at *
  rw [det_mul]
  rcases hA with h | h <;> rcases hB with h' | h' <;> simp [h, h']

theorem isU_one {n : ℕ} {R : Type*} [CommRing R] :
    IsUnimodular (1 : Matrix (Fin n) (Fin n) R) := Or.inl det_one

section snf
variable {p q : ℕ}

def Reach (M N : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  ∃ (U : Matrix (Fin p) (Fin p) ℤ) (V : Matrix (Fin q) (Fin q) ℤ),
    IsUnimodular U ∧ IsUnimodular V ∧ N = U * M * V

theorem reach_refl (M : Matrix (Fin p) (Fin q) ℤ) : Reach M M :=
  ⟨1, 1, isU_one, isU_one, by simp⟩

theorem reach_trans {M N K : Matrix (Fin p) (Fin q) ℤ} (h1 : Reach M N) (h2 : Reach N K) :
    Reach M K := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h1
  obtain ⟨U', V', hU', hV', rfl⟩ := h2
  exact ⟨U' * U, V * V', isU_mul hU' hU, isU_mul hV hV', by simp only [Matrix.mul_assoc]⟩

theorem reach_left (M : Matrix (Fin p) (Fin q) ℤ) {U : Matrix (Fin p) (Fin p) ℤ}
    (hU : IsUnimodular U) : Reach M (U * M) := ⟨U, 1, hU, isU_one, by simp⟩

theorem reach_right (M : Matrix (Fin p) (Fin q) ℤ) {V : Matrix (Fin q) (Fin q) ℤ}
    (hV : IsUnimodular V) : Reach M (M * V) := ⟨1, V, isU_one, hV, by simp⟩

theorem isU_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUnimodular (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℤ) := by
  unfold IsUnimodular
  have := det_permutation (R := ℤ) σ
  simp only [Equiv.Perm.permMatrix] at this
  rw [this]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem reach_sub (M : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin p))
    (τ : Equiv.Perm (Fin q)) : Reach M (M.submatrix σ τ) := by
  refine ⟨σ.toPEquiv.toMatrix, τ.symm.toPEquiv.toMatrix, isU_perm _, isU_perm _, ?_⟩
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp

theorem isU_transv {n : ℕ} (i j : Fin n) (h : i ≠ j) (c : ℤ) :
    IsUnimodular (transvection i j c) := Or.inl (det_transvection_of_ne i j h c)

def Cl (t : ℕ) (N : Matrix (Fin p) (Fin q) ℤ) : Prop :=
  (∀ i : Fin p, ∀ j : Fin q, (i.val < t ∨ j.val < t) → i.val ≠ j.val → N i j = 0) ∧
  (∀ i : Fin p, ∀ j : Fin q, i.val = j.val → i.val < t → 0 < N i j)

theorem cl_zero (N : Matrix (Fin p) (Fin q) ℤ) : Cl 0 N :=
  ⟨fun _ _ h => by omega, fun _ _ _ h => by omega⟩

theorem diag_of_cl {t : ℕ} {N : Matrix (Fin p) (Fin q) ℤ} (h : Cl t N) (hp : t ≤ p) (hq : t ≤ q)
    (hz : ∀ i : Fin p, ∀ j : Fin q, t ≤ i.val → t ≤ j.val → N i j = 0) : IsDiagForm N t := by
  refine ⟨hp, hq, fun i j hij => ?_, fun i j hij => ⟨fun hi => h.2 i j hij hi, fun hi => ?_⟩⟩
  · by_cases hc : i.val < t ∨ j.val < t
    · exact h.1 i j hc hij
    · exact hz i j (by omega) (by omega)
  · exact hz i j hi (by omega)

theorem swap_lt {n t : ℕ} {a b x : Fin n} (ha : t ≤ a.val) (hb : t ≤ b.val) (hx : x.val < t) :
    Equiv.swap a b x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; subst h; omega
  · intro h; subst h; omega

theorem swap_ge {n t : ℕ} {a b x : Fin n} (ha : t ≤ a.val) (hb : t ≤ b.val) (hx : t ≤ x.val) :
    t ≤ (Equiv.swap a b x).val := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

theorem cl_swap {t : ℕ} {N : Matrix (Fin p) (Fin q) ℤ} (h : Cl t N) {a b : Fin p} {c e : Fin q}
    (ha : t ≤ a.val) (hb : t ≤ b.val) (hc : t ≤ c.val) (he : t ≤ e.val) :
    Cl t (N.submatrix (Equiv.swap a b) (Equiv.swap c e)) := by
  constructor
  · intro i j hij hne
    simp only [submatrix_apply]
    rcases hij with hi | hj
    · rw [swap_lt ha hb hi]
      by_cases hj : j.val < t
      · rw [swap_lt hc he hj]; exact h.1 i j (Or.inl hi) hne
      · have := swap_ge hc he (x := j) (by omega)
        exact h.1 _ _ (Or.inl hi) (by omega)
    · rw [swap_lt hc he hj]
      by_cases hi : i.val < t
      · rw [swap_lt ha hb hi]; exact h.1 i j (Or.inr hj) hne
      · have := swap_ge ha hb (x := i) (by omega)
        exact h.1 _ _ (Or.inr hj) (by omega)
  · intro i j hij hi
    simp only [submatrix_apply]
    rw [swap_lt ha hb hi, swap_lt hc he (by omega)]
    exact h.2 i j hij hi

end snf
end X151w2S
namespace X151w2S
open OMA.S_mo_60793
section snf2
variable {p q : ℕ}

theorem natAbs_emod_lt (x a : ℤ) (ha : a ≠ 0) : (x % a).natAbs < a.natAbs := by
  have h0 := Int.emod_nonneg x ha
  have h1 := Int.emod_lt x ha
  have : ((x % a).natAbs : ℤ) < (a.natAbs : ℤ) := by
    rw [Int.natCast_natAbs (x % a), abs_of_nonneg h0]; exact h1
  exact_mod_cast this

theorem step_core {t : ℕ} (n : ℕ)
    (IH : ∀ m < n, ∀ N : Matrix (Fin p) (Fin q) ℤ, Cl t N →
      (∃ i j, t ≤ i.val ∧ t ≤ j.val ∧ N i j ≠ 0 ∧ (N i j).natAbs ≤ m) →
        ∃ N', Reach N N' ∧ Cl (t+1) N')
    (N : Matrix (Fin p) (Fin q) ℤ) (hN : Cl t N) (ti : Fin p) (tj : Fin q)
    (hti : ti.val = t) (htj : tj.val = t)
    (ha : N ti tj ≠ 0) (hn : (N ti tj).natAbs ≤ n) : ∃ N', Reach N N' ∧ Cl (t+1) N' := by
  set a := N ti tj with ha_def
  by_cases hcol : ∃ i, ¬ a ∣ N i tj
  · obtain ⟨i, hd⟩ := hcol
    have hi : t ≤ i.val := by
      by_contra hlt
      exact hd (by rw [hN.1 i tj (Or.inl (by omega)) (by omega)]; exact dvd_zero _)
    have hne : i ≠ ti := fun h => by subst h; exact hd (dvd_refl _)
    set N2 := transvection i ti (-(N i tj / a)) * N with hN2
    have hv : ∀ x y, N2 x y = if x = i then N i y + (-(N i tj / a)) * N ti y else N x y := by
      intro x y
      by_cases hx : x = i
      · subst hx; simp [N2]
      · rw [if_neg hx, hN2]; exact transvection_mul_apply_of_ne _ _ x y hx _ _
    have hr : N2 i tj = N i tj % a := by
      rw [hv, if_pos rfl, Int.emod_def]; ring
    have hcl : Cl t N2 := by
      refine ⟨fun x y hxy hne' => ?_, fun x y hxy hx => ?_⟩
      · rw [hv]; split_ifs with h
        · subst h
          rcases hxy with h1 | h1
          · omega
          · rw [hN.1 x y (Or.inr h1) hne', hN.1 ti y (Or.inr h1) (by omega)]; ring
        · exact hN.1 x y hxy hne'
      · rw [hv, if_neg (by intro h; subst h; omega)]; exact hN.2 x y hxy hx
    have hrne : N2 i tj ≠ 0 := by
      rw [hr]; intro h; exact hd (Int.dvd_of_emod_eq_zero h)
    obtain ⟨N', h1, h2⟩ := IH (N2 i tj).natAbs
      (lt_of_lt_of_le (by rw [hr]; exact natAbs_emod_lt _ _ ha) hn) N2 hcl
      ⟨i, tj, hi, by omega, hrne, le_rfl⟩
    exact ⟨N', reach_trans (reach_left N (isU_transv i ti hne _)) h1, h2⟩
  by_cases hrow : ∃ j, ¬ a ∣ N ti j
  · obtain ⟨j, hd⟩ := hrow
    have hj : t ≤ j.val := by
      by_contra hlt
      exact hd (by rw [hN.1 ti j (Or.inr (by omega)) (by omega)]; exact dvd_zero _)
    have hne : j ≠ tj := fun h => by subst h; exact hd (dvd_refl _)
    set N2 := N * transvection tj j (-(N ti j / a)) with hN2
    have hv : ∀ x y, N2 x y = if y = j then N x j + (-(N ti j / a)) * N x tj else N x y := by
      intro x y
      by_cases hy : y = j
      · subst hy; simp [N2]
      · rw [if_neg hy, hN2]; exact mul_transvection_apply_of_ne _ _ x y hy _ _
    have hr : N2 ti j = N ti j % a := by
      rw [hv, if_pos rfl, Int.emod_def]; ring
    have hcl : Cl t N2 := by
      refine ⟨fun x y hxy hne' => ?_, fun x y hxy hx => ?_⟩
      · rw [hv]; split_ifs with h
        · subst h
          rcases hxy with h1 | h1
          · rw [hN.1 x y (Or.inl h1) hne', hN.1 x tj (Or.inl h1) (by omega)]; ring
          · omega
        · exact hN.1 x y hxy hne'
      · rw [hv, if_neg (by intro h; subst h; omega)]; exact hN.2 x y hxy hx
    have hrne : N2 ti j ≠ 0 := by
      rw [hr]; intro h; exact hd (Int.dvd_of_emod_eq_zero h)
    obtain ⟨N', h1, h2⟩ := IH (N2 ti j).natAbs
      (lt_of_lt_of_le (by rw [hr]; exact natAbs_emod_lt _ _ ha) hn) N2 hcl
      ⟨ti, j, by omega, hj, hrne, le_rfl⟩
    exact ⟨N', reach_trans (reach_right N (isU_transv tj j hne.symm _)) h1, h2⟩
  push Not at hcol hrow
  -- clearing
  set c : Fin p → ℤ := fun x => if x = ti then 0 else -(N x tj / a) with hc
  set L : Matrix (Fin p) (Fin p) ℤ := 1 + Matrix.of (fun x y => if y = ti then c x else 0) with hL
  set N3 := L * N with hN3
  have hv3 : ∀ x y, N3 x y = N x y + c x * N ti y := by
    intro x y
    simp only [hN3, hL, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hcl0 : ∀ x : Fin p, x.val < t → c x = 0 := by
    intro x hx
    simp only [hc]
    rw [if_neg (by intro h; subst h; omega), hN.1 x tj (Or.inl hx) (by omega)]; simp
  have hdetL : IsUnimodular L := by
    left
    rw [det_of_isLowerTriangular]
    · apply Finset.prod_eq_one
      intro x _
      simp only [hL, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
      split_ifs with h
      · subst h; simp [hc]
      · rfl
    · intro x y hxy
      have hxy' : x < y := hxy
      simp only [hL, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_ne (ne_of_lt hxy')]
      split_ifs with h
      · subst h; rw [hcl0 x (by have := Fin.lt_def.mp hxy'; omega)]; simp
      · simp
  set c2 : Fin q → ℤ := fun y => if y = tj then 0 else -(N3 ti y / a) with hc2
  set R : Matrix (Fin q) (Fin q) ℤ := 1 + Matrix.of (fun x y => if x = tj then c2 y else 0) with hR
  set N4 := N3 * R with hN4
  have hv4 : ∀ x y, N4 x y = N3 x y + N3 x tj * c2 y := by
    intro x y
    simp only [hN4, hR, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hN3ti : ∀ y, N3 ti y = N ti y := by intro y; rw [hv3]; simp [hc]
  have hcl02 : ∀ y : Fin q, y.val < t → c2 y = 0 := by
    intro y hy
    simp only [hc2]
    rw [if_neg (by intro h; subst h; omega), hN3ti, hN.1 ti y (Or.inr hy) (by omega)]; simp
  have hdetR : IsUnimodular R := by
    left
    rw [det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro x _
      simp only [hR, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
      split_ifs with h
      · subst h; simp [hc2]
      · rfl
    · intro x y hxy
      have hxy' : y < x := hxy
      simp only [hR, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_ne (ne_of_gt hxy')]
      split_ifs with h
      · subst h; rw [hcl02 y (by have := Fin.lt_def.mp hxy'; omega)]; simp
      · simp
  set s : ℤ := if 0 < a then 1 else -1 with hs
  set S : Matrix (Fin p) (Fin p) ℤ := diagonal (fun x => if x = ti then s else 1) with hS
  have hdetS : IsUnimodular S := by
    simp only [IsUnimodular, hS, det_diagonal, Finset.prod_ite_eq', Finset.mem_univ, if_true, hs]
    split_ifs <;> simp
  refine ⟨S * N4, reach_trans (reach_left N hdetL) (reach_trans (reach_right N3 hdetR)
    (reach_left N4 hdetS)), ?_, ?_⟩
  · intro x y hxy hne
    simp only [hS, diagonal_mul]
    rw [hv4, hv3]
    by_cases hx : x.val < t
    · have hx' : x ≠ ti := by intro h; subst h; omega
      rw [hcl0 x hx, hv3, hcl0 x hx, hN.1 x y (Or.inl hx) hne, hN.1 x tj (Or.inl hx) (by omega)]
      simp
    by_cases hy : y.val < t
    · rw [hcl02 y hy, hN.1 x y (Or.inr hy) hne, hN.1 ti y (Or.inr hy) (by omega)]
      simp
    by_cases hxt : x = ti
    · subst hxt
      have hy' : y ≠ tj := by intro h; subst h; omega
      simp only [hc, if_pos rfl, zero_mul, add_zero, hc2, if_neg hy', hN3ti]
      rw [← ha_def, mul_neg, Int.mul_ediv_cancel' (hrow y)]; ring
    · have hyt : y = tj := by
        apply Fin.ext; rcases hxy with h | h <;> omega
      subst hyt
      have : N x y + c x * N ti y = 0 := by
        simp only [hc, if_neg hxt]
        rw [← ha_def, neg_mul, Int.ediv_mul_cancel (hcol x)]; ring
      rw [this, hv3, this]; simp
  · intro x y hxy hx
    simp only [hS, diagonal_mul]
    rw [hv4, hv3]
    by_cases hx' : x.val < t
    · have hx'' : x ≠ ti := by intro h; subst h; omega
      rw [if_neg hx'', hcl0 x hx', hcl02 y (by omega)]
      simpa using hN.2 x y hxy hx'
    · have hxt : x = ti := Fin.ext (by omega)
      have hyt : y = tj := Fin.ext (by omega)
      subst hxt hyt
      have e1 : c x = 0 := by simp [hc]
      have e2 : c2 y = 0 := by simp [hc2]
      rw [if_pos rfl, e1, e2, zero_mul, add_zero, mul_zero, add_zero]
      by_cases h : 0 < a
      · rw [hs, if_pos h, one_mul]; exact h
      · rw [hs, if_neg h]
        have h2 : a < 0 := lt_of_le_of_ne (not_lt.mp h) ha
        show 0 < -1 * a
        linarith

theorem step {t : ℕ} : ∀ n : ℕ, ∀ N : Matrix (Fin p) (Fin q) ℤ, Cl t N →
      (∃ i j, t ≤ i.val ∧ t ≤ j.val ∧ N i j ≠ 0 ∧ (N i j).natAbs ≤ n) →
        ∃ N', Reach N N' ∧ Cl (t+1) N' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro N hN ⟨i0, j0, hi0, hj0, hne, hle⟩
  let ti : Fin p := ⟨t, by omega⟩
  let tj : Fin q := ⟨t, by omega⟩
  have hcl := cl_swap hN (a := ti) (b := i0) (c := tj) (e := j0) (le_refl t) hi0 (le_refl t) hj0
  obtain ⟨N', h1, h2⟩ := step_core n IH _ hcl ti tj rfl rfl
    (by simpa using hne) (by simpa using hle)
  exact ⟨N', reach_trans (reach_sub N _ _) h1, h2⟩

theorem outer : ∀ s t : ℕ, ∀ N : Matrix (Fin p) (Fin q) ℤ, p - t = s → t ≤ p → t ≤ q → Cl t N →
    ∃ N', Reach N N' ∧ ∃ k, IsDiagForm N' k := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
  intro t N hs hp hq hN
  by_cases hz : ∀ i : Fin p, ∀ j : Fin q, t ≤ i.val → t ≤ j.val → N i j = 0
  · exact ⟨N, reach_refl N, t, diag_of_cl hN hp hq hz⟩
  push Not at hz
  obtain ⟨i, j, hi, hj, hne⟩ := hz
  obtain ⟨N', h1, h2⟩ := step (N i j).natAbs N hN ⟨i, j, hi, hj, hne, le_rfl⟩
  obtain ⟨N'', h3, h4⟩ := IH (p - (t+1)) (by omega) (t+1) N' rfl (by omega) (by omega) h2
  exact ⟨N'', reach_trans h1 h3, h4⟩

theorem part1 (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ) :
    ∃ (U : Matrix (Fin p) (Fin p) ℤ) (V : Matrix (Fin q) (Fin q) ℤ) (k : ℕ),
      IsUnimodular U ∧ IsUnimodular V ∧ IsDiagForm (U * M * V) k := by
  obtain ⟨N', ⟨U, V, hU, hV, rfl⟩, k, hk⟩ :=
    outer (p - 0) 0 M rfl (Nat.zero_le _) (Nat.zero_le _) (cl_zero M)
  exact ⟨U, V, k, hU, hV, hk⟩

end snf2
end X151w2S
namespace X151w2S
open OMA.S_mo_60793

def EE {r m : ℕ} (h : r ≤ m) : Fin r ⊕ Fin (m - r) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))

theorem EE_inl {r m : ℕ} (h : r ≤ m) (a : Fin r) : (EE h (Sum.inl a)).val = a.val := by
  simp [EE]

theorem EE_inr {r m : ℕ} (h : r ≤ m) (a : Fin (m - r)) : (EE h (Sum.inr a)).val = r + a.val := by
  simp [EE]

theorem sub_blockDiagId {r m : ℕ} {R : Type*} [CommRing R] (h : r ≤ m)
    (M : Matrix (Fin r) (Fin r) R) :
    (blockDiagId (m := m) M).submatrix (EE h) (EE h) = fromBlocks M 0 0 1 := by
  ext (a|a) (b|b)
  · simp only [submatrix_apply, fromBlocks_apply₁₁, blockDiagId]
    rw [dif_pos (by rw [EE_inl]; exact a.isLt), dif_pos (by rw [EE_inl]; exact b.isLt)]
    congr 1 <;> ext <;> simp [EE_inl]
  · simp only [submatrix_apply, fromBlocks_apply₁₂, blockDiagId]
    rw [dif_pos (by rw [EE_inl]; exact a.isLt), dif_neg (by rw [EE_inr]; omega)]
    rfl
  · simp only [submatrix_apply, fromBlocks_apply₂₁, blockDiagId]
    rw [dif_neg (by rw [EE_inr]; omega), if_neg]
    · rfl
    · intro hc; have := congrArg Fin.val hc; rw [EE_inr, EE_inl] at this; omega
  · simp only [submatrix_apply, fromBlocks_apply₂₂, blockDiagId]
    rw [dif_neg (by rw [EE_inr]; omega), one_apply]
    simp only [(EE h).injective.eq_iff, Sum.inr.injEq]

theorem det_blockDiagId {r m : ℕ} {R : Type*} [CommRing R] (h : r ≤ m)
    (M : Matrix (Fin r) (Fin r) R) : (blockDiagId (m := m) M).det = M.det := by
  rw [← det_submatrix_equiv_self (EE h), sub_blockDiagId h, det_fromBlocks_zero₂₁, det_one,
    mul_one]

theorem sub_blockLower {r m : ℕ} {R : Type*} [CommRing R] (h : r ≤ m)
    (W : Matrix (Fin (m - r)) (Fin r) R) (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    (blockLower (m := m) W Z).submatrix (EE h) (EE h) = fromBlocks 1 0 W Z := by
  ext (a|a) (b|b)
  · simp only [submatrix_apply, fromBlocks_apply₁₁, blockLower]
    rw [dif_pos (by rw [EE_inl]; exact a.isLt), one_apply]
    simp only [(EE h).injective.eq_iff, Sum.inl.injEq]
  · simp only [submatrix_apply, fromBlocks_apply₁₂, blockLower]
    rw [dif_pos (by rw [EE_inl]; exact a.isLt), if_neg]
    · rfl
    · intro hc; have := congrArg Fin.val hc; rw [EE_inr, EE_inl] at this; omega
  · simp only [submatrix_apply, fromBlocks_apply₂₁, blockLower]
    rw [dif_neg (by rw [EE_inr]; omega), dif_pos (by rw [EE_inl]; exact b.isLt)]
    congr 1 <;> ext <;> simp [EE_inl, EE_inr]
  · simp only [submatrix_apply, fromBlocks_apply₂₂, blockLower]
    rw [dif_neg (by rw [EE_inr]; omega), dif_neg (by rw [EE_inr]; omega)]
    congr 1 <;> ext <;> simp [EE_inr]

theorem det_blockLower {r m : ℕ} {R : Type*} [CommRing R] (h : r ≤ m)
    (W : Matrix (Fin (m - r)) (Fin r) R) (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    (blockLower (m := m) W Z).det = Z.det := by
  rw [← det_submatrix_equiv_self (EE h), sub_blockLower h, det_fromBlocks_zero₁₂, det_one,
    one_mul]

theorem map_blockDiagId {r m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin r) (Fin r) R) :
    (blockDiagId (m := m) M).map f = blockDiagId (m := m) (M.map f) := by
  ext i j
  simp only [map_apply, blockDiagId]
  split_ifs <;> simp

theorem map_blockLower {r m : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Matrix (Fin (m - r)) (Fin r) R) (Z : Matrix (Fin (m - r)) (Fin (m - r)) R) :
    (blockLower (m := m) W Z).map f = blockLower (m := m) (W.map f) (Z.map f) := by
  ext i j
  simp only [map_apply, blockLower]
  split_ifs <;> simp

theorem isU_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Matrix (Fin n) (Fin n) R} (h : IsUnimodular M) : IsUnimodular (M.map f) := by
  unfold IsUnimodular at *
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rcases h with h | h <;> simp [h]

theorem isU_of_mul_eq_one {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℤ} (h : M * N = 1) :
    IsUnimodular M := by
  have := congrArg det h
  rw [det_mul, det_one] at this
  exact Int.eq_one_or_neg_one_of_mul_eq_one this

theorem inv_exists {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnimodular U) :
    ∃ U' : Matrix (Fin n) (Fin n) ℤ, U * U' = 1 ∧ U' * U = 1 ∧ IsUnimodular U' := by
  have hu : IsUnit U.det := by
    rcases hU with h | h <;> rw [h]
    · exact isUnit_one
    · exact isUnit_one.neg
  refine ⟨U⁻¹, mul_nonsing_inv U hu, nonsing_inv_mul U hu, isU_of_mul_eq_one (nonsing_inv_mul U hu)⟩

end X151w2S
namespace X151w2S
open OMA.S_mo_60793

theorem map_cast_mul {d : ℕ} {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) (N : Matrix (Fin b) (Fin c) ℤ) :
    (M * N).map (Int.cast : ℤ → ZMod d) = M.map (Int.cast : ℤ → ZMod d) * N.map (Int.cast : ℤ → ZMod d) := by
  have := Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod d))
  simpa using this

theorem liftDiag (d : ℕ) [NeZero d] : ∀ (m : ℕ) (e : Fin m → ZMod d),
    (∏ i, e i = 1 ∨ ∏ i, e i = -1) →
    ∃ M : Matrix (Fin m) (Fin m) ℤ, IsUnimodular M ∧
      M.map (Int.cast : ℤ → ZMod d) = diagonal e
  | 0, e, _ => ⟨1, isU_one, by ext i; exact i.elim0⟩
  | 1, e, h => by
      rw [Fin.prod_univ_one] at h
      rcases h with h | h
      · refine ⟨1, isU_one, ?_⟩
        ext i j; fin_cases i; fin_cases j; simp [h]
      · refine ⟨-1, Or.inr (by simp), ?_⟩
        ext i j; fin_cases i; fin_cases j; simp [h]
  | m+2, e, h => by
      set a := e 0 with ha_def
      set b := e 1 with hb_def
      have hprod : ∏ i, e i = a * (b * ∏ i : Fin m, e i.succ.succ) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; rfl
      have ha : IsUnit a := by
        rcases h with h | h
        · rw [hprod] at h; exact IsUnit.of_mul_eq_one _ h
        · rw [hprod] at h
          exact IsUnit.of_mul_eq_one (-(b * ∏ i : Fin m, e i.succ.succ)) (by rw [mul_neg, h]; ring)
      set e' : Fin (m+1) → ZMod d := Fin.cons (a * b) (fun i => e i.succ.succ) with he'
      have hp' : ∏ i, e' i = ∏ i, e i := by
        rw [Fin.prod_univ_succ, hprod]; simp [he', mul_assoc]
      obtain ⟨M', hM', hmap'⟩ := liftDiag d (m+1) e' (by rw [hp']; exact h)
      have hcop : (a.val).Coprime d :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact ha)
      have hic : IsCoprime ((a.val : ℕ) : ℤ) ((d : ℤ) ^ 2) :=
        (Nat.isCoprime_iff_coprime.mpr hcop).pow_right
      obtain ⟨A, hA⟩ : ∃ A : ℤ, A = ((a.val : ℕ) : ℤ) := ⟨_, rfl⟩
      rw [← hA] at hic
      obtain ⟨u, v, huv⟩ := hic
      set T2 : Matrix (Fin 2) (Fin 2) ℤ := fun x y => if x.val = 0 then
        (if y.val = 0 then A else (d : ℤ)) else
        (if y.val = 0 then -(v * d) else u) with hT2
      have hdT : T2.det = 1 := by
        rw [det_fin_two]; simp only [hT2]; simp
        linear_combination huv
      have hua : (u : ZMod d) * a = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod d) huv
        push_cast at this
        rw [hA] at this
        push_cast at this
        rw [ZMod.natCast_self, ZMod.natCast_zmod_val] at this
        simpa using this
      refine ⟨blockDiagId (m := m+2) T2 * blockLower (m := m+2) (r := 1) 0 M', ?_, ?_⟩
      · apply isU_mul
        · left; rw [det_blockDiagId (by omega), hdT]
        · unfold IsUnimodular; rw [det_blockLower (by omega)]; exact hM'
      · rw [map_cast_mul]
        have h1 := map_blockDiagId (m := m+2) (Int.castRingHom (ZMod d)) T2
        have h2 := map_blockLower (m := m+2) (r := 1) (Int.castRingHom (ZMod d)) 0 M'
        simp only [Int.coe_castRingHom] at h1 h2
        rw [h1, h2]
        have hAa : (A : ZMod d) = a := by rw [hA]; push_cast; exact ZMod.natCast_zmod_val a
        have hB : blockDiagId (m := m+2) (T2.map (Int.cast : ℤ → ZMod d)) = diagonal
            (fun i : Fin (m+2) => if i.val = 0 then a else if i.val = 1 then (u : ZMod d) else 1) := by
          have hT : ∀ x y : Fin 2, (T2.map (Int.cast : ℤ → ZMod d)) x y = if x.val = 0 then
              (if y.val = 0 then a else 0) else (if y.val = 0 then 0 else (u : ZMod d)) := by
            intro x y; rw [Matrix.map_apply]; simp only [hT2]; split_ifs <;> simp [hAa]
          ext i j
          simp only [blockDiagId, diagonal_apply, hT]
          by_cases hi : i.val < 2
          · rw [dif_pos hi]
            by_cases hj : j.val < 2
            · rw [dif_pos hj]
              rcases (by omega : i.val = 0 ∨ i.val = 1) with h1 | h1 <;>
              rcases (by omega : j.val = 0 ∨ j.val = 1) with h2 | h2 <;>
              simp [Fin.ext_iff, h1, h2]
            · rw [dif_neg hj]
              have : i ≠ j := fun h => by subst h; omega
              simp [this]
          · rw [dif_neg hi]
            by_cases hij : i = j
            · subst hij; simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
            · simp [hij]
        have hC : blockLower (m := m+2) (r := 1) ((0 : Matrix (Fin (m+2-1)) (Fin 1) ℤ).map
            (Int.cast : ℤ → ZMod d)) (M'.map (Int.cast : ℤ → ZMod d)) = diagonal
            (fun i : Fin (m+2) => if h : i.val = 0 then 1 else e' ⟨i.val - 1, by omega⟩) := by
          ext i j
          simp only [blockLower, diagonal_apply, hmap']
          by_cases hi : i.val < 1
          · rw [dif_pos hi]
            by_cases hij : i = j
            · subst hij; simp [show i.val = 0 by omega]
            · simp [hij]
          · rw [dif_neg hi]
            by_cases hj : j.val < 1
            · rw [dif_pos hj]
              have : i ≠ j := fun h => by subst h; omega
              simp [this]
            · rw [dif_neg hj]
              by_cases hij : i = j
              · subst hij; simp [show i.val ≠ 0 by omega]
              · have : (⟨i.val - 1, by omega⟩ : Fin (m + 2 - 1)) ≠ ⟨j.val - 1, by omega⟩ := by
                  intro h; apply hij; ext; simp [Fin.ext_iff] at h; omega
                simp [hij, this]
        rw [hB, hC, diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases h0 : i.val = 0
        · have : i = 0 := Fin.ext h0
          subst this; simp [ha_def]
        by_cases h1 : i.val = 1
        · have : i = 1 := Fin.ext h1
          subst this
          simp only [Fin.val_one, if_true, one_ne_zero, if_false, ↓reduceDIte]
          show (u : ZMod d) * e' 0 = e 1
          rw [he', Fin.cons_zero, ← mul_assoc, hua, one_mul]
        · rw [if_neg h0, if_neg h1, dif_neg h0, one_mul]
          have : (⟨i.val - 1, by omega⟩ : Fin (m+1)) = Fin.succ ⟨i.val - 2, by omega⟩ := by
            ext; simp; omega
          rw [this, he', Fin.cons_succ]
          congr 1; ext; simp; omega

end X151w2S
namespace X151w2S
open OMA.S_mo_60793

theorem map_cast_one {d n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ZMod d) = 1 := by
  simp

theorem isU_mapc {d n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (h : IsUnimodular M) :
    IsUnimodular (M.map (Int.cast : ℤ → ZMod d)) := by
  have := isU_map (Int.castRingHom (ZMod d)) h
  simpa using this

theorem part2 (m d : ℕ) (hd : 0 < d) (Xbar : Matrix (Fin m) (Fin m) (ZMod d))
    (hX : IsUnimodular Xbar) :
    ∃ X : Matrix (Fin m) (Fin m) ℤ, IsUnimodular X ∧ X.map (Int.cast : ℤ → ZMod d) = Xbar := by
  haveI : NeZero d := ⟨hd.ne'⟩
  set X0 : Matrix (Fin m) (Fin m) ℤ := Xbar.map (fun z => (z.val : ℤ)) with hX0def
  have hX0 : X0.map (Int.cast : ℤ → ZMod d) = Xbar := by
    ext i j; simp [X0]
  obtain ⟨U, V, k, hU, hV, hD⟩ := part1 m m X0
  set D := U * X0 * V with hDdef
  have hDdiag : D = diagonal (fun i => D i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij]
      exact hD.2.2.1 i j (fun h => hij (Fin.ext h))
  have hDmap : D.map (Int.cast : ℤ → ZMod d) = U.map (Int.cast : ℤ → ZMod d) * Xbar *
      V.map (Int.cast : ℤ → ZMod d) := by
    rw [hDdef, map_cast_mul, map_cast_mul, hX0]
  have hDu : IsUnimodular (D.map (Int.cast : ℤ → ZMod d)) := by
    rw [hDmap]
    exact isU_mul (isU_mul (isU_mapc hU) hX) (isU_mapc hV)
  have hDm2 : D.map (Int.cast : ℤ → ZMod d) = diagonal (fun i => ((D i i : ℤ) : ZMod d)) := by
    conv_lhs => rw [hDdiag]
    rw [diagonal_map (by simp)]
  obtain ⟨M, hM, hMmap⟩ := liftDiag d m (fun i => ((D i i : ℤ) : ZMod d)) (by
    have := hDu
    rw [hDm2] at this
    unfold IsUnimodular at this
    rwa [det_diagonal] at this)
  obtain ⟨U', hUU', hU'U, hU'⟩ := inv_exists hU
  obtain ⟨V', hVV', hV'V, hV'⟩ := inv_exists hV
  refine ⟨U' * M * V', isU_mul (isU_mul hU' hM) hV', ?_⟩
  rw [map_cast_mul, map_cast_mul, hMmap, ← hDm2, hDmap]
  have e1 : U'.map (Int.cast : ℤ → ZMod d) * U.map (Int.cast : ℤ → ZMod d) = 1 := by
    rw [← map_cast_mul, hU'U, map_cast_one]
  have e2 : V.map (Int.cast : ℤ → ZMod d) * V'.map (Int.cast : ℤ → ZMod d) = 1 := by
    rw [← map_cast_mul, hVV', map_cast_one]
  calc U'.map (Int.cast : ℤ → ZMod d) * (U.map (Int.cast : ℤ → ZMod d) * Xbar *
        V.map (Int.cast : ℤ → ZMod d)) * V'.map (Int.cast : ℤ → ZMod d)
      = (U'.map (Int.cast : ℤ → ZMod d) * U.map (Int.cast : ℤ → ZMod d)) * Xbar *
        (V.map (Int.cast : ℤ → ZMod d) * V'.map (Int.cast : ℤ → ZMod d)) := by
          simp only [Matrix.mul_assoc]
    _ = Xbar := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]

end X151w2S
namespace X151w2S
open OMA.S_mo_60793

theorem diag_mul_apply {p q o k : ℕ} {D : Matrix (Fin p) (Fin q) ℤ} (hD : IsDiagForm D k)
    (Y : Matrix (Fin q) (Fin o) ℤ) (i : Fin p) (j : Fin o) :
    (D * Y) i j = if h : i.val < k then D i ⟨i.val, by have := hD.2.1; omega⟩ *
      Y ⟨i.val, by have := hD.2.1; omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val, by have := hD.2.1; omega⟩ : Fin q)]
    · intro t _ ht
      rw [hD.2.2.1 i t (fun h' => ht (Fin.ext h'.symm)), zero_mul]
    · simp
  · apply Finset.sum_eq_zero
    intro t _
    by_cases ht : i.val = t.val
    · rw [(hD.2.2.2 i t ht).2 (by omega), zero_mul]
    · rw [hD.2.2.1 i t ht, zero_mul]

theorem botRows_mul {l m o : ℕ} (k : ℕ) (M : Matrix (Fin l) (Fin m) ℤ)
    (X : Matrix (Fin m) (Fin o) ℤ) : botRows k (M * X) = botRows k M * X := by
  ext i j
  simp [botRows, Matrix.mul_apply]

def top {m o : ℕ} (r : ℕ) (h : r ≤ m) (M : Matrix (Fin m) (Fin o) ℤ) : Matrix (Fin r) (Fin o) ℤ :=
  fun i j => M ⟨i.val, by omega⟩ j

theorem top_mul {m o s r : ℕ} (h : r ≤ m) (M : Matrix (Fin m) (Fin o) ℤ)
    (N : Matrix (Fin o) (Fin s) ℤ) : top r h (M * N) = top r h M * N := by
  ext i j
  simp [top, Matrix.mul_apply]

theorem top_blockDiagId_mul {m o r : ℕ} (h : r ≤ m) (M : Matrix (Fin r) (Fin r) ℤ)
    (N : Matrix (Fin m) (Fin o) ℤ) : top r h (blockDiagId (m := m) M * N) = M * top r h N := by
  ext i j
  simp only [top, Matrix.mul_apply, blockDiagId, dif_pos i.isLt, Fin.eta]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.is_lt, dif_pos]
    rfl
  · intro t _ ht
    have : ¬ t.val < r := by
      intro hlt; apply ht; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨t.val, hlt⟩, by ext; simp⟩
    rw [dif_neg this, zero_mul]

def T0 (r m : ℕ) : Matrix (Fin r) (Fin m) ℤ := fun i j => if i.val = j.val then 1 else 0

theorem top_blockLower {m r : ℕ} (h : r ≤ m) (W : Matrix (Fin (m - r)) (Fin r) ℤ)
    (Z : Matrix (Fin (m - r)) (Fin (m - r)) ℤ) :
    top r h (blockLower (m := m) W Z) = T0 r m := by
  ext i j
  simp only [top, blockLower, T0, dif_pos i.isLt]
  by_cases hij : i.val = j.val
  · rw [if_pos (Fin.ext hij), if_pos hij]
  · rw [if_neg (fun h' => hij (congrArg Fin.val h')), if_neg hij]

theorem sub_inj {m : ℕ} {r : ℕ} (h : r ≤ m) {M N : Matrix (Fin m) (Fin m) ℤ}
    (hMN : M.submatrix (EE h) (EE h) = N.submatrix (EE h) (EE h)) : M = N := by
  ext i j
  have := congrFun (congrFun hMN ((EE h).symm i)) ((EE h).symm j)
  simpa using this

theorem dvd_of_map_eq {d a b o : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) {Xa Xb : Matrix (Fin b) (Fin o) ℤ}
    (h : Xa.map (Int.cast : ℤ → ZMod d) = Xb.map (Int.cast : ℤ → ZMod d)) (i : Fin a) (j : Fin o) :
    (d : ℤ) ∣ (M * Xa) i j - (M * Xb) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro t _
  rw [← mul_sub]
  apply Dvd.dvd.mul_left
  have := congrFun (congrFun h t) j
  simp only [Matrix.map_apply] at this
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this.symm

end X151w2S
namespace X151w2S
open OMA.S_mo_60793

theorem L1 {l m n k : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (C : Matrix (Fin l) (Fin m) ℤ)
    (U : Matrix (Fin l) (Fin l) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnimodular U)
    (hV : IsUnimodular V) (hD : IsDiagForm (U * B * V) k) (X : Matrix (Fin m) (Fin m) ℤ) :
    (∃ Y : Matrix (Fin n) (Fin m) ℤ, A * X + B * Y = C) ↔
      ((∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
        (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ ((U * A * X) i j - (U * C) i j)) ∧
       botRows k (U * A) * X = botRows k (U * C)) := by
  obtain ⟨U', hUU', hU'U, -⟩ := inv_exists hU
  obtain ⟨V', hVV', hV'V, -⟩ := inv_exists hV
  have key : ∀ Y' : Matrix (Fin n) (Fin m) ℤ,
      U * (A * X + B * (V * Y')) = U * A * X + (U * B * V) * Y' := by
    intro Y'; simp only [Matrix.mul_add, Matrix.mul_assoc]
  constructor
  · rintro ⟨Y, hY⟩
    have hY2 : U * A * X + (U * B * V) * (V' * Y) = U * C := by
      rw [← key, ← Matrix.mul_assoc V V' Y, hVV', Matrix.one_mul, hY]
    refine ⟨fun i hi j => ?_, ?_⟩
    · have := congrFun (congrFun hY2 i) j
      rw [Matrix.add_apply, diag_mul_apply hD, dif_pos hi] at this
      exact ⟨-(V' * Y) ⟨i.val, by have := hD.2.1; omega⟩ j, by linarith⟩
    · rw [← botRows_mul]
      ext i j
      have := congrFun (congrFun hY2 ⟨k + i.val, by omega⟩) j
      rw [Matrix.add_apply, diag_mul_apply hD, dif_neg (by simp)] at this
      simp only [botRows]
      simpa using this
  · rintro ⟨h1, h2⟩
    set Y' : Matrix (Fin n) (Fin m) ℤ := fun t j => if ht : t.val < k then
      ((U * C) ⟨t.val, by have := hD.1; omega⟩ j - (U * A * X) ⟨t.val, by have := hD.1; omega⟩ j) /
        (U * B * V) ⟨t.val, by have := hD.1; omega⟩ t else 0 with hY'
    refine ⟨V * Y', ?_⟩
    have hE : U * A * X + (U * B * V) * Y' = U * C := by
      ext i j
      rw [Matrix.add_apply, diag_mul_apply hD]
      split_ifs with hi
      · simp only [hY', dif_pos hi, Fin.eta]
        rw [Int.mul_ediv_cancel']
        · ring
        · have := h1 i hi j
          rw [← dvd_neg] at this
          simpa using this
      · have := congrFun (congrFun h2 ⟨i.val - k, by omega⟩) j
        rw [← botRows_mul] at this
        simp only [botRows] at this
        have e : (⟨k + (i.val - k), by omega⟩ : Fin l) = i := Fin.ext (by simp; omega)
        simp only [e] at this
        rw [this]; ring
    have h3 : U * (A * X + B * (V * Y')) = U * C := by rw [key, hE]
    calc A * X + B * (V * Y') = U' * (U * (A * X + B * (V * Y'))) := by
          rw [← Matrix.mul_assoc U' U, hU'U, Matrix.one_mul]
      _ = C := by rw [h3, ← Matrix.mul_assoc U' U, hU'U, Matrix.one_mul]

theorem L2 {p m : ℕ} (A0 C0 : Matrix (Fin p) (Fin m) ℤ) (P : Matrix (Fin p) (Fin p) ℤ)
    (Q Q' : Matrix (Fin m) (Fin m) ℤ) (hP : IsUnimodular P) (hQQ' : Q * Q' = 1)
    (X : Matrix (Fin m) (Fin m) ℤ) :
    A0 * X = C0 ↔ (P * A0 * Q) * (Q' * X) = P * C0 := by
  obtain ⟨P', hPP', hP'P, -⟩ := inv_exists hP
  have e : (P * A0 * Q) * (Q' * X) = P * (A0 * X) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ', Matrix.one_mul, Matrix.mul_assoc]
  rw [e]
  constructor
  · intro h; rw [h]
  · intro h
    calc A0 * X = P' * (P * (A0 * X)) := by rw [← Matrix.mul_assoc P' P, hP'P, Matrix.one_mul]
      _ = C0 := by rw [h, ← Matrix.mul_assoc P' P, hP'P, Matrix.one_mul]

theorem L3 {p m r : ℕ} {S : Matrix (Fin p) (Fin m) ℤ} (hS : IsDiagForm S r)
    (X' : Matrix (Fin m) (Fin m) ℤ) (PC : Matrix (Fin p) (Fin m) ℤ) :
    S * X' = PC ↔ ((∀ (i : Fin p) (j : Fin m), r ≤ i.val → PC i j = 0) ∧
      (∀ (i : Fin r) (j : Fin m), S ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩
        ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ ∣ PC ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ j) ∧
      top r hS.2.1 X' = quotRows hS.1 hS.2.1 S PC) := by
  have hpos : ∀ (i : Fin r), 0 < S ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩
      ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ := fun i => (hS.2.2.2 _ _ rfl).1 i.isLt
  constructor
  · intro h
    refine ⟨fun i j hi => ?_, fun i j => ?_, ?_⟩
    · rw [← h, diag_mul_apply hS, dif_neg (by omega)]
    · rw [← h, diag_mul_apply hS, dif_pos i.isLt]
      exact Dvd.intro _ rfl
    · ext i j
      simp only [top, quotRows]
      rw [← h, diag_mul_apply hS, dif_pos i.isLt, Int.mul_ediv_cancel_left _ (hpos i).ne']
  · rintro ⟨h1, h2, h3⟩
    ext i j
    rw [diag_mul_apply hS]
    split_ifs with hi
    · have := congrFun (congrFun h3 ⟨i.val, hi⟩) j
      simp only [top, quotRows] at this
      rw [this]
      exact Int.mul_ediv_cancel' (h2 ⟨i.val, hi⟩ j)
    · exact (h1 i j (by omega)).symm

end X151w2S
namespace X151w2S
open OMA.S_mo_60793

theorem map_bDc {d m r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    blockDiagId (m := m) (M.map (Int.cast : ℤ → ZMod d)) =
      (blockDiagId (m := m) M).map (Int.cast : ℤ → ZMod d) := by
  have := map_blockDiagId (m := m) (Int.castRingHom (ZMod d)) M
  simpa using this.symm

theorem map_bLc {d m r : ℕ} (W : Matrix (Fin (m - r)) (Fin r) ℤ)
    (Z : Matrix (Fin (m - r)) (Fin (m - r)) ℤ) :
    blockLower (m := m) (W.map (Int.cast : ℤ → ZMod d)) (Z.map (Int.cast : ℤ → ZMod d)) =
      (blockLower (m := m) W Z).map (Int.cast : ℤ → ZMod d) := by
  have := map_blockLower (m := m) (Int.castRingHom (ZMod d)) W Z
  simpa using this.symm

theorem part3 :
    ∀ (l m n : ℕ)
      (A : Matrix (Fin l) (Fin m) ℤ)
      (B : Matrix (Fin l) (Fin n) ℤ)
      (C : Matrix (Fin l) (Fin m) ℤ)
      (U : Matrix (Fin l) (Fin l) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) (k : ℕ),
      IsUnimodular U → IsUnimodular V →
      ∀ (hD : IsDiagForm (U * B * V) k) (d : ℕ), 0 < d →
      (∀ (i : Fin l) (hi : i.val < k),
        (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ (d : ℤ)) →
      ∀ (P : Matrix (Fin (l - k)) (Fin (l - k)) ℤ) (Q : Matrix (Fin m) (Fin m) ℤ) (r : ℕ),
      IsUnimodular P → IsUnimodular Q →
      ∀ (hS : IsDiagForm (P * botRows k (U * A) * Q) r)
        (U_R U_R_inv : Matrix (Fin r) (Fin r) ℤ)
        (V_R V_R_inv : Matrix (Fin m) (Fin m) ℤ) (r' : ℕ),
      U_R * U_R_inv = 1 → U_R_inv * U_R = 1 →
      V_R * V_R_inv = 1 → V_R_inv * V_R = 1 →
      IsDiagForm
        (U_R * quotRows hS.1 hS.2.1 (P * botRows k (U * A) * Q) (P * botRows k (U * C)) * V_R)
        r' →
      ((∃ (X : Matrix (Fin m) (Fin m) ℤ),
          IsUnimodular X ∧ ∃ (Y : Matrix (Fin n) (Fin m) ℤ), A * X + B * Y = C) ↔
        (∀ (i : Fin (l - k)) (j : Fin m), r ≤ i.val → (P * botRows k (U * C)) i j = 0) ∧
        (∀ (i : Fin r) (j : Fin m),
          (P * botRows k (U * A) * Q)
            ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ ∣
            (P * botRows k (U * C)) ⟨i.val, lt_of_lt_of_le i.isLt hS.1⟩ j) ∧
        (r' = r ∧ ∀ (i : Fin r),
          (U_R * quotRows hS.1 hS.2.1 (P * botRows k (U * A) * Q) (P * botRows k (U * C)) * V_R)
            i ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ = 1) ∧
        (∃ (W : Matrix (Fin (m - r)) (Fin r) (ZMod d))
           (Z : Matrix (Fin (m - r)) (Fin (m - r)) (ZMod d)),
          IsUnimodular Z ∧
          let Xbar : Matrix (Fin m) (Fin m) (ZMod d) :=
            Q.map (Int.cast : ℤ → ZMod d) *
            blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) *
            blockLower W Z *
            V_R_inv.map (Int.cast : ℤ → ZMod d)
          let Xlift : Matrix (Fin m) (Fin m) ℤ := Xbar.map (fun z => (z.val : ℤ))
          ∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
            (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣
              ((U * A * Xlift) i j - (U * C) i j)))
  := by
  intro l m n A B C U V k hU hV hD d hd hdd P Q r hP hQ hS U_R U_R_inv V_R V_R_inv r' h1 h2 h3 h4 hT
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨Q', hQQ', hQ'Q, hQ'⟩ := inv_exists hQ
  set S := P * botRows k (U * A) * Q with hSdef
  set PC := P * botRows k (U * C) with hPCdef
  set R := quotRows hS.1 hS.2.1 S PC with hRdef
  set T := U_R * R * V_R with hTdef
  have hrm : r ≤ m := hS.2.1
  have hUR : IsUnimodular U_R := isU_of_mul_eq_one h1
  have hURi : IsUnimodular U_R_inv := isU_of_mul_eq_one h2
  have hVR : IsUnimodular V_R := isU_of_mul_eq_one h3
  have hVRi : IsUnimodular V_R_inv := isU_of_mul_eq_one h4
  have hBot := fun X => (L2 (botRows k (U * A)) (botRows k (U * C)) P Q Q' hP hQQ' X).trans
    (L3 hS (Q' * X) PC)
  have hTrans : ∀ Xa Xb : Matrix (Fin m) (Fin m) ℤ,
      Xa.map (Int.cast : ℤ → ZMod d) = Xb.map (Int.cast : ℤ → ZMod d) →
      (∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
        (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ ((U * A * Xa) i j - (U * C) i j)) →
      (∀ (i : Fin l) (hi : i.val < k) (j : Fin m),
        (U * B * V) i ⟨i.val, lt_of_lt_of_le hi hD.2.1⟩ ∣ ((U * A * Xb) i j - (U * C) i j)) := by
    intro Xa Xb hab ha i hi j
    have e1 := dvd_trans (hdd i hi) (dvd_of_map_eq (U * A) hab i j)
    have e2 := dvd_sub (ha i hi j) e1
    have e3 : (U * A * Xa) i j - (U * C) i j - ((U * A * Xa) i j - (U * A * Xb) i j) =
      (U * A * Xb) i j - (U * C) i j := by ring
    rwa [e3] at e2
  have mkT0 : (∀ i : Fin r, T i ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ = 1) → T = T0 r m := by
    intro hd1
    ext i j
    simp only [T0]
    split_ifs with hij
    · have : j = ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ := Fin.ext hij.symm
      rw [this]; exact hd1 i
    · exact hT.2.2.1 i j hij
  constructor
  · rintro ⟨X, hXu, hXY⟩
    obtain ⟨htop, hbot⟩ := (L1 A B C U V hU hV hD X).mp hXY
    obtain ⟨c1, c2, c3⟩ := (hBot X).mp hbot
    set X' := Q' * X with hX'def
    have hX'u : IsUnimodular X' := isU_mul hQ' hXu
    set G := blockDiagId (m := m) U_R * X' * V_R with hGdef
    have hGu : IsUnimodular G := isU_mul (isU_mul (by
      unfold IsUnimodular; rw [det_blockDiagId hrm]; exact hUR) hX'u) hVR
    have hGtop : top r hrm G = T := by rw [hGdef, top_mul, top_blockDiagId_mul, c3]
    have hGrow : ∀ (i : Fin r) (j : Fin m), G ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ j = T i j :=
      fun i j => congrFun (congrFun hGtop i) j
    have hdet0 : G.det ≠ 0 := by rcases hGu with h | h <;> rw [h] <;> norm_num
    have hrr : r' = r := by
      have := hT.1
      by_contra hne
      have hlt : r' < r := by omega
      apply hdet0
      apply det_eq_zero_of_row_eq_zero (⟨r', by omega⟩ : Fin m)
      intro j
      have := hGrow ⟨r', hlt⟩ j
      rw [this]
      by_cases hj : r' = j.val
      · exact (hT.2.2.2 ⟨r', hlt⟩ j hj).2 le_rfl
      · exact hT.2.2.1 ⟨r', hlt⟩ j hj
    have hdiag1 : ∀ i : Fin r, T i ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ = 1 := by
      intro i
      set i' : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hS.2.1⟩ with hi'
      have hrow : G i' = T i i' • Pi.single i' 1 := by
        funext j
        rw [hGrow i j]
        by_cases hj : j = i'
        · subst hj; simp
        · simp only [Pi.smul_apply, Pi.single_apply, hj, if_false, smul_zero]
          exact hT.2.2.1 i j (fun h => hj (Fin.ext h.symm))
      have hdvd : T i i' ∣ G.det := by
        have : G = updateRow G i' (T i i' • Pi.single i' 1) := by rw [← hrow, updateRow_eq_self]
        rw [this, det_updateRow_smul]; exact Dvd.intro _ rfl
      have hpos : 0 < T i i' := (hT.2.2.2 i i' rfl).1 (by omega)
      have : T i i' ∣ 1 := by
        rcases hGu with h | h <;> rw [h] at hdvd
        · exact hdvd
        · exact (dvd_neg).mp hdvd
      exact Int.eq_one_of_dvd_one hpos.le this
    refine ⟨c1, c2, ⟨hrr, hdiag1⟩, ?_⟩
    have hT0 := mkT0 hdiag1
    set X'' := X' * V_R with hX''def
    have htopX'' : top r hrm X'' = U_R_inv * T0 r m := by
      rw [hX''def, top_mul, c3, ← hT0, hTdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2,
        Matrix.one_mul]
    set W : Matrix (Fin (m - r)) (Fin r) ℤ :=
      fun i j => X'' ⟨r + i.val, by omega⟩ ⟨j.val, by omega⟩ with hW
    set Z : Matrix (Fin (m - r)) (Fin (m - r)) ℤ :=
      fun i j => X'' ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩ with hZ
    have hX''eq : X'' = blockDiagId (m := m) U_R_inv * blockLower (m := m) W Z := by
      apply sub_inj hrm
      conv_rhs => rw [← submatrix_mul_equiv _ _ _ (EE hrm) _, sub_blockDiagId hrm,
        sub_blockLower hrm, fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
        Matrix.one_mul]
      ext (a|a) (b|b)
      · have := congrFun (congrFun htopX'' a) (EE hrm (Sum.inl b))
        simp only [top] at this
        simp only [submatrix_apply, fromBlocks_apply₁₁]
        rw [show EE hrm (Sum.inl a) = ⟨a.val, by omega⟩ from Fin.ext (EE_inl _ _), this,
          Matrix.mul_apply]
        rw [Finset.sum_eq_single b]
        · simp [T0, EE_inl]
        · intro t _ htb
          simp only [T0, EE_inl]
          rw [if_neg (fun h => htb (Fin.ext h)), mul_zero]
        · simp
      · have := congrFun (congrFun htopX'' a) (EE hrm (Sum.inr b))
        simp only [top] at this
        simp only [submatrix_apply, fromBlocks_apply₁₂]
        rw [show EE hrm (Sum.inl a) = ⟨a.val, by omega⟩ from Fin.ext (EE_inl _ _), this,
          Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro t _
        simp only [T0, EE_inr]
        rw [if_neg (by omega), mul_zero]
      · simp only [submatrix_apply, fromBlocks_apply₂₁, hW]
        congr 1 <;> ext <;> simp [EE_inl, EE_inr]
      · simp only [submatrix_apply, fromBlocks_apply₂₂, hZ]
        congr 1 <;> ext <;> simp [EE_inl, EE_inr]
    have hZu : IsUnimodular Z := by
      have hX''u : IsUnimodular X'' := isU_mul hX'u hVR
      have hdet : X''.det = U_R_inv.det * Z.det := by
        rw [hX''eq, det_mul, det_blockDiagId hrm, det_blockLower hrm]
      have hunit : IsUnit X''.det := by
        rcases hX''u with h | h <;> rw [h]
        · exact isUnit_one
        · exact isUnit_one.neg
      rw [hdet] at hunit
      exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right hunit)
    refine ⟨W.map (Int.cast : ℤ → ZMod d), Z.map (Int.cast : ℤ → ZMod d), isU_mapc hZu, ?_⟩
    intro Xbar Xlift i hi j
    have hXbar : Xbar = X.map (Int.cast : ℤ → ZMod d) := by
      show (Q.map (Int.cast : ℤ → ZMod d) * blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) *
        blockLower (W.map (Int.cast : ℤ → ZMod d)) (Z.map (Int.cast : ℤ → ZMod d)) *
        V_R_inv.map (Int.cast : ℤ → ZMod d)) = _
      rw [map_bDc, map_bLc, ← map_cast_mul, ← map_cast_mul, ← map_cast_mul]
      congr 1
      rw [Matrix.mul_assoc Q, ← hX''eq, hX''def, hX'def]
      simp only [← Matrix.mul_assoc]
      rw [hQQ', Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one]
    have hlift : X.map (Int.cast : ℤ → ZMod d) = Xlift.map (Int.cast : ℤ → ZMod d) := by
      ext a b
      show _ = (((Xbar a b).val : ℤ) : ZMod d)
      rw [hXbar]; simp
    exact hTrans X Xlift hlift htop i hi j
  · rintro ⟨c1, c2, ⟨hrr, hdiag1⟩, W, Z, hZ, hdiv⟩
    have hT0 := mkT0 hdiag1
    obtain ⟨Zt, hZtu, hZtmap⟩ := part2 (m - r) d hd Z hZ
    set Wt : Matrix (Fin (m - r)) (Fin r) ℤ := W.map (fun z => (z.val : ℤ)) with hWtdef
    have hWt : Wt.map (Int.cast : ℤ → ZMod d) = W := by ext; simp [Wt]
    set X := Q * blockDiagId (m := m) U_R_inv * blockLower (m := m) Wt Zt * V_R_inv with hXdef
    have hXu : IsUnimodular X := by
      refine isU_mul (isU_mul (isU_mul hQ ?_) ?_) hVRi
      · unfold IsUnimodular; rw [det_blockDiagId hrm]; exact hURi
      · unfold IsUnimodular; rw [det_blockLower hrm]; exact hZtu
    refine ⟨X, hXu, (L1 A B C U V hU hV hD X).mpr ⟨?_, ?_⟩⟩
    · intro i hi j
      have hd' := hdiv i hi j
      set Xbar : Matrix (Fin m) (Fin m) (ZMod d) := Q.map (Int.cast : ℤ → ZMod d) *
        blockDiagId (U_R_inv.map (Int.cast : ℤ → ZMod d)) * blockLower W Z *
        V_R_inv.map (Int.cast : ℤ → ZMod d) with hXbar_def
      have hXbar : Xbar = X.map (Int.cast : ℤ → ZMod d) := by
        rw [hXbar_def, ← hWt, ← hZtmap, map_bDc, map_bLc, ← map_cast_mul, ← map_cast_mul,
          ← map_cast_mul]
      have hlift : (Xbar.map (fun z => (z.val : ℤ))).map (Int.cast : ℤ → ZMod d) =
          X.map (Int.cast : ℤ → ZMod d) := by
        ext a b; rw [← hXbar]; simp
      exact hTrans _ X hlift (fun i hi j => hdiv i hi j) i hi j
    · rw [hBot X]
      refine ⟨c1, c2, ?_⟩
      have : Q' * X = blockDiagId (m := m) U_R_inv * blockLower (m := m) Wt Zt * V_R_inv := by
        simp only [hXdef, ← Matrix.mul_assoc, hQ'Q, Matrix.one_mul]
      rw [this, top_mul, top_blockDiagId_mul, top_blockLower, ← hT0, hTdef]
      simp only [← Matrix.mul_assoc]
      rw [h2, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one]

end X151w2S

theorem OMA.solution : type_of% @OMA.S_mo_60793.main :=
  ⟨X151w2S.part1, fun m d hd Xbar hX => X151w2S.part2 m d hd Xbar hX, X151w2S.part3⟩
