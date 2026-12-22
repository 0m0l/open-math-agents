import OMAStatements.S_mo_495775

namespace OMA.S_mo_495775

open Matrix Matrix.SpecialLinearGroup
open scoped Kronecker

abbrev M (ι : Type) := Matrix ι ι ℂ

def realGroup (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (SL ι) :=
  (Matrix.SpecialLinearGroup.map Complex.ofRealHom).range

private theorem realEntry {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : SL ι} (hg : g ∈ realGroup ι) (i j : ι) : ((g : M ι) i j).im = 0 := by
  obtain ⟨a, rfl⟩ := hg
  exact Complex.ofReal_im _

private theorem realTransvection {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (t : ℝ) :
    SpecialLinearGroup.transvection hij (t : ℂ) ∈ realGroup ι := by
  refine ⟨SpecialLinearGroup.transvection hij t, Subtype.ext (Matrix.ext fun a b => ?_)⟩
  change (Complex.ofRealHom ((Matrix.transvection i j t) a b)) =
    (Matrix.transvection i j (t : ℂ)) a b
  simp only [Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

private theorem nonmonomial : ¬ Monomializable (realGroup (Pair 2)) := by
  intro h
  obtain ⟨P, Q, hPQ, hQP, hmono⟩ := h
  let i : Pair 2 := (0, 0)
  let j : Pair 2 := (1, 1)
  have hij : i ≠ j := by decide
  let E : M (Pair 2) := Matrix.single i j 1
  let X : M (Pair 2) := P * E * Q
  have hE : E * E = 0 := by
    simp [E, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  have hX : X * X = 0 := calc
    X * X = P * E * (Q * P) * E * Q := by simp only [X, mul_assoc]
    _ = 0 := by rw [hQP, mul_one, mul_assoc P E E, hE, mul_zero, zero_mul]
  have hg₁ : (P * (SpecialLinearGroup.transvection hij (1 : ℂ) : M (Pair 2)) * Q) =
      1 + X := by
    simp [SpecialLinearGroup.transvection_coe, mul_add, add_mul, hPQ, X, E]
  have hg₂ : (P * (SpecialLinearGroup.transvection hij (2 : ℂ) : M (Pair 2)) * Q) =
      1 + (X + X) := by
    have hsingle : Matrix.single i j (2 : ℂ) = E + E := by
      rw [← Matrix.single_add]
      norm_num [E]
    simp [SpecialLinearGroup.transvection_coe, hsingle,
      mul_add, add_mul, hPQ, X]
  have hoff (a b : Pair 2) (hab : a ≠ b) : X a b = 0 := by
    by_contra hne
    have hs (t : ℝ) := hmono _ (realTransvection hij t) a a b hab
    have h₁ := hs 1
    have h₂ := hs 2
    change (_ = 0 ∨ _) at h₁ h₂
    push_cast at h₁ h₂
    rw [hg₁] at h₁
    rw [hg₂] at h₂
    simp [hab, hne] at h₁ h₂
    have hf : (1 : ℂ) = 0 := by linear_combination 2 * h₁ - h₂
    exact one_ne_zero hf
  have hdiag : X = Matrix.diagonal (fun a => X a a) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp
    · simp [h, hoff _ _ h]
  have hzero : X = 0 := by
    suffices hd : ∀ a, X a a = 0 by rw [hdiag]; simp [hd]
    intro a
    have he := congrArg (fun T : M (Pair 2) => T a a) hX
    have hh : X a a * X a a = 0 := by
      have hm : X * X = Matrix.diagonal (fun a => X a a) *
          Matrix.diagonal (fun a => X a a) := congrArg₂ (· * ·) hdiag hdiag
      rw [hm, diagonal_mul_diagonal] at he
      simpa using he
    exact (mul_eq_zero.mp hh).elim id id
  have hz : E = 0 := calc
    E = Q * X * P := by
      simp only [X, ← mul_assoc, hQP, one_mul]
      rw [mul_assoc E Q P, hQP, mul_one]
    _ = 0 := by simp [hzero]
  have he := congrArg (fun T : M (Pair 2) => T i j) hz
  simp [E] at he

private def e : Pair 2 := (0, 0)

private def line : Submodule ℂ (Pair 2 → ℂ) where
  carrier := {x | ∀ j, j ≠ e → x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb j hj
    change a j + b j = 0
    rw [ha j hj, hb j hj, add_zero]
  smul_mem' := by
    intro c x hx j hj
    change c * x j = 0
    rw [hx j hj, mul_zero]

private theorem line_invariant
    {H : Subgroup (SL (Pair 2))} (hlocal : ∀ h ∈ H, LocalTensor h)
    (hnorm : Normalizes (realGroup (Pair 2)) H) (h : SL (Pair 2)) (hh : h ∈ H) :
    ∀ j, j ≠ e → (h : M (Pair 2)) j e = 0 := by
  let minor (T : M (Pair 2)) : ℂ :=
    T (0, 0) e * T (1, 1) e - T (0, 1) e * T (1, 0) e
  have hminor (g : SL (Pair 2)) (hg : g ∈ H) : minor (g : M (Pair 2)) = 0 := by
    obtain ⟨A, B, hAB⟩ := hlocal g hg
    rw [hAB]
    change (A : M (Fin 2)) 0 0 * (B : M (Fin 2)) 0 0 *
        ((A : M (Fin 2)) 1 0 * (B : M (Fin 2)) 1 0) -
      (A : M (Fin 2)) 0 0 * (B : M (Fin 2)) 1 0 *
        ((A : M (Fin 2)) 1 0 * (B : M (Fin 2)) 0 0) = 0
    ring
  let A : M (Pair 2) := h
  have changeRows (a b j : Pair 2) (haj : a ≠ j) (hbj : b ≠ j)
      (hje : j ≠ e) (t : ℝ) :
      minor (Matrix.transvection a j (t : ℂ) * (Matrix.transvection b j (t : ℂ) * A)) = 0 := by
    let ga := SpecialLinearGroup.transvection haj (t : ℂ)
    let gb := SpecialLinearGroup.transvection hbj (t : ℂ)
    have hm := hminor (ga * gb * h * (ga * gb)⁻¹)
      (hnorm _ ((realGroup _).mul_mem (realTransvection haj t) (realTransvection hbj t)) h hh)
    have hcol (k : Pair 2) :
        ((ga * gb * h * (ga * gb)⁻¹ : SL (Pair 2)) : M (Pair 2)) k e =
          (Matrix.transvection a j (t : ℂ) * (Matrix.transvection b j (t : ℂ) * A)) k e := by
      simp only [ga, gb, _root_.mul_inv_rev, SpecialLinearGroup.transvection_inv, coe_mul]
      change ((Matrix.transvection a j (t : ℂ) * Matrix.transvection b j (t : ℂ) * A) *
        (Matrix.transvection b j (-(t : ℂ)) * Matrix.transvection a j (-(t : ℂ)))) k e = _
      rw [← mul_assoc _ (Matrix.transvection b j (-(t : ℂ))) _,
        Matrix.mul_transvection_apply_of_ne _ _ _ _ (Ne.symm hje),
        Matrix.mul_transvection_apply_of_ne _ _ _ _ (Ne.symm hje), mul_assoc]
    simpa only [minor, hcol] using hm
  have extract (x y z w v : ℂ) (h0 : x * y - z * w = 0)
      (h1 : (x + v) * (y + v) - z * w = 0)
      (hm : (x - v) * (y - v) - z * w = 0) : v = 0 := by
    have hv : v * v = 0 := by linear_combination (h1 + hm) / 2 - h0
    exact (mul_eq_zero.mp hv).elim id id
  intro j hje
  have hd (hj0 : (0, 0) ≠ j) (hj1 : (1, 1) ≠ j) :
      A j e = 0 := by
    have ht (t : ℝ) :
        (A (0, 0) e + (t : ℂ) * A j e) * (A (1, 1) e + (t : ℂ) * A j e) -
          A (0, 1) e * A (1, 0) e = 0 := by
      simpa [minor, Ne.symm hj1, show ((0, 0) : Pair 2) ≠ (1, 1) by decide,
        show ((1, 1) : Pair 2) ≠ (0, 0) by decide,
        show ((0, 1) : Pair 2) ≠ (0, 0) by decide, show ((1, 0) : Pair 2) ≠ (0, 0) by decide,
        show ((0, 1) : Pair 2) ≠ (1, 1) by decide, show ((1, 0) : Pair 2) ≠ (1, 1) by decide] using
        changeRows (0, 0) (1, 1) j hj0 hj1 hje t
    exact extract _ _ _ _ _ (by simpa using ht 0) (by simpa using ht 1)
      (by simpa [sub_eq_add_neg] using ht (-1))
  have ho (hj0 : (0, 1) ≠ j) (hj1 : (1, 0) ≠ j) :
      A j e = 0 := by
    have ht (t : ℝ) :
        (A (0, 1) e + (t : ℂ) * A j e) * (A (1, 0) e + (t : ℂ) * A j e) -
          A (0, 0) e * A (1, 1) e = 0 := by
      have hm := changeRows (0, 1) (1, 0) j hj0 hj1 hje t
      simp [minor, Ne.symm hj1, show ((0, 1) : Pair 2) ≠ (1, 0) by decide,
        show ((1, 0) : Pair 2) ≠ (0, 1) by decide,
        show ((0, 0) : Pair 2) ≠ (0, 1) by decide, show ((1, 1) : Pair 2) ≠ (0, 1) by decide,
        show ((0, 0) : Pair 2) ≠ (1, 0) by decide, show ((1, 1) : Pair 2) ≠ (1, 0) by decide] at hm
      linear_combination -hm
    exact extract _ _ _ _ _ (by simpa using ht 0) (by simpa using ht 1)
      (by simpa [sub_eq_add_neg] using ht (-1))
  rcases j with ⟨j₁, j₂⟩
  fin_cases j₁ <;> fin_cases j₂
  · exact (hje rfl).elim
  · exact hd (by decide) (by decide)
  · exact hd (by decide) (by decide)
  · exact ho (by decide) (by decide)

private theorem noIrreducible :
    ¬ ∃ H : Subgroup (SL (Pair 2)), (∀ h ∈ H, LocalTensor h) ∧
      Irreducible H ∧ Normalizes (realGroup (Pair 2)) H := by
  rintro ⟨H, hlocal, hirr, hnorm⟩
  have hproper := hirr line (by
    intro h hh x hx j hj
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e]
    · rw [line_invariant hlocal hnorm h hh j hj, zero_mul]
    · intro b _ hb
      rw [show x b = 0 from hx b hb, mul_zero]
    · simp)
  let b : Pair 2 := (1, 1)
  have hb : b ≠ e := by decide
  rcases hproper with hbot | htop
  · have hu : (Pi.single e (1 : ℂ)) ∈ line := by
      intro j hj
      simp [Pi.single_eq_of_ne hj]
    rw [hbot, Submodule.mem_bot] at hu
    have h := congrFun hu e
    simp at h
  · have hu : (Pi.single b (1 : ℂ)) ∈ line := htop ▸ Submodule.mem_top
    have h : (Pi.single b (1 : ℂ) : Pair 2 → ℂ) b = 0 := hu b hb
    simp at h

private theorem nondense : ¬ Dense (generated (realGroup (Pair 2)) : Set (SL (Triple 2))) := by
  let R := realGroup (Triple 2)
  have hmem (g : SL (Triple 2)) (hg : ∀ i j, ((g : M (Triple 2)) i j).im = 0) : g ∈ R := by
    let A : Matrix (Triple 2) (Triple 2) ℝ := (g : M (Triple 2)).map Complex.re
    have hA : Complex.ofRealHom.mapMatrix A = (g : M (Triple 2)) := by
      ext i j
      exact Complex.ext rfl (hg i j).symm
    have hdet : A.det = 1 := by
      have hc : ((A.det : ℝ) : ℂ) = 1 := by
        change Complex.ofRealHom A.det = 1
        rw [Complex.ofRealHom.map_det, hA, g.property]
      exact_mod_cast hc
    exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩
  have hsub : generated (realGroup (Pair 2)) ≤ R := by
    apply (Subgroup.closure_le R).mpr
    rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) <;> apply hmem <;> intro i j
    · change (((g : M (Pair 2)) i.1 j.1) * (1 : M (Fin 2)) i.2 j.2).im = 0
      simp only [Matrix.one_apply]
      split_ifs <;> simp [realEntry hg]
    · change (((1 : M (Fin 2)) i.1.1 j.1.1) * (g : M (Pair 2)) (i.1.2, i.2) (j.1.2, j.2)).im = 0
      simp only [Matrix.one_apply]
      split_ifs <;> simp [realEntry hg]
  let i : Triple 2 := ((0, 0), 0)
  let j : Triple 2 := ((1, 1), 1)
  have hij : i ≠ j := by decide
  let S : Set (SL (Triple 2)) := {g | ((g : M (Triple 2)) i j).im = 0}
  have hs : IsClosed S := isClosed_eq
    (Complex.continuous_im.comp ((_root_.continuous_apply j).comp
      ((_root_.continuous_apply i).comp continuous_subtype_val))) continuous_const
  intro hd
  have hcl := closure_minimal (show (generated (realGroup (Pair 2)) : Set _) ⊆ S from
    fun g hg => realEntry (hsub hg) i j) hs
  have h := hcl (hd (SpecialLinearGroup.transvection hij Complex.I))
  change ((Matrix.transvection i j Complex.I) i j).im = 0 at h
  simp [Matrix.transvection, Matrix.one_apply, hij] at h

/-- A product identity for two shears gives a single transvection in the subgroup. -/
private theorem transfer {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Subgroup (SL ι)) {A B : SL ι} (hA : A ∈ K) (hB : B ∈ K)
    {X Y : M ι} (hAX : (A : M ι) = 1 + X) (hBY : (B : M ι) = 1 + Y)
    {i j : ι} (hij : i ≠ j) (t : ℂ) (hxy : X * Y = Matrix.single i j t)
    (hyx : Y * X = 0) (hyy : Y * Y = 0) :
    SpecialLinearGroup.transvection hij t ∈ K := by
  let T := SpecialLinearGroup.transvection hij t
  have hT : T * (B * A) = A * B := by
    apply Subtype.ext
    simp only [coe_mul, hAX, hBY, show (T : M ι) = 1 + Matrix.single i j t from rfl, ← hxy]
    have h₁ : X * Y * Y = 0 := by rw [mul_assoc, hyy, mul_zero]
    have h₂ : X * Y * X = 0 := by rw [mul_assoc, hyx, mul_zero]
    simp only [mul_add, add_mul, mul_one, one_mul, hyx, h₁, h₂, add_zero]
    abel
  have he : T = A * B * (B * A)⁻¹ := by rw [← hT, mul_inv_cancel_right]
  rw [show SpecialLinearGroup.transvection hij t = T from rfl, he]
  exact K.mul_mem (K.mul_mem hA hB) (K.inv_mem (K.mul_mem hB hA))

private theorem differentMiddle {n : ℕ} {K : Subgroup (SL (Triple n))}
    (hL : ∀ g : SL (Pair n), left g ∈ K) (hR : ∀ g : SL (Pair n), right g ∈ K)
    (a b c d f l k : Fin n) (hbd : b ≠ d) (hbk : b ≠ k) (hkd : k ≠ d) (t : ℂ) :
    SpecialLinearGroup.transvection
      (show ((a, b), c) ≠ ((f, d), l) from fun h => hbd (congrArg (fun x => x.1.2) h)) t ∈ K := by
  let U : M (Fin n) := Matrix.single a f t
  let V : M (Fin n) := Matrix.single b k 1
  let W : M (Fin n) := Matrix.single k d 1
  let Z : M (Fin n) := Matrix.single c l 1
  let X : M (Triple n) := U ⊗ₖ V ⊗ₖ 1
  let Y : M (Triple n) := ((1 : M (Fin n)) ⊗ₖ W) ⊗ₖ Z
  have hx : (a, b) ≠ (f, k) := fun h => hbk (congrArg Prod.snd h)
  have hy : (k, c) ≠ (d, l) := fun h => hkd (congrArg Prod.fst h)
  have hleft : (left (SpecialLinearGroup.transvection hx t) : M (Triple n)) = 1 + X := by
    change (1 + Matrix.single (a, b) (f, k) t) ⊗ₖ (1 : M (Fin n)) = _
    rw [Matrix.add_kronecker, Matrix.one_kronecker_one]
    simp [X, U, V, Matrix.single_kronecker_single]
  have hright : (right (SpecialLinearGroup.transvection hy (1 : ℂ)) : M (Triple n)) = 1 + Y := by
    apply Matrix.ext
    intro i j
    change (1 : M (Fin n)) i.1.1 j.1.1 *
      ((1 : M (Pair n)) (i.1.2, i.2) (j.1.2, j.2) +
        (Matrix.single (k, c) (d, l) 1 : M (Pair n)) (i.1.2, i.2) (j.1.2, j.2)) =
      (1 : M (Triple n)) i j + ((1 : M (Fin n)) ⊗ₖ W ⊗ₖ Z) i j
    rcases i with ⟨⟨i₁, i₂⟩, i₃⟩
    rcases j with ⟨⟨j₁, j₂⟩, j₃⟩
    simp only [kronecker_apply, W, Z, Matrix.one_apply, Matrix.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  apply transfer K (hL _) (hR _) hleft hright _ t
  · simp only [X, Y, ← Matrix.mul_kronecker_mul, mul_one, one_mul, U, V, W, Z]
    simp [Matrix.single_kronecker_single]
  · simp only [X, Y, ← Matrix.mul_kronecker_mul, mul_one, one_mul, U, V, W, Z]
    simp [Matrix.single_mul_single_of_ne _ _ _ _ hbd.symm]
  · simp only [Y, ← Matrix.mul_kronecker_mul, one_mul, W]
    simp [Matrix.single_mul_single_of_ne _ _ _ _ hkd.symm]

private theorem generate_of_local {n : ℕ} (hn : 3 ≤ n) (K : Subgroup (SL (Triple n)))
    (hL : ∀ g : SL (Pair n), left g ∈ K) (hR : ∀ g : SL (Pair n), right g ∈ K) :
    K = ⊤ := by
  have hdiff (i j : Triple n) (h : i.1.2 ≠ j.1.2) (t : ℂ) :
      SpecialLinearGroup.transvection (show i ≠ j by intro he; exact h (he ▸ rfl)) t ∈ K := by
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i.1.2 ∧ k ≠ j.1.2 := by
      let S : Finset (Fin n) := {i.1.2, j.1.2}
      have hS : S.card = 2 := by simp [S, h]
      have hc : S.card < (Finset.univ : Finset (Fin n)).card := by
        simp only [hS, Finset.card_univ, Fintype.card_fin]
        omega
      by_contra! hnone
      have hU : S = Finset.univ := Finset.eq_univ_of_forall (fun k => by
        by_cases he : k = i.1.2
        · simp [S, he]
        · simp [S, hnone k he])
      exact (Nat.lt_irrefl _) (hU ▸ hc)
    rcases i with ⟨⟨a, b⟩, c⟩
    rcases j with ⟨⟨f, d⟩, l⟩
    exact differentMiddle hL hR a b c d f l k h hki.symm hkj t
  have hall (i j : Triple n) (hij : i ≠ j) (t : ℂ) :
      SpecialLinearGroup.transvection hij t ∈ K := by
    by_cases h : i.1.2 = j.1.2
    · let _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
          intro he
          have hh := congrArg Fin.val he
          simp at hh⟩⟩
      obtain ⟨d, hd⟩ := exists_ne i.1.2
      let k : Triple n := ((i.1.1, d), i.2)
      have hik : i.1.2 ≠ k.1.2 := hd.symm
      have hkj : k.1.2 ≠ j.1.2 := h ▸ hd
      exact transfer K (hdiff i k hik t) (hdiff k j hkj 1) rfl rfl hij t
        (by simp) (by simp [Matrix.single_mul_single_of_ne _ _ _ _ hij.symm])
        (by
          have hne : j ≠ k := fun he => hkj (congrArg (fun x => x.1.2) he.symm)
          simp [Matrix.single_mul_single_of_ne _ _ _ _ hne])
    · exact hdiff i j h t
  have _ : Nontrivial (Triple n) := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    exact ⟨⟨((i, i), i), ((j, i), i), fun e => by
      have h := congrArg (fun x : Triple n => x.1.1.val) e
      simp [i, j] at h⟩⟩
  apply top_unique
  intro g _
  apply Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun g => g ∈ K) g
  · intro i j hij a ha
    have hop (u v s t : Triple n) (A : M (Triple n)) (c : ℂ) :
        (Matrix.transvection u v c * A) s t =
          A s t + (if s = u then c * A v t else 0) := by
      by_cases hu : s = u
      · subst s
        simp
      · simp [hu]
    have he : diag2n hij a ha = SpecialLinearGroup.transvection hij (a - 1) *
        (SpecialLinearGroup.transvection hij.symm 1 *
          (SpecialLinearGroup.transvection hij (a⁻¹ - 1) *
            SpecialLinearGroup.transvection hij.symm (-a))) := by
      apply Subtype.ext
      ext s t
      simp only [diag2n_coe, coe_mul]
      change _ = ((Matrix.transvection i j (a - 1) *
        (Matrix.transvection j i 1 * (Matrix.transvection i j (a⁻¹ - 1) *
          Matrix.transvection j i (-a)))) : M (Triple n)) s t
      simp only [hop]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.single_apply]
      by_cases hsi : s = i
      · subst s
        by_cases hti : t = i
        · subst t
          simp [hij, hij.symm] <;> field_simp [ha] <;> ring
        · by_cases htj : t = j
          · subst t
            simp [hij, hij.symm] <;> field_simp [ha] <;> ring
          · simp [hij, hij.symm, Ne.symm hti, Ne.symm htj]
      · by_cases hsj : s = j
        · subst s
          by_cases hti : t = i
          · subst t
            simp [hij.symm] <;> field_simp [ha] <;> ring
          · by_cases htj : t = j
            · subst t
              simp [hij, hij.symm] <;> field_simp [ha] <;> ring
            · simp [hij.symm, Ne.symm hti, Ne.symm htj]
        · simp [hsi, hsj, Ne.symm hsj]
    rw [he]
    repeat' apply K.mul_mem
    all_goals apply hall
  · exact hall
  · exact fun _ _ => K.mul_mem

private theorem dense_of_dense {n : ℕ} (hn : 3 ≤ n) (G : Subgroup (SL (Pair n)))
    (hG : Dense (G : Set (SL (Pair n)))) : Dense (generated G : Set (SL (Triple n))) := by
  let K := (generated G).topologicalClosure
  have hval : Continuous (fun g : SL (Pair n) => (g : M (Pair n))) := continuous_subtype_val
  have hL : Continuous (left (n := n)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    exact (hval.matrix_elem i.1 j.1).mul continuous_const
  have hR : Continuous (right (n := n)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    exact continuous_const.mul (hval.matrix_elem (i.1.2, i.2) (j.1.2, j.2))
  have hgen (f : SL (Pair n) → SL (Triple n)) (hf : Continuous f)
      (hs : f '' (G : Set _) ⊆ (generated G : Set _)) (g : SL (Pair n)) : f g ∈ K := by
    change f g ∈ closure (generated G : Set _)
    exact closure_mono hs (image_closure_subset_closure_image hf ⟨g, hG g, rfl⟩)
  have hK := generate_of_local hn K
    (hgen left hL (Set.Subset.trans Set.subset_union_left Subgroup.subset_closure))
    (hgen right hR (Set.Subset.trans Set.subset_union_right Subgroup.subset_closure))
  intro x
  change x ∈ K
  rw [hK]
  exact Subgroup.mem_top x

end OMA.S_mo_495775

theorem OMA.solution : type_of% @OMA.S_mo_495775.main := by
  open OMA.S_mo_495775 in
  exact ⟨⟨2, le_rfl, realGroup (Pair 2), nonmonomial, noIrreducible, nondense⟩,
    fun _ hn G => dense_of_dense hn G⟩
