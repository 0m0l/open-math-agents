import OMAStatements.S_mo_204215
open OMA.S_mo_204215
open Finset
open Equiv

def omaD {A : Type*} [Mul A] {n : ℕ} (j : Fin (n + 2))
    (a : Fin (n + 2) → A) : Fin (n + 1) → A :=
  Fin.lastCases (lastFace a) (fun k => face k a) j

lemma omaD_cast {A : Type*} [Mul A] {n : ℕ} (j : Fin (n + 1))
    (a : Fin (n + 2) → A) : omaD j.castSucc a = face j a := by
  simp [omaD]

lemma omaD_last {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    omaD (Fin.last (n + 1)) a = lastFace a := by
  simp [omaD]

lemma omaD_pair {A : Type*} [Semigroup A] {n : ℕ}
    (i j : Fin (n + 2)) (h : i.castSucc < j.succ) (a : Fin (n + 3) → A) :
    omaD i (omaD j.succ a) = omaD j (omaD i.castSucc a) := by
  refine Fin.lastCases ?_ (fun k => ?_) j h
  · intro h
    have he : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    rw [he, omaD_last, omaD_last, omaD_cast]
    refine Fin.lastCases ?_ (fun l => ?_) i h
    · intro _
      rw [omaD_last]
      funext t
      refine Fin.cases ?_ (fun u => ?_) t
      · have hz : (0 : Fin (n + 2)) < Fin.last (n + 1) := by
          simp [Fin.lt_def]
        simp [lastFace, face, hz, mul_assoc]
        congr 2
      · simp only [lastFace, Fin.cons_succ, face, Fin.lt_def, Fin.ext_iff,
          Fin.val_last, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | rfl | omega
    · intro _
      rw [omaD_cast]
      refine Fin.cases ?_ (fun l => ?_) l
      · funext t
        refine Fin.cases ?_ (fun u => ?_) t
        · simp [lastFace, face, mul_assoc]
        · simp [lastFace, face, Fin.succ_ne_zero]
      · funext t
        refine Fin.cases ?_ (fun u => ?_) t
        · have hz : (0 : Fin (n + 2)) < l.castSucc.succ := Fin.succ_pos _
          have hl : l.castSucc.succ < Fin.last (n + 1) := by
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
            have := l.isLt
            omega
          simp [lastFace, face, hz, not_lt_of_ge hl.le, hl.ne.symm]
        · simp only [lastFace, Fin.cons_succ, face]
          simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | omega | rfl
  · intro h
    have hik : i.val < n + 1 := by
      have hh := i.isLt
      change i.val < k.val + 1 at h
      have hk := k.isLt
      omega
    let l : Fin (n + 1) := i.castLT hik
    have e₁ : i = l.castSucc := Fin.ext rfl
    have e₂ : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
    rw [e₂, omaD_cast, omaD_cast, omaD_cast, e₁, omaD_cast]
    funext t
    simp only [face, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    have hl : l.val ≤ k.val := by
      change i.val < k.val + 1 at h
      change i.val ≤ k.val
      omega
    split_ifs <;> first
      | omega
      | rfl
      | (simp only [mul_assoc]; congr 2 <;> apply Fin.ext <;> simp <;> omega)

lemma omaCobSum {A M : Type*} [Mul A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    hochschildCoboundary φ a =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ j.val) • φ (omaD j a) := by
  rw [Fin.sum_univ_castSucc]
  simp [hochschildCoboundary, omaD_cast, omaD_last]

def omaPair {n : ℕ} (p : Fin (n + 3) × Fin (n + 2)) :
    Fin (n + 3) × Fin (n + 2) :=
  if h : p.2.val < p.1.val then
    (p.2.castSucc, ⟨p.1.val - 1, by have := p.1.isLt; omega⟩)
  else
    (p.2.succ, ⟨p.1.val, by have := p.2.isLt; omega⟩)

lemma omaSquare {A M : Type*} [Semigroup A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 3) → A) :
    hochschildCoboundary (hochschildCoboundary φ) a = 0 := by
  classical
  simp only [omaCobSum, Finset.smul_sum, smul_smul, ← pow_add]
  let f : Fin (n + 3) × Fin (n + 2) → M :=
    fun p => ((-1 : ℤ) ^ (p.1.val + p.2.val)) • φ (omaD p.2 (omaD p.1 a))
  rw [← Fintype.sum_prod_type f]
  have inv (p : Fin (n + 3) × Fin (n + 2)) : omaPair (omaPair p) = p := by
    rcases p with ⟨j, i⟩
    simp only [omaPair]
    split_ifs with h₁ h₂ h₂
    · exfalso
      change j.val - 1 < i.val at h₂
      omega
    · congr 1 <;> apply Fin.ext <;> simp <;> omega
    · congr 1 <;> apply Fin.ext <;> simp <;> omega
    · exfalso
      change ¬ j.val < i.val + 1 at h₂
      omega
  have canc (p : Fin (n + 3) × Fin (n + 2))
      (h : p.2.val < p.1.val) : f (omaPair p) = -f p := by
    rcases p with ⟨j, i⟩
    change i.val < j.val at h
    let k : Fin (n + 2) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have e : k.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    have h' : i.castSucc < k.succ := by rw [e]; exact h
    have ha := omaD_pair i k h' a
    rw [e] at ha
    have hp : (i.val + k.val) + 1 = j.val + i.val := by
      change i.val + (j.val - 1) + 1 = j.val + i.val
      omega
    simp only [omaPair, h, dite_true, f, Fin.val_castSucc]
    change ((-1 : ℤ) ^ (i.val + k.val)) • φ (omaD k (omaD i.castSucc a)) =
      -(((-1 : ℤ) ^ (j.val + i.val)) • φ (omaD i (omaD j a)))
    rw [ha, ← hp, pow_succ]
    simp
  apply Finset.sum_involution (fun p _ => omaPair p)
  · intro p _
    by_cases h : p.2.val < p.1.val
    · simp [canc p h]
    · have hp : (omaPair p).2.val < (omaPair p).1.val := by
        simp only [omaPair, h, dite_false, Fin.val_succ]
        omega
      have hh := canc (omaPair p) hp
      rw [inv] at hh
      simp [hh]
  · intro p _ _ e
    have he := congrArg (fun q : Fin (n + 3) × Fin (n + 2) => q.1.val) e
    simp only [omaPair] at he
    split_ifs at he <;> simp_all <;> omega
  · simp
  · intro p _
    exact inv p

lemma omaInteriorSwap {A : Type*} [CommRing A] {n : ℕ} (a : Fin (n + 2) → A)
    (i : Fin n) (p : Equiv.Perm (Fin (n + 1))) :
    face i.succ (permTail (p * Equiv.swap i.castSucc i.succ) a) =
      face i.succ (permTail p a) := by
  funext k
  refine Fin.cases ?_ (fun t => ?_) k
  · have hh : (0 : Fin (n + 1)) < i.succ := by exact Fin.succ_pos _
    simpa [face, hh, permTail]
  · have hcast : t.succ.castSucc = t.castSucc.succ := by ext; rfl
    simp only [face, hcast, permTail, Fin.cons_succ, Fin.succ_lt_succ_iff,
      Fin.succ_inj, Equiv.Perm.mul_apply]
    split_ifs with h₁ h₂
    · have h₃ : t.castSucc ≠ i.castSucc := by
        intro h
        have := congrArg Fin.val h
        change t.val = i.val at this
        exact (ne_of_lt h₁) (Fin.ext this)
      have h₄ : t.castSucc ≠ i.succ := by
        have h := h₁
        change t.val < i.val at h
        intro he
        have := congrArg Fin.val he
        change t.val = i.val + 1 at this
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h₃ h₄]
    · subst t
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
    · have h₃ : t.succ ≠ i.castSucc := by
        intro he
        have := congrArg Fin.val he
        change t.val + 1 = i.val at this
        exact h₁ (show t.val < i.val by omega)
      have h₄ : t.succ ≠ i.succ := fun he => h₂ (Fin.succ_inj.mp he)
      rw [Equiv.swap_apply_of_ne_of_ne h₃ h₄]

lemma omaInteriorZero {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) (i : Fin n) :
    (∑ p : Equiv.Perm (Fin (n + 1)), (Equiv.Perm.sign p : ℤ) •
      φ (face i.succ (permTail p a))) = 0 := by
  classical
  have hn : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  apply Finset.sum_involution (fun p _ => p * Equiv.swap i.castSucc i.succ)
  · intro p hp
    rw [omaInteriorSwap, map_mul, Equiv.Perm.sign_swap hn]
    simp
  · intro p hp hf he
    have he' : Equiv.swap i.castSucc i.succ = (1 : Equiv.Perm (Fin (n + 1))) :=
      mul_left_cancel (he.trans (mul_one p).symm)
    have h := DFunLike.congr_fun he' i.castSucc
    simp [hn.symm] at h
  · simp
  · intro p hp
    simp [mul_assoc]

lemma omaNormalize {A : Type*} {n : ℕ} (φ : (Fin (n + 1) → A) → ℂ) :
    antisym φ = fun a => ((n.factorial : ℂ)⁻¹) * unnormAntisym φ a := by
  funext a
  simp [antisym, unnormAntisym, zsmul_eq_mul]

lemma omaCobMul {A : Type*} [Mul A] {n : ℕ}
    (c : ℂ) (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 2) → A) :
    hochschildCoboundary (fun t => c * φ t) a = c * hochschildCoboundary φ a := by
  simp only [hochschildCoboundary, zsmul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    ring
  · ring

lemma omaNormalizedGrouping {A : Type*} [Mul A] {n : ℕ}
    (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 2) → A)
    (h : hochschildCoboundary (unnormAntisym φ) a =
        ∑ τ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign τ : ℤ) * (invAsc τ : ℤ)) •
            hochschildCoboundary φ (permTail τ a)) :
    hochschildCoboundary (antisym φ) a =
        ((n.factorial : ℂ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin (n + 1)),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * (invAsc τ : ℂ) *
              hochschildCoboundary φ (permTail τ a) := by
  rw [omaNormalize, omaCobMul, h]
  simp [zsmul_eq_mul]

lemma omaRotateSign (n : ℕ) :
    (Equiv.Perm.sign (finRotate (n + 1)) : ℤ) = (-1 : ℤ) ^ n := by
  cases n with
  | zero =>
    have h : finRotate 1 = 1 := Subsingleton.elim _ _
    simp [h]
  | succ n =>
    rw [isCycle_finRotate.sign]
    have hs : (finRotate (n + 2)).support = Finset.univ := by
      ext k
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      have hk := k.isLt
      by_cases h : k.val < n + 1
      · have he := finRotate_of_lt h
        intro he'
        rw [he'] at he
        have hv := congrArg Fin.val he
        dsimp at hv
        omega
      · have he : k = Fin.last (n + 1) := Fin.ext (by simp; omega)
        rw [he, finRotate_last]
        intro he'
        have hv := congrArg Fin.val he'
        simp at hv
    rw [hs]
    simp [pow_succ]

lemma omaRotateFace {A : Type*} [CommRing A] {n : ℕ} (a : Fin (n + 2) → A)
    (p : Equiv.Perm (Fin (n + 1))) :
    face 0 (permTail (p * (finRotate (n + 1))⁻¹) a) =
      lastFace (permTail p a) := by
  have h₀ : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    simp [finRotate_last]
  funext k
  refine Fin.cases ?_ (fun t => ?_) k
  · change a 0 * a (p ((finRotate (n + 1)).symm 0)).succ =
      a (p (Fin.last n)).succ * a 0
    rw [h₀, mul_comm]
  · have ht : (finRotate (n + 1)).symm t.succ = t.castSucc := by
      apply (finRotate (n + 1)).injective
      rw [Equiv.apply_symm_apply]
      exact (finRotate_of_lt t.isLt).symm
    have ht₀ : t.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero _
    simp only [face, not_lt_zero, ht₀, if_false, lastFace, Fin.cons_succ,
      permTail, Equiv.Perm.mul_apply]
    change a (p ((finRotate (n + 1)).symm t.succ)).succ = a (p t.castSucc).succ
    rw [ht]

lemma omaVanishing {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    unnormAntisym (hochschildCoboundary φ) a = 0 := by
  classical
  simp only [unnormAntisym, hochschildCoboundary, Fin.sum_univ_succ, pow_zero,
    one_zsmul, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
  rw [Finset.sum_comm (f := fun p (i : Fin n) =>
    ((Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ i.succ.val) • φ (face i.succ (permTail p a)))]
  have hi : (∑ i : Fin n, ∑ p : Equiv.Perm (Fin (n + 1)),
    ((Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ i.succ.val) • φ (face i.succ (permTail p a))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [mul_comm (Equiv.Perm.sign _ : ℤ) ((-1 : ℤ) ^ i.succ.val), ← smul_smul,
      ← Finset.smul_sum, omaInteriorZero, smul_zero]
  rw [hi, add_zero]
  let e : Equiv.Perm (Equiv.Perm (Fin (n + 1))) :=
    Equiv.mulRight (finRotate (n + 1))⁻¹
  simp only [Fin.val_zero, pow_zero, mul_one]
  rw [← Equiv.sum_comp e (fun p => (Equiv.Perm.sign p : ℤ) • φ (face 0 (permTail p a)))]
  simp only [e, map_mul, Units.val_mul,
    Equiv.Perm.sign_inv, omaRotateSign, pow_succ]
  simp [omaRotateFace, mul_neg, neg_smul]

lemma omaNormalizedVanishing {A : Type*} [CommRing A] {n : ℕ}
    (φ : (Fin (n + 1) → A) → ℂ) (a : Fin (n + 2) → A) :
    antisym (hochschildCoboundary φ) a = 0 := by
  simp [omaNormalize, omaVanishing]

def omaInd (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

lemma omaAscSum {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    (invAsc p : ℤ) = ∑ r : Fin n, omaInd (p.symm r.castSucc < p.symm r.succ) := by
  rw [invAsc, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [omaInd, apply_ite]

lemma omaSwapOrder {n : ℕ} (i : Fin n) (x y : Fin (n + 1)) :
    omaInd (x < y) -
      omaInd (Equiv.swap i.castSucc i.succ x < Equiv.swap i.castSucc i.succ y) =
      omaInd (x = i.castSucc ∧ y = i.succ) - omaInd (x = i.succ ∧ y = i.castSucc) := by
  simp only [Equiv.swap_apply_def, omaInd]
  split_ifs <;>
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma omaSymmEq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1)) :
    p.symm x = y ↔ p y = x := by
  constructor
  · intro h
    rw [← h, p.apply_symm_apply]
  · intro h
    rw [← h, p.symm_apply_apply]

lemma omaSwapAsc {n : ℕ} (i : Fin n) (p : Equiv.Perm (Fin (n + 1)))
    (h : p i.castSucc < p i.succ) :
    (invAsc p : ℤ) - (invAsc (p * Equiv.swap i.castSucc i.succ) : ℤ) =
      ∑ r : Fin n, omaInd (p i.castSucc = r.castSucc ∧ p i.succ = r.succ) := by
  rw [omaAscSum, omaAscSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  change omaInd (p.symm r.castSucc < p.symm r.succ) -
    omaInd (Equiv.swap i.castSucc i.succ (p.symm r.castSucc) <
      Equiv.swap i.castSucc i.succ (p.symm r.succ)) = _
  rw [omaSwapOrder]
  have hne : ¬ (p i.succ = r.castSucc ∧ p i.castSucc = r.succ) := by
    rintro ⟨h₁, h₂⟩
    rw [h₁, h₂] at h
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at h
    omega
  simp [omaInd, omaSymmEq, hne]

lemma omaRotateLt {n : ℕ} (x y : Fin (n + 1)) :
    omaInd (x < y) -
      omaInd ((finRotate (n + 1)).symm x < (finRotate (n + 1)).symm y) =
      omaInd (x = 0) - omaInd (y = 0) := by
  have h₀ : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    simp [finRotate_last]
  have hs (t : Fin n) : (finRotate (n + 1)).symm t.succ = t.castSucc := by
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply]
    exact (finRotate_of_lt t.isLt).symm
  refine Fin.cases ?_ (fun u => ?_) x <;> refine Fin.cases ?_ (fun v => ?_) y
  · simp [omaInd]
  · have hv : v.castSucc < Fin.last n := v.isLt
    simp [omaInd, h₀, hs, not_lt_of_ge hv.le, Fin.succ_ne_zero, Fin.succ_pos]
  · have hu : u.castSucc < Fin.last n := u.isLt
    simp [omaInd, h₀, hs, hu, Fin.succ_ne_zero]
  · simp [omaInd, hs, Fin.succ_ne_zero]

lemma omaRotateAsc {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    (invAsc p : ℤ) - (invAsc (p * finRotate (n + 1)) : ℤ) =
      omaInd (p 0 = 0) - omaInd (p 0 = Fin.last n) := by
  rw [omaAscSum, omaAscSum, ← Finset.sum_sub_distrib]
  have h (r : Fin n) :
      omaInd (p.symm r.castSucc < p.symm r.succ) -
        omaInd ((p * finRotate (n + 1)).symm r.castSucc <
          (p * finRotate (n + 1)).symm r.succ) =
      omaInd (p.symm r.castSucc = 0) - omaInd (p.symm r.succ = 0) :=
    omaRotateLt _ _
  simp only [h, Finset.sum_sub_distrib]
  let g : Fin (n + 1) → ℤ := fun t => omaInd (p.symm t = 0)
  have he := (Fin.sum_univ_castSucc g).symm.trans (Fin.sum_univ_succ g)
  change (∑ r : Fin n, g r.castSucc) - (∑ r : Fin n, g r.succ) = _
  have hg (t : Fin (n + 1)) : g t = omaInd (p 0 = t) := by
    simp [g, omaInd, omaSymmEq]
  rw [← hg 0, ← hg (Fin.last n)]
  omega

lemma omaInteriorExpand {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) (i : Fin n) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
      ((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) • φ (face i.succ (permTail p a))) =
    ∑ r : Fin n, ∑ p : Equiv.Perm (Fin (n + 1)),
      if p i.castSucc = r.castSucc ∧ p i.succ = r.succ
        then (Equiv.Perm.sign p : ℤ) • φ (face i.succ (permTail p a)) else 0 := by
  classical
  let u := Equiv.mulRight (Equiv.swap i.castSucc i.succ)
  let P (p : Equiv.Perm (Fin (n + 1))) := p i.castSucc < p i.succ
  let f (p : Equiv.Perm (Fin (n + 1))) :=
    ((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) • φ (face i.succ (permTail p a))
  have hn : i.castSucc ≠ i.succ := by
    simp [Fin.ext_iff]
  have hP (p : Equiv.Perm (Fin (n + 1))) : P (u p) ↔ ¬ P p := by
    change p (Equiv.swap i.castSucc i.succ i.castSucc) <
      p (Equiv.swap i.castSucc i.succ i.succ) ↔ ¬ (p i.castSucc < p i.succ)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    constructor
    · exact fun h => not_lt_of_gt h
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) (p.injective.ne hn.symm)
  have hsplit : (∑ p, f p) =
      (∑ p, if P p then f p else 0) + ∑ p, if P p then 0 else f p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  change (∑ p, f p) = _
  rw [hsplit, ← Equiv.sum_comp u (fun p => if P p then 0 else f p),
    ← Finset.sum_add_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [hP]
  by_cases hp : P p
  · have hpair : f p + f (u p) =
        ((Equiv.Perm.sign p : ℤ) * ((invAsc p : ℤ) - (invAsc (u p) : ℤ))) •
          φ (face i.succ (permTail p a)) := by
      have hs : (Equiv.Perm.sign (u p) : ℤ) = -(Equiv.Perm.sign p : ℤ) := by
        change (Equiv.Perm.sign (p * Equiv.swap i.castSucc i.succ) : ℤ) = _
        simp [map_mul, Equiv.Perm.sign_swap hn]
      have hf : face i.succ (permTail (u p) a) = face i.succ (permTail p a) :=
        omaInteriorSwap a i p
      simp only [f, hs, hf, mul_sub, sub_zsmul, neg_mul, neg_zsmul]
    simp only [hp, if_true, not_true_eq_false, if_false]
    have hwa : (invAsc p : ℤ) - (invAsc (u p) : ℤ) =
        ∑ r : Fin n, omaInd (p i.castSucc = r.castSucc ∧ p i.succ = r.succ) :=
      omaSwapAsc i p hp
    rw [hpair, hwa, Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : p i.castSucc = r.castSucc ∧ p i.succ = r.succ <;> simp [omaInd, h]
  · simp only [hp, if_false, not_false_eq_true, if_true, add_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hr : ¬ (p i.castSucc = r.castSucc ∧ p i.succ = r.succ) := by
      rintro ⟨h₁, h₂⟩
      apply hp
      change p i.castSucc < p i.succ
      rw [h₁, h₂]
      exact Nat.lt_succ_self _
    simp [hr]

lemma omaSuccAboveSucc {n : ℕ} (i k : Fin n) :
    i.succ.succAbove k = if k ≤ i then k.castSucc else k.succ := by
  by_cases h : k ≤ i
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt]
    exact Nat.lt_succ_of_le h
  · rw [if_neg h, Fin.succAbove_of_le_castSucc]
    exact Nat.succ_le_of_lt (lt_of_not_ge h)

lemma omaInsertFace {A : Type*} [Mul A] {n : ℕ}
    (a : Fin (n + 2) → A) (i r : Fin n) (s : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin (n + 1))) (hs : s i = r) (ha : p i.succ = r.succ)
    (hb : ∀ k : Fin n, p (i.succ.succAbove k) = r.succ.succAbove (s k)) :
    face i.succ (permTail p a) = permTail s (face r.succ a) := by
  funext t
  refine Fin.cases ?_ (fun k => ?_) t
  · have hi : (0 : Fin (n + 1)) < i.succ := Fin.succ_pos _
    have hr : (0 : Fin (n + 1)) < r.succ := Fin.succ_pos _
    simp [face, permTail, hi, hr]
  · have hc (j : Fin n) : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    simp only [face, permTail, Fin.cons_succ, hc, Fin.succ_lt_succ_iff, Fin.succ_inj]
    have hk := hb k
    rw [omaSuccAboveSucc, omaSuccAboveSucc] at hk
    by_cases hki : k = i
    · subst k
      simp [hs, ha] at hk ⊢
      rw [hk]
    · have hsr : s k ≠ r := fun h => hki (s.injective (h.trans hs.symm))
      rcases lt_or_gt_of_ne hki with hlt | hgt <;>
        rcases lt_or_gt_of_ne hsr with hlt' | hgt' <;>
        simp_all [not_le_of_gt, le_of_lt, not_lt_of_gt]

def omaInsertPerm {n : ℕ} (j : Fin (n + 1)) (s : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  j.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, s)

lemma omaInsertZero {n : ℕ} (j : Fin (n + 1)) (s : Equiv.Perm (Fin n)) :
    omaInsertPerm j s 0 = j := by
  simp [omaInsertPerm, Equiv.Perm.mul_apply]

lemma omaInsertSucc {n : ℕ} (j : Fin (n + 1)) (s : Equiv.Perm (Fin n)) (k : Fin n) :
    omaInsertPerm j s k.succ = j.succAbove (s k) := by
  simp [omaInsertPerm, Equiv.Perm.mul_apply]

lemma omaInsertSign {n : ℕ} (j : Fin (n + 1)) (s : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign (omaInsertPerm j s) : ℤ) =
      (-1 : ℤ) ^ j.val * (Equiv.Perm.sign s : ℤ) := by
  simp [omaInsertPerm, map_mul, Equiv.Perm.decomposeFin.symm_sign, Units.val_mul, Units.val_pow_eq_pow_val]

lemma omaInsertBij {n : ℕ} :
    Function.Bijective (fun q : Fin (n + 1) × Equiv.Perm (Fin n) => omaInsertPerm q.1 q.2) := by
  constructor
  · rintro ⟨j, s⟩ ⟨k, t⟩ h
    change omaInsertPerm j s = omaInsertPerm k t at h
    have hjk : j = k := by
      simpa only [omaInsertZero] using DFunLike.congr_fun h 0
    subst k
    unfold omaInsertPerm at h
    have hh := Equiv.Perm.decomposeFin.symm.injective (mul_left_cancel h)
    simpa using hh
  · intro p
    let j := p 0
    let q := Equiv.Perm.decomposeFin (j.cycleRange * p)
    have h : Equiv.Perm.decomposeFin.symm q = j.cycleRange * p :=
      Equiv.Perm.decomposeFin.symm_apply_apply _
    have hz : q.1 = 0 := by
      obtain ⟨x, y⟩ := q
      have hh := DFunLike.congr_fun h (0 : Fin (n + 1))
      simpa [Equiv.Perm.mul_apply, ← show j = p 0 from rfl] using hh
    refine ⟨(j, q.2), ?_⟩
    change j.cycleRange⁻¹ * Equiv.Perm.decomposeFin.symm (0, q.2) = p
    rw [← hz, Prod.mk.eta, h, ← mul_assoc, inv_mul_cancel, one_mul]

lemma omaParity (i : ℕ) : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
  rw [← mul_pow]
  norm_num

lemma omaInteriorContract {A M : Type*} [Mul A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 2) → A) → M) (a : Fin (n + 3) → A) (r : Fin (n + 1)) :
    (∑ i : Fin (n + 1), ∑ p : Equiv.Perm (Fin (n + 2)),
      if p i.castSucc = r.castSucc ∧ p i.succ = r.succ then
        (((-1 : ℤ) ^ i.succ.val) * (Equiv.Perm.sign p : ℤ)) •
          φ (face i.succ (permTail p a)) else 0) =
    ∑ s : Equiv.Perm (Fin (n + 1)),
      (((-1 : ℤ) ^ r.succ.val) * (Equiv.Perm.sign s : ℤ)) • φ (permTail s (face r.succ a)) := by
  classical
  let f (i : Fin (n + 1)) (p : Equiv.Perm (Fin (n + 2))) :=
    if p i.castSucc = r.castSucc ∧ p i.succ = r.succ then
      (((-1 : ℤ) ^ i.succ.val) * (Equiv.Perm.sign p : ℤ)) •
        φ (face i.succ (permTail p a)) else 0
  let g (s : Equiv.Perm (Fin (n + 1))) :=
    (((-1 : ℤ) ^ r.succ.val) * (Equiv.Perm.sign s : ℤ)) • φ (permTail s (face r.succ a))
  have hi (i : Fin (n + 1)) : (∑ p, f i p) =
      ∑ s : Equiv.Perm (Fin (n + 1)), if s i = r then g s else 0 := by
    let e := (Equiv.ofBijective _ (omaInsertBij (n := n + 1))).trans
      (Equiv.mulRight i.succ.cycleRange)
    rw [← Equiv.sum_comp e (f i), Fintype.sum_prod_type]
    calc
      _ = ∑ j : Fin (n + 2),
          if j = r.succ then ∑ s : Equiv.Perm (Fin (n + 1)), if s i = r then g s else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        have he (s : Equiv.Perm (Fin (n + 1))) :
            e (j, s) = omaInsertPerm j s * i.succ.cycleRange := by
          rfl
        have hj (s : Equiv.Perm (Fin (n + 1))) : e (j, s) i.succ = j := by
          simp [he, Equiv.Perm.mul_apply, omaInsertZero]
        by_cases h : j = r.succ
        · subst j
          rw [if_pos rfl]
          apply Finset.sum_congr rfl
          intro s _
          let p := e (r.succ, s)
          have hpa : p i.succ = r.succ := hj s
          have hpb (k : Fin (n + 1)) : p (i.succ.succAbove k) = r.succ.succAbove (s k) := by
            simp [p, he, Equiv.Perm.mul_apply, omaInsertSucc]
          have hc (k : Fin (n + 1)) : k.succ.succAbove k = k.castSucc := by
            simp [omaSuccAboveSucc]
          have hpc : p i.castSucc = r.castSucc ↔ s i = r := by
            rw [← hc i, ← hc r, hpb]
            exact ⟨fun h => Fin.succAbove_right_injective h, congrArg _⟩
          change f i p = _
          simp only [f, hpa, and_true, hpc]
          split_ifs with hs
          · rw [omaInsertFace a i r s p hs hpa hpb]
            have hsign : (Equiv.Perm.sign p : ℤ) =
                (-1 : ℤ) ^ r.succ.val * (Equiv.Perm.sign s : ℤ) * (-1 : ℤ) ^ i.succ.val := by
              simp [p, he, map_mul, omaInsertSign,
                Fin.sign_cycleRange, Units.val_mul, Units.val_pow_eq_pow_val]
            dsimp [g]
            rw [hsign]
            congr 1
            simp only [Fin.val_succ]
            rw [mul_comm (_ * _) ((-1 : ℤ) ^ (i.val + 1)), ← mul_assoc, omaParity, one_mul]
          · rfl
        · simp [f, hj, h]
      _ = _ := by simp
  change (∑ i, ∑ p, f i p) = ∑ s, g s
  simp only [hi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hs (i : Fin (n + 1)) : s i = r ↔ i = s.symm r := by
    exact (omaSymmEq s r i).symm.trans eq_comm
  simp [hs]

lemma omaBoundaryExpand {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
      ((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) • φ (face 0 (permTail p a))) +
    (∑ p : Equiv.Perm (Fin (n + 1)),
      (((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) * (-1 : ℤ) ^ (n + 1)) •
        φ (lastFace (permTail p a))) =
    ∑ p : Equiv.Perm (Fin (n + 1)),
      ((Equiv.Perm.sign p : ℤ) * (omaInd (p 0 = 0) - omaInd (p 0 = Fin.last n))) •
        φ (face 0 (permTail p a)) := by
  let e := Equiv.mulRight (finRotate (n + 1))
  rw [← Equiv.sum_comp e (fun p =>
      (((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) * (-1 : ℤ) ^ (n + 1)) •
        φ (lastFace (permTail p a))), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hf : lastFace (permTail (e p) a) = face 0 (permTail p a) := by
    simpa [e, mul_assoc] using (omaRotateFace a (e p)).symm
  have hs : (Equiv.Perm.sign (e p) : ℤ) = (Equiv.Perm.sign p : ℤ) * (-1 : ℤ) ^ n := by
    change (Equiv.Perm.sign (p * finRotate (n + 1)) : ℤ) = _
    rw [map_mul, Units.val_mul, omaRotateSign]
  have hn : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, omaParity, one_mul]
  have ha : (invAsc p : ℤ) - (invAsc (e p) : ℤ) =
      omaInd (p 0 = 0) - omaInd (p 0 = Fin.last n) := omaRotateAsc p
  rw [hf, hs, ← ha, ← add_zsmul]
  congr 1
  calc
    _ = (Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ) +
        ((Equiv.Perm.sign p : ℤ) * (invAsc (e p) : ℤ)) *
          ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1)) := by ring
    _ = _ := by rw [hn]; ring

lemma omaFaceFirst {A : Type*} [Mul A] {n : ℕ}
    (a : Fin (n + 2) → A) (s : Equiv.Perm (Fin n)) :
    face 0 (permTail (omaInsertPerm 0 s) a) = permTail s (face 0 a) := by
  funext t
  refine Fin.cases ?_ (fun k => ?_) t
  · change a 0 * a (omaInsertPerm 0 s 0).succ = a 0 * a (0 : Fin (n + 1)).succ
    rw [omaInsertZero]
  · simp [face, permTail, Fin.succ_ne_zero, omaInsertSucc]

lemma omaFaceFinal {A : Type*} [CommRing A] {n : ℕ}
    (a : Fin (n + 2) → A) (s : Equiv.Perm (Fin n)) :
    face 0 (permTail (omaInsertPerm (Fin.last n) s) a) = permTail s (lastFace a) := by
  funext t
  refine Fin.cases ?_ (fun k => ?_) t
  · change a 0 * a (omaInsertPerm (Fin.last n) s 0).succ =
      a (Fin.last (n + 1)) * a 0
    rw [omaInsertZero, show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl, mul_comm]
  · simp only [face, permTail, lastFace, Fin.cons_succ, not_lt_zero, Fin.succ_ne_zero,
      if_false, omaInsertSucc, Fin.succAbove_last]
    rfl

lemma omaFixedFirst {M : Type*} [AddCommGroup M] {n : ℕ}
    (j : Fin (n + 1)) (f : Equiv.Perm (Fin (n + 1)) → M) :
    (∑ p : Equiv.Perm (Fin (n + 1)), if p 0 = j then f p else 0) =
      ∑ s : Equiv.Perm (Fin n), f (omaInsertPerm j s) := by
  let e := Equiv.ofBijective _ (omaInsertBij (n := n))
  rw [← Equiv.sum_comp e (fun p => if p 0 = j then f p else 0), Fintype.sum_prod_type]
  change (∑ k : Fin (n + 1), ∑ s : Equiv.Perm (Fin n),
    if omaInsertPerm k s 0 = j then f (omaInsertPerm k s) else 0) = _
  simp only [omaInsertZero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

lemma omaBoundary {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
      ((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) • φ (face 0 (permTail p a))) +
    (∑ p : Equiv.Perm (Fin (n + 1)),
      (((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) * (-1 : ℤ) ^ (n + 1)) •
        φ (lastFace (permTail p a))) =
      unnormAntisym φ (face 0 a) +
        ((-1 : ℤ) ^ (n + 1)) • unnormAntisym φ (lastFace a) := by
  rw [omaBoundaryExpand]
  let f (p : Equiv.Perm (Fin (n + 1))) :=
    (Equiv.Perm.sign p : ℤ) • φ (face 0 (permTail p a))
  have h (j : Fin (n + 1)) :
      (∑ p : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign p : ℤ) * omaInd (p 0 = j)) • φ (face 0 (permTail p a))) =
      ∑ s : Equiv.Perm (Fin n), f (omaInsertPerm j s) := by
    rw [← omaFixedFirst j f]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p 0 = j <;> simp [omaInd, hp, f]
  simp only [mul_sub, sub_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib, h, f,
    omaInsertSign, omaFaceFirst, omaFaceFinal, Fin.val_zero, Fin.val_last, pow_zero, one_mul,
    unnormAntisym, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp [pow_succ, neg_mul, neg_zsmul]

lemma omaInteriors {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    (∑ i : Fin n, ∑ p : Equiv.Perm (Fin (n + 1)),
      (((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) * (-1 : ℤ) ^ i.succ.val) •
        φ (face i.succ (permTail p a))) =
      ∑ r : Fin n, ((-1 : ℤ) ^ r.succ.val) • unnormAntisym φ (face r.succ a) := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ = ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.succ.val) •
          ∑ p : Equiv.Perm (Fin (n + 2)),
            ((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) • φ (face i.succ (permTail p a)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [smul_smul, mul_comm ((-1 : ℤ) ^ i.succ.val)]
      _ = ∑ r : Fin (n + 1), ∑ i : Fin (n + 1), ∑ p : Equiv.Perm (Fin (n + 2)),
          if p i.castSucc = r.castSucc ∧ p i.succ = r.succ then
            (((-1 : ℤ) ^ i.succ.val) * (Equiv.Perm.sign p : ℤ)) •
              φ (face i.succ (permTail p a)) else 0 := by
        simp only [omaInteriorExpand, Finset.smul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> simp [smul_smul]
      _ = _ := by
        simp only [omaInteriorContract, unnormAntisym, Finset.smul_sum, smul_smul]

lemma omaGrouping {A M : Type*} [CommRing A] [AddCommGroup M] {n : ℕ}
    (φ : (Fin (n + 1) → A) → M) (a : Fin (n + 2) → A) :
    hochschildCoboundary (unnormAntisym φ) a =
        ∑ p : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) •
            hochschildCoboundary φ (permTail p a) := by
  classical
  simp only [hochschildCoboundary, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul,
    smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p (i : Fin n) =>
      (((Equiv.Perm.sign p : ℤ) * (invAsc p : ℤ)) * (-1 : ℤ) ^ i.succ.val) •
        φ (face i.succ (permTail p a)))]
  rw [omaInteriors]
  conv_rhs => rw [add_right_comm, omaBoundary]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_204215.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A M _ _ n φ a
    exact omaSquare φ a
  · intro A M _ _ n φ a
    exact omaGrouping φ a
  · intro A _ _ n φ a
    exact omaNormalizedGrouping φ a (omaGrouping φ a)
  · intro A _ _ n φ
    constructor
    · intro h a
      rw [omaNormalizedGrouping φ a (omaGrouping φ a)]
      simp [h]
    · intro a
      exact omaNormalizedVanishing φ a
