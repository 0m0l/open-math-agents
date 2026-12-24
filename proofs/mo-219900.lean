import OMAStatements.S_mo_219900

namespace OMA.P_mo_219900

open OMA.S_mo_219900

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma coeff_of_apply {R M : Type*} [Semiring R] [MulOneClass M] [DecidableEq M] (a g : M) :
    (MonoidAlgebra.of R M a).coeff g = if a = g then 1 else 0 := by
  simp [MonoidAlgebra.of_apply, Finsupp.single_apply]
private lemma coeff_smul_eq {R M : Type*} [Semiring R] (c : R) (x : MonoidAlgebra R M) (g : M) :
    (c • x).coeff g = c * x.coeff g := by simp [MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
private lemma coeff_sub_eq {R M : Type*} [Ring R] (x y : MonoidAlgebra R M) (g : M) :
    (x - y).coeff g = x.coeff g - y.coeff g := by simp [MonoidAlgebra.coeff_sub]
private lemma coeff_sum_eq {R M ι : Type*} [Semiring R] (s : Finset ι) (f : ι → MonoidAlgebra R M) (g : M) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by simp [MonoidAlgebra.coeff_sum]
private lemma coeff_zero_eq {R M : Type*} [Semiring R] (g : M) :
    (0 : MonoidAlgebra R M).coeff g = 0 := rfl

def permGLHom (n : ℕ) : Equiv.Perm (Fin n) →* G n where
  toFun := permGL n
  map_one' := Units.ext (by simp [permGL])
  map_mul' _ _ := Units.ext (by simp [permGL])

lemma permGL_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (r c : Fin n) :
    (permGL n σ).1 r c = if r = σ c then 1 else 0 := by
  change ((Matrix.permMatrixHom : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) (ZMod 2)) σ r c) = _
  rw [Matrix.permMatrixHom_apply]; change (σ⁻¹.toPEquiv.toMatrix r c) = _
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : r = σ c
  · subst h; simp
  · have h' : ¬ σ.symm r = c := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
    simp [h, h']

lemma mem_borelSet_iff {n : ℕ} {b : G n} :
    b ∈ borelSet n ↔ ∀ i j : Fin n, j < i → b.1 i j = 0 := by simp [borelSet]
lemma one_mem_borelSet {n : ℕ} : (1 : G n) ∈ borelSet n :=
  mem_borelSet_iff.mpr fun _ _ hij => by simp [hij.ne']

lemma mul_mem_borelSet {n : ℕ} {a b : G n} (ha : a ∈ borelSet n) (hb : b ∈ borelSet n) :
    a * b ∈ borelSet n := by
  rw [mem_borelSet_iff] at ha hb ⊢; intro i j hij
  change (a.1 * b.1) i j = 0; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_trichotomy k i with hki | rfl | hik
  · rw [ha i k hki, zero_mul]
  · rw [hb k j hij, mul_zero]
  · rw [hb k j (hij.trans hik), mul_zero]

lemma inv_mem_of_mul_mem {M : Type*} [Group M] [Fintype M] [DecidableEq M]
    (S : Finset M) (h1 : (1 : M) ∈ S) (hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a : M}
    (ha : a ∈ S) : a⁻¹ ∈ S := by
  have hinj : Function.Injective (fun x : S => (⟨a * x.1, hmul a ha x.1 x.2⟩ : S)) :=
    fun _ _ h => Subtype.ext (mul_left_cancel (Subtype.ext_iff.mp h))
  obtain ⟨⟨x, hx⟩, hax⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2 ⟨1, h1⟩
  exact (inv_eq_of_mul_eq_one_right (Subtype.ext_iff.mp hax)) ▸ hx

lemma inv_mem_borelSet {n : ℕ} {b : G n} (hb : b ∈ borelSet n) : b⁻¹ ∈ borelSet n :=
  inv_mem_of_mul_mem (borelSet n) one_mem_borelSet (fun _ ha _ hb => mul_mem_borelSet ha hb) hb

lemma borelSet_diag_eq_one {n : ℕ} {b : G n} (hb : b ∈ borelSet n) (i : Fin n) : b.1 i i = 1 := by
  have hdet : IsUnit b.1.det := (Matrix.isUnit_iff_isUnit_det b.1).mp b.isUnit
  have htri : b.1.BlockTriangular id := fun r c hrc => mem_borelSet_iff.mp hb r c hrc
  rw [Matrix.det_of_isUpperTriangular htri] at hdet
  by_contra hne
  have h0 : b.1 i i = 0 := (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ hne
  have hp0 : (∏ j : Fin n, b.1 j j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hp0] at hdet
  exact not_isUnit_zero hdet

lemma card_upperPairs (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = n * (n - 1) / 2 := by
  have e : { p : Fin n × Fin n // p.1 < p.2 } ≃ Σ c : Fin n, Fin c.val :=
    { toFun := fun ⟨⟨r, c⟩, hrc⟩ => ⟨c, ⟨r.val, hrc⟩⟩
      invFun := fun ⟨c, r⟩ => ⟨(⟨r.val, r.isLt.trans c.isLt⟩, c), r.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]

lemma card_borelSet (n : ℕ) : (borelSet n).card = 2 ^ (n * (n - 1) / 2) := by
  let U := { p : Fin n × Fin n // p.1 < p.2 }
  let mkMat : (U → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun f r c => if h : r < c then f ⟨(r, c), h⟩ else if r = c then 1 else 0
  have hdet : ∀ f, (mkMat f).det = 1 := fun f => by
    have htri : (mkMat f).BlockTriangular id := fun r c hrc => by
      dsimp only [id] at hrc; simp [mkMat, not_lt_of_gt hrc, hrc.ne']
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => by simp [mkMat]
  let e : borelSet n ≃ (U → ZMod 2) :=
    { toFun := fun b p => b.1.1 p.1.1 p.1.2
      invFun := fun f => ⟨Matrix.GeneralLinearGroup.mk'' (mkMat f) (by rw [hdet f]; exact isUnit_one),
        mem_borelSet_iff.mpr fun r c hrc => by
          change mkMat f r c = 0; simp [mkMat, not_lt_of_gt hrc, hrc.ne']⟩
      left_inv := fun ⟨b, hb⟩ => Subtype.ext <| Units.ext <| Matrix.ext fun r c => by
        change mkMat (fun p => b.1 p.1.1 p.1.2) r c = b.1 r c
        rcases lt_trichotomy r c with hrc | rfl | hcr
        · simp [mkMat, hrc]
        · simp [mkMat, borelSet_diag_eq_one hb r]
        · simp [mkMat, not_lt_of_gt hcr, hcr.ne', mem_borelSet_iff.mp hb r c hcr]
      right_inv := fun f => funext fun ⟨⟨r, c⟩, hrc⟩ => by
        change mkMat f r c = f ⟨(r, c), hrc⟩; simp [mkMat, hrc] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype, card_upperPairs]

noncomputable def Bsum (n : ℕ) : MonoidAlgebra ℤ (G n) :=
  ∑ b ∈ borelSet n, MonoidAlgebra.of ℤ (G n) b
noncomputable def Sneg (n : ℕ) : MonoidAlgebra ℤ (G n) :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • MonoidAlgebra.of ℤ (G n) (permGL n σ)
noncomputable def Spos (n : ℕ) : MonoidAlgebra ℤ (G n) :=
  ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.of ℤ (G n) (permGL n σ)

lemma Bsum_mul_of {n : ℕ} {b : G n} (hb : b ∈ borelSet n) :
    Bsum n * MonoidAlgebra.of ℤ (G n) b = Bsum n := by
  simp only [Bsum, Finset.sum_mul, ← map_mul]
  exact Finset.sum_bij (fun x _ => x * b) (fun _ hx => mul_mem_borelSet hx hb)
    (fun _ _ _ _ h => mul_right_cancel h)
    (fun y hy => ⟨y * b⁻¹, mul_mem_borelSet hy (inv_mem_borelSet hb), by simp⟩) (fun _ _ => rfl)

lemma of_mul_Bsum {n : ℕ} {b : G n} (hb : b ∈ borelSet n) :
    MonoidAlgebra.of ℤ (G n) b * Bsum n = Bsum n := by
  simp only [Bsum, Finset.mul_sum, ← map_mul]
  exact Finset.sum_bij (fun x _ => b * x) (fun _ hx => mul_mem_borelSet hb hx)
    (fun _ _ _ _ h => mul_left_cancel h)
    (fun y hy => ⟨b⁻¹ * y, mul_mem_borelSet (inv_mem_borelSet hb) hy, by simp⟩) (fun _ _ => rfl)

lemma Bsum_sq (n : ℕ) : Bsum n * Bsum n = ((borelSet n).card : ℤ) • Bsum n := by
  calc Bsum n * Bsum n = ∑ x ∈ borelSet n, MonoidAlgebra.of ℤ (G n) x * Bsum n := by
        simp [Bsum, Finset.sum_mul]
    _ = ∑ _ ∈ borelSet n, Bsum n := Finset.sum_congr rfl fun _ hx => of_mul_Bsum hx
    _ = ((borelSet n).card : ℤ) • Bsum n := by rw [Finset.sum_const, nsmul_eq_mul]; simp

lemma Sneg_mul_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Sneg n * MonoidAlgebra.of ℤ (G n) (permGL n τ) = (Equiv.Perm.sign τ : ℤ) • Sneg n := by
  simp only [Sneg, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, ← map_mul]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  change (Equiv.Perm.sign σ : ℤ) • MonoidAlgebra.of ℤ (G n) (permGL n σ * permGL n τ) =
    (Equiv.Perm.sign τ : ℤ) • ((Equiv.Perm.sign (σ * τ) : ℤ) • MonoidAlgebra.of ℤ (G n) (permGL n (σ * τ)))
  rw [show permGL n σ * permGL n τ = permGL n (σ * τ) from ((permGLHom n).map_mul σ τ).symm,
    map_mul, Units.val_mul, smul_smul]
  have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  congr 1; calc (Equiv.Perm.sign σ : ℤ) = (Equiv.Perm.sign σ : ℤ) * 1 := (mul_one _).symm
    _ = (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
      rw [← hsq]; ring

open Classical in
noncomputable def PSet {n : ℕ} (i : Fin n) : Finset (G n) :=
  Finset.univ.filter fun g =>
    ∀ r c : Fin n, c < r → ¬ (r.val = i.val + 1 ∧ c.val = i.val) → g.1 r c = 0
lemma mem_PSet_iff {n : ℕ} {i : Fin n} {g : G n} :
    g ∈ PSet i ↔ ∀ r c : Fin n, c < r → ¬ (r.val = i.val + 1 ∧ c.val = i.val) → g.1 r c = 0 := by
  simp only [PSet, Finset.mem_filter, Finset.mem_univ, true_and]
lemma borelSet_subset_PSet {n : ℕ} (i : Fin n) : borelSet n ⊆ PSet i := fun _ hg =>
  mem_PSet_iff.mpr fun r c hrc _ => mem_borelSet_iff.mp hg r c hrc

lemma mul_mem_PSet {n : ℕ} {i : Fin n} {a b : G n} (ha : a ∈ PSet i) (hb : b ∈ PSet i) :
    a * b ∈ PSet i := by
  rw [mem_PSet_iff] at ha hb ⊢; intro r c hcr hne
  change (a.1 * b.1) r c = 0; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkr : k < r
  · by_cases hri : r.val = i.val + 1 ∧ k.val = i.val
    · rw [hb k c (Fin.lt_def.mpr (by have : c.val ≠ i.val := fun hc => hne ⟨hri.1, hc⟩; omega))
        (fun h => by omega), mul_zero]
    · rw [ha r k hkr hri, zero_mul]
  · rw [hb k c (lt_of_lt_of_le hcr (not_lt.mp hkr)) (fun h => hne ⟨by omega, h.2⟩), mul_zero]

def sSwap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap i ⟨i.val + 1, hi⟩
lemma permGL_sSwap_mem_PSet {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    permGL n (sSwap i hi) ∈ PSet i :=
  mem_PSet_iff.mpr fun r c hcr hne => by
    rw [permGL_entry, if_neg]; intro h; subst h; simp only [sSwap, Equiv.swap_apply_def] at hcr hne
    split_ifs at hcr hne <;> simp_all [Fin.ext_iff, Fin.lt_def] <;> omega

def uMat {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + Matrix.single i ⟨i.val + 1, hi⟩ 1
lemma uMat_sq {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : uMat i hi * uMat i hi = 1 := by
  let i₁ : Fin n := ⟨i.val + 1, hi⟩
  have hii₁ : i ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁])
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hE2 : Matrix.single i i₁ (1 : ZMod 2) * Matrix.single i i₁ 1 = 0 := by
    ext r c; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i₁
    · subst hk; simp [Matrix.single_apply, hii₁]
    · simp [Matrix.single_apply, hk, Ne.symm hk]
  calc uMat i hi * uMat i hi
      = 1 + (Matrix.single i i₁ 1 + Matrix.single i i₁ 1) +
          Matrix.single i i₁ 1 * Matrix.single i i₁ 1 := by
            dsimp only [uMat]; noncomm_ring
    _ = 1 := by
        rw [hE2, add_zero]
        ext r c; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        split_ifs <;> simp [h11]

def uGL {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : G n :=
  ⟨uMat i hi, uMat i hi, uMat_sq i hi, uMat_sq i hi⟩
lemma uGL_mem_borelSet {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : uGL i hi ∈ borelSet n :=
  mem_borelSet_iff.mpr fun r c hcr => by
    change (1 + Matrix.single i ⟨i.val + 1, hi⟩ (1 : ZMod 2)) r c = 0
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    have hne : r ≠ c := hcr.ne'
    have hns : ¬ (i = r ∧ ⟨i.val + 1, hi⟩ = c) := by
      rintro ⟨rfl, rfl⟩; simp [Fin.lt_def] at hcr
    simp [hne, hns]

lemma Bsum_sSwap_Bsum {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n (sSwap i hi)) * Bsum n =
      ((2 : ℤ) ^ (n * (n - 1) / 2 - 1)) •
        ((∑ p ∈ PSet i, MonoidAlgebra.of ℤ (G n) p) - Bsum n) := by
  let s := permGL n (sSwap i hi); let u := uGL i hi
  have hs_mem : s ∈ PSet i := permGL_sSwap_mem_PSet i hi
  have hu_mem : u ∈ borelSet n := uGL_mem_borelSet i hi
  have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by
    change permGLHom n (sSwap i hi) * permGLHom n (sSwap i hi) = 1
    rw [← map_mul]; simp [sSwap])
  have hu2 : u * u = 1 := Units.ext (uMat_sq i hi)
  have hu_inv : u⁻¹ = u := eq_inv_iff_mul_eq_one.mpr hu2
  have hcoeff : ∀ g : G n, (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n).coeff g =
      ∑ b₁ ∈ borelSet n, if s⁻¹ * b₁⁻¹ * g ∈ borelSet n then (1 : ℤ) else 0 := fun g => by
    simp only [Bsum, Finset.sum_mul, Finset.mul_sum, ← map_mul, coeff_sum_eq, coeff_of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    have heq : (∑ x ∈ borelSet n, if b₁ * s * x = g then (1 : ℤ) else 0) =
        ∑ x ∈ borelSet n, if x = s⁻¹ * b₁⁻¹ * g then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun x _ => by
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> [rw [← h]; rw [h]] <;> group
    rw [heq, Finset.sum_ite_eq']
  ext g
  have hrhs : (((2 : ℤ) ^ (n * (n - 1) / 2 - 1)) •
      ((∑ p ∈ PSet i, MonoidAlgebra.of ℤ (G n) p) - Bsum n)).coeff g =
      (2 : ℤ) ^ (n * (n - 1) / 2 - 1) *
        ((if g ∈ PSet i then (1 : ℤ) else 0) - if g ∈ borelSet n then 1 else 0) := by
    simp only [Bsum, coeff_smul_eq, coeff_sub_eq, coeff_sum_eq, coeff_of_apply, Finset.sum_ite_eq']
  rw [hrhs]
  by_cases hgP : g ∈ PSet i
  · by_cases hgB : g ∈ borelSet n
    · have h0 : (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n).coeff g = 0 := by
        rw [hcoeff]; refine Finset.sum_eq_zero fun b₁ hb₁ => if_neg fun hmem => ?_
        have hsB : s ∈ borelSet n := by
          rw [show s = b₁⁻¹ * g * (s⁻¹ * b₁⁻¹ * g)⁻¹ by group]
          exact mul_mem_borelSet (mul_mem_borelSet (inv_mem_borelSet hb₁) hgB) (inv_mem_borelSet hmem)
        have h1 : s.1 ⟨i.val + 1, hi⟩ i = 1 := by simp [s, permGL_entry, sSwap, Fin.ext_iff]
        rw [mem_borelSet_iff.mp hsB _ _ (by simp [Fin.lt_def])] at h1; revert h1; decide
      change (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n).coeff g = _
      rw [h0]; simp [hgP, hgB]
    · change (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n).coeff g = _
      simp only [hgP, hgB, ↓reduceIte, sub_zero, mul_one]
      have hsub : ∀ b₁ ∈ borelSet n, s⁻¹ * b₁⁻¹ * g ∈ borelSet n ↔ (b₁⁻¹ * g).1 i i = 0 := fun b₁ hb₁ => by
        have hP := mul_mem_PSet (borelSet_subset_PSet i (inv_mem_borelSet hb₁)) hgP
        rw [hs_inv, mul_assoc, mem_borelSet_iff]
        have hperm : ∀ r c : Fin n, (s * (b₁⁻¹ * g)).1 r c = (b₁⁻¹ * g).1 (sSwap i hi r) c := fun r c => by
          change (s.1 * (b₁⁻¹ * g).1) r c = _
          rw [Matrix.mul_apply, Finset.sum_eq_single (sSwap i hi r)]
          · simp [s, permGL_entry, sSwap]
          · intro k _ hk; simp [s, permGL_entry,
              show r ≠ sSwap i hi k from fun h => hk (by subst h; simp [sSwap])]
          · simp
        simp_rw [hperm]; constructor
        · intro h; simpa [sSwap] using h ⟨i.val + 1, hi⟩ i (by simp [Fin.lt_def])
        · intro hi0 r c hcr; by_cases hrc : r.val = i.val + 1 ∧ c.val = i.val
          · rw [(Fin.ext hrc.1 : r = ⟨i.val + 1, hi⟩), (Fin.ext hrc.2 : c = i)]; simpa [sSwap] using hi0
          · by_cases hri : r = i
            · rw [hri]; simpa [sSwap] using mem_PSet_iff.mp hP ⟨i.val + 1, hi⟩ c
                ((hri ▸ hcr).trans (by simp [Fin.lt_def])) (fun h => by have : c.val < i.val := hri ▸ hcr; omega)
            · by_cases hri1 : r = ⟨i.val + 1, hi⟩
              · have hcne : c.val ≠ i.val := fun h => hrc ⟨congr_arg Fin.val hri1, h⟩
                rw [hri1]; simpa [sSwap] using mem_PSet_iff.mp hP i c
                  (Fin.lt_def.mpr (by have : c.val < r.val := hcr; have : r.val = i.val + 1 := congr_arg Fin.val hri1; omega)) (fun h => by omega)
              · rw [sSwap, Equiv.swap_apply_of_ne_of_ne hri hri1]; exact mem_PSet_iff.mp hP r c hcr hrc
      have hu_flip : ∀ b₁ ∈ borelSet n,
          (s⁻¹ * (b₁ * u)⁻¹ * g ∈ borelSet n ↔ ¬ (s⁻¹ * b₁⁻¹ * g ∈ borelSet n)) := fun b₁ hb₁ => by
        rw [hsub b₁ hb₁, hsub (b₁ * u) (mul_mem_borelSet hb₁ hu_mem), mul_inv_rev, hu_inv, mul_assoc]
        have hP := mul_mem_PSet (borelSet_subset_PSet i (inv_mem_borelSet hb₁)) hgP
        have h1 : (b₁⁻¹ * g).1 ⟨i.val + 1, hi⟩ i = 1 := by
          by_contra hne; apply hgB; rw [show g = b₁ * (b₁⁻¹ * g) by group]
          refine mul_mem_borelSet hb₁ (mem_borelSet_iff.mpr fun r c hcr => ?_)
          by_cases hrc : r.val = i.val + 1 ∧ c.val = i.val
          · rw [(Fin.ext hrc.1 : r = ⟨i.val + 1, hi⟩), (Fin.ext hrc.2 : c = i)]
            exact (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ hne
          · exact mem_PSet_iff.mp hP r c hcr hrc
        have hentry : (u * (b₁⁻¹ * g)).1 i i = (b₁⁻¹ * g).1 i i + 1 := by
          change ((1 + Matrix.single i (⟨i.val + 1, hi⟩ : Fin n) (1 : ZMod 2)) * (b₁⁻¹ * g).1) i i = _
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
            Finset.sum_eq_single ⟨i.val + 1, hi⟩]
          · simp [Matrix.single_apply, h1]
          · intro k _ hk; simp [Matrix.single_apply, hk.symm]
          · simp
        rw [hentry]; generalize (b₁⁻¹ * g).1 i i = v; revert v; decide
      let S₁ := (borelSet n).filter fun b₁ => s⁻¹ * b₁⁻¹ * g ∈ borelSet n
      let S₂ := (borelSet n).filter fun b₁ => ¬ (s⁻¹ * b₁⁻¹ * g ∈ borelSet n)
      have hS_eq : S₁.card = S₂.card := Finset.card_bij (fun b₁ _ => b₁ * u)
        (fun b₁ hb₁ => Finset.mem_filter.mpr ⟨mul_mem_borelSet (Finset.mem_filter.mp hb₁).1 hu_mem,
          (hu_flip b₁ (Finset.mem_filter.mp hb₁).1).not.mpr (not_not.mpr (Finset.mem_filter.mp hb₁).2)⟩)
        (fun _ _ _ _ h => mul_right_cancel h)
        (fun b₂ hb₂ => ⟨b₂ * u, Finset.mem_filter.mpr
          ⟨mul_mem_borelSet (Finset.mem_filter.mp hb₂).1 hu_mem,
           (hu_flip b₂ (Finset.mem_filter.mp hb₂).1).mpr (Finset.mem_filter.mp hb₂).2⟩,
          by simp [mul_assoc, hu2]⟩)
      have hpos : 1 ≤ n * (n - 1) / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr
        (by have hn2 : 2 ≤ n := by omega
            calc 1 * 2 = 2 * 1 := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul hn2 (by omega))
      have hcard : 2 * S₁.card = 2 * 2 ^ (n * (n - 1) / 2 - 1) := by
        rw [two_mul]; nth_rw 2 [hS_eq]; dsimp only [S₁, S₂]
        rw [Finset.card_filter_add_card_filter_not, card_borelSet, ← pow_succ', Nat.sub_add_cancel hpos]
      rw [hcoeff, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.eq_of_mul_eq_mul_left (by norm_num) hcard
  · have h0 : (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n).coeff g = 0 := by
      rw [hcoeff]; refine Finset.sum_eq_zero fun b₁ hb₁ => if_neg fun hmem => hgP ?_
      rw [show g = b₁ * s * (s⁻¹ * b₁⁻¹ * g) by group]
      exact mul_mem_PSet (mul_mem_PSet (borelSet_subset_PSet i hb₁) hs_mem) (borelSet_subset_PSet i hmem)
    change (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n).coeff g = _
    rw [h0]; simp [hgP, show g ∉ borelSet n from fun h => hgP (borelSet_subset_PSet i h)]

lemma Sneg_mul_Bsum_sSwap_Bsum {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    Sneg n * Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n (sSwap i hi)) * Bsum n =
      -((2 : ℤ) ^ (n * (n - 1) / 2 - 1)) • (Sneg n * Bsum n) := by
  let s := permGL n (sSwap i hi); let Psum := ∑ p ∈ PSet i, MonoidAlgebra.of ℤ (G n) p
  have hP_mul : MonoidAlgebra.of ℤ (G n) s * Psum = Psum := by
    simp only [Psum, Finset.mul_sum, ← map_mul]
    exact Finset.sum_bij (fun p _ => s * p)
      (fun _ hp => mul_mem_PSet (permGL_sSwap_mem_PSet i hi) hp)
      (fun _ _ _ _ h => mul_left_cancel h)
      (fun q hq => ⟨s⁻¹ * q, mul_mem_PSet (inv_mem_of_mul_mem (PSet i)
        (borelSet_subset_PSet i one_mem_borelSet) (fun _ ha _ hb => mul_mem_PSet ha hb)
        (permGL_sSwap_mem_PSet i hi)) hq, by simp⟩) (fun _ _ => rfl)
  have hSP : Sneg n * Psum = 0 := by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := Fin.ne_of_val_ne (by simp)
    have hneg : Sneg n * Psum = -(Sneg n * Psum) := calc
      Sneg n * Psum = Sneg n * (MonoidAlgebra.of ℤ (G n) s * Psum) := by rw [hP_mul]
      _ = (Sneg n * MonoidAlgebra.of ℤ (G n) s) * Psum := by rw [mul_assoc]
      _ = -(Sneg n * Psum) := by
          rw [Sneg_mul_perm, sSwap, Equiv.Perm.sign_swap hne]; simp
    have h2 : (2 : ℤ) • (Sneg n * Psum) = 0 := by rw [two_smul]; nth_rw 1 [hneg]; rw [neg_add_cancel]
    ext g; have hg := congr_arg (fun z : MonoidAlgebra ℤ (G n) => z.coeff g) h2
    rw [coeff_smul_eq, coeff_zero_eq] at hg; rw [coeff_zero_eq]; omega
  calc Sneg n * Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n
      = Sneg n * (Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n) := by simp only [mul_assoc]
    _ = ((2 : ℤ) ^ (n * (n - 1) / 2 - 1)) • (Sneg n * Psum - Sneg n * Bsum n) := by
        rw [Bsum_sSwap_Bsum i hi, mul_smul_comm, mul_sub]
    _ = -((2 : ℤ) ^ (n * (n - 1) / 2 - 1)) • (Sneg n * Bsum n) := by
        rw [hSP, zero_sub, smul_neg, neg_smul]

private lemma sSwap_lt_sSwap {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) {a b : Fin n}
    (hab : a < b) (hne : ¬ (a = i ∧ b = ⟨i.val + 1, hi⟩)) :
    sSwap i hi a < sSwap i hi b := by
  have hne' : a.val ≠ i.val ∨ b.val ≠ i.val + 1 := by
    by_contra h; push_neg at h; exact hne ⟨Fin.ext h.1, Fin.ext h.2⟩
  have hlt : a.val < b.val := hab
  change (sSwap i hi a).val < (sSwap i hi b).val
  have hval : ∀ x : Fin n, (sSwap i hi x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := fun x => by
    simp only [sSwap, Equiv.swap_apply_def]
    by_cases hx1 : x = i
    · subst hx1; simp
    · have hx1' : x.val ≠ i.val := fun h => hx1 (Fin.ext h)
      by_cases hx2 : x = ⟨i.val + 1, hi⟩
      · subst hx2; simp [hx1, hx1']
      · have hx2' : x.val ≠ i.val + 1 := fun h => hx2 (Fin.ext h)
        simp [hx1, hx2, hx1', hx2']
  rw [hval a, hval b]; split_ifs <;> omega

lemma Bsum_perm_Bsum_sSwap {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) (hi : i.val + 1 < n)
    (hw : w i < w ⟨i.val + 1, hi⟩) :
    Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n w) * Bsum n *
        MonoidAlgebra.of ℤ (G n) (permGL n (sSwap i hi)) * Bsum n =
      ((borelSet n).card : ℤ) •
        (Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n (w * sSwap i hi)) * Bsum n) := by
  let i₁ : Fin n := ⟨i.val + 1, hi⟩; let u := uGL i hi; let s := permGL n (sSwap i hi); let wg := permGL n w
  have hu_mem : u ∈ borelSet n := uGL_mem_borelSet i hi; have hu2 : u * u = 1 := Units.ext (uMat_sq i hi)
  have hu_entry : ∀ b : G n, (u * b).1 i i₁ = b.1 i i₁ + b.1 i₁ i₁ := fun b => by
    change ((1 + Matrix.single i i₁ (1 : ZMod 2)) * b.1) i i₁ = _
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [Matrix.single_apply]
    · intro k _ hk; simp [Matrix.single_apply, hk.symm]
    · simp
  let B₀ := (borelSet n).filter fun b => b.1 i i₁ = 0
  let B₀sum : MonoidAlgebra ℤ (G n) := ∑ b ∈ B₀, MonoidAlgebra.of ℤ (G n) b
  have hdisj : Disjoint B₀ (B₀.map ⟨fun b => u * b, fun _ _ h => mul_left_cancel h⟩) := by
    rw [Finset.disjoint_left]; intro b hb0 hbu
    obtain ⟨b', hb', hbeq⟩ := Finset.mem_map.mp hbu
    change u * b' = b at hbeq; subst hbeq
    have h1 : (u * b').1 i i₁ = 1 := by
      rw [hu_entry, borelSet_diag_eq_one (Finset.mem_filter.mp hb').1 i₁, (Finset.mem_filter.mp hb').2, zero_add]
    rw [(Finset.mem_filter.mp hb0).2] at h1; revert h1; decide
  have hunion : B₀ ∪ B₀.map ⟨fun b => u * b, fun _ _ h => mul_left_cancel h⟩ = borelSet n := by
    ext b; simp only [B₀, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter]; constructor
    · rintro (⟨hb, _⟩ | ⟨b', ⟨hb', _⟩, rfl⟩) <;> [exact hb; exact mul_mem_borelSet hu_mem hb']
    · intro hb; by_cases h0 : b.1 i i₁ = 0
      · exact Or.inl ⟨hb, h0⟩
      · refine Or.inr ⟨u * b, ⟨mul_mem_borelSet hu_mem hb, ?_⟩, ?_⟩
        · rw [hu_entry, borelSet_diag_eq_one hb i₁, (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ h0]; decide
        · change u * (u * b) = b; rw [← mul_assoc, hu2, one_mul]
  have hB₀_split : (1 + MonoidAlgebra.of ℤ (G n) u) * B₀sum = Bsum n := by
    rw [one_add_mul]; simp only [B₀sum, Finset.mul_sum, ← map_mul, Bsum]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_map]; rfl
  have hB₀_card : (2 * B₀.card : ℤ) = (borelSet n).card := by
    have := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul] at this; exact_mod_cast this
  have hv_mem : wg * u * wg⁻¹ ∈ borelSet n := mem_borelSet_iff.mpr fun r c hcr => by
    change (wg.1 * u.1 * (wg⁻¹).1) r c = 0
    have hwinv : (wg⁻¹).1 = (permGL n w⁻¹).1 := by
      change ((permGLHom n w)⁻¹).1 = (permGLHom n w⁻¹).1; rw [← map_inv]
    simp only [u, uGL, uMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply]
    have h1 : (wg.1 * (wg⁻¹).1) r c = 0 := by rw [← Units.val_mul, mul_inv_cancel]; simp [hcr.ne']
    have h2 : (wg.1 * Matrix.single i i₁ (1 : ZMod 2) * (wg⁻¹).1) r c = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one, wg, hwinv, permGL_entry]
          by_cases hr : r = w i
          · subst hr; simp only [↓reduceIte, one_mul]; rw [if_neg]
            intro h2; have hc : w i₁ = c := by rw [h2]; change w (w.symm c) = c; exact Equiv.apply_symm_apply w c
            rw [← hc] at hcr; exact (lt_asymm hcr hw).elim
          · simp [hr]
        · intro l _ hl; simp [Matrix.single_apply, hl.symm]
        · simp
      · intro k _ hk; rw [Matrix.mul_apply]
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun l _ => ?_) _
        simp [Matrix.single_apply, hk.symm]
      · simp
    rw [h1, h2, zero_add]
  have hs_conj : ∀ b ∈ B₀, s⁻¹ * b * s ∈ borelSet n := fun b hb => mem_borelSet_iff.mpr fun r c hcr => by
    have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by
      change permGLHom n (sSwap i hi) * permGLHom n (sSwap i hi) = 1; rw [← map_mul]; simp [sSwap])
    rw [hs_inv]; change (s.1 * b.1 * s.1) r c = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single (sSwap i hi c)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (sSwap i hi r)]
      · simp only [s, permGL_entry, sSwap, Equiv.swap_apply_self, ↓reduceIte, mul_one, one_mul]
        by_cases hrc : c = i ∧ r = i₁
        · simp only [hrc.1, hrc.2, sSwap, i₁, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact (Finset.mem_filter.mp hb).2
        · exact mem_borelSet_iff.mp (Finset.mem_filter.mp hb).1 _ _ (sSwap_lt_sSwap hi hcr hrc)
      · intro l _ hl; simp [s, permGL_entry, show r ≠ sSwap i hi l from fun h => hl (by subst h; simp [sSwap])]
      · simp
    · intro k _ hk; simp [s, permGL_entry, hk]
    · simp
  have hL : Bsum n * MonoidAlgebra.of ℤ (G n) wg * (1 + MonoidAlgebra.of ℤ (G n) u) =
      (2 : ℤ) • (Bsum n * MonoidAlgebra.of ℤ (G n) wg) := by
    rw [mul_one_add, mul_assoc, ← map_mul, show wg * u = (wg * u * wg⁻¹) * wg by group,
      map_mul, ← mul_assoc, Bsum_mul_of hv_mem, two_smul]
  have hR : B₀sum * MonoidAlgebra.of ℤ (G n) s * Bsum n =
      (B₀.card : ℤ) • (MonoidAlgebra.of ℤ (G n) s * Bsum n) := by
    simp only [B₀sum, Finset.sum_mul]
    calc ∑ b ∈ B₀, MonoidAlgebra.of ℤ (G n) b * MonoidAlgebra.of ℤ (G n) s * Bsum n
        = ∑ b ∈ B₀, MonoidAlgebra.of ℤ (G n) s * (MonoidAlgebra.of ℤ (G n) (s⁻¹ * b * s) * Bsum n) :=
            Finset.sum_congr rfl fun b _ => by
              rw [← mul_assoc, ← map_mul, ← map_mul]; congr 2; group
      _ = ∑ _ ∈ B₀, MonoidAlgebra.of ℤ (G n) s * Bsum n :=
            Finset.sum_congr rfl fun b hb => by rw [of_mul_Bsum (hs_conj b hb)]
      _ = (B₀.card : ℤ) • (MonoidAlgebra.of ℤ (G n) s * Bsum n) := by
            rw [Finset.sum_const, nsmul_eq_mul]; simp
  calc Bsum n * MonoidAlgebra.of ℤ (G n) wg * Bsum n * MonoidAlgebra.of ℤ (G n) s * Bsum n
      = (Bsum n * MonoidAlgebra.of ℤ (G n) wg * (1 + MonoidAlgebra.of ℤ (G n) u)) *
          (B₀sum * MonoidAlgebra.of ℤ (G n) s * Bsum n) := by
            nth_rw 2 [← hB₀_split]; simp only [mul_assoc]
    _ = ((borelSet n).card : ℤ) •
          (Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n (w * sSwap i hi)) * Bsum n) := by
        rw [hL, hR, smul_mul_assoc, mul_smul_comm, smul_smul, hB₀_card]
        have hws : wg * s = permGL n (w * sSwap i hi) := ((permGLHom n).map_mul w (sSwap i hi)).symm
        have hmid : Bsum n * MonoidAlgebra.of ℤ (G n) wg * (MonoidAlgebra.of ℤ (G n) s * Bsum n) =
            Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n (w * sSwap i hi)) * Bsum n := by
          rw [← hws, map_mul]; noncomm_ring
        rw [hmid]

def invSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ := (invSet w).card
lemma invCount_le {n : ℕ} (w : Equiv.Perm (Fin n)) : invCount w ≤ n * (n - 1) / 2 :=
  (Finset.card_le_card fun _ hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩).trans_eq (card_upperPairs n)

lemma strictMono_perm_eq_one {n : ℕ} {w : Equiv.Perm (Fin n)} (hsm : StrictMono w) : w = 1 := by
  have hle : ∀ (f : Equiv.Perm (Fin n)), StrictMono f → ∀ i : Fin n, i ≤ f i := fun f hf i => by
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      by_contra hlt
      exact (hf (not_le.mp hlt)).not_ge (ih (f i).val (by subst hi; exact not_le.mp hlt) (f i) rfl)
  have hsm_inv : StrictMono w.symm := fun a b h => by
    by_contra h'
    have hle' := hsm.monotone (not_lt.mp h')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hle'
    exact h.not_ge hle'
  ext i; exact le_antisymm (by simpa using hle w.symm hsm_inv (w i)) (hle w hsm i)

lemma perm_eq_one_of_invCount_zero {n : ℕ} {w : Equiv.Perm (Fin n)} (hz : invCount w = 0) : w = 1 :=
  strictMono_perm_eq_one fun a b hab => by
    by_contra hle
    have hmem : (a, b) ∈ invSet w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, lt_of_le_of_ne (not_lt.mp hle) (w.injective.ne hab.ne')⟩
    have hpos : 0 < invCount w := Finset.card_pos.mpr ⟨_, hmem⟩; omega

lemma exists_descent_of_invCount_pos {n : ℕ} {w : Equiv.Perm (Fin n)} (hp : 0 < invCount w) :
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, w ⟨i.val + 1, hi⟩ < w i := by
  by_contra hno; push_neg at hno
  have hle : ∀ k : ℕ, ∀ (a b : Fin n), a.val + k = b.val → a ≤ b → w a ≤ w b := by
    intro k; induction k with
    | zero => intro a b hab _; rw [Fin.ext (by omega : a.val = b.val)]
    | succ k ih =>
      intro a b hab _; have ha1 : a.val + 1 < n := by omega
      exact (hno a ha1).trans (ih ⟨a.val + 1, ha1⟩ b (by simp; omega) (Fin.le_def.mpr (by simp; omega)))
  have hw1 : w = 1 := strictMono_perm_eq_one fun a b hab =>
    lt_of_le_of_ne (hle (b.val - a.val) a b (by omega) hab.le) (w.injective.ne hab.ne)
  rw [hw1] at hp; simp only [invCount, invSet, Finset.card_pos] at hp
  obtain ⟨⟨a, b⟩, h⟩ := hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_asymm h.1 h.2

lemma invCount_mul_sSwap {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) (hi : i.val + 1 < n)
    (hdesc : w ⟨i.val + 1, hi⟩ < w i) :
    (w * sSwap i hi) i < (w * sSwap i hi) ⟨i.val + 1, hi⟩ ∧
    invCount (w * sSwap i hi) + 1 = invCount w := by
  let i₁ : Fin n := ⟨i.val + 1, hi⟩; let s := sSwap i hi
  refine ⟨by simpa [s, sSwap] using hdesc, ?_⟩
  have heq : (invSet w).erase (i, i₁) = (invSet (w * s)).map
      ⟨fun p => (s p.1, s p.2), fun _ _ h =>
        Prod.ext (s.injective (Prod.ext_iff.mp h).1) (s.injective (Prod.ext_iff.mp h).2)⟩ := by
    ext ⟨a, b⟩; simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk, invSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hab, hw⟩; refine ⟨(s a, s b), ⟨?_, ?_⟩, by simp [s, sSwap]⟩
      · exact sSwap_lt_sSwap hi hab fun ⟨ha, hb⟩ => hne (Prod.ext ha hb)
      · simpa [s, sSwap] using hw
    · rintro ⟨⟨x, y⟩, ⟨hxy, hws⟩, rfl, rfl⟩
      have hne : (s x, s y) ≠ (i, i₁) := fun h => by
        have hx' : x = i₁ := by
          have h1 := congr_arg s (Prod.mk.inj h).1; simpa [s, sSwap, i₁] using h1
        have hy' : y = i := by
          have h2 := congr_arg s (Prod.mk.inj h).2; simpa [s, sSwap, i₁] using h2
        subst hx'; subst hy'; simp [Fin.lt_def, i₁] at hxy
      refine ⟨hne, ?_, ?_⟩
      · exact sSwap_lt_sSwap hi hxy fun ⟨hx, hy⟩ => by
          rw [hx, hy] at hws; exact lt_asymm hdesc (by simpa [s, sSwap] using hws)
      · simpa [s, sSwap] using hws
  have hmem : (i, i₁) ∈ invSet w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, i₁], hdesc⟩
  have hc := congr_arg Finset.card heq; rw [Finset.card_erase_of_mem hmem, Finset.card_map] at hc
  have hpos : 0 < (invSet w).card := Finset.card_pos.mpr ⟨_, hmem⟩
  change (invSet (w * s)).card + 1 = (invSet w).card; omega

lemma sign_and_Sneg_Bsum {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign w : ℤ) = (-1 : ℤ) ^ invCount w ∧
    Sneg n * Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n w) * Bsum n =
      ((-1 : ℤ) ^ invCount w * 2 ^ (n * (n - 1) / 2 - invCount w)) • (Sneg n * Bsum n) := by
  induction hk : invCount w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    subst hk
    rcases Nat.eq_zero_or_pos (invCount w) with hk0 | hk_pos
    · have hw : w = 1 := perm_eq_one_of_invCount_zero hk0; subst hw; refine ⟨by simp [hk0], ?_⟩
      simp only [hk0, pow_zero, one_mul, Nat.sub_zero]
      have h1 : permGL n (1 : Equiv.Perm (Fin n)) = 1 := (permGLHom n).map_one
      rw [h1, map_one, mul_one, mul_assoc, Bsum_sq, card_borelSet, mul_smul_comm]
      norm_cast
    · obtain ⟨i, hi, hdesc⟩ := exists_descent_of_invCount_pos hk_pos
      obtain ⟨hw', hk'⟩ := invCount_mul_sSwap w i hi hdesc
      obtain ⟨hsgn', hS'⟩ := ih (invCount (w * sSwap i hi)) (by omega) (w * sSwap i hi) rfl
      have hw_eq : w = (w * sSwap i hi) * sSwap i hi := by ext x; simp [sSwap]
      have hsgn : (Equiv.Perm.sign w : ℤ) = (-1 : ℤ) ^ invCount w := by
        have hne : i ≠ ⟨i.val + 1, hi⟩ := Fin.ne_of_val_ne (by simp)
        have hss : (Equiv.Perm.sign (sSwap i hi) : ℤ) = -1 := by rw [sSwap, Equiv.Perm.sign_swap hne]; rfl
        conv_lhs => rw [hw_eq]
        rw [map_mul, Units.val_mul, hsgn', hss, ← hk', pow_succ]
      refine ⟨hsgn, ?_⟩
      have hN : 1 ≤ n * (n - 1) / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr
        (by have hn2 : 2 ≤ n := by omega
            calc 1 * 2 = 2 * 1 := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul hn2 (by omega))
      have hle' : invCount (w * sSwap i hi) + 1 ≤ n * (n - 1) / 2 := hk'.symm ▸ invCount_le w
      have hL := congr_arg (fun z => Sneg n * z) (Bsum_perm_Bsum_sSwap (w * sSwap i hi) i hi hw')
      simp only [mul_smul_comm, ← mul_assoc, ← hw_eq, card_borelSet] at hL
      have hR : Sneg n * Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n (w * sSwap i hi)) * Bsum n *
          MonoidAlgebra.of ℤ (G n) (permGL n (sSwap i hi)) * Bsum n =
          ((2 : ℤ) ^ (n * (n - 1) / 2)) •
            (((-1 : ℤ) ^ invCount w * 2 ^ (n * (n - 1) / 2 - invCount w)) • (Sneg n * Bsum n)) := by
        rw [hS', smul_mul_assoc, smul_mul_assoc, Sneg_mul_Bsum_sSwap_Bsum i hi, smul_smul, smul_smul,
          ← hk', pow_succ]
        congr 1
        have hexp : (n * (n - 1) / 2 - invCount (w * sSwap i hi)) + (n * (n - 1) / 2 - 1) =
            n * (n - 1) / 2 + (n * (n - 1) / 2 - (invCount (w * sSwap i hi) + 1)) := by omega
        calc (-1 : ℤ) ^ invCount (w * sSwap i hi) * 2 ^ (n * (n - 1) / 2 - invCount (w * sSwap i hi)) *
              -(2 ^ (n * (n - 1) / 2 - 1))
            = (-1) ^ invCount (w * sSwap i hi) * (-1) *
                (2 ^ (n * (n - 1) / 2 - invCount (w * sSwap i hi)) * 2 ^ (n * (n - 1) / 2 - 1)) := by ring
          _ = (-1) ^ invCount (w * sSwap i hi) * (-1) *
                (2 ^ (n * (n - 1) / 2) * 2 ^ (n * (n - 1) / 2 - (invCount (w * sSwap i hi) + 1))) := by
                  rw [← pow_add, hexp, pow_add]
          _ = 2 ^ (n * (n - 1) / 2) *
                ((-1) ^ invCount (w * sSwap i hi) * (-1) *
                  2 ^ (n * (n - 1) / 2 - (invCount (w * sSwap i hi) + 1))) := by ring
      ext g; have hg := congr_arg (fun z : MonoidAlgebra ℤ (G n) => z.coeff g) (hL.symm.trans hR)
      simp only [coeff_smul_eq, Nat.cast_pow, Nat.cast_ofNat] at hg
      exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) hg

private def finCut {n : ℕ} (p q : Fin (n + 1)) (hq : q ≠ p) : Fin n :=
  if h : q.val < p.val then ⟨q.val, lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩
  else ⟨q.val - 1, by have hne : q.val ≠ p.val := fun e => hq (Fin.ext e); have := q.isLt; have := p.isLt; omega⟩

private lemma finCut_congr {n : ℕ} {p₁ p₂ q₁ q₂ : Fin (n + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (h₁ : q₁ ≠ p₁) (h₂ : q₂ ≠ p₂) : finCut p₁ q₁ h₁ = finCut p₂ q₂ h₂ := by subst hp; subst hq; rfl

private lemma finCut_succAbove {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    finCut p (p.succAbove x) (Fin.succAbove_ne p x) = x := by
  ext; simp only [finCut, Fin.succAbove]
  by_cases h : x.castSucc < p
  · have hlt : x.val < p.val := h
    simp only [h, ↓reduceIte, Fin.val_castSucc, hlt, ↓reduceDIte]
  · have hge : p.val ≤ x.val := not_lt.mp h
    have hnlt : ¬ x.val + 1 < p.val := by omega
    simp only [h, ↓reduceIte, Fin.val_succ, hnlt, ↓reduceDIte]; omega

private lemma succAbove_finCut {n : ℕ} {p q : Fin (n + 1)} (hq : q ≠ p) :
    p.succAbove (finCut p q hq) = q := by
  ext; have hne : q.val ≠ p.val := fun h => hq (Fin.ext h)
  simp only [finCut, Fin.succAbove]
  by_cases h : q.val < p.val
  · have hlt : (⟨q.val, lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩ : Fin n).castSucc < p := h
    simp only [h, ↓reduceDIte, hlt, ↓reduceIte, Fin.val_castSucc]
  · have hge : p.val < q.val := lt_of_le_of_ne (not_lt.mp h) hne.symm
    have hnlt : ¬ (⟨q.val - 1, by have := q.isLt; have := p.isLt; omega⟩ : Fin n).castSucc < p := by
      change ¬ q.val - 1 < p.val; omega
    simp only [h, ↓reduceDIte, hnlt, ↓reduceIte, Fin.val_succ]; omega

def permSplitEquiv (n : ℕ) : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  { toFun := fun (p, e) =>
      { toFun := fun x => if h : x = 0 then p else p.succAbove (e ⟨x.val - 1, by
          have : 0 < x.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e)); have := x.isLt; omega⟩)
        invFun := fun y => if hy : y = p then 0 else Fin.succ (e.symm (finCut p y hy))
        left_inv := fun x => by
          by_cases hx : x = 0
          · subst hx; simp
          · simp only [hx, ↓reduceDIte, dif_neg (Fin.succAbove_ne p _), finCut_succAbove,
              Equiv.symm_apply_apply]
            have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
            ext; simp; omega
        right_inv := fun y => by
          by_cases hy : y = p
          · subst hy; simp
          · simp only [hy, ↓reduceDIte, dif_neg (Fin.succ_ne_zero _), Fin.val_succ, Nat.add_sub_cancel,
              Fin.eta, Equiv.apply_symm_apply, succAbove_finCut hy] }
    invFun := fun σ => (σ 0,
      { toFun := fun x => finCut (σ 0) (σ x.succ) (σ.injective.ne (Fin.succ_ne_zero x))
        invFun := fun y => ⟨(σ.symm ((σ 0).succAbove y)).val - 1, by
          have hne : σ.symm ((σ 0).succAbove y) ≠ 0 :=
            fun h => Fin.succAbove_ne (σ 0) y (by simpa using congr_arg σ h)
          have : 0 < (σ.symm ((σ 0).succAbove y)).val := Nat.pos_of_ne_zero (fun e => hne (Fin.ext e))
          have := (σ.symm ((σ 0).succAbove y)).isLt; omega⟩
        left_inv := fun x => by
          ext; dsimp only
          rw [succAbove_finCut (σ.injective.ne (Fin.succ_ne_zero x)), Equiv.symm_apply_apply]
          simp
        right_inv := fun y => by
          dsimp only
          have hne : σ.symm ((σ 0).succAbove y) ≠ 0 :=
            fun h => Fin.succAbove_ne (σ 0) y (by simpa using congr_arg σ h)
          have hpos : 0 < (σ.symm ((σ 0).succAbove y)).val :=
            Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have hsucc : (⟨(σ.symm ((σ 0).succAbove y)).val - 1,
              by have := (σ.symm ((σ 0).succAbove y)).isLt; omega⟩ : Fin n).succ =
              σ.symm ((σ 0).succAbove y) := by ext; simp; omega
          have harg : σ (⟨(σ.symm ((σ 0).succAbove y)).val - 1,
              by have := (σ.symm ((σ 0).succAbove y)).isLt; omega⟩ : Fin n).succ =
              (σ 0).succAbove y := by rw [hsucc, Equiv.apply_symm_apply]
          exact (finCut_congr rfl harg _ _).trans (finCut_succAbove (σ 0) y) })
    left_inv := fun (p, e) => Prod.ext (by simp) (Equiv.ext fun x => by
      dsimp only [Equiv.coe_fn_mk]
      exact (finCut_congr (by simp) (by simp [Fin.succ_ne_zero]) _ _).trans (finCut_succAbove p (e x)))
    right_inv := fun σ => Equiv.ext fun x => by
      by_cases hx : x = 0
      · subst hx; simp
      · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (Fin.ext h))
        have hsucc : (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin n).succ = x := by ext; simp; omega
        change (if h : x = 0 then σ 0 else
          (σ 0).succAbove (finCut (σ 0) (σ (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin n).succ)
            (σ.injective.ne (Fin.succ_ne_zero _)))) = σ x
        simp only [hx, ↓reduceDIte]
        have heq : finCut (σ 0) (σ (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin n).succ)
            (σ.injective.ne (Fin.succ_ne_zero _)) = finCut (σ 0) (σ x) (σ.injective.ne hx) :=
          finCut_congr rfl (by rw [hsucc]) _ _
        rw [heq, succAbove_finCut (σ.injective.ne hx)] }

lemma invCount_permSplitEquiv (n : ℕ) (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    invCount (permSplitEquiv n (p, e)) = p.val + invCount e := by
  let σ := permSplitEquiv n (p, e)
  have hs : ∀ x : Fin n, σ x.succ = p.succAbove (e x) := fun x => by
    simp [σ, permSplitEquiv, Fin.succ_ne_zero]
  let A := Finset.univ.filter fun x : Fin n => σ x.succ < σ 0; let B := invSet e
  have eAB : invSet σ ≃ A ⊕ B :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ => by
        dsimp only [invSet] at hab; rw [Finset.mem_filter] at hab
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => exact False.elim (lt_irrefl _ hab.2.1)
          | succ b => exact Sum.inl ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2.2⟩⟩
        | succ a => cases b using Fin.cases with
          | zero => exact False.elim (not_lt_of_ge (Fin.succ_pos a).le hab.2.1)
          | succ b => exact Sum.inr ⟨(a, b), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mp hab.2.1,
                by simpa [hs, p.succAbove_lt_succAbove_iff] using hab.2.2⟩⟩
      invFun := fun
        | Sum.inl ⟨b, hb⟩ => ⟨(0, b.succ), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.succ_pos _, (Finset.mem_filter.mp hb).2⟩⟩
        | Sum.inr ⟨⟨a, b⟩, hab⟩ => ⟨(a.succ, b.succ), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hab).2.1,
              by simpa [hs, p.succAbove_lt_succAbove_iff] using (Finset.mem_filter.mp hab).2.2⟩⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => exact False.elim (lt_irrefl _ (Finset.mem_filter.mp hab).2.1)
          | succ b => rfl
        | succ a => cases b using Fin.cases with
          | zero => exact False.elim (not_lt_of_ge (Fin.succ_pos a).le (Finset.mem_filter.mp hab).2.1)
          | succ b => rfl
      right_inv := fun | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl }
  have hA : A.card = p.val := by
    have eA : A ≃ Fin p.val :=
      { toFun := fun ⟨x, hx⟩ => ⟨(e x).val, by
          have hlt : p.succAbove (e x) < p := by
            have h0 : σ 0 = p := by simp [σ, permSplitEquiv]
            simpa [hs, h0] using (Finset.mem_filter.mp hx).2
          simp only [Fin.succAbove] at hlt; split_ifs at hlt <;> simp_all [Fin.lt_def] <;> omega⟩
        invFun := fun j => ⟨e.symm ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h0 : σ 0 = p := by simp [σ, permSplitEquiv]
            rw [hs, h0, Equiv.apply_symm_apply]; simp only [Fin.succAbove]
            have hlt : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ p.isLt)⟩ : Fin n).castSucc < p := j.isLt
            simp [hlt, Fin.lt_def, j.isLt]⟩⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun _ => Fin.ext (by simp) }
    rw [← Fintype.card_coe, Fintype.card_congr eA, Fintype.card_fin]
  have := Fintype.card_congr eAB
  simp only [Fintype.card_coe, Fintype.card_sum] at this
  change (invSet σ).card = _; rw [this, hA]; rfl

lemma sum_pow_invCount (n : ℕ) (t : ℚ) :
    (∑ w : Equiv.Perm (Fin n), t ^ invCount w) = ∏ k : Fin n, ∑ j : Fin (k.val + 1), t ^ j.val := by
  induction n with
  | zero =>
    have h1 : ∀ w : Equiv.Perm (Fin 0), invCount w = 0 := fun w => by simp [invCount, invSet]
    simp [h1]
  | succ n ih =>
    rw [← (permSplitEquiv n).sum_comp, Fintype.sum_prod_type]
    simp_rw [invCount_permSplitEquiv, pow_add, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    rw [Fin.prod_univ_castSucc, mul_comm]; simp only [Fin.val_castSucc, Fin.val_last]

def qNat (n : ℕ) : ℕ := ∏ k : Fin n, (2 ^ (k.val + 1) - 1)
def lamInt (n : ℕ) : ℤ := ∏ k : Fin n, (((2 : ℤ) ^ (k.val + 1) - (-1 : ℤ) ^ (k.val + 1)) / 3)

lemma qNat_odd (n : ℕ) : Odd (qNat n) :=
  Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one fun k _ => by
    have h2 : 2 ^ (k.val + 1) = 2 * 2 ^ k.val := pow_succ' 2 k.val
    have h1 : 1 ≤ 2 ^ k.val := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨2 ^ k.val - 1, by omega⟩

lemma lamInt_odd (n : ℕ) : Odd (lamInt n) :=
  Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one fun k _ => by
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp ((by decide : (2 : ℤ) ≡ -1 [ZMOD 3]).pow (k.val + 1)).symm
    rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hev : Even ((2 : ℤ) ^ (k.val + 1)) := even_two.pow_of_ne_zero (Nat.succ_ne_zero k.val)
    have hodd : Odd ((2 : ℤ) ^ (k.val + 1) - (-1 : ℤ) ^ (k.val + 1)) :=
      hev.sub_odd (Odd.pow (by decide : Odd (-1 : ℤ)))
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | hmo
    · exfalso; have : Even (3 * (r + r)) := ⟨3 * r, by ring⟩; rw [← hm] at this
      exact (Int.not_even_iff_odd.mpr hodd) this
    · exact hmo

lemma qNat_eq_sum (n : ℕ) :
    (qNat n : ℤ) = ∑ w : Equiv.Perm (Fin n), (2 : ℤ) ^ (n * (n - 1) / 2 - invCount w) := by
  suffices h : (qNat n : ℚ) = ∑ w : Equiv.Perm (Fin n), (2 : ℚ) ^ (n * (n - 1) / 2 - invCount w) by
    exact_mod_cast h
  have hN : n * (n - 1) / 2 = ∑ k : Fin n, k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
  have hfactor : ∀ k : ℕ, (2 : ℚ) ^ k * (∑ j : Fin (k + 1), (2⁻¹ : ℚ) ^ j.val) = (2 ^ (k + 1) - 1 : ℕ) :=
    fun k => by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [mul_add, pow_succ', mul_assoc, ih]
        have hinv : (2 : ℚ) ^ k * (2⁻¹ : ℚ) ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        calc 2 * (2 ^ (k + 1) - 1) + 2 * 2 ^ k * (2⁻¹ : ℚ) ^ (k + 1)
            = 2 * (2 ^ (k + 1) - 1) + (2 ^ k * (2⁻¹ : ℚ) ^ k) * (2 * 2⁻¹) := by rw [pow_succ']; ring
          _ = 2 ^ (k + 1 + 1) - 1 := by rw [hinv]; norm_num; ring
  have hprod : (∏ k : Fin n, (2 : ℚ) ^ k.val) * (∑ w : Equiv.Perm (Fin n), (2⁻¹ : ℚ) ^ invCount w) =
      (qNat n : ℚ) := by
    rw [sum_pow_invCount, ← Finset.prod_mul_distrib, qNat, Nat.cast_prod]
    exact Finset.prod_congr rfl fun k _ => hfactor k.val
  rw [← hprod, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, ← hN, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity),
    ← pow_add, Nat.sub_add_cancel (invCount_le w)]

lemma lamInt_eq_sum (n : ℕ) :
    lamInt n = ∑ w : Equiv.Perm (Fin n), (-1 : ℤ) ^ invCount w * (2 : ℤ) ^ (n * (n - 1) / 2 - invCount w) := by
  suffices h : (lamInt n : ℚ) =
      ∑ w : Equiv.Perm (Fin n), (-1 : ℚ) ^ invCount w * (2 : ℚ) ^ (n * (n - 1) / 2 - invCount w) by
    exact_mod_cast h
  have hN : n * (n - 1) / 2 = ∑ k : Fin n, k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
  have hgeom : ∀ k : ℕ, 3 * ((2 : ℚ) ^ k * ∑ j : Fin (k + 1), (-2⁻¹ : ℚ) ^ j.val) =
      (2 : ℚ) ^ (k + 1) - (-1 : ℚ) ^ (k + 1) := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add]
      calc 3 * ((2 : ℚ) ^ (k + 1) * ∑ x : Fin (k + 1), (-2⁻¹) ^ x.val + 2 ^ (k + 1) * (-2⁻¹) ^ (k + 1))
          = 2 * (3 * ((2 : ℚ) ^ k * ∑ x : Fin (k + 1), (-2⁻¹) ^ x.val)) + 3 * (-1 : ℚ) ^ (k + 1) := by
              rw [show (-2⁻¹ : ℚ) = (-1 : ℚ) * (2 : ℚ)⁻¹ by ring, mul_pow, inv_pow,
                mul_comm ((-1 : ℚ) ^ _), ← mul_assoc (2 ^ (k + 1)),
                mul_inv_cancel₀ (by positivity : (2 : ℚ) ^ (k + 1) ≠ 0), one_mul, pow_succ']; ring
        _ = 2 ^ (k + 1 + 1) - (-1) ^ (k + 1 + 1) := by rw [ih, pow_succ', pow_succ']; ring
  have hfactor : ∀ k : ℕ, (2 : ℚ) ^ k * (∑ j : Fin (k + 1), (-2⁻¹ : ℚ) ^ j.val) =
      (((2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) / 3 : ℤ) := fun k => by
    have hdvd : (3 : ℤ) ∣ ((2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) :=
      Int.modEq_iff_dvd.mp ((by decide : (2 : ℤ) ≡ -1 [ZMOD 3]).pow (k + 1)).symm
    apply mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0)
    have h3 : (3 : ℚ) * ((((2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) / 3 : ℤ) : ℚ) =
        (2 : ℚ) ^ (k + 1) - (-1 : ℚ) ^ (k + 1) := by
      have hz : (3 : ℤ) * (((2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) / 3) =
          (2 : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1) := Int.mul_ediv_cancel' hdvd
      exact_mod_cast hz
    rw [h3, hgeom]
  have hprod : (∏ k : Fin n, (2 : ℚ) ^ k.val) * (∑ w : Equiv.Perm (Fin n), (-2⁻¹ : ℚ) ^ invCount w) =
      (lamInt n : ℚ) := by
    rw [sum_pow_invCount, ← Finset.prod_mul_distrib, lamInt, Int.cast_prod]
    exact Finset.prod_congr rfl fun k _ => hfactor k.val
  rw [← hprod, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, ← hN, show (-2⁻¹ : ℚ) = (-1 : ℚ) * (2 : ℚ)⁻¹ by ring, mul_pow,
    ← mul_assoc, mul_comm ((2 : ℚ) ^ _), mul_assoc, mul_eq_mul_left_iff]
  left; rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add,
    Nat.sub_add_cancel (invCount_le w)]

private lemma poly_step_idem {R : Type*} [Ring R] (a : R) :
    (-2 * a ^ 3 + 3 * a ^ 2) ^ 2 - (-2 * a ^ 3 + 3 * a ^ 2) =
      (a ^ 2 - a) ^ 2 * (4 * a ^ 2 - 4 * a - 3) := by noncomm_ring

private lemma poly_step_sub {R : Type*} [Ring R] (a : R) :
    (-2 * a ^ 3 + 3 * a ^ 2) - a = (a ^ 2 - a) * (-2 * a + 1) := by noncomm_ring

private lemma poly_step_idem_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a d : A) (c : R) (h : a ^ 2 - a = c • d) :
    (-2 * a ^ 3 + 3 * a ^ 2) ^ 2 - (-2 * a ^ 3 + 3 * a ^ 2) =
      c ^ 2 • (d * d * (4 * a ^ 2 - 4 * a - 3)) := by
  rw [poly_step_idem, h, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, smul_mul_assoc]

lemma padic_idempotent_lift {M : Type*} [Group M] [Fintype M] [DecidableEq M]
    (e' x z : MonoidAlgebra ℤ_[2] M) (lam : ℤ) (hlam_odd : Odd lam)
    (he_idem : e' * e' = e') (hx : x = e' + (2 : ℤ_[2]) • z) (hex : e' * x = (lam : ℤ_[2]) • e') :
    ∃ eTilde : MonoidAlgebra ℤ_[2] M,
      (∀ g : M, Filter.Tendsto
        (fun k => ((fun a => -2 * a ^ 3 + 3 * a ^ 2)^[k] x).coeff g)
        Filter.atTop (nhds (eTilde.coeff g))) ∧
      eTilde * eTilde = eTilde ∧ e' * eTilde = e' := by
  let step : MonoidAlgebra ℤ_[2] M → MonoidAlgebra ℤ_[2] M := fun a => -2 * a ^ 3 + 3 * a ^ 2
  let aSeq : ℕ → MonoidAlgebra ℤ_[2] M := fun k => step^[k] x
  have ha_idem : ∀ k : ℕ, ∃ d : MonoidAlgebra ℤ_[2] M, aSeq k ^ 2 - aSeq k = (2 : ℤ_[2]) ^ (2 ^ k) • d := fun k => by
    induction k with
    | zero =>
      refine ⟨e' * z + z * e' + (2 : ℤ_[2]) • (z ^ 2) - z, ?_⟩
      change x ^ 2 - x = (2 : ℤ_[2]) ^ 1 • _
      rw [hx, sq, add_mul, mul_add, mul_add, he_idem, pow_one,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_sub, smul_add, smul_add, smul_smul, sq z]
      abel
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih; refine ⟨d * d * (4 * aSeq k ^ 2 - 4 * aSeq k - 3), ?_⟩
      have hsucc : aSeq (k + 1) = -2 * aSeq k ^ 3 + 3 * aSeq k ^ 2 := by
        dsimp only [aSeq]; rw [Function.iterate_succ_apply']
      rw [hsucc, poly_step_idem_smul (aSeq k) d ((2 : ℤ_[2]) ^ (2 ^ k)) hd, ← pow_mul,
        mul_comm (2 ^ k) 2, ← pow_succ']
  have h2p : ∀ m : ℕ, ‖(2 : ℤ_[2]) ^ m‖ = (1 / 2 : ℝ) ^ m := fun m => by
    rw [norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.norm_p, Nat.cast_ofNat, one_div]
  have hnorm_smul : ∀ (m : ℕ) (w : MonoidAlgebra ℤ_[2] M) (g : M),
      ‖((2 : ℤ_[2]) ^ m • w).coeff g‖ ≤ (1 / 2 : ℝ) ^ m := fun m w g => by
    rw [coeff_smul_eq, norm_mul, h2p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have hcauchy : ∀ g : M, CauchySeq (fun k => (aSeq k).coeff g) := fun g => by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k => ?_
    obtain ⟨d, hd⟩ := ha_idem k
    have hstep : aSeq (k + 1) - aSeq k = (2 : ℤ_[2]) ^ (2 ^ k) • (d * (-2 * aSeq k + 1)) := by
      have hsucc : aSeq (k + 1) = -2 * aSeq k ^ 3 + 3 * aSeq k ^ 2 := by
        dsimp only [aSeq]; rw [Function.iterate_succ_apply']
      rw [hsucc, poly_step_sub (aSeq k), hd, smul_mul_assoc]
    rw [dist_comm, dist_eq_norm, ← coeff_sub_eq, hstep, one_mul]
    have hpow : k ≤ 2 ^ k := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    exact (hnorm_smul (2 ^ k) _ g).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow)
  choose c hc using fun g => CompleteSpace.complete (hcauchy g)
  let eTilde : MonoidAlgebra ℤ_[2] M := ∑ g : M, (c g) • MonoidAlgebra.of ℤ_[2] M g
  have heT_coeff : ∀ g : M, eTilde.coeff g = c g := fun g => by
    simp only [eTilde, coeff_sum_eq, coeff_smul_eq, coeff_of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlim : ∀ g : M, Filter.Tendsto (fun k => (aSeq k).coeff g) Filter.atTop (nhds (eTilde.coeff g)) :=
    fun g => by rw [heT_coeff]; exact hc g
  have hmul_lim : ∀ (xSeq ySeq : ℕ → MonoidAlgebra ℤ_[2] M) (u v : MonoidAlgebra ℤ_[2] M),
      (∀ g, Filter.Tendsto (fun k => (xSeq k).coeff g) Filter.atTop (nhds (u.coeff g))) →
      (∀ g, Filter.Tendsto (fun k => (ySeq k).coeff g) Filter.atTop (nhds (v.coeff g))) →
      ∀ g, Filter.Tendsto (fun k => (xSeq k * ySeq k).coeff g) Filter.atTop (nhds ((u * v).coeff g)) :=
    fun xSeq ySeq u v hx' hy' g => by
      have hcoeff_mul : ∀ a b : MonoidAlgebra ℤ_[2] M,
          (a * b).coeff g = ∑ p : M, ∑ q : M, if p * q = g then a.coeff p * b.coeff q else 0 :=
        fun a b => by
          have ha : a = ∑ p : M, a.coeff p • MonoidAlgebra.of ℤ_[2] M p := by
            ext z; simp only [coeff_sum_eq, coeff_smul_eq, coeff_of_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hb : b = ∑ q : M, b.coeff q • MonoidAlgebra.of ℤ_[2] M q := by
            ext z; simp only [coeff_sum_eq, coeff_smul_eq, coeff_of_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          conv_lhs =>
            rw [ha, hb]
            simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
              coeff_sum_eq, coeff_smul_eq, coeff_of_apply, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      simp_rw [hcoeff_mul]; refine tendsto_finset_sum _ fun p _ => tendsto_finset_sum _ fun q _ => ?_
      by_cases hpq : p * q = g
      · simp only [hpq, ↓reduceIte]; exact (hx' p).mul (hy' q)
      · simp only [hpq, ↓reduceIte]; exact tendsto_const_nhds
  have heT_idem : eTilde * eTilde = eTilde := by
    ext g; have h1 := (hmul_lim aSeq aSeq eTilde eTilde hlim hlim g).sub (hlim g)
    have h0 : Filter.Tendsto (fun k => (aSeq k ^ 2 - aSeq k).coeff g) Filter.atTop (nhds 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_; simp_rw [sub_zero]
      refine squeeze_zero (g := fun k => (1 / 2 : ℝ) ^ k) (fun _ => norm_nonneg _) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      obtain ⟨d, hd⟩ := ha_idem k; rw [hd]
      exact (hnorm_smul (2 ^ k) d g).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
    simp_rw [← sq, ← coeff_sub_eq] at h1
    have hdiff := tendsto_nhds_unique h1 h0
    rw [sq, coeff_sub_eq] at hdiff; exact sub_eq_zero.mp hdiff
  have he_step : ∀ k : ℕ, ∃ t : ℤ, e' * aSeq k = (t : ℤ_[2]) • e' ∧ (2 ^ (2 ^ k) : ℤ) ∣ (t - 1) :=
    fun k => by
      induction k with
      | zero =>
        refine ⟨lam, hex, ?_⟩
        obtain ⟨r, hr⟩ := hlam_odd
        exact ⟨r, by omega⟩
      | succ k ih =>
        obtain ⟨t, hst, hdvd⟩ := ih; refine ⟨-2 * t ^ 3 + 3 * t ^ 2, ?_, ?_⟩
        · have h2 : e' * aSeq k ^ 2 = ((t ^ 2 : ℤ) : ℤ_[2]) • e' := by
            rw [sq, ← mul_assoc, hst, smul_mul_assoc, hst, smul_smul, ← Int.cast_mul, ← sq]
          have h3 : e' * aSeq k ^ 3 = ((t ^ 3 : ℤ) : ℤ_[2]) • e' := by
            rw [pow_succ, ← mul_assoc, h2, smul_mul_assoc, hst, smul_smul, ← Int.cast_mul, ← pow_succ]
          have hsucc : aSeq (k + 1) = step (aSeq k) := by dsimp only [aSeq]; rw [Function.iterate_succ_apply']
          have hst_eq : step (aSeq k) = ((-2 : ℤ) : ℤ_[2]) • aSeq k ^ 3 + ((3 : ℤ) : ℤ_[2]) • aSeq k ^ 2 := by
            dsimp only [step]
            rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, zsmul_eq_mul, zsmul_eq_mul]
            push_cast; rfl
          rw [hsucc, hst_eq, mul_add, mul_smul_comm, mul_smul_comm, h3, h2, smul_smul, smul_smul, ← add_smul]
          congr 1; push_cast; ring
        · obtain ⟨m, hm⟩ := hdvd
          rw [show -2 * t ^ 3 + 3 * t ^ 2 - 1 = -(t - 1) ^ 2 * (2 * t + 1) by ring, hm,
            pow_succ', mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
          exact ⟨-m ^ 2 * (2 * t + 1), by ring⟩
  have hse : e' * eTilde = e' := by
    ext g
    have h1 := hmul_lim (fun _ => e') aSeq e' eTilde (fun _ => tendsto_const_nhds) hlim g
    have h2 : Filter.Tendsto (fun k => (e' * aSeq k).coeff g) Filter.atTop (nhds (e'.coeff g)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun k => (1 / 2 : ℝ) ^ k) (fun _ => norm_nonneg _) (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      obtain ⟨t, hst, m, hm⟩ := he_step k
      rw [hst, coeff_smul_eq, ← sub_one_mul, norm_mul,
        show ((t : ℤ_[2]) - 1) = (2 : ℤ_[2]) ^ (2 ^ k) * (m : ℤ_[2]) by exact_mod_cast hm,
        norm_mul, h2p, mul_assoc]
      have hm1 : ‖(m : ℤ_[2])‖ * ‖e'.coeff g‖ ≤ 1 :=
        mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (PadicInt.norm_le_one _)
      exact (mul_le_of_le_one_right (by positivity) hm1).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
    exact tendsto_nhds_unique h1 h2
  exact ⟨eTilde, hlim, heT_idem, hse⟩

lemma scale_idempotent_and_eig {M : Type*} [Group M] [Fintype M] [DecidableEq M]
    (s x e' : MonoidAlgebra ℤ_[2] M) (q : ℕ) (lam : ℤ) (hq_unit : IsUnit (q : ℤ_[2]))
    (hqe : q • e' = s) (hsq : s * s = (q : ℤ_[2]) • s) (hsx : s * x = (lam : ℤ_[2]) • s) :
    e' * e' = e' ∧ e' * x = (lam : ℤ_[2]) • e' := by
  have hqe' : (q : ℤ_[2]) • e' = s := by rw [Nat.cast_smul_eq_nsmul, hqe]
  have he_idem : e' * e' = e' := by
    have hq2 : (q : ℤ_[2]) * (q : ℤ_[2]) ≠ 0 := mul_ne_zero hq_unit.ne_zero hq_unit.ne_zero
    have heq : ((q : ℤ_[2]) * (q : ℤ_[2])) • (e' * e') = ((q : ℤ_[2]) * (q : ℤ_[2])) • e' := by
      calc ((q : ℤ_[2]) * (q : ℤ_[2])) • (e' * e')
          = ((q : ℤ_[2]) • e') * ((q : ℤ_[2]) • e') := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (q : ℤ_[2]) • ((q : ℤ_[2]) • e') := by rw [hqe', hsq]
        _ = ((q : ℤ_[2]) * (q : ℤ_[2])) • e' := by rw [smul_smul]
    ext g; have hg := congr_arg (fun z : MonoidAlgebra ℤ_[2] M => z.coeff g) heq
    rw [coeff_smul_eq, coeff_smul_eq] at hg
    exact mul_left_cancel₀ hq2 hg
  have hex : e' * x = (lam : ℤ_[2]) • e' := by
    have heq : (q : ℤ_[2]) • (e' * x) = (q : ℤ_[2]) • ((lam : ℤ_[2]) • e') := by
      rw [← smul_mul_assoc, hqe', hsx, smul_comm, hqe']
    ext g; have hg := congr_arg (fun z : MonoidAlgebra ℤ_[2] M => z.coeff g) heq
    rw [coeff_smul_eq, coeff_smul_eq] at hg
    exact mul_left_cancel₀ hq_unit.ne_zero hg
  exact ⟨he_idem, hex⟩

end OMA.P_mo_219900

open OMA.S_mo_219900 OMA.P_mo_219900

theorem OMA.solution : type_of% @OMA.S_mo_219900.main := by
  intro n _; let q := qNat n; let lam := lamInt n
  have hq_odd : Odd q := qNat_odd n; have hlam_odd : Odd lam := lamInt_odd n
  let mapZ : MonoidAlgebra ℤ (G n) →+* MonoidAlgebra ℤ_[2] (G n) :=
    MonoidAlgebra.mapRingHom (G n) (Int.castRingHom ℤ_[2])
  have hs_map : steinbergElt n = mapZ (Sneg n * Bsum n) := by
    simp [steinbergElt, mapZ, Sneg, Bsum, MonoidAlgebra.of_apply]
  have hx_map : unsignedElt n = mapZ (Spos n * Bsum n) := by
    simp [unsignedElt, mapZ, Spos, Bsum, MonoidAlgebra.of_apply]
  have hs_sqZ : (Sneg n * Bsum n) * (Sneg n * Bsum n) = (q : ℤ) • (Sneg n * Bsum n) := by
    calc (Sneg n * Bsum n) * (Sneg n * Bsum n)
        = ∑ w : Equiv.Perm (Fin n), (Equiv.Perm.sign w : ℤ) •
            (Sneg n * Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n w) * Bsum n) := by
              nth_rw 2 [Sneg]; simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
                mul_smul_comm, mul_assoc]
      _ = ∑ w : Equiv.Perm (Fin n), ((2 : ℤ) ^ (n * (n - 1) / 2 - invCount w)) • (Sneg n * Bsum n) :=
            Finset.sum_congr rfl fun w _ => by
              rw [(sign_and_Sneg_Bsum w).2, (sign_and_Sneg_Bsum w).1, smul_smul, ← mul_assoc,
                ← pow_add, ← two_mul, pow_mul]; norm_num
      _ = (q : ℤ) • (Sneg n * Bsum n) := by rw [← Finset.sum_smul, ← qNat_eq_sum]
  have hsx_Z : (Sneg n * Bsum n) * (Spos n * Bsum n) = lam • (Sneg n * Bsum n) := by
    calc (Sneg n * Bsum n) * (Spos n * Bsum n)
        = ∑ w : Equiv.Perm (Fin n), (Sneg n * Bsum n * MonoidAlgebra.of ℤ (G n) (permGL n w) * Bsum n) := by
            simp only [Spos, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ w : Equiv.Perm (Fin n),
            ((-1 : ℤ) ^ invCount w * 2 ^ (n * (n - 1) / 2 - invCount w)) • (Sneg n * Bsum n) :=
            Finset.sum_congr rfl fun w _ => (sign_and_Sneg_Bsum w).2
      _ = lam • (Sneg n * Bsum n) := by rw [← Finset.sum_smul, ← lamInt_eq_sum]
  have hq_unit : IsUnit (q : ℤ_[2]) := by
    by_contra hnu
    have hm : (q : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by rwa [IsLocalRing.mem_maximalIdeal]
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hm
    obtain ⟨m, hm'⟩ := hq_odd
    rw [hm', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hm
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add] at hm; exact one_ne_zero hm
  have hsq : steinbergElt n * steinbergElt n = (q : ℤ_[2]) • steinbergElt n := by
    have h := congr_arg mapZ hs_sqZ
    rw [map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[2], Int.cast_natCast] at h
    simpa only [← hs_map] using h
  have hsx : steinbergElt n * unsignedElt n = (lam : ℤ_[2]) • steinbergElt n := by
    have h := congr_arg mapZ hsx_Z
    rw [map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[2]] at h
    simpa only [← hs_map, ← hx_map] using h
  let e' : MonoidAlgebra ℤ_[2] (G n) := ((hq_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • steinbergElt n
  have hqe : q • e' = steinbergElt n := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2], smul_smul]
    change ((hq_unit.unit : ℤ_[2]) * (hq_unit.unit⁻¹ : ℤ_[2]ˣ)) • steinbergElt n = _
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  obtain ⟨he_idem, hex⟩ := scale_idempotent_and_eig (steinbergElt n) (unsignedElt n) e' q lam hq_unit hqe hsq hsx
  let D := ∑ σ : Equiv.Perm (Fin n),
    (if Equiv.Perm.sign σ = 1 then (0 : ℤ) else (1 : ℤ)) • MonoidAlgebra.of ℤ (G n) (permGL n σ)
  have hdiff : Spos n - Sneg n = (2 : ℤ) • D := by
    simp only [Spos, Sneg, D, ← Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp [hs]
    · simp [hs, MonoidAlgebra.of_apply, ← MonoidAlgebra.single_add]
  have ⟨m, hm⟩ := hq_odd
  have hqe_diff : steinbergElt n - e' = (2 : ℤ_[2]) • (m • e') := by
    calc steinbergElt n - e' = q • e' - e' := by rw [hqe]
      _ = (2 * m + 1) • e' - e' := by congr 1; exact congr_arg (· • e') hm
      _ = (2 * m) • e' := by rw [add_smul, one_smul, add_sub_cancel_right]
      _ = (2 : ℤ_[2]) • (m • e') := by rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℤ_[2]]; rfl
  have h1 := congr_arg mapZ (congr_arg (· * Bsum n) hdiff)
  rw [sub_mul, map_sub, ← hx_map, ← hs_map, smul_mul_assoc, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℤ_[2]] at h1
  let z := mapZ (D * Bsum n) + m • e'
  have hx : unsignedElt n = e' + (2 : ℤ_[2]) • z := by
    have hsum := congr_arg₂ (· + ·) h1 hqe_diff
    simp only [sub_add_sub_cancel, Int.cast_ofNat] at hsum
    dsimp only [z]; rw [smul_add, ← hsum]; abel
  obtain ⟨eTilde, hlim, heT_idem, hse⟩ := padic_idempotent_lift e' (unsignedElt n) z lam hlam_odd he_idem hx hex
  exact ⟨q, e', eTilde, hq_odd, hqe, he_idem, hlim, heT_idem, hse⟩
