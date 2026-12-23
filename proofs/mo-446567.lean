import OMAStatements.S_mo_446567
import Mathlib
-- Credit: @pankajarm

namespace OMA.X446

open OMA.S_mo_446567 TensorProduct

theorem ksignEq (n : ℤ) : ksign n = (n.negOnePow : ℤ) := by
  unfold ksign
  split_ifs with h
  · rw [Int.negOnePow_even _ h]; rfl
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.1 h)]; rfl

theorem ksignAdd (a b : ℤ) : ksign (a + b) = ksign a * ksign b := by
  rw [ksignEq, ksignEq, ksignEq, Int.negOnePow_add]; push_cast; rfl

theorem ksignSq (a : ℤ) : ksign a * ksign a = 1 := by
  rw [← ksignAdd, ksignEq, Int.negOnePow_even _ ⟨a, rfl⟩]; rfl

theorem ksignSucc (a : ℤ) : ksign (a + 1) = -ksign a := by
  rw [ksignAdd, ksignEq 1, Int.negOnePow_one]; push_cast; ring

section
variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem kApp {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ}
    (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
    (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S) (p p' : Fin N × Fin M)
    (u : Fin (r' p'.1) × Fin (s' p'.2)) (v : Fin (r p.1) × Fin (s p.2)) :
    dgKunneth k R S (φ ⊗ₜ[k] ψ) p p' u v =
      ksign (((p'.2 : ℤ) - (p.2 : ℤ)) * (p.1 : ℤ)) • (φ p.1 p'.1 u.1 v.1 ⊗ₜ[k] ψ p.2 p'.2 u.2 v.2) := by
  rfl

theorem part4 (k : Type) [CommRing k] [Nontrivial k] :
    ¬ Function.Surjective (nonPerfectKunneth k) := by
  intro hs
  have key : ∀ t, ∃ n : ℕ, ∀ w : ℕ →₀ k, ∀ m, n ≤ m → (nonPerfectKunneth k t w) m = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun w m _ => by simp⟩
    | tmul f v =>
      refine ⟨v.support.sup id + 1, fun w m hm => ?_⟩
      have hv : v m = 0 := by
        by_contra hc
        have : m ∈ v.support := Finsupp.mem_support_iff.2 hc
        have := Finset.le_sup (f := id) this
        simp at this
        omega
      show (f w • v) m = 0
      rw [Finsupp.smul_apply, hv, smul_zero]
    | add x y hx hy =>
      obtain ⟨n1, h1⟩ := hx
      obtain ⟨n2, h2⟩ := hy
      refine ⟨max n1 n2, fun w m hm => ?_⟩
      rw [map_add, LinearMap.add_apply, Finsupp.add_apply, h1 w m (le_of_max_le_left hm),
        h2 w m (le_of_max_le_right hm), add_zero]
  obtain ⟨t, ht⟩ := hs LinearMap.id
  obtain ⟨n, hn⟩ := key t
  have := hn (Finsupp.single n 1) n le_rfl
  rw [ht] at this
  simp at this

theorem part3 (N M : ℕ) (r r' r'' : Fin N → ℕ) (s s' s'' : Fin M → ℕ)
    (φ₁ : ∀ i i' : Fin N, Matrix (Fin (r'' i')) (Fin (r' i)) R)
    (φ₂ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
    (ψ₁ : ∀ j j' : Fin M, Matrix (Fin (s'' j')) (Fin (s' j)) S)
    (ψ₂ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
    (p₂ q₁ : ℤ)
    (hφ : IsHomog (fun i : Fin N => i.1) φ₂ p₂) (hψ : IsHomog (fun j : Fin M => j.1) ψ₁ q₁) :
    dgHomComp (dgKunneth k R S (φ₁ ⊗ₜ[k] ψ₁)) (dgKunneth k R S (φ₂ ⊗ₜ[k] ψ₂)) =
      ksign (q₁ * p₂) • dgKunneth k R S ((dgHomComp φ₁ φ₂) ⊗ₜ[k] (dgHomComp ψ₁ ψ₂)) := by
  funext p p''
  ext u v
  obtain ⟨i, j⟩ := p
  obtain ⟨i'', j''⟩ := p''
  simp only [dgHomComp, Matrix.sum_apply, Matrix.mul_apply, Pi.smul_apply, Matrix.smul_apply, kApp,
    Fintype.sum_prod_type]
  simp only [TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j' _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_smul]
  by_cases h1 : ((i' : ℕ) : ℤ) = (i : ℕ) + p₂
  · by_cases h2 : ((j'' : ℕ) : ℤ) = (j' : ℕ) + q₁
    · congr 1
      rw [← ksignAdd, ← ksignAdd]
      congr 1
      rw [h1, h2]; ring
    · rw [hψ j' j'' h2]; simp
  · rw [hφ i i' h1]; simp

theorem epsShift (a b c : ℕ) (h : b = c + 1) :
    ksign ((c : ℤ) - (a : ℤ) - 1) = -ksign ((b : ℤ) - (a : ℤ) - 1) := by
  rw [show ((b : ℤ) - (a : ℤ) - 1) = ((c : ℤ) - (a : ℤ) - 1) + 1 by rw [h]; push_cast; ring,
    ksignSucc, neg_neg]

theorem part1b (T : Type) [CommRing T] (I : Type) [Fintype I]
    (deg : I → ℕ) (α β : I → Type)
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (d₁ : ∀ i j : I, Matrix (α j) (α i) T)
    (d₂ : ∀ i j : I, Matrix (β j) (β i) T)
    (h1 : IsCochainComplex deg d₁) (h2 : IsCochainComplex deg d₂)
    (φ : ∀ i i' : I, Matrix (β i') (α i) T) :
    dgHomDiff deg d₁ d₂ (dgHomDiff deg d₁ d₂ φ) = 0 := by
  funext i i'
  simp only [dgHomDiff, Pi.zero_apply]
  have eT1 : ∑ j, d₂ j i' * ∑ l, d₂ l j * φ i l = 0 := by
    simp only [Matrix.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, h2.2, Matrix.zero_mul, Finset.sum_const_zero]
  have eT4 : ∑ j, (ksign ((deg i' : ℤ) - (deg j : ℤ) - 1) • ∑ l, φ l i' * d₁ j l) * d₁ i j = 0 := by
    have : ∀ j, (ksign ((deg i' : ℤ) - (deg j : ℤ) - 1) • ∑ l, φ l i' * d₁ j l) * d₁ i j =
        ksign ((deg i' : ℤ) - (deg i : ℤ) - 2) • ∑ l, φ l i' * (d₁ j l * d₁ i j) := by
      intro j
      by_cases hj : deg j = deg i + 1
      · rw [Matrix.smul_mul, Matrix.sum_mul]
        congr 1
        · congr 1; rw [hj]; push_cast; ring
        · simp only [Matrix.mul_assoc]
      · rw [h1.1 i j hj]; simp
    simp only [this, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Matrix.mul_sum, h1.2, Matrix.mul_zero, Finset.sum_const_zero, smul_zero]
  have eT23 : ∑ j, d₂ j i' * (ksign ((deg j : ℤ) - (deg i : ℤ) - 1) • ∑ l, φ l j * d₁ i l) =
      -(ksign ((deg i' : ℤ) - (deg i : ℤ) - 1) • ∑ j, (∑ l, d₂ l i' * φ j l) * d₁ i j) := by
    have : ∀ j, d₂ j i' * (ksign ((deg j : ℤ) - (deg i : ℤ) - 1) • ∑ l, φ l j * d₁ i l) =
        -(ksign ((deg i' : ℤ) - (deg i : ℤ) - 1) • ∑ l, d₂ j i' * φ l j * d₁ i l) := by
      intro j
      by_cases hj : deg i' = deg j + 1
      · rw [Matrix.mul_smul, epsShift _ _ _ hj, neg_smul, Matrix.mul_sum]
        simp only [Matrix.mul_assoc]
      · rw [h2.1 j i' hj]; simp
    simp only [this, Finset.sum_neg_distrib, ← Finset.smul_sum]
    congr 2
    simp only [Matrix.sum_mul]
    rw [Finset.sum_comm]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, eT1, eT23, eT4]
  simp

def Ic (T : Type) [CommRing T] (a b : ℕ) : Matrix (Fin a) (Fin b) T :=
  Matrix.of fun x y => if x.1 = y.1 then 1 else 0

theorem IcSelf (T : Type) [CommRing T] (a : ℕ) : Ic T a a = 1 := by
  ext x y
  simp [Ic, Matrix.one_apply, Fin.ext_iff]

theorem kronMul {a a' a'' b b' b'' : ℕ} (A : Matrix (Fin a'') (Fin a') R) (B : Matrix (Fin b'') (Fin b') S)
    (C : Matrix (Fin a') (Fin a) R) (D : Matrix (Fin b') (Fin b) S) :
    kronMat k R S A B * kronMat k R S C D = kronMat k R S (A * C) (B * D) := by
  ext u v
  simp only [kronMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

theorem kronZeroL {a a' b b' : ℕ} (B : Matrix (Fin b') (Fin b) S) :
    kronMat k R S (0 : Matrix (Fin a') (Fin a) R) B = 0 := by
  ext u v; simp [kronMat]

theorem kronZeroR {a a' b b' : ℕ} (A : Matrix (Fin a') (Fin a) R) :
    kronMat k R S A (0 : Matrix (Fin b') (Fin b) S) = 0 := by
  ext u v; simp [kronMat]

theorem kronSumL {ι : Type} (t : Finset ι) {a a' b b' : ℕ} (A : ι → Matrix (Fin a') (Fin a) R)
    (B : Matrix (Fin b') (Fin b) S) :
    kronMat k R S (∑ x ∈ t, A x) B = ∑ x ∈ t, kronMat k R S (A x) B := by
  ext u v; simp [kronMat, Matrix.sum_apply, TensorProduct.sum_tmul]

theorem kronSumR {ι : Type} (t : Finset ι) {a a' b b' : ℕ} (A : Matrix (Fin a') (Fin a) R)
    (B : ι → Matrix (Fin b') (Fin b) S) :
    kronMat k R S A (∑ x ∈ t, B x) = ∑ x ∈ t, kronMat k R S A (B x) := by
  ext u v; simp [kronMat, Matrix.sum_apply, TensorProduct.tmul_sum]

theorem dBoxEq {N M : ℕ} {r : Fin N → ℕ} {s : Fin M → ℕ}
    (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
    (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S) (p p' : Fin N × Fin M) :
    dBox k R S dF dG p p' =
      (if p.2 = p'.2 then kronMat k R S (dF p.1 p'.1) (Ic S _ _) else 0) +
      (if p.1 = p'.1 then ksign (p.1 : ℤ) • kronMat k R S (Ic R _ _) (dG p.2 p'.2) else 0) := by
  ext u v
  simp only [dBox, Matrix.of_apply, Matrix.add_apply]
  congr 1
  · by_cases h : p.2 = p'.2
    · simp only [h, true_and, if_true, kronMat, Ic, Matrix.of_apply]
      split_ifs <;> simp
    · simp [h]
  · by_cases h : p.1 = p'.1
    · simp only [h, true_and, if_true, kronMat, Ic, Matrix.of_apply, Matrix.smul_apply]
      split_ifs <;> simp
    · simp [h]

theorem iteMulL {l m n : Type} [Fintype m] {T : Type} [CommRing T] (c : Prop) [Decidable c]
    (A : Matrix l m T) (B : Matrix m n T) :
    (if c then A else 0) * B = if c then A * B else 0 := by
  split_ifs <;> simp

theorem iteMulR {l m n : Type} [Fintype m] {T : Type} [CommRing T] (c : Prop) [Decidable c]
    (A : Matrix l m T) (B : Matrix m n T) :
    A * (if c then B else 0) = if c then A * B else 0 := by
  split_ifs <;> simp

theorem part1a (N M : ℕ) (r : Fin N → ℕ) (s : Fin M → ℕ)
    (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
    (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S)
    (hF : IsCochainComplex (fun i : Fin N => i.1) dF)
    (hG : IsCochainComplex (fun j : Fin M => j.1) dG) :
    IsCochainComplex (fun p : Fin N × Fin M => p.1.1 + p.2.1) (dBox k R S dF dG) := by
  refine ⟨fun p p' hne => ?_, fun p p' => ?_⟩
  · obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := p'
    simp only at hne
    rw [dBoxEq]
    simp only
    have e1 : (if j = j' then kronMat k R S (dF i i') (Ic S (s j') (s j)) else 0) = 0 := by
      split_ifs with hj
      · subst hj; rw [hF.1 i i' (by simp only; omega), kronZeroL]
      · rfl
    have e2 : (if i = i' then ksign (i : ℤ) • kronMat k R S (Ic R (r i') (r i)) (dG j j') else 0)
        = 0 := by
      split_ifs with hi
      · subst hi; rw [hG.1 j j' (by simp only; omega), kronZeroR, smul_zero]
      · rfl
    rw [e1, e2, add_zero]
  · obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := p'
    simp only [dBoxEq, Matrix.add_mul, Matrix.mul_add, iteMulL, iteMulR, Matrix.smul_mul,
      Matrix.mul_smul, kronMul, Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [ite_add_zero, smul_ite, smul_add, smul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, IcSelf, Matrix.mul_one, Matrix.one_mul]
    have z1 : (if j = j' then ∑ x, kronMat k R S (dF x i' * dF i x) (Ic S (s j') (s j)) else 0) = 0 := by
      split_ifs
      · rw [← kronSumL, hF.2 i i', kronZeroL]
      · rfl
    have z2 : (if i = i' then ∑ x, ksign (i : ℤ) • ksign (i : ℤ) •
        kronMat k R S (Ic R (r i') (r i)) (dG x j' * dG j x) else 0) = 0 := by
      split_ifs
      · rw [← Finset.smul_sum, ← Finset.smul_sum, ← kronSumR, hG.2 j j', kronZeroR, smul_zero,
          smul_zero]
      · rfl
    have z3 : ksign (i' : ℤ) • kronMat k R S (dF i i') (dG j j') +
        ksign (i : ℤ) • kronMat k R S (dF i i') (dG j j') = 0 := by
      by_cases h : (i' : ℕ) = (i : ℕ) + 1
      · rw [show ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1 by rw [h]; push_cast; ring, ksignSucc, neg_smul,
          neg_add_cancel]
      · rw [hF.1 i i' h, kronZeroL, smul_zero, smul_zero, add_zero]
    rw [z1, z2, zero_add, add_zero]
    exact z3

theorem ksignCongr (a b : ℤ) (h : Even (a - b)) : ksign a = ksign b := by
  rw [ksignEq, ksignEq, (Int.negOnePow_eq_iff a b).2 h]

theorem kBlock {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ}
    (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
    (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S) (p p' : Fin N × Fin M) :
    dgKunneth k R S (φ ⊗ₜ[k] ψ) p p' =
      ksign (((p'.2 : ℤ) - (p.2 : ℤ)) * (p.1 : ℤ)) • kronMat k R S (φ p.1 p'.1) (ψ p.2 p'.2) := by
  ext u v; rfl

theorem kronSubL {a a' b b' : ℕ} (A A' : Matrix (Fin a') (Fin a) R) (B : Matrix (Fin b') (Fin b) S) :
    kronMat k R S (A - A') B = kronMat k R S A B - kronMat k R S A' B := by
  ext u v; simp [kronMat, TensorProduct.sub_tmul]

theorem kronSubR {a a' b b' : ℕ} (A : Matrix (Fin a') (Fin a) R) (B B' : Matrix (Fin b') (Fin b) S) :
    kronMat k R S A (B - B') = kronMat k R S A B - kronMat k R S A B' := by
  ext u v; simp [kronMat, TensorProduct.tmul_sub]

theorem kronSmulL {a a' b b' : ℕ} (z : ℤ) (A : Matrix (Fin a') (Fin a) R) (B : Matrix (Fin b') (Fin b) S) :
    kronMat k R S (z • A) B = z • kronMat k R S A B := by
  ext u v; simp [kronMat, TensorProduct.smul_tmul']

theorem kronSmulR {a a' b b' : ℕ} (z : ℤ) (A : Matrix (Fin a') (Fin a) R) (B : Matrix (Fin b') (Fin b) S) :
    kronMat k R S A (z • B) = z • kronMat k R S A B := by
  ext u v
  simp only [kronMat, Matrix.of_apply, Matrix.smul_apply]
  exact map_zsmul (TensorProduct.mk k R S (A u.1 v.1)) z (B u.2 v.2)

theorem part2b (N M : ℕ) (r r' : Fin N → ℕ) (s s' : Fin M → ℕ)
    (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
    (dF' : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r' i)) R)
    (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S)
    (dG' : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s' j)) S)
    (hF : IsCochainComplex (fun i : Fin N => i.1) dF)
    (hF' : IsCochainComplex (fun i : Fin N => i.1) dF')
    (hG : IsCochainComplex (fun j : Fin M => j.1) dG)
    (hG' : IsCochainComplex (fun j : Fin M => j.1) dG')
    (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
    (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
    (p q : ℤ) (hφ : IsHomog (fun i : Fin N => i.1) φ p) (hψ : IsHomog (fun j : Fin M => j.1) ψ q) :
    dgHomDiff (fun u : Fin N × Fin M => u.1.1 + u.2.1)
      (dBox k R S dF dG) (dBox k R S dF' dG')
      (dgKunneth k R S (φ ⊗ₜ[k] ψ)) =
    dgKunneth k R S
      ((dgHomDiff (fun i : Fin N => i.1) dF dF' φ) ⊗ₜ[k] ψ +
       ksign p • (φ ⊗ₜ[k] (dgHomDiff (fun j : Fin M => j.1) dG dG' ψ))) := by
  funext P P'
  obtain ⟨i, j⟩ := P
  obtain ⟨i', j'⟩ := P'
  simp only [dgHomDiff, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, kBlock, dBoxEq,
    Matrix.add_mul, Matrix.mul_add, iteMulL, iteMulR, Matrix.smul_mul, Matrix.mul_smul, kronMul,
    Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp only [ite_add_zero, smul_ite, smul_add, smul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, IcSelf, Matrix.mul_one, Matrix.one_mul, kronSubL, kronSubR,
    kronSmulL, kronSmulR, kronSumL, kronSumR]
  set c := ksign ((((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * ((i : ℕ) : ℤ)) with hc
  set ε := ksign ((((i' : ℕ) + (j' : ℕ) : ℕ) : ℤ) - (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) - 1) with hε
  have e1 : ∑ x : Fin N, c • kronMat k R S (dF' x i' * φ i x) (ψ j j') =
      c • ∑ x, kronMat k R S (dF' x i' * φ i x) (ψ j j') := (Finset.smul_sum ..).symm
  have e2 : ∑ x : Fin M, ksign ((((x : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * ((i : ℕ) : ℤ)) • ksign ((i' : ℕ) : ℤ) •
      kronMat k R S (φ i i') (dG' x j' * ψ j x) =
      ksign p • c • ∑ x : Fin M, kronMat k R S (φ i i') (dG' x j' * ψ j x) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : ((i' : ℕ) : ℤ) = (i : ℕ) + p
    · by_cases h2 : ((x : ℕ) : ℤ) = (j : ℕ) + q
      · by_cases h3 : (j' : ℕ) = (x : ℕ) + 1
        · simp only [smul_smul, hc, ← ksignAdd]
          congr 1
          apply ksignCongr
          have h3' : ((j' : ℕ) : ℤ) = (x : ℕ) + 1 := by exact_mod_cast h3
          refine ⟨0, ?_⟩
          rw [h1, h3', h2]; ring
        · rw [hG'.1 x j' h3, Matrix.zero_mul, kronZeroR]; simp
      · rw [hψ j x h2, Matrix.mul_zero, kronZeroR]; simp
    · rw [hφ i i' h1, kronZeroL]; simp
  have e3 : ε • ∑ x : Fin N, ksign ((((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * ((x : ℕ) : ℤ)) •
      kronMat k R S (φ x i' * dF i x) (ψ j j') =
      c • ksign (((i' : ℕ) : ℤ) - ((i : ℕ) : ℤ) - 1) • ∑ x, kronMat k R S (φ x i' * dF i x) (ψ j j') := by
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : (x : ℕ) = (i : ℕ) + 1
    · by_cases h2 : ((i' : ℕ) : ℤ) = (x : ℕ) + p
      · by_cases h3 : ((j' : ℕ) : ℤ) = (j : ℕ) + q
        · simp only [smul_smul, hc, hε, ← ksignAdd]
          congr 1
          apply ksignCongr
          have h1' : ((x : ℕ) : ℤ) = (i : ℕ) + 1 := by exact_mod_cast h1
          refine ⟨q, ?_⟩
          push_cast
          rw [h2, h3, h1']; ring
        · rw [hψ j j' h3, kronZeroR]; simp
      · rw [hφ x i' h2, Matrix.zero_mul, kronZeroL]; simp
    · rw [hF.1 i x h1, Matrix.mul_zero, kronZeroL]; simp
  have e4 : ε • ∑ x : Fin M, ksign ((i : ℕ) : ℤ) • ksign ((((j' : ℕ) : ℤ) - ((x : ℕ) : ℤ)) * ((i : ℕ) : ℤ)) •
      kronMat k R S (φ i i') (ψ x j' * dG j x) =
      ksign p • c • ksign (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1) •
        ∑ x, kronMat k R S (φ i i') (ψ x j' * dG j x) := by
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : (x : ℕ) = (j : ℕ) + 1
    · by_cases h2 : ((j' : ℕ) : ℤ) = (x : ℕ) + q
      · by_cases h3 : ((i' : ℕ) : ℤ) = (i : ℕ) + p
        · simp only [smul_smul, hc, hε, ← ksignAdd]
          congr 1
          apply ksignCongr
          have h1' : ((x : ℕ) : ℤ) = (j : ℕ) + 1 := by exact_mod_cast h1
          refine ⟨0, ?_⟩
          push_cast
          rw [h2, h3, h1']; ring
        · rw [hφ i i' h3, kronZeroL]; simp
      · rw [hψ x j' h2, Matrix.zero_mul, kronZeroR]; simp
    · rw [hG.1 j x h1, Matrix.mul_zero, kronZeroR]; simp
  rw [e1, e2, e3, e4]
  simp only [smul_sub]
  abel

section bij
variable {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ}

def eR (i i' : Fin N) (a : Fin (r' i')) (b : Fin (r i)) :
    R →ₗ[k] (∀ i0 i0' : Fin N, Matrix (Fin (r' i0')) (Fin (r i0)) R) where
  toFun x := fun i0 i0' => Matrix.of fun a0 b0 =>
    if i0 = i ∧ i0' = i' ∧ a0.1 = a.1 ∧ b0.1 = b.1 then x else 0
  map_add' x y := by
    funext i0 i0'; ext a0 b0
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext i0 i0'; ext a0 b0
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

def eS (j j' : Fin M) (c : Fin (s' j')) (d : Fin (s j)) :
    S →ₗ[k] (∀ j0 j0' : Fin M, Matrix (Fin (s' j0')) (Fin (s j0)) S) where
  toFun x := fun j0 j0' => Matrix.of fun c0 d0 =>
    if j0 = j ∧ j0' = j' ∧ c0.1 = c.1 ∧ d0.1 = d.1 then x else 0
  map_add' x y := by
    funext j0 j0'; ext c0 d0
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    funext j0 j0'; ext c0 d0
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem decompR (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) :
    φ = ∑ i, ∑ i', ∑ a : Fin (r' i'), ∑ b : Fin (r i), eR (k := k) i i' a b (φ i i' a b) := by
  funext i0 i0'
  ext a0 b0
  simp only [eR, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Matrix.sum_apply,
    Matrix.of_apply, ite_and]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.val_inj]

theorem decompS (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S) :
    ψ = ∑ j, ∑ j', ∑ c : Fin (s' j'), ∑ d : Fin (s j), eS (k := k) j j' c d (ψ j j' c d) := by
  funext j0 j0'
  ext c0 d0
  simp only [eS, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Matrix.sum_apply,
    Matrix.of_apply, ite_and]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Fin.val_inj]



theorem kEval (i i' : Fin N) (a : Fin (r' i')) (b : Fin (r i)) (j j' : Fin M) (c : Fin (s' j'))
    (d : Fin (s j)) (t : R ⊗[k] S) (P P' : Fin N × Fin M)
    (U : Fin (r' P'.1) × Fin (s' P'.2)) (V : Fin (r P.1) × Fin (s P.2)) :
    dgKunneth k R S (TensorProduct.map (eR (k := k) i i' a b) (eS (k := k) j j' c d) t) P P' U V =
      ksign (((P'.2 : ℤ) - (P.2 : ℤ)) * (P.1 : ℤ)) •
        (if P.1 = i ∧ P'.1 = i' ∧ U.1.1 = a.1 ∧ V.1.1 = b.1 ∧
            P.2 = j ∧ P'.2 = j' ∧ U.2.1 = c.1 ∧ V.2.1 = d.1 then t else 0) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, kApp]
    simp only [eR, eS, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    split_ifs <;> simp_all
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, Matrix.add_apply, hx, hy]
    split_ifs <;> simp [smul_add]

noncomputable def Th (T : ∀ p p' : Fin N × Fin M,
      Matrix (Fin (r' p'.1) × Fin (s' p'.2)) (Fin (r p.1) × Fin (s p.2)) (R ⊗[k] S)) :
    (∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) ⊗[k]
     (∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S) :=
  ∑ i, ∑ i', ∑ a : Fin (r' i'), ∑ b : Fin (r i), ∑ j, ∑ j', ∑ c : Fin (s' j'), ∑ d : Fin (s j),
    ksign (((j' : ℤ) - (j : ℤ)) * (i : ℤ)) •
      TensorProduct.map (eR (k := k) i i' a b) (eS (k := k) j j' c d) (T (i, j) (i', j') (a, c) (b, d))

theorem ThAdd (T T' : ∀ p p' : Fin N × Fin M,
      Matrix (Fin (r' p'.1) × Fin (s' p'.2)) (Fin (r p.1) × Fin (s p.2)) (R ⊗[k] S)) :
    Th (T + T') = Th T + Th T' := by
  simp only [Th, Pi.add_apply, Matrix.add_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem ThK (t) : Th (dgKunneth k R S (r := r) (r' := r') (s := s) (s' := s') t) = t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Th, Pi.zero_apply, Matrix.zero_apply, smul_zero, Finset.sum_const_zero]
  | add x y hx hy => rw [map_add, ThAdd, hx, hy]
  | tmul φ ψ =>
    simp only [Th, kApp, map_zsmul, TensorProduct.map_tmul, smul_smul, ksignSq, one_smul]
    conv_rhs => rw [decompR (k := k) φ, decompS (k := k) ψ]
    simp only [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]

theorem KTh (T : ∀ p p' : Fin N × Fin M,
      Matrix (Fin (r' p'.1) × Fin (s' p'.2)) (Fin (r p.1) × Fin (s p.2)) (R ⊗[k] S)) :
    dgKunneth k R S (Th T) = T := by
  funext P P'
  ext U V
  obtain ⟨i0, j0⟩ := P
  obtain ⟨i0', j0'⟩ := P'
  simp only [Th, map_sum, map_zsmul, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
    Matrix.smul_apply, kEval]
  simp only [ite_and, smul_ite, smul_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Fin.val_inj]
  rw [← mul_assoc, ← Int.cast_mul, ksignSq, Int.cast_one, one_mul]

theorem part2a : Function.Bijective (dgKunneth k R S (N := N) (M := M) (r := r) (r' := r') (s := s) (s' := s')) :=
  ⟨fun x y h => by rw [← ThK x, h, ThK], fun T => ⟨Th T, KTh T⟩⟩

theorem homog (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
    (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
    (p q : ℤ) (hφ : IsHomog (fun i : Fin N => i.1) φ p) (hψ : IsHomog (fun j : Fin M => j.1) ψ q) :
    IsHomog (fun u : Fin N × Fin M => u.1.1 + u.2.1) (dgKunneth k R S (φ ⊗ₜ[k] ψ)) (p + q) := by
  intro P P' h
  rw [kBlock]
  by_cases h1 : ((P'.1 : ℕ) : ℤ) = ((P.1 : ℕ) : ℤ) + p
  · by_cases h2 : ((P'.2 : ℕ) : ℤ) = ((P.2 : ℕ) : ℤ) + q
    · exfalso; apply h; push_cast; omega
    · rw [hψ _ _ h2, kronZeroR, smul_zero]
  · rw [hφ _ _ h1, kronZeroL, smul_zero]

end bij

end

end OMA.X446

theorem OMA.solution : type_of% @OMA.S_mo_446567.main :=
  ⟨fun k R S _ _ _ _ _ N M r s dF dG hF hG => OMA.X446.part1a N M r s dF dG hF hG,
   fun T _ I _ deg α β _ _ d₁ d₂ h1 h2 φ => OMA.X446.part1b T I deg α β d₁ d₂ h1 h2 φ,
   fun k R S _ _ _ _ _ N M r r' s s' dF dF' dG dG' hF hF' hG hG' =>
     ⟨OMA.X446.part2a, fun φ ψ p q hφ hψ =>
       ⟨OMA.X446.homog φ ψ p q hφ hψ, OMA.X446.part2b N M r r' s s' dF dF' dG dG' hF hF' hG hG' φ ψ p q hφ hψ⟩⟩,
   fun k R S _ _ _ _ _ N M r r' r'' s s' s'' φ₁ φ₂ ψ₁ ψ₂ p₂ q₁ hφ hψ =>
     OMA.X446.part3 N M r r' r'' s s' s'' φ₁ φ₂ ψ₁ ψ₂ p₂ q₁ hφ hψ,
   fun k _ _ => OMA.X446.part4 k⟩
