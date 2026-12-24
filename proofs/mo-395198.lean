import OMAStatements.S_mo_395198

open scoped TensorProduct
open OMA.S_mo_395198

namespace OMA.P_mo_395198

universe u v w

/-! ## Section 1: Augmentation ideal, comultiplication, and group structure -/

section Basic

variable {K : Type v} [Field K] {G : Type u} [AddCommGroup G]

lemma charP_addMonoidAlgebra (p : ℕ) [CharP K p] : CharP (AddMonoidAlgebra K G) p :=
  charP_of_injective_algebraMap (algebraMap K (AddMonoidAlgebra K G)).injective p

lemma ideal_smul_mem {R : Type*} [CommRing R] [Algebra K R] {I : Ideal R} (c : K) {x : R}
    (hx : x ∈ I) : c • x ∈ I := by
  rw [← one_mul x, ← smul_mul_assoc]
  exact Ideal.mul_mem_left I (c • 1) hx

omit [AddCommGroup G] in
lemma sum_single_coeff (a : AddMonoidAlgebra K G) :
    a = ∑ g ∈ a.coeff.support, AddMonoidAlgebra.single g (a.coeff g) := by
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_sum]
  have h := (Finsupp.sum_single a.coeff).symm
  rw [Finsupp.sum] at h
  simpa only [AddMonoidAlgebra.coeff_single] using h

lemma addMonoidAlgebra_algHom_ext {A : Type*} [Semiring A] [Algebra K A]
    {f₁ f₂ : AddMonoidAlgebra K G →ₐ[K] A}
    (h : ∀ g : G, f₁ (AddMonoidAlgebra.single g (1 : K)) =
      f₂ (AddMonoidAlgebra.single g (1 : K))) : f₁ = f₂ := by
  apply AlgHom.ext
  intro a
  conv_lhs => rw [sum_single_coeff a]
  conv_rhs => rw [sum_single_coeff a]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : AddMonoidAlgebra.single g (a.coeff g) =
      a.coeff g • AddMonoidAlgebra.single g (1 : K) := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, h g]

lemma augmentation_single (g : G) (c : K) :
    augmentation K G (AddMonoidAlgebra.single g c) = c := by
  simp [augmentation, AddMonoidAlgebra.lift_single]

lemma augmentation_eq_sum (a : AddMonoidAlgebra K G) :
    augmentation K G a = ∑ g ∈ a.coeff.support, a.coeff g := by
  conv_lhs => rw [sum_single_coeff a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact augmentation_single g (a.coeff g)

lemma single_one_sub_mem_augIdeal (g : G) :
    AddMonoidAlgebra.single g (1 : K) - 1 ∈ augIdeal K G := by
  change augmentation K G (AddMonoidAlgebra.single g (1 : K) - 1) = 0
  rw [map_sub, map_one, augmentation_single, sub_self]

lemma eq_sum_single_sub_one_of_mem_augIdeal {a : AddMonoidAlgebra K G} (ha : a ∈ augIdeal K G) :
    a = ∑ g ∈ a.coeff.support, a.coeff g • (AddMonoidAlgebra.single g (1 : K) - 1) := by
  have haug : ∑ g ∈ a.coeff.support, a.coeff g = 0 := by
    rw [← augmentation_eq_sum]
    exact ha
  have h1 : ∑ g ∈ a.coeff.support, a.coeff g • (AddMonoidAlgebra.single g (1 : K) - 1) =
      (∑ g ∈ a.coeff.support, AddMonoidAlgebra.single g (a.coeff g)) -
        (∑ g ∈ a.coeff.support, a.coeff g) • (1 : AddMonoidAlgebra K G) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, haug, zero_smul, sub_zero]
  exact sum_single_coeff a

lemma groupComul_single (g : G) (c : K) :
    groupComul K G (AddMonoidAlgebra.single g c) =
      c • (AddMonoidAlgebra.single g (1 : K) ⊗ₜ[K] AddMonoidAlgebra.single g (1 : K)) := by
  simp [groupComul, AddMonoidAlgebra.lift_single]

lemma sup_pow_le_iSup_mul {R : Type*} [CommRing R] (A B : Ideal R) :
    ∀ m : ℕ, (A ⊔ B) ^ m ≤ ⨆ i : Fin (m + 1), A ^ (i : ℕ) * B ^ (m - (i : ℕ))
  | 0 => by
    simp only [Submodule.pow_zero]
    exact le_iSup_of_le ⟨0, Nat.zero_lt_one⟩ (by simp)
  | m + 1 => by
    rw [pow_succ']
    calc
      (A ⊔ B) * (A ⊔ B) ^ m ≤
          (A ⊔ B) * ⨆ i : Fin (m + 1), A ^ (i : ℕ) * B ^ (m - (i : ℕ)) :=
        Ideal.mul_mono_right (sup_pow_le_iSup_mul A B m)
      _ ≤ ⨆ j : Fin (m + 2), A ^ (j : ℕ) * B ^ (m + 1 - (j : ℕ)) := by
        rw [Ideal.mul_le]
        intro r hr s hs
        have hstep : ∀ x ∈ ⨆ i : Fin (m + 1), A ^ (i : ℕ) * B ^ (m - (i : ℕ)),
            r * x ∈ ⨆ j : Fin (m + 2), A ^ (j : ℕ) * B ^ (m + 1 - (j : ℕ)) := by
          intro x hx
          induction hx using Submodule.iSup_induction' with
          | mem i y hy =>
            rcases Submodule.mem_sup.mp hr with ⟨a, ha, b, hb, rfl⟩
            rw [add_mul]
            refine Submodule.add_mem _ ?_ ?_
            · refine Submodule.mem_iSup_of_mem ⟨(i : ℕ) + 1, Nat.succ_lt_succ i.isLt⟩ ?_
              have hsub : m + 1 - ((i : ℕ) + 1) = m - (i : ℕ) := Nat.succ_sub_succ m i
              rw [hsub, pow_succ', mul_assoc]
              exact Ideal.mul_mem_mul ha hy
            · refine Submodule.mem_iSup_of_mem ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩ ?_
              have hsub : m + 1 - (i : ℕ) = (m - (i : ℕ)) + 1 :=
                Nat.sub_add_comm (Nat.le_of_lt_succ i.isLt)
              rw [hsub, pow_succ', ← mul_assoc, mul_comm (A ^ (i : ℕ)) B, mul_assoc]
              exact Ideal.mul_mem_mul hb hy
          | zero => rw [mul_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        exact hstep s hs

lemma sup_pow_two_mul_le {R : Type*} [CommRing R] (A B : Ideal R) (n : ℕ) :
    (A ⊔ B) ^ (2 * n) ≤ A ^ n ⊔ B ^ n := by
  refine (sup_pow_le_iSup_mul A B (2 * n)).trans (iSup_le fun i => ?_)
  by_cases hi : n ≤ (i : ℕ)
  · exact (Ideal.mul_le_left.trans (Ideal.pow_le_pow_right hi)).trans le_sup_left
  · have h2 : n ≤ 2 * n - (i : ℕ) := by omega
    exact (Ideal.mul_le_right.trans (Ideal.pow_le_pow_right h2)).trans le_sup_right

lemma map_mk_groupComul_eq_zero_of_mem {n : ℕ} {x : AddMonoidAlgebra K G}
    (hx : x ∈ augIdeal K G ^ (2 * n)) :
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (groupComul K G x) = 0 := by
  let incL : AddMonoidAlgebra K G →ₐ[K] (AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G) :=
    Algebra.TensorProduct.includeLeft
  let incR : AddMonoidAlgebra K G →ₐ[K] (AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G) :=
    Algebra.TensorProduct.includeRight
  set JL : Ideal (AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G) :=
    Ideal.map incL.toRingHom (augIdeal K G)
  set JR : Ideal (AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G) :=
    Ideal.map incR.toRingHom (augIdeal K G)
  have h1 : ∀ a ∈ augIdeal K G, groupComul K G a ∈ JL ⊔ JR := by
    intro a ha
    rw [eq_sum_single_sub_one_of_mem_augIdeal ha, map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    rw [map_smul]
    refine ideal_smul_mem _ ?_
    set sg : AddMonoidAlgebra K G := AddMonoidAlgebra.single g (1 : K)
    have hsg : groupComul K G (sg - 1) =
        (sg - 1) ⊗ₜ[K] (1 : AddMonoidAlgebra K G) +
        (1 : AddMonoidAlgebra K G) ⊗ₜ[K] (sg - 1) +
        ((sg - 1) ⊗ₜ[K] (1 : AddMonoidAlgebra K G)) *
          ((1 : AddMonoidAlgebra K G) ⊗ₜ[K] (sg - 1)) := by
      rw [map_sub, map_one, groupComul_single, one_smul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      change sg ⊗ₜ[K] sg - (1 : AddMonoidAlgebra K G) ⊗ₜ[K] 1 = _
      abel
    rw [hsg]
    have hmL : (sg - 1) ⊗ₜ[K] (1 : AddMonoidAlgebra K G) ∈ JL :=
      Ideal.mem_map_of_mem _ (single_one_sub_mem_augIdeal g)
    have hmR : (1 : AddMonoidAlgebra K G) ⊗ₜ[K] (sg - 1) ∈ JR :=
      Ideal.mem_map_of_mem _ (single_one_sub_mem_augIdeal g)
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Ideal.mem_sup_left hmL) (Ideal.mem_sup_right hmR))
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hmL))
  have h2 : groupComul K G x ∈ (JL ⊔ JR) ^ (2 * n) := by
    have hle : Ideal.map (groupComul K G).toRingHom (augIdeal K G) ≤ JL ⊔ JR := by
      rw [Ideal.map_le_iff_le_comap]
      exact h1
    have hpow : Ideal.map (groupComul K G).toRingHom (augIdeal K G ^ (2 * n)) ≤
        (JL ⊔ JR) ^ (2 * n) := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' hle (2 * n)
    exact hpow (Ideal.mem_map_of_mem _ hx)
  have h3 : groupComul K G x ∈ JL ^ n ⊔ JR ^ n := sup_pow_two_mul_le JL JR n h2
  set φ := Algebra.TensorProduct.map
    (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
    (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
  have hJL : JL ^ n ≤ RingHom.ker φ.toRingHom := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro a ha
    change φ (a ⊗ₜ[K] 1) = 0
    rw [Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul]
  have hJR : JR ^ n ≤ RingHom.ker φ.toRingHom := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro a ha
    change φ (1 ⊗ₜ[K] a) = 0
    rw [Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.tmul_zero]
  exact (sup_le hJL hJR) h3

lemma map_mk_groupComul_congr {n : ℕ} {a b : AddMonoidAlgebra K G}
    (h : Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) a =
      Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) b) :
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (groupComul K G a) =
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (groupComul K G b) := by
  have hmem : a - b ∈ augIdeal K G ^ (2 * n) := Ideal.Quotient.eq.mp h
  have hz := map_mk_groupComul_eq_zero_of_mem hmem
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz

lemma isGrouplike_of_exists {u : AugCompletion K G}
    (h1 : ∃ a : AddMonoidAlgebra K G,
      Ideal.Quotient.mk (augIdeal K G ^ 1) a = u.1 1 ∧ augmentation K G a = 1)
    (h2 : ∀ n : ℕ, ∃ a : AddMonoidAlgebra K G,
      Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) a = u.1 (2 * n) ∧
      Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
        (groupComul K G a) = u.1 n ⊗ₜ[K] u.1 n) :
    IsGrouplike u := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases h1 with ⟨b, hb, haug⟩
    have hmem : a - b ∈ augIdeal K G ^ 1 := Ideal.Quotient.eq.mp (ha.trans hb.symm)
    rw [pow_one] at hmem
    have hsub : augmentation K G (a - b) = 0 := hmem
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.trans haug
  · intro n a ha
    rcases h2 n with ⟨b, hb, hcom⟩
    exact (map_mk_groupComul_congr (ha.trans hb.symm)).trans hcom

lemma quotTransition_mk_le (m n : ℕ) (hmn : m ≤ n) (a : AddMonoidAlgebra K G)
    (u : AugCompletion K G) (hu : Ideal.Quotient.mk (augIdeal K G ^ n) a = u.1 n) :
    Ideal.Quotient.mk (augIdeal K G ^ m) a = u.1 m := by
  induction hmn with
  | refl => exact hu
  | @step k _ ih =>
    apply ih
    have := u.2 k
    rw [← hu] at this
    exact this

lemma isGrouplike_one : IsGrouplike (1 : AugCompletion K G) := by
  refine isGrouplike_of_exists ⟨1, rfl, map_one _⟩ fun n => ⟨1, rfl, ?_⟩
  rw [map_one, map_one]
  rfl

lemma isGrouplike_mul {u v : AugCompletion K G} (hu : IsGrouplike u) (hv : IsGrouplike v) :
    IsGrouplike (u * v) := by
  refine isGrouplike_of_exists ?_ ?_
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 1)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (v.1 1)
    refine ⟨a * b, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (a * b) = u.1 1 * v.1 1
      rw [map_mul, ha, hb]
    · rw [map_mul, hu.1 a ha, hv.1 b hb, mul_one]
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 (2 * n))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (v.1 (2 * n))
    refine ⟨a * b, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (a * b) = u.1 (2 * n) * v.1 (2 * n)
      rw [map_mul, ha, hb]
    · rw [map_mul, map_mul, hu.2 n a ha, hv.2 n b hb, Algebra.TensorProduct.tmul_mul_tmul]
      rfl

lemma isGrouplike_canonical (g : G) : IsGrouplike (canonicalGrouplike K G g) := by
  refine isGrouplike_of_exists ⟨AddMonoidAlgebra.single g 1, rfl, augmentation_single g 1⟩
    fun n => ⟨AddMonoidAlgebra.single g 1, rfl, ?_⟩
  rw [groupComul_single, one_smul, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk]
  rfl

lemma canonicalGrouplike_zero : canonicalGrouplike K G 0 = 1 := by
  apply Subtype.ext
  funext n
  rfl

lemma canonicalGrouplike_add (g₁ g₂ : G) :
    canonicalGrouplike K G (g₁ + g₂) =
      canonicalGrouplike K G g₁ * canonicalGrouplike K G g₂ := by
  apply Subtype.ext
  funext n
  change Ideal.Quotient.mk _ (AddMonoidAlgebra.single (g₁ + g₂) (1 : K)) =
    Ideal.Quotient.mk _ (AddMonoidAlgebra.single g₁ (1 : K)) *
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single g₂ (1 : K))
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

lemma augIdeal_pow_zero_eq_top :
    (augIdeal K G ^ 0 : Ideal (AddMonoidAlgebra K G)) = ⊤ := by
  rw [Submodule.pow_zero, Ideal.one_eq_top]

lemma sub_one_pow_eq_zero_of_aug_one {u : AugCompletion K G}
    (hu : ∀ a, Ideal.Quotient.mk (augIdeal K G ^ 1) a = u.1 1 → augmentation K G a = 1)
    (n : ℕ) : (1 - u.1 n) ^ n = 0 := by
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((1 - u.1 0) ^ 0)
    rw [← ha, Ideal.Quotient.eq_zero_iff_mem, augIdeal_pow_zero_eq_top]
    trivial
  | succ m =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 (m + 1))
    have ha1 : Ideal.Quotient.mk (augIdeal K G ^ 1) a = u.1 1 :=
      quotTransition_mk_le 1 (m + 1) (Nat.succ_pos m) a u ha
    have hmem : 1 - a ∈ augIdeal K G := by
      change augmentation K G (1 - a) = 0
      rw [map_sub, map_one, hu a ha1, sub_self]
    have hpow : (1 - a) ^ (m + 1) ∈ augIdeal K G ^ (m + 1) := Ideal.pow_mem_pow hmem (m + 1)
    rw [← ha, ← map_one (Ideal.Quotient.mk (augIdeal K G ^ (m + 1))), ← map_sub, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpow

lemma exists_grouplike_inv {u : AugCompletion K G} (hu : IsGrouplike u) :
    ∃ v : AugCompletion K G, IsGrouplike v ∧ u * v = 1 := by
  let vfun : (n : ℕ) → AddMonoidAlgebra K G ⧸ augIdeal K G ^ n :=
    fun n => ∑ k ∈ Finset.range n, (1 - u.1 n) ^ k
  have hmul_coord : ∀ n : ℕ, u.1 n * vfun n = 1 := by
    intro n
    dsimp only [vfun]
    have h1 : (1 - (1 - u.1 n)) * (∑ k ∈ Finset.range n, (1 - u.1 n) ^ k) =
        1 - (1 - u.1 n) ^ n := by
      have := geom_sum_mul (1 - u.1 n) n
      calc
        (1 - (1 - u.1 n)) * ∑ k ∈ Finset.range n, (1 - u.1 n) ^ k
            = -((∑ k ∈ Finset.range n, (1 - u.1 n) ^ k) * ((1 - u.1 n) - 1)) := by ring
        _ = -((1 - u.1 n) ^ n - 1) := by rw [this]
        _ = 1 - (1 - u.1 n) ^ n := by ring
    have h2 : 1 - (1 - u.1 n) = u.1 n := by ring
    rw [h2, sub_one_pow_eq_zero_of_aug_one hu.1 n, sub_zero] at h1
    exact h1
  have hv_mem : ∀ n : ℕ, quotTransition K G n (vfun (n + 1)) = vfun n := by
    intro n
    dsimp only [vfun]
    rw [map_sum]
    simp only [map_pow, map_sub, map_one, u.2 n]
    rw [Finset.sum_range_succ, sub_one_pow_eq_zero_of_aug_one hu.1 n, add_zero]
  let v : AugCompletion K G := ⟨vfun, hv_mem⟩
  have huv : u * v = 1 := Subtype.ext (funext hmul_coord)
  refine ⟨v, ?_, huv⟩
  refine isGrouplike_of_exists ?_ ?_
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 1)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (v.1 1)
    refine ⟨b, hb, ?_⟩
    have hab : Ideal.Quotient.mk (augIdeal K G ^ 1) (a * b) = 1 := by
      rw [map_mul, ha, hb]
      exact hmul_coord 1
    have hmem : a * b - 1 ∈ augIdeal K G ^ 1 := Ideal.Quotient.eq.mp hab
    rw [pow_one] at hmem
    have hsub : augmentation K G (a * b - 1) = 0 := hmem
    rw [map_sub, map_mul, map_one, hu.1 a ha, one_mul, sub_eq_zero] at hsub
    exact hsub
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 (2 * n))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (v.1 (2 * n))
    refine ⟨b, hb, ?_⟩
    set Qn := AddMonoidAlgebra K G ⧸ augIdeal K G ^ n
    set φ := Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
    have hab : Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) (a * b) = 1 := by
      rw [map_mul, ha, hb]
      exact hmul_coord (2 * n)
    have h1 : (u.1 n ⊗ₜ[K] u.1 n : Qn ⊗[K] Qn) * φ (groupComul K G b) = 1 := by
      have h0 : φ (groupComul K G (a * b)) = 1 := by
        rw [map_mk_groupComul_congr hab, map_one, map_one]
      rw [map_mul, map_mul, hu.2 n a ha] at h0
      exact h0
    have hvu : (v.1 n ⊗ₜ[K] v.1 n : Qn ⊗[K] Qn) * (u.1 n ⊗ₜ[K] u.1 n : Qn ⊗[K] Qn) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm (v.1 n) (u.1 n), hmul_coord n]
      rfl
    have hstep :
        ((v.1 n ⊗ₜ[K] v.1 n : Qn ⊗[K] Qn) * (u.1 n ⊗ₜ[K] u.1 n : Qn ⊗[K] Qn)) *
          φ (groupComul K G b) =
        (v.1 n ⊗ₜ[K] v.1 n : Qn ⊗[K] Qn) *
          ((u.1 n ⊗ₜ[K] u.1 n : Qn ⊗[K] Qn) * φ (groupComul K G b)) := by ring
    rw [hvu, h1] at hstep
    calc
      φ (groupComul K G b) = (1 : Qn ⊗[K] Qn) * φ (groupComul K G b) := by ring
      _ = (v.1 n ⊗ₜ[K] v.1 n : Qn ⊗[K] Qn) * (1 : Qn ⊗[K] Qn) := hstep
      _ = (v.1 n ⊗ₜ[K] v.1 n : Qn ⊗[K] Qn) := by ring

end Basic

/-! ## Section 2: Characteristic `ℓ ≠ p` -/

section CharNe

variable {K : Type v} [Field K] {G : Type u} [AddCommGroup G]

lemma derivedPComplete_coprime_smul_bijective {p ℓ : ℕ} (hcomp : IsDerivedPComplete p G)
    (hcop : Nat.Coprime ℓ p) : Function.Bijective (fun g : G => ℓ • g) := by
  have hbez : (ℓ : ℤ) * Nat.gcdA ℓ p + (p : ℤ) * Nat.gcdB ℓ p = 1 := by
    have := Nat.gcd_eq_gcd_ab ℓ p
    rw [hcop.gcd_eq_one] at this
    exact this.symm
  set a : ℤ := Nat.gcdA ℓ p
  set b : ℤ := Nat.gcdB ℓ p
  constructor
  · intro g₁ g₂ h
    dsimp only at h
    suffices ∀ g : G, ℓ • g = 0 → g = 0 by
      have := this (g₁ - g₂) (by rw [smul_sub, h, sub_self])
      exact sub_eq_zero.mp this
    intro g hg
    have hbg : p • (b • g) = g := by
      calc
        p • (b • g) = ((p : ℤ) * b) • g := by rw [← natCast_zsmul, ← mul_zsmul]
        _ = (1 - (ℓ : ℤ) * a) • g := by
          have : (p : ℤ) * b = 1 - (ℓ : ℤ) * a := by linarith
          rw [this]
        _ = g - a • ((ℓ : ℤ) • g) := by
          rw [sub_zsmul, one_zsmul, mul_comm (ℓ : ℤ) a, mul_zsmul, sub_eq_add_neg]
        _ = g := by rw [natCast_zsmul, hg, smul_zero, sub_zero]
    let y : ℕ → G := fun n => (b ^ n) • g
    have hy : (fun n => y n - p • y (n + 1)) = (fun n => (0 : G) - p • (0 : G)) := by
      funext n
      simp only [y, smul_zero, sub_zero]
      have hp_step : p • (b ^ (n + 1) • g) = b ^ n • g := by
        calc
          p • (b ^ (n + 1) • g)
              = ((p : ℤ) * (b ^ n * b)) • g := by rw [pow_succ, ← natCast_zsmul, ← mul_zsmul]
          _ = (b ^ n * ((p : ℤ) * b)) • g := by ring_nf
          _ = b ^ n • (p • (b • g)) := by rw [mul_zsmul, mul_zsmul, natCast_zsmul]
          _ = b ^ n • g := by rw [hbg]
      rw [hp_step, sub_self]
    have h0 := congrFun (hcomp.1 hy) 0
    simpa [y] using h0
  · intro g
    let x : ℕ → G := fun n => (a * b ^ n) • g
    obtain ⟨y, hy⟩ := hcomp.2 x
    refine ⟨y 0, ?_⟩
    let w : ℕ → G := fun n => ℓ • y n - (b ^ n) • g
    have hw : (fun n => w n - p • w (n + 1)) = (fun n => (0 : G) - p • (0 : G)) := by
      funext n
      simp only [w, smul_zero, sub_zero]
      have hyn : y n - p • y (n + 1) = (a * b ^ n) • g := congrFun hy n
      have h1 : ℓ • y n - p • (ℓ • y (n + 1)) = ℓ • (y n - p • y (n + 1)) := by
        rw [smul_sub, smul_comm]
      have h2 : (ℓ • y n - (b ^ n) • g) - p • (ℓ • y (n + 1) - (b ^ (n + 1)) • g) =
          (ℓ • y n - p • (ℓ • y (n + 1))) - ((b ^ n) • g - p • ((b ^ (n + 1)) • g)) := by
        rw [smul_sub]
        abel
      rw [h2, h1, hyn]
      have h3 : ℓ • ((a * b ^ n) • g) = ((ℓ : ℤ) * a * b ^ n) • g := by
        rw [← natCast_zsmul, ← mul_zsmul, mul_assoc]
      have h4 : p • ((b ^ (n + 1)) • g) = ((p : ℤ) * b * b ^ n) • g := by
        rw [← natCast_zsmul, ← mul_zsmul, pow_succ', mul_assoc]
      rw [h3, h4]
      have h5 : (b ^ n) • g - ((p : ℤ) * b * b ^ n) • g =
          (b ^ n - (p : ℤ) * b * b ^ n) • g := by
        rw [sub_zsmul, ← sub_eq_add_neg]
      rw [h5, sub_eq_add_neg, ← sub_zsmul]
      have hcoef : (ℓ : ℤ) * a * b ^ n - (b ^ n - (p : ℤ) * b * b ^ n) = 0 := by
        calc
          (ℓ : ℤ) * a * b ^ n - (b ^ n - (p : ℤ) * b * b ^ n)
              = ((ℓ : ℤ) * a + (p : ℤ) * b - 1) * b ^ n := by ring
          _ = 0 := by rw [hbez, sub_self, zero_mul]
      rw [hcoef, zero_zsmul]
    have h0 := congrFun (hcomp.1 hw) 0
    simpa [w, sub_eq_zero] using h0

lemma grouplike_eq_one_of_char_ne {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ p)
    (hcomp : IsDerivedPComplete p G) [CharP K ℓ] (u : AugCompletion K G) (hu : IsGrouplike u) :
    u = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP (AddMonoidAlgebra K G) ℓ := charP_addMonoidAlgebra ℓ
  have hcop : Nat.Coprime ℓ p := (Nat.coprime_primes hℓ hp).mpr hne
  have hsurj := (derivedPComplete_coprime_smul_bijective hcomp hcop).2
  have hsq : augIdeal K G ≤ augIdeal K G ^ 2 := by
    intro a ha
    rw [eq_sum_single_sub_one_of_mem_augIdeal ha]
    refine Submodule.sum_mem _ fun g _ => ideal_smul_mem _ ?_
    obtain ⟨h, rfl⟩ := hsurj g
    have hpow : AddMonoidAlgebra.single (ℓ • h) (1 : K) - 1 =
        (AddMonoidAlgebra.single h (1 : K) - 1) ^ ℓ := by
      rw [sub_pow_char, one_pow]
      congr 1
      have hmul : ∀ m : ℕ, (AddMonoidAlgebra.single h (1 : K)) ^ m =
          AddMonoidAlgebra.single (m • h) (1 : K) := by
        intro m
        induction m with
        | zero => simp; rfl
        | succ k ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
      exact (hmul ℓ).symm
    rw [hpow]
    exact Ideal.pow_le_pow_right hℓ.two_le (Ideal.pow_mem_pow (single_one_sub_mem_augIdeal h) ℓ)
  have hpow_eq : ∀ n : ℕ, 1 ≤ n → augIdeal K G ^ n = augIdeal K G := by
    intro n hn
    apply le_antisymm
    · exact (Ideal.pow_le_pow_right hn).trans (by rw [pow_one])
    · induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => rw [pow_one]
        | succ k =>
          have h1 : augIdeal K G ≤ augIdeal K G ^ (k + 1) := ih (Nat.succ_pos k)
          calc
            augIdeal K G ≤ augIdeal K G ^ 2 := hsq
            _ = augIdeal K G * augIdeal K G := sq _
            _ ≤ augIdeal K G ^ (k + 1) * augIdeal K G := Ideal.mul_mono_left h1
            _ = augIdeal K G ^ (k + 2) := (pow_succ _ _).symm
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 0)
    have : Ideal.Quotient.mk (augIdeal K G ^ 0) a = Ideal.Quotient.mk (augIdeal K G ^ 0) 1 := by
      rw [Ideal.Quotient.eq, augIdeal_pow_zero_eq_top]
      trivial
    exact ha.symm.trans this
  | succ m =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 (m + 1))
    have ha1 : Ideal.Quotient.mk (augIdeal K G ^ 1) a = u.1 1 :=
      quotTransition_mk_le 1 (m + 1) (Nat.succ_pos m) a u ha
    have hmem : a - 1 ∈ augIdeal K G := by
      change augmentation K G (a - 1) = 0
      rw [map_sub, map_one, hu.1 a ha1, sub_self]
    rw [← ha]
    change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ 1
    rw [Ideal.Quotient.eq, hpow_eq (m + 1) (Nat.succ_pos m)]
    exact hmem

end CharNe

/-! ## Section 3: Characteristic `p` (Prüfer decomposition and grouplike classification) -/

section CharP

lemma bounded_pgroup_split {p : ℕ} (hp : p.Prime) {A : Type u} [AddCommGroup A] (n : ℕ)
    (hA : ∀ a : A, p ^ (n + 1) • a = 0) :
    ∃ (J : Type u) (C : AddSubgroup A),
      (∀ c : C, p ^ n • c = 0) ∧
      Nonempty (A ≃+ (J →₀ ZMod (p ^ (n + 1))) × C) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
  let W : AddSubgroup A := AddMonoidHom.range (nsmulAddMonoidHom (p ^ n) : A →+ A)
  have hW_p : ∀ w : W, p • w = 0 := by
    intro ⟨w, g, hg⟩
    apply Subtype.ext
    change p • w = 0
    have hg' : p ^ n • g = w := hg
    rw [← hg', ← mul_nsmul', mul_comm, ← pow_succ]
    exact hA g
  let : Module (ZMod p) W :=
    { smul := fun r w => r.val • w
      one_smul := fun w => by
        change (1 : ZMod p).val • w = w
        rw [ZMod.val_one, one_smul]
      mul_smul := fun r s w => by
        change (r * s).val • w = r.val • (s.val • w)
        rw [← mul_nsmul' w r.val s.val, ZMod.val_mul]
        have hmod : (r.val * s.val) % p + p * ((r.val * s.val) / p) = r.val * s.val :=
          Nat.mod_add_div _ _
        calc
          ((r.val * s.val) % p) • w
              = ((r.val * s.val) % p) • w + ((r.val * s.val) / p) • (p • w) := by
                rw [hW_p w, smul_zero, add_zero]
          _ = ((r.val * s.val) % p + p * ((r.val * s.val) / p)) • w := by
                rw [add_nsmul, mul_comm p, mul_nsmul']
          _ = (r.val * s.val) • w := by rw [hmod]
      smul_zero := fun r => nsmul_zero r.val
      smul_add := fun r x y => nsmul_add x y r.val
      add_smul := fun r s w => by
        change (r + s).val • w = r.val • w + s.val • w
        rw [ZMod.val_add, ← add_nsmul]
        have hmod : (r.val + s.val) % p + p * ((r.val + s.val) / p) = r.val + s.val :=
          Nat.mod_add_div _ _
        calc
          ((r.val + s.val) % p) • w
              = ((r.val + s.val) % p) • w + ((r.val + s.val) / p) • (p • w) := by
                rw [hW_p w, smul_zero, add_zero]
          _ = ((r.val + s.val) % p + p * ((r.val + s.val) / p)) • w := by
                rw [add_nsmul, mul_comm p, mul_nsmul']
          _ = (r.val + s.val) • w := by rw [hmod]
      zero_smul := fun w => by
        change (0 : ZMod p).val • w = 0
        rw [ZMod.val_zero, zero_smul] }
  let b := Module.Basis.ofVectorSpace (ZMod p) W
  let J : Type u := ↑(Module.Basis.ofVectorSpaceIndex (ZMod p) W)
  have hx_ex : ∀ j : J, ∃ x : A, p ^ n • x = (b j : A) := fun j => (b j).2
  choose x hx using hx_ex
  let g_hom : J → ZMod (p ^ (n + 1)) →+ A := fun j =>
    { toFun := fun r => r.val • x j
      map_zero' := by simp
      map_add' := fun r s => by
        rw [ZMod.val_add, ← add_nsmul]
        have hmod : (r.val + s.val) % p ^ (n + 1) +
            p ^ (n + 1) * ((r.val + s.val) / p ^ (n + 1)) = r.val + s.val :=
          Nat.mod_add_div _ _
        calc
          ((r.val + s.val) % p ^ (n + 1)) • x j
              = ((r.val + s.val) % p ^ (n + 1)) • x j +
                  ((r.val + s.val) / p ^ (n + 1)) • (p ^ (n + 1) • x j) := by
                rw [hA (x j), smul_zero, add_zero]
          _ = ((r.val + s.val) % p ^ (n + 1) +
                p ^ (n + 1) * ((r.val + s.val) / p ^ (n + 1))) • x j := by
                rw [add_nsmul, mul_comm (p ^ (n + 1)), mul_nsmul']
          _ = (r.val + s.val) • x j := by rw [hmod] }
  let f : (J →₀ ZMod (p ^ (n + 1))) →+ A := Finsupp.liftAddHom g_hom
  have hf_single : ∀ (j : J) (r : ZMod (p ^ (n + 1))),
      f (Finsupp.single j r) = r.val • x j := fun j r => Finsupp.liftAddHom_apply_single _ _ _
  have hf_pn : ∀ (v : J →₀ ZMod (p ^ (n + 1))), p • v = 0 → f v = 0 → v = 0 := by
    intro v hpv hfv
    have hdiv : ∀ j : J, p ^ n ∣ (v j).val := by
      intro j
      have hpj : (p : ZMod (p ^ (n + 1))) * v j = 0 := by
        have := congrFun (congrArg DFunLike.coe hpv) j
        simpa [nsmul_eq_mul] using this
      have hdvd : p ^ (n + 1) ∣ p * (v j).val := by
        have hcast : ((p * (v j).val : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact hpj
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd' : p * p ^ n ∣ p * (v j).val := by
        rw [← pow_succ']
        exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
    let c : J →₀ ZMod p :=
      Finsupp.onFinset v.support (fun j => (((v j).val / p ^ n : ℕ) : ZMod p))
        (fun j hj => by
          rw [Finsupp.mem_support_iff]
          intro h0
          apply hj
          rw [h0, ZMod.val_zero, Nat.zero_div, Nat.cast_zero])
    have hlt_q : ∀ j : J, (v j).val / p ^ n < p := fun j => by
      have hlt1 : (v j).val < p ^ n * p := by
        rw [← pow_succ]
        exact ZMod.val_lt _
      exact Nat.div_lt_of_lt_mul hlt1
    have hc_sum : (Finsupp.linearCombination (ZMod p) b c : W) = 0 := by
      apply Subtype.ext
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      change W.subtype (∑ j ∈ c.support, c j • b j) = 0
      rw [map_sum]
      change (∑ j ∈ c.support, (c j).val • (b j : A)) = 0
      have hsub : c.support ⊆ v.support := Finsupp.support_onFinset_subset
      rw [Finset.sum_subset hsub (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, ZMod.val_zero, zero_smul])]
      have hfv' : ∑ j ∈ v.support, (v j).val • x j = 0 := by
        simpa [f, Finsupp.liftAddHom_apply, Finsupp.sum, g_hom] using hfv
      rw [← hfv']
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcval : (c j).val = (v j).val / p ^ n := by
        change ((((v j).val / p ^ n : ℕ) : ZMod p)).val = _
        rw [ZMod.val_natCast_of_lt (hlt_q j)]
      rw [hcval, ← hx j, ← mul_nsmul', Nat.div_mul_cancel (hdiv j)]
    have hc0 : c = 0 :=
      b.repr.symm.injective (by simpa [Module.Basis.repr_symm_apply] using hc_sum)
    ext j
    have hcj : c j = 0 := congrFun (congrArg DFunLike.coe hc0) j
    have hq0 : (v j).val / p ^ n = 0 := by
      have : ((((v j).val / p ^ n : ℕ) : ZMod p)).val = 0 := by
        change (c j).val = 0
        rw [hcj, ZMod.val_zero]
      rwa [ZMod.val_natCast_of_lt (hlt_q j)] at this
    have hv0 : (v j).val = 0 := by
      rw [← Nat.div_mul_cancel (hdiv j), hq0, zero_mul]
    exact (ZMod.val_eq_zero (v j)).mp hv0
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hfv
    have hstep : ∀ k : ℕ, k ≤ n + 1 → p ^ (n + 1 - k) • v = 0 := by
      intro k hk
      induction k with
      | zero =>
        ext j
        simp only [Nat.sub_zero, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply,
          nsmul_eq_mul]
        have : ((p ^ (n + 1) : ℕ) : ZMod (p ^ (n + 1))) = 0 := ZMod.natCast_self _
        rw [this, zero_mul]
      | succ m ih =>
        have hm : m ≤ n + 1 := Nat.le_of_succ_le hk
        have hprev := ih hm
        have heq : n + 1 - m = (n + 1 - (m + 1)) + 1 := by omega
        have hprev' : p ^ ((n + 1 - (m + 1)) + 1) • v = 0 := by rwa [← heq]
        have hprev'' : p • (p ^ (n + 1 - (m + 1)) • v) = 0 := by
          rw [← mul_nsmul', ← pow_succ']
          exact hprev'
        exact hf_pn (p ^ (n + 1 - (m + 1)) • v) hprev'' (by rw [map_nsmul, hfv, smul_zero])
    simpa using hstep (n + 1) le_rfl
  let H₀ : AddSubgroup A := f.range
  have hW_le_H₀ : W ≤ H₀ := by
    intro a ha
    let w : W := ⟨a, ha⟩
    have hw_eq : Finsupp.linearCombination (ZMod p) b (b.repr w) = w :=
      b.linearCombination_repr w
    have ha_eq : a = ∑ j ∈ (b.repr w).support, (b.repr w j).val • (b j : A) := by
      have h1 := congrArg W.subtype hw_eq
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h1
      exact h1.symm
    refine ⟨∑ j ∈ (b.repr w).support,
      Finsupp.single j (((b.repr w j).val * p ^ n : ℕ) : ZMod (p ^ (n + 1))), ?_⟩
    rw [map_sum, ha_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf_single]
    have hlt : (b.repr w j).val * p ^ n < p ^ (n + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (pow_pos hp.pos n)
    rw [ZMod.val_natCast_of_lt hlt, mul_nsmul', hx j]
  let S_zorn : Set (Set A) :=
    { s | ∃ C : AddSubgroup A, (C : Set A) = s ∧ Disjoint C H₀ }
  have hzorn : ∃ s, Maximal (fun x => x ∈ S_zorn) s := by
    refine zorn_subset S_zorn fun c hcS hchain => ?_
    by_cases hne : c.Nonempty
    · let ub : AddSubgroup A :=
        { carrier := ⋃₀ c
          zero_mem' := by
            obtain ⟨s, hs⟩ := hne
            rcases hcS hs with ⟨C, rfl, _⟩
            exact Set.mem_sUnion.mpr ⟨C, hs, C.zero_mem⟩
          add_mem' := fun {x y} hx hy => by
            rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
            rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
            rcases hchain.total hs₁ hs₂ with h12 | h21
            · rcases hcS hs₂ with ⟨C₂, rfl, _⟩
              exact Set.mem_sUnion.mpr ⟨C₂, hs₂, C₂.add_mem (h12 hxs₁) hys₂⟩
            · rcases hcS hs₁ with ⟨C₁, rfl, _⟩
              exact Set.mem_sUnion.mpr ⟨C₁, hs₁, C₁.add_mem hxs₁ (h21 hys₂)⟩
          neg_mem' := fun {x} hx => by
            rcases Set.mem_sUnion.mp hx with ⟨s, hs, hxs⟩
            rcases hcS hs with ⟨C, rfl, _⟩
            exact Set.mem_sUnion.mpr ⟨C, hs, C.neg_mem hxs⟩ }
      refine ⟨ub, ⟨ub, rfl, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      rw [AddSubgroup.disjoint_def]
      intro a ha haH
      rcases Set.mem_sUnion.mp ha with ⟨s, hs, has⟩
      rcases hcS hs with ⟨C, rfl, hdisj⟩
      exact (AddSubgroup.disjoint_def.mp hdisj) has haH
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨(⊥ : AddSubgroup A), ⟨⊥, rfl, disjoint_bot_left⟩, fun _ h => False.elim h⟩
  rcases hzorn with ⟨s, ⟨C, rfl, hdisj⟩, hmax⟩
  have hC_pn : ∀ c : C, p ^ n • c = 0 := by
    intro c
    apply Subtype.ext
    change p ^ n • (c : A) = 0
    have h1 : p ^ n • (c : A) ∈ C := C.nsmul_mem c.2 (p ^ n)
    have h2 : p ^ n • (c : A) ∈ H₀ := hW_le_H₀ ⟨c, rfl⟩
    exact (AddSubgroup.disjoint_def.mp hdisj) h1 h2
  have hsup : H₀ ⊔ C = ⊤ := by
    by_contra hne
    have hex : ∃ a : A, a ∉ H₀ ⊔ C := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_top_iff]
      intro a _
      exact hall a
    have hex_p : ∃ a : A, a ∉ H₀ ⊔ C ∧ p • a ∈ H₀ ⊔ C := by
      obtain ⟨a₀, ha₀⟩ := hex
      have hterm : ∃ k : ℕ, p ^ k • a₀ ∈ H₀ ⊔ C :=
        ⟨n + 1, by rw [hA a₀]; exact AddSubgroup.zero_mem _⟩
      let k := Nat.find hterm
      have hk_mem : p ^ k • a₀ ∈ H₀ ⊔ C := Nat.find_spec hterm
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, pow_zero, one_smul] at hk_mem
        exact ha₀ hk_mem
      refine ⟨p ^ (k - 1) • a₀, Nat.find_min hterm (Nat.sub_lt hk_pos Nat.zero_lt_one), ?_⟩
      rw [← mul_nsmul', mul_comm, ← pow_succ, Nat.sub_add_cancel hk_pos]
      exact hk_mem
    rcases hex_p with ⟨a, ha_not, hpa⟩
    rcases AddSubgroup.mem_sup.mp hpa with ⟨h, hh, c, hc, hpa_eq⟩
    have hpn_h : p ^ n • h = 0 := by
      have h1 : p ^ n • (h + c) = 0 := by
        rw [hpa_eq, ← mul_nsmul', ← pow_succ]
        exact hA a
      have h2 : p ^ n • c = 0 := congrArg Subtype.val (hC_pn ⟨c, hc⟩)
      rw [smul_add, h2, add_zero] at h1
      exact h1
    rcases hh with ⟨v, rfl⟩
    have hv_pn : p ^ n • v = 0 := hf_inj (by rw [map_nsmul, hpn_h, map_zero])
    have hv_div : ∀ j : J, p ∣ (v j).val := by
      intro j
      have h0 : (p ^ n : ZMod (p ^ (n + 1))) * v j = 0 := by
        have := congrFun (congrArg DFunLike.coe hv_pn) j
        simpa [nsmul_eq_mul] using this
      have hdvd : p ^ (n + 1) ∣ p ^ n * (v j).val := by
        have hcast : ((p ^ n * (v j).val : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd' : p ^ n * p ∣ p ^ n * (v j).val := by
        rw [← pow_succ]
        exact hdvd
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos n)).mp hdvd'
    let v' : J →₀ ZMod (p ^ (n + 1)) :=
      Finsupp.onFinset v.support (fun j => (((v j).val / p : ℕ) : ZMod (p ^ (n + 1))))
        (fun j hj => by
          rw [Finsupp.mem_support_iff]
          intro h0
          apply hj
          rw [h0, ZMod.val_zero, Nat.zero_div, Nat.cast_zero])
    have hv_eq : p • v' = v := by
      ext j
      simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, v', Finsupp.onFinset_apply]
      rw [← Nat.cast_mul, mul_comm, Nat.div_mul_cancel (hv_div j), ZMod.natCast_zmod_val]
    set a' : A := a - f v'
    have ha'_not : a' ∉ H₀ ⊔ C := by
      intro hmem
      apply ha_not
      have : a = f v' + a' := by
        dsimp only [a']
        abel
      rw [this]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ⟨v', rfl⟩) hmem
    have hpa'_C : p • a' ∈ C := by
      have : p • a' = c := by
        dsimp only [a']
        rw [smul_sub, ← map_nsmul, hv_eq, ← hpa_eq, add_sub_cancel_left]
      rw [this]
      exact hc
    let C' : AddSubgroup A := C ⊔ AddSubgroup.zmultiples a'
    have hC_lt : (C : Set A) ⊂ (C' : Set A) := by
      refine Set.ssubset_iff_subset_ne.mpr
        ⟨SetLike.coe_subset_coe.mpr le_sup_left, fun heq => ha'_not ?_⟩
      have ha'_in : a' ∈ C' := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a')
      have ha'_C : a' ∈ C := by
        change a' ∈ (C : Set A)
        rw [heq]
        exact ha'_in
      exact AddSubgroup.mem_sup_right ha'_C
    have hnot_disj : ¬ Disjoint C' H₀ := by
      intro hd
      have hsub := hmax ⟨C', rfl, hd⟩ hC_lt.subset
      exact hC_lt.ne (Set.Subset.antisymm hC_lt.subset hsub)
    rw [AddSubgroup.disjoint_def] at hnot_disj
    push Not at hnot_disj
    rcases hnot_disj with ⟨z, hzC', hzH₀, hzne⟩
    rcases AddSubgroup.mem_sup.mp hzC' with ⟨c₀, hc₀, _, ⟨k, rfl⟩, rfl⟩
    have hndvd : ¬ (p : ℤ) ∣ k := by
      intro ⟨q, hq⟩
      have hkC : k • a' ∈ C := by
        rw [hq, mul_comm, mul_zsmul, natCast_zsmul]
        exact C.zsmul_mem hpa'_C q
      exact hzne ((AddSubgroup.disjoint_def.mp hdisj) (C.add_mem hc₀ hkC) hzH₀)
    have hcop : IsCoprime k (p : ℤ) := by
      have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hprime.coprime_iff_not_dvd.mpr hndvd).symm
    rcases hcop with ⟨r, s, hrs⟩
    apply ha'_not
    have ha'_expr : a' = r • (c₀ + k • a') - r • c₀ + s • (p • a') := by
      calc
        a' = (1 : ℤ) • a' := (one_zsmul a').symm
        _ = (r * k + s * (p : ℤ)) • a' := by rw [hrs]
        _ = r • (k • a') + s • ((p : ℤ) • a') := by rw [add_zsmul, mul_zsmul, mul_zsmul]
        _ = r • (c₀ + k • a') - r • c₀ + s • (p • a') := by
          rw [zsmul_add, natCast_zsmul]
          abel
    rw [ha'_expr]
    exact AddSubgroup.add_mem _
      (AddSubgroup.sub_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_left hzH₀) r)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right hc₀) r))
      (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right hpa'_C) s)
  let phi : (J →₀ ZMod (p ^ (n + 1))) × C →+ A :=
    { toFun := fun x => f x.1 + (x.2 : A)
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]; abel }
  have hphi_bij : Function.Bijective phi := by
    constructor
    · intro x y hxy
      have h1 : f (x.1 - y.1) = ((y.2 - x.2 : C) : A) := by
        change f (x.1 - y.1) = (y.2 : A) - (x.2 : A)
        rw [map_sub]
        have hxy' : f x.1 + (x.2 : A) = f y.1 + (y.2 : A) := hxy
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hxy', add_comm])
      have h1C : f (x.1 - y.1) ∈ C := by
        rw [h1]
        exact (y.2 - x.2).2
      have h0 : f (x.1 - y.1) = 0 :=
        (AddSubgroup.disjoint_def.mp hdisj) h1C ⟨x.1 - y.1, rfl⟩
      have hx1 : x.1 = y.1 := sub_eq_zero.mp (hf_inj h0)
      have hx2 : x.2 = y.2 := by
        apply Subtype.ext
        have : (y.2 : A) - (x.2 : A) = 0 := h1.symm.trans h0
        exact (sub_eq_zero.mp this).symm
      exact Prod.ext hx1 hx2
    · intro a
      have ha : a ∈ H₀ ⊔ C := hsup.symm ▸ trivial
      rcases AddSubgroup.mem_sup.mp ha with ⟨h, ⟨v, rfl⟩, c, hc, rfl⟩
      exact ⟨(v, ⟨c, hc⟩), rfl⟩
  exact ⟨J, C, hC_pn, ⟨(AddEquiv.ofBijective phi hphi_bij).symm⟩⟩

lemma bounded_pgroup_exists_hom_zmod {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) {A : Type u} [AddCommGroup A], (∀ a : A, p ^ n • a = 0) →
      ∀ a : A, a ≠ 0 → ∃ (k : ℕ) (φ : A →+ ZMod (p ^ k)), k ≤ n ∧ φ a ≠ 0
  | 0, A, _, hA, a, ha => by
    exfalso
    apply ha
    simpa using hA a
  | n + 1, A, _, hA, a, ha => by
    rcases bounded_pgroup_split hp n hA with ⟨J, C, hC, ⟨e⟩⟩
    by_cases h1 : (e a).1 ≠ 0
    · obtain ⟨j, hj⟩ : ∃ j : J, (e a).1 j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h1 (Finsupp.ext hall)
      let φ : A →+ ZMod (p ^ (n + 1)) :=
        ((Finsupp.applyAddHom j).comp (AddMonoidHom.fst _ _)).comp e.toAddMonoidHom
      exact ⟨n + 1, φ, le_rfl, hj⟩
    · push Not at h1
      have h2 : (e a).2 ≠ 0 := by
        intro hc0
        apply ha
        apply e.injective
        rw [map_zero]
        exact Prod.ext h1 hc0
      obtain ⟨k, ψ, hk, hψ⟩ := bounded_pgroup_exists_hom_zmod hp n hC (e a).2 h2
      exact ⟨k, (ψ.comp (AddMonoidHom.snd _ _)).comp e.toAddMonoidHom,
        Nat.le_succ_of_le hk, hψ⟩

lemma bounded_pgroup_exists_finite_retract {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) {A : Type u} [AddCommGroup A], (∀ a : A, p ^ n • a = 0) →
      ∀ S : Finset A, ∃ (H : Type u) (_ : AddCommGroup H) (_ : Fintype H)
        (π : A →+ H) (ι : H →+ A),
        (∀ h, π (ι h) = h) ∧ (∀ h : H, p ^ n • h = 0) ∧ (∀ s ∈ S, ι (π s) = s)
  | 0, A, _, hA, _ => by
    refine ⟨ULift.{u} PUnit, inferInstance, inferInstance, 0, 0, ?_, ?_, ?_⟩
    · intro h; rfl
    · intro h; rfl
    · intro s _
      change 0 = s
      simpa using (hA s).symm
  | n + 1, A, _, hA, S => by
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
    rcases bounded_pgroup_split hp n hA with ⟨J, C, hC, ⟨e⟩⟩
    classical
    let F : Finset J := S.biUnion fun s => (e s).1.support
    let H₁ : Type u := (j : F) → ZMod (p ^ (n + 1))
    let π₁ : (J →₀ ZMod (p ^ (n + 1))) →+ H₁ :=
      { toFun := fun v j => v j.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let ι₁ : H₁ →+ (J →₀ ZMod (p ^ (n + 1))) :=
      { toFun := fun h => ∑ j : F, Finsupp.single j.1 (h j)
        map_zero' := by
          refine Finset.sum_eq_zero fun j _ => ?_
          change Finsupp.single j.1 (0 : ZMod (p ^ (n + 1))) = 0
          exact Finsupp.single_zero j.1
        map_add' := fun h₁ h₂ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finsupp.single_add j.1 (h₁ j) (h₂ j) }
    have hπι₁ : ∀ h : H₁, π₁ (ι₁ h) = h := by
      intro h
      funext j
      change (∑ b : F, Finsupp.single b.1 (h b)) j.1 = h j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hne
        rw [Finsupp.single_apply, if_neg]
        intro heq
        exact hne (Subtype.ext heq)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    have hιπ₁ : ∀ s ∈ S, ι₁ (π₁ (e s).1) = (e s).1 := by
      intro s hs
      ext j
      change (∑ b : F, Finsupp.single b.1 ((e s).1 b.1)) j = (e s).1 j
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hj : j ∈ F
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [if_pos rfl]
        · intro b _ hne
          rw [if_neg]
          intro heq
          apply hne
          exact Subtype.ext heq
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · symm
          by_contra hnz
          exact hj (Finset.mem_biUnion.mpr ⟨s, hs, Finsupp.mem_support_iff.mpr hnz⟩)
        · intro b _
          rw [if_neg]
          intro heq
          exact hj (heq ▸ b.2)
    have hH₁_pow : ∀ h : H₁, p ^ (n + 1) • h = 0 := by
      intro h
      funext j
      change (p ^ (n + 1) : ℕ) • h j = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    obtain ⟨H₂, hG₂, hF₂, π₂, ι₂, hπι₂, hH₂_pow, hιπ₂⟩ :=
      bounded_pgroup_exists_finite_retract hp n hC (S.image fun s => (e s).2)
    let : AddCommGroup H₂ := hG₂
    let : Fintype H₂ := hF₂
    let π : A →+ H₁ × H₂ :=
      { toFun := fun a => (π₁ (e a).1, π₂ (e a).2)
        map_zero' := by simp
        map_add' := fun a b => by simp }
    let ι : H₁ × H₂ →+ A :=
      { toFun := fun h => e.symm (ι₁ h.1, ι₂ h.2)
        map_zero' := by simp
        map_add' := fun h₁ h₂ => by
          change e.symm (ι₁ (h₁.1 + h₂.1), ι₂ (h₁.2 + h₂.2)) =
            e.symm (ι₁ h₁.1, ι₂ h₁.2) + e.symm (ι₁ h₂.1, ι₂ h₂.2)
          rw [map_add, map_add, ← Prod.mk_add_mk, map_add] }
    refine ⟨H₁ × H₂, inferInstance, inferInstance, π, ι, ?_, ?_, ?_⟩
    · intro ⟨h₁, h₂⟩
      dsimp only [π, ι]
      simp [hπι₁, hπι₂]
    · intro ⟨h₁, h₂⟩
      apply Prod.ext
      · exact hH₁_pow h₁
      · change p ^ (n + 1) • h₂ = 0
        calc
          p ^ (n + 1) • h₂ = (p * p ^ n) • h₂ := by rw [pow_succ']
          _ = p • (p ^ n • h₂) := mul_nsmul' h₂ p (p ^ n)
          _ = p • 0 := by rw [hH₂_pow h₂]
          _ = 0 := smul_zero p
    · intro s hs
      change e.symm (ι₁ (π₁ (e s).1), ι₂ (π₂ (e s).2)) = s
      rw [hιπ₁ s hs, hιπ₂ (e s).2 (Finset.mem_image_of_mem _ hs)]
      exact e.symm_apply_apply s

lemma zmod_dim_subgroup_trivial {K : Type v} [Field K] {p : ℕ} (hp : p.Prime) [CharP K p]
    (n : ℕ) (a : ZMod (p ^ n))
    (ha : AddMonoidAlgebra.single a (1 : K) - 1 ∈ augIdeal K (ZMod (p ^ n)) ^ (p ^ n)) :
    a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  set R := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ (p ^ n)}
  let mkR : Polynomial K →ₐ[K] R := Ideal.Quotient.mkₐ K _
  have hXpow : (mkR Polynomial.X) ^ (p ^ n) = 0 := by
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have h1Xpow : (1 + mkR Polynomial.X) ^ (p ^ n) = 1 := by
    have hpoly_pow : ((1 + (Polynomial.X : Polynomial K)) ^ (p ^ n)) =
        1 + (Polynomial.X : Polynomial K) ^ (p ^ n) := by
      rw [add_pow_char_pow, one_pow]
    calc
      (1 + mkR Polynomial.X) ^ (p ^ n)
          = mkR ((1 + Polynomial.X) ^ (p ^ n)) := by rw [map_pow, map_add, map_one]
      _ = mkR (1 + Polynomial.X ^ (p ^ n)) := by rw [hpoly_pow]
      _ = 1 + (mkR Polynomial.X) ^ (p ^ n) := by rw [map_add, map_one, map_pow]
      _ = 1 := by rw [hXpow, add_zero]
  let f_mul : Multiplicative (ZMod (p ^ n)) →* R :=
    { toFun := fun g => (1 + mkR Polynomial.X) ^ (Multiplicative.toAdd g).val
      map_one' := by
        change (1 + mkR Polynomial.X) ^ (0 : ZMod (p ^ n)).val = 1
        rw [ZMod.val_zero, pow_zero]
      map_mul' := fun x y => by
        change (1 + mkR Polynomial.X) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          (1 + mkR Polynomial.X) ^ (Multiplicative.toAdd x).val *
            (1 + mkR Polynomial.X) ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        have hmod : ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % p ^ n +
            p ^ n * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / p ^ n) =
            (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val := Nat.mod_add_div _ _
        conv_rhs => rw [← hmod, pow_add, pow_mul, h1Xpow, one_pow, mul_one] }
  let φ : AddMonoidAlgebra K (ZMod (p ^ n)) →ₐ[K] R :=
    AddMonoidAlgebra.lift K R (ZMod (p ^ n)) f_mul
  have hφ_aug : ∀ x ∈ augIdeal K (ZMod (p ^ n)), φ x ∈ Ideal.span {mkR Polynomial.X} := by
    intro x hx
    rw [eq_sum_single_sub_one_of_mem_augIdeal hx, map_sum]
    refine Submodule.sum_mem _ fun g _ => ?_
    rw [map_smul]
    refine ideal_smul_mem _ ?_
    have hφg : φ (AddMonoidAlgebra.single g 1) = (1 + mkR Polynomial.X) ^ g.val := by
      simp [φ, f_mul, AddMonoidAlgebra.lift_single]
    rw [map_sub, map_one, hφg]
    have hsub_dvd : ∀ m : ℕ, (1 + mkR Polynomial.X) ^ m - 1 ∈ Ideal.span {mkR Polynomial.X} := by
      intro m
      induction m with
      | zero => rw [pow_zero, sub_self]; exact Submodule.zero_mem _
      | succ k ih =>
        have hEq : (1 + mkR Polynomial.X) ^ (k + 1) - 1 =
            ((1 + mkR Polynomial.X) ^ k - 1) * (1 + mkR Polynomial.X) + mkR Polynomial.X := by
          rw [pow_succ]; ring
        rw [hEq]
        exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ ih) (Ideal.subset_span rfl)
    exact hsub_dvd g.val
  have hφ_pow : φ (AddMonoidAlgebra.single a (1 : K) - 1) = 0 := by
    have hle : Ideal.map φ.toRingHom (augIdeal K (ZMod (p ^ n))) ≤
        Ideal.span {mkR Polynomial.X} := by
      rw [Ideal.map_le_iff_le_comap]
      exact hφ_aug
    have hmem : φ (AddMonoidAlgebra.single a (1 : K) - 1) ∈
        Ideal.span {mkR Polynomial.X} ^ (p ^ n) := by
      have hp' := pow_le_pow_left' hle (p ^ n)
      rw [← Ideal.map_pow] at hp'
      exact hp' (Ideal.mem_map_of_mem _ ha)
    rw [Ideal.span_singleton_pow, hXpow, Ideal.span_singleton_eq_bot.mpr rfl] at hmem
    exact hmem
  have hφa : φ (AddMonoidAlgebra.single a 1) = (1 + mkR Polynomial.X) ^ a.val := by
    simp [φ, f_mul, AddMonoidAlgebra.lift_single]
  rw [map_sub, map_one, hφa] at hφ_pow
  have hpoly : (1 + (Polynomial.X : Polynomial K)) ^ a.val - 1 ∈
      Ideal.span {(Polynomial.X : Polynomial K) ^ (p ^ n)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmk : mkR ((1 + Polynomial.X) ^ a.val - 1) = 0 := by
      rw [map_sub, map_pow, map_add, map_one]
      exact hφ_pow
    exact hmk
  rw [Ideal.mem_span_singleton] at hpoly
  rcases hpoly with ⟨q, hq⟩
  by_contra ha0
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha0 ((ZMod.val_eq_zero a).mp h)
  have hlt : a.val < p ^ n := ZMod.val_lt a
  have hcoeff_lhs : ((1 + (Polynomial.X : Polynomial K)) ^ a.val - 1).coeff a.val = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (Nat.ne_of_gt hpos), sub_zero]
    rw [add_comm, show (1 : Polynomial K) = Polynomial.C 1 from (map_one _).symm,
      Polynomial.coeff_X_add_C_pow, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one]
  have hcoeff_rhs : ((Polynomial.X : Polynomial K) ^ (p ^ n) * q).coeff a.val = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    exact if_neg (not_le.mpr hlt)
  have h10 : (1 : K) = 0 := by
    rw [← hcoeff_lhs, hq, hcoeff_rhs]
  exact one_ne_zero h10

lemma uncompleted_grouplike_eq_single {K : Type v} [Field K] {H : Type u} [AddCommGroup H]
    {a : AddMonoidAlgebra K H} (haug : augmentation K H a = 1)
    (hcom : groupComul K H a = a ⊗ₜ[K] a) :
    ∃ h : H, a = AddMonoidAlgebra.single h 1 := by
  classical
  let coord : H → H → (AddMonoidAlgebra K H ⊗[K] AddMonoidAlgebra K H) →ₗ[K] K := fun h₁ h₂ =>
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun y => x.coeff h₁ * y.coeff h₂
            map_add' := fun y₁ y₂ => by simp [AddMonoidAlgebra.coeff_add, mul_add]
            map_smul' := fun c y => by simp [AddMonoidAlgebra.coeff_smul, mul_left_comm] }
        map_add' := fun x₁ x₂ => by ext y; simp [AddMonoidAlgebra.coeff_add, add_mul]
        map_smul' := fun c x => by ext y; simp [AddMonoidAlgebra.coeff_smul, mul_assoc] }
  have hcoord_com : ∀ h₁ h₂ : H,
      coord h₁ h₂ (groupComul K H a) = if h₁ = h₂ then a.coeff h₁ else 0 := by
    intro h₁ h₂
    conv_lhs => rw [sum_single_coeff a]
    rw [map_sum, map_sum]
    have hterm : ∀ h : H,
        coord h₁ h₂ (groupComul K H (AddMonoidAlgebra.single h (a.coeff h))) =
        if h = h₁ ∧ h = h₂ then a.coeff h else 0 := by
      intro h
      rw [groupComul_single, map_smul]
      change a.coeff h *
          ((AddMonoidAlgebra.single h (1 : K)).coeff h₁ *
            (AddMonoidAlgebra.single h (1 : K)).coeff h₂) = _
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h1 : h = h₁ <;> by_cases h2 : h = h₂ <;> simp [h1, h2]
    simp_rw [hterm]
    by_cases heq : h₁ = h₂
    · subst heq
      by_cases hmem : h₁ ∈ a.coeff.support
      · rw [if_pos rfl, Finset.sum_eq_single h₁]
        · simp
        · intro h _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [if_pos rfl, Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hmem).symm
        · intro h hh
          have hne : h ≠ h₁ := fun he => hmem (he ▸ hh)
          simp [hne]
    · rw [if_neg heq, Finset.sum_eq_zero]
      intro h _
      rw [if_neg]
      intro ⟨h1, h2⟩
      exact heq (h1.symm.trans h2)
  have hmul : ∀ h₁ h₂ : H, a.coeff h₁ * a.coeff h₂ = if h₁ = h₂ then a.coeff h₁ else 0 := by
    intro h₁ h₂
    have := congrArg (coord h₁ h₂) hcom
    rw [hcoord_com] at this
    exact this.symm
  have hne : a.coeff.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [augmentation_eq_sum, hemp, Finset.sum_empty] at haug
    exact zero_ne_one haug
  obtain ⟨h₀, hh₀⟩ := hne
  have ha0 : a.coeff h₀ ≠ 0 := Finsupp.mem_support_iff.mp hh₀
  have hval : a.coeff h₀ = 1 := by
    have := hmul h₀ h₀
    rw [if_pos rfl] at this
    exact mul_left_cancel₀ ha0 (this.trans (mul_one _).symm)
  have hother : ∀ h : H, h ≠ h₀ → a.coeff h = 0 := by
    intro h hh
    have := hmul h₀ h
    rw [if_neg hh.symm, hval, one_mul] at this
    exact this
  refine ⟨h₀, ?_⟩
  apply AddMonoidAlgebra.ext
  ext h
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hh : h₀ = h
  · subst hh; simp [hval]
  · simp [hh, hother h (Ne.symm hh)]

lemma augIdeal_nilpotent_of_finite_pgroup {K : Type v} [Field K] {H : Type u} [AddCommGroup H]
    [Fintype H] {p n : ℕ} (hp : p.Prime) [CharP K p] (hH : ∀ h : H, p ^ n • h = 0) :
    ∃ M : ℕ, p ^ n ≤ M ∧ augIdeal K H ^ M = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AddMonoidAlgebra K H) p := charP_addMonoidAlgebra p
  have hgen_nil : ∀ h : H, (AddMonoidAlgebra.single h (1 : K) - 1) ^ (p ^ n) = 0 := by
    intro h
    rw [sub_pow_char_pow, one_pow]
    have hmul : ∀ m : ℕ, (AddMonoidAlgebra.single h (1 : K)) ^ m =
        AddMonoidAlgebra.single (m • h) (1 : K) := by
      intro m
      induction m with
      | zero => simp; rfl
      | succ k ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
    rw [hmul (p ^ n), hH h]
    exact sub_self 1
  have hfin_nil : ∀ s : Finset H, ∃ M : ℕ,
      (Ideal.span ((fun h => AddMonoidAlgebra.single h (1 : K) - 1) '' (s : Set H))) ^ M = ⊥ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_⟩
      simp
    | @insert h s _ ih =>
      rcases ih with ⟨M, hM⟩
      refine ⟨M + p ^ n, ?_⟩
      have hspan :
          Ideal.span ((fun x => AddMonoidAlgebra.single x (1 : K) - 1) ''
            ((insert h s : Finset H) : Set H)) =
          Ideal.span {AddMonoidAlgebra.single h (1 : K) - 1} ⊔
            Ideal.span ((fun x => AddMonoidAlgebra.single x (1 : K) - 1) '' (s : Set H)) := by
        rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, Ideal.span_union]
      rw [hspan, eq_bot_iff]
      refine (sup_pow_le_iSup_mul _ _ (M + p ^ n)).trans (iSup_le fun i => ?_)
      by_cases hi : p ^ n ≤ (i : ℕ)
      · have hzero : (Ideal.span {AddMonoidAlgebra.single h (1 : K) - 1}) ^ (i : ℕ) = ⊥ := by
          rw [Ideal.span_singleton_pow, eq_bot_iff]
          have : (AddMonoidAlgebra.single h (1 : K) - 1) ^ (i : ℕ) = 0 := by
            rw [← Nat.add_sub_of_le hi, pow_add, hgen_nil h, zero_mul]
          rw [this, Ideal.span_singleton_eq_bot.mpr rfl]
        rw [hzero, Ideal.bot_mul]
      · have h2 : M ≤ M + p ^ n - (i : ℕ) := by omega
        have hzero : (Ideal.span ((fun x => AddMonoidAlgebra.single x (1 : K) - 1) ''
            (s : Set H))) ^ (M + p ^ n - (i : ℕ)) = ⊥ := by
          rw [eq_bot_iff]
          exact (Ideal.pow_le_pow_right h2).trans hM.le
        rw [hzero, Ideal.mul_bot]
  obtain ⟨M, hM⟩ := hfin_nil Finset.univ
  have haug_le : augIdeal K H ≤
      Ideal.span ((fun h => AddMonoidAlgebra.single h (1 : K) - 1) ''
        ((Finset.univ : Finset H) : Set H)) := by
    intro a ha
    rw [eq_sum_single_sub_one_of_mem_augIdeal ha]
    refine Submodule.sum_mem _ fun h _ => ideal_smul_mem _ ?_
    exact Ideal.subset_span ⟨h, Finset.mem_univ h, rfl⟩
  refine ⟨max M (p ^ n), le_max_right _ _, ?_⟩
  rw [eq_bot_iff]
  exact ((Ideal.pow_le_pow_right (le_max_left M (p ^ n))).trans
    (pow_le_pow_left' haug_le M)).trans hM.le

lemma mapDomain_augIdeal_le {K : Type v} [Field K] {G₁ : Type u} {G₂ : Type w}
    [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂) :
    Ideal.map (AddMonoidAlgebra.mapDomainAlgHom K K f).toRingHom (augIdeal K G₁) ≤
      augIdeal K G₂ := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change (AddMonoidAlgebra.mapDomainAlgHom K K f) a ∈ augIdeal K G₂
  rw [eq_sum_single_sub_one_of_mem_augIdeal ha, map_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [map_smul, map_sub, map_one, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  exact ideal_smul_mem _ (single_one_sub_mem_augIdeal (f g))

lemma mapDomain_augIdeal_pow_mem {K : Type v} [Field K] {G₁ : Type u} {G₂ : Type w}
    [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂) {n : ℕ} {a : AddMonoidAlgebra K G₁}
    (ha : a ∈ augIdeal K G₁ ^ n) :
    AddMonoidAlgebra.mapDomainAlgHom K K f a ∈ augIdeal K G₂ ^ n := by
  have h := pow_le_pow_left' (mapDomain_augIdeal_le (K := K) f) n
  rw [← Ideal.map_pow] at h
  exact h (Ideal.mem_map_of_mem _ ha)

lemma single_sub_single_mem_augIdeal_pow {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) [CharP K p] (n : ℕ) {g₁ g₂ : G}
    (h : g₁ - g₂ ∈ pPowSubgroup p n G) :
    AddMonoidAlgebra.single g₁ (1 : K) - AddMonoidAlgebra.single g₂ (1 : K) ∈
      augIdeal K G ^ (p ^ n) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (AddMonoidAlgebra K G) p := charP_addMonoidAlgebra p
  rcases h with ⟨k, hk⟩
  have hk' : p ^ n • k = g₁ - g₂ := hk
  have hEq : AddMonoidAlgebra.single g₁ (1 : K) - AddMonoidAlgebra.single g₂ (1 : K) =
      AddMonoidAlgebra.single g₂ (1 : K) *
        (AddMonoidAlgebra.single k (1 : K) - 1) ^ (p ^ n) := by
    rw [sub_pow_char_pow, one_pow]
    have hmul : ∀ m : ℕ, (AddMonoidAlgebra.single k (1 : K)) ^ m =
        AddMonoidAlgebra.single (m • k) (1 : K) := by
      intro m
      induction m with
      | zero => simp; rfl
      | succ t ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
    rw [hmul (p ^ n), hk', mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one,
      add_sub_cancel]
  rw [hEq]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (single_one_sub_mem_augIdeal k) (p ^ n))

lemma ker_mapDomain_quot_le_augIdeal_pow {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) [CharP K p] (n : ℕ) {a : AddMonoidAlgebra K G}
    (ha : AddMonoidAlgebra.mapDomainAlgHom K K (QuotientAddGroup.mk' (pPowSubgroup p n G)) a = 0) :
    a ∈ augIdeal K G ^ (p ^ n) := by
  classical
  set q := QuotientAddGroup.mk' (pPowSubgroup p n G)
  let cls : Finset (G ⧸ pPowSubgroup p n G) := a.coeff.support.image q
  choose rep hrep using fun c : G ⧸ pPowSubgroup p n G => QuotientAddGroup.mk_surjective c
  have hzero_fiber : ∀ c : G ⧸ pPowSubgroup p n G,
      ∑ g ∈ a.coeff.support with q g = c, a.coeff g = 0 := by
    intro c
    have hcoeff : (AddMonoidAlgebra.mapDomainAlgHom K K q a).coeff c = 0 := by rw [ha]; rfl
    conv_lhs at hcoeff => rw [sum_single_coeff a]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
    simp_rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoeff
    rw [← Finset.sum_filter] at hcoeff
    exact hcoeff
  have hrew : a = ∑ c ∈ cls, ∑ g ∈ a.coeff.support with q g = c,
      a.coeff g • (AddMonoidAlgebra.single g (1 : K) -
        AddMonoidAlgebra.single (rep c) (1 : K)) := by
    have hsplit : ∑ c ∈ cls, ∑ g ∈ a.coeff.support with q g = c,
        AddMonoidAlgebra.single g (a.coeff g) = a := by
      rw [← Finset.sum_biUnion]
      · have heq : cls.biUnion (fun c => a.coeff.support.filter (fun g => q g = c)) =
            a.coeff.support := by
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_filter, cls, Finset.mem_image]
          constructor
          · rintro ⟨_, _, hg, _⟩; exact hg
          · intro hg; exact ⟨q g, ⟨g, hg, rfl⟩, hg, rfl⟩
        rw [heq]
        exact (sum_single_coeff a).symm
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun g hg₁ hg₂ =>
          hne ((Finset.mem_filter.mp hg₁).2.symm.trans (Finset.mem_filter.mp hg₂).2)
    conv_lhs => rw [← hsplit]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsub : ∑ g ∈ a.coeff.support with q g = c,
        a.coeff g • (AddMonoidAlgebra.single g (1 : K) - AddMonoidAlgebra.single (rep c) (1 : K)) =
        (∑ g ∈ a.coeff.support with q g = c, AddMonoidAlgebra.single g (a.coeff g)) -
          (∑ g ∈ a.coeff.support with q g = c, a.coeff g) •
            AddMonoidAlgebra.single (rep c) (1 : K) := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    symm
    rw [hsub, hzero_fiber c, zero_smul, sub_zero]
  rw [hrew]
  refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun g hg => ideal_smul_mem _ ?_
  have hqg : q g = q (rep c) := (Finset.mem_filter.mp hg).2.trans (hrep c).symm
  have hdiff : g - rep c ∈ pPowSubgroup p n G := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
    exact hqg
  exact single_sub_single_mem_augIdeal_pow hp n hdiff

lemma mapDomain_quot_mem_iff {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) [CharP K p] (n : ℕ) (a : AddMonoidAlgebra K G) :
    AddMonoidAlgebra.mapDomainAlgHom K K (QuotientAddGroup.mk' (pPowSubgroup p n G)) a ∈
      augIdeal K (G ⧸ pPowSubgroup p n G) ^ (p ^ n) ↔ a ∈ augIdeal K G ^ (p ^ n) := by
  set q := QuotientAddGroup.mk' (pPowSubgroup p n G)
  set φ := AddMonoidAlgebra.mapDomainAlgHom K K q
  constructor
  · intro h
    have hsurj : Function.Surjective φ := fun y => by
      choose rep hrep using QuotientAddGroup.mk_surjective (s := pPowSubgroup p n G)
      refine ⟨∑ c ∈ y.coeff.support, AddMonoidAlgebra.single (rep c) (y.coeff c), ?_⟩
      rw [map_sum]
      conv_rhs => rw [sum_single_coeff y]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      exact congrArg (fun z => AddMonoidAlgebra.single z (y.coeff c)) (hrep c)
    have hmap_aug : Ideal.map φ.toRingHom (augIdeal K G) =
        augIdeal K (G ⧸ pPowSubgroup p n G) := by
      apply le_antisymm (mapDomain_augIdeal_le q)
      intro y hy
      rw [eq_sum_single_sub_one_of_mem_augIdeal hy]
      refine Submodule.sum_mem _ fun c _ => ideal_smul_mem _ ?_
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
      have : AddMonoidAlgebra.single (q g) (1 : K) - 1 =
          φ (AddMonoidAlgebra.single g (1 : K) - 1) := by
        rw [map_sub, map_one, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomain_single]
      change AddMonoidAlgebra.single (q g) (1 : K) - 1 ∈ _
      rw [this]
      exact Ideal.mem_map_of_mem _ (single_one_sub_mem_augIdeal g)
    have hmap_pow : Ideal.map φ.toRingHom (augIdeal K G ^ (p ^ n)) =
        augIdeal K (G ⧸ pPowSubgroup p n G) ^ (p ^ n) := by
      rw [Ideal.map_pow, hmap_aug]
    rw [← hmap_pow] at h
    have hmem_image : ∀ z ∈ Ideal.map φ.toRingHom (augIdeal K G ^ (p ^ n)),
        ∃ b ∈ augIdeal K G ^ (p ^ n), φ b = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨b, hb, rfl⟩
        exact ⟨b, hb, rfl⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      | add x y _ _ hx hy =>
        rcases hx with ⟨b₁, hb₁, rfl⟩
        rcases hy with ⟨b₂, hb₂, rfl⟩
        exact ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, map_add _ _ _⟩
      | smul r x _ hx =>
        rcases hx with ⟨b, hb, rfl⟩
        obtain ⟨s, rfl⟩ := hsurj r
        exact ⟨s * b, Ideal.mul_mem_left _ _ hb, map_mul _ _ _⟩
    obtain ⟨b, hb, hfb⟩ := hmem_image _ h
    have hker : a - b ∈ augIdeal K G ^ (p ^ n) :=
      ker_mapDomain_quot_le_augIdeal_pow hp n (by rw [map_sub, hfb, sub_self])
    have : a = (a - b) + b := by abel
    rw [this]
    exact Submodule.add_mem _ hker hb
  · exact mapDomain_augIdeal_pow_mem q

lemma pQuotTransition_iter_eq {p : ℕ} {G : Type u} [AddCommGroup G]
    (x : ClassicalPCompletion p G) {m n : ℕ} (hmn : m ≤ n) {g : G}
    (hg : QuotientAddGroup.mk g = x.1 n) :
    QuotientAddGroup.mk g = x.1 m := by
  induction hmn with
  | refl => exact hg
  | @step k _ ih =>
    apply ih
    have := x.2 k
    rw [← hg] at this
    exact this

lemma charP_dim_subgroup {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) [CharP K p] (n : ℕ) (g : G)
    (hg : AddMonoidAlgebra.single g (1 : K) - 1 ∈ augIdeal K G ^ (p ^ n)) :
    (QuotientAddGroup.mk g : G ⧸ pPowSubgroup p n G) = 0 := by
  set A := G ⧸ pPowSubgroup p n G
  have hA_pow : ∀ a : A, p ^ n • a = 0 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩
  by_contra hne
  obtain ⟨k, ψ, hk, hψ⟩ := bounded_pgroup_exists_hom_zmod hp n hA_pow (QuotientAddGroup.mk g) hne
  let q := QuotientAddGroup.mk' (pPowSubgroup p n G)
  have hmem : AddMonoidAlgebra.single (ψ (q g)) (1 : K) - 1 ∈
      augIdeal K (ZMod (p ^ k)) ^ (p ^ k) := by
    have h1 := mapDomain_augIdeal_pow_mem (K := K) (ψ.comp q) hg
    rw [map_sub, map_one, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single] at h1
    exact Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.pos hk) h1
  exact hψ (zmod_dim_subgroup_trivial hp k (ψ (q g)) hmem)

lemma charP_grouplike_level_approx {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) [CharP K p] {u : AugCompletion K G} (hu : IsGrouplike u) (n : ℕ) :
    ∃ c : G ⧸ pPowSubgroup p n G, ∀ g : G, QuotientAddGroup.mk g = c →
      u.1 (p ^ n) = Ideal.Quotient.mk (augIdeal K G ^ (p ^ n))
        (AddMonoidAlgebra.single g (1 : K)) := by
  set A := G ⧸ pPowSubgroup p n G
  let q := QuotientAddGroup.mk' (pPowSubgroup p n G)
  have hA_pow : ∀ a : A, p ^ n • a = 0 := by
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 (p ^ n))
  let aA : AddMonoidAlgebra K A := AddMonoidAlgebra.mapDomainAlgHom K K q a
  obtain ⟨H, hGH, hFH, π, ι, hπι, hH_pow, hιπ⟩ :=
    bounded_pgroup_exists_finite_retract hp n hA_pow aA.coeff.support
  let : AddCommGroup H := hGH
  let : Fintype H := hFH
  obtain ⟨M, hpnM, hHM⟩ := augIdeal_nilpotent_of_finite_pgroup (K := K) hp hH_pow
  let ψ : AddMonoidAlgebra K G →ₐ[K] AddMonoidAlgebra K H :=
    AddMonoidAlgebra.mapDomainAlgHom K K (π.comp q)
  have hψ_van : ∀ x ∈ augIdeal K G ^ M, ψ x = 0 := by
    intro x hx
    have := mapDomain_augIdeal_pow_mem (K := K) (π.comp q) hx
    rw [hHM] at this
    exact this
  let ψ_bar : (AddMonoidAlgebra K G ⧸ augIdeal K G ^ M) →ₐ[K] AddMonoidAlgebra K H :=
    Ideal.Quotient.liftₐ (augIdeal K G ^ M) ψ hψ_van
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u.1 (2 * M))
  have hbM : Ideal.Quotient.mk (augIdeal K G ^ M) b = u.1 M :=
    quotTransition_mk_le M (2 * M) (by omega) b u hb
  have hb1 : Ideal.Quotient.mk (augIdeal K G ^ 1) b = u.1 1 :=
    quotTransition_mk_le 1 (2 * M)
      (Nat.le_trans (Nat.one_le_pow n p hp.pos) (Nat.le_trans hpnM (by omega))) b u hb
  have hbpn : Ideal.Quotient.mk (augIdeal K G ^ (p ^ n)) b = u.1 (p ^ n) :=
    quotTransition_mk_le (p ^ n) (2 * M) (Nat.le_trans hpnM (by omega)) b u hb
  let w : AddMonoidAlgebra K H := ψ b
  have hw_aug : augmentation K H w = 1 := by
    have hcomp_aug : (augmentation K H).comp ψ = augmentation K G := by
      apply addMonoidAlgebra_algHom_ext
      intro g
      simp only [AlgHom.comp_apply, ψ, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, augmentation_single]
    change ((augmentation K H).comp ψ) b = 1
    rw [hcomp_aug]
    exact hu.1 b hb1
  have hw_com : groupComul K H w = w ⊗ₜ[K] w := by
    have hcom_diag : (Algebra.TensorProduct.map ψ ψ).comp (groupComul K G) =
        (groupComul K H).comp ψ := by
      apply addMonoidAlgebra_algHom_ext
      intro g
      simp only [AlgHom.comp_apply, ψ, groupComul_single, one_smul,
        Algebra.TensorProduct.map_tmul, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
    have hmap_eq : (Algebra.TensorProduct.map ψ_bar ψ_bar).comp
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (augIdeal K G ^ M))
          (Ideal.Quotient.mkₐ K (augIdeal K G ^ M))) =
        Algebra.TensorProduct.map ψ ψ := by
      rw [← Algebra.TensorProduct.map_comp]
      rfl
    have hgl := hu.2 M b hb
    have hstep := congrArg (Algebra.TensorProduct.map ψ_bar ψ_bar) hgl
    have hlhs : Algebra.TensorProduct.map ψ_bar ψ_bar
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (augIdeal K G ^ M))
          (Ideal.Quotient.mkₐ K (augIdeal K G ^ M)) (groupComul K G b)) = groupComul K H w := by
      change ((Algebra.TensorProduct.map ψ_bar ψ_bar).comp
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (augIdeal K G ^ M))
          (Ideal.Quotient.mkₐ K (augIdeal K G ^ M)))) (groupComul K G b) = _
      rw [hmap_eq]
      change ((Algebra.TensorProduct.map ψ ψ).comp (groupComul K G)) b = _
      rw [hcom_diag]
      rfl
    have hrhs : Algebra.TensorProduct.map ψ_bar ψ_bar (u.1 M ⊗ₜ[K] u.1 M) = w ⊗ₜ[K] w := by
      rw [Algebra.TensorProduct.map_tmul, ← hbM]
      rfl
    exact hlhs.symm.trans (hstep.trans hrhs)
  obtain ⟨h, hh⟩ := uncompleted_grouplike_eq_single hw_aug hw_com
  refine ⟨ι h, fun g hg => ?_⟩
  have hab : a - b ∈ augIdeal K G ^ (p ^ n) := Ideal.Quotient.eq.mp (ha.trans hbpn.symm)
  have hπ_mem : AddMonoidAlgebra.mapDomainAlgHom K K π aA - AddMonoidAlgebra.single h 1 ∈
      augIdeal K H ^ (p ^ n) := by
    have h1 := mapDomain_augIdeal_pow_mem (K := K) (π.comp q) hab
    have h2 : AddMonoidAlgebra.mapDomainAlgHom K K (π.comp q) a =
        AddMonoidAlgebra.mapDomainAlgHom K K π aA := by
      dsimp only [aA]
      apply AddMonoidAlgebra.ext
      simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain]
      rw [AddMonoidHom.coe_comp, Finsupp.mapDomain_comp]
    rw [map_sub, h2] at h1
    change AddMonoidAlgebra.mapDomainAlgHom K K π aA - w ∈ augIdeal K H ^ (p ^ n) at h1
    rwa [hh] at h1
  have hι_mem : aA - AddMonoidAlgebra.single (ι h) 1 ∈ augIdeal K A ^ (p ^ n) := by
    have h1 := mapDomain_augIdeal_pow_mem (K := K) ι hπ_mem
    have hι_s : AddMonoidAlgebra.mapDomainAlgHom K K ι (AddMonoidAlgebra.single h (1 : K)) =
        AddMonoidAlgebra.single (ι h) (1 : K) := by
      rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rw [map_sub, hι_s] at h1
    have hιπ_aA : AddMonoidAlgebra.mapDomainAlgHom K K ι
        (AddMonoidAlgebra.mapDomainAlgHom K K π aA) = aA := by
      have haA_sum : aA = ∑ s ∈ aA.coeff.support, AddMonoidAlgebra.single s (aA.coeff s) :=
        sum_single_coeff aA
      conv_lhs => rw [haA_sum]
      rw [map_sum, map_sum]
      conv_rhs => rw [haA_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
        hιπ s hs]
    rwa [hιπ_aA] at h1
  have hq_mem : AddMonoidAlgebra.mapDomainAlgHom K K q
      (a - AddMonoidAlgebra.single g (1 : K)) ∈ augIdeal K A ^ (p ^ n) := by
    have hq_s : AddMonoidAlgebra.mapDomainAlgHom K K q (AddMonoidAlgebra.single g (1 : K)) =
        AddMonoidAlgebra.single (q g) (1 : K) := by
      rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rw [map_sub, hq_s]
    change aA - AddMonoidAlgebra.single (q g) 1 ∈ augIdeal K A ^ (p ^ n)
    have hqg : q g = ι h := hg
    rwa [hqg]
  have hG_mem : a - AddMonoidAlgebra.single g (1 : K) ∈ augIdeal K G ^ (p ^ n) :=
    (mapDomain_quot_mem_iff hp n _).mp hq_mem
  rw [← ha]
  exact Ideal.Quotient.eq.mpr hG_mem

lemma charP_grouplike_equiv {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) [CharP K p] :
    ∃ e : ClassicalPCompletion p G ≃ { u : AugCompletion K G // IsGrouplike u },
      (e 0).1 = 1 ∧
      (∀ x y, (e (x + y)).1 = (e x).1 * (e y).1) ∧
      (∀ g : G, (e (toClassicalPCompletion p G g)).1 = canonicalGrouplike K G g) := by
  have hle_pow : ∀ m : ℕ, m ≤ p ^ m := fun m =>
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hp.two_le m)
  let liftG : ClassicalPCompletion p G → ℕ → G := fun x m =>
    Classical.choose (QuotientAddGroup.mk_surjective (x.1 m))
  have hliftG : ∀ x m, QuotientAddGroup.mk (liftG x m) = x.1 m := fun x m =>
    Classical.choose_spec (QuotientAddGroup.mk_surjective (x.1 m))
  have hmk_indep : ∀ (x : ClassicalPCompletion p G) (m : ℕ) (g : G),
      QuotientAddGroup.mk g = x.1 m →
      Ideal.Quotient.mk (augIdeal K G ^ m) (AddMonoidAlgebra.single g (1 : K)) =
        Ideal.Quotient.mk (augIdeal K G ^ m) (AddMonoidAlgebra.single (liftG x m) (1 : K)) := by
    intro x m g hg
    rw [Ideal.Quotient.eq]
    have hdiff : g - liftG x m ∈ pPowSubgroup p m G := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero, hg, hliftG]
    exact Ideal.pow_le_pow_right (hle_pow m) (single_sub_single_mem_augIdeal_pow hp m hdiff)
  let Φ_raw : ClassicalPCompletion p G → AugCompletion K G := fun x =>
    ⟨fun m => Ideal.Quotient.mk (augIdeal K G ^ m) (AddMonoidAlgebra.single (liftG x m) (1 : K)),
      fun m => by
        change Ideal.Quotient.mk (augIdeal K G ^ m)
            (AddMonoidAlgebra.single (liftG x (m + 1)) (1 : K)) =
          Ideal.Quotient.mk (augIdeal K G ^ m) (AddMonoidAlgebra.single (liftG x m) (1 : K))
        exact hmk_indep x m (liftG x (m + 1))
          (pQuotTransition_iter_eq x (Nat.le_succ m) (hliftG x (m + 1)))⟩
  have hΦ_apply : ∀ (x : ClassicalPCompletion p G) (m : ℕ) (g : G),
      QuotientAddGroup.mk g = x.1 m →
      (Φ_raw x).1 m = Ideal.Quotient.mk (augIdeal K G ^ m) (AddMonoidAlgebra.single g (1 : K)) :=
    fun x m g hg => (hmk_indep x m g hg).symm
  have hΦ_gl : ∀ x : ClassicalPCompletion p G, IsGrouplike (Φ_raw x) := by
    intro x
    refine isGrouplike_of_exists ⟨AddMonoidAlgebra.single (liftG x 1) 1, rfl,
      augmentation_single _ 1⟩ fun n => ?_
    refine ⟨AddMonoidAlgebra.single (liftG x (2 * n)) 1, rfl, ?_⟩
    rw [groupComul_single, one_smul, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk]
    have hqn : QuotientAddGroup.mk (liftG x (2 * n)) = x.1 n :=
      pQuotTransition_iter_eq x (by omega) (hliftG x (2 * n))
    rw [hΦ_apply x n (liftG x (2 * n)) hqn]
  let Φ : ClassicalPCompletion p G → { u : AugCompletion K G // IsGrouplike u } :=
    fun x => ⟨Φ_raw x, hΦ_gl x⟩
  have hΦ_zero : (Φ 0).1 = 1 := by
    apply Subtype.ext; funext m
    rw [hΦ_apply 0 m 0 rfl]
    rfl
  have hΦ_add : ∀ x y : ClassicalPCompletion p G, (Φ (x + y)).1 = (Φ x).1 * (Φ y).1 := by
    intro x y
    apply Subtype.ext; funext m
    have hxy : QuotientAddGroup.mk (liftG x m + liftG y m) = (x + y).1 m := by
      change QuotientAddGroup.mk (liftG x m) + QuotientAddGroup.mk (liftG y m) = x.1 m + y.1 m
      rw [hliftG, hliftG]
    rw [hΦ_apply (x + y) m (liftG x m + liftG y m) hxy]
    change Ideal.Quotient.mk (augIdeal K G ^ m) _ =
      Ideal.Quotient.mk (augIdeal K G ^ m) _ * Ideal.Quotient.mk (augIdeal K G ^ m) _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hΦ_can : ∀ g : G, (Φ (toClassicalPCompletion p G g)).1 = canonicalGrouplike K G g := by
    intro g
    apply Subtype.ext; funext m
    exact hΦ_apply (toClassicalPCompletion p G g) m g rfl
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hraw : Φ_raw (x - y) = 1 := by
      have h1 : Φ_raw (x - y) * Φ_raw y = Φ_raw y := by
        rw [← hΦ_add (x - y) y, sub_add_cancel]
        exact congrArg Subtype.val hxy
      obtain ⟨v, _, hyv⟩ := exists_grouplike_inv (hΦ_gl y)
      calc
        Φ_raw (x - y) = Φ_raw (x - y) * (Φ_raw y * v) := by rw [hyv, mul_one]
        _ = (Φ_raw (x - y) * Φ_raw y) * v := (mul_assoc _ _ _).symm
        _ = Φ_raw y * v := by rw [h1]
        _ = 1 := hyv
    suffices x - y = 0 from sub_eq_zero.mp this
    apply Subtype.ext; funext n
    have hpn : (Φ_raw (x - y)).1 (p ^ n) = 1 := congrFun (congrArg Subtype.val hraw) (p ^ n)
    have hmem : AddMonoidAlgebra.single (liftG (x - y) (p ^ n)) (1 : K) - 1 ∈
        augIdeal K G ^ (p ^ n) := Ideal.Quotient.eq.mp hpn
    have hq0 : (QuotientAddGroup.mk (liftG (x - y) (p ^ n)) : G ⧸ pPowSubgroup p n G) = 0 :=
      charP_dim_subgroup hp n _ hmem
    have hqn : QuotientAddGroup.mk (liftG (x - y) (p ^ n)) = (x - y).1 n :=
      pQuotTransition_iter_eq (x - y) (hle_pow n) (hliftG (x - y) (p ^ n))
    exact hqn.symm.trans hq0
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨u, hu⟩
    choose c hc using fun n => charP_grouplike_level_approx hp hu n
    have hc_compat : ∀ n : ℕ, pQuotTransition p n G (c (n + 1)) = c n := by
      intro n
      obtain ⟨g₁, hg₁⟩ := QuotientAddGroup.mk_surjective (c (n + 1))
      obtain ⟨g₂, hg₂⟩ := QuotientAddGroup.mk_surjective (c n)
      have h1 := hc (n + 1) g₁ hg₁
      have h2 := hc n g₂ hg₂
      have h1_down : Ideal.Quotient.mk (augIdeal K G ^ (p ^ n))
          (AddMonoidAlgebra.single g₁ (1 : K)) = u.1 (p ^ n) :=
        quotTransition_mk_le (p ^ n) (p ^ (n + 1))
          (Nat.pow_le_pow_right hp.pos (Nat.le_succ n)) _ u h1.symm
      have hEq : Ideal.Quotient.mk (augIdeal K G ^ (p ^ n))
          (AddMonoidAlgebra.single g₁ (1 : K)) =
          Ideal.Quotient.mk (augIdeal K G ^ (p ^ n)) (AddMonoidAlgebra.single g₂ (1 : K)) :=
        h1_down.trans h2
      have hmem : AddMonoidAlgebra.single (g₁ - g₂) (1 : K) - 1 ∈ augIdeal K G ^ (p ^ n) := by
        have hsub : AddMonoidAlgebra.single g₁ (1 : K) - AddMonoidAlgebra.single g₂ (1 : K) ∈
            augIdeal K G ^ (p ^ n) := Ideal.Quotient.eq.mp hEq
        have hmul := Ideal.mul_mem_left (augIdeal K G ^ (p ^ n))
          (AddMonoidAlgebra.single (-g₂) (1 : K)) hsub
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          mul_one, neg_add_cancel, add_comm (-g₂) g₁] at hmul
        have h0 : AddMonoidAlgebra.single (0 : G) (1 : K) = 1 := rfl
        rw [h0, ← sub_eq_add_neg] at hmul
        exact hmul
      have hq0 := charP_dim_subgroup hp n (g₁ - g₂) hmem
      rw [QuotientAddGroup.mk_sub, sub_eq_zero] at hq0
      rw [← hg₁, ← hg₂]
      exact hq0
    let x : ClassicalPCompletion p G := ⟨c, hc_compat⟩
    refine ⟨x, Subtype.ext (Subtype.ext (funext fun m => ?_))⟩
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (c m)
    have hpm := hc m g hg
    have hdown : Ideal.Quotient.mk (augIdeal K G ^ m)
        (AddMonoidAlgebra.single g (1 : K)) = u.1 m :=
      quotTransition_mk_le m (p ^ m) (hle_pow m) _ u hpm.symm
    exact (hΦ_apply x m g hg).trans hdown
  exact ⟨Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, hΦ_zero, hΦ_add, hΦ_can⟩

end CharP

/-! ## Section 4: Characteristic `0` (Truncated `exp`/`log` and primitive elements) -/

section CharZero

noncomputable def expPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range n, Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k

noncomputable def logPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Ico 1 n, Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.X ^ k

lemma coeff_expPoly (n k : ℕ) :
    (expPoly n).coeff k = if k < n then (k.factorial : ℚ)⁻¹ else 0 := by
  dsimp only [expPoly]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
  · rw [if_neg hk, Finset.sum_eq_zero]
    intro b hb
    rw [if_neg]
    intro heq
    exact hk (heq ▸ Finset.mem_range.mp hb)

lemma coeff_logPoly (n k : ℕ) :
    (logPoly n).coeff k = if 1 ≤ k ∧ k < n then (-1 : ℚ) ^ (k - 1) / (k : ℚ) else 0 := by
  dsimp only [logPoly]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : 1 ≤ k ∧ k < n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_Ico.mpr hk))
  · rw [if_neg hk, Finset.sum_eq_zero]
    intro b hb
    rw [if_neg]
    intro heq
    exact hk (heq ▸ Finset.mem_Ico.mp hb)

lemma poly_coeff_mul_eq_of_eq_lt {n : ℕ} {f₁ f₂ g₁ g₂ : Polynomial ℚ}
    (hf : ∀ k < n, f₁.coeff k = f₂.coeff k) (hg : ∀ k < n, g₁.coeff k = g₂.coeff k) :
    ∀ k < n, (f₁ * g₁).coeff k = (f₂ * g₂).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 : x.1 < n := by omega
  have hx2 : x.2 < n := by omega
  rw [hf x.1 hx1, hg x.2 hx2]

lemma poly_coeff_pow_eq_zero_of_coeff_zero {g : Polynomial ℚ} (hg0 : g.coeff 0 = 0) :
    ∀ (m k : ℕ), k < m → (g ^ m).coeff k = 0
  | 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, k, hk => by
    rw [pow_succ', Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 = 0
    · rw [hx1, hg0, zero_mul]
    · have hx2 : x.2 < m := by omega
      rw [poly_coeff_pow_eq_zero_of_coeff_zero hg0 m x.2 hx2, mul_zero]

lemma poly_coeff_comp_eq_of_eq_lt {n : ℕ} {f₁ f₂ g : Polynomial ℚ}
    (hg0 : g.coeff 0 = 0) (hf : ∀ k < n, f₁.coeff k = f₂.coeff k) :
    ∀ k < n, (f₁.comp g).coeff k = (f₂.comp g).coeff k := by
  intro k hk
  have hcomp : ∀ f : Polynomial ℚ,
      (f.comp g).coeff k = ∑ i ∈ Finset.range (k + 1), f.coeff i * (g ^ i).coeff k := by
    intro f
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hsub : ∀ i, i ∉ Finset.range (k + 1) → f.coeff i * (g ^ i).coeff k = 0 := by
      intro i hi
      rw [Finset.mem_range, not_lt] at hi
      rw [poly_coeff_pow_eq_zero_of_coeff_zero hg0 i k hi, mul_zero]
    have h1 : ∑ i ∈ f.support, (Polynomial.C (f.coeff i) * g ^ i).coeff k =
        ∑ i ∈ f.support ∩ Finset.range (k + 1), f.coeff i * (g ^ i).coeff k := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      · refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul]
      · intro i hi hnot
        rw [Polynomial.coeff_C_mul]
        exact hsub i (fun hr => hnot (Finset.mem_inter.mpr ⟨hi, hr⟩))
    rw [h1]
    refine Finset.sum_subset Finset.inter_subset_right fun i hi hnot => ?_
    have hi0 : f.coeff i = 0 := by
      by_contra hnz
      exact hnot (Finset.mem_inter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, hi⟩)
    rw [hi0, zero_mul]
  rw [hcomp f₁, hcomp f₂]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hf i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)]

lemma poly_coeff_eq_of_derivative_eq {n : ℕ} {f g : Polynomial ℚ}
    (h0 : f.coeff 0 = g.coeff 0)
    (hd : ∀ k < n - 1, (Polynomial.derivative f).coeff k = (Polynomial.derivative g).coeff k) :
    ∀ k < n, f.coeff k = g.coeff k := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ m =>
    have hm : m < n - 1 := by omega
    have h := hd m hm
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at h
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hne h

lemma coeff_derivative_expPoly (n k : ℕ) (hk : k < n - 1) :
    (Polynomial.derivative (expPoly n)).coeff k = (expPoly n).coeff k := by
  rw [Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly,
    if_pos (by omega), if_pos (by omega), Nat.factorial_succ]
  push_cast
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [h1]

lemma coeff_one_add_X_mul_derivative_logPoly (n k : ℕ) (hk : k < n - 1) :
    ((1 + Polynomial.X) * Polynomial.derivative (logPoly n)).coeff k =
      (1 : Polynomial ℚ).coeff k := by
  have hd : ∀ j < n - 1, (Polynomial.derivative (logPoly n)).coeff j = (-1 : ℚ) ^ j := by
    intro j hj
    rw [Polynomial.coeff_derivative, coeff_logPoly, if_pos ⟨Nat.succ_pos j, by omega⟩]
    simp only [Nat.add_sub_cancel]
    have h1 : ((j : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [h1]
  rw [add_mul, one_mul, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, hd 0 hk, pow_zero, Polynomial.coeff_one_zero, add_zero]
  | succ m =>
    rw [Polynomial.coeff_X_mul, hd (m + 1) hk, hd m (by omega), Polynomial.coeff_one,
      if_neg (Nat.succ_ne_zero m), pow_succ]
    ring

lemma coeff_logPoly_comp_expPoly (n : ℕ) :
    ∀ k < n, ((logPoly n).comp (expPoly n - 1)).coeff k =
      (Polynomial.X : Polynomial ℚ).coeff k := by
  cases n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
  | succ m =>
    have hg0 : (expPoly (m + 1) - 1).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, coeff_expPoly, if_pos (Nat.succ_pos m), Polynomial.coeff_one_zero]
      simp
    have hH0 : ((logPoly (m + 1)).comp (expPoly (m + 1) - 1)).coeff 0 =
        (Polynomial.X : Polynomial ℚ).coeff 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        ← Polynomial.coeff_zero_eq_eval_zero, hg0, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_logPoly, if_neg (by omega), Polynomial.coeff_X_zero]
    apply poly_coeff_eq_of_derivative_eq hH0
    have hmul : ∀ k < m,
        (expPoly (m + 1) *
          (Polynomial.derivative ((logPoly (m + 1)).comp (expPoly (m + 1) - 1)) - 1)).coeff k =
        0 := by
      intro k hk
      rw [mul_sub, mul_one, Polynomial.coeff_sub, sub_eq_zero, Polynomial.derivative_comp,
        Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
      have hassoc : expPoly (m + 1) *
          (Polynomial.derivative (expPoly (m + 1)) *
            (Polynomial.derivative (logPoly (m + 1))).comp (expPoly (m + 1) - 1)) =
          (((1 + Polynomial.X) * Polynomial.derivative (logPoly (m + 1))).comp
            (expPoly (m + 1) - 1)) * Polynomial.derivative (expPoly (m + 1)) := by
        rw [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
        ring
      rw [hassoc]
      have h1 : ∀ j < m,
          (((1 + Polynomial.X) * Polynomial.derivative (logPoly (m + 1))).comp
            (expPoly (m + 1) - 1)).coeff j = (1 : Polynomial ℚ).coeff j := by
        intro j hj
        rw [poly_coeff_comp_eq_of_eq_lt hg0 (coeff_one_add_X_mul_derivative_logPoly (m + 1)) j hj,
          Polynomial.one_comp]
      have h2 : ∀ j < m,
          (Polynomial.derivative (expPoly (m + 1))).coeff j = (expPoly (m + 1)).coeff j :=
        coeff_derivative_expPoly (m + 1)
      rw [poly_coeff_mul_eq_of_eq_lt h1 h2 k hk, one_mul]
    have hzero : ∀ k < m,
        (Polynomial.derivative ((logPoly (m + 1)).comp (expPoly (m + 1) - 1)) - 1).coeff k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have h := hmul k hk
        rw [Polynomial.coeff_mul] at h
        have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
            (expPoly (m + 1)).coeff x.1 *
              (Polynomial.derivative ((logPoly (m + 1)).comp (expPoly (m + 1) - 1)) - 1).coeff x.2 =
            (expPoly (m + 1)).coeff 0 *
              (Polynomial.derivative
                ((logPoly (m + 1)).comp (expPoly (m + 1) - 1)) - 1).coeff k := by
          rw [Finset.sum_eq_single (0, k)]
          · intro x hx hne
            have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            have hx2 : x.2 < k := by
              by_contra hge
              have hx2k : x.2 = k := by omega
              have hx10 : x.1 = 0 := by omega
              exact hne (Prod.ext hx10 hx2k)
            rw [ih x.2 hx2 (lt_trans hx2 hk), mul_zero]
          · intro hnot
            exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k)))
        rw [hsplit, coeff_expPoly, if_pos (Nat.succ_pos m), Nat.factorial_zero, Nat.cast_one,
          inv_one, one_mul] at h
        exact h
    intro k hk
    have h := hzero k (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    rw [Polynomial.derivative_X]
    exact h

lemma coeff_expPoly_comp_logPoly (n : ℕ) :
    ∀ k < n, ((expPoly n).comp (logPoly n)).coeff k =
      (1 + Polynomial.X : Polynomial ℚ).coeff k := by
  cases n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
  | succ m =>
    set H := (expPoly (m + 1)).comp (logPoly (m + 1))
    have hg0 : (logPoly (m + 1)).coeff 0 = 0 := by rw [coeff_logPoly, if_neg (by omega)]
    have hH0 : H.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        ← Polynomial.coeff_zero_eq_eval_zero, hg0, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_expPoly, if_pos (Nat.succ_pos m)]
      simp
    have hode : ∀ k < m, ((1 + Polynomial.X) * Polynomial.derivative H).coeff k = H.coeff k := by
      intro k hk
      rw [Polynomial.derivative_comp]
      have hassoc : (1 + Polynomial.X) *
          (Polynomial.derivative (logPoly (m + 1)) *
            (Polynomial.derivative (expPoly (m + 1))).comp (logPoly (m + 1))) =
          ((Polynomial.derivative (expPoly (m + 1))).comp (logPoly (m + 1))) *
            ((1 + Polynomial.X) * Polynomial.derivative (logPoly (m + 1))) := by ring
      rw [hassoc]
      have h1 : ∀ j < m,
          ((Polynomial.derivative (expPoly (m + 1))).comp (logPoly (m + 1))).coeff j =
          H.coeff j :=
        poly_coeff_comp_eq_of_eq_lt hg0 (coeff_derivative_expPoly (m + 1))
      have h2 := coeff_one_add_X_mul_derivative_logPoly (m + 1)
      rw [poly_coeff_mul_eq_of_eq_lt h1 h2 k hk, mul_one]
    have hcoeff : ∀ k < m + 1, H.coeff k = (1 + Polynomial.X : Polynomial ℚ).coeff k := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hH0, Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, add_zero]
      | succ r ih =>
        intro hr
        have h := hode r (by omega)
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h
        cases r with
        | zero =>
          simp only [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, mul_one] at h
          rw [h, hH0, Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega),
            Polynomial.coeff_X, if_pos rfl, zero_add]
        | succ t =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h
          have hih := ih (by omega)
          cases t with
          | zero =>
            rw [hih, Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega),
              Polynomial.coeff_X, if_pos rfl, zero_add] at h
            simp only [Nat.cast_one, Nat.cast_zero, zero_add, mul_one] at h
            have hH2 : H.coeff 2 = 0 := by linarith
            rw [hH2, Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega),
              Polynomial.coeff_X, if_neg (by omega), add_zero]
          | succ s =>
            have h0 : H.coeff (s + 2) = 0 := by
              rw [hih, Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega),
                Polynomial.coeff_X, if_neg (by omega), add_zero]
            rw [h0, zero_mul, add_zero] at h
            have hne : ((s : ℚ) + 2 + 1) ≠ 0 := by positivity
            have hnext : H.coeff (s + 3) = 0 := by
              have : H.coeff (s + 3) * ((s : ℚ) + 2 + 1) = 0 := by
                simpa [Nat.cast_add, add_assoc] using h
              exact (mul_eq_zero.mp this).resolve_right hne
            rw [hnext, Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega),
              Polynomial.coeff_X, if_neg (by omega), add_zero]
    exact hcoeff

lemma aeval_eq_of_coeff_eq_lt {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {f g : Polynomial ℚ} (h : ∀ k < n, f.coeff k = g.coeff k) {x : R} (hx : x ^ n = 0) :
    Polynomial.aeval x f = Polynomial.aeval x g := by
  have hsum : ∀ p : Polynomial ℚ,
      Polynomial.aeval x p = ∑ k ∈ Finset.range n, (p.coeff k) • x ^ k := by
    intro p
    rw [Polynomial.aeval_eq_sum_range' (n := max p.natDegree n + 1) (by omega)]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : n ≤ max p.natDegree n + 1)) ?_
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [← Nat.add_sub_of_le hk, pow_add, hx, zero_mul, smul_zero]
  rw [hsum f, hsum g]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

lemma expTrunc_add {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {J : Ideal R}
    (hJ : J ^ n = ⊥) {x y : R} (hx : x ∈ J) (hy : y ∈ J) :
    Polynomial.aeval (x + y) (expPoly n) =
      Polynomial.aeval x (expPoly n) * Polynomial.aeval y (expPoly n) := by
  have hpow0 : ∀ {a : R} {k : ℕ}, a ∈ J ^ k → n ≤ k → a = 0 := by
    intro a k ha hk
    have : a ∈ (⊥ : Ideal R) := hJ ▸ Ideal.pow_le_pow_right hk ha
    exact this
  have hmul_zero : ∀ i j : ℕ, n ≤ i + j → x ^ i * y ^ j = 0 := fun i j hij =>
    hpow0 (by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx i) (Ideal.pow_mem_pow hy j)) hij
  have heval : ∀ z : R, Polynomial.aeval z (expPoly n) =
      ∑ k ∈ Finset.range n, ((k.factorial : ℚ)⁻¹) • z ^ k := fun z => by
    dsimp only [expPoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  rw [heval (x + y), heval x, heval y, Finset.sum_mul_sum]
  have hlhs : ∑ k ∈ Finset.range n, ((k.factorial : ℚ)⁻¹) • (x + y) ^ k =
      ∑ k ∈ Finset.range n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (((ij.1.factorial : ℚ)⁻¹) • x ^ ij.1) * (((ij.2.factorial : ℚ)⁻¹) • y ^ ij.2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (((i.factorial : ℚ)⁻¹) • x ^ i) * (((j.factorial : ℚ)⁻¹) • y ^ j))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
        (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h3 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hcoef : (k.factorial : ℚ)⁻¹ * (k.choose i : ℚ) =
        (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
      field_simp [h1, h2, h3]
      linarith [hch]
    calc
      (k.factorial : ℚ)⁻¹ • (x ^ i * y ^ (k - i) * (k.choose i : R))
          = (k.factorial : ℚ)⁻¹ • ((k.choose i : ℚ) • (x ^ i * y ^ (k - i))) := by
            congr 1
            rw [mul_comm, Algebra.smul_def, map_natCast]
      _ = ((k.factorial : ℚ)⁻¹ * (k.choose i : ℚ)) • (x ^ i * y ^ (k - i)) := smul_smul _ _ _
      _ = ((i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹) • (x ^ i * y ^ (k - i)) := by
            rw [hcoef]
      _ = ((i.factorial : ℚ)⁻¹ • x ^ i) * (((k - i).factorial : ℚ)⁻¹ • y ^ (k - i)) := by
            rw [smul_mul_smul_comm]
  rw [hlhs]
  have hbij : ∑ k ∈ Finset.range n, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (((ij.1.factorial : ℚ)⁻¹) • x ^ ij.1) * (((ij.2.factorial : ℚ)⁻¹) • y ^ ij.2) =
      ∑ ij ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ij => ij.1 + ij.2 < n),
        (((ij.1.factorial : ℚ)⁻¹) • x ^ ij.1) * (((ij.2.factorial : ℚ)⁻¹) • y ^ ij.2) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨k, hk, hsum⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨⟨_, _⟩, hlt⟩; exact ⟨i + j, hlt, rfl⟩
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun ij h1 h2 =>
        hab ((Finset.HasAntidiagonal.mem_antidiagonal.mp h1).symm.trans
          (Finset.HasAntidiagonal.mem_antidiagonal.mp h2))
  rw [hbij]
  trans (∑ ij ∈ Finset.range n ×ˢ Finset.range n,
      (((ij.1.factorial : ℚ)⁻¹) • x ^ ij.1) * (((ij.2.factorial : ℚ)⁻¹) • y ^ ij.2))
  · refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot => ?_
    have hge : n ≤ ij.1 + ij.2 := by
      by_contra hlt
      exact hnot (Finset.mem_filter.mpr ⟨hij, not_le.mp hlt⟩)
    rw [smul_mul_smul_comm, hmul_zero ij.1 ij.2 hge, smul_zero]
  · exact Finset.sum_product' (Finset.range n) (Finset.range n)
      (fun i j => (((i.factorial : ℚ)⁻¹) • x ^ i) * (((j.factorial : ℚ)⁻¹) • y ^ j))

lemma logTrunc_expTrunc {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {x : R}
    (hx : x ^ n = 0) :
    Polynomial.aeval (Polynomial.aeval x (expPoly n) - 1) (logPoly n) = x := by
  have hcomp : Polynomial.aeval (Polynomial.aeval x (expPoly n) - 1) (logPoly n) =
      Polynomial.aeval x ((logPoly n).comp (expPoly n - 1)) := by
    rw [Polynomial.aeval_comp, map_sub, map_one]
  rw [hcomp, aeval_eq_of_coeff_eq_lt (coeff_logPoly_comp_expPoly n) hx, Polynomial.aeval_X]

lemma expTrunc_logTrunc {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {x : R}
    (hx : x ^ n = 0) :
    Polynomial.aeval (Polynomial.aeval x (logPoly n)) (expPoly n) = 1 + x := by
  have hcomp : Polynomial.aeval (Polynomial.aeval x (logPoly n)) (expPoly n) =
      Polynomial.aeval x ((expPoly n).comp (logPoly n)) := by
    rw [Polynomial.aeval_comp]
  rw [hcomp, aeval_eq_of_coeff_eq_lt (coeff_expPoly_comp_logPoly n) hx, map_add, map_one,
    Polynomial.aeval_X]

lemma logTrunc_mem_ideal {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) {J : Ideal R} {x : R}
    (hx : x ∈ J) : Polynomial.aeval x (logPoly n) ∈ J := by
  dsimp only [logPoly]
  rw [map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hpow : x ^ k ∈ J := by
    have h1 : x ^ k ∈ J ^ 1 := Ideal.pow_le_pow_right hk1 (Ideal.pow_mem_pow hx k)
    rwa [pow_one] at h1
  exact Ideal.mul_mem_left _ _ hpow

lemma logTrunc_mul {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {J : Ideal R}
    (hJ : J ^ n = ⊥) {x y : R} (hx : x ∈ J) (hy : y ∈ J) :
    Polynomial.aeval (x + y + x * y) (logPoly n) =
      Polynomial.aeval x (logPoly n) + Polynomial.aeval y (logPoly n) := by
  have hx0 : x ^ n = 0 := by
    rw [← Ideal.mem_bot, ← hJ]; exact Ideal.pow_mem_pow hx n
  have hy0 : y ^ n = 0 := by
    rw [← Ideal.mem_bot, ← hJ]; exact Ideal.pow_mem_pow hy n
  have hlx : Polynomial.aeval x (logPoly n) ∈ J := logTrunc_mem_ideal n hx
  have hly : Polynomial.aeval y (logPoly n) ∈ J := logTrunc_mem_ideal n hy
  have hlxy0 : (Polynomial.aeval x (logPoly n) + Polynomial.aeval y (logPoly n)) ^ n = 0 := by
    rw [← Ideal.mem_bot, ← hJ]; exact Ideal.pow_mem_pow (Submodule.add_mem _ hlx hly) n
  have hexp : Polynomial.aeval (Polynomial.aeval x (logPoly n) + Polynomial.aeval y (logPoly n))
      (expPoly n) - 1 = x + y + x * y := by
    rw [expTrunc_add hJ hlx hly, expTrunc_logTrunc hx0, expTrunc_logTrunc hy0]
    ring
  rw [← hexp, logTrunc_expTrunc hlxy0]

def IsPrimitive {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    (x : AugCompletion K G) : Prop :=
  (∀ a : AddMonoidAlgebra K G,
    Ideal.Quotient.mk (augIdeal K G ^ 1) a = x.1 1 → augmentation K G a = 0) ∧
  ∀ (n : ℕ) (a : AddMonoidAlgebra K G),
    Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) a = x.1 (2 * n) →
    Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      (groupComul K G a) = x.1 n ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x.1 n

lemma isPrimitive_of_exists {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {x : AugCompletion K G}
    (h1 : ∃ a : AddMonoidAlgebra K G,
      Ideal.Quotient.mk (augIdeal K G ^ 1) a = x.1 1 ∧ augmentation K G a = 0)
    (h2 : ∀ n : ℕ, ∃ a : AddMonoidAlgebra K G,
      Ideal.Quotient.mk (augIdeal K G ^ (2 * n)) a = x.1 (2 * n) ∧
      Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
        (groupComul K G a) = x.1 n ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x.1 n) :
    IsPrimitive x := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases h1 with ⟨b, hb, haug⟩
    have hmem : a - b ∈ augIdeal K G ^ 1 := Ideal.Quotient.eq.mp (ha.trans hb.symm)
    rw [pow_one] at hmem
    have hsub : augmentation K G (a - b) = 0 := hmem
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.trans haug
  · intro n a ha
    rcases h2 n with ⟨b, hb, hcom⟩
    exact (map_mk_groupComul_congr (ha.trans hb.symm)).trans hcom

lemma isPrimitive_zero {K : Type v} [Field K] {G : Type u} [AddCommGroup G] :
    IsPrimitive (0 : AugCompletion K G) := by
  refine isPrimitive_of_exists ⟨0, rfl, map_zero _⟩ fun n => ⟨0, rfl, ?_⟩
  rw [map_zero, map_zero]
  change 0 = (0 : _) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (0 : _)
  simp

lemma isPrimitive_add {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {x y : AugCompletion K G} (hx : IsPrimitive x) (hy : IsPrimitive y) :
    IsPrimitive (x + y) := by
  refine isPrimitive_of_exists ?_ ?_
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 1)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 1)
    refine ⟨a + b, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (a + b) = x.1 1 + y.1 1
      rw [map_add, ha, hb]
    · rw [map_add, hx.1 a ha, hy.1 b hb, add_zero]
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (2 * n))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 (2 * n))
    refine ⟨a + b, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (a + b) = x.1 (2 * n) + y.1 (2 * n)
      rw [map_add, ha, hb]
    · rw [map_add, map_add, hx.2 n a ha, hy.2 n b hb]
      change _ = (x.1 n + y.1 n) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (x.1 n + y.1 n)
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel

lemma isPrimitive_sub {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {x y : AugCompletion K G} (hx : IsPrimitive x) (hy : IsPrimitive y) :
    IsPrimitive (x - y) := by
  refine isPrimitive_of_exists ?_ ?_
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 1)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 1)
    refine ⟨a - b, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (a - b) = x.1 1 - y.1 1
      rw [map_sub, ha, hb]
    · rw [map_sub, hx.1 a ha, hy.1 b hb, sub_zero]
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (2 * n))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 (2 * n))
    refine ⟨a - b, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (a - b) = x.1 (2 * n) - y.1 (2 * n)
      rw [map_sub, ha, hb]
    · rw [map_sub, map_sub, hx.2 n a ha, hy.2 n b hb]
      change _ = (x.1 n - y.1 n) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (x.1 n - y.1 n)
      rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

lemma isPrimitive_smul {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    (c : K) {x : AugCompletion K G} (hx : IsPrimitive x) :
    IsPrimitive (c • x) := by
  refine isPrimitive_of_exists ?_ ?_
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 1)
    refine ⟨c • a, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (c • a) = c • x.1 1
      rw [← Ideal.Quotient.mkₐ_eq_mk K, map_smul, Ideal.Quotient.mkₐ_eq_mk, ha]
    · rw [map_smul, hx.1 a ha, smul_zero]
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (2 * n))
    refine ⟨c • a, ?_, ?_⟩
    · change Ideal.Quotient.mk _ (c • a) = c • x.1 (2 * n)
      rw [← Ideal.Quotient.mkₐ_eq_mk K, map_smul, Ideal.Quotient.mkₐ_eq_mk, ha]
    · rw [map_smul, map_smul, hx.2 n a ha, smul_add, TensorProduct.smul_tmul']
      conv_lhs => arg 2; rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      rfl

noncomputable def quotAugIdeal (K : Type v) [Field K] (G : Type u) [AddCommGroup G] (n : ℕ) :
    Ideal (AddMonoidAlgebra K G ⧸ augIdeal K G ^ n) :=
  Ideal.map (Ideal.Quotient.mk (augIdeal K G ^ n)) (augIdeal K G)

lemma quotAugIdeal_pow {K : Type v} [Field K] {G : Type u} [AddCommGroup G] (n : ℕ) :
    quotAugIdeal K G n ^ n = ⊥ := by
  dsimp only [quotAugIdeal]
  rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

lemma mem_quotAugIdeal_of_primitive {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {x : AugCompletion K G} (hx : IsPrimitive x) (n : ℕ) :
    x.1 n ∈ quotAugIdeal K G n := by
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 0)
    have h0 : x.1 0 = 0 := by
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, augIdeal_pow_zero_eq_top]
      trivial
    rw [h0]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (m + 1))
    have ha1 : Ideal.Quotient.mk (augIdeal K G ^ 1) a = x.1 1 :=
      quotTransition_mk_le 1 (m + 1) (Nat.succ_pos m) a x ha
    rw [← ha]
    exact Ideal.mem_map_of_mem _ (hx.1 a ha1)

lemma sub_one_mem_quotAugIdeal_of_grouplike {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {u : AugCompletion K G} (hu : IsGrouplike u) (n : ℕ) :
    u.1 n - 1 ∈ quotAugIdeal K G n := by
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 0 - 1)
    have h0 : u.1 0 - 1 = 0 := by
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem, augIdeal_pow_zero_eq_top]
      trivial
    rw [h0]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1 (m + 1))
    have ha1 : Ideal.Quotient.mk (augIdeal K G ^ 1) a = u.1 1 :=
      quotTransition_mk_le 1 (m + 1) (Nat.succ_pos m) a u ha
    have hmem : a - 1 ∈ augIdeal K G := by
      change augmentation K G (a - 1) = 0
      rw [map_sub, map_one, hu.1 a ha1, sub_self]
    rw [← ha, ← map_one (Ideal.Quotient.mk (augIdeal K G ^ (m + 1))), ← map_sub]
    exact Ideal.mem_map_of_mem _ hmem

lemma aeval_map_algHom {K : Type v} [Field K] [CharZero K] {R S : Type*}
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S]
    [Algebra ℚ R] [Algebra ℚ S] [IsScalarTower ℚ K R] [IsScalarTower ℚ K S]
    (f : R →ₐ[K] S) (x : R) (p : Polynomial ℚ) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p :=
  (Polynomial.aeval_algHom_apply (f.restrictScalars ℚ) x p).symm

lemma tensor_ideal_sup_pow {K : Type v} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (I : Ideal A) (n : ℕ) (hI : I ^ n = ⊥) :
    (Ideal.map (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := A) (B := A)).toRingHom I ⊔
      Ideal.map (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := A)).toRingHom I) ^
      (2 * n) = ⊥ := by
  set JL : Ideal (A ⊗[K] A) :=
    Ideal.map (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := A) (B := A)).toRingHom I
  set JR : Ideal (A ⊗[K] A) :=
    Ideal.map (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := A)).toRingHom I
  rw [eq_bot_iff]
  refine (sup_pow_two_mul_le JL JR n).trans (sup_le ?_ ?_)
  · rw [← Ideal.map_pow, hI, Ideal.map_bot]
  · rw [← Ideal.map_pow, hI, Ideal.map_bot]

lemma expTrunc_tensor_add {K : Type v} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    [Algebra ℚ A] [IsScalarTower ℚ K A] (I : Ideal A) (n : ℕ) (hI : I ^ n = ⊥) (x : A)
    (hx : x ∈ I) :
    Polynomial.aeval (x ⊗ₜ[K] (1 : A) + (1 : A) ⊗ₜ[K] x) (expPoly (2 * n)) =
      Polynomial.aeval x (expPoly n) ⊗ₜ[K] Polynomial.aeval x (expPoly n) := by
  let incL : A →ₐ[K] (A ⊗[K] A) := Algebra.TensorProduct.includeLeft
  let incR : A →ₐ[K] (A ⊗[K] A) := Algebra.TensorProduct.includeRight
  set JT : Ideal (A ⊗[K] A) := Ideal.map incL.toRingHom I ⊔ Ideal.map incR.toRingHom I
  have hJT : JT ^ (2 * n) = ⊥ := tensor_ideal_sup_pow I n hI
  have hmL : x ⊗ₜ[K] (1 : A) ∈ JT := Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)
  have hmR : (1 : A) ⊗ₜ[K] x ∈ JT := Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx)
  rw [expTrunc_add hJT hmL hmR]
  have hx0 : x ^ n = 0 := by rw [← Ideal.mem_bot, ← hI]; exact Ideal.pow_mem_pow hx n
  have heq : Polynomial.aeval x (expPoly (2 * n)) = Polynomial.aeval x (expPoly n) := by
    refine aeval_eq_of_coeff_eq_lt ?_ hx0
    intro k hk
    rw [coeff_expPoly, coeff_expPoly, if_pos (by omega), if_pos hk]
  have hL : Polynomial.aeval (x ⊗ₜ[K] (1 : A)) (expPoly (2 * n)) =
      Polynomial.aeval x (expPoly n) ⊗ₜ[K] 1 := by
    change Polynomial.aeval (incL x) (expPoly (2 * n)) = _
    rw [← aeval_map_algHom incL, heq]
    rfl
  have hR : Polynomial.aeval ((1 : A) ⊗ₜ[K] x) (expPoly (2 * n)) =
      1 ⊗ₜ[K] Polynomial.aeval x (expPoly n) := by
    change Polynomial.aeval (incR x) (expPoly (2 * n)) = _
    rw [← aeval_map_algHom incR, heq]
    rfl
  rw [hL, hR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma logTrunc_tensor_mul {K : Type v} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    [Algebra ℚ A] [IsScalarTower ℚ K A] (I : Ideal A) (n : ℕ) (hI : I ^ n = ⊥) (u : A)
    (hu : u - 1 ∈ I) :
    Polynomial.aeval ((u ⊗ₜ[K] u : A ⊗[K] A) - 1) (logPoly (2 * n)) =
      Polynomial.aeval (u - 1) (logPoly n) ⊗ₜ[K] (1 : A) +
        (1 : A) ⊗ₜ[K] Polynomial.aeval (u - 1) (logPoly n) := by
  let incL : A →ₐ[K] (A ⊗[K] A) := Algebra.TensorProduct.includeLeft
  let incR : A →ₐ[K] (A ⊗[K] A) := Algebra.TensorProduct.includeRight
  set JT : Ideal (A ⊗[K] A) := Ideal.map incL.toRingHom I ⊔ Ideal.map incR.toRingHom I
  have hJT : JT ^ (2 * n) = ⊥ := tensor_ideal_sup_pow I n hI
  set zL : A ⊗[K] A := (u - 1) ⊗ₜ[K] (1 : A)
  set zR : A ⊗[K] A := (1 : A) ⊗ₜ[K] (u - 1)
  have hsplit : (u ⊗ₜ[K] u : A ⊗[K] A) - 1 = zL + zR + zL * zR := by
    dsimp only [zL, zR]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    change u ⊗ₜ[K] u - (1 : A) ⊗ₜ[K] 1 = _
    abel
  have hmL : zL ∈ JT := Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hu)
  have hmR : zR ∈ JT := Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hu)
  rw [hsplit, logTrunc_mul hJT hmL hmR]
  have hu0 : (u - 1) ^ n = 0 := by rw [← Ideal.mem_bot, ← hI]; exact Ideal.pow_mem_pow hu n
  have heq : Polynomial.aeval (u - 1) (logPoly (2 * n)) = Polynomial.aeval (u - 1) (logPoly n) := by
    refine aeval_eq_of_coeff_eq_lt ?_ hu0
    intro k hk
    rw [coeff_logPoly, coeff_logPoly]
    by_cases hk1 : 1 ≤ k
    · rw [if_pos ⟨hk1, by omega⟩, if_pos ⟨hk1, hk⟩]
    · rw [if_neg (fun h => hk1 h.1), if_neg (fun h => hk1 h.1)]
  have hL : Polynomial.aeval zL (logPoly (2 * n)) =
      Polynomial.aeval (u - 1) (logPoly n) ⊗ₜ[K] 1 := by
    change Polynomial.aeval (incL (u - 1)) (logPoly (2 * n)) = _
    rw [← aeval_map_algHom incL, heq]
    rfl
  have hR : Polynomial.aeval zR (logPoly (2 * n)) =
      1 ⊗ₜ[K] Polynomial.aeval (u - 1) (logPoly n) := by
    change Polynomial.aeval (incR (u - 1)) (logPoly (2 * n)) = _
    rw [← aeval_map_algHom incR, heq]
    rfl
  rw [hL, hR]

noncomputable def expHatRaw {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (x : { x : AugCompletion K G // IsPrimitive x }) : AugCompletion K G :=
  ⟨fun n => Polynomial.aeval (x.1.1 n) (expPoly n), fun n => by
    rw [aeval_map_algHom (quotTransition K G n), x.1.2 n]
    have hx0 : x.1.1 n ^ n = 0 := by
      rw [← Ideal.mem_bot, ← quotAugIdeal_pow (K := K) (G := G) n]
      exact Ideal.pow_mem_pow (mem_quotAugIdeal_of_primitive x.2 n) n
    refine aeval_eq_of_coeff_eq_lt ?_ hx0
    intro k hk
    rw [coeff_expPoly, coeff_expPoly, if_pos (Nat.lt_succ_of_lt hk), if_pos hk]⟩

lemma expHatRaw_isGrouplike {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (x : { x : AugCompletion K G // IsPrimitive x }) : IsGrouplike (expHatRaw x) := by
  refine isGrouplike_of_exists ?_ ?_
  · refine ⟨1, ?_, map_one _⟩
    change Ideal.Quotient.mk (augIdeal K G ^ 1) 1 = Polynomial.aeval (x.1.1 1) (expPoly 1)
    dsimp only [expPoly]
    simp
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1.1 (2 * n))
    refine ⟨Polynomial.aeval a (expPoly (2 * n)), ?_, ?_⟩
    · change (Ideal.Quotient.mkₐ K (augIdeal K G ^ (2 * n)))
          (Polynomial.aeval a (expPoly (2 * n))) =
        Polynomial.aeval (x.1.1 (2 * n)) (expPoly (2 * n))
      rw [aeval_map_algHom, Ideal.Quotient.mkₐ_eq_mk, ha]
    · set φ := Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      have hφ_aeval : φ (groupComul K G (Polynomial.aeval a (expPoly (2 * n)))) =
          Polynomial.aeval (φ (groupComul K G a)) (expPoly (2 * n)) :=
        aeval_map_algHom (φ.comp (groupComul K G)) a (expPoly (2 * n))
      rw [hφ_aeval, x.2.2 n a ha]
      exact expTrunc_tensor_add (quotAugIdeal K G n) n (quotAugIdeal_pow n) (x.1.1 n)
        (mem_quotAugIdeal_of_primitive x.2 n)

noncomputable def expHat {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (x : { x : AugCompletion K G // IsPrimitive x }) :
    { u : AugCompletion K G // IsGrouplike u } :=
  ⟨expHatRaw x, expHatRaw_isGrouplike x⟩

noncomputable def logHatRaw {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (u : { u : AugCompletion K G // IsGrouplike u }) : AugCompletion K G :=
  ⟨fun n => Polynomial.aeval (u.1.1 n - 1) (logPoly n), fun n => by
    rw [aeval_map_algHom (quotTransition K G n), map_sub, map_one, u.1.2 n]
    have hu0 : (u.1.1 n - 1) ^ n = 0 := by
      rw [← Ideal.mem_bot, ← quotAugIdeal_pow (K := K) (G := G) n]
      exact Ideal.pow_mem_pow (sub_one_mem_quotAugIdeal_of_grouplike u.2 n) n
    refine aeval_eq_of_coeff_eq_lt ?_ hu0
    intro k hk
    rw [coeff_logPoly, coeff_logPoly]
    by_cases hk1 : 1 ≤ k
    · rw [if_pos ⟨hk1, Nat.lt_succ_of_lt hk⟩, if_pos ⟨hk1, hk⟩]
    · rw [if_neg (fun h => hk1 h.1), if_neg (fun h => hk1 h.1)]⟩

lemma logHatRaw_isPrimitive {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (u : { u : AugCompletion K G // IsGrouplike u }) : IsPrimitive (logHatRaw u) := by
  refine isPrimitive_of_exists ?_ ?_
  · refine ⟨0, ?_, map_zero _⟩
    change Ideal.Quotient.mk (augIdeal K G ^ 1) 0 = Polynomial.aeval (u.1.1 1 - 1) (logPoly 1)
    dsimp only [logPoly]
    simp
  · intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u.1.1 (2 * n))
    refine ⟨Polynomial.aeval (a - 1) (logPoly (2 * n)), ?_, ?_⟩
    · change (Ideal.Quotient.mkₐ K (augIdeal K G ^ (2 * n)))
          (Polynomial.aeval (a - 1) (logPoly (2 * n))) =
        Polynomial.aeval (u.1.1 (2 * n) - 1) (logPoly (2 * n))
      rw [aeval_map_algHom, map_sub, map_one, Ideal.Quotient.mkₐ_eq_mk, ha]
    · set φ := Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
        (Ideal.Quotient.mkₐ K (augIdeal K G ^ n))
      have hφ_aeval : φ (groupComul K G (Polynomial.aeval (a - 1) (logPoly (2 * n)))) =
          Polynomial.aeval (φ (groupComul K G (a - 1))) (logPoly (2 * n)) :=
        aeval_map_algHom (φ.comp (groupComul K G)) (a - 1) (logPoly (2 * n))
      rw [hφ_aeval, map_sub, map_one, map_sub, map_one, u.2.2 n a ha]
      exact logTrunc_tensor_mul (quotAugIdeal K G n) n (quotAugIdeal_pow n) (u.1.1 n)
        (sub_one_mem_quotAugIdeal_of_grouplike u.2 n)

noncomputable def logHat {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (u : { u : AugCompletion K G // IsGrouplike u }) :
    { x : AugCompletion K G // IsPrimitive x } :=
  ⟨logHatRaw u, logHatRaw_isPrimitive u⟩

lemma expHat_logHat {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (u : { u : AugCompletion K G // IsGrouplike u }) : expHat (logHat u) = u := by
  apply Subtype.ext; apply Subtype.ext; funext n
  have hu0 : (u.1.1 n - 1) ^ n = 0 := by
    rw [← Ideal.mem_bot, ← quotAugIdeal_pow (K := K) (G := G) n]
    exact Ideal.pow_mem_pow (sub_one_mem_quotAugIdeal_of_grouplike u.2 n) n
  change Polynomial.aeval (Polynomial.aeval (u.1.1 n - 1) (logPoly n)) (expPoly n) = u.1.1 n
  rw [expTrunc_logTrunc hu0, add_sub_cancel]

lemma logHat_expHat {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (x : { x : AugCompletion K G // IsPrimitive x }) : logHat (expHat x) = x := by
  apply Subtype.ext; apply Subtype.ext; funext n
  have hx0 : x.1.1 n ^ n = 0 := by
    rw [← Ideal.mem_bot, ← quotAugIdeal_pow (K := K) (G := G) n]
    exact Ideal.pow_mem_pow (mem_quotAugIdeal_of_primitive x.2 n) n
  change Polynomial.aeval (Polynomial.aeval (x.1.1 n) (expPoly n) - 1) (logPoly n) = x.1.1 n
  rw [logTrunc_expTrunc hx0]

lemma expHat_zero {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G] :
    (expHat (⟨0, isPrimitive_zero⟩ : { x : AugCompletion K G // IsPrimitive x })).1 = 1 := by
  apply Subtype.ext; funext n
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      ((expHat (K := K) (G := G) ⟨0, isPrimitive_zero⟩).1.1 0)
    have : Ideal.Quotient.mk (augIdeal K G ^ 0) a = Ideal.Quotient.mk (augIdeal K G ^ 0) 1 := by
      rw [Ideal.Quotient.eq, augIdeal_pow_zero_eq_top]; trivial
    exact ha.symm.trans this
  | succ m =>
    change Polynomial.aeval (0 : _) (expPoly (m + 1)) = 1
    dsimp only [expPoly]
    rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos m)))

lemma expHat_add {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (x y : { x : AugCompletion K G // IsPrimitive x }) :
    (expHat ⟨x.1 + y.1, isPrimitive_add x.2 y.2⟩).1 = (expHat x).1 * (expHat y).1 := by
  apply Subtype.ext; funext n
  exact expTrunc_add (quotAugIdeal_pow n) (mem_quotAugIdeal_of_primitive x.2 n)
    (mem_quotAugIdeal_of_primitive y.2 n)

lemma natCast_smul_eq_nsmul {K : Type v} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (k : ℕ) (m : M) : (k : K) • m = k • m := by
  induction k with
  | zero => simp
  | succ r ih => rw [Nat.cast_succ, add_smul, one_smul, ih, succ_nsmul]

lemma intCast_smul_eq_zsmul {K : Type v} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (n : ℤ) (m : M) : (n : K) • m = n • m := by
  cases n with
  | ofNat k => simpa using natCast_smul_eq_nsmul (K := K) k m
  | negSucc k => rw [Int.cast_negSucc, neg_smul, natCast_smul_eq_nsmul (K := K) (k + 1) m,
      negSucc_zsmul]

noncomputable def charZeroLogG (K : Type v) [Field K] [CharZero K]
    (G : Type u) [AddCommGroup G] : G →+ AugCompletion K G where
  toFun g := (logHat ⟨canonicalGrouplike K G g, isGrouplike_canonical g⟩).1
  map_zero' := by
    have h0 : (⟨canonicalGrouplike K G 0, isGrouplike_canonical 0⟩ :
        { u : AugCompletion K G // IsGrouplike u }) =
        expHat (K := K) (G := G) ⟨0, isPrimitive_zero⟩ :=
      Subtype.ext (canonicalGrouplike_zero.trans (expHat_zero (K := K) (G := G)).symm)
    change (logHat ⟨canonicalGrouplike K G 0, isGrouplike_canonical 0⟩).1 = 0
    rw [h0]
    exact congrArg Subtype.val (logHat_expHat (K := K) (G := G) ⟨0, isPrimitive_zero⟩)
  map_add' g₁ g₂ := by
    let x₁ := logHat ⟨canonicalGrouplike K G g₁, isGrouplike_canonical g₁⟩
    let x₂ := logHat ⟨canonicalGrouplike K G g₂, isGrouplike_canonical g₂⟩
    have h1 : (expHat ⟨x₁.1 + x₂.1, isPrimitive_add x₁.2 x₂.2⟩).1 =
        canonicalGrouplike K G (g₁ + g₂) := by
      rw [expHat_add, expHat_logHat, expHat_logHat, canonicalGrouplike_add]
    have h2 : expHat ⟨x₁.1 + x₂.1, isPrimitive_add x₁.2 x₂.2⟩ =
        ⟨canonicalGrouplike K G (g₁ + g₂), isGrouplike_canonical (g₁ + g₂)⟩ :=
      Subtype.ext h1
    rw [← h2]
    exact congrArg Subtype.val (logHat_expHat ⟨x₁.1 + x₂.1, isPrimitive_add x₁.2 x₂.2⟩)

noncomputable def tensorLiftSmulBilin {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {M : Type*} [Ring M] [Algebra K M] (f : G →+ M) : G →ₗ[ℤ] K →ₗ[ℤ] M where
  toFun g :=
    { toFun := fun c => c • f g
      map_add' := fun c₁ c₂ => add_smul c₁ c₂ (f g)
      map_smul' := fun n c => by
        dsimp only [RingHom.id_apply]
        rw [zsmul_eq_mul, mul_smul, intCast_smul_eq_zsmul] }
  map_add' g₁ g₂ := by ext c; simp [map_add, smul_add]
  map_smul' n g := by
    ext c
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [map_zsmul, ← intCast_smul_eq_zsmul (K := K) n (f g),
      ← intCast_smul_eq_zsmul (K := K) n (c • f g),
      smul_smul, smul_smul, mul_comm]

noncomputable def tensorLiftSmul {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {M : Type*} [Ring M] [Algebra K M] (f : G →+ M) : (G ⊗[ℤ] K) →+ M :=
  (TensorProduct.lift (tensorLiftSmulBilin f)).toAddMonoidHom

lemma tensorLiftSmul_tmul {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {M : Type*} [Ring M] [Algebra K M] (f : G →+ M) (g : G) (c : K) :
    tensorLiftSmul f (g ⊗ₜ[ℤ] c) = c • f g := by
  change (TensorProduct.lift (tensorLiftSmulBilin f)) (g ⊗ₜ[ℤ] c) = (tensorLiftSmulBilin f g) c
  exact TensorProduct.lift.tmul g c

noncomputable def charZeroLRaw (K : Type v) [Field K] [CharZero K]
    (G : Type u) [AddCommGroup G] : (G ⊗[ℤ] K) →+ AugCompletion K G :=
  tensorLiftSmul (K := K) (M := AugCompletion K G) (charZeroLogG K G)

lemma charZeroLRaw_tmul {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (g : G) (c : K) : charZeroLRaw K G (g ⊗ₜ[ℤ] c) = c • charZeroLogG K G g :=
  tensorLiftSmul_tmul (K := K) (M := AugCompletion K G) (charZeroLogG K G) g c

lemma charZeroLRaw_isPrimitive {K : Type v} [Field K] [CharZero K]
    {G : Type u} [AddCommGroup G] (v : G ⊗[ℤ] K) : IsPrimitive (charZeroLRaw K G v) := by
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact isPrimitive_zero
  | tmul g c =>
    rw [charZeroLRaw_tmul]
    exact isPrimitive_smul c (logHat ⟨canonicalGrouplike K G g, isGrouplike_canonical g⟩).2
  | add x y hx hy => rw [map_add]; exact isPrimitive_add hx hy

noncomputable def charZeroCoeffLM (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    AddMonoidAlgebra K G →ₗ[ℤ] (G →₀ K) where
  toFun := AddMonoidAlgebra.coeff
  map_add' := AddMonoidAlgebra.coeff_add
  map_smul' n x := by
    change AddMonoidAlgebra.coeff (n • x) = n • x.coeff
    rw [← intCast_smul_eq_zsmul (K := K) n x, ← intCast_smul_eq_zsmul (K := K) n x.coeff]
    exact AddMonoidAlgebra.coeff_smul (n : K) x

noncomputable def charZeroPhiAlg (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    AddMonoidAlgebra K G →ₗ[ℤ] (G ⊗[ℤ] K) :=
  (Finsupp.lsum ℤ fun g : G =>
    ({ toFun := fun c => g ⊗ₜ[ℤ] c
       map_add' := fun c₁ c₂ => TensorProduct.tmul_add g c₁ c₂
       map_smul' := fun n c => by
         change g ⊗ₜ[ℤ] (n • c) = n • (g ⊗ₜ[ℤ] c)
         rw [TensorProduct.tmul_smul] } : K →ₗ[ℤ] (G ⊗[ℤ] K))).comp (charZeroCoeffLM K G)

lemma charZeroPhiAlg_single {K : Type v} [Field K] {G : Type u} [AddCommGroup G] (g : G) (c : K) :
    charZeroPhiAlg K G (AddMonoidAlgebra.single g c) = g ⊗ₜ[ℤ] c := by
  change (Finsupp.lsum ℤ _) (AddMonoidAlgebra.single g c).coeff = g ⊗ₜ[ℤ] c
  rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single]
  rfl

lemma charZeroPhiAlg_smul_sub {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    (g : G) (c : K) :
    charZeroPhiAlg K G (c • (AddMonoidAlgebra.single g (1 : K) - 1)) = g ⊗ₜ[ℤ] c := by
  have h1 : c • (AddMonoidAlgebra.single g (1 : K) - 1) =
      AddMonoidAlgebra.single g c - AddMonoidAlgebra.single (0 : G) c := by
    have h0 : (1 : AddMonoidAlgebra K G) = AddMonoidAlgebra.single (0 : G) (1 : K) := rfl
    rw [h0, smul_sub]
    simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_sub, charZeroPhiAlg_single, charZeroPhiAlg_single, TensorProduct.zero_tmul, sub_zero]

lemma charZeroPhiAlg_van {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {a : AddMonoidAlgebra K G} (ha : a ∈ augIdeal K G ^ 2) : charZeroPhiAlg K G a = 0 := by
  rw [sq] at ha
  have hmul : ∀ x ∈ augIdeal K G, ∀ y ∈ augIdeal K G, charZeroPhiAlg K G (x * y) = 0 := by
    intro x hx y hy
    rw [eq_sum_single_sub_one_of_mem_augIdeal hx, eq_sum_single_sub_one_of_mem_augIdeal hy,
      Finset.sum_mul_sum, map_sum]
    refine Finset.sum_eq_zero fun g₁ _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun g₂ _ => ?_
    rw [smul_mul_smul_comm]
    set c : K := x.coeff g₁ * y.coeff g₂
    have h1 : c • ((AddMonoidAlgebra.single g₁ (1 : K) - 1) *
        (AddMonoidAlgebra.single g₂ (1 : K) - 1)) =
        AddMonoidAlgebra.single (g₁ + g₂) c - AddMonoidAlgebra.single g₁ c -
          AddMonoidAlgebra.single g₂ c + AddMonoidAlgebra.single (0 : G) c := by
      have h0 : (1 : AddMonoidAlgebra K G) = AddMonoidAlgebra.single (0 : G) (1 : K) := rfl
      simp only [mul_sub, sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul]
      have hrew : AddMonoidAlgebra.single (g₁ + g₂) (1 : K) - AddMonoidAlgebra.single g₂ (1 : K) -
          (AddMonoidAlgebra.single g₁ (1 : K) - (1 : AddMonoidAlgebra K G)) =
          AddMonoidAlgebra.single (g₁ + g₂) (1 : K) - AddMonoidAlgebra.single g₁ (1 : K) -
            AddMonoidAlgebra.single g₂ (1 : K) + AddMonoidAlgebra.single (0 : G) (1 : K) := by
        rw [h0]
        abel
      rw [hrew, smul_add, smul_sub, smul_sub]
      simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_add, map_sub, map_sub, charZeroPhiAlg_single, charZeroPhiAlg_single,
      charZeroPhiAlg_single, charZeroPhiAlg_single, TensorProduct.add_tmul,
      TensorProduct.zero_tmul]
    abel
  exact Submodule.mul_induction_on ha hmul (fun x y hx hy => by rw [map_add, hx, hy, add_zero])

noncomputable def charZeroPhiQuot (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    (AddMonoidAlgebra K G ⧸ augIdeal K G ^ 2) →+ (G ⊗[ℤ] K) where
  toFun q := Quotient.liftOn' q (charZeroPhiAlg K G) fun a b h => by
    have hmem : a - b ∈ augIdeal K G ^ 2 := Ideal.Quotient.eq.mp (Quotient.sound' h)
    have hz := charZeroPhiAlg_van hmem
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  map_zero' := map_zero (charZeroPhiAlg K G)
  map_add' q₁ q₂ := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    exact map_add (charZeroPhiAlg K G) a b

lemma charZeroPhiQuot_LRaw {K : Type v} [Field K] [CharZero K] {G : Type u} [AddCommGroup G]
    (v : G ⊗[ℤ] K) : charZeroPhiQuot K G ((charZeroLRaw K G v).1 2) = v := by
  induction v using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact map_zero (charZeroPhiQuot K G)
  | tmul g c =>
    rw [charZeroLRaw_tmul]
    change charZeroPhiQuot K G (c • Polynomial.aeval (Ideal.Quotient.mk (augIdeal K G ^ 2)
      (AddMonoidAlgebra.single g (1 : K)) - 1) (logPoly 2)) = g ⊗ₜ[ℤ] c
    have hlog2 : logPoly 2 = Polynomial.X := by
      dsimp only [logPoly]
      rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
      simp
    rw [hlog2, Polynomial.aeval_X,
      ← map_one (Ideal.Quotient.mk (augIdeal K G ^ 2)), ← map_sub,
      ← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
    exact charZeroPhiAlg_smul_sub g c
  | add x y hx hy =>
    rw [map_add]
    change charZeroPhiQuot K G ((charZeroLRaw K G x).1 2 + (charZeroLRaw K G y).1 2) = x + y
    rw [map_add, hx, hy]

noncomputable def charZeroPsiInvBilin (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    G →ₗ[ℤ] K →ₗ[ℤ] (AddMonoidAlgebra K G ⧸ augIdeal K G ^ 2) where
  toFun g :=
    { toFun := fun c => Ideal.Quotient.mk (augIdeal K G ^ 2)
        (c • (AddMonoidAlgebra.single g (1 : K) - 1))
      map_add' := fun c₁ c₂ => by rw [add_smul, map_add]
      map_smul' := fun n c => by
        dsimp only [RingHom.id_apply]
        rw [zsmul_eq_mul, mul_smul, ← Ideal.Quotient.mkₐ_eq_mk K, map_smul,
          Ideal.Quotient.mkₐ_eq_mk, intCast_smul_eq_zsmul] }
  map_add' g₁ g₂ := by
    ext c
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← map_add, Ideal.Quotient.eq]
    have hEq : c • (AddMonoidAlgebra.single (g₁ + g₂) (1 : K) - 1) -
        (c • (AddMonoidAlgebra.single g₁ (1 : K) - 1) +
          c • (AddMonoidAlgebra.single g₂ (1 : K) - 1)) =
        c • ((AddMonoidAlgebra.single g₁ (1 : K) - 1) *
          (AddMonoidAlgebra.single g₂ (1 : K) - 1)) := by
      rw [← smul_add, ← smul_sub]
      congr 1
      simp only [mul_sub, sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul]
      abel
    rw [hEq, sq]
    exact ideal_smul_mem c
      (Ideal.mul_mem_mul (single_one_sub_mem_augIdeal g₁) (single_one_sub_mem_augIdeal g₂))
  map_smul' n g := by
    ext c
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    have hrec : ∀ m : ℕ, Ideal.Quotient.mk (augIdeal K G ^ 2)
        (c • (AddMonoidAlgebra.single (m • g) (1 : K) - 1)) =
        m • Ideal.Quotient.mk (augIdeal K G ^ 2)
          (c • (AddMonoidAlgebra.single g (1 : K) - 1)) := by
      intro m
      induction m with
      | zero =>
        have h0 : AddMonoidAlgebra.single (0 : G) (1 : K) = 1 := rfl
        rw [zero_smul, zero_smul, h0, sub_self, smul_zero, map_zero]
      | succ k ih =>
        rw [succ_nsmul, succ_nsmul, ← ih, ← map_add, Ideal.Quotient.eq]
        have hEq : c • (AddMonoidAlgebra.single (k • g + g) (1 : K) - 1) -
            (c • (AddMonoidAlgebra.single (k • g) (1 : K) - 1) +
              c • (AddMonoidAlgebra.single g (1 : K) - 1)) =
            c • ((AddMonoidAlgebra.single (k • g) (1 : K) - 1) *
              (AddMonoidAlgebra.single g (1 : K) - 1)) := by
          rw [← smul_add, ← smul_sub]
          congr 1
          simp only [mul_sub, sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul]
          abel
        rw [hEq, sq]
        exact ideal_smul_mem c
          (Ideal.mul_mem_mul (single_one_sub_mem_augIdeal _) (single_one_sub_mem_augIdeal _))
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul]
      exact hrec m
    | negSucc m =>
      have hneg : Ideal.Quotient.mk (augIdeal K G ^ 2)
          (c • (AddMonoidAlgebra.single (-((m + 1) • g)) (1 : K) - 1)) +
          Ideal.Quotient.mk (augIdeal K G ^ 2)
          (c • (AddMonoidAlgebra.single ((m + 1) • g) (1 : K) - 1)) = 0 := by
        rw [← map_add, Ideal.Quotient.eq_zero_iff_mem]
        have hEq : c • (AddMonoidAlgebra.single (-((m + 1) • g)) (1 : K) - 1) +
            c • (AddMonoidAlgebra.single ((m + 1) • g) (1 : K) - 1) =
            -(c • ((AddMonoidAlgebra.single (-((m + 1) • g)) (1 : K) - 1) *
              (AddMonoidAlgebra.single ((m + 1) • g) (1 : K) - 1))) := by
          have hinner : (AddMonoidAlgebra.single (-((m + 1) • g)) (1 : K) - 1) +
              (AddMonoidAlgebra.single ((m + 1) • g) (1 : K) - 1) =
              -((AddMonoidAlgebra.single (-((m + 1) • g)) (1 : K) - 1) *
                (AddMonoidAlgebra.single ((m + 1) • g) (1 : K) - 1)) := by
            simp only [mul_sub, sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul,
              neg_add_cancel]
            have h0 : AddMonoidAlgebra.single (0 : G) (1 : K) = 1 := rfl
            rw [h0]
            abel
          rw [← smul_add, hinner, smul_neg]
        rw [hEq, sq]
        exact Submodule.neg_mem _ (ideal_smul_mem c
          (Ideal.mul_mem_mul (single_one_sub_mem_augIdeal _) (single_one_sub_mem_augIdeal _)))
      have : Int.negSucc m • g = -((m + 1) • g) := negSucc_zsmul g m
      rw [this, negSucc_zsmul, ← hrec (m + 1)]
      exact eq_neg_of_add_eq_zero_left hneg

noncomputable def charZeroPsiInv (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    (G ⊗[ℤ] K) →ₗ[ℤ] (AddMonoidAlgebra K G ⧸ augIdeal K G ^ 2) :=
  TensorProduct.lift (charZeroPsiInvBilin K G)

lemma charZeroPsiInv_phiAlg {K : Type v} [Field K] {G : Type u} [AddCommGroup G]
    {a : AddMonoidAlgebra K G} (ha : a ∈ augIdeal K G) :
    charZeroPsiInv K G (charZeroPhiAlg K G a) = Ideal.Quotient.mk (augIdeal K G ^ 2) a := by
  conv_lhs => rw [eq_sum_single_sub_one_of_mem_augIdeal ha]
  conv_rhs => rw [eq_sum_single_sub_one_of_mem_augIdeal ha]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [charZeroPhiAlg_smul_sub g (a.coeff g)]
  rfl

noncomputable def charZeroPsi2 (K : Type v) [Field K] (G : Type u) [AddCommGroup G] :
    AddMonoidAlgebra K G →ₐ[K] AddMonoidAlgebra K G :=
  AddMonoidAlgebra.mapDomainAlgHom K K (nsmulAddMonoidHom 2)

lemma charZeroPsi2_comul {K : Type v} [Field K] {G : Type u} [AddCommGroup G] :
    (Algebra.TensorProduct.lmul' K).comp (groupComul K G) = charZeroPsi2 K G := by
  apply addMonoidAlgebra_algHom_ext
  intro g
  simp only [AlgHom.comp_apply, groupComul_single, one_smul,
    Algebra.TensorProduct.lmul'_apply_tmul, AddMonoidAlgebra.single_mul_single, mul_one,
    charZeroPsi2, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    nsmulAddMonoidHom_apply, two_nsmul]

lemma charZeroPsi2_pow {K : Type v} [Field K] {G : Type u} [AddCommGroup G] :
    ∀ (m : ℕ) (a : AddMonoidAlgebra K G), a ∈ augIdeal K G ^ m →
      charZeroPsi2 K G a - (2 ^ m : ℕ) • a ∈ augIdeal K G ^ (m + 1)
  | 0, a, _ => by
    simp only [pow_zero, one_smul, zero_add, pow_one]
    have haug : (augmentation K G).comp (charZeroPsi2 K G) = augmentation K G := by
      apply addMonoidAlgebra_algHom_ext
      intro g
      simp only [AlgHom.comp_apply, charZeroPsi2, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, augmentation_single]
    change augmentation K G (charZeroPsi2 K G a - a) = 0
    rw [map_sub, show augmentation K G (charZeroPsi2 K G a) =
        ((augmentation K G).comp (charZeroPsi2 K G)) a from rfl, haug, sub_self]
  | k + 1, a, ha => by
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      have hx2 : charZeroPsi2 K G x - 2 • x ∈ augIdeal K G ^ 2 := by
        rw [eq_sum_single_sub_one_of_mem_augIdeal hx, map_sum, Finset.smul_sum,
          ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun g _ => ?_
        rw [map_smul, two_nsmul, ← smul_add, ← smul_sub]
        refine ideal_smul_mem _ ?_
        have hEq : charZeroPsi2 K G (AddMonoidAlgebra.single g (1 : K) - 1) -
            ((AddMonoidAlgebra.single g (1 : K) - 1) + (AddMonoidAlgebra.single g (1 : K) - 1)) =
            (AddMonoidAlgebra.single g (1 : K) - 1) ^ 2 := by
          dsimp only [charZeroPsi2]
          simp only [map_sub, map_one, AddMonoidAlgebra.mapDomainAlgHom_apply,
            AddMonoidAlgebra.mapDomain_single, nsmulAddMonoidHom_apply, two_nsmul,
            sq, mul_sub, sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul]
          abel
        rw [hEq]
        exact Ideal.pow_mem_pow (single_one_sub_mem_augIdeal g) 2
      have hdecomp : charZeroPsi2 K G (x * y) - (2 ^ (k + 1) : ℕ) • (x * y) =
          (charZeroPsi2 K G x - 2 • x) * charZeroPsi2 K G y +
            2 • (x * (charZeroPsi2 K G y - (2 ^ k : ℕ) • y)) := by
        rw [map_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
          ← mul_nsmul', ← pow_succ']
        abel
      rw [hdecomp]
      have hψ₂y : charZeroPsi2 K G y ∈ augIdeal K G ^ k := mapDomain_augIdeal_pow_mem _ hy
      have h1 : (charZeroPsi2 K G x - 2 • x) * charZeroPsi2 K G y ∈ augIdeal K G ^ (k + 2) := by
        rw [show k + 2 = 2 + k by omega, pow_add]
        exact Ideal.mul_mem_mul hx2 hψ₂y
      have h2 : 2 • (x * (charZeroPsi2 K G y - (2 ^ k : ℕ) • y)) ∈ augIdeal K G ^ (k + 2) := by
        rw [two_nsmul]
        have hxy : x * (charZeroPsi2 K G y - (2 ^ k : ℕ) • y) ∈ augIdeal K G ^ (k + 2) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul hx (charZeroPsi2_pow k y hy)
        exact Submodule.add_mem _ hxy hxy
      exact Submodule.add_mem _ h1 h2
    · intro x y hx hy
      rw [map_add, smul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy

lemma charZero_primitive_eq_zero_of_mod_sq {K : Type v} [Field K] [CharZero K]
    {G : Type u} [AddCommGroup G] {y : AugCompletion K G} (hy : IsPrimitive y)
    (hy2 : y.1 2 = 0) : y = 0 := by
  have hy_all : ∀ m : ℕ, 2 ≤ m → y.1 m = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 1
      · subst hk; exact hy2
      · have hyk : y.1 k = 0 := ih (by omega)
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.1 (2 * (k + 1)))
        have hak1 : Ideal.Quotient.mk (augIdeal K G ^ (k + 1)) a = y.1 (k + 1) :=
          quotTransition_mk_le (k + 1) (2 * (k + 1)) (by omega) a y ha
        have hak : Ideal.Quotient.mk (augIdeal K G ^ k) a = 0 := by
          rw [← hyk]
          exact quotTransition_mk_le k (2 * (k + 1)) (by omega) a y ha
        have ha_mem : a ∈ augIdeal K G ^ k := Ideal.Quotient.eq_zero_iff_mem.mp hak
        have hcom := hy.2 (k + 1) a ha
        have hlmul := congrArg (Algebra.TensorProduct.lmul' K) hcom
        have hcomm_lmul : ∀ t : AddMonoidAlgebra K G ⊗[K] AddMonoidAlgebra K G,
            Algebra.TensorProduct.lmul' K
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (augIdeal K G ^ (k + 1)))
                (Ideal.Quotient.mkₐ K (augIdeal K G ^ (k + 1))) t) =
            Ideal.Quotient.mkₐ K (augIdeal K G ^ (k + 1)) (Algebra.TensorProduct.lmul' K t) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul x₁ x₂ =>
            simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
          | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]
        have hlhs : Algebra.TensorProduct.lmul' K
            (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (augIdeal K G ^ (k + 1)))
              (Ideal.Quotient.mkₐ K (augIdeal K G ^ (k + 1))) (groupComul K G a)) =
            Ideal.Quotient.mk (augIdeal K G ^ (k + 1)) (charZeroPsi2 K G a) := by
          rw [hcomm_lmul (groupComul K G a), Ideal.Quotient.mkₐ_eq_mk]
          change Ideal.Quotient.mk _ (((Algebra.TensorProduct.lmul' K).comp (groupComul K G)) a) = _
          rw [charZeroPsi2_comul]
        rw [hlhs, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul] at hlmul
        have hψ2_eq : Ideal.Quotient.mk (augIdeal K G ^ (k + 1)) (charZeroPsi2 K G a) =
            (2 ^ k : ℕ) • y.1 (k + 1) := by
          have := Ideal.Quotient.eq_zero_iff_mem.mpr (charZeroPsi2_pow k a ha_mem)
          rw [map_sub, map_nsmul, hak1, sub_eq_zero] at this
          exact this
        rw [hψ2_eq, ← two_nsmul] at hlmul
        have hgt : 2 < 2 ^ k := by
          have hk2 : 2 ≤ k := by omega
          calc
            2 < 4 := by norm_num
            _ = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
        have hsub0 : ((2 ^ k - 2 : ℕ) : K) • y.1 (k + 1) = 0 := by
          rw [Nat.cast_sub (le_of_lt hgt), sub_smul, natCast_smul_eq_nsmul,
            natCast_smul_eq_nsmul, hlmul, sub_self]
        have hne0 : ((2 ^ k - 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have := congrArg ((((2 ^ k - 2 : ℕ) : K)⁻¹) • ·) hsub0
        rw [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at this
        exact this
  apply Subtype.ext; funext n
  by_cases hn : 2 ≤ n
  · exact hy_all n hn
  · exact (quotTransition_mk_le n 2 (by omega) 0 y
      (by rw [map_zero, hy2])).symm.trans (map_zero _)

lemma charZero_grouplike_equiv {K : Type v} [Field K] [CharZero K]
    {G : Type u} [AddCommGroup G] :
    ∃ e : (G ⊗[ℤ] K) ≃ { u : AugCompletion K G // IsGrouplike u },
      (e 0).1 = 1 ∧
      (∀ x y, (e (x + y)).1 = (e x).1 * (e y).1) ∧
      (∀ g : G, (e (g ⊗ₜ[ℤ] (1 : K))).1 = canonicalGrouplike K G g) := by
  let L : (G ⊗[ℤ] K) → { x : AugCompletion K G // IsPrimitive x } :=
    fun v => ⟨charZeroLRaw K G v, charZeroLRaw_isPrimitive v⟩
  have hL_inj : Function.Injective L := fun v₁ v₂ h => by
    have := congrArg (fun z => charZeroPhiQuot K G (z.1.1 2)) h
    simpa [L, charZeroPhiQuot_LRaw] using this
  have hL_surj : Function.Surjective L := by
    intro ⟨x, hx⟩
    let v : G ⊗[ℤ] K := charZeroPhiQuot K G (x.1 2)
    refine ⟨v, Subtype.ext ?_⟩
    set y : AugCompletion K G := x - charZeroLRaw K G v
    have hy : IsPrimitive y := isPrimitive_sub hx (charZeroLRaw_isPrimitive v)
    suffices y = 0 from (sub_eq_zero.mp this).symm
    refine charZero_primitive_eq_zero_of_mod_sq hy ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y.1 2)
    have ha1 : Ideal.Quotient.mk (augIdeal K G ^ 1) a = y.1 1 :=
      quotTransition_mk_le 1 2 (by omega) a y ha
    have ha_mem : a ∈ augIdeal K G := hy.1 a ha1
    have hφy : charZeroPhiAlg K G a = 0 := by
      change charZeroPhiQuot K G (Ideal.Quotient.mk (augIdeal K G ^ 2) a) = 0
      rw [ha]
      change charZeroPhiQuot K G (x.1 2 - (charZeroLRaw K G v).1 2) = 0
      rw [map_sub, charZeroPhiQuot_LRaw v, sub_self]
    rw [← ha, ← charZeroPsiInv_phiAlg ha_mem, hφy, map_zero]
  let e_prim : (G ⊗[ℤ] K) ≃ { x : AugCompletion K G // IsPrimitive x } :=
    Equiv.ofBijective L ⟨hL_inj, hL_surj⟩
  let e_exp : { x : AugCompletion K G // IsPrimitive x } ≃
      { u : AugCompletion K G // IsGrouplike u } :=
    { toFun := expHat
      invFun := logHat
      left_inv := logHat_expHat
      right_inv := expHat_logHat }
  let e := e_prim.trans e_exp
  refine ⟨e, ?_, ?_, ?_⟩
  · have h0 : e_prim 0 = ⟨0, isPrimitive_zero⟩ := Subtype.ext (map_zero (charZeroLRaw K G))
    change (expHat (e_prim 0)).1 = 1
    rw [h0, expHat_zero]
  · intro x y
    have hadd : e_prim (x + y) = ⟨(e_prim x).1 + (e_prim y).1,
        isPrimitive_add (e_prim x).2 (e_prim y).2⟩ := Subtype.ext (map_add (charZeroLRaw K G) x y)
    change (expHat (e_prim (x + y))).1 = (expHat (e_prim x)).1 * (expHat (e_prim y)).1
    rw [hadd, expHat_add]
  · intro g
    have hg : e_prim (g ⊗ₜ[ℤ] (1 : K)) =
        logHat ⟨canonicalGrouplike K G g, isGrouplike_canonical g⟩ := by
      apply Subtype.ext
      change charZeroLRaw K G (g ⊗ₜ[ℤ] (1 : K)) = _
      rw [charZeroLRaw_tmul, one_smul]
      rfl
    change (expHat (e_prim (g ⊗ₜ[ℤ] (1 : K)))).1 = canonicalGrouplike K G g
    rw [hg, expHat_logHat]

end CharZero

/-! ## Section 5: Sharpness witness in characteristic `p` -/

section Sharpness

lemma classicalPCompletion_isDerivedPComplete (p : ℕ) (M : Type) [AddCommGroup M] :
    IsDerivedPComplete p (ClassicalPCompletion p M) := by
  constructor
  · intro y₁ y₂ h
    suffices ∀ y : ℕ → ClassicalPCompletion p M, (∀ n, y n - p • y (n + 1) = 0) → y = 0 by
      have := this (y₁ - y₂) fun n => by
        have hn : y₁ n - p • y₁ (n + 1) = y₂ n - p • y₂ (n + 1) := congrFun h n
        change (y₁ n - y₂ n) - p • (y₁ (n + 1) - y₂ (n + 1)) = 0
        rw [smul_sub]
        have hsub : (y₁ n - p • y₁ (n + 1)) - (y₂ n - p • y₂ (n + 1)) = 0 := sub_eq_zero.mpr hn
        rw [← hsub]
        abel
      exact sub_eq_zero.mp this
    intro y hy
    funext n
    apply Subtype.ext; funext k
    have hiter : ∀ m : ℕ, y n = p ^ m • y (n + m) := by
      intro m
      induction m with
      | zero => simp
      | succ t ih =>
        have hstep : y (n + t) = p • y (n + t + 1) := sub_eq_zero.mp (hy (n + t))
        rw [ih, hstep, ← mul_nsmul', ← pow_succ, add_assoc]
    rw [hiter k]
    change p ^ k • (y (n + k)).1 k = 0
    obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective ((y (n + k)).1 k)
    rw [← hg, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨g, rfl⟩
  · intro x
    let y : ℕ → ClassicalPCompletion p M := fun n =>
      ⟨fun k => ∑ i ∈ Finset.range k, p ^ i • (x (n + i)).1 k, fun k => by
        rw [map_sum, Finset.sum_range_succ]
        have hlast : pQuotTransition p k M (p ^ k • (x (n + k)).1 (k + 1)) = 0 := by
          rw [map_nsmul]
          obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective
            (pQuotTransition p k M ((x (n + k)).1 (k + 1)))
          rw [← hg, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
          exact ⟨g, rfl⟩
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_nsmul, (x (n + i)).2 k]⟩
    refine ⟨y, funext fun n => Subtype.ext (funext fun k => ?_)⟩
    cases k with
    | zero =>
      change (0 : M ⧸ pPowSubgroup p 0 M) - p • 0 = (x n).1 0
      obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective ((x n).1 0)
      rw [← hg, smul_zero, sub_zero]
      symm
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨g, by simp⟩
    | succ m =>
      change (∑ i ∈ Finset.range (m + 1), p ^ i • (x (n + i)).1 (m + 1)) -
          p • (∑ i ∈ Finset.range (m + 1), p ^ i • (x (n + 1 + i)).1 (m + 1)) = (x n).1 (m + 1)
      rw [Finset.sum_range_succ', Finset.smul_sum, Finset.sum_range_succ]
      have hlast : p • (p ^ m • (x (n + 1 + m)).1 (m + 1)) = 0 := by
        rw [← mul_nsmul', mul_comm, ← pow_succ]
        obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective ((x (n + 1 + m)).1 (m + 1))
        rw [← hg, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨g, rfl⟩
      have hshift : ∑ i ∈ Finset.range m, p • (p ^ i • (x (n + 1 + i)).1 (m + 1)) =
          ∑ i ∈ Finset.range m, p ^ (i + 1) • (x (n + (i + 1))).1 (m + 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_nsmul', mul_comm p (p ^ i), ← pow_succ, show n + 1 + i = n + (i + 1) by omega]
      rw [hlast, add_zero, hshift, pow_zero, one_smul, add_zero, add_sub_cancel_left]

lemma isDerivedPComplete_quotient {p : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : IsDerivedPComplete p A) (hB : IsDerivedPComplete p B) (φ : A →+ B) :
    IsDerivedPComplete p (B ⧸ φ.range) := by
  constructor
  · intro y₁ y₂ h
    suffices ∀ y : ℕ → B ⧸ φ.range, (∀ n, y n - p • y (n + 1) = 0) → y = 0 by
      have := this (y₁ - y₂) fun n => by
        have hn : y₁ n - p • y₁ (n + 1) = y₂ n - p • y₂ (n + 1) := congrFun h n
        change (y₁ n - y₂ n) - p • (y₁ (n + 1) - y₂ (n + 1)) = 0
        rw [smul_sub]
        have hsub : (y₁ n - p • y₁ (n + 1)) - (y₂ n - p • y₂ (n + 1)) = 0 := sub_eq_zero.mpr hn
        rw [← hsub]
        abel
      exact sub_eq_zero.mp this
    intro y hy
    choose yB hyB using fun n => QuotientAddGroup.mk_surjective (y n)
    have hmem : ∀ n, yB n - p • yB (n + 1) ∈ φ.range := fun n => by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul,
        hyB, hyB]
      exact hy n
    choose a ha using hmem
    obtain ⟨b, hb⟩ := hA.2 a
    have hzero : (fun n => (yB n - φ (b n)) - p • (yB (n + 1) - φ (b (n + 1)))) =
        (fun n => (0 : B) - p • (0 : B)) := by
      funext n
      simp only [smul_zero, sub_zero, smul_sub, ← map_nsmul]
      have hbn : b n - p • b (n + 1) = a n := congrFun hb n
      have hrew : yB n - φ (b n) - (p • yB (n + 1) - φ (p • b (n + 1))) =
          (yB n - p • yB (n + 1)) - (φ (b n) - φ (p • b (n + 1))) := by abel
      rw [hrew, ← map_sub, hbn, ha n, sub_self]
    have h0 := hB.1 hzero
    funext n
    have hn : yB n = φ (b n) := sub_eq_zero.mp (congrFun h0 n)
    rw [← hyB n, hn]
    change (QuotientAddGroup.mk (φ (b n)) : B ⧸ φ.range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨b n, rfl⟩
  · intro x
    choose xB hxB using fun n => QuotientAddGroup.mk_surjective (x n)
    obtain ⟨yB, hyB⟩ := hB.2 xB
    refine ⟨fun n => QuotientAddGroup.mk (yB n), funext fun n => ?_⟩
    have hyn : yB n - p • yB (n + 1) = xB n := congrFun hyB n
    change (QuotientAddGroup.mk (yB n) : B ⧸ φ.range) -
      p • (QuotientAddGroup.mk (yB (n + 1)) : B ⧸ φ.range) = x n
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_sub, hyn, hxB n]

noncomputable def sharpnessFM (p : ℕ) : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) :=
  Finsupp.liftAddHom fun i =>
    { toFun := fun c => Finsupp.single i ((p ^ i : ℤ) * c)
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by rw [mul_add, Finsupp.single_add] }

lemma sharpnessFM_single (p i : ℕ) (c : ℤ) :
    sharpnessFM p (Finsupp.single i c) = Finsupp.single i ((p ^ i : ℤ) * c) :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma sharpnessFM_apply (p : ℕ) (v : ℕ →₀ ℤ) (i : ℕ) :
    (sharpnessFM p v) i = (p ^ i : ℤ) * v i := by
  have hv : v = ∑ j ∈ v.support, Finsupp.single j (v j) := (Finsupp.sum_single v).symm
  conv_lhs => rw [hv]
  rw [map_sum, Finsupp.finsetSum_apply]
  simp_rw [sharpnessFM_single, Finsupp.single_apply]
  by_cases hi : i ∈ v.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hi)
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hi, mul_zero]
    intro j hj
    rw [if_neg]
    intro heq
    exact hi (heq ▸ hj)

noncomputable def sharpnessPhiLevel (p k : ℕ) :
    ((ℕ →₀ ℤ) ⧸ pPowSubgroup p k (ℕ →₀ ℤ)) →+ ((ℕ →₀ ℤ) ⧸ pPowSubgroup p k (ℕ →₀ ℤ)) :=
  QuotientAddGroup.lift (pPowSubgroup p k (ℕ →₀ ℤ))
    ((QuotientAddGroup.mk' (pPowSubgroup p k (ℕ →₀ ℤ))).comp (sharpnessFM p))
    (fun x ⟨g, hg⟩ => by
      change (QuotientAddGroup.mk (sharpnessFM p x) : (ℕ →₀ ℤ) ⧸ pPowSubgroup p k (ℕ →₀ ℤ)) = 0
      have hg' : p ^ k • g = x := hg
      rw [QuotientAddGroup.eq_zero_iff, ← hg', map_nsmul]
      exact ⟨sharpnessFM p g, rfl⟩)

lemma pQuotTransition_mk {p : ℕ} {G : Type u} [AddCommGroup G] (n : ℕ) (g : G) :
    pQuotTransition p n G (QuotientAddGroup.mk g) = QuotientAddGroup.mk g :=
  QuotientAddGroup.lift_mk _ _ g

lemma sharpnessPhiLevel_mk (p k : ℕ) (v : ℕ →₀ ℤ) :
    sharpnessPhiLevel p k (QuotientAddGroup.mk v) = QuotientAddGroup.mk (sharpnessFM p v) :=
  QuotientAddGroup.lift_mk _ _ v

noncomputable def sharpnessPhi (p : ℕ) :
    ClassicalPCompletion p (ℕ →₀ ℤ) →+ ClassicalPCompletion p (ℕ →₀ ℤ) where
  toFun a := ⟨fun k => sharpnessPhiLevel p k (a.1 k), fun k => by
    dsimp only
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (a.1 (k + 1))
    have hvk : QuotientAddGroup.mk v = a.1 k := by
      have := a.2 k
      rw [← hv, pQuotTransition_mk] at this
      exact this
    rw [← hv, ← hvk, sharpnessPhiLevel_mk, sharpnessPhiLevel_mk, pQuotTransition_mk]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

noncomputable def sharpnessZ (p : ℕ) : ClassicalPCompletion p (ℕ →₀ ℤ) :=
  ⟨fun k => QuotientAddGroup.mk (∑ i ∈ Finset.range k, Finsupp.single i (p ^ i : ℤ)), fun k => by
    change QuotientAddGroup.mk (∑ i ∈ Finset.range (k + 1), Finsupp.single i (p ^ i : ℤ)) =
      QuotientAddGroup.mk (∑ i ∈ Finset.range k, Finsupp.single i (p ^ i : ℤ))
    rw [Finset.sum_range_succ, QuotientAddGroup.mk_add, add_eq_left, QuotientAddGroup.eq_zero_iff]
    refine ⟨Finsupp.single k (1 : ℤ), ?_⟩
    change p ^ k • Finsupp.single k (1 : ℤ) = Finsupp.single k (p ^ k : ℤ)
    rw [Finsupp.smul_single, nsmul_eq_mul, mul_one]
    simp⟩

noncomputable def sharpnessW (p m : ℕ) : ClassicalPCompletion p (ℕ →₀ ℤ) :=
  ⟨fun k => QuotientAddGroup.mk
      (∑ i ∈ Finset.Ico m (m + k), Finsupp.single i (p ^ (i - m) : ℤ)), fun k => by
    change QuotientAddGroup.mk
        (∑ i ∈ Finset.Ico m (m + (k + 1)), Finsupp.single i (p ^ (i - m) : ℤ)) =
      QuotientAddGroup.mk
        (∑ i ∈ Finset.Ico m (m + k), Finsupp.single i (p ^ (i - m) : ℤ))
    rw [show m + (k + 1) = (m + k) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : m ≤ m + k), QuotientAddGroup.mk_add,
      add_eq_left, QuotientAddGroup.eq_zero_iff]
    refine ⟨Finsupp.single (m + k) (1 : ℤ), ?_⟩
    change p ^ k • Finsupp.single (m + k) (1 : ℤ) = Finsupp.single (m + k) (p ^ (m + k - m) : ℤ)
    rw [Finsupp.smul_single, nsmul_eq_mul, mul_one, Nat.add_sub_cancel_left]
    simp⟩

lemma sharpnessZ_eq (p m : ℕ) :
    sharpnessZ p =
      sharpnessPhi p (toClassicalPCompletion p (ℕ →₀ ℤ)
        (∑ i ∈ Finset.range m, Finsupp.single i (1 : ℤ))) +
      p ^ m • sharpnessW p m := by
  apply Subtype.ext; funext k
  rw [AddSubgroup.coe_add, Pi.add_apply, AddSubgroup.coe_nsmul, Pi.smul_apply]
  change QuotientAddGroup.mk (∑ i ∈ Finset.range k, Finsupp.single i (p ^ i : ℤ)) =
    sharpnessPhiLevel p k
        (QuotientAddGroup.mk (∑ i ∈ Finset.range m, Finsupp.single i (1 : ℤ))) +
      p ^ m • QuotientAddGroup.mk
        (∑ i ∈ Finset.Ico m (m + k), Finsupp.single i (p ^ (i - m) : ℤ))
  rw [sharpnessPhiLevel_mk, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add, map_sum,
    Finset.smul_sum]
  simp_rw [sharpnessFM_single, mul_one, Finsupp.smul_single, nsmul_eq_mul]
  have hterm : ∀ i ∈ Finset.Ico m (m + k),
      ((p ^ m : ℕ) : ℤ) * (p ^ (i - m) : ℤ) = (p ^ i : ℤ) := fun i hi => by
    rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hi).1]
  have hsum_ico : ∑ i ∈ Finset.Ico m (m + k),
      Finsupp.single i (((p ^ m : ℕ) : ℤ) * (p ^ (i - m) : ℤ)) =
      ∑ i ∈ Finset.Ico m (m + k), Finsupp.single i (p ^ i : ℤ) :=
    Finset.sum_congr rfl fun i hi => congrArg (Finsupp.single i) (hterm i hi)
  rw [hsum_ico]
  have hsplit : (∑ i ∈ Finset.range m, Finsupp.single i (p ^ i : ℤ)) +
      (∑ i ∈ Finset.Ico m (m + k), Finsupp.single i (p ^ i : ℤ)) =
      ∑ i ∈ Finset.range (m + k), Finsupp.single i (p ^ i : ℤ) :=
    Finset.sum_range_add_sum_Ico _ (by omega : m ≤ m + k)
  rw [hsplit, ← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ m + k),
    QuotientAddGroup.mk_add, eq_comm, add_eq_left, QuotientAddGroup.eq_zero_iff]
  refine ⟨∑ i ∈ Finset.Ico k (m + k), Finsupp.single i (p ^ (i - k) : ℤ), ?_⟩
  change p ^ k • (∑ i ∈ Finset.Ico k (m + k), Finsupp.single i (p ^ (i - k) : ℤ)) = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finsupp.smul_single, nsmul_eq_mul, Nat.cast_pow, ← pow_add,
    Nat.add_sub_of_le (Finset.mem_Ico.mp hi).1]

lemma sharpnessZ_not_mem_range {p : ℕ} (hp : p.Prime) :
    sharpnessZ p ∉ (sharpnessPhi p).range := by
  rintro ⟨a, ha⟩
  obtain ⟨v₁, hv₁⟩ := QuotientAddGroup.mk_surjective (a.1 1)
  let N : ℕ := v₁.support.sup id + 1
  have hv₁_N : v₁ N = 0 := by
    by_contra hnz
    have hle : N ≤ v₁.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hnz)
    omega
  obtain ⟨vN, hvN⟩ := QuotientAddGroup.mk_surjective (a.1 (N + 1))
  have hvN_1 : QuotientAddGroup.mk vN = a.1 1 :=
    pQuotTransition_iter_eq a (Nat.succ_pos N) hvN
  have hdiff1 : vN - v₁ ∈ pPowSubgroup p 1 (ℕ →₀ ℤ) := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero, hvN_1, hv₁]
  rcases hdiff1 with ⟨d₁, hd₁⟩
  have hd₁' : p • d₁ = vN - v₁ := by
    simpa only [nsmulAddMonoidHom_apply, pow_one] using hd₁
  have hp_dvd_vN : (p : ℤ) ∣ vN N := by
    have h1 := congrFun (congrArg DFunLike.coe hd₁') N
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_sub,
      Pi.sub_apply, hv₁_N, sub_zero] at h1
    exact ⟨d₁ N, h1.symm⟩
  have haN : sharpnessPhiLevel p (N + 1) (a.1 (N + 1)) = (sharpnessZ p).1 (N + 1) :=
    congrFun (congrArg Subtype.val ha) (N + 1)
  rw [← hvN, sharpnessPhiLevel_mk] at haN
  have hdiffN : sharpnessFM p vN - ∑ i ∈ Finset.range (N + 1), Finsupp.single i (p ^ i : ℤ) ∈
      pPowSubgroup p (N + 1) (ℕ →₀ ℤ) := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
    exact haN
  rcases hdiffN with ⟨dN, hdN⟩
  have hdN' : p ^ (N + 1) • dN =
      sharpnessFM p vN - ∑ i ∈ Finset.range (N + 1), Finsupp.single i (p ^ i : ℤ) := by
    simpa only [nsmulAddMonoidHom_apply] using hdN
  have hevalN := congrFun (congrArg DFunLike.coe hdN') N
  simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_sub, Pi.sub_apply,
    sharpnessFM_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at hevalN
  have hsumN : (∑ i ∈ Finset.range (N + 1), if i = N then (p ^ i : ℤ) else 0) = (p ^ N : ℤ) := by
    rw [Finset.sum_eq_single N]
    · rw [if_pos rfl]
    · intro i _ hne; rw [if_neg hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  rw [hsumN, Nat.cast_pow] at hevalN
  rcases hp_dvd_vN with ⟨t, ht⟩
  have hdvd_pN : (p ^ (N + 1) : ℤ) ∣ (p ^ N : ℤ) := by
    refine ⟨t - dN N, ?_⟩
    have h1 : (p ^ N : ℤ) = (p ^ N : ℤ) * vN N - (p ^ (N + 1) : ℤ) * dN N := by linarith
    rw [ht] at h1
    calc
      (p ^ N : ℤ) = (p ^ N : ℤ) * ((p : ℤ) * t) - (p ^ (N + 1) : ℤ) * dN N := h1
      _ = (p ^ (N + 1) : ℤ) * (t - dN N) := by rw [pow_succ]; ring
  have hdvd_nat : p ^ (N + 1) ∣ p ^ N := Int.ofNat_dvd.mp hdvd_pN
  have hle : p ^ (N + 1) ≤ p ^ N := Nat.le_of_dvd (pow_pos hp.pos N) hdvd_nat
  have hlt : p ^ N < p ^ (N + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self N)
  omega

lemma exists_non_injective_derivedPComplete {p : ℕ} (hp : p.Prime)
    {K : Type v} [Field K] [CharP K p] :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsDerivedPComplete p G ∧ ¬ Function.Injective (canonicalGrouplike K G) := by
  let A := ClassicalPCompletion p (ℕ →₀ ℤ)
  have hA : IsDerivedPComplete p A := classicalPCompletion_isDerivedPComplete p (ℕ →₀ ℤ)
  let G := A ⧸ (sharpnessPhi p).range
  have hG : IsDerivedPComplete p G := isDerivedPComplete_quotient hA hA (sharpnessPhi p)
  let gz : G := QuotientAddGroup.mk (sharpnessZ p)
  have hgz_div : ∀ m : ℕ, gz ∈ pPowSubgroup p m G := by
    intro m
    let z_lo : A := toClassicalPCompletion p (ℕ →₀ ℤ)
      (∑ i ∈ Finset.range m, Finsupp.single i (1 : ℤ))
    refine ⟨QuotientAddGroup.mk (sharpnessW p m), ?_⟩
    change p ^ m • (QuotientAddGroup.mk (sharpnessW p m) : G) = QuotientAddGroup.mk (sharpnessZ p)
    have hzero : (QuotientAddGroup.mk (sharpnessPhi p z_lo) : G) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := (sharpnessPhi p).range) (sharpnessPhi p z_lo)).mpr
        ⟨z_lo, rfl⟩
    rw [sharpnessZ_eq p m, QuotientAddGroup.mk_add, hzero, zero_add,
      QuotientAddGroup.mk_nsmul]
  have hgz_ne : gz ≠ 0 := fun h0 =>
    sharpnessZ_not_mem_range hp ((QuotientAddGroup.eq_zero_iff (sharpnessZ p)).mp h0)
  have hcan_eq : canonicalGrouplike K G gz = canonicalGrouplike K G 0 := by
    apply Subtype.ext; funext n
    change Ideal.Quotient.mk (augIdeal K G ^ n) (AddMonoidAlgebra.single gz 1) =
      Ideal.Quotient.mk (augIdeal K G ^ n) (AddMonoidAlgebra.single 0 1)
    rw [Ideal.Quotient.eq]
    have hle_pow : n ≤ p ^ n :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_left hp.two_le n)
    have hdiff : gz - 0 ∈ pPowSubgroup p n G := by rw [sub_zero]; exact hgz_div n
    exact Ideal.pow_le_pow_right hle_pow (single_sub_single_mem_augIdeal_pow hp n hdiff)
  refine ⟨G, inferInstance, hG, fun hinj => hgz_ne (hinj hcan_eq)⟩

end Sharpness

end OMA.P_mo_395198

theorem OMA.solution : type_of% @OMA.S_mo_395198.main := by
  refine ⟨?_, ?_⟩
  · intro p hp G _ hcomp K _
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨OMA.P_mo_395198.isGrouplike_one,
        fun _ _ hu hv => OMA.P_mo_395198.isGrouplike_mul hu hv,
        fun _ hu => OMA.P_mo_395198.exists_grouplike_inv hu,
        fun g => OMA.P_mo_395198.isGrouplike_canonical g⟩
    · intro hchar
      let : CharP K p := hchar
      exact OMA.P_mo_395198.charP_grouplike_equiv hp
    · intro ℓ hℓ hne hchar u
      let : CharP K ℓ := hchar
      exact ⟨OMA.P_mo_395198.grouplike_eq_one_of_char_ne hp hℓ hne hcomp u,
        fun h => h ▸ OMA.P_mo_395198.isGrouplike_one⟩
    · intro hcz
      let : CharZero K := hcz
      exact OMA.P_mo_395198.charZero_grouplike_equiv
  · intro p hp K _ hchar
    let : CharP K p := hchar
    exact OMA.P_mo_395198.exists_non_injective_derivedPComplete hp
