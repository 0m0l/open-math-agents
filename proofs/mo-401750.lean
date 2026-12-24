import OMAStatements.S_mo_401750
import Mathlib

namespace Mo401750Proof

open OMA.S_mo_401750
open scoped Pointwise

universe u v

-- Section 1: Generic polynomial maps and vanishing ideals

def coords {S : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) S) : Fin n × Fin n → S :=
  fun ij => A ij.1 ij.2

lemma mem_affinePoints_iff {k : Type u} [Field k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)} {R : Type v} [CommRing R] [Algebra k R]
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ affinePoints S R ↔
      ∀ p : MvPolynomial (Fin n × Fin n) k,
        (∀ M ∈ S, MvPolynomial.eval (coords M) p = 0) →
        MvPolynomial.eval₂ (algebraMap k R) (coords A) p = 0 := by
  simp only [affinePoints, Set.mem_setOf_eq, MvPolynomial.mem_vanishingIdeal_iff,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

lemma affinePoints_mono {k : Type u} [Field k] {n : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) k)} (h : S₁ ⊆ S₂)
    (R : Type v) [CommRing R] [Algebra k R] :
    affinePoints S₁ R ⊆ affinePoints S₂ R := by
  intro A hA
  rw [mem_affinePoints_iff] at hA ⊢
  intro p hp
  exact hA p (fun M hM => hp M (h hM))

lemma eval_comp_polyMap {k : Type u} [Field k] {n : ℕ}
    {R : Type v} [CommRing R] [Algebra k R]
    (P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k))
    (p : MvPolynomial (Fin n × Fin n) k) (A : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval₂ (algebraMap k R) (coords A) (MvPolynomial.aeval (coords P) p) =
      MvPolynomial.eval₂ (algebraMap k R)
        (coords ((MvPolynomial.eval₂Hom (algebraMap k R) (coords A)).mapMatrix P)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, hp]
    simp [coords, RingHom.mapMatrix_apply, Matrix.map_apply]

lemma affinePoints_image_polyMap {k : Type u} [Field k] {n : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) k)}
    (P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k))
    (hmap : ∀ M ∈ S₁, (MvPolynomial.eval₂Hom (RingHom.id k) (coords M)).mapMatrix P ∈ S₂)
    {R : Type v} [CommRing R] [Algebra k R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∈ affinePoints S₁ R) :
    (MvPolynomial.eval₂Hom (algebraMap k R) (coords A)).mapMatrix P ∈ affinePoints S₂ R := by
  rw [mem_affinePoints_iff] at hA ⊢
  intro p hp
  rw [← eval_comp_polyMap]
  apply hA (MvPolynomial.aeval (coords P) p)
  intro M hM
  have h1 := eval_comp_polyMap (k := k) (R := k) P p M
  change MvPolynomial.eval₂ (algebraMap k k) (coords M) (MvPolynomial.aeval (coords P) p) = 0
  rw [h1]
  exact hp _ (hmap M hM)

-- Easy inclusion: affinePoints S1 R * affinePoints S2 R ⊆ affinePoints (S1 * S2) R

lemma eval₂_sum_eq_zero_of_forall_eval {k : Type u} [Field k]
    {σ τ : Type*} {U : Set (σ → k)} {V : Set (τ → k)}
    (q : MvPolynomial (σ ⊕ τ) k)
    (hq : ∀ x ∈ U, ∀ y ∈ V, MvPolynomial.eval (Sum.elim x y) q = 0)
    {R : Type v} [CommRing R] [Algebra k R]
    {a : σ → R} {b : τ → R}
    (ha : ∀ p ∈ MvPolynomial.vanishingIdeal k U, MvPolynomial.eval₂ (algebraMap k R) a p = 0)
    (hb : ∀ p ∈ MvPolynomial.vanishingIdeal k V, MvPolynomial.eval₂ (algebraMap k R) b p = 0) :
    MvPolynomial.eval₂ (algebraMap k R) (Sum.elim a b) q = 0 := by
  let f : ((σ ⊕ τ) →₀ ℕ) → MvPolynomial σ k := fun d =>
    MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) 1
  let g : ((σ ⊕ τ) →₀ ℕ) → MvPolynomial τ k := fun d =>
    MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn) (q.coeff d)
  have hq_decomp : q = ∑ d ∈ q.support, MvPolynomial.rename Sum.inl (f d) * MvPolynomial.rename Sum.inr (g d) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp only [f, g, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, one_mul]
    apply congrArg (fun e => MvPolynomial.monomial e (q.coeff d))
    apply Finsupp.ext
    intro x
    cases x with
    | inl s =>
      simp [Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_notin_range (f := Sum.inr)]
    | inr t =>
      simp [Finsupp.mapDomain_apply Sum.inr_injective,
        Finsupp.mapDomain_notin_range (f := Sum.inl)]
  let I_U := MvPolynomial.vanishingIdeal k U
  let Q_U := MvPolynomial σ k ⧸ I_U
  let mkQ : MvPolynomial σ k →ₐ[k] Q_U := Ideal.Quotient.mkₐ k I_U
  let W : Submodule k Q_U := Submodule.span k (Set.range (fun d : q.support => mkQ (f d.1)))
  have : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range _)
  let r := Module.finrank k W
  let bW : Module.Basis (Fin r) k W := Module.finBasis k W
  have hlift : ∀ j : Fin r, ∃ u : MvPolynomial σ k, mkQ u = (bW j).1 :=
    fun j => Ideal.Quotient.mk_surjective (bW j).1
  choose u hu using hlift
  let c : q.support → Fin r → k := fun d j =>
    bW.repr ⟨mkQ (f d.1), Submodule.subset_span ⟨d, rfl⟩⟩ j
  have hf_mod : ∀ d : q.support, f d.1 - ∑ j : Fin r, MvPolynomial.C (c d j) * u j ∈ I_U := by
    intro d
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mkQ (f d.1 - ∑ j : Fin r, MvPolynomial.C (c d j) * u j) = 0
    rw [map_sub, map_sum]
    have hterm : ∀ j : Fin r, mkQ (MvPolynomial.C (c d j) * u j) = c d j • (bW j).1 := by
      intro j
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, hu j]
    simp_rw [hterm]
    have hrepr : ∑ j : Fin r, c d j • (bW j).1 = mkQ (f d.1) := by
      have h1 := bW.sum_repr ⟨mkQ (f d.1), Submodule.subset_span ⟨d, rfl⟩⟩
      have h2 : (∑ j : Fin r, c d j • bW j).1 = mkQ (f d.1) := congrArg Subtype.val h1
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      exact h2
    rw [hrepr, sub_self]
  let v : Fin r → MvPolynomial τ k := fun j =>
    ∑ d : q.support, MvPolynomial.C (c d j) * g d.1
  have hv_mem : ∀ j : Fin r, v j ∈ MvPolynomial.vanishingIdeal k V := by
    intro j
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hlin : ∑ j' : Fin r, MvPolynomial.C (MvPolynomial.eval y (v j')) * u j' ∈ I_U := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      have hqxy : MvPolynomial.eval (Sum.elim x y) q = 0 := hq x hx y hy
      rw [hq_decomp, map_sum] at hqxy
      have hfx : ∀ d : q.support,
          MvPolynomial.eval x (f d.1) = ∑ j' : Fin r, c d j' * MvPolynomial.eval x (u j') := by
        intro d
        have hmem := (MvPolynomial.mem_vanishingIdeal_iff.mp (hf_mod d)) x hx
        simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Algebra.algebraMap_self, RingHom.id_apply,
          sub_eq_zero] at hmem
        exact hmem
      change MvPolynomial.eval x (∑ j' : Fin r, MvPolynomial.C (MvPolynomial.eval y (v j')) * u j') = 0
      have hcalc : MvPolynomial.eval x (∑ j' : Fin r, MvPolynomial.C (MvPolynomial.eval y (v j')) * u j') =
          ∑ d ∈ q.support, MvPolynomial.eval (Sum.elim x y)
            (MvPolynomial.rename Sum.inl (f d) * MvPolynomial.rename Sum.inr (g d)) := by
        simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename,
          Function.comp_def, Sum.elim_inl, Sum.elim_inr, v]
        rw [← Finset.sum_attach (s := q.support)]
        simp_rw [hfx, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j' _ => ?_)
        refine Finset.sum_congr rfl (fun d _ => ?_)
        ring
      rw [hcalc, hqxy]
    have hq0 : mkQ (∑ j' : Fin r, MvPolynomial.C (MvPolynomial.eval y (v j')) * u j') = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hlin
    rw [map_sum] at hq0
    have hterm : ∀ j' : Fin r,
        mkQ (MvPolynomial.C (MvPolynomial.eval y (v j')) * u j') =
          MvPolynomial.eval y (v j') • (bW j').1 := by
      intro j'
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, hu j']
    simp_rw [hterm] at hq0
    have hcomb : ∑ j' : Fin r, MvPolynomial.eval y (v j') • bW j' = 0 := by
      apply Subtype.ext
      simpa [AddSubmonoidClass.coe_finset_sum] using hq0
    change MvPolynomial.eval y (v j) = 0
    exact Fintype.linearIndependent_iff.mp bW.linearIndependent
      (fun j' => MvPolynomial.eval y (v j')) hcomb j
  rw [hq_decomp, MvPolynomial.eval₂_sum]
  have hfa : ∀ d : q.support,
      MvPolynomial.eval₂ (algebraMap k R) a (f d.1) =
        ∑ j : Fin r, algebraMap k R (c d j) * MvPolynomial.eval₂ (algebraMap k R) a (u j) := by
    intro d
    have h0 := ha _ (hf_mod d)
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, sub_eq_zero] at h0
    exact h0
  rw [← Finset.sum_attach (s := q.support)]
  have hstep : ∑ d ∈ q.support.attach,
      MvPolynomial.eval₂ (algebraMap k R) (Sum.elim a b)
        (MvPolynomial.rename Sum.inl (f d.1) * MvPolynomial.rename Sum.inr (g d.1)) =
      ∑ j : Fin r, MvPolynomial.eval₂ (algebraMap k R) a (u j) *
        MvPolynomial.eval₂ (algebraMap k R) b (v j) := by
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_rename, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr]
    simp_rw [hfa, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [v, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  rw [hstep]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [hb (v j) (hv_mem j), mul_zero]

lemma eval₂_mulSub {k : Type u} [Field k] {n : ℕ}
    {S : Type*} [CommRing S] [Algebra k S] (X Y : Matrix (Fin n) (Fin n) S)
    (r : MvPolynomial (Fin n × Fin n) k) :
    let mulSub : (Fin n × Fin n) → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) k :=
      fun ij => ∑ l : Fin n, MvPolynomial.X (Sum.inl (ij.1, l)) * MvPolynomial.X (Sum.inr (l, ij.2))
    MvPolynomial.eval₂ (algebraMap k S) (Sum.elim (coords X) (coords Y)) (MvPolynomial.aeval mulSub r) =
      MvPolynomial.eval₂ (algebraMap k S) (coords (X * Y)) r := by
  intro mulSub
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, h₁, h₂]
  | mul_X p₁ ij h₁ =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, h₁]
    congr 1
    simp [mulSub, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, coords, Matrix.mul_apply]

lemma mul_subset_affinePoints_mul {k : Type u} [Field k] {n : ℕ}
    (S₁ S₂ : Set (Matrix (Fin n) (Fin n) k))
    (R : Type v) [CommRing R] [Algebra k R] :
    affinePoints S₁ R * affinePoints S₂ R ⊆ affinePoints (S₁ * S₂) R := by
  rintro C ⟨A, hA, B, hB, rfl⟩
  rw [mem_affinePoints_iff]
  intro p hp
  let mulSub : (Fin n × Fin n) → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) k :=
    fun ij => ∑ l : Fin n, MvPolynomial.X (Sum.inl (ij.1, l)) * MvPolynomial.X (Sum.inr (l, ij.2))
  let q : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) k := MvPolynomial.aeval mulSub p
  change MvPolynomial.eval₂ (algebraMap k R) (coords (A * B)) p = 0
  rw [← eval₂_mulSub A B p]
  apply eval₂_sum_eq_zero_of_forall_eval (U := coords '' S₁) (V := coords '' S₂) q
  · rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩
    have h1 := eval₂_mulSub (k := k) M₁ M₂ p
    have h2 : MvPolynomial.eval (Sum.elim (coords M₁) (coords M₂)) q =
        MvPolynomial.eval₂ (algebraMap k k) (Sum.elim (coords M₁) (coords M₂)) q := rfl
    rw [h2, h1]
    exact hp (M₁ * M₂) ⟨M₁, hM₁, M₂, hM₂, rfl⟩
  · exact hA
  · exact hB

-- Section 2: Nilpotent matrices, expM, logM, and polynomial identities

lemma pow_eq_zero_of_isNilpotent {k : Type u} [Field k] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) k) (hA : IsNilpotent A) : A ^ n = 0 := by
  rcases hA with ⟨N, hN⟩
  let f : Module.End k (Fin n → k) := Matrix.toLinAlgEquiv' A
  have hfN : f ^ N = 0 := by
    rw [← map_pow, hN, map_zero]
  have hmono : ∀ m : ℕ, LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ (m + 1)) := by
    intro m v hv
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', Module.End.mul_apply, hv, map_zero]
  have hstab : ∀ m : ℕ, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) →
      ∀ r : ℕ, LinearMap.ker (f ^ (m + r)) = LinearMap.ker (f ^ m) := by
    intro m heq r
    induction r with
    | zero => simp
    | succ r ih =>
      apply le_antisymm
      · intro v hv
        have h1 : f v ∈ LinearMap.ker (f ^ (m + r)) := by
          simp only [LinearMap.mem_ker] at hv ⊢
          rw [← Module.End.mul_apply, ← pow_succ, show m + r + 1 = m + (r + 1) by omega]
          exact hv
        rw [ih] at h1
        have h2 : v ∈ LinearMap.ker (f ^ (m + 1)) := by
          simp only [LinearMap.mem_ker] at h1 ⊢
          rwa [pow_succ, Module.End.mul_apply]
        rwa [← heq] at h2
      · rw [← ih]
        exact hmono (m + r)
  have hfn : f ^ n = 0 := by
    by_cases hstrict : ∀ m < n, LinearMap.ker (f ^ m) < LinearMap.ker (f ^ (m + 1))
    · have hdim : ∀ m ≤ n, m ≤ Module.finrank k (LinearMap.ker (f ^ m)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict m (by omega))
          have := ih (by omega)
          omega
      have htop : LinearMap.ker (f ^ n) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (le_antisymm (Submodule.finrank_le _)
            (by simpa [Module.finrank_fin_fun] using hdim n (le_refl n)))
      apply LinearMap.ext; intro v
      have : v ∈ LinearMap.ker (f ^ n) := by rw [htop]; trivial
      simpa using this
    · push Not at hstrict
      rcases hstrict with ⟨m, hm, hnotlt⟩
      have heq : LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) :=
        eq_of_le_of_not_lt (hmono m) hnotlt
      have htop : LinearMap.ker (f ^ m) = ⊤ := by
        have hbig := hstab m heq N
        have h0 : f ^ (m + N) = 0 := by rw [pow_add, hfN, mul_zero]
        rw [h0, LinearMap.ker_zero] at hbig
        exact hbig.symm
      have hfm : f ^ m = 0 := by
        apply LinearMap.ext; intro v
        have : v ∈ LinearMap.ker (f ^ m) := by rw [htop]; trivial
        simpa using this
      have hsplit : f ^ n = f ^ m * f ^ (n - m) := by
        rw [← pow_add, show m + (n - m) = n by omega]
      rw [hsplit, hfm, zero_mul]
  have hlin : Matrix.toLinAlgEquiv' (A ^ n) = 0 := by rwa [map_pow]
  exact Matrix.toLinAlgEquiv'.injective (by simpa using hlin)

noncomputable def expPoly1 (k : Type u) [Field k] (n : ℕ) : Polynomial k :=
  ∑ j ∈ Finset.range n, Polynomial.C ((j.factorial : k)⁻¹) * Polynomial.X ^ j

noncomputable def logPoly1 (k : Type u) [Field k] (n : ℕ) : Polynomial k :=
  ∑ j ∈ Finset.Ico 1 n, Polynomial.C ((-1 : k) ^ (j - 1) / (j : k)) * Polynomial.X ^ j

lemma expPoly1_coeff {k : Type u} [Field k] (n j : ℕ) :
    (expPoly1 k n).coeff j = if j < n then (j.factorial : k)⁻¹ else 0 := by
  simp only [expPoly1, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : j < n
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    have : b ≠ j := fun h => hj (h ▸ Finset.mem_range.mp hb)
    simp [Ne.symm this]

lemma logPoly1_coeff {k : Type u} [Field k] (n j : ℕ) :
    (logPoly1 k n).coeff j = if 1 ≤ j ∧ j < n then (-1 : k) ^ (j - 1) / (j : k) else 0 := by
  simp only [logPoly1, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hj : 1 ≤ j ∧ j < n
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro h; exact absurd (Finset.mem_Ico.mpr hj) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    have : b ≠ j := fun h => hj (h ▸ Finset.mem_Ico.mp hb)
    simp [Ne.symm this]

lemma X_pow_dvd_iff_coeff_eq_zero {k : Type u} [Field k] (m : ℕ) (p : Polynomial k) :
    Polynomial.X ^ m ∣ p ↔ ∀ j < m, p.coeff j = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ j hj
    rw [Polynomial.coeff_X_pow_mul']
    exact if_neg (not_le.mpr hj)
  · intro h
    rw [Polynomial.X_pow_dvd_iff]
    exact h

lemma expPoly1_derivative {k : Type u} [Field k] [CharZero k] (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.derivative (expPoly1 k n) = expPoly1 k (n - 1) := by
  ext j
  rw [Polynomial.coeff_derivative, expPoly1_coeff, expPoly1_coeff]
  by_cases hj : j < n - 1
  · rw [if_pos (by omega), if_pos hj]
    have hfac : ((j + 1).factorial : k) = ((j : k) + 1) * (j.factorial : k) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hj1 : ((j : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hfj : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [hfac]
    field_simp [hj1, hfj]
  · rw [if_neg hj]
    by_cases hj2 : j + 1 < n
    · omega
    · rw [if_neg hj2, zero_mul]

lemma logPoly1_derivative_mul {k : Type u} [Field k] [CharZero k] (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X ^ (n - 1) ∣ (1 + Polynomial.X) * Polynomial.derivative (logPoly1 k n) - 1 := by
  rw [X_pow_dvd_iff_coeff_eq_zero]
  intro j hj
  have hdl : ∀ m < n - 1, (Polynomial.derivative (logPoly1 k n)).coeff m = (-1 : k) ^ m := by
    intro m hm
    rw [Polynomial.coeff_derivative, logPoly1_coeff, if_pos ⟨by omega, by omega⟩]
    have hm1 : ((m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hm1]
  rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add]
  cases j with
  | zero =>
    simp [hdl 0 (by omega)]
  | succ m =>
    rw [Polynomial.coeff_X_mul]
    simp only [Polynomial.coeff_one, Nat.succ_ne_zero, if_false, sub_zero, hdl (m + 1) hj,
      hdl m (by omega), pow_succ]
    ring

lemma coeff_of_one_add_X_mul_deriv {k : Type u} [Field k] [CharZero k] (n : ℕ) (hn : 1 ≤ n)
    (F : Polynomial k) (hF0 : F.coeff 0 = 1)
    (hdiff : Polynomial.X ^ (n - 1) ∣ (1 + Polynomial.X) * Polynomial.derivative F - F) :
    Polynomial.X ^ n ∣ F - (1 + Polynomial.X) := by
  rw [X_pow_dvd_iff_coeff_eq_zero] at hdiff ⊢
  have hFcoeff : ∀ m < n, F.coeff m = if m = 0 then 1 else if m = 1 then 1 else 0 := by
    intro m hm
    induction m with
    | zero => simpa using hF0
    | succ m ih =>
      have hstep := hdiff m (by omega)
      rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add] at hstep
      have hm1 : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      cases m with
      | zero =>
        rw [Polynomial.coeff_derivative, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
          zero_mul, add_zero, hF0] at hstep
        simp only [Nat.zero_add, Nat.cast_zero, zero_add, mul_one, sub_eq_zero] at hstep
        simp [hstep]
      | succ m' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hstep
        have ih' := ih (by omega)
        have hstep' : F.coeff (m' + 1 + 1) * ((m' + 1 + 1 : ℕ) : k) +
            F.coeff (m' + 1) * ((m' + 1 : ℕ) : k) - F.coeff (m' + 1) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using hstep
        have hmul0 : ((m' + 1 + 1 : ℕ) : k) * F.coeff (m' + 1 + 1) =
            (1 - ((m' + 1 : ℕ) : k)) * F.coeff (m' + 1) := by
          have h1 : F.coeff (m' + 1 + 1) * ((m' + 1 + 1 : ℕ) : k) +
              F.coeff (m' + 1) * ((m' + 1 : ℕ) : k) = F.coeff (m' + 1) := sub_eq_zero.mp hstep'
          linear_combination h1
        cases m' with
        | zero =>
          simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul] at hmul0
          have h0 := (mul_eq_zero.mp hmul0).resolve_left hm1
          simp [h0]
        | succ m'' =>
          have hne0 : ¬ (m'' + 1 + 1 = 0) := by omega
          have hne1 : ¬ (m'' + 1 + 1 = 1) := by omega
          simp only [hne0, hne1, if_false] at ih'
          rw [ih', mul_zero] at hmul0
          have h0 := (mul_eq_zero.mp hmul0).resolve_left hm1
          simp [h0]
  intro j hj
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, hFcoeff j hj]
  cases j with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m' => simp

lemma poly_decomp_helper {k : Type u} [Field k] (X A B C D : Polynomial k) (h : D = B * C) :
    (1 + X) * D - A = (1 + X) * (B - A) * C + A * ((1 + X) * C - 1) := by
  rw [h]; ring

lemma expPoly1_comp_logPoly1 {k : Type u} [Field k] [CharZero k] (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X ^ n ∣ (expPoly1 k n).comp (logPoly1 k n) - (1 + Polynomial.X) := by
  set E := expPoly1 k n
  set L := logPoly1 k n
  set F := E.comp L
  have hlog0 : Polynomial.X ∣ L := by
    rw [Polynomial.X_dvd_iff]; simp [L, logPoly1_coeff]
  have hF0 : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    have hl0 : L.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [L, logPoly1_coeff]
    rw [hl0, ← Polynomial.coeff_zero_eq_eval_zero]
    simp [E, expPoly1_coeff, show 0 < n by omega]
  have hsub_exp : expPoly1 k (n - 1) - E =
      -(Polynomial.C (((n - 1).factorial : k)⁻¹) * Polynomial.X ^ (n - 1)) := by
    apply Polynomial.ext; intro j
    rw [Polynomial.coeff_sub, expPoly1_coeff, show E.coeff j = _ from expPoly1_coeff n j,
      Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < n - 1
    · have hne : j ≠ n - 1 := by omega
      simp [hj, show j < n by omega, hne]
    · by_cases hjeq : j = n - 1
      · subst hjeq; simp [show n - 1 < n by omega]
      · have : ¬ j < n := by omega
        simp [hj, this, hjeq]
  apply coeff_of_one_add_X_mul_deriv n hn F hF0
  have hchain : Polynomial.derivative F =
      (Polynomial.derivative E).comp L * Polynomial.derivative L :=
    (Polynomial.derivative_comp E L).trans (mul_comm _ _)
  have hde : Polynomial.X ^ (n - 1) ∣ ((Polynomial.derivative E).comp L - F) := by
    have hed : Polynomial.derivative E = expPoly1 k (n - 1) := expPoly1_derivative n hn
    rw [hed, show (expPoly1 k (n - 1)).comp L - F = (expPoly1 k (n - 1) - E).comp L by
      rw [Polynomial.sub_comp], hsub_exp]
    have hcomp_eq : (-(Polynomial.C (((n - 1).factorial : k)⁻¹) * Polynomial.X ^ (n - 1))).comp L =
        -(Polynomial.C (((n - 1).factorial : k)⁻¹) * L ^ (n - 1)) := by
      rw [Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
    rw [hcomp_eq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hlog0 (n - 1)) _)
  have hlogd : Polynomial.X ^ (n - 1) ∣ (1 + Polynomial.X) * Polynomial.derivative L - 1 :=
    logPoly1_derivative_mul n hn
  have hstep := poly_decomp_helper Polynomial.X F ((Polynomial.derivative E).comp L)
    (Polynomial.derivative L) (Polynomial.derivative F) hchain
  rw [hstep]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hde _) _) (dvd_mul_of_dvd_right hlogd _)

lemma logPoly1_comp_expPoly1 {k : Type u} [Field k] [CharZero k] (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.X ^ n ∣ (logPoly1 k n).comp (expPoly1 k n - 1) - Polynomial.X := by
  set G := (logPoly1 k n).comp (expPoly1 k n - 1)
  have hexp0 : Polynomial.X ∣ expPoly1 k n - 1 := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, expPoly1_coeff, if_pos (by omega)]
    simp
  have hG0 : G.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    have he0 : (expPoly1 k n - 1).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_sub, expPoly1_coeff, if_pos (by omega)]
      simp
    rw [he0, ← Polynomial.coeff_zero_eq_eval_zero, logPoly1_coeff]; simp
  have hdiff_G : Polynomial.X ^ (n - 1) ∣ Polynomial.derivative G - 1 := by
    have hchain : Polynomial.derivative G =
        (Polynomial.derivative (logPoly1 k n)).comp (expPoly1 k n - 1) *
          Polynomial.derivative (expPoly1 k n) := by
      rw [Polynomial.derivative_comp, map_sub, Polynomial.derivative_one, sub_zero, mul_comm]
    have hlogd : Polynomial.X ^ (n - 1) ∣
        expPoly1 k n * (Polynomial.derivative (logPoly1 k n)).comp (expPoly1 k n - 1) - 1 := by
      have h1 := logPoly1_derivative_mul (k := k) n hn
      rcases h1 with ⟨q, hq⟩
      have hcomp := congrArg (fun r => r.comp (expPoly1 k n - 1)) hq
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp,
        Polynomial.X_comp, Polynomial.pow_comp] at hcomp
      have hcancel : (1 : Polynomial k) + (expPoly1 k n - 1) = expPoly1 k n := by
        rw [add_comm, sub_add_cancel]
      rw [hcancel] at hcomp
      rw [hcomp]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hexp0 (n - 1)) _
    have hde : Polynomial.X ^ (n - 1) ∣ Polynomial.derivative (expPoly1 k n) - expPoly1 k n := by
      rw [expPoly1_derivative n hn]
      rw [X_pow_dvd_iff_coeff_eq_zero]
      intro j hj
      rw [Polynomial.coeff_sub, expPoly1_coeff, expPoly1_coeff, if_pos hj, if_pos (by omega),
        sub_self]
    have hdecomp : Polynomial.derivative G - 1 =
        (Polynomial.derivative (logPoly1 k n)).comp (expPoly1 k n - 1) *
          (Polynomial.derivative (expPoly1 k n) - expPoly1 k n) +
        (expPoly1 k n * (Polynomial.derivative (logPoly1 k n)).comp (expPoly1 k n - 1) - 1) := by
      rw [hchain]; ring
    rw [hdecomp]
    exact dvd_add (dvd_mul_of_dvd_right hde _) hlogd
  rw [X_pow_dvd_iff_coeff_eq_zero] at hdiff_G ⊢
  intro j hj
  cases j with
  | zero => simp [hG0]
  | succ m =>
    have h1 := hdiff_G m (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_one] at h1
    rw [Polynomial.coeff_sub, Polynomial.coeff_X]
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_zero, zero_add, mul_one, if_true, sub_eq_zero] at h1 ⊢
      exact h1
    | succ m' =>
      simp only [Nat.succ_ne_zero, if_false, sub_zero] at h1 ⊢
      have hm1' : ((m' + 1 : ℕ) : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' + 1)
      have h0 := (mul_eq_zero.mp h1).resolve_right hm1'
      have hne : ¬ (1 = m' + 1 + 1) := by omega
      simp [hne, h0]

-- Matrix expM and logM over any k-algebra S

noncomputable def expM {k : Type u} [Field k] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  ∑ j ∈ Finset.range n, (algebraMap k S ((j.factorial : k)⁻¹)) • U ^ j

noncomputable def logM {k : Type u} [Field k] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  ∑ j ∈ Finset.Ico 1 n, (algebraMap k S ((-1 : k) ^ (j - 1) / (j : k))) • (A - 1) ^ j

lemma mapMatrix_expM {k : Type u} [Field k] {S₁ S₂ : Type*}
    [CommRing S₁] [Algebra k S₁] [CommRing S₂] [Algebra k S₂] {n : ℕ}
    (f : S₁ →ₐ[k] S₂) (U : Matrix (Fin n) (Fin n) S₁) :
    f.toRingHom.mapMatrix (expM (k := k) U) = expM (k := k) (f.toRingHom.mapMatrix U) := by
  simp only [expM, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes]
  congr 1
  exact congrArg (fun M => M a b) (map_pow f.toRingHom.mapMatrix U j)

lemma mapMatrix_logM {k : Type u} [Field k] {S₁ S₂ : Type*}
    [CommRing S₁] [Algebra k S₁] [CommRing S₂] [Algebra k S₂] {n : ℕ}
    (f : S₁ →ₐ[k] S₂) (A : Matrix (Fin n) (Fin n) S₁) :
    f.toRingHom.mapMatrix (logM (k := k) A) = logM (k := k) (f.toRingHom.mapMatrix A) := by
  simp only [logM, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes]
  congr 1
  have hp : f.toRingHom.mapMatrix ((A - 1) ^ j) = (f.toRingHom.mapMatrix A - 1) ^ j := by
    rw [map_pow, map_sub, map_one]
  exact congrArg (fun M => M a b) hp

lemma expM_zero {k : Type u} [Field k] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ} (hn : 1 ≤ n) :
    expM (k := k) (0 : Matrix (Fin n) (Fin n) S) = 1 := by
  simp only [expM]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma logM_one {k : Type u} [Field k] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ} :
    logM (k := k) (1 : Matrix (Fin n) (Fin n) S) = 0 := by
  simp only [logM, sub_self]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  simp [zero_pow hj1]

lemma expM_eq_aeval {k : Type u} [Field k] {n : ℕ} (U : Matrix (Fin n) (Fin n) k) :
    expM (k := k) U = Polynomial.aeval U (expPoly1 k n) := by
  simp only [expM, expPoly1, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def]

lemma logM_eq_aeval {k : Type u} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    logM (k := k) A = Polynomial.aeval (A - 1) (logPoly1 k n) := by
  simp only [logM, logPoly1, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def]

lemma expM_logM {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) k) (hA : (A - 1) ^ n = 0) :
    expM (k := k) (logM (k := k) A) = A := by
  rw [expM_eq_aeval, logM_eq_aeval, ← Polynomial.aeval_comp]
  rcases expPoly1_comp_logPoly1 (k := k) n hn with ⟨q, hq⟩
  have h0 : Polynomial.aeval (A - 1) ((expPoly1 k n).comp (logPoly1 k n) - (1 + Polynomial.X)) = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X, hA, zero_mul]
  simp only [map_sub, map_add, map_one, Polynomial.aeval_X, sub_eq_zero] at h0
  rw [h0, add_sub_cancel]

lemma logM_expM {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) k) (hU : U ^ n = 0) :
    logM (k := k) (expM (k := k) U) = U := by
  rw [logM_eq_aeval, expM_eq_aeval]
  have hsub : Polynomial.aeval U (expPoly1 k n) - 1 = Polynomial.aeval U (expPoly1 k n - 1) := by
    simp
  rw [hsub, ← Polynomial.aeval_comp]
  rcases logPoly1_comp_expPoly1 (k := k) n hn with ⟨q, hq⟩
  have h0 : Polynomial.aeval U ((logPoly1 k n).comp (expPoly1 k n - 1) - Polynomial.X) = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X, hU, zero_mul]
  simpa [map_sub, Polynomial.aeval_X, sub_eq_zero] using h0

lemma logM_pow_n_eq_zero {k : Type u} [Field k] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) k) (hA : (A - 1) ^ n = 0) :
    (logM (k := k) A) ^ n = 0 := by
  rw [logM_eq_aeval]
  have hdvd : Polynomial.X ∣ logPoly1 k n := by
    rw [Polynomial.X_dvd_iff, logPoly1_coeff]; simp
  rcases hdvd with ⟨q, hq⟩
  rw [hq, ← map_pow, mul_pow, map_mul, map_pow, Polynomial.aeval_X, hA, zero_mul]

lemma expM_smul_mul {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {S : Type*} [CommRing S] [Algebra k S]
    (U : Matrix (Fin n) (Fin n) S) (hU : U ^ n = 0) (t s : S) :
    expM (k := k) (t • U) * expM (k := k) (s • U) = expM (k := k) ((t + s) • U) := by
  simp only [expM, smul_pow]
  rw [Finset.sum_mul]
  have hexp : ∀ a b : ℕ,
      ((algebraMap k S (a.factorial : k)⁻¹ • (t ^ a • U ^ a)) *
        (algebraMap k S (b.factorial : k)⁻¹ • (s ^ b • U ^ b))) =
      (algebraMap k S ((a.factorial : k)⁻¹ * (b.factorial : k)⁻¹) * t ^ a * s ^ b) • U ^ (a + b) := by
    intro a b
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← pow_add]
    simp only [smul_smul, map_mul]
    congr 1; ring
  simp_rw [Finset.mul_sum, hexp]
  have hvanish : ∀ m : ℕ, n ≤ m → U ^ m = 0 := by
    intro m hm; rw [show m = n + (m - n) by omega, pow_add, hU, zero_mul]
  have hprod : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      (algebraMap k S ((a.factorial : k)⁻¹ * (b.factorial : k)⁻¹) * t ^ a * s ^ b) • U ^ (a + b) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        (algebraMap k S ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) * t ^ p.1 * s ^ p.2) •
          U ^ (p.1 + p.2) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => ?_)
    have hge : n ≤ p.1 + p.2 := by
      simp only [Finset.mem_filter, not_and, not_lt] at hp
      exact hp ‹_›
    rw [hvanish _ hge, smul_zero]
  rw [hprod]
  have hbij : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
      (algebraMap k S ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) * t ^ p.1 * s ^ p.2) •
        U ^ (p.1 + p.2) =
      ∑ m ∈ Finset.range n,
        (∑ a ∈ Finset.range (m + 1),
          (algebraMap k S ((a.factorial : k)⁻¹ * ((m - a).factorial : k)⁻¹) * t ^ a * s ^ (m - a)) •
            U ^ m) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.1 + p.2, p.1⟩)
      (fun x => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨m, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ h
      simp only [Nat.add_sub_cancel_left]
    · rintro ⟨m, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · rintro ⟨a, b⟩ h
      simp only [Nat.add_sub_cancel_left]
  rw [hbij]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have hterm : ∀ a ∈ Finset.range (m + 1),
      algebraMap k S ((a.factorial : k)⁻¹ * ((m - a).factorial : k)⁻¹) * t ^ a * s ^ (m - a) =
      algebraMap k S ((m.factorial : k)⁻¹) * (t ^ a * s ^ (m - a) * (m.choose a : S)) := by
    intro a ha
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hchoose : (m.choose a : k) * (a.factorial : k) * ((m - a).factorial : k) = (m.factorial : k) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ham
    have hf1 : (a.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hf2 : ((m - a).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - a))
    have hfm : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hinv : (a.factorial : k)⁻¹ * ((m - a).factorial : k)⁻¹ = (m.factorial : k)⁻¹ * (m.choose a : k) := by
      apply mul_left_cancel₀ hfm
      conv_rhs => rw [← mul_assoc, mul_inv_cancel₀ hfm, one_mul]
      rw [← hchoose]
      field_simp [hf1, hf2]
    rw [hinv, map_mul, map_natCast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, add_pow]

lemma expM_nat_smul {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) k) (hU : U ^ n = 0) (m : ℕ) :
    expM (k := k) ((m : k) • U) = (expM (k := k) U) ^ m := by
  induction m with
  | zero => simp [expM_zero hn]
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ, ← ih, ← expM_smul_mul U hU (m : k) 1]
    simp

-- Section 3: Polynomial curves and Lie algebras of Zariski-closed unipotent subgroups

lemma eval_poly_matrix_eval₂ {k : Type u} [Field k] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (Polynomial k)) (p : MvPolynomial (Fin n × Fin n) k) (c : k) :
    (MvPolynomial.eval₂ Polynomial.C (coords P) p).eval c =
      MvPolynomial.eval (coords ((Polynomial.evalRingHom c).mapMatrix P)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, h₁, h₂]
  | mul_X p₁ ij h₁ =>
    rw [MvPolynomial.eval₂_mul, Polynomial.eval_mul, map_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval_X, h₁]
    rfl

lemma eval_poly_matrix_mem_of_nat {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : IsZariskiClosed S)
    (P : Matrix (Fin n) (Fin n) (Polynomial k))
    (hnat : ∀ m : ℕ, (Polynomial.evalRingHom (m : k)).mapMatrix P ∈ S) (t : k) :
    (Polynomial.evalRingHom t).mapMatrix P ∈ S := by
  rw [← hS, mem_affinePoints_iff]
  intro p hp
  let q : Polynomial k := MvPolynomial.eval₂ Polynomial.C (coords P) p
  have heval : ∀ c : k, q.eval c = MvPolynomial.eval (coords ((Polynomial.evalRingHom c).mapMatrix P)) p :=
    eval_poly_matrix_eval₂ P p
  have hinf : Set.Infinite {c : k | q.IsRoot c} := by
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → k)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨m, rfl⟩
    change q.eval (m : k) = 0
    rw [heval]
    exact hp _ (hnat m)
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hinf
  have hres := heval t
  rw [hq0, Polynomial.eval_zero] at hres
  simpa [Algebra.algebraMap_self] using hres.symm

lemma eval_poly_matrix_mem_zero_of_ne_zero {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : IsZariskiClosed S)
    (P : Matrix (Fin n) (Fin n) (Polynomial k))
    (hne : ∀ t : k, t ≠ 0 → (Polynomial.evalRingHom t).mapMatrix P ∈ S) :
    (Polynomial.evalRingHom 0).mapMatrix P ∈ S := by
  rw [← hS, mem_affinePoints_iff]
  intro p hp
  let q : Polynomial k := MvPolynomial.eval₂ Polynomial.C (coords P) p
  have heval : ∀ c : k, q.eval c = MvPolynomial.eval (coords ((Polynomial.evalRingHom c).mapMatrix P)) p :=
    eval_poly_matrix_eval₂ P p
  have hinf : Set.Infinite {c : k | q.IsRoot c} := by
    refine Set.Infinite.mono (s := Set.range (fun m : ℕ => ((m + 1 : ℕ) : k))) ?_
      (Set.infinite_range_of_injective (fun a b h => by
        have := Nat.cast_injective h; omega))
    rintro _ ⟨m, rfl⟩
    change q.eval ((m + 1 : ℕ) : k) = 0
    rw [heval]
    exact hp _ (hne _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q hinf
  have hres := heval 0
  rw [hq0, Polynomial.eval_zero] at hres
  simpa [Algebra.algebraMap_self] using hres.symm

lemma mem_subgroupMatrices_one {k : Type u} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    (1 : Matrix (Fin n) (Fin n) k) ∈ subgroupMatrices H :=
  ⟨1, rfl⟩

lemma mem_subgroupMatrices_mul {k : Type u} [Field k] {n : ℕ}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    {A B : Matrix (Fin n) (Fin n) k}
    (hA : A ∈ subgroupMatrices H) (hB : B ∈ subgroupMatrices H) :
    A * B ∈ subgroupMatrices H := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  exact ⟨a * b, rfl⟩

lemma mem_subgroupMatrices_pow {k : Type u} [Field k] {n : ℕ}
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    {A : Matrix (Fin n) (Fin n) k} (hA : A ∈ subgroupMatrices H) (m : ℕ) :
    A ^ m ∈ subgroupMatrices H := by
  induction m with
  | zero => exact mem_subgroupMatrices_one H
  | succ m ih => rw [pow_succ]; exact mem_subgroupMatrices_mul ih hA

lemma sub_one_pow_n_eq_zero {k : Type u} [Field k] {n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {A : Matrix (Fin n) (Fin n) k} (hA : A ∈ subgroupMatrices G) :
    (A - 1) ^ n = 0 := by
  rcases hA with ⟨g, rfl⟩
  exact pow_eq_zero_of_isNilpotent _ (hGunip g)

def lieSet {k : Type u} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Set (Matrix (Fin n) (Fin n) k) :=
  logM (k := k) '' subgroupMatrices H

lemma pow_n_eq_zero_of_mem_lieSet {k : Type u} [Field k] {n : ℕ}
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {U : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet H) :
    U ^ n = 0 := by
  rcases hU with ⟨A, ⟨h, rfl⟩, rfl⟩
  exact logM_pow_n_eq_zero _ (sub_one_pow_n_eq_zero hGunip ⟨⟨h.1, hH h.2⟩, rfl⟩)

lemma expM_mem_of_mem_lieSet {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {U : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet H) :
    expM (k := k) U ∈ subgroupMatrices H := by
  rcases hU with ⟨A, hA, rfl⟩
  have hG : A ∈ subgroupMatrices G := by
    rcases hA with ⟨h, rfl⟩; exact ⟨⟨h.1, hH h.2⟩, rfl⟩
  rwa [expM_logM hn A (sub_one_pow_n_eq_zero hGunip hG)]

lemma expM_smul_mem_subgroup {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hHclosed : IsZariskiClosed (subgroupMatrices H))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {U : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet H) (t : k) :
    expM (k := k) (t • U) ∈ subgroupMatrices H := by
  let P : Matrix (Fin n) (Fin n) (Polynomial k) :=
    expM (k := k) ((Polynomial.X : Polynomial k) • (Polynomial.C.mapMatrix U))
  have hP : ∀ c : k, (Polynomial.evalRingHom c).mapMatrix P = expM (k := k) (c • U) := by
    intro c
    have h1 := mapMatrix_expM (k := k) (Polynomial.aeval c)
      ((Polynomial.X : Polynomial k) • (Polynomial.C.mapMatrix U))
    change (Polynomial.aeval c).toRingHom.mapMatrix P = expM (k := k) (c • U)
    rw [h1]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul]
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← hP t]
  apply eval_poly_matrix_mem_of_nat hHclosed P
  intro m
  rw [hP (m : k), expM_nat_smul hn U (pow_n_eq_zero_of_mem_lieSet hH hGunip hU) m]
  exact mem_subgroupMatrices_pow (expM_mem_of_mem_lieSet hn hH hGunip hU) m

lemma smul_mem_lieSet {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hHclosed : IsZariskiClosed (subgroupMatrices H))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {U : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet H) (t : k) :
    t • U ∈ lieSet H := by
  refine ⟨expM (k := k) (t • U), expM_smul_mem_subgroup hn hH hHclosed hGunip hU t, ?_⟩
  rw [logM_expM hn]
  rw [smul_pow, pow_n_eq_zero_of_mem_lieSet hH hGunip hU, smul_zero]

lemma zero_mem_lieSet {k : Type u} [Field k] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    (0 : Matrix (Fin n) (Fin n) k) ∈ lieSet H :=
  ⟨1, mem_subgroupMatrices_one H, logM_one⟩

lemma add_mem_lieSet {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hHclosed : IsZariskiClosed (subgroupMatrices H))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {U V : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet H) (hV : V ∈ lieSet H) :
    U + V ∈ lieSet H := by
  by_cases hn1 : n = 1
  · subst hn1
    have hU0 : U = 0 := by simpa using pow_n_eq_zero_of_mem_lieSet hH hGunip hU
    have hV0 : V = 0 := by simpa using pow_n_eq_zero_of_mem_lieSet hH hGunip hV
    rw [hU0, hV0, add_zero]
    exact zero_mem_lieSet H
  · have hn2 : 2 ≤ n := by omega
    let Uc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix U
    let Vc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix V
    let E : Matrix (Fin n) (Fin n) (Polynomial k) :=
      expM (k := k) ((Polynomial.X : Polynomial k) • Uc) *
        expM (k := k) ((Polynomial.X : Polynomial k) • Vc)
    let L : Matrix (Fin n) (Fin n) (Polynomial k) := logM (k := k) E
    -- Extract Q = L / X entrywise using Polynomial.divX
    let Q : Matrix (Fin n) (Fin n) (Polynomial k) := Matrix.of (fun i j => (L i j).divX)
    have hE_mod : ∀ i j, Polynomial.X ^ 2 ∣
        (E - (1 + (Polynomial.X : Polynomial k) • (Uc + Vc))) i j := by
      have hexp_mod : ∀ (M : Matrix (Fin n) (Fin n) (Polynomial k)) i j,
          Polynomial.X ^ 2 ∣
            (expM (k := k) ((Polynomial.X : Polynomial k) • M) -
              (1 + (Polynomial.X : Polynomial k) • M)) i j := by
        intro M i j
        have hdecomp : expM (k := k) ((Polynomial.X : Polynomial k) • M) -
            (1 + (Polynomial.X : Polynomial k) • M) =
            ∑ m ∈ Finset.Ico 2 n,
              (algebraMap k (Polynomial k) ((m.factorial : k)⁻¹)) •
                ((Polynomial.X : Polynomial k) • M) ^ m := by
          simp only [expM]
          rw [show Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have h0 : (algebraMap k (Polynomial k) ((Nat.factorial 0 : k)⁻¹)) •
              ((Polynomial.X : Polynomial k) • M) ^ 0 = 1 := by simp
          have h1 : (algebraMap k (Polynomial k) ((Nat.factorial 1 : k)⁻¹)) •
              ((Polynomial.X : Polynomial k) • M) ^ 1 = (Polynomial.X : Polynomial k) • M := by simp
          rw [h0, h1]
          abel
        rw [hdecomp, Matrix.sum_apply]
        refine Finset.dvd_sum (fun m hm => ?_)
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hm2) _) _
      intro i j
      set R1 := expM (k := k) ((Polynomial.X : Polynomial k) • Uc) -
        (1 + (Polynomial.X : Polynomial k) • Uc)
      set R2 := expM (k := k) ((Polynomial.X : Polynomial k) • Vc) -
        (1 + (Polynomial.X : Polynomial k) • Vc)
      have hprod : E - (1 + (Polynomial.X : Polynomial k) • (Uc + Vc)) =
          R1 * expM (k := k) ((Polynomial.X : Polynomial k) • Vc) +
            (1 + (Polynomial.X : Polynomial k) • Uc) * R2 +
            ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc) := by
        dsimp only [E, R1, R2]
        have hsq : ((Polynomial.X : Polynomial k) • Uc) * ((Polynomial.X : Polynomial k) • Vc) =
            ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
        have hring : ∀ (A B C D : Matrix (Fin n) (Fin n) (Polynomial k)),
            A * B - (1 + (C + D)) = (A - (1 + C)) * B + (1 + C) * (B - (1 + D)) + C * D := by
          intro A B C D; noncomm_ring
        rw [← hsq, smul_add]
        exact hring _ _ _ _
      rw [hprod]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      refine dvd_add (dvd_add ?_ ?_) (dvd_mul_right _ _)
      · exact Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_left (hexp_mod Uc i l) _)
      · exact Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_right (hexp_mod Vc l j) _)
    have hE1_dvd : ∀ i j, Polynomial.X ∣ (E - 1) i j := by
      intro i j
      have h1 : Polynomial.X ∣ (E - (1 + (Polynomial.X : Polynomial k) • (Uc + Vc))) i j :=
        dvd_trans (dvd_pow_self Polynomial.X (by omega : 2 ≠ 0)) (hE_mod i j)
      have heq : (E - 1) i j = (E - (1 + (Polynomial.X : Polynomial k) • (Uc + Vc))) i j +
          Polynomial.X * (Uc + Vc) i j := by
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      rw [heq]
      exact dvd_add h1 (dvd_mul_right _ _)
    have hL_mod : ∀ i j, Polynomial.X ^ 2 ∣ (L - (Polynomial.X : Polynomial k) • (Uc + Vc)) i j := by
      intro i j
      have hdecomp : L - (Polynomial.X : Polynomial k) • (Uc + Vc) =
          (E - (1 + (Polynomial.X : Polynomial k) • (Uc + Vc))) +
            ∑ m ∈ Finset.Ico 2 n,
              (algebraMap k (Polynomial k) ((-1 : k) ^ (m - 1) / (m : k))) • (E - 1) ^ m := by
        simp only [L, logM]
        rw [show Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have h1term : (algebraMap k (Polynomial k) ((-1 : k) ^ (1 - 1) / (1 : ℕ))) • (E - 1) ^ 1 = E - 1 := by
          simp
        rw [h1term]
        abel
      rw [hdecomp, Matrix.add_apply, Matrix.sum_apply]
      refine dvd_add (hE_mod i j) (Finset.dvd_sum (fun m hm => ?_))
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [Matrix.smul_apply, smul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      have hpow_dvd : ∀ r : ℕ, ∀ a b, Polynomial.X ^ r ∣ ((E - 1) ^ r) a b := by
        intro r
        induction r with
        | zero => intro a b; simp
        | succ r ih =>
          intro a b
          rw [pow_succ (E - 1), Matrix.mul_apply]
          refine Finset.dvd_sum (fun l _ => ?_)
          rw [pow_succ Polynomial.X]
          exact mul_dvd_mul (ih a l) (hE1_dvd l b)
      exact dvd_trans (pow_dvd_pow Polynomial.X hm2) (hpow_dvd m i j)
    have hL_dvd_X : ∀ i j, Polynomial.X ∣ L i j := by
      intro i j
      have h1 : Polynomial.X ∣ (L - (Polynomial.X : Polynomial k) • (Uc + Vc)) i j :=
        dvd_trans (dvd_pow_self Polynomial.X (by omega : 2 ≠ 0)) (hL_mod i j)
      have heq : L i j = (L - (Polynomial.X : Polynomial k) • (Uc + Vc)) i j +
          Polynomial.X * (Uc + Vc) i j := by
        simp [Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [heq]; exact dvd_add h1 (dvd_mul_right _ _)
    have hXQ : ∀ i j, Polynomial.X * Q i j = L i j := by
      intro i j
      have h0 : (L i j).coeff 0 = 0 := Polynomial.X_dvd_iff.mp (hL_dvd_X i j)
      have hdiv := Polynomial.X_mul_divX_add (L i j)
      rw [h0, map_zero, add_zero] at hdiv
      exact hdiv
    have hQ0 : (Polynomial.evalRingHom 0).mapMatrix Q = U + V := by
      apply Matrix.ext; intro i j
      have h2 := hL_mod i j
      rw [X_pow_dvd_iff_coeff_eq_zero] at h2
      have h1 := h2 1 (by omega)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, sub_eq_zero] at h1
      have hq0 : (Q i j).eval 0 = (L i j).coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [Q, Polynomial.coeff_divX]
      change (Q i j).eval 0 = U i j + V i j
      rw [hq0, h1]
      simp [Uc, Vc, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hQt : ∀ t : k, t ≠ 0 →
        (Polynomial.evalRingHom t).mapMatrix Q =
          t⁻¹ • logM (k := k) (expM (k := k) (t • U) * expM (k := k) (t • V)) := by
      intro t ht
      apply Matrix.ext; intro i j
      have hmul : t * (Q i j).eval t = (L i j).eval t := by
        have := congrArg (Polynomial.eval t) (hXQ i j)
        simpa using this
      have hLt : (Polynomial.evalRingHom t).mapMatrix L =
          logM (k := k) (expM (k := k) (t • U) * expM (k := k) (t • V)) := by
        dsimp only [L, E]
        change (Polynomial.aeval t).toRingHom.mapMatrix _ = _
        rw [mapMatrix_logM, map_mul, mapMatrix_expM, mapMatrix_expM]
        congr 1
        · congr 1
          · congr 1
            apply Matrix.ext; intro a b
            rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
              smul_eq_mul, smul_eq_mul, map_mul]
            simp [Uc, RingHom.mapMatrix_apply, Matrix.map_apply]
          · congr 1
            apply Matrix.ext; intro a b
            rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
              smul_eq_mul, smul_eq_mul, map_mul]
            simp [Vc, RingHom.mapMatrix_apply, Matrix.map_apply]
      have hLt_ij : (L i j).eval t =
          (logM (k := k) (expM (k := k) (t • U) * expM (k := k) (t • V))) i j := by
        have := congrArg (fun M => M i j) hLt
        simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
      change (Q i j).eval t = t⁻¹ * (logM (k := k) (expM (k := k) (t • U) * expM (k := k) (t • V))) i j
      rw [← hLt_ij, ← hmul]
      field_simp [ht]
    -- Apply eval_poly_matrix_mem_zero_of_ne_zero to expM Q
    let P : Matrix (Fin n) (Fin n) (Polynomial k) := expM (k := k) Q
    have hP_eval : ∀ c : k, (Polynomial.evalRingHom c).mapMatrix P =
        expM (k := k) ((Polynomial.evalRingHom c).mapMatrix Q) := by
      intro c
      exact mapMatrix_expM (k := k) (Polynomial.aeval c) Q
    have hexpUV : expM (k := k) (U + V) ∈ subgroupMatrices H := by
      rw [← hQ0, ← hP_eval 0]
      apply eval_poly_matrix_mem_zero_of_ne_zero hHclosed P
      intro t ht
      rw [hP_eval t, hQt t ht]
      have hprod_mem : expM (k := k) (t • U) * expM (k := k) (t • V) ∈ subgroupMatrices H :=
        mem_subgroupMatrices_mul
          (expM_smul_mem_subgroup hn hH hHclosed hGunip hU t)
          (expM_smul_mem_subgroup hn hH hHclosed hGunip hV t)
      exact expM_smul_mem_subgroup hn hH hHclosed hGunip ⟨_, hprod_mem, rfl⟩ t⁻¹
    have hUV_nil : (U + V) ^ n = 0 := by
      -- Since Q(t) ∈ lieSet H for all t ≠ 0, Q(t)^n = 0 for all t ≠ 0, so Q(0)^n = 0!
      have hQn0 : (Polynomial.evalRingHom 0).mapMatrix (Q ^ n) = 0 := by
        ext i j
        have hinf : Set.Infinite {c : k | ((Q ^ n) i j).IsRoot c} := by
          refine Set.Infinite.mono (s := Set.range (fun m : ℕ => ((m + 1 : ℕ) : k))) ?_
            (Set.infinite_range_of_injective (fun a b h => by
              have := Nat.cast_injective h; omega))
          rintro _ ⟨m, rfl⟩
          change ((Q ^ n) i j).eval ((m + 1 : ℕ) : k) = 0
          set t : k := ((m + 1 : ℕ) : k)
          have ht : t ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hpow : (Polynomial.evalRingHom t).mapMatrix (Q ^ n) =
              ((Polynomial.evalRingHom t).mapMatrix Q) ^ n := map_pow _ Q n
          have hmem_Qt : (Polynomial.evalRingHom t).mapMatrix Q ∈ lieSet H := by
            rw [hQt t ht]
            have hprod_mem : expM (k := k) (t • U) * expM (k := k) (t • V) ∈ subgroupMatrices H :=
              mem_subgroupMatrices_mul
                (expM_smul_mem_subgroup hn hH hHclosed hGunip hU t)
                (expM_smul_mem_subgroup hn hH hHclosed hGunip hV t)
            exact smul_mem_lieSet hn hH hHclosed hGunip ⟨_, hprod_mem, rfl⟩ t⁻¹
          have h0 : ((Polynomial.evalRingHom t).mapMatrix Q) ^ n = 0 :=
            pow_n_eq_zero_of_mem_lieSet hH hGunip hmem_Qt
          rw [h0] at hpow
          have := congrArg (fun M => M i j) hpow
          simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
        have hq0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
        change ((Q ^ n) i j).eval 0 = 0
        rw [hq0, Polynomial.eval_zero]
      rw [map_pow, hQ0] at hQn0
      exact hQn0
    exact ⟨expM (k := k) (U + V), hexpUV, logM_expM hn (U + V) hUV_nil⟩

lemma lie_mem_lieSet {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hHclosed : IsZariskiClosed (subgroupMatrices H))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {U V : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet H) (hV : V ∈ lieSet H) :
    U * V - V * U ∈ lieSet H := by
  by_cases hn1 : n = 1
  · subst hn1
    have hU0 : U = 0 := by simpa using pow_n_eq_zero_of_mem_lieSet hH hGunip hU
    rw [hU0]; simp [zero_mem_lieSet]
  · have hn2 : 2 ≤ n := by omega
    let Uc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix U
    let Vc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix V
    let E : Matrix (Fin n) (Fin n) (Polynomial k) :=
      expM (k := k) ((Polynomial.X : Polynomial k) • Uc) *
        expM (k := k) ((Polynomial.X : Polynomial k) • Vc) *
      expM (k := k) ((-(Polynomial.X : Polynomial k)) • Uc) *
        expM (k := k) ((-(Polynomial.X : Polynomial k)) • Vc)
    let L : Matrix (Fin n) (Fin n) (Polynomial k) := logM (k := k) E
    let Q : Matrix (Fin n) (Fin n) (Polynomial k) := Matrix.of (fun i j => ((L i j).divX).divX)
    have hU_nil : U ^ n = 0 := pow_n_eq_zero_of_mem_lieSet hH hGunip hU
    have hV_nil : V ^ n = 0 := pow_n_eq_zero_of_mem_lieSet hH hGunip hV
    -- Notice: for n = 2, U^2 = 0 and V^2 = 0, so expM(X U) = 1 + X U = 1 + X U + (1/2) X^2 U^2!
    -- For n ≥ 3, expM(X U) ≡ 1 + X U + (1/2) X^2 U^2 (mod X^3)!
    have hexp_mod3 : ∀ (M : Matrix (Fin n) (Fin n) k) (_ : M ^ n = 0) (s : k) (i j : Fin n),
        let Mc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix M
        Polynomial.X ^ 3 ∣
          ((expM (k := k) ((Polynomial.C s * Polynomial.X) • Mc) -
            (1 + (Polynomial.C s * Polynomial.X) • Mc +
              (Polynomial.C (s ^ 2 / 2) * Polynomial.X ^ 2) • (Mc ^ 2))) :
            Matrix (Fin n) (Fin n) (Polynomial k)) i j := by
      intro M hMn s i j Mc
      by_cases hn2eq : n = 2
      · subst hn2eq
        have hMc2 : Mc ^ 2 = 0 := by
          have : Mc ^ 2 = Polynomial.C.mapMatrix (M ^ 2) := (map_pow _ M 2).symm
          rw [this, ‹M ^ 2 = 0›, map_zero]
        have hsum : expM (k := k) ((Polynomial.C s * Polynomial.X) • Mc) =
            1 + (Polynomial.C s * Polynomial.X) • Mc := by
          simp [expM, Finset.sum_range_succ]
        rw [hsum, hMc2, smul_zero, add_zero, sub_self]
        exact dvd_zero _
      · have hn3 : 3 ≤ n := by omega
        have hdecomp : expM (k := k) ((Polynomial.C s * Polynomial.X) • Mc) -
            (1 + (Polynomial.C s * Polynomial.X) • Mc +
              (Polynomial.C (s ^ 2 / 2) * Polynomial.X ^ 2) • (Mc ^ 2)) =
            ∑ m ∈ Finset.Ico 3 n,
              (algebraMap k (Polynomial k) ((m.factorial : k)⁻¹)) •
                ((Polynomial.C s * Polynomial.X) • Mc) ^ m := by
          simp only [expM]
          rw [show Finset.range n = insert 0 (insert 1 (insert 2 (Finset.Ico 3 n))) by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have h0 : (algebraMap k (Polynomial k) ((Nat.factorial 0 : k)⁻¹)) •
              ((Polynomial.C s * Polynomial.X) • Mc) ^ 0 = 1 := by simp
          have h1 : (algebraMap k (Polynomial k) ((Nat.factorial 1 : k)⁻¹)) •
              ((Polynomial.C s * Polynomial.X) • Mc) ^ 1 = (Polynomial.C s * Polynomial.X) • Mc := by simp
          have h2 : (algebraMap k (Polynomial k) (((2 : ℕ).factorial : k)⁻¹)) •
              ((Polynomial.C s * Polynomial.X) • Mc) ^ 2 =
              (Polynomial.C (s ^ 2 / 2) * Polynomial.X ^ 2) • (Mc ^ 2) := by
            rw [smul_pow, smul_smul, mul_pow]
            refine congrArg (· • (Mc ^ 2)) ?_
            have hf2 : (((2 : ℕ).factorial : k)⁻¹) = (2 : k)⁻¹ := by norm_num
            rw [hf2]
            change Polynomial.C (2 : k)⁻¹ * (Polynomial.C s ^ 2 * Polynomial.X ^ 2) =
              Polynomial.C (s ^ 2 / 2) * Polynomial.X ^ 2
            rw [← map_pow, ← mul_assoc, ← map_mul]
            refine congrArg (· * Polynomial.X ^ 2) (congrArg Polynomial.C ?_)
            ring
          rw [h0, h1, h2]
          abel
        rw [hdecomp, Matrix.sum_apply]
        refine Finset.dvd_sum (fun m hm => ?_)
        have hm3 : 3 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [smul_pow, mul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hm3) _) _) _
    -- Let A(s, M) = 1 + s X M + (s^2/2) X^2 M^2
    let A1 : Matrix (Fin n) (Fin n) (Polynomial k) :=
      1 + (Polynomial.X : Polynomial k) • Uc + (Polynomial.C ((1 : k) ^ 2 / 2) * Polynomial.X ^ 2) • (Uc ^ 2)
    let A2 : Matrix (Fin n) (Fin n) (Polynomial k) :=
      1 + (Polynomial.X : Polynomial k) • Vc + (Polynomial.C ((1 : k) ^ 2 / 2) * Polynomial.X ^ 2) • (Vc ^ 2)
    let A3 : Matrix (Fin n) (Fin n) (Polynomial k) :=
      1 + (-(Polynomial.X : Polynomial k)) • Uc + (Polynomial.C ((-1 : k) ^ 2 / 2) * Polynomial.X ^ 2) • (Uc ^ 2)
    let A4 : Matrix (Fin n) (Fin n) (Polynomial k) :=
      1 + (-(Polynomial.X : Polynomial k)) • Vc + (Polynomial.C ((-1 : k) ^ 2 / 2) * Polynomial.X ^ 2) • (Vc ^ 2)
    have hE_A : ∀ i j, Polynomial.X ^ 3 ∣ (E - A1 * A2 * A3 * A4) i j := by
      have hmul_mod : ∀ (P₁ P₂ Q₁ Q₂ : Matrix (Fin n) (Fin n) (Polynomial k)),
          (∀ i j, Polynomial.X ^ 3 ∣ (P₁ - Q₁) i j) →
          (∀ i j, Polynomial.X ^ 3 ∣ (P₂ - Q₂) i j) →
          ∀ i j, Polynomial.X ^ 3 ∣ (P₁ * P₂ - Q₁ * Q₂) i j := by
        intro P₁ P₂ Q₁ Q₂ h1 h2 i j
        have heq : P₁ * P₂ - Q₁ * Q₂ = (P₁ - Q₁) * P₂ + Q₁ * (P₂ - Q₂) := by noncomm_ring
        rw [heq, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        exact dvd_add
          (Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_left (h1 i l) _))
          (Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_right (h2 l j) _))
      have hC1 : Polynomial.C (1 : k) * (Polynomial.X : Polynomial k) = Polynomial.X := by simp
      have hCm1 : Polynomial.C (-1 : k) * (Polynomial.X : Polynomial k) = -Polynomial.X := by simp
      have h1 : ∀ i j, Polynomial.X ^ 3 ∣ (expM (k := k) ((Polynomial.X : Polynomial k) • Uc) - A1) i j := by
        intro i j
        have h := hexp_mod3 U hU_nil 1 i j
        dsimp only at h
        rw [hC1] at h
        exact h
      have h2 : ∀ i j, Polynomial.X ^ 3 ∣ (expM (k := k) ((Polynomial.X : Polynomial k) • Vc) - A2) i j := by
        intro i j
        have h := hexp_mod3 V hV_nil 1 i j
        dsimp only at h
        rw [hC1] at h
        exact h
      have h3 : ∀ i j, Polynomial.X ^ 3 ∣ (expM (k := k) ((-(Polynomial.X : Polynomial k)) • Uc) - A3) i j := by
        intro i j
        have h := hexp_mod3 U hU_nil (-1) i j
        dsimp only at h
        rw [hCm1] at h
        exact h
      have h4 : ∀ i j, Polynomial.X ^ 3 ∣ (expM (k := k) ((-(Polynomial.X : Polynomial k)) • Vc) - A4) i j := by
        intro i j
        have h := hexp_mod3 V hV_nil (-1) i j
        dsimp only at h
        rw [hCm1] at h
        exact h
      exact hmul_mod _ _ _ _ (hmul_mod _ _ _ _ (hmul_mod _ _ _ _ h1 h2) h3) h4
    have hA_mod : ∀ i j, Polynomial.X ^ 3 ∣
        (A1 * A2 * A3 * A4 - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) i j := by
      let S : Matrix (Fin n) (Fin n) (Polynomial k) := Uc + Vc
      let T : Matrix (Fin n) (Fin n) (Polynomial k) :=
        (Polynomial.C (2 : k)⁻¹) • (Uc ^ 2) + Uc * Vc + (Polynomial.C (2 : k)⁻¹) • (Vc ^ 2)
      let B1 : Matrix (Fin n) (Fin n) (Polynomial k) :=
        1 + (Polynomial.X : Polynomial k) • S + ((Polynomial.X : Polynomial k) ^ 2) • T
      let B2 : Matrix (Fin n) (Fin n) (Polynomial k) :=
        1 - (Polynomial.X : Polynomial k) • S + ((Polynomial.X : Polynomial k) ^ 2) • T
      have hmul_mod : ∀ (P₁ P₂ Q₁ Q₂ : Matrix (Fin n) (Fin n) (Polynomial k)),
          (∀ i j, Polynomial.X ^ 3 ∣ (P₁ - Q₁) i j) →
          (∀ i j, Polynomial.X ^ 3 ∣ (P₂ - Q₂) i j) →
          ∀ i j, Polynomial.X ^ 3 ∣ (P₁ * P₂ - Q₁ * Q₂) i j := by
        intro P₁ P₂ Q₁ Q₂ h1 h2 i j
        have heq : P₁ * P₂ - Q₁ * Q₂ = (P₁ - Q₁) * P₂ + Q₁ * (P₂ - Q₂) := by noncomm_ring
        rw [heq, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        exact dvd_add
          (Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_left (h1 i l) _))
          (Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_right (h2 l j) _))
      have hmul_expand : ∀ (x y : Polynomial k) (M₁ M₂ : Matrix (Fin n) (Fin n) (Polynomial k)),
          (1 + x • M₁ + y • (M₁ ^ 2)) * (1 + x • M₂ + y • (M₂ ^ 2)) =
          1 + x • (M₁ + M₂) + (y • (M₁ ^ 2) + (x * x) • (M₁ * M₂) + y • (M₂ ^ 2)) +
          (x * y) • (M₁ ^ 2 * M₂ + M₁ * M₂ ^ 2) + (y * y) • (M₁ ^ 2 * M₂ ^ 2) := by
        intro x y M₁ M₂
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_add]
        rw [mul_comm y x]
        abel
      have hB1 : ∀ i j, Polynomial.X ^ 3 ∣ (A1 * A2 - B1) i j := by
        have hA1 : A1 = 1 + (Polynomial.X : Polynomial k) • Uc +
            (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Uc ^ 2) := by
          dsimp only [A1]; simp [one_div]
        have hA2 : A2 = 1 + (Polynomial.X : Polynomial k) • Vc +
            (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Vc ^ 2) := by
          dsimp only [A2]; simp [one_div]
        have hB1' : B1 = 1 + (Polynomial.X : Polynomial k) • (Uc + Vc) +
            ((Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Uc ^ 2) +
              ((Polynomial.X : Polynomial k) * Polynomial.X) • (Uc * Vc) +
              (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Vc ^ 2)) := by
          dsimp only [B1, S, T]
          simp only [smul_add, smul_smul, sq]
          rw [mul_comm (Polynomial.X * Polynomial.X) (Polynomial.C (2 : k)⁻¹)]
        have heq : A1 * A2 - B1 =
            ((Polynomial.X : Polynomial k) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2)) •
              (Uc ^ 2 * Vc + Uc * Vc ^ 2) +
            ((Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2)) •
              (Uc ^ 2 * Vc ^ 2) := by
          rw [hA1, hA2, hB1', hmul_expand]
          abel
        intro i j
        rw [heq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        have hd1 : Polynomial.X ^ 3 ∣ (Polynomial.X : Polynomial k) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) := by
          rw [show (Polynomial.X : Polynomial k) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) =
            Polynomial.X ^ 3 * Polynomial.C (2 : k)⁻¹ by ring]
          exact dvd_mul_right _ _
        have hd2 : Polynomial.X ^ 3 ∣ (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) := by
          rw [show (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) =
            Polynomial.X ^ 3 * (Polynomial.X * Polynomial.C (2 : k)⁻¹ * Polynomial.C (2 : k)⁻¹) by ring]
          exact dvd_mul_right _ _
        exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
      have hB2 : ∀ i j, Polynomial.X ^ 3 ∣ (A3 * A4 - B2) i j := by
        have hA3 : A3 = 1 + (-(Polynomial.X : Polynomial k)) • Uc +
            (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Uc ^ 2) := by
          dsimp only [A3]; simp [one_div]
        have hA4 : A4 = 1 + (-(Polynomial.X : Polynomial k)) • Vc +
            (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Vc ^ 2) := by
          dsimp only [A4]; simp [one_div]
        have hB2' : B2 = 1 + (-(Polynomial.X : Polynomial k)) • (Uc + Vc) +
            ((Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Uc ^ 2) +
              ((-(Polynomial.X : Polynomial k)) * (-(Polynomial.X : Polynomial k))) • (Uc * Vc) +
              (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) • (Vc ^ 2)) := by
          dsimp only [B2, S, T]
          simp only [sub_eq_add_neg, smul_add, neg_add, neg_smul, smul_smul, neg_mul_neg, sq]
          rw [mul_comm (Polynomial.X * Polynomial.X) (Polynomial.C (2 : k)⁻¹)]
        have heq : A3 * A4 - B2 =
            ((-(Polynomial.X : Polynomial k)) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2)) •
              (Uc ^ 2 * Vc + Uc * Vc ^ 2) +
            ((Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2)) •
              (Uc ^ 2 * Vc ^ 2) := by
          rw [hA3, hA4, hB2', hmul_expand]
          abel
        intro i j
        rw [heq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        have hd1 : Polynomial.X ^ 3 ∣ (-(Polynomial.X : Polynomial k)) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) := by
          rw [show (-(Polynomial.X : Polynomial k)) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) =
            Polynomial.X ^ 3 * (-Polynomial.C (2 : k)⁻¹) by ring]
          exact dvd_mul_right _ _
        have hd2 : Polynomial.X ^ 3 ∣ (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) := by
          rw [show (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) * (Polynomial.C (2 : k)⁻¹ * Polynomial.X ^ 2) =
            Polynomial.X ^ 3 * (Polynomial.X * Polynomial.C (2 : k)⁻¹ * Polynomial.C (2 : k)⁻¹) by ring]
          exact dvd_mul_right _ _
        exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
      have h2T : (T + T) - S * S = Uc * Vc - Vc * Uc := by
        have hhalf : Polynomial.C (2 : k)⁻¹ + Polynomial.C (2 : k)⁻¹ = (1 : Polynomial k) := by
          rw [← map_add]
          have h2ne : (2 : k) ≠ 0 := by norm_num
          rw [show (2 : k)⁻¹ + (2 : k)⁻¹ = 1 by field_simp [h2ne]; ring, map_one]
        have hTT : T + T = Uc ^ 2 + (Uc * Vc + Uc * Vc) + Vc ^ 2 := by
          dsimp only [T]
          have h1 : (Polynomial.C (2 : k)⁻¹ • Uc ^ 2 + Uc * Vc + Polynomial.C (2 : k)⁻¹ • Vc ^ 2) +
              (Polynomial.C (2 : k)⁻¹ • Uc ^ 2 + Uc * Vc + Polynomial.C (2 : k)⁻¹ • Vc ^ 2) =
              (Polynomial.C (2 : k)⁻¹ + Polynomial.C (2 : k)⁻¹) • Uc ^ 2 + (Uc * Vc + Uc * Vc) +
              (Polynomial.C (2 : k)⁻¹ + Polynomial.C (2 : k)⁻¹) • Vc ^ 2 := by
            simp only [add_smul]; abel
          rw [h1, hhalf, one_smul, one_smul]
        have hSS : S * S = Uc ^ 2 + Uc * Vc + Vc * Uc + Vc ^ 2 := by
          dsimp only [S]; simp only [sq, add_mul, mul_add]; abel
        rw [hTT, hSS]; abel
      have hB12 : ∀ i j, Polynomial.X ^ 3 ∣
          (B1 * B2 - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) i j := by
        have hB12_expand : ∀ (x : Polynomial k) (S' T' : Matrix (Fin n) (Fin n) (Polynomial k)),
            (1 + x • S' + (x ^ 2) • T') * (1 - x • S' + (x ^ 2) • T') =
            1 + (x ^ 2) • ((T' + T') - S' * S') + (x ^ 3) • (S' * T' - T' * S') + (x ^ 4) • (T' * T') := by
          intro x S' T'
          have hx2 : x * x = x ^ 2 := by ring
          have hx3 : x * x ^ 2 = x ^ 3 := by ring
          have hx3' : x ^ 2 * x = x ^ 3 := by ring
          have hx4 : x ^ 2 * x ^ 2 = x ^ 4 := by ring
          simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul,
            smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_neg, hx2, hx3, hx3', hx4]
          abel
        have heq : B1 * B2 - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc)) =
            ((Polynomial.X : Polynomial k) ^ 3) • (S * T - T * S) +
            ((Polynomial.X : Polynomial k) ^ 4) • (T * T) := by
          dsimp only [B1, B2]
          rw [hB12_expand Polynomial.X S T, h2T]
          abel
        intro i j
        rw [heq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        exact dvd_add (dvd_mul_right _ _)
          (dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega : 3 ≤ 4)) _)
      have hprod_B := hmul_mod (A1 * A2) (A3 * A4) B1 B2 hB1 hB2
      intro i j
      have hsplit : A1 * A2 * A3 * A4 - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc)) =
          ((A1 * A2) * (A3 * A4) - B1 * B2) +
            (B1 * B2 - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) := by
        rw [mul_assoc (A1 * A2) A3 A4]
        abel
      rw [hsplit, Matrix.add_apply]
      exact dvd_add (hprod_B i j) (hB12 i j)
    have hE_mod : ∀ i j, Polynomial.X ^ 3 ∣
        (E - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) i j := by
      intro i j
      have hsplit : E - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc)) =
          (E - A1 * A2 * A3 * A4) +
            (A1 * A2 * A3 * A4 - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) := by
        abel
      rw [hsplit, Matrix.add_apply]
      exact dvd_add (hE_A i j) (hA_mod i j)
    have hE1_dvd2 : ∀ i j, Polynomial.X ^ 2 ∣ (E - 1) i j := by
      intro i j
      have h1 : Polynomial.X ^ 2 ∣ (E - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) i j :=
        dvd_trans (pow_dvd_pow Polynomial.X (by omega : 2 ≤ 3)) (hE_mod i j)
      have heq : (E - 1) i j = (E - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) i j +
          Polynomial.X ^ 2 * (Uc * Vc - Vc * Uc) i j := by
        simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      rw [heq]; exact dvd_add h1 (dvd_mul_right _ _)
    have hL_mod : ∀ i j, Polynomial.X ^ 3 ∣ (L - ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc)) i j := by
      intro i j
      have hdecomp : L - ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc) =
          (E - (1 + ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc))) +
            ∑ m ∈ Finset.Ico 2 n,
              (algebraMap k (Polynomial k) ((-1 : k) ^ (m - 1) / (m : k))) • (E - 1) ^ m := by
        simp only [L, logM]
        rw [show Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have h1term : (algebraMap k (Polynomial k) ((-1 : k) ^ (1 - 1) / (1 : ℕ))) • (E - 1) ^ 1 = E - 1 := by
          simp
        rw [h1term]
        abel
      rw [hdecomp, Matrix.add_apply, Matrix.sum_apply]
      refine dvd_add (hE_mod i j) (Finset.dvd_sum (fun m hm => ?_))
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [Matrix.smul_apply, smul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      have hpow_dvd : ∀ r : ℕ, ∀ a b, Polynomial.X ^ (2 * r) ∣ ((E - 1) ^ r) a b := by
        intro r
        induction r with
        | zero => intro a b; simp
        | succ r ih =>
          intro a b
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.dvd_sum (fun l _ => ?_)
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
          exact mul_dvd_mul (ih a l) (hE1_dvd2 l b)
      exact dvd_trans (pow_dvd_pow Polynomial.X (by omega : 3 ≤ 2 * m)) (hpow_dvd m i j)
    have hL_dvd2 : ∀ i j, Polynomial.X ^ 2 ∣ L i j := by
      intro i j
      have h1 : Polynomial.X ^ 2 ∣ (L - ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc)) i j :=
        dvd_trans (pow_dvd_pow Polynomial.X (by omega : 2 ≤ 3)) (hL_mod i j)
      have heq : L i j = (L - ((Polynomial.X : Polynomial k) ^ 2) • (Uc * Vc - Vc * Uc)) i j +
          Polynomial.X ^ 2 * (Uc * Vc - Vc * Uc) i j := by
        simp [Matrix.sub_apply, Matrix.smul_apply]
      rw [heq]; exact dvd_add h1 (dvd_mul_right _ _)
    have hX2Q : ∀ i j, Polynomial.X ^ 2 * Q i j = L i j := by
      intro i j
      have hd := (X_pow_dvd_iff_coeff_eq_zero 2 (L i j)).mp (hL_dvd2 i j)
      have h0 : (L i j).coeff 0 = 0 := hd 0 (by omega)
      have h1 : (L i j).coeff 1 = 0 := hd 1 (by omega)
      have hdiv1 := Polynomial.X_mul_divX_add (L i j)
      rw [h0, map_zero, add_zero] at hdiv1
      have hdiv2 := Polynomial.X_mul_divX_add ((L i j).divX)
      have h1' : ((L i j).divX).coeff 0 = 0 := by rw [Polynomial.coeff_divX]; exact h1
      rw [h1', map_zero, add_zero] at hdiv2
      change Polynomial.X ^ 2 * ((L i j).divX).divX = L i j
      rw [sq, mul_assoc, hdiv2, hdiv1]
    have hQ0 : (Polynomial.evalRingHom 0).mapMatrix Q = U * V - V * U := by
      apply Matrix.ext; intro i j
      have h3 := (X_pow_dvd_iff_coeff_eq_zero 3 _).mp (hL_mod i j) 2 (by omega)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow_mul, sub_eq_zero] at h3
      have hq0 : (Q i j).eval 0 = (L i j).coeff 2 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [Q, Polynomial.coeff_divX]
      change (Q i j).eval 0 = (U * V - V * U) i j
      rw [hq0, h3]
      have hmap : Uc * Vc - Vc * Uc = Polynomial.C.mapMatrix (U * V - V * U) := by
        simp [Uc, Vc, map_sub, map_mul]
      rw [← Matrix.sub_apply, hmap, Polynomial.coeff_X_pow_mul]
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hQt : ∀ t : k, t ≠ 0 →
        (Polynomial.evalRingHom t).mapMatrix Q =
          (t ^ 2)⁻¹ • logM (k := k)
            (expM (k := k) (t • U) * expM (k := k) (t • V) *
              expM (k := k) ((-t) • U) * expM (k := k) ((-t) • V)) := by
      intro t ht
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      apply Matrix.ext; intro i j
      have hmul : t ^ 2 * (Q i j).eval t = (L i j).eval t := by
        have := congrArg (Polynomial.eval t) (hX2Q i j)
        simpa using this
      have hLt : (Polynomial.evalRingHom t).mapMatrix L =
          logM (k := k)
            (expM (k := k) (t • U) * expM (k := k) (t • V) *
              expM (k := k) ((-t) • U) * expM (k := k) ((-t) • V)) := by
        dsimp only [L, E]
        change (Polynomial.aeval t).toRingHom.mapMatrix _ = _
        rw [mapMatrix_logM, map_mul, map_mul, map_mul,
          mapMatrix_expM, mapMatrix_expM, mapMatrix_expM, mapMatrix_expM]
        have heval_smul : ∀ (s : Polynomial k) (M : Matrix (Fin n) (Fin n) k),
            (Polynomial.aeval t).toRingHom.mapMatrix (s • Polynomial.C.mapMatrix M) =
              (s.eval t) • M := by
          intro s M
          apply Matrix.ext; intro a b
          rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
            smul_eq_mul, smul_eq_mul, map_mul]
          simp [RingHom.mapMatrix_apply, Matrix.map_apply]
        dsimp only [Uc, Vc]
        rw [heval_smul, heval_smul, heval_smul, heval_smul]
        simp
      have hLt_ij : (L i j).eval t =
          (logM (k := k)
            (expM (k := k) (t • U) * expM (k := k) (t • V) *
              expM (k := k) ((-t) • U) * expM (k := k) ((-t) • V))) i j := by
        have := congrArg (fun M => M i j) hLt
        simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
      change (Q i j).eval t = (t ^ 2)⁻¹ * _
      rw [← hLt_ij, ← hmul]
      field_simp [ht2]
    let P : Matrix (Fin n) (Fin n) (Polynomial k) := expM (k := k) Q
    have hP_eval : ∀ c : k, (Polynomial.evalRingHom c).mapMatrix P =
        expM (k := k) ((Polynomial.evalRingHom c).mapMatrix Q) :=
      fun c => mapMatrix_expM (k := k) (Polynomial.aeval c) Q
    have hexpLie : expM (k := k) (U * V - V * U) ∈ subgroupMatrices H := by
      rw [← hQ0, ← hP_eval 0]
      apply eval_poly_matrix_mem_zero_of_ne_zero hHclosed P
      intro t ht
      rw [hP_eval t, hQt t ht]
      have hprod_mem : expM (k := k) (t • U) * expM (k := k) (t • V) *
          expM (k := k) ((-t) • U) * expM (k := k) ((-t) • V) ∈ subgroupMatrices H :=
        mem_subgroupMatrices_mul
          (mem_subgroupMatrices_mul
            (mem_subgroupMatrices_mul
              (expM_smul_mem_subgroup hn hH hHclosed hGunip hU t)
              (expM_smul_mem_subgroup hn hH hHclosed hGunip hV t))
            (expM_smul_mem_subgroup hn hH hHclosed hGunip hU (-t)))
          (expM_smul_mem_subgroup hn hH hHclosed hGunip hV (-t))
      exact expM_smul_mem_subgroup hn hH hHclosed hGunip ⟨_, hprod_mem, rfl⟩ (t ^ 2)⁻¹
    have hLie_nil : (U * V - V * U) ^ n = 0 := by
      have hQn0 : (Polynomial.evalRingHom 0).mapMatrix (Q ^ n) = 0 := by
        ext i j
        have hinf : Set.Infinite {c : k | ((Q ^ n) i j).IsRoot c} := by
          refine Set.Infinite.mono (s := Set.range (fun m : ℕ => ((m + 1 : ℕ) : k))) ?_
            (Set.infinite_range_of_injective (fun a b h => by
              have := Nat.cast_injective h; omega))
          rintro _ ⟨m, rfl⟩
          change ((Q ^ n) i j).eval ((m + 1 : ℕ) : k) = 0
          set t : k := ((m + 1 : ℕ) : k)
          have ht : t ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hpow : (Polynomial.evalRingHom t).mapMatrix (Q ^ n) =
              ((Polynomial.evalRingHom t).mapMatrix Q) ^ n := map_pow _ Q n
          have hmem_Qt : (Polynomial.evalRingHom t).mapMatrix Q ∈ lieSet H := by
            rw [hQt t ht]
            have hprod_mem : expM (k := k) (t • U) * expM (k := k) (t • V) *
                expM (k := k) ((-t) • U) * expM (k := k) ((-t) • V) ∈ subgroupMatrices H :=
              mem_subgroupMatrices_mul
                (mem_subgroupMatrices_mul
                  (mem_subgroupMatrices_mul
                    (expM_smul_mem_subgroup hn hH hHclosed hGunip hU t)
                    (expM_smul_mem_subgroup hn hH hHclosed hGunip hV t))
                  (expM_smul_mem_subgroup hn hH hHclosed hGunip hU (-t)))
                (expM_smul_mem_subgroup hn hH hHclosed hGunip hV (-t))
            exact smul_mem_lieSet hn hH hHclosed hGunip ⟨_, hprod_mem, rfl⟩ (t ^ 2)⁻¹
          have h0 : ((Polynomial.evalRingHom t).mapMatrix Q) ^ n = 0 :=
            pow_n_eq_zero_of_mem_lieSet hH hGunip hmem_Qt
          rw [h0] at hpow
          have := congrArg (fun M => M i j) hpow
          simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
        have hq0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
        change ((Q ^ n) i j).eval 0 = 0
        rw [hq0, Polynomial.eval_zero]
      rw [map_pow, hQ0] at hQn0
      exact hQn0
    exact ⟨expM (k := k) (U * V - V * U), hexpLie, logM_expM hn (U * V - V * U) hLie_nil⟩

-- Thin wrapper to equip Matrix (Fin n) (Fin n) k with LieRing/LieAlgebra/LieModule cleanly

structure MatLie (k : Type u) (n : ℕ) where
  val : Matrix (Fin n) (Fin n) k

instance {k : Type u} [Field k] {n : ℕ} : Zero (MatLie k n) := ⟨⟨0⟩⟩
instance {k : Type u} [Field k] {n : ℕ} : Add (MatLie k n) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance {k : Type u} [Field k] {n : ℕ} : Neg (MatLie k n) := ⟨fun x => ⟨-x.val⟩⟩
instance {k : Type u} [Field k] {n : ℕ} : Sub (MatLie k n) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance {k : Type u} [Field k] {n : ℕ} : AddCommGroup (MatLie k n) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := congrArg MatLie.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg MatLie.mk (zero_add x.val)
  add_zero x := congrArg MatLie.mk (add_zero x.val)
  sub_eq_add_neg x y := congrArg MatLie.mk (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := congrArg MatLie.mk (neg_add_cancel x.val)
  add_comm x y := congrArg MatLie.mk (add_comm x.val y.val)

instance {k : Type u} [Field k] {n : ℕ} : Module k (MatLie k n) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg MatLie.mk (one_smul k x.val)
  mul_smul c d x := congrArg MatLie.mk (mul_smul c d x.val)
  smul_zero c := congrArg MatLie.mk (smul_zero c)
  smul_add c x y := congrArg MatLie.mk (smul_add c x.val y.val)
  add_smul c d x := congrArg MatLie.mk (add_smul c d x.val)
  zero_smul x := congrArg MatLie.mk (zero_smul k x.val)

instance {k : Type u} [Field k] {n : ℕ} : LieRing (MatLie k n) where
  bracket x y := ⟨x.val * y.val - y.val * x.val⟩
  add_lie x y z := congrArg MatLie.mk (by change (x.val + y.val) * z.val - z.val * (x.val + y.val) = _; noncomm_ring)
  lie_add x y z := congrArg MatLie.mk (by change x.val * (y.val + z.val) - (y.val + z.val) * x.val = _; noncomm_ring)
  lie_self x := congrArg MatLie.mk (sub_self _)
  leibniz_lie x y z := congrArg MatLie.mk (by
    change x.val * (y.val * z.val - z.val * y.val) - (y.val * z.val - z.val * y.val) * x.val =
      (x.val * y.val - y.val * x.val) * z.val - z.val * (x.val * y.val - y.val * x.val) +
      (y.val * (x.val * z.val - z.val * x.val) - (x.val * z.val - z.val * x.val) * y.val)
    noncomm_ring)

instance {k : Type u} [Field k] {n : ℕ} : LieAlgebra k (MatLie k n) where
  lie_smul c x y := congrArg MatLie.mk (by
    change x.val * (c • y.val) - (c • y.val) * x.val = c • (x.val * y.val - y.val * x.val)
    simp [smul_sub, smul_mul_assoc, mul_smul_comm])

instance {k : Type u} [Field k] {n : ℕ} : LieRingModule (MatLie k n) (Fin n → k) where
  bracket x v := x.val.mulVec v
  add_lie x y v := Matrix.add_mulVec x.val y.val v
  lie_add x v w := Matrix.mulVec_add x.val v w
  leibniz_lie x y v := by
    change x.val.mulVec (y.val.mulVec v) =
      (x.val * y.val - y.val * x.val).mulVec v + y.val.mulVec (x.val.mulVec v)
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel

instance {k : Type u} [Field k] {n : ℕ} : LieModule k (MatLie k n) (Fin n → k) where
  smul_lie c x v := Matrix.smul_mulVec c x.val v
  lie_smul c x v := Matrix.mulVec_smul x.val c v

def matLieEquiv (k : Type u) [Field k] (n : ℕ) : MatLie k n ≃ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun := MatLie.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MatLie.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {k : Type u} [Field k] {n : ℕ} : Module.Finite k (MatLie k n) :=
  Module.Finite.equiv (matLieEquiv k n).symm

noncomputable def lieOf {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G H : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hH : H ≤ G) (hHclosed : IsZariskiClosed (subgroupMatrices H))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1)) :
    LieSubalgebra k (MatLie k n) where
  carrier := {x | x.val ∈ lieSet H}
  zero_mem' := zero_mem_lieSet H
  add_mem' := fun hU hV => add_mem_lieSet hn hH hHclosed hGunip hU hV
  smul_mem' := fun t _ hU => smul_mem_lieSet hn hH hHclosed hGunip hU t
  lie_mem' := fun hU hV => lie_mem_lieSet hn hH hHclosed hGunip hU hV

-- Section 4: Engel's theorem and the abelianization homomorphism λ ∘ logM

lemma lie_prod_n_eq_zero {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1)) :
    ∀ (L : List (Matrix (Fin n) (Fin n) k)),
      L.length = n → (∀ U ∈ L, U ∈ lieSet G) → L.prod = 0 := by
  let gLie := lieOf hn (le_refl G) hGclosed hGunip
  have hnilMod : LieModule.IsNilpotent gLie (Fin n → k) := by
    rw [LieModule.isNilpotent_iff_forall (R := k)]
    intro x
    refine ⟨n, ?_⟩
    apply LinearMap.ext; intro v
    have hpow : ∀ m : ℕ, ((LieModule.toEnd k gLie (Fin n → k) x) ^ m) v = (x.1.val ^ m).mulVec v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
        change x.1.val.mulVec ((x.1.val ^ m).mulVec v) = (x.1.val * x.1.val ^ m).mulVec v
        rw [Matrix.mulVec_mulVec]
    rw [hpow n, pow_n_eq_zero_of_mem_lieSet (le_refl G) hGunip x.2, Matrix.zero_mulVec]
    rfl
  have hlcs_bot : LieModule.lowerCentralSeries k gLie (Fin n → k) n = ⊥ := by
    rcases LieModule.IsNilpotent.nilpotent k gLie (Fin n → k) with ⟨m, hm⟩
    have hanti : Antitone (LieModule.lowerCentralSeries k gLie (Fin n → k)) :=
      LieModule.antitone_lowerCentralSeries k gLie (Fin n → k)
    have hstab : ∀ j : ℕ,
        LieModule.lowerCentralSeries k gLie (Fin n → k) (j + 1) =
          LieModule.lowerCentralSeries k gLie (Fin n → k) j →
        ∀ r : ℕ, LieModule.lowerCentralSeries k gLie (Fin n → k) (j + r) =
          LieModule.lowerCentralSeries k gLie (Fin n → k) j := by
      intro j hj r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show j + (r + 1) = (j + r) + 1 by omega, LieModule.lowerCentralSeries_succ, ih]
        rw [← LieModule.lowerCentralSeries_succ, hj]
    by_cases hstrict : ∀ j < n,
        LieModule.lowerCentralSeries k gLie (Fin n → k) (j + 1) <
          LieModule.lowerCentralSeries k gLie (Fin n → k) j
    · have hdim : ∀ j ≤ n,
          Module.finrank k (LieModule.lowerCentralSeries k gLie (Fin n → k) j : Submodule k (Fin n → k)) + j ≤ n := by
        intro j hj
        induction j with
        | zero =>
          rw [LieModule.lowerCentralSeries_zero, add_zero]
          have : ((⊤ : LieSubmodule k gLie (Fin n → k)) : Submodule k (Fin n → k)) = ⊤ := rfl
          rw [this, finrank_top, Module.finrank_fin_fun]
        | succ j ih =>
          have hlt := Submodule.finrank_lt_finrank_of_lt
            (show (LieModule.lowerCentralSeries k gLie (Fin n → k) (j + 1) : Submodule k (Fin n → k)) <
              (LieModule.lowerCentralSeries k gLie (Fin n → k) j : Submodule k (Fin n → k)) from hstrict j (by omega))
          have := ih (by omega)
          omega
      have h0 : Module.finrank k (LieModule.lowerCentralSeries k gLie (Fin n → k) n : Submodule k (Fin n → k)) = 0 := by
        have := hdim n (le_refl n); omega
      have hsub : (LieModule.lowerCentralSeries k gLie (Fin n → k) n : Submodule k (Fin n → k)) = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      rw [eq_bot_iff]
      intro v hv
      have : v ∈ (⊥ : Submodule k (Fin n → k)) := by rw [← hsub]; exact hv
      exact this
    · push Not at hstrict
      rcases hstrict with ⟨j, hj, hnotlt⟩
      have heq := eq_of_le_of_not_lt (hanti (Nat.le_succ j)) hnotlt
      have hbot : LieModule.lowerCentralSeries k gLie (Fin n → k) j = ⊥ := by
        have h1 := hstab j heq m
        have h2 : LieModule.lowerCentralSeries k gLie (Fin n → k) (j + m) ≤
            LieModule.lowerCentralSeries k gLie (Fin n → k) m := hanti (Nat.le_add_left m j)
        rw [h1, hm, le_bot_iff] at h2
        exact h2
      exact le_bot_iff.mp (hbot ▸ hanti (by omega : j ≤ n))
  have hmem : ∀ (L : List (Matrix (Fin n) (Fin n) k)),
      (∀ U ∈ L, U ∈ lieSet G) →
      ∀ v : Fin n → k, L.prod.mulVec v ∈ LieModule.lowerCentralSeries k gLie (Fin n → k) L.length := by
    intro L
    induction L with
    | nil =>
      intro _ v; simp [LieModule.lowerCentralSeries_zero]
    | cons U Us ih =>
      intro hU v
      simp only [List.prod_cons, List.length_cons, ← Matrix.mulVec_mulVec]
      have hUs := ih (fun W hW => hU W (List.mem_cons_of_mem U hW)) v
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie
        (LieSubmodule.mem_top (⟨⟨U⟩, hU U List.mem_cons_self⟩ : gLie)) hUs
  intro L hlen hU
  apply Matrix.ext_of_mulVec_single
  intro j
  have hv := hmem L hU (Pi.single j 1)
  rw [hlen, hlcs_bot] at hv
  have h0 : L.prod.mulVec (Pi.single j 1) = 0 := hv
  rw [h0, Matrix.zero_mulVec]

lemma lieOf_isNilpotent {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1)) :
    LieRing.IsNilpotent (lieOf hn (le_refl G) hGclosed hGunip) := by
  let gLie := lieOf hn (le_refl G) hGclosed hGunip
  rw [LieAlgebra.isNilpotent_iff_forall (R := k)]
  intro x
  refine ⟨n, ?_⟩
  apply LinearMap.ext; intro y
  have hprod0 := lie_prod_n_eq_zero hn hGclosed hGunip
  have hspan : ∀ m : ℕ, ∀ z : gLie,
      (((LieAlgebra.ad k gLie x) ^ m) z).1.val ∈
        Submodule.span k {M : Matrix (Fin n) (Fin n) k |
          ∃ L : List (Matrix (Fin n) (Fin n) k), L.length = m + 1 ∧ (∀ U ∈ L, U ∈ lieSet G) ∧ M = L.prod} := by
    intro m
    induction m with
    | zero =>
      intro z
      refine Submodule.subset_span ⟨[z.1.val], rfl, ?_, by simp⟩
      rintro U hU; simp only [List.mem_singleton] at hU; exact hU ▸ z.2
    | succ m ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply]
      have hz := ih z
      change x.1.val * (((LieAlgebra.ad k gLie x) ^ m) z).1.val -
        (((LieAlgebra.ad k gLie x) ^ m) z).1.val * x.1.val ∈ _
      refine Submodule.span_induction
        (p := fun M _ => x.1.val * M - M * x.1.val ∈ Submodule.span k {M' : Matrix (Fin n) (Fin n) k |
          ∃ L : List (Matrix (Fin n) (Fin n) k), L.length = m + 1 + 1 ∧ (∀ U ∈ L, U ∈ lieSet G) ∧ M' = L.prod})
        ?_ ?_ ?_ ?_ hz
      · rintro M ⟨L, hlen, hL, rfl⟩
        refine Submodule.sub_mem _ ?_ ?_
        · refine Submodule.subset_span ⟨x.1.val :: L, by simp [hlen], ?_, by simp⟩
          rintro U hU
          rcases List.mem_cons.mp hU with rfl | hU'
          · exact x.2
          · exact hL U hU'
        · refine Submodule.subset_span ⟨L ++ [x.1.val], by simp [hlen], ?_, by simp⟩
          rintro U hU
          rcases List.mem_append.mp hU with hU' | hU'
          · exact hL U hU'
          · simp only [List.mem_singleton] at hU'; exact hU' ▸ x.2
      · simp
      · intro M₁ M₂ _ _ h1 h2
        have : x.1.val * (M₁ + M₂) - (M₁ + M₂) * x.1.val =
            (x.1.val * M₁ - M₁ * x.1.val) + (x.1.val * M₂ - M₂ * x.1.val) := by
          noncomm_ring
        rw [this]; exact Submodule.add_mem _ h1 h2
      · intro c M _ hM
        have : x.1.val * (c • M) - (c • M) * x.1.val = c • (x.1.val * M - M * x.1.val) := by
          simp [smul_sub, smul_mul_assoc, mul_smul_comm]
        rw [this]; exact Submodule.smul_mem _ c hM
  have hmem := hspan n y
  have hzero : Submodule.span k {M : Matrix (Fin n) (Fin n) k |
      ∃ L : List (Matrix (Fin n) (Fin n) k), L.length = n + 1 ∧ (∀ U ∈ L, U ∈ lieSet G) ∧ M = L.prod} = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro M ⟨L, hlen, hL, rfl⟩
    change L.prod = 0
    have hsplit : L = L.take n ++ L.drop n := (List.take_append_drop n L).symm
    rw [hsplit, List.prod_append]
    have htake0 : (L.take n).prod = 0 := hprod0 (L.take n) (by simp [hlen])
      (fun U hU => hL U (List.mem_of_mem_take hU))
    rw [htake0, zero_mul]
  rw [hzero] at hmem
  apply Subtype.ext
  cases hval : (((LieAlgebra.ad k gLie x) ^ n) y).1
  have h0 : (((LieAlgebra.ad k gLie x) ^ n) y).1.val = 0 := hmem
  rw [hval] at h0
  exact congrArg MatLie.mk h0

-- Proper Lie subalgebra of a nilpotent Lie algebra cannot cover L / [L, L]

def Hser {k : Type u} [Field k] {L : Type u} [LieRing L] [LieAlgebra k L]
    (H : LieSubalgebra k L) : ℕ → Submodule k L
  | 0 => H.toSubmodule
  | i + 1 => Submodule.span k {z | ∃ x ∈ H, ∃ y ∈ Hser H i, z = ⁅x, y⁆}

lemma sup_derived_lt_top_of_lt_top {k : Type u} [Field k]
    {L : Type u} [LieRing L] [LieAlgebra k L] [LieRing.IsNilpotent L]
    (H : LieSubalgebra k L) (hH : H < ⊤) :
    H.toSubmodule ⊔ (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ : LieIdeal k L).toSubmodule < ⊤ := by
  by_contra hnot
  have htop : H.toSubmodule ⊔ (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ : LieIdeal k L).toSubmodule = ⊤ := by
    rwa [lt_top_iff_ne_top, not_not] at hnot
  have hHser_le_H : ∀ i, Hser H i ≤ H.toSubmodule := by
    intro i
    induction i with
    | zero => exact le_refl _
    | succ i ih =>
      dsimp only [Hser]
      rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact H.lie_mem hx (ih hy)
  have hHser_anti : ∀ i, Hser H (i + 1) ≤ Hser H i := by
    intro i
    induction i with
    | zero => exact hHser_le_H 1
    | succ i ih =>
      dsimp only [Hser]
      rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact Submodule.subset_span ⟨x, hx, y, ih hy, rfl⟩
  have hHser_le_lcs : ∀ i, Hser H i ≤ (LieModule.lowerCentralSeries k L L i : Submodule k L) := by
    intro i
    induction i with
    | zero =>
      dsimp only [Hser]; rw [LieModule.lowerCentralSeries_zero]; exact le_top
    | succ i ih =>
      dsimp only [Hser]
      rw [Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (ih hy)
  have hlcs_bracket : ∀ a b : ℕ,
      ∀ x ∈ LieModule.lowerCentralSeries k L L a,
      ∀ y ∈ LieModule.lowerCentralSeries k L L b,
      ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L (a + b + 1) := by
    intro a
    induction a with
    | zero =>
      intro b x _ y hy
      rw [zero_add, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy
    | succ a ih =>
      intro b
      let M : LieIdeal k L :=
        { carrier := {x | ∀ y ∈ LieModule.lowerCentralSeries k L L b,
            ⁅x, y⁆ ∈ LieModule.lowerCentralSeries k L L (a + 1 + b + 1)}
          add_mem' := fun hx₁ hx₂ y hy => by rw [add_lie]; exact add_mem (hx₁ y hy) (hx₂ y hy)
          zero_mem' := fun y _ => by simp
          smul_mem' := fun c x hx y hy => by
            rw [smul_lie]; exact (LieModule.lowerCentralSeries k L L (a + 1 + b + 1)).smul_mem c (hx y hy)
          lie_mem := fun {z x} hx y hy => by
            have hjac : ⁅⁅z, x⁆, y⁆ = ⁅z, ⁅x, y⁆⁆ - ⁅x, ⁅z, y⁆⁆ := by
              rw [leibniz_lie]; abel
            rw [hjac]
            apply sub_mem
            · exact (LieModule.lowerCentralSeries k L L (a + 1 + b + 1)).lie_mem (hx y hy)
            · exact hx ⁅z, y⁆ ((LieModule.lowerCentralSeries k L L b).lie_mem hy) }
      have hle : LieModule.lowerCentralSeries k L L (a + 1) ≤ M := by
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
        intro u _ v hv y hy
        have hjac : ⁅⁅u, v⁆, y⁆ = ⁅u, ⁅v, y⁆⁆ - ⁅v, ⁅u, y⁆⁆ := by
          rw [leibniz_lie]; abel
        rw [hjac]
        apply sub_mem
        · have hvy : ⁅v, y⁆ ∈ LieModule.lowerCentralSeries k L L (a + b + 1) := ih b v hv y hy
          rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega, LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hvy
        · have huy : ⁅u, y⁆ ∈ LieModule.lowerCentralSeries k L L (b + 1) := by
            rw [LieModule.lowerCentralSeries_succ]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hy
          have h1 := ih (b + 1) v hv ⁅u, y⁆ huy
          rwa [show a + (b + 1) + 1 = a + 1 + b + 1 by omega] at h1
      intro x hx y hy
      exact hle hx y hy
  have hmain : ∀ i,
      (LieModule.lowerCentralSeries k L L i : Submodule k L) ≤
        Hser H i ⊔ (LieModule.lowerCentralSeries k L L (i + 1) : Submodule k L) := by
    intro i
    induction i with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      have h1 : (LieModule.lowerCentralSeries k L L 1 : Submodule k L) =
          (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ : LieIdeal k L).toSubmodule := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]; rfl
      rw [h1, show Hser H 0 = H.toSubmodule from rfl, htop]
      exact le_refl _
    | succ i ih =>
      let M : LieIdeal k L :=
        { toSubmodule := Hser H (i + 1) ⊔ (LieModule.lowerCentralSeries k L L (i + 2) : Submodule k L)
          lie_mem := by
            intro z w hw
            have hz : z ∈ H.toSubmodule ⊔ (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ : LieIdeal k L).toSubmodule := by
              rw [htop]; trivial
            rcases Submodule.mem_sup.mp hz with ⟨h₁, hh₁, g₁, hg₁, rfl⟩
            rcases Submodule.mem_sup.mp hw with ⟨h₂, hh₂, g₂, hg₂, rfl⟩
            have hg₁' : g₁ ∈ LieModule.lowerCentralSeries k L L 1 := by
              rwa [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
            have hexp : ⁅h₁ + g₁, h₂ + g₂⁆ = ⁅h₁, h₂⁆ + ⁅h₁, g₂⁆ + ⁅g₁, h₂⁆ + ⁅g₁, g₂⁆ := by
              rw [add_lie, lie_add, lie_add]; abel
            rw [hexp]
            refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
            · exact Submodule.mem_sup_left (hHser_anti (i + 1) (Submodule.subset_span ⟨h₁, hh₁, h₂, hh₂, rfl⟩))
            · exact Submodule.mem_sup_right ((LieModule.lowerCentralSeries k L L (i + 2)).lie_mem hg₂)
            · apply Submodule.mem_sup_right
              have h1 := hlcs_bracket 1 (i + 1) g₁ hg₁' h₂ (hHser_le_lcs (i + 1) hh₂)
              exact LieModule.antitone_lowerCentralSeries k L L (by omega : i + 2 ≤ 1 + (i + 1) + 1) h1
            · exact Submodule.mem_sup_right ((LieModule.lowerCentralSeries k L L (i + 2)).lie_mem hg₂) }
      have hle : LieModule.lowerCentralSeries k L L (i + 1) ≤ M := by
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
        intro u _ v hv
        have hu : u ∈ H.toSubmodule ⊔ (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ : LieIdeal k L).toSubmodule := by
          rw [htop]; trivial
        rcases Submodule.mem_sup.mp hu with ⟨h₁, hh₁, g₁, hg₁, rfl⟩
        rcases Submodule.mem_sup.mp (ih hv) with ⟨h₂, hh₂, g₂, hg₂, rfl⟩
        have hg₁' : g₁ ∈ LieModule.lowerCentralSeries k L L 1 := by
          rwa [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
        have hexp : ⁅h₁ + g₁, h₂ + g₂⁆ = ⁅h₁, h₂⁆ + ⁅h₁, g₂⁆ + ⁅g₁, h₂⁆ + ⁅g₁, g₂⁆ := by
          rw [add_lie, lie_add, lie_add]; abel
        change ⁅h₁ + g₁, h₂ + g₂⁆ ∈ Hser H (i + 1) ⊔ (LieModule.lowerCentralSeries k L L (i + 2) : Submodule k L)
        rw [hexp]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨h₁, hh₁, h₂, hh₂, rfl⟩)
        · apply Submodule.mem_sup_right
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top h₁) hg₂
        · apply Submodule.mem_sup_right
          have := hlcs_bracket 1 i g₁ hg₁' h₂ (hHser_le_lcs i hh₂)
          rwa [show 1 + i + 1 = i + 2 by omega] at this
        · apply Submodule.mem_sup_right
          have h1 := hlcs_bracket 1 (i + 1) g₁ hg₁' g₂ hg₂
          exact LieModule.antitone_lowerCentralSeries k L L (by omega : i + 2 ≤ 1 + (i + 1) + 1) h1
      exact hle
  have hstep : ∀ i : ℕ,
      (LieModule.lowerCentralSeries k L L i : Submodule k L) ≤
        H.toSubmodule ⊔ (LieModule.lowerCentralSeries k L L (i + 1) : Submodule k L) :=
    fun i => le_trans (hmain i) (sup_le_sup_right (hHser_le_H i) _)
  have hreach : ∀ m : ℕ, (⊤ : Submodule k L) ≤
      H.toSubmodule ⊔ (LieModule.lowerCentralSeries k L L m : Submodule k L) := by
    intro m
    induction m with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]; exact le_sup_right
    | succ m ih =>
      refine le_trans ih (sup_le le_sup_left ?_)
      exact hstep m
  rcases LieModule.IsNilpotent.nilpotent k L L with ⟨m, hm⟩
  have hle := hreach m
  have hm' : (LieModule.lowerCentralSeries k L L m : Submodule k L) = ⊥ := by
    rw [hm]; rfl
  rw [hm', sup_bot_eq] at hle
  exact hH.ne (LieSubalgebra.toSubmodule_injective (top_le_iff.mp hle))

lemma exists_dual_zero_of_not_mem {k : Type u} [Field k] {V : Type u}
    [AddCommGroup V] [Module k V] (S : Submodule k V) {v : V} (hv : v ∉ S) :
    ∃ φ : V →ₗ[k] k, (∀ x ∈ S, φ x = 0) ∧ φ v ≠ 0 := by
  let q : V ⧸ S := S.mkQ v
  have hq : q ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let L : Submodule k (V ⧸ S) := Submodule.span k {q}
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let proj : (V ⧸ S) →ₗ[k] L := Submodule.linearProjOfIsCompl L C hC
  let eL : k ≃ₗ[k] L :=
    { toFun := fun c => ⟨c • q, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
      map_add' := fun a b => Subtype.ext (add_smul a b q)
      map_smul' := fun a b => Subtype.ext (mul_smul a b q)
      invFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
      left_inv := fun c => by
        have hspec := Classical.choose_spec
          (Submodule.mem_span_singleton.mp (Submodule.smul_mem L c (Submodule.subset_span rfl)))
        exact smul_left_injective k hq hspec
      right_inv := fun x => by
        apply Subtype.ext
        exact Classical.choose_spec (Submodule.mem_span_singleton.mp x.2) }
  let φ : V →ₗ[k] k := eL.symm.toLinearMap.comp (proj.comp S.mkQ)
  refine ⟨φ, ?_, ?_⟩
  · intro x hx
    simp only [φ, LinearMap.comp_apply]
    have hx0 : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
    rw [hx0, map_zero, map_zero]
  · simp only [φ, LinearMap.comp_apply]
    have hqL : q ∈ L := Submodule.subset_span rfl
    have hproj : proj q = ⟨q, hqL⟩ := Submodule.linearProjOfIsCompl_apply_left hC ⟨q, hqL⟩
    change eL.symm (proj q) ≠ 0
    rw [hproj]
    have he1 : eL 1 = ⟨q, hqL⟩ := Subtype.ext (one_smul k q)
    rw [← he1, eL.symm_apply_apply]
    exact one_ne_zero

-- Section 5: Hockey-stick differential formula and λ(logM(expM U * expM V)) = λ U + λ V

def adNeg {k : Type u} [Field k] {n : ℕ}
    (W B : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) k :=
  B * W - W * B

lemma mul_pow_eq_sum_adNeg {k : Type u} [Field k] {n : ℕ}
    (W B : Matrix (Fin n) (Fin n) k) (b : ℕ) :
    B * W ^ b = ∑ r ∈ Finset.range (b + 1), (b.choose r : k) • (W ^ (b - r) * (adNeg W)^[r] B) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    have hstep : ∀ r ∈ Finset.range (b + 1),
        ((b.choose r : k) • (W ^ (b - r) * (adNeg W)^[r] B)) * W =
        (b.choose r : k) • (W ^ (b + 1 - r) * (adNeg W)^[r] B) +
        (b.choose r : k) • (W ^ (b - r) * (adNeg W)^[r + 1] B) := by
      intro r hr
      have hrb : r ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [smul_mul_assoc, mul_assoc]
      have hcomm : (adNeg W)^[r] B * W = W * (adNeg W)^[r] B + (adNeg W)^[r + 1] B := by
        rw [Function.iterate_succ_apply']; simp [adNeg]
      rw [hcomm, mul_add, smul_add, ← mul_assoc, ← pow_succ, show b - r + 1 = b + 1 - r by omega]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    -- Reindex second sum and use Pascal's identity
    rw [Finset.sum_range_succ (f := fun r => ((b + 1).choose r : k) • (W ^ (b + 1 - r) * (adNeg W)^[r] B))]
    rw [Finset.sum_range_succ' (f := fun r => ((b + 1).choose r : k) • (W ^ (b + 1 - r) * (adNeg W)^[r] B))]
    rw [Finset.sum_range_succ' (f := fun r => (b.choose r : k) • (W ^ (b + 1 - r) * (adNeg W)^[r] B))]
    rw [Finset.sum_range_succ (f := fun r => (b.choose r : k) • (W ^ (b - r) * (adNeg W)^[r + 1] B))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, pow_zero, one_mul,
      Nat.choose_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib, Nat.succ_sub_succ_eq_sub]
    abel

lemma adNeg_mem_derived {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {W B : Matrix (Fin n) (Fin n) k} (hW : W ∈ lieSet G) (hB : B ∈ lieSet G) :
    ∀ r : ℕ, (adNeg W)^[r] B ∈ lieSet G := by
  intro r
  induction r with
  | zero => exact hB
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact lie_mem_lieSet hn (le_refl G) hGclosed hGunip ih hW

lemma mul_adNeg_eq_zero_of_large {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {W B : Matrix (Fin n) (Fin n) k} (hW : W ∈ lieSet G) (hB : B ∈ lieSet G)
    (m r : ℕ) (hmr : n ≤ m + r + 1) :
    W ^ m * (adNeg W)^[r] B = 0 := by
  have hprod0 := lie_prod_n_eq_zero hn hGclosed hGunip
  have hspan : ∀ r : ℕ, (adNeg W)^[r] B ∈
      Submodule.span k {M : Matrix (Fin n) (Fin n) k |
        ∃ L : List (Matrix (Fin n) (Fin n) k), L.length = r + 1 ∧ (∀ U ∈ L, U ∈ lieSet G) ∧ M = L.prod} := by
    intro r
    induction r with
    | zero =>
      refine Submodule.subset_span ⟨[B], rfl, ?_, by simp⟩
      rintro U hU; simp only [List.mem_singleton] at hU; rwa [hU]
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      refine Submodule.span_induction
        (p := fun M _ => adNeg W M ∈ Submodule.span k {M' : Matrix (Fin n) (Fin n) k |
          ∃ L : List (Matrix (Fin n) (Fin n) k), L.length = r + 1 + 1 ∧ (∀ U ∈ L, U ∈ lieSet G) ∧ M' = L.prod})
        ?_ ?_ ?_ ?_ ih
      · rintro M ⟨L, hlen, hL, rfl⟩
        refine Submodule.sub_mem _ ?_ ?_
        · refine Submodule.subset_span ⟨L ++ [W], by simp [hlen], ?_, by simp⟩
          rintro U hU
          rcases List.mem_append.mp hU with hU' | hU'
          · exact hL U hU'
          · simp only [List.mem_singleton] at hU'; rwa [hU']
        · refine Submodule.subset_span ⟨W :: L, by simp [hlen], ?_, by simp⟩
          rintro U hU
          rcases List.mem_cons.mp hU with rfl | hU'
          · exact hW
          · exact hL U hU'
      · simp [adNeg]
      · intro M₁ M₂ _ _ h1 h2
        have : adNeg W (M₁ + M₂) = adNeg W M₁ + adNeg W M₂ := by simp [adNeg]; noncomm_ring
        rw [this]; exact Submodule.add_mem _ h1 h2
      · intro c M _ hM
        have : adNeg W (c • M) = c • adNeg W M := by simp [adNeg, smul_sub, smul_mul_assoc, mul_smul_comm]
        rw [this]; exact Submodule.smul_mem _ c hM
  refine Submodule.span_induction (p := fun M _ => W ^ m * M = 0) ?_ ?_ ?_ ?_ (hspan r)
  · rintro M ⟨L, hlen, hL, rfl⟩
    let Lfull := List.replicate m W ++ L
    have hfull_len : Lfull.length = m + r + 1 := by simp [Lfull, hlen]; omega
    have hfull_prod : Lfull.prod = W ^ m * L.prod := by simp [Lfull]
    rw [← hfull_prod]
    have hsplit : Lfull = Lfull.take n ++ Lfull.drop n := (List.take_append_drop n Lfull).symm
    rw [hsplit, List.prod_append]
    have htake0 : (Lfull.take n).prod = 0 := hprod0 (Lfull.take n) (by simp [hfull_len, hmr])
      (fun U hU => by
        have hmem := List.mem_of_mem_take hU
        rcases List.mem_append.mp hmem with h1 | h2
        · rw [List.eq_of_mem_replicate h1]; exact hW
        · exact hL U h2)
    rw [htake0, zero_mul]
  · simp
  · intro M₁ M₂ _ _ h1 h2; rw [mul_add, h1, h2, add_zero]
  · intro c M _ hM; rw [mul_smul_comm, hM, smul_zero]

lemma deriv_expM_eq {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {W B : Matrix (Fin n) (Fin n) k} (hW : W ∈ lieSet G) (hB : B ∈ lieSet G) :
    (∑ j ∈ Finset.Ico 1 n, ((j.factorial : k)⁻¹) •
      ∑ a ∈ Finset.range j, W ^ a * B * W ^ (j - 1 - a)) =
    expM (k := k) W * ∑ r ∈ Finset.range n, (((r + 1).factorial : k)⁻¹) • (adNeg W)^[r] B := by
  -- Expand RHS: ∑ m < n, ∑ r < n, (m! (r+1)!)⁻¹ W^m * adNeg^r B; terms with m + r + 1 ≥ n vanish!
  have hvanish : ∀ m r : ℕ, n ≤ m + r + 1 → W ^ m * (adNeg W)^[r] B = 0 :=
    fun m r hmr => mul_adNeg_eq_zero_of_large hn hGclosed hGunip hW hB m r hmr
  -- Rewrite LHS using mul_pow_eq_sum_adNeg
  have hlhs_expand : ∀ j ∈ Finset.Ico 1 n,
      (∑ a ∈ Finset.range j, W ^ a * B * W ^ (j - 1 - a)) =
      ∑ r ∈ Finset.range j, ((j.choose (r + 1) : k) • (W ^ (j - 1 - r) * (adNeg W)^[r] B)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hstep : ∀ a ∈ Finset.range j,
        W ^ a * B * W ^ (j - 1 - a) =
        ∑ r ∈ Finset.range (j - 1 - a + 1),
          (((j - 1 - a).choose r : k) • (W ^ (j - 1 - r) * (adNeg W)^[r] B)) := by
      intro a ha
      have haj : a < j := Finset.mem_range.mp ha
      rw [mul_assoc, mul_pow_eq_sum_adNeg W B (j - 1 - a), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hra : r ≤ j - 1 - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_smul_comm, ← mul_assoc, ← pow_add, show a + (j - 1 - a - r) = j - 1 - r by omega]
    rw [Finset.sum_congr rfl hstep]
    -- Extend inner sum to Finset.range j using choose = 0 when r > j - 1 - a
    have hext : ∀ a ∈ Finset.range j,
        (∑ r ∈ Finset.range (j - 1 - a + 1),
          ((j - 1 - a).choose r : k) • (W ^ (j - 1 - r) * (adNeg W)^[r] B)) =
        ∑ r ∈ Finset.range j,
          ((j - 1 - a).choose r : k) • (W ^ (j - 1 - r) * (adNeg W)^[r] B) := by
      intro a ha
      have haj : a < j := Finset.mem_range.mp ha
      refine Finset.sum_subset (Finset.range_mono (by omega)) (fun r _ hr => ?_)
      have hgt : j - 1 - a < r := by
        simp only [Finset.mem_range, not_lt] at hr; omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [← Finset.sum_smul]
    congr 1
    have hhs : ∑ a ∈ Finset.range j, (j - 1 - a).choose r = j.choose (r + 1) := by
      have hhs0 : ∀ m : ℕ, ∑ b ∈ Finset.range m, b.choose r = m.choose (r + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
      rw [← hhs0 j]
      exact Finset.sum_range_reflect (fun b => b.choose r) j
    exact_mod_cast hhs
  rw [Finset.sum_congr rfl (fun j hj => by rw [hlhs_expand j hj])]
  simp_rw [Finset.smul_sum, smul_smul]
  have hcoeff : ∀ j ∈ Finset.Ico 1 n, ∀ r ∈ Finset.range j,
      ((j.factorial : k)⁻¹ * (j.choose (r + 1) : k)) =
        (((j - 1 - r).factorial : k)⁻¹ * (((r + 1).factorial : k)⁻¹)) := by
    intro j hj r hr
    have hrj : r + 1 ≤ j := Finset.mem_range.mp hr
    have hch : (j.choose (r + 1) : k) * ((r + 1).factorial : k) * ((j - (r + 1)).factorial : k) =
        (j.factorial : k) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
    have hf1 : ((r + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((j - 1 - r).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub : j - (r + 1) = j - 1 - r := by omega
    rw [hsub] at hch
    apply mul_left_cancel₀ hfj
    rw [← mul_assoc, mul_inv_cancel₀ hfj, one_mul, ← hch]
    field_simp [hf1, hf2]
  have hlhs2 : ∑ j ∈ Finset.Ico 1 n, ∑ r ∈ Finset.range j,
      ((j.factorial : k)⁻¹ * (j.choose (r + 1) : k)) • (W ^ (j - 1 - r) * (adNeg W)^[r] B) =
      ∑ j ∈ Finset.Ico 1 n, ∑ r ∈ Finset.range j,
        (((j - 1 - r).factorial : k)⁻¹ * (((r + 1).factorial : k)⁻¹)) •
          (W ^ (j - 1 - r) * (adNeg W)^[r] B) := by
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun r hr => ?_))
    rw [hcoeff j hj r hr]
  rw [hlhs2]
  have hrhs_eq : expM (k := k) W * ∑ r ∈ Finset.range n, (((r + 1).factorial : k)⁻¹) • (adNeg W)^[r] B =
      ∑ p ∈ Finset.range n ×ˢ Finset.range n,
        ((p.1.factorial : k)⁻¹ * ((p.2 + 1).factorial : k)⁻¹) • (W ^ p.1 * (adNeg W)^[p.2] B) := by
    rw [Finset.sum_product, expM, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Algebra.algebraMap_self, RingHom.id_apply, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_smul_comm, smul_smul]
  rw [hrhs_eq]
  have hrhs_filt : ∑ p ∈ Finset.range n ×ˢ Finset.range n,
      ((p.1.factorial : k)⁻¹ * ((p.2 + 1).factorial : k)⁻¹) • (W ^ p.1 * (adNeg W)^[p.2] B) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 + 1 < n),
        ((p.1.factorial : k)⁻¹ * ((p.2 + 1).factorial : k)⁻¹) • (W ^ p.1 * (adNeg W)^[p.2] B) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
    have hge : n ≤ p.1 + p.2 + 1 := by
      simp only [Finset.mem_filter, not_and, not_lt] at hnot; exact hnot hp
    rw [hvanish p.1 p.2 hge, smul_zero]
  rw [hrhs_filt, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => (x.1 - 1 - x.2, x.2))
    (fun p => ⟨p.1 + p.2 + 1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨m, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
    omega
  · rintro ⟨j, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at h
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨m, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact Prod.ext (by dsimp; omega) rfl
  · rintro ⟨j, r⟩ _
    rfl

lemma mul_expM_eq_expM_mul_adNeg {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    {W B : Matrix (Fin n) (Fin n) k} (hW : W ∈ lieSet G) (hB : B ∈ lieSet G) :
    B * expM (k := k) W =
      expM (k := k) W * ∑ r ∈ Finset.range n, ((r.factorial : k)⁻¹) • (adNeg W)^[r] B := by
  have hvanish : ∀ m r : ℕ, n ≤ m + r + 1 → W ^ m * (adNeg W)^[r] B = 0 :=
    fun m r hmr => mul_adNeg_eq_zero_of_large hn hGclosed hGunip hW hB m r hmr
  have hlhs_init : B * expM (k := k) W =
      ∑ b ∈ Finset.range n, (b.factorial : k)⁻¹ • (B * W ^ b) := by
    simp only [expM, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum, mul_smul_comm]
  have hlhs : ∑ b ∈ Finset.range n, (b.factorial : k)⁻¹ • (B * W ^ b) =
      ∑ b ∈ Finset.range n, ∑ r ∈ Finset.range (b + 1),
        (((b - r).factorial : k)⁻¹ * (r.factorial : k)⁻¹) • (W ^ (b - r) * (adNeg W)^[r] B) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [mul_pow_eq_sum_adNeg W B b, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [smul_smul]
    congr 1
    have hrb : r ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hch : (b.choose r : k) * (r.factorial : k) * ((b - r).factorial : k) = (b.factorial : k) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrb
    have hf1 : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((b - r).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfb : (b.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply mul_left_cancel₀ hfb
    rw [← mul_assoc, mul_inv_cancel₀ hfb, one_mul, ← hch]
    field_simp [hf1, hf2]
  have hrhs_eq : expM (k := k) W * ∑ r ∈ Finset.range n, ((r.factorial : k)⁻¹) • (adNeg W)^[r] B =
      ∑ p ∈ Finset.range n ×ˢ Finset.range n,
        ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) • (W ^ p.1 * (adNeg W)^[p.2] B) := by
    rw [Finset.sum_product, expM, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Algebra.algebraMap_self, RingHom.id_apply, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_smul_comm, smul_smul]
  rw [hlhs_init, hlhs, hrhs_eq]
  have hrhs_filt : ∑ p ∈ Finset.range n ×ˢ Finset.range n,
      ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) • (W ^ p.1 * (adNeg W)^[p.2] B) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        ((p.1.factorial : k)⁻¹ * (p.2.factorial : k)⁻¹) • (W ^ p.1 * (adNeg W)^[p.2] B) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
    have hge : n ≤ p.1 + p.2 := by
      simp only [Finset.mem_filter, not_and, not_lt] at hnot; exact hnot hp
    rw [hvanish p.1 p.2 (by omega), smul_zero]
  rw [hrhs_filt, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => (x.1 - x.2, x.2))
    (fun p => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨m, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · rintro ⟨b, r⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨m, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact Prod.ext (by dsimp; omega) rfl
  · rintro ⟨b, r⟩ _
    rfl

-- Derivative of matrix polynomials

noncomputable def derivMat {k : Type u} [Field k] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (Polynomial k)) : Matrix (Fin n) (Fin n) (Polynomial k) :=
  Matrix.of (fun i j => Polynomial.derivative (P i j))

lemma derivMat_add {k : Type u} [Field k] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) (Polynomial k)) :
    derivMat (P + Q) = derivMat P + derivMat Q := by
  ext i j; simp [derivMat]

lemma derivMat_smul_C {k : Type u} [Field k] {n : ℕ}
    (c : k) (P : Matrix (Fin n) (Fin n) (Polynomial k)) :
    derivMat ((algebraMap k (Polynomial k) c) • P) = (algebraMap k (Polynomial k) c) • derivMat P := by
  apply Matrix.ext; intro i j
  change Polynomial.derivative (Polynomial.C c * P i j) = Polynomial.C c * Polynomial.derivative (P i j)
  simp

lemma derivMat_sum {k : Type u} [Field k] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) (Polynomial k)) :
    derivMat (∑ i ∈ s, f i) = ∑ i ∈ s, derivMat (f i) := by
  apply Matrix.ext; intro a b; simp [derivMat, Matrix.sum_apply, map_sum]

lemma derivMat_mul {k : Type u} [Field k] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) (Polynomial k)) :
    derivMat (P * Q) = derivMat P * Q + P * derivMat Q := by
  apply Matrix.ext; intro i j
  simp [derivMat, Matrix.mul_apply, map_sum, Polynomial.derivative_mul, Finset.sum_add_distrib]

lemma derivMat_pow {k : Type u} [Field k] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (Polynomial k)) (j : ℕ) :
    derivMat (P ^ j) = ∑ a ∈ Finset.range j, P ^ a * derivMat P * P ^ (j - 1 - a) := by
  induction j with
  | zero =>
    apply Matrix.ext; intro i j
    change Polynomial.derivative ((1 : Matrix (Fin n) (Fin n) (Polynomial k)) i j) = 0
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  | succ j ih =>
    have hsplit : ∑ a ∈ Finset.range (j + 1), P ^ a * derivMat P * P ^ (j + 1 - 1 - a) =
        (∑ a ∈ Finset.range j, P ^ a * derivMat P * P ^ (j - a)) + P ^ j * derivMat P := by
      have hlast : P ^ j * derivMat P * P ^ (j + 1 - 1 - j) = P ^ j * derivMat P := by
        rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      rw [Finset.sum_range_succ, hlast]
      refine congrArg (· + P ^ j * derivMat P) ?_
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Nat.add_sub_cancel]
    rw [pow_succ, derivMat_mul, ih, Finset.sum_mul, hsplit]
    refine congrArg (· + P ^ j * derivMat P) ?_
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have haj : a < j := Finset.mem_range.mp ha
    have hexp : j - 1 - a + 1 = j - a := by omega
    rw [mul_assoc (P ^ a * derivMat P), ← pow_succ, hexp]

lemma derivMat_expM {k : Type u} [Field k] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (Polynomial k)) :
    derivMat (expM (k := k) P) =
      ∑ j ∈ Finset.Ico 1 n, (algebraMap k (Polynomial k) ((j.factorial : k)⁻¹)) •
        ∑ a ∈ Finset.range j, P ^ a * derivMat P * P ^ (j - 1 - a) := by
  simp only [expM, derivMat_sum]
  have h0 : derivMat ((algebraMap k (Polynomial k) ((Nat.factorial 0 : k)⁻¹)) • P ^ 0) = 0 := by
    rw [derivMat_smul_C, derivMat_pow]; simp
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [show Finset.range n = insert 0 (Finset.Ico 1 n) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
    rw [Finset.sum_insert (by simp), h0, zero_add]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [derivMat_smul_C, derivMat_pow]

lemma eval_derivMat_expM_smul {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) k) (hU : U ^ n = 0) (t : k) :
    (Polynomial.evalRingHom t).mapMatrix
      (derivMat (expM (k := k) ((Polynomial.X : Polynomial k) • Polynomial.C.mapMatrix U))) =
    expM (k := k) (t • U) * U := by
  let Uc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix U
  have h1 : derivMat (expM (k := k) ((Polynomial.X : Polynomial k) • Uc)) =
      expM (k := k) ((Polynomial.X : Polynomial k) • Uc) * Uc := by
    have hcomm : ∀ a b : ℕ, ((Polynomial.X : Polynomial k) • Uc) ^ a * Uc *
        ((Polynomial.X : Polynomial k) • Uc) ^ b =
        ((Polynomial.X : Polynomial k) ^ (a + b)) • (Uc ^ (a + b) * Uc) := by
      intro a b
      rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        smul_smul, mul_comm (Polynomial.X ^ b), ← pow_add]
      congr 1
      rw [mul_assoc, ← pow_succ', ← pow_succ, ← pow_add, add_assoc]
    have hUc_nil : Uc ^ n = 0 := by
      have : Uc ^ n = Polynomial.C.mapMatrix (U ^ n) := (map_pow _ U n).symm
      rw [this, hU, map_zero]
    rw [derivMat_expM]
    have hderivX : derivMat ((Polynomial.X : Polynomial k) • Uc) = Uc := by
      apply Matrix.ext; intro i j
      rw [derivMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
      simp [Uc, RingHom.mapMatrix_apply, Matrix.map_apply]
    simp_rw [hderivX]
    have hterm : ∀ j ∈ Finset.Ico 1 n,
        (algebraMap k (Polynomial k) ((j.factorial : k)⁻¹)) •
          ∑ a ∈ Finset.range j, ((Polynomial.X : Polynomial k) • Uc) ^ a * Uc *
            ((Polynomial.X : Polynomial k) • Uc) ^ (j - 1 - a) =
        (algebraMap k (Polynomial k) (((j - 1).factorial : k)⁻¹)) •
          (((Polynomial.X : Polynomial k) • Uc) ^ (j - 1) * Uc) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hsum : ∑ a ∈ Finset.range j, ((Polynomial.X : Polynomial k) • Uc) ^ a * Uc *
          ((Polynomial.X : Polynomial k) • Uc) ^ (j - 1 - a) =
          j • (((Polynomial.X : Polynomial k) • Uc) ^ (j - 1) * Uc) := by
        have hconst : ∀ a ∈ Finset.range j,
            ((Polynomial.X : Polynomial k) • Uc) ^ a * Uc *
              ((Polynomial.X : Polynomial k) • Uc) ^ (j - 1 - a) =
            ((Polynomial.X : Polynomial k) • Uc) ^ (j - 1) * Uc := by
          intro a ha
          have haj : a < j := Finset.mem_range.mp ha
          rw [hcomm, show a + (j - 1 - a) = j - 1 by omega, smul_pow, smul_mul_assoc]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
      rw [hsum]
      have hfac : (j.factorial : k) = (j : k) * ((j - 1).factorial : k) := by
        cases j with
        | zero => omega
        | succ m => rw [Nat.factorial_succ]; simp
      have hjne : (j : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfne : ((j - 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsc : (j.factorial : k)⁻¹ * (j : k) = ((j - 1).factorial : k)⁻¹ := by
        rw [hfac]; field_simp [hjne, hfne]
      apply Matrix.ext; intro a b
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap k (Polynomial k)) j, ← map_mul, hsc]
    rw [Finset.sum_congr rfl hterm]
    simp only [expM, Finset.sum_mul, smul_mul_assoc]
    rw [show Finset.range n = insert (n - 1) (Finset.range (n - 1)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hlast : (algebraMap k (Polynomial k) (((n - 1).factorial : k)⁻¹)) •
        (((Polynomial.X : Polynomial k) • Uc) ^ (n - 1) * Uc) = 0 := by
      rw [smul_pow, smul_mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega, hUc_nil, smul_zero,
        smul_zero]
    rw [hlast, zero_add]
    refine Finset.sum_nbij' (fun j => j - 1) (fun m => m + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
    · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; omega
    · intro m _; omega
    · intro _ _; rfl
  rw [h1, map_mul]
  change (Polynomial.aeval t).toRingHom.mapMatrix (expM (k := k) _) * _ = _
  rw [mapMatrix_expM]
  congr 1
  · congr 1
    apply Matrix.ext; intro i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul]
    simp [Uc, RingHom.mapMatrix_apply, Matrix.map_apply]
  · apply Matrix.ext; intro i j; simp [Uc, RingHom.mapMatrix_apply, Matrix.map_apply]

lemma matrix_eq_sum_single {k : Type u} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : k) := by
  apply Matrix.ext; intro a b
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia; exact Finset.sum_eq_zero (fun j _ => by simp [hia])
  · intro h; exact absurd (Finset.mem_univ a) h

lemma linearMap_matrix_eq_sum {k : Type u} [Field k] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (M : Matrix (Fin n) (Fin n) k) :
    φ M = ∑ i : Fin n, ∑ j : Fin n, φ (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

lemma linear_logM_mul_eq_add {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    (hGclosed : IsZariskiClosed (subgroupMatrices G))
    (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
    (φ : Matrix (Fin n) (Fin n) k →ₗ[k] k)
    (hφ : ∀ U ∈ lieSet G, ∀ V ∈ lieSet G, φ (U * V - V * U) = 0)
    {U V : Matrix (Fin n) (Fin n) k} (hU : U ∈ lieSet G) (hV : V ∈ lieSet G) :
    φ (logM (k := k) (expM (k := k) U * expM (k := k) V)) = φ U + φ V := by
  let Uc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix U
  let Vc : Matrix (Fin n) (Fin n) (Polynomial k) := Polynomial.C.mapMatrix V
  let Xmat : Matrix (Fin n) (Fin n) (Polynomial k) :=
    expM (k := k) ((Polynomial.X : Polynomial k) • Uc) *
      expM (k := k) ((Polynomial.X : Polynomial k) • Vc)
  let Y : Matrix (Fin n) (Fin n) (Polynomial k) := logM (k := k) Xmat
  have hU_nil : U ^ n = 0 := pow_n_eq_zero_of_mem_lieSet (le_refl G) hGunip hU
  have hV_nil : V ^ n = 0 := pow_n_eq_zero_of_mem_lieSet (le_refl G) hGunip hV
  have hX_eval : ∀ t : k, (Polynomial.evalRingHom t).mapMatrix Xmat =
      expM (k := k) (t • U) * expM (k := k) (t • V) := by
    intro t
    change (Polynomial.aeval t).toRingHom.mapMatrix _ = _
    rw [map_mul, mapMatrix_expM, mapMatrix_expM]
    congr 2
    · apply Matrix.ext; intro a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul]
      simp [Uc, RingHom.mapMatrix_apply, Matrix.map_apply]
    · apply Matrix.ext; intro a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul]
      simp [Vc, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hY_eval : ∀ t : k, (Polynomial.evalRingHom t).mapMatrix Y =
      logM (k := k) (expM (k := k) (t • U) * expM (k := k) (t • V)) := by
    intro t
    change (Polynomial.aeval t).toRingHom.mapMatrix _ = _
    rw [mapMatrix_logM]
    exact congrArg (logM (k := k)) (hX_eval t)
  have hY_mem : ∀ t : k, (Polynomial.evalRingHom t).mapMatrix Y ∈ lieSet G := by
    intro t
    rw [hY_eval t]
    exact ⟨_, mem_subgroupMatrices_mul
      (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hU t)
      (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hV t), rfl⟩
  -- Every coefficient matrix of Y lies in lieSet G, so (derivMat Y)(t) ∈ lieSet G for all t
  have hY_deriv_mem : ∀ t : k, (Polynomial.evalRingHom t).mapMatrix (derivMat Y) ∈ lieSet G := by
    intro t
    -- Wait: Y(t) ∈ lieSet G for all t ∈ k, and lieSet G is a finite-dim k-subspace, so every coeff matrix of Y is in lieSet G!
    let gSub : Submodule k (Matrix (Fin n) (Fin n) k) :=
      Submodule.map (matLieEquiv k n).toLinearMap (lieOf hn (le_refl G) hGclosed hGunip).toSubmodule
    by_contra hnot
    have hnot' : (Polynomial.evalRingHom t).mapMatrix (derivMat Y) ∉ gSub := by
      rintro ⟨⟨M⟩, hM, rfl⟩; exact hnot hM
    obtain ⟨ψ, hψ_zero, hψ_ne⟩ := exists_dual_zero_of_not_mem gSub hnot'
    let q : Polynomial k := ∑ i : Fin n, ∑ j : Fin n,
      Polynomial.C (ψ (Matrix.single i j 1)) * Y i j
    have hq_eval : ∀ c : k, q.eval c = ψ ((Polynomial.evalRingHom c).mapMatrix Y) := by
      intro c
      rw [linearMap_matrix_eq_sum ψ]
      simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
    have hq_deriv_eval : (Polynomial.derivative q).eval t =
        ψ ((Polynomial.evalRingHom t).mapMatrix (derivMat Y)) := by
      rw [linearMap_matrix_eq_sum ψ]
      simp only [q, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_C, derivMat, Matrix.of_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
    have hq0 : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → k)) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨m, rfl⟩
      change q.eval (m : k) = 0
      rw [hq_eval]
      exact hψ_zero _ ⟨⟨_⟩, hY_mem (m : k), rfl⟩
    rw [hq0, map_zero, Polynomial.eval_zero] at hq_deriv_eval
    exact hψ_ne hq_deriv_eval.symm
  -- Identity of matrix polynomials: expM Y = Xmat
  have hexpY_eq : expM (k := k) Y = Xmat := by
    apply Matrix.ext; intro i j
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → k)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨m, rfl⟩
    change ((expM (k := k) Y) i j - Xmat i j).eval (m : k) = 0
    rw [Polynomial.eval_sub, sub_eq_zero]
    have h1 := mapMatrix_expM (k := k) (Polynomial.aeval ((m : k))) Y
    have h2 : (Polynomial.evalRingHom (m : k)).mapMatrix (expM (k := k) Y) =
        expM (k := k) ((Polynomial.evalRingHom (m : k)).mapMatrix Y) := h1
    have hmem_X : (Polynomial.evalRingHom (m : k)).mapMatrix Xmat ∈ subgroupMatrices G := by
      rw [hX_eval]
      exact mem_subgroupMatrices_mul
        (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hU _)
        (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hV _)
    have h3 : expM (k := k) ((Polynomial.evalRingHom (m : k)).mapMatrix Y) =
        (Polynomial.evalRingHom (m : k)).mapMatrix Xmat := by
      rw [hY_eval, ← hX_eval]
      exact expM_logM hn _ (sub_one_pow_n_eq_zero hGunip hmem_X)
    have h4 := congrArg (fun M => M i j) (h2.trans h3)
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h4
  -- Define q(T) = φ(Y(T)) as a Polynomial k
  let q : Polynomial k := ∑ i : Fin n, ∑ j : Fin n,
    Polynomial.C (φ (Matrix.single i j 1)) * Y i j
  have hq_eval : ∀ t : k, q.eval t = φ ((Polynomial.evalRingHom t).mapMatrix Y) := by
    intro t
    rw [linearMap_matrix_eq_sum φ]
    simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
  have hq_deriv_eval : ∀ t : k, (Polynomial.derivative q).eval t =
      φ ((Polynomial.evalRingHom t).mapMatrix (derivMat Y)) := by
    intro t
    rw [linearMap_matrix_eq_sum φ]
    simp only [q, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, derivMat, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
  -- Show (Polynomial.derivative q).eval t = φ U + φ V for all t : k
  have hq_deriv_const : ∀ t : k, (Polynomial.derivative q).eval t = φ U + φ V := by
    intro t
    rw [hq_deriv_eval t]
    set W := (Polynomial.evalRingHom t).mapMatrix Y
    set B := (Polynomial.evalRingHom t).mapMatrix (derivMat Y)
    have hW : W ∈ lieSet G := hY_mem t
    have hB : B ∈ lieSet G := hY_deriv_mem t
    -- Differentiate expM Y = Xmat and evaluate at t
    have hdiff := congrArg (fun M => (Polynomial.evalRingHom t).mapMatrix (derivMat M)) hexpY_eq
    have hlhs_t : (Polynomial.evalRingHom t).mapMatrix (derivMat (expM (k := k) Y)) =
        expM (k := k) W * ∑ r ∈ Finset.range n, (((r + 1).factorial : k)⁻¹) • (adNeg W)^[r] B := by
      rw [derivMat_expM]
      have hmap : (Polynomial.evalRingHom t).mapMatrix
          (∑ j ∈ Finset.Ico 1 n, (algebraMap k (Polynomial k) ((j.factorial : k)⁻¹)) •
            ∑ a ∈ Finset.range j, Y ^ a * derivMat Y * Y ^ (j - 1 - a)) =
          ∑ j ∈ Finset.Ico 1 n, ((j.factorial : k)⁻¹) •
            ∑ a ∈ Finset.range j, W ^ a * B * W ^ (j - 1 - a) := by
        simp only [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hsc : ∀ (c : k) (M : Matrix (Fin n) (Fin n) (Polynomial k)),
            (Polynomial.evalRingHom t).mapMatrix ((algebraMap k (Polynomial k) c) • M) =
              c • (Polynomial.evalRingHom t).mapMatrix M := by
          intro c M; ext a b; simp [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [hsc, map_sum]
        refine congrArg (fun M => ((j.factorial : k)⁻¹) • M) (Finset.sum_congr rfl (fun a _ => ?_))
        simp [W, B, map_mul, map_pow]
      rw [hmap]
      exact deriv_expM_eq hn hGclosed hGunip hW hB
    have hrhs_t : (Polynomial.evalRingHom t).mapMatrix (derivMat Xmat) =
        expM (k := k) W *
          ((∑ r ∈ Finset.range n, ((r.factorial : k)⁻¹) • (adNeg (t • V))^[r] U) + V) := by
      have hdm : derivMat Xmat =
          derivMat (expM (k := k) ((Polynomial.X : Polynomial k) • Uc)) *
            expM (k := k) ((Polynomial.X : Polynomial k) • Vc) +
          expM (k := k) ((Polynomial.X : Polynomial k) • Uc) *
            derivMat (expM (k := k) ((Polynomial.X : Polynomial k) • Vc)) :=
        derivMat_mul _ _
      rw [hdm, map_add, map_mul, map_mul,
        eval_derivMat_expM_smul hn U hU_nil t, eval_derivMat_expM_smul hn V hV_nil t]
      have hEU : (Polynomial.evalRingHom t).mapMatrix
          (expM (k := k) ((Polynomial.X : Polynomial k) • Uc)) =
          expM (k := k) (t • U) := by
        change (Polynomial.aeval t).toRingHom.mapMatrix _ = _
        rw [mapMatrix_expM]; congr 1; apply Matrix.ext; intro a b
        simp [Uc, RingHom.mapMatrix_apply, Matrix.map_apply]
        exact mul_comm _ _
      have hEV : (Polynomial.evalRingHom t).mapMatrix
          (expM (k := k) ((Polynomial.X : Polynomial k) • Vc)) =
          expM (k := k) (t • V) := by
        change (Polynomial.aeval t).toRingHom.mapMatrix _ = _
        rw [mapMatrix_expM]; congr 1; apply Matrix.ext; intro a b
        simp [Vc, RingHom.mapMatrix_apply, Matrix.map_apply]
        exact mul_comm _ _
      rw [hEU, hEV]
      have hEW : expM (k := k) W = expM (k := k) (t • U) * expM (k := k) (t • V) := by
        rw [← hX_eval t, show W = logM (k := k) ((Polynomial.evalRingHom t).mapMatrix Xmat) by
          dsimp only [W]; rw [hY_eval, hX_eval]]
        have hmem_X : (Polynomial.evalRingHom t).mapMatrix Xmat ∈ subgroupMatrices G := by
          rw [hX_eval]
          exact mem_subgroupMatrices_mul
            (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hU t)
            (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hV t)
        exact expM_logM hn _ (sub_one_pow_n_eq_zero hGunip hmem_X)
      have htV : t • V ∈ lieSet G := smul_mem_lieSet hn (le_refl G) hGclosed hGunip hV t
      rw [hEW, mul_add, mul_assoc (expM (k := k) (t • U)) U,
        mul_expM_eq_expM_mul_adNeg hn hGclosed hGunip htV hU, ← mul_assoc, ← mul_assoc]
    rw [hlhs_t, hrhs_t] at hdiff
    -- Cancel expM W on the left by multiplying by expM (-W)
    have hW_nil : W ^ n = 0 := pow_n_eq_zero_of_mem_lieSet (le_refl G) hGunip hW
    have hcancel := congrArg (fun M => expM (k := k) (-W) * M) hdiff
    have hinvW : expM (k := k) (-W) * expM (k := k) W = 1 := by
      have h1 := expM_smul_mul (k := k) W hW_nil (-1) 1
      simp only [neg_one_smul, one_smul, neg_add_cancel, zero_smul, expM_zero hn] at h1
      exact h1
    simp only [← mul_assoc, hinvW, one_mul] at hcancel
    -- Apply φ to both sides!
    have hφeq := congrArg φ hcancel
    have hφ_ad : ∀ {M₁ M₂ : Matrix (Fin n) (Fin n) k}, M₁ ∈ lieSet G → M₂ ∈ lieSet G →
        ∀ r : ℕ, 1 ≤ r → φ ((adNeg M₁)^[r] M₂) = 0 := by
      intro M₁ M₂ hM₁ hM₂ r hr
      cases r with
      | zero => omega
      | succ r' =>
        rw [Function.iterate_succ_apply']
        exact hφ _ (adNeg_mem_derived hn hGclosed hGunip hM₁ hM₂ r') M₁ hM₁
    have hlhs_φ : φ (∑ r ∈ Finset.range n, (((r + 1).factorial : k)⁻¹) • (adNeg W)^[r] B) = φ B := by
      rw [map_sum, Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        rw [map_smul, hφ_ad hW hB r (by omega), smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hrhs_φ : φ ((∑ r ∈ Finset.range n, ((r.factorial : k)⁻¹) • (adNeg (t • V))^[r] U) + V) =
        φ U + φ V := by
      rw [map_add, map_sum, Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0
        have htV : t • V ∈ lieSet G := smul_mem_lieSet hn (le_refl G) hGclosed hGunip hV t
        rw [map_smul, hφ_ad htV hU r (by omega), smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hlhs_φ, hrhs_φ] at hφeq
    exact hφeq
  -- Polynomial derivative of q equals C(φ U + φ V), and q(0) = 0, so q(1) = φ U + φ V!
  have hderiv_eq : Polynomial.derivative q = Polynomial.C (φ U + φ V) := by
    rw [← sub_eq_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → k)) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨m, rfl⟩
    change (Polynomial.derivative q - Polynomial.C (φ U + φ V)).eval (m : k) = 0
    rw [Polynomial.eval_sub, Polynomial.eval_C, hq_deriv_const, sub_self]
  have hq0 : q.eval 0 = 0 := by
    rw [hq_eval 0, hY_eval 0]
    simp [expM_zero hn, logM_one]
  have hq_eq : q = Polynomial.C (φ U + φ V) * Polynomial.X := by
    ext j
    cases j with
    | zero =>
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
      exact hq0
    | succ m =>
      have h1 := congrArg (fun r => r.coeff m) hderiv_eq
      rw [Polynomial.coeff_derivative, Polynomial.coeff_C] at h1
      have hm1 : ((m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_zero, zero_add, mul_one, if_true] at h1 ⊢
        exact h1
      | succ m' =>
        simp only [if_false, Nat.succ_ne_zero] at h1
        rw [if_neg (by omega : 1 ≠ m' + 1 + 1), mul_zero]
        exact (mul_eq_zero.mp h1).resolve_right hm1
  have hq1 := hq_eval 1
  rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one, hY_eval 1,
    one_smul, one_smul] at hq1
  exact hq1.symm

-- Section 6: Main induction on finrank k (lieOf G)

lemma isZariskiClosed_inter_zero {k : Type u} [Field k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : IsZariskiClosed S)
    (p : MvPolynomial (Fin n × Fin n) k) :
    IsZariskiClosed (S ∩ {A | MvPolynomial.eval (coords A) p = 0}) := by
  apply Set.Subset.antisymm
  · intro A hA
    refine ⟨?_, ?_⟩
    · rw [← hS]
      exact affinePoints_mono Set.inter_subset_left k hA
    · rw [mem_affinePoints_iff] at hA
      have h0 := hA p (fun M hM => hM.2)
      simpa [Algebra.algebraMap_self] using h0
  · intro A hA
    rw [mem_affinePoints_iff]
    intro q hq
    simpa [Algebra.algebraMap_self] using hq A hA

lemma isZariskiClosed_inter {k : Type u} [Field k] {n : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) k)}
    (h1 : IsZariskiClosed S₁) (h2 : IsZariskiClosed S₂) :
    IsZariskiClosed (S₁ ∩ S₂) := by
  apply Set.Subset.antisymm
  · intro A hA
    exact ⟨h1 ▸ affinePoints_mono Set.inter_subset_left k hA,
           h2 ▸ affinePoints_mono Set.inter_subset_right k hA⟩
  · intro A hA
    rw [mem_affinePoints_iff]
    intro q hq
    simpa [Algebra.algebraMap_self] using hq A hA

lemma subgroupMatrices_inf {k : Type u} [Field k] {n : ℕ}
    (H K : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    subgroupMatrices (H ⊓ K) = subgroupMatrices H ∩ subgroupMatrices K := by
  ext A
  constructor
  · rintro ⟨⟨g, hgH, hgK⟩, rfl⟩
    exact ⟨⟨⟨g, hgH⟩, rfl⟩, ⟨⟨g, hgK⟩, rfl⟩⟩
  · rintro ⟨⟨⟨g₁, hg₁⟩, rfl⟩, ⟨⟨g₂, hg₂⟩, heq⟩⟩
    have hgg : g₁ = g₂ := Units.ext heq.symm
    subst hgg
    exact ⟨⟨g₁, hg₁, hg₂⟩, rfl⟩

lemma eval₂_coords_one {k : Type u} [Field k] {n : ℕ}
    {R : Type v} [CommRing R] [Algebra k R] (p : MvPolynomial (Fin n × Fin n) k) :
    MvPolynomial.eval₂ (algebraMap k R) (coords (1 : Matrix (Fin n) (Fin n) R)) p =
      algebraMap k R (MvPolynomial.eval (coords (1 : Matrix (Fin n) (Fin n) k)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [MvPolynomial.eval₂_add, map_add, map_add, h₁, h₂]
  | mul_X p₁ ij h₁ =>
    rw [MvPolynomial.eval₂_mul, map_mul, map_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_X, h₁]
    simp only [coords, Matrix.one_apply]
    split_ifs <;> simp

lemma eval₂_linear_logM {k : Type u} [Field k] {n : ℕ}
    (φ : Matrix (Fin n) (Fin n) k →ₗ[k] k)
    {S : Type*} [CommRing S] [Algebra k S] (M : Matrix (Fin n) (Fin n) S) :
    let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
      Matrix.of (fun i j => MvPolynomial.X (i, j))
    MvPolynomial.eval₂ (algebraMap k S) (coords M)
      (∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (φ (Matrix.single i j 1)) * (logM (k := k) Xmat) i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        algebraMap k S (φ (Matrix.single i j 1)) * (logM (k := k) M) i j := by
  intro Xmat
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  congr 1
  have hmap := mapMatrix_logM (k := k) (MvPolynomial.aeval (R := k) (coords M)) Xmat
  have hX : (MvPolynomial.aeval (R := k) (coords M)).toRingHom.mapMatrix Xmat = M := by
    apply Matrix.ext; intro a b; simp [Xmat, coords, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hX] at hmap
  have := congrArg (fun Z => Z i j) hmap
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.aeval_def] using this

lemma eval₂_expM_curve {k : Type u} [Field k] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ}
    (x : Matrix (Fin n) (Fin n) k) (p : MvPolynomial (Fin n × Fin n) k) (c : S) :
    Polynomial.eval₂ (algebraMap k S) c
      (MvPolynomial.eval₂ Polynomial.C
        (coords (expM (k := k) ((Polynomial.X : Polynomial k) • Polynomial.C.mapMatrix x))) p) =
    MvPolynomial.eval₂ (algebraMap k S)
      (coords (expM (k := k) (c • (algebraMap k S).mapMatrix x))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ h₁ h₂ =>
    rw [MvPolynomial.eval₂_add, Polynomial.eval₂_add, MvPolynomial.eval₂_add, h₁, h₂]
  | mul_X p₁ ij h₁ =>
    rw [MvPolynomial.eval₂_mul, Polynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, h₁]
    congr 1
    have hmap := mapMatrix_expM (k := k) (Polynomial.aeval (R := k) c)
      ((Polynomial.X : Polynomial k) • Polynomial.C.mapMatrix x)
    have hsc : (Polynomial.aeval (R := k) c).toRingHom.mapMatrix
        ((Polynomial.X : Polynomial k) • Polynomial.C.mapMatrix x) =
        c • (algebraMap k S).mapMatrix x := by
      apply Matrix.ext; intro a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul]
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hsc] at hmap
    have := congrArg (fun M => M ij.1 ij.2) hmap
    simpa [coords, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.aeval_def] using this

lemma mapMatrix_Pmap {k : Type u} [Field k] {S : Type*} [CommRing S] [Algebra k S] {n : ℕ}
    (x : Matrix (Fin n) (Fin n) k) (pφ : MvPolynomial (Fin n × Fin n) k)
    (M : Matrix (Fin n) (Fin n) S) :
    (MvPolynomial.eval₂Hom (algebraMap k S) (coords M)).mapMatrix
      ((Matrix.of (fun i j => MvPolynomial.X (i, j)) :
          Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k)) *
        expM (k := k) ((-pφ) • (MvPolynomial.C.mapMatrix x))) =
    M * expM (k := k)
      ((-MvPolynomial.eval₂ (algebraMap k S) (coords M) pφ) • (algebraMap k S).mapMatrix x) := by
  change (MvPolynomial.aeval (R := k) (coords M)).toRingHom.mapMatrix _ = _
  rw [map_mul, mapMatrix_expM]
  congr 1
  · apply Matrix.ext; intro a b; simp [coords, RingHom.mapMatrix_apply, Matrix.map_apply]
  · congr 1
    apply Matrix.ext; intro a b
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, map_neg, MvPolynomial.aeval_def]

lemma main_aux {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n)
    (d : ℕ) :
    ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
      (hGclosed : IsZariskiClosed (subgroupMatrices G))
      (hGunip : ∀ g : G, IsNilpotent (g.val.val - 1))
      (_hdim : Module.finrank k (lieOf hn (le_refl G) hGclosed hGunip).toSubmodule ≤ d)
      (H K : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
      (hH : H ≤ G) (hK : K ≤ G)
      (hHclosed : IsZariskiClosed (subgroupMatrices H))
      (hKclosed : IsZariskiClosed (subgroupMatrices K))
      (R : Type v) [CommRing R] [Algebra k R],
      affinePoints (subgroupMatrices H * subgroupMatrices K) R ⊆
        affinePoints (subgroupMatrices H) R * affinePoints (subgroupMatrices K) R := by
  induction d with
  | zero =>
    intro G hGclosed hGunip hdim H K hH hK hHclosed hKclosed R _ _ A hA
    -- finrank (lieOf G) = 0 ⇒ G = ⊥ ⇒ H = G
    have hG1 : ∀ g : G, g.val.val = 1 := by
      intro g
      have hlog : (⟨logM (k := k) g.val.val⟩ : MatLie k n) ∈ (lieOf hn (le_refl G) hGclosed hGunip).toSubmodule :=
        ⟨g.val.val, ⟨g, rfl⟩, rfl⟩
      have hbot : (lieOf hn (le_refl G) hGclosed hGunip).toSubmodule = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
      rw [hbot] at hlog
      have h0 : logM (k := k) g.val.val = 0 := congrArg MatLie.val hlog
      have hexp := expM_logM hn g.val.val (sub_one_pow_n_eq_zero hGunip ⟨g, rfl⟩)
      rw [h0, expM_zero hn] at hexp
      exact hexp.symm
    have hHK_sub : subgroupMatrices H * subgroupMatrices K ⊆ subgroupMatrices H := by
      rintro _ ⟨M₁, hM₁, M₂, ⟨k₂, rfl⟩, rfl⟩
      have h1 : k₂.val.val = 1 := hG1 ⟨k₂.1, hK k₂.2⟩
      change M₁ * k₂.val.val ∈ subgroupMatrices H
      rwa [h1, mul_one]
    refine ⟨A, affinePoints_mono hHK_sub R hA, 1, ?_, by simp⟩
    rw [mem_affinePoints_iff]
    intro p hp
    rw [eval₂_coords_one, hp 1 (mem_subgroupMatrices_one K), map_zero]
  | succ d ih =>
    intro G hGclosed hGunip hdim H K hH hK hHclosed hKclosed R _ _ A hA
    let gLie := lieOf hn (le_refl G) hGclosed hGunip
    let hLie := lieOf hn hH hHclosed hGunip
    have hLie_le : hLie ≤ gLie := by
      rintro ⟨U⟩ ⟨M, ⟨h, rfl⟩, rfl⟩
      exact ⟨h.val.val, ⟨⟨h.1, hH h.2⟩, rfl⟩, rfl⟩
    by_cases hHG : hLie = gLie
    · have hHK_sub : subgroupMatrices H * subgroupMatrices K ⊆ subgroupMatrices H := by
        rintro _ ⟨M₁, hM₁, M₂, ⟨k₂, rfl⟩, rfl⟩
        have hM₂G : k₂.val.val ∈ subgroupMatrices G := ⟨⟨k₂.1, hK k₂.2⟩, rfl⟩
        have hlogM₂ : (⟨logM (k := k) k₂.val.val⟩ : MatLie k n) ∈ hLie := by
          rw [hHG]; exact ⟨k₂.val.val, hM₂G, rfl⟩
        have hM₂H : k₂.val.val ∈ subgroupMatrices H := by
          have := expM_mem_of_mem_lieSet hn hH hGunip hlogM₂
          rwa [expM_logM hn _ (sub_one_pow_n_eq_zero hGunip hM₂G)] at this
        exact mem_subgroupMatrices_mul hM₁ hM₂H
      refine ⟨A, affinePoints_mono hHK_sub R hA, 1, ?_, by simp⟩
      rw [mem_affinePoints_iff]
      intro p hp
      rw [eval₂_coords_one, hp 1 (mem_subgroupMatrices_one K), map_zero]
    · have : LieRing.IsNilpotent gLie := lieOf_isNilpotent hn hGclosed hGunip
      let hSub : LieSubalgebra k gLie :=
        { carrier := {x : gLie | x.1 ∈ hLie}
          zero_mem' := zero_mem_lieSet H
          add_mem' := fun hx hy => hLie.add_mem hx hy
          smul_mem' := fun c _ hx => hLie.smul_mem c hx
          lie_mem' := fun hx hy => hLie.lie_mem hx hy }
      have hhSub_lt : hSub < ⊤ := by
        refine lt_top_iff_ne_top.mpr (fun htop => hHG (le_antisymm hLie_le ?_))
        intro U hU
        have : (⟨U, hU⟩ : gLie) ∈ hSub := by rw [htop]; trivial
        exact this
      have hlt := sup_derived_lt_top_of_lt_top hSub hhSub_lt
      obtain ⟨U₀_g, hU₀_not⟩ : ∃ x : gLie,
          x ∉ hSub.toSubmodule ⊔ (⁅(⊤ : LieIdeal k gLie), (⊤ : LieIdeal k gLie)⁆ : LieIdeal k gLie).toSubmodule := by
        by_contra hall
        push Not at hall
        exact hlt.ne (eq_top_iff.mpr (fun x _ => hall x))
      let Sbig : Submodule k (Matrix (Fin n) (Fin n) k) :=
        Submodule.map ((matLieEquiv k n).toLinearMap.comp gLie.toSubmodule.subtype)
          (hSub.toSubmodule ⊔ (⁅(⊤ : LieIdeal k gLie), (⊤ : LieIdeal k gLie)⁆ : LieIdeal k gLie).toSubmodule)
      have hU₀_not_Sbig : U₀_g.1.val ∉ Sbig := by
        rintro ⟨x, hx, hxeq⟩
        have hx1 : x.1 = U₀_g.1 := by
          cases hxa : x.1; cases hub : U₀_g.1
          change x.1.val = U₀_g.1.val at hxeq
          rw [hxa, hub] at hxeq
          exact congrArg MatLie.mk hxeq
        have : x = U₀_g := Subtype.ext hx1
        subst this
        exact hU₀_not hx
      obtain ⟨φ, hφ_zero, hφ_ne⟩ := exists_dual_zero_of_not_mem Sbig hU₀_not_Sbig
      have hφ_H : ∀ U ∈ lieSet H, φ U = 0 := by
        intro U hU
        apply hφ_zero U
        exact ⟨⟨⟨U⟩, hLie_le hU⟩, Submodule.mem_sup_left hU, rfl⟩
      have hφ_der : ∀ U ∈ lieSet G, ∀ V ∈ lieSet G, φ (U * V - V * U) = 0 := by
        intro U hU V hV
        apply hφ_zero (U * V - V * U)
        refine ⟨⁅(⟨⟨U⟩, hU⟩ : gLie), (⟨⟨V⟩, hV⟩ : gLie)⁆, ?_, rfl⟩
        exact Submodule.mem_sup_right
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨⟨U⟩, hU⟩ : gLie))
            (LieSubmodule.mem_top (⟨⟨V⟩, hV⟩ : gLie)))
      have hφ_hom : ∀ U ∈ lieSet G, ∀ V ∈ lieSet G,
          φ (logM (k := k) (expM (k := k) U * expM (k := k) V)) = φ U + φ V :=
        fun U hU V hV => linear_logM_mul_eq_add hn hGclosed hGunip φ hφ_der hU hV
      -- Define N = {g ∈ G | φ(logM g) = 0}
      let N : Subgroup (Matrix.GeneralLinearGroup (Fin n) k) :=
        { carrier := {g | g ∈ G ∧ φ (logM (k := k) g.val) = 0}
          one_mem' := ⟨G.one_mem, by simp [logM_one]⟩
          mul_mem' := by
            rintro a b ⟨haG, ha0⟩ ⟨hbG, hb0⟩
            refine ⟨G.mul_mem haG hbG, ?_⟩
            have hUa : logM (k := k) a.val ∈ lieSet G := ⟨a.val, ⟨⟨a, haG⟩, rfl⟩, rfl⟩
            have hUb : logM (k := k) b.val ∈ lieSet G := ⟨b.val, ⟨⟨b, hbG⟩, rfl⟩, rfl⟩
            have heqa : expM (k := k) (logM (k := k) a.val) = a.val :=
              expM_logM hn a.val (sub_one_pow_n_eq_zero hGunip ⟨⟨a, haG⟩, rfl⟩)
            have heqb : expM (k := k) (logM (k := k) b.val) = b.val :=
              expM_logM hn b.val (sub_one_pow_n_eq_zero hGunip ⟨⟨b, hbG⟩, rfl⟩)
            have hmul : (a * b).val = expM (k := k) (logM (k := k) a.val) * expM (k := k) (logM (k := k) b.val) := by
              rw [heqa, heqb]; rfl
            rw [hmul, hφ_hom _ hUa _ hUb, ha0, hb0, add_zero]
          inv_mem' := by
            rintro a ⟨haG, ha0⟩
            refine ⟨G.inv_mem haG, ?_⟩
            have hUa : logM (k := k) a.val ∈ lieSet G := ⟨a.val, ⟨⟨a, haG⟩, rfl⟩, rfl⟩
            have hUai : logM (k := k) a⁻¹.val ∈ lieSet G := ⟨a⁻¹.val, ⟨⟨a⁻¹, G.inv_mem haG⟩, rfl⟩, rfl⟩
            have heqa : expM (k := k) (logM (k := k) a.val) = a.val :=
              expM_logM hn a.val (sub_one_pow_n_eq_zero hGunip ⟨⟨a, haG⟩, rfl⟩)
            have heqai : expM (k := k) (logM (k := k) a⁻¹.val) = a⁻¹.val :=
              expM_logM hn a⁻¹.val (sub_one_pow_n_eq_zero hGunip ⟨⟨a⁻¹, G.inv_mem haG⟩, rfl⟩)
            have h1 : expM (k := k) (logM (k := k) a.val) * expM (k := k) (logM (k := k) a⁻¹.val) = 1 := by
              rw [heqa, heqai]; exact a.val_inv
            have hsum := hφ_hom _ hUa _ hUai
            rw [h1, logM_one, map_zero, ha0, zero_add] at hsum
            exact hsum.symm }
      have hN_le_G : N ≤ G := fun _ hg => hg.1
      have hH_le_N : H ≤ N := fun g hg => ⟨hH hg, hφ_H _ ⟨g.val, ⟨⟨g, hg⟩, rfl⟩, rfl⟩⟩
      have hN_unip : ∀ g : N, IsNilpotent (g.val.val - 1) := fun g => hGunip ⟨g.1, hN_le_G g.2⟩
      -- Polynomial defining φ(logM Z) = 0
      let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
        Matrix.of (fun i j => MvPolynomial.X (i, j))
      let pφ : MvPolynomial (Fin n × Fin n) k :=
        ∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (φ (Matrix.single i j 1)) * (logM (k := k) Xmat) i j
      have hpφ_eval_k : ∀ M : Matrix (Fin n) (Fin n) k,
          MvPolynomial.eval (coords M) pφ = φ (logM (k := k) M) := by
        intro M
        have h1 : MvPolynomial.eval (coords M) pφ =
            MvPolynomial.eval₂ (algebraMap k k) (coords M) pφ := rfl
        rw [h1, eval₂_linear_logM φ M, linearMap_matrix_eq_sum φ]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hN_mats : subgroupMatrices N =
          subgroupMatrices G ∩ {M | MvPolynomial.eval (coords M) pφ = 0} := by
        ext M
        constructor
        · rintro ⟨⟨g, hgG, hg0⟩, rfl⟩
          refine ⟨⟨⟨g, hgG⟩, rfl⟩, ?_⟩
          change MvPolynomial.eval (coords g.val) pφ = 0
          rw [hpφ_eval_k]
          exact hg0
        · rintro ⟨⟨⟨g, hgG⟩, rfl⟩, hp0⟩
          change MvPolynomial.eval (coords g.val) pφ = 0 at hp0
          rw [hpφ_eval_k] at hp0
          exact ⟨⟨g, hgG, hp0⟩, rfl⟩
      have hNclosed : IsZariskiClosed (subgroupMatrices N) := by
        rw [hN_mats]; exact isZariskiClosed_inter_zero hGclosed pφ
      have hdimN : Module.finrank k (lieOf hn (le_refl N) hNclosed hN_unip).toSubmodule ≤ d := by
        have hle : (lieOf hn (le_refl N) hNclosed hN_unip).toSubmodule < gLie.toSubmodule := by
          refine lt_of_le_of_ne ?_ ?_
          · rintro ⟨U⟩ ⟨M, ⟨g, rfl⟩, rfl⟩; exact ⟨g.val.val, ⟨⟨g.1, hN_le_G g.2⟩, rfl⟩, rfl⟩
          · intro heq
            have hmem : U₀_g.1 ∈ (lieOf hn (le_refl N) hNclosed hN_unip).toSubmodule := by
              rw [heq]; exact U₀_g.2
            rcases hmem with ⟨M, ⟨g, rfl⟩, hU₀_eq⟩
            have h0 : φ U₀_g.1.val = 0 := by rw [← hU₀_eq]; exact g.2.2
            exact hφ_ne h0
        have hlt_fr := Submodule.finrank_lt_finrank_of_lt hle
        dsimp only [gLie] at hlt_fr
        omega
      -- Now split on whether K ≤ N or not
      by_cases hKN : K ≤ N
      · exact ih N hNclosed hN_unip hdimN H K hH_le_N hKN hHclosed hKclosed R hA
      · -- Pick x ∈ lieSet K with φ x = 1
        have hex : ∃ x ∈ lieSet K, φ x = 1 := by
          have hex0 : ∃ g ∈ K, g ∉ N := by
            by_contra hall; push Not at hall; exact hKN hall
          rcases hex0 with ⟨g, hgK, hgN⟩
          have hgG : g ∈ G := hK hgK
          have hne0 : φ (logM (k := k) g.val) ≠ 0 := fun h0 => hgN ⟨hgG, h0⟩
          refine ⟨(φ (logM (k := k) g.val))⁻¹ • logM (k := k) g.val,
            smul_mem_lieSet hn hK hKclosed hGunip ⟨g.val, ⟨⟨g, hgK⟩, rfl⟩, rfl⟩ _, ?_⟩
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hne0]
        rcases hex with ⟨x, hxK, hφx⟩
        have hx_nil : x ^ n = 0 := pow_n_eq_zero_of_mem_lieSet hK hGunip hxK
        let K₀ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k) := K ⊓ N
        have hK₀_le_N : K₀ ≤ N := inf_le_right
        have hK₀_le_K : K₀ ≤ K := inf_le_left
        have hK₀closed : IsZariskiClosed (subgroupMatrices K₀) := by
          rw [subgroupMatrices_inf]; exact isZariskiClosed_inter hKclosed hNclosed
        -- Define t : R := eval₂ A pφ = φ_R(logM_R A), and e_t = expM_R(t • x_R)
        let t : R := MvPolynomial.eval₂ (algebraMap k R) (coords A) pφ
        let xR : Matrix (Fin n) (Fin n) R := (algebraMap k R).mapMatrix x
        have hxR_nil : xR ^ n = 0 := by
          have : xR ^ n = (algebraMap k R).mapMatrix (x ^ n) := (map_pow _ x n).symm
          rw [this, hx_nil, map_zero]
        let e_pos : Matrix (Fin n) (Fin n) R := expM (k := k) (t • xR)
        let e_neg : Matrix (Fin n) (Fin n) R := expM (k := k) ((-t) • xR)
        have he_mul : e_neg * e_pos = 1 := by
          dsimp only [e_neg, e_pos]
          rw [expM_smul_mul xR hxR_nil (-t) t, neg_add_cancel, zero_smul, expM_zero hn]
        -- Claim 1: e_pos ∈ affinePoints (subgroupMatrices K) R
        have he_pos_K : e_pos ∈ affinePoints (subgroupMatrices K) R := by
          rw [mem_affinePoints_iff]
          intro p hp
          let Pcurve : Matrix (Fin n) (Fin n) (Polynomial k) :=
            expM (k := k) ((Polynomial.X : Polynomial k) • Polynomial.C.mapMatrix x)
          let q : Polynomial k := MvPolynomial.eval₂ Polynomial.C (coords Pcurve) p
          have hq0 : q = 0 := by
            apply Polynomial.eq_zero_of_infinite_isRoot
            refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → k)) ?_
              (Set.infinite_range_of_injective Nat.cast_injective)
            rintro _ ⟨m, rfl⟩
            change q.eval (m : k) = 0
            have h1 := eval₂_expM_curve (S := k) x p (m : k)
            simp only [Algebra.algebraMap_self, Polynomial.eval₂_id] at h1
            change Polynomial.eval (m : k)
              (MvPolynomial.eval₂ Polynomial.C
                (coords (expM (k := k) ((Polynomial.X : Polynomial k) • Polynomial.C.mapMatrix x))) p) = 0
            rw [h1]
            have hmapx : (RingHom.id k).mapMatrix x = x := by apply Matrix.ext; intro a b; rfl
            rw [hmapx]
            exact hp _ (expM_smul_mem_subgroup hn hK hKclosed hGunip hxK (m : k))
          have ht_eq := eval₂_expM_curve (S := R) x p t
          change Polynomial.eval₂ (algebraMap k R) t q = _ at ht_eq
          rw [hq0, Polynomial.eval₂_zero] at ht_eq
          exact ht_eq.symm
        -- Claim 2: A * e_neg ∈ affinePoints (subgroupMatrices H * subgroupMatrices K₀) R
        have hA_eneg : A * e_neg ∈ affinePoints (subgroupMatrices H * subgroupMatrices K₀) R := by
          let Pmap : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
            Xmat * expM (k := k) ((-pφ) • (MvPolynomial.C.mapMatrix x))
          rw [← mapMatrix_Pmap (S := R) x pφ A]
          apply affinePoints_image_polyMap Pmap _ hA
          rintro _ ⟨M₁, hM₁, M₂, hM₂, rfl⟩
          have h1 := mapMatrix_Pmap (S := k) x pφ (M₁ * M₂)
          change (MvPolynomial.eval₂Hom (algebraMap k k) (coords (M₁ * M₂))).mapMatrix Pmap ∈ _
          rw [h1]
          have hmapx : (algebraMap k k).mapMatrix x = x := by apply Matrix.ext; intro a b; rfl
          rw [hmapx]
          have hM₁G : M₁ ∈ subgroupMatrices G := by
            rcases hM₁ with ⟨h, rfl⟩; exact ⟨⟨h.1, hH h.2⟩, rfl⟩
          have hM₂G : M₂ ∈ subgroupMatrices G := by
            rcases hM₂ with ⟨g, rfl⟩; exact ⟨⟨g.1, hK g.2⟩, rfl⟩
          have hφ_prod : MvPolynomial.eval₂ (algebraMap k k) (coords (M₁ * M₂)) pφ =
              φ (logM (k := k) M₂) := by
            change MvPolynomial.eval (coords (M₁ * M₂)) pφ = _
            rw [hpφ_eval_k]
            have hU₁ : logM (k := k) M₁ ∈ lieSet G := ⟨M₁, hM₁G, rfl⟩
            have hU₂ : logM (k := k) M₂ ∈ lieSet G := ⟨M₂, hM₂G, rfl⟩
            have heq1 : expM (k := k) (logM (k := k) M₁) = M₁ :=
              expM_logM hn M₁ (sub_one_pow_n_eq_zero hGunip hM₁G)
            have heq2 : expM (k := k) (logM (k := k) M₂) = M₂ :=
              expM_logM hn M₂ (sub_one_pow_n_eq_zero hGunip hM₂G)
            conv_lhs => rw [← heq1, ← heq2]
            rw [hφ_hom _ hU₁ _ hU₂, hφ_H _ ⟨M₁, hM₁, rfl⟩, zero_add]
          rw [hφ_prod, mul_assoc]
          refine ⟨M₁, hM₁, M₂ * expM (k := k) ((-φ (logM (k := k) M₂)) • x), ?_, rfl⟩
          rw [subgroupMatrices_inf]
          refine ⟨mem_subgroupMatrices_mul hM₂
            (expM_smul_mem_subgroup hn hK hKclosed hGunip hxK _), ?_⟩
          have hxG : x ∈ lieSet G := by
            rcases hxK with ⟨Mx, ⟨gx, rfl⟩, rfl⟩
            exact ⟨gx.val.val, ⟨⟨gx.1, hK gx.2⟩, rfl⟩, rfl⟩
          rw [hN_mats]
          refine ⟨mem_subgroupMatrices_mul hM₂G
            (expM_smul_mem_subgroup hn (le_refl G) hGclosed hGunip hxG _), ?_⟩
          · change MvPolynomial.eval (coords _) pφ = 0
            rw [hpφ_eval_k]
            have hU₂ : logM (k := k) M₂ ∈ lieSet G := ⟨M₂, hM₂G, rfl⟩
            have hnegxG : (-φ (logM (k := k) M₂)) • x ∈ lieSet G :=
              smul_mem_lieSet hn (le_refl G) hGclosed hGunip hxG _
            have heq2 : expM (k := k) (logM (k := k) M₂) = M₂ :=
              expM_logM hn M₂ (sub_one_pow_n_eq_zero hGunip hM₂G)
            rw [show M₂ * expM (k := k) ((-φ (logM (k := k) M₂)) • x) =
              expM (k := k) (logM (k := k) M₂) * expM (k := k) ((-φ (logM (k := k) M₂)) • x) by
              rw [heq2], hφ_hom _ hU₂ _ hnegxG, map_smul, smul_eq_mul, hφx]
            ring
        -- Apply induction hypothesis to (N, H, K₀)
        have hdecomp := ih N hNclosed hN_unip hdimN H K₀ hH_le_N hK₀_le_N hHclosed hK₀closed R hA_eneg
        rcases hdecomp with ⟨A_H, hA_H, A_K₀, hA_K₀, hEq⟩
        -- Combine A = A_H * (A_K₀ * e_pos)
        have hA_K₀_K : A_K₀ ∈ affinePoints (subgroupMatrices K) R :=
          affinePoints_mono (by
            rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, hK₀_le_K g.2⟩, rfl⟩) R hA_K₀
        have hKK : subgroupMatrices K * subgroupMatrices K ⊆ subgroupMatrices K := by
          rintro _ ⟨M₁, hM₁, M₂, hM₂, rfl⟩; exact mem_subgroupMatrices_mul hM₁ hM₂
        have hK_prod : A_K₀ * e_pos ∈ affinePoints (subgroupMatrices K) R :=
          affinePoints_mono hKK R (mul_subset_affinePoints_mul _ _ R ⟨A_K₀, hA_K₀_K, e_pos, he_pos_K, rfl⟩)
        refine ⟨A_H, hA_H, A_K₀ * e_pos, hK_prod, ?_⟩
        change A_H * A_K₀ = A * e_neg at hEq
        calc A_H * (A_K₀ * e_pos) = (A_H * A_K₀) * e_pos := (mul_assoc _ _ _).symm
          _ = (A * e_neg) * e_pos := by rw [hEq]
          _ = A * (e_neg * e_pos) := mul_assoc _ _ _
          _ = A := by rw [he_mul, mul_one]

end Mo401750Proof

theorem OMA.solution : type_of% @OMA.S_mo_401750.main := by
  intro k _ _ _ n G hGclosed hGunipotent H K hH hK hHclosed hKclosed R _ _
  apply Set.Subset.antisymm
  · by_cases hn0 : n = 0
    · subst hn0
      intro A _
      refine ⟨1, ?_, 1, ?_, Subsingleton.elim _ _⟩
      · rw [Mo401750Proof.mem_affinePoints_iff]
        intro p hp
        rw [Mo401750Proof.eval₂_coords_one, hp 1 (Mo401750Proof.mem_subgroupMatrices_one H), map_zero]
      · rw [Mo401750Proof.mem_affinePoints_iff]
        intro p hp
        rw [Mo401750Proof.eval₂_coords_one, hp 1 (Mo401750Proof.mem_subgroupMatrices_one K), map_zero]
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      exact Mo401750Proof.main_aux hn _ G hGclosed hGunipotent (le_refl _)
        H K hH hK hHclosed hKclosed R
  · exact Mo401750Proof.mul_subset_affinePoints_mul _ _ R
