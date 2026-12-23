import OMAStatements.S_mo_58945

namespace OMA.P_mo_58945

open OMA.S_mo_58945 MvPolynomial
open scoped BigOperators

variable {K : Type} [Field K]

noncomputable def linearPolynomial : V K →ₗ[K] ProjectivePolynomial K :=
  ∑ j : Fin 4, (LinearMap.proj j).smulRight (X j)

lemma linearPolynomial_apply (v : V K) :
    linearPolynomial v = ∑ j, C (v j) * X j := by
  simp [linearPolynomial, LinearMap.sum_apply, LinearMap.smulRight_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]

lemma linearPolynomial_homogeneous (v : V K) : (linearPolynomial v).IsHomogeneous 1 := by
  rw [linearPolynomial_apply]
  apply IsHomogeneous.sum
  intro j _
  exact isHomogeneous_C_mul_X _ _

lemma coeff_linearPolynomial (v : V K) (j : Fin 4) :
    coeff (Finsupp.single j 1) (linearPolynomial v) = v j := by
  rw [linearPolynomial_apply, coeff_sum]
  simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, mul_ite]

lemma linearPolynomial_single (j : Fin 4) : linearPolynomial (Pi.single j (1 : K)) = X j := by
  simp [linearPolynomial_apply, Pi.single_apply, apply_ite C, ite_mul]

lemma subst_linearPolynomial (u : Fin 4 → V K) (v : V K) :
    aeval (fun j => linearPolynomial (u j)) (linearPolynomial v) =
      linearPolynomial (∑ j, v j • u j) := by
  rw [linearPolynomial_apply v]
  simp only [map_sum, map_mul, aeval_C, aeval_X]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.map_smul, Algebra.smul_def]

lemma inBasis_X_eq (b : Module.Basis (Fin 4) K (V K)) (j : Fin 4) :
    inBasis b (X j) = linearPolynomial (fun k => b k j) := by
  rw [inBasis, aeval_X, linearPolynomial_apply]

lemma inBasis_injective (b : Module.Basis (Fin 4) K (V K)) :
    Function.Injective (inBasis b) := by
  let u : Fin 4 → V K := fun k l => b.repr (Pi.single l 1) k
  have hleft : (aeval fun k => linearPolynomial (u k)).comp (inBasis b) =
      AlgHom.id K (ProjectivePolynomial K) := by
    apply MvPolynomial.algHom_ext
    intro j
    change aeval (fun k => linearPolynomial (u k)) (inBasis b (X j)) = X j
    rw [inBasis_X_eq, subst_linearPolynomial, ← linearPolynomial_single j]
    apply congrArg linearPolynomial
    ext l
    have h := congrFun (b.sum_repr (Pi.single l 1)) j
    simpa [u, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_comm, eq_comm] using h
  have hleft_apply (f : ProjectivePolynomial K) :
      aeval (fun k => linearPolynomial (u k)) (inBasis b f) = f :=
    DFunLike.congr_fun hleft f
  exact Function.LeftInverse.injective hleft_apply

lemma inBasis_homogeneous {d : ℕ} {f : ProjectivePolynomial K} (hf : f.IsHomogeneous d)
    (b : Module.Basis (Fin 4) K (V K)) : (inBasis b f).IsHomogeneous d := by
  let g : Fin 4 → ProjectivePolynomial K := fun j => ∑ k, C (b k j) * X k
  have hg (j : Fin 4) : (g j).IsHomogeneous (1 : ℕ) := by
    change (∑ k, C (b k j) * X k).IsHomogeneous 1
    rw [← linearPolynomial_apply (fun k => b k j)]
    exact linearPolynomial_homogeneous _
  have h : (aeval g f).IsHomogeneous (1 * d) := hf.aeval g hg
  rw [Nat.one_mul] at h
  exact h

lemma standard_coordinates (v : V K) : (∑ j, v j • Pi.single j (1 : K)) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]

lemma inBasis_equation (b : Module.Basis (Fin 4) K (V K)) (L : V K →ₗ[K] K) :
    inBasis b (linearPolynomial (fun j => L (Pi.single j 1))) =
      linearPolynomial (fun k => L (b k)) := by
  have hb : inBasis b = aeval (fun j => linearPolynomial (fun k => b k j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [inBasis_X_eq, aeval_X]
  rw [hb, subst_linearPolynomial]
  apply congrArg linearPolynomial
  ext k
  have h := congrArg L (standard_coordinates (b k))
  simpa [Finset.sum_apply, smul_eq_mul, mul_comm] using h

lemma linearPolynomial_order_one {v : V K} {j : Fin 4} (hj : v j = 0)
    {a : Fin 4 →₀ ℕ} (ha : a ∈ (linearPolynomial v).support) : a j = 0 := by
  by_contra h
  apply mem_support_iff.mp ha
  rw [linearPolynomial_apply, coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_C_mul, coeff_X]
  split_ifs with hk
  · have hkj : k = j := by
      by_contra hn
      exact h (by rw [← hk]; simp [hn])
    simp [hkj, hj]
  · simp

lemma exists_effective_from_plane (p : Fin 4 → V K)
    (hp : Submodule.span K (Set.range p) ≠ ⊤) : Effective p 1 (fun _ => 1) := by
  let W := Submodule.span K (Set.range p)
  obtain ⟨x, hx⟩ : ∃ x : V K, x ∉ W := by
    by_contra! hall
    exact hp (eq_top_iff.mpr fun x _ => hall x)
  have hq : W.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨Lq, hLq⟩ := Module.Projective.exists_dual_ne_zero K hq
  let L := Lq.comp W.mkQ
  have hL : L x ≠ 0 := hLq
  refine ⟨linearPolynomial (fun j => L (Pi.single j 1)), ?_, linearPolynomial_homogeneous _, ?_⟩
  · intro hz
    apply hL
    have hcoeff (j : Fin 4) : L (Pi.single j 1) = 0 := by
      have h := congrArg (coeff (Finsupp.single j 1)) hz
      simpa only [coeff_linearPolynomial, coeff_zero] using h
    rw [← standard_coordinates x, map_sum]
    simp [hcoeff]
  · intro b i j hbij a ha
    rw [inBasis_equation] at ha
    have hpoint : L (b j) = 0 := by
      have hi : p i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      simp [L, hbij, (Submodule.Quotient.mk_eq_zero W).mpr hi]
    simp [linearPolynomial_order_one hpoint ha]

lemma no_effective_orthogonal_of_span_top (p : Fin 4 → V K)
    (hp : Submodule.span K (Set.range p) = ⊤) (d : ℕ) (m : Fin 4 → ℤ)
    (heff : Effective p d m) (hpair : anticanonicalSquarePairing d m = 0) :
    d = 0 ∧ m = 0 := by
  classical
  have hli : LinearIndependent K p :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hp.ge
      (Module.finrank_fintype_fun_eq_card K).symm
  let b := basisOfPiSpaceOfLinearIndependent hli
  have hb (i : Fin 4) : b i = p i := congrFun (coe_basisOfPiSpaceOfLinearIndependent hli) i
  obtain ⟨f, hf, hhom, hm⟩ := heff
  have hnonzero : inBasis b f ≠ 0 := by
    intro h
    exact hf (inBasis_injective b (h.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := support_nonempty.mpr hnonzero
  have hsum : (∑ i : Fin 4, a i) = d := by
    rw [← Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_weight_one]
    exact inBasis_homogeneous hhom b (mem_support_iff.mp ha)
  have hbnd (i : Fin 4) : m i + (a i : ℤ) ≤ (d : ℤ) := hm b i i (hb i) a ha
  have hsumInt : (∑ i : Fin 4, (a i : ℤ)) = (d : ℤ) := by exact_mod_cast hsum
  have hbound := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hbnd i
  rw [Finset.sum_add_distrib, hsumInt] at hbound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hbound
  unfold anticanonicalSquarePairing at hpair
  have hd : d = 0 := by omega
  have hm_nonpos (i : Fin 4) : m i ≤ 0 := by have := hbnd i; omega
  have hzero : (∑ i, m i) = 0 := by omega
  exact ⟨hd, funext fun i => (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hm_nonpos i)).mp
    hzero i (Finset.mem_univ i)⟩

end OMA.P_mo_58945

theorem OMA.solution : type_of% @OMA.S_mo_58945.main := by
  intro K _ p _ _
  constructor
  · intro hp
    exact ⟨1, fun _ => 1, Or.inl (by decide), OMA.P_mo_58945.exists_effective_from_plane p hp,
      by norm_num [OMA.S_mo_58945.anticanonicalSquarePairing]⟩
  · rintro ⟨d, m, hnz, heff, hpair⟩ htop
    obtain ⟨hd, hm⟩ := OMA.P_mo_58945.no_effective_orthogonal_of_span_top p htop d m heff hpair
    exact hnz.elim (fun h => h hd) (fun h => h hm)
