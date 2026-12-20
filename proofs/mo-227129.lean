import OMAStatements.S_mo_227129
import Mathlib

-- Problem: mo-227129
-- Upstream: https://mathoverflow.net/questions/227129
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_227129
open Matrix Polynomial OMA.S_mo_227129 IsLocalRing
variable {R K : Type} [CommRing R] [Field K] {a b c : ℕ}

lemma sectionMap (f : (Fin a → K) →ₗ[K] (Fin b → K)) :
    ∃ g : (Fin b → K) →ₗ[K] (Fin a → K), ∀ x, f (g (f x)) = f x := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, fun x => ?_⟩
  have h : g (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

lemma splitField (D : Matrix (Fin b) (Fin a) K) (E : Matrix (Fin c) (Fin b) K)
    (h : MiddleExact D E) :
    ∃ (Z : Matrix (Fin a) (Fin b) K) (S : Matrix (Fin b) (Fin c) K), D * Z + S * E = (1 : Matrix (Fin b) (Fin b) K) := by
  obtain ⟨s, hs⟩ := sectionMap (toLin' E)
  obtain ⟨z, hz⟩ := sectionMap (toLin' D)
  refine ⟨toLin'.symm (z.comp (LinearMap.id - s.comp (toLin' E))), toLin'.symm s, ?_⟩
  apply toLin'.injective
  rw [map_add, toLin'_mul, toLin'_mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, toLin'_one]
  apply LinearMap.ext
  intro x
  have he : toLin' E (x - s (toLin' E x)) = 0 := by rw [map_sub, hs, sub_self]
  obtain ⟨y, hy⟩ := h _ he
  change toLin' D y = x - s (toLin' E x) at hy
  change toLin' D (z (x - s (toLin' E x))) + s (toLin' E x) = x
  rw [← hy, hz, hy, sub_add_cancel]

variable (D : Matrix (Fin b) (Fin a) R) (E : Matrix (Fin c) (Fin b) R)
    (Z : Matrix (Fin a) (Fin b) R) (S : Matrix (Fin b) (Fin c) R)

lemma polySplit (h : E * D = 0) (p : R[X]) :
    ∃ (U : Matrix (Fin a) (Fin b) R) (V : Matrix (Fin b) (Fin c) R), aeval (D * Z + S * E) p =
      D * U + V * E + p.coeff 0 • (1 : Matrix (Fin b) (Fin b) R) := by
  induction p using Polynomial.induction_on with
  | C r =>
    refine ⟨0, 0, ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    obtain ⟨U,V,hu⟩ := hp
    obtain ⟨W,T,hw⟩ := hq
    refine ⟨U + W, V + T, ?_⟩
    rw [map_add, hu, hw, coeff_add, add_smul, Matrix.mul_add, Matrix.add_mul]
    abel
  | monomial n r ih =>
    obtain ⟨U,V,hu⟩ := ih
    let t := (C r * X ^ n).coeff 0
    refine ⟨U * (D * Z + S * E) + t • Z, V * E * S + t • S, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, hu, aeval_X, coeff_mul_X_zero, zero_smul, add_zero,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, one_mul, smul_add,
      Matrix.mul_add (V * E), ← Matrix.mul_assoc (V * E) D, Matrix.mul_assoc V E D,
      h, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_add D, Matrix.mul_smul,
      Matrix.add_mul _ (t • S), Matrix.smul_mul, Matrix.mul_assoc D U,
      ← Matrix.mul_assoc (V * E) S]
    unfold t
    abel

lemma liftSplit (f : R →+* K)
    (lift : ∀ i j (M : Matrix (Fin i) (Fin j) K),
      ∃ (N : Matrix (Fin i) (Fin j) R) (u : R), f u ≠ 0 ∧ N.map f = f u • M)
    (h : E * D = 0) (he : MiddleExact (D.map f) (E.map f)) :
    ∃ (g : R) (U : Matrix (Fin a) (Fin b) R) (V : Matrix (Fin b) (Fin c) R), f g ≠ 0 ∧ D * U + V * E = g • (1 : Matrix (Fin b) (Fin b) R) := by
  obtain ⟨z,s,hs⟩ := splitField _ _ he
  obtain ⟨U,u,hu,hU⟩ := lift _ _ z
  obtain ⟨V,v,hv,hV⟩ := lift _ _ s
  let M := D * (v • U) + (u • V) * E
  have hm : f M.det ≠ 0 := by
    rw [f.map_det]
    change (M.map f).det ≠ 0
    have ms {i j : ℕ} (r : R) (N : Matrix (Fin i) (Fin j) R) :
        (r • N).map f = f r • N.map f := by
      ext
      simp [smul_eq_mul]
    unfold M
    rw [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul, ms, ms, hU, hV,
      smul_smul, smul_smul, mul_comm (f v), Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add, hs, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (mul_ne_zero hu hv)
  obtain ⟨P,Q,hq⟩ := polySplit D E (v • U) (u • V) h M.charpoly
  change aeval M M.charpoly = _ at hq
  rw [aeval_self_charpoly] at hq
  refine ⟨-(M.charpoly.coeff 0), P, Q, ?_, ?_⟩
  · rw [map_neg, neg_ne_zero]
    intro hz
    apply hm
    rw [det_eq_sign_charpoly_coeff, map_mul, hz, mul_zero]
  · rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hq.symm

lemma annihilate {g : R} (h : D * Z + S * E = g • (1 : Matrix (Fin b) (Fin b) R))
    (x : Fin b → R) (hx : E *ᵥ x = 0) : ∃ y, D *ᵥ y = g • x := by
  refine ⟨Z *ᵥ x, ?_⟩
  have t := congrArg (fun M => M *ᵥ x) h
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, smul_mulVec,
    one_mulVec] using t

lemma universal {g : R} (h : D * Z + S * E = g • (1 : Matrix (Fin b) (Fin b) R))
    (B : Type) [CommRing B] (f : R →+* B) (hg : IsUnit (f g)) :
    MiddleExact (D.map f) (E.map f) := by
  have t := congrArg (fun M => Matrix.map M f) h
  have ms : (g • (1 : Matrix (Fin b) (Fin b) R)).map f = f g • (1 : Matrix (Fin b) (Fin b) B) := by
    ext i j
    simp [Matrix.one_apply, smul_eq_mul, apply_ite f]
  rw [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul, ms] at t
  intro x hx
  obtain ⟨y,hy⟩ := annihilate _ _ _ _ t x hx
  obtain ⟨u,hu⟩ := hg
  refine ⟨(↑u⁻¹ : B) • y, ?_⟩
  rw [mulVec_smul, hy, ← hu, smul_smul, Units.inv_mul, one_smul]

lemma primeZero (p : Ideal R) [p.IsPrime] (r : R) :
    primeResidue p r = 0 ↔ r ∈ p := by
  unfold primeResidue
  rw [RingHom.comp_apply, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p r]

lemma primeLift (p : Ideal R) [p.IsPrime] (i j : ℕ)
    (M : Matrix (Fin i) (Fin j) (ResidueField (Localization.AtPrime p))) :
    ∃ (N : Matrix (Fin i) (Fin j) R) (u : R), primeResidue p u ≠ 0 ∧
      N.map (primeResidue p) = primeResidue p u • M := by
  let A := Localization.AtPrime p
  choose L hL using fun x y => residue_surjective (M x y)
  obtain ⟨u,hu⟩ := IsLocalization.exist_integer_multiples p.primeCompl
    Finset.univ (fun t : Fin i × Fin j => L t.1 t.2)
  have ex (x : Fin i) (y : Fin j) :
      ∃ r : R, algebraMap R A r = (u.val : R) • L x y :=
    hu (x,y) (Finset.mem_univ _)
  choose N hN using ex
  refine ⟨Matrix.of N, u.val, (primeZero p _).not.mpr u.property, ?_⟩
  ext x y
  change residue A (algebraMap R A (N x y)) =
    residue A (algebraMap R A u.val) * M x y
  rw [hN, Algebra.smul_def, map_mul, hL]

end OMA.Aux_mo_227129

open OMA.Aux_mo_227129 OMA.S_mo_227129 Matrix IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_227129.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ a b c D E h he
    have lift (i j : ℕ) (M : Matrix (Fin i) (Fin j) (ResidueField A)) :
        ∃ (N : Matrix (Fin i) (Fin j) A) (u : A), residue A u ≠ 0 ∧
          N.map (residue A) = residue A u • M := by
      choose N hN using fun x y => residue_surjective (M x y)
      refine ⟨Matrix.of N, 1, by simp, ?_⟩
      rw [map_one, one_smul]
      ext x y
      exact hN x y
    obtain ⟨g,Z,S,hg,hs⟩ := liftSplit D E (residue A) lift h he
    have gu : IsUnit g := notMem_maximalIdeal.mp ((residue_eq_zero_iff g).not.mp hg)
    refine ⟨?_, fun B _ f => universal D E Z S hs B f (gu.map f)⟩
    obtain ⟨u,hu⟩ := gu
    refine ⟨(↑u⁻¹ : A) • Z, (↑u⁻¹ : A) • S, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hs, ← hu, smul_smul,
      Units.inv_mul, one_smul]
  · intro R _ p _ a b c D E h he
    obtain ⟨g,Z,S,hg,hs⟩ := liftSplit D E (primeResidue p) (primeLift p) h he
    exact ⟨g, (primeZero p _).not.mp hg, annihilate D E Z S hs, universal D E Z S hs⟩
  · refine ⟨0, Matrix.of (fun _ _ => (2 : ℤ)), Matrix.mul_zero _, ?_, ?_⟩
    · intro x hx
      refine ⟨0, ?_⟩
      ext i
      have hi := congrFun hx i
      simp [mulVec, dotProduct] at hi
      fin_cases i
      simp [hi]
    · intro h
      obtain ⟨y,hy⟩ := h (fun _ => 1) (by
        ext i
        simp [mulVec, dotProduct]
        decide)
      have ht := congrFun hy 0
      simp [mulVec, dotProduct] at ht
