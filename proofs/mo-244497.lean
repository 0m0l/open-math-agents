import OMAStatements.S_mo_244497

open OMA.S_mo_244497

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_244497

universe u

variable (k : Type u) [Field k]

noncomputable def gg (n : ℕ) : MvPolynomial ℕ k :=
  MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ (n ^ 2) * MvPolynomial.X 2

noncomputable def AA : Subalgebra k (MvPolynomial ℕ k) :=
  Algebra.adjoin k (insert (MvPolynomial.X 1) (Set.range (gg k)))

noncomputable def xx (n : ℕ) : AA k :=
  ⟨gg k n, Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩)⟩

noncomputable def tt : AA k :=
  ⟨MvPolynomial.X 1, Algebra.subset_adjoin (Or.inl rfl)⟩

noncomputable def ff (n : ℕ) : AA k := xx k n * xx k (n + 1)

theorem rel_up (n j : ℕ) :
    xx k (n + 1 + j) * xx k n ^ j = xx k (n + 1) ^ (j + 1) * tt k ^ ((j + 1) * j) := by
  apply Subtype.ext
  show gg k (n + 1 + j) * gg k n ^ j
    = gg k (n + 1) ^ (j + 1) * MvPolynomial.X 1 ^ ((j + 1) * j)
  unfold gg
  ring

theorem rel_down (m j : ℕ) :
    xx k m * xx k (m + j + 1) ^ j = xx k (m + j) ^ (j + 1) * tt k ^ (j ^ 2 + j) := by
  apply Subtype.ext
  show gg k m * gg k (m + j + 1) ^ j
    = gg k (m + j) ^ (j + 1) * MvPolynomial.X 1 ^ (j ^ 2 + j)
  unfold gg
  ring

theorem hx_gen {L : Type u} [CommRing L] [Algebra k L] (φ : AA k →+* L) (n : ℕ) (v : L)
    (hv : φ (xx k n) * φ (xx k (n + 1)) * v = 1) (T : Subalgebra k L)
    (ht : φ (tt k) ∈ T) (h0 : φ (xx k n) ∈ T) (h1 : φ (xx k (n + 1)) ∈ T) (h2 : v ∈ T)
    (m : ℕ) : φ (xx k m) ∈ T := by
  rcases Nat.lt_or_ge n m with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - (n + 1), by omega⟩
    have e := congrArg φ (rel_up k n j)
    simp only [map_mul, map_pow] at e
    have e2 : φ (xx k (n + 1 + j)) = φ (xx k (n + 1)) ^ (j + 1) * φ (tt k) ^ ((j + 1) * j)
        * (φ (xx k (n + 1)) * v) ^ j := by
      calc φ (xx k (n + 1 + j))
          = φ (xx k (n + 1 + j)) * (φ (xx k n) * φ (xx k (n + 1)) * v) ^ j := by
            rw [hv, one_pow, mul_one]
        _ = (φ (xx k (n + 1 + j)) * φ (xx k n) ^ j) * (φ (xx k (n + 1)) * v) ^ j := by ring
        _ = _ := by rw [e]
    rw [e2]
    exact mul_mem (mul_mem (pow_mem h1 _) (pow_mem ht _)) (pow_mem (mul_mem h1 h2) _)
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
    have e := congrArg φ (rel_down k m j)
    simp only [map_mul, map_pow] at e
    have e2 : φ (xx k m) = φ (xx k (m + j)) ^ (j + 1) * φ (tt k) ^ (j ^ 2 + j)
        * (φ (xx k (m + j)) * v) ^ j := by
      calc φ (xx k m)
          = φ (xx k m) * (φ (xx k (m + j)) * φ (xx k (m + j + 1)) * v) ^ j := by
            rw [hv, one_pow, mul_one]
        _ = (φ (xx k m) * φ (xx k (m + j + 1)) ^ j) * (φ (xx k (m + j)) * v) ^ j := by ring
        _ = _ := by rw [e]
    rw [e2]
    exact mul_mem (mul_mem (pow_mem h0 _) (pow_mem ht _)) (pow_mem (mul_mem h0 h2) _)

theorem ft_aux (n : ℕ) (L : Type u) [CommRing L] [Algebra k L] [Algebra (AA k) L]
    [IsScalarTower k (AA k) L] [IsLocalization.Away (ff k n) L] : Algebra.FiniteType k L := by
  obtain ⟨v, hfv⟩ : ∃ v : L, algebraMap (AA k) L (ff k n) * v = 1 :=
    ⟨_, IsLocalization.Away.mul_invSelf (ff k n)⟩
  have hv : algebraMap (AA k) L (xx k n) * algebraMap (AA k) L (xx k (n + 1)) * v = 1 := by
    rw [← map_mul]; exact hfv
  have key : ∀ T : Subalgebra k L, algebraMap (AA k) L (tt k) ∈ T →
      algebraMap (AA k) L (xx k n) ∈ T → algebraMap (AA k) L (xx k (n + 1)) ∈ T → v ∈ T →
      ∀ z : L, z ∈ T := by
    intro T ht h0 h1 h2 z
    have hall : ∀ (b : MvPolynomial ℕ k) (hb : b ∈ AA k), algebraMap (AA k) L ⟨b, hb⟩ ∈ T := by
      intro b hb
      refine Algebra.adjoin_induction
        (p := fun b hb => algebraMap (AA k) L ⟨b, hb⟩ ∈ T) ?_ ?_ ?_ ?_ hb
      · rintro y (rfl | ⟨m, rfl⟩)
        · exact ht
        · exact hx_gen k (algebraMap (AA k) L) n v hv T ht h0 h1 h2 m
      · intro r
        have e : algebraMap (AA k) L (algebraMap k (AA k) r) ∈ T := by
          rw [← IsScalarTower.algebraMap_apply]; exact T.algebraMap_mem r
        exact e
      · intro a c ha hc iha ihc
        have e : algebraMap (AA k) L ((⟨a, ha⟩ : AA k) + ⟨c, hc⟩) ∈ T := by
          rw [map_add]; exact add_mem iha ihc
        exact e
      · intro a c ha hc iha ihc
        have e : algebraMap (AA k) L ((⟨a, ha⟩ : AA k) * ⟨c, hc⟩) ∈ T := by
          rw [map_mul]; exact mul_mem iha ihc
        exact e
    obtain ⟨m, a, hz⟩ := IsLocalization.Away.surj (ff k n) z
    have hz' : z = algebraMap (AA k) L a * v ^ m := by
      calc z = z * (algebraMap (AA k) L (ff k n) * v) ^ m := by rw [hfv, one_pow, mul_one]
        _ = z * algebraMap (AA k) L (ff k n) ^ m * v ^ m := by ring
        _ = _ := by rw [hz]
    rw [hz']
    exact mul_mem (hall a.1 a.2) (pow_mem h2 m)
  exact ⟨Subalgebra.fg_def.mpr ⟨_, Set.toFinite _, eq_top_iff.mpr fun z _ =>
    key (Algebra.adjoin k {algebraMap (AA k) L (tt k), algebraMap (AA k) L (xx k n),
      algebraMap (AA k) L (xx k (n + 1)), v})
      (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)) z⟩⟩

theorem ft (n : ℕ) : Algebra.FiniteType k (Localization.Away (ff k n)) := ft_aux k n _

def ww (N n : ℕ) : ℕ := n ^ 2 + (N + 1) * (N + 2) - (2 * N + 3) * n

theorem wle (N n : ℕ) : (2 * N + 3) * n ≤ n ^ 2 + (N + 1) * (N + 2) := by
  have h1 : (0 : ℤ) ≤ ((n : ℤ) - (N + 1)) * ((n : ℤ) - (N + 2)) := by
    rcases Nat.lt_or_ge n (N + 2) with h | h
    · have h' : (n : ℤ) ≤ N + 1 := by omega
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 (by linarith : (n : ℤ) ≤ N + 2))]
    · have h' : (N : ℤ) + 2 ≤ n := by omega
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 (by linarith : (N : ℤ) + 1 ≤ n))]
  have h2 : ((2 * N + 3) * n : ℤ) ≤ (n : ℤ) ^ 2 + (N + 1) * (N + 2) := by nlinarith [h1]
  exact_mod_cast h2

theorem ww_zero1 (N : ℕ) : ww N (N + 1) = 0 := by
  unfold ww
  exact Nat.sub_eq_zero_of_le (le_of_eq (by ring))

theorem ww_zero2 (N : ℕ) : ww N (N + 1 + 1) = 0 := by
  unfold ww
  exact Nat.sub_eq_zero_of_le (le_of_eq (by ring))

theorem ww_pos (N n : ℕ) (h : n ≤ N) : ww N n ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold ww
  have e : n ^ 2 + (n + d + 1) * (n + d + 2) = (2 * (n + d) + 3) * n + (d ^ 2 + 3 * d + 2) := by
    ring
  rw [e, Nat.add_sub_cancel_left]
  positivity

noncomputable def phi (N : ℕ) : MvPolynomial ℕ k →ₐ[k] RatFunc k :=
  MvPolynomial.aeval (fun i : ℕ => if i = 0 then ((RatFunc.X : RatFunc k) ^ (2 * N + 3))⁻¹
    else if i = 1 then RatFunc.X else RatFunc.X ^ ((N + 1) * (N + 2)))

theorem phi_gg (N n : ℕ) : phi k N (gg k n) = RatFunc.X ^ ww N n := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hw : n ^ 2 + (N + 1) * (N + 2) = (2 * N + 3) * n + ww N n :=
    (Nat.add_sub_cancel' (wle N n)).symm
  have e0 : phi k N (MvPolynomial.X 0) = ((RatFunc.X : RatFunc k) ^ (2 * N + 3))⁻¹ := by
    simp [phi]
  have e1 : phi k N (MvPolynomial.X 1) = RatFunc.X := by simp [phi]
  have e2 : phi k N (MvPolynomial.X 2) = RatFunc.X ^ ((N + 1) * (N + 2)) := by simp [phi]
  have h3 : (RatFunc.X : RatFunc k) ^ (n ^ 2) * RatFunc.X ^ ((N + 1) * (N + 2))
      = (RatFunc.X ^ (2 * N + 3)) ^ n * RatFunc.X ^ ww N n := by
    rw [← pow_add, hw, pow_add, pow_mul]
  show phi k N (MvPolynomial.X 0 ^ n * MvPolynomial.X 1 ^ (n ^ 2) * MvPolynomial.X 2) = _
  rw [map_mul, map_mul, map_pow, map_pow, e0, e1, e2, mul_assoc, h3, inv_pow]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ hX)) _

theorem hr (N : ℕ) (b : MvPolynomial ℕ k) (hb : b ∈ AA k) :
    ∃ P : Polynomial k, algebraMap (Polynomial k) (RatFunc k) P = phi k N b := by
  refine Algebra.adjoin_induction
    (p := fun b _ => ∃ P : Polynomial k, algebraMap (Polynomial k) (RatFunc k) P = phi k N b)
    ?_ ?_ ?_ ?_ hb
  · rintro y (rfl | ⟨m, rfl⟩)
    · exact ⟨Polynomial.X, by rw [RatFunc.algebraMap_X]; simp [phi]⟩
    · exact ⟨Polynomial.X ^ ww N m, by rw [map_pow, RatFunc.algebraMap_X, phi_gg]⟩
  · intro r
    refine ⟨algebraMap k (Polynomial k) r, ?_⟩
    rw [AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) r).symm
  · rintro a c _ _ ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, by rw [map_add, map_add, hP, hQ]⟩
  · rintro a c _ _ ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P * Q, by rw [map_mul, map_mul, hP, hQ]⟩

noncomputable def psiFun (N : ℕ) (a : AA k) : Polynomial k :=
  Classical.choose (hr k N a.1 a.2)

theorem psiFun_spec (N : ℕ) (a : AA k) :
    algebraMap (Polynomial k) (RatFunc k) (psiFun k N a) = phi k N a.1 :=
  Classical.choose_spec (hr k N a.1 a.2)

noncomputable def chi (N : ℕ) : AA k →+* k where
  toFun a := Polynomial.eval 0 (psiFun k N a)
  map_one' := by
    have h : psiFun k N 1 = 1 :=
      RatFunc.algebraMap_injective (K := k) (by rw [psiFun_spec]; simp)
    simp [h]
  map_mul' a b := by
    have h : psiFun k N (a * b) = psiFun k N a * psiFun k N b :=
      RatFunc.algebraMap_injective (K := k)
        (by rw [map_mul, psiFun_spec, psiFun_spec, psiFun_spec]; simp)
    simp [h]
  map_zero' := by
    have h : psiFun k N 0 = 0 :=
      RatFunc.algebraMap_injective (K := k) (by rw [psiFun_spec]; simp)
    simp [h]
  map_add' a b := by
    have h : psiFun k N (a + b) = psiFun k N a + psiFun k N b :=
      RatFunc.algebraMap_injective (K := k)
        (by rw [map_add, psiFun_spec, psiFun_spec, psiFun_spec]; simp)
    simp [h]

theorem chi_xx (N n : ℕ) : chi k N (xx k n) = 0 ^ ww N n := by
  have h : psiFun k N (xx k n) = Polynomial.X ^ ww N n :=
    RatFunc.algebraMap_injective (K := k)
      (by rw [psiFun_spec, map_pow, RatFunc.algebraMap_X]; exact phi_gg k N n)
  show Polynomial.eval 0 (psiFun k N (xx k n)) = _
  rw [h]
  simp

theorem chi_ff (N n : ℕ) : chi k N (ff k n) = 0 ^ ww N n * 0 ^ ww N (n + 1) := by
  show chi k N (xx k n * xx k (n + 1)) = _
  rw [map_mul, chi_xx, chi_xx]

theorem nc (s : Finset ℕ) : ∃ (p : PrimeSpectrum (AA k)) (m : ℕ),
    p ∈ PrimeSpectrum.basicOpen (ff k m) ∧ ∀ n ∈ s, p ∉ PrimeSpectrum.basicOpen (ff k n) := by
  refine ⟨⟨RingHom.ker (chi k (s.sup id)), RingHom.ker_isPrime _⟩, s.sup id + 1, ?_, ?_⟩
  · rw [PrimeSpectrum.mem_basicOpen]
    intro h
    have h' : chi k (s.sup id) (ff k (s.sup id + 1)) = 0 := h
    rw [chi_ff, ww_zero1, ww_zero2] at h'
    simp at h'
  · intro n hn
    rw [PrimeSpectrum.mem_basicOpen, not_not]
    show chi k (s.sup id) (ff k n) = 0
    rw [chi_ff, zero_pow (ww_pos (s.sup id) n (Finset.le_sup (f := id) hn)), zero_mul]

noncomputable def DD (n : ℕ) : (Spec (CommRingCat.of (AA k))).Opens :=
  PrimeSpectrum.basicOpen (ff k n)

noncomputable abbrev UU : (Spec (CommRingCat.of (AA k))).Opens := ⨆ n, DD k n

theorem irr : IrreducibleSpace (UU k).toScheme := by
  obtain ⟨p, m, hp, -⟩ := nc k ∅
  have : Nonempty (UU k) := ⟨⟨p, (le_iSup (DD k) m) hp⟩⟩
  infer_instance

theorem lft : LocallyOfFiniteType
    ((UU k).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AA k)))) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Scheme.Opens.iSupOpenCover (DD k)) ?_
  intro (n : ℕ)
  have e : (Scheme.Opens.iSupOpenCover (DD k)).f n ≫ (UU k).ι ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AA k)))
      = (DD k n).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AA k))) :=
    Scheme.homOfLE_ι_assoc _ (le_iSup (DD k) n) _
  suffices key : LocallyOfFiniteType
      ((DD k n).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AA k)))) from e ▸ key
  have hr : (Spec.map (CommRingCat.ofHom
      (algebraMap (AA k) (Localization.Away (ff k n))))).opensRange = (DD k n).ι.opensRange :=
    (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (AA k)) (ff k n)).trans
      (Scheme.Opens.opensRange_ι (DD k n)).symm
  rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (Spec.map (CommRingCat.ofHom
      (algebraMap (AA k) (Localization.Away (ff k n))))) (DD k n).ι
      (congr_arg TopologicalSpace.Opens.carrier hr), Category.assoc, ← Spec.map_comp]
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (AA k)) ≫
      CommRingCat.ofHom (algebraMap (AA k) (Localization.Away (ff k n))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    have h3 : (CommRingCat.ofHom (algebraMap k (AA k)) ≫
        CommRingCat.ofHom (algebraMap (AA k) (Localization.Away (ff k n)))).hom
        = algebraMap k (Localization.Away (ff k n)) :=
      (IsScalarTower.algebraMap_eq k (AA k) (Localization.Away (ff k n))).symm
    rw [h3]
    exact RingHom.finiteType_algebraMap.mpr (ft k n)
  infer_instance

theorem nqc : ¬ QuasiCompact
    ((UU k).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AA k)))) := by
  intro h
  have hc : CompactSpace (UU k).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace
      ((UU k).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AA k))))
  have hK : IsCompact ((UU k : (Spec (CommRingCat.of (AA k))).Opens) :
      Set (Spec (CommRingCat.of (AA k)))) := isCompact_iff_compactSpace.mpr hc
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun n => ((DD k n : (Spec (CommRingCat.of (AA k))).Opens) :
      Set (Spec (CommRingCat.of (AA k)))))
    (fun n => (DD k n).isOpen) (TopologicalSpace.Opens.coe_iSup (DD k)).subset
  obtain ⟨p, m, hp, hn⟩ := nc k s
  have hpU : p ∈ ((UU k : (Spec (CommRingCat.of (AA k))).Opens) :
      Set (Spec (CommRingCat.of (AA k)))) := (le_iSup (DD k) m) hp
  obtain ⟨n, hns, hpn⟩ := Set.mem_iUnion₂.mp (hs hpU)
  exact hn n hns hpn

end OMA.P_mo_244497

theorem OMA.solution : type_of% @OMA.S_mo_244497.main := by
  intro k _
  exact ⟨(OMA.P_mo_244497.UU k).toScheme,
    (OMA.P_mo_244497.UU k).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (OMA.P_mo_244497.AA k))),
    OMA.P_mo_244497.irr k, inferInstance, OMA.P_mo_244497.lft k,
    fun h => OMA.P_mo_244497.nqc k h.2⟩
