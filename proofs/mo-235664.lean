import OMAStatements.S_mo_235664

/-!
Proof of `OMA.S_mo_235664.main` (MathOverflow 235664): if `L` is an infinite-dimensional Lie
algebra over a field whose derivation algebra `Der L` is nilpotent, then `L` is nilpotent and every
derivation of `L` is a nilpotent endomorphism.

* `L` is nilpotent: `ad : L → Der L` has kernel the centre, and its range is a subalgebra of a
  nilpotent Lie algebra, so `L` is a central extension of a nilpotent Lie algebra.
* Let `m` be such that `(ad_Der E)^m = 0` for all `E ∈ Der L`. Since `[D, ad x] = ad (D x)`,
  `D^m x` is central for every `x`.
* For `z` central and a functional `f` vanishing on all brackets, `x ↦ f x • z` is a derivation
  (`cder`). If `f` also vanishes on the range of `D`, then `[D, cder z f] = cder (D z) f`, so
  `cder (D^m z) f = 0` and `D^m z = 0`. Hence `D^(2m) = 0`, provided such an `f ≠ 0` exists, that is,
  provided `[L, L] + D L ≠ L`.
* If `[L, L] + D L = L` then `L = [L, L] + D^m L ⊆ [L, L] + Z(L)`, so every bracket lies in every
  term of the lower central series; nilpotency gives `[L, L] = 0`. Then `L` is abelian of dimension
  at least two, and two rank-one maps `E, F` with `[E, F] = F` contradict the nilpotency of `Der L`.
-/

namespace MO235664

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The rank-one derivation `x ↦ f x • z`, for `z` central and `f` vanishing on brackets. -/
def cder (z : L) (hz : ∀ y : L, ⁅y, z⁆ = 0) (f : L →ₗ[K] K) (hf : ∀ a b : L, f ⁅a, b⁆ = 0) :
    LieDerivation K L L where
  toLinearMap := f.smulRight z
  leibniz' a b := by
    simp only [LinearMap.smulRight_apply, hf, zero_smul, lie_smul, hz, smul_zero, sub_self]

theorem cder_apply (z : L) (hz : ∀ y : L, ⁅y, z⁆ = 0) (f : L →ₗ[K] K)
    (hf : ∀ a b : L, f ⁅a, b⁆ = 0) (x : L) : cder z hz f hf x = f x • z := rfl

/-- A derivation maps the centre to itself. -/
theorem central_map (D : LieDerivation K L L) {z : L} (hz : ∀ y : L, ⁅y, z⁆ = 0) (y : L) :
    ⁅y, D z⁆ = 0 := by
  have h := D.apply_lie_eq_sub y z
  have h2 : ⁅z, D y⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
  rw [hz y, map_zero, h2, sub_zero] at h
  exact h.symm

theorem iterate_lie_cder (D : LieDerivation K L L) (z : L) (hz : ∀ y : L, ⁅y, z⁆ = 0)
    (f : L →ₗ[K] K) (hf : ∀ a b : L, f ⁅a, b⁆ = 0) (hfD : ∀ x, f (D x) = 0) (k : ℕ) (x : L) :
    ((fun E : LieDerivation K L L => ⁅D, E⁆)^[k] (cder z hz f hf)) x = f x • (⇑D)^[k] z := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', LieDerivation.commutator_apply, ih x, ih (D x), map_smul,
      hfD, zero_smul, sub_zero, Function.iterate_succ_apply']

theorem iterate_lie_ad (D : LieDerivation K L L) (k : ℕ) (x : L) :
    (fun E : LieDerivation K L L => ⁅D, E⁆)^[k] (LieDerivation.ad K L x) =
      LieDerivation.ad K L ((⇑D)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, LieDerivation.lie_der_ad_eq_ad_der,
      Function.iterate_succ_apply']

/-- Two rank-one derivations `E, F` with `[E, F] = F` rule out nilpotency of `Der L`. -/
theorem false_of_idem (m : ℕ)
    (hm : ∀ D E : LieDerivation K L L, (fun E' : LieDerivation K L L => ⁅D, E'⁆)^[m] E = 0)
    (z : L) (hz : ∀ y : L, ⁅y, z⁆ = 0) (f g : L →ₗ[K] K) (hf : ∀ a b : L, f ⁅a, b⁆ = 0)
    (hg : ∀ a b : L, g ⁅a, b⁆ = 0) (hfz : f z = 1) (hgz : g z = 0) (hg0 : g ≠ 0) : False := by
  have hEF : ⁅cder z hz f hf, cder z hz g hg⁆ = cder z hz g hg := by
    ext x
    simp only [LieDerivation.commutator_apply, cder_apply, map_smul, hfz, hgz, one_smul,
      zero_smul, smul_zero, sub_zero]
  have hit : ∀ k : ℕ, (fun E' : LieDerivation K L L => ⁅cder z hz f hf, E'⁆)^[k]
      (cder z hz g hg) = cder z hz g hg := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hEF]
  have h0 := hm (cder z hz f hf) (cder z hz g hg)
  rw [hit m] at h0
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra h
    exact hg0 (LinearMap.ext fun x => not_not.mp (fun hx => h ⟨x, hx⟩))
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfz
    exact zero_ne_one hfz
  have h1 := LieDerivation.congr_fun h0 x
  rw [cder_apply, LieDerivation.zero_apply] at h1
  exact smul_ne_zero hx hz0 h1

theorem main_thm (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (hinf : ¬ Module.Finite K L) (hD : LieRing.IsNilpotent (LieDerivation K L L)) :
    LieRing.IsNilpotent L ∧ ∀ D : LieDerivation K L L, IsNilpotent D.toLinearMap := by
  have := hD
  -- `L` is nilpotent.
  have hL : LieRing.IsNilpotent L := by
    have hinj : Function.Injective (LieDerivation.ad K L).range.incl := by
      rw [LieSubalgebra.coe_incl]
      exact Subtype.val_injective
    have h1 : LieRing.IsNilpotent (LieDerivation.ad K L).range := hinj.lieAlgebra_isNilpotent
    have h2 : LieRing.IsNilpotent (L ⧸ (LieDerivation.ad K L).ker) :=
      (LieDerivation.ad K L).quotKerEquivRange.nilpotent_iff_equiv_nilpotent.mpr h1
    exact LieAlgebra.nilpotent_of_nilpotent_quotient
      (le_of_eq (LieDerivation.ad_ker_eq_center K L)) h2
  refine ⟨hL, fun D => ?_⟩
  have := hL
  obtain ⟨m, hm0⟩ :=
    LieModule.exists_forall_pow_toEnd_eq_zero K (LieDerivation K L L) (LieDerivation K L L)
  have hm : ∀ D E : LieDerivation K L L, (fun E' : LieDerivation K L L => ⁅D, E'⁆)^[m] E = 0 := by
    intro D E
    have h := LinearMap.congr_fun (hm0 D) E
    rw [Module.End.pow_apply, LinearMap.zero_apply] at h
    have hfun : (⇑(LieModule.toEnd K (LieDerivation K L L) (LieDerivation K L L) D)) =
        fun E' : LieDerivation K L L => ⁅D, E'⁆ := by
      funext E'
      exact LieModule.toEnd_apply_apply _ _ _ _ _
    rw [hfun] at h
    exact h
  -- The span of all brackets.
  set W : Submodule K L := Submodule.span K (Set.range fun p : L × L => ⁅p.1, p.2⁆) with hW
  have hbr : ∀ a b : L, ⁅a, b⁆ ∈ W := fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  -- `D^m x` is central.
  have hcent : ∀ x y : L, ⁅y, (⇑D)^[m] x⁆ = 0 := by
    intro x y
    have h := iterate_lie_ad D m x
    rw [hm D] at h
    have h2 := LieDerivation.congr_fun h.symm y
    rw [LieDerivation.zero_apply] at h2
    have h3 : ⁅(⇑D)^[m] x, y⁆ = 0 := by simpa using h2
    rw [← lie_skew, h3, neg_zero]
  by_cases hA : W ⊔ LinearMap.range D.toLinearMap = ⊤
  · exfalso
    have hDW : ∀ w ∈ W, D w ∈ W := by
      intro w hw
      have hle : W ≤ W.comap D.toLinearMap := by
        rw [hW, Submodule.span_le]
        rintro _ ⟨⟨a, b⟩, rfl⟩
        show D ⁅a, b⁆ ∈ W
        rw [LieDerivation.apply_lie_eq_sub]
        exact Submodule.sub_mem _ (hbr _ _) (hbr _ _)
      exact hle hw
    have hdec : ∀ k : ℕ, ∀ x : L, ∃ w ∈ W, ∃ u : L, x = w + (⇑D)^[k] u := by
      intro k
      induction k with
      | zero => intro x; exact ⟨0, W.zero_mem, x, by simp⟩
      | succ k ih =>
        intro x
        have hx : x ∈ W ⊔ LinearMap.range D.toLinearMap := by rw [hA]; exact Submodule.mem_top
        obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨y', rfl⟩ := LinearMap.mem_range.mp hy
        obtain ⟨w', hw', u, rfl⟩ := ih y'
        refine ⟨w + D w', W.add_mem hw (hDW w' hw'), u, ?_⟩
        rw [Function.iterate_succ_apply']
        show w + D (w' + (⇑D)^[k] u) = w + D w' + D ((⇑D)^[k] u)
        rw [map_add, add_assoc]
    have hlcs : ∀ k : ℕ, W ≤ (LieModule.lowerCentralSeries K L L k).toSubmodule := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hW, Submodule.span_le]
        rintro _ ⟨⟨a, b⟩, rfl⟩
        obtain ⟨w1, hw1, u1, rfl⟩ := hdec m a
        obtain ⟨w2, hw2, u2, rfl⟩ := hdec m b
        have e : ⁅w1 + (⇑D)^[m] u1, w2 + (⇑D)^[m] u2⁆ = ⁅w1, w2⁆ := by
          rw [add_lie, lie_add, lie_add, hcent u2 w1, hcent u2, ← lie_skew ((⇑D)^[m] u1) w2,
            hcent u1 w2]
          simp only [neg_zero, add_zero]
        show ⁅w1 + (⇑D)^[m] u1, w2 + (⇑D)^[m] u2⁆ ∈
          (LieModule.lowerCentralSeries K L L (k + 1)).toSubmodule
        rw [e, LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top w1) (ih hw2)
    have hab : ∀ a b : L, ⁅a, b⁆ = 0 := by
      intro a b
      obtain ⟨k0, hk0⟩ := LieModule.IsNilpotent.nilpotent K L L
      have h := hlcs k0 (hbr a b)
      rw [hk0, LieSubmodule.mem_toSubmodule, LieSubmodule.mem_bot] at h
      exact h
    have hnt : Nontrivial L := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hinf inferInstance
    obtain ⟨z1, hz1⟩ := exists_ne (0 : L)
    obtain ⟨f0, hf0, -⟩ :=
      Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K L)) (v := z1) (by simpa using hz1)
    have hfz : ((f0 z1)⁻¹ • f0) z1 = 1 := by
      rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf0]
    have hspan : (K ∙ z1) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      apply hinf
      exact ⟨⟨{z1}, by rw [Finset.coe_singleton]; exact h⟩⟩
    obtain ⟨g, hg0, hgk⟩ := Submodule.exists_le_ker_of_lt_top _ hspan
    have hgz : g z1 = 0 := hgk (Submodule.mem_span_singleton_self z1)
    exact false_of_idem m hm z1 (fun y => hab y z1) ((f0 z1)⁻¹ • f0) g
      (fun a b => by rw [hab, map_zero]) (fun a b => by rw [hab, map_zero]) hfz hgz hg0
  · obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hA)
    have hfW : ∀ a b : L, f ⁅a, b⁆ = 0 := fun a b => hfk (Submodule.mem_sup_left (hbr a b))
    have hfD : ∀ x, f (D x) = 0 := fun x =>
      hfk (Submodule.mem_sup_right (LinearMap.mem_range_self D.toLinearMap x))
    obtain ⟨x0, hx0⟩ : ∃ x0, f x0 ≠ 0 := by
      by_contra h
      exact hf0 (LinearMap.ext fun x => not_not.mp (fun hx => h ⟨x, hx⟩))
    have hZ : ∀ z : L, (∀ y : L, ⁅y, z⁆ = 0) → (⇑D)^[m] z = 0 := by
      intro z hz
      have h := iterate_lie_cder D z hz f hfW hfD m x0
      rw [hm D, LieDerivation.zero_apply] at h
      exact (smul_eq_zero.mp h.symm).resolve_left hx0
    refine ⟨2 * m, ?_⟩
    ext x
    rw [Module.End.pow_apply, LinearMap.zero_apply]
    have e : (⇑D.toLinearMap)^[2 * m] x = (⇑D)^[m] ((⇑D)^[m] x) := by
      rw [two_mul, Function.iterate_add_apply]
      rfl
    rw [e]
    exact hZ _ (hcent x)

end MO235664

theorem OMA.solution : type_of% @OMA.S_mo_235664.main := by
  intro K L _ _ _ hinf hD
  exact MO235664.main_thm K L hinf hD
