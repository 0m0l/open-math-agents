import OMAStatements.S_mo_226810
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.NormNum

open OMA.S_mo_226810

namespace CharProof
open AddMonoidAlgebra

variable {k : Type} [CommRing k]

lemma monoUnit [IsDomain k] (u : (AddMonoidAlgebra k ℤ)ˣ) :
    ∃ n : ℤ, ∃ c : k, u.val = single n c := by
  let f := u.val
  let g := u.inv
  have fg : f * g = 1 := u.val_inv
  have hf : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact u.ne_zero (coeff_injective h)
  have hg : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact (u⁻¹).ne_zero (coeff_injective h)
  have key (a b : ℤ) (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
      (hu : UniqueAdd f.coeff.support g.coeff.support a b) : a + b = 0 := by
    have h : (f * g).coeff (a+b) ≠ 0 := by
      rw [coeff_mul_add_of_uniqueAdd hu]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    by_contra hn
    apply h
    rw [fg, one_def, coeff_single, Finsupp.single_eq_of_ne hn]
  have lo := key _ _ (Finset.min'_mem _ hf) (Finset.min'_mem _ hg) (by
    intro x y hx hy e
    have := Finset.min'_le _ x hx
    have := Finset.min'_le _ y hy
    omega)
  have hi := key _ _ (Finset.max'_mem _ hf) (Finset.max'_mem _ hg) (by
    intro x y hx hy e
    have := Finset.le_max' _ x hx
    have := Finset.le_max' _ y hy
    omega)
  let n := f.coeff.support.min' hf
  refine ⟨n, f.coeff n, ?_⟩
  change f = _
  ext i
  rw [coeff_single]
  by_cases h : n = i
  · subst i
    simp
  · have hi' : i ∉ f.coeff.support := by
      intro hi'
      have := Finset.min'_le _ i hi'
      have := Finset.le_max' _ i hi'
      have := Finset.min'_le _ _ (Finset.max'_mem _ hg)
      unfold n at h
      omega
    simp [h, Finsupp.notMem_support_iff.mp hi']

noncomputable def mon (k : Type) [CommRing k] :
    Multiplicative ℤ →* (AddMonoidAlgebra k ℤ)ˣ where
  toFun i := ⟨single i.toAdd 1, single (-i.toAdd) 1,
    by rw [single_mul_single, add_neg_cancel, one_mul]; rfl,
    by rw [single_mul_single, neg_add_cancel, one_mul]; rfl⟩
  map_one' := Units.ext rfl
  map_mul' i j := by
    apply Units.ext
    change single (i.toAdd + j.toAdd) (1 : k) = single i.toAdd 1 * single j.toAdd 1
    rw [single_mul_single, one_mul]

lemma classify [IsDomain k]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ)
    (h : IsAlgChar k ξ) :
    ∃! n : ℤ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ), ξ R x = x ^ n := by
  let A := AddMonoidAlgebra k ℤ
  let t : Aˣ := mon k (Multiplicative.ofAdd 1)
  obtain ⟨n, c, hc⟩ := monoUnit (ξ A t)
  have he (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) :
      (ξ R x).val = c • (x ^ n).val := by
    let p : Multiplicative ℤ →* R :=
      { toFun := fun i => (x ^ i.toAdd).val
        map_one' := by change (x ^ (0 : ℤ)).val = 1; rw [zpow_zero]; rfl
        map_mul' := fun i j => by
          change (x ^ (i.toAdd + j.toAdd)).val = _
          rw [zpow_add]; rfl }
    let f := AddMonoidAlgebra.lift k R ℤ p
    have ht : Units.map f.toMonoidHom t = x := by
      apply Units.ext
      change f (single 1 1) = x.val
      unfold f
      rw [lift_single, one_smul]
      change (x ^ (1 : ℤ)).val = _
      rw [zpow_one]
    have e := h A R f t
    rw [ht] at e
    rw [e]
    change f (ξ A t).val = _
    rw [hc]
    exact lift_single p n c
  have hc1 : c = 1 := by
    simpa using (he k 1).symm
  subst c
  have hall (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) : ξ R x = x ^ n :=
    Units.ext (by rw [he, one_smul])
  refine ⟨n, hall, ?_⟩
  intro m hm
  have ht (i : ℤ) : (t ^ i).val = single i 1 := by
    unfold t
    rw [← map_zpow]
    change single (i • (1 : ℤ)) (1 : k) = _
    simp only [smul_eq_mul, mul_one]
  have e := congrArg Units.val ((hm A t).symm.trans (hall A t))
  rw [ht, ht] at e
  have q := congrArg (fun z : A => z.coeff m) e
  by_contra hn
  simp only [coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hn,
    one_ne_zero] at q

end CharProof

open CharProof

private lemma exponent {n : ℤ} (h : (2 : ℂ) ^ n = 2) : n = 1 := by
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_zpow, Complex.ofReal_ofNat, zpow_one, h]

theorem OMA.solution : type_of% @OMA.S_mo_226810.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ ξ
    constructor
    · intro h
      refine ⟨ξ A (AlgHom.id k A), ?_, ?_⟩
      · intro R _ _ φ
        exact h A R φ (AlgHom.id k A)
      · intro u hu
        exact (hu A (AlgHom.id k A)).symm
    · rintro ⟨u, hu, _⟩ R S _ _ _ _ f φ
      rw [hu, hu]
      rfl
  · intro k _ n R S _ _ _ _ f x
    exact (map_zpow (Units.map f.toMonoidHom) x n).symm
  · intro k _ _ ξ h
    exact classify ξ h
  · rintro ⟨ξ, h, eq⟩
    obtain ⟨n, hn, _⟩ := classify ξ h
    have e (z : ℂ) (hz : z ≠ 0) : z ^ n = star z := by
      have q := hn ℂ (Units.mk0 z hz)
      rw [eq] at q
      simpa using congrArg Units.val q.symm
    have en := exponent (by simpa using e 2 (by norm_num) : (2 : ℂ) ^ n = 2)
    subst n
    have q := congrArg Complex.im (e Complex.I Complex.I_ne_zero)
    norm_num [Complex.star_def] at q
  · rintro ⟨ξ, h, eq⟩
    obtain ⟨n, hn, _⟩ := classify ξ h
    have e (x : ℝ) (hx : x ≠ 0) : (x : ℂ) ^ n = (|x| : ℝ) := by
      have q := eq (Units.mk0 x hx)
      rw [hn] at q
      simpa [absCharC] using congrArg Units.val q
    have en : n = 1 := by
      apply exponent
      simpa using e 2 (by norm_num)
    subst n
    have q := e (-1) (by norm_num)
    norm_num at q
