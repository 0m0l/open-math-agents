import OMAStatements.S_mo_218598
import Mathlib

namespace P218598
open OMA.S_mo_218598

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-- A linear isometry of the ambient space restricts to an isometry of the unit sphere. -/
noncomputable def sphIso {m : ℕ} (L : E m ≃ₗᵢ[ℝ] E m) : Sphere m ≃ᵢ Sphere m where
  toFun x := ⟨L x, by
    have hx := x.2
    rw [mem_sphere_zero_iff_norm] at hx ⊢
    rw [LinearIsometryEquiv.norm_map]; exact hx⟩
  invFun x := ⟨L.symm x, by
    have hx := x.2
    rw [mem_sphere_zero_iff_norm] at hx ⊢
    rw [LinearIsometryEquiv.norm_map]; exact hx⟩
  left_inv x := by ext1; simp
  right_inv x := by ext1; simp
  isometry_toFun := by
    intro x y
    show edist (L x.1) (L y.1) = edist x.1 y.1
    exact L.isometry.edist_eq _ _

theorem sphIso_apply {m : ℕ} (L : E m ≃ₗᵢ[ℝ] E m) (x : Sphere m) :
    ((sphIso L x : Sphere m) : E m) = L x := rfl

/-- Any family of unit vectors with constant pairwise inner product is symmetric. -/
theorem symm_of_equi {m n : ℕ} (p : Fin n → Sphere m) (c : ℝ) (hc : c < 1)
    (hin : ∀ i j, i ≠ j → inner ℝ ((p i : E m)) (p j : E m) = c) : IsSymmetricTuple p := by
  have hnorm : ∀ i, ‖(p i : E m)‖ = 1 := fun i => by
    have := (p i).2; rwa [mem_sphere_zero_iff_norm] at this
  have hself : ∀ i, inner ℝ ((p i : E m)) (p i : E m) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hnorm]; norm_num
  refine ⟨fun i j hij => ?_, fun σ => ?_⟩
  · by_contra hne
    have h1 := hin i j hne
    rw [hij, hself] at h1
    linarith
  · induction σ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨IsometryEquiv.refl _, fun i => rfl⟩
    | swap_mul f x y hxy ih =>
      obtain ⟨F, hF⟩ := ih
      set R : E m ≃ₗᵢ[ℝ] E m := (ℝ ∙ ((p x : E m) - (p y : E m)))ᗮ.reflection with hR
      have Rx : R (p x : E m) = p y := by
        rw [hR]; exact Submodule.reflection_sub (by rw [hnorm, hnorm])
      have Ry : R (p y : E m) = p x := by
        rw [← Rx, hR, Submodule.reflection_reflection]
      have Rk : ∀ k, k ≠ x → k ≠ y → R (p k : E m) = p k := by
        intro k hkx hky
        rw [hR]
        apply Submodule.reflection_mem_subspace_eq_self
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
          hin x k (Ne.symm hkx), hin y k (Ne.symm hky), sub_self]
      refine ⟨F.trans (sphIso R), fun i => ?_⟩
      apply Subtype.ext
      rw [IsometryEquiv.trans_apply, sphIso_apply, hF i, Equiv.Perm.mul_apply]
      by_cases h1 : f i = x
      · rw [h1, Equiv.swap_apply_left, Rx]
      · by_cases h2 : f i = y
        · rw [h2, Equiv.swap_apply_right, Ry]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Rk _ h1 h2]

theorem perm_exists {k : ℕ} (i j a b : Fin k) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin k), σ i = a ∧ σ j = b := by
  set τ := Equiv.swap i a with hτ
  refine ⟨Equiv.swap (τ j) b * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, hτ, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne _ hab
    intro h
    have : τ j = τ i := by rw [hτ, Equiv.swap_apply_left]; exact h.symm
    exact hij (τ.injective this).symm
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem upper {m n : ℕ} (p : Fin n → Sphere m) (hp : IsSymmetricTuple p) : n ≤ m + 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnorm : ∀ i, ‖(p i : E m)‖ = 1 := fun i => by
    have := (p i).2; rwa [mem_sphere_zero_iff_norm] at this
  have h01 : (0 : Fin (k + 1)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_one', Nat.mod_eq_of_lt (show 1 < k + 1 by omega)] at this
  set r := dist (p 0 : E m) (p 1 : E m) with hrdef
  have hd : ∀ a b, a ≠ b → dist (p a : E m) (p b : E m) = r := by
    intro a b hab
    obtain ⟨σ, h1, h2⟩ := perm_exists 0 1 a b h01 hab
    obtain ⟨f, hf⟩ := hp.2 σ
    have := f.dist_eq (p 0) (p 1)
    rw [hf, hf, h1, h2] at this
    rw [hrdef, ← Subtype.dist_eq, ← Subtype.dist_eq]
    exact this
  have hr : 0 < r := by
    rw [hrdef, dist_pos]
    intro h
    exact h01 (hp.1 (Subtype.ext h))
  have hin : ∀ a b, a ≠ b → inner ℝ (p a : E m) (p b : E m) = 1 - r ^ 2 / 2 := by
    intro a b hab
    have h := norm_sub_sq_real (p a : E m) (p b : E m)
    rw [← dist_eq_norm, hd a b hab, hnorm, hnorm] at h
    linarith
  have hself : ∀ a, inner ℝ (p a : E m) (p a : E m) = 1 := fun a => by
    rw [real_inner_self_eq_norm_sq, hnorm]; norm_num
  let w : Fin k → E m := fun i => (p i.succ : E m) - p 0
  have hw : ∀ i j, inner ℝ (w i) (w j) = r ^ 2 / 2 * (1 + if i = j then 1 else 0) := by
    intro i j
    simp only [w, inner_sub_left, inner_sub_right]
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
    rw [hin _ _ hi0, hin _ _ (Ne.symm hj0), hself]
    by_cases hij : i = j
    · subst hij; rw [hself, if_pos rfl]; ring
    · rw [hin _ _ (fun h => hij (Fin.succ_injective _ h)), if_neg hij]; ring
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : inner ℝ (∑ i, g i • w i) (∑ i, g i • w i) = 0 := by rw [hg, inner_zero_left]
    have hexp : inner ℝ (∑ i, g i • w i) (∑ i, g i • w i) =
        ∑ i, ∑ j, g i * g j * (r ^ 2 / 2 * (1 + if i = j then 1 else 0)) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [real_inner_smul_left, real_inner_smul_right, hw]
      ring
    have hrow : ∀ i, ∑ j, g i * g j * (r ^ 2 / 2 * (1 + if i = j then 1 else 0)) =
        r ^ 2 / 2 * (g i * ∑ j, g j) + r ^ 2 / 2 * g i ^ 2 := by
      intro i
      have e1 : ∀ j, g i * g j * (r ^ 2 / 2 * (1 + if i = j then 1 else 0)) =
          r ^ 2 / 2 * (g i * g j) + (if i = j then r ^ 2 / 2 * (g i * g j) else 0) := by
        intro j; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hexp, Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at h0
    have hpos : 0 < r ^ 2 / 2 := by positivity
    have hs1 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (g i))
    have hsq : ∑ i, g i ^ 2 = 0 := by
      have : (∑ i, g i) * (∑ i, g i) = (∑ i, g i) ^ 2 := by ring
      nlinarith [sq_nonneg (∑ i, g i)]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))).1 hsq i
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  omega

/-- The vertices of a regular simplex inscribed in the unit sphere. -/
theorem construction (m : ℕ) : ∃ p : Fin (m + 2) → Sphere m,
    ∀ i j, i ≠ j → inner ℝ (p i : E m) (p j : E m) = -1 / ((m:ℝ) + 1) := by
  set n : ℝ := (m:ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  set t := Real.sqrt (n + 1) with htdef
  have ht : t ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
  set s := Real.sqrt n with hsdef
  have hs : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hn0
  let one : E m := WithLp.toLp 2 (fun _ => (1:ℝ))
  let e : Fin (m + 1) → E m := fun k => EuclideanSpace.single k (1:ℝ)
  have iee : ∀ k l, inner ℝ (e k) (e l) = if l = k then 1 else 0 := by
    intro k l
    by_cases h : l = k
    · subst h; simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
    · simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, h, Ne.symm h]
  have ie1 : ∀ k, inner ℝ (e k) one = 1 := by
    intro k; simp [e, one, EuclideanSpace.inner_single_left]
  have i1e : ∀ k, inner ℝ one (e k) = 1 := by
    intro k; rw [real_inner_comm]; exact ie1 k
  have i11 : inner ℝ one one = n := by
    show inner ℝ (WithLp.toLp 2 (fun _ => (1:ℝ)) : E m) (WithLp.toLp 2 (fun _ => (1:ℝ))) = n
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, hn]
  let w : Fin (m + 2) → E m := Fin.lastCases (-one) (fun k => t • e k + ((1 - t) / n) • one)
  have hwlast : w (Fin.last (m + 1)) = -one := by simp [w]
  have hwcast : ∀ k, w (Fin.castSucc k) = t • e k + ((1 - t) / n) • one := by
    intro k; simp [w]
  have hww : ∀ i j, inner ℝ (w i) (w j) = if i = j then n else -1 := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [hwlast, inner_neg_left, inner_neg_right, neg_neg, i11]
        simp
      | cast l =>
        rw [if_neg (Fin.castSucc_ne_last l).symm]
        simp only [hwlast, hwcast, inner_neg_left, inner_add_right, real_inner_smul_right, i1e, i11]
        field_simp
        ring
    | cast k =>
      induction j using Fin.lastCases with
      | last =>
        rw [if_neg (Fin.castSucc_ne_last k)]
        simp only [hwlast, hwcast, inner_neg_right, inner_add_left, real_inner_smul_left, ie1, i11]
        field_simp
        ring
      | cast l =>
        simp only [hwcast, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, iee, ie1, i1e, i11]
        by_cases hkl : k = l
        · subst hkl
          rw [if_pos rfl, if_pos rfl]
          field_simp
          linear_combination (m:ℝ) * ht
        · rw [if_neg (Ne.symm hkl), if_neg (fun h => hkl (Fin.castSucc_injective _ h))]
          field_simp
          linear_combination (-1:ℝ) * ht
  let u : Fin (m + 2) → E m := fun i => (1 / s) • w i
  have huu : ∀ i j, inner ℝ (u i) (u j) = if i = j then 1 else -1 / n := by
    intro i j
    simp only [u, real_inner_smul_left, real_inner_smul_right, hww]
    split_ifs
    · field_simp; linarith
    · field_simp; linarith
  have hunorm : ∀ i, u i ∈ Metric.sphere (0 : E m) 1 := by
    intro i
    rw [mem_sphere_zero_iff_norm]
    have h := huu i i
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    have h0 := norm_nonneg (u i)
    nlinarith
  refine ⟨fun i => ⟨u i, hunorm i⟩, fun i j hij => ?_⟩
  show inner ℝ (u i) (u j) = _
  rw [huu, if_neg hij]

end P218598

open OMA.S_mo_218598 P218598 in
theorem OMA.solution : type_of% @OMA.S_mo_218598.main := by
  intro m
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := construction m
    refine ⟨p, symm_of_equi p (-1 / ((m:ℝ) + 1)) ?_ hp⟩
    have : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have : -1 / ((m:ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) this
    linarith
  · rintro n ⟨p, hp⟩
    exact upper p hp
