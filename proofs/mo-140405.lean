import OMAStatements.S_mo_140405
import Mathlib

open OMA.S_mo_140405

namespace OMA_Helpers

variable {R : Type} [CommRing R] {p : ℕ}

lemma primeOf (hR : IsPadicIntRing p R) : p.Prime := Nat.prime_def.mpr hR.1

lemma nontriv (hR : IsPadicIntRing p R) : Nontrivial R := by
  refine ⟨⟨0, 1, fun h => hR.2.2.1 0 ?_⟩⟩
  rw [mul_zero]; exact h

lemma pne (hR : IsPadicIntRing p R) : (p : R) ≠ 0 := by
  have := nontriv hR
  intro h
  have := hR.2.1 p (primeOf hR).one_lt.le 1 (by rw [h, zero_mul])
  exact one_ne_zero this

lemma ppow_ne (hR : IsPadicIntRing p R) (k : ℕ) : ((p ^ k : ℕ) : R) ≠ 0 := by
  have := nontriv hR
  intro h
  have := hR.2.1 (p ^ k) (Nat.one_le_pow _ _ (primeOf hR).pos) 1 (by rw [h, zero_mul])
  exact one_ne_zero this

lemma isDomain (hR : IsPadicIntRing p R) : IsDomain R := by
  have := nontriv hR
  refine @NoZeroDivisors.to_isDomain R _ _ ⟨fun {a b} hab => ?_⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨i, u, u', hu, rfl⟩ := hR.2.2.2.1 a hne.1
  obtain ⟨j, v, v', hv, rfl⟩ := hR.2.2.2.1 b hne.2
  have h2 : ((p ^ (i + j) : ℕ) : R) * (u * v * (u' * v')) = 0 := by
    rw [pow_add, Nat.cast_mul]
    linear_combination (u' * v') * hab
  have h3 : u * v * (u' * v') = 1 := by linear_combination (v * v') * hu + hv
  rw [h3, mul_one] at h2
  exact ppow_ne hR _ h2

lemma notUnit (hR : IsPadicIntRing p R) (c : R) : ¬ IsUnit ((p : R) * c) := by
  rintro ⟨w, hw⟩
  apply hR.2.2.1 (c * ↑w⁻¹)
  rw [← mul_assoc, ← hw, Units.mul_inv]

lemma isPID (hR : IsPadicIntRing p R) [IsDomain R] : IsPrincipalIdealRing R := by
  haveI := IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization (R := R) ⟨(p : R), ?_, ?_⟩
  · infer_instance
  · refine ⟨fun h => notUnit hR 1 (by simpa using h), fun a b hab => ?_⟩
    have ha : a ≠ 0 := by rintro rfl; exact pne hR (by simpa using hab)
    have hb : b ≠ 0 := by rintro rfl; exact pne hR (by simpa using hab)
    obtain ⟨i, u, u', hu, rfl⟩ := hR.2.2.2.1 a ha
    obtain ⟨j, v, v', hv, rfl⟩ := hR.2.2.2.1 b hb
    have uu : IsUnit u := IsUnit.of_mul_eq_one u' hu
    have vv : IsUnit v := IsUnit.of_mul_eq_one v' hv
    rcases i with _ | i
    · left; simpa using uu
    rcases j with _ | j
    · right; simpa using vv
    exfalso
    apply hR.2.2.1 ((p : R) ^ (i + j) * (u * v))
    have hp := pne hR
    apply mul_left_cancel₀ hp
    push_cast at hab
    linear_combination -hab
  · intro x hx
    obtain ⟨k, u, u', hu, rfl⟩ := hR.2.2.2.1 x hx
    exact ⟨k, (IsUnit.of_mul_eq_one u' hu).unit, by simp⟩

lemma dvd1 (hR : IsPadicIntRing p R) (z : ℤ) (c : R) (h : (z : R) = (p : R) * c) :
    (p : ℤ) ∣ z := by
  by_contra hz
  rw [Int.natCast_dvd] at hz
  have hc : Nat.gcd z.natAbs p = 1 :=
    Nat.coprime_comm.mp ((primeOf hR).coprime_iff_not_dvd.mpr hz)
  obtain ⟨w, hw⟩ := hR.2.2.2.2.2 _ hc
  apply notUnit hR (c * w)
  rcases Int.natAbs_eq z with h1 | h1
  · rw [h1] at h
    simp only [Int.cast_natCast] at h
    have : (p : R) * (c * w) = 1 := by rw [← mul_assoc, ← h, hw]
    rw [this]; exact isUnit_one
  · rw [h1] at h
    simp only [Int.cast_neg, Int.cast_natCast] at h
    have : (p : R) * (c * w) = -1 := by rw [← mul_assoc, ← h, neg_mul, hw]
    rw [this]; exact isUnit_one.neg

lemma dvdPow (hR : IsPadicIntRing p R) [IsDomain R] (r : ℕ) :
    ∀ (z : ℤ) (c : R), (z : R) = ((p ^ r : ℕ) : R) * c → (p : ℤ) ^ r ∣ z := by
  induction r with
  | zero => intro z c _; simp
  | succ r ih =>
    intro z c h
    obtain ⟨z1, rfl⟩ := ih z ((p : R) * c) (by rw [h]; push_cast; ring)
    have hp : ((p : R) ^ r) ≠ 0 := pow_ne_zero _ (pne hR)
    have h2 : (z1 : R) = (p : R) * c := by
      apply mul_left_cancel₀ hp
      push_cast at h
      linear_combination h
    rw [pow_succ, mul_comm ((p:ℤ)^r) (p:ℤ), mul_comm ((p:ℤ)^r) z1]
    exact mul_dvd_mul_right (dvd1 hR z1 c h2) _

variable {G : Type} [AddCommGroup G] {m : ℕ}

lemma uniqueLift (hR : IsPadicIntRing p R) [IsDomain R] {r : ℕ} (u : (Fin m → R) →+ G)
    (x : G) (y : Fin m → R) (hx : (p ^ r) • x = u y)
    {k l : ℤ} {b c : R}
    (h : (k : R) + ((p ^ r : ℕ) : R) * b = l + ((p ^ r : ℕ) : R) * c) :
    k • x + u (b • y) = l • x + u (c • y) := by
  push_cast at h
  obtain ⟨j, hj⟩ := dvdPow hR r (k - l) (c - b) (by push_cast; linear_combination h)
  have hp : ((p ^ r : ℕ) : R) ≠ 0 := ppow_ne hR r
  have hj' : (j : R) = c - b := by
    apply mul_left_cancel₀ hp
    have := congrArg (fun z : ℤ => (z : R)) hj
    push_cast at this ⊢
    linear_combination h - this
  have he : k • x - l • x = u (c • y) - u (b • y) := by
    rw [← sub_smul, hj, mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, hx,
      ← map_zsmul, ← map_sub, ← sub_smul, ← hj', Int.cast_smul_eq_zsmul]
  rw [← sub_add_cancel (k • x) (l • x), he]
  abel

lemma liftLine (hR : IsPadicIntRing p R) [IsDomain R] {r t : ℕ} (u : (Fin m → R) →+ G)
    (f : G →+ (Fin m → R))
    (hu : ∀ a, f (u a) = (p ^ r * t) • a)
    (x : G) (y : Fin m → R) (hx : (p ^ r) • x = u y) (hy : f x = t • y) :
    ∃ s : R →+ G, ∀ a, f (s a) = t • (a • y) := by
  choose k b h using fun a => hR.2.2.2.2.1 a r
  let s : R →+ G := AddMonoidHom.mk' (fun a => k a • x + u (b a • y)) (by
    intro a d
    rw [add_add_add_comm (k a • x), ← add_smul, ← map_add, ← add_smul]
    apply uniqueLift hR u x y hx
    rw [← h (a + d), Int.cast_add, mul_add, add_add_add_comm, ← h a, ← h d])
  refine ⟨s, fun a => ?_⟩
  change f (k a • x + u (b a • y)) = _
  rw [map_add, map_zsmul, hy, hu]
  conv_rhs => rw [h a]
  simp only [← Nat.cast_smul_eq_nsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

theorem key (hR : IsPadicIntRing p R) [IsDomain R] [IsPrincipalIdealRing R]
    (f : G →+ (Fin m → R)) (u : (Fin m → R) →+ G) (n : ℕ) (hn : n ≠ 0)
    (hu : ∀ a, f (u a) = n • a) (hf : ∀ x, u (f x) = n • x) :
    ∃ σ : (Fin m → R) →+ G, Function.Injective (f.comp σ) ∧ ∀ x, ∃ v, f (σ v) = f x := by
  obtain ⟨r, t, ht, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (primeOf hR).ne_one
  obtain ⟨w, hw⟩ := hR.2.2.2.2.2 t (Nat.coprime_comm.mp ((primeOf hR).coprime_iff_not_dvd.mpr ht))
  rw [he] at hu hf
  have hinv (a : Fin m → R) : t • (w • a) = a := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, hw, one_smul]
  have hinv' (a : Fin m → R) : w • (t • a) = a := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm, hw, one_smul]
  have nne : (n : R) ≠ 0 := by
    intro h0
    have := hR.2.1 n (Nat.one_le_iff_ne_zero.mpr hn) 1 (by rw [h0, zero_mul])
    exact one_ne_zero this
  let S : Submodule R (Fin m → R) :=
    { carrier := Set.range f
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add f x y⟩
      zero_mem' := ⟨0, map_zero f⟩
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        obtain ⟨k, b, hab⟩ := hR.2.2.2.2.1 a r
        refine ⟨k • x + u (w • b • f x), ?_⟩
        rw [map_add, map_zsmul, hu, mul_smul, hinv, hab, add_smul, Int.cast_smul_eq_zsmul,
          mul_smul, Nat.cast_smul_eq_nsmul] }
  have memS (x : G) : f x ∈ S := ⟨x, rfl⟩
  let j : (Fin m → R) →ₗ[R] S := ((n : R) • (LinearMap.id : (Fin m → R) →ₗ[R] (Fin m → R))).codRestrict S
    (by
      intro a
      change (n : R) • a ∈ Set.range f
      rw [Nat.cast_smul_eq_nsmul]
      exact ⟨u a, by rw [hu, he]⟩)
  have hj : Function.Injective j := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact smul_right_injective _ nne this
  have hdim : Module.finrank R S = m := by
    have := le_antisymm S.finrank_le (LinearMap.finrank_le_finrank_of_injective hj)
    simpa using this
  let B := Module.finBasisOfFinrankEq R S hdim
  have hex : ∀ i, ∃ s : R →+ G, ∀ a, f (s a) = t • (a • (B i : Fin m → R)) := by
    intro i
    obtain ⟨x, hx⟩ := (B i).property
    apply liftLine hR u f hu (t • x)
    · rw [← hx, hf, mul_smul]
    · rw [map_nsmul, hx]
  choose l hl using hex
  let σ : (Fin m → R) →+ G := AddMonoidHom.mk' (fun v => ∑ i, l i (v i)) (by
    intro a b
    simp [Finset.sum_add_distrib])
  have hσ (v : Fin m → R) : f (σ v) = t • ((B.equivFun.symm v : S) : Fin m → R) := by
    change f (∑ i, l i (v i)) = _
    rw [map_sum]
    simp_rw [hl, ← Finset.smul_sum]
    simp [Module.Basis.equivFun_symm_apply]
  refine ⟨σ, fun v v' hvv => ?_, fun x => ?_⟩
  · have h1 := congrArg (fun a => w • a) (hσ v ▸ hσ v' ▸ hvv)
    simp only [hinv'] at h1
    exact B.equivFun.symm.injective (Subtype.ext h1)
  · let z : S := ⟨w • f x, S.smul_mem w (memS x)⟩
    refine ⟨B.equivFun z, ?_⟩
    rw [hσ, LinearEquiv.symm_apply_apply]
    exact hinv _

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_140405.main := by
  intro p g d N R G _ _ U hR hU hiso hidx
  obtain ⟨toVec, fromVec, hadd, hmem, hfadd, hlinv, hrinv⟩ := hiso
  haveI := isDomain hR
  haveI := isPID hR
  let H : AddSubgroup G :=
    { carrier := {x | U x}
      add_mem' := fun {a b} ha hb => hU.2.1 a b ha hb
      zero_mem' := hU.1
      neg_mem' := fun {a} ha => hU.2.2 a ha }
  obtain ⟨hN, reps, hreps⟩ := hidx
  have : Finite (G ⧸ H) := by
    apply Finite.of_surjective (fun i => (reps i : G ⧸ H))
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨i, hi⟩ := hreps x
    refine ⟨i, ?_⟩
    change ((reps i : G) : G ⧸ H) = x
    rw [QuotientAddGroup.eq]
    change U (-reps i + x)
    rwa [neg_add_eq_sub]
  haveI : H.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hn := AddSubgroup.FiniteIndex.index_ne_zero (H := H)
  set n := H.index
  have nmem (x : G) : U (n • x) := H.nsmul_index_mem x
  let u : (Fin (g * d) → R) →+ G := AddMonoidHom.mk' fromVec (fun a b => hfadd a b)
  let f : G →+ (Fin (g * d) → R) := AddMonoidHom.mk' (fun x => toVec (n • x))
    (fun x y => by rw [smul_add]; exact funext (hadd _ _ (nmem x) (nmem y)))
  have hu (a : Fin (g * d) → R) : f (u a) = n • a := by
    change toVec (n • u a) = _
    rw [← map_nsmul]
    exact hrinv _
  have hf (x : G) : u (f x) = n • x := hlinv _ (nmem x)
  have vtf (k : ℕ) (hk : 1 ≤ k) (v : Fin (g * d) → R) (h : k • v = 0) : v = 0 := by
    funext i
    have := congrFun h i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    exact hR.2.1 k hk _ this
  have hT (x : G) : IsTorsion x ↔ f x = 0 := by
    constructor
    · rintro ⟨k, hk, hkx⟩
      apply vtf k hk
      rw [← map_nsmul, hkx, map_zero]
    · intro h
      refine ⟨n, Nat.one_le_iff_ne_zero.mpr hn, ?_⟩
      rw [← hf, h, map_zero]
  have hUT (x : G) (hx : U x) (ht : IsTorsion x) : x = 0 := by
    rw [hT] at ht
    rw [← hlinv x hx] at ht ⊢
    change f (u (toVec x)) = 0 at ht
    rw [hu] at ht
    have := vtf n (Nat.one_le_iff_ne_zero.mpr hn) _ ht
    change u (toVec x) = 0
    rw [this, map_zero]
  obtain ⟨σ, hσi, hσs⟩ := key hR f u n hn hu hf
  refine ⟨⟨?_, ?_, ?_⟩, hUT, ?_, σ, fun v w => σ.map_add v w, ?_, ?_, ?_, ?_⟩
  · rw [hT, map_zero]
  · intro x y hx hy; rw [hT] at *; rw [map_add, hx, hy, add_zero]
  · intro x hx; rw [hT] at *; rw [map_neg, hx, neg_zero]
  · refine ⟨fun x => Classical.choose (hreps x), fun x y hx hy hxy => ?_⟩
    have hxy' : Classical.choose (hreps x) = Classical.choose (hreps y) := hxy
    have h1 := Classical.choose_spec (hreps x)
    have h2 := Classical.choose_spec (hreps y)
    rw [hxy'] at h1
    have h3 := hU.2.1 _ _ h1 (hU.2.2 _ h2)
    have h3' : U (x - y) := by
      convert h3 using 1
      abel
    have h4 : IsTorsion (x - y) := by
      rw [hT] at *; rw [map_sub, hx, hy, sub_zero]
    exact sub_eq_zero.mp (hUT _ h3' h4)
  · intro v w h
    exact hσi (congrArg f h)
  · intro v hv
    rw [hT] at hv
    apply hσi
    change f (σ v) = f (σ 0)
    rw [hv, map_zero, map_zero]
  · intro x
    obtain ⟨v, hv⟩ := hσs x
    refine ⟨v, x - σ v, ?_, by abel⟩
    rw [hT, map_sub, hv, sub_self]
  · intro v1 v2 t1 t2 h1 h2 h
    rw [hT] at h1 h2
    have h3 := congrArg f h
    rw [map_add, map_add, h1, h2, add_zero, add_zero] at h3
    have h4 : v1 = v2 := hσi h3
    subst h4
    exact ⟨rfl, add_left_cancel h⟩
