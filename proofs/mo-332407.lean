import OMAStatements.S_mo_332407

open OMA.S_mo_332407
open Polynomial AlgebraicGeometry AlgebraicGeometry.StructureSheaf CategoryTheory Opposite TopologicalSpace

namespace OMA.P_mo_332407

variable (k : Type) [Field k]

abbrev R := meetingPlanes k
abbrev P := Plane k
abbrev F := FractionRing (P k)
noncomputable abbrev S := ActualSections (R k) (fourChartOpen k)
noncomputable abbrev a := firstCoordinate k X (by simp [origin])
noncomputable abbrev b := secondCoordinate k X (by simp [origin])
noncomputable abbrev c := secondCoordinate k (C X) (by simp [origin])

def diagonal : P k →+* R k where
  toFun x := ⟨(x,x), rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma noeth : IsNoetherianRing (R k) := by
  letI : Algebra (P k) (R k) := (diagonal k).toAlgebra
  let f : R k →ₗ[P k] P k × P k :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : IsNoetherian (P k) (R k) := isNoetherian_of_injective f Subtype.val_injective
  exact isNoetherian_of_tower (P k) inferInstance

lemma separate (p : PrimeSpectrum (R k)) (h : p ∈ firstPatch k)
    (h' : p ∈ secondPatch k) : False := by
  change (_ ∉ p.asIdeal ∨ _ ∉ p.asIdeal) at h h'
  rcases h with h|h <;> rcases h' with h'|h'
  all_goals
    exact (p.isPrime.mem_or_mem (show _ * _ ∈ p.asIdeal by
      rw [show _ * _ = (0 : R k) by apply Subtype.ext; simp]
      exact p.asIdeal.zero_mem)).elim h h'

noncomputable def e : S k := by
  classical
  refine ⟨fun p => if p.1 ∈ secondPatch k then 1 else 0, ?_⟩
  intro p
  by_cases h : p.1 ∈ secondPatch k
  · refine ⟨secondPatch k, h, homOfLE le_sup_right, 1, 1, fun q => ?_⟩
    refine ⟨q.1.isPrime.one_notMem, ?_⟩
    change (if (q.1 : PrimeSpectrum (R k)) ∈ secondPatch k then (1 : Localizations (R k) q.1) else 0) = _
    exact (if_pos q.2).trans OreLocalization.one_def
  · have hp : p.1 ∈ firstPatch k := p.2.resolve_right h
    refine ⟨firstPatch k, hp, homOfLE le_sup_left, 0, 1, fun q => ?_⟩
    refine ⟨q.1.isPrime.one_notMem, ?_⟩
    change (if (q.1 : PrimeSpectrum (R k)) ∈ secondPatch k then (1 : Localizations (R k) q.1) else 0) = _
    exact (if_neg (separate k q.1 q.2)).trans (LocalizedModule.zero_mk _).symm

lemma ae : a k • e k = 0 := by
  classical
  apply Subtype.ext
  funext p
  change a k • (if p.1 ∈ secondPatch k then 1 else 0 : Localizations (R k) p.1) = 0
  split_ifs with h
  · letI : p.1.asIdeal.IsPrime := p.1.isPrime
    rw [OreLocalization.one_def]
    change a k • LocalizedModule.mk (1 : R k) (1 : p.1.asIdeal.primeCompl) = 0
    rw [LocalizedModule.smul'_mk, smul_eq_mul, mul_one]
    rw [← LocalizedModule.zero_mk (1 : p.1.asIdeal.primeCompl), LocalizedModule.mk_eq]
    change b k ∉ p.1.asIdeal ∨ c k ∉ p.1.asIdeal at h
    rcases h with h|h
    · refine ⟨⟨b k,h⟩, ?_⟩
      change b k * (1 * a k) = b k * (1 * 0)
      apply Subtype.ext
      simp
    · refine ⟨⟨c k,h⟩, ?_⟩
      change c k * (1 * a k) = c k * (1 * 0)
      apply Subtype.ext
      simp
  · simp

noncomputable def pr : R k →+* P k := (RingHom.snd _ _).comp (meetingPlanes k).subtype
noncomputable def frac : R k →+* F k := (algebraMap (P k) (F k)).comp (pr k)
noncomputable abbrev B (r : R k) := ActualSections (R k) (PrimeSpectrum.basicOpen r)

noncomputable def res {U V : Opens (PrimeSpectrum (R k))} (h : V ≤ U) :
    ActualSections (R k) U →+* ActualSections (R k) V :=
  ((Spec.structureSheaf (R k)).obj.map (homOfLE h).op).hom

noncomputable def lift (r : R k) (h : frac k r ≠ 0) : B k r →+* F k :=
  IsLocalization.Away.lift r (g := frac k) (isUnit_iff_ne_zero.mpr h)

set_option maxHeartbeats 2000000 in
lemma lift_res {r s : R k} (hr : frac k r ≠ 0) (hs : frac k s ≠ 0)
    (h : PrimeSpectrum.basicOpen s ≤ PrimeSpectrum.basicOpen r) :
    (lift k s hs).comp (res k h) = lift k r hr := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  apply RingHom.ext
  intro x
  change lift k s hs (algebraMap (R k) (B k s) x) = lift k r hr (algebraMap (R k) (B k r) x)
  exact (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hs) x).trans (IsLocalization.Away.lift_eq r (isUnit_iff_ne_zero.mpr hr) x).symm

theorem hb : frac k (b k) ≠ 0 := by
  change algebraMap (P k) (F k) X ≠ 0
  exact fun h => X_ne_zero ((IsFractionRing.injective (P k) (F k)) (by simpa using h))

theorem hc : frac k (c k) ≠ 0 := by
  change algebraMap (P k) (F k) (C X) ≠ 0
  exact fun h => C_ne_zero.mpr X_ne_zero ((IsFractionRing.injective (P k) (F k)) (by simpa using h))

noncomputable def phi : S k →+* F k :=
  (lift k (b k) (hb k)).comp (res k (le_sup_left.trans le_sup_right))

set_option maxHeartbeats 3000000 in
lemma phi_c : phi k = (lift k (c k) (hc k)).comp (res k (le_sup_right.trans le_sup_right)) := by
  have hbc : frac k (b k * c k) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hb k) (hc k)
  have hl : PrimeSpectrum.basicOpen (b k * c k) ≤ PrimeSpectrum.basicOpen (b k) := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have hr : PrimeSpectrum.basicOpen (b k * c k) ≤ PrimeSpectrum.basicOpen (c k) := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
  rw [phi, ← lift_res k (hb k) hbc hl, ← lift_res k (hc k) hbc hr]
  rfl

set_option maxHeartbeats 2000000 in
lemma phi_map (r : R k) : phi k (algebraMap (R k) (S k) r) = frac k r := by
  change lift k (b k) (hb k) (algebraMap (R k) (B k (b k)) r) = frac k r
  exact IsLocalization.Away.lift_eq (S := B k (b k)) (b k) (isUnit_iff_ne_zero.mpr (hb k)) r

lemma phi_e : phi k (e k) = 1 := by
  have h : res k (le_sup_left.trans (le_sup_right : secondPatch k ≤ fourChartOpen k)) (e k) = (1 : B k (b k)) := by
    classical
    apply Subtype.ext
    funext p
    change (if p.1 ∈ secondPatch k then 1 else 0 : Localizations (R k) p.1) = 1
    exact if_pos (Or.inl p.2)
  change lift k (b k) (hb k) _ = 1
  rw [h, map_one]

set_option maxHeartbeats 2000000 in
lemma polynomial (t : S k) : ∃ p : P k, phi k t = algebraMap _ _ p := by
  obtain ⟨n,u,hu⟩ := IsLocalization.Away.surj (b k) (res k (le_sup_left.trans le_sup_right) t : B k (b k))
  obtain ⟨m,v,hv⟩ := IsLocalization.Away.surj (c k) (res k (le_sup_right.trans le_sup_right) t : B k (c k))
  have hu' := congrArg (lift k (b k) (hb k)) hu
  have hv' := congrArg (lift k (c k) (hc k)) hv
  simp only [map_mul, map_pow, lift, IsLocalization.Away.lift_eq] at hu' hv'
  change phi k t * algebraMap (P k) (F k) X ^ n = algebraMap (P k) (F k) (pr k u) at hu'
  change ((lift k (c k) (hc k)).comp (res k (le_sup_right.trans le_sup_right))) t *
    algebraMap (P k) (F k) (C X) ^ m = algebraMap (P k) (F k) (pr k v) at hv'
  rw [← phi_c k] at hv'
  have hcross : pr k u * (C X)^m = pr k v * X^n := by
    apply IsFractionRing.injective (P k) (F k)
    simp only [map_mul, map_pow, ← hu', ← hv']
    ring
  have hd : ¬ (X : P k) ∣ C X := by simp [Polynomial.X_dvd_iff]
  have hd' : ¬ (X : P k) ∣ (C X)^m := fun h => hd (Polynomial.prime_X.dvd_of_dvd_pow h)
  obtain ⟨w,hw⟩ := Polynomial.prime_X.pow_dvd_of_dvd_mul_right n hd' (show X^n ∣ pr k u * (C X)^m by rw [hcross]; exact dvd_mul_left _ _)
  refine ⟨w, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero n (hb k))
  change phi k t * algebraMap (P k) (F k) X ^ n = algebraMap (P k) (F k) w * algebraMap (P k) (F k) X ^ n
  rw [hu', hw, map_mul, map_pow, mul_comm]

end OMA.P_mo_332407

open OMA.P_mo_332407

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332407.main := by
  intro k _
  refine ⟨noeth k, ?_⟩
  intro h
  letI := h
  have rel : ∑ i : Fin 1, (fun _ => a k) i • (fun _ => e k) i = 0 := by simp [ae]
  obtain ⟨n,d,y,hy,hd⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R k) (M := S k) (f := fun _ : Fin 1 => a k) (x := fun _ : Fin 1 => e k) rel
  have H := hy 0
  choose w hw using fun j => polynomial k (y j)
  have hd' (j : Fin n) : origin k (pr k (d 0 j)) = 0 := by
    have hh : a k * d 0 j = 0 := by simpa using hd j
    have hfst : X * (d 0 j).1.1 = 0 := congrArg (fun r : R k => r.1.1) hh
    have hz := (mul_eq_zero.mp hfst).resolve_left X_ne_zero
    exact ((d 0 j).2.symm.trans (by rw [hz, map_zero]))
  have heq : (1 : F k) = algebraMap (P k) (F k) (∑ j, pr k (d 0 j) * w j) := by
    have h' := congrArg (phi k) H
    simpa only [phi_e, map_sum, Algebra.smul_def, map_mul, phi_map, hw, frac, RingHom.comp_apply] using h'
  have hpoly : (1 : P k) = ∑ j, pr k (d 0 j) * w j := IsFractionRing.injective (P k) (F k) (by rw [map_one]; exact heq)
  have := congrArg (origin k) hpoly
  simp [hd'] at this
