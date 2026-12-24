import OMAStatements.S_mo_296428
import Mathlib

open OMA.S_mo_296428

private lemma foldl_comm_map {g : ℕ} {A : Type} [CommGroup A]
    (φ : FreeGroup (Fin (2 * g)) →* A) (L : List (Fin g)) (acc : FreeGroup (Fin (2 * g))) :
    φ (L.foldl
        (fun a i =>
          a * FreeGroup.of ⟨2 * i.val, by omega⟩ * FreeGroup.of ⟨2 * i.val + 1, by omega⟩ *
            (FreeGroup.of ⟨2 * i.val, by omega⟩)⁻¹ * (FreeGroup.of ⟨2 * i.val + 1, by omega⟩)⁻¹)
        acc) = φ acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [map_mul, map_inv]
    rw [show φ acc * φ (FreeGroup.of ⟨2 * i.val, by omega⟩) *
        φ (FreeGroup.of ⟨2 * i.val + 1, by omega⟩) *
        (φ (FreeGroup.of ⟨2 * i.val, by omega⟩))⁻¹ *
        (φ (FreeGroup.of ⟨2 * i.val + 1, by omega⟩))⁻¹ =
        φ acc * (φ (FreeGroup.of ⟨2 * i.val, by omega⟩) *
          (φ (FreeGroup.of ⟨2 * i.val, by omega⟩))⁻¹) *
        (φ (FreeGroup.of ⟨2 * i.val + 1, by omega⟩) *
          (φ (FreeGroup.of ⟨2 * i.val + 1, by omega⟩))⁻¹) by ac_rfl]
    simp

private lemma eulerSum_reflect (n : ℕ) (f g : ℕ → ℤ) (hfg : ∀ k ≤ n, f k = g (n - k)) :
    eulerSum n f = (-1 : ℤ) ^ n * eulerSum n g := by
  unfold eulerSum
  rw [Finset.mul_sum]
  have href : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * f k =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * f (n - k) := by
    exact (Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ k * f k) (n + 1)).symm
  rw [href]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hf : f (n - k) = g k := by
    have := hfg (n - k) (by omega)
    simpa [Nat.sub_sub_self hle] using this
  rw [hf]
  have hpow : (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
    have h1 : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h2 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℤ) ^ (n - k)
        = (-1 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [h2, mul_one]
      _ = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
      _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by rw [← h1]
  rw [hpow]; ring

theorem OMA.solution : type_of% @OMA.S_mo_296428.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Surface Euler characteristics & doubling formulas
    intro g k b
    refine ⟨fun hb => by unfold orientEuler nonOrientEuler; omega,
      fun hk => by unfold orientEuler nonOrientEuler; omega,
      by unfold orientEuler; omega,
      fun hb => by unfold orientEuler; omega⟩
  · -- (2) Surface group abelianization universal property
    intro g A _
    have hkill : ∀ φ : FreeGroup (Fin (2 * g)) →* A, φ (surfaceRel g) = 1 := fun φ => by
      unfold surfaceRel
      rw [foldl_comm_map φ, map_one]
    refine ⟨hkill, ?_⟩
    let N := Subgroup.normalClosure ({surfaceRel g} : Set (FreeGroup (Fin (2 * g))))
    have hker : ∀ φ : FreeGroup (Fin (2 * g)) →* A, N ≤ φ.ker := fun φ =>
      Subgroup.normalClosure_le_normal fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]; exact hkill φ
    exact ⟨{
      toFun := fun ψ i => ψ (QuotientGroup.mk (FreeGroup.of i))
      invFun := fun f => QuotientGroup.lift N (FreeGroup.lift f) (hker (FreeGroup.lift f))
      left_inv := fun ψ => by
        apply MonoidHom.ext; intro x
        induction x using QuotientGroup.induction_on with
        | H w =>
          have hlift : FreeGroup.lift (fun i => ψ (QuotientGroup.mk (FreeGroup.of i))) =
              ψ.comp (QuotientGroup.mk' N) :=
            FreeGroup.ext_hom _ _ fun i => by
              simp only [FreeGroup.lift_apply_of, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
              rfl
          simpa [QuotientGroup.lift_mk] using DFunLike.congr_fun hlift w
      right_inv := fun f => by
        ext i; simp [QuotientGroup.lift_mk]
    }⟩
  · -- (3) Odd-dimensional Poincare duality implies chi = 0
    intro n b hodd hsym
    have h := eulerSum_reflect n b b hsym
    rw [hodd.neg_one_pow] at h
    omega
  · -- (4) Relative Poincare-Lefschetz duality
    intro n bM bRel chiBdry hdu hchi
    have hrel : eulerSum n bRel = (-1 : ℤ) ^ n * eulerSum n bM := by
      have hsym : ∀ k ≤ n, bRel k = bM (n - k) := fun k hk => by
        have := hdu (n - k) (by omega)
        simpa [Nat.sub_sub_self hk] using this.symm
      exact eulerSum_reflect n bRel bM hsym
    refine ⟨hrel, fun hev => ?_, fun hodd => ?_⟩
    · rw [hev.neg_one_pow] at hrel; omega
    · rw [hodd.neg_one_pow] at hrel; omega
