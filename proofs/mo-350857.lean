import OMAStatements.S_mo_350857
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.RingTheory.Ideal.Maximal

open OMA.S_mo_350857
open scoped BigOperators

namespace OMA.P_mo_350857

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

lemma scale {X : Type*} [AddCommGroup X] [Module A X] [Module B X]
    [IsScalarTower A B X] {n : ℕ} (b : B) (a : Fin n → A) (x : Fin n → X) :
    b • (∑ i, a i • x i) = ∑ i, a i • (b • x i) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm b (a i) (x i)

lemma map_sum (f : M →ₗ[B] N) {n : ℕ} (a : Fin n → A) (m : Fin n → M) :
    f (∑ i, a i • m i) = ∑ i, a i • f (m i) := by
  simp only [_root_.map_sum, LinearMap.map_smul_of_tower]

lemma common_eq (S : Submonoid B) (f : M →ₗ[B] N) [IsLocalizedModule S f]
    {n : ℕ} (x y : Fin n → M) (h : ∀ i, f (x i) = f (y i)) :
    ∃ s : S, ∀ i, (s : B) • x i = (s : B) • y i := by
  classical
  choose t ht using fun i => (IsLocalizedModule.eq_iff_exists S f).mp (h i)
  refine ⟨∏ i, t i, fun i => ?_⟩
  rw [Submonoid.coe_finsetProd, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    mul_smul, mul_smul]
  exact congrArg ((∏ j ∈ Finset.univ.erase i, (t j : B)) • ·) (ht i)

lemma loc (S : Submonoid B) (f : M →ₗ[B] N) [IsLocalizedModule S f] :
    LocalizedFlatnessTest (A := A) M S ↔ Module.Flat A N := by
  classical
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n a x hx
    obtain ⟨d, hd⟩ := IsLocalizedModule.exist_integer_multiples_of_finite S f x
    choose m hm using hd
    have hz : f (∑ i, a i • m i) = f 0 := by
      rw [map_sum]
      simp only [hm, ← scale, hx, smul_zero, map_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists S f).mp hz
    have hrel : ∑ i, a i • ((t : B) • m i) = 0 := by
      rw [← scale]
      simpa [Submonoid.smul_def] using ht
    obtain ⟨s, k, u, y, hy, hu⟩ := h n a _ hrel
    let v : S := s * t * d
    refine ⟨k, u, fun j => IsLocalizedModule.mk' f (y j) v, ?_, hu⟩
    intro i
    apply IsLocalizedModule.smul_injective f v
    change (v : B) • x i = (v : B) • ∑ j, u i j • IsLocalizedModule.mk' f (y j) v
    rw [scale]
    simp only [← Submonoid.smul_def, IsLocalizedModule.mk'_cancel']
    rw [← map_sum]
    rw [← hy i]
    simp only [v, Submonoid.coe_mul, mul_smul, LinearMap.map_smul, hm]
    rfl
  · intro h n a m hm
    have hz : ∑ i, a i • f (m i) = 0 := by
      rw [← map_sum, hm, map_zero]
    obtain ⟨k, u, z, hz, hu⟩ := h hz
    obtain ⟨d, hd⟩ := IsLocalizedModule.exist_integer_multiples_of_finite S f z
    choose y hy using hd
    have he : ∀ i, f ((d : B) • m i) = f (∑ j, u i j • y j) := by
      intro i
      rw [LinearMap.map_smul, show f (m i) = ∑ j, u i j • z j from hz i, scale, map_sum]
      simp only [hy]
    obtain ⟨t, ht⟩ := common_eq S f _ _ he
    refine ⟨t * d, k, u, fun j => (t : B) • y j, ?_, hu⟩
    intro i
    simpa only [Submonoid.coe_mul, mul_smul, scale] using ht i

lemma principal (b : B) : b ∈ flatLocusIdeal A M ↔
    LocalizedFlatnessTest (A := A) M (Submonoid.powers b) := by
  simp only [flatLocusIdeal, Submodule.mem_iInf, Ideal.mem_radical_iff]
  constructor
  · intro h n a m hm
    obtain ⟨k, hk⟩ := h n a ⟨m, hm⟩
    exact ⟨⟨b ^ k, ⟨k, rfl⟩⟩, hk⟩
  · intro h n a m
    obtain ⟨⟨s, k, rfl⟩, hs⟩ := h n a m.1 m.2
    exact ⟨k, hs⟩

lemma compare : AffineOpennessWithoutPoints (B := B) A M ↔
    AffineOpennessAtPrimes (B := B) A M := by
  constructor
  · intro h hf p hp htest
    obtain ⟨b, hb⟩ := h hf p.primeCompl htest
    exact ⟨b, b.prop, (principal b.val).mp hb⟩
  · intro h hf S hs
    by_contra! hn
    have hd : Disjoint ((flatLocusIdeal A M : Ideal B) : Set B) (S : Set B) :=
      Set.disjoint_left.mpr fun x hx hxS => hn ⟨x, hxS⟩ hx
    obtain ⟨p, hp, hle, hdis⟩ := Ideal.exists_le_prime_disjoint (flatLocusIdeal A M) S hd
    letI := hp
    have ht : LocalizedFlatnessTest (A := A) M p.primeCompl := by
      intro n a m hm
      obtain ⟨s, hspec⟩ := hs n a m hm
      exact ⟨⟨s, fun hmem => Set.disjoint_left.mp hdis hmem s.prop⟩, hspec⟩
    obtain ⟨b, hb, hpow⟩ := h hf p ht
    exact hb (hle ((principal b).mpr hpow))

end OMA.P_mo_350857

theorem OMA.solution : type_of% @OMA.S_mo_350857.main := by
  refine ⟨?_, OMA.P_mo_350857.principal, OMA.P_mo_350857.compare⟩
  intro S f hf
  exact OMA.P_mo_350857.loc S f
