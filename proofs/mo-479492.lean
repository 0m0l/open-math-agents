import OMAStatements.S_mo_479492

open OMA.S_mo_479492
open exteriorPower Module

namespace MO479492

/-- an element of the exterior square of the dual which, as an alternating form, is a finite
sum of products `F ∧ G` -/
def Good {K : Type} [Field K] (w : ⋀[K]^2 (Module.Dual K (ℕ →₀ K))) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F G : ι → Module.Dual K (ℕ →₀ K)), ∀ x y,
    pairingDual K (ℕ →₀ K) 2 w (ιMulti K 2 ![x, y]) = ∑ t, (F t x * G t y - F t y * G t x)

lemma good_all {K : Type} [Field K] (w : ⋀[K]^2 (Module.Dual K (ℕ →₀ K))) : Good w := by
  have hw : w ∈ Submodule.span K (Set.range (ιMulti K 2)) := by
    rw [ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f, rfl⟩ := hw
    refine ⟨Unit, inferInstance, fun _ => f 0, fun _ => f 1, fun x y => ?_⟩
    rw [pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
    simp
    ring
  | zero => exact ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, fun x y => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨ι, _, F, G, h⟩ := hu
    obtain ⟨ι', _, F', G', h'⟩ := hv
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim F F', Sum.elim G G', fun x y => ?_⟩
    rw [map_add, LinearMap.add_apply, h, h', Fintype.sum_sum_type]
    simp
  | smul c u _ hu =>
    obtain ⟨ι, _, F, G, h⟩ := hu
    refine ⟨ι, inferInstance, fun t => c • F t, G, fun x y => ?_⟩
    rw [map_smul, LinearMap.smul_apply, h, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
    ring

lemma exists_phi {K : Type} [Field K] : ∃ φ : Module.Dual K (⋀[K]^2 (ℕ →₀ K)),
    ∀ a b : ℕ, a < b →
      φ (ιMulti K 2 ![Finsupp.single a 1, Finsupp.single b 1]) = if b = 2 * a + 1 then 1 else 0 := by
  classical
  let bs : Basis ℕ K (ℕ →₀ K) := Finsupp.basisSingleOne
  let B := bs.exteriorPower 2
  refine ⟨B.constr K (fun s => if (Set.powersetCard.ofFinEmbEquiv.symm s) 1 =
    2 * (Set.powersetCard.ofFinEmbEquiv.symm s) 0 + 1 then (1 : K) else 0), fun a b hab => ?_⟩
  let e : Fin 2 ↪o ℕ := OrderEmbedding.ofStrictMono ![a, b] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)
  have he0 : e 0 = a := rfl
  have he1 : e 1 = b := rfl
  have h1 : ιMulti K 2 ![Finsupp.single a 1, Finsupp.single b 1] =
      B (Set.powersetCard.ofFinEmbEquiv e) := by
    rw [basis_apply, ιMulti_family]
    simp only [Equiv.symm_apply_apply]
    congr 1
    funext i
    fin_cases i
    · show Finsupp.single a 1 = bs (e 0)
      rw [he0]; simp [bs]
    · show Finsupp.single b 1 = bs (e 1)
      rw [he1]; simp [bs]
  rw [h1, Basis.constr_basis]
  simp only [Equiv.symm_apply_apply, he0, he1]

lemma no_surj {K : Type} [Field K] :
    ¬ Function.Surjective (exteriorPower.pairingDual K (ℕ →₀ K) 2) := by
  intro hsurj
  obtain ⟨φ, hφ⟩ := exists_phi (K := K)
  obtain ⟨w, hw⟩ := hsurj φ
  obtain ⟨ι, _, F, G, hFG⟩ := good_all w
  set n : ℕ := 2 * Fintype.card ι + 1 with hn
  let U : Matrix (Fin n) (ι × Bool) K := fun i s =>
    if s.2 then F s.1 (Finsupp.single (n + i) 1) else - G s.1 (Finsupp.single (n + i) 1)
  let V : Matrix (ι × Bool) (Fin n) K := fun s j =>
    if s.2 then G s.1 (Finsupp.single (2 * (n + j) + 1) 1)
    else F s.1 (Finsupp.single (2 * (n + j) + 1) 1)
  have hUV : U * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have key := hFG (Finsupp.single (n + i) 1) (Finsupp.single (2 * (n + j) + 1) 1)
    rw [hw, hφ _ _ (by omega)] at key
    simp only [U, V, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    rw [Matrix.one_apply]
    have hc : (2 * (n + (j : ℕ)) + 1 = 2 * (n + (i : ℕ)) + 1) ↔ i = j := by
      constructor
      · intro h; ext; omega
      · intro h; rw [h]
    have hs : ∑ x, ((F x (Finsupp.single (n + i) 1) * G x (Finsupp.single (2 * (n + j) + 1) 1)) +
        (-G x (Finsupp.single (n + i) 1)) * F x (Finsupp.single (2 * (n + j) + 1) 1)) =
        ∑ t, (F t (Finsupp.single (n + i) 1) * G t (Finsupp.single (2 * (n + j) + 1) 1) -
          F t (Finsupp.single (2 * (n + j) + 1) 1) * G t (Finsupp.single (n + i) 1)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hs, ← key]
    by_cases hij : i = j
    · simp [hij]
    · have : ¬ (2 * (n + (j : ℕ)) + 1 = 2 * (n + (i : ℕ)) + 1) := fun h => hij (hc.mp h)
      rw [if_neg this, if_neg hij]
  have h1 := Matrix.rank_one (n := Fin n) (R := K)
  rw [← hUV] at h1
  have h2 := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1 h2
  omega

end MO479492

theorem OMA.solution : type_of% @OMA.S_mo_479492.main := by
  intro K _
  exact MO479492.no_surj
