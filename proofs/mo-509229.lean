import OMAStatements.S_mo_509229
import Mathlib

namespace MO509229

open Classical OMA.S_mo_509229

universe u v

/-! ### Part 1: Unnormalized Bar Complex, Normalization, and `∂ ∘ ∂ = 0` -/

abbrev RawBarChain (Γ : Type u) (M : Type v) [AddCommGroup M] (n : ℕ) : Type (max u v) :=
  (Fin n → Γ) →₀ M

noncomputable def normProj (Γ : Type u) [One Γ] (M : Type v) [AddCommGroup M] (n : ℕ) :
    RawBarChain Γ M n →ₗ[ℤ] BarChainCoeff Γ M n :=
  Finsupp.lsum ℤ fun x => mkBarCoeffLM x

noncomputable def normIncl (Γ : Type u) [One Γ] (M : Type v) [AddCommGroup M] (n : ℕ) :
    BarChainCoeff Γ M n →ₗ[ℤ] RawBarChain Γ M n :=
  Finsupp.lsum ℤ fun x => Finsupp.lsingle x.1

lemma mkBarCoeffLM_of_norm {Γ : Type u} [One Γ] {M : Type v} [AddCommGroup M] {n : ℕ}
    (x : NormTuple Γ n) (m : M) :
    mkBarCoeffLM x.1 m = Finsupp.single x m := by
  simp [mkBarCoeffLM, x.2, Finsupp.lsingle_apply]

lemma mkBarCoeffLM_eq_zero_of_has_one {Γ : Type u} [One Γ] {M : Type v} [AddCommGroup M] {n : ℕ}
    (x : Fin n → Γ) (r : Fin n) (hr : x r = 1) :
    (mkBarCoeffLM (M := M) x) = 0 := by
  have h : ¬ ∀ i : Fin n, x i ≠ 1 := fun hall => hall r hr
  simp [mkBarCoeffLM, h]

lemma normProj_single_eq_zero {Γ : Type u} [One Γ] {M : Type v} [AddCommGroup M] {n : ℕ}
    (x : Fin n → Γ) (r : Fin n) (hr : x r = 1) (m : M) :
    normProj Γ M n (Finsupp.single x m) = 0 := by
  simp [normProj, mkBarCoeffLM_eq_zero_of_has_one x r hr]

lemma normProj_comp_normIncl (Γ : Type u) [One Γ] (M : Type v) [AddCommGroup M] (n : ℕ) :
    (normProj Γ M n).comp (normIncl Γ M n) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun m => ?_
  simp [normProj, normIncl, mkBarCoeffLM_of_norm]

/-- Unified face operator `d_k` (`0 ≤ k ≤ n + 1`) on raw `(n + 1)`-tuples. -/
def barFaceAll {Γ : Type u} [Mul Γ] {n : ℕ} (x : Fin (n + 1) → Γ) (k : Fin (n + 2)) :
    Fin n → Γ :=
  if _h0 : k.1 = 0 then barFace0 x
  else if _hlt : k.1 < n + 1 then barFaceInner x ⟨k.1 - 1, by omega⟩
  else barFaceLast x

/-- Unified coefficient action `barActAll` (`id` for `k ≤ n`, `act (x (last n))` for `k = n+1`). -/
def barActAll {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) {n : ℕ} (x : Fin (n + 1) → Γ) (k : Fin (n + 2)) :
    M →ₗ[ℤ] M :=
  if k.1 = n + 1 then act (x (Fin.last n)) else LinearMap.id

lemma barFaceAll_zero {Γ : Type u} [Mul Γ] {n : ℕ} (x : Fin (n + 1) → Γ) :
    barFaceAll x 0 = barFace0 x := by
  simp [barFaceAll]

lemma barFaceAll_inner {Γ : Type u} [Mul Γ] {n : ℕ} (x : Fin (n + 1) → Γ) (r : Fin n) :
    barFaceAll x ⟨r.1 + 1, by omega⟩ = barFaceInner x r := by
  have h2 : r.1 + 1 < n + 1 := by omega
  simp [barFaceAll, h2]

lemma barFaceAll_last {Γ : Type u} [Mul Γ] {n : ℕ} (x : Fin (n + 1) → Γ) :
    barFaceAll x (Fin.last (n + 1)) = barFaceLast x := by
  simp [barFaceAll]

lemma barFaceAll_apply {Γ : Type u} [Mul Γ] {n : ℕ} (x : Fin (n + 1) → Γ) (k : Fin (n + 2))
    (j : Fin n) :
    barFaceAll x k j =
      if j.1 + 1 < k.1 then x j.castSucc
      else if j.1 + 1 = k.1 then x j.castSucc * x j.succ
      else x j.succ := by
  unfold barFaceAll
  by_cases h0 : k.1 = 0
  · rw [dif_pos h0]
    have hj1 : ¬ j.1 + 1 < k.1 := by omega
    have hj2 : ¬ j.1 + 1 = k.1 := by omega
    rw [if_neg hj1, if_neg hj2]
    rfl
  · rw [dif_neg h0]
    by_cases hlt : k.1 < n + 1
    · rw [dif_pos hlt]
      unfold barFaceInner
      dsimp only
      by_cases h1 : j.1 < k.1 - 1
      · have h1' : j.1 + 1 < k.1 := by omega
        rw [if_pos h1, if_pos h1']
      · have h1' : ¬ j.1 + 1 < k.1 := by omega
        rw [if_neg h1, if_neg h1']
        by_cases h2 : j.1 = k.1 - 1
        · have h2' : j.1 + 1 = k.1 := by omega
          have hc : (⟨k.1 - 1, by omega⟩ : Fin n).castSucc = j.castSucc := by ext; simp; omega
          have hs : (⟨k.1 - 1, by omega⟩ : Fin n).succ = j.succ := by ext; simp; omega
          rw [if_pos h2, if_pos h2', hc, hs]
        · have h2' : ¬ j.1 + 1 = k.1 := by omega
          rw [if_neg h2, if_neg h2']
    · rw [dif_neg hlt]
      have hk : k.1 = n + 1 := by omega
      have hj1 : j.1 + 1 < k.1 := by omega
      rw [if_pos hj1]
      rfl

lemma barFaceAll_simplicial {Γ : Type u} [Semigroup Γ] {n : ℕ} (x : Fin (n + 2) → Γ)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1) :
    barFaceAll (barFaceAll x j) i =
      barFaceAll (barFaceAll x i.castSucc) ⟨j.1 - 1, by omega⟩ := by
  funext t
  simp only [barFaceAll_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;>
    first
    | omega
    | rfl
    | (have heq : t.castSucc.succ = t.succ.castSucc := by ext; simp
       rw [heq, mul_assoc])

lemma barActAll_simplicial {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) {n : ℕ} (x : Fin (n + 2) → Γ)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1) :
    (barActAll act (barFaceAll x j) i).comp (barActAll act x j) =
      (barActAll act (barFaceAll x i.castSucc) ⟨j.1 - 1, by omega⟩).comp
        (barActAll act x i.castSucc) := by
  unfold barActAll
  by_cases hj : j.1 = n + 2
  · have hj1 : j.1 - 1 = n + 1 := by omega
    have hi2 : i.castSucc.1 ≠ n + 2 := by simp; omega
    by_cases hi : i.1 = n + 1
    · rw [if_pos hi, if_pos hj, if_pos hj1, if_neg hi2, LinearMap.comp_id]
      have hL : barFaceAll x j (Fin.last n) = x (Fin.last n).castSucc := by
        rw [barFaceAll_apply]; rw [if_pos (by simp [hj])]
      have hR : barFaceAll x i.castSucc (Fin.last n) =
          x (Fin.last n).castSucc * x (Fin.last (n + 1)) := by
        rw [barFaceAll_apply]
        have c1 : ¬ (Fin.last n).1 + 1 < i.castSucc.1 := by simp [hi]
        have c2 : (Fin.last n).1 + 1 = i.castSucc.1 := by simp [hi]
        have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
        rw [if_neg c1, if_pos c2, hsucc]
      rw [hL, hR, map_mul]
      rfl
    · rw [if_neg hi, if_pos hj, if_pos hj1, if_neg hi2, LinearMap.id_comp, LinearMap.comp_id]
      have hR : barFaceAll x i.castSucc (Fin.last n) = x (Fin.last (n + 1)) := by
        rw [barFaceAll_apply]
        have c1 : ¬ (Fin.last n).1 + 1 < i.castSucc.1 := by simp; omega
        have c2 : ¬ (Fin.last n).1 + 1 = i.castSucc.1 := by simp; omega
        have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
        rw [if_neg c1, if_neg c2, hsucc]
      rw [hR]
  · have hj1 : j.1 - 1 ≠ n + 1 := by omega
    have hi1 : i.1 ≠ n + 1 := by omega
    have hi2 : i.castSucc.1 ≠ n + 2 := by simp; omega
    rw [if_neg hi1, if_neg hj, if_neg hj1, if_neg hi2]

noncomputable def rawBarDiff {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) :
    RawBarChain Γ M (n + 1) →ₗ[ℤ] RawBarChain Γ M n :=
  Finsupp.lsum ℤ fun x =>
    ∑ k : Fin (n + 2),
      ((-1 : ℤ) ^ k.1) • (Finsupp.lsingle (barFaceAll x k)).comp (barActAll act x k)

lemma rawBarDiff_single {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) (x : Fin (n + 1) → Γ) (m : M) :
    rawBarDiff act n (Finsupp.single x m) =
      ∑ k : Fin (n + 2),
        ((-1 : ℤ) ^ k.1) • Finsupp.single (barFaceAll x k) (barActAll act x k m) := by
  simp [rawBarDiff]

lemma sum_fin_cancel_pairs {M : Type*} [AddCommGroup M] (m : ℕ)
    (f : Fin (m + 2) → Fin (m + 1) → M)
    (hpair : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)), i.1 < j.1 →
      f j i + f i.castSucc ⟨j.1 - 1, by omega⟩ = 0) :
    (∑ j : Fin (m + 2), ∑ i : Fin (m + 1), f j i) = 0 := by
  rw [← Fintype.sum_prod_type']
  let S₁ : Finset (Fin (m + 2) × Fin (m + 1)) :=
    Finset.univ.filter (fun p => p.2.1 < p.1.1)
  let S₂ : Finset (Fin (m + 2) × Fin (m + 1)) :=
    Finset.univ.filter (fun p => ¬ p.2.1 < p.1.1)
  have hsplit : (∑ p : Fin (m + 2) × Fin (m + 1), f p.1 p.2) =
      (∑ p ∈ S₁, f p.1 p.2) + (∑ p ∈ S₂, f p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (m + 2) × Fin (m + 1) => p.2.1 < p.1.1)
      (fun p => f p.1 p.2)).symm
  rw [hsplit]
  have hbij : (∑ p ∈ S₂, f p.1 p.2) =
      ∑ p ∈ S₁, f p.2.castSucc ⟨p.1.1 - 1, by omega⟩ := by
    symm
    refine Finset.sum_nbij'
      (fun p => (p.2.castSucc, ⟨p.1.1 - 1, by omega⟩))
      (fun q => (q.2.succ, ⟨q.1.1 % (m + 1), Nat.mod_lt _ (by omega)⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hp ⊢
      omega
    · intro q hq
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hq1 : q.1.1 < m + 1 := by omega
      simp [Nat.mod_eq_of_lt hq1]
      omega
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      ext
      · simp; omega
      · simp [Nat.mod_eq_of_lt p.2.2]
    · intro q hq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hq1 : q.1.1 < m + 1 := by omega
      ext
      · simp [Nat.mod_eq_of_lt hq1]
      · simp
    · intro _ _
      rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hpair p.2 p.1 hp

lemma rawBarDiff_comp_rawBarDiff {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) :
    (rawBarDiff act n).comp (rawBarDiff act (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, rawBarDiff_single,
    map_sum, map_zsmul, Finset.smul_sum]
  refine sum_fin_cancel_pairs (n + 1)
    (fun j i => ((-1 : ℤ) ^ j.1) • ((-1 : ℤ) ^ i.1) •
      Finsupp.single (barFaceAll (barFaceAll x j) i)
        (barActAll act (barFaceAll x j) i (barActAll act x j m))) ?_
  intro i j hij
  have hf := barFaceAll_simplicial x i j hij
  have ha := congr_arg (fun L => L m) (barActAll_simplicial act x i j hij)
  simp only [LinearMap.comp_apply] at ha
  rw [hf, ha, smul_smul, smul_smul, ← add_smul]
  have hsign : ((-1 : ℤ) ^ j.1) * ((-1 : ℤ) ^ i.1) +
      ((-1 : ℤ) ^ i.castSucc.1) * ((-1 : ℤ) ^ (j.1 - 1)) = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j.1 ≠ 0 by omega)
    rw [hm, Nat.succ_sub_one, pow_succ]
    simp only [Fin.val_castSucc]
    ring
  rw [hsign, zero_smul]

lemma barDiffCoeff_eq_sum_barFaceAll {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) (x : NormTuple Γ (n + 1)) (m : M) :
    barDiffCoeff act n (Finsupp.single x m) =
      ∑ k : Fin (n + 2),
        ((-1 : ℤ) ^ k.1) • mkBarCoeffLM (barFaceAll x.1 k) (barActAll act x.1 k m) := by
  simp only [barDiffCoeff, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, pow_zero, one_smul, barFaceAll_zero, Fin.val_succ, Fin.val_castSucc,
    Fin.val_last]
  have h0 : barActAll act x.1 0 = LinearMap.id := by simp [barActAll]
  have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
  have hlast_face : barFaceAll x.1 (Fin.last n).succ = barFaceLast x.1 := by
    rw [hlast_eq, barFaceAll_last]
  have hlast_act : barActAll act x.1 (Fin.last n).succ = act (x.1 (Fin.last n)) := by
    rw [hlast_eq]; simp [barActAll]
  have hinner : ∀ r : Fin n,
      barFaceAll x.1 r.castSucc.succ = barFaceInner x.1 r ∧
      barActAll act x.1 r.castSucc.succ = LinearMap.id := by
    intro r
    refine ⟨barFaceAll_inner x.1 r, ?_⟩
    unfold barActAll
    rw [if_neg (by simp; omega)]
  rw [h0, hlast_face, hlast_act, LinearMap.id_apply]
  have hsum : (∑ r : Fin n, ((-1 : ℤ) ^ (r.1 + 1)) •
      mkBarCoeffLM (barFaceAll x.1 r.castSucc.succ) (barActAll act x.1 r.castSucc.succ m)) =
      ∑ r : Fin n, ((-1 : ℤ) ^ (r.1 + 1)) • mkBarCoeffLM (barFaceInner x.1 r) m := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(hinner r).1, (hinner r).2, LinearMap.id_apply]
  rw [hsum, add_assoc]

lemma normProj_rawBarDiff_eq_zero_of_has_one {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) (x : Fin (n + 1) → Γ) (r : Fin (n + 1)) (hr : x r = 1)
    (m : M) :
    normProj Γ M n (rawBarDiff act n (Finsupp.single x m)) = 0 := by
  rw [rawBarDiff_single, map_sum]
  have hterm : ∀ k : Fin (n + 2),
      normProj Γ M n (((-1 : ℤ) ^ k.1) •
        Finsupp.single (barFaceAll x k) (barActAll act x k m)) =
      ((-1 : ℤ) ^ k.1) • mkBarCoeffLM (barFaceAll x k) (barActAll act x k m) := by
    intro k
    simp [normProj]
  simp_rw [hterm]
  have hother : ∀ k : Fin (n + 2), k ≠ r.castSucc → k ≠ r.succ →
      ((-1 : ℤ) ^ k.1) • mkBarCoeffLM (barFaceAll x k) (barActAll act x k m) = 0 := by
    intro k hk1 hk2
    have hk1' : k.1 ≠ r.1 := fun h => hk1 (Fin.ext h)
    have hk2' : k.1 ≠ r.1 + 1 := fun h => hk2 (Fin.ext h)
    by_cases hlt : k.1 < r.1
    · let t : Fin n := ⟨r.1 - 1, by omega⟩
      have hface : barFaceAll x k t = 1 := by
        rw [barFaceAll_apply]
        have c1 : ¬ t.1 + 1 < k.1 := by simp [t]; omega
        have c2 : ¬ t.1 + 1 = k.1 := by simp [t]; omega
        have htsucc : t.succ = r := by ext; simp [t]; omega
        rw [if_neg c1, if_neg c2, htsucc, hr]
      rw [mkBarCoeffLM_eq_zero_of_has_one _ t hface, LinearMap.zero_apply, smul_zero]
    · let t : Fin n := ⟨r.1, by omega⟩
      have hface : barFaceAll x k t = 1 := by
        rw [barFaceAll_apply]
        have c1 : t.1 + 1 < k.1 := by simp [t]; omega
        have htcast : t.castSucc = r := by ext; simp [t]
        rw [if_pos c1, htcast, hr]
      rw [mkBarCoeffLM_eq_zero_of_has_one _ t hface, LinearMap.zero_apply, smul_zero]
  have hne : r.castSucc ≠ r.succ := by
    intro h; have := congr_arg Fin.val h; simp at this
  have hsum : (∑ k : Fin (n + 2),
      ((-1 : ℤ) ^ k.1) • mkBarCoeffLM (barFaceAll x k) (barActAll act x k m)) =
      ((-1 : ℤ) ^ r.castSucc.1) •
        mkBarCoeffLM (barFaceAll x r.castSucc) (barActAll act x r.castSucc m) +
      ((-1 : ℤ) ^ r.succ.1) •
        mkBarCoeffLM (barFaceAll x r.succ) (barActAll act x r.succ m) := by
    rw [← Finset.sum_subset (s₁ := {r.castSucc, r.succ}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hother k hk.1 hk.2
  rw [hsum]
  have hface_eq : barFaceAll x r.castSucc = barFaceAll x r.succ := by
    funext j
    simp only [barFaceAll_apply, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;>
      first
      | omega
      | rfl
      | (have hjs : j.succ = r := by ext; simp; omega
         rw [hjs, hr, mul_one])
      | (have hjc : j.castSucc = r := by ext; simp; omega
         rw [hjc, hr, one_mul])
  have hact_eq : barActAll act x r.castSucc = barActAll act x r.succ := by
    unfold barActAll
    rw [if_neg (by simp; omega)]
    by_cases hc2 : r.succ.1 = n + 1
    · rw [if_pos hc2]
      have hrlast : r = Fin.last n := by ext; simp at hc2 ⊢; omega
      rw [← hrlast, hr, map_one]; rfl
    · rw [if_neg hc2]
  rw [hface_eq, hact_eq, ← add_smul]
  have hsign : (-1 : ℤ) ^ r.castSucc.1 + (-1 : ℤ) ^ r.succ.1 = 0 := by
    simp [pow_succ]
  rw [hsign, zero_smul]

lemma normProj_comp_rawBarDiff {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) :
    (normProj Γ M n).comp (rawBarDiff act n) =
      (barDiffCoeff act n).comp (normProj Γ M (n + 1)) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases h : ∀ i : Fin (n + 1), x i ≠ 1
  · have hnp : normProj Γ M (n + 1) (Finsupp.single x m) = Finsupp.single ⟨x, h⟩ m := by
      simp [normProj, mkBarCoeffLM, h, Finsupp.lsingle_apply]
    rw [hnp, barDiffCoeff_eq_sum_barFaceAll, rawBarDiff_single, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [normProj]
  · push Not at h
    rcases h with ⟨r, hr⟩
    rw [normProj_single_eq_zero x r hr, map_zero]
    exact normProj_rawBarDiff_eq_zero_of_has_one act n x r hr m

theorem barDiffCoeff_comp_barDiffCoeff {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) :
    (barDiffCoeff act n).comp (barDiffCoeff act (n + 1)) = 0 := by
  have h1 : ((barDiffCoeff act n).comp (barDiffCoeff act (n + 1))).comp
      (normProj Γ M (n + 2)) = 0 := by
    calc ((barDiffCoeff act n).comp (barDiffCoeff act (n + 1))).comp (normProj Γ M (n + 2))
        = (barDiffCoeff act n).comp ((barDiffCoeff act (n + 1)).comp (normProj Γ M (n + 2))) := rfl
      _ = (barDiffCoeff act n).comp ((normProj Γ M (n + 1)).comp (rawBarDiff act (n + 1))) := by
            rw [normProj_comp_rawBarDiff]
      _ = ((barDiffCoeff act n).comp (normProj Γ M (n + 1))).comp (rawBarDiff act (n + 1)) := rfl
      _ = ((normProj Γ M n).comp (rawBarDiff act n)).comp (rawBarDiff act (n + 1)) := by
            rw [normProj_comp_rawBarDiff]
      _ = (normProj Γ M n).comp ((rawBarDiff act n).comp (rawBarDiff act (n + 1))) := rfl
      _ = 0 := by rw [rawBarDiff_comp_rawBarDiff, LinearMap.comp_zero]
  have h2 := congr_arg (fun L => L.comp (normIncl Γ M (n + 2))) h1
  simpa [LinearMap.comp_assoc, normProj_comp_normIncl] using h2

/-! ### Part 2: Filtration Subcomplex & Conjugation Action of `Q` on `H_q(K)` -/

noncomputable def countOutK {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : Fin n → G) : ℕ :=
  (Finset.univ.filter fun j : Fin n => x j ∉ ι.range).card

lemma countInK_add_countOutK {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : NormTuple G n) :
    countInK ι x + countOutK ι x.1 = n := by
  unfold countInK countOutK
  simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin n => x.1 j ∈ ι.range)

lemma filt_cond_iff {K G : Type u} [Group K] [Group G] (ι : K →* G) (i : ℤ) {n : ℕ}
    (x : NormTuple G n) :
    (n : ℤ) - i ≤ (countInK ι x : ℤ) ↔ (countOutK ι x.1 : ℤ) ≤ i := by
  have h := countInK_add_countOutK ι x
  omega

lemma mem_filtSub_iff {K G : Type u} [Group K] [Group G] (ι : K →* G) (i : ℤ) {n : ℕ}
    (v : BarChain G n) :
    v ∈ filtSub ι i n ↔ ∀ x ∈ v.support, (countOutK ι x.1 : ℤ) ≤ i := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, rfl⟩ y hy
      have hyx : y = x := by
        have := Finsupp.support_single_subset hy
        simpa using this
      subst hyx
      exact (filt_cond_iff ι i y).mp hx
    · simp
    · intro a b _ _ ha hb x hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      · exact ha x h
      · exact hb x h
    · intro c a _ ha x hx
      exact ha x (Finsupp.support_smul hx)
  · intro hv
    rw [← Finsupp.sum_single v, Finsupp.sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hsingle : Finsupp.single x (v x) = v x • Finsupp.single x 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨x, (filt_cond_iff ι i x).mpr (hv x hx), rfl⟩

lemma filtSub_mono {K G : Type u} [Group K] [Group G] (ι : K →* G) {i j : ℤ} (hij : i ≤ j)
    (n : ℕ) :
    filtSub ι i n ≤ filtSub ι j n := by
  intro v hv
  rw [mem_filtSub_iff] at hv ⊢
  intro x hx
  exact le_trans (hv x hx) hij

lemma filtSub_of_neg {K G : Type u} [Group K] [Group G] (ι : K →* G) {i : ℤ} (hi : i < 0)
    (n : ℕ) :
    filtSub ι i n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [mem_filtSub_iff] at hv
  ext x
  by_contra hne
  have hx := hv x (Finsupp.mem_support_iff.mpr hne)
  omega

lemma filtSub_of_ge {K G : Type u} [Group K] [Group G] (ι : K →* G) {i : ℤ} {n : ℕ}
    (hi : (n : ℤ) ≤ i) :
    filtSub ι i n = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  rw [mem_filtSub_iff]
  intro x _
  have hle : countOutK ι x.1 ≤ n := by
    unfold countOutK
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

lemma countOutK_barFace0_le {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : Fin (n + 1) → G) :
    countOutK ι (barFace0 x) ≤ countOutK ι x := by
  unfold countOutK barFace0
  refine Finset.card_le_card_of_injOn Fin.succ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro a _ b _ h; exact Fin.succ_injective _ h

lemma countOutK_barFaceLast_le {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : Fin (n + 1) → G) :
    countOutK ι (barFaceLast x) ≤ countOutK ι x := by
  unfold countOutK barFaceLast
  refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro a _ b _ h; exact Fin.castSucc_injective _ h

lemma countOutK_barFaceInner_le {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : Fin (n + 1) → G) (r : Fin n) :
    countOutK ι (barFaceInner x r) ≤ countOutK ι x := by
  unfold countOutK
  let f : Fin n → Fin (n + 1) := fun j =>
    if j.1 < r.1 then j.castSucc
    else if j.1 = r.1 then
      if x r.castSucc ∉ ι.range then r.castSucc else r.succ
    else j.succ
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    unfold barFaceInner at hj
    dsimp only [f]
    by_cases h1 : j.1 < r.1
    · rw [if_pos h1] at hj ⊢; exact hj
    · rw [if_neg h1] at hj ⊢
      by_cases h2 : j.1 = r.1
      · rw [if_pos h2] at hj ⊢
        by_cases h3 : x r.castSucc ∉ ι.range
        · rw [if_pos h3]; exact h3
        · rw [if_neg h3]
          intro hmem
          exact hj (Subgroup.mul_mem _ (not_not.mp h3) hmem)
      · rw [if_neg h2] at hj ⊢; exact hj
  · intro a _ b _ hab
    dsimp only [f] at hab
    have hval := congr_arg Fin.val hab
    split_ifs at hval <;> (ext; simp at hval ⊢; omega)

lemma countOutK_barFaceAll_le {K G : Type u} [Group K] [Group G] (ι : K →* G) {n : ℕ}
    (x : Fin (n + 1) → G) (k : Fin (n + 2)) :
    countOutK ι (barFaceAll x k) ≤ countOutK ι x := by
  unfold barFaceAll
  split_ifs
  · exact countOutK_barFace0_le ι x
  · exact countOutK_barFaceInner_le ι x _
  · exact countOutK_barFaceLast_le ι x

theorem filtSub_diff_le {K G : Type u} [Group K] [Group G] (ι : K →* G) (i : ℤ) (n : ℕ) :
    (filtSub ι i (n + 1)).map (barDiff G n) ≤ filtSub ι i n := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  change barDiff G n (Finsupp.single x 1) ∈ filtSub ι i n
  rw [barDiff, barDiffCoeff_eq_sum_barFaceAll]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rw [mem_filtSub_iff]
  intro y hy
  unfold mkBarCoeffLM at hy
  split_ifs at hy with hnorm
  · simp only [Finsupp.lsingle_apply] at hy
    have hyx : y = ⟨barFaceAll x.1 k, hnorm⟩ := by
      have := Finsupp.support_single_subset hy
      simpa using this
    subst hyx
    have hle := countOutK_barFaceAll_le ι x.1 k
    have hx' := (filt_cond_iff ι i x).mp hx
    dsimp only
    omega
  · simp at hy

/-! #### Conjugation action of `G` and `Q` on `H_q(K)` -/

section Conjugation

variable {K G Q : Type u} [Group K] [Group G] [Group Q]
variable (ι : K →* G) (π : G →* Q)
variable (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : ι.range = π.ker)

include hι hexact in
lemma ι_conjKFun (g : G) (k : K) : ι (conjKFun ι g k) = g * ι k * g⁻¹ := by
  have hmem : g * ι k * g⁻¹ ∈ ι.range := by
    rw [hexact, MonoidHom.mem_ker, map_mul, map_mul, map_inv]
    have hk : π (ι k) = 1 := by
      rw [← MonoidHom.mem_ker, ← hexact]
      exact ⟨k, rfl⟩
    simp [hk]
  rcases hmem with ⟨k', hk'⟩
  unfold conjKFun
  rw [← hk', Function.leftInverse_invFun hι k']

include hι hexact in
lemma conjKFun_mul (g : G) (k₁ k₂ : K) :
    conjKFun ι g (k₁ * k₂) = conjKFun ι g k₁ * conjKFun ι g k₂ := by
  apply hι
  rw [map_mul, ι_conjKFun ι π hι hexact, ι_conjKFun ι π hι hexact, ι_conjKFun ι π hι hexact,
    map_mul]
  group

include hι hexact in
lemma conjKFun_one (g : G) : conjKFun ι g 1 = 1 := by
  apply hι
  rw [ι_conjKFun ι π hι hexact, map_one]
  group

include hι hexact in
lemma conjKFun_eq_one_iff (g : G) (k : K) : conjKFun ι g k = 1 ↔ k = 1 := by
  constructor
  · intro h
    apply hι
    have h1 := ι_conjKFun ι π hι hexact g k
    rw [h, map_one] at h1
    have : g * ι k * g⁻¹ = 1 := h1.symm
    have h2 : g⁻¹ * (g * ι k * g⁻¹) * g = g⁻¹ * 1 * g := by rw [this]
    simpa [mul_assoc] using h2
  · rintro rfl; exact conjKFun_one ι π hι hexact g

include hι hexact in
lemma conjKFun_id (k : K) : conjKFun ι 1 k = k := by
  apply hι; rw [ι_conjKFun ι π hι hexact]; group

include hι hexact in
lemma conjKFun_comp (g₁ g₂ : G) (k : K) :
    conjKFun ι (g₁ * g₂) k = conjKFun ι g₁ (conjKFun ι g₂ k) := by
  apply hι
  rw [ι_conjKFun ι π hι hexact, ι_conjKFun ι π hι hexact, ι_conjKFun ι π hι hexact]
  group

include hι hexact in
lemma conjKFun_inner (k₀ k : K) : conjKFun ι (ι k₀) k = k₀ * k * k₀⁻¹ := by
  apply hι
  rw [ι_conjKFun ι π hι hexact, map_mul, map_mul, map_inv]

include hι hexact in
lemma conjBarChain_comm_barDiff (g : G) (q : ℕ) :
    (barDiff K q).comp (conjBarChain ι g (q + 1)) =
      (conjBarChain ι g q).comp (barDiff K q) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, conjBarChain, Finsupp.lsum_single]
  have hnorm : ∀ j : Fin (q + 1), conjKFun ι g (x.1 j) ≠ 1 := fun j h =>
    x.2 j ((conjKFun_eq_one_iff ι π hι hexact g _).mp h)
  rw [mkBarCoeffLM_of_norm ⟨_, hnorm⟩, barDiff, barDiffCoeff_eq_sum_barFaceAll,
    barDiffCoeff_eq_sum_barFaceAll, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hact1 : ∀ (y : Fin (q + 1) → K) (a : Fin (q + 2)),
      barActAll (1 : K →* Module.End ℤ ℤ) y a c = c := by
    intro y a; unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
  simp only [hact1, map_zsmul]
  congr 1
  have hface : barFaceAll (fun j => conjKFun ι g (x.1 j)) k =
      fun j => conjKFun ι g (barFaceAll x.1 k j) := by
    funext j
    rw [barFaceAll_apply, barFaceAll_apply]
    split_ifs
    · rfl
    · exact (conjKFun_mul ι π hι hexact g _ _).symm
    · rfl
  rw [hface]
  by_cases hfk : ∀ j : Fin q, barFaceAll x.1 k j ≠ 1
  · have hfk' : ∀ j : Fin q, conjKFun ι g (barFaceAll x.1 k j) ≠ 1 := fun j h =>
      hfk j ((conjKFun_eq_one_iff ι π hι hexact g _).mp h)
    rw [mkBarCoeffLM_of_norm ⟨_, hfk'⟩, mkBarCoeffLM_of_norm ⟨_, hfk⟩]
    simp [mkBarCoeffLM, hfk']
  · push Not at hfk
    rcases hfk with ⟨j, hj⟩
    have hj' : conjKFun ι g (barFaceAll x.1 k j) = 1 := by
      rw [hj, conjKFun_one ι π hι hexact]
    rw [mkBarCoeffLM_eq_zero_of_has_one _ j hj', mkBarCoeffLM_eq_zero_of_has_one _ j hj]
    simp

include hι hexact in
lemma conjBarChain_comm_barDiffOut (g : G) (q : ℕ) :
    (barDiffOut K q).comp (conjBarChain ι g q) =
      (conjBarChain ι g (q - 1)).comp (barDiffOut K q) := by
  cases q with
  | zero => simp [barDiffOut, barDiffOutCoeff]
  | succ q => exact conjBarChain_comm_barDiff ι π hι hexact g q

include hι hexact in
lemma conjBarChain_one (q : ℕ) : conjBarChain ι 1 q = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, conjBarChain, Finsupp.lsum_single,
    LinearMap.id_apply]
  have h : (fun j => conjKFun ι 1 (x.1 j)) = x.1 := funext fun j => conjKFun_id ι π hι hexact _
  rw [h, mkBarCoeffLM_of_norm]

include hι hexact in
lemma conjBarChain_mul (g₁ g₂ : G) (q : ℕ) :
    conjBarChain ι (g₁ * g₂) q = (conjBarChain ι g₁ q).comp (conjBarChain ι g₂ q) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, conjBarChain, Finsupp.lsum_single]
  have h2 : ∀ j, conjKFun ι g₂ (x.1 j) ≠ 1 := fun j h =>
    x.2 j ((conjKFun_eq_one_iff ι π hι hexact g₂ _).mp h)
  rw [mkBarCoeffLM_of_norm ⟨_, h2⟩]
  simp only [Finsupp.lsum_single]
  have h : (fun j => conjKFun ι (g₁ * g₂) (x.1 j)) =
      (fun j => conjKFun ι g₁ (conjKFun ι g₂ (x.1 j))) :=
    funext fun j => conjKFun_comp ι π hι hexact g₁ g₂ _
  rw [h]

/-- Raw inner-conjugation homotopy tuple: insert `k₀` at slot `s` and conjugate entries `< s`. -/
def innerTuple (k₀ : K) {q : ℕ} (x : Fin q → K) (s : Fin (q + 1)) : Fin (q + 1) → K :=
  fun i =>
    if _h1 : i.1 < s.1 then k₀ * x ⟨i.1, by omega⟩ * k₀⁻¹
    else if _h2 : i.1 = s.1 then k₀
    else x ⟨i.1 - 1, by omega⟩

noncomputable def rawInnerHomotopy (k₀ : K) (q : ℕ) :
    RawBarChain K ℤ q →ₗ[ℤ] RawBarChain K ℤ (q + 1) :=
  Finsupp.lsum ℤ fun x =>
    ∑ s : Fin (q + 1), ((-1 : ℤ) ^ s.1) • Finsupp.lsingle (innerTuple k₀ x s)

lemma rawInnerHomotopy_single (k₀ : K) (q : ℕ) (x : Fin q → K) (c : ℤ) :
    rawInnerHomotopy k₀ q (Finsupp.single x c) =
      ∑ s : Fin (q + 1), ((-1 : ℤ) ^ s.1) • Finsupp.single (innerTuple k₀ x s) c := by
  simp [rawInnerHomotopy]

lemma innerTuple_face_cancel (k₀ : K) {q : ℕ} (x : Fin q → K) (s : Fin q) :
    barFaceAll (innerTuple k₀ x s.castSucc) s.succ.castSucc =
      barFaceAll (innerTuple k₀ x s.succ) s.succ.castSucc := by
  funext j
  simp only [barFaceAll_apply, innerTuple, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;>
    first
    | omega
    | rfl
    | (have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin q) = ⟨j.1, by omega⟩ := by ext; simp
       rw [hidx]; group)

lemma innerTuple_face_zero (k₀ : K) {q : ℕ} (x : Fin q → K) :
    barFaceAll (innerTuple k₀ x 0) 0 = x := by
  funext j
  rw [barFaceAll_apply]
  have c1 : ¬ j.1 + 1 < (0 : Fin (q + 2)).1 := by simp
  have c2 : ¬ j.1 + 1 = (0 : Fin (q + 2)).1 := by simp
  rw [if_neg c1, if_neg c2]
  unfold innerTuple
  rw [dif_neg (by simp), dif_neg (by simp)]
  rfl

lemma innerTuple_face_last (k₀ : K) {q : ℕ} (x : Fin q → K) :
    barFaceAll (innerTuple k₀ x (Fin.last q)) (Fin.last (q + 1)) =
      fun j => k₀ * x j * k₀⁻¹ := by
  funext j
  simp only [barFaceAll_apply, innerTuple, Fin.val_last, Fin.val_castSucc]
  split_ifs <;> first | omega | rfl

lemma innerTuple_face_lt (k₀ : K) {q : ℕ} (x : Fin (q + 1) → K)
    (k : Fin (q + 2)) (s : Fin (q + 2)) (hks : k.1 < s.1) :
    barFaceAll (innerTuple k₀ x s) k.castSucc =
      innerTuple k₀ (barFaceAll x k) ⟨s.1 - 1, by omega⟩ := by
  funext j
  simp only [barFaceAll_apply, innerTuple, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;>
    first
    | omega
    | rfl
    | (congr 1; ext; simp; omega)
    | (have h1 : (⟨j.1, by omega⟩ : Fin (q + 1)) = (⟨j.1, by omega⟩ : Fin q).castSucc := by
         ext; simp
       have h2 : (⟨j.1 + 1, by omega⟩ : Fin (q + 1)) = (⟨j.1, by omega⟩ : Fin q).succ := by
         ext; simp
       rw [h1, h2]; group)

lemma innerTuple_face_gt (k₀ : K) {q : ℕ} (x : Fin (q + 1) → K)
    (k : Fin (q + 2)) (s : Fin (q + 2)) (hsk : s.1 < k.1) :
    barFaceAll (innerTuple k₀ x s) k.succ =
      innerTuple k₀ (barFaceAll x k) ⟨s.1, by omega⟩ := by
  funext j
  simp only [barFaceAll_apply, innerTuple, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;>
    first
    | omega
    | rfl
    | (congr 1; ext; simp; omega)
    | (have h1 : (⟨j.1 - 1, by omega⟩ : Fin (q + 1)) = (⟨j.1 - 1, by omega⟩ : Fin q).castSucc := by
         ext; simp
       have h2 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (q + 1)) = (⟨j.1 - 1, by omega⟩ : Fin q).succ := by
         ext; simp; omega
       rw [h1, h2])

lemma rawInnerHomotopy_spec_zero (k₀ : K) (x : Fin 0 → K) (c : ℤ) :
    rawBarDiff (1 : K →* Module.End ℤ ℤ) 0 (rawInnerHomotopy k₀ 0 (Finsupp.single x c)) =
      Finsupp.single x c - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c := by
  have heq : (fun j : Fin 0 => k₀ * x j * k₀⁻¹) = x := funext fun j => j.elim0
  rw [heq, sub_self, rawInnerHomotopy_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    rawBarDiff_single, Fin.sum_univ_two]
  have hact : ∀ (a : Fin 2), barActAll (1 : K →* Module.End ℤ ℤ) (innerTuple k₀ x 0) a c = c := by
    intro a; unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
  simp only [hact, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
  have h01 : barFaceAll (innerTuple k₀ x 0) 0 = barFaceAll (innerTuple k₀ x 0) 1 :=
    funext fun j => j.elim0
  rw [h01, add_neg_cancel]

lemma rawInnerHomotopy_spec_succ (k₀ : K) (q : ℕ) (x : Fin (q + 1) → K) (c : ℤ) :
    rawBarDiff (1 : K →* Module.End ℤ ℤ) (q + 1)
        (rawInnerHomotopy k₀ (q + 1) (Finsupp.single x c)) +
      rawInnerHomotopy k₀ q (rawBarDiff (1 : K →* Module.End ℤ ℤ) q (Finsupp.single x c)) =
      Finsupp.single x c - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c := by
  have hact1 : ∀ {m : ℕ} (y : Fin (m + 1) → K) (a : Fin (m + 2)),
      barActAll (1 : K →* Module.End ℤ ℤ) y a c = c := by
    intro m y a; unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
  rw [rawInnerHomotopy_single, map_sum, rawBarDiff_single, map_sum]
  simp_rw [map_zsmul, rawBarDiff_single, rawInnerHomotopy_single, hact1, Finset.smul_sum]
  let F : Fin (q + 2) → Fin (q + 3) → RawBarChain K ℤ (q + 1) :=
    fun s k => ((-1 : ℤ) ^ s.1) • ((-1 : ℤ) ^ k.1) •
      Finsupp.single (barFaceAll (innerTuple k₀ x s) k) c
  let G : Fin (q + 2) → Fin (q + 1) → RawBarChain K ℤ (q + 1) :=
    fun k s => ((-1 : ℤ) ^ k.1) • ((-1 : ℤ) ^ s.1) •
      Finsupp.single (innerTuple k₀ (barFaceAll x k) s) c
  change (∑ s : Fin (q + 2), ∑ k : Fin (q + 3), F s k) +
      (∑ k : Fin (q + 2), ∑ s : Fin (q + 1), G k s) = _
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let SDiag : Finset (Fin (q + 2) × Fin (q + 3)) :=
    Finset.univ.filter fun p => p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1
  let SLt : Finset (Fin (q + 2) × Fin (q + 3)) :=
    Finset.univ.filter fun p => p.2.1 < p.1.1
  let SGt : Finset (Fin (q + 2) × Fin (q + 3)) :=
    Finset.univ.filter fun p => p.1.1 + 1 < p.2.1
  have hFpart : (∑ p : Fin (q + 2) × Fin (q + 3), F p.1 p.2) =
      (∑ p ∈ SDiag, F p.1 p.2) + (∑ p ∈ SLt, F p.1 p.2) + (∑ p ∈ SGt, F p.1 p.2) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (q + 2) × Fin (q + 3) => p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1)
      (fun p => F p.1 p.2)).symm
    have h2 : (Finset.univ.filter fun p : Fin (q + 2) × Fin (q + 3) =>
        ¬ (p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1)) = SLt ∪ SGt := by
      ext p; simp only [SLt, SGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint SLt SGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [SLt, SGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    rw [h1, h2, Finset.sum_union hdisj, add_assoc]
  let GLe : Finset (Fin (q + 2) × Fin (q + 1)) :=
    Finset.univ.filter fun p => p.1.1 ≤ p.2.1
  let GGt : Finset (Fin (q + 2) × Fin (q + 1)) :=
    Finset.univ.filter fun p => ¬ p.1.1 ≤ p.2.1
  have hGpart : (∑ p : Fin (q + 2) × Fin (q + 1), G p.1 p.2) =
      (∑ p ∈ GLe, G p.1 p.2) + (∑ p ∈ GGt, G p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (q + 2) × Fin (q + 1) => p.1.1 ≤ p.2.1)
      (fun p => G p.1 p.2)).symm
  have hLt : (∑ p ∈ SLt, F p.1 p.2) + (∑ p ∈ GLe, G p.1 p.2) = 0 := by
    have hbij : (∑ p ∈ GLe, G p.1 p.2) =
        ∑ p ∈ SLt, G ⟨p.2.1 % (q + 2), Nat.mod_lt _ (by omega)⟩ ⟨p.1.1 - 1, by omega⟩ := by
      symm
      refine Finset.sum_nbij'
        (fun p => (⟨p.2.1 % (q + 2), Nat.mod_lt _ (by omega)⟩, ⟨p.1.1 - 1, by omega⟩))
        (fun p => (p.2.succ, p.1.castSucc))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [SLt, GLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hlt : p.2.1 < q + 2 := by omega
        simp [Nat.mod_eq_of_lt hlt]; omega
      · intro p hp
        simp only [SLt, GLe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.val_castSucc] at hp ⊢
        omega
      · intro p hp
        simp only [SLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt : p.2.1 < q + 2 := by omega
        ext
        · simp; omega
        · simp [Nat.mod_eq_of_lt hlt]
      · intro p hp
        simp only [GLe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext
        · simp [Nat.mod_eq_of_lt p.1.2]
        · simp
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [SLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlt : p.2.1 < q + 2 := by omega
    let k' : Fin (q + 2) := ⟨p.2.1, hlt⟩
    have hk'cast : k'.castSucc = p.2 := by ext; rfl
    have hmod : (⟨p.2.1 % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = k' := by
      ext; exact Nat.mod_eq_of_lt hlt
    dsimp only [F, G]
    rw [hmod, ← hk'cast, innerTuple_face_lt k₀ x k' p.1 hp, smul_smul, smul_smul, ← add_smul]
    have hmod_val : k'.castSucc.1 % (q + 2) = k'.1 := Nat.mod_eq_of_lt k'.2
    rw [hmod_val]
    have hsign : (-1 : ℤ) ^ p.1.1 * (-1 : ℤ) ^ k'.castSucc.1 +
        (-1 : ℤ) ^ k'.1 * (-1 : ℤ) ^ (p.1.1 - 1) = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show p.1.1 ≠ 0 by omega)
      rw [hm, Nat.succ_sub_one, pow_succ]; simp [k']; ring
    rw [hsign, zero_smul]
  have hGt : (∑ p ∈ SGt, F p.1 p.2) + (∑ p ∈ GGt, G p.1 p.2) = 0 := by
    have hbij : (∑ p ∈ GGt, G p.1 p.2) =
        ∑ p ∈ SGt, G ⟨p.2.1 - 1, by omega⟩ ⟨p.1.1 % (q + 1), Nat.mod_lt _ (by omega)⟩ := by
      symm
      refine Finset.sum_nbij'
        (fun p => (⟨p.2.1 - 1, by omega⟩, ⟨p.1.1 % (q + 1), Nat.mod_lt _ (by omega)⟩))
        (fun p => (p.2.castSucc, p.1.succ))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [SGt, GGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hlt : p.1.1 < q + 1 := by omega
        simp [Nat.mod_eq_of_lt hlt]; omega
      · intro p hp
        simp only [SGt, GGt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
          Fin.val_succ] at hp ⊢
        omega
      · intro p hp
        simp only [SGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt : p.1.1 < q + 1 := by omega
        ext
        · simp [Nat.mod_eq_of_lt hlt]
        · simp; omega
      · intro p hp
        simp only [GGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext
        · simp
        · simp [Nat.mod_eq_of_lt p.2.2]
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [SGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlt : p.1.1 < q + 1 := by omega
    let k' : Fin (q + 2) := ⟨p.2.1 - 1, by omega⟩
    have hk'succ : k'.succ = p.2 := by ext; simp [k']; omega
    have hmod_val : p.1.1 % (q + 1) = p.1.1 := Nat.mod_eq_of_lt hlt
    have hmod : (⟨p.1.1 % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = ⟨p.1.1, hlt⟩ := by
      ext; exact hmod_val
    have hface : barFaceAll (innerTuple k₀ x p.1) p.2 =
        innerTuple k₀ (barFaceAll x k') ⟨p.1.1, hlt⟩ := by
      rw [← hk'succ]; exact innerTuple_face_gt k₀ x k' p.1 (by simp [k']; omega)
    dsimp only [F, G]
    rw [hmod, hface, smul_smul, smul_smul, ← add_smul, hmod_val]
    have hsign : (-1 : ℤ) ^ p.1.1 * (-1 : ℤ) ^ p.2.1 +
        (-1 : ℤ) ^ (p.2.1 - 1) * (-1 : ℤ) ^ p.1.1 = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show p.2.1 ≠ 0 by omega)
      rw [hm, Nat.succ_sub_one, pow_succ]; ring
    rw [hsign, zero_smul]
  have hDiag : (∑ p ∈ SDiag, F p.1 p.2) =
      Finsupp.single x c - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c := by
    let SD0 : Finset (Fin (q + 2) × Fin (q + 3)) :=
      Finset.univ.filter fun p => p.2.1 = p.1.1
    let SD1 : Finset (Fin (q + 2) × Fin (q + 3)) :=
      Finset.univ.filter fun p => p.2.1 = p.1.1 + 1
    have hSDu : SDiag = SD0 ∪ SD1 := by
      ext p; simp [SDiag, SD0, SD1]
    have hSDd : Disjoint SD0 SD1 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [SD0, SD1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hSDu, Finset.sum_union hSDd]
    have hS0 : (∑ p ∈ SD0, F p.1 p.2) = ∑ s : Fin (q + 2), F s s.castSucc := by
      refine Finset.sum_nbij' (fun p => p.1) (fun s => (s, s.castSucc)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s _; simp [SD0]
      · intro p hp
        simp only [SD0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp [hp]
      · intro _ _; rfl
      · intro p hp
        simp only [SD0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have : p.2 = p.1.castSucc := Fin.ext hp
        rw [this]
    have hS1 : (∑ p ∈ SD1, F p.1 p.2) = ∑ s : Fin (q + 2), F s s.succ := by
      refine Finset.sum_nbij' (fun p => p.1) (fun s => (s, s.succ)) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s _; simp [SD1]
      · intro p hp
        simp only [SD1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        ext <;> simp [hp]
      · intro _ _; rfl
      · intro p hp
        simp only [SD1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have : p.2 = p.1.succ := Fin.ext hp
        rw [this]
    rw [hS0, hS1]
    rw [Fin.sum_univ_succ (f := fun s : Fin (q + 2) => F s s.castSucc),
      Fin.sum_univ_castSucc (f := fun s : Fin (q + 2) => F s s.succ)]
    have hF0 : F 0 (Fin.castSucc 0) = Finsupp.single x c := by
      dsimp only [F]; rw [show Fin.castSucc (0 : Fin (q + 2)) = 0 from rfl, innerTuple_face_zero]
      simp
    have hFlast : F (Fin.last (q + 1)) (Fin.last (q + 1)).succ =
        - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c := by
      dsimp only [F]
      have hl : (Fin.last (q + 1)).succ = Fin.last (q + 2) := rfl
      rw [hl, innerTuple_face_last, smul_smul]
      have hsign : (-1 : ℤ) ^ (Fin.last (q + 1)).1 * (-1 : ℤ) ^ (Fin.last (q + 2)).1 = -1 := by
        simp only [Fin.val_last, ← pow_add]
        have : q + 1 + (q + 2) = 2 * (q + 1) + 1 := by omega
        rw [this, pow_add, pow_mul]; norm_num
      rw [hsign, neg_one_smul]
    have hcancel : (∑ i : Fin (q + 1), F i.succ i.succ.castSucc) +
        (∑ i : Fin (q + 1), F i.castSucc i.castSucc.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [F]
      have hsucc : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [hsucc, innerTuple_face_cancel k₀ x i, smul_smul, smul_smul, ← add_smul]
      have hsign : (-1 : ℤ) ^ i.succ.1 * (-1 : ℤ) ^ i.succ.castSucc.1 +
          (-1 : ℤ) ^ i.castSucc.1 * (-1 : ℤ) ^ i.succ.castSucc.1 = 0 := by
        simp [pow_succ]
      rw [hsign, zero_smul]
    rw [hF0, hFlast]
    calc Finsupp.single x c + (∑ i : Fin (q + 1), F i.succ i.succ.castSucc) +
          ((∑ i : Fin (q + 1), F i.castSucc i.castSucc.succ) +
            -Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c)
        = (Finsupp.single x c - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c) +
          ((∑ i : Fin (q + 1), F i.succ i.succ.castSucc) +
            (∑ i : Fin (q + 1), F i.castSucc i.castSucc.succ)) := by abel
      _ = Finsupp.single x c - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c := by
          rw [hcancel, add_zero]
  rw [hFpart, hGpart]
  calc (∑ p ∈ SDiag, F p.1 p.2) + (∑ p ∈ SLt, F p.1 p.2) + (∑ p ∈ SGt, F p.1 p.2) +
        ((∑ p ∈ GLe, G p.1 p.2) + (∑ p ∈ GGt, G p.1 p.2))
      = (∑ p ∈ SDiag, F p.1 p.2) +
        ((∑ p ∈ SLt, F p.1 p.2) + (∑ p ∈ GLe, G p.1 p.2)) +
        ((∑ p ∈ SGt, F p.1 p.2) + (∑ p ∈ GGt, G p.1 p.2)) := by abel
    _ = Finsupp.single x c - Finsupp.single (fun j => k₀ * x j * k₀⁻¹) c := by
        rw [hDiag, hLt, hGt, add_zero, add_zero]

noncomputable def innerHomotopy (k₀ : K) (q : ℕ) :
    BarChain K q →ₗ[ℤ] BarChain K (q + 1) :=
  ((normProj K ℤ (q + 1)).comp (rawInnerHomotopy k₀ q)).comp (normIncl K ℤ q)

include hι hexact in
lemma conjBarChain_inner_sub_id_mem_range (k₀ : K) (q : ℕ)
    (z : LinearMap.ker (barDiffOut K q)) :
    z.1 - conjBarChain ι (ι k₀) q z.1 ∈ LinearMap.range (barDiff K q) := by
  have hz : barDiffOut K q z.1 = 0 := z.2
  have hraw : ∀ (v : BarChain K q),
      barDiff K q (innerHomotopy k₀ q v) +
        (match q with
         | 0 => 0
         | m + 1 => innerHomotopy k₀ m (barDiff K m v)) =
      v - conjBarChain ι (ι k₀) q v := by
    intro v
    refine Finsupp.induction_linear v ?_ ?_ ?_
    · cases q <;> simp
    · intro a b ha hb
      cases q with
      | zero => simp only [map_add, add_zero] at ha hb ⊢; rw [ha, hb]; abel
      | succ m =>
        simp only [map_add] at ha hb ⊢
        calc barDiff K (m + 1) (innerHomotopy k₀ (m + 1) a) +
              barDiff K (m + 1) (innerHomotopy k₀ (m + 1) b) +
              (innerHomotopy k₀ m (barDiff K m a) + innerHomotopy k₀ m (barDiff K m b))
            = (barDiff K (m + 1) (innerHomotopy k₀ (m + 1) a) +
                innerHomotopy k₀ m (barDiff K m a)) +
              (barDiff K (m + 1) (innerHomotopy k₀ (m + 1) b) +
                innerHomotopy k₀ m (barDiff K m b)) := by abel
          _ = (a - conjBarChain ι (ι k₀) (m + 1) a) + (b - conjBarChain ι (ι k₀) (m + 1) b) := by
                rw [ha, hb]
          _ = a + b - (conjBarChain ι (ι k₀) (m + 1) a + conjBarChain ι (ι k₀) (m + 1) b) := by
                abel
    · intro x c
      have hconj : conjBarChain ι (ι k₀) q (Finsupp.single x c) =
          normProj K ℤ q (Finsupp.single (fun j => k₀ * x.1 j * k₀⁻¹) c) := by
        simp only [conjBarChain, normProj, Finsupp.lsum_single]
        have hf : (fun j => conjKFun ι (ι k₀) (x.1 j)) = (fun j => k₀ * x.1 j * k₀⁻¹) :=
          funext fun j => conjKFun_inner ι π hι hexact k₀ _
        rw [hf]
      have hnp_x : normProj K ℤ q (Finsupp.single x.1 c) = Finsupp.single x c := by
        simp [normProj, mkBarCoeffLM_of_norm]
      cases q with
      | zero =>
        simp only [innerHomotopy, LinearMap.comp_apply, normIncl, Finsupp.lsum_single,
          Finsupp.lsingle_apply, add_zero]
        have hcomm := congr_arg (fun L => L (rawInnerHomotopy k₀ 0 (Finsupp.single x.1 c)))
          (normProj_comp_rawBarDiff (1 : K →* Module.End ℤ ℤ) 0)
        simp only [LinearMap.comp_apply] at hcomm
        change barDiff K 0 (normProj K ℤ 1 (rawInnerHomotopy k₀ 0 (Finsupp.single x.1 c))) = _
        rw [barDiff, ← hcomm, rawInnerHomotopy_spec_zero, map_sub, hnp_x, hconj]
      | succ m =>
        have h1 : barDiff K (m + 1) (innerHomotopy k₀ (m + 1) (Finsupp.single x c)) =
            normProj K ℤ (m + 1) (rawBarDiff (1 : K →* Module.End ℤ ℤ) (m + 1)
              (rawInnerHomotopy k₀ (m + 1) (Finsupp.single x.1 c))) := by
          simp only [innerHomotopy, LinearMap.comp_apply, normIncl, Finsupp.lsum_single,
            Finsupp.lsingle_apply]
          have hcomm := congr_arg (fun L => L (rawInnerHomotopy k₀ (m + 1) (Finsupp.single x.1 c)))
            (normProj_comp_rawBarDiff (1 : K →* Module.End ℤ ℤ) (m + 1))
          simp only [LinearMap.comp_apply] at hcomm
          rw [barDiff, ← hcomm]
        have h2 : innerHomotopy k₀ m (barDiff K m (Finsupp.single x c)) =
            normProj K ℤ (m + 1) (rawInnerHomotopy k₀ m
              (rawBarDiff (1 : K →* Module.End ℤ ℤ) m (Finsupp.single x.1 c))) := by
          have hkill : ∀ (y : Fin m → K) (d : ℤ), (∃ r, y r = 1) →
              normProj K ℤ (m + 1) (rawInnerHomotopy k₀ m (Finsupp.single y d)) = 0 := by
            rintro y d ⟨r, hr⟩
            rw [rawInnerHomotopy_single, map_sum]
            refine Finset.sum_eq_zero fun s _ => ?_
            rw [map_zsmul]
            by_cases hrs : r.1 < s.1
            · have h1 : innerTuple k₀ y s r.castSucc = 1 := by
                unfold innerTuple; rw [dif_pos (by simp [hrs])]; simp [hr]
              rw [normProj_single_eq_zero _ r.castSucc h1, smul_zero]
            · have h1 : innerTuple k₀ y s r.succ = 1 := by
                unfold innerTuple
                rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
                simp [hr]
              rw [normProj_single_eq_zero _ r.succ h1, smul_zero]
          have hcomp : ((normProj K ℤ (m + 1)).comp (rawInnerHomotopy k₀ m)).comp
              ((normIncl K ℤ m).comp (normProj K ℤ m)) =
              (normProj K ℤ (m + 1)).comp (rawInnerHomotopy k₀ m) := by
            refine Finsupp.lhom_ext' fun y => LinearMap.ext fun d => ?_
            simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
            by_cases hy : ∀ i : Fin m, y i ≠ 1
            · have hnp : normProj K ℤ m (Finsupp.single y d) = Finsupp.single ⟨y, hy⟩ d := by
                simp [normProj, mkBarCoeffLM, hy, Finsupp.lsingle_apply]
              rw [hnp]
              simp [normIncl]
            · push Not at hy
              rcases hy with ⟨r, hr⟩
              rw [normProj_single_eq_zero y r hr, map_zero, map_zero, map_zero]
              exact (hkill y d ⟨r, hr⟩).symm
          have hnp : normProj K ℤ (m + 1) (Finsupp.single x.1 c) = Finsupp.single x c := by
            simp [normProj, mkBarCoeffLM_of_norm]
          have hdiff := congr_arg (fun L => L (Finsupp.single x.1 c))
            (normProj_comp_rawBarDiff (1 : K →* Module.End ℤ ℤ) m)
          simp only [LinearMap.comp_apply, hnp] at hdiff
          calc innerHomotopy k₀ m (barDiff K m (Finsupp.single x c))
              = (((normProj K ℤ (m + 1)).comp (rawInnerHomotopy k₀ m)).comp
                  ((normIncl K ℤ m).comp (normProj K ℤ m)))
                  (rawBarDiff (1 : K →* Module.End ℤ ℤ) m (Finsupp.single x.1 c)) := by
                    simp [innerHomotopy, barDiff, hdiff]
            _ = normProj K ℤ (m + 1) (rawInnerHomotopy k₀ m
                  (rawBarDiff (1 : K →* Module.End ℤ ℤ) m (Finsupp.single x.1 c))) := by
                    rw [hcomp]; rfl
        dsimp only
        rw [h1, h2, ← map_add, rawInnerHomotopy_spec_succ, map_sub, hnp_x, hconj]
  refine ⟨innerHomotopy k₀ q z.1, ?_⟩
  have h := hraw z.1
  cases q with
  | zero => simpa using h
  | succ m =>
    have hzm : barDiff K m z.1 = 0 := hz
    simpa [hzm] using h

/-- The induced linear map on `BarHomology K q` from conjugation by `g : G`. -/
noncomputable def conjHomology (g : G) (q : ℕ) :
    BarHomology K q →ₗ[ℤ] BarHomology K q :=
  Submodule.mapQ
    ((LinearMap.range (barDiff K q)).comap (LinearMap.ker (barDiffOut K q)).subtype)
    ((LinearMap.range (barDiff K q)).comap (LinearMap.ker (barDiffOut K q)).subtype)
    ((conjBarChain ι g q).restrict fun z hz => by
      simp only [LinearMap.mem_ker] at hz ⊢
      have hc := congr_arg (fun L => L z) (conjBarChain_comm_barDiffOut ι π hι hexact g q)
      simp only [LinearMap.comp_apply, hz, map_zero] at hc
      exact hc)
    (by
      intro z hz
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hz ⊢
      rcases hz with ⟨w, hw⟩
      refine ⟨conjBarChain ι g (q + 1) w, ?_⟩
      have hc := congr_arg (fun L => L w) (conjBarChain_comm_barDiff ι π hι hexact g q)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, hw]
      rfl)

include hι hexact in
lemma conjHomology_mk (g : G) (q : ℕ) (z : LinearMap.ker (barDiffOut K q))
    (hz : conjBarChain ι g q z.1 ∈ LinearMap.ker (barDiffOut K q)) :
    conjHomology ι π hι hexact g q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨conjBarChain ι g q z.1, hz⟩ := by
  rfl

include hι hexact in
lemma conjHomology_one (q : ℕ) : conjHomology ι π hι hexact 1 q = LinearMap.id := by
  apply Submodule.linearMap_qext
  ext z
  have hz : conjBarChain ι 1 q z.1 ∈ LinearMap.ker (barDiffOut K q) := by
    rw [conjBarChain_one ι π hι hexact]; exact z.2
  change conjHomology ι π hι hexact 1 q (Submodule.Quotient.mk z) = Submodule.Quotient.mk z
  rw [conjHomology_mk ι π hι hexact 1 q z hz]
  congr 1; ext; simp [conjBarChain_one ι π hι hexact]

include hι hexact in
lemma conjHomology_mul (g₁ g₂ : G) (q : ℕ) :
    conjHomology ι π hι hexact (g₁ * g₂) q =
      (conjHomology ι π hι hexact g₁ q).comp (conjHomology ι π hι hexact g₂ q) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro z
  have hz0 : barDiffOut K q z.1 = 0 := z.2
  have hz2 : conjBarChain ι g₂ q z.1 ∈ LinearMap.ker (barDiffOut K q) := by
    change barDiffOut K q (conjBarChain ι g₂ q z.1) = 0
    have hc := congr_arg (fun L => L z.1) (conjBarChain_comm_barDiffOut ι π hι hexact g₂ q)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hz0, map_zero]
  have hz12 : conjBarChain ι (g₁ * g₂) q z.1 ∈ LinearMap.ker (barDiffOut K q) := by
    change barDiffOut K q (conjBarChain ι (g₁ * g₂) q z.1) = 0
    have hc := congr_arg (fun L => L z.1) (conjBarChain_comm_barDiffOut ι π hι hexact (g₁ * g₂) q)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hz0, map_zero]
  have hz1 : conjBarChain ι g₁ q (conjBarChain ι g₂ q z.1) ∈ LinearMap.ker (barDiffOut K q) := by
    rw [← LinearMap.comp_apply, ← conjBarChain_mul ι π hι hexact]; exact hz12
  let z' : LinearMap.ker (barDiffOut K q) := ⟨z.1, hz0⟩
  change conjHomology ι π hι hexact (g₁ * g₂) q (Submodule.Quotient.mk z') =
    conjHomology ι π hι hexact g₁ q (conjHomology ι π hι hexact g₂ q (Submodule.Quotient.mk z'))
  rw [conjHomology_mk ι π hι hexact (g₁ * g₂) q z' hz12,
    conjHomology_mk ι π hι hexact g₂ q z' hz2,
    conjHomology_mk ι π hι hexact g₁ q ⟨_, hz2⟩ hz1]
  congr 1; ext; simp [z', conjBarChain_mul ι π hι hexact]

include hι hexact in
lemma conjHomology_inner (k₀ : K) (q : ℕ) :
    conjHomology ι π hι hexact (ι k₀) q = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro z
  have hz0 : barDiffOut K q z.1 = 0 := z.2
  have hz : conjBarChain ι (ι k₀) q z.1 ∈ LinearMap.ker (barDiffOut K q) := by
    change barDiffOut K q (conjBarChain ι (ι k₀) q z.1) = 0
    have hc := congr_arg (fun L => L z.1) (conjBarChain_comm_barDiffOut ι π hι hexact (ι k₀) q)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hz0, map_zero]
  let z' : LinearMap.ker (barDiffOut K q) := ⟨z.1, hz0⟩
  change conjHomology ι π hι hexact (ι k₀) q (Submodule.Quotient.mk z') = Submodule.Quotient.mk z'
  rw [conjHomology_mk ι π hι hexact (ι k₀) q z' hz]
  symm
  rw [Submodule.Quotient.eq]
  change z'.1 - conjBarChain ι (ι k₀) q z'.1 ∈ LinearMap.range (barDiff K q)
  exact conjBarChain_inner_sub_id_mem_range ι π hι hexact k₀ q z'

include hι hexact in
lemma conjHomology_eq_of_pi_eq (g₁ g₂ : G) (h : π g₁ = π g₂) (q : ℕ) :
    conjHomology ι π hι hexact g₁ q = conjHomology ι π hι hexact g₂ q := by
  have hmem : g₂⁻¹ * g₁ ∈ ι.range := by
    rw [hexact, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  rcases hmem with ⟨k₀, hk₀⟩
  have hg : g₁ = g₂ * ι k₀ := by rw [hk₀]; group
  rw [hg, conjHomology_mul ι π hι hexact, conjHomology_inner ι π hι hexact, LinearMap.comp_id]

/-- The unique left conjugation action `Q →* Module.End ℤ (BarHomology K q)`. -/
noncomputable def buildQAct (q : ℕ) : Q →* Module.End ℤ (BarHomology K q) where
  toFun u := conjHomology ι π hι hexact (Classical.choose (hπ u)) q
  map_one' := by
    have h1 : π (Classical.choose (hπ 1)) = π 1 := by
      rw [Classical.choose_spec (hπ 1), map_one]
    rw [conjHomology_eq_of_pi_eq ι π hι hexact _ 1 h1 q, conjHomology_one ι π hι hexact]
    rfl
  map_mul' u₁ u₂ := by
    have hm : π (Classical.choose (hπ (u₁ * u₂))) =
        π (Classical.choose (hπ u₁) * Classical.choose (hπ u₂)) := by
      rw [Classical.choose_spec (hπ (u₁ * u₂)), map_mul, Classical.choose_spec (hπ u₁),
        Classical.choose_spec (hπ u₂)]
    rw [conjHomology_eq_of_pi_eq ι π hι hexact _ _ hm q, conjHomology_mul ι π hι hexact]
    rfl

include hι hπ hexact in
lemma buildQAct_isConjugationAction (q : ℕ) :
    IsConjugationAction ι π q (buildQAct ι π hι hπ hexact q) := by
  intro g z hz
  change conjHomology ι π hι hexact (Classical.choose (hπ (π g))) q (Submodule.Quotient.mk z) = _
  rw [conjHomology_eq_of_pi_eq ι π hι hexact _ g (Classical.choose_spec (hπ (π g))) q]
  exact conjHomology_mk ι π hι hexact g q z hz

include hι hπ hexact in
lemma isConjugationAction_unique (q : ℕ) (act' : Q →* Module.End ℤ (BarHomology K q))
    (hact' : IsConjugationAction ι π q act') :
    act' = buildQAct ι π hι hπ hexact q := by
  apply MonoidHom.ext; intro u
  rcases hπ u with ⟨g, rfl⟩
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro z
  have hz0 : barDiffOut K q z.1 = 0 := z.2
  have hz : conjBarChain ι g q z.1 ∈ LinearMap.ker (barDiffOut K q) := by
    change barDiffOut K q (conjBarChain ι g q z.1) = 0
    have hc := congr_arg (fun L => L z.1) (conjBarChain_comm_barDiffOut ι π hι hexact g q)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hz0, map_zero]
  let z' : LinearMap.ker (barDiffOut K q) := ⟨z.1, hz0⟩
  change act' (π g) (Submodule.Quotient.mk z') =
    buildQAct ι π hι hπ hexact q (π g) (Submodule.Quotient.mk z')
  rw [hact' g z' hz, buildQAct_isConjugationAction ι π hι hπ hexact q g z' hz]

end Conjugation

/-! ### Part 3: Abstract Basic Perturbation Lemma (6-line algebraic proof) -/

structure BPLData (A B : ℕ → Type*) [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)] where
  dL : ∀ q, A (q + 1) →ₗ[ℤ] A q
  dR : ∀ q, A (q + 1) →ₗ[ℤ] A q
  dB : ∀ q, B (q + 1) →ₗ[ℤ] B q
  eps : ∀ q, A q →ₗ[ℤ] B q
  iota0 : ∀ q, B q →ₗ[ℤ] A q
  hL : ∀ q, A q →ₗ[ℤ] A (q + 1)
  dR_dR : ∀ q, (dR q).comp (dR (q + 1)) = 0
  dL_dR_add_dR_dL : ∀ q, (dL q).comp (dR (q + 1)) + (dR q).comp (dL (q + 1)) = 0
  eps_dR : ∀ q, (eps q).comp (dR q) = (dB q).comp (eps (q + 1))
  dL_iota0 : ∀ q, (dL q).comp (iota0 (q + 1)) = 0
  eps_iota0 : ∀ q, (eps q).comp (iota0 q) = LinearMap.id
  eps_hL : ∀ q, (eps (q + 1)).comp (hL q) = 0
  homotopy_zero : (dL 0).comp (hL 0) = LinearMap.id - (iota0 0).comp (eps 0)
  homotopy_succ : ∀ q, (dL (q + 1)).comp (hL (q + 1)) + (hL q).comp (dL q) =
      LinearMap.id - (iota0 (q + 1)).comp (eps (q + 1))
  nilp : ∀ q, ((hL q).comp (dR q)) ^ (q + 2) = 0

namespace BPLData

variable {A B : ℕ → Type*} [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
variable (D : BPLData A B)

def d (q : ℕ) : A (q + 1) →ₗ[ℤ] A q := D.dL q + D.dR q

def T : (q : ℕ) → Module.End ℤ (A q)
  | 0 => 0
  | q + 1 => (D.hL q).comp (D.dR q)

lemma T_pow_zero : ∀ q : ℕ, (D.T q) ^ (q + 1) = 0
  | 0 => by simp [T]
  | q + 1 => D.nilp q

noncomputable def P (q : ℕ) : Module.End ℤ (A q) :=
  ∑ k ∈ Finset.range (q + 1), ((-1 : ℤ) ^ k) • (D.T q) ^ k

lemma one_add_T_mul_P (q : ℕ) : (1 + D.T q) * D.P q = 1 := by
  unfold P
  rw [add_mul, one_mul, Finset.mul_sum]
  have h1 : (∑ k ∈ Finset.range (q + 1), D.T q * ((-1 : ℤ) ^ k) • (D.T q) ^ k) =
      ∑ k ∈ Finset.range (q + 1), ((-1 : ℤ) ^ k) • (D.T q) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, ← pow_succ']
  rw [h1]
  have hgen : ∀ (n : ℕ) (X : Module.End ℤ (A q)),
      (∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k) • X ^ k) +
      (∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k) • X ^ (k + 1)) =
      1 + ((-1 : ℤ) ^ n) • X ^ (n + 1) := by
    intro n X
    induction n with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ (n := r + 1), Finset.sum_range_succ (n := r + 1)]
      have hmid : ((-1 : ℤ) ^ r) • X ^ (r + 1) +
          ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 1) = 0 := by
        rw [← add_smul]; simp [pow_succ]
      calc (∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k) • X ^ k) +
            ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 1) +
            ((∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k) • X ^ (k + 1)) +
              ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 2))
          = ((∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k) • X ^ k) +
              (∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ k) • X ^ (k + 1))) +
            ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 1) +
            ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 2) := by abel
        _ = 1 + (((-1 : ℤ) ^ r) • X ^ (r + 1) +
              ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 1)) +
            ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 2) := by rw [ihr]; abel
        _ = 1 + ((-1 : ℤ) ^ (r + 1)) • X ^ (r + 2) := by rw [hmid, add_zero]
  rw [hgen q (D.T q), D.T_pow_zero q, smul_zero, add_zero]

lemma P_mul_one_add_T (q : ℕ) : D.P q * (1 + D.T q) = 1 := by
  have hcomm : D.P q * (1 + D.T q) = (1 + D.T q) * D.P q := by
    unfold P
    rw [mul_add, add_mul, mul_one, one_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  rw [hcomm, D.one_add_T_mul_P]

noncomputable def eta (q : ℕ) : B q →ₗ[ℤ] A q := (D.P q).comp (D.iota0 q)

noncomputable def H (q : ℕ) : A q →ₗ[ℤ] A (q + 1) := (D.P (q + 1)).comp (D.hL q)

lemma eps_comp_T (q : ℕ) : (D.eps q).comp (D.T q) = 0 := by
  cases q with
  | zero => simp [T]
  | succ q =>
    change (D.eps (q + 1)).comp ((D.hL q).comp (D.dR q)) = 0
    rw [← LinearMap.comp_assoc, D.eps_hL, LinearMap.zero_comp]

lemma eps_comp_P (q : ℕ) : (D.eps q).comp (D.P q) = D.eps q := by
  apply LinearMap.ext; intro x
  unfold P
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [LinearMap.smul_apply, map_zsmul]
    have h0 : D.eps q ((D.T q ^ (m + 1)) x) = 0 := by
      rw [pow_succ', Module.End.mul_apply]
      have := congr_arg (fun L => L ((D.T q ^ m) x)) (D.eps_comp_T q)
      simpa [LinearMap.comp_apply] using this
    rw [h0, smul_zero]
  · intro h; simp at h

lemma T_comp_dR (q : ℕ) : (D.T (q + 1)).comp (D.dR (q + 1)) = 0 := by
  change ((D.hL q).comp (D.dR q)).comp (D.dR (q + 1)) = 0
  rw [LinearMap.comp_assoc, D.dR_dR, LinearMap.comp_zero]

lemma P_comp_dR (q : ℕ) : (D.P q).comp (D.dR q) = D.dR q := by
  cases q with
  | zero => simp [P, T]; rfl
  | succ q =>
    apply LinearMap.ext; intro x
    unfold P
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [LinearMap.smul_apply]
      have h0 : (D.T (q + 1) ^ (m + 1)) (D.dR (q + 1) x) = 0 := by
        rw [pow_succ, Module.End.mul_apply]
        have := congr_arg (fun L => L x) (D.T_comp_dR q)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
        rw [this, map_zero]
      rw [h0, smul_zero]
    · intro h; simp at h

lemma eps_comp_eta (q : ℕ) : (D.eps q).comp (D.eta q) = LinearMap.id := by
  unfold eta
  rw [← LinearMap.comp_assoc, D.eps_comp_P, D.eps_iota0]

lemma dL_comp_T (q : ℕ) :
    (D.dL q).comp (D.T (q + 1)) =
      D.dR q - (D.iota0 q).comp ((D.dB q).comp (D.eps (q + 1))) + (D.T q).comp (D.dL q) := by
  cases q with
  | zero =>
    change (D.dL 0).comp ((D.hL 0).comp (D.dR 0)) = _
    rw [← LinearMap.comp_assoc, D.homotopy_zero, LinearMap.sub_comp, LinearMap.id_comp,
      LinearMap.comp_assoc, D.eps_dR]
    simp [T]
  | succ q =>
    change (D.dL (q + 1)).comp ((D.hL (q + 1)).comp (D.dR (q + 1))) = _
    have hsub : (D.dL (q + 1)).comp (D.hL (q + 1)) =
        LinearMap.id - (D.iota0 (q + 1)).comp (D.eps (q + 1)) - (D.hL q).comp (D.dL q) :=
      eq_sub_of_add_eq (D.homotopy_succ q)
    rw [← LinearMap.comp_assoc, hsub, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.id_comp]
    have h1 : ((D.iota0 (q + 1)).comp (D.eps (q + 1))).comp (D.dR (q + 1)) =
        (D.iota0 (q + 1)).comp ((D.dB (q + 1)).comp (D.eps (q + 2))) := by
      rw [LinearMap.comp_assoc, D.eps_dR]
    have hanti : (D.dL q).comp (D.dR (q + 1)) = - ((D.dR q).comp (D.dL (q + 1))) :=
      eq_neg_of_add_eq_zero_left (D.dL_dR_add_dR_dL q)
    have h2 : ((D.hL q).comp (D.dL q)).comp (D.dR (q + 1)) =
        - ((D.T (q + 1)).comp (D.dL (q + 1))) := by
      rw [LinearMap.comp_assoc, hanti, LinearMap.comp_neg]; rfl
    rw [h1, h2, sub_neg_eq_add]

lemma d_comp_P (q : ℕ) :
    (D.d q).comp (D.P (q + 1)) =
      (D.P q).comp (D.dL q) + (D.eta q).comp ((D.dB q).comp (D.eps (q + 1))) := by
  have h1 : (D.dL q).comp (1 + D.T (q + 1)) - (1 + D.T q).comp (D.dL q) =
      D.dR q - (D.iota0 q).comp ((D.dB q).comp (D.eps (q + 1))) := by
    rw [LinearMap.comp_add, LinearMap.add_comp, D.dL_comp_T]
    change D.dL q + (D.dR q - (D.iota0 q).comp ((D.dB q).comp (D.eps (q + 1))) +
        (D.T q).comp (D.dL q)) - (D.dL q + (D.T q).comp (D.dL q)) = _
    abel
  have h2 := congr_arg (fun L => ((D.P q).comp L).comp (D.P (q + 1))) h1
  have hL : ((D.P q).comp ((D.dL q).comp (1 + D.T (q + 1)) - (1 + D.T q).comp (D.dL q))).comp
      (D.P (q + 1)) = (D.P q).comp (D.dL q) - (D.dL q).comp (D.P (q + 1)) := by
    rw [LinearMap.comp_sub, LinearMap.sub_comp]
    have ha : ((D.P q).comp ((D.dL q).comp (1 + D.T (q + 1)))).comp (D.P (q + 1)) =
        (D.P q).comp (D.dL q) := by
      calc ((D.P q).comp ((D.dL q).comp (1 + D.T (q + 1)))).comp (D.P (q + 1))
          = (D.P q).comp ((D.dL q).comp ((1 + D.T (q + 1)) * D.P (q + 1))) := rfl
        _ = (D.P q).comp (D.dL q) := by rw [D.one_add_T_mul_P]; rfl
    have hb : ((D.P q).comp ((1 + D.T q).comp (D.dL q))).comp (D.P (q + 1)) =
        (D.dL q).comp (D.P (q + 1)) := by
      calc ((D.P q).comp ((1 + D.T q).comp (D.dL q))).comp (D.P (q + 1))
          = ((D.P q * (1 + D.T q)).comp (D.dL q)).comp (D.P (q + 1)) := rfl
        _ = (D.dL q).comp (D.P (q + 1)) := by rw [D.P_mul_one_add_T]; rfl
    rw [ha, hb]
  have hR : ((D.P q).comp (D.dR q - (D.iota0 q).comp ((D.dB q).comp (D.eps (q + 1))))).comp
      (D.P (q + 1)) =
      (D.dR q).comp (D.P (q + 1)) - (D.eta q).comp ((D.dB q).comp (D.eps (q + 1))) := by
    rw [LinearMap.comp_sub, LinearMap.sub_comp, D.P_comp_dR]
    congr 1
    calc ((D.P q).comp ((D.iota0 q).comp ((D.dB q).comp (D.eps (q + 1))))).comp (D.P (q + 1))
        = (D.eta q).comp ((D.dB q).comp ((D.eps (q + 1)).comp (D.P (q + 1)))) := rfl
      _ = (D.eta q).comp ((D.dB q).comp (D.eps (q + 1))) := by rw [D.eps_comp_P]
  rw [hL, hR] at h2
  unfold d
  rw [LinearMap.add_comp]
  have hmove : (D.P q).comp (D.dL q) + (D.eta q).comp ((D.dB q).comp (D.eps (q + 1))) =
      (D.dR q).comp (D.P (q + 1)) + (D.dL q).comp (D.P (q + 1)) := by
    calc (D.P q).comp (D.dL q) + (D.eta q).comp ((D.dB q).comp (D.eps (q + 1)))
        = ((D.P q).comp (D.dL q) - (D.dL q).comp (D.P (q + 1))) +
            (D.dL q).comp (D.P (q + 1)) + (D.eta q).comp ((D.dB q).comp (D.eps (q + 1))) := by
              abel
      _ = ((D.dR q).comp (D.P (q + 1)) - (D.eta q).comp ((D.dB q).comp (D.eps (q + 1)))) +
            (D.dL q).comp (D.P (q + 1)) + (D.eta q).comp ((D.dB q).comp (D.eps (q + 1))) := by
              rw [h2]
      _ = (D.dR q).comp (D.P (q + 1)) + (D.dL q).comp (D.P (q + 1)) := by abel
  exact (add_comm _ _).trans hmove.symm

theorem d_comp_eta (q : ℕ) : (D.d q).comp (D.eta (q + 1)) = (D.eta q).comp (D.dB q) := by
  unfold eta
  rw [← LinearMap.comp_assoc, D.d_comp_P, LinearMap.add_comp]
  have h1 : ((D.P q).comp (D.dL q)).comp (D.iota0 (q + 1)) = 0 := by
    rw [LinearMap.comp_assoc, D.dL_iota0, LinearMap.comp_zero]
  have h2 : ((D.eta q).comp ((D.dB q).comp (D.eps (q + 1)))).comp (D.iota0 (q + 1)) =
      (D.eta q).comp (D.dB q) := by
    calc ((D.eta q).comp ((D.dB q).comp (D.eps (q + 1)))).comp (D.iota0 (q + 1))
        = (D.eta q).comp ((D.dB q).comp ((D.eps (q + 1)).comp (D.iota0 (q + 1)))) := rfl
      _ = (D.eta q).comp (D.dB q) := by rw [D.eps_iota0, LinearMap.comp_id]
  rw [h1, zero_add, h2]
  rfl

theorem d_comp_H_zero : (D.d 0).comp (D.H 0) = LinearMap.id - (D.eta 0).comp (D.eps 0) := by
  unfold H
  rw [← LinearMap.comp_assoc, D.d_comp_P, LinearMap.add_comp]
  have h2 : ((D.eta 0).comp ((D.dB 0).comp (D.eps 1))).comp (D.hL 0) = 0 := by
    calc ((D.eta 0).comp ((D.dB 0).comp (D.eps 1))).comp (D.hL 0)
        = (D.eta 0).comp ((D.dB 0).comp ((D.eps 1).comp (D.hL 0))) := rfl
      _ = 0 := by rw [D.eps_hL, LinearMap.comp_zero, LinearMap.comp_zero]
  have hP0 : D.P 0 = 1 := by simp [P, T]
  rw [h2, add_zero, LinearMap.comp_assoc, D.homotopy_zero, LinearMap.comp_sub, LinearMap.comp_id,
    ← LinearMap.comp_assoc, show (D.P 0).comp (D.iota0 0) = D.eta 0 from rfl, hP0]
  rfl

theorem d_comp_H_add_H_comp_d (q : ℕ) :
    (D.d (q + 1)).comp (D.H (q + 1)) + (D.H q).comp (D.d q) =
      LinearMap.id - (D.eta (q + 1)).comp (D.eps (q + 1)) := by
  have h1 : (D.d (q + 1)).comp (D.H (q + 1)) =
      D.P (q + 1) - (D.eta (q + 1)).comp (D.eps (q + 1)) - (D.H q).comp (D.dL q) := by
    unfold H
    rw [← LinearMap.comp_assoc, D.d_comp_P, LinearMap.add_comp]
    have h0 : ((D.eta (q + 1)).comp ((D.dB (q + 1)).comp (D.eps (q + 2)))).comp (D.hL (q + 1)) =
        0 := by
      calc ((D.eta (q + 1)).comp ((D.dB (q + 1)).comp (D.eps (q + 2)))).comp (D.hL (q + 1))
          = (D.eta (q + 1)).comp ((D.dB (q + 1)).comp ((D.eps (q + 2)).comp (D.hL (q + 1)))) := rfl
        _ = 0 := by rw [D.eps_hL, LinearMap.comp_zero, LinearMap.comp_zero]
    rw [h0, add_zero, LinearMap.comp_assoc]
    have hsub : (D.dL (q + 1)).comp (D.hL (q + 1)) =
        LinearMap.id - (D.iota0 (q + 1)).comp (D.eps (q + 1)) - (D.hL q).comp (D.dL q) :=
      eq_sub_of_add_eq (D.homotopy_succ q)
    rw [hsub, LinearMap.comp_sub, LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc]
    rfl
  have h2 : (D.H q).comp (D.dR q) = LinearMap.id - D.P (q + 1) := by
    have hPT : D.P (q + 1) + D.P (q + 1) * D.T (q + 1) = 1 := by
      simpa [mul_add, mul_one] using D.P_mul_one_add_T (q + 1)
    have hPT' : (D.H q).comp (D.dR q) = D.P (q + 1) * D.T (q + 1) := rfl
    rw [hPT']
    exact eq_sub_of_add_eq' hPT
  calc (D.d (q + 1)).comp (D.H (q + 1)) + (D.H q).comp (D.d q)
      = (D.P (q + 1) - (D.eta (q + 1)).comp (D.eps (q + 1)) - (D.H q).comp (D.dL q)) +
        ((D.H q).comp (D.dL q) + (LinearMap.id - D.P (q + 1))) := by
          rw [h1, d, LinearMap.comp_add, h2]
    _ = LinearMap.id - (D.eta (q + 1)).comp (D.eps (q + 1)) := by abel

end BPLData

/-! ### Part 4: `E0Chain`, `PeelStep` via BPL, `epsTot` / `etaTot` / `HTot`, and `d¹` Formula -/

section SpectralE0

variable {K G Q : Type u} [Group K] [Group G] [Group Q]
variable (ι : K →* G) (π : G →* Q)
variable (hι : Function.Injective ι) (hπ : Function.Surjective π) (hexact : ι.range = π.ker)

/-- Set-theoretic section `sec : Q → G` of `π` with `sec 1 = 1` and `π (sec u) = u`. -/
noncomputable def mkSec (u : Q) : G :=
  if u = 1 then 1 else Classical.choose (hπ u)

lemma mkSec_one : mkSec π hπ 1 = 1 := by simp [mkSec]

lemma pi_mkSec (u : Q) : π (mkSec π hπ u) = u := by
  unfold mkSec
  split_ifs with h
  · rw [h, map_one]
  · exact Classical.choose_spec (hπ u)

include hexact in
lemma mkSec_not_mem_range {u : Q} (hu : u ≠ 1) : mkSec π hπ u ∉ ι.range := by
  rw [hexact, MonoidHom.mem_ker, pi_mkSec]
  exact hu

lemma mkSec_ne_one {u : Q} (hu : u ≠ 1) : mkSec π hπ u ≠ 1 := by
  intro h
  have := pi_mkSec π hπ u
  rw [h, map_one] at this
  exact hu this.symm

/-- The `K`-factor `projK g` such that `g = ι (projK g) * sec (π g)`. -/
noncomputable def projK (g : G) : K :=
  Function.invFun ι (g * (mkSec π hπ (π g))⁻¹)

include hι hexact in
lemma ι_projK_mul_mkSec (g : G) : ι (projK ι π hπ g) * mkSec π hπ (π g) = g := by
  have hmem : g * (mkSec π hπ (π g))⁻¹ ∈ ι.range := by
    rw [hexact, MonoidHom.mem_ker, map_mul, map_inv, pi_mkSec, mul_inv_cancel]
  rcases hmem with ⟨k, hk⟩
  unfold projK
  rw [← hk, Function.leftInverse_invFun hι k, hk, inv_mul_cancel_right]

include hι hexact in
lemma projK_mkSec (u : Q) : projK ι π hπ (mkSec π hπ u) = 1 := by
  apply hι
  have h := ι_projK_mul_mkSec ι π hι hπ hexact (mkSec π hπ u)
  rw [pi_mkSec] at h
  have h2 : ι (projK ι π hπ (mkSec π hπ u)) = 1 := by
    have := congr_arg (· * (mkSec π hπ u)⁻¹) h
    simpa [mul_assoc] using this
  rw [h2, map_one]

include hι hexact in
lemma projK_mul_left_K (k : K) (g : G) : projK ι π hπ (ι k * g) = k * projK ι π hπ g := by
  have hk : π (ι k) = 1 := by
    rw [← MonoidHom.mem_ker, ← hexact]; exact ⟨k, rfl⟩
  apply hι
  have h1 := ι_projK_mul_mkSec ι π hι hπ hexact (ι k * g)
  have h2 := ι_projK_mul_mkSec ι π hι hπ hexact g
  rw [map_mul, hk, one_mul] at h1
  have h3 : ι (projK ι π hπ (ι k * g)) * mkSec π hπ (π g) =
      ι (k * projK ι π hπ g) * mkSec π hπ (π g) := by
    rw [h1, map_mul, mul_assoc, h2]
  exact mul_right_cancel h3

include hι hexact in
lemma projK_mul_right_K (g : G) (k : K) :
    projK ι π hπ (g * ι k) = projK ι π hπ g * conjKFun ι (mkSec π hπ (π g)) k := by
  have hk : π (ι k) = 1 := by
    rw [← MonoidHom.mem_ker, ← hexact]; exact ⟨k, rfl⟩
  apply hι
  have h1 := ι_projK_mul_mkSec ι π hι hπ hexact (g * ι k)
  have h2 := ι_projK_mul_mkSec ι π hι hπ hexact g
  rw [map_mul, hk, mul_one] at h1
  have h3 : ι (projK ι π hπ (g * ι k)) * mkSec π hπ (π g) =
      ι (projK ι π hπ g * conjKFun ι (mkSec π hπ (π g)) k) * mkSec π hπ (π g) := by
    rw [h1, map_mul, ι_conjKFun ι π hι hexact]
    calc g * ι k = (ι (projK ι π hπ g) * mkSec π hπ (π g)) * ι k := by rw [h2]
      _ = ι (projK ι π hπ g) * (mkSec π hπ (π g) * ι k * (mkSec π hπ (π g))⁻¹) *
            mkSec π hπ (π g) := by group
  exact mul_right_cancel h3

include hι hexact in
lemma projK_eq_one_iff (g : G) : projK ι π hπ g = 1 ↔ g = mkSec π hπ (π g) := by
  constructor
  · intro h
    have h1 := ι_projK_mul_mkSec ι π hι hπ hexact g
    rw [h, map_one, one_mul] at h1
    exact h1.symm
  · intro h
    rw [h, projK_mkSec ι π hι hπ hexact]

/-! #### `E0Tuple`, `E0Chain`, and `d0` -/

abbrev E0Tuple (p q : ℕ) : Type u :=
  { x : NormTuple G (p + q) // countOutK ι x.1 = p }

abbrev E0Chain (p q : ℕ) : Type u :=
  E0Tuple ι p q →₀ ℤ

noncomputable def mkE0LM (p q : ℕ) (y : Fin (p + q) → G) : ℤ →ₗ[ℤ] E0Chain ι p q :=
  if h : (∀ i : Fin (p + q), y i ≠ 1) ∧ countOutK ι y = p then
    Finsupp.lsingle ⟨⟨y, h.1⟩, h.2⟩
  else 0

lemma mkE0LM_of_mem {p q : ℕ} (x : E0Tuple ι p q) (c : ℤ) :
    mkE0LM ι p q x.1.1 c = Finsupp.single x c := by
  unfold mkE0LM
  rw [dif_pos ⟨x.1.2, x.2⟩, Finsupp.lsingle_apply]

lemma mkE0LM_eq_zero_of_has_one {p q : ℕ} (y : Fin (p + q) → G) (r : Fin (p + q)) (hr : y r = 1) :
    mkE0LM ι p q y = 0 := by
  unfold mkE0LM
  rw [dif_neg (fun h => h.1 r hr)]

lemma mkE0LM_eq_zero_of_count_ne {p q : ℕ} (y : Fin (p + q) → G) (hne : countOutK ι y ≠ p) :
    mkE0LM ι p q y = 0 := by
  unfold mkE0LM
  rw [dif_neg (fun h => hne h.2)]

noncomputable def projE0 (p q : ℕ) : BarChain G (p + q) →ₗ[ℤ] E0Chain ι p q :=
  Finsupp.lsum ℤ fun x =>
    if h : countOutK ι x.1 = p then Finsupp.lsingle ⟨x, h⟩ else 0

noncomputable def inclE0 (p q : ℕ) : E0Chain ι p q →ₗ[ℤ] BarChain G (p + q) :=
  Finsupp.lsum ℤ fun x => Finsupp.lsingle x.1

lemma projE0_comp_inclE0 (p q : ℕ) : (projE0 ι p q).comp (inclE0 ι p q) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp [projE0, inclE0, x.2]

lemma projE0_mkBarCoeffLM (p q : ℕ) (y : Fin (p + q) → G) (c : ℤ) :
    projE0 ι p q (mkBarCoeffLM y c) = mkE0LM ι p q y c := by
  unfold mkBarCoeffLM mkE0LM
  by_cases h1 : ∀ i : Fin (p + q), y i ≠ 1
  · rw [dif_pos h1, Finsupp.lsingle_apply]
    simp only [projE0, Finsupp.lsum_single]
    by_cases h2 : countOutK ι y = p
    · rw [dif_pos h2, dif_pos ⟨h1, h2⟩]
    · rw [dif_neg h2, dif_neg (fun h => h2 h.2)]
  · rw [dif_neg h1, dif_neg (fun h => h1 h.1), LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

lemma inclE0_mem_filtSub (p q : ℕ) (v : E0Chain ι p q) :
    inclE0 ι p q v ∈ filtSub ι (p : ℤ) (p + q) := by
  refine Finsupp.induction_linear v (Submodule.zero_mem _)
    (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun x c => ?_)
  rw [mem_filtSub_iff]
  intro y hy
  simp only [inclE0, Finsupp.lsum_single, Finsupp.lsingle_apply] at hy
  have hyx : y = x.1 := by simpa using Finsupp.support_single_subset hy
  subst hyx
  omega

lemma projE0_eq_zero_of_mem_filtSub_pred (p q : ℕ) {v : BarChain G (p + q)}
    (hv : v ∈ filtSub ι ((p : ℤ) - 1) (p + q)) :
    projE0 ι p q v = 0 := by
  rw [mem_filtSub_iff] at hv
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hlt := hv x hx
  have hne : countOutK ι x.1 ≠ p := by omega
  simp [projE0, hne]

lemma sub_inclE0_projE0_mem_filtSub_pred (p q : ℕ) {v : BarChain G (p + q)}
    (hv : v ∈ filtSub ι (p : ℤ) (p + q)) :
    v - inclE0 ι p q (projE0 ι p q v) ∈ filtSub ι ((p : ℤ) - 1) (p + q) := by
  rw [mem_filtSub_iff] at hv ⊢
  intro x hx
  have hval : (v - inclE0 ι p q (projE0 ι p q v)) x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hcoeff : (inclE0 ι p q (projE0 ι p q v)) x =
      if countOutK ι x.1 = p then v x else 0 := by
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    by_cases hp : countOutK ι x.1 = p
    · rw [if_pos hp]
      by_cases hmem : x ∈ v.support
      · rw [Finset.sum_eq_single x]
        · simp [projE0, inclE0, hp]
        · intro y _ hyx
          simp only [projE0, Finsupp.lsum_single]
          split_ifs with hyp
          · simp [inclE0, hyx]
          · simp
        · intro h; exact (h hmem).elim
      · rw [Finsupp.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := fun h => hmem (h ▸ hy)
        simp only [projE0, Finsupp.lsum_single]
        split_ifs with hyp
        · simp [inclE0, hyx]
        · simp
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [projE0, Finsupp.lsum_single]
      split_ifs with hyp
      · have hyx : y ≠ x := fun h => hp (h ▸ hyp)
        simp [inclE0, hyx]
      · simp
  simp only [Finsupp.coe_sub, Pi.sub_apply, hcoeff] at hval
  by_cases hp : countOutK ι x.1 = p
  · rw [if_pos hp, sub_self] at hval; exact (hval rfl).elim
  · rw [if_neg hp, sub_zero] at hval
    have hle := hv x (Finsupp.mem_support_iff.mpr hval)
    omega

noncomputable def d0 (p q : ℕ) : E0Chain ι p (q + 1) →ₗ[ℤ] E0Chain ι p q :=
  ((projE0 ι p q).comp (barDiff G (p + q))).comp (inclE0 ι p (q + 1))

lemma d0_single (p q : ℕ) (x : E0Tuple ι p (q + 1)) (c : ℤ) :
    d0 ι p q (Finsupp.single x c) =
      ∑ k : Fin (p + q + 2), ((-1 : ℤ) ^ k.1) • mkE0LM ι p q (barFaceAll x.1.1 k) c := by
  simp only [d0, LinearMap.comp_apply, inclE0, Finsupp.lsum_single, Finsupp.lsingle_apply]
  rw [barDiff, barDiffCoeff_eq_sum_barFaceAll, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hact : barActAll (1 : G →* Module.End ℤ ℤ) x.1.1 k c = c := by
    unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
  rw [hact, map_zsmul, projE0_mkBarCoeffLM]

lemma d0_comp_d0 (p q : ℕ) : (d0 ι p q).comp (d0 ι p (q + 1)) = 0 := by
  apply LinearMap.ext; intro v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hv : inclE0 ι p (q + 2) v ∈ filtSub ι (p : ℤ) (p + (q + 2)) :=
    inclE0_mem_filtSub ι p (q + 2) v
  have hdv : barDiff G (p + (q + 1)) (inclE0 ι p (q + 2) v) ∈ filtSub ι (p : ℤ) (p + (q + 1)) :=
    filtSub_diff_le ι (p : ℤ) (p + (q + 1)) ⟨_, hv, rfl⟩
  have hsub := sub_inclE0_projE0_mem_filtSub_pred ι p (q + 1) hdv
  have hdiff_sub : barDiff G (p + q)
      (barDiff G (p + (q + 1)) (inclE0 ι p (q + 2) v) -
        inclE0 ι p (q + 1) (d0 ι p (q + 1) v)) ∈ filtSub ι ((p : ℤ) - 1) (p + q) :=
    filtSub_diff_le ι ((p : ℤ) - 1) (p + q) ⟨_, hsub, rfl⟩
  have hdd : barDiff G (p + q) (barDiff G (p + (q + 1)) (inclE0 ι p (q + 2) v)) = 0 := by
    have := congr_arg (fun L => L (inclE0 ι p (q + 2) v))
      (barDiffCoeff_comp_barDiffCoeff (1 : G →* Module.End ℤ ℤ) (p + q))
    exact this
  rw [map_sub, hdd, zero_sub] at hdiff_sub
  have hpos : barDiff G (p + q) (inclE0 ι p (q + 1) (d0 ι p (q + 1) v)) ∈
      filtSub ι ((p : ℤ) - 1) (p + q) := by
    simpa using Submodule.neg_mem _ hdiff_sub
  exact projE0_eq_zero_of_mem_filtSub_pred ι p q hpos

/-! #### `consTuple`, `tailTuple`, `firstOut`, and `PeelStep` BPL data -/

def consTuple {p q : ℕ} (g : G) (y : Fin (p + q) → G) : Fin ((p + 1) + q) → G :=
  fun i => if _h : i.1 = 0 then g else y ⟨i.1 - 1, by omega⟩

def tailTuple {p q : ℕ} (x : Fin ((p + 1) + q) → G) : Fin (p + q) → G :=
  fun i => x ⟨i.1 + 1, by omega⟩

omit [Group G] in
lemma tailTuple_consTuple {p q : ℕ} (g : G) (y : Fin (p + q) → G) :
    tailTuple (consTuple g y) = y := by
  funext i; simp [tailTuple, consTuple]

omit [Group G] in
lemma consTuple_zero {p q : ℕ} (g : G) (y : Fin (p + q) → G) :
    consTuple g y ⟨0, by omega⟩ = g := by
  simp [consTuple]

omit [Group G] in
lemma consTuple_head_tail {p q : ℕ} (x : Fin ((p + 1) + q) → G) :
    consTuple (x ⟨0, by omega⟩) (tailTuple x) = x := by
  funext i
  unfold consTuple tailTuple
  by_cases h : i.1 = 0
  · rw [dif_pos h]; congr 1; ext; exact h.symm
  · rw [dif_neg h]; congr 1; ext; simp; omega

lemma countOutK_consTuple {p q : ℕ} (g : G) (y : Fin (p + q) → G) :
    countOutK ι (consTuple g y) = (if g ∉ ι.range then 1 else 0) + countOutK ι y := by
  unfold countOutK
  let s : Finset (Fin ((p + 1) + q)) :=
    Finset.univ.filter fun j => consTuple g y j ∉ ι.range
  let z0 : Fin ((p + 1) + q) := ⟨0, by omega⟩
  have hsplit : s.card = (if z0 ∈ s then 1 else 0) + (s.erase z0).card := by
    by_cases hz : z0 ∈ s
    · rw [if_pos hz]
      exact (Finset.card_erase_add_one hz).symm.trans (add_comm _ _)
    · rw [if_neg hz, zero_add, Finset.erase_eq_of_notMem hz]
  have hz0 : (z0 ∈ s) ↔ g ∉ ι.range := by
    simp [s, z0, consTuple]
  have herase : (s.erase z0).card =
      (Finset.univ.filter fun j : Fin (p + q) => y j ∉ ι.range).card := by
    refine Finset.card_bij (fun j hj => ⟨j.1 - 1, by
        have hne : j ≠ z0 := (Finset.mem_erase.mp hj).1
        have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro j hj
      have hjne : j ≠ z0 := (Finset.mem_erase.mp hj).1
      have hj0 : j.1 ≠ 0 := fun h => hjne (Fin.ext h)
      have hjs := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [consTuple, hj0] using hjs
    · intro a ha b hb hab
      have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hval := congr_arg Fin.val hab
      dsimp only at hval
      ext; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 + 1, by omega⟩, ?_, by ext; simp⟩
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h; have := congr_arg Fin.val h; simp [z0] at this
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold consTuple
        rw [dif_neg (by simp)]
        exact hj
  rw [show (Finset.univ.filter fun j : Fin ((p + 1) + q) => consTuple g y j ∉ ι.range) = s from rfl,
    hsplit, herase]
  simp only [hz0]

/-- First index `j` where `x.1.1 j ∉ ι.range` for `x : E0Tuple ι (p + 1) q`. -/
noncomputable def firstOut {p q : ℕ} (x : E0Tuple ι (p + 1) q) : Fin ((p + 1) + q) :=
  (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j ∉ ι.range).min'
    (Finset.card_pos.mp (by change 0 < countOutK ι x.1.1; rw [x.2]; omega))

lemma firstOut_not_mem {p q : ℕ} (x : E0Tuple ι (p + 1) q) :
    x.1.1 (firstOut ι x) ∉ ι.range := by
  have h := Finset.min'_mem
    (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j ∉ ι.range)
    (Finset.card_pos.mp (by change 0 < countOutK ι x.1.1; rw [x.2]; omega))
  exact (Finset.mem_filter.mp h).2

lemma mem_range_of_lt_firstOut {p q : ℕ} (x : E0Tuple ι (p + 1) q)
    {j : Fin ((p + 1) + q)} (hj : j.1 < (firstOut ι x).1) :
    x.1.1 j ∈ ι.range := by
  by_contra hnot
  have hmem : j ∈ Finset.univ.filter (fun t : Fin ((p + 1) + q) => x.1.1 t ∉ ι.range) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
  have hle := Finset.min'_le _ j hmem
  have : (firstOut ι x).1 ≤ j.1 := hle
  omega

lemma firstOut_eq_of_prefix {p q : ℕ} (x : E0Tuple ι (p + 1) q) (a : Fin ((p + 1) + q))
    (hpre : ∀ j : Fin ((p + 1) + q), j.1 < a.1 → x.1.1 j ∈ ι.range)
    (ha : x.1.1 a ∉ ι.range) :
    firstOut ι x = a := by
  apply le_antisymm
  · exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  · by_contra hlt
    have hlt' : (firstOut ι x).1 < a.1 := not_le.mp hlt
    exact firstOut_not_mem ι x (hpre (firstOut ι x) hlt')

lemma firstOut_le_q {p q : ℕ} (x : E0Tuple ι (p + 1) q) : (firstOut ι x).1 ≤ q := by
  let S := Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j ∉ ι.range
  let T := Finset.univ.filter fun j : Fin ((p + 1) + q) => (firstOut ι x).1 ≤ j.1
  have hsub : S ⊆ T := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.min'_le S j hj⟩
  have hcardS : S.card = p + 1 := x.2
  have hcardT : T.card ≤ ((p + 1) + q) - (firstOut ι x).1 := by
    have hinj : T.card ≤ (Finset.range (((p + 1) + q) - (firstOut ι x).1)).card := by
      refine Finset.card_le_card_of_injOn
        (fun j : Fin ((p + 1) + q) => j.1 - (firstOut ι x).1) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hj ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        dsimp only at hab
        ext; omega
    simpa using hinj
  have := (Finset.card_le_card hsub).trans hcardT
  omega

/-- Left differential `dL` on `E0Chain ι (p + 1)` (faces `k ≤ firstOut x`). -/
noncomputable def dLStep (p q : ℕ) : E0Chain ι (p + 1) (q + 1) →ₗ[ℤ] E0Chain ι (p + 1) q :=
  Finsupp.lsum ℤ fun x =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin ((p + 1) + q + 2) => k.1 ≤ (firstOut ι x).1),
      ((-1 : ℤ) ^ k.1) • mkE0LM ι (p + 1) q (barFaceAll x.1.1 k)

/-- Right differential `dR` on `E0Chain ι (p + 1)` (faces `k > firstOut x`). -/
noncomputable def dRStep (p q : ℕ) : E0Chain ι (p + 1) (q + 1) →ₗ[ℤ] E0Chain ι (p + 1) q :=
  Finsupp.lsum ℤ fun x =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin ((p + 1) + q + 2) => ¬ k.1 ≤ (firstOut ι x).1),
      ((-1 : ℤ) ^ k.1) • mkE0LM ι (p + 1) q (barFaceAll x.1.1 k)

lemma dLStep_add_dRStep (p q : ℕ) : dLStep ι p q + dRStep ι p q = d0 ι (p + 1) q := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, dLStep, dRStep,
    Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, d0_single]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin ((p + 1) + q + 2) => k.1 ≤ (firstOut ι x).1) _

lemma dLStep_firstOut {p q : ℕ} (x : E0Tuple ι (p + 1) (q + 1)) (c : ℤ)
    (y : E0Tuple ι (p + 1) q) (hy : y ∈ (dLStep ι p q (Finsupp.single x c)).support) :
    0 < (firstOut ι x).1 ∧ (firstOut ι y).1 = (firstOut ι x).1 - 1 := by
  simp only [dLStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply] at hy
  have hne := Finsupp.mem_support_iff.mp hy
  obtain ⟨k, hk, hyk⟩ : ∃ k ∈ Finset.univ.filter
      (fun k : Fin ((p + 1) + q + 2) => k.1 ≤ (firstOut ι x).1),
      y ∈ (((-1 : ℤ) ^ k.1) • mkE0LM ι (p + 1) q (barFaceAll x.1.1 k) c).support := by
    by_contra hall
    push Not at hall
    apply hne
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k hk => Finsupp.notMem_support_iff.mp (hall k hk)
  have hkle : k.1 ≤ (firstOut ι x).1 := (Finset.mem_filter.mp hk).2
  have hyk' : y ∈ (mkE0LM ι (p + 1) q (barFaceAll x.1.1 k) c).support :=
    Finsupp.support_smul hyk
  unfold mkE0LM at hyk'
  split_ifs at hyk' with hcond
  · simp only [Finsupp.lsingle_apply] at hyk'
    have hy_eq : y = ⟨⟨barFaceAll x.1.1 k, hcond.1⟩, hcond.2⟩ := by
      simpa using Finsupp.support_single_subset hyk'
    have hpos : 0 < (firstOut ι x).1 := by
      by_contra h0
      have ha0 : (firstOut ι x).1 = 0 := by omega
      have hk0 : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have hx0 : x.1.1 ⟨0, by omega⟩ ∉ ι.range := by
        have : firstOut ι x = ⟨0, by omega⟩ := Fin.ext ha0
        rw [← this]; exact firstOut_not_mem ι x
      have hcnt_lt : countOutK ι (barFaceAll x.1.1 0) < countOutK ι x.1.1 := by
        rw [barFaceAll_zero]
        have hcnt_eq : countOutK ι x.1.1 =
            (Finset.univ.filter fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range).card := rfl
        rw [hcnt_eq]
        unfold countOutK barFace0
        have hinj :
            (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j.succ ∉ ι.range).card ≤
            ((Finset.univ.filter fun j : Fin ((p + 1) + q + 1) =>
              x.1.1 j ∉ ι.range).erase 0).card := by
          refine Finset.card_le_card_of_injOn Fin.succ ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and] at hj ⊢
            exact ⟨Fin.succ_ne_zero j, hj⟩
          · intro a _ b _ h; exact Fin.succ_injective _ h
        have hmem0 : (0 : Fin ((p + 1) + q + 1)) ∈
            Finset.univ.filter (fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
        have h1 := Finset.card_erase_add_one hmem0
        change (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j.succ ∉ ι.range).card < _
        omega
      rw [hk0] at hcond
      rw [hcond.2, x.2] at hcnt_lt
      omega
    refine ⟨hpos, ?_⟩
    subst hy_eq
    have ha_lt : (firstOut ι x).1 - 1 < (p + 1) + q := by
      have := firstOut_le_q ι x; omega
    have hfo := firstOut_eq_of_prefix ι ⟨⟨barFaceAll x.1.1 k, hcond.1⟩, hcond.2⟩
      ⟨(firstOut ι x).1 - 1, ha_lt⟩ ?_ ?_
    · exact congr_arg Fin.val hfo
    · intro j hj
      dsimp only at hj ⊢
      rw [barFaceAll_apply]
      split_ifs with c1 c2
      · exact mem_range_of_lt_firstOut ι x (by simp; omega)
      · exact Subgroup.mul_mem _ (mem_range_of_lt_firstOut ι x (by simp; omega))
          (mem_range_of_lt_firstOut ι x (by simp; omega))
      · exact mem_range_of_lt_firstOut ι x (by simp; omega)
    · dsimp only
      rw [barFaceAll_apply]
      have c1 : ¬ ((firstOut ι x).1 - 1) + 1 < k.1 := by omega
      rw [if_neg c1]
      by_cases c2 : ((firstOut ι x).1 - 1) + 1 = k.1
      · rw [if_pos c2]
        have hmem1 : x.1.1 (⟨(firstOut ι x).1 - 1, ha_lt⟩ : Fin ((p + 1) + q)).castSucc ∈ ι.range :=
          mem_range_of_lt_firstOut ι x
            (by simpa [Fin.val_castSucc] using Nat.sub_lt hpos Nat.one_pos)
        have hsucc : (⟨(firstOut ι x).1 - 1, ha_lt⟩ : Fin ((p + 1) + q)).succ = firstOut ι x := by
          ext; simp; omega
        rw [hsucc]
        intro hmul
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hmem1) hmul
        rw [inv_mul_cancel_left] at this
        exact firstOut_not_mem ι x this
      · rw [if_neg c2]
        have hsucc : (⟨(firstOut ι x).1 - 1, ha_lt⟩ : Fin ((p + 1) + q)).succ = firstOut ι x := by
          ext; simp; omega
        rw [hsucc]
        exact firstOut_not_mem ι x
  · simp at hyk'

lemma dRStep_firstOut {p q : ℕ} (x : E0Tuple ι (p + 1) (q + 1)) (c : ℤ)
    (y : E0Tuple ι (p + 1) q) (hy : y ∈ (dRStep ι p q (Finsupp.single x c)).support) :
    (firstOut ι y).1 = (firstOut ι x).1 := by
  simp only [dRStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply] at hy
  have hne := Finsupp.mem_support_iff.mp hy
  obtain ⟨k, hk, hyk⟩ : ∃ k ∈ Finset.univ.filter
      (fun k : Fin ((p + 1) + q + 2) => ¬ k.1 ≤ (firstOut ι x).1),
      y ∈ (((-1 : ℤ) ^ k.1) • mkE0LM ι (p + 1) q (barFaceAll x.1.1 k) c).support := by
    by_contra hall
    apply hne
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k hk => Finsupp.notMem_support_iff.mp fun hmem => ?_
    exact hall ⟨k, hk, hmem⟩
  have hkgt : (firstOut ι x).1 < k.1 := not_le.mp (Finset.mem_filter.mp hk).2
  have hyk' : y ∈ (mkE0LM ι (p + 1) q (barFaceAll x.1.1 k) c).support :=
    Finsupp.support_smul hyk
  unfold mkE0LM at hyk'
  split_ifs at hyk' with hcond
  · simp only [Finsupp.lsingle_apply] at hyk'
    have hy_eq : y = ⟨⟨barFaceAll x.1.1 k, hcond.1⟩, hcond.2⟩ := by
      simpa using Finsupp.support_single_subset hyk'
    subst hy_eq
    have ha_lt : (firstOut ι x).1 < (p + 1) + q := by
      -- Since k.1 > firstOut x, if (firstOut x).1 = (p+1)+q then impossible since firstOut ≤ q+1
      -- Wait: what if (firstOut x).1 = q + 1 and p = 0? Then (p+1)+q = q+1 = (firstOut x).1!
      -- Then k.1 = q + 2 = (p+1)+(q+1), so barFaceAll drops x (last) ∉ K, dropping countOutK!
      by_contra hge
      have ha_eq : (firstOut ι x).1 = (p + 1) + q := by
        have := (firstOut ι x).2; omega
      have hklast : k = Fin.last ((p + 1) + q + 1) := by ext; simp; omega
      have hxlast : x.1.1 (Fin.last ((p + 1) + q)) ∉ ι.range := by
        have : firstOut ι x = Fin.last ((p + 1) + q) := Fin.ext (by simp [ha_eq])
        rw [← this]; exact firstOut_not_mem ι x
      have hcnt : countOutK ι (barFaceAll x.1.1 k) < countOutK ι x.1.1 := by
        rw [hklast, barFaceAll_last (n := (p + 1) + q)]
        unfold countOutK barFaceLast
        have hlt_card :
            (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j.castSucc ∉ ι.range).card <
            (Finset.univ.filter fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range).card := by
          have hinj :
              (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j.castSucc ∉ ι.range).card ≤
              ((Finset.univ.filter fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range).erase
                (Fin.last ((p + 1) + q))).card := by
            refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and] at hj ⊢
              exact ⟨Fin.castSucc_ne_last j, hj⟩
            · intro a _ b _ h; exact Fin.castSucc_injective _ h
          have hmem_last : Fin.last ((p + 1) + q) ∈
              Finset.univ.filter (fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlast⟩
          have h1 := Finset.card_erase_add_one hmem_last
          omega
        exact hlt_card
      rw [hcond.2, x.2] at hcnt
      omega
    have hfo := firstOut_eq_of_prefix ι ⟨⟨barFaceAll x.1.1 k, hcond.1⟩, hcond.2⟩
      ⟨(firstOut ι x).1, ha_lt⟩ ?_ ?_
    · exact congr_arg Fin.val hfo
    · intro j hj
      dsimp only at hj ⊢
      rw [barFaceAll_apply, if_pos (by omega)]
      exact mem_range_of_lt_firstOut ι x (by simp; omega)
    · dsimp only
      rw [barFaceAll_apply]
      by_cases c1 : (firstOut ι x).1 + 1 < k.1
      · rw [if_pos c1]
        have hcast : (⟨(firstOut ι x).1, ha_lt⟩ : Fin ((p + 1) + q)).castSucc = firstOut ι x := by
          ext; simp
        rw [hcast]; exact firstOut_not_mem ι x
      · have c2 : (firstOut ι x).1 + 1 = k.1 := by omega
        rw [if_neg c1, if_pos c2]
        -- Must be x (firstOut x) * x (firstOut x).succ ∉ ι.range!
        -- If it were in ι.range, merging x (firstOut x) ∉ K with x (firstOut x + 1)
        -- would reduce countOutK strictly below p + 1!
        intro hmul
        have hcnt : countOutK ι (barFaceAll x.1.1 k) < countOutK ι x.1.1 := by
          unfold countOutK
          let r : Fin ((p + 1) + q) := ⟨(firstOut ι x).1, ha_lt⟩
          let f : Fin ((p + 1) + q) → Fin ((p + 1) + q + 1) := fun j =>
            if j.1 < r.1 then j.castSucc else j.succ
          have hinj :
              (Finset.univ.filter fun j : Fin ((p + 1) + q) =>
                barFaceAll x.1.1 k j ∉ ι.range).card ≤
              ((Finset.univ.filter fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range).erase
                (firstOut ι x)).card := by
            refine Finset.card_le_card_of_injOn f ?_ ?_
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and] at hj ⊢
              rw [barFaceAll_apply] at hj
              dsimp only [f]
              by_cases hjlt : j.1 < r.1
              · rw [if_pos hjlt]
                have hj1 : j.1 + 1 < k.1 := by simp [r] at hjlt; omega
                rw [if_pos hj1] at hj
                exact ⟨by intro h; have := congr_arg Fin.val h; simp [r] at this hjlt; omega, hj⟩
              · rw [if_neg hjlt]
                by_cases hjeq : j.1 = r.1
                · have hj1 : ¬ j.1 + 1 < k.1 := by simp [r] at hjeq; omega
                  have hj2 : j.1 + 1 = k.1 := by simp [r] at hjeq; omega
                  rw [if_neg hj1, if_pos hj2] at hj
                  have hjr : j = r := Fin.ext hjeq
                  rw [hjr] at hj
                  exact (hj hmul).elim
                · have hj1 : ¬ j.1 + 1 < k.1 := by simp [r] at hjlt hjeq; omega
                  have hj2 : ¬ j.1 + 1 = k.1 := by simp [r] at hjlt hjeq; omega
                  rw [if_neg hj1, if_neg hj2] at hj
                  exact ⟨by intro h; have := congr_arg Fin.val h; simp [r] at this hjlt; omega, hj⟩
            · intro a _ b _ hab
              dsimp only [f] at hab
              have hv := congr_arg Fin.val hab
              split_ifs at hv <;> (ext; simp at hv ⊢; omega)
          have hmem : firstOut ι x ∈
              Finset.univ.filter (fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstOut_not_mem ι x⟩
          have h1 := Finset.card_erase_add_one hmem
          have hlt_c :
              (Finset.univ.filter fun j : Fin ((p + 1) + q) =>
                barFaceAll x.1.1 k j ∉ ι.range).card <
              (Finset.univ.filter fun j : Fin ((p + 1) + q + 1) => x.1.1 j ∉ ι.range).card := by
            omega
          exact hlt_c
        rw [hcond.2, x.2] at hcnt
        omega
  · simp at hyk'

lemma dRStep_comp_dRStep_and_anti (p q : ℕ) :
    (dRStep ι p q).comp (dRStep ι p (q + 1)) = 0 ∧
    (dLStep ι p q).comp (dRStep ι p (q + 1)) + (dRStep ι p q).comp (dLStep ι p (q + 1)) = 0 := by
  have hsum : ((dLStep ι p q).comp (dLStep ι p (q + 1))) +
      ((dLStep ι p q).comp (dRStep ι p (q + 1)) + (dRStep ι p q).comp (dLStep ι p (q + 1))) +
      ((dRStep ι p q).comp (dRStep ι p (q + 1))) = 0 := by
    have h0 := d0_comp_d0 ι (p + 1) q
    rw [← dLStep_add_dRStep ι p q, ← dLStep_add_dRStep ι p (q + 1)] at h0
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add] at h0
    calc (dLStep ι p q).comp (dLStep ι p (q + 1)) +
          ((dLStep ι p q).comp (dRStep ι p (q + 1)) + (dRStep ι p q).comp (dLStep ι p (q + 1))) +
          (dRStep ι p q).comp (dRStep ι p (q + 1))
        = (dLStep ι p q).comp (dLStep ι p (q + 1)) + (dLStep ι p q).comp (dRStep ι p (q + 1)) +
          ((dRStep ι p q).comp (dLStep ι p (q + 1)) +
            (dRStep ι p q).comp (dRStep ι p (q + 1))) := by
            abel
      _ = 0 := h0
  have hsup_LL : ∀ (x : E0Tuple ι (p + 1) (q + 2)) (c : ℤ) (z : E0Tuple ι (p + 1) q),
      z ∈ (dLStep ι p q (dLStep ι p (q + 1) (Finsupp.single x c))).support →
      (firstOut ι z).1 + 2 = (firstOut ι x).1 := by
    intro x c z hz
    rw [← Finsupp.sum_single (dLStep ι p (q + 1) (Finsupp.single x c)), Finsupp.sum, map_sum] at hz
    have hne := Finsupp.mem_support_iff.mp hz
    obtain ⟨y, hy, hzy⟩ : ∃ y ∈ (dLStep ι p (q + 1) (Finsupp.single x c)).support,
        z ∈ (dLStep ι p q
          (Finsupp.single y (dLStep ι p (q + 1) (Finsupp.single x c) y))).support := by
      by_contra hall; push Not at hall; apply hne
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun y hy => Finsupp.notMem_support_iff.mp (hall y hy)
    have h1 := dLStep_firstOut ι x c y hy
    have h2 := dLStep_firstOut ι y _ z hzy
    omega
  have hsup_LR : ∀ (x : E0Tuple ι (p + 1) (q + 2)) (c : ℤ) (z : E0Tuple ι (p + 1) q),
      z ∈ (dLStep ι p q (dRStep ι p (q + 1) (Finsupp.single x c))).support →
      (firstOut ι z).1 + 1 = (firstOut ι x).1 := by
    intro x c z hz
    rw [← Finsupp.sum_single (dRStep ι p (q + 1) (Finsupp.single x c)), Finsupp.sum, map_sum] at hz
    have hne := Finsupp.mem_support_iff.mp hz
    obtain ⟨y, hy, hzy⟩ : ∃ y ∈ (dRStep ι p (q + 1) (Finsupp.single x c)).support,
        z ∈ (dLStep ι p q
          (Finsupp.single y (dRStep ι p (q + 1) (Finsupp.single x c) y))).support := by
      by_contra hall; push Not at hall; apply hne
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun y hy => Finsupp.notMem_support_iff.mp (hall y hy)
    have h1 := dRStep_firstOut ι x c y hy
    have h2 := dLStep_firstOut ι y _ z hzy
    omega
  have hsup_RL : ∀ (x : E0Tuple ι (p + 1) (q + 2)) (c : ℤ) (z : E0Tuple ι (p + 1) q),
      z ∈ (dRStep ι p q (dLStep ι p (q + 1) (Finsupp.single x c))).support →
      (firstOut ι z).1 + 1 = (firstOut ι x).1 := by
    intro x c z hz
    rw [← Finsupp.sum_single (dLStep ι p (q + 1) (Finsupp.single x c)), Finsupp.sum, map_sum] at hz
    have hne := Finsupp.mem_support_iff.mp hz
    obtain ⟨y, hy, hzy⟩ : ∃ y ∈ (dLStep ι p (q + 1) (Finsupp.single x c)).support,
        z ∈ (dRStep ι p q
          (Finsupp.single y (dLStep ι p (q + 1) (Finsupp.single x c) y))).support := by
      by_contra hall; push Not at hall; apply hne
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun y hy => Finsupp.notMem_support_iff.mp (hall y hy)
    have h1 := dLStep_firstOut ι x c y hy
    have h2 := dRStep_firstOut ι y _ z hzy
    omega
  have hsup_RR : ∀ (x : E0Tuple ι (p + 1) (q + 2)) (c : ℤ) (z : E0Tuple ι (p + 1) q),
      z ∈ (dRStep ι p q (dRStep ι p (q + 1) (Finsupp.single x c))).support →
      (firstOut ι z).1 = (firstOut ι x).1 := by
    intro x c z hz
    rw [← Finsupp.sum_single (dRStep ι p (q + 1) (Finsupp.single x c)), Finsupp.sum, map_sum] at hz
    have hne := Finsupp.mem_support_iff.mp hz
    obtain ⟨y, hy, hzy⟩ : ∃ y ∈ (dRStep ι p (q + 1) (Finsupp.single x c)).support,
        z ∈ (dRStep ι p q
          (Finsupp.single y (dRStep ι p (q + 1) (Finsupp.single x c) y))).support := by
      by_contra hall; push Not at hall; apply hne
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun y hy => Finsupp.notMem_support_iff.mp (hall y hy)
    have h1 := dRStep_firstOut ι x c y hy
    have h2 := dRStep_firstOut ι y _ z hzy
    omega
  constructor
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => Finsupp.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
      Finsupp.zero_apply]
    by_cases hz : (firstOut ι z).1 = (firstOut ι x).1
    · have h0 := congr_arg (fun L => (L (Finsupp.single x c)) z) hsum
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        Finsupp.coe_add, Pi.add_apply, Finsupp.zero_apply] at h0
      have hLL : dLStep ι p q (dLStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => by have := hsup_LL x c z h; omega
      have hLR : dLStep ι p q (dRStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => by have := hsup_LR x c z h; omega
      have hRL : dRStep ι p q (dLStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => by have := hsup_RL x c z h; omega
      rw [hLL, hLR, hRL] at h0; simpa using h0
    · exact Finsupp.notMem_support_iff.mp fun h => hz (hsup_RR x c z h)
  · refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => Finsupp.ext fun z => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      Finsupp.lsingle_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.zero_apply]
    by_cases hz : (firstOut ι z).1 + 1 = (firstOut ι x).1
    · have h0 := congr_arg (fun L => (L (Finsupp.single x c)) z) hsum
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        Finsupp.coe_add, Pi.add_apply, Finsupp.zero_apply] at h0
      have hLL : dLStep ι p q (dLStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => by have := hsup_LL x c z h; omega
      have hRR : dRStep ι p q (dRStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => by have := hsup_RR x c z h; omega
      rw [hLL, hRR] at h0; simpa using h0
    · have hLR : dLStep ι p q (dRStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => hz (hsup_LR x c z h)
      have hRL : dRStep ι p q (dLStep ι p (q + 1) (Finsupp.single x c)) z = 0 :=
        Finsupp.notMem_support_iff.mp fun h => hz (hsup_RL x c z h)
      rw [hLR, hRL, add_zero]

/-! #### `BChain`, `epsStep`, `iota0Step`, `dBStep`, `hLStep`, and `peelBPL` -/

abbrev QNonOne (Q : Type u) [One Q] := { u : Q // u ≠ 1 }

abbrev PeelTarget (ι : K →* G) (Q : Type u) [One Q] (p q : ℕ) : Type u :=
  (QNonOne Q × E0Tuple ι p q) →₀ ℤ

noncomputable def epsStep (p q : ℕ) : E0Chain ι (p + 1) q →ₗ[ℤ] PeelTarget ι Q p q :=
  Finsupp.lsum ℤ fun x =>
    if h0 : (firstOut ι x).1 = 0 then
      have hg0 : x.1.1 ⟨0, by omega⟩ ∉ ι.range := by
        have hfeq : firstOut ι x = ⟨0, by omega⟩ := Fin.ext h0
        rw [← hfeq]; exact firstOut_not_mem ι x
      have hu : π (x.1.1 ⟨0, by omega⟩) ≠ 1 := by
        intro h; exact hg0 (by rw [hexact]; exact h)
      have htail_norm : ∀ i : Fin (p + q), tailTuple x.1.1 i ≠ 1 := fun i => x.1.2 _
      have htail_cnt : countOutK ι (tailTuple x.1.1) = p := by
        have h := countOutK_consTuple ι (x.1.1 ⟨0, by omega⟩) (tailTuple x.1.1)
        rw [consTuple_head_tail, x.2, if_pos hg0] at h; omega
      Finsupp.lsingle (⟨π (x.1.1 ⟨0, by omega⟩), hu⟩, ⟨⟨tailTuple x.1.1, htail_norm⟩, htail_cnt⟩)
    else 0

noncomputable def iota0Step (p q : ℕ) : PeelTarget ι Q p q →ₗ[ℤ] E0Chain ι (p + 1) q :=
  Finsupp.lsum ℤ fun pair =>
    let u := pair.1
    let y := pair.2
    have hnorm : ∀ i : Fin ((p + 1) + q), consTuple (mkSec π hπ u.1) y.1.1 i ≠ 1 := by
      intro i; unfold consTuple; split_ifs
      · exact mkSec_ne_one π hπ u.2
      · exact y.1.2 _
    have hcnt : countOutK ι (consTuple (mkSec π hπ u.1) y.1.1) = p + 1 := by
      rw [countOutK_consTuple, if_pos (mkSec_not_mem_range ι π hπ hexact u.2), y.2]; omega
    Finsupp.lsingle ⟨⟨consTuple (mkSec π hπ u.1) y.1.1, hnorm⟩, hcnt⟩

noncomputable def dBStep (Q : Type u) [One Q] (p q : ℕ) :
    PeelTarget ι Q p (q + 1) →ₗ[ℤ] PeelTarget ι Q p q :=
  Finsupp.lsum ℤ fun pair =>
    - (Finsupp.lmapDomain ℤ ℤ (fun y => (pair.1, y))).comp
        ((d0 ι p q).comp (Finsupp.lsingle pair.2))

/-- Insert `h₁` at slot `a` and replace slot `a` by `gt` at slot `a + 1`. -/
def insertHTuple {p q : ℕ} (x : Fin ((p + 1) + q) → G) (a : ℕ) (h₁ gt : G) :
    Fin ((p + 1) + (q + 1)) → G :=
  fun i =>
    if _h1 : i.1 < a then
      if _h1' : i.1 < (p + 1) + q then x ⟨i.1, _h1'⟩ else 1
    else if _h2 : i.1 = a then h₁
    else if _h3 : i.1 = a + 1 then gt
    else x ⟨i.1 - 1, by omega⟩

lemma countOutK_insertHTuple {p q : ℕ} (x : E0Tuple ι (p + 1) q) (h₁ : K)
    (gt : G) (hgt : gt ∉ ι.range) :
    countOutK ι (insertHTuple x.1.1 (firstOut ι x).1 (ι h₁) gt) = p + 1 := by
  let a := (firstOut ι x).1
  have ha_lt : a < (p + 1) + q := (firstOut ι x).2
  unfold countOutK
  have hbij :
      (Finset.univ.filter fun j : Fin ((p + 1) + (q + 1)) =>
        insertHTuple x.1.1 a (ι h₁) gt j ∉ ι.range).card =
      (Finset.univ.filter fun j : Fin ((p + 1) + q) => x.1.1 j ∉ ι.range).card := by
    refine Finset.card_bij (fun j _ => ⟨j.1 - 1, by omega⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      unfold insertHTuple at hj
      by_cases h1 : j.1 < a
      · rw [dif_pos h1, dif_pos (by omega)] at hj
        exact (hj (mem_range_of_lt_firstOut ι x h1)).elim
      · rw [dif_neg h1] at hj
        by_cases h2 : j.1 = a
        · rw [dif_pos h2] at hj
          exact (hj ⟨h₁, rfl⟩).elim
        · rw [dif_neg h2] at hj
          by_cases h3 : j.1 = a + 1
          · have : (⟨j.1 - 1, by omega⟩ : Fin ((p + 1) + q)) = firstOut ι x := by
              ext; simp; omega
            rw [this]; exact firstOut_not_mem ι x
          · rw [dif_neg h3] at hj; exact hj
    · intro i hi j hj hij
      have hne0 : ∀ t : Fin ((p + 1) + (q + 1)),
          insertHTuple x.1.1 a (ι h₁) gt t ∉ ι.range → a + 1 ≤ t.1 := by
        intro t ht
        unfold insertHTuple at ht
        by_cases h1 : t.1 < a
        · rw [dif_pos h1, dif_pos (by omega)] at ht
          exact (ht (mem_range_of_lt_firstOut ι x h1)).elim
        · by_cases h2 : t.1 = a
          · rw [dif_neg h1, dif_pos h2] at ht; exact (ht ⟨h₁, rfl⟩).elim
          · omega
      have hi1 := hne0 i (Finset.mem_filter.mp hi).2
      have hj1 := hne0 j (Finset.mem_filter.mp hj).2
      have hv := congr_arg Fin.val hij
      dsimp only at hv
      ext; omega
    · intro j hj
      have hj_out := (Finset.mem_filter.mp hj).2
      have hjge : a ≤ j.1 := Finset.min'_le _ j hj
      refine ⟨⟨j.1 + 1, by omega⟩, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold insertHTuple
      rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
      by_cases hjeq : j.1 = a
      · rw [dif_pos (by simp; omega)]; exact hgt
      · rw [dif_neg (by simp; omega)]
        have : (⟨j.1 + 1 - 1, by omega⟩ : Fin ((p + 1) + q)) = j := by ext; simp
        rw [this]; exact hj_out
  rw [hbij]; exact x.2

lemma firstOut_insertHTuple {p q : ℕ} (x : E0Tuple ι (p + 1) q) (h₁ : K)
    (gt : G) (hgt : gt ∉ ι.range)
    (hnorm : ∀ i, insertHTuple x.1.1 (firstOut ι x).1 (ι h₁) gt i ≠ 1) :
    firstOut ι ⟨⟨insertHTuple x.1.1 (firstOut ι x).1 (ι h₁) gt, hnorm⟩,
        countOutK_insertHTuple ι x h₁ gt hgt⟩ =
      ⟨(firstOut ι x).1 + 1, by omega⟩ := by
  have ha_lt : (firstOut ι x).1 < (p + 1) + q := (firstOut ι x).2
  apply firstOut_eq_of_prefix
  · intro j hj
    dsimp only at hj ⊢
    unfold insertHTuple
    by_cases h1 : j.1 < (firstOut ι x).1
    · rw [dif_pos h1, dif_pos (by omega)]; exact mem_range_of_lt_firstOut ι x h1
    · rw [dif_neg h1, dif_pos (by omega)]; exact ⟨h₁, rfl⟩
  · dsimp only; unfold insertHTuple
    rw [dif_neg (by simp), dif_neg (by simp), dif_pos (by simp)]
    exact hgt

noncomputable def hLStep (p q : ℕ) : E0Chain ι (p + 1) q →ₗ[ℤ] E0Chain ι (p + 1) (q + 1) :=
  Finsupp.lsum ℤ fun x =>
    let a := (firstOut ι x).1
    let g1 := x.1.1 (firstOut ι x)
    let h1 := projK ι π hπ g1
    let gt := mkSec π hπ (π g1)
    ((-1 : ℤ) ^ (a + 1)) • mkE0LM ι (p + 1) (q + 1) (insertHTuple x.1.1 a (ι h1) gt)

include hexact in
lemma hLStep_firstOut {p q : ℕ} (x : E0Tuple ι (p + 1) q) (c : ℤ)
    (y : E0Tuple ι (p + 1) (q + 1)) (hy : y ∈ (hLStep ι π hπ p q (Finsupp.single x c)).support) :
    (firstOut ι y).1 = (firstOut ι x).1 + 1 := by
  simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply] at hy
  have hy' := Finsupp.support_smul hy
  unfold mkE0LM at hy'
  split_ifs at hy' with hcond
  · simp only [Finsupp.lsingle_apply] at hy'
    have hy_eq : y = ⟨⟨insertHTuple x.1.1 (firstOut ι x).1
        (ι (projK ι π hπ (x.1.1 (firstOut ι x))))
        (mkSec π hπ (π (x.1.1 (firstOut ι x)))), hcond.1⟩, hcond.2⟩ := by
      simpa using Finsupp.support_single_subset hy'
    subst hy_eq
    have hgt : mkSec π hπ (π (x.1.1 (firstOut ι x))) ∉ ι.range := by
      apply mkSec_not_mem_range ι π hπ hexact
      intro h; exact firstOut_not_mem ι x (by rw [hexact]; exact h)
    have hfo := firstOut_insertHTuple ι x (projK ι π hπ (x.1.1 (firstOut ι x)))
      (mkSec π hπ (π (x.1.1 (firstOut ι x)))) hgt hcond.1
    exact congr_arg Fin.val hfo
  · simp at hy'

lemma epsStep_comp_iota0Step (p q : ℕ) :
    (epsStep ι π hexact p q).comp (iota0Step ι π hπ hexact p q) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun pair => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, iota0Step, epsStep,
    Finsupp.lsum_single]
  let xpair : E0Tuple ι (p + 1) q :=
    ⟨⟨consTuple (mkSec π hπ pair.1.1) pair.2.1.1, by
        intro i; unfold consTuple; split_ifs
        · exact mkSec_ne_one π hπ pair.1.2
        · exact pair.2.1.2 _⟩, by
      rw [countOutK_consTuple, if_pos (mkSec_not_mem_range ι π hπ hexact pair.1.2), pair.2.2]
      omega⟩
  have hfo0 : (firstOut ι xpair).1 = 0 := by
    have h := firstOut_eq_of_prefix ι xpair ⟨0, by omega⟩ (fun _ hj => by simp at hj)
      (by dsimp only [xpair]; rw [consTuple_zero]; exact mkSec_not_mem_range ι π hπ hexact pair.1.2)
    exact congr_arg Fin.val h
  rw [dif_pos hfo0, Finsupp.lsingle_apply]
  congr 1
  ext
  · show π (consTuple (mkSec π hπ pair.1.1) pair.2.1.1 ⟨0, by omega⟩) = pair.1.1
    rw [consTuple_zero, pi_mkSec]
  · simp [tailTuple_consTuple]

lemma dLStep_comp_iota0Step (p q : ℕ) :
    (dLStep ι p q).comp (iota0Step ι π hπ hexact p (q + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun pair => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  ext y
  rw [Finsupp.zero_apply]
  refine Finsupp.notMem_support_iff.mp fun hy => ?_
  simp only [iota0Step, Finsupp.lsum_single, Finsupp.lsingle_apply] at hy
  have hpos := (dLStep_firstOut ι _ c y hy).1
  let xpair : E0Tuple ι (p + 1) (q + 1) :=
    ⟨⟨consTuple (mkSec π hπ pair.1.1) pair.2.1.1, by
        intro i; unfold consTuple; split_ifs
        · exact mkSec_ne_one π hπ pair.1.2
        · exact pair.2.1.2 _⟩, by
      rw [countOutK_consTuple, if_pos (mkSec_not_mem_range ι π hπ hexact pair.1.2), pair.2.2]
      omega⟩
  have hfo0 : (firstOut ι xpair).1 = 0 := by
    have h := firstOut_eq_of_prefix ι xpair ⟨0, by omega⟩ (fun _ hj => by simp at hj)
      (by dsimp only [xpair]; rw [consTuple_zero]; exact mkSec_not_mem_range ι π hπ hexact pair.1.2)
    exact congr_arg Fin.val h
  change 0 < (firstOut ι xpair).1 at hpos
  omega

include hexact in
lemma epsStep_comp_hLStep (p q : ℕ) :
    (epsStep ι π hexact p (q + 1)).comp (hLStep ι π hπ p q) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  rw [← Finsupp.sum_single (hLStep ι π hπ p q (Finsupp.single x c)), Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hfo := hLStep_firstOut ι π hπ hexact x c y hy
  simp only [epsStep, Finsupp.lsum_single]
  rw [dif_neg (by omega), LinearMap.zero_apply]

lemma epsStep_comp_dRStep (p q : ℕ) :
    (epsStep ι π hexact p q).comp (dRStep ι p q) =
      (dBStep ι Q p q).comp (epsStep ι π hexact p (q + 1)) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases h0 : (firstOut ι x).1 = 0
  · -- Case a(x) = 0: x 0 ∉ K. Both sides sum over m : Fin (p + q + 2) with sign (-1)^(m+1)!
    have hg0 : x.1.1 ⟨0, by omega⟩ ∉ ι.range := by
      have : firstOut ι x = ⟨0, by omega⟩ := Fin.ext h0
      rw [← this]; exact firstOut_not_mem ι x
    have hu : π (x.1.1 ⟨0, by omega⟩) ≠ 1 := fun h => hg0 (by rw [hexact]; exact h)
    have htail_norm : ∀ i : Fin (p + (q + 1)), tailTuple x.1.1 i ≠ 1 := fun i => x.1.2 _
    have htail_cnt : countOutK ι (tailTuple x.1.1) = p := by
      have h := countOutK_consTuple ι (x.1.1 ⟨0, by omega⟩) (tailTuple x.1.1)
      rw [consTuple_head_tail, x.2, if_pos hg0] at h; omega
    -- Compute RHS
    let tx : Fin (p + (q + 1)) → G := tailTuple (p := p) (q := q + 1) x.1.1
    have hRHS : dBStep ι Q p q (epsStep ι π hexact p (q + 1) (Finsupp.single x c)) =
        - ∑ m : Fin (p + q + 2), ((-1 : ℤ) ^ m.1) •
          Finsupp.mapDomain (fun y => (⟨π (x.1.1 ⟨0, by omega⟩), hu⟩, y))
            (mkE0LM ι p q (barFaceAll tx m) c) := by
      simp only [epsStep, Finsupp.lsum_single, dif_pos h0, Finsupp.lsingle_apply, dBStep,
        LinearMap.neg_apply, LinearMap.comp_apply, d0_single, Finsupp.lmapDomain_apply]
      rw [Finsupp.mapDomain_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finsupp.mapDomain_smul]
    -- Compute LHS
    have hLHS : epsStep ι π hexact p q (dRStep ι p q (Finsupp.single x c)) =
        ∑ m : Fin (p + q + 2), ((-1 : ℤ) ^ (m.1 + 1)) •
          epsStep ι π hexact p q (mkE0LM ι (p + 1) q (barFaceAll x.1.1 ⟨m.1 + 1, by omega⟩) c) := by
      simp only [dRStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
        map_zsmul]
      refine Finset.sum_nbij'
        (fun k => ⟨k.1 - 1, by omega⟩)
        (fun m => ⟨m.1 + 1, by omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m _; simp [h0]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0] at hk
        ext; simp; omega
      · intro m _; ext; simp
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0] at hk
        have hk1 : (⟨(⟨k.1 - 1, by omega⟩ : Fin (p + q + 2)).1 + 1, by omega⟩ :
            Fin ((p + 1) + q + 2)) = k := by ext; simp; omega
        have hkval : k.1 = k.1 - 1 + 1 := by omega
        rw [hk1, ← hkval]
    rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul]
    congr 2
    -- Compare epsStep (mkE0LM (p+1) q (barFaceAll x (m+1)) c) with
    -- mapDomain (u, ·) (mkE0LM p q (barFaceAll tx m) c)!
    have hm_lt : m.1 < p + q + 2 := m.2
    let fx : Fin ((p + 1) + q) → G := barFaceAll (n := (p + 1) + q) x.1.1 ⟨m.1 + 1, by omega⟩
    let ftx : Fin (p + q) → G := barFaceAll (n := p + q) tx m
    change epsStep ι π hexact p q (mkE0LM ι (p + 1) q fx c) =
      Finsupp.mapDomain (fun y => (⟨π (x.1.1 ⟨0, by omega⟩), hu⟩, y)) (mkE0LM ι p q ftx c)
    have hhead : fx ⟨0, by omega⟩ =
        if m.1 = 0 then x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩
        else x.1.1 ⟨0, by omega⟩ := by
      dsimp only [fx]
      rw [barFaceAll_apply]
      by_cases hm : m.1 = 0
      · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega), if_pos hm]; rfl
      · rw [if_pos (by dsimp only; omega), if_neg hm]; rfl
    have htail_face : tailTuple (p := p) (q := q) fx = ftx := by
      funext j
      unfold tailTuple fx ftx tx
      rw [barFaceAll_apply, barFaceAll_apply]
      by_cases c1 : j.1 + 1 < m.1
      · rw [if_pos (by simp; omega), if_pos c1]; rfl
      · rw [if_neg (by simp; omega), if_neg c1]
        by_cases c2 : j.1 + 1 = m.1
        · rw [if_pos (by simp; omega), if_pos c2]; rfl
        · rw [if_neg (by simp; omega), if_neg c2]; rfl
    -- Case split on whether m = 0 and x 1 ∉ K (where merging x 0 and x 1 drops countOutK!)
    by_cases hm0 : m.1 = 0
    · by_cases hx1 : x.1.1 ⟨1, by omega⟩ ∈ ι.range
      · -- Merging x 0 ∉ K with x 1 ∈ K gives x 0 * x 1 ∉ K with same π-image!
        have hprod_out : x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩ ∉ ι.range := by
          intro hmul
          have := Subgroup.mul_mem _ hmul (Subgroup.inv_mem _ hx1)
          rw [mul_inv_cancel_right] at this
          exact hg0 this
        have hprod_ne1 : x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩ ≠ 1 := fun h =>
          hprod_out (by rw [h]; exact Subgroup.one_mem _)
        have hpi1 : π (x.1.1 ⟨1, by omega⟩) = 1 := by
          rw [← MonoidHom.mem_ker, ← hexact]; exact hx1
        have hpi_eq : π (x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩) = π (x.1.1 ⟨0, by omega⟩) := by
          rw [map_mul, hpi1, mul_one]
        have hcnt_rel : countOutK ι fx = 1 + countOutK ι ftx := by
          have hc := countOutK_consTuple ι (fx ⟨0, by omega⟩) (tailTuple (p := p) (q := q) fx)
          rw [consTuple_head_tail, hhead, if_pos hm0, if_pos hprod_out, htail_face] at hc
          exact hc
        have hnorm_iff : (∀ i : Fin ((p + 1) + q), fx i ≠ 1) ↔ (∀ i : Fin (p + q), ftx i ≠ 1) := by
          constructor
          · intro hall i; rw [← htail_face]; exact hall _
          · intro hall i
            by_cases hi0 : i.1 = 0
            · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi, hhead, if_pos hm0]; exact hprod_ne1
            · have hi_lt : i.1 < (p + 1) + q := i.2
              have : fx i = tailTuple (p := p) (q := q) fx ⟨i.1 - 1, by omega⟩ := by
                unfold tailTuple; exact congr_arg fx (Fin.ext (by simp; omega))
              rw [this, htail_face]; exact hall _
        unfold mkE0LM
        by_cases hcond : (∀ i : Fin (p + q), ftx i ≠ 1) ∧ countOutK ι ftx = p
        · have hcond' : (∀ i : Fin ((p + 1) + q), fx i ≠ 1) ∧ countOutK ι fx = p + 1 :=
            ⟨hnorm_iff.mpr hcond.1, by omega⟩
          rw [dif_pos hcond', dif_pos hcond, Finsupp.lsingle_apply, Finsupp.lsingle_apply,
            Finsupp.mapDomain_single]
          simp only [epsStep, Finsupp.lsum_single]
          have hfo_z : (firstOut ι ⟨⟨fx, hcond'.1⟩, hcond'.2⟩).1 = 0 := by
            have := firstOut_eq_of_prefix ι ⟨⟨fx, hcond'.1⟩, hcond'.2⟩ ⟨0, by omega⟩
              (fun _ hj => by simp at hj)
              (by change fx ⟨0, by omega⟩ ∉ ι.range; rw [hhead, if_pos hm0]; exact hprod_out)
            exact congr_arg Fin.val this
          rw [dif_pos hfo_z, Finsupp.lsingle_apply]
          congr 1
          ext
          · show π (fx ⟨0, by omega⟩) = π (x.1.1 ⟨0, by omega⟩)
            rw [hhead, if_pos hm0, hpi_eq]
          · simp [htail_face]
        · have hcond' : ¬ ((∀ i : Fin ((p + 1) + q), fx i ≠ 1) ∧ countOutK ι fx = p + 1) := by
            intro h; exact hcond ⟨hnorm_iff.mp h.1, by omega⟩
          rw [dif_neg hcond', dif_neg hcond, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
            Finsupp.mapDomain_zero]
      · -- x 1 ∉ K: BOTH sides vanish!
        have hm_eq : m = 0 := Fin.ext hm0
        have hcnt_R : countOutK ι ftx ≠ p := by
          dsimp only [ftx]
          rw [hm_eq, barFaceAll_zero]
          have htx0 : tx ⟨0, by omega⟩ ∉ ι.range := hx1
          have hlt_c : countOutK ι (barFace0 tx) < countOutK ι tx := by
            have hcnt_tx : countOutK ι tx =
                (Finset.univ.filter fun j : Fin (p + q + 1) => tx j ∉ ι.range).card := rfl
            rw [hcnt_tx]
            unfold countOutK barFace0
            have hinj :
                (Finset.univ.filter fun j : Fin (p + q) => tx j.succ ∉ ι.range).card ≤
                ((Finset.univ.filter fun j : Fin (p + q + 1) => tx j ∉ ι.range).erase 0).card := by
              refine Finset.card_le_card_of_injOn Fin.succ ?_ ?_
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hj ⊢
                exact ⟨Fin.succ_ne_zero j, hj⟩
              · intro a _ b _ h; exact Fin.succ_injective _ h
            have hmem0 : (0 : Fin (p + q + 1)) ∈
                Finset.univ.filter (fun j : Fin (p + q + 1) => tx j ∉ ι.range) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx0⟩
            have h1 := Finset.card_erase_add_one hmem0
            change (Finset.univ.filter fun j : Fin (p + q) => tx j.succ ∉ ι.range).card < _
            omega
          rw [htail_cnt] at hlt_c; omega
        have hcnt_L : countOutK ι fx ≠ p + 1 := by
          have hc := countOutK_consTuple ι (fx ⟨0, by omega⟩) (tailTuple (p := p) (q := q) fx)
          rw [consTuple_head_tail, htail_face] at hc
          have hle : countOutK ι ftx < p := by
            have hle' : countOutK ι ftx ≤ countOutK ι tx := countOutK_barFaceAll_le ι tx m
            rw [htail_cnt] at hle'; omega
          split_ifs at hc <;> omega
        rw [mkE0LM_eq_zero_of_count_ne ι _ hcnt_L, mkE0LM_eq_zero_of_count_ne ι _ hcnt_R,
          LinearMap.zero_apply, LinearMap.zero_apply, map_zero, Finsupp.mapDomain_zero]
    · -- m.1 > 0: head is unchanged x 0 ∉ K, tail is ftx!
      have hcnt_rel : countOutK ι fx = 1 + countOutK ι ftx := by
        have hc := countOutK_consTuple ι (fx ⟨0, by omega⟩) (tailTuple (p := p) (q := q) fx)
        rw [consTuple_head_tail, hhead, if_neg hm0, if_pos hg0, htail_face] at hc
        exact hc
      have hnorm_iff : (∀ i : Fin ((p + 1) + q), fx i ≠ 1) ↔ (∀ i : Fin (p + q), ftx i ≠ 1) := by
        constructor
        · intro hall i; rw [← htail_face]; exact hall _
        · intro hall i
          by_cases hi0 : i.1 = 0
          · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi, hhead, if_neg hm0]; exact x.1.2 _
          · have hi_lt : i.1 < (p + 1) + q := i.2
            have : fx i = tailTuple (p := p) (q := q) fx ⟨i.1 - 1, by omega⟩ := by
              unfold tailTuple; exact congr_arg fx (Fin.ext (by simp; omega))
            rw [this, htail_face]; exact hall _
      unfold mkE0LM
      by_cases hcond : (∀ i : Fin (p + q), ftx i ≠ 1) ∧ countOutK ι ftx = p
      · have hcond' : (∀ i : Fin ((p + 1) + q), fx i ≠ 1) ∧ countOutK ι fx = p + 1 :=
          ⟨hnorm_iff.mpr hcond.1, by omega⟩
        rw [dif_pos hcond', dif_pos hcond, Finsupp.lsingle_apply, Finsupp.lsingle_apply,
          Finsupp.mapDomain_single]
        simp only [epsStep, Finsupp.lsum_single]
        have hfo_z : (firstOut ι ⟨⟨fx, hcond'.1⟩, hcond'.2⟩).1 = 0 := by
          have := firstOut_eq_of_prefix ι ⟨⟨fx, hcond'.1⟩, hcond'.2⟩ ⟨0, by omega⟩
            (fun _ hj => by simp at hj)
            (by change fx ⟨0, by omega⟩ ∉ ι.range; rw [hhead, if_neg hm0]; exact hg0)
          exact congr_arg Fin.val this
        rw [dif_pos hfo_z, Finsupp.lsingle_apply]
        congr 1
        ext
        · show π (fx ⟨0, by omega⟩) = π (x.1.1 ⟨0, by omega⟩)
          rw [hhead, if_neg hm0]
        · simp [htail_face]
      · have hcond' : ¬ ((∀ i : Fin ((p + 1) + q), fx i ≠ 1) ∧ countOutK ι fx = p + 1) := by
          intro h; exact hcond ⟨hnorm_iff.mp h.1, by omega⟩
        rw [dif_neg hcond', dif_neg hcond, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
          Finsupp.mapDomain_zero]
  · -- Case a(x) > 0: BOTH sides vanish!
    have hR : epsStep ι π hexact p (q + 1) (Finsupp.single x c) = 0 := by
      simp only [epsStep, Finsupp.lsum_single]
      rw [dif_neg h0, LinearMap.zero_apply]
    rw [hR, map_zero]
    rw [← Finsupp.sum_single (dRStep ι p q (Finsupp.single x c)), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hfo := dRStep_firstOut ι x c y hy
    simp only [epsStep, Finsupp.lsum_single]
    rw [dif_neg (by omega), LinearMap.zero_apply]

include hι hexact in
lemma peel_homotopy_on_single (p q : ℕ) (x : E0Tuple ι (p + 1) q) (c : ℤ) :
    dLStep ι p q (hLStep ι π hπ p q (Finsupp.single x c)) +
      (match q with
       | 0 => 0
       | m + 1 => hLStep ι π hπ p m (dLStep ι p m (Finsupp.single x c))) =
      Finsupp.single x c -
        iota0Step ι π hπ hexact p q (epsStep ι π hexact p q (Finsupp.single x c)) := by
  let a := (firstOut ι x).1
  let g1 := x.1.1 (firstOut ι x)
  let h1 := projK ι π hπ g1
  let gt := mkSec π hπ (π g1)
  have hg1_out : g1 ∉ ι.range := firstOut_not_mem ι x
  have hpi_ne1 : π g1 ≠ 1 := fun h => hg1_out (by rw [hexact]; exact h)
  have hgt_out : gt ∉ ι.range := mkSec_not_mem_range ι π hπ hexact hpi_ne1
  have hgt_ne1 : gt ≠ 1 := mkSec_ne_one π hπ hpi_ne1
  have hmul_g1 : ι h1 * gt = g1 := ι_projK_mul_mkSec ι π hι hπ hexact g1
  -- Helper: face a + 1 of insertHTuple x a (ι h1) gt equals x.1.1!
  have ha_lt : a < (p + 1) + q := (firstOut ι x).2
  have hface_a1 : barFaceAll (n := (p + 1) + q) (insertHTuple x.1.1 a (ι h1) gt)
      ⟨a + 1, by omega⟩ = x.1.1 := by
    funext j
    rw [barFaceAll_apply]
    unfold insertHTuple
    by_cases hj1 : j.1 < a
    · rw [if_pos (by dsimp only; omega), dif_pos (by simp; omega), dif_pos (by simp)]
      exact congr_arg x.1.1 (Fin.ext (by simp))
    · by_cases hj2 : j.1 = a
      · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega), dif_neg (by simp; omega),
          dif_pos (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega),
          dif_pos (by simp; omega), hmul_g1]
        have hjf : j = firstOut ι x := Fin.ext hj2
        rw [hjf]
      · rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega), dif_neg (by simp; omega),
          dif_neg (by simp; omega), dif_neg (by simp; omega)]
        exact congr_arg x.1.1 (Fin.ext (by simp))
  -- Case 1: a = 0!
  by_cases ha0 : a = 0
  · -- When a = 0, dLStep x = 0!
    have hdLx : ∀ (q' : ℕ) (x' : E0Tuple ι (p + 1) q'), (firstOut ι x').1 = 0 →
        (match q' with
         | 0 => (0 : E0Chain ι (p + 1) 0)
         | m + 1 => hLStep ι π hπ p m (dLStep ι p m (Finsupp.single x' c))) =
          (0 : E0Chain ι (p + 1) q') := by
      intro q' x' h0'
      cases q' with
      | zero => rfl
      | succ m =>
        have hzero : dLStep ι p m (Finsupp.single x' c) = 0 := by
          ext y; rw [Finsupp.zero_apply]
          exact Finsupp.notMem_support_iff.mp fun hy => by
            have := (dLStep_firstOut ι x' c y hy).1; omega
        dsimp only
        rw [hzero, map_zero]
    rw [hdLx q x ha0, add_zero]
    have ha0' : (firstOut ι x).1 = 0 := ha0
    -- Compute iota0 (eps (single x c)) = single (consTuple gt (tailTuple x)) c!
    have hie : iota0Step ι π hπ hexact p q (epsStep ι π hexact p q (Finsupp.single x c)) =
        mkE0LM ι (p + 1) q (consTuple gt (tailTuple x.1.1)) c := by
      simp only [epsStep, Finsupp.lsum_single]
      rw [dif_pos ha0', Finsupp.lsingle_apply]
      simp only [iota0Step, Finsupp.lsum_single, Finsupp.lsingle_apply]
      have hgt_eq : mkSec π hπ (π (x.1.1 ⟨0, by omega⟩)) = gt :=
        congr_arg (fun t => mkSec π hπ (π (x.1.1 t))) (Fin.ext ha0'.symm)
      rw [← mkE0LM_of_mem ι _ c]
      exact congr_arg (fun g => mkE0LM ι (p + 1) q (consTuple g (tailTuple x.1.1)) c) hgt_eq
    rw [hie]
    by_cases hh1 : h1 = 1
    · -- h1 = 1: hL = 0, and g1 = gt so consTuple gt (tail x) = x!
      have hhL0 : hLStep ι π hπ p q (Finsupp.single x c) = 0 := by
        simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply]
        have h0_eq : insertHTuple x.1.1 a (ι h1) gt ⟨0, by omega⟩ = 1 := by
          unfold insertHTuple
          rw [dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega), hh1, map_one]
        rw [mkE0LM_eq_zero_of_has_one ι _ ⟨0, by omega⟩ h0_eq, LinearMap.zero_apply, smul_zero]
      rw [hhL0, map_zero]
      have hxeq : consTuple gt (tailTuple x.1.1) = x.1.1 := by
        have hgt_g1 : gt = x.1.1 ⟨0, by omega⟩ := by
          have := (projK_eq_one_iff ι π hι hπ hexact g1).mp hh1
          have hf0 : firstOut ι x = ⟨0, by omega⟩ := Fin.ext ha0
          rw [← hf0]; exact this.symm
        rw [hgt_g1, consTuple_head_tail]
      rw [hxeq, mkE0LM_of_mem, sub_self]
    · -- h1 ≠ 1: insertHTuple is normalized with firstOut = 1, so dL sums k = 0 and k = 1!
      have hih1_ne1 : ι h1 ≠ 1 := fun h => hh1 (hι (h.trans (map_one ι).symm))
      have hnorm_ins : ∀ i, insertHTuple x.1.1 a (ι h1) gt i ≠ 1 := by
        intro i; unfold insertHTuple
        split_ifs
        · exact x.1.2 _
        · omega
        · exact hih1_ne1
        · exact hgt_ne1
        · exact x.1.2 _
      have hcnt_ins := countOutK_insertHTuple ι x h1 gt hgt_out
      let xins : E0Tuple ι (p + 1) (q + 1) :=
        ⟨⟨insertHTuple x.1.1 a (ι h1) gt, hnorm_ins⟩, hcnt_ins⟩
      have hfo_ins : (firstOut ι xins).1 = 1 := by
        have := firstOut_insertHTuple ι x h1 gt hgt_out hnorm_ins
        exact (congr_arg Fin.val this).trans (by dsimp only; rw [ha0'])
      have hhL : hLStep ι π hπ p q (Finsupp.single x c) = (-1 : ℤ) • Finsupp.single xins c := by
        simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply]
        rw [mkE0LM_of_mem ι xins c, ha0', zero_add, pow_one]
      rw [hhL, map_zsmul]
      simp only [dLStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, hfo_ins]
      have hset : (Finset.univ.filter fun k : Fin ((p + 1) + q + 2) => k.1 ≤ 1) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hne01 : (⟨0, by omega⟩ : Fin ((p + 1) + q + 2)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; simp at this
      rw [hset, Finset.sum_pair hne01]
      have hf0 : barFaceAll xins.1.1 ⟨0, by omega⟩ = consTuple gt (tailTuple x.1.1) := by
        funext j; rw [barFaceAll_apply]
        rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
        unfold xins insertHTuple consTuple tailTuple
        dsimp only
        by_cases hj0 : j.1 = 0
        · rw [dif_pos hj0, dif_neg (by simp [ha0]), dif_neg (by simp [ha0, hj0]),
            dif_pos (by simp [ha0, hj0])]
        · rw [dif_neg hj0, dif_neg (by simp [ha0]), dif_neg (by simp [ha0, hj0]),
            dif_neg (by simp [ha0, hj0])]
          exact congr_arg x.1.1 (Fin.ext (by simp; omega))
      have hf1 : barFaceAll xins.1.1 ⟨1, by omega⟩ = x.1.1 := by
        simpa [xins, ha0] using hface_a1
      rw [hf0, hf1, mkE0LM_of_mem ι x c]
      simp only [pow_zero, one_smul, pow_one, neg_one_smul, smul_add, smul_neg, neg_neg]
      abel
  · -- Case 2: a > 0 (forces q = m + 1 since a ≤ q)!
    have hq_pos : 0 < q := by have := firstOut_le_q ι x; omega
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have heps0 : epsStep ι π hexact p (m + 1) (Finsupp.single x c) = 0 := by
      simp only [epsStep, Finsupp.lsum_single]
      rw [dif_neg ha0, LinearMap.zero_apply]
    rw [heps0, map_zero, sub_zero]
    dsimp only
    -- Compute dL (single x c) = ∑_{k ≤ a} (-1)^k mkE0LM (barFaceAll x k) c
    have hdL_x : hLStep ι π hπ p m (dLStep ι p m (Finsupp.single x c)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin ((p + 1) + m + 2) => k.1 ≤ a),
          ((-1 : ℤ) ^ k.1) • hLStep ι π hπ p m (mkE0LM ι (p + 1) m (barFaceAll x.1.1 k) c) := by
      simp only [dLStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
        map_zsmul]
      rfl
    -- Helper for k < a: barFaceAll x k has firstOut = a - 1 and same g1 at a - 1!
    -- Helper for k = a: barFaceAll x a has firstOut = a - 1 and x(a-1) * g1 at a - 1!
    have hface_k_eq : ∀ (k : Fin ((p + 1) + m + 2)), k.1 ≤ a →
        barFaceAll (n := (p + 1) + (m + 1)) (insertHTuple x.1.1 a (ι h1) gt)
            ⟨k.1, by have := k.2; omega⟩ =
          if k.1 < a then insertHTuple (barFaceAll x.1.1 k) (a - 1) (ι h1) gt
          else insertHTuple (barFaceAll x.1.1 k) (a - 1) (x.1.1 ⟨a - 1, by omega⟩ * ι h1) gt := by
      intro k hkle
      funext j
      rw [barFaceAll_apply]
      by_cases hklt : k.1 < a
      · rw [if_pos hklt]
        unfold insertHTuple
        by_cases hj1 : j.1 + 1 < k.1
        · rw [if_pos hj1, dif_pos (by simp; omega), dif_pos (by simp; omega),
            dif_pos (by omega), dif_pos (by omega), barFaceAll_apply,
            if_pos (by simp; omega)]
          rfl
        · rw [if_neg hj1]
          by_cases hj2 : j.1 + 1 = k.1
          · rw [if_pos hj2, dif_pos (by simp; omega), dif_pos (by simp; omega),
              dif_pos (by simp; omega), dif_pos (by simp; omega),
              dif_pos (by omega), dif_pos (by omega),
              barFaceAll_apply, if_neg (by simp; omega), if_pos (by simp; omega)]
            rfl
          · rw [if_neg hj2]
            by_cases hj3 : j.1 < a - 1
            · rw [dif_pos (by simp; omega), dif_pos (by simp; omega), dif_pos hj3,
                dif_pos (by omega), barFaceAll_apply,
                if_neg (by simp; omega), if_neg (by simp; omega)]
              rfl
            · rw [dif_neg (by simp; omega), dif_neg hj3]
              by_cases hj4 : j.1 = a - 1
              · rw [dif_pos (by simp; omega), dif_pos hj4]
              · rw [dif_neg (by simp; omega), dif_neg hj4]
                by_cases hj5 : j.1 = a
                · rw [dif_pos (by simp; omega), dif_pos (by omega)]
                · rw [dif_neg (by simp; omega), dif_neg (by omega), barFaceAll_apply,
                    if_neg (by simp; omega), if_neg (by simp; omega)]
                  exact congr_arg x.1.1 (Fin.ext (by simp; omega))
      · have hkeq : k.1 = a := by omega
        rw [if_neg hklt]
        unfold insertHTuple
        by_cases hj1 : j.1 < a - 1
        · rw [if_pos (by dsimp only; omega), dif_pos (by simp; omega), dif_pos (by simp; omega),
            dif_pos hj1, dif_pos (by omega), barFaceAll_apply,
            if_pos (by simp; omega)]
          rfl
        · rw [dif_neg hj1]
          by_cases hj2 : j.1 = a - 1
          · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega),
              dif_pos (by simp; omega),
              dif_pos (by simp; omega),
              dif_neg (by simp; omega), dif_pos (by simp; omega), dif_pos hj2]
            exact congr_arg (· * ι h1) (congr_arg x.1.1 (Fin.ext (by simp [hj2])))
          · rw [dif_neg hj2, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
              dif_neg (by simp; omega), dif_neg (by simp; omega)]
            by_cases hj3 : j.1 = a
            · rw [dif_pos (by simp; omega), dif_pos (by omega)]
            · rw [dif_neg (by simp; omega), dif_neg (by omega), barFaceAll_apply,
                if_neg (by simp; omega), if_neg (by simp; omega)]
              exact congr_arg x.1.1 (Fin.ext (by simp; omega))
    -- Also relate hL (mkE0LM (barFaceAll x k) c) to (-1)^a • mkE0LM (insertHTuple ...) c!
    have hhL_face : ∀ (k : Fin ((p + 1) + m + 2)), k.1 ≤ a →
        hLStep ι π hπ p m (mkE0LM ι (p + 1) m (barFaceAll x.1.1 k) c) =
          ((-1 : ℤ) ^ a) • mkE0LM ι (p + 1) (m + 1)
            (barFaceAll (insertHTuple x.1.1 a (ι h1) gt) ⟨k.1, by omega⟩) c := by
      intro k hkle
      rw [hface_k_eq k hkle]
      -- Check countOutK of barFaceAll x k is always p + 1!
      have hcnt_k : countOutK ι (barFaceAll x.1.1 k) = p + 1 := by
        have hle := countOutK_barFaceAll_le ι x.1.1 k
        -- Injection of all out-of-K indices of x into out-of-K indices of barFaceAll x k:
        -- every j with x j ∉ K has j ≥ a, so j - 1 is in barFaceAll x k and out of K!
        have hge : countOutK ι x.1.1 ≤ countOutK ι (barFaceAll x.1.1 k) := by
          unfold countOutK
          refine Finset.card_le_card_of_injOn (fun j : Fin ((p + 1) + (m + 1)) =>
              (⟨j.1 - 1, by omega⟩ : Fin ((p + 1) + m))) ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hja : a ≤ j.1 := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
            rw [barFaceAll_apply]
            rw [if_neg (by dsimp only; omega)]
            by_cases hjeq : (j.1 - 1) + 1 = k.1
            · rw [if_pos hjeq]
              have hlt_a : ((⟨j.1 - 1, by omega⟩ : Fin ((p + 1) + m)).castSucc).1 <
                  (firstOut ι x).1 := by
                dsimp only [Fin.val_castSucc, a] at *; omega
              have hmemL : x.1.1 (⟨j.1 - 1, by omega⟩ : Fin ((p + 1) + m)).castSucc ∈ ι.range :=
                mem_range_of_lt_firstOut ι x hlt_a
              have hsucc : (⟨j.1 - 1, by omega⟩ : Fin ((p + 1) + m)).succ = j := by
                ext; simp; omega
              rw [hsucc]
              intro hmul
              have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hmemL) hmul
              rw [inv_mul_cancel_left] at this
              exact hj this
            · rw [if_neg hjeq]
              have hsucc : (⟨j.1 - 1, by omega⟩ : Fin ((p + 1) + m)).succ = j := by
                ext; simp; omega
              rw [hsucc]; exact hj
          · intro i hi j hj hij
            have hia : a ≤ i.1 := Finset.min'_le _ i hi
            have hja : a ≤ j.1 := Finset.min'_le _ j hj
            have hv := congr_arg Fin.val hij
            dsimp only at hv
            ext; omega
        rw [x.2] at hle hge; omega
      by_cases hnorm_k : ∀ j, barFaceAll x.1.1 k j ≠ 1
      · let xk : E0Tuple ι (p + 1) m := ⟨⟨barFaceAll x.1.1 k, hnorm_k⟩, hcnt_k⟩
        have hfo_k : firstOut ι xk = ⟨a - 1, by omega⟩ := by
          apply firstOut_eq_of_prefix
          · intro j hj; dsimp only [xk] at hj ⊢; rw [barFaceAll_apply]
            split_ifs
            · exact mem_range_of_lt_firstOut ι x (by simp; omega)
            · exact Subgroup.mul_mem _ (mem_range_of_lt_firstOut ι x (by simp; omega))
                (mem_range_of_lt_firstOut ι x (by simp; omega))
            · exact mem_range_of_lt_firstOut ι x (by simp; omega)
          · dsimp only [xk]; rw [barFaceAll_apply, if_neg (by dsimp only; omega)]
            by_cases c2 : (a - 1) + 1 = k.1
            · rw [if_pos c2]
              have hmemL : x.1.1 (⟨a - 1, by omega⟩ : Fin ((p + 1) + m)).castSucc ∈ ι.range :=
                mem_range_of_lt_firstOut ι x (by simp; omega)
              have hsucc : (⟨a - 1, by omega⟩ : Fin ((p + 1) + m)).succ = firstOut ι x := by
                ext; simp [a]; omega
              rw [hsucc]
              intro hmul
              have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hmemL) hmul
              rw [inv_mul_cancel_left] at this; exact hg1_out this
            · rw [if_neg c2]
              have hsucc : (⟨a - 1, by omega⟩ : Fin ((p + 1) + m)).succ = firstOut ι x := by
                ext; simp [a]; omega
              rw [hsucc]; exact hg1_out
        have hmk : mkE0LM ι (p + 1) m (barFaceAll x.1.1 k) c = Finsupp.single xk c :=
          mkE0LM_of_mem ι xk c
        rw [hmk]
        simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply, hfo_k]
        have ha_sub : a - 1 + 1 = a := by omega
        rw [ha_sub]
        congr 1
        by_cases hklt : k.1 < a
        · rw [if_pos hklt]
          have hxka : xk.1.1 ⟨a - 1, by omega⟩ = g1 := by
            dsimp only [xk]
            rw [barFaceAll_apply, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
            have hsucc : (⟨a - 1, by omega⟩ : Fin ((p + 1) + m)).succ = firstOut ι x := by
              ext; simp [a]; omega
            rw [hsucc]
          rw [hxka]
        · rw [if_neg hklt]
          have hkeq : k.1 = a := by omega
          have hxka : xk.1.1 ⟨a - 1, by omega⟩ = x.1.1 ⟨a - 1, by omega⟩ * g1 := by
            dsimp only [xk]
            rw [barFaceAll_apply, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
            have hcast : (⟨a - 1, by omega⟩ : Fin ((p + 1) + m)).castSucc =
                ⟨a - 1, by omega⟩ := by ext; simp
            have hsucc : (⟨a - 1, by omega⟩ : Fin ((p + 1) + m)).succ = firstOut ι x := by
              ext; simp [a]; omega
            rw [hcast, hsucc]
          have hmemL : x.1.1 ⟨a - 1, by omega⟩ ∈ ι.range :=
            mem_range_of_lt_firstOut ι x (by dsimp only [a]; omega)
          rcases hmemL with ⟨kL, hkL⟩
          have hpiL : π (x.1.1 ⟨a - 1, by omega⟩ * g1) = π g1 := by
            rw [← hkL, map_mul,
              (by rw [← MonoidHom.mem_ker, ← hexact]; exact ⟨kL, rfl⟩ : π (ι kL) = 1),
              one_mul]
          have hprojL : ι (projK ι π hπ (x.1.1 ⟨a - 1, by omega⟩ * g1)) =
              x.1.1 ⟨a - 1, by omega⟩ * ι h1 := by
            rw [← hkL, projK_mul_left_K ι π hι hπ hexact, map_mul]
          rw [hxka, hpiL, hprojL]
      · -- barFaceAll x k has a `1` at some slot r: since x is normalized and k ≤ a,
        -- r < a - 1 (must be merging x r and x (r+1) with x r * x (r+1) = 1, hence k < a!),
        -- so insertHTuple (barFaceAll x k) (a - 1) ... STILL has `1` at slot r!
        push Not at hnorm_k
        rcases hnorm_k with ⟨r, hr⟩
        rw [mkE0LM_eq_zero_of_has_one ι _ r hr, LinearMap.zero_apply, map_zero]
        have hr_lt : r.1 < a - 1 := by
          by_contra hge
          have hbf := hr
          rw [barFaceAll_apply] at hbf
          split_ifs at hbf with c1 c2
          · exact x.1.2 _ hbf
          · -- j = a - 1, k = a: x (a - 1) * x a = 1 impossible since x (a-1) ∈ K and x a ∉ K!
            have hmemL : x.1.1 r.castSucc ∈ ι.range :=
              mem_range_of_lt_firstOut ι x (by simp; omega)
            have hsucc : r.succ = firstOut ι x := by ext; simp; omega
            rw [hsucc] at hbf
            have : x.1.1 (firstOut ι x) = (x.1.1 r.castSucc)⁻¹ := eq_inv_of_mul_eq_one_right hbf
            exact hg1_out
              (by change x.1.1 (firstOut ι x) ∈ ι.range; rw [this]; exact Subgroup.inv_mem _ hmemL)
          · exact x.1.2 _ hbf
        have hr_ins : (if k.1 < a then insertHTuple (barFaceAll x.1.1 k) (a - 1) (ι h1) gt
            else insertHTuple (barFaceAll x.1.1 k) (a - 1) (x.1.1 ⟨a - 1, by omega⟩ * ι h1) gt)
            ⟨r.1, by omega⟩ = 1 := by
          split_ifs <;>
            (unfold insertHTuple; rw [dif_pos hr_lt, dif_pos (by dsimp only; exact r.2)]; exact hr)
        rw [mkE0LM_eq_zero_of_has_one ι _ ⟨r.1, by omega⟩ hr_ins, LinearMap.zero_apply, smul_zero]
    -- Now finish Case 2 by splitting on h1 = 1 vs h1 ≠ 1!
    by_cases hh1 : h1 = 1
    · -- h1 = 1: hL x = 0; for k < a, barFaceAll (insertHTuple) k has `1` at a - 1 so vanishes;
      -- for k = a, barFaceAll (insertHTuple) a = x!
      have hhL0 : hLStep ι π hπ p (m + 1) (Finsupp.single x c) = 0 := by
        simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply]
        have h1_at_a : insertHTuple x.1.1 a (ι h1) gt ⟨a, by omega⟩ = 1 := by
          unfold insertHTuple; rw [dif_neg (by dsimp only; omega), dif_pos rfl, hh1, map_one]
        rw [mkE0LM_eq_zero_of_has_one ι _ ⟨a, by omega⟩ h1_at_a, LinearMap.zero_apply, smul_zero]
      rw [hhL0, map_zero, zero_add, hdL_x]
      rw [Finset.sum_eq_single ⟨a, by omega⟩]
      · rw [hhL_face ⟨a, by omega⟩ le_rfl, hface_k_eq ⟨a, by omega⟩ le_rfl, if_neg (lt_irrefl a),
          hh1, map_one, mul_one]
        have hgt_g1 : gt = g1 := ((projK_eq_one_iff ι π hι hπ hexact g1).mp hh1).symm
        have hback : insertHTuple (barFaceAll x.1.1 ⟨a, by omega⟩) (a - 1)
            (x.1.1 ⟨a - 1, by omega⟩) gt = x.1.1 := by
          funext j; unfold insertHTuple
          by_cases hj1 : j.1 < a - 1
          · rw [dif_pos hj1, dif_pos (by omega), barFaceAll_apply, if_pos (by simp; omega)]; rfl
          · rw [dif_neg hj1]
            by_cases hj2 : j.1 = a - 1
            · rw [dif_pos hj2]; exact congr_arg x.1.1 (Fin.ext (by simp [hj2]))
            · rw [dif_neg hj2]
              by_cases hj3 : j.1 = a
              · rw [dif_pos (by omega), hgt_g1]; exact congr_arg x.1.1 (Fin.ext (by simp [hj3, a]))
              · rw [dif_neg (by omega), barFaceAll_apply, if_neg (by simp; omega),
                  if_neg (by simp; omega)]
                exact congr_arg x.1.1 (Fin.ext (by simp; omega))
        rw [hback, mkE0LM_of_mem ι x c, smul_smul, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · intro k hk hka
        have hkle : k.1 ≤ a := (Finset.mem_filter.mp hk).2
        have hklt : k.1 < a := lt_of_le_of_ne hkle (fun h => hka (Fin.ext h))
        rw [hhL_face k hkle, hface_k_eq k hkle, if_pos hklt]
        have h1_at : insertHTuple (barFaceAll x.1.1 k) (a - 1) (ι h1) gt ⟨a - 1, by omega⟩ = 1 := by
          unfold insertHTuple; rw [dif_neg (by dsimp only; omega), dif_pos rfl, hh1, map_one]
        rw [mkE0LM_eq_zero_of_has_one ι _ ⟨a - 1, by omega⟩ h1_at, LinearMap.zero_apply,
          smul_zero, smul_zero]
      · intro h; exfalso; apply h; simp
    · -- h1 ≠ 1: dL (hL x) sums k = 0..a+1, with k = 0..a cancelling hdL_x and k = a+1 giving +x!
      have hih1_ne1 : ι h1 ≠ 1 := fun h => hh1 (hι (h.trans (map_one ι).symm))
      have hnorm_ins : ∀ i, insertHTuple x.1.1 a (ι h1) gt i ≠ 1 := by
        intro i; unfold insertHTuple; split_ifs
        · exact x.1.2 _
        · omega
        · exact hih1_ne1
        · exact hgt_ne1
        · exact x.1.2 _
      have hcnt_ins := countOutK_insertHTuple ι x h1 gt hgt_out
      let xins : E0Tuple ι (p + 1) (m + 2) :=
        ⟨⟨insertHTuple x.1.1 a (ι h1) gt, hnorm_ins⟩, hcnt_ins⟩
      have hfo_ins : (firstOut ι xins).1 = a + 1 := by
        have := firstOut_insertHTuple ι x h1 gt hgt_out hnorm_ins
        exact congr_arg Fin.val this
      have hhL : hLStep ι π hπ p (m + 1) (Finsupp.single x c) =
          ((-1 : ℤ) ^ (a + 1)) • Finsupp.single xins c := by
        simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply]
        rw [mkE0LM_of_mem ι xins c]
      rw [hhL, map_zsmul, hdL_x]
      simp only [dLStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, hfo_ins,
        Finset.smul_sum]
      -- Split filter (k ≤ a + 1) into {a + 1} and (k ≤ a)
      let Sa1 : Finset (Fin ((p + 1) + (m + 1) + 2)) :=
        Finset.univ.filter fun k => k.1 ≤ a + 1
      let Sa : Finset (Fin ((p + 1) + (m + 1) + 2)) :=
        Finset.univ.filter fun k => k.1 ≤ a
      have hmem_a1 : (⟨a + 1, by omega⟩ : Fin ((p + 1) + (m + 1) + 2)) ∈ Sa1 := by
        simp [Sa1]
      have herase : Sa1.erase ⟨a + 1, by omega⟩ = Sa := by
        ext k; simp only [Sa1, Sa, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hle⟩
          have : k.1 ≠ a + 1 := fun h => hne (Fin.ext h)
          omega
        · intro hle
          exact ⟨fun h => by have := congr_arg Fin.val h; dsimp only at this; omega, by omega⟩
      rw [show (Finset.univ.filter fun k : Fin ((p + 1) + (m + 1) + 2) => k.1 ≤ a + 1) = Sa1
            from rfl,
        ← Finset.add_sum_erase _ _ hmem_a1, herase]
      have htop : ((-1 : ℤ) ^ (a + 1)) • ((-1 : ℤ) ^ (a + 1)) •
          mkE0LM ι (p + 1) (m + 1)
            (barFaceAll (n := (p + 1) + (m + 1)) xins.1.1 ⟨a + 1, by omega⟩) c =
          Finsupp.single x c := by
        rw [show barFaceAll (n := (p + 1) + (m + 1)) xins.1.1 ⟨a + 1, by omega⟩ = x.1.1
              from hface_a1,
          mkE0LM_of_mem ι x c, smul_smul, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [htop]
      have hcancel : (∑ k ∈ Sa, ((-1 : ℤ) ^ (a + 1)) • ((-1 : ℤ) ^ k.1) •
            mkE0LM ι (p + 1) (m + 1) (barFaceAll xins.1.1 k) c) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin ((p + 1) + m + 2) => k.1 ≤ a),
            ((-1 : ℤ) ^ k.1) •
              hLStep ι π hπ p m (mkE0LM ι (p + 1) m (barFaceAll x.1.1 k) c)) = 0 := by
        have hbij : (∑ k ∈ Sa, ((-1 : ℤ) ^ (a + 1)) • ((-1 : ℤ) ^ k.1) •
              mkE0LM ι (p + 1) (m + 1) (barFaceAll xins.1.1 k) c) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin ((p + 1) + m + 2) => k.1 ≤ a),
              ((-1 : ℤ) ^ (a + 1)) • ((-1 : ℤ) ^ k.1) •
                mkE0LM ι (p + 1) (m + 1) (barFaceAll xins.1.1 ⟨k.1, by omega⟩) c := by
          symm
          refine Finset.sum_nbij' (fun k => ⟨k.1, by omega⟩)
            (fun k => ⟨k.1 % ((p + 1) + m + 2), Nat.mod_lt _ (by omega)⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
          · intro k hk
            simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have hlt : k.1 < (p + 1) + m + 2 := by have := firstOut_le_q ι x; omega
            rw [Nat.mod_eq_of_lt hlt]; exact hk
          · intro k _; ext; simp [Nat.mod_eq_of_lt k.2]
          · intro k hk
            simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hlt : k.1 < (p + 1) + m + 2 := by have := firstOut_le_q ι x; omega
            ext; simp [Nat.mod_eq_of_lt hlt]
          · intro _ _; rfl
        rw [hbij, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkle : k.1 ≤ a := (Finset.mem_filter.mp hk).2
        rw [hhL_face k hkle, smul_smul, smul_smul]
        let T := mkE0LM ι (p + 1) (m + 1)
          (barFaceAll (n := (p + 1) + (m + 1)) (insertHTuple x.1.1 a (ι h1) gt)
            ⟨k.1, by have := k.2; omega⟩) c
        change ((-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ k.1) • T +
            ((-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ a) • T = 0
        rw [← add_smul]
        have hsign : (-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ k.1 + (-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ a = 0 := by
          rw [pow_succ]; ring
        rw [hsign, zero_smul]
      rw [add_assoc, hcancel, add_zero]

include hexact in
lemma peel_nilp (p q : ℕ) :
    ((hLStep ι π hπ p q).comp (dRStep ι p q)) ^ (q + 2) = 0 := by
  have hstep : ∀ (r : ℕ) (v : E0Chain ι (p + 1) (q + 1)) (y : E0Tuple ι (p + 1) (q + 1)),
      y ∈ ((((hLStep ι π hπ p q).comp (dRStep ι p q)) ^ r) v).support →
      r ≤ (firstOut ι y).1 := by
    intro r
    induction r with
    | zero => intro _ _ _; omega
    | succ r ih =>
      intro v y hy
      rw [pow_succ', Module.End.mul_apply] at hy
      set w := (((hLStep ι π hπ p q).comp (dRStep ι p q)) ^ r) v
      change y ∈ (hLStep ι π hπ p q (dRStep ι p q w)).support at hy
      rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, map_sum] at hy
      have hne := Finsupp.mem_support_iff.mp hy
      obtain ⟨x, hx, hxy⟩ : ∃ x ∈ w.support,
          y ∈ (hLStep ι π hπ p q (dRStep ι p q (Finsupp.single x (w x)))).support := by
        by_contra hall; push Not at hall; apply hne
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun x hx => Finsupp.notMem_support_iff.mp (hall x hx)
      set u := dRStep ι p q (Finsupp.single x (w x))
      rw [← Finsupp.sum_single u, Finsupp.sum, map_sum] at hxy
      have hne2 := Finsupp.mem_support_iff.mp hxy
      obtain ⟨z, hz, hzy⟩ : ∃ z ∈ u.support,
          y ∈ (hLStep ι π hπ p q (Finsupp.single z (u z))).support := by
        by_contra hall; push Not at hall; apply hne2
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun z hz => Finsupp.notMem_support_iff.mp (hall z hz)
      have h1 := ih v x hx
      have h2 := dRStep_firstOut ι x (w x) z hz
      have h3 := hLStep_firstOut ι π hπ hexact z (u z) y hzy
      omega
  apply LinearMap.ext; intro v
  ext y
  rw [LinearMap.zero_apply, Finsupp.zero_apply]
  refine Finsupp.notMem_support_iff.mp fun hy => ?_
  have h1 := hstep (q + 2) v y hy
  have h2 := firstOut_le_q ι y
  omega

/-- Bundled `BPLData` peeling one non-`K` entry from `E0Chain ι (p + 1)` to `PeelTarget ι Q p`. -/
noncomputable def peelBPL (p : ℕ) :
    BPLData (E0Chain ι (p + 1)) (PeelTarget ι Q p) where
  dL := dLStep ι p
  dR := dRStep ι p
  dB := dBStep ι Q p
  eps := epsStep ι π hexact p
  iota0 := iota0Step ι π hπ hexact p
  hL := hLStep ι π hπ p
  dR_dR := fun q => (dRStep_comp_dRStep_and_anti ι p q).1
  dL_dR_add_dR_dL := fun q => (dRStep_comp_dRStep_and_anti ι p q).2
  eps_dR := epsStep_comp_dRStep ι π hexact p
  dL_iota0 := dLStep_comp_iota0Step ι π hπ hexact p
  eps_iota0 := epsStep_comp_iota0Step ι π hπ hexact p
  eps_hL := epsStep_comp_hLStep ι π hπ hexact p
  homotopy_zero := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
    simpa [LinearMap.comp_apply, Finsupp.lsingle_apply] using
      peel_homotopy_on_single ι π hι hπ hexact p 0 x c
  homotopy_succ := fun q => by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
    simpa [LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply] using
      peel_homotopy_on_single ι π hι hπ hexact p (q + 1) x c
  nilp := peel_nilp ι π hπ hexact p

/-! #### Part 4C: Iterated Retraction (`epsTot`, `etaTot`, `HTot`) -/

lemma epsStep_comp_dLStep (p q : ℕ) :
    (epsStep ι π hexact p q).comp (dLStep ι p q) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply]
  by_cases ha0 : (firstOut ι x).1 = 0
  · have hd0 : dLStep ι p q (Finsupp.single x c) = 0 := by
      ext y; rw [Finsupp.zero_apply]
      exact Finsupp.notMem_support_iff.mp fun hy => by
        have := (dLStep_firstOut ι x c y hy).1; omega
    rw [hd0, map_zero]
  · by_cases ha1 : (firstOut ι x).1 = 1
    · -- Only k = 0 and k = 1 appear in dLStep, and they cancel under epsStep since x 0 ∈ K!
      simp only [dLStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, ha1,
        map_sum, map_zsmul]
      have hset : (Finset.univ.filter fun k : Fin ((p + 1) + q + 2) => k.1 ≤ 1) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hne01 : (⟨0, by omega⟩ : Fin ((p + 1) + q + 2)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; simp at this
      rw [hset, Finset.sum_pair hne01]
      simp only [pow_zero, one_smul, pow_one, neg_one_smul]
      have hx0 : x.1.1 ⟨0, by omega⟩ ∈ ι.range :=
        mem_range_of_lt_firstOut ι x (by dsimp only; omega)
      have hx1 : x.1.1 ⟨1, by omega⟩ ∉ ι.range := by
        have hf1 : firstOut ι x = ⟨1, by omega⟩ := Fin.ext ha1
        rw [← hf1]; exact firstOut_not_mem ι x
      have hprod_out : x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩ ∉ ι.range := by
        intro hmul
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hx0) hmul
        rw [inv_mul_cancel_left] at this; exact hx1 this
      have hprod_ne1 : x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩ ≠ 1 := fun h =>
        hprod_out (by rw [h]; exact Subgroup.one_mem _)
      have hpi0 : π (x.1.1 ⟨0, by omega⟩) = 1 := by
        rw [← MonoidHom.mem_ker, ← hexact]; exact hx0
      have hpi_eq : π (x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩) =
          π (x.1.1 ⟨1, by omega⟩) := by
        rw [map_mul, hpi0, one_mul]
      let f0 : Fin ((p + 1) + q) → G := barFaceAll (n := (p + 1) + q) x.1.1 ⟨0, by omega⟩
      let f1 : Fin ((p + 1) + q) → G := barFaceAll (n := (p + 1) + q) x.1.1 ⟨1, by omega⟩
      have hf0_head : f0 ⟨0, by omega⟩ = x.1.1 ⟨1, by omega⟩ := by
        dsimp only [f0]; rw [barFaceAll_apply, if_neg (by dsimp only; omega),
          if_neg (by dsimp only; omega)]; rfl
      have hf1_head : f1 ⟨0, by omega⟩ = x.1.1 ⟨0, by omega⟩ * x.1.1 ⟨1, by omega⟩ := by
        dsimp only [f1]; rw [barFaceAll_apply, if_neg (by dsimp only; omega), if_pos rfl]; rfl
      have htail_eq : tailTuple (p := p) (q := q) f0 = tailTuple (p := p) (q := q) f1 := by
        funext j; unfold tailTuple f0 f1
        rw [barFaceAll_apply, barFaceAll_apply,
          if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
      have hnorm0 : ∀ i : Fin ((p + 1) + q), f0 i ≠ 1 := by
        intro i; dsimp only [f0]; rw [barFaceAll_apply, if_neg (by dsimp only; omega),
          if_neg (by dsimp only; omega)]; exact x.1.2 _
      have hnorm1 : ∀ i : Fin ((p + 1) + q), f1 i ≠ 1 := by
        intro i
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hf1_head]; exact hprod_ne1
        · have : f1 i = tailTuple (p := p) (q := q) f1 ⟨i.1 - 1, by omega⟩ := by
            unfold tailTuple; exact congr_arg f1 (Fin.ext (by simp; omega))
          rw [this, ← htail_eq]; exact hnorm0 _
      have hcnt0 : countOutK ι f0 = p + 1 := by
        have hc := countOutK_consTuple (p := p) (q := q + 1) ι (x.1.1 ⟨0, by omega⟩)
          (tailTuple (p := p) (q := q + 1) x.1.1)
        rw [consTuple_head_tail, x.2, if_neg (not_not.mpr hx0), zero_add] at hc
        have hbij : countOutK ι f0 = countOutK ι (tailTuple (p := p) (q := q + 1) x.1.1) := by
          unfold countOutK
          refine Finset.card_bij (fun j _ => (⟨j.1, by omega⟩ : Fin (p + (q + 1)))) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            dsimp only [f0] at hj
            rw [barFaceAll_apply, if_neg (by dsimp only; omega),
              if_neg (by dsimp only; omega)] at hj
            exact hj
          · intro a _ b _ hab; have hv := congr_arg Fin.val hab; exact Fin.ext hv
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1, by omega⟩, ?_, by ext; simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [f0]
            rw [barFaceAll_apply, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
            exact hj
        rw [hbij, ← hc]
      have hcnt1 : countOutK ι f1 = p + 1 := by
        have hc0 := countOutK_consTuple ι (f0 ⟨0, by omega⟩) (tailTuple (p := p) (q := q) f0)
        have hc1 := countOutK_consTuple ι (f1 ⟨0, by omega⟩) (tailTuple (p := p) (q := q) f1)
        rw [consTuple_head_tail, hf0_head, if_pos hx1, hcnt0] at hc0
        rw [consTuple_head_tail, hf1_head, if_pos hprod_out, ← htail_eq] at hc1
        omega
      let x0 : E0Tuple ι (p + 1) q := ⟨⟨f0, hnorm0⟩, hcnt0⟩
      let x1 : E0Tuple ι (p + 1) q := ⟨⟨f1, hnorm1⟩, hcnt1⟩
      have hfo0 : (firstOut ι x0).1 = 0 := by
        have := firstOut_eq_of_prefix ι x0 ⟨0, by omega⟩ (fun _ hj => by simp at hj)
          (by change f0 ⟨0, by omega⟩ ∉ ι.range; rw [hf0_head]; exact hx1)
        exact congr_arg Fin.val this
      have hfo1 : (firstOut ι x1).1 = 0 := by
        have := firstOut_eq_of_prefix ι x1 ⟨0, by omega⟩ (fun _ hj => by simp at hj)
          (by change f1 ⟨0, by omega⟩ ∉ ι.range; rw [hf1_head]; exact hprod_out)
        exact congr_arg Fin.val this
      change epsStep ι π hexact p q (mkE0LM ι (p + 1) q f0 c) +
          -(epsStep ι π hexact p q (mkE0LM ι (p + 1) q f1 c)) = 0
      rw [mkE0LM_of_mem ι x0 c, mkE0LM_of_mem ι x1 c]
      have heq_eps : epsStep ι π hexact p q (Finsupp.single x0 c) =
          epsStep ι π hexact p q (Finsupp.single x1 c) := by
        simp only [epsStep, Finsupp.lsum_single]
        rw [dif_pos hfo0, dif_pos hfo1, Finsupp.lsingle_apply, Finsupp.lsingle_apply]
        congr 1
        ext
        · show π (f0 ⟨0, by omega⟩) = π (f1 ⟨0, by omega⟩)
          rw [hf0_head, hf1_head, hpi_eq]
        · exact congr_fun htail_eq _
      rw [heq_eps, add_neg_cancel]
    · -- firstOut x ≥ 2: every y in dLStep x has firstOut y = firstOut x - 1 ≥ 1, killed by epsStep!
      rw [← Finsupp.sum_single (dLStep ι p q (Finsupp.single x c)), Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hfo := (dLStep_firstOut ι x c y hy).2
      simp only [epsStep, Finsupp.lsum_single]
      rw [dif_neg (by omega), LinearMap.zero_apply]

lemma epsStep_comp_d0 (p q : ℕ) :
    (epsStep ι π hexact p q).comp (d0 ι (p + 1) q) =
      (dBStep ι Q p q).comp (epsStep ι π hexact p (q + 1)) := by
  rw [← dLStep_add_dRStep ι p q, LinearMap.comp_add, epsStep_comp_dLStep, zero_add,
    epsStep_comp_dRStep]

lemma peelBPL_d_eq_d0 (p q : ℕ) :
    (peelBPL ι π hι hπ hexact p).d q = d0 ι (p + 1) q :=
  dLStep_add_dRStep ι p q

/-- Lift a linear map `L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)` trivially along `QNonOne Q`. -/
noncomputable def liftQ {α β : Type u} (L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) :
    ((QNonOne Q × α) →₀ ℤ) →ₗ[ℤ] ((QNonOne Q × β) →₀ ℤ) :=
  Finsupp.lsum ℤ fun pair =>
    (Finsupp.lmapDomain ℤ ℤ (fun b => (pair.1, b))).comp (L.comp (Finsupp.lsingle pair.2))

lemma liftQ_single {α β : Type u} (L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (u : QNonOne Q) (a : α) (c : ℤ) :
    liftQ (Q := Q) L (Finsupp.single (u, a) c) =
      Finsupp.mapDomain (fun b => (u, b)) (L (Finsupp.single a c)) := by
  simp [liftQ]

lemma liftQ_id {α : Type u} :
    liftQ (Q := Q) (LinearMap.id : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun pair => LinearMap.ext fun c => ?_
  simp [liftQ, Finsupp.mapDomain_single]

lemma liftQ_comp {α β γ : Type u} (L₁ : (β →₀ ℤ) →ₗ[ℤ] (γ →₀ ℤ))
    (L₂ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) :
    (liftQ (Q := Q) L₁).comp (liftQ (Q := Q) L₂) = liftQ (Q := Q) (L₁.comp L₂) := by
  refine Finsupp.lhom_ext' fun ⟨u, a⟩ => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, liftQ_single]
  have hmap : ∀ (v : β →₀ ℤ),
      liftQ (Q := Q) L₁ (Finsupp.mapDomain (fun b => (u, b)) v) =
        Finsupp.mapDomain (fun g => (u, g)) (L₁ v) := by
    intro v
    refine Finsupp.induction_linear v (by simp)
      (fun x y hx hy => by
        rw [Finsupp.mapDomain_add, map_add, hx, hy, map_add, Finsupp.mapDomain_add])
      (fun b d => by rw [Finsupp.mapDomain_single, liftQ_single])
  exact hmap (L₂ (Finsupp.single a c))

lemma liftQ_add {α β : Type u} (L₁ L₂ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) :
    liftQ (Q := Q) (L₁ + L₂) = liftQ (Q := Q) L₁ + liftQ (Q := Q) L₂ := by
  refine Finsupp.lhom_ext' fun ⟨u, a⟩ => LinearMap.ext fun c => ?_
  change liftQ (Q := Q) (L₁ + L₂) (Finsupp.single (u, a) c) =
    liftQ (Q := Q) L₁ (Finsupp.single (u, a) c) + liftQ (Q := Q) L₂ (Finsupp.single (u, a) c)
  rw [liftQ_single, liftQ_single, liftQ_single, LinearMap.add_apply, Finsupp.mapDomain_add]

lemma liftQ_sub {α β : Type u} (L₁ L₂ : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) :
    liftQ (Q := Q) (L₁ - L₂) = liftQ (Q := Q) L₁ - liftQ (Q := Q) L₂ := by
  refine Finsupp.lhom_ext' fun ⟨u, a⟩ => LinearMap.ext fun c => ?_
  change liftQ (Q := Q) (L₁ - L₂) (Finsupp.single (u, a) c) =
    liftQ (Q := Q) L₁ (Finsupp.single (u, a) c) - liftQ (Q := Q) L₂ (Finsupp.single (u, a) c)
  rw [liftQ_single, liftQ_single, liftQ_single, LinearMap.sub_apply, Finsupp.mapDomain_sub]

lemma liftQ_neg {α β : Type u} (L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) :
    liftQ (Q := Q) (-L) = -liftQ (Q := Q) L := by
  refine Finsupp.lhom_ext' fun ⟨u, a⟩ => LinearMap.ext fun c => ?_
  change liftQ (Q := Q) (-L) (Finsupp.single (u, a) c) =
    -(liftQ (Q := Q) L (Finsupp.single (u, a) c))
  rw [liftQ_single, liftQ_single, LinearMap.neg_apply]
  exact map_neg (Finsupp.lmapDomain ℤ ℤ (fun b => (u, b))) (L (Finsupp.single a c))

lemma liftQ_smul {α β : Type u} (r : ℤ) (L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) :
    liftQ (Q := Q) (r • L) = r • liftQ (Q := Q) L := by
  refine Finsupp.lhom_ext' fun ⟨u, a⟩ => LinearMap.ext fun c => ?_
  change liftQ (Q := Q) (r • L) (Finsupp.single (u, a) c) =
    r • liftQ (Q := Q) L (Finsupp.single (u, a) c)
  rw [liftQ_single, liftQ_single, LinearMap.smul_apply, Finsupp.mapDomain_smul]

lemma dBStep_eq_neg_liftQ (p q : ℕ) :
    dBStep ι Q p q = -liftQ (Q := Q) (d0 ι p q) := by
  refine Finsupp.lhom_ext' fun pair => LinearMap.ext fun c => ?_
  simp [dBStep, liftQ]

/-- Target chain group `(NormTuple Q p × NormTuple K q) →₀ ℤ` after peeling all `p` entries. -/
abbrev PairChain (Q K : Type u) [One Q] [One K] (p q : ℕ) : Type u :=
  (NormTuple Q p × NormTuple K q) →₀ ℤ

/-- Vertical differential `id ⊗ barDiff K q` on `PairChain Q K p`. -/
noncomputable def dPair (Q K : Type u) [One Q] [Group K] (p q : ℕ) :
    PairChain Q K p (q + 1) →ₗ[ℤ] PairChain Q K p q :=
  Finsupp.lsum ℤ fun pair =>
    (Finsupp.lmapDomain ℤ ℤ (fun ks => (pair.1, ks))).comp
      ((barDiff K q).comp (Finsupp.lsingle pair.2))

/-- Unique empty normalized `0`-tuple. -/
def emptyNormTuple (Γ : Type u) [One Γ] : NormTuple Γ 0 :=
  ⟨Fin.elim0, fun i => i.elim0⟩

lemma eq_emptyNormTuple {Γ : Type u} [One Γ] (x : NormTuple Γ 0) :
    x = emptyNormTuple Γ := by
  ext i; exact i.elim0

def consQTuple {p : ℕ} (u : QNonOne Q) (qs : NormTuple Q p) : NormTuple Q (p + 1) :=
  ⟨fun i => if _h : i.1 = 0 then u.1 else qs.1 ⟨i.1 - 1, by omega⟩, by
    intro i; dsimp only; split_ifs
    · exact u.2
    · exact qs.2 _⟩

def splitQTuple {p : ℕ} (qs : NormTuple Q (p + 1)) : QNonOne Q × NormTuple Q p :=
  (⟨qs.1 ⟨0, by omega⟩, qs.2 _⟩, ⟨fun i => qs.1 ⟨i.1 + 1, by omega⟩, fun i => qs.2 _⟩)

lemma splitQTuple_consQTuple {p : ℕ} (u : QNonOne Q) (qs : NormTuple Q p) :
    splitQTuple (consQTuple u qs) = (u, qs) := by
  ext
  · simp [splitQTuple, consQTuple]
  · simp [splitQTuple, consQTuple]

lemma consQTuple_splitQTuple {p : ℕ} (qs : NormTuple Q (p + 1)) :
    consQTuple (splitQTuple qs).1 (splitQTuple qs).2 = qs := by
  ext i
  unfold consQTuple splitQTuple
  dsimp only
  by_cases hi : i.1 = 0
  · rw [dif_pos hi]; exact congr_arg qs.1 (Fin.ext hi.symm)
  · rw [dif_neg hi]; exact congr_arg qs.1 (Fin.ext (by simp; omega))

noncomputable def pairConsEquiv (p q : ℕ) :
    ((QNonOne Q × (NormTuple Q p × NormTuple K q)) →₀ ℤ) ≃ₗ[ℤ] PairChain Q K (p + 1) q :=
  { toLinearMap := Finsupp.lmapDomain ℤ ℤ fun t => (consQTuple t.1 t.2.1, t.2.2)
    invFun := Finsupp.lmapDomain ℤ ℤ fun t => ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2))
    left_inv := fun v => by
      have h : (Finsupp.lmapDomain ℤ ℤ (fun t : NormTuple Q (p + 1) × NormTuple K q =>
            ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2)))).comp
          (Finsupp.lmapDomain ℤ ℤ (fun t : QNonOne Q × (NormTuple Q p × NormTuple K q) =>
            (consQTuple t.1 t.2.1, t.2.2))) = LinearMap.id := by
        refine Finsupp.lhom_ext' fun ⟨u, qs, ks⟩ => LinearMap.ext fun c => ?_
        simp [Finsupp.mapDomain_single, splitQTuple_consQTuple]
      exact congr_arg (fun L => L v) h
    right_inv := fun v => by
      have h : (Finsupp.lmapDomain ℤ ℤ (fun t : QNonOne Q × (NormTuple Q p × NormTuple K q) =>
            (consQTuple t.1 t.2.1, t.2.2))).comp
          (Finsupp.lmapDomain ℤ ℤ (fun t : NormTuple Q (p + 1) × NormTuple K q =>
            ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2)))) = LinearMap.id := by
        refine Finsupp.lhom_ext' fun ⟨qs, ks⟩ => LinearMap.ext fun c => ?_
        simp [Finsupp.mapDomain_single, consQTuple_splitQTuple]
      exact congr_arg (fun L => L v) h }

lemma pairConsEquiv_comm_dPair (p q : ℕ) :
    (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp (liftQ (Q := Q) (dPair Q K p q)) =
      (dPair Q K (p + 1) q).comp (pairConsEquiv (Q := Q) (K := K) p (q + 1)).toLinearMap := by
  refine Finsupp.lhom_ext' fun ⟨u, qs, ks⟩ => LinearMap.ext fun c => ?_
  change Finsupp.mapDomain (fun t => (consQTuple t.1 t.2.1, t.2.2))
      (liftQ (Q := Q) (dPair Q K p q) (Finsupp.single (u, (qs, ks)) c)) =
    dPair Q K (p + 1) q
      (Finsupp.mapDomain (fun t => (consQTuple t.1 t.2.1, t.2.2)) (Finsupp.single (u, (qs, ks)) c))
  rw [liftQ_single, Finsupp.mapDomain_single]
  simp only [dPair, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

lemma dPair_comm_pairConsEquiv_symm (p q : ℕ) :
    (liftQ (Q := Q) (dPair Q K p q)).comp
        (pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm.toLinearMap =
      (pairConsEquiv (Q := Q) (K := K) p q).symm.toLinearMap.comp (dPair Q K (p + 1) q) := by
  refine Finsupp.lhom_ext' fun ⟨qs, ks⟩ => LinearMap.ext fun c => ?_
  change liftQ (Q := Q) (dPair Q K p q)
      (Finsupp.mapDomain (fun t => ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2)))
        (Finsupp.single (qs, ks) c)) =
    Finsupp.mapDomain (fun t => ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2)))
      (dPair Q K (p + 1) q (Finsupp.single (qs, ks) c))
  rw [Finsupp.mapDomain_single, liftQ_single]
  simp only [dPair, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-! #### Base `p = 0`: isomorphism `E0Chain ι 0 q ≃ₗ[ℤ] BarChain K q` -/

lemma mem_range_of_e0Zero {q : ℕ} (x : E0Tuple ι 0 q) (j : Fin (0 + q)) :
    x.1.1 j ∈ ι.range := by
  by_contra hnot
  have hpos : 0 < countOutK ι x.1.1 :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
  rw [x.2] at hpos; omega

noncomputable def e0ZeroTupleToK {q : ℕ} (x : E0Tuple ι 0 q) : NormTuple K q :=
  ⟨fun j => Function.invFun ι (x.1.1 ⟨j.1, by omega⟩), by
    intro j h1
    dsimp only at h1
    rcases mem_range_of_e0Zero ι x ⟨j.1, by omega⟩ with ⟨k, hk⟩
    have hkeq : Function.invFun ι (x.1.1 ⟨j.1, by omega⟩) = k := by
      rw [← hk, Function.leftInverse_invFun hι]
    rw [hkeq] at h1
    subst h1
    exact x.1.2 ⟨j.1, by omega⟩ (hk.symm.trans (map_one ι))⟩

noncomputable def kTupleToE0Zero {q : ℕ} (ks : NormTuple K q) : E0Tuple ι 0 q :=
  ⟨⟨fun j => ι (ks.1 ⟨j.1, by omega⟩), fun j h =>
      ks.2 ⟨j.1, by omega⟩ (hι (h.trans (map_one ι).symm))⟩, by
    unfold countOutK
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hnot; exact hnot ⟨ks.1 ⟨j.1, by omega⟩, rfl⟩⟩

lemma ι_e0ZeroTupleToK {q : ℕ} (x : E0Tuple ι 0 q) (j : Fin q) :
    ι ((e0ZeroTupleToK ι hι x).1 j) = x.1.1 ⟨j.1, by omega⟩ := by
  rcases mem_range_of_e0Zero ι x ⟨j.1, by omega⟩ with ⟨k, hk⟩
  dsimp only [e0ZeroTupleToK]
  rw [← hk, Function.leftInverse_invFun hι]

lemma e0ZeroTupleToK_kTupleToE0Zero {q : ℕ} (ks : NormTuple K q) :
    e0ZeroTupleToK ι hι (kTupleToE0Zero ι hι ks) = ks := by
  ext j; dsimp only [e0ZeroTupleToK, kTupleToE0Zero]
  exact Function.leftInverse_invFun hι _

lemma kTupleToE0Zero_e0ZeroTupleToK {q : ℕ} (x : E0Tuple ι 0 q) :
    kTupleToE0Zero ι hι (e0ZeroTupleToK ι hι x) = x := by
  ext j; dsimp only [kTupleToE0Zero]
  exact ι_e0ZeroTupleToK ι hι x ⟨j.1, by omega⟩

noncomputable def e0ZeroToK (q : ℕ) : E0Chain ι 0 q →ₗ[ℤ] BarChain K q :=
  Finsupp.lmapDomain ℤ ℤ (e0ZeroTupleToK ι hι)

noncomputable def kToE0Zero (q : ℕ) : BarChain K q →ₗ[ℤ] E0Chain ι 0 q :=
  Finsupp.lmapDomain ℤ ℤ (kTupleToE0Zero ι hι)

lemma e0ZeroToK_comp_kToE0Zero (q : ℕ) :
    (e0ZeroToK ι hι q).comp (kToE0Zero ι hι q) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun ks => LinearMap.ext fun c => ?_
  simp [e0ZeroToK, kToE0Zero, Finsupp.mapDomain_single, e0ZeroTupleToK_kTupleToE0Zero]

lemma kToE0Zero_comp_e0ZeroToK (q : ℕ) :
    (kToE0Zero ι hι q).comp (e0ZeroToK ι hι q) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
  simp [e0ZeroToK, kToE0Zero, Finsupp.mapDomain_single, kTupleToE0Zero_e0ZeroTupleToK]

lemma d0_comp_kToE0Zero (q : ℕ) :
    (d0 ι 0 q).comp (kToE0Zero ι hι (q + 1)) =
      (kToE0Zero ι hι q).comp (barDiff K q) := by
  refine Finsupp.lhom_ext' fun ks => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, kToE0Zero, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, d0_single]
  rw [barDiff, barDiffCoeff_eq_sum_barFaceAll, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_nbij' (fun k => ⟨k.1, by have := k.2; omega⟩)
    (fun k => ⟨k.1, by have := k.2; omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => by ext; simp) (fun _ _ => by ext; simp) ?_
  intro k _
  have hact : barActAll (1 : K →* Module.End ℤ ℤ) ks.1 ⟨k.1, by have := k.2; omega⟩ c = c := by
    unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
  rw [hact, Finsupp.mapDomain_smul]
  dsimp only
  congr 1
  let yK : Fin q → K := barFaceAll ks.1 ⟨k.1, by have := k.2; omega⟩
  let yG : Fin (0 + q) → G := barFaceAll (n := 0 + q) (kTupleToE0Zero ι hι ks).1.1 k
  have hyG : ∀ j : Fin (0 + q), yG j = ι (yK ⟨j.1, by omega⟩) := by
    intro j
    dsimp only [yG, yK, kTupleToE0Zero]
    rw [barFaceAll_apply, barFaceAll_apply]
    dsimp only [Fin.val_mk]
    by_cases c1 : j.1 + 1 < k.1
    · rw [if_pos c1, if_pos c1]; rfl
    · rw [if_neg c1, if_neg c1]
      by_cases c2 : j.1 + 1 = k.1
      · rw [if_pos c2, if_pos c2, map_mul]; rfl
      · rw [if_neg c2, if_neg c2]; rfl
  have hcnt : countOutK ι yG = 0 := by
    unfold countOutK
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hnot; exact hnot ⟨yK ⟨j.1, by omega⟩, (hyG j).symm⟩
  have hnorm_iff : (∀ j : Fin (0 + q), yG j ≠ 1) ↔ (∀ j : Fin q, yK j ≠ 1) := by
    constructor
    · intro h j hj
      exact h ⟨j.1, by omega⟩ ((hyG ⟨j.1, by omega⟩).trans (by rw [hj, map_one]))
    · intro h j hj
      exact h ⟨j.1, by omega⟩ (hι (((hyG j).symm.trans hj).trans (map_one ι).symm))
  change mkE0LM ι 0 q yG c = Finsupp.mapDomain (kTupleToE0Zero ι hι) (mkBarCoeffLM yK c)
  unfold mkE0LM mkBarCoeffLM
  by_cases hK : ∀ j : Fin q, yK j ≠ 1
  · have hG : (∀ j : Fin (0 + q), yG j ≠ 1) ∧ countOutK ι yG = 0 := ⟨hnorm_iff.mpr hK, hcnt⟩
    rw [dif_pos hG, dif_pos hK, Finsupp.lsingle_apply, Finsupp.lsingle_apply,
      Finsupp.mapDomain_single]
    congr 1; ext j; exact hyG j
  · have hG : ¬ ((∀ j : Fin (0 + q), yG j ≠ 1) ∧ countOutK ι yG = 0) :=
      fun h => hK (hnorm_iff.mp h.1)
    rw [dif_neg hG, dif_neg hK, LinearMap.zero_apply, LinearMap.zero_apply, Finsupp.mapDomain_zero]

lemma e0ZeroToK_comp_d0 (q : ℕ) :
    (e0ZeroToK ι hι q).comp (d0 ι 0 q) =
      (barDiff K q).comp (e0ZeroToK ι hι (q + 1)) := by
  calc (e0ZeroToK ι hι q).comp (d0 ι 0 q)
      = ((e0ZeroToK ι hι q).comp (d0 ι 0 q)).comp
          ((kToE0Zero ι hι (q + 1)).comp (e0ZeroToK ι hι (q + 1))) := by
            rw [kToE0Zero_comp_e0ZeroToK, LinearMap.comp_id]
    _ = ((e0ZeroToK ι hι q).comp ((d0 ι 0 q).comp (kToE0Zero ι hι (q + 1)))).comp
          (e0ZeroToK ι hι (q + 1)) := rfl
    _ = (((e0ZeroToK ι hι q).comp (kToE0Zero ι hι q)).comp (barDiff K q)).comp
          (e0ZeroToK ι hι (q + 1)) := by rw [d0_comp_kToE0Zero]; rfl
    _ = (barDiff K q).comp (e0ZeroToK ι hι (q + 1)) := by
          rw [e0ZeroToK_comp_kToE0Zero, LinearMap.id_comp]

/-! #### Recursive `epsTot`, `etaTot`, `HTot` and Retraction Equations -/

noncomputable def epsTot : (p q : ℕ) → E0Chain ι p q →ₗ[ℤ] PairChain Q K p q
  | 0, q =>
      (Finsupp.lmapDomain ℤ ℤ (fun ks => (emptyNormTuple Q, ks))).comp (e0ZeroToK ι hι q)
  | p + 1, q =>
      (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
        ((liftQ (Q := Q) (epsTot p q)).comp (epsStep ι π hexact p q))

noncomputable def etaTot : (p q : ℕ) → PairChain Q K p q →ₗ[ℤ] E0Chain ι p q
  | 0, q =>
      (kToE0Zero ι hι q).comp (Finsupp.lmapDomain ℤ ℤ Prod.snd)
  | p + 1, q =>
      ((peelBPL ι π hι hπ hexact p).eta q).comp
        ((liftQ (Q := Q) (etaTot p q)).comp (pairConsEquiv (Q := Q) (K := K) p q).symm.toLinearMap)

noncomputable def HTot : (p q : ℕ) → E0Chain ι p q →ₗ[ℤ] E0Chain ι p (q + 1)
  | 0, _ => 0
  | p + 1, q =>
      (peelBPL ι π hι hπ hexact p).H q -
        ((peelBPL ι π hι hπ hexact p).eta (q + 1)).comp
          ((liftQ (Q := Q) (HTot p q)).comp (epsStep ι π hexact p q))

lemma epsTot_comp_etaTot (p q : ℕ) :
    (epsTot ι π hι hexact p q).comp (etaTot ι π hι hπ hexact p q) = LinearMap.id := by
  induction p with
  | zero =>
    refine Finsupp.lhom_ext' fun pair => LinearMap.ext fun c => ?_
    simp only [epsTot, etaTot, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have h := congr_arg (fun L => L (Finsupp.single pair.2 c)) (e0ZeroToK_comp_kToE0Zero ι hι q)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [h, Finsupp.mapDomain_single]
    exact congr_arg (fun p => Finsupp.single p c) (Prod.ext (eq_emptyNormTuple pair.1).symm rfl)
  | succ p ih =>
    let D := peelBPL ι π hι hπ hexact p
    calc (epsTot ι π hι hexact (p + 1) q).comp (etaTot ι π hι hπ hexact (p + 1) q)
        = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            ((liftQ (Q := Q) (epsTot ι π hι hexact p q)).comp
              (((D.eps q).comp (D.eta q)).comp
                ((liftQ (Q := Q) (etaTot ι π hι hπ hexact p q)).comp
                  (pairConsEquiv (Q := Q) (K := K) p q).symm.toLinearMap))) := rfl
      _ = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            (((liftQ (Q := Q) (epsTot ι π hι hexact p q)).comp
              (liftQ (Q := Q) (etaTot ι π hι hπ hexact p q))).comp
              (pairConsEquiv (Q := Q) (K := K) p q).symm.toLinearMap) := by
            rw [D.eps_comp_eta, LinearMap.id_comp]; rfl
      _ = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            (pairConsEquiv (Q := Q) (K := K) p q).symm.toLinearMap := by
            rw [liftQ_comp, ih, liftQ_id, LinearMap.id_comp]
      _ = LinearMap.id := (pairConsEquiv (Q := Q) (K := K) p q).comp_symm

lemma epsTot_comp_d0 (p q : ℕ) :
    (epsTot ι π hι hexact p q).comp (d0 ι p q) =
      ((-1 : ℤ) ^ p) • (dPair Q K p q).comp (epsTot ι π hι hexact p (q + 1)) := by
  induction p with
  | zero =>
    simp only [pow_zero, one_smul]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
    simp only [epsTot, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply]
    have h0 := congr_arg (fun L => L (Finsupp.single x c)) (e0ZeroToK_comp_d0 ι hι q)
    simp only [LinearMap.comp_apply] at h0
    rw [h0]
    have hcomm : ∀ (v : BarChain K (q + 1)),
        Finsupp.mapDomain (fun ks => (emptyNormTuple Q, ks)) (barDiff K q v) =
          dPair Q K 0 q (Finsupp.mapDomain (fun ks => (emptyNormTuple Q, ks)) v) := by
      intro v
      refine Finsupp.induction_linear v (by simp)
        (fun a b ha hb => by
          rw [map_add, Finsupp.mapDomain_add, ha, hb, Finsupp.mapDomain_add, map_add])
        (fun ks d => by simp [dPair, Finsupp.mapDomain_single])
    exact hcomm _
  | succ p ih =>
    calc (epsTot ι π hι hexact (p + 1) q).comp (d0 ι (p + 1) q)
        = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            ((liftQ (Q := Q) (epsTot ι π hι hexact p q)).comp
              ((epsStep ι π hexact p q).comp (d0 ι (p + 1) q))) := rfl
      _ = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            ((liftQ (Q := Q) (epsTot ι π hι hexact p q)).comp
              ((-liftQ (Q := Q) (d0 ι p q)).comp (epsStep ι π hexact p (q + 1)))) := by
            rw [epsStep_comp_d0, dBStep_eq_neg_liftQ]
      _ = -((pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            ((liftQ (Q := Q) ((epsTot ι π hι hexact p q).comp (d0 ι p q))).comp
              (epsStep ι π hexact p (q + 1)))) := by
            rw [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_neg]
            congr 1
            calc (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
                  ((liftQ (Q := Q) (epsTot ι π hι hexact p q)).comp
                    ((liftQ (Q := Q) (d0 ι p q)).comp (epsStep ι π hexact p (q + 1))))
                = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
                    (((liftQ (Q := Q) (epsTot ι π hι hexact p q)).comp
                      (liftQ (Q := Q) (d0 ι p q))).comp (epsStep ι π hexact p (q + 1))) := rfl
              _ = (pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
                    ((liftQ (Q := Q) ((epsTot ι π hι hexact p q).comp (d0 ι p q))).comp
                      (epsStep ι π hexact p (q + 1))) := by rw [liftQ_comp]
      _ = -(((-1 : ℤ) ^ p) • ((pairConsEquiv (Q := Q) (K := K) p q).toLinearMap.comp
            ((liftQ (Q := Q) (dPair Q K p q)).comp
              ((liftQ (Q := Q) (epsTot ι π hι hexact p (q + 1))).comp
                (epsStep ι π hexact p (q + 1)))))) := by
            rw [ih, liftQ_smul, ← liftQ_comp, LinearMap.smul_comp, LinearMap.comp_smul]; rfl
      _ = ((-1 : ℤ) ^ (p + 1)) •
            ((dPair Q K (p + 1) q).comp (epsTot ι π hι hexact (p + 1) (q + 1))) := by
            rw [← LinearMap.comp_assoc, pairConsEquiv_comm_dPair, pow_succ, mul_neg_one, neg_smul]
            rfl

lemma d0_comp_etaTot (p q : ℕ) :
    (d0 ι p q).comp (etaTot ι π hι hπ hexact p (q + 1)) =
      ((-1 : ℤ) ^ p) • (etaTot ι π hι hπ hexact p q).comp (dPair Q K p q) := by
  induction p with
  | zero =>
    simp only [pow_zero, one_smul]
    refine Finsupp.lhom_ext' fun pair => LinearMap.ext fun c => ?_
    simp only [etaTot, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    have h0 := congr_arg (fun L => L (Finsupp.single pair.2 c)) (d0_comp_kToE0Zero ι hι q)
    simp only [LinearMap.comp_apply] at h0
    rw [h0]
    simp only [dPair, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp]
    have hcomp_id : (Prod.snd ∘ fun ks : NormTuple K q => (pair.1, ks)) = id := rfl
    rw [hcomp_id, Finsupp.mapDomain_id]
  | succ p ih =>
    let D := peelBPL ι π hι hπ hexact p
    calc (d0 ι (p + 1) q).comp (etaTot ι π hι hπ hexact (p + 1) (q + 1))
        = ((D.d q).comp (D.eta (q + 1))).comp
            ((liftQ (Q := Q) (etaTot ι π hι hπ hexact p (q + 1))).comp
              (pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm.toLinearMap) := by
            rw [← peelBPL_d_eq_d0 ι π hι hπ hexact p q]; rfl
      _ = (D.eta q).comp
            (((-liftQ (Q := Q) (d0 ι p q)).comp
              (liftQ (Q := Q) (etaTot ι π hι hπ hexact p (q + 1)))).comp
              (pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm.toLinearMap) := by
            rw [D.d_comp_eta]
            change ((D.eta q).comp (dBStep ι Q p q)).comp _ = _
            rw [dBStep_eq_neg_liftQ]; rfl
      _ = -((D.eta q).comp
            ((liftQ (Q := Q) ((d0 ι p q).comp (etaTot ι π hι hπ hexact p (q + 1)))).comp
              (pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm.toLinearMap)) := by
            rw [LinearMap.neg_comp, liftQ_comp, LinearMap.neg_comp, LinearMap.comp_neg]
      _ = -(((-1 : ℤ) ^ p) • ((D.eta q).comp
            ((liftQ (Q := Q) (etaTot ι π hι hπ hexact p q)).comp
              ((liftQ (Q := Q) (dPair Q K p q)).comp
                (pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm.toLinearMap)))) := by
            rw [ih, liftQ_smul, ← liftQ_comp, LinearMap.smul_comp, LinearMap.comp_smul]; rfl
      _ = ((-1 : ℤ) ^ (p + 1)) •
            ((etaTot ι π hι hπ hexact (p + 1) q).comp (dPair Q K (p + 1) q)) := by
            rw [dPair_comm_pairConsEquiv_symm, pow_succ, mul_neg_one, neg_smul]
            rfl

lemma d0_comp_HTot_zero (p : ℕ) :
    (d0 ι p 0).comp (HTot ι π hι hπ hexact p 0) =
      LinearMap.id - (etaTot ι π hι hπ hexact p 0).comp (epsTot ι π hι hexact p 0) := by
  induction p with
  | zero =>
    have hcomp : (etaTot ι π hι hπ hexact 0 0).comp (epsTot ι π hι hexact 0 0) = LinearMap.id := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
      simp only [etaTot, epsTot, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        Finsupp.lmapDomain_apply]
      rw [← Finsupp.mapDomain_comp]
      have h : (Prod.snd ∘ fun ks : NormTuple K 0 => (emptyNormTuple Q, ks)) = id := rfl
      rw [h, Finsupp.mapDomain_id]
      have hk := congr_arg (fun L => L (Finsupp.single x c)) (kToE0Zero_comp_e0ZeroToK ι hι 0)
      simpa using hk
    rw [HTot, LinearMap.comp_zero, hcomp, sub_self]
  | succ p ih =>
    let D := peelBPL ι π hι hπ hexact p
    have hd_sub : (d0 ι (p + 1) 0).comp (HTot ι π hι hπ hexact (p + 1) 0) =
        (D.d 0).comp (D.H 0) -
          ((D.d 0).comp (D.eta 1)).comp
            ((liftQ (Q := Q) (HTot ι π hι hπ hexact p 0)).comp (D.eps 0)) := by
      rw [← peelBPL_d_eq_d0 ι π hι hπ hexact p 0]
      change (D.d 0).comp
        (D.H 0 - (D.eta 1).comp ((liftQ (Q := Q) (HTot ι π hι hπ hexact p 0)).comp (D.eps 0))) = _
      rw [LinearMap.comp_sub]; rfl
    rw [hd_sub, D.d_comp_H_zero, D.d_comp_eta]
    change LinearMap.id - (D.eta 0).comp (D.eps 0) -
        ((D.eta 0).comp (dBStep ι Q p 0)).comp
          ((liftQ (Q := Q) (HTot ι π hι hπ hexact p 0)).comp (D.eps 0)) = _
    rw [dBStep_eq_neg_liftQ]
    have hmid : ((D.eta 0).comp (-liftQ (Q := Q) (d0 ι p 0))).comp
          ((liftQ (Q := Q) (HTot ι π hι hπ hexact p 0)).comp (D.eps 0)) =
        -((D.eta 0).comp (D.eps 0)) +
          (etaTot ι π hι hπ hexact (p + 1) 0).comp (epsTot ι π hι hexact (p + 1) 0) := by
      have h1 : ((D.eta 0).comp (-liftQ (Q := Q) (d0 ι p 0))).comp
            ((liftQ (Q := Q) (HTot ι π hι hπ hexact p 0)).comp (D.eps 0)) =
          -((D.eta 0).comp
            ((liftQ (Q := Q) ((d0 ι p 0).comp (HTot ι π hι hπ hexact p 0))).comp (D.eps 0))) := by
        rw [LinearMap.comp_neg, LinearMap.neg_comp, ← liftQ_comp]; rfl
      rw [h1, ih, liftQ_sub, liftQ_id, ← liftQ_comp, LinearMap.sub_comp, LinearMap.id_comp,
        LinearMap.comp_sub, neg_sub]
      have heq : (D.eta 0).comp
            (((liftQ (Q := Q) (etaTot ι π hι hπ hexact p 0)).comp
              (liftQ (Q := Q) (epsTot ι π hι hexact p 0))).comp (D.eps 0)) =
          (etaTot ι π hι hπ hexact (p + 1) 0).comp (epsTot ι π hι hexact (p + 1) 0) := by
        calc (D.eta 0).comp
              (((liftQ (Q := Q) (etaTot ι π hι hπ hexact p 0)).comp
                (liftQ (Q := Q) (epsTot ι π hι hexact p 0))).comp (D.eps 0))
            = (D.eta 0).comp
                ((liftQ (Q := Q) (etaTot ι π hι hπ hexact p 0)).comp
                  (((pairConsEquiv (Q := Q) (K := K) p 0).symm.toLinearMap.comp
                    (pairConsEquiv (Q := Q) (K := K) p 0).toLinearMap).comp
                    ((liftQ (Q := Q) (epsTot ι π hι hexact p 0)).comp (D.eps 0)))) := by
                  rw [(pairConsEquiv (Q := Q) (K := K) p 0).symm_comp, LinearMap.id_comp]; rfl
          _ = (etaTot ι π hι hπ hexact (p + 1) 0).comp (epsTot ι π hι hexact (p + 1) 0) := rfl
      rw [heq]; abel
    rw [hmid]; abel

lemma d0_comp_HTot_add_HTot_comp_d0 (p q : ℕ) :
    (d0 ι p (q + 1)).comp (HTot ι π hι hπ hexact p (q + 1)) +
      (HTot ι π hι hπ hexact p q).comp (d0 ι p q) =
      LinearMap.id - (etaTot ι π hι hπ hexact p (q + 1)).comp (epsTot ι π hι hexact p (q + 1)) := by
  induction p with
  | zero =>
    have hcomp : (etaTot ι π hι hπ hexact 0 (q + 1)).comp (epsTot ι π hι hexact 0 (q + 1)) =
        LinearMap.id := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext fun c => ?_
      simp only [etaTot, epsTot, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        Finsupp.lmapDomain_apply]
      rw [← Finsupp.mapDomain_comp]
      have h : (Prod.snd ∘ fun ks : NormTuple K (q + 1) => (emptyNormTuple Q, ks)) = id := rfl
      rw [h, Finsupp.mapDomain_id]
      have hk := congr_arg (fun L => L (Finsupp.single x c)) (kToE0Zero_comp_e0ZeroToK ι hι (q + 1))
      simpa using hk
    rw [HTot, HTot, LinearMap.comp_zero, LinearMap.zero_comp, add_zero, hcomp, sub_self]
  | succ p ih =>
    let D := peelBPL ι π hι hπ hexact p
    have hA : (d0 ι (p + 1) (q + 1)).comp (HTot ι π hι hπ hexact (p + 1) (q + 1)) =
        (D.d (q + 1)).comp (D.H (q + 1)) +
          (D.eta (q + 1)).comp
            ((liftQ (Q := Q) ((d0 ι p (q + 1)).comp (HTot ι π hι hπ hexact p (q + 1)))).comp
              (D.eps (q + 1))) := by
      rw [← peelBPL_d_eq_d0 ι π hι hπ hexact p (q + 1)]
      change (D.d (q + 1)).comp
          (D.H (q + 1) - (D.eta (q + 2)).comp
            ((liftQ (Q := Q) (HTot ι π hι hπ hexact p (q + 1))).comp (D.eps (q + 1)))) = _
      rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, D.d_comp_eta]
      change _ - ((D.eta (q + 1)).comp (dBStep ι Q p (q + 1))).comp _ = _
      rw [dBStep_eq_neg_liftQ, LinearMap.comp_neg, LinearMap.neg_comp, sub_neg_eq_add, ← liftQ_comp]
      rfl
    have hB : (HTot ι π hι hπ hexact (p + 1) q).comp (d0 ι (p + 1) q) =
        (D.H q).comp (D.d q) +
          (D.eta (q + 1)).comp
            ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
              (D.eps (q + 1))) := by
      rw [← peelBPL_d_eq_d0 ι π hι hπ hexact p q]
      change (D.H q - (D.eta (q + 1)).comp
          ((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp (D.eps q))).comp (D.d q) = _
      rw [LinearMap.sub_comp]
      have hcomm : (D.eps q).comp (D.d q) = (-liftQ (Q := Q) (d0 ι p q)).comp (D.eps (q + 1)) := by
        rw [peelBPL_d_eq_d0, show D.eps q = epsStep ι π hexact p q from rfl,
          epsStep_comp_d0, dBStep_eq_neg_liftQ]; rfl
      have h2 : ((D.eta (q + 1)).comp
            ((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp (D.eps q))).comp (D.d q) =
          -((D.eta (q + 1)).comp
            ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
              (D.eps (q + 1)))) := by
        calc ((D.eta (q + 1)).comp
              ((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp (D.eps q))).comp (D.d q)
            = (D.eta (q + 1)).comp
                ((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp
                  (((D.eps q).comp (D.d q)))) := rfl
          _ = (D.eta (q + 1)).comp
                ((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp
                  ((-liftQ (Q := Q) (d0 ι p q)).comp (D.eps (q + 1)))) := by rw [hcomm]
          _ = -((D.eta (q + 1)).comp
                ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
                  (D.eps (q + 1)))) := by
                rw [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_neg]
                congr 1
                calc (D.eta (q + 1)).comp
                      ((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp
                        ((liftQ (Q := Q) (d0 ι p q)).comp (D.eps (q + 1))))
                    = (D.eta (q + 1)).comp
                        (((liftQ (Q := Q) (HTot ι π hι hπ hexact p q)).comp
                          (liftQ (Q := Q) (d0 ι p q))).comp (D.eps (q + 1))) := rfl
                  _ = (D.eta (q + 1)).comp
                        ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
                          (D.eps (q + 1))) := by rw [liftQ_comp]
      rw [h2, sub_neg_eq_add]
    rw [hA, hB]
    have hsum : (D.eta (q + 1)).comp
          ((liftQ (Q := Q) ((d0 ι p (q + 1)).comp (HTot ι π hι hπ hexact p (q + 1)))).comp
            (D.eps (q + 1))) +
        (D.eta (q + 1)).comp
          ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
            (D.eps (q + 1))) =
        (D.eta (q + 1)).comp (D.eps (q + 1)) -
          (etaTot ι π hι hπ hexact (p + 1) (q + 1)).comp
            (epsTot ι π hι hexact (p + 1) (q + 1)) := by
      rw [← LinearMap.comp_add, ← LinearMap.add_comp, ← liftQ_add, ih, liftQ_sub, liftQ_id,
        ← liftQ_comp, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub]
      congr 1
      calc (D.eta (q + 1)).comp
            (((liftQ (Q := Q) (etaTot ι π hι hπ hexact p (q + 1))).comp
              (liftQ (Q := Q) (epsTot ι π hι hexact p (q + 1)))).comp (D.eps (q + 1)))
          = (D.eta (q + 1)).comp
              ((liftQ (Q := Q) (etaTot ι π hι hπ hexact p (q + 1))).comp
                (((pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm.toLinearMap.comp
                  (pairConsEquiv (Q := Q) (K := K) p (q + 1)).toLinearMap).comp
                  ((liftQ (Q := Q) (epsTot ι π hι hexact p (q + 1))).comp (D.eps (q + 1))))) := by
                rw [(pairConsEquiv (Q := Q) (K := K) p (q + 1)).symm_comp, LinearMap.id_comp]; rfl
        _ = (etaTot ι π hι hπ hexact (p + 1) (q + 1)).comp
              (epsTot ι π hι hexact (p + 1) (q + 1)) := rfl
    calc ((D.d (q + 1)).comp (D.H (q + 1)) +
            (D.eta (q + 1)).comp
              ((liftQ (Q := Q) ((d0 ι p (q + 1)).comp (HTot ι π hι hπ hexact p (q + 1)))).comp
                (D.eps (q + 1)))) +
          ((D.H q).comp (D.d q) +
            (D.eta (q + 1)).comp
              ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
                (D.eps (q + 1))))
        = ((D.d (q + 1)).comp (D.H (q + 1)) + (D.H q).comp (D.d q)) +
          ((D.eta (q + 1)).comp
              ((liftQ (Q := Q) ((d0 ι p (q + 1)).comp (HTot ι π hι hπ hexact p (q + 1)))).comp
                (D.eps (q + 1))) +
            (D.eta (q + 1)).comp
              ((liftQ (Q := Q) ((HTot ι π hι hπ hexact p q).comp (d0 ι p q))).comp
                (D.eps (q + 1)))) := by abel
      _ = (LinearMap.id - (D.eta (q + 1)).comp (D.eps (q + 1))) +
          ((D.eta (q + 1)).comp (D.eps (q + 1)) -
            (etaTot ι π hι hπ hexact (p + 1) (q + 1)).comp
              (epsTot ι π hι hexact (p + 1) (q + 1))) := by
            rw [D.d_comp_H_add_H_comp_d, hsum]
      _ = LinearMap.id -
            (etaTot ι π hι hπ hexact (p + 1) (q + 1)).comp
              (epsTot ι π hι hexact (p + 1) (q + 1)) := by abel

/-! #### Explicit formula for `epsTot` on singletons -/

lemma epsTot_single_eq_zero_of_prefix_mem {p q : ℕ} (x : E0Tuple ι p q) (c : ℤ)
    (j : Fin p) (hj : x.1.1 ⟨j.1, by omega⟩ ∈ ι.range) :
    epsTot ι π hι hexact p q (Finsupp.single x c) = 0 := by
  induction p with
  | zero => exact j.elim0
  | succ p ih =>
    simp only [epsTot, LinearMap.comp_apply]
    by_cases hj0 : j.1 = 0
    · have hfo_ne0 : (firstOut ι x).1 ≠ 0 := by
        intro h0
        have hf0 : firstOut ι x = ⟨0, by omega⟩ := Fin.ext h0
        have hmem0 : x.1.1 ⟨0, by omega⟩ ∈ ι.range := by
          convert hj using 2; ext; exact hj0.symm
        exact firstOut_not_mem ι x (hf0.symm ▸ hmem0)
      have heps0 : epsStep ι π hexact p q (Finsupp.single x c) = 0 := by
        simp only [epsStep, Finsupp.lsum_single]
        rw [dif_neg hfo_ne0, LinearMap.zero_apply]
      rw [heps0, map_zero, map_zero]
    · by_cases hfo0 : (firstOut ι x).1 = 0
      · simp only [epsStep, Finsupp.lsum_single]
        rw [dif_pos hfo0, Finsupp.lsingle_apply, liftQ_single]
        have hg0 : x.1.1 ⟨0, by omega⟩ ∉ ι.range := by
          have : firstOut ι x = ⟨0, by omega⟩ := Fin.ext hfo0
          rw [← this]; exact firstOut_not_mem ι x
        have htail_cnt : countOutK ι (tailTuple x.1.1) = p := by
          have h := countOutK_consTuple ι (x.1.1 ⟨0, by omega⟩) (tailTuple x.1.1)
          rw [consTuple_head_tail, x.2, if_pos hg0] at h; omega
        let tx : E0Tuple ι p q := ⟨⟨tailTuple x.1.1, fun i => x.1.2 _⟩, htail_cnt⟩
        have htail0 : epsTot ι π hι hexact p q (Finsupp.single tx c) = 0 :=
          ih tx ⟨j.1 - 1, by omega⟩ (by
            change tailTuple x.1.1 ⟨j.1 - 1, by omega⟩ ∈ ι.range
            unfold tailTuple
            have heq : x.1.1 ⟨j.1 - 1 + 1, by omega⟩ = x.1.1 ⟨j.1, by omega⟩ :=
              congr_arg x.1.1 (Fin.ext (by dsimp only; omega))
            rw [heq]; exact hj)
        rw [htail0, Finsupp.mapDomain_zero, map_zero]
      · simp only [epsStep, Finsupp.lsum_single]
        rw [dif_neg hfo0, LinearMap.zero_apply, map_zero, map_zero]

lemma epsTot_single_of_prefix_out {p q : ℕ} (x : E0Tuple ι p q) (c : ℤ)
    (qs : NormTuple Q p) (ks : NormTuple K q)
    (hqs : ∀ i : Fin p, π (x.1.1 ⟨i.1, by omega⟩) = qs.1 i)
    (hks : ∀ j : Fin q, ι (ks.1 j) = x.1.1 ⟨p + j.1, by omega⟩) :
    epsTot ι π hι hexact p q (Finsupp.single x c) = Finsupp.single (qs, ks) c := by
  induction p with
  | zero =>
    simp only [epsTot, LinearMap.comp_apply, e0ZeroToK, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    refine congr_arg (fun p => Finsupp.single p c) (Prod.ext (eq_emptyNormTuple qs).symm ?_)
    ext j
    apply hι
    rw [ι_e0ZeroTupleToK ι hι x, hks]
    exact congr_arg x.1.1 (Fin.ext (by simp))
  | succ p ih =>
    have hx0 : x.1.1 ⟨0, by omega⟩ ∉ ι.range := by
      intro hmem
      have h1 : π (x.1.1 ⟨0, by omega⟩) = 1 := by rw [← MonoidHom.mem_ker, ← hexact]; exact hmem
      exact qs.2 ⟨0, by omega⟩ ((hqs ⟨0, by omega⟩).symm.trans h1)
    have hfo0 : (firstOut ι x).1 = 0 := by
      have := firstOut_eq_of_prefix ι x ⟨0, by omega⟩ (fun _ hj => by simp at hj) hx0
      exact congr_arg Fin.val this
    simp only [epsTot, LinearMap.comp_apply, epsStep, Finsupp.lsum_single]
    rw [dif_pos hfo0, Finsupp.lsingle_apply, liftQ_single]
    have htail_cnt : countOutK ι (tailTuple x.1.1) = p := by
      have h := countOutK_consTuple ι (x.1.1 ⟨0, by omega⟩) (tailTuple x.1.1)
      rw [consTuple_head_tail, x.2, if_pos hx0] at h; omega
    let tx : E0Tuple ι p q := ⟨⟨tailTuple x.1.1, fun i => x.1.2 _⟩, htail_cnt⟩
    have hih := ih tx (splitQTuple qs).2
      (fun i => by
        change π (tailTuple x.1.1 ⟨i.1, by omega⟩) = _
        unfold tailTuple splitQTuple; exact hqs ⟨i.1 + 1, by omega⟩)
      (fun j => by
        change ι (ks.1 j) = tailTuple x.1.1 ⟨p + j.1, by omega⟩
        unfold tailTuple; rw [hks j]; exact congr_arg x.1.1 (Fin.ext (by dsimp only; omega)))
    rw [hih, Finsupp.mapDomain_single]
    change Finsupp.mapDomain
      (fun t : QNonOne Q × (NormTuple Q p × NormTuple K q) => (consQTuple t.1 t.2.1, t.2.2))
      (Finsupp.single _ c) = Finsupp.single (qs, ks) c
    rw [Finsupp.mapDomain_single]
    congr 1
    have hu : (⟨π (x.1.1 ⟨0, by omega⟩),
        by rw [hqs ⟨0, by omega⟩]; exact qs.2 _⟩ : QNonOne Q) = (splitQTuple qs).1 := by
      ext; exact hqs ⟨0, by omega⟩
    rw [hu, consQTuple_splitQTuple]

/-! #### Closed-form `p = 0` BPL lift (`slideTuple`) and Exact Chain-Level `d¹` Formula -/

include hι hexact in
noncomputable def conjKTuple (g : G) {q : ℕ} (ks : NormTuple K q) : NormTuple K q :=
  ⟨fun j => conjKFun ι g (ks.1 j), fun j h =>
    ks.2 j ((conjKFun_eq_one_iff ι π hι hexact g _).mp h)⟩

def slideTuple {q : ℕ} (g : G) (ks : NormTuple K q) (m : Fin (q + 1)) : Fin (1 + q) → G :=
  fun j =>
    if _h1 : j.1 < m.1 then g * ι (ks.1 ⟨j.1, by have := m.2; omega⟩) * g⁻¹
    else if _h2 : j.1 = m.1 then g
    else ι (ks.1 ⟨j.1 - 1, by have := j.2; omega⟩)

include hι hexact in
noncomputable def slideE0 {q : ℕ} (u : QNonOne Q) (ks : NormTuple K q) (m : Fin (q + 1)) :
    E0Tuple ι 1 q :=
  let g := mkSec π hπ u.1
  ⟨⟨slideTuple ι g ks m, by
      intro j
      unfold slideTuple
      by_cases h1 : j.1 < m.1
      · rw [dif_pos h1]
        rw [← ι_conjKFun ι π hι hexact]
        intro h
        exact ks.2 _ ((conjKFun_eq_one_iff ι π hι hexact g _).mp (hι (h.trans (map_one ι).symm)))
      · rw [dif_neg h1]
        by_cases h2 : j.1 = m.1
        · rw [dif_pos h2]; exact mkSec_ne_one π hπ u.2
        · rw [dif_neg h2]; intro h; exact ks.2 _ (hι (h.trans (map_one ι).symm))⟩, by
      unfold countOutK
      have hset : (Finset.univ.filter fun j : Fin (1 + q) => slideTuple ι g ks m j ∉ ι.range) =
          {⟨m.1, by have := m.2; omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        unfold slideTuple
        by_cases h1 : j.1 < m.1
        · rw [dif_pos h1, ← ι_conjKFun ι π hι hexact]
          constructor
          · intro h; exact (h ⟨_, rfl⟩).elim
          · intro h; omega
        · rw [dif_neg h1]
          by_cases h2 : j.1 = m.1
          · rw [dif_pos h2]
            exact ⟨fun _ => h2, fun _ => mkSec_not_mem_range ι π hπ hexact u.2⟩
          · rw [dif_neg h2]
            exact ⟨fun h => (h ⟨_, rfl⟩).elim, fun h => (h2 h).elim⟩
      rw [hset, Finset.card_singleton]⟩

include hι hexact in
lemma firstOut_slideE0 {q : ℕ} (u : QNonOne Q) (ks : NormTuple K q) (m : Fin (q + 1)) :
    firstOut ι (slideE0 ι π hι hπ hexact u ks m) = ⟨m.1, by have := m.2; omega⟩ := by
  apply firstOut_eq_of_prefix
  · intro j hj
    dsimp only [slideE0, slideTuple] at hj ⊢
    rw [dif_pos hj, ← ι_conjKFun ι π hι hexact]
    exact ⟨_, rfl⟩
  · dsimp only [slideE0, slideTuple]
    rw [dif_neg (by omega), dif_pos rfl]
    exact mkSec_not_mem_range ι π hπ hexact u.2

include hι hexact in
lemma hLStep_mkE0LM_eq_zero_of_firstOut_eq_mkSec {p q : ℕ} (y : Fin ((p + 1) + q) → G) (c : ℤ)
    (a : Fin ((p + 1) + q)) (u : Q)
    (hpre : ∀ j : Fin ((p + 1) + q), j.1 < a.1 → y j ∈ ι.range)
    (ha : y a = mkSec π hπ u) (hu : u ≠ 1) :
    hLStep ι π hπ p q (mkE0LM ι (p + 1) q y c) = 0 := by
  unfold mkE0LM
  by_cases hcond : (∀ i : Fin ((p + 1) + q), y i ≠ 1) ∧ countOutK ι y = p + 1
  · rw [dif_pos hcond, Finsupp.lsingle_apply]
    let x : E0Tuple ι (p + 1) q := ⟨⟨y, hcond.1⟩, hcond.2⟩
    have hfo : firstOut ι x = a :=
      firstOut_eq_of_prefix ι x a hpre
        (by change y a ∉ ι.range; rw [ha]; exact mkSec_not_mem_range ι π hπ hexact hu)
    simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply]
    have h1_at : insertHTuple x.1.1 (firstOut ι x).1 (ι (projK ι π hπ (x.1.1 (firstOut ι x))))
        (mkSec π hπ (π (x.1.1 (firstOut ι x)))) ⟨a.1, by omega⟩ = 1 := by
      unfold insertHTuple
      rw [hfo, dif_neg (by dsimp only; omega), dif_pos rfl]
      change ι (projK ι π hπ (y a)) = 1
      rw [ha, projK_mkSec ι π hι hπ hexact, map_one]
    rw [mkE0LM_eq_zero_of_has_one ι _ ⟨a.1, by omega⟩ h1_at, LinearMap.zero_apply, smul_zero]
  · rw [dif_neg hcond, LinearMap.zero_apply, map_zero]

lemma peelBPL_zero_T_slide {q : ℕ} (u : QNonOne Q) (ks : NormTuple K (q + 1))
    (m : Fin (q + 2)) (c : ℤ) :
    (peelBPL ι π hι hπ hexact 0).T (q + 1)
        (Finsupp.single (slideE0 ι π hι hπ hexact u ks m) c) =
      if hm : m.1 < q + 1 then
        Finsupp.single (slideE0 ι π hι hπ hexact u ks ⟨m.1 + 1, by omega⟩) c
      else 0 := by
  let g := mkSec π hπ u.1
  let xm := slideE0 ι π hι hπ hexact u ks m
  have hfo : (firstOut ι xm).1 = m.1 := congr_arg Fin.val (firstOut_slideE0 ι π hι hπ hexact u ks m)
  change hLStep ι π hπ 0 q (dRStep ι 0 q (Finsupp.single xm c)) = _
  simp only [dRStep, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply, hfo,
    map_sum, map_zsmul]
  have hkill_gt : ∀ (k : Fin ((0 + 1) + q + 2)), m.1 + 1 < k.1 →
      hLStep ι π hπ 0 q (mkE0LM ι 1 q (barFaceAll (n := 1 + q) xm.1.1 k) c) = 0 := by
    intro k hk
    have hm_lt : m.1 < 1 + q := by have := k.2; omega
    refine hLStep_mkE0LM_eq_zero_of_firstOut_eq_mkSec ι π hι hπ hexact _ c ⟨m.1, hm_lt⟩ u.1
      ?_ ?_ u.2
    · intro j hj
      rw [barFaceAll_apply, if_pos (by dsimp only at hj ⊢; omega)]
      dsimp only [xm, slideE0, slideTuple]
      rw [dif_pos (by simp; dsimp only at hj; omega), ← ι_conjKFun ι π hι hexact]
      exact ⟨_, rfl⟩
    · rw [barFaceAll_apply, if_pos (by dsimp only; omega)]
      dsimp only [xm, slideE0, slideTuple]
      rw [dif_neg (by simp), dif_pos (by simp)]
  have hmem_m1 : (⟨m.1 + 1, by have := m.2; omega⟩ : Fin ((0 + 1) + q + 2)) ∈
      Finset.univ.filter (fun k : Fin ((0 + 1) + q + 2) => ¬ k.1 ≤ m.1) := by
    simp
  rw [Finset.sum_eq_single ⟨m.1 + 1, by have := m.2; omega⟩]
  · -- Single term k = m + 1
    let y : Fin (1 + q) → G := barFaceAll (n := 1 + q) xm.1.1 ⟨m.1 + 1, by have := m.2; omega⟩
    change ((-1 : ℤ) ^ (m.1 + 1)) • hLStep ι π hπ 0 q (mkE0LM ι 1 q y c) = _
    by_cases hm : m.1 < q + 1
    · rw [dif_pos hm]
      have hy_val : ∀ j : Fin (1 + q),
          y j = if _h1 : j.1 < m.1 then g * ι (ks.1 ⟨j.1, by omega⟩) * g⁻¹
                else if _h2 : j.1 = m.1 then g * ι (ks.1 ⟨m.1, hm⟩)
                else ι (ks.1 ⟨j.1, by have := j.2; omega⟩) := by
        intro j
        dsimp only [y, xm, slideE0]
        rw [barFaceAll_apply]
        by_cases h1 : j.1 < m.1
        · rw [if_pos (by dsimp only; omega), dif_pos h1]
          unfold slideTuple; rw [dif_pos (by simp; omega)]; rfl
        · rw [dif_neg h1]
          by_cases h2 : j.1 = m.1
          · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega), dif_pos h2]
            unfold slideTuple
            rw [dif_neg (by simp; omega), dif_pos (by simp; omega),
              dif_neg (by simp; omega), dif_neg (by simp; omega)]
            congr 2; exact congr_arg ks.1 (Fin.ext (by simp [h2]))
          · rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega), dif_neg h2]
            unfold slideTuple
            rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
            exact congr_arg (fun t => ι (ks.1 t)) (Fin.ext (by simp))
      have hgm_out : g * ι (ks.1 ⟨m.1, hm⟩) ∉ ι.range := by
        intro hmul
        have := Subgroup.mul_mem _ hmul (Subgroup.inv_mem _ (⟨ks.1 ⟨m.1, hm⟩, rfl⟩ : _ ∈ ι.range))
        rw [mul_inv_cancel_right] at this
        exact mkSec_not_mem_range ι π hπ hexact u.2 this
      have hgm_ne1 : g * ι (ks.1 ⟨m.1, hm⟩) ≠ 1 := fun h =>
        hgm_out (by rw [h]; exact Subgroup.one_mem _)
      have hnorm_y : ∀ j : Fin (1 + q), y j ≠ 1 := by
        intro j; rw [hy_val j]
        split_ifs
        · rw [← ι_conjKFun ι π hι hexact]
          intro h
          exact ks.2 _ ((conjKFun_eq_one_iff ι π hι hexact g _).mp (hι (h.trans (map_one ι).symm)))
        · exact hgm_ne1
        · intro h; exact ks.2 _ (hι (h.trans (map_one ι).symm))
      have hcnt_y : countOutK ι y = 1 := by
        unfold countOutK
        have hset : (Finset.univ.filter fun j : Fin (1 + q) => y j ∉ ι.range) =
            {⟨m.1, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          rw [hy_val j]
          split_ifs with h1 h2
          · rw [← ι_conjKFun ι π hι hexact]
            exact ⟨fun h => (h ⟨_, rfl⟩).elim, fun h => by omega⟩
          · exact ⟨fun _ => h2, fun _ => hgm_out⟩
          · exact ⟨fun h => (h ⟨_, rfl⟩).elim, fun h => (h2 h).elim⟩
        rw [hset, Finset.card_singleton]
      let xy : E0Tuple ι 1 q := ⟨⟨y, hnorm_y⟩, hcnt_y⟩
      have hfo_y : firstOut ι xy = ⟨m.1, by omega⟩ := by
        apply firstOut_eq_of_prefix
        · intro j hj; dsimp only [xy]; rw [hy_val j, dif_pos hj, ← ι_conjKFun ι π hι hexact]
          exact ⟨_, rfl⟩
        · dsimp only [xy]; rw [hy_val _, dif_neg (by dsimp only; omega), dif_pos rfl]
          exact hgm_out
      rw [mkE0LM_of_mem ι xy c]
      simp only [hLStep, Finsupp.lsum_single, LinearMap.smul_apply, hfo_y]
      have hy_m : xy.1.1 ⟨m.1, by omega⟩ = g * ι (ks.1 ⟨m.1, hm⟩) := by
        dsimp only [xy]; rw [hy_val _, dif_neg (by dsimp only; omega), dif_pos rfl]
      have hpi_ym : π (g * ι (ks.1 ⟨m.1, hm⟩)) = u.1 := by
        have hk1 : π (ι (ks.1 ⟨m.1, hm⟩)) = 1 := by
          rw [← MonoidHom.mem_ker, ← hexact]; exact ⟨_, rfl⟩
        rw [map_mul, pi_mkSec, hk1, mul_one]
      have hproj_ym : projK ι π hπ (g * ι (ks.1 ⟨m.1, hm⟩)) = conjKFun ι g (ks.1 ⟨m.1, hm⟩) := by
        rw [projK_mul_right_K ι π hι hπ hexact, projK_mkSec ι π hι hπ hexact, one_mul, pi_mkSec]
      have hins_eq : insertHTuple xy.1.1 m.1
          (ι (projK ι π hπ (xy.1.1 ⟨m.1, by omega⟩)))
          (mkSec π hπ (π (xy.1.1 ⟨m.1, by omega⟩))) =
          (slideE0 ι π hι hπ hexact u ks ⟨m.1 + 1, by omega⟩).1.1 := by
        rw [hy_m, hpi_ym, hproj_ym, ι_conjKFun ι π hι hexact]
        funext j
        unfold insertHTuple
        dsimp only [slideE0, slideTuple]
        by_cases hj1 : j.1 < m.1
        · rw [dif_pos hj1, dif_pos (by omega), dif_pos (by omega)]
          dsimp only [xy]; rw [hy_val _, dif_pos (by dsimp only; omega)]
        · rw [dif_neg hj1]
          by_cases hj2 : j.1 = m.1
          · rw [dif_pos hj2, dif_pos (by omega)]
            congr 2; congr 1; exact congr_arg ks.1 (Fin.ext (by simp [hj2]))
          · rw [dif_neg hj2]
            by_cases hj3 : j.1 = m.1 + 1
            · rw [dif_pos hj3, dif_neg (by omega), dif_pos hj3]
            · rw [dif_neg hj3, dif_neg (by omega), dif_neg hj3]
              dsimp only [xy]
              rw [hy_val _, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
      rw [hins_eq, mkE0LM_of_mem, smul_smul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · -- m = q + 1: face q + 2 drops g at slot q + 1, leaving countOutK = 0 ≠ 1!
      rw [dif_neg hm]
      have hcnt0 : countOutK ι y ≠ 1 := by
        have hzero : countOutK ι y = 0 := by
          unfold countOutK
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hnot
          apply hnot
          dsimp only [y, xm, slideE0]
          rw [barFaceAll_apply, if_pos (by have := j.2; have := m.2; dsimp only; omega)]
          unfold slideTuple
          rw [dif_pos (by have := j.2; have := m.2; simp; omega), ← ι_conjKFun ι π hι hexact]
          exact ⟨_, rfl⟩
        omega
      rw [mkE0LM_eq_zero_of_count_ne ι y hcnt0, LinearMap.zero_apply, map_zero, smul_zero]
  · intro k hk hkne
    have hkgt : m.1 < k.1 := not_le.mp (Finset.mem_filter.mp hk).2
    have hkne' : k.1 ≠ m.1 + 1 := fun h => hkne (Fin.ext h)
    rw [hkill_gt k (by omega), smul_zero]
  · intro h; exact (h hmem_m1).elim

lemma peelBPL_zero_T_pow_slide {q : ℕ} (u : QNonOne Q) (ks : NormTuple K q) (c : ℤ) (r : ℕ) :
    (((peelBPL ι π hι hπ hexact 0).T q) ^ r)
        (Finsupp.single (slideE0 ι π hι hπ hexact u ks ⟨0, by omega⟩) c) =
      if hr : r ≤ q then
        Finsupp.single (slideE0 ι π hι hπ hexact u ks ⟨r, by omega⟩) c
      else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    cases q with
    | zero =>
      simp only [BPLData.T, LinearMap.zero_apply]
      rw [dif_neg (by omega)]
    | succ q =>
      by_cases hr : r ≤ q + 1
      · rw [dif_pos hr, peelBPL_zero_T_slide]
        by_cases hr1 : r < q + 1
        · rw [dif_pos hr1, dif_pos (by omega)]
        · rw [dif_neg hr1, dif_neg (by omega)]
      · rw [dif_neg hr, map_zero, dif_neg (by omega)]

lemma peelBPL_zero_eta_eq_sum {q : ℕ} (u : QNonOne Q) (ks : NormTuple K q) (c : ℤ) :
    (peelBPL ι π hι hπ hexact 0).eta q (Finsupp.single (u, kTupleToE0Zero ι hι ks) c) =
      ∑ m : Fin (q + 1),
        ((-1 : ℤ) ^ m.1) • Finsupp.single (slideE0 ι π hι hπ hexact u ks m) c := by
  have hiota : (peelBPL ι π hι hπ hexact 0).iota0 q (Finsupp.single (u, kTupleToE0Zero ι hι ks) c) =
      Finsupp.single (slideE0 ι π hι hπ hexact u ks ⟨0, by omega⟩) c := by
    simp only [peelBPL, iota0Step, Finsupp.lsum_single, Finsupp.lsingle_apply]
    refine congr_arg (fun t => Finsupp.single t c) ?_
    ext j
    unfold consTuple slideE0 slideTuple kTupleToE0Zero
    dsimp only
    by_cases hj : j.1 = 0
    · rw [dif_pos hj, dif_neg (by omega), dif_pos hj]
    · rw [dif_neg hj, dif_neg (by omega), dif_neg hj]
  simp only [BPLData.eta, LinearMap.comp_apply, hiota, BPLData.P, LinearMap.sum_apply,
    LinearMap.smul_apply]
  have hsum : (∑ r ∈ Finset.range (q + 1),
        ((-1 : ℤ) ^ r) • (((peelBPL ι π hι hπ hexact 0).T q) ^ r)
          (Finsupp.single (slideE0 ι π hι hπ hexact u ks ⟨0, by omega⟩) c)) =
      ∑ r ∈ Finset.range (q + 1),
        ((-1 : ℤ) ^ r) • Finsupp.single
          (slideE0 ι π hι hπ hexact u ks ⟨r % (q + 1), Nat.mod_lt _ (by omega)⟩) c := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < q + 1 := Finset.mem_range.mp hr
    have hr' : r ≤ q := by omega
    rw [peelBPL_zero_T_pow_slide, dif_pos hr']
    congr 2; ext; simp [Nat.mod_eq_of_lt hr_lt]
  rw [hsum]
  symm
  refine Finset.sum_nbij' (fun m : Fin (q + 1) => m.1)
    (fun r => ⟨r % (q + 1), Nat.mod_lt _ (by omega)⟩)
    (fun m _ => Finset.mem_range.mpr m.2)
    (fun _ _ => Finset.mem_univ _)
    (fun m _ => by ext; simp [Nat.mod_eq_of_lt m.2])
    (fun r hr => by simp [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)])
    (fun m _ => by
      have hm : (⟨m.1 % (q + 1), Nat.mod_lt _ (by omega)⟩ : Fin (q + 1)) = m := by
        ext; simp [Nat.mod_eq_of_lt m.2]
      rw [hm])

/-! #### Prefix-Slide Decomposition of `etaTot (p + 1)` and Exact Chain-Level `d¹` Theorem -/

lemma peelBPL_T_pow_firstOut {p q : ℕ} (r : ℕ) (v : E0Chain ι (p + 1) q)
    (y : E0Tuple ι (p + 1) q)
    (hy : y ∈ ((((peelBPL ι π hι hπ hexact p).T q) ^ r) v).support) :
    r ≤ (firstOut ι y).1 := by
  induction r generalizing y with
  | zero => omega
  | succ r ih =>
    cases q with
    | zero =>
      rw [pow_succ', Module.End.mul_apply] at hy
      simp [BPLData.T] at hy
    | succ q =>
      rw [pow_succ', Module.End.mul_apply] at hy
      set w := (((peelBPL ι π hι hπ hexact p).T (q + 1)) ^ r) v
      change y ∈ (hLStep ι π hπ p q (dRStep ι p q w)).support at hy
      rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, map_sum] at hy
      have hne := Finsupp.mem_support_iff.mp hy
      obtain ⟨x, hx, hxy⟩ : ∃ x ∈ w.support,
          y ∈ (hLStep ι π hπ p q (dRStep ι p q (Finsupp.single x (w x)))).support := by
        by_contra hall; push Not at hall; apply hne
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun x hx => Finsupp.notMem_support_iff.mp (hall x hx)
      set u := dRStep ι p q (Finsupp.single x (w x))
      rw [← Finsupp.sum_single u, Finsupp.sum, map_sum] at hxy
      have hne2 := Finsupp.mem_support_iff.mp hxy
      obtain ⟨z, hz, hzy⟩ : ∃ z ∈ u.support,
          y ∈ (hLStep ι π hπ p q (Finsupp.single z (u z))).support := by
        by_contra hall; push Not at hall; apply hne2
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun z hz => Finsupp.notMem_support_iff.mp (hall z hz)
      have h1 := ih x hx
      have h2 := dRStep_firstOut ι x (w x) z hz
      have h3 := hLStep_firstOut ι π hπ hexact z (u z) y hzy
      omega

noncomputable def prefSlideTuple {p q : ℕ} (qs : NormTuple Q (p + 1))
    (ks : NormTuple K q) (m : Fin (q + 1)) : Fin ((p + 1) + q) → G :=
  fun j =>
    if _hp : j.1 < p then mkSec π hπ (qs.1 ⟨j.1, by omega⟩)
    else slideTuple ι (mkSec π hπ (qs.1 (Fin.last p))) ks m ⟨j.1 - p, by have := j.2; omega⟩

lemma prefSlideTuple_zero {q : ℕ} (qs : NormTuple Q 1) (ks : NormTuple K q) (m : Fin (q + 1)) :
    prefSlideTuple ι π hπ qs ks m =
      slideTuple ι (mkSec π hπ (qs.1 (Fin.last 0))) ks m := by
  funext j; unfold prefSlideTuple; rw [dif_neg (by omega)]; rfl

lemma prefSlideTuple_succ {p q : ℕ} (qs : NormTuple Q (p + 2)) (ks : NormTuple K q)
    (m : Fin (q + 1)) :
    prefSlideTuple ι π hπ qs ks m =
      consTuple (mkSec π hπ (splitQTuple qs).1.1)
        (prefSlideTuple ι π hπ (splitQTuple qs).2 ks m) := by
  funext j
  unfold prefSlideTuple consTuple splitQTuple
  dsimp only
  by_cases hj0 : j.1 = 0
  · rw [dif_pos hj0, dif_pos (by omega)]
    exact congr_arg (fun t => mkSec π hπ (qs.1 t)) (Fin.ext hj0)
  · rw [dif_neg hj0]
    by_cases hjp : j.1 < p + 1
    · rw [dif_pos hjp, dif_pos (by omega)]
      exact congr_arg (fun t => mkSec π hπ (qs.1 t)) (Fin.ext (by simp; omega))
    · rw [dif_neg hjp, dif_neg (by omega)]
      have hl : (⟨(Fin.last p).1 + 1, by omega⟩ : Fin (p + 2)) = Fin.last (p + 1) := by
        ext; simp
      rw [hl]
      exact congr_arg (slideTuple ι (mkSec π hπ (qs.1 (Fin.last (p + 1)))) ks m)
        (Fin.ext (by dsimp only; omega))

include hι hexact in
lemma prefSlideTuple_norm {p q : ℕ} (qs : NormTuple Q (p + 1)) (ks : NormTuple K q)
    (m : Fin (q + 1)) (i : Fin ((p + 1) + q)) :
    prefSlideTuple ι π hπ qs ks m i ≠ 1 := by
  induction p with
  | zero =>
    rw [prefSlideTuple_zero]
    exact (slideE0 ι π hι hπ hexact ⟨qs.1 (Fin.last 0), qs.2 _⟩ ks m).1.2 i
  | succ p ih =>
    rw [prefSlideTuple_succ]
    unfold consTuple; split_ifs
    · exact mkSec_ne_one π hπ (splitQTuple qs).1.2
    · exact ih (splitQTuple qs).2 _

include hι hexact in
lemma prefSlideTuple_countOutK {p q : ℕ} (qs : NormTuple Q (p + 1)) (ks : NormTuple K q)
    (m : Fin (q + 1)) :
    countOutK ι (prefSlideTuple ι π hπ qs ks m) = p + 1 := by
  induction p with
  | zero =>
    rw [prefSlideTuple_zero]
    exact (slideE0 ι π hι hπ hexact ⟨qs.1 (Fin.last 0), qs.2 _⟩ ks m).2
  | succ p ih =>
    rw [prefSlideTuple_succ, countOutK_consTuple,
      if_pos (mkSec_not_mem_range ι π hπ hexact (splitQTuple qs).1.2),
      ih (splitQTuple qs).2]
    omega

include hι hexact in
noncomputable def prefSlideE0 {p q : ℕ} (qs : NormTuple Q (p + 1))
    (ks : NormTuple K q) (m : Fin (q + 1)) : E0Tuple ι (p + 1) q :=
  ⟨⟨prefSlideTuple ι π hπ qs ks m, prefSlideTuple_norm ι π hι hπ hexact qs ks m⟩,
   prefSlideTuple_countOutK ι π hι hπ hexact qs ks m⟩

lemma iota0Step_single {p q : ℕ} (u : QNonOne Q) (y : E0Tuple ι p q) (c : ℤ) :
    iota0Step ι π hπ hexact p q (Finsupp.single (u, y) c) =
      mkE0LM ι (p + 1) q (consTuple (mkSec π hπ u.1) y.1.1) c := by
  simp only [iota0Step, Finsupp.lsum_single, Finsupp.lsingle_apply]
  exact (mkE0LM_of_mem ι _ c).symm

lemma etaTot_succ_decomp (p q : ℕ) (qs : NormTuple Q (p + 1)) (ks : NormTuple K q) (c : ℤ) :
    ∃ rest : E0Chain ι (p + 1) q,
      (∀ w ∈ rest.support, ∃ j : Fin p, w.1.1 ⟨j.1, by omega⟩ ∈ ι.range) ∧
      etaTot ι π hι hπ hexact (p + 1) q (Finsupp.single (qs, ks) c) =
        (∑ m : Fin (q + 1),
          ((-1 : ℤ) ^ m.1) • Finsupp.single (prefSlideE0 ι π hι hπ hexact qs ks m) c) + rest := by
  induction p with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [add_zero]
    simp only [etaTot, LinearMap.comp_apply]
    change (peelBPL ι π hι hπ hexact 0).eta q
        (liftQ (Q := Q) (etaTot ι π hι hπ hexact 0 q)
          (Finsupp.mapDomain (fun t => ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2)))
            (Finsupp.single (qs, ks) c))) = _
    rw [Finsupp.mapDomain_single, liftQ_single]
    have he0 : etaTot ι π hι hπ hexact 0 q (Finsupp.single ((splitQTuple qs).2, ks) c) =
        Finsupp.single (kTupleToE0Zero ι hι ks) c := by
      simp [etaTot, kToE0Zero, Finsupp.mapDomain_single]
    rw [he0, Finsupp.mapDomain_single, peelBPL_zero_eta_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine congr_arg (fun t => ((-1 : ℤ) ^ m.1) • Finsupp.single t c) ?_
    ext j
    change (slideE0 ι π hι hπ hexact (splitQTuple qs).1 ks m).1.1 j =
      prefSlideTuple ι π hπ qs ks m j
    rw [prefSlideTuple_zero]
    rfl
  | succ p ih =>
    let D := peelBPL ι π hι hπ hexact (p + 1)
    let u0 := (splitQTuple qs).1
    let qs' := (splitQTuple qs).2
    rcases ih qs' with ⟨rest', hrest', heta'⟩
    have hstart : etaTot ι π hι hπ hexact (p + 2) q (Finsupp.single (qs, ks) c) =
        D.P q (D.iota0 q (Finsupp.mapDomain (fun y => (u0, y))
          (etaTot ι π hι hπ hexact (p + 1) q (Finsupp.single (qs', ks) c)))) := by
      conv_lhs => rw [etaTot]
      simp only [LinearMap.comp_apply, BPLData.eta]
      change D.P q (D.iota0 q (liftQ (Q := Q) (etaTot ι π hι hπ hexact (p + 1) q)
        (Finsupp.mapDomain (fun t => ((splitQTuple t.1).1, ((splitQTuple t.1).2, t.2)))
          (Finsupp.single (qs, ks) c)))) = _
      rw [Finsupp.mapDomain_single, liftQ_single]
    -- Split D.P q = id + Ptail where every tuple in Ptail has firstOut ≥ 1 (slot 0 ∈ K)!
    set v0 := D.iota0 q (Finsupp.mapDomain (fun y => (u0, y))
      (etaTot ι π hι hπ hexact (p + 1) q (Finsupp.single (qs', ks) c)))
    let Ptail : E0Chain ι (p + 2) q →ₗ[ℤ] E0Chain ι (p + 2) q :=
      ∑ r ∈ Finset.range q, ((-1 : ℤ) ^ (r + 1)) • ((D.T q) ^ (r + 1))
    have hP_split : D.P q = LinearMap.id + Ptail := by
      unfold BPLData.P Ptail
      rw [Finset.sum_range_succ', pow_zero, pow_zero, one_smul]
      exact add_comm _ (1 : Module.End ℤ (E0Chain ι (p + 2) q))
    have hPtail_mem : ∀ w ∈ (Ptail v0).support, w.1.1 ⟨0, by omega⟩ ∈ ι.range := by
      intro w hw
      simp only [Ptail, LinearMap.sum_apply, LinearMap.smul_apply] at hw
      have hne := Finsupp.mem_support_iff.mp hw
      obtain ⟨r, _, hwr⟩ : ∃ r ∈ Finset.range q,
          w ∈ (((-1 : ℤ) ^ (r + 1)) • ((D.T q) ^ (r + 1)) v0).support := by
        by_contra hall; push Not at hall; apply hne
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun r hr => Finsupp.notMem_support_iff.mp (hall r hr)
      have hfo := peelBPL_T_pow_firstOut ι π hι hπ hexact (r + 1) v0 w (Finsupp.support_smul hwr)
      exact mem_range_of_lt_firstOut ι w (by dsimp only; omega)
    have hv0_split : v0 =
        (∑ m : Fin (q + 1),
          ((-1 : ℤ) ^ m.1) • Finsupp.single (prefSlideE0 ι π hι hπ hexact qs ks m) c) +
        D.iota0 q (Finsupp.mapDomain (fun y => (u0, y)) rest') := by
      dsimp only [v0]
      rw [heta', Finsupp.mapDomain_add, map_add, Finsupp.mapDomain_finsetSum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finsupp.mapDomain_smul, map_zsmul, Finsupp.mapDomain_single]
      congr 1
      change iota0Step ι π hπ hexact (p + 1) q
        (Finsupp.single (u0, prefSlideE0 ι π hι hπ hexact qs' ks m) c) =
        Finsupp.single (prefSlideE0 ι π hι hπ hexact qs ks m) c
      rw [iota0Step_single]
      dsimp only [u0, qs', prefSlideE0]
      rw [← prefSlideTuple_succ ι π hπ qs ks m]
      exact mkE0LM_of_mem ι (prefSlideE0 ι π hι hπ hexact qs ks m) c
    let rest := D.iota0 q (Finsupp.mapDomain (fun y => (u0, y)) rest') + Ptail v0
    refine ⟨rest, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
      · rw [← Finsupp.sum_single rest', Finsupp.sum, Finsupp.mapDomain_finsetSum, map_sum] at hw1
        have hne := Finsupp.mem_support_iff.mp hw1
        obtain ⟨y, hy, hwy⟩ : ∃ y ∈ rest'.support,
            w ∈ (D.iota0 q (Finsupp.mapDomain (fun z => (u0, z))
              (Finsupp.single y (rest' y)))).support := by
          by_contra hall; push Not at hall; apply hne
          rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun y hy => Finsupp.notMem_support_iff.mp (hall y hy)
        rw [Finsupp.mapDomain_single] at hwy
        change w ∈ (iota0Step ι π hπ hexact (p + 1) q
          (Finsupp.single (u0, y) (rest' y))).support at hwy
        rw [iota0Step_single] at hwy
        unfold mkE0LM at hwy
        split_ifs at hwy with hcond
        · rw [Finsupp.lsingle_apply] at hwy
          have hweq : w = ⟨⟨consTuple (mkSec π hπ u0.1) y.1.1, hcond.1⟩, hcond.2⟩ := by
            simpa using Finsupp.support_single_subset hwy
          rcases hrest' y hy with ⟨j, hj⟩
          refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
          rw [hweq]
          change consTuple (mkSec π hπ u0.1) y.1.1 ⟨j.1 + 1, by omega⟩ ∈ ι.range
          unfold consTuple; rw [dif_neg (by dsimp only; omega)]
          exact hj
        · simp at hwy
      · exact ⟨⟨0, by omega⟩, hPtail_mem w hw2⟩
    · conv_lhs =>
        rw [hstart, hP_split, LinearMap.add_apply, LinearMap.id_apply]
        arg 1
        rw [hv0_split]
      exact add_assoc _ _ _

/-! #### Degree-casting isomorphism `castBarChain` and `countOutK` preservation lemmas -/

def castNormTuple {Γ : Type u} [One Γ] {n m : ℕ} (h : n = m) (x : NormTuple Γ n) :
    NormTuple Γ m :=
  ⟨fun i => x.1 ⟨i.1, by have := i.2; omega⟩, fun i => x.2 _⟩

lemma countOutK_castNormTuple {n m : ℕ} (h : n = m) (x : NormTuple G n) :
    countOutK ι (castNormTuple h x).1 = countOutK ι x.1 := by
  subst h; rfl

noncomputable def castBarChain {Γ : Type u} [One Γ] {n m : ℕ} (h : n = m) :
    BarChain Γ n ≃ₗ[ℤ] BarChain Γ m :=
  { toLinearMap := Finsupp.lmapDomain ℤ ℤ (castNormTuple h)
    invFun := Finsupp.lmapDomain ℤ ℤ (castNormTuple h.symm)
    left_inv := fun v => by
      subst h
      have h1 : castNormTuple (Γ := Γ) (rfl : n = n) = id := by funext x; ext i; rfl
      simp [h1]
    right_inv := fun v => by
      subst h
      have h1 : castNormTuple (Γ := Γ) (rfl : n = n) = id := by funext x; ext i; rfl
      simp [h1] }

lemma castBarChain_single {Γ : Type u} [One Γ] {n m : ℕ} (h : n = m)
    (x : NormTuple Γ n) (c : ℤ) :
    castBarChain h (Finsupp.single x c) = Finsupp.single (castNormTuple h x) c := by
  change Finsupp.mapDomain (castNormTuple h) (Finsupp.single x c) = _
  exact Finsupp.mapDomain_single

lemma castBarChain_mem_filtSub {n m : ℕ} (h : n = m) (i : ℤ) (v : BarChain G n) :
    castBarChain h v ∈ filtSub ι i m ↔ v ∈ filtSub ι i n := by
  subst h
  have h1 : (castBarChain (Γ := G) (rfl : n = n) v) = v := by
    change Finsupp.mapDomain (castNormTuple (rfl : n = n)) v = v
    have hid : castNormTuple (Γ := G) (rfl : n = n) = id := by funext x; ext j; rfl
    rw [hid, Finsupp.mapDomain_id]
  rw [h1]

lemma countOutK_barFaceAll_merge_of_mem_K {n : ℕ} (x : Fin (n + 1) → G) (k : Fin (n + 2))
    (hk : 1 ≤ k.1 ∧ k.1 ≤ n)
    (hmem : x ⟨k.1 - 1, by omega⟩ ∈ ι.range ∨ x ⟨k.1, by omega⟩ ∈ ι.range) :
    countOutK ι (barFaceAll x k) = countOutK ι x := by
  have hle := countOutK_barFaceAll_le ι x k
  suffices hge : countOutK ι x ≤ countOutK ι (barFaceAll x k) by omega
  unfold countOutK
  rcases hmem with ht | ht
  · let f : Fin (n + 1) → Fin n := fun i =>
      if _h : i.1 < k.1 - 1 then ⟨i.1, by have := hk.2; omega⟩
      else ⟨i.1 - 1, by have := i.2; omega⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hne : i.1 ≠ k.1 - 1 := fun h => hi (by
        have : i = ⟨k.1 - 1, by omega⟩ := Fin.ext h; rw [this]; exact ht)
      dsimp only [f]; rw [barFaceAll_apply]
      by_cases hilt : i.1 < k.1 - 1
      · rw [dif_pos hilt, if_pos (by dsimp only; omega)]; exact hi
      · rw [dif_neg hilt, if_neg (by dsimp only; omega)]
        by_cases hieq : i.1 = k.1
        · rw [if_pos (by dsimp only; omega)]
          have hc : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n).castSucc = ⟨k.1 - 1, by omega⟩ := by
            ext; simp; omega
          have hs : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n).succ = i := by ext; simp; omega
          rw [hc, hs]; intro hmul
          have := Subgroup.mul_mem _ (Subgroup.inv_mem _ ht) hmul
          rw [inv_mul_cancel_left] at this; exact hi this
        · rw [if_neg (by dsimp only; omega)]
          have hs : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n).succ = i := by ext; simp; omega
          rw [hs]; exact hi
    · intro a ha b hb hab
      have hna : a.1 ≠ k.1 - 1 := fun h =>
        (Finset.mem_filter.mp ha).2
          (by have : a = ⟨k.1 - 1, by omega⟩ := Fin.ext h; rw [this]; exact ht)
      have hnb : b.1 ≠ k.1 - 1 := fun h =>
        (Finset.mem_filter.mp hb).2
          (by have : b = ⟨k.1 - 1, by omega⟩ := Fin.ext h; rw [this]; exact ht)
      have hv := congr_arg Fin.val hab; dsimp only [f] at hv
      split_ifs at hv <;> (ext; dsimp only at hv; omega)
  · let f : Fin (n + 1) → Fin n := fun i =>
      if _h : i.1 < k.1 then ⟨i.1, by have := hk.2; omega⟩
      else ⟨i.1 - 1, by have := i.2; omega⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hne : i.1 ≠ k.1 := fun h => hi (by
        have : i = ⟨k.1, by omega⟩ := Fin.ext h; rw [this]; exact ht)
      dsimp only [f]; rw [barFaceAll_apply]
      by_cases hilt : i.1 < k.1
      · rw [dif_pos hilt]
        by_cases hlt1 : i.1 + 1 < k.1
        · rw [if_pos (by dsimp only; omega)]; exact hi
        · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
          have hs : (⟨i.1, by omega⟩ : Fin n).succ = ⟨k.1, by omega⟩ := by ext; simp; omega
          rw [hs]; intro hmul
          have := Subgroup.mul_mem _ hmul (Subgroup.inv_mem _ ht)
          rw [mul_inv_cancel_right] at this; exact hi this
      · rw [dif_neg hilt, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
        have hs : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n).succ = i := by ext; simp; omega
        rw [hs]; exact hi
    · intro a ha b hb hab
      have hna : a.1 ≠ k.1 := fun h =>
        (Finset.mem_filter.mp ha).2
          (by have : a = ⟨k.1, by omega⟩ := Fin.ext h; rw [this]; exact ht)
      have hnb : b.1 ≠ k.1 := fun h =>
        (Finset.mem_filter.mp hb).2
          (by have : b = ⟨k.1, by omega⟩ := Fin.ext h; rw [this]; exact ht)
      have hv := congr_arg Fin.val hab; dsimp only [f] at hv
      split_ifs at hv <;> (ext; dsimp only at hv; omega)

lemma countOutK_barFaceAll_zero_of_mem_K {n : ℕ} (x : Fin (n + 1) → G)
    (hmem : x ⟨0, by omega⟩ ∈ ι.range) :
    countOutK ι (barFaceAll x ⟨0, by omega⟩) = countOutK ι x := by
  cases n with
  | zero =>
    have h0 : countOutK ι x = 0 := by
      unfold countOutK
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hnot; apply hnot
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [hi]; exact hmem
    have hle := countOutK_barFaceAll_le ι x ⟨0, by omega⟩
    omega
  | succ n =>
    have hle := countOutK_barFaceAll_le ι x ⟨0, by omega⟩
    suffices hge : countOutK ι x ≤ countOutK ι (barFaceAll x ⟨0, by omega⟩) by omega
    unfold countOutK
    refine Finset.card_le_card_of_injOn
      (fun i : Fin (n + 1 + 1) => (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (n + 1))) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi0 : 0 < i.1 := by
        by_contra h0
        have : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hi (this ▸ hmem)
      rw [barFaceAll_apply, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
      have hs : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (n + 1)).succ = i := by ext; simp; omega
      rw [hs]; exact hi
    · intro a ha b hb hab
      have ha0 : 0 < a.1 := by
        by_contra h0
        have : a = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact (Finset.mem_filter.mp ha).2 (this ▸ hmem)
      have hb0 : 0 < b.1 := by
        by_contra h0
        have : b = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact (Finset.mem_filter.mp hb).2 (this ▸ hmem)
      have hv := congr_arg Fin.val hab; dsimp only at hv; ext; omega

lemma countOutK_barFaceAll_last_of_mem_K {n : ℕ} (x : Fin (n + 1) → G)
    (hmem : x ⟨n, by omega⟩ ∈ ι.range) :
    countOutK ι (barFaceAll x ⟨n + 1, by omega⟩) = countOutK ι x := by
  cases n with
  | zero =>
    have h0 : countOutK ι x = 0 := by
      unfold countOutK
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hnot; apply hnot
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
      rw [hi]; exact hmem
    have hle := countOutK_barFaceAll_le ι x ⟨0 + 1, by omega⟩
    omega
  | succ n =>
    have hle := countOutK_barFaceAll_le ι x ⟨n + 1 + 1, by omega⟩
    suffices hge : countOutK ι x ≤ countOutK ι (barFaceAll x ⟨n + 1 + 1, by omega⟩) by omega
    unfold countOutK
    refine Finset.card_le_card_of_injOn
      (fun i : Fin (n + 1 + 1) => (⟨min i.1 n, by omega⟩ : Fin (n + 1))) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hlt : i.1 < n + 1 := by
        have hne : i.1 ≠ n + 1 := fun h =>
          hi (by have : i = ⟨n + 1, by omega⟩ := Fin.ext h; rw [this]; exact hmem)
        have := i.2; omega
      rw [barFaceAll_apply, if_pos (by dsimp only; omega)]
      have hcast : (⟨min i.1 n, by omega⟩ : Fin (n + 1)).castSucc = i := by ext; simp; omega
      rw [hcast]; exact hi
    · intro a ha b hb hab
      have hltA : a.1 < n + 1 := by
        have hne : a.1 ≠ n + 1 := fun h =>
          (Finset.mem_filter.mp ha).2
            (by have : a = ⟨n + 1, by omega⟩ := Fin.ext h; rw [this]; exact hmem)
        have := a.2; omega
      have hltB : b.1 < n + 1 := by
        have hne : b.1 ≠ n + 1 := fun h =>
          (Finset.mem_filter.mp hb).2
            (by have : b = ⟨n + 1, by omega⟩ := Fin.ext h; rw [this]; exact hmem)
        have := b.2; omega
      have hv := congr_arg Fin.val hab; dsimp only at hv; ext; omega

lemma epsTot_projE0_barDiff_eq_zero_of_prefix_mem {p q : ℕ} (w : E0Tuple ι (p + 1) q) (c : ℤ)
    (j : Fin p) (hj : w.1.1 ⟨j.1, by omega⟩ ∈ ι.range) :
    epsTot ι π hι hexact p q
      (projE0 ι p q
        (barDiff G (p + q)
          (castBarChain (Nat.add_right_comm p 1 q)
            (inclE0 ι (p + 1) q (Finsupp.single w c))))) = 0 := by
  simp only [inclE0, Finsupp.lsum_single, Finsupp.lsingle_apply, castBarChain_single]
  let wc := castNormTuple (Nat.add_right_comm p 1 q) w.1
  have hwc_cnt : countOutK ι wc.1 = p + 1 :=
    (countOutK_castNormTuple ι (Nat.add_right_comm p 1 q) w.1).trans w.2
  have hwc_j : wc.1 ⟨j.1, by omega⟩ ∈ ι.range := hj
  rw [barDiff, barDiffCoeff_eq_sum_barFaceAll, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hact : barActAll (1 : G →* Module.End ℤ ℤ) wc.1 k c = c := by
    unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
  rw [hact, map_zsmul, map_zsmul, projE0_mkBarCoeffLM]
  suffices h0 : epsTot ι π hι hexact p q
      (mkE0LM ι p q (barFaceAll (n := p + q) wc.1 k) c) = 0 by
    rw [h0, smul_zero]
  let y : Fin (p + q) → G := barFaceAll (n := p + q) wc.1 k
  change epsTot ι π hι hexact p q (mkE0LM ι p q y c) = 0
  by_cases h1 : k.1 < j.1 + 1
  · by_cases hkj : k.1 = j.1
    · by_cases hk0 : k.1 = 0
      · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
        have hcnt : countOutK ι y = p + 1 := by
          dsimp only [y]; rw [hkeq]
          exact (countOutK_barFaceAll_zero_of_mem_K ι wc.1
            (by convert hwc_j using 2; ext; simp; omega)).trans hwc_cnt
        rw [mkE0LM_eq_zero_of_count_ne ι y (by omega), LinearMap.zero_apply, map_zero]
      · have hcnt : countOutK ι y = p + 1 :=
          (countOutK_barFaceAll_merge_of_mem_K ι wc.1 k ⟨by omega, by omega⟩
            (Or.inr (by convert hwc_j using 2; ext; exact hkj))).trans hwc_cnt
        rw [mkE0LM_eq_zero_of_count_ne ι y (by omega), LinearMap.zero_apply, map_zero]
    · unfold mkE0LM
      split_ifs with hcond
      · rw [Finsupp.lsingle_apply]
        refine epsTot_single_eq_zero_of_prefix_mem ι π hι hexact _ c ⟨j.1 - 1, by omega⟩ ?_
        change y ⟨j.1 - 1, by omega⟩ ∈ ι.range
        dsimp only [y]
        rw [barFaceAll_apply, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]
        have hs : (⟨j.1 - 1, by omega⟩ : Fin (p + q)).succ = ⟨j.1, by omega⟩ := by
          ext; simp; omega
        rw [hs]; exact hwc_j
      · rw [LinearMap.zero_apply, map_zero]
  · by_cases h2 : k.1 = j.1 + 1
    · have hcnt : countOutK ι y = p + 1 :=
        (countOutK_barFaceAll_merge_of_mem_K ι wc.1 k ⟨by omega, by omega⟩
          (Or.inl (by convert hwc_j using 2; ext; simp; omega))).trans hwc_cnt
      rw [mkE0LM_eq_zero_of_count_ne ι y (by omega), LinearMap.zero_apply, map_zero]
    · unfold mkE0LM
      split_ifs with hcond
      · rw [Finsupp.lsingle_apply]
        refine epsTot_single_eq_zero_of_prefix_mem ι π hι hexact _ c j ?_
        change y ⟨j.1, by omega⟩ ∈ ι.range
        dsimp only [y]
        rw [barFaceAll_apply, if_pos (by dsimp only; omega)]
        exact hwc_j
      · rw [LinearMap.zero_apply, map_zero]

noncomputable def mkPairQ {p q : ℕ} (qs : Fin p → Q) (ks : NormTuple K q) :
    ℤ →ₗ[ℤ] PairChain Q K p q :=
  if h : ∀ i : Fin p, qs i ≠ 1 then Finsupp.lsingle (⟨qs, h⟩, ks) else 0

include hι hexact in
noncomputable def barDiffPairSec (p q : ℕ) :
    PairChain Q K (p + 1) q →ₗ[ℤ] PairChain Q K p q :=
  Finsupp.lsum ℤ fun pair =>
    mkPairQ (barFace0 pair.1.1) pair.2 +
    (∑ r : Fin p, ((-1 : ℤ) ^ (r.1 + 1)) • mkPairQ (barFaceInner pair.1.1 r) pair.2) +
    ((-1 : ℤ) ^ (p + 1)) •
      mkPairQ (barFaceLast pair.1.1)
        (conjKTuple ι π hι hexact (mkSec π hπ (pair.1.1 (Fin.last p))) pair.2)

/-- Exact chain-level `d¹` formula:
`epsTot ∘ projE0 ∘ barDiff ∘ castBarChain ∘ inclE0 ∘ etaTot = barDiffPairSec`! -/
theorem epsTot_projE0_barDiff_etaTot (p q : ℕ) :
    ((epsTot ι π hι hexact p q).comp
      ((projE0 ι p q).comp
        ((barDiff G (p + q)).comp
          ((castBarChain (Nat.add_right_comm p 1 q)).toLinearMap.comp
            ((inclE0 ι (p + 1) q).comp (etaTot ι π hι hπ hexact (p + 1) q)))))) =
      barDiffPairSec ι π hι hπ hexact p q := by
  refine Finsupp.lhom_ext' fun ⟨qs, ks⟩ => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
  rcases etaTot_succ_decomp ι π hι hπ hexact p q qs ks c with ⟨rest, hrest, hdecomp⟩
  rw [hdecomp, map_add, map_add, map_add, map_add, map_add]
  have hrest_zero : epsTot ι π hι hexact p q
      (projE0 ι p q (barDiff G (p + q)
        (castBarChain (Nat.add_right_comm p 1 q) (inclE0 ι (p + 1) q rest)))) = 0 := by
    rw [← Finsupp.sum_single rest, Finsupp.sum, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rcases hrest w hw with ⟨j, hj⟩
    exact epsTot_projE0_barDiff_eq_zero_of_prefix_mem ι π hι hexact w (rest w) j hj
  rw [hrest_zero, add_zero]
  rw [map_sum, map_sum, map_sum, map_sum, map_sum]
  let gp := mkSec π hπ (qs.1 (Fin.last p))
  -- Compute each (m, k) face contribution of castNormTuple (prefSlideE0 qs ks m)!
  have hterm : ∀ (m : Fin (q + 1)) (k : Fin (p + q + 2)),
      epsTot ι π hι hexact p q
        (mkE0LM ι p q
          (barFaceAll (n := p + q)
            (castNormTuple (Nat.add_right_comm p 1 q)
              (prefSlideE0 ι π hι hπ hexact qs ks m).1).1 k) c) =
        if hm0 : m.1 = 0 ∧ k.1 = 0 then mkPairQ (barFace0 qs.1) ks c
        else if hmin : m.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ p then
          mkPairQ (barFaceInner qs.1 ⟨k.1 - 1, by omega⟩) ks c
        else if hmlast : m.1 = q ∧ k.1 = p + q + 1 then
          mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c
        else 0 := by
    intro m k
    let w := prefSlideE0 ι π hι hπ hexact qs ks m
    let wc := castNormTuple (Nat.add_right_comm p 1 q) w.1
    let y : Fin (p + q) → G := barFaceAll (n := p + q) wc.1 k
    have hwc_cnt : countOutK ι wc.1 = p + 1 :=
      (countOutK_castNormTuple ι (Nat.add_right_comm p 1 q) w.1).trans w.2
    change epsTot ι π hι hexact p q (mkE0LM ι p q y c) = _
    have hw_out : ∀ j : Fin (p + q + 1),
        wc.1 j ∉ ι.range ↔ (j.1 < p ∨ j.1 = p + m.1) := by
      intro j
      change prefSlideTuple ι π hπ qs ks m ⟨j.1, by have := j.2; omega⟩ ∉ ι.range ↔ _
      unfold prefSlideTuple
      by_cases hjp : j.1 < p
      · rw [dif_pos (by dsimp only; exact hjp)]
        exact ⟨fun _ => Or.inl hjp, fun _ => mkSec_not_mem_range ι π hπ hexact (qs.2 _)⟩
      · rw [dif_neg (by dsimp only; exact hjp)]
        unfold slideTuple
        by_cases h1 : j.1 - p < m.1
        · rw [dif_pos (by dsimp only; exact h1), ← ι_conjKFun ι π hι hexact]
          exact ⟨fun h => (h ⟨_, rfl⟩).elim, fun h => by omega⟩
        · rw [dif_neg (by dsimp only; exact h1)]
          by_cases h2 : j.1 - p = m.1
          · rw [dif_pos (by dsimp only; exact h2)]
            exact ⟨fun _ => Or.inr (by omega),
              fun _ => mkSec_not_mem_range ι π hπ hexact (qs.2 _)⟩
          · rw [dif_neg (by dsimp only; exact h2)]
            exact ⟨fun h => (h ⟨_, rfl⟩).elim, fun h => by omega⟩
    have hmerge_K_kill : ∀ (hk : 1 ≤ k.1 ∧ k.1 ≤ p + q),
        (wc.1 ⟨k.1 - 1, by have := hk.2; omega⟩ ∈ ι.range ∨
          wc.1 ⟨k.1, by have := hk.2; omega⟩ ∈ ι.range) →
        epsTot ι π hι hexact p q (mkE0LM ι p q y c) = 0 := by
      intro hk hmemK
      have hcnt : countOutK ι y = p + 1 :=
        (countOutK_barFaceAll_merge_of_mem_K ι wc.1 k hk hmemK).trans hwc_cnt
      rw [mkE0LM_eq_zero_of_count_ne ι y (by omega), LinearMap.zero_apply, map_zero]
    have hdrop_last_K_kill : k.1 = p + q + 1 → wc.1 ⟨p + q, by omega⟩ ∈ ι.range →
        epsTot ι π hι hexact p q (mkE0LM ι p q y c) = 0 := by
      intro hkl hmemK
      have hkeq : k = ⟨p + q + 1, by omega⟩ := Fin.ext hkl
      have hcnt : countOutK ι y = p + 1 := by
        dsimp only [y]; rw [hkeq]
        exact (countOutK_barFaceAll_last_of_mem_K ι wc.1 hmemK).trans hwc_cnt
      rw [mkE0LM_eq_zero_of_count_ne ι y (by omega), LinearMap.zero_apply, map_zero]
    -- Now split on the three surviving cases vs zero!
    by_cases hm0 : m.1 = 0 ∧ k.1 = 0
    · rw [dif_pos hm0]
      have hy_val : ∀ j : Fin (p + q),
          y j = if _h : j.1 < p then mkSec π hπ (barFace0 qs.1 ⟨j.1, by omega⟩)
                else ι (ks.1 ⟨j.1 - p, by have := j.2; omega⟩) := by
        intro j; dsimp only [y, wc, castNormTuple, w, prefSlideE0, prefSlideTuple]
        rw [barFaceAll_apply, if_neg (by omega), if_neg (by omega)]
        by_cases hjp : j.1 < p
        · rw [dif_pos hjp]
          by_cases h1 : j.1 + 1 < p
          · rw [dif_pos (by simp; omega)]; rfl
          · rw [dif_neg (by simp; omega)]
            unfold slideTuple
            rw [dif_neg (by simp [hm0.1]), dif_pos (by simp [hm0.1]; omega)]
            congr 1; exact congr_arg qs.1 (Fin.ext (by simp; omega))
        · rw [dif_neg hjp, dif_neg (by simp; omega)]
          unfold slideTuple
          rw [dif_neg (by simp [hm0.1]), dif_neg (by simp [hm0.1]; omega)]
          congr 1; exact congr_arg ks.1 (Fin.ext (by simp; omega))
      have hbf0_norm : ∀ i : Fin p, barFace0 qs.1 i ≠ 1 := fun i => qs.2 _
      have hnorm_y : ∀ j : Fin (p + q), y j ≠ 1 := by
        intro j; rw [hy_val j]; split_ifs
        · exact mkSec_ne_one π hπ (hbf0_norm _)
        · intro h; exact ks.2 _ (hι (h.trans (map_one ι).symm))
      have hcnt_y : countOutK ι y = p := by
        unfold countOutK
        have hset : (Finset.univ.filter fun j : Fin (p + q) => y j ∉ ι.range) =
            Finset.univ.filter (fun j : Fin (p + q) => j.1 < p) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hy_val j]
          split_ifs with h
          · exact ⟨fun _ => h, fun _ => mkSec_not_mem_range ι π hπ hexact (hbf0_norm _)⟩
          · exact ⟨fun hn => (hn ⟨_, rfl⟩).elim, fun h' => (h h').elim⟩
        rw [hset]
        refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin p))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => by have hv := congr_arg Fin.val h; exact Fin.ext hv)
          (fun i _ => ⟨⟨i.1, by omega⟩, by simp, by ext; simp⟩) |>.trans (by simp)
      let xy : E0Tuple ι p q := ⟨⟨y, hnorm_y⟩, hcnt_y⟩
      rw [mkE0LM_of_mem ι xy c]
      unfold mkPairQ; rw [dif_pos hbf0_norm, Finsupp.lsingle_apply]
      refine epsTot_single_of_prefix_out ι π hι hexact xy c ⟨barFace0 qs.1, hbf0_norm⟩ ks ?_ ?_
      · intro i; dsimp only [xy]; rw [hy_val _, dif_pos (by dsimp only; exact i.2), pi_mkSec]
      · intro j; dsimp only [xy]; rw [hy_val _, dif_neg (by dsimp only; omega)]
        congr 1; exact congr_arg ks.1 (Fin.ext (by simp))
    · rw [dif_neg hm0]
      by_cases hmin : m.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ p
      · rw [dif_pos hmin]
        let r : Fin p := ⟨k.1 - 1, by omega⟩
        have hy_val : ∀ j : Fin (p + q),
            y j = if _h1 : j.1 < r.1 then mkSec π hπ (qs.1 ⟨j.1, by omega⟩)
                  else if _h2 : j.1 = r.1 then
                    mkSec π hπ (qs.1 r.castSucc) * mkSec π hπ (qs.1 r.succ)
                  else if _h3 : j.1 < p then mkSec π hπ (qs.1 ⟨j.1 + 1, by omega⟩)
                  else ι (ks.1 ⟨j.1 - p, by have := j.2; omega⟩) := by
          intro j; dsimp only [y, wc, castNormTuple, w, prefSlideE0, prefSlideTuple]
          rw [barFaceAll_apply]
          by_cases h1 : j.1 < r.1
          · rw [if_pos (by dsimp only [r] at h1 ⊢; omega), dif_pos h1, dif_pos (by simp; omega)]
            rfl
          · rw [dif_neg h1]
            by_cases h2 : j.1 = r.1
            · rw [if_neg (by dsimp only [r] at h2 ⊢; omega),
                if_pos (by dsimp only [r] at h2 ⊢; omega), dif_pos h2, dif_pos (by simp; omega)]
              by_cases hr1 : r.1 + 1 < p
              · rw [dif_pos (by simp; omega)]
                congr 1
                · congr 1; exact congr_arg qs.1 (Fin.ext (by simp [h2]))
                · congr 1; exact congr_arg qs.1 (Fin.ext (by simp [h2]))
              · rw [dif_neg (by simp; omega)]
                unfold slideTuple
                rw [dif_neg (by simp [hmin.1]), dif_pos (by simp [hmin.1]; omega)]
                congr 1
                · congr 1; exact congr_arg qs.1 (Fin.ext (by simp [h2]))
                · congr 1; exact congr_arg qs.1 (Fin.ext (by simp; omega))
            · rw [if_neg (by dsimp only [r] at h1 h2 ⊢; omega),
                if_neg (by dsimp only [r] at h1 h2 ⊢; omega), dif_neg h2]
              by_cases h3 : j.1 < p
              · rw [dif_pos h3]
                by_cases h3' : j.1 + 1 < p
                · rw [dif_pos (by simp; omega)]; rfl
                · rw [dif_neg (by simp; omega)]
                  unfold slideTuple
                  rw [dif_neg (by simp [hmin.1]), dif_pos (by simp [hmin.1]; omega)]
                  congr 1; exact congr_arg qs.1 (Fin.ext (by simp; omega))
              · rw [dif_neg h3, dif_neg (by simp; omega)]
                unfold slideTuple
                rw [dif_neg (by simp [hmin.1]), dif_neg (by simp [hmin.1]; omega)]
                congr 1; exact congr_arg ks.1 (Fin.ext (by simp; omega))
        have hpi_prod : π (mkSec π hπ (qs.1 r.castSucc) * mkSec π hπ (qs.1 r.succ)) =
            qs.1 r.castSucc * qs.1 r.succ := by
          rw [map_mul, pi_mkSec, pi_mkSec]
        by_cases hprod1 : qs.1 r.castSucc * qs.1 r.succ = 1
        · -- Product in Q is 1: BOTH sides vanish!
          have hmemK : mkSec π hπ (qs.1 r.castSucc) * mkSec π hπ (qs.1 r.succ) ∈ ι.range := by
            rw [hexact, MonoidHom.mem_ker, hpi_prod, hprod1]
          have hbf_zero : mkPairQ (barFaceInner qs.1 r) ks c = 0 := by
            unfold mkPairQ
            have hhas1 : ¬ ∀ i : Fin p, barFaceInner qs.1 r i ≠ 1 := by
              intro h; apply h r; unfold barFaceInner; rw [if_neg (lt_irrefl _), if_pos rfl]
              exact hprod1
            rw [dif_neg hhas1, LinearMap.zero_apply]
          rw [hbf_zero]
          unfold mkE0LM
          split_ifs with hcond
          · rw [Finsupp.lsingle_apply]
            refine epsTot_single_eq_zero_of_prefix_mem ι π hι hexact _ c r ?_
            change y ⟨r.1, by omega⟩ ∈ ι.range
            rw [hy_val _, dif_neg (by dsimp only; omega), dif_pos rfl]
            exact hmemK
          · rw [LinearMap.zero_apply, map_zero]
        · -- Product in Q ≠ 1: y is normalized with countOutK = p and slots 0..p-1 out of K!
          have hprod_out : mkSec π hπ (qs.1 r.castSucc) * mkSec π hπ (qs.1 r.succ) ∉ ι.range := by
            rw [hexact, MonoidHom.mem_ker, hpi_prod]; exact hprod1
          have hprod_ne1 : mkSec π hπ (qs.1 r.castSucc) * mkSec π hπ (qs.1 r.succ) ≠ 1 := fun h =>
            hprod_out (by rw [h]; exact Subgroup.one_mem _)
          have hbf_norm : ∀ i : Fin p, barFaceInner qs.1 r i ≠ 1 := by
            intro i; unfold barFaceInner; split_ifs
            · exact qs.2 _
            · exact hprod1
            · exact qs.2 _
          have hnorm_y : ∀ j : Fin (p + q), y j ≠ 1 := by
            intro j; rw [hy_val j]; split_ifs
            · exact mkSec_ne_one π hπ (qs.2 _)
            · exact hprod_ne1
            · exact mkSec_ne_one π hπ (qs.2 _)
            · intro h; exact ks.2 _ (hι (h.trans (map_one ι).symm))
          have hcnt_y : countOutK ι y = p := by
            unfold countOutK
            have hset : (Finset.univ.filter fun j : Fin (p + q) => y j ∉ ι.range) =
                Finset.univ.filter (fun j : Fin (p + q) => j.1 < p) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hy_val j]
              split_ifs with h1 h2 h3
              · exact ⟨fun _ => by omega, fun _ => mkSec_not_mem_range ι π hπ hexact (qs.2 _)⟩
              · exact ⟨fun _ => by omega, fun _ => hprod_out⟩
              · exact ⟨fun _ => h3, fun _ => mkSec_not_mem_range ι π hπ hexact (qs.2 _)⟩
              · exact ⟨fun hn => (hn ⟨_, rfl⟩).elim, fun h' => (h3 h').elim⟩
            rw [hset]
            refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin p))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => by have hv := congr_arg Fin.val h; exact Fin.ext hv)
              (fun i _ => ⟨⟨i.1, by omega⟩, by simp, by ext; simp⟩) |>.trans (by simp)
          let xy : E0Tuple ι p q := ⟨⟨y, hnorm_y⟩, hcnt_y⟩
          rw [mkE0LM_of_mem ι xy c]
          unfold mkPairQ; rw [dif_pos hbf_norm, Finsupp.lsingle_apply]
          refine epsTot_single_of_prefix_out ι π hι hexact xy c
            ⟨barFaceInner qs.1 r, hbf_norm⟩ ks ?_ ?_
          · intro i; dsimp only [xy]; rw [hy_val _]; unfold barFaceInner
            by_cases h1 : i.1 < r.1
            · rw [dif_pos (by dsimp only; exact h1), if_pos h1, pi_mkSec]; rfl
            · rw [dif_neg (by dsimp only; exact h1), if_neg h1]
              by_cases h2 : i.1 = r.1
              · rw [dif_pos (by dsimp only; exact h2), if_pos h2, hpi_prod]
              · rw [dif_neg (by dsimp only; exact h2), if_neg h2,
                  dif_pos (by dsimp only; exact i.2), pi_mkSec]; rfl
          · intro j; dsimp only [xy]
            rw [hy_val _, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
              dif_neg (by dsimp only; omega)]
            congr 1; exact congr_arg ks.1 (Fin.ext (by simp))
      · rw [dif_neg hmin]
        by_cases hmlast : m.1 = q ∧ k.1 = p + q + 1
        · rw [dif_pos hmlast]
          have hy_val : ∀ j : Fin (p + q),
              y j = if _h : j.1 < p then mkSec π hπ (barFaceLast qs.1 ⟨j.1, by omega⟩)
                    else ι ((conjKTuple ι π hι hexact gp ks).1
                      ⟨j.1 - p, by have := j.2; omega⟩) := by
            intro j; dsimp only [y, wc, castNormTuple, w, prefSlideE0, prefSlideTuple]
            rw [barFaceAll_apply, if_pos (by have := j.2; omega)]
            by_cases hjp : j.1 < p
            · rw [dif_pos (by simp; omega), dif_pos hjp]; rfl
            · rw [dif_neg (by simp; omega), dif_neg hjp]
              unfold slideTuple conjKTuple
              rw [dif_pos (by have := j.2; simp [hmlast.1]; omega), ← ι_conjKFun ι π hι hexact]
              rfl
          have hbfl_norm : ∀ i : Fin p, barFaceLast qs.1 i ≠ 1 := fun i => qs.2 _
          have hnorm_y : ∀ j : Fin (p + q), y j ≠ 1 := by
            intro j; rw [hy_val j]; split_ifs
            · exact mkSec_ne_one π hπ (hbfl_norm _)
            · intro h; exact (conjKTuple ι π hι hexact gp ks).2 _ (hι (h.trans (map_one ι).symm))
          have hcnt_y : countOutK ι y = p := by
            unfold countOutK
            have hset : (Finset.univ.filter fun j : Fin (p + q) => y j ∉ ι.range) =
                Finset.univ.filter (fun j : Fin (p + q) => j.1 < p) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hy_val j]
              split_ifs with h
              · exact ⟨fun _ => h, fun _ => mkSec_not_mem_range ι π hπ hexact (hbfl_norm _)⟩
              · exact ⟨fun hn => (hn ⟨_, rfl⟩).elim, fun h' => (h h').elim⟩
            rw [hset]
            refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin p))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => by have hv := congr_arg Fin.val h; exact Fin.ext hv)
              (fun i _ => ⟨⟨i.1, by omega⟩, by simp, by ext; simp⟩) |>.trans (by simp)
          let xy : E0Tuple ι p q := ⟨⟨y, hnorm_y⟩, hcnt_y⟩
          rw [mkE0LM_of_mem ι xy c]
          unfold mkPairQ; rw [dif_pos hbfl_norm, Finsupp.lsingle_apply]
          refine epsTot_single_of_prefix_out ι π hι hexact xy c ⟨barFaceLast qs.1, hbfl_norm⟩
            (conjKTuple ι π hι hexact gp ks) ?_ ?_
          · intro i; dsimp only [xy]; rw [hy_val _, dif_pos (by dsimp only; exact i.2), pi_mkSec]
          · intro j; dsimp only [xy]; rw [hy_val _, dif_neg (by dsimp only; omega)]
            congr 1; exact congr_arg (conjKTuple ι π hι hexact gp ks).1 (Fin.ext (by simp))
        · -- All other (m, k) pairs give 0!
          rw [dif_neg hmlast]
          by_cases hk_last : k.1 = p + q + 1
          · have hmq : m.1 < q := by have := m.2; omega
            have hmemK : wc.1 ⟨p + q, by omega⟩ ∈ ι.range := by
              by_contra hnot
              have := (hw_out ⟨p + q, by omega⟩).mp hnot; dsimp only at this; omega
            exact hdrop_last_K_kill hk_last hmemK
          · by_cases hk_hi : p + 1 ≤ k.1
            · have hmemK : wc.1 ⟨k.1 - 1, by omega⟩ ∈ ι.range ∨
                  wc.1 ⟨k.1, by omega⟩ ∈ ι.range := by
                by_cases h1 : k.1 - 1 = p + m.1
                · right; by_contra hnot
                  have := (hw_out ⟨k.1, by have := k.2; omega⟩).mp hnot
                  dsimp only at this; omega
                · left; by_contra hnot
                  have := (hw_out ⟨k.1 - 1, by have := k.2; omega⟩).mp hnot
                  dsimp only at this; omega
              exact hmerge_K_kill ⟨by omega, by have := k.2; omega⟩ hmemK
            · have hm_pos : 0 < m.1 := by omega
              by_cases hkp : k.1 = p
              · have hwpK : wc.1 ⟨p, by omega⟩ ∈ ι.range := by
                  by_contra hnot
                  have := (hw_out ⟨p, by omega⟩).mp hnot; dsimp only at this; omega
                by_cases hp0 : p = 0
                · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have h0p : (⟨0, by omega⟩ : Fin (p + q + 1)) = ⟨p, by omega⟩ :=
                    Fin.ext (by dsimp only; exact hp0.symm)
                  have hcnt : countOutK ι y = 1 := by
                    dsimp only [y]; rw [hk0]
                    have h := (countOutK_barFaceAll_zero_of_mem_K ι wc.1 (h0p ▸ hwpK)).trans hwc_cnt
                    omega
                  rw [mkE0LM_eq_zero_of_count_ne ι y (by omega), LinearMap.zero_apply, map_zero]
                · exact hmerge_K_kill ⟨by omega, by omega⟩
                    (Or.inr (by convert hwpK using 2; ext; exact hkp))
              · have hwpK : wc.1 ⟨p, by omega⟩ ∈ ι.range := by
                  by_contra hnot
                  have := (hw_out ⟨p, by omega⟩).mp hnot; dsimp only at this; omega
                unfold mkE0LM
                split_ifs with hcond
                · rw [Finsupp.lsingle_apply]
                  refine epsTot_single_eq_zero_of_prefix_mem ι π hι hexact _ c ⟨p - 1, by omega⟩ ?_
                  change y ⟨p - 1, by omega⟩ ∈ ι.range
                  dsimp only [y]
                  rw [barFaceAll_apply, if_neg (by dsimp only; omega),
                    if_neg (by dsimp only; omega)]
                  have hs : (⟨p - 1, by omega⟩ : Fin (p + q)).succ = ⟨p, by omega⟩ := by
                    ext; simp; omega
                  rw [hs]; exact hwpK
                · rw [LinearMap.zero_apply, map_zero]
  -- Now sum over m : Fin (q + 1) and k : Fin (p + q + 2)!
  have hdouble : (∑ m : Fin (q + 1),
      epsTot ι π hι hexact p q
        (projE0 ι p q
          (barDiff G (p + q)
            (castBarChain (Nat.add_right_comm p 1 q)
              (inclE0 ι (p + 1) q (((-1 : ℤ) ^ m.1) •
                Finsupp.single (prefSlideE0 ι π hι hπ hexact qs ks m) c)))))) =
      ∑ m : Fin (q + 1), ∑ k : Fin (p + q + 2),
        ((-1 : ℤ) ^ m.1) • ((-1 : ℤ) ^ k.1) •
          epsTot ι π hι hexact p q
            (mkE0LM ι p q
              (barFaceAll (n := p + q)
                (castNormTuple (Nat.add_right_comm p 1 q)
                  (prefSlideE0 ι π hι hπ hexact qs ks m).1).1 k) c) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_zsmul, inclE0, Finsupp.lsum_single, Finsupp.lsingle_apply, castBarChain_single]
    rw [barDiff, barDiffCoeff_eq_sum_barFaceAll, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hact : barActAll (1 : G →* Module.End ℤ ℤ)
        (castNormTuple (Nat.add_right_comm p 1 q)
          (prefSlideE0 ι π hι hπ hexact qs ks m).1).1 k c = c := by
      unfold barActAll; simp only [MonoidHom.one_apply]; split_ifs <;> rfl
    rw [hact, map_zsmul, map_zsmul, projE0_mkBarCoeffLM]
  rw [hdouble]
  simp only [hterm]
  -- Simplify RHS barDiffPairSec
  simp only [barDiffPairSec, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  -- Split the outer sum over m into m = 0, m = last q (if q > 0), and intermediate 0 < m < q!
  have hinner_m0 : (∑ k : Fin (p + q + 2),
      ((-1 : ℤ) ^ (0 : ℕ)) • ((-1 : ℤ) ^ k.1) •
        (if hm0 : (0 : ℕ) = 0 ∧ k.1 = 0 then mkPairQ (barFace0 qs.1) ks c
         else if hmin : (0 : ℕ) = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ p then
           mkPairQ (barFaceInner qs.1 ⟨k.1 - 1, by omega⟩) ks c
         else if hmlast : (0 : ℕ) = q ∧ k.1 = p + q + 1 then
           mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c
         else 0)) =
      mkPairQ (barFace0 qs.1) ks c +
      (∑ r : Fin p, ((-1 : ℤ) ^ (r.1 + 1)) • mkPairQ (barFaceInner qs.1 r) ks c) +
      (if q = 0 then ((-1 : ℤ) ^ (p + 1)) •
          mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c else 0) := by
    let f : Fin (p + q + 2) → PairChain Q K p q := fun k =>
      ((-1 : ℤ) ^ (0 : ℕ)) • ((-1 : ℤ) ^ k.1) •
        (if hm0 : (0 : ℕ) = 0 ∧ k.1 = 0 then mkPairQ (barFace0 qs.1) ks c
         else if hmin : (0 : ℕ) = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ p then
           mkPairQ (barFaceInner qs.1 ⟨k.1 - 1, by omega⟩) ks c
         else if hmlast : (0 : ℕ) = q ∧ k.1 = p + q + 1 then
           mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c
         else 0)
    change ∑ k : Fin (p + q + 2), f k = _
    -- Separate k = 0, 1 ≤ k ≤ p, and k = p + q + 1!
    have hsplit : ∑ k : Fin (p + q + 2), f k =
        f ⟨0, by omega⟩ +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 2) => 1 ≤ k.1 ∧ k.1 ≤ p), f k) +
        f ⟨p + q + 1, by omega⟩ := by
      have h0 : (⟨0, by omega⟩ : Fin (p + q + 2)) ∈ (Finset.univ : Finset (Fin (p + q + 2))) :=
        Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      have hlast : (⟨p + q + 1, by omega⟩ : Fin (p + q + 2)) ∈
          (Finset.univ : Finset (Fin (p + q + 2))).erase ⟨0, by omega⟩ := by
        simp [Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ hlast]
      have hmid : (∑ k ∈ ((Finset.univ : Finset (Fin (p + q + 2))).erase ⟨0, by omega⟩).erase
            ⟨p + q + 1, by omega⟩, f k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 2) => 1 ≤ k.1 ∧ k.1 ≤ p), f k := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
          refine ⟨fun h => ?_, ⟨fun h => ?_, trivial⟩⟩
          · have hv := congr_arg Fin.val h; dsimp only at hv; omega
          · have hv := congr_arg Fin.val h; dsimp only at hv; omega
        · intro k hk hnot
          simp only [Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and] at hk hnot
          have hne_last : k.1 ≠ p + q + 1 := fun h => hk.1 (Fin.ext h)
          have hne_zero : k.1 ≠ 0 := fun h => hk.2 (Fin.ext h)
          dsimp only [f]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), smul_zero, smul_zero]
      rw [hmid]; abel
    rw [hsplit]
    have hf0 : f ⟨0, by omega⟩ = mkPairQ (barFace0 qs.1) ks c := by
      dsimp only [f]; rw [dif_pos ⟨rfl, rfl⟩]; simp
    have hflast : f ⟨p + q + 1, by omega⟩ =
        if q = 0 then ((-1 : ℤ) ^ (p + 1)) •
          mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c else 0 := by
      dsimp only [f]
      rw [dif_neg (by omega), dif_neg (by omega)]
      by_cases hq0 : q = 0
      · rw [if_pos hq0, dif_pos ⟨hq0.symm, rfl⟩, pow_zero, one_smul]
        congr 1; rw [hq0, add_zero]
      · rw [if_neg hq0, dif_neg (by omega), smul_zero, smul_zero]
    have hfmid : (∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 2) => 1 ≤ k.1 ∧ k.1 ≤ p), f k) =
        ∑ r : Fin p, ((-1 : ℤ) ^ (r.1 + 1)) • mkPairQ (barFaceInner qs.1 r) ks c := by
      cases p with
      | zero =>
        have hempty : Finset.univ.filter
            (fun k : Fin (0 + q + 2) => 1 ≤ k.1 ∧ k.1 ≤ 0) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [hempty, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
      | succ p' =>
        refine Finset.sum_nbij'
          (fun k => ⟨(k.1 - 1) % (p' + 1), Nat.mod_lt _ (by omega)⟩)
          (fun r => ⟨r.1 + 1, by have := r.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun r _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := r.2; omega)
          (fun k hk => by
            have hkr := (Finset.mem_filter.mp hk).2
            ext; simp [Nat.mod_eq_of_lt (by omega : k.1 - 1 < p' + 1)]; omega)
          (fun r _ => by ext; simp [Nat.mod_eq_of_lt r.2]) ?_
        intro k hk
        have hkr := (Finset.mem_filter.mp hk).2
        dsimp only [f]
        rw [dif_neg (by omega), dif_pos ⟨rfl, hkr⟩, pow_zero, one_smul]
        have hmod : (k.1 - 1) % (p' + 1) = k.1 - 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨(k.1 - 1) % (p' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (p' + 1)) =
            ⟨k.1 - 1, by omega⟩ := Fin.ext hmod
        have hk1 : (k.1 - 1) % (p' + 1) + 1 = k.1 := by rw [hmod]; omega
        rw [hfin, hk1]
    rw [hf0, hfmid, hflast]
  by_cases hq0 : q = 0
  · subst hq0
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 1)]
    · dsimp only
      rw [hinner_m0, if_pos rfl]
    · intro m _ hm; exfalso; apply hm; ext; have := m.2; omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- q > 0: m = 0 gives face0 + inner faces; m = q gives (-1)^(p+1) • last; 0 < m < q gives 0.
    have h0_mem : (⟨0, by omega⟩ : Fin (q + 1)) ∈ (Finset.univ : Finset (Fin (q + 1))) :=
      Finset.mem_univ _
    have hq_mem : (⟨q, by omega⟩ : Fin (q + 1)) ∈
        (Finset.univ : Finset (Fin (q + 1))).erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hq_mem]
    have hmid_zero : ∑ m ∈ ((Finset.univ : Finset (Fin (q + 1))).erase ⟨0, by omega⟩).erase
          ⟨q, by omega⟩,
        ∑ k : Fin (p + q + 2),
          ((-1 : ℤ) ^ m.1) • ((-1 : ℤ) ^ k.1) •
            (if hm0 : m.1 = 0 ∧ k.1 = 0 then mkPairQ (barFace0 qs.1) ks c
             else if hmin : m.1 = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ p then
               mkPairQ (barFaceInner qs.1 ⟨k.1 - 1, by omega⟩) ks c
             else if hmlast : m.1 = q ∧ k.1 = p + q + 1 then
               mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c
             else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k _ => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
      have hneq : m.1 ≠ q := fun h => hm.1 (Fin.ext h)
      have hne0 : m.1 ≠ 0 := fun h => hm.2 (Fin.ext h)
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), smul_zero, smul_zero]
    rw [hmid_zero, add_zero]
    dsimp only
    rw [hinner_m0, if_neg hq0, add_zero]
    have hmq : (∑ k : Fin (p + q + 2),
        ((-1 : ℤ) ^ q) • ((-1 : ℤ) ^ k.1) •
          (if hm0 : q = 0 ∧ k.1 = 0 then mkPairQ (barFace0 qs.1) ks c
           else if hmin : q = 0 ∧ 1 ≤ k.1 ∧ k.1 ≤ p then
             mkPairQ (barFaceInner qs.1 ⟨k.1 - 1, by omega⟩) ks c
           else if hmlast : q = q ∧ k.1 = p + q + 1 then
             mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c
           else 0)) =
        ((-1 : ℤ) ^ (p + 1)) • mkPairQ (barFaceLast qs.1) (conjKTuple ι π hι hexact gp ks) c := by
      rw [Finset.sum_eq_single ⟨p + q + 1, by omega⟩]
      · rw [dif_neg (by omega), dif_neg (by omega), dif_pos ⟨rfl, rfl⟩, smul_smul, ← pow_add]
        have hsign : (-1 : ℤ) ^ (q + (p + q + 1)) = (-1 : ℤ) ^ (p + 1) := by
          have : q + (p + q + 1) = (p + 1) + 2 * q := by omega
          rw [this, pow_add, pow_mul]; norm_num
        rw [hsign]
      · intro k _ hkne
        have : k.1 ≠ p + q + 1 := fun h => hkne (Fin.ext h)
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), smul_zero, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmq]

/-! ### Part 5: Direct `E²`-Page Isomorphism, Stabilization, and Main Theorem -/

noncomputable def d0Out (p : ℕ) : (q : ℕ) → E0Chain ι p q →ₗ[ℤ] E0Chain ι p (q - 1)
  | 0 => 0
  | q + 1 => d0 ι p q

noncomputable def dPairOut (Q K : Type u) [One Q] [Group K] (p : ℕ) :
    (q : ℕ) → PairChain Q K p q →ₗ[ℤ] PairChain Q K p (q - 1)
  | 0 => 0
  | q + 1 => dPair Q K p q

lemma epsTot_comp_d0Out (p q : ℕ) :
    (epsTot ι π hι hexact p (q - 1)).comp (d0Out ι p q) =
      ((-1 : ℤ) ^ p) • (dPairOut Q K p q).comp (epsTot ι π hι hexact p q) := by
  cases q with
  | zero => simp [d0Out, dPairOut]
  | succ q => exact epsTot_comp_d0 ι π hι hexact p q

lemma d0Out_comp_etaTot (p q : ℕ) :
    (d0Out ι p q).comp (etaTot ι π hι hπ hexact p q) =
      ((-1 : ℤ) ^ p) • (etaTot ι π hι hπ hexact p (q - 1)).comp (dPairOut Q K p q) := by
  cases q with
  | zero => simp [d0Out, dPairOut]
  | succ q => exact d0_comp_etaTot ι π hι hπ hexact p q

lemma mem_filtSub_pred_iff_projE0_eq_zero (p q : ℕ) {v : BarChain G (p + q)}
    (hv : v ∈ filtSub ι (p : ℤ) (p + q)) :
    v ∈ filtSub ι ((p : ℤ) - 1) (p + q) ↔ projE0 ι p q v = 0 := by
  constructor
  · exact projE0_eq_zero_of_mem_filtSub_pred ι p q
  · intro h0
    have hsub := sub_inclE0_projE0_mem_filtSub_pred ι p q hv
    rw [h0, map_zero, sub_zero] at hsub
    exact hsub

lemma projE0_barDiff_eq_d0_projE0 (p q : ℕ) {v : BarChain G (p + (q + 1))}
    (hv : v ∈ filtSub ι (p : ℤ) (p + (q + 1))) :
    projE0 ι p q (barDiff G (p + q) v) = d0 ι p q (projE0 ι p (q + 1) v) := by
  have hsub := sub_inclE0_projE0_mem_filtSub_pred ι p (q + 1) hv
  have hd : barDiff G (p + q) (v - inclE0 ι p (q + 1) (projE0 ι p (q + 1) v)) ∈
      filtSub ι ((p : ℤ) - 1) (p + q) :=
    filtSub_diff_le ι ((p : ℤ) - 1) (p + q) ⟨_, hsub, rfl⟩
  have h0 := projE0_eq_zero_of_mem_filtSub_pred ι p q hd
  rw [map_sub, map_sub] at h0
  exact sub_eq_zero.mp h0

lemma barDiffOut_mem_filtSub_pred_iff (p q : ℕ) {z : BarChain G (p + q)}
    (hz : z ∈ filtSub ι (p : ℤ) (p + q)) :
    barDiffOut G (p + q) z ∈ filtSub ι ((p : ℤ) - 1) (p + q - 1) ↔
      d0Out ι p q (projE0 ι p q z) = 0 := by
  cases q with
  | zero =>
    simp only [d0Out, LinearMap.zero_apply, iff_true]
    cases p with
    | zero => simp [barDiffOut, barDiffOutCoeff]
    | succ p =>
      rw [filtSub_of_ge ι (by omega : ((p + 1 + 0 - 1 : ℕ) : ℤ) ≤ ((p + 1 : ℕ) : ℤ) - 1)]
      trivial
  | succ m =>
    have hdiff_in : barDiff G (p + m) z ∈ filtSub ι (p : ℤ) (p + m) :=
      filtSub_diff_le ι (p : ℤ) (p + m) ⟨z, hz, rfl⟩
    change barDiff G (p + m) z ∈ filtSub ι ((p : ℤ) - 1) (p + m) ↔
      d0 ι p m (projE0 ι p (m + 1) z) = 0
    rw [mem_filtSub_pred_iff_projE0_eq_zero ι p m hdiff_in,
      projE0_barDiff_eq_d0_projE0 ι p m hz]

lemma castBarChain_refl {Γ : Type u} [One Γ] {n : ℕ} (v : BarChain Γ n) :
    castBarChain (rfl : n = n) v = v := by
  change Finsupp.mapDomain (castNormTuple (rfl : n = n)) v = v
  have hid : castNormTuple (Γ := Γ) (rfl : n = n) = id := by funext x; ext i; rfl
  rw [hid, Finsupp.mapDomain_id]

lemma castBarChain_barDiffOut_eq_barDiff_aux {m n : ℕ} (h : m = n + 1) (v : BarChain G m) :
    castBarChain (by omega : m - 1 = n) (barDiffOut G m v) =
      barDiff G n (castBarChain h v) := by
  subst h
  rw [castBarChain_refl, castBarChain_refl]
  rfl

lemma castBarChain_barDiffOut_eq_barDiff (p q : ℕ) (v : BarChain G ((p + 1) + q)) :
    castBarChain (by omega : (p + 1) + q - 1 = p + q) (barDiffOut G ((p + 1) + q) v) =
      barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) v) :=
  castBarChain_barDiffOut_eq_barDiff_aux (Nat.add_right_comm p 1 q) v

lemma barDiffOut_comp_barDiff (n : ℕ) (v : BarChain G (n + 1)) :
    barDiffOut G n (barDiff G n v) = 0 := by
  cases n with
  | zero => simp [barDiffOut, barDiffOutCoeff]
  | succ m =>
    exact congr_arg (fun L => L v) (barDiffCoeff_comp_barDiffCoeff (1 : G →* Module.End ℤ ℤ) m)

/-! #### Slicing `PairChain Q K p q` and Quotienting to `BarChainCoeff Q (BarHomology K q) p` -/

noncomputable def sliceQ {p q : ℕ} (qs : NormTuple Q p) :
    PairChain Q K p q →ₗ[ℤ] BarChain K q :=
  Finsupp.lsum ℤ fun pair => if pair.1 = qs then Finsupp.lsingle pair.2 else 0

noncomputable def embedQ {p q : ℕ} (qs : NormTuple Q p) :
    BarChain K q →ₗ[ℤ] PairChain Q K p q :=
  Finsupp.lmapDomain ℤ ℤ (fun ks => (qs, ks))

lemma sliceQ_single {p q : ℕ} (qs qs' : NormTuple Q p) (ks : NormTuple K q) (c : ℤ) :
    sliceQ qs (Finsupp.single (qs', ks) c) = if qs' = qs then Finsupp.single ks c else 0 := by
  simp only [sliceQ, Finsupp.lsum_single]
  split_ifs <;> simp

lemma embedQ_single {p q : ℕ} (qs : NormTuple Q p) (ks : NormTuple K q) (c : ℤ) :
    embedQ qs (Finsupp.single ks c) = Finsupp.single (qs, ks) c := by
  change Finsupp.mapDomain (fun ks => (qs, ks)) (Finsupp.single ks c) = _
  exact Finsupp.mapDomain_single

lemma sliceQ_embedQ {p q : ℕ} (qs qs' : NormTuple Q p) (v : BarChain K q) :
    sliceQ qs (embedQ qs' v) = if qs' = qs then v else 0 := by
  refine Finsupp.induction_linear v (by simp)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb]; split_ifs <;> simp)
    (fun ks c => by rw [embedQ_single, sliceQ_single])

lemma sliceQ_apply {p q : ℕ} (qs : NormTuple Q p) (u : PairChain Q K p q) (ks : NormTuple K q) :
    sliceQ qs u ks = u (qs, ks) := by
  refine Finsupp.induction_linear u (by simp)
    (fun a b ha hb => by simp [ha, hb])
    (fun ⟨qs', ks'⟩ c => by
      rw [sliceQ_single]
      by_cases h : qs' = qs
      · subst h; rw [if_pos rfl]
        by_cases hk : ks' = ks
        · subst hk; simp
        · simp [hk]
      · rw [if_neg h, Finsupp.zero_apply, Finsupp.single_apply,
          if_neg (fun heq => h (congr_arg Prod.fst heq))])

lemma sum_embedQ_sliceQ {p q : ℕ} (u : PairChain Q K p q) :
    ∑ qs ∈ u.support.image Prod.fst, embedQ qs (sliceQ qs u) = u := by
  ext ⟨qs, ks⟩
  rw [Finsupp.finsetSum_apply]
  by_cases hmem : qs ∈ u.support.image Prod.fst
  · rw [Finset.sum_eq_single qs]
    · have h1 := sliceQ_apply qs (embedQ qs (sliceQ qs u)) ks
      rw [sliceQ_embedQ, if_pos rfl, sliceQ_apply] at h1
      exact h1.symm
    · intro qs' _ hne
      have h1 := sliceQ_apply qs (embedQ qs' (sliceQ qs' u)) ks
      rw [sliceQ_embedQ, if_neg hne, Finsupp.zero_apply] at h1
      exact h1.symm
    · intro h; exact (h hmem).elim
  · have hu0 : u (qs, ks) = 0 := by
      by_contra hne
      exact hmem (Finset.mem_image.mpr ⟨(qs, ks), Finsupp.mem_support_iff.mpr hne, rfl⟩)
    rw [hu0]
    refine Finset.sum_eq_zero fun qs' hqs' => ?_
    have hne : qs' ≠ qs := fun h => hmem (h ▸ hqs')
    have h1 := sliceQ_apply qs (embedQ qs' (sliceQ qs' u)) ks
    rw [sliceQ_embedQ, if_neg hne, Finsupp.zero_apply] at h1
    exact h1.symm

lemma sliceQ_eq_zero_of_notMem_image {p q : ℕ} (u : PairChain Q K p q) (qs : NormTuple Q p)
    (hnot : qs ∉ u.support.image Prod.fst) :
    sliceQ qs u = 0 := by
  ext ks; rw [sliceQ_apply, Finsupp.zero_apply]
  by_contra hne
  exact hnot (Finset.mem_image.mpr ⟨(qs, ks), Finsupp.mem_support_iff.mpr hne, rfl⟩)

lemma barDiff_sliceQ {p q : ℕ} (qs : NormTuple Q p) (u : PairChain Q K p (q + 1)) :
    barDiff K q (sliceQ qs u) = sliceQ qs (dPair Q K p q u) := by
  refine Finsupp.induction_linear u (by simp)
    (fun a b ha hb => by simp [ha, hb])
    (fun ⟨qs', ks⟩ c => by
      rw [sliceQ_single]
      have hd : dPair Q K p q (Finsupp.single (qs', ks) c) =
          embedQ qs' (barDiff K q (Finsupp.single ks c)) := by
        simp [dPair, embedQ]
      rw [hd, sliceQ_embedQ]
      split_ifs <;> simp)

lemma barDiffOut_sliceQ {p q : ℕ} (qs : NormTuple Q p) (u : PairChain Q K p q) :
    barDiffOut K q (sliceQ qs u) = sliceQ qs (dPairOut Q K p q u) := by
  cases q with
  | zero => simp [barDiffOut, barDiffOutCoeff, dPairOut]
  | succ m => exact barDiff_sliceQ qs u

lemma dPair_embedQ {p q : ℕ} (qs : NormTuple Q p) (v : BarChain K (q + 1)) :
    dPair Q K p q (embedQ qs v) = embedQ qs (barDiff K q v) := by
  refine Finsupp.induction_linear v (by simp)
    (fun a b ha hb => by simp [ha, hb])
    (fun ks c => by simp [dPair, embedQ, Finsupp.mapDomain_single])

lemma dPairOut_embedQ {p q : ℕ} (qs : NormTuple Q p) (v : BarChain K q) :
    dPairOut Q K p q (embedQ qs v) = embedQ qs (barDiffOut K q v) := by
  cases q with
  | zero => simp [dPairOut, barDiffOut, barDiffOutCoeff]
  | succ m => exact dPair_embedQ qs v

lemma sliceQ_mem_ker_barDiffOut {p q : ℕ} (u : LinearMap.ker (dPairOut Q K p q))
    (qs : NormTuple Q p) :
    sliceQ qs u.1 ∈ LinearMap.ker (barDiffOut K q) := by
  change barDiffOut K q (sliceQ qs u.1) = 0
  rw [barDiffOut_sliceQ, u.2, map_zero]

noncomputable def pairToCoeff (p q : ℕ) :
    LinearMap.ker (dPairOut Q K p q) →ₗ[ℤ] BarChainCoeff Q (BarHomology K q) p where
  toFun u :=
    Finsupp.onFinset (u.1.support.image Prod.fst)
      (fun qs => Submodule.Quotient.mk ⟨sliceQ qs u.1, sliceQ_mem_ker_barDiffOut u qs⟩)
      (fun qs hne => by
        by_contra hnot
        have h0 : sliceQ qs u.1 = 0 := sliceQ_eq_zero_of_notMem_image u.1 qs hnot
        apply hne
        have : (⟨sliceQ qs u.1, sliceQ_mem_ker_barDiffOut u qs⟩ :
            LinearMap.ker (barDiffOut K q)) = 0 := Subtype.ext h0
        rw [this]; rfl)
  map_add' u v := by
    ext qs
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply]
    rw [← Submodule.Quotient.mk_add]
    refine congr_arg Submodule.Quotient.mk (Subtype.ext ?_)
    exact map_add (sliceQ qs) u.1 v.1
  map_smul' r u := by
    ext qs
    simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.onFinset_apply]
    rw [← Submodule.Quotient.mk_smul]
    refine congr_arg Submodule.Quotient.mk (Subtype.ext ?_)
    exact map_smul (sliceQ qs) r u.1

lemma pairToCoeff_apply {p q : ℕ} (u : LinearMap.ker (dPairOut Q K p q)) (qs : NormTuple Q p) :
    pairToCoeff p q u qs = Submodule.Quotient.mk ⟨sliceQ qs u.1, sliceQ_mem_ker_barDiffOut u qs⟩ :=
  rfl

lemma pairToCoeff_embedQ {p q : ℕ} (qs : NormTuple Q p) (v : LinearMap.ker (barDiffOut K q))
    (hv : embedQ qs v.1 ∈ LinearMap.ker (dPairOut Q K p q)) :
    pairToCoeff p q ⟨embedQ qs v.1, hv⟩ = Finsupp.single qs (Submodule.Quotient.mk v) := by
  ext qs'
  rw [pairToCoeff_apply, Finsupp.single_apply]
  by_cases h : qs = qs'
  · subst h; rw [if_pos rfl]; congr 1; ext; simp [sliceQ_embedQ]
  · rw [if_neg h]
    have h0 : (⟨sliceQ qs' (embedQ qs v.1), sliceQ_mem_ker_barDiffOut ⟨embedQ qs v.1, hv⟩ qs'⟩ :
        LinearMap.ker (barDiffOut K q)) = 0 := Subtype.ext (by simp [sliceQ_embedQ, h])
    rw [h0]; rfl

lemma pairToCoeff_eq_zero_iff {p q : ℕ} (u : LinearMap.ker (dPairOut Q K p q)) :
    pairToCoeff p q u = 0 ↔ u.1 ∈ LinearMap.range (dPair Q K p q) := by
  constructor
  · intro h0
    have hslice : ∀ qs : NormTuple Q p,
        ∃ w : BarChain K (q + 1), barDiff K q w = sliceQ qs u.1 := by
      intro qs
      have hq := congr_arg (fun f => f qs) h0
      rw [pairToCoeff_apply, Finsupp.zero_apply, Submodule.Quotient.mk_eq_zero] at hq
      exact hq
    refine ⟨∑ qs ∈ u.1.support.image Prod.fst, embedQ qs (Classical.choose (hslice qs)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← sum_embedQ_sliceQ u.1]
    refine Finset.sum_congr rfl fun qs _ => ?_
    rw [dPair_embedQ, Classical.choose_spec (hslice qs)]
  · rintro ⟨w, hw⟩
    ext qs
    rw [pairToCoeff_apply, Finsupp.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨sliceQ qs w, by rw [barDiff_sliceQ, hw]; rfl⟩

noncomputable def embedQRaw {p q : ℕ} (qs : Fin p → Q) :
    BarChain K q →ₗ[ℤ] PairChain Q K p q :=
  if h : ∀ i : Fin p, qs i ≠ 1 then embedQ ⟨qs, h⟩ else 0

lemma barDiffPairSec_embedQ (p q : ℕ) (qs : NormTuple Q (p + 1)) (v : BarChain K q) :
    barDiffPairSec ι π hι hπ hexact p q (embedQ qs v) =
      embedQRaw (barFace0 qs.1) v +
      (∑ r : Fin p, ((-1 : ℤ) ^ (r.1 + 1)) • embedQRaw (barFaceInner qs.1 r) v) +
      ((-1 : ℤ) ^ (p + 1)) •
        embedQRaw (barFaceLast qs.1)
          (conjBarChain ι (mkSec π hπ (qs.1 (Fin.last p))) q v) := by
  refine Finsupp.induction_linear v (by simp)
    (fun a b ha hb => by simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]; abel)
    (fun ks c => ?_)
  rw [embedQ_single]
  simp only [barDiffPairSec, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  have hmk : ∀ (y : Fin p → Q) (ks' : NormTuple K q),
      mkPairQ y ks' c = embedQRaw y (Finsupp.single ks' c) := by
    intro y ks'; unfold mkPairQ embedQRaw
    split_ifs <;> simp [embedQ_single]
  have hconj : conjBarChain ι (mkSec π hπ (qs.1 (Fin.last p))) q (Finsupp.single ks c) =
      Finsupp.single (conjKTuple ι π hι hexact (mkSec π hπ (qs.1 (Fin.last p))) ks) c := by
    simp only [conjBarChain, Finsupp.lsum_single]
    exact mkBarCoeffLM_of_norm (conjKTuple ι π hι hexact (mkSec π hπ (qs.1 (Fin.last p))) ks) c
  rw [hmk, hconj, hmk]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hmk]

lemma dPairOut_embedQRaw {p q : ℕ} (qs : Fin p → Q) (v : BarChain K q) :
    dPairOut Q K p q (embedQRaw qs v) = embedQRaw qs (barDiffOut K q v) := by
  unfold embedQRaw; split_ifs
  · exact dPairOut_embedQ _ v
  · simp

lemma pairToCoeff_embedQRaw {p q : ℕ} (qs : Fin p → Q) (v : LinearMap.ker (barDiffOut K q))
    (hv : embedQRaw qs v.1 ∈ LinearMap.ker (dPairOut Q K p q)) :
    pairToCoeff p q ⟨embedQRaw qs v.1, hv⟩ = mkBarCoeffLM qs (Submodule.Quotient.mk v) := by
  unfold embedQRaw at hv ⊢
  unfold mkBarCoeffLM
  by_cases h : ∀ i : Fin p, qs i ≠ 1
  · simp only [dif_pos h, Finsupp.lsingle_apply] at hv ⊢
    exact pairToCoeff_embedQ ⟨qs, h⟩ v hv
  · simp only [dif_neg h, LinearMap.zero_apply] at hv ⊢
    have h0 : (⟨(0 : PairChain Q K p q), hv⟩ : LinearMap.ker (dPairOut Q K p q)) = 0 := rfl
    rw [h0, map_zero]

lemma barDiffPairSec_mem_ker_dPairOut (p q : ℕ) (u : LinearMap.ker (dPairOut Q K (p + 1) q)) :
    barDiffPairSec ι π hι hπ hexact p q u.1 ∈ LinearMap.ker (dPairOut Q K p q) := by
  change dPairOut Q K p q (barDiffPairSec ι π hι hπ hexact p q u.1) = 0
  conv_lhs => rw [← sum_embedQ_sliceQ u.1]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun qs _ => ?_
  have hv : barDiffOut K q (sliceQ qs u.1) = 0 := sliceQ_mem_ker_barDiffOut u qs
  have hcv : barDiffOut K q
      (conjBarChain ι (mkSec π hπ (qs.1 (Fin.last p))) q (sliceQ qs u.1)) = 0 := by
    have hc := congr_arg (fun L => L (sliceQ qs u.1))
      (conjBarChain_comm_barDiffOut ι π hι hexact (mkSec π hπ (qs.1 (Fin.last p))) q)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hv, map_zero]
  rw [barDiffPairSec_embedQ, map_add, map_add, map_sum, map_zsmul, dPairOut_embedQRaw,
    dPairOut_embedQRaw, hv, hcv, map_zero, map_zero, smul_zero, zero_add, add_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_zsmul, dPairOut_embedQRaw, hv, map_zero, smul_zero]

lemma barDiffCoeff_single {Γ M : Type u} [Group Γ] [AddCommGroup M]
    (act : Γ →* Module.End ℤ M) (n : ℕ) (x : NormTuple Γ (n + 1)) (m : M) :
    barDiffCoeff act n (Finsupp.single x m) =
      mkBarCoeffLM (barFace0 x.1) m +
      (∑ r : Fin n, ((-1 : ℤ) ^ (r.1 + 1)) • mkBarCoeffLM (barFaceInner x.1 r) m) +
      ((-1 : ℤ) ^ (n + 1)) • mkBarCoeffLM (barFaceLast x.1) (act (x.1 (Fin.last n)) m) := by
  simp only [barDiffCoeff, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]

lemma filtSub_eq_of_eq {s₁ s₂ : ℤ} (hs : s₁ = s₂) {n : ℕ} :
    filtSub ι s₁ n = filtSub ι s₂ n := by
  subst hs; rfl

lemma pairToCoeff_barDiffPairSec (p q : ℕ) (u : LinearMap.ker (dPairOut Q K (p + 1) q)) :
    pairToCoeff p q ⟨barDiffPairSec ι π hι hπ hexact p q u.1,
      barDiffPairSec_mem_ker_dPairOut ι π hι hπ hexact p q u⟩ =
      barDiffCoeff (buildQAct ι π hι hπ hexact q) p (pairToCoeff (p + 1) q u) := by
  let S := u.1.support.image Prod.fst
  have hu_eq : u = ∑ qs ∈ S,
      (⟨embedQ qs (sliceQ qs u.1), by
        change dPairOut Q K (p + 1) q (embedQ qs (sliceQ qs u.1)) = 0
        rw [dPairOut_embedQ, sliceQ_mem_ker_barDiffOut u qs, map_zero]⟩ :
        LinearMap.ker (dPairOut Q K (p + 1) q)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (sum_embedQ_sliceQ u.1).symm
  have hRHS : barDiffCoeff (buildQAct ι π hι hπ hexact q) p (pairToCoeff (p + 1) q u) =
      ∑ qs ∈ S, barDiffCoeff (buildQAct ι π hι hπ hexact q) p
        (Finsupp.single qs (Submodule.Quotient.mk
          (⟨sliceQ qs u.1, sliceQ_mem_ker_barDiffOut u qs⟩ : LinearMap.ker (barDiffOut K q)))) := by
    conv_lhs => rw [hu_eq]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun qs _ => ?_
    exact congr_arg (barDiffCoeff (buildQAct ι π hι hπ hexact q) p)
      (pairToCoeff_embedQ qs ⟨sliceQ qs u.1, sliceQ_mem_ker_barDiffOut u qs⟩ _)
  have hLHS : pairToCoeff p q ⟨barDiffPairSec ι π hι hπ hexact p q u.1,
        barDiffPairSec_mem_ker_dPairOut ι π hι hπ hexact p q u⟩ =
      ∑ qs ∈ S, pairToCoeff p q
        ⟨barDiffPairSec ι π hι hπ hexact p q (embedQ qs (sliceQ qs u.1)),
          barDiffPairSec_mem_ker_dPairOut ι π hι hπ hexact p q
            ⟨embedQ qs (sliceQ qs u.1), by
              change dPairOut Q K (p + 1) q (embedQ qs (sliceQ qs u.1)) = 0
              rw [dPairOut_embedQ, sliceQ_mem_ker_barDiffOut u qs, map_zero]⟩⟩ := by
    rw [← map_sum]
    congr 1; apply Subtype.ext
    rw [Submodule.coe_sum, ← map_sum, sum_embedQ_sliceQ]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun qs _ => ?_
  let v : LinearMap.ker (barDiffOut K q) := ⟨sliceQ qs u.1, sliceQ_mem_ker_barDiffOut u qs⟩
  let g := mkSec π hπ (qs.1 (Fin.last p))
  have hcv : conjBarChain ι g q v.1 ∈ LinearMap.ker (barDiffOut K q) := by
    change barDiffOut K q (conjBarChain ι g q v.1) = 0
    have hc := congr_arg (fun L => L v.1) (conjBarChain_comm_barDiffOut ι π hι hexact g q)
    simp only [LinearMap.comp_apply] at hc
    rw [hc, v.2, map_zero]
  have hqact : buildQAct ι π hι hπ hexact q (qs.1 (Fin.last p)) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨conjBarChain ι g q v.1, hcv⟩ := by
    have hpi : π g = qs.1 (Fin.last p) := pi_mkSec π hπ _
    rw [← hpi]
    exact buildQAct_isConjugationAction ι π hι hπ hexact q g v hcv
  rw [barDiffCoeff_single, hqact]
  have hk0 : embedQRaw (barFace0 qs.1) v.1 ∈ LinearMap.ker (dPairOut Q K p q) := by
    change dPairOut Q K p q (embedQRaw _ v.1) = 0; rw [dPairOut_embedQRaw, v.2, map_zero]
  have hkr : ∀ r : Fin p, embedQRaw (barFaceInner qs.1 r) v.1 ∈ LinearMap.ker (dPairOut Q K p q) :=
    fun r => by
      change dPairOut Q K p q (embedQRaw _ v.1) = 0; rw [dPairOut_embedQRaw, v.2, map_zero]
  have hkl : embedQRaw (barFaceLast qs.1) (conjBarChain ι g q v.1) ∈
      LinearMap.ker (dPairOut Q K p q) := by
    change dPairOut Q K p q (embedQRaw _ _) = 0; rw [dPairOut_embedQRaw, hcv, map_zero]
  have hdecomp : (⟨barDiffPairSec ι π hι hπ hexact p q (embedQ qs v.1),
        barDiffPairSec_mem_ker_dPairOut ι π hι hπ hexact p q
          ⟨embedQ qs v.1, by
            change dPairOut Q K (p + 1) q (embedQ qs v.1) = 0
            rw [dPairOut_embedQ, v.2, map_zero]⟩⟩ :
      LinearMap.ker (dPairOut Q K p q)) =
      ⟨embedQRaw (barFace0 qs.1) v.1, hk0⟩ +
      (∑ r : Fin p, ((-1 : ℤ) ^ (r.1 + 1)) • (⟨embedQRaw (barFaceInner qs.1 r) v.1, hkr r⟩ :
        LinearMap.ker (dPairOut Q K p q))) +
      ((-1 : ℤ) ^ (p + 1)) • ⟨embedQRaw (barFaceLast qs.1) (conjBarChain ι g q v.1), hkl⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact barDiffPairSec_embedQ ι π hι hπ hexact p q qs v.1
  rw [hdecomp, map_add, map_add, map_sum, map_zsmul,
    pairToCoeff_embedQRaw (barFace0 qs.1) v hk0,
    pairToCoeff_embedQRaw (barFaceLast qs.1) ⟨conjBarChain ι g q v.1, hcv⟩ hkl]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, pairToCoeff_embedQRaw (barFaceInner qs.1 r) v (hkr r)]

/-! #### `phiZ1 : Z¹_{p,q} → C_p(Q; H_q(K))` and Direct `E²` Isomorphism -/

lemma epsTot_projE0_mem_ker_dPairOut (p q : ℕ) (z : specZ ι 1 (p : ℤ) (p + q)) :
    epsTot ι π hι hexact p q (projE0 ι p q z.1) ∈ LinearMap.ker (dPairOut Q K p q) := by
  have hd0 : d0Out ι p q (projE0 ι p q z.1) = 0 :=
    (barDiffOut_mem_filtSub_pred_iff ι p q z.2.1).mp z.2.2
  have hcomm := congr_arg (fun L => L (projE0 ι p q z.1)) (epsTot_comp_d0Out ι π hι hexact p q)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hd0, map_zero] at hcomm
  change dPairOut Q K p q (epsTot ι π hι hexact p q (projE0 ι p q z.1)) = 0
  have hunit : ((-1 : ℤ) ^ p) •
      dPairOut Q K p q (epsTot ι π hι hexact p q (projE0 ι p q z.1)) = 0 := hcomm.symm
  have hmul : ((-1 : ℤ) ^ p) • ((-1 : ℤ) ^ p) •
      dPairOut Q K p q (epsTot ι π hι hexact p q (projE0 ι p q z.1)) = 0 := by
    rw [hunit, smul_zero]
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul] at hmul
  simpa using hmul

noncomputable def phiZ1 (p q : ℕ) :
    specZ ι 1 (p : ℤ) (p + q) →ₗ[ℤ] BarChainCoeff Q (BarHomology K q) p where
  toFun z := pairToCoeff p q
    ⟨epsTot ι π hι hexact p q (projE0 ι p q z.1),
      epsTot_projE0_mem_ker_dPairOut ι π hι hexact p q z⟩
  map_add' z₁ z₂ := by
    rw [← map_add]; congr 1; apply Subtype.ext; simp
  map_smul' r z := by
    rw [← map_smul]; congr 1; apply Subtype.ext; simp

include hπ in
lemma phiZ1_surjective (p q : ℕ) : Function.Surjective (phiZ1 ι π hι hexact p q) := by
  intro α
  have hrep : ∀ qs : NormTuple Q p, ∃ c : LinearMap.ker (barDiffOut K q),
      Submodule.Quotient.mk c = α qs :=
    fun qs => Submodule.Quotient.mk_surjective _ (α qs)
  let u : PairChain Q K p q :=
    ∑ qs ∈ α.support, embedQ qs (Classical.choose (hrep qs)).1
  have hu_ker : dPairOut Q K p q u = 0 := by
    dsimp only [u]; rw [map_sum]
    refine Finset.sum_eq_zero fun qs _ => ?_
    rw [dPairOut_embedQ, (Classical.choose (hrep qs)).2, map_zero]
  let z : BarChain G (p + q) := inclE0 ι p q (etaTot ι π hι hπ hexact p q u)
  have hz_filt : z ∈ filtSub ι (p : ℤ) (p + q) := inclE0_mem_filtSub ι p q _
  have hz_proj : projE0 ι p q z = etaTot ι π hι hπ hexact p q u :=
    congr_arg (fun L => L (etaTot ι π hι hπ hexact p q u)) (projE0_comp_inclE0 ι p q)
  have hz_mem : z ∈ specZ ι 1 (p : ℤ) (p + q) := by
    refine ⟨hz_filt, ?_⟩
    change barDiffOut G (p + q) z ∈ filtSub ι ((p : ℤ) - 1) (p + q - 1)
    rw [barDiffOut_mem_filtSub_pred_iff ι p q hz_filt, hz_proj]
    have hc := congr_arg (fun L => L u) (d0Out_comp_etaTot ι π hι hπ hexact p q)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
    rw [hc, hu_ker, map_zero, smul_zero]
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  have heps : epsTot ι π hι hexact p q (projE0 ι p q z) = u := by
    rw [hz_proj]
    exact congr_arg (fun L => L u) (epsTot_comp_etaTot ι π hι hπ hexact p q)
  have heq_pair : phiZ1 ι π hι hexact p q ⟨z, hz_mem⟩ = pairToCoeff p q ⟨u, hu_ker⟩ := by
    change pairToCoeff p q ⟨epsTot ι π hι hexact p q (projE0 ι p q z), _⟩ =
      pairToCoeff p q ⟨u, hu_ker⟩
    exact congr_arg (pairToCoeff p q) (Subtype.ext heps)
  have hu_sum : (⟨u, hu_ker⟩ : LinearMap.ker (dPairOut Q K p q)) =
      ∑ qs ∈ α.support, ⟨embedQ qs (Classical.choose (hrep qs)).1, by
        change dPairOut Q K p q (embedQ qs (Classical.choose (hrep qs)).1) = 0
        rw [dPairOut_embedQ, (Classical.choose (hrep qs)).2, map_zero]⟩ := by
    apply Subtype.ext; simp only [Submodule.coe_sum]; rfl
  rw [heq_pair, hu_sum, map_sum]
  have hsum : (∑ qs ∈ α.support, Finsupp.single qs (α qs)) = α := by
    ext qs
    rw [Finsupp.finsetSum_apply]
    by_cases hmem : qs ∈ α.support
    · rw [Finset.sum_eq_single qs]
      · simp
      · intro qs' _ hne; simp [hne]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero (fun qs' hqs' => by
            simp [show qs' ≠ qs from fun h => hmem (by subst h; exact hqs')]),
        Finsupp.notMem_support_iff.mp hmem]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun qs _ => ?_
  rw [pairToCoeff_embedQ, Classical.choose_spec (hrep qs)]

include hπ in
lemma phiZ1_eq_zero_iff (p q : ℕ) (z : specZ ι 1 (p : ℤ) (p + q)) :
    phiZ1 ι π hι hexact p q z = 0 ↔
      z.1 ∈ filtSub ι ((p : ℤ) - 1) (p + q) ⊔
        (filtSub ι (p : ℤ) (p + q + 1)).map (barDiff G (p + q)) := by
  have hd0z : d0Out ι p q (projE0 ι p q z.1) = 0 :=
    (barDiffOut_mem_filtSub_pred_iff ι p q z.2.1).mp z.2.2
  constructor
  · intro h0
    rcases (pairToCoeff_eq_zero_iff _).mp h0 with ⟨w, hw⟩
    -- projE0 z = etaTot (epsTot (projE0 z)) + d0 (HTot (projE0 z)) = d0 ((-1)^p • etaTot w + H)
    have hht : projE0 ι p q z.1 -
        etaTot ι π hι hπ hexact p q (epsTot ι π hι hexact p q (projE0 ι p q z.1)) =
        d0 ι p q (HTot ι π hι hπ hexact p q (projE0 ι p q z.1)) := by
      cases q with
      | zero =>
        have h := congr_arg (fun L => L (projE0 ι p 0 z.1)) (d0_comp_HTot_zero ι π hι hπ hexact p)
        simpa [LinearMap.comp_apply, LinearMap.sub_apply] using h.symm
      | succ m =>
        have h := congr_arg (fun L => L (projE0 ι p (m + 1) z.1))
          (d0_comp_HTot_add_HTot_comp_d0 ι π hι hπ hexact p m)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply] at h
        have hdm : d0 ι p m (projE0 ι p (m + 1) z.1) = 0 := hd0z
        rw [hdm, map_zero, add_zero] at h
        exact h.symm
    have h_eta_d : etaTot ι π hι hπ hexact p q (dPair Q K p q w) =
        d0 ι p q (((-1 : ℤ) ^ p) • etaTot ι π hι hπ hexact p (q + 1) w) := by
      have hc := congr_arg (fun L => L w) (d0_comp_etaTot ι π hι hπ hexact p q)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
      rw [map_zsmul, hc, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
    let v : E0Chain ι p (q + 1) :=
      ((-1 : ℤ) ^ p) • etaTot ι π hι hπ hexact p (q + 1) w +
      HTot ι π hι hπ hexact p q (projE0 ι p q z.1)
    have hdv : d0 ι p q v = projE0 ι p q z.1 := by
      dsimp only [v]; rw [map_add, ← h_eta_d, hw, ← hht]; abel
    let y : BarChain G (p + (q + 1)) := inclE0 ι p (q + 1) v
    have hy_filt : y ∈ filtSub ι (p : ℤ) (p + q + 1) := inclE0_mem_filtSub ι p (q + 1) v
    have hdiff_filt : z.1 - barDiff G (p + q) y ∈ filtSub ι ((p : ℤ) - 1) (p + q) := by
      have htot_in : z.1 - barDiff G (p + q) y ∈ filtSub ι (p : ℤ) (p + q) :=
        Submodule.sub_mem _ z.2.1 (filtSub_diff_le ι (p : ℤ) (p + q) ⟨y, hy_filt, rfl⟩)
      rw [mem_filtSub_pred_iff_projE0_eq_zero ι p q htot_in, map_sub,
        projE0_barDiff_eq_d0_projE0 ι p q hy_filt]
      have hpy : projE0 ι p (q + 1) y = v :=
        congr_arg (fun L => L v) (projE0_comp_inclE0 ι p (q + 1))
      rw [hpy, hdv, sub_self]
    have hsplit : z.1 = (z.1 - barDiff G (p + q) y) + barDiff G (p + q) y := by abel
    rw [hsplit]
    exact Submodule.add_mem_sup hdiff_filt ⟨y, hy_filt, rfl⟩
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, ⟨y, hy, rfl⟩, hab⟩
    change pairToCoeff p q _ = 0
    rw [pairToCoeff_eq_zero_iff]
    have hpz : projE0 ι p q z.1 = d0 ι p q (projE0 ι p (q + 1) y) := by
      rw [← hab, map_add, projE0_eq_zero_of_mem_filtSub_pred ι p q ha, zero_add,
        projE0_barDiff_eq_d0_projE0 ι p q hy]
    refine ⟨((-1 : ℤ) ^ p) • epsTot ι π hι hexact p (q + 1) (projE0 ι p (q + 1) y), ?_⟩
    have hc := congr_arg (fun L => L (projE0 ι p (q + 1) y)) (epsTot_comp_d0 ι π hι hexact p q)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
    change dPair Q K p q (((-1 : ℤ) ^ p) • epsTot ι π hι hexact p (q + 1) (projE0 ι p (q + 1) y)) =
      epsTot ι π hι hexact p q (projE0 ι p q z.1)
    rw [hpz, hc, map_zsmul]

lemma barDiff_cast_mem_specZ1 (p q : ℕ) (z : specZ ι 1 ((p + 1) : ℤ) ((p + 1) + q)) :
    barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1) ∈
      specZ ι 1 (p : ℤ) (p + q) := by
  refine ⟨?_, ?_⟩
  · change barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1) ∈
      filtSub ι (p : ℤ) (p + q)
    rw [← castBarChain_barDiffOut_eq_barDiff, castBarChain_mem_filtSub]
    have hz2 : barDiffOut G ((p + 1) + q) z.1 ∈
        filtSub ι (((p + 1 : ℕ) : ℤ) - (1 : ℕ)) ((p + 1) + q - 1) := z.2.2
    rw [filtSub_eq_of_eq ι (by push_cast; omega : (p : ℤ) = ((p + 1 : ℕ) : ℤ) - (1 : ℕ))]
    exact hz2
  · change barDiffOut G (p + q) (barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1)) ∈
      filtSub ι ((p : ℤ) - (1 : ℕ)) (p + q - 1)
    rw [barDiffOut_comp_barDiff]
    exact Submodule.zero_mem _

lemma phiZ1_barDiff (p q : ℕ) (z : specZ ι 1 ((p + 1) : ℤ) ((p + 1) + q)) :
    phiZ1 ι π hι hexact p q
        ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1),
         barDiff_cast_mem_specZ1 ι p q z⟩ =
      barDiffCoeff (buildQAct ι π hι hπ hexact q) p (phiZ1 ι π hι hexact (p + 1) q z) := by
  have hd0z : d0Out ι (p + 1) q (projE0 ι (p + 1) q z.1) = 0 :=
    (barDiffOut_mem_filtSub_pred_iff ι (p + 1) q z.2.1).mp z.2.2
  let u := epsTot ι π hι hexact (p + 1) q (projE0 ι (p + 1) q z.1)
  have hu_ker : u ∈ LinearMap.ker (dPairOut Q K (p + 1) q) :=
    epsTot_projE0_mem_ker_dPairOut ι π hι hexact (p + 1) q z
  have hht : projE0 ι (p + 1) q z.1 - etaTot ι π hι hπ hexact (p + 1) q u =
      d0 ι (p + 1) q (HTot ι π hι hπ hexact (p + 1) q (projE0 ι (p + 1) q z.1)) := by
    cases q with
    | zero =>
      have h := congr_arg (fun L => L (projE0 ι (p + 1) 0 z.1))
        (d0_comp_HTot_zero ι π hι hπ hexact (p + 1))
      simpa [u, LinearMap.comp_apply, LinearMap.sub_apply] using h.symm
    | succ m =>
      have h := congr_arg (fun L => L (projE0 ι (p + 1) (m + 1) z.1))
        (d0_comp_HTot_add_HTot_comp_d0 ι π hι hπ hexact (p + 1) m)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply] at h
      have hdm : d0 ι (p + 1) m (projE0 ι (p + 1) (m + 1) z.1) = 0 := hd0z
      rw [hdm, map_zero, add_zero] at h
      exact h.symm
  let w : BarChain G ((p + 1) + (q + 1)) :=
    inclE0 ι (p + 1) (q + 1) (HTot ι π hι hπ hexact (p + 1) q (projE0 ι (p + 1) q z.1))
  have hw_filt : w ∈ filtSub ι ((p + 1) : ℤ) ((p + 1) + (q + 1)) := inclE0_mem_filtSub ι _ _ _
  let z_eta : BarChain G ((p + 1) + q) := inclE0 ι (p + 1) q (etaTot ι π hι hπ hexact (p + 1) q u)
  have hzeta_filt : z_eta ∈ filtSub ι ((p + 1) : ℤ) ((p + 1) + q) := inclE0_mem_filtSub ι _ _ _
  have hdiff_in_Fp : z.1 - z_eta - barDiff G ((p + 1) + q) w ∈
      filtSub ι (p : ℤ) ((p + 1) + q) := by
    have h1 : z.1 - z_eta - barDiff G ((p + 1) + q) w ∈ filtSub ι ((p + 1) : ℤ) ((p + 1) + q) :=
      Submodule.sub_mem _ (Submodule.sub_mem _ z.2.1 hzeta_filt)
        (filtSub_diff_le ι ((p + 1) : ℤ) ((p + 1) + q) ⟨w, hw_filt, rfl⟩)
    have h1' : z.1 - z_eta - barDiff G ((p + 1) + q) w ∈
        filtSub ι (((p + 1 : ℕ) : ℤ) - 1) ((p + 1) + q) := by
      rw [mem_filtSub_pred_iff_projE0_eq_zero ι (p + 1) q h1, map_sub, map_sub,
        projE0_barDiff_eq_d0_projE0 ι (p + 1) q hw_filt]
      have hp1 : projE0 ι (p + 1) q z_eta = etaTot ι π hι hπ hexact (p + 1) q u :=
        congr_arg (fun L => L (etaTot ι π hι hπ hexact (p + 1) q u))
          (projE0_comp_inclE0 ι (p + 1) q)
      have hp2 : projE0 ι (p + 1) (q + 1) w =
          HTot ι π hι hπ hexact (p + 1) q (projE0 ι (p + 1) q z.1) :=
        congr_arg (fun L => L (HTot ι π hι hπ hexact (p + 1) q (projE0 ι (p + 1) q z.1)))
          (projE0_comp_inclE0 ι (p + 1) (q + 1))
      rw [hp1, hp2, hht, sub_self]
    rw [filtSub_eq_of_eq ι (by push_cast; omega : (p : ℤ) = ((p + 1 : ℕ) : ℤ) - 1)]
    exact h1'
  -- Apply barDiff G (p + q) ∘ castBarChain: the w term vanishes by ∂∘∂ = 0,
  -- and the difference term lies in barDiff (F_p C_{p+q+1}) ⊆ ker(phiZ1)!
  have hdd_w : barDiff G (p + q)
      (castBarChain (Nat.add_right_comm p 1 q) (barDiff G ((p + 1) + q) w)) = 0 := by
    rw [← castBarChain_barDiffOut_eq_barDiff, barDiffOut_comp_barDiff, map_zero]
  have hzeta_spec : z_eta ∈ specZ ι 1 ((p + 1) : ℤ) ((p + 1) + q) := by
    refine ⟨hzeta_filt, ?_⟩
    change barDiffOut G ((p + 1) + q) z_eta ∈
      filtSub ι (((p + 1 : ℕ) : ℤ) - 1) ((p + 1) + q - 1)
    rw [barDiffOut_mem_filtSub_pred_iff ι (p + 1) q hzeta_filt]
    have hp1 : projE0 ι (p + 1) q z_eta = etaTot ι π hι hπ hexact (p + 1) q u :=
      congr_arg (fun L => L (etaTot ι π hι hπ hexact (p + 1) q u)) (projE0_comp_inclE0 ι (p + 1) q)
    rw [hp1]
    have hc := congr_arg (fun L => L u) (d0Out_comp_etaTot ι π hι hπ hexact (p + 1) q)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
    rw [hc, hu_ker, map_zero, smul_zero]
  have hsub_zero : phiZ1 ι π hι hexact p q
      ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1) -
        barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z_eta),
        Submodule.sub_mem _ (barDiff_cast_mem_specZ1 ι p q z)
          (barDiff_cast_mem_specZ1 ι p q ⟨z_eta, hzeta_spec⟩)⟩ = 0 := by
    rw [phiZ1_eq_zero_iff ι π hι hπ hexact]
    refine Submodule.mem_sup_right ⟨castBarChain (Nat.add_right_comm p 1 q)
        (z.1 - z_eta - barDiff G ((p + 1) + q) w),
      (castBarChain_mem_filtSub ι (Nat.add_right_comm p 1 q) (p : ℤ) _).mpr hdiff_in_Fp, ?_⟩
    rw [map_sub, map_sub, map_sub, map_sub, hdd_w, sub_zero]
  have hphi_eq : phiZ1 ι π hι hexact p q
        ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1),
         barDiff_cast_mem_specZ1 ι p q z⟩ =
      phiZ1 ι π hι hexact p q
        ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z_eta),
         barDiff_cast_mem_specZ1 ι p q ⟨z_eta, hzeta_spec⟩⟩ := by
    have hsub : phiZ1 ι π hι hexact p q
          ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1),
           barDiff_cast_mem_specZ1 ι p q z⟩ -
        phiZ1 ι π hι hexact p q
          ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z_eta),
           barDiff_cast_mem_specZ1 ι p q ⟨z_eta, hzeta_spec⟩⟩ =
        phiZ1 ι π hι hexact p q
          ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1) -
            barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z_eta),
            Submodule.sub_mem _ (barDiff_cast_mem_specZ1 ι p q z)
              (barDiff_cast_mem_specZ1 ι p q ⟨z_eta, hzeta_spec⟩)⟩ :=
      (map_sub (phiZ1 ι π hι hexact p q) _ _).symm
    exact sub_eq_zero.mp (hsub.trans hsub_zero)
  rw [hphi_eq]
  -- Evaluate phiZ1 on barDiff (castBarChain z_eta) via epsTot_projE0_barDiff_etaTot!
  have hd1 := congr_arg (fun L => L u) (epsTot_projE0_barDiff_etaTot ι π hι hπ hexact p q)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hd1
  change pairToCoeff p q ⟨epsTot ι π hι hexact p q
      (projE0 ι p q (barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z_eta))), _⟩ =
    barDiffCoeff (buildQAct ι π hι hπ hexact q) p (pairToCoeff (p + 1) q ⟨u, hu_ker⟩)
  rw [← pairToCoeff_barDiffPairSec ι π hι hπ hexact p q ⟨u, hu_ker⟩]
  congr 1; apply Subtype.ext; exact hd1

/-! #### Direct `E²`-page isomorphism `SpecPage ι 2 p q ≃ₗ[ℤ] H_p(Q; H_q(K))` -/

lemma specZ2_le_specZ1 (p q : ℕ) :
    specZ ι 2 (p : ℤ) (p + q) ≤ specZ ι 1 (p : ℤ) (p + q) := by
  intro v hv
  exact ⟨hv.1, filtSub_mono ι (by omega : (p : ℤ) - 2 ≤ (p : ℤ) - 1) _ hv.2⟩

lemma phiZ1_specZ2_mem_ker (p q : ℕ) (z : specZ ι 2 (p : ℤ) (p + q)) :
    phiZ1 ι π hι hexact p q ⟨z.1, specZ2_le_specZ1 ι p q z.2⟩ ∈
      LinearMap.ker (barDiffOutCoeff (buildQAct ι π hι hπ hexact q) p) := by
  cases p with
  | zero => simp [barDiffOutCoeff]
  | succ p =>
    change barDiffCoeff (buildQAct ι π hι hπ hexact q) p
      (phiZ1 ι π hι hexact (p + 1) q ⟨z.1, specZ2_le_specZ1 ι (p + 1) q z.2⟩) = 0
    rw [← phiZ1_barDiff ι π hι hπ hexact p q ⟨z.1, specZ2_le_specZ1 ι (p + 1) q z.2⟩,
      phiZ1_eq_zero_iff ι π hι hπ hexact]
    refine Submodule.mem_sup_left ?_
    change barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z.1) ∈
      filtSub ι ((p : ℤ) - 1) (p + q)
    rw [← castBarChain_barDiffOut_eq_barDiff, castBarChain_mem_filtSub]
    have hz2 : barDiffOut G ((p + 1) + q) z.1 ∈
        filtSub ι (((p + 1 : ℕ) : ℤ) - (2 : ℕ)) ((p + 1) + q - 1) := z.2.2
    rw [filtSub_eq_of_eq ι (by push_cast; omega : (p : ℤ) - 1 = ((p + 1 : ℕ) : ℤ) - (2 : ℕ))]
    exact hz2

noncomputable def psiZ2 (p q : ℕ) :
    specZ ι 2 (p : ℤ) (p + q) →ₗ[ℤ]
      BarHomologyCoeff Q (BarHomology K q) (buildQAct ι π hι hπ hexact q) p :=
  (Submodule.mkQ _).comp
    (((phiZ1 ι π hι hexact p q).comp (Submodule.inclusion (specZ2_le_specZ1 ι p q))).codRestrict
      (LinearMap.ker (barDiffOutCoeff (buildQAct ι π hι hπ hexact q) p))
      (phiZ1_specZ2_mem_ker ι π hι hπ hexact p q))

lemma psiZ2_surjective (p q : ℕ) : Function.Surjective (psiZ2 ι π hι hπ hexact p q) := by
  intro cls
  rcases Submodule.Quotient.mk_surjective _ cls with ⟨⟨α, hα⟩, rfl⟩
  rcases phiZ1_surjective ι π hι hπ hexact p q α with ⟨z₀, hz₀⟩
  cases p with
  | zero =>
    have hz2 : z₀.1 ∈ specZ ι 2 (0 : ℤ) (0 + q) := by
      refine ⟨z₀.2.1, ?_⟩
      change barDiffOut G (0 + q) z₀.1 ∈ filtSub ι ((0 : ℤ) - (2 : ℕ)) (0 + q - 1)
      rw [filtSub_of_neg ι (by omega : (0 : ℤ) - (2 : ℕ) < 0)]
      have h1 : barDiffOut G (0 + q) z₀.1 ∈ filtSub ι ((0 : ℤ) - (1 : ℕ)) (0 + q - 1) := z₀.2.2
      rw [filtSub_of_neg ι (by omega : (0 : ℤ) - (1 : ℕ) < 0)] at h1
      exact h1
    refine ⟨⟨z₀.1, hz2⟩, ?_⟩
    exact congr_arg (Submodule.Quotient.mk :
        LinearMap.ker (barDiffOutCoeff (buildQAct ι π hι hπ hexact q) 0) →
          BarHomologyCoeff Q (BarHomology K q) (buildQAct ι π hι hπ hexact q) 0)
      (Subtype.ext hz₀)
  | succ p =>
    have hdz0 : phiZ1 ι π hι hexact p q
        ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z₀.1),
         barDiff_cast_mem_specZ1 ι p q z₀⟩ = 0 := by
      rw [phiZ1_barDiff, hz₀]; exact hα
    rw [phiZ1_eq_zero_iff ι π hι hπ hexact] at hdz0
    rcases Submodule.mem_sup.mp hdz0 with ⟨u, hu, _, ⟨y, hy, rfl⟩, huy⟩
    let y' : BarChain G ((p + 1) + q) := (castBarChain (Nat.add_right_comm p 1 q)).symm y
    have hy'_Fp : y' ∈ filtSub ι (p : ℤ) ((p + 1) + q) := by
      have h := (castBarChain_mem_filtSub ι (Nat.add_right_comm p 1 q) (p : ℤ) y').mp
      have hsym : castBarChain (Nat.add_right_comm p 1 q) y' = y :=
        (castBarChain (Nat.add_right_comm p 1 q)).apply_symm_apply y
      rw [hsym] at h; exact h hy
    have hz2 : z₀.1 - y' ∈ specZ ι 2 ((p + 1 : ℕ) : ℤ) ((p + 1) + q) := by
      refine ⟨Submodule.sub_mem _ z₀.2.1 (filtSub_mono ι (by omega) _ hy'_Fp), ?_⟩
      change barDiffOut G ((p + 1) + q) (z₀.1 - y') ∈
        filtSub ι (((p + 1 : ℕ) : ℤ) - (2 : ℕ)) ((p + 1) + q - 1)
      rw [← castBarChain_mem_filtSub ι (by omega : (p + 1) + q - 1 = p + q),
        castBarChain_barDiffOut_eq_barDiff, map_sub, map_sub,
        show castBarChain (Nat.add_right_comm p 1 q) y' = y from
          (castBarChain (Nat.add_right_comm p 1 q)).apply_symm_apply y]
      have heq : barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) z₀.1) -
          barDiff G (p + q) y = u := by
        dsimp only at huy; rw [← huy]; abel
      rw [heq, filtSub_eq_of_eq ι (by push_cast; omega : ((p + 1 : ℕ) : ℤ) - (2 : ℕ) = (p : ℤ) - 1)]
      exact hu
    refine ⟨⟨z₀.1 - y', hz2⟩, ?_⟩
    refine congr_arg (Submodule.Quotient.mk :
        LinearMap.ker (barDiffOutCoeff (buildQAct ι π hι hπ hexact q) (p + 1)) →
          BarHomologyCoeff Q (BarHomology K q) (buildQAct ι π hι hπ hexact q) (p + 1))
      (Subtype.ext ?_)
    have hy'_spec1 : y' ∈ specZ ι 1 ((p + 1 : ℕ) : ℤ) ((p + 1) + q) := by
      refine ⟨filtSub_mono ι (by omega) _ hy'_Fp, ?_⟩
      change barDiffOut G ((p + 1) + q) y' ∈
        filtSub ι (((p + 1 : ℕ) : ℤ) - (1 : ℕ)) ((p + 1) + q - 1)
      rw [← castBarChain_mem_filtSub ι (by omega : (p + 1) + q - 1 = p + q),
        castBarChain_barDiffOut_eq_barDiff,
        show castBarChain (Nat.add_right_comm p 1 q) y' = y from
          (castBarChain (Nat.add_right_comm p 1 q)).apply_symm_apply y]
      have hdy := filtSub_diff_le ι (p : ℤ) (p + q) ⟨y, hy, rfl⟩
      rw [filtSub_eq_of_eq ι (by push_cast; omega : ((p + 1 : ℕ) : ℤ) - (1 : ℕ) = (p : ℤ))]
      exact hdy
    have hy'_zero : phiZ1 ι π hι hexact (p + 1) q ⟨y', hy'_spec1⟩ = 0 := by
      rw [phiZ1_eq_zero_iff ι π hι hπ hexact]
      refine Submodule.mem_sup_left ?_
      rw [filtSub_eq_of_eq ι (by push_cast; omega : ((p + 1 : ℕ) : ℤ) - 1 = (p : ℤ))]
      exact hy'_Fp
    change phiZ1 ι π hι hexact (p + 1) q ⟨z₀.1 - y', specZ2_le_specZ1 ι (p + 1) q hz2⟩ = α
    have hsub_eq : (⟨z₀.1 - y', specZ2_le_specZ1 ι (p + 1) q hz2⟩ :
        specZ ι 1 ((p + 1 : ℕ) : ℤ) ((p + 1) + q)) = z₀ - ⟨y', hy'_spec1⟩ :=
      Subtype.ext rfl
    rw [hsub_eq, map_sub, hz₀, hy'_zero, sub_zero]

lemma ker_psiZ2 (p q : ℕ) :
    LinearMap.ker (psiZ2 ι π hι hπ hexact p q) =
      (specZ ι 1 ((p : ℤ) - 1) (p + q) ⊔ specB ι 1 (p : ℤ) (p + q)).comap
        (specZ ι 2 (p : ℤ) (p + q)).subtype := by
  ext z
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  change Submodule.Quotient.mk _ = (0 : BarHomologyCoeff Q (BarHomology K q) _ p) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change phiZ1 ι π hι hexact p q ⟨z.1, specZ2_le_specZ1 ι p q z.2⟩ ∈
      LinearMap.range (barDiffCoeff (buildQAct ι π hι hπ hexact q) p) ↔ _
  constructor
  · rintro ⟨β, hβ⟩
    rcases phiZ1_surjective ι π hι hπ hexact (p + 1) q β with ⟨w, hw⟩
    have hbw_spec1 : barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1) ∈
        specZ ι 1 (p : ℤ) (p + q) := barDiff_cast_mem_specZ1 ι p q w
    have hdiff_zero : phiZ1 ι π hι hexact p q
        (⟨z.1, specZ2_le_specZ1 ι p q z.2⟩ -
          ⟨barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1), hbw_spec1⟩) = 0 := by
      rw [map_sub, phiZ1_barDiff ι π hι hπ hexact, hw, hβ, sub_self]
    rw [phiZ1_eq_zero_iff ι π hι hπ hexact] at hdiff_zero
    rcases Submodule.mem_sup.mp hdiff_zero with ⟨u, hu, _, ⟨v, hv, rfl⟩, huv⟩
    rw [Submodule.coe_sub] at huv
    let wv : BarChain G (p + q + 1) := castBarChain (Nat.add_right_comm p 1 q) w.1 + v
    have hwv_filt : wv ∈ filtSub ι ((p : ℤ) + (1 : ℕ)) (p + q + 1) := by
      refine Submodule.add_mem _ ?_ (filtSub_mono ι (by omega) _ hv)
      rw [castBarChain_mem_filtSub,
        filtSub_eq_of_eq ι (by push_cast; omega : (p : ℤ) + (1 : ℕ) = ((p + 1 : ℕ) : ℤ))]
      exact w.2.1
    have hbwv_Fp : barDiff G (p + q) wv ∈ filtSub ι (p : ℤ) (p + q) := by
      rw [show wv = castBarChain (Nat.add_right_comm p 1 q) w.1 + v from rfl, map_add]
      exact Submodule.add_mem _ hbw_spec1.1 (filtSub_diff_le ι (p : ℤ) (p + q) ⟨v, hv, rfl⟩)
    have hbwv_B1 : barDiff G (p + q) wv ∈ specB ι 1 (p : ℤ) (p + q) :=
      ⟨hbwv_Fp, ⟨wv, hwv_filt, rfl⟩⟩
    have hz_eq : z.1 = u + barDiff G (p + q) wv := by
      have h1 : barDiff G (p + q) wv =
          barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1) + barDiff G (p + q) v :=
        map_add _ _ _
      rw [h1]
      calc z.1 = (z.1 - barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1)) +
            barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1) := by abel
        _ = (u + barDiff G (p + q) v) +
            barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1) := by rw [← huv]
        _ = u + (barDiff G (p + q) (castBarChain (Nat.add_right_comm p 1 q) w.1) +
            barDiff G (p + q) v) := by abel
    have hu_Z1 : u ∈ specZ ι 1 ((p : ℤ) - 1) (p + q) := by
      refine ⟨hu, ?_⟩
      change barDiffOut G (p + q) u ∈ filtSub ι (((p : ℤ) - 1) - (1 : ℕ)) (p + q - 1)
      have hdu : barDiffOut G (p + q) u = barDiffOut G (p + q) z.1 := by
        have := congr_arg (barDiffOut G (p + q)) hz_eq
        rw [map_add, barDiffOut_comp_barDiff, add_zero] at this
        exact this.symm
      rw [hdu]
      have hz2 : barDiffOut G (p + q) z.1 ∈ filtSub ι ((p : ℤ) - (2 : ℕ)) (p + q - 1) := z.2.2
      rw [filtSub_eq_of_eq ι (by push_cast; omega : ((p : ℤ) - 1) - (1 : ℕ) = (p : ℤ) - (2 : ℕ))]
      exact hz2
    rw [hz_eq]
    exact Submodule.add_mem_sup hu_Z1 hbwv_B1
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, b, hb, hub⟩
    rcases hb.2 with ⟨w, hw, rfl⟩
    let w' : BarChain G ((p + 1) + q) := (castBarChain (Nat.add_right_comm p 1 q)).symm w
    have hcw' : castBarChain (Nat.add_right_comm p 1 q) w' = w :=
      (castBarChain (Nat.add_right_comm p 1 q)).apply_symm_apply w
    have hw'_spec1 : w' ∈ specZ ι 1 ((p + 1 : ℕ) : ℤ) ((p + 1) + q) := by
      refine ⟨?_, ?_⟩
      · have h := (castBarChain_mem_filtSub ι (Nat.add_right_comm p 1 q) ((p + 1 : ℕ) : ℤ) w').mp
        rw [hcw'] at h
        refine h ?_
        rw [filtSub_eq_of_eq ι (by push_cast; omega : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + (1 : ℕ))]
        exact hw
      · change barDiffOut G ((p + 1) + q) w' ∈
          filtSub ι (((p + 1 : ℕ) : ℤ) - (1 : ℕ)) ((p + 1) + q - 1)
        rw [← castBarChain_mem_filtSub ι (by omega : (p + 1) + q - 1 = p + q),
          castBarChain_barDiffOut_eq_barDiff, hcw',
          filtSub_eq_of_eq ι (by push_cast; omega : ((p + 1 : ℕ) : ℤ) - (1 : ℕ) = (p : ℤ))]
        exact hb.1
    have hu_spec1 : u ∈ specZ ι 1 (p : ℤ) (p + q) := by
      refine ⟨filtSub_mono ι (by omega) _ hu.1, ?_⟩
      change barDiffOut G (p + q) u ∈ filtSub ι ((p : ℤ) - (1 : ℕ)) (p + q - 1)
      exact filtSub_mono ι (by omega : (p : ℤ) - 1 - (1 : ℕ) ≤ (p : ℤ) - (1 : ℕ)) _ hu.2
    have hu_zero : phiZ1 ι π hι hexact p q ⟨u, hu_spec1⟩ = 0 := by
      rw [phiZ1_eq_zero_iff ι π hι hπ hexact]; exact Submodule.mem_sup_left hu.1
    have hbw_spec1 : barDiff G (p + q) w ∈ specZ ι 1 (p : ℤ) (p + q) := by
      rw [← hcw']; exact barDiff_cast_mem_specZ1 ι p q ⟨w', hw'_spec1⟩
    refine ⟨phiZ1 ι π hι hexact (p + 1) q ⟨w', hw'_spec1⟩, ?_⟩
    have hadd : phiZ1 ι π hι hexact p q ⟨z.1, specZ2_le_specZ1 ι p q z.2⟩ =
        phiZ1 ι π hι hexact p q ⟨u, hu_spec1⟩ +
          phiZ1 ι π hι hexact p q ⟨barDiff G (p + q) w, hbw_spec1⟩ := by
      rw [← map_add]; congr 1; apply Subtype.ext; exact hub.symm
    rw [hadd, hu_zero, zero_add]
    have hd := phiZ1_barDiff ι π hι hπ hexact p q ⟨w', hw'_spec1⟩
    rw [← hd]
    exact congr_arg (phiZ1 ι π hι hexact p q)
      (Subtype.ext (congr_arg (barDiff G (p + q)) hcw'))

noncomputable def specPage2Equiv (p q : ℕ) :
    SpecPage ι 2 p q ≃ₗ[ℤ]
      BarHomologyCoeff Q (BarHomology K q) (buildQAct ι π hι hπ hexact q) p :=
  (Submodule.quotEquivOfEq _ _ (ker_psiZ2 ι π hι hπ hexact p q).symm).trans
    (LinearMap.quotKerEquivOfSurjective (psiZ2 ι π hι hπ hexact p q)
      (psiZ2_surjective ι π hι hπ hexact p q))

/-! #### Stabilization `SpecPage ι r p q ≃ₗ[ℤ] HomGraded ι p q` for `r ≥ p + q + 2` -/

lemma specZ_eq_of_ge (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    specZ ι r (p : ℤ) (p + q) =
      filtSub ι (p : ℤ) (p + q) ⊓ LinearMap.ker (barDiffOut G (p + q)) := by
  unfold specZ
  rw [filtSub_of_neg ι (by omega : (p : ℤ) - (r : ℤ) < 0), Submodule.comap_bot]

lemma specZ_pred_eq_of_ge (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    specZ ι (r - 1) ((p : ℤ) - 1) (p + q) =
      filtSub ι ((p : ℤ) - 1) (p + q) ⊓ LinearMap.ker (barDiffOut G (p + q)) := by
  unfold specZ
  rw [filtSub_of_neg ι (by omega : ((p : ℤ) - 1) - ((r - 1 : ℕ) : ℤ) < 0), Submodule.comap_bot]

lemma specB_pred_eq_of_ge (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    specB ι (r - 1) (p : ℤ) (p + q) =
      filtSub ι (p : ℤ) (p + q) ⊓ LinearMap.range (barDiff G (p + q)) := by
  unfold specB
  rw [filtSub_of_ge ι (by omega : ((p + q + 1 : ℕ) : ℤ) ≤ (p : ℤ) + ((r - 1 : ℕ) : ℤ)),
    Submodule.map_top]

noncomputable def stabMap (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    specZ ι r (p : ℤ) (p + q) →ₗ[ℤ] HomGraded ι p q :=
  have hz_ker : ∀ z : specZ ι r (p : ℤ) (p + q), z.1 ∈ LinearMap.ker (barDiffOut G (p + q)) :=
    fun z => ((SetLike.ext_iff.mp (specZ_eq_of_ge ι p q r hr) z.1).mp z.2).2
  (Submodule.mkQ _).comp
    (((Submodule.mkQ _).comp
        ((specZ ι r (p : ℤ) (p + q)).subtype.codRestrict
          (LinearMap.ker (barDiffOut G (p + q))) hz_ker)).codRestrict
      (homFiltSub ι (p : ℤ) (p + q))
      (fun z => ⟨⟨z.1, hz_ker z⟩, z.2.1, rfl⟩))

lemma stabMap_surjective (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    Function.Surjective (stabMap ι p q r hr) := by
  intro cls
  rcases Submodule.Quotient.mk_surjective _ cls with ⟨⟨h, ⟨z, hz_filt, rfl⟩⟩, rfl⟩
  have hz_mem : z.1 ∈ specZ ι r (p : ℤ) (p + q) := by
    rw [specZ_eq_of_ge ι p q r hr]; exact ⟨hz_filt, z.2⟩
  exact ⟨⟨z.1, hz_mem⟩, rfl⟩

lemma ker_stabMap (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    LinearMap.ker (stabMap ι p q r hr) =
      (specZ ι (r - 1) ((p : ℤ) - 1) (p + q) ⊔ specB ι (r - 1) (p : ℤ) (p + q)).comap
        (specZ ι r (p : ℤ) (p + q)).subtype := by
  ext z
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  have hz : z.1 ∈ filtSub ι (p : ℤ) (p + q) ⊓ LinearMap.ker (barDiffOut G (p + q)) :=
    (SetLike.ext_iff.mp (specZ_eq_of_ge ι p q r hr) z.1).mp z.2
  rw [specZ_pred_eq_of_ge ι p q r hr, specB_pred_eq_of_ge ι p q r hr]
  let zc : LinearMap.ker (barDiffOut G (p + q)) := ⟨z.1, hz.2⟩
  let zh : homFiltSub ι (p : ℤ) (p + q) := ⟨Submodule.Quotient.mk zc, ⟨zc, hz.1, rfl⟩⟩
  change Submodule.Quotient.mk zh = (0 : HomGraded ι p q) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (Submodule.Quotient.mk zc : BarHomology G (p + q)) ∈
      homFiltSub ι ((p : ℤ) - 1) (p + q) ↔ _
  constructor
  · rintro ⟨y, hy_filt, hy_eq⟩
    have hsub : z.1 - y.1 ∈ LinearMap.range (barDiff G (p + q)) := by
      change Submodule.Quotient.mk y = Submodule.Quotient.mk zc at hy_eq
      rw [Submodule.Quotient.eq] at hy_eq
      have h1 : y.1 - z.1 ∈ LinearMap.range (barDiff G (p + q)) := hy_eq
      have : z.1 - y.1 = -(y.1 - z.1) := by abel
      rw [this]; exact Submodule.neg_mem _ h1
    have hz_eq : z.1 = y.1 + (z.1 - y.1) := by abel
    rw [hz_eq]
    refine Submodule.add_mem_sup ⟨hy_filt, y.2⟩ ?_
    exact ⟨Submodule.sub_mem _ hz.1 (filtSub_mono ι (by omega) _ hy_filt), hsub⟩
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨y, ⟨hy_filt, hy_ker⟩, b, ⟨_, hb_range⟩, hyb⟩
    refine ⟨⟨y, hy_ker⟩, hy_filt, ?_⟩
    change Submodule.Quotient.mk (⟨y, hy_ker⟩ : LinearMap.ker (barDiffOut G (p + q))) =
      Submodule.Quotient.mk (⟨z.1, hz.2⟩ : LinearMap.ker (barDiffOut G (p + q)))
    rw [Submodule.Quotient.eq]
    change y - z.1 ∈ LinearMap.range (barDiff G (p + q))
    have : y - z.1 = -b := by rw [← hyb]; abel
    rw [this]
    exact Submodule.neg_mem _ hb_range

noncomputable def specPageStabilizeEquiv (p q r : ℕ) (hr : p + q + 2 ≤ r) :
    SpecPage ι r p q ≃ₗ[ℤ] HomGraded ι p q :=
  (Submodule.quotEquivOfEq _ _ (ker_stabMap ι p q r hr).symm).trans
    (LinearMap.quotKerEquivOfSurjective (stabMap ι p q r hr)
      (stabMap_surjective ι p q r hr))

end SpectralE0

/-! ### Final Main Proof -/

theorem main_proof :
    ∀ {K G Q : Type u} [Group K] [Group G] [Group Q]
      (ι : K →* G) (π : G →* Q),
      Function.Injective ι → Function.Surjective π → ι.range = π.ker →
      (∀ n : ℕ, (barDiff G n).comp (barDiff G (n + 1)) = 0) ∧
      (∀ (i : ℤ) (n : ℕ), (filtSub ι i (n + 1)).map (barDiff G n) ≤ filtSub ι i n) ∧
      (∀ n : ℕ, filtSub ι (-1) n = ⊥ ∧ filtSub ι (n : ℤ) n = ⊤) ∧
      (∃ qAct : (q : ℕ) → Q →* Module.End ℤ (BarHomology K q),
        (∀ q : ℕ, IsConjugationAction ι π q (qAct q)) ∧
        (∀ (q : ℕ) (act' : Q →* Module.End ℤ (BarHomology K q)),
          IsConjugationAction ι π q act' → act' = qAct q) ∧
        (∀ p q : ℕ,
          Nonempty (SpecPage ι 2 p q ≃ₗ[ℤ] BarHomologyCoeff Q (BarHomology K q) (qAct q) p)) ∧
        (∀ p q r : ℕ, p + q + 2 ≤ r →
          Nonempty (SpecPage ι r p q ≃ₗ[ℤ] HomGraded ι p q))) := by
  intro K G Q _ _ _ ι π hι hπ hexact
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact barDiffCoeff_comp_barDiffCoeff (1 : G →* Module.End ℤ ℤ) n
  · exact filtSub_diff_le ι
  · intro n
    exact ⟨filtSub_of_neg ι (by omega) n, filtSub_of_ge ι (le_refl (n : ℤ))⟩
  · refine ⟨buildQAct ι π hι hπ hexact, ?_, ?_, ?_, ?_⟩
    · exact buildQAct_isConjugationAction ι π hι hπ hexact
    · exact isConjugationAction_unique ι π hι hπ hexact
    · intro p q
      exact ⟨specPage2Equiv ι π hι hπ hexact p q⟩
    · intro p q r hr
      exact ⟨specPageStabilizeEquiv ι p q r hr⟩

end MO509229

theorem OMA.solution : type_of% @OMA.S_mo_509229.main := MO509229.main_proof
