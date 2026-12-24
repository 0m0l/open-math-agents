import OMAStatements.S_mo_74660
import Mathlib

namespace OMA.P_mo_74660

open OMA.S_mo_74660

private lemma finrank_soR (n : ℕ) : Module.finrank ℝ (soR n) = n * (n - 1) / 2 := by
  let I := {p : Fin n × Fin n // p.1 < p.2}
  let toMat : (I → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun v => Matrix.of fun i j =>
        if h : i < j then v ⟨(i, j), h⟩
        else if h' : j < i then -(v ⟨(j, i), h'⟩)
        else 0
      map_add' := fun u v => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> ring }
  have hmem : ∀ v : I → ℝ, toMat v ∈ soR n := by
    intro v; change (toMat v).transpose = -(toMat v)
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, toMat, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp
    · simp [hgt, not_lt_of_gt hgt]
  have hinj : Function.Injective (toMat.codRestrict (soR n) hmem) := by
    intro u v h
    have hm := congrArg Subtype.val h
    funext ⟨⟨i, j⟩, hij⟩
    have := congrFun (congrFun hm i) j
    simpa [toMat, hij] using this
  have hsurj : Function.Surjective (toMat.codRestrict (soR n) hmem) := by
    rintro ⟨A, hA⟩
    refine ⟨fun x => A x.1.1 x.1.2, Subtype.ext ?_⟩
    ext i j
    simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    have hij := congrFun (congrFun hA j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · simp only [lt_irrefl, ↓reduceDIte]; linarith
    · simp [hgt, not_lt_of_gt hgt, hij]
  let e : (I → ℝ) ≃ₗ[ℝ] soR n := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi]
  have hcard : Fintype.card I = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun x : I => (⟨{x.1.1, x.1.2}, by
      simp [Finset.mem_powersetCard, Finset.card_pair x.2.ne]⟩ :
      {s : Finset (Fin n) // s ∈ Finset.univ.powersetCard 2})) ⟨?_, ?_⟩
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      have hs : ({a, b} : Finset (Fin n)) = {c, d} := congrArg Subtype.val h
      have ha : a = c ∨ a = d := by
        have := Finset.mem_insert_self a {b}; rw [hs] at this; simpa using this
      have hb : b = c ∨ b = d := by
        have : b ∈ ({a, b} : Finset (Fin n)) := by simp
        rw [hs] at this; simpa using this
      have hac : a = c ∧ b = d := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hab (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd (lt_trans hab hcd) (lt_irrefl _)
        · exact absurd hab (lt_irrefl _)
      exact Subtype.ext (Prod.ext hac.1 hac.2)
    · rintro ⟨s, hs⟩
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩
  have hch := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hch
  rw [hcard, hch, Nat.choose_two_right]

private lemma finrank_rayStab_so16 : Module.finrank ℝ (rayStab (soR 16)) = 105 := by
  let toMat : soR 15 →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    { toFun := fun A => Matrix.of fun i j =>
        if hi : i = 0 then 0 else if hj : j = 0 then 0
        else A.1 (i.pred hi) (j.pred hj)
      map_add' := fun A B => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Submodule.coe_add]
        split_ifs <;> simp
      map_smul' := fun c A => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Submodule.coe_smul,
          RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hmem : ∀ A : soR 15, toMat A ∈ rayStab (soR 16) := by
    intro A; refine ⟨?_, fun i hi => by simp [toMat, hi]⟩
    change (toMat A).transpose = -(toMat A)
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, toMat, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
    have := congrFun (congrFun A.2 (i.pred hi)) (j.pred hj)
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hinj : Function.Injective (toMat.codRestrict _ hmem) := by
    intro A B h
    have hm := congrArg Subtype.val h
    apply Subtype.ext; ext i j
    have := congrFun (congrFun hm i.succ) j.succ
    simpa [toMat, Fin.succ_ne_zero, Fin.pred_succ] using this
  have hsurj : Function.Surjective (toMat.codRestrict _ hmem) := by
    rintro ⟨M, hM_so, hM_col⟩
    let A : Matrix (Fin 15) (Fin 15) ℝ := Matrix.of fun i j => M i.succ j.succ
    have hA : A ∈ soR 15 := by
      change A.transpose = -A; ext i j
      have := congrFun (congrFun hM_so i.succ) j.succ
      simpa [A, Matrix.transpose_apply, Matrix.neg_apply] using this
    refine ⟨⟨A, hA⟩, Subtype.ext ?_⟩
    ext i j
    simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, A]
    by_cases hi : i = 0
    · subst hi; simp only [dif_pos rfl]
      by_cases hj : j = 0
      · subst hj
        have h00 := congrFun (congrFun hM_so 0) 0
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
        simp; linarith
      · have h1 := congrFun (congrFun hM_so j) 0
        simp only [Matrix.transpose_apply, Matrix.neg_apply, hM_col j hj, neg_zero] at h1
        exact h1.symm
    · by_cases hj : j = 0
      · subst hj; simp [hi, hM_col i hi]
      · simp [hi, hj, Fin.succ_pred]
  let e : soR 15 ≃ₗ[ℝ] rayStab (soR 16) := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, finrank_soR 15]

private lemma finrank_sl16 : Module.finrank ℝ (slR 16) = 255 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin 16) ℝ ℝ) := fun c =>
    ⟨Matrix.single 0 0 c, by
      simp [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Matrix.single_apply]⟩
  have hr := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 16) ℝ ℝ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hr
  change Module.finrank ℝ (LinearMap.ker (Matrix.traceLinearMap (Fin 16) ℝ ℝ)) = 255; omega

private lemma finrank_rayStab_sl16 : Module.finrank ℝ (rayStab (slR 16)) = 240 := by
  let φ : slR 16 →ₗ[ℝ] (Fin 15 → ℝ) :=
    { toFun := fun A i => A.1 i.succ 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective φ := fun v => by
    let M : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j =>
      if h : j = 0 ∧ i ≠ 0 then v (i.pred h.2) else 0
    have htr : M ∈ slR 16 := by
      change M.trace = 0; apply Finset.sum_eq_zero; intro i _
      simp only [M, Matrix.diag, Matrix.of_apply]
      rw [dif_neg (fun h : i = 0 ∧ i ≠ 0 => h.2 h.1)]
    refine ⟨⟨M, htr⟩, ?_⟩
    funext i
    change M i.succ 0 = v i
    simp [M, Fin.succ_ne_zero, Fin.pred_succ]
  have hr := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
      finrank_sl16] at hr
  let e : LinearMap.ker φ ≃ₗ[ℝ] rayStab (slR 16) :=
    { toFun := fun A => ⟨A.1.1, A.1.2, fun i hi => by
        have hker : φ A.1 = 0 := LinearMap.mem_ker.mp A.2
        have h := congrFun hker (i.pred hi)
        change A.1.1 (i.pred hi).succ 0 = 0 at h
        rw [Fin.succ_pred] at h; exact h⟩
      invFun := fun A => ⟨⟨A.1, A.2.1⟩, funext fun i => A.2.2 i.succ (Fin.succ_ne_zero i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq]; omega

private lemma sympJ16_cond (A : Matrix (Fin 16) (Fin 16) ℝ) (i j : Fin 16) :
    (A.transpose * sympJ16 + sympJ16 * A) i j = 0 ↔
    (if hi : i.1 < 8 then A ⟨i.1 + 8, by omega⟩ j else -A ⟨i.1 - 8, by omega⟩ j) +
    (if hj : j.1 < 8 then -A ⟨j.1 + 8, by omega⟩ i else A ⟨j.1 - 8, by omega⟩ i) = 0 := by
  have hsum1 : ∑ k : Fin 16, A k i * sympJ16 k j =
      if hj : j.1 < 8 then -A ⟨j.1 + 8, by omega⟩ i else A ⟨j.1 - 8, by omega⟩ i := by
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1 + 8, by omega⟩]
      · simp [sympJ16, show ¬ (j.1 + 8 + 8 = j.1) by omega]
      · intro k _ hk; simp only [sympJ16, Matrix.of_apply]
        simp [show ¬ (k.1 + 8 = j.1) by omega, show ¬ (j.1 + 8 = k.1) from fun h => hk (Fin.ext h.symm)]
      · simp
    · rw [Finset.sum_eq_single ⟨j.1 - 8, by omega⟩]
      · simp [sympJ16, show j.1 - 8 + 8 = j.1 by omega]
      · intro k _ hk; simp only [sympJ16, Matrix.of_apply]
        simp [show ¬ (k.1 + 8 = j.1) from fun h => hk (Fin.ext (by dsimp; omega)),
          show ¬ (j.1 + 8 = k.1) by omega]
      · simp
  have hsum2 : ∑ k : Fin 16, sympJ16 i k * A k j =
      if hi : i.1 < 8 then A ⟨i.1 + 8, by omega⟩ j else -A ⟨i.1 - 8, by omega⟩ j := by
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1 + 8, by omega⟩]
      · simp [sympJ16]
      · intro k _ hk; simp only [sympJ16, Matrix.of_apply]
        simp [show ¬ (i.1 + 8 = k.1) from fun h => hk (Fin.ext h.symm), show ¬ (k.1 + 8 = i.1) by omega]
      · simp
    · rw [Finset.sum_eq_single ⟨i.1 - 8, by omega⟩]
      · simp [sympJ16, show ¬ (i.1 + 8 = i.1 - 8) by omega, show i.1 - 8 + 8 = i.1 by omega]
      · intro k _ hk; simp only [sympJ16, Matrix.of_apply]
        simp [show ¬ (i.1 + 8 = k.1) by omega,
          show ¬ (k.1 + 8 = i.1) from fun h => hk (Fin.ext (by dsimp; omega))]
      · simp
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hsum1, hsum2]
  rw [add_comm]

private lemma finrank_sp16R : Module.finrank ℝ sp16R = 136 := by
  let I := (Fin 8 × Fin 8) ⊕ ({p : Fin 8 × Fin 8 // p.1 ≤ p.2} ⊕ {p : Fin 8 × Fin 8 // p.1 ≤ p.2})
  have hle8 : Fintype.card {p : Fin 8 × Fin 8 // p.1 ≤ p.2} = 36 := by
    rw [Fintype.card_subtype]; decide
  have hcard : Fintype.card I = 136 := by
    simp only [I, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hle8]
  let toMat : (I → ℝ) →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    { toFun := fun v => Matrix.of fun i j =>
        if hi : i.1 < 8 then
          if hj : j.1 < 8 then v (Sum.inl (⟨i.1, hi⟩, ⟨j.1, hj⟩))
          else
            let a : Fin 8 := ⟨i.1, hi⟩; let b : Fin 8 := ⟨j.1 - 8, by omega⟩
            if h : a ≤ b then v (Sum.inr (Sum.inl ⟨(a, b), h⟩))
            else v (Sum.inr (Sum.inl ⟨(b, a), le_of_not_ge h⟩))
        else
          if hj : j.1 < 8 then
            let a : Fin 8 := ⟨i.1 - 8, by omega⟩; let b : Fin 8 := ⟨j.1, hj⟩
            if h : a ≤ b then v (Sum.inr (Sum.inr ⟨(a, b), h⟩))
            else v (Sum.inr (Sum.inr ⟨(b, a), le_of_not_ge h⟩))
          else -(v (Sum.inl (⟨j.1 - 8, by omega⟩, ⟨i.1 - 8, by omega⟩)))
      map_add' := fun u v => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> ring }
  have hmem : ∀ v : I → ℝ, toMat v ∈ sp16R := by
    intro v; change (toMat v).transpose * sympJ16 + sympJ16 * toMat v = 0
    ext i j
    change ((toMat v).transpose * sympJ16 + sympJ16 * toMat v) i j = 0
    rw [sympJ16_cond]
    simp only [toMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
    · have ni : ¬ (i.1 + 8 < 8) := by omega
      have nj : ¬ (j.1 + 8 < 8) := by omega
      simp only [dif_pos hi, dif_pos hj, dif_neg ni, dif_neg nj]
      have h1 : i.1 + 8 - 8 = i.1 := by omega
      have h2 : j.1 + 8 - 8 = j.1 := by omega
      simp only [h1, h2]
      rcases lt_trichotomy (⟨i.1, hi⟩ : Fin 8) ⟨j.1, hj⟩ with hlt | heq | hgt
      · simp only [dif_pos (le_of_lt hlt), dif_neg (not_le_of_gt hlt)]; ring
      · simp only [heq]; ring
      · simp only [dif_neg (not_le_of_gt hgt), dif_pos (le_of_lt hgt)]; ring
    · have ni : ¬ (i.1 + 8 < 8) := by omega
      have pj : j.1 - 8 < 8 := by omega
      simp only [dif_pos hi, dif_neg hj, dif_neg ni, dif_pos pj]
      have h1 : i.1 + 8 - 8 = i.1 := by omega
      simp only [h1]
      ring
    · have pi : i.1 - 8 < 8 := by omega
      have nj : ¬ (j.1 + 8 < 8) := by omega
      simp only [dif_neg hi, dif_pos hj, dif_pos pi, dif_neg nj]
      have h2 : j.1 + 8 - 8 = j.1 := by omega
      simp only [h2]
      ring
    · have pi : i.1 - 8 < 8 := by omega
      have pj : j.1 - 8 < 8 := by omega
      simp only [dif_neg hi, dif_neg hj, dif_pos pi, dif_pos pj]
      rcases lt_trichotomy (⟨i.1 - 8, pi⟩ : Fin 8) ⟨j.1 - 8, pj⟩ with hlt | heq | hgt
      · simp only [dif_pos (le_of_lt hlt), dif_neg (not_le_of_gt hlt)]; ring
      · simp only [heq]; ring
      · simp only [dif_neg (not_le_of_gt hgt), dif_pos (le_of_lt hgt)]; ring
  have hinj : Function.Injective (toMat.codRestrict sp16R hmem) := by
    intro u v h
    have hm := congrArg Subtype.val h
    funext x
    rcases x with ⟨a, b⟩ | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
    · have := congrFun (congrFun hm ⟨a.1, by omega⟩) ⟨b.1, by omega⟩
      simpa [toMat, a.isLt, b.isLt] using this
    · have := congrFun (congrFun hm ⟨a.1, by omega⟩) ⟨b.1 + 8, by omega⟩
      have hnb : ¬ (b.1 + 8 < 8) := by omega
      simpa [toMat, a.isLt, hnb, hab] using this
    · have := congrFun (congrFun hm ⟨a.1 + 8, by omega⟩) ⟨b.1, by omega⟩
      have hna : ¬ (a.1 + 8 < 8) := by omega
      simpa [toMat, hna, b.isLt, hab] using this
  have hsurj : Function.Surjective (toMat.codRestrict sp16R hmem) := by
    rintro ⟨A, hA⟩
    let v : I → ℝ := fun x =>
      match x with
      | Sum.inl (a, b) => A ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
      | Sum.inr (Sum.inl ⟨(a, b), _⟩) => A ⟨a.1, by omega⟩ ⟨b.1 + 8, by omega⟩
      | Sum.inr (Sum.inr ⟨(a, b), _⟩) => A ⟨a.1 + 8, by omega⟩ ⟨b.1, by omega⟩
    refine ⟨v, Subtype.ext ?_⟩
    ext i j
    simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
    · simp [hi, hj, v]
    · simp only [dif_pos hi, dif_neg hj]; split_ifs with hle
      · simp [v, show j.1 - 8 + 8 = j.1 by omega]
      · have h := (sympJ16_cond A ⟨i.1 + 8, by omega⟩ j).mp (congrFun (congrFun hA _) _)
        have ni : ¬ (i.1 + 8 < 8) := by omega
        simp only [dif_neg ni, dif_neg hj] at h
        have hidx : (⟨i.1 + 8 - 8, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
        simp only [hidx] at h
        simp only [v]; linarith
    · simp only [dif_neg hi, dif_pos hj]; split_ifs with hle
      · simp [v, show i.1 - 8 + 8 = i.1 by omega]
      · have h := (sympJ16_cond A ⟨i.1 - 8, by omega⟩ j).mp (congrFun (congrFun hA _) _)
        have pi : i.1 - 8 < 8 := by omega
        simp only [dif_pos pi, dif_pos hj] at h
        have hidx : (⟨i.1 - 8 + 8, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
        simp only [hidx] at h
        simp only [v]; linarith
    · simp only [dif_neg hi, dif_neg hj]
      have h := (sympJ16_cond A ⟨i.1 - 8, by omega⟩ j).mp (congrFun (congrFun hA _) _)
      have pi : i.1 - 8 < 8 := by omega
      simp only [dif_pos pi, dif_neg hj] at h
      have hidx : (⟨i.1 - 8 + 8, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
      simp only [hidx] at h
      simp only [v]; linarith
  let e : (I → ℝ) ≃ₗ[ℝ] sp16R := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi, hcard]

private lemma finrank_rayStab_sp16R : Module.finrank ℝ (rayStab sp16R) = 121 := by
  let φ : sp16R →ₗ[ℝ] (Fin 15 → ℝ) :=
    { toFun := fun A i => A.1 i.succ 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective φ := fun v => by
    let M : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun i j =>
      if h1 : j.1 = 0 ∧ 0 < i.1 then v ⟨i.1 - 1, by omega⟩
      else if h2 : i.1 = 8 ∧ 8 < j.1 then -v ⟨j.1 - 9, by omega⟩
      else if h3 : i.1 = 8 ∧ 0 < j.1 ∧ j.1 < 8 then v ⟨j.1 + 7, by omega⟩
      else 0
    have hsp : M ∈ sp16R := by
      change M.transpose * sympJ16 + sympJ16 * M = 0
      ext i j
      change (M.transpose * sympJ16 + sympJ16 * M) i j = 0
      rw [sympJ16_cond]
      simp only [M, Matrix.of_apply]
      by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
      · simp only [dif_pos hi, dif_pos hj]
        split_ifs <;> (first | (ring; done) | (exfalso; omega) |
          (simp only [sub_eq_zero, add_neg_eq_zero, neg_add_eq_zero, neg_neg];
            exact congrArg v (by simp only [Fin.mk.injEq]; omega)))
      · simp only [dif_pos hi, dif_neg hj]
        split_ifs <;> (first | (ring; done) | (exfalso; omega) |
          (simp only [sub_eq_zero, add_neg_eq_zero, neg_add_eq_zero, neg_neg];
            exact congrArg v (by simp only [Fin.mk.injEq]; omega)))
      · simp only [dif_neg hi, dif_pos hj]
        split_ifs <;> (first | (ring; done) | (exfalso; omega) |
          (simp only [sub_eq_zero, add_neg_eq_zero, neg_add_eq_zero, neg_neg];
            exact congrArg v (by simp only [Fin.mk.injEq]; omega)))
      · simp only [dif_neg hi, dif_neg hj]
        split_ifs <;> (first | (ring; done) | (exfalso; omega) |
          (simp only [sub_eq_zero, add_neg_eq_zero, neg_add_eq_zero, neg_neg];
            exact congrArg v (by simp only [Fin.mk.injEq]; omega)))
    refine ⟨⟨M, hsp⟩, ?_⟩
    funext i
    change (if h : (0 : Fin 16).1 = 0 ∧ 0 < i.succ.1 then v ⟨i.succ.1 - 1, by omega⟩
      else if h2 : i.succ.1 = 8 ∧ 8 < (0 : Fin 16).1 then -v ⟨(0 : Fin 16).1 - 9, by omega⟩
      else if h3 : i.succ.1 = 8 ∧ 0 < (0 : Fin 16).1 ∧ (0 : Fin 16).1 < 8 then v ⟨(0 : Fin 16).1 + 7, by omega⟩
      else 0) = v i
    rw [dif_pos ⟨rfl, by simp⟩]
    exact congrArg v (Fin.ext (by simp))
  have hr := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
      finrank_sp16R] at hr
  let e : LinearMap.ker φ ≃ₗ[ℝ] rayStab sp16R :=
    { toFun := fun A => ⟨A.1.1, A.1.2, fun i hi => by
        have hker : φ A.1 = 0 := LinearMap.mem_ker.mp A.2
        have h := congrFun hker (i.pred hi)
        change A.1.1 (i.pred hi).succ 0 = 0 at h
        rw [Fin.succ_pred] at h; exact h⟩
      invFun := fun A => ⟨⟨A.1, A.2.1⟩, funext fun i => A.2.2 i.succ (Fin.succ_ne_zero i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq]; omega

-- 2. Octonionic Heisenberg Lie algebra
private lemma heis_skew (x y : (Fin 8 → ℝ) × (Fin 7 → ℝ)) :
    heisBracket x y = -heisBracket y x := by
  apply Prod.ext
  · simp [heisBracket]
  · funext k
    simp only [heisBracket, Prod.snd_neg, Pi.neg_apply]
    fin_cases k <;> simp [octMul, octConj, quatMul, quatConj] <;> ring

private lemma heis_two_step (x y z : (Fin 8 → ℝ) × (Fin 7 → ℝ)) :
    heisBracket x (heisBracket y z) = 0 := by
  apply Prod.ext
  · simp [heisBracket]
  · funext k
    simp only [heisBracket, Prod.snd_zero, Pi.zero_apply]
    fin_cases k <;> simp [octMul, octConj, quatMul, quatConj]

private lemma heis_center (x : (Fin 8 → ℝ) × (Fin 7 → ℝ)) :
    (∀ y, heisBracket x y = 0) ↔ x.1 = 0 := by
  constructor
  · intro h
    have h0 := h (Pi.single 0 1, 0)
    have h1 := h (Pi.single 1 1, 0)
    funext k
    fin_cases k
    · have := congrFun (congrArg Prod.snd h1) 0
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 0 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 0
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 1 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 1
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 2 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 2
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 3 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 3
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 4 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 4
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 5 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 5
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 6 = 0; linarith
    · have := congrFun (congrArg Prod.snd h0) 6
      simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
      exact by change x.1 7 = 0; linarith
  · intro hx y
    apply Prod.ext
    · simp [heisBracket]
    · funext k
      simp only [heisBracket, hx, Prod.snd_zero, Pi.zero_apply]
      fin_cases k <;> simp [octMul, octConj, quatMul, quatConj]

-- 3. Irreducibility & invariant subspaces
private lemma so16_stab_irred (W : Submodule ℝ (Fin 15 → ℝ))
    (hinv : IsInvSub (rayStab (soR 16)) W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hne : ∃ v ∈ W, v ≠ 0 := by
    by_contra h; push Not at h; apply hbot; ext x
    simp only [Submodule.mem_bot]; exact ⟨fun hx => h x hx, fun hx => hx ▸ W.zero_mem⟩
  obtain ⟨v, hvW, hv0⟩ := hne
  obtain ⟨j, hvj⟩ : ∃ j : Fin 15, v j ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
  have hrot : ∀ (a b : Fin 15), a ≠ b → ∀ w ∈ W,
      (fun r : Fin 15 => if r = a then w b else if r = b then -w a else 0) ∈ W := by
    intro a b hab w hw
    let E : Matrix (Fin 16) (Fin 16) ℝ :=
      Matrix.single a.succ b.succ 1 - Matrix.single b.succ a.succ 1
    have hEmem : E ∈ rayStab (soR 16) := by
      refine ⟨?_, fun i _ => ?_⟩
      · change E.transpose = -E; ext r s
        simp only [E, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
          Matrix.single_apply]
        by_cases h1 : s = a.succ ∧ r = b.succ <;> by_cases h2 : s = b.succ ∧ r = a.succ <;>
          simp [h1, h2, and_comm]
      · simp [E, Matrix.single_apply, (Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero b).symm]
    convert hinv E hEmem w hw using 1
    funext r
    simp only [quotAction, E, Matrix.sub_apply, Matrix.single_apply, sub_mul,
      Finset.sum_sub_distrib, Fin.succ_inj]
    have h1 : ∑ x : Fin 15, (if a = r ∧ b = x then (1 : ℝ) else 0) * w x =
        if r = a then w b else 0 := by
      by_cases hra : r = a
      · subst hra; simp
      · simp [hra, Ne.symm hra]
    have h2 : ∑ x : Fin 15, (if b = r ∧ a = x then (1 : ℝ) else 0) * w x =
        if r = b then w a else 0 := by
      by_cases hrb : r = b
      · subst hrb; simp
      · simp [hrb, Ne.symm hrb]
    rw [h1, h2]
    by_cases hra : r = a
    · subst hra; simp [hab]
    · by_cases hrb : r = b <;> simp [hra, hrb, hab.symm]
  have he_mem : ∀ k : Fin 15, Pi.single k (1 : ℝ) ∈ W := by
    have hone : ∃ m : Fin 15, Pi.single m (1 : ℝ) ∈ W := by
      obtain ⟨a, haj⟩ : ∃ a : Fin 15, a ≠ j := by
        by_cases h : j = 0; exact ⟨1, by rw [h]; decide⟩; exact ⟨0, Ne.symm h⟩
      have hlt : ({a, j} : Finset (Fin 15)).card < (Finset.univ : Finset (Fin 15)).card := by
        have h1 : ({a, j} : Finset (Fin 15)).card ≤ 2 := Finset.card_le_two
        simp; omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have w1 := hrot a j haj v hvW
      have w2 := hrot k a hk.1 _ w1
      refine ⟨k, ?_⟩
      convert W.smul_mem (v j)⁻¹ w2 using 1; funext r
      by_cases hrk : r = k
      · subst hrk; simp [hk.1, hk.2, inv_mul_cancel₀ hvj]
      · by_cases hra : r = a <;> simp [hrk, hra, hk.1, hk.2, Ne.symm hk.1]
    obtain ⟨m, hm⟩ := hone
    intro k
    by_cases hkm : k = m
    · exact hkm ▸ hm
    · convert hrot k m hkm _ hm using 1; funext r
      by_cases hrk : r = k
      · subst hrk; simp [hkm, Pi.single_apply]
      · by_cases hrm : r = m <;> simp [hrk, hrm, Pi.single_apply, Ne.symm hkm]
  rw [eq_top_iff]; intro u _
  rw [show u = ∑ k : Fin 15, u k • Pi.single k (1 : ℝ) by funext r; simp [Pi.single_apply]]
  exact W.sum_mem fun k _ => W.smul_mem (u k) (he_mem k)

private lemma sp16_stab_inv_H14 : IsInvSub (rayStab sp16R) contactH14 := by
  intro A hA v hv
  have h88 : ∀ j : Fin 16, j ≠ 8 → A 8 j = 0 := by
    intro j hj
    have h := (sympJ16_cond A j 0).mp (congrFun (congrFun hA.1 j) 0)
    have h0 : (0 : Fin 16).1 < 8 := by decide
    simp only [dif_pos h0, Fin.val_zero, zero_add] at h
    have hz : (if hj8 : j.1 < 8 then A ⟨j.1 + 8, by omega⟩ 0 else -A ⟨j.1 - 8, by omega⟩ 0) = 0 := by
      split_ifs with hj8
      · exact hA.2 ⟨j.1 + 8, by omega⟩ (by intro e; have := congrArg Fin.val e; simp at this)
      · rw [hA.2 ⟨j.1 - 8, by omega⟩ (by intro e; apply hj; ext; have := congrArg Fin.val e; simp at this; omega), neg_zero]
    rw [hz, zero_add] at h
    change (if _ : 0 < 8 then -A ⟨8, by norm_num⟩ j else A ⟨0 - 8, by norm_num⟩ j) = 0 at h
    rw [dif_pos (by norm_num : 0 < 8)] at h
    exact neg_eq_zero.mp h
  change quotAction A v ⟨7, by norm_num⟩ = 0
  unfold quotAction
  apply Finset.sum_eq_zero; intro j _
  have hs : (⟨7, by norm_num⟩ : Fin 15).succ = (8 : Fin 16) := by decide
  rw [hs]
  by_cases hj : j = ⟨7, by norm_num⟩
  · subst hj; rw [show v ⟨7, by norm_num⟩ = 0 from hv, mul_zero]
  · have hne : j.succ ≠ (8 : Fin 16) := fun e => hj (Fin.ext (by have := congrArg Fin.val e; simp at this; omega))
    rw [h88 j.succ hne, zero_mul]

private lemma single_sp_diag_mem (a : Fin 16) (ha : 0 < a.1) (ha8 : a.1 < 8) :
    Matrix.single a ⟨a.1 + 8, by omega⟩ (1 : ℝ) ∈ rayStab sp16R := by
  refine ⟨?_, fun i _ => by simp [Matrix.single_apply, show (0 : Fin 16) ≠ ⟨a.1 + 8, by omega⟩ from
    fun e => by have := congrArg Fin.val e; simp at this]⟩
  change _ = 0; ext r s; rw [Matrix.zero_apply, sympJ16_cond]
  simp only [Matrix.single_apply, Fin.ext_iff]
  by_cases hr : r.1 < 8 <;> by_cases hs : s.1 < 8
  · simp only [dif_pos hr, dif_pos hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · simp only [dif_pos hr, dif_neg hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · simp only [dif_neg hr, dif_pos hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · simp only [dif_neg hr, dif_neg hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))

private lemma single_sp_low_mem (a : Fin 16) (ha : 0 < a.1) (ha8 : a.1 < 8) :
    Matrix.single ⟨a.1 + 8, by omega⟩ a (1 : ℝ) ∈ rayStab sp16R := by
  refine ⟨?_, fun i _ => by simp [Matrix.single_apply, show a ≠ (0 : Fin 16) from
    fun e => by have := congrArg Fin.val e; dsimp at this; omega]⟩
  change _ = 0; ext r s; rw [Matrix.zero_apply, sympJ16_cond]
  simp only [Matrix.single_apply, Fin.ext_iff]
  by_cases hr : r.1 < 8 <;> by_cases hs : s.1 < 8
  · simp only [dif_pos hr, dif_pos hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · simp only [dif_pos hr, dif_neg hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · simp only [dif_neg hr, dif_pos hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · simp only [dif_neg hr, dif_neg hs]
    split_ifs <;> (first | (ring; done) | (exfalso; omega))

private lemma single_sp_swap_mem (a b : Fin 16) (ha : 0 < a.1) (hb : 0 < b.1)
    (ha8 : a.1 < 8) (hb8 : b.1 < 8) (hab : a ≠ b) :
    Matrix.single a b (1 : ℝ) - Matrix.single ⟨b.1 + 8, by omega⟩ ⟨a.1 + 8, by omega⟩ 1 ∈
      rayStab sp16R := by
  refine ⟨?_, fun i _ => ?_⟩
  · change _ = 0; ext r s; rw [Matrix.zero_apply, sympJ16_cond]
    simp only [Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff]
    by_cases hr : r.1 < 8 <;> by_cases hs : s.1 < 8
    · simp only [dif_pos hr, dif_pos hs]
      split_ifs <;> (first | (ring; done) | (exfalso; omega))
    · simp only [dif_pos hr, dif_neg hs]
      split_ifs <;> (first | (ring; done) | (exfalso; omega))
    · simp only [dif_neg hr, dif_pos hs]
      split_ifs <;> (first | (ring; done) | (exfalso; omega))
    · simp only [dif_neg hr, dif_neg hs]
      split_ifs <;> (first | (ring; done) | (exfalso; omega))
  · have h0b : b ≠ (0 : Fin 16) := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have h0a : (⟨a.1 + 8, by omega⟩ : Fin 16) ≠ 0 := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    simp [Matrix.single_apply, h0b, h0a]

private lemma sp16_stab_classify (W : Submodule ℝ (Fin 15 → ℝ))
    (hinv : IsInvSub (rayStab sp16R) W) : W = ⊥ ∨ W = contactH14 ∨ W = ⊤ := by
  have hpair : ∀ (r : Fin 15) (hr : r.1 < 7),
      (Pi.single r (1 : ℝ) ∈ W ∨ Pi.single ⟨r.1 + 8, by omega⟩ (1 : ℝ) ∈ W) →
      Pi.single r (1 : ℝ) ∈ W ∧ Pi.single ⟨r.1 + 8, by omega⟩ (1 : ℝ) ∈ W := by
    intro r hr h1
    rcases h1 with hup | hlo
    · refine ⟨hup, ?_⟩
      convert hinv _ (single_sp_low_mem r.succ (by simp) (by simp; omega)) _ hup using 1
      funext i; simp only [quotAction, Matrix.single_apply, Pi.single_apply]
      rw [Finset.sum_eq_single r]
      · simp only [Fin.ext_iff, Fin.val_succ, and_true, ↓reduceIte, mul_one]
        by_cases hi : i.1 = r.1 + 8
        · have h1' : i.1 + 1 = r.1 + 1 + 8 := by omega
          simp [hi, h1']
        · have h1' : ¬ (i.1 + 1 = r.1 + 1 + 8) := by omega
          simp [hi, h1', Ne.symm hi]
      · intro j _ hj; simp [hj]
      · simp
    · refine ⟨?_, hlo⟩
      convert hinv _ (single_sp_diag_mem r.succ (by simp) (by simp; omega)) _ hlo using 1
      funext i; simp only [quotAction, Matrix.single_apply, Pi.single_apply]
      rw [Finset.sum_eq_single ⟨r.1 + 8, by omega⟩]
      · simp only [Fin.ext_iff, Fin.val_succ, and_true, ↓reduceIte, mul_one]
        by_cases hi : i.1 = r.1
        · have h1' : i.1 + 1 = r.1 + 1 := by omega
          simp [hi, h1']
        · have h1' : ¬ (i.1 + 1 = r.1 + 1) := by omega
          simp [hi, h1', Ne.symm hi]
      · intro j _ hj; simp [hj]
      · simp
  have h7eq : (⟨7, by norm_num⟩ : Fin 15) = 7 := rfl
  have hfill : ∀ k : Fin 15, k ≠ ⟨7, by norm_num⟩ → Pi.single k (1 : ℝ) ∈ W → contactH14 ≤ W := by
    intro k hkne hk
    obtain ⟨r0, hr0, hup0⟩ : ∃ r0 : Fin 15, r0.1 < 7 ∧ Pi.single r0 (1 : ℝ) ∈ W := by
      by_cases hk7 : k.1 < 7
      · exact ⟨k, hk7, hk⟩
      · have hklt : k.1 < 15 := k.isLt
        have hkgt : 7 < k.1 := by have : k.1 ≠ 7 := fun e => hkne (Fin.ext e); omega
        refine ⟨⟨k.1 - 8, by omega⟩, by dsimp; omega, (hpair ⟨k.1 - 8, by omega⟩ (by dsimp; omega) (Or.inr ?_)).1⟩
        convert hk using 2; ext; dsimp; omega
    have hall : ∀ (r : Fin 15) (hr : r.1 < 7),
        Pi.single r (1 : ℝ) ∈ W ∧ Pi.single ⟨r.1 + 8, by omega⟩ (1 : ℝ) ∈ W := by
      intro r hr
      by_cases hrr0 : r = r0
      · subst hrr0; exact hpair r hr (Or.inl hup0)
      · apply hpair r hr; left
        have hmem := single_sp_swap_mem r.succ r0.succ (by simp) (by simp)
          (by simp; omega) (by simp; omega) (fun e => hrr0 (Fin.succ_inj.mp e))
        convert hinv _ hmem _ hup0 using 1; funext i
        simp only [quotAction, Matrix.sub_apply, Matrix.single_apply, sub_mul,
          Finset.sum_sub_distrib, Pi.single_apply]
        rw [Finset.sum_eq_single r0, Finset.sum_eq_single r0]
        · have hne2 : r.1 + 8 ≠ r0.1 := by omega
          simp only [Fin.ext_iff, Fin.val_succ, hne2, and_false, ↓reduceIte, sub_zero,
            add_left_inj, mul_one]
          by_cases hir : i.1 = r.1
          · simp [hir, hne2]
          · simp [hir, Ne.symm hir, hne2]
        · intro j _ hj; simp [hj]
        · simp
        · intro j _ hj; simp [hj]
        · simp
    intro u hu
    rw [show u = ∑ j : Fin 15, u j • Pi.single j (1 : ℝ) by funext i; simp [Pi.single_apply]]
    apply W.sum_mem; intro j _
    by_cases hj7 : j = ⟨7, by norm_num⟩
    · subst hj7; rw [show u ⟨7, by norm_num⟩ = 0 from hu, zero_smul]; exact W.zero_mem
    · apply W.smul_mem
      by_cases hjlt : j.1 < 7
      · exact (hall j hjlt).1
      · have hjlt15 : j.1 < 15 := j.isLt
        have hjgt : 7 < j.1 := by have : j.1 ≠ 7 := fun e => hj7 (Fin.ext e); omega
        have heq : j = ⟨j.1 - 8 + 8, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact (hall ⟨j.1 - 8, by omega⟩ (by dsimp; omega)).2
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  by_cases hle : W ≤ contactH14
  · right; left
    have hne : ∃ v ∈ W, v ≠ 0 := by
      by_contra h; push Not at h; apply hbot; ext x
      simp only [Submodule.mem_bot]; exact ⟨fun hx => h x hx, fun hx => hx ▸ W.zero_mem⟩
    obtain ⟨v, hvW, hv0⟩ := hne
    have hv7 : v ⟨7, by norm_num⟩ = 0 := hle hvW
    obtain ⟨j, hvj⟩ : ∃ j : Fin 15, v j ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
    have hjne7 : j ≠ ⟨7, by norm_num⟩ := fun e => hvj (e ▸ hv7)
    obtain ⟨k, hkne, hkW⟩ : ∃ k : Fin 15, k ≠ ⟨7, by norm_num⟩ ∧ Pi.single k (1 : ℝ) ∈ W := by
      by_cases hjlt : j.1 < 7
      · refine ⟨⟨j.1 + 8, by omega⟩, by intro e; have := congrArg Fin.val e; dsimp at this; omega, ?_⟩
        convert W.smul_mem (v j)⁻¹ (hinv _ (single_sp_low_mem j.succ (by simp) (by simp; omega)) _ hvW) using 1
        funext i; simp only [Pi.smul_apply, smul_eq_mul, quotAction, Matrix.single_apply, Pi.single_apply]
        rw [Finset.sum_eq_single j]
        · by_cases hi : i = ⟨j.1 + 8, by omega⟩
          · subst hi; simp [inv_mul_cancel₀ hvj, Fin.ext_iff]
          · have hne1 : i.1 ≠ j.1 + 8 := fun e => hi (Fin.ext e)
            have hne2 : j.1 + 8 ≠ i.1 := Ne.symm hne1
            have hne3 : i.1 + 1 ≠ j.1 + 1 + 8 := by omega
            simp [hi, Fin.ext_iff, Fin.val_succ, hne1, hne2, hne3, Ne.symm hne3]
        · intro r _ hr
          have hne1 : r.1 ≠ j.1 := fun e => hr (Fin.ext e)
          simp [Fin.ext_iff, Fin.val_succ, hne1, Ne.symm hne1]
        · simp
      · have hjlt15 : j.1 < 15 := j.isLt
        have hjgt : 7 < j.1 := by have : j.1 ≠ 7 := fun e => hjne7 (Fin.ext e); omega
        let r : Fin 15 := ⟨j.1 - 8, by omega⟩
        have hr7 : r.1 < 7 := by dsimp [r]; omega
        refine ⟨r, by intro e; have := congrArg Fin.val e; dsimp [r] at this; omega, ?_⟩
        convert W.smul_mem (v j)⁻¹ (hinv _ (single_sp_diag_mem r.succ (by simp) (by simp; omega)) _ hvW) using 1
        funext i; simp only [Pi.smul_apply, smul_eq_mul, quotAction, Matrix.single_apply, Pi.single_apply]
        have hr8 : r.succ.1 + 8 < 16 := by simp only [Fin.val_succ]; dsimp [r]; omega
        have hj_eq : j.succ = ⟨r.succ.1 + 8, hr8⟩ := Fin.ext (by
          simp only [Fin.val_succ]; dsimp [r]; omega)
        rw [Finset.sum_eq_single j
          (fun t _ ht => by
            have htne : r.1 + 1 + 8 ≠ t.1 + 1 := by
              intro e; apply ht; apply Fin.ext; dsimp [r] at e; omega
            simp only [Fin.ext_iff, Fin.val_succ, Ne.symm htne, htne, and_false, ↓reduceIte,
              zero_mul])
          (fun h => absurd (Finset.mem_univ j) h)]
        by_cases hi : i = r
        · subst hi; simp [hj_eq, inv_mul_cancel₀ hvj]
        · have hne1 : i.succ ≠ r.succ := fun e => hi (Fin.succ_inj.mp e)
          simp [hi, Ne.symm hi, hne1, Ne.symm hne1]
    exact le_antisymm hle (hfill k hkne hkW)
  · right; right
    obtain ⟨v, hvW, hv7⟩ : ∃ v ∈ W, v ⟨7, by norm_num⟩ ≠ 0 := by
      by_contra h; push Not at h; exact hle fun v hv => h v hv
    let B : Matrix (Fin 16) (Fin 16) ℝ :=
      Matrix.single ⟨1, by norm_num⟩ ⟨8, by norm_num⟩ 1 +
      Matrix.single ⟨0, by norm_num⟩ ⟨9, by norm_num⟩ 1
    have hBmem : B ∈ rayStab sp16R := by
      refine ⟨?_, fun i _ => by simp [B, Matrix.single_apply]⟩
      change _ = 0; ext r s; rw [Matrix.zero_apply, sympJ16_cond]
      simp only [B, Matrix.add_apply, Matrix.single_apply, Fin.ext_iff]
      by_cases hr : r.1 < 8 <;> by_cases hs : s.1 < 8
      · simp only [dif_pos hr, dif_pos hs]
        split_ifs <;> (first | (ring; done) | (exfalso; omega))
      · simp only [dif_pos hr, dif_neg hs]
        have h1 : ¬ (1 = r.1 + 8) := by omega
        have h2 : ¬ (0 = r.1 + 8) := by omega
        have h3 : ¬ (8 = r.1) := by omega
        have h4 : ¬ (9 = r.1) := by omega
        simp only [h1, h2, h3, h4, false_and, and_false, ↓reduceIte, add_zero]
      · simp only [dif_neg hr, dif_pos hs]
        have h1 : ¬ (1 = s.1 + 8) := by omega
        have h2 : ¬ (0 = s.1 + 8) := by omega
        have h3 : ¬ (8 = s.1) := by omega
        have h4 : ¬ (9 = s.1) := by omega
        simp only [h1, h2, h3, h4, false_and, and_false, ↓reduceIte, add_zero, neg_zero]
      · simp only [dif_neg hr, dif_neg hs]
        split_ifs <;> (first | (ring; done) | (exfalso; omega))
    have he0 : Pi.single (0 : Fin 15) (1 : ℝ) ∈ W := by
      have h1eq : (⟨1, by norm_num⟩ : Fin 16) = 1 := rfl
      have h8eq : (⟨8, by norm_num⟩ : Fin 16) = 8 := rfl
      convert W.smul_mem (v ⟨7, by norm_num⟩)⁻¹ (hinv B hBmem v hvW) using 1
      funext i; simp only [Pi.smul_apply, smul_eq_mul, quotAction, B, Matrix.add_apply,
        Matrix.single_apply, Pi.single_apply]
      have h0i : (⟨0, by norm_num⟩ : Fin 16) ≠ i.succ := fun e => by
        have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega
      simp only [h0i, false_and, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single ⟨7, by norm_num⟩
        (fun j _ hj => by
          have hne1 : (⟨8, by norm_num⟩ : Fin 16) ≠ j.succ := fun e => hj (Fin.ext (by
            have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega))
          rw [h8eq] at hne1
          simp [hne1])
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hi : i = 0
      · subst hi; simp [h7eq, inv_mul_cancel₀ (by simpa [h7eq] using hv7)]
      · have hne1 : (⟨1, by norm_num⟩ : Fin 16) ≠ i.succ := fun e => hi (Fin.ext (by
          have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega))
        rw [h1eq] at hne1
        simp [hi, Ne.symm hi, hne1]
    have hH : contactH14 ≤ W := hfill 0 (by decide) he0
    have he7 : Pi.single ⟨7, by norm_num⟩ (1 : ℝ) ∈ W := by
      let u := v - ∑ j ∈ Finset.univ.erase (⟨7, by norm_num⟩ : Fin 15), v j • Pi.single j (1 : ℝ)
      have hsub : u ∈ W := W.sub_mem hvW (W.sum_mem fun j hj =>
        W.smul_mem _ (hH (by
          change (Pi.single j (1 : ℝ) : Fin 15 → ℝ) ⟨7, by norm_num⟩ = 0
          have hjne : (⟨7, by norm_num⟩ : Fin 15) ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [h7eq] at hjne ⊢
          simp [Pi.single_apply, hjne])))
      convert W.smul_mem (v ⟨7, by norm_num⟩)⁻¹ hsub using 1; funext i
      simp only [u, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi : i = ⟨7, by norm_num⟩
      · subst hi
        have hs0 : ∑ j ∈ Finset.univ.erase (⟨7, by norm_num⟩ : Fin 15),
            v j * (if (⟨7, by norm_num⟩ : Fin 15) = j then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hjne : (⟨7, by norm_num⟩ : Fin 15) ≠ j := (Finset.mem_erase.mp hj).1.symm
            rw [if_neg hjne, mul_zero]
        rw [h7eq] at hs0 hv7 ⊢
        rw [hs0, sub_zero, inv_mul_cancel₀ hv7]; simp
      · have hsi : ∑ j ∈ Finset.univ.erase (⟨7, by norm_num⟩ : Fin 15),
            v j * (if i = j then (1 : ℝ) else 0) = v i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hni; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hni
        rw [hsi, sub_self, mul_zero]; rw [h7eq] at hi; simp [hi]
    rw [eq_top_iff]; intro w _
    have hdec : w = (w - w ⟨7, by norm_num⟩ • Pi.single ⟨7, by norm_num⟩ (1 : ℝ)) +
        w ⟨7, by norm_num⟩ • Pi.single ⟨7, by norm_num⟩ (1 : ℝ) := by abel
    rw [hdec]
    exact W.add_mem (hH (by change (w - _) ⟨7, by norm_num⟩ = 0; simp)) (W.smul_mem _ he7)

private lemma finrank_contactH14 : Module.finrank ℝ contactH14 = 14 := by
  let φ : (Fin 15 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ⟨7, by norm_num⟩
  have hsurj : Function.Surjective φ := fun c => ⟨fun _ => c, rfl⟩
  have hr := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hr
  have : contactH14 = LinearMap.ker φ := rfl
  rw [this]; omega

end OMA.P_mo_74660

open OMA.P_mo_74660 OMA.S_mo_74660 in
theorem OMA.solution : type_of% @OMA.S_mo_74660.main := by
  refine ⟨⟨finrank_soR 16, finrank_rayStab_so16, finrank_soR 7, finrank_sl16,
      finrank_rayStab_sl16, finrank_sp16R, finrank_rayStab_sp16R, by rw [finrank_soR 7]⟩,
    ⟨?_, heis_skew, heis_two_step, ?_, ?_, heis_center⟩,
    ⟨so16_stab_irred, ?_, sp16_stab_inv_H14, finrank_contactH14, sp16_stab_classify⟩⟩
  · rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
  · intro x y z; rw [heis_two_step, heis_two_step, heis_two_step]; simp
  · refine ⟨(Pi.single 1 1, 0), (Pi.single 0 1, 0), fun h => ?_⟩
    have := congrFun (congrArg Prod.snd h) 0
    simp [heisBracket, octMul, octConj, quatMul, quatConj, Pi.single_apply] at this
  · intro W hinv
    apply so16_stab_irred W
    intro A hA v hv
    refine hinv A ⟨?_, hA.2⟩ v hv
    change A.trace = 0
    apply Finset.sum_eq_zero; intro i _
    have := congrFun (congrFun hA.1 i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    change A i i = 0; linarith
