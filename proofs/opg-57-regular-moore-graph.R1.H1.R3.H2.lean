import OMAReductions.R_opg_57_regular_moore_graph_R1_H1_R3
import Mathlib

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_opg_57_regular_moore_graph_R1_H1_R3.H2 := by
  intro p hp R A m D hm
  let V := Fin 56 × Fin 56
  have hR_symm : ∀ x y : V, R x y ↔ R y x := fun x y =>
    ⟨fun h => ⟨h.1.symm, by rw [← h.2, hp _ _ _ h.1]⟩,
     fun h => ⟨h.1.symm, by rw [← h.2, hp _ _ _ h.1]⟩⟩
  have hA_symm : A.transpose = A := by
    ext x y
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, hR_symm y x]
  have hA_mulVec : ∀ (v : V → ℚ) (i a : Fin 56),
      A.mulVec v (i, a) = ∑ j ∈ univ.erase i, v (j, p i j a) := by
    intro v i a
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, R]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin 56,
        (∑ b : Fin 56, (if i ≠ j ∧ p i j a = b then (1 : ℚ) else 0) * v (j, b)) =
        if j = i then 0 else v (j, p i j a) := by
      intro j
      by_cases hij : j = i
      · subst hij
        simp
      · have hne : i ≠ j := Ne.symm hij
        rw [if_neg hij]
        simp [hne]
    simp_rw [hinner]
    rw [← Finset.sum_erase_add _ _ (mem_univ i)]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  have hAA_entry : ∀ x y : V,
      (A * A) x y = ((univ.filter fun z => R x z ∧ R y z).card : ℚ) := by
    intro x y
    rw [Matrix.mul_apply, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [A, Matrix.of_apply, hR_symm z y]
    split_ifs <;> simp_all
  have hAA_same : ∀ i a b : Fin 56,
      (A * A) (i, a) (i, b) = if a = b then 55 else 0 := by
    intro i a b
    have hmul : (A * A) (i, a) (i, b) = A.mulVec (fun z => A z (i, b)) (i, a) := rfl
    rw [hmul, hA_mulVec]
    have hterm : ∀ j ∈ univ.erase i,
        A (j, p i j a) (i, b) = if a = b then (1 : ℚ) else 0 := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [A, R, hji, hp i j a hji.symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    split_ifs <;> norm_num
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let B : Matrix V V ℚ := Matrix.of fun x y => if x.1 = y.1 then 1 else 0
  let DM : Matrix V V ℚ := Matrix.of D
  have hDM_eq : DM = (56 : ℚ) • (1 : Matrix V V ℚ) - A - A * A + J - B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [DM, D, J, B, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      have hA0 : A (i, a) (i, b) = 0 := by simp [A, R]
      rw [hA0, hAA_same]
      by_cases hab : a = b
      · simp [hab]; norm_num
      · simp [hab]
    · have hne : ¬ (i = j ∧ a = b) := fun h => hij h.1
      simp only [if_neg hij, if_neg hne, hAA_entry]
      ring
  have hDM_symm : ∀ x y : V, DM x y = DM y x := by
    intro x y
    simp only [DM, D, Matrix.of_apply]
    by_cases hxy : x.1 = y.1
    · rw [if_pos hxy, if_pos hxy.symm]
      simp only [eq_comm]
    · have hyx : y.1 ≠ x.1 := fun h => hxy h.symm
      rw [if_neg hxy, if_neg hyx]
      have hAxy : A x y = A y x := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_symm y) x
      have hfilt : (univ.filter fun z => R x z ∧ R y z) = (univ.filter fun z => R y z ∧ R x z) := by
        ext z; simp [and_comm]
      rw [hAxy, hfilt]
  let ones : V → ℚ := fun _ => 1
  have hA_ones : A.mulVec ones = (55 : ℚ) • ones := by
    ext ⟨i, a⟩
    rw [hA_mulVec]
    simp only [ones, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
    norm_num
  let U₀ : Submodule ℚ (V → ℚ) :=
    { carrier := {u | (∀ i a b, u (i, a) = u (i, b)) ∧ ∑ i : Fin 56, u (i, 0) = 0}
      add_mem' := by
        intro u v hu hv
        refine ⟨fun i a b => by simp [hu.1 i a b, hv.1 i a b], ?_⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2, hv.2, add_zero]
      zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
      smul_mem' := by
        intro c u hu
        refine ⟨fun i a b => by simp [hu.1 i a b], ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2, mul_zero] }
  have hA_U₀ : ∀ u ∈ U₀, A.mulVec u = (-1 : ℚ) • u := by
    intro u hu
    ext ⟨i, a⟩
    rw [hA_mulVec]
    have hcongr : ∑ j ∈ univ.erase i, u (j, p i j a) = ∑ j ∈ univ.erase i, u (j, 0) :=
      Finset.sum_congr rfl fun j _ => hu.1 j (p i j a) 0
    rw [hcongr]
    have hsum := Finset.add_sum_erase univ (fun j : Fin 56 => u (j, 0)) (mem_univ i)
    rw [hu.2] at hsum
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, hu.1 i a 0]
    linarith
  have hJ_U₀ : ∀ u ∈ U₀, J.mulVec u = 0 := by
    intro u hu
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin 56, ∑ b : Fin 56, u (j, b) = 56 * u (j, 0) := by
      intro j
      rw [Finset.sum_congr rfl fun b _ => hu.1 j b 0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hinner, ← Finset.mul_sum, hu.2, mul_zero]
  have hB_U₀ : ∀ u ∈ U₀, B.mulVec u = (56 : ℚ) • u := by
    intro u hu
    ext ⟨i, a⟩
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin 56,
        (∑ b : Fin 56, (if i = j then (1 : ℚ) else 0) * u (j, b)) =
        if i = j then ∑ b : Fin 56, u (j, b) else 0 := by
      intro j; by_cases hij : i = j <;> simp [hij]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq, if_pos (mem_univ i)]
    rw [Finset.sum_congr rfl fun b _ => hu.1 i b a, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hDM_U₀ : U₀ ≤ LinearMap.ker DM.mulVecLin := by
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hDM_eq]
    have hA1 : A.mulVec u = (-1 : ℚ) • u := hA_U₀ u hu
    have hA2 : (A * A).mulVec u = u := by
      rw [← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_smul, hA1, smul_smul]
      norm_num
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hA1, hA2, hJ_U₀ u hu, hB_U₀ u hu]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have hA_orth : ∀ (v w : V → ℚ) (r s : ℚ),
      A.mulVec v = r • v → A.mulVec w = s • w → r ≠ s → dotProduct v w = 0 := by
    intro v w r s hv hw hrs
    have hsym : dotProduct (A.mulVec v) w = dotProduct v (A.mulVec w) := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hxy : A x y = A y x := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_symm y) x
      rw [hxy]; ring
    rw [hv, hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym
    have hdiff : (r - s) * dotProduct v w = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hrs)
  have hDM_eig : ∀ r : ℚ, (r = 7 ∨ r = -8) →
      Module.End.eigenspace A.mulVecLin r ≤ LinearMap.ker DM.mulVecLin := by
    intro r hr v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
    have hr55 : r ≠ 55 := by rcases hr with rfl | rfl <;> norm_num
    have hrm1 : r ≠ -1 := by rcases hr with rfl | rfl <;> norm_num
    have hdot_ones : dotProduct v ones = 0 := hA_orth v ones r 55 hv hA_ones hr55
    have hfib_sum : ∀ i : Fin 56, ∑ b : Fin 56, v (i, b) = 0 := by
      intro i
      let ui : V → ℚ := fun x => if x.1 = i then 55 else -1
      have hui_mem : ui ∈ U₀ := by
        refine ⟨fun _ _ _ => rfl, ?_⟩
        simp only [ui]
        rw [← Finset.add_sum_erase _ _ (mem_univ i), if_pos rfl]
        have herase : ∑ j ∈ univ.erase i, (if j = i then (55 : ℚ) else -1) =
            ∑ _j ∈ univ.erase i, (-1 : ℚ) :=
          Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
        rw [herase, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        norm_num
      have hdot_ui : dotProduct v ui = 0 := hA_orth v ui r (-1) hv (hA_U₀ ui hui_mem) hrm1
      have hcomb : dotProduct v ui + dotProduct v ones = 0 := by rw [hdot_ui, hdot_ones, add_zero]
      have hlhs : dotProduct v ui + dotProduct v ones = 56 * ∑ b : Fin 56, v (i, b) := by
        simp only [dotProduct, ← Finset.sum_add_distrib, ← mul_add, ui, ones]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ j : Fin 56,
            (∑ b : Fin 56, v (j, b) * ((if j = i then (55 : ℚ) else -1) + 1)) =
            if j = i then 56 * ∑ b : Fin 56, v (j, b) else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          · simp [hji]
        simp_rw [hstep]
        rw [Finset.sum_ite_eq', if_pos (mem_univ i)]
      rw [hlhs] at hcomb
      linarith
    have hBv : B.mulVec v = 0 := by
      ext ⟨i, a⟩
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin 56,
          (∑ b : Fin 56, (if i = j then (1 : ℚ) else 0) * v (j, b)) =
          if i = j then ∑ b : Fin 56, v (j, b) else 0 := by
        intro j; by_cases hij : i = j <;> simp [hij]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq, if_pos (mem_univ i)]
      exact hfib_sum i
    have hJv : J.mulVec v = 0 := by
      ext ⟨i, a⟩
      simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [hfib_sum, Finset.sum_const_zero]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hDM_eq]
    have hA2v : (A * A).mulVec v = (r * r) • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hv, hA2v, hJv, hBv]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rcases hr with rfl | rfl <;> ring
  have hU₀_dim : 55 ≤ Module.finrank ℚ U₀ := by
    let e : Fin 55 → U₀ := fun k =>
      ⟨fun x => if x.1 = k.succ then 1 else if x.1 = 0 then -1 else 0, by
        refine ⟨fun _ _ _ => rfl, ?_⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin 56))]
        dsimp only
        rw [if_neg (Fin.succ_ne_zero k).symm, if_pos rfl]
        have herase : ∑ j ∈ univ.erase (0 : Fin 56),
            (if j = k.succ then (1 : ℚ) else if j = 0 then -1 else 0) =
            ∑ j ∈ univ.erase (0 : Fin 56), (if j = k.succ then (1 : ℚ) else 0) :=
          Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
        rw [herase, Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, mem_univ _⟩)]
        ring⟩
    have hli : LinearIndependent ℚ e := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have heval := congr_fun (congr_arg Subtype.val hg) (j.succ, 0)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, e] at heval
      have hterm : ∀ k : Fin 55,
          g k * (if j.succ = k.succ then (1 : ℚ) else if j.succ = 0 then -1 else 0) =
          if k = j then g k else 0 := by
        intro k
        rw [if_neg (Fin.succ_ne_zero j)]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : j.succ ≠ k.succ := fun h => hkj (Fin.succ_injective _ h).symm
          simp [hkj, hne]
      simp_rw [hterm] at heval
      simpa using heval
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  let E7 := Module.End.eigenspace A.mulVecLin 7
  let Em8 := Module.End.eigenspace A.mulVecLin (-8)
  have hdisj78 : Disjoint E7 Em8 := by
    rw [Submodule.disjoint_def]
    intro v hv7 hv8
    rw [Module.End.mem_eigenspace_iff] at hv7 hv8
    ext z
    have h1 := congr_fun hv7 z
    have h2 := congr_fun hv8 z
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linarith
  have hdisjU : Disjoint U₀ (E7 ⊔ Em8) := by
    rw [Submodule.disjoint_def]
    intro v hvU hv78
    rcases Submodule.mem_sup.mp hv78 with ⟨v₇, hv7, v₈, hv8, rfl⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv7 hv8
    have h1 : A.mulVec (v₇ + v₈) = (-1 : ℚ) • (v₇ + v₈) := hA_U₀ _ hvU
    have h1' : A.mulVec (v₇ + v₈) = (7 : ℚ) • v₇ + (-8 : ℚ) • v₈ := by
      rw [Matrix.mulVec_add, hv7, hv8]
    have h2 : A.mulVec (A.mulVec (v₇ + v₈)) = v₇ + v₈ := by
      rw [h1, Matrix.mulVec_smul, h1, smul_smul]; norm_num
    have h2' : A.mulVec (A.mulVec (v₇ + v₈)) = (49 : ℚ) • v₇ + (64 : ℚ) • v₈ := by
      rw [h1', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv7, hv8,
        smul_smul, smul_smul]
      norm_num
    ext z
    have hz1 := congr_fun (h1.symm.trans h1') z
    have hz2 := congr_fun (h2.symm.trans h2') z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz1 hz2 ⊢
    linarith
  have hker_dim : 3080 ≤ Module.finrank ℚ (LinearMap.ker DM.mulVecLin) := by
    have hle : U₀ ⊔ (E7 ⊔ Em8) ≤ LinearMap.ker DM.mulVecLin :=
      sup_le hDM_U₀ (sup_le (hDM_eig 7 (Or.inl rfl)) (hDM_eig (-8) (Or.inr rfl)))
    have hsup78 : Module.finrank ℚ ↥(E7 ⊔ Em8) = m 7 + m (-8) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq E7 Em8
      rw [hdisj78.eq_bot, finrank_bot, add_zero] at h
      exact h
    have hsupU : Module.finrank ℚ ↥(U₀ ⊔ (E7 ⊔ Em8)) = Module.finrank ℚ U₀ + m 7 + m (-8) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U₀ (E7 ⊔ Em8)
      rw [hdisjU.eq_bot, finrank_bot, add_zero, hsup78] at h
      omega
    have hmono := Submodule.finrank_mono hle
    omega
  have hrange_dim : Module.finrank ℚ (LinearMap.range DM.mulVecLin) ≤ 56 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker DM.mulVecLin
    have hcard : Module.finrank ℚ (V → ℚ) = 3136 := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_self, V]
    omega
  have hrow_mem : ∀ x : V, DM x ∈ LinearMap.range DM.mulVecLin := by
    intro x
    refine ⟨Pi.single (M := fun _ : V => ℚ) x (1 : ℚ), ?_⟩
    ext y
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    have hterm : ∀ z : V,
        DM y z * Pi.single (M := fun _ : V => ℚ) x (1 : ℚ) z = if z = x then DM y x else 0 := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', if_pos (mem_univ x)]
    exact hDM_symm y x
  let S : Submodule ℚ (V → ℚ) := Submodule.span ℚ (Set.range fun c : Fin 56 => DM (0, c))
  have hS_le : S ≤ LinearMap.range DM.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hrow_mem (0, c)
  have hS_dim : 56 ≤ Module.finrank ℚ S := by
    let b : Fin 56 → S := fun c => ⟨DM (0, c), Submodule.subset_span ⟨c, rfl⟩⟩
    have hli : LinearIndependent ℚ b := by
      rw [Fintype.linearIndependent_iff]
      intro w hw a
      have heval := congr_fun (congr_arg Subtype.val hw) (0, a)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, b, DM, D,
        Matrix.of_apply, ↓reduceIte] at heval
      simpa [mul_ite] using heval
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hS_eq : S = LinearMap.range DM.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hS_le (le_trans hrange_dim hS_dim)
  intro x
  have hxS : DM x ∈ S := hS_eq.symm ▸ hrow_mem x
  rw [Submodule.mem_span_range_iff_exists_fun] at hxS
  rcases hxS with ⟨w, hw⟩
  refine ⟨w, fun y => ?_⟩
  have hy := congr_fun hw y
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, DM] using hy.symm
