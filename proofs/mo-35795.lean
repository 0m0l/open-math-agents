import OMAStatements.S_mo_35795
import Mathlib

namespace OMA.Helper_mo_35795

open OMA.S_mo_35795

private lemma sum_le_prefix_of_dominant {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {m : ℕ} {lam : Weight K m} (hlam : IsDominant lam) (T : Finset (Fin m)) :
    ∑ j ∈ T, lam j ≤ ∑ j : Fin m, if j.1 < T.card then lam j else 0 := by
  let A : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.1 < T.card)
  have hsumA : (∑ j : Fin m, if j.1 < T.card then lam j else 0) = ∑ j ∈ A, lam j := by
    rw [Finset.sum_filter]
  rw [hsumA]
  have hcardT : T.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ T
  have hcardA : A.card = T.card := by
    have := Fin.card_filter_val_lt (n := m) (m := T.card)
    simp only [A]
    rw [this]
    omega
  by_cases hT0 : T.card = 0
  · have hT : T = ∅ := Finset.card_eq_zero.mp hT0
    have hA : A = ∅ := Finset.card_eq_zero.mp (hcardA.trans hT0)
    rw [hT, hA]
  · let x : Fin m := ⟨T.card - 1, by omega⟩
    have hcard_sdiff : (T \ A).card = (A \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T A
      have h2 := Finset.card_sdiff_add_card_inter A T
      rw [Finset.inter_comm A T] at h2
      omega
    have hle1 : ∑ j ∈ T \ A, lam j ≤ ∑ _ ∈ T \ A, lam x := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjA : j ∉ A := (Finset.mem_sdiff.mp hj).2
      have hnotlt : ¬ j.1 < T.card := fun hlt => hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      exact hlam x j (by change T.card - 1 ≤ j.1; omega)
    have hle2 : ∑ _ ∈ A \ T, lam x ≤ ∑ i ∈ A \ T, lam i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
      have hilt : i.1 < T.card := (Finset.mem_filter.mp hiA).2
      exact hlam i x (by change i.1 ≤ T.card - 1; omega)
    have hnsmul : ∑ _ ∈ T \ A, lam x = ∑ _ ∈ A \ T, lam x := by
      simp [Finset.sum_const, hcard_sdiff]
    have hTsplit := Finset.sum_inter_add_sum_sdiff T A lam
    have hAsplit := Finset.sum_inter_add_sum_sdiff A T lam
    rw [Finset.inter_comm A T] at hAsplit
    linarith

private lemma part1 {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {m : ℕ}
    (lam mu : Weight K m) (hlam : IsDominant lam) (hmu : InWeylConvHull lam mu) :
    IsMajorized mu lam := by
  rcases hmu with ⟨k, c, σ, hc0, hc1, hrep⟩
  refine ⟨?_, ?_⟩
  · calc
      ∑ i : Fin m, mu i
          = ∑ i : Fin m, ∑ t : Fin k, c t * lam (σ t i) :=
              Finset.sum_congr rfl fun i _ => hrep i
      _ = ∑ t : Fin k, ∑ i : Fin m, c t * lam (σ t i) := Finset.sum_comm
      _ = ∑ t : Fin k, c t * ∑ i : Fin m, lam (σ t i) := by
            refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin k, c t * ∑ j : Fin m, lam j := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            exact Equiv.sum_comp (σ t) lam
      _ = (∑ t : Fin k, c t) * ∑ j : Fin m, lam j := (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin m, lam j := by rw [hc1, one_mul]
  · intro S
    let rhs := ∑ j : Fin m, if j.1 < S.card then lam j else 0
    have hsum : ∑ i ∈ S, mu i = ∑ t : Fin k, c t * ∑ i ∈ S, lam (σ t i) := by
      calc
        ∑ i ∈ S, mu i
            = ∑ i ∈ S, ∑ t : Fin k, c t * lam (σ t i) :=
                Finset.sum_congr rfl fun i _ => hrep i
        _ = ∑ t : Fin k, ∑ i ∈ S, c t * lam (σ t i) := Finset.sum_comm
        _ = ∑ t : Fin k, c t * ∑ i ∈ S, lam (σ t i) := by
              refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hsum]
    calc
      ∑ t : Fin k, c t * ∑ i ∈ S, lam (σ t i)
          ≤ ∑ t : Fin k, c t * rhs := by
            refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hc0 t)
            have hinj : (S.image (σ t)).card = S.card :=
              Finset.card_image_of_injective S (σ t).injective
            have hcomp : ∑ i ∈ S, lam (σ t i) = ∑ j ∈ S.image (σ t), lam j := by
              rw [Finset.sum_image]
              intro a _ b _ h
              exact (σ t).injective h
            rw [hcomp]
            simpa [rhs, hinj] using sum_le_prefix_of_dominant hlam (S.image (σ t))
      _ = (∑ t : Fin k, c t) * rhs := (Finset.sum_mul _ _ _).symm
      _ = rhs := by rw [hc1, one_mul]

private lemma minimalCosetRep_spec {K : Type*} [LinearOrder K] [AddCommMonoid K] {n : ℕ}
    (lam : Weight K (n + 1)) (hlam : IsDominant lam) (k : Fin (n + 1)) :
    IsLeviDominant (minimalCosetRep lam k) ∧ IsInterlacing (minimalCosetRep lam k) lam := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [minimalCosetRep, Fin.snoc_castSucc]
    exact hlam (k.succAbove i) (k.succAbove j) (Fin.succAbove_le_succAbove_iff.mpr hij)
  · simp only [minimalCosetRep]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_succAbove lam k, add_comm]
  · intro i
    simp only [minimalCosetRep, Fin.snoc_castSucc]
    have h1 : i.castSucc ≤ k.succAbove i := by
      by_cases h : i.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt k i h]
      · rw [Fin.succAbove_of_le_castSucc k i (not_lt.mp h)]
        exact Fin.castSucc_le_succ i
    have h2 : k.succAbove i ≤ i.succ := by
      by_cases h : i.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt k i h]
        exact Fin.castSucc_le_succ i
      · rw [Fin.succAbove_of_le_castSucc k i (not_lt.mp h)]
    exact ⟨hlam _ _ h2, hlam _ _ h1⟩

private lemma isInterlacing_of_inMinCosetConvHull {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] {n : ℕ} (lam : Weight K (n + 1))
    (hrep : ∀ k : Fin (n + 1), IsInterlacing (minimalCosetRep lam k) lam)
    (mu : Weight K (n + 1)) (hmu : InMinCosetConvHull lam mu) :
    IsInterlacing mu lam := by
  rcases hmu with ⟨c, hc0, hc1, hrep_mu⟩
  refine ⟨?_, ?_⟩
  · calc
      ∑ i : Fin (n + 1), mu i
          = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i :=
              Finset.sum_congr rfl fun i _ => hrep_mu i
      _ = ∑ k : Fin (n + 1), c k * ∑ i : Fin (n + 1), minimalCosetRep lam k i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin (n + 1), c k * ∑ i : Fin (n + 1), lam i := by
            refine Finset.sum_congr rfl fun k _ => by rw [(hrep k).1]
      _ = (∑ k : Fin (n + 1), c k) * ∑ i : Fin (n + 1), lam i := (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin (n + 1), lam i := by rw [hc1, one_mul]
  · intro i
    rw [hrep_mu i.castSucc]
    constructor
    · calc
        lam i.succ
            = (∑ k : Fin (n + 1), c k) * lam i.succ := by rw [hc1, one_mul]
        _ = ∑ k : Fin (n + 1), c k * lam i.succ := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i.castSucc :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hrep k).2 i).1 (hc0 k)
    · calc
        ∑ k : Fin (n + 1), c k * minimalCosetRep lam k i.castSucc
            ≤ ∑ k : Fin (n + 1), c k * lam i.castSucc :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hrep k).2 i).2 (hc0 k)
        _ = (∑ k : Fin (n + 1), c k) * lam i.castSucc := (Finset.sum_mul _ _ _).symm
        _ = lam i.castSucc := by rw [hc1, one_mul]

private lemma leviDom_and_majorized_of_isInterlacing {K : Type*} [Field K] [LinearOrder K]
    [IsOrderedRing K] {n : ℕ} (lam : Weight K (n + 1)) (hlam : IsDominant lam)
    (mu : Weight K (n + 1)) (hmu : IsInterlacing mu lam) :
    IsLeviDominant mu ∧ IsMajorized mu lam := by
  refine ⟨?_, hmu.1, ?_⟩
  · intro i j hij
    rcases lt_or_eq_of_le hij with hijlt | rfl
    · have hsucc_le : i.succ ≤ j.castSucc := hijlt
      exact (hmu.2 j).2.trans ((hlam i.succ j.castSucc hsucc_le).trans (hmu.2 i).1)
    · exact le_rfl
  · intro S
    by_cases hlast : Fin.last n ∈ S
    · let U : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.castSucc ∉ S)
      have hSc : Sᶜ = U.image Fin.castSucc := by
        ext x
        simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, U]
        constructor
        · intro hx
          refine Fin.lastCases ?_ (fun r hr => ⟨r, hr, rfl⟩) x hx
          intro hfl
          exact (hfl hlast).elim
        · rintro ⟨r, hr, rfl⟩
          exact hr
      let T : Finset (Fin (n + 1)) := U.image Fin.succ
      have hcardT : T.card = Sᶜ.card := by
        rw [hSc, Finset.card_image_of_injective _ (Fin.castSucc_injective _),
            Finset.card_image_of_injective _ (Fin.succ_injective _)]
      have hcardTc : Tᶜ.card = S.card := by
        have h1 := Finset.card_compl_add_card T
        have h2 := Finset.card_compl_add_card S
        omega
      have hT_le_Sc : ∑ j ∈ T, lam j ≤ ∑ j ∈ Sᶜ, mu j := by
        rw [hSc, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h),
            Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
        exact Finset.sum_le_sum fun r _ => (hmu.2 r).1
      have hS_add : ∑ j ∈ S, mu j + ∑ j ∈ Sᶜ, mu j = ∑ j : Fin (n + 1), lam j := by
        rw [Finset.sum_add_sum_compl, hmu.1]
      have hT_add : ∑ j ∈ T, lam j + ∑ j ∈ Tᶜ, lam j = ∑ j : Fin (n + 1), lam j :=
        Finset.sum_add_sum_compl T lam
      have hS_le_Tc : ∑ j ∈ S, mu j ≤ ∑ j ∈ Tᶜ, lam j := by linarith
      exact hS_le_Tc.trans (by simpa [hcardTc] using sum_le_prefix_of_dominant hlam Tᶜ)
    · let U : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => r.castSucc ∈ S)
      have hS : S = U.image Fin.castSucc := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U]
        constructor
        · intro hx
          refine Fin.lastCases ?_ (fun r hr => ⟨r, hr, rfl⟩) x hx
          intro hfl
          exact (hlast hfl).elim
        · rintro ⟨r, hr, rfl⟩
          exact hr
      have hle : ∑ j ∈ S, mu j ≤ ∑ j ∈ S, lam j := by
        rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h),
          Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
        exact Finset.sum_le_sum fun r _ => (hmu.2 r).2
      exact hle.trans (sum_le_prefix_of_dominant hlam S)

private lemma boxVertex_isInterlacing {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} (lam : Weight K (n + 1)) (hlam : IsDominant lam) (ε : Fin n → Bool) :
    IsInterlacing (boxVertex lam ε) lam := by
  refine ⟨?_, ?_⟩
  · simp only [boxVertex]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · intro i
    simp only [boxVertex, Fin.snoc_castSucc]
    cases ε i
    · exact ⟨le_rfl, hlam i.castSucc i.succ (Fin.castSucc_le_succ i)⟩
    · exact ⟨hlam i.castSucc i.succ (Fin.castSucc_le_succ i), le_rfl⟩

private lemma boxVertex_decomp {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}
    (lam : Weight K (n + 1)) (hlam : IsDominant lam)
    (mu : Weight K (n + 1)) (hmu : IsInterlacing mu lam) :
    ∃ w : (Fin n → Bool) → K,
      (∀ ε, 0 ≤ w ε) ∧
      (∑ ε : Fin n → Bool, w ε = 1) ∧
      (∀ ε, IsInterlacing (boxVertex lam ε) lam) ∧
      ∀ i : Fin (n + 1), mu i = ∑ ε : Fin n → Bool, w ε * boxVertex lam ε i := by
  let p : Fin n → K := fun i =>
    if lam i.castSucc = lam i.succ then 1
    else (mu i.castSucc - lam i.succ) / (lam i.castSucc - lam i.succ)
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i
    dsimp [p]
    split_ifs with heq
    · exact zero_le_one
    · have hle : lam i.succ < lam i.castSucc :=
        lt_of_le_of_ne (hlam i.castSucc i.succ (Fin.castSucc_le_succ i)) (Ne.symm heq)
      exact div_nonneg (sub_nonneg.mpr (hmu.2 i).1) (sub_pos.mpr hle).le
  have hp1 : ∀ i, p i ≤ 1 := by
    intro i
    dsimp [p]
    split_ifs with heq
    · exact le_rfl
    · have hlt : lam i.succ < lam i.castSucc :=
        lt_of_le_of_ne (hlam i.castSucc i.succ (Fin.castSucc_le_succ i)) (Ne.symm heq)
      exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right (hmu.2 i).2 _)
  have hp_comb : ∀ i, p i * lam i.castSucc + (1 - p i) * lam i.succ = mu i.castSucc := by
    intro i
    dsimp [p]
    split_ifs with heq
    · have h1 := (hmu.2 i).1
      have h2 := (hmu.2 i).2
      linarith
    · have hne : lam i.castSucc - lam i.succ ≠ 0 := sub_ne_zero.mpr heq
      have := div_mul_cancel₀ (mu i.castSucc - lam i.succ) hne
      linear_combination this
  let f : Fin n → Bool → K := fun i b => if b then p i else 1 - p i
  let w : (Fin n → Bool) → K := fun ε => ∏ i : Fin n, f i (ε i)
  have hw_sum : ∑ ε : Fin n → Bool, w ε = 1 := by
    dsimp [w]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [f]
  refine ⟨w, ?_, hw_sum, fun ε => boxVertex_isInterlacing lam hlam ε, ?_⟩
  · intro ε
    refine Finset.prod_nonneg fun i _ => ?_
    cases ε i
    · simp [f, sub_nonneg.mpr (hp1 i)]
    · simp [f, hp0 i]
  · have hcoord : ∀ r : Fin n,
        mu r.castSucc = ∑ ε : Fin n → Bool, w ε * boxVertex lam ε r.castSucc := by
      intro r
      let h : Bool → K := fun b => if b then lam r.castSucc else lam r.succ
      have hbox : ∀ ε : Fin n → Bool, boxVertex lam ε r.castSucc = h (ε r) := by
        intro ε
        simp [boxVertex, h]
      let g : Fin n → Bool → K := fun i b => if i = r then f r b * h b else f i b
      have hterm : ∀ ε : Fin n → Bool,
          w ε * boxVertex lam ε r.castSucc = ∏ i : Fin n, g i (ε i) := by
        intro ε
        rw [hbox ε]
        dsimp [w]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (ε i)) (Finset.mem_univ r)]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (ε i)) (Finset.mem_univ r)]
        have hg_r : g r (ε r) = f r (ε r) * h (ε r) := by simp [g]
        have hg_rest : ∏ i ∈ Finset.univ.erase r, g i (ε i) =
            ∏ i ∈ Finset.univ.erase r, f i (ε i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ r := (Finset.mem_erase.mp hi).1
          simp [g, hne]
        rw [hg_r, hg_rest]
        ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum]
      rw [Finset.prod_eq_single r]
      · simp [g, f, h, hp_comb r]
      · intro i _ hne
        simp [g, f, hne]
      · intro hnot
        exact (hnot (Finset.mem_univ r)).elim
    intro i
    refine Fin.lastCases ?_ (fun r => hcoord r) i
    have hsum_mu : mu (Fin.last n) = (∑ j : Fin (n + 1), lam j) - ∑ r : Fin n, mu r.castSucc := by
      have := hmu.1
      rw [Fin.sum_univ_castSucc] at this
      exact eq_sub_of_add_eq' this
    have hsum_box : ∀ ε : Fin n → Bool,
        w ε * boxVertex lam ε (Fin.last n) =
          w ε * (∑ j : Fin (n + 1), lam j) - ∑ r : Fin n, w ε * boxVertex lam ε r.castSucc := by
      intro ε
      rw [← Finset.mul_sum, ← mul_sub]
      simp [boxVertex]
    rw [Finset.sum_congr rfl (fun ε _ => hsum_box ε), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, one_mul, Finset.sum_comm]
    have hsum_r : ∑ r : Fin n, ∑ ε : Fin n → Bool, w ε * boxVertex lam ε r.castSucc =
        ∑ r : Fin n, mu r.castSucc :=
      Finset.sum_congr rfl fun r _ => (hcoord r).symm
    rw [hsum_r, hsum_mu]

private lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (F : (Fin 2 → Bool) → α) :
    ∑ ε : Fin 2 → Bool, F ε =
      F (fun i => if i = 0 then true else true) +
      F (fun i => if i = 0 then true else false) +
      F (fun i => if i = 0 then false else true) +
      F (fun i => if i = 0 then false else false) := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun ε => (ε 0, ε 1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ε => by ext i; fin_cases i <;> simp }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e]
  abel

private lemma part3a_core {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (lam mu : Weight K 3) (w : (Fin 2 → Bool) → K) (hw0 : ∀ ε, 0 ≤ w ε)
    (hw1 : ∑ ε, w ε = 1)
    (hwrep : ∀ (i : Fin (2 + 1)), mu i = ∑ ε, w ε * boxVertex lam ε i) (t : K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht_b : t * lam 0 + (1 - t) * lam 2 = lam 1) :
    InWeylConvHull lam mu := by
  have bv0 : ∀ ε : Fin 2 → Bool, boxVertex lam ε 0 = if ε 0 then lam 0 else lam 1 := by
    intro ε; rfl
  have bv1 : ∀ ε : Fin 2 → Bool, boxVertex lam ε 1 = if ε 1 then lam 1 else lam 2 := by
    intro ε; rfl
  have bv2 : ∀ ε : Fin 2 → Bool, boxVertex lam ε 2 = lam 0 + lam 1 + lam 2 -
      ((if ε 0 then lam 0 else lam 1) + (if ε 1 then lam 1 else lam 2)) := by
    intro ε
    show (∑ j : Fin 3, lam j) - ∑ i : Fin 2, _ = _
    simp [Fin.sum_univ_three, Fin.sum_univ_two]
  have e0 := hwrep 0
  have e1 := hwrep 1
  have e2 := hwrep 2
  rw [sum_fin2_bool] at e0 e1 e2 hw1
  simp only [bv0, bv1, bv2] at e0 e1 e2
  have p1 := hw0 (fun i => if i = 0 then true else true)
  have p2 := hw0 (fun i => if i = 0 then true else false)
  have p3 := hw0 (fun i => if i = 0 then false else true)
  have p4 := hw0 (fun i => if i = 0 then false else false)
  generalize w (fun i => if i = 0 then true else true) = a1 at e0 e1 e2 hw1 p1
  generalize w (fun i => if i = 0 then true else false) = a2 at e0 e1 e2 hw1 p2
  generalize w (fun i => if i = 0 then false else true) = a3 at e0 e1 e2 hw1 p3
  generalize w (fun i => if i = 0 then false else false) = a4 at e0 e1 e2 hw1 p4
  simp at e0 e1 e2
  let coeff : Fin 4 → K := ![a1, a2, a3 * t, a3 * (1 - t) + a4]
  let σ : Fin 4 → Equiv.Perm (Fin 3) :=
    ![Equiv.refl (Fin 3), Equiv.swap 1 2, Equiv.swap 0 1, (Equiv.swap 1 2).trans (Equiv.swap 0 1)]
  refine ⟨4, coeff, σ, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact p1
    · exact p2
    · exact mul_nonneg p3 ht0
    · exact add_nonneg (mul_nonneg p3 (sub_nonneg.mpr ht1)) p4
  · simp [Fin.sum_univ_four, coeff]
    linear_combination hw1
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_four, coeff, σ, Equiv.swap_apply_of_ne_of_ne]
    · linear_combination e0
    · linear_combination e1 - a3 * ht_b
    · linear_combination e2 + a3 * ht_b

private lemma part3a {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]
    (lam mu : Weight K 3) (hlam : IsDominant lam) (hmu : IsInterlacing mu lam) :
    InWeylConvHull lam mu ∧ IsLeviDominant mu := by
  refine ⟨?_, (leviDom_and_majorized_of_isInterlacing lam hlam mu hmu).1⟩
  rcases boxVertex_decomp lam hlam mu hmu with ⟨w, hw0, hw1, _, hwrep⟩
  have hcb : lam 2 ≤ lam 1 := hlam 1 2 (by decide)
  have hba : lam 1 ≤ lam 0 := hlam 0 1 (by decide)
  have hca : lam 2 ≤ lam 0 := hcb.trans hba
  let t : K := if lam 0 = lam 2 then 1 else (lam 1 - lam 2) / (lam 0 - lam 2)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    split_ifs with heq
    · exact zero_le_one
    · have hlt : lam 2 < lam 0 := lt_of_le_of_ne hca (Ne.symm heq)
      exact div_nonneg (sub_nonneg.mpr hcb) (sub_pos.mpr hlt).le
  have ht1 : t ≤ 1 := by
    dsimp [t]
    split_ifs with heq
    · exact le_rfl
    · have hlt : lam 2 < lam 0 := lt_of_le_of_ne hca (Ne.symm heq)
      exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hba _)
  have ht_b : t * lam 0 + (1 - t) * lam 2 = lam 1 := by
    dsimp [t]
    split_ifs with heq
    · linarith
    · have hne : lam 0 - lam 2 ≠ 0 := sub_ne_zero.mpr heq
      have := div_mul_cancel₀ (lam 1 - lam 2) hne
      linear_combination this
  exact part3a_core lam mu w hw0 hw1 hwrep t ht0 ht1 ht_b

private lemma part3b {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    let lam : Weight K 3 := vec3 2 0 0
    let mu : Weight K 3 := vec3 1 1 0
    IsDominant lam ∧ IsLeviDominant mu ∧ InWeylConvHull lam mu ∧
      IsMajorized mu lam ∧ ¬ IsInterlacing mu lam := by
  intro lam mu
  have hdom : IsDominant lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam, vec3]
  have hldom : IsLeviDominant mu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [mu, vec3]
  have hconv : InWeylConvHull lam mu := by
    refine ⟨2, fun _ => (1 : K) / 2, ![Equiv.refl (Fin 3), Equiv.swap 0 1], ?_, ?_, ?_⟩
    · intro _; positivity
    · norm_num [Fin.sum_univ_two]
    · intro i
      fin_cases i <;> norm_num [mu, lam, vec3, Fin.sum_univ_two, Equiv.swap_apply_of_ne_of_ne]
  have hmaj : IsMajorized mu lam := part1 lam mu hdom hconv
  refine ⟨hdom, hldom, hconv, hmaj, ?_⟩
  intro hint
  have h1 := (hint.2 1).2
  simp [mu, lam, vec3] at h1
  linarith

private lemma part3c {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] :
    let lam : Weight K 3 := vec3 2 1 0
    let mu : Weight K 3 := vec3 1 1 1
    IsDominant lam ∧ IsInterlacing mu lam ∧ ¬ InMinCosetConvHull lam mu := by
  intro lam mu
  have hdom : IsDominant lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam, vec3]
  have hint : IsInterlacing mu lam := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_three, mu, lam, vec3]; ring
    · intro i
      fin_cases i <;> simp [mu, lam, vec3]
  refine ⟨hdom, hint, ?_⟩
  rintro ⟨c, hc0, hc1, hrep⟩
  have h0 := hrep 0
  have h1 := hrep 1
  rw [Fin.sum_univ_three] at h0 h1
  have q00 : minimalCosetRep lam 0 0 = 1 := rfl
  have q10 : minimalCosetRep lam 1 0 = 2 := rfl
  have q20 : minimalCosetRep lam 2 0 = 2 := rfl
  have q01 : minimalCosetRep lam 0 1 = 0 := rfl
  have q11 : minimalCosetRep lam 1 1 = 0 := rfl
  have q21 : minimalCosetRep lam 2 1 = 1 := rfl
  have m0 : mu 0 = 1 := rfl
  have m1 : mu 1 = 1 := rfl
  rw [q00, q10, q20, m0] at h0
  rw [q01, q11, q21, m1] at h1
  have hc0_0 := hc0 0
  have hc0_1 := hc0 1
  have hc0_2 := hc0 2
  linarith

end OMA.Helper_mo_35795

theorem OMA.solution : type_of% @OMA.S_mo_35795.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ m lam mu hlam hmu
    exact OMA.Helper_mo_35795.part1 lam mu hlam hmu
  · intro K _ _ _ n lam hlam
    have hrep := fun k => OMA.Helper_mo_35795.minimalCosetRep_spec lam hlam k
    refine ⟨hrep, ?_, ?_, ?_⟩
    · exact OMA.Helper_mo_35795.isInterlacing_of_inMinCosetConvHull lam (fun k => (hrep k).2)
    · exact OMA.Helper_mo_35795.leviDom_and_majorized_of_isInterlacing lam hlam
    · exact OMA.Helper_mo_35795.boxVertex_decomp lam hlam
  · intro K _ _ _
    refine ⟨OMA.Helper_mo_35795.part3a, OMA.Helper_mo_35795.part3b, OMA.Helper_mo_35795.part3c⟩
