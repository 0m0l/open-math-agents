import OMAStatements.S_mo_35795
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic

open OMA.S_mo_35795
open scoped BigOperators

namespace OMA.P_mo_35795

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

lemma topSum {n : ℕ} {lam : Weight K n} (hl : IsDominant lam) (S : Finset (Fin n)) :
    ∑ i ∈ S, lam i ≤ ∑ j : Fin n, if j.val < S.card then lam j else 0 := by
  classical
  let e := S.orderEmbOfFin rfl
  have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
  let p := Fin.castLEEmb hc
  have hp : Finset.univ.map p = Finset.univ.filter (fun j : Fin n => j.val < S.card) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨i, h⟩ => h ▸ i.isLt, fun h => ⟨⟨j.val, h⟩, Fin.ext rfl⟩⟩
  have he (k : ℕ) (q : Fin k ↪o Fin n) (i : Fin k) : i.val ≤ (q i).val := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have h := q.strictMono i.castSucc_lt_succ
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih h)
  have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ rfl
  have hleft : (∑ i ∈ S, lam i) = ∑ i : Fin S.card, lam (e i) := by
    calc
      _ = ∑ i ∈ Finset.univ.map e.toEmbedding, lam i := by rw [hmap]
      _ = _ := Finset.sum_map _ _ _
  rw [← Finset.sum_filter, ← hp, Finset.sum_map, hleft]
  apply Finset.sum_le_sum
  intro i _
  exact hl _ _ (he _ e i)

lemma average {ι : Type*} [Fintype ι] {w x : ι → K} {a : K}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∀ i, x i ≤ a) :
    ∑ i, w i * x i ≤ a := by
  calc
    _ ≤ ∑ i, w i * a := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)
    _ = a := by rw [← Finset.sum_mul, hs, one_mul]

lemma major {n : ℕ} {lam mu : Weight K n} (hl : IsDominant lam)
    (hm : InWeylConvHull lam mu) : IsMajorized mu lam := by
  obtain ⟨m, w, σ, hw, hs, hx⟩ := hm
  have hsum (S : Finset (Fin n)) :
      ∑ i ∈ S, mu i = ∑ t, w t * ∑ i ∈ S, lam (σ t i) := by
    simp only [hx, Finset.mul_sum]
    rw [Finset.sum_comm]
  constructor
  · rw [hsum]
    simp only [Equiv.sum_comp]
    rw [← Finset.sum_mul, hs, one_mul]
  · intro S
    rw [hsum]
    apply average hw hs
    intro t
    simpa only [Finset.sum_map, Finset.card_map, Equiv.coe_toEmbedding] using
      topSum hl (S.map (σ t).toEmbedding)

lemma levi {n : ℕ} {lam mu : Weight K (n + 1)} (hl : IsDominant lam)
    (hm : IsInterlacing mu lam) : IsLeviDominant mu := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (hm.2 j).2.trans ((hl _ _ (Fin.succ_le_castSucc_iff.mpr h)).trans (hm.2 i).1)
  · exact le_rfl

lemma rep {n : ℕ} {lam : Weight K (n + 1)} (hl : IsDominant lam) (k : Fin (n + 1)) :
    IsInterlacing (minimalCosetRep lam k) lam := by
  constructor
  · rw [Fin.sum_univ_castSucc]
    simp only [minimalCosetRep, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_succAbove lam k, add_comm]
  · intro i
    simp only [minimalCosetRep, Fin.snoc_castSucc, Fin.succAbove]
    split <;> exact ⟨hl _ _ (by first | rfl | exact Nat.le_succ _),
      hl _ _ (by first | rfl | exact Nat.le_succ _)⟩

lemma minHull {n : ℕ} {lam mu : Weight K (n + 1)} (hl : IsDominant lam)
    (hm : InMinCosetConvHull lam mu) : IsInterlacing mu lam := by
  obtain ⟨w, hw, hs, hx⟩ := hm
  constructor
  · simp only [hx]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (rep hl _).1]
    rw [← Finset.sum_mul, hs, one_mul]
  · intro i
    rw [hx]
    refine ⟨?_, average hw hs (fun k => ((rep hl k).2 i).2)⟩
    calc
      lam i.succ = ∑ k, w k * lam i.succ := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((rep hl k).2 i).1 (hw k)

lemma interMajor {n : ℕ} {lam mu : Weight K (n + 1)} (hl : IsDominant lam)
    (hm : IsInterlacing mu lam) : IsMajorized mu lam := by
  classical
  refine ⟨hm.1, fun S => ?_⟩
  by_cases h : Fin.last n ∈ S
  · let T := Sᶜ.map (finRotate (n + 1)).toEmbedding
    have htail : ∑ j : Fin (n + 1), (if j.val < S.card then 0 else lam j) ≤ ∑ j ∈ T, lam j := by
      have hp := topSum hl Tᶜ
      have ht : Tᶜ.card = S.card := by
        have hn : S.card ≤ n + 1 := by simpa using Finset.card_le_univ S
        simp [T, Finset.card_compl]
        omega
      rw [ht] at hp
      have ha := Finset.sum_compl_add_sum T (fun j => lam j)
      have hb : (∑ j : Fin (n + 1), (if j.val < S.card then lam j else 0)) +
          (∑ j : Fin (n + 1), (if j.val < S.card then 0 else lam j)) = ∑ j, lam j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split <;> simp_all
      linarith only [ha, hb, hp]
    have hc : ∑ j ∈ T, lam j ≤ ∑ j ∈ Sᶜ, mu j := by
      rw [Finset.sum_map]
      apply Finset.sum_le_sum
      intro j hj
      have hn : j ≠ Fin.last n := fun he => (Finset.mem_compl.mp hj) (he ▸ h)
      let i := j.castPred hn
      have hi : i.castSucc = j := Fin.castSucc_castPred j hn
      have hr : finRotate (n + 1) j = i.succ := by
        rw [← hi]
        exact finRotate_of_lt i.isLt
      change lam (finRotate (n + 1) j) ≤ mu j
      rw [hr, ← hi]
      exact (hm.2 i).1
    have ha := Finset.sum_add_sum_compl S mu
    have hb : (∑ j : Fin (n + 1), (if j.val < S.card then lam j else 0)) +
        (∑ j : Fin (n + 1), (if j.val < S.card then 0 else lam j)) = ∑ j, lam j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split <;> simp_all
    linarith only [ha, hb, hm.1, htail.trans hc]
  · refine le_trans (Finset.sum_le_sum fun j hj => ?_) (topSum hl S)
    have hn : j ≠ Fin.last n := fun he => h (he ▸ hj)
    simpa only [Fin.castSucc_castPred] using (hm.2 (j.castPred hn)).2

lemma interpolate {a x b : K} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : K, 0 ≤ t ∧ 0 ≤ 1 - t ∧ t * b + (1 - t) * a = x := by
  rcases lt_or_eq_of_le (ha.trans hb) with h | h
  · let t := (x - a) / (b - a)
    have hd : 0 < b - a := sub_pos.mpr h
    refine ⟨t, div_nonneg (sub_nonneg.mpr ha) hd.le, sub_nonneg.mpr ?_, ?_⟩
    · exact (div_le_one₀ hd).mpr (sub_le_sub_right hb a)
    · have ht : t * (b - a) = x - a := div_mul_cancel₀ _ hd.ne'
      linarith only [ht]
  · have hx : a = x := by linarith only [ha, hb, h]
    subst x
    exact ⟨0, le_rfl, by simp, by simp⟩

lemma box {n : ℕ} {lam mu : Weight K (n + 1)} (hl : IsDominant lam)
    (hm : IsInterlacing mu lam) :
    ∃ w : (Fin n → Bool) → K, (∀ ε, 0 ≤ w ε) ∧ (∑ ε, w ε = 1) ∧
      (∀ ε, IsInterlacing (boxVertex lam ε) lam) ∧
      ∀ i, mu i = ∑ ε, w ε * boxVertex lam ε i := by
  classical
  choose t ht ht' hmix using fun i : Fin n => interpolate (hm.2 i).1 (hm.2 i).2
  let f (i : Fin n) (b : Bool) := if b then t i else 1 - t i
  let v (i : Fin n) (b : Bool) := if b then lam i.castSucc else lam i.succ
  let w (ε : Fin n → Bool) := ∏ i, f i (ε i)
  have boolSum (g : Bool → K) : ∑ b, g b = g false + g true := by
    simp [Fintype.univ_bool, add_comm]
  have hf (i) : ∑ b, f i b = 1 := by rw [boolSum]; simp [f]
  have hv (i) : ∑ b, f i b * v i b = mu i.castSucc := by
    rw [boolSum, add_comm]
    exact hmix i
  have hs : ∑ ε, w ε = 1 := by
    change (∑ ε : Fin n → Bool, ∏ i, f i (ε i)) = 1
    rw [← Fintype.prod_sum]
    simp only [hf, Finset.prod_const_one]
  have hb (ε : Fin n → Bool) : IsInterlacing (boxVertex lam ε) lam := by
    constructor
    · rw [Fin.sum_univ_castSucc]
      simp [boxVertex]
    · intro i
      simpa only [boxVertex, Fin.snoc_castSucc] using
        show lam i.succ ≤ v i (ε i) ∧ v i (ε i) ≤ lam i.castSucc from by
          have h := hl i.castSucc i.succ (Nat.le_succ _)
          cases ε i <;> simp [v, *]
  have hx (i : Fin n) : mu i.castSucc = ∑ ε, w ε * boxVertex lam ε i.castSucc := by
    let g (j : Fin n) (b : Bool) := if j = i then f j b * v j b else f j b
    have hsum (j) : (∑ b, g j b) = if j = i then mu i.castSucc else 1 := by
      by_cases h : j = i
      · subst j; simpa [g] using hv i
      · simpa [g, h] using hf j
    have he (ε : Fin n → Bool) : (∏ j, g j (ε j)) = w ε * v i (ε i) := by
      change (∏ j, g j (ε j)) = (∏ j, f j (ε j)) * v i (ε i)
      rw [← Finset.prod_erase_mul _ (fun j => g j (ε j)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ (fun j => f j (ε j)) (Finset.mem_univ i)]
      simp only [g, if_pos rfl, mul_assoc]
      congr 1
      exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    simp only [boxVertex, Fin.snoc_castSucc]
    change mu i.castSucc = ∑ ε, w ε * v i (ε i)
    simp_rw [← he]
    rw [← Fintype.prod_sum]
    simp only [hsum, Fintype.prod_ite_eq']
  refine ⟨w, fun ε => Finset.prod_nonneg fun i _ => ?_, hs, hb, fun i => ?_⟩
  · cases ε i <;> simp [f, ht, ht']
  · refine Fin.lastCases ?_ hx i
    have trace : ∑ j, (∑ ε, w ε * boxVertex lam ε j) = ∑ j, lam j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hb _).1]
      rw [← Finset.sum_mul, hs, one_mul]
    have ht := hm.1
    rw [Fin.sum_univ_castSucc] at trace ht
    simp_rw [← hx] at trace
    linarith only [trace, ht]

lemma hullThree {lam mu : Weight K 3} (hl : IsDominant lam) (hm : IsInterlacing mu lam) :
    InWeylConvHull lam mu := by
  have h0 : lam 1 ≤ mu 0 ∧ mu 0 ≤ lam 0 := hm.2 (0 : Fin 2)
  have h1 : lam 2 ≤ mu 1 ∧ mu 1 ≤ lam 1 := hm.2 (1 : Fin 2)
  obtain ⟨p, hp, hp', hpv⟩ := interpolate h0.1 h0.2
  obtain ⟨q, hq, hq', hqv⟩ := interpolate h1.1 h1.2
  obtain ⟨r, hr, hr', hrv⟩ := interpolate (hl 1 2 (by decide)) (hl 0 1 (by decide))
  refine ⟨5, ![p*q, p*(1-q), (1-p)*(1-q), (1-p)*q*r, (1-p)*q*(1-r)],
    ![Equiv.refl _, Equiv.swap 1 2, finRotate 3, Equiv.refl _, Equiv.swap 0 2], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_succ]
    ring
  · have he : finRotate 3 0 = 1 ∧ finRotate 3 1 = 2 ∧ finRotate 3 2 = 0 := by decide
    have ht := hm.1
    simp [Fin.sum_univ_succ] at ht
    intro i
    fin_cases i <;>
      simp [Fin.sum_univ_succ, he.1, he.2.1, he.2.2, Equiv.swap_apply_def]
    · linear_combination -hpv - (1-p)*q*hrv
    · linear_combination -hqv
    · linear_combination ht + hpv + hqv + (1-p)*q*hrv

lemma strictness :
    (let lam : Weight K 3 := vec3 2 0 0
     let mu : Weight K 3 := vec3 1 1 0
     IsDominant lam ∧ IsLeviDominant mu ∧ InWeylConvHull lam mu ∧
       IsMajorized mu lam ∧ ¬ IsInterlacing mu lam) ∧
    (let lam : Weight K 3 := vec3 2 1 0
     let mu : Weight K 3 := vec3 1 1 1
     IsDominant lam ∧ IsInterlacing mu lam ∧ ¬ InMinCosetConvHull lam mu) := by
  have hd {b : K} (h0 : 0 ≤ b) (h2 : b ≤ 2) : IsDominant (vec3 2 b 0) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [vec3] <;> norm_num at *
  have ha : IsDominant (vec3 (2 : K) 0 0) := hd le_rfl (by norm_num)
  have hb : InWeylConvHull (vec3 (2 : K) 0 0) (vec3 1 1 0) := by
    refine ⟨2, ![1/2, 1/2], ![Equiv.refl _, Equiv.swap 0 1], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ, Equiv.swap_apply_def, vec3]
  constructor
  · refine ⟨ha, fun i j _ => ?_, hb, major ha hb, fun h => ?_⟩
    · fin_cases i <;> fin_cases j <;> exact le_rfl
    · have hbad : (1 : K) ≤ 0 := (h.2 (1 : Fin 2)).2
      exact (not_le.mpr zero_lt_one) hbad
  · refine ⟨hd (by norm_num) (by norm_num), ⟨?_, ?_⟩, ?_⟩
    · norm_num [Fin.sum_univ_succ, vec3]
    · intro i
      fin_cases i
      · change (1 : K) ≤ 1 ∧ (1 : K) ≤ 2
        norm_num
      · change (0 : K) ≤ 1 ∧ (1 : K) ≤ 1
        norm_num
    · rintro ⟨w, hw, hs, hx⟩
      have h0 := hx 0
      have h1 := hx 1
      change (1 : K) = _ at h0 h1
      have hs' : w 0 + w 1 + w 2 = 1 := (Fin.sum_univ_three w).symm.trans hs
      simp only [Fin.sum_univ_succ] at h0 h1
      change (1 : K) = w 0 * 1 + (w 1 * 2 + (w 2 * 2 + 0)) at h0
      change (1 : K) = w 0 * 0 + (w 1 * 0 + (w 2 * 1 + 0)) at h1
      linarith only [h0, h1, hs', hw 1]

end OMA.P_mo_35795

open OMA.P_mo_35795

theorem OMA.solution : type_of% @OMA.S_mo_35795.main := by
  refine ⟨fun lam mu hl hm => major hl hm, ?_, ?_⟩
  · intro K _ _ _ n lam hl
    exact ⟨fun k => ⟨levi hl (rep hl k), rep hl k⟩, fun _ => minHull hl,
      fun _ hm => ⟨levi hl hm, interMajor hl hm⟩, fun _ => box hl⟩
  · intro K _ _ _
    exact ⟨fun _ _ hl hm => ⟨hullThree hl hm, levi hl hm⟩, strictness⟩
