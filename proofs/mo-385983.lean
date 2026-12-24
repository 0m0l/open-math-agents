import OMAStatements.S_mo_385983
import Mathlib

namespace OMA.P_mo_385983

open OMA.S_mo_385983

private def flip8 (k : Fin 8) (v : Bits8) : Bits8 := Function.update v k (!v k)

private lemma flip8_flip8 (k : Fin 8) (v : Bits8) : flip8 k (flip8 k v) = v := by
  funext j; by_cases h : j = k
  · subst h; simp [flip8]
  · simp [flip8, h]

private lemma flip8_comm (k1 k2 : Fin 8) (v : Bits8) :
    flip8 k1 (flip8 k2 v) = flip8 k2 (flip8 k1 v) := by
  funext j
  by_cases h1 : j = k1
  · subst h1; by_cases h2 : j = k2
    · subst h2; rfl
    · simp [flip8, h2]
  · by_cases h2 : j = k2
    · subst h2; simp [flip8, h1]
    · simp [flip8, h1, h2]

private lemma bitParity_flip8 (k : Fin 8) (v : Bits8) :
    bitParity (flip8 k v) = !bitParity v := by
  unfold bitParity flip8
  set S := Finset.univ.filter (fun j : Fin 8 => v j = true)
  set T := Finset.univ.filter (fun j : Fin 8 => Function.update v k (!v k) j = true)
  by_cases hk : v k = true
  · have hmem : k ∈ S := by simp [S, hk]
    have hT : T = S.erase k := by
      ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hj : j = k
      · subst hj; simp [hk]
      · simp [hj]
    rw [hT, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨k, hmem⟩
    have : (S.card - 1) % 2 = 1 ↔ S.card % 2 ≠ 1 := by omega
    cases h : (S.card % 2 == 1) <;> simp_all
  · have hfk : v k = false := by cases hv : v k <;> simp_all
    have hnm : k ∉ S := by simp [S, hfk]
    have hT : T = insert k S := by
      ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = k
      · subst hj; simp [hfk]
      · simp [hj]
    rw [hT, Finset.card_insert_of_notMem hnm]
    cases h : (S.card % 2 == 1) <;> simp_all <;> omega

private noncomputable def sgn16 (k : Fin 8) (v : Bits8) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => j.1 < k.1), (if v j then (-1 : ℂ) else 1)

private noncomputable def ph16 (i : Fin 16) (v : Bits8) : ℂ :=
  sgn16 ⟨i.1 / 2, by omega⟩ v *
    (if i.1 % 2 = 0 then 1 else if v ⟨i.1 / 2, by omega⟩ then -Complex.I else Complex.I)

private lemma sgn16_flip_eq (k : Fin 8) (v : Bits8) : sgn16 k (flip8 k v) = sgn16 k v := by
  apply Finset.prod_congr rfl; intro j hj
  have hlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
  simp [flip8, show j ≠ k from fun h => by subst h; omega]

private lemma sgn16_flip_lt (k1 k2 : Fin 8) (h : k1.1 < k2.1) (v : Bits8) :
    sgn16 k2 (flip8 k1 v) = -sgn16 k2 v := by
  unfold sgn16
  have hm : k1 ∈ Finset.univ.filter (fun j : Fin 8 => j.1 < k2.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  rw [← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ _ hm]
  have hr :
      ∏ j ∈ (Finset.univ.filter (fun j : Fin 8 => j.1 < k2.1)).erase k1,
        (if flip8 k1 v j then (-1 : ℂ) else 1) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin 8 => j.1 < k2.1)).erase k1,
        (if v j then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl; intro j hj; simp [flip8, (Finset.mem_erase.mp hj).1]
  rw [hr]; simp only [flip8, Function.update_self]; cases v k1 <;> simp

private lemma sgn16_flip_gt (k1 k2 : Fin 8) (h : k2.1 < k1.1) (v : Bits8) :
    sgn16 k2 (flip8 k1 v) = sgn16 k2 v := by
  apply Finset.prod_congr rfl; intro j hj
  have hlt : j.1 < k2.1 := (Finset.mem_filter.mp hj).2
  simp [flip8, show j ≠ k1 from fun heq => by subst heq; omega]

private lemma sgn16_sq (k : Fin 8) (v : Bits8) : sgn16 k v * sgn16 k v = 1 := by
  unfold sgn16; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro j _; cases v j <;> simp

private lemma gamma16_eq_ite (i : Fin 16) (u v : Bits8) :
    gamma16 i u v = if u = flip8 ⟨i.1 / 2, by omega⟩ v then ph16 i v else 0 := by
  let k : Fin 8 := ⟨i.1 / 2, by omega⟩
  have hiff : (∀ j : Fin 8, j ≠ k → u j = v j) ∧ u k = !v k ↔ u = flip8 k v := by
    constructor
    · rintro ⟨hall, hk⟩; funext j
      by_cases hj : j = k
      · subst hj; simpa [flip8] using hk
      · simp [flip8, hj, hall j hj]
    · intro heq; subst heq; exact ⟨fun j hj => by simp [flip8, hj], by simp [flip8]⟩
  by_cases hp : u = flip8 k v
  · rw [if_pos hp]; rcases hiff.mpr hp with ⟨hall, hk⟩
    simp only [gamma16, ph16, sgn16]; rw [if_pos hall]
    by_cases hm : i.1 % 2 = 0
    · rw [if_pos hm, if_pos hm, if_pos hk, mul_one]
    · rw [if_neg hm, if_neg hm, if_pos hk]
  · rw [if_neg hp]; simp only [gamma16]
    by_cases hall : ∀ j : Fin 8, j ≠ k → u j = v j
    · rw [if_pos hall]
      have hnk : ¬ (u k = !v k) := fun hk => hp (hiff.mp ⟨hall, hk⟩)
      by_cases hm : i.1 % 2 = 0
      · rw [if_pos hm, if_neg hnk]
      · rw [if_neg hm, if_neg hnk]
    · rw [if_neg hall]

private lemma gamma16_conjTranspose (i : Fin 16) :
    (gamma16 i).conjTranspose = gamma16 i := by
  ext u v
  rw [Matrix.conjTranspose_apply, gamma16_eq_ite, gamma16_eq_ite]
  have hcomm : v = flip8 ⟨i.1 / 2, by omega⟩ u ↔ u = flip8 ⟨i.1 / 2, by omega⟩ v := by
    constructor <;> intro h <;> rw [h, flip8_flip8]
  by_cases h : u = flip8 ⟨i.1 / 2, by omega⟩ v
  · rw [if_pos (hcomm.mpr h), if_pos h]
    have hsg : star (sgn16 ⟨i.1 / 2, by omega⟩ u) = sgn16 ⟨i.1 / 2, by omega⟩ v := by
      rw [h, sgn16_flip_eq]; unfold sgn16
      rw [star_prod]
      apply Finset.prod_congr rfl; intro j _; cases v j <;> simp
    have huk : u ⟨i.1 / 2, by omega⟩ = !v ⟨i.1 / 2, by omega⟩ := by rw [h]; simp [flip8]
    simp only [ph16, star_mul', hsg, huk]
    by_cases hm : i.1 % 2 = 0
    · simp [hm]
    · rw [if_neg hm, if_neg hm]; cases v ⟨i.1 / 2, by omega⟩ <;> simp [mul_comm]
  · rw [if_neg (fun h' => h (hcomm.mp h')), if_neg h, star_zero]

private lemma gamma16_mul_apply (i j : Fin 16) (u v : Bits8) :
    (gamma16 i * gamma16 j) u v =
      if u = flip8 ⟨i.1 / 2, by omega⟩ (flip8 ⟨j.1 / 2, by omega⟩ v) then
        ph16 i (flip8 ⟨j.1 / 2, by omega⟩ v) * ph16 j v
      else 0 := by
  rw [Matrix.mul_apply]
  have heq : ∀ w : Bits8, gamma16 i u w * gamma16 j w v =
      if w = flip8 ⟨j.1 / 2, by omega⟩ v then
        gamma16 i u (flip8 ⟨j.1 / 2, by omega⟩ v) * ph16 j v
      else 0 := by
    intro w; rw [gamma16_eq_ite j w v]; by_cases hw : w = flip8 ⟨j.1 / 2, by omega⟩ v
    · subst hw; simp
    · simp [hw]
  simp_rw [heq]; rw [Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte, gamma16_eq_ite i u]
  split_ifs <;> simp

private lemma gamma16_anticomm (i j : Fin 16) :
    gamma16 i * gamma16 j + gamma16 j * gamma16 i =
      (if i = j then (2 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) := by
  ext u v
  rw [Matrix.add_apply, gamma16_mul_apply, gamma16_mul_apply]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, flip8_flip8]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · rw [if_pos huv, if_pos huv]
      simp only [ph16]
      rw [sgn16_flip_eq]
      simp only [flip8, Function.update_self]
      have hsq := sgn16_sq ⟨i.1 / 2, by omega⟩ v
      by_cases hm : i.1 % 2 = 0
      · simp only [if_pos hm, mul_one]; linear_combination 2 * hsq
      · simp only [if_neg hm]
        set sv := sgn16 ⟨i.1 / 2, by omega⟩ v
        cases v ⟨i.1 / 2, by omega⟩ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
          (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
           linear_combination -2 * sv * sv * hI + 2 * hsq)
    · rw [if_neg huv, if_neg huv]; simp
  · rw [if_neg hij]
    simp only [Matrix.smul_apply, zero_smul, Matrix.zero_apply]
    rw [flip8_comm ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ v]
    by_cases huv : u = flip8 ⟨i.1 / 2, by omega⟩ (flip8 ⟨j.1 / 2, by omega⟩ v)
    · rw [if_pos huv, if_pos huv]
      by_cases hdiv : i.1 / 2 = j.1 / 2
      · have hke : (⟨i.1 / 2, by omega⟩ : Fin 8) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
        have hmn : i.1 % 2 ≠ j.1 % 2 := fun hm => hij (Fin.ext (by omega))
        simp only [ph16, hke]
        rw [sgn16_flip_eq]
        simp only [flip8, Function.update_self]
        have hmi : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
        have hmj : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
        rcases hmi with hmi | hmi <;> rcases hmj with hmj | hmj
        · exact absurd (hmi.trans hmj.symm) hmn
        · have hj0 : ¬ j.1 % 2 = 0 := by omega
          simp only [if_pos hmi, if_neg hj0]
          cases v ⟨j.1 / 2, by omega⟩ <;> simp <;> ring
        · have hi0 : ¬ i.1 % 2 = 0 := by omega
          simp only [if_neg hi0, if_pos hmj]
          cases v ⟨j.1 / 2, by omega⟩ <;> simp <;> ring
        · exact absurd (hmi.trans hmj.symm) hmn
      · rcases lt_or_gt_of_ne hdiv with hlt | hlt
        · have hne : (⟨i.1 / 2, by omega⟩ : Fin 8) ≠ ⟨j.1 / 2, by omega⟩ := fun h => by
            have : i.1 / 2 = j.1 / 2 := congrArg Fin.val h; omega
          simp only [ph16]
          rw [sgn16_flip_gt ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ hlt,
              sgn16_flip_lt ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ hlt]
          simp only [flip8, Function.update_of_ne hne, Function.update_of_ne hne.symm]; ring
        · have hne : (⟨j.1 / 2, by omega⟩ : Fin 8) ≠ ⟨i.1 / 2, by omega⟩ := fun h => by
            have : j.1 / 2 = i.1 / 2 := congrArg Fin.val h; omega
          simp only [ph16]
          rw [sgn16_flip_gt ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ hlt,
              sgn16_flip_lt ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ hlt]
          simp only [flip8, Function.update_of_ne hne, Function.update_of_ne hne.symm]; ring
    · rw [if_neg huv, if_neg huv]; simp

private lemma biv16_eq_half (i j : Fin 16) :
    biv16 i j = ((1 : ℂ) / 2) • (gamma16 i * gamma16 j - (if i = j then (1 : ℂ) else 0) • 1) := by
  unfold biv16
  have hji : gamma16 j * gamma16 i = (if i = j then (2 : ℂ) else 0) • 1 - gamma16 i * gamma16 j :=
    eq_sub_of_add_eq' (gamma16_anticomm i j)
  rw [hji]; by_cases h : i = j <;> simp [h] <;> module

private lemma biv16_skew (i j : Fin 16) : biv16 j i = -biv16 i j := by
  unfold biv16; rw [← smul_neg, neg_sub]

private lemma biv16_bracket (i j k l : Fin 16) :
    biv16 i j * biv16 k l - biv16 k l * biv16 i j =
      (if j = k then (1 : ℂ) else 0) • biv16 i l -
      (if j = l then (1 : ℂ) else 0) • biv16 i k -
      (if i = k then (1 : ℂ) else 0) • biv16 j l +
      (if i = l then (1 : ℂ) else 0) • biv16 j k := by
  have hγ : ∀ a b : Fin 16,
      gamma16 a * gamma16 b = (2 : ℂ) • biv16 a b + (if a = b then (1 : ℂ) else 0) • 1 := by
    intro a b; rw [biv16_eq_half, smul_smul]; norm_num
  have hcomm1 : ∀ a b c : Fin 16,
      (gamma16 a * gamma16 b) * gamma16 c - gamma16 c * (gamma16 a * gamma16 b) =
        (if b = c then (2 : ℂ) else 0) • gamma16 a - (if a = c then (2 : ℂ) else 0) • gamma16 b := by
    intro a b c
    have h1 : gamma16 b * gamma16 c = (if b = c then (2 : ℂ) else 0) • 1 - gamma16 c * gamma16 b :=
      eq_sub_of_add_eq (gamma16_anticomm b c)
    calc _ = gamma16 a * ((if b = c then (2 : ℂ) else 0) • 1 - gamma16 c * gamma16 b) -
              gamma16 c * gamma16 a * gamma16 b := by rw [← h1]; simp [Matrix.mul_assoc]
      _ = (if b = c then (2 : ℂ) else 0) • gamma16 a -
            (gamma16 a * gamma16 c + gamma16 c * gamma16 a) * gamma16 b := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_mul]
          abel
      _ = _ := by rw [gamma16_anticomm a c, Matrix.smul_mul, Matrix.one_mul]
  have hraw :
      (gamma16 i * gamma16 j) * (gamma16 k * gamma16 l) -
        (gamma16 k * gamma16 l) * (gamma16 i * gamma16 j) =
      (if j = k then (2 : ℂ) else 0) • (gamma16 i * gamma16 l) -
      (if i = k then (2 : ℂ) else 0) • (gamma16 j * gamma16 l) +
      (if j = l then (2 : ℂ) else 0) • (gamma16 k * gamma16 i) -
      (if i = l then (2 : ℂ) else 0) • (gamma16 k * gamma16 j) := by
    have h2 : gamma16 i * gamma16 j * (gamma16 k * gamma16 l) -
        gamma16 k * (gamma16 i * gamma16 j * gamma16 l) =
        (if j = k then (2 : ℂ) else 0) • (gamma16 i * gamma16 l) -
        (if i = k then (2 : ℂ) else 0) • (gamma16 j * gamma16 l) := by
      have h := congrArg (fun M => M * gamma16 l) (hcomm1 i j k)
      simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc] using h
    have h3 : gamma16 k * (gamma16 i * gamma16 j * gamma16 l) -
        gamma16 k * (gamma16 l * (gamma16 i * gamma16 j)) =
        (if j = l then (2 : ℂ) else 0) • (gamma16 k * gamma16 i) -
        (if i = l then (2 : ℂ) else 0) • (gamma16 k * gamma16 j) := by
      have h := congrArg (fun M => gamma16 k * M) (hcomm1 i j l)
      simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc] using h
    calc _ = (gamma16 i * gamma16 j * (gamma16 k * gamma16 l) -
                gamma16 k * (gamma16 i * gamma16 j * gamma16 l)) +
              (gamma16 k * (gamma16 i * gamma16 j * gamma16 l) -
                gamma16 k * (gamma16 l * (gamma16 i * gamma16 j))) := by
            simp only [Matrix.mul_assoc]; abel
      _ = _ := by rw [h2, h3]; abel
  have hlhs : biv16 i j * biv16 k l - biv16 k l * biv16 i j =
      ((1 : ℂ) / 4) • ((gamma16 i * gamma16 j) * (gamma16 k * gamma16 l) -
        (gamma16 k * gamma16 l) * (gamma16 i * gamma16 j)) := by
    rw [biv16_eq_half i j, biv16_eq_half k l]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    have h4 : ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = (1 : ℂ) / 4 := by norm_num
    rw [h4]; module
  rw [hlhs, hraw]; simp only [hγ, eq_comm (a := k) (b := i), eq_comm (a := k) (b := j)]
  rw [biv16_skew i k, biv16_skew j k]
  simp only [smul_add, smul_neg]
  have h1 :
      ((if j = k then (2 : ℂ) else 0) * (if i = l then (1 : ℂ) else 0) -
       (if i = k then (2 : ℂ) else 0) * (if j = l then (1 : ℂ) else 0) +
       (if j = l then (2 : ℂ) else 0) * (if i = k then (1 : ℂ) else 0) -
       (if i = l then (2 : ℂ) else 0) * (if j = k then (1 : ℂ) else 0)) = 0 := by
    have h21 : ∀ (P : Prop) [Decidable P], (if P then (2 : ℂ) else 0) = 2 * (if P then (1 : ℂ) else 0) :=
      fun _ _ => by split_ifs <;> norm_num
    simp_rw [h21]; ring
  have hsc :
      (if j = k then (2 : ℂ) else 0) • (if i = l then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) -
      (if i = k then (2 : ℂ) else 0) • (if j = l then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) +
      (if j = l then (2 : ℂ) else 0) • (if i = k then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) -
      (if i = l then (2 : ℂ) else 0) • (if j = k then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) = 0 := by
    simp only [smul_smul, ← sub_smul, ← add_smul, h1, zero_smul]
  calc _ = ((1 : ℂ) / 4) • (
        ((if j = k then (2 : ℂ) else 0) • (2 : ℂ) • biv16 i l -
         (if j = l then (2 : ℂ) else 0) • (2 : ℂ) • biv16 i k -
         (if i = k then (2 : ℂ) else 0) • (2 : ℂ) • biv16 j l +
         (if i = l then (2 : ℂ) else 0) • (2 : ℂ) • biv16 j k) +
        ((if j = k then (2 : ℂ) else 0) • (if i = l then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) -
         (if i = k then (2 : ℂ) else 0) • (if j = l then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) +
         (if j = l then (2 : ℂ) else 0) • (if i = k then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ) -
         (if i = l then (2 : ℂ) else 0) • (if j = k then (1 : ℂ) else 0) • (1 : Matrix Bits8 Bits8 ℂ))) := by
        congr 1; abel
    _ = _ := by
        rw [hsc, add_zero]
        have h21 : ∀ (P : Prop) [Decidable P], (if P then (2 : ℂ) else 0) = 2 * (if P then (1 : ℂ) else 0) :=
          fun _ _ => by split_ifs <;> norm_num
        simp_rw [h21, smul_add, smul_sub, smul_smul]
        norm_num

private lemma card_even_bits8 : Fintype.card {u : Bits8 // bitParity u = false} = 128 := by
  have hbij : Fintype.card {u : Bits8 // bitParity u = false} =
      Fintype.card {u : Bits8 // bitParity u = true} :=
    Fintype.card_congr
      { toFun := fun ⟨u, hu⟩ => ⟨flip8 0 u, by rw [bitParity_flip8, hu]; rfl⟩
        invFun := fun ⟨u, hu⟩ => ⟨flip8 0 u, by rw [bitParity_flip8, hu]; rfl⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (flip8_flip8 0 u)
        right_inv := fun ⟨u, _⟩ => Subtype.ext (flip8_flip8 0 u) }
  have hsum : Fintype.card {u : Bits8 // bitParity u = false} +
      Fintype.card {u : Bits8 // bitParity u = true} = 256 := by
    rw [← Fintype.card_sum]
    have e : ({u : Bits8 // bitParity u = false} ⊕ {u : Bits8 // bitParity u = true}) ≃ Bits8 :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun u => if h : bitParity u = false then Sum.inl ⟨u, h⟩
          else Sum.inr ⟨u, by cases hp : bitParity u <;> simp_all⟩
        left_inv := by rintro (⟨u, h⟩ | ⟨u, h⟩) <;> simp [h]
        right_inv := fun u => by by_cases h : bitParity u = false <;> simp [h] }
    rw [Fintype.card_congr e, Fintype.card_pi]; simp
  omega

private lemma finrank_spinPlus : Module.finrank ℂ spinPlus = 128 := by
  let e : spinPlus ≃ₗ[ℂ] ({u : Bits8 // bitParity u = false} → ℂ) :=
    { toFun := fun ψ u => ψ.1 u.1
      invFun := fun f => ⟨fun u => if h : bitParity u = false then f ⟨u, h⟩ else 0,
        fun u hu => by simp [hu]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨ψ, hψ⟩ => Subtype.ext <| funext fun u => by
        by_cases h : bitParity u = false
        · simp [h]
        · have ht : bitParity u = true := by cases hp : bitParity u <;> simp_all
          simp [h, hψ u ht]
      right_inv := fun f => funext fun ⟨u, hu⟩ => by simp [hu] }
  rw [e.finrank_eq, Module.finrank_pi, card_even_bits8]

end OMA.P_mo_385983

open OMA.P_mo_385983 OMA.S_mo_385983 in
theorem OMA.solution : type_of% @OMA.S_mo_385983.main := by
  intro i j k l ψ φ
  refine ⟨by norm_num, ?_, finrank_spinPlus, ?_, biv16_bracket i j k l, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ L _ _ ip hadj hsym u v w x
    have h1 : ip ⁅u, v⁆ ⁅w, x⁆ = -ip ⁅v, u⁆ ⁅w, x⁆ := by
      conv_lhs => rw [← lie_skew u v]
      rw [map_neg, LinearMap.neg_apply]
    have h2 : ip ⁅u, v⁆ ⁅w, x⁆ = ip ⁅w, x⁆ ⁅u, v⁆ := hsym _ _
    have hcy : ∀ a b c d : L, ip ⁅a, b⁆ ⁅c, d⁆ = ip ⁅⁅a, b⁆, c⁆ d := by
      intro a b c d
      have ha := hadj c ⁅a, b⁆ d
      have : ip ⁅a, b⁆ ⁅c, d⁆ = -ip ⁅c, ⁅a, b⁆⁆ d := eq_neg_of_add_eq_zero_right ha
      rw [this, show ⁅c, ⁅a, b⁆⁆ = -⁅⁅a, b⁆, c⁆ from by rw [lie_skew],
          map_neg, LinearMap.neg_apply, neg_neg]
    refine ⟨h1, h2, ?_⟩
    have hjac : ⁅⁅u, v⁆, w⁆ + ⁅⁅v, w⁆, u⁆ + ⁅⁅w, u⁆, v⁆ = 0 := by
      have hj := lie_jacobi u v w
      rw [show ⁅u, ⁅v, w⁆⁆ = -⁅⁅v, w⁆, u⁆ from by rw [lie_skew],
          show ⁅v, ⁅w, u⁆⁆ = -⁅⁅w, u⁆, v⁆ from by rw [lie_skew],
          show ⁅w, ⁅u, v⁆⁆ = -⁅⁅u, v⁆, w⁆ from by rw [lie_skew]] at hj
      exact neg_eq_zero.mp (by rw [← hj]; abel)
    have hsum2 := congrArg (fun z : L => ip z x) hjac
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hsum2
    rw [hcy u v w x, hcy v w u x, hcy w u v x]
    exact hsum2
  · intro hψ u hu
    have hmul_zero : ∀ a b : Fin 16, ((gamma16 a * gamma16 b).mulVec ψ) u = 0 := by
      intro a b
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero; intro v _
      rw [gamma16_mul_apply]
      by_cases huv : u = flip8 ⟨a.1 / 2, by omega⟩ (flip8 ⟨b.1 / 2, by omega⟩ v)
      · rw [if_pos huv]
        have hp : bitParity v = true := by
          have := congrArg bitParity huv
          rw [bitParity_flip8, bitParity_flip8, Bool.not_not, hu] at this
          exact this.symm
        rw [hψ v hp, mul_zero]
      · rw [if_neg huv, zero_mul]
    simp [biv16, Matrix.smul_mulVec, Matrix.sub_mulVec, hmul_zero]
  · simp only [biv16, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, gamma16_conjTranspose, star_div₀, star_one, star_ofNat,
      ← smul_neg, neg_sub]
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, sBracket,
      spinDot]
    rw [biv16_skew b a]
    simp only [Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
  · let u0 : Bits8 := fun _ => false
    let u1 : Bits8 := fun _ => true
    let s1 : Bits8 → ℂ := Pi.single u0 1
    let s2 : Bits8 → ℂ := Pi.single u1 1
    have hp0 : bitParity u0 = false := by decide
    have hp1 : bitParity u1 = false := by decide
    have hne : u0 ≠ u1 := fun h => by
      have := congrFun h 0; simp [u0, u1] at this
    refine ⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; have : u ≠ u0 := fun h => by rw [h, hp0] at hu; cases hu
      simp [s1, Pi.single_apply, this]
    · intro u hu; have : u ≠ u1 := fun h => by rw [h, hp1] at hu; cases hu
      simp [s2, Pi.single_apply, this]
    · simp [spinDot, s1, Pi.single_apply]
    · simp [spinDot, s2, Pi.single_apply]
    · apply Finset.sum_eq_zero; intro u _
      by_cases hu : u = u0
      · subst hu; simp [s1, s2, hne]
      · simp [s1, hu]
    · have hbr : sBracket s1 s2 = 0 := by
        ext a b
        have hnot : u0 ≠ flip8 ⟨a.1 / 2, by omega⟩ (flip8 ⟨b.1 / 2, by omega⟩ u1) := by
          intro hEq
          have hex : ∃ m : Fin 8, m ≠ ⟨a.1 / 2, by omega⟩ ∧ m ≠ ⟨b.1 / 2, by omega⟩ := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ : Finset (Fin 8)) ⊆ {⟨a.1 / 2, by omega⟩, ⟨b.1 / 2, by omega⟩} := by
              intro m _; simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h1 : m = ⟨a.1 / 2, by omega⟩
              · left; exact h1
              · right; exact hall m h1
            have hc := Finset.card_le_card hsub
            have h2 := Finset.card_le_two (a := (⟨a.1 / 2, by omega⟩ : Fin 8)) (b := ⟨b.1 / 2, by omega⟩)
            simp at hc; omega
          rcases hex with ⟨m, hm1, hm2⟩
          have hv := congrFun hEq m
          simp [u0, u1, flip8, hm1, hm2] at hv
        simp only [sBracket, spinDot, s1, s2, Pi.single_apply, Matrix.mulVec, dotProduct,
          Matrix.zero_apply, biv16, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
          gamma16_mul_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_eq_single u0]
        · rw [Finset.sum_eq_single u1]
          · simp [hnot, flip8_comm]
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ u1) h
        · intro u _ hu; simp [hu]
        · intro h; exact absurd (Finset.mem_univ u0) h
      rintro ⟨C, hC, hEq⟩
      have hdot1 : spinDot s1 s1 = 1 := by simp [spinDot, s1, Pi.single_apply]
      have hdot2 : spinDot s2 s2 = 1 := by simp [spinDot, s2, Pi.single_apply]
      have hdot12 : spinDot s1 s2 = 0 := by
        apply Finset.sum_eq_zero; intro u _
        by_cases hu : u = u0
        · subst hu; simp [s1, s2, hne]
        · simp [s1, hu]
      have hdot21 : spinDot s2 s1 = 0 := by
        apply Finset.sum_eq_zero; intro u _
        by_cases hu : u = u1
        · subst hu; simp [s1, s2, hne.symm]
        · simp [s2, hu]
      simp [eviiiR4, hbr, soInner, hdot1, hdot2, hdot12, hdot21] at hEq
      exact hC hEq.symm
  · intro n hn
    let R4 : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ :=
      fun u v w x =>
        (∑ a : Fin n, u a.succ * w a.succ) * (∑ b : Fin n, v b.succ * x b.succ) -
        (∑ a : Fin n, u a.succ * x a.succ) * (∑ b : Fin n, v b.succ * w b.succ)
    refine ⟨R4, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro u v w x hu hv hw hx
      simp only [R4, Fin.sum_univ_succ, hu, hv, hw, hx, mul_zero, zero_add]
    · rintro ⟨C, hC⟩
      have hpos : 0 < n + 1 := Nat.succ_pos n
      have h1lt : 1 < n + 1 := by omega
      have h2lt : 2 < n + 1 := by omega
      let e0 : Fin (n + 1) → ℝ := Pi.single ⟨0, hpos⟩ 1
      let e1 : Fin (n + 1) → ℝ := Pi.single ⟨1, h1lt⟩ 1
      let e2 : Fin (n + 1) → ℝ := Pi.single ⟨2, h2lt⟩ 1
      have h01 := hC e0 e1 e0 e1
      have h12 := hC e1 e2 e1 e2
      have hC0 : C = 0 := by
        have hl : R4 e0 e1 e0 e1 = 0 := by
          simp only [R4, e0, e1, Pi.single_apply, Fin.ext_iff, Fin.val_succ]
          have : ∀ a : Fin n, ¬ (a.1 + 1 = 0) := fun a => by omega
          simp [this]
        have hr : (∑ a : Fin (n + 1), e0 a * e0 a) * (∑ b : Fin (n + 1), e1 b * e1 b) -
            (∑ a : Fin (n + 1), e0 a * e1 a) * (∑ b : Fin (n + 1), e1 b * e0 b) = 1 := by
          have h00 : ∑ a : Fin (n + 1), e0 a * e0 a = 1 := by
            rw [Finset.sum_eq_single ⟨0, hpos⟩]
            · simp [e0]
            · intro b _ hb; simp only [e0, Pi.single_apply, if_neg hb, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h11 : ∑ a : Fin (n + 1), e1 a * e1 a = 1 := by
            rw [Finset.sum_eq_single ⟨1, h1lt⟩]
            · simp [e1]
            · intro b _ hb; simp only [e1, Pi.single_apply, if_neg hb, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h01' : ∑ a : Fin (n + 1), e0 a * e1 a = 0 := by
            apply Finset.sum_eq_zero; intro b _
            by_cases hb : b = ⟨0, hpos⟩
            · subst hb; simp only [e0, e1, Pi.single_apply, ite_true, one_mul]
              have : (⟨0, hpos⟩ : Fin (n + 1)) ≠ ⟨1, h1lt⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [if_neg this]
            · simp only [e0, Pi.single_apply, if_neg hb, zero_mul]
          have h10' : ∑ a : Fin (n + 1), e1 a * e0 a = 0 := by
            apply Finset.sum_eq_zero; intro b _
            by_cases hb : b = ⟨1, h1lt⟩
            · subst hb; simp only [e0, e1, Pi.single_apply, ite_true, one_mul]
              have : (⟨1, h1lt⟩ : Fin (n + 1)) ≠ ⟨0, hpos⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [if_neg this]
            · simp only [e1, Pi.single_apply, if_neg hb, zero_mul]
          rw [h00, h11, h01', h10']; norm_num
        rw [hl, hr, mul_one] at h01; exact h01.symm
      rw [hC0, zero_mul] at h12
      have hl2 : R4 e1 e2 e1 e2 = 1 := by
        have hs1 : ∑ a : Fin n, e1 a.succ * e1 a.succ = 1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [e1, show (⟨0, by omega⟩ : Fin n).succ = ⟨1, h1lt⟩ from rfl,
              Pi.single_eq_same, mul_one]
          · intro b _ hb
            have hne : b.succ ≠ ⟨1, h1lt⟩ := fun h => hb (Fin.ext (by
              have hv : b.1 + 1 = 1 := congrArg Fin.val h; exact show b.1 = 0 by omega))
            simp only [e1, Pi.single_apply, if_neg hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ a : Fin n, e2 a.succ * e2 a.succ = 1 := by
          rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · simp only [e2, show (⟨1, by omega⟩ : Fin n).succ = ⟨2, h2lt⟩ from rfl,
              Pi.single_eq_same, mul_one]
          · intro b _ hb
            have hne : b.succ ≠ ⟨2, h2lt⟩ := fun h => hb (Fin.ext (by
              have hv : b.1 + 1 = 2 := congrArg Fin.val h; exact show b.1 = 1 by omega))
            simp only [e2, Pi.single_apply, if_neg hne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs12 : ∑ a : Fin n, e1 a.succ * e2 a.succ = 0 := by
          apply Finset.sum_eq_zero; intro b _
          by_cases hb : b.1 + 1 = 1
          · have h2 : b.1 + 1 ≠ 2 := by omega
            simp only [e2, Pi.single_apply, show b.succ ≠ ⟨2, h2lt⟩ from fun h =>
              h2 (by simpa [Fin.ext_iff] using h), ite_false, mul_zero]
          · simp only [e1, Pi.single_apply, show b.succ ≠ ⟨1, h1lt⟩ from fun h =>
              hb (by simpa [Fin.ext_iff] using h), ite_false, zero_mul]
        have hs21 : ∑ a : Fin n, e2 a.succ * e1 a.succ = 0 := by
          apply Finset.sum_eq_zero; intro b _
          by_cases hb : b.1 + 1 = 2
          · have h1 : b.1 + 1 ≠ 1 := by omega
            simp only [e1, Pi.single_apply, show b.succ ≠ ⟨1, h1lt⟩ from fun h =>
              h1 (by simpa [Fin.ext_iff] using h), ite_false, mul_zero]
          · simp only [e2, Pi.single_apply, show b.succ ≠ ⟨2, h2lt⟩ from fun h =>
              hb (by simpa [Fin.ext_iff] using h), ite_false, zero_mul]
        simp [R4, hs1, hs2, hs12, hs21]
      linarith
  · intro g; cases g <;> simp [sphereDim, groupRank] <;> omega
