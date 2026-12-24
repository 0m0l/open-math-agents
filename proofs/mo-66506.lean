import OMAStatements.S_mo_66506
import Mathlib

namespace OMA.P_mo_66506

open OMA.S_mo_66506

private def flipBit {n : ℕ} (k : Fin n) (v : Bits n) : Bits n :=
  Function.update v k (!v k)

private lemma flipBit_flipBit {n : ℕ} (k : Fin n) (v : Bits n) :
    flipBit k (flipBit k v) = v := by
  funext j
  by_cases h : j = k
  · subst h; simp [flipBit]
  · simp [flipBit, h]

private lemma flipBit_comm {n : ℕ} (k1 k2 : Fin n) (v : Bits n) :
    flipBit k1 (flipBit k2 v) = flipBit k2 (flipBit k1 v) := by
  funext j
  by_cases h1 : j = k1
  · subst h1
    by_cases h2 : j = k2
    · subst h2; rfl
    · simp [flipBit, h2]
  · by_cases h2 : j = k2
    · subst h2; simp [flipBit, h1]
    · simp [flipBit, h1, h2]

private lemma eq_flipBit_comm {n : ℕ} (k : Fin n) (u v : Bits n) :
    u = flipBit k v ↔ v = flipBit k u := by
  constructor <;> intro h <;> rw [h, flipBit_flipBit]

private noncomputable def jwSgn (n : ℕ) (k : Fin n) (v : Bits n) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1), (if v j then (-1 : ℂ) else 1)

private noncomputable def jwPhase (n : ℕ) (i : Fin (2 * n)) (v : Bits n) : ℂ :=
  jwSgn n ⟨i.1 / 2, by omega⟩ v *
    (if i.1 % 2 = 0 then 1 else if v ⟨i.1 / 2, by omega⟩ then -Complex.I else Complex.I)

private lemma jwSgn_flip_eq {n : ℕ} (k : Fin n) (v : Bits n) :
    jwSgn n k (flipBit k v) = jwSgn n k v := by
  apply Finset.prod_congr rfl
  intro j hj
  have hlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
  have hne : j ≠ k := fun h => by subst h; omega
  simp [flipBit, hne]

private lemma jwSgn_flip_lt {n : ℕ} (k1 k2 : Fin n) (h : k1.1 < k2.1) (v : Bits n) :
    jwSgn n k2 (flipBit k1 v) = -jwSgn n k2 v := by
  unfold jwSgn
  have hmem : k1 ∈ Finset.univ.filter (fun j : Fin n => j.1 < k2.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest :
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n => j.1 < k2.1)).erase k1,
        (if flipBit k1 v j then (-1 : ℂ) else 1) =
      ∏ j ∈ (Finset.univ.filter (fun j : Fin n => j.1 < k2.1)).erase k1,
        (if v j then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [flipBit, (Finset.mem_erase.mp hj).1]
  rw [hrest]
  simp only [flipBit, Function.update_self]
  cases v k1 <;> simp

private lemma jwSgn_flip_gt {n : ℕ} (k1 k2 : Fin n) (h : k2.1 < k1.1) (v : Bits n) :
    jwSgn n k2 (flipBit k1 v) = jwSgn n k2 v := by
  apply Finset.prod_congr rfl
  intro j hj
  have hlt : j.1 < k2.1 := (Finset.mem_filter.mp hj).2
  have hne : j ≠ k1 := fun heq => by subst heq; omega
  simp [flipBit, hne]

private lemma jwSgn_sq {n : ℕ} (k : Fin n) (v : Bits n) :
    jwSgn n k v * jwSgn n k v = 1 := by
  unfold jwSgn
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  cases v j <;> simp

private lemma gammaMat_eq_ite {n : ℕ} (i : Fin (2 * n)) (u v : Bits n) :
    gammaMat n i u v = if u = flipBit ⟨i.1 / 2, by omega⟩ v then jwPhase n i v else 0 := by
  let k : Fin n := ⟨i.1 / 2, by omega⟩
  have hiff : (∀ j : Fin n, j ≠ k → u j = v j) ∧ u k = !v k ↔ u = flipBit k v := by
    constructor
    · rintro ⟨hall, hk⟩; funext j
      by_cases hj : j = k
      · subst hj; simpa [flipBit] using hk
      · simp [flipBit, hj, hall j hj]
    · intro heq; subst heq
      exact ⟨fun j hj => by simp [flipBit, hj], by simp [flipBit]⟩
  by_cases hp : u = flipBit k v
  · rw [if_pos hp]
    rcases hiff.mpr hp with ⟨hall, hk⟩
    simp only [gammaMat, jwPhase, jwSgn]
    rw [if_pos hall]
    by_cases hmod : i.1 % 2 = 0
    · rw [if_pos hmod, if_pos hk, if_pos hmod, mul_one]
    · rw [if_neg hmod, if_pos hk, if_neg hmod]
  · rw [if_neg hp]
    simp only [gammaMat]
    by_cases hall : ∀ j : Fin n, j ≠ k → u j = v j
    · rw [if_pos hall]
      have hnk : ¬ (u k = !v k) := fun hk => hp (hiff.mp ⟨hall, hk⟩)
      by_cases hmod : i.1 % 2 = 0
      · rw [if_pos hmod, if_neg hnk]
      · rw [if_neg hmod, if_neg hnk]
    · rw [if_neg hall]

private lemma gammaMat_conjTranspose {n : ℕ} (i : Fin (2 * n)) :
    (gammaMat n i).conjTranspose = gammaMat n i := by
  ext u v
  rw [Matrix.conjTranspose_apply, gammaMat_eq_ite, gammaMat_eq_ite]
  by_cases h : u = flipBit ⟨i.1 / 2, by omega⟩ v
  · rw [if_pos h, if_pos ((eq_flipBit_comm _ u v).mp h)]
    have hsg : star (jwSgn n ⟨i.1 / 2, by omega⟩ u) = jwSgn n ⟨i.1 / 2, by omega⟩ v := by
      have : jwSgn n ⟨i.1 / 2, by omega⟩ u = jwSgn n ⟨i.1 / 2, by omega⟩ v := by
        rw [h, jwSgn_flip_eq]
      rw [this]
      unfold jwSgn
      rw [star_prod]
      apply Finset.prod_congr rfl
      intro j _
      cases v j <;> simp
    have hu_k : u ⟨i.1 / 2, by omega⟩ = !v ⟨i.1 / 2, by omega⟩ := by rw [h]; simp [flipBit]
    simp only [jwPhase, star_mul', hsg, hu_k]
    by_cases hm : i.1 % 2 = 0
    · simp [hm]
    · rw [if_neg hm, if_neg hm]; cases v ⟨i.1 / 2, by omega⟩ <;> simp [mul_comm]
  · rw [if_neg h, if_neg (fun h' => h ((eq_flipBit_comm _ u v).mpr h')), star_zero]

private lemma gammaMat_mul_apply {n : ℕ} (i j : Fin (2 * n)) (u v : Bits n) :
    (gammaMat n i * gammaMat n j) u v =
      if u = flipBit ⟨i.1 / 2, by omega⟩ (flipBit ⟨j.1 / 2, by omega⟩ v) then
        jwPhase n i (flipBit ⟨j.1 / 2, by omega⟩ v) * jwPhase n j v
      else 0 := by
  rw [Matrix.mul_apply]
  have heq : ∀ w : Bits n,
      gammaMat n i u w * gammaMat n j w v =
        if w = flipBit ⟨j.1 / 2, by omega⟩ v then
          gammaMat n i u (flipBit ⟨j.1 / 2, by omega⟩ v) * jwPhase n j v
        else 0 := by
    intro w
    rw [gammaMat_eq_ite j w v]
    by_cases hw : w = flipBit ⟨j.1 / 2, by omega⟩ v
    · subst hw; simp
    · simp [hw]
  simp_rw [heq]
  rw [Finset.sum_ite_eq' Finset.univ (flipBit ⟨j.1 / 2, by omega⟩ v)]
  simp only [Finset.mem_univ, ↓reduceIte, gammaMat_eq_ite i u]
  split_ifs <;> simp

private lemma gammaMat_anticomm {n : ℕ} (i j : Fin (2 * n)) :
    gammaMat n i * gammaMat n j + gammaMat n j * gammaMat n i =
      (if i = j then (2 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) := by
  ext u v
  rw [Matrix.add_apply, gammaMat_mul_apply, gammaMat_mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, flipBit_flipBit]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · rw [if_pos huv, if_pos huv]
      simp only [jwPhase]
      rw [jwSgn_flip_eq]
      simp only [flipBit, Function.update_self]
      have hsq : jwSgn n ⟨i.1 / 2, by omega⟩ v * jwSgn n ⟨i.1 / 2, by omega⟩ v = 1 := jwSgn_sq _ _
      by_cases hm : i.1 % 2 = 0
      · simp only [if_pos hm, mul_one, hsq]; norm_num
      · simp only [if_neg hm]
        set sv := jwSgn n ⟨i.1 / 2, by omega⟩ v
        cases v ⟨i.1 / 2, by omega⟩ <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
          (have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
           linear_combination -2 * sv * sv * hI + 2 * hsq)
    · rw [if_neg huv, if_neg huv]; simp
  · rw [if_neg hij]
    simp only [Matrix.smul_apply, zero_smul, Pi.zero_apply, Matrix.zero_apply]
    rw [flipBit_comm ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ v]
    by_cases huv : u = flipBit ⟨i.1 / 2, by omega⟩ (flipBit ⟨j.1 / 2, by omega⟩ v)
    · rw [if_pos huv, if_pos huv]
      by_cases hdiv : i.1 / 2 = j.1 / 2
      · have hk_eq : (⟨i.1 / 2, by omega⟩ : Fin n) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
        have hmod_ne : i.1 % 2 ≠ j.1 % 2 := fun hm => hij (Fin.ext (by omega))
        simp only [jwPhase, hk_eq]
        rw [jwSgn_flip_eq]
        simp only [flipBit, Function.update_self]
        have hmi : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
        have hmj : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
        rcases hmi with hmi | hmi <;> rcases hmj with hmj | hmj
        · exact absurd (hmi.trans hmj.symm) hmod_ne
        · have hj0 : ¬ j.1 % 2 = 0 := by omega
          simp only [if_pos hmi, if_neg hj0]
          cases v ⟨j.1 / 2, by omega⟩ <;> simp <;> ring
        · have hi0 : ¬ i.1 % 2 = 0 := by omega
          simp only [if_neg hi0, if_pos hmj]
          cases v ⟨j.1 / 2, by omega⟩ <;> simp <;> ring
        · exact absurd (hmi.trans hmj.symm) hmod_ne
      · have hlt_or : i.1 / 2 < j.1 / 2 ∨ j.1 / 2 < i.1 / 2 := lt_or_gt_of_ne hdiv
        rcases hlt_or with hlt | hlt
        · have hne : (⟨i.1 / 2, by omega⟩ : Fin n) ≠ ⟨j.1 / 2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [jwPhase]
          rw [jwSgn_flip_gt ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ hlt,
              jwSgn_flip_lt ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ hlt]
          simp only [flipBit, Function.update_of_ne hne, Function.update_of_ne hne.symm]
          ring
        · have hne : (⟨j.1 / 2, by omega⟩ : Fin n) ≠ ⟨i.1 / 2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [jwPhase]
          rw [jwSgn_flip_gt ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ hlt,
              jwSgn_flip_lt ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ hlt]
          simp only [flipBit, Function.update_of_ne hne, Function.update_of_ne hne.symm]
          ring
    · rw [if_neg huv, if_neg huv]; simp

private lemma gammaMat_sq {n : ℕ} (i : Fin (2 * n)) :
    gammaMat n i * gammaMat n i = 1 := by
  have h := gammaMat_anticomm i i
  rw [if_pos rfl] at h
  have h2 : (2 : ℂ) • (gammaMat n i * gammaMat n i) = (2 : ℂ) • 1 := by
    rwa [two_smul]
  exact smul_right_injective (Matrix (Bits n) (Bits n) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2

private lemma gammaMat_mul_neg {n : ℕ} {i j : Fin (2 * n)} (h : i ≠ j) :
    gammaMat n i * gammaMat n j = -(gammaMat n j * gammaMat n i) := by
  have ha := gammaMat_anticomm i j
  rw [if_neg h, zero_smul] at ha
  exact eq_neg_of_add_eq_zero_left ha

private lemma gammaMat_mul_foldr_sign {n : ℕ} (i : Fin (2 * n)) :
    ∀ (l : List (Fin (2 * n))), i ∉ l →
      gammaMat n i * l.foldr (fun j acc => gammaMat n j * acc) 1 =
        ((-1 : ℂ) ^ l.length) • (l.foldr (fun j acc => gammaMat n j * acc) 1 * gammaMat n i)
  | [], _ => by simp
  | j :: rest, hni => by
    have hij : i ≠ j := fun h => hni (by simp [h])
    have hnr : i ∉ rest := fun h => hni (by simp [h])
    have ih := gammaMat_mul_foldr_sign i rest hnr
    simp only [List.foldr_cons, List.length_cons]
    calc gammaMat n i * (gammaMat n j * rest.foldr (fun k acc => gammaMat n k * acc) 1)
        = (gammaMat n i * gammaMat n j) * rest.foldr (fun k acc => gammaMat n k * acc) 1 := by
          rw [Matrix.mul_assoc]
      _ = -(gammaMat n j * gammaMat n i) * rest.foldr (fun k acc => gammaMat n k * acc) 1 := by
          rw [gammaMat_mul_neg hij]
      _ = -(gammaMat n j * (gammaMat n i * rest.foldr (fun k acc => gammaMat n k * acc) 1)) := by
          simp [Matrix.mul_assoc]
      _ = -(gammaMat n j * (((-1 : ℂ) ^ rest.length) •
            (rest.foldr (fun k acc => gammaMat n k * acc) 1 * gammaMat n i))) := by
          rw [ih]
      _ = ((-1 : ℂ) ^ (rest.length + 1)) •
            (gammaMat n j * rest.foldr (fun k acc => gammaMat n k * acc) 1 * gammaMat n i) := by
          rw [Matrix.mul_smul, pow_succ, mul_neg_one]; simp [Matrix.mul_assoc]

private lemma gammaProd_self_conj_mul {n : ℕ} (S : Finset (Fin (2 * n))) :
    (gammaProd n S).conjTranspose * gammaProd n S = 1 := by
  have hlist : ∀ l : List (Fin (2 * n)),
      (l.foldr (fun i acc => gammaMat n i * acc) 1).conjTranspose *
        l.foldr (fun i acc => gammaMat n i * acc) 1 = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      simp only [List.foldr_cons, Matrix.conjTranspose_mul, gammaMat_conjTranspose]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gammaMat n i) (gammaMat n i),
          gammaMat_sq, Matrix.one_mul, ih]
  exact hlist (S.sort (· ≤ ·))

private lemma trace_gammaProd_ne_empty {n : ℕ} {U : Finset (Fin (2 * n))} (hU : U.Nonempty) :
    Matrix.trace (gammaProd n U) = 0 := by
  have hsort_nd : (U.sort (· ≤ ·)).Nodup := Finset.sort_nodup U (· ≤ ·)
  have hsort_mem : ∀ x, x ∈ U.sort (· ≤ ·) ↔ x ∈ U := fun x => Finset.mem_sort (· ≤ ·)
  have hlen : (U.sort (· ≤ ·)).length = U.card := Finset.length_sort (· ≤ ·)
  have hex_anti : ∃ r : Fin (2 * n),
      gammaMat n r * gammaProd n U * gammaMat n r = -gammaProd n U := by
    by_cases hodd : U.card % 2 = 1
    · have hne_univ : U ≠ Finset.univ := fun hu => by
        rw [hu, Finset.card_univ, Fintype.card_fin] at hodd; omega
      obtain ⟨r, hr⟩ : ∃ r : Fin (2 * n), r ∉ U := by
        by_contra hall; push_neg at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      refine ⟨r, ?_⟩
      have hnr : r ∉ U.sort (· ≤ ·) := fun h => hr ((hsort_mem r).mp h)
      have h := gammaMat_mul_foldr_sign r (U.sort (· ≤ ·)) hnr
      have hpow : (-1 : ℂ) ^ (U.sort (· ≤ ·)).length = -1 := by
        rw [hlen, Nat.odd_iff.mpr hodd |>.neg_one_pow]
      rw [hpow, neg_one_smul] at h
      unfold gammaProd
      rw [h, neg_mul, Matrix.mul_assoc, gammaMat_sq, Matrix.mul_one]
    · obtain ⟨r, hr⟩ := hU
      refine ⟨r, ?_⟩
      have hmem_l : r ∈ U.sort (· ≤ ·) := (hsort_mem r).mpr hr
      have hmove : ∀ l : List (Fin (2 * n)), l.Nodup → r ∈ l →
          gammaMat n r * l.foldr (fun j acc => gammaMat n j * acc) 1 =
            ((-1 : ℂ) ^ (l.length - 1)) •
              (l.foldr (fun j acc => gammaMat n j * acc) 1 * gammaMat n r) := by
        intro l hnd hm
        induction l with
        | nil => cases hm
        | cons j rest ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.foldr_cons, List.length_cons, Nat.add_sub_cancel]
          by_cases hj : r = j
          · subst hj
            have h1 := gammaMat_mul_foldr_sign r rest hnd.1
            have h2 : gammaMat n r * rest.foldr (fun k acc => gammaMat n k * acc) 1 * gammaMat n r =
                ((-1 : ℂ) ^ rest.length) • rest.foldr (fun k acc => gammaMat n k * acc) 1 := by
              rw [h1, Matrix.smul_mul, Matrix.mul_assoc, gammaMat_sq, Matrix.mul_one]
            calc gammaMat n r * (gammaMat n r * rest.foldr (fun k acc => gammaMat n k * acc) 1)
                = rest.foldr (fun k acc => gammaMat n k * acc) 1 := by
                  rw [← Matrix.mul_assoc, gammaMat_sq, Matrix.one_mul]
              _ = ((-1 : ℂ) ^ rest.length) • (((-1 : ℂ) ^ rest.length) •
                    rest.foldr (fun k acc => gammaMat n k * acc) 1) := by
                  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
              _ = ((-1 : ℂ) ^ rest.length) •
                    (gammaMat n r * rest.foldr (fun k acc => gammaMat n k * acc) 1 * gammaMat n r) := by
                  rw [← h2]
          · have hmr : r ∈ rest := (List.mem_cons.mp hm).resolve_left hj
            have ih' := ih hnd.2 hmr
            have hlen_pos : 1 ≤ rest.length := List.length_pos_of_mem hmr
            calc gammaMat n r * (gammaMat n j * rest.foldr (fun k acc => gammaMat n k * acc) 1)
                = -(gammaMat n j * (gammaMat n r * rest.foldr (fun k acc => gammaMat n k * acc) 1)) := by
                  rw [← Matrix.mul_assoc, gammaMat_mul_neg hj, neg_mul, Matrix.mul_assoc]
              _ = -(gammaMat n j * (((-1 : ℂ) ^ (rest.length - 1)) •
                    (rest.foldr (fun k acc => gammaMat n k * acc) 1 * gammaMat n r))) := by
                  rw [ih']
              _ = ((-1 : ℂ) ^ rest.length) •
                    (gammaMat n j * rest.foldr (fun k acc => gammaMat n k * acc) 1 * gammaMat n r) := by
                  rw [Matrix.mul_smul, ← Matrix.mul_assoc,
                      show rest.length = (rest.length - 1) + 1 by omega, pow_succ, mul_neg_one]
                  simp [Matrix.mul_assoc]
      have h := hmove (U.sort (· ≤ ·)) hsort_nd hmem_l
      have hpos : 0 < U.card := Finset.card_pos.mpr ⟨r, hr⟩
      have hev : (U.card - 1) % 2 = 1 := by omega
      have hpow : (-1 : ℂ) ^ ((U.sort (· ≤ ·)).length - 1) = -1 := by
        rw [hlen, (Nat.odd_iff.mpr hev).neg_one_pow]
      rw [hpow, neg_one_smul] at h
      unfold gammaProd
      rw [h, neg_mul, Matrix.mul_assoc, gammaMat_sq, Matrix.mul_one]
  obtain ⟨r, hr⟩ := hex_anti
  have ht := congrArg Matrix.trace hr
  rw [Matrix.trace_neg, Matrix.trace_mul_cycle, gammaMat_sq, Matrix.one_mul] at ht
  have h2 : (2 : ℂ) * Matrix.trace (gammaProd n U) = 0 := by linear_combination ht
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private def insertOrd {m : ℕ} (a : Fin m) : List (Fin m) → List (Fin m)
  | [] => [a]
  | j :: rest =>
    if a < j then a :: j :: rest
    else if a = j then rest
    else j :: insertOrd a rest

private lemma insertOrd_pairwise {m : ℕ} (a : Fin m) (l : List (Fin m))
    (hs : l.Pairwise (· < ·)) : (insertOrd a l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertOrd]
  | cons j rest ih =>
    rw [List.pairwise_cons] at hs
    unfold insertOrd
    by_cases hlt : a < j
    · rw [if_pos hlt]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hlt
      · exact lt_trans hlt (hs.1 x hxr)
    · rw [if_neg hlt]
      by_cases heq : a = j
      · rw [if_pos heq]; exact hs.2
      · rw [if_neg heq]
        have hgt : j < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        refine List.pairwise_cons.mpr ⟨?_, ih hs.2⟩
        intro x hx
        have hmem_core : ∀ (r : List (Fin m)), (∀ y ∈ r, j < y) → ∀ z ∈ insertOrd a r, j < z := by
          intro r hr z hz
          induction r with
          | nil => simp [insertOrd] at hz; subst hz; exact hgt
          | cons k r2 ihr =>
            unfold insertOrd at hz
            by_cases hak : a < k
            · rw [if_pos hak] at hz
              rcases List.mem_cons.mp hz with hza | hzkr
              · rw [hza]; exact hgt
              · rcases List.mem_cons.mp hzkr with hzk | hzr
                · rw [hzk]; exact hr k List.mem_cons_self
                · exact hr z (List.mem_cons_of_mem k hzr)
            · rw [if_neg hak] at hz
              by_cases haek : a = k
              · rw [if_pos haek] at hz
                exact hr z (List.mem_cons_of_mem k hz)
              · rw [if_neg haek] at hz
                rcases List.mem_cons.mp hz with hzk | hzr
                · rw [hzk]; exact hr k List.mem_cons_self
                · exact ihr (fun y hy => hr y (List.mem_cons_of_mem k hy)) hzr
        exact hmem_core rest hs.1 x hx

private lemma mem_insertOrd_pairwise {m : ℕ} (a x : Fin m) (l : List (Fin m))
    (hs : l.Pairwise (· < ·)) : x ∈ insertOrd a l ↔ (x = a ∧ x ∉ l) ∨ (x ≠ a ∧ x ∈ l) := by
  induction l with
  | nil => simp [insertOrd]
  | cons j rest ih =>
    rw [List.pairwise_cons] at hs
    unfold insertOrd
    by_cases hlt : a < j
    · rw [if_pos hlt]
      have hna : a ∉ j :: rest := fun hm => by
        rcases List.mem_cons.mp hm with rfl | hmr
        · exact lt_irrefl a hlt
        · exact lt_asymm hlt (hs.1 a hmr)
      simp only [List.mem_cons]
      by_cases hxa : x = a
      · subst hxa
        simp [show x ≠ j from fun h => hna (h ▸ List.mem_cons_self),
              show x ∉ rest from fun hm => hna (List.mem_cons_of_mem j hm)]
      · simp [hxa]
    · rw [if_neg hlt]
      by_cases heq : a = j
      · subst heq; rw [if_pos rfl]
        have hnr : a ∉ rest := fun hm => lt_irrefl a (hs.1 a hm)
        simp only [List.mem_cons]
        by_cases hxa : x = a
        · subst hxa; simp [hnr]
        · simp [hxa]
      · rw [if_neg heq]
        have hgt : j < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have ih' := ih hs.2
        simp only [List.mem_cons, ih']
        by_cases hxj : x = j
        · subst hxj; simp [ne_of_lt hgt]
        · simp [hxj]

private lemma list_eq_of_perm_pairwise {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: r1, b :: r2, hp, h1, h2 => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha : a ∈ b :: r2 := hp.subset List.mem_cons_self
      have hb : b ∈ a :: r1 := hp.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | har
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hbr
        · rfl
        · exact le_antisymm (h1.1 b hbr) (h2.1 a har)
    subst hab
    exact congrArg (a :: ·) (list_eq_of_perm_pairwise hp.cons_inv h1.2 h2.2)

private lemma insertOrd_eq_sort_symmDiff {m : ℕ} (a : Fin m) (S : Finset (Fin m)) :
    insertOrd a (S.sort (· ≤ ·)) = (symmDiff ({a} : Finset (Fin m)) S).sort (· ≤ ·) := by
  have hs_le : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  have hs : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hs_le ⊢
    intro i j hi hj hij
    have hle := hs_le i j hi hj hij
    have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := by
      intro h
      have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
      exact (Nat.ne_of_lt hij) (congrArg Fin.val hfin)
    exact lt_of_le_of_ne hle hne
  have hp1 := insertOrd_pairwise a (S.sort (· ≤ ·)) hs
  have hp2_le := Finset.pairwise_sort (symmDiff ({a} : Finset (Fin m)) S) (· ≤ ·)
  have hnd2 := Finset.sort_nodup (symmDiff ({a} : Finset (Fin m)) S) (· ≤ ·)
  have hmem : ∀ x : Fin m, x ∈ insertOrd a (S.sort (· ≤ ·)) ↔
      x ∈ (symmDiff ({a} : Finset (Fin m)) S).sort (· ≤ ·) := by
    intro x
    rw [mem_insertOrd_pairwise a x _ hs, Finset.mem_sort, Finset.mem_sort,
        Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hxa : x = a <;> by_cases hxS : x ∈ S <;> simp [hxa, hxS]
  exact list_eq_of_perm_pairwise
    ((List.perm_ext_iff_of_nodup (hp1.imp ne_of_lt) hnd2).mpr hmem)
    (hp1.imp le_of_lt) hp2_le

private lemma gammaMat_mul_listProd {n : ℕ} (a : Fin (2 * n)) (l : List (Fin (2 * n))) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      gammaMat n a * l.foldr (fun j acc => gammaMat n j * acc) 1 =
        c • (insertOrd a l).foldr (fun j acc => gammaMat n j * acc) 1 := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, by simp [insertOrd]⟩
  | cons j rest ih =>
    unfold insertOrd
    by_cases hlt : a < j
    · rw [if_pos hlt]; exact ⟨1, Or.inl rfl, by simp⟩
    · rw [if_neg hlt]
      by_cases heq : a = j
      · subst heq; rw [if_pos rfl]
        refine ⟨1, Or.inl rfl, ?_⟩
        simp only [List.foldr_cons, one_smul]
        rw [← Matrix.mul_assoc, gammaMat_sq, Matrix.one_mul]
      · rw [if_neg heq]
        obtain ⟨c, hc, hrec⟩ := ih
        refine ⟨-c, by rcases hc with rfl | rfl <;> simp, ?_⟩
        simp only [List.foldr_cons]
        rw [← Matrix.mul_assoc, gammaMat_mul_neg heq, neg_mul, Matrix.mul_assoc, hrec,
            Matrix.mul_smul, neg_smul]

private lemma gammaMat_mul_gammaProd {n : ℕ} (i : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      gammaMat n i * gammaProd n S = c • gammaProd n (symmDiff {i} S) := by
  obtain ⟨c, hc, h⟩ := gammaMat_mul_listProd i (S.sort (· ≤ ·))
  rw [insertOrd_eq_sort_symmDiff] at h
  exact ⟨c, hc, h⟩

private lemma gammaProd_conj_mul_eq {n : ℕ} (S T : Finset (Fin (2 * n))) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      (gammaProd n S).conjTranspose * gammaProd n T = c • gammaProd n (symmDiff S T) := by
  have hlist : ∀ (l : List (Fin (2 * n))) (T : Finset (Fin (2 * n))),
      ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
        (l.foldr (fun i acc => gammaMat n i * acc) 1).conjTranspose * gammaProd n T =
          c • gammaProd n (l.foldr (fun i acc => symmDiff {i} acc) T) := by
    have hfold_sd : ∀ (l : List (Fin (2 * n))) (a : Fin (2 * n)) (T : Finset (Fin (2 * n))),
        l.foldr (fun i acc => symmDiff {i} acc) (symmDiff {a} T) =
          symmDiff {a} (l.foldr (fun i acc => symmDiff {i} acc) T) := by
      intro l a T
      induction l with
      | nil => rfl
      | cons j r ihr =>
        simp only [List.foldr_cons, ihr]
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases hx1 : x = j <;> by_cases hx2 : x = a <;>
          by_cases hx3 : x ∈ r.foldr (fun i acc => symmDiff {i} acc) T <;>
          simp_all [Finset.mem_symmDiff, Finset.mem_singleton]
    intro l
    induction l with
    | nil => intro T; exact ⟨1, Or.inl rfl, by simp [gammaProd]⟩
    | cons i rest ih =>
      intro T
      obtain ⟨c1, hc1, h1⟩ := gammaMat_mul_gammaProd i T
      obtain ⟨c2, hc2, h2⟩ := ih (symmDiff {i} T)
      refine ⟨c1 * c2, by rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> simp, ?_⟩
      simp only [List.foldr_cons, Matrix.conjTranspose_mul, gammaMat_conjTranspose]
      rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h2, smul_smul, mul_comm c1 c2, hfold_sd]
  have hsd : ∀ (l : List (Fin (2 * n))) (T : Finset (Fin (2 * n))),
      l.Nodup → l.foldr (fun i acc => symmDiff {i} acc) T = symmDiff l.toFinset T := by
    intro l T hnd
    induction l generalizing T with
    | nil => ext x; simp [Finset.mem_symmDiff]
    | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [ih T hnd.2, show insert i rest.toFinset = symmDiff {i} rest.toFinset by
            ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
            by_cases hxi : x = i <;> by_cases hxr : x ∈ rest.toFinset <;> simp [hxi, hxr, hnd.1],
          symmDiff_assoc]
  obtain ⟨c, hc, heq⟩ := hlist (S.sort (· ≤ ·)) T
  rw [hsd (S.sort (· ≤ ·)) T (Finset.sort_nodup S (· ≤ ·)),
      show (S.sort (· ≤ ·)).toFinset = S by ext x; simp [Finset.mem_sort]] at heq
  exact ⟨c, hc, heq⟩

private lemma trace_gammaProd_ortho {n : ℕ} (S T : Finset (Fin (2 * n))) :
    Matrix.trace ((gammaProd n S).conjTranspose * gammaProd n T) =
      if S = T then (2 : ℂ) ^ n else 0 := by
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl, gammaProd_self_conj_mul, Matrix.trace_one]
    simp [Bits, Fintype.card_pi]
  · rw [if_neg hST]
    obtain ⟨c, _, heq⟩ := gammaProd_conj_mul_eq S T
    have hne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hST (symmDiff_eq_bot.mp hempty)
    rw [heq, Matrix.trace_smul, trace_gammaProd_ne_empty hne, smul_zero]

private lemma gammaProd_mem_adjoin {n : ℕ} (S : Finset (Fin (2 * n))) :
    gammaProd n S ∈ Algebra.adjoin ℂ (Set.range (gammaMat n)) := by
  have hlist : ∀ l : List (Fin (2 * n)),
      l.foldr (fun i acc => gammaMat n i * acc) 1 ∈ Algebra.adjoin ℂ (Set.range (gammaMat n)) := by
    intro l
    induction l with
    | nil => exact one_mem _
    | cons i rest ih => exact mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) ih
  exact hlist (S.sort (· ≤ ·))

private lemma bivector_eq_half {n : ℕ} (i j : Fin (2 * n)) :
    bivector n i j =
      ((1 : ℂ) / 2) • (gammaMat n i * gammaMat n j - (if i = j then (1 : ℂ) else 0) • 1) := by
  unfold bivector
  have ha := gammaMat_anticomm i j
  have hji : gammaMat n j * gammaMat n i =
      (if i = j then (2 : ℂ) else 0) • 1 - gammaMat n i * gammaMat n j := eq_sub_of_add_eq' ha
  rw [hji]
  by_cases h : i = j <;> simp [h] <;> module

private lemma bivector_skew {n : ℕ} (i j : Fin (2 * n)) :
    bivector n j i = -bivector n i j := by
  unfold bivector; rw [← smul_neg, neg_sub]

private lemma bivector_bracket {n : ℕ} (i j k l : Fin (2 * n)) :
    bivector n i j * bivector n k l - bivector n k l * bivector n i j =
      (if j = k then (1 : ℂ) else 0) • bivector n i l -
      (if j = l then (1 : ℂ) else 0) • bivector n i k -
      (if i = k then (1 : ℂ) else 0) • bivector n j l +
      (if i = l then (1 : ℂ) else 0) • bivector n j k := by
  have hγ : ∀ a b : Fin (2 * n),
      gammaMat n a * gammaMat n b = (2 : ℂ) • bivector n a b + (if a = b then (1 : ℂ) else 0) • 1 := by
    intro a b; rw [bivector_eq_half, smul_smul]; norm_num
  have hcomm1 : ∀ a b c : Fin (2 * n),
      (gammaMat n a * gammaMat n b) * gammaMat n c - gammaMat n c * (gammaMat n a * gammaMat n b) =
        (if b = c then (2 : ℂ) else 0) • gammaMat n a - (if a = c then (2 : ℂ) else 0) • gammaMat n b := by
    intro a b c
    have hbc := gammaMat_anticomm b c
    have hac := gammaMat_anticomm a c
    have h1 : gammaMat n b * gammaMat n c =
        (if b = c then (2 : ℂ) else 0) • 1 - gammaMat n c * gammaMat n b := eq_sub_of_add_eq hbc
    calc (gammaMat n a * gammaMat n b) * gammaMat n c - gammaMat n c * (gammaMat n a * gammaMat n b)
        = gammaMat n a * (gammaMat n b * gammaMat n c) - gammaMat n c * gammaMat n a * gammaMat n b := by
          simp [Matrix.mul_assoc]
      _ = gammaMat n a * ((if b = c then (2 : ℂ) else 0) • 1 - gammaMat n c * gammaMat n b) -
            gammaMat n c * gammaMat n a * gammaMat n b := by rw [h1]
      _ = (if b = c then (2 : ℂ) else 0) • gammaMat n a -
            (gammaMat n a * gammaMat n c + gammaMat n c * gammaMat n a) * gammaMat n b := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_mul]; abel
      _ = (if b = c then (2 : ℂ) else 0) • gammaMat n a - (if a = c then (2 : ℂ) else 0) • gammaMat n b := by
          rw [hac, Matrix.smul_mul, Matrix.one_mul]
  have hraw :
      (gammaMat n i * gammaMat n j) * (gammaMat n k * gammaMat n l) -
        (gammaMat n k * gammaMat n l) * (gammaMat n i * gammaMat n j) =
      (if j = k then (2 : ℂ) else 0) • (gammaMat n i * gammaMat n l) -
      (if i = k then (2 : ℂ) else 0) • (gammaMat n j * gammaMat n l) +
      (if j = l then (2 : ℂ) else 0) • (gammaMat n k * gammaMat n i) -
      (if i = l then (2 : ℂ) else 0) • (gammaMat n k * gammaMat n j) := by
    have h2 : gammaMat n i * gammaMat n j * (gammaMat n k * gammaMat n l) -
        gammaMat n k * (gammaMat n i * gammaMat n j * gammaMat n l) =
        (if j = k then (2 : ℂ) else 0) • (gammaMat n i * gammaMat n l) -
        (if i = k then (2 : ℂ) else 0) • (gammaMat n j * gammaMat n l) := by
      have h := congrArg (fun M => M * gammaMat n l) (hcomm1 i j k)
      simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc] using h
    have h3 : gammaMat n k * (gammaMat n i * gammaMat n j * gammaMat n l) -
        gammaMat n k * (gammaMat n l * (gammaMat n i * gammaMat n j)) =
        (if j = l then (2 : ℂ) else 0) • (gammaMat n k * gammaMat n i) -
        (if i = l then (2 : ℂ) else 0) • (gammaMat n k * gammaMat n j) := by
      have h := congrArg (fun M => gammaMat n k * M) (hcomm1 i j l)
      simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc] using h
    calc _ = (gammaMat n i * gammaMat n j * (gammaMat n k * gammaMat n l) -
                gammaMat n k * (gammaMat n i * gammaMat n j * gammaMat n l)) +
              (gammaMat n k * (gammaMat n i * gammaMat n j * gammaMat n l) -
                gammaMat n k * (gammaMat n l * (gammaMat n i * gammaMat n j))) := by
            simp only [Matrix.mul_assoc]; abel
      _ = _ := by rw [h2, h3]; abel
  have hlhs : bivector n i j * bivector n k l - bivector n k l * bivector n i j =
      ((1 : ℂ) / 4) • ((gammaMat n i * gammaMat n j) * (gammaMat n k * gammaMat n l) -
        (gammaMat n k * gammaMat n l) * (gammaMat n i * gammaMat n j)) := by
    rw [bivector_eq_half i j, bivector_eq_half k l]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    rw [show (1 : ℂ) / 2 * ((1 : ℂ) / 2) = 1 / 4 by norm_num]; module
  rw [hlhs, hraw]
  simp only [hγ, eq_comm (a := k) (b := i), eq_comm (a := k) (b := j)]
  rw [bivector_skew i k, bivector_skew j k]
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
      (if j = k then (2 : ℂ) else 0) • (if i = l then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) -
      (if i = k then (2 : ℂ) else 0) • (if j = l then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) +
      (if j = l then (2 : ℂ) else 0) • (if i = k then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) -
      (if i = l then (2 : ℂ) else 0) • (if j = k then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) = 0 := by
    simp only [smul_smul, ← sub_smul, ← add_smul, h1, zero_smul]
  have h21 : ∀ (P : Prop) [Decidable P], (if P then (2 : ℂ) else 0) = 2 * (if P then (1 : ℂ) else 0) :=
    fun _ _ => by split_ifs <;> norm_num
  calc _ = ((1 : ℂ) / 4) • (
        ((if j = k then (2 : ℂ) else 0) • (2 : ℂ) • bivector n i l -
         (if j = l then (2 : ℂ) else 0) • (2 : ℂ) • bivector n i k -
         (if i = k then (2 : ℂ) else 0) • (2 : ℂ) • bivector n j l +
         (if i = l then (2 : ℂ) else 0) • (2 : ℂ) • bivector n j k) +
        ((if j = k then (2 : ℂ) else 0) • (if i = l then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) -
         (if i = k then (2 : ℂ) else 0) • (if j = l then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) +
         (if j = l then (2 : ℂ) else 0) • (if i = k then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ) -
         (if i = l then (2 : ℂ) else 0) • (if j = k then (1 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ))) := by
        congr 1; abel
    _ = _ := by
        rw [hsc, add_zero]
        simp_rw [h21, smul_add, smul_sub, smul_smul]
        norm_num

private lemma soToCliff_bracket {n : ℕ} (A B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (hA : A.transpose = -A) (hB : B.transpose = -B) :
    soToCliff n (A * B - B * A) =
      soToCliff n A * soToCliff n B - soToCliff n B * soToCliff n A := by
  have hAij : ∀ i j, A j i = -A i j := fun i j => by
    have := congrArg (fun M : Matrix _ _ ℂ => M i j) hA; simpa [Matrix.transpose_apply] using this
  have hBij : ∀ i j, B j i = -B i j := fun i j => by
    have := congrArg (fun M : Matrix _ _ ℂ => M i j) hB; simpa [Matrix.transpose_apply] using this
  have hsum : soToCliff n A * soToCliff n B - soToCliff n B * soToCliff n A =
      ((1 : ℂ) / 4) • ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
        (A i j * B k l) • (bivector n i j * bivector n k l - bivector n k l * bivector n i j) := by
    have hexp : ∀ (X Y : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ),
        soToCliff n X * soToCliff n Y =
          ((1 : ℂ) / 4) • ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
            (X i j * Y k l) • (bivector n i j * bivector n k l) := by
      intro X Y
      unfold soToCliff
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          show ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = (1 : ℂ) / 4 by norm_num]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hswap : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
          (B i j * A k l) • (bivector n i j * bivector n k l) =
        ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
          (A i j * B k l) • (bivector n k l * bivector n i j) := by
      trans ∑ i : Fin (2 * n), ∑ k : Fin (2 * n), ∑ j : Fin (2 * n), ∑ l : Fin (2 * n),
          (B i j * A k l) • (bivector n i j * bivector n k l)
      · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      trans ∑ k : Fin (2 * n), ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ l : Fin (2 * n),
          (B i j * A k l) • (bivector n i j * bivector n k l)
      · exact Finset.sum_comm
      trans ∑ k : Fin (2 * n), ∑ i : Fin (2 * n), ∑ l : Fin (2 * n), ∑ j : Fin (2 * n),
          (B i j * A k l) • (bivector n i j * bivector n k l)
      · apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      trans ∑ k : Fin (2 * n), ∑ l : Fin (2 * n), ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
          (B i j * A k l) • (bivector n i j * bivector n k l)
      · apply Finset.sum_congr rfl; intro k _; exact Finset.sum_comm
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [mul_comm (B i j) (A k l)]
    rw [hexp A B, hexp B A, hswap, ← smul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _
    rw [smul_sub]
  rw [hsum]
  simp_rw [bivector_bracket, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
      (A i j * B k l) • ((if j = k then (1 : ℂ) else 0) • bivector n i l) =
      ∑ i : Fin (2 * n), ∑ l : Fin (2 * n), (A * B) i l • bivector n i l := by
    apply Finset.sum_congr rfl; intro i _
    simp_rw [smul_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    trans ∑ j : Fin (2 * n), ∑ l : Fin (2 * n), (A i j * B j l) • bivector n i l
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [Matrix.mul_apply, Finset.sum_smul]
  have t2 : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
      (A i j * B k l) • ((if j = l then (1 : ℂ) else 0) • bivector n i k) =
      -(∑ i : Fin (2 * n), ∑ k : Fin (2 * n), (A * B) i k • bivector n i k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [smul_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    trans ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), -((A i j * B j k) • bivector n i k)
    · apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      rw [hBij j k, mul_neg, neg_smul]
    · simp only [Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Matrix.mul_apply, Finset.sum_smul]
  have t3 : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
      (A i j * B k l) • ((if i = k then (1 : ℂ) else 0) • bivector n j l) =
      -(∑ j : Fin (2 * n), ∑ l : Fin (2 * n), (A * B) j l • bivector n j l) := by
    simp_rw [smul_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    trans ∑ i : Fin (2 * n), ∑ l : Fin (2 * n), -((A j i * B i l) • bivector n j l)
    · apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl; intro l _
      rw [hAij j i, neg_mul, neg_smul]
    · simp only [Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [Matrix.mul_apply, Finset.sum_smul]
  have t4 : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), ∑ l : Fin (2 * n),
      (A i j * B k l) • ((if i = l then (1 : ℂ) else 0) • bivector n j k) =
      ∑ j : Fin (2 * n), ∑ k : Fin (2 * n), (A * B) j k • bivector n j k := by
    simp_rw [smul_smul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    trans ∑ i : Fin (2 * n), ∑ k : Fin (2 * n), (A j i * B i k) • bivector n j k
    · apply Finset.sum_congr rfl; intro i _
      simp_rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl; intro k _
      rw [hAij j i, hBij i k, neg_mul_neg]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Matrix.mul_apply, Finset.sum_smul]
  rw [t1, t2, t3, t4]
  have hrev : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (B * A) i j • bivector n i j =
      -(∑ i : Fin (2 * n), ∑ j : Fin (2 * n), (A * B) i j • bivector n i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hBA : (B * A) j i = (A * B) i j := by
      have ht : (A * B).transpose = B * A := by rw [Matrix.transpose_mul, hA, hB, neg_mul_neg]
      have := congrArg (fun M : Matrix _ _ ℂ => M j i) ht
      exact (by simpa [Matrix.transpose_apply] using this : (A * B) i j = (B * A) j i).symm
    rw [hBA, bivector_skew, smul_neg]
  unfold soToCliff
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, hrev]
  module

private lemma cliff_equiv (n : ℕ) :
    ∃ e : CliffordAlgebra (stdQuad n) ≃ₐ[ℂ] Matrix (Bits n) (Bits n) ℂ,
      ∀ r : Fin (2 * n), e (CliffordAlgebra.ι (stdQuad n) (Pi.single r 1)) = gammaMat n r := by
  let lMap : (Fin (2 * n) → ℂ) →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ :=
    { toFun := fun v => ∑ i : Fin (2 * n), v i • gammaMat n i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [mul_smul, Finset.smul_sum] }
  have hsq : ∀ v : Fin (2 * n) → ℂ, lMap v * lMap v = algebraMap ℂ _ (stdQuad n v) := by
    intro v
    have h2 : (2 : ℂ) • (lMap v * lMap v) = (2 : ℂ) • algebraMap ℂ _ (stdQuad n v) := by
      rw [two_smul]
      change (∑ i, v i • gammaMat n i) * (∑ j, v j • gammaMat n j) +
        (∑ j, v j • gammaMat n j) * (∑ i, v i • gammaMat n i) = _
      have hmul1 : (∑ i, v i • gammaMat n i) * (∑ j, v j • gammaMat n j) =
          ∑ i, ∑ j, (v i * v j) • (gammaMat n i * gammaMat n j) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hmul1]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      conv_lhs => arg 2; ext i; rw [← Finset.sum_add_distrib]
      have hterm : ∀ i j : Fin (2 * n),
          (v i * v j) • (gammaMat n i * gammaMat n j) + (v j * v i) • (gammaMat n j * gammaMat n i) =
            (v i * v j) • ((if i = j then (2 : ℂ) else 0) • (1 : Matrix (Bits n) (Bits n) ℂ)) := by
        intro i j
        rw [mul_comm (v j) (v i), ← smul_add, gammaMat_anticomm]
      simp_rw [hterm, smul_smul, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      simp only [stdQuad, sum_apply, QuadraticMap.comp_apply, LinearMap.proj_apply,
        QuadraticMap.sq_apply, Algebra.algebraMap_eq_smul_one, Finset.sum_smul, Finset.smul_sum,
        smul_smul]
      apply Finset.sum_congr rfl; intro i _; congr 1; ring
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2
  let φ : CliffordAlgebra (stdQuad n) →ₐ[ℂ] Matrix (Bits n) (Bits n) ℂ :=
    CliffordAlgebra.lift (stdQuad n) ⟨lMap, hsq⟩
  have hφ_single : ∀ r : Fin (2 * n),
      φ (CliffordAlgebra.ι (stdQuad n) (Pi.single r 1)) = gammaMat n r := by
    intro r; rw [CliffordAlgebra.lift_ι_apply]; simp [lMap, Pi.single_apply]
  have hlin_ind : LinearIndependent ℂ (gammaProd n) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf T
    have h := congrArg (fun M => Matrix.trace ((gammaProd n T).conjTranspose * M)) hf
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.mul_zero, Matrix.trace_zero, trace_gammaProd_ortho, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  have hfin_mat : Module.finrank ℂ (Matrix (Bits n) (Bits n) ℂ) = 4 ^ n := by
    rw [Module.finrank_matrix]
    simp only [Bits, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  have hspan_top : Submodule.span ℂ (Set.range (gammaProd n)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin_ind, Fintype.card_finset, Fintype.card_fin, hfin_mat,
        pow_mul]; norm_num
  have hsurj : Function.Surjective φ := by
    intro M
    have hadj : Algebra.adjoin ℂ (Set.range (gammaMat n)) ≤ φ.range := by
      apply Algebra.adjoin_le
      rintro _ ⟨r, rfl⟩
      exact ⟨CliffordAlgebra.ι (stdQuad n) (Pi.single r 1), hφ_single r⟩
    have htop : Algebra.adjoin ℂ (Set.range (gammaMat n)) = ⊤ := by
      rw [eq_top_iff]; intro X _
      have hX : X ∈ Submodule.span ℂ (Set.range (gammaProd n)) := hspan_top ▸ Submodule.mem_top
      exact Submodule.span_le (p := (Algebra.adjoin ℂ (Set.range (gammaMat n))).toSubmodule) |>.mpr
        (by rintro _ ⟨S, rfl⟩; exact gammaProd_mem_adjoin S) hX
    exact hadj (htop ▸ Algebra.mem_top)
  let clProd : Finset (Fin (2 * n)) → CliffordAlgebra (stdQuad n) := fun S =>
    (S.sort (· ≤ ·)).foldr (fun i acc => CliffordAlgebra.ι (stdQuad n) (Pi.single i 1) * acc) 1
  have hcl_anti : ∀ i j : Fin (2 * n),
      CliffordAlgebra.ι (stdQuad n) (Pi.single i 1) * CliffordAlgebra.ι (stdQuad n) (Pi.single j 1) +
      CliffordAlgebra.ι (stdQuad n) (Pi.single j 1) * CliffordAlgebra.ι (stdQuad n) (Pi.single i 1) =
      (if i = j then (2 : ℂ) else 0) • 1 := by
    intro i j
    rw [CliffordAlgebra.ι_mul_ι_add_swap]
    have hp : QuadraticMap.polar (stdQuad n) (Pi.single i 1) (Pi.single j 1) =
        if i = j then (2 : ℂ) else 0 := by
      simp only [QuadraticMap.polar, stdQuad, QuadraticMap.sum_apply, QuadraticMap.comp_apply,
        LinearMap.proj_apply, QuadraticMap.sq_apply, Pi.add_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · norm_num
        · intro b _ hb; simp [hb]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [if_neg hij, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero; intro b _
        by_cases hbi : b = i
        · subst hbi; simp [hij]
        · by_cases hbj : b = j
          · subst hbj; simp [hbi]
          · simp [hbi, hbj]
    rw [hp, Algebra.algebraMap_eq_smul_one]
  have hcl_mul : ∀ (i : Fin (2 * n)) (S : Finset (Fin (2 * n))),
      CliffordAlgebra.ι (stdQuad n) (Pi.single i 1) * clProd S ∈
        Submodule.span ℂ (Set.range clProd) := by
    intro i S
    have hlist : ∀ l : List (Fin (2 * n)),
        ∃ c : ℂ, CliffordAlgebra.ι (stdQuad n) (Pi.single i 1) *
          l.foldr (fun j acc => CliffordAlgebra.ι (stdQuad n) (Pi.single j 1) * acc) 1 =
          c • (insertOrd i l).foldr (fun j acc => CliffordAlgebra.ι (stdQuad n) (Pi.single j 1) * acc) 1 := by
      intro l
      induction l with
      | nil => exact ⟨1, by simp [insertOrd]⟩
      | cons j rest ih =>
        unfold insertOrd
        by_cases hlt : i < j
        · rw [if_pos hlt]; exact ⟨1, by simp⟩
        · rw [if_neg hlt]
          by_cases heq : i = j
          · subst heq; rw [if_pos rfl]
            refine ⟨1, ?_⟩
            have hsq := CliffordAlgebra.ι_sq_scalar (stdQuad n) (Pi.single i 1)
            have hq : stdQuad n (Pi.single i 1) = 1 := by simp [stdQuad, Pi.single_apply]
            rw [hq, map_one] at hsq
            simp only [List.foldr_cons, one_smul]
            rw [← mul_assoc, hsq, one_mul]
          · rw [if_neg heq]
            obtain ⟨c, hc⟩ := ih
            refine ⟨-c, ?_⟩
            have ha := hcl_anti i j
            rw [if_neg heq, zero_smul] at ha
            have hneg := eq_neg_of_add_eq_zero_left ha
            simp only [List.foldr_cons]
            rw [← mul_assoc, hneg, neg_mul, mul_assoc, hc, mul_smul_comm, neg_smul]
    obtain ⟨c, hc⟩ := hlist (S.sort (· ≤ ·))
    rw [insertOrd_eq_sort_symmDiff] at hc
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨symmDiff {i} S, rfl⟩)
  have hcl_span : Submodule.span ℂ (Set.range clProd) = ⊤ := by
    let W : Submodule ℂ (CliffordAlgebra (stdQuad n)) := Submodule.span ℂ (Set.range clProd)
    have hmul_W : ∀ (x : Fin (2 * n) → ℂ) (w : CliffordAlgebra (stdQuad n)),
        w ∈ W → CliffordAlgebra.ι (stdQuad n) x * w ∈ W := by
      intro x w hw
      have hx : x = ∑ i : Fin (2 * n), x i • Pi.single i (1 : ℂ) := by
        ext j; simp [Pi.single_apply]
      rw [hx, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem W fun i _ => ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem W (x i) ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨S, rfl⟩; exact hcl_mul i S
      · simp
      · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem W c ha
    have hone : (1 : CliffordAlgebra (stdQuad n)) ∈ W := by
      have : (1 : CliffordAlgebra (stdQuad n)) = clProd ∅ := by simp [clProd]
      rw [this]; exact Submodule.subset_span ⟨∅, rfl⟩
    have hleft : ∀ a : CliffordAlgebra (stdQuad n), ∀ w ∈ W, a * w ∈ W := by
      intro a
      induction a using CliffordAlgebra.induction with
      | algebraMap r =>
        intro w hw; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem W r hw
      | ι x =>
        intro w hw; exact hmul_W x w hw
      | mul x y hx hy =>
        intro w hw; rw [mul_assoc]; exact hx _ (hy w hw)
      | add x y hx hy =>
        intro w hw; rw [add_mul]; exact add_mem (hx w hw) (hy w hw)
    rw [eq_top_iff]
    intro a _
    simpa only [mul_one] using hleft a 1 hone
  have hfin_cl : Module.finrank ℂ (CliffordAlgebra (stdQuad n)) ≤ 4 ^ n := by
    classical
    haveI : Fintype ↑(Set.range clProd) := Set.fintypeRange clProd
    have hle : Module.finrank ℂ (Submodule.span ℂ (Set.range clProd)) ≤
        (Set.range clProd).toFinset.card := by
      simpa [Set.toFinset_card] using finrank_span_le_card (R := ℂ) (Set.range clProd)
    have hcard_le : (Set.range clProd).toFinset.card ≤ Fintype.card (Finset (Fin (2 * n))) := by
      rw [show (Set.range clProd).toFinset = Finset.univ.image clProd by ext x; simp]
      exact Finset.card_image_le
    rw [hcl_span, finrank_top] at hle
    have htot := le_trans hle hcard_le
    rw [Fintype.card_finset, Fintype.card_fin, pow_mul] at htot
    exact le_trans htot (by norm_num)
  have hfin_cl_ge : 4 ^ n ≤ Module.finrank ℂ (CliffordAlgebra (stdQuad n)) := by
    haveI : Module.Finite ℂ (CliffordAlgebra (stdQuad n)) :=
      Module.Finite.of_fg_top (by rw [← hcl_span]; exact Submodule.fg_span (Set.finite_range clProd))
    have h := LinearMap.finrank_range_le φ.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_mat] at h
    exact h
  haveI : Module.Finite ℂ (CliffordAlgebra (stdQuad n)) :=
    Module.Finite.of_fg_top (by rw [← hcl_span]; exact Submodule.fg_span (Set.finite_range clProd))
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap)
      ((le_antisymm hfin_cl hfin_cl_ge).trans hfin_mat.symm)).mpr hsurj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ_single⟩

end OMA.P_mo_66506

open OMA.P_mo_66506 OMA.S_mo_66506 in
theorem OMA.solution : type_of% @OMA.S_mo_66506.main := by
  intro n i j k l p q S T A B
  have hlin_ind : LinearIndependent ℂ (gammaProd n) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf U
    have h := congrArg (fun M => Matrix.trace ((gammaProd n U).conjTranspose * M)) hf
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.mul_zero, Matrix.trace_zero, trace_gammaProd_ortho, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  have hfin_mat : Module.finrank ℂ (Matrix (Bits n) (Bits n) ℂ) = 4 ^ n := by
    rw [Module.finrank_matrix]
    simp only [Bits, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_add, show n + n = 2 * n by omega, pow_mul]; norm_num
  have hspan_top : Submodule.span ℂ (Set.range (gammaProd n)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin_ind, Fintype.card_finset, Fintype.card_fin, hfin_mat,
        pow_mul]; norm_num
  have hadj_top : Algebra.adjoin ℂ (Set.range (gammaMat n)) = ⊤ := by
    rw [eq_top_iff]; intro X _
    have hX : X ∈ Submodule.span ℂ (Set.range (gammaProd n)) := hspan_top ▸ Submodule.mem_top
    exact Submodule.span_le (p := (Algebra.adjoin ℂ (Set.range (gammaMat n))).toSubmodule) |>.mpr
      (by rintro _ ⟨U, rfl⟩; exact gammaProd_mem_adjoin U) hX
  have hcar :
      carA n p * carA n q + carA n q * carA n p = 0 ∧
      carAStar n p * carAStar n q + carAStar n q * carAStar n p = 0 ∧
      carA n p * carAStar n q + carAStar n q * carA n p = (if p = q then (1 : ℂ) else 0) • 1 ∧
      (carA n p).conjTranspose = carAStar n p := by
    let p0 : Fin (2 * n) := ⟨2 * p.1, by omega⟩
    let p1 : Fin (2 * n) := ⟨2 * p.1 + 1, by omega⟩
    let q0 : Fin (2 * n) := ⟨2 * q.1, by omega⟩
    let q1 : Fin (2 * n) := ⟨2 * q.1 + 1, by omega⟩
    have h00 := gammaMat_anticomm p0 q0
    have h01 := gammaMat_anticomm p0 q1
    have h10 := gammaMat_anticomm p1 q0
    have h11 := gammaMat_anticomm p1 q1
    have hp0q0 : p0 = q0 ↔ p = q := by
      constructor <;> intro h <;> exact Fin.ext (by have hv := congrArg Fin.val h; dsimp [p0, q0] at hv ⊢; omega)
    have hp1q1 : p1 = q1 ↔ p = q := by
      constructor <;> intro h <;> exact Fin.ext (by have hv := congrArg Fin.val h; dsimp [p1, q1] at hv ⊢; omega)
    have hp0q1 : p0 ≠ q1 := fun h => by have hv := congrArg Fin.val h; dsimp [p0, q1] at hv; omega
    have hp1q0 : p1 ≠ q0 := fun h => by have hv := congrArg Fin.val h; dsimp [p1, q0] at hv; omega
    rw [if_neg hp0q1, zero_smul] at h01
    rw [if_neg hp1q0, zero_smul] at h10
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ((1 : ℂ) / 2) • (gammaMat n p0 + Complex.I • gammaMat n p1) *
          (((1 : ℂ) / 2) • (gammaMat n q0 + Complex.I • gammaMat n q1)) +
        ((1 : ℂ) / 2) • (gammaMat n q0 + Complex.I • gammaMat n q1) *
          (((1 : ℂ) / 2) • (gammaMat n p0 + Complex.I • gammaMat n p1)) = 0
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_smul]
      have : (gammaMat n p0 * gammaMat n q0 + gammaMat n q0 * gammaMat n p0) +
          Complex.I • (gammaMat n p0 * gammaMat n q1 + gammaMat n q1 * gammaMat n p0) +
          Complex.I • (gammaMat n p1 * gammaMat n q0 + gammaMat n q0 * gammaMat n p1) +
          (Complex.I * Complex.I) • (gammaMat n p1 * gammaMat n q1 + gammaMat n q1 * gammaMat n p1) = 0 := by
        simp only [h00, h01, h10, h11, hI2, hp0q0, hp1q1]
        by_cases hpq : p = q <;> simp [hpq]
      ext x y
      have h := congrFun (congrFun this x) y
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_smul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
      linear_combination (1 / 4 : ℂ) * h
    · change ((1 : ℂ) / 2) • (gammaMat n p0 - Complex.I • gammaMat n p1) *
          (((1 : ℂ) / 2) • (gammaMat n q0 - Complex.I • gammaMat n q1)) +
        ((1 : ℂ) / 2) • (gammaMat n q0 - Complex.I • gammaMat n q1) *
          (((1 : ℂ) / 2) • (gammaMat n p0 - Complex.I • gammaMat n p1)) = 0
      have hsum0 : (gammaMat n p0 * gammaMat n q0 + gammaMat n q0 * gammaMat n p0) -
          Complex.I • (gammaMat n p0 * gammaMat n q1 + gammaMat n q1 * gammaMat n p0) -
          Complex.I • (gammaMat n p1 * gammaMat n q0 + gammaMat n q0 * gammaMat n p1) +
          (Complex.I * Complex.I) • (gammaMat n p1 * gammaMat n q1 + gammaMat n q1 * gammaMat n p1) = 0 := by
        simp only [h00, h01, h10, h11, hI2, hp0q0, hp1q1]
        by_cases hpq : p = q <;> simp [hpq]
      ext x y
      have h := congrFun (congrFun hsum0 x) y
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, smul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
      linear_combination (1 / 4 : ℂ) * h
    · change ((1 : ℂ) / 2) • (gammaMat n p0 + Complex.I • gammaMat n p1) *
          (((1 : ℂ) / 2) • (gammaMat n q0 - Complex.I • gammaMat n q1)) +
        ((1 : ℂ) / 2) • (gammaMat n q0 - Complex.I • gammaMat n q1) *
          (((1 : ℂ) / 2) • (gammaMat n p0 + Complex.I • gammaMat n p1)) =
        (if p = q then (1 : ℂ) else 0) • 1
      have hsum1 : (gammaMat n p0 * gammaMat n q0 + gammaMat n q0 * gammaMat n p0) -
          Complex.I • (gammaMat n p0 * gammaMat n q1 + gammaMat n q1 * gammaMat n p0) +
          Complex.I • (gammaMat n p1 * gammaMat n q0 + gammaMat n q0 * gammaMat n p1) -
          (Complex.I * Complex.I) • (gammaMat n p1 * gammaMat n q1 + gammaMat n q1 * gammaMat n p1) =
          (if p = q then (4 : ℂ) else 0) • 1 := by
        simp only [h00, h01, h10, h11, hI2, hp0q0, hp1q1]
        by_cases hpq : p = q <;> simp [hpq] <;> module
      ext x y
      have h := congrFun (congrFun hsum1 x) y
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, smul_smul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul] at h ⊢
      have hII : ∀ z : ℂ, Complex.I * (Complex.I * z) = -z := fun z => by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      by_cases hpq : p = q
      · simp only [hpq, if_true, hII] at h ⊢
        linear_combination (1 / 4 : ℂ) * h
      · simp only [hpq, if_false, hII] at h ⊢
        linear_combination (1 / 4 : ℂ) * h
    · simp only [carA, carAStar, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        gammaMat_conjTranspose, star_div₀, star_one, star_ofNat, Complex.star_def,
        Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hso_inj : A.transpose = -A → soToCliff n A = 0 → A = 0 := by
    intro hA h0
    have hAij : ∀ a b, A b a = -A a b := fun a b => by
      have := congrArg (fun M : Matrix _ _ ℂ => M a b) hA; simpa [Matrix.transpose_apply] using this
    let P := Finset.univ.filter (fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2)
    have hrew : soToCliff n A =
        ∑ r ∈ P, (((1 : ℂ) / 2) * A r.1 r.2) • gammaProd n {r.1, r.2} := by
      have hbiv_pair : ∀ a b : Fin (2 * n), a < b →
          bivector n a b = ((1 : ℂ) / 2) • gammaProd n {a, b} := by
        intro a b hab
        rw [bivector_eq_half, if_neg (ne_of_lt hab), zero_smul, sub_zero]
        congr 1
        have hs : ({a, b} : Finset (Fin (2 * n))).sort (· ≤ ·) = [a, b] := by
          have hp1 : [a, b].Pairwise (· ≤ ·) := by simp [le_of_lt hab]
          have hnd1 : [a, b].Nodup := by simp [ne_of_lt hab]
          have hnd2 := Finset.sort_nodup ({a, b} : Finset (Fin (2 * n))) (· ≤ ·)
          have hp2 := Finset.pairwise_sort ({a, b} : Finset (Fin (2 * n))) (· ≤ ·)
          exact (list_eq_of_perm_pairwise
            ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by simp [Finset.mem_sort])
            hp1 hp2).symm
        simp [gammaProd, hs]
      have hsplit : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), A a b • bivector n a b =
          (2 : ℂ) • ∑ r ∈ P, A r.1 r.2 • bivector n r.1 r.2 := by
        rw [← Fintype.sum_prod_type']
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * n) × Fin (2 * n) => r.1 < r.2)]
        have hge : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) × Fin (2 * n) => ¬ r.1 < r.2),
            A r.1 r.2 • bivector n r.1 r.2 = ∑ r ∈ P, A r.1 r.2 • bivector n r.1 r.2 := by
          rw [← Finset.sum_filter_add_sum_filter_not
                (Finset.univ.filter (fun r : Fin (2 * n) × Fin (2 * n) => ¬ r.1 < r.2))
                (fun r => r.1 = r.2)]
          have heq0 : ∑ r ∈ (Finset.univ.filter (fun r : Fin (2 * n) × Fin (2 * n) => ¬ r.1 < r.2)).filter
              (fun r => r.1 = r.2), A r.1 r.2 • bivector n r.1 r.2 = 0 := by
            apply Finset.sum_eq_zero; intro r hr
            have h12 : r.1 = r.2 := (Finset.mem_filter.mp hr).2
            simp [bivector, h12]
          rw [heq0, zero_add]
          apply Finset.sum_bij (fun r _ => (r.2, r.1))
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hr ⊢
            exact lt_of_le_of_ne (le_of_not_gt hr.1) (Ne.symm hr.2)
          · intro r1 _ r2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hr
            exact ⟨(r.2, r.1), by simp [not_lt_of_gt hr, le_of_lt hr, ne_of_gt hr], rfl⟩
          · intro r _; rw [hAij r.2 r.1, bivector_skew r.2 r.1, neg_smul, smul_neg, neg_neg]
        rw [hge, two_smul]
      rw [soToCliff, hsplit, smul_smul, show ((1 : ℂ) / 2) * 2 = 1 by norm_num, one_smul]
      apply Finset.sum_congr rfl; intro r hr
      rw [hbiv_pair r.1 r.2 (Finset.mem_filter.mp hr).2, smul_smul, mul_comm]
    rw [hrew] at h0
    have hcoeff : ∀ a b : Fin (2 * n), a < b → A a b = 0 := by
      let c : Finset (Fin (2 * n)) → ℂ := fun U =>
        if h : ∃ r ∈ P, ({r.1, r.2} : Finset (Fin (2 * n))) = U then ((1 : ℂ) / 2) * A h.choose.1 h.choose.2 else 0
      have hpair_inj : ∀ r1 ∈ P, ∀ r2 ∈ P,
          ({r1.1, r1.2} : Finset (Fin (2 * n))) = {r2.1, r2.2} → r1 = r2 := by
        intro r1 hr1 r2 hr2 hEq
        have hlt1 : r1.1 < r1.2 := (Finset.mem_filter.mp hr1).2
        have hlt2 : r2.1 < r2.2 := (Finset.mem_filter.mp hr2).2
        have hm1 : r1.1 = r2.1 ∨ r1.1 = r2.2 := by
          have : r1.1 ∈ ({r2.1, r2.2} : Finset _) := hEq ▸ by simp
          simpa using this
        have hm2 : r1.2 = r2.1 ∨ r1.2 = r2.2 := by
          have : r1.2 ∈ ({r2.1, r2.2} : Finset _) := hEq ▸ by simp
          simpa using this
        have hn1 : r2.1 = r1.1 ∨ r2.1 = r1.2 := by
          have : r2.1 ∈ ({r1.1, r1.2} : Finset _) := hEq.symm ▸ by simp
          simpa using this
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exfalso; omega
        · exact Prod.ext h1 h2
        · rcases hn1 with h3 | h3 <;> omega
        · exfalso; omega
      have hsum_c : ∑ U : Finset (Fin (2 * n)), c U • gammaProd n U = 0 := by
        rw [← h0, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun U : Finset (Fin (2 * n)) => ∃ r ∈ P, ({r.1, r.2} : Finset _) = U)]
        have hzero : ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * n)) =>
            ¬ ∃ r ∈ P, ({r.1, r.2} : Finset _) = U), c U • gammaProd n U = 0 := by
          apply Finset.sum_eq_zero; intro U hU
          rw [show c U = 0 from dif_neg (Finset.mem_filter.mp hU).2, zero_smul]
        rw [hzero, add_zero]
        apply Finset.sum_bij (fun U hU => (Finset.mem_filter.mp hU).2.choose)
        · intro U hU; exact (Finset.mem_filter.mp hU).2.choose_spec.1
        · intro U1 hU1 U2 hU2 heq
          have s1 := (Finset.mem_filter.mp hU1).2.choose_spec.2
          have s2 := (Finset.mem_filter.mp hU2).2.choose_spec.2
          rw [← s1, heq, s2]
        · intro r hr
          refine ⟨{r.1, r.2}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr, rfl⟩⟩, ?_⟩
          let hex : ∃ s ∈ P, ({s.1, s.2} : Finset (Fin (2 * n))) = {r.1, r.2} := ⟨r, hr, rfl⟩
          exact hpair_inj hex.choose hex.choose_spec.1 r hr hex.choose_spec.2
        · intro U hU
          have hex := (Finset.mem_filter.mp hU).2
          simp only [c, dif_pos hex, hex.choose_spec.2]
      have hall := Fintype.linearIndependent_iff.mp hlin_ind c hsum_c
      intro a b hab
      have hex : ∃ r ∈ P, ({r.1, r.2} : Finset (Fin (2 * n))) = {a, b} :=
        ⟨(a, b), by simp [P, hab], rfl⟩
      have hU := hall {a, b}
      simp only [c, dif_pos hex] at hU
      have heq := hpair_inj hex.choose hex.choose_spec.1 (a, b) (by simp [P, hab]) hex.choose_spec.2
      rw [heq] at hU
      exact (mul_eq_zero.mp hU).resolve_left (by norm_num)
    ext a b
    simp only [Matrix.zero_apply]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hcoeff a b hlt
    · have := hAij a a; simpa using (show (2 : ℂ) * A a a = 0 by linear_combination this)
    · rw [hAij b a, hcoeff b a hgt, neg_zero]
  exact ⟨gammaMat_conjTranspose i, gammaMat_anticomm i j, hcar,
    trace_gammaProd_ortho S T, hlin_ind, hadj_top, hfin_mat, cliff_equiv n,
    bivector_bracket i j k l, soToCliff_bracket A B, hso_inj⟩
