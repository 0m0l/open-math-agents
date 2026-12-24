import OMAStatements.S_mo_102086
import Mathlib

namespace MO102086

open Finset Polynomial

lemma weighted_count {R : Type*} [CommSemiring R] {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : ι → Prop) [DecidablePred P] (u : ι → α) (g : ι → α → R)
    (aa bb : R) (h1 : ∀ x, P x → g x (u x) = 1)
    (h2 : ∀ x, P x → ∑ a ∈ univ.erase (u x), g x a = aa)
    (h3 : ∀ x, ¬ P x → ∑ a, g x a = bb) (i : ℕ) :
    ∑ c ∈ univ.filter (fun c : ι → α => (univ.filter fun x => P x ∧ c x = u x).card = i),
        ∏ x, g x (c x) =
      aa ^ ((univ.filter P).card - i) * ((univ.filter P).card.choose i : R) *
        bb ^ (univ.filter fun x => ¬ P x).card := by
  have key : ∑ c : ι → α, C (∏ x, g x (c x)) * X ^ (univ.filter fun x => P x ∧ c x = u x).card
      = (X + C aa) ^ (univ.filter P).card * C (bb ^ (univ.filter fun x => ¬ P x).card) := by
    have e1 : ∀ c : ι → α, C (∏ x, g x (c x)) * X ^ (univ.filter fun x => P x ∧ c x = u x).card
        = ∏ x, (C (g x (c x)) * X ^ (if P x ∧ c x = u x then 1 else 0)) := by
      intro c
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, Finset.card_filter]
    have e2 := Finset.prod_univ_sum (fun _ : ι => (univ : Finset α))
      (fun x a => (C (g x a) * X ^ (if P x ∧ a = u x then 1 else 0) : R[X]))
    rw [Fintype.piFinset_univ] at e2
    simp only [e1]
    rw [← e2]
    have e3 : ∀ x, ∑ a, (C (g x a) * X ^ (if P x ∧ a = u x then 1 else 0) : R[X])
        = if P x then X + C aa else C bb := by
      intro x
      split_ifs with hx
      · rw [← Finset.add_sum_erase univ _ (mem_univ (u x)), ← h2 x hx, map_sum]
        congr 1
        · simp [hx, h1 x hx]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have : a ≠ u x := (Finset.mem_erase.mp ha).1
          simp [this]
      · rw [← h3 x hx, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [hx]
    simp only [e3]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, C_pow]
  have key2 := congrArg (fun p => Polynomial.coeff p i) key
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_add_C_pow] at key2
  rw [← key2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [eq_comm]


variable {q L : ℕ}

def sI (w w' c : Fin L → Fin q) : ℕ := (univ.filter fun x => w x ≠ w' x ∧ c x = w x).card
def sJ (w w' c : Fin L → Fin q) : ℕ := (univ.filter fun x => w x ≠ w' x ∧ c x = w' x).card
def sE (w w' c : Fin L → Fin q) : ℕ := (univ.filter fun x => w x = w' x ∧ c x ≠ w x).card

lemma coeff_bb (k m e : ℕ) : ((1 + C k * X : ℕ[X]) ^ m).coeff e = m.choose e * k ^ e := by
  have : (1 + C k * X : ℕ[X]) ^ m = ((1 + X) ^ m).comp (C k * X) := by simp
  rw [this, comp_C_mul_X_coeff, coeff_one_add_X_pow]
  simp

lemma triple_gf (w w' : Fin L → Fin q) (i : ℕ) :
    ∑ c ∈ univ.filter (fun c => sI w w' c = i), (C (X ^ sE w w' c) * X ^ sJ w w' c : ℕ[X][X]) =
      (X + C (C (q - 2))) ^ (hammingDist w w' - i) * ((hammingDist w w').choose i : ℕ[X][X]) *
        (C (1 + C (q - 1) * X)) ^ (L - hammingDist w w') := by
  have hprod : ∀ c : Fin L → Fin q, (C (X ^ sE w w' c) * X ^ sJ w w' c : ℕ[X][X]) =
      ∏ x, (C (X ^ (if w x = w' x ∧ c x ≠ w x then 1 else 0)) *
        X ^ (if w x ≠ w' x ∧ c x = w' x then 1 else 0)) := by
    intro c
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
    simp only [sE, sJ, Finset.card_filter]
  simp only [hprod]
  have main := weighted_count (R := ℕ[X][X]) (fun x => w x ≠ w' x) w
    (fun x a => C (X ^ (if w x = w' x ∧ a ≠ w x then 1 else 0)) *
        X ^ (if w x ≠ w' x ∧ a = w' x then 1 else 0))
    (X + C (C (q - 2))) (C (1 + C (q - 1) * X)) ?_ ?_ ?_ i
  · have hd : (univ.filter fun x => w x ≠ w' x).card = hammingDist w w' := rfl
    have hd' : (univ.filter fun x => ¬ w x ≠ w' x).card = L - hammingDist w w' := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
        (fun x => w x ≠ w' x)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [hd, hd'] at main
    exact main
  · intro x hx
    simp [hx]
  · intro x hx
    rw [← Finset.add_sum_erase (univ.erase (w x)) _
      (show w' x ∈ univ.erase (w x) by simp [Ne.symm hx])]
    congr 1
    · simp [hx]
    · have h1 : ∀ a ∈ (univ.erase (w x)).erase (w' x),
          (C (X ^ (if w x = w' x ∧ a ≠ w x then 1 else 0)) *
            X ^ (if w x ≠ w' x ∧ a = w' x then 1 else 0) : ℕ[X][X]) = 1 := by
        intro a ha
        have h1 : a ≠ w' x := (Finset.mem_erase.mp ha).1
        simp [hx, h1]
      rw [Finset.sum_congr rfl h1]
      simp [Finset.card_erase_of_mem, Ne.symm hx]
      omega
  · intro x hx
    have hx' : w x = w' x := not_not.mp hx
    rw [← Finset.add_sum_erase univ _ (mem_univ (w x))]
    have h1 : ∀ a ∈ univ.erase (w x),
        (C (X ^ (if w x = w' x ∧ a ≠ w x then 1 else 0)) *
          X ^ (if w x ≠ w' x ∧ a = w' x then 1 else 0) : ℕ[X][X]) = C X := by
      intro a ha
      have h1 : a ≠ w' x := hx' ▸ (Finset.mem_erase.mp ha).1
      simp [hx', h1]
    rw [Finset.sum_congr rfl h1]
    simp [Finset.card_erase_of_mem, hx']


lemma triple_count (w w' : Fin L → Fin q) (i j e : ℕ) :
    (univ.filter fun c : Fin L → Fin q => sI w w' c = i ∧ sJ w w' c = j ∧ sE w w' c = e).card =
      (hammingDist w w').choose i * (hammingDist w w' - i).choose j *
        (q - 2) ^ (hammingDist w w' - i - j) *
        ((L - hammingDist w w').choose e * (q - 1) ^ e) := by
  have h := congrArg (fun p => (Polynomial.coeff p j).coeff e) (triple_gf w w' i)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h
  rw [← C_pow, coeff_mul_C, ← C_eq_natCast, coeff_mul_C, coeff_X_add_C_pow] at h
  have hc : (C (q - 2) ^ (hammingDist w w' - i - j) * ((hammingDist w w' - i).choose j : ℕ[X]) *
      ((hammingDist w w').choose i : ℕ[X])) =
      C ((q - 2) ^ (hammingDist w w' - i - j) * (hammingDist w w' - i).choose j *
        (hammingDist w w').choose i) := by simp
  rw [hc, coeff_C_mul, coeff_bb] at h
  have hL : ∀ b : Fin L → Fin q, (if j = sJ w w' b then (X : ℕ[X]) ^ sE w w' b else 0).coeff e =
      if sJ w w' b = j ∧ sE w w' b = e then 1 else 0 := by
    intro b
    rw [apply_ite (fun p : ℕ[X] => p.coeff e), Polynomial.coeff_X_pow, Polynomial.coeff_zero]
    split_ifs <;> omega
  simp only [hL] at h
  rw [Finset.sum_boole, Finset.filter_filter] at h
  simp only [Nat.cast_id] at h
  rw [h]
  ring


open OMA.S_mo_102086

lemma dist_left (w w' c : Fin L → Fin q) :
    hammingDist c w + sI w w' c = hammingDist w w' + sE w w' c := by
  unfold hammingDist sI sE
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : w x = w' x
  · simp [h1]
  · by_cases h2 : c x = w x <;> simp [h1, h2]

lemma dist_right (w w' c : Fin L → Fin q) :
    hammingDist c w' + sJ w w' c = hammingDist w w' + sE w w' c := by
  unfold hammingDist sJ sE
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : w x = w' x
  · simp [h1]
  · by_cases h2 : c x = w' x <;> simp [h1, h2]

lemma stat_bounds (w w' c : Fin L → Fin q) :
    sI w w' c ≤ hammingDist w w' ∧ sJ w w' c ≤ hammingDist w w' - sI w w' c ∧
      sE w w' c ≤ L - hammingDist w w' := by
  have h := triple_count w w' (sI w w' c) (sJ w w' c) (sE w w' c)
  have hpos : 0 < (univ.filter fun c' : Fin L → Fin q =>
      sI w w' c' = sI w w' c ∧ sJ w w' c' = sJ w w' c ∧ sE w w' c' = sE w w' c).card :=
    Finset.card_pos.mpr ⟨c, by simp⟩
  rw [h] at hpos
  have h1 : (hammingDist w w').choose (sI w w' c) ≠ 0 := by
    intro h0; simp [h0] at hpos
  have h2 : (hammingDist w w' - sI w w' c).choose (sJ w w' c) ≠ 0 := by
    intro h0; simp [h0] at hpos
  have h3 : (L - hammingDist w w').choose (sE w w' c) ≠ 0 := by
    intro h0; simp [h0] at hpos
  rw [Ne, Nat.choose_eq_zero_iff, not_lt] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma card_inter_fiber (r : ℕ) (w w' : Fin L → Fin q) (i j : ℕ) :
    (univ.filter fun c : Fin L → Fin q =>
        (hammingDist c w ≤ r ∧ hammingDist c w' ≤ r) ∧ sI w w' c = i ∧ sJ w w' c = j).card =
      if hammingDist w w' - min i j ≤ r then
        (hammingDist w w').choose i * (hammingDist w w' - i).choose j *
            (q - 2) ^ (hammingDist w w' - i - j) *
          ballVolume q (L - hammingDist w w') (r - (hammingDist w w' - min i j))
      else 0 := by
  split_ifs with h
  · unfold ballVolume shellSize
    rw [Finset.mul_sum, Finset.card_eq_sum_card_fiberwise (f := sE w w')
      (t := range (min (L - hammingDist w w') (r - (hammingDist w w' - min i j)) + 1))]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [← triple_count w w' i j e]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have b := stat_bounds w w' c
      have e1 := dist_left w w' c
      have e2 := dist_right w w' c
      have he' := Finset.mem_range.mp he
      constructor
      · rintro ⟨⟨_, h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨⟨?_, ?_⟩, h1, h2⟩, h3⟩ <;> omega
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
      have b := stat_bounds w w' c
      have e1 := dist_left w w' c
      have e2 := dist_right w w' c
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have b := stat_bounds w w' c
    have e1 := dist_left w w' c
    have e2 := dist_right w w' c
    omega

lemma card_inter (r : ℕ) (w w' : Fin L → Fin q) :
    (univ.filter fun c : Fin L → Fin q => hammingDist c w ≤ r ∧ hammingDist c w' ≤ r).card =
      intersectionVolume q L r (hammingDist w w') := by
  unfold intersectionVolume
  rw [Finset.card_eq_sum_card_fiberwise (f := sI w w') (t := range (hammingDist w w' + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := sJ w w')
      (t := range (hammingDist w w' - i + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [← card_inter_fiber r w w' i j, Finset.filter_filter, Finset.filter_filter]
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hc
      have b := stat_bounds w w' c
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  · intro c hc
    have b := stat_bounds w w' c
    simp only [Finset.coe_range, Set.mem_Iio]
    omega

lemma card_ball (r : ℕ) (w : Fin L → Fin q) :
    (univ.filter fun c : Fin L → Fin q => hammingDist c w ≤ r).card = ballVolume q L r := by
  have h := card_inter r w w
  simp [intersectionVolume, hammingDist_self] at h
  exact h

lemma card_shell (w : Fin L → Fin q) (d : ℕ) :
    (univ.filter fun w' : Fin L → Fin q => hammingDist w w' = d).card = shellSize q L d := by
  have h := triple_count w w 0 0 d
  have e : (univ.filter fun c : Fin L → Fin q =>
      sI w w c = 0 ∧ sJ w w c = 0 ∧ sE w w c = d) =
      univ.filter fun w' => hammingDist w w' = d := by
    ext c
    rw [Finset.mem_filter, Finset.mem_filter, hammingDist_comm w c]
    simp [sI, sJ, sE, hammingDist]
  rw [e] at h
  rw [h]
  simp [shellSize]


lemma card_forall {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (P : α → Prop)
    [DecidablePred P] :
    (univ.filter fun s : Fin n → α => ∀ i, P (s i)).card = (univ.filter P).card ^ n := by
  have h : (univ.filter fun s : Fin n → α => ∀ i, P (s i)) =
      Fintype.piFinset (fun _ : Fin n => univ.filter P) := by
    ext s
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset]
  simp

lemma covered_eq {n : ℕ} (r : ℕ) (centers : Sample q L n) :
    (coveredSize r centers : ℚ) = ((q ^ L : ℕ) : ℚ) -
      ∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0 := by
  unfold coveredSize
  rw [Finset.natCast_card_filter, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have h : ∀ w : Word q L, ((if ∃ i, hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) +
      if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) = 1 := by
    intro w
    by_cases h : ∃ i, hammingDist (centers i) w ≤ r
    · have h' : ¬ ∀ i, ¬ hammingDist (centers i) w ≤ r := fun h0 => h.elim h0
      rw [if_pos h, if_neg h']
      norm_num
    · have h' : ∀ i, ¬ hammingDist (centers i) w ≤ r := not_exists.mp h
      rw [if_neg h, if_pos h']
      norm_num
  simp only [h]
  simp

lemma sum_unc (r n : ℕ) :
    ∑ centers : Sample q L n,
        (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) =
      ∑ w : Word q L,
        (((univ.filter fun c : Word q L => ¬ hammingDist c w ≤ r).card : ℕ) : ℚ) ^ n := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Nat.cast_pow, ← card_forall n (fun c : Word q L => ¬ hammingDist c w ≤ r),
    Finset.natCast_card_filter]

lemma sum_unc_sq (r n : ℕ) :
    ∑ centers : Sample q L n,
        (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) ^ 2 =
      ∑ w : Word q L, ∑ w' : Word q L,
        (((univ.filter fun c : Word q L =>
          ¬ hammingDist c w ≤ r ∧ ¬ hammingDist c w' ≤ r).card : ℕ) : ℚ) ^ n := by
  have h : ∀ centers : Sample q L n,
      (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) ^ 2 =
      ∑ w : Word q L, ∑ w' : Word q L,
        if ∀ i, (¬ hammingDist (centers i) w ≤ r ∧ ¬ hammingDist (centers i) w' ≤ r)
          then (1 : ℚ) else 0 := by
    intro centers
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [if_congr forall_and rfl rfl]
    split_ifs <;> first | (exfalso; tauto) | norm_num
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [← Nat.cast_pow, ← card_forall n
    (fun c : Word q L => ¬ hammingDist c w ≤ r ∧ ¬ hammingDist c w' ≤ r),
    Finset.natCast_card_filter]

lemma cast_card_miss (r : ℕ) (w : Word q L) :
    (((univ.filter fun c : Word q L => ¬ hammingDist c w ≤ r).card : ℕ) : ℚ) =
      ((q ^ L : ℕ) : ℚ) - (ballVolume q L r : ℚ) := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Word q L)))
    (fun c => hammingDist c w ≤ r)
  rw [card_ball] at h
  have hN : (univ : Finset (Word q L)).card = q ^ L := by simp
  rw [hN] at h
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, h]

lemma cast_card_miss2 (r : ℕ) (w w' : Word q L) :
    (((univ.filter fun c : Word q L =>
        ¬ hammingDist c w ≤ r ∧ ¬ hammingDist c w' ≤ r).card : ℕ) : ℚ) =
      ((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
        (intersectionVolume q L r (hammingDist w w') : ℚ) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Word q L)))
    (fun c => hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)
  have h2 := Finset.card_union_add_card_inter
    (univ.filter fun c : Word q L => hammingDist c w ≤ r)
    (univ.filter fun c : Word q L => hammingDist c w' ≤ r)
  rw [← Finset.filter_or, ← Finset.filter_and, card_ball, card_ball, card_inter] at h2
  have h3 : (univ.filter fun c : Word q L =>
      ¬ hammingDist c w ≤ r ∧ ¬ hammingDist c w' ≤ r) =
      univ.filter fun c : Word q L => ¬ (hammingDist c w ≤ r ∨ hammingDist c w' ≤ r) := by
    ext c
    simp [not_or]
  have hN : (univ : Finset (Word q L)).card = q ^ L := by simp
  rw [hN] at h1
  rw [h3]
  have h1' := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℚ) h2
  push_cast at h1' h2'
  push_cast
  linarith


lemma sumU (r n : ℕ) :
    ∑ centers : Sample q L n,
        (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) =
      ((q ^ L : ℕ) : ℚ) * (((q ^ L : ℕ) : ℚ) - (ballVolume q L r : ℚ)) ^ n := by
  rw [sum_unc]
  simp only [cast_card_miss, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp

lemma sumU2 (r n : ℕ) :
    ∑ centers : Sample q L n,
        (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) ^ 2 =
      ((q ^ L : ℕ) : ℚ) * ∑ d ∈ range (L + 1), (shellSize q L d : ℚ) *
        (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
          (intersectionVolume q L r d : ℚ)) ^ n := by
  rw [sum_unc_sq]
  simp only [cast_card_miss2]
  have inner : ∀ w : Word q L, ∑ w' : Word q L,
      (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
        (intersectionVolume q L r (hammingDist w w') : ℚ)) ^ n =
      ∑ d ∈ range (L + 1), (shellSize q L d : ℚ) *
        (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
          (intersectionVolume q L r d : ℚ)) ^ n := by
    intro w
    have hmaps : ∀ w' ∈ (univ : Finset (Word q L)), hammingDist w w' ∈ range (L + 1) := by
      intro w' _
      have h := hammingDist_le_card_fintype (x := w) (y := w')
      simp only [Fintype.card_fin] at h
      exact Finset.mem_range.mpr (by omega)
    refine (Finset.sum_fiberwise_of_maps_to' hmaps (fun d => (((q ^ L : ℕ) : ℚ) -
      2 * (ballVolume q L r : ℚ) + (intersectionVolume q L r d : ℚ)) ^ n)).symm.trans ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, card_shell, nsmul_eq_mul]
  simp only [inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp

lemma mean_eq (q L r n : ℕ) (hq : 0 < q) :
    meanCoverage q L r n = ((q ^ L : ℕ) : ℚ) *
      (1 - (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n) := by
  have hN : ((q ^ L : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero L hq.ne')
  have hcard : (Fintype.card (Sample q L n) : ℚ) = ((q ^ L : ℕ) : ℚ) ^ n := by simp
  unfold meanCoverage uniformAverage
  rw [hcard]
  simp only [covered_eq, Finset.sum_sub_distrib, sumU, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard]
  have h1 : (((q ^ L : ℕ) : ℚ) - (ballVolume q L r : ℚ)) ^ n =
      ((q ^ L : ℕ) : ℚ) ^ n * (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h1]
  generalize ((q ^ L : ℕ) : ℚ) = N at hN ⊢
  generalize (1 - (ballVolume q L r : ℚ) / N) ^ n = m
  field_simp

lemma var_eq (q L r n : ℕ) (hq : 0 < q) :
    varianceCoverage q L r n = ((q ^ L : ℕ) : ℚ) *
      (∑ d ∈ Finset.range (L + 1), (shellSize q L d : ℚ) *
        (1 - (2 * (ballVolume q L r : ℚ) - (intersectionVolume q L r d : ℚ)) /
          ((q ^ L : ℕ) : ℚ)) ^ n) -
      ((q ^ L : ℕ) : ℚ) ^ 2 *
        (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ (2 * n) := by
  have hN : ((q ^ L : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero L hq.ne')
  have hcard : (Fintype.card (Sample q L n) : ℚ) = ((q ^ L : ℕ) : ℚ) ^ n := by simp
  unfold varianceCoverage uniformAverage
  rw [mean_eq q L r n hq, hcard]
  have hterm : ∀ centers : Sample q L n,
      ((coveredSize r centers : ℚ) - ((q ^ L : ℕ) : ℚ) *
        (1 - (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n)) ^ 2 =
      (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) ^ 2 -
        2 * (((q ^ L : ℕ) : ℚ) * (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n) *
          (∑ w : Word q L, if ∀ i, ¬ hammingDist (centers i) w ≤ r then (1 : ℚ) else 0) +
        (((q ^ L : ℕ) : ℚ) * (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n) ^ 2 := by
    intro centers
    rw [covered_eq]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sumU,
    sumU2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h2 : ∑ d ∈ range (L + 1), (shellSize q L d : ℚ) *
        (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
          (intersectionVolume q L r d : ℚ)) ^ n =
      ((q ^ L : ℕ) : ℚ) ^ n * ∑ d ∈ range (L + 1), (shellSize q L d : ℚ) *
        (1 - (2 * (ballVolume q L r : ℚ) - (intersectionVolume q L r d : ℚ)) /
          ((q ^ L : ℕ) : ℚ)) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h : ((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
        (intersectionVolume q L r d : ℚ) = ((q ^ L : ℕ) : ℚ) *
        (1 - (2 * (ballVolume q L r : ℚ) - (intersectionVolume q L r d : ℚ)) /
          ((q ^ L : ℕ) : ℚ)) := by
      field_simp
      ring
    rw [h, mul_pow]
    ring
  have h1 : (((q ^ L : ℕ) : ℚ) - (ballVolume q L r : ℚ)) ^ n =
      ((q ^ L : ℕ) : ℚ) ^ n * (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h2, h1, pow_mul' (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) 2 n]
  generalize (∑ d ∈ range (L + 1), (shellSize q L d : ℚ) *
        (1 - (2 * (ballVolume q L r : ℚ) - (intersectionVolume q L r d : ℚ)) /
          ((q ^ L : ℕ) : ℚ)) ^ n) = S
  generalize (1 - (ballVolume q L r : ℚ) / ((q ^ L : ℕ) : ℚ)) ^ n = m
  generalize ((q ^ L : ℕ) : ℚ) = N at hN ⊢
  field_simp
  ring

end MO102086

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  intro q L r n hq
  exact ⟨MO102086.mean_eq q L r n hq, MO102086.var_eq q L r n hq⟩
