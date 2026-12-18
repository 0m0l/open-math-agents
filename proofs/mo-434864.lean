import OMAStatements.S_mo_434864

namespace OMA_mo_434864

open OMA.S_mo_434864

-- Basic OrdField algebra and order lemmas

private lemma add_zero (F : OrdField) (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma neg_add (F : OrdField) (a : F.carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private lemma mul_one (F : OrdField) (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma right_distrib (F : OrdField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma add_left_cancel (F : OrdField) {a b c : F.carrier} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private lemma add_right_cancel (F : OrdField) {a b c : F.carrier} (h : F.add b a = F.add c a) : b = c := by
  rw [F.add_comm b a, F.add_comm c a] at h
  exact add_left_cancel F h

private lemma mul_zero (F : OrdField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel F h

private lemma zero_mul (F : OrdField) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private lemma neg_eq_of_add_eq_zero (F : OrdField) {a b : F.carrier} (h : F.add a b = F.zero) :
    b = F.neg a := by
  have h1 : F.add a b = F.add a (F.neg a) := by rw [h, F.add_neg]
  exact add_left_cancel F h1

private lemma neg_zero (F : OrdField) : F.neg F.zero = F.zero :=
  (neg_eq_of_add_eq_zero F (F.zero_add F.zero)).symm

private lemma neg_neg (F : OrdField) (a : F.carrier) : F.neg (F.neg a) = a :=
  (neg_eq_of_add_eq_zero F (neg_add F a)).symm

private lemma mul_neg (F : OrdField) (a b : F.carrier) : F.mul a (F.neg b) = F.neg (F.mul a b) :=
  neg_eq_of_add_eq_zero F (by rw [← F.left_distrib, F.add_neg, mul_zero])

private lemma neg_mul (F : OrdField) (a b : F.carrier) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

private lemma neg_mul_neg (F : OrdField) (a b : F.carrier) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

private lemma inv_mul_cancel (F : OrdField) {a : F.carrier} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private lemma inv_one (F : OrdField) : F.inv F.one = F.one := by
  have h := F.mul_inv_cancel F.one (Ne.symm F.zero_ne_one)
  rw [F.one_mul] at h; exact h

private lemma inv_mul (F : OrdField) {a b : F.carrier} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab : F.mul a b ≠ F.zero := by
    intro h
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, inv_mul_cancel F ha, F.one_mul, mul_zero] at h1
    exact hb h1
  have h1 : F.mul (F.mul a b) (F.inv (F.mul a b)) = F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) := by
    rw [F.mul_inv_cancel _ hab]
    have h2 : F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) =
        F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
      rw [F.mul_assoc, ← F.mul_assoc b (F.inv a), F.mul_comm b (F.inv a),
          F.mul_assoc (F.inv a) b, ← F.mul_assoc a (F.inv a)]
    rw [h2, F.mul_inv_cancel a ha, F.mul_inv_cancel b hb, F.one_mul]
  have h3 := congrArg (F.mul (F.inv (F.mul a b))) h1
  rw [← F.mul_assoc (F.inv (F.mul a b)) (F.mul a b),
      ← F.mul_assoc (F.inv (F.mul a b)) (F.mul a b),
      inv_mul_cancel F hab, F.one_mul, F.one_mul] at h3
  exact h3

private lemma add_le_add_right (F : OrdField) {a b : F.carrier} (c : F.carrier) (h : F.le a b) :
    F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

private lemma add_le_add (F : OrdField) {a b c d : F.carrier} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right F c h1) (F.add_le_add_left c d b h2)

private lemma neg_le_neg (F : OrdField) {a b : F.carrier} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [neg_add] at h1
  have h2 := add_le_add_right F (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_neg, add_zero] at h2
  exact h2

private lemma zero_lt_one (F : OrdField) : F.lt F.zero F.one := by
  refine ⟨?_, F.zero_ne_one⟩
  rcases F.le_total F.zero F.one with h | h
  · exact h
  · have hneg : F.le F.zero (F.neg F.one) := by
      have := neg_le_neg F h; rw [neg_zero] at this; exact this
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [neg_mul_neg, F.one_mul] at hsq
    exact hsq

private lemma lt_trans (F : OrdField) {a b c : F.carrier} (h1 : F.lt a b) (h2 : F.lt b c) :
    F.lt a c :=
  ⟨F.le_trans a b c h1.1 h2.1, fun heq => h1.2 (F.le_antisymm a b h1.1 (heq ▸ h2.1))⟩

private lemma add_lt_add_left (F : OrdField) {a b : F.carrier} (c : F.carrier) (h : F.lt a b) :
    F.lt (F.add c a) (F.add c b) :=
  ⟨F.add_le_add_left a b c h.1, fun heq => h.2 (add_left_cancel F heq)⟩

private lemma add_lt_add_right (F : OrdField) {a b : F.carrier} (c : F.carrier) (h : F.lt a b) :
    F.lt (F.add a c) (F.add b c) :=
  ⟨add_le_add_right F c h.1, fun heq => h.2 (add_right_cancel F heq)⟩

private lemma mul_pos (F : OrdField) {a b : F.carrier} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.mul a b) := by
  refine ⟨F.mul_nonneg a b ha.1 hb.1, fun heq => ?_⟩
  have h1 := congrArg (F.mul (F.inv a)) heq.symm
  rw [← F.mul_assoc, inv_mul_cancel F (Ne.symm ha.2), F.one_mul, mul_zero] at h1
  exact hb.2 h1.symm

private lemma mul_lt_mul_of_pos_right (F : OrdField) {a b c : F.carrier}
    (hab : F.lt a b) (hc : F.lt F.zero c) : F.lt (F.mul a c) (F.mul b c) := by
  have hdiff : F.lt F.zero (F.sub b a) := by
    have := add_lt_add_right F (F.neg a) hab
    rw [F.add_neg] at this; exact this
  have hmul := mul_pos F hdiff hc
  have hadd := add_lt_add_right F (F.mul a c) hmul
  rw [F.zero_add] at hadd
  have heq : F.add (F.mul (F.sub b a) c) (F.mul a c) = F.mul b c := by
    unfold OrdField.sub
    rw [right_distrib, neg_mul, F.add_assoc, neg_add, add_zero]
  rw [heq] at hadd
  exact hadd

private lemma mul_le_mul_of_nonneg (F : OrdField) {a b c d : F.carrier}
    (ha : F.le F.zero a) (hc : F.le F.zero c) (hab : F.le a b) (hcd : F.le c d) :
    F.le (F.mul a c) (F.mul b d) := by
  have h1 : F.le (F.mul a c) (F.mul b c) := by
    have hdiff : F.le F.zero (F.sub b a) := by
      have := add_le_add_right F (F.neg a) hab; rw [F.add_neg] at this; exact this
    have hmul := F.mul_nonneg _ _ hdiff hc
    have hadd := add_le_add_right F (F.mul a c) hmul
    rw [F.zero_add] at hadd
    have heq : F.add (F.mul (F.sub b a) c) (F.mul a c) = F.mul b c := by
      unfold OrdField.sub; rw [right_distrib, neg_mul, F.add_assoc, neg_add, add_zero]
    rw [heq] at hadd; exact hadd
  have h2 : F.le (F.mul b c) (F.mul b d) := by
    have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
    have hdiff : F.le F.zero (F.sub d c) := by
      have := add_le_add_right F (F.neg c) hcd; rw [F.add_neg] at this; exact this
    have hmul := F.mul_nonneg _ _ hb hdiff
    have hadd := add_le_add_right F (F.mul b c) hmul
    rw [F.zero_add] at hadd
    have heq : F.add (F.mul b (F.sub d c)) (F.mul b c) = F.mul b d := by
      unfold OrdField.sub; rw [F.left_distrib, mul_neg, F.add_assoc, neg_add, add_zero]
    rw [heq] at hadd; exact hadd
  exact F.le_trans _ _ _ h1 h2

private lemma inv_pos (F : OrdField) {a : F.carrier} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : F.inv a ≠ F.zero := fun h => by
    have h1 := F.mul_inv_cancel a (Ne.symm ha.2)
    rw [h, mul_zero] at h1
    exact F.zero_ne_one h1
  refine ⟨?_, Ne.symm hne⟩
  rcases F.le_total F.zero (F.inv a) with h | h
  · exact h
  · exfalso
    have hneg : F.le F.zero (F.neg (F.inv a)) := by
      have := neg_le_neg F h; rw [neg_zero] at this; exact this
    have hmul := F.mul_nonneg a (F.neg (F.inv a)) ha.1 hneg
    rw [mul_neg, F.mul_inv_cancel a (Ne.symm ha.2)] at hmul
    have h1 := F.add_le_add_left _ _ F.one hmul
    rw [add_zero, F.add_neg] at h1
    exact F.zero_ne_one (F.le_antisymm _ _ (zero_lt_one F).1 h1)

private lemma ofNat_add (F : OrdField) (a b : Nat) :
    F.ofNat (a + b) = F.add (F.ofNat a) (F.ofNat b) := by
  induction b with
  | zero => simp [OrdField.ofNat, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, OrdField.ofNat, OrdField.ofNat, ih, F.add_assoc]

private lemma ofNat_mul (F : OrdField) (a b : Nat) :
    F.ofNat (a * b) = F.mul (F.ofNat a) (F.ofNat b) := by
  induction b with
  | zero => simp [OrdField.ofNat, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNat_add, OrdField.ofNat, F.left_distrib, mul_one, ih]

private lemma ofNat_pos (F : OrdField) {n : Nat} (hn : 1 ≤ n) : F.lt F.zero (F.ofNat n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [OrdField.ofNat, F.zero_add]; exact zero_lt_one F
    | succ m =>
      have h1 := ih (by omega)
      have h2 := add_lt_add_right F F.one h1
      rw [F.zero_add] at h2
      exact lt_trans F (zero_lt_one F) h2

private lemma ofNat_ne_zero (F : OrdField) {n : Nat} (hn : 1 ≤ n) : F.ofNat n ≠ F.zero :=
  Ne.symm (ofNat_pos F hn).2

private lemma ofInt_zero (F : OrdField) : F.ofInt 0 = F.zero := rfl

private lemma ofInt_one (F : OrdField) : F.ofInt 1 = F.one := by
  simp [OrdField.ofInt, OrdField.ofNat, F.zero_add]

private lemma ofInt_neg_one (F : OrdField) : F.ofInt (-1) = F.neg F.one := by
  change F.neg (F.ofNat 1) = F.neg F.one
  simp [OrdField.ofNat, F.zero_add]

private lemma ofNat_sub_one (F : OrdField) {p : Nat} (hp : 1 ≤ p) :
    F.sub (F.ofNat p) F.one = F.ofNat (p - 1) := by
  cases p with
  | zero => omega
  | succ k =>
    simp only [OrdField.sub, OrdField.ofNat, Nat.add_sub_cancel, F.add_assoc, F.add_neg, add_zero]

private lemma ofNat_sub_neg_one (F : OrdField) (p : Nat) :
    F.sub (F.ofNat p) (F.neg F.one) = F.ofNat (p + 1) := by
  simp only [OrdField.sub, OrdField.ofNat, neg_neg]

-- Part 1: Local Euler factor inversion, monotonicity, and p = 2 classification

private lemma euler_inv (F : OrdField) (p : Nat) (eps : Int) (hp : 2 ≤ p) (heps : IsQuadCharVal eps) :
    F.mul (F.sub F.one (F.mul (F.ofInt eps) (F.inv (F.ofNat p)))) (eulerFactor F p eps) = F.one := by
  have hp_ne : F.ofNat p ≠ F.zero := ofNat_ne_zero F (by omega)
  have hden_ne : F.sub (F.ofNat p) (F.ofInt eps) ≠ F.zero := by
    rcases heps with rfl | rfl | rfl
    · rw [ofInt_neg_one, ofNat_sub_neg_one]; exact ofNat_ne_zero F (by omega)
    · rw [ofInt_zero]; unfold OrdField.sub; rw [neg_zero, add_zero]; exact hp_ne
    · rw [ofInt_one, ofNat_sub_one F (by omega)]; exact ofNat_ne_zero F (by omega)
  have hfactor : F.mul (F.sub F.one (F.mul (F.ofInt eps) (F.inv (F.ofNat p)))) (F.ofNat p) =
      F.sub (F.ofNat p) (F.ofInt eps) := by
    unfold OrdField.sub
    rw [right_distrib, F.one_mul, neg_mul, F.mul_assoc, inv_mul_cancel F hp_ne, mul_one]
  unfold eulerFactor
  rw [← F.mul_assoc, hfactor, F.mul_inv_cancel _ hden_ne]

private lemma euler_zero (F : OrdField) (p : Nat) (hp : 1 ≤ p) : eulerFactor F p 0 = F.one := by
  unfold eulerFactor OrdField.sub
  rw [ofInt_zero, neg_zero, add_zero, F.mul_inv_cancel _ (ofNat_ne_zero F hp)]

private lemma euler_mono (F : OrdField) (p : Nat) (hp : 2 ≤ p) :
    F.lt F.zero (eulerFactor F p (-1)) ∧
    F.lt (eulerFactor F p (-1)) (eulerFactor F p 0) ∧
    eulerFactor F p 0 = F.one ∧
    F.lt (eulerFactor F p 0) (eulerFactor F p 1) := by
  have h0 : eulerFactor F p 0 = F.one := euler_zero F p (by omega)
  have hp_pos : F.lt F.zero (F.ofNat p) := ofNat_pos F (by omega)
  have hp1_pos : F.lt F.zero (F.ofNat (p + 1)) := ofNat_pos F (by omega)
  have hpm1_pos : F.lt F.zero (F.ofNat (p - 1)) := ofNat_pos F (by omega)
  have hEneg : eulerFactor F p (-1) = F.mul (F.ofNat p) (F.inv (F.ofNat (p + 1))) := by
    unfold eulerFactor; rw [ofInt_neg_one, ofNat_sub_neg_one]
  have hEpos : eulerFactor F p 1 = F.mul (F.ofNat p) (F.inv (F.ofNat (p - 1))) := by
    unfold eulerFactor; rw [ofInt_one, ofNat_sub_one F (by omega)]
  refine ⟨?_, ?_, h0, ?_⟩
  · rw [hEneg]; exact mul_pos F hp_pos (inv_pos F hp1_pos)
  · rw [hEneg, h0]
    have hlt : F.lt (F.ofNat p) (F.ofNat (p + 1)) := by
      have := add_lt_add_left F (F.ofNat p) (zero_lt_one F)
      rw [add_zero] at this; exact this
    have hmul := mul_lt_mul_of_pos_right F hlt (inv_pos F hp1_pos)
    rw [F.mul_inv_cancel _ (Ne.symm hp1_pos.2)] at hmul
    exact hmul
  · rw [h0, hEpos]
    have hlt : F.lt (F.ofNat (p - 1)) (F.ofNat p) := by
      have hsucc : p - 1 + 1 = p := by omega
      have := add_lt_add_left F (F.ofNat (p - 1)) (zero_lt_one F)
      rw [add_zero] at this
      have heq : F.add (F.ofNat (p - 1)) F.one = F.ofNat p := by
        rw [← hsucc]; rfl
      rw [heq] at this; exact this
    have hmul := mul_lt_mul_of_pos_right F hlt (inv_pos F hpm1_pos)
    rw [F.mul_inv_cancel _ (Ne.symm hpm1_pos.2)] at hmul
    exact hmul

private lemma euler_at_2_one (F : OrdField) : eulerFactor F 2 1 = F.ofNat 2 := by
  unfold eulerFactor
  rw [ofInt_one, ofNat_sub_one F (by omega)]
  have h1 : F.ofNat 1 = F.one := by simp [OrdField.ofNat, F.zero_add]
  rw [h1, inv_one, mul_one]

private lemma euler_at_2_neg_one (F : OrdField) :
    F.mul (eulerFactor F 2 (-1)) (F.ofNat 3) = F.ofNat 2 := by
  unfold eulerFactor
  rw [ofInt_neg_one, ofNat_sub_neg_one, F.mul_assoc, inv_mul_cancel F (ofNat_ne_zero F (by omega)), mul_one]

private lemma part1c (F : OrdField) (d : Nat) :
    (d % 2 = 0 → kroneckerAt2 d = 0 ∧ eulerFactor F 2 (kroneckerAt2 d) = F.one) ∧
    ((d % 8 = 1 ∨ d % 8 = 7) → kroneckerAt2 d = 1 ∧ eulerFactor F 2 (kroneckerAt2 d) = F.ofNat 2) ∧
    ((d % 8 = 3 ∨ d % 8 = 5) → kroneckerAt2 d = -1 ∧
      F.mul (eulerFactor F 2 (kroneckerAt2 d)) (F.ofNat 3) = F.ofNat 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hk : kroneckerAt2 d = 0 := by unfold kroneckerAt2; simp [h]
    rw [hk]; exact ⟨rfl, euler_zero F 2 (by omega)⟩
  · intro h
    have h2 : d % 2 ≠ 0 := by omega
    have hk : kroneckerAt2 d = 1 := by
      unfold kroneckerAt2
      rcases h with h | h <;> simp [h, h2]
    rw [hk]; exact ⟨rfl, euler_at_2_one F⟩
  · intro h
    have h2 : d % 2 ≠ 0 := by omega
    have h1 : d % 8 ≠ 1 := by omega
    have h7 : d % 8 ≠ 7 := by omega
    have hk : kroneckerAt2 d = -1 := by
      unfold kroneckerAt2; simp [h2, h1, h7]
    rw [hk]; exact ⟨rfl, euler_at_2_neg_one F⟩

-- Part 2: Factor-of-2 Euler product gap & universal half-bound

private lemma eulerProd_congr (F : OrdField) (c1 c2 : Nat → Int) (ps : List Nat)
    (h : ∀ p, p ∈ ps → c1 p = c2 p) : eulerProd F c1 ps = eulerProd F c2 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [eulerProd]
    rw [h p List.mem_cons_self, ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

private lemma part2a (F : OrdField) (oddPrimes : List Nat) (chiEven chiOdd : Nat → Int)
    (hE : chiEven 2 = 0) (hO : chiOdd 2 = 1)
    (hmatch : ∀ p, p ∈ oddPrimes → chiEven p = chiOdd p) :
    eulerProd F chiOdd (2 :: oddPrimes) = F.mul (F.ofNat 2) (eulerProd F chiEven (2 :: oddPrimes)) := by
  simp only [eulerProd, hE, hO, euler_at_2_one F, euler_zero F 2 (by omega), F.one_mul]
  rw [eulerProd_congr F chiOdd chiEven oddPrimes (fun p hp => (hmatch p hp).symm)]

private lemma eulerFactor_nonneg_le_one (F : OrdField) (p : Nat) (eps : Int)
    (hp : 2 ≤ p) (heps : IsQuadCharVal eps) :
    F.le F.zero (eulerFactor F p eps) ∧ F.le (eulerFactor F p eps) (eulerFactor F p 1) := by
  have ⟨h1, h2, h3, h4⟩ := euler_mono F p hp
  rcases heps with rfl | rfl | rfl
  · exact ⟨h1.1, F.le_trans _ _ _ h2.1 h4.1⟩
  · exact ⟨(lt_trans F h1 h2).1, h4.1⟩
  · exact ⟨(lt_trans F (lt_trans F h1 h2) h4).1, F.le_refl _⟩

private lemma eulerProd_le_one (F : OrdField) (ps : List Nat) (chi : Nat → Int)
    (hp : ∀ p, p ∈ ps → 2 ≤ p) (hval : ∀ p, p ∈ ps → IsQuadCharVal (chi p)) :
    F.le F.zero (eulerProd F chi ps) ∧ F.le (eulerProd F chi ps) (eulerProd F (fun _ => 1) ps) := by
  induction ps with
  | nil => exact ⟨(zero_lt_one F).1, F.le_refl _⟩
  | cons p ps ih =>
    have ⟨hnn, hle⟩ := eulerFactor_nonneg_le_one F p (chi p) (hp p List.mem_cons_self) (hval p List.mem_cons_self)
    have ⟨hnn_tl, hle_tl⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem p hq)) (fun q hq => hval q (List.mem_cons_of_mem p hq))
    simp only [eulerProd]
    exact ⟨F.mul_nonneg _ _ hnn hnn_tl, mul_le_mul_of_nonneg F hnn hnn_tl hle hle_tl⟩

private lemma part2b (F : OrdField) (oddPrimes : List Nat) (chiEven : Nat → Int)
    (hp : ∀ p, p ∈ oddPrimes → 2 ≤ p) (hE : chiEven 2 = 0)
    (hval : ∀ p, p ∈ oddPrimes → IsQuadCharVal (chiEven p)) :
    F.le (F.mul (F.ofNat 2) (eulerProd F chiEven (2 :: oddPrimes)))
         (eulerProd F (fun _ => 1) (2 :: oddPrimes)) := by
  simp only [eulerProd, hE, euler_zero F 2 (by omega), euler_at_2_one F, F.one_mul]
  have ⟨_, hle⟩ := eulerProd_le_one F oddPrimes chiEven hp hval
  have h2 : F.le F.zero (F.ofNat 2) := (ofNat_pos F (by omega)).1
  exact mul_le_mul_of_nonneg F h2 (eulerProd_le_one F oddPrimes chiEven hp hval).1 (F.le_refl _) hle

-- Part 3: Dirichlet partial sum 2-adic splitting & geometric factor

private lemma part3a (F : OrdField) (chi : Nat → Int) (hcm : IsCompMult chi) :
    (chi 2 = 0 → ∀ N : Nat, dirichletSum F chi N = oddDirichletSum F chi N) ∧
    (chi 2 = 1 → ∀ K : Nat,
      dirichletSum F chi (2 * K) =
        F.add (oddDirichletSum F chi (2 * K)) (F.mul (F.inv (F.ofNat 2)) (dirichletSum F chi K))) := by
  constructor
  · intro h2 N
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [dirichletSum, oddDirichletSum, ih]
      by_cases hodd : (n + 1) % 2 = 1
      · simp [hodd]
      · have hev : (n + 1) % 2 = 0 := by omega
        have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
        have hchi0 : chi (n + 1) = 0 := by rw [hdiv, hcm.2, h2]; simp
        simp only [show ((n + 1) % 2 == 1) = false by simp [hev], Bool.false_eq_true, ↓reduceIte,
          hchi0, ofInt_zero, zero_mul, add_zero]
  · intro h2 K
    induction K with
    | zero => simp [dirichletSum, oddDirichletSum, mul_zero, add_zero]
    | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k]
      simp only [dirichletSum, oddDirichletSum]
      have hodd1 : ((2 * k + 1) % 2 == 1) = true := by simp
      have hev2 : ((2 * k + 1 + 1) % 2 == 1) = false := by simp; omega
      simp only [hodd1, hev2, ↓reduceIte, Bool.false_eq_true]
      rw [ih]
      have hterm : F.mul (F.ofInt (chi (2 * k + 1 + 1))) (F.inv (F.ofNat (2 * k + 1 + 1))) =
          F.mul (F.inv (F.ofNat 2)) (F.mul (F.ofInt (chi (k + 1))) (F.inv (F.ofNat (k + 1)))) := by
        have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [heq, hcm.2, h2, Int.one_mul, ofNat_mul,
            inv_mul F (ofNat_ne_zero F (by omega)) (ofNat_ne_zero F (by omega)),
            ← F.mul_assoc, F.mul_comm (F.ofInt (chi (k + 1))) (F.inv (F.ofNat 2)), F.mul_assoc]
      rw [hterm, F.left_distrib]
      -- Now pure AC of F.add: (A + B) + C + D = (A + C) + (B + D)
      let A := oddDirichletSum F chi (2 * k)
      let B := F.mul (F.inv (F.ofNat 2)) (dirichletSum F chi k)
      let C := F.mul (F.ofInt (chi (2 * k + 1))) (F.inv (F.ofNat (2 * k + 1)))
      let D := F.mul (F.inv (F.ofNat 2)) (F.mul (F.ofInt (chi (k + 1))) (F.inv (F.ofNat (k + 1))))
      change F.add (F.add (F.add A B) C) D = F.add (F.add A C) (F.add B D)
      rw [F.add_assoc A B C, F.add_comm B C, ← F.add_assoc A C B, F.add_assoc (F.add A C) B D]

private lemma part3b (F : OrdField) (r : Nat) :
    F.mul (geomTwoSum F r) (F.ofNat (2 ^ r)) = F.sub (F.ofNat (2 * 2 ^ r)) F.one := by
  induction r with
  | zero =>
    simp only [geomTwoSum, Nat.pow_zero, F.one_mul]
    rw [ofNat_sub_one F (by omega)]
  | succ r ih =>
    simp only [geomTwoSum]
    rw [right_distrib, inv_mul_cancel F (ofNat_ne_zero F (Nat.one_le_pow _ _ (by omega)))]
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
    rw [hpow, ofNat_mul, ← F.mul_assoc, ih]
    unfold OrdField.sub
    rw [right_distrib, neg_mul, F.one_mul]
    have hmul : F.mul (F.ofNat (2 * 2 ^ r)) (F.ofNat 2) = F.ofNat (2 * (2 ^ r * 2)) := by
      rw [← ofNat_mul]; congr 1; omega
    have h2 : F.ofNat 2 = F.add F.one F.one := by simp [OrdField.ofNat, F.zero_add]
    rw [hmul, h2, F.add_assoc]
    have hneg2' : F.add (F.neg (F.add F.one F.one)) F.one = F.neg F.one := by
      apply add_left_cancel F (a := F.add F.one F.one)
      rw [← F.add_assoc, F.add_neg, F.zero_add, F.add_assoc, F.add_neg, add_zero]
    rw [hneg2']

-- Part 4: Constructive CRT realization

private lemma listProd_odd (ps : List Nat) (h : ∀ p, p ∈ ps → p % 2 = 1) : listProd ps % 2 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [listProd]
    have h1 := h p List.mem_cons_self
    have h2 := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [Nat.mul_mod, h1, h2]

private lemma dvd_listProd (ps : List Nat) (p : Nat) (hp : p ∈ ps) : p ∣ listProd ps := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [listProd]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.dvd_mul_right p (listProd qs)
    · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left (listProd qs) q)

private lemma part4 (oddPrimes : List Nat) (hodd : ∀ p, p ∈ oddPrimes → p % 2 = 1 ∧ 3 ≤ p) (k : Nat) :
    let M := listProd oddPrimes
    let dEven := 1 + (2 * k + 1) * M
    let dOdd := 1 + 8 * k * M
    (dEven % 2 = 0 ∧ kroneckerAt2 dEven = 0 ∧ ∀ p, p ∈ oddPrimes → dEven % p = 1) ∧
    (dOdd % 8 = 1 ∧ kroneckerAt2 dOdd = 1 ∧ ∀ p, p ∈ oddPrimes → dOdd % p = 1) := by
  have hModd : listProd oddPrimes % 2 = 1 := listProd_odd oddPrimes (fun p hp => (hodd p hp).1)
  have hdEven2 : (1 + (2 * k + 1) * listProd oddPrimes) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hModd]; omega
  have hdOdd8 : (1 + 8 * k * listProd oddPrimes) % 8 = 1 := by
    have : 8 * k * listProd oddPrimes = 8 * (k * listProd oddPrimes) := Nat.mul_assoc 8 k _
    rw [this]; omega
  refine ⟨⟨hdEven2, by unfold kroneckerAt2; simp [hdEven2], ?_⟩,
          ⟨hdOdd8, by unfold kroneckerAt2; simp [hdOdd8, show (1 + 8 * k * listProd oddPrimes) % 2 ≠ 0 by omega], ?_⟩⟩
  · intro p hp
    obtain ⟨q, hq⟩ := dvd_listProd oddPrimes p hp
    have hp3 : 3 ≤ p := (hodd p hp).2
    have hmul : (2 * k + 1) * listProd oddPrimes = p * ((2 * k + 1) * q) := by
      rw [hq]; rw [← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) p, Nat.mul_assoc]
    rw [hmul, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · intro p hp
    obtain ⟨q, hq⟩ := dvd_listProd oddPrimes p hp
    have hp3 : 3 ≤ p := (hodd p hp).2
    have hmul : 8 * k * listProd oddPrimes = p * (8 * k * q) := by
      rw [hq]; rw [← Nat.mul_assoc, Nat.mul_comm (8 * k) p, Nat.mul_assoc]
    rw [hmul, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

end OMA_mo_434864

theorem OMA.solution : type_of% @OMA.S_mo_434864.main := fun F =>
  ⟨OMA_mo_434864.euler_inv F, OMA_mo_434864.euler_mono F, OMA_mo_434864.part1c F,
   OMA_mo_434864.part2a F, OMA_mo_434864.part2b F,
   OMA_mo_434864.part3a F, OMA_mo_434864.part3b F, OMA_mo_434864.part4⟩
