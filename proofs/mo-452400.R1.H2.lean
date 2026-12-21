import OMAReductions.R_mo_452400_R1
import Mathlib

-- Step mo-452400.R1.H2: hypothesis H2 of reduction mo-452400.R1
-- Credit: @damred
--
-- With M >= 3 boxes, a balanced allocation maximises the expected number of balls removed.
-- The proof works for every number of boxes. Write V = expRemoved and
-- Delta(x; p -> j) = V(x with one ball moved from box p to box j) - V(x).
--
-- (1) Basic facts: the fuel of removedWithin does not matter (removedWithin_eq), V satisfies the
--     recursion of the game (expRemoved_eq), V >= 0, and V is invariant under permuting the boxes
--     (expRemoved_comp).
-- (2) Key lemma (key_lemma), by strong induction on the number of balls: for every allocation x,
--     target box j and level L >= x j + 2, the sum over all boxes p holding at least L balls of
--     Delta(x; p -> j) is >= 0.
--     * Target occupied: the moves keep the set O of occupied boxes, and both values expand by
--       the recursion into an average over the next removed ball l. Each inner sum is the same
--       kind of sum for x - e_l at level L (inner_nonneg). In the one case where box l drops
--       from level L to L - 1, it is a convex combination of the sums at levels L and L - 1, or
--       the extra move is a swap.
--     * Target empty: there is one more term, the weighted gain of removing from the boxes
--       above L rather than from a uniformly chosen occupied box. It equals an average of the
--       same kind of sums for x - e_q, with the removed box q as the new target
--       (upper_removal_nonneg).
-- (3) With L = max, all donors hold equally many balls, so moving a ball from a fullest box to a
--     box with at least two fewer never lowers V (maxdonor).
-- (4) Repeating (3) from a fullest box to an emptiest one strictly lowers the sum of squares and
--     ends at a balanced allocation (le_balanced). Two balanced allocations with the same total
--     differ by swaps of boxes, so they have the same value (balanced_eq).

namespace OMA.H_mo_452400_R1_H2

open OMA.S_mo_452400 Finset

variable {M : ℕ}

theorem mem_occupied {x : Fin M → ℕ} {i : Fin M} : i ∈ occupied x ↔ 0 < x i := by
  simp [occupied]

theorem sum_update_eq (x : Fin M → ℕ) (i : Fin M) (v : ℕ) :
    ∑ k, Function.update x i v k + x i = ∑ k, x k + v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ x (Finset.mem_univ i)]
  ring

theorem sum_removeBall (x : Fin M → ℕ) (i : Fin M) (hi : 0 < x i) :
    ∑ k, removeBall x i k + 1 = ∑ k, x k := by
  have := sum_update_eq x i (x i - 1)
  unfold removeBall
  omega

theorem removedWithin_eq : ∀ s (x : Fin M → ℕ), ∑ k, x k = s → ∀ n, s ≤ n →
    removedWithin n x = removedWithin s x := by
  intro s
  induction s with
  | zero =>
    intro x hx n _
    have hocc : occupied x = ∅ := by
      ext i
      have := (Finset.sum_eq_zero_iff.mp hx) i (Finset.mem_univ _)
      simp [mem_occupied, this]
    cases n with
    | zero => rfl
    | succ n => simp [removedWithin, hocc]
  | succ s ih =>
    intro x hx n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [removedWithin]
    split_ifs with h
    · rfl
    · congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have hxi : 0 < x i := mem_occupied.mp hi
      have hs := sum_removeBall x i hxi
      exact ih _ (by omega) n (by omega)

/-- The recursion of the game for `expRemoved`. -/
theorem expRemoved_eq (x : Fin M → ℕ) : expRemoved x =
    if (occupied x).card ≤ 1 then 0 else
      1 + (∑ i ∈ occupied x, expRemoved (removeBall x i)) / (occupied x).card := by
  unfold expRemoved
  rcases h : ∑ k, x k with _ | s
  · have hocc : occupied x = ∅ := by
      ext i
      have := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ _)
      simp [mem_occupied, this]
    simp [removedWithin, hocc]
  · simp only [removedWithin]
    split_ifs with hc
    · rfl
    · congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have hxi : 0 < x i := mem_occupied.mp hi
      have hs := sum_removeBall x i hxi
      have : ∑ k, removeBall x i k = s := by omega
      rw [this]

theorem expRemoved_of_card_le (x : Fin M → ℕ) (h : (occupied x).card ≤ 1) :
    expRemoved x = 0 := by
  rw [expRemoved_eq]; simp [h]

theorem expRemoved_of_card_gt (x : Fin M → ℕ) (h : 1 < (occupied x).card) :
    expRemoved x =
      1 + (∑ i ∈ occupied x, expRemoved (removeBall x i)) / (occupied x).card := by
  rw [expRemoved_eq]; simp [show ¬ (occupied x).card ≤ 1 by omega]

theorem expRemoved_nonneg : ∀ s (x : Fin M → ℕ), ∑ k, x k = s → 0 ≤ expRemoved x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x hx
    rw [expRemoved_eq]
    split_ifs with h
    · exact le_refl _
    · have : 0 ≤ ∑ i ∈ occupied x, expRemoved (removeBall x i) := by
        apply Finset.sum_nonneg
        intro i hi
        have hxi : 0 < x i := mem_occupied.mp hi
        have hs := sum_removeBall x i hxi
        exact ih _ (by omega) _ rfl
      positivity

theorem expRemoved_nonneg' (x : Fin M → ℕ) : 0 ≤ expRemoved x :=
  expRemoved_nonneg _ x rfl

-- Permutations of the boxes.

theorem occupied_comp (x : Fin M → ℕ) (σ : Equiv.Perm (Fin M)) :
    occupied (x ∘ σ) = (occupied x).map σ.symm.toEmbedding := by
  ext i
  simp [mem_occupied, Finset.mem_map_equiv]

theorem removeBall_comp (x : Fin M → ℕ) (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    removeBall (x ∘ σ) i = removeBall x (σ i) ∘ σ := by
  funext k
  simp only [removeBall, Function.comp, Function.update_apply, σ.injective.eq_iff]

theorem expRemoved_comp_aux (σ : Equiv.Perm (Fin M)) : ∀ s (x : Fin M → ℕ), ∑ k, x k = s →
    expRemoved (x ∘ σ) = expRemoved x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x hx
    rw [expRemoved_eq (x ∘ σ), expRemoved_eq x, occupied_comp, Finset.card_map]
    split_ifs with h
    · rfl
    · congr 2
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Equiv.coe_toEmbedding]
      rw [removeBall_comp, Equiv.apply_symm_apply]
      have hxi : 0 < x i := mem_occupied.mp hi
      have hs := sum_removeBall x i hxi
      exact ih _ (by omega) _ rfl

theorem expRemoved_comp (x : Fin M → ℕ) (σ : Equiv.Perm (Fin M)) :
    expRemoved (x ∘ σ) = expRemoved x :=
  expRemoved_comp_aux σ _ x rfl

-- Moving one ball from box `p` to box `j`.

theorem removeBall_apply (y : Fin M → ℕ) (l i : Fin M) :
    removeBall y l i = if i = l then y l - 1 else y i := by
  simp [removeBall, Function.update_apply]

/-- Move one ball from box `p` to box `j`. -/
def mv (x : Fin M → ℕ) (p j : Fin M) : Fin M → ℕ :=
  Function.update (Function.update x p (x p - 1)) j (x j + 1)

theorem mv_apply (x : Fin M → ℕ) {p j : Fin M} (hpj : p ≠ j) (k : Fin M) :
    mv x p j k = if k = j then x j + 1 else if k = p then x p - 1 else x k := by
  simp only [mv, Function.update_apply]

theorem sum_mv (x : Fin M → ℕ) {p j : Fin M} (hpj : p ≠ j) (hp : 0 < x p) :
    ∑ k, mv x p j k = ∑ k, x k := by
  have h1 := sum_update_eq x p (x p - 1)
  have h2 := sum_update_eq (Function.update x p (x p - 1)) j (x j + 1)
  have h3 : Function.update x p (x p - 1) j = x j := by
    simp [Ne.symm hpj]
  unfold mv
  omega

/-- A move between boxes whose counts differ by one swaps them. -/
theorem mv_eq_swap (x : Fin M → ℕ) {p j : Fin M} (hpj : p ≠ j) (h : x p = x j + 1) :
    mv x p j = x ∘ Equiv.swap p j := by
  funext k
  rw [mv_apply x hpj]
  simp only [Function.comp, Equiv.swap_apply_def]
  split_ifs <;> simp_all <;> omega

/-- Moves from two boxes holding equally many balls differ by a permutation. -/
theorem mv_eq_comp_swap (x : Fin M → ℕ) {p q j : Fin M} (hpj : p ≠ j) (hqj : q ≠ j)
    (h : x p = x q) : mv x q j = mv x p j ∘ Equiv.swap p q := by
  funext k
  simp only [Function.comp, mv_apply x hpj, mv_apply x hqj, Equiv.swap_apply_def]
  split_ifs <;> simp_all <;> omega

theorem expRemoved_mv_eq (x : Fin M → ℕ) {p q j : Fin M} (hpj : p ≠ j) (hqj : q ≠ j)
    (h : x p = x q) : expRemoved (mv x q j) = expRemoved (mv x p j) := by
  rw [mv_eq_comp_swap x hpj hqj h, expRemoved_comp]

theorem removeBall_mv (x : Fin M → ℕ) {p j l : Fin M} (hpj : p ≠ j) (hl : 0 < x l) :
    removeBall (mv x p j) l = mv (removeBall x l) p j := by
  funext k
  rw [mv_apply _ hpj, removeBall_apply, removeBall_apply, removeBall_apply, removeBall_apply,
    mv_apply x hpj, mv_apply x hpj]
  rcases eq_or_ne k j with rfl | hkj
  · rcases eq_or_ne k l with rfl | hkl
    · simp [hpj.symm]; omega
    · simp [hpj.symm, Ne.symm hkl, hkl]
  · rcases eq_or_ne k p with rfl | hkp
    · rcases eq_or_ne k l with rfl | hkl
      · simp [hkj]
      · simp [hkj, hkl, Ne.symm hkl]
    · rcases eq_or_ne k l with rfl | hkl
      · simp [hkj, hkp]
      · simp [hkj, hkp, hkl]

theorem mv_removeBall_self (x : Fin M → ℕ) {p q : Fin M} (hpq : p ≠ q) (hq : 0 < x q) :
    mv (removeBall x q) p q = removeBall x p := by
  funext k
  rw [mv_apply _ hpq]
  simp only [removeBall_apply]
  split_ifs <;> simp_all <;> omega

theorem removeBall_mv_target (x : Fin M → ℕ) {p j : Fin M} (hpj : p ≠ j) (hj : x j = 0) :
    removeBall (mv x p j) j = removeBall x p := by
  funext k
  simp only [removeBall_apply, mv_apply x hpj]
  split_ifs <;> simp_all

theorem occupied_mv_of_pos (x : Fin M → ℕ) {p j : Fin M} (hpj : p ≠ j) (hj : 0 < x j)
    (hp : 2 ≤ x p) : occupied (mv x p j) = occupied x := by
  ext k
  simp only [mem_occupied, mv_apply x hpj]
  split_ifs <;> simp_all <;> omega

theorem occupied_mv_of_zero (x : Fin M → ℕ) {p j : Fin M} (hpj : p ≠ j) (hj : x j = 0)
    (hp : 2 ≤ x p) : occupied (mv x p j) = insert j (occupied x) := by
  ext k
  simp only [mem_occupied, mv_apply x hpj, Finset.mem_insert]
  split_ifs <;> simp_all <;> omega

-- The key lemma: summed transfers from every box above a level never lower the expectation.

/-- Sum, over the boxes holding at least `L` balls, of the gain from moving one of their balls
to box `j`. -/
def Fsum (x : Fin M → ℕ) (j : Fin M) (L : ℕ) : ℚ :=
  ∑ p ∈ univ.filter (fun p => L ≤ x p), (expRemoved (mv x p j) - expRemoved x)

/-- The induction hypothesis of the key lemma, for totals below `N`. -/
def KeyBelow (M N : ℕ) : Prop :=
  ∀ m < N, ∀ (x : Fin M → ℕ), ∑ k, x k = m → ∀ (j : Fin M) (L : ℕ), x j + 2 ≤ L →
    0 ≤ Fsum x j L

theorem inner_nonneg {N : ℕ} (ih : KeyBelow M N) (x : Fin M → ℕ) (hx : ∑ k, x k = N)
    (j : Fin M) (L : ℕ) (hL : x j + 2 ≤ L) (l : Fin M) (hl : 0 < x l) :
    0 ≤ ∑ p ∈ univ.filter (fun p => L ≤ x p),
      (expRemoved (mv (removeBall x l) p j) - expRemoved (removeBall x l)) := by
  set z := removeBall x l with hz
  have hzs : ∑ k, z k + 1 = N := by rw [hz, sum_removeBall x l hl, hx]
  have hzapp : ∀ i, z i = if i = l then x l - 1 else x i := fun i => removeBall_apply x l i
  have hzj : z j ≤ x j := by
    rw [hzapp]
    split_ifs with h
    · subst h; omega
    · omega
  by_cases hxl : x l = L
  · have hlj : l ≠ j := by intro h; subst h; omega
    have hzl : z l = L - 1 := by rw [hzapp]; simp [hxl]
    have hzj' : z j = x j := by rw [hzapp]; simp [Ne.symm hlj]
    have hfilt : univ.filter (fun p => L ≤ x p) = insert l (univ.filter (fun p => L ≤ z p)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hzapp]
      by_cases hp : p = l
      · subst hp; simp; omega
      · simp [hp]
    have hlnot : l ∉ univ.filter (fun p => L ≤ z p) := by simp [hzl]; omega
    rw [hfilt, Finset.sum_insert hlnot]
    have hFL : 0 ≤ Fsum z j L := ih _ (by omega) z rfl j L (by omega)
    unfold Fsum at hFL
    by_cases hL2 : x j + 2 = L
    · have hswap : expRemoved (mv z l j) = expRemoved z := by
        rw [mv_eq_swap z hlj (by omega), expRemoved_comp]
      rw [hswap]; linarith
    · have hFL1 : 0 ≤ Fsum z j (L - 1) := ih _ (by omega) z rfl j (L - 1) (by omega)
      unfold Fsum at hFL1
      have hsplit : univ.filter (fun p => L - 1 ≤ z p) =
          univ.filter (fun p => L ≤ z p) ∪ univ.filter (fun p => z p = L - 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint (univ.filter (fun p => L ≤ z p)) (univ.filter (fun p => z p = L - 1)) := by
        rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj] at hFL1
      have hconst : ∑ p ∈ univ.filter (fun p => z p = L - 1),
          (expRemoved (mv z p j) - expRemoved z) =
          (univ.filter (fun p => z p = L - 1)).card * (expRemoved (mv z l j) - expRemoved z) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hpj : p ≠ j := by intro h; subst h; omega
        rw [expRemoved_mv_eq z hlj hpj (by omega)]
      rw [hconst] at hFL1
      have hcard : (1 : ℚ) ≤ (univ.filter (fun p => z p = L - 1)).card := by
        have : 0 < (univ.filter (fun p => z p = L - 1)).card :=
          Finset.card_pos.mpr ⟨l, by simp [hzl]⟩
        exact_mod_cast this
      set d := expRemoved (mv z l j) - expRemoved z
      set S := ∑ p ∈ univ.filter (fun p => L ≤ z p), (expRemoved (mv z p j) - expRemoved z)
      set c : ℚ := ((univ.filter (fun p => z p = L - 1)).card : ℚ)
      rcases le_or_gt 0 d with hd | hd
      · linarith
      · nlinarith
  · have hfilt : univ.filter (fun p => L ≤ x p) = univ.filter (fun p => L ≤ z p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hzapp]
      split_ifs with hp
      · subst hp; omega
      · rfl
    rw [hfilt]
    exact ih _ (by omega) z rfl j L (by omega)

/-- With the target box empty: removing from the boxes above a level is, on average, at least as
good as removing from a uniformly chosen occupied box. -/
theorem upper_removal_nonneg {N : ℕ} (ih : KeyBelow M N) (x : Fin M → ℕ) (hx : ∑ k, x k = N)
    (L : ℕ) (hL : 2 ≤ L) (hO : 0 < (occupied x).card) :
    0 ≤ ∑ p ∈ univ.filter (fun p => L ≤ x p),
      (expRemoved (removeBall x p) -
        (∑ q ∈ occupied x, expRemoved (removeBall x q)) / (occupied x).card) := by
  set U := univ.filter (fun p => L ≤ x p) with hU
  set O := occupied x with hOdef
  set r : Fin M → ℚ := fun q => expRemoved (removeBall x q) with hr
  have hUO : U ⊆ O := by
    intro p hp
    simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact mem_occupied.mpr (by omega)
  have hk : (0 : ℚ) < O.card := by exact_mod_cast hO
  -- k * S = ∑_{q ∈ O \ U} ∑_{p ∈ U} (r p - r q)
  have key : (O.card : ℚ) * ∑ p ∈ U, (r p - (∑ q ∈ O, r q) / O.card) =
      ∑ q ∈ O \ U, ∑ p ∈ U, (r p - r q) := by
    have h1 : (O.card : ℚ) * ∑ p ∈ U, (r p - (∑ q ∈ O, r q) / O.card) =
        ∑ p ∈ U, ∑ q ∈ O, (r p - r q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp
    rw [h1, Finset.sum_comm, ← Finset.sum_sdiff hUO]
    have h0 : ∑ q ∈ U, ∑ p ∈ U, (r p - r q) = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := U) (t := U) (f := fun q p => r q)]
      ring
    rw [h0, add_zero]
  have hpos : 0 ≤ ∑ q ∈ O \ U, ∑ p ∈ U, (r p - r q) := by
    apply Finset.sum_nonneg
    intro q hq
    rw [Finset.mem_sdiff] at hq
    have hxq : 0 < x q := mem_occupied.mp hq.1
    have hqU : x q < L := by
      by_contra h; exact hq.2 (by simp [hU]; omega)
    have hs := sum_removeBall x q hxq
    have hF := ih _ (by omega) (removeBall x q) rfl q L (by rw [removeBall_apply]; simp; omega)
    unfold Fsum at hF
    have hfilt : univ.filter (fun p => L ≤ removeBall x q p) = U := by
      ext p
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and, removeBall_apply]
      split_ifs with hp
      · subst hp; omega
      · rfl
    rw [hfilt] at hF
    calc (0 : ℚ) ≤ _ := hF
      _ = ∑ p ∈ U, (r p - r q) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpq : p ≠ q := by
          intro h; subst h
          simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega
        rw [mv_removeBall_self x hpq hxq]
  rw [← key] at hpos
  show 0 ≤ ∑ p ∈ U, (r p - (∑ q ∈ O, r q) / O.card)
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hk hneg
  linarith

/-- The key lemma. -/
theorem key_lemma : ∀ N (x : Fin M → ℕ), ∑ k, x k = N → ∀ (j : Fin M) (L : ℕ), x j + 2 ≤ L →
    0 ≤ Fsum x j L := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  have ih : KeyBelow M N := fun m hm x hx j L hL => ihN m hm x hx j L hL
  intro x hx j L hL
  unfold Fsum
  have hpU : ∀ p ∈ univ.filter (fun p => L ≤ x p), p ≠ j ∧ 2 ≤ x p := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨by rintro rfl; omega, by omega⟩
  rcases Nat.eq_zero_or_pos (x j) with hj0 | hjpos
  · -- the target box is empty
    by_cases hk : (occupied x).card ≤ 1
    · have h0 : expRemoved x = 0 := expRemoved_of_card_le x hk
      apply Finset.sum_nonneg
      intro p _
      rw [h0, sub_zero]
      exact expRemoved_nonneg' _
    · push_neg at hk
      have hjO : j ∉ occupied x := by simp [mem_occupied, hj0]
      have hkq : (0 : ℚ) < (occupied x).card := by exact_mod_cast (by omega : 0 < (occupied x).card)
      have hΔ : ∀ p ∈ univ.filter (fun p => L ≤ x p), expRemoved (mv x p j) - expRemoved x =
          (∑ l ∈ occupied x,
              (expRemoved (mv (removeBall x l) p j) - expRemoved (removeBall x l))) /
              ((occupied x).card + 1) +
          (expRemoved (removeBall x p) -
              (∑ q ∈ occupied x, expRemoved (removeBall x q)) / (occupied x).card) /
              ((occupied x).card + 1) := by
        intro p hp
        obtain ⟨hpj, hp2⟩ := hpU p hp
        have hocc := occupied_mv_of_zero x hpj hj0 hp2
        have hcardy : (occupied (mv x p j)).card = (occupied x).card + 1 := by
          rw [hocc, Finset.card_insert_of_notMem hjO]
        rw [expRemoved_of_card_gt (mv x p j) (by omega), expRemoved_of_card_gt x hk, hcardy, hocc,
          Finset.sum_insert hjO, removeBall_mv_target x hpj hj0]
        have hsum : ∑ l ∈ occupied x, expRemoved (removeBall (mv x p j) l) =
            ∑ l ∈ occupied x, expRemoved (mv (removeBall x l) p j) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [removeBall_mv x hpj (mem_occupied.mp hl)]
        rw [hsum, Finset.sum_sub_distrib]
        push_cast
        field_simp
        ring
      rw [Finset.sum_congr rfl hΔ, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        Finset.sum_comm]
      apply add_nonneg
      · apply div_nonneg _ (by positivity)
        apply Finset.sum_nonneg
        intro l hl
        exact inner_nonneg ih x hx j L hL l (mem_occupied.mp hl)
      · apply div_nonneg _ (by positivity)
        exact upper_removal_nonneg ih x hx L (by omega) (by omega)
  · -- the target box is occupied
    by_cases hUe : univ.filter (fun p => L ≤ x p) = ∅
    · simp [hUe]
    obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
    have hk : 1 < (occupied x).card := by
      obtain ⟨hp0j, hp02⟩ := hpU p0 hp0
      have hsub : {p0, j} ⊆ occupied x := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact mem_occupied.mpr (by omega)
        · exact mem_occupied.mpr hjpos
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hp0j] at this
      omega
    have hΔ : ∀ p ∈ univ.filter (fun p => L ≤ x p), expRemoved (mv x p j) - expRemoved x =
        (∑ l ∈ occupied x,
            (expRemoved (mv (removeBall x l) p j) - expRemoved (removeBall x l))) /
            (occupied x).card := by
      intro p hp
      obtain ⟨hpj, hp2⟩ := hpU p hp
      have hocc := occupied_mv_of_pos x hpj hjpos hp2
      rw [expRemoved_of_card_gt (mv x p j) (by rw [hocc]; exact hk), expRemoved_of_card_gt x hk,
        hocc]
      have hsum : ∑ l ∈ occupied x, expRemoved (removeBall (mv x p j) l) =
          ∑ l ∈ occupied x, expRemoved (mv (removeBall x l) p j) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [removeBall_mv x hpj (mem_occupied.mp hl)]
      rw [hsum, Finset.sum_sub_distrib]
      ring
    rw [Finset.sum_congr rfl hΔ, ← Finset.sum_div, Finset.sum_comm]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro l hl
    exact inner_nonneg ih x hx j L hL l (mem_occupied.mp hl)

-- Consequences.

/-- Moving a ball from a fullest box to a box with at least two fewer balls never lowers the
expectation. -/
theorem maxdonor (x : Fin M → ℕ) (i j : Fin M) (hi : ∀ k, x k ≤ x i) (hij : x j + 2 ≤ x i) :
    expRemoved x ≤ expRemoved (mv x i j) := by
  have hF := key_lemma _ x rfl j (x i) hij
  unfold Fsum at hF
  have hij' : i ≠ j := by rintro rfl; omega
  have hconst : ∑ p ∈ univ.filter (fun p => x i ≤ x p), (expRemoved (mv x p j) - expRemoved x) =
      (univ.filter (fun p => x i ≤ x p)).card * (expRemoved (mv x i j) - expRemoved x) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hpi : x i = x p := le_antisymm hp (hi p)
    have hpj : p ≠ j := by rintro rfl; omega
    rw [expRemoved_mv_eq x hij' hpj hpi]
  rw [hconst] at hF
  have hcard : (0 : ℚ) < (univ.filter (fun p => x i ≤ x p)).card := by
    have : 0 < (univ.filter (fun p => x i ≤ x p)).card := Finset.card_pos.mpr ⟨i, by simp⟩
    exact_mod_cast this
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hcard (by linarith : expRemoved (mv x i j) - expRemoved x < 0)
  linarith

/-- Distance between two allocations. -/
def dist1 (x b : Fin M → ℕ) : ℕ := ∑ k, ((x k - b k) + (b k - x k))

/-- Two balanced allocations with the same total have the same expectation. -/
theorem balanced_eq : ∀ D (x b : Fin M → ℕ), dist1 x b = D → ∑ k, x k = ∑ k, b k →
    Balanced x → Balanced b → expRemoved x = expRemoved b := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro x b hD hsum hx hb
  by_cases hxb : x = b
  · rw [hxb]
  obtain ⟨k0, hk0⟩ : ∃ k, x k ≠ b k := by
    by_contra h; push_neg at h; exact hxb (funext h)
  obtain ⟨i, hi⟩ : ∃ i, b i < x i := by
    by_contra h
    push_neg at h
    have hlt : ∑ k, x k < ∑ k, b k :=
      Finset.sum_lt_sum (fun k _ => h k) ⟨k0, Finset.mem_univ _, lt_of_le_of_ne (h k0) hk0⟩
    omega
  obtain ⟨j, hj⟩ : ∃ j, x j < b j := by
    by_contra h
    push_neg at h
    have hlt : ∑ k, b k < ∑ k, x k :=
      Finset.sum_lt_sum (fun k _ => h k) ⟨k0, Finset.mem_univ _, lt_of_le_of_ne (h k0) (Ne.symm hk0)⟩
    omega
  have h1 := hx i j
  have h2 := hb j i
  have hij : i ≠ j := by rintro rfl; omega
  set x' := x ∘ Equiv.swap i j with hx'
  have hx'i : x' i = x j := by simp [hx']
  have hx'j : x' j = x i := by simp [hx']
  have hx'k : ∀ k, k ≠ i → k ≠ j → x' k = x k := by
    intro k hki hkj; simp [hx', Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hbal' : Balanced x' := by
    intro p q
    simp only [hx', Function.comp]
    exact hx _ _
  have hsum' : ∑ k, x' k = ∑ k, b k := by
    rw [hx', ← hsum]
    exact Equiv.sum_comp (Equiv.swap i j) x
  have hlt : dist1 x' b < dist1 x b := by
    unfold dist1
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hki : k = i
      · subst hki; rw [hx'i]; omega
      · by_cases hkj : k = j
        · subst hkj; rw [hx'j]; omega
        · rw [hx'k k hki hkj]
    · exact ⟨i, Finset.mem_univ _, by rw [hx'i]; omega⟩
  have := ih _ (by omega) x' b rfl hsum' hbal' hb
  rw [← this, hx', expRemoved_comp]

theorem sum_comp_update (g : ℕ → ℕ) (x : Fin M → ℕ) (i : Fin M) (v : ℕ) :
    ∑ k, g (Function.update x i v k) + g (x i) = ∑ k, g (x k) + g v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => g (x k)) (Finset.mem_univ i)]
  have : ∑ k ∈ univ.erase i, g (Function.update x i v k) = ∑ k ∈ univ.erase i, g (x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

/-- Every allocation does at most as well as a balanced one with the same total. -/
theorem le_balanced : ∀ Φ (x b : Fin M → ℕ), ∑ k, x k * x k = Φ → ∑ k, x k = ∑ k, b k →
    Balanced b → expRemoved x ≤ expRemoved b := by
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | _ Φ ih =>
  intro x b hΦ hsum hb
  by_cases hx : Balanced x
  · exact le_of_eq (balanced_eq _ x b rfl hsum hx hb)
  · obtain ⟨i0, j0, hij0⟩ : ∃ i j, ¬ x i ≤ x j + 1 := by
      by_contra h; push_neg at h; exact hx h
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ x ⟨i0, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image univ x ⟨i0, Finset.mem_univ _⟩
    have hi' : ∀ k, x k ≤ x i := fun k => hi k (Finset.mem_univ _)
    have hj' : ∀ k, x j ≤ x k := fun k => hj k (Finset.mem_univ _)
    have hgap : x j + 2 ≤ x i := by
      have := hi' i0; have := hj' j0; omega
    have hij : i ≠ j := by rintro rfl; omega
    have hstep := maxdonor x i j hi' hgap
    have hsum' : ∑ k, mv x i j k = ∑ k, b k := by rw [sum_mv x hij (by omega), hsum]
    have hΦ' : ∑ k, mv x i j k * mv x i j k < Φ := by
      have e1 := sum_comp_update (fun v => v * v) (Function.update x i (x i - 1)) j (x j + 1)
      have e2 := sum_comp_update (fun v => v * v) x i (x i - 1)
      have e3 : Function.update x i (x i - 1) j = x j := by simp [Ne.symm hij]
      simp only [e3] at e1
      unfold mv
      generalize ∑ k, Function.update (Function.update x i (x i - 1)) j (x j + 1) k *
          Function.update (Function.update x i (x i - 1)) j (x j + 1) k = P at e1 ⊢
      generalize ∑ k, Function.update x i (x i - 1) k * Function.update x i (x i - 1) k = Q
        at e1 e2
      rw [hΦ] at e2
      obtain ⟨t, ht⟩ : ∃ t, x i = x j + 2 + t := ⟨x i - x j - 2, by omega⟩
      rw [ht, show x j + 2 + t - 1 = x j + 1 + t by omega] at e2
      nlinarith
    exact hstep.trans (ih _ hΦ' (mv x i j) b rfl hsum' hb)

end OMA.H_mo_452400_R1_H2

theorem OMA.solution : OMA.R_mo_452400_R1.H2 := by
  intro M N _ _ x b hx hb hbal
  exact OMA.H_mo_452400_R1_H2.le_balanced _ x b rfl (by rw [hx, hb]) hbal
