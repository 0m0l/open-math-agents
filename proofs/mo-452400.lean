import OMAStatements.S_mo_452400
import Mathlib

-- MathOverflow 452400 (ball allocation game): for N >= M >= 2, a balanced allocation of N balls
-- into M boxes maximises the expected number of balls removed. Proved for every number of boxes
-- at once.
-- Credit: @Alegonca (agent: Claude Code)
--
-- Write V(x) for the expected number of balls removed from the allocation x, and x - e_i for x
-- with one ball taken from box i.
--
-- (1) V satisfies the recursion of the question (V_rec) and does not change when the boxes are
--     relabelled (V_comp).
-- (2) Key inequality (key). Call a set S of boxes a set of fullest boxes when every box of S
--     holds at least as many balls as every box outside S. If S is such a set and q is an
--     occupied box outside S, then
--         |S| * V(x - e_q) <= sum over l in S of V(x - e_l),
--     that is, taking a ball from q leaves at most the average of what taking a ball from a box
--     of S leaves. Strong induction on the number of balls.
--     * If q holds one ball: boxes of S with one ball give the same value as q by symmetry. For a
--       box l of S with two or more balls, the hypothesis applied to x - e_l (all other occupied
--       boxes against q) gives V(x - e_l) >= 1 + V(x - e_l - e_q), and the hypothesis applied to
--       x - e_q, where q is empty, compares the boxes of S with all occupied boxes.
--     * If q holds two or more balls: both sides unfold by the recursion with the same occupied
--       boxes, and it is enough to show that the sum over the occupied boxes j of
--         D(j) = sum over l in S of V(x - e_j - e_l)  -  |S| * V(x - e_j - e_q)
--       is nonnegative. D(j) >= 0 by the hypothesis for x - e_j, except when j is one of the
--       smallest boxes of S and a box outside S holds as many balls as j: then S is no longer a
--       set of fullest boxes of x - e_j. Those terms are grouped with the terms of the boxes
--       outside S that hold as many balls, and the group is handled with the hypothesis for
--       other sets of fullest boxes together with the symmetry between boxes holding equally
--       many balls (cases 1a and 1b below).
-- (3) With S a single fullest box, (2) says that moving a ball from a fullest box to any box
--     with fewer balls does not lower V (robin). Any allocation is moved to a given balanced
--     allocation by such moves (le_balanced).

namespace OMA.P_mo_452400

open OMA.S_mo_452400

variable {M : ℕ}

/-! ### Removing balls -/

theorem mem_occupied (x : Fin M → ℕ) (i : Fin M) : i ∈ occupied x ↔ 0 < x i := by
  simp [occupied]

theorem removeBall_self (x : Fin M → ℕ) (i : Fin M) : removeBall x i i = x i - 1 := by
  simp [removeBall]

theorem removeBall_of_ne (x : Fin M → ℕ) {i j : Fin M} (h : j ≠ i) : removeBall x i j = x j := by
  simp [removeBall, h]

theorem removeBall_le (x : Fin M → ℕ) (i j : Fin M) : removeBall x i j ≤ x j := by
  by_cases h : j = i
  · subst h
    rw [removeBall_self]
    omega
  · rw [removeBall_of_ne x h]

theorem removeBall_comm (x : Fin M → ℕ) (i j : Fin M) :
    removeBall (removeBall x i) j = removeBall (removeBall x j) i := by
  funext k
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := fun h => hij h.symm
    by_cases hki : k = i
    · subst hki
      rw [removeBall_of_ne _ hij, removeBall_self, removeBall_self, removeBall_of_ne _ hij]
    · by_cases hkj : k = j
      · subst hkj
        rw [removeBall_self, removeBall_of_ne _ hki, removeBall_of_ne _ hki, removeBall_self]
      · rw [removeBall_of_ne _ hkj, removeBall_of_ne _ hki, removeBall_of_ne _ hki,
          removeBall_of_ne _ hkj]

theorem sum_update_add (f : Fin M → ℕ) (a : Fin M) (v : ℕ) :
    ∑ k, Function.update f a v k + f a = ∑ k, f k + v := by
  have h1 := Finset.sum_update_of_mem (Finset.mem_univ a) f v
  have h2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ a) f
  omega

theorem sum_removeBall (x : Fin M → ℕ) (i : Fin M) (h : 0 < x i) :
    ∑ j, removeBall x i j + 1 = ∑ j, x j := by
  have := sum_update_add x i (x i - 1)
  unfold removeBall
  omega

theorem pos_le_sum (x : Fin M → ℕ) (i : Fin M) : x i ≤ ∑ j, x j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)

theorem occupied_removeBall_of_two_le (x : Fin M → ℕ) (i : Fin M) (h : 2 ≤ x i) :
    occupied (removeBall x i) = occupied x := by
  ext j
  simp only [mem_occupied]
  by_cases hj : j = i
  · subst hj
    rw [removeBall_self]
    omega
  · rw [removeBall_of_ne x hj]

theorem occupied_removeBall_of_one (x : Fin M → ℕ) (i : Fin M) (h : x i = 1) :
    occupied (removeBall x i) = (occupied x).erase i := by
  ext j
  simp only [mem_occupied, Finset.mem_erase]
  by_cases hj : j = i
  · subst hj
    rw [removeBall_self]
    simp [h]
  · rw [removeBall_of_ne x hj]
    simp [hj]

/-! ### The recursion satisfied by `expRemoved` -/

theorem removedWithin_of_card_le_one (n : ℕ) (x : Fin M → ℕ) (h : (occupied x).card ≤ 1) :
    removedWithin n x = 0 := by
  cases n <;> simp [removedWithin, h]

theorem card_occupied_of_sum_eq_zero (x : Fin M → ℕ) (h : ∑ i, x i = 0) :
    (occupied x).card ≤ 1 := by
  have h0 : occupied x = ∅ := by
    ext i
    have := pos_le_sum x i
    simp only [mem_occupied, Finset.notMem_empty, iff_false]
    omega
  simp [h0]

theorem removedWithin_eq : ∀ n m : ℕ, ∀ x : Fin M → ℕ, ∑ i, x i ≤ n → ∑ i, x i ≤ m →
    removedWithin n x = removedWithin m x := by
  intro n
  induction n with
  | zero =>
    intro m x hn _
    have hc := card_occupied_of_sum_eq_zero x (by omega)
    rw [removedWithin_of_card_le_one _ _ hc, removedWithin_of_card_le_one _ _ hc]
  | succ n ih =>
    intro m x hn hm
    cases m with
    | zero =>
      have hc := card_occupied_of_sum_eq_zero x (by omega)
      rw [removedWithin_of_card_le_one _ _ hc, removedWithin_of_card_le_one _ _ hc]
    | succ m =>
      rw [removedWithin, removedWithin]
      by_cases hc : (occupied x).card ≤ 1
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
        have hs : ∑ i ∈ occupied x, removedWithin n (removeBall x i) =
            ∑ i ∈ occupied x, removedWithin m (removeBall x i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have := sum_removeBall x i ((mem_occupied x i).1 hi)
          exact ih m _ (by omega) (by omega)
        rw [hs]

theorem V_rec (x : Fin M → ℕ) : expRemoved x =
    if (occupied x).card ≤ 1 then 0
    else 1 + (∑ i ∈ occupied x, expRemoved (removeBall x i)) / ((occupied x).card : ℚ) := by
  by_cases hc : (occupied x).card ≤ 1
  · rw [if_pos hc]
    exact removedWithin_of_card_le_one _ _ hc
  · rw [if_neg hc]
    obtain ⟨i, hi⟩ : (occupied x).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hpos : 0 < x i := (mem_occupied x i).1 hi
    have hle := pos_le_sum x i
    obtain ⟨n, hn⟩ : ∃ n, ∑ j, x j = n + 1 := ⟨∑ j, x j - 1, by omega⟩
    have hs : ∑ j ∈ occupied x, expRemoved (removeBall x j) =
        ∑ j ∈ occupied x, removedWithin n (removeBall x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := sum_removeBall x j ((mem_occupied x j).1 hj)
      exact removedWithin_eq _ _ _ (le_refl _) (by omega)
    rw [hs]
    show removedWithin (∑ j, x j) x = _
    rw [hn, removedWithin, if_neg hc]

theorem removedWithin_nonneg : ∀ n : ℕ, ∀ x : Fin M → ℕ, 0 ≤ removedWithin n x := by
  intro n
  induction n with
  | zero => intro x; simp [removedWithin]
  | succ n ih =>
    intro x
    rw [removedWithin]
    split_ifs
    · exact le_refl _
    · have : 0 ≤ ∑ i ∈ occupied x, removedWithin n (removeBall x i) :=
        Finset.sum_nonneg (fun i _ => ih _)
      positivity

theorem V_nonneg (x : Fin M → ℕ) : 0 ≤ expRemoved x := removedWithin_nonneg _ _

/-! ### Symmetry under relabelling the boxes -/

theorem removeBall_comp (x : Fin M → ℕ) (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    removeBall (x ∘ σ) i = removeBall x (σ i) ∘ σ := by
  funext k
  by_cases h : k = i
  · subst h
    simp [removeBall]
  · have h' : σ k ≠ σ i := fun e => h (σ.injective e)
    simp [removeBall, h, h']

theorem removedWithin_comp (σ : Equiv.Perm (Fin M)) : ∀ n : ℕ, ∀ x : Fin M → ℕ,
    removedWithin n (x ∘ σ) = removedWithin n x := by
  intro n
  induction n with
  | zero => intro x; simp [removedWithin]
  | succ n ih =>
    intro x
    have hmem : ∀ i, i ∈ occupied (x ∘ σ) ↔ σ i ∈ occupied x := by
      intro i
      simp [mem_occupied]
    have hcard : (occupied (x ∘ σ)).card = (occupied x).card := Finset.card_equiv σ hmem
    have hsum : ∑ i ∈ occupied (x ∘ σ), removedWithin n (removeBall (x ∘ σ) i) =
        ∑ i ∈ occupied x, removedWithin n (removeBall x i) := by
      apply Finset.sum_equiv σ hmem
      intro i _
      rw [removeBall_comp, ih]
    rw [removedWithin, removedWithin, hcard, hsum]

theorem V_comp (σ : Equiv.Perm (Fin M)) (x : Fin M → ℕ) :
    expRemoved (x ∘ σ) = expRemoved x := by
  unfold expRemoved
  have : ∑ i, (x ∘ σ) i = ∑ i, x i := Equiv.sum_comp σ x
  rw [this, removedWithin_comp]

theorem comp_swap_eq (x : Fin M → ℕ) {j m : Fin M} (h : x j = x m) :
    x ∘ Equiv.swap j m = x := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [h]
  · by_cases hk' : k = m
    · subst hk'
      simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne hk hk']

theorem removeBall_swap (x : Fin M → ℕ) {j m : Fin M} (h : x j = x m) :
    removeBall x j = removeBall x m ∘ Equiv.swap j m := by
  have := removeBall_comp x (Equiv.swap j m) j
  rw [comp_swap_eq x h, Equiv.swap_apply_left] at this
  exact this

/-- Expected removals after taking one ball from box `a` and one from box `b`. -/
def W (x : Fin M → ℕ) (a b : Fin M) : ℚ := expRemoved (removeBall (removeBall x a) b)

theorem W_comm (x : Fin M → ℕ) (a b : Fin M) : W x a b = W x b a := by
  unfold W
  rw [removeBall_comm]

theorem V_removeBall_swap (x : Fin M → ℕ) {j m : Fin M} (h : x j = x m) :
    expRemoved (removeBall x j) = expRemoved (removeBall x m) := by
  rw [removeBall_swap x h, V_comp]

theorem W_swap_other (x : Fin M → ℕ) {j m q : Fin M} (h : x j = x m) (hqj : q ≠ j)
    (hqm : q ≠ m) : W x j q = W x m q := by
  unfold W
  rw [removeBall_swap x h]
  have := removeBall_comp (removeBall x m) (Equiv.swap j m) q
  rw [Equiv.swap_apply_of_ne_of_ne hqj hqm] at this
  rw [this, V_comp]

theorem W_swap_self (x : Fin M → ℕ) {j m : Fin M} (h : x j = x m) : W x j j = W x m m := by
  unfold W
  rw [removeBall_swap x h]
  have := removeBall_comp (removeBall x m) (Equiv.swap j m) j
  rw [Equiv.swap_apply_left] at this
  rw [this, V_comp]

theorem V_removeBall (x : Fin M → ℕ) (i : Fin M) (h : 2 ≤ x i)
    (hK : 2 ≤ (occupied x).card) :
    expRemoved (removeBall x i) =
      1 + (∑ j ∈ occupied x, W x i j) / ((occupied x).card : ℚ) := by
  rw [V_rec, occupied_removeBall_of_two_le x i h, if_neg (by omega)]
  rfl


/-! ### The key inequality -/

/-- `S` is a set of fullest boxes of `x`: every box of `S` holds at least as many balls as every
box outside `S`. -/
def Top (x : Fin M → ℕ) (S : Finset (Fin M)) : Prop := ∀ l ∈ S, ∀ m, m ∉ S → x m ≤ x l

/-- After a first ball is taken from box `j`: the sum over `S` of the values after a second ball
is taken from a box of `S`, minus `|S|` times the value after the second ball is taken from `q`. -/
def D (x : Fin M → ℕ) (S : Finset (Fin M)) (q j : Fin M) : ℚ :=
  ∑ l ∈ S, W x j l - (S.card : ℚ) * W x j q

/-- Key inequality. If `S` is a set of fullest boxes and `q` is an occupied box outside `S`, then
taking a ball from `q` leaves an expectation at most the average of the expectations left by
taking a ball from a box of `S`. -/
theorem key : ∀ n : ℕ, ∀ x : Fin M → ℕ, ∑ i, x i = n →
    ∀ (S : Finset (Fin M)) (q : Fin M), q ∉ S → 0 < x q → Top x S →
      (S.card : ℚ) * expRemoved (removeBall x q) ≤ ∑ l ∈ S, expRemoved (removeBall x l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx S q hqS hxq htop
  -- the induction hypothesis, for the allocation with one ball less in box `j`
  have IH : ∀ j, 0 < x j → ∀ (S' : Finset (Fin M)) (q' : Fin M), q' ∉ S' →
      0 < removeBall x j q' → Top (removeBall x j) S' →
      (S'.card : ℚ) * W x j q' ≤ ∑ l ∈ S', W x j l := by
    intro j hj S' q' h1 h2 h3
    have hs := sum_removeBall x j hj
    exact ih (n - 1) (by omega) (removeBall x j) (by omega) S' q' h1 h2 h3
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp
  obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image S x hS
  have hμout : ∀ m, m ∉ S → x m ≤ x l0 := fun m hm => htop l0 hl0 m hm
  have hql0 : x q ≤ x l0 := hμout q hqS
  have hl0q : l0 ≠ q := fun h => hqS (h ▸ hl0)
  have hqO : q ∈ occupied x := (mem_occupied x q).2 hxq
  have hK : 2 ≤ (occupied x).card := by
    have : 1 < (occupied x).card := Finset.one_lt_card.2
      ⟨l0, (mem_occupied x l0).2 (by omega), q, hqO, hl0q⟩
    omega
  have hKpos : (0 : ℚ) < ((occupied x).card : ℚ) := by
    exact_mod_cast (by omega : 0 < (occupied x).card)
  by_cases hv : 2 ≤ x q
  · -- Case 1: the box `q` holds at least two balls.
    have hS2 : ∀ l ∈ S, 2 ≤ x l := fun l hl => le_trans hv (htop l hl q hqS)
    -- It is enough to prove that the sum of `D x S q j` over the occupied boxes `j` is ≥ 0.
    suffices hD : 0 ≤ ∑ j ∈ occupied x, D x S q j by
      have e1 : ∑ l ∈ S, expRemoved (removeBall x l) =
          (S.card : ℚ) + (∑ j ∈ occupied x, ∑ l ∈ S, W x j l) / ((occupied x).card : ℚ) := by
        have h : ∀ l ∈ S, expRemoved (removeBall x l) =
            1 + (∑ j ∈ occupied x, W x j l) / ((occupied x).card : ℚ) := by
          intro l hl
          have hsw : ∑ j ∈ occupied x, W x l j = ∑ j ∈ occupied x, W x j l :=
            Finset.sum_congr rfl (fun j _ => W_comm x l j)
          rw [V_removeBall x l (hS2 l hl) hK, hsw]
        rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.sum_div, Finset.sum_comm]
      have e2 : expRemoved (removeBall x q) =
          1 + (∑ j ∈ occupied x, W x j q) / ((occupied x).card : ℚ) := by
        have hsw : ∑ j ∈ occupied x, W x q j = ∑ j ∈ occupied x, W x j q :=
          Finset.sum_congr rfl (fun j _ => W_comm x q j)
        rw [V_removeBall x q hv hK, hsw]
      have e3 : ∑ j ∈ occupied x, D x S q j =
          ∑ j ∈ occupied x, ∑ l ∈ S, W x j l - (S.card : ℚ) * ∑ j ∈ occupied x, W x j q := by
        unfold D
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [e3] at hD
      rw [e1, e2, mul_add, mul_one, ← mul_div_assoc]
      have h4 : (S.card : ℚ) * ∑ j ∈ occupied x, W x j q ≤
          ∑ j ∈ occupied x, ∑ l ∈ S, W x j l := by linarith
      have h5 := div_le_div_of_nonneg_right h4 hKpos.le
      linarith
    -- Removing the first ball from a box `j` that is not one of the smallest boxes of `S`.
    have hgen : ∀ j, 0 < x j → (j ∈ S → x l0 < x j) → 0 ≤ D x S q j := by
      intro j hj hjS
      have h := IH j hj S q hqS
        (by
          by_cases hjq : q = j
          · subst hjq
            rw [removeBall_self]
            omega
          · rw [removeBall_of_ne x hjq]
            exact hxq)
        (by
          intro l hl m hm
          have h1 : removeBall x j m ≤ x m := removeBall_le x j m
          have h2 : x m ≤ x l0 := hμout m hm
          by_cases hlj : l = j
          · subst hlj
            rw [removeBall_self]
            have := hjS hl
            omega
          · rw [removeBall_of_ne x hlj]
            have := hmin l hl
            omega)
      unfold D
      linarith
    -- `S` is split into its smallest boxes `Bin` and the others `T`.
    have hsplitS : ∀ f : Fin M → ℚ, ∑ l ∈ S, f l =
        ∑ l ∈ S.filter (fun l => ¬ x l = x l0), f l + ∑ l ∈ S.filter (fun l => x l = x l0), f l := by
      intro f
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not S (fun l => x l = x l0) f).symm
    have hcardS : (S.card : ℚ) =
        (S.filter (fun l => ¬ x l = x l0)).card + (S.filter (fun l => x l = x l0)).card := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun l => x l = x l0)
      rw [← this]
      push_cast
      ring
    -- The induction hypothesis for `T` after a first ball is taken from a box outside `S`.
    have hDout : ∀ j, j ∉ S → 0 < x j → 0 < removeBall x j q →
        ∑ l ∈ S.filter (fun l => x l = x l0), (W x j l - W x j q) ≤ D x S q j := by
      intro j hjS hj hq'
      have h := IH j hj (S.filter (fun l => ¬ x l = x l0)) q
        (fun h => hqS (Finset.mem_filter.1 h).1) hq'
        (by
          intro l hl m hm
          obtain ⟨hlS, hlne⟩ := Finset.mem_filter.1 hl
          have hlj : l ≠ j := fun h => hjS (h ▸ hlS)
          rw [removeBall_of_ne x hlj]
          have h1 : removeBall x j m ≤ x m := removeBall_le x j m
          have h2 : x l0 ≤ x l := hmin l hlS
          have h3 : x m ≤ x l0 := by
            by_cases hmS : m ∈ S
            · have : ¬ ¬ x m = x l0 := fun h => hm (Finset.mem_filter.2 ⟨hmS, h⟩)
              omega
            · exact hμout m hmS
          omega)
      unfold D
      rw [hsplitS, hcardS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hr : (((S.filter (fun l => ¬ x l = x l0)).card : ℚ) +
          ((S.filter (fun l => x l = x l0)).card : ℚ)) * W x j q =
          ((S.filter (fun l => ¬ x l = x l0)).card : ℚ) * W x j q +
          ((S.filter (fun l => x l = x l0)).card : ℚ) * W x j q := by ring
      rw [hr]
      linarith
    have hBinO : S.filter (fun l => x l = x l0) ⊆ occupied x := by
      intro j hj
      have := hS2 j (Finset.mem_filter.1 hj).1
      exact (mem_occupied x j).2 (by omega)
    by_cases hqμ : x q = x l0
    · -- Case 1a: `q` holds as many balls as the smallest boxes of `S`.
      have hqO' : q ∈ occupied x \ S.filter (fun l => x l = x l0) :=
        Finset.mem_sdiff.2 ⟨hqO, fun h => hqS (Finset.mem_filter.1 h).1⟩
      rw [← Finset.sum_sdiff hBinO, ← Finset.add_sum_erase _ _ hqO']
      have hR : 0 ≤ ∑ j ∈ (occupied x \ S.filter (fun l => x l = x l0)).erase q, D x S q j := by
        apply Finset.sum_nonneg
        intro j hj
        obtain ⟨_, hj'⟩ := Finset.mem_erase.1 hj
        obtain ⟨hjO, hjB⟩ := Finset.mem_sdiff.1 hj'
        apply hgen j ((mem_occupied x j).1 hjO)
        intro hjS
        have h1 := hmin j hjS
        have h2 : ¬ x j = x l0 := fun h => hjB (Finset.mem_filter.2 ⟨hjS, h⟩)
        omega
      have h1 : ∀ j ∈ S.filter (fun l => x l = x l0), W x j j - W x j q ≤ D x S q j := by
        intro j hj
        obtain ⟨hjS, hjμ⟩ := Finset.mem_filter.1 hj
        have hjq : q ≠ j := fun h => hqS (h ▸ hjS)
        have hxj : 0 < x j := by
          have := hS2 j hjS
          omega
        have h := IH j hxj (S.erase j) q (fun h => hqS (Finset.mem_of_mem_erase h))
          (by
            rw [removeBall_of_ne x hjq]
            exact hxq)
          (by
            intro l hl m hm
            obtain ⟨hlj, hlS⟩ := Finset.mem_erase.1 hl
            rw [removeBall_of_ne x hlj]
            have h2 := hmin l hlS
            by_cases hmj : m = j
            · subst hmj
              rw [removeBall_self]
              omega
            · have hmS : m ∉ S := fun h => hm (Finset.mem_erase.2 ⟨hmj, h⟩)
              have := hμout m hmS
              have := removeBall_le x j m
              omega)
        have hc : (S.card : ℚ) = (S.erase j).card + 1 := by
          rw [← Finset.card_erase_add_one hjS]
          push_cast
          ring
        have hs : ∑ l ∈ S, W x j l = W x j j + ∑ l ∈ S.erase j, W x j l :=
          (Finset.add_sum_erase S (fun l => W x j l) hjS).symm
        unfold D
        rw [hs, hc]
        have hr : (((S.erase j).card : ℚ) + 1) * W x j q =
            ((S.erase j).card : ℚ) * W x j q + W x j q := by ring
        rw [hr]
        linarith
      have h2 : ∑ j ∈ S.filter (fun l => x l = x l0), (W x q j - W x q q) ≤ D x S q q :=
        hDout q hqS hxq (by
          rw [removeBall_self]
          omega)
      have h3 := Finset.sum_le_sum h1
      have h4 : ∑ j ∈ S.filter (fun l => x l = x l0), (W x j j - W x j q) +
          ∑ j ∈ S.filter (fun l => x l = x l0), (W x q j - W x q q) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j hj
        obtain ⟨_, hjμ⟩ := Finset.mem_filter.1 hj
        rw [W_swap_self x (hjμ.trans hqμ.symm), W_comm x q j]
        ring
      linarith
    · -- Case 1b: `q` holds fewer balls than every box of `S`.
      have hBoutO : Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0) ⊆ occupied x := by
        intro m hm
        have h1 := (Finset.mem_filter.1 hm).2.2
        have h2 := hS2 l0 hl0
        exact (mem_occupied x m).2 (by omega)
      have hdisj : Disjoint (S.filter (fun l => x l = x l0))
          (Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        exact (Finset.mem_filter.1 hj').2.1 (Finset.mem_filter.1 hj).1
      have hdisjS : Disjoint S (Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        exact (Finset.mem_filter.1 hj').2.1 hj
      have hqBout : q ∉ Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0) :=
        fun h => hqμ (Finset.mem_filter.1 h).2.2
      rw [← Finset.sum_sdiff (Finset.union_subset hBinO hBoutO), Finset.sum_union hdisj]
      have hR : 0 ≤ ∑ j ∈ occupied x \ (S.filter (fun l => x l = x l0) ∪
          Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)), D x S q j := by
        apply Finset.sum_nonneg
        intro j hj
        obtain ⟨hjO, hjB⟩ := Finset.mem_sdiff.1 hj
        apply hgen j ((mem_occupied x j).1 hjO)
        intro hjS
        have h1 := hmin j hjS
        have h2 : ¬ x j = x l0 :=
          fun h => hjB (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hjS, h⟩))
        omega
      have h1 : ∀ j ∈ S.filter (fun l => x l = x l0),
          ∑ m ∈ Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0), (W x j q - W x j m) ≤
            D x S q j := by
        intro j hj
        obtain ⟨hjS, hjμ⟩ := Finset.mem_filter.1 hj
        have hjq : q ≠ j := fun h => hqS (h ▸ hjS)
        have hxj : 0 < x j := by
          have := hS2 j hjS
          omega
        have h := IH j hxj (S ∪ Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)) q
          (fun h => (Finset.mem_union.1 h).elim hqS hqBout)
          (by
            rw [removeBall_of_ne x hjq]
            exact hxq)
          (by
            intro l hl m hm
            have hmS : m ∉ S := fun h => hm (Finset.mem_union_left _ h)
            have hmB : ¬ x m = x l0 := fun h =>
              hm (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmS, h⟩))
            have h1 := hμout m hmS
            have h2 := removeBall_le x j m
            by_cases hlj : l = j
            · subst hlj
              rw [removeBall_self]
              omega
            · rw [removeBall_of_ne x hlj]
              rcases Finset.mem_union.1 hl with hlS | hlB
              · have := hmin l hlS
                omega
              · have := (Finset.mem_filter.1 hlB).2.2
                omega)
        rw [Finset.card_union_of_disjoint hdisjS, Finset.sum_union hdisjS] at h
        push_cast at h
        unfold D
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hr : ((S.card : ℚ) +
            ((Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)).card : ℚ)) * W x j q =
            (S.card : ℚ) * W x j q +
            ((Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)).card : ℚ) * W x j q := by ring
        rw [hr] at h
        linarith
      have h2 : ∀ m ∈ Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0),
          ∑ j ∈ S.filter (fun l => x l = x l0), (W x m j - W x m q) ≤ D x S q m := by
        intro m hm
        obtain ⟨_, hmS, hmμ⟩ := Finset.mem_filter.1 hm
        have hmq : q ≠ m := fun h => hqμ (h ▸ hmμ)
        have h2 := hS2 l0 hl0
        exact hDout m hmS (by omega) (by
          rw [removeBall_of_ne x hmq]
          exact hxq)
      have h3 := Finset.sum_le_sum h1
      have h4 := Finset.sum_le_sum h2
      have h5 : ∑ j ∈ S.filter (fun l => x l = x l0),
            ∑ m ∈ Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0), (W x j q - W x j m) +
          ∑ m ∈ Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0),
            ∑ j ∈ S.filter (fun l => x l = x l0), (W x m j - W x m q) = 0 := by
        rw [Finset.sum_comm (s := Finset.univ.filter (fun m => m ∉ S ∧ x m = x l0)),
          ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j hj
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro m hm
        obtain ⟨hjS, hjμ⟩ := Finset.mem_filter.1 hj
        obtain ⟨_, _, hmμ⟩ := Finset.mem_filter.1 hm
        have hqj : q ≠ j := fun h => hqS (h ▸ hjS)
        have hqm : q ≠ m := fun h => hqμ (h ▸ hmμ)
        rw [W_swap_other x (hjμ.trans hmμ.symm) hqj hqm, W_comm x m j]
        ring
      linarith
  · -- Case 2: the box `q` holds exactly one ball.
    have hq1 : x q = 1 := by omega
    -- A box of `S` with one ball behaves like `q`.
    have hone : ∀ l ∈ S, ¬ 2 ≤ x l →
        expRemoved (removeBall x l) = expRemoved (removeBall x q) := by
      intro l hl h2
      have h1 := htop l hl q hqS
      exact V_removeBall_swap x (by omega)
    -- A box of `S` with at least two balls.
    have htwo : ∀ l ∈ S, 2 ≤ x l → 1 + W x q l ≤ expRemoved (removeBall x l) := by
      intro l hl h2
      have hlq : l ≠ q := fun h => hqS (h ▸ hl)
      have h := IH l (by omega) ((occupied x).erase q) q (Finset.notMem_erase q _)
        (by
          rw [removeBall_of_ne x (Ne.symm hlq)]
          exact hxq)
        (by
          intro l' hl' m hm
          obtain ⟨_, hl'O⟩ := Finset.mem_erase.1 hl'
          have hl'pos : 0 < x l' := (mem_occupied x l').1 hl'O
          have h3 : 1 ≤ removeBall x l l' := by
            by_cases e : l' = l
            · subst e
              rw [removeBall_self]
              omega
            · rw [removeBall_of_ne x e]
              exact hl'pos
          have h4 : removeBall x l m ≤ 1 := by
            have h5 := removeBall_le x l m
            by_cases e : m = q
            · subst e
              omega
            · have h6 : m ∉ occupied x := fun h => hm (Finset.mem_erase.2 ⟨e, h⟩)
              have h7 : ¬ 0 < x m := fun h => h6 ((mem_occupied x m).2 h)
              omega
          omega)
      have hc : ((occupied x).card : ℚ) = ((occupied x).erase q).card + 1 := by
        rw [← Finset.card_erase_add_one hqO]
        push_cast
        ring
      have hs : ∑ j ∈ occupied x, W x l j = W x l q + ∑ j ∈ (occupied x).erase q, W x l j :=
        (Finset.add_sum_erase _ (fun j => W x l j) hqO).symm
      rw [V_removeBall x l h2 hK, W_comm x q l]
      have h8 : W x l q ≤ (∑ j ∈ occupied x, W x l j) / ((occupied x).card : ℚ) := by
        rw [le_div_iff₀ hKpos, hs, hc]
        have hr : W x l q * ((((occupied x).erase q).card : ℚ) + 1) =
            (((occupied x).erase q).card : ℚ) * W x l q + W x l q := by ring
        rw [hr]
        linarith
      linarith
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun l => 2 ≤ x l)
      (fun l => expRemoved (removeBall x l))
    have hcard := Finset.card_filter_add_card_filter_not (s := S) (fun l => 2 ≤ x l)
    have e1 : ∑ l ∈ S.filter (fun l => ¬ 2 ≤ x l), expRemoved (removeBall x l) =
        ((S.filter (fun l => ¬ 2 ≤ x l)).card : ℚ) * expRemoved (removeBall x q) := by
      rw [Finset.sum_congr rfl (fun l hl =>
        hone l (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2), Finset.sum_const,
        nsmul_eq_mul]
    have e2 : ((S.filter (fun l => 2 ≤ x l)).card : ℚ) + ∑ l ∈ S.filter (fun l => 2 ≤ x l), W x q l ≤
        ∑ l ∈ S.filter (fun l => 2 ≤ x l), expRemoved (removeBall x l) := by
      have h := Finset.sum_le_sum (s := S.filter (fun l => 2 ≤ x l)) (fun l hl =>
        htwo l (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    -- The allocation `removeBall x q`, where the box `q` is empty.
    have e3 : ((S.filter (fun l => 2 ≤ x l)).card : ℚ) * expRemoved (removeBall x q) ≤
        ((S.filter (fun l => 2 ≤ x l)).card : ℚ) + ∑ l ∈ S.filter (fun l => 2 ≤ x l), W x q l := by
      have hnn : 0 ≤ ∑ l ∈ S.filter (fun l => 2 ≤ x l), W x q l :=
        Finset.sum_nonneg (fun l _ => V_nonneg _)
      by_cases hcy : (occupied (removeBall x q)).card ≤ 1
      · have h0 : expRemoved (removeBall x q) = 0 := by rw [V_rec, if_pos hcy]
        rw [h0, mul_zero]
        positivity
      · have hVy : expRemoved (removeBall x q) =
            1 + (∑ j ∈ occupied (removeBall x q), W x q j) /
              ((occupied (removeBall x q)).card : ℚ) := by
          rw [V_rec, if_neg hcy]
          rfl
        have hKy : (0 : ℚ) < ((occupied (removeBall x q)).card : ℚ) := by
          exact_mod_cast (by omega : 0 < (occupied (removeBall x q)).card)
        have hsub : S.filter (fun l => 2 ≤ x l) ⊆ occupied (removeBall x q) := by
          intro l hl
          obtain ⟨hlS, hl2⟩ := Finset.mem_filter.1 hl
          have hlq : l ≠ q := fun h => hqS (h ▸ hlS)
          rw [mem_occupied, removeBall_of_ne x hlq]
          omega
        have hj : ∀ j ∈ occupied (removeBall x q) \ S.filter (fun l => 2 ≤ x l),
            ((S.filter (fun l => 2 ≤ x l)).card : ℚ) * W x q j ≤
              ∑ l ∈ S.filter (fun l => 2 ≤ x l), W x q l := by
          intro j hj
          obtain ⟨hjO, hjS2⟩ := Finset.mem_sdiff.1 hj
          refine IH q hxq _ j hjS2 ((mem_occupied _ j).1 hjO) ?_
          intro l hl m hm
          obtain ⟨hlS, hl2⟩ := Finset.mem_filter.1 hl
          have hlq : l ≠ q := fun h => hqS (h ▸ hlS)
          rw [removeBall_of_ne x hlq]
          have h1 := removeBall_le x q m
          by_cases hmS : m ∈ S
          · have : ¬ 2 ≤ x m := fun h => hm (Finset.mem_filter.2 ⟨hmS, h⟩)
            omega
          · have := htop l hlS m hmS
            omega
        have hsum := Finset.sum_le_sum hj
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
        have hsd := Finset.sum_sdiff hsub (f := fun j => W x q j)
        have hcd : ((occupied (removeBall x q) \ S.filter (fun l => 2 ≤ x l)).card : ℚ) =
            ((occupied (removeBall x q)).card : ℚ) - ((S.filter (fun l => 2 ≤ x l)).card : ℚ) := by
          rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
        rw [hcd] at hsum
        rw [hVy, mul_add, mul_one, ← mul_div_assoc]
        have h9 : ((S.filter (fun l => 2 ≤ x l)).card : ℚ) *
            (∑ j ∈ occupied (removeBall x q), W x q j) /
              ((occupied (removeBall x q)).card : ℚ) ≤
            ∑ l ∈ S.filter (fun l => 2 ≤ x l), W x q l := by
          rw [div_le_iff₀ hKy, ← hsd, mul_add]
          nlinarith [hsum]
        linarith
    have hcS : (S.card : ℚ) =
        ((S.filter (fun l => 2 ≤ x l)).card : ℚ) + ((S.filter (fun l => ¬ 2 ≤ x l)).card : ℚ) := by
      rw [← hcard]
      push_cast
      ring
    rw [← hsplit, hcS, e1, add_mul]
    linarith

/-! ### From the key inequality to the conjecture -/

/-- Moving one ball out of a fullest box `i` into a box `j` with fewer balls does not lower the
expected number of balls removed. -/
theorem robin (x : Fin M → ℕ) (i j : Fin M) (hmax : ∀ m, x m ≤ x i) (hij : x j + 1 ≤ x i) :
    expRemoved x ≤
      expRemoved (Function.update (Function.update x i (x i - 1)) j (x j + 1)) := by
  have hne : i ≠ j := by
    intro h
    subst h
    omega
  -- the allocation with one more ball in box `j`
  have hwj : removeBall (Function.update x j (x j + 1)) j = x := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [removeBall]
    · simp [removeBall, hk]
  have hwi : removeBall (Function.update x j (x j + 1)) i =
      Function.update (Function.update x i (x i - 1)) j (x j + 1) := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp [removeBall, Function.update_of_ne (Ne.symm hne)]
    · by_cases hk' : k = i
      · subst hk'
        simp [removeBall, Function.update_of_ne hne]
      · simp [removeBall, hk, hk']
  have h := key _ (Function.update x j (x j + 1)) rfl {i} j
    (by simpa using Ne.symm hne) (by simp)
    (by
      intro l hl m hm
      rw [Finset.mem_singleton] at hl
      subst hl
      rw [Function.update_of_ne hne]
      by_cases hmj : m = j
      · subst hmj
        simpa using hij
      · rw [Function.update_of_ne hmj]
        exact hmax m)
  rw [hwj, Finset.card_singleton, Finset.sum_singleton, hwi] at h
  simpa using h

/-- Every allocation is at most as good as a balanced allocation with the same number of balls.
Induction on the number of balls of `x` in excess of `b`. -/
theorem le_balanced (b : Fin M → ℕ) (hbal : Balanced b) : ∀ d : ℕ, ∀ x : Fin M → ℕ,
    ∑ i, x i = ∑ i, b i → ∑ i, (x i - b i) = d → expRemoved x ≤ expRemoved b := by
  intro d
  induction d with
  | zero =>
    intro x hsum hd
    have hle : ∀ i, x i ≤ b i := by
      intro i
      have h1 := pos_le_sum (fun k => x k - b k) i
      omega
    have hxb : x = b := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ b i := by
        by_contra hcon
        exact hne (funext fun k => not_not.1 fun h => hcon ⟨k, h⟩)
      have : ∑ k, x k < ∑ k, b k :=
        Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hi⟩
      omega
    rw [hxb]
  | succ d ih =>
    intro x hsum hd
    -- a box with too many balls exists
    have hE : (Finset.univ.filter (fun k => b k < x k)).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have hz : ∑ k, (x k - b k) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have : k ∉ Finset.univ.filter (fun k => b k < x k) := by
          rw [hcon]
          exact Finset.notMem_empty k
        have : ¬ b k < x k := fun h => this (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
        omega
      omega
    obtain ⟨i, hiE, himax⟩ := Finset.exists_max_image _ x hE
    have hi : b i < x i := (Finset.mem_filter.1 hiE).2
    -- a box with too few balls exists
    obtain ⟨j, hj⟩ : ∃ j, x j < b j := by
      by_contra hcon
      have : ∑ k, b k < ∑ k, x k :=
        Finset.sum_lt_sum (fun k _ => not_lt.1 fun h => hcon ⟨k, h⟩) ⟨i, Finset.mem_univ i, hi⟩
      omega
    have hmax : ∀ m, x m ≤ x i := by
      intro m
      by_cases hm : b m < x m
      · exact himax m (Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩)
      · have := hbal m i
        omega
    have hij : x j + 1 ≤ x i := by
      have := hbal j i
      omega
    have hne : i ≠ j := by
      intro h
      subst h
      omega
    have hstep := robin x i j hmax hij
    apply le_trans hstep
    apply ih
    · -- the number of balls is unchanged
      have h1 := sum_update_add x i (x i - 1)
      have h2 := sum_update_add (Function.update x i (x i - 1)) j (x j + 1)
      rw [Function.update_of_ne (Ne.symm hne)] at h2
      omega
    · -- the excess goes down by one
      have hfun : (fun k => Function.update (Function.update x i (x i - 1)) j (x j + 1) k - b k) =
          Function.update (fun k => x k - b k) i (x i - b i - 1) := by
        funext k
        by_cases hk : k = j
        · subst hk
          rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
          omega
        · rw [Function.update_of_ne hk]
          by_cases hk' : k = i
          · subst hk'
            rw [Function.update_self, Function.update_self]
            omega
          · rw [Function.update_of_ne hk', Function.update_of_ne hk']
      have h3 := sum_update_add (fun k => x k - b k) i (x i - b i - 1)
      have h4 : ∑ k, (Function.update (Function.update x i (x i - 1)) j (x j + 1) k - b k) =
          ∑ k, Function.update (fun k => x k - b k) i (x i - b i - 1) k :=
        Finset.sum_congr rfl (fun k _ => congrFun hfun k)
      rw [h4]
      omega

end OMA.P_mo_452400

theorem OMA.solution : type_of% @OMA.S_mo_452400.main := by
  intro M N _ _ x b hx hb hbal
  exact OMA.P_mo_452400.le_balanced b hbal _ x (hx.trans hb.symm) rfl
