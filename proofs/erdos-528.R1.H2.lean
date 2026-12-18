import OMAReductions.R_erdos_528_R1

-- Step erdos-528.R1.H2: k^n ≤ f(n, k), since the k^n walks using only the positive unit steps
-- are self-avoiding (the coordinate sum after i steps is i) and distinct; and
-- f(n + 1, k) ≤ 2k (2k - 1)^n, since a self-avoiding walk never steps straight back, so it is
-- encoded injectively by its first unit step and, for each later step, its index among the
-- 2k - 1 unit steps other than the reverse of the previous one.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_erdos_528_R1_H2

open OMA.S_erdos_528

/-- The `2 k` unit steps `± e_j` of `ℤ^k`. -/
def S (k : ℕ) : Finset (Fin k → ℤ) :=
  (Finset.univ : Finset (Fin k × Bool)).image
    (fun p => if p.2 then Pi.single p.1 1 else -Pi.single p.1 1)

lemma card_S (k : ℕ) : (S k).card ≤ 2 * k := by
  unfold S
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

lemma sum_abs_single {k : ℕ} (j : Fin k) (c : ℤ) : ∑ x, |Pi.single j c x| = |c| := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- A vector of `ℓ¹` norm one in `ℤ^k` is a unit step. -/
lemma mem_S {k : ℕ} {v : Fin k → ℤ} (hv : ∑ j, |v j| = 1) : v ∈ S k := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hv
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => |v i|) (Finset.mem_univ j)
  rw [hv] at hsplit
  have h1 : 1 ≤ |v j| := Int.one_le_abs hj
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, |v i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hvj : |v j| = 1 := by omega
  have hzero : ∑ i ∈ Finset.univ.erase j, |v i| = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)] at hzero
  have hv' : ∀ c, v j = c → v = Pi.single j c := by
    intro c hc
    funext i
    by_cases hij : i = j
    · subst hij; simp [hc]
    · have := hzero i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)
      rw [abs_eq_zero] at this
      rw [this, Pi.single_eq_of_ne hij]
  unfold S
  rw [Finset.mem_image]
  rcases (abs_eq (zero_le_one' ℤ)).1 hvj with h | h
  · refine ⟨(j, true), Finset.mem_univ _, ?_⟩
    rw [hv' 1 h]
    simp
  · refine ⟨(j, false), Finset.mem_univ _, ?_⟩
    rw [hv' (-1) h]
    simp [Pi.single_neg]

lemma sum_abs_of_mem {k : ℕ} {v : Fin k → ℤ} (hv : v ∈ S k) : ∑ j, |v j| = 1 := by
  unfold S at hv
  obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.1 hv
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [← Pi.single_neg, sum_abs_single]
    simp
  · simp only [if_true]
    rw [sum_abs_single]
    simp

lemma neg_mem_S {k : ℕ} {v : Fin k → ℤ} (hv : v ∈ S k) : -v ∈ S k :=
  mem_S (by simpa [abs_neg] using sum_abs_of_mem hv)

lemma saw_zero {n k : ℕ} {w : Fin (n + 1) → Fin k → ℤ} (h : IsSelfAvoidingWalk n k w) :
    w 0 = 0 := by
  unfold IsSelfAvoidingWalk at h; exact h.1

lemma saw_step {n k : ℕ} {w : Fin (n + 1) → Fin k → ℤ} (h : IsSelfAvoidingWalk n k w)
    (i : Fin n) : ∑ j, |w i.succ j - w i.castSucc j| = 1 := by
  unfold IsSelfAvoidingWalk at h; exact h.2.1 i

lemma saw_inj {n k : ℕ} {w : Fin (n + 1) → Fin k → ℤ} (h : IsSelfAvoidingWalk n k w) :
    Function.Injective w := by
  unfold IsSelfAvoidingWalk at h; exact h.2.2

/-- The steps of a walk. -/
def stepsOf {n k : ℕ} (w : Fin (n + 1) → Fin k → ℤ) : Fin n → Fin k → ℤ :=
  fun t => w t.succ - w t.castSucc

lemma step_mem {n k : ℕ} {w : Fin (n + 1) → Fin k → ℤ} (h : IsSelfAvoidingWalk n k w)
    (t : Fin n) : stepsOf w t ∈ S k :=
  mem_S (saw_step h t)

/-- A walk is determined by its start and its steps. -/
lemma walk_ext {n k : ℕ} {w w' : Fin (n + 1) → Fin k → ℤ} (h0 : w 0 = w' 0)
    (h : ∀ t : Fin n, stepsOf w t = stepsOf w' t) : w = w' := by
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ t ih =>
    have ht := h t
    unfold stepsOf at ht
    calc w t.succ = (w t.succ - w t.castSucc) + w t.castSucc := by abel
      _ = (w' t.succ - w' t.castSucc) + w' t.castSucc := by rw [ht, ih]
      _ = w' t.succ := by abel

lemma finite_saw (n k : ℕ) : Finite {w : Fin (n + 1) → Fin k → ℤ // IsSelfAvoidingWalk n k w} := by
  have hS : Set.Finite {d : Fin n → Fin k → ℤ | ∀ t, d t ∈ S k} := by
    have : {d : Fin n → Fin k → ℤ | ∀ t, d t ∈ S k} =
        Set.pi Set.univ (fun _ => (S k : Set (Fin k → ℤ))) := by
      ext d; simp
    rw [this]
    exact Set.Finite.pi (fun _ => Finset.finite_toSet _)
  have := hS.to_subtype
  refine Finite.of_injective
    (fun w : {w : Fin (n + 1) → Fin k → ℤ // IsSelfAvoidingWalk n k w} =>
      (⟨stepsOf w.1, fun t => step_mem w.2 t⟩ : {d : Fin n → Fin k → ℤ | ∀ t, d t ∈ S k})) ?_
  intro a b hab
  have h' : stepsOf a.1 = stepsOf b.1 := congrArg Subtype.val hab
  exact Subtype.ext (walk_ext ((saw_zero a.2).trans (saw_zero b.2).symm) (fun t => congrFun h' t))

lemma card_eq_f (n k : ℕ) :
    Nat.card {w : Fin (n + 1) → Fin k → ℤ // IsSelfAvoidingWalk n k w} = f n k := by
  rw [f, ← Nat.card_coe_set_eq]
  rfl

/-! ### Lower bound: walks with positive steps only -/

/-- The walk whose `t`-th step is `+e_{s t}`. -/
def lowerWalk {n k : ℕ} (s : Fin n → Fin k) : Fin (n + 1) → Fin k → ℤ :=
  fun i => ∑ t : Fin n, if t.val < i.val then Pi.single (s t) 1 else 0

lemma lowerWalk_zero {n k : ℕ} (s : Fin n → Fin k) : lowerWalk s 0 = 0 := by
  unfold lowerWalk; simp

lemma lowerWalk_step {n k : ℕ} (s : Fin n → Fin k) (i : Fin n) :
    lowerWalk s i.succ - lowerWalk s i.castSucc = Pi.single (s i) 1 := by
  unfold lowerWalk
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro t _ hti
    have hne : t.val ≠ i.val := fun h => hti (Fin.ext h)
    have e1 : (i.succ : ℕ) = i + 1 := Fin.val_succ i
    have e2 : (i.castSucc : ℕ) = i := Fin.val_castSucc i
    split_ifs with h1 h2 h2
    · simp
    · omega
    · omega
    · simp
  · simp

lemma lowerWalk_sum {n k : ℕ} (s : Fin n → Fin k) (i : Fin (n + 1)) :
    ∑ j, lowerWalk s i j = (i.val : ℤ) := by
  induction i using Fin.induction with
  | zero => simp [lowerWalk_zero]
  | succ t ih =>
    have hstep := lowerWalk_step s t
    have h2 : lowerWalk s t.succ = lowerWalk s t.castSucc + Pi.single (s t) 1 := by
      rw [← hstep]; abel
    rw [h2]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih]
    simp

lemma lowerWalk_saw {n k : ℕ} (s : Fin n → Fin k) : IsSelfAvoidingWalk n k (lowerWalk s) := by
  refine ⟨lowerWalk_zero s, fun i => ?_, fun a b hab => ?_⟩
  · have h := lowerWalk_step s i
    calc ∑ j, |lowerWalk s i.succ j - lowerWalk s i.castSucc j|
        = ∑ j, |Pi.single (s i) (1 : ℤ) j| := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← h]; rfl
      _ = 1 := by rw [sum_abs_single]; simp
  · have ha := lowerWalk_sum s a
    rw [hab, lowerWalk_sum] at ha
    exact Fin.ext (by exact_mod_cast ha.symm)

lemma lowerWalk_inj {n k : ℕ} : Function.Injective (lowerWalk (n := n) (k := k)) := by
  intro s s' h
  funext t
  have hs := lowerWalk_step s t
  rw [h, lowerWalk_step] at hs
  by_contra hne
  have := congrFun hs (s t)
  rw [Pi.single_eq_of_ne hne, Pi.single_eq_same] at this
  exact zero_ne_one this

lemma lower (n k : ℕ) : k ^ n ≤ f n k := by
  have := finite_saw n k
  have hg : Function.Injective
      (fun s : Fin n → Fin k =>
        (⟨lowerWalk s, lowerWalk_saw s⟩ :
          {w : Fin (n + 1) → Fin k → ℤ // IsSelfAvoidingWalk n k w})) :=
    fun s s' h => lowerWalk_inj (congrArg Subtype.val h)
  have := Nat.card_le_card_of_injective _ hg
  rw [card_eq_f, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this
  exact this

/-! ### Upper bound: no immediate reversal -/

/-- Index of the step `x` among the unit steps other than `-p`. -/
noncomputable def code (k : ℕ) [NeZero (2 * k - 1)] (p x : Fin k → ℤ) : Fin (2 * k - 1) :=
  if h : x ∈ (S k).erase (-p) ∧ ((S k).erase (-p)).card ≤ 2 * k - 1 then
    Fin.castLE h.2 (((S k).erase (-p)).equivFin ⟨x, h.1⟩)
  else 0

lemma card_erase_le {k : ℕ} {p : Fin k → ℤ} (hp : p ∈ S k) :
    ((S k).erase (-p)).card ≤ 2 * k - 1 := by
  rw [Finset.card_erase_of_mem (neg_mem_S hp)]
  have := card_S k
  omega

lemma code_inj {k : ℕ} [NeZero (2 * k - 1)] {p x y : Fin k → ℤ} (hp : p ∈ S k)
    (hx : x ∈ (S k).erase (-p)) (hy : y ∈ (S k).erase (-p)) (h : code k p x = code k p y) :
    x = y := by
  unfold code at h
  rw [dif_pos ⟨hx, card_erase_le hp⟩, dif_pos ⟨hy, card_erase_le hp⟩] at h
  have h2 : ((S k).erase (-p)).equivFin ⟨x, hx⟩ = ((S k).erase (-p)).equivFin ⟨y, hy⟩ :=
    Fin.ext (by simpa using congrArg Fin.val h)
  exact congrArg Subtype.val (((S k).erase (-p)).equivFin.injective h2)

/-- A self-avoiding walk never steps straight back. -/
lemma no_backtrack {n k : ℕ} {w : Fin (n + 2) → Fin k → ℤ}
    (hw : IsSelfAvoidingWalk (n + 1) k w) (t : Fin n) :
    stepsOf w t.succ ≠ -stepsOf w t.castSucc := by
  intro h
  unfold stepsOf at h
  have e : t.castSucc.succ = t.succ.castSucc := Fin.ext (by simp)
  rw [e] at h
  have h0 : w t.succ.succ - w t.castSucc.castSucc = 0 := by
    rw [show w t.succ.succ - w t.castSucc.castSucc =
        (w t.succ.succ - w t.succ.castSucc) + (w t.succ.castSucc - w t.castSucc.castSucc) by abel,
      h]
    abel
  have := congrArg Fin.val (saw_inj hw (sub_eq_zero.1 h0))
  simp at this
  omega

lemma upper (n k : ℕ) (hk : 1 ≤ k) : f (n + 1) k ≤ 2 * k * (2 * k - 1) ^ n := by
  have : NeZero (2 * k - 1) := ⟨by omega⟩
  have := finite_saw (n + 1) k
  have hg : Function.Injective
      (fun w : {w : Fin (n + 2) → Fin k → ℤ // IsSelfAvoidingWalk (n + 1) k w} =>
        ((⟨stepsOf w.1 0, step_mem w.2 0⟩ : ↥(S k)),
          fun t : Fin n => code k (stepsOf w.1 t.castSucc) (stepsOf w.1 t.succ))) := by
    rintro ⟨w, hw⟩ ⟨w', hw'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hst : ∀ t : Fin (n + 1), stepsOf w t = stepsOf w' t := by
      intro t
      induction t using Fin.induction with
      | zero => exact congrArg Subtype.val h1
      | succ t ih =>
        have hc := congrFun h2 t
        simp only at hc
        rw [← ih] at hc
        have hp := step_mem hw t.castSucc
        refine code_inj hp ?_ ?_ hc
        · exact Finset.mem_erase.2 ⟨no_backtrack hw t, step_mem hw t.succ⟩
        · refine Finset.mem_erase.2 ⟨?_, step_mem hw' t.succ⟩
          rw [ih]; exact no_backtrack hw' t
    exact Subtype.ext (walk_ext ((saw_zero hw).trans (saw_zero hw').symm) hst)
  have := Nat.card_le_card_of_injective _ hg
  rw [card_eq_f, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Fin (2 * k - 1)),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_coe] at this
  exact this.trans (Nat.mul_le_mul_right _ (card_S k))

end OMA.P_erdos_528_R1_H2

open OMA.S_erdos_528 OMA.P_erdos_528_R1_H2 in
theorem OMA.solution : OMA.R_erdos_528_R1.H2 := by
  intro k n hk
  refine ⟨by exact_mod_cast lower n k, ?_⟩
  have hc : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  calc (f (n + 1) k : ℝ) ≤ ((2 * k * (2 * k - 1) ^ n : ℕ) : ℝ) := by exact_mod_cast upper n k hk
    _ = 2 * k * (2 * (k : ℝ) - 1) ^ n := by rw [Nat.cast_mul, Nat.cast_pow, hc]; push_cast; ring
