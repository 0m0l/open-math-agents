import OMAStatements.S_mo_233369

/- Credit: @bigdegenenergy -/
namespace OMA.R_mo_233369_R2

open OMA.S_mo_233369 (IsTransitionFunction)

/-- Right multiplication by a uniformly diagonally dominant stochastic kernel
has trivial kernel on absolutely summable signed rows. -/
def H1 : Prop :=
  ∀ (S : Type) [Countable S] (A : S → S → ℝ) (a : ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, Summable (A i)) → (∀ i, ∑' j, A i j = 1) →
    1 / 2 < a → (∀ i, a ≤ A i i) →
    ∀ x : S → ℝ, Summable (fun i => |x i|) →
      (∀ j, ∑' i, x i * A i j = 0) → ∀ i, x i = 0

/-- The remaining chains have no positive time at which the diagonal is
uniformly bounded below by a constant strictly larger than one half. -/
def H2 : Prop :=
  ∀ (S : Type) [Countable S] (P : ℝ → S → S → ℝ), IsTransitionFunction P →
    (∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ i : S, P s i i < a) →
    ∀ t, 0 < t → ∀ i j : S, i ≠ j → ∃ k : S, P t i k ≠ P t j k

theorem entry_le_one {S : Type} (A : S → S → ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hs : ∀ i, Summable (A i))
    (hm : ∀ i, ∑' j, A i j = 1) (i j : S) : A i j ≤ 1 := by
  rw [← hm i]
  exact (hs i).le_tsum j (fun k _ => hn i k)

private theorem weighted_summable {S : Type} {x w : S → ℝ}
    (hx : Summable (fun i => |x i|))
    (hn : ∀ i, 0 ≤ w i) (hw : ∀ i, w i ≤ 1) :
    Summable (fun i => x i * w i) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _ ) _ hx
  intro i
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw i)

private theorem rows_at_zero {S : Type} {P : ℝ → S → S → ℝ}
    (hP : IsTransitionFunction P) {i j : S} (hij : i ≠ j) : P 0 i ≠ P 0 j := by
  classical
  intro he
  have := congrFun he i
  rw [hP.initial, hP.initial, if_pos rfl, if_neg (Ne.symm hij)] at this
  norm_num at this

/-- Pull equality of two rows backwards by a time whose kernel satisfies H1. -/
private theorem cancel_step (h₁ : H1) {S : Type} [Countable S]
    {P : ℝ → S → S → ℝ} (hP : IsTransitionFunction P) {u s a : ℝ}
    (hu : 0 ≤ u) (hs : 0 ≤ s) (ha : 1 / 2 < a) (hd : ∀ k, a ≤ P s k k)
    {i j : S} (he : P (u + s) i = P (u + s) j) : P u i = P u j := by
  let x : S → ℝ := fun k => P u i k - P u j k
  have hsum : ∀ r : S, Summable (fun k => |P u r k|) := by
    intro r
    simpa only [abs_of_nonneg (hP.nonneg u hu r _)] using hP.summable u hu r
  have hx : Summable (fun k => |x k|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ ((hsum i).add (hsum j))
    intro k
    simpa only [x, sub_eq_add_neg, abs_neg, Pi.add_apply] using
      abs_add_le (P u i k) (-P u j k)
  have hzero : ∀ l, ∑' k, x k * P s k l = 0 := by
    intro l
    have hsums : ∀ r : S, Summable (fun k => P u r k * P s k l) := fun r =>
      weighted_summable (hsum r) (fun k => hP.nonneg s hs k l)
        (fun k => entry_le_one (P s) (hP.nonneg s hs) (hP.summable s hs)
          (hP.stochastic s hs) k l)
    have hval := congrFun he l
    rw [hP.chapman_kolmogorov u s hu hs, hP.chapman_kolmogorov u s hu hs] at hval
    simpa only [x, sub_mul, (hsums i).tsum_sub (hsums j), sub_eq_zero] using hval
  have hz := h₁ S (P s) a (hP.nonneg s hs) (hP.summable s hs) (hP.stochastic s hs)
    ha hd x hx hzero
  exact funext (fun k => sub_eq_zero.mp (hz k))

theorem main : H1 → H2 → type_of% @OMA.S_mo_233369.main := by
  classical
  intro h₁ h₂ S _ P hP t ht i j hij
  rcases eq_or_lt_of_le ht with rfl | ht'
  · exact rows_at_zero hP hij
  by_cases h : ∃ s : ℝ, 0 < s ∧ ∃ a : ℝ, 1 / 2 < a ∧ ∀ k : S, a ≤ P s k k
  · obtain ⟨s, hs, a, ha, hd⟩ := h
    intro he
    have hdistinct : ∀ n : ℕ, P ((n : ℝ) * s) i ≠ P ((n : ℝ) * s) j := by
      intro n
      induction n with
      | zero => simpa using rows_at_zero hP hij
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        exact fun hc => ih (cancel_step h₁ hP (mul_nonneg (Nat.cast_nonneg n) hs.le)
          hs.le ha hd hc)
    obtain ⟨n, hn⟩ := exists_nat_gt (t / s)
    have hnt : t < (n : ℝ) * s := (div_lt_iff₀ hs).mp hn
    apply hdistinct n
    have htadd : t + ((n : ℝ) * s - t) = (n : ℝ) * s := by ring
    rw [← htadd]
    funext k
    rw [hP.chapman_kolmogorov _ _ ht (sub_nonneg.mpr hnt.le),
      hP.chapman_kolmogorov _ _ ht (sub_nonneg.mpr hnt.le), he]
  · have hsmall : ∀ s : ℝ, 0 < s → ∀ a : ℝ, 1 / 2 < a → ∃ k : S, P s k k < a := by
      intro s hs a ha
      by_contra! hd
      exact h ⟨s, hs, a, ha, hd⟩
    obtain ⟨k, hk⟩ := h₂ S P hP hsmall t ht' i j hij
    exact fun he => hk (congrFun he k)

end OMA.R_mo_233369_R2
