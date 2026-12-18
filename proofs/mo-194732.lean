import OMAStatements.S_mo_194732

open OMA.S_mo_194732

section
variable {S : Type} [Fintype S] {k : S → ℕ}

def GGood (win lose : (s : S) → Fin (k s) → ℝ) (trans : (s : S) → Fin (k s) → S → ℝ) : Prop :=
  (∀ s a, 0 ≤ win s a ∧ 0 ≤ lose s a ∧ ∀ t, 0 ≤ trans s a t) ∧
    ∀ s a, win s a + lose s a + ∑ t, trans s a t = 1

noncomputable def gTerm (win lose : (s : S) → Fin (k s) → ℝ) (trans : (s : S) → Fin (k s) → S → ℝ)
    (τ : List S → (s : S) → Fin (k s) → ℝ) : ℕ → List S → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s => ∑ a : Fin (k s), τ h s a *
      (win s a + lose s a + ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t)

lemma gTerm_props {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) {τ : List S → (s : S) → Fin (k s) → ℝ} (hτ : IsStrategy τ) (n : ℕ) :
    ∀ h s, 0 ≤ gTerm win lose trans τ n h s ∧ gTerm win lose trans τ n h s ≤ 1 ∧
      gTerm win lose trans τ n h s ≤ gTerm win lose trans τ (n + 1) h s := by
  induction n with
  | zero =>
    intro h s
    refine ⟨le_refl _, by simp [gTerm], ?_⟩
    simp only [gTerm, mul_zero, Finset.sum_const_zero, add_zero]
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg ((hτ h s).1 a) (add_nonneg (hg.1 s a).1 (hg.1 s a).2.1)
  | succ n ih =>
    intro h s
    have e1 : ∀ a, 0 ≤ win s a + lose s a + ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t := by
      intro a
      have : 0 ≤ ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t :=
        Finset.sum_nonneg fun t _ => mul_nonneg ((hg.1 s a).2.2 t) (ih _ _).1
      linarith [(hg.1 s a).1, (hg.1 s a).2.1]
    have e2 : ∀ a, win s a + lose s a + ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t ≤ 1 := by
      intro a
      have : ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t ≤ ∑ t : S, trans s a t :=
        Finset.sum_le_sum fun t _ => mul_le_of_le_one_right ((hg.1 s a).2.2 t) (ih _ _).2.1
      linarith [hg.2 s a]
    refine ⟨?_, ?_, ?_⟩
    · simp only [gTerm]
      exact Finset.sum_nonneg fun a _ => mul_nonneg ((hτ h s).1 a) (e1 a)
    · simp only [gTerm]
      calc ∑ a : Fin (k s), τ h s a * (win s a + lose s a + ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t)
          ≤ ∑ a : Fin (k s), τ h s a * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (e2 a) ((hτ h s).1 a)
        _ = 1 := by simp [(hτ h s).2]
    · have e : ∀ (m : ℕ) (h : List S) (s : S), gTerm win lose trans τ (m + 1) h s =
          ∑ a : Fin (k s), τ h s a * (win s a + lose s a + ∑ t : S, trans s a t *
            gTerm win lose trans τ m (h ++ [s]) t) := fun _ _ _ => rfl
      rw [e (n + 1) h s, e n h s]
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ ((hτ h s).1 a)
      have : ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t ≤
          ∑ t : S, trans s a t * gTerm win lose trans τ (n + 1) (h ++ [s]) t :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _).2.2 ((hg.1 s a).2.2 t)
      linarith

lemma gReward_abs {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) (s : S) (a : Fin (k s)) :
    |reward owner win lose s a| ≤ win s a + lose s a := by
  have h1 := (hg.1 s a).1
  have h2 := (hg.1 s a).2.1
  unfold reward
  split_ifs
  · rw [one_mul, abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

lemma gAbs_payoff {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {τ : List S → (s : S) → Fin (k s) → ℝ}
    (hτ : IsStrategy τ) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (n : ℕ) :
    ∀ h s, |payoff owner win lose trans τ lam n h s| ≤ gTerm win lose trans τ n h s := by
  induction n with
  | zero => intro h s; simp [payoff, gTerm]
  | succ n ih =>
    intro h s
    simp only [payoff, gTerm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg ((hτ h s).1 a)]
    apply mul_le_mul_of_nonneg_left _ ((hτ h s).1 a)
    refine (abs_add_le _ _).trans ?_
    have h3 : |lam * ∑ t : S, trans s a t * payoff owner win lose trans τ lam n (h ++ [s]) t| ≤
        ∑ t : S, trans s a t * gTerm win lose trans τ n (h ++ [s]) t := by
      rw [abs_mul, abs_of_nonneg hl0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hl1).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul, abs_of_nonneg ((hg.1 s a).2.2 t)]
      exact mul_le_mul_of_nonneg_left (ih _ _) ((hg.1 s a).2.2 t)
    linarith [gReward_abs hg owner s a]

lemma gPayoff_succ_sub (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (τ : List S → (s : S) → Fin (k s) → ℝ) (lam : ℝ) (n : ℕ)
    (h : List S) (s : S) :
    payoff owner win lose trans τ lam (n + 2) h s - payoff owner win lose trans τ lam (n + 1) h s =
      ∑ a : Fin (k s), τ h s a * (lam * ∑ t : S, trans s a t *
        (payoff owner win lose trans τ lam (n + 1) (h ++ [s]) t - payoff owner win lose trans τ lam n (h ++ [s]) t)) := by
  show ∑ a : Fin (k s), τ h s a * (reward owner win lose s a + lam * ∑ t : S, trans s a t *
      payoff owner win lose trans τ lam (n + 1) (h ++ [s]) t) -
    ∑ a : Fin (k s), τ h s a * (reward owner win lose s a + lam * ∑ t : S, trans s a t *
      payoff owner win lose trans τ lam n (h ++ [s]) t) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma gTerm_succ_sub (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (τ : List S → (s : S) → Fin (k s) → ℝ) (n : ℕ)
    (h : List S) (s : S) :
    gTerm win lose trans τ (n + 2) h s - gTerm win lose trans τ (n + 1) h s =
      ∑ a : Fin (k s), τ h s a * (∑ t : S, trans s a t *
        (gTerm win lose trans τ (n + 1) (h ++ [s]) t - gTerm win lose trans τ n (h ++ [s]) t)) := by
  show ∑ a : Fin (k s), τ h s a * (win s a + lose s a + ∑ t : S, trans s a t *
      gTerm win lose trans τ (n + 1) (h ++ [s]) t) -
    ∑ a : Fin (k s), τ h s a * (win s a + lose s a + ∑ t : S, trans s a t *
      gTerm win lose trans τ n (h ++ [s]) t) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma gInc_le {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {τ : List S → (s : S) → Fin (k s) → ℝ}
    (hτ : IsStrategy τ) (n : ℕ) :
    ∀ h s, |payoff owner win lose trans τ 1 (n + 1) h s - payoff owner win lose trans τ 1 n h s| ≤
      gTerm win lose trans τ (n + 1) h s - gTerm win lose trans τ n h s := by
  induction n with
  | zero =>
    intro h s
    simp only [payoff, gTerm, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg ((hτ h s).1 a)]
    exact mul_le_mul_of_nonneg_left (gReward_abs hg owner s a) ((hτ h s).1 a)
  | succ n ih =>
    intro h s
    rw [gPayoff_succ_sub, gTerm_succ_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg ((hτ h s).1 a)]
    apply mul_le_mul_of_nonneg_left _ ((hτ h s).1 a)
    rw [one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul, abs_of_nonneg ((hg.1 s a).2.2 t)]
    exact mul_le_mul_of_nonneg_left (ih _ _) ((hg.1 s a).2.2 t)

lemma gDisc (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (τ : List S → (s : S) → Fin (k s) → ℝ) (lam : ℝ) (n : ℕ) :
    ∀ h s, payoff owner win lose trans τ lam (n + 1) h s - payoff owner win lose trans τ lam n h s =
      lam ^ n * (payoff owner win lose trans τ 1 (n + 1) h s - payoff owner win lose trans τ 1 n h s) := by
  induction n with
  | zero =>
    intro h s
    simp [payoff]
  | succ n ih =>
    intro h s
    rw [gPayoff_succ_sub, gPayoff_succ_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∑ t : S, trans s a t *
        (payoff owner win lose trans τ lam (n + 1) (h ++ [s]) t - payoff owner win lose trans τ lam n (h ++ [s]) t) =
        lam ^ n * ∑ t : S, trans s a t *
        (payoff owner win lose trans τ 1 (n + 1) (h ++ [s]) t - payoff owner win lose trans τ 1 n (h ++ [s]) t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [ih]; ring
    rw [this]
    ring

lemma gPartial (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (τ : List S → (s : S) → Fin (k s) → ℝ) (lam : ℝ) (n : ℕ)
    (h : List S) (s : S) :
    payoff owner win lose trans τ lam n h s = ∑ m ∈ Finset.range n, lam ^ m *
      (payoff owner win lose trans τ 1 (m + 1) h s - payoff owner win lose trans τ 1 m h s) := by
  induction n with
  | zero => simp [payoff]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← gDisc]
    ring

end

section
variable {S : Type} [Fintype S] {k : S → ℕ}

lemma gSum_le {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (s : S) (a : Fin (k s)) : ∑ t, trans s a t ≤ 1 := by
  have := hg.2 s a
  linarith [(hg.1 s a).1, (hg.1 s a).2.1]

noncomputable def gQ (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (lam : ℝ) (v : S → ℝ) (s : S) (a : Fin (k s)) : ℝ :=
  reward owner win lose s a + lam * ∑ t, trans s a t * v t

noncomputable def gT (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (lam : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  if owner s = true then ⨆ a : Fin (k s), gQ owner win lose trans lam v s a
  else ⨅ a : Fin (k s), gQ owner win lose trans lam v s a

lemma gQ_diff {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam) (v w : S → ℝ)
    (s : S) (a : Fin (k s)) :
    |gQ owner win lose trans lam v s a - gQ owner win lose trans lam w s a| ≤ lam * dist v w := by
  unfold gQ
  have e : reward owner win lose s a + lam * ∑ t, trans s a t * v t -
      (reward owner win lose s a + lam * ∑ t, trans s a t * w t) =
      lam * ∑ t, trans s a t * (v t - w t) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg hl0]
  apply mul_le_mul_of_nonneg_left _ hl0
  calc |∑ t, trans s a t * (v t - w t)| ≤ ∑ t, |trans s a t * (v t - w t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, trans s a t * dist v w := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_nonneg ((hg.1 s a).2.2 t)]
        apply mul_le_mul_of_nonneg_left _ ((hg.1 s a).2.2 t)
        rw [← Real.dist_eq]
        exact dist_le_pi_dist v w t
    _ = (∑ t, trans s a t) * dist v w := by rw [Finset.sum_mul]
    _ ≤ 1 * dist v w := mul_le_mul_of_nonneg_right (gSum_le hg s a) dist_nonneg
    _ = dist v w := one_mul _

lemma gsup_diff {ι : Type} [Finite ι] [Nonempty ι] (f g : ι → ℝ) (C : ℝ)
    (h : ∀ i, |f i - g i| ≤ C) : |(⨆ i, f i) - ⨆ i, g i| ≤ C := by
  rw [abs_le]
  constructor
  · have : (⨆ i, g i) ≤ (⨆ i, f i) + C := by
      refine ciSup_le fun i => ?_
      have := (abs_le.1 (h i)).1
      have h2 : f i ≤ ⨆ i, f i := le_ciSup (Finite.bddAbove_range f) i
      linarith
    linarith
  · have : (⨆ i, f i) ≤ (⨆ i, g i) + C := by
      refine ciSup_le fun i => ?_
      have := (abs_le.1 (h i)).2
      have h2 : g i ≤ ⨆ i, g i := le_ciSup (Finite.bddAbove_range g) i
      linarith
    linarith

lemma ginf_diff {ι : Type} [Finite ι] [Nonempty ι] (f g : ι → ℝ) (C : ℝ)
    (h : ∀ i, |f i - g i| ≤ C) : |(⨅ i, f i) - ⨅ i, g i| ≤ C := by
  rw [abs_le]
  constructor
  · have : (⨅ i, g i) ≤ (⨅ i, f i) + C := by
      have h1 : (⨅ i, g i) - C ≤ ⨅ i, f i := by
        refine le_ciInf fun i => ?_
        have := (abs_le.1 (h i)).1
        have h2 : (⨅ i, g i) ≤ g i := ciInf_le (Finite.bddBelow_range g) i
        linarith
      linarith
    linarith
  · have h1 : (⨅ i, f i) - C ≤ ⨅ i, g i := by
      refine le_ciInf fun i => ?_
      have := (abs_le.1 (h i)).2
      have h2 : (⨅ i, f i) ≤ f i := ciInf_le (Finite.bddBelow_range f) i
      linarith
    linarith

lemma gT_contract {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (hk : ∀ s, 0 < k s) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) :
    ContractingWith (⟨lam, hl0⟩ : NNReal) (gT owner win lose trans lam) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  · show lam < 1
    exact hl1
  · show dist (gT owner win lose trans lam v) (gT owner win lose trans lam w) ≤ lam * dist v w
    rw [dist_pi_le_iff (mul_nonneg hl0 dist_nonneg)]
    intro s
    have : Nonempty (Fin (k s)) := ⟨⟨0, hk s⟩⟩
    rw [Real.dist_eq]
    unfold gT
    split_ifs
    · exact gsup_diff _ _ _ fun a => gQ_diff hg owner hl0 v w s a
    · exact ginf_diff _ _ _ fun a => gQ_diff hg owner hl0 v w s a

lemma gSpec {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (hk : ∀ s, 0 < k s) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) :
    ∃ v : S → ℝ, ∃ σ ρ : (s : S) → Fin (k s), ∀ s,
      (owner s = true → gQ owner win lose trans lam v s (σ s) = v s ∧
        ∀ a, gQ owner win lose trans lam v s a ≤ v s) ∧
      (owner s = false → gQ owner win lose trans lam v s (ρ s) = v s ∧
        ∀ a, v s ≤ gQ owner win lose trans lam v s a) := by
  have : Nonempty (S → ℝ) := ⟨0⟩
  have hc := gT_contract hg hk owner hl0 hl1
  set v := ContractingWith.fixedPoint _ hc with hv
  have hfix : gT owner win lose trans lam v = v := ContractingWith.fixedPoint_isFixedPt hc
  have hfs : ∀ s, gT owner win lose trans lam v s = v s := fun s => congrFun hfix s
  have h1 : ∀ s, ∃ a : Fin (k s), owner s = true → gQ owner win lose trans lam v s a = v s := by
    intro s
    have : Nonempty (Fin (k s)) := ⟨⟨0, hk s⟩⟩
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun a : Fin (k s) => gQ owner win lose trans lam v s a)
    refine ⟨i, fun ho => ?_⟩
    have := hfs s
    unfold gT at this
    rw [if_pos ho] at this
    rw [hi]
    exact this
  have h2 : ∀ s, ∃ a : Fin (k s), owner s = false → gQ owner win lose trans lam v s a = v s := by
    intro s
    have : Nonempty (Fin (k s)) := ⟨⟨0, hk s⟩⟩
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun a : Fin (k s) => gQ owner win lose trans lam v s a)
    refine ⟨i, fun ho => ?_⟩
    have := hfs s
    unfold gT at this
    rw [if_neg (by simp [ho])] at this
    rw [hi]
    exact this
  choose σ hσ using h1
  choose ρ hρ using h2
  refine ⟨v, σ, ρ, fun s => ⟨fun ho => ⟨hσ s ho, fun a => ?_⟩, fun ho => ⟨hρ s ho, fun a => ?_⟩⟩⟩
  · have := hfs s
    unfold gT at this
    rw [if_pos ho] at this
    rw [← this]
    exact le_ciSup (Finite.bddAbove_range _) a
  · have := hfs s
    unfold gT at this
    rw [if_neg (by simp [ho])] at this
    rw [← this]
    exact ciInf_le (Finite.bddBelow_range _) a

lemma gGuarP1 {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam)
    {v : S → ℝ} {σ : (s : S) → Fin (k s)}
    (hσ : ∀ s, owner s = true → gQ owner win lose trans lam v s (σ s) = v s)
    (hq : ∀ s, owner s = false → ∀ a, v s ≤ gQ owner win lose trans lam v s a)
    {τ : List S → (s : S) → Fin (k s) → ℝ} (hτ : IsStrategy τ)
    (hplay : ∀ h s, owner s = true → τ h s = fun a => if a = σ s then 1 else 0) (n : ℕ) :
    ∀ h s, v s - lam ^ n * (∑ t, |v t|) ≤ payoff owner win lose trans τ lam n h s := by
  have hc : 0 ≤ ∑ t, |v t| := Finset.sum_nonneg fun t _ => abs_nonneg _
  induction n with
  | zero =>
    intro h s
    simp only [payoff, pow_zero, one_mul]
    have : v s ≤ ∑ t, |v t| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |v t|) (fun t _ => abs_nonneg _)
        (Finset.mem_univ s))
    linarith
  | succ n ih =>
    intro h s
    have key : ∀ a, gQ owner win lose trans lam v s a - lam ^ (n + 1) * (∑ t, |v t|) ≤
        reward owner win lose s a + lam * ∑ t : S, trans s a t *
          payoff owner win lose trans τ lam n (h ++ [s]) t := by
      intro a
      have h1 : ∑ t : S, trans s a t * (v t - lam ^ n * (∑ t, |v t|)) ≤
          ∑ t : S, trans s a t * payoff owner win lose trans τ lam n (h ++ [s]) t :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _) ((hg.1 s a).2.2 t)
      have h2 : ∑ t : S, trans s a t * (v t - lam ^ n * (∑ t, |v t|)) =
          ∑ t, trans s a t * v t - (∑ t, trans s a t) * (lam ^ n * (∑ t, |v t|)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      have h3 : (∑ t, trans s a t) * (lam ^ n * (∑ t, |v t|)) ≤ lam ^ n * (∑ t, |v t|) :=
        mul_le_of_le_one_left (mul_nonneg (pow_nonneg hl0 n) hc) (gSum_le hg s a)
      have h4 : lam * (lam ^ n * (∑ t, |v t|)) = lam ^ (n + 1) * (∑ t, |v t|) := by ring
      unfold gQ
      nlinarith [mul_le_mul_of_nonneg_left h3 hl0]
    have hsum : v s ≤ ∑ a : Fin (k s), τ h s a * gQ owner win lose trans lam v s a := by
      by_cases ho : owner s = true
      · have hτa : ∀ a, τ h s a = if a = σ s then 1 else 0 := fun a => congrFun (hplay h s ho) a
        simp [hτa, hσ s ho]
      · have ho' : owner s = false := by simpa using ho
        calc v s = ∑ a : Fin (k s), τ h s a * v s := by rw [← Finset.sum_mul, (hτ h s).2, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (hq s ho' a) ((hτ h s).1 a)
    have hsum2 : ∑ a : Fin (k s), τ h s a * (gQ owner win lose trans lam v s a - lam ^ (n + 1) * (∑ t, |v t|)) =
        ∑ a : Fin (k s), τ h s a * gQ owner win lose trans lam v s a - lam ^ (n + 1) * (∑ t, |v t|) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hτ h s).2, one_mul]
    simp only [payoff]
    calc v s - lam ^ (n + 1) * (∑ t, |v t|) ≤
          ∑ a : Fin (k s), τ h s a * (gQ owner win lose trans lam v s a - lam ^ (n + 1) * (∑ t, |v t|)) := by
          rw [hsum2]; linarith
      _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) ((hτ h s).1 a)

lemma gGuarP2 {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam)
    {v : S → ℝ} {ρ : (s : S) → Fin (k s)}
    (hρ : ∀ s, owner s = false → gQ owner win lose trans lam v s (ρ s) = v s)
    (hq : ∀ s, owner s = true → ∀ a, gQ owner win lose trans lam v s a ≤ v s)
    {τ : List S → (s : S) → Fin (k s) → ℝ} (hτ : IsStrategy τ)
    (hplay : ∀ h s, owner s = false → τ h s = fun a => if a = ρ s then 1 else 0) (n : ℕ) :
    ∀ h s, payoff owner win lose trans τ lam n h s ≤ v s + lam ^ n * (∑ t, |v t|) := by
  have hc : 0 ≤ ∑ t, |v t| := Finset.sum_nonneg fun t _ => abs_nonneg _
  induction n with
  | zero =>
    intro h s
    simp only [payoff, pow_zero, one_mul]
    have : -v s ≤ ∑ t, |v t| :=
      (neg_le_abs _).trans (Finset.single_le_sum (f := fun t => |v t|) (fun t _ => abs_nonneg _)
        (Finset.mem_univ s))
    linarith
  | succ n ih =>
    intro h s
    have key : ∀ a, reward owner win lose s a + lam * ∑ t : S, trans s a t *
          payoff owner win lose trans τ lam n (h ++ [s]) t ≤
        gQ owner win lose trans lam v s a + lam ^ (n + 1) * (∑ t, |v t|) := by
      intro a
      have h1 : ∑ t : S, trans s a t * payoff owner win lose trans τ lam n (h ++ [s]) t ≤
          ∑ t : S, trans s a t * (v t + lam ^ n * (∑ t, |v t|)) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih _ _) ((hg.1 s a).2.2 t)
      have h2 : ∑ t : S, trans s a t * (v t + lam ^ n * (∑ t, |v t|)) =
          ∑ t, trans s a t * v t + (∑ t, trans s a t) * (lam ^ n * (∑ t, |v t|)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      have h3 : (∑ t, trans s a t) * (lam ^ n * (∑ t, |v t|)) ≤ lam ^ n * (∑ t, |v t|) :=
        mul_le_of_le_one_left (mul_nonneg (pow_nonneg hl0 n) hc) (gSum_le hg s a)
      have h4 : lam * (lam ^ n * (∑ t, |v t|)) = lam ^ (n + 1) * (∑ t, |v t|) := by ring
      unfold gQ
      nlinarith [mul_le_mul_of_nonneg_left h3 hl0]
    have hsum : ∑ a : Fin (k s), τ h s a * gQ owner win lose trans lam v s a ≤ v s := by
      by_cases ho : owner s = false
      · have hτa : ∀ a, τ h s a = if a = ρ s then 1 else 0 := fun a => congrFun (hplay h s ho) a
        simp [hτa, hρ s ho]
      · have ho' : owner s = true := by simpa using ho
        calc ∑ a : Fin (k s), τ h s a * gQ owner win lose trans lam v s a
            ≤ ∑ a : Fin (k s), τ h s a * v s :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hq s ho' a) ((hτ h s).1 a)
          _ = v s := by rw [← Finset.sum_mul, (hτ h s).2, one_mul]
    have hsum2 : ∑ a : Fin (k s), τ h s a * (gQ owner win lose trans lam v s a + lam ^ (n + 1) * (∑ t, |v t|)) =
        ∑ a : Fin (k s), τ h s a * gQ owner win lose trans lam v s a + lam ^ (n + 1) * (∑ t, |v t|) := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, (hτ h s).2, one_mul]
    simp only [payoff]
    calc _ ≤ ∑ a : Fin (k s), τ h s a * (gQ owner win lose trans lam v s a + lam ^ (n + 1) * (∑ t, |v t|)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) ((hτ h s).1 a)
      _ ≤ v s + lam ^ (n + 1) * (∑ t, |v t|) := by rw [hsum2]; linarith

end

def gDet {S : Type} {k : S → ℕ} (owner : S → Bool) (σ ρ : (s : S) → Fin (k s)) (_h : List S) (s : S)
    (a : Fin (k s)) : ℝ :=
  if a = (if owner s = true then σ s else ρ s) then 1 else 0

lemma gDet_strategy {S : Type} {k : S → ℕ} (owner : S → Bool) (σ ρ : (s : S) → Fin (k s)) :
    IsStrategy (gDet owner σ ρ) := by
  intro h s
  refine ⟨fun a => ?_, ?_⟩
  · unfold gDet
    split_ifs <;> norm_num
  · unfold gDet
    simp

section
variable {S : Type} [Fintype S] {k : S → ℕ}

noncomputable def gX (owner : S → Bool) (win lose : (s : S) → Fin (k s) → ℝ)
    (trans : (s : S) → Fin (k s) → S → ℝ) (τ : List S → (s : S) → Fin (k s) → ℝ) (s0 : S) (m : ℕ) : ℝ :=
  payoff owner win lose trans τ 1 (m + 1) [] s0 - payoff owner win lose trans τ 1 m [] s0

lemma gX_summable {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {τ : List S → (s : S) → Fin (k s) → ℝ}
    (hτ : IsStrategy τ) (s0 : S) :
    Summable (fun m => |gX owner win lose trans τ s0 m|) := by
  refine summable_of_sum_range_le (c := 1) (fun m => abs_nonneg _) fun n => ?_
  calc ∑ i ∈ Finset.range n, |gX owner win lose trans τ s0 i|
      ≤ ∑ i ∈ Finset.range n, (gTerm win lose trans τ (i + 1) [] s0 - gTerm win lose trans τ i [] s0) :=
        Finset.sum_le_sum fun i _ => gInc_le hg owner hτ i [] s0
    _ = gTerm win lose trans τ n [] s0 - gTerm win lose trans τ 0 [] s0 :=
        Finset.sum_range_sub (fun i => gTerm win lose trans τ i [] s0) n
    _ ≤ 1 := by
        have h0 : gTerm win lose trans τ 0 [] s0 = 0 := rfl
        have := (gTerm_props hg hτ n [] s0).2.1
        linarith

lemma gX_summable_lam {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {τ : List S → (s : S) → Fin (k s) → ℝ}
    (hτ : IsStrategy τ) (s0 : S) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Summable (fun m : ℕ => lam ^ m * gX owner win lose trans τ s0 m) := by
  refine Summable.of_norm_bounded (gX_summable hg owner hτ s0) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hl0 m)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hl0 hl1)

lemma gLim {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {τ : List S → (s : S) → Fin (k s) → ℝ}
    (hτ : IsStrategy τ) (s0 : S) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Filter.Tendsto (fun n => payoff owner win lose trans τ lam n [] s0) Filter.atTop
      (nhds (∑' m : ℕ, lam ^ m * gX owner win lose trans τ s0 m)) := by
  have h := (gX_summable_lam hg owner hτ s0 hl0 hl1).hasSum.tendsto_sum_nat
  refine h.congr fun n => ?_
  rw [gPartial owner win lose trans τ lam n [] s0]
  rfl

/-- the player-1 guarantee in the discounted game, in the limit of long games -/
lemma gGuarP1_lim {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    {v : S → ℝ} {σ : (s : S) → Fin (k s)}
    (hσ : ∀ s, owner s = true → gQ owner win lose trans lam v s (σ s) = v s)
    (hq : ∀ s, owner s = false → ∀ a, v s ≤ gQ owner win lose trans lam v s a)
    {τ : List S → (s : S) → Fin (k s) → ℝ} (hτ : IsStrategy τ)
    (hplay : ∀ h s, owner s = true → τ h s = fun a => if a = σ s then 1 else 0) (s0 : S) :
    v s0 ≤ ∑' m : ℕ, lam ^ m * gX owner win lose trans τ s0 m := by
  refine le_of_tendsto_of_tendsto' ?_ (gLim hg owner hτ s0 hl0 hl1.le) fun n =>
    gGuarP1 hg owner hl0 hσ hq hτ hplay n [] s0
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (∑ t, |v t|)
  simpa using (tendsto_const_nhds (x := v s0)).sub this

lemma gGuarP2_lim {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    {v : S → ℝ} {ρ : (s : S) → Fin (k s)}
    (hρ : ∀ s, owner s = false → gQ owner win lose trans lam v s (ρ s) = v s)
    (hq : ∀ s, owner s = true → ∀ a, gQ owner win lose trans lam v s a ≤ v s)
    {τ : List S → (s : S) → Fin (k s) → ℝ} (hτ : IsStrategy τ)
    (hplay : ∀ h s, owner s = false → τ h s = fun a => if a = ρ s then 1 else 0) (s0 : S) :
    ∑' m : ℕ, lam ^ m * gX owner win lose trans τ s0 m ≤ v s0 := by
  refine le_of_tendsto_of_tendsto' (gLim hg owner hτ s0 hl0 hl1.le) ?_ fun n =>
    gGuarP2 hg owner hl0 hρ hq hτ hplay n [] s0
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (∑ t, |v t|)
  simpa using (tendsto_const_nhds (x := v s0)).add this

lemma gBound {win lose : (s : S) → Fin (k s) → ℝ} {trans : (s : S) → Fin (k s) → S → ℝ}
    (hg : GGood win lose trans) (owner : S → Bool) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    {v : S → ℝ} {σ ρ : (s : S) → Fin (k s)}
    (hσ : ∀ s, owner s = true → gQ owner win lose trans lam v s (σ s) = v s)
    (hq1 : ∀ s, owner s = false → ∀ a, v s ≤ gQ owner win lose trans lam v s a)
    (hρ : ∀ s, owner s = false → gQ owner win lose trans lam v s (ρ s) = v s)
    (hq2 : ∀ s, owner s = true → ∀ a, gQ owner win lose trans lam v s a ≤ v s) (s0 : S) :
    v s0 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hτ := gDet_strategy owner σ ρ
  have hp1 : ∀ h s, owner s = true → gDet owner σ ρ h s = fun a => if a = σ s then 1 else 0 := by
    intro h s ho
    funext a
    simp [gDet, ho]
  have hp2 : ∀ h s, owner s = false → gDet owner σ ρ h s = fun a => if a = ρ s then 1 else 0 := by
    intro h s ho
    funext a
    simp [gDet, ho]
  have hlim : Filter.Tendsto (fun n : ℕ => lam ^ n * (∑ t, |v t|)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0 hl1).mul_const (∑ t, |v t|)
  constructor
  · have hall : ∀ n : ℕ, -1 - lam ^ n * (∑ t, |v t|) ≤ v s0 := by
      intro n
      have h1 := gGuarP2 hg owner hl0 hρ hq2 hτ hp2 n [] s0
      have h2 := gAbs_payoff hg owner hτ hl0 hl1.le n [] s0
      have h3 := (gTerm_props hg hτ n [] s0).2.1
      have h4 := (abs_le.1 h2).1
      linarith
    refine le_of_tendsto_of_tendsto' (by simpa using hlim.const_sub (-1 : ℝ)) tendsto_const_nhds hall
  · have hall : ∀ n : ℕ, v s0 - lam ^ n * (∑ t, |v t|) ≤ 1 := by
      intro n
      have h1 := gGuarP1 hg owner hl0 hσ hq1 hτ hp1 n [] s0
      have h2 := gAbs_payoff hg owner hτ hl0 hl1.le n [] s0
      have h3 := (gTerm_props hg hτ n [] s0).2.1
      have h4 := (abs_le.1 h2).2
      linarith
    refine le_of_tendsto_of_tendsto' (by simpa using (tendsto_const_nhds (x := v s0)).sub hlim) tendsto_const_nhds hall

end

theorem OMA.solution : type_of% @OMA.S_mo_194732.main := by
  intro S _ k hk owner win lose trans hnn hsum s0
  have hg : GGood win lose trans := ⟨hnn, hsum⟩
  let lm : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 1)
  have hpos : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hlm0 : ∀ j, 0 ≤ lm j := fun j => by
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    show 0 ≤ 1 - 1 / ((j : ℝ) + 1)
    linarith
  have hlm1 : ∀ j, lm j < 1 := fun j => by
    show 1 - 1 / ((j : ℝ) + 1) < 1
    linarith [hpos j]
  have hlmt : Filter.Tendsto lm Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    exact h
  have spec := fun j => gSpec hg hk owner (hlm0 j) (hlm1 j)
  choose V σ ρ hV using spec
  let F : ℕ → ((s : S) → Fin (k s)) × ((s : S) → Fin (k s)) := fun j => (σ j, ρ j)
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber F
  have hfreq : ∃ᶠ j in Filter.atTop, F j = y := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.mp hy
  obtain ⟨φ, hφ, hφy⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hbd : ∀ j, V (φ j) s0 ∈ Set.Icc (-1 : ℝ) 1 := fun j => by
    have := hV (φ j)
    exact gBound hg owner (hlm0 _) (hlm1 _) (fun s hs => ((this s).1 hs).1)
      (fun s hs a => ((this s).2 hs).2 a) (fun s hs => ((this s).2 hs).1)
      (fun s hs a => ((this s).1 hs).2 a) s0
  obtain ⟨v, -, ψ, hψ, hvlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-1 : ℝ) 1)
    (x := fun j => V (φ j) s0) hbd
  have hlt : Filter.Tendsto (fun j => lm (φ (ψ j))) Filter.atTop (nhds 1) :=
    hlmt.comp ((hφ.comp hψ).tendsto_atTop)
  have hσθ : ∀ j, σ (φ (ψ j)) = y.1 := fun j => congrArg Prod.fst (hφy (ψ j))
  have hρθ : ∀ j, ρ (φ (ψ j)) = y.2 := fun j => congrArg Prod.snd (hφy (ψ j))
  have hW : ∀ τ : List S → (s : S) → Fin (k s) → ℝ, IsStrategy τ →
      Filter.Tendsto (fun j => ∑' m : ℕ, (lm (φ (ψ j))) ^ m * gX owner win lose trans τ s0 m)
        Filter.atTop (nhds (∑' m : ℕ, (1 : ℝ) ^ m * gX owner win lose trans τ s0 m)) := by
    intro τ hτ
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m => |gX owner win lose trans τ s0 m|) (gX_summable hg owner hτ s0) ?_ ?_
    · intro m
      simpa using (hlt.pow m).mul_const (gX owner win lose trans τ s0 m)
    · refine Filter.Eventually.of_forall fun j m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hlm0 _) m)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hlm0 _) (hlm1 _).le)
  refine ⟨v, y.1, y.2, ?_, ?_⟩
  · intro τ hτ hplay ε hε
    have hv : v ≤ ∑' m : ℕ, (1 : ℝ) ^ m * gX owner win lose trans τ s0 m := by
      refine le_of_tendsto_of_tendsto' hvlim (hW τ hτ) fun j => ?_
      have := hV (φ (ψ j))
      have hp : ∀ h s, owner s = true → τ h s = fun a => if a = σ (φ (ψ j)) s then 1 else 0 := by
        intro h s hs
        rw [hσθ j]
        exact hplay h s hs
      exact gGuarP1_lim hg owner (hlm0 _) (hlm1 _) (fun s hs => ((this s).1 hs).1)
        (fun s hs a => ((this s).2 hs).2 a) hτ hp s0
    have hT := gLim hg owner hτ s0 zero_le_one le_rfl
    exact (hT.eventually (lt_mem_nhds (show v - ε < ∑' m : ℕ, (1 : ℝ) ^ m *
      gX owner win lose trans τ s0 m by linarith))).mono fun n hn => hn.le
  · intro τ hτ hplay ε hε
    have hv : ∑' m : ℕ, (1 : ℝ) ^ m * gX owner win lose trans τ s0 m ≤ v := by
      refine le_of_tendsto_of_tendsto' (hW τ hτ) hvlim fun j => ?_
      have := hV (φ (ψ j))
      have hp : ∀ h s, owner s = false → τ h s = fun a => if a = ρ (φ (ψ j)) s then 1 else 0 := by
        intro h s hs
        rw [hρθ j]
        exact hplay h s hs
      exact gGuarP2_lim hg owner (hlm0 _) (hlm1 _) (fun s hs => ((this s).2 hs).1)
        (fun s hs a => ((this s).1 hs).2 a) hτ hp s0
    have hT := gLim hg owner hτ s0 zero_le_one le_rfl
    exact (hT.eventually (gt_mem_nhds (show ∑' m : ℕ, (1 : ℝ) ^ m *
      gX owner win lose trans τ s0 m < v + ε by linarith))).mono fun n hn => hn.le
