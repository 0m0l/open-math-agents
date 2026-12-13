import OMAStatements.S_mo_503445

-- Problem: The Nash equilibrium of an attack-defense game with infinite energy levels
-- Upstream: formal-conjectures statements/mo-503445.lean:0 (declaration OMA.S_mo_503445.main)
-- Credit: @TeranUpchurch (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_503445

open OMA.S_mo_503445

/-! ### Section 1: Basic move, simplex, and payoff helpers -/

private def ofFin3 : Fin 3 → Move
  | ⟨0, _⟩ => .gather
  | ⟨1, _⟩ => .attack
  | ⟨2, _⟩ => .defend

private lemma ofFin3_zero : ofFin3 0 = .gather := rfl
private lemma ofFin3_one : ofFin3 1 = .attack := rfl
private lemma ofFin3_two : ofFin3 2 = .defend := rfl

private def toFin3 : Move → Fin 3
  | .gather => 0
  | .attack => 1
  | .defend => 2

private lemma ofFin3_toFin3 (m : Move) : ofFin3 (toFin3 m) = m := by
  cases m <;> rfl

private lemma toFin3_ofFin3 (k : Fin 3) : toFin3 (ofFin3 k) = k := by
  fin_cases k <;> rfl

private lemma sum_moves (f : Move → ℝ) :
    ∑ m ∈ moves, f m = f .gather + f .attack + f .defend := by
  have hga : (Move.gather : Move) ≠ .attack := by decide
  have hgd : (Move.gather : Move) ≠ .defend := by decide
  have had : (Move.attack : Move) ≠ .defend := by decide
  simp [moves, Finset.sum_insert, hga, hgd, had, add_assoc]

private lemma sum_fin3 (f : Fin 3 → ℝ) :
    ∑ k : Fin 3, f k = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

private lemma sum_moves_eq_sum_fin3 (f : Move → ℝ) :
    ∑ m ∈ moves, f m = ∑ k : Fin 3, f (ofFin3 k) := by
  rw [sum_moves, sum_fin3]
  rfl

private lemma mem_moves (m : Move) : m ∈ moves := by
  cases m <;> simp [moves]

private def pureMove (m : Move) : Move → ℝ :=
  fun m' => if m' = m then 1 else 0

private lemma isMixed_pureMove {e : ℕ} {m : Move} (hm : m.cost ≤ e) :
    IsMixed e (pureMove m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m'
    unfold pureMove
    split_ifs <;> norm_num
  · rw [sum_moves]
    cases m <;> simp [pureMove]
  · intro m' hm'
    unfold pureMove
    have hne : m' ≠ m := by
      intro heq
      subst heq
      omega
    simp [hne]

private lemma isMixed_le_one {e : ℕ} {p : Move → ℝ} (hp : IsMixed e p) (m : Move) :
    p m ≤ 1 := by
  have hsum := hp.2.1
  rw [sum_moves] at hsum
  have h0 := hp.1 .gather
  have h1 := hp.1 .attack
  have h2 := hp.1 .defend
  cases m <;> linarith

private lemma isMixed_of_le {e₁ e₂ : ℕ} {p : Move → ℝ} (he : e₁ ≤ e₂) (hp : IsMixed e₁ p) :
    IsMixed e₂ p := by
  refine ⟨hp.1, hp.2.1, fun m hm => hp.2.2 m (lt_of_le_of_lt he hm)⟩

private lemma expected_pure_left (v : State → ℝ) (s : State) (i : Move) (q : Move → ℝ) :
    expected v s (pureMove i) q = ∑ j ∈ moves, q j * entry v s i j := by
  unfold expected
  rw [sum_moves]
  cases i <;> simp [pureMove]

private lemma expected_pure_right (v : State → ℝ) (s : State) (p : Move → ℝ) (j : Move) :
    expected v s p (pureMove j) = ∑ i ∈ moves, p i * entry v s i j := by
  unfold expected
  have hswap : ∀ i, ∑ k ∈ moves, p i * pureMove j k * entry v s i k = p i * entry v s i j := by
    intro i
    rw [sum_moves]
    cases j <;> simp [pureMove]
  simp_rw [hswap]

private lemma expected_ge_of_pure {v : State → ℝ} {s : State} {p q : Move → ℝ} {c : ℝ}
    (hq : IsMixed s.2 q)
    (h : ∀ j : Move, j.cost ≤ s.2 → c ≤ ∑ i ∈ moves, p i * entry v s i j) :
    c ≤ expected v s p q := by
  have h1 : expected v s p q = ∑ j ∈ moves, q j * (∑ i ∈ moves, p i * entry v s i j) := by
    unfold expected
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have h2 : ∑ j ∈ moves, q j * c ≤ ∑ j ∈ moves, q j * (∑ i ∈ moves, p i * entry v s i j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j.cost ≤ s.2
    · exact mul_le_mul_of_nonneg_left (h j hj) (hq.1 j)
    · have hqj : q j = 0 := hq.2.2 j (Nat.lt_of_not_le hj)
      simp [hqj]
  rw [← Finset.sum_mul, hq.2.1, one_mul] at h2
  exact h2

private lemma expected_le_of_pure {v : State → ℝ} {s : State} {p q : Move → ℝ} {c : ℝ}
    (hp : IsMixed s.1 p)
    (h : ∀ i : Move, i.cost ≤ s.1 → ∑ j ∈ moves, q j * entry v s i j ≤ c) :
    expected v s p q ≤ c := by
  have h1 : expected v s p q = ∑ i ∈ moves, p i * (∑ j ∈ moves, q j * entry v s i j) := by
    unfold expected
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ∑ i ∈ moves, p i * (∑ j ∈ moves, q j * entry v s i j) ≤ ∑ i ∈ moves, p i * c := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.cost ≤ s.1
    · exact mul_le_mul_of_nonneg_left (h i hi) (hp.1 i)
    · have hpi : p i = 0 := hp.2.2 i (Nat.lt_of_not_le hi)
      simp [hpi]
  rw [← Finset.sum_mul, hp.2.1, one_mul] at h2
  exact h2

private lemma entry_abs_le_one {v : State → ℝ} (hv : ∀ t, |v t| ≤ 1) (s : State) (i j : Move) :
    |entry v s i j| ≤ 1 := by
  unfold entry
  cases outcome s i j with
  | win₁ => norm_num
  | win₂ => norm_num
  | next t => exact hv t

private lemma expected_abs_le {v : State → ℝ} {s : State} {p q : Move → ℝ} {M : ℝ}
    (hp : IsMixed s.1 p) (hq : IsMixed s.2 q)
    (hM : ∀ i j, |entry v s i j| ≤ M) :
    |expected v s p q| ≤ M := by
  unfold expected
  calc
    |∑ i ∈ moves, ∑ j ∈ moves, p i * q j * entry v s i j|
      ≤ ∑ i ∈ moves, |∑ j ∈ moves, p i * q j * entry v s i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ moves, ∑ j ∈ moves, |p i * q j * entry v s i j| := by
        refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * M := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 i), abs_of_nonneg (hq.1 j)]
        exact mul_le_mul_of_nonneg_left (hM i j) (mul_nonneg (hp.1 i) (hq.1 j))
    _ = M := by
        have h : ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * M =
            (∑ i ∈ moves, p i) * (∑ j ∈ moves, q j) * M := by
          rw [sum_moves]
          simp only [sum_moves]
          ring
        rw [h, hp.2.1, hq.2.1]
        ring

private lemma expected_mono {v₁ v₂ : State → ℝ} (h : ∀ t, v₁ t ≤ v₂ t)
    {s : State} {p q : Move → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m) :
    expected v₁ s p q ≤ expected v₂ s p q := by
  unfold expected
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp i) (hq j))
  unfold entry
  cases outcome s i j with
  | win₁ => exact le_rfl
  | win₂ => exact le_rfl
  | next t => exact h t

private lemma expected_sub_abs_le {v₁ v₂ : State → ℝ} {s : State} {p q : Move → ℝ} {ε : ℝ}
    (hp : IsMixed s.1 p) (hq : IsMixed s.2 q)
    (hε : ∀ i j, |entry v₁ s i j - entry v₂ s i j| ≤ ε) :
    |expected v₁ s p q - expected v₂ s p q| ≤ ε := by
  have hsub : expected v₁ s p q - expected v₂ s p q =
      ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * (entry v₁ s i j - entry v₂ s i j) := by
    unfold expected
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub]
  calc
    |∑ i ∈ moves, ∑ j ∈ moves, p i * q j * (entry v₁ s i j - entry v₂ s i j)|
      ≤ ∑ i ∈ moves, |∑ j ∈ moves, p i * q j * (entry v₁ s i j - entry v₂ s i j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ moves, ∑ j ∈ moves, |p i * q j * (entry v₁ s i j - entry v₂ s i j)| := by
        refine Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * ε := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 i), abs_of_nonneg (hq.1 j)]
        exact mul_le_mul_of_nonneg_left (hε i j) (mul_nonneg (hp.1 i) (hq.1 j))
    _ = ε := by
        have h : ∑ i ∈ moves, ∑ j ∈ moves, p i * q j * ε =
            (∑ i ∈ moves, p i) * (∑ j ∈ moves, q j) * ε := by
          rw [sum_moves]
          simp only [sum_moves]
          ring
        rw [h, hp.2.1, hq.2.1]
        ring

/-! ### Section 2: Saddle points and the von Neumann minimax theorem -/

private def IsSaddle (v : State → ℝ) (s : State) (val : ℝ) (p q : Move → ℝ) : Prop :=
  IsMixed s.1 p ∧ IsMixed s.2 q ∧
    (∀ q', IsMixed s.2 q' → val ≤ expected v s p q') ∧
    (∀ p', IsMixed s.1 p' → expected v s p' q ≤ val)

private lemma isSaddle_val_unique {v : State → ℝ} {s : State} {val₁ val₂ : ℝ}
    {p₁ q₁ p₂ q₂ : Move → ℝ} (h₁ : IsSaddle v s val₁ p₁ q₁) (h₂ : IsSaddle v s val₂ p₂ q₂) :
    val₁ = val₂ := by
  have hle : val₁ ≤ val₂ := le_trans (h₁.2.2.1 q₂ h₂.2.1) (h₂.2.2.2 p₁ h₁.1)
  have hge : val₂ ≤ val₁ := le_trans (h₂.2.2.1 q₁ h₁.2.1) (h₁.2.2.2 p₂ h₂.1)
  linarith

private def simplexFin3 (e : ℕ) : Set (Fin 3 → ℝ) :=
  { x | (∀ k, 0 ≤ x k) ∧ (∑ k : Fin 3, x k = 1) ∧ ∀ k, e < (ofFin3 k).cost → x k = 0 }

private lemma simplexFin3_nonempty (e : ℕ) : (simplexFin3 e).Nonempty := by
  refine ⟨fun k => if k = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro k; dsimp only; split_ifs <;> norm_num
  · rw [sum_fin3]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp [h10, h20]
  · intro k hk
    have hk0 : k ≠ 0 := by
      intro heq
      subst heq
      simp [ofFin3_zero, Move.cost] at hk
    simp [hk0]

private lemma simplexFin3_convex (e : ℕ) : Convex ℝ (simplexFin3 e) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
  · intro k hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 k hk, hy.2.2 k hk, mul_zero,
      add_zero]

private lemma simplexFin3_isCompact (e : ℕ) : IsCompact (simplexFin3 e) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : simplexFin3 e ⊆ Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 := by
    intro x hx k _
    refine ⟨hx.1 k, ?_⟩
    have hsum := hx.2.1
    rw [sum_fin3] at hsum
    have h0 := hx.1 0
    have h1 := hx.1 1
    have h2 := hx.1 2
    match k with
    | ⟨0, _⟩ => change x 0 ≤ 1; linarith
    | ⟨1, _⟩ => change x 1 ≤ 1; linarith
    | ⟨2, _⟩ => change x 2 ≤ 1; linarith
  have hcl : IsClosed (simplexFin3 e) := by
    have h1 : IsClosed { x : Fin 3 → ℝ | ∀ k, 0 ≤ x k } := by
      have heq : { x : Fin 3 → ℝ | ∀ k, 0 ≤ x k } = ⋂ k : Fin 3, { x : Fin 3 → ℝ | (0 : ℝ) ≤ x k } := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed { x : Fin 3 → ℝ | ∑ k : Fin 3, x k = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
    have h3 : IsClosed { x : Fin 3 → ℝ | ∀ k, e < (ofFin3 k).cost → x k = 0 } := by
      have heq : { x : Fin 3 → ℝ | ∀ k, e < (ofFin3 k).cost → x k = 0 } =
          ⋂ k : Fin 3, ⋂ _ : e < (ofFin3 k).cost, { x : Fin 3 → ℝ | x k = 0 } := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply k) continuous_const
    have hset : simplexFin3 e =
        ({ x : Fin 3 → ℝ | ∀ k, 0 ≤ x k } ∩ { x : Fin 3 → ℝ | ∑ k : Fin 3, x k = 1 }) ∩
        { x : Fin 3 → ℝ | ∀ k, e < (ofFin3 k).cost → x k = 0 } := by
      ext x; simp [simplexFin3, and_assoc]
    rw [hset]
    exact (h1.inter h2).inter h3
  exact hbox.of_isClosed_subset hcl hsub

private lemma isMixed_of_simplexFin3 {e : ℕ} {x : Fin 3 → ℝ} (hx : x ∈ simplexFin3 e) :
    IsMixed e (fun m => x (toFin3 m)) := by
  refine ⟨fun m => hx.1 (toFin3 m), ?_, ?_⟩
  · rw [sum_moves_eq_sum_fin3]
    simp_rw [toFin3_ofFin3]
    exact hx.2.1
  · intro m hm
    apply hx.2.2 (toFin3 m)
    rw [ofFin3_toFin3]
    exact hm

private lemma simplexFin3_of_isMixed {e : ℕ} {p : Move → ℝ} (hp : IsMixed e p) :
    (fun k => p (ofFin3 k)) ∈ simplexFin3 e := by
  refine ⟨fun k => hp.1 (ofFin3 k), ?_, ?_⟩
  · rw [← sum_moves_eq_sum_fin3]
    exact hp.2.1
  · intro k hk
    exact hp.2.2 (ofFin3 k) hk

private lemma exists_saddle (v : State → ℝ) (s : State) :
    ∃ (val : ℝ) (p q : Move → ℝ), IsSaddle v s val p q := by
  let L₂ : Finset (Fin 3) := Finset.univ.filter fun k => (ofFin3 k).cost ≤ s.2
  have h0L₂ : (0 : Fin 3) ∈ L₂ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ofFin3_zero, Move.cost]⟩
  let pay : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x j => ∑ i : Fin 3, x i * entry v s (ofFin3 i) (ofFin3 j)
  have hpay_cont : ∀ j : Fin 3, Continuous (fun x => pay x j) := fun j =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  let f : (Fin 3 → ℝ) → ℝ := fun x =>
    min (pay x 0) (min (if 2 ≤ s.2 then pay x 1 else pay x 0) (if 1 ≤ s.2 then pay x 2 else pay x 0))
  have hf_cont : Continuous f := by
    refine (hpay_cont 0).min ?_
    refine Continuous.min ?_ ?_
    · split_ifs
      · exact hpay_cont 1
      · exact hpay_cont 0
    · split_ifs
      · exact hpay_cont 2
      · exact hpay_cont 0
  have hf_le : ∀ x (j : Fin 3), j ∈ L₂ → f x ≤ pay x j := by
    intro x j hj
    simp only [L₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    fin_cases j
    · exact min_le_left _ _
    · have h2 : 2 ≤ s.2 := by simpa [ofFin3_one, Move.cost] using hj
      refine le_trans (min_le_right _ _) ?_
      rw [if_pos h2]
      exact min_le_left _ _
    · have h1 : 1 ≤ s.2 := by simpa [ofFin3_two, Move.cost] using hj
      refine le_trans (min_le_right _ _) ?_
      refine le_trans (min_le_right _ _) ?_
      rw [if_pos h1]
      exact le_rfl
  have hle_f : ∀ x c, (∀ j : Fin 3, j ∈ L₂ → c ≤ pay x j) → c ≤ f x := by
    intro x c hc
    refine le_min (hc 0 h0L₂) (le_min ?_ ?_)
    · split_ifs with h2
      · exact hc 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ofFin3_one, Move.cost]⟩)
      · exact hc 0 h0L₂
    · split_ifs with h1
      · exact hc 2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ofFin3_two, Move.cost]⟩)
      · exact hc 0 h0L₂
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    (simplexFin3_isCompact s.1).exists_isMaxOn (simplexFin3_nonempty s.1) hf_cont.continuousOn
  let val : ℝ := f xStar
  let pStar : Move → ℝ := fun m => xStar (toFin3 m)
  have hpStar : IsMixed s.1 pStar := isMixed_of_simplexFin3 hxStar_mem
  have hpStar_ge : ∀ q', IsMixed s.2 q' → val ≤ expected v s pStar q' := by
    intro q' hq'
    refine expected_ge_of_pure hq' fun j hj => ?_
    have hjL : toFin3 j ∈ L₂ := by
      simp only [L₂, Finset.mem_filter, Finset.mem_univ, true_and, ofFin3_toFin3]
      exact hj
    have hsum : ∑ i ∈ moves, pStar i * entry v s i j = pay xStar (toFin3 j) := by
      rw [sum_moves_eq_sum_fin3]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pStar, toFin3_ofFin3, ofFin3_toFin3]
    rw [hsum]
    exact hf_le xStar (toFin3 j) hjL
  -- Now construct approximate optimal strategies for Player 2 via Hahn-Banach
  let Φ : (Fin 3 → ℝ) → (↥L₂ → ℝ) := fun x j => pay x j.1
  have hΦ_cont : Continuous Φ := continuous_pi fun j => hpay_cont j.1
  let K : Set (↥L₂ → ℝ) := Φ '' simplexFin3 s.1
  have hK_comp : IsCompact K := (simplexFin3_isCompact s.1).image hΦ_cont
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, simplexFin3_convex s.1 hx hy ha hb hab, ?_⟩
    funext j
    simp only [Φ, pay, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ simplexFin3 s.2, ∀ p', IsMixed s.1 p' →
        expected v s p' (fun m => y (toFin3 m)) ≤ val + ε := by
    intro ε hε
    let C : Set (↥L₂ → ℝ) := { w | ∀ j : ↥L₂, val + ε ≤ w j }
    have hC_conv : Convex ℝ C := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab j
      calc
        val + ε = a * (val + ε) + b * (val + ε) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * w₁ j + b * w₂ j :=
          add_le_add (mul_le_mul_of_nonneg_left (hw₁ j) ha) (mul_le_mul_of_nonneg_left (hw₂ j) hb)
    have hC_cl : IsClosed C := by
      have heq : C = ⋂ j : ↥L₂, { w : ↥L₂ → ℝ | val + ε ≤ w j } := by
        ext w; simp [C]
      rw [heq]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have hdisj : Disjoint K C := by
      rw [Set.disjoint_left]
      rintro u ⟨x, hx, rfl⟩ huC
      have hfx : val + ε ≤ f x := hle_f x (val + ε) fun j hj => huC ⟨j, hj⟩
      have hmax : f x ≤ val := hxStar_max hx
      linarith
    obtain ⟨ℓ, a, b, hKlt, hab, hCgt⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_cl hdisj
    let c : ↥L₂ → ℝ := fun j => ℓ (Pi.single j 1)
    have hℓ_eq : ∀ u : ↥L₂ → ℝ, ℓ u = ∑ j : ↥L₂, c j * u j := by
      intro u
      have hu : u = ∑ j : ↥L₂, u j • Pi.single j (1 : ℝ) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc_nonneg : ∀ j : ↥L₂, 0 ≤ c j := by
      intro j
      by_contra hneg
      push Not at hneg
      let t : ℝ := max 0 ((b - ℓ (fun _ => val + ε)) / c j) + 1
      have ht_pos : 0 < t := by positivity
      let w : ↥L₂ → ℝ := (fun _ => val + ε) + t • Pi.single j 1
      have hwC : w ∈ C := by
        intro k
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · linarith
        · linarith
      have hlt : b < ℓ w := hCgt w hwC
      have hlw : ℓ w = ℓ (fun _ => val + ε) + t * c j := by
        simp [w, map_add, map_smul, smul_eq_mul, c]
      have ht_ge : (b - ℓ (fun _ => val + ε)) / c j < t := by
        have h1 : (b - ℓ (fun _ => val + ε)) / c j ≤ max 0 ((b - ℓ (fun _ => val + ε)) / c j) :=
          le_max_right _ _
        linarith
      have hmul : t * c j < ((b - ℓ (fun _ => val + ε)) / c j) * c j :=
        mul_lt_mul_of_neg_right ht_ge hneg
      have hcancel : ((b - ℓ (fun _ => val + ε)) / c j) * c j = b - ℓ (fun _ => val + ε) :=
        div_mul_cancel₀ _ (ne_of_lt hneg)
      linarith
    let S : ℝ := ∑ j : ↥L₂, c j
    have hS_pos : 0 < S := by
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ => hc_nonneg j
      rcases lt_or_eq_of_le hS_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hc0 : ∀ j : ↥L₂, c j = 0 := by
          intro j
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc_nonneg k)).mp hzero.symm
          exact h j (Finset.mem_univ j)
        have hℓ0 : ∀ u, ℓ u = 0 := by
          intro u
          rw [hℓ_eq]
          simp [hc0]
        have h1 : 0 < a := by simpa [hℓ0] using hKlt (Φ xStar) ⟨xStar, hxStar_mem, rfl⟩
        have h2 : b < 0 := by simpa [hℓ0] using hCgt (fun _ => val + ε) (fun _ => le_rfl)
        linarith
    let y : Fin 3 → ℝ := fun k => if hk : k ∈ L₂ then c ⟨k, hk⟩ / S else 0
    have hy_mem : y ∈ simplexFin3 s.2 := by
      refine ⟨?_, ?_, ?_⟩
      · intro k
        dsimp only [y]
        split_ifs with hk
        · exact div_nonneg (hc_nonneg ⟨k, hk⟩) (le_of_lt hS_pos)
        · exact le_rfl
      · have hsum : ∑ k : Fin 3, y k = (∑ j : ↥L₂, c j) / S := by
          rw [Finset.sum_div]
          calc
            ∑ k : Fin 3, y k = ∑ k ∈ L₂, y k := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              simp [y, hk]
            _ = ∑ j : ↥L₂, c j / S := by
              rw [← Finset.sum_attach L₂]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [y, j.2]
        rw [hsum]
        exact div_self (ne_of_gt hS_pos)
      · intro k hk
        have hkL : k ∉ L₂ := by
          simp only [L₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          exact hk
        simp [y, hkL]
    refine ⟨y, hy_mem, fun p' hp' => ?_⟩
    let x' : Fin 3 → ℝ := fun k => p' (ofFin3 k)
    have hx' : x' ∈ simplexFin3 s.1 := simplexFin3_of_isMixed hp'
    have hexp : expected v s p' (fun m => y (toFin3 m)) = ℓ (Φ x') / S := by
      rw [hℓ_eq]
      have h1 : expected v s p' (fun m => y (toFin3 m)) = ∑ k : Fin 3, y k * pay x' k := by
        unfold expected
        rw [Finset.sum_comm, sum_moves_eq_sum_fin3]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_moves_eq_sum_fin3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [x', toFin3_ofFin3]
        ring
      rw [h1, Finset.sum_div]
      calc
        ∑ k : Fin 3, y k * pay x' k = ∑ k ∈ L₂, y k * pay x' k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp [y, hk]
        _ = ∑ j : ↥L₂, c j * Φ x' j / S := by
          rw [← Finset.sum_attach L₂]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [y, j.2, Φ]
          ring
    rw [hexp]
    have hlt1 : ℓ (Φ x') < a := hKlt (Φ x') ⟨x', hx', rfl⟩
    have hlt2 : b < ℓ (fun _ => val + ε) := hCgt (fun _ => val + ε) (fun _ => le_rfl)
    have hconst : ℓ (fun _ => val + ε) = S * (val + ε) := by
      rw [hℓ_eq, ← Finset.sum_mul]
    have hlt3 : ℓ (Φ x') < S * (val + ε) := by linarith
    exact le_of_lt ((div_lt_iff₀ hS_pos).mpr (by linarith))
  -- Extract a limit point of y_n as n → ∞
  choose ySeq hySeq_mem hySeq_le using fun n : ℕ =>
    happrox (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨yStar, hyStar_mem, φ, hφ_mono, hφ_lim⟩ :=
    (simplexFin3_isCompact s.2).tendsto_subseq hySeq_mem
  let qStar : Move → ℝ := fun m => yStar (toFin3 m)
  have hqStar : IsMixed s.2 qStar := isMixed_of_simplexFin3 hyStar_mem
  refine ⟨val, pStar, qStar, hpStar, hqStar, hpStar_ge, fun p' hp' => ?_⟩
  have hcont_exp : Continuous (fun y : Fin 3 → ℝ => expected v s p' (fun m => y (toFin3 m))) := by
    unfold expected
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (continuous_apply (toFin3 j))).mul continuous_const
  have hlim_lhs : Filter.Tendsto
      (fun n => expected v s p' (fun m => ySeq (φ n) (toFin3 m)))
      Filter.atTop (nhds (expected v s p' qStar)) :=
    (hcont_exp.tendsto yStar).comp hφ_lim
  have hlim_eps : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_mono.tendsto_atTop
  have hlim_rhs : Filter.Tendsto (fun n : ℕ => val + 1 / ((φ n : ℝ) + 1))
      Filter.atTop (nhds val) := by
    simpa using tendsto_const_nhds.add hlim_eps
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun n =>
    hySeq_le (φ n) p' hp')

/-! ### Section 3: Bellman operator T and extremal fixed points -/

private noncomputable def T (v : State → ℝ) (s : State) : ℝ :=
  (exists_saddle v s).choose

private lemma T_exists_saddle (v : State → ℝ) (s : State) :
    ∃ p q, IsSaddle v s (T v s) p q :=
  (exists_saddle v s).choose_spec

private lemma T_eq_of_isSaddle {v : State → ℝ} {s : State} {val : ℝ} {p q : Move → ℝ}
    (h : IsSaddle v s val p q) : T v s = val := by
  obtain ⟨p', q', h'⟩ := T_exists_saddle v s
  exact isSaddle_val_unique h' h

private lemma T_mono {v₁ v₂ : State → ℝ} (h : ∀ t, v₁ t ≤ v₂ t) (s : State) :
    T v₁ s ≤ T v₂ s := by
  obtain ⟨p₁, q₁, h₁⟩ := T_exists_saddle v₁ s
  obtain ⟨p₂, q₂, h₂⟩ := T_exists_saddle v₂ s
  calc
    T v₁ s ≤ expected v₁ s p₁ q₂ := h₁.2.2.1 q₂ h₂.2.1
    _ ≤ expected v₂ s p₁ q₂ := expected_mono h h₁.1.1 h₂.2.1.1
    _ ≤ T v₂ s := h₂.2.2.2 p₁ h₁.1

private lemma T_abs_le_one {v : State → ℝ} (hv : ∀ t, |v t| ≤ 1) (s : State) :
    |T v s| ≤ 1 := by
  obtain ⟨p, q, h⟩ := T_exists_saddle v s
  have heq : expected v s p q = T v s :=
    le_antisymm (h.2.2.2 p h.1) (h.2.2.1 q h.2.1)
  rw [← heq]
  exact expected_abs_le h.1 h.2.1 (entry_abs_le_one hv s)

private def negSwap (v : State → ℝ) (s : State) : ℝ := -v (s.2, s.1)

private lemma entry_negSwap (v : State → ℝ) (s : State) (i j : Move) :
    entry (negSwap v) s i j = -entry v (s.2, s.1) j i := by
  cases i <;> cases j <;> simp [entry, outcome, negSwap]

private lemma expected_negSwap (v : State → ℝ) (s : State) (p q : Move → ℝ) :
    expected (negSwap v) s p q = -expected v (s.2, s.1) q p := by
  unfold expected
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_negSwap]
  ring

private lemma isSaddle_negSwap {v : State → ℝ} {s : State} {val : ℝ} {p q : Move → ℝ}
    (h : IsSaddle v (s.2, s.1) val p q) :
    IsSaddle (negSwap v) s (-val) q p := by
  refine ⟨h.2.1, h.1, ?_, ?_⟩
  · intro q' hq'
    rw [expected_negSwap]
    exact neg_le_neg (h.2.2.2 q' hq')
  · intro p' hp'
    rw [expected_negSwap]
    exact neg_le_neg (h.2.2.1 p' hp')

private lemma T_negSwap (v : State → ℝ) (s : State) :
    T (negSwap v) s = negSwap (T v) s := by
  obtain ⟨p, q, h⟩ := T_exists_saddle v (s.2, s.1)
  exact T_eq_of_isSaddle (isSaddle_negSwap h)

private def IsMonoState (v : State → ℝ) : Prop :=
  ∀ {x₁ x₂ y₁ y₂ : ℕ}, x₁ ≤ x₂ → y₂ ≤ y₁ → v (x₁, y₁) ≤ v (x₂, y₂)

private lemma T_isMonoState {v : State → ℝ} (hv : IsMonoState v) : IsMonoState (T v) := by
  intro x₁ x₂ y₁ y₂ hx hy
  obtain ⟨p₁, q₁, h₁⟩ := T_exists_saddle v (x₁, y₁)
  obtain ⟨p₂, q₂, h₂⟩ := T_exists_saddle v (x₂, y₂)
  have hp₁' : IsMixed x₂ p₁ := isMixed_of_le hx h₁.1
  have hq₂' : IsMixed y₁ q₂ := isMixed_of_le hy h₂.2.1
  calc
    T v (x₁, y₁) ≤ expected v (x₁, y₁) p₁ q₂ := h₁.2.2.1 q₂ hq₂'
    _ ≤ expected v (x₂, y₂) p₁ q₂ := by
      unfold expected
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h₁.1.1 i) (h₂.2.1.1 j))
      cases i <;> cases j <;> simp only [entry, outcome, le_refl]
      all_goals exact hv (by omega) (by omega)
    _ ≤ T v (x₂, y₂) := h₂.2.2.2 p₁ hp₁'

private def neighbors (s : State) : Finset State :=
  {(s.1 + 1, s.2 + 1), (s.1 - 2, s.2 - 2), (s.1 - 1, s.2 - 1),
   (s.1 + 1, s.2 - 1), (s.1 - 1, s.2 + 1), (s.1 - 2, s.2 - 1), (s.1 - 1, s.2 - 2)}

private lemma T_sub_abs_le {v₁ v₂ : State → ℝ} {s : State} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t ∈ neighbors s, |v₁ t - v₂ t| ≤ ε) :
    |T v₁ s - T v₂ s| ≤ ε := by
  have hentry : ∀ i j, |entry v₁ s i j - entry v₂ s i j| ≤ ε := by
    intro i j
    cases i <;> cases j <;> simp only [entry, outcome, sub_self, abs_zero]
    all_goals first
      | exact hε
      | exact h _ (by simp [neighbors])
  obtain ⟨p₁, q₁, h₁⟩ := T_exists_saddle v₁ s
  obtain ⟨p₂, q₂, h₂⟩ := T_exists_saddle v₂ s
  have hle1 : T v₁ s - T v₂ s ≤ ε := by
    have hA : T v₁ s ≤ expected v₁ s p₁ q₂ := h₁.2.2.1 q₂ h₂.2.1
    have hB : expected v₂ s p₁ q₂ ≤ T v₂ s := h₂.2.2.2 p₁ h₁.1
    have hC := (abs_le.mp (expected_sub_abs_le h₁.1 h₂.2.1 hentry)).2
    linarith
  have hle2 : T v₂ s - T v₁ s ≤ ε := by
    have hA : T v₂ s ≤ expected v₂ s p₂ q₁ := h₂.2.2.1 q₁ h₁.2.1
    have hB : expected v₁ s p₂ q₁ ≤ T v₁ s := h₁.2.2.2 p₂ h₂.1
    have hC := (abs_le.mp (expected_sub_abs_le h₂.1 h₁.2.1 (fun i j => by
      rw [abs_sub_comm]; exact hentry i j))).2
    linarith
  exact abs_le.mpr ⟨by linarith, hle1⟩

private noncomputable def vIter : ℕ → State → ℝ
  | 0 => fun _ => -1
  | n + 1 => T (vIter n)

private noncomputable def wIter : ℕ → State → ℝ
  | 0 => fun _ => 1
  | n + 1 => T (wIter n)

private lemma vIter_abs_le_one (n : ℕ) (s : State) : |vIter n s| ≤ 1 := by
  induction n generalizing s with
  | zero => simp [vIter]
  | succ n ih => exact T_abs_le_one ih s

private lemma wIter_abs_le_one (n : ℕ) (s : State) : |wIter n s| ≤ 1 := by
  induction n generalizing s with
  | zero => simp [wIter]
  | succ n ih => exact T_abs_le_one ih s

private lemma vIter_mono_n : ∀ n s, vIter n s ≤ vIter (n + 1) s := by
  intro n
  induction n with
  | zero =>
    intro s
    have h := (abs_le.mp (vIter_abs_le_one 1 s)).1
    simpa [vIter] using h
  | succ n ih =>
    intro s
    exact T_mono ih s

private lemma wIter_anti_n : ∀ n s, wIter (n + 1) s ≤ wIter n s := by
  intro n
  induction n with
  | zero =>
    intro s
    have h := (abs_le.mp (wIter_abs_le_one 1 s)).2
    simpa [wIter] using h
  | succ n ih =>
    intro s
    exact T_mono ih s

private lemma vIter_eq_negSwap_wIter : ∀ n s, vIter n s = negSwap (wIter n) s := by
  intro n
  induction n with
  | zero =>
    intro s
    simp [vIter, wIter, negSwap]
  | succ n ih =>
    intro s
    change T (vIter n) s = negSwap (T (wIter n)) s
    have hfun : vIter n = negSwap (wIter n) := funext ih
    rw [hfun, T_negSwap]

private lemma vIter_isMonoState : ∀ n, IsMonoState (vIter n) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; exact le_rfl
  | succ n ih => exact T_isMonoState ih

private lemma wIter_isMonoState : ∀ n, IsMonoState (wIter n) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; exact le_rfl
  | succ n ih => exact T_isMonoState ih

private noncomputable def vLo (s : State) : ℝ := ⨆ n : ℕ, vIter n s

private noncomputable def vHi (s : State) : ℝ := ⨅ n : ℕ, wIter n s

private lemma vIter_bddAbove (s : State) : BddAbove (Set.range fun n => vIter n s) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (vIter_abs_le_one n s)).2⟩

private lemma wIter_bddBelow (s : State) : BddBelow (Set.range fun n => wIter n s) :=
  ⟨-1, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (wIter_abs_le_one n s)).1⟩

private lemma tendsto_vIter (s : State) :
    Filter.Tendsto (fun n => vIter n s) Filter.atTop (nhds (vLo s)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => vIter_mono_n n s) (vIter_bddAbove s)

private lemma tendsto_wIter (s : State) :
    Filter.Tendsto (fun n => wIter n s) Filter.atTop (nhds (vHi s)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => wIter_anti_n n s) (wIter_bddBelow s)

private lemma vLo_abs_le_one (s : State) : |vLo s| ≤ 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_trans (abs_le.mp (vIter_abs_le_one 0 s)).1 (le_ciSup (vIter_bddAbove s) 0)
  · exact ciSup_le fun n => (abs_le.mp (vIter_abs_le_one n s)).2

private lemma vHi_abs_le_one (s : State) : |vHi s| ≤ 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_ciInf fun n => (abs_le.mp (wIter_abs_le_one n s)).1
  · exact le_trans (ciInf_le (wIter_bddBelow s) 0) (abs_le.mp (wIter_abs_le_one 0 s)).2

private lemma T_tendsto_of_pointwise {u : ℕ → State → ℝ} {f : State → ℝ}
    (hu : ∀ t, Filter.Tendsto (fun n => u n t) Filter.atTop (nhds (f t))) (s : State) :
    Filter.Tendsto (fun n => T (u n) s) Filter.atTop (nhds (T f s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : ∀ t ∈ neighbors s, ∃ N, ∀ n ≥ N, |u n t - f t| ≤ ε / 2 := by
    intro t _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hu t)) (ε / 2) (by linarith)
    exact ⟨N, fun n hn => le_of_lt (by simpa [Real.dist_eq] using hN n hn)⟩
  choose N hN using hfin
  let Nmax : ℕ := (neighbors s).attach.sup fun t => N t.1 t.2
  refine ⟨Nmax, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hle : |T (u n) s - T f s| ≤ ε / 2 := by
    refine T_sub_abs_le (by linarith) fun t ht => ?_
    have htN : N t ht ≤ Nmax :=
      Finset.le_sup (f := fun x : {t // t ∈ neighbors s} => N x.1 x.2)
        (Finset.mem_attach _ ⟨t, ht⟩)
    exact hN t ht n (le_trans htN hn)
  linarith

private lemma T_vLo (s : State) : T vLo s = vLo s := by
  have h1 := T_tendsto_of_pointwise tendsto_vIter s
  have h2 : Filter.Tendsto (fun n => T (vIter n) s) Filter.atTop (nhds (vLo s)) :=
    (tendsto_vIter s).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

private lemma T_vHi (s : State) : T vHi s = vHi s := by
  have h1 := T_tendsto_of_pointwise tendsto_wIter s
  have h2 : Filter.Tendsto (fun n => T (wIter n) s) Filter.atTop (nhds (vHi s)) :=
    (tendsto_wIter s).comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

private lemma vLo_eq_negSwap_vHi (s : State) : vLo s = negSwap vHi s := by
  have h1 := tendsto_vIter s
  have h2 : Filter.Tendsto (fun n => -wIter n (s.2, s.1)) Filter.atTop (nhds (-vHi (s.2, s.1))) :=
    (tendsto_wIter (s.2, s.1)).neg
  have heq : (fun n => vIter n s) = (fun n => -wIter n (s.2, s.1)) :=
    funext fun n => vIter_eq_negSwap_wIter n s
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma vHi_eq_negSwap_vLo (s : State) : vHi s = negSwap vLo s := by
  have h := vLo_eq_negSwap_vHi (s.2, s.1)
  simp only [negSwap] at h ⊢
  linarith

private lemma vLo_isMonoState : IsMonoState vLo := by
  intro x₁ x₂ y₁ y₂ hx hy
  exact le_of_tendsto_of_tendsto (tendsto_vIter _) (tendsto_vIter _)
    (Filter.Eventually.of_forall fun n => vIter_isMonoState n hx hy)

private lemma vHi_isMonoState : IsMonoState vHi := by
  intro x₁ x₂ y₁ y₂ hx hy
  exact le_of_tendsto_of_tendsto (tendsto_wIter _) (tendsto_wIter _)
    (Filter.Eventually.of_forall fun n => wIter_isMonoState n hx hy)

private lemma vLo_le_vHi (s : State) : vLo s ≤ vHi s := by
  have h : ∀ n t, vIter n t ≤ wIter n t := by
    intro n
    induction n with
    | zero => intro t; norm_num [vIter, wIter]
    | succ n ih => intro t; exact T_mono ih t
  exact le_of_tendsto_of_tendsto (tendsto_vIter s) (tendsto_wIter s)
    (Filter.Eventually.of_forall fun n => h n s)

private lemma bounds_of_isSolution {v : State → ℝ} {σ τ : State → Move → ℝ}
    (hsol : IsSolution v σ τ) (s : State) :
    vLo s ≤ v s ∧ v s ≤ vHi s := by
  have hT : ∀ t, T v t = v t := fun t => T_eq_of_isSaddle (hsol.2 t)
  have hlo : ∀ n t, vIter n t ≤ v t := by
    intro n
    induction n with
    | zero => intro t; exact (abs_le.mp (hsol.1 t)).1
    | succ n ih => intro t; rw [← hT t]; exact T_mono ih t
  have hhi : ∀ n t, v t ≤ wIter n t := by
    intro n
    induction n with
    | zero => intro t; exact (abs_le.mp (hsol.1 t)).2
    | succ n ih => intro t; rw [← hT t]; exact T_mono ih t
  exact ⟨ciSup_le fun n => hlo n s, le_ciInf fun n => hhi n s⟩

private lemma exists_isSolution :
    ∃ (v : State → ℝ) (σ τ : State → Move → ℝ), IsSolution v σ τ := by
  choose σ τ hst using fun s => T_exists_saddle vLo s
  refine ⟨vLo, σ, τ, vLo_abs_le_one, fun s => ?_⟩
  have h := hst s
  rw [T_vLo] at h
  exact h

/-! ### Section 4: Fixed-point consequences, dominating cones, and small-state bounds -/

private lemma le_of_fixed_pure {f : State → ℝ} (hf : ∀ s, T f s = f s)
    {s : State} {p : Move → ℝ} {c : ℝ}
    (hp : IsMixed s.1 p)
    (h : ∀ j : Move, j.cost ≤ s.2 → c ≤ ∑ i ∈ moves, p i * entry f s i j) :
    c ≤ f s := by
  obtain ⟨p', q', hst⟩ := T_exists_saddle f s
  rw [hf s] at hst
  exact le_trans (expected_ge_of_pure hst.2.1 h) (hst.2.2.2 p hp)

private lemma ge_of_fixed_pure {f : State → ℝ} (hf : ∀ s, T f s = f s)
    {s : State} {q : Move → ℝ} {c : ℝ}
    (hq : IsMixed s.2 q)
    (h : ∀ i : Move, i.cost ≤ s.1 → ∑ j ∈ moves, q j * entry f s i j ≤ c) :
    f s ≤ c := by
  obtain ⟨p', q', hst⟩ := T_exists_saddle f s
  rw [hf s] at hst
  exact le_trans (hst.2.2.1 q hq) (expected_le_of_pure hst.1 h)

private lemma dom_left {f : State → ℝ} (habs : ∀ s, |f s| ≤ 1) (hf : ∀ s, T f s = f s) :
    ∀ y x, 2 * y + 2 ≤ x → f (x, y) = 1 := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hx
    refine le_antisymm (abs_le.mp (habs (x, y))).2 ?_
    refine le_of_fixed_pure hf (isMixed_pureMove (m := .attack) (by simp [Move.cost]; omega)) ?_
    intro j hj
    rw [sum_moves]
    cases j with
    | gather => simp [pureMove, entry, outcome]
    | attack =>
      have hy2 : 2 ≤ y := by simpa [Move.cost] using hj
      have h1 : f (x - 2, y - 2) = 1 := ih (y - 2) (by omega) (x - 2) (by omega)
      simp [pureMove, entry, outcome, h1]
    | defend =>
      have hy1 : 1 ≤ y := by simpa [Move.cost] using hj
      have h1 : f (x - 2, y - 1) = 1 := ih (y - 1) (by omega) (x - 2) (by omega)
      simp [pureMove, entry, outcome, h1]

private lemma dom_right {f : State → ℝ} (habs : ∀ s, |f s| ≤ 1) (hf : ∀ s, T f s = f s) :
    ∀ x y, 2 * x + 2 ≤ y → f (x, y) = -1 := by
  intro x y hxy
  have h1 : negSwap f (y, x) = 1 := by
    refine dom_left (fun s => by simp [negSwap, habs]) (fun s => ?_) x y hxy
    rw [T_negSwap]
    simp [negSwap, hf]
  simp only [negSwap] at h1
  linarith

private lemma fixed_eq_1_0 {f : State → ℝ} (hf : ∀ s, T f s = f s) (hm : IsMonoState f) :
    f (1, 0) = f (2, 1) := by
  refine le_antisymm ?_ ?_
  · refine ge_of_fixed_pure hf (isMixed_pureMove (m := .gather) (by simp [Move.cost])) ?_
    intro i hi
    rw [sum_moves]
    cases i with
    | gather => simp [pureMove, entry, outcome]
    | attack => simp [Move.cost] at hi
    | defend =>
      simp only [pureMove, entry, outcome]
      have h01 : f (0, 1) ≤ f (2, 1) := hm (by omega) (by omega)
      simp only [reduceCtorEq, ↓reduceIte, zero_mul, add_zero, one_mul]
      exact h01
  · refine le_of_fixed_pure hf (isMixed_pureMove (m := .gather) (by simp [Move.cost])) ?_
    intro j hj
    rw [sum_moves]
    cases j with
    | gather => simp [pureMove, entry, outcome]
    | attack => simp [Move.cost] at hj
    | defend => simp [Move.cost] at hj

private lemma fixed_eq_0_1 {f : State → ℝ} (hf : ∀ s, T f s = f s) (hm : IsMonoState f) :
    f (0, 1) = f (1, 2) := by
  have h : negSwap f (1, 0) = negSwap f (2, 1) :=
    fixed_eq_1_0 (fun s => by rw [T_negSwap]; simp [negSwap, hf])
      (fun hx hy => by simp only [negSwap]; exact neg_le_neg (hm hy hx))
  simp only [negSwap] at h
  linarith

private lemma fixed_eq_0_0_1_1_2_2 {f : State → ℝ} (habs : ∀ s, |f s| ≤ 1)
    (hf : ∀ s, T f s = f s) :
    f (0, 0) = f (1, 1) ∧ f (1, 1) = f (2, 2) := by
  have h20 : f (2, 0) = 1 := dom_left habs hf 0 2 (by omega)
  have h02 : f (0, 2) = -1 := dom_right habs hf 0 2 (by omega)
  have h00 : f (0, 0) = f (1, 1) := by
    refine le_antisymm ?_ ?_
    · refine ge_of_fixed_pure hf (isMixed_pureMove (m := .gather) (by simp [Move.cost])) ?_
      intro i hi
      rw [sum_moves]
      cases i with
      | gather => simp [pureMove, entry, outcome]
      | attack => simp [Move.cost] at hi
      | defend => simp [Move.cost] at hi
    · refine le_of_fixed_pure hf (isMixed_pureMove (m := .gather) (by simp [Move.cost])) ?_
      intro j hj
      rw [sum_moves]
      cases j with
      | gather => simp [pureMove, entry, outcome]
      | attack => simp [Move.cost] at hj
      | defend => simp [Move.cost] at hj
  have h11 : f (1, 1) = f (2, 2) := by
    refine le_antisymm ?_ ?_
    · refine ge_of_fixed_pure hf (isMixed_pureMove (m := .gather) (by simp [Move.cost])) ?_
      intro i hi
      rw [sum_moves]
      cases i with
      | gather => simp [pureMove, entry, outcome]
      | attack => simp [Move.cost] at hi
      | defend =>
        simp [pureMove, entry, outcome, h02]
        exact (abs_le.mp (habs (2, 2))).1
    · refine le_of_fixed_pure hf (isMixed_pureMove (m := .gather) (by simp [Move.cost])) ?_
      intro j hj
      rw [sum_moves]
      cases j with
      | gather => simp [pureMove, entry, outcome]
      | attack => simp [Move.cost] at hj
      | defend =>
        simp [pureMove, entry, outcome, h20]
        exact (abs_le.mp (habs (2, 2))).2
  exact ⟨h00, h11⟩

private def mix (a b c : ℝ) : Move → ℝ
  | .gather => a
  | .attack => b
  | .defend => c

private lemma isMixed_mix {e : ℕ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hb0 : e < 2 → b = 0) (hc0 : e < 1 → c = 0) :
    IsMixed e (mix a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m; cases m <;> simpa [mix]
  · rw [sum_moves]; simpa [mix] using hsum
  · intro m hm
    cases m with
    | gather => simp [Move.cost] at hm
    | attack => exact hb0 (by simpa [Move.cost] using hm)
    | defend => exact hc0 (by simpa [Move.cost] using hm)

private lemma vLo_x_1_nonneg {x : ℕ} (hx : 2 ≤ x) : 0 ≤ vLo (x, 1) := by
  have hp : IsMixed x (mix (1 / 2) (1 / 2) 0) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine le_of_fixed_pure T_vLo hp fun j hj => ?_
  rw [sum_moves]
  cases j with
  | gather =>
    have h1 := (abs_le.mp (vLo_abs_le_one (x + 1, 2))).1
    simp only [mix, entry, outcome]
    linarith
  | attack => simp [Move.cost] at hj
  | defend =>
    have h1 : vLo (x + 1, 0) = 1 := dom_left vLo_abs_le_one T_vLo 0 (x + 1) (by omega)
    have h2 := (abs_le.mp (vLo_abs_le_one (x - 2, 0))).1
    simp only [mix, entry, outcome, h1]
    linarith

private lemma vHi_1_y_nonpos {y : ℕ} (hy : 2 ≤ y) : vHi (1, y) ≤ 0 := by
  rw [vHi_eq_negSwap_vLo]
  simp only [negSwap]
  linarith [vLo_x_1_nonneg hy]

private lemma vHi_0_1_nonpos : vHi (0, 1) ≤ 0 := by
  rw [fixed_eq_0_1 T_vHi vHi_isMonoState]
  exact vHi_1_y_nonpos (by omega)

private lemma vHi_2_2_le : vHi (2, 2) ≤ 2 / 3 := by
  have hq : IsMixed 2 (mix (1 / 3) (1 / 3) (1 / 3)) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine ge_of_fixed_pure T_vHi hq fun i _ => ?_
  rw [sum_moves]
  cases i with
  | gather =>
    have h1 := (abs_le.mp (vHi_abs_le_one (3, 3))).2
    have h2 := (abs_le.mp (vHi_abs_le_one (3, 1))).2
    simp only [mix, entry, outcome]
    linarith
  | attack =>
    have h1 := (abs_le.mp (vHi_abs_le_one (0, 0))).2
    have h2 := vHi_0_1_nonpos
    simp only [mix, entry, outcome]
    linarith
  | defend =>
    have h1 := vHi_1_y_nonpos (y := 3) (by omega)
    have h2 := (abs_le.mp (vHi_abs_le_one (1, 0))).2
    have h3 := (abs_le.mp (vHi_abs_le_one (1, 1))).2
    simp only [mix, entry, outcome]
    linarith

private lemma vLo_2_2_ge : -(2 / 3 : ℝ) ≤ vLo (2, 2) := by
  rw [vLo_eq_negSwap_vHi]
  simp only [negSwap]
  linarith [vHi_2_2_le]

private lemma vLo_4_2_ge : 1 / 3 ≤ vLo (4, 2) := by
  have hp : IsMixed 4 (mix (1 / 3) (2 / 3) 0) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine le_of_fixed_pure T_vLo hp fun j _ => ?_
  rw [sum_moves]
  cases j with
  | gather =>
    have h1 := (abs_le.mp (vLo_abs_le_one (5, 3))).1
    simp only [mix, entry, outcome]
    linarith
  | attack =>
    have h1 : vLo (2, 0) = 1 := dom_left vLo_abs_le_one T_vLo 0 2 (by omega)
    simp only [mix, entry, outcome, h1]
    linarith
  | defend =>
    have h1 : vLo (5, 1) = 1 := dom_left vLo_abs_le_one T_vLo 1 5 (by omega)
    have h2 : 0 ≤ vLo (2, 1) := vLo_x_1_nonneg (by omega)
    simp only [mix, entry, outcome, h1]
    linarith

private lemma vHi_2_4_le : vHi (2, 4) ≤ -(1 / 3 : ℝ) := by
  rw [vHi_eq_negSwap_vLo]
  simp only [negSwap]
  linarith [vLo_4_2_ge]

private lemma vLo_2_1_ge : 1 / 6 ≤ vLo (2, 1) := by
  have hp : IsMixed 2 (mix (1 / 2) (1 / 2) 0) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine le_of_fixed_pure T_vLo hp fun j hj => ?_
  rw [sum_moves]
  cases j with
  | gather =>
    have h1 : -(2 / 3 : ℝ) ≤ vLo (3, 2) :=
      le_trans vLo_2_2_ge (vLo_isMonoState (by omega) (by omega))
    simp only [mix, entry, outcome]
    linarith
  | attack => simp [Move.cost] at hj
  | defend =>
    have h1 : vLo (3, 0) = 1 := dom_left vLo_abs_le_one T_vLo 0 3 (by omega)
    have h00 : vLo (0, 0) = vLo (2, 2) := by
      have h := fixed_eq_0_0_1_1_2_2 vLo_abs_le_one T_vLo
      linarith
    simp only [mix, entry, outcome, h1, h00]
    linarith [vLo_2_2_ge]

private lemma vHi_1_2_le : vHi (1, 2) ≤ -(1 / 6 : ℝ) := by
  rw [vHi_eq_negSwap_vLo]
  simp only [negSwap]
  linarith [vLo_2_1_ge]

private lemma vHi_0_1_le : vHi (0, 1) ≤ -(1 / 6 : ℝ) := by
  rw [fixed_eq_0_1 T_vHi vHi_isMonoState]
  exact vHi_1_2_le

private lemma vHi_1_3_le : vHi (1, 3) ≤ -(1 / 6 : ℝ) :=
  le_trans (vHi_isMonoState (by omega) (by omega)) vHi_1_2_le

private lemma vLo_3_1_ge : 7 / 12 ≤ vLo (3, 1) := by
  have hp : IsMixed 3 (mix (1 / 2) (1 / 2) 0) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine le_of_fixed_pure T_vLo hp fun j hj => ?_
  rw [sum_moves]
  cases j with
  | gather =>
    simp only [mix, entry, outcome]
    linarith [vLo_4_2_ge]
  | attack => simp [Move.cost] at hj
  | defend =>
    have h1 : vLo (4, 0) = 1 := dom_left vLo_abs_le_one T_vLo 0 4 (by omega)
    have h10 : vLo (1, 0) = vLo (2, 1) := fixed_eq_1_0 T_vLo vLo_isMonoState
    simp only [mix, entry, outcome, h1, h10]
    linarith [vLo_2_1_ge]

private lemma vHi_3_3_le : vHi (3, 3) ≤ 1 / 2 := by
  have hq : IsMixed 3 (mix (1 / 3) (1 / 3) (1 / 3)) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine ge_of_fixed_pure T_vHi hq fun i _ => ?_
  rw [sum_moves]
  cases i with
  | gather =>
    have h1 := (abs_le.mp (vHi_abs_le_one (4, 4))).2
    have h2 := (abs_le.mp (vHi_abs_le_one (4, 2))).2
    simp only [mix, entry, outcome]
    linarith
  | attack =>
    have h1 : vHi (1, 1) = vHi (2, 2) := (fixed_eq_0_0_1_1_2_2 vHi_abs_le_one T_vHi).2
    simp only [mix, entry, outcome, h1]
    linarith [vHi_2_2_le, vHi_1_2_le]
  | defend =>
    have h1 := (abs_le.mp (vHi_abs_le_one (2, 1))).2
    simp only [mix, entry, outcome]
    linarith [vHi_2_4_le, vHi_2_2_le]

private lemma vLo_3_3_ge : -(1 / 2 : ℝ) ≤ vLo (3, 3) := by
  rw [vLo_eq_negSwap_vHi]
  simp only [negSwap]
  linarith [vHi_3_3_le]

private lemma vHi_3_2_le : vHi (3, 2) ≤ 8 / 9 := by
  have hq : IsMixed 2 (mix (1 / 3) (1 / 3) (1 / 3)) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine ge_of_fixed_pure T_vHi hq fun i _ => ?_
  rw [sum_moves]
  cases i with
  | gather =>
    have h1 := (abs_le.mp (vHi_abs_le_one (4, 3))).2
    have h2 := (abs_le.mp (vHi_abs_le_one (4, 1))).2
    simp only [mix, entry, outcome]
    linarith
  | attack =>
    have h1 := (abs_le.mp (vHi_abs_le_one (1, 0))).2
    have h2 : vHi (1, 1) = vHi (2, 2) := (fixed_eq_0_0_1_1_2_2 vHi_abs_le_one T_vHi).2
    simp only [mix, entry, outcome, h2]
    linarith [vHi_2_2_le]
  | defend =>
    have h1 : vHi (2, 3) ≤ vHi (2, 2) := vHi_isMonoState (by omega) (by omega)
    have h2 := (abs_le.mp (vHi_abs_le_one (2, 0))).2
    have h3 := (abs_le.mp (vHi_abs_le_one (2, 1))).2
    simp only [mix, entry, outcome]
    linarith [vHi_2_2_le]

private lemma vHi_2_1_le : vHi (2, 1) ≤ 11 / 12 := by
  have hq : IsMixed 1 (mix (3 / 4) 0 (1 / 4)) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl) (by omega)
  refine ge_of_fixed_pure T_vHi hq fun i _ => ?_
  rw [sum_moves]
  cases i with
  | gather =>
    have h1 := (abs_le.mp (vHi_abs_le_one (3, 0))).2
    simp only [mix, entry, outcome]
    linarith [vHi_3_2_le]
  | attack =>
    have h00 : vHi (0, 0) = vHi (2, 2) := by
      have h := fixed_eq_0_0_1_1_2_2 vHi_abs_le_one T_vHi
      linarith
    simp only [mix, entry, outcome, h00]
    linarith [vHi_2_2_le]
  | defend =>
    have h1 := (abs_le.mp (vHi_abs_le_one (1, 0))).2
    simp only [mix, entry, outcome]
    linarith [vHi_1_2_le]

private lemma vHi_4_2_le : vHi (4, 2) ≤ 35 / 36 := by
  have hq : IsMixed 2 (mix (1 / 3) (1 / 3) (1 / 3)) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
  refine ge_of_fixed_pure T_vHi hq fun i _ => ?_
  rw [sum_moves]
  cases i with
  | gather =>
    have h1 := (abs_le.mp (vHi_abs_le_one (5, 3))).2
    have h2 := (abs_le.mp (vHi_abs_le_one (5, 1))).2
    simp only [mix, entry, outcome]
    linarith
  | attack =>
    have h1 := (abs_le.mp (vHi_abs_le_one (2, 0))).2
    simp only [mix, entry, outcome]
    linarith [vHi_2_1_le]
  | defend =>
    have h1 := (abs_le.mp (vHi_abs_le_one (3, 0))).2
    have h2 := (abs_le.mp (vHi_abs_le_one (3, 1))).2
    simp only [mix, entry, outcome]
    linarith [vHi_3_3_le]

private lemma vHi_3_1_le : vHi (3, 1) ≤ 71 / 72 := by
  have hq : IsMixed 1 (mix (1 / 2) 0 (1 / 2)) :=
    isMixed_mix (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl) (by omega)
  refine ge_of_fixed_pure T_vHi hq fun i _ => ?_
  rw [sum_moves]
  cases i with
  | gather =>
    have h1 := (abs_le.mp (vHi_abs_le_one (4, 0))).2
    simp only [mix, entry, outcome]
    linarith [vHi_4_2_le]
  | attack =>
    have h10 : vHi (1, 0) = vHi (2, 1) := fixed_eq_1_0 T_vHi vHi_isMonoState
    simp only [mix, entry, outcome, h10]
    linarith [vHi_2_1_le]
  | defend =>
    have h1 := (abs_le.mp (vHi_abs_le_one (2, 0))).2
    simp only [mix, entry, outcome]
    linarith [vHi_2_2_le]

/-! ### Section 5: Uniqueness (vLo = vHi) via sub-Markov energy drift -/

private def Dom (s : State) : Prop := 2 * s.2 + 2 ≤ s.1 ∨ 2 * s.1 + 2 ≤ s.2

private instance : DecidablePred Dom := fun _ => inferInstanceAs (Decidable (_ ∨ _))

private def Alive (s : State) : Prop := ¬ Dom s

private instance : DecidablePred Alive := fun _ => inferInstanceAs (Decidable (¬ _))

private def IsBad (s : State) : Prop := Alive s ∧ (s.1 < 2 ∨ s.2 < 2)

private instance : DecidablePred IsBad := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private def indBad (s : State) : ℝ := if IsBad s then 1 else 0

private noncomputable def gap (s : State) : ℝ := vHi s - vLo s

private def energy (s : State) : ℝ := (s.1 : ℝ) + (s.2 : ℝ)

private lemma gap_nonneg (s : State) : 0 ≤ gap s := sub_nonneg.mpr (vLo_le_vHi s)

private lemma gap_le_two (s : State) : gap s ≤ 2 := by
  have h1 := (abs_le.mp (vHi_abs_le_one s)).2
  have h2 := (abs_le.mp (vLo_abs_le_one s)).1
  unfold gap
  linarith

private lemma gap_eq_zero_of_dom {s : State} (h : Dom s) : gap s = 0 := by
  unfold gap
  rcases h with h1 | h2
  · rw [dom_left vHi_abs_le_one T_vHi s.2 s.1 h1, dom_left vLo_abs_le_one T_vLo s.2 s.1 h1,
      sub_self]
  · rw [dom_right vHi_abs_le_one T_vHi s.1 s.2 h2, dom_right vLo_abs_le_one T_vLo s.1 s.2 h2,
      sub_self]

private lemma vLo_eq_vHi : ∀ s, vLo s = vHi s := by
  -- Choose symmetric optimal strategies for vHi and vLo
  choose σHi τHi hHi_raw using fun s => T_exists_saddle vHi s
  have hHi : ∀ s, IsSaddle vHi s (vHi s) (σHi s) (τHi s) := fun s => by
    simpa only [T_vHi] using hHi_raw s
  let σLo : State → Move → ℝ := fun s => τHi (s.2, s.1)
  let τLo : State → Move → ℝ := fun s => σHi (s.2, s.1)
  have hLo : ∀ s, IsSaddle vLo s (vLo s) (σLo s) (τLo s) := by
    intro s
    have hfun : vLo = negSwap vHi := funext vLo_eq_negSwap_vHi
    have h := isSaddle_negSwap (hHi (s.2, s.1))
    rw [← hfun] at h
    have hv : -vHi (s.2, s.1) = vLo s := by rw [vLo_eq_negSwap_vHi]; rfl
    rw [hv] at h
    exact h
  -- Define the sub-Markov transition operator L killed on Dom and terminal outcomes
  let L : (State → ℝ) → (State → ℝ) := fun f s =>
    if Alive s then
      ∑ i ∈ moves, ∑ j ∈ moves,
        σHi s i * τLo s j *
          match outcome s i j with
          | .next t => if Alive t then f t else 0
          | _ => 0
    else 0
  have hL_nonneg : ∀ {f : State → ℝ}, (∀ t, 0 ≤ f t) → ∀ s, 0 ≤ L f s := by
    intro f hf s
    dsimp only [L]
    split_ifs
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      refine mul_nonneg (mul_nonneg ((hHi s).1.1 i) ((hLo s).2.1.1 j)) ?_
      cases outcome s i j with
      | win₁ => exact le_rfl
      | win₂ => exact le_rfl
      | next t => dsimp only; split_ifs <;> [exact hf t; exact le_rfl]
    · exact le_rfl
  have hL_mono : ∀ {f g : State → ℝ}, (∀ t, f t ≤ g t) → ∀ s, L f s ≤ L g s := by
    intro f g hfg s
    dsimp only [L]
    split_ifs
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hHi s).1.1 i) ((hLo s).2.1.1 j))
      cases outcome s i j with
      | win₁ => exact le_rfl
      | win₂ => exact le_rfl
      | next t => dsimp only; split_ifs <;> [exact hfg t; exact le_rfl]
    · exact le_rfl
  have hL_add : ∀ f g s, L (fun t => f t + g t) s = L f s + L g s := by
    intro f g s
    dsimp only [L]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases outcome s i j with
      | win₁ => ring
      | win₂ => ring
      | next t => dsimp only; split_ifs <;> ring
    · ring
  have hL_sub : ∀ f g s, L (fun t => f t - g t) s = L f s - L g s := by
    intro f g s
    dsimp only [L]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases outcome s i j with
      | win₁ => ring
      | win₂ => ring
      | next t => dsimp only; split_ifs <;> ring
    · ring
  have hL_smul : ∀ (a : ℝ) f s, L (fun t => a * f t) s = a * L f s := by
    intro a f s
    dsimp only [L]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases outcome s i j with
      | win₁ => ring
      | win₂ => ring
      | next t => dsimp only; split_ifs <;> ring
    · ring
  have hL_one_le : ∀ s, L (fun _ => 1) s ≤ 1 := by
    intro s
    dsimp only [L]
    split_ifs
    · calc
        ∑ i ∈ moves, ∑ j ∈ moves, σHi s i * τLo s j *
            (match outcome s i j with | .next t => if Alive t then (1 : ℝ) else 0 | _ => 0)
          ≤ ∑ i ∈ moves, ∑ j ∈ moves, σHi s i * τLo s j * 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hHi s).1.1 i) ((hLo s).2.1.1 j))
            cases outcome s i j with
            | win₁ => norm_num
            | win₂ => norm_num
            | next t => dsimp only; split_ifs <;> norm_num
        _ = (∑ i ∈ moves, σHi s i) * (∑ j ∈ moves, τLo s j) := by
            simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = 1 := by rw [(hHi s).1.2.1, (hLo s).2.1.2.1, mul_one]
    · norm_num
  -- Iterate properties of L^[k]
  have hLk_nonneg : ∀ k {f : State → ℝ}, (∀ t, 0 ≤ f t) → ∀ s, 0 ≤ (L^[k]) f s := by
    intro k
    induction k with
    | zero => intro f hf s; exact hf s
    | succ k ih =>
      intro f hf s
      rw [Function.iterate_succ_apply']
      exact hL_nonneg (ih hf) s
  have hLk_mono : ∀ k {f g : State → ℝ}, (∀ t, f t ≤ g t) → ∀ s, (L^[k]) f s ≤ (L^[k]) g s := by
    intro k
    induction k with
    | zero => intro f g hfg s; exact hfg s
    | succ k ih =>
      intro f g hfg s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hL_mono (ih hfg) s
  have hLk_add : ∀ k f g s, (L^[k]) (fun t => f t + g t) s = (L^[k]) f s + (L^[k]) g s := by
    intro k
    induction k with
    | zero => intro f g s; rfl
    | succ k ih =>
      intro f g s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (L^[k]) (fun t => f t + g t) = fun t => (L^[k]) f t + (L^[k]) g t :=
        funext (ih f g)
      rw [heq, hL_add]
  have hLk_sub : ∀ k f g s, (L^[k]) (fun t => f t - g t) s = (L^[k]) f s - (L^[k]) g s := by
    intro k
    induction k with
    | zero => intro f g s; rfl
    | succ k ih =>
      intro f g s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (L^[k]) (fun t => f t - g t) = fun t => (L^[k]) f t - (L^[k]) g t :=
        funext (ih f g)
      rw [heq, hL_sub]
  have hLk_smul : ∀ k (a : ℝ) f s, (L^[k]) (fun t => a * f t) s = a * (L^[k]) f s := by
    intro k
    induction k with
    | zero => intro a f s; rfl
    | succ k ih =>
      intro a f s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (L^[k]) (fun t => a * f t) = fun t => a * (L^[k]) f t := funext (ih a f)
      rw [heq, hL_smul]
  have hLk_one_le : ∀ k s, (L^[k]) (fun _ => 1) s ≤ 1 := by
    intro k
    induction k with
    | zero => intro s; exact le_rfl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact le_trans (hL_mono ih s) (hL_one_le s)
  have hLk_one_anti : ∀ k s, (L^[k + 1]) (fun _ => 1) s ≤ (L^[k]) (fun _ => 1) s := by
    intro k s
    rw [Function.iterate_succ_apply]
    exact hLk_mono k hL_one_le s
  -- Symmetry of L under swapping coordinates
  have hAlive_swap : ∀ x y, Alive (x, y) ↔ Alive (y, x) := by
    intro x y
    simp only [Alive, Dom]
    tauto
  have hL_symm : ∀ f x y, L (fun t => f (t.2, t.1)) (x, y) = L f (y, x) := by
    intro f x y
    dsimp only [L]
    by_cases hal : Alive (x, y)
    · have hal' : Alive (y, x) := (hAlive_swap x y).mp hal
      rw [if_pos hal, if_pos hal', Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hcomm : σHi (x, y) i * τLo (x, y) j = σHi (y, x) j * τLo (y, x) i := by
        dsimp only [τLo]
        ring
      rw [hcomm]
      congr 1
      cases i <;> cases j <;> simp only [outcome]
      all_goals rw [if_congr (hAlive_swap _ _) rfl rfl]
    · have hal' : ¬ Alive (y, x) := fun h => hal ((hAlive_swap x y).mpr h)
      rw [if_neg hal, if_neg hal']
  have hLk_one_symm : ∀ k x y, (L^[k]) (fun _ => 1) (x, y) = (L^[k]) (fun _ => 1) (y, x) := by
    intro k
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
      intro x y
      rw [Function.iterate_succ_apply', ← hL_symm]
      congr 1
      funext t
      exact ih t.2 t.1
  -- Subharmonicity of gap: gap s ≤ L gap s
  have hgap_sub : ∀ s, gap s ≤ L gap s := by
    intro s
    by_cases hal : Alive s
    · have h1 : vHi s ≤ expected vHi s (σHi s) (τLo s) := (hHi s).2.2.1 (τLo s) (hLo s).2.1
      have h2 : expected vLo s (σHi s) (τLo s) ≤ vLo s := (hLo s).2.2.2 (σHi s) (hHi s).1
      have hsub : gap s ≤ expected vHi s (σHi s) (τLo s) - expected vLo s (σHi s) (τLo s) := by
        unfold gap; linarith
      refine le_trans hsub ?_
      dsimp only [L]
      rw [if_pos hal]
      unfold expected
      rw [← Finset.sum_sub_distrib]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold entry
      cases outcome s i j with
      | win₁ => ring
      | win₂ => ring
      | next t =>
        dsimp only
        by_cases ht : Alive t
        · rw [if_pos ht]; unfold gap; ring
        · rw [if_neg ht]
          have hd : Dom t := by simpa [Alive] using ht
          have hg0 : gap t = 0 := gap_eq_zero_of_dom hd
          unfold gap at hg0
          have hvt : vHi t = vLo t := sub_eq_zero.mp hg0
          rw [hvt]
          ring
    · have hd : Dom s := by simpa [Alive] using hal
      rw [gap_eq_zero_of_dom hd]
      dsimp only [L]
      rw [if_neg hal]
  have hgap_iter : ∀ k s, gap s ≤ (L^[k]) gap s := by
    intro k
    induction k with
    | zero => intro s; exact le_rfl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact le_trans (hgap_sub s) (hL_mono ih s)
  -- Helper: L 1 s ≤ 1 - w when a specific outcome pair is dead (win or Dom)
  have hL_one_le_sub : ∀ (s : State) (f : Move → Move → ℝ),
      Alive s →
      (∀ i j, 0 ≤ f i j) →
      (∀ i j, match outcome s i j with | .next t => Alive t → f i j = 0 | _ => True) →
      (∀ i j, f i j ≤ σHi s i * τLo s j) →
      L (fun _ => 1) s ≤ 1 - ∑ i ∈ moves, ∑ j ∈ moves, f i j := by
    intro s f hal hf0 hdead hfle
    dsimp only [L]
    rw [if_pos hal]
    have hsum1 : ∑ i ∈ moves, ∑ j ∈ moves, σHi s i * τLo s j = 1 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, (hHi s).1.2.1, (hLo s).2.1.2.1, mul_one]
    rw [← hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hspec := hdead i j
    cases h : outcome s i j with
    | win₁ =>
      have := hfle i j
      linarith
    | win₂ =>
      have := hfle i j
      linarith
    | next t =>
      dsimp only
      rw [h] at hspec
      by_cases ht : Alive t
      · rw [if_pos ht, hspec ht, hsum1, mul_one, sub_zero]
      · rw [if_neg ht]
        have := hfle i j
        linarith
  -- Step 5a: 1-step absorption at (2, 2)
  have hL_2_2 : L (fun _ => 1) (2, 2) ≤ 1 - 1 / 1862 := by
    have hal : Alive (2, 2) := by decide
    have hv22_nonneg : 0 ≤ vHi (2, 2) := by
      have h1 := vLo_le_vHi (2, 2)
      have h2 := vLo_eq_negSwap_vHi (2, 2)
      simp only [negSwap] at h2
      linarith
    have hv22_nonpos : vLo (2, 2) ≤ 0 := by
      have h2 := vLo_eq_negSwap_vHi (2, 2)
      simp only [negSwap] at h2
      linarith
    -- Bound σHi (2, 2) .gather ≥ 1/49
    have hσG : 1 / 49 ≤ σHi (2, 2) .gather := by
      have hD : vHi (2, 2) ≤ expected vHi (2, 2) (σHi (2, 2)) (pureMove .defend) :=
        (hHi (2, 2)).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_right, sum_moves] at hD
      simp only [entry, outcome] at hD
      have h11 : vHi (1, 1) = vHi (2, 2) := (fixed_eq_0_0_1_1_2_2 vHi_abs_le_one T_vHi).2
      have h31 := (abs_le.mp (vHi_abs_le_one (3, 1))).2
      have h01 := vHi_0_1_le
      have hsumσ := (hHi (2, 2)).1.2.1
      rw [sum_moves] at hsumσ
      have hσ0 := (hHi (2, 2)).1.1 .gather
      have hσ1 := (hHi (2, 2)).1.1 .attack
      have hσ2 := (hHi (2, 2)).1.1 .defend
      have hstep1 : vHi (2, 2) ≤ σHi (2, 2) .gather * 1 + σHi (2, 2) .attack * (-(1 / 6)) +
          σHi (2, 2) .defend * vHi (2, 2) := by
        rw [h11] at hD
        nlinarith
      have hA_le : σHi (2, 2) .attack ≤ 6 * σHi (2, 2) .gather := by
        have hmul : (σHi (2, 2) .gather + σHi (2, 2) .attack) * vHi (2, 2) ≥ 0 :=
          mul_nonneg (by linarith) hv22_nonneg
        nlinarith
      have hG : vHi (2, 2) ≤ expected vHi (2, 2) (σHi (2, 2)) (pureMove .gather) :=
        (hHi (2, 2)).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_right, sum_moves] at hG
      simp only [entry, outcome] at hG
      have h33 := (abs_le.mp (vHi_abs_le_one (3, 3))).2
      have h13 := vHi_1_3_le
      nlinarith
    -- Bound τLo (2, 2) .attack ≥ 1/38
    have hτA : 1 / 38 ≤ τLo (2, 2) .attack := by
      have hsumτ := (hLo (2, 2)).2.1.2.1
      rw [sum_moves] at hsumτ
      have hτ0 := (hLo (2, 2)).2.1.1 .gather
      have hτ1 := (hLo (2, 2)).2.1.1 .attack
      have hτ2 := (hLo (2, 2)).2.1.1 .defend
      have hA : expected vLo (2, 2) (pureMove .attack) (τLo (2, 2)) ≤ vLo (2, 2) :=
        (hLo (2, 2)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hA
      simp only [entry, outcome] at hA
      have h00 := (abs_le.mp (vLo_abs_le_one (0, 0))).1
      have h01 := (abs_le.mp (vLo_abs_le_one (0, 1))).1
      have hτG_le : τLo (2, 2) .gather ≤ 1 / 2 := by nlinarith
      have hG : expected vLo (2, 2) (pureMove .gather) (τLo (2, 2)) ≤ vLo (2, 2) :=
        (hLo (2, 2)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hG
      simp only [entry, outcome] at hG
      have h33 := vLo_3_3_ge
      have h31 := vLo_3_1_ge
      nlinarith
    have hprod : (1 / 1862 : ℝ) ≤ σHi (2, 2) .gather * τLo (2, 2) .attack := by nlinarith
    have hL := hL_one_le_sub (2, 2)
      (fun i j => if i = .gather ∧ j = .attack then σHi (2, 2) .gather * τLo (2, 2) .attack else 0)
      hal
      (fun i j => by split_ifs <;> [exact mul_nonneg ((hHi (2, 2)).1.1 _) ((hLo (2, 2)).2.1.1 _); exact le_rfl])
      (fun i j => by cases i <;> cases j <;> simp [outcome])
      (fun i j => by split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; exact mul_nonneg ((hHi _).1.1 _) ((hLo _).2.1.1 _)]; exact le_rfl)
    have hsumf : ∑ i ∈ moves, ∑ j ∈ moves,
        (if i = .gather ∧ j = .attack then σHi (2, 2) .gather * τLo (2, 2) .attack else 0) =
        σHi (2, 2) .gather * τLo (2, 2) .attack := by
      rw [sum_moves]
      simp only [sum_moves]
      simp
    linarith
  -- Step 5b: (1, 1) transitions deterministically to (2, 2)
  have hL_1_1 : ∀ f, L f (1, 1) = f (2, 2) := by
    intro f
    have hal11 : Alive (1, 1) := by decide
    have hal22 : Alive (2, 2) := by decide
    have hσA : σHi (1, 1) .attack = 0 := (hHi (1, 1)).1.2.2 .attack (by simp [Move.cost])
    have hτA : τLo (1, 1) .attack = 0 := (hLo (1, 1)).2.1.2.2 .attack (by simp [Move.cost])
    have hv11_eq : vHi (1, 1) = vHi (2, 2) := (fixed_eq_0_0_1_1_2_2 vHi_abs_le_one T_vHi).2
    have hv11_nn : 0 ≤ vHi (1, 1) := by
      have h1 := vLo_le_vHi (1, 1)
      have h2 := vLo_eq_negSwap_vHi (1, 1)
      simp only [negSwap] at h2
      linarith
    have hσD : σHi (1, 1) .defend = 0 := by
      have hG : vHi (1, 1) ≤ expected vHi (1, 1) (σHi (1, 1)) (pureMove .gather) :=
        (hHi (1, 1)).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_right, sum_moves] at hG
      simp only [entry, outcome, hσA, zero_mul, add_zero] at hG
      have h02 : vHi (0, 2) = -1 := dom_right vHi_abs_le_one T_vHi 0 2 (by omega)
      have hsumσ := (hHi (1, 1)).1.2.1
      rw [sum_moves, hσA] at hsumσ
      have hσD0 := (hHi (1, 1)).1.1 .defend
      rw [hv11_eq, h02] at hG
      nlinarith
    have hσG : σHi (1, 1) .gather = 1 := by
      have hsumσ := (hHi (1, 1)).1.2.1
      rw [sum_moves, hσA, hσD] at hsumσ
      linarith
    have hτD : τLo (1, 1) .defend = 0 := by
      change σHi (1, 1) .defend = 0
      exact hσD
    have hτG : τLo (1, 1) .gather = 1 := by
      change σHi (1, 1) .gather = 1
      exact hσG
    dsimp only [L]
    rw [if_pos hal11, sum_moves]
    simp [sum_moves, hσA, hσD, hσG, hτA, hτD, hτG, outcome, hal22]
  -- Step 5c: (0, 0) transitions deterministically to (1, 1)
  have hL_0_0 : ∀ f, L f (0, 0) = f (1, 1) := by
    intro f
    have hal00 : Alive (0, 0) := by decide
    have hal11 : Alive (1, 1) := by decide
    have hσA : σHi (0, 0) .attack = 0 := (hHi (0, 0)).1.2.2 .attack (by simp [Move.cost])
    have hσD : σHi (0, 0) .defend = 0 := (hHi (0, 0)).1.2.2 .defend (by simp [Move.cost])
    have hσG : σHi (0, 0) .gather = 1 := by
      have hsum := (hHi (0, 0)).1.2.1
      rw [sum_moves, hσA, hσD] at hsum; linarith
    have hτA : τLo (0, 0) .attack = 0 := (hLo (0, 0)).2.1.2.2 .attack (by simp [Move.cost])
    have hτD : τLo (0, 0) .defend = 0 := (hLo (0, 0)).2.1.2.2 .defend (by simp [Move.cost])
    have hτG : τLo (0, 0) .gather = 1 := by
      have hsum := (hLo (0, 0)).2.1.2.1
      rw [sum_moves, hτA, hτD] at hsum; linarith
    dsimp only [L]
    rw [if_pos hal00, sum_moves]
    simp [sum_moves, hσA, hσD, hσG, hτA, hτD, hτG, outcome, hal11]
  -- Step 5d: 1-step absorption at (2, 1)
  have hL_2_1 : L (fun _ => 1) (2, 1) ≤ 1 - 1 / 24 := by
    have hal : Alive (2, 1) := by decide
    have hτHiA : τHi (2, 1) .attack = 0 := (hHi (2, 1)).2.1.2.2 .attack (by simp [Move.cost])
    have hτLoA : τLo (2, 1) .attack = 0 := (hLo (2, 1)).2.1.2.2 .attack (by simp [Move.cost])
    -- Show τHi (2, 1) .gather > 0
    have hτHiG_pos : 0 < τHi (2, 1) .gather := by
      have hG : expected vHi (2, 1) (pureMove .gather) (τHi (2, 1)) ≤ vHi (2, 1) :=
        (hHi (2, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hG
      simp only [entry, outcome, hτHiA, zero_mul, add_zero] at hG
      have h30 : vHi (3, 0) = 1 := dom_left vHi_abs_le_one T_vHi 0 3 (by omega)
      have h32 := (abs_le.mp (vHi_abs_le_one (3, 2))).1
      have hsum := (hHi (2, 1)).2.1.2.1
      rw [sum_moves, hτHiA] at hsum
      have hτG0 := (hHi (2, 1)).2.1.1 .gather
      rw [h30] at hG
      nlinarith [vHi_2_1_le]
    -- Show σHi (2, 1) .defend = 0
    have hσD : σHi (2, 1) .defend = 0 := by
      have hD_lt : expected vHi (2, 1) (pureMove .defend) (τHi (2, 1)) < vHi (2, 1) := by
        rw [expected_pure_left, sum_moves]
        simp only [entry, outcome, hτHiA, zero_mul, add_zero]
        have h10 : vHi (1, 0) = vHi (2, 1) := fixed_eq_1_0 T_vHi vHi_isMonoState
        have h12 := vHi_1_2_le
        have hv21 : 1 / 6 ≤ vHi (2, 1) := le_trans vLo_2_1_ge (vLo_le_vHi (2, 1))
        have hsum := (hHi (2, 1)).2.1.2.1
        rw [sum_moves, hτHiA] at hsum
        rw [h10]
        nlinarith
      have hG_le : expected vHi (2, 1) (pureMove .gather) (τHi (2, 1)) ≤ vHi (2, 1) :=
        (hHi (2, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      have hA_le : expected vHi (2, 1) (pureMove .attack) (τHi (2, 1)) ≤ vHi (2, 1) :=
        (hHi (2, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      have hval : vHi (2, 1) ≤ expected vHi (2, 1) (σHi (2, 1)) (τHi (2, 1)) :=
        (hHi (2, 1)).2.2.1 _ (hHi (2, 1)).2.1
      have hexp : expected vHi (2, 1) (σHi (2, 1)) (τHi (2, 1)) =
          σHi (2, 1) .gather * expected vHi (2, 1) (pureMove .gather) (τHi (2, 1)) +
          σHi (2, 1) .attack * expected vHi (2, 1) (pureMove .attack) (τHi (2, 1)) +
          σHi (2, 1) .defend * expected vHi (2, 1) (pureMove .defend) (τHi (2, 1)) := by
        simp only [expected_pure_left]
        unfold expected
        rw [sum_moves]
        simp only [sum_moves]
        ring
      have hsumσ := (hHi (2, 1)).1.2.1
      rw [sum_moves] at hsumσ
      have hσ0 := (hHi (2, 1)).1.1 .gather
      have hσ1 := (hHi (2, 1)).1.1 .attack
      have hσ2 := (hHi (2, 1)).1.1 .defend
      by_contra hne
      have hpos : 0 < σHi (2, 1) .defend := lt_of_le_of_ne hσ2 (Ne.symm hne)
      have hmG : σHi (2, 1) .gather * expected vHi (2, 1) (pureMove .gather) (τHi (2, 1)) ≤
          σHi (2, 1) .gather * vHi (2, 1) := mul_le_mul_of_nonneg_left hG_le hσ0
      have hmA : σHi (2, 1) .attack * expected vHi (2, 1) (pureMove .attack) (τHi (2, 1)) ≤
          σHi (2, 1) .attack * vHi (2, 1) := mul_le_mul_of_nonneg_left hA_le hσ1
      have hmD : σHi (2, 1) .defend * expected vHi (2, 1) (pureMove .defend) (τHi (2, 1)) <
          σHi (2, 1) .defend * vHi (2, 1) := mul_lt_mul_of_pos_left hD_lt hpos
      have hsum_v : σHi (2, 1) .gather * vHi (2, 1) + σHi (2, 1) .attack * vHi (2, 1) +
          σHi (2, 1) .defend * vHi (2, 1) = vHi (2, 1) := by
        calc
          _ = (σHi (2, 1) .gather + σHi (2, 1) .attack + σHi (2, 1) .defend) * vHi (2, 1) := by ring
          _ = vHi (2, 1) := by rw [hsumσ, one_mul]
      linarith
    -- Bound τLo (2, 1) .gather ∈ [1/24, 23/24]
    have hτG_lo : 1 / 24 ≤ τLo (2, 1) .gather := by
      have hG : expected vLo (2, 1) (pureMove .gather) (τLo (2, 1)) ≤ vLo (2, 1) :=
        (hLo (2, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hG
      simp only [entry, outcome, hτLoA, zero_mul, add_zero] at hG
      have h30 : vLo (3, 0) = 1 := dom_left vLo_abs_le_one T_vLo 0 3 (by omega)
      have h32 := (abs_le.mp (vLo_abs_le_one (3, 2))).1
      have hsum := (hLo (2, 1)).2.1.2.1
      rw [sum_moves, hτLoA] at hsum
      have hτ0 := (hLo (2, 1)).2.1.1 .gather
      have hv := le_trans (vLo_le_vHi (2, 1)) vHi_2_1_le
      rw [h30] at hG
      nlinarith
    have hτD_lo : 1 / 24 ≤ τLo (2, 1) .defend := by
      have hA : expected vLo (2, 1) (pureMove .attack) (τLo (2, 1)) ≤ vLo (2, 1) :=
        (hLo (2, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hA
      simp only [entry, outcome, hτLoA, zero_mul, add_zero] at hA
      have h00 := (abs_le.mp (vLo_abs_le_one (0, 0))).1
      have hsum := (hLo (2, 1)).2.1.2.1
      rw [sum_moves, hτLoA] at hsum
      have hτ2 := (hLo (2, 1)).2.1.1 .defend
      have hv := le_trans (vLo_le_vHi (2, 1)) vHi_2_1_le
      nlinarith
    -- (G, D) -> (3, 0) (Dom) and (A, G) -> win1
    have hL := hL_one_le_sub (2, 1)
      (fun i j =>
        if (i = .gather ∧ j = .defend) ∨ (i = .attack ∧ j = .gather)
        then σHi (2, 1) i * τLo (2, 1) j else 0)
      hal
      (fun i j => by split_ifs <;> [exact mul_nonneg ((hHi _).1.1 _) ((hLo _).2.1.1 _); exact le_rfl])
      (fun i j => by
        cases i <;> cases j <;> simp only [outcome]
        all_goals first
          | trivial
          | (intro h; exfalso; exact h (by decide))
          | (intro _; simp))
      (fun i j => by split_ifs <;> [exact le_rfl; exact mul_nonneg ((hHi _).1.1 _) ((hLo _).2.1.1 _)])
    have hsumf : ∑ i ∈ moves, ∑ j ∈ moves,
        (if (i = .gather ∧ j = .defend) ∨ (i = .attack ∧ j = .gather)
          then σHi (2, 1) i * τLo (2, 1) j else 0) =
        σHi (2, 1) .gather * τLo (2, 1) .defend + σHi (2, 1) .attack * τLo (2, 1) .gather := by
      rw [sum_moves]
      simp only [sum_moves]
      simp
    have hsumσ := (hHi (2, 1)).1.2.1
    rw [sum_moves, hσD] at hsumσ
    have hσ0 := (hHi (2, 1)).1.1 .gather
    have hσ1 := (hHi (2, 1)).1.1 .attack
    nlinarith
  -- Step 5e: (1, 0) transitions deterministically to (2, 1)
  have hL_1_0 : ∀ f, L f (1, 0) = f (2, 1) := by
    intro f
    have hal10 : Alive (1, 0) := by decide
    have hal21 : Alive (2, 1) := by decide
    have hσA : σHi (1, 0) .attack = 0 := (hHi (1, 0)).1.2.2 .attack (by simp [Move.cost])
    have hτA : τLo (1, 0) .attack = 0 := (hLo (1, 0)).2.1.2.2 .attack (by simp [Move.cost])
    have hτD : τLo (1, 0) .defend = 0 := (hLo (1, 0)).2.1.2.2 .defend (by simp [Move.cost])
    have hτG : τLo (1, 0) .gather = 1 := by
      have hsum := (hLo (1, 0)).2.1.2.1
      rw [sum_moves, hτA, hτD] at hsum; linarith
    have hσD : σHi (1, 0) .defend = 0 := by
      have hG : vHi (1, 0) ≤ expected vHi (1, 0) (σHi (1, 0)) (pureMove .gather) :=
        (hHi (1, 0)).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_right, sum_moves] at hG
      simp only [entry, outcome, hσA, zero_mul, add_zero] at hG
      have h10 : vHi (1, 0) = vHi (2, 1) := fixed_eq_1_0 T_vHi vHi_isMonoState
      have hv21 : 1 / 6 ≤ vHi (2, 1) := le_trans vLo_2_1_ge (vLo_le_vHi (2, 1))
      have h01 := vHi_0_1_le
      have hsumσ := (hHi (1, 0)).1.2.1
      rw [sum_moves, hσA] at hsumσ
      have hσ2 := (hHi (1, 0)).1.1 .defend
      rw [h10] at hG
      nlinarith
    have hσG : σHi (1, 0) .gather = 1 := by
      have hsum := (hHi (1, 0)).1.2.1
      rw [sum_moves, hσA, hσD] at hsum; linarith
    dsimp only [L]
    rw [if_pos hal10, sum_moves]
    simp [sum_moves, hσA, hσD, hσG, hτA, hτD, hτG, outcome, hal21]
  -- Step 5f: 1-step absorption at (3, 1)
  have hL_3_1 : L (fun _ => 1) (3, 1) ≤ 1 - 1 / 144 := by
    have hal : Alive (3, 1) := by decide
    have hτLoA : τLo (3, 1) .attack = 0 := (hLo (3, 1)).2.1.2.2 .attack (by simp [Move.cost])
    have hτG_lo : 1 / 144 ≤ τLo (3, 1) .gather := by
      have hG : expected vLo (3, 1) (pureMove .gather) (τLo (3, 1)) ≤ vLo (3, 1) :=
        (hLo (3, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hG
      simp only [entry, outcome, hτLoA, zero_mul, add_zero] at hG
      have h40 : vLo (4, 0) = 1 := dom_left vLo_abs_le_one T_vLo 0 4 (by omega)
      have h42 := (abs_le.mp (vLo_abs_le_one (4, 2))).1
      have hsum := (hLo (3, 1)).2.1.2.1
      rw [sum_moves, hτLoA] at hsum
      have hτ0 := (hLo (3, 1)).2.1.1 .gather
      have hv := le_trans (vLo_le_vHi (3, 1)) vHi_3_1_le
      rw [h40] at hG
      nlinarith
    have hτD_lo : 1 / 144 ≤ τLo (3, 1) .defend := by
      have hA : expected vLo (3, 1) (pureMove .attack) (τLo (3, 1)) ≤ vLo (3, 1) :=
        (hLo (3, 1)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
      rw [expected_pure_left, sum_moves] at hA
      simp only [entry, outcome, hτLoA, zero_mul, add_zero] at hA
      have h10 := (abs_le.mp (vLo_abs_le_one (1, 0))).1
      have hsum := (hLo (3, 1)).2.1.2.1
      rw [sum_moves, hτLoA] at hsum
      have hτ2 := (hLo (3, 1)).2.1.1 .defend
      have hv := le_trans (vLo_le_vHi (3, 1)) vHi_3_1_le
      nlinarith
    -- (G, D) -> (4, 0) (Dom), (D, D) -> (2, 0) (Dom), (A, G) -> win1
    have hL := hL_one_le_sub (3, 1)
      (fun i j =>
        if (i = .gather ∧ j = .defend) ∨ (i = .defend ∧ j = .defend) ∨ (i = .attack ∧ j = .gather)
        then σHi (3, 1) i * τLo (3, 1) j else 0)
      hal
      (fun i j => by split_ifs <;> [exact mul_nonneg ((hHi _).1.1 _) ((hLo _).2.1.1 _); exact le_rfl])
      (fun i j => by
        cases i <;> cases j <;> simp only [outcome]
        all_goals first
          | trivial
          | (intro h; exfalso; exact h (by decide))
          | (intro _; simp))
      (fun i j => by split_ifs <;> [exact le_rfl; exact mul_nonneg ((hHi _).1.1 _) ((hLo _).2.1.1 _)])
    have hsumf : ∑ i ∈ moves, ∑ j ∈ moves,
        (if (i = .gather ∧ j = .defend) ∨ (i = .defend ∧ j = .defend) ∨ (i = .attack ∧ j = .gather)
          then σHi (3, 1) i * τLo (3, 1) j else 0) =
        σHi (3, 1) .gather * τLo (3, 1) .defend + σHi (3, 1) .attack * τLo (3, 1) .gather +
        σHi (3, 1) .defend * τLo (3, 1) .defend := by
      rw [sum_moves]
      simp only [sum_moves]
      simp
    have hsumσ := (hHi (3, 1)).1.2.1
    rw [sum_moves] at hsumσ
    have hσ0 := (hHi (3, 1)).1.1 .gather
    have hσ1 := (hHi (3, 1)).1.1 .attack
    have hσ2 := (hHi (3, 1)).1.1 .defend
    nlinarith
  -- Step 5g: 3-step absorption on all 8 states of IsBad
  let c : ℝ := 1 / 1862
  have hc_pos : 0 < c := by norm_num [c]
  have hL3_bad : ∀ s, IsBad s → (L^[3]) (fun _ => 1) s ≤ 1 - c := by
    have hL3_le_L2 : ∀ s, (L^[3]) (fun _ => 1) s ≤ (L^[2]) (fun _ => 1) s := hLk_one_anti 2
    have hL2_le_L1 : ∀ s, (L^[2]) (fun _ => 1) s ≤ L (fun _ => 1) s := hLk_one_anti 1
    have hL3_le_L1 : ∀ s, (L^[3]) (fun _ => 1) s ≤ L (fun _ => 1) s :=
      fun s => le_trans (hL3_le_L2 s) (hL2_le_L1 s)
    have h00 : (L^[3]) (fun _ => 1) (0, 0) ≤ 1 - c := by
      change L (L (L (fun _ => 1))) (0, 0) ≤ 1 - c
      rw [hL_0_0, hL_1_1]
      exact hL_2_2
    have h11 : (L^[3]) (fun _ => 1) (1, 1) ≤ 1 - c := by
      refine le_trans (hL3_le_L2 (1, 1)) ?_
      change L (L (fun _ => 1)) (1, 1) ≤ 1 - c
      rw [hL_1_1]
      exact hL_2_2
    have h21 : (L^[3]) (fun _ => 1) (2, 1) ≤ 1 - c := by
      refine le_trans (hL3_le_L1 (2, 1)) ?_
      dsimp only [c]; linarith [hL_2_1]
    have h10 : (L^[3]) (fun _ => 1) (1, 0) ≤ 1 - c := by
      refine le_trans (hL3_le_L2 (1, 0)) ?_
      change L (L (fun _ => 1)) (1, 0) ≤ 1 - c
      rw [hL_1_0]
      dsimp only [c]; linarith [hL_2_1]
    have h31 : (L^[3]) (fun _ => 1) (3, 1) ≤ 1 - c := by
      refine le_trans (hL3_le_L1 (3, 1)) ?_
      dsimp only [c]; linarith [hL_3_1]
    have h12 : (L^[3]) (fun _ => 1) (1, 2) ≤ 1 - c := by rw [hLk_one_symm 3 1 2]; exact h21
    have h01 : (L^[3]) (fun _ => 1) (0, 1) ≤ 1 - c := by rw [hLk_one_symm 3 0 1]; exact h10
    have h13 : (L^[3]) (fun _ => 1) (1, 3) ≤ 1 - c := by rw [hLk_one_symm 3 1 3]; exact h31
    rintro ⟨x, y⟩ ⟨hal, hlt⟩
    have hxy : ¬ (2 * y + 2 ≤ x ∨ 2 * x + 2 ≤ y) := hal
    have hcases : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨
        (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h00
    · exact h01
    · exact h10
    · exact h11
    · exact h12
    · exact h21
    · exact h13
    · exact h31
  -- Step 5h: Summable visits to IsBad
  have hindBad_le : ∀ s, c * indBad s ≤ (fun _ => 1) s - (L^[3]) (fun _ => 1) s := by
    intro s
    unfold indBad
    split_ifs with h
    · linarith [hL3_bad s h]
    · linarith [hLk_one_le 3 s]
  have hsum_bad : ∀ N s₀, ∑ k ∈ Finset.range N, (L^[k]) indBad s₀ ≤ 3 / c := by
    intro N s₀
    have hterm : ∀ k, c * (L^[k]) indBad s₀ ≤
        (L^[k]) (fun _ => 1) s₀ - (L^[k + 3]) (fun _ => 1) s₀ := by
      intro k
      have h1 := hLk_mono k hindBad_le s₀
      rw [hLk_smul, hLk_sub, ← Function.iterate_add_apply] at h1
      exact h1
    have hsum1 : c * ∑ k ∈ Finset.range N, (L^[k]) indBad s₀ ≤
        ∑ k ∈ Finset.range N, ((L^[k]) (fun _ => 1) s₀ - (L^[k + 3]) (fun _ => 1) s₀) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hterm k
    have htele : ∑ k ∈ Finset.range N, ((L^[k]) (fun _ => 1) s₀ - (L^[k + 3]) (fun _ => 1) s₀) ≤
        3 := by
      have hstep : ∀ k, (L^[k]) (fun _ => 1) s₀ - (L^[k + 3]) (fun _ => 1) s₀ =
          ((L^[k]) (fun _ => 1) s₀ - (L^[k + 1]) (fun _ => 1) s₀) +
          ((L^[k + 1]) (fun _ => 1) s₀ - (L^[k + 2]) (fun _ => 1) s₀) +
          ((L^[k + 2]) (fun _ => 1) s₀ - (L^[k + 3]) (fun _ => 1) s₀) := fun k => by ring
      simp_rw [hstep, Finset.sum_add_distrib]
      have ht : ∀ m, ∑ k ∈ Finset.range N,
          ((L^[k + m]) (fun _ => 1) s₀ - (L^[k + m + 1]) (fun _ => 1) s₀) ≤ 1 := by
        intro m
        have h : ∀ M : ℕ, ∑ k ∈ Finset.range M,
            ((L^[k + m]) (fun _ => 1) s₀ - (L^[k + m + 1]) (fun _ => 1) s₀) =
            (L^[m]) (fun _ => 1) s₀ - (L^[M + m]) (fun _ => 1) s₀ := by
          intro M
          induction M with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            have : n + 1 + m = n + m + 1 := by omega
            rw [this]
            ring
        rw [h N]
        have h1 := hLk_one_le m s₀
        have h2 := hLk_nonneg (N + m) (f := fun _ => (1 : ℝ)) (fun _ => by norm_num) s₀
        linarith
      have ht0 := ht 0
      have ht1 := ht 1
      have ht2 := ht 2
      simp only [add_zero] at ht0
      have h12 : ∀ k, k + 1 + 1 = k + 2 := fun k => by omega
      have h23 : ∀ k, k + 2 + 1 = k + 3 := fun k => by omega
      simp_rw [h12] at ht1
      simp_rw [h23] at ht2
      linarith
    exact (le_div_iff₀ hc_pos).mpr (by linarith)
  -- Step 5i: Energy drift inequality for every state
  have hdrift : ∀ s, gap s ≤ energy s - L energy s + 4 * indBad s := by
    intro s
    by_cases hal : Alive s
    · by_cases hge : 2 ≤ s.1 ∧ 2 ≤ s.2
      · -- Main interior region: x ≥ 2, y ≥ 2
        have hnotBad : ¬ IsBad s := by
          intro ⟨_, hlt⟩; omega
        have hind0 : indBad s = 0 := if_neg hnotBad
        rw [hind0, mul_zero, add_zero]
        -- Pure attack bounds: pG + qG ≤ 1 - gap s / 2
        have hpG : vHi s ≤ 1 - 2 * σHi s .gather := by
          have hA : vHi s ≤ expected vHi s (σHi s) (pureMove .attack) :=
            (hHi s).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]; omega))
          rw [expected_pure_right, sum_moves] at hA
          simp only [entry, outcome] at hA
          have h1 := (abs_le.mp (vHi_abs_le_one (s.1 - 2, s.2 - 2))).2
          have h2 := (abs_le.mp (vHi_abs_le_one (s.1 - 1, s.2 - 2))).2
          have hsum := (hHi s).1.2.1
          rw [sum_moves] at hsum
          have hσ1 := (hHi s).1.1 .attack
          have hσ2 := (hHi s).1.1 .defend
          nlinarith
        have hqG : 2 * τLo s .gather - 1 ≤ vLo s := by
          have hA : expected vLo s (pureMove .attack) (τLo s) ≤ vLo s :=
            (hLo s).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]; omega))
          rw [expected_pure_left, sum_moves] at hA
          simp only [entry, outcome] at hA
          have h1 := (abs_le.mp (vLo_abs_le_one (s.1 - 2, s.2 - 2))).1
          have h2 := (abs_le.mp (vLo_abs_le_one (s.1 - 2, s.2 - 1))).1
          have hsum := (hLo s).2.1.2.1
          rw [sum_moves] at hsum
          have hτ1 := (hLo s).2.1.1 .attack
          have hτ2 := (hLo s).2.1.1 .defend
          nlinarith
        have hgap_pq : gap s ≤ 2 - 2 * (σHi s .gather + τLo s .gather) := by
          unfold gap; linarith
        -- Compute upper bound on L energy s
        have hL_en : L energy s ≤ energy s + 2 * (σHi s .gather + τLo s .gather - 1) := by
          have hdrop : L energy s ≤ ∑ i ∈ moves, ∑ j ∈ moves, σHi s i * τLo s j *
              match outcome s i j with | .next t => energy t | _ => 0 := by
            dsimp only [L]
            rw [if_pos hal]
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hHi s).1.1 i) ((hLo s).2.1.1 j))
            cases outcome s i j with
            | win₁ => exact le_rfl
            | win₂ => exact le_rfl
            | next t =>
              dsimp only
              split_ifs
              · exact le_rfl
              · unfold energy; positivity
          refine le_trans hdrop ?_
          rw [sum_moves]
          simp only [sum_moves, outcome, energy]
          have hx1 : ((s.1 - 1 : ℕ) : ℝ) = (s.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          have hx2 : ((s.1 - 2 : ℕ) : ℝ) = (s.1 : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
          have hy1 : ((s.2 - 1 : ℕ) : ℝ) = (s.2 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
          have hy2 : ((s.2 - 2 : ℕ) : ℝ) = (s.2 : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
          push_cast
          rw [hx1, hx2, hy1, hy2]
          have hsumσ := (hHi s).1.2.1
          have hsumτ := (hLo s).2.1.2.1
          rw [sum_moves] at hsumσ hsumτ
          have hσ0 := (hHi s).1.1 .gather
          have hσ1 := (hHi s).1.1 .attack
          have hσ2 := (hHi s).1.1 .defend
          have hτ0 := (hLo s).2.1.1 .gather
          have hτ1 := (hLo s).2.1.1 .attack
          have hτ2 := (hLo s).2.1.1 .defend
          have hs1 : (0 : ℝ) ≤ (s.1 : ℝ) := Nat.cast_nonneg _
          have hs2 : (0 : ℝ) ≤ (s.2 : ℝ) := Nat.cast_nonneg _
          have hid :
              (σHi s .gather * τLo s .gather * ((s.1 : ℝ) + 1 + ((s.2 : ℝ) + 1)) +
               σHi s .gather * τLo s .attack * 0 +
               σHi s .gather * τLo s .defend * ((s.1 : ℝ) + 1 + ((s.2 : ℝ) - 1)) +
              (σHi s .attack * τLo s .gather * 0 +
               σHi s .attack * τLo s .attack * ((s.1 : ℝ) - 2 + ((s.2 : ℝ) - 2)) +
               σHi s .attack * τLo s .defend * ((s.1 : ℝ) - 2 + ((s.2 : ℝ) - 1))) +
              (σHi s .defend * τLo s .gather * ((s.1 : ℝ) - 1 + ((s.2 : ℝ) + 1)) +
               σHi s .defend * τLo s .attack * ((s.1 : ℝ) - 1 + ((s.2 : ℝ) - 2)) +
               σHi s .defend * τLo s .defend * ((s.1 : ℝ) - 1 + ((s.2 : ℝ) - 1))))
              - ((s.1 : ℝ) + (s.2 : ℝ) + 2 * (σHi s .gather + τLo s .gather - 1)) =
              -((σHi s .gather * τLo s .attack + σHi s .attack * τLo s .gather) * ((s.1 : ℝ) + (s.2 : ℝ)) +
                2 * σHi s .attack * τLo s .attack +
                σHi s .attack * τLo s .defend +
                σHi s .defend * τLo s .attack) := by
            have hσD : σHi s .defend = 1 - σHi s .gather - σHi s .attack := by linarith
            have hτD : τLo s .defend = 1 - τLo s .gather - τLo s .attack := by linarith
            rw [hσD, hτD]
            ring
          have hnn : 0 ≤ (σHi s .gather * τLo s .attack + σHi s .attack * τLo s .gather) *
              ((s.1 : ℝ) + (s.2 : ℝ)) + 2 * σHi s .attack * τLo s .attack +
              σHi s .attack * τLo s .defend + σHi s .defend * τLo s .attack := by
            positivity
          linarith
        linarith
      · -- Bad region: Alive s ∧ (s.1 < 2 ∨ s.2 < 2)
        have hbad : IsBad s := ⟨hal, by omega⟩
        have hind1 : indBad s = 1 := if_pos hbad
        rw [hind1, mul_one]
        have hL_en : L energy s ≤ energy s + 2 := by
          dsimp only [L]
          rw [if_pos hal]
          calc
            ∑ i ∈ moves, ∑ j ∈ moves, σHi s i * τLo s j *
                (match outcome s i j with | .next t => if Alive t then energy t else 0 | _ => 0)
              ≤ ∑ i ∈ moves, ∑ j ∈ moves, σHi s i * τLo s j * (energy s + 2) := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hHi s).1.1 i) ((hLo s).2.1.1 j))
                have hstep : ∀ i j, match outcome s i j with
                    | .next t => energy t ≤ energy s + 2 | _ => True := by
                  intro i j
                  cases i <;> cases j <;> simp only [outcome, energy]
                  all_goals first
                    | trivial
                    | (have : ((s.1 - 2 : ℕ) : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast Nat.sub_le s.1 2;
                       have : ((s.1 - 1 : ℕ) : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast Nat.sub_le s.1 1;
                       have : ((s.2 - 2 : ℕ) : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast Nat.sub_le s.2 2;
                       have : ((s.2 - 1 : ℕ) : ℝ) ≤ (s.2 : ℝ) := by exact_mod_cast Nat.sub_le s.2 1;
                       push_cast; linarith)
                have hs := hstep i j
                cases h : outcome s i j with
                | win₁ => unfold energy; positivity
                | win₂ => unfold energy; positivity
                | next t =>
                  dsimp only
                  rw [h] at hs
                  split_ifs
                  · exact hs
                  · unfold energy; positivity
            _ = (∑ i ∈ moves, σHi s i) * (∑ j ∈ moves, τLo s j) * (energy s + 2) := by
                rw [sum_moves]
                simp only [sum_moves]
                ring
            _ = energy s + 2 := by rw [(hHi s).1.2.1, (hLo s).2.1.2.1]; ring
        linarith [gap_le_two s]
    · have hd : Dom s := by simpa [Alive] using hal
      rw [gap_eq_zero_of_dom hd]
      have hL0 : L energy s = 0 := if_neg hal
      rw [hL0]
      have hnotBad : ¬ IsBad s := fun h => hal h.1
      rw [show indBad s = 0 from if_neg hnotBad]
      unfold energy
      linarith [Nat.cast_nonneg (α := ℝ) s.1, Nat.cast_nonneg (α := ℝ) s.2]
  -- Step 5j: Sum the drift inequality and conclude gap s₀ = 0
  intro s₀
  have hgap0 : gap s₀ = 0 := by
    have hbound : ∀ N : ℕ, (N : ℝ) * gap s₀ ≤ energy s₀ + 12 / c := by
      intro N
      have hsum_gap : (N : ℝ) * gap s₀ ≤ ∑ k ∈ Finset.range N, (L^[k]) gap s₀ := by
        have hconst : (N : ℝ) * gap s₀ = ∑ _k ∈ Finset.range N, gap s₀ := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        exact Finset.sum_le_sum fun k _ => hgap_iter k s₀
      have hsum_rhs : ∑ k ∈ Finset.range N, (L^[k]) gap s₀ ≤
          ∑ k ∈ Finset.range N, ((L^[k]) energy s₀ - (L^[k + 1]) energy s₀) +
          4 * ∑ k ∈ Finset.range N, (L^[k]) indBad s₀ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk := hLk_mono k hdrift s₀
        rw [hLk_add, hLk_sub, hLk_smul, ← Function.iterate_succ_apply] at hk
        exact hk
      have htele : ∑ k ∈ Finset.range N, ((L^[k]) energy s₀ - (L^[k + 1]) energy s₀) ≤
          energy s₀ := by
        have h : ∀ M : ℕ, ∑ k ∈ Finset.range M, ((L^[k]) energy s₀ - (L^[k + 1]) energy s₀) =
            energy s₀ - (L^[M]) energy s₀ := by
          intro M
          induction M with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
        rw [h N]
        have hnn : 0 ≤ (L^[N]) energy s₀ :=
          hLk_nonneg N (fun t => by unfold energy; positivity) s₀
        linarith
      have hbad := hsum_bad N s₀
      linarith
    by_contra hne
    have hpos : 0 < gap s₀ := lt_of_le_of_ne (gap_nonneg s₀) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt ((energy s₀ + 12 / c) / gap s₀)
    have h1 := hbound N
    have h2 : energy s₀ + 12 / c < (N : ℝ) * gap s₀ := (div_lt_iff₀ hpos).mp hN
    linarith
  unfold gap at hgap0
  linarith

private lemma eq_vLo_of_isSolution {v : State → ℝ} {σ τ : State → Move → ℝ}
    (hsol : IsSolution v σ τ) : v = vLo := by
  funext s
  have ⟨h1, h2⟩ := bounds_of_isSolution hsol s
  rw [← vLo_eq_vHi s] at h2
  linarith

private lemma vLo_antisymm (x y : ℕ) : vLo (x, y) = -vLo (y, x) := by
  rw [vLo_eq_negSwap_vHi]
  simp only [negSwap]
  rw [← vLo_eq_vHi]

private lemma vLo_diag (n : ℕ) : vLo (n, n) = 0 := by
  have h := vLo_antisymm n n
  linarith

private lemma vLo_nonneg_of_ge {x y : ℕ} (h : y ≤ x) : 0 ≤ vLo (x, y) := by
  have h1 : vLo (y, y) ≤ vLo (x, y) := vLo_isMonoState h le_rfl
  rw [vLo_diag] at h1
  exact h1

/-! ### Section 6: Strict positivity above the diagonal and unbounded reachability -/

private lemma vLo_pos_of_lt : ∀ y x : ℕ, y < x → 0 < vLo (x, y) := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hxy
    match y with
    | 0 =>
      by_cases hx2 : 2 ≤ x
      · rw [dom_left vLo_abs_le_one T_vLo 0 x (by omega)]; norm_num
      · have hx1 : x = 1 := by omega
        subst hx1
        rw [fixed_eq_1_0 T_vLo vLo_isMonoState]
        linarith [vLo_2_1_ge]
    | 1 =>
      have hx2 : 2 ≤ x := by omega
      have hge : vLo (2, 1) ≤ vLo (x, 1) := vLo_isMonoState hx2 le_rfl
      linarith [vLo_2_1_ge]
    | y' + 2 =>
      have ha : 0 < vLo (x - 2, y') := ih y' (by omega) (x - 2) (by omega)
      have hb : 0 < vLo (x + 1, y' + 1) := ih (y' + 1) (by omega) (x + 1) (by omega)
      have h1 : 0 ≤ vLo (x + 1, y' + 3) := vLo_nonneg_of_ge (by omega)
      have h2 : 0 ≤ vLo (x - 2, y' + 1) := vLo_nonneg_of_ge (by omega)
      let a := vLo (x - 2, y')
      let b := vLo (x + 1, y' + 1)
      let ε : ℝ := a / (2 + a)
      have hden : 0 < 2 + a := by positivity
      have hε_pos : 0 < ε := div_pos ha hden
      have hε_lt : ε < 1 := (div_lt_one hden).mpr (by linarith)
      have hp : IsMixed x (mix ε (1 - ε) 0) :=
        isMixed_mix (le_of_lt hε_pos) (by linarith) le_rfl (by ring) (by omega) (by omega)
      let δ : ℝ := min (2 / (2 + a)) (min (a / (2 + a)) (ε * b))
      have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (mul_pos hε_pos hb))
      have hval : δ ≤ vLo (x, y' + 2) := by
        refine le_of_fixed_pure T_vLo hp fun j _ => ?_
        rw [sum_moves]
        cases j with
        | gather =>
          simp only [mix, entry, outcome, zero_mul, add_zero, mul_one]
          have h1e : 1 - ε = 2 / (2 + a) := by
            dsimp only [ε]
            field_simp
            ring
          have hle1 : δ ≤ 2 / (2 + a) := min_le_left _ _
          have hnn : 0 ≤ ε * vLo (x + 1, y' + 2 + 1) := mul_nonneg (le_of_lt hε_pos) h1
          linarith
        | attack =>
          simp only [mix, entry, outcome, zero_mul, add_zero]
          have heq : ε * -1 + (1 - ε) * a = a / (2 + a) := by
            dsimp only [ε]
            field_simp
            ring
          have hsub : y' + 2 - 2 = y' := by omega
          rw [hsub]
          have hle2 : δ ≤ a / (2 + a) := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        | defend =>
          simp only [mix, entry, outcome, zero_mul, add_zero]
          have hsub : y' + 2 - 1 = y' + 1 := by omega
          rw [hsub]
          have hle3 : δ ≤ ε * b := le_trans (min_le_right _ _) (min_le_right _ _)
          have hnn : 0 ≤ (1 - ε) * vLo (x - 2, y' + 1) := mul_nonneg (by linarith) h2
          linarith
      linarith

private lemma diag_gather_pos {v : State → ℝ} {σ τ : State → Move → ℝ}
    (hsol : IsSolution v σ τ) {n : ℕ} (hn : 2 ≤ n) :
    0 < σ (n, n) .gather ∧ 0 < τ (n, n) .gather := by
  have hv : v = vLo := eq_vLo_of_isSolution hsol
  subst hv
  have ha : 0 < vLo (n + 1, n - 1) := vLo_pos_of_lt (n - 1) (n + 1) (by omega)
  have hb : 0 < vLo (n - 1, n - 2) := vLo_pos_of_lt (n - 2) (n - 1) (by omega)
  have hna : vLo (n - 1, n + 1) = -vLo (n + 1, n - 1) := vLo_antisymm _ _
  have hnb : vLo (n - 2, n - 1) = -vLo (n - 1, n - 2) := vLo_antisymm _ _
  have h0 := vLo_diag n
  have h1 := vLo_diag (n - 1)
  constructor
  · by_contra hle
    push Not at hle
    have hσG : σ (n, n) .gather = 0 := le_antisymm hle ((hsol.2 (n, n)).1.1 .gather)
    have hsum := (hsol.2 (n, n)).1.2.1
    rw [sum_moves, hσG, zero_add] at hsum
    have hσA0 := (hsol.2 (n, n)).1.1 .attack
    have hσD0 := (hsol.2 (n, n)).1.1 .defend
    have hD : vLo (n, n) ≤ expected vLo (n, n) (σ (n, n)) (pureMove .defend) :=
      (hsol.2 (n, n)).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]; omega))
    rw [expected_pure_right, sum_moves, hσG, zero_mul, zero_add] at hD
    simp only [entry, outcome, h0, h1, hnb, mul_zero, add_zero] at hD
    have hσA : σ (n, n) .attack = 0 := by nlinarith
    have hσD : σ (n, n) .defend = 1 := by linarith
    have hG : vLo (n, n) ≤ expected vLo (n, n) (σ (n, n)) (pureMove .gather) :=
      (hsol.2 (n, n)).2.2.1 _ (isMixed_pureMove (by simp [Move.cost]))
    rw [expected_pure_right, sum_moves, hσG, hσA, hσD] at hG
    simp only [entry, outcome, h0, hna, zero_mul, zero_add, one_mul] at hG
    linarith
  · by_contra hle
    push Not at hle
    have hτG : τ (n, n) .gather = 0 := le_antisymm hle ((hsol.2 (n, n)).2.1.1 .gather)
    have hsum := (hsol.2 (n, n)).2.1.2.1
    rw [sum_moves, hτG, zero_add] at hsum
    have hτA0 := (hsol.2 (n, n)).2.1.1 .attack
    have hτD0 := (hsol.2 (n, n)).2.1.1 .defend
    have hD : expected vLo (n, n) (pureMove .defend) (τ (n, n)) ≤ vLo (n, n) :=
      (hsol.2 (n, n)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]; omega))
    rw [expected_pure_left, sum_moves, hτG, zero_mul, zero_add] at hD
    simp only [entry, outcome, h0, h1, mul_zero, add_zero] at hD
    have hτA : τ (n, n) .attack = 0 := by nlinarith
    have hτD : τ (n, n) .defend = 1 := by linarith
    have hG : expected vLo (n, n) (pureMove .gather) (τ (n, n)) ≤ vLo (n, n) :=
      (hsol.2 (n, n)).2.2.2 _ (isMixed_pureMove (by simp [Move.cost]))
    rw [expected_pure_left, sum_moves, hτG, hτA, hτD] at hG
    simp only [entry, outcome, h0, zero_mul, zero_add, one_mul] at hG
    linarith

private lemma reach_diag {v : State → ℝ} {σ τ : State → Move → ℝ}
    (hsol : IsSolution v σ τ) : ∀ k : ℕ, Reach σ τ (k + 2, k + 2) := by
  intro k
  induction k with
  | zero => exact Reach.start
  | succ k ih =>
    have ⟨hσ, hτ⟩ := diag_gather_pos hsol (n := k + 2) (by omega)
    exact Reach.step ih hσ hτ rfl

end OMA.P_mo_503445

theorem OMA.solution : type_of% @OMA.S_mo_503445.main := by
  refine ⟨OMA.P_mo_503445.exists_isSolution, fun v σ τ hsol N => ?_⟩
  have hreach := OMA.P_mo_503445.reach_diag hsol N
  exact ⟨⟨(N + 2, N + 2), hreach, by omega⟩, ⟨(N + 2, N + 2), hreach, by omega⟩⟩
