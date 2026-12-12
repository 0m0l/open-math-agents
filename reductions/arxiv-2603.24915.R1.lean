import OMAStatements.S_arxiv_2603_24915

-- Reduction arxiv-2603.24915.R1
-- Credit: @bravehon8690
open Filter WeierstrassCurve OMA.S_arxiv_2603_24915
open scoped Topology Classical

namespace OMA.R_arxiv_2603_24915_R1

/-- Galois calculation. The factorial levels exhaust the local conditions.
A vanishing limit must be witnessed at finite level. -/
def H1 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    let D := fun n : ℕ =>
      let I := image E₁ E₂ n.factorial
      (Nat.card {a : I // ∀ l : ℕ, l.Prime → l ≤ n →
        ¬ (HasFixedTorsion a.val.1 l ∧ HasFixedTorsion a.val.2 l)} : ℝ) / (Nat.card I : ℝ)
    Tendsto D atTop (𝓝 (coprimalityConstant E₁ E₂)) ∧
      (coprimalityConstant E₁ E₂ = 0 → ∃ n, D n = 0)

/-- Chebotarev for each fixed division field. No uniformity in n. -/
def H2 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    let D := fun n : ℕ =>
      let I := image E₁ E₂ n.factorial
      (Nat.card {a : I // ∀ l : ℕ, l.Prime → l ≤ n →
        ¬ (HasFixedTorsion a.val.1 l ∧ HasFixedTorsion a.val.2 l)} : ℝ) / (Nat.card I : ℝ)
    let S := fun n p : ℕ => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      (localModel E₁ p).HasGoodReduction (PadicInt p) ∧
      (localModel E₂ p).HasGoodReduction (PadicInt p) ∧
      ∀ l : ℕ, l.Prime → l ≤ n →
        ¬ (l ∣ reductionCard E₁ p ∧ l ∣ reductionCard E₂ p)
    let A := fun (n : ℕ) (x : ℝ) =>
      (((Finset.range (⌊x⌋₊ + 1)).filter (S n)).card : ℝ)
    ∀ n, Tendsto (fun x => A n x / (x / Real.log x)) atTop (𝓝 (D n))

/-- Finite obstruction via Frobenius away from the exceptional primes. -/
def H3 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    let D := fun n : ℕ =>
      let I := image E₁ E₂ n.factorial
      (Nat.card {a : I // ∀ l : ℕ, l.Prime → l ≤ n →
        ¬ (HasFixedTorsion a.val.1 l ∧ HasFixedTorsion a.val.2 l)} : ℝ) / (Nat.card I : ℝ)
    let S := fun n p : ℕ => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      (localModel E₁ p).HasGoodReduction (PadicInt p) ∧
      (localModel E₂ p).HasGoodReduction (PadicInt p) ∧
      ∀ l : ℕ, l.Prime → l ≤ n →
        ¬ (l ∣ reductionCard E₁ p ∧ l ∣ reductionCard E₂ p)
    let A := fun (n : ℕ) (x : ℝ) =>
      (((Finset.range (⌊x⌋₊ + 1)).filter (S n)).card : ℝ)
    ∀ n, D n = 0 → ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x → A n x ≤ B

/-- Tail estimate. Count good primes with a nontrivial gcd whose least
prime divisor is greater than n. No Galois density appears here. -/
def H4 : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ) [E₁.IsElliptic] [E₂.IsElliptic],
    E₁.j ∉ cmJValues → E₂.j ∉ cmJValues →
    IsEmpty (FunctionField E₁ →ₐ[Qbar] FunctionField E₂) →
    let S := fun n p : ℕ => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      (localModel E₁ p).HasGoodReduction (PadicInt p) ∧
      (localModel E₂ p).HasGoodReduction (PadicInt p) ∧
      ∀ l : ℕ, l.Prime → l ≤ n →
        ¬ (l ∣ reductionCard E₁ p ∧ l ∣ reductionCard E₂ p)
    let T := fun (n : ℕ) (x : ℝ) =>
      ((((Finset.range (⌊x⌋₊ + 1)).filter (S n)).filter
        (fun p => ¬ IsCountedPrime E₁ E₂ p)).card : ℝ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ x in atTop, T n x / (x / Real.log x) < ε

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2603_24915.main := by
  intro h₁ h₂ h₃ h₄ E₁ E₂ i₁ i₂ j₁ j₂ sep
  let D := fun n : ℕ =>
    let I := image E₁ E₂ n.factorial
    (Nat.card {a : I // ∀ l : ℕ, l.Prime → l ≤ n →
      ¬ (HasFixedTorsion a.val.1 l ∧ HasFixedTorsion a.val.2 l)} : ℝ) / (Nat.card I : ℝ)
  let S := fun n p : ℕ => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (localModel E₁ p).HasGoodReduction (PadicInt p) ∧
    (localModel E₂ p).HasGoodReduction (PadicInt p) ∧
    ∀ l : ℕ, l.Prime → l ≤ n →
      ¬ (l ∣ reductionCard E₁ p ∧ l ∣ reductionCard E₂ p)
  let A := fun (n : ℕ) (x : ℝ) =>
    (((Finset.range (⌊x⌋₊ + 1)).filter (S n)).card : ℝ)
  let T := fun (n : ℕ) (x : ℝ) =>
    ((((Finset.range (⌊x⌋₊ + 1)).filter (S n)).filter
      (fun p => ¬ IsCountedPrime E₁ E₂ p)).card : ℝ)
  let C := coprimalityConstant E₁ E₂
  let P := primeCount E₁ E₂
  have lim : Tendsto D atTop (𝓝 C) := (h₁ E₁ E₂ j₁ j₂ sep).1
  have eqn (n : ℕ) (x : ℝ) : P x + T n x = A n x := by
    let s := Finset.range (⌊x⌋₊ + 1)
    have he : (s.filter (S n)).filter (IsCountedPrime E₁ E₂) =
        s.filter (IsCountedPrime E₁ E₂) := by
      ext p
      simp only [Finset.mem_filter]
      refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
      obtain ⟨hp,g₁,g₂,cop⟩ := h.2
      let : Fact p.Prime := ⟨hp⟩
      refine ⟨hp,g₁,g₂,?_⟩
      intro l hl _ hdiv
      exact hl.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hdiv.1 hdiv.2)
    have ha := (s.filter (S n)).card_filter_add_card_filter_not (IsCountedPrime E₁ E₂)
    rw [he] at ha
    change ((s.filter (IsCountedPrime E₁ E₂)).card : ℝ) + _ = _
    have hc := congrArg (fun m : ℕ => (m : ℝ)) ha
    rw [Nat.cast_add] at hc
    exact hc
  have tn (n : ℕ) (x : ℝ) : 0 ≤ T n x := Nat.cast_nonneg _
  refine ⟨ge_of_tendsto lim (.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ?_, ?_⟩
  · intro pos
    have conv : Tendsto (fun x => P x / (x / Real.log x)) atTop (𝓝 C) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have sm : 0 < ε / 3 := by positivity
      obtain ⟨n,hn,ht⟩ := ((Metric.tendsto_nhds.mp lim _ sm).and
        (h₄ E₁ E₂ j₁ j₂ sep _ sm)).exists
      have hd : Tendsto (fun x => A n x / (x / Real.log x)) atTop (𝓝 (D n)) :=
        h₂ E₁ E₂ j₁ j₂ sep n
      filter_upwards [Metric.tendsto_nhds.mp hd _ sm, ht, eventually_gt_atTop (1 : ℝ)]
        with x hx tx x1
      have nn := div_nonneg (tn n x) (div_nonneg (show 0 ≤ x by linarith) (Real.log_pos x1).le)
      have split := congrArg (fun y : ℝ => y / (x / Real.log x)) (eqn n x)
      rw [add_div] at split
      rw [Real.dist_eq, abs_lt] at hn hx ⊢
      constructor <;> linarith
    have r := conv.div_const C
    rw [div_self (show C ≠ 0 from ne_of_gt pos)] at r
    convert r using 1
    funext x
    change P x / (C * (x / Real.log x)) = P x / (x / Real.log x) / C
    rw [div_div, mul_comm C]
  · intro zero
    obtain ⟨n,hn⟩ := (h₁ E₁ E₂ j₁ j₂ sep).2 zero
    obtain ⟨B,hB⟩ := h₃ E₁ E₂ j₁ j₂ sep n hn
    refine ⟨B,fun x hx => ?_⟩
    exact (le_add_of_nonneg_right (tn n x)).trans ((eqn n x).le.trans (hB x hx))

end OMA.R_arxiv_2603_24915_R1

