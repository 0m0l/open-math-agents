import OMAStatements.S_mo_380178

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_380178_R1

open Filter
open scoped Topology
open OMA.S_mo_380178 (tower ratio)

/-- A low entry bounds the denominator towers. Among positive towers with entries at
least two, a strict pointwise comparison forces the two ratios to opposite endpoints. -/
def H1 : Prop :=
  (∀ a b : ℕ → ℕ, (∀ n, 2 ≤ a n) → (∃ k, b k < 2) →
    Tendsto (ratio a b) atTop (𝓝 ⊤)) ∧
  (∀ a b : ℕ → ℕ, (∀ n, 2 ≤ b n) → (∀ n, b n ≤ a n) →
    (∃ k, b k < a k) →
    Tendsto (ratio a b) atTop (𝓝 ⊤) ∧ Tendsto (ratio b a) atTop (𝓝 0))

/-- The remaining existence problem: both sequences stay above one and their entries
cross in both directions. -/
def H2 : Prop :=
  ∃ a b : ℕ → ℕ, (∀ n, 2 ≤ a n) ∧ (∀ n, 2 ≤ b n) ∧
    (∃ i, a i < b i) ∧ (∃ j, b j < a j) ∧
    ((liminf (ratio a b) atTop ≠ 0 ∧ liminf (ratio a b) atTop ≠ ⊤) ∨
     (limsup (ratio a b) atTop ≠ 0 ∧ limsup (ratio a b) atTop ≠ ⊤))

theorem tower_growth (n : ℕ) (c : ℕ → ℕ) (hc : ∀ j, 2 ≤ c j) :
    n + 2 ≤ tower n c := by
  induction n generalizing c with
  | zero => exact hc 0
  | succ n ih =>
    have ht := ih (fun j => c (j + 1)) (fun j => hc (j + 1))
    have hc0 := hc 0
    have h := Nat.mul_le_pow (a := c 0) (by omega) (tower n (fun j => c (j + 1)))
    have h' := Nat.mul_le_mul_right (tower n (fun j => c (j + 1))) hc0
    rw [tower]
    omega

private theorem tower_mono (n : ℕ) (a b : ℕ → ℕ) (hb : ∀ j, 2 ≤ b j)
    (hab : ∀ j, b j ≤ a j) : tower n b ≤ tower n a := by
  induction n generalizing a b with
  | zero => exact hab 0
  | succ n ih =>
    rw [tower, tower]
    exact (Nat.pow_le_pow_left (hab 0) _).trans
      (Nat.pow_le_pow_right (by have := hb 0; have := hab 0; omega)
        (ih _ _ (fun j => hb (j + 1)) (fun j => hab (j + 1))))

private theorem tower_bounded (k : ℕ) (b : ℕ → ℕ) (hk : b k < 2) :
    ∃ C : ℕ, ∀ n ≥ k, tower n b ≤ C := by
  induction k generalizing b with
  | zero =>
    refine ⟨1, ?_⟩
    intro n _
    cases n with
    | zero => exact Nat.le_of_lt_succ hk
    | succ n =>
      rw [tower]
      calc
        _ ≤ 1 ^ tower n (fun j => b (j + 1)) := Nat.pow_le_pow_left (by omega) _
        _ = 1 := one_pow _
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih (fun j => b (j + 1)) hk
    refine ⟨(max 1 (b 0)) ^ C, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [tower]
      exact (Nat.pow_le_pow_left (le_max_right 1 (b 0)) _).trans
        (Nat.pow_le_pow_right (by have := le_max_left 1 (b 0); omega) (hC n (by omega)))

/-- An integral form of the linear lower bound from the binomial theorem. -/
private theorem adjacent_pow_bound (x t : ℕ) :
    x ^ t * (x + t) ≤ x * (x + 1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      x ^ (t + 1) * (x + (t + 1)) ≤ (x ^ t * (x + t)) * (x + 1) := by
        rw [pow_succ]
        have h := Nat.mul_le_mul_left (x ^ t) (show
          x * (x + (t + 1)) ≤ (x + t) * (x + 1) by nlinarith)
        simpa only [Nat.mul_assoc] using h
      _ ≤ (x * (x + 1) ^ t) * (x + 1) := Nat.mul_le_mul_right _ ih
      _ = x * (x + 1) ^ (t + 1) := by rw [pow_succ, Nat.mul_assoc]

private theorem tower_amplification (k : ℕ) (a b : ℕ → ℕ)
    (hb : ∀ j, 2 ≤ b j) (hab : ∀ j, b j ≤ a j) (hk : b k < a k) (M : ℕ) :
    ∃ N, ∀ n ≥ N, M * tower n b ≤ tower n a := by
  induction k generalizing a b M with
  | zero =>
    refine ⟨M * b 0 + 1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [tower, tower]
      let t := tower n (fun j => b (j + 1))
      have ht : n + 2 ≤ t := tower_growth n _ (fun j => hb (j + 1))
      have hMt : M * b 0 ≤ b 0 + t := by omega
      have hpow : M * b 0 ^ t ≤ (b 0 + 1) ^ t := by
        have hc := Nat.mul_le_mul_left ((b 0) ^ t) hMt
        have hd := hc.trans (adjacent_pow_bound (b 0) t)
        apply Nat.le_of_mul_le_mul_left _ (show 0 < b 0 by have := hb 0; omega)
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hd
      exact hpow.trans ((Nat.pow_le_pow_left (show b 0 + 1 ≤ a 0 by omega) t).trans
        (Nat.pow_le_pow_right (by have := hb 0; omega)
          (tower_mono n _ _ (fun j => hb (j + 1)) (fun j => hab (j + 1)))))
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih (fun j => a (j + 1)) (fun j => b (j + 1))
      (fun j => hb (j + 1)) (fun j => hab (j + 1)) hk (M + 1)
    refine ⟨N + 1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [tower, tower]
      let x := tower n (fun j => a (j + 1))
      let y := tower n (fun j => b (j + 1))
      have hy := tower_growth n _ (fun j => hb (j + 1))
      have hxy : (M + 1) * y ≤ x := hN n (by omega)
      have hyM : M ≤ M * y := by
        simpa using Nat.mul_le_mul_left M (show 1 ≤ y by exact le_trans (by omega) hy)
      have hsum : y + M ≤ x := by rw [Nat.add_mul, one_mul] at hxy; omega
      have hM : M ≤ b 0 ^ M := by
        have h0 := hb 0
        have h := Nat.mul_le_pow (a := b 0) (by omega) M
        have h' := Nat.mul_le_mul_right M h0
        omega
      calc
        M * b 0 ^ y ≤ b 0 ^ M * b 0 ^ y := Nat.mul_le_mul_right _ hM
        _ = b 0 ^ (y + M) := by rw [pow_add, Nat.mul_comm]
        _ ≤ a 0 ^ (y + M) := Nat.pow_le_pow_left (hab 0) _
        _ ≤ a 0 ^ x := Nat.pow_le_pow_right (by have := hb 0; have := hab 0; omega) hsum

private theorem quotient_top (a b : ℕ → ℕ)
    (h : ∀ m : ℕ, ∀ᶠ n in atTop, m * tower n b < tower n a) :
    Tendsto (ratio a b) atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top_iff_nat.mpr
  intro m
  filter_upwards [h m] with n hn
  apply (ENNReal.lt_div_iff_mul_lt (Or.inr (ENNReal.natCast_ne_top m))
    (Or.inl (ENNReal.natCast_ne_top (tower n b)))).2
  exact_mod_cast hn

/-- The ordered case and the case of a low entry require no existence assumption. -/
theorem ordered_and_bounded : H1 := by
  constructor
  · intro a b ha hb
    obtain ⟨k, hk⟩ := hb
    obtain ⟨C, hC⟩ := tower_bounded k b hk
    apply quotient_top
    intro m
    filter_upwards [eventually_ge_atTop (max k (m * C))] with n hn
    have h₀ := hC n ((le_max_left _ _).trans hn)
    have h₁ := Nat.mul_le_mul_left m h₀
    have h₂ := tower_growth n a ha
    have h₃ := (le_max_right k (m * C)).trans hn
    omega
  · intro a b hb hab hs
    obtain ⟨k, hk⟩ := hs
    have htop : Tendsto (ratio a b) atTop (𝓝 ⊤) := by
      apply quotient_top
      intro m
      obtain ⟨N, hN⟩ := tower_amplification k a b hb hab hk (m + 1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h := hN n hn
      have hp := tower_growth n b hb
      rw [Nat.add_mul, one_mul] at h
      omega
    refine ⟨htop, ?_⟩
    have hinv : (fun n => (ratio a b n)⁻¹) = ratio b a := by
      funext n
      unfold ratio
      apply ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top (tower n b)))
      left
      have hp := tower_growth n b hb
      exact_mod_cast (show tower n b ≠ 0 by omega)
    simpa only [hinv, ENNReal.inv_top] using htop.inv

private theorem endpoint_excludes {u : ℕ → ENNReal} {p : ENNReal}
    (hp : p = 0 ∨ p = ⊤) (hu : Tendsto u atTop (𝓝 p)) :
    ¬ ((liminf u atTop ≠ 0 ∧ liminf u atTop ≠ ⊤) ∨
       (limsup u atTop ≠ 0 ∧ limsup u atTop ≠ ⊤)) := by
  rw [hu.liminf_eq, hu.limsup_eq]
  rcases hp with rfl | rfl <;> simp

/-- The restrictions in the remainder exclude no possible witnesses. -/
theorem witness_must_cross (h₁ : H1) (a b : ℕ → ℕ) (ha : ∀ n, 2 ≤ a n)
    (hne : b ≠ a)
    (hw : (liminf (ratio a b) atTop ≠ 0 ∧ liminf (ratio a b) atTop ≠ ⊤) ∨
          (limsup (ratio a b) atTop ≠ 0 ∧ limsup (ratio a b) atTop ≠ ⊤)) :
    (∀ n, 2 ≤ b n) ∧ (∃ i, a i < b i) ∧ (∃ j, b j < a j) := by
  classical
  have hb : ∀ n, 2 ≤ b n := by
    intro n
    by_contra! h
    exact endpoint_excludes (Or.inr rfl) (h₁.1 a b ha ⟨n, h⟩) hw
  refine ⟨hb, ?_, ?_⟩
  · by_contra! hba
    have hs : ∃ j, b j < a j := by
      by_contra! hab
      exact hne (funext fun j => le_antisymm (hba j) (hab j))
    exact endpoint_excludes (Or.inr rfl) (h₁.2 a b hb hba hs).1 hw
  · by_contra! hab
    have hs : ∃ j, a j < b j := by
      by_contra! hba
      exact hne (funext fun j => le_antisymm (hba j) (hab j))
    exact endpoint_excludes (Or.inl rfl) (h₁.2 b a ha hab hs).2 hw

theorem main : H1 → H2 → type_of% @OMA.S_mo_380178.main := by
  intro _ h₂
  obtain ⟨a, b, ha, _, ⟨i, hi⟩, _, hw⟩ := h₂
  refine ⟨a, b, ha, ?_, hw⟩
  intro heq
  exact (ne_of_lt hi) (congrFun heq.symm i)

end OMA.R_mo_380178_R1
