import FormalConjectures.Wikipedia.SteinerSystem

/-! Signed block weights and descent by trades.
The incidence equations are linear over the integers. A trade preserves them,
and a negative first variation exceeding half the squared length of the
trade forces strict descent. At a minimum, nonnegative integral weights give
an exact cover on every row. -/

namespace OMA.R_SteinerSystems_large_steiner_systems_R2

-- Signed existence needs no positivity constraints.
def H1 : Prop :=
  ∀ n k t : ℕ, t < k → k + t ≤ n → (∀ i ≤ t, (k - i).choose (t - i) ∣ (n - i).choose (t - i)) →
    ∃ w : Finset (Fin n) → ℤ, (∀ R : Finset (Fin n), R.card = t →
      (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·), w B) = 1)

-- Seek a descent direction in the integer kernel at each signed solution
-- having a negative coordinate. No sign condition is imposed on the new point.
def H2 : Prop :=
  ∃ n k t : ℕ, k < n ∧ t < k ∧ 5 < t ∧ t < 10 ∧ n < 200 ∧
    k + t ≤ n ∧ (∀ i ≤ t, (k - i).choose (t - i) ∣ (n - i).choose (t - i)) ∧
    ∀ w : Finset (Fin n) → ℤ, (∀ R : Finset (Fin n), R.card = t →
      (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·), w B) = 1) →
      (∃ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), w B < 0) →
      ∃ d : Finset (Fin n) → ℤ, (∀ R : Finset (Fin n), R.card = t →
      (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·), d B) = 0) ∧
        (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), d B ^ 2) < -2 * ∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), w B * d B

private lemma extract {n k t : ℕ} (w : Finset (Fin n) → ℤ)
    (hw : (∀ R : Finset (Fin n), R.card = t →
      (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·), w B) = 1)) (pos : ∀ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), 0 ≤ w B) :
    Nonempty (SteinerSystems.SteinerSystem t k n) := by
  refine ⟨⟨(Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun B => w B = 1), ?_, ?_⟩⟩
  · intro B hB
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  intro R hR
  let S := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·)
  have hs : ∑ B ∈ S, w B = 1 := hw R hR
  have hp : ∀ B ∈ S, 0 ≤ w B := fun B h => pos B (Finset.mem_filter.mp h).1
  rw [Finset.filter_comm]
  change (S.filter (fun B => w B = 1)).card = 1
  suffices h : ((S.filter (fun B => w B = 1)).card : ℤ) = 1 by exact_mod_cast h
  rw [← Finset.sum_boole, ← hs]
  apply Finset.sum_congr rfl
  intro B hB
  have lo := hp B hB
  have hi := Finset.single_le_sum hp hB
  rw [hs] at hi
  split <;> omega

theorem main : H1 → H2 → type_of% @SteinerSystems.large_steiner_systems := by
  classical
  intro signed descent
  obtain ⟨n, k, t, hnk, hkt, ht, ht', hn, hsize, hc, move⟩ := descent
  obtain ⟨w₀, hw₀⟩ := signed n k t hkt hsize hc
  let E := fun w : Finset (Fin n) → ℤ => ∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), w B ^ 2
  have existsE : ∃ m : ℕ, ∃ w : Finset (Fin n) → ℤ, (∀ R : Finset (Fin n), R.card = t →
      (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·), w B) = 1) ∧ (E w).toNat = m :=
    ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec existsE
  have pos : ∀ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), 0 ≤ w B := by
    intro B hB
    by_contra! neg
    obtain ⟨d, hd, improve⟩ := move w hw ⟨B, hB, neg⟩
    let v := fun A => w A + d A
    have hv : (∀ R : Finset (Fin n), R.card = t →
      (∑ B ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (R ⊆ ·), v B) = 1) := by
      intro R hR
      simp only [v, Finset.sum_add_distrib, hw R hR, hd R hR, add_zero]
    have expansion : E v = E w + 2 * (∑ A ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), w A * d A) +
        ∑ A ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))), d A ^ 2 := by
      unfold E
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro A _
      dsimp [v]
      ring
    have ev : 0 ≤ E v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have lt : E v < E w := by linarith
    have minimal : Nat.find existsE ≤ (E v).toNat := Nat.find_min' existsE ⟨v, hv, rfl⟩
    omega
  obtain ⟨sys⟩ := extract w hw pos
  exact ⟨⟨n, k, t, hnk, hkt, ht, ht', hn, sys⟩⟩

end OMA.R_SteinerSystems_large_steiner_systems_R2
