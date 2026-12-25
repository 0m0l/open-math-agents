import OMAReductions.R_wp_singular_cardinals_hypothesis_R1

-- Credit: @billylubanski
/-!
# A non-strict covering bound and the successor theorem at aleph-omega

The cover members can have *any* cardinality below aleph-omega. No uniform bound
on these cardinalities, and no bound on the size of their union, is required.
The arithmetic input in H1 is Theorem 0.1(c) of M. Golshani, "Shelah's bounds
at aleph-omega", arXiv:2612.14263. H2 is the open covering problem.
-/

namespace OMA.R_wp_singular_cardinals_hypothesis_R1_H2_R1

open Cardinal Order Ordinal

/-- The successor theorem under the small-continuum hypothesis. -/
def H1 : Prop :=
  (2 : Cardinal.{0}) ^ aleph0 < aleph omega0 →
    ∃ μ : Cardinal.{0}, (aleph.{0} omega0) ^ aleph0 = Order.succ μ

/-- Cover every countable subset by a small set, allowing as many as
aleph-(omega-one) members of the family, including equality. -/
def H2 : Prop :=
  (aleph.{0} omega0).IsStrongLimit →
  ∃ (I : Type) (S : I → Set (aleph.{0} omega0).out),
    #I ≤ aleph (aleph.{0} 1).ord ∧
    (∀ i, #(S i) < aleph.{0} omega0) ∧
    ∀ t : Set (aleph.{0} omega0).out, t.Countable → ∃ i, t ⊆ S i

lemma smallPower {κ μ : Cardinal.{0}} (hs : κ.IsStrongLimit)
    (hω : aleph0 < κ) (hμ : μ < κ) : μ ^ aleph0 < κ := by
  let ν := max μ aleph0
  have hn : ν < κ := max_lt hμ hω
  have h0 : aleph0 ≤ ν := le_max_right _ _
  calc
    μ ^ aleph0 ≤ (2 ^ ν : Cardinal.{0}) ^ aleph0 :=
      power_le_power_right ((le_max_left μ aleph0).trans (cantor ν).le)
    _ = (2 : Cardinal.{0}) ^ ν := by rw [← power_mul, mul_aleph0_eq h0]
    _ < κ := hs.isStrongPrelimit hn

/-- Every sequence is encoded in a dependent sum over the cover. -/
lemma powerBound {X I : Type} (S : I → Set X)
    (hcov : ∀ t : Set X, t.Countable → ∃ i, t ⊆ S i)
    {κ θ : Cardinal.{0}} (hs : κ.IsStrongLimit) (hω : aleph0 < κ)
    (hmem : ∀ i, #(S i) < κ) (hi : #I ≤ θ) (hκ : κ ≤ θ) :
    #X ^ aleph0 ≤ θ := by
  let decode : (Σ i, ℕ → S i) → (ℕ → X) := fun p n => (p.2 n).1
  have onto : Function.Surjective decode := by
    intro f
    obtain ⟨i, h⟩ := hcov (Set.range f) (Set.countable_range f)
    exact ⟨⟨i, fun n => ⟨f n, h ⟨n, rfl⟩⟩⟩, rfl⟩
  calc
    #X ^ aleph0 = #(ℕ → X) := by rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
    _ ≤ #(Σ i, ℕ → S i) := mk_le_of_surjective onto
    _ = Cardinal.sum (fun i => #(ℕ → S i)) := by rw [mk_sigma]
    _ ≤ Cardinal.sum (fun _ : I => θ) := by
      apply Cardinal.sum_le_sum
      intro i
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
      exact (smallPower hs hω (hmem i)).le.trans hκ
    _ = #I * θ := by simp
    _ ≤ θ * θ := by gcongr
    _ = θ := Cardinal.mul_eq_self (hω.le.trans hκ)

theorem main : H1 → H2 → OMA.R_wp_singular_cardinals_hypothesis_R1.H2 := by
  intro hsucc hcov hs
  have hω : aleph0 < aleph.{0} omega0 := by
    rw [← aleph_zero, aleph_lt_aleph]
    exact omega0_pos
  obtain ⟨μ, hμ⟩ := hsucc (hs.isStrongPrelimit hω)
  obtain ⟨I, S, hi, hmem, hc⟩ := hcov hs
  have hκ : aleph.{0} omega0 ≤ aleph (aleph.{0} 1).ord := by
    rw [aleph_le_aleph, ← ord_aleph0, ord_le_ord]
    exact aleph0_le_aleph _
  have hb := powerBound S hc hs hω hmem hi hκ
  rw [mk_out, hμ] at hb
  have hlim : IsSuccLimit (aleph (aleph.{0} 1).ord) :=
    isNormal_aleph.map_isSuccLimit (isSuccLimit_ord (aleph0_le_aleph _))
  rw [hμ]
  exact hlim.succ_lt ((Order.lt_succ μ).trans_le hb)

end OMA.R_wp_singular_cardinals_hypothesis_R1_H2_R1
