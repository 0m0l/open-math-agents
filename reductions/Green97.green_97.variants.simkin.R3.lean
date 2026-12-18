import FormalConjectures.GreensOpenProblems.«97»

/-! Credit: @bigdegenenergy.

Finite entropy programs for queens. A cell has probability p i j / m; d k is the
unused fraction of diagonal k. Reflection makes the two diagonal terms equal.
The extra empty diagonal has slack one and contributes zero. The set of attainable
costs is repeated literally so each step can be taken up independently.

For the link to continuous entropy, spread each cell's mass uniformly on its square.
The diagonal density then interpolates the discrete diagonal loads linearly, so
convexity of x log x bounds its slack cost above by the discrete sum. In the other
direction one can approximate the symmetric optimum by regular densities before
sampling on fine grids. The two numerical steps involve no queens counts.
-/

open Filter Green97
open scoped Topology

namespace OMA.R_Green97_green_97_variants_simkin_R3

/-- Entropy upper bound on the count: find a finite profile at near the observed cost. -/
def H1 : Prop :=
  let S : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
    (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
    c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ c ∈ S,
    c ≤ Real.log n - Real.log (numQueens n) / n + ε

/-- Construction lower bound on the count for each fixed strictly feasible profile. -/
def H2 : Prop :=
  let S : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
    (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
    c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}
  ∀ c ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    Real.log n - Real.log (numQueens n) / n ≤ c + ε

/-- Primal certificate: one grid suffices. -/
def H3 : Prop :=
  let S : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
    (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
    c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}
  ∃ c ∈ S, c < 1.9449

/-- Uniform lower certificate for the convex objective. -/
def H4 : Prop :=
  let S : Set ℝ := {c | ∃ m : ℕ, 0 < m ∧ ∃ p : Fin m → Fin m → ℝ,
    let d := fun k : ℕ => 1 - ∑ i, ∑ j, if i.val + j.val = k then p i j else 0
    (∀ i j, 0 < p i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1) ∧
    (∀ i j, p i (Fin.rev j) = p i j) ∧ (∀ k, 0 < d k) ∧
    c = 3 + ((∑ i, ∑ j, p i j * Real.log (m * p i j)) +
      2 * ∑ k ∈ Finset.range (2*m), d k * Real.log (d k)) / m}
  ∀ c ∈ S, 1.941 ≤ c

lemma variational_limit {S : Set ℝ} {f : ℕ → ℝ}
    (hp : ∃ c ∈ S, c < 1.9449) (hd : ∀ c ∈ S, 1.941 ≤ c)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ c ∈ S, c ≤ f n + ε)
    (hl : ∀ c ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ c + ε) :
    ∃ a : ℝ, 1.94 < a ∧ a < 1.9449 ∧ Tendsto f atTop (𝓝 a) := by
  obtain ⟨x,hx,hx'⟩ := hp
  have hb : BddBelow S := ⟨1.941, hd⟩
  have hn : S.Nonempty := ⟨x,hx⟩
  refine ⟨sInf S, lt_of_lt_of_le (by norm_num : (1.94 : ℝ) < 1.941)
    (le_csInf hn hd), lt_of_le_of_lt (csInf_le hb hx) hx', tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b h
    filter_upwards [hu ((sInf S - b)/2) (by linarith)] with n hn'
    obtain ⟨c,hc,he⟩ := hn'
    linarith [csInf_le hb hc]
  · intro b h
    obtain ⟨c,hc,hcb⟩ := exists_lt_of_csInf_lt hn h
    filter_upwards [hl c hc ((b-c)/2) (by linarith)] with n hn'
    linarith

lemma roots_of_cost {q : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => Real.log n - Real.log (q n) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (q n : ℝ) ^ ((1 : ℝ) / n) / n) atTop (𝓝 (Real.exp (-a))) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply (Real.continuous_exp.continuousAt.tendsto.comp h.neg).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_gt_atTop (a+1)),
    h.eventually (gt_mem_nhds (show a < a+1 by linarith))] with n hn hlog hcost
  have hp : 0 < q n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcost
    exact (not_lt_of_ge hlog.le) hcost
  have hq : 0 < (q n : ℝ) := by exact_mod_cast hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.exp (-(Real.log n - Real.log (q n) / n)) = _
  rw [neg_sub, Real.exp_sub, Real.exp_log hn', Real.rpow_def_of_pos hq]
  congr 2
  ring

theorem main : H1 → H2 → H3 → H4 → type_of% @Green97.green_97.variants.simkin := by
  intro hu hl hp hd
  unfold H3 at hp
  obtain ⟨a,ha,hb,h⟩ := variational_limit
    (f := fun n : ℕ => Real.log n - Real.log (numQueens n) / n) hp hd hu hl
  exact ⟨a,ha,hb,roots_of_cost h⟩

end OMA.R_Green97_green_97_variants_simkin_R3
