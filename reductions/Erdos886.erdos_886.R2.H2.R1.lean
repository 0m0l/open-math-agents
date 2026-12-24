import OMAReductions.R_Erdos886_erdos_886_R2

-- Reduction Erdos886.erdos_886.R2.H2.R1
-- Credit: @Falcury

namespace OMA.R_Erdos886_erdos_886_R2_H2_R1

open Finset Filter Erdos886 OMA.R_Erdos886_erdos_886_R2

/- Consider the products M(S) of a fixed number of distinct tuple entries.
For a nonempty proper S put G = gcd outside S, L = lcm on S and
write G/L = u/v in lowest terms. Clearing denominators in any relation
among these products forces u to divide the coefficient of M(S).
Thus a relation having even one small nonzero coefficient suffices.
Only the range 4ε + γ < 1 can have clustered pairs. -/

/-- Finite exchange of factors. Clearing one denominator for each
removed index suffices, as the added and removed sets have equal size. -/
def H1 : Prop := ∀ (k : ℕ) (x : Fin k → ℕ) (S T : Finset (Fin k)),
    S.card = T.card → S ≠ T → ∀ G L u v : ℕ, u * L = v * G →
    (∀ i ∈ S, x i ∣ L) → (∀ j ∉ S, G ∣ x j) →
    u * (∏ i ∈ S, x i) ∣ v^k * (∏ j ∈ T, x j)

/-- Find a relation among squarefree monomials of a common degree.
Only one coefficient difference is constrained. All other coefficients
may be arbitrarily large. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → 4*ε+γ < 1 → ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i ∈ Erdos886Divisors n ε 1) →
    let W := Real.log (univ.lcm x : ℕ) - Real.log (univ.gcd x : ℕ)
    (∀ i j, i ≠ j → 2 * (Real.log (x i) + Real.log (x j) - 2 * Real.log ((x i).gcd (x j))) +
        γ * Real.log n < W) →
    ∃ r : ℕ, 0 < r ∧ r < k ∧
      ∃ c d : Finset (Fin k) → ℕ,
      (∑ T ∈ univ.powersetCard r, c T * (∏ i ∈ T, x i)) =
        (∑ T ∈ univ.powersetCard r, d T * (∏ i ∈ T, x i)) ∧
      ∃ S ∈ univ.powersetCard r, c S < d S ∧ Real.log ((d S - c S : ℕ) : ℝ) < δ * Real.log n

/-- Cancel the selected product and the cleared denominator power
after isolating one term of the relation. -/
lemma isolate {α : Type} [DecidableEq α] (F : Finset α) (S : α) (hs : S ∈ F)
    (M c d : α → ℕ) (pos : 0 < M S) (u w : ℕ) (cop : Nat.Coprime u w)
    (other : ∀ T ∈ F, S ≠ T → u * M S ∣ w * M T)
    (eq : (∑ T ∈ F, c T * M T) = ∑ T ∈ F, d T * M T) :
    u ∣ d S - c S := by
  have rest (b : α → ℕ) : u * M S ∣ w * ∑ T ∈ F.erase S, b T * M T := by
    rw [mul_sum]
    refine dvd_sum fun T hT => ?_
    obtain ⟨hne, ht⟩ := mem_erase.mp hT
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (other T ht hne.symm) _
  have both : Nat.ModEq (u * M S) (w * (c S * M S)) (w * (d S * M S)) := by
    have same := congrArg (fun z => w * z) eq
    rw [← sum_erase_add _ _ hs, ← sum_erase_add _ (fun T => d T * M T) hs,
      mul_add, mul_add] at same
    have rem := (Nat.modEq_zero_iff_dvd.mpr (rest c)).trans
      (Nat.modEq_zero_iff_dvd.mpr (rest d)).symm
    exact rem.add_left_cancel (by rw [same])
  have div := both.dvd'
  rw [← Nat.mul_sub, ← Nat.sub_mul, mul_comm (d S - c S), mul_left_comm w, mul_comm u] at div
  exact cop.dvd_of_dvd_mul_right (by
    rw [mul_comm]
    exact Nat.dvd_of_mul_dvd_mul_left pos div)

lemma detect (exchange : H1) {k r n : ℕ} (x : Fin k → ℕ) (hx : ∀ i, 0 < x i)
    (hr : 0 < r) (hk : r < k) (c d : Finset (Fin k) → ℕ)
    (eq : (∑ T ∈ univ.powersetCard r, c T * (∏ i ∈ T, x i)) =
        (∑ T ∈ univ.powersetCard r, d T * (∏ i ∈ T, x i)))
    (S : Finset (Fin k)) (hs : S ∈ univ.powersetCard r)
    (lt : c S < d S) (δ : ℝ) (small : Real.log ((d S - c S : ℕ) : ℝ) < δ * Real.log n) :
    ∃ a : Finset (Fin k), a.Nonempty ∧ aᶜ.Nonempty ∧
      Real.log (a.gcd x : ℕ) - Real.log ((a.gcd x).gcd (aᶜ.lcm x)) < δ * Real.log n := by
  have sc := (mem_powersetCard.mp hs).2
  have sn : S.Nonempty := card_pos.mp (by omega)
  have cn : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl, Fintype.card_fin]; omega)
  refine ⟨Sᶜ, cn, by simpa, ?_⟩
  rw [compl_compl]
  let G := Sᶜ.gcd x
  let L := S.lcm x
  let D := Nat.gcd G L
  let u := G / D
  let v := L / D
  obtain ⟨i, hi⟩ := cn
  have gp : 0 < G := Nat.pos_of_dvd_of_pos (gcd_dvd hi) (hx i)
  have dp : 0 < D := Nat.gcd_pos_of_pos_left L gp
  have gu : u * D = G := Nat.div_mul_cancel (Nat.gcd_dvd_left G L)
  have lv : v * D = L := Nat.div_mul_cancel (Nat.gcd_dvd_right G L)
  have ratio : u * L = v * G := by rw [← lv, ← gu]; ring
  have cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd dp
  let M := fun T : Finset (Fin k) => ∏ i ∈ T, x i
  have bound : u ∣ d S - c S := by
    refine isolate _ S hs M c d (prod_pos (fun i _ => hx i)) u (v^k) (cop.pow_right k) ?_ eq
    intro T ht ne
    exact exchange k x S T (sc.trans (mem_powersetCard.mp ht).2.symm) ne G L u v ratio
      (fun _ h => dvd_lcm h) (fun _ h => gcd_dvd (mem_compl.mpr h))
  have up : 0 < u := Nat.pos_of_dvd_of_pos bound (Nat.sub_pos_of_lt lt)
  have le : u ≤ d S - c S := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) bound
  change Real.log (G : ℝ) - Real.log (D : ℝ) < _
  have logeq := congrArg (fun z : ℕ => Real.log z) gu
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at logeq
  have est := Real.log_le_log (by positivity : 0 < (u : ℝ))
    (show (u : ℝ) ≤ ((d S - c S : ℕ) : ℝ) by exact_mod_cast le)
  linarith

lemma margin {k n : ℕ} (hk : 2 ≤ k) (hn : 1 < n) (ε γ : ℝ)
    (x : Fin k → ℕ) (mono : StrictMono x) (mem : ∀ i, x i ∈ Erdos886Divisors n ε 1)
    (cluster : ∀ i j, i ≠ j →
      2 * (Real.log (x i) + Real.log (x j) - 2 * Real.log ((x i).gcd (x j))) +
        γ * Real.log n < Real.log (univ.lcm x : ℕ) - Real.log (univ.gcd x : ℕ)) :
    4*ε+γ < 1 := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, hk⟩
  have ij : i < j := by show (0:ℕ) < 1; decide
  have pos (s : Fin k) := Nat.pos_of_dvd_of_pos (window_facts (mem s)).1 (by omega)
  have lg := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have gap := window_distance (mem i) (mem j) (mono ij)
  have inc := Real.log_lt_log (show (0:ℝ) < x i by exact_mod_cast pos i)
    (show (x i : ℝ) < x j by exact_mod_cast mono ij)
  have ldiv : univ.lcm x ∣ n := Finset.lcm_dvd fun s _ => (window_facts (mem s)).1
  have lp := Nat.pos_of_dvd_of_pos ldiv (by omega)
  have ll := Real.log_le_log (show (0:ℝ) < univ.lcm x by exact_mod_cast lp)
    (show ((univ.lcm x : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.le_of_dvd (by omega) ldiv)
  have gp : 0 < univ.gcd x := Nat.pos_of_dvd_of_pos (gcd_dvd (mem_univ i)) (pos i)
  have gl := Real.log_nonneg (show (1:ℝ) ≤ univ.gcd x by exact_mod_cast gp)
  apply lt_of_mul_lt_mul_right _ lg.le
  linarith [cluster i j ij.ne]

theorem main : H1 → H2 → OMA.R_Erdos886_erdos_886_R2.H2 := by
  intro exchange relations ε he γ hg m
  by_cases h : 4*ε+γ < 1
  · obtain ⟨k, hk, hr⟩ := relations ε he γ hg h m
    refine ⟨k, hk, fun δ hd => ?_⟩
    filter_upwards [hr δ hd, eventually_gt_atTop 1] with n H hn
    intro x mono mem W cluster
    obtain ⟨r, hr, rk, c, d, eq, S, hs, lt, small⟩ := H x mono mem cluster
    exact detect exchange x (fun i => Nat.pos_of_dvd_of_pos (window_facts (mem i)).1
      (by omega)) hr rk c d eq S hs lt δ small
  · refine ⟨m+2, by omega, fun δ _ => ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    intro x mono mem W cluster
    exact (h (margin (by omega) hn ε γ x mono mem cluster)).elim

end OMA.R_Erdos886_erdos_886_R2_H2_R1
