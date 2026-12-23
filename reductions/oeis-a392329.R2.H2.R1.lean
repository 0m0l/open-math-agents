import OMAReductions.R_oeis_a392329_R2
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Reduction oeis-a392329.R2.H2.R1 of step oeis-a392329.R2.H2
-- Credit: @RoaringRagnar

/-!
# A finite search region for each period in A392329

Rotate a hypothetical cycle above 47 to its minimum p and let L be its
first return time. The cofactor product D after k steps satisfies
6^k p ≤ D x_k. If p > L 6^(L-1), the accumulated rounding error stays
below p for every k ≤ L, forcing D ≤ 6^k by integrality. At k = L the
lower bound is strict, giving a contradiction.

With p bounded, split according to the first nonunit cofactor. If it
occurs immediately, it must be 5. Otherwise the first run consists of
at most three affine steps, since the nonzero residues advance modulo 5.
The two tests below concern only explicit prime candidates in a finite
interval for each L. The separate two-block bound has no size cutoff.
-/

namespace OMA.R_oeis_a392329_R2_H2_R1

open OMA.S_oeis_a392329

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40cbb159d0bbac685afa86130567b8e8a248b37c/reductions/oeis-a392329.R1.lean#L25-L33 (via LTS Wiki)
lemma gpf_spec (m : ℕ) (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image m.primeFactors id hne
  have hsup : gpf m = a := by
    unfold gpf
    exact le_antisymm (Finset.sup_le fun b hb => hmax b hb) (Finset.le_sup (f := id) ha)
  rw [hsup]
  have := Nat.mem_primeFactors.mp ha
  exact ⟨this.1, this.2.1⟩

/-- A prime above 5 cannot be a multiple of 5. -/
private theorem nonzero_residue {x : ℕ} (hx : x.Prime) (hb : 5 < x) : x % 5 ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega

/-- Each unit cofactor advances the residue by one without wrapping through zero. -/
theorem prime_run {p : ℕ}
    (prime : ∀ i : ℕ, (g^[i] p).Prime) (k : ℕ)
    (unit : ∀ i : ℕ, i < k → g^[i+1] p = 6 * g^[i] p + 1) :
    (g^[k] p) % 5 = p % 5 + k ∧ p % 5 + k ≤ 4 := by
  induction k with
  | zero => exact ⟨rfl, Nat.le_of_lt_succ (Nat.mod_lt p (by decide : 0 < 5))⟩
  | succ k ih =>
    obtain ⟨heq, hle⟩ := ih (fun i hi => unit i (by omega))
    have step := unit k (by omega)
    have hp := (prime k).pos
    have hn := nonzero_residue (prime (k+1)) (by omega)
    omega

private theorem prime_on_return {p L : ℕ} (hp : 0 < p) (hL : 0 < L)
    (cycle : g^[L] p = p) : ∀ i : ℕ, (g^[i] p).Prime := by
  have pos (i : ℕ) : 0 < g^[i] p := by
    induction i with
    | zero => exact hp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (gpf_spec (6 * g^[i] p + 1) (by omega)).1.pos
  have nextPrime (i : ℕ) : (g^[i+1] p).Prime := by
    rw [Function.iterate_succ_apply']
    exact (gpf_spec (6 * g^[i] p + 1) (by have := pos i; omega)).1
  intro i
  cases i with
  | zero =>
    have h := nextPrime (L-1)
    rw [Nat.sub_add_cancel hL, cycle] at h
    exact h
  | succ i => exact nextPrime i

/-- A prime starting point allows at most three consecutive unit cofactors.
The exceptional residue zero starts at 5, where the second edge is nonunit. -/
theorem unit_bound {p : ℕ} (prime : ∀ i : ℕ, (g^[i] p).Prime) (k : ℕ)
    (unit : ∀ i : ℕ, i < k → g^[i+1] p = 6 * g^[i] p + 1) :
    k ≤ 3 := by
  have hp : p.Prime := prime 0
  by_cases h : p % 5 = 0
  · have hp5 := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    have he : p = 5 := by omega
    by_contra! hlong
    have hsecond := unit 1 (by omega)
    rw [he] at hsecond
    exact (show g^[2] 5 ≠ 6 * g^[1] 5 + 1 by decide +kernel) hsecond
  · have := (prime_run prime k unit).2
    omega

/-- A positive return consisting of two blocks of affine rises each
followed by one unrestricted edge has total length at most eight. -/
theorem two_block_bound {p : ℕ} (hp : 0 < p) (u v : ℕ) (cycle : g^[u+v] p = p)
    (first : ∀ i : ℕ, i + 1 < u → g^[i+1] p = 6 * g^[i] p + 1)
    (second : ∀ i : ℕ, i + 1 < v → g^[u+i+1] p = 6 * g^[u+i] p + 1) :
    u + v ≤ 8 := by
  by_contra! h
  have prime := prime_on_return hp (show 0 < u+v by omega) cycle
  have b₁ := unit_bound prime (u-1) (fun i hi => first i (by omega))
  have prime' (i : ℕ) : (g^[i] (g^[u] p)).Prime := by
    rw [← Function.iterate_add_apply]
    exact prime _
  have b₂ := unit_bound prime' (v-1) (by
    intro i hi
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show i+1+u = u+i+1 by omega, Nat.add_comm i u]
    exact second i (by omega))
  omega

/-- If the minimum p were too large, no integral prefix cofactor product D
could exceed 6^k. At a positive return the strict lower bound forces it to. -/
theorem minimum_bound {p L : ℕ} (hL : 0 < L)
    (hm : ∀ i : ℕ, p ≤ g^[i] p) (hr : g^[L] p = p) :
    p ≤ L * 6 ^ (L - 1) := by
  by_contra ht
  have small (k : ℕ) (hk : k ≤ L) : k * 6^k < 6*p := by
    calc
      k * 6^k ≤ L * 6^L := Nat.mul_le_mul hk (Nat.pow_le_pow_right (by decide) hk)
      _ = 6 * (L * 6^(L-1)) := by
        conv => lhs; rhs; rw [← Nat.sub_add_cancel hL, pow_succ]
        ring
      _ < 6*p := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  have bounds (k : ℕ) (hk : k ≤ L) :
      ∃ D : ℕ, 0 < D ∧ D ≤ 6^k ∧ 6^k*p ≤ D * g^[k] p ∧
        (0 < k → 6^k*p < D * g^[k] p) ∧
        6 * (D * g^[k] p) ≤ 6 * (6^k*p) + k * 6^k := by
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨D, hD, hcap, hlo, _, hup⟩ := ih (by omega)
      obtain ⟨c, hc⟩ := (gpf_spec (6 * g^[k] p + 1) (by have hkm := hm k; have hsm := small 0 (Nat.zero_le L); omega)).2
      change 6 * g^[k] p + 1 = g (g^[k] p) * c at hc
      have hpos : 0 < c := by
        by_contra! h
        rw [show c = 0 by omega, mul_zero] at hc
        omega
      have step : D * c * g^[k+1] p = 6 * (D * g^[k] p) + D := by
        rw [Function.iterate_succ_apply', mul_assoc D, mul_comm c, ← hc]
        ring
      have lower : 6^(k+1)*p < D * c * g^[k+1] p := by
        rw [step, pow_succ]
        nlinarith only [hlo, hD]
      have upper : 6 * (D * c * g^[k+1] p) ≤ 6 * (6^(k+1)*p) + (k+1)*6^(k+1) := by
        rw [step, pow_succ]
        nlinarith only [hup, hcap]
      refine ⟨D*c, Nat.mul_pos hD hpos, ?_, lower.le, fun _ => lower, upper⟩
      by_contra! h
      have hbad := Nat.mul_le_mul (show 6^(k+1)+1 ≤ D*c from h) (hm (k+1))
      rw [add_mul, one_mul] at hbad
      have := small (k+1) hk
      omega
  obtain ⟨D, _, hcap, _, hlt, _⟩ := bounds L le_rfl
  have h := hlt hL
  rw [hr] at h
  exact h.not_ge (Nat.mul_le_mul_right p hcap)

/-- The immediate nonunit case. At a large minimum, a proper cofactor
must be 5. The remaining orbit is tested only up to the first return. -/
def H1 : Prop :=
  ∀ L p : ℕ, 3 ≤ L → p.Prime → 47 < p → p ≤ L * 6^(L-1) → p % 5 = 4 →
    let q := (6*p+1)/5
    q.Prime → (∀ t : ℕ, t < L-1 → p < g^[t] q) → g^[L-1] q ≠ p

/-- The initial affine run case. Test only prime runs of length k from
1 through 4 - (p mod 5), followed by the first composite. -/
def H2 : Prop :=
  ∀ L p k : ℕ, 3 ≤ L → p.Prime → 47 < p → p ≤ L * 6^(L-1) →
    0 < k → k < L → p % 5 + k ≤ 4 →
    let A := fun x : ℕ => 6*x+1
    (∀ i : ℕ, i < k → (A^[i+1] p).Prime) → ¬ (A^[k+1] p).Prime →
    let q := gpf (A^[k+1] p)
    (∀ t : ℕ, t < L-(k+1) → p < g^[t] q) → g^[L-(k+1)] q ≠ p

/-- At a cycle minimum above 47, any nonunit first cofactor is five. -/
theorem first_cofactor {p : ℕ} (hp : 47 < p) (hm : p ≤ g p)
    (hn : g p ≠ 6*p+1) : p % 5 = 4 ∧ g p = (6*p+1)/5 := by
  obtain ⟨c, hc⟩ := (gpf_spec (6*p+1) (by omega)).2
  change 6*p+1 = g p * c at hc
  have hcub : c < 7 := by
    by_contra! h
    have := Nat.mul_le_mul hm h
    omega
  have h2 : c % 2 ≠ 0 := by
    intro he
    have := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) (g p)
    rw [← hc] at this
    omega
  have h3 : c % 3 ≠ 0 := by
    intro he
    have := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) (g p)
    rw [← hc] at this
    omega
  have h1 : c ≠ 1 := by
    intro he
    rw [he, mul_one] at hc
    exact hn hc.symm
  rw [show c = 5 by omega] at hc
  omega

private theorem exclude_minimum (h₁ : H1) (h₂ : H2) {p : ℕ} (big : 47 < p)
    (hm : ∀ t : ℕ, p ≤ g^[t] p) (returning : ∃ L : ℕ, 0 < L ∧ g^[L] p = p) :
    False := by
  let L := Nat.find returning
  obtain ⟨hL, cycle⟩ := Nat.find_spec returning
  change 0 < L at hL
  change g^[L] p = p at cycle
  have strict (t : ℕ) (ht : 0 < t) (htL : t < L) : p < g^[t] p := by
    exact lt_of_le_of_ne (hm t) fun he => Nat.find_min returning htL ⟨ht, he.symm⟩
  have cap := minimum_bound hL hm cycle
  have h3 : 3 ≤ L := by
    by_contra! h
    rcases (show L = 1 ∨ L = 2 by omega) with hv | hv <;> rw [hv] at cap <;>
      norm_num at cap <;> omega
  have prime := prime_on_return (show 0 < p by omega) hL cycle
  have pp : p.Prime := prime 0
  have stopped : ∃ k : ℕ, g^[k+1] p ≠ 6 * g^[k] p + 1 := by
    by_contra! hall
    have := unit_bound prime 4 (fun i _ => hall i)
    omega
  let k := Nat.find stopped
  have hstop : g^[k+1] p ≠ 6 * g^[k] p + 1 := Nat.find_spec stopped
  have run (i : ℕ) (hi : i < k) : g^[i+1] p = 6 * g^[i] p + 1 :=
    not_not.mp (Nat.find_min stopped hi)
  have hk : k < L := by
    by_contra! h
    have hres := (prime_run prime L (fun i hi => run i (lt_of_lt_of_le hi h))).1
    rw [cycle] at hres
    omega
  have tail (t : ℕ) (ht : t < L-(k+1)) : p < g^[t] (g^[k+1] p) := by
    rw [← Function.iterate_add_apply]
    exact strict _ (by omega) (by omega)
  have close : g^[L-(k+1)] (g^[k+1] p) = p := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk, cycle]
  by_cases hk0 : k = 0
  · rw [hk0] at hstop tail close
    obtain ⟨hmod, hq⟩ := first_cofactor big (hm 1) hstop
    have hqprime : (g p).Prime := prime 1
    change (∀ t : ℕ, t < L-1 → p < g^[t] (g p)) at tail
    change g^[L-1] (g p) = p at close
    rw [hq] at hqprime tail close
    exact h₁ L p h3 pp big cap hmod hqprime tail close
  · let A := fun x : ℕ => 6*x+1
    have agree (i : ℕ) (hi : i ≤ k) : A^[i] p = g^[i] p := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega), run i hi]
    have first (i : ℕ) (hi : i < k) : (A^[i+1] p).Prime := by
      rw [agree _ hi]
      exact prime _
    have endRun : A^[k+1] p = 6 * g^[k] p + 1 := by
      rw [Function.iterate_succ_apply', agree k le_rfl]
    have composite : ¬ (A^[k+1] p).Prime := by
      rw [endRun]
      intro hprime
      apply hstop
      rw [Function.iterate_succ_apply']
      simp [g, gpf, hprime.primeFactors]
    have eq : gpf (A^[k+1] p) = g^[k+1] p := by
      rw [endRun, Function.iterate_succ_apply']
      rfl
    have remaining := h₂ L p k h3 pp big cap (by omega) hk (prime_run prime k run).2
      first composite
    change (∀ t : ℕ, t < L-(k+1) → p < g^[t] (gpf (A^[k+1] p))) →
      g^[L-(k+1)] (gpf (A^[k+1] p)) ≠ p at remaining
    rw [eq] at remaining
    exact remaining tail close


theorem main : H1 → H2 → OMA.R_oeis_a392329_R2.H2 := by
  intro h₁ h₂ n hn i j hij hret
  let x := g^[i] n
  let L := j-i
  have hL : 0 < L := Nat.sub_pos_of_lt hij
  have cycle : Function.IsPeriodicPt g L x := by
    change g^[j-i] (g^[i] n) = g^[i] n
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, hret]
  have pos (t : ℕ) : 0 < g^[t] n := by
    induction t with
    | zero => exact hn
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (gpf_spec (6 * g^[t] n + 1) (by omega)).1.pos
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image (Finset.range L)
    (fun s => g^[s] x) ⟨0, Finset.mem_range.mpr hL⟩
  have hal := Finset.mem_range.mp ha
  have minOrbit (t : ℕ) : g^[a] x ≤ g^[t] (g^[a] x) := by
    rw [← Function.iterate_add_apply g t a x, ← cycle.iterate_mod_apply (t+a)]
    exact least _ (Finset.mem_range.mpr (Nat.mod_lt _ hL))
  refine ⟨a+i, by omega, by unfold L at hal; omega, pos _, ?_⟩
  rw [Function.iterate_add_apply]
  by_contra! hbig
  exact exclude_minimum h₁ h₂ hbig minOrbit ⟨L, hL, cycle.apply_iterate a⟩

end OMA.R_oeis_a392329_R2_H2_R1
