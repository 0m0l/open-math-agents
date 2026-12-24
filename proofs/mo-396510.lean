import OMAStatements.S_mo_396510
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic

open Filter
open scoped Topology ContDiff

namespace OMA.Bol

private theorem affineDeriv (c d x : ℝ) :
    HasDerivAt (fun y : ℝ => c * y + d) c x := by
  simpa using (((hasDerivAt_id x).const_mul c).add_const d)

private theorem localIterSmooth {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ ⊤ g x) (n : ℕ) :
    ContDiffAt ℝ ⊤ (iteratedDeriv n g) x := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private theorem iterCongr {g h : ℝ → ℝ} {x : ℝ}
    (he : g =ᶠ[𝓝 x] h) (n : ℕ) :
    iteratedDeriv n g =ᶠ[𝓝 x] iteratedDeriv n h := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using he
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (eventually_eventually_nhds.mpr ih).mono fun y hy => (show iteratedDeriv n g =ᶠ[𝓝 y] iteratedDeriv n h from hy).deriv_eq

private theorem affineMul (c d : ℝ) {g : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hg : ∀ x ∈ s, ContDiffAt ℝ ⊤ g x) (n : ℕ) :
    ∀ x ∈ s, iteratedDeriv (n + 1) (fun y => (c * y + d) * g y) x =
      (c * x + d) * iteratedDeriv (n + 1) g x +
        ((n : ℝ) + 1) * c * iteratedDeriv n g x := by
  have hd (m : ℕ) (x : ℝ) (hx : x ∈ s) :
      HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g x) x := by
    rw [iteratedDeriv_succ]
    exact ((localIterSmooth (hg x hx) m).differentiableAt (by simp)).hasDerivAt
  induction n with
  | zero =>
    intro x hx
    have hh := ((affineDeriv c d x).mul (hd 0 x hx)).deriv
    simp only [iteratedDeriv_zero] at hh
    simpa [Pi.mul_def, iteratedDeriv_succ, iteratedDeriv_zero, add_comm] using hh
  | succ n ih =>
    intro x hx
    have he : iteratedDeriv (n + 1) (fun y => (c * y + d) * g y) =ᶠ[𝓝 x]
        fun y => (c * y + d) * iteratedDeriv (n + 1) g y +
          ((n : ℝ) + 1) * c * iteratedDeriv n g y :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy => ih y hy
    have hh := (((affineDeriv c d x).mul (hd (n + 1) x hx)).add
      ((hd n x hx).const_mul (((n : ℝ) + 1) * c))).congr_of_eventuallyEq he
    rw [iteratedDeriv_succ, hh.deriv, Nat.cast_succ]
    ring

private theorem localPow {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ ⊤ g x) (hx : g x ≠ 0) (k : ℤ) :
    ContDiffAt ℝ ⊤ (fun y => g y ^ k) x := by
  cases k with
  | ofNat m => simpa using hg.pow m
  | negSucc m =>
    simpa only [zpow_negSucc, Function.comp_def] using
      (contDiffAt_inv ℝ (pow_ne_zero (m + 1) hx)).comp x (hg.pow (m + 1))

end OMA.Bol

open OMA.Bol in
theorem OMA.solution : type_of% @OMA.S_mo_396510.main := by
  intro a b c d hdet f hf n
  let j (y : ℝ) := c * y + d
  let t (y : ℝ) := (a * y + b) / j y
  let s : Set ℝ := {y | j y ≠ 0}
  change ∀ x ∈ s, iteratedDeriv n (fun y => j y ^ ((n : ℤ) - 1) * f (t y)) x =
    j x ^ (-(n : ℤ) - 1) * iteratedDeriv n f (t x)
  have hc : ContDiff ℝ ⊤ j := by dsimp [j]; fun_prop
  have ha : ContDiff ℝ ⊤ (fun y : ℝ => a * y + b) := by fun_prop
  have hs : IsOpen s := isOpen_ne_fun hc.continuous continuous_const
  have ht (x : ℝ) (hx : x ∈ s) : HasDerivAt t (j x ^ (-2 : ℤ)) x := by
    have hd := (affineDeriv a b x).div (affineDeriv c d x) hx
    have hnum : a * (c * x + d) - (a * x + b) * c = 1 := by
      linear_combination hdet
    rw [hnum] at hd
    simpa [t, j, Pi.div_def, zpow_neg, one_div] using hd
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    let g (y : ℝ) := j y ^ ((n : ℤ) - 1) * f (t y)
    let p : ℤ := -(n : ℤ) - 1
    have hne : j x ≠ 0 := hx
    have he : (fun y => j y ^ (((n + 1 : ℕ) : ℤ) - 1) * f (t y)) =ᶠ[𝓝 x]
        fun y => j y * g y := by
      filter_upwards [hs.mem_nhds hx] with y hy
      have hy' : j y ≠ 0 := hy
      have hcast : ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 := by omega
      simp only [g, hcast, zpow_add_one₀ hy']
      ring
    have hg (y : ℝ) (hy : y ∈ s) : ContDiffAt ℝ ⊤ g y :=
      (localPow hc.contDiffAt hy _).mul
        (hf.contDiffAt.comp y (ha.contDiffAt.div hc.contDiffAt hy))
    have hi : iteratedDeriv n g =ᶠ[𝓝 x]
        fun y => j y ^ p * iteratedDeriv n f (t y) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy => ih y hy
    have hdf : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (t x)) (t x) := by
      rw [iteratedDeriv_succ]
      exact ((localIterSmooth hf.contDiffAt n).differentiableAt (by simp)).hasDerivAt
    have hpw := (hasDerivAt_zpow p (j x) (Or.inl hne)).comp x (affineDeriv c d x)
    have hprod := (hpw.mul (hdf.comp x (ht x hx))).congr_of_eventuallyEq hi
    have hstep := (iterCongr he (n + 1)).eq_of_nhds
    rw [hstep, affineMul c d hs hg n x hx, iteratedDeriv_succ (f := g), hprod.deriv,
      hi.eq_of_nhds]
    have h₁ : j x * j x ^ (p - 1) = j x ^ p := by
      rw [mul_comm, ← zpow_add_one₀ hne, sub_add_cancel]
    have h₂ : j x * (j x ^ p * j x ^ (-2 : ℤ)) = j x ^ (p - 1) := by
      rw [mul_comm, ← zpow_add₀ hne, ← zpow_add_one₀ hne]
      congr 1
      omega
    have hp : (p : ℝ) = -(n : ℝ) - 1 := by dsimp [p]; push_cast; ring
    have hcast : -((n + 1 : ℕ) : ℤ) - 1 = p - 1 := by dsimp [p]; omega
    rw [hcast]
    change j x * (((p : ℝ) * j x ^ (p - 1) * c) * iteratedDeriv n f (t x) +
        j x ^ p * (iteratedDeriv (n + 1) f (t x) * j x ^ (-2 : ℤ))) +
        ((n : ℝ) + 1) * c * (j x ^ p * iteratedDeriv n f (t x)) = _
    calc
      _ = (j x * j x ^ (p - 1)) * (p : ℝ) * c * iteratedDeriv n f (t x) +
          (j x * (j x ^ p * j x ^ (-2 : ℤ))) * iteratedDeriv (n + 1) f (t x) +
          ((n : ℝ) + 1) * c * (j x ^ p * iteratedDeriv n f (t x)) := by ring
      _ = _ := by rw [h₁, h₂, hp]; ring
