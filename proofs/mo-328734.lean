import OMAStatements.S_mo_328734
import Mathlib

/-!
Disproof of the statement of MathOverflow 328734 (first question).

Counterexample: the plane `ℝ × ℝ` with coordinates `(x, y)`, the constant vector field `(1, 0)`
(so that the operator is the derivative in `x`), and `S (x, y) = psi y * x ^ (floor y).toNat`,
where `psi y = Real.smoothTransition (- cos (2 π y))` is smooth, vanishes wherever
`cos (2 π y) ≥ 0` (in particular near every integer) and equals `1` at every half-integer.

Near every point `p`, `S` agrees with the model function `psi y * x ^ m`, `m = (floor p.2).toNat`
(`S_local`): near a line `y = integer` both vanish, elsewhere the floor is locally constant.
Hence `S` is smooth and its iterated `x`-derivatives at `p` are those of the model
(`S_iter`): `D^n S p = psi p.2 * m (m-1) ... (m-n+1) * p.1 ^ (m - n)`. This is `0` for
`n = m + 1` (`S_hyp`), and at `p = (1, k + 1/2)` with `n = k` it is `k! ≠ 0` (`S_not`).
-/

namespace OMA.P_mo_328734

open OMA.S_mo_328734 Filter Topology

/-- The constant vector field `(1, 0)` on the plane: `lieD V` is the derivative in the first
coordinate. -/
def V : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)

/-- A smooth function of `y` that vanishes wherever `cos (2 π y) ≥ 0` (so near every integer) and
equals `1` at the half-integers. -/
noncomputable def psi (y : ℝ) : ℝ := Real.smoothTransition (-Real.cos (2 * Real.pi * y))

/-- The model function `psi(y) * c * x^j`. -/
noncomputable def g (c : ℝ) (j : ℕ) : ℝ × ℝ → ℝ := fun p => psi p.2 * c * p.1 ^ j

/-- The counterexample `psi(y) * x^(floor y)`. -/
noncomputable def S : ℝ × ℝ → ℝ := fun p => psi p.2 * p.1 ^ (⌊p.2⌋.toNat)

lemma psi_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psi := by
  unfold psi
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma g_contDiff (c : ℝ) (j : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g c j) := by
  unfold g
  exact ((psi_contDiff.comp contDiff_snd).mul contDiff_const).mul (contDiff_fst.pow j)

/-- The `x`-derivative of `psi(y) * c * x^j` is `psi(y) * (c * j) * x^(j-1)`. -/
lemma lieD_g (c : ℝ) (j : ℕ) : lieD V (g c j) = g (c * j) (j - 1) := by
  funext p
  have hψ : HasDerivAt psi (deriv psi p.2) p.2 :=
    (psi_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => psi q.2)
      (deriv psi p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hψ.comp_hasFDerivAt p hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ j)
      (((j : ℝ) * p.1 ^ (j - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_pow j p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h3 := (h1.mul_const c).mul h2
  have h4 : fderiv ℝ (g c j) p = _ := h3.fderiv
  simp only [lieD, h4, V, g]
  simp
  ring

/-- The `n`-th `x`-derivative of `psi(y) * c * x^j` is
`psi(y) * (c * j (j-1) ... (j-n+1)) * x^(j-n)`. -/
lemma lieD_iter_g (n : ℕ) : ∀ (c : ℝ) (j : ℕ),
    (lieD V)^[n] (g c j) = g (c * (j.descFactorial n : ℝ)) (j - n) := by
  induction n with
  | zero => intro c j; simp
  | succ n ih =>
    intro c j
    rw [Function.iterate_succ_apply, lieD_g, ih]
    congr 1
    · cases j with
      | zero => simp
      | succ j =>
        rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
        push_cast
        ring
    · omega

/-- `lieD V` is a local operator. -/
lemma lieD_congr {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hfh : f =ᶠ[𝓝 p] h) :
    lieD V f =ᶠ[𝓝 p] lieD V h := by
  filter_upwards [hfh.eventuallyEq_nhds] with q hq
  simp only [lieD, hq.fderiv_eq]

lemma iter_congr (n : ℕ) {f h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hfh : f =ᶠ[𝓝 p] h) :
    (lieD V)^[n] f =ᶠ[𝓝 p] (lieD V)^[n] h := by
  induction n with
  | zero => simpa using hfh
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact lieD_congr ih

/-- Near every point `p` the function `S` is the model function with exponent
`(floor p.2).toNat`. -/
lemma S_local (p : ℝ × ℝ) : S =ᶠ[𝓝 p] g 1 ⌊p.2⌋.toNat := by
  by_cases hp : (⌊p.2⌋ : ℝ) = p.2
  · have hcos : 0 < Real.cos (2 * Real.pi * p.2) := by
      rw [← hp, mul_comm, Real.cos_int_mul_two_pi]
      exact one_pos
    have hc : Continuous fun q : ℝ × ℝ => Real.cos (2 * Real.pi * q.2) := by fun_prop
    have hev : ∀ᶠ q in 𝓝 p, 0 < Real.cos (2 * Real.pi * q.2) :=
      hc.continuousAt.eventually (lt_mem_nhds hcos)
    filter_upwards [hev] with q hq
    have h0 : psi q.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [S, g, h0]
  · have hlt : (⌊p.2⌋ : ℝ) < p.2 := lt_of_le_of_ne (Int.floor_le _) hp
    have hlt2 : p.2 < ⌊p.2⌋ + 1 := Int.lt_floor_add_one _
    have hev : ∀ᶠ q in 𝓝 p, q.2 ∈ Set.Ioo (⌊p.2⌋ : ℝ) (⌊p.2⌋ + 1) :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds hlt hlt2)
    filter_upwards [hev] with q hq
    have hfl : ⌊q.2⌋ = ⌊p.2⌋ := Int.floor_eq_iff.mpr ⟨hq.1.le, hq.2⟩
    simp [S, g, hfl]

lemma S_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (g_contDiff 1 _).contDiffAt.congr_of_eventuallyEq (S_local p)

/-- The value of the `n`-th `x`-derivative of `S` at any point. -/
lemma S_iter (n : ℕ) (p : ℝ × ℝ) :
    (lieD V)^[n] S p
      = psi p.2 * ((⌊p.2⌋.toNat.descFactorial n : ℕ) : ℝ) * p.1 ^ (⌊p.2⌋.toNat - n) := by
  rw [(iter_congr n (S_local p)).eq_of_nhds, lieD_iter_g]
  simp [g]

/-- The hypothesis of the claim holds for `S`: at `p` the iterate number `(floor p.2).toNat + 1`
vanishes. -/
lemma S_hyp (p : ℝ × ℝ) : ∃ n : ℕ, (lieD V)^[n] S p = 0 := by
  refine ⟨⌊p.2⌋.toNat + 1, ?_⟩
  rw [S_iter, Nat.descFactorial_of_lt (Nat.lt_succ_self _)]
  simp

lemma psi_half (k : ℕ) : psi ((k : ℝ) + 1 / 2) = 1 := by
  unfold psi
  have h : 2 * Real.pi * ((k : ℝ) + 1 / 2) = (k : ℝ) * (2 * Real.pi) + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  simp

/-- The conclusion fails: the `k`-th iterate is `k!` at the point `(1, k + 1/2)`. -/
lemma S_not (k : ℕ) : (lieD V)^[k] S (1, (k : ℝ) + 1 / 2) ≠ 0 := by
  have hfl : ⌊(k : ℝ) + 1 / 2⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [S_iter]
  simp only [hfl, psi_half, Int.toNat_natCast, Nat.descFactorial_self, one_pow, mul_one, one_mul]
  exact_mod_cast (Nat.factorial_pos k).ne'

end OMA.P_mo_328734

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328734.main) := by
  intro h
  obtain ⟨k, hk⟩ := h (ℝ × ℝ) OMA.P_mo_328734.V OMA.P_mo_328734.S contDiff_const
    OMA.P_mo_328734.S_contDiff OMA.P_mo_328734.S_hyp
  exact OMA.P_mo_328734.S_not k (hk (1, (k : ℝ) + 1 / 2))
