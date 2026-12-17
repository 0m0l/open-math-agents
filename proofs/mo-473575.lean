import OMAStatements.S_mo_473575

/-
Crux. Write E = Fin 2 → ℂ, H(z) = z₀⁴ + z₁⁵ + z₀*z₁⁴,
F(z) = star (H(z)), and Dⱼ = wirtinger true j for j : Fin 2.
For every a b c : E → ℂ with ContDiffAt ℝ ∞ a 0, ContDiffAt ℝ ∞ b 0,
and ContDiffAt ℝ ∞ c 0, the following eventual equality is impossible:
  ∀ᶠ z in 𝓝 (0 : E),
    10 * F(z) = H(z) * c(z) +
      D₀ (fun y => F(y) * a(y)) z + D₁ (fun y => F(y) * b(y)) z.

The five-jet functional below verifies the obstruction for Reiffen's polynomial
from Taroyan, De Rham Theory in Derived Differential Geometry, Appendix B.
-/

open OMA.S_mo_473575 Filter
open scoped Topology ContDiff

noncomputable section
namespace Reiffen

private abbrev E := Coordinates 2
private abbrev CFun := E → ℂ
private abbrev SG (f : CFun) := ContDiffAt ℝ ∞ f (0 : E)
private abbrev G := Germ (𝓝 (0 : E)) ℂ

-- Smooth germs carry the pointwise ring operations.
private def smoothFunctions : Subring CFun where
  carrier := {f | SG f}
  zero_mem' := by change SG 0; exact contDiffAt_const
  one_mem' := by change SG 1; exact contDiffAt_const
  add_mem' {f g} hf hg := (show SG f from hf).add (show SG g from hg)
  mul_mem' {f g} hf hg := (show SG f from hf).mul (show SG g from hg)
  neg_mem' {f} hf := (show SG f from hf).neg

private def smoothGerms : Subring G :=
  smoothFunctions.map (Germ.coeRingHom _)

private abbrev R := smoothGerms

private def germ (f : CFun) (hf : SG f) : R :=
  ⟨(f : G), ⟨f, hf, rfl⟩⟩

private theorem germ_eq {f g : CFun} {hf : SG f} {hg : SG g}
    (h : f =ᶠ[𝓝 (0 : E)] g) : germ f hf = germ g hg :=
  Subtype.ext (Germ.coe_eq.mpr h)

private theorem germ_repr (r : R) : ∃ (f : CFun) (hf : SG f), r = germ f hf := by
  obtain ⟨f, hf, he⟩ := r.property
  exact ⟨f, hf, Subtype.ext he.symm⟩

private theorem germ_add (f g : CFun) (hf : SG f) (hg : SG g) :
    germ (f + g) (hf.add hg) = germ f hf + germ g hg := rfl

private theorem germ_mul (f g : CFun) (hf : SG f) (hg : SG g) :
    germ (f * g) (hf.mul hg) = germ f hf * germ g hg := rfl

private def evalG (g : G) : ℂ :=
  g.liftOn (fun f => f 0) (fun _ _ h => h.eq_of_nhds)

private def ev : R →+* ℂ where
  toFun g := evalG g.val
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    obtain ⟨f, hf, rfl⟩ := germ_repr a
    obtain ⟨g, hg, rfl⟩ := germ_repr b
    rfl
  map_mul' a b := by
    obtain ⟨f, hf, rfl⟩ := germ_repr a
    obtain ⟨g, hg, rfl⟩ := germ_repr b
    rfl

private abbrev w (j : Fin 2) (f : CFun) := wirtinger true j f

private def basis (j : Fin 2) : E := Pi.single j 1

private def probe (j : Fin 2) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (basis j) +
    Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • basis j))

private theorem probe_apply (j : Fin 2) (L : E →L[ℝ] ℂ) :
    probe j L = (L (basis j) + Complex.I * L (Complex.I • basis j)) / 2 := by
  simp [probe, div_eq_mul_inv, mul_comm, mul_add]

private theorem w_eq (j : Fin 2) (f : CFun) :
    w j f = fun y => probe j (fderiv ℝ f y) := by
  funext y
  rw [probe_apply]
  rfl

private theorem smoothW (j : Fin 2) {f : CFun} (hf : SG f) : SG (w j f) := by
  rw [w_eq]
  exact (hf.fderiv_right (m := ∞) (by simp)).continuousLinearMap_comp (probe j)

private theorem w_congr (j : Fin 2) {f g : CFun}
    (h : f =ᶠ[𝓝 (0 : E)] g) : w j f =ᶠ[𝓝 (0 : E)] w j g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  simp only [w_eq, hx]

private def rawD (j : Fin 2) : G → G :=
  Germ.map' (w j) (fun _ _ h => w_congr j h)

private def D (j : Fin 2) (g : R) : R :=
  ⟨rawD j g.val, by
    obtain ⟨f, hf, rfl⟩ := germ_repr g
    exact ⟨w j f, smoothW j hf, rfl⟩⟩

private theorem D_germ (j : Fin 2) (f : CFun) (hf : SG f) :
    D j (germ f hf) = germ (w j f) (smoothW j hf) := rfl

private theorem diff_eventually {f : CFun} (hf : SG f) :
    ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℝ f y := by
  have h : ContDiffAt ℝ 1 f (0 : E) := hf.of_le (by simp)
  filter_upwards [h.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

private theorem D_add (j : Fin 2) (r s : R) : D j (r + s) = D j r + D j s := by
  obtain ⟨f, hf, rfl⟩ := germ_repr r
  obtain ⟨g, hg, rfl⟩ := germ_repr s
  rw [← germ_add, D_germ, D_germ, D_germ, ← germ_add]
  apply germ_eq
  filter_upwards [diff_eventually hf, diff_eventually hg] with y hfy hgy
  simp only [w_eq, Pi.add_apply, fderiv_add hfy hgy, map_add]

private theorem D_mul (j : Fin 2) (r s : R) :
    D j (r * s) = D j r * s + r * D j s := by
  obtain ⟨f, hf, rfl⟩ := germ_repr r
  obtain ⟨g, hg, rfl⟩ := germ_repr s
  rw [← germ_mul, D_germ, D_germ, D_germ, ← germ_mul, ← germ_mul, ← germ_add]
  apply germ_eq
  filter_upwards [diff_eventually hf, diff_eventually hg] with y hfy hgy
  have hd : fderiv ℝ (f * g) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    (hfy.hasFDerivAt.mul hgy.hasFDerivAt).fderiv
  simp only [w_eq, hd, probe_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply]
  ring

private def delta (j : Fin 2) : Derivation ℤ R R :=
  Derivation.mk' ({ toFun := D j, map_zero' := by
                      have h := D_add j 0 0
                      simpa using h.symm,
                    map_add' := D_add j } : R →+ R).toIntLinearMap (by
    intro a b
    simpa [smul_eq_mul, mul_comm, add_comm] using D_mul j a b)

private theorem w_comm (i j : Fin 2) {f : CFun} (hf : SG f) :
    w i (w j f) =ᶠ[𝓝 (0 : E)] w j (w i f) := by
  have h : ContDiffAt ℝ 2 f (0 : E) :=
    hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  filter_upwards [h.eventually (by decide)] with y hy
  have hyy := hy.fderiv_right (m := 1) (by decide)
  have hd (k : Fin 2) : fderiv ℝ (w k f) y =
      (probe k).comp (fderiv ℝ (fderiv ℝ f) y) := by
    rw [w_eq]
    exact ((probe k).hasFDerivAt.comp y
      (hyy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hs := hy.isSymmSndFDerivAt (by simp [minSmoothness])
  simp only [w_eq i (w j f), w_eq j (w i f), hd, probe_apply, ContinuousLinearMap.comp_apply]
  rw [hs (basis i) (basis j), hs (basis i) (Complex.I • basis j),
    hs (Complex.I • basis i) (basis j), hs (Complex.I • basis i) (Complex.I • basis j)]
  ring

private theorem delta_comm (i j : Fin 2) :
    Function.Commute (delta i) (delta j) := by
  intro r
  obtain ⟨f, hf, rfl⟩ := germ_repr r
  exact germ_eq (hf := smoothW i (smoothW j hf)) (hg := smoothW j (smoothW i hf))
    (w_comm i j hf)

private abbrev z (j : Fin 2) : CFun := fun y => y j
private abbrev zc (j : Fin 2) : CFun := fun y => star (y j)

private theorem smoothZ (j : Fin 2) : ContDiff ℝ ∞ (z j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).contDiff

private theorem smoothZc (j : Fin 2) : ContDiff ℝ ∞ (zc j) :=
  (Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j)).contDiff

private theorem w_z (i j : Fin 2) : w i (z j) = 0 := by
  have hd (y : E) : fderiv ℝ (z j) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).hasFDerivAt.fderiv
  funext y
  simp only [w_eq, probe_apply, hd]
  simp only [basis, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases h : j = i <;> simp [Pi.single_apply, h, Complex.I_mul_I]

private theorem w_zc (i j : Fin 2) : w i (zc j) = fun _ => if i = j then 1 else 0 := by
  have hd (y : E) : fderiv ℝ (zc j) y =
      Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j)).hasFDerivAt.fderiv
  funext y
  simp only [w_eq, probe_apply, hd]
  simp only [basis, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, Complex.conjCLE_apply]
  by_cases h : i = j
  · subst j
    simp [Pi.single_apply, Complex.I_mul_I]
  · simp [Pi.single_apply, h, Ne.symm h]

private def Z (j : Fin 2) : R := germ (z j) (smoothZ j).contDiffAt
private def Zc (j : Fin 2) : R := germ (zc j) (smoothZc j).contDiffAt

private theorem delta_Z (i j : Fin 2) : delta i (Z j) = 0 := by
  exact germ_eq (hf := smoothW i (smoothZ j).contDiffAt) (hg := contDiffAt_const)
    (Filter.EventuallyEq.of_eq (w_z i j))

private theorem delta_Zc_same (i : Fin 2) : delta i (Zc i) = 1 := by
  exact germ_eq (hf := smoothW i (smoothZc i).contDiffAt) (hg := contDiffAt_const)
    (Filter.EventuallyEq.of_eq (by simpa using w_zc i i))

private theorem delta_Zc_ne {i j : Fin 2} (h : i ≠ j) : delta i (Zc j) = 0 := by
  exact germ_eq (hf := smoothW i (smoothZc j).contDiffAt) (hg := contDiffAt_const)
    (Filter.EventuallyEq.of_eq (by simpa [h] using w_zc i j))

private theorem ev_Z (j : Fin 2) : ev (Z j) = 0 := rfl

private theorem ev_Zc (j : Fin 2) : ev (Zc j) = 0 := by
  change star (0 : ℂ) = 0
  exact star_zero ℂ

private abbrev i₀ : Fin 2 := 0
private abbrev i₁ : Fin 2 := 1

private def U : R := Zc i₀
private def V : R := Zc i₁

private theorem dU0 : delta i₀ U = 1 := delta_Zc_same _
private theorem dU1 : delta i₁ U = 0 := delta_Zc_ne (by decide)
private theorem dV0 : delta i₀ V = 0 := delta_Zc_ne (by decide)
private theorem dV1 : delta i₁ V = 1 := delta_Zc_same _

private def holFun : CFun := z i₀ ^ 4 + z i₁ ^ 5 + z i₀ * z i₁ ^ 4
private def antiFun : CFun := zc i₀ ^ 4 + zc i₁ ^ 5 + zc i₀ * zc i₁ ^ 4

private theorem starHol : (fun y => star (holFun y)) = antiFun := by
  funext y
  simp [holFun, antiFun, star_add, star_mul, star_pow, mul_comm]
  rfl

private theorem analyticHol (y : E) : AnalyticAt ℂ holFun y := by
  have h (j : Fin 2) : AnalyticAt ℂ (z j) y :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt y
  exact (((h i₀).pow 4).add ((h i₁).pow 5)).add ((h i₀).mul ((h i₁).pow 4))

private def H : R := Z i₀ ^ 4 + Z i₁ ^ 5 + Z i₀ * Z i₁ ^ 4
private def F : R := U ^ 4 + V ^ 5 + U * V ^ 4

private theorem dH (j : Fin 2) : delta j H = 0 := by
  simp [H, Derivation.leibniz, Derivation.leibniz_pow, delta_Z]

private theorem ev_H : ev H = 0 := by
  simp [H, ev_Z]

-- Iteration preserves the Leibniz identities needed for the coordinate jets.
private def iterD (j : Fin 2) : ℕ → R →+ R
  | 0 => AddMonoidHom.id R
  | n + 1 => (iterD j n).comp (delta j).toLinearMap.toAddMonoidHom

private theorem iterD_zero (j : Fin 2) (r : R) : iterD j 0 r = r := rfl

private theorem iterD_succ (j : Fin 2) (n : ℕ) (r : R) :
    iterD j (n + 1) r = iterD j n (delta j r) := rfl

private theorem iterD_comm (j k : Fin 2) (n : ℕ) (r : R) :
    iterD j n (delta k r) = delta k (iterD j n r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [iterD_succ, delta_comm j k r]
    exact ih (delta j r)

private theorem iterD_mul_const (j : Fin 2) (c : R) (hc : delta j c = 0)
    (n : ℕ) (r : R) : iterD j n (c * r) = c * iterD j n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [iterD_succ, Derivation.leibniz, smul_eq_mul, hc, mul_zero, add_zero, ih]

private theorem iterD_mul_unit (j : Fin 2) (c : R) (hc : delta j c = 1)
    (n : ℕ) (r : R) :
    iterD j (n + 1) (c * r) = c * iterD j (n + 1) r + (n + 1) • iterD j n r := by
  induction n generalizing r with
  | zero => simp [iterD_succ, iterD_zero, Derivation.leibniz, smul_eq_mul, hc]
  | succ n ih =>
    calc
      iterD j (n + 1 + 1) (c * r) =
          iterD j (n + 1) (c * delta j r + r) := by
        simp only [iterD_succ, Derivation.leibniz, smul_eq_mul, hc, mul_one]
      _ = c * iterD j (n + 1 + 1) r + (n + 1 + 1) • iterD j (n + 1) r := by
        rw [map_add, ih]
        simp only [iterD_succ, add_nsmul, one_nsmul]
        abel

private def jet (i j : ℕ) : R →+ ℂ :=
  ev.toAddMonoidHom.comp ((iterD i₀ i).comp (iterD i₁ j))

private theorem jet_def (i j : ℕ) (r : R) :
    jet i j r = ev (iterD i₀ i (iterD i₁ j r)) := rfl

private theorem jet_d0 (i j : ℕ) (r : R) :
    jet i j (delta i₀ r) = jet (i + 1) j r := by
  rw [jet_def, jet_def, iterD_comm, iterD_succ]

private theorem jet_d1 (i j : ℕ) (r : R) :
    jet i j (delta i₁ r) = jet i (j + 1) r := rfl

private theorem jet_H (i j : ℕ) (r : R) : jet i j (H * r) = 0 := by
  rw [jet_def, iterD_mul_const _ _ (dH _), iterD_mul_const _ _ (dH _),
    map_mul, ev_H, zero_mul]

private theorem jet_U (i j : ℕ) (r : R) :
    jet i j (U * r) = (i : ℂ) * jet (i - 1) j r := by
  rw [jet_def, iterD_mul_const _ _ dU1]
  cases i with
  | zero => simp [iterD_zero, ev_Zc, U]
  | succ i =>
    rw [iterD_mul_unit _ _ dU0, map_add, map_mul]
    simp [U, ev_Zc, nsmul_eq_mul, jet_def]

private theorem jet_V (i j : ℕ) (r : R) :
    jet i j (V * r) = (j : ℂ) * jet i (j - 1) r := by
  rw [jet_def]
  cases j with
  | zero =>
    rw [iterD_zero, iterD_mul_const _ _ dV0, map_mul, show ev V = 0 from ev_Zc _, zero_mul]
    simp
  | succ j =>
    rw [iterD_mul_unit _ _ dV1, map_add, map_add, map_nsmul, map_nsmul,
      iterD_mul_const _ _ dV0, map_mul, show ev V = 0 from ev_Zc _, zero_mul, zero_add]
    simp [nsmul_eq_mul, jet_def]

private def fall (i : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (i : ℂ) * fall (i - 1) k

private theorem jet_U_pow (i j k : ℕ) (r : R) :
    jet i j (U ^ k * r) = fall i k * jet (i - k) j r := by
  induction k generalizing i with
  | zero => simp [fall]
  | succ k ih =>
    rw [pow_succ', mul_assoc, jet_U, ih, fall]
    rw [show i - 1 - k = i - (k + 1) by omega, mul_assoc]

private theorem jet_V_pow (i j k : ℕ) (r : R) :
    jet i j (V ^ k * r) = fall j k * jet i (j - k) r := by
  induction k generalizing j with
  | zero => simp [fall]
  | succ k ih =>
    rw [pow_succ', mul_assoc, jet_V, ih, fall]
    rw [show j - 1 - k = j - (k + 1) by omega, mul_assoc]

private theorem jet_F (i j : ℕ) (r : R) :
    jet i j (F * r) =
      fall i 4 * jet (i - 4) j r + fall j 5 * jet i (j - 5) r +
        (i : ℂ) * (fall j 4 * jet (i - 1) (j - 4) r) := by
  simp only [F, add_mul, map_add, mul_assoc, jet_U_pow, jet_V_pow, jet_U]

-- Each jet is unnormalized. The coefficients include the factorial weights.
private def certificate (r : R) : ℂ :=
  -230 * jet 3 1 r + 70 * jet 4 0 r + 46 * jet 0 5 r -
    290 * jet 1 4 r + 725 * jet 2 3 r

private theorem certificate_add (r s : R) :
    certificate (r + s) = certificate r + certificate s := by
  simp only [certificate, map_add]
  ring

private theorem certificate_H (r : R) : certificate (H * r) = 0 := by
  simp [certificate, jet_H]

private theorem certificate_d0 (r : R) : certificate (delta i₀ (F * r)) = 0 := by
  simp only [certificate, jet_d0, jet_F]
  norm_num [fall]
  <;> ring

private theorem certificate_d1 (r : R) : certificate (delta i₁ (F * r)) = 0 := by
  simp only [certificate, jet_d1, jet_F]
  norm_num [fall]
  <;> ring

private theorem jet_one (i j : ℕ) :
    jet i j 1 = if i = 0 ∧ j = 0 then 1 else 0 := by
  cases i <;> cases j <;> simp [jet_def, iterD_succ, iterD_zero]

private theorem certificate_F : certificate F = 240 := by
  conv_lhs => rw [← mul_one F]
  simp only [certificate, jet_F]
  norm_num [fall, jet_one]

private theorem certificate_nsmul (n : ℕ) (r : R) :
    certificate (n • r) = n • certificate r := by
  simp only [certificate, map_nsmul]
  simp only [nsmul_eq_mul]
  ring

private theorem no_divergence (a b c : R) :
    (10 : R) * F ≠ H * c + delta i₀ (F * a) + delta i₁ (F * b) := by
  intro he
  have h := congrArg certificate he
  have hten : (10 : R) * F = (10 : ℕ) • F := by simp [nsmul_eq_mul]
  rw [hten] at h
  rw [certificate_nsmul, certificate_F, certificate_add, certificate_add, certificate_H,
      certificate_d0, certificate_d1] at h
  norm_num at h

-- The sole coefficient of the ambient (0,1)-form has D₀ derivative 10 * F.
private def pFun : CFun :=
  2 * zc i₀ ^ 5 + 10 * zc i₀ * zc i₁ ^ 5 + 5 * zc i₀ ^ 2 * zc i₁ ^ 4

private theorem smoothP : ContDiff ℝ ∞ pFun := by
  have h₂ : ContDiff ℝ ∞ (2 : CFun) := contDiff_const
  have h₅ : ContDiff ℝ ∞ (5 : CFun) := contDiff_const
  have h₁₀ : ContDiff ℝ ∞ (10 : CFun) := contDiff_const
  exact ((h₂.mul ((smoothZc i₀).pow 5)).add
    ((h₁₀.mul (smoothZc i₀)).mul ((smoothZc i₁).pow 5))).add
    ((h₅.mul ((smoothZc i₀).pow 2)).mul ((smoothZc i₁).pow 4))

private def P : R := 2 * U ^ 5 + 10 * U * V ^ 5 + 5 * U ^ 2 * V ^ 4

private theorem dP : delta i₀ P = 10 * F := by
  have h₂ : delta i₀ (2 : R) = 0 := (delta i₀).map_natCast 2
  have h₅ : delta i₀ (5 : R) = 0 := (delta i₀).map_natCast 5
  have h₁₀ : delta i₀ (10 : R) = 0 := (delta i₀).map_natCast 10
  simp [P, F, Derivation.leibniz, Derivation.leibniz_pow, dU0, dV0, smul_eq_mul, h₂, h₅, h₁₀]
  <;> ring

private theorem dpFun :
    w i₀ pFun =ᶠ[𝓝 (0 : E)] fun y => 10 * antiFun y := by
  exact Germ.coe_eq.mp (congrArg (fun a : R => a.val) dP)

private def supported (t : Finset (Fin 2)) (g : CFun) : FormCoefficients 2 :=
  fun s r => if s = ∅ ∧ r = t then g else 0

private theorem smoothSupported (t : Finset (Fin 2)) {g : CFun} (hg : ContDiff ℝ ∞ g) :
    SmoothNear (0 : E) (supported t g) := by
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  intro s r
  by_cases h : s = ∅ ∧ r = t
  · simpa [supported, h] using hg.contDiffOn (s := Set.univ)
  · rw [supported, if_neg h]
    exact contDiffOn_const

private theorem smoothZero : SmoothNear (0 : E) (0 : FormCoefficients 2) := by
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => contDiffOn_const⟩

private theorem smoothCoeff {A : FormCoefficients 2} (h : SmoothNear (0 : E) A)
    (s t : Finset (Fin 2)) : SG (A s t) := by
  obtain ⟨U, hU, h0, hA⟩ := h
  exact (hA s t).contDiffAt (hU.mem_nhds h0)

private def alpha : FormCoefficients 2 := supported {i₁} pFun

private theorem alphaBidegree : HasBidegree 0 1 alpha := by
  intro s t h
  have h' : ¬ (s = ∅ ∧ t = {i₁}) := by
    rintro ⟨rfl, rfl⟩
    exact h (by simp)
  simp [alpha, supported, h']

private theorem w_zero (j : Fin 2) : w j 0 = 0 := by
  funext y
  simp [wirtinger]

private theorem insertion_single (j : Fin 2) : insertionSign {j} j = 1 := by
  have h : ({j} : Finset (Fin 2)).filter (fun i => i < j) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hlt⟩
    exact (lt_irrefl _) hlt
  simp [insertionSign, h]

private theorem dbar_single (A : FormCoefficients 2) (j : Fin 2) :
    dbar A ∅ {j} = w j (A ∅ ∅) := by
  funext y
  simp [dbar, insertion_single]

private theorem wedgeDbar_single (f : CFun) (A : FormCoefficients 2) (j : Fin 2) (y : E) :
    wedgeDbar f A ∅ {j} y = w j f y * A ∅ ∅ y := by
  simp [wedgeDbar, insertion_single]

private theorem i01_ne : i₀ ≠ i₁ := by decide
private theorem i10_ne : i₁ ≠ i₀ := i01_ne.symm
private theorem i01_lt : i₀ < i₁ := by decide
private theorem i10_nlt : ¬ i₁ < i₀ := by decide

private theorem alphaDbar :
    dbar alpha = supported {i₀, i₁} (w i₀ pFun) := by
  funext s t y
  by_cases hs : s = ∅
  · subst s
    have casesT : ∀ t : Finset (Fin 2),
        t = ∅ ∨ t = {i₀} ∨ t = {i₁} ∨ t = {i₀, i₁} := by decide
    rcases casesT t with h | h | h | h <;> subst t
    · have hne : (∅ : Finset (Fin 2)) ≠ {i₀, i₁} := by decide
      simp [dbar, supported, hne]
    · have hne : ({i₀} : Finset (Fin 2)) ≠ {i₀, i₁} := by decide
      simp [dbar_single, alpha, supported, w_zero, hne]
    · have hne : ({i₁} : Finset (Fin 2)) ≠ {i₀, i₁} := by decide
      simp [dbar_single, alpha, supported, w_zero, hne]
    · have h0 : ({i₀, i₁} : Finset (Fin 2)).erase i₀ = {i₁} := by decide
      have h1 : ({i₀, i₁} : Finset (Fin 2)).erase i₁ = {i₀} := by decide
      simp [dbar, Finset.sum_pair i01_ne, insertionSign, i01_lt, i10_nlt, i01_ne, i10_ne,
        alpha, supported, h0, h1, w_zero]
  · simp [dbar, alpha, supported, hs, w_zero]

private abbrev equations : Fin 1 → CFun := fun _ => holFun

private theorem starHol_apply (y : E) : star (holFun y) = antiFun y :=
  congrFun starHol y

private theorem closedAlpha : InDifferentialIdeal (0 : E) equations (dbar alpha) := by
  refine ⟨0, fun _ => supported {i₀, i₁} (10 : CFun), 0, 0, ?_, ?_⟩
  · intro j
    exact ⟨smoothZero, smoothSupported _ contDiff_const, smoothZero, smoothZero⟩
  · filter_upwards [dpFun] with y hy
    intro s t
    rw [alphaDbar]
    simp only [Fin.sum_univ_one, equations, Pi.zero_apply, mul_zero, zero_add,
      wedgeDel, wedgeDbar, Finset.sum_const_zero, starHol_apply, add_zero]
    by_cases h : s = ∅ ∧ t = {i₀, i₁}
    · simp [supported, h, hy, mul_comm]
    · simp [supported, h]

private theorem noPrimitive (β : FormCoefficients 2) (hβ : SmoothNear (0 : E) β) :
    ¬ InDifferentialIdeal (0 : E) equations (alpha - dbar β) := by
  rintro ⟨a, b, c, d, hs, he⟩
  let g := germ (β ∅ ∅) (smoothCoeff hβ ∅ ∅)
  let aa (j : Fin 2) := germ (a 0 ∅ {j}) (smoothCoeff (hs 0).1 ∅ {j})
  let bb (j : Fin 2) := germ (b 0 ∅ {j}) (smoothCoeff (hs 0).2.1 ∅ {j})
  let dd := germ (d 0 ∅ ∅) (smoothCoeff (hs 0).2.2.2 ∅ ∅)
  have hsα : SmoothNear (0 : E) alpha := smoothSupported _ smoothP
  have hor (j : Fin 2) :
      germ (alpha ∅ {j}) (smoothCoeff hsα ∅ {j}) - delta j g =
        H * aa j + F * bb j + delta j F * dd := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [he] with y hy
    change alpha ∅ {j} y - w j (β ∅ ∅) y =
      holFun y * a 0 ∅ {j} y + antiFun y * b 0 ∅ {j} y +
        w j antiFun y * d 0 ∅ ∅ y
    simpa only [Fin.sum_univ_one, equations, Pi.sub_apply, dbar_single, wedgeDel,
      Finset.sum_empty, add_zero, wedgeDbar_single, starHol_apply, starHol] using hy ∅ {j}
  have h0 : 0 - delta i₀ g = H * aa i₀ + F * bb i₀ + delta i₀ F * dd := by
    exact hor i₀
  have h1 : P - delta i₁ g = H * aa i₁ + F * bb i₁ + delta i₁ F * dd := by
    exact hor i₁
  -- Take the alternating derivative of the two coefficient equations.
  apply no_divergence (bb i₁ - delta i₁ dd) (delta i₀ dd - bb i₀)
    (delta i₀ (aa i₁) - delta i₁ (aa i₀))
  calc
    (10 : R) * F =
        delta i₀ (P - delta i₁ g) - delta i₁ (0 - delta i₀ g) := by
      rw [map_sub, map_sub, map_zero, dP, delta_comm i₀ i₁ g]
      ring
    _ = _ := by
      rw [h0, h1]
      simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, dH, mul_zero, add_zero,
        delta_comm i₀ i₁ F, delta_comm i₀ i₁ dd]
      ring

end Reiffen
open Reiffen in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473575.main) := by
  intro h
  obtain ⟨β, hsβ, _, hβ⟩ := h 2 1 0 equations
    (fun _ => ⟨analyticHol 0, by simp [holFun, z]⟩)
    0 1 (by decide) alpha (smoothSupported _ smoothP) alphaBidegree closedAlpha
  exact noPrimitive β hsβ hβ

