import OMAStatements.S_mo_410547
import Mathlib

/-!
Problem: https://lefttosolve.com/p/mo-410547
Upstream: https://mathoverflow.net/questions/410547
Credit: @agi2029

The answer is no. We construct a compact connected manifold `MM` of dimension 9 with a smooth transitive
action of a Lie group and with abelian fundamental group (so the commutator subgroup is trivial, in
particular finite) that has no Riemannian metric with a transitive isometry group.

**The example.** Identify `ℝ³` with the imaginary quaternions, and for `v ≠ 0` put
`ex(v, s) = cos 2πs + sin 2πs · v/‖v‖`. On `OS = {(x, y, v, w) ∈ ℝ × ℝ × ℝ³ × ℍ | v ≠ 0, w ≠ 0}` the group `ℤ⁴` acts by
`(m, n, j, k) · (x, y, v, w) = (x + m, y + n, 4ʲ v, 4ᵏ ex(v, m y) w)` (`sigP`), and `MM` is the quotient.
Up to two circle factors it is the nontrivial `S³`-bundle over `T² × S²` glued by `(y, v) ↦ ex(v, y)`.

* **Smooth homogeneity.** The maps `(x + s, y + r, k v k*, ex(k v k*, z + r x) k w l*)`, with `s, r, z ∈ ℝ` and
  nonzero quaternions `k, l`, form a Lie group of dimension 11 (Heisenberg group times two copies of the
  nonzero quaternions) which commutes with `ℤ⁴` and acts transitively (`actP`, `Lg_trans`).
* **Fundamental group.** `OS` is simply connected (`simply_OO`), so `π₁(MM)` is `ℤ⁴`.
* **Compact groups of isometries.** Suppose that `MM` is homogeneous for some metric. Averaging over the
  compact isometry group the change of the circle coordinate `x`, and using recurrence, we find an isometry
  `e` close to the identity and a power `eⁿ`, also close to the identity, such that the path
  `p, e p, …, eⁿ p` winds around the `x`-circle (`core_group`).
* **Contradiction.** Small maps of `MM` lift to `OS`, commuting with `ℤ⁴`, and nearby lifts are homotopic
  through such maps by an explicit interpolation (`kap`). Hence the identity of `OS` is homotopic, through
  maps commuting with `ℤ⁴`, to the action of some `(m, n, j, k)` with `m ≠ 0`. Restricting the homotopy to
  the points `(0, u, v, 1)` with `‖v‖ = 1` shows that `S¹ × S² → S³`, `(u, v) ↦ ex(v, m u)`, is homotopic
  to a constant (`no_equiv_homotopy`). This map has degree `± 2 m`, a contradiction, which we prove by
  integrating the pulled back volume form and the divergence theorem (`no_homotopy`).
-/

/-! ## Determinants and the closed three-form on punctured four-space -/

section

open Set Topology MeasureTheory
namespace MO410547

abbrev R4 := Fin 4 → ℝ

abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The determinant of four vectors of `ℝ⁴`, written out. -/
def D (a b c d : R4) : ℝ :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1))
  - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0))
  + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0))
  - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

def dt (a b : R4) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

theorem dt_pos {a : R4} (h : a ≠ 0) : 0 < dt a a := by
  by_contra hn
  apply h
  have h0 := mul_self_nonneg (a 0); have h1 := mul_self_nonneg (a 1)
  have h2 := mul_self_nonneg (a 2); have h3 := mul_self_nonneg (a 3)
  simp only [dt, not_lt] at hn
  have e0 : a 0 = 0 := mul_self_eq_zero.1 (by linarith)
  have e1 : a 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have e2 : a 2 = 0 := mul_self_eq_zero.1 (by linarith)
  have e3 : a 3 = 0 := mul_self_eq_zero.1 (by linarith)
  funext i
  fin_cases i
  exacts [e0, e1, e2, e3]

theorem D_hasDerivAt {a b c d : ℝ → R4} {a' b' c' d' : R4} {s : ℝ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (hc : HasDerivAt c c' s) (hd : HasDerivAt d d' s) :
    HasDerivAt (fun x => D (a x) (b x) (c x) (d x))
      (D a' (b s) (c s) (d s) + D (a s) b' (c s) (d s) + D (a s) (b s) c' (d s) + D (a s) (b s) (c s) d') s := by
  rw [hasDerivAt_pi] at ha hb hc hd
  have m2 : ∀ i j : Fin 4, HasDerivAt (fun x => c x i * d x j - c x j * d x i)
      ((c' i * d s j + c s i * d' j) - (c' j * d s i + c s j * d' i)) s := fun i j =>
    ((hc i).mul (hd j)).sub ((hc j).mul (hd i))
  have m3 : ∀ i j k : Fin 4, HasDerivAt (fun x => b x i * (c x j * d x k - c x k * d x j)
      - b x j * (c x i * d x k - c x k * d x i) + b x k * (c x i * d x j - c x j * d x i)) _ s := fun i j k =>
    (((hb i).mul (m2 j k)).sub ((hb j).mul (m2 i k))).add ((hb k).mul (m2 i j))
  have := ((((ha 0).mul (m3 1 2 3)).sub ((ha 1).mul (m3 0 2 3))).add ((ha 2).mul (m3 0 1 3))).sub
    ((ha 3).mul (m3 0 1 2))
  refine HasDerivAt.congr_deriv (f := fun x => D (a x) (b x) (c x) (d x)) this ?_
  simp only [D]
  ring

theorem dt_hasDerivAt {a : ℝ → R4} {a' : R4} {s : ℝ} (ha : HasDerivAt a a' s) :
    HasDerivAt (fun x => dt (a x) (a x)) (2 * dt (a s) a') s := by
  rw [hasDerivAt_pi] at ha
  have := ((((ha 0).mul (ha 0)).add ((ha 1).mul (ha 1))).add ((ha 2).mul (ha 2))).add ((ha 3).mul (ha 3))
  refine HasDerivAt.congr_deriv (f := fun x => dt (a x) (a x)) this ?_
  simp only [dt]; ring

theorem cramer (f a b c d : R4) :
    dt f a * D f b c d - dt f b * D f a c d + dt f c * D f a b d - dt f d * D f a b c = dt f f * D a b c d := by
  simp only [D, dt]; ring

theorem quot_hasDerivAt {f a b c : ℝ → R4} {f' a' b' c' : R4} {s : ℝ} (hf : HasDerivAt f f' s) (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) (h0 : f s ≠ 0) :
    HasDerivAt (fun x => D (f x) (a x) (b x) (c x) / dt (f x) (f x) ^ 2)
      ((D f' (a s) (b s) (c s) + D (f s) a' (b s) (c s) + D (f s) (a s) b' (c s) + D (f s) (a s) (b s) c')
        / dt (f s) (f s) ^ 2 - 4 * (dt (f s) f' * D (f s) (a s) (b s) (c s)) / dt (f s) (f s) ^ 3) s := by
  have hN := (dt_pos h0).ne'
  have := (D_hasDerivAt hf ha hb hc).div ((dt_hasDerivAt hf).pow 2) (pow_ne_zero 2 hN)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  generalize D f' (a s) (b s) (c s) + D (f s) a' (b s) (c s) + D (f s) (a s) b' (c s) + D (f s) (a s) (b s) c' = X
  field_simp
  push_cast
  ring

/-- Partial derivatives. -/
noncomputable def pd (f : R4 → R4) (i : Fin 4) (x : R4) : R4 := fderiv ℝ f x (Pi.single i 1)

theorem pd_contDiff {f : R4 → R4} (hf : ContDiff ℝ 3 f) (i : Fin 4) : ContDiff ℝ 2 (pd f i) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem line_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : R4 → F} {x : R4} (hg : DifferentiableAt ℝ g x)
    (i : Fin 4) : HasDerivAt (fun s : ℝ => g (x + s • Pi.single i 1)) (fderiv ℝ g x (Pi.single i 1)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : R4)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i 1 : R4)).const_add x
  have h2 : HasFDerivAt g (fderiv ℝ g x) (x + (0:ℝ) • Pi.single i 1) := by simpa using hg.hasFDerivAt
  exact h2.comp_hasDerivAt (0:ℝ) h1

theorem pd_symm {f : R4 → R4} (hf : ContDiff ℝ 3 f) (i j : Fin 4) (x : R4) :
    fderiv ℝ (pd f i) x (Pi.single j 1) = fderiv ℝ (pd f j) x (Pi.single i 1) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiable (by norm_num) x
  have h3 : ∀ i, fderiv ℝ (pd f i) x = (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i 1) := by
    intro i
    have := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1 : R4) x)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x = _
    rw [this]; ext v; simp
  rw [h3, h3]
  have hs : IsSymmSndFDerivAt ℝ f x := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; norm_num)
  exact hs _ _

/-- The four components of the pulled back closed form. -/
noncomputable def fl (f : R4 → R4) (i : Fin 4) (x : R4) : ℝ :=
  match i with
  | 0 => D (f x) (pd f 1 x) (pd f 2 x) (pd f 3 x) / dt (f x) (f x) ^ 2
  | 1 => -(D (f x) (pd f 0 x) (pd f 2 x) (pd f 3 x) / dt (f x) (f x) ^ 2)
  | 2 => D (f x) (pd f 0 x) (pd f 1 x) (pd f 3 x) / dt (f x) (f x) ^ 2
  | 3 => -(D (f x) (pd f 0 x) (pd f 1 x) (pd f 2 x) / dt (f x) (f x) ^ 2)

end MO410547

end

section

open Set Topology MeasureTheory
namespace MO410547

theorem D_contDiff {a b c d : R4 → R4} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c)
    (hd : ContDiff ℝ 2 d) : ContDiff ℝ 2 fun x => D (a x) (b x) (c x) (d x) := by
  rw [contDiff_pi] at ha hb hc hd
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; have d3 := hd 3
  unfold D
  fun_prop

theorem dt_contDiff {a : R4 → R4} (ha : ContDiff ℝ 2 a) : ContDiff ℝ 2 fun x => dt (a x) (a x) := by
  rw [contDiff_pi] at ha
  have a0 := ha 0; have a1 := ha 1; have a2 := ha 2; have a3 := ha 3
  unfold dt
  fun_prop

theorem fl_contDiffAt {f : R4 → R4} (hf : ContDiff ℝ 3 f) (i : Fin 4) {x : R4} (h0 : f x ≠ 0) :
    ContDiffAt ℝ 1 (fl f i) x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hN : dt (f x) (f x) ^ 2 ≠ 0 := pow_ne_zero 2 (dt_pos h0).ne'
  have key : ∀ i j k, ContDiffAt ℝ 1 (fun x => D (f x) (pd f i x) (pd f j x) (pd f k x) / dt (f x) (f x) ^ 2) x := by
    intro i j k
    refine ContDiffAt.div ?_ ?_ hN
    · exact ((D_contDiff hf2 (pd_contDiff hf i) (pd_contDiff hf j) (pd_contDiff hf k)).of_le (by norm_num)).contDiffAt
    · exact (((dt_contDiff hf2).pow 2).of_le (by norm_num)).contDiffAt
  fin_cases i
  · exact key 1 2 3
  · exact (key 0 2 3).neg
  · exact key 0 1 3
  · exact (key 0 1 2).neg

end MO410547

end

section

open Set Topology MeasureTheory
namespace MO410547

theorem fl_div {f : R4 → R4} (hf : ContDiff ℝ 3 f) {x : R4} (h0 : f x ≠ 0) :
    ∑ i, fderiv ℝ (fl f i) x (Pi.single i 1) = 0 := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hp : ∀ i, DifferentiableAt ℝ (pd f i) x := fun i => (pd_contDiff hf i).differentiable (by norm_num) x
  have e0 : ∀ i, f (x + (0:ℝ) • Pi.single i 1) = f x := fun i => by simp
  have ep : ∀ i j, pd f j (x + (0:ℝ) • Pi.single i 1) = pd f j x := fun i j => by simp
  have key : ∀ l i j k, HasDerivAt (fun s : ℝ => D (f (x + s • Pi.single l 1)) (pd f i (x + s • Pi.single l 1))
      (pd f j (x + s • Pi.single l 1)) (pd f k (x + s • Pi.single l 1)) /
        dt (f (x + s • Pi.single l 1)) (f (x + s • Pi.single l 1)) ^ 2)
      ((D (pd f l x) (pd f i x) (pd f j x) (pd f k x) + D (f x) (fderiv ℝ (pd f i) x (Pi.single l 1)) (pd f j x) (pd f k x)
        + D (f x) (pd f i x) (fderiv ℝ (pd f j) x (Pi.single l 1)) (pd f k x)
        + D (f x) (pd f i x) (pd f j x) (fderiv ℝ (pd f k) x (Pi.single l 1)))
        / dt (f x) (f x) ^ 2 - 4 * (dt (f x) (pd f l x) * D (f x) (pd f i x) (pd f j x) (pd f k x)) / dt (f x) (f x) ^ 3) 0 := by
    intro l i j k
    have := quot_hasDerivAt (line_deriv hf1 l) (line_deriv (hp i) l) (line_deriv (hp j) l) (line_deriv (hp k) l)
      (by rw [e0]; exact h0)
    simp only [e0, ep] at this
    exact this
  have hd : ∀ i, HasDerivAt (fun s : ℝ => fl f i (x + s • Pi.single i 1)) (fderiv ℝ (fl f i) x (Pi.single i 1)) 0 :=
    fun i => line_deriv ((fl_contDiffAt hf i h0).differentiableAt (by norm_num)) i
  have r0 := (hd 0).unique (key 0 1 2 3)
  have r1 := (hd 1).unique (key 1 0 2 3).neg
  have r2 := (hd 2).unique (key 2 0 1 3)
  have r3 := (hd 3).unique (key 3 0 1 2).neg
  rw [Fin.sum_univ_four, r0, r1, r2, r3, pd_symm hf 1 0, pd_symm hf 2 0, pd_symm hf 3 0, pd_symm hf 2 1,
    pd_symm hf 3 1, pd_symm hf 3 2]
  have hN := (dt_pos h0).ne'
  have hc := cramer (f x) (pd f 0 x) (pd f 1 x) (pd f 2 x) (pd f 3 x)
  generalize fderiv ℝ (pd f 0) x (Pi.single 1 1) = q01
  generalize fderiv ℝ (pd f 0) x (Pi.single 2 1) = q02
  generalize fderiv ℝ (pd f 0) x (Pi.single 3 1) = q03
  generalize fderiv ℝ (pd f 1) x (Pi.single 2 1) = q12
  generalize fderiv ℝ (pd f 1) x (Pi.single 3 1) = q13
  generalize fderiv ℝ (pd f 2) x (Pi.single 3 1) = q23
  generalize pd f 0 x = a at *
  generalize pd f 1 x = b at *
  generalize pd f 2 x = c at *
  generalize pd f 3 x = d at *
  generalize f x = F at *
  generalize dt F F = N at *
  have g1 : ∀ a b c d : R4, D b a c d = - D a b c d := by intro a b c d; simp only [D]; ring
  have g2 : ∀ a b c d : R4, D a c b d = - D a b c d := by intro a b c d; simp only [D]; ring
  have g3 : ∀ a b c d : R4, D a b d c = - D a b c d := by intro a b c d; simp only [D]; ring
  have e1 : D b a c d = - D a b c d := g1 _ _ _ _
  have e2 : D c a b d = D a b c d := by rw [g1, g2, neg_neg]
  have e3 : D d a b c = - D a b c d := by rw [g1, g2, g3, neg_neg]
  have e4 : D F b q02 d = - D F q02 b d := g2 _ _ _ _
  have e5 : D F b c q03 = D F q03 b c := by rw [g3, g2, neg_neg]
  have e6 : D F a c q13 = - D F a q13 c := g3 _ _ _ _
  rw [e1, e2, e3, e4, e5, e6]
  have : (4 * D a b c d) / N ^ 2 - 4 * (dt F a * D F b c d - dt F b * D F a c d + dt F c * D F a b d - dt F d * D F a b c) / N ^ 3 = 0 := by
    rw [hc]; field_simp; ring
  rw [← this]
  ring

end MO410547

end

/-! ## A degree-type integral that does not change under homotopies -/

section

open Set Topology MeasureTheory
namespace MO410547

noncomputable def hi : R4 := ![1, 1, Real.pi, 2 * Real.pi]

theorem hi_nonneg : (0 : R4) ≤ hi := by
  intro i
  have := Real.pi_pos
  fin_cases i <;> simp [hi] <;> positivity

/-- Smooth maps on `ℝ⁴ ∋ (t,u,θ,φ)` that descend to `ℝ × S¹ × S²` (as far as we need it). -/
structure Good (f : R4 → R4) : Prop where
  smooth : ContDiff ℝ 3 f
  peru : ∀ x, f (x + Pi.single 1 1) = f x
  perv : ∀ x, f (x + Pi.single 3 (2 * Real.pi)) = f x
  pole0 : ∀ x : R4, x 2 = 0 → ∀ s : ℝ, f (x + s • Pi.single 3 1) = f x
  pole1 : ∀ x : R4, x 2 = Real.pi → ∀ s : ℝ, f (x + s • Pi.single 3 1) = f x

theorem fderiv_per {f : R4 → R4} {c : R4} (h : ∀ x, f (x + c) = f x) (x : R4) : fderiv ℝ f (x + c) = fderiv ℝ f x := by
  have : f = fun y => f (y + c) := by funext y; exact (h y).symm
  conv_rhs => rw [this]
  rw [fderiv_comp_add_right]

theorem fl_per {f : R4 → R4} {c : R4} (h : ∀ x, f (x + c) = f x) (i : Fin 4) (x : R4) : fl f i (x + c) = fl f i x := by
  have : ∀ j, pd f j (x + c) = pd f j x := fun j => by unfold pd; rw [fderiv_per h]
  fin_cases i <;> simp only [fl, this, h]

theorem pd3_zero {f : R4 → R4} (hf : ContDiff ℝ 3 f) {x : R4} (h : ∀ s : ℝ, f (x + s • Pi.single 3 1) = f x) :
    pd f 3 x = 0 := by
  have h1 := line_deriv (hf.differentiable (by norm_num) x) 3
  have h2 : (fun s : ℝ => f (x + s • Pi.single 3 1)) = fun _ => f x := funext h
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

theorem fl2_zero {f : R4 → R4} {x : R4} (h : pd f 3 x = 0) : fl f 2 x = 0 := by
  simp only [fl, h, D, Pi.zero_apply]; ring

/-- The degree-type integral on the slice `t = c`. -/
noncomputable def II (f : R4 → R4) (c : ℝ) : ℝ :=
  ∫ x in Icc ((0 : R4) ∘ (0 : Fin 4).succAbove) (hi ∘ (0 : Fin 4).succAbove), fl f 0 ((0 : Fin 4).insertNth c x)

theorem II_inv {f : R4 → R4} (hf : Good f) (h0 : ∀ x ∈ Icc (0 : R4) hi, f x ≠ 0) : II f 1 = II f 0 := by
  have key := integral_divergence_of_hasFDerivAt_off_countable' (E := ℝ) (n := 3) (0 : R4) hi hi_nonneg (fl f)
    (fun i x => fderiv ℝ (fl f i) x) ∅ countable_empty
    (fun i x hx => ((fl_contDiffAt hf.smooth i (h0 x hx)).continuousAt).continuousWithinAt)
    (fun x hx i => ((fl_contDiffAt hf.smooth i (h0 x ?_)).differentiableAt (by norm_num)).hasFDerivAt)
    (IntegrableOn.congr_fun (f := fun _ => (0:ℝ)) integrableOn_zero (fun x hx => (fl_div hf.smooth (h0 x hx)).symm)
      measurableSet_Icc)
  swap
  · exact ⟨fun i => (hx.1 i trivial).1.le, fun i => (hx.1 i trivial).2.le⟩
  rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) measurableSet_Icc (fun x hx => fl_div hf.smooth (h0 x hx))] at key
  rw [Fin.sum_univ_four] at key
  have e1 : ∀ (x : Fin 3 → ℝ), fl f 1 ((1 : Fin 4).insertNth (hi 1) x) = fl f 1 ((1 : Fin 4).insertNth ((0 : R4) 1) x) := by
    intro x
    rw [← fl_per hf.peru 1 ((1 : Fin 4).insertNth ((0 : R4) 1) x)]
    congr 1
    funext j
    refine Fin.succAboveCases (1 : Fin 4) ?_ (fun k => ?_) j
    · simp [hi]
    · simp
  have e3 : ∀ (x : Fin 3 → ℝ), fl f 3 ((3 : Fin 4).insertNth (hi 3) x) = fl f 3 ((3 : Fin 4).insertNth ((0 : R4) 3) x) := by
    intro x
    rw [← fl_per hf.perv 3 ((3 : Fin 4).insertNth ((0 : R4) 3) x)]
    congr 1
    funext j
    refine Fin.succAboveCases (3 : Fin 4) ?_ (fun k => ?_) j
    · simp [hi]
    · simp
  have e2 : ∀ (x : Fin 3 → ℝ), fl f 2 ((2 : Fin 4).insertNth (hi 2) x) = 0 := fun x =>
    fl2_zero (pd3_zero hf.smooth (hf.pole1 _ (by simp [hi])))
  have e2' : ∀ (x : Fin 3 → ℝ), fl f 2 ((2 : Fin 4).insertNth ((0 : R4) 2) x) = 0 := fun x =>
    fl2_zero (pd3_zero hf.smooth (hf.pole0 _ (by simp)))
  simp only [e1, e2, e2', e3, sub_self, add_zero, integral_zero] at key
  have : hi 0 = 1 := rfl
  rw [this] at key
  exact (sub_eq_zero.1 key.symm)

theorem fl0_congr {f g : R4 → R4} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) {c : ℝ}
    (h : ∀ x : R4, x 0 = c → f x = g x) {x : R4} (hx : x 0 = c) : fl f 0 x = fl g 0 x := by
  have hp : ∀ i : Fin 4, i ≠ 0 → pd f i x = pd g i x := by
    intro i hi
    have h1 := line_deriv (hf.differentiable (by norm_num) x) i
    have h2 := line_deriv (hg.differentiable (by norm_num) x) i
    have h3 : (fun s : ℝ => f (x + s • Pi.single i 1)) = fun s : ℝ => g (x + s • Pi.single i 1) := by
      funext s; apply h; simp [hx, hi.symm]
    rw [h3] at h1
    exact h1.unique h2
  simp only [fl, h x hx, hp 1 (by decide), hp 2 (by decide), hp 3 (by decide)]

theorem II_congr {f g : R4 → R4} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) {c : ℝ}
    (h : ∀ x : R4, x 0 = c → f x = g x) : II f c = II g c := by
  unfold II
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact fl0_congr hf hg h (by simp)

/-- A map independent of `t`. -/
def Indep (g : R4 → R4) : Prop := ∀ x y : R4, x 1 = y 1 → x 2 = y 2 → x 3 = y 3 → g x = g y

theorem II_line {g₀ g₁ : R4 → R4} (h₀ : Good g₀) (h₁ : Good g₁) (i₀ : Indep g₀) (i₁ : Indep g₁)
    (hne : ∀ x ∈ Icc (0 : R4) hi, ∀ t ∈ Icc (0:ℝ) 1, (1 - t) • g₀ x + t • g₁ x ≠ 0) (c c' : ℝ) : II g₀ c = II g₁ c' := by
  have hc : ∀ g : R4 → R4, Good g → Indep g → ∀ c c', II g c = II g c' := by
    intro g hg ig c c'
    unfold II
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show fl g 0 _ = fl g 0 _
    have e : (fun y => g (y + (c' - c) • Pi.single 0 1)) = g := by
      funext y; apply ig <;> simp
    have e' : (0 : Fin 4).insertNth c x + (c' - c) • Pi.single 0 1 = ((0 : Fin 4).insertNth c' x : R4) := by
      funext j
      refine Fin.succAboveCases (0 : Fin 4) ?_ (fun k => ?_) j
      · simp
      · simp
    rw [← fl_per (f := g) (c := (c' - c) • Pi.single 0 1) (fun x => congrFun e x), e']
  have hF : Good fun x : R4 => (1 - x 0) • g₀ x + x 0 • g₁ x := by
    constructor
    · have := h₀.smooth; have := h₁.smooth; fun_prop
    · intro x; simp [h₀.peru, h₁.peru]
    · intro x; simp [h₀.perv, h₁.perv]
    · intro x hx s; simp [h₀.pole0 x hx, h₁.pole0 x hx]
    · intro x hx s; simp [h₀.pole1 x hx, h₁.pole1 x hx]
  have := II_inv hF (fun x hx => hne x hx (x 0) ⟨hx.1 0, hx.2 0⟩)
  rw [II_congr (c := 1) hF.smooth h₁.smooth (fun x hx => by simp [hx]),
    II_congr (c := 0) hF.smooth h₀.smooth (fun x hx => by simp [hx])] at this
  rw [hc g₀ h₀ i₀ c 0, ← this, hc g₁ h₁ i₁ 1 c']

end MO410547

end

/-! ## The map that cannot be shrunk to a point -/

section

open Set Topology MeasureTheory
open scoped ContDiff
namespace MO410547

abbrev S2 := Metric.sphere (0 : V3) 1

theorem approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : C(E, F)) {K : Set E} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  have := ContinuousMap.dense_setOfPred_contDiff f
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)] at this
  obtain ⟨g, hg, h⟩ := this ⟨K, ε⟩ ⟨hK, hε⟩
  exact ⟨g, hg, h⟩

/-- Spherical coordinates. -/
noncomputable def sph (θ φ : ℝ) : V3 := WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem sph_mem (θ φ : ℝ) : sph θ φ ∈ Metric.sphere (0 : V3) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [sph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

theorem sph_contDiff : ContDiff ℝ ∞ fun x : R4 => sph (x 2) (x 3) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [sph] <;> fun_prop

noncomputable def Tm (m : ℤ) (x : R4) : R4 :=
  ![Real.cos (2 * Real.pi * m * x 1), Real.sin (2 * Real.pi * m * x 1) * (Real.sin (x 2) * Real.cos (x 3)),
    Real.sin (2 * Real.pi * m * x 1) * (Real.sin (x 2) * Real.sin (x 3)),
    Real.sin (2 * Real.pi * m * x 1) * Real.cos (x 2)]

theorem Tm_contDiff (m : ℤ) : ContDiff ℝ 3 (Tm m) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [Tm] <;> fun_prop

theorem Tm_good (m : ℤ) : Good (Tm m) := by
  refine ⟨Tm_contDiff m, ?_, ?_, ?_, ?_⟩
  · intro x
    have e : 2 * Real.pi * m * (x 1 + 1) = 2 * Real.pi * m * x 1 + m * (2 * Real.pi) := by ring
    simp only [Tm, Pi.add_apply, Pi.single_eq_same, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    simp
  · intro x; simp [Tm]
  · intro x hx s; simp [Tm, hx]
  · intro x hx s; simp [Tm, hx]

theorem Tm_norm (m : ℤ) (x : R4) : dt (Tm m x) (Tm m x) = 1 := by
  simp only [dt, Tm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * m * x 1) + Real.sin (2 * Real.pi * m * x 1) ^ 2 * (Real.sin_sq_add_cos_sq (x 2) + Real.sin (x 2) ^ 2 * Real.sin_sq_add_cos_sq (x 3))

theorem Tm_fl (m : ℤ) (x : R4) :
    fl (Tm m) 0 x = 2 * Real.pi * m * (Real.sin (2 * Real.pi * m * x 1) ^ 2 * Real.sin (x 2)) := by
  have hd := fun i => line_deriv ((Tm_contDiff m).differentiable (by norm_num) x) i
  have c1 : pd (Tm m) 1 x = ![-(2 * Real.pi * m) * Real.sin (2 * Real.pi * m * x 1),
      (2 * Real.pi * m) * Real.cos (2 * Real.pi * m * x 1) * (Real.sin (x 2) * Real.cos (x 3)),
      (2 * Real.pi * m) * Real.cos (2 * Real.pi * m * x 1) * (Real.sin (x 2) * Real.sin (x 3)),
      (2 * Real.pi * m) * Real.cos (2 * Real.pi * m * x 1) * Real.cos (x 2)] := by
    refine (hd 1).unique ?_
    rw [hasDerivAt_pi]
    have h0 : HasDerivAt (fun s : ℝ => 2 * Real.pi * m * (x 1 + s)) (2 * Real.pi * m) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add (x 1)).const_mul (2 * Real.pi * m)
    have hs := h0.sin
    have hc := h0.cos
    intro i
    fin_cases i
    · simp [Tm]; exact (hc).congr_deriv (by simp; ring)
    · simp [Tm]; exact (hs.mul_const _).congr_deriv (by simp only [add_zero]; ring)
    · simp [Tm]; exact (hs.mul_const _).congr_deriv (by simp only [add_zero]; ring)
    · simp [Tm]; exact (hs.mul_const _).congr_deriv (by simp only [add_zero]; ring)
  have c2 : pd (Tm m) 2 x = ![0, Real.sin (2 * Real.pi * m * x 1) * (Real.cos (x 2) * Real.cos (x 3)),
      Real.sin (2 * Real.pi * m * x 1) * (Real.cos (x 2) * Real.sin (x 3)),
      Real.sin (2 * Real.pi * m * x 1) * -Real.sin (x 2)] := by
    refine (hd 2).unique ?_
    rw [hasDerivAt_pi]
    have h0 : HasDerivAt (fun s : ℝ => x 2 + s) 1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add (x 2))
    have hs := h0.sin
    have hc := h0.cos
    intro i
    fin_cases i
    · simp [Tm]; exact hasDerivAt_const _ _
    · simp [Tm]; exact ((hs.mul_const _).const_mul _).congr_deriv (by simp)
    · simp [Tm]; exact ((hs.mul_const _).const_mul _).congr_deriv (by simp)
    · simp [Tm]; exact (hc.const_mul _).congr_deriv (by simp)
  have c3 : pd (Tm m) 3 x = ![0, Real.sin (2 * Real.pi * m * x 1) * (Real.sin (x 2) * -Real.sin (x 3)),
      Real.sin (2 * Real.pi * m * x 1) * (Real.sin (x 2) * Real.cos (x 3)), 0] := by
    refine (hd 3).unique ?_
    rw [hasDerivAt_pi]
    have h0 : HasDerivAt (fun s : ℝ => x 3 + s) 1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add (x 3))
    have hs := h0.sin
    have hc := h0.cos
    intro i
    fin_cases i
    · simp [Tm]; exact hasDerivAt_const _ _
    · simp [Tm]; exact ((hc.const_mul _).const_mul _).congr_deriv (by simp)
    · simp [Tm]; exact ((hs.const_mul _).const_mul _).congr_deriv (by simp)
    · simp [Tm]; exact hasDerivAt_const _ _
  simp only [fl, Tm_norm, c1, c2, c3]
  simp only [D, Tm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * m * x 1)
  have e2 := Real.sin_sq_add_cos_sq (x 2)
  have e3 := Real.sin_sq_add_cos_sq (x 3)
  clear c1 c2 c3 hd
  generalize Real.sin (2 * Real.pi * m * x 1) = s at *
  generalize Real.cos (2 * Real.pi * m * x 1) = c at *
  generalize Real.sin (x 2) = p at *
  generalize Real.cos (x 2) = q at *
  generalize Real.sin (x 3) = y at *
  generalize Real.cos (x 3) = z at *
  have e1' : c ^ 2 = 1 - s ^ 2 := by linarith
  have e2' : q ^ 2 = 1 - p ^ 2 := by linarith
  have e3' : z ^ 2 = 1 - y ^ 2 := by linarith
  ring_nf
  simp only [e1', e2', e3']
  ring_nf

end MO410547

end

section

open Set Topology MeasureTheory
open scoped ContDiff
namespace MO410547

theorem II_const (c : R4) (t : ℝ) : II (fun _ => c) t = 0 := by
  have : ∀ x, fl (fun _ : R4 => c) 0 x = 0 := by
    intro x
    have h : ∀ i, pd (fun _ : R4 => c) i x = 0 := by intro i; simp [pd]
    simp [fl, h, D]
  unfold II
  simp only [this, integral_zero]

theorem II_Tm {m : ℤ} (hm : m ≠ 0) (t : ℝ) : II (Tm m) t ≠ 0 := by
  unfold II
  simp only [Tm_fl]
  rw [integral_const_mul]
  have hpi := Real.pi_pos
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  refine mul_ne_zero (by positivity) (ne_of_gt ?_)
  have e1 : ∀ x : Fin 3 → ℝ, ((0 : Fin 4).insertNth t x : R4) 1 = x 0 := fun x => rfl
  have e2 : ∀ x : Fin 3 → ℝ, ((0 : Fin 4).insertNth t x : R4) 2 = x 1 := fun x => rfl
  simp only [e1, e2]
  have hcont : Continuous fun x : Fin 3 → ℝ => Real.sin (2 * Real.pi * m * x 0) ^ 2 * Real.sin (x 1) := by fun_prop
  have hb1 : (hi ∘ (0 : Fin 4).succAbove) 1 = Real.pi := rfl
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · set U : Set (Fin 3 → ℝ) := {x | Real.sin (2 * Real.pi * m * x 0) ^ 2 * Real.sin (x 1) ≠ 0} ∩
      Set.pi univ (fun i => Ioo (0:ℝ) ((hi ∘ (0 : Fin 4).succAbove) i)) with hU
    have hop : IsOpen U := (isOpen_ne_fun hcont continuous_const).inter
      (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
    have hne : U.Nonempty := by
      refine ⟨![1 / (4 * |(m:ℝ)|), Real.pi / 2, Real.pi], ?_, ?_⟩
      · have : Real.sin (2 * Real.pi * m * (1 / (4 * |(m:ℝ)|))) ^ 2 = 1 := by
          rcases lt_or_gt_of_ne hm' with h | h
          · rw [abs_of_neg h, show 2 * Real.pi * m * (1 / (4 * -(m:ℝ))) = -(Real.pi / 2) by field_simp; ring]
            simp
          · rw [abs_of_pos h, show 2 * Real.pi * m * (1 / (4 * (m:ℝ))) = (Real.pi / 2) by field_simp; ring]
            simp
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [this]; simp
      · intro i _
        have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
        fin_cases i
        · show _ ∈ Ioo (0:ℝ) 1
          refine ⟨by simp; positivity, ?_⟩
          simp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [div_lt_one (by positivity)]; linarith
        · show Real.pi / 2 ∈ Ioo (0:ℝ) Real.pi
          exact ⟨by positivity, by linarith⟩
        · show Real.pi ∈ Ioo (0:ℝ) (2 * Real.pi)
          exact ⟨by positivity, by linarith⟩
    refine lt_of_lt_of_le (hop.measure_pos volume hne) (measure_mono ?_)
    rintro x ⟨h1, h2⟩
    exact ⟨h1, fun i => (h2 i trivial).1.le, fun i => (h2 i trivial).2.le⟩
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx => ?_
    exact mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (hx.1 1) (hb1 ▸ hx.2 1))
  · exact hcont.continuousOn.integrableOn_compact isCompact_Icc

theorem no_homotopy {m : ℤ} (hm : m ≠ 0) (W : Icc (0:ℝ) 1 × ℝ × S2 → R4) (hW : Continuous W) (h0 : ∀ p, W p ≠ 0)
    (hper : ∀ t u v, W (t, u + 1, v) = W (t, u, v)) (c : R4) (hW0 : ∀ u v, W (0, u, v) = c)
    (hW1 : ∀ u v, W (1, u, v) = ![Real.cos (2 * Real.pi * m * u), Real.sin (2 * Real.pi * m * u) * v.1 0,
      Real.sin (2 * Real.pi * m * u) * v.1 1, Real.sin (2 * Real.pi * m * u) * v.1 2]) : False := by
  -- descend to the circle
  let q : Icc (0:ℝ) 1 × ℝ × S2 → Icc (0:ℝ) 1 × AddCircle (1:ℝ) × S2 := Prod.map id (Prod.map (fun u : ℝ => (u : AddCircle (1:ℝ))) id)
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.id.prodMap
    ((QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id)
  have hfac : ∀ a b, q a = q b → W a = W b := by
    rintro ⟨t, u, v⟩ ⟨t', u', v'⟩ h
    simp only [q, Prod.map_apply, id, Prod.mk.injEq] at h
    obtain ⟨rfl, h, rfl⟩ := h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    have hp : Function.Periodic (fun u => W (t, u, v)) 1 := fun u => hper t u v
    have e : u' = u + n * 1 := by
      have : (n : ℝ) = -u + u' := by simpa using hn
      rw [this]; ring
    rw [e]
    exact (hp.int_mul n u).symm
  let Wb : C(Icc (0:ℝ) 1 × AddCircle (1:ℝ) × S2, R4) :=
    ⟨Function.extend q W 0, by
      rw [hq.isQuotientMap.continuous_iff]
      convert hW using 1
      funext a
      exact (Function.FactorsThrough.extend_apply (fun a b h => hfac a b h) 0 a)⟩
  have hWb : ∀ (t : Icc (0:ℝ) 1) (u : ℝ) (v : S2), Wb (t, (u : AddCircle (1:ℝ)), v) = W (t, u, v) := fun t u v =>
    Function.FactorsThrough.extend_apply (f := q) (fun a b h => hfac a b h) 0 (t, u, v)
  let e : Icc (0:ℝ) 1 × AddCircle (1:ℝ) × S2 → ℝ × ℂ × V3 := fun p => (p.1.1, (AddCircle.toCircle p.2.1 : ℂ), p.2.2.1)
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  have hec : Continuous e := by
    have : Continuous (AddCircle.toCircle : AddCircle (1:ℝ) → Circle) := AddCircle.continuous_toCircle
    fun_prop
  have he : IsClosedEmbedding e := by
    refine hec.isClosedEmbedding ?_
    rintro ⟨t, u, v⟩ ⟨t', u', v'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [Subtype.ext h1, Subtype.ext h3, AddCircle.injective_toCircle one_ne_zero (Subtype.ext h2)]
  obtain ⟨E, hE⟩ := ContinuousMap.exists_extension he Wb
  have hE' : ∀ p, E (e p) = Wb p := fun p => DFunLike.congr_fun hE p
  have hWb0 : ∀ p, Wb p ≠ 0 := by
    intro p
    obtain ⟨a, rfl⟩ := hq.surjective p
    exact (hWb a.1 a.2.1 a.2.2) ▸ h0 a
  obtain ⟨δ, hδ, hδ'⟩ := isCompact_univ.exists_forall_le' (f := fun p => ‖Wb p‖) (a := 0) (by fun_prop)
    (fun p _ => norm_pos_iff.2 (hWb0 p))
  obtain ⟨G, hG, hGa⟩ := approx E (isCompact_range hec) hδ
  have hGa' : ∀ (t : Icc (0:ℝ) 1) (u : ℝ) (v : S2), ‖G (t.1, (AddCircle.toCircle (u : AddCircle (1:ℝ)) : ℂ), v.1) - W (t, u, v)‖ < δ := by
    intro t u v
    have := hGa _ ⟨(t, (u : AddCircle (1:ℝ)), v), rfl⟩
    rw [hE', hWb, dist_eq_norm] at this
    exact this
  let F : R4 → R4 := fun x => G (x 0, Complex.exp (2 * Real.pi * x 1 * Complex.I), sph (x 2) (x 3))
  have hcirc : ∀ u : ℝ, (AddCircle.toCircle (u : AddCircle (1:ℝ)) : ℂ) = Complex.exp (2 * Real.pi * u * Complex.I) := by
    intro u; rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]; simp
  have good : ∀ a b : ℝ, Good fun x => G (a + b * x 0, Complex.exp (2 * Real.pi * x 1 * Complex.I), sph (x 2) (x 3)) := by
    intro a b
    constructor
    · refine (contDiff_infty.1 hG 3).comp ?_
      refine ContDiff.prodMk (by fun_prop) (ContDiff.prodMk ?_ (contDiff_infty.1 sph_contDiff 3))
      have : ContDiff ℝ 3 fun x : R4 => ((x 1 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (by fun_prop)
      fun_prop
    · intro x
      have : Complex.exp (2 * Real.pi * (x 1 + 1 : ℝ) * Complex.I) = Complex.exp (2 * Real.pi * x 1 * Complex.I) := by
        rw [← Complex.exp_periodic (2 * Real.pi * x 1 * Complex.I)]; congr 1; push_cast; ring
      simp only [Pi.add_apply, Pi.single_eq_same, this]; simp
    · intro x; simp [sph]
    · intro x hx s; simp [sph, hx]
    · intro x hx s; simp [sph, hx]
  have goodc : Good fun _ => c := ⟨contDiff_const, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have line : ∀ (T g : R4) (s : ℝ), s ∈ Icc (0:ℝ) 1 → δ ≤ ‖T‖ → ‖g - T‖ < δ → (1 - s) • g + s • T ≠ 0 := by
    intro T g s hs h1 h2 h3
    have : T = -((1 - s) • (g - T)) := by
      rw [eq_neg_iff_add_eq_zero, ← h3]; module
    have h4 : ‖T‖ ≤ ‖g - T‖ := by
      rw [this, norm_neg, norm_smul, ← this, Real.norm_of_nonneg (by linarith [hs.2])]
      nlinarith [norm_nonneg (g - T), hs.1]
    linarith
  have hWδ : ∀ p, δ ≤ ‖W p‖ := by
    intro p; have := hδ' (q p) trivial; rwa [show Wb (q p) = W p from hWb p.1 p.2.1 p.2.2] at this
  have hsph : ∀ (x : R4), ∃ v : S2, v.1 = sph (x 2) (x 3) := fun x => ⟨⟨_, sph_mem _ _⟩, rfl⟩
  have s0 : II (fun x => G (0 + 0 * x 0, Complex.exp (2 * Real.pi * x 1 * Complex.I), sph (x 2) (x 3))) 0 = II (fun _ => c) 0 := by
    refine II_line (good 0 0) goodc (fun x y h1 h2 h3 => by simp only [h1, h2, h3]; simp) (fun _ _ _ _ _ => rfl) ?_ _ _
    intro x hx s hs
    obtain ⟨v, hv⟩ := hsph x
    have := hGa' 0 (x 1) v
    rw [hcirc, hv, hW0] at this
    refine line _ _ _ hs (hW0 0 v ▸ hWδ _) ?_
    simpa using this
  have s1 : II (fun x => G (1 + 0 * x 0, Complex.exp (2 * Real.pi * x 1 * Complex.I), sph (x 2) (x 3))) 1 = II (Tm m) 1 := by
    refine II_line (good 1 0) (Tm_good m) (fun x y h1 h2 h3 => by simp only [h1, h2, h3]; simp)
      (fun x y h1 h2 h3 => by simp only [Tm, h1, h2, h3]) ?_ _ _
    intro x hx s hs
    obtain ⟨v, hv⟩ := hsph x
    have := hGa' 1 (x 1) v
    have eT : W (1, x 1, v) = Tm m x := by
      rw [hW1, hv]; simp only [sph, Tm]; simp
    rw [hcirc, hv, eT] at this
    refine line _ _ _ hs (eT ▸ hWδ _) ?_
    simpa using this
  have s2 := II_inv (good 0 1) (by
    intro x hx h
    obtain ⟨v, hv⟩ := hsph x
    have := hGa' ⟨x 0, hx.1 0, hx.2 0⟩ (x 1) v
    rw [hcirc, hv] at this
    simp only [zero_add, one_mul] at h
    rw [h, zero_sub, norm_neg] at this
    exact absurd (hWδ _) (not_le.2 this))
  rw [II_congr (g := fun x => G (1 + 0 * x 0, Complex.exp (2 * Real.pi * x 1 * Complex.I), sph (x 2) (x 3)))
      (good 0 1).smooth (good 1 0).smooth (c := 1) (fun x hx => by simp [hx]),
    II_congr (g := fun x => G (0 + 0 * x 0, Complex.exp (2 * Real.pi * x 1 * Complex.I), sph (x 2) (x 3)))
      (good 0 1).smooth (good 0 0).smooth (c := 0) (fun x hx => by simp [hx]), s0, s1, II_const] at s2
  exact II_Tm hm 1 s2

end MO410547

end

/-! ## Compact groups of isometries: averaging and recurrence -/

section

open Set Topology MeasureTheory Filter
namespace MO410547

section abstractGroup
variable {Γ X : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [MetricSpace X] [CompactSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [IsIsometricSMul Γ X]

/-- Group elements that move every point by less than `ε`. -/
def Sm (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] (ε : ℝ) : Set Γ := {g | ∀ x : X, dist (g • x) x < ε}

theorem Sm_nhds {ε : ℝ} (hε : 0 < ε) : Sm Γ X ε ∈ 𝓝 (1 : Γ) := by
  have := (isCompact_univ (X := X)).eventually_forall_of_forall_eventually (x₀ := (1 : Γ))
    (P := fun g x => dist (g • x) x < ε) (by
      intro y _
      have hc : Continuous fun z : Γ × X => dist (z.1 • z.2) z.2 := by fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε))
  filter_upwards [this] with g hg x using hg x trivial

theorem Sm_conj {ε : ℝ} {c : Γ} (hc : c ∈ Sm Γ X ε) (h : Γ) : h * c * h⁻¹ ∈ Sm Γ X ε := by
  intro x
  have := hc (h⁻¹ • x)
  rw [← dist_smul h, ← mul_smul, ← mul_smul, smul_inv_smul] at this
  exact this

theorem Sm_inv {ε : ℝ} {c : Γ} (hc : c ∈ Sm Γ X ε) : c⁻¹ ∈ Sm Γ X ε := by
  intro x
  have := hc (c⁻¹ • x)
  rwa [smul_inv_smul, dist_comm] at this

theorem small_transport [MulAction.IsPretransitive Γ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ m m' : X, dist m m' < ρ → ∃ c ∈ Sm Γ X ε, c • m = m' := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨m0⟩⟩
  · exact ⟨1, one_pos, fun m => (h.false m).elim⟩
  have := smul_singleton_mem_nhds_of_sigmaCompact (G := Γ) (Sm_nhds (X := X) hε) m0
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 this
  refine ⟨ρ, hρ, fun m m' h => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ m0 m
  have h2 : g⁻¹ • m' ∈ Metric.ball m0 ρ := by
    rw [Metric.mem_ball, dist_comm, ← dist_smul g, smul_inv_smul]; exact h
  obtain ⟨c, hc, x, hx, he⟩ := Set.mem_smul.1 (hb h2)
  rw [mem_singleton_iff.1 hx] at he
  refine ⟨g * c * g⁻¹, Sm_conj hc g, ?_⟩
  rw [mul_smul, inv_smul_smul, mul_smul, he, smul_inv_smul]

theorem recurrence {ε : ℝ} (hε : 0 < ε) (c : Γ) (N : ℕ) : ∃ n ≥ N, c ^ n ∈ Sm Γ X ε := by
  obtain ⟨g, hg⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => c ^ n) atTop)
  have hV : {a : Γ | g⁻¹ * a ∈ Sm Γ X (ε / 2)} ∈ 𝓝 g := by
    have : Tendsto (fun a : Γ => g⁻¹ * a) (𝓝 g) (𝓝 1) := by
      have := ((continuous_const_mul g⁻¹).tendsto g)
      rwa [inv_mul_cancel] at this
    exact this (Sm_nhds (half_pos hε))
  have hf := (mapClusterPt_iff_frequently.1 hg) _ hV
  obtain ⟨k, -, hk⟩ := (frequently_atTop.1 hf) 0
  obtain ⟨l, hl, hl'⟩ := (frequently_atTop.1 hf) (k + N)
  refine ⟨l - k, by omega, fun x => ?_⟩
  have h1 := hk x
  have h2 := hl' x
  rw [← dist_smul (c ^ k), ← mul_smul, ← pow_add, Nat.add_sub_cancel' (by omega), ← dist_smul g⁻¹,
    ← mul_smul, ← mul_smul]
  have := dist_triangle_right ((g⁻¹ * c ^ l) • x) ((g⁻¹ * c ^ k) • x) x
  linarith

variable {δ : X → X → ℝ} {η : ℝ}

theorem winding_const (hadd : ∀ a b b' c : X, dist a b < η → dist b c < η → dist a b' < η → dist b' c < η →
      δ a b + δ b c = δ a b' + δ b' c) {N : ℕ} {m : ℕ → X} (hm : m N = m 0) (hd : ∀ i, dist (m i) (m (i + 1)) < η)
    (hgen : Subgroup.closure (Sm Γ X η) = ⊤) (g : Γ) :
    ∑ i ∈ Finset.range N, δ (g • m i) (g • m (i + 1)) = ∑ i ∈ Finset.range N, δ (m i) (m (i + 1)) := by
  have step : ∀ u ∈ Sm Γ X η, ∀ g : Γ, ∑ i ∈ Finset.range N, δ ((u * g) • m i) ((u * g) • m (i + 1)) =
      ∑ i ∈ Finset.range N, δ (g • m i) (g • m (i + 1)) := by
    intro u hu g
    have e : ∀ i, δ ((u * g) • m i) ((u * g) • m (i + 1)) = δ (g • m i) (g • m (i + 1)) +
        (δ (g • m (i + 1)) (u • g • m (i + 1)) - δ (g • m i) (u • g • m i)) := by
      intro i
      have := hadd (g • m i) (u • g • m i) (g • m (i + 1)) (u • g • m (i + 1))
        (by rw [dist_comm]; exact hu _) (by rw [dist_smul, dist_smul]; exact hd i) (by rw [dist_smul]; exact hd i)
        (by rw [dist_comm]; exact hu _)
      rw [mul_smul, mul_smul]
      linarith
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_range_sub (fun i => δ (g • m i) (u • g • m i)), hm, sub_self, add_zero]
  have hg : g ∈ Subgroup.closure (Sm Γ X η) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left with
  | one => simp
  | mul_left x hx y _ ih => rw [step x hx, ih]
  | inv_mul_cancel x hx y _ ih => rw [step _ (Sm_inv hx), ih]

theorem core_group [MulAction.IsPretransitive Γ X] (hη : 0 < η)
    (hc : ContinuousOn (fun p : X × X => δ p.1 p.2) {p | dist p.1 p.2 < η})
    (hadd : ∀ a b b' c : X, dist a b < η → dist b c < η → dist a b' < η → dist b' c < η →
      δ a b + δ b c = δ a b' + δ b' c)
    (hloop : ∀ ρ > 0, ∃ (N : ℕ) (m : ℕ → X), m N = m 0 ∧ (∀ i, dist (m i) (m (i + 1)) < ρ) ∧
      ∑ i ∈ Finset.range N, δ (m i) (m (i + 1)) = 1)
    (hgen : Subgroup.closure (Sm Γ X η) = ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : Γ) (n : ℕ) (p : X), e ∈ Sm Γ X ε ∧ e ^ n ∈ Sm Γ X ε ∧
      1 / 2 ≤ |∑ k ∈ Finset.range n, δ (e ^ k • p) (e ^ (k + 1) • p)| := by
  borelize Γ
  let μ : Measure Γ := Measure.haar
  obtain ⟨ρ, hρ, ht⟩ := small_transport (Γ := Γ) (X := X) (lt_min hε hη)
  obtain ⟨N, m, hm, hd, hs⟩ := hloop (min ρ η) (lt_min hρ hη)
  let D : X → X → ℝ := fun a b => ∫ c : Γ, δ (c⁻¹ • a) (c⁻¹ • b) ∂μ
  have hint : ∀ a b : X, dist a b < η → Integrable (fun c : Γ => δ (c⁻¹ • a) (c⁻¹ • b)) μ := by
    intro a b hab
    have : Continuous fun c : Γ => δ (c⁻¹ • a) (c⁻¹ • b) :=
      hc.comp_continuous (f := fun c : Γ => (c⁻¹ • a, c⁻¹ • b)) (by fun_prop) (fun c => by simpa using hab)
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDinv : ∀ (h : Γ) a b, D (h • a) (h • b) = D a b := by
    intro h a b
    have := integral_mul_left_eq_self (μ := μ) (fun c : Γ => δ (c⁻¹ • a) (c⁻¹ • b)) h⁻¹
    simp only [D]
    rw [← this]
    simp only [mul_inv_rev, inv_inv, mul_smul]
  have hsum : ∑ i ∈ Finset.range N, D (m i) (m (i + 1)) = μ.real univ := by
    simp only [D]
    rw [← integral_finsetSum _ fun i _ => hint _ _ ((hd i).trans_le (min_le_right _ _))]
    simp only [winding_const hadd hm (fun i => (hd i).trans_le (min_le_right _ _)) hgen, hs]
    simp
  have hμ : 0 < μ.real univ := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨isOpen_univ.measure_pos μ univ_nonempty, measure_lt_top _ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hμ.ne')
  obtain ⟨c, hcS, hcm⟩ := ht (m i) (m (i + 1)) ((hd i).trans_le (min_le_left _ _))
  obtain ⟨n0, hn0⟩ := exists_nat_gt (μ.real univ / |D (m i) (m (i + 1))|)
  obtain ⟨n, hn, hcn⟩ := recurrence (X := X) hε c n0
  have hpow : ∀ k : ℕ, D (c ^ k • m i) (c ^ (k + 1) • m i) = D (m i) (m (i + 1)) := by
    intro k; rw [pow_succ, mul_smul, hDinv, hcm]
  have hdk : ∀ k : ℕ, dist (c ^ k • m i) (c ^ (k + 1) • m i) < η := by
    intro k; rw [pow_succ, mul_smul, dist_smul, hcm]; exact (hd i).trans_le (min_le_right _ _)
  have hS : ∫ a : Γ, ∑ k ∈ Finset.range n, δ (a⁻¹ • c ^ k • m i) (a⁻¹ • c ^ (k + 1) • m i) ∂μ =
      n * D (m i) (m (i + 1)) := by
    rw [integral_finsetSum _ fun k _ => hint _ _ (hdk k)]
    have := fun k => hpow k
    simp only [D] at this ⊢
    simp only [this]; simp
  by_contra hcon
  push Not at hcon
  have hb : ∀ a : Γ, ‖∑ k ∈ Finset.range n, δ (a⁻¹ • c ^ k • m i) (a⁻¹ • c ^ (k + 1) • m i)‖ ≤ 1 / 2 := by
    intro a
    have hcε : c ∈ Sm Γ X ε := fun x => (hcS x).trans_le (min_le_left _ _)
    have hpw : ∀ k : ℕ, (a⁻¹ * c * a⁻¹⁻¹) ^ k = a⁻¹ * c ^ k * a⁻¹⁻¹ := fun k => conj_pow
    have := hcon (a⁻¹ * c * a⁻¹⁻¹) n (a⁻¹ • m i) (Sm_conj hcε _) (by rw [hpw]; exact Sm_conj hcn _)
    have e : ∀ k : ℕ, (a⁻¹ * c * a⁻¹⁻¹) ^ k • a⁻¹ • m i = a⁻¹ • c ^ k • m i := by
      intro k; rw [hpw, ← mul_smul, ← mul_smul]; congr 1; group
    simp only [e] at this
    exact this.le
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hb)
  rw [hS, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at h1
  have h2 : 0 < |D (m i) (m (i + 1))| := abs_pos.2 hi
  rw [div_lt_iff₀ h2] at hn0
  have h3 : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end abstractGroup
end MO410547

end

/-! ## The isometry group of a compact metric space -/

section

open Set Topology MeasureTheory Filter
namespace MO410547

section iso
variable {X : Type*} [MetricSpace X]

def isoPair (e : X ≃ᵢ X) : (X → X) × (X → X) := (e, (e⁻¹ : X ≃ᵢ X))

/-- The isometry group with the topology of pointwise convergence. -/
instance isoTop (X : Type*) [MetricSpace X] : TopologicalSpace (X ≃ᵢ X) := TopologicalSpace.induced isoPair inferInstance

instance isoAct (X : Type*) [MetricSpace X] : MulAction (X ≃ᵢ X) X where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem isoPair_inj : Function.Injective (isoPair (X := X)) := by
  intro e f h
  ext x
  exact congrFun (congrArg Prod.fst h) x

theorem isoPair_range : range (isoPair (X := X)) =
    {p | (∀ x y, dist (p.1 x) (p.1 y) = dist x y) ∧ ∀ x y, dist (p.1 y) x = dist y (p.2 x)} := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨fun x y => e.dist_eq x y, fun x y => ?_⟩
    simp only [isoPair]
    rw [← e.dist_eq y, IsometryEquiv.apply_inv_self]
  · rintro ⟨h1, h2⟩
    have l : ∀ x, p.1 (p.2 x) = x := fun x => dist_eq_zero.1 (by rw [h2, dist_self])
    have r : ∀ y, p.2 (p.1 y) = y := fun y => (dist_eq_zero.1 (by rw [← h2, dist_self])).symm
    exact ⟨⟨⟨p.1, p.2, r, l⟩, Isometry.of_dist_eq h1⟩, rfl⟩

theorem isoPair_emb : IsEmbedding (isoPair (X := X)) := ⟨⟨rfl⟩, isoPair_inj⟩

theorem iso_t2 : T2Space (X ≃ᵢ X) := isoPair_emb.t2Space

theorem iso_compact [CompactSpace X] : CompactSpace (X ≃ᵢ X) := by
  have : IsClosed (range (isoPair (X := X))) := by
    rw [isoPair_range]
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop))
  exact (IsClosedEmbedding.mk isoPair_emb this).compactSpace

theorem iso_eval : Continuous fun p : (X ≃ᵢ X) × X => p.1 p.2 := by
  have h1 : ∀ x, Continuous fun e : X ≃ᵢ X => e x := fun x =>
    (continuous_apply x).comp (continuous_fst.comp isoPair_emb.continuous)
  rw [continuous_iff_continuousAt]
  rintro ⟨e0, x0⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hg : Continuous fun p : (X ≃ᵢ X) × X => dist p.2 x0 + dist (p.1 x0) (e0 x0) := by
    have := (h1 x0).comp (continuous_fst (X := X ≃ᵢ X) (Y := X))
    exact (continuous_snd.dist continuous_const).add (this.dist continuous_const)
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun p : (X ≃ᵢ X) × X => dist p.2 x0 + dist (p.1 x0) (e0 x0)) ?_ ?_
  · rintro ⟨e, x⟩
    refine (dist_triangle _ (e x0) _).trans ?_
    rw [e.dist_eq]
  · have := hg.tendsto (e0, x0)
    simpa using this

theorem iso_group : IsTopologicalGroup (X ≃ᵢ X) := by
  have hinv : Continuous fun e : X ≃ᵢ X => e⁻¹ := by
    rw [isoPair_emb.continuous_iff]
    have : isoPair ∘ (fun e : X ≃ᵢ X => e⁻¹) = Prod.swap ∘ isoPair := by
      funext e; simp [isoPair]
    rw [this]
    exact continuous_swap.comp isoPair_emb.continuous
  have ev : ∀ {Y : Type _} [TopologicalSpace Y] {f : Y → X ≃ᵢ X} {g : Y → X}, Continuous f → Continuous g →
      Continuous fun y => f y (g y) := fun hf hg => iso_eval.comp (hf.prodMk hg)
  refine { continuous_mul := ?_, continuous_inv := hinv }
  rw [isoPair_emb.continuous_iff]
  refine Continuous.prodMk (continuous_pi fun x => ?_) (continuous_pi fun x => ?_)
  · show Continuous fun p : (X ≃ᵢ X) × (X ≃ᵢ X) => p.1 (p.2 x)
    exact ev continuous_fst (ev continuous_snd continuous_const)
  · have : ∀ p : (X ≃ᵢ X) × (X ≃ᵢ X), (p.1 * p.2)⁻¹ x = p.2⁻¹ (p.1⁻¹ x) := fun p => by rw [mul_inv_rev]; rfl
    show Continuous fun p : (X ≃ᵢ X) × (X ≃ᵢ X) => (p.1 * p.2)⁻¹ x
    simp only [this]
    exact ev (hinv.comp continuous_snd) (ev (hinv.comp continuous_fst) continuous_const)

theorem metric_core [CompactSpace X] [PreconnectedSpace X] (htr : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y)
    {δ : X → X → ℝ} {η : ℝ} (hη : 0 < η)
    (hc : ContinuousOn (fun p : X × X => δ p.1 p.2) {p | dist p.1 p.2 < η})
    (hadd : ∀ a b b' c : X, dist a b < η → dist b c < η → dist a b' < η → dist b' c < η →
      δ a b + δ b c = δ a b' + δ b' c)
    (hloop : ∀ ρ > 0, ∃ (N : ℕ) (m : ℕ → X), m N = m 0 ∧ (∀ i, dist (m i) (m (i + 1)) < ρ) ∧
      ∑ i ∈ Finset.range N, δ (m i) (m (i + 1)) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : X ≃ᵢ X) (n : ℕ) (p : X), (∀ x, dist (e x) x < ε) ∧ (∀ x, dist ((e ^ n) x) x < ε) ∧
      1 / 2 ≤ |∑ k ∈ Finset.range n, δ ((e ^ k) p) ((e ^ (k + 1)) p)| := by
  have := iso_t2 (X := X)
  have := iso_compact (X := X)
  have := iso_group (X := X)
  have : ContinuousSMul (X ≃ᵢ X) X := ⟨iso_eval⟩
  have : IsIsometricSMul (X ≃ᵢ X) X := ⟨fun e => e.isometry⟩
  have : MulAction.IsPretransitive (X ≃ᵢ X) X := ⟨htr⟩
  let S : Set (X ≃ᵢ X) := Sm (X ≃ᵢ X) X η
  let H : Subgroup (X ≃ᵢ X) := Subgroup.closure S
  have hHo : IsOpen (H : Set (X ≃ᵢ X)) :=
    Subgroup.isOpen_of_mem_nhds H (g := 1) (mem_of_superset (Sm_nhds hη) Subgroup.subset_closure)
  have hHc : IsClosed (H : Set (X ≃ᵢ X)) := Subgroup.isClosed_of_isOpen H hHo
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have : IsIsometricSMul H X := ⟨fun e => (e : X ≃ᵢ X).isometry⟩
  have : MulAction.IsPretransitive H X := by
    have hop : ∀ x : X, IsOpen (MulAction.orbit H x) := by
      intro x
      have := isOpenMap_smul_of_sigmaCompact (G := X ≃ᵢ X) x _ hHo
      convert this using 1
      ext y
      simp only [MulAction.mem_orbit_iff, mem_image]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h.1, h.2, rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
    refine ⟨fun x y => ?_⟩
    have hcl : IsClosed (MulAction.orbit H x) := by
      rw [← isOpen_compl_iff]
      have : (MulAction.orbit H x)ᶜ = ⋃ z ∈ (MulAction.orbit H x)ᶜ, MulAction.orbit H z := by
        ext w
        simp only [mem_iUnion, exists_prop]
        constructor
        · intro hw; exact ⟨w, hw, MulAction.mem_orbit_self w⟩
        · rintro ⟨z, hz, hw⟩ hw'
          apply hz
          rw [← MulAction.orbit_eq_iff] at hw hw' ⊢
          rw [← hw, hw']
      rw [this]
      exact isOpen_biUnion fun z _ => hop z
    have hu : MulAction.orbit H x = univ := IsClopen.eq_univ ⟨hcl, hop x⟩ ⟨x, MulAction.mem_orbit_self x⟩
    exact MulAction.mem_orbit_iff.1 (hu ▸ mem_univ y)
  have hgen : Subgroup.closure (Sm H X η) = ⊤ := Subgroup.closure_closure_coe_preimage (k := S)
  obtain ⟨e, n, p, h1, h2, h3⟩ := core_group (Γ := H) hη hc hadd hloop hgen hε
  exact ⟨e.1, n, p, h1, h2, h3⟩

end iso
end MO410547

end

section

open Set Topology MeasureTheory Filter
namespace MO410547

/-- What a compact connected space with a transitive group of isometries must allow, phrased without the metric. -/
def Winds (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (δ : X → X → ℝ) (V : Set (X × X)), IsOpen V → (∀ x, (x, x) ∈ V) →
    ContinuousOn (fun p : X × X => δ p.1 p.2) V →
    (∀ a b b' c : X, (a, b) ∈ V → (b, c) ∈ V → (a, b') ∈ V → (b', c) ∈ V → δ a b + δ b c = δ a b' + δ b' c) →
    (∀ W : Set (X × X), IsOpen W → (∀ x, (x, x) ∈ W) → ∃ (N : ℕ) (m : ℕ → X), m N = m 0 ∧
      (∀ i, (m i, m (i + 1)) ∈ W) ∧ ∑ i ∈ Finset.range N, δ (m i) (m (i + 1)) = 1) →
    ∀ U : Set (X × X), IsOpen U → (∀ x, (x, x) ∈ U) →
    ∃ (e : X ≃ₜ X) (n : ℕ) (p : X), (∀ x, (x, e x) ∈ U) ∧ (∀ x, (x, (e ^[n]) x) ∈ U) ∧
      1 / 2 ≤ |∑ k ∈ Finset.range n, δ ((e ^[k]) p) ((e ^[k + 1]) p)|

theorem winds_of_metric {X : Type*} [t : TopologicalSpace X] (d : MetricSpace X)
    (ht : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t)
    [CompactSpace X] [PreconnectedSpace X] (htr : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y) : Winds X := by
  subst ht
  intro δ V hVo hVd hc hadd hloop U hUo hUd
  have key : ∀ W : Set (X × X), IsOpen W → (∀ x, (x, x) ∈ W) → ∃ ε > 0, ∀ a b, dist a b < ε → (a, b) ∈ W := by
    intro W hW hd
    have : W ∈ uniformity X := by
      rw [compactSpace_uniformity, mem_iSup]
      exact fun x => hW.mem_nhds (hd x)
    obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 this
    exact ⟨ε, hε, fun a b h' => h h'⟩
  obtain ⟨η, hη, h1⟩ := key V hVo hVd
  obtain ⟨ε, hε, h2⟩ := key U hUo hUd
  obtain ⟨e, n, p, h3, h4, h5⟩ := metric_core htr hη (hc.mono fun p hp => h1 _ _ hp)
    (fun a b b' c ha hb hc hd => hadd a b b' c (h1 _ _ ha) (h1 _ _ hb) (h1 _ _ hc) (h1 _ _ hd))
    (fun ρ hρ => by
      obtain ⟨N, m, h, h', h''⟩ := hloop {p | dist p.1 p.2 < ρ} (isOpen_lt (by fun_prop) continuous_const)
        (fun x => by simpa using hρ)
      exact ⟨N, m, h, h', h''⟩) hε
  have hp : ∀ k : ℕ, ⇑(e ^ k) = e ^[k] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, IsometryEquiv.coe_mul, ih, Function.iterate_succ]
  refine ⟨e.toHomeomorph, n, p, fun x => h2 _ _ (by rw [dist_comm]; exact h3 x), fun x => h2 _ _ ?_, ?_⟩
  · rw [dist_comm]; have := h4 x; rw [hp] at this; exact this
  · simp only [hp] at h5; exact h5

end MO410547

end

/-! ## From a homogeneous Riemannian metric to a transitive isometry group -/

section

open Set Topology MeasureTheory Filter Bundle Manifold
open scoped Manifold ContDiff ENNReal
namespace MO410547

section
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

def Pres (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M)))
    (f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞) : Prop :=
  ∀ (z : M) (u v : TangentSpace (𝓡 n) z),
          g.inner (f z) (mfderiv (𝓡 n) (𝓡 n) f z u) (mfderiv (𝓡 n) (𝓡 n) f z v) = g.inner z u v

theorem pres_symm {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M))}
    {f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞} (h : Pres g f) : Pres g f.symm := by
  intro z u v
  have h1 := h (f.symm z)
  have hc : ∀ u : TangentSpace (𝓡 n) z, mfderiv (𝓡 n) (𝓡 n) f (f.symm z) (mfderiv (𝓡 n) (𝓡 n) f.symm z u) = u := by
    intro u
    have h2 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 n) z (f.contMDiff.mdifferentiable (by simp) (f.symm z))
      (f.symm.contMDiff.mdifferentiable (by simp) z)
    have h3 : (f ∘ f.symm : M → M) = id := by funext x; simp
    rw [h3, mfderiv_id] at h2
    exact (DFunLike.congr_fun h2 u).symm
  rw [← h1 (mfderiv (𝓡 n) (𝓡 n) f.symm z u) (mfderiv (𝓡 n) (𝓡 n) f.symm z v)]
  have h4 := hc u
  have h5 := hc v
  have h6 : ∀ z' : M, z' = z → ∀ a b : EuclideanSpace ℝ (Fin n), g.inner z' a b = g.inner z a b := by rintro _ rfl _ _; rfl
  refine Eq.trans ?_ (h6 (f (f.symm z)) (by simp) u v)
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) => g.inner (f (f.symm z)) a b) h4 h5

theorem edist_le (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M)))
    {f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞} (h : Pres g f) :
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, riemannianEDist (𝓡 n) (f x) (f y) ≤ riemannianEDist (𝓡 n) x y := by
  intro _ x y
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hl, -, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hr one_pos
  refine lt_of_le_of_lt ?_ hl
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 (f ∘ γ) := (f.contMDiff.of_le (by simp)).comp hγ
  refine (riemannianEDist_le_pathELength (γ := f ∘ γ) (a := 0) (b := 1) hc.contMDiffOn (by simp [h0]) (by simp [h1])
    zero_le_one).trans (le_of_eq ?_)
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  refine lintegral_congr fun t => ?_
  have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓡 n) t (f.contMDiff.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable (by simp) t)
  rw [h2]
  have h3 : ∀ u : TangentSpace (𝓡 n) (γ t), ‖(mfderiv (𝓡 n) (𝓡 n) f (γ t) u : TangentSpace (𝓡 n) (f (γ t)))‖ = ‖u‖ := by
    intro u
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    congr 1
    exact h (γ t) u u
  have h4 := h3 (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1:ℝ))
  rw [enorm_eq_iff_norm_eq]
  exact h4

theorem winds_of_riem [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) (M := M)))
    (h : ∀ x y : M, ∃ f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞, f x = y ∧ Pres g f) : Winds M := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hfin : ∀ x y : M, riemannianEDist (𝓡 n) x y ≠ ⊤ := by
    intro x y
    have hop : ∀ x : M, IsOpen {y | riemannianEDist (𝓡 n) x y < ⊤} := by
      intro x
      rw [isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [eventually_riemannianEDist_lt (𝓡 n) y (c := 1) one_pos] with z hz
      exact lt_of_le_of_lt riemannianEDist_triangle (ENNReal.add_lt_top.2 ⟨hy, hz.trans ENNReal.one_lt_top⟩)
    have hcl : IsClosed {y | riemannianEDist (𝓡 n) x y < ⊤} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [(hop y).mem_nhds (show riemannianEDist (𝓡 n) y y < ⊤ by rw [riemannianEDist_self]; simp)] with z hz hz'
      apply hy
      refine lt_of_le_of_lt riemannianEDist_triangle (ENNReal.add_lt_top.2 ⟨hz', ?_⟩)
      rw [riemannianEDist_comm]; exact hz
    have hu := IsClopen.eq_univ ⟨hcl, hop x⟩ ⟨x, show riemannianEDist (𝓡 n) x x < ⊤ by rw [riemannianEDist_self]; simp⟩
    exact (show y ∈ {y | riemannianEDist (𝓡 n) x y < ⊤} from hu ▸ mem_univ y).ne
  let e : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hed : ∀ x y : M, @edist M e.toPseudoEMetricSpace.toEDist x y = riemannianEDist (𝓡 n) x y := fun _ _ => rfl
  let d : MetricSpace M := EMetricSpace.toMetricSpace (α := M) (fun x y => by rw [hed]; exact hfin x y)
  refine winds_of_metric d rfl fun x y => ?_
  obtain ⟨f, hf, hp⟩ := h x y
  refine ⟨⟨f.toEquiv, fun a b => ?_⟩, hf⟩
  change riemannianEDist (𝓡 n) (f a) (f b) = riemannianEDist (𝓡 n) a b
  refine le_antisymm (edist_le g hp a b) ?_
  have := edist_le g (pres_symm hp) (f a) (f b)
  simpa using this

end
end MO410547

end

/-! ## Quaternions -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

def mkq (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩
@[simp] theorem mkq_re (a b c d : ℝ) : (mkq a b c d).re = a := rfl
@[simp] theorem mkq_imI (a b c d : ℝ) : (mkq a b c d).imI = b := rfl
@[simp] theorem mkq_imJ (a b c d : ℝ) : (mkq a b c d).imJ = c := rfl
@[simp] theorem mkq_imK (a b c d : ℝ) : (mkq a b c d).imK = d := rfl

theorem star_sm (r : ℝ) (q : ℍ[ℝ]) : star (r • q) = r • star q := by apply Quaternion.ext <;> simp

/-- Conjugation as a continuous linear map. -/
noncomputable def stL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => star v
      map_add' := fun a b => star_add a b
      map_smul' := fun a b => star_sm a b }

theorem star_contDiff : ContDiff ℝ ∞ fun q : ℍ[ℝ] => star q := stL.contDiff

/-- Imaginary quaternion attached to a vector. -/
noncomputable def J : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mkq 0 (v 0) (v 1) (v 2)
      map_add' := fun a b => by apply Quaternion.ext <;> simp
      map_smul' := fun a b => by ext <;> simp }

theorem J_apply (v : EuclideanSpace ℝ (Fin 3)) : J v = mkq 0 (v 0) (v 1) (v 2) := rfl

/-- The imaginary part as a vector. -/
noncomputable def Im : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 ![q.imI, q.imJ, q.imK]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

theorem Im_apply (q : ℍ[ℝ]) : Im q = WithLp.toLp 2 ![q.imI, q.imJ, q.imK] := rfl

theorem J_Im {q : ℍ[ℝ]} (h : q.re = 0) : J (Im q) = q := by
  rw [J_apply, Im_apply];  apply Quaternion.ext <;> simp [h]

theorem J_mul_self (v : EuclideanSpace ℝ (Fin 3)) : J v * J v = ((-(‖v‖ ^ 2) : ℝ) : ℍ[ℝ]) := by
  have h2 := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [h2, J_apply]
  apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    mkq_re, mkq_imI, mkq_imJ, mkq_imK, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe] <;> ring

theorem star_J (v : EuclideanSpace ℝ (Fin 3)) : star (J v) = -J v := by
  rw [J_apply];  apply Quaternion.ext <;> simp

theorem norm_J (v : EuclideanSpace ℝ (Fin 3)) : ‖J v‖ = ‖v‖ := by
  have h := Quaternion.normSq_eq_norm_mul_self (J v)
  have h2 := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_three] at h2
  rw [Quaternion.normSq_def', J_apply] at h
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h2, sq, J_apply, ← h]
  simp only [mkq_re, mkq_imI, mkq_imJ, mkq_imK]
  ring

/-- Unit imaginary quaternion in the direction of `v`. -/
noncomputable def hat (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := ‖v‖⁻¹ • J v

theorem hat_mul_self {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) : hat v * hat v = -1 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [hat, smul_mul_smul_comm, J_mul_self, ← Quaternion.coe_smul]
  have : (‖v‖⁻¹ * ‖v‖⁻¹) • (-(‖v‖ ^ 2)) = (-1 : ℝ) := by rw [smul_eq_mul]; field_simp
  rw [this]; simp

theorem star_hat (v : EuclideanSpace ℝ (Fin 3)) : star (hat v) = -hat v := by
  rw [hat, star_sm, star_J]; simp

theorem hat_smul {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 3)) : hat (c • v) = hat v := by
  rw [hat, hat, norm_smul, map_smul, smul_smul, Real.norm_of_nonneg hc.le]
  congr 1
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · have := norm_ne_zero_iff.2 h; field_simp

theorem hat_contDiffAt {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) : ContDiffAt ℝ ∞ hat v :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul J.contDiff.contDiffAt

/-- `cos 2πs + sin 2πs · q`. -/
noncomputable def ex (q : ℍ[ℝ]) (s : ℝ) : ℍ[ℝ] := Real.cos (2 * Real.pi * s) • (1 : ℍ[ℝ]) + Real.sin (2 * Real.pi * s) • q

theorem ex_add {q : ℍ[ℝ]} (h : q * q = -1) (s t : ℝ) : ex q (s + t) = ex q s * ex q t := by
  simp only [ex, mul_add, add_mul, smul_mul_smul_comm, h, one_mul, mul_one, Real.cos_add, Real.sin_add]
  module

theorem ex_int (q : ℍ[ℝ]) (n : ℤ) : ex q n = 1 := by
  have e : 2 * Real.pi * n = n * (2 * Real.pi) := by ring
  rw [ex, e, Real.cos_int_mul_two_pi]
  have : Real.sin (n * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (2 * n); push_cast at this; rw [← this]; ring_nf
  rw [this]; simp

theorem ex_zero (q : ℍ[ℝ]) : ex q 0 = 1 := by simpa using ex_int q 0

theorem ex_comm {R q q' : ℍ[ℝ]} (h : R * q = q' * R) (s : ℝ) : R * ex q s = ex q' s * R := by
  simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h, mul_one, one_mul]

theorem ex_norm {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) (s : ℝ) : ‖ex (hat v) s‖ = 1 := by
  have h1 : ex (hat v) s * star (ex (hat v) s) = 1 := by
    have : star (ex (hat v) s) = ex (hat v) (-s) := by
      simp only [ex, star_add, star_sm, star_one, star_hat, mul_neg, Real.cos_neg, Real.sin_neg]; simp
    rw [this, ← ex_add (hat_mul_self h), add_neg_cancel, ex_zero]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg (ex (hat v) s)]

theorem ex_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) (s : ℝ) : ex (hat v) s ≠ 0 := by
  rw [← norm_ne_zero_iff, ex_norm h]; exact one_ne_zero

theorem ex_contDiff : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℝ => ex p.1 p.2 := by unfold ex; fun_prop

/-- Rotation (and scaling) of vectors by a quaternion. -/
noncomputable def rot (k : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := Im (k * J v * star k)

theorem J_rot (k : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) : J (rot k v) = k * J v * star k := by
  refine J_Im ?_
  rw [J_apply]; simp; ring

theorem J_inj : Function.Injective J := by
  intro a b h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  ext i; fin_cases i
  exacts [h1, h2, h3]

theorem rot_mul (k k' : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) : rot (k * k') v = rot k (rot k' v) := by
  apply J_inj; simp only [J_rot, star_mul]; noncomm_ring

theorem rot_one (v : EuclideanSpace ℝ (Fin 3)) : rot 1 v = v := by apply J_inj; simp [J_rot]

theorem rot_smul (k : ℍ[ℝ]) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : rot k (c • v) = c • rot k v := by
  apply J_inj; simp [J_rot]

theorem norm_rot (k : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) : ‖rot k v‖ = ‖k‖ ^ 2 * ‖v‖ := by
  rw [← norm_J, J_rot, norm_mul, norm_mul, norm_star, norm_J]; ring

theorem rot_ne_zero {k : ℍ[ℝ]} {v : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) (hv : v ≠ 0) : rot k v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_rot]
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hk)) (norm_ne_zero_iff.2 hv)

theorem star_mul_self' (k : ℍ[ℝ]) : star k * k = ((‖k‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

theorem hat_rot {k : ℍ[ℝ]} (hk : k ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) : k * hat v = hat (rot k v) * k := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  rw [hat, hat, J_rot, norm_rot, smul_mul_assoc, mul_assoc, star_mul_self', mul_smul_comm]
  rw [← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, smul_smul, mul_inv]
  congr 1
  field_simp

theorem rot_contDiff : ContDiff ℝ ∞ fun p : ℍ[ℝ] × EuclideanSpace ℝ (Fin 3) => rot p.1 p.2 := by
  unfold rot
  have h1 : ContDiff ℝ ∞ fun p : ℍ[ℝ] × EuclideanSpace ℝ (Fin 3) => star p.1 := by
    exact star_contDiff.comp contDiff_fst
  fun_prop

/-- Two directions that are not opposite are exchanged by an explicit quaternion. -/
theorem half_comm {q q' : ℍ[ℝ]} (h : q * q = -1) (h' : q' * q' = -1) : (1 - q' * q) * q = q' * (1 - q' * q) := by
  have e1 : (1 - q' * q) * q = q - q' * (q * q) := by noncomm_ring
  have e2 : q' * (1 - q' * q) = q' - (q' * q') * q := by noncomm_ring
  rw [e1, e2, h, h']; noncomm_ring

end MO410547

end

/-! ## The covering space and the lattice acting on it -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

abbrev PP := ℝ × ℝ × V3 × ℍ[ℝ]

/-- The open set covering the example. -/
def OS : Set PP := {a | a.2.2.1 ≠ 0 ∧ a.2.2.2 ≠ 0}

theorem OS_open : IsOpen OS :=
  (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)

abbrev OO := ↥OS
abbrev Z4 := ℤ × ℤ × ℤ × ℤ
abbrev GG := Multiplicative Z4

noncomputable def sigP (g : Z4) (a : PP) : PP :=
  (a.1 + g.1, a.2.1 + g.2.1, (4:ℝ) ^ g.2.2.1 • a.2.2.1, (4:ℝ) ^ g.2.2.2 • (ex (hat a.2.2.1) (g.1 * a.2.1) * a.2.2.2))

theorem p4 (n : ℤ) : (0:ℝ) < 4 ^ n := zpow_pos (by norm_num) n

theorem sigP_mem (g : Z4) {a : PP} (h : a ∈ OS) : sigP g a ∈ OS :=
  ⟨smul_ne_zero (p4 _).ne' h.1, smul_ne_zero (p4 _).ne' (mul_ne_zero (ex_ne_zero h.1 _) h.2)⟩

theorem sigP_zero (a : PP) : sigP 0 a = a := by
  simp [sigP, ex_zero]

theorem sigP_add (g g' : Z4) {a : PP} (h : a ∈ OS) : sigP (g + g') a = sigP g (sigP g' a) := by
  have h4 : (4:ℝ) ≠ 0 := by norm_num
  have hh := hat_mul_self h.1
  have e : ex (hat a.2.2.1) (((g.1 + g'.1 : ℤ) : ℝ) * a.2.1) = ex (hat a.2.2.1) (g.1 * (a.2.1 + g'.2.1)) *
      ex (hat a.2.2.1) (g'.1 * a.2.1) := by
    rw [← ex_add hh, show (((g.1 + g'.1 : ℤ) : ℝ) * a.2.1) = (g.1 * (a.2.1 + g'.2.1) + g'.1 * a.2.1) +
      ((-(g.1 * g'.2.1) : ℤ) : ℝ) by push_cast; ring, ex_add hh _ ((_ : ℤ) : ℝ), ex_int, mul_one]
  simp only [sigP, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
  refine ⟨by push_cast; ring, by push_cast; ring, ?_, ?_⟩
  · rw [zpow_add₀ h4, smul_smul]
  · rw [e, hat_smul (p4 _), zpow_add₀ h4, mul_smul_comm, smul_smul, mul_assoc]

noncomputable instance actGG : MulAction GG OO where
  smul g a := ⟨sigP g.toAdd a.1, sigP_mem _ a.2⟩
  one_smul a := Subtype.ext (sigP_zero a.1)
  mul_smul g g' a := Subtype.ext (sigP_add g.toAdd g'.toAdd a.2)

theorem act_val (g : GG) (a : OO) : (g • a).1 = sigP g.toAdd a.1 := rfl

theorem hat_cont : Continuous fun a : OO => hat a.1.2.2.1 := by
  rw [continuous_iff_continuousAt]
  intro a
  exact (hat_contDiffAt a.2.1).continuousAt.comp (f := fun a : OO => a.1.2.2.1) (by fun_prop)

theorem ex_cont {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]} {s : X → ℝ} (hf : Continuous f) (hs : Continuous s) :
    Continuous fun x => ex (f x) (s x) := by unfold ex; fun_prop

instance contGG : ContinuousConstSMul GG OO where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    unfold sigP
    have := ex_cont hat_cont (show Continuous fun a : OO => ((g.toAdd.1 : ℝ) * a.1.2.1) by fun_prop)
    fun_prop

/-- Four coordinates in which the group acts by translations. -/
noncomputable def cd (a : OO) (i : Fin 4) : ℝ := ![a.1.1, a.1.2.1, Real.logb 4 ‖a.1.2.2.1‖, Real.logb 4 ‖a.1.2.2.2‖] i

def ent (g : GG) (i : Fin 4) : ℤ := ![g.toAdd.1, g.toAdd.2.1, g.toAdd.2.2.1, g.toAdd.2.2.2] i

theorem cd_act (g : GG) (a : OO) (i : Fin 4) : cd (g • a) i = cd a i + ent g i := by
  have h1 := norm_ne_zero_iff.2 a.2.1
  have h2 := norm_ne_zero_iff.2 a.2.2
  have hz : ∀ n : ℤ, Real.logb 4 ((4:ℝ) ^ n) = n := by
    intro n
    have : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.logb, Real.log_zpow]; field_simp
  have hl : ∀ (n : ℤ) (r : ℝ), r ≠ 0 → Real.logb 4 (4 ^ n * r) = Real.logb 4 r + n := by
    intro n r hr
    rw [Real.logb_mul (p4 n).ne' hr, hz]; ring
  fin_cases i
  · rfl
  · rfl
  · show Real.logb 4 ‖(4:ℝ) ^ g.toAdd.2.2.1 • a.1.2.2.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (p4 _).le, hl _ _ h1]; rfl
  · show Real.logb 4 ‖(4:ℝ) ^ g.toAdd.2.2.2 • (ex (hat a.1.2.2.1) (g.toAdd.1 * a.1.2.1) * a.1.2.2.2)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (p4 _).le, norm_mul, ex_norm a.2.1, one_mul, hl _ _ h2]; rfl

theorem cd_cont (i : Fin 4) : Continuous fun a => cd a i := by
  fin_cases i
  · show Continuous fun a : OO => a.1.1
    fun_prop
  · show Continuous fun a : OO => a.1.2.1
    fun_prop
  · show Continuous fun a : OO => Real.logb 4 ‖a.1.2.2.1‖
    exact (show Continuous fun a : OO => ‖a.1.2.2.1‖ by fun_prop).logb (fun a => norm_ne_zero_iff.2 a.2.1)
  · show Continuous fun a : OO => Real.logb 4 ‖a.1.2.2.2‖
    exact (show Continuous fun a : OO => ‖a.1.2.2.2‖ by fun_prop).logb (fun a => norm_ne_zero_iff.2 a.2.2)

theorem ent_inj {g g' : GG} (h : ∀ i, ent g i = ent g' i) : g = g' := by
  apply Multiplicative.toAdd.injective
  exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

theorem act_free {g : GG} {a : OO} (h : g • a = a) : g = 1 := by
  apply ent_inj
  intro i
  have := cd_act g a i
  rw [h] at this
  have h0 : (ent g i : ℝ) = 0 := by linarith
  have h1 : ent (1 : GG) i = 0 := by fin_cases i <;> rfl
  rw [h1]; exact_mod_cast h0

instance pdGG : ProperlyDiscontinuousSMul GG OO where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have hb : ∀ {K : Set OO}, IsCompact K → ∃ B : ℝ, ∀ a ∈ K, ∀ i, |cd a i| ≤ B := by
      intro K hK
      have hc : Continuous fun a : OO => cd a := continuous_pi cd_cont
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨B, fun a ha i => (norm_le_pi_norm (cd a) i).trans (hB a ha)⟩
    obtain ⟨B, hB⟩ := hb hK
    obtain ⟨C, hC⟩ := hb hL
    obtain ⟨N, hN⟩ := exists_nat_ge (B + C)
    have hfin : (Set.pi univ fun _ : Fin 4 => Icc (-(N:ℤ)) N).Finite := Set.Finite.pi fun _ => finite_Icc _ _
    refine Set.Finite.of_finite_image (f := ent) (hfin.subset ?_) (fun g _ g' _ h => ent_inj (congrFun h))
    rintro _ ⟨g, hg, rfl⟩ i -
    obtain ⟨_, ⟨a, ha, rfl⟩, hb⟩ := hg
    have h1 := cd_act g a i
    have h2 := abs_le.1 (hB a ha i)
    have h3 := abs_le.1 (hC _ hb i)
    simp only at h3
    rw [h1] at h3
    constructor
    · have : (-(N:ℝ)) ≤ ent g i := by linarith [h2.1, h2.2, h3.1, h3.2]
      exact_mod_cast this
    · have : (ent g i : ℝ) ≤ N := by linarith [h2.1, h2.2, h3.1, h3.2]
      exact_mod_cast this

end MO410547

end

/-! ## Nearby points and equivariant interpolation -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

noncomputable def vt (t : ℝ) (a b : PP) : V3 := a.2.2.1 + t • (b.2.2.1 - a.2.2.1)
noncomputable def rt (t : ℝ) (a b : PP) : ℍ[ℝ] := 1 - hat (vt t a b) * hat a.2.2.1
noncomputable def bt (t : ℝ) (a b : PP) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (rt t a b * ex (hat a.2.2.1) (t * (b.2.1 - a.2.1) * a.1) * a.2.2.2)
noncomputable def kk (a b : PP) : ℍ[ℝ] := (bt 1 a b)⁻¹ * b.2.2.2

/-- The path from `a` to `b`. -/
noncomputable def kap (t : ℝ) (a b : PP) : PP :=
  (a.1 + t * (b.1 - a.1), a.2.1 + t * (b.2.1 - a.2.1), vt t a b, bt t a b * (1 + t • (kk a b - 1)))

/-- The nearness relation. -/
def NN (a b : PP) : Prop :=
  |b.1 - a.1| < 1 / 4 ∧ |b.2.1 - a.2.1| < 1 / 4 ∧ ‖b.2.2.1 - a.2.2.1‖ < ‖a.2.2.1‖ / 2 ∧
    ‖b.2.2.2 - bt 1 a b‖ < ‖bt 1 a b‖ / 2

theorem J_mul_re (a b : V3) : (J a * J b).re = -inner ℝ a b := by
  rw [J_apply, J_apply, Quaternion.re_mul, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [mkq_re, mkq_imI, mkq_imJ, mkq_imK, RCLike.inner_apply, conj_trivial]
  ring

theorem vt_inner {a b : PP} (hv : ‖b.2.2.1 - a.2.2.1‖ < ‖a.2.2.1‖ / 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 < inner ℝ (vt t a b) a.2.2.1 := by
  rw [vt, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 := abs_le.1 (abs_real_inner_le_norm (b.2.2.1 - a.2.2.1) a.2.2.1)
  have h0 := norm_nonneg (b.2.2.1 - a.2.2.1)
  have h2 : ‖b.2.2.1 - a.2.2.1‖ * ‖a.2.2.1‖ ≤ ‖a.2.2.1‖ / 2 * ‖a.2.2.1‖ := by gcongr
  have h3 : 0 < ‖a.2.2.1‖ := by linarith
  have h4 : 0 < ‖a.2.2.1‖ * ‖a.2.2.1‖ := by positivity
  simp only [conj_trivial]
  have h5 : -(‖a.2.2.1‖ / 2 * ‖a.2.2.1‖) ≤ inner ℝ (b.2.2.1 - a.2.2.1) a.2.2.1 := by linarith [h1.1]
  have h6 : t * -(‖a.2.2.1‖ / 2 * ‖a.2.2.1‖) ≤ t * inner ℝ (b.2.2.1 - a.2.2.1) a.2.2.1 :=
    mul_le_mul_of_nonneg_left h5 ht.1
  nlinarith [ht.1, ht.2]

theorem vt_ne {a b : PP} (hv : ‖b.2.2.1 - a.2.2.1‖ < ‖a.2.2.1‖ / 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    vt t a b ≠ 0 := by
  intro h
  have := vt_inner hv ht
  rw [h, inner_zero_left] at this
  exact lt_irrefl _ this

theorem rt_ne {a b : PP} (ha : a ∈ OS) (hv : ‖b.2.2.1 - a.2.2.1‖ < ‖a.2.2.1‖ / 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    rt t a b ≠ 0 := by
  intro h
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 : (hat (vt t a b) * hat a.2.2.1).re = ‖vt t a b‖⁻¹ * ‖a.2.2.1‖⁻¹ * -inner ℝ (vt t a b) a.2.2.1 := by
    rw [hat, hat, smul_mul_smul_comm, Quaternion.re_smul, J_mul_re]; rfl
  have h3 : (1 : ℍ[ℝ]).re - (hat (vt t a b) * hat a.2.2.1).re = 0 := h1
  rw [h2, Quaternion.re_one] at h3
  have h4 := vt_inner hv ht
  have h5 := norm_pos_iff.2 (vt_ne hv ht)
  have h6 := norm_pos_iff.2 ha.1
  have h7 : 0 < ‖vt t a b‖⁻¹ * ‖a.2.2.1‖⁻¹ * inner ℝ (vt t a b) a.2.2.1 := by positivity
  linarith

theorem bt_ne {a b : PP} (ha : a ∈ OS) (hv : ‖b.2.2.1 - a.2.2.1‖ < ‖a.2.2.1‖ / 2) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    bt t a b ≠ 0 :=
  smul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (rt_ne ha hv ht) (ex_ne_zero ha.1 _)) ha.2)

theorem kap_mem {a b : PP} (ha : a ∈ OS) (h : NN a b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : kap t a b ∈ OS := by
  refine ⟨vt_ne h.2.2.1 ht, mul_ne_zero (bt_ne ha h.2.2.1 ht) ?_⟩
  have hb := bt_ne ha h.2.2.1 (t := 1) (by simp)
  have h1 : ‖kk a b - 1‖ < 1 / 2 := by
    have : kk a b - 1 = (bt 1 a b)⁻¹ * (b.2.2.2 - bt 1 a b) := by rw [kk, mul_sub, inv_mul_cancel₀ hb]
    rw [this, norm_mul, norm_inv, inv_mul_eq_div, div_lt_iff₀ (norm_pos_iff.2 hb)]
    linarith [h.2.2.2]
  intro h2
  have h3 : ‖t • (kk a b - 1)‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h2, norm_neg, norm_one]
  rw [norm_smul, Real.norm_of_nonneg ht.1] at h3
  nlinarith [ht.2, ht.1, norm_nonneg (kk a b - 1)]

theorem kap_zero {a b : PP} (ha : a ∈ OS) : kap 0 a b = a := by
  have h1 : vt 0 a b = a.2.2.1 := by simp [vt]
  have h2 : bt 0 a b = a.2.2.2 := by
    rw [bt, rt, h1, hat_mul_self ha.1]
    simp only [zero_mul, ex_zero, mul_one]
    rw [show (1 : ℍ[ℝ]) - -1 = (2:ℝ) • 1 by rw [sub_neg_eq_add, two_smul], smul_mul_assoc, smul_smul]
    simp
  simp [kap, h1, h2]

theorem kap_one {a b : PP} (ha : a ∈ OS) (h : NN a b) : kap 1 a b = b := by
  have hb := bt_ne ha h.2.2.1 (t := 1) (by simp)
  have h1 : vt 1 a b = b.2.2.1 := by simp [vt]
  simp only [kap, h1, one_mul, one_smul, add_sub_cancel, kk, mul_inv_cancel_left₀ hb]

theorem vt_sig (g : Z4) (a b : PP) (t : ℝ) : vt t (sigP g a) (sigP g b) = (4:ℝ) ^ g.2.2.1 • vt t a b := by
  simp only [vt, sigP]; module

theorem bt_sig (g : Z4) {a b : PP} (ha : a ∈ OS) {t : ℝ} (hv : vt t a b ≠ 0) :
    bt t (sigP g a) (sigP g b) =
      (4:ℝ) ^ g.2.2.2 • (ex (hat (vt t a b)) (g.1 * (a.2.1 + t * (b.2.1 - a.2.1))) * bt t a b) := by
  have hr : rt t (sigP g a) (sigP g b) = rt t a b := by
    rw [rt, vt_sig, hat_smul (p4 _)]
    simp only [sigP, hat_smul (p4 _)]; rfl
  have hq : hat (sigP g a).2.2.1 = hat a.2.2.1 := by simp only [sigP, hat_smul (p4 _)]
  have hc : rt t a b * hat a.2.2.1 = hat (vt t a b) * rt t a b := half_comm (hat_mul_self ha.1) (hat_mul_self hv)
  have he : ex (hat a.2.2.1) (t * ((sigP g b).2.1 - (sigP g a).2.1) * (sigP g a).1) * ex (hat a.2.2.1) (g.1 * a.2.1) =
      ex (hat a.2.2.1) (g.1 * (a.2.1 + t * (b.2.1 - a.2.1))) * ex (hat a.2.2.1) (t * (b.2.1 - a.2.1) * a.1) := by
    rw [← ex_add (hat_mul_self ha.1), ← ex_add (hat_mul_self ha.1)]
    congr 1; simp only [sigP]; ring
  rw [bt, bt, hr, hq]
  have hw : (sigP g a).2.2.2 = (4:ℝ) ^ g.2.2.2 • (ex (hat a.2.2.1) (g.1 * a.2.1) * a.2.2.2) := rfl
  rw [hw, mul_smul_comm, mul_smul_comm, smul_comm]
  congr 2
  rw [mul_assoc, ← mul_assoc (ex _ _) (ex _ _), he, ← mul_assoc, ← mul_assoc, ex_comm hc]
  simp only [mul_assoc]

theorem kk_sig (g : Z4) {a b : PP} (ha : a ∈ OS) (hb : b ∈ OS) : kk (sigP g a) (sigP g b) = kk a b := by
  have h1 : vt 1 a b = b.2.2.1 := by simp [vt]
  have hv : vt 1 a b ≠ 0 := h1 ▸ hb.1
  rw [kk, bt_sig g ha hv, kk, h1]
  have e : a.2.1 + 1 * (b.2.1 - a.2.1) = b.2.1 := by ring
  rw [e]
  have hw : (sigP g b).2.2.2 = (4:ℝ) ^ g.2.2.2 • (ex (hat b.2.2.1) (g.1 * b.2.1) * b.2.2.2) := rfl
  rw [hw, smul_inv₀, smul_mul_smul_comm, inv_mul_cancel₀ (p4 _).ne', one_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ (ex_ne_zero hb.1 _)]

theorem kap_sig (g : Z4) {a b : PP} (ha : a ∈ OS) (hb : b ∈ OS) {t : ℝ} (hv : vt t a b ≠ 0) :
    kap t (sigP g a) (sigP g b) = sigP g (kap t a b) := by
  unfold kap
  rw [vt_sig, bt_sig g ha hv, kk_sig g ha hb]
  simp only [sigP, Prod.mk.injEq]
  refine ⟨by ring, by ring, trivial, ?_⟩
  rw [smul_mul_assoc, mul_assoc]

theorem NN_sig (g : Z4) {a b : PP} (ha : a ∈ OS) (hb : b ∈ OS) (h : NN a b) : NN (sigP g a) (sigP g b) := by
  have h1 : vt 1 a b = b.2.2.1 := by simp [vt]
  have hv : vt 1 a b ≠ 0 := h1 ▸ hb.1
  have hbt := bt_sig g ha hv
  have e : a.2.1 + 1 * (b.2.1 - a.2.1) = b.2.1 := by ring
  rw [h1, e] at hbt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sigP] using h.1
  · simpa [sigP] using h.2.1
  · simp only [sigP]
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (p4 _).le, mul_div_assoc]
    exact mul_lt_mul_of_pos_left h.2.2.1 (p4 _)
  · rw [hbt]
    simp only [sigP]
    rw [← smul_sub, ← mul_sub, norm_smul, norm_smul, norm_mul, norm_mul, ex_norm hb.1, one_mul, one_mul,
      Real.norm_of_nonneg (p4 _).le, mul_div_assoc]
    exact mul_lt_mul_of_pos_left h.2.2.2 (p4 _)

theorem zpow_one_of_lt {n : ℤ} {r c : ℝ} (hc : 0 < c) (h1 : c / 2 < r) (h2 : r < 3 * c / 2)
    (h3 : c / 2 < 4 ^ n * r) (h4 : 4 ^ n * r < 3 * c / 2) : n = 0 := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have : (4:ℝ) ^ n ≤ 4 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    nlinarith
  · have : (4:ℝ) ^ (1 : ℤ) ≤ 4 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    nlinarith

theorem norm_near {E : Type*} [NormedAddCommGroup E] {a b : E} (h : ‖b - a‖ < ‖a‖ / 2) :
    ‖a‖ / 2 < ‖b‖ ∧ ‖b‖ < 3 * ‖a‖ / 2 := by
  have h1 := norm_sub_norm_le a b
  have h2 := norm_sub_norm_le b a
  rw [norm_sub_rev] at h1
  constructor <;> linarith

theorem NN_unique {a b : PP} (g : Z4) (ha : a ∈ OS) (hb : b ∈ OS) (h : NN a b) (h' : NN a (sigP g b)) : g = 0 := by
  have small : ∀ (n : ℤ) (r s : ℝ), |r - s| < 1 / 4 → |r + n - s| < 1 / 4 → n = 0 := by
    intro n r s h1 h2
    rw [abs_lt] at h1 h2
    have h3 : (n : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < n := by linarith
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  obtain ⟨m, n, j, k⟩ := g
  obtain rfl := small m _ _ h.1 h'.1
  obtain rfl := small n _ _ h.2.1 h'.2.1
  have hj : j = 0 := by
    have h1 := norm_near h.2.2.1
    have h2 := norm_near h'.2.2.1
    simp only [sigP, norm_smul, Real.norm_of_nonneg (p4 _).le] at h2
    exact zpow_one_of_lt (norm_pos_iff.2 ha.1) h1.1 h1.2 h2.1 h2.2
  subst hj
  have e : bt 1 a (sigP (0, 0, 0, k) b) = bt 1 a b := by simp [bt, rt, vt, sigP]
  have hk : k = 0 := by
    have h1 := norm_near h.2.2.2
    have h2 := h'.2.2.2
    rw [e] at h2
    have h2 := norm_near h2
    simp only [sigP, norm_smul, Real.norm_of_nonneg (p4 _).le, Int.cast_zero, zero_mul, ex_zero, one_mul] at h2
    have hb1 : vt 1 a b ≠ 0 := by simpa [vt] using hb.1
    exact zpow_one_of_lt (norm_pos_iff.2 (bt_ne ha h.2.2.1 (by simp))) h1.1 h1.2 h2.1 h2.2
  subst hk
  rfl

section cont
variable {X : Type*} [TopologicalSpace X] {f g : X → PP} {s : X → ℝ}

theorem hat_comp {v : X → V3} (hv : Continuous v) (h : ∀ x, v x ≠ 0) : Continuous fun x => hat (v x) :=
  continuous_iff_continuousAt.2 fun x => (hat_contDiffAt (h x)).continuousAt.comp hv.continuousAt

theorem bt_cont (hf : Continuous f) (hg : Continuous g) (hs : Continuous s) (h1 : ∀ x, (f x).2.2.1 ≠ 0)
    (h2 : ∀ x, vt (s x) (f x) (g x) ≠ 0) : Continuous fun x => bt (s x) (f x) (g x) := by
  have a1 := hat_comp (v := fun x => (f x).2.2.1) (by fun_prop) h1
  have a2 := hat_comp (v := fun x => vt (s x) (f x) (g x)) (by unfold vt; fun_prop) h2
  have a3 := ex_cont a1 (show Continuous fun x => s x * ((g x).2.1 - (f x).2.1) * (f x).1 by fun_prop)
  unfold bt rt
  fun_prop

theorem kap_cont (hf : Continuous f) (hg : Continuous g) (hs : Continuous s) (h1 : ∀ x, f x ∈ OS)
    (hN : ∀ x, NN (f x) (g x)) (h01 : ∀ x, s x ∈ Icc (0:ℝ) 1) : Continuous fun x => kap (s x) (f x) (g x) := by
  have b1 := bt_cont hf hg hs (fun x => (h1 x).1) (fun x => vt_ne (hN x).2.2.1 (h01 x))
  have b2 := (bt_cont hf hg (s := fun _ => 1) continuous_const (fun x => (h1 x).1)
    (fun x => vt_ne (hN x).2.2.1 (by simp))).inv₀ (fun x => bt_ne (h1 x) (hN x).2.2.1 (by simp))
  unfold kap kk
  have b3 : Continuous fun x => vt (s x) (f x) (g x) := by unfold vt; fun_prop
  exact Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) (b3.prodMk
    (b1.mul (continuous_const.add (hs.smul ((b2.mul (by fun_prop)).sub continuous_const))))))

end cont

theorem NN_open : IsOpen {p : OO × OO | NN p.1.1 p.2.1} := by
  have b1 : Continuous fun p : OO × OO => bt 1 p.1.1 p.2.1 :=
    bt_cont (f := fun p : OO × OO => p.1.1) (g := fun p => p.2.1) (s := fun _ => 1) (by fun_prop) (by fun_prop)
      continuous_const (fun p => p.1.2.1) (fun p => by simpa [vt] using p.2.2.1)
  have c1 : IsOpen {p : OO × OO | |p.2.1.1 - p.1.1.1| < 1 / 4} := isOpen_lt (by fun_prop) (by fun_prop)
  have c2 : IsOpen {p : OO × OO | |p.2.1.2.1 - p.1.1.2.1| < 1 / 4} := isOpen_lt (by fun_prop) (by fun_prop)
  have c3 : IsOpen {p : OO × OO | ‖p.2.1.2.2.1 - p.1.1.2.2.1‖ < ‖p.1.1.2.2.1‖ / 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have c4 : IsOpen {p : OO × OO | ‖p.2.1.2.2.2 - bt 1 p.1.1 p.2.1‖ < ‖bt 1 p.1.1 p.2.1‖ / 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact c1.inter (c2.inter (c3.inter c4))

theorem NN_refl {a : PP} (ha : a ∈ OS) : NN a a := by
  have h1 : bt 1 a a = a.2.2.2 := by
    have := congrArg (fun p : PP => p.2.2.2) (kap_zero (b := a) ha)
    have h2 : bt 1 a a = bt 0 a a := by simp [bt, rt, vt]
    simpa [kap, h2] using this
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simpa using ha.1
  · rw [h1]; simpa using ha.2

end MO410547

end

/-! ## The quotient, and lifts of small maps -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

/-- The example, as a topological space. -/
abbrev MM := MulAction.orbitRel.Quotient GG OO

noncomputable def pr (a : OO) : MM := Quotient.mk'' a

theorem pr_cont : Continuous pr := continuous_quotient_mk'
theorem pr_surj : Function.Surjective pr := Quotient.mk''_surjective
theorem pr_open : IsOpenMap pr := isOpenMap_quotient_mk'_mul (Γ := GG) (T := OO)
theorem pr_eq {a b : OO} : pr a = pr b ↔ ∃ g : GG, g • b = a := by
  rw [pr, pr, Quotient.eq'']; exact MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff
theorem pr_smul (g : GG) (a : OO) : pr (g • a) = pr a := pr_eq.2 ⟨g, rfl⟩

def near (a b : OO) : Prop := NN a.1 b.1

theorem near_refl (a : OO) : near a a := NN_refl a.2
theorem near_smul (g : GG) {a b : OO} (h : near a b) : near (g • a) (g • b) := NN_sig g.toAdd a.2 b.2 h
theorem near_unique {a b : OO} (g : GG) (h : near a b) (h' : near a (g • b)) : g = 1 :=
  Multiplicative.toAdd.injective (NN_unique g.toAdd a.2 b.2 h h')
theorem near_unique' {a b c : OO} (h : near a b) (h' : near a c) (e : pr b = pr c) : b = c := by
  obtain ⟨g, rfl⟩ := pr_eq.1 e
  rw [near_unique g h' h, one_smul]

/-- Nearness downstairs. -/
def UU : Set (MM × MM) := (fun p : OO × OO => (pr p.1, pr p.2)) '' {p | near p.1 p.2}

theorem UU_open : IsOpen UU := (pr_open.prodMap pr_open) _ NN_open
theorem UU_refl (m : MM) : (m, m) ∈ UU := by
  obtain ⟨a, rfl⟩ := pr_surj m
  exact ⟨(a, a), near_refl a, rfl⟩
theorem UU_lift {a : OO} {m : MM} (h : (pr a, m) ∈ UU) : ∃ b, near a b ∧ pr b = m := by
  obtain ⟨⟨a', b⟩, h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨g, rfl⟩ := pr_eq.1 h2.1
  exact ⟨g⁻¹ • b, by simpa using near_smul g⁻¹ h1, by rw [pr_smul, h2.2]⟩

/-- Small maps downstairs lift to equivariant maps upstairs. -/
theorem lift_small {e : MM → MM} (he : Continuous e) (h : ∀ m, (m, e m) ∈ UU) :
    ∃ F : C(OO, OO), (∀ a, near a (F a)) ∧ (∀ a, pr (F a) = e (pr a)) ∧ ∀ (g : GG) a, F (g • a) = g • F a := by
  choose F hF1 hF2 using fun a : OO => UU_lift (h (pr a))
  refine ⟨⟨F, ?_⟩, hF1, hF2, fun g a => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro a
    intro B hB
    obtain ⟨A, hA, B', hB', hAB⟩ := mem_nhds_prod_iff.1 (NN_open.mem_nhds (show (a, F a) ∈ {p : OO × OO | NN p.1.1 p.2.1} from hF1 a))
    have h1 : pr '' (B ∩ B') ∈ 𝓝 (e (pr a)) := hF2 a ▸ pr_open.image_mem_nhds (inter_mem hB hB')
    have h2 := (he.comp pr_cont).continuousAt.preimage_mem_nhds (x := a) h1
    rw [mem_map]
    filter_upwards [hA, h2] with x hx1 hx2
    obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ := hx2
    have : F x = b := near_unique' (hF1 x) (show NN x.1 b.1 from hAB (show (x, b) ∈ A ×ˢ B' from ⟨hx1, hb2⟩)) (by rw [hF2, hb3]; rfl)
    show F x ∈ B
    rw [this]; exact hb1
  · have e : pr (F (g • a)) = pr (g • F a) := by rw [hF2, pr_smul, pr_smul, hF2]
    exact near_unique' (hF1 _) (near_smul g (hF1 a)) e

/-- Equivariance. -/
def Eqv (F : C(OO, OO)) : Prop := ∀ (g : GG) a, F (g • a) = g • F a

/-- Near equivariant maps are homotopic through equivariant maps. -/
theorem homot_near {F G : C(OO, OO)} (hF : Eqv F) (hG : Eqv G) (h : ∀ a, near (F a) (G a)) :
    ContinuousMap.HomotopicWith F G Eqv := by
  have mem : ∀ (t : unitInterval) a, kap t (F a).1 (G a).1 ∈ OS := fun t a => kap_mem (F a).2 (h a) t.2
  have hc : Continuous fun p : unitInterval × OO => kap p.1 (F p.2).1 (G p.2).1 :=
    kap_cont (f := fun p : unitInterval × OO => (F p.2).1) (g := fun p => (G p.2).1) (s := fun p => p.1.1)
      (by fun_prop) (by fun_prop) (by fun_prop) (fun p => (F p.2).2) (fun p => h p.2) (fun p => p.1.2)
  refine ⟨⟨⟨⟨fun p => ⟨_, mem p.1 p.2⟩, hc.subtype_mk _⟩, ?_, ?_⟩, ?_⟩⟩
  · intro a; exact Subtype.ext (kap_zero (F a).2)
  · intro a; exact Subtype.ext (kap_one (F a).2 (h a))
  · intro t g a
    apply Subtype.ext
    show kap t (F (g • a)).1 (G (g • a)).1 = sigP g.toAdd (kap t (F a).1 (G a).1)
    rw [hF, hG]
    exact kap_sig g.toAdd (F a).2 (G a).2 (vt_ne (h a).2.2.1 t.2)

end MO410547

end

/-! ## The circle coordinate on the quotient -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

/-- The `x`-coordinate as a point on the unit circle. -/
noncomputable def ee (m : MM) : ℂ := Quotient.liftOn' m (fun a : OO => Complex.exp ((2 * Real.pi * a.1.1 : ℝ) * Complex.I)) (by
  intro a b h
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
  show Complex.exp ((2 * Real.pi * (b.1.1 + (g.toAdd.1 : ℤ)) : ℝ) * Complex.I) = _
  rw [show ((2 * Real.pi * (b.1.1 + (g.toAdd.1 : ℤ)) : ℝ) * Complex.I : ℂ) =
    (2 * Real.pi * b.1.1 : ℝ) * Complex.I + (g.toAdd.1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_periodic.int_mul _ _)

theorem ee_pr (a : OO) : ee (pr a) = Complex.exp ((2 * Real.pi * a.1.1 : ℝ) * Complex.I) := rfl

theorem ee_cont : Continuous ee :=
  Continuous.quotient_liftOn' (by fun_prop) _

theorem ee_ne (m : MM) : ee m ≠ 0 := by
  obtain ⟨a, rfl⟩ := pr_surj m
  rw [ee_pr]; exact Complex.exp_ne_zero _

noncomputable def dd (m m' : MM) : ℝ := Complex.arg (ee m' / ee m) / (2 * Real.pi)

theorem dd_pr {a b : OO} (h : |b.1.1 - a.1.1| < 1 / 4) : dd (pr a) (pr b) = b.1.1 - a.1.1 := by
  have hpi := Real.pi_pos
  rw [abs_lt] at h
  rw [dd, ee_pr, ee_pr, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I]
  · field_simp
  · constructor <;> nlinarith [h.1, h.2]

def VV : Set (MM × MM) := {p | 0 < (ee p.2 / ee p.1).re}

theorem VV_open : IsOpen VV := by
  have : Continuous fun p : MM × MM => ee p.2 / ee p.1 :=
    (ee_cont.comp continuous_snd).div (ee_cont.comp continuous_fst) (fun p => ee_ne _)
  exact isOpen_lt continuous_const (Complex.continuous_re.comp this)

theorem dd_contOn : ContinuousOn (fun p : MM × MM => dd p.1 p.2) VV := by
  have : Continuous fun p : MM × MM => ee p.2 / ee p.1 :=
    (ee_cont.comp continuous_snd).div (ee_cont.comp continuous_fst) (fun p => ee_ne _)
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  exact ((Complex.continuousAt_arg (Or.inl hp)).comp (f := fun p : MM × MM => ee p.2 / ee p.1) this.continuousAt).div_const _

theorem dd_add {a b c : MM} (h1 : (a, b) ∈ VV) (h2 : (b, c) ∈ VV) :
    dd a b + dd b c = Complex.arg (ee c / ee a) / (2 * Real.pi) := by
  have e : ee c / ee a = (ee b / ee a) * (ee c / ee b) := by
    have := ee_ne a; have := ee_ne b; field_simp
  have n1 : ee b / ee a ≠ 0 := div_ne_zero (ee_ne _) (ee_ne _)
  have n2 : ee c / ee b ≠ 0 := div_ne_zero (ee_ne _) (ee_ne _)
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h2))
  rw [e, Complex.arg_mul n1 n2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩, dd, dd]
  ring

noncomputable def pt (s u : ℝ) (v : S2) : OO :=
  ⟨(s, u, v.1, 1), by
    have := v.2
    rw [mem_sphere_zero_iff_norm] at this
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero), one_ne_zero⟩

noncomputable def v0 : S2 := ⟨sph 0 0, sph_mem 0 0⟩

theorem pt_cont : Continuous fun p : ℝ × ℝ × S2 => pt p.1 p.2.1 p.2.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop


theorem loop_per (s : ℝ) (n : ℤ) : pr (pt (s + n) 0 v0) = pr (pt s 0 v0) := by
  refine pr_eq.2 ⟨Multiplicative.ofAdd (n, 0, 0, 0), ?_⟩
  apply Subtype.ext
  show sigP (n, 0, 0, 0) (pt s 0 v0).1 = _
  simp [sigP, pt, ex_zero]

theorem loop_exists (W : Set (MM × MM)) (hW : IsOpen W) (hd : ∀ x, (x, x) ∈ W) :
    ∃ (N : ℕ) (m : ℕ → MM), m N = m 0 ∧ (∀ i, (m i, m (i + 1)) ∈ W) ∧
      ∑ i ∈ Finset.range N, dd (m i) (m (i + 1)) = 1 := by
  let l : ℝ → MM := fun s => pr (pt s 0 v0)
  have hl : Continuous l := pr_cont.comp (pt_cont.comp (f := fun s : ℝ => (s, (0:ℝ), v0)) (by fun_prop))
  have h1 := (isCompact_Icc (a := (0:ℝ)) (b := 1)).eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun h s => (l s, l (s + h)) ∈ W) (by
      intro s _
      have hc : Continuous fun z : ℝ × ℝ => (l z.2, l (z.2 + z.1)) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa using hd (l s))))
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ρ) 4)
  have hn4 : (4:ℝ) < n := (le_max_right _ _).trans_lt hn
  have hn0 : (0:ℝ) < n := by linarith
  have hnr : 1 / (n:ℝ) < ρ := by
    have := (le_max_left _ _).trans_lt hn
    rw [div_lt_iff₀ hρ] at this
    rw [div_lt_iff₀ hn0]; linarith
  have hstep : ∀ s : ℝ, (l s, l (s + 1 / n)) ∈ W := by
    intro s
    have h3 := h2 (y := 1 / n) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hnr) (Int.fract s)
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have e1 : l s = l (Int.fract s) := by
      show pr _ = pr _
      rw [← loop_per (Int.fract s) ⌊s⌋, Int.fract_add_floor]
    have e2 : l (s + 1 / n) = l (Int.fract s + 1 / n) := by
      show pr _ = pr _
      rw [← loop_per (Int.fract s + 1 / n) ⌊s⌋]
      congr 2
      have := Int.fract_add_floor s
      linarith
    rw [e1, e2]; exact h3
  refine ⟨n, fun i => l (i / n), ?_, ?_, ?_⟩
  · show l ((n:ℝ) / n) = l (((0:ℕ):ℝ) / n)
    rw [div_self hn0.ne']
    have := loop_per 0 1
    simp only [Int.cast_one, zero_add] at this
    simpa using this
  · intro i
    have := hstep (i / n)
    rwa [← add_div, show ((i:ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring] at this
  · have : ∀ i : ℕ, dd (l (i / n)) (l ((i + 1 : ℕ) / n)) = 1 / n := by
      intro i
      have e : (((i + 1 : ℕ) : ℝ) / n) - i / n = 1 / n := by push_cast; ring
      show dd (pr _) (pr _) = _
      rw [dd_pr]
      · exact e
      · show |((i + 1 : ℕ) : ℝ) / n - i / n| < 1 / 4
        rw [e, abs_of_pos (by positivity), div_lt_div_iff₀ hn0 (by norm_num)]; linarith
    simp only [this]
    simp; field_simp

end MO410547

end

/-! ## The quotient has no homogeneous metric -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

/-- The action of a group element as a continuous map. -/
noncomputable def smC (g : GG) : C(OO, OO) := ⟨fun a => g • a, continuous_const_smul g⟩

theorem smC_eqv (g : GG) : Eqv (smC g) := by
  intro h a
  show g • h • a = h • g • a
  rw [← mul_smul, ← mul_smul, mul_comm]

theorem iter_eqv {F : C(OO, OO)} (hF : Eqv F) (k : ℕ) : ∃ G : C(OO, OO), (∀ a, G a = F^[k] a) ∧ Eqv G := by
  induction k with
  | zero => exact ⟨ContinuousMap.id _, fun _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨G, h1, h2⟩ := ih
    refine ⟨F.comp G, fun a => ?_, fun g a => ?_⟩
    · rw [Function.iterate_succ_apply', ← h1]; rfl
    · show F (G (g • a)) = g • F (G a)
      rw [h2, hF]

theorem coords_ne {w : ℍ[ℝ]} (h : w ≠ 0) : (![w.re, w.imI, w.imJ, w.imK] : R4) ≠ 0 := by
  intro h0
  apply h
  have := fun i => congrFun h0 i
  have h1 : w.re = 0 := this 0
  have h2 : w.imI = 0 := this 1
  have h3 : w.imJ = 0 := this 2
  have h4 : w.imK = 0 := this 3
  apply Quaternion.ext <;> simp [h1, h2, h3, h4]

/-- The identity cannot be deformed equivariantly to a group element that moves the first coordinate. -/
theorem no_equiv_homotopy {g : GG} (hm : g.toAdd.1 ≠ 0) :
    ¬ ContinuousMap.HomotopicWith (ContinuousMap.id OO) (smC g) Eqv := by
  rintro ⟨H⟩
  let w : Icc (0:ℝ) 1 × ℝ × S2 → ℍ[ℝ] := fun p => (H (p.1, pt 0 p.2.1 p.2.2)).1.2.2.2
  have hwc : Continuous w := by
    have h1 : Continuous fun p : Icc (0:ℝ) 1 × ℝ × S2 => pt 0 p.2.1 p.2.2 :=
      pt_cont.comp (f := fun p : Icc (0:ℝ) 1 × ℝ × S2 => ((0:ℝ), p.2.1, p.2.2)) (by fun_prop)
    have h2 : Continuous fun p : Icc (0:ℝ) 1 × ℝ × S2 => H (p.1, pt 0 p.2.1 p.2.2) :=
      H.continuous.comp (continuous_fst.prodMk h1)
    fun_prop
  have hw0 : ∀ p, w p ≠ 0 := fun p => (H (p.1, pt 0 p.2.1 p.2.2)).2.2
  let W : Icc (0:ℝ) 1 × ℝ × S2 → R4 := fun p => ‖w p‖⁻¹ • ![(w p).re, (w p).imI, (w p).imJ, (w p).imK]
  have hWc : Continuous W := by
    refine ((continuous_norm.comp hwc).inv₀ fun p => norm_ne_zero_iff.2 (hw0 p)).smul ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [Quaternion.continuous_re.comp hwc, Quaternion.continuous_imI.comp hwc, Quaternion.continuous_imJ.comp hwc,
      Quaternion.continuous_imK.comp hwc]
  refine no_homotopy hm W hWc (fun p => smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hw0 p))) (coords_ne (hw0 p)))
    ?_ ![1, 0, 0, 0] ?_ ?_
  · intro t u v
    have e : pt 0 (u + 1) v = (Multiplicative.ofAdd ((0, 1, 0, 0) : Z4) : GG) • pt 0 u v := by
      apply Subtype.ext
      show _ = sigP (0, 1, 0, 0) (pt 0 u v).1
      simp [sigP, pt, ex_zero]
    have e2 : w (t, u + 1, v) = w (t, u, v) := by
      show (H (t, pt 0 (u + 1) v)).1.2.2.2 = _
      rw [e, show H (t, (Multiplicative.ofAdd ((0, 1, 0, 0) : Z4) : GG) • pt 0 u v) =
        (Multiplicative.ofAdd ((0, 1, 0, 0) : Z4) : GG) • H (t, pt 0 u v) from H.prop t _ _]
      show (sigP (0, 1, 0, 0) (H (t, pt 0 u v)).1).2.2.2 = _
      simp [sigP, ex_zero, w]
    simp only [W, e2]
  · intro u v
    have e : w (0, u, v) = 1 := by
      show (H (0, pt 0 u v)).1.2.2.2 = _
      rw [H.apply_zero]; rfl
    simp only [W, e]
    simp
  · intro u v
    have e : w (1, u, v) = (4:ℝ) ^ g.toAdd.2.2.2 • ex (hat v.1) (g.toAdd.1 * u) := by
      show (H (1, pt 0 u v)).1.2.2.2 = _
      rw [H.apply_one]
      show (sigP g.toAdd (pt 0 u v).1).2.2.2 = _
      simp [sigP, pt]
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hv0 : v.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
    have hn : ‖w (1, u, v)‖ = (4:ℝ) ^ g.toAdd.2.2.2 := by
      rw [e, norm_smul, ex_norm hv0, mul_one, Real.norm_of_nonneg (p4 _).le]
    have hh : hat v.1 = J v.1 := by rw [hat, hv]; simp
    have h4 := (p4 g.toAdd.2.2.2).ne'
    simp only [W, hn]
    rw [e, hh]
    have ea : 2 * Real.pi * (g.toAdd.1 * u) = 2 * Real.pi * g.toAdd.1 * u := by ring
    funext i
    fin_cases i <;> simp [ex, J_apply, ea, h4]

theorem not_winds (hcon : PreconnectedSpace OO) : ¬ Winds MM := by
  intro hW
  obtain ⟨e, n, p, he1, he2, hs⟩ := hW dd VV VV_open (fun x => by simp [VV, ee_ne]) dd_contOn
    (fun a b b' c h1 h2 h3 h4 => by rw [dd_add h1 h2, dd_add h3 h4]) loop_exists UU UU_open UU_refl
  obtain ⟨F, hF1, hF2, hF3⟩ := lift_small e.continuous he1
  obtain ⟨F', hF1', hF2', hF3'⟩ := lift_small (e.continuous.iterate n) he2
  have hpr : ∀ (k : ℕ) a, pr (F^[k] a) = e^[k] (pr a) := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hF2, ih]
  obtain ⟨a, rfl⟩ := pr_surj p
  -- one group element relates the two lifts
  obtain ⟨Fn, hFn, hFne⟩ := iter_eqv hF3 n
  obtain ⟨g, hg⟩ := pr_eq.1 (show pr (Fn a) = pr (F' a) by rw [hFn, hpr, hF2'])
  have hall : ∀ b, g • F' b = Fn b := by
    let S : Set OO := {b | g • F' b = Fn b}
    have hcl : IsClosed S := isClosed_eq ((continuous_const_smul g).comp F'.continuous) Fn.continuous
    have hop : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro b hb
      have hc : Continuous fun x : OO => (Fn x, g • F' x) :=
        Fn.continuous.prodMk ((continuous_const_smul g).comp F'.continuous)
      have h1 : (Fn b, g • F' b) ∈ {p : OO × OO | NN p.1.1 p.2.1} := by
        rw [show g • F' b = Fn b from hb]; exact near_refl _
      filter_upwards [hc.continuousAt.preimage_mem_nhds (NN_open.mem_nhds h1)] with x hx
      exact near_unique' (a := Fn x) hx (near_refl _) (by rw [pr_smul, hF2', hFn, hpr])
    have hu := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨a, hg⟩
    intro b
    exact (hu ▸ mem_univ b : b ∈ S)
  -- displacement
  have hd : ∀ k : ℕ, dd (e^[k] (pr a)) (e^[k + 1] (pr a)) = (F^[k + 1] a).1.1 - (F^[k] a).1.1 := by
    intro k
    rw [← hpr, ← hpr]
    refine dd_pr ?_
    rw [Function.iterate_succ_apply']
    exact (hF1 _).1
  simp only [hd] at hs
  rw [Finset.sum_range_sub (fun k => (F^[k] a).1.1)] at hs
  have hx : (F^[n] a).1.1 = (F' a).1.1 + (g.toAdd.1 : ℤ) := by
    rw [← hFn, ← hall]; rfl
  have hm : g.toAdd.1 ≠ 0 := by
    intro h0
    rw [hx, h0] at hs
    have h1 : |(F' a).1.1 - a.1.1| < 1 / 4 := (hF1' a).1
    simp only [Int.cast_zero, add_zero, Function.iterate_zero, id] at hs
    linarith
  refine no_equiv_homotopy hm ?_
  -- chain of homotopies
  have hid : Eqv (ContinuousMap.id OO) := fun _ _ => rfl
  have chain : ∀ k : ℕ, ∀ G : C(OO, OO), (∀ b, G b = F^[k] b) → ContinuousMap.HomotopicWith (ContinuousMap.id OO) G Eqv := by
    intro k
    induction k with
    | zero =>
      intro G hG
      have : G = ContinuousMap.id OO := by ext1 b; exact hG b
      rw [this]; exact ContinuousMap.HomotopicWith.refl _ hid
    | succ k ih =>
      intro G hG
      obtain ⟨K, hK1, hK2⟩ := iter_eqv hF3 k
      obtain ⟨K', hK1', hK2'⟩ := iter_eqv hF3 (k + 1)
      have : G = K' := by ext1 b; rw [hG, hK1']
      rw [this]
      refine (ih K hK1).trans (homot_near hK2 hK2' fun b => ?_)
      rw [hK1, hK1', Function.iterate_succ_apply']
      exact hF1 _
  refine (chain n Fn hFn).trans (homot_near (F := smC g) (smC_eqv g) hFne fun b => ?_).symm
  rw [← hall]
  exact near_smul g (hF1' b)

end MO410547

end

/-! ## The covering space is simply connected -/

section

open Set Topology Filter
open scoped Quaternion ContDiff unitInterval
namespace MO410547

/-- A curve misses, up to a dense set, all rays through it. -/
theorem avoid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : 2 < Module.finrank ℝ E)
    {c : ℝ → E} (hc : ContDiff ℝ 1 c) : ∃ u : E, ∀ s r : ℝ, r • c s ≠ u := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • c p.2 := by fun_prop
  obtain ⟨u, hu⟩ := (h1.dense_compl_range_of_finrank_lt_finrank (by simpa using h)).nonempty
  exact ⟨u, fun s r e => hu ⟨(r, s), e⟩⟩

theorem seg_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a u : E} (ha : a ≠ 0) (h : ∀ r : ℝ, r • a ≠ u)
    (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 1) : (1 - t) • a + t • u ≠ 0 := by
  intro h0
  rcases eq_or_ne t 0 with rfl | ht
  · simp at h0; exact ha h0
  · refine h (-(t⁻¹ * (1 - t))) ?_
    have h1 : t • u = -((1 - t) • a) := eq_neg_of_add_eq_zero_right h0
    rw [neg_smul, mul_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem OS_pathConn : PathConnectedSpace OO := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  have h3 : 1 < Module.rank ℝ V3 := by
    rw [← Module.finrank_eq_rank]; simp
  have h4 : 1 < Module.rank ℝ ℍ[ℝ] := by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num
  have := (isPathConnected_univ (X := ℝ)).prod ((isPathConnected_univ (X := ℝ)).prod
    ((isPathConnected_compl_singleton_of_one_lt_rank h3 0).prod (isPathConnected_compl_singleton_of_one_lt_rank h4 0)))
  convert this using 1
  ext a; simp [OS]

theorem simply_OO : SimplyConnectedSpace OO := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨OS_pathConn, fun x γ => ?_⟩
  -- a uniform tube around the loop
  have hγc : Continuous fun t : I => (γ t).1 := by fun_prop
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range hγc).exists_thickening_subset_open OS_open
    (by rintro _ ⟨t, rfl⟩; exact (γ t).2)
  -- a smooth curve near the loop
  let f : C(ℝ, PP) := ⟨fun t => (γ (projIcc 0 1 zero_le_one t)).1, hγc.comp continuous_projIcc⟩
  obtain ⟨g, hg, hga⟩ := approx f (isCompact_Icc (a := (0:ℝ)) (b := 1)) (show 0 < δ / 2 by positivity)
  let c : ℝ → PP := fun t => g t - ((1 - t) • (g 0 - x.1) + t • (g 1 - x.1))
  have hcs : ContDiff ℝ 1 c := by
    have := contDiff_infty.1 hg 1
    simp only [Nat.cast_one] at this
    fun_prop
  have hc0 : c 0 = x.1 := by simp [c]
  have hc1 : c 1 = x.1 := by simp [c]
  have hf : ∀ t : I, f t = (γ t).1 := fun t => by simp [f]
  have hcd : ∀ t : I, ‖c t - (γ t).1‖ < δ := by
    intro t
    have h1 := hga t t.2
    have h2 := hga 0 (by simp)
    have h3 := hga 1 (by simp)
    have e0 : f 0 = x.1 := by have := hf 0; simpa using this
    have e1 : f 1 = x.1 := by have := hf 1; simpa using this
    rw [hf, dist_eq_norm] at h1
    rw [e0, dist_eq_norm] at h2
    rw [e1, dist_eq_norm] at h3
    have h4 : ‖(1 - (t:ℝ)) • (g 0 - x.1) + (t:ℝ) • (g 1 - x.1)‖ ≤ δ / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      nlinarith [t.2.1, t.2.2]
    calc ‖c t - (γ t).1‖ = ‖(g t - (γ t).1) - ((1 - (t:ℝ)) • (g 0 - x.1) + (t:ℝ) • (g 1 - x.1))‖ := by
          congr 1; simp only [c]; abel
      _ ≤ _ := norm_sub_le _ _
      _ < δ := by linarith
  have hball : ∀ t : I, Metric.ball (γ t).1 δ ⊆ OS := fun t =>
    (Metric.ball_subset_thickening (mem_range_self t) δ).trans hsub
  have hcO : ∀ t : I, c t ∈ OS := fun t => hball t (by rw [Metric.mem_ball, dist_eq_norm]; exact hcd t)
  -- first homotopy, to the smooth loop
  let γ' : Path x x :=
    { toFun := fun t => ⟨c t, hcO t⟩
      continuous_toFun := (hcs.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hc0)
      target' := Subtype.ext (by simpa using hc1) }
  have hm1 : ∀ p : I × I, (1 - (p.1:ℝ)) • (γ p.2).1 + (p.1:ℝ) • c p.2 ∈ OS := by
    intro p
    refine hball p.2 ?_
    refine (convex_ball _ _) (Metric.mem_ball_self hδ) (by rw [Metric.mem_ball, dist_eq_norm]; exact hcd p.2)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have hom1 : Path.Homotopic γ γ' := by
    refine ⟨⟨⟨⟨fun p => ⟨_, hm1 p⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · refine Continuous.subtype_mk ?_ _
      have := hcs.continuous
      fun_prop
    · intro t; apply Subtype.ext; simp
    · intro t; apply Subtype.ext; simp [γ']
    · intro t s hs
      apply Subtype.ext
      rcases hs with rfl | rfl
      · simp [hc0, ← add_smul]
      · simp [hc1, ← add_smul]
  refine hom1.trans ?_
  -- the smooth loop lies in a star-shaped set
  obtain ⟨u, hu⟩ := avoid (E := V3) (by simp) (c := fun s => (c s).2.2.1) (by fun_prop)
  obtain ⟨u', hu'⟩ := avoid (E := ℍ[ℝ]) (by rw [Quaternion.finrank_eq_four]; norm_num) (c := fun s => (c s).2.2.2) (by fun_prop)
  let o : PP := (0, 0, u, u')
  have ho : o ∈ OS := ⟨fun h => hu 0 0 (by rw [zero_smul]; exact h.symm), fun h => hu' 0 0 (by rw [zero_smul]; exact h.symm)⟩
  let T : Set PP := {a | ∀ t ∈ Icc (0:ℝ) 1, (1 - t) • a + t • o ∈ OS}
  have hT : StarConvex ℝ o T := by
    rw [starConvex_iff_forall_pos]
    · intro a ha p q hp hq hpq t ht
      have := ha (t + (1 - t) * p) ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      convert this using 1
      obtain rfl : q = 1 - p := by linarith
      module
    · intro t _
      rwa [← add_smul, sub_add_cancel, one_smul]
  have hcT : ∀ t : I, c t ∈ T := fun t s hs =>
    ⟨seg_ne (hcO t).1 (fun r => hu t r) s hs, seg_ne (hcO t).2 (fun r => hu' t r) s hs⟩
  have hTO : T ⊆ OS := fun a ha => by simpa using ha 0 (by simp)
  have : ContractibleSpace T := hT.contractibleSpace ⟨_, hcT 0⟩
  let y : T := ⟨x.1, by have := hcT 0; rwa [show c (0 : I) = x.1 from hc0] at this⟩
  let γT : Path y y :=
    { toFun := fun t => ⟨c t, hcT t⟩
      continuous_toFun := (hcs.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using hc0)
      target' := Subtype.ext (by simpa using hc1) }
  have := (SimplyConnectedSpace.paths_homotopic γT (Path.refl y)).map (⟨inclusion hTO, continuous_inclusion hTO⟩ : C(T, OO))
  exact this

end MO410547

end

/-! ## The quotient is compact with abelian fundamental group -/

section

open Set Topology Filter
open scoped Quaternion ContDiff
namespace MO410547

instance freeGG : IsCancelSMul GG OO where
  right_cancel' g g' a h := by
    have : (g'⁻¹ * g) • a = a := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.1 (act_free this)).symm

instance : LocallyCompactSpace OO := OS_open.locallyCompactSpace

theorem pr_cov : IsQuotientCoveringMap pr GG := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance MM_t2 : T2Space MM := t2Space_of_properlyDiscontinuousSMul_of_t2Space
instance MM_sc : SecondCountableTopology MM := ContinuousConstSMul.secondCountableTopology

instance MM_conn : PreconnectedSpace MM := by
  have := simply_OO
  refine ⟨?_⟩
  rw [← pr_surj.range_eq, ← image_univ]
  exact isPreconnected_univ.image _ pr_cont.continuousOn

theorem MM_pi1 (p : MM) : Finite ↥(commutator (FundamentalGroup MM p)) := by
  have := simply_OO
  obtain ⟨a, ha⟩ := pr_surj p
  have hinj := pr_cov.fundamentalGroupToMulOpposite_injective (x := p) ⟨a, ha⟩
  have hc : ∀ x y : FundamentalGroup MM p, x * y = y * x := by
    intro x y
    apply hinj
    rw [map_mul, map_mul]
    exact MulOpposite.unop_injective (mul_comm _ _)
  have : commutator (FundamentalGroup MM p) = ⊥ := by
    rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
    exact fun x => Subgroup.mem_center_iff.2 fun y => hc y x
  rw [this]
  infer_instance

instance MM_comp : CompactSpace MM := by
  let K : Set PP := Icc 0 1 ×ˢ Icc 0 1 ×ˢ (Metric.closedBall 0 4 ∩ {v | 1 ≤ ‖v‖}) ×ˢ (Metric.closedBall 0 4 ∩ {v | 1 ≤ ‖v‖})
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    (((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))))
  have hKO : K ⊆ OS := by
    rintro ⟨x, y, v, w⟩ ⟨-, -, ⟨-, hv⟩, ⟨-, hw⟩⟩
    have hv : 1 ≤ ‖v‖ := hv
    have hw : 1 ≤ ‖w‖ := hw
    exact ⟨norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith)⟩
  have hK' : IsCompact ((↑) ⁻¹' K : Set OO) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKO]
    exact hK
  refine ⟨?_⟩
  convert hK'.image pr_cont
  symm
  rw [eq_univ_iff_forall]
  intro m
  obtain ⟨a, rfl⟩ := pr_surj m
  have key : ∀ r : ℝ, r ≠ 0 → ∃ n : ℤ, 1 ≤ 4 ^ n * |r| ∧ 4 ^ n * |r| ≤ 4 := by
    intro r hr
    obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow (abs_pos.2 hr) (show (1:ℝ) < 4 by norm_num)
    refine ⟨-n, ?_, ?_⟩
    · rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ (p4 n)]; linarith
    · rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ (p4 n)]
      rw [zpow_add_one₀ (by norm_num)] at h2; linarith
  obtain ⟨j, hj1, hj2⟩ := key ‖a.1.2.2.1‖ (norm_ne_zero_iff.2 a.2.1)
  obtain ⟨k, hk1, hk2⟩ := key ‖a.1.2.2.2‖ (norm_ne_zero_iff.2 a.2.2)
  rw [abs_norm] at hj1 hj2 hk1 hk2
  let g : GG := Multiplicative.ofAdd (-⌊a.1.1⌋, -⌊a.1.2.1⌋, j, k)
  refine ⟨g • a, ?_, pr_smul g a⟩
  have hn1 : ‖(sigP g.toAdd a.1).2.2.1‖ = 4 ^ j * ‖a.1.2.2.1‖ := by
    show ‖(4:ℝ) ^ j • a.1.2.2.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (p4 _).le]
  have hn2 : ‖(sigP g.toAdd a.1).2.2.2‖ = 4 ^ k * ‖a.1.2.2.2‖ := by
    show ‖(4:ℝ) ^ k • (ex (hat a.1.2.2.1) _ * a.1.2.2.2)‖ = _
    rw [norm_smul, norm_mul, ex_norm a.2.1, one_mul, Real.norm_of_nonneg (p4 _).le]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := Int.floor_le a.1.1; have h2 := Int.lt_floor_add_one a.1.1
    show a.1.1 + ((-⌊a.1.1⌋ : ℤ) : ℝ) ∈ Icc (0:ℝ) 1
    push_cast; constructor <;> linarith
  · have h1 := Int.floor_le a.1.2.1; have h2 := Int.lt_floor_add_one a.1.2.1
    show a.1.2.1 + ((-⌊a.1.2.1⌋ : ℤ) : ℝ) ∈ Icc (0:ℝ) 1
    push_cast; constructor <;> linarith
  · rw [mem_closedBall_zero_iff]; exact hn1.trans_le hj2
  · exact hj1.trans_eq hn1.symm
  · rw [mem_closedBall_zero_iff]; exact hn2.trans_le hk2
  · exact hk1.trans_eq hn2.symm

end MO410547

end

/-! ## Manifolds parametrised by open subsets of vector spaces -/

section

open Set Topology Filter
open scoped ContDiff Manifold
namespace MO410547

section par
variable {n : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {M : Type*} [TopologicalSpace M]

/-- A parametrisation of `M` by an open subset of a vector space whose change of parameters is smooth. -/
structure Par (L : P ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (S : Set P) (q : S → M) : Prop where
  isOpen : IsOpen S
  loc : IsLocalHomeomorph q
  surj : Function.Surjective q
  deck : ∀ s₀ s₁ : S, q s₀ = q s₁ → ∃ σ : P → P, (∀ s : S, ∃ s' : S, σ s.1 = s'.1 ∧ q s' = q s) ∧
    (∀ s : S, ContDiffAt ℝ ∞ σ s.1) ∧ σ s₀.1 = s₁.1

variable {L : P ≃L[ℝ] EuclideanSpace ℝ (Fin n)} {S : Set P} {q : S → M}

/-- Charts adapted to the parametrisation. -/
def Ad (L : P ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (S : Set P) (q : S → M) :
    Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :=
  {φ | ∀ x ∈ φ.source, ∃ s : S, φ x = L s.1 ∧ q s = x}

theorem Par.exists_chart (h : Par L S q) (m : M) : ∃ φ ∈ Ad L S q, m ∈ φ.source := by
  obtain ⟨s, rfl⟩ := h.surj m
  obtain ⟨e, he, hq⟩ := h.loc s
  have : Nonempty S := ⟨s⟩
  have hi : IsOpenEmbedding (fun s : S => L s.1) := L.toHomeomorph.isOpenEmbedding.comp h.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨e.symm.trans (hi.toOpenPartialHomeomorph _), ?_, ?_⟩
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    refine ⟨e.symm x, rfl, ?_⟩
    rw [hq]; exact e.right_inv hx.1
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [hq]; exact e.map_source he
    · simp

/-- The charted space structure. -/
noncomputable abbrev Par.charted (h : Par L S q) : ChartedSpace (EuclideanSpace ℝ (Fin n)) M where
  atlas := Ad L S q
  chartAt m := (h.exists_chart m).choose
  mem_chart_source m := (h.exists_chart m).choose_spec.2
  chart_mem_atlas m := (h.exists_chart m).choose_spec.1

theorem Ad_symm {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hφ : φ ∈ Ad L S q)
    {s : S} (hs : L s.1 ∈ φ.target) : φ.symm (L s.1) = q s := by
  obtain ⟨s', h1, h2⟩ := hφ _ (φ.map_target hs)
  rw [φ.right_inv hs] at h1
  obtain rfl : s = s' := Subtype.ext (L.injective h1)
  exact h2.symm

theorem Par.isManifold (h : Par L S q) :
    letI := h.charted
    IsManifold (𝓡 n) ∞ M := by
  let _ := h.charted
  refine isManifold_of_contDiffOn _ _ _ fun φ ψ hφ hψ => ?_
  have hφ : φ ∈ Ad L S q := hφ
  have hψ : ψ ∈ Ad L S q := hψ
  intro y hy
  have hy : y ∈ (φ.symm.trans ψ).source := by simpa using hy
  refine ContDiffAt.contDiffWithinAt ?_
  show ContDiffAt ℝ ∞ (fun y => ψ (φ.symm y)) y
  have hy' := hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hyt : y ∈ φ.target := hy.1
  have hyψ : φ.symm y ∈ ψ.source := hy.2
  obtain ⟨s₀, a1, a2⟩ := hφ _ (φ.map_target hyt)
  rw [φ.right_inv hyt] at a1
  obtain ⟨s₁, b1, b2⟩ := hψ _ hyψ
  obtain ⟨σ, c1, c2, c3⟩ := h.deck s₀ s₁ (a2.trans b2.symm)
  have hσ : ContDiffAt ℝ ∞ (fun y => L (σ (L.symm y))) y := by
    refine L.contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_ L.symm.contDiff.contDiffAt)
    rw [a1, L.symm_apply_apply]; exact c2 s₀
  refine hσ.congr_of_eventuallyEq ?_
  -- both sides are close to `s₁`, where `q` is injective
  obtain ⟨e, he, hq⟩ := h.loc s₁
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 e.open_source
  have hU1 : s₁.1 ∈ U := by have : s₁ ∈ Subtype.val ⁻¹' U := hUe ▸ he
                            exact this
  have ct1 : ContinuousAt (fun y => L.symm (ψ (φ.symm y))) y :=
    L.symm.continuous.continuousAt.comp ((φ.symm.trans ψ).continuousAt hy')
  have ct2 : ContinuousAt (fun y => σ (L.symm y)) y := by
    refine ContinuousAt.comp ?_ L.symm.continuous.continuousAt
    rw [a1, L.symm_apply_apply]; exact (c2 s₀).continuousAt
  have n1 := ct1.preimage_mem_nhds (t := U) (by
    show U ∈ 𝓝 (L.symm (ψ (φ.symm y))); rw [b1, L.symm_apply_apply]; exact hU.mem_nhds hU1)
  have n2 := ct2.preimage_mem_nhds (t := U) (by
    show U ∈ 𝓝 (σ (L.symm y)); rw [a1, L.symm_apply_apply, c3]; exact hU.mem_nhds hU1)
  filter_upwards [n1, n2, (φ.symm.trans ψ).open_source.mem_nhds hy'] with z h1 h2 h3
  rw [OpenPartialHomeomorph.trans_source] at h3
  have hzt : z ∈ φ.target := h3.1
  have hzψ : φ.symm z ∈ ψ.source := h3.2
  obtain ⟨s, d1, d2⟩ := hφ _ (φ.map_target hzt)
  rw [φ.right_inv hzt] at d1
  obtain ⟨t, f1, f2⟩ := hψ _ hzψ
  obtain ⟨s', g1, g2⟩ := c1 s
  have h1 : L.symm (ψ (φ.symm z)) ∈ U := h1
  have h2 : σ (L.symm z) ∈ U := h2
  rw [f1, L.symm_apply_apply] at h1
  rw [d1, L.symm_apply_apply, g1] at h2
  have m1 : t ∈ e.source := hUe ▸ h1
  have m2 : s' ∈ e.source := hUe ▸ h2
  have : t = s' := e.injOn m1 m2 (by rw [← hq, f2, g2, d2])
  show ψ (φ.symm z) = L (σ (L.symm z))
  rw [f1, d1, L.symm_apply_apply, g1, this]

theorem Par.section_smooth (h : Par L S q) (m : M) :
    letI := h.charted
    ∃ c : M → P, ContMDiffAt (𝓡 n) 𝓘(ℝ, P) ∞ c m ∧ ∀ᶠ x in 𝓝 m, ∃ s : S, c x = s.1 ∧ q s = x := by
  let _ := h.charted
  have := h.isManifold
  obtain ⟨φ, hφ, hm⟩ := h.exists_chart m
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ m :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (show φ ∈ atlas _ M from hφ)) hm
  refine ⟨fun x => L.symm (φ x), L.symm.contDiff.contMDiff.contMDiffAt.comp m h1, ?_⟩
  filter_upwards [φ.open_source.mem_nhds hm] with x hx
  obtain ⟨s, a, b⟩ := hφ x hx
  exact ⟨s, by rw [a, L.symm_apply_apply], b⟩

theorem Par.lift_smooth (h : Par L S q) {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {F : N → M} {f : N → P} {a : N}
    (hf : ContMDiffAt I' 𝓘(ℝ, P) ∞ f a) (hF : ∀ᶠ x in 𝓝 a, ∃ s : S, f x = s.1 ∧ q s = F x) :
    letI := h.charted
    ContMDiffAt I' (𝓡 n) ∞ F a := by
  let _ := h.charted
  have := h.isManifold
  obtain ⟨φ, hφ, hm⟩ := h.exists_chart (F a)
  obtain ⟨s₀, a1, a2⟩ := hF.self_of_nhds
  obtain ⟨s₁, b1, b2⟩ := hφ _ hm
  obtain ⟨σ, c1, c2, c3⟩ := h.deck s₀ s₁ (a2.trans b2.symm)
  have hg : ContMDiffAt I' (𝓡 n) ∞ (fun x => L (σ (f x))) a := by
    refine ContMDiffAt.comp a (I' := 𝓘(ℝ, P)) (g := fun p => L (σ p)) ?_ hf
    refine ContDiffAt.contMDiffAt (L.contDiff.contDiffAt.comp _ ?_)
    rw [a1]; exact c2 s₀
  have ht : L (σ (f a)) ∈ φ.target := by rw [a1, c3, ← b1]; exact φ.map_source hm
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ.symm (L (σ (f a))) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (show φ ∈ atlas _ M from hφ)) ht
  refine (ContMDiffAt.comp a h1 hg).congr_of_eventuallyEq ?_
  filter_upwards [hF, hg.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds ht)] with x hx hx'
  obtain ⟨s, d1, d2⟩ := hx
  obtain ⟨s', e1, e2⟩ := c1 s
  have hx' : L (σ (f x)) ∈ φ.target := hx'
  show F x = φ.symm (L (σ (f x)))
  rw [d1, e1] at hx' ⊢
  rw [Ad_symm hφ hx', e2, d2]

end par
end MO410547

end

/-! ## The Lie group and its transitive action -/

section

open Set Topology Filter
open scoped Quaternion ContDiff Manifold
namespace MO410547

abbrev PG := ℝ × ℝ × ℝ × ℍ[ℝ] × ℍ[ℝ]

def SG : Set PG := {g | g.2.2.2.1 ≠ 0 ∧ g.2.2.2.2 ≠ 0}

theorem SG_open : IsOpen SG :=
  (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)

/-- The Lie group acting on the example. -/
abbrev Lg := ↥SG

noncomputable def mulP (g h : PG) : PG :=
  (g.1 + h.1, g.2.1 + h.2.1, g.2.2.1 + h.2.2.1 + g.2.1 * h.1, g.2.2.2.1 * h.2.2.2.1, g.2.2.2.2 * h.2.2.2.2)
noncomputable def qinv (k : ℍ[ℝ]) : ℍ[ℝ] := (‖k‖ ^ 2)⁻¹ • star k
noncomputable def invP (g : PG) : PG :=
  (-g.1, -g.2.1, -g.2.2.1 + g.2.1 * g.1, qinv g.2.2.2.1, qinv g.2.2.2.2)

theorem qinv_mul {k : ℍ[ℝ]} (h : k ≠ 0) : qinv k * k = 1 := by
  have := norm_ne_zero_iff.2 h
  rw [qinv, smul_mul_assoc, star_mul_self', ← Quaternion.coe_smul, smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero 2 this)]
  rfl

theorem qinv_ne {k : ℍ[ℝ]} (h : k ≠ 0) : qinv k ≠ 0 := by
  intro h0; have := qinv_mul h; rw [h0, zero_mul] at this; exact zero_ne_one this

theorem mulP_contDiff : ContDiff ℝ ∞ fun p : PG × PG => mulP p.1 p.2 := by unfold mulP; fun_prop

theorem qinv_contDiffAt {k : ℍ[ℝ]} (h : k ≠ 0) : ContDiffAt ℝ ∞ qinv k :=
  (((contDiff_norm_sq ℝ).contDiffAt).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 h))).smul star_contDiff.contDiffAt

theorem invP_contDiffAt {g : PG} (h : g ∈ SG) : ContDiffAt ℝ ∞ invP g := by
  have h1 : ContDiffAt ℝ ∞ (fun g : PG => qinv g.2.2.2.1) g :=
    (qinv_contDiffAt h.1).comp (f := fun g : PG => g.2.2.2.1) g (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun g : PG => qinv g.2.2.2.2) g :=
    (qinv_contDiffAt h.2).comp (f := fun g : PG => g.2.2.2.2) g (by fun_prop)
  unfold invP
  exact ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop) (h1.prodMk h2)))

noncomputable instance LgGroup : Group Lg where
  mul g h := ⟨mulP g.1 h.1, mul_ne_zero g.2.1 h.2.1, mul_ne_zero g.2.2 h.2.2⟩
  one := ⟨(0, 0, 0, 1, 1), one_ne_zero, one_ne_zero⟩
  inv g := ⟨invP g.1, qinv_ne g.2.1, qinv_ne g.2.2⟩
  mul_assoc a b c := Subtype.ext (by
    show mulP (mulP a.1 b.1) c.1 = mulP a.1 (mulP b.1 c.1)
    simp only [mulP, Prod.mk.injEq, mul_assoc, and_true]
    refine ⟨by ring, by ring, by ring⟩)
  one_mul a := Subtype.ext (by
    show mulP (0, 0, 0, 1, 1) a.1 = a.1
    simp [mulP])
  mul_one a := Subtype.ext (by
    show mulP a.1 (0, 0, 0, 1, 1) = a.1
    simp [mulP])
  inv_mul_cancel a := Subtype.ext (by
    show mulP (invP a.1) a.1 = (0, 0, 0, 1, 1)
    simp only [mulP, invP, qinv_mul a.2.1, qinv_mul a.2.2, Prod.mk.injEq, and_true]
    refine ⟨by ring, by ring, by ring⟩)

noncomputable def actP (g : PG) (a : PP) : PP :=
  (a.1 + g.1, a.2.1 + g.2.1, rot g.2.2.2.1 a.2.2.1,
    ex (hat (rot g.2.2.2.1 a.2.2.1)) (g.2.2.1 + g.2.1 * a.1) * (g.2.2.2.1 * a.2.2.2 * star g.2.2.2.2))

theorem actP_mem {g : PG} (hg : g ∈ SG) {a : PP} (ha : a ∈ OS) : actP g a ∈ OS :=
  ⟨rot_ne_zero hg.1 ha.1, mul_ne_zero (ex_ne_zero (rot_ne_zero hg.1 ha.1) _)
    (mul_ne_zero (mul_ne_zero hg.1 ha.2) (star_ne_zero.2 hg.2))⟩

theorem actP_one (a : PP) : actP (0, 0, 0, 1, 1) a = a := by
  simp [actP, rot_one, ex_zero]

theorem actP_mul {g h : PG} (hg : g ∈ SG) (hh : h ∈ SG) {a : PP} (ha : a ∈ OS) :
    actP (mulP g h) a = actP g (actP h a) := by
  simp only [actP, mulP, rot_mul, Prod.mk.injEq]
  refine ⟨by ring, by ring, trivial, ?_⟩
  have hv := rot_ne_zero hg.1 (rot_ne_zero hh.1 ha.1)
  have h1 := ex_comm (hat_rot hg.1 (rot h.2.2.2.1 a.2.2.1)) (h.2.2.1 + h.2.1 * a.1)
  have e : g.2.2.1 + h.2.2.1 + g.2.1 * h.1 + (g.2.1 + h.2.1) * a.1 =
    (g.2.2.1 + g.2.1 * (a.1 + h.1)) + (h.2.2.1 + h.2.1 * a.1) := by ring
  rw [e, ex_add (hat_mul_self hv), star_mul]
  calc _ = ex (hat (rot g.2.2.2.1 (rot h.2.2.2.1 a.2.2.1))) (g.2.2.1 + g.2.1 * (a.1 + h.1)) *
        ((ex (hat (rot g.2.2.2.1 (rot h.2.2.2.1 a.2.2.1))) (h.2.2.1 + h.2.1 * a.1) * g.2.2.2.1) *
          (h.2.2.2.1 * a.2.2.2 * star h.2.2.2.2) * star g.2.2.2.2) := by simp only [mul_assoc]
    _ = _ := by rw [← h1]; simp only [mul_assoc]

theorem actP_sig {g : PG} (hg : g ∈ SG) (c : Z4) {a : PP} (ha : a ∈ OS) : actP g (sigP c a) = sigP c (actP g a) := by
  have hv := rot_ne_zero hg.1 ha.1
  have h1 := ex_comm (hat_rot hg.1 a.2.2.1) (c.1 * a.2.1)
  simp only [actP, sigP, Prod.mk.injEq, rot_smul, hat_smul (p4 _), mul_smul_comm, smul_mul_assoc]
  refine ⟨by ring, by ring, trivial, ?_⟩
  congr 1
  have e : ex (hat (rot g.2.2.2.1 a.2.2.1)) (g.2.2.1 + g.2.1 * (a.1 + c.1)) *
      ex (hat (rot g.2.2.2.1 a.2.2.1)) (c.1 * a.2.1) =
      ex (hat (rot g.2.2.2.1 a.2.2.1)) (c.1 * (a.2.1 + g.2.1)) * ex (hat (rot g.2.2.2.1 a.2.2.1)) (g.2.2.1 + g.2.1 * a.1) := by
    rw [← ex_add (hat_mul_self hv), ← ex_add (hat_mul_self hv)]; congr 1; ring
  rw [← mul_assoc (ex _ _) (ex _ _), ← e]
  calc _ = ex (hat (rot g.2.2.2.1 a.2.2.1)) (g.2.2.1 + g.2.1 * (a.1 + c.1)) *
        ((g.2.2.2.1 * ex (hat a.2.2.1) (c.1 * a.2.1)) * a.2.2.2 * star g.2.2.2.2) := by simp only [mul_assoc]
    _ = _ := by rw [h1]; simp only [mul_assoc]

noncomputable instance LgAct : MulAction Lg OO where
  smul g a := ⟨actP g.1 a.1, actP_mem g.2 a.2⟩
  one_smul a := Subtype.ext (actP_one a.1)
  mul_smul g h a := Subtype.ext (actP_mul g.2 h.2 a.2)

theorem Lg_comm (g : Lg) (c : GG) (a : OO) : g • c • a = c • g • a := Subtype.ext (actP_sig g.2 c.toAdd a.2)

noncomputable instance LgActM : MulAction Lg MM where
  smul g := Quotient.lift (fun a => pr (g • a)) (by
    intro a b h
    obtain ⟨c, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    show pr (g • c • b) = _
    rw [Lg_comm, pr_smul])
  one_smul m := by
    obtain ⟨a, rfl⟩ := pr_surj m
    show pr ((1 : Lg) • a) = _
    rw [one_smul]
  mul_smul g h m := by
    obtain ⟨a, rfl⟩ := pr_surj m
    show pr ((g * h) • a) = pr (g • h • a)
    rw [mul_smul]

theorem Lg_pr (g : Lg) (a : OO) : g • pr a = pr (g • a) := rfl

theorem actP_contDiffAt {g : PG} (hg : g ∈ SG) {a : PP} (ha : a ∈ OS) :
    ContDiffAt ℝ ∞ (fun p : PG × PP => actP p.1 p.2) (g, a) := by
  have h1 : ContDiff ℝ ∞ fun p : PG × PP => rot p.1.2.2.2.1 p.2.2.2.1 :=
    rot_contDiff.comp (g := fun p : ℍ[ℝ] × V3 => rot p.1 p.2) (f := fun p : PG × PP => (p.1.2.2.2.1, p.2.2.2.1)) (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun p : PG × PP => hat (rot p.1.2.2.2.1 p.2.2.2.1)) (g, a) :=
    (hat_contDiffAt (rot_ne_zero hg.1 ha.1)).comp (f := fun p : PG × PP => rot p.1.2.2.2.1 p.2.2.2.1) (g, a) h1.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun p : PG × PP => ex (hat (rot p.1.2.2.2.1 p.2.2.2.1)) (p.1.2.2.1 + p.1.2.1 * p.2.1)) (g, a) := by
    unfold ex; fun_prop
  have h4 : ContDiff ℝ ∞ (fun p : PG × PP => star p.1.2.2.2.2) :=
    star_contDiff.comp (f := fun p : PG × PP => p.1.2.2.2.2) (by fun_prop)
  unfold actP
  exact ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (by fun_prop) (h1.contDiffAt.prodMk
    (h3.mul (ContDiffAt.mul (by fun_prop) h4.contDiffAt))))

theorem sigP_contDiffAt (c : Z4) {a : PP} (ha : a ∈ OS) : ContDiffAt ℝ ∞ (sigP c) a := by
  have h2 : ContDiffAt ℝ ∞ (fun p : PP => hat p.2.2.1) a :=
    (hat_contDiffAt ha.1).comp (f := fun p : PP => p.2.2.1) a (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun p : PP => ex (hat p.2.2.1) (c.1 * p.2.1)) a := by
    unfold ex; fun_prop
  unfold sigP
  fun_prop

/-- Any nonzero vector is a rotated and scaled copy of a fixed one. -/
theorem rot_trans (v : V3) (hv : v ≠ 0) : ∃ k : ℍ[ℝ], k ≠ 0 ∧ rot k v0.1 = v := by
  have hv0 : ‖v0.1‖ = 1 := mem_sphere_zero_iff_norm.1 v0.2
  have hv0' : v0.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hv0]; exact one_ne_zero)
  -- a quaternion turning the direction of `v0` into the direction of `v`
  have step : ∃ k : ℍ[ℝ], k ≠ 0 ∧ k * hat v0.1 = hat v * k := by
    by_cases h : 1 - hat v * hat v0.1 = 0
    · refine ⟨mkq 0 1 0 0, ?_, ?_⟩
      · intro h0; have := congrArg QuaternionAlgebra.imI h0; exact one_ne_zero this
      · have h1 : hat v = -hat v0.1 := by
          have h2 : hat v * hat v0.1 = 1 := (sub_eq_zero.1 h).symm
          have h3 := congrArg (· * hat v0.1) h2
          simp only [mul_assoc, hat_mul_self hv0'] at h3
          rw [mul_neg, mul_one, one_mul] at h3
          rw [← h3, neg_neg]
        rw [h1]
        have h4 : hat v0.1 = mkq 0 0 0 1 := by
          rw [hat, hv0, J_apply]; simp [v0, sph]
        rw [h4]
        apply Quaternion.ext <;> simp
    · exact ⟨_, h, half_comm (hat_mul_self hv0') (hat_mul_self hv)⟩
  obtain ⟨k, hk, hkc⟩ := step
  have hn := norm_pos_iff.2 hk
  have hnv := norm_pos_iff.2 hv
  refine ⟨(‖k‖⁻¹ * √‖v‖) • k, smul_ne_zero (by positivity) hk, ?_⟩
  apply J_inj
  have hJ : J v0.1 = hat v0.1 := by rw [hat, hv0]; simp
  have hJv : J v = ‖v‖ • hat v := by rw [hat, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  have hks : k * star k = ((‖k‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  rw [J_rot, star_sm, hJ, hJv, smul_mul_assoc, smul_mul_smul_comm, hkc, mul_assoc (hat v), hks, ← Quaternion.coe_commutes,
    Quaternion.coe_mul_eq_smul, smul_smul]
  congr 1
  have := Real.mul_self_sqrt hnv.le
  field_simp
  nlinarith

theorem Lg_trans : MulAction.IsPretransitive Lg MM := by
  have base : ∀ a : OO, ∃ g : Lg, g • pt 0 0 v0 = a := by
    rintro ⟨⟨x, y, v, w⟩, hv, hw⟩
    obtain ⟨k, hk, hkv⟩ := rot_trans v hv
    have hl : star (k⁻¹ * w) ≠ 0 := star_ne_zero.2 (mul_ne_zero (inv_ne_zero hk) hw)
    refine ⟨⟨(x, y, 0, k, star (k⁻¹ * w)), hk, hl⟩, ?_⟩
    apply Subtype.ext
    show actP _ _ = _
    simp only [actP, pt, hkv, star_star]
    simp [ex_zero, mul_inv_cancel_left₀ hk]
  refine ⟨fun m m' => ?_⟩
  obtain ⟨a, rfl⟩ := pr_surj m
  obtain ⟨b, rfl⟩ := pr_surj m'
  obtain ⟨g, hg⟩ := base a
  obtain ⟨h, hh⟩ := base b
  refine ⟨h * g⁻¹, ?_⟩
  rw [Lg_pr, ← hg, mul_smul, inv_smul_smul, hh]

end MO410547

end

/-! ## Conclusion -/

section

open Set Topology Filter
open scoped Quaternion ContDiff Manifold
namespace MO410547

noncomputable def LG : PG ≃L[ℝ] EuclideanSpace ℝ (Fin 11) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Quaternion.finrank_eq_four])
noncomputable def LM : PP ≃L[ℝ] EuclideanSpace ℝ (Fin 9) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Quaternion.finrank_eq_four])

theorem parG : Par LG SG (id : Lg → Lg) where
  isOpen := SG_open
  loc := (Homeomorph.refl Lg).isLocalHomeomorph
  surj := Function.surjective_id
  deck s₀ s₁ h := ⟨id, fun s => ⟨s, rfl, rfl⟩, fun _ => contDiffAt_id, congrArg Subtype.val h⟩

theorem parM : Par LM OS pr where
  isOpen := OS_open
  loc := pr_cov.isCoveringMap.isLocalHomeomorph
  surj := pr_surj
  deck s₀ s₁ h := by
    obtain ⟨g, hg⟩ := pr_eq.1 h.symm
    exact ⟨sigP g.toAdd, fun s => ⟨g • s, rfl, pr_smul g s⟩, fun s => sigP_contDiffAt _ s.2, congrArg Subtype.val hg⟩

noncomputable instance chG : ChartedSpace (EuclideanSpace ℝ (Fin 11)) Lg := parG.charted
noncomputable instance chM : ChartedSpace (EuclideanSpace ℝ (Fin 9)) MM := parM.charted
instance manG : IsManifold (𝓡 11) ∞ Lg := parG.isManifold
instance manM : IsManifold (𝓡 9) ∞ MM := parM.isManifold

theorem secG (g : Lg) : ∃ c : Lg → PG, ContMDiffAt (𝓡 11) 𝓘(ℝ, PG) ∞ c g ∧ ∀ᶠ x in 𝓝 g, c x = x.1 := by
  obtain ⟨c, h1, h2⟩ := parG.section_smooth g
  refine ⟨c, h1, h2.mono fun x hx => ?_⟩
  obtain ⟨s, h3, h4⟩ := hx
  rw [h3, ← h4]; rfl

instance lieG : LieGroup (𝓡 11) ∞ Lg where
  contMDiff_mul := by
    rintro ⟨g, h⟩
    obtain ⟨c, h1, h2⟩ := secG g
    obtain ⟨d, h3, h4⟩ := secG h
    have e1 := (continuous_fst (X := Lg) (Y := Lg)).continuousAt (x := (g, h)) |>.eventually h2
    have e2 := (continuous_snd (X := Lg) (Y := Lg)).continuousAt (x := (g, h)) |>.eventually h4
    refine parG.lift_smooth (f := fun p : Lg × Lg => mulP (c p.1) (d p.2)) ?_ ?_
    · have k1 : ContMDiffAt ((𝓡 11).prod (𝓡 11)) 𝓘(ℝ, PG × PG) ∞ (fun p : Lg × Lg => (c p.1, d p.2)) (g, h) :=
        (h1.comp (g, h) contMDiffAt_fst).prodMk_space (h3.comp (g, h) contMDiffAt_snd)
      exact (mulP_contDiff.contDiffAt.contMDiffAt).comp (g, h) k1
    · filter_upwards [e1, e2] with p h5 h6
      exact ⟨p.1 * p.2, by rw [h5, h6]; rfl, rfl⟩
  contMDiff_inv := by
    intro g
    obtain ⟨c, h1, h2⟩ := secG g
    refine parG.lift_smooth (f := fun p : Lg => invP (c p)) ?_ ?_
    · refine ContMDiffAt.comp g (I' := 𝓘(ℝ, PG)) (g := invP) ?_ h1
      rw [h2.self_of_nhds]; exact (invP_contDiffAt g.2).contMDiffAt
    · filter_upwards [h2] with p h5
      exact ⟨p⁻¹, by rw [h5]; rfl, rfl⟩

theorem smoothAct : ContMDiffSMul (𝓡 11) (𝓡 9) ∞ Lg MM where
  contMDiff_smul := by
    rintro ⟨g, m⟩
    obtain ⟨c, h1, h2⟩ := secG g
    obtain ⟨d, h3, h4⟩ := parM.section_smooth m
    have e1 := (continuous_fst (X := Lg) (Y := MM)).continuousAt (x := (g, m)) |>.eventually h2
    have e2 := (continuous_snd (X := Lg) (Y := MM)).continuousAt (x := (g, m)) |>.eventually h4
    refine parM.lift_smooth (f := fun p : Lg × MM => actP (c p.1) (d p.2)) ?_ ?_
    · have k1 : ContMDiffAt ((𝓡 11).prod (𝓡 9)) 𝓘(ℝ, PG × PP) ∞ (fun p : Lg × MM => (c p.1, d p.2)) (g, m) :=
        (h1.comp (g, m) contMDiffAt_fst).prodMk_space (h3.comp (g, m) contMDiffAt_snd)
      refine ContMDiffAt.comp (g, m) (I' := 𝓘(ℝ, PG × PP)) (g := fun p : PG × PP => actP p.1 p.2) ?_ k1
      obtain ⟨s, h5, -⟩ := h4.self_of_nhds
      show ContMDiffAt _ _ _ _ (c g, d m)
      rw [h2.self_of_nhds, h5]
      exact (actP_contDiffAt g.2 s.2).contMDiffAt
    · filter_upwards [e1, e2] with p h5 h6
      obtain ⟨s, h7, h8⟩ := h6
      refine ⟨p.1 • s, by rw [h5, h7]; rfl, ?_⟩
      rw [← Lg_pr, h8]

theorem smoothHom : OMA.S_mo_410547.SmoothHomogeneous 9 MM :=
  ⟨11, Lg, LgGroup, inferInstance, inferInstance, inferInstance, chG, lieG, LgActM, smoothAct, Lg_trans⟩

theorem not_riem : ¬ OMA.S_mo_410547.RiemannianHomogeneous 9 MM := by
  rintro ⟨g, hg⟩
  have := simply_OO
  exact not_winds inferInstance (winds_of_riem g hg)

theorem final : ¬ (type_of% @OMA.S_mo_410547.main) := by
  intro h
  exact not_riem (h 9 MM (pr (pt 0 0 v0)) smoothHom (MM_pi1 _))

end MO410547

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410547.main) := @MO410547.final
