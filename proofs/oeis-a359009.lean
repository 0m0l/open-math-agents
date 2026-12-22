import OMAStatements.S_oeis_a359009

/-!
# Disproof of OEIS A359009 Conjecture

We refute the fourth conjunct of `OMA.S_oeis_a359009.main`, which asserts that
`T n 2 = 0` for every odd `n ≥ 2`. At `n = 235` (`2 ≤ 235` and `Odd 235`), the two
diameter circles `C₁ = circ 235 0 2` (radius `r₁ = sin(2π/235) ≈ 0.02673377`) and
`C₂ = circ 235 97 219` (radius `r₂ = sin(113π/235) ≈ 0.99819104`) are nearly internally
tangent with center distance `d₀ ≈ 0.97145750`, satisfying `r₂ - r₁ < d₀ < r₂` with gap
`d₀ - (r₂ - r₁) ≈ 2.30 × 10⁻⁷ > 0`.

The resulting thin crescent `F₀ = Metric.ball c₁ r₁ ∩ (Metric.closedBall c₂ r₂)ᶜ` lies
strictly outside the unit circle (`‖z‖ > 1` on `closure F₀`), and its closure is strictly
disjoint from all other diameter circles of the regular 235-gon. Thus `F₀` is a bounded
connected component of `(curves 235)ᶜ` whose frontier contains exactly two edges (the outer
open arc of `C₁` and the inner open arc of `C₂`), and `faces 235` is finite, so
`T 235 2 ≥ 1`, contradicting `T 235 2 = 0`.
-/

namespace A359009Disproof

open Complex Metric Set
open OMA.S_oeis_a359009

/-! ## Section 1: Elementary trigonometric and Taylor inequalities -/

private lemma sin_combo_ge {A B C t₁ t₂ t : ℝ} (hC : 0 ≤ C)
    (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂) (hlen : t₂ - t₁ < Real.pi)
    (hg₁ : C ≤ A * Real.cos t₁ + B * Real.sin t₁)
    (hg₂ : C ≤ A * Real.cos t₂ + B * Real.sin t₂) :
    C ≤ A * Real.cos t + B * Real.sin t := by
  rcases eq_or_lt_of_le (h₁.trans h₂) with hEq | hlt
  · have : t = t₁ := le_antisymm (h₂.trans hEq.symm.le) h₁
    simpa [this] using hg₁
  · set L := t₂ - t₁
    set u := t - t₁
    have hLpos : 0 < L := sub_pos.mpr hlt
    have hsinL : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hLpos hlen
    have hu0 : 0 ≤ u := sub_nonneg.mpr h₁
    have huL : 0 ≤ L - u := by simp only [L, u]; linarith
    have hsinu : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
    have hsinLu : 0 ≤ Real.sin (L - u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi huL (by linarith)
    have hid : Real.sin L * (A * Real.cos t + B * Real.sin t) =
        Real.sin (L - u) * (A * Real.cos t₁ + B * Real.sin t₁) +
          Real.sin u * (A * Real.cos t₂ + B * Real.sin t₂) := by
      have hLu : L - u = t₂ - t := by simp only [L, u]; ring
      rw [hLu]
      simp only [L, u, Real.sin_sub]
      ring
    have hsum : Real.sin L ≤ Real.sin (L - u) + Real.sin u := by
      have h1 : Real.sin (L - u) + Real.sin u =
          2 * Real.sin (L / 2) * Real.cos (L / 2 - u) := by
        have ha := Real.sin_add (L / 2) (L / 2 - u)
        have hb := Real.sin_sub (L / 2) (L / 2 - u)
        rw [show L / 2 + (L / 2 - u) = L - u by ring] at ha
        rw [show L / 2 - (L / 2 - u) = u by ring] at hb
        linarith only [ha, hb]
      have h2 : Real.sin L = 2 * Real.sin (L / 2) * Real.cos (L / 2) := by
        conv_lhs => rw [show L = 2 * (L / 2) by ring]
        exact Real.sin_two_mul (L / 2)
      have h3 : Real.cos (L / 2) ≤ Real.cos (L / 2 - u) := by
        rw [← Real.cos_abs (L / 2 - u)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h4 : 0 ≤ Real.sin (L / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [h1, h2]
      nlinarith
    have hmul : Real.sin L * C ≤ Real.sin L * (A * Real.cos t + B * Real.sin t) := by
      rw [hid]
      have p1 := mul_le_mul_of_nonneg_left hg₁ hsinLu
      have p2 := mul_le_mul_of_nonneg_left hg₂ hsinu
      have p3 := mul_le_mul_of_nonneg_right hsum hC
      linarith
    exact le_of_mul_le_mul_left hmul hsinL

private lemma g_le_of_neg_deriv {A B t₁ t₂ t : ℝ}
    (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂) (hlen : t₂ - t₁ < Real.pi)
    (hd₁ : 0 ≤ A * Real.sin t₁ - B * Real.cos t₁)
    (hd₂ : 0 ≤ A * Real.sin t₂ - B * Real.cos t₂) :
    A * Real.cos t + B * Real.sin t ≤ A * Real.cos t₁ + B * Real.sin t₁ := by
  let f : ℝ → ℝ := fun x => A * Real.cos x + B * Real.sin x
  have hdiff : ∀ x : ℝ, HasDerivAt f (-A * Real.sin x + B * Real.cos x) x := fun x => by
    have h := ((Real.hasDerivAt_cos x).const_mul A).add ((Real.hasDerivAt_sin x).const_mul B)
    have heq : A * -Real.sin x + B * Real.cos x = -A * Real.sin x + B * Real.cos x := by ring
    rwa [heq] at h
  have hanti : AntitoneOn f (Icc t₁ t₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂)
    · exact (continuous_iff_continuousAt.mpr fun x => (hdiff x).continuousAt).continuousOn
    · exact fun x _ => (hdiff x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdiff x).deriv]
      have := sin_combo_ge (A := -B) (B := A) (C := 0) le_rfl hx.1.le hx.2.le hlen
        (by linarith) (by linarith)
      linarith
  exact hanti ⟨le_rfl, h₁.trans h₂⟩ ⟨h₁, h₂⟩ h₁

private lemma g_le_of_pos_deriv {A B t₁ t₂ t : ℝ}
    (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂) (hlen : t₂ - t₁ < Real.pi)
    (hd₁ : 0 ≤ -A * Real.sin t₁ + B * Real.cos t₁)
    (hd₂ : 0 ≤ -A * Real.sin t₂ + B * Real.cos t₂) :
    A * Real.cos t + B * Real.sin t ≤ A * Real.cos t₂ + B * Real.sin t₂ := by
  let f : ℝ → ℝ := fun x => A * Real.cos x + B * Real.sin x
  have hdiff : ∀ x : ℝ, HasDerivAt f (-A * Real.sin x + B * Real.cos x) x := fun x => by
    have h := ((Real.hasDerivAt_cos x).const_mul A).add ((Real.hasDerivAt_sin x).const_mul B)
    have heq : A * -Real.sin x + B * Real.cos x = -A * Real.sin x + B * Real.cos x := by ring
    rwa [heq] at h
  have hmono : MonotoneOn f (Icc t₁ t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
    · exact (continuous_iff_continuousAt.mpr fun x => (hdiff x).continuousAt).continuousOn
    · exact fun x _ => (hdiff x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdiff x).deriv]
      have := sin_combo_ge (A := B) (B := -A) (C := 0) le_rfl hx.1.le hx.2.le hlen
        (by linarith) (by linarith)
      linarith
  exact hmono ⟨h₁, h₂⟩ ⟨h₁.trans h₂, le_rfl⟩ h₂

private lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 < x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      exact hpos y hy
  exact hf0.trans (hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx)

private lemma cos_sin_taylor {x : ℝ} (hx : 0 ≤ x) :
    (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24) ∧
    (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120) := by
  have h1 : ∀ y : ℝ, 0 ≤ y → Real.sin y ≤ y := fun y hy => by
    linarith [nonneg_of_deriv_nonneg (fun t => t - Real.sin t) (fun t => 1 - Real.cos t)
      (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t]) hy]
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2))
        (t - Real.sin t) t := fun t => by
      have q := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
      exact ((Real.hasDerivAt_cos t).sub q).congr_deriv (by norm_num; ring)
    linarith [nonneg_of_deriv_nonneg _ _ (by norm_num) hd (fun t ht => by linarith [h1 t ht.le]) hy]
  have h3 : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y := fun y hy => by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6))
        (Real.cos t - (1 - t ^ 2 / 2)) t := fun t => by
      have p := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
      exact ((Real.hasDerivAt_sin t).sub p).congr_deriv (by norm_num; ring)
    linarith [nonneg_of_deriv_nonneg _ _ (by norm_num) hd (fun t ht => by linarith [h2 t ht.le]) hy]
  have h4 : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := fun y hy => by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
        (Real.sin t - (t - t ^ 3 / 6)) t := fun t => by
      have p := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
      exact (p.sub (Real.hasDerivAt_cos t)).congr_deriv (by norm_num; ring)
    linarith [nonneg_of_deriv_nonneg _ _ (by norm_num) hd (fun t ht => by linarith [h3 t ht.le]) hy]
  have h5 : ∀ y : ℝ, 0 ≤ y → Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := fun y hy => by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t => by
      have p := ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
      exact (p.sub (Real.hasDerivAt_sin t)).congr_deriv (by norm_num; ring)
    linarith [nonneg_of_deriv_nonneg _ _ (by norm_num) hd (fun t ht => by linarith [h4 t ht.le]) hy]
  have h6 : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y :=
    fun y hy => by
      have hd : ∀ t : ℝ, HasDerivAt
          (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
          (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t := fun t => by
        have p := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
        exact ((Real.hasDerivAt_cos t).sub p).congr_deriv (by norm_num; ring)
      linarith [nonneg_of_deriv_nonneg _ _ (by norm_num) hd
        (fun t ht => by linarith [h5 t ht.le]) hy]
  have h7 : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 ≤ Real.sin y :=
    fun y hy => by
      have hd : ∀ t : ℝ, HasDerivAt
          (fun u => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
          (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := fun t => by
        have p := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
        exact ((Real.hasDerivAt_sin t).sub p).congr_deriv (by norm_num; ring)
      linarith [nonneg_of_deriv_nonneg _ _ (by norm_num) hd
        (fun t ht => by linarith [h6 t ht.le]) hy]
  exact ⟨⟨h6 x hx, h4 x hx⟩, ⟨h7 x hx, h5 x hx⟩⟩

/-! ## Section 2: Certified 235-gon coordinates and circle separation -/

private abbrev N : ℕ := 235
private def S12 : ℤ := 1000000000000
private def S7 : ℤ := 10000000

private noncomputable def θ (m : ℕ) : ℝ := 2 * Real.pi * (m : ℝ) / 235

private lemma θ_mono (u v : ℕ) (huv : u ≤ v) : θ u ≤ θ v := by
  unfold θ
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) (by linarith [Real.pi_pos]))
    (by norm_num)

private lemma θ_len (u v : ℕ) (huv : v - u ≤ 116) : θ v - θ u < Real.pi := by
  have h : (v : ℝ) - (u : ℝ) ≤ 116 := by
    by_cases hle : u ≤ v
    · rw [← Nat.cast_sub hle]; exact_mod_cast huv
    · have hlt : (v : ℝ) < (u : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith only [hlt]
  unfold θ
  rw [show 2 * Real.pi * (v : ℝ) / 235 - 2 * Real.pi * (u : ℝ) / 235 =
      Real.pi * (2 * ((v : ℝ) - (u : ℝ)) / 235) by ring]
  exact mul_lt_of_lt_one_right Real.pi_pos (by linarith only [h])

private lemma pt_eq_exp (k : Fin N) :
    pt N k = Complex.exp ((θ k.1 : ℂ) * Complex.I) := by
  unfold pt θ N; congr 1; push_cast; ring

private lemma pt_re (k : Fin N) : (pt N k).re = Real.cos (θ k.1) := by
  rw [pt_eq_exp, exp_ofReal_mul_I_re]

private lemma pt_im (k : Fin N) : (pt N k).im = Real.sin (θ k.1) := by
  rw [pt_eq_exp, exp_ofReal_mul_I_im]

private lemma norm_pt (k : Fin N) : ‖pt N k‖ = 1 := by
  rw [pt_eq_exp, norm_exp_ofReal_mul_I]

private lemma cos_θ_mod (m : ℕ) : Real.cos (θ m) = Real.cos (θ (m % N)) := by
  have hm : θ m = θ (m % N) + (m / N : ℕ) * (2 * Real.pi) := by
    have hdiv : (m : ℝ) = (m % N : ℕ) + 235 * (m / N : ℕ) := by
      exact_mod_cast (Nat.mod_add_div m 235).symm
    unfold θ N at *; rw [hdiv]; ring
  rw [hm, Real.cos_add_nat_mul_two_pi]

private lemma sin_θ_mod (m : ℕ) : Real.sin (θ m) = Real.sin (θ (m % N)) := by
  have hm : θ m = θ (m % N) + (m / N : ℕ) * (2 * Real.pi) := by
    have hdiv : (m : ℝ) = (m % N : ℕ) + 235 * (m / N : ℕ) := by
      exact_mod_cast (Nat.mod_add_div m 235).symm
    unfold θ N at *; rw [hdiv]; ring
  rw [hm, Real.sin_add_nat_mul_two_pi]

private lemma mem_sphere_diam_iff (z a b : ℂ) :
    z ∈ Metric.sphere ((a + b) / 2) (‖a - b‖ / 2) ↔
      (z.re - a.re) * (z.re - b.re) + (z.im - a.im) * (z.im - b.im) = 0 := by
  rw [Metric.mem_sphere, dist_eq_norm]
  have h1 : 0 ≤ ‖z - (a + b) / 2‖ := norm_nonneg _
  have h2 : 0 ≤ ‖a - b‖ / 2 := div_nonneg (norm_nonneg _) (by norm_num)
  have hsq : ‖z - (a + b) / 2‖ = ‖a - b‖ / 2 ↔
      ‖z - (a + b) / 2‖ ^ 2 = (‖a - b‖ / 2) ^ 2 :=
    ⟨fun h => by rw [h], fun h => by nlinarith⟩
  rw [hsq, div_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im]
  constructor <;> intro h <;> linarith

private lemma circ_comm (m : ℕ) (i j : Fin m) : circ m i j = circ m j i := by
  unfold circ; rw [add_comm, norm_sub_rev]

private inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

private def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k => if k % 2 == 0 then l.get (k / 2) else r.get (k / 2)

private def allRangeAux (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, 0 => true
  | 0, s, 1 => f s
  | 0, _, _ + 2 => false
  | fuel + 1, s, n =>
    if Nat.beq n 0 then true
    else if Nat.beq n 1 then f s
    else
      let m := n / 2
      allRangeAux f fuel s m && allRangeAux f fuel (s + m) (n - m)

private lemma allRangeAux_ok (f : ℕ → Bool) : ∀ (fuel s n : ℕ),
    allRangeAux f fuel s n = true → ∀ k : ℕ, s ≤ k → k < s + n → f k = true
  | 0, _, 0, _, _, h1, h2 => by omega
  | 0, s, 1, h, k, h1, h2 => by
      simp only [allRangeAux] at h
      have hks : k = s := by omega
      rwa [hks]
  | 0, _, _ + 2, h, _, _, _ => by simp [allRangeAux] at h
  | fuel + 1, s, 0, _, _, h1, h2 => by omega
  | fuel + 1, s, 1, h, k, h1, h2 => by
      simp only [allRangeAux] at h
      have hks : k = s := by omega
      rwa [hks]
  | fuel + 1, s, n + 2, h, k, hlo, hhi => by
      have h' : allRangeAux f fuel s ((n + 2) / 2) = true ∧
          allRangeAux f fuel (s + (n + 2) / 2) (n + 2 - (n + 2) / 2) = true := by
        simpa [allRangeAux, Bool.and_eq_true] using h
      by_cases hk : k < s + (n + 2) / 2
      · exact allRangeAux_ok f fuel s ((n + 2) / 2) h'.1 k hlo hk
      · exact allRangeAux_ok f fuel (s + (n + 2) / 2) (n + 2 - (n + 2) / 2) h'.2 k
          (by omega) (by omega)

private def allRange (f : ℕ → Bool) (s n : ℕ) : Bool := allRangeAux f 9 s n

private lemma allRange_ok {f : ℕ → Bool} {s n : ℕ} (h : allRange f s n = true) :
    ∀ k : ℕ, s ≤ k → k < s + n → f k = true :=
  allRangeAux_ok f 9 s n h

private def tab12 : BTree (ℤ × ℤ) :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (1000000000000, 0)) (.leaf
  (-960851207604, -277064896452))) (.node (.leaf (-139908527968, 990164432709)) (.leaf
  (408771084071, -912636949081)))) (.node (.node (.leaf (655778724888, 754953153503))
  (.leaf (-420934762428, -907090913734))) (.node (.leaf (-839276797032, 543704384721))
  (.leaf (957061522995, -289884875774))))) (.node (.node (.node (.leaf (909884257719,
  414862191042)) (.leaf (-759319637806, -650717824900))) (.node (.leaf (-538082353163,
  842892271417)) (.leaf (750552938728, -660810325409)))) (.node (.node (.leaf
  (283481218927, 958977788333)) (.leaf (-6684189914, -999977660553))) (.leaf
  (-989207137812, 146523849603))))) (.node (.node (.node (.node (.leaf (977211404385,
  212268394116)) (.leaf (-880142637351, -474709319391))) (.node (.leaf (-346900823143,
  937901817304)) (.leaf (593179744729, -805070053128)))) (.node (.node (.leaf
  (480581755187, 876949928207)) (.leaf (-218795518771, -975770731763))) (.node (.leaf
  (-935562114113, 353162187438)) (.leaf (996784832028, -80124894008))))) (.node (.node
  (.node (.leaf (801087142241, 598547734551)) (.leaf (-603888981923, -797068439666)))
  (.node (.leaf (-704739600876, 709466063288)) (.leaf (873718037909, -486432719122))))
  (.node (.node (.leaf (73460404942, 997298134414)) (.leaf (205731785544, -978608416281)))
  (.leaf (-997766878623, -66792633745)))))) (.node (.node (.node (.node (.node (.leaf
  (994286529222, 106744076218)) (.leaf (-925786375883, -378047068802))) (.node (.leaf
  (-244803352355, 969572750584)) (.leaf (503854170480, -863788732787)))) (.node (.node
  (.leaf (571445175348, 820640244913)) (.leaf (-321703182331, -946840568669))) (.node
  (.leaf (-892518835860, 451010119216)) (.leaf (982536873225, -186067978851))))) (.node
  (.node (.node (.leaf (860401579260, 509616642592)) (.leaf (-685521014146,
  -728052840915))) (.node (.leaf (-624981792226, 780639327337)) (.leaf (816802264186,
  -576917724827)))) (.node (.node (.leaf (179496359137, 983758637602)) (.leaf
  (100095691624, -994977815089))) (.leaf (-999195884706, 40094687756))))) (.node (.node
  (.node (.node (.leaf (948969741941, 315367133480)) (.leaf (-824441560342,
  -565947094331))) (.node (.leaf (-445034278498, 895513534773)) (.leaf (675727088704,
  -737151885022)))) (.node (.node (.leaf (384226755396, 923238755923)) (.leaf
  (-113387691605, -993550819733))) (.leaf (-967914778767, 251278691984)))) (.node (.node
  (.node (.leaf (732618729266, 680639256530)) (.leaf (-515356345596, -856975983942)))
  (.node (.leaf (-776444391294, 630185771997)) (.leaf (920649886676, -390389275163))))
  (.node (.node (.leaf (-33414977008, 999441563730)) (.leaf (309016994375, -951056516295)))
  (.leaf (-984936448732, -172916719724))))))) (.node (.node (.node (.node (.node (.node
  (.leaf (998570610729, 53448436731)) (.leaf (-944669091608, -328024857840))) (.node (.leaf
  (-192631285254, 981271210187)) (.leaf (456965809300, -889484260193)))) (.node (.node
  (.leaf (614490295955, 788924379252)) (.leaf (-371850491483, -928292632732))) (.node
  (.leaf (-867137293189, 498069186720)) (.leaf (971187402964, -238317075183))))) (.node
  (.node (.node (.leaf (886409943352, 462901082658)) (.leaf (-723454423968,
  -690372143442))) (.node (.leaf (-582364498261, 812927789638)) (.leaf (784799385279,
  -619749888960)))) (.node (.node (.leaf (231820150268, 972758663765)) (.leaf (46772607118,
  -998905562715))) (.leaf (-995624646447, 93442834865))))) (.node (.node (.node (.node
  (.leaf (964469175054, 264195401871)) (.leaf (-853512099885, -521073023049))) (.node
  (.leaf (-396534352770, 918019883811)) (.leaf (635361595765, -772214764575)))) (.node
  (.node (.leaf (433023214028, 901382768924)) (.leaf (-166329354583, -986070253990)))
  (.node (.leaf (-953100798496, 302653048732)) (.leaf (999642588811, -26733773315)))))
  (.node (.node (.node (.leaf (767950636153, 640509032279)) (.leaf (-560423727423,
  -828206040633))) (.node (.leaf (-741652105648, 670784730139)) (.leaf (898468223132,
  -439038554142)))) (.node (.node (.leaf (20051375188, 999798950966)) (.leaf (257742804760,
  -966213561587))) (.leaf (-992770719493, -120026240956)))))) (.node (.node (.node (.node
  (.node (.leaf (987160002720, 159734558031)) (.leaf (-904257041931, -426988526916)))
  (.node (.leaf (-296275580886, 955102497207)) (.leaf (549302124167, -835623824687))))
  (.node (.node (.leaf (526766419536, 850010081852)) (.leaf (-270636195025,
  -962681697106))) (.node (.leaf (-915348864833, 402661713661)) (.leaf (991077488155,
  -133286955374))))) (.node (.node (.node (.leaf (831933517595, 554875321403)) (.leaf
  (-645627851559, -763652196547))) (.node (.leaf (-665812401655, 746119190078)) (.leaf
  (846470086308, -532436280682)))) (.node (.node (.leaf (126659427666, 991946263355))
  (.leaf (153132624715, -988205646234))) (.leaf (-999910643210, -13368081186))))) (.node
  (.node (.node (.node (.leaf (930757414493, 365637300295)) (.leaf (-793014124956,
  -609203248202))) (.node (.leaf (-492261949781, 870447110856)) (.leaf (714160827541,
  -699981651478)))) (.node (.node (.leaf (334331877560, 942455407776)) (.leaf
  (-60121878328, -998191043712))) (.leaf (-979961705037, 199185985104)))) (.node (.node
  (.node (.leaf (695192427675, 718823683878)) (.leaf (-468815674107, -883296022697)))
  (.node (.leaf (-809016994375, 587785252292)) (.leaf (940199616080, -340623959702))))
  (.node (.node (.leaf (-86785803184, 996226994397)) (.leaf (359407772838, -933180611042)))
  (.leaf (-974286462785, -225312867884)))))))) (.node (.node (.node (.node (.node (.node
  (.node (.leaf (999642588811, 26733773315)) (.leaf (-953100798496, -302653048732))) (.node
  (.leaf (-166329354583, 986070253990)) (.leaf (433023214028, -901382768924)))) (.node
  (.node (.leaf (635361595765, 772214764575)) (.leaf (-396534352770, -918019883811)))
  (.node (.leaf (-853512099885, 521073023049)) (.leaf (964469175054, -264195401871)))))
  (.node (.node (.node (.leaf (898468223132, 439038554142)) (.leaf (-741652105648,
  -670784730139))) (.node (.leaf (-560423727423, 828206040633)) (.leaf (767950636153,
  -640509032279)))) (.node (.node (.leaf (257742804760, 966213561587)) (.leaf (20051375188,
  -999798950966))) (.leaf (-992770719493, 120026240956))))) (.node (.node (.node (.node
  (.leaf (971187402964, 238317075183)) (.leaf (-867137293189, -498069186720))) (.node
  (.leaf (-371850491483, 928292632732)) (.leaf (614490295955, -788924379252)))) (.node
  (.node (.leaf (456965809300, 889484260193)) (.leaf (-192631285254, -981271210187)))
  (.node (.leaf (-944669091608, 328024857840)) (.leaf (998570610729, -53448436731)))))
  (.node (.node (.node (.leaf (784799385279, 619749888960)) (.leaf (-582364498261,
  -812927789638))) (.node (.leaf (-723454423968, 690372143442)) (.leaf (886409943352,
  -462901082658)))) (.node (.node (.leaf (46772607118, 998905562715)) (.leaf (231820150268,
  -972758663765))) (.leaf (-995624646447, -93442834865)))))) (.node (.node (.node (.node
  (.node (.leaf (991077488155, 133286955374)) (.leaf (-915348864833, -402661713661)))
  (.node (.leaf (-270636195025, 962681697106)) (.leaf (526766419536, -850010081852))))
  (.node (.node (.leaf (549302124167, 835623824687)) (.leaf (-296275580886,
  -955102497207))) (.node (.leaf (-904257041931, 426988526916)) (.leaf (987160002720,
  -159734558031))))) (.node (.node (.node (.leaf (846470086308, 532436280682)) (.leaf
  (-665812401655, -746119190078))) (.node (.leaf (-645627851559, 763652196547)) (.leaf
  (831933517595, -554875321403)))) (.node (.node (.leaf (153132624715, 988205646234))
  (.leaf (126659427666, -991946263355))) (.leaf (-999910643210, 13368081186))))) (.node
  (.node (.node (.node (.leaf (940199616080, 340623959702)) (.leaf (-809016994375,
  -587785252292))) (.node (.leaf (-468815674107, 883296022697)) (.leaf (695192427675,
  -718823683878)))) (.node (.node (.leaf (359407772838, 933180611042)) (.leaf
  (-86785803184, -996226994397))) (.leaf (-974286462785, 225312867884)))) (.node (.node
  (.node (.leaf (714160827541, 699981651478)) (.leaf (-492261949781, -870447110856)))
  (.node (.leaf (-793014124956, 609203248202)) (.leaf (930757414493, -365637300295))))
  (.node (.node (.leaf (-60121878328, 998191043712)) (.leaf (334331877560, -942455407776)))
  (.leaf (-979961705037, -199185985104))))))) (.node (.node (.node (.node (.node (.node
  (.leaf (996784832028, 80124894008)) (.leaf (-935562114113, -353162187438))) (.node (.leaf
  (-218795518771, 975770731763)) (.leaf (480581755187, -876949928207)))) (.node (.node
  (.leaf (593179744729, 805070053128)) (.leaf (-346900823143, -937901817304))) (.node
  (.leaf (-880142637351, 474709319391)) (.leaf (977211404385, -212268394116))))) (.node
  (.node (.node (.leaf (873718037909, 486432719122)) (.leaf (-704739600876,
  -709466063288))) (.node (.leaf (-603888981923, 797068439666)) (.leaf (801087142241,
  -598547734551)))) (.node (.node (.leaf (205731785544, 978608416281)) (.leaf (73460404942,
  -997298134414))) (.leaf (-997766878623, 66792633745))))) (.node (.node (.node (.node
  (.leaf (957061522995, 289884875774)) (.leaf (-839276797032, -543704384721))) (.node
  (.leaf (-420934762428, 907090913734)) (.leaf (655778724888, -754953153503)))) (.node
  (.node (.leaf (408771084071, 912636949081)) (.leaf (-139908527968, -990164432709)))
  (.leaf (-960851207604, 277064896452)))) (.node (.node (.node (.leaf (750552938728,
  660810325409)) (.leaf (-538082353163, -842892271417))) (.node (.leaf (-759319637806,
  650717824900)) (.leaf (909884257719, -414862191042)))) (.node (.node (.leaf (-6684189914,
  999977660553)) (.leaf (283481218927, -958977788333))) (.leaf (-989207137812,
  -146523849603)))))) (.node (.node (.node (.node (.node (.leaf (982536873225,
  186067978851)) (.leaf (-892518835860, -451010119216))) (.node (.leaf (-321703182331,
  946840568669)) (.leaf (571445175348, -820640244913)))) (.node (.node (.leaf
  (503854170480, 863788732787)) (.leaf (-244803352355, -969572750584))) (.node (.leaf
  (-925786375883, 378047068802)) (.leaf (994286529222, -106744076218))))) (.node (.node
  (.node (.leaf (816802264186, 576917724827)) (.leaf (-624981792226, -780639327337)))
  (.node (.leaf (-685521014146, 728052840915)) (.leaf (860401579260, -509616642592))))
  (.node (.node (.leaf (100095691624, 994977815089)) (.leaf (179496359137, -983758637602)))
  (.leaf (-999195884706, -40094687756))))) (.node (.node (.node (.node (.leaf
  (920649886676, 390389275163)) (.leaf (-776444391294, -630185771997))) (.node (.leaf
  (-515356345596, 856975983942)) (.leaf (732618729266, -680639256530)))) (.node (.node
  (.leaf (309016994375, 951056516295)) (.leaf (-33414977008, -999441563730))) (.leaf
  (-984936448732, 172916719724)))) (.node (.node (.node (.leaf (675727088704,
  737151885022)) (.leaf (-445034278498, -895513534773))) (.node (.leaf (-824441560342,
  565947094331)) (.leaf (948969741941, -315367133480)))) (.node (.node (.leaf
  (-113387691605, 993550819733)) (.leaf (384226755396, -923238755923))) (.leaf
  (-967914778767, -251278691984)))))))))

private def tx12 (m : ℕ) : ℤ := (tab12.get (m % N)).1
private def ty12 (m : ℕ) : ℤ := (tab12.get (m % N)).2
private def tx7 (m : ℕ) : ℤ := tx12 m / 100000
private def ty7 (m : ℕ) : ℤ := ty12 m / 100000

private def iabsLe (x b : ℤ) : Bool := decide (-b ≤ x) && decide (x ≤ b)

private lemma iabsLe_iff (x b : ℤ) : iabsLe x b = true ↔ |x| ≤ b := by
  simp [iabsLe, abs_le]

private def recStepOK (k : ℕ) : Bool :=
  let ck := tx12 k
  let sk := ty12 k
  let c1 := tx12 1
  let s1 := ty12 1
  let cn := tx12 (k + 1)
  let sn := ty12 (k + 1)
  iabsLe (cn * S12 - (ck * c1 - sk * s1)) (2 * S12) &&
    iabsLe (sn * S12 - (ck * s1 + sk * c1)) (2 * S12) &&
    iabsLe ck S12 && iabsLe sk S12

private def recOK : Bool :=
  (tx12 0 == S12) && (ty12 0 == 0) &&
    (tx12 1 == 999642588811) && (ty12 1 == 26733773315) &&
    allRange recStepOK 0 234

private lemma recOK_true : recOK = true := by decide

private noncomputable def zhat (k : ℕ) : ℂ :=
  ((tx12 k : ℝ) / (S12 : ℝ) : ℂ) + ((ty12 k : ℝ) / (S12 : ℝ) : ℂ) * Complex.I

private lemma zhat_re (k : ℕ) : (zhat k).re = (tx12 k : ℝ) / (S12 : ℝ) := by simp [zhat]
private lemma zhat_im (k : ℕ) : (zhat k).im = (ty12 k : ℝ) / (S12 : ℝ) := by simp [zhat]

private lemma norm_of_re_im_le {w : ℂ} {a b : ℝ} (ha : |w.re| ≤ a) (hb : |w.im| ≤ b) :
    ‖w‖ ≤ a + b := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  have hsq : ‖w‖ ^ 2 ≤ (a + b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : w.re ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp ha]
    have h2 : w.im ^ 2 ≤ b ^ 2 := by nlinarith [abs_le.mp hb]
    nlinarith
  nlinarith [norm_nonneg w]

private lemma theta1_approx :
    |Real.cos (θ 1) - (tx12 1 : ℝ) / (S12 : ℝ)| ≤ 1 / (S12 : ℝ) ∧
    |Real.sin (θ 1) - (ty12 1 : ℝ) / (S12 : ℝ)| ≤ 1 / (S12 : ℝ) := by
  have hpi1 : (314159265358979 : ℝ) / 100000000000000 < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi2 : Real.pi < (314159265358980 : ℝ) / 100000000000000 := by linarith [Real.pi_lt_d20]
  set x := θ 1
  have hx_eq : x = 2 * Real.pi / 235 := by simp [x, θ]
  set xlo : ℝ := 2 * (314159265358979 / 100000000000000) / 235
  set xhi : ℝ := 2 * (314159265358980 / 100000000000000) / 235
  have hxlo_pos : 0 < xlo := by unfold xlo; norm_num
  have hxlo : xlo < x := by rw [hx_eq]; unfold xlo; linarith
  have hxhi : x < xhi := by rw [hx_eq]; unfold xhi; linarith
  obtain ⟨⟨hclo, hchi⟩, ⟨hslo, hshi⟩⟩ := cos_sin_taylor (hxlo_pos.trans hxlo).le
  have hx1 : tx12 1 = 999642588811 := by decide
  have hy1 : ty12 1 = 26733773315 := by decide
  rw [hx1, hy1]
  have hx0 : 0 ≤ x := (hxlo_pos.trans hxlo).le
  have hxlo0 : 0 ≤ xlo := hxlo_pos.le
  have hx2 : xlo ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ xhi ^ 2 :=
    ⟨pow_le_pow_left₀ hxlo0 hxlo.le 2, pow_le_pow_left₀ hx0 hxhi.le 2⟩
  have hx3 : xlo ^ 3 ≤ x ^ 3 ∧ x ^ 3 ≤ xhi ^ 3 :=
    ⟨pow_le_pow_left₀ hxlo0 hxlo.le 3, pow_le_pow_left₀ hx0 hxhi.le 3⟩
  have hx4 : xlo ^ 4 ≤ x ^ 4 ∧ x ^ 4 ≤ xhi ^ 4 :=
    ⟨pow_le_pow_left₀ hxlo0 hxlo.le 4, pow_le_pow_left₀ hx0 hxhi.le 4⟩
  have hx5 : xlo ^ 5 ≤ x ^ 5 ∧ x ^ 5 ≤ xhi ^ 5 :=
    ⟨pow_le_pow_left₀ hxlo0 hxlo.le 5, pow_le_pow_left₀ hx0 hxhi.le 5⟩
  have hx6 : x ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx0 hxhi.le 6
  have hx7 : x ^ 7 ≤ xhi ^ 7 := pow_le_pow_left₀ hx0 hxhi.le 7
  have hc1 : (999642588810 : ℝ) / 1000000000000 ≤
      1 - xhi ^ 2 / 2 + xlo ^ 4 / 24 - xhi ^ 6 / 720 := by unfold xlo xhi; norm_num
  have hc2 : 1 - xlo ^ 2 / 2 + xhi ^ 4 / 24 ≤
      (999642588812 : ℝ) / 1000000000000 := by unfold xlo xhi; norm_num
  have hs1 : (26733773314 : ℝ) / 1000000000000 ≤
      xlo - xhi ^ 3 / 6 + xlo ^ 5 / 120 - xhi ^ 7 / 5040 := by unfold xlo xhi; norm_num
  have hs2 : xhi - xlo ^ 3 / 6 + xhi ^ 5 / 120 ≤
      (26733773316 : ℝ) / 1000000000000 := by unfold xlo xhi; norm_num
  have hS12 : (S12 : ℝ) = 1000000000000 := by simp only [S12]; norm_num
  rw [hS12]; push_cast
  have h1 : 1 - xhi ^ 2 / 2 + xlo ^ 4 / 24 - xhi ^ 6 / 720 ≤
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 :=
    sub_le_sub (add_le_add (sub_le_sub_left (div_le_div_of_nonneg_right hx2.2 (by norm_num)) 1)
      (div_le_div_of_nonneg_right hx4.1 (by norm_num)))
      (div_le_div_of_nonneg_right hx6 (by norm_num))
  have h2 : 1 - x ^ 2 / 2 + x ^ 4 / 24 ≤ 1 - xlo ^ 2 / 2 + xhi ^ 4 / 24 :=
    add_le_add (sub_le_sub_left (div_le_div_of_nonneg_right hx2.1 (by norm_num)) 1)
      (div_le_div_of_nonneg_right hx4.2 (by norm_num))
  have h3 : xlo - xhi ^ 3 / 6 + xlo ^ 5 / 120 - xhi ^ 7 / 5040 ≤
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 :=
    sub_le_sub (add_le_add (sub_le_sub hxlo.le (div_le_div_of_nonneg_right hx3.2 (by norm_num)))
      (div_le_div_of_nonneg_right hx5.1 (by norm_num)))
      (div_le_div_of_nonneg_right hx7 (by norm_num))
  have h4 : x - x ^ 3 / 6 + x ^ 5 / 120 ≤ xhi - xlo ^ 3 / 6 + xhi ^ 5 / 120 :=
    add_le_add (sub_le_sub hxhi.le (div_le_div_of_nonneg_right hx3.1 (by norm_num)))
      (div_le_div_of_nonneg_right hx5.2 (by norm_num))
  have hc_lo := hc1.trans (h1.trans hclo)
  have hc_hi := (hchi.trans h2).trans hc2
  have hs_lo := hs1.trans (h3.trans hslo)
  have hs_hi := (hshi.trans h4).trans hs2
  exact ⟨abs_le.mpr ⟨by linarith only [hc_lo], by linarith only [hc_hi]⟩,
    abs_le.mpr ⟨by linarith only [hs_lo], by linarith only [hs_hi]⟩⟩

private lemma exp_θ_approx : ∀ k : ℕ, k < N →
    ‖Complex.exp ((θ k : ℂ) * Complex.I) - zhat k‖ ≤ (8 * (k : ℝ) + 2) / (S12 : ℝ)
  | 0, _ => by
      have hx0 : tx12 0 = S12 := by decide
      have hy0 : ty12 0 = 0 := by decide
      have hz : zhat 0 = 1 := by simp [zhat, hx0, hy0, S12]
      have he : Complex.exp ((θ 0 : ℂ) * Complex.I) = 1 := by simp [θ]
      rw [hz, he, sub_self, norm_zero]; simp only [S12]; norm_num
  | k + 1, hk => by
      have ih := exp_θ_approx k (Nat.lt_of_succ_lt hk)
      have hrc := recOK_true
      simp only [recOK, Bool.and_eq_true] at hrc
      have hst := allRange_ok hrc.2 k (Nat.zero_le k) (by have := Nat.lt_of_succ_lt_succ hk; omega)
      simp only [recStepOK, Bool.and_eq_true, iabsLe_iff] at hst
      obtain ⟨⟨⟨hre, him⟩, hck⟩, hsk⟩ := hst
      have hS : (0 : ℝ) < (S12 : ℝ) := by simp only [S12]; norm_num
      set zk := Complex.exp ((θ k : ℂ) * Complex.I)
      set z1 := Complex.exp ((θ 1 : ℂ) * Complex.I)
      have hmul : Complex.exp ((θ (k + 1) : ℂ) * Complex.I) = zk * z1 := by
        simp only [zk, z1, ← Complex.exp_add]; congr 1; unfold θ; push_cast; ring
      have hz1_err : ‖z1 - zhat 1‖ ≤ 2 / (S12 : ℝ) := by
        obtain ⟨hc, hs⟩ := theta1_approx
        have h1 : |(z1 - zhat 1).re| ≤ 1 / (S12 : ℝ) := by
          simpa [z1, zhat_re, exp_ofReal_mul_I_re] using hc
        have h2 : |(z1 - zhat 1).im| ≤ 1 / (S12 : ℝ) := by
          simpa [z1, zhat_im, exp_ofReal_mul_I_im] using hs
        exact (norm_of_re_im_le h1 h2).trans (by ring_nf; exact le_rfl)
      have hzk_norm : ‖zhat k‖ ≤ 2 := by
        have hck' : |(tx12 k : ℝ)| ≤ (S12 : ℝ) := by exact_mod_cast hck
        have hsk' : |(ty12 k : ℝ)| ≤ (S12 : ℝ) := by exact_mod_cast hsk
        have h1 : |(zhat k).re| ≤ 1 := by
          rw [zhat_re, abs_div, abs_of_pos hS]; exact (div_le_one hS).mpr hck'
        have h2 : |(zhat k).im| ≤ 1 := by
          rw [zhat_im, abs_div, abs_of_pos hS]; exact (div_le_one hS).mpr hsk'
        exact (norm_of_re_im_le h1 h2).trans (by norm_num)
      have hround : ‖zhat k * zhat 1 - zhat (k + 1)‖ ≤ 4 / (S12 : ℝ) := by
        have hre' : |(tx12 (k + 1) : ℝ) * S12 - (tx12 k * tx12 1 - ty12 k * ty12 1)| ≤
            2 * (S12 : ℝ) := by exact_mod_cast hre
        have him' : |(ty12 (k + 1) : ℝ) * S12 - (tx12 k * ty12 1 + ty12 k * tx12 1)| ≤
            2 * (S12 : ℝ) := by exact_mod_cast him
        have h1 : |(zhat k * zhat 1 - zhat (k + 1)).re| ≤ 2 / (S12 : ℝ) := by
          simp only [sub_re, mul_re, zhat_re, zhat_im]
          have eq1 : (tx12 k : ℝ) / S12 * (tx12 1 / S12) - ty12 k / S12 * (ty12 1 / S12) -
              tx12 (k + 1) / S12 =
              -((tx12 (k + 1) * S12 - (tx12 k * tx12 1 - ty12 k * ty12 1)) /
                ((S12 : ℝ) * S12)) := by field_simp; ring
          rw [eq1, abs_neg, abs_div, abs_of_pos (mul_pos hS hS),
            div_le_div_iff₀ (mul_pos hS hS) hS]
          calc _ ≤ 2 * (S12 : ℝ) * S12 := mul_le_mul_of_nonneg_right hre' hS.le
            _ = 2 * ((S12 : ℝ) * S12) := by ring
        have h2 : |(zhat k * zhat 1 - zhat (k + 1)).im| ≤ 2 / (S12 : ℝ) := by
          simp only [sub_im, mul_im, zhat_re, zhat_im]
          have eq1 : (tx12 k : ℝ) / S12 * (ty12 1 / S12) + ty12 k / S12 * (tx12 1 / S12) -
              ty12 (k + 1) / S12 =
              -((ty12 (k + 1) * S12 - (tx12 k * ty12 1 + ty12 k * tx12 1)) /
                ((S12 : ℝ) * S12)) := by field_simp; ring
          rw [eq1, abs_neg, abs_div, abs_of_pos (mul_pos hS hS),
            div_le_div_iff₀ (mul_pos hS hS) hS]
          calc _ ≤ 2 * (S12 : ℝ) * S12 := mul_le_mul_of_nonneg_right him' hS.le
            _ = 2 * ((S12 : ℝ) * S12) := by ring
        exact (norm_of_re_im_le h1 h2).trans (by ring_nf; exact le_rfl)
      have hz1_norm : ‖z1‖ = 1 := norm_exp_ofReal_mul_I _
      rw [hmul, show zk * z1 - zhat (k + 1) =
        (zk - zhat k) * z1 + zhat k * (z1 - zhat 1) + (zhat k * zhat 1 - zhat (k + 1)) by ring]
      have ht1 : ‖(zk - zhat k) * z1 + zhat k * (z1 - zhat 1) +
          (zhat k * zhat 1 - zhat (k + 1))‖ ≤
          ‖(zk - zhat k) * z1‖ + ‖zhat k * (z1 - zhat 1)‖ +
            ‖zhat k * zhat 1 - zhat (k + 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_mul, hz1_norm, mul_one, norm_mul] at ht1
      have ht2 : ‖zhat k‖ * ‖z1 - zhat 1‖ ≤ 2 * (2 / (S12 : ℝ)) :=
        mul_le_mul hzk_norm hz1_err (norm_nonneg _) (by norm_num)
      push_cast
      have hfin : (8 * (k : ℝ) + 2) / (S12 : ℝ) + 2 * (2 / (S12 : ℝ)) + 4 / (S12 : ℝ) =
          (8 * ((k : ℝ) + 1) + 2) / (S12 : ℝ) := by ring
      linarith

private lemma pt_coord_approx (k : Fin N) :
    |(pt N k).re - (tx12 k.1 : ℝ) / (S12 : ℝ)| ≤ 2 / 1000000000 ∧
    |(pt N k).im - (ty12 k.1 : ℝ) / (S12 : ℝ)| ≤ 2 / 1000000000 := by
  have h := exp_θ_approx k.1 k.2
  rw [← pt_eq_exp k] at h
  have hk : (k.1 : ℝ) ≤ 234 := by exact_mod_cast Nat.le_pred_of_lt k.2
  have h' : ‖pt N k - zhat k.1‖ ≤ 2 / 1000000000 :=
    h.trans (by simp only [S12]; push_cast; linarith)
  exact ⟨by simpa [sub_re, zhat_re] using (Complex.abs_re_le_norm (pt N k - zhat k.1)).trans h',
    by simpa [sub_im, zhat_im] using (Complex.abs_im_le_norm (pt N k - zhat k.1)).trans h'⟩

private lemma cos_sin_tab7 (m : ℕ) :
    |Real.cos (θ m) - (tx7 m : ℝ) / (S7 : ℝ)| ≤ 2 / (S7 : ℝ) ∧
    |Real.sin (θ m) - (ty7 m : ℝ) / (S7 : ℝ)| ≤ 2 / (S7 : ℝ) := by
  let k : Fin N := ⟨m % N, Nat.mod_lt m (by decide)⟩
  obtain ⟨hc, hs⟩ := pt_coord_approx k
  rw [pt_re] at hc; rw [pt_im] at hs
  rw [cos_θ_mod, sin_θ_mod]
  have htx : tx12 k.1 = tx12 m := by simp [tx12, k]
  have hty : ty12 k.1 = ty12 m := by simp [ty12, k]
  rw [htx] at hc; rw [hty] at hs
  have hdiv_x : 0 ≤ (tx12 m : ℝ) - (tx7 m : ℝ) * 100000 ∧
      (tx12 m : ℝ) - (tx7 m : ℝ) * 100000 ≤ 100000 := by
    have h1 : tx12 m - tx7 m * 100000 = tx12 m % 100000 := by
      unfold tx7; linarith [Int.mul_ediv_add_emod (tx12 m) 100000]
    have h2 : 0 ≤ tx12 m % 100000 := Int.emod_nonneg _ (by decide)
    have h3 : tx12 m % 100000 < 100000 := Int.emod_lt_of_pos _ (by decide)
    exact ⟨by exact_mod_cast (h1.symm ▸ h2), by exact_mod_cast (h1.symm ▸ h3.le)⟩
  have hdiv_y : 0 ≤ (ty12 m : ℝ) - (ty7 m : ℝ) * 100000 ∧
      (ty12 m : ℝ) - (ty7 m : ℝ) * 100000 ≤ 100000 := by
    have h1 : ty12 m - ty7 m * 100000 = ty12 m % 100000 := by
      unfold ty7; linarith [Int.mul_ediv_add_emod (ty12 m) 100000]
    have h2 : 0 ≤ ty12 m % 100000 := Int.emod_nonneg _ (by decide)
    have h3 : ty12 m % 100000 < 100000 := Int.emod_lt_of_pos _ (by decide)
    exact ⟨by exact_mod_cast (h1.symm ▸ h2), by exact_mod_cast (h1.symm ▸ h3.le)⟩
  simp only [S12, S7] at *; push_cast at *
  exact ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩,
    abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩⟩

/-! ### The two nearly internally tangent circles `C₁ = circ 235 0 2` and `C₂ = circ 235 97 219` -/

private def i₁ : Fin N := ⟨0, by decide⟩
private def j₁ : Fin N := ⟨2, by decide⟩
private def i₂ : Fin N := ⟨97, by decide⟩
private def j₂ : Fin N := ⟨219, by decide⟩

private noncomputable def c₁ : ℂ := (pt N i₁ + pt N j₁) / 2
private noncomputable def r₁ : ℝ := ‖pt N i₁ - pt N j₁‖ / 2
private noncomputable def c₂ : ℂ := (pt N i₂ + pt N j₂) / 2
private noncomputable def r₂ : ℝ := ‖pt N i₂ - pt N j₂‖ / 2
private noncomputable def d₀ : ℝ := ‖c₂ - c₁‖

private noncomputable def C₁ : Set ℂ := circ N i₁ j₁
private noncomputable def C₂ : Set ℂ := circ N i₂ j₂
private noncomputable def F₀ : Set ℂ := Metric.ball c₁ r₁ ∩ (Metric.closedBall c₂ r₂)ᶜ
private noncomputable def K₀ : Set ℂ := Metric.closedBall c₁ r₁ ∩ (Metric.ball c₂ r₂)ᶜ

private noncomputable def qx : ℝ := 10260089829 / 10000000000
private noncomputable def qy : ℝ := 259982342 / 10000000000
private noncomputable def ux : ℝ := -9996311995 / 10000000000
private noncomputable def uy : ℝ := 271563065 / 10000000000
private noncomputable def W₀ : ℝ := 3 / 10000000
private noncomputable def H₀ : ℝ := 12 / 100000

private lemma sq_bounds_of_interval {x lo hi : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (0 ≤ lo → lo ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ hi ^ 2) ∧
    (hi ≤ 0 → hi ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ lo ^ 2) := by
  refine ⟨fun hlo => ⟨pow_le_pow_left₀ hlo h1 2, pow_le_pow_left₀ (hlo.trans h1) h2 2⟩,
    fun hhi => ?_⟩
  have h1' : -hi ≤ -x := neg_le_neg h2
  have h2' : -x ≤ -lo := neg_le_neg h1
  have h0 : 0 ≤ -hi := neg_nonneg.mpr hhi
  exact ⟨by simpa using pow_le_pow_left₀ h0 h1' 2,
    by simpa using pow_le_pow_left₀ (h0.trans h1') h2' 2⟩

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hle; push Not at hle
  exact h.not_ge (pow_le_pow_left₀ hb hle 2)

private lemma abs_le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  rw [← sq_abs a] at h
  by_contra hlt; push Not at hlt
  exact h.not_gt (pow_lt_pow_left₀ hlt hb (by decide))

private lemma four_pts_vals :
    tx12 2 = 998570610729 ∧ ty12 2 = 53448436731 ∧
    tx12 97 = -853512099885 ∧ ty12 97 = 521073023049 ∧
    tx12 219 = 909884257719 ∧ ty12 219 = -414862191042 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma c1_c2_bounds :
    |c₁.re - 1998570610729 / 2000000000000| ≤ 1 / 1000000000 ∧
    |c₁.im - 53448436731 / 2000000000000| ≤ 1 / 1000000000 ∧
    |c₂.re - 56372157834 / 2000000000000| ≤ 2 / 1000000000 ∧
    |c₂.im - 106210832007 / 2000000000000| ≤ 2 / 1000000000 ∧
    (26733770 : ℝ) / 1000000000 < r₁ ∧ r₁ < (26733777 : ℝ) / 1000000000 ∧
    (998191035 : ℝ) / 1000000000 < r₂ ∧ r₂ < (998191052 : ℝ) / 1000000000 ∧
    (971457490 : ℝ) / 1000000000 < d₀ ∧ d₀ < (971457510 : ℝ) / 1000000000 := by
  have hp0 : pt N i₁ = 1 := by simp [pt, i₁]
  have hp2 := pt_coord_approx j₁
  have hp97 := pt_coord_approx i₂
  have hp219 := pt_coord_approx j₂
  obtain ⟨hx2, hy2, hx97, hy97, hx219, hy219⟩ := four_pts_vals
  change |(pt N j₁).re - (tx12 2 : ℝ) / S12| ≤ _ ∧ |(pt N j₁).im - (ty12 2 : ℝ) / S12| ≤ _ at hp2
  change |(pt N i₂).re - (tx12 97 : ℝ) / S12| ≤ _ ∧ |(pt N i₂).im - (ty12 97 : ℝ) / S12| ≤ _ at hp97
  change |(pt N j₂).re - (tx12 219 : ℝ) / S12| ≤ _ ∧
    |(pt N j₂).im - (ty12 219 : ℝ) / S12| ≤ _ at hp219
  rw [hx2, hy2] at hp2; rw [hx97, hy97] at hp97; rw [hx219, hy219] at hp219
  simp only [S12] at hp2 hp97 hp219
  norm_num at hp2 hp97 hp219
  have hc1re : |c₁.re - 1998570610729 / 2000000000000| ≤ 1 / 1000000000 := by
    simp only [c₁, hp0, add_re, div_ofNat_re, one_re]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hp2.1).1], by linarith [(abs_le.mp hp2.1).2]⟩
  have hc1im : |c₁.im - 53448436731 / 2000000000000| ≤ 1 / 1000000000 := by
    simp only [c₁, hp0, add_im, div_ofNat_im, one_im]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hp2.2).1], by linarith [(abs_le.mp hp2.2).2]⟩
  have hc2re : |c₂.re - 56372157834 / 2000000000000| ≤ 2 / 1000000000 := by
    simp only [c₂, add_re, div_ofNat_re]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hp97.1).1, (abs_le.mp hp219.1).1],
      by linarith [(abs_le.mp hp97.1).2, (abs_le.mp hp219.1).2]⟩
  have hc2im : |c₂.im - 106210832007 / 2000000000000| ≤ 2 / 1000000000 := by
    simp only [c₂, add_im, div_ofNat_im]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hp97.2).1, (abs_le.mp hp219.2).1],
      by linarith [(abs_le.mp hp97.2).2, (abs_le.mp hp219.2).2]⟩
  have hr1_sq : r₁ ^ 2 = ((1 - (pt N j₁).re) ^ 2 + (0 - (pt N j₁).im) ^ 2) / 4 := by
    simp only [r₁, div_pow, Complex.sq_norm, Complex.normSq_apply, hp0, sub_re, sub_im,
      one_re, one_im]; ring
  have hr1_nn : 0 ≤ r₁ := div_nonneg (norm_nonneg _) (by norm_num)
  obtain ⟨p2a, p2b⟩ := abs_le.mp hp2.1; obtain ⟨p2c, p2d⟩ := abs_le.mp hp2.2
  have s_r1x := (sq_bounds_of_interval (x := 1 - (pt N j₁).re)
    (lo := 1 - 998570610729 / 1000000000000 - 2 / 1000000000)
    (hi := 1 - 998570610729 / 1000000000000 + 2 / 1000000000)
    (by linarith) (by linarith)).1 (by norm_num)
  have s_r1y := (sq_bounds_of_interval (x := (pt N j₁).im)
    (lo := 53448436731 / 1000000000000 - 2 / 1000000000)
    (hi := 53448436731 / 1000000000000 + 2 / 1000000000)
    (by linarith) (by linarith)).1 (by norm_num)
  have hr1_lo : (26733770 : ℝ) / 1000000000 < r₁ :=
    lt_of_sq_lt_sq_nonneg hr1_nn (by rw [hr1_sq, zero_sub, neg_sq]; linarith [s_r1x.1, s_r1y.1])
  have hr1_hi : r₁ < (26733777 : ℝ) / 1000000000 :=
    lt_of_sq_lt_sq_nonneg (by norm_num)
      (by rw [hr1_sq, zero_sub, neg_sq]; linarith [s_r1x.2, s_r1y.2])
  have hr2_sq : r₂ ^ 2 =
      (((pt N j₂).re - (pt N i₂).re) ^ 2 + ((pt N i₂).im - (pt N j₂).im) ^ 2) / 4 := by
    simp only [r₂, div_pow, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]; ring
  have hr2_nn : 0 ≤ r₂ := div_nonneg (norm_nonneg _) (by norm_num)
  obtain ⟨q1a, q1b⟩ := abs_le.mp hp97.1; obtain ⟨q1c, q1d⟩ := abs_le.mp hp97.2
  obtain ⟨q2a, q2b⟩ := abs_le.mp hp219.1; obtain ⟨q2c, q2d⟩ := abs_le.mp hp219.2
  have s_r2x := (sq_bounds_of_interval (x := (pt N j₂).re - (pt N i₂).re)
    (lo := (909884257719 + 853512099885) / 1000000000000 - 4 / 1000000000)
    (hi := (909884257719 + 853512099885) / 1000000000000 + 4 / 1000000000)
    (by linarith) (by linarith)).1 (by norm_num)
  have s_r2y := (sq_bounds_of_interval (x := (pt N i₂).im - (pt N j₂).im)
    (lo := (521073023049 + 414862191042) / 1000000000000 - 4 / 1000000000)
    (hi := (521073023049 + 414862191042) / 1000000000000 + 4 / 1000000000)
    (by linarith) (by linarith)).1 (by norm_num)
  have hr2_lo : (998191035 : ℝ) / 1000000000 < r₂ :=
    lt_of_sq_lt_sq_nonneg hr2_nn (by rw [hr2_sq]; linarith [s_r2x.1, s_r2y.1])
  have hr2_hi : r₂ < (998191052 : ℝ) / 1000000000 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by rw [hr2_sq]; linarith [s_r2x.2, s_r2y.2])
  have hd_sq : d₀ ^ 2 = (c₁.re - c₂.re) ^ 2 + (c₂.im - c₁.im) ^ 2 := by
    simp only [d₀, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]; ring
  have hd_nn : 0 ≤ d₀ := norm_nonneg _
  obtain ⟨c1a, c1b⟩ := abs_le.mp hc1re; obtain ⟨c1c, c1d⟩ := abs_le.mp hc1im
  obtain ⟨c2a, c2b⟩ := abs_le.mp hc2re; obtain ⟨c2c, c2d⟩ := abs_le.mp hc2im
  have s_dx := (sq_bounds_of_interval (x := c₁.re - c₂.re)
    (lo := (1998570610729 - 56372157834) / 2000000000000 - 3 / 1000000000)
    (hi := (1998570610729 - 56372157834) / 2000000000000 + 3 / 1000000000)
    (by linarith) (by linarith)).1 (by norm_num)
  have s_dy := (sq_bounds_of_interval (x := c₂.im - c₁.im)
    (lo := (106210832007 - 53448436731) / 2000000000000 - 3 / 1000000000)
    (hi := (106210832007 - 53448436731) / 2000000000000 + 3 / 1000000000)
    (by linarith) (by linarith)).1 (by norm_num)
  have hd_lo : (971457490 : ℝ) / 1000000000 < d₀ :=
    lt_of_sq_lt_sq_nonneg hd_nn (by rw [hd_sq]; linarith [s_dx.1, s_dy.1])
  have hd_hi : d₀ < (971457510 : ℝ) / 1000000000 :=
    lt_of_sq_lt_sq_nonneg (by norm_num) (by rw [hd_sq]; linarith [s_dx.2, s_dy.2])
  exact ⟨hc1re, hc1im, hc2re, hc2im, hr1_lo, hr1_hi, hr2_lo, hr2_hi, hd_lo, hd_hi⟩

private lemma two_circle_ineqs :
    0 < r₁ ∧ 0 < r₂ ∧ r₁ < r₂ ∧ r₂ - r₁ < d₀ ∧ 0 < d₀ ∧ d₀ < r₂ ∧ r₁ ^ 2 + d₀ ^ 2 < r₂ ^ 2 := by
  obtain ⟨_, _, _, _, hr1l, hr1u, hr2l, hr2u, hdl, hdu⟩ := c1_c2_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h1 : r₁ ^ 2 < (3 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have h2 : d₀ ^ 2 < (98 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have h3 : (998 / 1000 : ℝ) ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  linarith

private lemma C1_ne_C2 : C₁ ≠ C₂ := by
  intro heq
  obtain ⟨hr1, hr2, hlt, _, _, _, _⟩ := two_circle_ineqs
  have hm2 : c₂ + (r₂ : ℂ) ∈ C₂ := by simp [C₂, circ, c₂, r₂]
  have hm2' : c₂ - (r₂ : ℂ) ∈ C₂ := by simp [C₂, circ, c₂, r₂]
  rw [← heq] at hm2 hm2'
  simp only [C₁, circ, Metric.mem_sphere, dist_eq_norm] at hm2 hm2'
  change ‖c₂ + (r₂ : ℂ) - c₁‖ = r₁ at hm2
  change ‖c₂ - (r₂ : ℂ) - c₁‖ = r₁ at hm2'
  have hle := norm_sub_le (c₂ + (r₂ : ℂ) - c₁) (c₂ - (r₂ : ℂ) - c₁)
  have eq2 : (c₂ + (r₂ : ℂ) - c₁) - (c₂ - (r₂ : ℂ) - c₁) = ((2 * r₂ : ℝ) : ℂ) := by
    push_cast; ring
  rw [eq2, hm2, hm2', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
  linarith

private lemma box_enclosure {z : ℂ} (hz : z ∈ K₀) :
    1 < ‖z‖ ∧ ∃ s t : ℝ, |s| ≤ W₀ ∧ |t| ≤ H₀ ∧
      z.re - qx = s * ux - t * uy ∧ z.im - qy = s * uy + t * ux := by
  obtain ⟨hzc1, hzc2⟩ := hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hzc1
  rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hzc2
  obtain ⟨hc1re, hc1im, hc2re, hc2im, hr1l, hr1u, hr2l, hr2u, _, _⟩ := c1_c2_bounds
  have h1sq : (z.re - c₁.re) ^ 2 + (z.im - c₁.im) ^ 2 ≤ r₁ ^ 2 := by
    have hq := pow_le_pow_left₀ (norm_nonneg (z - c₁)) hzc1 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hq
    simp only [sub_re, sub_im] at hq; linarith
  have h2sq : r₂ ^ 2 ≤ (z.re - c₂.re) ^ 2 + (z.im - c₂.im) ^ 2 := by
    have hr2_0 : 0 ≤ r₂ := by linarith
    have hq := pow_le_pow_left₀ hr2_0 hzc2 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hq
    simp only [sub_re, sub_im] at hq; linarith
  set U2 : ℝ := ux ^ 2 + uy ^ 2
  have hU2_pos : 0 < U2 := by simp only [U2, ux, uy]; norm_num
  have hU2_ne : U2 ≠ 0 := hU2_pos.ne'
  set s : ℝ := ((z.re - qx) * ux + (z.im - qy) * uy) / U2
  set t : ℝ := (-(z.re - qx) * uy + (z.im - qy) * ux) / U2
  have hlin_id : ∀ a b : ℝ,
      a = ((a * ux + b * uy) / U2) * ux - ((-a * uy + b * ux) / U2) * uy ∧
      b = ((a * ux + b * uy) / U2) * uy + ((-a * uy + b * ux) / U2) * ux := fun a b => by
    constructor
    · apply mul_right_cancel₀ hU2_ne
      rw [sub_mul, mul_right_comm _ ux U2, div_mul_cancel₀ _ hU2_ne,
        mul_right_comm _ uy U2, div_mul_cancel₀ _ hU2_ne]
      simp only [U2]; ring
    · apply mul_right_cancel₀ hU2_ne
      rw [add_mul, mul_right_comm _ uy U2, div_mul_cancel₀ _ hU2_ne,
        mul_right_comm _ ux U2, div_mul_cancel₀ _ hU2_ne]
      simp only [U2]; ring
  have hrec_re : z.re - qx = s * ux - t * uy := (hlin_id (z.re - qx) (z.im - qy)).1
  have hrec_im : z.im - qy = s * uy + t * ux := (hlin_id (z.re - qx) (z.im - qy)).2
  set s0 : ℝ := ((c₁.re - qx) * ux + (c₁.im - qy) * uy) / U2
  set t0 : ℝ := (-(c₁.re - qx) * uy + (c₁.im - qy) * ux) / U2
  have hc1_re : c₁.re - qx = s0 * ux - t0 * uy := (hlin_id (c₁.re - qx) (c₁.im - qy)).1
  have hc1_im : c₁.im - qy = s0 * uy + t0 * ux := (hlin_id (c₁.re - qx) (c₁.im - qy)).2
  have hiso : ((s - s0) ^ 2 + (t - t0) ^ 2) * U2 ≤ r₁ ^ 2 := by
    have dr : z.re - c₁.re = (s - s0) * ux - (t - t0) * uy := by linarith
    have di : z.im - c₁.im = (s - s0) * uy + (t - t0) * ux := by linarith
    have heq : ((s - s0) ^ 2 + (t - t0) ^ 2) * U2 = (z.re - c₁.re) ^ 2 + (z.im - c₁.im) ^ 2 := by
      rw [dr, di]; simp only [U2]; ring
    linarith
  obtain ⟨a1, a2⟩ := abs_le.mp hc1re; obtain ⟨b1, b2⟩ := abs_le.mp hc1im
  obtain ⟨c1, c2⟩ := abs_le.mp hc2re; obtain ⟨d1, d2⟩ := abs_le.mp hc2im
  have hU2_val : (9999999999 : ℝ) / 10000000000 ≤ U2 ∧ U2 ≤ 1 := by
    simp only [U2, ux, uy]; norm_num
  have hs0_bd : (26733534 : ℝ) / 1000000000 ≤ s0 ∧ s0 ≤ (26733540 : ℝ) / 1000000000 := by
    have hnum1 : (26733534 : ℝ) / 1000000000 ≤ (c₁.re - qx) * ux + (c₁.im - qy) * uy := by
      simp only [qx, qy, ux, uy]; linarith only [a1, a2, b1, b2]
    have hnum2 : (c₁.re - qx) * ux + (c₁.im - qy) * uy ≤
        (26733540 : ℝ) / 1000000000 * ((9999999999 : ℝ) / 10000000000) := by
      simp only [qx, qy, ux, uy]; linarith only [a1, a2, b1, b2]
    refine ⟨(le_div_iff₀ hU2_pos).mpr (by linarith only [hnum1, hU2_val.2]),
      (div_le_iff₀ hU2_pos).mpr (hnum2.trans (mul_le_mul_of_nonneg_left hU2_val.1 (by norm_num)))⟩
  have ht0_bd : |t0| ≤ 3 / 1000000000 := by
    have hn : |-(c₁.re - qx) * uy + (c₁.im - qy) * ux| ≤ 2 / 1000000000 := by
      simp only [qx, qy, ux, uy]; exact abs_le.mpr ⟨by linarith only [a1, a2, b1, b2], by linarith only [a1, a2, b1, b2]⟩
    rw [show t0 = (-(c₁.re - qx) * uy + (c₁.im - qy) * ux) / U2 from rfl,
      abs_div, abs_of_pos hU2_pos, div_le_iff₀ hU2_pos]
    linarith only [hn, hU2_val.1]
  have hr1_2 : r₁ ^ 2 ≤ ((26733777 : ℝ) / 1000000000) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hr1u.le 2
  have hr2_2 : ((998191035 : ℝ) / 1000000000) ^ 2 ≤ r₂ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hr2l.le 2
  have hs_lo : -W₀ ≤ s := by
    have h1 : (s - s0) ^ 2 * U2 ≤ ((26733777 : ℝ) / 1000000000) ^ 2 :=
      (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hU2_pos.le)
        hiso).trans hr1_2
    have h2 : (s - s0) ^ 2 ≤ ((26733780 : ℝ) / 1000000000) ^ 2 := by
      have h3 : (s - s0) ^ 2 * ((9999999999 : ℝ) / 10000000000) ≤ (s - s0) ^ 2 * U2 :=
        mul_le_mul_of_nonneg_left hU2_val.1 (sq_nonneg _)
      linarith only [h1, h3]
    have habs := abs_le_of_sq_le_sq (a := s - s0) (b := 26733780 / 1000000000) (by norm_num) h2
    unfold W₀; linarith only [(abs_le.mp habs).1, hs0_bd.1]
  have ht_crude : |t| ≤ 3 / 100 := by
    have h1 : (t - t0) ^ 2 * ((9999999999 : ℝ) / 10000000000) ≤
        ((26733777 : ℝ) / 1000000000) ^ 2 :=
      ((mul_le_mul_of_nonneg_left hU2_val.1 (sq_nonneg _)).trans
        (le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hU2_pos.le)
          hiso)).trans hr1_2
    have habs := abs_le_of_sq_le_sq (a := t - t0) (b := 28 / 1000) (by norm_num) (by linarith only [h1])
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp habs).1, (abs_le.mp ht0_bd).1],
      by linarith only [(abs_le.mp habs).2, (abs_le.mp ht0_bd).2]⟩
  have hrad2 : 2 * (s * (ux * (c₂.re - c₁.re) + uy * (c₂.im - c₁.im)) +
      t * (-uy * (c₂.re - c₁.re) + ux * (c₂.im - c₁.im)) +
      ((qx - c₁.re) * (c₂.re - c₁.re) + (qy - c₁.im) * (c₂.im - c₁.im))) ≤
      r₁ ^ 2 - r₂ ^ 2 + ((c₂.re - c₁.re) ^ 2 + (c₂.im - c₁.im) ^ 2) := by
    have hrad : 2 * ((z.re - c₁.re) * (c₂.re - c₁.re) + (z.im - c₁.im) * (c₂.im - c₁.im)) ≤
        r₁ ^ 2 - r₂ ^ 2 + ((c₂.re - c₁.re) ^ 2 + (c₂.im - c₁.im) ^ 2) := by linarith only [h1sq, h2sq]
    have zr : z.re - c₁.re = s * ux - t * uy + (qx - c₁.re) := by linarith only [hrec_re]
    have zi : z.im - c₁.im = s * uy + t * ux + (qy - c₁.im) := by linarith only [hrec_im]
    rw [zr, zi] at hrad; linarith only [hrad]
  have hAs : (97 : ℝ) / 100 ≤ ux * (c₂.re - c₁.re) + uy * (c₂.im - c₁.im) := by
    simp only [ux, uy]; linarith only [a1, a2, b1, b2, c1, c2, d1, d2]
  have hAt : |-uy * (c₂.re - c₁.re) + ux * (c₂.im - c₁.im)| ≤ 5 / 1000000000 := by
    simp only [ux, uy]; exact abs_le.mpr ⟨by linarith only [a1, a2, b1, b2, c1, c2, d1, d2], by linarith only [a1, a2, b1, b2, c1, c2, d1, d2]⟩
  have hs_up : s ≤ 2 / 100000000 := by
    have htAt : |t * (-uy * (c₂.re - c₁.re) + ux * (c₂.im - c₁.im))| ≤ 1 / 1000000000 := by
      rw [abs_mul]
      exact (mul_le_mul ht_crude hAt (abs_nonneg _) (by norm_num)).trans (by norm_num)
    set dx0 : ℝ := (56372157834 - 1998570610729) / 2000000000000
    set dy0 : ℝ := (106210832007 - 53448436731) / 2000000000000
    have hdx_e : |(c₂.re - c₁.re) - dx0| ≤ 3 / 1000000000 :=
      abs_le.mpr ⟨by simp only [dx0]; linarith only [a1, a2, c1, c2], by simp only [dx0]; linarith only [a1, a2, c1, c2]⟩
    have hdy_e : |(c₂.im - c₁.im) - dy0| ≤ 3 / 1000000000 :=
      abs_le.mpr ⟨by simp only [dy0]; linarith only [b1, b2, d1, d2], by simp only [dy0]; linarith only [b1, b2, d1, d2]⟩
    have hcd_sq : (c₂.re - c₁.re) ^ 2 + (c₂.im - c₁.im) ^ 2 -
        2 * ((qx - c₁.re) * (c₂.re - c₁.re) + (qy - c₁.im) * (c₂.im - c₁.im)) ≤
        dx0 ^ 2 + dy0 ^ 2 -
          2 * ((qx - 1998570610729 / 2000000000000) * dx0 +
            (qy - 53448436731 / 2000000000000) * dy0) + 12 / 1000000000 := by
      set ex := (c₂.re - c₁.re) - dx0
      set ey := (c₂.im - c₁.im) - dy0
      set fx := c₁.re - 1998570610729 / 2000000000000
      set fy := c₁.im - 53448436731 / 2000000000000
      have hex2 : ex ^ 2 ≤ (3 / 1000000000 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx_e 2
      have hey2 : ey ^ 2 ≤ (3 / 1000000000 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy_e 2
      have hfxex : |fx * ex| ≤ (1 / 1000000000) * (3 / 1000000000) := by
        rw [abs_mul]; exact mul_le_mul hc1re hdx_e (abs_nonneg _) (by norm_num)
      have hfyey : |fy * ey| ≤ (1 / 1000000000) * (3 / 1000000000) := by
        rw [abs_mul]; exact mul_le_mul hc1im hdy_e (abs_nonneg _) (by norm_num)
      have hid : (c₂.re - c₁.re) ^ 2 + (c₂.im - c₁.im) ^ 2 -
          2 * ((qx - c₁.re) * (c₂.re - c₁.re) + (qy - c₁.im) * (c₂.im - c₁.im)) -
          (dx0 ^ 2 + dy0 ^ 2 -
            2 * ((qx - 1998570610729 / 2000000000000) * dx0 +
              (qy - 53448436731 / 2000000000000) * dy0)) =
          ex ^ 2 + ey ^ 2 + 2 * (fx * ex + fy * ey) +
          2 * (dx0 - (qx - 1998570610729 / 2000000000000)) * ex +
          2 * (dy0 - (qy - 53448436731 / 2000000000000)) * ey +
          2 * dx0 * fx + 2 * dy0 * fy := by
        simp only [ex, ey, fx, fy]; ring
      obtain ⟨u1, u2⟩ := abs_le.mp hdx_e; obtain ⟨v1, v2⟩ := abs_le.mp hdy_e
      obtain ⟨w1, w2⟩ := abs_le.mp hc1re; obtain ⟨z1, z2⟩ := abs_le.mp hc1im
      have p1 := (abs_le.mp hfxex).2; have p2 := (abs_le.mp hfyey).2
      have hlin_bd : 2 * (dx0 - (qx - 1998570610729 / 2000000000000)) * ex +
          2 * (dy0 - (qy - 53448436731 / 2000000000000)) * ey +
          2 * dx0 * fx + 2 * dy0 * fy ≤ 11 / 1000000000 := by
        have k1 : 2 * (dx0 - (qx - 1998570610729 / 2000000000000)) * ex ≤ 6 / 1000000000 := by
          set c : ℝ := 2 * (dx0 - (qx - 1998570610729 / 2000000000000))
          have hc1 : (-2 : ℝ) ≤ c := by simp only [c, dx0, qx]; norm_num
          have hc2 : c ≤ 0 := by simp only [c, dx0, qx]; norm_num
          have hu : (-3 : ℝ) / 1000000000 ≤ ex := by linarith only [u1]
          calc c * ex ≤ c * ((-3 : ℝ) / 1000000000) := mul_le_mul_of_nonpos_left hu hc2
            _ ≤ (-2 : ℝ) * ((-3 : ℝ) / 1000000000) := by linarith only [hc1]
            _ = 6 / 1000000000 := by norm_num
        have k2 : 2 * (dy0 - (qy - 53448436731 / 2000000000000)) * ey ≤ 3 / 10000000000 := by
          set c : ℝ := 2 * (dy0 - (qy - 53448436731 / 2000000000000))
          have hc1 : 0 ≤ c := by simp only [c, dy0, qy]; norm_num
          have hc2 : c ≤ 1 / 10 := by simp only [c, dy0, qy]; norm_num
          have hv : ey ≤ 3 / 1000000000 := v2
          calc c * ey ≤ c * (3 / 1000000000) := mul_le_mul_of_nonneg_left hv hc1
            _ ≤ (1 / 10 : ℝ) * (3 / 1000000000) := by linarith only [hc2]
            _ = 3 / 10000000000 := by norm_num
        have k3 : 2 * dx0 * fx ≤ 2 / 1000000000 := by
          have hc1 : (-2 : ℝ) ≤ 2 * dx0 := by simp only [dx0]; norm_num
          have hc2 : 2 * dx0 ≤ 0 := by simp only [dx0]; norm_num
          have hw : (-1 : ℝ) / 1000000000 ≤ fx := by linarith only [w1]
          calc 2 * dx0 * fx ≤ 2 * dx0 * ((-1 : ℝ) / 1000000000) := mul_le_mul_of_nonpos_left hw hc2
            _ ≤ (-2 : ℝ) * ((-1 : ℝ) / 1000000000) := by linarith only [hc1]
            _ = 2 / 1000000000 := by norm_num
        have k4 : 2 * dy0 * fy ≤ 1 / 10000000000 := by
          have hc1 : 0 ≤ 2 * dy0 := by simp only [dy0]; norm_num
          have hc2 : 2 * dy0 ≤ 1 / 10 := by simp only [dy0]; norm_num
          have hz : fy ≤ 1 / 1000000000 := z2
          calc 2 * dy0 * fy ≤ 2 * dy0 * (1 / 1000000000) := mul_le_mul_of_nonneg_left hz hc1
            _ ≤ (1 / 10 : ℝ) * (1 / 1000000000) := by linarith only [hc2]
            _ = 1 / 10000000000 := by norm_num
        linarith only [k1, k2, k3, k4]
      linarith only [hid, hex2, hey2, p1, p2, hlin_bd]
    have hrr : r₁ ^ 2 - r₂ ^ 2 + ((c₂.re - c₁.re) ^ 2 + (c₂.im - c₁.im) ^ 2) -
        2 * ((qx - c₁.re) * (c₂.re - c₁.re) + (qy - c₁.im) * (c₂.im - c₁.im)) ≤
        30 / 1000000000 := by
      have hconst : ((26733777 : ℝ) / 1000000000) ^ 2 - ((998191035 : ℝ) / 1000000000) ^ 2 +
          (dx0 ^ 2 + dy0 ^ 2 -
            2 * ((qx - 1998570610729 / 2000000000000) * dx0 +
              (qy - 53448436731 / 2000000000000) * dy0) + 12 / 1000000000) ≤
          30 / 1000000000 := by
        simp only [dx0, dy0, qx, qy]; norm_num
      linarith only [hr1_2, hr2_2, hcd_sq, hconst]
    have hsA : s * (ux * (c₂.re - c₁.re) + uy * (c₂.im - c₁.im)) ≤ 16 / 1000000000 := by
      linarith only [(abs_le.mp htAt).1, hrad2, hrr]
    by_contra hlt; push Not at hlt
    have hs_nn : 0 ≤ s := le_trans (by norm_num) hlt.le
    have hmul : (2 / 100000000 : ℝ) * (97 / 100) <
        s * (ux * (c₂.re - c₁.re) + uy * (c₂.im - c₁.im)) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt (by norm_num))
        (mul_le_mul_of_nonneg_left hAs hs_nn)
    linarith only [hsA, hmul]
  have hs_abs : |s| ≤ W₀ := abs_le.mpr ⟨hs_lo, by unfold W₀; linarith only [hs_up]⟩
  have ht_abs : |t| ≤ H₀ := by
    have hdiff : (26733514 : ℝ) / 1000000000 ≤ s0 - s := by linarith only [hs0_bd.1, hs_up]
    have hsq1 : ((26733514 : ℝ) / 1000000000) ^ 2 ≤ (s - s0) ^ 2 := by
      rw [show (s - s0) ^ 2 = (s0 - s) ^ 2 by ring]
      exact pow_le_pow_left₀ (by norm_num) hdiff 2
    have h1 : ((s - s0) ^ 2 + (t - t0) ^ 2) * ((9999999999 : ℝ) / 10000000000) ≤
        ((26733777 : ℝ) / 1000000000) ^ 2 :=
      ((mul_le_mul_of_nonneg_left hU2_val.1 (by positivity)).trans hiso).trans hr1_2
    have habs := abs_le_of_sq_le_sq (a := t - t0) (b := 1199 / 10000000) (by norm_num)
      (by linarith only [h1, hsq1])
    unfold H₀
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp habs).1, (abs_le.mp ht0_bd).1],
      by linarith only [(abs_le.mp habs).2, (abs_le.mp ht0_bd).2]⟩
  have hnorm : 1 < ‖z‖ := by
    have hzre : 1 < z.re := by
      obtain ⟨s1, s2⟩ := abs_le.mp hs_abs; obtain ⟨t1, t2⟩ := abs_le.mp ht_abs
      simp only [qx, ux, uy, W₀, H₀] at hrec_re s1 s2 t1 t2; linarith only [hrec_re, s1, s2, t1, t2]
    exact lt_of_lt_of_le hzre ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  exact ⟨hnorm, s, t, hs_abs, ht_abs, hrec_re, hrec_im⟩

/-! ### Finite-interval certificate ruling out all other 27,493 circles -/

private def iqx7 : ℤ := 10260090
private def iqy7 : ℤ := 259982
private def iux7 : ℤ := -9996312
private def iuy7 : ℤ := 271563
private def M1i : ℤ := 5100 * S7
private def EPSi : ℤ := 100 * S7
private def CMINi : ℤ := 200000 * S7

private def Ax7 (a : ℕ) : ℤ := iqx7 - tx7 a
private def Ay7 (a : ℕ) : ℤ := iqy7 - ty7 a
private def g7 (a b : ℕ) : ℤ := Ax7 a * tx7 b + Ay7 a * ty7 b
private def gp7 (a b : ℕ) : ℤ := -Ax7 a * ty7 b + Ay7 a * tx7 b
private def C7 (a : ℕ) : ℤ := Ax7 a * iqx7 + Ay7 a * iqy7

private def certs : BTree (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (3, 55, 58, 89, 147, 236))
  (.leaf (0, 0, 0, 0, 0, 0))) (.node (.leaf (184, 234, 235, 268, 327, 418)) (.leaf (2, 72,
  73, 96, 155, 236)))) (.node (.node (.leaf (153, 235, 236, 253, 312, 387)) (.leaf (3, 40,
  41, 81, 139, 237))) (.node (.leaf (218, 231, 233, 284, 343, 452)) (.leaf (2, 100, 101,
  110, 169, 236))))) (.node (.node (.node (.leaf (139, 235, 236, 246, 305, 373)) (.leaf (5,
  22, 23, 73, 132, 239))) (.node (.leaf (200, 234, 235, 276, 335, 434)) (.leaf (2, 87, 88,
  104, 162, 236)))) (.node (.node (.leaf (168, 235, 236, 261, 319, 402)) (.leaf (3, 56, 57,
  89, 147, 236))) (.leaf (0, 0, 0, 0, 0, 0))))) (.node (.node (.node (.node (.leaf (137,
  235, 236, 245, 304, 370)) (.leaf (9, 11, 12, 69, 128, 242))) (.node (.leaf (192, 234,
  235, 272, 331, 426)) (.leaf (2, 80, 81, 100, 159, 236)))) (.node (.node (.leaf (160, 235,
  236, 257, 316, 394)) (.leaf (3, 48, 49, 85, 143, 237))) (.node (.leaf (0, 0, 0, 0, 0, 0))
  (.leaf (2, 95, 97, 108, 167, 236))))) (.node (.node (.node (.leaf (145, 235, 236, 250,
  308, 379)) (.leaf (4, 31, 32, 77, 135, 238))) (.node (.leaf (209, 233, 234, 280, 339,
  443)) (.leaf (2, 94, 95, 107, 166, 236)))) (.node (.node (.leaf (176, 234, 236, 265, 323,
  410)) (.leaf (2, 64, 65, 92, 151, 236))) (.leaf (0, 0, 0, 0, 0, 0)))))) (.node (.node
  (.node (.node (.node (.leaf (146, 235, 236, 250, 308, 379)) (.leaf (0, 0, 0, 0, 0, 0)))
  (.node (.leaf (188, 234, 235, 270, 329, 422)) (.leaf (2, 76, 77, 98, 157, 236)))) (.node
  (.node (.leaf (156, 235, 236, 255, 314, 390)) (.leaf (3, 44, 45, 83, 141, 237))) (.node
  (.leaf (224, 230, 231, 286, 345, 458)) (.leaf (2, 101, 102, 110, 169, 236))))) (.node
  (.node (.node (.leaf (142, 235, 236, 248, 307, 376)) (.leaf (4, 27, 28, 75, 134, 238)))
  (.node (.leaf (205, 233, 234, 278, 337, 439)) (.leaf (2, 91, 92, 106, 164, 236)))) (.node
  (.node (.leaf (172, 235, 236, 263, 321, 406)) (.leaf (2, 60, 61, 90, 149, 236))) (.leaf
  (0, 0, 0, 0, 0, 0))))) (.node (.node (.node (.node (.leaf (137, 235, 236, 245, 304, 371))
  (.leaf (6, 17, 19, 71, 130, 240))) (.node (.leaf (196, 234, 235, 274, 333, 430)) (.leaf
  (2, 83, 84, 102, 161, 236)))) (.node (.node (.leaf (164, 235, 236, 259, 317, 398)) (.leaf
  (3, 52, 53, 87, 145, 237))) (.leaf (0, 0, 0, 0, 0, 0)))) (.node (.node (.node (.leaf
  (149, 235, 236, 251, 310, 383)) (.leaf (3, 36, 37, 79, 137, 237))) (.node (.leaf (213,
  232, 233, 282, 341, 447)) (.leaf (2, 97, 98, 109, 167, 236)))) (.node (.node (.leaf (180,
  234, 235, 266, 325, 414)) (.leaf (2, 68, 69, 94, 153, 236))) (.leaf (0, 0, 0, 0, 0,
  0))))))) (.node (.node (.node (.node (.node (.node (.leaf (177, 234, 236, 265, 324, 410))
  (.leaf (0, 0, 0, 0, 0, 0))) (.node (.leaf (186, 234, 235, 269, 328, 420)) (.leaf (2, 74,
  75, 97, 156, 236)))) (.node (.node (.leaf (155, 235, 236, 254, 313, 389)) (.leaf (3, 42,
  43, 82, 140, 237))) (.node (.leaf (221, 231, 232, 285, 344, 455)) (.leaf (2, 100, 102,
  110, 169, 236))))) (.node (.node (.node (.leaf (141, 235, 236, 247, 306, 374)) (.leaf (4,
  25, 26, 74, 133, 238))) (.node (.leaf (203, 233, 234, 277, 336, 436)) (.leaf (2, 89, 90,
  105, 163, 236)))) (.node (.node (.leaf (170, 235, 236, 262, 320, 404)) (.leaf (2, 58, 59,
  89, 148, 236))) (.leaf (0, 0, 0, 0, 0, 0))))) (.node (.node (.node (.node (.leaf (136,
  235, 236, 245, 304, 370)) (.leaf (7, 15, 16, 70, 129, 240))) (.node (.leaf (194, 234,
  235, 273, 332, 428)) (.leaf (2, 81, 83, 101, 160, 236)))) (.node (.node (.leaf (162, 235,
  236, 258, 317, 396)) (.leaf (3, 50, 51, 86, 144, 237))) (.node (.leaf (0, 0, 0, 0, 0, 0))
  (.leaf (2, 80, 82, 101, 159, 236))))) (.node (.node (.node (.leaf (147, 235, 236, 250,
  309, 381)) (.leaf (4, 33, 34, 78, 136, 237))) (.node (.leaf (211, 233, 234, 281, 340,
  445)) (.leaf (2, 96, 97, 108, 167, 236)))) (.node (.node (.leaf (178, 234, 235, 265, 324,
  412)) (.leaf (2, 66, 67, 93, 152, 236))) (.leaf (0, 0, 0, 0, 0, 0)))))) (.node (.node
  (.node (.node (.node (.leaf (139, 235, 236, 246, 305, 372)) (.leaf (0, 0, 0, 0, 0, 0)))
  (.node (.leaf (190, 234, 235, 271, 330, 424)) (.leaf (2, 78, 79, 99, 158, 236)))) (.node
  (.node (.leaf (158, 235, 236, 256, 315, 392)) (.leaf (3, 46, 47, 84, 142, 237))) (.node
  (.leaf (0, 0, 0, 0, 0, 0)) (.leaf (2, 100, 101, 110, 169, 236))))) (.node (.node (.node
  (.leaf (144, 235, 236, 249, 307, 378)) (.leaf (4, 29, 30, 76, 135, 238))) (.node (.leaf
  (207, 233, 234, 279, 338, 441)) (.leaf (2, 92, 93, 106, 165, 236)))) (.node (.node (.leaf
  (174, 235, 236, 264, 322, 408)) (.leaf (2, 62, 63, 91, 150, 236))) (.leaf (0, 0, 0, 0, 0,
  0))))) (.node (.node (.node (.node (.leaf (138, 235, 236, 246, 304, 372)) (.leaf (5, 20,
  21, 72, 131, 239))) (.node (.leaf (198, 234, 235, 275, 334, 432)) (.leaf (2, 85, 86, 103,
  162, 236)))) (.node (.node (.leaf (166, 235, 236, 260, 318, 400)) (.leaf (3, 54, 55, 88,
  146, 237))) (.leaf (0, 0, 0, 0, 0, 0)))) (.node (.node (.node (.leaf (151, 235, 236, 252,
  311, 385)) (.leaf (3, 38, 39, 80, 138, 237))) (.node (.leaf (216, 232, 233, 283, 342,
  450)) (.leaf (2, 99, 100, 109, 168, 236)))) (.node (.node (.leaf (182, 234, 235, 267,
  326, 416)) (.leaf (2, 70, 71, 95, 154, 236))) (.leaf (0, 0, 0, 0, 0, 0)))))))) (.node
  (.node (.node (.node (.node (.node (.node (.leaf (0, 0, 0, 0, 0, 0)) (.leaf (0, 0, 0, 0,
  0, 0))) (.node (.leaf (185, 234, 235, 269, 328, 419)) (.leaf (2, 73, 74, 97, 155, 236))))
  (.node (.node (.leaf (154, 235, 236, 254, 312, 388)) (.leaf (3, 41, 42, 81, 140, 237)))
  (.node (.leaf (220, 231, 232, 285, 343, 453)) (.leaf (2, 100, 101, 110, 169, 236)))))
  (.node (.node (.node (.leaf (140, 235, 236, 247, 305, 374)) (.leaf (5, 24, 25, 73, 132,
  238))) (.node (.leaf (201, 233, 235, 277, 335, 435)) (.leaf (2, 88, 89, 104, 163, 236))))
  (.node (.node (.leaf (169, 235, 236, 261, 320, 403)) (.leaf (2, 57, 58, 89, 148, 236)))
  (.leaf (0, 0, 0, 0, 0, 0))))) (.node (.node (.node (.node (.leaf (136, 235, 236, 245,
  304, 370)) (.leaf (7, 13, 14, 69, 128, 241))) (.node (.leaf (193, 234, 235, 273, 332,
  427)) (.leaf (2, 81, 82, 101, 159, 236)))) (.node (.node (.leaf (161, 235, 236, 257, 316,
  395)) (.leaf (3, 49, 50, 85, 144, 237))) (.node (.leaf (0, 0, 0, 0, 0, 0)) (.leaf (2, 91,
  92, 106, 164, 236))))) (.node (.node (.node (.leaf (146, 235, 236, 250, 309, 380)) (.leaf
  (4, 32, 33, 77, 136, 238))) (.node (.leaf (210, 233, 234, 281, 339, 444)) (.leaf (2, 95,
  96, 108, 166, 236)))) (.node (.node (.leaf (177, 234, 236, 265, 324, 411)) (.leaf (2, 65,
  66, 93, 152, 236))) (.leaf (0, 0, 0, 0, 0, 0)))))) (.node (.node (.node (.node (.node
  (.leaf (141, 235, 236, 247, 306, 375)) (.leaf (0, 0, 0, 0, 0, 0))) (.node (.leaf (189,
  234, 235, 271, 330, 423)) (.leaf (2, 77, 78, 99, 157, 236)))) (.node (.node (.leaf (157,
  235, 236, 255, 314, 391)) (.leaf (3, 45, 46, 83, 142, 237))) (.node (.leaf (227, 228,
  229, 287, 345, 460)) (.leaf (2, 100, 101, 110, 169, 236))))) (.node (.node (.node (.leaf
  (143, 235, 236, 248, 307, 377)) (.leaf (4, 28, 29, 75, 134, 238))) (.node (.leaf (206,
  233, 234, 279, 337, 440)) (.leaf (2, 92, 93, 106, 165, 236)))) (.node (.node (.leaf (173,
  235, 236, 263, 322, 407)) (.leaf (2, 61, 62, 91, 150, 236))) (.leaf (0, 0, 0, 0, 0,
  0))))) (.node (.node (.node (.node (.leaf (137, 235, 236, 245, 304, 371)) (.leaf (5, 19,
  20, 71, 130, 239))) (.node (.leaf (197, 234, 235, 275, 334, 431)) (.leaf (2, 84, 85, 102,
  161, 236)))) (.node (.node (.leaf (165, 235, 236, 259, 318, 399)) (.leaf (3, 53, 54, 87,
  146, 237))) (.leaf (0, 0, 0, 0, 0, 0)))) (.node (.node (.node (.leaf (150, 235, 236, 252,
  310, 384)) (.leaf (3, 37, 38, 79, 138, 237))) (.node (.leaf (215, 232, 233, 283, 341,
  449)) (.leaf (2, 98, 99, 109, 168, 236)))) (.node (.node (.leaf (181, 234, 235, 267, 326,
  415)) (.leaf (2, 69, 70, 95, 154, 236))) (.leaf (0, 0, 0, 0, 0, 0))))))) (.node (.node
  (.node (.node (.node (.node (.leaf (155, 235, 236, 254, 313, 388)) (.leaf (0, 0, 0, 0, 0,
  0))) (.node (.leaf (187, 234, 235, 270, 329, 421)) (.leaf (2, 75, 76, 98, 156, 236))))
  (.node (.node (.leaf (156, 235, 236, 254, 313, 389)) (.leaf (3, 43, 44, 82, 141, 237)))
  (.node (.leaf (222, 230, 231, 286, 344, 456)) (.leaf (2, 101, 102, 110, 169, 236)))))
  (.node (.node (.node (.leaf (141, 235, 236, 247, 306, 375)) (.leaf (4, 26, 27, 74, 133,
  238))) (.node (.leaf (204, 233, 234, 278, 336, 438)) (.leaf (2, 90, 91, 105, 164, 236))))
  (.node (.node (.leaf (171, 235, 236, 262, 321, 405)) (.leaf (2, 59, 60, 90, 149, 236)))
  (.leaf (0, 0, 0, 0, 0, 0))))) (.node (.node (.node (.node (.leaf (136, 235, 236, 245,
  304, 370)) (.leaf (6, 16, 17, 70, 129, 240))) (.node (.leaf (195, 234, 235, 274, 333,
  429)) (.leaf (2, 82, 83, 101, 160, 236)))) (.node (.node (.leaf (163, 235, 236, 258, 317,
  397)) (.leaf (3, 51, 52, 86, 145, 237))) (.leaf (0, 0, 0, 0, 0, 0)))) (.node (.node
  (.node (.leaf (148, 235, 236, 251, 310, 382)) (.leaf (3, 34, 36, 78, 137, 237))) (.node
  (.leaf (212, 233, 234, 282, 340, 446)) (.leaf (2, 96, 98, 108, 167, 236)))) (.node (.node
  (.leaf (179, 234, 235, 266, 325, 413)) (.leaf (2, 67, 68, 94, 153, 236))) (.leaf (0, 0,
  0, 0, 0, 0)))))) (.node (.node (.node (.node (.node (.leaf (137, 235, 236, 245, 304,
  371)) (.leaf (0, 0, 0, 0, 0, 0))) (.node (.leaf (191, 234, 235, 272, 331, 425)) (.leaf
  (2, 79, 80, 100, 158, 236)))) (.node (.node (.leaf (159, 235, 236, 256, 315, 393)) (.leaf
  (3, 47, 48, 84, 143, 237))) (.node (.leaf (0, 0, 0, 0, 0, 0)) (.leaf (2, 98, 99, 109,
  168, 236))))) (.node (.node (.node (.leaf (145, 235, 236, 249, 308, 379)) (.leaf (4, 30,
  31, 76, 135, 238))) (.node (.leaf (208, 233, 234, 280, 338, 442)) (.leaf (2, 93, 94, 107,
  166, 236)))) (.node (.node (.leaf (175, 235, 236, 264, 323, 409)) (.leaf (2, 63, 64, 92,
  151, 236))) (.leaf (0, 0, 0, 0, 0, 0))))) (.node (.node (.node (.node (.leaf (138, 235,
  236, 246, 305, 372)) (.leaf (5, 21, 22, 72, 131, 239))) (.node (.leaf (199, 234, 235,
  276, 335, 433)) (.leaf (2, 86, 87, 103, 162, 236)))) (.node (.node (.leaf (167, 235, 236,
  260, 319, 401)) (.leaf (3, 55, 56, 88, 147, 237))) (.leaf (0, 0, 0, 0, 0, 0)))) (.node
  (.node (.node (.leaf (152, 235, 236, 253, 311, 386)) (.leaf (3, 39, 40, 80, 139, 237)))
  (.node (.leaf (217, 232, 233, 284, 342, 451)) (.leaf (2, 99, 100, 110, 168, 236))))
  (.node (.node (.leaf (183, 234, 235, 268, 327, 417)) (.leaf (2, 71, 72, 96, 155, 236)))
  (.leaf (0, 0, 0, 0, 0, 0)))))))))

private def specials : List (ℕ × ℕ) := [(0, 56), (0, 57), (2, 176), (3, 154), (4, 145), (6, 138), (8, 136), (18, 140), (35, 155), (81, 234), (82, 202), (96, 232), (101, 226)]

private def iabs (x : ℤ) : ℤ := if decide (x < 0) then -x else x

private lemma iabs_eq (x : ℤ) : iabs x = |x| := by
  unfold iabs; split_ifs with h
  · simp [decide_eq_true_eq] at h; exact (abs_of_neg h).symm
  · simp [decide_eq_true_eq] at h; exact (abs_of_nonneg h).symm

private def isAllowedGap (a bm : ℕ) : Bool :=
  if a == bm then true
  else
    let lo := if Nat.ble a bm then a else bm
    let hi := if Nat.ble a bm then bm else a
    ((lo == 0) && (hi == 2)) || ((lo == 97) && (hi == 219)) ||
      specials.any (fun p => (p.1 == lo) && (p.2 == hi))

private def rangeAllowed (a l r : ℕ) : Bool :=
  allRange (fun d => isAllowedGap a ((l + d) % N)) 0 (r - l)

private def rowOK (a : ℕ) : Bool :=
  let (p1, p2, q1, m1, m2, q2) := certs.get a
  let Ca := C7 a
  if q2 == 0 then
    let lhs := Ca - M1i
    let rhs := (Ax7 a * Ax7 a + Ay7 a * Ay7 a) * (S7 * S7) + 40 * (S7 * S7 * S7)
    decide (0 < lhs) && decide (rhs ≤ lhs * lhs)
  else
    decide (CMINi ≤ Ca) &&
      Nat.blt p1 N && Nat.ble p1 p2 && Nat.ble (p2 - p1) 116 &&
      Nat.blt p2 q1 && Nat.ble q1 m1 && Nat.ble (m1 - q1) 116 &&
      Nat.ble m1 m2 && Nat.ble (m2 - m1) 116 &&
      Nat.ble m2 q2 && Nat.ble (q2 - m2) 116 && Nat.blt q2 (p1 + N) &&
      decide (Ca + M1i ≤ g7 a p1) && decide (Ca + M1i ≤ g7 a p2) &&
      decide (g7 a q1 ≤ Ca - M1i) && decide (EPSi ≤ -gp7 a q1) && decide (EPSi ≤ -gp7 a m1) &&
      decide (EPSi ≤ -g7 a m1) && decide (EPSi ≤ -g7 a m2) &&
      decide (EPSi ≤ gp7 a m2) && decide (EPSi ≤ gp7 a q2) && decide (g7 a q2 ≤ Ca - M1i) &&
      rangeAllowed a (p2 + 1) q1 &&
      rangeAllowed a (q2 + 1) (p1 + N)

private def specialPairOK (pr : ℕ × ℕ) : Bool :=
  let a := pr.1
  let b := pr.2
  let f0 := Ax7 a * Ax7 b + Ay7 a * Ay7 b
  let sx := Ax7 a + Ax7 b
  let sy := Ay7 a + Ay7 b
  let g1 := iux7 * sx + iuy7 * sy
  let g2 := -iuy7 * sx + iux7 * sy
  decide (3 * iabs g1 + 1200 * iabs g2 + 50 * S7 * S7 ≤ iabs f0 * S7)

private def allCertsOK : Bool :=
  allRange rowOK 0 N && specials.all specialPairOK

private lemma allCertsOK_true : allCertsOK = true := by decide

private lemma approx7_helpers (a b : ℕ) :
    |(qx - Real.cos (θ a)) - (Ax7 a : ℝ) / (S7 : ℝ)| ≤ 3 / (S7 : ℝ) ∧
    |(qy - Real.sin (θ a)) - (Ay7 a : ℝ) / (S7 : ℝ)| ≤ 3 / (S7 : ℝ) ∧
    |qx - Real.cos (θ a)| ≤ 21 / 10 ∧ |qy - Real.sin (θ a)| ≤ 11 / 10 ∧
    |(qx - Real.cos (θ a)) * Real.cos (θ b) + (qy - Real.sin (θ a)) * Real.sin (θ b) -
      (g7 a b : ℝ) / ((S7 : ℝ) ^ 2)| ≤ 2 / 1000000 ∧
    |-(qx - Real.cos (θ a)) * Real.sin (θ b) + (qy - Real.sin (θ a)) * Real.cos (θ b) -
      (gp7 a b : ℝ) / ((S7 : ℝ) ^ 2)| ≤ 2 / 1000000 ∧
    |(qx - Real.cos (θ a)) * qx + (qy - Real.sin (θ a)) * qy -
      (C7 a : ℝ) / ((S7 : ℝ) ^ 2)| ≤ 2 / 1000000 := by
  set Ax : ℝ := qx - Real.cos (θ a)
  set Ay : ℝ := qy - Real.sin (θ a)
  obtain ⟨hca, hsa⟩ := cos_sin_tab7 a
  obtain ⟨hcb, hsb⟩ := cos_sin_tab7 b
  have hqx : |qx - (iqx7 : ℝ) / (S7 : ℝ)| ≤ 1 / (S7 : ℝ) := by
    simp only [qx, iqx7, S7]; norm_num
  have hqy : |qy - (iqy7 : ℝ) / (S7 : ℝ)| ≤ 1 / (S7 : ℝ) := by
    simp only [qy, iqy7, S7]; norm_num
  have h123 : (1 : ℝ) / S7 + 2 / S7 = 3 / S7 := by ring
  have hAx : |Ax - (Ax7 a : ℝ) / (S7 : ℝ)| ≤ 3 / (S7 : ℝ) := by
    simp only [Ax, Ax7, Int.cast_sub, sub_div]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hqx).1, (abs_le.mp hca).2, h123],
      by linarith only [(abs_le.mp hqx).2, (abs_le.mp hca).1, h123]⟩
  have hAy : |Ay - (Ay7 a : ℝ) / (S7 : ℝ)| ≤ 3 / (S7 : ℝ) := by
    simp only [Ay, Ay7, Int.cast_sub, sub_div]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hqy).1, (abs_le.mp hsa).2, h123],
      by linarith only [(abs_le.mp hqy).2, (abs_le.mp hsa).1, h123]⟩
  have hAx_bd : |Ax| ≤ 21 / 10 := by
    have := Real.abs_cos_le_one (θ a); simp only [Ax, qx]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp this).2], by linarith [(abs_le.mp this).1]⟩
  have hAy_bd : |Ay| ≤ 11 / 10 := by
    have := Real.abs_sin_le_one (θ a); simp only [Ay, qy]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp this).2], by linarith [(abs_le.mp this).1]⟩
  have hprod : ∀ (x xh y yh bx by_ ex ey : ℝ),
      |x - xh| ≤ ex → |y - yh| ≤ ey → |x| ≤ bx → |yh| ≤ by_ →
      |x * y - xh * yh| ≤ bx * ey + by_ * ex := fun x xh y yh bx by_ ex ey h1 h2 h3 h4 => by
    rw [show x * y - xh * yh = x * (y - yh) + (x - xh) * yh by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3),
      mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1)]
  have hcb_bd : |(tx7 b : ℝ) / (S7 : ℝ)| ≤ 11 / 10 := by
    have := Real.abs_cos_le_one (θ b); simp only [S7, Int.cast_ofNat] at hcb ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp this).1, (abs_le.mp hcb).2],
      by linarith [(abs_le.mp this).2, (abs_le.mp hcb).1]⟩
  have hsb_bd : |(ty7 b : ℝ) / (S7 : ℝ)| ≤ 11 / 10 := by
    have := Real.abs_sin_le_one (θ b); simp only [S7, Int.cast_ofNat] at hsb ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp this).1, (abs_le.mp hsb).2],
      by linarith [(abs_le.mp this).2, (abs_le.mp hsb).1]⟩
  have hg : |Ax * Real.cos (θ b) + Ay * Real.sin (θ b) - (g7 a b : ℝ) / ((S7 : ℝ) ^ 2)| ≤
      2 / 1000000 := by
    have p1 := hprod _ _ _ _ _ _ _ _ hAx hcb hAx_bd hcb_bd
    have p2 := hprod _ _ _ _ _ _ _ _ hAy hsb hAy_bd hsb_bd
    rw [show Ax * Real.cos (θ b) + Ay * Real.sin (θ b) - (g7 a b : ℝ) / ((S7 : ℝ) ^ 2) =
        (Ax * Real.cos (θ b) - (Ax7 a : ℝ) / S7 * ((tx7 b : ℝ) / S7)) +
        (Ay * Real.sin (θ b) - (Ay7 a : ℝ) / S7 * ((ty7 b : ℝ) / S7)) by
      simp only [g7, Int.cast_add, Int.cast_mul]; ring]
    have := abs_add_le (Ax * Real.cos (θ b) - (Ax7 a : ℝ) / S7 * ((tx7 b : ℝ) / S7))
      (Ay * Real.sin (θ b) - (Ay7 a : ℝ) / S7 * ((ty7 b : ℝ) / S7))
    simp only [S7, Int.cast_ofNat] at p1 p2 this ⊢; linarith
  have hgp : |-Ax * Real.sin (θ b) + Ay * Real.cos (θ b) - (gp7 a b : ℝ) / ((S7 : ℝ) ^ 2)| ≤
      2 / 1000000 := by
    have p1 := hprod _ _ _ _ _ _ _ _ hAx hsb hAx_bd hsb_bd
    have p2 := hprod _ _ _ _ _ _ _ _ hAy hcb hAy_bd hcb_bd
    rw [show -Ax * Real.sin (θ b) + Ay * Real.cos (θ b) - (gp7 a b : ℝ) / ((S7 : ℝ) ^ 2) =
        -(Ax * Real.sin (θ b) - (Ax7 a : ℝ) / S7 * ((ty7 b : ℝ) / S7)) +
        (Ay * Real.cos (θ b) - (Ay7 a : ℝ) / S7 * ((tx7 b : ℝ) / S7)) by
      simp only [gp7, Int.cast_add, Int.cast_mul, Int.cast_neg]; ring]
    have := abs_add_le (-(Ax * Real.sin (θ b) - (Ax7 a : ℝ) / S7 * ((ty7 b : ℝ) / S7)))
      (Ay * Real.cos (θ b) - (Ay7 a : ℝ) / S7 * ((tx7 b : ℝ) / S7))
    rw [abs_neg] at this
    simp only [S7, Int.cast_ofNat] at p1 p2 this ⊢; linarith
  have hC : |Ax * qx + Ay * qy - (C7 a : ℝ) / ((S7 : ℝ) ^ 2)| ≤ 2 / 1000000 := by
    have hqx_bd : |(iqx7 : ℝ) / (S7 : ℝ)| ≤ 11 / 10 := by simp only [iqx7, S7]; norm_num
    have hqy_bd : |(iqy7 : ℝ) / (S7 : ℝ)| ≤ 1 / 10 := by simp only [iqy7, S7]; norm_num
    have p1 := hprod _ _ _ _ _ _ _ _ hAx hqx hAx_bd hqx_bd
    have p2 := hprod _ _ _ _ _ _ _ _ hAy hqy hAy_bd hqy_bd
    rw [show Ax * qx + Ay * qy - (C7 a : ℝ) / ((S7 : ℝ) ^ 2) =
        (Ax * qx - (Ax7 a : ℝ) / S7 * ((iqx7 : ℝ) / S7)) +
        (Ay * qy - (Ay7 a : ℝ) / S7 * ((iqy7 : ℝ) / S7)) by
      simp only [C7, Int.cast_add, Int.cast_mul]; ring]
    have := abs_add_le (Ax * qx - (Ax7 a : ℝ) / S7 * ((iqx7 : ℝ) / S7))
      (Ay * qy - (Ay7 a : ℝ) / S7 * ((iqy7 : ℝ) / S7))
    simp only [S7, Int.cast_ofNat] at p1 p2 this ⊢; linarith
  exact ⟨hAx, hAy, hAx_bd, hAy_bd, hg, hgp, hC⟩

private lemma abs_add4_le (w1 w2 w3 w4 : ℝ) :
    |w1 + w2 + w3 + w4| ≤ |w1| + |w2| + |w3| + |w4| :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private lemma special_pair_sep {a b : Fin N} (hsp : (a.1, b.1) ∈ specials)
    {z : ℂ} (hz : z ∈ K₀) : z ∉ circ N a b := by
  obtain ⟨_, s, t, hs, ht, hzr, hzi⟩ := box_enclosure hz
  have hall := allCertsOK_true
  simp only [allCertsOK, Bool.and_eq_true, List.all_eq_true] at hall
  have hok := hall.2 (a.1, b.1) hsp
  simp only [specialPairOK, decide_eq_true_eq, iabs_eq] at hok
  have hokR : 3 * |(iux7 : ℝ) * (Ax7 a.1 + Ax7 b.1) + (iuy7 : ℝ) * (Ay7 a.1 + Ay7 b.1)| +
      1200 * |-(iuy7 : ℝ) * (Ax7 a.1 + Ax7 b.1) + (iux7 : ℝ) * (Ay7 a.1 + Ay7 b.1)| +
      50 * (S7 : ℝ) * S7 ≤
      |(Ax7 a.1 : ℝ) * Ax7 b.1 + (Ay7 a.1 : ℝ) * Ay7 b.1| * S7 := by
    exact_mod_cast hok
  obtain ⟨hAxa, hAya, hAxa_b, hAya_b, _, _, _⟩ := approx7_helpers a.1 0
  obtain ⟨hAxb, hAyb, hAxb_b, hAyb_b, _, _, _⟩ := approx7_helpers b.1 0
  set Axa := qx - Real.cos (θ a.1)
  set Aya := qy - Real.sin (θ a.1)
  set Axb := qx - Real.cos (θ b.1)
  set Ayb := qy - Real.sin (θ b.1)
  rw [circ, mem_sphere_diam_iff, pt_re, pt_im, pt_re, pt_im]
  have hexp : (z.re - Real.cos (θ a.1)) * (z.re - Real.cos (θ b.1)) +
      (z.im - Real.sin (θ a.1)) * (z.im - Real.sin (θ b.1)) =
      (Axa * Axb + Aya * Ayb) +
      s * (ux * (Axa + Axb) + uy * (Aya + Ayb)) +
      t * (-uy * (Axa + Axb) + ux * (Aya + Ayb)) +
      (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2) := by
    have ra : z.re - Real.cos (θ a.1) = Axa + s * ux - t * uy := by linarith
    have rb : z.re - Real.cos (θ b.1) = Axb + s * ux - t * uy := by linarith
    have ia : z.im - Real.sin (θ a.1) = Aya + s * uy + t * ux := by linarith
    have ib : z.im - Real.sin (θ b.1) = Ayb + s * uy + t * ux := by linarith
    rw [ra, rb, ia, ib]; ring
  set f0 := Axa * Axb + Aya * Ayb
  set f0h := ((Ax7 a.1 : ℝ) * Ax7 b.1 + (Ay7 a.1 : ℝ) * Ay7 b.1) / ((S7 : ℝ) ^ 2)
  have hf0 : |f0 - f0h| ≤ 3 / 1000000 := by
    have hAxbh : |(Ax7 b.1 : ℝ) / S7| ≤ 22 / 10 := by
      simp only [S7, Int.cast_ofNat] at hAxb hAxb_b ⊢
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hAxb_b).1, (abs_le.mp hAxb).2],
        by linarith [(abs_le.mp hAxb_b).2, (abs_le.mp hAxb).1]⟩
    have hAybh : |(Ay7 b.1 : ℝ) / S7| ≤ 12 / 10 := by
      simp only [S7, Int.cast_ofNat] at hAyb hAyb_b ⊢
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hAyb_b).1, (abs_le.mp hAyb).2],
        by linarith [(abs_le.mp hAyb_b).2, (abs_le.mp hAyb).1]⟩
    rw [show f0 - f0h = Axa * (Axb - (Ax7 b.1 : ℝ) / S7) +
        (Axa - (Ax7 a.1 : ℝ) / S7) * ((Ax7 b.1 : ℝ) / S7) +
        Aya * (Ayb - (Ay7 b.1 : ℝ) / S7) +
        (Aya - (Ay7 a.1 : ℝ) / S7) * ((Ay7 b.1 : ℝ) / S7) by simp only [f0, f0h]; ring]
    have := abs_add4_le (Axa * (Axb - (Ax7 b.1 : ℝ) / S7))
      ((Axa - (Ax7 a.1 : ℝ) / S7) * ((Ax7 b.1 : ℝ) / S7))
      (Aya * (Ayb - (Ay7 b.1 : ℝ) / S7))
      ((Aya - (Ay7 a.1 : ℝ) / S7) * ((Ay7 b.1 : ℝ) / S7))
    rw [abs_mul, abs_mul, abs_mul, abs_mul] at this
    have t1 := mul_le_mul hAxa_b hAxb (abs_nonneg _) (by norm_num)
    have t2 := mul_le_mul hAxa hAxbh (abs_nonneg _) (by simp only [S7]; norm_num)
    have t3 := mul_le_mul hAya_b hAyb (abs_nonneg _) (by norm_num)
    have t4 := mul_le_mul hAya hAybh (abs_nonneg _) (by simp only [S7]; norm_num)
    simp only [S7, Int.cast_ofNat] at t1 t2 t3 t4 this ⊢; linarith
  set g1 := ux * (Axa + Axb) + uy * (Aya + Ayb)
  set g1h := ((iux7 : ℝ) * (Ax7 a.1 + Ax7 b.1) + (iuy7 : ℝ) * (Ay7 a.1 + Ay7 b.1)) / ((S7 : ℝ) ^ 2)
  set g2 := -uy * (Axa + Axb) + ux * (Aya + Ayb)
  set g2h := (-(iuy7 : ℝ) * (Ax7 a.1 + Ax7 b.1) + (iux7 : ℝ) * (Ay7 a.1 + Ay7 b.1)) / ((S7 : ℝ) ^ 2)
  have h336 : (3 : ℝ) / S7 + 3 / S7 = 6 / S7 := by ring
  have hsx : |(Axa + Axb) - ((Ax7 a.1 : ℝ) + Ax7 b.1) / S7| ≤ 6 / S7 := by
    rw [add_div]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hAxa).1, (abs_le.mp hAxb).1, h336],
      by linarith only [(abs_le.mp hAxa).2, (abs_le.mp hAxb).2, h336]⟩
  have hsy : |(Aya + Ayb) - ((Ay7 a.1 : ℝ) + Ay7 b.1) / S7| ≤ 6 / S7 := by
    rw [add_div]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hAya).1, (abs_le.mp hAyb).1, h336],
      by linarith only [(abs_le.mp hAya).2, (abs_le.mp hAyb).2, h336]⟩
  have hsxh : |((Ax7 a.1 : ℝ) + Ax7 b.1) / S7| ≤ 43 / 10 := by
    simp only [S7, Int.cast_ofNat] at hsx hAxa_b hAxb_b ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hAxa_b).1, (abs_le.mp hAxb_b).1, (abs_le.mp hsx).2],
      by linarith [(abs_le.mp hAxa_b).2, (abs_le.mp hAxb_b).2, (abs_le.mp hsx).1]⟩
  have hsyh : |((Ay7 a.1 : ℝ) + Ay7 b.1) / S7| ≤ 23 / 10 := by
    simp only [S7, Int.cast_ofNat] at hsy hAya_b hAyb_b ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hAya_b).1, (abs_le.mp hAyb_b).1, (abs_le.mp hsy).2],
      by linarith [(abs_le.mp hAya_b).2, (abs_le.mp hAyb_b).2, (abs_le.mp hsy).1]⟩
  have hux : |ux - (iux7 : ℝ) / S7| ≤ 1 / S7 := by simp only [ux, iux7, S7]; norm_num
  have huy : |uy - (iuy7 : ℝ) / S7| ≤ 1 / S7 := by simp only [uy, iuy7, S7]; norm_num
  have hux_b : |ux| ≤ 1 := by simp only [ux]; norm_num
  have huy_b : |uy| ≤ 1 / 10 := by simp only [uy]; norm_num
  have hg1 : |g1| ≤ |g1h| + 2 / 1000000 := by
    have hbd : |g1 - g1h| ≤ 2 / 1000000 := by
      rw [show g1 - g1h = ux * ((Axa + Axb) - ((Ax7 a.1 : ℝ) + Ax7 b.1) / S7) +
          (ux - (iux7 : ℝ) / S7) * (((Ax7 a.1 : ℝ) + Ax7 b.1) / S7) +
          uy * ((Aya + Ayb) - ((Ay7 a.1 : ℝ) + Ay7 b.1) / S7) +
          (uy - (iuy7 : ℝ) / S7) * (((Ay7 a.1 : ℝ) + Ay7 b.1) / S7) by simp only [g1, g1h]; ring]
      have := abs_add4_le (ux * ((Axa + Axb) - ((Ax7 a.1 : ℝ) + Ax7 b.1) / S7))
        ((ux - (iux7 : ℝ) / S7) * (((Ax7 a.1 : ℝ) + Ax7 b.1) / S7))
        (uy * ((Aya + Ayb) - ((Ay7 a.1 : ℝ) + Ay7 b.1) / S7))
        ((uy - (iuy7 : ℝ) / S7) * (((Ay7 a.1 : ℝ) + Ay7 b.1) / S7))
      rw [abs_mul, abs_mul, abs_mul, abs_mul] at this
      have d1 := mul_le_mul hux_b hsx (abs_nonneg _) (by norm_num)
      have d2 := mul_le_mul hux hsxh (abs_nonneg _) (by simp only [S7]; norm_num)
      have d3 := mul_le_mul huy_b hsy (abs_nonneg _) (by norm_num)
      have d4 := mul_le_mul huy hsyh (abs_nonneg _) (by simp only [S7]; norm_num)
      simp only [S7, Int.cast_ofNat] at d1 d2 d3 d4 this ⊢; linarith
    linarith [abs_sub_abs_le_abs_sub g1 g1h]
  have hg2 : |g2| ≤ |g2h| + 2 / 1000000 := by
    have hbd : |g2 - g2h| ≤ 2 / 1000000 := by
      rw [show g2 - g2h = (-uy) * ((Axa + Axb) - ((Ax7 a.1 : ℝ) + Ax7 b.1) / S7) +
          (-(uy - (iuy7 : ℝ) / S7)) * (((Ax7 a.1 : ℝ) + Ax7 b.1) / S7) +
          ux * ((Aya + Ayb) - ((Ay7 a.1 : ℝ) + Ay7 b.1) / S7) +
          (ux - (iux7 : ℝ) / S7) * (((Ay7 a.1 : ℝ) + Ay7 b.1) / S7) by simp only [g2, g2h]; ring]
      have := abs_add4_le ((-uy) * ((Axa + Axb) - ((Ax7 a.1 : ℝ) + Ax7 b.1) / S7))
        ((-(uy - (iuy7 : ℝ) / S7)) * (((Ax7 a.1 : ℝ) + Ax7 b.1) / S7))
        (ux * ((Aya + Ayb) - ((Ay7 a.1 : ℝ) + Ay7 b.1) / S7))
        ((ux - (iux7 : ℝ) / S7) * (((Ay7 a.1 : ℝ) + Ay7 b.1) / S7))
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg] at this
      have d1 := mul_le_mul huy_b hsx (abs_nonneg _) (by norm_num)
      have d2 := mul_le_mul huy hsxh (abs_nonneg _) (by simp only [S7]; norm_num)
      have d3 := mul_le_mul hux_b hsy (abs_nonneg _) (by norm_num)
      have d4 := mul_le_mul hux hsyh (abs_nonneg _) (by simp only [S7]; norm_num)
      simp only [S7, Int.cast_ofNat] at d1 d2 d3 d4 this ⊢; linarith
    linarith [abs_sub_abs_le_abs_sub g2 g2h]
  have hsg1 : |s * g1| ≤ W₀ * (|g1h| + 2 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul hs hg1 (abs_nonneg _) (by simp only [W₀]; norm_num)
  have htg2 : |t * g2| ≤ H₀ * (|g2h| + 2 / 1000000) := by
    rw [abs_mul]; exact mul_le_mul ht hg2 (abs_nonneg _) (by simp only [H₀]; norm_num)
  have hquad : |(s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2)| ≤ 1 / 10000000 := by
    rw [abs_of_nonneg (by positivity)]
    have hs2 : s ^ 2 ≤ W₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have ht2 : t ^ 2 ≤ H₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hu2 : ux ^ 2 + uy ^ 2 ≤ 1 := by simp only [ux, uy]; norm_num
    have h1 : (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2) ≤ s ^ 2 + t ^ 2 :=
      mul_le_of_le_one_right (by positivity) hu2
    simp only [W₀, H₀] at hs2 ht2; linarith
  have hok_div : (3 / (S7 : ℝ)) * |g1h| + (1200 / (S7 : ℝ)) * |g2h| + 5 / 1000000 ≤ |f0h| := by
    have hS7v : (S7 : ℝ) = 10000000 := by simp only [S7]; norm_num
    simp only [g1h, g2h, f0h, hS7v, abs_div] at hokR ⊢
    norm_num at hokR ⊢; linarith
  have hf0_lo : |f0h| - 3 / 1000000 ≤ |f0| := by
    have := abs_sub_abs_le_abs_sub f0h f0; rw [abs_sub_comm] at this; linarith only [this, hf0]
  have htr : |s * g1 + t * g2 + (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2)| ≤
      |s * g1| + |t * g2| + |(s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have htail : |s * g1 + t * g2 + (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2)| < |f0| := by
    simp only [W₀, H₀, S7, Int.cast_ofNat] at hsg1 htg2 hok_div ⊢; linarith
  rw [hexp]
  intro hzero
  have : f0 = -(s * g1 + t * g2 + (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2)) := by linarith
  rw [this, abs_neg] at htail
  exact (lt_irrefl _) htail

private lemma generic_sep {a b : Fin N} {z : ℂ} (hz : z ∈ K₀)
    (hsep : (5 : ℝ) / 10000 ≤
      |(qx - Real.cos (θ a.1)) * (qx - Real.cos (θ b.1)) +
        (qy - Real.sin (θ a.1)) * (qy - Real.sin (θ b.1))|) :
    z ∉ circ N a b := by
  obtain ⟨_, s, t, hs, ht, hzr, hzi⟩ := box_enclosure hz
  rw [circ, mem_sphere_diam_iff, pt_re, pt_im, pt_re, pt_im]
  set Axa := qx - Real.cos (θ a.1)
  set Aya := qy - Real.sin (θ a.1)
  set Axb := qx - Real.cos (θ b.1)
  set Ayb := qy - Real.sin (θ b.1)
  set dx := s * ux - t * uy
  set dy := s * uy + t * ux
  have hexp : (z.re - Real.cos (θ a.1)) * (z.re - Real.cos (θ b.1)) +
      (z.im - Real.sin (θ a.1)) * (z.im - Real.sin (θ b.1)) =
      (Axa * Axb + Aya * Ayb) + (dx * (Axa + Axb) + dy * (Aya + Ayb)) +
      (dx ^ 2 + dy ^ 2) := by
    have ra : z.re - Real.cos (θ a.1) = Axa + dx := by linarith
    have rb : z.re - Real.cos (θ b.1) = Axb + dx := by linarith
    have ia : z.im - Real.sin (θ a.1) = Aya + dy := by linarith
    have ib : z.im - Real.sin (θ b.1) = Ayb + dy := by linarith
    rw [ra, rb, ia, ib]; ring
  have hU : ux ^ 2 + uy ^ 2 ≤ 1 := by simp only [ux, uy]; norm_num
  have hst2 : s ^ 2 + t ^ 2 ≤ W₀ ^ 2 + H₀ ^ 2 :=
    add_le_add (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
  have hd2 : dx ^ 2 + dy ^ 2 ≤ (1204 / 10000000 : ℝ) ^ 2 := by
    have h1 : dx ^ 2 + dy ^ 2 = (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2) := by simp only [dx, dy]; ring
    have h2 : (s ^ 2 + t ^ 2) * (ux ^ 2 + uy ^ 2) ≤ s ^ 2 + t ^ 2 :=
      mul_le_of_le_one_right (by positivity) hU
    rw [h1]; simp only [W₀, H₀] at hst2; linarith
  have hsum2 : (Axa + Axb) ^ 2 + (Aya + Ayb) ^ 2 ≤ (406 / 100 : ℝ) ^ 2 := by
    have hcs : ∀ m : ℕ, (qx - Real.cos (θ m)) ^ 2 + (qy - Real.sin (θ m)) ^ 2 ≤
        (203 / 100 : ℝ) ^ 2 := fun m => by
      have h1 := Real.sin_sq_add_cos_sq (θ m)
      have h2 := abs_le.mp (Real.abs_cos_le_one (θ m))
      have h3 := abs_le.mp (Real.abs_sin_le_one (θ m))
      simp only [qx, qy]; nlinarith
    nlinarith [hcs a.1, hcs b.1, sq_nonneg (Axa - Axb), sq_nonneg (Aya - Ayb)]
  have hcs_lin : (dx * (Axa + Axb) + dy * (Aya + Ayb)) ^ 2 ≤
      ((1204 / 10000000 : ℝ) * (406 / 100)) ^ 2 := by
    have h1 : (dx * (Axa + Axb) + dy * (Aya + Ayb)) ^ 2 ≤
        (dx ^ 2 + dy ^ 2) * ((Axa + Axb) ^ 2 + (Aya + Ayb) ^ 2) := by
      linarith [sq_nonneg (dx * (Aya + Ayb) - dy * (Axa + Axb))]
    have h2 : (dx ^ 2 + dy ^ 2) * ((Axa + Axb) ^ 2 + (Aya + Ayb) ^ 2) ≤
        (1204 / 10000000 : ℝ) ^ 2 * (406 / 100 : ℝ) ^ 2 :=
      mul_le_mul hd2 hsum2 (by positivity) (by positivity)
    linarith
  have hlin : |dx * (Axa + Axb) + dy * (Aya + Ayb)| ≤ (1204 / 10000000) * (406 / 100) :=
    abs_le_of_sq_le_sq (by norm_num) hcs_lin
  rw [hexp]
  intro hzero
  obtain ⟨l1, l2⟩ := abs_le.mp hlin
  have hd_nn : 0 ≤ dx ^ 2 + dy ^ 2 := by positivity
  have : |Axa * Axb + Aya * Ayb| < 5 / 10000 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma other_circles_disjoint (a b : Fin N) (hab : a ≠ b)
    (h1 : circ N a b ≠ C₁) (h2 : circ N a b ≠ C₂) {z : ℂ} (hz : z ∈ K₀) :
    z ∉ circ N a b := by
  have h1' : ¬((a = i₁ ∧ b = j₁) ∨ (a = j₁ ∧ b = i₁)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [h1 rfl, h1 (circ_comm N j₁ i₁)]
  have h2' : ¬((a = i₂ ∧ b = j₂) ∨ (a = j₂ ∧ b = i₂)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [h2 rfl, h2 (circ_comm N j₂ i₂)]
  have hall := allCertsOK_true
  simp only [allCertsOK, Bool.and_eq_true] at hall
  have hrow := allRange_ok hall.1 a.1 (Nat.zero_le _) (by simp [a.2])
  unfold rowOK at hrow
  generalize hcr : certs.get a.1 = cr at hrow
  rcases cr with ⟨p1, p2, q1, m1, m2, q2⟩
  set Ax : ℝ := qx - Real.cos (θ a.1)
  set Ay : ℝ := qy - Real.sin (θ a.1)
  set C : ℝ := Ax * qx + Ay * qy
  have hf_eq : ∀ m : ℕ, Ax * (qx - Real.cos (θ m)) + Ay * (qy - Real.sin (θ m)) =
      C - (Ax * Real.cos (θ m) + Ay * Real.sin (θ m)) := fun _ => by simp only [C]; ring
  by_cases hq2 : q2 = 0
  · simp only [hq2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrow
    obtain ⟨hlhs_pos, hsq⟩ := hrow
    obtain ⟨hAx, hAy, hAx_b, hAy_b, _, _, hC⟩ := approx7_helpers a.1 b.1
    have hsqR : ((Ax7 a.1 : ℝ) * Ax7 a.1 + (Ay7 a.1 : ℝ) * Ay7 a.1) * ((S7 : ℝ) * S7) +
        40 * ((S7 : ℝ) * S7 * S7) ≤ ((C7 a.1 : ℝ) - M1i) * ((C7 a.1 : ℝ) - M1i) := by
      exact_mod_cast hsq
    have hlhsR : 0 < (C7 a.1 : ℝ) - M1i := by exact_mod_cast hlhs_pos
    have hRdiff : Ax ^ 2 + Ay ^ 2 ≤
        ((Ax7 a.1 : ℝ) / S7) ^ 2 + ((Ay7 a.1 : ℝ) / S7) ^ 2 + 4 / 1000000 := by
      obtain ⟨u1, u2⟩ := abs_le.mp hAx; obtain ⟨v1, v2⟩ := abs_le.mp hAy
      obtain ⟨x1, x2⟩ := abs_le.mp hAx_b; obtain ⟨y1, y2⟩ := abs_le.mp hAy_b
      simp only [S7, Int.cast_ofNat] at u1 u2 v1 v2 ⊢; nlinarith
    have hRle : Ax ^ 2 + Ay ^ 2 ≤ ((C7 a.1 : ℝ) / ((S7 : ℝ) ^ 2) - 51 / 100000) ^ 2 := by
      have hdiv : ((Ax7 a.1 : ℝ) / S7) ^ 2 + ((Ay7 a.1 : ℝ) / S7) ^ 2 + 4 / 1000000 ≤
          ((C7 a.1 : ℝ) / ((S7 : ℝ) ^ 2) - 51 / 100000) ^ 2 := by
        simp only [M1i, S7, Int.cast_mul, Int.cast_ofNat] at hsqR ⊢; linarith
      exact hRdiff.trans hdiv
    have hC_lo : (C7 a.1 : ℝ) / ((S7 : ℝ) ^ 2) - 51 / 100000 ≤ C - 5 / 10000 := by
      linarith [(abs_le.mp hC).1]
    have hpos : 0 < (C7 a.1 : ℝ) / ((S7 : ℝ) ^ 2) - 51 / 100000 := by
      simp only [M1i, S7, Int.cast_mul, Int.cast_ofNat] at hlhsR ⊢; linarith
    have hg_sq : (Ax * Real.cos (θ b.1) + Ay * Real.sin (θ b.1)) ^ 2 ≤ Ax ^ 2 + Ay ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ b.1),
        sq_nonneg (Ax * Real.sin (θ b.1) - Ay * Real.cos (θ b.1))]
    have hg_le : Ax * Real.cos (θ b.1) + Ay * Real.sin (θ b.1) ≤ C - 5 / 10000 := by
      have hsq2 : (Ax * Real.cos (θ b.1) + Ay * Real.sin (θ b.1)) ^ 2 ≤ (C - 5 / 10000) ^ 2 :=
        (hg_sq.trans hRle).trans (pow_le_pow_left₀ hpos.le hC_lo 2)
      exact (abs_le.mp (abs_le_of_sq_le_sq (by linarith) hsq2)).2
    refine generic_sep hz ?_
    rw [hf_eq, abs_of_nonneg (by linarith)]; linarith
  · have hq2b : (q2 == 0) = false := beq_false_of_ne hq2
    simp only [hq2b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Nat.ble_eq, Nat.blt_eq] at hrow
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCmin, _⟩, _⟩, hdp⟩, _⟩, _⟩, hdq1⟩, _⟩, hdm⟩, _⟩,
      hdq2⟩, _⟩, hgp1⟩, hgp2⟩, hgq1⟩, hd_q1⟩, hd_m1⟩, hng_m1⟩, hng_m2⟩,
      hpd_m2⟩, hpd_q2⟩, hgq2⟩, hgap1⟩, hgap2⟩ := hrow
    let bm : ℕ := if b.1 < p1 then b.1 + N else b.1
    have hbm_mod : bm % N = b.1 := by
      simp only [bm]; split_ifs
      · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt b.2
      · exact Nat.mod_eq_of_lt b.2
    have hbm_lo : p1 ≤ bm := by simp only [bm]; split_ifs <;> omega
    have hbm_hi : bm < p1 + N := by have := b.2; simp only [bm]; split_ifs <;> omega
    have hθ_mono : ∀ u v : ℕ, u ≤ v → θ u ≤ θ v := θ_mono
    have hθ_len : ∀ u v : ℕ, v - u ≤ 116 → θ v - θ u < Real.pi := θ_len
    have hC_pos : (1 : ℝ) / 100 ≤ C := by
      have hCminR : (CMINi : ℝ) ≤ (C7 a.1 : ℝ) := by exact_mod_cast hCmin
      have hC := (approx7_helpers a.1 0).2.2.2.2.2.2
      simp only [CMINi, S7, Int.cast_mul, Int.cast_ofNat] at hCminR hC
      linarith only [hCminR, (abs_le.mp hC).1]
    have h_g_ge : ∀ m : ℕ, C7 a.1 + M1i ≤ g7 a.1 m →
        C + 5 / 10000 ≤ Ax * Real.cos (θ m) + Ay * Real.sin (θ m) := fun m hm => by
      have hmR : (C7 a.1 : ℝ) + M1i ≤ (g7 a.1 m : ℝ) := by exact_mod_cast hm
      obtain ⟨_, _, _, _, hg, _, hC⟩ := approx7_helpers a.1 m
      simp only [M1i, S7, Int.cast_mul, Int.cast_ofNat] at hmR hg hC
      linarith only [hmR, (abs_le.mp hg).1, (abs_le.mp hC).2]
    have h_g_le : ∀ m : ℕ, g7 a.1 m ≤ C7 a.1 - M1i →
        Ax * Real.cos (θ m) + Ay * Real.sin (θ m) ≤ C - 5 / 10000 := fun m hm => by
      have hmR : (g7 a.1 m : ℝ) ≤ (C7 a.1 : ℝ) - M1i := by exact_mod_cast hm
      obtain ⟨_, _, _, _, hg, _, hC⟩ := approx7_helpers a.1 m
      simp only [M1i, S7, Int.cast_mul, Int.cast_ofNat] at hmR hg hC
      linarith only [hmR, (abs_le.mp hg).2, (abs_le.mp hC).1]
    have h_nd : ∀ m : ℕ, EPSi ≤ -gp7 a.1 m →
        0 ≤ Ax * Real.sin (θ m) - Ay * Real.cos (θ m) := fun m hm => by
      have hmR : (EPSi : ℝ) ≤ -(gp7 a.1 m : ℝ) := by exact_mod_cast hm
      have hgp := (approx7_helpers a.1 m).2.2.2.2.2.1
      simp only [EPSi, S7, Int.cast_mul, Int.cast_ofNat] at hmR hgp
      linarith only [hmR, (abs_le.mp hgp).2]
    have h_pd : ∀ m : ℕ, EPSi ≤ gp7 a.1 m →
        0 ≤ -Ax * Real.sin (θ m) + Ay * Real.cos (θ m) := fun m hm => by
      have hmR : (EPSi : ℝ) ≤ (gp7 a.1 m : ℝ) := by exact_mod_cast hm
      have hgp := (approx7_helpers a.1 m).2.2.2.2.2.1
      simp only [EPSi, S7, Int.cast_mul, Int.cast_ofNat] at hmR hgp
      linarith only [hmR, (abs_le.mp hgp).1]
    have h_ng : ∀ m : ℕ, EPSi ≤ -g7 a.1 m →
        0 ≤ (-Ax) * Real.cos (θ m) + (-Ay) * Real.sin (θ m) := fun m hm => by
      have hmR : (EPSi : ℝ) ≤ -(g7 a.1 m : ℝ) := by exact_mod_cast hm
      have hg := (approx7_helpers a.1 m).2.2.2.2.1
      simp only [EPSi, S7, Int.cast_mul, Int.cast_ofNat] at hmR hg
      linarith only [hmR, (abs_le.mp hg).2]
    have finish_generic :
        (C + 5 / 10000 ≤ Ax * Real.cos (θ bm) + Ay * Real.sin (θ bm) ∨
          Ax * Real.cos (θ bm) + Ay * Real.sin (θ bm) ≤ C - 5 / 10000) →
        z ∉ circ N a b := fun hor => by
      refine generic_sep hz ?_
      rw [hf_eq, ← hbm_mod, ← cos_θ_mod bm, ← sin_θ_mod bm]
      rcases hor with hge | hle
      · rw [abs_of_nonpos (by linarith only [hge])]; linarith only [hge]
      · rw [abs_of_nonneg (by linarith only [hle])]; linarith only [hle]
    have finish_gap : ∀ l r : ℕ, rangeAllowed a.1 l r = true → l ≤ bm → bm < r →
        z ∉ circ N a b := fun l r hra hl hr => by
      have hok := allRange_ok hra (bm - l) (Nat.zero_le _) (by omega)
      rw [show l + (bm - l) = bm by omega, hbm_mod] at hok
      have hne : (a.1 == b.1) = false := beq_false_of_ne (fun h => hab (Fin.ext h))
      simp only [isAllowedGap, hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
      set lo := if Nat.ble a.1 b.1 = true then a.1 else b.1
      set hi := if Nat.ble a.1 b.1 = true then b.1 else a.1
      have hlohi : (a.1 = lo ∧ b.1 = hi) ∨ (b.1 = lo ∧ a.1 = hi) := by
        by_cases hle : Nat.ble a.1 b.1 = true
        · left; simp [lo, hi, hle]
        · right; simp [lo, hi, hle]
      rcases hok with (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) | ⟨pr, hpr, hpr1, hpr2⟩
      · exfalso; apply h1'
        rcases hlohi with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨Fin.ext (e1.trans hlo), Fin.ext (e2.trans hhi)⟩
        · exact Or.inr ⟨Fin.ext (e2.trans hhi), Fin.ext (e1.trans hlo)⟩
      · exfalso; apply h2'
        rcases hlohi with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨Fin.ext (e1.trans hlo), Fin.ext (e2.trans hhi)⟩
        · exact Or.inr ⟨Fin.ext (e2.trans hhi), Fin.ext (e1.trans hlo)⟩
      · have hsp : (lo, hi) ∈ specials := by
          have : pr = (lo, hi) := Prod.ext hpr1 hpr2
          rwa [← this]
        rcases hlohi with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact special_pair_sep (by rwa [e1, e2]) hz
        · rw [circ_comm]; exact special_pair_sep (by rwa [e1, e2]) hz
    by_cases hc1 : bm ≤ p2
    · exact finish_generic (Or.inl (sin_combo_ge (by linarith) (hθ_mono p1 bm hbm_lo)
        (hθ_mono bm p2 hc1) (hθ_len p1 p2 hdp) (h_g_ge p1 hgp1) (h_g_ge p2 hgp2)))
    · by_cases hc2 : bm < q1
      · exact finish_gap (p2 + 1) q1 hgap1 (by omega) hc2
      · by_cases hc3 : bm ≤ m1
        · exact finish_generic (Or.inr ((g_le_of_neg_deriv (hθ_mono q1 bm (by omega))
            (hθ_mono bm m1 hc3) (hθ_len q1 m1 hdq1) (h_nd q1 hd_q1) (h_nd m1 hd_m1)).trans
            (h_g_le q1 hgq1)))
        · by_cases hc4 : bm ≤ m2
          · have := sin_combo_ge le_rfl (hθ_mono m1 bm (by omega)) (hθ_mono bm m2 hc4)
              (hθ_len m1 m2 hdm) (h_ng m1 hng_m1) (h_ng m2 hng_m2)
            exact finish_generic (Or.inr (by linarith))
          · by_cases hc5 : bm ≤ q2
            · exact finish_generic (Or.inr ((g_le_of_pos_deriv (hθ_mono m2 bm (by omega))
                (hθ_mono bm q2 hc5) (hθ_len m2 q2 hdq2) (h_pd m2 hpd_m2) (h_pd q2 hpd_q2)).trans
                (h_g_le q2 hgq2)))
            · exact finish_gap (q2 + 1) (p1 + N) hgap2 (by omega) hbm_hi

/-! ## Section 3: Finiteness of vertices, edges, and faces -/

private lemma pt_inj {i j : Fin N} (h : pt N i = pt N j) : i = j := by
  by_contra hne
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (fun e => hne (Fin.ext e.symm)))
  rw [pt_eq_exp, pt_eq_exp, Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨m, hm⟩
  have hmul : ((θ i.1 : ℂ) - (θ j.1 : ℂ) - (m : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hm
  have hzero := (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
  have hre : θ i.1 - θ j.1 - (m : ℝ) * (2 * Real.pi) = 0 := by
    simpa using congr_arg Complex.re hzero
  have hmr : (j.1 : ℝ) - (i.1 : ℝ) = -(m : ℝ) * 235 := by
    have hid : (θ i.1 - θ j.1 - (m : ℝ) * (2 * Real.pi)) * 235 =
        2 * Real.pi * ((i.1 : ℝ) - (j.1 : ℝ) - (m : ℝ) * 235) := by unfold θ; ring
    rw [hre, zero_mul] at hid
    have := (mul_eq_zero.mp hid.symm).resolve_left (by linarith [Real.pi_pos])
    linarith
  have hmi : (j.1 : ℤ) - (i.1 : ℤ) = -m * 235 := by exact_mod_cast hmr
  have : j.1 < 235 := j.2
  omega

private lemma circ_radius_pos {i j : Fin N} (hij : i ≠ j) :
    0 < ‖pt N i - pt N j‖ / 2 :=
  half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (pt_inj h))))

private lemma sphere_inter_finite {a₁ a₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hne : Metric.sphere a₁ ρ₁ ≠ Metric.sphere a₂ ρ₂) :
    (Metric.sphere a₁ ρ₁ ∩ Metric.sphere a₂ ρ₂).Finite := by
  by_cases hc : a₁ = a₂
  · subst hc
    have hr : ρ₁ ≠ ρ₂ := fun h => hne (h ▸ rfl)
    convert Set.finite_empty
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 => hr (h1.symm.trans h2)
  · set d := ‖a₂ - a₁‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hc))
    set e : ℂ := (a₂ - a₁) / (d : ℂ)
    have he : ‖e‖ = 1 := by
      rw [show e = (a₂ - a₁) / (d : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd]
      exact div_self hd.ne'
    have he_ne : e ≠ 0 := fun h => by simp [h] at he
    set α := (ρ₁ ^ 2 - ρ₂ ^ 2 + d ^ 2) / (2 * d)
    set η := Real.sqrt (ρ₁ ^ 2 - α ^ 2)
    let pPos : ℂ := a₁ + ((α : ℂ) + (η : ℂ) * Complex.I) * e
    let pNeg : ℂ := a₁ + ((α : ℂ) + ((-η : ℝ) : ℂ) * Complex.I) * e
    refine ((Set.finite_singleton pPos).insert pNeg).subset fun z ⟨hz1, hz2⟩ => ?_
    rw [Metric.mem_sphere, dist_eq_norm] at hz1 hz2
    set w : ℂ := (z - a₁) / e
    have hzw : z - a₁ = w * e := by simp only [w, div_mul_cancel₀ _ he_ne]
    have hzw2 : z - a₂ = (w - (d : ℂ)) * e := by
      have : a₂ - a₁ = (d : ℂ) * e := by
        have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
        exact (mul_div_cancel₀ _ hdc).symm
      linear_combination hzw - this
    have hw1 : w.re ^ 2 + w.im ^ 2 = ρ₁ ^ 2 := by
      rw [hzw, norm_mul, he, mul_one] at hz1
      rw [← hz1, Complex.sq_norm, Complex.normSq_apply]; ring
    have hw2 : (w.re - d) ^ 2 + w.im ^ 2 = ρ₂ ^ 2 := by
      rw [hzw2, norm_mul, he, mul_one] at hz2
      rw [← hz2, Complex.sq_norm, Complex.normSq_apply]; simp [sub_re, sub_im]; ring
    have hre : w.re = α := by
      have : 2 * d * w.re = ρ₁ ^ 2 - ρ₂ ^ 2 + d ^ 2 := by linarith
      simp only [α]; field_simp; linarith
    have him2 : w.im ^ 2 = η ^ 2 := by
      rw [Real.sq_sqrt (by rw [← hre]; linarith [sq_nonneg w.im]), ← hre]; linarith
    have hz_eq : z = a₁ + ((w.re : ℂ) + (w.im : ℂ) * Complex.I) * e := by
      calc z = a₁ + w * e := by linear_combination hzw
        _ = a₁ + ((w.re : ℂ) + (w.im : ℂ) * Complex.I) * e := by rw [Complex.re_add_im w]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with him | him
    · exact Set.mem_insert_of_mem _ (by simp [pPos, ← hre, ← him, hz_eq])
    · rw [Set.mem_insert_iff]; left; simp [pNeg, ← hre, him, hz_eq]

private lemma verts_finite : (verts N).Finite := by
  refine (Set.finite_range (pt N)).union ?_
  let idx := Fin N × Fin N × Fin N × Fin N
  let S_of : idx → Set ℂ := fun ⟨i, j, k, l⟩ =>
    if i ≠ j ∧ k ≠ l ∧ circ N i j ≠ circ N k l then circ N i j ∩ circ N k l else ∅
  have hfin : (⋃ p : idx, S_of p).Finite := Set.finite_iUnion fun ⟨i, j, k, l⟩ => by
    simp only [S_of]
    split_ifs with h
    · exact sphere_inter_finite h.2.2
    · exact Set.finite_empty
  refine hfin.subset fun z hz => ?_
  rcases hz with ⟨i, j, k, l, hij, hkl, hne, h1, h2⟩
  exact Set.mem_iUnion.mpr ⟨⟨i, j, k, l⟩, by simp [S_of, hij, hkl, hne, h1, h2]⟩

private lemma circle_param_surj {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ Metric.sphere a ρ) :
    ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi), z = a + (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  set u : ℂ := (z - a) / (ρ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      div_self hρ.ne']
  have hexp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  have hz_of : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) = u →
      z = a + (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := fun t ht => by
    rw [ht]; have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    simp only [u]; rw [mul_div_cancel₀ _ hρc]; ring
  by_cases hnn : 0 ≤ u.arg
  · exact ⟨u.arg, ⟨hnn, by linarith [Complex.arg_le_pi u, Real.pi_pos]⟩, hz_of u.arg hexp⟩
  · refine ⟨u.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩, hz_of _ ?_⟩
    push_cast; rw [add_mul, Complex.exp_add, hexp, Complex.exp_two_pi_mul_I, mul_one]

private lemma circle_param_preimage_finite {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {V : Set ℂ} (hV : V.Finite) :
    {t ∈ Icc (0 : ℝ) (2 * Real.pi) |
      a + (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ V}.Finite := by
  let γ : ℝ → ℂ := fun t => a + (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hinj : Set.InjOn γ (Ico 0 (2 * Real.pi)) := fun t₁ ht₁ t₂ ht₂ hEq => by
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hρc (add_left_cancel hEq)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨m, hm⟩
    have hmul : ((t₁ : ℂ) - (t₂ : ℂ) - (m : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
      linear_combination hm
    have hre : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) := by
      have := congr_arg Complex.re ((mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero)
      simp at this; linarith
    have hm_abs : |(m : ℝ)| < 1 := by
      have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [← abs_of_pos h2pi, ← abs_mul, ← hre]
        rw [mem_Ico] at ht₁ ht₂; rw [one_mul, abs_of_pos h2pi]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact lt_of_mul_lt_mul_right this h2pi.le
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm_abs)
    simp [hm0] at hre; linarith
  have himg : (γ '' {t ∈ Ico (0 : ℝ) (2 * Real.pi) | γ t ∈ V}).Finite :=
    hV.subset (by rintro _ ⟨_, ht, rfl⟩; exact ht.2)
  refine (Set.Finite.insert (2 * Real.pi)
    (himg.of_finite_image (hinj.mono fun _ ht => ht.1))).subset ?_
  intro t ⟨ht, hv⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨⟨ht.1, hlt⟩, hv⟩

private lemma mem_curves_iff {z : ℂ} :
    z ∈ curves N ↔ ∃ i j : Fin N, i ≠ j ∧ z ∈ circ N i j := by
  simp [curves]

private lemma isClosed_curves : IsClosed (curves N) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_sphere

private lemma edges_finite : (edges N).Finite := by
  classical
  let P := {p : Fin N × Fin N // p.1 ≠ p.2}
  let cOf : P → ℂ := fun p => (pt N p.1.1 + pt N p.1.2) / 2
  let rOf : P → ℝ := fun p => ‖pt N p.1.1 - pt N p.1.2‖ / 2
  let γ : P → ℝ → ℂ := fun p t => cOf p + (rOf p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hF : ∀ p : P, {t ∈ Icc (0 : ℝ) (2 * Real.pi) | γ p t ∈ verts N}.Finite :=
    fun p => circle_param_preimage_finite (circ_radius_pos p.2) verts_finite
  let Fset : P → Finset ℝ := fun p => (hF p).toFinset
  let TOf : P → Finset ℝ → Set ℝ := fun p B =>
    {t ∈ Icc (0 : ℝ) (2 * Real.pi) | γ p t ∉ verts N ∧ (Fset p).filter (· < t) = B}
  let pick : P → Finset ℝ → Set ℂ := fun p B =>
    if h : (TOf p B).Nonempty then connectedComponentIn (curves N \ verts N) (γ p h.some) else ∅
  have hfin : (⋃ p : P, ⋃ B ∈ (Fset p).powerset, ({pick p B} : Set (Set ℂ))).Finite :=
    Set.finite_iUnion fun p => (Fset p).powerset.finite_toSet.biUnion fun _ _ =>
      Set.finite_singleton _
  refine hfin.subset fun e he => ?_
  rcases he with ⟨z, ⟨hzcurv, hzv⟩, rfl⟩
  rcases mem_curves_iff.mp hzcurv with ⟨i, j, hij, hzc⟩
  let p : P := ⟨(i, j), hij⟩
  obtain ⟨t, ht, rfl⟩ := circle_param_surj (circ_radius_pos hij) hzc
  let B : Finset ℝ := (Fset p).filter (· < t)
  have hne : (TOf p B).Nonempty := ⟨t, ht, hzv, rfl⟩
  obtain ⟨ht0, hzv0, hB0⟩ := hne.some_mem
  have hsub : γ p '' Icc (min t hne.some) (max t hne.some) ⊆ curves N \ verts N := by
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨(le_min ht.1 ht0.1).trans hs.1, hs.2.trans (max_le ht.2 ht0.2)⟩
    refine ⟨mem_curves_iff.mpr ⟨i, j, hij, ?_⟩, fun hsv => ?_⟩
    · simp only [circ, Metric.mem_sphere, dist_eq_norm, γ, p, cOf, rOf, add_sub_cancel_left,
        norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (circ_radius_pos hij)]
    · have hsF : s ∈ Fset p := (hF p).mem_toFinset.mpr ⟨hsI, hsv⟩
      rcases le_total t hne.some with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hs
        have hst : t < s := lt_of_le_of_ne hs.1 (fun e => hzv (e ▸ hsv))
        have hss : s < hne.some := lt_of_le_of_ne hs.2 (fun e => hzv0 (e ▸ hsv))
        have h1 : s ∈ B := hB0 ▸ Finset.mem_filter.mpr ⟨hsF, hss⟩
        exact (lt_irrefl t) (hst.trans (Finset.mem_filter.mp h1).2)
      · rw [min_eq_right hle, max_eq_left hle] at hs
        have hss : hne.some < s := lt_of_le_of_ne hs.1 (fun e => hzv0 (e ▸ hsv))
        have hst : s < t := lt_of_le_of_ne hs.2 (fun e => hzv (e ▸ hsv))
        have h1 : s ∈ (Fset p).filter (· < hne.some) := hB0.symm ▸ Finset.mem_filter.mpr ⟨hsF, hst⟩
        exact (lt_irrefl hne.some) (hss.trans (Finset.mem_filter.mp h1).2)
  have hcont : Continuous (γ p) := by fun_prop
  have hconn : IsPreconnected (γ p '' Icc (min t hne.some) (max t hne.some)) :=
    isPreconnected_Icc.image _ hcont.continuousOn
  have hcc : connectedComponentIn (curves N \ verts N) (γ p t) =
      connectedComponentIn (curves N \ verts N) (γ p hne.some) :=
    connectedComponentIn_eq (hconn.subset_connectedComponentIn
      ⟨t, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ hsub
      ⟨hne.some, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩)
  refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion₂.mpr ⟨B,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩⟩
  simp only [Set.mem_singleton_iff, pick, dif_pos hne]
  exact hcc

private lemma convex_halfplane_ball (w a u : ℂ) (r ρ : ℝ) :
    Convex ℝ (Metric.ball w r ∩
      {x : ℂ | ρ < (x.re - a.re) * u.re + (x.im - a.im) * u.im}) := by
  refine (convex_ball w r).inter fun x hx y hy s t hs ht hst => ?_
  change ρ < (x.re - a.re) * u.re + (x.im - a.im) * u.im at hx
  change ρ < (y.re - a.re) * u.re + (y.im - a.im) * u.im at hy
  change ρ < ((s • x + t • y).re - a.re) * u.re + ((s • x + t • y).im - a.im) * u.im
  simp only [add_re, add_im, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hEq : (s * x.re + t * y.re - a.re) * u.re + (s * x.im + t * y.im - a.im) * u.im =
      s * ((x.re - a.re) * u.re + (x.im - a.im) * u.im) +
      t * ((y.re - a.re) * u.re + (y.im - a.im) * u.im) := by
    conv_lhs => rw [← one_mul a.re, ← one_mul a.im, ← hst]
    ring
  rw [hEq]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp only [zero_add] at hst; subst hst; linarith
  · rcases eq_or_lt_of_le ht with rfl | ht'
    · simp only [add_zero] at hst; subst hst; linarith
    · calc ρ = (s + t) * ρ := by rw [hst, one_mul]
        _ < _ := by nlinarith

private lemma sphere_mem_closure_in_out {w a w' : ℂ} {r ε ρ : ℝ}
    (hρ : 0 < ρ) (hεlt : ε < r) (hw'a : ‖w' - a‖ = ρ) (hwb' : ‖w' - w‖ < ε) :
    w' ∈ closure (Metric.ball w r ∩ Metric.ball a ρ) ∧
    w' ∈ closure (Metric.ball w ε ∩ (Metric.closedBall a ρ)ᶜ) := by
  constructor
  · rw [Metric.mem_closure_iff]
    intro η hη
    set s : ℝ := min (min η (ε - ‖w' - w‖) / (2 * ρ)) (1 / 2)
    have hm_pos : 0 < min η (ε - ‖w' - w‖) := lt_min hη (sub_pos.mpr hwb')
    have hs_pos : 0 < s := lt_min (div_pos hm_pos (by linarith only [hρ])) (by norm_num)
    have hs_lt1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hsρ : s * ρ < min η (ε - ‖w' - w‖) := by
      have hle : s * ρ ≤ min η (ε - ‖w' - w‖) / 2 :=
        calc s * ρ ≤ min η (ε - ‖w' - w‖) / (2 * ρ) * ρ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le
          _ = min η (ε - ‖w' - w‖) / 2 := by field_simp
      linarith only [hle, hm_pos]
    have hsη : s * ρ < η := hsρ.trans_le (min_le_left _ _)
    have hsε : s * ρ < ε - ‖w' - w‖ := hsρ.trans_le (min_le_right _ _)
    refine ⟨w' - (s : ℂ) * (w' - a), ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show w' - (s : ℂ) * (w' - a) - w = (w' - w) - (s : ℂ) * (w' - a) by ring]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_mul, hw'a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      linarith only [hsε, hεlt]
    · rw [Metric.mem_ball, dist_eq_norm,
        show w' - (s : ℂ) * (w' - a) - a = ((1 - s : ℝ) : ℂ) * (w' - a) by push_cast; ring,
        norm_mul, hw'a, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith only [hs_lt1])]
      exact mul_lt_of_lt_one_left hρ (by linarith only [hs_pos])
    · rw [dist_eq_norm, show w' - (w' - (s : ℂ) * (w' - a)) = (s : ℂ) * (w' - a) by ring,
        norm_mul, hw'a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact hsη
  · rw [Metric.mem_closure_iff]
    intro η hη
    set s : ℝ := min η (ε - ‖w' - w‖) / (2 * ρ)
    have hm_pos : 0 < min η (ε - ‖w' - w‖) := lt_min hη (sub_pos.mpr hwb')
    have hs_pos : 0 < s := div_pos hm_pos (by linarith only [hρ])
    have hsρ : s * ρ < min η (ε - ‖w' - w‖) := by
      have heq : s * ρ = min η (ε - ‖w' - w‖) / 2 := by simp only [s]; field_simp
      linarith only [heq, hm_pos]
    have hsη : s * ρ < η := hsρ.trans_le (min_le_left _ _)
    have hsε : s * ρ < ε - ‖w' - w‖ := hsρ.trans_le (min_le_right _ _)
    let z' : ℂ := w' + (s : ℂ) * (w' - a)
    refine ⟨z', ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show z' - w = (w' - w) + (s : ℂ) * (w' - a) by ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hw'a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      linarith only [hsε]
    · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      rw [show z' - a = ((1 + s : ℝ) : ℂ) * (w' - a) by simp only [z']; push_cast; ring,
        norm_mul, hw'a, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith only [hs_pos])]
      exact lt_mul_of_one_lt_left hρ (by linarith only [hs_pos])
    · rw [dist_eq_norm, show w' - z' = -((s : ℂ) * (w' - a)) by ring,
        norm_neg, norm_mul, hw'a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact hsη

private lemma local_two_sides {w : ℂ} (hw : w ∈ curves N \ verts N) :
    ∃ (ε : ℝ) (U₁ U₂ : Set ℂ), 0 < ε ∧
      U₁.Nonempty ∧ U₂.Nonempty ∧
      U₁ ⊆ (curves N)ᶜ ∧ U₂ ⊆ (curves N)ᶜ ∧
      IsPreconnected U₁ ∧ IsPreconnected U₂ ∧
      Metric.ball w ε ∩ (curves N)ᶜ ⊆ U₁ ∪ U₂ ∧
      (∀ w' ∈ Metric.ball w ε ∩ (curves N \ verts N),
        w' ∈ closure U₁ ∧ w' ∈ closure U₂) := by
  obtain ⟨hwcurv, hwv⟩ := hw
  rcases mem_curves_iff.mp hwcurv with ⟨i, j, hij, hwc⟩
  set a : ℂ := (pt N i + pt N j) / 2
  set ρ : ℝ := ‖pt N i - pt N j‖ / 2
  have hρ : 0 < ρ := circ_radius_pos hij
  let others : Set ℂ := ⋃ p : Fin N, ⋃ q : Fin N,
    if p ≠ q ∧ circ N p q ≠ circ N i j then circ N p q else ∅
  have hcl : IsClosed others := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => by
      split_ifs <;> [exact isClosed_sphere; exact isClosed_empty]
  have hwo : w ∉ others := by
    intro hm; simp only [others, Set.mem_iUnion] at hm
    rcases hm with ⟨p, q, hpq⟩
    by_cases hcond : p ≠ q ∧ circ N p q ≠ circ N i j
    · rw [if_pos hcond] at hpq
      exact hwv (Or.inr ⟨i, j, p, q, hij, hcond.1, hcond.2.symm, hwc, hpq⟩)
    · rw [if_neg hcond] at hpq; exact hpq.elim
  obtain ⟨δ, hδ, hdisj⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl w hwo
  set r : ℝ := min δ ρ / 2
  have hr : 0 < r := half_pos (lt_min hδ hρ)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left δ ρ)
  have hrρ : r < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right δ ρ)
  set ε : ℝ := r / 4
  have hεr : ε = r / 4 := rfl
  have hε : 0 < ε := by linarith
  set u : ℂ := (w - a) / (ρ : ℂ)
  have hwa : ‖w - a‖ = ρ := by simpa [circ, Metric.mem_sphere, dist_eq_norm, a, ρ] using hwc
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, hwa, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      div_self hρ.ne']
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, one_pow, Complex.normSq_apply] at this; linarith
  have hwu : w - a = (ρ : ℂ) * u := by
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    exact (mul_div_cancel₀ _ hρc).symm
  have hwu_dot : (w.re - a.re) * u.re + (w.im - a.im) * u.im = ρ := by
    have h1 : w.re - a.re = ρ * u.re := by simpa using congr_arg Complex.re hwu
    have h2 : w.im - a.im = ρ * u.im := by simpa using congr_arg Complex.im hwu
    rw [h1, h2]; nlinarith
  have hball_sub : ∀ {x : ℂ}, x ∈ Metric.ball w r → x ∉ Metric.sphere a ρ →
      x ∈ (curves N)ᶜ := fun {x} hxr hxs hxc => by
    rcases mem_curves_iff.mp hxc with ⟨p, q, hpq, hxpq⟩
    by_cases heq : circ N p q = circ N i j
    · rw [heq] at hxpq; exact hxs hxpq
    · exact hdisj (Metric.ball_subset_ball hrδ.le hxr)
        (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, by simp [hpq, heq, hxpq]⟩⟩)
  let U₁ : Set ℂ := Metric.ball w r ∩ Metric.ball a ρ
  let B₀ : Set ℂ := Metric.ball w ε ∩ (Metric.closedBall a ρ)ᶜ
  let H : Set ℂ := Metric.ball w r ∩
    {x : ℂ | ρ < (x.re - a.re) * u.re + (x.im - a.im) * u.im}
  let seg : ℂ → Set ℂ := fun z => (fun t : ℝ => z + (t : ℂ) * u) '' Icc 0 (2 * ε)
  let U₂ : Set ℂ := H ∪ ⋃ z ∈ B₀, seg z
  have hU1_ne : U₁.Nonempty := ⟨w - (ε : ℂ) * u, by
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_ball, hu, abs_of_pos hε]; linarith
    · rw [Metric.mem_ball, dist_eq_norm,
        show w - (ε : ℂ) * u - a = ((ρ - ε : ℝ) : ℂ) * u by push_cast; linear_combination hwu,
        norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith⟩
  have hH_ne : H.Nonempty := ⟨w + (ε : ℂ) * u, by
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_ball, hu, abs_of_pos hε]; linarith
    · change ρ < ((w + (ε : ℂ) * u).re - a.re) * u.re + ((w + (ε : ℂ) * u).im - a.im) * u.im
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero]; nlinarith⟩
  have hH_out : ∀ {x : ℂ}, x ∈ H → x ∈ Metric.ball w r ∧ ρ < ‖x - a‖ := fun {x} ⟨h1, h2⟩ => by
    refine ⟨h1, ?_⟩
    change ρ < (x.re - a.re) * u.re + (x.im - a.im) * u.im at h2
    have hcs : ((x.re - a.re) * u.re + (x.im - a.im) * u.im) ^ 2 ≤ ‖x - a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sub_re, sub_im]
      nlinarith [sq_nonneg ((x.re - a.re) * u.im - (x.im - a.im) * u.re)]
    nlinarith [norm_nonneg (x - a)]
  have hdot_near : ∀ {x : ℂ}, x ∈ Metric.ball w ε →
      ρ - ε < (x.re - a.re) * u.re + (x.im - a.im) * u.im := fun {x} hx => by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcs : ((x.re - w.re) * u.re + (x.im - w.im) * u.im) ^ 2 ≤ ‖x - w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sub_re, sub_im]
      nlinarith [sq_nonneg ((x.re - w.re) * u.im - (x.im - w.im) * u.re)]
    have : ((x.re - w.re) * u.re + (x.im - w.im) * u.im) ^ 2 < ε ^ 2 := by
      nlinarith [norm_nonneg (x - w)]
    nlinarith
  have hseg_out : ∀ z ∈ B₀, ∀ t ∈ Icc (0 : ℝ) (2 * ε),
      z + (t : ℂ) * u ∈ Metric.ball w r ∧ ρ < ‖z + (t : ℂ) * u - a‖ := by
    rintro z ⟨hzb, hzc⟩ t ⟨ht0, ht1⟩
    have hzb' : ‖z - w‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hzb
    have hzc' : ρ < ‖z - a‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzc
    have hdz := hdot_near hzb
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z + (t : ℂ) * u - w = (z - w) + (t : ℂ) * u by ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      linarith
    · have hsq : ‖z + (t : ℂ) * u - a‖ ^ 2 = ‖z - a‖ ^ 2 +
          2 * t * ((z.re - a.re) * u.re + (z.im - a.im) * u.im) + t ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
          mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
        nlinarith
      have : ρ ^ 2 < ‖z + (t : ℂ) * u - a‖ ^ 2 := by rw [hsq]; nlinarith
      nlinarith [norm_nonneg (z + (t : ℂ) * u - a)]
  have hU1_sub : U₁ ⊆ (curves N)ᶜ := fun x ⟨h1, h2⟩ =>
    hball_sub h1 (by simp only [Metric.mem_sphere]; exact (Metric.mem_ball.mp h2).ne)
  have hU2_sub : U₂ ⊆ (curves N)ᶜ := by
    rintro x (hx | hx)
    · obtain ⟨h1, h2⟩ := hH_out hx
      exact hball_sub h1 (by simp only [Metric.mem_sphere, dist_eq_norm]; linarith)
    · simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨z, hzB, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := hseg_out z hzB t ht
      exact hball_sub h1 (by simp only [Metric.mem_sphere, dist_eq_norm]; linarith)
  have hH_conv : Convex ℝ H := convex_halfplane_ball w a u r ρ
  have hU2_conn : IsPreconnected U₂ := by
    have hmeet : ∀ z ∈ B₀, (H ∩ seg z).Nonempty := fun z hz => by
      refine ⟨z + ((2 * ε : ℝ) : ℂ) * u, ⟨(hseg_out z hz (2 * ε) ⟨by linarith, le_rfl⟩).1, ?_⟩,
        ⟨2 * ε, ⟨by linarith, le_rfl⟩, rfl⟩⟩
      have hdz := hdot_near hz.1
      change ρ < ((z + ((2 * ε : ℝ) : ℂ) * u).re - a.re) * u.re +
        ((z + ((2 * ε : ℝ) : ℂ) * u).im - a.im) * u.im
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        zero_mul, sub_zero, add_zero]; nlinarith
    have hHseg : ∀ z ∈ B₀, IsPreconnected (H ∪ seg z) := fun z hz =>
      hH_conv.isPreconnected.union' (hmeet z hz) (isPreconnected_Icc.image _ (by fun_prop))
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    obtain ⟨p₀, hp₀⟩ := hH_ne
    have lift : ∀ q ∈ U₂, ∃ S : Set ℂ, S ⊆ U₂ ∧ IsPreconnected S ∧ p₀ ∈ S ∧ q ∈ S := by
      rintro q (hq | hq)
      · exact ⟨H, Set.subset_union_left, hH_conv.isPreconnected, hp₀, hq⟩
      · simp only [Set.mem_iUnion] at hq
        rcases hq with ⟨z, hzB, hqs⟩
        exact ⟨H ∪ seg z, Set.union_subset Set.subset_union_left
          (fun _ hv => Set.mem_union_right _ (Set.mem_biUnion hzB hv)),
          hHseg z hzB, Or.inl hp₀, Or.inr hqs⟩
    obtain ⟨Sx, hSx, hcx, hpSx, hxS⟩ := lift x hx
    obtain ⟨Sy, hSy, hcy, hpSy, hyS⟩ := lift y hy
    exact ⟨Sx ∪ Sy, Set.union_subset hSx hSy, Or.inl hxS, Or.inr hyS, hcx.union p₀ hpSx hpSy hcy⟩
  have hcov : Metric.ball w ε ∩ (curves N)ᶜ ⊆ U₁ ∪ U₂ := fun x ⟨hxb, hxc⟩ => by
    rcases lt_trichotomy ‖x - a‖ ρ with hlt | heq | hgt
    · exact Or.inl ⟨Metric.ball_subset_ball (by linarith) hxb,
        by simpa [Metric.mem_ball, dist_eq_norm] using hlt⟩
    · exact absurd (mem_curves_iff.mpr ⟨i, j, hij, by simpa [circ, Metric.mem_sphere, dist_eq_norm, a, ρ] using heq⟩) hxc
    · refine Or.inr (Or.inr (Set.mem_biUnion ⟨hxb, ?_⟩ ⟨0, ⟨le_rfl, by linarith⟩, by simp⟩))
      simpa [Metric.mem_closedBall, dist_eq_norm] using hgt
  have hcl_both : ∀ w' ∈ Metric.ball w ε ∩ (curves N \ verts N),
      w' ∈ closure U₁ ∧ w' ∈ closure U₂ := by
    rintro w' ⟨hwb, hw'c, _⟩
    rcases mem_curves_iff.mp hw'c with ⟨p, q, hpq, hwpq⟩
    have heq : circ N p q = circ N i j := by
      by_contra hne
      exact hdisj (Metric.ball_subset_ball (by linarith) hwb)
        (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, by simp [hpq, hne, hwpq]⟩⟩)
    rw [heq] at hwpq
    have hw'a : ‖w' - a‖ = ρ := by simpa [circ, Metric.mem_sphere, dist_eq_norm, a, ρ] using hwpq
    have hwb' : ‖w' - w‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hwb
    obtain ⟨hc1, hc2⟩ :=
      sphere_mem_closure_in_out (r := r) hρ (by linarith only [hεr, hr]) hw'a hwb'
    refine ⟨hc1, closure_mono (fun z hz => ?_) hc2⟩
    exact Or.inr (Set.mem_biUnion hz ⟨0, ⟨le_rfl, by linarith only [hε]⟩, by simp⟩)
  exact ⟨ε, U₁, U₂, hε, hU1_ne, hH_ne.mono Set.subset_union_left, hU1_sub, hU2_sub,
    ((convex_ball w r).inter (convex_ball a ρ)).isPreconnected, hU2_conn, hcov, hcl_both⟩

private lemma face_meets_edge {F : Set ℂ} (hF : F ∈ faces N) :
    ∃ e ∈ edges N, (e ∩ closure F).Nonempty := by
  rcases hF with ⟨z₀, hz₀, rfl, hbdd⟩
  set F := connectedComponentIn (curves N)ᶜ z₀
  have hF_open : IsOpen F := isClosed_curves.isOpen_compl.connectedComponentIn
  have hz₀F : z₀ ∈ F := mem_connectedComponentIn hz₀
  obtain ⟨R, hR⟩ := hbdd.subset_ball z₀
  let badSlopes : Set ℝ := (fun v : ℂ => (v - z₀).im / (v - z₀).re) '' verts N
  obtain ⟨m, hm⟩ : badSlopesᶜ.Nonempty := (verts_finite.image _).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, badSlopes, Set.mem_image, not_exists, not_and] at hm
  let dir : ℂ := ⟨1, m⟩
  have hdir_pos : 0 < ‖dir‖ := norm_pos_iff.mpr (fun h => by
    have := congr_arg Complex.re h; simp [dir] at this)
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Icc 0 t, z₀ + (s : ℂ) * dir ∈ F}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, fun s hs => by
    have : s = 0 := le_antisymm hs.2 hs.1; simpa [this] using hz₀F⟩
  have hSbdd : BddAbove S := ⟨R / ‖dir‖, fun t ⟨ht0, ht⟩ => by
    have hmem := hR (ht t ⟨ht0, le_rfl⟩)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht0] at hmem
    exact (le_div_iff₀ hdir_pos).mpr hmem.le⟩
  set t₀ : ℝ := sSup S
  obtain ⟨δ, hδ, hδF⟩ := Metric.isOpen_iff.mp hF_open z₀ hz₀F
  have ht₀_pos : 0 < t₀ := by
    set t₁ : ℝ := δ / (2 * ‖dir‖)
    have ht₁ : 0 < t₁ := div_pos hδ (by linarith)
    refine lt_of_lt_of_le ht₁ (le_csSup hSbdd ⟨ht₁.le, fun s ⟨hs0, hs1⟩ => hδF ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖dir‖ ≤ t₁ * ‖dir‖ := mul_le_mul_of_nonneg_right hs1 hdir_pos.le
      _ = δ / 2 := by simp only [t₁]; field_simp
      _ < δ := by linarith
  set w : ℂ := z₀ + (t₀ : ℂ) * dir
  have hw_cl : w ∈ closure F := by
    rw [Metric.mem_closure_iff]
    intro η hη
    set ε := η / (2 * ‖dir‖)
    have hε : 0 < ε := div_pos hη (by linarith)
    obtain ⟨t, htS, htt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hε)
    have htle : t ≤ t₀ := le_csSup hSbdd htS
    refine ⟨z₀ + (t : ℂ) * dir, htS.2 t ⟨htS.1, le_rfl⟩, ?_⟩
    rw [dist_eq_norm, show w - (z₀ + (t : ℂ) * dir) = ((t₀ - t : ℝ) : ℂ) * dir by
      simp only [w]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr htle)]
    calc (t₀ - t) * ‖dir‖ ≤ ε * ‖dir‖ := mul_le_mul_of_nonneg_right (by linarith) hdir_pos.le
      _ = η / 2 := by simp only [ε]; field_simp
      _ < η := by linarith
  have hw_notF : w ∉ F := by
    intro hwF
    obtain ⟨η, hη, hηF⟩ := Metric.isOpen_iff.mp hF_open w hwF
    set ε := min t₀ (η / (2 * ‖dir‖))
    have hε : 0 < ε := lt_min ht₀_pos (div_pos hη (by linarith))
    obtain ⟨t, htS, htt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hε)
    have hnew : t₀ + ε / 2 ∈ S := by
      refine ⟨by linarith, fun s ⟨hs0, hs1⟩ => ?_⟩
      by_cases hst : s ≤ t
      · exact htS.2 s ⟨hs0, hst⟩
      · apply hηF
        rw [Metric.mem_ball, dist_eq_norm,
          show z₀ + (s : ℂ) * dir - w = ((s - t₀ : ℝ) : ℂ) * dir by
            simp only [w]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have habs : |s - t₀| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |s - t₀| * ‖dir‖ ≤ (η / (2 * ‖dir‖)) * ‖dir‖ :=
              mul_le_mul_of_nonneg_right (habs.trans (min_le_right _ _)) hdir_pos.le
          _ = η / 2 := by field_simp
          _ < η := by linarith
    linarith [le_csSup hSbdd hnew]
  have hw_curves : w ∈ curves N := by
    by_contra hwc
    have hF_cl : IsClosed ((Subtype.val : ↥(curves N)ᶜ → ℂ) ⁻¹' F) := by
      have : (Subtype.val : ↥(curves N)ᶜ → ℂ) ⁻¹' F =
          connectedComponent (⟨z₀, hz₀⟩ : ↥(curves N)ᶜ) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_preimage, F, connectedComponentIn, dif_pos hz₀]
        exact ⟨by rintro ⟨⟨_, _⟩, hmem, rfl⟩; exact hmem, fun hmem => ⟨⟨x, hx⟩, hmem, rfl⟩⟩
      rw [this]; exact isClosed_connectedComponent
    rw [isClosed_induced_iff] at hF_cl
    rcases hF_cl with ⟨C, hC_cl, hC_eq⟩
    have hFC : F ⊆ C := fun x hx => by
      have hx' : x ∈ (curves N)ᶜ := connectedComponentIn_subset _ _ hx
      have : (⟨x, hx'⟩ : ↥(curves N)ᶜ) ∈ Subtype.val ⁻¹' C := by rw [hC_eq]; exact hx
      exact this
    have hwC : w ∈ C := hC_cl.closure_subset (closure_mono hFC hw_cl)
    have : (⟨w, hwc⟩ : ↥(curves N)ᶜ) ∈ Subtype.val ⁻¹' F := by rw [← hC_eq]; exact hwC
    exact hw_notF this
  have hw_nvert : w ∉ verts N := fun hwv => by
    apply hm w hwv
    have hre : (w - z₀).re = t₀ := by simp [w, dir]
    have him : (w - z₀).im = t₀ * m := by simp [w, dir]
    rw [hre, him, mul_div_cancel_left₀ _ ht₀_pos.ne']
  have hw_diff : w ∈ curves N \ verts N := ⟨hw_curves, hw_nvert⟩
  exact ⟨connectedComponentIn (curves N \ verts N) w, ⟨w, hw_diff, rfl⟩,
    w, mem_connectedComponentIn hw_diff, hw_cl⟩

private lemma faces_finite : (faces N).Finite := by
  classical
  let twoFaces : Set ℂ → Set (Set ℂ) := fun e =>
    if h : ∃ w ∈ curves N \ verts N, e = connectedComponentIn (curves N \ verts N) w then
      let hw := (Classical.choose_spec h).1
      let s1 := local_two_sides hw
      let s2 := Classical.choose_spec (Classical.choose_spec s1)
      let hs := Classical.choose_spec s2
      {connectedComponentIn (curves N)ᶜ hs.2.1.some,
        connectedComponentIn (curves N)ᶜ hs.2.2.1.some}
    else ∅
  refine (edges_finite.biUnion (t := twoFaces) fun e _ => by
    simp only [twoFaces]
    split_ifs <;> [exact (Set.finite_singleton _).insert _; exact Set.finite_empty]).subset ?_
  intro F hF
  obtain ⟨e, he, x₀, hx₀e, hx₀F⟩ := face_meets_edge hF
  have hF_sub : F ⊆ (curves N)ᶜ := by
    rcases hF with ⟨_, _, rfl, _⟩; exact connectedComponentIn_subset _ _
  have hF_cc : ∀ {y : ℂ}, y ∈ F → F = connectedComponentIn (curves N)ᶜ y := by
    intro y hy; rcases hF with ⟨_, _, rfl, _⟩; exact connectedComponentIn_eq hy
  have hlocal_hit : ∀ {w : ℂ} (hw : w ∈ curves N \ verts N), w ∈ closure F →
      let s1 := local_two_sides hw
      let U₁ := Classical.choose (Classical.choose_spec s1)
      let s2 := Classical.choose_spec (Classical.choose_spec s1)
      let U₂ := Classical.choose s2
      let hs := Classical.choose_spec s2
      (U₁ ⊆ F ∧ F = connectedComponentIn (curves N)ᶜ hs.2.1.some) ∨
      (U₂ ⊆ F ∧ F = connectedComponentIn (curves N)ᶜ hs.2.2.1.some) := by
    intro w hw hwcl
    set s1 := local_two_sides hw
    set ε := Classical.choose s1
    set U₁ := Classical.choose (Classical.choose_spec s1)
    set s2 := Classical.choose_spec (Classical.choose_spec s1)
    set U₂ := Classical.choose s2
    set hs := Classical.choose_spec s2
    obtain ⟨hε, hU1ne, hU2ne, hU1c, hU2c, hU1p, hU2p, hcov, _⟩ := hs
    obtain ⟨y, hyF, hyb⟩ := Metric.mem_closure_iff.mp hwcl ε hε
    rw [dist_comm] at hyb
    rcases hcov ⟨hyb, hF_sub hyF⟩ with hy1 | hy2
    · left
      have hsub : U₁ ⊆ F := by rw [hF_cc hyF]; exact hU1p.subset_connectedComponentIn hy1 hU1c
      exact ⟨hsub, hF_cc (hsub hU1ne.some_mem)⟩
    · right
      have hsub : U₂ ⊆ F := by rw [hF_cc hyF]; exact hU2p.subset_connectedComponentIn hy2 hU2c
      exact ⟨hsub, hF_cc (hsub hU2ne.some_mem)⟩
  have he_ex : ∃ w ∈ curves N \ verts N, e = connectedComponentIn (curves N \ verts N) w := he
  set w₀ := Classical.choose he_ex
  obtain ⟨hw₀, he_eq⟩ := Classical.choose_spec he_ex
  have he_sub : e ⊆ curves N \ verts N := by rw [he_eq]; exact connectedComponentIn_subset _ _
  have he_conn : IsPreconnected e := by rw [he_eq]; exact isPreconnected_connectedComponentIn
  have hopen_in : ∀ w (hw : w ∈ e ∩ closure F), ∃ ε > 0, Metric.ball w ε ∩ e ⊆ closure F := by
    rintro w ⟨hwe, hwcl⟩
    have hw := he_sub hwe
    set s1 := local_two_sides hw
    set ε := Classical.choose s1
    set hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s1))
    refine ⟨ε, hs.1, fun w' ⟨hw'b, hw'e⟩ => ?_⟩
    obtain ⟨hcl1, hcl2⟩ := hs.2.2.2.2.2.2.2.2 w' ⟨hw'b, he_sub hw'e⟩
    rcases hlocal_hit hw hwcl with ⟨hsub, _⟩ | ⟨hsub, _⟩
    · exact closure_mono hsub hcl1
    · exact closure_mono hsub hcl2
  let G : Set ℂ := ⋃ w : ℂ, ⋃ hw : w ∈ e ∩ closure F,
    Metric.ball w (Classical.choose (hopen_in w hw))
  have hG_open : IsOpen G := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have he_inter : e ∩ closure F = e ∩ G := by
    ext z; constructor
    · intro hz
      exact ⟨hz.1, Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz,
        Metric.mem_ball_self (Classical.choose_spec (hopen_in z hz)).1⟩⟩⟩
    · rintro ⟨hze, hzG⟩
      simp only [G, Set.mem_iUnion] at hzG
      rcases hzG with ⟨w, hw, hzb⟩
      exact ⟨hze, (Classical.choose_spec (hopen_in w hw)).2 ⟨hzb, hze⟩⟩
  have hw₀_cl : w₀ ∈ closure F := by
    by_contra hnot
    have hcover : e ⊆ G ∪ (closure F)ᶜ := fun z hze => by
      by_cases hzc : z ∈ closure F
      · left; exact ((Set.ext_iff.mp he_inter z).mp ⟨hze, hzc⟩).2
      · exact Or.inr hzc
    rcases he_conn G (closure F)ᶜ hG_open isClosed_closure.isOpen_compl hcover
      ⟨x₀, hx₀e, ((Set.ext_iff.mp he_inter x₀).mp ⟨hx₀e, hx₀F⟩).2⟩
      ⟨w₀, he_eq ▸ mem_connectedComponentIn hw₀, hnot⟩ with ⟨z, hze, hzG, hznc⟩
    exact hznc ((Set.ext_iff.mp he_inter z).mpr ⟨hze, hzG⟩).2
  refine Set.mem_biUnion he ?_
  simp only [twoFaces, he_ex, ↓reduceDIte]
  rcases hlocal_hit hw₀ hw₀_cl with ⟨_, hEq⟩ | ⟨_, hEq⟩
  · exact Or.inl hEq
  · exact Or.inr hEq

/-! ## Section 4: The crescent `F₀` is a digon face of the 235-gon arrangement -/

private noncomputable def e₀ : ℂ := (c₂ - c₁) / (d₀ : ℂ)
private noncomputable def α₀ : ℝ := (r₁ ^ 2 - r₂ ^ 2 + d₀ ^ 2) / (2 * d₀)
private noncomputable def η₀ : ℝ := Real.sqrt (r₁ ^ 2 - α₀ ^ 2)

private noncomputable def Φ (x y : ℝ) : ℂ := c₁ + ((x : ℂ) + (y : ℂ) * Complex.I) * e₀
private noncomputable def lo (y : ℝ) : ℝ := -Real.sqrt (r₁ ^ 2 - y ^ 2)
private noncomputable def hi (y : ℝ) : ℝ := d₀ - Real.sqrt (r₂ ^ 2 - y ^ 2)

private noncomputable def uPos : ℂ := Φ α₀ η₀
private noncomputable def uNeg : ℂ := Φ α₀ (-η₀)
private noncomputable def A₁ : Set ℂ := {z ∈ C₁ | r₂ < ‖z - c₂‖}
private noncomputable def A₂ : Set ℂ := {z ∈ C₂ | ‖z - c₁‖ < r₁}

private lemma crescent_params :
    ‖e₀‖ = 1 ∧ -r₁ < α₀ ∧ α₀ < 0 ∧ 0 < η₀ ∧ η₀ < r₁ ∧ η₀ < r₂ ∧
    α₀ ^ 2 + η₀ ^ 2 = r₁ ^ 2 ∧ (α₀ - d₀) ^ 2 + η₀ ^ 2 = r₂ ^ 2 := by
  obtain ⟨hr1, hr2, _, hgap, hd0, _, hobt⟩ := two_circle_ineqs
  have he : ‖e₀‖ = 1 := by
    rw [show e₀ = (c₂ - c₁) / (d₀ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd0]
    exact div_self hd0.ne'
  have hα_lo : -r₁ < α₀ := by
    simp only [α₀]; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hα_hi : α₀ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hdiff_pos : 0 < r₁ ^ 2 - α₀ ^ 2 := by nlinarith
  have hη_pos : 0 < η₀ := Real.sqrt_pos.mpr hdiff_pos
  have hsq1 : α₀ ^ 2 + η₀ ^ 2 = r₁ ^ 2 := by simp only [η₀, Real.sq_sqrt hdiff_pos.le]; ring
  have hsq2 : (α₀ - d₀) ^ 2 + η₀ ^ 2 = r₂ ^ 2 := by
    have : (α₀ - d₀) ^ 2 - α₀ ^ 2 = r₂ ^ 2 - r₁ ^ 2 := by simp only [α₀]; field_simp; ring
    linarith
  exact ⟨he, hα_lo, hα_hi, hη_pos, by nlinarith [sq_pos_of_neg hα_hi], by nlinarith, hsq1, hsq2⟩

private lemma Φ_dists (x y : ℝ) :
    ‖Φ x y - c₁‖ ^ 2 = x ^ 2 + y ^ 2 ∧ ‖Φ x y - c₂‖ ^ 2 = (x - d₀) ^ 2 + y ^ 2 := by
  obtain ⟨he, _⟩ := crescent_params
  have hd0 := two_circle_ineqs.2.2.2.2.1
  have h1 : Φ x y - c₁ = ((x : ℂ) + (y : ℂ) * Complex.I) * e₀ := by simp [Φ]
  have h2 : Φ x y - c₂ = (((x - d₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I) * e₀ := by
    have hc : c₂ - c₁ = (d₀ : ℂ) * e₀ := by
      have hdc : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
      exact (mul_div_cancel₀ _ hdc).symm
    simp only [Φ]; push_cast; linear_combination -hc
  constructor
  · rw [h1, norm_mul, he, mul_one, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  · rw [h2, norm_mul, he, mul_one, Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private lemma Φ_surj (z : ℂ) : ∃ x y : ℝ, Φ x y = z := by
  obtain ⟨he, _⟩ := crescent_params
  have hne : e₀ ≠ 0 := fun h => by simp [h] at he
  let w := (z - c₁) / e₀
  exact ⟨w.re, w.im, by simp only [Φ, Complex.re_add_im w, w, div_mul_cancel₀ _ hne, add_sub_cancel]⟩

private lemma lo_hi_props {y : ℝ} (hy : |y| < η₀) :
    lo y < hi y ∧ hi y < α₀ ∧ lo y ^ 2 + y ^ 2 = r₁ ^ 2 ∧ (hi y - d₀) ^ 2 + y ^ 2 = r₂ ^ 2 := by
  obtain ⟨_, _, hα_hi, _, _, _, hsq1, hsq2⟩ := crescent_params
  have hd0 := two_circle_ineqs.2.2.2.2.1
  have hy2 : y ^ 2 < η₀ ^ 2 := by nlinarith [abs_lt.mp hy]
  have h1 : 0 < r₁ ^ 2 - y ^ 2 := by nlinarith
  have h2 : 0 < r₂ ^ 2 - y ^ 2 := by nlinarith
  have hlo_sq : lo y ^ 2 + y ^ 2 = r₁ ^ 2 := by simp only [lo, neg_sq, Real.sq_sqrt h1.le]; ring
  have hhi_sq : (hi y - d₀) ^ 2 + y ^ 2 = r₂ ^ 2 := by
    simp only [hi, sub_sub_cancel_left, neg_sq, Real.sq_sqrt h2.le]; ring
  have hs1 : -α₀ < Real.sqrt (r₁ ^ 2 - y ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs2 : d₀ - α₀ < Real.sqrt (r₂ ^ 2 - y ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlo_hi : lo y < hi y := by
    simp only [lo, hi]
    have hsq : r₂ ^ 2 - y ^ 2 < (d₀ + Real.sqrt (r₁ ^ 2 - y ^ 2)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt h1.le]
      have : 2 * d₀ * (-α₀) < 2 * d₀ * Real.sqrt (r₁ ^ 2 - y ^ 2) := by nlinarith
      nlinarith
    have hpos : 0 < d₀ + Real.sqrt (r₁ ^ 2 - y ^ 2) := by positivity
    nlinarith [Real.sq_sqrt h2.le, Real.sqrt_nonneg (r₂ ^ 2 - y ^ 2)]
  exact ⟨hlo_hi, by simp only [hi]; linarith, hlo_sq, hhi_sq⟩

private lemma lo_hi_at_end {y : ℝ} (hy : y = η₀ ∨ y = -η₀) :
    lo y = α₀ ∧ hi y = α₀ := by
  obtain ⟨_, _, hα_hi, _, _, _, hsq1, hsq2⟩ := crescent_params
  have hd0 := two_circle_ineqs.2.2.2.2.1
  have hy2 : y ^ 2 = η₀ ^ 2 := by rcases hy with rfl | rfl <;> ring
  have h1 : r₁ ^ 2 - y ^ 2 = (-α₀) ^ 2 := by linarith
  have h2 : r₂ ^ 2 - y ^ 2 = (d₀ - α₀) ^ 2 := by linarith
  have hnn1 : 0 ≤ -α₀ := by linarith
  have hnn2 : 0 ≤ d₀ - α₀ := by linarith
  exact ⟨by rw [lo, h1, Real.sqrt_sq hnn1, neg_neg],
    by rw [hi, h2, Real.sqrt_sq hnn2]; ring⟩

private lemma mem_F0_iff (x y : ℝ) :
    Φ x y ∈ F₀ ↔ y ∈ Ioo (-η₀) η₀ ∧ lo y < x ∧ x < hi y := by
  obtain ⟨_, _, hα_hi, hη_pos, _, _, hsq1, hsq2⟩ := crescent_params
  obtain ⟨hr1, hr2, _, _, hd0, _, _⟩ := two_circle_ineqs
  obtain ⟨hd1, hd2⟩ := Φ_dists x y
  have hiff : Φ x y ∈ F₀ ↔ x ^ 2 + y ^ 2 < r₁ ^ 2 ∧ r₂ ^ 2 < (x - d₀) ^ 2 + y ^ 2 := by
    simp only [F₀, Set.mem_inter_iff, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
      not_le, dist_eq_norm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [← hd1]; nlinarith [norm_nonneg (Φ x y - c₁)],
        by rw [← hd2]; nlinarith [norm_nonneg (Φ x y - c₂)]⟩,
      fun ⟨h1, h2⟩ => ⟨by nlinarith [norm_nonneg (Φ x y - c₁)],
        by nlinarith [norm_nonneg (Φ x y - c₂)]⟩⟩
  rw [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    have hxα : x < α₀ := by
      have hαd : 2 * d₀ * α₀ = r₁ ^ 2 - r₂ ^ 2 + d₀ ^ 2 := by
        simp only [α₀]; have h2d : 2 * d₀ ≠ 0 := by linarith only [hd0]
        exact mul_div_cancel₀ _ h2d
      have h2x : 2 * d₀ * x < 2 * d₀ * α₀ := by linarith only [h1, h2, hαd]
      exact lt_of_mul_lt_mul_left h2x (by linarith only [hd0])
    have hy2 : y ^ 2 < η₀ ^ 2 := by
      have : (-α₀) ^ 2 < (-x) ^ 2 :=
        pow_lt_pow_left₀ (by linarith only [hxα]) (by linarith only [hα_hi]) (by decide)
      linarith only [h1, hsq1, this]
    have hr1y : 0 < r₁ ^ 2 - y ^ 2 := by linarith [sq_nonneg α₀]
    have hr2y : 0 < r₂ ^ 2 - y ^ 2 := by linarith [sq_nonneg (α₀ - d₀)]
    have hyabs : |y| < η₀ := lt_of_sq_lt_sq_nonneg hη_pos.le (by rwa [sq_abs])
    refine ⟨abs_lt.mp hyabs, ?_, ?_⟩
    · simp only [lo]
      linarith only [Real.lt_sqrt_of_sq_lt (show (-x) ^ 2 < r₁ ^ 2 - y ^ 2 by linarith only [h1])]
    · simp only [hi]
      have hsq : (Real.sqrt (r₂ ^ 2 - y ^ 2)) ^ 2 < (d₀ - x) ^ 2 := by
        rw [Real.sq_sqrt hr2y.le]; linarith only [h2]
      linarith only [lt_of_sq_lt_sq_nonneg (show 0 ≤ d₀ - x by linarith only [hxα, hα_hi, hd0]) hsq]
  · rintro ⟨hy, hlo, hhi⟩
    obtain ⟨_, hhi_α, hlo_sq, hhi_sq⟩ := lo_hi_props (abs_lt.mpr hy)
    exact ⟨by nlinarith, by nlinarith⟩

private lemma mem_K0_iff (x y : ℝ) :
    Φ x y ∈ K₀ ↔ y ∈ Icc (-η₀) η₀ ∧ lo y ≤ x ∧ x ≤ hi y := by
  obtain ⟨_, _, hα_hi, hη_pos, _, _, hsq1, hsq2⟩ := crescent_params
  obtain ⟨hr1, hr2, _, _, hd0, _, _⟩ := two_circle_ineqs
  obtain ⟨hd1, hd2⟩ := Φ_dists x y
  have hiff : Φ x y ∈ K₀ ↔ x ^ 2 + y ^ 2 ≤ r₁ ^ 2 ∧ r₂ ^ 2 ≤ (x - d₀) ^ 2 + y ^ 2 := by
    simp only [K₀, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_compl_iff, Metric.mem_ball,
      not_lt, dist_eq_norm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by rw [← hd1]; nlinarith [norm_nonneg (Φ x y - c₁)],
        by rw [← hd2]; nlinarith [norm_nonneg (Φ x y - c₂)]⟩,
      fun ⟨h1, h2⟩ => ⟨by nlinarith [norm_nonneg (Φ x y - c₁)],
        by nlinarith [norm_nonneg (Φ x y - c₂)]⟩⟩
  rw [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    have hxα : x ≤ α₀ := by
      have hαd : 2 * d₀ * α₀ = r₁ ^ 2 - r₂ ^ 2 + d₀ ^ 2 := by
        simp only [α₀]; have h2d : 2 * d₀ ≠ 0 := by linarith only [hd0]
        exact mul_div_cancel₀ _ h2d
      have h2x : 2 * d₀ * x ≤ 2 * d₀ * α₀ := by linarith only [h1, h2, hαd]
      exact le_of_mul_le_mul_left h2x (by linarith only [hd0])
    have hy2 : y ^ 2 ≤ η₀ ^ 2 := by
      have : (-α₀) ^ 2 ≤ (-x) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hα_hi]) (by linarith only [hxα]) 2
      linarith only [h1, hsq1, this]
    have hr1y : 0 ≤ r₁ ^ 2 - y ^ 2 := by linarith [sq_nonneg α₀]
    have hr2y : 0 ≤ r₂ ^ 2 - y ^ 2 := by linarith [sq_nonneg (α₀ - d₀)]
    have hyabs : |y| ≤ η₀ := abs_le_of_sq_le_sq hη_pos.le hy2
    refine ⟨abs_le.mp hyabs, ?_, ?_⟩
    · simp only [lo]
      have habs := abs_le_of_sq_le_sq (Real.sqrt_nonneg _)
        (show (-x) ^ 2 ≤ (Real.sqrt (r₁ ^ 2 - y ^ 2)) ^ 2 by rw [Real.sq_sqrt hr1y]; linarith only [h1])
      linarith only [(abs_le.mp habs).2]
    · simp only [hi]
      have habs := abs_le_of_sq_le_sq (show 0 ≤ d₀ - x by linarith only [hxα, hα_hi, hd0])
        (show (Real.sqrt (r₂ ^ 2 - y ^ 2)) ^ 2 ≤ (d₀ - x) ^ 2 by
          rw [Real.sq_sqrt hr2y]; linarith only [h2])
      linarith only [(abs_le.mp habs).2]
  · rintro ⟨hy, hlo, hhi⟩
    rcases eq_or_lt_of_le hy.2 with rfl | hlt2
    · obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inl rfl)
      have hx : x = α₀ := le_antisymm (hhi.trans e2.le) (e1.symm.le.trans hlo)
      subst hx; exact ⟨hsq1.le, hsq2.ge⟩
    · rcases eq_or_lt_of_le hy.1 with hEq | hlt1
      · obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inr hEq.symm)
        have hx : x = α₀ := le_antisymm (hhi.trans e2.le) (e1.symm.le.trans hlo)
        subst hx; rw [← hEq]; exact ⟨by linarith, by linarith⟩
      · obtain ⟨_, hhi_α, hlo_sq, hhi_sq⟩ := lo_hi_props (abs_lt.mpr ⟨hlt1, hlt2⟩)
        exact ⟨by nlinarith, by nlinarith⟩

private lemma A1_eq_image : A₁ = (fun y => Φ (lo y) y) '' Ioo (-η₀) η₀ := by
  obtain ⟨hr1, hr2, _, _, hd0, _, _⟩ := two_circle_ineqs
  have hα_neg := crescent_params.2.2.1
  ext z; constructor
  · intro ⟨hz1, hz2⟩
    obtain ⟨x, y, rfl⟩ := Φ_surj z
    have hK : Φ x y ∈ K₀ := ⟨Metric.sphere_subset_closedBall hz1,
      by simp [Metric.mem_ball, dist_eq_norm]; exact hz2.le⟩
    obtain ⟨hy, hlo, hhi⟩ := (mem_K0_iff x y).mp hK
    obtain ⟨hd1, hd2⟩ := Φ_dists x y
    have h1 : x ^ 2 + y ^ 2 = r₁ ^ 2 := by
      have : ‖Φ x y - c₁‖ = r₁ := by simpa [C₁, circ, c₁, r₁, dist_eq_norm] using hz1
      rw [← hd1, this]
    have h2 : r₂ ^ 2 < (x - d₀) ^ 2 + y ^ 2 := by rw [← hd2]; nlinarith [norm_nonneg (Φ x y - c₂)]
    have hy_oo : y ∈ Ioo (-η₀) η₀ := by
      refine ⟨lt_of_le_of_ne hy.1 fun hEq => ?_, lt_of_le_of_ne hy.2 fun hEq => ?_⟩
      · obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inr hEq.symm)
        have hx : x = α₀ := le_antisymm (hhi.trans e2.le) (e1.symm.le.trans hlo)
        subst hx; rw [← hEq] at h2; linarith [crescent_params.2.2.2.2.2.2.2]
      · subst hEq
        obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inl rfl)
        have hx : x = α₀ := le_antisymm (hhi.trans e2.le) (e1.symm.le.trans hlo)
        subst hx; linarith [crescent_params.2.2.2.2.2.2.2]
    obtain ⟨_, hhi_α, hlo_sq, _⟩ := lo_hi_props (abs_lt.mpr hy_oo)
    have hx : x = lo y := by nlinarith
    exact ⟨y, hy_oo, by rw [hx]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hlo_hi, hhi_α, hlo_sq, hhi_sq⟩ := lo_hi_props (abs_lt.mpr hy)
    obtain ⟨hd1, hd2⟩ := Φ_dists (lo y) y
    refine ⟨?_, ?_⟩
    · simp only [C₁, circ, Metric.mem_sphere, dist_eq_norm]
      change ‖Φ (lo y) y - c₁‖ = r₁; nlinarith [norm_nonneg (Φ (lo y) y - c₁)]
    · nlinarith [norm_nonneg (Φ (lo y) y - c₂)]

private lemma A2_eq_image : A₂ = (fun y => Φ (hi y) y) '' Ioo (-η₀) η₀ := by
  obtain ⟨hr1, hr2, _, _, hd0, _, _⟩ := two_circle_ineqs
  have hα_neg := crescent_params.2.2.1
  ext z; constructor
  · intro ⟨hz2, hz1⟩
    obtain ⟨x, y, rfl⟩ := Φ_surj z
    have hK : Φ x y ∈ K₀ := ⟨by simp [Metric.mem_closedBall, dist_eq_norm]; exact hz1.le,
      fun hb => (Metric.mem_ball.mp hb).ne hz2⟩
    obtain ⟨hy, hlo, hhi⟩ := (mem_K0_iff x y).mp hK
    obtain ⟨hd1, hd2⟩ := Φ_dists x y
    have h1 : x ^ 2 + y ^ 2 < r₁ ^ 2 := by rw [← hd1]; nlinarith [norm_nonneg (Φ x y - c₁)]
    have h2 : (x - d₀) ^ 2 + y ^ 2 = r₂ ^ 2 := by
      have : ‖Φ x y - c₂‖ = r₂ := by simpa [C₂, circ, c₂, r₂, dist_eq_norm] using hz2
      rw [← hd2, this]
    have hy_oo : y ∈ Ioo (-η₀) η₀ := by
      refine ⟨lt_of_le_of_ne hy.1 fun hEq => ?_, lt_of_le_of_ne hy.2 fun hEq => ?_⟩
      · obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inr hEq.symm)
        have hx : x = α₀ := le_antisymm (hhi.trans e2.le) (e1.symm.le.trans hlo)
        subst hx; rw [← hEq] at h1; linarith [crescent_params.2.2.2.2.2.2.1]
      · subst hEq
        obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inl rfl)
        have hx : x = α₀ := le_antisymm (hhi.trans e2.le) (e1.symm.le.trans hlo)
        subst hx; linarith [crescent_params.2.2.2.2.2.2.1]
    obtain ⟨_, hhi_α, _, hhi_sq⟩ := lo_hi_props (abs_lt.mpr hy_oo)
    have hx : x = hi y := by nlinarith
    exact ⟨y, hy_oo, by rw [hx]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hlo_hi, hhi_α, hlo_sq, hhi_sq⟩ := lo_hi_props (abs_lt.mpr hy)
    obtain ⟨hd1, hd2⟩ := Φ_dists (hi y) y
    refine ⟨?_, ?_⟩
    · simp only [C₂, circ, Metric.mem_sphere, dist_eq_norm]
      change ‖Φ (hi y) y - c₂‖ = r₂; nlinarith [norm_nonneg (Φ (hi y) y - c₂)]
    · nlinarith [norm_nonneg (Φ (hi y) y - c₁)]

private lemma u_pm_mem_C12 : uPos ∈ C₁ ∩ C₂ ∧ uNeg ∈ C₁ ∩ C₂ := by
  obtain ⟨hr1, hr2, _, _, _, _, _⟩ := two_circle_ineqs
  obtain ⟨_, _, _, _, _, _, hsq1, hsq2⟩ := crescent_params
  have check : ∀ y : ℝ, y ^ 2 = η₀ ^ 2 → Φ α₀ y ∈ C₁ ∩ C₂ := fun y hy => by
    obtain ⟨hd1, hd2⟩ := Φ_dists α₀ y
    refine ⟨?_, ?_⟩
    · simp only [C₁, circ, Metric.mem_sphere, dist_eq_norm]
      change ‖Φ α₀ y - c₁‖ = r₁; nlinarith [norm_nonneg (Φ α₀ y - c₁)]
    · simp only [C₂, circ, Metric.mem_sphere, dist_eq_norm]
      change ‖Φ α₀ y - c₂‖ = r₂; nlinarith [norm_nonneg (Φ α₀ y - c₂)]
  exact ⟨check η₀ rfl, check (-η₀) (neg_sq η₀)⟩

private lemma u_pm_mem_verts : uPos ∈ verts N ∧ uNeg ∈ verts N := by
  obtain ⟨⟨h1p, h2p⟩, ⟨h1m, h2m⟩⟩ := u_pm_mem_C12
  exact ⟨Or.inr ⟨i₁, j₁, i₂, j₂, by decide, by decide, C1_ne_C2, h1p, h2p⟩,
    Or.inr ⟨i₁, j₁, i₂, j₂, by decide, by decide, C1_ne_C2, h1m, h2m⟩⟩

private lemma affine_interp {a b x : ℝ} (hne : b - a ≠ 0) :
    (1 - (x - a) / (b - a)) * a + (x - a) / (b - a) * b = x := by
  have h : (x - a) / (b - a) * (b - a) = x - a := div_mul_cancel₀ _ hne
  linarith [show (1 - (x - a) / (b - a)) * a + (x - a) / (b - a) * b =
    a + (x - a) / (b - a) * (b - a) by ring]

private lemma closure_F0_eq_K0 : closure F₀ = K₀ := by
  have hη : 0 < η₀ := crescent_params.2.2.2.1
  have hK_cl : IsClosed K₀ := isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl
  let ψ : ℝ × ℝ → ℂ := fun p => Φ ((1 - p.2) * lo p.1 + p.2 * hi p.1) p.1
  have hψ_cont : Continuous ψ := by unfold ψ Φ lo hi; fun_prop
  have hF_img : ψ '' (Ioo (-η₀) η₀ ×ˢ Ioo (0 : ℝ) 1) = F₀ := by
    ext z; constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hlt := (lo_hi_props (abs_lt.mpr hy)).1
      exact (mem_F0_iff _ _).mpr ⟨hy, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · intro hz
      obtain ⟨x, y, rfl⟩ := Φ_surj z
      obtain ⟨hy, hlo, hhi⟩ := (mem_F0_iff x y).mp hz
      have hpos : 0 < hi y - lo y := sub_pos.mpr (hlo.trans hhi)
      exact ⟨⟨y, (x - lo y) / (hi y - lo y)⟩, ⟨hy, div_pos (sub_pos.mpr hlo) hpos,
        (div_lt_one hpos).mpr (sub_lt_sub_right hhi (lo y))⟩,
        congrArg (fun u => Φ u y) (affine_interp hpos.ne')⟩
  have hK_img : ψ '' (Icc (-η₀) η₀ ×ˢ Icc (0 : ℝ) 1) = K₀ := by
    ext z; constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hle : lo y ≤ hi y := by
        rcases eq_or_lt_of_le hy.2 with rfl | h2
        · obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inl rfl); linarith
        · rcases eq_or_lt_of_le hy.1 with h1 | h1
          · obtain ⟨e1, e2⟩ := lo_hi_at_end (Or.inr h1.symm); linarith
          · exact (lo_hi_props (abs_lt.mpr ⟨h1, h2⟩)).1.le
      exact (mem_K0_iff _ _).mpr ⟨hy, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · intro hz
      obtain ⟨x, y, rfl⟩ := Φ_surj z
      obtain ⟨hy, hlo, hhi⟩ := (mem_K0_iff x y).mp hz
      by_cases hEq : lo y = hi y
      · have hx : x = lo y := le_antisymm (hhi.trans hEq.symm.le) hlo
        exact ⟨⟨y, 0⟩, ⟨hy, le_rfl, zero_le_one⟩, by simp [ψ, hx]⟩
      · have hlt : lo y < hi y := lt_of_le_of_ne (hlo.trans hhi) hEq
        have hpos : 0 < hi y - lo y := sub_pos.mpr hlt
        exact ⟨⟨y, (x - lo y) / (hi y - lo y)⟩, ⟨hy, div_nonneg (sub_nonneg.mpr hlo) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hhi (lo y))⟩,
          congrArg (fun u => Φ u y) (affine_interp hpos.ne')⟩
  have hcl_prod : closure (Ioo (-η₀) η₀ ×ˢ Ioo (0 : ℝ) 1) = Icc (-η₀) η₀ ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
  refine Set.Subset.antisymm (hK_cl.closure_subset_iff.mpr ?_) ?_
  · rw [← hF_img, ← hK_img]
    exact Set.image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  · rw [← hK_img, ← hcl_prod, ← hF_img]
    exact image_closure_subset_closure_image hψ_cont

private lemma isOpen_F0 : IsOpen F₀ :=
  Metric.isOpen_ball.inter isClosed_closedBall.isOpen_compl

private lemma frontier_F0_eq : frontier F₀ = A₁ ∪ A₂ ∪ {uPos, uNeg} := by
  rw [isOpen_F0.frontier_eq, closure_F0_eq_K0]
  ext z; constructor
  · rintro ⟨⟨h1, h2⟩, hnF⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at h2
    have hor : ‖z - c₁‖ = r₁ ∨ ‖z - c₂‖ = r₂ := by
      by_contra h; push Not at h
      exact hnF ⟨by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_ne h1 h.1,
        by simpa [Metric.mem_closedBall, dist_eq_norm] using lt_of_le_of_ne h2 h.2.symm⟩
    by_cases hboth : ‖z - c₁‖ = r₁ ∧ ‖z - c₂‖ = r₂
    · right
      obtain ⟨x, y, rfl⟩ := Φ_surj z
      obtain ⟨hd1, hd2⟩ := Φ_dists x y
      have e1 : x ^ 2 + y ^ 2 = r₁ ^ 2 := by rw [← hd1, hboth.1]
      have e2 : (x - d₀) ^ 2 + y ^ 2 = r₂ ^ 2 := by rw [← hd2, hboth.2]
      have hd0 := two_circle_ineqs.2.2.2.2.1
      have hx : x = α₀ := by
        have : 2 * d₀ * α₀ = r₁ ^ 2 - r₂ ^ 2 + d₀ ^ 2 := by simp only [α₀]; field_simp
        nlinarith
      subst hx
      have hy2 : y ^ 2 = η₀ ^ 2 := by linarith [crescent_params.2.2.2.2.2.2.1]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · left
      rcases hor with he1 | he2
      · exact Or.inl ⟨by simpa [C₁, circ, c₁, r₁, dist_eq_norm] using he1,
          lt_of_le_of_ne h2 (fun e => hboth ⟨he1, e.symm⟩)⟩
      · exact Or.inr ⟨by simpa [C₂, circ, c₂, r₂, dist_eq_norm] using he2,
          lt_of_le_of_ne h1 (fun e => hboth ⟨e, he2⟩)⟩
  · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | (rfl | rfl))
    · exact ⟨⟨Metric.sphere_subset_closedBall h1,
        by simp [Metric.mem_ball, dist_eq_norm]; exact h2.le⟩,
        fun hF => (Metric.mem_ball.mp hF.1).ne h1⟩
    · exact ⟨⟨by simp [Metric.mem_closedBall, dist_eq_norm]; exact h1.le,
        fun hb => (Metric.mem_ball.mp hb).ne h2⟩,
        fun hF => hF.2 (Metric.sphere_subset_closedBall h2)⟩
    · obtain ⟨h1, h2⟩ := u_pm_mem_C12.1
      exact ⟨⟨Metric.sphere_subset_closedBall h1, fun hb => (Metric.mem_ball.mp hb).ne h2⟩,
        fun hF => (Metric.mem_ball.mp hF.1).ne h1⟩
    · obtain ⟨h1, h2⟩ := u_pm_mem_C12.2
      exact ⟨⟨Metric.sphere_subset_closedBall h1, fun hb => (Metric.mem_ball.mp hb).ne h2⟩,
        fun hF => (Metric.mem_ball.mp hF.1).ne h1⟩

private lemma F0_mem_faces : F₀ ∈ faces N := by
  have hη : 0 < η₀ := crescent_params.2.2.2.1
  let ψ : ℝ × ℝ → ℂ := fun p => Φ ((1 - p.2) * lo p.1 + p.2 * hi p.1) p.1
  have hψ_cont : Continuous ψ := by unfold ψ Φ lo hi; fun_prop
  have hF_eq : F₀ = ψ '' (Ioo (-η₀) η₀ ×ˢ Ioo (0 : ℝ) 1) := by
    ext z; constructor
    · intro hz
      obtain ⟨x, y, rfl⟩ := Φ_surj z
      obtain ⟨hy, hlo, hhi⟩ := (mem_F0_iff x y).mp hz
      have hpos : 0 < hi y - lo y := sub_pos.mpr (hlo.trans hhi)
      exact ⟨⟨y, (x - lo y) / (hi y - lo y)⟩, ⟨hy, div_pos (sub_pos.mpr hlo) hpos,
        (div_lt_one hpos).mpr (sub_lt_sub_right hhi (lo y))⟩,
        congrArg (fun u => Φ u y) (affine_interp hpos.ne')⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hlt := (lo_hi_props (abs_lt.mpr hy)).1
      exact (mem_F0_iff _ _).mpr ⟨hy, by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hconn : IsPreconnected F₀ := by
    rw [hF_eq]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hψ_cont.continuousOn
  let z₀ : ℂ := ψ (0, 1 / 2)
  have hz₀F : z₀ ∈ F₀ := by
    rw [hF_eq]; exact ⟨(0, 1 / 2), ⟨⟨by linarith, hη⟩, by norm_num⟩, rfl⟩
  have hF_sub : F₀ ⊆ (curves N)ᶜ := by
    intro z hz hzc
    rcases mem_curves_iff.mp hzc with ⟨a, b, hab, hzab⟩
    have hzK : z ∈ K₀ := closure_F0_eq_K0 ▸ subset_closure hz
    by_cases h1 : circ N a b = C₁
    · rw [h1] at hzab; exact (Metric.mem_ball.mp hz.1).ne hzab
    · by_cases h2 : circ N a b = C₂
      · rw [h2] at hzab; exact hz.2 (Metric.sphere_subset_closedBall hzab)
      · exact other_circles_disjoint a b hab h1 h2 hzK hzab
  have hF_fr : frontier F₀ ⊆ curves N := by
    rw [frontier_F0_eq]
    rintro z ((hz | hz) | (rfl | rfl))
    · exact mem_curves_iff.mpr ⟨i₁, j₁, by decide, hz.1⟩
    · exact mem_curves_iff.mpr ⟨i₂, j₂, by decide, hz.1⟩
    · exact mem_curves_iff.mpr ⟨i₁, j₁, by decide, u_pm_mem_C12.1.1⟩
    · exact mem_curves_iff.mpr ⟨i₁, j₁, by decide, u_pm_mem_C12.2.1⟩
  have hcc : F₀ = connectedComponentIn (curves N)ᶜ z₀ := by
    refine Set.Subset.antisymm (hconn.subset_connectedComponentIn hz₀F hF_sub) fun x hx => ?_
    by_contra hxF
    have hcover : connectedComponentIn (curves N)ᶜ z₀ ⊆ F₀ ∪ (closure F₀)ᶜ := fun y hy => by
      by_cases hyF : y ∈ F₀
      · exact Or.inl hyF
      · right; intro hycl
        have hyfr : y ∈ frontier F₀ := by
          rw [isOpen_F0.frontier_eq]; exact ⟨hycl, hyF⟩
        exact (connectedComponentIn_subset _ _ hy) (hF_fr hyfr)
    rcases isPreconnected_connectedComponentIn F₀ (closure F₀)ᶜ isOpen_F0
      isClosed_closure.isOpen_compl hcover ⟨z₀, mem_connectedComponentIn (hF_sub hz₀F), hz₀F⟩
      ⟨x, hx, (hcover hx).resolve_left hxF⟩ with ⟨y, _, hyF, hyncl⟩
    exact hyncl (subset_closure hyF)
  exact ⟨z₀, hF_sub hz₀F, hcc, Metric.isBounded_ball.subset Set.inter_subset_left⟩

private lemma A1_A2_edges :
    A₁ ∈ edges N ∧ A₂ ∈ edges N ∧ A₁ ≠ A₂ ∧
    {e ∈ edges N | e ⊆ frontier F₀} = {A₁, A₂} := by
  have hη : 0 < η₀ := crescent_params.2.2.2.1
  have hA1_sub_K : A₁ ⊆ K₀ := fun _ ⟨h1, h2⟩ =>
    ⟨Metric.sphere_subset_closedBall h1, by simp [Metric.mem_ball, dist_eq_norm]; exact h2.le⟩
  have hA2_sub_K : A₂ ⊆ K₀ := fun _ ⟨h2, h1⟩ =>
    ⟨by simp [Metric.mem_closedBall, dist_eq_norm]; exact h1.le,
      fun hb => (Metric.mem_ball.mp hb).ne h2⟩
  have hK_no_pt : ∀ z ∈ K₀, z ∉ Set.range (pt N) := by
    rintro z hz ⟨k, rfl⟩; have := (box_enclosure hz).1; rw [norm_pt] at this; linarith
  have hA1_nv : A₁ ⊆ curves N \ verts N := fun z hz => by
    refine ⟨mem_curves_iff.mpr ⟨i₁, j₁, by decide, hz.1⟩, ?_⟩
    rintro (hpt | ⟨i, j, k, l, hij, hkl, hne, h1, h2⟩)
    · exact hK_no_pt z (hA1_sub_K hz) hpt
    · have hnotC2 : z ∉ C₂ := by
        simp only [C₂, circ, Metric.mem_sphere, dist_eq_norm]; exact hz.2.ne'
      have e1 : circ N i j = C₁ := by
        by_contra h
        exact other_circles_disjoint i j hij h (fun e => hnotC2 (e ▸ h1)) (hA1_sub_K hz) h1
      have e2 : circ N k l = C₁ := by
        by_contra h
        exact other_circles_disjoint k l hkl h (fun e => hnotC2 (e ▸ h2)) (hA1_sub_K hz) h2
      exact hne (e1.trans e2.symm)
  have hA2_nv : A₂ ⊆ curves N \ verts N := fun z hz => by
    refine ⟨mem_curves_iff.mpr ⟨i₂, j₂, by decide, hz.1⟩, ?_⟩
    rintro (hpt | ⟨i, j, k, l, hij, hkl, hne, h1, h2⟩)
    · exact hK_no_pt z (hA2_sub_K hz) hpt
    · have hnotC1 : z ∉ C₁ := by
        simp only [C₁, circ, Metric.mem_sphere, dist_eq_norm]; exact hz.2.ne
      have e1 : circ N i j = C₂ := by
        by_contra h
        exact other_circles_disjoint i j hij (fun e => hnotC1 (e ▸ h1)) h (hA2_sub_K hz) h1
      have e2 : circ N k l = C₂ := by
        by_contra h
        exact other_circles_disjoint k l hkl (fun e => hnotC1 (e ▸ h2)) h (hA2_sub_K hz) h2
      exact hne (e1.trans e2.symm)
  let others : Set ℂ := ⋃ p : Fin N, ⋃ q : Fin N,
    if p ≠ q ∧ circ N p q ≠ C₁ ∧ circ N p q ≠ C₂ then circ N p q else ∅
  have hoth_cl : IsClosed others := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => by
      split_ifs <;> [exact isClosed_sphere; exact isClosed_empty]
  have hA1_open : ∃ U : Set ℂ, IsOpen U ∧ (curves N \ verts N) ∩ U = A₁ := by
    refine ⟨(Metric.closedBall c₂ r₂)ᶜ ∩ othersᶜ,
      isClosed_closedBall.isOpen_compl.inter hoth_cl.isOpen_compl, ?_⟩
    ext z; constructor
    · rintro ⟨⟨hzc, _⟩, hzc2, hzoth⟩
      rcases mem_curves_iff.mp hzc with ⟨p, q, hpq, hzpq⟩
      have hne2 : circ N p q ≠ C₂ := fun e => by
        rw [e] at hzpq; exact hzc2 (Metric.sphere_subset_closedBall hzpq)
      have heq1 : circ N p q = C₁ := by
        by_contra hne1
        exact hzoth (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, by simp [hpq, hne1, hne2, hzpq]⟩⟩)
      exact ⟨heq1 ▸ hzpq, by simpa [Metric.mem_closedBall, dist_eq_norm] using hzc2⟩
    · intro hz
      refine ⟨hA1_nv hz, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2, fun hm => ?_⟩
      simp only [others, Set.mem_iUnion] at hm
      rcases hm with ⟨p, q, hpq⟩
      by_cases hc : p ≠ q ∧ circ N p q ≠ C₁ ∧ circ N p q ≠ C₂
      · rw [if_pos hc] at hpq
        exact other_circles_disjoint p q hc.1 hc.2.1 hc.2.2 (hA1_sub_K hz) hpq
      · rw [if_neg hc] at hpq; exact hpq.elim
  have hA2_open : ∃ U : Set ℂ, IsOpen U ∧ (curves N \ verts N) ∩ U = A₂ := by
    refine ⟨Metric.ball c₁ r₁ ∩ othersᶜ,
      Metric.isOpen_ball.inter hoth_cl.isOpen_compl, ?_⟩
    ext z; constructor
    · rintro ⟨⟨hzc, _⟩, hzc1, hzoth⟩
      rcases mem_curves_iff.mp hzc with ⟨p, q, hpq, hzpq⟩
      have hne1 : circ N p q ≠ C₁ := fun e => by
        rw [e] at hzpq; exact (Metric.mem_ball.mp hzc1).ne hzpq
      have heq2 : circ N p q = C₂ := by
        by_contra hne2
        exact hzoth (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, by simp [hpq, hne1, hne2, hzpq]⟩⟩)
      exact ⟨heq2 ▸ hzpq, by simpa [Metric.mem_ball, dist_eq_norm] using hzc1⟩
    · intro hz
      refine ⟨hA2_nv hz, by simpa [Metric.mem_ball, dist_eq_norm] using hz.2, fun hm => ?_⟩
      simp only [others, Set.mem_iUnion] at hm
      rcases hm with ⟨p, q, hpq⟩
      by_cases hc : p ≠ q ∧ circ N p q ≠ C₁ ∧ circ N p q ≠ C₂
      · rw [if_pos hc] at hpq
        exact other_circles_disjoint p q hc.1 hc.2.1 hc.2.2 (hA2_sub_K hz) hpq
      · rw [if_neg hc] at hpq; exact hpq.elim
  have hcl_A1 : closure A₁ ⊆ A₁ ∪ {uPos, uNeg} := by
    let g1 : ℝ → ℂ := fun y => Φ (lo y) y
    have hcomp : IsCompact (g1 '' Icc (-η₀) η₀) :=
      isCompact_Icc.image (by unfold g1 Φ lo; fun_prop)
    have h1 : closure A₁ ⊆ g1 '' Icc (-η₀) η₀ :=
      hcomp.isClosed.closure_subset_iff.mpr
        (by rw [A1_eq_image]; exact Set.image_mono Ioo_subset_Icc_self)
    intro z hz
    rcases h1 hz with ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le hy.2 with rfl | hlt2
    · right; left; simp [g1, uPos, (lo_hi_at_end (Or.inl rfl)).1]
    · rcases eq_or_lt_of_le hy.1 with hEq | hlt1
      · right; right; rw [← hEq]; simp [g1, uNeg, (lo_hi_at_end (Or.inr rfl)).1]
      · left; rw [A1_eq_image]; exact ⟨y, ⟨hlt1, hlt2⟩, rfl⟩
  have hcl_A2 : closure A₂ ⊆ A₂ ∪ {uPos, uNeg} := by
    let g2 : ℝ → ℂ := fun y => Φ (hi y) y
    have hcomp : IsCompact (g2 '' Icc (-η₀) η₀) :=
      isCompact_Icc.image (by unfold g2 Φ hi; fun_prop)
    have h1 : closure A₂ ⊆ g2 '' Icc (-η₀) η₀ :=
      hcomp.isClosed.closure_subset_iff.mpr
        (by rw [A2_eq_image]; exact Set.image_mono Ioo_subset_Icc_self)
    intro z hz
    rcases h1 hz with ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le hy.2 with rfl | hlt2
    · right; left; simp [g2, uPos, (lo_hi_at_end (Or.inl rfl)).2]
    · rcases eq_or_lt_of_le hy.1 with hEq | hlt1
      · right; right; rw [← hEq]; simp [g2, uNeg, (lo_hi_at_end (Or.inr rfl)).2]
      · left; rw [A2_eq_image]; exact ⟨y, ⟨hlt1, hlt2⟩, rfl⟩
  have make_edge : ∀ (A : Set ℂ) (z : ℂ), z ∈ A → IsPreconnected A →
      A ⊆ curves N \ verts N →
      (∃ U : Set ℂ, IsOpen U ∧ (curves N \ verts N) ∩ U = A) →
      closure A ⊆ A ∪ {uPos, uNeg} →
      A = connectedComponentIn (curves N \ verts N) z := by
    intro A z hzA hconn hsub ⟨U, hU, hAU⟩ hcl
    refine Set.Subset.antisymm (hconn.subset_connectedComponentIn hzA hsub) fun x hx => ?_
    by_contra hxA
    have hcov : connectedComponentIn (curves N \ verts N) z ⊆ U ∪ (closure A)ᶜ := fun y hy => by
      have hynv := connectedComponentIn_subset _ _ hy
      by_cases hyU : y ∈ U
      · exact Or.inl hyU
      · right; intro hycl
        rcases hcl hycl with hyA | (rfl | rfl)
        · exact hyU (by rw [← hAU] at hyA; exact hyA.2)
        · exact hynv.2 u_pm_mem_verts.1
        · exact hynv.2 u_pm_mem_verts.2
    have hzU : z ∈ U := by rw [← hAU] at hzA; exact hzA.2
    have hxnotU : x ∉ U :=
      fun hxU => hxA (by rw [← hAU]; exact ⟨connectedComponentIn_subset _ _ hx, hxU⟩)
    rcases isPreconnected_connectedComponentIn U (closure A)ᶜ hU isClosed_closure.isOpen_compl
      hcov ⟨z, mem_connectedComponentIn (hsub hzA), hzU⟩
      ⟨x, hx, (hcov hx).resolve_left hxnotU⟩ with ⟨y, hy, hyU, hyncl⟩
    exact hyncl (subset_closure (by rw [← hAU]; exact ⟨connectedComponentIn_subset _ _ hy, hyU⟩))
  let m₁ : ℂ := Φ (lo 0) 0
  let m₂ : ℂ := Φ (hi 0) 0
  have hm₁ : m₁ ∈ A₁ := by rw [A1_eq_image]; exact ⟨0, ⟨by linarith, hη⟩, rfl⟩
  have hm₂ : m₂ ∈ A₂ := by rw [A2_eq_image]; exact ⟨0, ⟨by linarith, hη⟩, rfl⟩
  have hA1_cc := make_edge A₁ m₁ hm₁
    (by rw [A1_eq_image]; exact isPreconnected_Ioo.image _ (by unfold Φ lo; fun_prop))
    hA1_nv hA1_open hcl_A1
  have hA2_cc := make_edge A₂ m₂ hm₂
    (by rw [A2_eq_image]; exact isPreconnected_Ioo.image _ (by unfold Φ hi; fun_prop))
    hA2_nv hA2_open hcl_A2
  have hA1_e : A₁ ∈ edges N := ⟨m₁, hA1_nv hm₁, hA1_cc⟩
  have hA2_e : A₂ ∈ edges N := ⟨m₂, hA2_nv hm₂, hA2_cc⟩
  have hA12 : A₁ ≠ A₂ := fun heq => by
    have : m₂ ∈ A₁ := heq ▸ hm₂
    have h1 : ‖m₂ - c₁‖ = r₁ := by simpa [C₁, circ, c₁, r₁, dist_eq_norm] using this.1
    exact hm₂.2.ne h1
  refine ⟨hA1_e, hA2_e, hA12, ?_⟩
  ext e; constructor
  · rintro ⟨⟨w, hwnv, rfl⟩, hsub⟩
    have hwfr : w ∈ frontier F₀ := hsub (mem_connectedComponentIn hwnv)
    rw [frontier_F0_eq] at hwfr
    rcases hwfr with (hw1 | hw2) | (rfl | rfl)
    · left; exact (connectedComponentIn_eq (hA1_cc ▸ hw1)).symm.trans hA1_cc.symm
    · right; rw [Set.mem_singleton_iff]; exact (connectedComponentIn_eq (hA2_cc ▸ hw2)).symm.trans hA2_cc.symm
    · exact absurd u_pm_mem_verts.1 hwnv.2
    · exact absurd u_pm_mem_verts.2 hwnv.2
  · rintro (rfl | rfl)
    · exact ⟨hA1_e, fun _ hz => by rw [frontier_F0_eq]; exact Or.inl (Or.inl hz)⟩
    · exact ⟨hA2_e, fun _ hz => by rw [frontier_F0_eq]; exact Or.inl (Or.inr hz)⟩

theorem T_235_2_ne_zero : T 235 2 ≠ 0 := by
  obtain ⟨_, _, hA12, hset⟩ := A1_A2_edges
  have hcard : Set.ncard {e ∈ edges N | e ⊆ frontier F₀} = 2 := by
    rw [hset, Set.ncard_pair hA12]
  have hmem : F₀ ∈ {F ∈ faces N | Set.ncard {e ∈ edges N | e ⊆ frontier F} = 2} :=
    ⟨F0_mem_faces, hcard⟩
  have hfin : {F ∈ faces N | Set.ncard {e ∈ edges N | e ⊆ frontier F} = 2}.Finite :=
    faces_finite.subset fun _ h => h.1
  exact ((Set.ncard_pos hfin).mpr ⟨F₀, hmem⟩).ne'

end A359009Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359009.main) := by
  intro ⟨_, _, _, h4⟩
  exact A359009Disproof.T_235_2_ne_zero (h4 235 (by decide) ⟨117, by decide⟩)
