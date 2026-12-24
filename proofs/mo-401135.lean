import OMAStatements.S_mo_401135
import Mathlib

-- Credit: @pankajarm

/-!
# Henriques' group of germs of conformal embeddings is trivial (for `0 < ε < 1/4`)

* Monodromy: conjugating a map with a logarithmic branch point by translations along a loop around the
  branch point shows that all scalings near `1`, hence all small translations, are trivial.
* Maps near the identity are conjugate to scalings (Koenigs linearisation), hence trivial.
* Maps extending to a larger disc are joined to a linear map by the path `f (t z) / t`.
* A general map `f` fixing `0` is written as `F = f ∘ h`, where `h` solves `h z = z * S (h z)` with
  `S ^ 2 = (R₁ / R₂) * z / f z`; both `F` and `h` have image in the middle disc and are then trivial.
* A Moebius automorphism of the middle disc reduces to maps fixing `0`.
-/

open Metric Set Filter Topology ComplexConjugate

namespace HenPf

def Good (ε : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 (1 + 2 * ε)) ∧ InjOn f (ball 0 (1 + 2 * ε)) ∧
    MapsTo f (ball 0 (1 + 2 * ε)) (ball 0 (1 + 3 * ε)) ∧
    ball 0 (1 + ε) ⊆ f '' ball 0 (1 + 2 * ε)

def Rule {G : Type*} [Group G] (ε : ℝ) (c : (ℂ → ℂ) → G) : Prop :=
  ∀ F g h : ℂ → ℂ, Good ε F → Good ε g → Good ε h →
    MapsTo h (ball 0 (1 + ε)) (ball 0 (1 + 2 * ε)) →
    EqOn F (g ∘ h) (ball 0 (1 + ε)) → c F = c g * c h

lemma lip_of_bdd {g : ℂ → ℂ} {R ρ κ : ℝ} (hρ : ρ < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ κ) {z w : ℂ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖g z - g w‖ ≤ 2 * κ / (R - ρ) * ‖z - w‖ := by
  have hpos : 0 < R - ρ := by linarith
  refine (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun x hx => ?_) (fun x hx => ?_) (by simpa using hw) (by simpa using hz)
  · have hx' : x ∈ ball (0 : ℂ) R := by
      simp only [mem_closedBall_zero_iff, mem_ball_zero_iff] at *; linarith
    exact (hg x hx').differentiableAt (isOpen_ball.mem_nhds hx')
  · have hsub : ball x (R - ρ) ⊆ ball (0 : ℂ) R := by
      apply ball_subset_ball'
      simp only [mem_closedBall_zero_iff] at hx
      rw [dist_zero_right]; linarith
    apply Complex.norm_deriv_le_div_of_mapsTo_ball (hg.mono hsub) _ hpos
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hb y (hsub hy)
    have h2 := hb x (hsub (mem_ball_self hpos))
    calc ‖g y - g x‖ ≤ ‖g y‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ 2 * κ := by linarith

lemma inj_near {h : ℂ → ℂ} {R ρ κ : ℝ} (hκ : 2 * κ < R - ρ) (hρ : ρ < R)
    (hh : DifferentiableOn ℂ h (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖h z - z‖ ≤ κ) : InjOn h (closedBall 0 ρ) := by
  intro z hz w hw hzw
  simp only [mem_closedBall_zero_iff] at hz hw
  have hd : DifferentiableOn ℂ (fun z => h z - z) (ball 0 R) := hh.sub differentiableOn_id
  have := lip_of_bdd hρ hd hb hz hw
  have h0 : 0 < R - ρ := by linarith
  have e : (h z - z) - (h w - w) = -(z - w) := by rw [hzw]; ring
  beta_reduce at this
  rw [e, norm_neg] at this
  by_contra hne
  have hp : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : 2 * κ / (R - ρ) < 1 := by rw [div_lt_one h0]; exact hκ
  nlinarith

lemma cover_near {h : ℂ → ℂ} {R ρ κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : 2 * κ < R - (ρ + κ))
    (hh : DifferentiableOn ℂ h (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, ‖h z - z‖ ≤ κ) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ∃ z, ‖z‖ ≤ ρ + κ ∧ h z = w := by
  have h0 : 0 < R - (ρ + κ) := by linarith
  have hρ : ρ + κ < R := by linarith
  have hsub : ∀ z ∈ closedBall (0 : ℂ) (ρ + κ), z ∈ ball (0 : ℂ) R := fun z hz => by
    simp only [mem_closedBall_zero_iff, mem_ball_zero_iff] at *; linarith
  let φ : ℂ → ℂ := fun z => w - (h z - z)
  have hm : MapsTo φ (closedBall 0 (ρ + κ)) (closedBall 0 (ρ + κ)) := by
    intro z hz
    have := hb z (hsub z hz)
    rw [mem_closedBall_zero_iff]
    calc ‖w - (h z - z)‖ ≤ ‖w‖ + ‖h z - z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hK : 2 * κ / (R - (ρ + κ)) < 1 := by rw [div_lt_one h0]; exact hκ
  have hK0 : 0 ≤ 2 * κ / (R - (ρ + κ)) := by positivity
  have hc : ContractingWith ⟨2 * κ / (R - (ρ + κ)), hK0⟩ (hm.restrict φ _ _) := by
    refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have ha := a.2
    have hb' := b.2
    simp only [mem_closedBall_zero_iff] at ha hb'
    have hd : DifferentiableOn ℂ (fun z => h z - z) (ball 0 R) := hh.sub differentiableOn_id
    have := lip_of_bdd hρ hd hb ha hb'
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖(w - (h a - a)) - (w - (h b - b))‖ ≤ 2 * κ / (R - (ρ + κ)) * _
    have e : (w - (h a - a)) - (w - (h b - b)) = -((h a - a) - (h b - b)) := by ring
    rw [e, norm_neg]; exact this
  obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (x := 0) (by simp only [mem_closedBall, dist_self]; linarith [norm_nonneg w]) (edist_ne_top _ _)
  refine ⟨y, by simpa using hy, ?_⟩
  have : w - (h y - y) = y := hfix
  linear_combination -this

lemma good_near {ε : ℝ} (hε : 0 < ε) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 (1 + 2 * ε))) (hi : InjOn h (ball 0 (1 + 2 * ε)))
    (hb : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), ‖h z - z‖ ≤ ε / 5) : Good ε h := by
  refine ⟨hd, hi, fun z hz => ?_, fun w hw => ?_⟩
  · have := hb z hz
    rw [mem_ball_zero_iff] at *
    calc ‖h z‖ = ‖(h z - z) + z‖ := by ring_nf
      _ ≤ ‖h z - z‖ + ‖z‖ := norm_add_le _ _
      _ < _ := by linarith
  · rw [mem_ball_zero_iff] at hw
    obtain ⟨z, hz, h1⟩ := cover_near (R := 1 + 2 * ε) (ρ := 1 + ε) (κ := ε / 5) (by positivity)
      (by linarith) hd hb hw.le
    exact ⟨z, by rw [mem_ball_zero_iff]; linarith, h1⟩

lemma good_near' {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 (7 / 4)))
    (hb : ∀ z ∈ ball (0 : ℂ) (7 / 4), ‖h z - z‖ ≤ ε / 5) : Good ε h := by
  have hs : ball (0 : ℂ) (1 + 2 * ε) ⊆ ball 0 (7 / 4) := ball_subset_ball (by linarith)
  refine good_near hε (hd.mono hs) ?_ fun z hz => hb z (hs hz)
  exact (inj_near (ρ := 1 + 2 * ε) (by linarith) (by linarith) hd hb).mono ball_subset_closedBall

lemma maps_near {ε : ℝ} (hε : 0 < ε) {h : ℂ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), ‖h z - z‖ ≤ ε / 5) :
    MapsTo h (ball 0 (1 + ε)) (ball 0 (1 + 2 * ε)) := by
  intro z hz
  have := hb z (ball_subset_ball (by linarith) hz)
  rw [mem_ball_zero_iff] at *
  calc ‖h z‖ = ‖(h z - z) + z‖ := by ring_nf
      _ ≤ ‖h z - z‖ + ‖z‖ := norm_add_le _ _
      _ < _ := by linarith

section alg
variable {G : Type*} [Group G] {ε : ℝ} {c : (ℂ → ℂ) → G}

lemma good_id (hε : 0 < ε) : Good ε (fun z => z) :=
  good_near hε differentiableOn_id (fun _ _ _ _ h => h) (fun z _ => by simp; positivity)

lemma cl_id (hε : 0 < ε) (hc : Rule ε c) : c (fun z => z) = 1 := by
  have h := hc _ _ _ (good_id hε) (good_id hε) (good_id hε)
    (fun z hz => ball_subset_ball (by linarith) hz) (fun z _ => rfl)
  exact left_eq_mul.1 h

lemma cl_congr (hε : 0 < ε) (hc : Rule ε c) {F g : ℂ → ℂ} (hF : Good ε F) (hg : Good ε g)
    (h : EqOn F g (ball 0 (1 + ε))) : c F = c g := by
  have h := hc F g _ hF hg (good_id hε) (fun z hz => ball_subset_ball (by linarith) hz) h
  rw [h, cl_id hε hc, mul_one]

/-- transport of `Good` along equality on the disc -/
lemma good_congr {F g : ℂ → ℂ} (hg : Good ε g) (h : EqOn F g (ball 0 (1 + 2 * ε))) :
    Good ε F :=
  ⟨hg.1.congr h, hg.2.1.congr h.symm, fun z hz => by rw [h hz]; exact hg.2.2.1 hz,
    by rw [h.image_eq]; exact hg.2.2.2⟩

lemma good_trans (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {b : ℂ} (hb : ‖b‖ ≤ ε / 5) :
    Good ε (fun z => z + b) :=
  good_near' hε hε' (by fun_prop) (fun z _ => by simpa using hb)

lemma maps_trans (hε : 0 < ε) {b : ℂ} (hb : ‖b‖ ≤ ε / 5) :
    MapsTo (fun z => z + b) (ball (0 : ℂ) (1 + ε)) (ball 0 (1 + 2 * ε)) :=
  maps_near hε (fun z _ => by simpa using hb)

lemma scale_near {κ z : ℂ} (hκ : ‖κ - 1‖ ≤ ε / 10) (hz : ‖z‖ ≤ 2) : ‖κ * z - z‖ ≤ ε / 5 := by
  rw [show κ * z - z = (κ - 1) * z by ring, norm_mul]
  nlinarith [norm_nonneg (κ - 1), norm_nonneg z]

lemma good_scale_near (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {κ : ℂ} (hκ : ‖κ - 1‖ ≤ ε / 10) :
    Good ε (fun z => κ * z) :=
  good_near' hε hε' (by fun_prop) (fun z hz => scale_near hκ (by
    rw [mem_ball_zero_iff] at hz; linarith))

lemma maps_scale_near (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {κ : ℂ} (hκ : ‖κ - 1‖ ≤ ε / 10) :
    MapsTo (fun z => κ * z) (ball (0 : ℂ) (1 + ε)) (ball 0 (1 + 2 * ε)) :=
  maps_near hε (fun z hz => scale_near hκ (by rw [mem_ball_zero_iff] at hz; linarith))

lemma good_scale (hε : 0 < ε) {a : ℂ} (h1 : 1 + ε ≤ ‖a‖ * (1 + 2 * ε))
    (h2 : ‖a‖ * (1 + 2 * ε) ≤ 1 + 3 * ε) : Good ε (fun z => a * z) := by
  have ha : a ≠ 0 := by rintro rfl; simp at h1; linarith
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨by fun_prop, fun x _ y _ h => mul_left_cancel₀ ha h, fun z hz => ?_, fun w hw => ?_⟩
  · rw [mem_ball_zero_iff] at *; rw [norm_mul]; nlinarith
  · rw [mem_ball_zero_iff] at hw
    refine ⟨a⁻¹ * w, ?_, by field_simp⟩
    rw [mem_ball_zero_iff, norm_mul, norm_inv, inv_mul_lt_iff₀ hap]; linarith

/-- a function locally constant on `[a,b]` takes the same value at the ends -/
lemma const_of_loc {α : Type*} {Θ : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ s > 0, ∀ t' ∈ Icc a b, |t' - t| < s → Θ t' = Θ t) : Θ a = Θ b := by
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  refine isPreconnected_Icc.constant (f := Θ) ?_ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  intro t ht
  obtain ⟨s, hs, h'⟩ := h t ht
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => Θ t) continuousWithinAt_const ?_ rfl
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨s, hs, fun y hy hy' => h' y hy' (by rwa [Real.dist_eq] at hy)⟩

end alg
end HenPf

namespace HenPf
section mono
variable {G : Type*} [Group G] {ε : ℝ} {c : (ℂ → ℂ) → G}

lemma trans_add (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {a b : ℂ} (ha : ‖a‖ ≤ ε / 5)
    (hb : ‖b‖ ≤ ε / 5) (hab : ‖a + b‖ ≤ ε / 5) :
    c (fun z => z + (a + b)) = c (fun z => z + a) * c (fun z => z + b) :=
  hc _ _ _ (good_trans hε hε' hab) (good_trans hε hε' ha) (good_trans hε hε' hb)
    (maps_trans hε hb) (fun z _ => by simp only [Function.comp]; ring)

lemma trans_comm (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {a b : ℂ} (ha : ‖a‖ ≤ ε / 5)
    (hb : ‖b‖ ≤ ε / 5) (hab : ‖a + b‖ ≤ ε / 5) :
    Commute (c (fun z => z + a)) (c (fun z => z + b)) := by
  have h1 := trans_add hε hε' hc ha hb hab
  have h2 := trans_add hε hε' hc hb ha (by rwa [add_comm])
  rw [add_comm b a] at h2
  exact h1.symm.trans h2

lemma trans_pow (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {a : ℂ} (M : ℕ) :
    ∀ k : ℕ, k ≤ M → ‖(M : ℂ) * a‖ ≤ ε / 5 → c (fun z => z + (k : ℂ) * a) = c (fun z => z + a) ^ k := by
  intro k
  induction k with
  | zero => intro _ _; simpa using cl_id hε hc
  | succ k ih =>
    intro hk hM
    have key : ∀ j : ℕ, j ≤ M → ‖(j : ℂ) * a‖ ≤ ε / 5 := fun j hj => by
      refine le_trans ?_ hM
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have : (j : ℝ) ≤ M := by exact_mod_cast hj
      gcongr
    have h1 := key 1 (by omega)
    have h2 := key (k + 1) hk
    push_cast at h1 h2 ⊢
    rw [one_mul] at h1
    rw [pow_succ, ← ih (by omega) hM, add_mul, one_mul]
    rw [add_mul, one_mul] at h2
    exact trans_add hε hε' hc (key k (by omega)) h1 h2

/-- the family used in the monodromy trick -/
noncomputable def psi (δ L z : ℂ) : ℂ :=
  (z + Complex.exp L - 4) * Complex.exp (δ * (L + Complex.log (1 + z * Complex.exp (-L)))) -
    (Complex.exp L - 4)

lemma psi_aux {L z : ℂ} (hL : ‖Complex.exp L‖ = 4) (hz : ‖z‖ ≤ 2) :
    ‖z * Complex.exp (-L)‖ ≤ 1 / 2 := by
  rw [Complex.exp_neg, norm_mul, norm_inv, hL]; linarith

lemma psi_log {L z : ℂ} (hL : ‖Complex.exp L‖ = 4) (hz : ‖z‖ ≤ 2) :
    ‖Complex.log (1 + z * Complex.exp (-L))‖ ≤ 1 := by
  have h := psi_aux hL hz
  have := Complex.norm_log_one_add_half_le_self h
  linarith

lemma psi_slit {L z : ℂ} (hL : ‖Complex.exp L‖ = 4) (hz : ‖z‖ ≤ 2) :
    1 + z * Complex.exp (-L) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt (psi_aux hL hz) (by norm_num))

lemma psi_near {δ L z : ℂ} (hL : ‖Complex.exp L‖ = 4) (hL' : ‖L‖ ≤ 10) (hδ : ‖δ‖ ≤ 1 / 11)
    (hz : ‖z‖ ≤ 2) : ‖psi δ L z - z‖ ≤ 220 * ‖δ‖ := by
  have h1 : ‖δ * (L + Complex.log (1 + z * Complex.exp (-L)))‖ ≤ 11 * ‖δ‖ := by
    rw [norm_mul]
    have := (norm_add_le L (Complex.log (1 + z * Complex.exp (-L)))).trans
      (add_le_add hL' (psi_log hL hz))
    nlinarith [norm_nonneg δ]
  have h2 := Complex.norm_exp_sub_one_le (h1.trans (by linarith))
  have h3 : ‖z + Complex.exp L - 4‖ ≤ 10 := by
    calc _ ≤ ‖z + Complex.exp L‖ + ‖(4 : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖Complex.exp L‖ + ‖(4 : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by rw [hL]; norm_num; linarith
  have e : psi δ L z - z = (z + Complex.exp L - 4) *
      (Complex.exp (δ * (L + Complex.log (1 + z * Complex.exp (-L)))) - 1) := by
    unfold psi; ring
  rw [e, norm_mul]
  calc _ ≤ 10 * (2 * (11 * ‖δ‖)) := by gcongr; linarith
    _ = _ := by ring

lemma psi_diff {δ L : ℂ} (hL : ‖Complex.exp L‖ = 4) :
    DifferentiableOn ℂ (psi δ L) (ball 0 2) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have := psi_slit hL hz.le
  apply DifferentiableAt.differentiableWithinAt
  unfold psi
  fun_prop (disch := assumption)

lemma exp_inj_near {A B : ℂ} (h : Complex.exp A = Complex.exp B) (hAB : ‖A - B‖ < 6) : A = B := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : A - B = n * (2 * Real.pi * Complex.I) := by rw [hn]; ring
  rw [e] at hAB
  have h2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at hAB
  have h3 : |(n : ℝ)| < 1 := by
    by_contra hh; push Not at hh; nlinarith [Real.pi_gt_three]
  have : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [hn, this]; simp

lemma psi_shift {δ L L' z : ℂ} (hL : ‖Complex.exp L‖ = 4) (hL' : ‖Complex.exp L'‖ = 4)
    (hLL : ‖L' - L‖ < 1) (hz : ‖z‖ ≤ 2) (hz' : ‖z + (Complex.exp L' - Complex.exp L)‖ ≤ 2) :
    psi δ L' z + (Complex.exp L' - Complex.exp L) = psi δ L (z + (Complex.exp L' - Complex.exp L)) := by
  have key : L' + Complex.log (1 + z * Complex.exp (-L')) =
      L + Complex.log (1 + (z + (Complex.exp L' - Complex.exp L)) * Complex.exp (-L)) := by
    apply exp_inj_near
    · rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (psi_slit hL' hz)),
        Complex.exp_log (Complex.slitPlane_ne_zero (psi_slit hL hz')), Complex.exp_neg, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]
      ring
    · have a := psi_log hL' hz
      have b := psi_log hL hz'
      rw [show ∀ u v w x : ℂ, u + v - (w + x) = (u - w) + (v - x) from fun _ _ _ _ => by ring]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ ‖L' - L‖ + (_ + _) := by gcongr; exact norm_sub_le _ _
        _ < 6 := by linarith
  unfold psi
  rw [key]; ring

lemma scale_one_of_exp (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {δ : ℂ}
    (hδ : ‖δ‖ ≤ ε / 20000) :
    c (fun z => Complex.exp (2 * Real.pi * Complex.I * δ) * z) = 1 := by
  -- the path
  let L : ℝ → ℂ := fun θ => (Real.log 4 : ℝ) + θ * Complex.I
  have hexp : ∀ θ, ‖Complex.exp (L θ)‖ = 4 := fun θ => by
    have : (L θ).re = Real.log 4 := by
      simp only [L, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        mul_zero, add_zero]
    rw [Complex.norm_exp, this, Real.exp_log (by norm_num)]
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hlog4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLn : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖L θ‖ ≤ 10 := fun θ hθ => by
    calc ‖L θ‖ ≤ ‖((Real.log 4 : ℝ) : ℂ)‖ + ‖(θ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = Real.log 4 + θ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hlog4', Real.norm_of_nonneg hθ.1]
      _ ≤ 10 := by linarith [hθ.2, Real.pi_lt_d2]
  have hδ' : ‖δ‖ ≤ 1 / 11 := by linarith
  have hψn : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z : ℂ, ‖z‖ ≤ 2 → ‖psi δ (L θ) z - z‖ ≤ ε / 50 :=
    fun θ hθ z hz => (psi_near (hexp θ) (hLn θ hθ) hδ' hz).trans (by linarith)
  have hψg : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Good ε (psi δ (L θ)) := fun θ hθ =>
    good_near' hε hε' ((psi_diff (hexp θ)).mono (ball_subset_ball (by norm_num))) fun z hz =>
      (hψn θ hθ z (by rw [mem_ball_zero_iff] at hz; linarith)).trans (by linarith)
  have hψm : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      MapsTo (psi δ (L θ)) (ball 0 (1 + ε)) (ball 0 (1 + 2 * ε)) := fun θ hθ =>
    maps_near hε fun z hz =>
      (hψn θ hθ z (by rw [mem_ball_zero_iff] at hz; linarith)).trans (by linarith)
  -- one step
  have step : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ θ' ∈ Icc (0 : ℝ) (2 * Real.pi),
      |θ' - θ| < 1 → ‖Complex.exp (L θ') - Complex.exp (L θ)‖ ≤ ε / 50 →
      c (fun z => z + (Complex.exp (L θ') - Complex.exp (L θ))) * c (psi δ (L θ')) =
        c (psi δ (L θ)) * c (fun z => z + (Complex.exp (L θ') - Complex.exp (L θ))) := by
    intro θ hθ θ' hθ' h1 h2
    set d := Complex.exp (L θ') - Complex.exp (L θ) with hd
    have hLL : ‖L θ' - L θ‖ < 1 := by
      have : L θ' - L θ = ((θ' - θ : ℝ) : ℂ) * Complex.I := by simp only [L]; push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact h1
    have hF : Good ε (fun z => psi δ (L θ') z + d) := by
      refine good_near' hε hε' (((psi_diff (hexp θ')).mono
        (ball_subset_ball (by norm_num))).add_const _) fun z hz => ?_
      have := hψn θ' hθ' z (by rw [mem_ball_zero_iff] at hz; linarith)
      calc ‖psi δ (L θ') z + d - z‖ = ‖(psi δ (L θ') z - z) + d‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ ε / 5 := by linarith
    have hTg : Good ε (fun z => z + d) := good_trans hε hε' (by linarith)
    have hTm := maps_trans hε (b := d) (by linarith)
    rw [← hc _ _ _ hF hTg (hψg θ' hθ') (hψm θ' hθ') fun z _ => rfl]
    refine hc _ _ _ hF (hψg θ hθ) hTg hTm fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    refine psi_shift (hexp θ) (hexp θ') hLL (by linarith) ?_
    exact (norm_add_le _ _).trans (by linarith)
  -- the homomorphism
  obtain ⟨M, hM⟩ := exists_nat_gt (100 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMC : (M : ℂ) ≠ 0 := by
    have : (M : ℝ) ≠ 0 := hM0.ne'
    exact_mod_cast this
  have hdiv : ∀ a : ℂ, ‖a‖ ≤ 20 → ‖a / M‖ ≤ ε / 5 := fun a ha => by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hM0]
    rw [div_lt_iff₀ hε] at hM
    nlinarith
  let τ : ℂ → G := fun a => c (fun z => z + a / M) ^ M
  have hτ1 : ∀ a b : ℂ, ‖a‖ ≤ 20 → ‖b‖ ≤ 20 → ‖a + b‖ ≤ 20 → τ (a + b) = τ a * τ b := by
    intro a b ha hb hab
    have h3 := hdiv _ hab
    rw [add_div] at h3
    simp only [τ]
    rw [add_div, trans_add hε hε' hc (hdiv a ha) (hdiv b hb) h3,
      (trans_comm hε hε' hc (hdiv a ha) (hdiv b hb) h3).mul_pow]
  have hτ2 : ∀ a : ℂ, ‖a‖ ≤ ε / 5 → τ a = c (fun z => z + a) := by
    intro a ha
    have := trans_pow hε hε' hc (a := a / M) M M le_rfl (by rwa [mul_div_cancel₀ _ hMC])
    rw [mul_div_cancel₀ _ hMC] at this
    exact this.symm
  let Θ : ℝ → G := fun θ => τ (Complex.exp (L θ) - 4) * c (psi δ (L θ)) *
    (τ (Complex.exp (L θ) - 4))⁻¹
  have hcont : Continuous fun θ => Complex.exp (L θ) := by fun_prop
  have hΘ : Θ 0 = Θ (2 * Real.pi) := by
    refine const_of_loc (by positivity) fun θ hθ => ?_
    obtain ⟨s, hs, h⟩ := Metric.continuous_iff.1 hcont θ (ε / 50) (by positivity)
    refine ⟨min s 1, lt_min hs one_pos, fun θ' hθ' hd => ?_⟩
    have h2 := (h θ' (by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _))).le
    rw [dist_eq_norm] at h2
    have st := step θ hθ θ' hθ' (hd.trans_le (min_le_right _ _)) h2
    have hw : ∀ θ, ‖Complex.exp (L θ) - 4‖ ≤ 20 := fun θ => by
      refine (norm_sub_le _ _).trans ?_
      rw [hexp]; norm_num
    have e : Complex.exp (L θ') - 4 =
        (Complex.exp (L θ) - 4) + (Complex.exp (L θ') - Complex.exp (L θ)) := by ring
    simp only [Θ]
    rw [e, hτ1 _ _ (hw θ) (by linarith) (by rw [← e]; exact hw θ'), 
      hτ2 (Complex.exp (L θ') - Complex.exp (L θ)) (by linarith)]
    rw [mul_assoc (τ _), st]
    group
  have h0 : Complex.exp (L 0) = 4 := by
    simp only [L, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hL2 : L (2 * Real.pi) = L 0 + 2 * Real.pi * Complex.I := by
    simp only [L]; push_cast; ring
  have h1 : Complex.exp (L (2 * Real.pi)) = 4 := by
    rw [hL2, Complex.exp_add, h0, Complex.exp_two_pi_mul_I, mul_one]
  have hτ0 : τ 0 = 1 := by
    rw [hτ2 0 (by simp; positivity)]; simpa using cl_id hε hc
  simp only [Θ, h0, h1, sub_self, hτ0, one_mul, inv_one, mul_one] at hΘ
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have m1 : (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  have hz : ‖2 * (Real.pi : ℂ) * Complex.I * δ‖ ≤ 7 * ‖δ‖ := by
    rw [norm_mul]
    gcongr
    simp [abs_of_pos Real.pi_pos]
    linarith [Real.pi_lt_d2]
  have hκ : ‖Complex.exp (2 * Real.pi * Complex.I * δ) - 1‖ ≤ ε / 10 :=
    (Complex.norm_exp_sub_one_le (hz.trans (by linarith))).trans (by linarith)
  have hfin := hc (psi δ (L (2 * Real.pi)))
    (fun z => Complex.exp (2 * Real.pi * Complex.I * δ) * z) (psi δ (L 0)) (hψg _ m1)
    (good_scale_near hε hε' hκ) (hψg _ m0) (hψm _ m0) fun z _ => by
      have e1 : Complex.exp (-L (2 * Real.pi)) = Complex.exp (-L 0) := by
        rw [Complex.exp_neg, Complex.exp_neg, h0, h1]
      simp only [Function.comp, psi]
      rw [e1, h0, h1, hL2, show δ * (L 0 + 2 * Real.pi * Complex.I + Complex.log (1 + z * Complex.exp (-L 0))) =
        2 * Real.pi * Complex.I * δ + δ * (L 0 + Complex.log (1 + z * Complex.exp (-L 0))) by ring,
        Complex.exp_add]
      ring
  rw [hΘ] at hfin
  exact right_eq_mul.1 hfin

lemma scale_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) :
    ∃ ρ > 0, ρ ≤ ε / 10 ∧ ∀ κ : ℂ, ‖κ - 1‖ < ρ → c (fun z => κ * z) = 1 := by
  refine ⟨ε / 20000, by positivity, by linarith, fun κ hκ => ?_⟩
  have h1 := Complex.norm_log_one_add_half_le_self (z := κ - 1) (by linarith)
  rw [add_sub_cancel] at h1
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    simp at hκ; linarith
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have := scale_one_of_exp hε hε' hc (δ := Complex.log κ / (2 * Real.pi * Complex.I)) (by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hpi)]
    have : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    rw [this]
    nlinarith [Real.pi_gt_three])
  rwa [mul_div_cancel₀ _ hpi, Complex.exp_log hκ0] at this

lemma trans_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) :
    ∃ ρ > 0, ρ ≤ ε / 10 ∧ ∀ b : ℂ, ‖b‖ < ρ → c (fun z => z + b) = 1 := by
  obtain ⟨ρ, hρ, hρ', h⟩ := scale_one hε hε' hc
  refine ⟨ρ / 4 * (ε / 100), by positivity, by nlinarith, fun b hb => ?_⟩
  set a : ℂ := ((ε / 100 : ℝ) : ℂ) with ha
  have han : ‖a‖ = ε / 100 := by rw [ha, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha0 : a ≠ 0 := by rw [← norm_pos_iff, han]; positivity
  have hb' : ‖b‖ ≤ ε / 100 := by nlinarith
  have hκ4 : ‖b / a‖ < ρ / 4 := by
    rw [norm_div, han, div_lt_iff₀ (by positivity)]; exact hb
  have hκ : ‖(1 + b / a) - 1‖ < ρ := by
    rw [add_sub_cancel_left]; linarith
  have hs := h _ hκ
  have hκ' : ‖(1 + b / a) - 1‖ ≤ ε / 10 := by linarith
  have hab : ‖b + a‖ ≤ ε / 5 := (norm_add_le _ _).trans (by linarith)
  have hF : Good ε (fun z => (1 + b / a) * z + (b + a)) := by
    refine good_near' hε hε' (by fun_prop) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    have h1 : ‖b / a‖ ≤ ε / 100 * 4 := by linarith
    calc ‖(1 + b / a) * z + (b + a) - z‖ = ‖b / a * z + (b + a)‖ := by ring_nf
      _ ≤ ‖b / a‖ * ‖z‖ + (‖b‖ + ‖a‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr; exact norm_add_le _ _
      _ ≤ ε / 100 * 4 * 2 + (ε / 100 + ε / 100) := by rw [han]; gcongr; linarith
      _ ≤ _ := by linarith
  have ha5 : ‖a‖ ≤ ε / 5 := by linarith
  have e1 := hc _ _ _ hF (good_scale_near hε hε' hκ') (good_trans hε hε' ha5) (maps_trans hε ha5)
    (fun z _ => by simp only [Function.comp]; field_simp; ring)
  have e2 := hc _ _ _ hF (good_trans hε hε' hab) (good_scale_near hε hε' hκ')
    (maps_scale_near hε hε' hκ') (fun z _ => rfl)
  rw [e1, hs, one_mul, mul_one, trans_add hε hε' hc (by linarith) ha5 hab] at e2
  exact right_eq_mul.1 e2

end mono
end HenPf

namespace HenPf

/-- Koenigs linearisation, quantitative -/
lemma koenigs {R q r A : ℝ} {F : ℂ → ℂ} {l : ℂ} (hR : 0 < R) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA : 0 ≤ A) (hl : l ≠ 0) (hr : q ^ 2 ≤ r * ‖l‖) (hr1 : r < 1)
    (hF : DifferentiableOn ℂ F (ball 0 R))
    (hFq : ∀ z ∈ ball (0 : ℂ) R, ‖F z‖ ≤ q * ‖z‖)
    (hFl : ∀ z ∈ ball (0 : ℂ) R, ‖F z - l * z‖ ≤ A * ‖l‖ * ‖z‖ ^ 2) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, ‖k z - z‖ ≤ A * R ^ 2 / (1 - r)) ∧
      ∀ z ∈ ball (0 : ℂ) R, k (F z) = l * k z := by
  have hlp : 0 < ‖l‖ := norm_pos_iff.2 hl
  have hr0 : 0 ≤ r := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hlp
    nlinarith [sq_nonneg q]
  have hFm : MapsTo F (ball 0 R) (ball 0 R) := fun z hz => by
    have h := hFq z hz
    rw [mem_ball_zero_iff] at *
    nlinarith [norm_nonneg z]
  have hit : ∀ n, MapsTo F^[n] (ball 0 R) (ball 0 R) := fun n => hFm.iterate n
  have hitq : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖F^[n] z‖ ≤ q ^ n * ‖z‖ := by
    intro n z hz
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc _ ≤ q * ‖F^[n] z‖ := hFq _ (hit n hz)
        _ ≤ q * (q ^ n * ‖z‖) := by gcongr
        _ = _ := by ring
  have hitd : ∀ n, DifferentiableOn ℂ F^[n] (ball 0 R) := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hF.comp ih (hit n)
  let k : ℕ → ℂ → ℂ := fun n z => (l ^ n)⁻¹ * F^[n] z
  have hstep : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖k (n + 1) z - k n z‖ ≤ A * R ^ 2 * r ^ n := by
    intro n z hz
    have e : k (n + 1) z - k n z = (l ^ (n + 1))⁻¹ * (F (F^[n] z) - l * F^[n] z) := by
      simp only [k, Function.iterate_succ_apply']
      field_simp
      ring
    rw [e, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity)]
    rw [mem_ball_zero_iff] at hz
    calc _ ≤ A * ‖l‖ * ‖F^[n] z‖ ^ 2 := hFl _ (hit n (by rwa [mem_ball_zero_iff]))
      _ ≤ A * ‖l‖ * (q ^ n * R) ^ 2 := by
        gcongr
        exact (hitq n z (by rwa [mem_ball_zero_iff])).trans (by gcongr)
      _ = A * ‖l‖ * R ^ 2 * (q ^ 2) ^ n := by ring
      _ ≤ A * ‖l‖ * R ^ 2 * (r * ‖l‖) ^ n := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hlim : ∀ z ∈ ball (0 : ℂ) R, ∃ y, Tendsto (fun n => k n z) atTop (𝓝 y) := fun z hz => by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (A * R ^ 2) hr1 fun n => ?_)
    rw [dist_comm, dist_eq_norm]; exact hstep n z hz
  choose! K hK using hlim
  have hKb : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖k n z - K z‖ ≤ A * R ^ 2 * r ^ n / (1 - r) := by
    intro n z hz
    rw [← dist_eq_norm]
    refine dist_le_of_le_geometric_of_tendsto r (A * R ^ 2) hr1 (fun n => ?_) (hK z hz) n
    rw [dist_comm, dist_eq_norm]; exact hstep n z hz
  refine ⟨K, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hu : TendstoUniformlyOn k K atTop (ball 0 R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      have ht : Tendsto (fun n : ℕ => A * R ^ 2 * r ^ n / (1 - r)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (A * R ^ 2)).div_const
          (1 - r)
        simpa using this
      filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn z hz
      rw [dist_comm, dist_eq_norm]; exact (hKb n z hz).trans_lt hn
    exact hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hitd n).const_mul _) isOpen_ball
  · have := hKb 0 z hz
    simp only [k, pow_zero, inv_one, one_mul, Function.iterate_zero, id, mul_one] at this
    rwa [norm_sub_rev]
  · have h1 := hK (F z) (hFm hz)
    have h2 := ((hK z hz).comp (tendsto_add_atTop_nat 1)).const_mul l
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [k, Function.comp, Function.iterate_succ_apply]
    field_simp
    ring

section near
variable {G : Type*} [Group G] {ε : ℝ} {c : (ℂ → ℂ) → G}

set_option maxHeartbeats 1600000 in
/-- maps near the identity fixing `0` are trivial in the group -/
lemma near_one_zero (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) :
    ∃ η > 0, η ≤ ε / 5 ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 (1 + 2 * ε)) →
      InjOn h (ball 0 (1 + 2 * ε)) → (∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), ‖h z - z‖ ≤ η) → h 0 = 0 →
      c h = 1 := by
  obtain ⟨ρ, hρ, hρ', hs⟩ := scale_one hε hε' hc
  set σ := ρ / 10 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 400 := by linarith
  set η := σ ^ 2 / 1000 with hη
  have hη0 : 0 < η := by positivity
  have hησ : η ≤ σ / 1000 := by nlinarith
  refine ⟨η, hη0, by linarith, fun h hd hi hb h0 => ?_⟩
  set R := 1 + 2 * ε with hR
  have hR0 : 0 < R := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hR2 : R ≤ 3 / 2 := by linarith
  have hgood : Good ε h := good_near hε hd hi fun z hz => (hb z hz).trans (by linarith)
  have hmaps := maps_near hε fun z hz => (hb z hz).trans (show η ≤ ε / 5 by linarith)
  set lam : ℂ := ((1 - σ : ℝ) : ℂ) with hlam
  have hlmn : ‖lam‖ = 1 - σ := by
    rw [hlam, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hlm1 : ‖lam - 1‖ = σ := by
    rw [hlam, show ((1 - σ : ℝ) : ℂ) - 1 = ((-σ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      norm_neg, Real.norm_of_nonneg hσ0.le]
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR0
  -- Schwarz for `h z - z`
  have hdu : DifferentiableOn ℂ (fun z => h z - z) (ball 0 R) := hd.sub differentiableOn_id
  have hS1 : ∀ z ∈ ball (0 : ℂ) R, ‖h z - z‖ ≤ η * ‖z‖ := by
    intro z hz
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := η) hdu (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]; simpa [h0] using hb w hw) hz
    rw [dist_eq_norm, dist_eq_norm] at this
    simp only [h0, sub_zero] at this
    refine this.trans ?_
    gcongr
    exact div_le_self hη0.le hR1
  -- second order term
  set g : ℂ → ℂ := dslope (fun z => h z - z) 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0m)).2 hdu
  have hgz : ∀ z, h z - z = z * g z := by
    intro z
    have := sub_smul_dslope (fun z => h z - z) 0 z
    simp only [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hgb : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ η := by
    intro z hz
    have := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := η) hdu (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]; simpa [h0] using hb w hw) hz
    exact this.trans (div_le_self hη0.le hR1)
  have hg2 : ∀ z ∈ ball (0 : ℂ) R, ‖g z - g 0‖ ≤ 2 * η * ‖z‖ := by
    intro z hz
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * η) hgd (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hgb w hw, hgb 0 h0m])) hz
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
    refine this.trans ?_
    gcongr
    exact div_le_self (by positivity) hR1
  set l : ℂ := lam * (1 + g 0) with hl
  have h1g : 1 - η ≤ ‖1 + g 0‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-g 0)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith [hgb 0 h0m]
  have hln : (1 - σ) * (1 - η) ≤ ‖l‖ := by
    rw [hl, norm_mul, hlmn]; gcongr; linarith
  have hlp : 0 < ‖l‖ := lt_of_lt_of_le (by apply mul_pos <;> linarith) hln
  have hl1 : ‖l - 1‖ ≤ 2 * σ := by
    have e : l - 1 = (lam - 1) + lam * g 0 := by rw [hl]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hlm1, hlmn]
    nlinarith [hgb 0 h0m, norm_nonneg (g 0)]
  -- F = lam h
  set F : ℂ → ℂ := fun z => lam * h z with hFdef
  have hFq : ∀ z ∈ ball (0 : ℂ) R, ‖F z‖ ≤ (1 - σ) * (1 + η) * ‖z‖ := by
    intro z hz
    rw [hFdef]; beta_reduce
    rw [norm_mul, hlmn, mul_assoc]
    gcongr
    · linarith
    calc ‖h z‖ = ‖(h z - z) + z‖ := by ring_nf
      _ ≤ η * ‖z‖ + ‖z‖ := (norm_add_le _ _).trans (by gcongr; exact hS1 z hz)
      _ = _ := by ring
  have hFl : ∀ z ∈ ball (0 : ℂ) R, ‖F z - l * z‖ ≤ (3 * η) * ‖l‖ * ‖z‖ ^ 2 := by
    intro z hz
    have e : F z - l * z = lam * z * (g z - g 0) := by
      have := hgz z
      rw [hFdef, hl]; beta_reduce
      linear_combination lam * this
    rw [e, norm_mul, norm_mul, hlmn]
    have h3 : (1 - σ) * 2 ≤ 3 * ‖l‖ := by nlinarith
    calc _ ≤ (1 - σ) * ‖z‖ * (2 * η * ‖z‖) :=
          mul_le_mul_of_nonneg_left (hg2 z hz) (mul_nonneg (by linarith) (norm_nonneg _))
      _ = ((1 - σ) * 2) * (η * ‖z‖ ^ 2) := by ring
      _ ≤ (3 * ‖l‖) * (η * ‖z‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hFd : DifferentiableOn ℂ F (ball 0 R) := hd.const_mul _
  have hq1 : (1 - σ) * (1 + η) ≤ 1 - σ / 2 := by nlinarith
  have hq0 : 0 ≤ (1 - σ) * (1 + η) := by apply mul_nonneg <;> linarith
  obtain ⟨k, hkd, hkn, hkF⟩ := koenigs (r := 1 - σ / 2) (A := 3 * η) hR0 hq0
    (by linarith) (by positivity) (norm_pos_iff.1 hlp) (by
      have a1 : (1 + η) ^ 2 ≤ (1 + 4 * η) * (1 - η) := by nlinarith
      have a2 : (1 - σ) * (1 + 4 * η) ≤ 1 - σ / 2 := by nlinarith
      calc ((1 - σ) * (1 + η)) ^ 2 = (1 - σ) ^ 2 * (1 + η) ^ 2 := by ring
        _ ≤ (1 - σ) ^ 2 * ((1 + 4 * η) * (1 - η)) := by gcongr
        _ = ((1 - σ) * (1 + 4 * η)) * ((1 - σ) * (1 - η)) := by ring
        _ ≤ (1 - σ / 2) * ‖l‖ := by
          refine mul_le_mul a2 hln ?_ (by linarith)
          apply mul_nonneg <;> linarith) (by linarith) hFd hFq hFl
  have hkn' : ∀ z ∈ ball (0 : ℂ) R, ‖k z - z‖ ≤ σ / 20 := by
    intro z hz
    refine (hkn z hz).trans ?_
    rw [div_le_iff₀ (by linarith), hη]
    have hRR : R ^ 2 ≤ 9 / 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left hRR (sq_nonneg σ)
    nlinarith [mul_pos hσ0 hσ0]
  -- F is good and trivial iff h is
  have hFi : InjOn F (ball 0 R) := fun x hx y hy hxy =>
    hi hx hy (mul_left_cancel₀ (norm_pos_iff.1 (by rw [hlmn]; linarith)) hxy)
  have hFn : ∀ z ∈ ball (0 : ℂ) R, ‖F z - z‖ ≤ ε / 5 := by
    intro z hz
    have e : F z - z = lam * (h z - z) + (lam - 1) * z := by rw [hFdef]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hlmn, hlm1]
    rw [mem_ball_zero_iff] at hz
    nlinarith [hb z (by rwa [mem_ball_zero_iff]), norm_nonneg (h z - z)]
  have hFg : Good ε F := good_near hε hFd hFi hFn
  have hlmg : ‖lam - 1‖ ≤ ε / 10 := by rw [hlm1]; linarith
  have e1 : c F = c h := by
    rw [hc F (fun z => lam * z) h hFg (good_scale_near hε hε' hlmg) hgood hmaps fun z _ => rfl,
      hs lam (by rw [hlm1]; linarith), one_mul]
  -- k is good
  have hFsm : ∀ z ∈ ball (0 : ℂ) R, F z ∈ closedBall (0 : ℂ) ((1 - σ / 2) * R) := fun z hz => by
    have := hFq z hz
    rw [mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hz
    calc _ ≤ _ := this
      _ ≤ _ := by gcongr; linarith
  have hki : InjOn k (ball 0 R) := by
    intro x hx y hy hxy
    refine hFi hx hy (inj_near (R := R) (ρ := (1 - σ / 2) * R) (κ := σ / 20) ?_ ?_ hkd hkn'
      (hFsm x hx) (hFsm y hy) ?_)
    · nlinarith
    · nlinarith
    · rw [hkF x hx, hkF y hy, hxy]
  have hkg : Good ε k := good_near hε hkd hki fun z hz => (hkn' z hz).trans (by linarith)
  have hkm := maps_near hε fun z hz => (hkn' z hz).trans (show σ / 20 ≤ ε / 5 by linarith)
  have hlkg : Good ε (fun z => l * k z) := by
    refine good_near hε (hkd.const_mul _) (fun x hx y hy hxy =>
      hki hx hy (mul_left_cancel₀ (norm_pos_iff.1 hlp) hxy)) fun z hz => ?_
    have e : l * k z - z = (l - 1) * (k z - z) + (l - 1) * z + (k z - z) := by ring
    rw [e]
    have hk' := hkn' z hz
    rw [mem_ball_zero_iff] at hz
    calc _ ≤ ‖l - 1‖ * ‖k z - z‖ + ‖l - 1‖ * ‖z‖ + ‖k z - z‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (2 * σ) * 1 + (2 * σ) * 2 + σ / 20 := by gcongr <;> linarith
      _ ≤ _ := by linarith
  have hlg : ‖l - 1‖ ≤ ε / 10 := by linarith
  have e2 := hc _ _ _ hlkg (good_scale_near hε hε' hlg) hkg hkm fun z _ => rfl
  have e3 := hc _ _ _ hlkg hkg hFg (maps_near hε hFn) fun z hz =>
    (hkF z (ball_subset_ball (by linarith) hz)).symm
  rw [e2, hs l (by linarith), one_mul, e1] at e3
  exact left_eq_mul.1 e3

/-- maps near the identity are trivial in the group -/
lemma near_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) :
    ∃ η > 0, η ≤ ε / 5 ∧ ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 (1 + 2 * ε)) →
      InjOn h (ball 0 (1 + 2 * ε)) → (∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), ‖h z - z‖ ≤ η) →
      c h = 1 := by
  obtain ⟨η, hη, hη', H⟩ := near_one_zero hε hε' hc
  obtain ⟨ρ, hρ, hρ', hT⟩ := trans_one hε hε' hc
  refine ⟨min (η / 2) (ρ / 2), by positivity, (min_le_left _ _).trans (by linarith),
    fun h hd hi hb => ?_⟩
  have h1 := min_le_left (η / 2) (ρ / 2)
  have h2 := min_le_right (η / 2) (ρ / 2)
  have h00 := hb 0 (mem_ball_self (by linarith))
  rw [sub_zero] at h00
  have hn : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), ‖h z + -h 0 - z‖ ≤ η := fun z hz => by
    have := hb z hz
    calc _ = ‖(h z - z) - h 0‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ η := by linarith
  have hd' : DifferentiableOn ℂ (fun z => h z + -h 0) (ball 0 (1 + 2 * ε)) := hd.add_const _
  have hi' : InjOn (fun z => h z + -h 0) (ball 0 (1 + 2 * ε)) := fun x hx y hy hxy =>
    hi hx hy (add_right_cancel hxy)
  have e := H _ hd' hi' hn (by simp)
  rw [hc _ _ h (good_near hε hd' hi' fun z hz => (hn z hz).trans hη')
    (good_trans hε hε' (b := -h 0) (by rw [norm_neg]; linarith))
    (good_near hε hd hi fun z hz => (hb z hz).trans (by linarith))
    (maps_near hε fun z hz => (hb z hz).trans (by linarith)) (fun z _ => rfl),
    hT _ (by rw [norm_neg]; linarith), one_mul] at e
  exact e

end near
end HenPf

namespace HenPf

lemma inj_open {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball 0 R))
    (hi : InjOn f (ball 0 R)) : ∀ s ⊆ ball (0 : ℂ) R, IsOpen s → IsOpen (f '' s) := by
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball 0 R).isPreconnected with
    ⟨w, hw⟩ | h
  · exfalso
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    have h1 : ((R / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have := hi h0 h1 (by rw [hw _ h0, hw _ h1])
    have h2 : (R / 2 : ℝ) = 0 := by exact_mod_cast this.symm
    linarith
  · exact h

lemma inv_diff {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball 0 R))
    (hi : InjOn f (ball 0 R)) :
    DifferentiableOn ℂ (Function.invFunOn f (ball 0 R)) (f '' ball 0 R) := by
  set U := ball (0 : ℂ) R with hU
  have hUo : IsOpen U := isOpen_ball
  set g := Function.invFunOn f U with hg
  have hop := inj_open hR hd hi
  have hVo : IsOpen (f '' U) := hop U Subset.rfl hUo
  have hgf : ∀ z ∈ U, g (f z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hfg : ∀ w ∈ f '' U, f (g w) = w := by
    rintro _ ⟨z, hz, rfl⟩; rw [hgf z hz]
  have hgU : ∀ w ∈ f '' U, g w ∈ U := by
    rintro _ ⟨z, hz, rfl⟩; rwa [hgf z hz]
  have hgc : ContinuousOn g (f '' U) := by
    rw [continuousOn_open_iff hVo]
    intro t ht
    have : f '' U ∩ g ⁻¹' t = f '' (U ∩ t) := by
      ext w; constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩
        rw [mem_preimage, hgf z hz] at h
        exact ⟨z, ⟨hz, h⟩, rfl⟩
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, by rw [mem_preimage, hgf z hz]; exact h⟩
    rw [this]
    exact hop _ inter_subset_left (hUo.inter ht)
  have hreg : ∀ w ∈ f '' U, deriv f (g w) ≠ 0 → DifferentiableAt ℂ g w := by
    intro w hw h
    have h1 : HasDerivAt f (deriv f (g w)) (g w) :=
      ((hd _ (hgU w hw)).differentiableAt (hUo.mem_nhds (hgU w hw))).hasDerivAt
    exact (HasDerivAt.of_local_left_inverse (hgc.continuousAt (hVo.mem_nhds hw)) h1 h
      (Filter.eventually_of_mem (hVo.mem_nhds hw) hfg)).differentiableAt
  have hda : AnalyticOnNhd ℂ (deriv f) U := (hd.analyticOnNhd hUo).deriv
  have hiso : ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, deriv f y ≠ 0 := by
    intro z hz
    rcases (hda z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hUo.mem_nhds hz))
      have hz1 : z ∈ ball z r := mem_ball_self hr
      have hz2 : z + ((r / 2 : ℝ) : ℂ) ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
        (hd.mono fun y hy => (hr' y hy).2) (fun y hy => (hr' y hy).1) hz1 hz2
      have h3 := hi (hr' _ hz1).2 (hr' _ hz2).2 this
      have h4 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -h3
      have h5 : (r / 2 : ℝ) = 0 := by exact_mod_cast h4
      linarith
    · exact h
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hcw := hgc.continuousAt (hVo.mem_nhds hw)
  have h1 : ∀ᶠ y in 𝓝 w, y ≠ w → DifferentiableAt ℂ g y := by
    have h2 := hiso _ (hgU w hw)
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [hcw.eventually h2, hVo.mem_nhds hw] with y hy hyV hne
    refine hreg y hyV (hy fun h => hne ?_)
    have : g y = g w := h
    rw [← hfg y hyV, this, hfg w hw]
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds w hr)).1 ⟨fun y hy => ?_, hcw⟩).differentiableAt (ball_mem_nhds w hr)
  exact (hr' y hy.1 hy.2).differentiableWithinAt

section path
variable {G : Type*} [Group G] {ε : ℝ} {c : (ℂ → ℂ) → G}

lemma path_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {R' : ℝ} (hR : 1 + 2 * ε < R')
    {f : ℝ → ℂ → ℂ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (f t) (ball 0 R'))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (f t) (ball 0 R')) (hg : ∀ t ∈ Icc (0 : ℝ) 1, Good ε (f t))
    (hcont : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) (1 + 2 * ε))) : c (f 0) = c (f 1) := by
  obtain ⟨η, hη, hη', H⟩ := near_one hε hε' hc
  refine const_of_loc (Θ := fun t => c (f t)) zero_le_one fun t ht => ?_
  have hR0 : 0 < R' := by linarith
  set g := Function.invFunOn (f t) (ball 0 R') with hgdef
  have hgd := inv_diff hR0 (hd t ht) (hi t ht)
  have hVo : IsOpen (f t '' ball 0 R') := inj_open hR0 (hd t ht) (hi t ht) _ Subset.rfl isOpen_ball
  have hsub : closedBall (0 : ℂ) (1 + 2 * ε) ⊆ ball 0 R' := closedBall_subset_ball hR
  have hsub' : ball (0 : ℂ) (1 + 2 * ε) ⊆ ball 0 R' := ball_subset_ball hR.le
  have hK : IsCompact (f t '' closedBall 0 (1 + 2 * ε)) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((hd t ht).continuousOn.mono hsub)
  have hKV : f t '' closedBall 0 (1 + 2 * ε) ⊆ f t '' ball 0 R' := image_mono hsub
  obtain ⟨δ₁, hδ₁, h1⟩ := hK.exists_thickening_subset_open hVo hKV
  have h2 := hK.uniformContinuousAt_of_continuousAt g
    (fun a ha => hgd.continuousOn.continuousAt (hVo.mem_nhds (hKV ha))) (dist_mem_uniformity hη)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_uniformity_dist.1 h2
  have h3 := (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) (1 + 2 * ε))).uniformContinuousOn_of_continuous
    hcont
  obtain ⟨s, hs, h3⟩ := Metric.uniformContinuousOn_iff.1 h3 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  refine ⟨s, hs, fun t' ht' htt => ?_⟩
  have hgf : ∀ z ∈ ball (0 : ℂ) R', g (f t z) = z := fun z hz => (hi t ht).leftInvOn_invFunOn hz
  have hclose : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), dist (f t z) (f t' z) < min δ₁ δ₂ := fun z hz =>
    h3 (t, z) ⟨ht, ball_subset_closedBall hz⟩ (t', z) ⟨ht', ball_subset_closedBall hz⟩ (by
      rw [Prod.dist_eq]; simpa [abs_sub_comm, Real.dist_eq, hs] using htt)
  have hmV : MapsTo (f t') (ball 0 (1 + 2 * ε)) (f t '' ball 0 R') := fun z hz => by
    apply h1
    rw [mem_thickening_iff]
    exact ⟨f t z, mem_image_of_mem _ (ball_subset_closedBall hz), by
      rw [dist_comm]; exact (hclose z hz).trans_le (min_le_left _ _)⟩
  have hfg : ∀ w ∈ f t '' ball 0 R', f t (g w) = w := by
    rintro _ ⟨z, hz, rfl⟩; rw [hgf z hz]
  have hhn : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), ‖g (f t' z) - z‖ ≤ η := fun z hz => by
    have := h2 ((hclose z hz).trans_le (min_le_right _ _))
      (mem_image_of_mem _ (ball_subset_closedBall hz))
    change dist (g (f t z)) (g (f t' z)) < η at this
    rw [hgf z (hsub' hz), dist_comm, dist_eq_norm] at this
    exact this.le
  have hhd : DifferentiableOn ℂ (fun z => g (f t' z)) (ball 0 (1 + 2 * ε)) :=
    hgd.comp ((hd t' ht').mono hsub') hmV
  have hhi : InjOn (fun z => g (f t' z)) (ball 0 (1 + 2 * ε)) := fun x hx y hy hxy => by
    apply hi t' ht' (hsub' hx) (hsub' hy)
    rw [← hfg _ (hmV hx), ← hfg _ (hmV hy)]
    exact congrArg (f t) hxy
  have hhn' := fun z hz => (hhn z hz).trans hη'
  have e := hc (f t') (f t) _ (hg t' ht') (hg t ht) (good_near hε hhd hhi hhn') (maps_near hε hhn')
    fun z hz => (hfg _ (hmV (ball_subset_ball (by linarith) hz))).symm
  rw [H _ hhd hhi hhn, mul_one] at e
  exact e

lemma scale_all (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {a : ℂ}
    (h1 : 1 + ε ≤ ‖a‖ * (1 + 2 * ε)) (h2 : ‖a‖ * (1 + 2 * ε) ≤ 1 + 3 * ε) :
    c (fun z => a * z) = 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h1; linarith
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hn : ∀ t : ℝ, ‖Complex.exp (t * Complex.log a)‖ = Real.exp (t * Real.log ‖a‖) := fun t => by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re]
  have hea : Real.exp (Real.log ‖a‖) = ‖a‖ := Real.exp_log hap
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, 1 + ε ≤ ‖Complex.exp (t * Complex.log a)‖ * (1 + 2 * ε) ∧
      ‖Complex.exp (t * Complex.log a)‖ * (1 + 2 * ε) ≤ 1 + 3 * ε := by
    intro t ht
    rw [hn]
    have hp : 0 < 1 + 2 * ε := by positivity
    rcases le_total 0 (Real.log ‖a‖) with h | h
    · have a1 : 1 ≤ Real.exp (t * Real.log ‖a‖) := Real.one_le_exp (mul_nonneg ht.1 h)
      have a2 : Real.exp (t * Real.log ‖a‖) ≤ ‖a‖ := by
        rw [← hea, Real.exp_log hap]
        conv_rhs => rw [← hea]
        apply Real.exp_le_exp.2; nlinarith [ht.2]
      constructor <;> nlinarith
    · have a1 : Real.exp (t * Real.log ‖a‖) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ht.1 h)
      have a2 : ‖a‖ ≤ Real.exp (t * Real.log ‖a‖) := by
        conv_lhs => rw [← hea]
        apply Real.exp_le_exp.2; nlinarith [ht.2]
      constructor <;> nlinarith
  have := path_one hε hε' hc (R' := 2) (by linarith)
    (f := fun t z => Complex.exp (t * Complex.log a) * z) (fun t _ => by fun_prop)
    (fun t _ x _ y _ h => mul_left_cancel₀ (Complex.exp_ne_zero _) h)
    (fun t ht => good_scale hε (hb t ht).1 (hb t ht).2) (by fun_prop)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_one,
    Complex.exp_log ha] at this
  rw [← this]; exact cl_id hε hc

lemma schwarz_up {f : ℂ → ℂ} (hε : 0 < ε) (hf : Good ε f) (h0 : f 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), (1 + 2 * ε) * ‖dslope f 0 z‖ ≤ 1 + 3 * ε := by
  intro z hz
  have := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 1 + 3 * ε) hf.1 (fun w hw => by
    rw [h0]; exact ball_subset_closedBall (hf.2.2.1 hw)) hz
  rwa [le_div_iff₀ (by positivity), mul_comm] at this

lemma schwarz_low {f : ℂ → ℂ} (hε : 0 < ε) (hf : Good ε f) (h0 : f 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), (1 + ε) * ‖z‖ ≤ (1 + 2 * ε) * ‖f z‖ := by
  intro z hz
  have hR : 0 < 1 + 2 * ε := by positivity
  rcases le_or_gt (1 + ε) ‖f z‖ with h | h
  · rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z]
  · have hd := (inv_diff hR hf.1 hf.2.1).mono hf.2.2.2
    set g := Function.invFunOn f (ball 0 (1 + 2 * ε)) with hg
    have hgf : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), g (f z) = z :=
      fun z hz => hf.2.1.leftInvOn_invFunOn hz
    have hg0 : g 0 = 0 := by
      have := hgf 0 (mem_ball_self hR)
      rwa [h0] at this
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1 + 2 * ε) hd (fun w hw => by
      obtain ⟨y, hy, rfl⟩ := hf.2.2.2 hw
      rw [hg0, hgf y hy]; exact ball_subset_closedBall hy) (z := f z) (by rwa [mem_ball_zero_iff])
    rw [hg0, hgf z hz, dist_zero_right, dist_zero_right, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)] at this
    linarith

lemma eq_dslope {f : ℂ → ℂ} (h0 : f 0 = 0) (z : ℂ) : f z = dslope f 0 z * z := by
  have := sub_smul_dslope f 0 z
  simp only [h0, sub_zero, smul_eq_mul] at this
  rw [← this, mul_comm]

lemma dslope_low {f : ℂ → ℂ} (hε : 0 < ε) (hf : Good ε f) (h0 : f 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), 1 + ε ≤ (1 + 2 * ε) * ‖dslope f 0 z‖ := by
  have hp : 0 < 1 + 2 * ε := by positivity
  have hgd : DifferentiableOn ℂ (dslope f 0) (ball 0 (1 + 2 * ε)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hp)).2 hf.1
  have hlow := schwarz_low hε hf h0
  have hne : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), z ≠ 0 → 1 + ε ≤ (1 + 2 * ε) * ‖dslope f 0 z‖ := by
    intro z hz' hz
    have h1 := hlow z hz'
    rw [eq_dslope h0 z, norm_mul, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hz)
  intro z hz
  rcases eq_or_ne z 0 with rfl | h
  · have hca : ContinuousAt (dslope f 0) 0 := hgd.continuousOn.continuousAt (ball_mem_nhds _ hp)
    have ht : Tendsto (fun z => (1 + 2 * ε) * ‖dslope f 0 z‖) (𝓝[≠] 0)
        (𝓝 ((1 + 2 * ε) * ‖dslope f 0 0‖)) :=
      (hca.norm.const_mul (1 + 2 * ε)).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hp)] with z hz hz'
    exact hne z hz' hz
  · exact hne z hz h

lemma ext_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {R' : ℝ} (hR : 1 + 2 * ε < R')
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 R')) (hi : InjOn f (ball 0 R'))
    (hf : Good ε f) (h0 : f 0 = 0) : c f = 1 := by
  have hR0 : 0 < R' := by linarith
  have hp : 0 < 1 + 2 * ε := by positivity
  set g := dslope f 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R') :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hR0)).2 hd
  have hup := schwarz_up hε hf h0
  have hlow := schwarz_low hε hf h0
  have hgl : 1 + ε ≤ (1 + 2 * ε) * ‖g 0‖ := dslope_low hε hf h0 0 (mem_ball_self hp)
  have hgu := hup 0 (mem_ball_self hp)
  have hft : ∀ t z : ℂ, t ≠ 0 → g (t * z) * z = f (t * z) / t := fun t z ht => by
    rw [eq_dslope h0 (t * z), ← hg]; field_simp
  have htn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖(t : ℂ) * z‖ ≤ ‖z‖ := fun t ht z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have htm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, MapsTo (fun z : ℂ => (t : ℂ) * z) (ball 0 r) (ball 0 r) :=
    fun t ht r z hz => by
      rw [mem_ball_zero_iff] at *; exact (htn t ht z).trans_lt hz
  have g0 : g 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hgl; linarith
  have key := path_one hε hε' hc hR (f := fun t z => g (t * z) * z)
    (fun t ht => (hgd.comp (by fun_prop) (htm t ht R')).mul differentiableOn_id)
    (fun t ht x hx y hy hxy => by
      beta_reduce at hxy
      rcases eq_or_ne t 0 with rfl | h
      · simp only [Complex.ofReal_zero, zero_mul] at hxy
        exact mul_left_cancel₀ g0 hxy
      · have hC : (t : ℂ) ≠ 0 := by exact_mod_cast h
        rw [hft _ _ hC, hft _ _ hC, div_left_inj' hC] at hxy
        exact mul_left_cancel₀ hC (hi (htm t ht R' hx) (htm t ht R' hy) hxy))
    (fun t ht => by
      rcases eq_or_ne t 0 with rfl | h
      · simp only [Complex.ofReal_zero, zero_mul]
        exact good_scale hε (by linarith) (by linarith)
      have hC : (t : ℂ) ≠ 0 := by exact_mod_cast h
      have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      refine ⟨((hgd.comp (by fun_prop) (htm t ht R')).mul differentiableOn_id).mono
        (ball_subset_ball hR.le), fun x hx y hy hxy => ?_, fun z hz => ?_, fun w hw => ?_⟩
      · beta_reduce at hxy
        rw [hft _ _ hC, hft _ _ hC, div_left_inj' hC] at hxy
        exact mul_left_cancel₀ hC (hf.2.1 (htm t ht _ hx) (htm t ht _ hy) hxy)
      · have h1 := hup _ (htm t ht _ hz)
        rw [mem_ball_zero_iff] at *
        rw [norm_mul]
        have h2 : (1 + 2 * ε) * (‖g (t * z)‖ * ‖z‖) ≤ (1 + 3 * ε) * ‖z‖ := by
          rw [← mul_assoc]; gcongr
        have h3 : (1 + 3 * ε) * ‖z‖ < (1 + 3 * ε) * (1 + 2 * ε) := by gcongr
        nlinarith
      · obtain ⟨y, hy, hyw⟩ := hf.2.2.2 (htm t ht _ hw)
        have h1 := hlow y hy
        beta_reduce at hyw
        rw [hyw, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
        rw [mem_ball_zero_iff] at hw
        have hyt : (t : ℂ) * (y / t) = y := by field_simp
        refine ⟨y / t, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1,
            div_lt_iff₀ htp]
          have : (1 + 2 * ε) * (t * ‖w‖) < (1 + 2 * ε) * (t * (1 + ε)) := by gcongr
          nlinarith
        · beta_reduce
          rw [hft _ _ hC, hyt, hyw]; field_simp)
    (by
      refine ContinuousOn.mul (hgd.continuousOn.comp (by fun_prop) ?_) (by fun_prop)
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      exact ((htn t ht z).trans hz).trans_lt hR)
  simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul] at key
  rw [show f = fun z => g z * z from funext (eq_dslope h0), ← key]
  exact scale_all hε hε' hc (by linarith) (by linarith)

end path
end HenPf

namespace HenPf

noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma mob_den {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 + conj a * z ≠ 0 := by
  intro h0
  have h1 : conj a * z = -1 := by linear_combination h0
  have h2 : ‖conj a * z‖ = 1 := by rw [h1]; simp
  rw [norm_mul, Complex.norm_conj] at h2
  linarith

lemma mob_den' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 :=
  mob_den (by nlinarith [norm_nonneg a, norm_nonneg z])

lemma one_sub_conj_ne {a : ℂ} (ha : ‖a‖ < 1) : 1 - conj a * a ≠ 0 := by
  have := mob_den' (a := -a) (z := a) (by rwa [norm_neg]) ha
  intro h; apply this; rw [map_neg]; linear_combination h

lemma mob_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : 1 + conj a * z ≠ 0) : mob (-a) (mob a z) = z := by
  have h1 := one_sub_conj_ne ha
  have e1 : mob a z + -a = z * (1 - conj a * a) / (1 + conj a * z) := by
    unfold mob; rw [eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz]; ring
  have e2 : 1 + conj (-a) * mob a z = (1 - conj a * a) / (1 + conj a * z) := by
    unfold mob; rw [map_neg]; field_simp; ring
  rw [mob, e1, e2, div_div_div_cancel_right₀ hz, mul_div_assoc, div_self h1, mul_one]

lemma mob_id (a z : ℂ) :
    Complex.normSq (1 + conj a * z) - Complex.normSq (z + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have h := mob_id a z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at h
  have h1 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg z]
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_den' ha hz))]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma mob_diffOn {a : ℂ} {s : Set ℂ} (h : ∀ z ∈ s, 1 + conj a * z ≠ 0) :
    DifferentiableOn ℂ (mob a) s := by
  unfold mob
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) h

lemma schwarz_pick {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hm : MapsTo φ (ball 0 1) (ball 0 1)) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖mob (-(φ a)) (φ b)‖ ≤ ‖mob (-a) b‖ := by
  have ha' : a ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff]
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  have hφ : ∀ z : ℂ, ‖z‖ < 1 → ‖φ z‖ < 1 := fun z hz => by
    rw [← mem_ball_zero_iff]; exact hm (by rwa [mem_ball_zero_iff])
  have hnφ : ‖-(φ a)‖ < 1 := by rw [norm_neg]; exact hφ a ha
  have h := Complex.norm_le_norm_of_mapsTo_ball (f := fun ζ => mob (-(φ a)) (φ (mob a ζ))) (R := 1)
    (z := mob (-a) b) ?_ ?_ ?_ ?_
  · have e : mob a (mob (-a) b) = b := by
      have := mob_inv hna (mob_den' hna hb)
      rwa [neg_neg] at this
    beta_reduce at h
    rwa [e] at h
  · have h1 : DifferentiableOn ℂ (mob a) (ball 0 1) :=
      mob_diffOn fun z hz => mob_den' ha (by rwa [mem_ball_zero_iff] at hz)
    have h2 : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
      rw [mem_ball_zero_iff] at *; exact mob_lt ha hz
    have h3 : DifferentiableOn ℂ (mob (-(φ a))) (ball 0 1) :=
      mob_diffOn fun z hz => mob_den' hnφ (by rwa [mem_ball_zero_iff] at hz)
    exact h3.comp (hd.comp h1 h2) (hm.comp h2)
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff]
    exact (mob_lt hnφ (hφ _ (mob_lt ha hz))).le
  · simp [mob]
  · exact mob_lt hna hb

lemma shrink {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖mob (-(ρ * x)) (ρ * y)‖ ≤ 2 * ρ / (1 + ρ ^ 2) * ‖mob (-x) y‖ := by
  have hρn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hρx : ‖-((ρ : ℂ) * x)‖ < 1 := by
    rw [norm_neg, norm_mul, hρn]; nlinarith [norm_nonneg x]
  have hρy : ‖(ρ : ℂ) * y‖ < 1 := by
    rw [norm_mul, hρn]; nlinarith [norm_nonneg y]
  have d1 := norm_pos_iff.2 (mob_den' hρx hρy)
  have d2 := norm_pos_iff.2 (mob_den' (a := -x) (by rwa [norm_neg]) hy)
  set p := conj x * y with hp
  have hpn : Complex.normSq p ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq, hp, norm_mul, Complex.norm_conj]
    have : ‖x‖ * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  have e1 : 1 + conj (-((ρ : ℂ) * x)) * (ρ * y) = 1 - (ρ : ℂ) ^ 2 * p := by
    rw [map_neg, map_mul, Complex.conj_ofReal, hp]; ring
  have e2 : 1 + conj (-x) * y = 1 - p := by rw [map_neg, hp]; ring
  have e3 : (ρ : ℂ) * y + -((ρ : ℂ) * x) = ρ * (y + -x) := by ring
  have key : (1 + ρ ^ 2) * ‖1 - p‖ ≤ 2 * ‖1 - (ρ : ℂ) ^ 2 * p‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have a1 : Complex.normSq (1 - p) = 1 - 2 * p.re + Complex.normSq p := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]; ring
    have a2 : Complex.normSq (1 - (ρ : ℂ) ^ 2 * p) =
        1 - 2 * ρ ^ 2 * p.re + ρ ^ 4 * Complex.normSq p := by
      have : (ρ : ℂ) ^ 2 * p = ((ρ ^ 2 : ℝ) : ℂ) * p := by push_cast; ring
      rw [this]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
    rw [a1, a2]
    have hre : -1 ≤ p.re := by
      have h1 := Complex.abs_re_le_norm p
      have h2 : ‖p‖ ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq] at hpn
        nlinarith [norm_nonneg p]
      linarith [(abs_le.1 (h1.trans h2)).1]
    have hr : ρ ^ 2 < 1 := by nlinarith
    have b1 : 0 ≤ (1 - ρ ^ 2) * (3 * ρ ^ 2 + 1) * (1 - Complex.normSq p) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
    have b2 : 0 ≤ 2 * (1 - ρ ^ 2) ^ 2 * (1 + p.re) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  rw [e1] at d1
  rw [e2] at d2
  rw [mob, mob, e1, e2, e3, norm_div, norm_div, norm_mul, hρn, div_mul_div_comm,
    div_le_div_iff₀ d1 (by positivity)]
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hρ0.le (norm_nonneg (y + -x)))
  nlinarith

lemma contr {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (ball 0 1))
    (hE1 : ∀ w ∈ ball (0 : ℂ) 1, ‖E w‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ r → ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 →
      ‖mob (-(z * E a)) (z * E b)‖ ≤ q * ‖mob (-a) b‖ := by
  set ρ := (1 + r) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  refine ⟨2 * ρ / (1 + ρ ^ 2), by positivity, ?_, fun z hz a b ha hb => ?_⟩
  · rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.2 hρ1)]
  let φ : ℂ → ℂ := fun w => z / ρ * E w
  have hzρ : ‖z / (ρ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_lt_one hρ0]; linarith
  have hm : MapsTo φ (ball 0 1) (ball 0 1) := fun w hw => by
    have := hE1 w hw
    rw [mem_ball_zero_iff, norm_mul]
    nlinarith [norm_nonneg (E w), norm_nonneg (z / (ρ : ℂ))]
  have hm' : ∀ w : ℂ, ‖w‖ < 1 → ‖φ w‖ < 1 := fun w hw => by
    rw [← mem_ball_zero_iff]; exact hm (by rwa [mem_ball_zero_iff])
  have e : ∀ w, z * E w = ρ * φ w := fun w => by simp only [φ]; field_simp
  rw [e a, e b]
  refine (shrink hρ0 hρ1 (hm' a ha) (hm' b hb)).trans ?_
  gcongr
  exact schwarz_pick (hE.const_mul _) hm ha hb

lemma resolvent {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (ball 0 1))
    (hE1 : ∀ w ∈ ball (0 : ℂ) 1, ‖E w‖ ≤ 1) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ ∧ h z = z * E (h z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, w = z * E w → h z = w := by
  let w : ℕ → ℂ → ℂ := fun n z => (fun u => z * E u)^[n] 0
  have hw0 : ∀ z, w 0 z = 0 := fun z => rfl
  have hws : ∀ n z, w (n + 1) z = z * E (w n z) := fun n z =>
    Function.iterate_succ_apply' _ _ _
  have hwb : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖w n z‖ ≤ ‖z‖ := by
    intro n z hz
    rw [mem_ball_zero_iff] at hz
    induction n with
    | zero => rw [hw0, norm_zero]; exact norm_nonneg _
    | succ n ih =>
      rw [hws, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (hE1 _ (by rw [mem_ball_zero_iff]; exact ih.trans_lt hz))
  have hwm : ∀ n, MapsTo (w n) (ball 0 1) (ball 0 1) := fun n z hz => by
    have := hwb n z hz
    rw [mem_ball_zero_iff] at *; linarith
  have hwd : ∀ n, DifferentiableOn ℂ (w n) (ball 0 1) := by
    intro n
    induction n with
    | zero => exact differentiableOn_const 0
    | succ n ih =>
      have : w (n + 1) = fun z => z * E (w n z) := funext (hws n)
      rw [this]
      exact differentiableOn_id.mul (hE.comp ih (hwm n))
  -- geometric convergence on `‖z‖ ≤ r`
  have hgeo : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ q, 0 ≤ q ∧ q < 1 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → ∀ n, dist (w n z) (w (n + 1) z) ≤ 2 * q ^ n := by
    intro r hr0 hr
    obtain ⟨q, hq0, hq1, hq⟩ := contr hE hE1 hr0 hr
    refine ⟨q, hq0, hq1, fun z hz n => ?_⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have hn : ∀ n, ‖w n z‖ < 1 := fun n => by rw [← mem_ball_zero_iff]; exact hwm n hz1
    have h1 : ‖mob (-(w n z)) (w (n + 1) z)‖ ≤ q ^ n := by
      induction n with
      | zero =>
        have := hn 1
        rw [hw0]; simpa [mob] using this.le
      | succ n ih =>
        rw [hws (n + 1), pow_succ', ]
        conv_lhs => rw [hws n]
        exact (hq z hz _ _ (hn n) (by rw [← hws]; exact hn (n + 1))).trans (by
          rw [← hws]; gcongr)
    have hden := mob_den' (a := -(w n z)) (z := w (n + 1) z) (by rw [norm_neg]; exact hn n)
      (hn (n + 1))
    have e : w (n + 1) z - w n z =
        mob (-(w n z)) (w (n + 1) z) * (1 + conj (-(w n z)) * w (n + 1) z) := by
      unfold mob; rw [div_mul_cancel₀ _ hden]; ring
    rw [dist_comm, dist_eq_norm, e, norm_mul]
    have h2 : ‖1 + conj (-(w n z)) * w (n + 1) z‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_neg, norm_one]
      nlinarith [hn n, hn (n + 1), norm_nonneg (w n z), norm_nonneg (w (n + 1) z)]
    calc _ ≤ q ^ n * 2 := by gcongr
      _ = _ := by ring
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, ∃ y, Tendsto (fun n => w n z) atTop (𝓝 y) := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    obtain ⟨q, hq0, hq1, hq⟩ := hgeo ‖z‖ (norm_nonneg _) hz
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q 2 hq1 (hq z le_rfl))
  choose! h hh using hlim
  have hhb : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun z hz =>
    le_of_tendsto (hh z hz).norm (Eventually.of_forall fun n => hwb n z hz)
  have hhm : ∀ z ∈ ball (0 : ℂ) 1, h z ∈ ball (0 : ℂ) 1 := fun z hz => by
    have := hhb z hz
    rw [mem_ball_zero_iff] at *; linarith
  have hfix : ∀ z ∈ ball (0 : ℂ) 1, h z = z * E (h z) := fun z hz => by
    have h1 := (hh z hz).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => z * E (w n z)) atTop (𝓝 (z * E (h z))) :=
      (((hE.continuousOn.continuousAt (isOpen_ball.mem_nhds (hhm z hz))).tendsto.comp
        (hh z hz)).const_mul z)
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hws n z).symm)
  refine ⟨h, fun z hz => ?_, fun z hz => ⟨hhb z hz, hfix z hz⟩, fun z hz a ha haz => ?_⟩
  · rw [mem_ball_zero_iff] at hz
    obtain ⟨r, hr1, hr2⟩ := exists_between hz
    have hr0 : 0 ≤ r := (norm_nonneg z).trans hr1.le
    obtain ⟨q, hq0, hq1, hq⟩ := hgeo r hr0 hr2
    have hu : TendstoUniformlyOn w h atTop (ball 0 r) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      have ht : Tendsto (fun n : ℕ => 2 * q ^ n / (1 - q)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul 2).div_const (1 - q)
        simpa using this
      filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn x hx
      rw [mem_ball_zero_iff] at hx
      rw [dist_comm]
      exact (dist_le_of_le_geometric_of_tendsto q 2 hq1 (hq x hx.le)
        (hh x (by rw [mem_ball_zero_iff]; linarith)) n).trans_lt hn
    have hd := hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hwd n).mono (ball_subset_ball hr2.le)) isOpen_ball
    have hzr : z ∈ ball (0 : ℂ) r := by rwa [mem_ball_zero_iff]
    exact ((hd z hzr).differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt
  · have hz' := hz
    have hb := hhm z hz
    rw [mem_ball_zero_iff] at hz ha hb
    obtain ⟨q, hq0, hq1, hq⟩ := contr hE hE1 (norm_nonneg z) hz
    have h1 := hq z le_rfl a (h z) ha hb
    rw [← haz, ← hfix z hz'] at h1
    have h2 : ‖mob (-a) (h z)‖ = 0 := by nlinarith [norm_nonneg (mob (-a) (h z))]
    have hden := mob_den' (a := -a) (z := h z) (by rwa [norm_neg]) hb
    rw [norm_eq_zero, mob, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · linear_combination h2
    · exact absurd h2 hden

lemma sqrt_ball {b : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hb : DifferentiableOn ℂ b (ball 0 R))
    (hb0 : ∀ z ∈ ball (0 : ℂ) R, b z ≠ 0) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (ball 0 R) ∧ ∀ z, S z ^ 2 = b z := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have := (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self hR⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) R))
  obtain ⟨S, hS, hS2⟩ := Complex.exists_continuousOn_pow_eq (n := 2)
    hsc isOpen_ball hb.continuousOn
    (by rintro ⟨z, hz, h⟩; exact hb0 z hz h) two_ne_zero
  refine ⟨S, fun z hz => ?_, hS2⟩
  have hSz : S z ≠ 0 := fun h => hb0 z hz (by rw [← hS2, h]; simp)
  have hca := hS.continuousAt (isOpen_ball.mem_nhds hz)
  have hbd := ((hb z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hne : ∀ᶠ y in 𝓝[≠] z, S y + S z ≠ 0 := by
    have : ContinuousAt (fun y => S y + S z) z := hca.add continuousAt_const
    exact nhdsWithin_le_nhds (this.eventually_ne (by
      rw [← two_mul]; exact mul_ne_zero two_ne_zero hSz))
  have : HasDerivAt S (deriv b z / (S z + S z)) z := by
    rw [hasDerivAt_iff_tendsto_slope] at hbd ⊢
    have hl : Tendsto (fun y => S y + S z) (𝓝[≠] z) (𝓝 (S z + S z)) :=
      (hca.tendsto.mono_left nhdsWithin_le_nhds).add_const _
    refine (hbd.div hl (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hSz)).congr' ?_
    filter_upwards [hne, self_mem_nhdsWithin] with y hy hyz
    have : y - z ≠ 0 := sub_ne_zero.2 hyz
    simp only [Pi.div_apply, slope_def_field]
    rw [← hS2, ← hS2]
    field_simp
    ring
  exact this.differentiableAt.differentiableWithinAt

end HenPf

namespace HenPf
section fin
variable {G : Type*} [Group G] {ε : ℝ} {c : (ℂ → ℂ) → G}

lemma small_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {g : ℂ → ℂ} (hg : Good ε g)
    (h0 : g 0 = 0) (hm : MapsTo g (ball 0 (1 + 2 * ε)) (ball 0 (1 + 2 * ε)))
    (hm1 : MapsTo g (ball 0 (1 + ε)) (ball 0 (1 + 2 * ε))) : c g = 1 := by
  have hp : 0 < 1 + 2 * ε := by positivity
  have hp3 : 0 < 1 + 3 * ε := by positivity
  set μ : ℝ := (1 + 3 * ε) / (1 + 2 * ε) with hμ
  have hμ1 : 1 < μ := by rw [hμ, lt_div_iff₀ hp]; linarith
  have hμ0 : 0 < μ := by linarith
  have hμR : μ * (1 + 2 * ε) = 1 + 3 * ε := by rw [hμ]; field_simp
  have hμi : μ⁻¹ * (1 + 3 * ε) = 1 + 2 * ε := by rw [← hμR]; field_simp
  have hμi1 : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
  have hμi0 : 0 < μ⁻¹ := by positivity
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
  have hμn : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg hμ0.le]
  have hμn' : ‖(μ : ℂ)⁻¹‖ = μ⁻¹ := by rw [norm_inv, hμn]
  have hlow := schwarz_low hε hg h0
  have s1 : Good ε (fun z => (μ : ℂ) * z) :=
    good_scale hε (by rw [hμn, hμR]; linarith) (by rw [hμn, hμR])
  have hiR : 1 + ε ≤ μ⁻¹ * (1 + 2 * ε) := by
    rw [← hμi, ← mul_assoc]
    have : (1 + ε) * (1 + 3 * ε) ≤ (1 + 2 * ε) * (1 + 2 * ε) := by nlinarith
    have h2 : μ⁻¹ * μ⁻¹ * (1 + 3 * ε) * (1 + 3 * ε) = (1 + 2 * ε) * (1 + 2 * ε) := by
      rw [← hμi]; ring
    exact le_of_mul_le_mul_right (by linarith) hp3
  have hiR' : μ⁻¹ * (1 + 2 * ε) ≤ 1 + 3 * ε := by nlinarith
  have s2 : Good ε (fun z => (μ : ℂ)⁻¹ * z) :=
    good_scale hε (by rw [hμn']; exact hiR) (by rw [hμn']; exact hiR')
  have m2 : ∀ {r z}, z ∈ ball (0 : ℂ) r → (μ : ℂ)⁻¹ * z ∈ ball (0 : ℂ) (μ⁻¹ * r) := fun {r z} hz => by
    rw [mem_ball_zero_iff] at *; rw [norm_mul, hμn']; gcongr
  have m2' : ∀ {r z}, z ∈ ball (0 : ℂ) r → (μ : ℂ)⁻¹ * z ∈ ball (0 : ℂ) r := fun {r z} hz => by
    rw [mem_ball_zero_iff] at *; rw [norm_mul, hμn']
    nlinarith [norm_nonneg z]
  have H1 : Good ε (fun z => (μ : ℂ) * g z) := by
    refine ⟨hg.1.const_mul _, fun x hx y hy hxy => hg.2.1 hx hy (mul_left_cancel₀ hμC hxy),
      fun z hz => ?_, fun w hw => ?_⟩
    · have := hm hz
      rw [mem_ball_zero_iff] at *
      rw [norm_mul, hμn, ← hμR]; gcongr
    · obtain ⟨y, hy, hyw⟩ := hg.2.2.2 (m2' hw)
      exact ⟨y, hy, by beta_reduce; rw [hyw]; field_simp⟩
  have hd2 : DifferentiableOn ℂ (fun z => (μ : ℂ) * g ((μ : ℂ)⁻¹ * z)) (ball 0 (1 + 3 * ε)) :=
    (hg.1.comp (by fun_prop) (fun z hz => by rw [← hμi]; exact m2 hz)).const_mul _
  have hi2 : InjOn (fun z => (μ : ℂ) * g ((μ : ℂ)⁻¹ * z)) (ball 0 (1 + 3 * ε)) :=
    fun x hx y hy hxy => mul_left_cancel₀ (inv_ne_zero hμC)
      (hg.2.1 (by rw [← hμi]; exact m2 hx) (by rw [← hμi]; exact m2 hy) (mul_left_cancel₀ hμC hxy))
  have hs : ball (0 : ℂ) (1 + 2 * ε) ⊆ ball 0 (1 + 3 * ε) := ball_subset_ball (by linarith)
  have H2 : Good ε (fun z => (μ : ℂ) * g ((μ : ℂ)⁻¹ * z)) := by
    refine ⟨hd2.mono hs, hi2.mono hs, fun z hz => H1.2.2.1 (m2' hz), fun w hw => ?_⟩
    obtain ⟨y, hy, hyw⟩ := hg.2.2.2 (m2' hw)
    have h1 := hlow y hy
    rw [mem_ball_zero_iff] at hw
    rw [hyw, norm_mul, hμn'] at h1
    refine ⟨μ * y, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hμn]
      have h2 : μ * ((1 + ε) * ‖y‖) ≤ (1 + 2 * ε) * ‖w‖ := by
        calc _ ≤ μ * ((1 + 2 * ε) * (μ⁻¹ * ‖w‖)) := by gcongr
          _ = _ := by field_simp
      have h3 : (1 + 2 * ε) * ‖w‖ < (1 + 2 * ε) * (1 + ε) := by gcongr
      nlinarith
    · beta_reduce
      rw [inv_mul_cancel_left₀ hμC, hyw, mul_inv_cancel_left₀ hμC]
  have e1 := hc _ _ _ H1 s1 hg hm1 fun z _ => rfl
  rw [scale_all hε hε' hc (by rw [hμn, hμR]; linarith) (by rw [hμn, hμR]), one_mul] at e1
  have e2 := hc _ _ _ H2 H1 s2 (fun z hz => ball_subset_ball (by linarith) (m2' hz)) fun z _ => rfl
  rw [scale_all hε hε' hc (by rw [hμn']; exact hiR) (by rw [hμn']; exact hiR'), mul_one, e1] at e2
  rw [← e2]
  exact ext_one hε hε' hc (by linarith) hd2 hi2 H2 (by simp [h0])

lemma rough_zero (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {f : ℂ → ℂ} (hf : Good ε f)
    (h0 : f 0 = 0) : c f = 1 := by
  have hp : 0 < 1 + 2 * ε := by positivity
  set R := 1 + 2 * ε with hR
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hup := schwarz_up hε hf h0
  have hlow := dslope_low hε hf h0
  set g := dslope f 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hp)).2 hf.1
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, 0 < ‖g z‖ := fun z hz => by
    have h5 := hlow z hz
    by_contra h
    have h6 : ‖g z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h6] at h5; linarith
  have hfg := eq_dslope h0
  have hfn : ∀ w, ‖f w‖ = ‖g w‖ * ‖w‖ := fun w => by rw [hfg w, norm_mul]
  set κ : ℝ := (1 + ε) / R with hκ
  have hκ0 : 0 < κ := by positivity
  have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
  have hκR : κ * R = 1 + ε := by rw [hκ]; field_simp
  obtain ⟨S, hSd, hS2⟩ := sqrt_ball (b := fun z => (κ : ℂ) / g z) hp
    ((differentiableOn_const _).div hgd fun z hz => norm_pos_iff.1 (hg0 z hz))
    (fun z hz => div_ne_zero hκC (norm_pos_iff.1 (hg0 z hz)))
  have hSn : ∀ z, ‖S z‖ ^ 2 * ‖g z‖ = κ ∨ ¬ z ∈ ball (0 : ℂ) R := fun z => by
    by_cases hz : z ∈ ball (0 : ℂ) R
    · left
      rw [← norm_pow, hS2, norm_div, Complex.norm_real, Real.norm_of_nonneg hκ0.le,
        div_mul_cancel₀ _ (hg0 z hz).ne']
    · exact Or.inr hz
  have hSn : ∀ z ∈ ball (0 : ℂ) R, ‖S z‖ ^ 2 * ‖g z‖ = κ := fun z hz =>
    (hSn z).resolve_right (not_not.2 hz)
  have hS1 : ∀ z ∈ ball (0 : ℂ) R, ‖S z‖ ≤ 1 := fun z hz => by
    have h1 := hSn z hz
    have h2 := hlow z hz
    rw [← hκR, mul_comm] at h2
    have h3 : κ ≤ ‖g z‖ := le_of_mul_le_mul_left h2 hp
    have h4 := hg0 z hz
    by_contra h
    push Not at h
    have : 1 < ‖S z‖ ^ 2 := by nlinarith
    nlinarith
  have hS0 : ∀ z ∈ ball (0 : ℂ) R, 0 < ‖S z‖ := fun z hz => by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have := hSn z hz
    rw [← h] at this
    simp at this; linarith
  have mR : ∀ {z}, z ∈ ball (0 : ℂ) 1 → (R : ℂ) * z ∈ ball (0 : ℂ) R := fun {z} hz => by
    rw [mem_ball_zero_iff] at *; rw [norm_mul, hRn]; nlinarith
  have mR' : ∀ {z}, z ∈ ball (0 : ℂ) R → z / (R : ℂ) ∈ ball (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_ball_zero_iff] at *; rw [norm_div, hRn, div_lt_one hp]; exact hz
  obtain ⟨k, hkd, hk1, hk2⟩ := resolvent (E := fun w => S (R * w))
    (hSd.comp (by fun_prop) fun z hz => mR hz) (fun w hw => hS1 _ (mR hw))
  let h : ℂ → ℂ := fun z => R * k (z / R)
  have hhn : ∀ z ∈ ball (0 : ℂ) R, ‖h z‖ ≤ ‖z‖ := fun z hz => by
    have := (hk1 _ (mR' hz)).1
    rw [norm_div, hRn, le_div_iff₀ hp] at this
    rw [norm_mul, hRn]; linarith
  have hhm : ∀ r ≤ R, MapsTo h (ball 0 r) (ball 0 r) := fun r hr z hz => by
    have := hhn z (ball_subset_ball hr hz)
    rw [mem_ball_zero_iff] at *; linarith
  have hhe : ∀ z ∈ ball (0 : ℂ) R, h z = z * S (h z) := fun z hz => by
    have := (hk1 _ (mR' hz)).2
    calc h z = R * k (z / R) := rfl
      _ = R * (z / R * S (R * k (z / R))) := by rw [← this]
      _ = z * S (h z) := by
        change _ = z * S (R * k (z / R))
        field_simp
  have hhu : ∀ z ∈ ball (0 : ℂ) R, ∀ w ∈ ball (0 : ℂ) R, w = z * S w → h z = w := fun z hz w hw e => by
    have hRw : (R : ℂ) * (w / R) = w := by field_simp
    have := hk2 _ (mR' hz) _ (mR' hw) (by
      rw [hRw, div_mul_eq_mul_div, ← e])
    change (R : ℂ) * k (z / R) = w
    rw [this, hRw]
  have hhd : DifferentiableOn ℂ h (ball 0 R) :=
    (hkd.comp (by fun_prop) fun z hz => mR' hz).const_mul _
  have hhi : InjOn h (ball 0 R) := fun x hx y hy hxy => by
    have e1 := hhe x hx
    have e2 := hhe y hy
    rw [hxy] at e1
    exact mul_right_cancel₀ (norm_pos_iff.1 (hS0 _ (hhm R le_rfl hy))) (e1.symm.trans e2)
  have hcov : ∀ w ∈ ball (0 : ℂ) R, ‖w‖ * ‖f w‖ < R * (1 + ε) → ∃ z ∈ ball (0 : ℂ) R, h z = w := by
    intro w hw hwf
    have hSw := hS0 w hw
    have hSC := norm_pos_iff.1 hSw
    have hz : w / S w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ hSw]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      have h1 := hSn w hw
      have h2 := hg0 w hw
      rw [hfn w, ← hκR, ← h1] at hwf
      refine lt_of_mul_lt_mul_right (a := ‖g w‖) ?_ h2.le
      nlinarith
    exact ⟨_, hz, hhu _ hz w hw (by field_simp)⟩
  have hh0 : h 0 = 0 := by
    have := hhn 0 (mem_ball_self hp)
    rw [norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hR3 : ball (0 : ℂ) R ⊆ ball 0 (1 + 3 * ε) := ball_subset_ball (by linarith)
  have hR1 : ball (0 : ℂ) (1 + ε) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hhg : Good ε h := by
    refine ⟨hhd, hhi, fun z hz => hR3 (hhm R le_rfl hz), fun w hw => ?_⟩
    obtain ⟨z, hz, e⟩ := hcov w (hR1 hw) (by
      have h1 := hup w (hR1 hw)
      rw [hfn w]
      rw [mem_ball_zero_iff] at hw
      have h2 := norm_nonneg w
      have h3 : ‖w‖ * ‖w‖ ≤ (1 + ε) * (1 + ε) := by nlinarith
      have h4 : R * (‖w‖ * (‖g w‖ * ‖w‖)) ≤ (1 + 3 * ε) * ((1 + ε) * (1 + ε)) := by
        calc _ = (R * ‖g w‖) * (‖w‖ * ‖w‖) := by ring
          _ ≤ _ := by gcongr
      have h5 : (1 + 3 * ε) * (1 + ε) < R * R := by rw [hR]; nlinarith
      have h6 : (1 + 3 * ε) * (1 + ε) * (1 + ε) < R * R * (1 + ε) := by gcongr
      refine lt_of_mul_lt_mul_left (a := R) ?_ hp.le
      nlinarith)
    exact ⟨z, hz, e⟩
  have hFb : MapsTo (fun z => f (h z)) (ball 0 R) (ball 0 R) := fun z hz => by
    have hw := hhm R le_rfl hz
    set w := h z with hwdef
    have e := hhe z hz
    rw [← hwdef] at e
    have h1 := hSn w hw
    have h2 := hup w hw
    have h3 : ‖w‖ * ‖f w‖ ≤ R * (1 + ε) := by
      have : ‖w‖ = ‖z‖ * ‖S w‖ := by rw [← norm_mul, ← e]
      rw [hfn w]
      rw [mem_ball_zero_iff] at hz
      calc _ = ‖w‖ * ‖w‖ * ‖g w‖ := by ring
        _ = ‖z‖ * ‖z‖ * (‖S w‖ ^ 2 * ‖g w‖) := by rw [this]; ring
        _ ≤ R * R * κ := by rw [h1]; gcongr
        _ = _ := by rw [← hκR]; ring
    have h4 : R * ‖f w‖ ≤ (1 + 3 * ε) * ‖w‖ := by
      rw [hfn w, ← mul_assoc]; gcongr
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 hp.le ?_
    have h5 : (1 + 3 * ε) * (1 + ε) < R * R := by rw [hR]; nlinarith
    have h6 : R * ‖f w‖ ^ 2 ≤ (1 + 3 * ε) * (R * (1 + ε)) := by
      calc _ = (R * ‖f w‖) * ‖f w‖ := by ring
        _ ≤ ((1 + 3 * ε) * ‖w‖) * ‖f w‖ := by gcongr
        _ = (1 + 3 * ε) * (‖w‖ * ‖f w‖) := by ring
        _ ≤ _ := by gcongr
    refine lt_of_mul_lt_mul_left (a := R) ?_ hp.le
    nlinarith
  have hFg : Good ε (fun z => f (h z)) := by
    refine ⟨hf.1.comp hhd (hhm R le_rfl), hf.2.1.comp hhi (hhm R le_rfl),
      fun z hz => hR3 (hFb hz), fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hf.2.2.2 hv
    obtain ⟨z, hz, e⟩ := hcov w hw (by
      rw [mem_ball_zero_iff] at hv hw
      exact mul_lt_mul'' hw hv (norm_nonneg _) (norm_nonneg _))
    exact ⟨z, hz, by beta_reduce; rw [e]⟩
  have hhm1 : MapsTo h (ball 0 (1 + ε)) (ball 0 R) := (hhm _ (by linarith)).mono_right hR1
  have e := hc _ _ _ hFg hf hhg hhm1 fun z _ => rfl
  rw [small_one hε hε' hc hFg (by rw [hh0, h0]) hFb (hFb.mono_left hR1),
    small_one hε hε' hc hhg hh0 (hhm R le_rfl) hhm1, mul_one] at e
  exact e.symm

lemma all_one (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hc : Rule ε c) {f : ℂ → ℂ} (hf : Good ε f) :
    c f = 1 := by
  have hp : 0 < 1 + 2 * ε := by positivity
  set R := 1 + 2 * ε with hR
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  obtain ⟨p, hpb, hfp⟩ := hf.2.2.2 (mem_ball_self (x := (0 : ℂ)) (by linarith : (0 : ℝ) < 1 + ε))
  set a : ℂ := p / R with ha
  have ha1 : ‖a‖ < 1 := by
    rw [mem_ball_zero_iff] at hpb; rw [ha, norm_div, hRn, div_lt_one hp]; exact hpb
  have hap : (R : ℂ) * a = p := by rw [ha]; field_simp
  set R' := 2 * R / (1 + ‖a‖) with hR'
  have hRR : R < R' := by rw [hR', lt_div_iff₀ (by positivity)]; nlinarith
  have hta : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * a‖ ≤ ‖a‖ := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) R', 1 + conj ((t : ℂ) * a) * (z / R) ≠ 0 := by
    intro t ht z hz
    apply mob_den
    rw [mem_ball_zero_iff, hR', lt_div_iff₀ (by positivity)] at hz
    rw [norm_div, hRn]
    calc _ ≤ ‖a‖ * (‖z‖ / R) := by gcongr; exact hta t ht
      _ < 1 := by
        rw [← mul_div_assoc, div_lt_one hp]
        nlinarith [norm_nonneg a, norm_nonneg z]
  let m : ℝ → ℂ → ℂ := fun t z => R * mob (t * a) (z / R)
  have hmd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (m t) (ball 0 R') := fun t ht => by
    have h1 : DifferentiableOn ℂ (mob (t * a)) {w | 1 + conj ((t : ℂ) * a) * w ≠ 0} :=
      mob_diffOn fun z hz => hz
    exact (h1.comp (t := {w | 1 + conj ((t : ℂ) * a) * w ≠ 0}) (f := fun z : ℂ => z / R)
      (by fun_prop) fun z hz => hden t ht z hz).const_mul _
  have hmi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (m t) (ball 0 R') := fun t ht x hx y hy hxy => by
    have h1 := mul_left_cancel₀ hRC hxy
    have h2 := congrArg (mob (-(t * a))) h1
    have hta1 := (hta t ht).trans_lt ha1
    rw [mob_inv hta1 (hden t ht x hx), mob_inv hta1 (hden t ht y hy)] at h2
    exact (div_left_inj' hRC).1 h2
  have mR : ∀ {z}, z ∈ ball (0 : ℂ) R → ‖z / (R : ℂ)‖ < 1 := fun {z} hz => by
    rw [mem_ball_zero_iff] at *; rw [norm_div, hRn, div_lt_one hp]; exact hz
  have mR' : ∀ {z : ℂ}, ‖z‖ < 1 → (R : ℂ) * z ∈ ball (0 : ℂ) R := fun {z} hz => by
    rw [mem_ball_zero_iff]; rw [norm_mul, hRn]; nlinarith
  have hmm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (m t) (ball 0 R) (ball 0 R) := fun t ht z hz =>
    mR' (mob_lt ((hta t ht).trans_lt ha1) (mR hz))
  have hms : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) R, ∃ z ∈ ball (0 : ℂ) R, m t z = w := by
    intro t ht w hw
    have h1 : ‖-((t : ℂ) * a)‖ < 1 := by rw [norm_neg]; exact (hta t ht).trans_lt ha1
    refine ⟨R * mob (-(t * a)) (w / R), mR' (mob_lt h1 (mR hw)), ?_⟩
    have h2 := mob_inv h1 (mob_den' h1 (mR hw))
    rw [neg_neg] at h2
    simp only [m]
    rw [mul_div_cancel_left₀ _ hRC, h2]; field_simp
  have hR3 : ball (0 : ℂ) R ⊆ ball 0 (1 + 3 * ε) := ball_subset_ball (by linarith)
  have hR1 : ball (0 : ℂ) (1 + ε) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hmg : ∀ t ∈ Icc (0 : ℝ) 1, Good ε (m t) := fun t ht =>
    ⟨(hmd t ht).mono (ball_subset_ball hRR.le), (hmi t ht).mono (ball_subset_ball hRR.le),
      fun z hz => hR3 (hmm t ht hz), fun w hw => hms t ht w (hR1 hw)⟩
  have hcont : ContinuousOn (fun q : ℝ × ℂ => m q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) := by
    simp only [m, mob]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) ?_ ?_)
    · have : Continuous fun q : ℝ × ℂ => conj ((q.1 : ℂ) * a) :=
        Complex.continuous_conj.comp (by fun_prop)
      exact (continuous_const.add (this.mul (by fun_prop))).continuousOn
    · rintro ⟨t, z⟩ ⟨ht, hz⟩
      exact hden t ht z (closedBall_subset_ball hRR hz)
  have key := path_one hε hε' hc hRR hmd hmi hmg hcont
  have e0 : m 0 = fun z => z := by
    funext z
    simp only [m, mob, Complex.ofReal_zero, zero_mul, map_zero, add_zero, div_one]
    field_simp
  rw [e0, cl_id hε hc] at key
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hFg : Good ε (fun z => f (m 1 z)) := by
    refine ⟨hf.1.comp (hmg 1 h1).1 (hmm 1 h1), hf.2.1.comp (hmg 1 h1).2.1 (hmm 1 h1),
      fun z hz => hf.2.2.1 (hmm 1 h1 hz), fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hf.2.2.2 hv
    obtain ⟨z, hz, e⟩ := hms 1 h1 w hw
    exact ⟨z, hz, by beta_reduce; rw [e]⟩
  have hF0 : f (m 1 0) = 0 := by
    have : m 1 0 = p := by simp [m, mob, hap]
    rw [this, hfp]
  have e := hc _ _ _ hFg hf (hmg 1 h1) ((hmm 1 h1).mono_left hR1) fun z _ => rfl
  rw [rough_zero hε hε' hc hFg hF0, ← key, mul_one] at e
  exact e.symm

end fin
end HenPf

namespace HenPf
open OMA.S_mo_401135

lemma disc_eq (ε : ℝ) : disc ε 1 = ball 0 (1 + ε) ∧ disc ε 2 = ball 0 (1 + 2 * ε) ∧
    disc ε 3 = ball 0 (1 + 3 * ε) := by
  simp [disc]

lemma isGen_iff {ε : ℝ} {f : ℂ → ℂ} :
    IsGenerator ε f ↔ Good ε f ∧ EqOn f 0 (disc ε 2)ᶜ := by
  obtain ⟨h1, h2, h3⟩ := disc_eq ε
  simp only [IsGenerator, Good, h1, h2, h3, and_assoc]

lemma isGen_ind {ε : ℝ} {f : ℂ → ℂ} (hf : Good ε f) :
    IsGenerator ε ((disc ε 2).indicator f) := by
  refine isGen_iff.2 ⟨good_congr hf ?_, fun z hz => indicator_of_notMem hz f⟩
  rw [← (disc_eq ε).2.1]
  exact fun z hz => indicator_of_mem hz f

open Classical in
/-- the class of a good map in the group -/
noncomputable def cl (ε : ℝ) (f : ℂ → ℂ) : HenriquesGroup ε :=
  if h : IsGenerator ε ((disc ε 2).indicator f) then PresentedGroup.of ⟨_, h⟩ else 1

lemma cl_rule {ε : ℝ} (hε : 0 < ε) : Rule ε (cl ε) := by
  intro F g h hF hg hh hm he
  obtain ⟨h1, h2, h3⟩ := disc_eq ε
  have hs : ball (0 : ℂ) (1 + ε) ⊆ ball 0 (1 + 2 * ε) := ball_subset_ball (by linarith)
  have hi : ∀ (u : ℂ → ℂ), ∀ z ∈ ball (0 : ℂ) (1 + 2 * ε), (disc ε 2).indicator u z = u z :=
    fun u z hz => indicator_of_mem (by rwa [h2]) u
  rw [cl, cl, cl, dif_pos (isGen_ind hF), dif_pos (isGen_ind hg), dif_pos (isGen_ind hh)]
  have hr : (FreeGroup.of (⟨_, isGen_ind hF⟩ : Generator ε))⁻¹ *
      (FreeGroup.of (⟨_, isGen_ind hg⟩ : Generator ε) *
        FreeGroup.of (⟨_, isGen_ind hh⟩ : Generator ε)) ∈ relators ε := by
    refine ⟨_, _, _, ?_, ?_, rfl⟩
    · intro z hz
      rw [h1] at hz
      change (disc ε 2).indicator h z ∈ disc ε 2
      rw [hi h z (hs hz), h2]; exact hm hz
    · rw [h1]
      intro z hz
      simp only [Function.comp]
      rw [hi F z (hs hz), hi h z (hs hz), hi g _ (hm hz)]
      exact he hz
  have h4 := PresentedGroup.one_of_mem hr
  rw [map_mul, map_inv, map_mul] at h4
  exact inv_mul_eq_one.1 h4

theorem group_trivial : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ x : HenriquesGroup ε, x = 1 := by
  refine ⟨1 / 4, by norm_num, fun ε hε hε' x => ?_⟩
  have key : MonoidHom.id (HenriquesGroup ε) = 1 := by
    apply PresentedGroup.ext
    rintro ⟨f, hf⟩
    have hg := isGen_iff.1 hf
    have h1 : (disc ε 2).indicator f = f := by
      funext z
      by_cases hz : z ∈ disc ε 2
      · exact indicator_of_mem hz f
      · rw [indicator_of_notMem hz]; exact (hg.2 hz).symm
    have h2 := all_one hε hε'.le (cl_rule hε) hg.1
    have h3 : cl ε f = PresentedGroup.of ⟨f, hf⟩ := by
      rw [cl, dif_pos (isGen_ind hg.1)]
      congr 2
    rw [h3] at h2
    exact h2
  exact DFunLike.congr_fun key x

end HenPf

theorem OMA.solution : type_of% @OMA.S_mo_401135.main := HenPf.group_trivial
