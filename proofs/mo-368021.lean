import OMAStatements.S_mo_368021

open OMA.S_mo_368021
open Set Filter
open scoped Topology Asymptotics

namespace OMA.P_mo_368021

lemma loc {U : Set ℝ} (hu : IsOpen U) {f F : ℝ → ℝ} {a t : ℝ}
    (ht : t ∈ U) (h : HasDerivAt F a t) (he : ∀ z ∈ U, f z = F z) :
    HasDerivAt f a t :=
  h.congr_of_eventuallyEq (by filter_upwards [hu.mem_nhds ht] with z hz; exact he z hz)

lemma quad {U : Set ℝ} (hu : IsOpen U) {f : ℝ → ℝ} {t a : ℝ}
    (ht : t ∈ U) (h : ∀ z ∈ U, HasDerivAt f (deriv f z) z)
    (h0 : deriv f t = 0) (h1 : HasDerivAt (deriv f) a t) :
    (fun z => f z - (f t + a / 2 * (z-t)^2)) =o[𝓝 t] (fun z => (z-t)^2) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hu t ht
  have htB : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  have hn : 𝓝[Metric.ball t r] t = 𝓝 t :=
    Metric.isOpen_ball.nhdsWithin_eq htB
  have hh : (fun z => deriv f z - a * (z-t)) =o[𝓝 t] (fun z => (z-t)^1) := by
    simpa [h0, smul_eq_mul, mul_comm] using h1.isLittleO
  have hh' : (fun z => deriv f z - a * (z-t)) =o[𝓝[Metric.ball t r] t] (fun z => (z-t)^1) := by rwa [hn]
  have hq := (convex_ball t r).isLittleO_pow_succ_real htB
    (f := fun z => f z - a / 2 * (z-t)^2) (f' := fun z => deriv f z - a * (z-t))
    (fun z hz => (show HasDerivAt (fun w => f w - a / 2 * (w-t)^2) (deriv f z - a * (z-t)) z from by
      convert (h z (hsub hz)).sub (((hasDerivAt_id z).sub_const t).pow 2 |>.const_mul (a/2)) using 1 <;> first | rfl | (try simp <;> ring)).hasDerivWithinAt) hh'
  rw [hn] at hq
  refine hq.congr_left ?_
  intro z
  ring

lemma sign_five (k g x y : ℝ) (hk : 0 < k) (hg : 0 < g) (hx : 0 < x)
    (hy : 0 < y) (hd : x < g) (he : x*y = (k+g)*(g-x)) :
    -x*y^3 + 4*k*x*y*(g-x) - (k+g)*x*y^2 - (k+g)*k*(g-x)^2 < 0 := by
  have h₁ : 3*k*x < (k+g)^2 := by nlinarith [sq_nonneg (k-g), mul_pos hk (sub_pos.mpr hd), mul_pos hk hg]
  have h₂ := mul_lt_mul_of_pos_right h₁ hy
  have h₃ : 3*k*(g-x) < (k+g)*y := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ k+g from by positivity)
    nlinarith [show (k+g)*(3*k*(g-x)) = 3*k*(x*y) by rw [he]; ring]
  have h₄ : 3*k*(g-x)-y^2-(k+g)*y < 0 := by nlinarith [sq_nonneg y]
  have h₅ := mul_neg_of_pos_of_neg (mul_pos (show 0 < k+g by positivity) (sub_pos.mpr hd)) h₄
  calc
    _ = (k+g)*(g-x)*(3*k*(g-x)-y^2-(k+g)*y) := by
      linear_combination (-y^2+4*k*(g-x)-(k+g)*y)*he
    _ < 0 := h₅

end OMA.P_mo_368021

open OMA.P_mo_368021

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_368021.main := by
  intro U hu hc b k g M hb hk hg S E I R H h0 hs0 he0 hi0 hr0
  have hS : ∀ z ∈ U, HasDerivAt S (-b*S z*I z) z := fun z hz => (H z hz).1
  have hE : ∀ z ∈ U, HasDerivAt E (b*S z*I z-k*E z) z := fun z hz => (H z hz).2.1
  have hI : ∀ z ∈ U, HasDerivAt I (k*E z-g*I z) z := fun z hz => (H z hz).2.2.1
  have hR : ∀ z ∈ U, HasDerivAt R (g*I z) z := fun z hz => (H z hz).2.2.2
  have hmass : ∀ z ∈ U, HasDerivAt (fun w => S w + E w + I w + R w) 0 z := by
    intro z hz
    convert (((hS z hz).add (hE z hz)).add (hI z hz)).add (hR z hz) using 1 <;> first | rfl | (funext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) | ring
  have hm : ∀ z ∈ U, S z+E z+I z+R z = M := by
    refine hu.eqOn_of_deriv_eq hc (fun z hz => (hmass z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (c := M)) ?_ h0 ?_
    · intro z hz
      rw [(hmass z hz).deriv, deriv_const]
    · simp [hs0, he0, hi0, hr0]
  have hp : ∀ z ∈ U, HasDerivAt (fun w => S w * Real.exp ((b/g)*R w)) 0 z := by
    intro z hz
    convert (hS z hz).mul (((hR z hz).const_mul (b/g)).exp) using 1 <;> first | rfl | (field_simp [hg.ne']; ring) | (funext u; simp [Pi.mul_apply])
  have hp' : ∀ z ∈ U, S z * Real.exp ((b/g)*R z) = M-1 := by
    refine hu.eqOn_of_deriv_eq hc (fun z hz => (hp z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (c := M-1)) ?_ h0 ?_
    · intro z hz
      rw [(hp z hz).deriv, deriv_const]
    · simp [hs0, hr0]
  let J := deriv I
  let A := deriv J
  let C := deriv A
  let D := deriv C
  let T := deriv S
  let V := deriv T
  have j : ∀ z ∈ U, J z = k*E z-g*I z := fun z hz => (hI z hz).deriv
  have s : ∀ z ∈ U, T z = -b*S z*I z := fun z hz => (hS z hz).deriv
  have i' : ∀ z ∈ U, HasDerivAt I (J z) z := fun z hz => (hI z hz).congr_deriv (j z hz).symm
  have s' : ∀ z ∈ U, HasDerivAt S (T z) z := fun z hz => (hS z hz).congr_deriv (s z hz).symm
  have hj : ∀ z ∈ U, HasDerivAt J (k*(b*S z-g)*I z-(k+g)*J z) z := by
    intro z hz
    apply loc hu hz _ j
    convert ((hE z hz).const_mul k).sub ((i' z hz).const_mul g) using 1 <;> first | rfl | (rw [j z hz]; ring) | (funext u; simp [Pi.sub_apply])
  have a : ∀ z ∈ U, A z = k*(b*S z-g)*I z-(k+g)*J z := fun z hz => (hj z hz).deriv
  have j' : ∀ z ∈ U, HasDerivAt J (A z) z := fun z hz => (hj z hz).congr_deriv (a z hz).symm
  have hv : ∀ z ∈ U, HasDerivAt T (-b*(T z*I z+S z*J z)) z := by
    intro z hz
    apply loc hu hz _ s
    convert ((s' z hz).mul (i' z hz)).const_mul (-b) using 1 <;> first | rfl | (funext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) | ring
  have v : ∀ z ∈ U, V z = -b*(T z*I z+S z*J z) := fun z hz => (hv z hz).deriv
  have t' : ∀ z ∈ U, HasDerivAt T (V z) z := fun z hz => (hv z hz).congr_deriv (v z hz).symm
  have w : ∀ z ∈ U, HasDerivAt V (-b*(V z*I z+2*T z*J z+S z*A z)) z := by
    intro z hz
    apply loc hu hz _ v
    convert (((t' z hz).mul (i' z hz)).add ((s' z hz).mul (j' z hz))).const_mul (-b) using 1 <;> first | rfl | (funext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) | ring
  have hC : ∀ z ∈ U, HasDerivAt A (k*b*T z*I z+k*(b*S z-g)*J z-(k+g)*A z) z := by
    intro z hz
    apply loc hu hz _ a
    convert (((((s' z hz).const_mul b).sub_const g).mul (i' z hz)).const_mul k).sub ((j' z hz).const_mul (k+g)) using 1 <;> first | rfl | (funext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) | ring
  have c : ∀ z ∈ U, C z = k*b*T z*I z+k*(b*S z-g)*J z-(k+g)*A z := fun z hz => (hC z hz).deriv
  have a' : ∀ z ∈ U, HasDerivAt A (C z) z := fun z hz => (hC z hz).congr_deriv (c z hz).symm
  have hD : ∀ z ∈ U, HasDerivAt C (k*b*(V z*I z+2*T z*J z)+k*(b*S z-g)*A z-(k+g)*C z) z := by
    intro z hz
    apply loc hu hz _ c
    convert ((((t' z hz).mul (i' z hz)).const_mul (k*b)).add
      (((((s' z hz).const_mul b).sub_const g).mul (j' z hz)).const_mul k)).sub ((a' z hz).const_mul (k+g)) using 1 <;> first | rfl | (funext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) | ring
  have d : ∀ z ∈ U, D z = k*b*(V z*I z+2*T z*J z)+k*(b*S z-g)*A z-(k+g)*C z := fun z hz => (hD z hz).deriv
  have c' : ∀ z ∈ U, HasDerivAt C (D z) z := fun z hz => (hD z hz).congr_deriv (d z hz).symm
  constructor
  · refine ⟨by rw [(hR 0 h0).deriv, hi0, mul_one], ?_⟩
    intro z hz
    have hsz : S z = (M-1)*Real.exp (-(b/g)*R z) := by
      rw [← hp' z hz, mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    have hr : deriv R z = g*I z := (hR z hz).deriv
    have hrr : deriv (deriv R) z = g*J z :=
      (loc hu hz ((i' z hz).const_mul g) (fun u hu' => (hR u hu').deriv)).deriv
    refine ⟨hsz, ?_, ?_, ?_⟩
    · rw [hrr, hr, ← hsz, j z hz]; linear_combination k*g*(hm z hz)
    · rw [hr]; field_simp
    · rw [hrr]; change J z = 0 ↔ g*J z = 0
      simp [hg.ne']
  · intro z hz hsz hiz hjz hbg
    change J z = 0 at hjz
    have az : A z = curvature b k g (S z) (I z) := by rw [a z hz, hjz]; simp [curvature]
    have cz : C z = cubic b k g (S z) (I z) := by rw [c z hz, hjz, s z hz, az]; unfold cubic; ring
    refine ⟨az, cz, ?_, quad hu hz i' hjz (by rw [← az]; exact j' z hz)⟩
    intro hcz
    change C z = 0 at hcz
    change deriv D z < 0
    have hrel : (b*S z)*(b*I z) = (k+g)*(g-b*S z) := by
      have hh := cz
      rw [hcz] at hh
      unfold cubic curvature at hh
      apply (mul_right_inj' (show k*I z ≠ 0 by positivity)).mp
      linear_combination hh
    have hsg := sign_five k g (b*S z) (b*I z) hk hg (by positivity) (by positivity) hbg hrel
    have hend := mul_neg_of_pos_of_neg (show 0 < k*I z by positivity) hsg
    have h5 : HasDerivAt D (k*b*((-b*(V z*I z+2*T z*J z+S z*A z))*I z+3*V z*J z+3*T z*A z)+k*(b*S z-g)*C z-(k+g)*D z) z := by
      apply loc hu hz _ d
      convert (((((w z hz).mul (i' z hz)).add (((t' z hz).mul (j' z hz)).const_mul 2)).const_mul (k*b)).add
        (((((s' z hz).const_mul b).sub_const g).mul (a' z hz)).const_mul k)).sub ((c' z hz).const_mul (k+g)) using 1 <;> first | rfl | (funext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring) | ring
    rw [h5.deriv, d z hz, v z hz, s z hz, az, hjz, hcz]
    unfold curvature
    calc
      _ = k*I z * (-(b*S z)*(b*I z)^3 + 4*k*(b*S z)*(b*I z)*(g-b*S z) - (k+g)*(b*S z)*(b*I z)^2 - (k+g)*k*(g-b*S z)^2) := by ring
      _ < 0 := hend
