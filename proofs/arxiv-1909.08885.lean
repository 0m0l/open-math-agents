import OMAStatements.S_arxiv_1909_08885
import Mathlib

open OMA.S_arxiv_1909_08885

namespace OMA.P1909

lemma rpow_d {a a' x β : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f a' x) (hfx : f x = a) (ha : 0 < a) :
    HasDerivAt (fun y => f y ^ (-β)) (-β * a ^ (-β) / a * a') x := by
  have h := hf.rpow_const (p := -β) (Or.inl (by rw [hfx]; exact ha.ne'))
  convert h using 1
  rw [hfx, Real.rpow_sub_one ha.ne']
  ring

/-- First derivative of `a(x)^(-β) φ(b(x))`. -/
lemma first {β : ℝ} {φ φ1 a a' b b' : ℝ → ℝ} {x : ℝ}
    (hφ : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ1 z) z)
    (ha : HasDerivAt a (a' x) x) (hb : HasDerivAt b (b' x) x)
    (hapos : 0 < a x) (hbI : b x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => a y ^ (-β) * φ (b y))
      (-β * a x ^ (-β) / a x * a' x * φ (b x) + a x ^ (-β) * (φ1 (b x) * b' x)) x := by
  have h1 := rpow_d (β := β) ha rfl hapos
  have h2 : HasDerivAt (fun y => φ (b y)) (φ1 (b x) * b' x) x :=
    (hφ (b x) hbI).comp x hb
  exact h1.mul h2

lemma second {β : ℝ} {φ φ1 φ2 a a' a'' b b' b'' : ℝ → ℝ} {x : ℝ}
    (hφ : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ1 z) z)
    (hφ1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ1 (φ2 z) z)
    (ha : HasDerivAt a (a' x) x) (ha' : HasDerivAt a' (a'' x) x)
    (hb : HasDerivAt b (b' x) x) (hb' : HasDerivAt b' (b'' x) x)
    (hapos : 0 < a x) (hbI : b x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => -β * a y ^ (-β) / a y * a' y * φ (b y) + a y ^ (-β) * (φ1 (b y) * b' y))
      (-β * ((-β * a x ^ (-β) / a x * a' x) * a x - a x ^ (-β) * a' x) / (a x) ^ 2 * a' x
          * φ (b x)
        + -β * a x ^ (-β) / a x * a'' x * φ (b x)
        + -β * a x ^ (-β) / a x * a' x * (φ1 (b x) * b' x)
        + (-β * a x ^ (-β) / a x * a' x) * (φ1 (b x) * b' x)
        + a x ^ (-β) * (φ2 (b x) * b' x * b' x + φ1 (b x) * b'' x)) x := by
  have hP := rpow_d (β := β) ha rfl hapos
  have hφb : HasDerivAt (fun y => φ (b y)) (φ1 (b x) * b' x) x := (hφ (b x) hbI).comp x hb
  have hφ1b : HasDerivAt (fun y => φ1 (b y)) (φ2 (b x) * b' x) x := (hφ1 (b x) hbI).comp x hb
  have hQ := (hP.div ha hapos.ne')
  have T1 := (((hQ.const_mul (-β)).mul ha').mul hφb)
  have T2 := hP.mul (hφ1b.mul hb')
  have T := (T1.add T2).congr_of_eventuallyEq (f₁ := fun y =>
      -β * a y ^ (-β) / a y * a' y * φ (b y) + a y ^ (-β) * (φ1 (b y) * b' y))
    (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]; ring)
  refine T.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  ring


lemma key (n : ℕ) (A ρ β lam : ℝ) (φ φ1 φ2 : ℝ → ℝ)
    (hφ : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ1 z) z)
    (hφ1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ1 (φ2 z) z)
    (t r : ℝ) (hr : 0 < r) (hrt : r < t + lam) :
    deriv (fun s => deriv (fun s' => Phi β lam φ s' r) s) t
          - A / r * deriv (fun s => Phi β lam φ s r) t
          - deriv (fun s => deriv (fun s' => Phi β lam φ t s') s) r
          - ((n : ℝ) - 1 + 2 * ρ) / r * deriv (fun s => Phi β lam φ t s) r
      = -2 * (t + r + lam) ^ (-β) / (r * (t + r + lam)) *
        (2 * r / (t + r + lam) * (1 - 2 * r / (t + r + lam)) * φ2 (2 * r / (t + r + lam))
          + (((n : ℝ) - 1 + 2 * ρ) - (((n : ℝ) + A - 1 + 2 * ρ) / 2 + β + 1)
              * (2 * r / (t + r + lam))) * φ1 (2 * r / (t + r + lam))
          - ((n : ℝ) + A - 1 + 2 * ρ) / 2 * β * φ (2 * r / (t + r + lam))) := by
  -- t-direction data
  have hbI : ∀ s r : ℝ, 0 < r → r < s + lam → 2 * r / (s + r + lam) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s r hr h
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  have hu_t : ∀ s : ℝ, HasDerivAt (fun s => s + r + lam) ((fun _ => (1 : ℝ)) s) s := fun s =>
    ((hasDerivAt_id s).add_const r).add_const lam
  have hu'_t : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ => (0 : ℝ)) s) s := fun s =>
    hasDerivAt_const s 1
  have hb_t : ∀ s : ℝ, r < s + lam → HasDerivAt (fun s => 2 * r / (s + r + lam))
      ((fun s => -(2 * r) / (s + r + lam) ^ 2) s) s := by
    intro s hs
    have h := (hasDerivAt_const s (2 * r)).div (hu_t s) (by linarith : s + r + lam ≠ 0)
    refine h.congr_deriv ?_
    simp only; ring
  have hb'_t : ∀ s : ℝ, r < s + lam → HasDerivAt (fun s => -(2 * r) / (s + r + lam) ^ 2)
      ((fun s => 4 * r / (s + r + lam) ^ 3) s) s := by
    intro s hs
    have hne : s + r + lam ≠ 0 := by linarith
    have h := (hasDerivAt_const s (-(2 * r))).div ((hu_t s).pow 2) (pow_ne_zero 2 hne)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]; field_simp; ring
  -- r-direction data
  have hu_r : ∀ s : ℝ, HasDerivAt (fun s => t + s + lam) ((fun _ => (1 : ℝ)) s) s := fun s =>
    ((hasDerivAt_id s).const_add t).add_const lam
  have hb_r : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => 2 * s / (t + s + lam))
      ((fun s => 2 * (t + lam) / (t + s + lam) ^ 2) s) s := by
    intro s hs
    have h := ((hasDerivAt_id s).const_mul 2).div (hu_r s) (by linarith : t + s + lam ≠ 0)
    refine h.congr_deriv ?_
    simp only [id]; ring
  have hb'_r : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => 2 * (t + lam) / (t + s + lam) ^ 2)
      ((fun s => -(4 * (t + lam)) / (t + s + lam) ^ 3) s) s := by
    intro s hs
    have hne : t + s + lam ≠ 0 := by linarith
    have h := (hasDerivAt_const s (2 * (t + lam))).div ((hu_r s).pow 2) (pow_ne_zero 2 hne)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply]; field_simp; ring
  have hbI_r : ∀ s : ℝ, 0 < s → s < t + lam → 2 * s / (t + s + lam) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro s hs h
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  -- first derivatives
  have F_t : ∀ s : ℝ, r < s + lam → HasDerivAt (fun s => Phi β lam φ s r)
      (-β * (s + r + lam) ^ (-β) / (s + r + lam) * 1 * φ (2 * r / (s + r + lam))
        + (s + r + lam) ^ (-β) * (φ1 (2 * r / (s + r + lam)) * (-(2 * r) / (s + r + lam) ^ 2))) s :=
    fun s hs => first (a := fun s => s + r + lam) (a' := fun _ => (1 : ℝ))
      (b := fun s => 2 * r / (s + r + lam)) (b' := fun s => -(2 * r) / (s + r + lam) ^ 2)
      hφ (hu_t s) (hb_t s hs) (by show (0:ℝ) < _ + _ + _; linarith) (hbI s r hr hs)
  have F_r : ∀ s : ℝ, 0 < s → s < t + lam → HasDerivAt (fun s => Phi β lam φ t s)
      (-β * (t + s + lam) ^ (-β) / (t + s + lam) * 1 * φ (2 * s / (t + s + lam))
        + (t + s + lam) ^ (-β) * (φ1 (2 * s / (t + s + lam)) * (2 * (t + lam) / (t + s + lam) ^ 2))) s :=
    fun s hs hs' => first (a := fun s => t + s + lam) (a' := fun _ => (1 : ℝ))
      (b := fun s => 2 * s / (t + s + lam)) (b' := fun s => 2 * (t + lam) / (t + s + lam) ^ 2)
      hφ (hu_r s) (hb_r s hs) (by show (0:ℝ) < _ + _ + _; linarith) (hbI_r s hs hs')
  have S_t := second (a := fun s => s + r + lam) (a' := fun _ => (1 : ℝ)) (a'' := fun _ => (0 : ℝ))
      (b := fun s => 2 * r / (s + r + lam)) (b' := fun s => -(2 * r) / (s + r + lam) ^ 2)
      (b'' := fun s => 4 * r / (s + r + lam) ^ 3) (β := β)
      hφ hφ1 (hu_t t) (hu'_t t) (hb_t t hrt) (hb'_t t hrt) (by show (0:ℝ) < _ + _ + _; linarith) (hbI t r hr hrt)
  have S_r := second (a := fun s => t + s + lam) (a' := fun _ => (1 : ℝ)) (a'' := fun _ => (0 : ℝ))
      (b := fun s => 2 * s / (t + s + lam)) (b' := fun s => 2 * (t + lam) / (t + s + lam) ^ 2)
      (b'' := fun s => -(4 * (t + lam)) / (t + s + lam) ^ 3) (β := β)
      hφ hφ1 (hu_r r) (hu'_t r) (hb_r r hr) (hb'_r r hr) (by show (0:ℝ) < _ + _ + _; linarith)
      (hbI_r r hr hrt)
  have ev_t : (fun s => deriv (fun s' => Phi β lam φ s' r) s) =ᶠ[nhds t]
      (fun s => -β * (s + r + lam) ^ (-β) / (s + r + lam) * 1 * φ (2 * r / (s + r + lam))
        + (s + r + lam) ^ (-β) * (φ1 (2 * r / (s + r + lam)) * (-(2 * r) / (s + r + lam) ^ 2))) := by
    filter_upwards [Ioi_mem_nhds (show r - lam < t by linarith)] with s hs
    exact (F_t s (by simp only [Set.mem_Ioi] at hs; linarith)).deriv
  have ev_r : (fun s => deriv (fun s' => Phi β lam φ t s') s) =ᶠ[nhds r]
      (fun s => -β * (t + s + lam) ^ (-β) / (t + s + lam) * 1 * φ (2 * s / (t + s + lam))
        + (t + s + lam) ^ (-β) * (φ1 (2 * s / (t + s + lam)) * (2 * (t + lam) / (t + s + lam) ^ 2))) := by
    filter_upwards [Ioo_mem_nhds hr hrt] with s hs
    exact (F_r s hs.1 hs.2).deriv
  rw [ev_t.deriv_eq, ev_r.deriv_eq, S_t.deriv, S_r.deriv, (F_t t hrt).deriv, (F_r r hr hrt).deriv]
  have hu : 0 < t + r + lam := by linarith
  generalize (t + r + lam) ^ (-β) = P
  field_simp
  ring

end OMA.P1909

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08885.main := by
  intro n A ρ β lam φ φ1 φ2 hlam hφ hφ1
  constructor
  · intro H z hz
    obtain ⟨hz0, hz1⟩ := hz
    have ht : 0 < (lam + 1) * (2 - z) - lam := by nlinarith
    have hr : 0 < z * (lam + 1) := by positivity
    have hrt : z * (lam + 1) < (lam + 1) * (2 - z) - lam + lam := by nlinarith
    have h := H _ _ ht hr hrt
    rw [OMA.P1909.key n A ρ β lam φ φ1 φ2 hφ hφ1 _ _ hr hrt] at h
    have hu : (lam + 1) * (2 - z) - lam + z * (lam + 1) + lam = 2 * (lam + 1) := by ring
    have hz' : 2 * (z * (lam + 1)) / ((lam + 1) * (2 - z) - lam + z * (lam + 1) + lam) = z := by
      rw [hu]; field_simp
    rw [hz', hu] at h
    have hP : 0 < (2 * (lam + 1)) ^ (-β) := Real.rpow_pos_of_pos (by linarith) _
    have hne : -2 * (2 * (lam + 1)) ^ (-β) / (z * (lam + 1) * (2 * (lam + 1))) ≠ 0 := by
      apply div_ne_zero
      · nlinarith
      · positivity
    exact (mul_eq_zero.mp h).resolve_left hne
  · intro H t r ht hr hrt
    rw [OMA.P1909.key n A ρ β lam φ φ1 φ2 hφ hφ1 t r hr hrt]
    have hI : 2 * r / (t + r + lam) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (by linarith) (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]; linarith
    rw [H _ hI, mul_zero]
