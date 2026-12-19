/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit b93a1902a44895c00139ccd4618b22b62e3dcff4).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-425639.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_425639

open BigOperators
namespace OMA.M425639
section
variable {G : Type*} [Fintype G]

def pairing (a b : G → ℝ) : ℝ := ∑ g, a g * b g

theorem pairing_comm (a b : G → ℝ) : pairing a b = pairing b a := by
  simp only [pairing, mul_comm]

theorem pairing_add_left (a b c : G → ℝ) :
    pairing (fun g => a g + b g) c = pairing a c + pairing b c := by
  simp only [pairing, add_mul, Finset.sum_add_distrib]

theorem pairing_add_right (a b c : G → ℝ) :
    pairing a (fun g => b g + c g) = pairing a b + pairing a c := by
  simp only [pairing, mul_add, Finset.sum_add_distrib]
end

variable {G : Type*} [Group G] [Fintype G]

def cv (a b : G → ℝ) (g : G) : ℝ := ∑ h, a h * b (h⁻¹ * g)

def tri (f : G → G → G → ℝ) : ℝ := ∑ g, ∑ h, f g h (g * h)⁻¹

def bp (a b : G → ℝ) (g : G) : ℝ := cv a b g + a g * b g

theorem cv_assoc (a b c : G → ℝ) : cv (cv a b) c = cv a (cv b c) := by
  ext g
  simp only [cv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Equiv.sum_comp (Equiv.mulLeft k) (fun h => a k * b (k⁻¹ * h) * c (h⁻¹ * g))]
  simp [mul_assoc]

theorem cv_comm (a b : G → ℝ) (ha : ∀ g g', IsConj g g' → a g = a g') : cv a b = cv b a := by
  ext g
  unfold cv
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft g)
  rw [← e.sum_comp (fun h => a h * b (h⁻¹ * g))]
  apply Finset.sum_congr rfl
  intro h hh
  have hc : a (g * h⁻¹) = a (h⁻¹ * g) := ha _ _ ⟨⟨g⁻¹, g, by simp, by simp⟩, by
    change g⁻¹ * (g * h⁻¹) = (h⁻¹ * g) * g⁻¹
    simp [← mul_assoc]⟩
  simp [e, mul_assoc, hc, mul_comm (b h)]

theorem cv_inv (a b : G → ℝ) (ha : ∀ g, a g = a g⁻¹) (hb : ∀ g, b g = b g⁻¹) (g : G) :
    cv a b g = cv b a g⁻¹ := by
  unfold cv
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => a h * b (h⁻¹ * g))]
  apply Finset.sum_congr rfl
  intro h hh
  change a (g * h) * b ((g * h)⁻¹ * g) = b h * a (h⁻¹ * g⁻¹)
  rw [ha (g * h)]
  simp [mul_inv_rev, mul_assoc, ← hb h, mul_comm]

theorem tri_rot (f : G → G → G → ℝ) : tri (fun g h k => f h k g) = tri f := by
  unfold tri
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  let e : G ≃ G := (Equiv.mulLeft h).trans (Equiv.inv G)
  rw [← e.sum_comp (fun g => f h (g * h)⁻¹ g)]
  simp [e, mul_assoc, mul_inv_rev]

theorem tri_rot2 (f : G → G → G → ℝ) : tri (fun g h k => f k g h) = tri f :=
  (tri_rot (fun g h k => f h k g)).trans (tri_rot f)

theorem pair_cv (a b c : G → ℝ) (ha : ∀ g, a g = a g⁻¹) :
    pairing a (cv b c) = tri (fun g h k => a g * (b h * c k)) := by
  unfold pairing cv tri
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => a g * ∑ h, b h * c (h⁻¹ * g))]
  simp [← ha, Finset.mul_sum, mul_inv_rev]

theorem cv_at_one (a b : G → ℝ) (hb : ∀ g, b g = b g⁻¹) :
    cv a b 1 = pairing a b := by
  simp [cv, pairing, ← hb]

theorem conv_pairs (a b : G → ℝ) (ha : ∀ g, a g = a g⁻¹) (hb : ∀ g, b g = b g⁻¹)
    (hc : ∀ g g', IsConj g g' → a g = a g') :
    pairing (cv a a) (cv b b) = pairing (cv a b) (cv a b) := by
  rw [← cv_at_one _ _ (cv_inv b b hb hb), ← cv_at_one _ _ (fun g => by
    rw [cv_inv a b ha hb g, ← cv_comm a b hc])]
  have eq : cv (cv a a) (cv b b) = cv (cv a b) (cv a b) := calc
    cv (cv a a) (cv b b) = cv a (cv (cv a b) b) := by rw [cv_assoc, cv_assoc a b b]
    _ = cv a (cv b (cv a b)) := by
      conv_lhs => rw [cv_comm a b hc, cv_assoc b a b]
    _ = cv (cv a b) (cv a b) := (cv_assoc a b (cv a b)).symm
  rw [eq]

theorem tri_add (f j : G → G → G → ℝ) :
    tri (fun g h k => f g h k + j g h k) = tri f + tri j := by
  simp [tri, Finset.sum_add_distrib]

theorem tri_sub (f j : G → G → G → ℝ) :
    tri (fun g h k => f g h k - j g h k) = tri f - tri j := by
  simp [tri, Finset.sum_sub_distrib]

theorem tri_mul (r : ℝ) (f : G → G → G → ℝ) :
    tri (fun g h k => r * f g h k) = r * tri f := by
  simp [tri, Finset.mul_sum]

def wedge (a b : G → ℝ) (g h : G) : ℝ := a g * b h - b g * a h

theorem wedge_bound (a b : G → ℝ) :
    tri (fun g h k => wedge a b g h * wedge a b g k) ≤
      pairing a a * pairing b b - pairing a b ^ 2 := by
  let w := wedge a b
  let f : G → G → G → ℝ := fun g h k => w g h * w g k
  let s : G → G → G → ℝ := fun g h _ => w g h ^ 2
  have heq : tri s + tri (fun g h k => s h k g) + tri (fun g h k => s k g h) -
      2 * (tri f + tri (fun g h k => f h k g) + tri (fun g h k => f k g h)) =
        tri (fun g h k => (w g h + w h k + w k g)^2) := by
    simp only [← tri_mul, ← tri_sub, ← tri_add]
    congr 1
    funext g h k
    dsimp [s, f, w, wedge]
    ring
  rw [tri_rot s, tri_rot2 s, tri_rot f, tri_rot2 f] at heq
  have hn : 0 ≤ tri (fun g h k => (w g h + w h k + w k g)^2) := by
    exact Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ => sq_nonneg _
  have hs : tri s = 2 * (pairing a a * pairing b b - pairing a b ^ 2) := by
    have hex (g h : G) : w g h ^ 2 =
        (a g * a g) * (b h * b h) + (b g * b g) * (a h * a h) -
          2 * ((a g * b g) * (a h * b h)) := by
      dsimp [w, wedge]
      ring
    simp only [s, tri, hex, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp only [← Finset.sum_mul, pairing]
    ring
  change tri f ≤ _
  linarith

theorem bp_bound (a b : G → ℝ) (ha : ∀ g, a g = a g⁻¹) (hb : ∀ g, b g = b g⁻¹)
    (hc : ∀ g g', IsConj g g' → a g = a g') :
    pairing (bp a a) (bp b b) - pairing (bp a b) (bp a b) ≤
      pairing a a * pairing b b - pairing a b ^ 2 := by
  have hpoint : pairing (fun g => a g * a g) (fun g => b g * b g) =
      pairing (fun g => a g * b g) (fun g => a g * b g) := by
    apply Finset.sum_congr rfl
    intro g hg
    ring
  have h₁ : pairing (cv a a) (fun g => b g * b g) =
      tri (fun g h k => (b g * b g) * (a h * a k)) := by
    rw [pairing_comm]
    exact pair_cv _ _ _ (fun g => by rw [← hb g])
  have h₂ : pairing (fun g => a g * a g) (cv b b) =
      tri (fun g h k => (a g * a g) * (b h * b k)) :=
    pair_cv _ _ _ (fun g => by rw [← ha g])
  have h₃ : pairing (cv a b) (fun g => a g * b g) =
      tri (fun g h k => (a g * b g) * (b h * a k)) := by
    rw [pairing_comm, cv_comm a b hc]
    exact pair_cv _ _ _ (fun g => by rw [← ha g, ← hb g])
  have h₄ : pairing (fun g => a g * b g) (cv a b) =
      tri (fun g h k => (a g * b g) * (a h * b k)) :=
    pair_cv _ _ _ (fun g => by rw [← ha g, ← hb g])
  have hcross : pairing (bp a a) (bp b b) - pairing (bp a b) (bp a b) =
      tri (fun g h k => wedge a b g h * wedge a b g k) := calc
    _ = pairing (cv a a) (fun g => b g * b g) + pairing (fun g => a g * a g) (cv b b) -
        pairing (cv a b) (fun g => a g * b g) - pairing (fun g => a g * b g) (cv a b) := by
      unfold bp
      simp only [pairing_add_left, pairing_add_right, conv_pairs a b ha hb hc, hpoint]
      ring
    _ = _ := by
      rw [h₁, h₂, h₃, h₄]
      simp only [← tri_add, ← tri_sub]
      congr 1
      funext g h k
      unfold wedge
      ring
  rw [hcross]
  exact wedge_bound a b

theorem pair_bp (a b : G → ℝ) (ha : ∀ g, a g = a g⁻¹) (hb : ∀ g, b g = b g⁻¹) :
    pairing a (bp b b) = pairing b (bp a b) := by
  unfold bp
  simp only [pairing_add_right, pair_cv _ _ _ ha, pair_cv _ _ _ hb]
  have hr : tri (fun g h k => b g * (a h * b k)) = tri (fun g h k => a g * (b h * b k)) := calc
    _ = tri (fun g h k => a h * (b k * b g)) := by
      congr 1
      funext g h k
      ring
    _ = _ := tri_rot _
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  ring

end OMA.M425639

open OMA.M425639 in
theorem OMA.solution : type_of% @OMA.S_mo_425639.main := by
  classical
  intro G _ _ x hx g
  obtain ⟨h0, hi, hc, hq⟩ := hx
  let a : G → ℝ := fun t => (x t).re
  let b : G → ℝ := fun t => (x t).im
  have ha (t : G) : a t = a t⁻¹ := congrArg Complex.re (hi t)
  have hb (t : G) : b t = b t⁻¹ := congrArg Complex.im (hi t)
  have haC (t u : G) (h : IsConj t u) : a t = a u := congrArg Complex.re (hc t u h)
  have ha0 : a 1 = 0 := by simp [a, h0]
  have hb0 : b 1 = 0 := by simp [b, h0]
  have hre (t : G) (ht : t ≠ 1) : bp a a t = a t + bp b b t := by
    have hh : cv a a t - cv b b t = a t - (a t * a t - b t * b t) := by
      simpa only [cv, a, b, Complex.re_sum, Complex.mul_re, Complex.sub_re, pow_two,
        Finset.sum_sub_distrib] using congrArg Complex.re (hq t ht)
    unfold bp
    linarith
  have him (t : G) (ht : t ≠ 1) : bp a b t = b t / 2 := by
    have hh : cv a b t + cv b a t = b t - (a t * b t + b t * a t) := by
      simpa only [cv, a, b, Complex.im_sum, Complex.mul_im, Complex.sub_im, pow_two,
        Finset.sum_add_distrib] using congrArg Complex.im (hq t ht)
    rw [← cv_comm a b haC, mul_comm (b t)] at hh
    unfold bp
    linarith
  let s : Finset G := Finset.univ.erase 1
  let off (u v : G → ℝ) := ∑ t ∈ s, u t * v t
  have add_one (u v : G → ℝ) : off u v + u 1 * v 1 = pairing u v := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ 1)
  have bone (u v : G → ℝ) (hu : u 1 = 0) (hv : ∀ t, v t = v t⁻¹) :
      bp u v 1 = pairing u v := by simp [bp, cv_at_one u v hv, hu]
  have hupper : off (bp a a) (bp b b) ≤ off (bp a b) (bp a b) := by
    have H := bp_bound a b ha hb haC
    rw [← add_one (bp a a) (bp b b), ← add_one (bp a b) (bp a b),
      bone a a ha0 ha, bone b b hb0 hb, bone a b ha0 hb, pow_two] at H
    linarith
  have hcyc : off a (bp b b) = off b (bp a b) := by
    have H₁ := add_one a (bp b b)
    have H₂ := add_one b (bp a b)
    simp only [ha0, hb0, zero_mul, add_zero] at H₁ H₂
    rw [H₁, H₂, pair_bp a b ha hb]
  have hreal : off (bp a a) (bp b b) = off a (bp b b) + off (bp b b) (bp b b) := by
    simp only [off, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hre t (Finset.ne_of_mem_erase ht), add_mul]
  have him₁ : off b (bp a b) = off b b / 2 := by
    simp only [off, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    rw [him t (Finset.ne_of_mem_erase ht)]
    ring
  have him₂ : off (bp a b) (bp a b) = off b b / 4 := by
    simp only [off, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    rw [him t (Finset.ne_of_mem_erase ht)]
    ring
  by_cases hg : g = 1
  · simpa [hg] using hb0
  · have hgS : g ∈ s := Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩
    have hsquare : b g * b g ≤ off b b :=
      Finset.single_le_sum (fun t _ => mul_self_nonneg (b t)) hgS
    have hnn : 0 ≤ off (bp b b) (bp b b) :=
      Finset.sum_nonneg fun t _ => mul_self_nonneg _
    have hzero : b g * b g ≤ 0 := by linarith
    exact mul_self_eq_zero.mp (le_antisymm hzero (mul_self_nonneg _))
