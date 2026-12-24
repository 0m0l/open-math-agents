import OMAStatements.S_mo_462290
import Mathlib
namespace OMA_H_O
open Finset

lemma pars {A X : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [Fintype X]
    (e : X → A → ℝ) (h2 : ∀ a : A, a + a = 0)
    (hm : ∀ s x y, e s (x + y) = e s x * e s y)
    (ho : ∀ a, ∑ s, e s a = if a = 0 then (Fintype.card A : ℝ) else 0) (g : A → ℝ) :
    ∑ s, (∑ x, g x * e s x) ^ 2 = Fintype.card A * ∑ x, g x ^ 2 := by
  have h1 : ∀ s, (∑ x, g x * e s x) ^ 2 = ∑ x, ∑ y, g x * g y * e s (x + y) := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hm]; ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ho]
  rw [Finset.sum_eq_single x]
  · rw [if_pos (h2 x)]; ring
  · intro y _ hy
    rw [if_neg, mul_zero]
    intro h
    apply hy
    have := h2 x
    exact (add_left_cancel (this.trans h.symm)).symm
  · simp

lemma gap0 {A W X : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [Fintype W] [Fintype X]
    (u : W → A) (N : ℕ) (e : X → A → ℝ) (z : X) (hz : ∀ a, e z a = 1) (h2 : ∀ a : A, a + a = 0)
    (hm : ∀ s x y, e s (x + y) = e s x * e s y) (hs : ∀ s x, e s x = 1 ∨ e s x = -1)
    (ho : ∀ a, ∑ s, e s a = if a = 0 then (Fintype.card A : ℝ) else 0)
    (h : ∀ s, s ≠ z → N ≤ (univ.filter fun w => e s (u w) ≠ 1).card)
    (g : A → ℝ) (hg : ∑ x, g x = 0) :
    4 * (N : ℝ) * ∑ x, g x ^ 2 ≤ ∑ w, ∑ x, (g (x + u w) - g x) ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  refine le_of_mul_le_mul_left ?_ hc
  have hsh : ∀ s w, ∑ x, (g (x + u w) - g x) * e s x = (e s (u w) - 1) * ∑ x, g x * e s x := by
    intro s w
    have : ∑ x, g (x + u w) * e s x = ∑ x, g x * e s (x + u w) := by
      rw [← Equiv.sum_comp (Equiv.addRight (u w)) (fun x => g x * e s (x + u w))]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight]
      rw [add_assoc, h2, add_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, this, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hm]; ring
  have e1 : (Fintype.card A : ℝ) * ∑ w, ∑ x, (g (x + u w) - g x) ^ 2
      = ∑ s, (∑ x, g x * e s x) ^ 2 * ∑ w, (e s (u w) - 1) ^ 2 := by
    rw [Finset.mul_sum]
    simp_rw [← pars e h2 hm ho, hsh, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    ring
  have e2 : (Fintype.card A : ℝ) * (4 * N * ∑ x, g x ^ 2)
      = ∑ s, (∑ x, g x * e s x) ^ 2 * (4 * N) := by
    rw [← Finset.sum_mul, pars e h2 hm ho]; ring
  rw [e1, e2]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hsz : s = z
  · subst hsz
    simp [hz, hg]
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h3 : ∑ w ∈ univ.filter (fun w => e s (u w) ≠ 1), (e s (u w) - 1) ^ 2
        ≤ ∑ w, (e s (u w) - 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    refine le_trans ?_ h3
    have h4 : ∑ w ∈ univ.filter (fun w => e s (u w) ≠ 1), (e s (u w) - 1) ^ 2
        = ∑ w ∈ univ.filter (fun w => e s (u w) ≠ 1), (4 : ℝ) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases hs s (u w) with h5 | h5
      · exact absurd h5 (Finset.mem_filter.mp hw).2
      · rw [h5]; norm_num
    rw [h4, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have : (N : ℝ) ≤ ((univ.filter fun w => e s (u w) ≠ 1).card : ℝ) := by exact_mod_cast h s hsz
    linarith

lemma gap {A W : Type} [AddCommGroup A] [Fintype A] [Fintype W]
    (u : W → A) (N : ℕ) (h2 : ∀ a : A, a + a = 0)
    (h : ∀ s : AddChar A ℂ, s ≠ 1 → N ≤ (univ.filter fun w => s (u w) ≠ 1).card)
    (g : A → ℝ) (hg : ∑ x, g x = 0) :
    4 * (N : ℝ) * ∑ x, g x ^ 2 ≤ ∑ w, ∑ x, (g (x + u w) - g x) ^ 2 := by
  classical
  have hv : ∀ (s : AddChar A ℂ) x, s x = 1 ∨ s x = -1 := by
    intro s x
    have : s x * s x = 1 := by rw [← AddChar.map_add_eq_mul, h2, AddChar.map_zero_eq_one]
    exact mul_self_eq_one_iff.mp this
  have hr : ∀ (s : AddChar A ℂ) x, (((s x).re : ℝ) : ℂ) = s x := by
    intro s x
    rcases hv s x with h | h <;> rw [h] <;> simp
  refine gap0 (X := AddChar A ℂ) u N (fun s x => (s x).re) 1 (by intro a; simp) h2 ?_ ?_ ?_ ?_ g hg
  · intro s x y
    have : ((((s (x+y)).re : ℝ)) : ℂ) = (((s x).re * (s y).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, hr, hr, hr, AddChar.map_add_eq_mul]
    exact_mod_cast this
  · intro s x
    rcases hv s x with h | h <;> simp [h]
  · intro a
    have := AddChar.sum_apply_eq_ite (α := A) a
    have h3 := congrArg Complex.re this
    rw [Complex.re_sum] at h3
    rw [h3]
    split_ifs <;> simp
  · intro s hs
    refine (h s hs).trans (Finset.card_le_card ?_)
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro h5
    apply hw
    rw [← hr, h5]; simp

noncomputable def phi (q t : ℝ) : ℝ := (max t 0) ^ q - (max (-t) 0) ^ q

lemma phi_neg (q t : ℝ) : phi q (-t) = - phi q t := by unfold phi; rw [neg_neg]; ring

lemma phi_nn {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) : phi q t = t ^ q := by
  unfold phi
  rw [max_eq_left ht, max_eq_right (by linarith), Real.zero_rpow hq.ne', sub_zero]

lemma half_sq {p t : ℝ} (ht : 0 ≤ t) : (t ^ (p/2)) ^ 2 = t ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; ring

lemma phi_sq {p : ℝ} (hp : 1 ≤ p) (t : ℝ) : phi (p/2) t ^ 2 = |t| ^ p := by
  rcases le_total 0 t with h | h
  · rw [phi_nn (by linarith) h, half_sq h, abs_of_nonneg h]
  · have : phi (p/2) t = - phi (p/2) (-t) := by rw [phi_neg]; ring
    rw [this, neg_sq, phi_nn (by linarith) (by linarith), half_sq (by linarith), abs_of_nonpos h]

lemma rp1 {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M) : M ^ p = M ^ (p-1) * M := by
  rcases hM.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]; simp
  · rw [← Real.rpow_add_one h.ne']; congr 1; ring

lemma pwpos {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hab : b ≤ a) :
    (a ^ (p/2) - b ^ (p/2)) ^ 2 ≤ p * (a - b) * a ^ (p-1) := by
  have ha : 0 ≤ a := hb.trans hab
  have h1 : b ^ (p/2) ≤ a ^ (p/2) := Real.rpow_le_rpow hb hab (by linarith)
  have h0 : 0 ≤ b ^ (p/2) := Real.rpow_nonneg hb _
  have h2 : (a ^ (p/2) - b ^ (p/2)) ^ 2 ≤ a ^ p - b ^ p := by
    rw [← half_sq (p := p) ha, ← half_sq (p := p) hb]; nlinarith
  refine h2.trans ?_
  rcases ha.eq_or_lt with h | h
  · have hb0 : b = 0 := by linarith
    rw [hb0, ← h]; simp
  · have h3 := one_add_mul_self_le_rpow_one_add (s := b/a - 1) (by have := div_nonneg hb ha; linarith) hp
    have h4 : (1 + (b/a - 1)) ^ p * a ^ p = b ^ p := by
      rw [← Real.mul_rpow (by have := div_nonneg hb ha; linarith) ha]
      congr 1; field_simp; ring
    have h5 : 0 < a ^ p := Real.rpow_pos_of_pos h p
    have h6 := mul_le_mul_of_nonneg_right h3 h5.le
    rw [h4] at h6
    have h7 : (1 + p * (b/a - 1)) * a ^ p = a ^ p - p * (a - b) * a ^ (p-1) := by
      rw [rp1 hp ha]; field_simp; ring
    rw [h7] at h6
    linarith

lemma core {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    (phi (p/2) a - phi (p/2) b) ^ 2 ≤ 4 * p * (|a - b| * (max |a| |b|) ^ (p-1)) := by
  wlog hab : b ≤ a generalizing a b with H
  · have := H b a (le_of_not_ge hab)
    rw [abs_sub_comm, max_comm]
    calc _ = (phi (p/2) b - phi (p/2) a) ^ 2 := by ring
      _ ≤ _ := this
  have hq : 0 < p/2 := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have hMn : 0 ≤ (max |a| |b|) ^ (p-1) := Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _
  have hdm : 0 ≤ (a - b) * (max |a| |b|) ^ (p-1) := mul_nonneg (by linarith) hMn
  rcases le_total 0 b with hb | hb
  · have ha : 0 ≤ a := hb.trans hab
    rw [phi_nn hq ha, phi_nn hq hb]
    have := pwpos hp hb hab
    rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hab] at *
    nlinarith
  · rcases le_total 0 a with ha | ha
    · have e1 : phi (p/2) b = - (-b) ^ (p/2) := by
        rw [← phi_nn hq (by linarith : 0 ≤ -b), phi_neg]; ring
      rw [phi_nn hq ha, e1]
      set M := max |a| |b| with hM
      have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
      have h1 : a ≤ M := (le_abs_self a).trans (le_max_left _ _)
      have h2 : -b ≤ M := (neg_le_abs b).trans (le_max_right _ _)
      have h3 : a ^ (p/2) ≤ M ^ (p/2) := Real.rpow_le_rpow ha h1 hq.le
      have h4 : (-b) ^ (p/2) ≤ M ^ (p/2) := Real.rpow_le_rpow (by linarith) h2 hq.le
      have h5 : 0 ≤ a ^ (p/2) := Real.rpow_nonneg ha _
      have h6 : 0 ≤ (-b) ^ (p/2) := Real.rpow_nonneg (by linarith) _
      have h7 : (a ^ (p/2) - -(-b) ^ (p/2)) ^ 2 ≤ 4 * M ^ p := by
        rw [← half_sq hM0]; nlinarith
      have h8 : M ≤ a - b := by
        rw [hM, abs_of_nonneg ha, abs_of_nonpos hb]
        exact max_le (by linarith) (by linarith)
      rw [rp1 hp hM0] at h7
      have h9 : M ^ (p-1) * M ≤ (a - b) * M ^ (p-1) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h8 hMn
      nlinarith
    · have e1 : phi (p/2) b = - (-b) ^ (p/2) := by
        rw [← phi_nn hq (by linarith : 0 ≤ -b), phi_neg]; ring
      have e2 : phi (p/2) a = - (-a) ^ (p/2) := by
        rw [← phi_nn hq (by linarith : 0 ≤ -a), phi_neg]; ring
      rw [e1, e2]
      have := pwpos hp (by linarith : 0 ≤ -a) (by linarith : -a ≤ -b)
      rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right (by linarith : -a ≤ -b)] at *
      nlinarith

lemma young {p D M : ℝ} (hp : 1 ≤ p) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    D * M ^ (p-1) ≤ M ^ p + D ^ p := by
  have h1 := Real.rpow_nonneg hM p
  have h2 := Real.rpow_nonneg hD p
  rcases le_total D M with h | h
  · have := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hM (p-1))
    have h3 := rp1 hp hM
    linarith
  · have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM h (by linarith : 0 ≤ p-1)) hD
    have h3 := rp1 hp hD
    linarith

lemma maxp {p : ℝ} (a b : ℝ) : (max |a| |b|) ^ p ≤ |a| ^ p + |b| ^ p := by
  have h1 := Real.rpow_nonneg (abs_nonneg a) p
  have h2 := Real.rpow_nonneg (abs_nonneg b) p
  rcases max_choice |a| |b| with h | h <;> rw [h] <;> linarith

lemma pw {p η : ℝ} (hp : 1 ≤ p) (hη : 0 < η) (a b : ℝ) :
    (phi (p/2) a - phi (p/2) b) ^ 2 ≤
      4 * p * (η * (|a| ^ p + |b| ^ p + (|a - b| / η) ^ p)) := by
  refine (core hp a b).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have h1 := young hp (div_nonneg (abs_nonneg (a-b)) hη.le)
    (le_max_of_le_left (abs_nonneg a) : 0 ≤ max |a| |b|)
  have h2 := maxp (p := p) a b
  have h3 : |a - b| * (max |a| |b|) ^ (p-1) = η * (|a - b| / η * (max |a| |b|) ^ (p-1)) := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left (by linarith) hη.le

lemma phi_cont {q : ℝ} (hq : 0 < q) : Continuous (phi q) := by
  unfold phi
  exact ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hq.le)).sub
    ((continuous_neg.max continuous_const).rpow_const (fun _ => Or.inr hq.le))

lemma phi_nonneg {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) : 0 ≤ phi q t := by
  rw [phi_nn hq ht]; exact Real.rpow_nonneg ht _

lemma center {A : Type} [Fintype A] [Nonempty A] {q : ℝ} (hq : 0 < q) (g : A → ℝ) :
    ∃ c, ∑ x, phi q (g x - c) = 0 := by
  obtain ⟨a, ha⟩ := Finite.exists_max g
  obtain ⟨b, hb⟩ := Finite.exists_min g
  have hc : Continuous fun c => ∑ x, phi q (g x - c) :=
    continuous_finset_sum _ fun x _ => (phi_cont hq).comp (continuous_const.sub continuous_id)
  have := intermediate_value_univ (g a) (g b) hc
  refine this ⟨?_, ?_⟩
  · refine Finset.sum_nonpos fun x _ => ?_
    have h := phi_nonneg hq (by have := ha x; linarith : 0 ≤ -(g x - g a))
    rw [phi_neg] at h; linarith
  · exact Finset.sum_nonneg fun x _ => phi_nonneg hq (by have := hb x; linarith)

lemma poin {A W : Type} [AddCommGroup A] [Fintype A] [Fintype W] [Nonempty W]
    (u : W → A) (N : ℕ) (hN : 0 < N)
    (hgap : ∀ g : A → ℝ, ∑ x, g x = 0 →
      4 * (N : ℝ) * ∑ x, g x ^ 2 ≤ ∑ w, ∑ x, (g (x + u w) - g x) ^ 2)
    (p : ℝ) (hp : 1 ≤ p) (η : ℝ) (hη : η = N / (8 * p * Fintype.card W)) (g : A → ℝ) :
    ∑ x, ∑ y, |g y - g x| ^ p ≤
      (Fintype.card A / Fintype.card W : ℝ) * ∑ w, ∑ x, (2 / η * |g (x + u w) - g x|) ^ p := by
  have hW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  haveI : Nonempty A := ⟨0⟩
  obtain ⟨c, hc⟩ := center (by linarith : 0 < p/2) g
  set S := ∑ x, |g x - c| ^ p with hS
  set T := ∑ w, ∑ x, (|g (x + u w) - g x| / η) ^ p with hT
  have h1 := hgap _ hc
  simp_rw [phi_sq hp] at h1
  have h2 : ∑ w, ∑ x, (phi (p/2) (g (x + u w) - c) - phi (p/2) (g x - c)) ^ 2
      ≤ ∑ w, ∑ x, 4 * p * (η * (|g (x + u w) - c| ^ p + |g x - c| ^ p
        + (|g (x + u w) - g x| / η) ^ p)) := by
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => ?_
    have := pw hp hη0 (g (x + u w) - c) (g x - c)
    rwa [sub_sub_sub_cancel_right] at this
  have h3 : ∑ w, ∑ x, 4 * p * (η * (|g (x + u w) - c| ^ p + |g x - c| ^ p
        + (|g (x + u w) - g x| / η) ^ p)) = 4 * p * (η * (2 * Fintype.card W * S + T)) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have : ∀ w, ∑ x, |g (x + u w) - c| ^ p = S := fun w =>
      Equiv.sum_comp (Equiv.addRight (u w)) (fun x => |g x - c| ^ p)
    simp_rw [this]
    rw [← hS, ← hT]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h4 : 4 * p * (η * (2 * Fintype.card W * S + T)) = N * S + N * (T / (2 * Fintype.card W)) := by
    rw [hη]; field_simp; ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have h5 : S ≤ T / (2 * Fintype.card W) := by
    have h6 := (h1.trans h2).trans_eq (h3.trans h4)
    have h7 : (N : ℝ) * S ≤ N * (T / (2 * Fintype.card W)) := by nlinarith [mul_nonneg hN'.le hS0]
    exact le_of_mul_le_mul_left h7 hN'
  have h2p : (0:ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) _
  have h6 : ∑ x, ∑ y, |g y - g x| ^ p ≤ ∑ x : A, ∑ y : A, 2 ^ p * (|g y - c| ^ p + |g x - c| ^ p) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (maxp _ _) h2p)
    rw [← Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
    have a1 := le_max_left |g y - c| |g x - c|
    have a2 := le_max_right |g y - c| |g x - c|
    have a3 := abs_sub (g y - c) (g x - c)
    rw [sub_sub_sub_cancel_right] at a3
    linarith
  have h7 : ∑ x : A, ∑ y : A, 2 ^ p * (|g y - c| ^ p + |g x - c| ^ p)
      = 2 ^ p * (2 * Fintype.card A * S) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← hS]
    ring
  have h8 : ∑ w, ∑ x, (2 / η * |g (x + u w) - g x|) ^ p = 2 ^ p * T := by
    rw [hT]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.mul_rpow (by norm_num) (div_nonneg (abs_nonneg _) hη0.le)]
    congr 1; ring
  rw [h8]
  refine (h6.trans_eq h7).trans ?_
  calc 2 ^ p * (2 * Fintype.card A * S)
      ≤ 2 ^ p * (2 * Fintype.card A * (T / (2 * Fintype.card W))) := by gcongr
    _ = _ := by field_simp

open MeasureTheory in
lemma lpn {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p)
    (F : Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |F ω| ^ p) μ ∧ ‖F‖ ^ p = ∫ ω, |F ω| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have ht : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hm := Lp.memLp F
  constructor
  · have := hm.integrable_norm_rpow h0 ENNReal.ofReal_ne_top
    simpa [ht] using this
  · rw [Lp.norm_def, hm.eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top, ht]
    have hn : 0 ≤ ∫ ω, ‖F ω‖ ^ p ∂μ := integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), ← Real.rpow_mul hn,
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    rfl

open MeasureTheory in
lemma lnn {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}
    (F : Lp ℝ (ENNReal.ofReal p) μ) : 0 ≤ ‖F‖ := by
  rw [Lp.norm_def]; exact ENNReal.toReal_nonneg

open MeasureTheory in
lemma lpin {A W Ω : Type} [AddCommGroup A] [Fintype A] [Fintype W] (u : W → A)
    [MeasurableSpace Ω] (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p)
    (f : A → Lp ℝ (ENNReal.ofReal p) μ) (K k : ℝ) (hk : 0 ≤ k)
    (H : ∀ g : A → ℝ, ∑ x, ∑ y, |g y - g x| ^ p ≤ K * ∑ w, ∑ x, (k * |g (x + u w) - g x|) ^ p) :
    ∑ x, ∑ y, ‖f y - f x‖ ^ p ≤ K * ∑ w, ∑ x, (k * ‖f (x + u w) - f x‖) ^ p := by
  have hd : ∀ x y, Integrable (fun ω => |f y ω - f x ω| ^ p) μ ∧
      ‖f y - f x‖ ^ p = ∫ ω, |f y ω - f x ω| ^ p ∂μ := by
    intro x y
    have h1 := lpn μ hp (f y - f x)
    have h2 : (fun ω => |(f y - f x : Lp ℝ (ENNReal.ofReal p) μ) ω| ^ p)
        =ᵐ[μ] fun ω => |f y ω - f x ω| ^ p := by
      filter_upwards [Lp.coeFn_sub (f y) (f x)] with ω hω
      rw [hω]; rfl
    exact ⟨h1.1.congr h2, h1.2.trans (integral_congr_ae h2)⟩
  have hr : ∀ w x, (k * ‖f (x + u w) - f x‖) ^ p = ∫ ω, (k * |f (x + u w) ω - f x ω|) ^ p ∂μ := by
    intro w x
    rw [Real.mul_rpow hk (lnn _), (hd _ _).2, ← integral_const_mul]
    congr 1; ext ω
    rw [Real.mul_rpow hk (abs_nonneg _)]
  have hri : ∀ w x, Integrable (fun ω => (k * |f (x + u w) ω - f x ω|) ^ p) μ := by
    intro w x
    refine ((hd x (x + u w)).1.const_mul (k ^ p)).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only []
    rw [Real.mul_rpow hk (abs_nonneg _)]
  simp_rw [hr, fun x y => (hd x y).2]
  have l1 : ∑ x, ∑ y, ∫ ω, |f y ω - f x ω| ^ p ∂μ = ∫ ω, ∑ x, ∑ y, |f y ω - f x ω| ^ p ∂μ := by
    rw [integral_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => (hd x y).1]
    exact Finset.sum_congr rfl fun x _ => (integral_finset_sum _ fun y _ => (hd x y).1).symm
  have l2 : ∑ w, ∑ x, ∫ ω, (k * |f (x + u w) ω - f x ω|) ^ p ∂μ
      = ∫ ω, ∑ w, ∑ x, (k * |f (x + u w) ω - f x ω|) ^ p ∂μ := by
    rw [integral_finset_sum _ fun w _ => integrable_finset_sum _ fun x _ => hri w x]
    exact Finset.sum_congr rfl fun w _ => (integral_finset_sum _ fun x _ => hri w x).symm
  rw [l1, l2, ← integral_const_mul]
  refine integral_mono ?_ ?_ fun ω => H fun x => f x ω
  · exact integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => (hd x y).1
  · exact (integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun x _ => hri w x).const_mul K

lemma supp : ∀ (m : ℕ) (B : (Fin m → Fin 3) → Prop) [DecidablePred B],
    (∀ w k a, B (Function.update w k a) → ∃ a', a' ≠ a ∧ B (Function.update w k a')) →
    (∃ w, B w) → 2 ^ m ≤ (univ.filter B).card := by
  classical
  intro m
  induction m with
  | zero =>
    intro B _ _ ⟨w, hw⟩
    rw [pow_zero]
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  | succ m ih =>
    intro B _ hl ⟨w, hw⟩
    have hsl : ∀ a, (∃ t : Fin m → Fin 3, B (Fin.cons a t : Fin (m+1) → Fin 3)) →
        2 ^ m ≤ (univ.filter fun t : Fin m → Fin 3 => B (Fin.cons a t : Fin (m+1) → Fin 3)).card := by
      intro a ha
      refine ih _ ?_ ha
      intro t k b hb
      rw [Fin.cons_update] at hb
      obtain ⟨b', h1, h2⟩ := hl _ _ _ hb
      refine ⟨b', h1, ?_⟩
      rw [Fin.cons_update]; exact h2
    have hw' : B (Fin.cons (w 0) (Fin.tail w) : Fin (m+1) → Fin 3) := by
      rw [Fin.cons_self_tail]; exact hw
    have h3 : B (Function.update (Fin.cons (w 0) (Fin.tail w) : Fin (m+1) → Fin 3) 0 (w 0)) := by
      rw [Fin.update_cons_zero]; exact hw'
    obtain ⟨a', h4, h5⟩ := hl _ _ _ h3
    rw [Fin.update_cons_zero] at h5
    have c1 := hsl _ ⟨_, hw'⟩
    have c2 := hsl _ ⟨_, h5⟩
    have inj : ∀ a : Fin 3, Function.Injective
        (fun t : Fin m → Fin 3 => (Fin.cons a t : Fin (m+1) → Fin 3)) :=
      fun a t t' h => by
        funext i
        simpa using congrFun h i.succ
    rw [← Finset.card_image_of_injective _ (inj (w 0))] at c1
    rw [← Finset.card_image_of_injective _ (inj a')] at c2
    have hdis : Disjoint
        ((univ.filter fun t : Fin m → Fin 3 => B (Fin.cons (w 0) t : Fin (m+1) → Fin 3)).image
          (fun t : Fin m → Fin 3 => (Fin.cons (w 0) t : Fin (m+1) → Fin 3)))
        ((univ.filter fun t : Fin m → Fin 3 => B (Fin.cons a' t : Fin (m+1) → Fin 3)).image
          (fun t : Fin m → Fin 3 => (Fin.cons a' t : Fin (m+1) → Fin 3))) := by
      rw [Finset.disjoint_left]
      intro v h6 h7
      obtain ⟨t, _, h8⟩ := Finset.mem_image.mp h6
      obtain ⟨t', _, h9⟩ := Finset.mem_image.mp h7
      apply h4
      have := congrFun (h9.trans h8.symm) 0
      simpa using this
    have h10 := Finset.card_union_of_disjoint hdis
    have h11 := Finset.card_le_card (s := _) (t := univ.filter B) (Finset.union_subset
      (s := ((univ.filter fun t : Fin m → Fin 3 => B (Fin.cons (w 0) t : Fin (m+1) → Fin 3)).image
          (fun t : Fin m → Fin 3 => (Fin.cons (w 0) t : Fin (m+1) → Fin 3))))
      (t := ((univ.filter fun t : Fin m → Fin 3 => B (Fin.cons a' t : Fin (m+1) → Fin 3)).image
          (fun t : Fin m → Fin 3 => (Fin.cons a' t : Fin (m+1) → Fin 3))))
      (by intro v hv
          obtain ⟨t, h1, rfl⟩ := Finset.mem_image.mp hv
          simpa using h1)
      (by intro v hv
          obtain ⟨t, h1, rfl⟩ := Finset.mem_image.mp hv
          simpa using h1))
    rw [pow_succ]
    omega

abbrev P := MvPolynomial (Fin 3) (ZMod 2)
abbrev K := FractionRing P

instance : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

noncomputable def s (j : Fin 3) : K := algebraMap P K (MvPolynomial.X j)

lemma s_ne (j) : s j ≠ 0 := by
  unfold s
  rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact MvPolynomial.X_ne_zero j

lemma s1_ne (j) : 1 + s j ≠ 0 := by
  unfold s
  rw [← map_one (algebraMap P K), ← map_add, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  intro h
  have := congrArg (MvPolynomial.constantCoeff) h
  simp at this

noncomputable def c (j : Fin 3) : Fin 3 → Kˣ :=
  ![1, Units.mk0 (s j) (s_ne j), Units.mk0 (1 + s j) (s1_ne j)]

structure Aff where
  b : K
  u : Kˣ

lemma Aff.ext {x y : Aff} (h1 : x.b = y.b) (h2 : x.u = y.u) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

noncomputable instance : Mul Aff := ⟨fun x y => ⟨x.b + x.u * y.b, x.u * y.u⟩⟩
noncomputable instance : One Aff := ⟨⟨0, 1⟩⟩
noncomputable instance : Inv Aff := ⟨fun x => ⟨-((x.u⁻¹ : Kˣ) * x.b), x.u⁻¹⟩⟩
lemma mul_b (x y : Aff) : (x * y).b = x.b + x.u * y.b := rfl
lemma mul_u (x y : Aff) : (x * y).u = x.u * y.u := rfl
lemma one_b : (1 : Aff).b = 0 := rfl
lemma one_u : (1 : Aff).u = 1 := rfl
lemma inv_b (x : Aff) : (x⁻¹).b = -((x.u⁻¹ : Kˣ) * x.b) := rfl
lemma inv_u (x : Aff) : (x⁻¹).u = x.u⁻¹ := rfl

noncomputable instance : Group Aff := Group.ofLeftAxioms
  (by intro x y z
      apply Aff.ext
      · simp only [mul_b, mul_u, Units.val_mul]; ring
      · simp only [mul_u, mul_assoc])
  (by intro x
      apply Aff.ext
      · simp [mul_b, one_b, one_u]
      · simp [mul_u, one_u])
  (by intro x
      apply Aff.ext
      · simp [mul_b, one_b, inv_b, inv_u]
      · simp [mul_u, one_u, inv_u])

lemma metab (x y z w : Aff) : Commute (x*y*x⁻¹*y⁻¹) (z*w*z⁻¹*w⁻¹) := by
  have h : ∀ x y : Aff, (x*y*x⁻¹*y⁻¹).u = 1 := by
    intro x y
    simp only [mul_u, inv_u]
    rw [mul_comm x.u y.u]; group
  have h1 := h x y
  have h2 := h z w
  generalize x*y*x⁻¹*y⁻¹ = p at *
  generalize z*w*z⁻¹*w⁻¹ = q at *
  apply Aff.ext
  · rw [mul_b, mul_b, h1, h2]; simp [add_comm]
  · rw [mul_u, mul_u, mul_comm]

noncomputable def D : Kˣ →* Aff where
  toFun u := ⟨0, u⟩
  map_one' := rfl
  map_mul' u v := by apply Aff.ext <;> simp [mul_b, mul_u]

open Classical in
noncomputable def S0 : Finset Aff := insert ⟨1, 1⟩ ((univ : Finset (Fin 3 × Fin 2 × Bool)).image
  fun t => if t.2.2 then D (c t.1 t.2.1.succ) else (D (c t.1 t.2.1.succ))⁻¹)

lemma S0_card : S0.card ≤ 13 := by
  classical
  unfold S0
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := (univ : Finset (Fin 3 × Fin 2 × Bool)))
    (f := fun t => if t.2.2 then D (c t.1 t.2.1.succ) else (D (c t.1 t.2.1.succ))⁻¹)
  have h2 : (univ : Finset (Fin 3 × Fin 2 × Bool)).card = 12 := by decide
  omega

lemma a_inv : (⟨1, 1⟩ : Aff)⁻¹ = ⟨1, 1⟩ := by
  apply Aff.ext
  · simp only [inv_b, inv_one, Units.val_one, one_mul]
    exact CharTwo.neg_eq 1
  · simp [inv_u]

lemma S0_inv : ∀ x ∈ S0, x⁻¹ ∈ S0 := by
  classical
  intro x hx
  unfold S0 at *
  rw [Finset.mem_insert, Finset.mem_image] at *
  rcases hx with rfl | ⟨⟨j, i, b⟩, _, rfl⟩
  · left; exact a_inv
  · right
    refine ⟨⟨j, i, !b⟩, Finset.mem_univ _, ?_⟩
    cases b <;> simp

open OMA.S_mo_462290.Compression

lemma ball_one (n) : Ball S0 n 1 := ⟨[], by simp, by simp, by simp⟩
lemma ball_mem {x} (h : x ∈ S0) : Ball S0 1 x := ⟨[x], by simpa using h, by simp, by simp⟩
lemma ball_mono {n m x} (hnm : n ≤ m) (h : Ball S0 n x) : Ball S0 m x := by
  obtain ⟨l, h1, h2, h3⟩ := h; exact ⟨l, h1, h2, h3.trans hnm⟩
lemma ball_mul {n m x y} (h : Ball S0 n x) (h' : Ball S0 m y) : Ball S0 (n+m) (x*y) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  refine ⟨l ++ l', ?_, by simp [h2, h2'], by simp; omega⟩
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact h1 z h
  · exact h1' z h
lemma ball_inv {n x} (h : Ball S0 n x) : Ball S0 n x⁻¹ := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨(l.map fun x => x⁻¹).reverse, ?_, ?_, by simpa using h3⟩
  · intro z hz
    rw [List.mem_reverse, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact S0_inv y (h1 y hy)
  · rw [← h2, List.prod_inv_reverse]
lemma ball_pow {n x} (h : Ball S0 n x) (k : ℕ) : Ball S0 (k*n) (x^k) := by
  induction k with
  | zero => simpa using ball_one 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ball_mul ih h
lemma ball_prod {ι : Type} (t : Finset ι) (L : ι → ℕ) (v : ι → Kˣ)
    (h : ∀ i, Ball S0 (L i) (D (v i))) : Ball S0 (∑ i ∈ t, L i) (D (∏ i ∈ t, v i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ball_one 0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, map_mul]; exact ball_mul (h a) ih

lemma ball_c (j a) : Ball S0 1 (D (c j a)) := by
  classical
  refine Fin.cases ?_ (fun i => ?_) a
  · have : D (c j 0) = 1 := by simp [c]
    rw [this]; exact ball_one 1
  · apply ball_mem
    unfold S0
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j, i, true⟩, Finset.mem_univ _, by simp⟩)

lemma ball_fin (R : ℕ) : ∃ B : Finset Aff, B.card ≤ 16 ^ R ∧ ∀ g, Ball S0 R g → g ∈ B := by
  classical
  induction R with
  | zero =>
    refine ⟨{1}, by simp, ?_⟩
    rintro g ⟨l, _, h2, h3⟩
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simpa using h2.symm
  | succ R ih =>
    obtain ⟨B, h1, h2⟩ := ih
    refine ⟨Finset.image₂ (fun x y => x * y) (insert 1 S0) B, ?_, ?_⟩
    · refine (Finset.card_image₂_le _ _ _).trans ?_
      have h3 := (Finset.card_insert_le 1 S0).trans (Nat.succ_le_succ S0_card)
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul h1 (by omega)
    · rintro g ⟨l, h3, h4, h5⟩
      rw [Finset.mem_image₂]
      cases l with
      | nil => exact ⟨1, by simp, 1, h2 _ (ball_one R), by simpa using h4⟩
      | cons x t =>
        refine ⟨x, Finset.mem_insert_of_mem (h3 x (by simp)), t.prod, h2 _ ⟨t, ?_, rfl, ?_⟩, by simpa using h4⟩
        · intro z hz; exact h3 z (by simp [hz])
        · simp at h5; omega

noncomputable def fac (k : ℕ) (a : Fin 3) : Kˣ := c (Fin.ofNat 3 k) a ^ (2 ^ (k/3))
noncomputable def uw (n : ℕ) (w : Fin (3*n) → Fin 3) : Kˣ := ∏ k : Fin (3*n), fac k (w k)

lemma len_sum (n : ℕ) : ∑ k ∈ range (3*n), 2 ^ (k/3) ≤ 3 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1) = 3*n+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      show (3*n)/3 = n by omega, show (3*n+1)/3 = n by omega, show (3*n+1+1)/3 = n by omega, pow_succ]
    omega

lemma ball_uw (n w) : Ball S0 (7 * 2 ^ n) ⟨(uw n w : K), 1⟩ := by
  classical
  have h1 : Ball S0 (3 * 2 ^ n) (D (uw n w)) := by
    refine ball_mono ?_ (ball_prod univ (fun k : Fin (3*n) => 2 ^ ((k:ℕ)/3)) (fun k => fac k (w k)) ?_)
    · rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ (k/3))]; exact len_sum n
    · intro k
      unfold fac
      rw [map_pow]
      simpa using ball_pow (ball_c (Fin.ofNat 3 k) (w k)) (2 ^ ((k:ℕ)/3))
  have h2 : Ball S0 1 ⟨1, 1⟩ := ball_mem (by unfold S0; exact Finset.mem_insert_self _ _)
  have h3 := ball_mul (ball_mul h1 h2) (ball_inv h1)
  have h4 : D (uw n w) * ⟨1, 1⟩ * (D (uw n w))⁻¹ = ⟨(uw n w : K), 1⟩ := by
    apply Aff.ext
    · simp [mul_b, mul_u, inv_b, D]
    · simp [mul_u, inv_u, D]
  rw [h4] at h3
  refine ball_mono ?_ h3
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

lemma fac_sum (k) : ∑ a, (fac k a : K) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [fac, c, Units.val_pow_eq_pow_val]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val, Units.val_one, Units.val_mk0]
  rw [add_pow_char_pow, one_pow]
  exact CharTwo.add_self_eq_zero _

lemma uw_line (n) (w : Fin (3*n) → Fin 3) (k) :
    ∑ a, (uw n (Function.update w k a) : K) = 0 := by
  have : ∀ a, (uw n (Function.update w k a) : K)
      = (fac k a : K) * ∏ i ∈ univ.erase k, (fac i (w i) : K) := by
    intro a
    unfold uw
    rw [Units.coe_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [this]
  rw [← Finset.sum_mul, fac_sum, zero_mul]

noncomputable def V (n : ℕ) : Submodule (ZMod 2) K :=
  Submodule.span (ZMod 2) (Set.range fun w => (uw n w : K))

instance (n) : Finite (V n) := by
  haveI : Module.Finite (ZMod 2) (V n) := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact Module.finite_of_finite (ZMod 2)

noncomputable def uV (n) (w : Fin (3*n) → Fin 3) : V n := ⟨uw n w, Submodule.subset_span ⟨w, rfl⟩⟩

lemma sum_one {A ι : Type} [AddCommGroup A] (e : AddChar A ℂ) (t : Finset ι) (g : ι → A)
    (h : ∀ b ∈ t, e (g b) = 1) : e (∑ b ∈ t, g b) = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AddChar.map_zero_eq_one e
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, h a (Finset.mem_insert_self _ _),
      ih fun b hb => h b (Finset.mem_insert_of_mem hb), one_mul]

lemma V_gap (n) (e : AddChar (V n) ℂ) (he : e ≠ 1) [DecidablePred fun w => e (uV n w) ≠ 1] :
    2 ^ (3*n) ≤ (univ.filter fun w => e (uV n w) ≠ 1).card := by
  refine supp _ _ ?_ ?_
  · intro w k a h
    by_contra hcon
    push_neg at hcon
    apply h
    have h0 : ∑ b, uV n (Function.update w k b) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact uw_line n w k
    have h1 := congrArg e h0
    rw [AddChar.map_zero_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      AddChar.map_add_eq_mul] at h1
    have h2 : e (∑ b ∈ univ.erase a, uV n (Function.update w k b)) = 1 := by
      exact sum_one e _ _ fun b hb => hcon b (Finset.ne_of_mem_erase hb)
    rwa [h2, mul_one] at h1
  · by_contra hcon
    push_neg at hcon
    apply he
    ext ⟨x, hx⟩
    rw [AddChar.one_apply]
    congr 1
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨w, rfl⟩ := h; exact hcon w
    | zero => exact AddChar.map_zero_eq_one e
    | add x y hx hy h1 h2 =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : V n) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, AddChar.map_add_eq_mul, h1, h2, one_mul]
    | smul a x hx h1 =>
      have ha : a = 0 ∨ a = 1 := by revert a; decide
      rcases ha with rfl | rfl
      · have : (⟨(0 : ZMod 2) • x, Submodule.smul_mem _ _ hx⟩ : V n) = 0 := by
          apply Subtype.ext; simp
        rw [this]; exact AddChar.map_zero_eq_one e
      · have : (⟨(1 : ZMod 2) • x, Submodule.smul_mem _ _ hx⟩ : V n) = ⟨x, hx⟩ := by
          apply Subtype.ext; simp
        rw [this]; exact h1

lemma mono_val (e : Fin 3 → ℕ) (n : ℕ) :
    ∏ k ∈ range (3*n), ((fac k (if (e (Fin.ofNat 3 k)).testBit (k/3) then 1 else 0) : Kˣ) : K)
      = ∏ j, s j ^ (e j % 2 ^ n) := by
  have hf : ∀ k, ((fac k (if (e (Fin.ofNat 3 k)).testBit (k/3) then 1 else 0) : Kˣ) : K)
      = s (Fin.ofNat 3 k) ^ (2 ^ (k/3) * ((e (Fin.ofNat 3 k)).testBit (k/3)).toNat) := by
    intro k
    unfold fac c
    cases (e (Fin.ofNat 3 k)).testBit (k/3) <;> simp
  simp_rw [hf]
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have e0 : Fin.ofNat 3 (3*n) = 0 := by apply Fin.ext; simp [Fin.ofNat]
    have e1 : Fin.ofNat 3 (3*n+1) = 1 := by apply Fin.ext; simp [Fin.ofNat]; try omega
    have e2 : Fin.ofNat 3 (3*n+1+1) = 2 := by apply Fin.ext; simp [Fin.ofNat]; try omega
    rw [show 3*(n+1) = 3*n+1+1+1 by ring, prod_range_succ, prod_range_succ, prod_range_succ, ih,
      show (3*n)/3 = n by omega, show (3*n+1)/3 = n by omega, show (3*n+1+1)/3 = n by omega,
      e0, e1, e2, Fin.prod_univ_three, Fin.prod_univ_three]
    have hh : ∀ x : ℕ, x % 2 ^ (n+1) = x % 2 ^ n + 2 ^ n * (x / 2 ^ n % 2) := fun x => Nat.mod_pow_succ
    rw [hh, hh, hh]
    simp only [Nat.toNat_testBit, pow_add]
    ring

lemma mono_mem (n) (e : Fin 3 → Fin (2 ^ n)) : ∏ j, s j ^ (e j : ℕ) ∈ V n := by
  have h := mono_val (fun j => (e j : ℕ)) n
  simp only [Nat.mod_eq_of_lt (e _).isLt] at h
  rw [← h, ← Fin.prod_univ_eq_prod_range (fun k => ((fac k (if ((e (Fin.ofNat 3 k) : ℕ)).testBit (k/3) then 1 else 0) : Kˣ) : K))]
  rw [← Units.coe_prod]
  exact Submodule.subset_span ⟨fun k => if ((e (Fin.ofNat 3 k) : ℕ)).testBit (k/3) then 1 else 0, rfl⟩

lemma V_card (n) : 2 ^ (8 ^ n) ≤ Nat.card (V n) := by
  classical
  let F : Finset (Fin 3 → Fin (2 ^ n)) → V n := fun T =>
    ⟨∑ e ∈ T, ∏ j, s j ^ (e j : ℕ), Submodule.sum_mem _ fun e _ => mono_mem n e⟩
  let E : (Fin 3 → Fin (2 ^ n)) → (Fin 3 →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm fun j => (e j : ℕ)
  have hE : Function.Injective E := by
    intro a b h
    have := Finsupp.equivFunOnFinite.symm.injective h
    funext j
    exact Fin.ext (congrFun this j)
  have hF : Function.Injective F := by
    intro T T' h
    have h1 : ∀ T, ((F T : V n) : K) = algebraMap P K (∑ e ∈ T, MvPolynomial.monomial (E e) 1) := by
      intro T
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
      simp [s, E]
    have h2 := congrArg (fun v : V n => (v : K)) h
    simp only [h1] at h2
    have h3 := FaithfulSMul.algebraMap_injective P K h2
    have h4 : ∀ T e0, MvPolynomial.coeff (E e0) (∑ e ∈ T, MvPolynomial.monomial (E e) (1 : ZMod 2))
        = if e0 ∈ T then 1 else 0 := by
      intro T e0
      rw [MvPolynomial.coeff_sum]
      simp [MvPolynomial.coeff_monomial, hE.eq_iff]
    ext e0
    have h5 := congrArg (MvPolynomial.coeff (E e0)) h3
    rw [h4, h4] at h5
    by_cases a : e0 ∈ T <;> by_cases b : e0 ∈ T' <;> simp_all
  have := Nat.card_le_card_of_injective F hF
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  rwa [← pow_mul, mul_comm, pow_mul] at this

lemma ball_cl {n x} (h : Ball S0 n x) : x ∈ Subgroup.closure (S0 : Set Aff) := by
  obtain ⟨l, h1, rfl, _⟩ := h
  exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure (h1 x hx)

lemma V_cl (n) {x : K} (hx : x ∈ V n) : (⟨x, 1⟩ : Aff) ∈ Subgroup.closure (S0 : Set Aff) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨w, rfl⟩ := h; exact ball_cl (ball_uw n w)
  | zero => exact Subgroup.one_mem _
  | add x y hx hy h1 h2 =>
    have : (⟨x + y, 1⟩ : Aff) = ⟨x, 1⟩ * ⟨y, 1⟩ := by apply Aff.ext <;> simp [mul_b, mul_u]
    rw [this]; exact Subgroup.mul_mem _ h1 h2
  | smul a x hx h1 =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · rw [zero_smul]; exact Subgroup.one_mem _
    · rw [one_smul]; exact h1

noncomputable def io (n) (x : V n) : Subgroup.closure (S0 : Set Aff) := ⟨⟨x, 1⟩, V_cl n x.2⟩

lemma io_inj (n) : Function.Injective (io n) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : Subgroup.closure (S0 : Set Aff) => (z : Aff).b) h)

lemma io_sub (n) (x y : V n) : ((io n x : Aff))⁻¹ * (io n y : Aff) = ⟨(y : K) - x, 1⟩ := by
  apply Aff.ext
  · simp [io, mul_b, inv_b, inv_u]; ring
  · simp [io, mul_u, inv_u]

lemma inf : Infinite (Subgroup.closure (S0 : Set Aff)) := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  set N := Nat.card (Subgroup.closure (S0 : Set Aff)) with hN
  have h1 := Nat.card_le_card_of_injective _ (io_inj N)
  have h2 := V_card N
  have h3 : N < 8 ^ N := Nat.lt_pow_self (by norm_num)
  have h4 : 8 ^ N < 2 ^ (8 ^ N) := Nat.lt_pow_self (by norm_num)
  omega

lemma est (p : ℝ) (hp : 1 ≤ p) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Subgroup.closure (S0 : Set Aff) → MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ)
    (α C c : ℝ) (hα : 0 < α) (hC : 0 < C) (hc : 0 < c)
    (hL : ∀ x y : Subgroup.closure (S0 : Set Aff), ∀ n : ℕ,
      Ball S0 n ((x : Aff)⁻¹ * y) → ‖f y - f x‖ ≤ C * n)
    (hU : ∀ x y : Subgroup.closure (S0 : Set Aff), ∀ n : ℕ,
      ¬ Ball S0 n ((x : Aff)⁻¹ * y) → c * ((n : ℝ) + 1) ^ α ≤ ‖f y - f x‖) (k : ℕ) :
    c * ((8:ℝ) ^ k) ^ α ≤ 32 * p * (27/8) ^ (k+1) * (C * (7 * 2 ^ (k+1))) := by
  classical
  letI : Fintype (V (k+1)) := Fintype.ofFinite _
  have hp0 : 0 < p := by linarith
  set n := k+1 with hn
  set η : ℝ := ((2 ^ (3*n) : ℕ) : ℝ) / (8 * p * Fintype.card (Fin (3*n) → Fin 3)) with hη
  have hW : (0:ℝ) < Fintype.card (Fin (3*n) → Fin 3) := by exact_mod_cast Fintype.card_pos
  have hA : (0:ℝ) < Fintype.card (V n) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have h2 : ∀ a : V n, a + a = 0 := fun a => Subtype.ext (CharTwo.add_self_eq_zero (a : K))
  have H := lpin (uV n) μ hp (fun x => f (io n x)) _ (2/η) (by positivity)
    (poin (uV n) (2 ^ (3*n)) (by positivity)
      (gap (uV n) (2 ^ (3*n)) h2 (fun e he => by convert V_gap n e he)) p hp η hη)
  set X := c * ((8:ℝ) ^ k) ^ α with hX
  have hX0 : 0 ≤ X := by positivity
  set Y := 2 / η * (C * (7 * 2 ^ n)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hup : ∑ w, ∑ x : V n, (2 / η * ‖f (io n (x + uV n w)) - f (io n x)‖) ^ p
      ≤ Fintype.card (Fin (3*n) → Fin 3) * (Fintype.card (V n) * Y ^ p) := by
    calc _ ≤ ∑ w : Fin (3*n) → Fin 3, ∑ x : V n, Y ^ p := by
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => ?_
          refine Real.rpow_le_rpow (mul_nonneg (by positivity) (lnn _)) ?_ hp0.le
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := hL (io n x) (io n (x + uV n w)) (7 * 2 ^ n) (by
            rw [io_sub]
            have := ball_uw n w
            simpa [uV] using this)
          simpa using this
      _ = _ := by simp
  obtain ⟨B, hB1, hB2⟩ := ball_fin (8 ^ k)
  have hBc : 2 * B.card ≤ Fintype.card (V n) := by
    have h3 := V_card n
    rw [Nat.card_eq_fintype_card] at h3
    refine le_trans ?_ h3
    have h4 : (16:ℕ) ^ (8 ^ k) = 2 ^ (4 * 8 ^ k) := by rw [pow_mul]; norm_num
    have h5 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    calc 2 * B.card ≤ 2 * 2 ^ (4 * 8 ^ k) := by rw [← h4]; omega
      _ = 2 ^ (4 * 8 ^ k + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [hn, pow_succ]; omega)
  have hlow : ∀ x : V n, (Fintype.card (V n) / 2 : ℝ) * X ^ p ≤ ∑ y : V n, ‖f (io n y) - f (io n x)‖ ^ p := by
    intro x
    set Q := univ.filter fun y : V n => ¬ Ball S0 (8 ^ k) ((io n x : Aff)⁻¹ * (io n y : Aff)) with hQ
    have q1 : (univ.filter fun y : V n => Ball S0 (8 ^ k) ((io n x : Aff)⁻¹ * (io n y : Aff))).card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun y => (io n x : Aff)⁻¹ * (io n y : Aff)) ?_ ?_
      · intro y hy
        exact hB2 _ (by simpa using hy)
      · intro y _ y' _ h
        exact io_inj n (Subtype.ext (mul_left_cancel h))
    have q2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V n)))
      (fun y : V n => Ball S0 (8 ^ k) ((io n x : Aff)⁻¹ * (io n y : Aff)))
    rw [Finset.card_univ] at q2
    have q5 : (univ.filter fun y : V n => ¬ Ball S0 (8 ^ k) ((io n x : Aff)⁻¹ * (io n y : Aff))).card = Q.card := by
      rw [hQ]
    have q6 : ∀ i1 : DecidablePred (fun y : V n => ¬ Ball S0 (8 ^ k) ((io n x : Aff)⁻¹ * (io n y : Aff))),
        (@Finset.filter _ (fun y : V n => ¬ Ball S0 (8 ^ k) ((io n x : Aff)⁻¹ * (io n y : Aff))) i1 univ).card = Q.card := by
      intro i1; rw [← q5]; congr
    rw [q6] at q2
    have q3 : Fintype.card (V n) ≤ 2 * Q.card := by omega
    have q4 : (Fintype.card (V n) : ℝ) ≤ 2 * Q.card := by exact_mod_cast q3
    calc _ ≤ (Q.card : ℝ) * X ^ p := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX0 _)
      _ = ∑ y ∈ Q, X ^ p := by simp
      _ ≤ ∑ y ∈ Q, ‖f (io n y) - f (io n x)‖ ^ p := by
          refine Finset.sum_le_sum fun y hy => Real.rpow_le_rpow hX0 ?_ hp0.le
          refine le_trans ?_ (hU _ _ _ (Finset.mem_filter.mp hy).2)
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hα.le) hc.le
          push_cast; linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => Real.rpow_nonneg (lnn _) _
  have hl2 := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (V n))) => hlow x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl2
  have h6 := (hl2.trans H).trans (mul_le_mul_of_nonneg_left hup (by positivity))
  have h7 : (Fintype.card (V n) / Fintype.card (Fin (3*n) → Fin 3) : ℝ) *
      (Fintype.card (Fin (3*n) → Fin 3) * (Fintype.card (V n) * Y ^ p))
      = (Fintype.card (V n) * Fintype.card (V n) : ℝ) * Y ^ p := by field_simp
  rw [h7] at h6
  have h8 : X ^ p ≤ 2 * Y ^ p := by
    have h9 : (Fintype.card (V n) * Fintype.card (V n) : ℝ) * X ^ p ≤
        (Fintype.card (V n) * Fintype.card (V n) : ℝ) * (2 * Y ^ p) := by linarith
    exact le_of_mul_le_mul_left h9 (by positivity)
  have h9 : X ^ p ≤ (2 * Y) ^ p := by
    rw [Real.mul_rpow (by norm_num) hY0]
    refine h8.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY0 _))
    calc (2:ℝ) = 2 ^ (1:ℝ) := by simp
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h10 : X ≤ 2 * Y := (Real.rpow_le_rpow_iff hX0 (by positivity) hp0).mp h9
  refine h10.trans_eq ?_
  have h11 : 2 / η = 16 * p * (27/8) ^ n := by
    rw [hη, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [pow_mul, pow_mul, div_pow]
    norm_num
    field_simp
    try norm_num
  rw [hY, h11]; ring

lemma bdd : Bounded S0 (1 - 1/20) := by
  intro p hp Ω _ μ f α C c hα hα1 hC hc hL hU
  by_contra hcon
  push_neg at hcon
  have E := est p hp Ω μ f α C c hα hC hc hL hU
  have h1 : (27/4 : ℝ) < 8 ^ α := by
    have h2 : (27/4 : ℝ) < 8 ^ (1 - 1/20 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 20 (by positivity) ?_
      rw [← Real.rpow_natCast (8 ^ (1 - 1/20 : ℝ)) 20, ← Real.rpow_mul (by norm_num),
        show (1 - 1/20 : ℝ) * ((20:ℕ):ℝ) = ((19:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact h2.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hcon)
  set r : ℝ := 8 ^ α / (27/4) with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div (by norm_num)]; exact h1
  set Z : ℝ := 32 * p * (27/8) * (C * (7 * 2)) with hZ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Z / c) hr1
  have h3 := E k
  have h4 : ((8:ℝ) ^ k) ^ α = r ^ k * (27/4) ^ k := by
    rw [← mul_pow, hr, div_mul_cancel₀ _ (by norm_num), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  have h5 : 32 * p * (27/8) ^ (k+1) * (C * (7 * 2 ^ (k+1))) = Z * (27/4) ^ k := by
    rw [hZ, show (27/4 : ℝ) = 27/8 * 2 by norm_num, mul_pow]; ring
  rw [h4, h5, ← mul_assoc] at h3
  have h6 := le_of_mul_le_mul_right h3 (by positivity)
  rw [div_lt_iff₀ hc] at hk
  linarith
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_462290.main :=
  ⟨OMA_H_O.Aff, inferInstance, OMA_H_O.S0, OMA_H_O.S0_inv, OMA_H_O.inf, OMA_H_O.metab,
    1/20, by norm_num, OMA_H_O.bdd⟩
