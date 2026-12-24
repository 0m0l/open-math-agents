import OMAStatements.S_mo_233210
import Mathlib

-- Problem: Most visited vertex in a random walk with place dependent drift
-- Statement: statements/mo-233210.lean (declaration OMA.S_mo_233210.main)
-- Credit: @mjkang-estrella
--
-- Proof outline. The chain is a reversible nearest-neighbour walk with edge conductances
-- d(x) between exp(-16) and exp(16). For every such walk (section General), with T the
-- transition operator and pi(x) = d(x-1) + d(x):
--  * Nash inequality + energy identity give P^(2n)(z,z)^2 (n+1) <= B (lemma upper);
--  * a harmonic coordinate, a second-moment bound and Cauchy-Schwarz give
--    P^(2n)(z,z)^2 (n+1) >= A (lemma lower);
--  * odd-time returns vanish (lemma iter_parity).
-- Comparing z with 0 gives the constants c = A/B, C = B/A.

open Finset

namespace OMA.S_mo_233210


-- Finitely supported functions on ℤ and their sums

/-- `f` vanishes outside a finite interval. -/
def FS (f : ℤ → ℝ) : Prop := ∃ N : ℕ, ∀ x : ℤ, (N : ℤ) < |x| → f x = 0

lemma FS.summable {f : ℤ → ℝ} (hf : FS f) : Summable f := by
  obtain ⟨N, hN⟩ := hf
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
  intro x hx
  apply hN
  rw [Finset.mem_Icc] at hx
  rw [lt_abs]
  omega

lemma FS.mul_left {f : ℤ → ℝ} (hf : FS f) (g : ℤ → ℝ) : FS (fun x => g x * f x) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun x hx => by simp [hN x hx]⟩

lemma FS.mul_right {f : ℤ → ℝ} (hf : FS f) (g : ℤ → ℝ) : FS (fun x => f x * g x) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun x hx => by simp [hN x hx]⟩

lemma FS.add {f g : ℤ → ℝ} (hf : FS f) (hg : FS g) : FS (fun x => f x + g x) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨max N M, fun x hx => ?_⟩
  have h1 : (N : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_left N M) hx
  have h2 : (M : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_right N M) hx
  simp [hN x h1, hM x h2]

lemma FS.sub {f g : ℤ → ℝ} (hf : FS f) (hg : FS g) : FS (fun x => f x - g x) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨max N M, fun x hx => ?_⟩
  have h1 : (N : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_left N M) hx
  have h2 : (M : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_right N M) hx
  simp [hN x h1, hM x h2]

lemma FS.shift {f : ℤ → ℝ} (hf : FS f) (c : ℤ) : FS (fun x => f (x + c)) := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N + c.natAbs, fun x hx => hN _ ?_⟩
  push_cast at hx
  have := abs_sub_abs_le_abs_sub x (-c)
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

lemma FS.shift_sub {f : ℤ → ℝ} (hf : FS f) (c : ℤ) : FS (fun x => f (x - c)) := by
  have := hf.shift (-c)
  simpa [sub_eq_add_neg] using this

lemma FS.congr {f g : ℤ → ℝ} (hf : FS f) (h : ∀ x, g x = f x) : FS g := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun x hx => by rw [h x, hN x hx]⟩

lemma FS.sq {f : ℤ → ℝ} (hf : FS f) : FS (fun x => f x ^ 2) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun x hx => by simp [hN x hx]⟩

lemma FS.abs {f : ℤ → ℝ} (hf : FS f) : FS (fun x => |f x|) := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun x hx => by simp [hN x hx]⟩

lemma FS_delta (z : ℤ) : FS (fun x => if x = z then (1 : ℝ) else 0) := by
  refine ⟨z.natAbs, fun x hx => ?_⟩
  have hc : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
  rw [hc] at hx
  have : x ≠ z := by
    rintro rfl
    exact lt_irrefl _ hx
  simp [this]

lemma tsum_shift (F : ℤ → ℝ) (c : ℤ) : ∑' x, F (x + c) = ∑' x, F x :=
  (Equiv.addRight c).tsum_eq F

lemma tsum_shift_sub (F : ℤ → ℝ) (c : ℤ) : ∑' x, F (x - c) = ∑' x, F x :=
  (Equiv.subRight c).tsum_eq F

lemma tsum_add' {f g : ℤ → ℝ} (hf : FS f) (hg : FS g) :
    ∑' x, (f x + g x) = ∑' x, f x + ∑' x, g x :=
  hf.summable.tsum_add hg.summable

lemma tsum_le' {f g : ℤ → ℝ} (hf : FS f) (hg : FS g) (h : ∀ x, f x ≤ g x) :
    ∑' x, f x ≤ ∑' x, g x :=
  Summable.tsum_le_tsum h hf.summable hg.summable

/-- Cauchy–Schwarz for finitely supported functions. -/
lemma tsum_cs {f g : ℤ → ℝ} (hf : FS f) (hg : FS g) :
    (∑' x, f x * g x) ^ 2 ≤ (∑' x, f x ^ 2) * ∑' x, g x ^ 2 := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  set s := Finset.Icc (-((max N M : ℕ) : ℤ)) (max N M) with hs
  have key : ∀ x ∉ s, f x = 0 ∧ g x = 0 := by
    intro x hx
    rw [hs, Finset.mem_Icc] at hx
    have hx' : ((max N M : ℕ) : ℤ) < |x| := by rw [lt_abs]; omega
    have h1 : (N : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_left N M) hx'
    have h2 : (M : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_right N M) hx'
    exact ⟨hN x h1, hM x h2⟩
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [(key x hx).1]),
    tsum_eq_sum (s := s) (fun x hx => by simp [(key x hx).1]),
    tsum_eq_sum (s := s) (fun x hx => by simp [(key x hx).2])]
  exact Finset.sum_mul_sq_le_sq_mul_sq s f g

-- The general reversible nearest-neighbour walk with bounded conductances

/-- Hypotheses: conductances `d` between `L > 0` and `U`, and `p x = d x / (d (x-1) + d x)`. -/
structure Cond (d p : ℤ → ℝ) (L U : ℝ) : Prop where
  Lpos : 0 < L
  dL : ∀ x, L ≤ d x
  dU : ∀ x, d x ≤ U
  hp : ∀ x, p x * (d (x - 1) + d x) = d x

/-- The reversible weight `π(x) = d(x-1) + d(x)`. -/
def wt (d : ℤ → ℝ) (x : ℤ) : ℝ := d (x - 1) + d x

/-- The transition operator `T f (x) = p(x) f(x+1) + (1 - p(x)) f(x-1)`. -/
def Top (p : ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ := p x * f (x + 1) + (1 - p x) * f (x - 1)

/-- The weighted pairing `⟨f, g⟩ = ∑ π f g`. -/
noncomputable def ip (d : ℤ → ℝ) (f g : ℤ → ℝ) : ℝ := ∑' x, wt d x * f x * g x

/-- The step-two Dirichlet sum `∑ (f(x+1) - f(x-1))²`. -/
noncomputable def En (f : ℤ → ℝ) : ℝ := ∑' x, (f (x + 1) - f (x - 1)) ^ 2

section General

variable {d p : ℤ → ℝ} {L U : ℝ}

lemma Cond.LU (hc : Cond d p L U) : L ≤ U := (hc.dL 0).trans (hc.dU 0)

lemma Cond.dpos (hc : Cond d p L U) (x : ℤ) : 0 < d x := lt_of_lt_of_le hc.Lpos (hc.dL x)

lemma Cond.Upos (hc : Cond d p L U) : 0 < U := lt_of_lt_of_le hc.Lpos hc.LU

lemma Cond.wt_ge (hc : Cond d p L U) (x : ℤ) : 2 * L ≤ wt d x := by
  unfold wt; linarith [hc.dL x, hc.dL (x - 1)]

lemma Cond.wt_le (hc : Cond d p L U) (x : ℤ) : wt d x ≤ 2 * U := by
  unfold wt; linarith [hc.dU x, hc.dU (x - 1)]

lemma Cond.wt_pos (hc : Cond d p L U) (x : ℤ) : 0 < wt d x := by
  linarith [hc.wt_ge x, hc.Lpos]

lemma Cond.hp' (hc : Cond d p L U) (x : ℤ) : wt d x * p x = d x := by
  unfold wt; linarith [hc.hp x]

lemma Cond.hq' (hc : Cond d p L U) (x : ℤ) : wt d x * (1 - p x) = d (x - 1) := by
  have := hc.hp' x
  unfold wt at *; linarith

lemma Cond.p_nonneg (hc : Cond d p L U) (x : ℤ) : 0 ≤ p x := by
  have h1 := hc.hp' x
  have h2 := hc.wt_pos x
  have h3 := hc.dpos x
  by_contra h
  rw [not_le] at h
  nlinarith

lemma Cond.q_nonneg (hc : Cond d p L U) (x : ℤ) : 0 ≤ 1 - p x := by
  have h1 := hc.hq' x
  have h2 := hc.wt_pos x
  have h3 := hc.dpos (x - 1)
  by_contra h
  rw [not_le] at h
  nlinarith

lemma Top_FS {f : ℤ → ℝ} (hf : FS f) : FS (Top p f) := by
  have h1 := (hf.shift 1).mul_left p
  have h2 := (hf.shift_sub 1).mul_left (fun x => 1 - p x)
  exact (h1.add h2).congr (fun x => rfl)

lemma Top_const (c : ℝ) : Top p (fun _ => c) = fun _ => c := by
  funext x; unfold Top; ring

lemma Top_mono (hc : Cond d p L U) {f g : ℤ → ℝ} (h : ∀ x, f x ≤ g x) (x : ℤ) :
    Top p f x ≤ Top p g x := by
  unfold Top
  have := hc.p_nonneg x
  have := hc.q_nonneg x
  have := h (x + 1)
  have := h (x - 1)
  nlinarith

lemma Top_nonneg (hc : Cond d p L U) {f : ℤ → ℝ} (h : ∀ x, 0 ≤ f x) (x : ℤ) :
    0 ≤ Top p f x := by
  have := Top_mono hc (f := fun _ => 0) (g := f) h x
  rw [Top_const] at this
  exact this

/-- Self-adjointness of `T` for the weight `π`. -/
lemma ip_Top_left (hc : Cond d p L U) {f : ℤ → ℝ} (hf : FS f) (g : ℤ → ℝ) :
    ip d (Top p f) g = ip d f (Top p g) := by
  unfold ip
  have e1 : ∀ x, wt d x * Top p f x * g x =
      d x * f (x + 1) * g x + d (x - 1) * f (x - 1) * g x := by
    intro x
    unfold Top
    have h1 := hc.hp' x
    have h2 := hc.hq' x
    linear_combination (f (x + 1) * g x) * h1 + (f (x - 1) * g x) * h2
  have e2 : ∀ x, wt d x * f x * Top p g x =
      d x * f x * g (x + 1) + d (x - 1) * f x * g (x - 1) := by
    intro x
    unfold Top
    have h1 := hc.hp' x
    have h2 := hc.hq' x
    linear_combination (f x * g (x + 1)) * h1 + (f x * g (x - 1)) * h2
  simp_rw [e1, e2]
  have s1 : FS (fun x => d x * f (x + 1) * g x) :=
    ((hf.shift 1).mul_left d).mul_right g
  have s2 : FS (fun x => d (x - 1) * f (x - 1) * g x) :=
    ((hf.shift_sub 1).mul_left (fun x => d (x - 1))).mul_right g
  have s3 : FS (fun x => d x * f x * g (x + 1)) :=
    (hf.mul_left d).mul_right (fun x => g (x + 1))
  have s4 : FS (fun x => d (x - 1) * f x * g (x - 1)) :=
    (hf.mul_left (fun x => d (x - 1))).mul_right (fun x => g (x - 1))
  rw [tsum_add' s1 s2, tsum_add' s3 s4]
  have t1 : ∑' x, d x * f (x + 1) * g x = ∑' x, d (x - 1) * f x * g (x - 1) := by
    rw [← tsum_shift_sub (fun x => d x * f (x + 1) * g x) 1]
    simp
  have t2 : ∑' x, d (x - 1) * f (x - 1) * g x = ∑' x, d x * f x * g (x + 1) := by
    rw [← tsum_shift (fun x => d (x - 1) * f (x - 1) * g x) 1]
    simp
  rw [t1, t2]; ring

/-- The Dirichlet (energy) identity. -/
lemma dirichlet (hc : Cond d p L U) {f : ℤ → ℝ} (hf : FS f) :
    ip d (Top p f) (Top p f) +
      ∑' x, wt d x * p x * (1 - p x) * (f (x + 1) - f (x - 1)) ^ 2 = ip d f f := by
  unfold ip
  have sA : FS (fun x => wt d x * Top p f x * Top p f x) :=
    ((Top_FS (p := p) hf).mul_left (wt d)).mul_right (Top p f)
  have sB : FS (fun x => wt d x * p x * (1 - p x) * (f (x + 1) - f (x - 1)) ^ 2) :=
    ((hf.shift 1).sub (hf.shift_sub 1)).sq.mul_left _
  rw [← tsum_add' sA sB]
  have e1 : ∀ x, wt d x * Top p f x * Top p f x +
      wt d x * p x * (1 - p x) * (f (x + 1) - f (x - 1)) ^ 2 =
      d x * f (x + 1) ^ 2 + d (x - 1) * f (x - 1) ^ 2 := by
    intro x
    unfold Top
    have h1 := hc.hp' x
    have h2 := hc.hq' x
    linear_combination (f (x + 1) ^ 2) * h1 + (f (x - 1) ^ 2) * h2
  simp_rw [e1]
  have s1 : FS (fun x => d x * f (x + 1) ^ 2) := (hf.shift 1).sq.mul_left d
  have s2 : FS (fun x => d (x - 1) * f (x - 1) ^ 2) :=
    (hf.shift_sub 1).sq.mul_left (fun x => d (x - 1))
  rw [tsum_add' s1 s2]
  have t1 : ∑' x, d x * f (x + 1) ^ 2 = ∑' x, d (x - 1) * f x ^ 2 := by
    rw [← tsum_shift_sub (fun x => d x * f (x + 1) ^ 2) 1]
    simp
  have t2 : ∑' x, d (x - 1) * f (x - 1) ^ 2 = ∑' x, d x * f x ^ 2 := by
    rw [← tsum_shift (fun x => d (x - 1) * f (x - 1) ^ 2) 1]
    simp
  rw [t1, t2]
  have s3 : FS (fun x => d (x - 1) * f x ^ 2) := hf.sq.mul_left _
  have s4 : FS (fun x => d x * f x ^ 2) := hf.sq.mul_left _
  rw [← tsum_add' s3 s4]
  congr 1
  funext x
  unfold wt; ring

lemma Cond.wpq_ge (hc : Cond d p L U) (x : ℤ) :
    L ^ 2 / (2 * U) ≤ wt d x * p x * (1 - p x) := by
  have h1 := hc.hp' x
  have h2 := hc.hq' x
  have hw := hc.wt_pos x
  have hwU := hc.wt_le x
  have hU := hc.Upos
  have key : wt d x * (wt d x * p x * (1 - p x)) = d x * d (x - 1) := by
    rw [← h1, ← h2]; ring
  have hdd : L ^ 2 ≤ d x * d (x - 1) := by
    have := hc.dL x; have := hc.dL (x - 1); have := hc.Lpos
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hpq : 0 ≤ wt d x * p x * (1 - p x) := by
    have := hc.p_nonneg x; have := hc.q_nonneg x; positivity
  nlinarith

/-- Energy inequality: `⟨Tf,Tf⟩ + κ E(f) ≤ ⟨f,f⟩` with `κ = L²/(2U)`. -/
lemma energy (hc : Cond d p L U) {f : ℤ → ℝ} (hf : FS f) :
    ip d (Top p f) (Top p f) + L ^ 2 / (2 * U) * En f ≤ ip d f f := by
  rw [← dirichlet hc hf]
  gcongr
  unfold En
  rw [← tsum_mul_left]
  apply tsum_le'
  · exact ((hf.shift 1).sub (hf.shift_sub 1)).sq.mul_left _
  · exact ((hf.shift 1).sub (hf.shift_sub 1)).sq.mul_left _
  · intro x
    exact mul_le_mul_of_nonneg_right (hc.wpq_ge x) (sq_nonneg _)

end General

-- Part 2: a one-dimensional Nash inequality

/-- A finite sum of a nonnegative finitely supported function along an injective sequence is at
most its total sum. -/
lemma sum_inj_le_tsum {F : ℤ → ℝ} (hF : FS F) (h0 : ∀ x, 0 ≤ F x) (φ : ℕ → ℤ)
    (hφ : Function.Injective φ) (K : ℕ) :
    ∑ k ∈ range K, F (φ k) ≤ ∑' x, F x := by
  rw [← Finset.sum_image (f := F) (g := φ) (fun a _ b _ h => hφ h)]
  exact Summable.sum_le_tsum _ (fun i _ => h0 i) hF.summable

lemma En_nonneg (f : ℤ → ℝ) : 0 ≤ En f := tsum_nonneg (fun _ => sq_nonneg _)

/-- Pointwise bound: `g(x)⁴ ≤ 4 · E(g) · ∑ g²`. -/
lemma nash_point {g : ℤ → ℝ} (hg : FS g) (x : ℤ) :
    g x ^ 4 ≤ 4 * En g * ∑' y, g y ^ 2 := by
  obtain ⟨N, hN⟩ := id hg
  set K : ℕ := N + x.natAbs + 1 with hK
  have hzero : g (x - 2 * (K : ℤ)) = 0 := by
    apply hN
    rw [hK]
    push_cast
    rw [lt_abs]
    right
    have := le_abs_self x
    have := abs_nonneg x
    linarith
  set a : ℕ → ℝ := fun k => g (x - 2 * (k : ℤ)) with ha
  have tele : ∑ k ∈ range K, (a k ^ 2 - a (k + 1) ^ 2) = g x ^ 2 := by
    rw [Finset.sum_range_sub' (fun k => a k ^ 2) K]
    simp [ha, hzero]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range K) (fun k => a k - a (k + 1))
    (fun k => a k + a (k + 1))
  have e1 : ∑ k ∈ range K, (a k - a (k + 1)) * (a k + a (k + 1)) = g x ^ 2 := by
    rw [← tele]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [e1] at cs
  -- the differences
  have hE : ∑ k ∈ range K, (a k - a (k + 1)) ^ 2 ≤ En g := by
    have hF : FS (fun y => (g (y + 1) - g (y - 1)) ^ 2) := ((hg.shift 1).sub (hg.shift_sub 1)).sq
    have := sum_inj_le_tsum hF (fun _ => sq_nonneg _) (fun k => x - 2 * (k : ℤ) - 1)
      (by intro i j h; simp only at h; omega) K
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro k _
    simp only [ha]
    congr 2
    · congr 1; ring
    · congr 1; push_cast; ring
  have hS1 : ∑ k ∈ range K, a k ^ 2 ≤ ∑' y, g y ^ 2 := by
    have := sum_inj_le_tsum hg.sq (fun _ => sq_nonneg _) (fun k => x - 2 * (k : ℤ))
      (by intro i j h; simp only at h; omega) K
    simpa [ha] using this
  have hS2 : ∑ k ∈ range K, a (k + 1) ^ 2 ≤ ∑' y, g y ^ 2 := by
    have := sum_inj_le_tsum hg.sq (fun _ => sq_nonneg _) (fun k => x - 2 * ((k : ℤ) + 1))
      (by intro i j h; simp only at h; omega) K
    simpa [ha] using this
  have hB : ∑ k ∈ range K, (a k + a (k + 1)) ^ 2 ≤ 4 * ∑' y, g y ^ 2 := by
    have h2 : ∑ k ∈ range K, (a k + a (k + 1)) ^ 2 ≤
        ∑ k ∈ range K, (2 * a k ^ 2 + 2 * a (k + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro k _
      nlinarith [sq_nonneg (a k - a (k + 1))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  have hEn := En_nonneg g
  have hsq : 0 ≤ ∑ k ∈ range K, (a k - a (k + 1)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq2 : 0 ≤ ∑ k ∈ range K, (a k + a (k + 1)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc g x ^ 4 = (g x ^ 2) ^ 2 := by ring
    _ ≤ (∑ k ∈ range K, (a k - a (k + 1)) ^ 2) * ∑ k ∈ range K, (a k + a (k + 1)) ^ 2 := cs
    _ ≤ En g * (4 * ∑' y, g y ^ 2) := mul_le_mul hE hB hsq2 hEn
    _ = 4 * En g * ∑' y, g y ^ 2 := by ring

/-- The Nash inequality `(∑ g²)³ ≤ 4 (∑ |g|)⁴ E(g)`. -/
lemma nash {g : ℤ → ℝ} (hg : FS g) :
    (∑' y, g y ^ 2) ^ 3 ≤ 4 * (∑' y, |g y|) ^ 4 * En g := by
  obtain ⟨N, hN⟩ := id hg
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image (Finset.Icc (-(N : ℤ)) N) (fun y => |g y|)
    ⟨0, by simp⟩
  have hmax : ∀ y, |g y| ≤ |g x0| := by
    intro y
    by_cases hy : y ∈ Finset.Icc (-(N : ℤ)) N
    · exact hx0 y hy
    · rw [Finset.mem_Icc] at hy
      rw [hN y (by rw [lt_abs]; omega)]
      simp
  set S := ∑' y, g y ^ 2 with hSdef
  set A := ∑' y, |g y| with hAdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun _ => sq_nonneg _)
  have hA0 : 0 ≤ A := tsum_nonneg (fun _ => abs_nonneg _)
  have hEn := En_nonneg g
  have hSA : S ≤ A * |g x0| := by
    rw [hSdef, hAdef, ← tsum_mul_right]
    apply tsum_le' hg.sq (hg.abs.mul_right _)
    intro y
    rw [← sq_abs]
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hmax y) (abs_nonneg _)
  have hpt := nash_point hg x0
  have h4 : S ^ 4 ≤ A ^ 4 * (4 * En g * S) := by
    have : S ^ 4 ≤ (A * |g x0|) ^ 4 := pow_le_pow_left₀ hS0 hSA 4
    rw [mul_pow] at this
    have hg4 : |g x0| ^ 4 = g x0 ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hg4] at this
    exact this.trans (mul_le_mul_of_nonneg_left hpt (by positivity))
  rcases hS0.lt_or_eq with hpos | hzero
  · have : S ^ 3 * S ≤ (4 * A ^ 4 * En g) * S := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]
    positivity



-- Part 3: iterates of `T`, mass, returns, and the upper bound

/-- The indicator of the point `z`. -/
def delta (z : ℤ) (x : ℤ) : ℝ := if x = z then 1 else 0

section Iter

variable {d p : ℤ → ℝ} {L U : ℝ}

lemma FS_iterate {f : ℤ → ℝ} (hf : FS f) (m : ℕ) : FS ((Top p)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact Top_FS ih

lemma FS_delta' (z : ℤ) : FS (delta z) := FS_delta z

lemma FS_iter (z : ℤ) (m : ℕ) : FS ((Top p)^[m] (delta z)) := FS_iterate (FS_delta' z) m

lemma iter_nonneg (hc : Cond d p L U) (z : ℤ) (m : ℕ) (x : ℤ) :
    0 ≤ (Top p)^[m] (delta z) x := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id]
    unfold delta; split_ifs <;> norm_num
  | succ m ih => rw [Function.iterate_succ_apply']; exact Top_nonneg hc ih x

lemma ip_iter (hc : Cond d p L U) {f : ℤ → ℝ} (hf : FS f) (m : ℕ) (g : ℤ → ℝ) :
    ip d ((Top p)^[m] f) g = ip d f ((Top p)^[m] g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ip_Top_left hc (FS_iterate hf m), ih,
      Function.iterate_succ_apply]

lemma ip_delta (z : ℤ) (g : ℤ → ℝ) : ip d (delta z) g = wt d z * g z := by
  unfold ip delta
  rw [tsum_eq_single z (fun b hb => by simp [hb])]
  simp

lemma iter_const (m : ℕ) (c : ℝ) : (Top p)^[m] (fun _ => c) = fun _ => c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Top_const]

lemma mass (hc : Cond d p L U) (z : ℤ) (m : ℕ) :
    ip d ((Top p)^[m] (delta z)) (fun _ => 1) = wt d z := by
  rw [ip_iter hc (FS_delta' z) m, iter_const, ip_delta]; ring

lemma sum_iter_le (hc : Cond d p L U) (z : ℤ) (m : ℕ) :
    ∑' x, (Top p)^[m] (delta z) x ≤ U / L := by
  have hm := mass hc z m
  unfold ip at hm
  have hf := FS_iter (p := p) z m
  have h1 : ∑' x, 2 * L * (Top p)^[m] (delta z) x ≤
      ∑' x, wt d x * (Top p)^[m] (delta z) x * 1 := by
    apply tsum_le' (hf.mul_left _) ((hf.mul_left _).mul_right _)
    intro x
    have := hc.wt_ge x
    have := iter_nonneg hc z m x
    nlinarith
  rw [tsum_mul_left, hm] at h1
  have hL := hc.Lpos
  have hw := hc.wt_le z
  rw [le_div_iff₀ hL]
  nlinarith

/-- `uu z m = ⟨T^m δ_z, T^m δ_z⟩`. -/
noncomputable def uu (d p : ℤ → ℝ) (z : ℤ) (m : ℕ) : ℝ :=
  ip d ((Top p)^[m] (delta z)) ((Top p)^[m] (delta z))

lemma ret_eq (hc : Cond d p L U) (z : ℤ) (n : ℕ) :
    uu d p z n = wt d z * (Top p)^[2 * n] (delta z) z := by
  unfold uu
  rw [ip_iter hc (FS_delta' z), ip_delta, ← Function.iterate_add_apply, two_mul]

lemma uu_nonneg (hc : Cond d p L U) (z : ℤ) (m : ℕ) : 0 ≤ uu d p z m := by
  unfold uu ip
  apply tsum_nonneg
  intro x
  have := hc.wt_pos x
  have := iter_nonneg hc z m x
  positivity

lemma uu_zero (z : ℤ) : uu d p z 0 = wt d z := by
  unfold uu
  simp only [Function.iterate_zero, id]
  rw [ip_delta]; unfold delta; simp

/-- The key decrease `u_{m+1} + α u_m³ ≤ u_m`, with `α = L⁶/(64 U⁸)`. -/
lemma step_ineq (hc : Cond d p L U) (z : ℤ) (m : ℕ) :
    uu d p z (m + 1) + L ^ 6 / (64 * U ^ 8) * uu d p z m ^ 3 ≤ uu d p z m := by
  set f := (Top p)^[m] (delta z) with hfdef
  have hf : FS f := FS_iter z m
  have hen := energy hc hf
  have e1 : ip d (Top p f) (Top p f) = uu d p z (m + 1) := by
    unfold uu; rw [Function.iterate_succ_apply']
  have e0 : ip d f f = uu d p z m := rfl
  rw [e1, e0] at hen
  have hnash := nash hf
  set S := ∑' y, f y ^ 2 with hS
  set A := ∑' y, |f y| with hA
  set E := En f with hE
  set u := uu d p z m with hu
  have hL := hc.Lpos
  have hU := hc.Upos
  have hA_eq : A = ∑' y, f y := by
    rw [hA]; congr 1; funext y; exact abs_of_nonneg (iter_nonneg hc z m y)
  have hA_le : A ≤ U / L := by rw [hA_eq]; exact sum_iter_le hc z m
  have hA0 : 0 ≤ A := tsum_nonneg (fun _ => abs_nonneg _)
  have hE0 : 0 ≤ E := En_nonneg f
  have hu0 : 0 ≤ u := uu_nonneg hc z m
  have huS : u ≤ 2 * U * S := by
    change ip d f f ≤ 2 * U * S
    unfold ip
    rw [hS, ← tsum_mul_left]
    apply tsum_le' ((hf.mul_left _).mul_right _) (hf.sq.mul_left _)
    intro x
    have := hc.wt_le x
    have : f x * f x = f x ^ 2 := by ring
    nlinarith [sq_nonneg (f x)]
  have hA4 : A ^ 4 ≤ (U / L) ^ 4 := pow_le_pow_left₀ hA0 hA_le 4
  have hu3 : u ^ 3 ≤ (2 * U * S) ^ 3 := pow_le_pow_left₀ hu0 huS 3
  have key : u ^ 3 ≤ 32 * U ^ 3 * (U / L) ^ 4 * E := by
    calc u ^ 3 ≤ (2 * U * S) ^ 3 := hu3
      _ = 8 * U ^ 3 * S ^ 3 := by ring
      _ ≤ 8 * U ^ 3 * (4 * A ^ 4 * E) := by gcongr
      _ ≤ 8 * U ^ 3 * (4 * (U / L) ^ 4 * E) := by gcongr
      _ = 32 * U ^ 3 * (U / L) ^ 4 * E := by ring
  have key2 : L ^ 6 / (64 * U ^ 8) * u ^ 3 ≤ L ^ 2 / (2 * U) * E := by
    calc L ^ 6 / (64 * U ^ 8) * u ^ 3 ≤ L ^ 6 / (64 * U ^ 8) * (32 * U ^ 3 * (U / L) ^ 4 * E) := by
          gcongr
      _ = L ^ 2 / (2 * U) * E := by
          field_simp
          ring
  linarith

lemma ode_step {a b α c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hab : b + α * a ^ 3 ≤ a) (ih : a ^ 2 * c ≤ 1) : b ^ 2 * (c + α) ≤ 1 := by
  rcases hb.lt_or_eq with hb' | hb'
  · have hab' : b ≤ a := by nlinarith [pow_nonneg ha 3]
    have ha' : 0 < a := lt_of_lt_of_le hb' hab'
    have h1 : a * b ^ 2 * (a ^ 2 * c) ≤ a * b ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ a * b ^ 2)]
    have h2 : α * a ^ 3 * b ^ 2 ≤ (a - b) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b)
    have h3 : 2 * a * b ^ 2 - b ^ 3 ≤ a ^ 3 := by
      have : 0 ≤ (a - b) * (a ^ 2 + a * b - b ^ 2) := by
        apply mul_nonneg (by linarith)
        nlinarith
      nlinarith
    have h4 : a ^ 3 * (b ^ 2 * (c + α)) ≤ a ^ 3 * 1 := by
      have : a ^ 3 * (b ^ 2 * (c + α)) = a * b ^ 2 * (a ^ 2 * c) + α * a ^ 3 * b ^ 2 := by ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_left h4 (pow_pos ha' 3)
  · rw [← hb']; norm_num

lemma ode (hc : Cond d p L U) (z : ℤ) (m : ℕ) :
    uu d p z m ^ 2 * (1 / (4 * U ^ 2) + L ^ 6 / (64 * U ^ 8) * m) ≤ 1 := by
  have hL := hc.Lpos
  have hU := hc.Upos
  induction m with
  | zero =>
    rw [uu_zero]
    have h1 := hc.wt_le z
    have h0 := hc.wt_pos z
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    nlinarith
  | succ m ih =>
    have := ode_step (uu_nonneg hc z m) (uu_nonneg hc z (m + 1)) (by positivity)
      (step_ineq hc z m) ih
    push_cast
    linarith [this, show 1 / (4 * U ^ 2) + L ^ 6 / (64 * U ^ 8) * ((m : ℝ) + 1) =
      1 / (4 * U ^ 2) + L ^ 6 / (64 * U ^ 8) * m + L ^ 6 / (64 * U ^ 8) by ring]

/-- The constant of the upper bound. -/
noncomputable def betaC (L U : ℝ) : ℝ := min (1 / (4 * U ^ 2)) (L ^ 6 / (64 * U ^ 8))

/-- Upper bound: `P^{2m}(z,z)² (m+1) ≤ 1/(4 L² β)`. -/
lemma upper (hc : Cond d p L U) (z : ℤ) (m : ℕ) :
    ((Top p)^[2 * m] (delta z) z) ^ 2 * ((m : ℝ) + 1) ≤ 1 / (4 * L ^ 2 * betaC L U) := by
  have hL := hc.Lpos
  have hU := hc.Upos
  have hβ : 0 < betaC L U := by unfold betaC; positivity
  have hβ1 : betaC L U ≤ 1 / (4 * U ^ 2) := min_le_left _ _
  have hβ2 : betaC L U ≤ L ^ 6 / (64 * U ^ 8) := min_le_right _ _
  set r := (Top p)^[2 * m] (delta z) z with hr
  have hret := ret_eq hc z m
  rw [← hr] at hret
  have hode := ode hc z m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlow : betaC L U * ((m : ℝ) + 1) ≤ 1 / (4 * U ^ 2) + L ^ 6 / (64 * U ^ 8) * m := by
    nlinarith
  have hu2 : uu d p z m ^ 2 * (betaC L U * ((m : ℝ) + 1)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hlow (sq_nonneg _)) hode
  rw [hret] at hu2
  have hw := hc.wt_ge z
  have hw2 : 4 * L ^ 2 ≤ wt d z ^ 2 := by nlinarith
  have hr2 : 0 ≤ r ^ 2 * ((m : ℝ) + 1) := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc r ^ 2 * ((m : ℝ) + 1) * (4 * L ^ 2 * betaC L U)
      = (r ^ 2 * ((m : ℝ) + 1) * betaC L U) * (4 * L ^ 2) := by ring
    _ ≤ (r ^ 2 * ((m : ℝ) + 1) * betaC L U) * wt d z ^ 2 := by
        apply mul_le_mul_of_nonneg_left hw2; positivity
    _ = (wt d z * r) ^ 2 * (betaC L U * ((m : ℝ) + 1)) := by ring
    _ ≤ 1 := hu2

end Iter


-- Part 4: the lower bound

/-- Weighted Cauchy–Schwarz for finitely supported functions. -/
lemma tsum_cs_w {w a b : ℤ → ℝ} (hw : ∀ x, 0 ≤ w x) (ha : FS a) (hb : FS b) :
    (∑' x, w x * a x * b x) ^ 2 ≤ (∑' x, w x * a x * a x) * ∑' x, w x * b x * b x := by
  obtain ⟨N, hN⟩ := ha
  obtain ⟨M, hM⟩ := hb
  set s := Finset.Icc (-((max N M : ℕ) : ℤ)) (max N M) with hs
  have key : ∀ x ∉ s, a x = 0 ∧ b x = 0 := by
    intro x hx
    rw [hs, Finset.mem_Icc] at hx
    have hx' : ((max N M : ℕ) : ℤ) < |x| := by rw [lt_abs]; omega
    have h1 : (N : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_left N M) hx'
    have h2 : (M : ℤ) < |x| := lt_of_le_of_lt (by exact_mod_cast le_max_right N M) hx'
    exact ⟨hN x h1, hM x h2⟩
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [(key x hx).1]),
    tsum_eq_sum (s := s) (fun x hx => by simp [(key x hx).1]),
    tsum_eq_sum (s := s) (fun x hx => by simp [(key x hx).2])]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _; rw [mul_assoc]; exact mul_nonneg (hw i) (mul_self_nonneg _)
  · intro i _; rw [mul_assoc]; exact mul_nonneg (hw i) (mul_self_nonneg _)
  · intro i _; apply le_of_eq; ring

/-- A harmonic coordinate: `hco (x+1) - hco x = 1 / d x`. -/
noncomputable def hco (d : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑ i ∈ Finset.Ico 0 x, 1 / d i - ∑ i ∈ Finset.Ico x 0, 1 / d i

lemma hco_succ (d : ℤ → ℝ) (x : ℤ) : hco d (x + 1) = hco d x + 1 / d x := by
  unfold hco
  rcases le_or_gt 0 x with hx | hx
  · rw [Finset.Ico_eq_empty_of_le (show (0 : ℤ) ≤ x + 1 by omega),
      Finset.Ico_eq_empty_of_le hx]
    rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one hx]
    simp
  · rw [Finset.Ico_eq_empty_of_le (show x + 1 ≤ 0 by omega),
      Finset.Ico_eq_empty_of_le hx.le]
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hx, Finset.sum_insert (by simp)]
    simp

lemma hco_pred (d : ℤ → ℝ) (x : ℤ) : hco d (x - 1) = hco d x - 1 / d (x - 1) := by
  have := hco_succ d (x - 1)
  rw [sub_add_cancel] at this
  linarith

section Lower

variable {d p : ℤ → ℝ} {L U : ℝ}

lemma hco_gap_nat (hc : Cond d p L U) (x : ℤ) (k : ℕ) :
    (k : ℝ) / U ≤ hco d (x + k) - hco d x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hco_succ d (x + k)
    have h2 : (1 : ℝ) / U ≤ 1 / d (x + k) :=
      one_div_le_one_div_of_le (hc.dpos _) (hc.dU _)
    push_cast
    rw [← add_assoc, h1]
    have : ((k : ℝ) + 1) / U = (k : ℝ) / U + 1 / U := by ring
    linarith

lemma hco_gap (hc : Cond d p L U) {x y : ℤ} (h : x ≤ y) :
    ((y - x : ℤ) : ℝ) / U ≤ hco d y - hco d x := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  have := hco_gap_nat hc x k
  rw [← hk]
  simpa using this

/-- The squared harmonic distance from `z`. -/
noncomputable def vv (d : ℤ → ℝ) (z : ℤ) (x : ℤ) : ℝ := (hco d x - hco d z) ^ 2

lemma vv_ge (hc : Cond d p L U) (z x : ℤ) (M : ℕ) (hM : (M : ℤ) ≤ |x - z|) :
    ((M : ℝ) / U) ^ 2 ≤ vv d z x := by
  unfold vv
  have hU := hc.Upos
  have hM0 : (0 : ℝ) ≤ (M : ℝ) / U := by positivity
  rcases le_total z x with h | h
  · have g := hco_gap hc h
    have hM' : (M : ℝ) ≤ ((x - z : ℤ) : ℝ) := by
      rw [abs_of_nonneg (by omega)] at hM; exact_mod_cast hM
    have : (M : ℝ) / U ≤ hco d x - hco d z :=
      le_trans (div_le_div_of_nonneg_right hM' hU.le) g
    exact pow_le_pow_left₀ hM0 this 2
  · have g := hco_gap hc h
    have hM' : (M : ℝ) ≤ ((z - x : ℤ) : ℝ) := by
      rw [abs_of_nonpos (by omega)] at hM
      have : (M : ℤ) ≤ z - x := by linarith
      exact_mod_cast this
    have : (M : ℝ) / U ≤ hco d z - hco d x :=
      le_trans (div_le_div_of_nonneg_right hM' hU.le) g
    have h2 := pow_le_pow_left₀ hM0 this 2
    have : (hco d x - hco d z) ^ 2 = (hco d z - hco d x) ^ 2 := by ring
    rw [this]; exact h2

lemma Top_vv (hc : Cond d p L U) (z x : ℤ) :
    Top p (vv d z) x ≤ vv d z x + 1 / L ^ 2 := by
  unfold Top vv
  rw [hco_succ, hco_pred]
  have hL := hc.Lpos
  set a := hco d x - hco d z with ha
  set e1 := 1 / d x with he1
  set e2 := 1 / d (x - 1) with he2
  have hw := hc.wt_pos x
  have hpe1 : p x * e1 = 1 / wt d x := by
    rw [he1, eq_div_iff hw.ne']
    have := hc.hp' x
    have hd := hc.dpos x
    field_simp
    linarith
  have hpe2 : (1 - p x) * e2 = 1 / wt d x := by
    rw [he2, eq_div_iff hw.ne']
    have := hc.hq' x
    have hd := hc.dpos (x - 1)
    field_simp
    linarith
  have hb1 : e1 ^ 2 ≤ 1 / L ^ 2 := by
    have h0 : 0 ≤ e1 := by rw [he1]; exact le_of_lt (one_div_pos.mpr (hc.dpos x))
    have h1 : e1 ≤ 1 / L := one_div_le_one_div_of_le hL (hc.dL x)
    calc e1 ^ 2 ≤ (1 / L) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 / L ^ 2 := by rw [div_pow, one_pow]
  have hb2 : e2 ^ 2 ≤ 1 / L ^ 2 := by
    have h0 : 0 ≤ e2 := by rw [he2]; exact le_of_lt (one_div_pos.mpr (hc.dpos (x - 1)))
    have h1 : e2 ≤ 1 / L := one_div_le_one_div_of_le hL (hc.dL (x - 1))
    calc e2 ^ 2 ≤ (1 / L) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 / L ^ 2 := by rw [div_pow, one_pow]
  have expand : p x * (hco d x + e1 - hco d z) ^ 2 + (1 - p x) * (hco d x - e2 - hco d z) ^ 2 =
      a ^ 2 + 2 * a * (p x * e1 - (1 - p x) * e2) + (p x * e1 ^ 2 + (1 - p x) * e2 ^ 2) := by
    rw [ha]; ring
  rw [expand, hpe1, hpe2, sub_self, mul_zero, add_zero]
  have hp0 := hc.p_nonneg x
  have hq0 := hc.q_nonneg x
  have : p x * e1 ^ 2 + (1 - p x) * e2 ^ 2 ≤ p x * (1 / L ^ 2) + (1 - p x) * (1 / L ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left hb1 hp0) (mul_le_mul_of_nonneg_left hb2 hq0)
  have e : p x * (1 / L ^ 2) + (1 - p x) * (1 / L ^ 2) = 1 / L ^ 2 := by ring
  linarith

lemma iter_vv (hc : Cond d p L U) (z : ℤ) (n : ℕ) (x : ℤ) :
    (Top p)^[n] (vv d z) x ≤ vv d z x + n / L ^ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc Top p ((Top p)^[n] (vv d z)) x ≤ Top p (fun y => vv d z y + n / L ^ 2) x :=
          Top_mono hc ih x
      _ = Top p (vv d z) x + n / L ^ 2 := by unfold Top; ring
      _ ≤ vv d z x + 1 / L ^ 2 + n / L ^ 2 := by linarith [Top_vv hc z x]
      _ = vv d z x + ((n + 1 : ℕ) : ℝ) / L ^ 2 := by push_cast; ring

lemma second_moment (hc : Cond d p L U) (z : ℤ) (n : ℕ) :
    ip d ((Top p)^[n] (delta z)) (vv d z) ≤ wt d z * (n / L ^ 2) := by
  rw [ip_iter hc (FS_delta' z), ip_delta]
  have h := iter_vv hc z n z
  have h0 : vv d z z = 0 := by unfold vv; simp
  rw [h0, zero_add] at h
  exact mul_le_mul_of_nonneg_left h (hc.wt_pos z).le

/-- Linearity of the pairing in its second argument (first argument finitely supported). -/
lemma ip_lin (f g₁ g₂ : ℤ → ℝ) (hf : FS f) (a b : ℝ) :
    ip d f (fun x => a * g₁ x + b * g₂ x) = a * ip d f g₁ + b * ip d f g₂ := by
  unfold ip
  have s1 : FS (fun x => a * (wt d x * f x * g₁ x)) :=
    ((hf.mul_left (wt d)).mul_right g₁).mul_left (fun _ => a)
  have s2 : FS (fun x => b * (wt d x * f x * g₂ x)) :=
    ((hf.mul_left (wt d)).mul_right g₂).mul_left (fun _ => b)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_add' s1 s2]
  congr 1; funext x; ring

/-- The indicator of the window `[z - M, z + M]`. -/
def win (z : ℤ) (M : ℕ) (x : ℤ) : ℝ := if z - M ≤ x ∧ x ≤ z + M then 1 else 0

lemma win_in {z x : ℤ} {M : ℕ} (h : z - M ≤ x ∧ x ≤ z + M) : win z M x = 1 := if_pos h

lemma win_out {z x : ℤ} {M : ℕ} (h : ¬ (z - M ≤ x ∧ x ≤ z + M)) : win z M x = 0 := if_neg h

lemma FS_win (z : ℤ) (M : ℕ) : FS (win z M) := by
  refine ⟨z.natAbs + M, fun x hx => ?_⟩
  push_cast at hx
  apply win_out
  rintro ⟨h1, h2⟩
  have : |x| ≤ |z| + M := abs_le.mpr ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
  linarith

lemma ip_win_le (hc : Cond d p L U) (z : ℤ) (M : ℕ) :
    ip d (win z M) (win z M) ≤ 2 * U * (2 * M + 1) := by
  unfold ip
  have hzero : ∀ x ∉ Finset.Icc (z - M) (z + M), wt d x * win z M x * win z M x = 0 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [win_out hx]; ring
  rw [tsum_eq_sum hzero]
  have hle : ∀ x ∈ Finset.Icc (z - M) (z + M), wt d x * win z M x * win z M x ≤ 2 * U := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [win_in hx, mul_one, mul_one]
    exact hc.wt_le x
  have := Finset.sum_le_sum hle
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul] at this
  have hcard : (((z + M + 1 - (z - M)).toNat : ℕ) : ℝ) = 2 * M + 1 := by
    have : z + M + 1 - (z - M) = 2 * (M : ℤ) + 1 := by ring
    rw [this]
    have h2 : (2 * (M : ℤ) + 1).toNat = 2 * M + 1 := by omega
    rw [h2]; push_cast; ring
  rw [hcard] at this
  linarith

/-- Outside the window the squared harmonic distance is large. -/
lemma win_pt (hc : Cond d p L U) (z : ℤ) (n M : ℕ)
    (hcond : 2 * ((n : ℝ) + 1) * U ^ 2 ≤ L ^ 2 * (M : ℝ) ^ 2) (x : ℤ) :
    1 * 1 + (-(L ^ 2 / (2 * ((n : ℝ) + 1)))) * vv d z x ≤ win z M x := by
  have hL := hc.Lpos
  have hU := hc.Upos
  set θ : ℝ := L ^ 2 / (2 * ((n : ℝ) + 1)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  by_cases hx : z - M ≤ x ∧ x ≤ z + M
  · rw [win_in hx]
    have : 0 ≤ vv d z x := by unfold vv; positivity
    nlinarith
  · rw [win_out hx]
    have hMx : (M : ℤ) ≤ |x - z| := by
      rw [not_and_or] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hv := vv_ge hc z x M hMx
    have hθM : 1 ≤ θ * ((M : ℝ) / U) ^ 2 := by
      rw [hθ, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hv hθ0]

/-- At least half of the weighted mass of `T^n δ_z` lies in the window. -/
lemma win_mass (hc : Cond d p L U) (z : ℤ) (n M : ℕ)
    (hcond : 2 * ((n : ℝ) + 1) * U ^ 2 ≤ L ^ 2 * (M : ℝ) ^ 2) :
    wt d z / 2 ≤ ip d ((Top p)^[n] (delta z)) (win z M) := by
  have hL := hc.Lpos
  set f := (Top p)^[n] (delta z) with hfdef
  have hf : FS f := FS_iter z n
  have hf0 : ∀ x, 0 ≤ f x := iter_nonneg hc z n
  set θ : ℝ := L ^ 2 / (2 * ((n : ℝ) + 1)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have h1 : ip d f (fun x => 1 * 1 + (-θ) * vv d z x) ≤ ip d f (win z M) := by
    unfold ip
    apply tsum_le' ((hf.mul_left _).mul_right _) ((hf.mul_left _).mul_right _)
    intro x
    have := hc.wt_pos x
    have := hf0 x
    exact mul_le_mul_of_nonneg_left (win_pt hc z n M hcond x) (by positivity)
  rw [ip_lin f (fun _ => 1) (vv d z) hf 1 (-θ), mass hc z n] at h1
  have h2 := second_moment hc z n
  have hw := hc.wt_pos z
  have h3 : θ * (wt d z * (n / L ^ 2)) ≤ wt d z / 2 := by
    have e : θ * (wt d z * (n / L ^ 2)) = wt d z / 2 * ((n : ℝ) / (n + 1)) := by
      rw [hθ]; field_simp
    rw [e]
    have : (n : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 hθ0
  linarith

/-- The window size used in the lower bound. -/
noncomputable def kC (L U : ℝ) : ℕ := ⌈2 * U / L⌉₊

lemma lower_core (hc : Cond d p L U) (z : ℤ) (n M : ℕ)
    (hcond : 2 * ((n : ℝ) + 1) * U ^ 2 ≤ L ^ 2 * (M : ℝ) ^ 2) :
    L / (4 * U * (2 * M + 1)) ≤ (Top p)^[2 * n] (delta z) z := by
  have hL := hc.Lpos
  have hU := hc.Upos
  set f := (Top p)^[n] (delta z) with hfdef
  have hf : FS f := FS_iter z n
  have hwin := win_mass hc z n M hcond
  have hcs : (ip d f (win z M)) ^ 2 ≤ ip d f f * ip d (win z M) (win z M) :=
    tsum_cs_w (fun x => (hc.wt_pos x).le) hf (FS_win z M)
  have hwinw := ip_win_le hc z M
  set r := (Top p)^[2 * n] (delta z) z with hr
  have hret : ip d f f = wt d z * r := ret_eq hc z n
  have hw := hc.wt_pos z
  have hwL := hc.wt_ge z
  have hr0 : 0 ≤ ip d f f := uu_nonneg hc z n
  have h1 : (wt d z / 2) ^ 2 ≤ (ip d f (win z M)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hwin 2
  have h2 : ip d f f * ip d (win z M) (win z M) ≤ ip d f f * (2 * U * (2 * M + 1)) :=
    mul_le_mul_of_nonneg_left hwinw hr0
  rw [hret] at h2 hcs
  have hsq : wt d z * (wt d z / 4) ≤ wt d z * (r * (2 * U * (2 * M + 1))) := by
    have : wt d z * (wt d z / 4) = (wt d z / 2) ^ 2 := by ring
    rw [this]
    have : wt d z * (r * (2 * U * (2 * M + 1))) = wt d z * r * (2 * U * (2 * M + 1)) := by ring
    rw [this]
    linarith
  have h3 := le_of_mul_le_mul_left hsq hw
  rw [div_le_iff₀ (by positivity)]
  have : r * (4 * U * (2 * M + 1)) = 2 * (r * (2 * U * (2 * M + 1))) := by ring
  rw [this]
  linarith

/-- Lower bound: `L² / (288 U² k²) ≤ P^{2n}(z,z)² (n+1)`. -/
lemma lower (hc : Cond d p L U) (z : ℤ) (n : ℕ) :
    L ^ 2 / (288 * U ^ 2 * (kC L U : ℝ) ^ 2) ≤
      ((Top p)^[2 * n] (delta z) z) ^ 2 * ((n : ℝ) + 1) := by
  have hL := hc.Lpos
  have hU := hc.Upos
  set k := kC L U with hk
  have hk1 : 2 * U / L ≤ (k : ℝ) := Nat.le_ceil _
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hk1' : (1 : ℝ) ≤ k := by
    have : 0 < k := by exact_mod_cast hkpos
    exact_mod_cast this
  have hkL : 2 * U ≤ (k : ℝ) * L := by rwa [div_le_iff₀ hL] at hk1
  set s := Nat.sqrt n with hs
  set M : ℕ := k * (s + 1) with hM
  have hsn : s ^ 2 ≤ n := Nat.sqrt_le' n
  have hns : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hsR : (n : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
    have : n + 1 ≤ (s + 1) ^ 2 := hns
    exact_mod_cast this
  have hsR2 : ((s : ℝ) + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) := by
    have h1 : (s : ℝ) ^ 2 ≤ n := by exact_mod_cast hsn
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hMR : (M : ℝ) = k * ((s : ℝ) + 1) := by rw [hM]; push_cast; ring
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hMR]; nlinarith
  have hcond : 2 * ((n : ℝ) + 1) * U ^ 2 ≤ L ^ 2 * (M : ℝ) ^ 2 := by
    have h1 : (2 * U) ^ 2 ≤ ((k : ℝ) * L) ^ 2 := pow_le_pow_left₀ (by positivity) hkL 2
    have e : L ^ 2 * (M : ℝ) ^ 2 = ((k : ℝ) * L) ^ 2 * ((s : ℝ) + 1) ^ 2 := by rw [hMR]; ring
    rw [e]
    have h2 : (2 * U) ^ 2 * ((n : ℝ) + 1) ≤ ((k : ℝ) * L) ^ 2 * ((s : ℝ) + 1) ^ 2 :=
      mul_le_mul h1 hsR (by positivity) (by positivity)
    nlinarith
  have hr1 := lower_core hc z n M hcond
  set r := (Top p)^[2 * n] (delta z) z with hr
  have hL0 : 0 ≤ L / (4 * U * (2 * M + 1)) := by positivity
  have hr2 := pow_le_pow_left₀ hL0 hr1 2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h2M : (2 * (M : ℝ) + 1) ^ 2 ≤ 18 * (k : ℝ) ^ 2 * ((n : ℝ) + 1) := by
    have h3 : (2 * (M : ℝ) + 1) ^ 2 ≤ 9 * (M : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (by positivity : (0 : ℝ) ≤ 5 * M + 1)]
    have h4 : (M : ℝ) ^ 2 = (k : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 := by rw [hMR]; ring
    have h5 : (k : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 * (2 * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hsR2 (sq_nonneg _)
    linarith
  have hfin : L ^ 2 / (288 * U ^ 2 * (k : ℝ) ^ 2) ≤
      (L / (4 * U * (2 * M + 1))) ^ 2 * ((n : ℝ) + 1) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : L ^ 2 * (4 * U * (2 * M + 1)) ^ 2 = 16 * U ^ 2 * L ^ 2 * (2 * (M : ℝ) + 1) ^ 2 := by
      ring
    have e2 : L ^ 2 * ((n : ℝ) + 1) * (288 * U ^ 2 * (k : ℝ) ^ 2) =
        16 * U ^ 2 * L ^ 2 * (18 * (k : ℝ) ^ 2 * ((n : ℝ) + 1)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h2M (by positivity)
  calc L ^ 2 / (288 * U ^ 2 * (k : ℝ) ^ 2) ≤ (L / (4 * U * (2 * M + 1))) ^ 2 * ((n : ℝ) + 1) :=
        hfin
    _ ≤ r ^ 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hr2 hn0

end Lower


-- Part 5: the chain of the question

lemma Top_apply (p f : ℤ → ℝ) (x : ℤ) : Top p f x = p x * f (x + 1) + (1 - p x) * f (x - 1) := rfl

section Chain

/-- `pp x = P(x, x+1)`. -/
noncomputable def pp (x : ℤ) : ℝ := P x (x + 1)

/-- The drift term `e^{-|x|} 1_{x ≠ 0}`. -/
noncomputable def aa (x : ℤ) : ℝ := if x ≠ 0 then Real.exp (-|(x : ℝ)|) else 0

lemma pp_eq (x : ℤ) : pp x = 1 / 2 + aa x := by
  unfold pp P aa; simp

lemma P_minus (x : ℤ) : P x (x - 1) = 1 - pp x := by
  unfold pp P
  have h : x - 1 ≠ x + 1 := by omega
  simp [h]

lemma P_other (x w : ℤ) (h1 : w ≠ x + 1) (h2 : w ≠ x - 1) : P x w = 0 := by
  unfold P; simp [h1, h2]

lemma Pt_succ (t : ℕ) (x y : ℤ) :
    Pt (t + 1) x y = pp x * Pt t (x + 1) y + (1 - pp x) * Pt t (x - 1) y := by
  rw [Pt]
  have hne : x + 1 ≠ x - 1 := by omega
  rw [tsum_eq_sum (s := {x + 1, x - 1}) (fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rw [P_other x w hw.1 hw.2, zero_mul])]
  rw [Finset.sum_pair hne, P_minus]
  rfl

lemma Pt_eq_iter (t : ℕ) (x y : ℤ) : Pt t x y = (Top pp)^[t] (delta y) x := by
  induction t generalizing x with
  | zero => simp [Pt, delta]
  | succ t ih =>
    rw [Pt_succ, Function.iterate_succ_apply', Top_apply, ih, ih]

lemma exp_neg_one_le : Real.exp (-1) ≤ 3 / 8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

lemma aa_nonneg (x : ℤ) : 0 ≤ aa x := by
  unfold aa; split_ifs <;> positivity

lemma aa_le (x : ℤ) : aa x ≤ 3 / 8 := by
  unfold aa
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      have : (1 : ℤ) ≤ |x| := Int.one_le_abs h
      exact_mod_cast this
    calc Real.exp (-|(x : ℝ)|) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 / 8 := exp_neg_one_le
  · norm_num

lemma aa_neg (x : ℤ) : aa (-x) = aa x := by
  unfold aa; simp

lemma aa_succ (n : ℕ) : aa ((n : ℤ) + 1) ≤ (1 / 2) ^ (n + 1) := by
  unfold aa
  have h : ((n : ℤ) + 1) ≠ 0 := by omega
  rw [if_pos h]
  have e : Real.exp (-|(((n : ℤ) + 1 : ℤ) : ℝ)|) = Real.exp (-1) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_pos (by positivity)]
    ring
  rw [e]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have h2 := Real.add_one_le_exp 1
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

lemma pp_bounds (x : ℤ) : 1 / 2 ≤ pp x ∧ pp x ≤ 7 / 8 := by
  rw [pp_eq]
  have := aa_nonneg x
  have := aa_le x
  constructor <;> linarith

lemma pp_neg (x : ℤ) : pp (-x) = pp x := by
  rw [pp_eq, pp_eq, aa_neg]

/-- The ratio `p/q` at a site. -/
noncomputable def rr (x : ℤ) : ℝ := pp x / (1 - pp x)

/-- Partial products `D(n) = ∏_{i=1}^{n} p_i / q_i`. -/
noncomputable def DD : ℕ → ℝ
  | 0 => 1
  | n + 1 => DD n * rr ((n : ℤ) + 1)

lemma rr_ge_one (x : ℤ) : 1 ≤ rr x := by
  unfold rr
  have h := pp_bounds x
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma rr_le_exp (x : ℤ) : rr x ≤ Real.exp (16 * aa x) := by
  unfold rr
  rw [pp_eq]
  have h0 := aa_nonneg x
  have h1 := aa_le x
  have hq : 0 < 1 - (1 / 2 + aa x) := by linarith
  rw [div_le_iff₀ hq]
  have h2 := Real.add_one_le_exp (16 * aa x)
  have h3 : 1 / 2 + aa x ≤ (16 * aa x + 1) * (1 - (1 / 2 + aa x)) := by nlinarith
  calc 1 / 2 + aa x ≤ (16 * aa x + 1) * (1 - (1 / 2 + aa x)) := h3
    _ ≤ Real.exp (16 * aa x) * (1 - (1 / 2 + aa x)) :=
        mul_le_mul_of_nonneg_right h2 hq.le

lemma DD_ge_one (n : ℕ) : 1 ≤ DD n := by
  induction n with
  | zero => simp [DD]
  | succ n ih =>
    rw [DD]
    have := rr_ge_one ((n : ℤ) + 1)
    nlinarith

lemma DD_pos (n : ℕ) : 0 < DD n := lt_of_lt_of_le one_pos (DD_ge_one n)

lemma DD_le_aux (n : ℕ) : DD n ≤ Real.exp (16 * (1 - (1 / 2) ^ n)) := by
  induction n with
  | zero => simp [DD]
  | succ n ih =>
    rw [DD]
    have h1 := rr_le_exp ((n : ℤ) + 1)
    have h2 := aa_succ n
    have h3 : Real.exp (16 * aa ((n : ℤ) + 1)) ≤ Real.exp (16 * (1 / 2) ^ (n + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hr0 : 0 ≤ rr ((n : ℤ) + 1) := le_trans zero_le_one (rr_ge_one _)
    calc DD n * rr ((n : ℤ) + 1) ≤ Real.exp (16 * (1 - (1 / 2) ^ n)) *
          Real.exp (16 * (1 / 2) ^ (n + 1)) :=
          mul_le_mul ih (h1.trans h3) hr0 (Real.exp_pos _).le
      _ = Real.exp (16 * (1 - (1 / 2) ^ (n + 1))) := by
          rw [← Real.exp_add]; congr 1; ring

lemma DD_le (n : ℕ) : DD n ≤ Real.exp 16 := by
  refine (DD_le_aux n).trans (Real.exp_le_exp.mpr ?_)
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

/-- The edge conductances of the chain: `dd x · q(x) = dd (x-1) · p(x)`. -/
noncomputable def dd (x : ℤ) : ℝ := if 0 ≤ x then DD x.toNat else 1 / DD (-1 - x).toNat

lemma dd_rel (x : ℤ) : dd x * (1 - pp x) = dd (x - 1) * pp x := by
  have hb := pp_bounds x
  have hq : 1 - pp x ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hx | hx | hx
  · -- x < 0
    have e1 : dd x = 1 / DD (-1 - x).toNat := by unfold dd; rw [if_neg (by omega)]
    have e2 : dd (x - 1) = 1 / DD (-1 - (x - 1)).toNat := by unfold dd; rw [if_neg (by omega)]
    have hm : (-1 - (x - 1)).toNat = (-1 - x).toNat + 1 := by omega
    rw [e1, e2, hm, DD]
    have hc : (((-1 - x).toNat : ℕ) : ℤ) + 1 = -x := by omega
    rw [hc, rr, pp_neg]
    have hD := DD_pos (-1 - x).toNat
    have hp : pp x ≠ 0 := by linarith
    field_simp
  · -- x = 0
    subst hx
    have e1 : dd 0 = 1 := by unfold dd; simp [DD]
    have e2 : dd (0 - 1) = 1 := by unfold dd; norm_num [DD]
    have e3 : pp 0 = 1 / 2 := by rw [pp_eq]; unfold aa; simp
    rw [e1, e2, e3]; norm_num
  · -- x > 0
    have e1 : dd x = DD x.toNat := by unfold dd; rw [if_pos (by omega)]
    have e2 : dd (x - 1) = DD (x - 1).toNat := by unfold dd; rw [if_pos (by omega)]
    have hm : x.toNat = (x - 1).toNat + 1 := by omega
    rw [e1, e2, hm, DD]
    have hc : (((x - 1).toNat : ℕ) : ℤ) + 1 = x := by omega
    rw [hc, rr]
    field_simp

lemma dd_bounds (x : ℤ) : 1 / Real.exp 16 ≤ dd x ∧ dd x ≤ Real.exp 16 := by
  have he : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
  have hinv : 1 / Real.exp 16 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 16)]; exact he
  unfold dd
  split_ifs with h
  · exact ⟨hinv.trans (DD_ge_one _), DD_le _⟩
  · have h1 := DD_ge_one (-1 - x).toNat
    have h2 := DD_le (-1 - x).toNat
    have hD := DD_pos (-1 - x).toNat
    constructor
    · exact one_div_le_one_div_of_le hD h2
    · rw [div_le_iff₀ hD]; nlinarith

lemma chain_cond : Cond dd pp (1 / Real.exp 16) (Real.exp 16) where
  Lpos := by positivity
  dL x := (dd_bounds x).1
  dU x := (dd_bounds x).2
  hp x := by
    have := dd_rel x
    linarith

end Chain

-- Part 6: parity and the final assembly

section Final

variable {d p : ℤ → ℝ} {L U : ℝ}

lemma iter_parity (z : ℤ) (m : ℕ) (x : ℤ) (h : (x - z + m) % 2 = 1) :
    (Top p)^[m] (delta z) x = 0 := by
  induction m generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id]
    unfold delta
    have : x ≠ z := by
      rintro rfl
      simp at h
    simp [this]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Top_apply]
    rw [ih (x + 1) (by push_cast at h; omega), ih (x - 1) (by push_cast at h; omega)]
    ring

lemma le_of_sq_le' {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K) (h : a ^ 2 ≤ K * b ^ 2) :
    a ≤ K * b := by
  have h2 : a ^ 2 ≤ (K * b) ^ 2 := by
    have : K * b ^ 2 ≤ K * K * b ^ 2 := by
      have : 0 ≤ K * b ^ 2 := by positivity
      nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num)).mp h2

lemma ratio_sq {x y A B m : ℝ} (hm : 0 < m) (hA : 0 < A) (hx : x ^ 2 * m ≤ B)
    (hy : A ≤ y ^ 2 * m) : x ^ 2 ≤ B / A * y ^ 2 := by
  have h1 : x ^ 2 * m ≤ B / A * (y ^ 2 * m) := by
    calc x ^ 2 * m ≤ B := hx
      _ = B / A * A := by field_simp
      _ ≤ B / A * (y ^ 2 * m) := by
          apply mul_le_mul_of_nonneg_left hy
          have : 0 ≤ B := le_trans (by positivity) hx
          positivity
  have : x ^ 2 * m ≤ (B / A * y ^ 2) * m := by linarith
  exact le_of_mul_le_mul_right this hm

/-- The two-sided comparison for a general walk with bounded conductances. -/
lemma general_comparison (hc : Cond d p L U) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (z : ℤ) (t : ℕ),
      c * (Top p)^[t] (delta z) z ≤ (Top p)^[t] (delta 0) 0 ∧
      (Top p)^[t] (delta 0) 0 ≤ C * (Top p)^[t] (delta z) z := by
  have hL := hc.Lpos
  have hU := hc.Upos
  have hβ : 0 < betaC L U := by unfold betaC; positivity
  have hk : (0 : ℝ) < kC L U := by
    have : 2 * U / L ≤ (kC L U : ℝ) := Nat.le_ceil _
    exact lt_of_lt_of_le (by positivity) this
  set A := L ^ 2 / (288 * U ^ 2 * (kC L U : ℝ) ^ 2) with hA
  set B := 1 / (4 * L ^ 2 * betaC L U) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hAB : A ≤ B := by
    have h1 := lower hc 0 0
    have h2 := upper hc (p := p) 0 0
    linarith
  have hK : 1 ≤ B / A := by rw [le_div_iff₀ hA0]; linarith
  refine ⟨A / B, B / A, by positivity, by positivity, fun z t => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' t
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set a := (Top p)^[2 * n] (delta 0) 0 with ha
    set b := (Top p)^[2 * n] (delta z) z with hb
    have ha0 : 0 ≤ a := iter_nonneg hc 0 (2 * n) 0
    have hb0 : 0 ≤ b := iter_nonneg hc z (2 * n) z
    have hab : a ≤ B / A * b :=
      le_of_sq_le' ha0 hb0 hK (ratio_sq hn hA0 (upper hc 0 n) (lower hc z n))
    have hba : b ≤ B / A * a :=
      le_of_sq_le' hb0 ha0 hK (ratio_sq hn hA0 (upper hc z n) (lower hc 0 n))
    refine ⟨?_, hab⟩
    calc A / B * b ≤ A / B * (B / A * a) := mul_le_mul_of_nonneg_left hba (by positivity)
      _ = a := by field_simp
  · have h1 : (Top p)^[2 * n + 1] (delta z) z = 0 :=
      iter_parity z (2 * n + 1) z (by push_cast; omega)
    have h2 : (Top p)^[2 * n + 1] (delta 0) 0 = 0 :=
      iter_parity 0 (2 * n + 1) 0 (by push_cast; omega)
    rw [h1, h2]
    simp

end Final

theorem main_proof : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (z : ℤ) (t : ℕ), c * Pt t z z ≤ Pt t 0 0 ∧ Pt t 0 0 ≤ C * Pt t z z := by
  obtain ⟨c, C, hc, hC, h⟩ := general_comparison chain_cond
  refine ⟨c, C, hc, hC, fun z t => ?_⟩
  rw [Pt_eq_iter, Pt_eq_iter]
  exact h z t

end OMA.S_mo_233210

theorem OMA.solution : type_of% @OMA.S_mo_233210.main := OMA.S_mo_233210.main_proof
