import OMAStatements.S_mo_122056
import Mathlib
open Finset

namespace OMA.Aux122056

lemma sum_cons {X : Type*} [Fintype X] {n : ℕ} (F : (Fin (n+1) → X) → ℝ) :
    ∑ y, F y = ∑ a : X, ∑ y : Fin n → X, F (Fin.cons a y) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => X) (fun p => F (Fin.cons p.1 p.2)) F (fun p => rfl)]
  exact Fintype.sum_prod_type _

lemma mom {X : Type*} [Fintype X] (σ : X → ℝ) (h1 : ∀ x, σ x ^ 2 = 1) (h0 : ∑ x, σ x = 0) :
    ∀ n : ℕ, (∑ y : Fin n → X, (∑ i, σ (y i)) ^ 2 = n * (Fintype.card X : ℝ) ^ n) ∧
      (∑ y : Fin n → X, (∑ i, σ (y i)) ^ 4 = (3 * (n:ℝ) ^ 2 - 2 * n) * (Fintype.card X : ℝ) ^ n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih2, ih4⟩ := ih
    set c : ℝ := (Fintype.card X : ℝ)
    have hc : ∑ _a : X, (1:ℝ) = c := by simp [c]
    have e2 : ∀ a (y : Fin n → X), (∑ i, σ ((Fin.cons a y : Fin (n+1) → X) i)) ^ 2
        = 1 + σ a * (2 * ∑ i, σ (y i)) + (∑ i, σ (y i)) ^ 2 := by
      intro a y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linear_combination h1 a
    have e4 : ∀ a (y : Fin n → X), (∑ i, σ ((Fin.cons a y : Fin (n+1) → X) i)) ^ 4
        = 1 + σ a * (4 * ∑ i, σ (y i) + 4 * (∑ i, σ (y i)) ^ 3) + 6 * (∑ i, σ (y i)) ^ 2
          + (∑ i, σ (y i)) ^ 4 := by
      intro a y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linear_combination (σ a ^ 2 + 1 + 4 * (∑ i, σ (y i)) * σ a + 6 * (∑ i, σ (y i)) ^ 2) * h1 a
    constructor
    · rw [sum_cons]
      simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, h0, ih2]
      simp [c]
      ring
    · rw [sum_cons]
      simp only [e4, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, h0, ih2, ih4]
      simp [c]
      ring

lemma sgn_sum {D : ℕ} (k : Fin D) :
    ∑ x : Fin D → Bool, (if x k then (1:ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun x : Fin D → Bool => Function.update x k (!x k)) := by
    intro x; ext j; by_cases h : j = k <;> simp [Function.update, h]
  have := Equiv.sum_comp hinv.toPerm (fun x : Fin D → Bool => (if x k then (1:ℝ) else -1))
  simp only [Function.Involutive.coe_toPerm, Function.update_self] at this
  have h2 : ∑ x : Fin D → Bool, (if (!x k) = true then (1:ℝ) else -1)
      = - ∑ x : Fin D → Bool, (if x k then (1:ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl ?_; intro x _; cases x k <;> simp
  linarith


noncomputable def s (b : Bool) : ℝ := if b then 1 else -1

lemma s_sq (b : Bool) : s b ^ 2 = 1 := by cases b <;> norm_num [s]

noncomputable def w (K : ℕ) (k : Fin (K+2)) : ℝ :=
  if k = 0 then Real.sqrt (1/2) else Real.sqrt (1 / (2 * ((K:ℝ) + 1)))

lemma w_ne (K : ℕ) (k : Fin (K+2)) : w K k ≠ 0 := by
  unfold w; split_ifs <;> positivity

lemma w_sq_sum (K : ℕ) : ∑ k, w K k ^ 2 = 1 := by
  rw [Fin.sum_univ_succ]
  have h0 : w K 0 ^ 2 = 1/2 := by simp [w]
  have h1 : ∀ k : Fin (K+1), w K k.succ ^ 2 = 1 / (2 * ((K:ℝ) + 1)) := by
    intro k; simp only [w, Fin.succ_ne_zero, if_false]
    rw [Real.sq_sqrt (by positivity)]
  rw [h0, Finset.sum_congr rfl (fun k _ => h1 k)]
  simp; field_simp; ring

noncomputable def g (K : ℕ) (x : Fin (K+2) → Bool) : EuclideanSpace ℝ (Fin (K+2)) :=
  WithLp.toLp 2 (fun k => w K k * s (x k))

lemma g_inj (K : ℕ) : Function.Injective (g K) := by
  intro x y h
  ext k
  have := congrArg (fun v : EuclideanSpace ℝ (Fin (K+2)) => v.ofLp k) h
  simp only [g, PiLp.toLp_apply] at this
  have h2 := mul_left_cancel₀ (w_ne K k) this
  cases hx : x k <;> cases hy : y k <;> simp_all [s] <;> norm_num at h2

lemma g_norm (K : ℕ) (x) : ‖g K x‖ = 1 := by
  have h : ‖g K x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [g, PiLp.toLp_apply, mul_pow, s_sq, mul_one]
    exact w_sq_sum K
  have := norm_nonneg (g K x)
  nlinarith

lemma g_sum (K : ℕ) : ∑ x, g K x = 0 := by
  ext k
  rw [WithLp.ofLp_sum]
  simp only [g, WithLp.ofLp_toLp, Finset.sum_apply]
  rw [← Finset.mul_sum]
  unfold s; rw [sgn_sum k]; simp

lemma Ysq (K m : ℕ) (ω : Fin m → Fin (K+2) → Bool) :
    ‖∑ i, g K (ω i)‖ ^ 2 = ∑ k, w K k ^ 2 * (∑ i, s (ω i k)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [WithLp.ofLp_sum]
  simp only [g, WithLp.ofLp_toLp, Finset.sum_apply]
  rw [← Finset.mul_sum]
  ring

noncomputable def AA (m : ℕ) : Finset (EuclideanSpace ℝ (Fin (m+2))) := Finset.univ.image (g m)

lemma reindex (m : ℕ) : ∃ μ : ℝ, OMA.S_mo_122056.lengthVariance m (AA m) =
    (∑ ω : Fin m → Fin (m+2) → Bool, (‖∑ i, g m (ω i)‖ - μ) ^ 2) /
      (Fintype.card (Fin m → Fin (m+2) → Bool) : ℝ) := by
  have hbij : Function.Bijective (fun x : Fin (m+2) → Bool =>
      (⟨g m x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : ↥(AA m))) := by
    constructor
    · intro x y h; exact g_inj m (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨x, rfl⟩
  let e := Equiv.ofBijective _ hbij
  let Ψ : (Fin m → Fin (m+2) → Bool) ≃ (Fin m → ↥(AA m)) := Equiv.piCongrRight (fun _ => e)
  have hY : ∀ ω, OMA.S_mo_122056.sumLength (Ψ ω) = ‖∑ i, g m (ω i)‖ := fun ω => rfl
  have hcard : Fintype.card (Fin m → ↥(AA m)) = Fintype.card (Fin m → Fin (m+2) → Bool) :=
    (Fintype.card_congr Ψ).symm
  refine ⟨OMA.S_mo_122056.expectation (fun t : Fin m → ↥(AA m) => OMA.S_mo_122056.sumLength t), ?_⟩
  unfold OMA.S_mo_122056.lengthVariance
  simp only
  unfold OMA.S_mo_122056.expectation
  rw [hcard, ← Equiv.sum_comp Ψ]
  simp only [hY]

lemma var_ineq {Ω : Type*} [Fintype Ω] (Y : Ω → ℝ) (hY : ∀ ω, 0 ≤ Y ω) (φ : Equiv.Perm Ω) (μ : ℝ) :
    (∑ ω, |Y ω ^ 2 - Y (φ ω) ^ 2|) ^ 2 ≤ 16 * (∑ ω, (Y ω - μ) ^ 2) * (∑ ω, Y ω ^ 2) := by
  have h1 : ∀ ω, |Y ω ^ 2 - Y (φ ω) ^ 2| = |Y ω - Y (φ ω)| * (Y ω + Y (φ ω)) := by
    intro ω
    rw [show Y ω ^ 2 - Y (φ ω) ^ 2 = (Y ω - Y (φ ω)) * (Y ω + Y (φ ω)) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hY ω) (hY (φ ω)))]
  simp only [h1]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => |Y ω - Y (φ ω)|)
    (fun ω => Y ω + Y (φ ω))
  have hA : ∑ ω, |Y ω - Y (φ ω)| ^ 2 ≤ 4 * ∑ ω, (Y ω - μ) ^ 2 := by
    have e : ∑ ω, (Y (φ ω) - μ) ^ 2 = ∑ ω, (Y ω - μ) ^ 2 := Equiv.sum_comp φ (fun ω => (Y ω - μ) ^ 2)
    have : ∑ ω, |Y ω - Y (φ ω)| ^ 2 ≤ ∑ ω, (2 * (Y ω - μ) ^ 2 + 2 * (Y (φ ω) - μ) ^ 2) := by
      apply Finset.sum_le_sum; intro ω _
      rw [sq_abs]; nlinarith [sq_nonneg (Y ω + Y (φ ω) - 2 * μ)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e] at this
    linarith
  have hB : ∑ ω, (Y ω + Y (φ ω)) ^ 2 ≤ 4 * ∑ ω, Y ω ^ 2 := by
    have e : ∑ ω, Y (φ ω) ^ 2 = ∑ ω, Y ω ^ 2 := Equiv.sum_comp φ (fun ω => Y ω ^ 2)
    have : ∑ ω, (Y ω + Y (φ ω)) ^ 2 ≤ ∑ ω, (2 * Y ω ^ 2 + 2 * Y (φ ω) ^ 2) := by
      apply Finset.sum_le_sum; intro ω _
      nlinarith [sq_nonneg (Y ω - Y (φ ω))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e] at this
    linarith
  have hA0 : 0 ≤ ∑ ω, |Y ω - Y (φ ω)| ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hB0 : 0 ≤ ∑ ω, (Y ω + Y (φ ω)) ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS0 : 0 ≤ ∑ ω, Y ω ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  calc _ ≤ _ := cs
    _ ≤ (4 * ∑ ω, (Y ω - μ) ^ 2) * (4 * ∑ ω, Y ω ^ 2) := mul_le_mul hA hB hB0 (by linarith)
    _ = _ := by ring

lemma abs_lb (x t : ℝ) (ht : 0 < t) : x ^ 2 / t - x ^ 4 / (4 * t ^ 3) ≤ |x| := by
  have key : 4 * t ^ 2 * x ^ 2 - x ^ 4 ≤ 4 * t ^ 3 * |x| := by
    have hx := abs_nonneg x
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hx4 : x ^ 4 = |x| ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; ring
    rw [hx2, hx4]
    set u := |x|
    nlinarith [sq_nonneg (u - t), sq_nonneg (u - 2 * t), mul_nonneg hx (sq_nonneg (u - t)),
      mul_nonneg hx (sq_nonneg (u - 2 * t)), mul_nonneg ht.le (sq_nonneg (u - t)), mul_pos ht ht,
      mul_nonneg (mul_nonneg hx ht.le) ht.le]
  have h4 : 0 < 4 * t ^ 3 := by positivity
  rw [div_sub_div _ _ ht.ne' h4.ne', div_le_iff₀ (mul_pos ht h4)]
  nlinarith

section flip
variable (K n : ℕ)

abbrev Om := Fin (n+n) → Fin (K+2) → Bool

def phi (ω : Om K n) : Om K n := fun i k => if (i : ℕ) < n ∧ k = 0 then !ω i k else ω i k

lemma phi_inv : Function.Involutive (phi K n) := by
  intro ω; funext i k; unfold phi; split_ifs <;> simp

noncomputable def T (ω : Om K n) (k : Fin (K+2)) : ℝ := ∑ i, s (ω i k)
noncomputable def P (ω : Om K n) : ℝ := ∑ i : Fin n, s (ω (Fin.castAdd n i) 0)
noncomputable def Q (ω : Om K n) : ℝ := ∑ i : Fin n, s (ω (Fin.natAdd n i) 0)

lemma T0 (ω : Om K n) : T K n ω 0 = P K n ω + Q K n ω := by
  unfold T P Q; rw [Fin.sum_univ_add]

lemma s_not (b : Bool) : s (!b) = - s b := by cases b <;> simp [s]

lemma Tphi0 (ω : Om K n) : T K n (phi K n ω) 0 = - P K n ω + Q K n ω := by
  unfold T P Q phi; rw [Fin.sum_univ_add]
  simp [s_not, Finset.sum_neg_distrib]

lemma Tphik (ω : Om K n) (k : Fin (K+1)) : T K n (phi K n ω) k.succ = T K n ω k.succ := by
  unfold T phi; simp [Fin.succ_ne_zero]

lemma Ysq' (ω : Om K n) : ‖∑ i, g K (ω i)‖ ^ 2 = ∑ k, w K k ^ 2 * T K n ω k ^ 2 := Ysq K (n+n) ω

lemma diff (ω : Om K n) :
    ‖∑ i, g K (ω i)‖ ^ 2 - ‖∑ i, g K (phi K n ω i)‖ ^ 2 = 2 * (P K n ω * Q K n ω) := by
  rw [Ysq', Ysq', Fin.sum_univ_succ (fun k => w K k ^ 2 * T K n ω k ^ 2),
    Fin.sum_univ_succ (fun k => w K k ^ 2 * T K n (phi K n ω) k ^ 2)]
  simp only [Tphik]
  rw [Tphi0, T0]
  have h0 : w K 0 ^ 2 = 1/2 := by simp [w]
  rw [h0]; ring

lemma sumT2 (k : Fin (K+2)) : ∑ ω : Om K n, T K n ω k ^ 2
    = ((n+n : ℕ) : ℝ) * (Fintype.card (Fin (K+2) → Bool) : ℝ) ^ (n+n) := by
  have := (mom (fun x : Fin (K+2) → Bool => s (x k)) (fun x => s_sq _)
    (by unfold s; exact sgn_sum k) (n+n)).1
  simpa [T] using this

lemma cardOm : (Fintype.card (Om K n) : ℝ) = (Fintype.card (Fin (K+2) → Bool) : ℝ) ^ (n+n) := by
  simp [Om]

lemma sumY2 : ∑ ω : Om K n, ‖∑ i, g K (ω i)‖ ^ 2
    = ((n+n : ℕ) : ℝ) * (Fintype.card (Om K n) : ℝ) := by
  simp only [Ysq']
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sumT2, cardOm]
  rw [← Finset.sum_mul, w_sq_sum]; ring

lemma sum_append (F : Om K n → ℝ) :
    ∑ ω, F ω = ∑ u : Fin n → Fin (K+2) → Bool, ∑ v : Fin n → Fin (K+2) → Bool, F (Fin.append u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Fin.appendEquiv n n) F).symm

lemma momPQ (a : ℕ) (Mn : ℝ) (hM : ∑ u : Fin n → Fin (K+2) → Bool, (∑ i, s (u i 0)) ^ a
      = Mn * (Fintype.card (Fin (K+2) → Bool) : ℝ) ^ n) :
    ∑ ω : Om K n, (P K n ω * Q K n ω) ^ a = Mn ^ 2 * (Fintype.card (Om K n) : ℝ) := by
  rw [sum_append, cardOm]
  simp only [P, Q, Fin.append_left, Fin.append_right, mul_pow]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hM]
  ring

lemma sum_absPQ (hn : 0 < n) : ((n : ℝ) / 4) * (Fintype.card (Om K n) : ℝ)
    ≤ ∑ ω : Om K n, |P K n ω * Q K n ω| := by
  have hm := mom (fun x : Fin (K+2) → Bool => s (x 0)) (fun x => s_sq _) (by unfold s; exact sgn_sum 0) n
  have h2 := momPQ K n 2 _ hm.1
  have h4 := momPQ K n 4 _ hm.2
  have ht : (0:ℝ) < 3 * n := by positivity
  have lb : ∀ ω : Om K n, (P K n ω * Q K n ω) ^ 2 / (3 * n) - (P K n ω * Q K n ω) ^ 4 / (4 * (3 * n) ^ 3)
      ≤ |P K n ω * Q K n ω| := fun ω => abs_lb _ _ ht
  have := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => lb ω)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, h2, h4] at this
  refine le_trans ?_ this
  have hN : (0:ℝ) ≤ (Fintype.card (Om K n) : ℝ) := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_sub_div _ _ ht.ne' (by positivity), le_div_iff₀ (by positivity)]
  have : (3 * (n:ℝ) ^ 2 - 2 * n) ^ 2 ≤ 9 * (n:ℝ) ^ 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hN, sq_nonneg (n:ℝ), pow_pos (by linarith : (0:ℝ) < n) 3]

end flip

lemma var_lb (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / 128 ≤ OMA.S_mo_122056.lengthVariance (n+n) (AA (n+n)) := by
  obtain ⟨μ, hV⟩ := reindex (n+n)
  rw [hV]
  set Y : Om (n+n) n → ℝ := fun ω => ‖∑ i, g (n+n) (ω i)‖ with hYdef
  have key := var_ineq Y (fun ω => norm_nonneg _) (Function.Involutive.toPerm (phi (n+n) n) (phi_inv (n+n) n)) μ
  have hd : ∀ ω, |Y ω ^ 2 - Y ((Function.Involutive.toPerm (phi (n+n) n) (phi_inv (n+n) n)) ω) ^ 2| = 2 * |P (n+n) n ω * Q (n+n) n ω| := by
    intro ω
    simp only [hYdef, Function.Involutive.coe_toPerm]
    rw [diff, abs_mul, abs_two]
  simp only [hd, ← Finset.mul_sum] at key
  have hY2 : ∑ ω, Y ω ^ 2 = ((n+n : ℕ) : ℝ) * (Fintype.card (Om (n+n) n) : ℝ) := sumY2 (n+n) n
  rw [hY2] at key
  have hP := sum_absPQ (n+n) n hn
  set N : ℝ := (Fintype.card (Om (n+n) n) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set S := ∑ ω, (Y ω - μ) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change (n:ℝ) / 128 ≤ S / N
  rw [le_div_iff₀ hNpos]
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hP0 : 0 ≤ n / 4 * N := by positivity
  have h1 : (2 * (n / 4 * N)) ^ 2 ≤ 16 * S * (((n + n : ℕ) : ℝ) * N) := by
    refine le_trans ?_ key
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  push_cast at h1
  have : n * N * (n * N) ≤ n * N * (128 * S) := by nlinarith
  have := le_of_mul_le_mul_left this (by positivity)
  linarith

end OMA.Aux122056

open OMA.Aux122056 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122056.main) := by
  intro h
  have hcard : ∀ m, ((AA m).card : ℝ) = 2 ^ (m + 2) := by
    intro m
    unfold AA
    rw [Finset.card_image_of_injective _ (g_inj m)]
    simp
  have h1 : Tendsto (fun m : ℕ => m + 2) atTop atTop := tendsto_add_atTop_nat 2
  have h2 : ∀ᶠ m in atTop, (∀ v ∈ AA m, ‖v‖ = 1) ∧ ∑ v ∈ AA m, v = 0 := by
    refine Eventually.of_forall fun m => ⟨fun v hv => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hv; exact g_norm m x
    · unfold AA; rw [Finset.sum_image (fun x _ y _ hxy => g_inj m hxy)]; exact g_sum m
  have h3 : ∃ c C : ℝ, 1 < c ∧ c ≤ C ∧
      ∀ᶠ m in atTop, c ^ (m + 2) ≤ ((AA m).card : ℝ) ∧ ((AA m).card : ℝ) ≤ C ^ (m + 2) := by
    refine ⟨2, 2, by norm_num, le_rfl, Eventually.of_forall fun m => ?_⟩
    rw [hcard]; exact ⟨le_rfl, le_rfl⟩
  have h4 : Tendsto (fun m : ℕ => (m : ℝ) / ((AA m).card : ℝ)) atTop (𝓝 0) := by
    simp only [hcard]
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)).const_mul (1/4)
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [pow_add]; ring
  have H := h (fun m => m + 2) AA h1 h2 h3 h4
  obtain ⟨M, hM⟩ := eventually_atTop.mp (H.eventually (gt_mem_nhds one_pos))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M + 32768 := ⟨_, rfl⟩
  have hlt := hM (n + n) (by omega)
  have hv := var_lb n (by omega)
  have hnr : (32768 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  have hsq : Real.sqrt ((n + n : ℕ) : ℝ) ≤ (n : ℝ) / 128 := by
    rw [show (n:ℝ) / 128 = Real.sqrt (((n:ℝ) / 128) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith [hnr]
  have hpos : 0 < Real.sqrt ((n + n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; linarith)
  have : 1 ≤ OMA.S_mo_122056.lengthVariance (n + n) (AA (n + n)) / Real.sqrt ((n + n : ℕ) : ℝ) := by
    rw [le_div_iff₀ hpos]; linarith
  linarith

