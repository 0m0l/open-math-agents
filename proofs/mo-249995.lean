import OMAStatements.S_mo_249995
import Mathlib

namespace OMA.W229

abbrev V (n : ℕ) : Type := Fin n → Bool

def flip {n : ℕ} (x : V n) (i : Fin n) : V n := Function.update x i (!x i)

theorem flip_same {n : ℕ} (x : V n) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

theorem flip_ne {n : ℕ} (x : V n) (i k : Fin n) (h : k ≠ i) : flip x i k = x k := by
  simp [flip, Function.update_of_ne h]

theorem flip_flip {n : ℕ} (i : Fin n) : Function.Involutive (fun x : V n => flip x i) := by
  intro x
  funext k
  by_cases h : k = i
  · subst h; simp [flip_same]
  · simp [flip_ne _ _ _ h]

noncomputable def pt (n : ℕ) (x : V n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => if x k = true then Real.sqrt (1 / (4 * (n : ℝ))) else 0)

theorem dist_sq (n : ℕ) (x y : V n) :
    dist (pt n x) (pt n y) ^ 2
      = (1 / (4 * (n : ℝ))) * ((Finset.univ.filter (fun k => x k ≠ y k)).card : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hnn : (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) := by positivity
  have : ∀ k : Fin n, dist (pt n x k) (pt n y k) ^ 2
      = if x k ≠ y k then (1 / (4 * (n : ℝ))) else 0 := by
    intro k
    have hs : Real.sqrt (1 / (4 * (n : ℝ))) ^ 2 = 1 / (4 * (n : ℝ)) := Real.sq_sqrt hnn
    simp only [pt]
    generalize Real.sqrt (1 / (4 * (n : ℝ))) = s at hs
    cases hx : x k <;> cases hy : y k <;> simp [Real.dist_eq, sq_abs, hs]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero]
  simp [mul_comm]

noncomputable def w (n : ℕ) (x y : V n) : ℝ :=
  ∑ i : Fin n, if y = flip x i then 1 / ((n : ℝ) * 2 ^ n) else 0

theorem w_nonneg (n : ℕ) (x y : V n) : 0 ≤ w n x y := by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs <;> positivity

theorem wsum (n : ℕ) (Q : V n → V n → Prop) [∀ x y, Decidable (Q x y)] :
    (∑ x : V n, ∑ y : V n, if Q x y then w n x y else 0)
      = ∑ x : V n, ∑ i : Fin n, if Q x (flip x i) then 1 / ((n : ℝ) * 2 ^ n) else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ y : V n, (if Q x y then w n x y else 0)
      = ∑ i : Fin n, if y = flip x i then
          (if Q x (flip x i) then 1 / ((n : ℝ) * 2 ^ n) else 0) else 0 := by
    intro y
    by_cases hq : Q x y
    · rw [if_pos hq, w]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : y = flip x i
      · rw [if_pos h, if_pos h, if_pos (h ▸ hq)]
      · rw [if_neg h, if_neg h]
    · rw [if_neg hq]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : y = flip x i
      · rw [if_pos h, if_neg (h ▸ hq)]
      · rw [if_neg h]
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem total (n : ℕ) (hn : 0 < n) :
    (∑ x : V n, ∑ i : Fin n, (1 / ((n : ℝ) * 2 ^ n))) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
  push_cast
  field_simp

theorem cutbound (n : ℕ) (hn : 0 < n) {L : Type} [DecidableEq L] (g : V n → L)
    (hgd : ∀ x y, g x = g y → dist (pt n x) (pt n y) < 1 / 4) :
    1 / 2 < ∑ x : V n, ∑ y : V n, if g x ≠ g y then w n x y else 0 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [wsum]
  set c : ℝ := 1 / ((n : ℝ) * 2 ^ n) with hc
  have hc0 : 0 < c := by positivity
  have hbase : ∃ base : L → V n, ∀ x, g (base (g x)) = g x :=
    ⟨fun l => if h : ∃ y, g y = l then h.choose else fun _ => false, fun x => by
      have h : ∃ y, g y = g x := ⟨x, rfl⟩
      beta_reduce
      rw [dif_pos h]; exact h.choose_spec⟩
  obtain ⟨base, hbase⟩ := hbase
  obtain ⟨b, hb1, hb2⟩ : ∃ b : V n → V n,
      (∀ x, g (b x) = g x) ∧ ∀ x y, g x = g y → b x = b y :=
    ⟨fun x => base (g x), hbase, fun x y h => by
      show base (g x) = base (g y)
      rw [h]⟩
  let T : V n → Fin n → ℝ := fun x i => if x i ≠ b x i then 1 else 0
  have hD : ∀ x, (∑ i : Fin n, T x i) < (n : ℝ) / 4 := by
    intro x
    have h1 := dist_sq n x (b x)
    have h2 := hgd x (b x) (hb1 x).symm
    have h3 : dist (pt n x) (pt n (b x)) ^ 2 < 1 / 16 := by
      have := dist_nonneg (x := pt n x) (y := pt n (b x))
      nlinarith
    rw [h1] at h3
    have h4 : (∑ i : Fin n, T x i)
        = ((Finset.univ.filter (fun k => x k ≠ b x k)).card : ℝ) := by
      simp only [T]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero]
      simp
    rw [h4]
    have h5 : (1 / (4 * (n : ℝ))) * ((Finset.univ.filter (fun k => x k ≠ b x k)).card : ℝ)
        = ((Finset.univ.filter (fun k => x k ≠ b x k)).card : ℝ) / (4 * n) := by
      field_simp
    rw [h5, div_lt_iff₀ (by positivity)] at h3
    linarith
  have hterm : ∀ (x : V n) (i : Fin n),
      c - c * T x i - c * T (flip x i) i ≤ (if g x ≠ g (flip x i) then c else 0) := by
    intro x i
    by_cases hg : g x = g (flip x i)
    · rw [if_neg (not_not.2 hg)]
      have hbb : b (flip x i) = b x := (hb2 _ _ hg).symm
      simp only [T, hbb, flip_same]
      by_cases hx : x i = b x i
      · have : (!x i) ≠ b x i := by rw [← hx]; cases x i <;> simp
        rw [if_neg (not_not.2 hx), if_pos this]; linarith
      · rw [if_pos hx]
        split_ifs <;> linarith
    · rw [if_pos hg]
      have h1 : 0 ≤ T x i := by simp only [T]; split_ifs <;> norm_num
      have h2 : 0 ≤ T (flip x i) i := by simp only [T]; split_ifs <;> norm_num
      nlinarith
  have hsw : (∑ x : V n, ∑ i : Fin n, T (flip x i) i) = ∑ x : V n, ∑ i : Fin n, T x i := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp (Function.Involutive.toPerm _ (flip_flip i)) (fun x => T x i)
  have hS : (∑ x : V n, ∑ i : Fin n, T x i) < 2 ^ n * ((n : ℝ) / 4) := by
    have : (∑ x : V n, ∑ i : Fin n, T x i) < ∑ _x : V n, (n : ℝ) / 4 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hD x
    simpa [Finset.sum_const, Finset.card_univ] using this
  have hlow : (∑ x : V n, ∑ i : Fin n, (c - c * T x i - c * T (flip x i) i))
      ≤ ∑ x : V n, ∑ i : Fin n, if g x ≠ g (flip x i) then c else 0 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hterm x i
  have hexp : (∑ x : V n, ∑ i : Fin n, (c - c * T x i - c * T (flip x i) i))
      = 1 - 2 * c * ∑ x : V n, ∑ i : Fin n, T x i := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsw, total n hn]
    ring
  have hfin : 2 * c * (2 ^ n * ((n : ℝ) / 4)) = 1 / 2 := by
    rw [hc]; field_simp; ring
  have : 2 * c * (∑ x : V n, ∑ i : Fin n, T x i) < 2 * c * (2 ^ n * ((n : ℝ) / 4)) :=
    mul_lt_mul_of_pos_left hS (by positivity)
  linarith

theorem tr {m n : ℕ} (e : Fin m ≃ V n) (F : V n → V n → ℝ) :
    (∑ i, ∑ j, F (e i) (e j)) = ∑ x, ∑ y, F x y :=
  (e.sum_comp (fun x => ∑ j, F x (e j))).trans
    (Finset.sum_congr rfl fun x _ => e.sum_comp (F x))

end OMA.W229

open Filter Topology OMA.W229 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249995.main) := by
  rintro ⟨radius, cut, hr, hcut, H⟩
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), radius ε < 1 / 4 ∧ cut ε < 1 / 2 ∧ 0 < ε :=
    (hr.eventually (Iio_mem_nhds (by norm_num))).and
      ((hcut.eventually (Iio_mem_nhds (by norm_num))).and self_mem_nhdsWithin)
  obtain ⟨ε, h1, h2, hε⟩ := ev.exists
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (4 * ε ^ 2))
  have hnR : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hnR
  have hsmall : 1 / (4 * (n : ℝ)) ≤ ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let e : Fin (2 ^ n) ≃ V n := (Fintype.equivFinOfCardEq (by simp)).symm
  have hadj : ∀ (x : V n) (i : Fin n), dist (pt n x) (pt n (flip x i)) ≤ ε := by
    intro x i
    have h := dist_sq n x (flip x i)
    have hcard : ((Finset.univ.filter (fun k => x k ≠ flip x i k)).card : ℝ) ≤ 1 := by
      have : (Finset.univ.filter (fun k => x k ≠ flip x i k)) ⊆ {i} := by
        intro k hk
        rw [Finset.mem_singleton]
        by_contra hki
        rw [Finset.mem_filter, flip_ne x i k hki] at hk
        exact hk.2 rfl
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      exact_mod_cast this
    have h3 : dist (pt n x) (pt n (flip x i)) ^ 2 ≤ ε ^ 2 := by
      rw [h]
      have : (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) := by positivity
      nlinarith
    exact abs_le_of_sq_le_sq' h3 hε.le |>.2
  obtain ⟨group, hg1, hg2⟩ := H ε hε n (2 ^ n) (fun i => pt n (e i)) (fun i j => w n (e i) (e j))
    (by
      intro i j
      have h := dist_sq n (e i) (e j)
      have hcard : ((Finset.univ.filter (fun k => e i k ≠ e j k)).card : ℝ) ≤ n := by
        have := Finset.card_le_univ (Finset.univ.filter (fun k => e i k ≠ e j k))
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have h3 : dist (pt n (e i)) (pt n (e j)) ^ 2 ≤ 1 / 4 := by
        rw [h]
        calc (1 / (4 * (n : ℝ))) * _ ≤ (1 / (4 * (n : ℝ))) * n :=
              mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = 1 / 4 := by field_simp
      have := dist_nonneg (x := pt n (e i)) (y := pt n (e j))
      nlinarith)
    (fun i j => w_nonneg n _ _)
    (by
      rw [tr e (fun x y => w n x y)]
      have := wsum n (fun _ _ => True)
      simp only [if_true] at this
      rw [this]
      exact total n hn0)
    (by
      rw [tr e (fun x y => if ε < dist (pt n x) (pt n y) then w n x y else 0), wsum]
      have : (∑ x : V n, ∑ i : Fin n,
          if ε < dist (pt n x) (pt n (flip x i)) then 1 / ((n : ℝ) * 2 ^ n) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg (not_lt.2 (hadj x i))]
      rw [this]; exact hε)
  have hcb := cutbound n hn0 (fun x => group (e.symm x)) (by
    intro x y hxy
    have := hg1 (e.symm x) (e.symm y) hxy
    simp only [Equiv.apply_symm_apply] at this
    linarith)
  have htr := tr e (fun x y => if group (e.symm x) ≠ group (e.symm y) then w n x y else 0)
  simp only [Equiv.symm_apply_apply] at htr
  rw [htr] at hg2
  linarith
