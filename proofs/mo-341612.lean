import OMAStatements.S_mo_341612

/-!
For More Anonymous's MathOverflow question 341612. Compare two
normalizations with a shared leftover amplitude. The resulting additive
function on the unit interval is pinned down by rational lower bounds
and complementation. The binary countermodel uses the cubic 3t²−2t³.
-/

-- Credit: @fallen-blossom

open OMA.S_mo_341612

private theorem onInterval (f : ℝ → ℝ) (h1 : f 1 = 1)
    (hn : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → f (x + y) = f x + f y) :
    ∀ x, 0 ≤ x → x ≤ 1 → f x = x := by
  have h0 : f 0 = 0 := by
    have h := ha 0 0 le_rfl le_rfl (by norm_num)
    rw [add_zero] at h
    linarith
  have mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : f x ≤ f y := by
    have he := ha x (y - x) hx (by linarith) (by linarith)
    rw [show x + (y - x) = y by ring] at he
    linarith [hn (y - x) (by linarith) (by linarith)]
  have mult (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : (k : ℝ) * t ≤ 1) :
      f (k * t) = k * f t := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (by positivity) ht hk,
        ih (by linarith), add_mul, one_mul]
  have lower (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ f x := by
    by_contra! bad
    have hd : 0 < x - f x := sub_pos.mpr bad
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - f x))
    have hpos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hgap : 1 < (n : ℝ) * (x - f x) := (div_lt_iff₀ hd).mp hn
    let t : ℝ := 1 / n
    have hnt : (n : ℝ) * t = 1 := mul_div_cancel₀ _ hpos.ne'
    have ht : 0 ≤ t := by unfold t; positivity
    have hft : f t = t := by
      have hn' := mult t ht n hnt.le
      rw [hnt, h1] at hn'
      exact mul_left_cancel₀ hpos.ne' (hn'.symm.trans hnt.symm)
    let k := ⌊x * n⌋₊
    have hk : (k : ℝ) ≤ x * n := Nat.floor_le (by positivity)
    have hk' : x * n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkt : (k : ℝ) * t ≤ x := by
      unfold t
      rw [mul_one_div]
      exact (div_le_iff₀ hpos).mpr hk
    have hnear := mono (by positivity) hkt hx1
    rw [mult t ht k (hkt.trans hx1), hft] at hnear
    unfold t at hnear
    rw [mul_one_div] at hnear
    have := (div_le_iff₀ hpos).mp hnear
    nlinarith
  intro x hx hx1
  have h := ha x (1 - x) hx (by linarith) (by linarith)
  rw [show x + (1 - x) = 1 by ring, h1] at h
  linarith [lower x hx hx1, lower (1 - x) (by linarith) (by linarith)]

private theorem deriveRule (p : ℂ → ℝ) (hp : Nonnegative p)
    (hb : BinaryLaw p) (ht : TernaryLaw p) : Born p := by
  let a (t : ℝ) : ℂ := Real.sqrt t
  have h (t : ℝ) (ht : 0 ≤ t) : ‖a t‖ ^ 2 = t := by
    unfold a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
  let f (t : ℝ) := p (a t)
  have h1 : f 1 = 1 := by
    have b := hb (a 1) (a 0) (by rw [h 1 (by norm_num), h 0 le_rfl]; norm_num)
    have t := ht (a 1) (a 0) (a 0) (by rw [h 1 (by norm_num), h 0 le_rfl]; norm_num)
    unfold f
    linarith
  have hn (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ f x :=
    hp _ ((h x hx).le.trans hx1)
  have ha (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
      f (x + y) = f x + f y := by
    have hr := h (1 - (x + y)) (by linarith)
    have b := hb (a (x + y)) (a (1 - (x + y))) (by rw [h _ (add_nonneg hx hy), hr]; ring)
    have t := ht (a x) (a y) (a (1 - (x + y))) (by rw [h _ hx, h _ hy, hr]; ring)
    unfold f
    linarith
  intro z hz
  have hr := h (1 - ‖z‖ ^ 2) (by linarith)
  have b := hb z (a (1 - ‖z‖ ^ 2)) (by rw [hr]; ring)
  have c := onInterval f h1 hn ha (1 - ‖z‖ ^ 2) (by linarith) (by nlinarith [sq_nonneg ‖z‖])
  unfold f at c
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_341612.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨hp, hb, ht⟩
      exact deriveRule p hp hb ht
    · intro hp
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rw [hp z hz]
        exact sq_nonneg _
      · intro z w h
        rw [hp z (by linarith [sq_nonneg ‖w‖]), hp w (by linarith [sq_nonneg ‖z‖])]
        exact h
      · intro z w u h
        have h1 := sq_nonneg ‖z‖
        have h2 := sq_nonneg ‖w‖
        have h3 := sq_nonneg ‖u‖
        rw [hp z (by linarith), hp w (by linarith), hp u (by linarith)]
        exact h
  · intro p hp hb ht n z h
    have he (i : Fin n) : p (z i) = ‖z i‖ ^ 2 :=
      deriveRule p hp hb ht _ ((Finset.single_le_sum
        (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h.le)
    exact ⟨he, (Finset.sum_congr rfl fun i _ => he i).trans h⟩
  · let p (z : ℂ) := (‖z‖ ^ 2) ^ 2 * (3 - 2 * ‖z‖ ^ 2)
    have hp : Nonnegative p := fun z hz => mul_nonneg (sq_nonneg _) (by linarith)
    have hb : BinaryLaw p := by
      intro z w h
      have hw : ‖w‖ ^ 2 = 1 - ‖z‖ ^ 2 := by linarith
      unfold p
      rw [hw]
      ring
    have bad : ¬ Born p := by
      intro h
      have he := h ((1 / 2 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num)
      unfold p at he
      rw [Complex.norm_real, Real.norm_eq_abs] at he
      norm_num at he
    exact ⟨p, by unfold p; fun_prop, hp, hb, by norm_num [p], by norm_num [p],
      fun z w h => by unfold p; rw [h], bad, fun ht => bad (deriveRule p hp hb ht)⟩

