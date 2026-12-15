import OMAStatements.S_mo_330448

namespace OMA.X_mo_330448

open Matrix Finset
open OMA.S_mo_330448 (staircase)

abbrev V (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {n : ℕ}

def x (p : V n) : ℕ := p.val.1.val
def y (p : V n) : ℕ := p.val.2.val

theorem xy_lt (p : V n) : x p < y p := p.property
theorem y_lt (p : V n) : y p < n := p.val.2.isLt

def point (a b : ℕ) (h : a < b) (hb : b < n) : V n :=
  ⟨(⟨a, h.trans hb⟩, ⟨b, hb⟩), h⟩

@[simp] theorem x_point (a b : ℕ) (h : a < b) (hb : b < n) :
    x (point a b h hb) = a := rfl

@[simp] theorem y_point (a b : ℕ) (h : a < b) (hb : b < n) :
    y (point a b h hb) = b := rfl

theorem point_ext {p q : V n} (hx : x p = x q) (hy : y p = y q) : p = q :=
  Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext hy))

/-- The four coordinate updates keep a particle in place when its move is blocked. -/
def step (i : Fin 4) (p : V n) : V n :=
  have h := xy_lt p
  have hn := y_lt p
  ![point (x p - 1) (y p) (by omega) hn,
    point (min (x p + 1) (y p - 1)) (y p) (by omega) hn,
    point (x p) (max (y p - 1) (x p + 1)) (by omega) (by omega),
    point (x p) (min (y p + 1) (n - 1)) (by omega) (by omega)] i

theorem step_order (i : Fin 4) {p q : V n} (hx : x p ≤ x q) (hy : y p ≤ y q) :
    x (step i p) ≤ x (step i q) ∧ y (step i p) ≤ y (step i q) := by
  fin_cases i <;> simp [step] <;> omega

theorem adj_coords (p q : V n) : (staircase n).Adj p q ↔
    ((x p + 1 = x q ∨ x q + 1 = x p) ∧ y p = y q) ∨
    ((y p + 1 = y q ∨ y q + 1 = y p) ∧ x p = x q) := by
  simp only [staircase, SimpleGraph.induce_adj, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, x, y, Fin.ext_iff]

theorem step_neighbor (p q : V n) : (staircase n).Adj p q ↔
    ∃ i : Fin 4, step i p = q ∧ step i p ≠ p := by
  have hp := xy_lt p
  have hq := xy_lt q
  have hpn := y_lt p
  have hqn := y_lt q
  rw [adj_coords]
  constructor
  · rintro (⟨h | h, hy⟩ | ⟨h | h, hx⟩)
    · have he : step 1 p = q := point_ext (by simp [step]; omega) (by simpa [step])
      exact ⟨1, he, fun a ↦ by have := congrArg x (he.symm.trans a); omega⟩
    · have he : step 0 p = q := point_ext (by simp [step]; omega) (by simpa [step])
      exact ⟨0, he, fun a ↦ by have := congrArg x (he.symm.trans a); omega⟩
    · have he : step 3 p = q := point_ext (by simpa [step]) (by simp [step]; omega)
      exact ⟨3, he, fun a ↦ by have := congrArg y (he.symm.trans a); omega⟩
    · have he : step 2 p = q := point_ext (by simpa [step]) (by simp [step]; omega)
      exact ⟨2, he, fun a ↦ by have := congrArg y (he.symm.trans a); omega⟩
  · rintro ⟨i, rfl, hi⟩
    have hne : x (step i p) ≠ x p ∨ y (step i p) ≠ y p := by
      by_contra! h
      exact hi (point_ext h.1 h.2)
    fin_cases i <;> simp [step] at hne ⊢ <;> omega

theorem step_inj (p : V n) {i j : Fin 4}
    (hi : step i p ≠ p) (hj : step j p ≠ p) (h : step i p = step j p) : i = j := by
  have hp := xy_lt p
  have hn := y_lt p
  have hx := congrArg x h
  have hy := congrArg y h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exfalso
    apply hi
    apply point_ext
    all_goals simp [step] at hx hy ⊢ <;> omega

theorem lap_step [Fintype (V n)] [DecidableEq (V n)]
    [DecidableRel (staircase n).Adj] (f : V n → ℝ) (p : V n) :
    ((staircase n).lapMatrix ℝ *ᵥ f) p = ∑ i : Fin 4, (f p - f (step i p)) := by
  classical
  let s := (univ : Finset (Fin 4)).filter (fun i ↦ step i p ≠ p)
  have himage : s.image (fun i ↦ step i p) = (staircase n).neighborFinset p := by
    ext q
    simp [s, step_neighbor, and_comm]
  have hsum :
      ∑ q ∈ (staircase n).neighborFinset p, (f p - f q) =
        ∑ i ∈ s, (f p - f (step i p)) := by
    rw [← himage, Finset.sum_image]
    intro i hi j hj h
    exact step_inj p (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 h
  calc
    _ = ∑ q ∈ (staircase n).neighborFinset p, (f p - f q) := by
      rw [SimpleGraph.lapMatrix_mulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    _ = ∑ i ∈ s, (f p - f (step i p)) := hsum
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : step i p = p <;> simp [hi]

noncomputable def angle (n : ℕ) : ℝ := Real.pi / (2 * (n : ℝ))
noncomputable def gap (n : ℕ) : ℝ := 4 * Real.sin (angle n) ^ 2
noncomputable def wave (n : ℕ) (r : ℝ) : ℝ := -Real.cos ((2 * r + 1) * angle n)

noncomputable def lift (p : V n) : ℝ := wave n (x p) + wave n (y p)

theorem angle_pos (hn : 0 < n) : 0 < angle n := by
  unfold angle
  positivity

theorem wave_strict (hn : 0 < n) {a b : ℕ} (hab : a < b) (hb : b < n) :
    wave n a < wave n b := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : (a : ℝ) < b := by exact_mod_cast hab
  have hb' : (b : ℝ) + 1 ≤ n := by exact_mod_cast (show b + 1 ≤ n by omega)
  have hpos := angle_pos hn
  have hπ : 2 * (n : ℝ) * angle n = Real.pi := by
    unfold angle
    field_simp
  have aux (r : ℕ) (hr : (r : ℝ) + 1 ≤ n) :
      (2 * (r : ℝ) + 1) * angle n ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [← hπ]
      apply mul_le_mul_of_nonneg_right _ hpos.le
      linarith
  unfold wave
  apply neg_lt_neg
  refine Real.strictAntiOn_cos (aux a (by linarith)) (aux b hb') ?_
  exact mul_lt_mul_of_pos_right (by linarith) hpos

theorem lift_strict {p q : V n} (hx : x p ≤ x q) (hy : y p ≤ y q) (hne : p ≠ q) :
    lift p < lift q := by
  have hq := xy_lt q
  have hnq := y_lt q
  have hn : 0 < n := by omega
  rcases eq_or_lt_of_le hx with hx | hx
  · have hyy : y p < y q := lt_of_le_of_ne hy (fun h ↦ hne (point_ext hx h))
    exact add_lt_add_of_le_of_lt (by rw [hx]) (wave_strict hn hyy hnq)
  · have hy' : wave n (y p) ≤ wave n (y q) := by
      rcases eq_or_lt_of_le hy with h | h
      · rw [h]
      · exact (wave_strict hn h hnq).le
    exact add_lt_add_of_lt_of_le (wave_strict hn hx (by omega)) hy'

theorem wave_recurrence (r : ℝ) :
    2 * wave n r - wave n (r - 1) - wave n (r + 1) = gap n * wave n r := by
  unfold wave gap
  rw [show (2 * (r - 1) + 1) * angle n = (2 * r + 1) * angle n - 2 * angle n by ring,
    show (2 * (r + 1) + 1) * angle n = (2 * r + 1) * angle n + 2 * angle n by ring,
    Real.cos_sub, Real.cos_add, Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (angle n),
    congrArg (fun a : ℝ ↦ Real.cos ((2 * r + 1) * angle n) * a)
      (Real.sin_sq_add_cos_sq (angle n))]

theorem wave_left : wave n (-1) = wave n 0 := by
  unfold wave
  rw [show (2 * (-1 : ℝ) + 1) * angle n = -((2 * 0 + 1) * angle n) by ring,
    Real.cos_neg]

theorem wave_right (hn : 0 < n) : wave n n = wave n ((n : ℝ) - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ : 2 * (n : ℝ) * angle n = Real.pi := by
    unfold angle
    field_simp
  unfold wave
  rw [show (2 * (n : ℝ) + 1) * angle n = Real.pi + angle n by rw [← hπ]; ring,
    show (2 * ((n : ℝ) - 1) + 1) * angle n = Real.pi - angle n by rw [← hπ]; ring,
    add_comm Real.pi, Real.cos_add_pi, Real.cos_pi_sub]

theorem wave_clamp_left (a : ℕ) : wave n (↑(a - 1 : ℕ)) = wave n ((a : ℝ) - 1) := by
  by_cases ha : a = 0
  · simpa [ha] using (wave_left (n := n)).symm
  · rw [Nat.cast_sub (by omega)]
    norm_num

theorem wave_clamp_right {b : ℕ} (hb : b < n) :
    wave n (↑(min (b + 1) (n - 1) : ℕ)) = wave n ((b : ℝ) + 1) := by
  by_cases h : b + 1 ≤ n - 1
  · rw [min_eq_left h]
    norm_num
  · have he : b + 1 = n := by omega
    have her : (b : ℝ) + 1 = n := by exact_mod_cast he
    rw [min_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      her, wave_right (by omega)]

/-- The inward coordinate updates cancel each other in the lifted wave at adjacent particles. -/
theorem wave_inward (p : V n) :
    wave n (↑(min (x p + 1) (y p - 1) : ℕ)) +
        wave n (↑(max (y p - 1) (x p + 1) : ℕ)) =
      wave n ((x p : ℝ) + 1) + wave n ((y p : ℝ) - 1) := by
  have hp := xy_lt p
  have hm : (↑(y p - 1 : ℕ) : ℝ) = (y p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  by_cases h : x p + 1 ≤ y p - 1
  · rw [min_eq_left h, max_eq_left h, hm, Nat.cast_add, Nat.cast_one]
  · rw [min_eq_right (by omega), max_eq_right (by omega), hm, Nat.cast_add, Nat.cast_one]
    exact add_comm _ _

theorem lift_step (p : V n) : ∑ i : Fin 4, (lift p - lift (step i p)) = gap n * lift p := by
  have hp := y_lt p
  have hl := wave_clamp_left (n := n) (x p)
  have hr := wave_clamp_right hp
  have hi := wave_inward p
  have hx := wave_recurrence (n := n) (x p)
  have hy := wave_recurrence (n := n) (y p)
  simp [Fin.sum_univ_succ, lift, step, -Nat.cast_min, -Nat.cast_max]
  linarith


theorem step_sum {v : V n → ℝ} {a : ℝ}
    (h : ∀ p, ∑ i : Fin 4, (v p - v (step i p)) = a * v p) (p : V n) :
    ∑ i : Fin 4, v (step i p) = (4 - a) * v p := by
  have he := h p
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  norm_num at he
  linarith

/-- At a pair attaining the maximum absolute slope, the order-preserving updates bound the
difference of an eigenfunction by the corresponding difference of the increasing eigenfunction. -/
theorem lower_bound [Fintype (V n)] (hn : 3 ≤ n) {t : ℝ} {v : V n → ℝ}
    (ht : t ≠ 0) (hv : v ≠ 0)
    (he : ∀ p, ∑ i : Fin 4, (v p - v (step i p)) = t * v p) : gap n ≤ t := by
  classical
  let b : V n := point 0 1 (by omega) (by omega)
  have hnonconst : ∃ q, v q ≠ v b := by
    by_contra! h
    have hz : t * v b = 0 := by simpa only [h, sub_self, sum_const_zero] using (he b).symm
    apply hv
    funext p
    exact (h p).trans ((mul_eq_zero.mp hz).resolve_left ht)
  obtain ⟨q, hq⟩ := hnonconst
  have hbq : x b ≤ x q ∧ y b ≤ y q ∧ b ≠ q := by
    have hxy := xy_lt q
    simp only [b, x_point, y_point]
    exact ⟨by omega, by omega, Ne.symm (fun h ↦ hq (congrArg v h))⟩
  let pairs := (univ : Finset (V n × V n)).filter
    (fun pq ↦ x pq.1 ≤ x pq.2 ∧ y pq.1 ≤ y pq.2 ∧ pq.1 ≠ pq.2)
  have mem_pairs (p q : V n) : (p, q) ∈ pairs ↔ x p ≤ x q ∧ y p ≤ y q ∧ p ≠ q := by
    simp [pairs]
  let slope (pq : V n × V n) := |v pq.2 - v pq.1| / (lift pq.2 - lift pq.1)
  obtain ⟨⟨r, s⟩, hrs, hmax⟩ := pairs.exists_max_image slope ⟨(b, q), (mem_pairs ..).2 hbq⟩
  let m := slope (r, s)
  have hrs' := (mem_pairs ..).1 hrs
  have hd : 0 < lift s - lift r := sub_pos.mpr (lift_strict hrs'.1 hrs'.2.1 hrs'.2.2)
  have hm : 0 < m := by
    have hpositive : 0 < slope (b, q) :=
      div_pos (abs_pos.mpr (sub_ne_zero.mpr hq))
        (sub_pos.mpr (lift_strict hbq.1 hbq.2.1 hbq.2.2))
    exact hpositive.trans_le (hmax (b, q) ((mem_pairs ..).2 hbq))
  have hvalue : |v s - v r| = m * (lift s - lift r) := by
    exact (div_eq_iff hd.ne').mp rfl
  have hbound (p q : V n) (hx : x p ≤ x q) (hy : y p ≤ y q) :
      |v q - v p| ≤ m * (lift q - lift p) := by
    by_cases h : p = q
    · subst q
      simp
    · have hpq : 0 < lift q - lift p := sub_pos.mpr (lift_strict hx hy h)
      exact (div_le_iff₀ hpq).mp (hmax (p, q) ((mem_pairs ..).2 ⟨hx, hy, h⟩))
  have htel {f : V n → ℝ} {a : ℝ}
      (hf : ∀ p, ∑ i : Fin 4, (f p - f (step i p)) = a * f p) :
      ∑ i : Fin 4, (f (step i s) - f (step i r)) = (4 - a) * (f s - f r) := by
    rw [sum_sub_distrib, step_sum hf, step_sum hf, mul_sub]
  have hcmp :
      (4 - t) * |v s - v r| ≤ m * ((4 - gap n) * (lift s - lift r)) := calc
    _ ≤ |(4 - t) * (v s - v r)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = |∑ i : Fin 4, (v (step i s) - v (step i r))| := by rw [htel he]
    _ ≤ ∑ i : Fin 4, |v (step i s) - v (step i r)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, m * (lift (step i s) - lift (step i r)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := step_order i hrs'.1 hrs'.2.1
      exact hbound _ _ h.1 h.2
    _ = _ := by rw [← mul_sum, htel lift_step]
  rw [hvalue, ← mul_left_comm m, ← mul_assoc, ← mul_assoc] at hcmp
  have hc : 0 < m * (lift s - lift r) := mul_pos hm hd
  have hc' : (4 - t) * (m * (lift s - lift r)) ≤ (4 - gap n) * (m * (lift s - lift r)) := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcmp
  have := le_of_mul_le_mul_right hc' hc
  linarith

theorem gap_pos (hn : 3 ≤ n) : 0 < gap n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : angle n < Real.pi := by
    unfold angle
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi (angle_pos (by omega : 0 < n)) ha
  unfold gap
  positivity

theorem lift_nonzero (hn : 3 ≤ n) : (lift : V n → ℝ) ≠ 0 := by
  let p : V n := point 0 1 (by omega) (by omega)
  let q : V n := point 0 2 (by omega) (by omega)
  have hne : p ≠ q := by
    intro h
    have := congrArg y h
    simp [p, q] at this
  have hh : lift p < lift q := lift_strict (by simp [p, q]) (by simp [p, q]) hne
  intro h
  rw [h] at hh
  exact (lt_irrefl _ hh)

end OMA.X_mo_330448

open OMA.X_mo_330448 in
theorem OMA.solution : type_of% @OMA.S_mo_330448.main := by
  classical
  intro n hn
  change IsLeast _ (gap n)
  constructor
  · refine ⟨(gap_pos hn).ne', lift, lift_nonzero hn, ?_⟩
    funext p
    rw [lap_step]
    exact lift_step p
  · rintro t ⟨ht, v, hv, he⟩
    apply lower_bound hn ht hv
    intro p
    have hp := congrFun he p
    rw [lap_step] at hp
    exact hp
