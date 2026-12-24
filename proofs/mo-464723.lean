import OMAStatements.S_mo_464723
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.Round

namespace OMA.P_mo_464723
open OMA.S_mo_464723

/-! ### Part 1 -/

theorem det_add (v w : Fin 2 → ℤ) (k : ℤ) : det2 v (w + k • v) = det2 v w := by
  simp [det2]; ring

theorem det_neg_add (v w : Fin 2 → ℤ) (k : ℤ) : det2 v (-w + k • v) = -det2 v w := by
  simp [det2]; ring

theorem prim_mul (v u : Fin 2 → ℤ) (a b : ℤ) (hab : a * v 0 + b * v 1 = 1)
    (E : v 0 * u 1 - v 1 * u 0 = 0) : u = (a * u 0 + b * u 1) • v := by
  funext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]
    show u 0 = (a * u 0 + b * u 1) * v 0
    linear_combination (-u 0) * hab - b * E
  · simp only [Pi.smul_apply, smul_eq_mul]
    show u 1 = (a * u 0 + b * u 1) * v 1
    linear_combination (-u 1) * hab + a * E

theorem ex_assoc (v : Fin 2 → ℤ) (hv : IsPrimitive v) : ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ := by
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨fun i => if i = 0 then -b else a, ?_⟩
  have e : det2 v (fun i => if i = 0 then -b else a) = 1 := by
    simp [det2]; linear_combination hab
  show |det2 v _| = 1
  rw [e]; exact abs_one

theorem assoc_prim (v w : Fin 2 → ℤ) (h : IsAssociated v w) : IsPrimitive w := by
  unfold IsAssociated det2 at h
  rcases (abs_eq (zero_le_one)).mp h with h1 | h1
  · exact ⟨-v 1, v 0, by linear_combination h1⟩
  · exact ⟨v 1, -v 0, by linear_combination -h1⟩

theorem assoc_iff (v : Fin 2 → ℤ) (hv : IsPrimitive v) (w₀ w : Fin 2 → ℤ)
    (h0 : IsAssociated v w₀) :
    IsAssociated v w ↔ ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := hv
    unfold IsAssociated at h h0
    have same : det2 v w = det2 v w₀ → ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := by
      intro hs
      have E : v 0 * (w - w₀) 1 - v 1 * (w - w₀) 0 = 0 := by
        simp only [Pi.sub_apply]; unfold det2 at hs; linarith
      exact ⟨_, Or.inl (sub_eq_iff_eq_add'.mp (prim_mul v (w - w₀) a b hab E))⟩
    have opp : det2 v w = -det2 v w₀ → ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := by
      intro hs
      have E : v 0 * (w - -w₀) 1 - v 1 * (w - -w₀) 0 = 0 := by
        simp only [Pi.sub_apply, Pi.neg_apply]; unfold det2 at hs; linarith
      exact ⟨_, Or.inr (sub_eq_iff_eq_add'.mp (prim_mul v (w - -w₀) a b hab E))⟩
    rcases (abs_eq (zero_le_one)).mp h with h1 | h1 <;>
      rcases (abs_eq (zero_le_one)).mp h0 with h2 | h2
    · exact same (by rw [h1, h2])
    · exact opp (by rw [h1, h2]; ring)
    · exact opp (by rw [h1, h2])
    · exact same (by rw [h1, h2])
  · rintro ⟨k, rfl | rfl⟩
    · unfold IsAssociated at *; rw [det_add]; exact h0
    · unfold IsAssociated at *; rw [det_neg_add, abs_neg]; exact h0

/-! ### Part 2 -/

theorem toR2_add_smul (w v : Fin 2 → ℤ) (k : ℤ) :
    toR2 (w + k • v) = toR2 w + (k : ℝ) • toR2 v := by
  funext i; simp [toR2]

theorem toR2_neg_add_smul (w v : Fin 2 → ℤ) (k : ℤ) :
    toR2 (-w + k • v) = -(toR2 w + ((-k : ℤ) : ℝ) • toR2 v) := by
  funext i; simp [toR2]; ring

theorem lip (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (p q : ℝ) :
    N (a + p • b) ≤ N (a + q • b) + N b * |p - q| := by
  have e : a + p • b = (a + q • b) + (p - q) • b := by rw [sub_smul]; abel
  have h := map_add_le_add N (a + q • b) ((p - q) • b)
  rw [← e, map_smul_eq_mul, Real.norm_eq_abs] at h
  linarith

theorem lower (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (t : ℝ) :
    N b * |t| - N a ≤ N (a + t • b) := by
  have h := map_add_le_add N (a + t • b) (-a)
  rw [show a + t • b + -a = t • b by abel, map_smul_eq_mul, Real.norm_eq_abs,
    map_neg_eq_map] at h
  linarith

theorem exists_min_int (g : ℤ → ℝ) (c C : ℝ) (hc : 0 < c)
    (hg : ∀ k : ℤ, c * |(k : ℝ)| - C ≤ g k) : ∃ k₀, ∀ k, g k₀ ≤ g k := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((g 0 + C) / c)
  have hM' : g 0 + C < c * M := by rw [div_lt_iff₀ hc] at hM; linarith
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image (Finset.Icc (-(M : ℤ)) M) g ⟨0, by simp⟩
  refine ⟨k₀, fun k => ?_⟩
  by_cases hk : k ∈ Finset.Icc (-(M : ℤ)) M
  · exact hmin k hk
  · have h0 := hmin 0 (by simp)
    have hk' : (M : ℝ) < |(k : ℝ)| := by
      rw [Finset.mem_Icc] at hk
      have h1 : (M : ℤ) < |k| := by
        rw [lt_abs]; omega
      have h2 := (Int.cast_lt (R := ℝ)).2 h1
      simpa using h2
    have h3 := hg k
    have h4 := mul_lt_mul_of_pos_left hk' hc
    linarith

theorem exists_min_real (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (hb : 0 < N b) :
    ∃ t₀ : ℝ, ∀ t : ℝ, N (a + t₀ • b) ≤ N (a + t • b) := by
  have hT : 0 ≤ 2 * N a / N b := by
    have := apply_nonneg N a
    positivity
  have hcont : Continuous (fun t : ℝ => N (a + t • b)) := by
    have hlip : LipschitzWith ⟨N b, hb.le⟩ (fun t : ℝ => N (a + t • b)) := by
      apply LipschitzWith.of_dist_le_mul
      intro t s
      rw [Real.dist_eq, Real.dist_eq]
      show |N (a + t • b) - N (a + s • b)| ≤ N b * |t - s|
      rw [abs_le]; constructor
      · have h := lip N a b s t; rw [abs_sub_comm] at h; linarith
      · have h := lip N a b t s; linarith
    exact hlip.continuous
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by simp [hT]⟩ : (Set.Icc (-(2 * N a / N b)) (2 * N a / N b)).Nonempty)
    hcont.continuousOn
  rw [isMinOn_iff] at hmin
  refine ⟨t₀, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-(2 * N a / N b)) (2 * N a / N b)
  · exact hmin t ht
  · have h0 : N (a + t₀ • b) ≤ N (a + (0 : ℝ) • b) := hmin 0 (by simp [hT])
    rw [zero_smul, add_zero] at h0
    have hk : 2 * N a / N b < |t| := by
      rw [Set.mem_Icc] at ht
      rw [lt_abs]; by_contra hcon; push Not at hcon
      exact ht ⟨by linarith [hcon.2], hcon.1⟩
    have h1 := lower N a b t
    rw [div_lt_iff₀ hb] at hk
    linarith

theorem part2 (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ u, N u = 0 → u = 0)
    (v : Fin 2 → ℤ) (hv : IsPrimitive v) :
    ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
      ∃ h : ℝ,
        (∀ w : Fin 2 → ℤ, IsAssociated v w →
          ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
        (∃ t₀ : ℝ, N (toR2 w₀ + t₀ • toR2 v) = h) ∧
        h ≤ N (toR2 w₀) ∧
        N (toR2 w₀) ≤ h + N (toR2 v) / 2 := by
  have hNv : 0 < N (toR2 v) := by
    rcases (apply_nonneg N (toR2 v)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := hN _ h.symm
      have e0 : v 0 = 0 := by have := congrFun h0 0; simpa [toR2] using this
      have e1 : v 1 = 0 := by have := congrFun h0 1; simpa [toR2] using this
      unfold IsPrimitive at hv; rw [e0, e1] at hv
      exact not_isCoprime_zero_zero hv
  obtain ⟨w₁, hw₁⟩ := ex_assoc v hv
  obtain ⟨k₀, hk₀⟩ := exists_min_int (fun k : ℤ => N (toR2 w₁ + (k : ℝ) • toR2 v))
    (N (toR2 v)) (N (toR2 w₁)) hNv (fun k => lower N _ _ k)
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀, w₀ = w₁ + k₀ • v := ⟨_, rfl⟩
  have hw₀ : IsAssociated v w₀ := (assoc_iff v hv w₁ w₀ hw₁).2 ⟨k₀, Or.inl hw₀def⟩
  have e₀ : toR2 w₀ = toR2 w₁ + (k₀ : ℝ) • toR2 v := by rw [hw₀def]; exact toR2_add_smul _ _ _
  have hminw : ∀ w, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w) := by
    intro w hw
    obtain ⟨k, rfl | rfl⟩ := (assoc_iff v hv w₁ w hw₁).1 hw
    · rw [e₀, toR2_add_smul]; exact hk₀ k
    · rw [e₀, toR2_neg_add_smul, map_neg_eq_map]; exact hk₀ (-k)
  obtain ⟨t₀, ht₀⟩ := exists_min_real N (toR2 w₀) (toR2 v) hNv
  have hplus : IsAssociated v (w₀ + v) :=
    (assoc_iff v hv w₀ _ hw₀).2 ⟨1, Or.inl (by simp)⟩
  have hminus : IsAssociated v (w₀ - v) :=
    (assoc_iff v hv w₀ _ hw₀).2 ⟨-1, Or.inl (by simp [sub_eq_add_neg])⟩
  refine ⟨w₀, hw₀, hminw, hminw _ hplus, hminw _ hminus, N (toR2 w₀ + t₀ • toR2 v), ?_,
    ⟨t₀, rfl⟩, ?_, ?_⟩
  · intro w hw t
    obtain ⟨k, rfl | rfl⟩ := (assoc_iff v hv w₀ w hw₀).1 hw
    · rw [toR2_add_smul, add_assoc, ← add_smul]; exact ht₀ _
    · rw [toR2_neg_add_smul]
      have e : -(toR2 w₀ + ((-k : ℤ) : ℝ) • toR2 v) + t • toR2 v =
          -(toR2 w₀ + (((-k : ℤ) : ℝ) - t) • toR2 v) := by rw [sub_smul]; abel
      rw [e, map_neg_eq_map]; exact ht₀ _
  · have h := ht₀ 0
    rw [zero_smul, add_zero] at h; exact h
  · have hk := (assoc_iff v hv w₀ (w₀ + (round t₀) • v) hw₀).2 ⟨round t₀, Or.inl rfl⟩
    have h1 := hminw _ hk
    rw [toR2_add_smul] at h1
    have h2 := lip N (toR2 w₀) (toR2 v) (round t₀ : ℝ) t₀
    have h3 := abs_sub_round t₀
    rw [abs_sub_comm] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (apply_nonneg N (toR2 v))
    linarith

/-! ### Parts 3 and 4 -/

theorem step_inv (x : ℝ) (p : ℝ × ℝ)
    (h : 2 < p.1 ∧ 2 < p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = x * p.1 * p.2) :
    2 < (vietaStep x p).1 ∧ 2 < (vietaStep x p).2 ∧
      x ^ 2 + (vietaStep x p).1 ^ 2 + (vietaStep x p).2 ^ 2 =
        x * (vietaStep x p).1 * (vietaStep x p).2 := by
  obtain ⟨y, z⟩ := p
  obtain ⟨hy, hz, hm⟩ := h
  simp only at hy hz hm
  simp only [vietaStep]
  refine ⟨hz, ?_, by linear_combination hm⟩
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_pos.2 hy).le (sub_nonneg.2 hc), sq_nonneg (x - z)]

theorem prev_inv (x : ℝ) (p : ℝ × ℝ)
    (h : 2 < p.1 ∧ 2 < p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = x * p.1 * p.2) :
    2 < (vietaPrev x p).1 ∧ 2 < (vietaPrev x p).2 ∧
      x ^ 2 + (vietaPrev x p).1 ^ 2 + (vietaPrev x p).2 ^ 2 =
        x * (vietaPrev x p).1 * (vietaPrev x p).2 := by
  obtain ⟨y, z⟩ := p
  obtain ⟨hy, hz, hm⟩ := h
  simp only at hy hz hm
  simp only [vietaPrev]
  refine ⟨?_, hy, by linear_combination hm⟩
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_pos.2 hz).le (sub_nonneg.2 hc), sq_nonneg (x - y)]

theorem step_prev (x : ℝ) (p : ℝ × ℝ) : vietaStep x (vietaPrev x p) = p := by
  obtain ⟨p1, p2⟩ := p; simp [vietaStep, vietaPrev]

theorem prev_step (x : ℝ) (p : ℝ × ℝ) : vietaPrev x (vietaStep x p) = p := by
  obtain ⟨p1, p2⟩ := p; simp [vietaStep, vietaPrev]

theorem orbit_succ (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n + 1) = vietaStep x (vietaOrbit x y z n) := by
  cases n with
  | ofNat k =>
    show (vietaStep x)^[k + 1] (y, z) = vietaStep x ((vietaStep x)^[k] (y, z))
    rw [Function.iterate_succ_apply']
  | negSucc k =>
    cases k with
    | zero =>
      show (y, z) = vietaStep x ((vietaPrev x)^[1] (y, z))
      rw [Function.iterate_one, step_prev]
    | succ j =>
      show (vietaPrev x)^[j + 1] (y, z) = vietaStep x ((vietaPrev x)^[j + 1 + 1] (y, z))
      rw [Function.iterate_succ_apply' (vietaPrev x) (j + 1), step_prev]

theorem orbit_inv (x y z : ℝ) (hy : 2 < y) (hz : 2 < z)
    (hm : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) (n : ℤ) :
    2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
      x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
        x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2 := by
  refine Int.induction_on n ?_ ?_ ?_
  · exact ⟨hy, hz, hm⟩
  · intro i ih
    rw [orbit_succ]; exact step_inv x _ ih
  · intro i ih
    have e := orbit_succ x y z (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring] at e
    have e2 : vietaOrbit x y z (-(i : ℤ) - 1) = vietaPrev x (vietaOrbit x y z (-(i : ℤ))) := by
      rw [e, prev_step]
    rw [e2]; exact prev_inv x _ ih

theorem seq_main (a d : ℤ → ℝ) (x : ℝ) (hx : 2 < x) (ha : ∀ n, 2 < a n)
    (hrec : ∀ n, a (n + 2) = x * a (n + 1) - a n) (hdef : ∀ n, d n = a (n + 1) - a n) :
    (∃ n₀, ∀ n, a n₀ ≤ a n) ∧
      ∀ n₀, (a n₀ ≤ a (n₀ + 1) ∧ a n₀ ≤ a (n₀ - 1)) ↔ ∀ n, a n₀ ≤ a n := by
  have hc : 0 < 2 * (x - 2) := by linarith
  have hd : ∀ n, d n + 2 * (x - 2) < d (n + 1) := by
    intro n
    rw [hdef, hdef, show n + 1 + 1 = n + 2 by ring, hrec n]
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 (ha (n + 1)))]
  have hmono : StrictMono d := strictMono_int_of_lt_succ (fun n => by linarith [hd n])
  have loc : ∀ n₀, a n₀ ≤ a (n₀ + 1) → a n₀ ≤ a (n₀ - 1) → ∀ n, a n₀ ≤ a n := by
    intro n₀ h1 h2
    have hr : ∀ m : ℕ, a n₀ ≤ a (n₀ + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h := hmono.monotone (show n₀ ≤ n₀ + (m : ℤ) by omega)
        rw [hdef, hdef] at h
        push_cast; rw [← add_assoc]; linarith
    have hl : ∀ m : ℕ, a n₀ ≤ a (n₀ - m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h := hmono.monotone (show n₀ - (m : ℤ) - 1 ≤ n₀ - 1 by omega)
        rw [hdef, hdef, show n₀ - (m : ℤ) - 1 + 1 = n₀ - m by ring,
          show n₀ - 1 + 1 = n₀ by ring] at h
        push_cast; rw [show n₀ - ((m : ℤ) + 1) = n₀ - m - 1 by ring]; linarith
    intro n
    rcases le_total n₀ n with h | h
    · have h3 := hr (n - n₀).toNat
      rwa [Int.toNat_of_nonneg (by omega), show n₀ + (n - n₀) = n by ring] at h3
    · have h3 := hl (n₀ - n).toNat
      rwa [Int.toNat_of_nonneg (by omega), show n₀ - (n₀ - n) = n by ring] at h3
  refine ⟨?_, fun n₀ => ⟨fun h => loc n₀ h.1 h.2, fun h => ⟨h _, h _⟩⟩⟩
  have up : ∀ m : ℕ, d 0 + 2 * (x - 2) * m ≤ d m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hd m
      push_cast; linarith
  have dn : ∀ m : ℕ, d (-(m : ℤ)) ≤ d 0 - 2 * (x - 2) * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hd (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -m by ring] at h
      push_cast; rw [show -((m : ℤ) + 1) = -m - 1 by ring]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (|d 0| / (2 * (x - 2)))
  have hM' : |d 0| < 2 * (x - 2) * M := by rw [div_lt_iff₀ hc] at hM; linarith
  have h0 := abs_le.1 (le_refl |d 0|)
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, 0 ≤ d z → b ≤ z := by
    refine ⟨-(M : ℤ), fun z hz => ?_⟩
    by_contra hlt; push Not at hlt
    have h1 := hmono hlt
    have h2 := dn M
    linarith [h0.1, h0.2]
  have hinh : ∃ z : ℤ, 0 ≤ d z := ⟨(M : ℤ), by have h1 := up M; linarith [h0.1, h0.2]⟩
  obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd (P := fun z => 0 ≤ d z) hbdd hinh
  refine ⟨lb, loc lb ?_ ?_⟩
  · have h1 := hdef lb
    have h2 : 0 ≤ d lb := hlb
    linarith
  · have h1 : ¬ (0 ≤ d (lb - 1)) := fun h => by have h2 := hmin (lb - 1) h; omega
    have h2 := hdef (lb - 1)
    rw [show lb - 1 + 1 = lb by ring] at h2
    linarith

theorem part3 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (hm : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    (2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y)) ∧
      (2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y) ∧
      1 / x ^ 2 + 1 / y ^ 2 ≤ 1 / 4 ∧
      ∀ l l' : ℝ, 0 < l → 0 < l' →
        x = 2 * Real.cosh (l / 2) → y = 2 * Real.cosh (l' / 2) →
        1 ≤ Real.sinh (l / 2) * Real.sinh (l' / 2) := by
  have hs := step_inv x (y, z) ⟨hy, hz, hm⟩
  have hp := prev_inv x (y, z) ⟨hy, hz, hm⟩
  simp only [vietaStep] at hs
  simp only [vietaPrev] at hp
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have key : 4 * (x ^ 2 + y ^ 2) ≤ x ^ 2 * y ^ 2 := by nlinarith [sq_nonneg (2 * z - x * y)]
  refine ⟨⟨hs.2.1, hs.2.2⟩, ⟨hp.1, hp.2.2⟩, ?_, ?_⟩
  · rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro l l' hl hl' hxl hyl
    have s1 : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (by linarith)
    have s2 : 0 < Real.sinh (l' / 2) := Real.sinh_pos_iff.2 (by linarith)
    have c1 := Real.cosh_sq (l / 2)
    have c2 := Real.cosh_sq (l' / 2)
    have e1 : Real.sinh (l / 2) ^ 2 = x ^ 2 / 4 - 1 := by rw [hxl]; linarith
    have e2 : Real.sinh (l' / 2) ^ 2 = y ^ 2 / 4 - 1 := by rw [hyl]; linarith
    have hpp : 1 ≤ (Real.sinh (l / 2) * Real.sinh (l' / 2)) ^ 2 := by
      rw [mul_pow, e1, e2]; nlinarith
    by_contra hlt; push Not at hlt
    have hpos := mul_pos s1 s2
    nlinarith

theorem part4 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (hm : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    (∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2) ∧
      (∃ n₀ : ℤ, ∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1) ∧
      (∀ n₀ : ℤ,
        ((vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ + 1)).1 ∧
         (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ - 1)).1) ↔
        (∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1)) := by
  have hrec : ∀ n : ℤ, (vietaOrbit x y z (n + 2)).1 =
      x * (vietaOrbit x y z (n + 1)).1 - (vietaOrbit x y z n).1 := by
    intro n
    rw [show n + 2 = n + 1 + 1 by ring, orbit_succ x y z (n + 1), orbit_succ x y z n]
    rfl
  obtain ⟨h1, h2⟩ := seq_main (fun n => (vietaOrbit x y z n).1)
    (fun n => (vietaOrbit x y z (n + 1)).1 - (vietaOrbit x y z n).1) x hx
    (fun n => (orbit_inv x y z hy hz hm n).1) hrec (fun n => rfl)
  exact ⟨orbit_inv x y z hy hz hm, h1, h2⟩

end OMA.P_mo_464723

open OMA.S_mo_464723 OMA.P_mo_464723 in
/-- Bezout parametrisation of associated generators, coercive minimisation of the norm over the integer coset and the real line, and strict convexity of the Vieta orbit. -/
theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  refine ⟨fun v hv => ⟨ex_assoc v hv, fun w hw => assoc_prim v w hw,
    fun w₀ w h0 => assoc_iff v hv w₀ w h0⟩, fun N hN v hv => part2 N hN v hv,
    fun x y z hx hy hz hm => part3 x y z hx hy hz hm,
    fun x y z hx hy hz hm => part4 x y z hx hy hz hm⟩
