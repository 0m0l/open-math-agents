import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1
import Mathlib

-- Step Erdos1013.erdos_1013.parts.ii.R2.H2.R1.H2 (own proof).
-- Shearer-type induction: for a triangle-free graph, a vertex set S has an independent subset of
-- size at least |S| f(average degree) with f(d) = log(d+8)/(16(d+8)) (convex, decreasing, and
-- 1 - (1+d) f + f'(d)(d - d^2) >= 0); hence independent sets of size L sqrt|S| once |S| is large,
-- greedy colouring gives chi <= M + 2 sqrt(n)/L, and Mycielski graphs (FormalConjecturesForMathlib)
-- show h3 k is attained. A different proof of a stronger bound by senamakel is on main as
-- Erdos1013.erdos_1013.variants.graver_yackel; it was not used here.

namespace OMA.P_E1013H2

open Real Finset

noncomputable def φ (y : ℝ) : ℝ := log y / y
noncomputable def φ' (y : ℝ) : ℝ := (1 - log y) / y ^ 2
noncomputable def φ'' (y : ℝ) : ℝ := (2 * log y - 3) / y ^ 3

theorem hasDerivAt_φ {y : ℝ} (hy : 0 < y) : HasDerivAt φ (φ' y) y := by
  have h := (hasDerivAt_log hy.ne').div (hasDerivAt_id y) hy.ne'
  unfold φ
  refine h.congr_deriv ?_
  simp only [id, φ']
  field_simp

theorem hasDerivAt_φ' {y : ℝ} (hy : 0 < y) : HasDerivAt φ' (φ'' y) y := by
  have h := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_log hy.ne')).div
    (hasDerivAt_pow 2 y) (pow_ne_zero 2 hy.ne')
  unfold φ'
  refine h.congr_deriv ?_
  simp only [φ'', Pi.sub_apply]
  field_simp
  ring

theorem log_eight : 3 / 2 < log 8 := by
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  linarith

theorem convex_φ : ConvexOn ℝ (Set.Ici 8) φ := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 8) (f' := φ') (f'' := φ'')
  · intro x hx
    exact (hasDerivAt_φ (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_φ (by linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_φ' (by linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx8 : 8 < x := Set.mem_Ioi.mp hx
    have hl : log 8 ≤ log x := Real.log_le_log (by norm_num) hx8.le
    have := log_eight
    unfold φ''
    apply div_nonneg
    · linarith
    · positivity

theorem tangent_φ {x y : ℝ} (hx : 8 ≤ x) (hy : 8 ≤ y) : φ y + φ' y * (x - y) ≤ φ x := by
  rcases lt_trichotomy x y with h | h | h
  · have hs := convex_φ.slope_le_of_hasDerivAt (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) h
      (hasDerivAt_φ (by linarith))
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
    nlinarith
  · subst h
    simp
  · have hs := convex_φ.le_slope_of_hasDerivAt (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx) h
      (hasDerivAt_φ (by linarith))
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    nlinarith

noncomputable def f (d : ℝ) : ℝ := φ (d + 8) / 16
noncomputable def f' (d : ℝ) : ℝ := φ' (d + 8) / 16

theorem tangent_f {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : f y + f' y * (x - y) ≤ f x := by
  have h := tangent_φ (x := x + 8) (y := y + 8) (by linarith) (by linarith)
  unfold f f'
  have e : x + 8 - (y + 8) = x - y := by ring
  rw [e] at h
  linarith

theorem f'_nonpos {y : ℝ} (hy : 0 ≤ y) : f' y ≤ 0 := by
  unfold f' φ'
  have hl : log 8 ≤ log (y + 8) := Real.log_le_log (by norm_num) (by linarith)
  have := log_eight
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith

theorem f_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f y ≤ f x := by
  have h := tangent_f hx (le_trans hx hxy)
  have h2 := f'_nonpos (le_trans hx hxy)
  nlinarith

theorem key3 {d : ℝ} (hd : 0 ≤ d) : 0 ≤ 1 - (1 + d) * f d + f' d * (d - d ^ 2) := by
  unfold f f' φ φ'
  set y := d + 8 with hy
  set L := log y with hL
  have hy8 : 8 ≤ y := by linarith
  have hLy : L ≤ y := by
    have := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
    linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have e : 1 - (1 + d) * (L / y / 16) + (1 - L) / y ^ 2 / 16 * (d - d ^ 2) =
      (16 * y ^ 2 + d - d ^ 2 - L * (10 * d + 8)) / (16 * y ^ 2) := by
    field_simp
    rw [hy]
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  have h1 : L * (10 * d + 8) ≤ 10 * L * y := by nlinarith
  nlinarith

theorem f_pos {d : ℝ} (hd : 0 ≤ d) : 0 < f d := by
  unfold f φ
  have : 0 < log (d + 8) := Real.log_pos (by linarith)
  positivity

theorem f_lower {d : ℝ} (hd : 8 ≤ d) : log d / (32 * d) ≤ f d := by
  unfold f φ
  have hl : log d ≤ log (d + 8) := Real.log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ log d := Real.log_nonneg (by linarith)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith


section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def dg (S : Finset V) (v : V) : ℕ := ∑ y ∈ S, if G.Adj v y then 1 else 0
def ee (X Y : Finset V) : ℕ := ∑ x ∈ X, dg G Y x

theorem dg_eq_card (S : Finset V) (v : V) : dg G S v = (S.filter (G.Adj v)).card := by
  unfold dg
  rw [Finset.card_filter]

theorem dg_union {Y Z : Finset V} (h : Disjoint Y Z) (x : V) :
    dg G (Y ∪ Z) x = dg G Y x + dg G Z x := Finset.sum_union h

theorem ee_union_left {X Y : Finset V} (Z : Finset V) (h : Disjoint X Y) :
    ee G (X ∪ Y) Z = ee G X Z + ee G Y Z := Finset.sum_union h

theorem ee_union_right (X : Finset V) {Y Z : Finset V} (h : Disjoint Y Z) :
    ee G X (Y ∪ Z) = ee G X Y + ee G X Z := by
  unfold ee
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => dg_union G h x

theorem ee_comm (X Y : Finset V) : ee G X Y = ee G Y X := by
  unfold ee dg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ G.Adj y x := fun h2 => h h2.symm
    simp [h, h']

theorem ee_single (v : V) (X : Finset V) : ee G {v} X = dg G X v := Finset.sum_singleton _ _

theorem dg_zero {X : Finset V} {v : V} (h : ∀ w ∈ X, ¬ G.Adj v w) : dg G X v = 0 :=
  Finset.sum_eq_zero fun w hw => if_neg (h w hw)

theorem dg_full {X : Finset V} {v : V} (h : ∀ w ∈ X, G.Adj v w) : dg G X v = X.card := by
  rw [dg_eq_card, Finset.filter_true_of_mem h]

theorem split (R N : Finset V) (v : V) (hdisj : Disjoint R (insert v N)) (hvN : v ∉ N)
    (hN : ∀ u ∈ N, G.Adj v u) (hR : ∀ w ∈ R, ¬ G.Adj v w)
    (hNN : ∀ a ∈ N, ∀ b ∈ N, ¬ G.Adj a b) :
    ee G R R + 2 * ee G N (R ∪ insert v N) = ee G (R ∪ insert v N) (R ∪ insert v N) := by
  have hvN' : Disjoint ({v} : Finset V) N := Finset.disjoint_singleton_left.mpr hvN
  have hT : insert v N = {v} ∪ N := Finset.insert_eq v N
  have e1 := ee_union_left G (R ∪ insert v N) hdisj
  have e2 := ee_union_right G R hdisj
  have e3 : ee G R (insert v N) = ee G (insert v N) R := ee_comm G _ _
  have e4 : ee G (insert v N) R = ee G {v} R + ee G N R := by
    rw [hT]; exact ee_union_left G R hvN'
  have e5 : ee G {v} R = 0 := by rw [ee_single]; exact dg_zero G hR
  have e6 : ee G (insert v N) (R ∪ insert v N) =
      ee G {v} (R ∪ insert v N) + ee G N (R ∪ insert v N) := by
    rw [hT]; exact ee_union_left G _ hvN'
  have e7 : ee G {v} (R ∪ insert v N) = N.card := by
    rw [ee_single, dg_union G hdisj, dg_zero G hR, hT, dg_union G hvN',
      dg_full G hN]
    have : dg G {v} v = 0 := dg_zero G (fun w hw => by
      rw [Finset.mem_singleton] at hw; subst hw; exact G.irrefl)
    omega
  have e8 : ee G N (R ∪ insert v N) = ee G N R + ee G N (insert v N) :=
    ee_union_right G N hdisj
  have e9 : ee G N (insert v N) = ee G N {v} + ee G N N := by
    rw [hT]; exact ee_union_right G N hvN'
  have e10 : ee G N {v} = N.card := by
    unfold ee
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [dg_full G (fun w hw => by rw [Finset.mem_singleton] at hw; subst hw; exact (hN u hu).symm)]
    simp
  have e11 : ee G N N = 0 := Finset.sum_eq_zero fun u hu => dg_zero G (hNN u hu)
  omega

theorem sum_ee_filter (S : Finset V) :
    ∑ v ∈ S, ee G (S.filter (G.Adj v)) S = ∑ u ∈ S, dg G S u * dg G S u := by
  unfold ee
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [dg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v u
  · simp [h, h.symm, dg_eq_card]
  · have h' : ¬ G.Adj u v := fun h2 => h h2.symm
    simp [h, h']

variable (htf : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False)
include htf

theorem shearer : ∀ S : Finset V, ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
    (S.card : ℝ) * f ((ee G S S : ℝ) / S.card) ≤ I.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  have hn0 : 0 < S.card := Finset.card_pos.mpr hne
  have hnr : (0 : ℝ) < S.card := by exact_mod_cast hn0
  have hdb0 : 0 ≤ (ee G S S : ℝ) / S.card := by positivity
  set db : ℝ := (ee G S S : ℝ) / S.card with hdb
  set F := f db with hF
  set F' := f' db with hF'
  have hF'0 : F' ≤ 0 := f'_nonpos hdb0
  have key : ∀ v ∈ S, ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
      1 + ((S \ insert v (S.filter (G.Adj v))).card : ℝ) * F +
        F' * ((ee G (S \ insert v (S.filter (G.Adj v)))
          (S \ insert v (S.filter (G.Adj v))) : ℝ) -
          (S \ insert v (S.filter (G.Adj v))).card * db) ≤ I.card := by
    intro v hv
    set R := S \ insert v (S.filter (G.Adj v)) with hR
    have hvR : v ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    have hRS : R ⊂ S := by
      rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
      exact ⟨v, hv, hvR⟩
    obtain ⟨J, hJR, hJind, hJ⟩ := ih R hRS
    have hvJ : v ∉ J := fun h => hvR (hJR h)
    have hnadj : ∀ w ∈ R, ¬ G.Adj v w := by
      intro w hw hadj
      have hw' := Finset.mem_sdiff.mp hw
      exact hw'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw'.1, hadj⟩))
    refine ⟨insert v J, Finset.insert_subset hv (hJR.trans Finset.sdiff_subset), ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact G.irrefl hab
        · exact hnadj b (hJR hb') hab
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hnadj a (hJR ha') hab.symm
        · exact hJind a ha' b hb' hab
    · rw [Finset.card_insert_of_notMem hvJ]
      push_cast
      have htan : (R.card : ℝ) * F + F' * ((ee G R R : ℝ) - R.card * db) ≤
          (R.card : ℝ) * f ((ee G R R : ℝ) / R.card) := by
        rcases Nat.eq_zero_or_pos R.card with h0 | hpos
        · have hRe : R = ∅ := Finset.card_eq_zero.mp h0
          rw [h0, hRe]
          simp [ee]
        · have hr : (0 : ℝ) < R.card := by exact_mod_cast hpos
          have hx : 0 ≤ (ee G R R : ℝ) / R.card := by positivity
          have t := tangent_f hx hdb0
          have e : (R.card : ℝ) * ((ee G R R : ℝ) / R.card - db) = (ee G R R : ℝ) - R.card * db := by
            field_simp
          nlinarith
      linarith
  choose! I hIS hIind hIQ using key
  -- the averaging argument
  have hcard : ∀ v ∈ S, ((S \ insert v (S.filter (G.Adj v))).card : ℝ) =
      S.card - 1 - dg G S v := by
    intro v hv
    have hsub : insert v (S.filter (G.Adj v)) ⊆ S :=
      Finset.insert_subset hv (Finset.filter_subset _ _)
    have hvN : v ∉ S.filter (G.Adj v) := fun h => G.irrefl (Finset.mem_filter.mp h).2
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hvN, ← dg_eq_card] at h1
    have : ((S \ insert v (S.filter (G.Adj v))).card : ℝ) + (dg G S v + 1) = S.card := by
      exact_mod_cast h1
    linarith
  have hsplit : ∀ v ∈ S, (ee G (S \ insert v (S.filter (G.Adj v)))
      (S \ insert v (S.filter (G.Adj v))) : ℝ) =
      ee G S S - 2 * ee G (S.filter (G.Adj v)) S := by
    intro v hv
    have hsub : insert v (S.filter (G.Adj v)) ⊆ S :=
      Finset.insert_subset hv (Finset.filter_subset _ _)
    have hU : (S \ insert v (S.filter (G.Adj v))) ∪ insert v (S.filter (G.Adj v)) = S :=
      Finset.sdiff_union_of_subset hsub
    have h := split G (S \ insert v (S.filter (G.Adj v))) (S.filter (G.Adj v)) v
      Finset.sdiff_disjoint (fun h => G.irrefl (Finset.mem_filter.mp h).2)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun w hw hadj => (Finset.mem_sdiff.mp hw).2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hadj⟩)))
      (fun a ha b hb hab => htf v a b (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2)
    rw [hU] at h
    have : ((ee G (S \ insert v (S.filter (G.Adj v))) (S \ insert v (S.filter (G.Adj v))) : ℕ) : ℝ)
        + 2 * (ee G (S.filter (G.Adj v)) S : ℝ) = ee G S S := by exact_mod_cast h
    linarith
  set Sq : ℝ := ∑ u ∈ S, (dg G S u : ℝ) * dg G S u with hSq
  have hsumdg : ∑ v ∈ S, (dg G S v : ℝ) = ee G S S := by
    unfold ee; push_cast; rfl
  have hsuma : ∑ v ∈ S, (ee G (S.filter (G.Adj v)) S : ℝ) = Sq := by
    rw [hSq]
    exact_mod_cast sum_ee_filter G S
  have hCS : (ee G S S : ℝ) ^ 2 ≤ S.card * Sq := by
    rw [← hsumdg, hSq]
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => (dg G S u : ℝ))
    simpa [sq] using this
  set n : ℝ := (S.card : ℝ) with hn
  have hD : (ee G S S : ℝ) = n * db := by rw [hdb]; field_simp
  have hSqlb : n * db ^ 2 ≤ Sq := by
    rw [hD] at hCS
    have : n * (n * db ^ 2) ≤ n * Sq := by nlinarith
    exact le_of_mul_le_mul_left this hnr
  have hQ : ∀ v ∈ S, 1 + ((S \ insert v (S.filter (G.Adj v))).card : ℝ) * F +
        F' * ((ee G (S \ insert v (S.filter (G.Adj v)))
          (S \ insert v (S.filter (G.Adj v))) : ℝ) -
          (S \ insert v (S.filter (G.Adj v))).card * db) =
      (1 + (n - 1) * F + F' * (ee G S S - (n - 1) * db)) + (F' * db - F) * dg G S v +
        (-2 * F') * ee G (S.filter (G.Adj v)) S := by
    intro v hv
    rw [hcard v hv, hsplit v hv]
    ring
  have hsum : ∑ v ∈ S, (n * F) ≤ ∑ v ∈ S, (1 + ((S \ insert v (S.filter (G.Adj v))).card : ℝ) * F +
        F' * ((ee G (S \ insert v (S.filter (G.Adj v)))
          (S \ insert v (S.filter (G.Adj v))) : ℝ) -
          (S \ insert v (S.filter (G.Adj v))).card * db)) := by
    have hRHS : ∑ v ∈ S, ((1 + (n - 1) * F + F' * (ee G S S - (n - 1) * db)) +
        (F' * db - F) * dg G S v + (-2 * F') * ee G (S.filter (G.Adj v)) S) =
        n * (1 + (n - 1) * F + F' * (ee G S S - (n - 1) * db)) + (F' * db - F) * ee G S S +
          (-2 * F') * Sq := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        ← Finset.mul_sum, hsumdg, hsuma, nsmul_eq_mul, ← hn]
    rw [Finset.sum_congr rfl hQ, hRHS, Finset.sum_const, nsmul_eq_mul, ← hn]
    have k3 := key3 hdb0
    have hk : 0 ≤ n * (1 - (1 + db) * F + F' * (db - db ^ 2)) := mul_nonneg hnr.le k3
    have hk2 : 0 ≤ F' * (2 * n * db ^ 2 - 2 * Sq) := mul_nonneg_of_nonpos_of_nonpos hF'0 (by linarith)
    rw [hD]
    nlinarith
  obtain ⟨v, hv, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨I v, hIS v hv, hIind v hv, le_trans hle (hIQ v hv)⟩

noncomputable def Mind (L : ℝ) : ℕ := ⌈exp (32 * L ^ 2)⌉₊ ^ 2 + 64
noncomputable def Mcol (L : ℝ) : ℕ := Mind L + ⌈L ^ 2⌉₊ + 1

theorem big_indep (L : ℝ) (hL : 1 ≤ L) (S : Finset V) (hS : Mind L ≤ S.card) :
    ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ L * sqrt S.card ≤ I.card := by
  have hm64 : (64 : ℝ) ≤ S.card := by
    have : 64 ≤ S.card := le_trans (by unfold Mind; omega) hS
    exact_mod_cast this
  set m : ℝ := (S.card : ℝ) with hm
  set s := sqrt m with hs
  have hs8 : 8 ≤ s := by
    rw [show (8 : ℝ) = sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hm64
  have hsE : exp (32 * L ^ 2) ≤ s := by
    have h1 : (⌈exp (32 * L ^ 2)⌉₊ : ℝ) ^ 2 ≤ m := by
      have : ⌈exp (32 * L ^ 2)⌉₊ ^ 2 ≤ S.card := le_trans (by unfold Mind; omega) hS
      rw [hm]
      exact_mod_cast this
    calc exp (32 * L ^ 2) ≤ (⌈exp (32 * L ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      _ = sqrt ((⌈exp (32 * L ^ 2)⌉₊ : ℝ) ^ 2) := (sqrt_sq (by positivity)).symm
      _ ≤ s := sqrt_le_sqrt h1
  have hlog : 32 * L ^ 2 ≤ log s := by
    rw [← log_exp (32 * L ^ 2)]
    exact log_le_log (exp_pos _) hsE
  have hss : s * s = m := mul_self_sqrt (by positivity)
  by_cases hbig : ∃ v ∈ S, L * s ≤ dg G S v
  · obtain ⟨v, hv, hd⟩ := hbig
    refine ⟨S.filter (G.Adj v), Finset.filter_subset _ _, ?_, ?_⟩
    · intro a ha b hb hab
      exact htf v a b (Finset.mem_filter.mp ha).2 hab (Finset.mem_filter.mp hb).2
    · rw [← dg_eq_card]
      exact hd
  · push Not at hbig
    obtain ⟨I, hIS, hind, hI⟩ := shearer G htf S
    refine ⟨I, hIS, hind, le_trans ?_ hI⟩
    have hmpos : 0 < m := by linarith
    have hdb0 : 0 ≤ (ee G S S : ℝ) / m := by positivity
    have hdbT : (ee G S S : ℝ) / m ≤ L * s := by
      rw [div_le_iff₀ hmpos]
      have : (ee G S S : ℝ) ≤ ∑ v ∈ S, L * s := by
        unfold ee
        push_cast
        exact Finset.sum_le_sum fun v hv => (hbig v hv).le
      rw [Finset.sum_const, nsmul_eq_mul, ← hm] at this
      linarith
    have hf := f_anti hdb0 hdbT
    have hT8 : 8 ≤ L * s := by nlinarith
    have hfl := f_lower hT8
    have hlogT : log s ≤ log (L * s) := log_le_log (by linarith) (by nlinarith)
    have key : L * s ≤ m * (log (L * s) / (32 * (L * s))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), ← hss]
      have h32 : 32 * L ^ 2 ≤ log (L * s) := le_trans hlog hlogT
      nlinarith [mul_nonneg (mul_self_nonneg s) (sub_nonneg.mpr h32)]
    calc L * s ≤ m * (log (L * s) / (32 * (L * s))) := key
      _ ≤ m * f (L * s) := mul_le_mul_of_nonneg_left hfl hmpos.le
      _ ≤ m * f ((ee G S S : ℝ) / m) := mul_le_mul_of_nonneg_left hf hmpos.le

omit htf in
theorem small_col (S : Finset V) : ∃ c : V → ℕ, (∀ v ∈ S, c v < S.card) ∧
    ∀ u ∈ S, ∀ w ∈ S, u ≠ w → c u ≠ c w := by
  refine ⟨fun v => if h : v ∈ S then (S.equivFin ⟨v, h⟩ : ℕ) else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    exact (S.equivFin ⟨v, hv⟩).isLt
  · intro u hu w hw huw heq
    simp only [dif_pos hu, dif_pos hw] at heq
    exact huw (congrArg Subtype.val (S.equivFin.injective (Fin.ext heq)))

theorem color (L : ℝ) (hL : 1 ≤ L) : ∀ S : Finset V, ∃ c : V → ℕ,
    (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w) ∧
    ∀ v ∈ S, (c v : ℝ) < Mcol L + 2 * sqrt S.card / L := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  have hL0 : 0 < L := by linarith
  by_cases hsmall : S.card < Mcol L
  · obtain ⟨c, hc1, hc2⟩ := small_col S
    refine ⟨c, fun u hu w hw h => hc2 u hu w hw (G.ne_of_adj h), fun v hv => ?_⟩
    have h1 : (c v : ℝ) < Mcol L := by
      have := (hc1 v hv).trans hsmall
      exact_mod_cast this
    have : 0 ≤ 2 * sqrt (S.card : ℝ) / L := by positivity
    linarith
  · push_neg at hsmall
    have hSM : Mind L ≤ S.card := le_trans (by unfold Mcol; omega) hsmall
    obtain ⟨I, hIS, hind, hI⟩ := big_indep G htf L hL S hSM
    set m : ℝ := (S.card : ℝ) with hm
    have hmL : L ^ 2 ≤ m := by
      have h1 : ⌈L ^ 2⌉₊ ≤ S.card := le_trans (by unfold Mcol; omega) hsmall
      have h2 : L ^ 2 ≤ (⌈L ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈L ^ 2⌉₊ : ℝ) ≤ m := by rw [hm]; exact_mod_cast h1
      linarith
    have hsqrt : L ≤ sqrt m := by
      rw [← sqrt_sq hL0.le]
      exact sqrt_le_sqrt hmL
    have hIpos : 0 < I.card := by
      have : (0 : ℝ) < I.card := by nlinarith
      exact_mod_cast this
    have hsub : S \ I ⊂ S := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hIpos
      rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
      exact ⟨x, hIS hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    obtain ⟨c', hc'1, hc'2⟩ := ih (S \ I) hsub
    refine ⟨fun v => if v ∈ I then 0 else c' v + 1, ?_, ?_⟩
    · intro u hu w hw h
      by_cases huI : u ∈ I <;> by_cases hwI : w ∈ I <;> simp only [huI, hwI, if_true, if_false]
      · exact absurd h (hind u huI w hwI)
      · omega
      · omega
      · have := hc'1 u (Finset.mem_sdiff.mpr ⟨hu, huI⟩) w (Finset.mem_sdiff.mpr ⟨hw, hwI⟩) h
        omega
    · intro v hv
      by_cases hvI : v ∈ I
      · simp only [hvI, if_true]
        push_cast
        have : 0 ≤ 2 * sqrt m / L := by positivity
        have : (0 : ℝ) < Mcol L := by
          have : 0 < Mcol L := by unfold Mcol; omega
          exact_mod_cast this
        linarith
      · simp only [hvI, if_false]
        push_cast
        have h1 := hc'2 v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
        have hc : ((S \ I).card : ℝ) = m - I.card := by
          have := Finset.card_sdiff_add_card_eq_card hIS
          have h2 : ((S \ I).card : ℝ) + I.card = S.card := by exact_mod_cast this
          linarith
        have hroot : sqrt ((S \ I).card : ℝ) ≤ sqrt m - L / 2 := by
          rw [hc, show sqrt m - L / 2 = sqrt ((sqrt m - L / 2) ^ 2) from
            (sqrt_sq (by linarith)).symm]
          apply sqrt_le_sqrt
          have hmm : sqrt m * sqrt m = m := mul_self_sqrt (by positivity)
          nlinarith
        have h3 : 2 * sqrt ((S \ I).card : ℝ) / L ≤ 2 * sqrt m / L - 1 := by
          have e : 2 * sqrt m / L - 1 = 2 * (sqrt m - L / 2) / L := by field_simp
          rw [e]
          exact div_le_div_of_nonneg_right (by linarith) hL0.le
        linarith

theorem chi_bound (L : ℝ) (hL : 1 ≤ L) (k : ℕ) (hk : G.chromaticNumber = k) :
    (k : ℝ) < Mcol L + 2 * sqrt (Fintype.card V) / L + 1 := by
  obtain ⟨c, hc1, hc2⟩ := color G htf L hL Finset.univ
  rw [Finset.card_univ] at hc2
  set B : ℝ := (Mcol L : ℝ) + 2 * sqrt (Fintype.card V : ℝ) / L with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ 2 * sqrt (Fintype.card V : ℝ) / L := div_nonneg (by positivity) (by linarith)
    positivity
  have hlt : ∀ v, c v < ⌈B⌉₊ := fun v =>
    Nat.cast_lt.mp (lt_of_lt_of_le (hc2 v (Finset.mem_univ v)) (Nat.le_ceil B))
  have hcol : G.Colorable ⌈B⌉₊ :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hlt v⟩)
      (fun {u w} h heq => hc1 u (Finset.mem_univ _) w (Finset.mem_univ _) h (congrArg Fin.val heq))⟩
  have h1 := hcol.chromaticNumber_le
  rw [hk] at h1
  have hkN : k ≤ ⌈B⌉₊ := by exact_mod_cast h1
  have h2 : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one hB0
  have h3 : (k : ℝ) ≤ ⌈B⌉₊ := by exact_mod_cast hkN
  linarith

end

theorem final : ∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B * (k * k) ≤ Erdos1013.h3 k := by
  intro B
  set L : ℝ := 4 * ((B : ℝ) + 1) with hLdef
  have hL : 1 ≤ L := by
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    linarith
  refine ⟨2 * Mcol L + 4, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨n, G0, hc, hχ⟩ := SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq k hk2
  have hfree0 : G0.CliqueFree 3 := by
    intro t ht
    have h := SimpleGraph.IsClique.card_le_cliqueNum (tc := ht.isClique)
    rw [ht.card_eq, hc] at h
    omega
  have hmem : n ∈ {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k} :=
    ⟨G0, hfree0, hχ⟩
  have hin := Nat.sInf_mem ⟨n, hmem⟩
  show B * (k * k) ≤ sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}
  obtain ⟨G, hGf, hGχ⟩ := hin
  classical
  have htf : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → False := fun a b c hab hbc hac =>
    hGf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  have hb := chi_bound G htf L hL k hGχ
  rw [Fintype.card_fin] at hb
  set N := sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}
    with hN
  by_contra hlt
  push Not at hlt
  have hkr : (2 * Mcol L + 4 : ℝ) ≤ k := by exact_mod_cast hk
  have hNr : (N : ℝ) ≤ (((B : ℝ) + 1) * k) ^ 2 := by
    have h1 : (N : ℝ) < B * (k * k) := by exact_mod_cast hlt
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith
  have hs : sqrt (N : ℝ) ≤ ((B : ℝ) + 1) * k := by
    rw [← sqrt_sq (by positivity : (0 : ℝ) ≤ ((B : ℝ) + 1) * k)]
    exact sqrt_le_sqrt hNr
  have h4 : 2 * sqrt (N : ℝ) / L ≤ k / 2 := by
    rw [div_le_iff₀ (by linarith), hLdef]
    nlinarith
  linarith

end OMA.P_E1013H2

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R1.H2 :=
  OMA.P_E1013H2.final
