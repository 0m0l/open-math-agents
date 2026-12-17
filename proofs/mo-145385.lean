import OMAStatements.S_mo_145385
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Group.Int.TypeTags

open OMA.S_mo_145385
open Matrix.SpecialLinearGroup
open scoped Matrix.Norms.Elementwise

namespace OMA.P_mo_145385

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

lemma det_eq (g : SL) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using det_coe g

lemma nearest (a c : ℝ) (hc : c ≠ 0) :
    |a - (round (a / c) : ℝ) * c| ≤ |c| / 2 := by
  have he : (a / c - (round (a / c) : ℝ)) * c = a - (round (a / c) : ℝ) * c := by
    rw [sub_mul, div_mul_cancel₀ _ hc]
  rw [← he, abs_mul]
  calc
    _ ≤ 1 / 2 * |c| := mul_le_mul_of_nonneg_right (abs_sub_round (a / c)) (abs_nonneg c)
    _ = _ := by ring

lemma trans_add (x y : ℝ) : transMat x * transMat y = transMat (x + y) := by
  apply ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_mul] <;> simp [transMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma trans_mem_int {G : Subgroup SL} {l : ℝ} (h : transMat l ∈ G) (n : ℤ) :
    transMat ((n : ℝ) * l) ∈ G := by
  let f : Multiplicative ℤ →* SL :=
    { toFun := fun k => transMat ((k.toAdd : ℝ) * l)
      map_one' := by
        change transMat ((0 : ℤ) * l) = 1
        apply ext
        intro i j
        fin_cases i <;> fin_cases j <;> norm_num [transMat, coe_one]
      map_mul' := fun x y => by
        change transMat (((x.toAdd + y.toAdd : ℤ) : ℝ) * l) = _
        push_cast
        rw [add_mul, ← trans_add] }
  have hn := G.zpow_mem h n
  have hpow := f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  have hcast : (Multiplicative.ofAdd (1 : ℤ) ^ n).toAdd = n := by
    simp [Int.toAdd_zpow]
  change transMat (((Multiplicative.ofAdd (1 : ℤ) ^ n).toAdd : ℝ) * l) =
    transMat (((1 : ℤ) : ℝ) * l) ^ n at hpow
  rw [hcast, Int.cast_one, one_mul] at hpow
  rw [hpow]
  exact hn

lemma trans_left (x : ℝ) (g : SL) :
    (transMat x * g).1 0 0 = g.1 0 0 + x * g.1 1 0 ∧
    (transMat x * g).1 0 1 = g.1 0 1 + x * g.1 1 1 ∧
    (transMat x * g).1 1 0 = g.1 1 0 ∧ (transMat x * g).1 1 1 = g.1 1 1 := by
  simp only [coe_mul] <;> simp [transMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma parabolic (l : ℝ) (g : SL) :
    (g * transMat l * g⁻¹).1 =
      !![1 - l * g.1 0 0 * g.1 1 0, l * g.1 0 0 ^ 2;
        -(l * g.1 1 0 ^ 2), 1 + l * g.1 0 0 * g.1 1 0] := by
  ext i j
  have hd := det_eq g
  fin_cases i <;> fin_cases j <;>
    simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two] <;>
    simp [ transMat, Matrix.mul_apply,
      Fin.sum_univ_two] <;> nlinarith only [hd]

lemma shimizu (G : Subgroup SL) (l : ℝ) (hG : IsDiscreteSL2 G) (hl : 0 < l)
    (ht : transMat l ∈ G) (g : SL) (hg : g ∈ G) (hc : g.1 1 0 ≠ 0) :
    1 ≤ |g.1 1 0| * l := by
  by_contra! hq
  obtain ⟨e, he, heG⟩ := hG
  let q := |g.1 1 0| * l
  have q0 : 0 < q := mul_pos (abs_pos.mpr hc) hl
  have small (n : ℕ) : ∃ u ∈ G, u.1 1 0 ≠ 0 ∧ |u.1 1 0| ≤ |g.1 1 0| * q ^ n := by
    induction n with
    | zero => exact ⟨g, hg, hc, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu, huc, hb⟩ := ih
      refine ⟨u * transMat l * u⁻¹, G.mul_mem (G.mul_mem hu ht) (G.inv_mem hu), ?_⟩
      rw [parabolic]
      change -(l * u.1 1 0 ^ 2) ≠ 0 ∧ |-(l * u.1 1 0 ^ 2)| ≤ _
      refine ⟨neg_ne_zero.mpr (mul_ne_zero hl.ne' (pow_ne_zero _ huc)), ?_⟩
      rw [abs_neg, abs_of_nonneg (by positivity), ← sq_abs, pow_succ q n, ← mul_assoc]
      have h1 : |u.1 1 0| ≤ |g.1 1 0| := hb.trans (by
        simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ q0.le hq.le) (abs_nonneg (g.1 1 0)))
      calc
        l * |u.1 1 0| ^ 2 = |u.1 1 0| * (|u.1 1 0| * l) := by ring
        _ ≤ |g.1 1 0| * q ^ n * q :=
          mul_le_mul hb (mul_le_mul_of_nonneg_right h1 hl.le) (by positivity) (by positivity)
  let r := min 1 (e / (l + 1))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hre : r * (l + 1) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := r / (l + 1) / |g.1 1 0|)
    (by positivity : 0 < r / (l + 1) / |g.1 1 0|) (show q < 1 from hq)
  obtain ⟨u, hu, huc, hb⟩ := small n
  have huc' : |u.1 1 0| * (l + 1) < r := (lt_div_iff₀ (by positivity)).mp
    (hb.trans_lt (by simpa [mul_comm] using (lt_div_iff₀ (abs_pos.mpr hc)).mp hn))
  let k := round (u.1 0 0 / (l * u.1 1 0))
  let v := transMat ((-(k : ℤ) : ℤ) * l) * u
  have hv : v ∈ G := G.mul_mem (trans_mem_int ht (-k)) hu
  have vc : v.1 1 0 = u.1 1 0 := (trans_left _ _).2.2.1
  have va : |v.1 0 0| ≤ l * |u.1 1 0| / 2 := by
    have hh := nearest (u.1 0 0) (l * u.1 1 0) (mul_ne_zero hl.ne' huc)
    rw [abs_mul, abs_of_pos hl] at hh
    dsimp only [v]
    rw [(trans_left _ _).1, Int.cast_neg]
    have heq : u.1 0 0 + -(k : ℝ) * l * u.1 1 0 = u.1 0 0 - (k : ℝ) * (l * u.1 1 0) := by ring
    rw [heq]
    exact hh
  have vc' : |v.1 1 0| < r := by
    rw [vc]
    nlinarith [mul_nonneg (abs_nonneg (u.1 1 0)) hl.le]
  have va' : |v.1 0 0| < r := by
    nlinarith [abs_nonneg (u.1 1 0)]
  have hm (a b : ℝ) (ha : |a| < r) (hb : |b| < r) : l * |a| * |b| < e := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left ha.le hl.le)
      (hb.le.trans hr1) (abs_nonneg b) (by positivity)
    nlinarith
  let w := v * transMat l * v⁻¹
  have hw := heG w (G.mul_mem (G.mul_mem hv ht) (G.inv_mem hv)) (by
    intro i j
    dsimp only [w]
    rw [parabolic]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, abs_mul, abs_pow, abs_of_pos hl, pow_two] at * <;>
      first
      | simpa [abs_mul, abs_of_pos hl, mul_assoc] using hm _ _ va' vc'
      | simpa [mul_assoc] using hm _ _ va' va'
      | simpa [mul_assoc] using hm _ _ vc' vc')
  have hz := congrArg (fun z : SL => z.1 1 0) hw
  dsimp only [w] at hz
  rw [parabolic] at hz
  exact (mul_ne_zero hl.ne' (pow_ne_zero 2 (vc ▸ huc))) (by simpa [coe_one] using hz)


lemma transZ (n : ℤ) : transMat (n : ℝ) ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp [transMat]⟩
  · exact ⟨n, rfl⟩
  · exact ⟨0, by simp [transMat]⟩
  · exact ⟨1, by simp [transMat]⟩

def turn : SL := ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two]⟩

lemma turnZ : turn ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp [turn]⟩
  · exact ⟨-1, by simp [turn]⟩
  · exact ⟨1, by simp [turn]⟩
  · exact ⟨0, by simp [turn]⟩

lemma cast_abs_lt (n : ℤ) (h : |(n : ℝ)| < 1) : n = 0 := by
  apply Int.abs_lt_one_iff.mp
  exact_mod_cast h

lemma discreteZ : IsDiscreteSL2 sl2Z := by
  refine ⟨1, zero_lt_one, fun g hg h => ext _ _ fun i j => ?_⟩
  obtain ⟨n, hn⟩ := hg i j
  obtain ⟨m, hm⟩ := sl2Z.one_mem i j
  have hh := h i j
  change |g.1 i j - (1 : SL).1 i j| < 1 at hh
  rw [hn, hm, ← Int.cast_sub] at hh
  change g.1 i j = (1 : SL).1 i j
  rw [hn, hm, sub_eq_zero.mp (cast_abs_lt _ hh)]

lemma turn_left (g : SL) : (turn * g).1 1 0 = g.1 0 0 := by
  simp only [coe_mul]
  simp [turn, Matrix.mul_apply, Fin.sum_univ_two]

lemma turn_right (g : SL) : (g * turn).1 1 0 = g.1 1 1 := by
  simp only [coe_mul]
  simp [turn, Matrix.mul_apply, Fin.sum_univ_two]

lemma maximalZ : IsMaximalDiscreteSL2 sl2Z := by
  refine ⟨discreteZ, fun G hd hZ => le_antisymm ?_ hZ⟩
  have hs : ∀ g ∈ G, |g.1 1 0| < 1 → g.1 1 0 = 0 := fun g hg h =>
    by_contra fun hn => h.not_ge (by
      have hT : transMat 1 ∈ G := hZ (by simpa using transZ 1)
      simpa using shimizu G 1 hd zero_lt_one hT g hg hn)
  have ht := hZ turnZ
  have tri (g : SL) (hg : g ∈ G) (hc : g.1 1 0 = 0) : g ∈ sl2Z := by
    have had := det_eq g
    rw [hc, mul_zero, sub_zero] at had
    have ha : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hd' : g.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one had
    have ha1 : 1 ≤ |g.1 0 0| := le_of_not_gt fun h =>
      ha (turn_left g ▸ hs _ (G.mul_mem ht hg) (by rwa [turn_left]))
    have hd1 : 1 ≤ |g.1 1 1| := le_of_not_gt fun h =>
      hd' (turn_right g ▸ hs _ (G.mul_mem hg ht) (by rwa [turn_right]))
    have hab : |g.1 0 0| * |g.1 1 1| = 1 := by rw [← abs_mul, had, abs_one]
    have hda : g.1 1 1 = 1 ∨ g.1 1 1 = -1 := by
      have hh : |g.1 1 1| = 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hd1)]
      rcases abs_cases (g.1 1 1) with h | h <;> [left; right] <;> linarith [h.1]
    let k := round (g.1 0 1 / g.1 1 1)
    let u := transMat ((-k : ℤ) : ℝ) * g
    have hu := G.mul_mem (hZ (transZ (-k))) hg
    have ub : u.1 0 1 = g.1 0 1 - (k : ℝ) * g.1 1 1 := by
      dsimp only [u]
      rw [(trans_left _ _).2.1, Int.cast_neg, neg_mul, sub_eq_add_neg]
    have hb := nearest (g.1 0 1) (g.1 1 1) hd'
    change |g.1 0 1 - (k : ℝ) * g.1 1 1| ≤ _ at hb
    have hh : (turn * u * turn).1 1 0 = u.1 0 1 := by
      rw [turn_right]
      simp only [coe_mul]
      simp [turn, Matrix.mul_apply, Fin.sum_univ_two]
    have bz : u.1 0 1 = 0 := by
      rw [← hh]
      apply hs _ (G.mul_mem (G.mul_mem ht hu) ht)
      rw [hh, ub]
      have h : |g.1 1 1| = 1 := by rcases hda with h | h <;> simp [h]
      rw [h] at hb
      exact hb.trans_lt (by norm_num)
    rw [ub, sub_eq_zero] at bz
    intro i j
    fin_cases i <;> fin_cases j
    · rcases hda with h | h
      · exact ⟨1, by norm_num [h] at had ⊢; exact had⟩
      · exact ⟨-1, by rw [h] at had; push_cast; linarith⟩
    · rcases hda with h | h
      · exact ⟨k, by simpa [h] using bz⟩
      · exact ⟨-k, by simpa [h] using bz⟩
    · exact ⟨0, by simpa using hc⟩
    · rcases hda with h | h
      · exact ⟨1, by simpa using h⟩
      · exact ⟨-1, by simpa using h⟩
  have reduce (n : ℕ) (g : SL) (hg : g ∈ G) (hn : |g.1 1 0| < (n : ℝ) + 1) :
      g ∈ sl2Z := by
    induction n generalizing g with
    | zero => exact tri g hg (hs g hg (by simpa using hn))
    | succ n ih =>
      by_cases hc : g.1 1 0 = 0
      · exact tri g hg hc
      let k := round (g.1 0 0 / g.1 1 0)
      let p := turn * transMat ((-k : ℤ) : ℝ)
      have hp : p ∈ sl2Z := sl2Z.mul_mem turnZ (transZ (-k))
      have hh : |(p * g).1 1 0| ≤ |g.1 1 0| / 2 := by
        dsimp only [p]
        rw [mul_assoc, turn_left, (trans_left _ _).1, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
        exact nearest _ _ hc
      have hz := ih (p * g) (G.mul_mem (hZ hp) hg) (by push_cast at hn; linarith)
      simpa using sl2Z.mul_mem (sl2Z.inv_mem hp) hz
  intro g hg
  obtain ⟨n, hn⟩ := exists_nat_gt |g.1 1 0|
  exact reduce n g hg (by linarith)

lemma conj_mem (P g : SL) (G : Subgroup SL) :
    g ∈ conjSubgroup P G ↔ P⁻¹ * g * P ∈ G := Iff.rfl

lemma conjugate_mem (P g : SL) (G : Subgroup SL) (h : g ∈ G) :
    P * g * P⁻¹ ∈ conjSubgroup P G := by
  rw [conj_mem]
  convert h using 1
  group

lemma conj_discrete (P : SL) (G : Subgroup SL) (hd : IsDiscreteSL2 G) :
    IsDiscreteSL2 (conjSubgroup P G) := by
  obtain ⟨e, he, hG⟩ := hd
  let f : M → M := fun A => P⁻¹.1 * A * P.1
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have h1 : f 1 = 1 := by
    change (P⁻¹ * 1 * P).1 = (1 : SL).1
    simp
  obtain ⟨d, dh, hdf⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (1 : M))) e he
  refine ⟨d, dh, fun g hg hh => ?_⟩
  have hdist : dist g.1 (1 : M) < d := by
    rw [dist_eq_norm, Matrix.norm_lt_iff dh]
    simpa [Real.norm_eq_abs] using hh
  have hd' := hdf hdist
  rw [h1, dist_eq_norm, Matrix.norm_lt_iff he] at hd'
  have heq := hG (P⁻¹ * g * P) (conj_mem P g G |>.mp hg)
    (by simpa [f, coe_mul, Real.norm_eq_abs] using hd')
  calc
    g = P * (P⁻¹ * g * P) * P⁻¹ := by group
    _ = 1 := by rw [heq]; group

lemma conj_inv (P : SL) (G : Subgroup SL) :
    conjSubgroup P⁻¹ (conjSubgroup P G) = G := by
  ext g
  rw [conj_mem, conj_mem]
  have h : P⁻¹ * (P⁻¹⁻¹ * g * P⁻¹) * P = g := by group
  rw [h]

lemma conj_mono (P : SL) {G H : Subgroup SL} (h : G ≤ H) :
    conjSubgroup P G ≤ conjSubgroup P H := fun _ hg => h hg

lemma maximal_conj (P : SL) :
    IsMaximalDiscreteSL2 (conjSubgroup P sl2Z) := by
  refine ⟨conj_discrete P _ discreteZ, fun G hd h => ?_⟩
  have hh := conj_mono P⁻¹ h
  rw [conj_inv] at hh
  have he := congrArg (conjSubgroup P) (maximalZ.2 _ (conj_discrete P⁻¹ G hd) hh)
  have heInv := conj_inv P⁻¹ G
  rw [inv_inv] at heInv
  exact heInv.symm.trans he

lemma scale_trans (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    affineElem a b ha * transMat x * (affineElem a b ha)⁻¹ = transMat (a ^ 2 * x) := by
  apply ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two] <;>
    simp [ affineElem, transMat, Matrix.mul_apply,
      Fin.sum_univ_two, mul_inv_cancel₀ ha.ne', inv_mul_cancel₀ ha.ne'] <;> ring

lemma trans_in (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    transMat (a ^ 2 * x) ∈ conjSubgroup (affineElem a b ha) sl2Z ↔ transMat x ∈ sl2Z := by
  rw [← scale_trans a b ha x, conj_mem]
  have h : (affineElem a b ha)⁻¹ * (affineElem a b ha * transMat x *
      (affineElem a b ha)⁻¹) * affineElem a b ha = transMat x := by group
  rw [h]

lemma width_le (a b : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 < x)
    (h : transMat x ∈ conjSubgroup (affineElem a b ha) sl2Z) : a ^ 2 ≤ x := by
  have he : a ^ 2 * (x / a ^ 2) = x := mul_div_cancel₀ _ (by positivity)
  rw [← he, trans_in] at h
  obtain ⟨n, hn⟩ := h 0 1
  change x / a ^ 2 = (n : ℝ) at hn
  have hp : 0 < (n : ℝ) := hn ▸ div_pos hx (by positivity)
  have hp' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hp)
  rw [← hn, le_div_iff₀ (by positivity), one_mul] at hp'
  exact hp'

lemma shift_eq (b : ℝ) : affineElem 1 b zero_lt_one = transMat b := by
  apply ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [affineElem, transMat]

lemma shift_distinct (b c : ℝ) (hb : 0 ≤ b) (hb' : b < 1) (hc : 0 ≤ c) (hc' : c < 1)
    (h : conjSubgroup (affineElem 1 b zero_lt_one) sl2Z =
      conjSubgroup (affineElem 1 c zero_lt_one) sl2Z) : b = c := by
  rw [shift_eq, shift_eq] at h
  have hm := conjugate_mem (transMat b) turn sl2Z turnZ
  rw [h, conj_mem] at hm
  obtain ⟨n, hn⟩ := hm 0 0
  have he : b - c = (n : ℝ) := by
    simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two] at hn
    simpa [transMat, turn, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using hn
  have hz := cast_abs_lt n (by rw [← he, abs_lt]; constructor <;> linarith)
  simpa [hz, sub_eq_zero] using he

abbrev term (n : ℕ) : ℚ := 1 - 1 / (n : ℚ)

lemma term_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : term a ≤ term b := by
  exact sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)) _

lemma sum_bound (m : List ℕ) (hm : ∀ k ∈ m, 2 ≤ k) :
    (m.length : ℚ) / 2 ≤ (m.map term).sum := by
  induction m with
  | nil => norm_num
  | cons a m ih =>
    have ha := term_mono (a := 2) (by decide) (hm a (by simp))
    have hh := ih (fun k hk => hm k (by simp [hk]))
    norm_num [List.length_cons, List.map_cons, List.sum_cons] at *
    linarith

lemma small_defect (g s : ℕ) (m : List ℕ) (hv : IsValidNonCocompactSig g s m)
    (hl : orbifoldDefect g s m < 1 / 4) : orbifoldDefect g s m = 1 / 6 := by
  obtain ⟨hs, hm, hp⟩ := hv
  have hh := sum_bound m hm
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hgn : (0 : ℚ) ≤ g := by positivity
  have he : orbifoldDefect g s m = 2 * (g : ℚ) - 2 + s + (m.map term).sum := by
    unfold orbifoldDefect
    have hm' : m.flatMap (fun a : ℕ => (pure (a : ℚ) : List ℚ)) = m.map (fun a : ℕ => (a : ℚ)) :=
      List.flatMap_pure_eq_map _ _
    rw [List.bind_eq_flatMap, hm', List.map_map]
    rfl
  rw [he] at hl hp ⊢
  have hg : g = 0 := by
    by_contra hn
    have h1 : (1 : ℚ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    linarith [show (0 : ℚ) ≤ (m.length : ℚ) / 2 by positivity]
  have hs1 : s = 1 := by
    by_contra hn
    have h2 : (2 : ℚ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
    by_cases hz : m = []
    · subst m
      rw [hg] at hl hp
      norm_num at hl hp
      have hh' : (3 : ℚ) ≤ s := by
        have h3 : s ≠ 2 := fun h => by simp [h] at hp
        exact_mod_cast (show 3 ≤ s by omega)
      linarith
    · have h1 : (1 : ℚ) ≤ m.length := by exact_mod_cast (List.length_pos_iff.mpr hz)
      linarith
  have hm2 : m.length ≤ 2 := by
    by_contra hn
    have h3 : (3 : ℚ) ≤ m.length := by exact_mod_cast (show 3 ≤ m.length by omega)
    rw [hg, hs1] at hl
    push_cast at hl
    linarith
  subst g
  subst s
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, m⟩⟩⟩ := m
  · norm_num at hp
  · norm_num [term] at hp
    have : 0 ≤ (a : ℚ)⁻¹ := by positivity
    linarith
  · have ha := hm a (by simp)
    have hb := hm b (by simp)
    norm_num only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_zero, Nat.cast_one] at hl hp
    have check (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
        (hxy : term x + term y < 1 + 1 / 4) (hp' : 1 < term x + term y) :
        term x + term y = 1 + 1 / 6 := by
      have htwo : x = 2 ∨ y = 2 := by
        by_contra! hh
        have h1 := term_mono (a := 3) (by decide) (show 3 ≤ x by omega)
        have h2 := term_mono (a := 3) (by decide) (show 3 ≤ y by omega)
        norm_num [term] at h1 h2 hxy
        linarith
      have aux (z : ℕ) (hz : 2 ≤ z) (hlt : term 2 + term z < 1 + 1 / 4)
          (hgt : 1 < term 2 + term z) : z = 3 := by
        by_contra hn
        by_cases hz2 : z = 2
        · norm_num [hz2, term] at hgt
        have hm := term_mono (a := 4) (by decide) (show 4 ≤ z by omega)
        norm_num [term] at hm hlt
        linarith
      rcases htwo with rfl | rfl
      · rw [aux y hy hxy hp']
        norm_num [term]
      · rw [aux x hx (by linarith) (by linarith)]
        norm_num [term]
    have he := check a b ha hb (by linarith) (by linarith)
    norm_num only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_zero, Nat.cast_one]
    linarith
  · simp at hm2

lemma min_defect (g s : ℕ) (m : List ℕ) (h : IsValidNonCocompactSig g s m) :
    (1 : ℚ) / 6 ≤ orbifoldDefect g s m := by
  by_cases hlt : orbifoldDefect g s m < 1 / 4
  · rw [small_defect g s m h hlt]
  · linarith

lemma valid23 : IsValidNonCocompactSig 0 1 [2, 3] ∧ orbifoldDefect 0 1 [2, 3] = 1 / 6 := by
  norm_num [IsValidNonCocompactSig, orbifoldDefect]

lemma hecke (q : ℕ) (hq : 3 ≤ q) :
    IsValidNonCocompactSig 0 1 [2, q] ∧
      ((∃ (d g s : ℕ) (m : List ℕ), 2 ≤ d ∧ IsValidNonCocompactSig g s m ∧
          (d : ℚ) * orbifoldDefect g s m = orbifoldDefect 0 1 [2, q]) ↔ q = 6) := by
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have hpos : (0 : ℚ) < q := by linarith
  have he : orbifoldDefect 0 1 [2, q] = 1 / 2 - 1 / (q : ℚ) := by
    norm_num [orbifoldDefect]; ring
  refine ⟨⟨by decide, ?_, ?_⟩, ?_⟩
  · intro k hk
    simp at hk
    omega
  · rw [he, sub_pos]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) hq').trans_lt (by norm_num)
  constructor
  · rintro ⟨d, g, s, m, hd, hv, hh⟩
    have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
    have hmin := min_defect g s m hv
    have hf := hv.2.2
    rw [he] at hh
    have hrec : 0 < (1 : ℚ) / q := by positivity
    have hlt : orbifoldDefect g s m < 1 / 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') hf.le]
    rw [small_defect g s m hv hlt] at hh
    have h2 : d = 2 := by
      by_contra hn
      have h3 : (3 : ℚ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      linarith
    norm_num [h2] at hh
    field_simp at hh
    exact_mod_cast (show (q : ℚ) = 6 by linarith)
  · rintro rfl
    exact ⟨2, 0, 1, [2, 3], by decide, valid23.1, by norm_num [orbifoldDefect]⟩

end OMA.P_mo_145385

open OMA.P_mo_145385

theorem OMA.solution : type_of% @OMA.S_mo_145385.main := by
  refine ⟨shimizu, ⟨⟨1, zero_lt_one, by simpa using transZ 1⟩, maximalZ⟩,
    ⟨?_, ?_⟩, ⟨?_, shift_distinct⟩, ⟨min_defect, valid23, hecke⟩⟩
  · intro a ha
    exact ⟨⟨a ^ 2, by positivity, by simpa using (trans_in a 0 ha 1).mpr (by simpa using transZ 1)⟩, maximal_conj _⟩
  · intro a b ha hb h
    have ht (x : ℝ) (hx : 0 < x) : transMat (x ^ 2) ∈ conjSubgroup (affineElem x 0 hx) sl2Z :=
      by simpa using (trans_in x 0 hx 1).mpr (by simpa using transZ 1)
    have h1 := width_le a 0 ha (b ^ 2) (by positivity) (by rw [h]; exact ht b hb)
    have h2 := width_le b 0 hb (a ^ 2) (by positivity) (by rw [← h]; exact ht a ha)
    nlinarith
  · intro b
    exact ⟨by simpa using (trans_in 1 b zero_lt_one 1).mpr (by simpa using transZ 1), maximal_conj _⟩
