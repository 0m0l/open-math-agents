import OMAStatements.S_mo_508792

/-!
Use the binary cube in the simplex whose two coordinates for each bit are
either `(1/d, 0)` or `(0, 1/d)`. At a level with `2^n = d/4`, a sufficiently
large fiber contains many points of this cube. A second partition with the
same number of labels still leaves two points in one class whose Hamming
distance is large, giving a lower bound for the local functional.

Dyadic coordinate rounding gives a global cost upper bound. The weighted
diameters from this bound force the fiber above to be too small to satisfy
the proposed local inequality.
-/

open scoped BigOperators ENNReal
open OMA.S_mo_508792

namespace OMA.Mo508792

/-- Vectors of nonnegative integers of total mass at most `K` can be coded by `K`
letters, including one letter for unused mass. -/
private noncomputable def countCode (m K : ℕ) :
    {v : Fin m → ℕ // (∑ i, v i) ≤ K} ↪ Fin ((m + 1) ^ K) := by
  classical
  let extend (v : {v : Fin m → ℕ // (∑ i, v i) ≤ K}) :
      {w : Option (Fin m) → ℕ // (∑ i, w i) = K} :=
    ⟨fun i => i.elim (K - ∑ j, v.val j) v.val, by
      simpa [Fintype.sum_option] using Nat.sub_add_cancel v.property⟩
  have hext : Function.Injective extend := by
    intro v w h
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val h) (some i)
  let e := Sym.equivNatSumOfFintype (Option (Fin m)) K
  let f (w : Fin K → Option (Fin m)) : Sym (Option (Fin m)) K := Sym.ofVector (List.Vector.ofFn w)
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨l, rfl⟩ := Quotient.exists_rep s
    let v : List.Vector (Option (Fin m)) K := ⟨l, hs⟩
    exact ⟨v.get, by simp only [f, List.Vector.ofFn_get]; rfl⟩
  have hcard : Fintype.card (Sym (Option (Fin m)) K) ≤ (m + 1) ^ K := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_surjective f hf
  exact ⟨fun v => Fin.castLE hcard (Fintype.equivFin _ (e.symm (extend v))),
    (Fin.castLEEmb hcard).injective.comp ((Fintype.equivFin _).injective.comp
      (e.symm.injective.comp hext))⟩

private noncomputable def weight (n : ℕ) : ℝ := Real.sqrt 2 ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem weight_add (i j : ℕ) : weight (i + j) = weight i * weight j :=
  pow_add _ _ _

private theorem weight_sq (n : ℕ) : weight n ^ 2 = (2 : ℝ) ^ n := by
  rw [weight, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem weight_even (j : ℕ) : weight (2 * j) = (2 : ℝ) ^ j := by
  rw [weight, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem weight_mono : Monotone weight := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num : 1 ≤ Real.sqrt 2) hij

private theorem term_le_cost {X : Type*} [MetricSpace X] (p : Labels X) (n : ℕ) (x : X) :
    ENNReal.ofReal (weight n) * Metric.ediam (cell p n x) ≤ cost p :=
  (ENNReal.le_tsum n).trans (le_iSup (fun y : X => ∑' k : ℕ,
    ENNReal.ofReal (weight k) * Metric.ediam (cell p k y)) x)

private theorem simplex_dist_sq {m : ℕ} (x y : Simplex m) :
    dist x y ^ 2 = ∑ i, (x.val i - y.val i) ^ 2 := by
  rw [Subtype.dist_eq, PiLp.dist_sq_eq_of_L2]
  simp [Real.dist_eq, sq_abs]

private theorem coord_le_one {m : ℕ} (x : Simplex m) (i : Fin m) : x.val i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => x.property.1 j) (Finset.mem_univ i)).trans_eq x.property.2

private theorem sum_abs_le_two {m : ℕ} (x y : Simplex m) :
    (∑ i, |x.val i - y.val i|) ≤ 2 := by
  calc
    _ ≤ ∑ i, (x.val i + y.val i) := by
      refine Finset.sum_le_sum fun i _ => abs_le.mpr ⟨?_, ?_⟩ <;>
        linarith [x.property.1 i, y.property.1 i]
    _ = 2 := by rw [Finset.sum_add_distrib, x.property.2, y.property.2]; norm_num

private theorem simplex_dist_le_two {m : ℕ} (x y : Simplex m) : dist x y ≤ 2 := by
  have h (i : Fin m) : |x.val i - y.val i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [x.property.1 i, coord_le_one y i],
      by linarith [y.property.1 i, coord_le_one x i]⟩
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [simplex_dist_sq]
  calc
    _ ≤ ∑ i, |x.val i - y.val i| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      nlinarith [abs_nonneg (x.val i - y.val i), h i]
    _ ≤ 4 := (sum_abs_le_two x y).trans (by norm_num)
    _ = (2 : ℝ) ^ 2 := by norm_num

private noncomputable def rounded {m : ℕ} (K : ℕ) (x : Simplex m) :
    {v : Fin m → ℕ // (∑ i, v i) ≤ K} :=
  ⟨fun i => ⌊(K : ℝ) * x.val i⌋₊, by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ i, (K : ℝ) * x.val i := Finset.sum_le_sum fun i _ =>
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (x.property.1 i))
      _ = K := by rw [← Finset.mul_sum, x.property.2, mul_one]⟩

private theorem rounded_double {m K : ℕ} {x y : Simplex m}
    (h : rounded (2 * K) x = rounded (2 * K) y) :
    rounded K x = rounded K y := by
  apply Subtype.ext
  funext i
  have hi := congrFun (congrArg Subtype.val h) i
  change ⌊((2 * K : ℕ) : ℝ) * x.val i⌋₊ = ⌊((2 * K : ℕ) : ℝ) * y.val i⌋₊ at hi
  have eq (z : Simplex m) : ((2 * K : ℕ) : ℝ) * z.val i / 2 = K * z.val i := by
    push_cast
    ring
  change ⌊(K : ℝ) * x.val i⌋₊ = ⌊(K : ℝ) * y.val i⌋₊
  rw [← eq x, ← eq y, Nat.floor_div_ofNat, Nat.floor_div_ofNat, hi]

private theorem rounded_dist_coord {m K : ℕ} (hK : 0 < K) {x y : Simplex m}
    (h : rounded K x = rounded K y) (i : Fin m) :
    |x.val i - y.val i| ≤ 1 / (K : ℝ) := by
  have hi := congrFun (congrArg Subtype.val h) i
  change ⌊(K : ℝ) * x.val i⌋₊ = ⌊(K : ℝ) * y.val i⌋₊ at hi
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (x.property.1 i))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (y.property.1 i))
  have hx' := Nat.lt_floor_add_one ((K : ℝ) * x.val i)
  have hy' := Nat.lt_floor_add_one ((K : ℝ) * y.val i)
  rw [hi] at hx hx'
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  apply abs_le.mpr
  constructor
  · have hh : -(1 : ℝ) / K ≤ x.val i - y.val i :=
      (div_le_iff₀ hK').2 (by linarith)
    simpa only [neg_div] using hh
  · exact (le_div_iff₀ hK').2 (by linarith)

private theorem rounded_dist_sq {m K : ℕ} (hK : 0 < K) {x y : Simplex m}
    (h : rounded K x = rounded K y) :
    dist x y ^ 2 ≤ 2 / (K : ℝ) ∧ dist x y ^ 2 ≤ (m : ℝ) / (K : ℝ) ^ 2 := by
  have hcoord := rounded_dist_coord hK h
  have hk : (0 : ℝ) ≤ 1 / K := by positivity
  rw [simplex_dist_sq]
  constructor
  · calc
      _ ≤ ∑ i, (1 / (K : ℝ)) * |x.val i - y.val i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs, pow_two]
        exact mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
      _ ≤ (1 / (K : ℝ)) * 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_abs_le_two x y) hk
      _ = 2 / (K : ℝ) := by ring
  · calc
      _ ≤ ∑ _ : Fin m, (1 / (K : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hk).2 (hcoord i)
      _ = (m : ℝ) / (K : ℝ) ^ 2 := by simp [div_eq_mul_inv]

private abbrev Bits (d : ℕ) := Fin d → Bool

private def bitDifferences {d : ℕ} (p q : Bits d) (i : Fin d) : ℕ :=
  if p i = q i then 0 else 1

private theorem crowded_bits {d K : ℕ} (A : Finset (Bits d)) (hA : (d + 1) ^ K < A.card) :
    ∃ p ∈ A, ∃ q ∈ A, K < ∑ i, bitDifferences p q i := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hA)
  by_contra! h
  let f (q : A) : {v : Fin d → ℕ // (∑ i, v i) ≤ K} :=
    ⟨bitDifferences p q.val, h p hp q.val q.property⟩
  have hf : Function.Injective f := by
    intro q r heq
    apply Subtype.ext
    funext i
    have hi : bitDifferences p q.val i = bitDifferences p r.val i :=
      congrFun (congrArg Subtype.val heq) i
    cases hp' : p i <;> cases hq : q.val i <;> cases hr : r.val i <;>
      simp_all [bitDifferences]
  have hb := Fintype.card_le_of_injective ((countCode d K) ∘ f)
    ((countCode d K).injective.comp hf)
  exact (not_le_of_gt hA) (by simpa using hb)

private noncomputable def bitCoords {d : ℕ} (p : Bits d) : Fin (d + d) → ℝ :=
  Fin.addCases (fun i => if p i then (d : ℝ)⁻¹ else 0)
    (fun i => if p i then 0 else (d : ℝ)⁻¹)

private noncomputable def bitPoint {d : ℕ} (hd : 0 < d) (p : Bits d) : Simplex (d + d) := by
  refine ⟨WithLp.toLp 2 (bitCoords p), ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := d) (n := d) (motive := fun i => 0 ≤ bitCoords p i) ?_ ?_ i <;>
      intro j <;> simp only [bitCoords, Fin.addCases_left, Fin.addCases_right] <;> split <;> positivity
  · change (∑ i, bitCoords p i) = 1
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    have heq (i : Fin d) : bitCoords p (Fin.castAdd d i) + bitCoords p (Fin.natAdd d i) =
        (d : ℝ)⁻¹ := by
      simp only [bitCoords, Fin.addCases_left, Fin.addCases_right]
      cases p i <;> simp
    simp only [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')

private theorem bit_dist_sq {d : ℕ} (hd : 0 < d) (p q : Bits d) :
    (↑(∑ i, bitDifferences p q i) : ℝ) / (d : ℝ) ^ 2 ≤
      dist (bitPoint hd p) (bitPoint hd q) ^ 2 := by
  rw [simplex_dist_sq, Fin.sum_univ_add]
  have h (i : Fin d) : (bitCoords p (Fin.castAdd d i) - bitCoords q (Fin.castAdd d i)) ^ 2 =
      (bitDifferences p q i : ℝ) / (d : ℝ) ^ 2 := by
    cases hp : p i <;> cases hq : q i <;>
      simp [bitCoords, hp, hq, bitDifferences, div_eq_mul_inv, inv_pow]
  have hfirst :
      (∑ i, ((bitPoint hd p).val (Fin.castAdd d i) -
        (bitPoint hd q).val (Fin.castAdd d i)) ^ 2) =
        (↑(∑ i, bitDifferences p q i) : ℝ) / (d : ℝ) ^ 2 := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => h i
  rw [hfirst]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Two applications of pigeonholing leave enough binary points in a single fiber
to force a lower bound for its chaining cost. -/
private theorem exists_local_lower {d n K : ℕ} (hd : 0 < d)
    (hcap : maxCells n * (maxCells n * (d + 1) ^ K) < 2 ^ d)
    (p : Labels (Simplex (d + d))) :
    ∃ x : Simplex (d + d),
      ENNReal.ofReal (weight n * (Real.sqrt (K : ℝ) / d)) ≤ gammaTwo (cell p n x) := by
  classical
  let f (v : Bits d) : Fin (maxCells n) := p n (bitPoint hd v)
  have hf : Fintype.card (Fin (maxCells n)) * (maxCells n * (d + 1) ^ K) <
      Fintype.card (Bits d) := by
    simpa [Bits, Fintype.card_fun] using hcap
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hf
  let A : Finset (Bits d) := Finset.univ.filter fun v => f v = a
  have ha' : maxCells n * (d + 1) ^ K < A.card := ha
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt ha')
  have hlabel {v : Bits d} (hv : v ∈ A) : f v = a := (Finset.mem_filter.mp hv).2
  refine ⟨bitPoint hd u, le_iInf fun q => ?_⟩
  let lift (v : A) : cell p n (bitPoint hd u) :=
    ⟨bitPoint hd v.val, (hlabel v.property).trans (hlabel hu).symm⟩
  let g (v : A) : Fin (maxCells n) := q.val n (lift v)
  have hg : Fintype.card (Fin (maxCells n)) * (d + 1) ^ K < Fintype.card A := by
    simpa using ha'
  obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hg
  let B : Finset A := Finset.univ.filter fun v => g v = b
  have hb' : (d + 1) ^ K < (B.map ⟨Subtype.val, Subtype.val_injective⟩).card := by
    simpa only [Finset.card_map] using hb
  obtain ⟨v, hv, w, hw, hvw⟩ := crowded_bits _ hb'
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
  have hdist : Real.sqrt (K : ℝ) / d ≤ dist (lift v') (lift w') := by
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    apply le_trans _ (bit_dist_sq hd v'.val w'.val)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hvw.le) (by positivity)
  have hcell : lift v' ∈ cell q.val n (lift w') :=
    (Finset.mem_filter.mp hv').2.trans (Finset.mem_filter.mp hw').2.symm
  have hdiam : ENNReal.ofReal (Real.sqrt (K : ℝ) / d) ≤ Metric.ediam (cell q.val n (lift w')) :=
    (by simpa only [edist_dist] using ENNReal.ofReal_le_ofReal hdist :
      ENNReal.ofReal (Real.sqrt (K : ℝ) / d) ≤ edist (lift v') (lift w')).trans
        (Metric.edist_le_ediam_of_mem hcell rfl)
  rw [ENNReal.ofReal_mul (weight_pos n).le]
  exact (mul_le_mul_of_nonneg_left hdiam (by positivity)).trans (term_le_cost q.val n (lift w'))

private theorem maxCells_pos_level {n : ℕ} (hn : 0 < n) :
    maxCells n = 2 ^ (2 ^ n) := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem maxCells_pos (n : ℕ) : 0 < maxCells n := by
  cases n with
  | zero => decide
  | succ n => simp [maxCells]

private theorem grid_capacity {m a n : ℕ} (ha : 0 < a) (hm : m + 1 ≤ 2 ^ (2 ^ a))
    (h : a ≤ n) : (m + 1) ^ (2 ^ (n - a)) ≤ maxCells n := by
  rw [maxCells_pos_level (ha.trans_le h)]
  calc
    _ ≤ (2 ^ (2 ^ a)) ^ (2 ^ (n - a)) := Nat.pow_le_pow_left hm _
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h]

private noncomputable def gridLabels {m a : ℕ} (ha : 0 < a) (hm : m + 1 ≤ 2 ^ (2 ^ a)) :
    Labels (Simplex m) :=
  fun n x => if h : a ≤ n then
    Fin.castLE (grid_capacity ha hm h) (countCode m (2 ^ (n - a)) (rounded (2 ^ (n - a)) x))
  else ⟨0, maxCells_pos n⟩

private theorem gridLabels_eq_iff {m a n : ℕ} (ha : 0 < a) (hm : m + 1 ≤ 2 ^ (2 ^ a))
    (h : a ≤ n) (x y : Simplex m) :
    gridLabels ha hm n x = gridLabels ha hm n y ↔
      rounded (2 ^ (n - a)) x = rounded (2 ^ (n - a)) y := by
  simp only [gridLabels, dif_pos h]
  exact ((Fin.castLEEmb (grid_capacity ha hm h)).injective.eq_iff).trans
    (countCode _ _).injective.eq_iff

private theorem gridRefines {m a : ℕ} (ha : 0 < a) (hm : m + 1 ≤ 2 ^ (2 ^ a)) :
    Refines (gridLabels ha hm) := by
  intro n x y hxy
  by_cases hn : a ≤ n
  · have hs : a ≤ n + 1 := by omega
    apply (gridLabels_eq_iff ha hm hn x y).mpr
    have h := (gridLabels_eq_iff ha hm hs x y).mp hxy
    rw [show n + 1 - a = (n - a) + 1 by omega, pow_succ'] at h
    exact rounded_double h
  · simp [gridLabels, hn]

private theorem weighted_ediam_le {X : Type*} [MetricSpace X] (p : Labels X) (n : ℕ) (x : X)
    {D : ℝ} (h : ∀ y ∈ cell p n x, ∀ z ∈ cell p n x, weight n * dist y z ≤ D) :
    ENNReal.ofReal (weight n) * Metric.ediam (cell p n x) ≤ ENNReal.ofReal D := by
  have hd : Metric.ediam (cell p n x) ≤ ENNReal.ofReal (D / weight n) := by
    apply Metric.ediam_le
    intro y hy z hz
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (weight_pos n)).2 (by
      simpa only [mul_comm] using h y hy z hz))
  calc
    _ ≤ ENNReal.ofReal (weight n) * ENNReal.ofReal (D / weight n) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by rw [← ENNReal.ofReal_mul (weight_pos n).le, mul_div_cancel₀ _ (weight_pos n).ne']

private theorem grid_diam_bound {m a n : ℕ} (ha : 0 < a) (hm : m + 1 ≤ 2 ^ (2 ^ a))
    {x y : Simplex m} (hxy : gridLabels ha hm n x = gridLabels ha hm n y) :
    weight n * dist x y ≤ 2 * weight a := by
  by_cases hn : a ≤ n
  · have hp := weight_pos (n - a)
    have hsq : dist x y ^ 2 ≤ 2 / weight (n - a) ^ 2 := by
      simpa only [weight_sq, Nat.cast_pow, Nat.cast_ofNat] using
        (rounded_dist_sq (by positivity) ((gridLabels_eq_iff ha hm hn x y).mp hxy)).1
    have hdist : weight (n - a) * dist x y ≤ 2 := by
      apply (sq_le_sq₀ (mul_nonneg hp.le dist_nonneg) (by norm_num : (0 : ℝ) ≤ 2)).mp
      rw [mul_pow]
      calc
        _ ≤ weight (n - a) ^ 2 * (2 / weight (n - a) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = 2 := by field_simp [hp.ne']
        _ ≤ _ := by norm_num
    nth_rw 1 [← Nat.add_sub_of_le hn]
    rw [weight_add, mul_assoc]
    simpa only [mul_comm (weight a) 2] using mul_le_mul_of_nonneg_left hdist (weight_pos a).le
  · exact (mul_le_mul (weight_mono (show n ≤ a by omega)) (simplex_dist_le_two x y)
      dist_nonneg (weight_pos a).le).trans_eq (mul_comm _ _)

private theorem weight_inv_bound (j : ℕ) : (weight j)⁻¹ ≤ ((3 : ℝ) / 4) ^ j := by
  have h : (4 : ℝ) / 3 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [weight, ← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hi := (inv_le_inv₀ (by positivity : 0 < Real.sqrt 2) (by norm_num : (0 : ℝ) < 4 / 3)).2 h
  norm_num at hi ⊢
  exact hi

private theorem grid_diam_tail {m t b j : ℕ} (ht : 0 < t)
    (hm : m + 1 ≤ 2 ^ (2 ^ (2 * t))) (hmb : m ≤ 2 ^ (2 * b))
    {x y : Simplex m}
    (hxy : gridLabels (show 0 < 2 * t by omega) hm (2 * t + 2 * b + j) x =
      gridLabels (show 0 < 2 * t by omega) hm (2 * t + 2 * b + j) y) :
    weight (2 * t + 2 * b + j) * dist x y ≤ (2 : ℝ) ^ t * ((3 : ℝ) / 4) ^ j := by
  have htn : 2 * t ≤ 2 * t + 2 * b + j := by omega
  have h := (gridLabels_eq_iff _ hm htn x y).mp hxy
  rw [show 2 * t + 2 * b + j - 2 * t = 2 * b + j by omega] at h
  have hsq := (rounded_dist_sq (by positivity) h).2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hsq
  have hdist : dist x y ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ (2 * b + j) := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [div_pow]
    exact hsq.trans (div_le_div_of_nonneg_right (by
      rw [← pow_mul, mul_comm b 2]
      exact_mod_cast hmb) (sq_nonneg _))
  have hden : (2 : ℝ) ^ (2 * b + j) = ((2 : ℝ) ^ b) ^ 2 * weight j ^ 2 := by
    rw [pow_add, weight_sq j, mul_comm 2 b, pow_mul]
  calc
    _ ≤ weight (2 * t + 2 * b + j) * ((2 : ℝ) ^ b / (2 : ℝ) ^ (2 * b + j)) :=
      mul_le_mul_of_nonneg_left hdist (weight_pos _).le
    _ = (2 : ℝ) ^ t * (weight j)⁻¹ := by
      rw [weight_add, weight_add, weight_even t, weight_even b, hden]
      field_simp [(weight_pos j).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_inv_bound j) (by positivity)

private theorem geo_three_quarters :
    (∑' j : ℕ, ENNReal.ofReal (((3 : ℝ) / 4) ^ j)) = ENNReal.ofReal 4 := by
  have h : (0 : ℝ) ≤ 3 / 4 := by norm_num
  simp_rw [ENNReal.ofReal_pow h]
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - 3 / 4)]
  norm_num

/-- Dyadic rounding gives a chain whose cost is controlled by a short initial
block and a geometric tail. -/
private theorem gamma_upper {m t b : ℕ} (ht : 0 < t)
    (hm : m + 1 ≤ 2 ^ (2 ^ (2 * t))) (hmb : m ≤ 2 ^ (2 * b)) :
    gammaTwo (Simplex m) ≤ ENNReal.ofReal (((2 * (2 * t + 2 * b) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ t) := by
  let a := 2 * t
  let L := 2 * t + 2 * b
  have ha : 0 < a := by dsimp [a]; omega
  let p := gridLabels ha hm
  refine (iInf_le _ ⟨p, gridRefines ha hm⟩).trans (iSup_le fun x => ?_)
  let f (n : ℕ) := ENNReal.ofReal (weight n) * Metric.ediam (cell p n x)
  change (∑' n, f n) ≤ _
  have hf (n : ℕ) : f n ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ t) := by
    apply weighted_ediam_le
    intro y hy z hz
    rw [← weight_even t]
    exact grid_diam_bound ha hm (hy.trans hz.symm)
  have hf' (j : ℕ) : f (j + L) ≤ ENNReal.ofReal ((2 : ℝ) ^ t * ((3 : ℝ) / 4) ^ j) := by
    rw [add_comm j L]
    apply weighted_ediam_le
    intro y hy z hz
    exact grid_diam_tail ht hm hmb (hy.trans hz.symm)
  rw [← Summable.sum_add_tsum_nat_add' (f := f) (k := L) ENNReal.summable]
  have hhead : (∑ i ∈ Finset.range L, f i) ≤ ENNReal.ofReal ((L : ℝ) * (2 * (2 : ℝ) ^ t)) := by
    refine (Finset.sum_le_sum fun i _ => hf i).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have htail : (∑' j, f (j + L)) ≤ ENNReal.ofReal ((2 : ℝ) ^ t * 4) := by
    refine (ENNReal.tsum_le_tsum hf').trans_eq ?_
    simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity)]
    rw [ENNReal.tsum_mul_left, geo_three_quarters]
  refine (add_le_add hhead htail).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  push_cast
  congr 1
  dsimp [L]
  push_cast
  ring

private theorem offset_budget {t : ℕ} (ht : 3 ≤ t) : 8 * t + 4 ≤ 2 ^ (2 * t) := by
  calc
    _ ≤ 8 * 2 ^ t := by
      have h := Nat.lt_pow_self (n := t) (a := 2) (by decide)
      omega
    _ = 2 ^ (t + 3) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem find_scale (C : ℝ) : ∃ t : ℕ, 3 ≤ t ∧ 3072 * C * (t : ℝ) ^ 2 < (2 : ℝ) ^ t := by
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have hlim' := hlim.const_mul (3072 * C)
  rw [mul_zero] at hlim'
  obtain ⟨t, ht, h⟩ := ((Filter.eventually_ge_atTop (3 : ℕ)).and
    (hlim'.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).exists
  refine ⟨t, ht, ?_⟩
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv] at h
  simpa only [one_mul] using (div_lt_iff₀ (by positivity)).mp h

private theorem twice_pigeonhole_budget {t : ℕ} (ht : 3 ≤ t) :
    maxCells (8 * t) * (maxCells (8 * t) * (2 ^ (8 * t + 2) + 1) ^ (2 ^ (4 * t))) <
      2 ^ (2 ^ (8 * t + 2)) := by
  let E : ℕ := 2 ^ (8 * t)
  let K : ℕ := 2 ^ (4 * t)
  let d : ℕ := 2 ^ (8 * t + 2)
  have hE : E = K * K := by
    dsimp [E, K]
    rw [← pow_add]
    congr 1
    omega
  have hd : d = 4 * E := by dsimp [d, E]; rw [pow_add]; ring
  have hd' : d + 1 ≤ 2 ^ (8 * t + 3) := by
    rw [show 8 * t + 3 = (8 * t + 2) + 1 by omega, pow_succ]
    change d + 1 ≤ d * 2
    have : 0 < d := by dsimp [d]; positivity
    omega
  have hK : 8 * t + 3 ≤ K := calc
    _ ≤ 2 ^ (2 * t) := (by omega : 8 * t + 3 ≤ 8 * t + 4).trans (offset_budget ht)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (d + 1) ^ K ≤ 2 ^ E := calc
    _ ≤ (2 ^ (8 * t + 3)) ^ K := Nat.pow_le_pow_left hd' _
    _ ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hK) _
    _ = _ := by rw [← pow_mul, hE]
  rw [maxCells_pos_level (show 0 < 8 * t by omega)]
  change 2 ^ E * (2 ^ E * (d + 1) ^ K) < 2 ^ d
  calc
    _ ≤ 2 ^ E * (2 ^ E * 2 ^ E) := by gcongr
    _ = 2 ^ (E + (E + E)) := by simp only [pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      rw [hd]
      have : 0 < E := by dsimp [E]; positivity
      omega)

private theorem local_upper_mul_weight {X : Type*} [MetricSpace X] (p : Labels X) (n : ℕ) (x : X)
    {L G R : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hcost : cost p ≤ ENNReal.ofReal G)
    (hloc : gammaTwo (cell p n x) ≤ ENNReal.ofReal L * Metric.ediam (cell p n x))
    (hlo : ENNReal.ofReal (weight n * R) ≤ gammaTwo (cell p n x)) :
    weight n * (weight n * R) ≤ L * G := by
  have h : ENNReal.ofReal (weight n) * ENNReal.ofReal (weight n * R) ≤
      ENNReal.ofReal L * ENNReal.ofReal G := calc
    _ ≤ ENNReal.ofReal (weight n) * gammaTwo (cell p n x) := by gcongr
    _ ≤ ENNReal.ofReal (weight n) * (ENNReal.ofReal L * Metric.ediam (cell p n x)) := by gcongr
    _ = ENNReal.ofReal L * (ENNReal.ofReal (weight n) * Metric.ediam (cell p n x)) := by ac_rfl
    _ ≤ _ := by gcongr; exact (term_le_cost p n x).trans hcost
  rw [← ENNReal.ofReal_mul (weight_pos n).le, ← ENNReal.ofReal_mul hL] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hG)).mp h

end OMA.Mo508792

open OMA.Mo508792

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508792.main) := by
  rintro ⟨C, hC, hlabels⟩
  obtain ⟨t, ht, hlarge⟩ := find_scale C
  let d : ℕ := 2 ^ (8 * t + 2)
  let m := d + d
  let n := 8 * t
  let K : ℕ := 2 ^ (4 * t)
  let b := 4 * t + 2
  let D : ℝ := (20 * (t : ℝ) + 12) * (2 : ℝ) ^ t
  have ht' : 0 < t := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : m = 2 ^ (8 * t + 3) := by
    dsimp [m, d]
    rw [show 8 * t + 3 = (8 * t + 2) + 1 by omega, pow_succ]
    ring
  have hmcap : m + 1 ≤ 2 ^ (2 ^ (2 * t)) := calc
    _ ≤ 2 ^ (8 * t + 4) := by
      rw [show 8 * t + 4 = (8 * t + 3) + 1 by omega, pow_succ, ← hm]
      dsimp [m]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (offset_budget ht)
  have hmb : m ≤ 2 ^ (2 * b) := by
    rw [hm]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
  have hg : gammaTwo (Simplex m) ≤ ENNReal.ofReal D := by
    convert gamma_upper ht' hmcap hmb using 2
    dsimp [D, b]
    push_cast
    ring
  obtain ⟨p, _, hp, hlocal⟩ := hlabels m (by dsimp [m]; omega)
  obtain ⟨x, hx⟩ := exists_local_lower (n := n) (K := K) hd (twice_pigeonhole_budget ht) p
  have hcost : cost p ≤ ENNReal.ofReal (2 * D) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [ENNReal.ofReal_ofNat] using hp.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hineq := local_upper_mul_weight p n x (mul_nonneg hC.le (Real.sqrt_nonneg _))
    (show 0 ≤ 2 * D by dsimp [D]; positivity) hcost (hlocal n x) hx
  have hKreal : Real.sqrt (K : ℝ) = (2 : ℝ) ^ (2 * t) := by
    dsimp [K]
    rw [Nat.cast_pow, Nat.cast_ofNat, show 4 * t = (2 * t) * 2 by omega, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hdreal : (d : ℝ) = (2 : ℝ) ^ n * 4 := by
    dsimp [d, n]
    push_cast
    rw [pow_add]
    norm_num
  have hleft : weight n * (weight n * (Real.sqrt (K : ℝ) / d)) = (2 : ℝ) ^ (2 * t) / 4 := by
    rw [← mul_assoc, ← pow_two, weight_sq, hKreal, hdreal]
    field_simp
  rw [hleft] at hineq
  have hlog : Real.log (m : ℝ) ≤ (8 : ℝ) * t + 3 := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    have h : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa using mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 8 * (t : ℝ) + 3 by positivity)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hsqrt : Real.sqrt (Real.log (m : ℝ) + 1) ≤ 12 * (t : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr htR) (Nat.cast_nonneg (α := ℝ) t)]
  have hD : D ≤ 32 * (t : ℝ) * (2 : ℝ) ^ t :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbound : (2 : ℝ) ^ (2 * t) / 4 ≤ 768 * C * (t : ℝ) ^ 2 * (2 : ℝ) ^ t := calc
    _ ≤ C * Real.sqrt (Real.log (m : ℝ) + 1) * (2 * D) := hineq
    _ ≤ C * (12 * (t : ℝ)) * (2 * (32 * (t : ℝ) * (2 : ℝ) ^ t)) := by gcongr
    _ = _ := by ring
  rw [mul_comm 2 t, pow_mul] at hbound
  have hcancel : (2 : ℝ) ^ t * (2 : ℝ) ^ t ≤
      (3072 * C * (t : ℝ) ^ 2) * (2 : ℝ) ^ t := by nlinarith only [hbound]
  exact (not_lt_of_ge (le_of_mul_le_mul_right hcancel (by positivity))) hlarge
