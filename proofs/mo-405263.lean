import OMAStatements.S_mo_405263
import Mathlib

-- Problem: mo-405263
-- Upstream: https://mathoverflow.net/questions/405263
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_405263
open OMA.S_mo_405263 Filter Topology
variable {X : Type} (f : X → ℝ) (m n : Molecule X) (a : ℝ) (p q : X)

lemma pa : pairing f (addMol m n) = pairing f m + pairing f n := by
  unfold pairing addMol
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

lemma ps : pairing f (smulMol a m) = a * pairing f m := by
  unfold pairing smulMol
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp [Finsupp.sum, Finset.mul_sum, mul_assoc]

lemma pe : pairing f (elemMol p q) = f p - f q := by
  unfold pairing elemMol
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]
  simp

lemma pz : pairing f (zeroMol X) = 0 := by simp [pairing, zeroMol]

lemma rep (e : X) : ∃ l, molOfList l = m := by
  classical
  have H (s : Finset X) : ∃ l : List (ℝ × X × X), (molOfList l).1 =
      (∑ x ∈ s, Finsupp.single x (m.1 x)) - Finsupp.single e (∑ x ∈ s, m.1 x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp [molOfList, zeroMol]⟩
    | @insert x s hx ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨(m.1 x,x,e)::l, ?_⟩
      simp only [molOfList, addMol, smulMol, elemMol, hl, Finset.sum_insert hx,
        Finsupp.single_add, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  obtain ⟨l, hl⟩ := H m.1.support
  refine ⟨l, Subtype.ext ?_⟩
  rw [hl, show (∑ x ∈ m.1.support, m.1 x) = 0 from m.2, Finsupp.single_zero, sub_zero]
  exact Finsupp.sum_single m.1

variable [MetricSpace X]

lemma cost (l : List (ℝ × X × X)) : 0 ≤ listCost l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    obtain ⟨b,x,y⟩ := t
    exact add_nonneg (mul_nonneg (abs_nonneg b) dist_nonneg) ih

lemma upper (l : List (ℝ × X × X)) : aeNorm (molOfList l) ≤ listCost l := by
  refine csInf_le ⟨0, ?_⟩ ⟨l,rfl,rfl⟩
  rintro _ ⟨k,_,rfl⟩
  exact cost k

variable [Nonempty X]

lemma lower {b : ℝ} (h : ∀ l, molOfList l = m → b ≤ listCost l) : b ≤ aeNorm m := by
  obtain ⟨l,hl⟩ := rep m (Classical.arbitrary X)
  refine le_csInf ⟨_,l,hl,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  exact h k hk

lemma nn : 0 ≤ aeNorm m := lower m fun l _ => cost l

lemma scaled {b r : ℝ} (hr : 0 ≤ r)
    (h : ∀ l, molOfList l = m → b ≤ r * listCost l) : b ≤ r * aeNorm m := by
  rcases hr.eq_or_lt with he|hp
  · obtain ⟨l,hl⟩ := rep m (Classical.arbitrary X)
    simpa [← he] using h l hl
  rw [mul_comm, ← div_le_iff₀ hp]
  exact lower m fun l hl => (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact h l hl)

lemma nz : aeNorm (zeroMol X) = 0 :=
  le_antisymm (upper ([] : List (ℝ × X × X))) (nn _)

lemma triangle : aeNorm (addMol m n) ≤ aeNorm m + aeNorm n := by
  rw [← sub_le_iff_le_add]
  apply lower
  intro l hl
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply lower
  intro k hk
  rw [sub_le_iff_le_add, add_comm, ← hl, ← hk]
  have H : molOfList (l ++ k) = addMol (molOfList l) (molOfList k) ∧
      listCost (l ++ k) = listCost l + listCost k := by
    clear hl hk
    induction l with
    | nil => simp [molOfList, listCost, addMol, zeroMol]
    | cons t l ih =>
      obtain ⟨b,x,y⟩ := t
      simp [molOfList, listCost, ih.1, ih.2, addMol, add_assoc]
  rw [← H.1, ← H.2]
  exact upper _

lemma homle : aeNorm (smulMol a m) ≤ |a| * aeNorm m := by
  apply scaled m (abs_nonneg a)
  rintro l rfl
  let g : ℝ × X × X → ℝ × X × X := fun t => (a*t.1,t.2)
  have H : molOfList (l.map g) = smulMol a (molOfList l) ∧
      listCost (l.map g) = |a| * listCost l := by
    induction l with
    | nil => simp [molOfList, listCost, smulMol, zeroMol]
    | cons t l ih =>
      obtain ⟨b,x,y⟩ := t
      rw [List.map_cons, show g (b,x,y) = (a*b,x,y) from rfl]
      simp [molOfList, listCost, ih.1, ih.2, smulMol, addMol,
        smul_add, mul_smul, abs_mul, mul_add, mul_assoc]
  rw [← H.1, ← H.2]
  exact upper _

lemma hom : aeNorm (smulMol a m) = |a| * aeNorm m := by
  refine le_antisymm (homle m a) ?_
  by_cases ha : a = 0
  · simpa [ha] using nn (smulMol a m)
  have h := homle (smulMol a m) a⁻¹
  rw [show smulMol a⁻¹ (smulMol a m) = m by
        apply Subtype.ext
        exact inv_smul_smul₀ ha _, abs_inv, inv_mul_eq_div, le_div_iff₀ (abs_pos.mpr ha),
      mul_comm] at h
  exact h

lemma bound {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * dist x y) :
    |pairing f m| ≤ L * aeNorm m := by
  apply scaled m hL
  rintro l rfl
  induction l with
  | nil => simp [molOfList, pz, listCost]
  | cons t l ih =>
    obtain ⟨b,x,y⟩ := t
    rw [molOfList, pa, ps, pe, listCost, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg b)

lemma elem : aeNorm (elemMol p q) = dist p q := by
  refine le_antisymm ?_ ?_
  · simpa [molOfList, listCost, addMol, smulMol, zeroMol] using upper [(1,p,q)]
  · have h := bound (fun x => dist x q) (elemMol p q) zero_le_one
      (fun x y => by rw [one_mul]; exact abs_dist_sub_le x y q)
    simpa [pe, abs_of_nonneg dist_nonneg] using h

lemma definite : aeNorm m = 0 ↔ m = zeroMol X := by
  classical
  refine ⟨fun hm => ?_, fun h => h ▸ nz⟩
  apply Subtype.ext
  ext x
  change m.1 x = 0
  by_contra hx
  let s := m.1.support.erase x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (s.finite_toSet.isClosed.isOpen_compl) x (by simp [s])
  let g := fun y => max (r - dist y x) 0
  have hg (y z : X) : |g y - g z| ≤ (1 : ℝ) * dist y z := by
    have H := abs_le.mp (abs_dist_sub_le y z x)
    unfold g
    rw [one_mul, abs_le]
    simp only [max_def]
    have hd : 0 ≤ dist y z := dist_nonneg
    split_ifs <;> constructor <;> linarith
  have h := bound g m zero_le_one hg
  rw [hm, mul_zero, abs_nonpos_iff] at h
  unfold pairing Finsupp.sum at h
  rw [Finset.sum_eq_single_of_mem x (Finsupp.mem_support_iff.mpr hx)] at h
  · simp [g, hr.le, hx, hr.ne'] at h
  · intro y hy hne
    have hdist : r ≤ dist y x := le_of_not_gt fun hlt =>
      hball (Metric.mem_ball.mpr hlt) (Finset.mem_erase.mpr ⟨hne,hy⟩)
    simp [g, sub_nonpos.mpr hdist]

abbrev K := HarmonicCompact
noncomputable def t (i : ℕ) := harmonicVal (some i)
noncomputable def d (i : ℕ) : ℝ := ((i : ℝ) + 1) * (i + 2)

lemma dp (i : ℕ) : 0 < d i := by unfold d; positivity

lemma gap (i : ℕ) : t i - t (i+1) = 1 / d i := by
  simp only [t, harmonicVal, Nat.cast_add, Nat.cast_one, d]
  field_simp
  ring

lemma anti : Antitone t := by
  apply antitone_nat_of_succ_le
  intro i
  have h := div_pos one_pos (dp i)
  linarith [gap i]

lemma distK (x y : K) : dist x y = |harmonicVal x - harmonicVal y| :=
  Real.dist_eq _ _

lemma dv (i : ℕ) (x : K) : dualFunc i x =
    min (harmonicVal x) (t i) - min (harmonicVal x) (t (i+1)) := by
  cases x with
  | none =>
    have h (j : ℕ) : 0 ≤ t j := by unfold t harmonicVal; positivity
    simp [dualFunc, harmonicVal, min_eq_left (h _)]
  | some k =>
    change (if k ≤ i then 1 / d i else 0) = min (t k) (t i) - min (t k) (t (i+1))
    split
    next h => rw [min_eq_right (anti h), min_eq_right (anti (by omega : k ≤ i+1)), gap]
    next h => rw [min_eq_left (anti (by omega : i ≤ k)), min_eq_left (anti (by omega : i+1 ≤ k)), sub_self]

lemma coord (x y : K) (N : ℕ) :
    ∑ i ∈ Finset.range N, |dualFunc i x - dualFunc i y| ≤ dist x y := by
  have aux (u v : K) (hu : harmonicVal v ≤ harmonicVal u) :
      ∑ i ∈ Finset.range N, |dualFunc i u - dualFunc i v| ≤ dist u v := by
    let g := fun i => min (harmonicVal u) (t i) - min (harmonicVal v) (t i)
    have h (i : ℕ) : |dualFunc i u - dualFunc i v| = g i - g (i+1) := by
      rw [dv, dv]
      have ht := anti (Nat.le_succ i)
      unfold g
      simp only [min_def]
      split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> ring
    simp_rw [h]
    rw [Finset.sum_range_sub', distK, abs_of_nonneg (sub_nonneg.mpr hu)]
    unfold g
    simp only [min_def]
    split_ifs <;> linarith
  rcases le_total (harmonicVal y) (harmonicVal x) with h|h
  · exact aux x y h
  · simpa only [abs_sub_comm (dualFunc _ y), dist_comm y x] using aux y x h

lemma lip (j : ℕ) : IsLip0 (none : K) 1 (dualFunc j) := by
  refine ⟨rfl, zero_le_one, fun x y => ?_⟩
  rw [one_mul]
  exact (Finset.single_le_sum (f := fun i => |dualFunc i x - dualFunc i y|)
    (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ j)).trans (coord x y _)

lemma bi (i j : ℕ) : pairing (dualFunc j) (basisMol i) = if i = j then 1 else 0 := by
  rw [basisMol, ps, pe]
  change d i * ((if i ≤ j then 1 / d j else 0) - (if i+1 ≤ j then 1 / d j else 0)) = _
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h.le, h.ne, show i+1 ≤ j by omega]
  · simp [(dp i).ne']
  · simp [h.ne', show ¬ i ≤ j by omega, show ¬ i+1 ≤ j by omega]

lemma unitNorm (i : ℕ) : aeNorm (basisMol i) = 1 := by
  rw [basisMol, hom, elem, distK]
  change |d i| * |t i - t (i+1)| = 1
  rw [gap, abs_of_pos (dp i), abs_of_pos (div_pos one_pos (dp i))]
  field_simp [(dp i).ne']

lemma contract (w : Molecule K) (N : ℕ) :
    ∑ i ∈ Finset.range N, |pairing (dualFunc i) w| ≤ aeNorm w := by
  apply lower
  rintro l rfl
  induction l with
  | nil => simp [molOfList, pz, listCost]
  | cons a l ih =>
    obtain ⟨b,x,y⟩ := a
    simp only [molOfList, pa, ps, pe, listCost]
    refine (Finset.sum_le_sum (fun i _ => abs_add_le _ _)).trans ?_
    simp only [Finset.sum_add_distrib, abs_mul, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (coord x y N) (abs_nonneg b)) ih

lemma coeff (c : ℕ → ℝ) (N j : ℕ) :
    pairing (dualFunc j) (basisLinComb c N) = if j < N then c j else 0 := by
  induction N with
  | zero => simp [basisLinComb, pz]
  | succ N ih =>
    rw [basisLinComb, pa, ih, ps, bi]
    by_cases h : N = j
    · simp [h]
    · simp [h, show j < N + 1 ↔ j < N by omega]

lemma exactNorm (c : ℕ → ℝ) (N : ℕ) :
    aeNorm (basisLinComb c N) = ∑ i ∈ Finset.range N, |c i| := by
  apply le_antisymm
  · induction N with
    | zero => simp [basisLinComb, nz]
    | succ N ih =>
      rw [basisLinComb, Finset.sum_range_succ]
      refine (triangle _ _).trans (add_le_add ih ?_)
      rw [hom, unitNorm, mul_one]
  · refine le_trans (le_of_eq ?_) (contract (basisLinComb c N) N)
    apply Finset.sum_congr rfl
    intro i hi
    rw [coeff, if_pos (Finset.mem_range.mp hi)]

lemma idem (w : Molecule K) (N : ℕ) :
    schauderProj N (schauderProj N w) = schauderProj N w := by
  suffices H : ∀ k ≤ N, schauderProj k (schauderProj N w) = schauderProj k w from H N le_rfl
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    unfold schauderProj at *
    rw [basisLinComb]
    conv_rhs => rw [basisLinComb]
    rw [
      ih (by omega), coeff, if_pos (show k < N from hk)]

noncomputable def err (w : Molecule K) (N : ℕ) := subMol w (schauderProj N w)

lemma step (w : Molecule K) (N : ℕ) :
    (err w (N+1)).1 = (err w N).1 - pairing (dualFunc N) w • (basisMol N).1 := by
  simp only [err, subMol, addMol, smulMol, schauderProj, basisLinComb, neg_one_smul]
  abel

def Good (w : Molecule K) := Tendsto (fun N => aeNorm (err w N)) atTop (𝓝 0)

lemma goodAdd {u v : Molecule K} (hu : Good u) (hv : Good v) : Good (addMol u v) := by
  have E (N : ℕ) : err (addMol u v) N = addMol (err u N) (err v N) := by
    apply Subtype.ext
    induction N with
    | zero => simp [err, schauderProj, basisLinComb, subMol, addMol, smulMol, zeroMol]
    | succ N ih =>
      change (err (addMol u v) (N+1)).1 = (err u (N+1)).1 + (err v (N+1)).1
      rw [step, step, step, ih, pa, add_smul]
      simp only [addMol]
      abel
  unfold Good at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun N => aeNorm (err u N) + aeNorm (err v N)) atTop (𝓝 0) by
      simpa using hu.add hv) (fun _ => nn _)
  intro N
  simp only [E]
  exact triangle _ _

lemma goodSmul {u : Molecule K} (hu : Good u) (b : ℝ) : Good (smulMol b u) := by
  have E (N : ℕ) : err (smulMol b u) N = smulMol b (err u N) := by
    apply Subtype.ext
    induction N with
    | zero => simp [err, schauderProj, basisLinComb, subMol, addMol, smulMol, zeroMol]
    | succ N ih =>
      change (err (smulMol b u) (N+1)).1 = b • (err u (N+1)).1
      rw [step, step, ih, ps, mul_smul, smul_sub]
      rfl
  unfold Good at *
  simp_rw [E, hom]
  simpa using hu.const_mul |b|

lemma goodZero : Good (zeroMol K) := by
  have E (N : ℕ) : err (zeroMol K) N = zeroMol K := by
    induction N with
    | zero => simp [err, schauderProj, basisLinComb, subMol, addMol, smulMol, zeroMol]
    | succ N ih =>
      apply Subtype.ext
      rw [step, ih, pz, zero_smul, sub_zero]
  unfold Good
  simp_rw [E, nz]
  exact tendsto_const_nhds

lemma limitT : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma goodPoint (x : K) : Good (elemMol x none) := by
  cases x with
  | none =>
    rw [show elemMol (none : K) none = zeroMol K by simp [elemMol, zeroMol]]
    exact goodZero
  | some k =>
    have E (N : ℕ) : err (elemMol (some k) none) N = elemMol (some (max k N)) none := by
      induction N with
      | zero => simp [err, schauderProj, basisLinComb, subMol, addMol, smulMol, zeroMol]
      | succ N ih =>
        apply Subtype.ext
        rw [step, ih, pe]
        change _ - ((if k ≤ N then 1 / d N else 0) - 0) •
          (d N • (elemMol (some N) (some (N+1))).1) = _
        by_cases h : k ≤ N
        · rw [if_pos h, sub_zero, smul_smul, one_div, inv_mul_cancel₀ (dp N).ne',
            one_smul, max_eq_right h, max_eq_right (by omega : k ≤ N+1)]
          simp only [elemMol]
          abel
        · simp [h, max_eq_left (by omega : N ≤ k), max_eq_left (by omega : N+1 ≤ k)]
    apply limitT.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [E, max_eq_right hN, elem, distK]
    change t N = |t N - 0|
    rw [sub_zero, abs_of_nonneg (by unfold t harmonicVal; positivity)]

lemma good (w : Molecule K) : Good w := by
  obtain ⟨l,rfl⟩ := rep w none
  induction l with
  | nil => exact goodZero
  | cons a l ih =>
    obtain ⟨b,x,y⟩ := a
    rw [molOfList]
    refine goodAdd (goodSmul ?_ b) ih
    have H := goodAdd (goodPoint x) (goodSmul (goodPoint y) (-1))
    convert H using 1
    apply Subtype.ext
    simp only [elemMol, addMol, smulMol, neg_one_smul]
    abel

lemma compactK : IsCompact (Set.range harmonicVal) := by
  have E : Set.range harmonicVal = insert 0 (Set.range t) := by
    ext x
    constructor
    · rintro ⟨_|i,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩
  simp only [E]
  exact limitT.isCompact_insert_range

end OMA.Aux_mo_405263

open OMA.S_mo_405263 OMA.Aux_mo_405263 Filter

theorem OMA.solution : type_of% @OMA.S_mo_405263.main := by
  refine ⟨?_, ?_, compactK, fun i j => ⟨unitNorm i, lip j, bi i j⟩, exactNorm, ?_⟩
  · intro X inst e m u v a p q
    let : Nonempty X := ⟨e⟩
    refine ⟨nn m, definite m, hom m a, triangle u v, elem p q, ?_⟩
    intro L f
    constructor
    · rintro ⟨he,hL,hf⟩
      exact ⟨he,hL,fun w => bound f w hL hf⟩
    · rintro ⟨he,hL,hf⟩
      refine ⟨he,hL,fun x y => ?_⟩
      simpa only [pe, elem] using hf (elemMol x y)
  · intro X x y z
    constructor
    · apply Subtype.ext
      simp only [addMol, elemMol, zeroMol]
      abel
    · rintro ⟨f,h₁,h₂,h₃⟩
      rw [pe] at h₁ h₂ h₃
      linarith
  · intro w
    refine ⟨fun N => ⟨idem w N, ?_⟩, ?_, ?_⟩
    · rw [schauderProj, exactNorm]
      exact contract w N
    · intro ε hε
      exact eventually_atTop.1 ((good w).eventually (gt_mem_nhds hε))
    · intro c hc j
      by_contra h
      have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
      obtain ⟨N,hN⟩ := hc _ hp
      let k := max N (j+1)
      have hb := bound (dualFunc j) (subMol w (basisLinComb c k)) zero_le_one (lip j).2.2
      rw [subMol, pa, ps, coeff, if_pos (show j < k by unfold k; omega), one_mul] at hb
      have ht := hN k (le_max_left _ _)
      unfold subMol at ht
      rw [neg_one_mul, ← sub_eq_add_neg] at hb
      exact (not_lt_of_ge hb) ht
