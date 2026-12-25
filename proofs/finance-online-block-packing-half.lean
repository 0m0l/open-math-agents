import OMAStatements.S_finance_online_block_packing_half
import Mathlib

-- Online fractional block packing, as formulated by @nlhoahiep after Ben Eliezer and Nisan.
-- At each block maximize a concave cubic in the cumulative amounts. Its derivative
-- decreases to zero at one, so clipping the maximizer at the remaining amounts
-- preserves optimality. The first variation compares the block to any offline block.
-- A per-item potential then telescopes to give the ratio 3/5.
open OMA.S_finance_online_block_packing_half Finset Set
namespace Block356829
abbrev V (L : List Tx) := Fin L.length → ℝ
variable {L : List Tx}
noncomputable section
def Box (L : List Tx) : Set (V L) :=
  Set.Icc 0 1 ∩ ({x | ∑ i, x i * (L.get i).2.2.1 ≤ 1} ∩ {x | ∑ i, x i * (L.get i).2.2.2 ≤ 1})

def score (z : ℝ) := 9*z - 3*z^2 - z^3
def wt (z : ℝ) := 9-6*z-3*z^2
def obj (L : List Tx) (s x : V L) :=
  ∑ i, (L.get i).2.1 * score (s i + x i)

lemma best (hl : Valid L) (s : V L) (hs : ∀ i, s i ≤ 1) :
    ∃ x ∈ Box L, (∀ i, s i + x i ≤ 1) ∧ IsMaxOn (obj L s) (Box L) x := by
  have hc : IsCompact (Box L) := by
    apply isCompact_Icc.inter_right
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have hn : (Box L).Nonempty := ⟨0, by simp [Box, Set.mem_Icc]⟩
  have hv : Continuous (obj L s) := by unfold obj score; fun_prop
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hn hv.continuousOn
  let z : V L := fun i => min (x i) (1 - s i)
  have hz (i) : z i ≤ x i := min_le_left ..
  have ha (i) := hl.2 _ (L.get_mem i)
  refine ⟨z, ⟨⟨fun i => le_min (hx.1.1 i) (sub_nonneg.mpr (hs i)),
    fun i => (hz i).trans (hx.1.2 i)⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (ha i).2.2.1) hx.2.1
  · exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (ha i).2.2.2.2.1) hx.2.2
  · intro i
    have u : z i ≤ 1 - s i := min_le_right ..
    linarith
  · intro y hy
    refine (hmax hy).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i).2.1)
    dsimp [z]
    rcases le_total (x i) (1-s i) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, add_sub_cancel]
      have hh : 0 ≤ (s i + x i - 1)^2 * (s i + x i + 5) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      unfold score
      linarith

lemma segment {x y : V L} (hx : x ∈ Box L) (hy : y ∈ Box L) (a : ℝ) (ha : 0 < a)
    (hb : a ≤ 1) : (fun i => x i + a * (y i - x i)) ∈ Box L := by
  have aux (w : Fin L.length → ℝ) (h : ∑ i, x i * w i ≤ 1) (g : ∑ i, y i * w i ≤ 1) :
      ∑ i, (x i + a * (y i - x i)) * w i ≤ 1 := by
    simp only [add_mul, mul_assoc, sub_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  refine ⟨⟨?_,?_⟩,aux _ hx.2.1 hy.2.1, aux _ hx.2.2 hy.2.2⟩
  · intro i
    change 0 ≤ x i + a * (y i - x i)
    have h : 0 ≤ x i := hx.1.1 i
    have g : 0 ≤ y i := hy.1.1 i
    nlinarith
  · intro i
    change x i + a * (y i - x i) ≤ 1
    have h : x i ≤ 1 := hx.1.2 i
    have g : y i ≤ 1 := hy.1.2 i
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
end
end Block356829

open OMA.S_finance_online_block_packing_half Finset Set
namespace Block356829
variable {L : List Tx}
open Filter Topology
lemma optimal {s x : V L} (hx : x ∈ Box L) (hm : IsMaxOn (obj L s) (Box L) x)
    {y : V L} (hy : y ∈ Box L) :
    ∑ i, (L.get i).2.1 * (wt (s i + x i) * (y i - x i)) ≤ 0 := by
  let F : ℝ → ℝ := fun a => obj L s (fun i => x i + a * (y i - x i))
  have hd : HasDerivAt F (∑ i, (L.get i).2.1 * (wt (s i + x i) * (y i - x i))) 0 := by
    unfold F obj
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    have h := (((hasDerivAt_id' (0:ℝ)).mul_const (y i - x i)).const_add (x i)).const_add (s i)
    have r := ((h.const_mul 9).sub ((h.pow 2).const_mul 3)).sub (h.pow 3)
    convert r using 1 <;> try rfl
    simp only [wt, zero_mul, add_zero, one_mul]
    norm_num
    ring
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with a ha hb
  have h : F a ≤ obj L s x := hm (segment hx hy a ha (le_of_lt hb))
  change a⁻¹ * (F (0+a) - F 0) ≤ 0
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ha))
  exact sub_nonpos.mpr (by simpa only [F, zero_add, zero_mul, add_zero] using h)
end Block356829

open OMA.S_finance_online_block_packing_half Finset Set
namespace Block356829
variable {L : List Tx}
def seen (L : List Tx) (t : ℕ) := L.filter fun x => decide (x.1 ≤ t)

lemma valid_seen (h : Valid L) (t : ℕ) : Valid (seen L t) :=
  ⟨h.1.filter _, fun _ hx => h.2 _ (List.mem_filter.mp hx).1⟩

lemma front (h : Valid L) (t : ℕ) :
    ∃ R : List Tx, L = seen L t ++ R ∧ ∀ x ∈ R, t < x.1 := by
  induction L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a L ih =>
    have w := List.pairwise_cons.mp h.1
    by_cases ha : a.1 ≤ t
    · obtain ⟨R,he,hr⟩ := ih ⟨w.2,fun i hi => h.2 _ (List.mem_cons_of_mem _ hi)⟩
      refine ⟨R,?_,hr⟩
      simpa [seen,ha] using congrArg (List.cons a) he
    · have z : ∀ x ∈ a :: L, t < x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact lt_of_not_ge ha
        · exact lt_of_not_ge (fun h' => ha ((w.1 _ hx).trans h'))
      have he : seen (a :: L) t = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hm,hl⟩ := List.mem_filter.mp hx
        exact (z x hm).not_ge (of_decide_eq_true hl)
      exact ⟨a::L,by rw [he,List.nil_append],z⟩

lemma pref (h : Valid L) (t : ℕ) : List.IsPrefix (seen L t) L := by
  obtain ⟨R,he,_⟩ := front h t
  exact ⟨R,he.symm⟩

def inc {t : ℕ} (h : Valid L) (i : Fin (seen L t).length) : Fin L.length :=
  ⟨i.val, i.isLt.trans_le (pref h t).length_le⟩

lemma item {t : ℕ} (h : Valid L) (i : Fin (seen L t).length) :
    L.get (inc h i) = (seen L t).get i := ((pref h t).getElem i.isLt).symm

lemma in_time {t : ℕ} (h : Valid L) (i : Fin (seen L t).length) :
    (L.get (inc h i)).1 ≤ t := by
  rw [item]
  exact of_decide_eq_true (List.mem_filter.mp ((seen L t).get_mem i)).2

lemma later {t : ℕ} (h : Valid L) (i : Fin L.length) (hi : i ∉ Set.range (inc (t:=t) h)) :
    t < (L.get i).1 := by
  have hlt : (seen L t).length ≤ i.val := le_of_not_gt (fun e => hi ⟨⟨i.val,e⟩,Fin.ext rfl⟩)
  obtain ⟨R,he,hr⟩ := front h t
  apply hr
  have he' := congrArg (fun l : List Tx => l[i.val]?) he
  simp only [List.getElem?_eq_getElem i.isLt, List.getElem?_append_right hlt] at he'
  exact List.mem_of_getElem? he'.symm

lemma sum_seen {t : ℕ} (h : Valid L) (f : Fin L.length → ℝ) (hf : ∀ i, t < (L.get i).1 → f i = 0) :
    (∑ i : Fin (seen L t).length, f (inc h i)) = ∑ i, f i :=
  Fintype.sum_of_injective (inc (t:=t) h) (fun _ _ e => Fin.ext (congrArg (@Fin.val L.length) e))
    _ f (fun i hi => hf i (later h i hi)) (fun _ => rfl)
end Block356829

open OMA.S_finance_online_block_packing_half Finset Set
namespace Block356829
variable {L : List Tx}
noncomputable section
abbrev Alg := ℕ → List Tx → ℕ → ℝ

def past (A : Alg) (L : List Tx) (t : ℕ) : V L :=
  fun i => ∑ j ∈ range t, schedule A L j i

open scoped Classical in
def pick (L : List Tx) (s : V L) : V L :=
  if h : Valid L ∧ ∀ i, s i ≤ 1 then (best h.1 s h.2).choose else 0

lemma picked (hl : Valid L) (s : V L) (hs : ∀ i, s i ≤ 1) :
    pick L s ∈ Box L ∧ (∀ i, s i + pick L s i ≤ 1) ∧ IsMaxOn (obj L s) (Box L) (pick L s) := by
  rw [pick, dif_pos (And.intro hl hs)]
  exact (best hl s hs).choose_spec

def online (t : ℕ) (L : List Tx) (k : ℕ) : ℝ :=
  if hi : k < L.length then
    pick L (past (fun j => if _ : j < t then online j else fun _ _ => 0) L t) ⟨k,hi⟩
  else 0
termination_by t

lemma online_step (t : ℕ) (i : Fin L.length) :
    online t L i.val = pick L (past online L t) i := by
  rw [online, dif_pos i.isLt]
  have aux (A : Alg) (h : ∀ j < t, A j = online j) :
      past A L t = past online L t := by
    ext a
    apply sum_congr rfl
    intro j hj
    unfold schedule
    rw [h j (mem_range.mp hj)]
  rw [aux _ (by intro j hj; simp [hj])]

lemma past_pref {t : ℕ} (h : Valid L) (i : Fin (seen L t).length) :
    past online L t (inc h i) = past online (seen L t) t i := by
  apply sum_congr rfl
  intro j hj
  have hjt := mem_range.mp hj
  have he : seen (seen L t) j = seen L j := by
    unfold seen
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨And.left,fun m => ⟨m,m.trans hjt.le⟩⟩
  change (if (L.get (inc h i)).1 ≤ j then online j (seen L j) i.val else 0) =
    if ((seen L t).get i).1 ≤ j then online j (seen (seen L t) j) i.val else 0
  rw [item, he]

lemma now_pref {t : ℕ} (h : Valid L) (i : Fin (seen L t).length) :
    schedule online L t (inc h i) = pick (seen L t) (past online (seen L t) t) i := by
  rw [schedule, if_pos (in_time h i)]
  exact online_step t i

lemma after {A : Alg} {t : ℕ} {i : Fin L.length} (hi : t < (L.get i).1) :
    schedule A L t i = 0 := if_neg hi.not_ge

lemma next (t : ℕ) (i : Fin L.length) :
    past online L (t+1) i = past online L t i + schedule online L t i := sum_range_succ _ _
end
end Block356829

open OMA.S_finance_online_block_packing_half Finset Set
namespace Block356829
variable {L : List Tx}
lemma prev_le (h : Valid L) (t : ℕ) (i : Fin L.length) : past online L t i ≤ 1 := by
  induction t generalizing i with
  | zero => simp [past]
  | succ t ih =>
    rw [next]
    by_cases e : i ∈ Set.range (inc (t:=t) h)
    · obtain ⟨j,rfl⟩ := e
      rw [past_pref,now_pref]
      exact (picked (valid_seen h t) _ (fun j => (past_pref h j) ▸ ih (inc h j))).2.1 j
    · rw [after (later h i e),add_zero]
      exact ih i

lemma best_seen (h : Valid L) (t : ℕ) :
    let s := past online (seen L t) t
    let x := pick (seen L t) s
    x ∈ Box (seen L t) ∧ IsMaxOn (obj (seen L t) s) (Box (seen L t)) x := by
  have u := picked (valid_seen h t) _ (prev_le (valid_seen h t) t)
  exact ⟨u.1,u.2.2⟩

lemma feasible (h : Valid L) : IsSchedule L (schedule online L) := by
  refine ⟨?_,fun _ _ e => after e,fun i t => prev_le h (t+1) i,?_⟩
  · intro t i
    by_cases e : i ∈ Set.range (inc (t:=t) h)
    · obtain ⟨j,rfl⟩ := e
      rw [now_pref]
      exact (best_seen h t).1.1.1 j
    · rw [after (later h i e)]
  · intro t
    constructor
    · rw [← sum_seen (t:=t) h _ (by intro i e;rw [after e, zero_mul])]
      simp only [now_pref,item]
      exact (best_seen h t).1.2.1
    · rw [← sum_seen (t:=t) h _ (by intro i e;rw [after e, zero_mul])]
      simp only [now_pref,item]
      exact (best_seen h t).1.2.2

lemma block_bound (h : Valid L) {y : ℕ → V L} (hy : IsSchedule L y) (t : ℕ) :
    ∑ i, (L.get i).2.1 * (wt (past online L t i + schedule online L t i) *
       (y t i - schedule online L t i)) ≤ 0 := by
  have hb : (fun i : Fin (seen L t).length => y t (inc h i)) ∈ Box (seen L t) := by
    refine ⟨⟨fun i => hy.1 _ _, ?_⟩,?_,?_⟩
    · intro i
      exact le_trans (single_le_sum (f := fun u => y u (inc h i)) (fun _ _ => hy.1 _ _)
        (mem_range.mpr (Nat.lt_succ_self t))) (hy.2.2.1 _ t)
    · have a := (hy.2.2.2 t).1
      rw [← sum_seen (t:=t) h _ (by intro i e;rw [hy.2.1 t i e, zero_mul])] at a
      simp only [item] at a
      exact a
    · have a := (hy.2.2.2 t).2
      rw [← sum_seen (t:=t) h _ (by intro i e;rw [hy.2.1 t i e, zero_mul])] at a
      simp only [item] at a
      exact a
  rw [← sum_seen (t:=t) h _ (by intro i e;rw [hy.2.1 t i e, after e];simp)]
  simp only [item, now_pref, past_pref]
  exact optimal (best_seen h t).1 (best_seen h t).2 hb
end Block356829

open OMA.S_finance_online_block_packing_half Finset Set
namespace Block356829
variable {L : List Tx}
noncomputable section
def used {n : ℕ} (y : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) := ∑ j ∈ range t, y j i

def gap (s u : ℝ) := 9 - wt s + u * wt s - 15 * s

lemma gap_step {s u x : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hx : 0 ≤ x) (y : ℝ) :
    gap (s+x) (u+y) ≤ gap s u + wt (s+x) * (y-x) := by
  have e : 0 ≤ 3*x^2 + 3*x*(s+x)^2 + u*(6*x+6*s*x+3*x^2) := by positivity
  unfold gap wt
  linarith

lemma bound (h : Valid L) {y : ℕ → V L} (hy : IsSchedule L y) (t : ℕ) :
    ∑ i, (L.get i).2.1 * gap (past online L t i) (used y t i) ≤ 0 := by
  induction t with
  | zero => simp [past, used, gap, wt]
  | succ t ih =>
    have hf := feasible h
    have aux := add_nonpos ih (block_bound h hy t)
    rw [← sum_add_distrib] at aux
    refine le_trans (sum_le_sum fun i _ => ?_) aux
    rw [next, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (h.2 _ (L.get_mem i)).2.1
    unfold used
    rw [sum_range_succ]
    exact gap_step (sum_nonneg fun _ _ => hf.1 _ _) (sum_nonneg fun _ _ => hy.1 _ _)
      (hf.1 t i) _

lemma welfare_eq (h : Valid L) {y : ℕ → V L} (hy : IsSchedule L y) (T : ℕ) :
    welfare L y T = ∑ i, (L.get i).2.1 * used y (T+1) i := by
  induction T with
  | zero =>
    have e (i : Fin L.length) : y 0 i = 0 := hy.2.1 0 i (h.2 _ (L.get_mem i)).1
    simp [welfare, used, e]
  | succ t ih =>
    unfold welfare at *
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), ih, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold used
    rw [sum_range_succ _ (t+1)]
    ring

lemma compare_schedule (h : Valid L) {y : ℕ → V L} (hy : IsSchedule L y) (T : ℕ) :
    9 * welfare L y T ≤ 15 * welfare L (schedule online L) T := by
  rw [welfare_eq h hy, welfare_eq h (feasible h)]
  rw [← sub_nonpos, mul_sum, mul_sum, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun i _ => ?_) (bound h hy (T+1))
  let s := past online L (T+1) i
  let u := used y (T+1) i
  let v := (L.get i).2.1
  have hs : 0 ≤ s := sum_nonneg fun _ _ => (feasible h).1 _ _
  have hu : u ≤ 1 := hy.2.2.1 i T
  have hv : 0 ≤ v := (h.2 _ (L.get_mem i)).2.1
  change 9 * (v * u) - 15 * (v * s) ≤ v * gap s u
  have e : 0 ≤ v * ((6*s + 3*s^2) * (1-u)) :=
    mul_nonneg hv (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
  unfold gap wt
  linarith
end
end Block356829

open OMA.S_finance_online_block_packing_half Block356829
theorem OMA.solution : type_of% @OMA.S_finance_online_block_packing_half.main := by
  refine ⟨3/5, by norm_num, online, ?_⟩
  intro L h
  refine ⟨feasible h, ?_⟩
  intro T _
  have b : opt L T ≤ (5/3) * welfare L (schedule online L) T := by
    apply csSup_le
    · exact ⟨_, schedule online L, feasible h, rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      linarith [compare_schedule h hy T]
  linarith
