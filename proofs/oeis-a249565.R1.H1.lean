import OMAReductions.R_oeis_a249565_R1
import Mathlib

namespace TruncatedWalk
open OMA.S_oeis_a249565 Filter

private lemma foldSum (l : List Vertex) (f : Vertex → ℕ) (b : ℕ) :
    l.foldl (fun t w => t + f w) b = b + (l.map f).sum := by
  induction l generalizing b with
  | nil => simp
  | cons w l ih => simp [ih, Nat.add_assoc]

private def branch (n : ℕ) (s : List Vertex) (w : Vertex) : ℕ :=
  if w ∈ s then 0 else countFrom n w (w :: s)

private lemma step (n : ℕ) (v : Vertex) (s : List Vertex) :
    countFrom (n+1) v s = ((neighbors v).map (branch n s)).sum := by
  rw [countFrom, foldSum, zero_add]
  generalize neighbors v = l
  induction l with
  | nil => simp
  | cons w l ih => by_cases h : w ∈ s <;> simpa [h, branch] using ih

private def rot (v : Vertex) : Vertex := (-v.2.1, v.1, v.2.2 + 1)
private def shift (x y : ℤ) (v : Vertex) : Vertex := (v.1 + x, v.2.1 + y, v.2.2)

private lemma rot_map (v : Vertex) : (neighbors v).map rot = neighbors (rot v) := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d <;> simp [rot, neighbors] <;> ring_nf

private lemma shift_map (x y : ℤ) (v : Vertex) :
    (neighbors v).map (shift x y) = neighbors (shift x y v) := by
  obtain ⟨a,b,d⟩ := v
  fin_cases d <;> simp [shift, neighbors] <;> ring_nf

private def heightFn (v : Vertex) : ℤ :=
  4 * v.1 + (if v.2.2 = 0 then 2 else if v.2.2 = 2 then 0 else 1)

private lemma advance (v : Vertex) :
    ∃ w ∈ neighbors v, heightFn v < heightFn w := by
  obtain ⟨x,y,d⟩ := v
  fin_cases d
  · exact ⟨(x+1,y,2), by simp [neighbors], by simp [heightFn]; omega⟩
  · exact ⟨(x,y,0), by simp [neighbors], by simp [heightFn]⟩
  · exact ⟨(x,y,3), by simp [neighbors], by simp [heightFn]⟩
  · exact ⟨(x,y,0), by simp [neighbors], by simp [heightFn]⟩

private lemma compareSum {l : List Vertex} {f g : Vertex → ℕ} (h : ∀ w, f w ≤ g w) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons w l ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (h w) ih

private lemma invariance (f : Vertex → Vertex) (hi : Function.Injective f)
    (hf : ∀ v, (neighbors v).map f = neighbors (f v)) (n : ℕ) (v : Vertex) (s : List Vertex) :
    countFrom n (f v) (s.map f) = countFrom n v s := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih =>
    rw [step, step, ← hf, List.map_map]
    have eq : branch n (s.map f) ∘ f = branch n s := by
      funext w
      simp [branch, hi.eq_iff, ← List.map_cons, ih]
    rw [eq]

private lemma uniform (n : ℕ) (v : Vertex) : countFrom n v [v] = a n := by
  obtain ⟨x,y,d⟩ := v
  have tr := invariance (shift x y) (by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
    simp [shift]) (shift_map x y) n (0,0,d) [(0,0,d)]
  simp only [List.map_cons, List.map_nil, shift, zero_add] at tr
  rw [tr]
  have hr (i : Fin 4) := invariance rot (by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
    simp [rot]; tauto) rot_map n (0,0,i) [(0,0,i)]
  simp only [List.map_cons, List.map_nil, rot, neg_zero] at hr
  fin_cases d
  · rfl
  · exact hr 0
  · exact (hr 1).trans (hr 0)
  · exact (hr 2).trans ((hr 1).trans (hr 0))

private lemma fewer (n : ℕ) (v : Vertex) (s t : List Vertex) (hst : s ⊆ t) :
    countFrom n v t ≤ countFrom n v s := by
  induction n generalizing v s t with
  | zero => exact le_rfl
  | succ n ih =>
    rw [step, step]
    apply compareSum
    intro w
    by_cases ht : w ∈ t
    · simp [branch, ht]
    have hs : w ∉ s := fun hw => ht (hst hw)
    simp only [branch, if_neg ht, if_neg hs]
    exact ih _ _ _ (List.cons_subset_cons _ hst)

private lemma scaleSum (l : List ℕ) (c : ℕ) :
    l.sum * c = (l.map (fun t => t * c)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [add_mul, ih]

private lemma splitBound (m n : ℕ) (v : Vertex) (s : List Vertex) (hv : v ∈ s) :
    countFrom (m+n) v s ≤ countFrom m v s * a n := by
  induction m generalizing v s with
  | zero =>
    rw [zero_add, countFrom, one_mul, ← uniform n v]
    exact fewer _ _ _ _ (by simpa using hv)
  | succ m ih =>
    rw [Nat.succ_add, step, step, scaleSum, List.map_map]
    apply compareSum
    intro w
    by_cases h : w ∈ s
    · simp [branch, h]
    simpa [branch, h] using ih w (w :: s) (by simp)

private lemma positive (n : ℕ) (v : Vertex) (s : List Vertex)
    (h : ∀ u ∈ s, heightFn u ≤ heightFn v) : 0 < countFrom n v s := by
  induction n generalizing v s with
  | zero => exact Nat.one_pos
  | succ n ih =>
    obtain ⟨w, hw, hlt⟩ := advance v
    have hn : w ∉ s := fun h' => hlt.not_ge (h w h')
    have hw' : 0 < branch n s w := by
      rw [branch, if_neg hn]
      apply ih
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_rfl
      · exact (h u hu).trans hlt.le
    rw [step]
    exact hw'.trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _)
      _ (List.mem_map_of_mem hw))

private lemma pos (n : ℕ) : 0 < (a n : ℝ) := by
  exact_mod_cast (show 0 < a n from positive n (0,0,0) [(0,0,0)] (by simp))

private lemma sublog : Subadditive (fun n => Real.log (a n)) := by
  intro m n
  have h : a (m+n) ≤ a m * a n := splitBound m n (0,0,0) [(0,0,0)] (by simp)
  rw [← Real.log_mul (pos m).ne' (pos n).ne']
  exact Real.log_le_log (pos _) (by exact_mod_cast h)

end TruncatedWalk

open TruncatedWalk Filter OMA.S_oeis_a249565

theorem OMA.solution : OMA.R_oeis_a249565_R1.H1 := by
  refine ⟨Real.exp sublog.lim, Real.exp_pos _, ?_⟩
  have h := sublog.tendsto_lim (by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : 0 < a n := by exact_mod_cast pos n
    have hn : 1 ≤ a n := hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity))
  have he : Tendsto (fun n => Real.exp (Real.log (a n) / n)) atTop
      (nhds (Real.exp sublog.lim)) := (Real.continuous_exp.tendsto _).comp h
  apply he.congr'
  filter_upwards with n
  change Real.exp (Real.log (a n) / n) = (a n : ℝ) ^ (1 / (n : ℝ))
  rw [Real.rpow_def_of_pos (pos n), mul_one_div]
