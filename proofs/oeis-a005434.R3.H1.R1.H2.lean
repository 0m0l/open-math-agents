import OMAReductions.R_oeis_a005434_R3_H1_R1
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A005434
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/300562 (@dzako)

/-!
Fifty initial signed window estimates from the recurrence alone.
At each length, push the sum on a fiber through the injective addition
of the least period. Its list implementation uses the same predicate
and has no repeated shifts. All finite computation is by kernel reduction.
-/

namespace BorderCounts
open Finset

abbrev Spec := Finset ℕ
abbrev Rows := ℕ → Finset Spec

def base (n : ℕ) (s : Spec) := (insert n (s.erase 0)).min' (by simp)
def addPeriod (p : ℕ) (s : Spec) := insert 0 (s.image (fun i => i+p))
def OK (b p : ℕ) (s : Spec) : Prop := b < p ∨
    (p ∈ insert b s ∧ ∀ j ∈ s, 0 < j → j < p → p-j ∉ s)
instance okDec (b p : ℕ) (s : Spec) : Decidable (OK b p s) := by
  unfold OK
  infer_instance

theorem base_bounds (s : Spec) (n : ℕ) (hn : 0 < n) :
    0 < base n s ∧ base n s ≤ n := by
  have h : base n s ∈ insert n (s.erase 0) := min'_mem _ _
  simp only [mem_insert, mem_erase] at h
  exact ⟨by omega, min'_le _ _ (by simp)⟩

def pm (r : ℕ) : ℤ := if r%2=0 then 1 else -1
def window (N m : ℕ) : ℤ := if N ≤ m+13 ∧ m+2 ≤ N then 1 else 0
def signed (N b p : ℕ) := pm (b-p) * window N (3*b+p)
def score (R : Rows) (N t : ℕ) : ℤ :=
  ∑ b ∈ range t, ∑ s ∈ R b, ∑ p ∈ insert b s, signed N b p
def volume (R : Rows) (x : ℕ) : ℤ := ∑ b ∈ range (x+1), ((R b).card : ℤ)
def cutoff (R : Rows) (N : ℕ) : ℤ :=
  min (volume R (N/8)) (volume R (N/8) / 5 + 2 * volume R (N/10))

def good (b p : ℕ) (s : List ℕ) : Bool :=
  decide (b < p) || ((p == b || s.contains p) &&
    s.all (fun j => j == 0 || decide (p ≤ j) || !(s.contains (p-j))))

def addP (p : ℕ) (s : List ℕ) := 0 :: (s.map fun i => i+p)

def fastStep (R : ℕ → List (List ℕ)) (n : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun b =>
    ((R b).filter (good b (n+1-b))).map (addP (n+1-b))

def fast : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _+1, 0 => [[]]
  | m+1, n+1 => fastStep (fast m) n

def fastScore (N u : ℕ) : ℤ :=
  ((List.range u).map fun b =>
    ((fast u b).map fun s =>
      ((b::s).map (signed N b)).sum).sum).sum

def fastVolume (x : ℕ) : ℤ :=
  ((List.range (x+1)).map fun b => ((fast 21 b).length : ℤ)).sum

def passes (N : ℕ) : Bool :=
  if N%2 = 0 then decide (min (fastVolume (N/8))
    (fastVolume (N/8)/5 + 2 * fastVolume (N/10)) ≤ fastScore N 21)
  else decide (4 * fastScore N 21 < 11 * fastVolume (N/8))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem cert : (List.range 50).all (fun i => passes (i+14)) = true := by
  decide +kernel

theorem addPeriod_inj {p : ℕ} (hp : 0 < p) : Function.Injective (addPeriod p) := by
  intro u v e
  ext i
  have t : i+p ∈ addPeriod p u ↔ i+p ∈ addPeriod p v := by rw [e]
  simpa [addPeriod,Nat.ne_of_gt hp] using t

theorem good_eq (b p : ℕ) (s : List ℕ) : good b p s = true ↔ OK b p s.toFinset := by
  simp only [good, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    OK, mem_insert, List.mem_toFinset]
  apply or_congr_right
  apply and_congr_right'
  refine forall_congr' (fun j => forall_congr' (fun _ => ?_))
  by_cases e : p-j ∈ s <;> simp [e]
  omega

theorem addP_eq (p : ℕ) (s : List ℕ) : (addP p s).toFinset = addPeriod p s.toFinset := by
  ext q
  simp [addP,addPeriod]

theorem list_range_sum (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
  rw [← List.toFinset_range]
  exact List.sum_toFinset _ List.nodup_range

theorem flat_sum {α β} (l : List α) (g : α → List β) (f : β → ℤ) :
    ((l.flatMap g).map f).sum = (l.map (fun x => ((g x).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem child_sum (L : List (List ℕ)) (b p : ℕ) (f : Spec → ℤ) :
    ((((L.filter (good b p)).map (addP p)).map fun s => f s.toFinset).sum) =
      (L.map (fun s => if OK b p s.toFinset then f (addPeriod p s.toFinset) else 0)).sum := by
  induction L with
  | nil => simp
  | cons s L ih =>
    by_cases h : good b p s = true
    · simp [h,(good_eq ..).mp h,addP_eq,← ih]
    · simp [h,mt (good_eq ..).mpr h,← ih]

theorem fast_mem {m n} (hn : n ≤ m) {s} (hs : s ∈ fast m n) :
    s.Nodup ∧ ∀ i ∈ s, i < n := by
  induction m generalizing n s with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [fast] at hs
    simp [hs]
  | succ m ih =>
    cases n with
    | zero =>
      simp [fast] at hs
      simp [hs]
    | succ n =>
      rw [fast, fastStep, List.mem_flatMap] at hs
      obtain ⟨b,hb,hs⟩ := hs
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      have := List.mem_range.mp hb
      obtain ⟨nd,lt⟩ := ih (n:=b) (by omega) (List.mem_filter.mp ht).1
      constructor
      · apply List.nodup_cons.mpr
        exact ⟨by simp only [List.mem_map,not_exists, not_and]; intros; omega,
          nd.map (fun a z e => Nat.add_right_cancel e)⟩
      · intro i hi
        simp only [addP,List.mem_cons,List.mem_map] at hi
        rcases hi with rfl | ⟨j,hj,rfl⟩
        · omega
        · have := lt j hj
          omega

def Rec (R : Rows) : Prop :=
  R 0 = {∅} ∧ ∀ b p, 0 < p → p+b ≤ 20 →
    (R (p+b)).filter (fun t => base (p+b) t = p) =
      ((R b).filter (OK b p)).image (addPeriod p)

theorem fast_correct {R : Rows} (h : Rec R) {m n : ℕ} (h1 : n ≤ m) (h2 : n ≤ 20)
    (f : Spec → ℤ) : (∑ s ∈ R n, f s) = ((fast m n).map (fun s => f s.toFinset)).sum := by
  induction m generalizing f n with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [h.1,fast]
  | succ m ih =>
    cases n with
    | zero => simp [h.1,fast]
    | succ n =>
      have key (s : Spec) (_hs : s ∈ R (n+1)) :
          n+1-base (n+1) s ∈ range (n+1) := by
        have := base_bounds s (n+1) (by omega)
        exact mem_range.mpr (by omega)
      rw [← sum_fiberwise_of_maps_to (g := fun s => n+1-base (n+1) s) key,
        fast, fastStep, flat_sum, ← list_range_sum]
      apply sum_congr rfl
      intro b hb
      have := mem_range.mp hb
      let p := n+1-b
      have hp : 0 < p := by unfold p; omega
      have he : p+b=n+1 := by unfold p; omega
      have hx : (R (n+1)).filter (fun s => n+1-base (n+1) s = b) =
          ((R b).filter (OK b p)).image (addPeriod p) := by
        have e := h.2 b p hp (by omega)
        rw [he] at e
        refine Eq.trans (filter_congr ?_) e
        intro s hs
        have := base_bounds s (n+1) (by omega)
        unfold p
        omega
      rw [hx, sum_image (addPeriod_inj hp).injOn, sum_filter, child_sum, ih (n:=b) (by omega) (by omega)]

theorem fast_volume {R : Rows} (h : Rec R) (x : ℕ) (hx : x ≤ 20) :
    volume R x = fastVolume x := by
  unfold volume fastVolume
  rw [← list_range_sum]
  apply sum_congr rfl
  intro b hb
  have := mem_range.mp hb
  have e := fast_correct h (m:=21) (n:=b) (by omega) (by omega) (fun _ => 1)
  simpa using e

theorem fast_score {R : Rows} (h : Rec R) (N : ℕ) : score R N 21 = fastScore N 21 := by
  unfold score fastScore
  rw [← list_range_sum]
  apply sum_congr rfl
  intro b hb
  have := mem_range.mp hb
  rw [fast_correct h (m:=21) (by omega) (by omega)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  obtain ⟨hd,hr⟩ := fast_mem (by omega : b ≤ 21) hs
  have hn : (b::s).Nodup := List.nodup_cons.mpr ⟨fun h => (hr b h).false, hd⟩
  simpa only [List.toFinset_cons] using List.sum_toFinset (signed N b) hn

theorem initial {R : Rows} (h : Rec R) (N : ℕ) (lo : 14 ≤ N) (hi : N < 64) :
    if N%2 = 0 then cutoff R N ≤ score R N 21 else 4 * score R N 21 < 11 * volume R (N/8) := by
  have e := List.all_eq_true.mp cert (N-14) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at e
  unfold cutoff
  rw [fast_score h, fast_volume h _ (by omega), fast_volume h _ (by omega)]
  by_cases z : N%2 = 0 <;> simpa [passes,z] using e

end BorderCounts

theorem OMA.solution : OMA.R_oeis_a005434_R3_H1_R1.H2 := by
  intro R h N lo hi
  exact BorderCounts.initial h N lo hi
