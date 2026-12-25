import OMAStatements.S_best_fit_random_order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Abel

/-!
# Best Fit in random order has asymptotic ratio at most 1.49

Problem after Kenyon (1996). We use the splitting idea and the
large, medium, small and tiny classes of the Best Fit literature,
including Hebbar, Khan and Sreenivas (arXiv:2401.04714).
Formal statement by @thatoneguy006. Proof by @brownjasonlee with Codex.

* Offline. In any feasible packing with close to three credits per
  bin, a single size threshold exposes many compatible arrivals.
* Steps. Track the unique bin at most half full and a reserve for
  loads that can accept an item at the threshold. Crossing a
  threshold can consume the reserve only under Best Fit's constraint.
* Prob. Predictable sampling in a random permutation is controlled
  on every subinterval by a clipped-sum potential. This applies even
  to an interval whose endpoints depend on the complete packing.
* Cut, Rates, Middle and Endgame. Split at the last tiny placement
  on a low load, then the last small miss. The resulting deterministic
  bound is 1.4895 m plus a controlled fluctuation.
* Costs and Combine. Average over the exact insertion permutations
  with multiplicity. The final absolute constant is deliberately loose.
-/

/-! ## Common -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

def tot (w : ℕ → ℝ) (L : List ℕ) : ℝ := (L.map w).sum

def acc (f : List ℕ → ℝ) (w : ℕ → ℝ) (pre : List ℕ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => f pre * w x + acc f w (pre ++ [x]) xs

def vol (c x : ℕ) : ℝ := (x : ℝ) / c
def big (c x : ℕ) : ℝ := if c < 2*x then 1 else 0
def reg (c x : ℕ) : ℝ := if c < 4*x ∧ 2*x ≤ c then 1 else 0
def small (c x : ℕ) : ℝ := if c < 4*x ∧ 3*x ≤ c then 1 else 0
def med (c x : ℕ) : ℝ := if c < 3*x ∧ 2*x ≤ c then 1 else 0
def low (c q x : ℕ) : ℝ := if c < 4*x ∧ x ≤ q then 1 else 0
def lowM (c q x : ℕ) : ℝ := if c < 3*x ∧ x ≤ q then 1 else 0
def elig (c q x : ℕ) : ℝ := if c < 2*x ∧ x+q ≤ c then 1 else 0
def pairOK (c q x : ℕ) : ℝ := if c < 4*x ∧ 2*x+q ≤ c then 1 else 0

structure Profile (c : ℕ) (m : ℝ) (L : List ℕ) : Prop where
  volume : tot (vol c) L ≤ m
  credit : 2*tot (big c) L + tot (reg c) L ≤ 3*m
  first : 0 < m → 2.979*m ≤ 2*tot (big c) L + tot (reg c) L →
    ∃ q : ℕ, c < 4*q ∧ 2*q ≤ c ∧ 0.15*m ≤ tot (low c q) L ∧
      (0.15*m ≤ tot (elig c q) L ∨ 1.02*m ≤ tot (pairOK c q) L)
  last : 0 < m → 2.979*m ≤ 2*tot (big c) L + tot (reg c) L → tot (small c) L < 0.021*m →
    0.958*m ≤ tot (big c) L ∧ 0.958*m ≤ tot (med c) L ∧
    ∃ q : ℕ, c < 3*q ∧ 2*q ≤ c ∧ 0.096*m ≤ tot (lowM c q) L ∧ 0.862*m ≤ tot (elig c q) L

@[simp] theorem tot_nil (w : ℕ → ℝ) : tot w [] = 0 := rfl
@[simp] theorem tot_cons (w : ℕ → ℝ) (a : ℕ) (l : List ℕ) :
    tot w (a :: l) = w a + tot w l := by simp [tot]
@[simp] theorem tot_append (w : ℕ → ℝ) (l r : List ℕ) :
    tot w (l ++ r) = tot w l + tot w r := by simp [tot]
theorem tot_perm {l r : List ℕ} (h : l.Perm r) (w : ℕ → ℝ) :
    tot w l = tot w r := (h.map w).sum_eq

end BF
end
end

/-! ## Offline -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

/- Aggregate exactly the bins with one large and one regular item into p.
A deficit of one credit unit pays for a whole exceptional bin. -/
private def offScore (c : ℕ) (L : List ℕ) : ℝ := 2*tot (big c) L + tot (reg c) L

private structure OffCount (c : ℕ) (L : List ℕ) (m p : ℝ) : Prop where
  cap : offScore c L ≤ 3*m
  regCt : offScore c L ≤ 2*m + tot (reg c) L
  bigCt : offScore c L ≤ 2*m + tot (small c) L + tot (big c) L
  medCt : offScore c L ≤ 2*m + tot (small c) L + tot (med c) L
  opp : ∀ q : ℕ, 0 < q → offScore c L ≤
    2*m + tot (small c) L + tot (lowM c (q-1)) L + tot (elig c q) L
  pairs : ∀ q : ℕ, 0 < q → p ≤ tot (low c (q-1)) L + tot (elig c q) L
  triples : ∀ q : ℕ, 0 < q →
    2*(offScore c L - 2*m) ≤ 2*p + 2*tot (low c (q-1)) L + tot (pairOK c q) L

private theorem offNN (L : List ℕ) (w : ℕ → ℝ) (h : ∀ x, 0 ≤ w x) : 0 ≤ tot w L := by
  induction L with
  | nil => simp
  | cons x L ih => rw [tot_cons]; exact add_nonneg (h x) ih

private theorem offWeak (c : ℕ) (L : List ℕ) (hw : offScore c L ≤ 2) : OffCount c L 1 0 := by
  have hb := offNN L (big c) (by intro x; unfold big; split <;> norm_num)
  have hr := offNN L (reg c) (by intro x; unfold reg; split <;> norm_num)
  have hs := offNN L (small c) (by intro x; unfold small; split <;> norm_num)
  have hm := offNN L (med c) (by intro x; unfold med; split <;> norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro q _
    have hm' := offNN L (lowM c (q-1)) (by intro x; unfold lowM; split <;> norm_num)
    have he := offNN L (elig c q) (by intro x; unfold elig; split <;> norm_num)
    linarith
  · intro q _
    exact add_nonneg (offNN L _ (by intro x; unfold low; split <;> norm_num))
      (offNN L _ (by intro x; unfold elig; split <;> norm_num))
  · intro q _
    have hl := offNN L (low c (q-1)) (by intro x; unfold low; split <;> norm_num)
    have hp := offNN L (pairOK c q) (by intro x; unfold pairOK; split <;> norm_num)
    linarith

private theorem offPair {c x y : ℕ} (hx : c < 4*x) (hy : c < 2*y)
    (hxy : x+y ≤ c) : OffCount c [x,y] 1 1 := by
  have h2 : 2*x ≤ c := by omega
  have e : offScore c [x,y] = 3 := by
    norm_num [offScore, big, reg, hx, hy, not_lt.mpr h2, h2, not_le.mpr hy]
  have f : tot (big c) [x,y] = 1 := by simp [big, hy, not_lt.mpr h2]
  have g : tot (reg c) [x,y] = 1 := by simp [reg, hx, h2, not_le.mpr hy]
  have hs := offNN [x,y] (small c) (by intro x; unfold small; split <;> norm_num)
  refine ⟨by rw [e]; norm_num, by rw [e,g]; norm_num,
    by linarith only [e,f,hs], ?_, ?_, ?_, ?_⟩
  · have hm := offNN [x,y] (med c) (by intro x; unfold med; split <;> norm_num)
    by_cases h : 3*x ≤ c
    · have s : 1 ≤ tot (small c) [x,y] := by
        simp [small, hx, h]; split <;> norm_num
      linarith only [e,s,hm]
    · have m : 1 ≤ tot (med c) [x,y] := by
        simp [med, lt_of_not_ge h, h2]; split <;> norm_num
      linarith only [e,m,hs]
  · intro q hq
    rw [e]
    simp only [tot_cons, tot_nil, small, lowM, elig]
    split_ifs <;> first | omega | norm_num
  · intro q hq
    simp only [tot_cons, tot_nil, low, elig]
    split_ifs <;> first | omega | norm_num
  · intro q _
    have hl := offNN [x,y] (low c (q-1)) (by intro x; unfold low; split <;> norm_num)
    have hp := offNN [x,y] (pairOK c q) (by intro x; unfold pairOK; split <;> norm_num)
    linarith only [e,hl,hp]

private theorem offTriple {c x y z : ℕ} (hx : c < 4*x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hsum : x+y+z ≤ c) : OffCount c [x,y,z] 1 0 := by
  have hy : c < 4*y := by omega
  have hz : c < 4*z := by omega
  have x2 : 2*x ≤ c := by omega
  have y2 : 2*y ≤ c := by omega
  have z2 : 2*z ≤ c := by omega
  have x3 : 3*x ≤ c := by omega
  have e : offScore c [x,y,z] = 3 := by
    norm_num [offScore, big, reg, hx, hy, hz, x2, y2, z2, not_lt.mpr x2,
      not_lt.mpr y2, not_lt.mpr z2]
  have g : tot (reg c) [x,y,z] = 3 := by norm_num [reg, hx, hy, hz, x2, y2, z2]
  have hs : 1 ≤ tot (small c) [x,y,z] := by
    have yy := offNN [y,z] (small c) (by intro x; unfold small; split <;> norm_num)
    rw [tot_cons, show small c x = 1 from if_pos ⟨hx,x3⟩]
    exact le_add_of_nonneg_right yy
  have hb := offNN [x,y,z] (big c) (by intro x; unfold big; split <;> norm_num)
  have hm := offNN [x,y,z] (med c) (by intro x; unfold med; split <;> norm_num)
  refine ⟨by rw [e]; norm_num, by rw [e,g]; norm_num,
    by linarith only [e,hs,hb], by linarith only [e,hs,hm], ?_, ?_, ?_⟩
  · intro q _
    have hm' := offNN [x,y,z] (lowM c (q-1)) (by intro x; unfold lowM; split <;> norm_num)
    have he := offNN [x,y,z] (elig c q) (by intro x; unfold elig; split <;> norm_num)
    linarith only [e,hs,hm',he]
  · intro q _
    exact add_nonneg (offNN [x,y,z] _ (by intro x; unfold low; split <;> norm_num))
      (offNN [x,y,z] _ (by intro x; unfold elig; split <;> norm_num))
  · intro q hq
    have hl := offNN [x,y,z] (low c (q-1)) (by intro x; unfold low; split <;> norm_num)
    have hp := offNN [x,y,z] (pairOK c q) (by intro x; unfold pairOK; split <;> norm_num)
    by_cases t : x < q
    · have t1 : 1 ≤ tot (low c (q-1)) [x,y,z] := by
        rw [tot_cons, show low c (q-1) x = 1 from if_pos ⟨hx,by omega⟩]
        exact le_add_of_nonneg_right (offNN _ _ (by intro x; unfold low; split <;> norm_num))
      linarith only [t1,e,hp]
    · have t2 : 2 ≤ tot (pairOK c q) [x,y,z] := by
        rw [tot_cons,tot_cons,show pairOK c q x = 1 from if_pos ⟨hx,by omega⟩,
          show pairOK c q y = 1 from if_pos ⟨hy,by omega⟩]
        linarith only [offNN [z] (pairOK c q) (by intro x; unfold pairOK; split <;> norm_num)]
      linarith only [t2,e,hl]

private theorem offSorted (c : ℕ) (A : List ℕ) (h : A.sum ≤ c)
    (hx : ∀ x ∈ A, c < 4*x) (hp : A.Pairwise (· ≤ ·)) : ∃ p : ℝ, OffCount c A 1 p := by
  match A with
  | [] => exact ⟨0, offWeak _ _ (by norm_num [offScore])⟩
  | [x] =>
    exact ⟨0, offWeak _ _ (by
      simp only [offScore, tot_cons, tot_nil, big, reg]
      split_ifs <;> first | omega | norm_num)⟩
  | [x,y] =>
    simp only [List.sum_cons,List.sum_nil,add_zero] at h
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (by simp)
    by_cases hy : c < 2*y
    · exact ⟨1, offPair (hx x (by simp)) hy h⟩
    · have x2 : 2*x ≤ c := by omega
      have y2 : 2*y ≤ c := by omega
      exact ⟨0, offWeak _ _ (by
        norm_num [offScore, big, reg, hx x (by simp), hx y (by simp), x2, y2, not_lt.mpr x2, hy])⟩
  | [x,y,z] =>
    simp only [List.sum_cons,List.sum_nil,add_zero] at h
    have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (by simp)
    have hyz : y ≤ z := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 z (by simp)
    exact ⟨0, offTriple (hx x (by simp)) hxy hyz (by omega)⟩
  | x::y::z::t::R =>
    have x1 := hx x (by simp)
    have y1 := hx y (by simp)
    have z1 := hx z (by simp)
    have t1 := hx t (by simp)
    simp only [List.sum_cons] at h
    omega

private theorem offCongr {c : ℕ} {A B : List ℕ} {m p : ℝ}
    (h : OffCount c A m p)
    (e : ∀ w : ℕ → ℝ, (∀ x, 4*x ≤ c → w x = 0) → tot w B = tot w A) :
    OffCount c B m p := by
  have eb := e (big c) (by intro x hx; unfold big; split <;> first | rfl | omega)
  have er := e (reg c) (by intro x hx; unfold reg; split <;> first | rfl | omega)
  have es := e (small c) (by intro x hx; unfold small; split <;> first | rfl | omega)
  have em := e (med c) (by intro x hx; unfold med; split <;> first | rfl | omega)
  have ec : offScore c B = offScore c A := by simp only [offScore, eb,er]
  have el (q) := e (low c q) (by intro x hx; unfold low; split <;> first | rfl | omega)
  have eo (q) := e (lowM c q) (by intro x hx; unfold lowM; split <;> first | rfl | omega)
  have ee (q) := e (elig c q) (by intro x hx; unfold elig; split <;> first | rfl | omega)
  have ep (q) := e (pairOK c q) (by intro x hx; unfold pairOK; split <;> first | rfl | omega)
  constructor
  · rw [ec]; exact h.cap
  · rw [ec,er]; exact h.regCt
  · rw [ec,es,eb]; exact h.bigCt
  · rw [ec,es,em]; exact h.medCt
  · intro q hq; rw [ec,es,eo,ee]; exact h.opp q hq
  · intro q hq; rw [el,ee]; exact h.pairs q hq
  · intro q hq; rw [ec,el,ep]; exact h.triples q hq

private theorem offBin (c : ℕ) (B : List ℕ) (h : B.sum ≤ c) :
    ∃ p : ℝ, OffCount c B 1 p := by
  let F := B.filter fun x => decide (c < 4*x)
  let cmp := fun a b : ℕ => decide (a ≤ b)
  let A := F.mergeSort cmp
  have permA : A.Perm F := List.mergeSort_perm F cmp
  have sing : F.Sublist B := List.filter_sublist
  have sumA : A.sum ≤ c :=
    permA.sum_eq.trans_le ((sing.sum_le_sum (by intros; omega)).trans h)
  have huge : ∀ x ∈ A, c < 4*x := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (permA.mem_iff.mp hx)).2
  have order : A.Pairwise (· ≤ ·) := by
    have ord := List.pairwise_mergeSort (le := cmp)
      (by intro a b c; simp [cmp]; omega) (by intro a b; simp [cmp]; omega) F
    simpa [A,cmp] using ord
  obtain ⟨p,hp⟩ := offSorted c A sumA huge order
  refine ⟨p, offCongr hp ?_⟩
  intro w hw
  rw [tot_perm permA]
  dsimp [F]
  clear F A permA hp order huge sumA sing
  induction B with
  | nil => simp
  | cons x B ih =>
    simp only [List.sum_cons] at h
    have hB : B.sum ≤ c := by omega
    by_cases hi : c < 4*x
    · simp [hi, ih hB]
    · simp [hi, hw x (le_of_not_gt hi), ih hB]

private theorem offAppend {c : ℕ} {A B : List ℕ} {m p n t : ℝ}
    (ha : OffCount c A m p) (hb : OffCount c B n t) :
    OffCount c (A ++ B) (m+n) (p+t) := by
  have add : offScore c (A ++ B) = offScore c A + offScore c B := by
    simp only [offScore,tot_append]
    ring
  constructor
  · rw [add]; linarith only [ha.cap,hb.cap]
  · rw [add,tot_append]; linarith only [ha.regCt,hb.regCt]
  · simp only [add,tot_append]; linarith only [ha.bigCt,hb.bigCt]
  · simp only [add,tot_append]; linarith only [ha.medCt,hb.medCt]
  · intro q hq
    simp only [add, tot_append]
    linarith only [ha.opp q hq,hb.opp q hq]
  · intro q hq
    simp only [tot_append]
    linarith only [ha.pairs q hq,hb.pairs q hq]
  · intro q hq
    simp only [add, tot_append]
    linarith only [ha.triples q hq,hb.triples q hq]

private theorem offPacking (c : ℕ) (P : List (List ℕ)) (h : ∀ B ∈ P, B.sum ≤ c) :
    P.flatten.sum ≤ P.length*c ∧ ∃ p : ℝ, OffCount c P.flatten (P.length : ℝ) p := by
  induction P with
  | nil =>
    refine ⟨by simp, 0, ?_⟩
    constructor <;> simp [offScore]
  | cons B P ih =>
    have hb := h B (by simp)
    obtain ⟨hP, p, hp⟩ := ih (by intro C hC; exact h C (by simp [hC]))
    obtain ⟨t,ht⟩ := offBin c B hb
    refine ⟨?_, t+p, ?_⟩
    · simp only [List.flatten_cons,List.sum_append,List.length_cons,Nat.succ_mul]
      omega
    · simpa only [List.flatten_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_comm (1:ℝ)] using offAppend ht hp

/- Choose the first integral threshold at which the required mass is reached.
Using its predecessor in the offline inequalities handles arbitrary ties. -/
private theorem offQuantile (c k : ℕ) (L : List ℕ) (low' : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) (hc : ∀ q x, low' q x = if c < k*x ∧ x ≤ q then 1 else 0)
    (hw : ∀ x, w x = if c < k*x ∧ 2*x ≤ c then 1 else 0)
    (r : ℝ) (hr : 0 < r) (ht : r ≤ tot w L) :
    ∃ q : ℕ, 0 < q ∧ c < k*q ∧ 2*q ≤ c ∧
      r ≤ tot (low' q) L ∧ tot (low' (q-1)) L < r := by
  classical
  have up : low' (c/2) = w := by
    funext x
    rw [hw,hc]
    split_ifs <;> first | rfl | omega
  have ht' : r ≤ tot (low' (c/2)) L := by rw [up]; exact ht
  have ex : ∃ q, r ≤ tot (low' q) L := ⟨c/2,ht'⟩
  let q := Nat.find ex
  have qle : q ≤ c/2 := Nat.find_min' ex ht'
  have qge : r ≤ tot (low' q) L := Nat.find_spec ex
  have hgt : c < k*q := by
    by_contra! h
    have z : ∀ x, low' q x = 0 := by
      intro x
      rw [hc]
      exact if_neg (fun hh => (not_lt_of_ge ((Nat.mul_le_mul_left k hh.2).trans h)) hh.1)
    have zero : ∀ l : List ℕ, tot (low' q) l = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih => simp [z, ih]
    linarith only [qge,zero L,hr]
  have hq : 0 < q := by
    by_contra! h
    have : q = 0 := by omega
    simp [this] at hgt
  exact ⟨q,hq,hgt,by omega,qge, lt_of_not_ge (Nat.find_min ex (show q-1 < q by omega))⟩

private theorem offVolume (c : ℕ) (L : List ℕ) :
    tot (vol c) L = (L.sum : ℝ) / c := by
  induction L with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, tot_cons, ih, Nat.cast_add, add_div, vol]

theorem offline (c m : ℕ) (L : List ℕ) (hc : 0 < c) (_hx : ∀ x ∈ L, 0 < x ∧ x ≤ c)
    (hp : Fits c m L) : Profile c m L := by
  obtain ⟨P,hl,hperm,hP⟩ := hp
  obtain ⟨hu,p,hcnt⟩ := offPacking c P hP
  rw [hl] at hu hcnt
  have H : OffCount c L (m : ℝ) p :=
    offCongr hcnt (fun w _ => (tot_perm hperm w).symm)
  refine ⟨?_, H.cap, ?_, ?_⟩
  · rw [offVolume, div_le_iff₀ (show 0 < (c : ℝ) by positivity), ← Nat.cast_mul, ← hperm.sum_eq]
    exact_mod_cast hu
  · intro hm hk
    change 2.979*(m : ℝ) ≤ offScore c L at hk
    have hr : 0.15*(m : ℝ) ≤ tot (reg c) L := by linarith only [hk,H.regCt,hm]
    obtain ⟨q,hq,h4,h2,hlo,hprev⟩ :=
      offQuantile c 4 L (low c) (reg c) (by intros; rfl) (by intros; rfl)
        (0.15*m) (by positivity) hr
    refine ⟨q,h4,h2,hlo,?_⟩
    by_cases he : 0.15*(m : ℝ) ≤ tot (elig c q) L
    · exact .inl he
    · right
      linarith only [hk,hm,he,hprev,H.pairs q hq,H.triples q hq]
  · intro hm hk hs
    change 2.979*(m : ℝ) ≤ offScore c L at hk
    have hb : 0.958*(m : ℝ) ≤ tot (big c) L := by linarith only [hk,hs,H.bigCt]
    have hmed : 0.958*(m : ℝ) ≤ tot (med c) L := by linarith only [hk,hs,H.medCt]
    have ht : 0.096*(m : ℝ) ≤ tot (med c) L := by linarith only [hm,hmed]
    obtain ⟨q,hq,h3,h2,hlo,hprev⟩ :=
      offQuantile c 3 L (lowM c) (med c) (by intros; rfl) (by intros; rfl)
        (0.096*m) (by positivity) ht
    refine ⟨hb,hmed,q,h3,h2,hlo,?_⟩
    linarith only [hk,hs,hprev,H.opp q hq]

end BF
end
end

/-! ## StepsBase -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

def run (c : ℕ) (pre : List ℕ) := pre.foldl (bfStep c) []
def pendingWt (c b : ℕ) : ℝ := if 2*b ≤ c then 1 else 0
def hot (c b : ℕ) : ℝ := if 3*c < 4*b then 1 else 0
def pend (c : ℕ) (pre : List ℕ) : ℝ := tot (pendingWt c) (run c pre)
def empty (c : ℕ) (pre : List ℕ) : ℝ := 1 - pend c pre
def pendP (c q : ℕ) (pre : List ℕ) : ℝ := tot (pairOK c q) (run c pre)
def high (c : ℕ) (pre : List ℕ) : ℝ := tot (hot c) (run c pre)
def bins (c : ℕ) (pre : List ℕ) : ℝ := (run c pre).length

def score (c : ℕ) (pre : List ℕ) (x : ℕ) : ℝ :=
  2*big c x + reg c x - 2*(bins c (pre ++ [x]) - bins c pre) +
  (pend c (pre ++ [x]) - pend c pre)

def scores (c : ℕ) (pre : List ℕ) : List ℕ → ℝ
  | [] => 0
  | x :: xs => score c pre x + scores c (pre ++ [x]) xs

def EndQ (c q : ℕ) (pre : List ℕ) : Prop :=
  ∀ b ∈ run c pre, 2*b ≤ c ∨ c < b+q

def shield (c : ℕ) (pre : List ℕ) (x : ℕ) : Prop :=
  c < 4*x ∨ ∃ b ∈ run c pre, c < 2*b ∧ b+x ≤ c

def Safe (c : ℕ) (pre : List ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => shield c pre x ∧ Safe c (pre ++ [x]) xs

def mid (c : ℕ) (pre : List ℕ) (x : ℕ) : Prop :=
  small c x = 1 ∧ score c pre x = 0

def Open75 (c : ℕ) (pre : List ℕ) : Prop :=
  ((run c pre).filter (fun b => 4*b ≤ 3*c)).length ≤ 1

def Open67 (c : ℕ) (pre : List ℕ) : Prop :=
  ((run c pre).filter (fun b => 3*b ≤ 2*c)).length ≤ 1

end BF
end
end

/-! ## StepsCore -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

variable {c q x : ℕ} {p l : List ℕ}

theorem run_cons (c : ℕ) (p : List ℕ) (x : ℕ) :
    run c (p ++ [x]) = bfStep c (run c p) x := by
  simp [run, List.foldl_append]

inductive BFMove (c : ℕ) (p : List ℕ) (x : ℕ) : Prop where
  | fresh (h : ∀ a ∈ run c p, c < a+x) (h' : run c (p ++ [x]) = x :: run c p)
  | add (b : ℕ) (r : List ℕ) (h : (run c p).Perm (b :: r)) (hf : b+x ≤ c)
      (hm : ∀ a ∈ r, a ≤ b ∨ c < a+x) (h' : run c (p ++ [x]) = (b+x) :: r)

theorem bfMove (c : ℕ) (p : List ℕ) (x : ℕ) : BFMove c p x := by
  cases hm : ((run c p).filter (fun b => b+x ≤ c)).max? with
  | none =>
    refine .fresh ?_ (by rw [run_cons]; simp [bfStep, hm])
    intro a ha
    have h := List.filter_eq_nil_iff.mp (List.max?_eq_none_iff.mp hm) a ha
    simpa using h
  | some b =>
    have h := List.max?_eq_some_iff.mp hm
    obtain ⟨hb, hc⟩ := List.mem_filter.mp h.1
    refine .add b _ (List.perm_cons_erase hb) (of_decide_eq_true hc) ?_
      (by rw [run_cons]; simp [bfStep, hm])
    intro a ha
    by_cases hf : a+x ≤ c
    · exact .inl (h.2 a (List.mem_filter.mpr
        ⟨List.erase_subset ha, decide_eq_true hf⟩))
    exact .inr (by omega)

lemma noShieldFresh {c x : ℕ} {p : List ℕ} (hs : shield c p x)
    (hf : ∀ a ∈ run c p, c < a+x) : c < 4*x := by
  rcases hs with hs|⟨b,hb,_,hw⟩
  · exact hs
  exact False.elim ((hf b hb).not_ge hw)

lemma noShieldAdd {b : ℕ} {r : List ℕ} (hs : shield c p x)
    (h : (run c p).Perm (b::r)) (hm : ∀ a ∈ r, a ≤ b ∨ c < a+x) :
    c < 4*x ∨ c < 2*b := by
  rcases hs with hs|⟨a,ha,hw,hf⟩
  · exact .inl hs
  right
  rcases List.mem_cons.mp (h.mem_iff.mp ha) with h' | h'
  · omega
  specialize hm a h'
  omega

lemma tot_nonneg' {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (p : List ℕ) :
    0 ≤ tot f p := by
  induction p with
  | nil => simp
  | cons a p ih => rw [tot_cons]; exact add_nonneg (hf a) ih

lemma tot_mono' {f g : ℕ → ℝ} (h : ∀ x, f x ≤ g x) (p : List ℕ) :
    tot f p ≤ tot g p := by
  induction p with
  | nil => simp
  | cons a p ih => rw [tot_cons, tot_cons]; exact add_le_add (h a) ih

lemma tot_zero' {f : ℕ → ℝ} {r : List ℕ} (hf : ∀ a ∈ r, f a = 0) :
    tot f r = 0 := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [tot_cons, hf a List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem a hy)), add_zero]

lemma freshPend {r : List ℕ} (hf : ∀ a ∈ r, c < a+x) (hx : 2*x ≤ c) :
    tot (pendingWt c) r = 0 := by
  apply tot_zero'
  intro a ha
  exact if_neg (by have := hf a ha; omega)

theorem pendBounds (c : ℕ) (p : List ℕ) : 0 ≤ pend c p ∧ pend c p ≤ 1 := by
  constructor
  · exact tot_nonneg' (fun b => by unfold pendingWt; split <;> norm_num) _
  induction p using List.reverseRecOn with
  | nil => simp [pend, run]
  | append_singleton p x ih =>
    unfold pend at *
    cases bfMove c p x with
    | fresh hf hn =>
      rw [hn, tot_cons]
      by_cases hx : 2*x ≤ c
      · rw [freshPend hf hx]; simp [pendingWt, hx]
      simpa [pendingWt, hx] using ih
    | add b r hp _ _ hn =>
      rw [tot_perm hp, tot_cons] at ih
      rw [hn, tot_cons]
      refine le_trans (add_le_add_left ?_ _) ih
      unfold pendingWt
      split_ifs <;> first | norm_num1; done | omega

theorem pendPBounds (c q : ℕ) (p : List ℕ) : 0 ≤ pendP c q p ∧ pendP c q p ≤ 1 := by
  constructor
  · exact tot_nonneg' (fun b => by unfold pairOK; split <;> norm_num) _
  refine le_trans (tot_mono' ?_ _) (pendBounds c p).2
  intro b
  unfold pairOK pendingWt
  split_ifs <;> first | norm_num1; done | omega

lemma noPendingRest {b : ℕ} {r : List ℕ} (h : (run c p).Perm (b::r)) (hb : 2*b ≤ c) :
    tot (pendingWt c) r = 0 ∧ ∀ q, tot (pairOK c q) r = 0 := by
  have hh := (pendBounds c p).2
  rw [pend, tot_perm h, tot_cons, pendingWt, if_pos hb] at hh
  have hnn : 0 ≤ tot (pendingWt c) r :=
    tot_nonneg' (fun a => by unfold pendingWt; split <;> norm_num) _
  have hz : tot (pendingWt c) r = 0 := by linarith
  refine ⟨hz, fun q => le_antisymm ?_ (tot_nonneg' (fun a => by unfold pairOK; split <;> norm_num) _)⟩
  rw [← hz]
  apply tot_mono'
  intro a
  unfold pairOK pendingWt
  split_ifs <;> first | norm_num1; done | omega

theorem hotMono (c : ℕ) (p l : List ℕ) : high c p ≤ high c (p ++ l) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [← List.append_assoc]
    apply le_trans ih
    unfold high
    cases bfMove c (p ++ l) x with
    | fresh _ hn =>
      rw [hn, tot_cons]
      exact le_add_of_nonneg_left (by unfold hot; split <;> norm_num)
    | add b r hp _ _ hn =>
      rw [hn, tot_perm hp, tot_cons, tot_cons]
      gcongr
      unfold hot
      split_ifs <;> first | norm_num1; done | omega
end BF
end
end

/-! ## StepsScore -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF
variable {c q x b : ℕ} {p r l : List ℕ}

lemma scoreFresh (h : run c (p ++ [x]) = x :: run c p) :
    score c p x = 2 * big c x + reg c x - 2 + pendingWt c x := by
  unfold score bins pend
  rw [h, tot_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
  ring

lemma scoreAdd (hp : (run c p).Perm (b::r)) (h : run c (p ++ [x]) = (b+x) :: r) :
    score c p x = 2 * big c x + reg c x + pendingWt c (b+x) - pendingWt c b := by
  unfold score bins pend
  rw [h, tot_perm hp, hp.length_eq, tot_cons, tot_cons, List.length_cons, List.length_cons]
  ring

theorem scoreBounds (hs : shield c p x) : score c p x = 0 ∨ score c p x = 1 := by
  cases bfMove c p x with
  | fresh hf hn =>
    have hx := noShieldFresh hs hf
    rw [scoreFresh hn]
    unfold big reg pendingWt
    split_ifs <;> first | norm_num; done | omega
  | add b r hp hf hm hn =>
    have hx := noShieldAdd hs hp hm
    rw [scoreAdd hp hn]
    unfold big reg pendingWt
    split_ifs <;> first | norm_num; done | omega

theorem scoreMiss (hq : 2*q ≤ c) (hr : reg c x = 1) (hx : x ≤ q)
    (hm : score c p x = 0) : EndQ c q p := by
  intro a ha
  by_contra! bad
  cases bfMove c p x with
  | fresh hf _ => have := hf a ha; omega
  | add b r hp hf hb hn =>
    have hab : a ≤ b := by
      rcases List.mem_cons.mp (hp.mem_iff.mp ha) with he | he
      · omega
      have := hb a he
      omega
    rw [scoreAdd hp hn, hr, big, if_neg (by omega), pendingWt, if_neg (by omega),
      pendingWt, if_neg (by omega)] at hm
    norm_num at hm

lemma alreadyHigh {p : List ℕ} {d : ℕ → Bool}
    (ha : ∀ a ∈ p, ¬ d a = true) (b : ℕ) : ((b::p).filter d).length ≤ 1 := by
  simp only [List.filter_cons, List.filter_eq_nil_iff.mpr ha]
  split <;> simp

theorem t0Open (h : ¬ shield c p x) : Open75 c (p ++ [x]) := by
  unfold shield at h
  push Not at h
  have hfull : ∀ a ∈ run c p, 2*a ≤ c ∨ 3*c < 4*a := by
    intro a ha
    have := h.2 a ha
    omega
  unfold Open75
  cases bfMove c p x with
  | fresh hf hn =>
    rw [hn]
    refine alreadyHigh ?_ x
    intro a ha
    simp only [decide_eq_true_eq]
    have := hf a ha
    omega
  | add b r hp hf hm hn =>
    rw [hn]
    refine alreadyHigh ?_ _
    intro a ha
    simp only [decide_eq_true_eq]
    have ha' := hp.mem_iff.mpr (List.mem_cons_of_mem b ha)
    have hb : 2*b ≤ c := by
      have := h.2 b (hp.mem_iff.mpr List.mem_cons_self)
      omega
    have hb' := (noPendingRest hp hb).1
    have hno : c < 2*a := by
      by_contra! hs
      rw [tot_perm (List.perm_cons_erase ha), tot_cons, pendingWt, if_pos hs] at hb'
      have hnn : 0 ≤ tot (pendingWt c) (r.erase a) :=
        tot_nonneg' (fun y => by unfold pendingWt; split <;> norm_num) _
      linarith
    have := hfull a ha'
    omega

theorem t1Open (h : mid c p x) : Open67 c (p ++ [x]) := by
  obtain ⟨hx, hs⟩ := h
  have hh : c < 4*x ∧ 3*x ≤ c := by simpa [small] using hx
  have he := scoreMiss (q := x) (by omega) (by simp [reg, hh.1, show 2*x ≤ c by omega])
    le_rfl hs
  unfold Open67
  cases bfMove c p x with
  | fresh hf hn =>
    rw [hn]
    refine alreadyHigh ?_ x
    intro a ha
    simp only [decide_eq_true_eq]
    have := hf a ha
    omega
  | add b r hp hf hm hn =>
    rw [hn]
    refine alreadyHigh ?_ _
    intro a ha
    simp only [decide_eq_true_eq]
    have hb := he b (hp.mem_iff.mpr List.mem_cons_self)
    have hb' := (noPendingRest hp (by omega)).1
    have hno : c < 2*a := by
      by_contra! ht
      rw [tot_perm (List.perm_cons_erase ha), tot_cons, pendingWt, if_pos ht] at hb'
      have hnn : 0 ≤ tot (pendingWt c) (r.erase a) :=
        tot_nonneg' (fun y => by unfold pendingWt; split <;> norm_num) _
      linarith
    have := he a (hp.mem_iff.mpr (List.mem_cons_of_mem b ha))
    omega

theorem scoresEq (c : ℕ) (p l : List ℕ) :
    2*(bins c (p ++ l) - bins c p) =
      2*tot (big c) l + tot (reg c) l - scores c p l + pend c (p ++ l) - pend c p := by
  induction l generalizing p with
  | nil => simp [scores]
  | cons x l ih =>
    specialize ih (p ++ [x])
    rw [List.append_assoc, List.singleton_append] at ih
    rw [tot_cons, tot_cons, scores, score]
    linarith
end BF
end
end

/-! ## StepsCount -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF
variable {c q x : ℕ} {p l : List ℕ}

lemma noPendingP {r : List ℕ} (h : tot (pendingWt c) r = 0) (q : ℕ) :
    tot (pairOK c q) r = 0 := by
  refine le_antisymm ?_ (tot_nonneg' (fun b => by unfold pairOK; split <;> norm_num) _)
  rw [← h]
  apply tot_mono'
  intro a
  unfold pairOK pendingWt
  split_ifs <;> first | norm_num1; done | omega

private lemma emptyStep (hs : shield c p x) :
    reg c x - score c p x + (pend c (p ++ [x]) - pend c p) ≤ 2 * (empty c p * reg c x) := by
  have h := (pendBounds c p).2
  unfold empty pend at *
  cases bfMove c p x with
  | fresh hf hn =>
    have hx := noShieldFresh hs hf
    rw [scoreFresh hn, hn, tot_cons]
    by_cases hle : 2*x ≤ c
    · rw [freshPend hf hle]
      simp [big, reg, pendingWt, hx, hle, show ¬ c < 2*x by omega]
    simp [big, reg, hle, show c < 2*x by omega]
  | add b r hp hf _ hn =>
    rw [scoreAdd hp hn, hn, tot_perm hp, tot_cons, tot_cons]
    rw [tot_perm hp, tot_cons] at h
    have hn' : 0 ≤ big c x := by unfold big; split <;> norm_num
    have hn'' : 0 ≤ reg c x := by unfold reg; split <;> norm_num
    linarith only [hn', mul_nonneg (sub_nonneg.mpr h) hn'']

private lemma pendingStep (q : ℕ) (hs : shield c p x) :
    empty c p * pairOK c q x - score c p x - pendP c q p * reg c x ≤
      pendP c q (p ++ [x]) - pendP c q p := by
  have hs0 : 0 ≤ score c p x := by rcases scoreBounds hs with he|he <;> simp [he]
  have hr : 0 ≤ pendP c q p * reg c x :=
    mul_nonneg (pendPBounds c q p).1 (by unfold reg; split <;> norm_num)
  have he : empty c p ≤ 1 := sub_le_self 1 (pendBounds c p).1
  cases bfMove c p x with
  | fresh hf hn =>
    have hd : pendP c q (p++[x]) = pairOK c q x + pendP c q p := by
      rw [pendP, hn, tot_cons, pendP]
    linarith only [hr, hs0, hd, mul_le_mul_of_nonneg_right he
      (by unfold pairOK; split <;> norm_num : 0 ≤ pairOK c q x)]
  | add b r hp hf hm hn =>
    have hd : pendP c q (p++[x]) - pendP c q p =
        pairOK c q (b+x) - pairOK c q b := by
      rw [pendP, hn, pendP, tot_perm hp, tot_cons, tot_cons]
      ring
    by_cases hlow : 2*b ≤ c
    · obtain ⟨hp0, hp1⟩ := noPendingRest hp hlow
      have he0 : empty c p = 0 := by
        rw [empty, pend, tot_perm hp, tot_cons, pendingWt, if_pos hlow, hp0]
        norm_num
      have he1 : pendP c q p = pairOK c q b := by
        rw [pendP, tot_perm hp, tot_cons, hp1, add_zero]
      rw [hd, he0, he1, zero_mul]
      have hx : c < 4*x := (noShieldAdd hs hp hm).resolve_right (by omega)
      have hz : 0 ≤ pairOK c q (b+x) := by unfold pairOK; split <;> norm_num
      by_cases hle : 2*x ≤ c
      · rw [reg, if_pos ⟨hx,hle⟩]
        linarith
      have h1 : score c p x = 1 := by
        rw [scoreAdd hp hn, big, if_pos (by omega), reg, if_neg (by omega),
          pendingWt, if_neg (by omega), pendingWt, if_pos hlow]
        norm_num
      rw [reg, if_neg (by omega : ¬(c < 4*x ∧ 2*x ≤ c))]
      have hb : pairOK c q b ≤ 1 := by unfold pairOK; split <;> norm_num
      linarith
    have he1 : pairOK c q x ≤ score c p x := by
      rw [scoreAdd hp hn, pendingWt, if_neg (by omega), pendingWt, if_neg hlow]
      unfold pairOK big reg
      split_ifs <;> first | norm_num; done | omega
    have hb0 : pairOK c q b = 0 := if_neg (by omega)
    have hb1 : pairOK c q (b+x) = 0 := if_neg (by omega)
    rw [hd, hb0, hb1]
    linarith only [hr, he1, mul_le_mul_of_nonneg_right he
      (by unfold pairOK; split <;> norm_num : 0 ≤ pairOK c q x)]

theorem emptyCount (h : Safe c p l) :
    tot (reg c) l - scores c p l - 1 ≤ 2 * acc (empty c) (reg c) p l := by
  suffices hx : tot (reg c) l - scores c p l + (pend c (p++l) - pend c p) ≤
      2 * acc (empty c) (reg c) p l by
    linarith only [hx, (pendBounds c p).2, (pendBounds c (p++l)).1]
  induction l generalizing p with
  | nil => simp [scores, acc]
  | cons x l ih =>
    specialize ih h.2
    rw [List.append_assoc, List.singleton_append] at ih
    rw [tot_cons, scores, acc]
    linarith only [ih, emptyStep h.1]

theorem pendingCount (q : ℕ) (h : Safe c p l) :
    acc (empty c) (pairOK c q) p l - scores c p l - 1 ≤ acc (pendP c q) (reg c) p l := by
  suffices hx : acc (empty c) (pairOK c q) p l - scores c p l - acc (pendP c q) (reg c) p l ≤
      pendP c q (p++l) - pendP c q p by
    linarith only [hx, (pendPBounds c q p).1, (pendPBounds c q (p++l)).2]
  induction l generalizing p with
  | nil => simp [scores, acc]
  | cons x l ih =>
    specialize ih h.2
    rw [List.append_assoc, List.singleton_append] at ih
    rw [scores, acc, acc]
    linarith only [ih, pendingStep q h.1]
end BF
end
end

/-! ## StepsVol -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

variable {c x b : ℕ} {p l : List ℕ}

private def capped (c b : ℕ) : ℝ := min (3/4) (vol c b)

private lemma spillStep (c : ℕ) (p : List ℕ) (x : ℕ) :
    tot (capped c) (run c (p++[x])) ≤ tot (capped c) (run c p) + vol c x := by
  cases bfMove c p x with
  | fresh _ hn =>
    rw [hn, tot_cons, add_comm _ (vol c x)]
    exact add_le_add_left (min_le_right _ _) _
  | add b r hp _ _ hn =>
    have hx : 0 ≤ vol c x := by unfold vol; positivity
    have ha : vol c (b+x) = vol c b + vol c x := by simp [vol,add_div]
    rw [hn, tot_perm hp, tot_cons, tot_cons, capped, capped, ha]
    by_cases h : 3/4 ≤ vol c b
    · rw [min_eq_left h]
      linarith only [hx, min_le_left (3/4) (vol c b + vol c x)]
    rw [min_eq_right (le_of_not_ge h)]
    linarith only [min_le_right (3/4) (vol c b + vol c x)]

private lemma spillList (c : ℕ) (p l : List ℕ) :
    tot (capped c) (run c (p++l)) ≤ tot (capped c) (run c p) + tot (vol c) l := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    specialize ih (p ++ [x])
    rw [List.append_assoc, List.singleton_append] at ih
    rw [tot_cons]
    linarith only [ih, spillStep c p x]

private lemma spill75 (hc : 0 < c) (r : List ℕ) :
    3/4 * (r.length : ℝ) ≤ tot (capped c) r + ((r.filter (fun b => 4*b ≤ 3*c)).length : ℝ) := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [tot_cons, List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h : 4*a ≤ 3*c
    · simp only [h, decide_true, if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hn : 0 ≤ capped c a := by unfold capped vol; exact le_min (by norm_num) (by positivity)
      linarith
    have h1 : (3 : ℝ)*c ≤ 4*a := by exact_mod_cast (show 3*c ≤ 4*a by omega)
    have hb : (3/4:ℝ) ≤ vol c a := by
      rw [vol, le_div_iff₀ (by positivity : (0 : ℝ) < c)]
      linarith
    simp only [h, decide_false, Bool.false_eq_true, if_false, capped, min_eq_left hb]
    linarith

private lemma spill67 (hc : 0 < c) (r : List ℕ) :
    2/3 * (r.length : ℝ) + tot (hot c) r / 12 ≤
      tot (capped c) r + ((r.filter (fun b => 3*b ≤ 2*c)).length : ℝ) := by
  induction r with
  | nil => norm_num
  | cons a r ih =>
    rw [tot_cons, tot_cons, List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h : 3*a ≤ 2*c
    · simp only [h, decide_true, if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hn : 0 ≤ capped c a := by unfold capped vol; exact le_min (by norm_num) (by positivity)
      have hf : hot c a ≤ 1 := by unfold hot; split <;> norm_num
      linarith
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    by_cases hf : 3*c < 4*a
    · have h1 : (3 : ℝ)*c ≤ 4*a := by exact_mod_cast hf.le
      have hb : (3/4:ℝ) ≤ vol c a := by
        rw [vol, le_div_iff₀ (by positivity : (0 : ℝ) < c)]
        linarith
      rw [hot, if_pos hf, capped, min_eq_left hb]
      linarith
    have h1 : (2 : ℝ)*c ≤ 3*a := by exact_mod_cast (show 2*c ≤ 3*a by omega)
    have hb : (2/3:ℝ) ≤ capped c a := by
      apply le_min (by norm_num)
      rw [vol, le_div_iff₀ (by positivity : (0 : ℝ) < c)]
      linarith
    rw [hot, if_neg hf]
    linarith

theorem firstVol (hc : 0 < c) (h : Open75 c p) :
    3/4 * bins c p ≤ tot (vol c) p + 1 := by
  have hi := spillList c [] p
  rw [List.nil_append, show run c [] = [] from rfl, tot_nil] at hi
  have hj : (((run c p).filter (fun b => 4*b ≤ 3*c)).length : ℝ) ≤ 1 := by
    exact_mod_cast h
  unfold bins
  linarith only [spill75 hc (run c p), hi, hj]

theorem secondVol (hc : 0 < c) (h : Open75 c p) (he : Open67 c (p ++ l)) :
    2/3 * (bins c (p ++ l) - bins c p) + (high c (p ++ l) - high c p)/12 ≤ tot (vol c) l + 2 := by
  have hp : (((run c p).filter (fun b => 4*b ≤ 3*c)).length : ℝ) ≤ 1 := by
    exact_mod_cast h
  have hl : (((run c (p ++ l)).filter (fun b => 3*b ≤ 2*c)).length : ℝ) ≤ 1 := by
    exact_mod_cast he
  have hb : ∀ r : List ℕ, tot (capped c) r ≤
      2/3 * (r.length : ℝ) + tot (hot c) r / 12 + ((r.filter (fun b => 4*b ≤ 3*c)).length : ℝ) := by
    intro r
    induction r with
    | nil => norm_num
    | cons a r ih =>
      rw [tot_cons, tot_cons, List.filter_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hn : capped c a ≤ 3/4 := min_le_left _ _
      by_cases h' : 4*a ≤ 3*c
      · simp only [h', decide_true, if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hot, if_neg (by omega : ¬3*c < 4*a)]
        linarith
      simp only [h', decide_false, Bool.false_eq_true, if_false]
      rw [hot, if_pos (by omega : 3*c < 4*a)]
      linarith
  unfold bins high
  linarith only [hp,hl,hb (run c p),spillList c p l,spill67 hc (run c (p++l))]
end BF
end
end

/-! ## StepsLast -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF
namespace FinalVol
variable {c q x b : ℕ} {p r l : List ℕ}

/-- A reserve of unfilled space up to 3/4 for every eligible load, and just the
largest such reserve past the eligibility threshold. -/
def viable (c q b : ℕ) : ℝ :=
  if c < 2*b ∧ b+q ≤ c then 3/4 - vol c b else 0

def past (c q b : ℕ) : ℝ :=
  if c < b+q then 3/4 - vol c b else 0

def highest (c q : ℕ) : List ℕ → ℝ
  | [] => 0
  | b::r => max (past c q b) (highest c q r)

def Φ (c q : ℕ) (r : List ℕ) : ℝ := tot (viable c q) r + highest c q r

lemma highest_perm (c q : ℕ) (hp : l.Perm r) : highest c q l = highest c q r := by
  induction hp with
  | nil => rfl
  | cons b _ ih => rw [highest,highest,ih]
  | swap x y r => simp only [highest,max_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

lemma Φ_perm (c q : ℕ) (hp : l.Perm r) : Φ c q l = Φ c q r := by
  unfold Φ
  rw [tot_perm hp,highest_perm c q hp]

lemma vol_half (hc : 0 < c) (hb : c < 2*b) : 1/2 ≤ vol c b := by
  rw [vol, le_div_iff₀ (by positivity : (0:ℝ) < c)]
  have h : (c : ℝ) < 2*b := by exact_mod_cast hb
  linarith

lemma vol_third (hc : 0 < c) (hb : c < 3*b) : 1/3 ≤ vol c b := by
  rw [vol, le_div_iff₀ (by positivity : (0:ℝ) < c)]
  have h : (c : ℝ) < 3*b := by exact_mod_cast hb
  linarith

lemma vol_three (hc : 0 < c) (hb : 3*c < 4*b) : 3/4 ≤ vol c b := by
  rw [vol, le_div_iff₀ (by positivity : (0:ℝ) < c)]
  have h : (3:ℝ)*c < 4*b := by exact_mod_cast hb
  linarith

lemma vol_nn (c b : ℕ) : 0 ≤ vol c b := by unfold vol; positivity

lemma viable_nn (hc : 0 < c) (hq : c < 3*q) (b : ℕ) : 0 ≤ viable c q b := by
  unfold viable
  split
  · apply sub_nonneg.mpr
    rw [vol, div_le_iff₀ (by positivity : (0:ℝ) < c)]
    have h : (4:ℝ)*b ≤ 3*c := by exact_mod_cast (show 4*b ≤ 3*c by omega)
    linarith
  · exact le_rfl

lemma viable_le (hc : 0 < c) (q b : ℕ) : viable c q b ≤ 1/4 := by
  unfold viable
  split
  · rename_i hb; linarith [vol_half hc hb.1]
  · norm_num

lemma past_le (hc : 0 < c) (hq' : 2*q ≤ c) (b : ℕ) : past c q b ≤ 1/4 := by
  unfold past
  split
  · linarith [vol_half hc (show c < 2*b by omega)]
  · norm_num

lemma highest_nn (c q : ℕ) (r : List ℕ) : 0 ≤ highest c q r := by
  induction r with
  | nil => exact le_rfl
  | cons b r ih => exact ih.trans (le_max_right _ _)

lemma highest_le (hc : 0 < c) (hq' : 2*q ≤ c) (r : List ℕ) : highest c q r ≤ 1/4 := by
  induction r with
  | nil => norm_num [highest]
  | cons b r ih => exact max_le (past_le hc hq' b) ih

lemma Φ_nn (hc : 0 < c) (hq : c < 3*q) (r : List ℕ) : 0 ≤ Φ c q r :=
  add_nonneg (tot_nonneg' (viable_nn hc hq) r) (highest_nn _ _ _)

lemma Φ_end (hc : 0 < c) (hq' : 2*q ≤ c) (he : EndQ c q p) :
    Φ c q (run c p) ≤ 1/4 := by
  have h : tot (viable c q) (run c p) = 0 := by
    apply tot_zero'
    intro b hb
    have := he b hb
    exact if_neg (by omega)
  rw [Φ,h,zero_add]
  exact highest_le hc hq' _

lemma Φ_cons (c q b : ℕ) (r : List ℕ) :
    Φ c q r + viable c q b ≤ Φ c q (b::r) := by
  rw [Φ, Φ,tot_cons,highest]
  linarith only [le_max_right (past c q b) (highest c q r)]

lemma Φ_mono (hc : 0 < c) (hq : c < 3*q) (b : ℕ) (r : List ℕ) :
    Φ c q r ≤ Φ c q (b::r) := by
  exact (le_add_of_nonneg_right (viable_nn hc hq b)).trans (Φ_cons c q _ _)

lemma Φ_add (hc : 0 < c) (hq' : 2*q ≤ c) (b : ℕ) (r : List ℕ) :
    Φ c q (b::r) ≤ Φ c q r + 1/4 := by
  rw [Φ,Φ,tot_cons,highest]
  by_cases hb : b+q ≤ c
  · rw [past,if_neg (by omega),max_eq_right (highest_nn _ _ _)]
    linarith only [viable_le hc q b]
  · rw [viable, if_neg (by omega)]
    linarith only [highest_le hc hq' (b::r),highest_nn c q r,
      show highest c q (b::r) = max (past c q b) (highest c q r) from rfl]

/-- A tiny step into an eligible bin can cross the threshold, but Best Fit
ensures every bin past the threshold already exceeds three quarters. -/
lemma highest_clear (hc : 0 < c) (hb : b+q ≤ c) (hx : 4*x ≤ c)
    (hm : ∀ a ∈ r, a ≤ b ∨ c < a+x) : highest c q r = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha := hm a List.mem_cons_self
    rw [highest,ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))]
    apply max_eq_right
    unfold past; split
    · exact sub_nonpos.mpr (vol_three hc (by omega))
    · exact le_rfl

lemma tiny_step (hc : 0 < c) (hb : c < 2*b) (hx : 4*x ≤ c)
    (hm : ∀ a ∈ r, a ≤ b ∨ c < a+x) (q : ℕ) :
    Φ c q (b :: r) ≤ vol c x + Φ c q ((b+x)::r) := by
  have hvol : vol c (b+x) = vol c b + vol c x := by simp [vol, add_div]
  rw [Φ,Φ,tot_cons,tot_cons,highest,highest]
  rcases le_or_gt (b+q) c with hv|hv
  · rw [highest_clear hc hv hx hm, past,past,viable,viable,
      if_neg (by omega : ¬ c < b+q), max_self, if_pos ⟨hb,hv⟩]
    by_cases hn : b+x+q ≤ c
    · rw [if_neg (by omega : ¬c < b+x+q), max_self, if_pos ⟨by omega, hn⟩]
      linarith
    · rw [if_pos (by omega : c < b+x+q), if_neg (by omega)]
      linarith only [hvol,le_max_left (3/4-vol c (b+x)) (0 : ℝ)]
  · have hx' : c < b+x+q := by omega
    rw [viable,viable,if_neg (by omega : ¬ (c < 2*b ∧ b+q ≤ c)),
        if_neg (by omega),past,past,if_pos hv,if_pos hx']
    have hmax : max (3/4 - vol c b) (highest c q r) ≤
        vol c x + max (3/4 - vol c (b+x)) (highest c q r) := by
      apply max_le
      · linarith only [hvol,le_max_left (3/4 - vol c (b+x)) (highest c q r)]
      · exact le_add_of_nonneg_of_le (vol_nn _ _) (le_max_right _ _)
    linarith only [hmax]

lemma cost_base (hc : 0 < c) (x : ℕ) :
    1/2 * big c x + 1/3 * med c x ≤ vol c x := by
  by_cases hb : c < 2*x
  · rw [big,if_pos hb,med,if_neg (by omega)]
    linarith only [vol_half hc hb]
  rw [big,if_neg hb,med]; split
  · rename_i h
    linarith only [vol_third hc h.1]
  · linarith only [vol_nn c x]

lemma cost_step (hc : 0 < c) (hq : c < 3*q) (hq' : 2*q ≤ c)
    (hs : shield c p x) :
    1/2 * big c x + 1/3 * med c x + 1/4 * (elig c q x - score c p x) + Φ c q (run c p) ≤
      vol c x + Φ c q (run c (p ++ [x])) := by
  have hs0 : 0 ≤ score c p x := by
    rcases scoreBounds hs with h|h <;> rw [h]
    norm_num
  have hx := cost_base hc x
  cases bfMove c p x with
  | fresh _ hn =>
    rw [hn]
    by_cases he : c < 2*x ∧ x+q ≤ c
    · have hv := Φ_cons c q x (run c p)
      rw [viable,if_pos he] at hv
      rw [big,if_pos he.1,med,if_neg (by omega),elig,if_pos he]
      linarith only [hv,hs0]
    · rw [elig,if_neg he]
      linarith only [hx,hs0,Φ_mono hc hq x (run c p)]
  | add b r hp hf hm hn =>
    rw [hn,Φ_perm c q hp]
    rcases le_or_gt (2*b) c with hb|hb
    · have hcost : elig c q x ≤ score c p x := by
        unfold elig
        split
        · rename_i h
          rw [scoreAdd hp hn,big,if_pos h.1,reg,if_neg (by omega),
            pendingWt,if_neg (by omega),pendingWt,if_pos hb]
          norm_num
        · exact hs0
      have hv : Φ c q (b::r) = Φ c q r := by
        rw [Φ,Φ,tot_cons,viable,if_neg (by omega),highest,past,if_neg (by omega),
          max_eq_right (highest_nn _ _ _), zero_add]
      linarith only [hx,hcost,hv,Φ_mono hc hq (b+x) r]
    · rw [elig,if_neg (by omega)]
      rcases le_or_gt (4*x) c with ht|ht
      · rw [big,if_neg (by omega),med,if_neg (by omega)]
        linarith only [tiny_step hc hb ht hm q,hs0]
      · have hs1 : score c p x = 1 := by
          rw [scoreAdd hp hn,big,if_neg (by omega),reg,if_pos (by omega),
              pendingWt,if_neg (by omega),pendingWt,if_neg (by omega)]
          norm_num
        linarith only [hx,hs1,Φ_mono hc hq (b+x) r,Φ_add hc hq' b r]

lemma cost_list (hc : 0 < c) (hq : c < 3*q) (hq' : 2*q ≤ c) (h : Safe c p l) :
    1/2 * tot (big c) l + 1/3 * tot (med c) l + 1/4 * (tot (elig c q) l - scores c p l) +
      Φ c q (run c p) ≤ tot (vol c) l + Φ c q (run c (p ++ l)) := by
  induction l generalizing p with
  | nil => simp [scores]
  | cons x l ih =>
    have hi := ih h.2
    rw [List.append_assoc,List.singleton_append] at hi
    simp only [tot_cons,scores]
    linarith only [hi,cost_step hc hq hq' h.1]

end FinalVol

open FinalVol in
theorem lastVol {c q : ℕ} {p l : List ℕ} (hc : 0 < c) (hq : c < 3*q) (hq' : 2*q ≤ c)
    (h : Safe c p l) (he : EndQ c q (p ++ l)) :
    1/2 * tot (big c) l + 1/3 * tot (med c) l + 1/4 * (tot (elig c q) l - scores c p l) ≤
      tot (vol c) l + 1 := by
  linarith only [cost_list hc hq hq' h, Φ_nn hc hq (run c p), Φ_end hc hq' he]

end BF
end
end

/-! ## Steps -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF
variable {c q b x : ℕ} {p l r : List ℕ}

/- A completed bin at most 1-q is a slot. It stops being one when its
load passes 1-q. The first count pays for slots and high bins. Among
intermediate loads, the second count can pay for exactly one bin. -/
private def liveOrHigh (c q b : ℕ) : ℝ :=
  if c < 2*b ∧ (b+q ≤ c ∨ 3*c < 4*b) then 1 else 0

private def stalled (c q b : ℕ) : ℝ :=
  if c < 2*b ∧ c < b+q ∧ 4*b ≤ 3*c then 1 else 0

private def slotValue (c q : ℕ) (r : List ℕ) : ℝ :=
  tot (liveOrHigh c q) r + min 1 (tot (stalled c q) r)

private lemma slotValue_perm (c q : ℕ) (hp : l.Perm r) : slotValue c q l = slotValue c q r := by
  rw [slotValue, slotValue, tot_perm hp, tot_perm hp]

private lemma slotLower (c q : ℕ) (p : List ℕ) : high c p ≤ slotValue c q (run c p) := by
  refine le_trans (tot_mono' (g := liveOrHigh c q) ?_ _) (le_add_of_nonneg_right
    (le_min zero_le_one (tot_nonneg' (fun a => by unfold stalled; split <;> norm_num) _)))
  intro a
  unfold hot liveOrHigh
  split_ifs <;> first | norm_num; done | omega

private lemma slotUpper (he : EndQ c q p) : slotValue c q (run c p) ≤ high c p + 1 := by
  unfold slotValue high
  refine add_le_add ?_ (min_le_left _ _)
  apply le_of_eq
  unfold tot
  congr 1
  apply List.map_congr_left
  intro a ha
  have := he a ha
  unfold liveOrHigh hot
  split_ifs <;> first | rfl | omega

private lemma slotPending (q : ℕ) (r : List ℕ) (hb : 2*b ≤ c) :
    slotValue c q (b::r) = slotValue c q r := by
  have h1 : liveOrHigh c q b = 0 := if_neg (by omega)
  have h2 : stalled c q b = 0 := if_neg (by omega)
  simp [slotValue, h1, h2]

private lemma slotGain (r : List ℕ) (hb : c < 2*b) (hw : b+q ≤ c ∨ 3*c < 4*b) :
    slotValue c q (b::r) = 1 + slotValue c q r := by
  have h1 : liveOrHigh c q b = 1 := if_pos ⟨hb, hw⟩
  have h2 : stalled c q b = 0 := if_neg (by omega)
  simp [slotValue, h1, h2, add_assoc]

private lemma slotUp (c q b : ℕ) (r : List ℕ) : slotValue c q r ≤ slotValue c q (b::r) := by
  have h1 : 0 ≤ liveOrHigh c q b := by unfold liveOrHigh; split <;> norm_num
  have h2 : 0 ≤ stalled c q b := by unfold stalled; split <;> norm_num
  rw [slotValue, slotValue, tot_cons, tot_cons]
  exact add_le_add (le_add_of_nonneg_left h1) (min_le_min_left _ (le_add_of_nonneg_left h2))

private lemma slotUpOne (c q b : ℕ) (r : List ℕ) :
    slotValue c q (b::r) ≤ 1 + slotValue c q r := by
  by_cases hw : c < 2*b ∧ (b+q ≤ c ∨ 3*c < 4*b)
  · exact (slotGain r hw.1 hw.2).le
  have h1 : liveOrHigh c q b = 0 := if_neg hw
  rw [slotValue, slotValue, tot_cons, h1, zero_add]
  have hn : 0 ≤ min 1 (tot (stalled c q) r) :=
    le_min zero_le_one (tot_nonneg' (fun a => by unfold stalled; split <;> norm_num) _)
  linarith only [hn, min_le_left (1:ℝ) (tot (stalled c q) (b::r))]

/-- A slot can enter the intermediate band only if no bin is already
in that band, because any such bin would be a strictly better fit. -/
private lemma slotMove (q : ℕ) (hb : c < 2*b)
    (hm : ∀ a ∈ r, a ≤ b ∨ c < a+x) :
    slotValue c q (b::r) ≤ slotValue c q ((b+x)::r) := by
  by_cases hn : b+x+q ≤ c ∨ 3*c < 4*(b+x)
  · rw [slotGain r (by omega) hn]
    exact slotUpOne c q b r
  have ht : stalled c q (b+x) = 1 := if_pos (by omega)
  have hr : 0 ≤ tot (stalled c q) r :=
    tot_nonneg' (fun a => by unfold stalled; split <;> norm_num) _
  have hw : liveOrHigh c q (b+x) = 0 := if_neg (by omega)
  conv_rhs => unfold slotValue
  rw [tot_cons, tot_cons, ht, hw, zero_add,
    min_eq_left (le_add_of_nonneg_right hr)]
  by_cases hq : b+q ≤ c
  · have hz : tot (stalled c q) r = 0 := by
      apply tot_zero'
      intro a ha
      have := hm a ha
      exact if_neg (by omega)
    rw [slotGain r hb (.inl hq), slotValue, hz]
    norm_num
    linarith
  have hz : liveOrHigh c q b = 0 := if_neg (by omega)
  rw [slotValue, tot_cons, hz, zero_add]
  exact add_le_add_right (min_le_left _ _) _

private lemma slotDelta (c q : ℕ) (p : List ℕ) (x : ℕ) :
    0 ≤ slotValue c q (run c (p++[x])) - slotValue c q (run c p) := by
  apply sub_nonneg.mpr
  cases bfMove c p x with
  | fresh _ hn => rw [hn]; exact slotUp c q _ _
  | add b r hp _ hm hn =>
    rw [hn, slotValue_perm c q hp]
    by_cases hb : 2*b ≤ c
    · rw [slotPending q r hb]
      exact slotUp c q _ _
    exact slotMove q (by omega) hm

private lemma eligibleGain (hq : x+q ≤ c) (hx : c < 2*x) (hs : score c p x = 0) :
    slotValue c q (run c (p ++ [x])) = 1 + slotValue c q (run c p) := by
  cases bfMove c p x with
  | fresh _ hn =>
    rw [hn]
    exact slotGain _ hx (.inl hq)
  | add b r hp hf _ hn =>
    rw [scoreAdd hp hn, big, if_pos hx, reg, if_neg (by omega),
      pendingWt, if_neg (by omega), pendingWt, if_pos (by omega)] at hs
    norm_num at hs

private lemma pairGain (hx : c < 4*x ∧ 2*x+q ≤ c) (hP : pendP c q p ≠ 0)
    (hs : score c p x = 0) :
    slotValue c q (run c (p ++ [x])) = 1 + slotValue c q (run c p) := by
  cases bfMove c p x with
  | fresh hf _ =>
    exact absurd (noPendingP (freshPend hf (by omega)) q) hP
  | add b r hp _ _ hn =>
    have hb : 2*b ≤ c := by
      by_contra! h
      rw [scoreAdd hp hn, big, if_neg (by omega), reg, if_pos (by omega),
        pendingWt, if_neg (by omega), pendingWt, if_neg (by omega)] at hs
      norm_num at hs
    rw [pendP, tot_perm hp, tot_cons, (noPendingRest hp hb).2, add_zero] at hP
    have hb' : c < 4*b ∧ 2*b+q ≤ c := by simpa [pairOK] using hP
    rw [hn, slotValue_perm c q hp, slotPending q r hb]
    exact slotGain r (by omega) (.inl (by omega))

private lemma slotStep (q : ℕ) (h : shield c p x) :
    max (elig c q x) (pendP c q p * pairOK c q x) ≤
      slotValue c q (run c (p++[x])) - slotValue c q (run c p) + 2 * score c p x := by
  have e1 : elig c q x ≤ 1 := by unfold elig; split <;> norm_num
  have e2 : pendP c q p * pairOK c q x ≤ 1 := by
    unfold pairOK
    split
    · simpa using (pendPBounds c q p).2
    simp
  have hd := slotDelta c q p x
  rcases scoreBounds h with hs|hs
  · rw [hs, mul_zero, add_zero]
    apply max_le
    · by_cases hx : c < 2*x ∧ x+q ≤ c
      · linarith only [e1, eligibleGain hx.2 hx.1 hs]
      simpa [elig, hx] using hd
    by_cases hx : c < 4*x ∧ 2*x+q ≤ c
    · by_cases hp : pendP c q p = 0
      · simpa [hp] using hd
      linarith only [e2, pairGain hx hp hs]
    simpa [pairOK, hx] using hd
  exact le_trans (max_le e1 e2) (by linarith)

theorem slots (_hq : c < 4*q) (_hq' : 2*q ≤ c) (h : Safe c p l) (he : EndQ c q (p ++ l)) :
    max (tot (elig c q) l) (acc (pendP c q) (pairOK c q) p l) ≤
      high c (p ++ l) - high c p + 2*scores c p l + 1 := by
  suffices hsum : max (tot (elig c q) l) (acc (pendP c q) (pairOK c q) p l) ≤
      slotValue c q (run c (p++l)) - slotValue c q (run c p) + 2 * scores c p l by
    linarith only [hsum, slotUpper he, slotLower c q p]
  clear he
  induction l generalizing p with
  | nil => simp [acc, scores]
  | cons x l ih =>
    specialize ih h.2
    rw [List.append_assoc, List.singleton_append] at ih
    rw [tot_cons, acc, scores]
    obtain ⟨h1,h2⟩ := max_le_iff.mp (slotStep q h.1)
    obtain ⟨h3,h4⟩ := max_le_iff.mp ih
    exact max_le (by linarith only [h1,h3]) (by linarith only [h2,h4])
end BF
end
end

/-! ## Prob -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF
def totOn (l : List (List ℕ)) (D : List ℕ → ℝ) : ℝ := (l.map D).sum

theorem ins_perm {L l : List ℕ} {a : ℕ} (hl : l ∈ ins a L) : l.Perm (a :: L) := by
  induction L generalizing l with
  | nil =>
    simp [ins] at hl
    subst l
    exact .refl _
  | cons x L ih =>
    rw [ins,List.mem_cons] at hl
    rcases hl with h | h
    · subst l; exact .refl _
    rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
    exact ((ih hr).cons x).trans (List.Perm.swap a x L)

theorem perms_mem {L l : List ℕ} (hl : l ∈ perms L) : l.Perm L := by
  induction L generalizing l with
  | nil =>
    simp [perms] at hl
    subst l; exact .refl _
  | cons x L ih =>
    rw [perms,List.mem_flatMap] at hl
    rcases hl with ⟨r,hr,hl⟩
    exact (ins_perm hl).trans ((ih hr).cons x)

theorem perms_pos (L : List ℕ) : 0 < (perms L).length := by
  have h : L ∈ perms L := by
    induction L with
    | nil => simp [perms]
    | cons x L ih =>
      rw [perms,List.mem_flatMap]
      exact ⟨L, ih, by cases L <;> simp [ins]⟩
  exact List.length_pos_of_mem h

namespace Shuffle

def P (L : List ℕ) (F : List ℕ → ℝ) : ℝ := ((perms L).map F).sum

/-- Summing over draws of one item, retaining multiplicities. -/
def D : List ℕ → (ℕ → List ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: l, G => G a l + D l (fun x r => G x (a :: r))

theorem insSum (a : ℕ) (L : List ℕ) (F : List ℕ → ℝ) :
    P (a :: L) F = P L (fun r => ((ins a r).map F).sum) := by
  unfold P
  rw [perms]
  induction perms L with
  | nil => simp
  | cons r rs ih => simp [ih]

theorem Padd (L : List ℕ) (F G : List ℕ → ℝ) :
    P L (fun r => F r + G r) = P L F + P L G := List.sum_map_add

theorem Dadd (L : List ℕ) (F G : ℕ → List ℕ → ℝ) :
    D L (fun x r => F x r + G x r) = D L F + D L G := by
  induction L generalizing F G with
  | nil => simp [D]
  | cons a l ih => simp [D, ih]; ring

/-- The insertion sampler and the successive draw sampler have the same law. -/
theorem draw (L : List ℕ) (F : List ℕ → ℝ) :
    P L F = D L (fun x r => P r (fun t => F (x :: t))) +
      (if L = [] then F [] else 0) := by
  induction L generalizing F with
  | nil => simp [P, perms, D]
  | cons a l ih =>
    simp only [insSum, D, List.cons_ne_nil, if_false, add_zero]
    cases l with
    | nil => simp [P, perms, D, ins]
    | cons b l =>
      rw [ih]
      simp only [ins, List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
        Padd, List.cons_ne_nil, if_false, add_zero]
      rw [ih (fun r => F (a :: r))]
      simp only [List.cons_ne_nil, if_false, add_zero, Dadd]

theorem Dupper (L : List ℕ) {F G : ℕ → List ℕ → ℝ}
    (h : ∀ x r, (x :: r).Perm L → F x r ≤ G x r) : D L F ≤ D L G := by
  induction L generalizing F G with
  | nil => simp [D]
  | cons a l ih =>
    rw [D,D]
    refine add_le_add (h _ _ (.refl _)) (ih ?_)
    intro x r hp
    exact h x (a :: r) ((List.Perm.swap a x r).trans (hp.cons a))

theorem Dsum (L : List ℕ) (F : ℕ → ℝ) :
    D L (fun x _ => F x) = tot F L := by
  induction L with
  | nil => simp [D]
  | cons a l ih => simp [D,ih]

def cnt : ℕ → ℝ
  | 0 => 1
  | n+1 => (n+1 : ℝ) * cnt n

theorem cnt_nonneg (n : ℕ) : 0 ≤ cnt n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih => rw [cnt]; positivity

theorem tot_const (L : List ℕ) (b : ℝ) : tot (fun _ => b) L = L.length * b := by
  simp [tot,List.map_const',List.sum_replicate]

theorem Preduce (L : List ℕ) (hL : L ≠ []) {F : List ℕ → ℝ} {b : ℕ → ℝ}
    (h : ∀ x r, (x :: r).Perm L → P r (fun t => F (x :: t)) ≤ cnt r.length * b x) :
    P L F ≤ cnt (L.length-1) * tot b L := by
  rw [draw, if_neg hL, add_zero]
  have hmul : tot (fun x => cnt (L.length-1) * b x) L = cnt (L.length-1) * tot b L :=
    List.sum_map_mul_left L b _
  rw [← hmul, ← Dsum]
  refine Dupper L ?_
  intro x r hp
  have hr : L.length - 1 = r.length := by rw [← hp.length_eq]; simp
  rw [hr]
  exact h x r hp

theorem Pconst (L : List ℕ) (b : ℝ) : P L (fun _ => b) = cnt L.length * b := by
    cases L with
    | nil => simp [P,perms,cnt]
    | cons a l =>
      rw [draw, if_neg (List.cons_ne_nil _ _),add_zero]
      have hh : ∀ x r, (x::r).Perm (a::l) → P r (fun _ => b) = cnt l.length * b := by
        intro x r hp
        have hr : r.length = l.length := by simpa using hp.length_eq
        have hlt : r.length < (a::l).length := by simp [hr]
        rw [Pconst r b,hr]
      rw [show D (a::l) (fun _ r => P r (fun _ => b)) =
          D (a::l) (fun _ _ => cnt l.length * b) from
            le_antisymm (Dupper _ (fun x r h => (hh x r h).le))
              (Dupper _ (fun x r h => (hh x r h).ge)), Dsum, tot_const]
      simp [cnt,mul_assoc]
termination_by L.length
decreasing_by assumption

theorem cnt_length (L : List ℕ) : cnt L.length = (perms L).length := by
  simpa [P, List.map_const',List.sum_replicate] using (Pconst L 1).symm

/-- Clip the walk and charge its excess. An interval can gain at most the width
plus all the charges, irrespective of where it starts. -/
def clip (H u : ℝ) := min H (max 0 u)
def fee (H u : ℝ) := max 0 (u-H)

theorem clip_mem {H : ℝ} (hH : 0 ≤ H) (u : ℝ) :
    0 ≤ clip H u ∧ clip H u ≤ H :=
  ⟨le_min hH (le_max_left _ _), min_le_left _ _⟩

theorem fee_nonneg (H u : ℝ) : 0 ≤ fee H u := le_max_left _ _

theorem clip_sum (H u : ℝ) : u ≤ clip H u + fee H u := by
  unfold clip fee
  rcases le_total H (max 0 u) with h|h
  · rw [min_eq_left h]
    linarith [le_max_right (0 : ℝ) (u-H)]
  · rw [min_eq_right h]
    linarith [le_max_right (0 : ℝ) u, le_max_left (0 : ℝ) (u-H)]

theorem clip_sq {H : ℝ} (hH : 0 ≤ H) (u : ℝ) :
    H * fee H u + (clip H u)^2/2 ≤ u^2/2 := by
  unfold clip fee
  rcases le_total u 0 with h|h
  · rw [max_eq_left h, min_eq_right hH, max_eq_left (by linarith : u-H ≤ 0)]
    nlinarith [sq_nonneg u]
  · rw [max_eq_right h]
    rcases le_total u H with h'|h'
    · rw [min_eq_right h',max_eq_left (by linarith : u-H ≤ 0)]
      linarith
    · rw [min_eq_left h',max_eq_right (by linarith : 0 ≤ u-H)]
      nlinarith [sq_nonneg (u-H)]

def play (f : List ℕ → ℝ) (w : ℕ → ℝ) (H : ℝ) (p : List ℕ) (y : ℝ) : List ℕ → ℝ
  | [] => 0
  | x :: t => fee H (y + f p * w x) +
      play f w H (p ++ [x]) (clip H (y + f p * w x)) t

variable (f : List ℕ → ℝ) (w : ℕ → ℝ) (H : ℝ)

theorem play_nonneg (p : List ℕ) (y : ℝ) (L : List ℕ) : 0 ≤ play f w H p y L := by
  induction L generalizing p y with
  | nil => simp [play]
  | cons x L ih =>
    rw [play]
    exact add_nonneg (fee_nonneg _ _) (ih _ _)

theorem part0 (hH : 0 ≤ H) (p : List ℕ) {y : ℝ} (hy : y ≤ H) (a b : List ℕ) :
    y + acc f w p a ≤ H + play f w H p y (a ++ b) := by
  induction a generalizing p y with
  | nil =>
    simp only [acc, add_zero, List.nil_append]
    exact le_add_of_le_of_nonneg hy (play_nonneg _ _ _ _ _ _)
  | cons x a ih =>
    rw [acc, List.cons_append, play]
    have he := ih (p ++ [x]) (clip_mem hH (y + f p * w x)).2
    linarith [clip_sum H (y + f p * w x)]

theorem part (hH : 0 ≤ H) (pre : List ℕ) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ H)
    (p a b : List ℕ) :
    acc f w (pre ++ p) a ≤ H + play f w H pre y (p ++ a ++ b) := by
  induction p generalizing pre y with
  | nil =>
    simp only [List.append_nil,List.nil_append]
    linarith [part0 f w H hH pre hy.2 a b,hy.1]
  | cons x p ih =>
    rw [List.cons_append,List.cons_append,play]
    have he := ih (pre ++ [x]) (clip_mem hH (y + f pre * w x))
    simp only [List.append_assoc,List.cons_append,List.nil_append] at he ⊢
    linarith [fee_nonneg H (y + f pre * w x)]

theorem play_cap (hH : 0 ≤ H) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (pre : List ℕ) {y : ℝ} (hy : y ≤ H) (L : List ℕ) :
    play f w H pre y L ≤ tot (fun x => |w x|) L := by
  induction L generalizing pre y with
  | nil => simp [play]
  | cons x L ih =>
    rw [play, tot_cons]
    refine add_le_add ?_ (ih _ (clip_mem hH _).2)
    refine max_le (abs_nonneg _) ?_
    have hh : f pre * w x ≤ |w x| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hf pre).1).trans
        (mul_le_of_le_one_left (abs_nonneg _) (hf pre).2)
    linarith

def reserve (N H n s Q y : ℝ) : ℝ :=
  y^2/2 + s^2 + 2*Q + N/n * Q + H^3/N * n

def affine (N H n s Q y a z : ℝ) : ℝ :=
  y^2/2 + s^2 + 2*Q + N/(n-1)*Q + H^3/N*(n-1) +
    ((y*a-2*s)*z + (-(N/(n-1)))*|z|)

theorem reserve_step {N n H s Q y a z : ℝ} (hH : 0 ≤ H)
    (ha : 0 ≤ a ∧ a ≤ 1) (hz : |z| ≤ 1) :
    H * fee H (y + a*z) +
      reserve N H (n-1) (s-z) (Q-|z|) (clip H (y+a*z)) ≤
      affine N H n s Q y a z := by
  have hz' : z^2 ≤ |z| := by
    rw [←sq_abs]
    nlinarith [abs_nonneg z]
  have ha' : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have hz'' : (a*z)^2 ≤ |z| := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg z) ha').trans hz'
  unfold reserve affine
  linarith only [clip_sq hH (y+a*z),hz',hz'',abs_nonneg z]

theorem reserve_sum {N H s Q y a n : ℝ} (hN : 0 < N) (_hH : 0 ≤ H)
    (hn : 1 ≤ n) (hQ : 0 ≤ Q) (hshort : N ≤ H*n)
    (hy : 0 ≤ y ∧ y ≤ H) (ha : 0 ≤ a ∧ a ≤ 1) :
    n * (y^2/2 + s^2 + 2*Q + N/(n-1)*Q + H^3/N*(n-1)) +
      ((y*a-2*s)*s + (-(N/(n-1)))*Q) ≤ n * reserve N H n s Q y := by
  have hn0 : 0 < n := by linarith
  have hm : n * (N/n*Q) = N * Q := by field_simp
  have hr : (n-1) * (N/(n-1)*Q) ≤ N*Q := by
    rcases hn.eq_or_lt with h|h
    · subst n
      simp [mul_nonneg hN.le hQ]
    · have hc : 0 < n-1 := by linarith
      exact le_of_eq (by field_simp)
  have hb : H^2 ≤ H^3/N*n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    linarith only [mul_le_mul_of_nonneg_left hshort (sq_nonneg H)]
  have hya : y*a ≤ H := (mul_le_of_le_one_right hy.1 ha.2).trans hy.2
  have hya2 : (y*a)^2 ≤ H^2 := by
    nlinarith only [mul_nonneg hy.1 ha.1,hya]
  unfold reserve
  linarith only [hm,hr,hb,hya2,sq_nonneg (y*a-s),sq_nonneg s,sq_nonneg H]

theorem Qnonneg (L : List ℕ) : 0 ≤ tot (fun x => |w x|) L := by
  induction L with
  | nil => simp
  | cons x l ih => rw [tot_cons]; exact add_nonneg (abs_nonneg _) ih

theorem sum_affine (L : List ℕ) (N H y a : ℝ) (hN : 0 < N) (hH : 0 ≤ H)
    (hn : 0 < L.length) (hshort : N ≤ H*L.length)
    (hy : 0 ≤ y ∧ y ≤ H) (ha : 0 ≤ a ∧ a ≤ 1) :
    tot (fun x => affine N H L.length (tot w L) (tot (fun x => |w x|) L) y a (w x)) L ≤
      L.length * reserve N H L.length (tot w L) (tot (fun x => |w x|) L) y := by
  have hQ := Qnonneg w L
  unfold affine
  unfold tot
  rw [List.sum_map_add,List.map_const', List.sum_replicate, nsmul_eq_mul,
    List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left]
  exact reserve_sum hN hH (by exact_mod_cast hn) hQ hshort hy ha

theorem oneCharge (L : List ℕ) (F : List ℕ → ℝ) (e : ℝ) :
    P L (fun t => H * (e + F t)) = cnt L.length * (H*e) + P L (fun t => H*F t) := by
  simp only [mul_add,Padd,Pconst]

theorem cnt_step {L : List ℕ} (hL : L ≠ []) :
    cnt L.length = cnt (L.length-1) * L.length := by
  cases L with
  | nil => contradiction
  | cons x l => simp [cnt,mul_comm]

/-- Expected charge, scaled by H. Before the last N/H draws the reserve pays every
step in conditional expectation. Inside that tail we charge every remaining item. -/
theorem hold (N : ℝ) (hN : 0 < N) (hH : 0 < H) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (L : List ℕ) (hw : ∀ x ∈ L, |w x| ≤ 1)
    (p : List ℕ) (y : ℝ) (hy : 0 ≤ y ∧ y ≤ H) :
    P L (fun l => H * play f w H p y l) ≤
      cnt L.length * reserve N H L.length (tot w L) (tot (fun x => |w x|) L) y := by
  by_cases hL : L = []
  · subst L
    simp [P,perms,play,cnt,reserve]
    positivity
  have hn : 0 < L.length := List.length_pos_iff.mpr hL
  have hn' : 0 < (L.length : ℝ) := by exact_mod_cast hn
  let Q := tot (fun x => |w x|) L
  let s := tot w L
  rcases le_total N (H * L.length) with hshort|htail
  · let b := fun x => affine N H L.length s Q y (f p) (w x)
    refine le_trans (Preduce L hL (b := b) ?_) ?_
    · intro x r hp
      have hw' : ∀ z ∈ x::r, |w z| ≤ 1 := fun z hz => hw z (hp.mem_iff.mp hz)
      have hr : r.length < L.length := by rw [← hp.length_eq];simp
      have hnext := hold N hN hH hf r (fun z hz => hw' z (List.mem_cons_of_mem x hz))
        (p ++ [x]) _ (clip_mem hH.le (y+f p*w x))
      simp only [play, oneCharge]
      refine le_trans (add_le_add le_rfl hnext) ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (cnt_nonneg _)
      have hs : tot w r = s-w x := by
        have h := tot_perm hp w
        rw [tot_cons] at h
        dsimp [s]
        linarith
      have hq : tot (fun z => |w z|) r = Q-|w x| := by
        have h := tot_perm hp (fun z => |w z|)
        rw [tot_cons] at h
        dsimp [Q]
        linarith
      have hlen : (r.length : ℝ) = L.length-1 := by rw [←hp.length_eq];simp
      rw [hs,hq,hlen]
      exact reserve_step hH.le (hf p) (hw' x List.mem_cons_self)
    · have hs := sum_affine w L N H y (f p) hN hH.le hn hshort hy (hf p)
      rw [cnt_step hL, mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (cnt_nonneg _)
  · have hQ : 0 ≤ Q := Qnonneg w L
    have he : H * Q ≤ reserve N H L.length s Q y := by
      have h1 : H ≤ N / L.length := (le_div_iff₀ hn').mpr htail
      unfold reserve
      have h2 : 0 ≤ H^3/N * L.length := by positivity
      linarith only [mul_le_mul_of_nonneg_right h1 hQ,h2,sq_nonneg y,sq_nonneg s,hQ]
    refine le_trans (b := P L (fun _ => H * Q)) ?_ ?_
    · apply List.sum_le_sum
      intro l hl
      apply mul_le_mul_of_nonneg_left _ hH.le
      exact (play_cap f w H hH.le hf p hy.2 l).trans
        (tot_perm (perms_mem hl) (fun z => |w z|)).le
    · rw [Pconst]
      exact mul_le_mul_of_nonneg_left he (cnt_nonneg _)
termination_by L.length
decreasing_by assumption

theorem oneSided (hH : 0 < H) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    (L : List ℕ) (hw : ∀ x ∈ L, |w x| ≤ 1) (hz : tot w L = 0) :
    P L (fun l => H + play f w H [] 0 l) ≤
      cnt L.length * (H + H^2 + 3*tot (fun x => |w x|) L/H) := by
  by_cases hL : L = []
  · subst L
    simp [P,perms,play,cnt]
    exact sq_nonneg _
  have hn : 0 < (L.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hL
  have hp := hold f w H L.length hn hH hf L hw [] 0 ⟨le_rfl,hH.le⟩
  have hmul : P L (fun l => H * play f w H [] 0 l) = H * P L (play f w H [] 0) :=
    List.sum_map_mul_left _ _ _
  rw [hmul,hz,reserve,div_self hn.ne',div_mul_cancel₀ _ hn.ne'] at hp
  rw [Padd,Pconst]
  apply le_of_mul_le_mul_left _ hH
  rw [mul_add]
  refine le_trans (add_le_add le_rfl hp) (le_of_eq ?_)
  field_simp
  ring

theorem tot_negate (L : List ℕ) : tot (fun x => - w x) L = - tot w L := by
  induction L with
  | nil => simp
  | cons x l ih => rw [tot_cons,tot_cons,ih];ring

theorem acc_negate (p L : List ℕ) : acc f (fun x => -w x) p L = - acc f w p L := by
  induction L generalizing p with
  | nil => simp [acc]
  | cons x l ih => rw [acc,acc,ih];ring

end Shuffle

open Shuffle in
theorem fluct (L : List ℕ) (w : ℕ → ℝ) (f : List ℕ → ℝ) (H : ℝ)
    (hH : 1 ≤ H) (hw : ∀ x ∈ L, |w x| ≤ 1) (hz : tot w L = 0)
    (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    ∃ D : List ℕ → ℝ, (∀ l, 0 ≤ D l) ∧
      (∀ p a b : List ℕ, (p ++ a ++ b).Perm L → |acc f w p a| ≤ D (p ++ a ++ b)) ∧
      totOn (perms L) D ≤ ((perms L).length : ℝ) *
        (2*H + 2*H^2 + 6*tot (fun x => |w x|) L / H) := by
  have hH' : 0 < H := lt_of_lt_of_le zero_lt_one hH
  let nw := fun x => -w x
  let B := fun (v : ℕ → ℝ) l => H + play f v H [] 0 l
  have hb : ∀ v l, 0 ≤ B v l :=
    fun v l => add_nonneg hH'.le (play_nonneg _ _ _ _ _ _)
  refine ⟨fun l => B w l + B nw l, fun l => add_nonneg (hb _ _) (hb _ _), ?_, ?_⟩
  · intro p a b _
    have pos : acc f w p a ≤ B w (p ++ a ++ b) :=
      part f w H hH'.le [] (y := 0) ⟨le_rfl,hH'.le⟩ p a b
    have neg : acc f nw p a ≤ B nw (p ++ a ++ b) :=
      part f nw H hH'.le [] (y := 0) ⟨le_rfl,hH'.le⟩ p a b
    have hneg : acc f nw p a = - acc f w p a := acc_negate f w p a
    rw [hneg] at neg
    exact abs_le.mpr ⟨by linarith [hb w (p ++ a ++ b)],
      by linarith [hb nw (p ++ a ++ b)]⟩
  · have hW : ∀ x ∈ L, |nw x| ≤ 1 := by simpa [nw] using hw
    have hZ : tot nw L = 0 := by rw [show nw = _ from rfl, tot_negate, hz, neg_zero]
    have hp := oneSided f w H hH' hf L hw hz
    have hn := oneSided f nw H hH' hf L hW hZ
    simp only [nw,abs_neg] at hn
    change P L (fun l => B w l + B nw l) ≤ _
    rw [Padd,←cnt_length]
    refine le_trans (add_le_add hp hn) (le_of_eq ?_)
    ring

end BF
end
end

/-! ## Panel -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

def share (L u : List ℕ) : ℝ := (u.length : ℝ) / L.length

theorem share_nn (L u : List ℕ) : 0 ≤ share L u := by unfold share; positivity

@[simp] theorem share_join (L u v : List ℕ) :
    share L (u ++ v) = share L u + share L v := by
  simp [share,add_div]

def mix (c q : ℕ) (L : List ℕ) : ℝ := tot (pairOK c q) L / tot (reg c) L

def gauges (c q r : ℕ) : List (ℕ → ℝ) :=
  [vol c, big c, reg c, small c, med c, low c q, lowM c r, elig c q, elig c r]

def Piece (U p a : List ℕ) : Prop := ∃ b, U = p ++ a ++ b

def Track (L U : List ℕ) (D : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ p a, Piece U p a → |tot w a - share L a * tot w L| ≤ D

def Tilt (c q : ℕ) (L U : List ℕ) (D : ℝ) (f : List ℕ → ℝ) : Prop :=
  ∀ p a, Piece U p a →
    mix c q L * acc f (reg c) p a ≤ acc f (pairOK c q) p a + D

structure Panel (c q r : ℕ) (L U : List ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  track : ∀ w ∈ gauges c q r, Track L U D w
  left : Tilt c q L U D (empty c)
  right : Tilt c q L U D (pendP c q)

structure Plan (c q r : ℕ) (m : ℝ) (L : List ℕ) : Prop where
  profile : Profile c m L
  qspec : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L →
    c < 4*q ∧ 2*q ≤ c ∧ 0.15*m ≤ tot (low c q) L ∧
      (0.15*m ≤ tot (elig c q) L ∨ 1.02*m ≤ tot (pairOK c q) L)
  rspec : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L → tot (small c) L < 0.021*m →
    0.958*m ≤ tot (big c) L ∧ 0.958*m ≤ tot (med c) L ∧
    c < 3*r ∧ 2*r ≤ c ∧ 0.096*m ≤ tot (lowM c r) L ∧ 0.862*m ≤ tot (elig c r) L

theorem makePlan {c : ℕ} {m : ℝ} {L : List ℕ} (hm : 0 < m)
    (h : Profile c m L) : ∃ q r, Plan c q r m L := by
  by_cases hK : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L
  · obtain ⟨q,hq⟩ := h.first hm hK
    by_cases hs : tot (small c) L < 0.021*m
    · obtain ⟨a,b,r,hr⟩ := h.last hm hK hs
      exact ⟨q,r,h,fun _ => hq,fun _ _ => ⟨a,b,hr⟩⟩
    · exact ⟨q,0,h,fun _ => hq,fun _ h' => (hs h').elim⟩
  · exact ⟨0,0,h,fun h' => (hK h').elim,fun h' => (hK h').elim⟩

variable {c q r : ℕ} {m D : ℝ} {L U p a b : List ℕ}

theorem Piece.split (h : Piece U p (a ++ b)) : Piece U p a ∧ Piece U (p ++ a) b := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨⟨b ++ z,by simp⟩,⟨z,by simp⟩⟩

theorem Piece.midSplit {x : ℕ} (h : Piece U p (a ++ x :: b)) :
    Piece U p a ∧ Piece U (p ++ a) (x :: b) := h.split

theorem weight_nonneg (w : ℕ → ℝ) (h : ∀ x, 0 ≤ w x) (l : List ℕ) :
    0 ≤ tot w l := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [tot_cons]; exact add_nonneg (h x) ih

theorem mixBounds (c q : ℕ) (L : List ℕ) :
    0 ≤ mix c q L ∧ mix c q L ≤ 1 ∧
    mix c q L * tot (reg c) L = tot (pairOK c q) L := by
  have h := weight_nonneg (pairOK c q) (fun x => by unfold pairOK; split <;> norm_num) L
  have u : tot (pairOK c q) L ≤ tot (reg c) L := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [tot_cons,tot_cons]
      exact add_le_add (by unfold pairOK reg; split_ifs <;> norm_num; omega) (ih (weight_nonneg _
        (fun x => by unfold pairOK; split <;> norm_num) _))
  unfold mix
  rcases eq_or_lt_of_le (h.trans u) with he|he
  · rw [← he,show tot (pairOK c q) L = 0 by linarith]; norm_num
  exact ⟨div_nonneg h he.le, (div_le_one he).mpr u,div_mul_cancel₀ _ he.ne'⟩
end BF
end
end

/-! ## Rules -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

structure Rules : Prop where
  pendBounds  (c : ℕ) (p : List ℕ) : 0 ≤ pend c p ∧ pend c p ≤ 1
  pendPBounds  (c q : ℕ) (p : List ℕ) : 0 ≤ pendP c q p ∧ pendP c q p ≤ 1
  hotMono  (c : ℕ) (p l : List ℕ) : high c p ≤ high c (p ++ l)
  scoreBounds {c : ℕ} {p : List ℕ} {x : ℕ} (hs : shield c p x) : score c p x = 0 ∨ score c p x = 1
  scoreMiss {c q x : ℕ} {p : List ℕ} (hq : 2*q ≤ c) (hr : reg c x = 1) (hx : x ≤ q)
      (hm : score c p x = 0) : EndQ c q p
  t0Open {c x : ℕ} {p : List ℕ} (h : ¬ shield c p x) : Open75 c (p ++ [x])
  t1Open {c x : ℕ} {p : List ℕ} (h : mid c p x) : Open67 c (p ++ [x])
  firstVol {c : ℕ} {p : List ℕ} (hc : 0 < c) (h : Open75 c p) :
      3/4 * bins c p ≤ tot (vol c) p + 1
  secondVol {c : ℕ} {p l : List ℕ} (hc : 0 < c) (h : Open75 c p) (he : Open67 c (p ++ l)) :
      2/3 * (bins c (p ++ l) - bins c p) + (high c (p ++ l) - high c p)/12 ≤ tot (vol c) l + 2
  scoresEq  (c : ℕ) (p l : List ℕ) :
      2*(bins c (p ++ l) - bins c p) =
        2*tot (big c) l + tot (reg c) l - scores c p l + pend c (p ++ l) - pend c p
  emptyCount {c : ℕ} {p l : List ℕ} (h : Safe c p l) :
      tot (reg c) l - scores c p l - 1 ≤ 2 * acc (empty c) (reg c) p l
  pendingCount {c : ℕ} {p l : List ℕ} (q : ℕ) (h : Safe c p l) :
      acc (empty c) (pairOK c q) p l - scores c p l - 1 ≤ acc (pendP c q) (reg c) p l
  slots {c q : ℕ} {p l : List ℕ} (hq : c < 4*q) (hq' : 2*q ≤ c) (h : Safe c p l) (he : EndQ c q (p ++ l)) :
      max (tot (elig c q) l) (acc (pendP c q) (pairOK c q) p l) ≤
        high c (p ++ l) - high c p + 2*scores c p l + 1
  lastVol {c q : ℕ} {p l : List ℕ} (hc : 0 < c) (hq : c < 3*q) (hq' : 2*q ≤ c)
      (h : Safe c p l) (he : EndQ c q (p ++ l)) :
      1/2 * tot (big c) l + 1/3 * tot (med c) l + 1/4 * (tot (elig c q) l - scores c p l) ≤
        tot (vol c) l + 1

end BF
end
end

/-! ## Cut -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

variable {c q r : ℕ} {m D : ℝ} {L U p a b : List ℕ}

theorem safeJoin : Safe c p (a ++ b) ↔ Safe c p a ∧ Safe c (p ++ a) b := by
  induction a generalizing p with
  | nil => simp [Safe]
  | cons x a ih => simp [Safe,ih,and_assoc]

theorem scoreJoin (c : ℕ) (p a b : List ℕ) :
    scores c p (a ++ b) = scores c p a + scores c (p ++ a) b := by
  induction a generalizing p with
  | nil => simp [scores]
  | cons x a ih => simp [scores,ih,add_assoc]

def AllAfter (P : List ℕ → ℕ → Prop) (p : List ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => P p x ∧ AllAfter P (p ++ [x]) xs

theorem lastCut (P : List ℕ → ℕ → Prop) (p a : List ℕ) :
    AllAfter P p a ∨ ∃ b x d, a = b ++ x :: d ∧ ¬P (p ++ b) x ∧ AllAfter P (p ++ b ++ [x]) d := by
  classical
  induction a generalizing p with
  | nil => exact .inl trivial
  | cons x a ih =>
    rcases ih (p ++ [x]) with h|⟨b,y,d,e,hb,hd⟩
    · by_cases e : P p x
      · exact .inl ⟨e,h⟩
      · exact .inr ⟨[],x,a,by simp [e,h]⟩
    · exact .inr ⟨x :: b,y,d,by simpa [e] using And.intro hb hd⟩

theorem toSafe (h : AllAfter (shield c) p a) : Safe c p a := by
  induction a generalizing p with
  | nil => trivial
  | cons x a ih => exact ⟨h.1,ih h.2⟩

variable (B : Rules)
include B

theorem earned (h : Safe c p a) : 0 ≤ scores c p a := by
  induction a generalizing p with
  | nil => exact le_rfl
  | cons x a ih =>
    rw [scores]
    exact add_nonneg (by rcases B.scoreBounds h.1 with e|e <;> simp [e]) (ih h.2)

theorem tZero (c : ℕ) (l : List ℕ) :
    ∃ p a, l = p ++ a ∧ Open75 c p ∧ Safe c p a := by
  rcases lastCut (shield c) [] l with h|⟨p,x,a,e,hp,ha⟩
  · exact ⟨[],l,rfl,by simp [Open75,run],toSafe h⟩
  · simp only [List.nil_append] at hp ha
    exact ⟨p ++ [x],a,by simp [e],B.t0Open hp,toSafe ha⟩

theorem tOne (h : Safe c p a) :
    ∃ u v, a = u ++ v ∧ (u = [] ∨ Open67 c (p ++ u)) ∧
      tot (small c) v ≤ scores c (p ++ u) v := by
  have aux : ∀ l z, Safe c z l → AllAfter (fun y x => ¬mid c y x) z l →
      tot (small c) l ≤ scores c z l := by
    intro l
    induction l with
    | nil => intro z _ _; exact le_rfl
    | cons x l ih =>
      intro z hz he
      rw [tot_cons,scores]
      refine add_le_add ?_ (ih _ hz.2 he.2)
      have hn : ¬mid c z x := he.1
      unfold mid at hn
      rcases B.scoreBounds hz.1 with e|e <;> rw [e] at hn ⊢ <;>
        unfold small at hn ⊢ <;> split_ifs at hn ⊢ <;> norm_num at *
  rcases lastCut (fun y x => ¬mid c y x) p a with h'|⟨u,x,v,e,hx,hv⟩
  · exact ⟨[],a,rfl,.inl rfl,by simpa using aux _ _ h h'⟩
  · have eq : a = (u ++ [x]) ++ v := by simp [e]
    rw [eq,safeJoin] at h
    have hop : Open67 c (p ++ (u ++ [x])) := by rw [← List.append_assoc]; exact B.t1Open (not_not.mp hx)
    rw [List.append_assoc] at hv
    exact ⟨u ++ [x],v,eq,.inr hop,aux _ _ h.2 hv⟩

theorem atQ (h : Safe c p a) (hq : 2*q ≤ c) (w : ℕ → ℝ)
    (hw : ∀ x, w x = 0 ∨ (w x = 1 ∧ reg c x = 1 ∧ x ≤ q)) :
    ∃ u v, a = u ++ v ∧ (u = [] ∨ EndQ c q (p ++ u)) ∧
      tot w v ≤ scores c (p ++ u) v + 1 := by
  let P : List ℕ → ℕ → Prop := fun z x => w x ≤ score c z x
  have aux : ∀ l z, AllAfter P z l → tot w l ≤ scores c z l := by
    intro l
    induction l with
    | nil => intro z _; exact le_rfl
    | cons x l ih =>
      intro z hz
      rw [tot_cons,scores]
      exact add_le_add hz.1 (ih _ hz.2)
  rcases lastCut P p a with h'|⟨u,x,v,e,hx,hv⟩
  · exact ⟨[],a,rfl,.inl rfl,by simpa using (aux _ _ h').trans (le_add_of_nonneg_right zero_le_one)⟩
  · rw [e,safeJoin] at h
    have hl : w x > score c (p ++ u) x := lt_of_not_ge hx
    obtain ⟨hw',hr,hq',hs⟩ : w x = 1 ∧ reg c x = 1 ∧ x ≤ q ∧ score c (p ++ u) x = 0 := by
      rcases hw x with hw'|⟨hw',hr,hq'⟩ <;> rcases B.scoreBounds h.2.1 with hsc|hsc <;>
        first | linarith only [hw',hl,hsc] | exact ⟨hw',hr,hq',hsc⟩
    refine ⟨u,x :: v,e,.inr (B.scoreMiss hq hr hq' hs),?_⟩
    rw [tot_cons,scores,hw',hs]
    linarith only [aux _ _ hv]

omit B in
theorem low_spec (hq : 2*q ≤ c) (x : ℕ) :
    low c q x = 0 ∨ (low c q x = 1 ∧ reg c x = 1 ∧ x ≤ q) := by
  unfold low reg
  split_ifs <;> simp <;> omega

omit B in
theorem lowM_spec (hq : 2*q ≤ c) (x : ℕ) :
    lowM c q x = 0 ∨ (lowM c q x = 1 ∧ reg c x = 1 ∧ x ≤ q) := by
  unfold lowM reg
  split_ifs <;> simp <;> omega

end BF
end
end

/-! ## Rates -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

variable {c q r : ℕ} {m D : ℝ} {L U p a b : List ℕ}

theorem Panel.amount (h : Panel c q r L U D) (hp : Piece U p a)
    (w : ℕ → ℝ) (hw : w ∈ gauges c q r) :
    share L a * tot w L - D ≤ tot w a ∧ tot w a ≤ share L a * tot w L + D := by
  obtain ⟨u,v⟩ := abs_le.mp (h.track w hw p a hp)
  constructor <;> linarith only [u,v]

theorem Panel.volUpper (h : Panel c q r L U D) (hpl : Plan c q r m L) (hp : Piece U p a) :
    tot (vol c) a ≤ share L a*m + D :=
  (h.amount hp (vol c) (by simp [gauges])).2.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hpl.profile.volume (share_nn L a)) _)

theorem Panel.credBounds (h : Panel c q r L U D) (hp : Piece U p a) :
    let V := share L a * (2*tot (big c) L + tot (reg c) L)
    V - 3*D ≤ 2*tot (big c) a + tot (reg c) a ∧ 2*tot (big c) a + tot (reg c) a ≤ V + 3*D := by
  have h1 := h.amount hp (big c) (by simp [gauges])
  have h2 := h.amount hp (reg c) (by simp [gauges])
  dsimp only
  constructor <;> linarith only [h1,h2]

theorem sizePair (h : Panel c q r L U D) (hpl : Plan c q r m L) (hm : 0 < m)
    (hg : 1.02*m ≤ tot (pairOK c q) L) (hp : Piece U p a) :
    0.34*(share L a*m) - D ≤ mix c q L * (mix c q L * tot (reg c) a) := by
  let t := mix c q L
  obtain ⟨n,b,e⟩ := mixBounds c q L
  have hr : tot (reg c) L ≤ 3*m := by
    have hn := weight_nonneg (big c) (fun x => by unfold big;split <;> norm_num) L
    linarith only [hn,hpl.profile.credit]
  have hthird : 1/3 ≤ t := by
    have s := mul_le_mul_of_nonneg_left hr n
    have k : 1/3 * m ≤ t * m := by unfold t; linarith only [s,e,hg,hm]
    exact le_of_mul_le_mul_right k hm
  have base := (h.amount hp (reg c) (by simp [gauges])).1
  have hD : 0 ≤ D := zero_le_one.trans h.one
  have u : share L a * tot (pairOK c q) L - D ≤ t * tot (reg c) a := by
    have w := mul_le_mul_of_nonneg_left base n
    rw [mul_sub, mul_left_comm, e] at w
    unfold t
    linarith only [w,mul_le_mul_of_nonneg_right b hD]
  have v := mul_le_mul_of_nonneg_left u n
  rw [mul_sub] at v
  have w := mul_le_mul_of_nonneg_left hg (share_nn L a)
  have n' : 0 ≤ share L a * tot (pairOK c q) L := le_trans
    (mul_nonneg (share_nn L a) (mul_nonneg (by norm_num) hm.le)) w
  unfold t at *
  linarith only [v,w,mul_le_mul_of_nonneg_right hthird n',mul_le_mul_of_nonneg_right b hD]

variable (B : Rules)
include B

theorem earnedPair (h : Panel c q r L U D) (hpl : Plan c q r m L) (hm : 0 < m)
    (hg : 1.02*m ≤ tot (pairOK c q) L) (hp : Piece U p a) (hs : Safe c p a) :
    0.17*(share L a*m) ≤ acc (pendP c q) (pairOK c q) p a + 1.5*scores c p a + 5*D := by
  obtain ⟨n,b,_⟩ := mixBounds c q L
  have s := earned B hs
  have hD : 0 ≤ D := zero_le_one.trans h.one
  have t := B.emptyCount hs
  have left := h.left p a hp
  have right := h.right p a hp
  have u : mix c q L * tot (reg c) a ≤
      2 * acc (pendP c q) (reg c) p a + 3*scores c p a + 3 + 2*D := by
    linarith only [B.pendingCount q hs, left,mul_le_mul_of_nonneg_left t n,
      mul_le_mul_of_nonneg_right b s,b]
  linarith only [mul_le_mul_of_nonneg_left u n,mul_le_mul_of_nonneg_right b s,b,
    mul_le_mul_of_nonneg_right b hD, right, sizePair h hpl hm hg hp, h.one]

theorem slotsAtCut (hq : c < 4*q) (hu : 2*q ≤ c) (hs : Safe c p a)
    (he : a = [] ∨ EndQ c q (p ++ a)) :
    max (tot (elig c q) a) (acc (pendP c q) (pairOK c q) p a) ≤
      high c (p ++ a) - high c p + 2*scores c p a + 1 := by
  rcases he with rfl|he
  · simp [acc,scores]
  · exact B.slots hq hu hs he

end BF
end
end

/-! ## Middle -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

variable {c q r : ℕ} {m D : ℝ} {L U p a b : List ℕ}
variable (B : Rules)
include B

theorem hotBound (hc : 0 < c) (h : Panel c q r L U D) (hpl : Plan c q r m L)
    (hp : Piece U p a) (h0 : Open75 c p) (h1 : a = [] ∨ Open67 c (p ++ a)) :
    high c (p ++ a) - high c p ≤
      4*(share L a*(3*m - (2*tot (big c) L + tot (reg c) L)) + scores c p a) + 60*D := by
  have e : 2/3 * (bins c (p ++ a) - bins c p) + (high c (p ++ a) - high c p)/12 ≤
      tot (vol c) a + 2 := by
    rcases h1 with rfl|h1
    · simp
    · exact B.secondVol hc h0 h1
  linarith only [e,B.scoresEq c p a,(B.pendBounds c p).2,(B.pendBounds c (p ++ a)).1,
    h.volUpper hpl hp,(h.credBounds hp).1,h.one]

theorem favorable (h : Panel c q r L U D) (hpl : Plan c q r m L) (hm : 0 < m)
    (hp : Piece U p a) (hs : Safe c p a)
    (hK : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L) :
    0.15*(share L a*m) ≤ high c (p ++ a) - high c p + 2*scores c p a + 5*D ∨
    0.17*(share L a*m) ≤ high c (p ++ a) - high c p + 3.5*scores c p a + 10*D := by
  obtain ⟨hq,hu,hqlo,hcase⟩ := hpl.qspec hK
  obtain ⟨u,v,rfl,he,ht⟩ := atQ B hs hu _ (low_spec hu)
  obtain ⟨hp1,hp2⟩ := hp.split
  obtain ⟨hs1,hs2⟩ := safeJoin.mp hs
  have toll : 0.15*(share L v*m) ≤ scores c (p ++ u) v + 2*D := by
    linarith only [ht,mul_le_mul_of_nonneg_left hqlo (share_nn L v),
      (h.amount hp2 (low c q) (by simp [gauges])).1,h.one]
  have hh := B.hotMono c (p ++ u) v
  rw [List.append_assoc] at hh
  have hslots := max_le_iff.mp (slotsAtCut B hq hu hs1 he)
  simp only [scoreJoin, share_join]
  rcases hcase with hl|ht'
  · left
    linarith only [hh,hslots.1,toll,earned B hs2,h.one,
      (h.amount hp1 (elig c q) (by simp [gauges])).1,
      mul_le_mul_of_nonneg_left hl (share_nn L u)]
  · right
    have ee := earnedPair B h hpl hm ht' hp1 hs1
    have ev := earned B hs2
    have evv := mul_nonneg (share_nn L v) hm.le
    linarith only [hh,hslots.2,toll,ev,evv,h.one,ee]

theorem costOfGain (h : Panel c q r L U D) (hp : Piece U p a)
    (hg : share L a * (2*tot (big c) L + tot (reg c) L) - scores c p a ≤
      2.979*(share L a*m) + 100*D) :
    bins c (p ++ a) - bins c p ≤ 1.4895*(share L a*m) + 52*D := by
  linarith only [hg,(h.credBounds hp).2,B.scoresEq c p a,(B.pendBounds c p).1,
    (B.pendBounds c (p ++ a)).2,h.one]

theorem firstCost (hc : 0 < c) (h : Panel c q r L U D) (hpl : Plan c q r m L)
    (hm : 0 < m) (hp : Piece U p a) (hs : Safe c p a) (h0 : Open75 c p)
    (h1 : a = [] ∨ Open67 c (p ++ a)) :
    bins c (p ++ a) - bins c p ≤ 1.4895*(share L a*m) + 52*D := by
  apply costOfGain B h hp
  by_cases hK : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L
  · have hhi := hotBound B hc h hpl hp h0 h1
    have hv := mul_le_mul_of_nonneg_left hpl.profile.credit (share_nn L a)
    rcases favorable B h hpl hm hp hs hK with he|he <;>
      linarith only [he,hhi,hv,h.one,mul_nonneg (share_nn L a) hm.le]
  · linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hK) (share_nn L a),earned B hs,h.one]

end BF
end
end

/-! ## Endgame -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

variable {c q r : ℕ} {m D : ℝ} {L U p a b : List ℕ}
variable (B : Rules)
include B

theorem finishEarn (hc : 0 < c) (h : Panel c q r L U D) (hpl : Plan c q r m L)
    (hm : 0 < m) (hp : Piece U p a) (hs : Safe c p a)
    (hK : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L)
    (hsml : tot (small c) a ≤ scores c p a) :
    0.021*(share L a*m) ≤ scores c p a + 50*D := by
  by_cases hS : tot (small c) L < 0.021*m
  · obtain ⟨lb,lm,hr,hu,hqlo,he⟩ := hpl.rspec hK hS
    obtain ⟨u,v,rfl,hew,ht⟩ := atQ B hs hu _ (lowM_spec hu)
    obtain ⟨hp1,hp2⟩ := hp.split
    obtain ⟨hs1,hs2⟩ := safeJoin.mp hs
    have lowV : 0.021*(share L v*m) ≤ scores c (p ++ u) v + 2*D := by
      linarith only [ht,mul_le_mul_of_nonneg_left hqlo (share_nn L v),
        (h.amount hp2 (lowM c r) (by simp [gauges])).1,h.one,mul_nonneg (share_nn L v) hm.le]
    have lowU : 0.021*(share L u*m) ≤ scores c p u + 48*D := by
      rcases hew with rfl|hew
      · simp only [share,List.length_nil,Nat.cast_zero,zero_div,zero_mul,mul_zero,scores]
        linarith only [h.one]
      have hz := share_nn L u
      have hv := B.lastVol hc hr hu hs1 hew
      linarith only [hv,h.volUpper hpl hp1,h.one,mul_nonneg hz hm.le,
        (h.amount hp1 (big c) (by simp [gauges])).1,
        (h.amount hp1 (med c) (by simp [gauges])).1,
        (h.amount hp1 (elig c r) (by simp [gauges])).1,
        mul_le_mul_of_nonneg_left lb hz,mul_le_mul_of_nonneg_left lm hz,
        mul_le_mul_of_nonneg_left he hz]
    rw [scoreJoin,share_join]
    linarith only [lowU,lowV]
  · linarith only [hsml,(h.amount hp (small c) (by simp [gauges])).1,
      mul_le_mul_of_nonneg_left (le_of_not_gt hS) (share_nn L a),h.one]

theorem lastCost (hc : 0 < c) (h : Panel c q r L U D) (hpl : Plan c q r m L)
    (hm : 0 < m) (hp : Piece U p a) (hs : Safe c p a)
    (hsml : tot (small c) a ≤ scores c p a) :
    bins c (p ++ a) - bins c p ≤ 1.4895*(share L a*m) + 52*D := by
  apply costOfGain B h hp
  by_cases hK : 2.979*m ≤ 2*tot (big c) L + tot (reg c) L
  · have he := finishEarn B hc h hpl hm hp hs hK hsml
    linarith only [mul_le_mul_of_nonneg_left hpl.profile.credit (share_nn L a),he,h.one]
  · linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hK) (share_nn L a),earned B hs,h.one]

theorem deterministic (hc : 0 < c) (h : Panel c q r L U D) (hpl : Plan c q r m L)
    (hm : 0 < m) (hne : L ≠ []) (hu : U.Perm L) :
    (bf c U : ℝ) ≤ 1.4895*m + 110*D := by
  obtain ⟨p,l,he,h0,hs⟩ := tZero B c U
  obtain ⟨u,v,rfl,h1,h2⟩ := tOne B hs
  rw [← List.append_assoc] at he
  have hpp : Piece U [] p := ⟨u ++ v, by simp [he]⟩
  have hp : Piece U p (u ++ v) := ⟨[],by simp [he]⟩
  have start : bins c p ≤ 1.4895*(share L p*m) + 6*D := by
    linarith only [h.volUpper hpl hpp,B.firstVol hc h0,mul_nonneg (share_nn L p) hm.le,h.one]
  have uCost := firstCost B hc h hpl hm hp.split.1 (safeJoin.mp hs).1 h0 h1
  have vCost := lastCost B hc h hpl hm hp.split.2 (safeJoin.mp hs).2 h2
  have eq : share L U = 1 := by
    rw [share,hu.length_eq]
    exact div_self (by have hh : 0 < L.length := List.length_pos_iff.mpr hne; positivity)
  rw [he,share_join,share_join] at eq
  change bins c U ≤ _
  rw [he]
  linarith only [start,uCost,vCost,congrArg (fun t : ℝ => t*m) eq]
end BF
end
end

/-! ## Costs -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

/- Use the same bound for every fluctuation. An item may be arbitrarily small,
so the estimate uses total weight rather than the number of items. -/
private def costRate (m : ℝ) : ℝ := m / 10^13 + 10^34

private theorem costDiff (u v : ℕ → ℝ) (l : List ℕ) :
    tot (fun x => u x - v x) l = tot u l - tot v l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [tot_cons,tot_cons,tot_cons,ih]; ring

private theorem costAbs (u v : ℕ → ℝ) (l : List ℕ)
    (hu : ∀ x ∈ l, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x ∈ l, 0 ≤ v x ∧ v x ≤ 1) :
    tot (fun x => |u x - v x|) l ≤ tot u l + tot v l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := hu x (by simp)
    have b := hv x (by simp)
    have e : |u x - v x| ≤ u x + v x := abs_le.mpr ⟨by linarith,by linarith⟩
    have t := ih (by intro y hy; exact hu y (by simp [hy]))
      (by intro y hy; exact hv y (by simp [hy]))
    simp only [tot_cons]
    linarith only [t,e]

private theorem costAcc (u v : ℕ → ℝ) (f : List ℕ → ℝ) (p a : List ℕ) :
    acc f (fun x => u x - v x) p a = acc f u p a - acc f v p a := by
  induction a generalizing p with
  | nil => simp [acc]
  | cons x a ih => rw [acc,acc,acc,ih]; ring

private theorem costGeneral (m : ℕ) (L : List ℕ) (u v : ℕ → ℝ) (f : List ℕ → ℝ)
    (hu : ∀ x ∈ L, 0 ≤ u x ∧ u x ≤ 1) (hv : ∀ x ∈ L, 0 ≤ v x ∧ v x ≤ 1)
    (hbal : tot u L = tot v L) (hwt : tot u L ≤ 4*(m:ℝ)) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    ∃ D : List ℕ → ℝ, (∀ l, 0 ≤ D l) ∧
      (∀ l ∈ perms L, ∀ p a : List ℕ, Piece l p a → |acc f u p a - acc f v p a| ≤ D l) ∧
      Shuffle.P L D ≤ ((perms L).length : ℝ) * costRate m := by
  have hw : ∀ x ∈ L, |u x - v x| ≤ 1 := by
    intro x hx
    have a := hu x hx
    have b := hv x hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hz : tot (fun x => u x - v x) L = 0 := by rw [costDiff,hbal,sub_self]
  obtain ⟨D,hn,hs,hD⟩ := fluct L (fun x => u x - v x) f (10^16)
    (by norm_num) hw hz hf
  refine ⟨D,hn,?_,?_⟩
  · intro l hl p a ha
    obtain ⟨b,rfl⟩ := ha
    rw [← costAcc]
    exact hs p a b (perms_mem hl)
  · apply le_trans hD
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := costAbs u v L hu hv
    unfold costRate
    have hm : 0 ≤ (m : ℝ) := by positivity
    linarith only [h,hbal,hwt,hm]

private theorem costConst (k : ℝ) (L : List ℕ) :
    tot (fun _ => k) L = (L.length : ℝ) * k := by
  induction L with
  | nil => simp
  | cons x L ih => rw [tot_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one];ring

private theorem costOne (u : ℕ → ℝ) (p a : List ℕ) :
    acc (fun _ => 1) u p a = tot u a := by
  induction a generalizing p with
  | nil => simp [acc]
  | cons x a ih => rw [acc,tot_cons,ih,one_mul]

private theorem costUnit (w : ℕ → ℝ) (L : List ℕ)
    (hw : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ 1) : 0 ≤ tot w L ∧ tot w L ≤ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have a := hw x (by simp)
    have b := ih (by intro y hy; exact hw y (by simp [hy]))
    rw [tot_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

private theorem costCenter (m : ℕ) (L : List ℕ) (w : ℕ → ℝ) (hne : L ≠ [])
    (hw : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ 1) (hwt : tot w L ≤ 4*(m:ℝ)) :
    ∃ D : List ℕ → ℝ, (∀ l, 0 ≤ D l) ∧
      (∀ l ∈ perms L, Track L l (D l) w) ∧
      Shuffle.P L D ≤ ((perms L).length : ℝ) * costRate m := by
  have hn : 0 < (L.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  let k : ℝ := tot w L / L.length
  have ku : 0 ≤ k ∧ k ≤ 1 :=
    ⟨div_nonneg (costUnit w L hw).1 hn.le,(div_le_one hn).mpr (costUnit w L hw).2⟩
  have kb : tot w L = tot (fun _ => k) L := by
    rw [costConst]
    exact (mul_div_cancel₀ _ hn.ne').symm
  obtain ⟨D,hnn,h,hD⟩ := costGeneral m L w (fun _ => k) (fun _ => 1)
    hw (fun _ _ => ku) kb hwt (by intro; norm_num)
  refine ⟨D,hnn,?_,hD⟩
  intro l hl p a ha
  have hs := h l hl p a ha
  rw [costOne,costOne,costConst] at hs
  have e : (a.length : ℝ) * k = share L a * tot w L := by
    unfold k share
    ring
  rw [e] at hs
  exact hs

private theorem costPoint (c q r x : ℕ) (hc : 0 < c) (hx : x ≤ c) (w : ℕ → ℝ)
    (hw : w ∈ gauges c q r) : (0 ≤ w x ∧ w x ≤ 1) ∧ w x ≤ 4*vol c x := by
  have hpos : 0 < (c:ℝ) := by positivity
  have vn : 0 ≤ vol c x := by unfold vol; positivity
  have vt : c < 4*x → 1 ≤ 4*vol c x := by
    intro h
    unfold vol
    rw [← mul_div_assoc,le_div_iff₀ hpos,one_mul]
    exact_mod_cast h.le
  have h0 : ((0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1) ∧ 0 ≤ 4*vol c x :=
    ⟨⟨le_rfl,zero_le_one⟩, by positivity⟩
  have h1 : c < 4*x → ((0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1) ∧ 1 ≤ 4*vol c x :=
    fun h => ⟨⟨zero_le_one,le_rfl⟩,vt h⟩
  simp only [gauges,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨vn, (div_le_one hpos).mpr (by exact_mod_cast hx)⟩,by linarith only [vn]⟩
  all_goals
    simp only [big,reg,small,med,low,lowM,elig]
    split
    · exact h1 (by omega)
    · exact h0

private theorem costMass (c : ℕ) (L : List ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ L, w x ≤ 4*vol c x) : tot w L ≤ 4*tot (vol c) L := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [tot_cons,tot_cons,mul_add]
    exact add_le_add (hw x (by simp)) (ih (by intro y hy; exact hw y (by simp [hy])))

private theorem costGauges (m c q r : ℕ) (L : List ℕ) (hc : 0 < c)
    (hx : ∀ x ∈ L, 0 < x ∧ x ≤ c) (hne : L ≠ []) (hp : Profile c m L)
    (W : List (ℕ → ℝ)) (hw : ∀ w ∈ W, w ∈ gauges c q r) :
    ∃ D : List ℕ → ℝ, (∀ l, 0 ≤ D l) ∧
      (∀ l ∈ perms L, ∀ w ∈ W, Track L l (D l) w) ∧
      Shuffle.P L D ≤ ((perms L).length : ℝ) * (W.length * costRate m) := by
  induction W with
  | nil =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    rw [Shuffle.Pconst]
    simp
  | cons w W ih =>
    have hw' := hw w (by simp)
    have hh (x) (h : x ∈ L) := costPoint c q r x hc (hx x h).2 w hw'
    have hm := costMass c L w (fun x h => (hh x h).2)
    obtain ⟨A,ha,hta,hmA⟩ := costCenter m L w hne (fun x h => (hh x h).1)
      (by linarith only [hm,hp.volume])
    obtain ⟨D,hd,htd,hmD⟩ := ih (by intro v hv; exact hw v (by simp [hv]))
    refine ⟨fun l => A l + D l, fun l => add_nonneg (ha l) (hd l), ?_, ?_⟩
    · intro l hl v hv p a ht
      rcases List.mem_cons.mp hv with rfl|hv
      · exact (hta l hl p a ht).trans (le_add_of_nonneg_right (hd l))
      · exact (htd l hl v hv p a ht).trans (le_add_of_nonneg_left (ha l))
    · rw [Shuffle.Padd,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (add_le_add hmA hmD).trans (by apply le_of_eq; ring)

private theorem costScale (k : ℝ) (w : ℕ → ℝ) (L : List ℕ) :
    tot (fun x => k * w x) L = k * tot w L := by
  induction L with
  | nil => simp
  | cons x L ih => rw [tot_cons,tot_cons,ih,mul_add]

private theorem costScaledAcc (k : ℝ) (w : ℕ → ℝ) (f : List ℕ → ℝ) (p a : List ℕ) :
    acc f (fun x => k * w x) p a = k * acc f w p a := by
  induction a generalizing p with
  | nil => simp [acc]
  | cons x a ih => rw [acc,acc,ih];ring

private theorem costTilt (m c q : ℕ) (L : List ℕ) (hp : Profile c m L)
    (f : List ℕ → ℝ) (hf : ∀ l, 0 ≤ f l ∧ f l ≤ 1) :
    ∃ D : List ℕ → ℝ, (∀ l, 0 ≤ D l) ∧
      (∀ l ∈ perms L, Tilt c q L l (D l) f) ∧
      Shuffle.P L D ≤ ((perms L).length : ℝ) * costRate m := by
  obtain ⟨h0,h1,he⟩ := mixBounds c q L
  let v : ℕ → ℝ := fun x => mix c q L * reg c x
  have hu : ∀ x ∈ L, 0 ≤ pairOK c q x ∧ pairOK c q x ≤ 1 := by
    intro x _
    unfold pairOK; split <;> norm_num
  have hv : ∀ x ∈ L, 0 ≤ v x ∧ v x ≤ 1 := by
    intro x _
    unfold v reg
    split
    · rw [mul_one]; exact ⟨h0,h1⟩
    · norm_num
  have hbal : tot (pairOK c q) L = tot v L := by rw [costScale,he]
  have hreg : 0 ≤ tot (reg c) L :=
    weight_nonneg _ (by intro x; unfold reg; split <;> norm_num) L
  have hbig : 0 ≤ tot (big c) L :=
    weight_nonneg _ (by intro x; unfold big; split <;> norm_num) L
  have hlim : tot (pairOK c q) L ≤ 4*(m:ℝ) := by
    have a := mul_le_mul_of_nonneg_right h1 hreg
    rw [he,one_mul] at a
    linarith only [a,hbig,hp.credit,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨D,hn,h,hD⟩ := costGeneral m L (pairOK c q) v f hu hv hbal hlim hf
  refine ⟨D,hn,?_,hD⟩
  intro l hl p a ha
  have b := (abs_le.mp (h l hl p a ha)).1
  rw [costScaledAcc] at b
  linarith only [b]

theorem costBound (B : Rules) (c q r m : ℕ) (L : List ℕ) (hc : 0 < c)
    (hx : ∀ x ∈ L, 0 < x ∧ x ≤ c) (hne : L ≠ []) (hp : Profile c m L) :
    ∃ D : List ℕ → ℝ, (∀ u ∈ perms L, Panel c q r L u (D u)) ∧
      ((perms L).map D).sum ≤ ((perms L).length : ℝ) * (1/10^10 * (m:ℝ) + 10^45) := by
  obtain ⟨A,ha,hta,ca⟩ := costGauges m c q r L hc hx hne hp (gauges c q r)
    (fun _ h => h)
  have he : ∀ l, 0 ≤ empty c l ∧ empty c l ≤ 1 := by
    intro l
    have h := B.pendBounds c l
    unfold empty
    constructor <;> linarith
  obtain ⟨D,hd,htd,cd⟩ := costTilt m c q L hp (empty c) he
  obtain ⟨E,he',hte,ce⟩ := costTilt m c q L hp (pendP c q) (B.pendPBounds c q)
  refine ⟨fun u => 1 + A u + D u + E u, ?_, ?_⟩
  · intro u hu
    have an := ha u
    have dn := hd u
    have en := he' u
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · intro w hw p a hs
      exact (hta u hu w hw p a hs).trans (by linarith only [dn,en])
    · intro p a hs
      linarith only [htd u hu p a hs,an,en]
    · intro p a hs
      linarith only [hte u hu p a hs,an,dn]
  · change Shuffle.P L (fun u => 1 + A u + D u + E u) ≤ _
    rw [Shuffle.Padd, Shuffle.Padd, Shuffle.Padd, Shuffle.Pconst, Shuffle.cnt_length]
    have hlen : ((gauges c q r).length : ℝ) = 9 := by norm_num [gauges]
    rw [hlen] at ca
    refine (add_le_add (add_le_add (add_le_add le_rfl ca) cd) ce).trans ?_
    simp only [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold costRate
    have hm : 0 ≤ (m:ℝ) := by positivity
    linarith only [hm]

end BF
end
end

/-! ## Combine -/

section
open OMA.S_best_fit_random_order
noncomputable section
namespace BF

theorem averageStep (c m : ℕ) (D : List ℕ → ℝ) (ls : List (List ℕ))
    (h : ∀ u ∈ ls, (bf c u : ℝ) ≤ 1.4895*m + 110*D u) :
    (((ls.map (bf c)).sum : ℕ) : ℝ) ≤ (ls.length : ℝ)*(1.4895*m) + 110*(ls.map D).sum := by
  induction ls with
  | nil => simp
  | cons u us ih =>
    have hh := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hh,h u List.mem_cons_self]

/-- The large absolute constant absorbs the fluctuations. It is immaterial
for the asymptotic random-order ratio. -/
theorem conclude (B : Rules) :
    ∃ C : ℕ, ∀ (c m : ℕ) (L : List ℕ), (∀ x ∈ L, 0 < x ∧ x ≤ c) → Fits c m L →
      100 * ((perms L).map (bf c)).sum ≤ (149 * m + C) * (perms L).length := by
  refine ⟨10^50,?_⟩
  intro c m L hx hp
  by_cases hne : L = []
  · subst L; simp [perms,bf]
  have hc : 0 < c := by
    obtain ⟨x,hx'⟩ := List.exists_mem_of_ne_nil L hne
    exact (hx x hx').1.trans_le (hx x hx').2
  have hm : 0 < (m : ℝ) := by
    suffices 0 < m by exact_mod_cast this
    by_contra! hm
    obtain ⟨P,hlen,hperm,_⟩ := hp
    have he : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [he,List.flatten_nil] at hperm
    exact hne (List.Perm.nil_eq hperm).symm
  have prof := offline c m L hc hx hp
  obtain ⟨q,r,hpl⟩ := makePlan hm prof
  obtain ⟨D,hD,he⟩ := costBound B c q r m L hc hx hne prof
  have summed := averageStep c m D (perms L) fun u hu =>
    deterministic B hc (hD u hu) hpl hm hne (perms_mem hu)
  have hn : 0 ≤ ((perms L).length : ℝ) := by positivity
  have rate : (((perms L).map (bf c)).sum : ℕ) ≤
      ((perms L).length : ℝ) * (1.489500011*(m:ℝ) + 110*10^45) := by
    linarith only [summed,he]
  have fin : (100:ℝ) * (((perms L).map (bf c)).sum : ℕ) ≤
      (149*(m:ℝ) + 10^50) * (perms L).length := by
    linarith only [rate,hn,mul_nonneg hn hm.le]
  exact_mod_cast fin

end BF
end
end

/-! ## Final -/

section
namespace BF

theorem certified : Rules where
  pendBounds := pendBounds
  pendPBounds := pendPBounds
  hotMono := hotMono
  scoreBounds h := scoreBounds h
  scoreMiss := scoreMiss
  t0Open := t0Open
  t1Open := t1Open
  firstVol := firstVol
  secondVol := secondVol
  scoresEq := scoresEq
  emptyCount := emptyCount
  pendingCount := pendingCount
  slots := slots
  lastVol := lastVol
end BF
end

theorem OMA.solution : type_of% @OMA.S_best_fit_random_order.main :=
  BF.conclude BF.certified
