import OMAStatements.S_mo_480752
import Mathlib

-- Problem: mo-480752
-- Upstream: https://mathoverflow.net/questions/480752
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_480752
open OMA.S_mo_480752

lemma fs {r : ℕ} (f : Fin r → ℕ) : finSum f = ∑ i, f i := by
  have aux (k : ℕ) (h : k ≤ r) :
      finSumAux f k h = ∑ i : Fin k, f (i.castLE h) := by
    induction k with
    | zero => simp [finSumAux]
    | succ k ih =>
      rw [finSumAux, ih, Fin.sum_univ_castSucc]
      rfl
  exact aux r le_rfl

lemma obs (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A) :
    ¬ OMA.S_mo_480752.Invertible F A ∧
    finSum (fun k => F.N A A k) ≥ 2 ∧
    ∀ (G : GradingGroup) (g : FusionGrading F G), g.deg A = G.one := by
  obtain ⟨hne, hd, hn⟩ := h
  refine ⟨fun hi => ?_, ?_, ?_⟩
  · have e := hi A
    rw [hd, if_neg hne] at e
    omega
  · rw [fs]
    have e : F.N A A F.unit = 1 := by
      rw [F.frobenius_left, hd, F.unit_mul_right, if_pos rfl]
    apply le_trans _ (Finset.sum_le_sum_of_subset
      (Finset.subset_univ ({A, F.unit} : Finset (Fin F.rank))))
    rw [Finset.sum_pair hne, e]
    omega
  · intro G g
    have e := congrArg (G.mul (G.inv (g.deg A))) (g.deg_mul A A A hn)
    rwa [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at e

section
variable {n : ℕ} [NeZero n]

lemma ca (i j k l : Fin n) :
    (∑ m : Fin n, (if i+j=m then 1 else 0 : ℕ) * (if m+k=l then 1 else 0)) =
    ∑ m : Fin n, (if i+m=l then 1 else 0 : ℕ) * (if j+k=m then 1 else 0) := by
  trans (if i+j+k=l then 1 else 0)
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [mul_ite, add_assoc]

def cy (n : ℕ) [NeZero n] : FusionRing where
  rank := n
  unit := 0
  dual := Neg.neg
  N i j k := if i + j = k then 1 else 0
  dual_dual := neg_neg
  dual_unit := neg_zero
  unit_mul_left := by simp
  unit_mul_right := by simp
  assoc := by intros; rw [fs, fs]; exact ca _ _ _ _
  frobenius_left := by
    intro i j k
    simp only [← sub_eq_neg_add, sub_eq_iff_eq_add, add_comm j i, eq_comm (a := k)]
  frobenius_right := by
    intro i j k
    simp only [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm (a := k)]

lemma negval (i : Fin n) : (-i).val = (n - i.val) % n := by
  rw [Fin.val_neg]
  split
  · subst i; simp
  · rename_i hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [Nat.mod_eq_of_lt (by omega)]

lemma cyc (hn : n ≥ 1) : IsCyclicRing n hn (cy n) ∧ Pointed (cy n) := by
  constructor
  · refine ⟨rfl, rfl, fun i => ?_, fun i j k => ?_⟩
    · exact Fin.ext (negval i)
    · change (if i + j = k then 1 else 0) = cyclicN n i j k
      simp only [cyclicN, ← Fin.val_add, Fin.val_inj]
  · intro i k
    change Fin n at i k
    change (if i + -i = k then 1 else 0) = if k = 0 then 1 else 0
    simp [eq_comm]

def td (i : Fin (n+1)) : Fin (n+1) := Fin.lastCases (Fin.last n)
  (fun j : Fin n => (-j).castSucc) i

omit [NeZero n] in
lemma tc (i : Fin n) : td i.castSucc = (-i).castSucc := by simp [td]
omit [NeZero n] in
lemma tl : td (Fin.last n) = Fin.last n := by simp [td]

omit [NeZero n] in
lemma t1 (i j k : Fin n) : tyN n i.castSucc j.castSucc k.castSucc =
    if i + j = k then 1 else 0 := by
  simp [tyN, ← Fin.val_add, Fin.val_inj]

omit [NeZero n] in
lemma t2 (i j : Fin n) : tyN n i.castSucc j.castSucc (Fin.last n) = 0 := by
  simp [tyN]

omit [NeZero n] in
lemma t3 (i : Fin n) (k : Fin (n+1)) : tyN n i.castSucc (Fin.last n) k =
    if k = Fin.last n then 1 else 0 := by simp [tyN, Fin.ext_iff]

omit [NeZero n] in
lemma t4 (j : Fin n) (k : Fin (n+1)) : tyN n (Fin.last n) j.castSucc k =
    if k = Fin.last n then 1 else 0 := by simp [tyN, Fin.ext_iff]

omit [NeZero n] in
lemma t5 (k : Fin n) : tyN n (Fin.last n) (Fin.last n) k.castSucc = 1 := by simp [tyN]
omit [NeZero n] in
lemma t6 : tyN n (Fin.last n) (Fin.last n) (Fin.last n) = 0 := by simp [tyN]

lemma tassoc (i j k l : Fin (n+1)) :
    finSum (fun m => tyN n i j m * tyN n m k l) =
    finSum (fun m => tyN n i m l * tyN n j k m) := by
  rw [fs, fs, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun m =>
    tyN n i m l * tyN n j k m)]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    cases k using Fin.lastCases <;> cases l using Fin.lastCases <;>
    simp only [t1, t2, t3, t4, t5, t6, ca] <;> simp
  · rename_i i j
    rw [show (Finset.univ.filter fun x : Fin n => x + i = j) = {j-i} by ext; simp [eq_sub_iff_add_eq], Finset.card_singleton]
  · rename_i i j
    rw [show (Finset.univ.filter fun x : Fin n => i + x = j) = {j-i} by ext; simp [eq_sub_iff_add_eq'], Finset.card_singleton]

def ty (n : ℕ) [NeZero n] : FusionRing where
  rank := n+1
  unit := (0 : Fin n).castSucc
  dual := td
  N := tyN n
  dual_dual := by intro i; cases i using Fin.lastCases <;> simp [tc, tl]
  dual_unit := by rw [tc, neg_zero]
  unit_mul_left := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [t1, t2, t3] <;> simp [eq_comm]
  unit_mul_right := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [t1, t2, t4] <;> simp [eq_comm]
  assoc := tassoc
  frobenius_left := by
    intro i j k
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      cases k using Fin.lastCases <;> simp [tc, tl, t1, t2, t3, t4, t5, t6]
    exact (cy n).frobenius_left _ _ _
  frobenius_right := by
    intro i j k
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      cases k using Fin.lastCases <;> simp [tc, tl, t1, t2, t3, t4, t5, t6]
    exact (cy n).frobenius_right _ _ _

lemma tyr : IsTYRing n (ty n) ∧ ∀ A, ¬ AdjointProp (ty n) A := by
  constructor
  · refine ⟨rfl, rfl, fun i => ?_, fun _ _ _ => rfl⟩
    change td i = tyDual n i
    cases i using Fin.lastCases with
    | last => rw [tl]; simp [tyDual, Fin.last]
    | cast i =>
      rw [tc]
      apply Fin.ext
      simp [tyDual, negval]
  · intro A h
    obtain ⟨hne, _, hn⟩ := h
    change Fin (n+1) at A
    change A ≠ (0 : Fin n).castSucc at hne
    change tyN n A A A ≥ 1 at hn
    cases A using Fin.lastCases with
    | last => simp [t6] at hn
    | cast i =>
      have hi : i ≠ 0 := fun e => hne (congrArg Fin.castSucc e)
      simp [t1, hi] at hn
end

def gap (a b : ℕ) := a-b + (b-a)
def lo (a b c d : ℕ) := max (gap a b) (gap c d)
def up (k a b c d : ℕ) := lo (k-a) b (k-c) d

lemma twice (a b c d : ℕ) :
    2 * lo a b c d = gap (a+c) (b+d) + gap (a+d) (b+c) := by
  unfold lo gap
  omega

lemma twiceUp (k a b c d : ℕ) (ha : a ≤ k) (hc : c ≤ k) :
    2 * up k a b c d = gap (2*k) (a+b+c+d) + gap (a+b) (c+d) := by
  unfold up
  rw [twice]
  congr 1 <;> unfold gap <;> omega

lemma width (k a b c d : ℕ) (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) :
    lo a b c d + up k a b c d = lo b c a d + up k b c a d := by
  have x := twice a b c d
  have y := twice b c a d
  have z := twiceUp k a b c d ha hc
  have w := twiceUp k b c a d hb ha
  have e : gap (b+d) (c+a) = gap (a+c) (b+d) := by unfold gap; omega
  have f : gap (b+a) (c+d) = gap (a+b) (c+d) := by rw [add_comm b a]
  have g : gap (b+c) (a+d) = gap (a+d) (b+c) := by unfold gap; omega
  rw [e, f] at y
  rw [g, show b+c+a+d = a+b+c+d by omega] at w
  omega

lemma par (a b c d : ℕ) (h : (a+b+c+d)%2=0) :
    (a+b+lo a b c d)%2=0 := by
  unfold lo gap
  omega

lemma bounds (k a b c d m : ℕ) (ha : a ≤ k) (hc : c ≤ k) :
    (a+b ≥ m ∧ b+m ≥ a ∧ m+a ≥ b ∧ a+b+m ≤ 2*k ∧ (a+b+m)%2=0) ∧
    (m+c ≥ d ∧ c+d ≥ m ∧ d+m ≥ c ∧ m+c+d ≤ 2*k ∧ (m+c+d)%2=0) ↔
    (a+b+c+d)%2=0 ∧ lo a b c d ≤ m ∧ m + up k a b c d ≤ k ∧
      (m-lo a b c d)%2=0 := by
  have l : lo a b c d ≤ m ↔ b+m ≥ a ∧ m+a ≥ b ∧ m+c ≥ d ∧ d+m ≥ c := by
    unfold lo gap
    omega
  have u : m + up k a b c d ≤ k ↔
      a+b ≥ m ∧ a+b+m ≤ 2*k ∧ c+d ≥ m ∧ m+c+d ≤ 2*k := by
    unfold up lo gap
    omega
  have p := par a b c d
  constructor
  · intro h
    have e : (a+b+c+d)%2=0 := by omega
    specialize p e
    omega
  · rintro ⟨e,hl,hu,hp⟩
    specialize p e
    omega

open Finset

lemma shift (k l u t : ℕ) :
    (∑ m ∈ range (k+1), if t%2=0 ∧ l ≤ m ∧ m+u ≤ k ∧ (m-l)%2=0 then 1 else 0 : ℕ) =
    ∑ m ∈ range (k+1), if t%2=0 ∧ m+(l+u) ≤ k ∧ m%2=0 then 1 else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij' (fun m _ => m-l) (fun m _ => m+l)
  all_goals intros; simp only [mem_filter, mem_range, Nat.add_sub_cancel] at *; try omega

lemma calcSum {k : ℕ} (a b c d : Fin (k+1)) :
    finSum (fun m => su2N k a b m * su2N k m c d) =
    ∑ m ∈ range (k+1), if (a.val+b.val+c.val+d.val)%2=0 ∧
      m+(lo a b c d + up k a b c d) ≤ k ∧ m%2=0 then 1 else 0 := by
  rw [fs, ← shift, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro m _
  simp only [su2N, ← bounds k a b c d m (by omega) (by omega)]
  split_ifs <;> simp_all

lemma sa {k : ℕ} (a b c d : Fin (k+1)) :
    finSum (fun m => su2N k a b m * su2N k m c d) =
    finSum (fun m => su2N k a m d * su2N k b c m) := by
  have comm (m : Fin (k+1)) : su2N k a m d = su2N k m a d := by
    unfold su2N
    split_ifs <;> omega
  simp_rw [comm, mul_comm (su2N k _ a d)]
  rw [calcSum, calcSum, width k a b c d (by omega) (by omega) (by omega),
    show a.val+b.val+c.val+d.val = b.val+c.val+a.val+d.val by omega]

def su (k : ℕ) : FusionRing where
  rank := k+1
  unit := ⟨0, by omega⟩
  dual := id
  N := su2N k
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by
    intro i j
    unfold su2N
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  unit_mul_right := by
    intro i j
    unfold su2N
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  assoc := sa
  frobenius_left := by
    intros
    unfold su2N
    simp only [id_eq]
    split_ifs <;> omega
  frobenius_right := by
    intros
    unfold su2N
    simp only [id_eq]
    split_ifs <;> omega

lemma spec (k : ℕ) : IsSU2Verlinde k (su k) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩

lemma adj {k : ℕ} (a : Fin (k+1)) :
    AdjointProp (su k) a ↔ a.val > 0 ∧ a.val%2=0 ∧ 3*a.val ≤ 2*k := by
  change (a ≠ ⟨0, _⟩ ∧ a = a ∧ su2N k a a a ≥ 1) ↔ _
  simp only [su2N, ne_eq, Fin.ext_iff, true_and]
  split_ifs <;> omega

lemma strong (k : ℕ) (hk : k ≥ 3) :
    StrongAdjointProp (su k) ⟨2, by change 2 < k+1; omega⟩ ∧
    ∀ A, StrongAdjointProp (su k) A → A = ⟨2, by change 2 < k+1; omega⟩ := by
  let a : Fin (k+1) := ⟨2, by omega⟩
  refine ⟨⟨(adj a).mpr (by simp [a]; omega), ?_⟩, ?_⟩
  · intro x hx
    change Fin (k+1) at x
    have mid : 0 < x.val ∧ x.val < k := by
      by_contra h
      apply hx
      intro y
      change Fin (k+1) at y
      change su2N k x x y = if y = ⟨0, _⟩ then 1 else 0
      simp only [su2N, Fin.ext_iff]
      split_ifs <;> omega
    change su2N k a x x ≥ 1
    simp only [su2N, a]
    split <;> omega
  · intro x hx
    change Fin (k+1) at x
    let b : Fin (k+1) := ⟨1, by omega⟩
    have hb : ¬ OMA.S_mo_480752.Invertible (su k) b := by
      intro h
      have e := h a
      change su2N k b b a = if a = ⟨0, _⟩ then 1 else 0 at e
      simp only [su2N, a, b, Fin.ext_iff, and_true] at e
      split_ifs at e <;> omega
    have e : su2N k x b b ≥ 1 := hx.2 b hb
    have v := (adj x).mp hx.1
    apply Fin.ext
    change x.val = 2
    simp only [su2N, b] at e
    split at e <;> omega

lemma castval {r s : ℕ} (h : r = s) (x : Fin s) : (h ▸ x : Fin r).val = x.val := by
  subst s
  rfl

lemma noiso (F : FusionRing) (hr : F.rank ≤ 3) (a : Fin F.rank)
    (ha : AdjointProp F a) (k : ℕ) (V : FusionRing)
    (hv : IsSU2Verlinde k V) (e : FusionRingIso F V) : False := by
  have eqr : F.rank = V.rank := by
    simpa using Fintype.card_congr
      (show Fin F.rank ≃ Fin V.rank from ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩)
  have hn : e.toFun a ≠ V.unit := by
    intro h
    apply ha.1
    rw [← e.map_unit] at h
    exact Function.LeftInverse.injective e.left_inv h
  have he : V.N (e.toFun a) (e.toFun a) (e.toFun a) ≥ 1 := by rw [e.map_N]; exact ha.2.2
  obtain ⟨hrank, hu, _, hN⟩ := hv
  generalize e.toFun a = x at hn he
  rw [hu] at hn
  let y : Fin (k+1) := ⟨x.val, by omega⟩
  have ey : (hrank ▸ y : Fin V.rank) = x := by
    apply Fin.ext
    exact castval hrank y
  have hy := hN y y y
  rw [ey] at hy
  rw [hy] at he
  simp only [ne_eq, Fin.ext_iff] at hn
  simp only [su2N, y] at he
  split at he <;> omega

def rep : FusionRing where
  rank := 3
  unit := 0
  dual := id
  N := repS3N
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by decide
  unit_mul_right := by decide
  assoc := by decide
  frobenius_left := by decide
  frobenius_right := by decide

lemma repStrong : StrongAdjointProp rep (⟨2, by decide⟩) := by
  unfold StrongAdjointProp AdjointProp OMA.S_mo_480752.Invertible
  change _ ∧ ∀ x : Fin 3, (¬ ∀ y : Fin 3, repS3N x x y = if y = 0 then 1 else 0) →
    repS3N 2 x x ≥ 1
  decide

def rk (m : ℕ) : FusionRing where
  rank := 2
  unit := 0
  dual := id
  N := rank2N m
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by intro i j; rfl
  unit_mul_right := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  assoc := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [finSum, finSumAux, rank2N]
  frobenius_left := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  frobenius_right := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

lemma rkStrong (m : ℕ) (hm : m ≥ 1) :
    StrongAdjointProp (rk m) ⟨1, by change 1 < 2; decide⟩ := by
  refine ⟨⟨by change (1 : Fin 2) ≠ 0; decide, rfl, hm⟩, ?_⟩
  intro x hx
  change Fin 2 at x
  fin_cases x
  · exfalso
    apply hx
    intro y
    change Fin 2 at y
    fin_cases y <;> rfl
  · exact hm

end OMA.Aux_mo_480752

open OMA.Aux_mo_480752 in
theorem OMA.solution : type_of% @OMA.S_mo_480752.main := by
  refine ⟨obs, fun F p a h => (obs F a h).1 (p a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨h, p⟩ := cyc hn
    exact ⟨cy n, h, p, fun a ha => (obs _ a ha).1 (p a)⟩
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    exact ⟨ty n, tyr⟩
  · intro k _
    refine ⟨su k, spec k, fun _ j => adj j, ?_, fun hk _ => strong k hk⟩
    intro hk a h
    change Fin (k+1) at a
    have := (adj a).mp h
    omega
  · intro k hk
    refine ⟨su k, rfl, spec k, (adj ⟨2, by omega⟩).mpr ?_, (adj ⟨4, by omega⟩).mpr ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro e
      have := congrArg (fun x : Fin (k+1) => x.val) e
      change 4 = 2 at this
      omega
  · exact ⟨rep, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨_, repStrong⟩, noiso rep le_rfl _ repStrong.1⟩
  · intro m hm
    exact ⟨rk m, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨_, rkStrong m hm⟩, noiso (rk m) (by change 2 ≤ 3; decide) _ (rkStrong m hm).1⟩
