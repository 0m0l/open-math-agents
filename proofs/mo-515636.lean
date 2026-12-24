import OMAStatements.S_mo_515636
import Mathlib

namespace OMA.S_mo_515636

noncomputable section
open Finset
open scoped Classical

/-- Place the roots in progressively shifted subintervals, away from the finite
query set. A clipped ramp interpolates between the two affine replies. -/
theorem hard (N : ℕ) (S : Finset ℝ) :
    ∃ (z : ℕ → ℝ) (f : ℕ → ℝ → ℝ),
      (∀ i < N, (i:ℝ) < z i ∧ z i < (i:ℝ)+1 ∧ StrictMono (f i) ∧
        Continuous (f i) ∧ f i (z i) = 0 ∧
        ∀ x ∈ S, f i x = if z i ≤ x then x+1 else x-(N:ℝ)-1) ∧
      (∀ i j : ℕ, i < j → j < N → z i + 1 < z j) := by
  have hd : 0 < (N:ℝ)+1 := by positivity
  have gap (i : ℕ) : (i:ℝ) + i/((N:ℝ)+1) < (i:ℝ) + ((i:ℝ)+1)/((N:ℝ)+1) :=
    add_lt_add_right (div_lt_div_of_pos_right (by linarith) hd) _
  -- For interval avoidance, use the Mathlib equivalent of exists_mem_Ioo_not_mem.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-368201.lean#L291-L296 (via LTS Wiki)
  choose z hz hn using fun i => (Set.Ioo_infinite (gap i)).exists_notMem_finset S
  choose r hr hball using fun i => Metric.isOpen_iff.mp S.isClosed.isOpen_compl (z i) (hn i)
  let c (i : ℕ) := ((N:ℝ)+1) / r i
  let f (i : ℕ) (x : ℝ) := x - z i +
    max (z i - N - 1) (min (z i + 1) (c i * (x - z i)))
  refine ⟨z, f, ?_, ?_⟩
  · intro i hi
    have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    have hl : (i:ℝ) < z i :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hz i).1
    have hu : z i < (i:ℝ)+1 :=
      (hz i).2.trans_le (add_le_add le_rfl ((div_le_one hd).mpr (by linarith)))
    have hp : 0 < z i := lt_of_le_of_lt (by positivity) hl
    have hc : 0 ≤ c i := (div_pos hd (hr i)).le
    refine ⟨hl, hu, ?_, ?_, ?_, ?_⟩
    · intro x y h
      exact add_lt_add_of_lt_of_le (sub_lt_sub_right h _) (max_le_max le_rfl
        (min_le_min le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right h.le _) hc)))
    · unfold f
      fun_prop
    · dsimp only [f]
      rw [sub_self, mul_zero, min_eq_right (by linarith), max_eq_right (by linarith), add_zero]
    · intro x hx
      have dist : r i ≤ |x - z i| := by
        by_contra! h
        rw [← Real.dist_eq] at h
        exact hball i (Metric.mem_ball.mpr h) hx
      have scale : c i * r i = (N:ℝ)+1 := div_mul_cancel₀ _ (hr i).ne'
      dsimp only [f]
      split
      · next h =>
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at dist
        have hmul := mul_le_mul_of_nonneg_left dist hc
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · next h =>
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))] at dist
        have hmul := mul_le_mul_of_nonneg_left dist hc
        rw [mul_neg] at hmul
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
        ring
  · intro i j hij _
    have h : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith [(hz i).2, (hz j).1, div_le_div_of_nonneg_right h hd.le]

namespace Oracle

/-- Restrict the infinite branching factor to the two prescribed affine replies. -/
private def probes (N : ℕ) : Alg → Finset ℝ
  | .done _ _ => ∅
  | .ask x next => insert x (probes N (next (x+1)) ∪ probes N (next (x-(N:ℝ)-1)))

private def cut (N : ℕ) (z : ℕ → ℝ) (x : ℝ) : ℕ :=
  Nat.find (show ∃ j : ℕ, j = N ∨ x < z j from ⟨N, Or.inl rfl⟩)

private def label (N : ℕ) (z : ℕ → ℝ) (a b : ℝ) : ℕ :=
  if h : ∃ i < N, a ≤ z i ∧ z i ≤ b then Nat.find h else 0

private def restrictTree (N : ℕ) (z : ℕ → ℝ) : Alg → Tree
  | .done a b => .leaf (label N z a b)
  | .ask x next => .split (cut N z x)
      (restrictTree N z (next (x+1))) (restrictTree N z (next (x-(N:ℝ)-1)))

variable {N : ℕ} {z : ℕ → ℝ} {i : ℕ}

private theorem cut_spec (hi : i < N) (gap : ∀ i j : ℕ, i < j → j < N → z i + 1 < z j)
    (x : ℝ) : i < cut N z x ↔ z i ≤ x := by
  have ex : ∃ j : ℕ, j = N ∨ x < z j := ⟨N, Or.inl rfl⟩
  change i < Nat.find ex ↔ _
  constructor
  · intro h
    exact le_of_not_gt (fun h' => (Nat.find_min ex h) (Or.inr h'))
  · intro hx
    by_contra! hle
    rcases Nat.find_spec ex with h | h
    · omega
    · rcases hle.eq_or_lt with e | e
      · rw [e] at h
        linarith
      · linarith [gap _ _ e hi]

-- The same-transcript induction and tracking query cost are adapted to an oracle
-- with real branches, delegating the split to the ordered roots.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-10864.lean#L428-L435 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-420210.lean#L937-L940 (via LTS Wiki)
private theorem simulate (A : Alg) (hi : i < N)
    (gap : ∀ i j : ℕ, i < j → j < N → z i + 1 < z j)
    (f : ℝ → ℝ) (hm : StrictMono f) (hz : f (z i) = 0)
    (hr : ∀ x ∈ probes N A, f x = if z i ≤ x then x+1 else x-(N:ℝ)-1)
    (hs : Solves N f (A.out f)) :
    (restrictTree N z A).idx i = i ∧ A.cost f = (restrictTree N z A).cost i := by
  induction A with
  | done a b =>
    change Solves N f (a,b) at hs
    obtain ⟨_, _, _, hw, hl, hu⟩ := hs
    have h1 : a ≤ z i := hm.le_iff_le.mp (hl.trans hz.ge)
    have h2 : z i ≤ b := hm.le_iff_le.mp (hz.le.trans hu)
    have ex : ∃ j < N, a ≤ z j ∧ z j ≤ b := ⟨i, hi, h1, h2⟩
    refine ⟨?_, rfl⟩
    change label N z a b = i
    unfold label
    rw [dif_pos ex]
    have hle : Nat.find ex ≤ i := Nat.find_min' ex ⟨hi, h1, h2⟩
    rcases hle.eq_or_lt with e | e
    · exact e
    · change b - a ≤ 1 at hw
      linarith [gap _ _ e hi, (Nat.find_spec ex).2.1]
  | ask x next ih =>
    have hx := hr x (by simp [probes])
    simp only [Alg.out] at hs
    simp only [restrictTree, Tree.idx, Tree.cost, Alg.cost, cut_spec hi gap]
    by_cases h : z i ≤ x
    · rw [if_pos h] at hx
      rw [hx] at hs
      obtain ⟨h1, h2⟩ := ih (x+1)
        (fun t ht => hr t (by simp only [probes]; exact mem_insert_of_mem (mem_union_left _ ht))) hs
      simp only [if_pos h, hx, h1, h2, and_self]
    · rw [if_neg h] at hx
      rw [hx] at hs
      obtain ⟨h1, h2⟩ := ih (x-(N:ℝ)-1)
        (fun t ht => hr t (by simp only [probes]; exact mem_insert_of_mem (mem_union_right _ ht))) hs
      simp only [if_neg h, hx, h1, h2, and_self]

theorem simultaneous (N : ℕ) {J : Type} [Fintype J] (A : J → Alg)
    (ha : ∀ j, (A j).Correct N) :
    ∃ (T : J → Tree) (F : ℕ → ℝ → ℝ), (∀ j, (T j).Valid N) ∧
      ∀ i < N, Cell N i (F i) ∧ StrictMono (F i) ∧
        ∀ j, (A j).cost (F i) = (T j).cost i := by
  obtain ⟨z, F, hF, hg⟩ := hard N (univ.biUnion (fun j => probes N (A j)))
  have cell (i : ℕ) (hi : i < N) : Cell N i (F i) := by
    obtain ⟨hl, hu, hm, hc, hz, _⟩ := hF i hi
    have grid (j : ℕ) : 0 ≤ F i j ↔ i < j := by
      rw [← hz, hm.le_iff_le]
      constructor
      · exact fun h => by exact_mod_cast hl.trans_le h
      · exact fun h => hu.le.trans (by exact_mod_cast h)
    exact ⟨⟨hc.continuousOn, (hm ((Nat.cast_nonneg i).trans_lt hl)).trans_eq hz,
      (grid N).mpr hi⟩, fun j _ => grid j⟩
  let T (j : J) := restrictTree N z (A j)
  have run (i) (hi : i < N) (j : J) :
      (T j).idx i = i ∧ (A j).cost (F i) = (T j).cost i := by
    obtain ⟨_, _, hm, _, hz, hr⟩ := hF i hi
    exact simulate (A j) hi hg (F i) hm hz
      (fun t ht => hr t (mem_biUnion.mpr ⟨j, mem_univ _, ht⟩)) (ha j (F i) (cell i hi).1)
  exact ⟨T, F, fun j i hi => (run i hi j).1, fun i hi =>
    ⟨cell i hi, (hF i hi).2.2.1, fun j => (run i hi j).2⟩⟩

end Oracle

theorem balanced (k : ℕ) : ∃ T : Tree, T.Valid (2^k) ∧ ∀ i < 2^k, T.cost i = k := by
  have aux (a : ℕ) :
      ∃ T : Tree, ∀ i, a ≤ i → i < a + 2^k → T.idx i = i ∧ T.cost i = k := by
    induction k generalizing a with
    | zero =>
      refine ⟨.leaf a, ?_⟩
      intro i hi hi'
      rw [pow_zero] at hi'
      exact ⟨by simp only [Tree.idx]; omega, rfl⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih a
      obtain ⟨r, hr⟩ := ih (a+2^k)
      refine ⟨.split (a+2^k) l r, ?_⟩
      intro i hi hi'
      rw [pow_succ] at hi'
      by_cases h : i < a + 2^k
      · obtain ⟨hi₁, hi₂⟩ := hl i hi h
        simp only [Tree.idx, Tree.cost, if_pos h, hi₁, hi₂, and_self]
      · obtain ⟨hi₁, hi₂⟩ := hr i (le_of_not_gt h) (by omega)
        simp only [Tree.idx, Tree.cost, if_neg h, hi₁, hi₂, and_self]
  obtain ⟨T, hT⟩ := aux 0
  rw [zero_add] at hT
  exact ⟨T, fun i h => (hT i (Nat.zero_le _) h).1, fun i h => (hT i (Nat.zero_le _) h).2⟩

theorem skew (k : ℕ) : ∃ T : Tree, T.Valid (2^k) ∧ T.cost 0 = 1 ∧ ∀ i < 2^k, T.cost i ≤ k+1 := by
  obtain ⟨T, hv, hc⟩ := balanced k
  refine ⟨.split 1 (.leaf 0) T, ?_, rfl, ?_⟩
  · intro i hi
    by_cases h : i < 1
    · have : i = 0 := by omega
      simp [Tree.idx, this]
    · simp [Tree.idx, h, hv i hi]
  · intro i hi
    by_cases h : i < 1 <;> simp [Tree.cost, h, hc i hi]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/wpc-dynamic-optimality.R3.H1.lean#L162-L202 (via LTS Wiki)
private lemma kraft (T : Tree) (S : Finset ℕ) (h : ∀ i ∈ S, T.idx i = i) :
    ∑ i ∈ S, ((2:ℝ)⁻¹)^(T.cost i) ≤ 1 := by
  induction T generalizing S with
  | leaf j =>
    have hsub : S ⊆ {j} := by
      intro i hi
      exact mem_singleton.mpr (h i hi).symm
    have hs : S.card ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
    simpa [Tree.cost] using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hs)
  | split j l r ihl ihr =>
    have hl := ihl (S.filter (fun i => i < j)) (by
      intro i hi
      obtain ⟨hS, hj⟩ := mem_filter.mp hi
      simpa only [Tree.idx, if_pos hj] using h i hS)
    have hr := ihr (S.filter (fun i => ¬ i < j)) (by
      intro i hi
      obtain ⟨hS, hj⟩ := mem_filter.mp hi
      simpa only [Tree.idx, if_neg hj] using h i hS)
    calc
      _ = (∑ i ∈ S with i < j, ((2:ℝ)⁻¹)^(l.cost i)) * (2:ℝ)⁻¹ +
          (∑ i ∈ S with ¬ i < j, ((2:ℝ)⁻¹)^(r.cost i)) * (2:ℝ)⁻¹ := by
        rw [sum_mul, sum_mul, sum_filter, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hj : i < j <;> simp [Tree.cost, hj, pow_succ]
      _ ≤ 1 := by linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos142.erdos_142.variants.lower.R31.H1.R2.H1.R1.H2.lean#L20-L25 (via LTS Wiki)
private lemma dyadic_cost (k d : ℕ) :
    (k:ℝ) + 1 ≤ (2:ℝ)^k * ((2:ℝ)⁻¹)^d + d := by
  rcases le_or_gt d k with hd | hd
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [pow_add, inv_pow, mul_comm ((2:ℝ)^d), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    have h : a + 1 ≤ 2^a := by
      induction a with
      | zero => decide
      | succ a ih => rw [Nat.pow_succ]; omega
    push_cast
    linarith only [show (a:ℝ) + 1 ≤ 2^a by exact_mod_cast h]
  · exact (show (k:ℝ) + 1 ≤ d by exact_mod_cast hd).trans (le_add_of_nonneg_left (by positivity))

theorem uniform (k : ℕ) (T : Tree) (h : T.Valid (2^k)) :
    2^k * k ≤ ∑ i ∈ range (2^k), T.cost i := by
  have hm := kraft T (range (2^k)) (fun i hi => h i (mem_range.mp hi))
  have hs := sum_le_sum (s := range (2^k)) (fun i _ => dyadic_cost k (T.cost i))
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  push_cast at hs
  have hl : (2:ℝ)^k * k ≤ ∑ i ∈ range (2^k), (T.cost i : ℝ) := by
    linarith only [hs, mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^k by positivity)]
  exact_mod_cast hl

theorem capped (k : ℕ) (T : Tree) (h : T.Valid (2^k)) (hc : ∀ i < 2^k, T.cost i ≤ k) :
    ∀ i < 2^k, T.cost i = k := by
  have hl (i : ℕ) (hi : i ∈ range (2^k)) : T.cost i ≤ k := hc i (mem_range.mp hi)
  have he : (∑ i ∈ range (2^k), T.cost i) = ∑ _i ∈ range (2^k), k := by
    refine le_antisymm (sum_le_sum hl) ?_
    rw [sum_const, card_range, smul_eq_mul]
    exact uniform k T h
  exact fun i hi => (sum_eq_sum_iff_of_le hl).mp he i (mem_range.mpr hi)

theorem weighted_skew (k : ℕ) (w : ℕ → ℝ) (hw : ∀ i < 2^k, 0 ≤ w i)
    (hs : ∑ i ∈ range (2^k), w i = 1) :
    TreeBound (2^k) (k+1) w (1+(1-w 0)*k) := by
  obtain ⟨T, hv, hz, hc⟩ := skew k
  refine ⟨T, hv, hc, ?_⟩
  have hzero : 0 ∈ range (2^k) := mem_range.mpr (by positivity)
  rw [← sum_erase_add _ _ hzero] at hs
  have ht : ∑ i ∈ (range (2^k)).erase 0, w i = 1 - w 0 := eq_sub_of_add_eq hs
  rw [← sum_erase_add _ _ hzero, hz, Nat.cast_one, mul_one]
  calc
    _ ≤ (∑ i ∈ (range (2^k)).erase 0, w i * ((k:ℝ)+1)) + w 0 := by
      apply add_le_add_left
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp (mem_erase.mp hi).2
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc i hi') (hw i hi')
    _ = _ := by rw [← sum_mul, ht]; ring

/-- Clip even redundant queries to the current bracket. A query at a known
endpoint still counts as one, preserving the exact cost of each path. -/
private def bracket : Tree → ℕ → ℕ → Alg
  | .leaf _, a, b => .done a b
  | .split k l r, a, b =>
      let p := min b (max a k)
      .ask p (fun y => if 0 ≤ y then bracket l a p else bracket r p b)

-- The cost induction tracks the selected path and the surviving unit bracket together.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-420210.lean#L937-L940 (via LTS Wiki)
private theorem bracket_spec (T : Tree) (f : ℝ → ℝ) (a b : ℕ)
    (hab : a < b) (ha : f a < 0) (hb : 0 ≤ f b)
    (hv : ∀ i, a ≤ i → i < b → T.idx i = i) :
    ∃ i, a ≤ i ∧ i < b ∧ f i < 0 ∧ 0 ≤ f ↑(i+1) ∧
      (bracket T a b).out f = ((i:ℝ), ↑(i+1)) ∧ (bracket T a b).cost f = T.cost i := by
  induction T generalizing a b with
  | leaf j =>
    have e : b = a + 1 := by
      by_contra ne
      have e0 : j = a := hv a le_rfl hab
      have e1 : j = a+1 := hv (a+1) (by omega) (by omega)
      omega
    subst b
    exact ⟨a, le_rfl, hab, ha, hb, rfl, rfl⟩
  | split k l r ihl ihr =>
    let p := min b (max a k)
    have hap : a ≤ p := by unfold p; omega
    have hpb : p ≤ b := min_le_left _ _
    by_cases h : 0 ≤ f p
    · have hne : a ≠ p := fun e => ha.not_ge (e.symm ▸ h)
      have valid (i) (hi : a ≤ i) (hj : i < p) : l.idx i = i := by
        have hik : i < k := by unfold p at hj; omega
        simpa only [Tree.idx, if_pos hik] using hv i hi (hj.trans_le hpb)
      obtain ⟨i,hi,hj,h1,h2,ho,hc⟩ := ihl a p (lt_of_le_of_ne hap hne) ha h valid
      have hik : i < k := by unfold p at hj; omega
      refine ⟨i,hi,hj.trans_le hpb,h1,h2,?_,?_⟩
      · rw [bracket, Alg.out, if_pos h]
        exact ho
      · rw [bracket, Alg.cost, if_pos h, Tree.cost, if_pos hik, hc]
    · have hp : f p < 0 := lt_of_not_ge h
      have hne : p ≠ b := fun e => hp.not_ge (e.symm ▸ hb)
      have valid (i) (hi : p ≤ i) (hj : i < b) : r.idx i = i := by
        have hik : ¬ i < k := by unfold p at hi; omega
        simpa only [Tree.idx, if_neg hik] using hv i (hap.trans hi) hj
      obtain ⟨i,hi,hj,h1,h2,ho,hc⟩ := ihr p b (lt_of_le_of_ne hpb hne) hp hb valid
      have hik : ¬ i < k := by unfold p at hi; omega
      refine ⟨i,hap.trans hi,hj,h1,h2,?_,?_⟩
      · rw [bracket, Alg.out, if_neg h]
        exact ho
      · rw [bracket, Alg.cost, if_neg h, Tree.cost, if_neg hik, hc]

theorem realize {N : ℕ} (hN : 0 < N) (T : Tree) (hT : T.Valid N) :
    ∃ A : Alg, A.Correct N ∧
      (∀ f, Input N f → ∃ i < N, A.cost f = T.cost i) ∧
      (∀ i < N, ∀ f, Cell N i f → A.cost f = T.cost i) := by
  have spec (f : ℝ → ℝ) (hf : Input N f) :=
    bracket_spec T f 0 N hN (by simpa using hf.2.1) hf.2.2 (fun i _ hi => hT i hi)
  refine ⟨bracket T 0 N, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i,_,hi,hl,hu,ho,_⟩ := spec f hf
    rw [ho]
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega), Nat.cast_le.mpr hi,
      by simp, hl.le, hu⟩
  · intro f hf
    obtain ⟨i,_,hi,_,_,_,hc⟩ := spec f hf
    exact ⟨i,hi,hc⟩
  · intro j _ f hf
    obtain ⟨i,_,hi,hl,hu,_,hc⟩ := spec f hf.1
    have h1 : ¬ j < i := fun h => hl.not_ge ((hf.2 i hi.le).mpr h)
    have h2 : j < i+1 := (hf.2 (i+1) hi).mp hu
    rwa [show j = i by omega]

private theorem optimum (N H : ℕ) (w : ℕ → ℝ) (B : ℝ) (hn : 0 < N)
    (_hw : ∀ i < N, 0 ≤ w i) : Robust N H w B ↔ TreeBound N H w B := by
  constructor
  · rintro ⟨A, ha, hcap, htotal⟩
    obtain ⟨T, F, hv, hf⟩ := Oracle.simultaneous N (fun _ : Unit => A) (fun _ => ha)
    refine ⟨T (), hv (), fun i hi => ?_, ?_⟩
    · rw [← (hf i hi).2.2 ()]
      exact hcap _ (hf i hi).1.1
    · refine le_trans ?_ (htotal F (fun i hi => (hf i hi).1))
      apply le_of_eq
      exact sum_congr rfl (fun i hi => by rw [(hf i (mem_range.mp hi)).2.2 ()])
  · rintro ⟨T, ht, hcap, htotal⟩
    obtain ⟨A, ha, hs, hc⟩ := realize hn T ht
    refine ⟨A, ha, ?_, fun F hF => ?_⟩
    · intro f hf
      obtain ⟨i, hi, he⟩ := hs f hf
      exact he.le.trans (hcap i hi)
    · refine le_trans ?_ htotal
      apply le_of_eq
      exact sum_congr rfl (fun i hi => by
        rw [hc i (mem_range.mp hi) _ (hF i (mem_range.mp hi))])

end
end OMA.S_mo_515636

open OMA.S_mo_515636

theorem OMA.solution : type_of% @OMA.S_mo_515636.main := by
  refine ⟨optimum, @Oracle.simultaneous, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨T, hv, hc⟩ := balanced k
    obtain ⟨A, ha, hs, _⟩ := realize (by positivity) T hv
    refine ⟨A, ha, fun f hf => ?_⟩
    obtain ⟨i, hi, he⟩ := hs f hf
    exact he.trans (hc i hi)
  · intro k A hA
    obtain ⟨T, F, hv, hf⟩ := Oracle.simultaneous (2^k) (fun _ : Unit => A) (fun _ => hA)
    refine ⟨F, fun i hi => ⟨(hf i hi).1, (hf i hi).2.1⟩, ?_⟩
    refine le_trans (uniform k (T ()) (hv ())) (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun i hi => ((hf i (Finset.mem_range.mp hi)).2.2 ()).symm)
  · intro k A hA hc i hi
    obtain ⟨T, F, hv, hf⟩ := Oracle.simultaneous (2^k) (fun _ : Unit => A) (fun _ => hA)
    refine ⟨F i, (hf i hi).1, (hf i hi).2.1, ((hf i hi).2.2 ()).trans ?_⟩
    refine capped k (T ()) (hv ()) ?_ i hi
    intro j hj
    rw [← (hf j hj).2.2 ()]
    exact hc _ (hf j hj).1.1
  · intro k w hw hs
    exact (optimum _ _ _ _ (by positivity) hw).mpr (weighted_skew k w hw hs)
  · intro k
    obtain ⟨T, hv, hz, hc⟩ := skew k
    obtain ⟨A, ha, hs, hp⟩ := realize (by positivity) T hv
    have hpos : 0 < 2^k := by positivity
    refine ⟨A, ha, fun f hf => ?_, fun f hf => (hp 0 hpos _ hf).trans hz⟩
    obtain ⟨i, hi, he⟩ := hs f hf
    exact he.le.trans (hc i hi)
