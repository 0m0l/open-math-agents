import OMAReductions.R_mo_488583_R1

/- Manfred Weis, MO 488583. The first proof and reduction are signed receipts
21933 and 21934. We replace the common internal spacing bound by independent
diameter bounds at the two separating gaps. -/

open OMA.S_mo_488583 Finset

namespace CliqueIntervals

private theorem isolated {M : Type*} [Dist M] {n k : ℕ} (x : Fin n → M)
    (S : Finset (Fin n)) (size : S.card = k+1)
    (inside : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∉ S, dist (x i) (x j) < dist (x i) (x u))
    (guard : ∀ u ∉ S, ∃ G : Finset (Fin n), k+1 ≤ G.card ∧
      ∀ a ∈ G, ∀ i ∈ S, dist (x u) (x a) < dist (x u) (x i)) :
    HasCliqueComponent x k := by
  classical
  let rank (i j : Fin n) := univ.filter fun a : Fin n => a ≠ i ∧
    (dist (x i) (x a) < dist (x i) (x j) ∨ dist (x i) (x a) = dist (x i) (x j) ∧ a < j)
  have exclude {i j} (G : Finset (Fin n)) (sz : k+1 ≤ G.card)
      (h : ∀ a ∈ G, dist (x i) (x a) < dist (x i) (x j)) : ¬ chooses x k i j := by
    rintro ⟨_, hj⟩
    change (rank i j).card < k at hj
    have sub : G.erase i ⊆ rank i j := fun a ha =>
      mem_filter.mpr ⟨mem_univ _, (mem_erase.mp ha).1, Or.inl (h a (mem_erase.mp ha).2)⟩
    have := card_le_card sub
    have := G.pred_card_le_card_erase (a := i)
    omega
  refine ⟨S, size, ?_, ?_⟩
  · intro i hi j hj hij
    refine Or.inl ⟨hij, ?_⟩
    change (rank i j).card < k
    have sub : rank i j ⊆ (S.erase i).erase j := by
      intro a ha
      have prior := (mem_filter.mp ha).2
      have farther := inside i hi j hj a
      simp only [mem_erase]
      grind
    have h := (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩))
    simpa [card_erase_of_mem hi, size] using h
  · intro i hi u hu
    obtain ⟨G, sz, hG⟩ := guard u hu
    exact fun edge => edge.elim (exclude S size.ge (fun j hj => inside i hi j hj u hu))
      (exclude G sz (fun j hj => hG j hj i hi))

/-- Each gap need only exceed the diameters of its two neighboring groups.
The guard groups may contain more than k+1 vertices. -/
theorem diameter_test {n k : ℕ} (x : Fin n → ℝ) (L C R : Finset (Fin n))
    (ls : k+1 ≤ L.card) (cs : C.card = k+1) (rs : k+1 ≤ R.card)
    {a b c d e f : ℝ}
    (l : ∀ i ∈ L, a ≤ x i ∧ x i ≤ b) (m : ∀ i ∈ C, c ≤ x i ∧ x i ≤ d)
    (r : ∀ i ∈ R, e ≤ x i ∧ x i ≤ f)
    (outer : ∀ u ∉ C, x u ≤ b ∨ e ≤ x u)
    (left : max (b-a) (d-c) < c-b) (right : max (d-c) (f-e) < e-d) :
    HasCliqueComponent x k := by
  rw [max_lt_iff] at left right
  apply isolated x C cs
  · intro i hi j hj u hu
    obtain ⟨_, _⟩ := m i hi
    obtain ⟨_, _⟩ := m j hj
    rcases outer u hu with h | h <;> rw [Real.dist_eq, Real.dist_eq, abs_lt] <;>
      constructor <;> linarith [le_abs_self (x i-x u), neg_le_abs (x i-x u)]
  · intro u hu
    rcases outer u hu with h | h
    case' inl =>
      refine ⟨L, ls, fun j hj i hi => ?_⟩
      obtain ⟨_, _⟩ := l j hj
    case' inr =>
      refine ⟨R, rs, fun j hj i hi => ?_⟩
      obtain ⟨_, _⟩ := r j hj
    all_goals
      obtain ⟨_, _⟩ := m i hi
      rw [Real.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_abs_self (x u-x i), neg_le_abs (x u-x i)]

/-- With equality at both cuts, the six equally spaced points form a connected path.
More generally, for any positive k take three runs of k+1 integers at unit spacing,
with a gap of exactly k between runs. Every point after the first chooses its
predecessor. Indeed, if their distance is g, all earlier points are farther, and
at most g-1 later integers are strictly closer. A later point at distance g loses
the index tie. Since g ≤ k, consecutive edges connect all 3(k+1) vertices. -/
theorem equality_obstruction : ¬ HasCliqueComponent (fun i : Fin 6 => (i.val : ℝ)) 1 := by
  classical
  rintro ⟨S, size, _, sep⟩
  have cut : ∀ T : Finset (Fin 6), T.card = 2 → ∃ i : Fin 5, ¬(i.succ ∈ T ↔ i.castSucc ∈ T) := by decide
  obtain ⟨i,h⟩ := cut S size
  have edge : chooses (fun j : Fin 6 => (j.val : ℝ)) 1 i.succ i.castSucc := by
    refine ⟨Fin.castSucc_lt_succ.ne', ?_⟩
    rw [Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff]
    intro j _
    fin_cases i <;> fin_cases j <;> norm_num [Real.dist_eq, Fin.succ, Fin.castSucc] <;> decide
  apply h
  constructor <;> intro hi <;> by_contra hn
  · exact sep _ hi _ hn (.inl edge)
  · exact sep _ hi _ hn (.inr edge)

private theorem span (f : ℕ → ℝ) (a k : ℕ) (s : ℝ)
    (h : ∀ i, a ≤ i → i < a+k → f (i+1)-f i ≤ s) : f (a+k)-f a ≤ k*s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := ih (fun i l u => h i l (by omega))
    have := h (a+k) (by omega) (by omega)
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    linarith

end CliqueIntervals

open CliqueIntervals

theorem OMA.solution : OMA.R_mo_488583_R1.H1 := by
  classical
  rintro n k hk x ⟨σ,b,s,sorted,room,_,gaps⟩
  let c := b+k+1
  let r := b+2*(k+1)
  have hc : c = b+k+1 := rfl
  have hr : r = c+k+1 := by dsimp [r,c]; omega
  let f (t : ℕ) := if h : t < n then x (σ ⟨t,h⟩) else 0
  have order {i j : ℕ} (ij : i ≤ j) (hn : j < n) : f i ≤ f j := by
    simpa [f,hn,ij.trans_lt hn] using sorted (show (⟨i,ij.trans_lt hn⟩ : Fin n) ≤ ⟨j,hn⟩ from ij)
  have step (i : ℕ) (lo : b ≤ i) (hi : i+1 < b+3*(k+1)) :
      if i+1 = c ∨ i+1 = r then k*s < f (i+1)-f i else f (i+1)-f i ≤ s := by
    have h : i+1 < n := by omega
    simpa [f,c,r,h,show i<n by omega] using gaps ⟨i,by omega⟩ ⟨i+1,h⟩ rfl lo hi
  have width (a : ℕ) (ha : a=b ∨ a=c ∨ a=r) : f (a+k)-f a ≤ k*s := by
    apply span
    intro i lo hi
    simpa [if_neg (show ¬(i+1=c ∨ i+1=r) by omega)] using step i (by omega) (by omega)
  let block (a : ℕ) (h : a+k<n) := (Icc (⟨a,by omega⟩ : Fin n) ⟨a+k,h⟩).map σ.toEmbedding
  have size (a : ℕ) (h : a+k<n) : (block a h).card=k+1 := by simp [block,Fin.card_Icc]; omega
  have mem (a : ℕ) (h : a+k<n) (u : Fin n) :
      u ∈ block a h ↔ a ≤ (σ.symm u).val ∧ (σ.symm u).val ≤ a+k := by
    simp only [block,mem_map_equiv,mem_Icc]; rfl
  have val (u : Fin n) : f (σ.symm u).val = x u := by simp [f]
  have bounds (a : ℕ) (h : a+k<n) (u) (hu : u ∈ block a h) : f a ≤ x u ∧ x u ≤ f (a+k) := by
    rw [← val u]
    obtain ⟨l,v⟩ := (mem a h u).mp hu
    exact ⟨order l (σ.symm u).isLt, order v h⟩
  apply diameter_test x _ _ _ (size b (by omega)).ge (size c (by omega)) (size r (by omega)).ge
    (bounds b _) (bounds c _) (bounds r _)
  · intro u hu
    rw [mem] at hu
    rw [← val u]
    by_cases h : (σ.symm u).val < c
    · exact Or.inl (order (by omega) (by omega))
    · exact Or.inr (order (by omega) (σ.symm u).isLt)
  · apply (max_le (width b (by simp)) (width c (by simp))).trans_lt
    simpa [← hc] using step (b+k) (by omega) (by omega)
  · apply (max_le (width c (by simp)) (width r (by simp))).trans_lt
    simpa [← hr] using step (c+k) (by omega) (by omega)
