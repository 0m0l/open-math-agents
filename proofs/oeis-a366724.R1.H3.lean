import OMAReductions.R_oeis_a366724_R1

-- Step oeis-a366724.R1.H3: hypothesis H3 of reduction oeis-a366724.R1
-- Credit: @SNHazelMak
-- The single-phase bound single_phase below is copied verbatim (renamespaced) from the accepted
-- reduction reductions/oeis-a366724.R2.lean, where it is proved without hypotheses. Its statement
-- is exactly H3 of oeis-a366724.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74f0e35991bd8a53fb6376fcae3196d7019e0dc6/reductions/oeis-a366724.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273426

namespace OMA.R_oeis_a366724_R1_H3_proof

open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem single_phase :
    ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
        t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
        ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
          (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
            t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
          t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1) := by
  let walk (g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, g i

  have walk_add {g : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) :
      walk g a + ∑ i ∈ Ico a b, g i = walk g b :=
    sum_range_add_sum_Ico g hab

  have walk_mono (g : ℕ → ℕ) : Monotone (walk g) := by
    intro a b h
    exact (Nat.le_add_right _ _).trans_eq (walk_add h)

  have sum_const_gap (a b D : ℕ) : (∑ _i ∈ Ico a b, D) = (b-a)*D := by
    rw [sum_const, Nat.card_Ico, Nat.nsmul_eq_mul]

  have walk_upper {g : ℕ → ℕ} {a b D : ℕ} (hab : a ≤ b)
      (h : ∀ i, a ≤ i → i < b → g i ≤ D) :
      walk g b ≤ walk g a + (b-a)*D := by
    rw [← walk_add hab, ← sum_const_gap]
    exact Nat.add_le_add_left (sum_le_sum fun i hi ↦ h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) _

  -- In equal-sum adjacent intervals the length cannot decrease. Equality forces every gap in both intervals to equal the common boundary value.
  have adjacent {g : ℕ → ℕ} (hg : Antitone g) {a b c m : ℕ}
      (ab : a < b) (bc : b < c) (pos : 0 < g b)
      (left : walk g a + m = walk g b) (right : walk g b + m = walk g c) :
      b-a ≤ c-b ∧ (b-a = c-b →
        m = (b-a)*g b ∧ ∀ i, a ≤ i → i < c → g i = g b) := by
    have sumL : (∑ i ∈ Ico a b, g i) = m := Nat.add_left_cancel ((walk_add ab.le).trans left.symm)
    have sumR : (∑ i ∈ Ico b c, g i) = m := Nat.add_left_cancel ((walk_add bc.le).trans right.symm)
    have lb : ∀ i ∈ Ico a b, g b ≤ g i :=
      fun i hi ↦ hg (mem_Ico.mp hi).2.le
    have ub : ∀ i ∈ Ico b c, g i ≤ g b :=
      fun i hi ↦ hg (mem_Ico.mp hi).1
    have le₁ : (b-a)*g b ≤ m := by
      rw [← sum_const_gap, ← sumL]
      exact sum_le_sum lb
    have le₂ : m ≤ (c-b)*g b := by
      rw [← sum_const_gap, ← sumR]
      exact sum_le_sum ub
    refine ⟨Nat.le_of_mul_le_mul_right (le₁.trans le₂) pos, ?_⟩
    intro heq
    have hval := le₁.antisymm (heq.symm ▸ le₂ : m ≤ (b-a)*g b)
    refine ⟨hval.symm, ?_⟩
    have xl := (sum_eq_sum_iff_of_le lb).mp
      ((sum_const_gap a b (g b)).trans (hval.trans sumL.symm))
    have xr := (sum_eq_sum_iff_of_le ub).mp
      (sumR.trans (hval.symm.trans (by rw [sum_const_gap, heq])))
    intro i ai ic
    rcases lt_or_ge i b with ib | bi
    · exact (xl i (mem_Ico.mpr ⟨ai, ib⟩)).symm
    · exact xr i (mem_Ico.mpr ⟨bi, ic⟩)

  -- A count of the gaps prior to row s.
  let tri (s : ℕ) : ℕ := ∑ i ∈ range s, i

  have tri_zero : tri 0 = 0 := rfl

  have tri_succ (s : ℕ) : tri (s+1) = tri s + s := by
    simp only [tri, sum_range_succ]

  have tri_mono : Monotone tri :=
    monotone_nat_of_le_succ fun n ↦ by rw [tri_succ]; omega

  have twice_tri (n : ℕ) : 2 * tri (n+1) = (n+1)*n := by
    unfold tri
    rw [Nat.mul_comm, sum_range_id_mul_two, Nat.add_sub_cancel]

  -- The span of a suffix using gaps of sizes at most D and multiplicity at most L is bounded by the weighted capacity of the available levels.
  have suffix_bound {g : ℕ → ℕ} (hg : Antitone g) {N L : ℕ}
      (drop : ∀ x, x+L < N → g (x+L) < g x)
      {a D : ℕ} (an : a ≤ N) (ha : g a ≤ D) :
      walk g N ≤ walk g a + L * tri (D+1) := by
    induction D generalizing a with
    | zero =>
      have b := walk_upper (g := g) (D := 0) an fun i ai _ ↦ (hg ai).trans ha
      simpa [tri] using b
    | succ D ih =>
      rw [tri_succ (D+1), Nat.mul_add]
      by_cases h : a+L < N
      · have small : g (a+L) ≤ D := by have := drop a h; omega
        have u := ih h.le small
        have v := walk_upper (g := g) (D := D+1) (Nat.le_add_right a L)
          fun k ak _ ↦ (hg ak).trans ha
        rw [Nat.add_sub_cancel_left] at v
        omega
      · have v := walk_upper (g := g) (D := D+1) an fun k ak _ ↦ (hg ak).trans ha
        have q := Nat.mul_le_mul_right (D+1) (show N-a ≤ L by omega)
        omega

  -- A strict increase at every step would already need 1+...+j gaps.
  have force_tie {u : ℕ → ℕ} {j : ℕ}
      (inc : ∀ i < j, u i < u (i+1))
      (mono : ∀ i, i+1 < j → u (i+1)-u i ≤ u (i+2)-u (i+1))
      (small : u j < tri (j+1)) :
      ∃ i, i+1 < j ∧ u (i+1)-u i = u (i+2)-u (i+1) ∧ i < u (i+1)-u i := by
    by_contra h
    have grow : ∀ i < j, i < u (i+1)-u i := by
      intro i
      induction i with
      | zero => intro h0; have := inc 0 h0; omega
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        have b := mono i hi
        have c : u (i+1)-u i ≠ u (i+2)-u (i+1) := fun eq ↦ h ⟨i, hi, eq, a⟩
        change i+1 < u (i+2) - u (i+1)
        omega
    have bound : ∀ i ≤ j, tri (i+1) ≤ u i := by
      intro i
      induction i with
      | zero => simp [tri_succ, tri_zero]
      | succ i ih =>
        intro hi
        have a := ih (by omega)
        have b := grow i hi
        rw [tri_succ (i+1)]
        omega
    exact (not_lt_of_ge (bound j le_rfl)) small

  -- Choose the ranks of the points of the progression in increasing order.
  have rank_path {g : ℕ → ℕ} {t m j N : ℕ}
      (hm : 0 < m) (last : j*m ≤ t)
      (h : ∀ i ≤ j, ∃ a ≤ N, walk g a = t-i*m) :
      ∃ u : ℕ → ℕ, (∀ i ≤ j, u i ≤ N) ∧
        (∀ i < j, u i < u (i+1)) ∧
        (∀ i ≤ j, walk g (u i) = t-j*m+i*m) := by
    have owned : ∀ i, ∃ a ≤ N, walk g a = t-(j-i)*m :=
      fun i ↦ h (j-i) (Nat.sub_le _ _)
    choose u bound val using owned
    have values : ∀ i ≤ j, walk g (u i) = t-j*m+i*m := by
      intro i hi
      rw [val, Nat.sub_mul]
      have := Nat.mul_le_mul_right m hi
      omega
    refine ⟨u, fun i _ ↦ bound i, ?_, values⟩
    intro i hi
    by_contra! bad
    have le := walk_mono g bad
    rw [values _ hi, values i hi.le, Nat.succ_mul] at le
    omega

  have rank_step {g u : ℕ → ℕ} {m t j : ℕ}
      (values : ∀ i ≤ j, walk g (u i) = t+i*m) (i : ℕ) (hi : i < j) :
      walk g (u i)+m = walk g (u (i+1)) := by
    rw [values i hi.le, values (i+1) hi, Nat.succ_mul, add_assoc]

  -- Counting the capacity at each remaining level bounds the tail of a progression.
  have tail_budget {g u : ℕ → ℕ} {m t j N i r D : ℕ}
      (hg : Antitone g) (drop : ∀ x, x+(j-1)<N → g (x+(j-1)) < g x)
      (values : ∀ a ≤ j, walk g (u a) = t+a*m)
      (bound : ∀ a ≤ j, u a ≤ N)
      (hi : i ≤ j) (start : g (u i) = D) (hD : 0 < D) (step : m = r*D) :
      2*((j-i)*r) ≤ (j-1)*(D+1) := by
    have h := (walk_mono g (bound j le_rfl)).trans
      (suffix_bound hg drop (bound i hi) start.le)
    rw [values j le_rfl, values i hi] at h
    have a : (j-i)*m ≤ (j-1)*tri (D+1) := by
      rw [Nat.sub_mul]
      omega
    apply Nat.le_of_mul_le_mul_right _ hD
    calc
      2 * ((j-i)*r) * D = 2 * ((j-i)*m) := by rw [step]; ring
      _ ≤ 2 * ((j-1)*tri (D+1)) := Nat.mul_le_mul_left _ a
      _ = (j-1)*(D+1)*D := by
        rw [mul_left_comm, twice_tri]
        ring
  let span (k s : ℕ) := ∑ q ∈ range s, q*(k+1-q)

  have span_succ (k s : ℕ) : span k (s+1) = span k s + s*(k+1-s) := by
    simp only [span, sum_range_succ]

  have span_mono (k : ℕ) : Monotone (span k) :=
    monotone_nat_of_le_succ fun n ↦ by rw [span_succ]; omega

  have hasLayer (i : ℕ) : ∃ s : ℕ, i < tri (s+1) :=
    ⟨i+1, by rw [tri_succ (i+1)]; omega⟩

  -- Row of the gap numbered i, with gaps numbered from zero.
  let layer (i : ℕ) := Nat.find (hasLayer i)

  have upper (i : ℕ) : i < tri (layer i + 1) := Nat.find_spec (hasLayer i)

  have layer_le {i s : ℕ} (h : i < tri (s+1)) : layer i ≤ s :=
    Nat.find_min' (hasLayer i) h

  have lower (i : ℕ) : tri (layer i) ≤ i := by
    cases h : layer i with
    | zero => rw [tri_zero]; omega
    | succ s =>
      by_contra! hi
      have := layer_le hi
      omega

  have layer_pos (i : ℕ) : 0 < layer i := by
    by_contra! h
    have hi := upper i
    rw [show layer i = 0 by omega, tri_succ, tri_zero] at hi
    omega

  have layer_mono : Monotone layer := by
    intro i j h
    exact layer_le (h.trans_lt (upper j))

  have le_layer {i s : ℕ} (h : tri s ≤ i) : s ≤ layer i := by
    by_contra! lt
    exact (upper i).not_ge ((tri_mono lt).trans h)

  have layer_exact {i s : ℕ} (a : tri s ≤ i) (b : i < tri (s+1)) : layer i = s :=
    le_antisymm (layer_le b) (le_layer a)

  let gap (k i : ℕ) := k + 1 - layer i

  have gap_anti (k : ℕ) : Antitone (gap k) := by
    intro i j h
    exact Nat.sub_le_sub_left (layer_mono h) _

  have partial_row (k s r : ℕ) (hr : r ≤ s) :
      walk (gap k) (tri s+r) = walk (gap k) (tri s) + r*(k+1-s) := by
    unfold walk
    rw [sum_range_add]
    have e : ∀ i ∈ range r, gap k (tri s+i) = k+1-s := by
      intro i hi
      have := mem_range.mp hi
      unfold gap
      rw [layer_exact (s := s) (by omega) (by rw [tri_succ]; omega)]
    rw [sum_eq_card_nsmul e, card_range, Nat.nsmul_eq_mul]

  have start_row (k s : ℕ) : walk (gap k) (tri s) = span k s := by
    induction s with
    | zero => simp [walk, span, tri_zero]
    | succ s ih => rw [tri_succ, partial_row k s s le_rfl, ih, span_succ]

  have boundary (k s r : ℕ) (hr : r ≤ s) :
      walk (gap k) (tri s+r) = span k s + r*(k+1-s) := by
    rw [partial_row k s r hr, start_row]

  let cutoff (k j : ℕ) := tri j + if j=k then 1 else j-1

  let tip (k j : ℕ) := span k j + (j-1)*(k+1-j)

  have cutoff_lt {k j : ℕ} (hj : 2 ≤ j) : cutoff k j < tri (j+1) := by
    unfold cutoff
    rw [tri_succ]
    split <;> omega

  have below_cutoff {k j i : ℕ} (hj : 2 ≤ j) (hi : i < cutoff k j) :
      layer i ≤ j :=
    layer_le (hi.trans (cutoff_lt hj))

  have gap_pos {k j i : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) (hi : i < cutoff k j) :
      0 < gap k i := by
    have := below_cutoff hj hi
    unfold gap
    omega

  have drop {k j : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
      ∀ x, x+(j-1) < cutoff k j → gap k (x+(j-1)) < gap k x := by
    intro x hx
    have a := lower x
    have b := upper (x+(j-1))
    have c := below_cutoff hj hx
    have strict : layer x < layer (x+(j-1)) := by
      by_contra! bad
      have eq := bad.antisymm (layer_mono (Nat.le_add_right x (j-1)))
      rw [eq,tri_succ] at b
      unfold cutoff at hx
      by_cases t : layer x = j
      · rw [t] at a; split at hx <;> omega
      · omega
    unfold gap
    omega

  -- The three cases for an allowed offset in the proposed reduction.
  let terminal (k x : ℕ) : Prop :=
    x = 0 ∨ (∃ s r : ℕ, 1 ≤ s ∧ s < k ∧ r < s ∧
      x = span k s + (r+1)*(k+1-s)) ∨ x = span k k + 1

  have tip_lt_next {k j : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
      tip k j < span k (j+1) := by
    have h := Nat.mul_lt_mul_of_pos_right (show j-1<j by omega)
      (show 0<k+1-j by omega)
    unfold tip
    rw [span_succ]
    omega

  -- Recover a rank from a block end, including the special final copy.
  have terminal_rank {k j x : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
      (hx : x ≤ tip k j) (ht : terminal k x) :
      ∃ b ≤ cutoff k j, walk (gap k) b = x := by
    rcases ht with rfl | ⟨s,r,hs,sk,rs,rfl⟩ | rfl
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have sj : s ≤ j := by
        by_contra! h
        have u : span k (j+1) ≤ span k s := span_mono k h
        have v := tip_lt_next hj jk
        omega
      refine ⟨tri s + (r+1), ?_, boundary k s (r+1) rs⟩
      rcases lt_or_eq_of_le sj with lt | eq
      · have := tri_mono lt
        rw [tri_succ] at this
        unfold cutoff
        omega
      · subst s
        unfold tip at hx
        have q : r+1 ≤ j-1 := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hx)
          (show 0 < k+1-j by omega)
        simp [cutoff, ne_of_lt sk, q]
    · have eq : j = k := by
        by_contra hjk
        have := span_mono k (show j+1≤k by omega)
        have := tip_lt_next hj jk
        omega
      subst j
      refine ⟨tri k+1, by simp [cutoff], ?_⟩
      rw [boundary k k 1 (by omega)]
      simp

  have rank_terminal {k j b : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
      (hb : b ≤ cutoff k j) :
      walk (gap k) b ≤ tip k j ∧ terminal k (walk (gap k) b) := by
    constructor
    · apply (walk_mono (gap k) hb).trans
      unfold cutoff tip
      rw [boundary k j _ (by split <;> omega)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by split <;> omega)) _
    · cases b with
      | zero => exact Or.inl rfl
      | succ a =>
        let s := layer a
        have lb : tri s ≤ a := lower a
        have ub : a < tri s + s := by rw [← tri_succ]; exact upper a
        have sj : s ≤ j := below_cutoff hj hb
        have eq : a+1 = tri s + (a-tri s+1) := by omega
        rw [eq, boundary k s _ (by omega)]
        by_cases sk : s < k
        · exact Or.inr (Or.inl ⟨s,a-tri s,layer_pos a,sk,by omega,rfl⟩)
        · have eq₁ : j=k := by omega
          have eq₂ : s=k := by omega
          unfold cutoff at hb
          rw [if_pos eq₁, eq₁] at hb
          rw [eq₂] at lb ⊢
          have : a-tri k = 0 := by omega
          exact Or.inr (Or.inr (by simp [this]))

  have prefix_iff {k j x : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) :
      x ≤ tip k j ∧ terminal k x ↔ ∃ b ≤ cutoff k j, walk (gap k) b = x := by
    constructor
    · exact fun h ↦ terminal_rank hj jk h.1 h.2
    · rintro ⟨b,hb,rfl⟩
      exact rank_terminal hj jk hb
  -- A shorter preceding step cannot reach the tied row if r ≤ D.
  have no_incoming {k s a p r D : ℕ} (hD : k+1-s = D) (sz : 2*r ≤ s)
      (hs : tri s ≤ a) (hp : p ≤ a) (short : a-p < r) (small : r ≤ D)
      (same : walk (gap k) p + r*D = walk (gap k) a) : False := by
    have back : tri (s-1) ≤ p := by
      have v := tri_succ (s-1)
      rw [Nat.sub_add_cancel (show 1 ≤ s by omega)] at v
      omega
    have step : ∀ i, p ≤ i → i < a → gap k i ≤ D+1 := by
      intro i pi _
      have := le_layer (back.trans pi)
      unfold gap
      omega
    have up := walk_upper hp step
    have lt : (a-p)*(D+1) < r*D := by
      have := Nat.mul_le_mul_right D short
      rw [Nat.succ_mul] at this
      rw [Nat.mul_succ]
      omega
    omega

  -- If the common step is small, it cannot cross the next drop in the gap size.
  have stay_in_row {k j s r D x y : ℕ} (hj : 2 ≤ j) (jk : j ≤ k)
      (hD : k+1-s = D) (hr : 0 < r) (hs : 2*r ≤ s) (hsmall : 2*r ≤ D)
      (xl : tri s ≤ x) (xu : x ≤ tri (s+1)) (yb : y ≤ cutoff k j)
      (step : walk (gap k) x + r*D = walk (gap k) y) :
      y ≤ tri (s+1) := by
    by_contra! past
    have sj : s < j := by
      by_contra! h
      have cmp : tri (j+1) ≤ tri (s+1) := tri_mono (Nat.succ_le_succ h)
      have ub := cutoff_lt (k := k) hj
      omega
    have next : k+1-(s+1) = D-1 := by omega
    have cap : y < tri (s+1) + 2*r := by
      by_cases two : D = 2
      · have eq : j = k := by omega
        have e : s+1 = k := by omega
        unfold cutoff at yb
        rw [if_pos eq,eq] at yb
        rw [e]
        omega
      · by_contra! bad
        have u := (walk_mono (gap k) xu)
        have v := walk_mono (gap k) bad
        rw [partial_row k (s+1) (2*r) (by omega), next] at v
        have higher : r*D < 2*r*(D-1) := by
          have b := Nat.mul_lt_mul_of_pos_left (show D < 2*(D-1) by omega) hr
          nlinarith
        omega
    let u := x - tri s
    let l := y - tri (s+1)
    have ur : u ≤ s := by rw [tri_succ] at xu; unfold u; omega
    have lr : l < 2*r := by unfold l; omega
    have lp : 0 < l := by unfold l; omega
    have vx : walk (gap k) x = walk (gap k) (tri s) + u*D := by
      have eq := partial_row k s u ur
      rw [hD, show tri s+u=x by unfold u; omega] at eq
      exact eq
    have vy : walk (gap k) y = walk (gap k) (tri s) + s*D + l*(D-1) := by
      have eq := partial_row k (s+1) l (by omega)
      rw [next, show tri (s+1)+l=y by unfold l; omega] at eq
      rw [eq,tri_succ,partial_row k s s le_rfl,hD]
    rw [vx,vy] at step
    have mul : l*(D-1)+l=l*D := by
      rw [← Nat.mul_succ, show (D-1).succ = D by omega]
    have dd : D ∣ l := by
      refine ⟨s+l-(u+r), ?_⟩
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_comm D s, Nat.mul_comm D l,
        Nat.mul_comm D u, Nat.mul_comm D r]
      omega
    have := Nat.le_of_dvd lp dd
    omega

  -- One-phase upper bound on the length of an arithmetic progression.
  have phase_bound {k j t m : ℕ} (hj : 2 ≤ j) (jk : j ≤ k) (hm : 1 ≤ m)
      (ht : t ≤ tip k j)
      (prog : ∀ i ≤ j, i*m ≤ t ∧ terminal k (t-i*m)) : False := by
    have points : ∀ i ≤ j, ∃ a ≤ cutoff k j, walk (gap k) a = t-i*m :=
      fun i hi ↦ terminal_rank hj jk ((Nat.sub_le t _).trans ht) (prog i hi).2
    obtain ⟨u, bound, inc, val⟩ := rank_path hm (prog j le_rfl).1 points
    have step := rank_step val
    have pair (i : ℕ) (hi : i+1 < j) :
        u (i+1)-u i ≤ u (i+2)-u (i+1) ∧
        (u (i+1)-u i = u (i+2)-u (i+1) →
          m = (u (i+1)-u i)*gap k (u (i+1)) ∧
            ∀ x, u i ≤ x → x < u (i+2) → gap k x = gap k (u (i+1))) := by
      have b := (inc (i+1) hi).trans_le (bound (i+2) hi)
      exact adjacent (gap_anti k) (inc i (by omega)) (inc (i+1) hi)
        (gap_pos hj jk b) (step i (by omega)) (step (i+1) hi)
    have existsTie := force_tie inc (fun i hi ↦ (pair i hi).1)
      ((bound j le_rfl).trans_lt (cutoff_lt hj))
    classical
    let i := Nat.find existsTie
    have first : ∀ p < i, ¬ (p+1 < j ∧ u (p+1)-u p = u (p+2)-u (p+1) ∧
        p < u (p+1)-u p) := fun p hp ↦ Nat.find_min existsTie hp
    obtain ⟨hi,tie,early⟩ := show i+1 < j ∧ u (i+1)-u i = u (i+2)-u (i+1) ∧
        i < u (i+1)-u i from Nat.find_spec existsTie
    obtain ⟨hmul,flat⟩ := (pair i hi).2 tie
    let r := u (i+1)-u i
    let D := gap k (u (i+1))
    let s := layer (u i)
    have ai := inc i (by omega)
    have bi : u (i+1) < u (i+2) := inc (i+1) hi
    have htop : u (i+2) ≤ cutoff k j := bound (i+2) hi
    have rpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) early
    have hD : k+1-s = D := flat _ le_rfl (by omega)
    have dpos : 0 < D := gap_pos hj jk (bi.trans_le htop)
    have mult : m = r*D := hmul
    have width : u (i+2) = u i + 2*r := by unfold r; omega
    have lo : tri s ≤ u i := lower _
    have stop : u (i+2) ≤ tri (s+1) := by
      have f := flat (u (i+2)-1) (by omega) (by omega)
      change k+1-layer (u (i+2)-1) = D at f
      have eq : layer (u (i+2)-1) = s := by omega
      have a := upper (u (i+2)-1)
      rw [eq] at a
      omega
    have size : 2*r ≤ s := by rw [tri_succ] at stop; omega
    have cap : 2*r ≤ j-1 := by
      by_contra! bad
      have x : u i+(j-1) < u (i+2) := by omega
      have d := drop hj jk (u i) (x.trans_le htop)
      rw [flat _ le_rfl (by omega), flat _ (by omega) x] at d
      exact (Nat.lt_irrefl _) d
    have budget := tail_budget (gap_anti k) (drop hj jk) val bound
      (show i≤j by omega) (show gap k (u i) = D from hD) dpos mult
    have small : r ≤ D := by
      by_contra! big
      have w := Nat.mul_le_mul_left (j-1) (show D+1 ≤ r by omega)
      have z : 2*(j-i) ≤ j-1 :=
        Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact budget.trans w) rpos
      change i < r at early
      omega
    have init : i = 0 := by
      by_contra hn
      obtain ⟨p,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have a := inc p (by omega)
      have b : u (p+1) = u i := by rw [eq]
      have earlier : u i-u p < r := by
        have h := (pair p (by omega)).1
        rw [b, show p+2=i+1 by omega] at h
        have strict : u i-u p ≠ r := by
          intro equal
          have tied : u (p+1)-u p = u (p+2)-u (p+1) := by
            rw [b, show p+2=i+1 by omega]
            exact equal
          apply first p (by omega)
          refine ⟨by omega, tied, ?_⟩
          rw [b, equal]
          change i < r at early
          omega
        exact lt_of_le_of_ne h strict
      have q := step p (by omega)
      rw [b,mult] at q
      exact no_incoming hD size lo (by omega) earlier small q
    have lown : 2*r ≤ D := by
      rw [init,Nat.sub_zero] at budget
      by_contra! big
      have z := Nat.mul_le_mul_left (j-1) (show D+1 ≤ 2*r by omega)
      have w : j ≤ j-1 :=
        Nat.le_of_mul_le_mul_right (by rw [mul_left_comm]; exact budget.trans z)
          (show 0 < 2*r by omega)
      omega
    rw [init] at lo stop width
    have all : ∀ n ≤ j, tri s ≤ u n ∧ u n ≤ tri (s+1) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨lo, by omega⟩
      | succ n ih =>
        intro hn
        obtain ⟨xl,xu⟩ := ih (by omega)
        have v := step n hn
        rw [mult] at v
        exact ⟨xl.trans (inc n hn).le,stay_in_row hj jk hD rpos size lown xl xu (bound _ hn) v⟩
    have length : ∀ n ≤ j, u 0+n ≤ u n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro hn; have := ih (by omega); have := inc n hn; omega
    have atEnd := (all j le_rfl).2
    have overflow := length j le_rfl
    have x : u 0+(j-1) < cutoff k j := by have := bound j le_rfl; omega
    have a := drop hj jk (u 0) x
    have l : layer (u 0) = s := by unfold s; rw [init]
    have uend : layer (u 0+(j-1)) = s := layer_exact (by omega) (by omega)
    unfold gap at a
    rw [uend,l] at a
    omega

  intro k j t m hj jk hm ht hp
  exact phase_bound (k := k) (j := j) (t := t) (m := m) hj jk hm ht hp


end OMA.R_oeis_a366724_R1_H3_proof

theorem OMA.solution : OMA.R_oeis_a366724_R1.H3 :=
  OMA.R_oeis_a366724_R1_H3_proof.single_phase