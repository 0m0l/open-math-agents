import OMAReductions.R_oeis_a159629_R1

-- Credit: @billylubanski
namespace OMA.R_oeis_a159629_R1_H2_R1
open OMA.S_oeis_a159629

/-- Local square-block obstruction. The k-th source block consists of the
2k positions strictly between consecutive squares and its right endpoint.
Consider a path of output square ranks y that fits every block and stays
strictly below the doubled ranks eventually. At some rank below 2k one
can still fit a block after skipping one more output square on the left.
The statement uses neither the greedy recursion nor its values. -/
def H1 : Prop :=
  ∀ y : ℕ → ℕ, y 1 = 2 →
    (∀ k ≥ 1, y k < y (k+1) ∧ y k ≤ 2*k) →
    (∃ T, ∀ k ≥ T, y k < 2*k) →
    (∀ k ≥ 1, ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) →
    ∃ k ≥ 1, y k < 2*k ∧ ∃ g : ℕ → ℕ,
      (y k+1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)

/-- The arithmetic facts needed at the upper boundary and at square inputs. -/
def H2 : Prop :=
  (∀ n, c (4*n) = c n) ∧ (∀ x, 0 < x → (c x = 1 ↔ ∃ r : ℕ, x = r^2))

theorem base_step (h : H2) (n : ℕ) (hn : 1 ≤ n) :
    seq 4 (n-1) < seq 4 n ∧ c (seq 4 n) = c (n+1) ∧ seq 4 n ≤ 4*(n+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    change 4 < seq 4 (0+1) ∧ c (seq 4 (0+1)) = c 2 ∧ seq 4 (0+1) ≤ 4*2
    rw [seq]
    let s := {x : ℕ | seq 4 0 < x ∧ c x = c (0+2)}
    have hx : 4*2 ∈ s := ⟨by change 4 < 8; decide, h.1 2⟩
    have hy := Nat.sInf_mem (show s.Nonempty from ⟨_, hx⟩)
    exact ⟨hy.1, hy.2, Nat.sInf_le hx⟩
  | succ n _ ih =>
    let s := {x : ℕ | seq 4 n < x ∧ c x = c (n+2)}
    have hx : 4*(n+2) ∈ s := ⟨by omega, h.1 (n+2)⟩
    have hy := Nat.sInf_mem (show s.Nonempty from ⟨_, hx⟩)
    rw [Nat.add_sub_cancel, seq]
    exact ⟨hy.1, hy.2, Nat.sInf_le hx⟩

/-- Index inputs from 1. At n take the greatest correctly colored value
up to 4n from which an increasing tail can eventually get below the base.
The witnesses need not be compatible. Maximality forces compatibility. -/
theorem main : H1 → H2 → OMA.R_oeis_a159629_R1.H2 := by
  classical
  intro hblock h
  let b := fun n => seq 4 (n-1)
  have hb (n : ℕ) (hn : 1 ≤ n) : b n < b (n+1) ∧ c (b (n+1)) = c (n+1) := by
    simp only [b, Nat.add_sub_cancel]
    exact ⟨(base_step h n hn).1, (base_step h n hn).2.1⟩
  let good := fun n x : ℕ => c x = c n ∧ ∃ f : ℕ → ℕ, x ≤ f n ∧
    (∀ i ≥ n, f i < f (i+1) ∧ c (f (i+1)) = c (i+1)) ∧
    ∃ L, ∀ i ≥ L, f i ≤ b i
  let u := fun n => Nat.findGreatest (good n) (4*n)
  have ub (n : ℕ) : u n ≤ 4*n := Nat.findGreatest_le _
  have top (n x : ℕ) (hx : x ≤ 4*n) (hg : good n x) : x ≤ u n :=
    Nat.le_findGreatest hx hg
  have base (n : ℕ) (hn : 1 ≤ n) : 0 < b n ∧ b n ≤ 4*n ∧ c (b n) = c n := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨by change 0 < 4; decide, le_rfl, h.1 1⟩
    | succ n hn ih =>
      exact ⟨ih.1.trans (hb n hn).1, by simpa [b] using (base_step h n hn).2.2, (hb n hn).2⟩
  have gu (n : ℕ) (hn : 1 ≤ n) : b n ≤ u n ∧ good n (u n) := by
    have gb : good n (b n) :=
      ⟨(base n hn).2.2, b, le_rfl, fun i hi => hb i (by omega), 0, fun _ _ => le_rfl⟩
    exact ⟨top n _ (base n hn).2.1 gb, Nat.findGreatest_spec (base n hn).2.1 gb⟩
  have step (n : ℕ) (hn : 1 ≤ n) : u n < u (n+1) ∧ c (u (n+1)) = c (n+1) := by
    refine ⟨?_, (gu (n+1) (by omega)).2.1⟩
    obtain ⟨f, hf, hstep, htail⟩ := (gu n hn).2.2
    let x := min (f (n+1)) (4*(n+1))
    have hx : c x = c (n+1) := by
      unfold x
      rcases le_total (f (n+1)) (4*(n+1)) with hl|hl
      · rw [min_eq_left hl]; exact (hstep n le_rfl).2
      · rw [min_eq_right hl]; exact h.1 _
    have hxg : good (n+1) x :=
      ⟨hx, f, min_le_left _ _, fun i hi => hstep i (by omega), htail⟩
    exact lt_of_lt_of_le (lt_min (hf.trans_lt (hstep n le_rfl).1)
      (by have := ub n; omega)) (top (n+1) x (min_le_right _ _) hxg)
  -- Failure at one starting index rules out all later contacts with 4n.
  intro t
  by_contra fail
  have below (n : ℕ) (hn : t+1 ≤ n) : u n < 4*n := by
    by_contra! hge
    obtain ⟨f, hf, hfstep, L, hL⟩ := (gu n (by omega)).2.2
    let g := fun i => if i ≤ n then 4*i else f i
    have hg (i : ℕ) : g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
      by_cases hi : i+1 ≤ n
      · simp only [g, if_pos hi, if_pos (show i ≤ n by omega)]
        exact ⟨by omega, h.1 _⟩
      · obtain ⟨hfi, hc⟩ := hfstep i (by omega)
        simp only [g, if_neg hi]
        refine ⟨?_, hc⟩
        split
        · have : i = n := by omega
          rw [this] at hfi ⊢
          omega
        · exact hfi
    apply fail
    refine ⟨L+n, by omega, fun i => g (i+1), ?_, ?_, fun j _ _ => hg (j+1)⟩
    · simp only [g, if_pos hn, le_refl]
    · simp only [g, if_neg (show ¬ L+n+1 ≤ n by omega)]
      simpa [b] using hL (L+n+1) (by omega)
  let y := fun k => Nat.sqrt (u (k^2))
  have sq (k : ℕ) (hk : 1 ≤ k) : u (k^2) = (y k)^2 := by
    have hp : 0 < k^2 := by positivity
    have hu := (base (k^2) hp).1.trans_le (gu (k^2) hp).1
    obtain ⟨r, hr⟩ := (h.2 _ hu).mp ((gu _ hp).2.1.trans ((h.2 _ hp).mpr ⟨k, rfl⟩))
    unfold y
    rw [hr, pow_two, Nat.sqrt_eq, pow_two]
  have y1 : y 1 = 2 := by
    have hu : u 1 = 4 := le_antisymm (ub 1) (gu 1 le_rfl).1
    simp [y, hu]
    exact Nat.sqrt_eq 2
  have ystep (k : ℕ) (hk : 1 ≤ k) : y k < y (k+1) ∧ y k ≤ 2*k := by
    have hp : 1 ≤ k^2 := Nat.one_le_pow _ _ hk
    have mono : ∀ i ≥ k^2, u i ≤ u (i+1) := fun i hi =>
      (step i (hp.trans hi)).1.le
    have hlt : u (k^2) < u ((k+1)^2) := by
      have hl : k^2+1 ≤ (k+1)^2 := by nlinarith
      refine (step (k^2) hp).1.trans_le ?_
      generalize (k+1)^2 = w at hl ⊢
      induction w, hl using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ih.trans (mono j (by omega))
    have hle := ub (k^2)
    rw [sq k hk, sq (k+1) (by omega)] at hlt
    rw [sq k hk] at hle
    constructor <;> nlinarith
  have ytail : ∃ T, ∀ k ≥ T, y k < 2*k := by
    refine ⟨t+1, fun k hk => ?_⟩
    have hl := below (k^2) (hk.trans (Nat.le_self_pow (by decide) _))
    rw [sq k (by omega)] at hl
    nlinarith
  have blocks : ∀ k ≥ 1, ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
    intro k hk
    refine ⟨u, (sq k hk).ge, (sq (k+1) (by omega)).le, ?_⟩
    exact fun i hi _ => step i (le_trans (Nat.one_le_pow _ _ hk : 1 ≤ k^2) hi)
  obtain ⟨k, hk, hlow, g, hg, hend, hstep⟩ := hblock y y1 ystep ytail blocks
  let m := (k+1)^2
  have hkm : k^2 < m := by unfold m; nlinarith
  obtain ⟨f, hf, hfstep, L, hL⟩ := (gu m (by omega)).2.2
  have end_le : g m ≤ f m := hend.trans ((sq (k+1) (by omega)).ge.trans hf)
  let w := fun i => if i ≤ m then g i else f i
  have hcolor : c ((y k+1)^2) = c (k^2) :=
    ((h.2 _ (by positivity)).mpr ⟨_, rfl⟩).trans ((h.2 _ (by positivity)).mpr ⟨_, rfl⟩).symm
  have hw : good (k^2) ((y k+1)^2) := by
    refine ⟨hcolor, w, by simpa only [w, if_pos hkm.le] using hg, ?_, L+m+1, ?_⟩
    · intro i hi
      by_cases hj : i+1 ≤ m
      · simpa only [w, if_pos hj, if_pos (show i ≤ m by omega)] using hstep i hi hj
      · obtain ⟨hfi, hc⟩ := hfstep i (by omega)
        simp only [w, if_neg hj]
        refine ⟨?_, hc⟩
        split
        · have : i = m := by omega
          rw [this] at hfi ⊢
          exact end_le.trans_lt hfi
        · exact hfi
    · intro i hi
      simpa only [w, if_neg (show ¬ i ≤ m by omega)] using hL i (by omega)
  have bound : (y k+1)^2 ≤ 4*k^2 := by
    have := Nat.pow_le_pow_left hlow 2
    nlinarith
  have contra := top _ _ bound hw
  rw [sq k hk] at contra
  nlinarith


/-- The local condition is also necessary. A walk descending from the
upper boundary must cross any eventually lower path of square ranks in
one particular block. Its departure point is at least one square higher. -/
theorem necessary (h : H2) (goal : OMA.R_oeis_a159629_R1.H2) : H1 := by
  intro y hy1 _ htail blocks
  let b := fun i => seq 4 (i-1)
  have hb (i : ℕ) (hi : 1 ≤ i) : b i < b (i+1) ∧ c (b (i+1)) = c (i+1) := by
    simp only [b, Nat.add_sub_cancel]
    exact ⟨(base_step h i hi).1, (base_step h i hi).2.1⟩
  have bound (k : ℕ) (hk : k ≥ 1) : b (k^2) ≤ (y k)^2 := by
    induction k, hk using Nat.le_induction with
    | base => rw [hy1]; exact le_rfl
    | succ k hk ih =>
      obtain ⟨g, hg, hend, hstep⟩ := blocks k hk
      have aux (i : ℕ) (hi : k^2 ≤ i) (hi' : i ≤ (k+1)^2) : b i ≤ g i := by
        induction i, hi using Nat.le_induction with
        | base => exact ih.trans hg
        | succ i hi ih' =>
          have hp : 1 ≤ i := (Nat.one_le_pow _ _ hk).trans hi
          obtain ⟨hgi, hc⟩ := hstep i hi hi'
          have hgi' : seq 4 (i-1) < g (i+1) := (ih' (by omega)).trans_lt hgi
          have hci : c (g (i+1)) = c (i-1+2) := hc.trans (by congr 1; omega)
          have hmin : seq 4 (i-1+1) ≤ g (i+1) := by
            rw [seq]
            exact Nat.sInf_le (show g (i+1) ∈ {x | seq 4 (i-1) < x ∧ c x = c (i-1+2)}
              from ⟨hgi', hci⟩)
          rw [Nat.sub_add_cancel hp] at hmin
          simpa only [b, Nat.add_sub_cancel] using hmin
      exact (aux _ (by nlinarith) le_rfl).trans hend
  obtain ⟨T, hT⟩ := htail
  let a := T+1
  have ha : 1 ≤ a := by unfold a; omega
  have hp : 1 ≤ a^2 := Nat.one_le_pow _ _ ha
  obtain ⟨l, hl, f, hf, hend, hs⟩ := goal (a^2-1)
  rw [Nat.sub_add_cancel hp] at hf
  let F := fun i => if i ≤ l+1 then f (i-1) else b i
  have start : (y a)^2 < F (a^2) := by
    simp only [F, if_pos (show a^2 ≤ l+1 by omega)]
    have := Nat.pow_lt_pow_left (hT a (by unfold a; omega)) (by decide : 2 ≠ 0)
    nlinarith
  have step (i : ℕ) (hi : a^2 ≤ i) : F i < F (i+1) ∧ c (F (i+1)) = c (i+1) := by
    by_cases hj : i ≤ l
    · have hsi := hs (i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), show i-1+2 = i+1 by omega] at hsi
      simpa only [F, if_pos (show i ≤ l+1 by omega), if_pos (show i+1 ≤ l+1 by omega),
        Nat.add_sub_cancel] using hsi
    · obtain ⟨hb1, hb2⟩ := hb i (by omega)
      simp only [F, if_neg (show ¬ i+1 ≤ l+1 by omega)]
      refine ⟨?_, hb2⟩
      split
      · have hi' : i = l+1 := by omega
        rw [hi', Nat.add_sub_cancel]
        rw [hi'] at hb1
        exact hend.trans_lt (by simpa only [b, Nat.add_sub_cancel] using hb1)
      · exact hb1
  by_contra fail
  have above (k : ℕ) (hk : a ≤ k) : (y k)^2 < F (k^2) := by
    induction k, hk using Nat.le_induction with
    | base => exact start
    | succ k hk ih =>
      by_contra! hlower
      have left : (y k+1)^2 ≤ F (k^2) := by
        by_cases hka : k = a
        · subst k
          simp only [F, if_pos (show a^2 ≤ l+1 by omega)]
          have hya := hT a (by unfold a; omega)
          have := Nat.pow_le_pow_left hya 2
          nlinarith
        have hlt := Nat.pow_lt_pow_left (show a < k by omega) (by decide : 2 ≠ 0)
        have hc := (step (k^2-1) (by omega)).2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k^2)] at hc
        have hc' := (h.2 _ (by omega : 0 < k^2)).mpr ⟨k, rfl⟩
        obtain ⟨r, hr⟩ := (h.2 _ (by omega : 0 < F (k^2))).mp (hc.trans hc')
        rw [hr] at ih ⊢
        exact Nat.pow_le_pow_left (by nlinarith) _
      exact fail ⟨k, by omega, hT k (by unfold a at hk; omega), F, left, hlower,
        fun i hi _ => step i ((Nat.pow_le_pow_left hk _).trans hi)⟩
  let m := a+l+2
  have hm : a ≤ m := by unfold m; omega
  have he : ¬ m^2 ≤ l+1 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) m; unfold m at *; omega
  have contra := above m hm
  simp only [F, if_neg he] at contra
  exact (bound m (by omega)).not_gt contra


/-- A conditional obstruction for the original conjecture. Suppose the
last block fitting into ((2k)^2,(2k+1)^2] occurs at K. If all later
blocks fit into ((2k-1)^2,(2k+1)^2], splice ranks 2k through K to
ranks 2k-1 thereafter. This is a path with no spare square. The parent
reduction's necessary direction then rules out the original conjecture.
No empirical assertion about the value or existence of K is used. -/
theorem last_short_block (h : H2) (K : ℕ) (hK : 1 ≤ K)
    (crossing : ∃ g : ℕ → ℕ, (2*K)^2 ≤ g (K^2) ∧ g ((K+1)^2) ≤ (2*K+1)^2 ∧
      ∀ i, K^2 ≤ i → i < (K+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))
    (full : ∀ k > K, ∃ g : ℕ → ℕ, (2*k-1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1)^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1))
    (short : ∀ k > K, ¬ ∃ g : ℕ → ℕ, (2*k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (2*k+1)^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) :
    ¬ (∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ n : ℕ, N < n →
      seq (m ^ 2) (n - 1) = seq 4 (n - 1)) := by
  intro root
  have goal := (OMA.R_oeis_a159629_R1.necessary root).2
  let y := fun k => if k ≤ K then 2*k else 2*k-1
  have hy1 : y 1 = 2 := by simp [y, hK]
  have hy (k : ℕ) (_ : 1 ≤ k) : y k < y (k+1) ∧ y k ≤ 2*k := by
    unfold y
    split_ifs <;> omega
  have ht : ∃ T, ∀ k ≥ T, y k < 2*k := by
    refine ⟨K+1, ?_⟩
    intro k hk
    unfold y
    split <;> omega
  have tail (k : ℕ) (hk : K ≤ k) : y (k+1) = 2*k+1 := by
    unfold y
    split <;> omega
  have blocks : ∀ k ≥ 1, ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
    intro k hk
    rcases lt_trichotomy k K with hlt | rfl | hgt
    · simp only [y, if_pos hlt.le, if_pos (show k+1 ≤ K by omega)]
      exact ⟨fun i => 4*i, by nlinarith, by nlinarith, fun i _ _ => ⟨Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) (by decide : 0 < 4), h.1 _⟩⟩
    · rw [tail k le_rfl]
      simpa only [y, if_pos le_rfl] using crossing
    · rw [tail k hgt.le]
      simpa only [y, if_neg hgt.not_ge] using full k hgt
  obtain ⟨k, hk, hl, g, hg, hend, hs⟩ := necessary h goal y hy1 hy ht blocks
  have hgt : K < k := by unfold y at hl; split at hl <;> omega
  have he : y k+1 = 2*k := by unfold y; split <;> omega
  rw [he] at hg
  rw [tail k hgt.le] at hend
  exact short k hgt ⟨g, hg, hend, hs⟩

end OMA.R_oeis_a159629_R1_H2_R1