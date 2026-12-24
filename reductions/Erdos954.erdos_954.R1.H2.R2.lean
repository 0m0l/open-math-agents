import OMAReductions.R_Erdos954_erdos_954_R1
import Mathlib

/-! A discrete transport criterion for Rosen's greedy sequence.
Only positive-index pairs need slots. Their assignments may move in either
direction and may change with the scale and the moment order. -/

-- Reduction Erdos954.erdos_954.R1.H2.R2 of step Erdos954.erdos_954.R1.H2
-- Credit: @kumagi
namespace OMA.R_Erdos954_erdos_954_R1_H2_R2

open Finset Erdos954

/-- The finite inverse bound. A peak forces many large displacements. -/
def H1 : Prop := ∀ (x t : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
    (∀ i j : ℕ, 0 < i → i ≤ j → rosen i + rosen j ≤ x → (i,j) ∈ S) →
    Set.InjOn f S →
    (solutionCount x - x) ^ (t+1) ≤ 3 ^ (t+1) *
      ∑ p ∈ S, (Nat.dist (f p) (rosen p.1 + rosen p.2)) ^ t

/-- At dyadic cutoffs match the full triangle of positive terms, including
sums above the cutoff. Bound only the total displacement moment. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ C r₀ : ℕ, ∀ r ≥ r₀,
    let X : ℕ := 2^r
    let S := (range (X+1) ×ˢ range (X+1)).filter (fun p : ℕ × ℕ =>
      0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.2 ≤ X)
    ∃ f : ℕ × ℕ → ℕ, Set.InjOn f S ∧
      (∑ p ∈ S, (Nat.dist (f p) (rosen p.1 + rosen p.2)) ^ (4*m)) ≤ C * X ^ (m+2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/Erdos954.erdos_954.R2.H1.lean (via LTS Wiki)
-- Greedy preliminaries through F2 by @ehsanmok.
theorem aux_ne (k i : ℕ) (h : i ≠ k+2) : rosenAux (k+1) i = rosenAux k i := by
  show (if i = k + 2 then _ else _) = _
  rw [if_neg h]

theorem stab : ∀ k i, i ≤ k+1 → rosenAux k i = rosen i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    interval_cases i
    · rfl
    · show rosenAux 0 1 = rosenAux 1 1
      rw [aux_ne 0 1 (by omega)]
  | succ k ih =>
    intro i hi
    by_cases h : i = k+2
    · subst h
      show rosenAux (k+1) (k+2) = rosenAux (k+2) (k+2)
      rw [aux_ne (k+1) (k+2) (by omega)]
    · rw [aux_ne k i h]
      exact ih i (by omega)

theorem r0 : rosen 0 = 0 := rfl

theorem pc_congr (f g : ℕ → ℕ) (m n : ℕ) (h : ∀ i ≤ m, f i = g i) :
    pairCount f m n = pairCount g m n := by
  unfold pairCount
  congr 1
  apply filter_congr
  intro p hp
  simp only [mem_product, mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

theorem rec_succ (m : ℕ) : rosen (m+1) = sInf {n : ℕ | pairCount rosen m n < n} := by
  cases m with
  | zero =>
    have h0 : ∀ n, pairCount rosen 0 n = 0 := by
      intro n
      unfold pairCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      simp only [mem_product, mem_range] at hp
      omega
    simp only [h0]
    have : rosen 1 = 1 := by
      show rosenAux 1 1 = 1
      rw [aux_ne 0 1 (by omega)]
      rfl
    rw [this]
    symm
    apply le_antisymm
    · exact Nat.sInf_le (by simp)
    · apply le_csInf ⟨1, by simp⟩
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb
      omega
  | succ k =>
    show rosenAux (k+2) (k+2) = _
    rw [aux_ne (k+1) (k+2) (by omega)]
    show (if k + 2 = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n}
      else rosenAux k (k+2)) = _
    rw [if_pos rfl]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [pc_congr (rosenAux k) rosen (k+1) n (fun i hi => stab k i hi)]

theorem pc_le (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ (m+1)^2 := by
  unfold pairCount
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range, sq]

theorem ne_set (m : ℕ) : {n : ℕ | pairCount rosen m n < n}.Nonempty :=
  ⟨(m+1)^2+1, by simp only [Set.mem_ofPred_eq]; have := pc_le rosen m ((m+1)^2+1); omega⟩

theorem spec1 (m : ℕ) : pairCount rosen m (rosen (m+1)) < rosen (m+1) := by
  have h := Nat.sInf_mem (ne_set m)
  rw [← rec_succ] at h
  exact h

theorem spec2 (m n : ℕ) (h : n < rosen (m+1)) : n ≤ pairCount rosen m n := by
  rw [rec_succ] at h
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, not_lt] at this
  exact this

theorem mono_n (a : ℕ → ℕ) (m n n' : ℕ) (h : n ≤ n') : pairCount a m n ≤ pairCount a m n' := by
  unfold pairCount
  apply card_le_card
  intro p
  simp only [mem_filter]
  intro hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega⟩

theorem mono_m (a : ℕ → ℕ) (m m' n : ℕ) (h : m ≤ m') : pairCount a m n ≤ pairCount a m' n := by
  unfold pairCount
  apply card_le_card
  intro p
  simp only [mem_filter, mem_product, mem_range]
  intro hp
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

theorem step_ge (a : ℕ → ℕ) (h0 : a 0 = 0) (m n : ℕ) (h : a (m+1) ≤ n) :
    pairCount a m n + 1 ≤ pairCount a (m+1) n := by
  unfold pairCount
  rw [← card_insert_of_notMem (s := (range (m + 1) ×ˢ range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n) (a := (0, m+1))]
  · apply card_le_card
    intro p
    simp only [mem_insert, mem_filter, mem_product, mem_range]
    rintro (rfl | hp)
    · simp only [h0]
      omega
    · exact ⟨⟨by omega, by omega⟩, hp.2⟩
  · simp

theorem rpos (m : ℕ) : 0 < rosen (m+1) := by
  have := spec1 m
  omega

theorem lt_succ' (m : ℕ) : rosen m < rosen (m+1) := by
  cases m with
  | zero => exact rpos 0
  | succ k =>
    by_contra hc
    push Not at hc
    have h1 := spec1 (k+1)
    have hp := rpos k
    have key : ∀ n ≤ rosen (k+1), n ≤ pairCount rosen (k+1) n := by
      intro n hn
      rcases Nat.lt_or_ge n (rosen (k+1)) with hl | hl
      · exact (spec2 k n hl).trans (mono_m rosen k (k+1) n (by omega))
      · have e : n = rosen (k+1) := by omega
        subst e
        have s1 := step_ge rosen r0 k (rosen (k+1)) le_rfl
        have s2 := spec2 k (rosen (k+1) - 1) (by omega)
        have s3 := mono_n rosen k (rosen (k+1) - 1) (rosen (k+1)) (by omega)
        omega
    have := key _ hc
    omega

theorem smono : StrictMono rosen := strictMono_nat_of_lt_succ lt_succ'

theorem idle (j : ℕ) : j ≤ rosen j := smono.le_apply

theorem F1 (n : ℕ) : n ≤ solutionCount n := by
  have h := spec2 n n (by have := idle (n+1); omega)
  exact h

theorem F2 (k : ℕ) : solutionCount (rosen (k+1)) ≤ rosen (k+1) := by
  set x := rosen (k+1) with hx
  have h1 := spec1 k
  rw [← hx] at h1
  have sub : ((range (x + 1) ×ˢ range (x + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x) ⊆
      insert (0, k+1) ((range (k + 1) ×ˢ range (k + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x) := by
    intro p
    simp only [mem_insert, mem_filter, mem_product, mem_range]
    intro hp
    have hv : p.2 ≤ k+1 := by
      by_contra hc
      have : rosen (k+2) ≤ rosen p.2 := smono.monotone (by omega)
      have := show rosen (k+1) < rosen (k+2) from lt_succ' (k+1)
      omega
    rcases Nat.lt_or_ge p.2 (k+1) with hl | hl
    · right
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    · left
      have e2 : p.2 = k+1 := by omega
      have e1 : p.1 = 0 := by
        rw [e2] at hp
        have : rosen p.1 = 0 := by omega
        by_contra hc
        have := smono (show 0 < p.1 by omega)
        rw [r0] at this
        omega
      exact Prod.ext e1 e2
  have := card_le_card sub
  have h2 := card_insert_le (0, k+1) ((range (k + 1) ×ˢ range (k + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
  unfold solutionCount pairCount
  unfold pairCount at h1
  omega


/-- At the last selected value y ≤ x the excess is zero. All pairs
added after this contact have two positive indices. -/
lemma terminal_block (x : ℕ) :
    ∃ (y : ℕ) (W : Finset (ℕ × ℕ)), y ≤ x ∧
      W.card = solutionCount x - y ∧
      ∀ p ∈ W, 0 < p.1 ∧ p.1 ≤ p.2 ∧ y < rosen p.1 + rosen p.2 ∧
        rosen p.1 + rosen p.2 ≤ x := by
  let P := fun y : ℕ => (range (y+1) ×ˢ range (y+1)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ y)
  let j := Nat.findGreatest (fun i => rosen i ≤ x) x
  let y := rosen j
  have hy : y ≤ x := Nat.findGreatest_spec (P := fun i => rosen i ≤ x) (Nat.zero_le x) (by simp [r0])
  have hmax (i : ℕ) (h : rosen i ≤ x) : rosen i ≤ y :=
    smono.monotone (Nat.le_findGreatest ((idle i).trans h) h)
  have eq : (P y).card = y := by
    change solutionCount (rosen j) = rosen j
    cases j with
    | zero => simp [r0,solutionCount,pairCount]
    | succ k => exact le_antisymm (F2 k) (F1 _)
  have sub : P y ⊆ P x := by
    intro p
    simp only [P,mem_filter,mem_product,mem_range]
    omega
  refine ⟨y,P x \ P y,hy,?_,?_⟩
  · rw [card_sdiff_of_subset sub,eq]
    rfl
  · intro p hp
    simp only [P,mem_sdiff,mem_filter,mem_product,mem_range] at hp
    have hi := idle p.1
    have hj := idle p.2
    have hsum : y < rosen p.1 + rosen p.2 := by omega
    have hl := hmax p.2 (by omega)
    have hp0 : p.1 ≠ 0 := by
      intro hz
      rw [hz,r0] at hsum
      omega
    omega

/-- If at most d units of movement are allowed, the available slots for
the terminal block form an interval of length at most x-y+2d. -/
lemma congestion (x : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (hs : ∀ i j : ℕ, 0 < i → i ≤ j → rosen i + rosen j ≤ x → (i,j) ∈ S)
    (hf : Set.InjOn f S) (d : ℕ) :
    solutionCount x - x ≤ 2*d +
      (S.filter (fun p => d < Nat.dist (f p) (rosen p.1 + rosen p.2))).card := by
  obtain ⟨y,W,hy,hw,hprop⟩ := terminal_block x
  let small := fun p : ℕ × ℕ => Nat.dist (f p) (rosen p.1 + rosen p.2) ≤ d
  have sub : W ⊆ S := by
    intro p hp
    obtain ⟨h1,h2,_,h3⟩ := hprop p hp
    exact hs _ _ h1 h2 h3
  have cap : (W.filter small).card ≤ (Ioc (y+1-d) (x+d+1)).card := by
    refine card_le_card_of_injOn (fun p => f p + 1) ?_ (fun _ hp _ hq he =>
      hf (sub (mem_filter.mp hp).1) (sub (mem_filter.mp hq).1) (Nat.succ.inj he))
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨_,_,hl,hu⟩ := hprop p hm
    unfold small at hd
    rcases le_total (f p) (rosen p.1 + rosen p.2) with he|he
    · rw [Nat.dist_eq_sub_of_le he] at hd
      exact mem_Ioc.mpr (by dsimp; omega)
    · rw [Nat.dist_eq_sub_of_le_right he] at hd
      exact mem_Ioc.mpr (by dsimp; omega)
  rw [Nat.card_Ioc] at cap
  have big : (W.filter fun p => ¬ small p).card ≤
      (S.filter fun p => d < Nat.dist (f p) (rosen p.1 + rosen p.2)).card := by
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨sub (mem_filter.mp hp).1,lt_of_not_ge (mem_filter.mp hp).2⟩
  have := card_filter_add_card_filter_not (s := W) small
  omega


/-- At least ceil(E/3) pairs must move by at least ceil(E/3) if E is the excess. -/
lemma inverse_bound : H1 := by
  intro x t S f hs hf
  let E := solutionCount x - x
  let a := (E+2)/3
  let D := fun p : ℕ × ℕ => Nat.dist (f p) (rosen p.1 + rosen p.2)
  let U := S.filter (fun p => a-1 < D p)
  have hc : E ≤ 2*(a-1) + U.card := congestion x S f hs hf _
  have hnum : a ≤ U.card := by omega
  have hcost : a^(t+1) ≤ ∑ p ∈ S, D p ^ t := by
    calc
      a^(t+1) = a * a^t := pow_succ' _ _
      _ ≤ U.card * a^t := Nat.mul_le_mul_right _ hnum
      _ = ∑ _p ∈ U, a^t := by simp
      _ ≤ ∑ p ∈ U, D p ^ t := by
        refine sum_le_sum fun p hp => Nat.pow_le_pow_left ?_ t
        have h : a-1 < D p := (mem_filter.mp hp).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ S)
  calc
    E^(t+1) ≤ (3*a)^(t+1) := Nat.pow_le_pow_left (by omega) _
    _ = 3^(t+1) * a^(t+1) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hcost

/-- Rank by weight with an injective key to break ties. -/
lemma ranked (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Set.InjOn f S ∧ ∀ p ∈ S,
      (S.filter (fun q => w q < w p)).card < f p ∧
        f p ≤ (S.filter (fun q => w q ≤ w p)).card := by
  let key := fun p : ℕ × ℕ => Nat.pair p.1 p.2
  let R := fun p => S.filter (fun q => w q < w p ∨ (w q = w p ∧ key q ≤ key p))
  have strict (p q : ℕ × ℕ) (hq : q ∈ S)
      (h : w p < w q ∨ (w p = w q ∧ key p < key q)) : (R p).card < (R q).card := by
    have sub : R p ⊆ R q := by
      intro z hz
      obtain ⟨hz,hle⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,by omega⟩
    apply card_lt_card
    refine (ssubset_iff_of_subset sub).mpr ⟨q,mem_filter.mpr ⟨hq,Or.inr ⟨rfl,le_rfl⟩⟩,?_⟩
    intro hm
    have := (mem_filter.mp hm).2
    omega
  refine ⟨fun p => (R p).card,?_,?_⟩
  · intro p hp q hq he
    have h1 := mt (strict p q hq) (not_lt_of_ge he.ge)
    have h2 := mt (strict q p hp) (not_lt_of_ge he.le)
    have heq : key p = key q := by omega
    exact Prod.ext (Nat.pair_eq_pair.mp heq).1 (Nat.pair_eq_pair.mp heq).2
  · intro p hp
    constructor
    · apply card_lt_card
      have sub : S.filter (fun q => w q < w p) ⊆ R p := fun _ h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
      exact (ssubset_iff_of_subset sub).mpr
        ⟨p,mem_filter.mpr ⟨hp,Or.inr ⟨rfl,le_rfl⟩⟩,by simp⟩
    · apply card_le_card
      intro q hq
      obtain ⟨hq,h⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,by omega⟩


/-- Rank in the full list (including zero-index terms), then restrict.
The lower bound at the preceding integer prevents a rank below the sum. -/
lemma rank_triangle (X : ℕ) :
    let S := (fun X : ℕ => (range (X+1) ×ˢ range (X+1)).filter (fun p : ℕ × ℕ =>
      0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.2 ≤ X)) X
    S.card ≤ solutionCount (2*X) ∧
    ∃ f : ℕ × ℕ → ℕ, Set.InjOn f S ∧ ∀ p ∈ S,
      let z := rosen p.1 + rosen p.2
      z ≤ 2*X ∧ z ≤ f p ∧ f p ≤ solutionCount z := by
  intro S
  let w := fun p : ℕ × ℕ => rosen p.1 + rosen p.2
  let P := fun y : ℕ => (range (y+1) ×ˢ range (y+1)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ y)
  have sub : S ⊆ P (2*X) := by
    intro p hp
    simp only [S,mem_filter,mem_product,mem_range] at hp
    have := smono.monotone hp.2.2.1
    simp only [P,mem_filter,mem_product,mem_range]
    omega
  obtain ⟨f,hf,hb⟩ := ranked (P (2*X)) w
  refine ⟨card_le_card sub,f,fun _ hp _ hq => hf (sub hp) (sub hq),?_⟩
  intro p hp z
  have hz : z ≤ 2*X := (mem_filter.mp (sub hp)).2.2.2
  obtain ⟨hl,hu⟩ := hb p (sub hp)
  have hpos : 0 < z := lt_of_lt_of_le (show 0 < p.2 from (mem_filter.mp
    (sub hp)).2.2.1) ((idle p.2).trans (Nat.le_add_left _ _))
  refine ⟨hz,?_,?_⟩
  · have hsub : P (z-1) ⊆ (P (2*X)).filter (fun q => w q < w p) := by
      intro q hq
      change w p ≤ 2*X at hz
      change 0 < w p at hpos
      simp only [P,mem_filter,mem_product,mem_range,w] at hq ⊢
      change z ≤ 2*X at hz
      change 0 < z at hpos
      change _ ∧ rosen q.1 + rosen q.2 < z
      omega
    have h1 : z-1 < f p := lt_of_le_of_lt ((F1 _).trans (card_le_card hsub)) hl
    omega
  · refine hu.trans (card_le_card (t := P z) ?_)
    intro q hq
    have hi := idle q.1
    have hj := idle q.2
    obtain ⟨hm,h⟩ := mem_filter.mp hq
    change rosen q.1 + rosen q.2 ≤ z at h
    simp only [P,mem_filter,mem_product,mem_range] at hm ⊢
    omega

lemma monotone_count : Monotone solutionCount := by
  intro x y h
  exact (mono_m rosen x y x h).trans (mono_n rosen y x y h)

/-- Borrow a higher moment to obtain a bound valid all the way down to zero. -/
lemma uniform_bound (h : OMA.R_Erdos954_erdos_954_R1.H2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℕ, ∀ Y : ℕ, 0 < Y → ∀ z ≤ Y,
      (solutionCount z - z) ^ (4*m) ≤ K * Y^(m+1) := by
  obtain ⟨C,N,hc⟩ := h (4*m) (by omega)
  refine ⟨C + (solutionCount N)^(4*m) + 1,?_⟩
  intro Y hy z hz
  by_cases hn : N ≤ z
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp
    rw [← pow_mul, mul_pow, ← pow_mul]
    rw [show 4*m*4 = 4*(4*m) by ring, show (m+1)*4 = 4*m+4 by ring]
    exact (hc z hn).trans (Nat.mul_le_mul
      ((show C ≤ C+(solutionCount N)^(4*m)+1 by omega).trans (Nat.le_pow (by decide)))
      (Nat.pow_le_pow_left hz _))
  · have hb := monotone_count (show z ≤ N by omega)
    have hl := Nat.pow_le_pow_left ((Nat.sub_le (solutionCount z) z).trans hb) (4*m)
    exact hl.trans ((show (solutionCount N)^(4*m) ≤ C+(solutionCount N)^(4*m)+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

lemma linear_count (h : OMA.R_Erdos954_erdos_954_R1.H2) :
    ∃ K : ℕ, ∀ Y : ℕ, 0 < Y → solutionCount Y ≤ K * Y := by
  obtain ⟨K,hK⟩ := uniform_bound h 1 le_rfl
  refine ⟨K+1,?_⟩
  intro Y hy
  have h1 := hK Y hy Y le_rfl
  have h2 : solutionCount Y - Y ≤ K * Y := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp
    rw [mul_pow]
    exact h1.trans (Nat.mul_le_mul (Nat.le_pow (by decide))
      (Nat.pow_le_pow_right hy (by decide)))
  rw [Nat.add_mul,one_mul]
  omega


/-- The original bound supplies one matching for all moments at each cutoff. -/
lemma necessary (h : OMA.R_Erdos954_erdos_954_R1.H2) : H2 := by
  intro m hm
  obtain ⟨K,hK⟩ := uniform_bound h m hm
  obtain ⟨L,hL⟩ := linear_count h
  refine ⟨L*K*2^(m+2),0,?_⟩
  intro r _ X S
  have hpos : 0 < 2*X := by unfold X; positivity
  obtain ⟨hc,f,hf,hr⟩ := rank_triangle X
  refine ⟨f,hf,?_⟩
  let D := fun p : ℕ × ℕ => Nat.dist (f p) (rosen p.1 + rosen p.2)
  have hbound (p : ℕ × ℕ) (hp : p ∈ S) : D p ^ (4*m) ≤ K * (2*X)^(m+1) := by
    obtain ⟨hl,he,hu⟩ := hr p hp
    unfold D
    rw [Nat.dist_eq_sub_of_le_right he]
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right hu _) _).trans (hK _ hpos _ hl)
  calc
    ∑ p ∈ S, D p ^ (4*m) ≤ S.card * (K*(2*X)^(m+1)) := by
      simpa only [smul_eq_mul] using
        (sum_le_card_nsmul S (fun p => D p ^ (4*m)) _ hbound)
    _ ≤ (L * (2*X)) * (K*(2*X)^(m+1)) :=
      Nat.mul_le_mul_right _ (hc.trans (hL _ hpos))
    _ = L*K*2^(m+2)*X^(m+2) := by
      rw [mul_assoc (L*K), ← mul_pow]
      ring

theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_R1.H2 := by
  intro inv matching m hm
  obtain ⟨C,r₀,hc⟩ := matching m hm
  refine ⟨3^(4*m+1)*C*2^(m+2),2^r₀,?_⟩
  intro x hx
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  let r := (Nat.log 2 x).succ
  let X := 2^r
  have hr : r₀ ≤ r := (Nat.le_log_of_pow_le (by decide : 1 < 2) hx).trans (Nat.le_succ _)
  have hlow : x < X := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have hu : X ≤ 2*x := by
    unfold X r
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hpos.ne')
  let S := (fun X : ℕ => (range (X+1) ×ˢ range (X+1)).filter (fun p : ℕ × ℕ =>
      0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.2 ≤ X)) X
  obtain ⟨f,hf,hs⟩ := hc r hr
  have cover (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) (hz : rosen i + rosen j ≤ x) :
      (i,j) ∈ S := by
    have := idle j
    simp only [S, mem_filter,mem_product,mem_range]
    omega
  let E := solutionCount x - x
  have hinc : E^(4*m) ≤ E^(4*m+1) := by
    by_cases e : E = 0
    · simp [e,show 4*m ≠ 0 by omega]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) (by omega)
  calc
    E^(4*m) ≤ E^(4*m+1) := hinc
    _ ≤ 3^(4*m+1) * (C * X^(m+2)) :=
      (inv x (4*m) S f cover hf).trans (Nat.mul_le_mul_left _ hs)
    _ ≤ 3^(4*m+1) * (C * (2*x)^(m+2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    _ = 3^(4*m+1)*C*2^(m+2)*x^(m+2) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))

end OMA.R_Erdos954_erdos_954_R1_H2_R2
