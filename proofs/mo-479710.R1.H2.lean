import OMAReductions.R_mo_479710_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293249 (proofs/mo-479710.lean, @damred)

-- Credit: @damred

/-!
# Normality of the Ehrenfeucht–Mycielski sequence

We prove a stronger assertion than balance: for each binary block of
length k, the limiting frequency is 2^(-k). In fact this holds for any
stream in which the first two occurrences of each binary word have
different followers (including the empty word). On a second visit in
the EM sequence, every longer repeated suffix has only one possible
previous endpoint, giving precisely this property.

For context: K. Sutner, The Ehrenfeucht–Mycielski Sequence (CIAA 2003),
Conjectures 1 and 2 and Theorem 2, gives a conditional balance argument
using near-monotonicity. An earlier draft (cached at
https://oeis.org/A007061/a007061_2.pdf) claims strong balance. We use
the de Bruijn graph viewpoint but do not rely on either balance claim
or any near-monotonicity hypothesis.

* Runs: visits on fresh edges form closed trails. Deleting complete trails
  at the next lower order bounds the total variation of the match length
  by o(N). Short residual walks can start at very few periodic words.
* Defect: outside o(N) positions, a match of length at least D has a
  regular core x, obtained by cutting off D−1 letters. The predictors of
  first followers then obey a binary difference identity near x.
* Slides: represent the successive errors for growing prefixes by a binary
  polynomial, latest error first. Shifting a window by the first follower
  multiplies by 1+X modulo a power of X. Slide left, delete one letter,
  slide back: this realizes a family of projections at the same core.
* Code: odd-numbered projections can be prescribed in advance. Their
  binomial masks, in the variable 1+X, encode independent bits on almost
  all coordinates. Within a block, a pair of masks at a common anchor
  sets its upward neighbours in the digit lattice, changing otherwise
  only higher digit sums. Row indices are allocated without reuse.
* Sample: the many continuations forced at each regular core bound the
  number of such cores, by counting children in the observed prefix tree.
  An exponential bound on exceptional binary samples now suppresses all
  bias. Averaging over endpoints restores overlapping block frequencies.

The general theorem is BinaryNormal.normal_of_first_two near the end.
-/

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

abbrev Bit := ZMod 2
abbrev Word := List Bit

def seg (b : ℕ → Bit) (i k : ℕ) : Word :=
  List.ofFn (fun j : Fin k => b (i+j.val))

def wnd (b : ℕ → Bit) (t k : ℕ) : Word := seg b (t-k) k

def Seen (b : ℕ → Bit) (N : ℕ) (w : Word) : Prop :=
  ∃ i : ℕ, i+w.length ≤ N ∧ seg b i w.length = w

def Branch (b : ℕ → Bit) (N : ℕ) (w : Word) : Prop :=
  ∀ d : Bit, Seen b N (w ++ [d])

def FirstTwo (b : ℕ → Bit) : Prop :=
  ∀ (k i j : ℕ), k ≤ i → i < j → wnd b i k = wnd b j k →
    (∀ t, k ≤ t → t < j → wnd b t k = wnd b j k → t = i) → b i ≠ b j

def L (b : ℕ → Bit) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ i ∈ Finset.Ico k t, wnd b i k = wnd b t k) t

def K (b : ℕ → Bit) (N : ℕ) : ℕ := (Finset.range (N+1)).sup (L b)

def asc (b : ℕ → Bit) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun t => L b t < L b (t+1)).card

@[simp] lemma seg_length (b : ℕ → Bit) (i k : ℕ) : (seg b i k).length = k := by
  simp [seg]

@[simp] lemma wnd_length (b : ℕ → Bit) (i k : ℕ) : (wnd b i k).length = k := by
  simp [wnd]

end
end BinaryNormal

namespace BinaryNormal
open Filter Finset
open scoped Topology
noncomputable section

namespace Runs

variable {b : ℕ → Bit} {t s k i j u v : ℕ}

lemma wnd_ext : wnd b t k = wnd b s k ↔
    ∀ j < k, b (t - k + j) = b (s - k + j) := by
  constructor
  · intro h j hj
    exact congrFun (List.ofFn_injective (by exact h :
      List.ofFn (fun a : Fin k => b (t - k + a.val)) =
      List.ofFn (fun a : Fin k => b (s - k + a.val)))) ⟨j, hj⟩
  · intro h
    unfold wnd seg
    exact congrArg List.ofFn (funext fun a => h a.val a.isLt)

lemma shrink (h : wnd b t k = wnd b s k)
    (ht : k ≤ t) (hs : k ≤ s) (hi : i ≤ k) : wnd b t i = wnd b s i := by
  refine wnd_ext.mpr fun j hj => ?_
  simpa only [show t - k + (k - i + j) = t - i + j by omega,
    show s - k + (k - i + j) = s - i + j by omega]
    using wnd_ext.mp h (k - i + j) (by omega)

lemma edge_iff (ht : k ≤ t) (hs : k ≤ s) :
    wnd b (t+1) (k+1) = wnd b (s+1) (k+1) ↔
      wnd b t k = wnd b s k ∧ b t = b s := by
  simp only [wnd_ext, Nat.add_sub_add_right]
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), by simpa only [Nat.sub_add_cancel ht, Nat.sub_add_cancel hs] using h k (by omega)⟩
  · rintro ⟨h,e⟩ j hj
    by_cases q : j = k
    · simpa only [q, Nat.sub_add_cancel ht, Nat.sub_add_cancel hs]
    exact h j (by omega)

lemma lead_iff (ht : k + 1 ≤ t) (hs : k + 1 ≤ s) :
    wnd b t (k+1) = wnd b s (k+1) ↔
      wnd b t k = wnd b s k ∧ b (t-(k+1)) = b (s-(k+1)) := by
  constructor
  · intro h
    exact ⟨shrink h ht hs (by omega), by simpa using wnd_ext.mp h 0 (by omega)⟩
  · rintro ⟨h,e⟩
    refine wnd_ext.mpr fun j hj => ?_
    cases j with
    | zero => simpa
    | succ j =>
      simpa only [show t - (k + 1) + (j + 1) = t - k + j by omega,
        show s - (k + 1) + (j + 1) = s - k + j by omega]
        using wnd_ext.mp h j (by omega)

end Runs

lemma L_le_self (b : ℕ → Bit) (t : ℕ) : L b t ≤ t := Nat.findGreatest_le _

lemma L_pos_iff (b : ℕ → Bit) (t k : ℕ) (hk : 0 < k) :
    k ≤ L b t ↔ ∃ i ∈ Finset.Ico k t, wnd b i k = wnd b t k := by
  constructor
  · intro h
    have ht := L_le_self b t
    have hn : ∃ i ∈ Ico (L b t) t, wnd b i (L b t) = wnd b t (L b t) :=
      (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest
        (fun k => ∃ i ∈ Ico k t, wnd b i k = wnd b t k) t = L b t from rfl)).2.1 (by omega)
    obtain ⟨i, hi, he⟩ := hn
    simp only [mem_Ico] at hi
    exact ⟨i, mem_Ico.mpr ⟨h.trans hi.1, hi.2⟩, Runs.shrink he hi.1 ht h⟩
  · rintro ⟨i, hi, he⟩
    exact Nat.le_findGreatest (by have := mem_Ico.mp hi; omega) ⟨i, hi, he⟩

namespace Runs

variable {b : ℕ → Bit} {t s k i j u v : ℕ}

lemma repeated (hi : k ≤ i) (hit : i < t) (h : wnd b i k = wnd b t k) :
    k ≤ L b t := by
  by_cases h0 : k = 0
  · omega
  exact (L_pos_iff b t k (by omega)).mpr ⟨i, mem_Ico.mpr ⟨hi, hit⟩, h⟩

lemma old_iff (b : ℕ → Bit) (t k : ℕ) :
    k < L b (t+1) ↔ ∃ i ∈ Ico k t, wnd b i k = wnd b t k ∧ b i = b t := by
  rw [Nat.lt_iff_add_one_le, L_pos_iff _ _ _ (by omega)]
  constructor
  · rintro ⟨i, hi, e⟩
    have := mem_Ico.mp hi
    cases i with
    | zero => omega
    | succ i =>
      exact ⟨i, mem_Ico.mpr (by omega), (edge_iff (by omega) (by omega)).mp e⟩
  · rintro ⟨i, hi, e⟩
    have := mem_Ico.mp hi
    exact ⟨i+1, mem_Ico.mpr (by omega), (edge_iff (by omega) (by omega)).mpr e⟩

end Runs

lemma L_succ_le (b : ℕ → Bit) (t : ℕ) : L b (t+1) ≤ L b t + 1 := by
  by_contra! h
  obtain ⟨i, hi, e, _⟩ := (Runs.old_iff b t (L b t + 1)).mp h
  have hf := Runs.repeated (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 e
  omega

namespace Runs

variable {b : ℕ → Bit} {t s k i j u v : ℕ}

def freshSet (b : ℕ → Bit) (k t : ℕ) : Finset ℕ :=
  (Ico k t).filter (fun i => L b (i+1) ≤ k)

@[simp] lemma mem_freshSet :
    i ∈ freshSet b k t ↔ k ≤ i ∧ i < t ∧ L b (i+1) ≤ k := by
  simp [freshSet, and_assoc]

def outCount (b : ℕ → Bit) (k t : ℕ) (w : Word) :=
  ((freshSet b k t).filter (fun i => wnd b i k = w)).card

def inCount (b : ℕ → Bit) (k t : ℕ) (w : Word) :=
  ((freshSet b k t).filter (fun i => wnd b (i+1) k = w)).card

lemma fresh_inj (ht : k ≤ t) (hs : k ≤ s) (hft : L b (t+1) ≤ k)
    (hfs : L b (s+1) ≤ k) (he : wnd b (t+1) (k+1) = wnd b (s+1) (k+1)) :
    t = s := by
  rcases lt_trichotomy t s with h | h | h
  · exact False.elim ((Nat.not_succ_le_self k) ((repeated (Nat.succ_le_succ ht) (Nat.succ_lt_succ h) he).trans hfs))
  · exact h
  · exact False.elim ((Nat.not_succ_le_self k) ((repeated (Nat.succ_le_succ hs) (Nat.succ_lt_succ h) he.symm).trans hft))

lemma inCount_le_two (b : ℕ → Bit) (k t : ℕ) (w : Word) :
    inCount b k t w ≤ 2 := by
  let f (i : ℕ) := b (i+1-(k+1))
  rw [show 2 = (Finset.univ : Finset Bit).card by simp [Bit, ZMod.card]]
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro i hi j hj he
  simp only [mem_coe, mem_filter, mem_freshSet] at hi hj
  exact fresh_inj hi.1.1 hj.1.1 hi.1.2.2 hj.1.2.2
    ((lead_iff (by omega) (by omega)).mpr ⟨hi.2.trans hj.2.symm, he⟩)

lemma outCount_of_old (hf : FirstTwo b) (hold : k < L b (t+1)) :
    2 ≤ outCount b k t (wnd b t k) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hex : ∃ i, k ≤ i ∧ i < t ∧ wnd b i k = wnd b t k ∧ k < L b (i+1)
    · obtain ⟨i, _, hit, he, ho⟩ := hex
      apply (ih _ hit ho).trans
      rw [he]
      apply card_le_card
      intro j hj
      simp only [mem_filter, mem_freshSet] at hj ⊢
      exact ⟨⟨hj.1.1, hj.1.2.1.trans hit, hj.1.2.2⟩, hj.2⟩
    obtain ⟨i, hi, he, hb⟩ := (old_iff b t k).mp hold
    have hi' := mem_Ico.mp hi
    have ex : ∃ j, k ≤ j ∧ j < t ∧ wnd b j k = wnd b t k ∧ j ≠ i := by
      by_contra! h
      exact hf k i t hi'.1 hi'.2 he h hb
    obtain ⟨j, hj, hjt, ej, ne⟩ := ex
    rw [show 2 = (insert j ({i} : Finset ℕ)).card by simp [ne]]
    apply card_le_card
    intro p hp
    have ins (p : ℕ) (kp : k ≤ p) (pt : p < t) (e : wnd b p k = wnd b t k) :
        p ∈ (freshSet b k t).filter (fun z => wnd b z k = wnd b t k) :=
      mem_filter.mpr ⟨mem_freshSet.mpr ⟨kp, pt, le_of_not_gt fun h => hex ⟨p, kp, pt, e, h⟩⟩, e⟩
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ins _ hj hjt ej
    · exact ins _ hi'.1 hi'.2 he

lemma balanced (hf : FirstTwo b) (hold : k < L b (t+1)) (w : Word) :
    inCount b k t w = outCount b k t w := by
  have le (z : Word) : inCount b k t z ≤ outCount b k t z := by
    by_cases h : ∃ i, k ≤ i ∧ i ≤ t ∧ wnd b i k = z ∧ k < L b (i+1)
    · obtain ⟨i, _, hit, rfl, ho⟩ := h
      apply (inCount_le_two _ _ _ _).trans
      apply (outCount_of_old hf ho).trans
      apply card_le_card
      intro j hj
      simp only [mem_filter, mem_freshSet] at hj ⊢
      exact ⟨⟨hj.1.1, hj.1.2.1.trans_le hit, hj.1.2.2⟩, hj.2⟩
    refine card_le_card_of_injOn Nat.succ ?_ (fun _ _ _ _ e => Nat.succ.inj e)
    intro i hi
    simp only [mem_coe, mem_filter, mem_freshSet] at hi ⊢
    rcases hi with ⟨⟨ki, it, _⟩, e⟩
    have k1 : k ≤ i + 1 := by omega
    refine ⟨⟨k1, lt_of_le_of_ne it ?_, le_of_not_gt fun ho => h ⟨i+1, k1, it, e, ho⟩⟩, e⟩
    intro eq
    change i+1=t at eq
    exact h ⟨i+1, k1, it, e, by rwa [eq]⟩
  let S := freshSet b k t
  let U := insert w ((S.image fun i => wnd b i k) ∪ (S.image fun i => wnd b (i+1) k))
  have h1 : ∀ i ∈ S, wnd b i k ∈ U := fun i hi =>
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi))
  have h2 : ∀ i ∈ S, wnd b (i+1) k ∈ U := fun i hi =>
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi))
  have same : ∑ z ∈ U, inCount b k t z = ∑ z ∈ U, outCount b k t z := by
    unfold inCount outCount
    rw [sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem h1, filter_true_of_mem h2]
  exact (sum_eq_sum_iff_of_le (fun z (_ : z ∈ U) => le z)).mp same w (mem_insert_self _ _)

end Runs

namespace Runs

variable {b : ℕ → Bit} {t s k i j u v : ℕ}

lemma add_fresh (ht : k ≤ t) (h : L b (t+1) ≤ k) :
    freshSet b k (t+1) = insert t (freshSet b k t) := by
  ext i
  simp only [mem_insert, mem_freshSet]
  rcases lt_trichotomy i t with q | rfl | q <;> simp_all <;> omega

lemma old_fresh (h : k < L b (t+1)) :
    freshSet b k (t+1) = freshSet b k t := by
  ext i
  simp only [mem_freshSet]
  by_cases e : i = t
  · subst i; omega
  omega

lemma balances_start (hf : FirstTwo b) (hs : s = k ∨ k < L b s) (w : Word) :
    inCount b k s w = outCount b k s w := by
  rcases hs with rfl | ho
  · simp [inCount, outCount, freshSet]
  · cases s with
    | zero => have := L_le_self b 0; omega
    | succ s =>
      unfold inCount outCount
      rw [old_fresh ho]
      exact balanced hf ho _

lemma closed (hf : FirstTwo b) (hks : k ≤ s) (hst : s ≤ t)
    (hs : s = k ∨ k < L b s) (ht : k < L b (t+1))
    (h : ∀ i, s ≤ i → i < t → L b (i+1) ≤ k) :
    wnd b s k = wnd b t k := by
  let w := wnd b s k
  have inv : inCount b k t w + 1 =
      outCount b k t w + if wnd b t k = w then 1 else 0 := by
    clear ht
    induction t, hst using Nat.le_induction with
    | base => simp [balances_start hf hs, w]
    | succ t hst ih =>
      have prev := ih (fun i hsi hit => h i hsi (by omega))
      have notin : t ∉ freshSet b k t := by simp
      unfold inCount outCount at prev ⊢
      have ins (p : ℕ → Prop) [DecidablePred p] :
          ((insert t (freshSet b k t)).filter p).card =
            ((freshSet b k t).filter p).card + if p t then 1 else 0 := by
        rw [filter_insert]
        by_cases q : p t
        · rw [if_pos q, if_pos q, card_insert_of_notMem (by simp [notin])]
        · rw [if_neg q, if_neg q, Nat.add_zero]
      rw [add_fresh (by omega) (h t hst (by omega)), ins, ins]
      omega
  rw [balanced hf ht] at inv
  split at inv
  · exact Eq.symm ‹wnd b t k = w›
  · omega

end Runs

namespace Runs

variable {b : ℕ → Bit} {t s k p i j u v : ℕ}

lemma least_hit (h : k ≤ L b t) :
    ∃ u, u ≤ t ∧ k ≤ L b u ∧ ∀ i < u, L b i < k := by
  have e : ∃ i, k ≤ L b i := ⟨t, h⟩
  exact ⟨Nat.find e, Nat.find_min' e h, Nat.find_spec e,
    fun i hi => lt_of_not_ge (Nat.find_min e hi)⟩

lemma prefix_hit (hf : FirstTwo b) (h : k + 1 ≤ L b t) (hm : ∀ i < t, L b i < k + 1) :
    wnd b (t-1) k = wnd b k k := by
  have := L_le_self b t
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.add_sub_cancel]
    symm
    exact closed hf le_rfl (by omega) (Or.inl rfl) h
      (fun i _ hi => Nat.le_of_lt_succ (hm (i+1) (by omega)))

lemma earlier_pair (hf : FirstTwo b) (h : k + 1 ≤ L b t) :
    ∃ u, u + 1 < t ∧ k ≤ L b u := by
  cases t with
  | zero => have := L_le_self b 0; omega
  | succ t =>
    obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.mp (outCount_of_old hf h)
    simp only [mem_filter, mem_freshSet] at hi hj
    rcases lt_or_gt_of_ne ne with q | q
    · exact ⟨j, Nat.succ_lt_succ hj.1.2.1,
        repeated hi.1.1 q (hi.2.trans hj.2.symm)⟩
    · exact ⟨i, Nat.succ_lt_succ hi.1.2.1,
        repeated hj.1.1 q (hj.2.trans hi.2.symm)⟩

/-- A prefix of period p cannot have more than 2p letters. -/
lemma prefix_short (hf : FirstTwo b) (hp : 0 < p)
    (h : ∀ j, j + p < k → b j = b (j+p)) : k ≤ 2*p := by
  by_contra! hlen
  have hex : ∃ t, p < t ∧ wnd b p p = wnd b t p := by
    refine ⟨2*p, by omega, wnd_ext.mpr fun j hj => ?_⟩
    simpa only [Nat.sub_self, zero_add, show 2*p - p + j = j+p by omega]
      using h j (by omega)
  let r := Nat.find hex
  have hmin : p < r ∧ wnd b p p = wnd b r p := Nat.find_spec hex
  have hr : r ≤ 2*p := by
    refine Nat.find_min' hex ⟨by omega, wnd_ext.mpr fun j hj => ?_⟩
    simpa only [Nat.sub_self, zero_add, show 2*p - p + j = j+p by omega]
      using h j (by omega)
  apply hf p p r le_rfl hmin.1 hmin.2
  · intro s hs hsr he
    by_contra hne
    exact Nat.find_min hex hsr ⟨by omega, hmin.2.trans he.symm⟩
  have hq : b 0 = b (r-p) := by simpa using wnd_ext.mp hmin.2 0 hp
  have h0 : b 0 = b p := by simpa using h 0 (by omega)
  have h1 : b (r-p) = b r := by
    simpa only [Nat.sub_add_cancel hmin.1.le] using h (r-p) (by omega)
  exact h0.symm.trans (hq.trans h1)

end Runs

namespace Runs

lemma quadratic {b : ℕ → Bit} (hf : FirstTwo b) (k t : ℕ) (h : k ≤ L b t) :
    k ^ 2 ≤ 4 * t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    obtain ⟨v, hv, hw, hvm⟩ := least_hit h
    obtain ⟨r, hr, hh⟩ := earlier_pair hf hw
    obtain ⟨u, hu, hu', hum⟩ := least_hit hh
    have bound := ih u hu'
    have ku := hu'.trans (L_le_self _ _)
    have kv := hw.trans (L_le_self _ _)
    have gap : k ≤ 2 * (v - u) - 1 := by
      cases k with
      | zero => omega
      | succ k =>
        have hu0 := prefix_hit hf hu' hum
        have hv0 := prefix_hit hf hw hvm
        let p := v - u - 1
        have no : k ≤ 2 * p := by
          refine prefix_short hf (show 0 < p from by unfold p; omega) ?_
          intro j hj
          have e := wnd_ext.mp hu0 (j+p) hj
          have f := wnd_ext.mp hv0 j (by omega)
          rw [Nat.sub_self, zero_add] at e f
          rw [show u - 1 - k + (j + p) = v - 1 - (k+1) + j by unfold p; omega] at e
          exact f.symm.trans e
        unfold p at no
        omega
    rw [add_sq, one_pow, mul_one]
    omega

lemma K_square {b : ℕ → Bit} (hf : FirstTwo b) (N : ℕ) :
    K b N ^ 2 ≤ 4 * N := by
  obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_eq_sup (range (N+1))
    (by exact nonempty_range_iff.mpr (by omega)) (L b)
  unfold K
  rw [ht']
  exact (quadratic hf _ _ le_rfl).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp ht)))

end Runs

theorem K_small (b : ℕ → Bit) (h : FirstTwo b) :
    Tendsto (fun N : ℕ => (K b N : ℝ) / N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c, hc⟩ := exists_nat_gt (4 / ε^2)
  filter_upwards [eventually_ge_atTop c] with N hN
  have h1 := hc.trans_le (show (c : ℝ) ≤ N by exact_mod_cast hN)
  have hn : 0 < (N : ℝ) := lt_trans (by positivity) h1
  have h2 : (K b N : ℝ)^2 ≤ 4 * (N : ℝ) := by exact_mod_cast Runs.K_square h N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn]
  have h3 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp h1) hn
  nlinarith [show 0 < ε * N by positivity]

end
end BinaryNormal

namespace BinaryNormal
open Filter Finset
open scoped Topology
noncomputable section

namespace Runs

variable {b : ℕ → Bit} {k s t p i j r : ℕ}

def charges (b : ℕ → Bit) (k s t : ℕ) : Finset ℕ :=
  (Ico s t).filter (fun i => L b (i+1) = k)

lemma last_old (b : ℕ → Bit) (k s t : ℕ) (hst : s ≤ t) (hs : s = k ∨ k < L b s) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ (u = k ∨ k < L b u) ∧ ∀ i, u ≤ i → i < t → L b (i+1) ≤ k := by
  let S := (Icc s t).filter fun i => i = k ∨ k < L b i
  have ne : S.Nonempty := ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hst⟩, hs⟩⟩
  have hu := mem_filter.mp (S.max'_mem ne)
  have hr := mem_Icc.mp hu.1
  refine ⟨S.max' ne, hr.1, hr.2, hu.2, ?_⟩
  intro i ui it
  by_contra! h
  have hi : i+1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, it⟩, Or.inr h⟩
  have := S.le_max' _ hi
  omega

/-- Compress a finite stretch of the walk: every complete fresh excursion at
    order k preserves the k-word, and so can be removed. -/
lemma compressed (hf : FirstTwo b) (hks : k < s) (hst : s ≤ t)
    (hs : k < L b s) (ht : k < L b t)
    (top : ∀ i, s ≤ i → i < t → L b (i+1) ≤ k+1) :
    ∀ j, j + (charges b (k+1) s t).card < k →
      b (s-k+(j+(charges b (k+1) s t).card)) = b (t-k+j) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases eq : t = s
    · subst t; simp [charges]
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨p, sp, pt, hp, run⟩ := last_old b k s t (by omega) (Or.inr hs)
      have old : k < L b p := hp.resolve_left (by omega)
      have endw := closed hf (show k ≤ p by omega) pt hp ht run
      have he : L b (t+1) = k+1 := by
        have := top t (by omega) (by omega)
        omega
      have ec : charges b (k+1) s (t+1) = insert t (charges b (k+1) s p) := by
        ext i
        simp only [charges, mem_filter, mem_Ico, mem_insert]
        by_cases e : i = t
        · subst i; omega
        by_cases u : p ≤ i ∧ i < t
        · have := run i u.1 u.2; omega
        omega
      intro j hj
      rw [ec, card_insert_of_notMem (by simp [charges, show ¬ t < p by omega])] at hj ⊢
      have prev := ih p (by omega) sp old (fun i si ip => top i si (by omega)) (j+1) (by omega)
      have next := wnd_ext.mp endw (j+1) (by omega)
      rw [show j + ((charges b (k+1) s p).card + 1) =
        j+1 + (charges b (k+1) s p).card by omega, prev, next]
      rw [show t-k+(j+1) = t+1-k+j by omega]

end Runs

namespace Runs

variable {b : ℕ → Bit} {s t u k j R : ℕ}

structure GoodStart (b : ℕ → Bit) (t s : ℕ) : Prop where
  ks : L b t ≤ s
  st : s ≤ t
  boundary : s = L b t ∨ L b t < L b s
  fresh : ∀ i, s ≤ i → i < t → L b (i+1) ≤ L b t

lemma has_start (b : ℕ → Bit) (t : ℕ) : ∃ s, GoodStart b t s := by
  obtain ⟨s, ks, st, bd, f⟩ := last_old b (L b t) (L b t) t (L_le_self b t) (Or.inl rfl)
  exact ⟨s, ks, st, bd, f⟩

def start (b : ℕ → Bit) (t : ℕ) := Classical.choose (has_start b t)

lemma start_ok (b : ℕ → Bit) (t : ℕ) : GoodStart b t (start b t) :=
  Classical.choose_spec (has_start b t)

lemma start_lt (h : L b t < L b (t+1)) : start b t < t := by
  have q := start_ok b t
  apply lt_of_le_of_ne q.st
  intro he
  have hk : t = L b t := by
    have bd := q.boundary
    rw [he] at bd
    omega
  obtain ⟨i, hi, _⟩ := (old_iff b t (L b t)).mp h
  have := mem_Ico.mp hi
  omega

def used (b : ℕ → Bit) (t : ℕ) := charges b (L b t) (start b t) t

lemma count_pos (h : L b t < L b (t+1)) : 0 < (used b t).card := by
  have := start_lt h
  exact card_pos.mpr ⟨t-1, mem_filter.mpr ⟨mem_Ico.mpr (by omega),
    by rw [Nat.sub_add_cancel (by omega)]⟩⟩

lemma used_disjoint (hu : L b u < L b (u+1)) (hut : u < t) :
    Disjoint (used b u) (used b t) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  simp only [used, charges, mem_filter, mem_Ico] at hi hj
  have := (start_ok b t).fresh u (by omega) hut
  omega

lemma period (hf : FirstTwo b) (h : L b t < L b (t+1))
    (he : L b t = k+1) (hs : start b t ≠ L b t) :
    ∀ i, i + (used b t).card < k →
      b (start b t - k + (i+(used b t).card)) = b (start b t - k + i) := by
  have f := start_ok b t
  have co := closed hf f.ks f.st f.boundary h f.fresh
  have lo := f.boundary.resolve_left hs
  have top := f.fresh
  have ks := f.ks
  have kt := L_le_self b t
  rw [he] at lo top ks kt co
  have e := shrink co ks kt (show k ≤ k+1 by omega)
  intro i hi
  unfold used at hi ⊢
  rw [he] at hi ⊢
  exact (compressed hf ks f.st (by omega) (by omega) top i hi).trans
    (wnd_ext.mp e i (by omega)).symm

end Runs

namespace Runs

variable {b : ℕ → Bit} {s t u k j R : ℕ}

abbrev Packet (R : ℕ) := ℕ × Bool × Bit × Bit × ℕ × (Fin R → Bit)

def packet (b : ℕ → Bit) (R t : ℕ) : Packet R :=
  (L b t, decide (start b t = L b t), b (start b t - L b t), b (start b t),
    (used b t).card, fun j => b (start b t - (L b t - 1) + j.val))

lemma periodic_ext (hf : FirstTwo b) (ht : L b t < L b (t+1))
    (hu : L b u < L b (u+1)) (he : L b t = k+1) (he' : L b u = k+1)
    (hs : start b t ≠ L b t) (hs' : start b u ≠ L b u)
    (hr : (used b t).card < R) (eq : (used b t).card = (used b u).card)
    (heq : ∀ j < R, b (start b t - k + j) = b (start b u - k + j)) :
    wnd b (start b t) k = wnd b (start b u) k := by
  have hp := count_pos ht
  have left := period hf ht he hs
  have right := period hf hu he' hs'
  rw [← eq] at right
  refine wnd_ext.mpr ?_
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i < R
    · exact heq _ h
    let j := i - (used b t).card
    have e : j + (used b t).card = i := by unfold j; omega
    have l := left j (by omega)
    have r := right j (by omega)
    rw [e] at l r
    exact l.trans ((ih j (by omega) (by omega)).trans r.symm)

lemma packet_inj (hf : FirstTwo b) (ht : L b t < L b (t+1))
    (hu : L b u < L b (u+1)) (hr : (used b t).card < R)
    (hq : packet b R t = packet b R u) : t = u := by
  have ft := start_ok b t
  have fu := start_ok b u
  have st := ft.ks
  have su := fu.ks
  simp only [packet, Prod.mk.injEq, decide_eq_decide] at hq
  obtain ⟨he, hd, ha, hb, hc, ep⟩ := hq
  have e : wnd b (start b t) (L b t) = wnd b (start b u) (L b t) := by
    by_cases h : start b t = L b t
    · rw [h, hd.mp h, he]
    cases idx : L b t with
    | zero => simp [wnd, seg]
    | succ k =>
      have hu' := he.symm.trans idx
      have same : ∀ j < R, b (start b t - k + j) = b (start b u - k + j) := by
        rw [idx, hu'] at ep
        intro j hj
        exact congrFun ep ⟨j, hj⟩
      rw [idx, hu'] at ha
      exact (lead_iff (by omega) (by omega)).mpr
        ⟨periodic_ext hf ht hu idx hu' h (fun h' => h (hd.mpr h')) hr hc same, ha⟩
  have hs : start b t = start b u := by
    have a := ft.fresh _ le_rfl (start_lt ht)
    have d := fu.fresh _ le_rfl (start_lt hu)
    rw [← he] at su d
    exact fresh_inj st su a d ((edge_iff st su).mpr ⟨e, hb⟩)
  have ht' := start_lt ht
  have hu' := start_lt hu
  rcases lt_trichotomy t u with h | h | h
  · have := fu.fresh t (by omega) h; omega
  · exact h
  · have := ft.fresh u (by omega) h; omega

end Runs

namespace Runs

/-- A short run records its base point using a bounded periodic prefix, and
    every long run consumes at least R disjoint time indices. -/
lemma count_bound {b : ℕ → Bit} (hf : FirstTwo b) (N R : ℕ) :
    asc b N * R ≤ N + (K b N + 1) * (2 * (2 * (2 * (R * 2^R)))) * R := by
  let E := (range N).filter fun t => L b t < L b (t+1)
  let S := E.filter fun t => (used b t).card < R
  let T := E.filter fun t => ¬ (used b t).card < R
  have hET : S.card + T.card = asc b N :=
    Finset.card_filter_add_card_filter_not _
  have hshort : S.card ≤ (K b N + 1) * (2 * (2 * (2 * (R * 2^R)))) := by
    let C : Finset (Packet R) := range (K b N+1) ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ range R ×ˢ univ
    have hc : C.card = (K b N + 1) * (2 * (2 * (2 * (R * 2^R)))) := by
      simp [C, Bit, ZMod.card]
    rw [← hc]
    refine card_le_card_of_injOn (packet b R) ?_ ?_
    · intro t ht
      simp only [S, E, mem_coe, mem_filter, mem_range] at ht
      have hk : L b t ≤ K b N := le_sup (f := L b) (mem_range.mpr (by omega : t < N+1))
      simp [C, packet, ht.2, Nat.lt_succ_of_le hk, Classical.em]
    · intro t ht u hu h
      simp only [S, E, mem_coe, mem_filter, mem_range] at ht hu
      exact packet_inj hf ht.1.2 hu.1.2 ht.2 h
  have hlong : T.card * R ≤ N := by
    have sub : T.biUnion (used b) ⊆ range N := by
      intro i hi
      obtain ⟨t, ht, hi⟩ := mem_biUnion.mp hi
      simp only [T, E, mem_filter, mem_range] at ht
      exact mem_range.mpr (((mem_Ico.mp (mem_filter.mp hi).1).2).trans ht.1.1)
    have sep : (T : Set ℕ).PairwiseDisjoint (used b) := by
      intro t ht u hu hne
      simp only [T, E, mem_coe, mem_filter] at ht hu
      rcases lt_or_gt_of_ne hne with h | h
      · exact used_disjoint ht.1.2 h
      · exact (used_disjoint hu.1.2 h).symm
    calc
      _ = ∑ _t ∈ T, R := by simp
      _ ≤ ∑ t ∈ T, (used b t).card := sum_le_sum fun _ ht =>
        le_of_not_gt (mem_filter.mp ht).2
      _ = (T.biUnion (used b)).card := (card_biUnion sep).symm
      _ ≤ N := by simpa using card_le_card sub
  rw [← hET, add_mul, add_comm]
  exact Nat.add_le_add hlong (Nat.mul_le_mul_right R hshort)

end Runs

theorem asc_small (b : ℕ → Bit) (h : FirstTwo b) :
    Tendsto (fun N : ℕ => (asc b N : ℝ) / N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := exists_nat_gt (2 / ε)
  let C : ℕ := 2 * (2 * (2 * (R * 2^R)))
  have pos : 0 < (R : ℝ) := lt_trans (by positivity) hR
  have vanishes : Tendsto (fun N : ℕ => ((K b N : ℝ) / N + 1 / (N : ℝ)) * C)
      atTop (𝓝 0) := by
    simpa using ((K_small b h).add tendsto_one_div_atTop_nhds_zero_nat).mul_const (C : ℝ)
  filter_upwards [Metric.tendsto_nhds.mp vanishes (ε/2) (by positivity),
    eventually_gt_atTop (0:ℕ)] with N hu hn
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have bound : (asc b N : ℝ) * R ≤ N + ((K b N : ℝ)+1) * C * R := by
    exact_mod_cast (show asc b N * R ≤ N + (K b N + 1) * C * R from
      Runs.count_bound h N R)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← add_div, div_mul_eq_mul_div,
    div_lt_iff₀ hN] at hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hN]
  apply (mul_lt_mul_iff_left₀ pos).mp
  have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hR) hN
  have h2 := mul_lt_mul_of_pos_right hu pos
  linarith

end
end BinaryNormal

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

/-- A locally regular core. The predictor F records first followers. -/
def Regular (b : ℕ → Bit) (N D : ℕ) (x : Word) : Prop :=
  ∃ F : Word → Bit, ∀ W : Word, x <:+: W → W.length ≤ x.length+D → Seen b N W →
    Seen b N (W ++ [F W]) ∧
    (∀ (z : Word) (c : Bit), W = z ++ [c] →
      ∃ a : Bit, Seen b N (a :: W) ∧ F (a :: z) = c) ∧
    (∀ (z : Word) (a c : Bit), (a :: z ++ [c]) <+: W → x.length ≤ z.length+1 →
      F (a :: z ++ [c]) = F (z ++ [c]) + c + F (a :: z))

def Growth (b : ℕ → Bit) (D E T : ℕ) : Prop :=
  ∀ (N : ℕ) (x v : Word), 0 < x.length → v.length = D-1 →
    Regular b N D x → Branch b N (x ++ v) →
    ∃ A : Finset Word, 2^T ≤ A.card ∧ ∀ u ∈ A, u.length = E ∧ Seen b N (x ++ u)

end
end BinaryNormal

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

open Polynomial

def Projective (D : ℕ) (A : ℕ → Polynomial Bit → Prop) : Prop :=
  (∃ C, A D C ∧ C.coeff 0 = 1) ∧
  ∀ (d : ℕ), d ≤ D → ∀ C, A d C → C.coeff 0 = 1 →
    ∀ h < d, ∃ C', A (d-1) C' ∧ X*C' = C + (1+X)^h

def Inflate (D E T : ℕ) : Prop :=
  ∀ A : ℕ → Polynomial Bit → Prop, Projective D A →
    ∃ S : Finset (Polynomial Bit), 2^T ≤ S.card ∧ ∀ C ∈ S, A E C

end
end BinaryNormal

namespace BinaryNormal
open Filter Finset
open scoped Topology
noncomputable section

open Polynomial

namespace Slides

/-- Error of the last bit against the predictor evaluated on the preceding word. -/
def err (F : Word → Bit) (w : Word) : Bit := w.getLastD 0 + F w.dropLast

/-- The d most recent prediction errors, with the newest as constant term. -/
def code (F : Word → Bit) : ℕ → Word → Polynomial Bit
  | 0, _ => 0
  | d+1, w => C (err F w) + X * code F d w.dropLast

variable {b : ℕ → Bit} {N D k : ℕ} {F : Word → Bit} {x z : Word}

lemma snoc {w : Word} (h : 0 < w.length) : ∃ z : Word, ∃ c : Bit, w = z ++ [c] := by
  have hn : w ≠ [] := by intro e; simp [e] at h
  exact ⟨w.dropLast, w.getLast hn, (List.dropLast_append_getLast hn).symm⟩

@[simp] lemma err_snoc (F : Word → Bit) (z : Word) (c : Bit) :
    err F (z ++ [c]) = c + F z := by simp [err]

lemma code_snoc (F : Word → Bit) (d : ℕ) (z : Word) (c : Bit) :
    code F (d+1) (z ++ [c]) = C (c + F z) + X * code F d z := by simp [code]

def Pascal (F : Word → Bit) (k : ℕ) (w : Word) : Prop :=
  ∀ (z : Word) (a c : Bit), (a :: z ++ [c]) <+: w → k ≤ z.length+1 →
    F (a :: z ++ [c]) = F (z ++ [c]) + c + F (a :: z)

lemma shift_err (hk : 0 < k) (a v : Bit) (h : k ≤ z.length)
    (hp : Pascal F k (a :: z)) :
    err F (z ++ [v]) = (v + F (a :: z)) + err F (a :: z) := by
  obtain ⟨t,c,rfl⟩ := snoc (show 0 < z.length by omega)
  have e := hp t a c (by exact List.prefix_rfl) (by simpa using h)
  rw [err_snoc, show a :: (t ++ [c]) = (a :: t) ++ [c] by rfl, err_snoc, e]
  rw [add_assoc (F (t ++ [c])), add_assoc v, add_assoc _ (c + F (a :: t)),
    CharTwo.add_self_eq_zero, add_zero]

/-- A step using an arbitrary follower has the Pascal update below, with the
constant correction term vanishing for the prescribed follower. -/
lemma shift_code_aux (hk : 0 < k) (d : ℕ) (a v : Bit) (h : k + d ≤ z.length)
    (hp : Pascal F k (a :: z)) :
    code F (d+1) (z ++ [v]) =
      C (v + F (a :: z)) + code F (d+1) (a :: z) + X * code F d (a :: z) := by
  induction d generalizing z v with
  | zero =>
    simp only [code, shift_err hk a v (by omega) hp, map_add, mul_zero, add_zero]
  | succ d ih =>
    have he := shift_err hk a v (by omega) hp
    rw [err_snoc] at he
    obtain ⟨t,c,rfl⟩ := snoc (show 0 < z.length by omega)
    have ht : Pascal F k (a :: t) := fun q u v hq hlen =>
      hp q u v (hq.trans (List.prefix_append (a :: t) [c])) hlen
    simp only [List.length_append, List.length_singleton] at h
    rw [code_snoc, ih c (by omega) ht, he, map_add,
      show a :: (t ++ [c]) = (a :: t) ++ [c] by rfl, err_snoc, code_snoc, code_snoc]
    ring

lemma shift_code (hk : 0 < k) (d : ℕ) (a : Bit) (h : k + d ≤ z.length)
    (hp : Pascal F k (a :: z)) :
    code F (d+1) (z ++ [F (a :: z)]) =
      code F (d+1) (a :: z) + X * code F d (a :: z) := by
  rw [shift_code_aux hk d a _ h hp, CharTwo.add_self_eq_zero, map_zero, zero_add]

def Predicts (F : Word → Bit) (b : ℕ → Bit) (N D : ℕ) (x : Word) : Prop :=
  ∀ W : Word, x <:+: W → W.length ≤ x.length+D → Seen b N W →
    Seen b N (W ++ [F W]) ∧
    (∀ (z : Word) (c : Bit), W = z ++ [c] →
      ∃ a : Bit, Seen b N (a :: W) ∧ F (a :: z) = c) ∧
    Pascal F x.length W

lemma seg_join (b : ℕ → Bit) (i j k : ℕ) :
    seg b i (j+k) = seg b i j ++ seg b (i+j) k := by
  simp [seg, List.ofFn_add, add_assoc]

lemma seen_prefix {w v : Word} (h : Seen b N (w ++ v)) : Seen b N w := by
  obtain ⟨i,hi,he⟩ := h
  rw [List.length_append] at hi he
  rw [seg_join] at he
  exact ⟨i, by omega, List.append_inj_left he (by simp)⟩

lemma seen_tail {w : Word} {a : Bit} (h : Seen b N (a :: w)) : Seen b N w := by
  change Seen b N ([a] ++ w) at h
  obtain ⟨i,hi,he⟩ := h
  rw [List.length_append] at hi he
  rw [seg_join] at he
  exact ⟨i+[a].length, by omega, List.append_inj_right he (by simp)⟩

lemma coeff_zero (F : Word → Bit) (w : Word) (d : ℕ) :
    (code F (d+1) w).coeff 0 = err F w := by simp [code]

/-- Step left h times, drop the last bit, then step right h times. We track
the identity for every truncation of the code, avoiding polynomial division. -/
lemma project (hx : 0 < x.length) (reg : Predicts F b N D x)
    (h : ℕ) (p s : Word) (eh : h < s.length) (hlen : p.length + s.length ≤ D)
    (hs : Seen b N (p ++ x ++ s)) (herr : err F (p ++ x ++ s) = 1) :
    ∃ u : Word, u.length + 1 = s.length ∧ Seen b N (p ++ x ++ u) ∧
      ∀ j, h ≤ j → j < p.length + s.length →
        X * code F j (p ++ x ++ u) = code F (j+1) (p ++ x ++ s) + (1+X)^h := by
  induction h generalizing p s with
  | zero =>
    obtain ⟨u,c,rfl⟩ := snoc eh
    rw [← List.append_assoc] at hs herr
    refine ⟨u, by simp, seen_prefix hs, fun j _ _ => ?_⟩
    rw [← List.append_assoc]
    simp only [code, herr, List.dropLast_concat, map_one, pow_zero]
    rw [add_comm 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  | succ h ih =>
    obtain ⟨t,c,rfl⟩ := snoc (show 0 < s.length by omega)
    simp only [List.length_append, List.length_singleton] at eh hlen
    have r := reg _ (List.infix_append p x (t ++ [c])) (by simp; omega) hs
    obtain ⟨a,ha,fa⟩ := r.2.1 (p ++ x ++ t) c (List.append_assoc _ _ _).symm
    rw [← List.append_assoc] at ha herr
    have cur : Seen b N (a :: (p ++ x ++ t)) :=
      seen_prefix (v := [c]) ha
    have hp : Pascal F x.length (a :: (p ++ x ++ t)) :=
      (reg _ (List.infix_append (a::p) x t) (by simp; omega) cur).2.2
    have ea : err F (a :: (p ++ x ++ t)) = 1 := by
      have ee := shift_err hx a c (by simp; omega) hp
      rw [fa, CharTwo.add_self_eq_zero, zero_add] at ee
      exact ee.symm.trans herr
    obtain ⟨u,hu,su,huu⟩ := ih (a::p) t (by omega) (by simp; omega) cur ea
    have r' := reg _ (List.infix_append (a::p) x u) (by simp; omega) su
    have hp' : Pascal F x.length (a :: (p ++ x ++ u)) := r'.2.2
    refine ⟨u ++ [F (a :: (p ++ x ++ u))], by simp [hu], ?_, ?_⟩
    · rw [← List.append_assoc]
      exact seen_tail (a := a) r'.1
    intro j hj jh
    simp only [List.length_append, List.length_singleton] at jh
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons, List.cons_append] at huu
      have hhi := huu (j+1) (by omega) (by omega)
      have hlo := huu j (by omega) (by omega)
      rw [← List.append_assoc, ← List.append_assoc, ← fa,
        shift_code hx j a (by simp; omega) hp', shift_code hx (j+1) a (by simp; omega) hp,
        pow_succ, mul_add X, hhi, hlo]
      ring

def Admits (F : Word → Bit) (b : ℕ → Bit) (N : ℕ) (x : Word)
    (d : ℕ) (q : Polynomial Bit) : Prop :=
  ∃ s : Word, s.length = d ∧ Seen b N (x ++ s) ∧ code F d (x ++ s) = q

lemma projective (hD : 1 ≤ D) (hx : 0 < x.length) (reg : Predicts F b N D x)
    (v : Word) (hv : v.length = D-1) (hb : Branch b N (x ++ v)) :
    Projective D (Admits F b N x) := by
  constructor
  · let c := 1 + F (x ++ v)
    refine ⟨code F D (x ++ v ++ [c]), ⟨v ++ [c], by simp; omega,
      by rw [← List.append_assoc]; exact hb c, by rw [← List.append_assoc]⟩, ?_⟩
    rw [show D = D-1+1 by omega, coeff_zero, err_snoc]
    dsimp [c]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rintro (_|d) hd _ ⟨s,hs,hsn,rfl⟩ hc h hh
    · omega
    rw [coeff_zero] at hc
    obtain ⟨u,hu,su,eu⟩ := project hx reg h [] s (by omega) (by simp; omega) hsn hc
    refine ⟨code F d (x ++ u), ⟨u, by omega, su, rfl⟩, ?_⟩
    exact eu d (by omega) (by simp; omega)

end Slides

lemma growth_of_inflate (b : ℕ → Bit) (D E T : ℕ) (hD : 1 ≤ D) (_hE : E ≤ D)
    (hi : Inflate D E T) : Growth b D E T := by
  classical
  intro N x v hx hv reg hb
  obtain ⟨F,reg⟩ := reg
  obtain ⟨S,hS,hs⟩ := hi _ (Slides.projective (F := F) hD hx reg v hv hb)
  have lift : ∀ q : Polynomial Bit, ∃ u : Word, q ∈ S →
      u.length = E ∧ Seen b N (x ++ u) ∧ Slides.code F E (x ++ u) = q := by
    intro q
    by_cases h : q ∈ S
    · obtain ⟨u,hu⟩ := hs q h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨[], fun h' => (h h').elim⟩
  choose f hf using lift
  refine ⟨S.image f, ?_, ?_⟩
  · rw [card_image_of_injOn]
    · exact hS
    intro q hq r hr e
    rw [← (hf q hq).2.2, e, (hf r hr).2.2]
  · intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact ⟨(hf q hq).1, (hf q hq).2.1⟩

end
end BinaryNormal

namespace BinaryNormal
open Filter Finset
open scoped Topology
noncomputable section

open Polynomial

namespace Code

lemma bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  have ha : a.val < 2 := ZMod.val_lt a
  have he : (a.val : Bit) = a := ZMod.natCast_zmod_val a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h|h
  · left; simpa [h] using he.symm
  · right; simpa [h] using he.symm

lemma two_coeffs (a b : Bit) :
    ∃ j : ℕ, j < 4 ∧ ((1+X : Polynomial Bit)^j).coeff 1 = a ∧
      ((1+X : Polynomial Bit)^j).coeff 2 = b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl
  · refine ⟨0, by decide, ?_, ?_⟩ <;> rw [coeff_one_add_X_pow] <;> decide
  · refine ⟨2, by decide, ?_, ?_⟩ <;> rw [coeff_one_add_X_pow] <;> decide
  · refine ⟨1, by decide, ?_, ?_⟩ <;> rw [coeff_one_add_X_pow] <;> decide
  · refine ⟨3, by decide, ?_, ?_⟩ <;> rw [coeff_one_add_X_pow] <;> decide

lemma dummy_zero {i e n : ℕ} (h : i + e < n) :
    (((1+X : Polynomial Bit)^i * X^e).coeff n = 0) := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow]
  have ht : (1+X : Polynomial Bit).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  have hd : ((1+X : Polynomial Bit)^i).natDegree ≤ i :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left i ht)
  omega

lemma composed_step {e : ℕ} {q r : Polynomial Bit} (i : ℕ)
    (eq : X * r = q + (1+X)^e) :
    (X^(i+1)*r).comp (1+X) = (X^i*q).comp (1+X) + (1+X)^i * X^e := by
  rw [pow_succ, mul_assoc, eq, mul_add, add_comp, mul_comp (X^i) ((1+X)^e),
    pow_comp, X_comp, pow_comp, add_comp, one_comp, X_comp,
    ← add_assoc (1 : Polynomial Bit), CharTwo.add_self_eq_zero, zero_add]

lemma pair_steps {D i : ℕ} {A : ℕ → Polynomial Bit → Prop} (ha : Projective D A)
    (hi : i + 4 ≤ D) (q : Polynomial Bit) (hq : A (D-i) q) (h0 : q.coeff 0 = 1)
    (d : ℕ) (hd : d < D-(i+1)) :
    ∃ r : Polynomial Bit, A (D-(i+2)) r ∧ r.coeff 0 = 1 ∧
      ∃ e : ℕ, e < 4 ∧ (X^(i+2)*r).comp (1+X) =
        (X^i*q).comp (1+X) + (1+X)^i * X^e + (1+X)^(i+1) * X^d := by
  obtain ⟨e,he,ee1,ee2⟩ := two_coeffs (q.coeff 1 + 1)
    (q.coeff 2 + (1 + ((1+X : Polynomial Bit)^d).coeff 1))
  obtain ⟨s,hs,es⟩ := ha.2 (D-i) (by omega) q hq h0 e (by omega)
  have hs0 : s.coeff 0 = 1 := by
    rw [← coeff_X_mul, es, coeff_add, ee1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  obtain ⟨r,hr,er⟩ := ha.2 (D-i-1) (by omega) s hs hs0 d (by omega)
  refine ⟨r, by rwa [show D-(i+2) = D-i-1-1 by omega], ?_, e, he, ?_⟩
  · rw [← coeff_X_mul, er, coeff_add, ← coeff_X_mul s, es, coeff_add, ee2,
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  · rw [composed_step (i+1) er, composed_step i es]

/-- Two successive projection choices are available for each prescribed odd
index. The preceding even choice sets both needed parities and only changes
coefficients of degree at most m+2 after the change of variables. -/
lemma realise {D m : ℕ} {A : ℕ → Polynomial Bit → Prop} (ha : Projective D A)
    (hm : m%2 = 0) (hd : m+3 ≤ D) (c : Polynomial Bit) (hc : A D c)
    (h0 : c.coeff 0 = 1) (f : ℕ → ℕ) (hf : ∀ i < m, f i < D-i)
    (he : ∀ i < m, i%2 = 0 → f i = 0) :
    ∃ c' : Polynomial Bit, A (D-m) c' ∧ ∀ n : ℕ, m+3 ≤ n →
      ((X^m*c').comp (1+X)).coeff n = (c.comp (1+X)).coeff n +
        (∑ i ∈ Finset.range m, (1+(X : Polynomial Bit))^i * X^(f i)).coeff n := by
  have aux : ∀ t : ℕ, 2*t ≤ m →
      ∃ q : Polynomial Bit, A (D-2*t) q ∧ q.coeff 0 = 1 ∧
        ∀ n : ℕ, m+3 ≤ n →
          ((X^(2*t)*q).comp (1+X)).coeff n = (c.comp (1+X)).coeff n +
            (∑ i ∈ Finset.range (2*t), (1+(X : Polynomial Bit))^i * X^(f i)).coeff n := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨c, by simpa using hc, h0, by simp⟩
    | succ t ih =>
      rw [Nat.mul_succ]
      intro ht
      obtain ⟨q,hq,hq0,eq⟩ := ih (by omega)
      obtain ⟨r,hr,hr0,e,he',er⟩ := pair_steps ha (by omega : 2*t + 4 ≤ D) q hq hq0
        (f (2*t+1)) (hf _ (by omega))
      refine ⟨r, hr, hr0, fun n hn => ?_⟩
      rw [er, sum_range_succ, sum_range_succ, he (2*t) (by omega) (by omega)]
      simp only [coeff_add, dummy_zero (by omega : 2*t + e < n),
        dummy_zero (by omega : 2*t + 0 < n), eq n hn, add_assoc]
  have e : 2*(m/2) = m := by omega
  obtain ⟨q,hq,_,eq⟩ := aux (m/2) (by omega)
  rw [e] at hq eq
  exact ⟨q,hq,eq⟩

end Code

end
end BinaryNormal

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

namespace Code

abbrev Mask (p : ℕ) := Finset (Fin p)
abbrev Anchor (p s : ℕ) := Fin s × (Fin p → Fin (s-1))
abbrev Rest (p s : ℕ) := Fin (s/2) × (Fin p → Fin (s/2))

variable {p s : ℕ}

def value (s : ℕ) {p : ℕ} (w : Fin p → ℕ) : ℕ :=
  ∑ i : Fin p, w i * s ^ i.val

lemma value_succ (s : ℕ) (w : Fin (p+1) → ℕ) :
    value s w = w 0 + s * value s (fun i => w i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma value_lt {w : Fin p → ℕ} (_hs : 0 < s) (hw : ∀ i, w i < s) :
    value s w < s ^ p := by
  induction p with
  | zero => simp [value]
  | succ p ih =>
    rw [value_succ, pow_succ']
    have h := Nat.mul_le_mul_left s (ih (fun i => hw i.succ))
    rw [Nat.mul_succ] at h
    have := hw 0
    omega

lemma parse {a b x y : ℕ} (ha : a < s) (hb : b < s)
    (h : a + s*x = b + s*y) : a = b ∧ x = y := by
  have hs : 0 < s := by omega
  have hw : a = b := by
    have hw := congrArg (· % s) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hw
  exact ⟨hw, Nat.eq_of_mul_eq_mul_left hs (by omega)⟩

lemma value_inj {v w : Fin p → ℕ} (hv : ∀ i, v i < s) (hw : ∀ i, w i < s)
    (he : value s v = value s w) : v = w := by
  induction p with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ p ih =>
    rw [value_succ, value_succ] at he
    obtain ⟨h₁,h₂⟩ := parse (hv 0) (hw 0) he
    funext i
    refine Fin.cases h₁ (fun j => ?_) i
    exact congrFun (ih (fun j => hv j.succ) (fun j => hw j.succ) h₂) j

def addMask (v : Fin p → ℕ) (q : Mask p) : Fin p → ℕ :=
  fun i => v i + if i ∈ q then 1 else 0

def weight (s : ℕ) (q : Mask p) : ℕ := ∑ i ∈ q, s^(i.val+1)

def num (a : Anchor p s) : ℕ := a.1.val + s * value s (fun i => (a.2 i).val)

def twist (r : Rest p s) : ℕ := 2*r.1.val+1 + s * value s (fun i => 2*(r.2 i).val)

lemma value_addMask (v : Fin p → ℕ) (q : Mask p) :
    s * value s (addMask v q) = s * value s v + weight s q := by
  unfold value addMask weight
  simp only [add_mul, sum_add_distrib, mul_add]
  congr 1
  rw [Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← pow_succ']
  simp

lemma left_dn (a : Anchor p s) (q : Mask p) :
    num a + weight s q = a.1.val + s * value s (addMask (fun i => (a.2 i).val) q) := by
  rw [value_addMask, num, add_assoc]

lemma right_dn (r : Rest p s) (q : Mask p) :
    twist r + weight s q = (2*r.1.val+1) +
      s * value s (addMask (fun i => 2*(r.2 i).val) q) := by
  rw [value_addMask, twist, add_assoc]

lemma anchorDigit (a : Anchor p s) (q : Mask p) (i : Fin p) :
    addMask (fun i => (a.2 i).val) q i < s := by
  have := (a.2 i).isLt
  simp only [addMask]
  split <;> omega

lemma restDigit (r : Rest p s) (q : Mask p) (i : Fin p) :
    addMask (fun i => 2*(r.2 i).val) q i < s := by
  have := (r.2 i).isLt
  simp only [addMask]
  split <;> omega

lemma anchor_lt (a : Anchor p s) (q : Mask p) :
    num a + weight s q < s^(p+1) := by
  have := a.1.isLt
  have h := Nat.mul_le_mul_left s (value_lt (by omega) (anchorDigit a q))
  rw [left_dn, pow_succ']
  rw [Nat.mul_succ] at h
  omega

lemma rest_lt (r : Rest p s) (q : Mask p) :
    twist r + weight s q < s^(p+1) := by
  have := r.1.isLt
  have h := Nat.mul_le_mul_left s (value_lt (by omega) (restDigit r q))
  rw [right_dn, pow_succ']
  rw [Nat.mul_succ] at h
  omega

lemma rest_inj {r r' : Rest p s} {q q' : Mask p}
    (he : twist r + weight s q = twist r' + weight s q') : r = r' ∧ q = q' := by
  rw [right_dn,right_dn] at he
  obtain ⟨h₁,h₂⟩ := parse (by have := r.1.isLt; omega : 2*r.1.val+1 < s)
    (by have := r'.1.isLt; omega : 2*r'.1.val+1 < s) he
  have hw := value_inj (restDigit r q) (restDigit r' q') h₂
  constructor
  · refine Prod.ext (Fin.ext (by omega)) (funext fun i => Fin.ext ?_)
    have := congrFun hw i
    simp only [addMask] at this
    split_ifs at this <;> omega
  · ext i
    have := congrFun hw i
    simp only [addMask] at this
    split_ifs at this <;> first | omega | tauto

lemma rest_odd (r : Rest p s) (q : Mask p) (hs : s%2 = 0) :
    (twist r + weight s q)%2 = 1 := by
  rw [right_dn, Nat.add_mod, Nat.mul_mod s, hs]
  omega

def height (a : Anchor p s) : ℕ := ∑ i, (a.2 i).val

def color (a : Anchor p s) : ℕ := ∑ i : Fin p, i.val * (a.2 i).val

lemma addMask_sum (v : Fin p → ℕ) (q : Mask p) :
    (∑ i, addMask v q i) = (∑ i, v i) + q.card := by
  simp [addMask, sum_add_distrib]

lemma addMask_col (v : Fin p → ℕ) (j : Fin p) :
    (∑ i : Fin p, i.val * addMask v {j} i) = (∑ i : Fin p, i.val * v i) + j.val := by
  simp [addMask, mul_add, sum_add_distrib]

lemma neighbor {a c : Anchor p s} {i : Fin p} {q : Mask p}
    (hc : color a % p = color c % p) (hh : height c ≤ height a)
    (hq : q.Nonempty) (he : num a + weight s q = num c + weight s {i}) :
    a = c ∧ q = {i} := by
  rw [left_dn,left_dn] at he
  obtain ⟨h₁,h₂⟩ := parse a.1.isLt c.1.isLt he
  have hw := value_inj (anchorDigit a q) (anchorDigit c {i}) h₂
  have hsum : height a + q.card = height c + 1 := by
    have := congrArg (fun z : Fin p → ℕ => ∑ i, z i) hw
    simpa [addMask_sum,height] using this
  have hp := Finset.card_pos.mpr hq
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show q.card = 1 by omega)
  have hcol : color a + j.val = color c + i.val := by
    have := congrArg (fun z : Fin p → ℕ => ∑ i, i.val * z i) hw
    simpa [addMask_col,color] using this
  have hji : j = i := by
    have hd := congrArg (· % p) hcol
    rw [Nat.add_mod, Nat.add_mod (color c), hc, ← Nat.add_mod, ← Nat.add_mod] at hd
    have hi : j.val ≡ i.val [MOD p] := Nat.ModEq.add_left_cancel' (color c) hd
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] using hi
  subst j
  refine ⟨Prod.ext (Fin.ext h₁) (funext fun l => Fin.ext ?_),rfl⟩
  have ht := congrFun hw l
  simp only [addMask] at ht
  omega

lemma anchors (hp : 0 < p) (hs : p ∣ s) :
    ∃ A : Finset (Anchor p s), p*A.card = s * (s-1)^p ∧
      ∀ a ∈ A, ∀ c ∈ A, color a % p = color c % p := by
  let f (a : Anchor p s) := color a % p
  let t := s * (s-1)^p / p
  have hdiv : p*t = s * (s-1)^p := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hs _)
  have hcard : Fintype.card (Anchor p s) = s*(s-1)^p := by simp [Anchor]
  obtain ⟨j,_,hj⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.univ) (t := Finset.range p) (f := f) (n := t)
    (fun a _ => mem_range.mpr (Nat.mod_lt _ hp))
    (nonempty_range_iff.mpr hp.ne') (by simp [hdiv,hcard])
  obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq hj
  exact ⟨A,by rw [hc,hdiv],fun a ha c hc =>
    (mem_filter.mp (hA ha)).2.trans (mem_filter.mp (hA hc)).2.symm⟩

lemma card_mask (p : ℕ) : Fintype.card (Mask p) = 2^p := by simp [Mask]

lemma card_rest (p s : ℕ) : Fintype.card (Rest p s) = (s/2)^(p+1) := by
  simp [Rest, pow_succ']

open scoped symmDiff

abbrev Slot (p P : ℕ) := Fin P × Mask p

variable {P : ℕ}

def swapMask (q : Mask p) (r : Slot p P) : Slot p P := (r.1,r.2 ∆ q)

lemma swap_cancel (q : Mask p) (r : Slot p P) :
    swapMask q (swapMask q r) = r := by
  simp [swapMask]

lemma add_fresh {α β : Type} [DecidableEq α] [DecidableEq β] {A : Finset α} {a : α} {f g : α → β}
    (hf : Set.InjOn f A) (h : ∀ x ∈ A, g x = f x)
    (ha : g a ∉ A.image f) :
    Set.InjOn g (insert a A : Finset α) := by
  intro x hx0 y hy0 he
  rcases Finset.mem_insert.mp hx0 with rfl | hx
  · rcases Finset.mem_insert.mp hy0 with rfl | hy
    · rfl
    · exact (ha (Finset.mem_image.mpr ⟨y,hy,(he.trans (h y hy)).symm⟩)).elim
  · rcases Finset.mem_insert.mp hy0 with rfl | hy
    · exact (ha (Finset.mem_image.mpr ⟨x,hx,(h x hx).symm.trans he⟩)).elim
    · exact hf hx hy ((h x hx).symm.trans (he.trans (h y hy)))

end Code

end
end BinaryNormal

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

namespace Code
open Polynomial
open scoped symmDiff

abbrev Poly := Polynomial Bit

variable {p s P : ℕ}

def Agree (n : ℕ) (u v : Poly) : Prop := ∀ i < n, u.coeff i = v.coeff i

lemma Agree.dvd {n : ℕ} {u v : Poly} :
    Agree n u v ↔ (X : Poly)^n ∣ u-v := by
  simp [Agree, Polynomial.X_pow_dvd_iff, sub_eq_zero]

lemma Agree.refl (n : ℕ) (u : Poly) : Agree n u u := fun _ _ => rfl

lemma Agree.symm {n : ℕ} {u v : Poly} (h : Agree n u v) : Agree n v u :=
  fun i hi => (h i hi).symm

lemma Agree.trans {n : ℕ} {u v w : Poly} (h : Agree n u v) (h' : Agree n v w) :
    Agree n u w := fun i hi => (h i hi).trans (h' i hi)

lemma Agree.add {n : ℕ} {u v w z : Poly} (h : Agree n u v) (h' : Agree n w z) :
    Agree n (u+w) (v+z) := by
  intro i hi
  rw [coeff_add, coeff_add,h i hi,h' i hi]

lemma Agree.sum {n : ℕ} {ι : Type} {u v : ι → Poly} (S : Finset ι)
    (h : ∀ j ∈ S, Agree n (u j) (v j)) : Agree n (∑ j ∈ S, u j) (∑ j ∈ S, v j) := by
  intro i hi
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_congr rfl (fun j hj => h j hj i hi)

lemma Agree.mul_right {n : ℕ} {u v : Poly} (h : Agree n u v) (w : Poly) :
    Agree n (u*w) (v*w) := by
  rw [Agree.dvd, ← sub_mul]
  exact dvd_mul_of_dvd_left (Agree.dvd.mp h) _

lemma Agree.mul_left {n : ℕ} {u v : Poly} (h : Agree n u v) (w : Poly) :
    Agree n (w*u) (w*v) := by
  rw [mul_comm w u,mul_comm w v]
  exact h.mul_right _

lemma Agree.pow {n : ℕ} {u v : Poly} (h : Agree n u v) (e : ℕ) :
    Agree n (u^e) (v^e) := by
  induction e with
  | zero => simp [Agree]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (ih.mul_right _).trans (h.mul_left _)

def Y : Poly := 1 + X

lemma Y_pow (e : ℕ) (he : ∃ k, e = 2^k) : Y^e = 1 + X^e := by
  obtain ⟨k,rfl⟩ := he
  rw [Y, add_pow_char_pow _ _ 2 k, one_pow]

lemma Y_agree (n : ℕ) (hn : ∃ k, n = 2^k) : Agree n (Y^n) 1 := by
  rw [Agree.dvd,Y_pow n hn]
  simp

lemma Y_cancel {n : ℕ} (hn : ∃ k, n = 2^k) {u v : Poly}
    (e : ℕ) (he : e ≤ n) (h : Agree n (Y^e * u) (Y^e * v)) : Agree n u v := by
  have h' := h.mul_left (Y^(n-e))
  rw [← mul_assoc,← mul_assoc, ← pow_add, Nat.sub_add_cancel he] at h'
  have h₁ := (Y_agree n hn).mul_right u
  have h₂ := (Y_agree n hn).mul_right v
  rw [one_mul] at h₁ h₂
  exact h₁.symm.trans (h'.trans h₂)

lemma expand (hs : ∃ h, s = 2^h) (q : Mask p) (n : ℕ) :
    X^n * Y^(weight s q) = ∑ r ∈ q.powerset, (X : Poly)^(n + weight s r) := by
  have hq (i : Fin p) : Y^(s^(i.val+1)) = 1+X^(s^(i.val+1)) := by
    apply Y_pow
    obtain ⟨h,rfl⟩ := hs
    exact ⟨h*(i.val+1),(pow_mul _ _ _).symm⟩
  rw [weight, ← prod_pow_eq_pow_sum, Finset.prod_congr rfl (fun i _ => hq i),
      prod_one_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [prod_pow_eq_pow_sum,weight,pow_add]

def effect (a : Anchor p s) (q : Mask p) : Poly :=
  X^(num a) * Y^(weight s q)

def flag (q : Mask p) (i : Fin p) : Bit := if i ∈ q then 1 else 0

lemma flag_flip (q J : Mask p) (i : Fin p) :
    flag q i + flag (q ∆ J) i = flag J i := by
  simp only [flag,mem_symmDiff]
  split_ifs <;> simp [CharTwo.add_self_eq_zero] <;> tauto

lemma effect_coeff (hs : ∃ h, s = 2^h) {a c : Anchor p s}
    (hc : color a % p = color c % p) (hh : height c ≤ height a)
    (q : Mask p) (i : Fin p) :
    (effect a q).coeff (num c + weight s {i}) =
      ((X : Poly)^(num a)).coeff (num c + weight s {i}) +
      if a = c then flag q i else 0 := by
  let n := num c + weight s {i}
  let F (r : Mask p) := ((X : Poly)^(num a + weight s r)).coeff n
  let A := q.powerset.erase ∅
  have hu (r : Mask p) (hr : r ∈ A) (hF : F r ≠ 0) : a=c ∧ r = {i} := by
    have hr' : r.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hr).1
    refine neighbor hc hh hr' ?_
    by_contra h
    exact hF (by simp [F,n,coeff_X_pow,Ne.symm h])
  have hr : ∑ r ∈ A, F r = if a = c then flag q i else 0 := by
    by_cases he : a = c
    · subst c
      rw [if_pos rfl]
      by_cases hi : i ∈ q
      · have hmem : ({i} : Mask p) ∈ A := by simp [A,hi]
        rw [sum_eq_single_of_mem _ hmem]
        · simp [F,n,flag,hi]
        · intro r hr hne
          by_contra hm
          exact hne (hu r hr hm).2
      · rw [show flag q i = 0 by simp [flag,hi]]
        apply sum_eq_zero
        intro r hr
        by_contra hm
        have he' := (hu r hr hm).2
        subst r
        simp [A,hi] at hr
    · rw [if_neg he]
      apply sum_eq_zero
      intro r hr
      by_contra hm
      exact he (hu r hr hm).1
  rw [effect,expand hs,finsetSum_coeff]
  change ∑ r ∈ q.powerset, F r = _
  rw [← add_sum_erase _ _ (show (∅ : Mask p) ∈ q.powerset by simp)]
  rw [show F ∅ = ((X : Poly)^(num a)).coeff n by simp [F,weight]]
  exact congrArg (_ + ·) hr

lemma pair_coeff (hs : ∃ h, s = 2^h) {a c : Anchor p s}
    (hc : color a % p = color c % p) (hh : height c ≤ height a)
    (q J : Mask p) (i : Fin p) :
    (effect a q + effect a (q ∆ J)).coeff (num c + weight s {i}) =
      if a = c then flag J i else 0 := by
  rw [coeff_add,effect_coeff hs hc hh,effect_coeff hs hc hh,add_add_add_comm,
    CharTwo.add_self_eq_zero,zero_add]
  split <;> simp [flag_flip]

/-- Starting from the lowest digit sums, two masks of each anchor set all
its upward neighbours independently of the previously set coordinates. -/
def pattern (A : Finset (Anchor p s)) (f g : Anchor p s → Slot p P) : Poly :=
  ∑ a ∈ A, (effect a (f a).2 + effect a (g a).2)

lemma free_slot {α : Type} {A : Finset α} (f g : α → Slot p P)
    (J : Mask p) (hc : 2*A.card < P*2^p) :
    ∃ r : Slot p P, r ∉ A.image f ∧ swapMask J r ∉ A.image g := by
  let B := A.image f ∪ (A.image g).image (swapMask J)
  have hB : B.card < (univ : Finset (Slot p P)).card := by
    have hu : (univ : Finset (Slot p P)).card = P*2^p := by simp [Slot]
    rw [hu]
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le
      (Finset.card_image_le.trans Finset.card_image_le)) ?_
    omega
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨r,(Finset.notMem_union.mp hr).1,?_⟩
  intro hm
  exact (Finset.notMem_union.mp hr).2 (Finset.mem_image.mpr ⟨_,hm,swap_cancel _ _⟩)

lemma bit_choice (a b : Bit) : (if a ≠ b then (1 : Bit) else 0)+a = b := by
  revert a b
  decide

lemma code_block (A : Finset (Anchor p s)) (hP : 0 < P) (hs : ∃ h, s = 2^h)
    (hc : 2*A.card ≤ P*2^p)
    (ha : ∀ a ∈ A, ∀ c ∈ A, color a % p = color c % p)
    (goal : Anchor p s → Mask p) :
    ∃ f g : Anchor p s → Slot p P, Set.InjOn f A ∧ Set.InjOn g A ∧
      ∀ c ∈ A, ∀ i : Fin p,
        (pattern A f g).coeff (num c + weight s {i}) = flag (goal c) i := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
  by_cases h : A.Nonempty
  · obtain ⟨a,haa,ham⟩ := A.exists_max_image height h
    let B := A.erase a
    have hB : B ⊆ A := erase_subset _ _
    have he : B.card < A.card := Finset.card_erase_lt_of_mem haa
    obtain ⟨f,g,hf,hg,hfg⟩ := ih B (Finset.erase_ssubset haa) (by omega)
      (fun x hx y hy => ha x (hB hx) y (hB hy))
    let J := univ.filter (fun i : Fin p =>
      (pattern B f g).coeff (num a + weight s {i}) ≠ flag (goal a) i)
    obtain ⟨r,hr,hr'⟩ := free_slot f g J (by omega : 2*B.card < P*2^p)
    let f' := Function.update f a r
    let g' := Function.update g a (swapMask J r)
    have ef : ∀ x ∈ B, f' x = f x :=
      fun x hx => Function.update_of_ne (mem_erase.mp hx).1 _ _
    have eg : ∀ x ∈ B, g' x = g x :=
      fun x hx => Function.update_of_ne (mem_erase.mp hx).1 _ _
    have hA : insert a B = A := insert_erase haa
    refine ⟨f',g',?_,?_,?_⟩
    · have H := add_fresh (a:=a) hf ef (by simpa [f'] using hr)
      rwa [hA] at H
    · have H := add_fresh (a:=a) hg eg (by simpa [g'] using hr')
      rwa [hA] at H
    · have hpat : pattern A f' g' =
          effect a r.2 + effect a (r.2 ∆ J) + pattern B f g := by
        rw [pattern, ← hA, sum_insert (by simp [B])]
        have ev : f' a = r := by simp [f']
        have ew : g' a = swapMask J r := by simp [g']
        rw [ev,ew]
        apply congrArg (effect a r.2 + effect a (r.2 ∆ J) + ·)
        unfold pattern
        exact Finset.sum_congr rfl (fun b hb => by rw [ef b hb,eg b hb])
      intro c hc' i
      rw [hpat, coeff_add, pair_coeff hs (ha a haa c hc') (ham c hc')]
      split
      · next eq =>
        subst c
        have hi : i ∈ J ↔ (pattern B f g).coeff (num a + weight s {i}) ≠ flag (goal a) i :=
          ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
        rw [flag, if_congr hi rfl rfl]
        exact bit_choice _ _
      · next hne =>
        exact (zero_add _).trans (hfg c (mem_erase.mpr ⟨Ne.symm hne,hc'⟩) i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨fun _ => (⟨0,hP⟩,∅), fun _ => (⟨0,hP⟩,∅),by simp,by simp,by simp⟩

end Code

end
end BinaryNormal

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

namespace Code
open Polynomial
open scoped symmDiff

variable {p s P n : ℕ}

abbrev Block (p s n : ℕ) := Fin n × Rest p s
abbrev Goal (A : Finset (Anchor p s)) := A → Mask p
abbrev batch (p s P n : ℕ) := 2*s^(p+1)*P*n

def pos (u : Block p s n) : ℕ := (Fintype.equivFin (Block p s n) u).val

lemma pos_lt (u : Block p s n) : pos u < n * (s/2)^(p+1) := by
  have h := (Fintype.equivFin (Block p s n) u).isLt
  exact lt_of_lt_of_eq h (by rw [Fintype.card_prod,Fintype.card_fin,card_rest])

lemma pos_inj : Function.Injective (pos (p:=p) (s:=s) (n:=n)) := by
  intro x y h
  exact (Fintype.equivFin _).injective (Fin.ext h)

def offset (m : ℕ) (u : Block p s n) := m+3+s^(p+1)*pos u

def row (u : Block p s n) (b : Fin 2) (r : Slot p P) : ℕ :=
  twist u.2 + weight s r.2 +
    s^(p+1) * (b.val + 2*(r.1.val + P*u.1.val))

lemma row_lt (u : Block p s n) (b : Fin 2) (r : Slot p P) :
    row u b r < batch p s P n := by
  have h := Nat.mul_le_mul_left P u.1.isLt
  rw [Nat.mul_succ] at h
  have hd : b.val + 2*(r.1.val + P*u.1.val) < 2*(P*n) := by omega
  have h' := Nat.mul_le_mul_left (s^(p+1)) hd
  rw [Nat.mul_succ] at h'
  have := rest_lt u.2 r.2
  rw [row,show batch p s P n = s^(p+1)*(2*(P*n)) by unfold batch; ring]
  omega

lemma row_odd (hs : s%2=0) (u : Block p s n) (b : Fin 2) (r : Slot p P) :
    row u b r % 2 = 1 := by
  rw [row,Nat.add_mod,rest_odd _ _ hs, Nat.mul_mod (s^(p+1)),pow_succ,
    Nat.mul_mod _ s, hs]
  simp

lemma row_inj {u v : Block p s n} {b c : Fin 2} {r r' : Slot p P}
    (h : row u b r = row v c r') : u=v ∧ b=c ∧ r=r' := by
  obtain ⟨h₁,h₂⟩ := parse (rest_lt u.2 r.2) (rest_lt v.2 r'.2) h
  obtain ⟨h₃,h₄⟩ := parse b.isLt c.isLt h₂
  obtain ⟨h₅,h₆⟩ := parse r.1.isLt r'.1.isLt h₄
  exact ⟨Prod.ext (Fin.ext h₆) (rest_inj h₁).1,Fin.ext h₃,
    Prod.ext (Fin.ext h₅) (rest_inj h₁).2⟩

lemma row_shift_lt {D : ℕ}
    (hd : batch p s P n+3 + s^(p+1)*(n*(s/2)^(p+1)) ≤ D-batch p s P n)
    (u : Block p s n) (b : Fin 2) (r : Slot p P) (a : Anchor p s) :
    offset (batch p s P n) u + num a < D-row u b r := by
  have h := Nat.mul_le_mul_left (s^(p+1)) (pos_lt u)
  rw [Nat.mul_succ] at h
  have := anchor_lt a ∅
  have := row_lt u b r
  unfold offset
  omega

structure Plan (A : Finset (Anchor p s)) (P : ℕ) (goal : Goal A) where
  useSlot : Fin 2 → Anchor p s → Slot p P
  inj : ∀ b, Set.InjOn (useSlot b) A
  writes : ∀ c : A, ∀ i : Fin p,
    (pattern A (useSlot 0) (useSlot 1)).coeff (num c.val + weight s {i}) =
      flag (goal c) i

lemma plan_exists (A : Finset (Anchor p s)) (hP : 0 < P) (hs : ∃ h, s = 2^h)
    (hc : 2*A.card ≤ P*2^p)
    (ha : ∀ a ∈ A, ∀ c ∈ A, color a % p = color c % p)
    (goal : Goal A) : Nonempty (Plan A P goal) := by
  classical
  let g' (a : Anchor p s) : Mask p := if h : a ∈ A then goal ⟨a,h⟩ else ∅
  obtain ⟨f,g,hf,hg,hwrite⟩ := code_block A hP hs hc ha g'
  let h (b : Fin 2) := if b=0 then f else g
  refine ⟨h,fun b => ?_,fun c i => ?_⟩
  · unfold h
    split <;> assumption
  · simpa [h,g',c.property] using hwrite c.val c.property i

variable {A : Finset (Anchor p s)}

def raw (u : Block p s n) {goal : Goal A} (h : Plan A P goal) : Poly :=
  ∑ a ∈ A,
    (X^(num a) * Y^(row u 0 (h.useSlot 0 a)) +
     X^(num a) * Y^(row u 1 (h.useSlot 1 a)))

lemma pw {e : ℕ} (hs : ∃ h, s = 2^h) : ∃ h, s^e = 2^h := by
  obtain ⟨h,rfl⟩ := hs
  exact ⟨h*e,(pow_mul 2 h e).symm⟩

lemma single_row (hs : ∃ h, s=2^h) (u : Block p s n) (b : Fin 2)
    (a : Anchor p s) (r : Slot p P) :
    Agree (s^(p+1)) (X^(num a) * Y^(row u b r))
      (Y^(twist u.2)*effect a r.2) := by
  have h := (Y_agree _ (pw (e:=p+1) hs)).pow (b.val + 2*(r.1.val + P*u.1.val))
  rw [one_pow] at h
  have h' := (h.mul_left (Y^(twist u.2+weight s r.2))).mul_left (X^(num a))
  rw [mul_one, ← pow_mul, ← pow_add] at h'
  rw [show Y^(twist u.2)*effect a r.2 =
      X^(num a)*Y^(twist u.2+weight s r.2) by rw [effect,pow_add]; ring]
  exact h'

lemma raw_mod (hs : ∃ h, s=2^h) (u : Block p s n) {goal : Goal A}
    (h : Plan A P goal) :
    Agree (s^(p+1)) (raw u h)
      (Y^(twist u.2)*pattern A (h.useSlot 0) (h.useSlot 1)) := by
  rw [raw,pattern,Finset.mul_sum]
  apply Agree.sum
  intro a _
  rw [mul_add]
  exact (single_row hs u 0 a _).add (single_row hs u 1 a _)

lemma raw_inj (hs : ∃ h, s=2^h) (u : Block p s n) {g g' : Goal A}
    (h : Plan A P g) (h' : Plan A P g')
    (he : Agree (s^(p+1)) (raw u h) (raw u h')) : g=g' := by
  have ha := (raw_mod hs u h).symm.trans (he.trans (raw_mod hs u h'))
  have hr : twist u.2 ≤ s^(p+1) := by have := rest_lt u.2 ∅; omega
  have hc := Y_cancel (pw hs) _ hr ha
  funext a
  ext i
  have h₁ := hc _ (anchor_lt a.val {i})
  rw [h.writes a i,h'.writes a i] at h₁
  by_cases hg : i ∈ g a <;> by_cases hg' : i ∈ g' a <;>
    simp [flag,hg,hg'] at h₁ ⊢

abbrev Supply (A : Finset (Anchor p s)) (P : ℕ) := ∀ J : Goal A, Plan A P J

def assembled (h : Supply A P) (J : Block p s n → Goal A) : Poly :=
  ∑ u : Block p s n, X^(offset (batch p s P n) u) * raw u (h (J u))

lemma offset_lt {u v : Block p s n} {i m : ℕ}
    (hi : i < s^(p+1)) (h : pos u < pos v) : i + offset m u < offset m v := by
  have hh := Nat.mul_le_mul_left (s^(p+1)) h
  rw [Nat.mul_succ] at hh
  unfold offset
  omega

lemma single_block {ι : Type} [Fintype ι] (u : ι) (f g : ι → Bit)
    (h : ∑ v, f v = ∑ v, g v)
    (h' : ∀ v, v ≠ u → f v = g v) : f u = g u := by
  classical
  have hh : ∑ v ∈ univ.erase u, f v = ∑ v ∈ univ.erase u, g v :=
    Finset.sum_congr rfl (fun v hv => h' v (mem_erase.mp hv).1)
  rw [← add_sum_erase _ f (mem_univ u),← add_sum_erase _ g (mem_univ u),hh] at h
  exact add_right_cancel h

lemma assembled_inj (hs : ∃ h, s=2^h) (h : Supply A P)
    {J J' : Block p s n → Goal A}
    (he : ∀ j, batch p s P n+3 ≤ j →
      (assembled h J).coeff j = (assembled h J').coeff j) : J=J' := by
  let m := batch p s P n
  suffices ∀ k : ℕ, ∀ u : Block p s n, pos u=k → J u = J' u from
    funext (fun u => this (pos u) u rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro u rfl
    apply raw_inj hs u (h (J u)) (h (J' u))
    intro i hi
    let j := i + offset m u
    have eq := he j (by change m+3 ≤ _; unfold j offset; omega)
    rw [assembled,assembled,finsetSum_coeff,finsetSum_coeff] at eq
    have hv := single_block u _ _ eq
    rw [← coeff_X_pow_mul _ (offset m u) i,← coeff_X_pow_mul (raw u (h (J' u))) (offset m u) i]
    apply hv
    intro v hneq
    rcases lt_or_gt_of_ne (show pos v ≠ pos u from fun e => hneq (pos_inj e)) with hv|hv
    · rw [ih (pos v) hv v rfl]
    · have hlt : j < offset m v := offset_lt hi hv
      rw [coeff_X_pow_mul',coeff_X_pow_mul',if_neg (not_le.mpr hlt),
        if_neg (not_le.mpr hlt)]

end Code

end
end BinaryNormal

namespace BinaryNormal.Code

open Filter

lemma size_bern (s : ℕ) (hs : 1 ≤ s) (p : ℕ) :
    s*s^p ≤ s*(s-1)^p + p*s^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      s*s^(p+1) = (s*s^p)*s := by rw [pow_succ,mul_assoc]
      _ ≤ (s*(s-1)^p + p*s^p)*s := Nat.mul_le_mul_right _ ih
      _ = s*(s-1)^(p+1) + s*(s-1)^p + p*s^(p+1) := by
        rw [pow_succ,pow_succ,
          show s*((s-1)^p*(s-1)) + s*(s-1)^p = s*(s-1)^p*s by
            rw [← mul_assoc,← Nat.mul_succ,show (s-1).succ = s by omega]]
        ring
      _ ≤ _ := by
        have h := Nat.mul_le_mul_left s (Nat.pow_le_pow_left (Nat.sub_le s 1) p)
        rw [← pow_succ'] at h
        rw [Nat.succ_mul]
        omega

lemma size_slack {p₀ p B T P R : ℕ} (hp₀ : 2 ≤ p₀) (hp : 128*p₀ ≤ p)
    (hb : 0 < B) (hr : 0 < R)
    (hc : p*P ≤ 5*R) (ht : p*B ≤ p*T+B) :
    (p₀-1)*((4*P+R)*B) < p₀*T*R := by
  have hh : (p-1)*B ≤ p*T := by
    rw [Nat.sub_mul,one_mul]
    omega
  have h₁ : (p₀-1)*(p+20) < p₀*(p-1) := by
    have hh0 : 0 < p₀*(p-1) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_sub,mul_one] at hh0
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one, mul_add]
    omega
  have h₂ : p*(4*P+R) ≤ (p+20)*R := by
    rw [mul_add, add_mul, show p*(4*P)=4*(p*P) by ring]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  calc
    p*((p₀-1)*((4*P+R)*B)) = (p₀-1)*(p*(4*P+R))*B := by ring
    _ ≤ (p₀-1)*((p+20)*R)*B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
    _ = (p₀-1)*(p+20)*(R*B) := by ring
    _ < p₀*(p-1)*(R*B) := Nat.mul_lt_mul_of_pos_right h₁ (by positivity)
    _ = p₀*((p-1)*B)*R := by ring
    _ ≤ p₀*(p*T)*R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = p*(p₀*T*R) := by ring

lemma size_scale {p₀ B T P R : ℕ} (hb : 0 < B) (hr : 0 < R)
    (ht : (p₀-1)*((4*P+R)*B) < p₀*T*R) :
    ∀ᶠ D : ℕ in atTop, ∃ n : ℕ, 0 < n ∧
      (2*B*P*n+3+B*(n*R) ≤ D-2*B*P*n) ∧
      (p₀-1)*D ≤ p₀*(T*(n*R)) := by
  let K := (4*P+R)*B
  have hk : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (((p₀-1)*(K+3)+1)*K+3)] with D hD
  let n := (D-3)/K
  have hn : (p₀-1)*(K+3)+1 ≤ n := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hlo : n*K ≤ D-3 := Nat.div_mul_le_self _ _
  have hhi : D ≤ n*K+(K+3) := by
    have h := Nat.div_add_mod (D-3) K
    rw [mul_comm] at h
    have := Nat.mod_lt (D-3) hk
    unfold n
    omega
  refine ⟨n,by omega,?_,?_⟩
  · have heq : n*K = 2*B*P*n + B*(n*R) + 2*B*P*n := by unfold K; ring
    omega
  · calc
      (p₀-1)*D ≤ (p₀-1)*(n*K+(K+3)) := Nat.mul_le_mul_left _ hhi
      _ = (p₀-1)*K*n + (p₀-1)*(K+3) := by ring
      _ ≤ (p₀-1)*K*n + n := Nat.add_le_add_left (by omega) _
      _ = ((p₀-1)*K+1)*n := by ring
      _ ≤ p₀*T*R*n := Nat.mul_le_mul_right _ ht
      _ = p₀*(T*(n*R)) := by ring

lemma sizes (p₀ : ℕ) (hp₀ : 2 ≤ p₀) : ∀ᶠ D : ℕ in atTop, ∃ p s P n : ℕ,
    0 < p ∧ 0 < P ∧ 0 < n ∧ p ∣ s ∧ 2 ≤ s ∧ s % 2 = 0 ∧
    (∃ h : ℕ, s = 2^h) ∧
    (let B := s^(p+1); let R := (s/2)^(p+1); let m := 2*B*P*n
     2*(s*(s-1)^p) ≤ p*(P*2^p) ∧ m+3 + B*(n*R) ≤ D-m ∧
       (p₀-1)*D ≤ p₀*((s*(s-1)^p)*(n*R))) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, 128*p₀ ≤ 2^j := ⟨128*p₀,Nat.lt_two_pow_self.le⟩
  let p := 2^j
  have hp : 128*p₀ ≤ p := hj
  have hp2 : 2 ≤ p := by omega
  let s := p*p
  have hps : p ∣ s := dvd_mul_right _ _
  have hs0 : 2*p ≤ s := Nat.mul_le_mul_right _ hp2
  have hs : 2 ≤ s := by omega
  have hj' : j ≠ 0 := by
    rintro rfl
    norm_num [p] at hp2
  have heven : 2 ∣ s := dvd_trans (dvd_pow_self 2 hj') hps
  let R := (s/2)^(p+1)
  let B := s^(p+1)
  let P := 4*R/p+1
  let T := s*(s-1)^p
  have hp' : 0 < p := by omega
  have hs' : 0 < s := by omega
  have hb : 0 < B := Nat.pow_pos hs'
  have hpr : p ≤ R := (show p ≤ s/2 by omega).trans (Nat.le_self_pow (by omega) _)
  have hr : 0 < R := hp'.trans_le hpr
  have hc : 4*R ≤ p*P ∧ p*P ≤ 5*R := by
    have h₁ := Nat.div_add_mod (4*R) p
    have h₂ := Nat.mod_lt (4*R) hp'
    rw [show p*P = p*(4*R/p)+p from Nat.mul_succ _ _]
    omega
  have ht : p*B ≤ p*T+B := by
    have h := Nat.mul_le_mul_left p (size_bern s (by omega) p)
    rw [mul_add, ← mul_assoc p p] at h
    simpa only [B,pow_succ',T] using h
  have hscl := size_scale hb hr (size_slack hp₀ hp hb hr hc.2 ht)
  have hcap : 2*T ≤ p*(P*2^p) := by
    have htb : T ≤ B := by
      rw [show B=s*s^p from pow_succ' _ _]
      exact Nat.mul_le_mul_left s (Nat.pow_le_pow_left (Nat.sub_le s _) p)
    have hbr : B = R*(2^p*2) := by
      rw [← pow_succ, show R=(s/2)^(p+1) from rfl, ← mul_pow, Nat.div_mul_cancel heven]
    calc
      2*T ≤ 2*B := Nat.mul_le_mul_left _ htb
      _ = 4*R*2^p := by rw [hbr]; ring
      _ ≤ p*P*2^p := Nat.mul_le_mul_right _ hc.1
      _ = p*(P*2^p) := mul_assoc _ _ _
  filter_upwards [hscl] with D hD
  obtain ⟨n,hn,h₁,h₂⟩ := hD
  exact ⟨p,s,P,n,hp',Nat.succ_pos _,hn,hps,hs,Nat.mod_eq_zero_of_dvd heven,
    ⟨j+j,(pow_add 2 j j).symm⟩,hcap,h₁,h₂⟩

end BinaryNormal.Code

namespace BinaryNormal

open Filter Finset
open scoped Topology

noncomputable section

namespace Code
open Polynomial
open scoped symmDiff

variable {p s P n : ℕ}

variable {A : Finset (Anchor p s)}

abbrev Task (A : Finset (Anchor p s)) (n : ℕ) := Block p s n × (↥A × Fin 2)

def used (h : Supply A P) (J : Block p s n → Goal A) (w : Task A n) : ℕ :=
  row w.1 w.2.2 ((h (J w.1)).useSlot w.2.2 w.2.1.val)

def place (m : ℕ) (w : Task A n) : ℕ := offset m w.1 + num w.2.1.val

lemma used_inj (h : Supply A P) (J : Block p s n → Goal A) :
    Function.Injective (used h J) := by
  rintro ⟨u,a,b⟩ ⟨v,c,d⟩ e
  simp only [used] at e
  obtain ⟨rfl,rfl,he⟩ := row_inj e
  have ha : a=c := Subtype.ext ((h (J u)).inj b a.property c.property he)
  rw [ha]

def steps (h : Supply A P) (J : Block p s n → Goal A) : ℕ → ℕ :=
  Function.extend (used h J) (place (batch p s P n)) (fun _ => 0)

lemma used_steps (h : Supply A P) (J : Block p s n → Goal A) (w : Task A n) :
    steps h J (used h J w) = place (batch p s P n) w :=
  (used_inj h J).extend_apply _ _ _

lemma steps_bound {D : ℕ}
    (hd : batch p s P n+3 + s^(p+1)*(n*(s/2)^(p+1)) ≤ D-batch p s P n)
    (h : Supply A P) (J : Block p s n → Goal A) (i : ℕ) (hi : i < batch p s P n) :
    steps h J i < D-i := by
  by_cases he : ∃ w, used h J w=i
  · obtain ⟨w,rfl⟩ := he
    rw [used_steps]
    exact row_shift_lt hd _ _ _ _
  · rw [steps,Function.extend_apply' _ _ _ he]
    omega

lemma steps_even (hs : s%2=0) (h : Supply A P) (J : Block p s n → Goal A)
    (i : ℕ) (_hi : i < batch p s P n) (he : i%2=0) :
    steps h J i = 0 := by
  rw [steps,Function.extend_apply']
  rintro ⟨w,rfl⟩
  rw [used,row_odd hs] at he
  contradiction

lemma assembled_sum (h : Supply A P) (J : Block p s n → Goal A) :
    assembled h J = ∑ w : Task A n,
      (Y^(used h J w) * X^(place (batch p s P n) w)) := by
  rw [assembled]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [raw, Finset.mul_sum, ← Finset.sum_coe_sort]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_two]
  simp only [used,place,pow_add]
  ring

lemma steps_coeff (h : Supply A P) (J : Block p s n → Goal A) (d : ℕ)
    (hd : batch p s P n+3 ≤ d) :
    (∑ i ∈ Finset.range (batch p s P n), Y^i * X^(steps h J i)).coeff d =
      (assembled h J).coeff d := by
  classical
  let U := univ.image (used h J)
  have hs : U ⊆ Finset.range (batch p s P n) := by
    intro i hi
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hi
    exact mem_range.mpr (row_lt _ _ _)
  rw [assembled_sum,finsetSum_coeff,finsetSum_coeff]
  rw [← Finset.sum_subset hs,Finset.sum_image (used_inj h J).injOn]
  · apply Finset.sum_congr rfl
    intro w _
    rw [used_steps]
  · intro i hi hu
    have hne : ¬∃ w, used h J w = i := by
      rintro ⟨w,rfl⟩
      exact hu (Finset.mem_image_of_mem _ (mem_univ _))
    rw [steps, Function.extend_apply' _ _ _ hne]
    have := mem_range.mp hi
    exact dummy_zero (by omega)

lemma count_goal (A : Finset (Anchor p s)) (n : ℕ) :
    Fintype.card (Block p s n → Goal A) = 2^(p*A.card*(n*(s/2)^(p+1))) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,card_mask,
      Fintype.card_prod,Fintype.card_fin,card_rest,← pow_mul, ← pow_mul, mul_assoc p]

lemma project_code {D : ℕ}
    (hd : batch p s P n+3 + s^(p+1)*(n*(s/2)^(p+1)) ≤ D-batch p s P n)
    (hs : s%2=0) (h : Supply A P) (J : Block p s n → Goal A)
    {W : ℕ → Poly → Prop} (ha : Projective D W)
    (c : Poly) (hc : W D c) (hc0 : c.coeff 0=1) :
    ∃ c' : Poly, W (D-batch p s P n) c' ∧ ∀ j : ℕ, batch p s P n+3 ≤ j →
      ((X^(batch p s P n)*c').comp Y).coeff j =
        (c.comp Y).coeff j + (assembled h J).coeff j := by
  have hm : batch p s P n % 2 = 0 := by
    rw [batch,mul_assoc 2,mul_assoc 2]
    omega
  obtain ⟨c',hc',he⟩ := realise ha hm (by omega) c hc hc0 (steps h J)
    (steps_bound hd h J) (steps_even hs h J)
  refine ⟨c',hc',fun j hj => ?_⟩
  rw [← steps_coeff h J j hj]
  exact he _ hj

lemma pack {D : ℕ}
    (hd : batch p s P n+3 + s^(p+1)*(n*(s/2)^(p+1)) ≤ D-batch p s P n)
    (hs : s%2=0) (hs' : ∃ i, s=2^i) (h : Supply A P) :
    Inflate D (D-batch p s P n) (p*A.card*(n*(s/2)^(p+1))) := by
  classical
  intro W hw
  obtain ⟨c,hc,hc0⟩ := hw.1
  choose f hf he using fun J : Block p s n → Goal A => project_code hd hs h J hw c hc hc0
  have hi : Function.Injective f := by
    intro J J' hJJ'
    apply assembled_inj hs' h
    intro j hj
    have e := he J j hj
    rw [hJJ',he J' j hj] at e
    exact (add_left_cancel e).symm
  refine ⟨univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,count_goal]
  · intro z hz
    obtain ⟨J,_,rfl⟩ := mem_image.mp hz
    exact hf J

lemma inflation (p₀ : ℕ) (hp₀ : 2 ≤ p₀) :
    ∀ᶠ D : ℕ in atTop, ∃ E T : ℕ, E ≤ D ∧ (p₀-1)*D ≤ p₀*T ∧ Inflate D E T := by
  filter_upwards [sizes p₀ hp₀] with D hD
  obtain ⟨p,s,P,n,hp,hP,_,hdiv,_,hs,hs',h₁,h₂,h₃⟩ := hD
  obtain ⟨A,hA,hcolor⟩ := anchors hp hdiv
  have hmul : 2*A.card ≤ P*2^p := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm, hA]
    exact h₁
  let h : Supply A P := fun J => Classical.choice (plan_exists A hP hs' hmul hcolor J)
  refine ⟨D-batch p s P n,p*A.card*(n*(s/2)^(p+1)),Nat.sub_le _ _,?_,pack h₂ hs hs' h⟩
  rw [hA]
  exact h₃

end Code

end
end BinaryNormal

namespace BinaryNormal

noncomputable section

open Filter Finset
open scoped Topology

namespace Sample

def words (n : ℕ) : Finset Word := univ.image (List.ofFn : (Fin n → Bit) → Word)

@[simp] lemma mem_words {v : Word} {n : ℕ} : v ∈ words n ↔ v.length = n := by
  simp only [words,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨f,rfl⟩
    simp
  · rintro rfl
    exact ⟨v.get,List.ofFn_get v⟩

@[simp] lemma card_words (n : ℕ) : (words n).card = 2^n := by
  rw [words,card_image_of_injective _ List.ofFn_injective]
  simp [Bit, ZMod.card]

lemma split_sum {m n : ℕ} (f : Word → ℝ) :
    ∑ w ∈ words (m+n), f w =
      ∑ u ∈ words m, ∑ v ∈ words n, f (u ++ v) := by
  rw [← sum_product' (f := fun x y => f (x ++ y))]
  symm
  refine sum_bij' (fun x _ => x.1 ++ x.2) (fun y _ => (y.take m, y.drop m)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp at h ⊢
    simp [h]
  · intro y hy
    simp at hy
    simp [hy]
  · rintro ⟨x,y⟩ h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  · intro y _
    exact List.take_append_drop _ _
  · intros
    rfl

def hit (u w : Word) : ℝ := if w = u then 1 else 0

def center (u : Word) : ℝ := 1 / 2 ^ u.length

lemma hit_bounds (u w : Word) : 0 ≤ hit u w ∧ hit u w ≤ 1 := by
  unfold hit
  split <;> norm_num

lemma center_bounds (u : Word) : 0 ≤ center u ∧ center u ≤ 1 := by
  exact ⟨by unfold center; positivity,
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))⟩

lemma hit_center (u w : Word) : |hit u w - center u| ≤ 1 := by
  obtain ⟨a,b⟩ := hit_bounds u w
  obtain ⟨c,d⟩ := center_bounds u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma expBound {x : ℝ} (hx : |x| ≤ 1/2) :
    Real.exp (x - 2*x^2) ≤ 1+x := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have ha := Real.add_one_le_exp (-x)
  have hb := Real.add_one_le_exp (2*x^2)
  have h1x : 0 ≤ 1+x := by linarith
  have hsq : x^2 ≤ 1/4 := by nlinarith
  rw [← neg_sub, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    sub_eq_add_neg,Real.exp_add]
  calc
    1 ≤ ((2*x^2+1)*(-x+1))*(1+x) := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x^2 by linarith)]
    _ ≤ _ := by
      rw [mul_comm (1+x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hb ha (by linarith) (Real.exp_pos _).le) h1x

def score (u v : Word) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (hit u ((v.drop (i*u.length)).take u.length) - center u)

def bad (u : Word) (m : ℕ) (δ : ℝ) : Finset Word := by
  classical
  exact (words (m*u.length)).filter fun v => δ*m < |score u v m|

lemma score_cons (u x v : Word) {m : ℕ} (hx : x.length=u.length) :
    score u (x ++ v) (m+1) = score u v m + (hit u x - center u) := by
  unfold score
  rw [sum_range_succ']
  simp [← hx,Nat.succ_mul,add_comm _ x.length,← List.drop_drop]

lemma mgf1 (u : Word) {t : ℝ} (ht : |t| ≤ 1/2) :
    ∑ w ∈ words u.length, Real.exp (t*(hit u w - center u) - 2*t^2) ≤ 2^u.length := by
  calc
    _ ≤ ∑ w ∈ words u.length, (1+t*(hit u w - center u)) := by
      apply sum_le_sum
      intro w _
      have hm := hit_center u w
      have hprod := mul_le_mul ht hm (abs_nonneg _) (by norm_num)
      rw [← abs_mul, mul_one] at hprod
      apply le_trans _ (expBound hprod)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_le_sq.mpr (show |t*(hit u w-center u)| ≤ |t| by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hm)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      simp only [sum_const, nsmul_eq_mul, card_words, Nat.cast_pow,Nat.cast_ofNat, mul_one,
        hit, sum_ite_eq', mem_words, if_true, center]
      field_simp
      ring

lemma mgf (u : Word) (m : ℕ) {t : ℝ} (ht : |t| ≤ 1/2) :
    ∑ w ∈ words (m*u.length), Real.exp (t*score u w m - 2*t^2*m)
      ≤ 2^(m*u.length) := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, split_sum, pow_add]
    apply le_trans (b := (∑ x ∈ words u.length,
        Real.exp (t*(hit u x - center u) - 2*t^2)) *
        ∑ w ∈ words (m*u.length), Real.exp (t*score u w m - 2*t^2*m))
    · apply le_of_eq
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      rw [← Real.exp_add, score_cons u x w (mem_words.mp hx), Nat.cast_succ]
      congr 1
      ring
    · exact mul_le_mul (mgf1 u ht) ih
        (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

lemma large_deviation (u : Word) (m : ℕ) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    ((bad u m δ).card : ℝ) * Real.exp ((δ^2/8)*m) ≤ 2*2^(m*u.length) := by
  let t := δ/4
  let f (s : ℝ) (w : Word) := Real.exp (s*score u w m - 2*s^2*m)
  have ht : |t| ≤ 1/2 := by dsimp [t]; rw [abs_of_nonneg (by positivity)]; linarith
  calc
    _ = ∑ _ ∈ bad u m δ, Real.exp ((δ^2/8)*m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ w ∈ bad u m δ, (f t w + f (-t) w) := by
      apply sum_le_sum
      intro w hw
      have e := (mem_filter.mp hw).2
      rcases lt_abs.mp e with hx | hx
      · apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
        apply Real.exp_le_exp.mpr
        dsimp [t]
        nlinarith [mul_lt_mul_of_pos_left hx hd]
      · apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
        apply Real.exp_le_exp.mpr
        dsimp [t]
        nlinarith [mul_lt_mul_of_pos_left hx hd]
    _ ≤ ∑ w ∈ words (m*u.length), (f t w + f (-t) w) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul]
      exact add_le_add (mgf u m ht) (mgf u m (show |-t| ≤ 1/2 by rwa [abs_neg]))

/-! Each node in the trie of all observed words has a unique parent, except
for the empty word. The leaves are terminal suffixes. Hence any subfamily
has at most N+1 more children than it has members. -/

def nodes (b : ℕ → Bit) (N : ℕ) : Finset Word :=
  (((range (N+1) ×ˢ range (N+1)).filter fun p : ℕ × ℕ => p.1+p.2 ≤ N).image
    fun p => seg b p.1 p.2)

lemma mem_nodes {b : ℕ → Bit} {N : ℕ} {w : Word} :
    w ∈ nodes b N ↔ Seen b N w := by
  constructor
  · intro hw
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hw
    exact ⟨i, by simpa using (mem_filter.mp h).2, by simp⟩
  · rintro ⟨i,h,e⟩
    exact mem_image.mpr ⟨(i,w.length), by simp; omega, e⟩

lemma seg_join (b : ℕ → Bit) (i j k : ℕ) :
    seg b i (j+k) = seg b i j ++ seg b (i+j) k := by
  simp [seg, List.ofFn_add, add_assoc]

lemma seen_parent {b : ℕ → Bit} {N : ℕ} {x v : Word} (h : Seen b N (x++v)) :
    Seen b N x := by
  obtain ⟨i,hi,he⟩ := h
  rw [List.length_append] at hi he
  rw [seg_join] at he
  exact ⟨i,by omega,List.append_inj_left he (by simp)⟩

def kids (b : ℕ → Bit) (N : ℕ) (u : Word) : Finset Word := by
  classical
  exact (nodes b N).filter fun w => ∃ d : Bit, w = u ++ [d]

lemma mem_kids {b : ℕ → Bit} {N : ℕ} {w u : Word} :
    w ∈ kids b N u ↔ Seen b N w ∧ ∃ d : Bit, w = u ++ [d] := by
  classical
  simp only [kids,mem_filter,mem_nodes]

lemma children_total (b : ℕ → Bit) (N : ℕ) :
    ∑ w ∈ nodes b N, (kids b N w).card ≤ (nodes b N).card := by
  have h : Set.PairwiseDisjoint (↑(nodes b N) : Set Word) (kids b N) := by
    intro x _ y _ hne
    refine disjoint_left.mpr ?_
    intro w hw hv
    obtain ⟨d,rfl⟩ := (mem_kids.mp hw).2
    obtain ⟨e,he⟩ := (mem_kids.mp hv).2
    exact hne ((List.append_inj' he rfl).1)
  rw [← card_biUnion h]
  apply card_le_card
  intro w hw
  obtain ⟨_,_,hm⟩ := mem_biUnion.mp hw
  exact mem_nodes.mpr (mem_kids.mp hm).1

lemma children_nonempty (b : ℕ → Bit) (N : ℕ) (x : Word) (hx : Seen b N x)
    (hne : x ∉ (range (N+1)).image (wnd b N)) :
    (kids b N x).Nonempty := by
  obtain ⟨i,h,e⟩ := hx
  have hi : i+x.length < N := by
    by_contra! h'
    apply hne
    exact mem_image.mpr ⟨x.length,mem_range.mpr (by omega),
      by rw [wnd,show N-x.length=i by omega]; exact e⟩
  refine ⟨x++[b (i+x.length)],mem_kids.mpr ⟨⟨i,by simp; omega,?_⟩,_,rfl⟩⟩
  rw [List.length_append,List.length_singleton,seg_join,e]
  simp [seg]

lemma children_bound {b : ℕ → Bit} {N : ℕ} {U : Finset Word} (hU : U ⊆ nodes b N) :
    ∑ w ∈ U, (kids b N w).card ≤ U.card + (N+1) := by
  let V := nodes b N \ U
  let W := (range (N+1)).image (wnd b N)
  have hw : W.card ≤ N+1 := card_image_le.trans (le_of_eq (card_range _))
  have hh : (V \ W).card ≤ ∑ w ∈ V, (kids b N w).card := by
    calc
      _ = ∑ _ ∈ V \ W, 1 := by simp
      _ ≤ ∑ w ∈ V \ W, (kids b N w).card := by
        apply sum_le_sum
        intro w hw'
        obtain ⟨a,c⟩ := mem_sdiff.mp hw'
        exact card_pos.mpr (children_nonempty b N w (mem_nodes.mp (mem_sdiff.mp a).1) c)
      _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have ht := children_total b N
  rw [← sum_sdiff hU] at ht
  have hs := card_le_card_sdiff_add_card (s:=V) (t:=W)
  have hu : V.card = (nodes b N).card - U.card := card_sdiff_of_subset hU
  dsimp only [V] at hh hs hu
  omega

def stage (b : ℕ → Bit) (N : ℕ) (U : Finset Word) (i : ℕ) : Finset Word := by
  classical
  exact (nodes b N).filter fun y => ∃ x ∈ U, ∃ v : Word, v.length = i ∧ y = x++v

lemma mem_stage {b : ℕ → Bit} {N : ℕ} {U : Finset Word} {i : ℕ} {y : Word} :
    y ∈ stage b N U i ↔ Seen b N y ∧ ∃ x ∈ U, ∃ v : Word, v.length = i ∧ y = x++v := by
  classical
  simp only [stage, mem_filter, mem_nodes]

lemma stage_upper (b : ℕ → Bit) (N : ℕ) (U : Finset Word) (i : ℕ) :
    (stage b N U i).card ≤ U.card + i*(N+1) := by
  induction i with
  | zero =>
    rw [zero_mul,add_zero]
    apply card_le_card
    intro y hy
    obtain ⟨_,x,hx,v,hle,rfl⟩ := mem_stage.mp hy
    simpa [List.eq_nil_of_length_eq_zero hle] using hx
  | succ i ih =>
    have hs : stage b N U (i+1) ⊆ (stage b N U i).biUnion (kids b N) := by
      intro y hy
      obtain ⟨h,x,hx,v,hv,rfl⟩ := mem_stage.mp hy
      rcases List.eq_nil_or_concat v with rfl | ⟨z,d,rfl⟩
      · simp at hv
      · rw [List.concat_eq_append, ← List.append_assoc] at h ⊢
        refine mem_biUnion.mpr ⟨x++z, mem_stage.mpr ⟨seen_parent h,x,hx,z,?_,rfl⟩,
          mem_kids.mpr ⟨h,d,rfl⟩⟩
        simpa using hv
    have ht : stage b N U i ⊆ nodes b N := fun _ hw =>
      mem_nodes.mpr (mem_stage.mp hw).1
    apply (card_le_card hs).trans (card_biUnion_le.trans ((children_bound ht).trans ?_))
    rw [Nat.succ_mul]
    omega

lemma stage_lower {b : ℕ → Bit} {N : ℕ} {U : Finset Word} {E T : ℕ}
    (h : ∀ x ∈ U, ∃ A : Finset Word, 2 ^ T ≤ A.card ∧
      ∀ v ∈ A, v.length = E ∧ Seen b N (x++v)) :
    U.card * 2^T ≤ (stage b N U E).card := by
  classical
  let V (x : Word) := (stage b N U E).filter fun y => ∃ v : Word, v.length=E ∧ y=x++v
  have hd : Set.PairwiseDisjoint (↑U : Set Word) V := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨v,hv,rfl⟩ := (mem_filter.mp hz).2
    obtain ⟨w,hw,e⟩ := (mem_filter.mp hz').2
    exact hne (List.append_inj' e (hv.trans hw.symm)).1
  have hs : U.biUnion V ⊆ stage b N U E := by
    intro y hy
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hm).1
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hd, show U.card * 2^T = ∑ _ ∈ U, 2^T by simp]
  apply sum_le_sum
  intro x hx
  obtain ⟨A,ha,hv⟩ := h x hx
  refine ha.trans (card_le_card_of_injOn (fun v => x++v) ?_ ?_)
  · intro v hv'
    obtain ⟨hl,hm⟩ := hv v hv'
    exact mem_filter.mpr ⟨mem_stage.mpr ⟨hm,x,hx,v,hl,rfl⟩, v,hl,rfl⟩
  · intro v _ w _ e
    exact List.append_inj_right e rfl

lemma core_bound {b : ℕ → Bit} {N E T : ℕ} {U : Finset Word}
    (h : ∀ x ∈ U, ∃ A : Finset Word, 2 ^ T ≤ A.card ∧
      ∀ v ∈ A, v.length = E ∧ Seen b N (x++v)) :
    U.card * (2^T-1) ≤ E*(N+1) := by
  have hw := (stage_lower h).trans (stage_upper b N U E)
  rw [Nat.mul_sub, mul_one]
  omega

lemma cap_bad {b : ℕ → Bit} {N E T m : ℕ} {S : Finset ℕ}
    {core : ℕ → Word} (u : Word) (δ : ℝ)
    (hi : Set.InjOn (fun t => core t ++ wnd b t (m*u.length)) (S : Set ℕ))
    (h : ∀ t ∈ S, ∃ A : Finset Word, 2^T ≤ A.card ∧
      ∀ v ∈ A, v.length=E ∧ Seen b N (core t ++ v)) :
    ((S.filter fun t => wnd b t (m*u.length) ∈ bad u m δ).card) * (2^T-1)
      ≤ E*(N+1)*(bad u m δ).card := by
  let U := S.image core
  have hu : U.card * (2^T-1) ≤ E*(N+1) := by
    apply core_bound (b := b)
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact h t ht
  have hcard : (S.filter fun t => wnd b t (m*u.length) ∈ bad u m δ).card ≤
      (U ×ˢ bad u m δ).card := by
    refine card_le_card_of_injOn (fun t => (core t,wnd b t (m*u.length))) ?_ ?_
    · intro t ht
      obtain ⟨a,c⟩ := mem_filter.mp ht
      exact mem_product.mpr ⟨mem_image_of_mem _ a,c⟩
    · intro i hi' j hj e
      apply hi (mem_filter.mp hi').1 (mem_filter.mp hj).1
      exact congrArg (fun p : Word × Word => p.1++p.2) e
  rw [card_product] at hcard
  apply le_trans (Nat.mul_le_mul_right _ hcard)
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ hu

/-! Summing scores over active endpoints. The non-overlapping samples **within**
one window still see every position when the window endpoint is translated. -/

def bias (b : ℕ → Bit) (u : Word) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, (hit u (seg b i u.length) - center u)

lemma score_seg {m : ℕ} (b : ℕ → Bit) (u : Word) (t i : ℕ) (hi : i < m) :
    ((wnd b t (m*u.length)).drop (i*u.length)).take u.length =
      seg b (t-m*u.length+i*u.length) u.length := by
  have hs : i*u.length + u.length ≤ m*u.length := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le hs
  set z := t-m*u.length
  change ((seg b z (m*u.length)).drop (i*u.length)).take u.length = seg b _ _
  rw [he, add_assoc, seg_join, seg_join]
  simp

lemma bias_sample {m N : ℕ} (b : ℕ → Bit) (u : Word) {S : Finset ℕ}
    (hs : S ⊆ range N) (hd : ∀ t ∈ S, m*u.length ≤ t) :
    |(m:ℝ) * bias b u N - ∑ t ∈ S, score u (wnd b t (m*u.length)) m|
      ≤ m * ((N-S.card : ℕ) : ℝ) := by
  have he (t : ℕ) : score u (wnd b t (m*u.length)) m =
      ∑ i ∈ range m, (hit u (seg b (t-m*u.length+i*u.length) u.length) - center u) := by
    exact sum_congr rfl fun i hi => by rw [score_seg b u t i (mem_range.mp hi)]
  simp_rw [he]
  rw [sum_comm (s := S), show (m:ℝ)*bias b u N = ∑ _ ∈ range m, bias b u N by simp,
    ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ ∈ range m, ((N-S.card : ℕ) : ℝ) := by
      refine sum_le_sum ?_
      intro i hi
      have hlt := Nat.mul_le_mul_right u.length (mem_range.mp hi).le
      let f (t : ℕ) := t-m*u.length+i*u.length
      have hf : Set.InjOn f (S : Set ℕ) := by
        intro x hx y hy e
        have hx' := hd x hx
        have := hd y hy
        unfold f at e
        omega
      have hsub : S.image f ⊆ range N := by
        intro x hx
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
        have h' := mem_range.mp (hs ht)
        have := hd t ht
        apply mem_range.mpr
        unfold f
        omega
      let g (x : ℕ) := hit u (seg b x u.length)-center u
      change |∑ i ∈ range N, g i - ∑ t ∈ S, g (f t)| ≤ _
      rw [← sum_image hf, ← sum_sdiff hsub, add_sub_cancel_right]
      apply le_trans (abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ _ ∈ range N \ S.image f, (1:ℝ) := sum_le_sum fun _ _ => hit_center _ _
        _ = _ := by simp [card_sdiff_of_subset hsub,card_image_of_injOn hf]
    _ = _ := by simp

lemma score_abs (u v : Word) (m : ℕ) : |score u v m| ≤ m := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ ∈ range m, (1:ℝ) := sum_le_sum fun _ _ => hit_center _ _
    _ = _ := by simp

lemma score_sum {m : ℕ} (b : ℕ → Bit) (u : Word) (S : Finset ℕ)
    {δ : ℝ} (hd : 0 < δ) :
    |∑ t ∈ S, score u (wnd b t (m*u.length)) m| ≤ (m:ℝ) *
      ((S.filter fun t => wnd b t (m*u.length) ∈ bad u m δ).card + δ*S.card) := by
  classical
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ t ∈ S, ((if wnd b t (m*u.length) ∈ bad u m δ then (m:ℝ) else 0) + δ*m) := by
      apply sum_le_sum
      intro t _
      split
      · exact (score_abs _ _ _).trans (le_add_of_nonneg_right (by positivity))
      · next h =>
        rw [zero_add]
        exact not_lt.mp fun h' => h (mem_filter.mpr ⟨mem_words.mpr (wnd_length ..), h'⟩)
    _ = _ := by
      rw [sum_add_distrib,sum_ite]
      simp
      ring

lemma sample_bound {b : ℕ → Bit} {N E T m : ℕ} {S : Finset ℕ}
    {core : ℕ → Word} (u : Word) (hm : 0 < m) {δ : ℝ} (hd : 0 < δ)
    (hT : 0 < 2^T-1)
    (hscale : (E:ℝ)*(bad u m δ).card ≤ δ * ((2^T-1 : ℕ):ℝ))
    (hs : S ⊆ range N) (hi : Set.InjOn (fun t => core t ++ wnd b t (m*u.length)) (S : Set ℕ))
    (h : ∀ t ∈ S, m*u.length ≤ t ∧ ∃ A : Finset Word, 2^T ≤ A.card ∧
      ∀ v ∈ A, v.length=E ∧ Seen b N (core t ++ v)) :
    |bias b u N| ≤ ((N-S.card:ℕ) : ℝ) + δ*(N+1) + δ*N := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hF := cap_bad u δ hi (E := E) (N := N) (T := T) (fun t ht => (h t ht).2)
  have hS : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hs).trans (le_of_eq (card_range _))
  let F := (S.filter fun t => wnd b t (m*u.length) ∈ bad u m δ)
  have hF' : (F.card:ℝ) ≤ δ*(N+1) := by
    have ht : 0 < ((2^T-1:ℕ):ℝ) := by exact_mod_cast hT
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      _ ≤ (E:ℝ)*(N+1)*(bad u m δ).card := by exact_mod_cast hF
      _ = (E*(bad u m δ).card:ℝ)*(N+1) := by ring
      _ ≤ _ := by
        rw [mul_right_comm δ]
        exact mul_le_mul_of_nonneg_right hscale (by positivity)
  have ha := bias_sample (m := m) b u hs (fun t ht => (h t ht).1)
  have hb := score_sum (m := m) b u S hd
  apply (mul_le_mul_iff_right₀ hm').mp
  have hx := (abs_sub_abs_le_abs_sub _ _).trans ha
  rw [abs_mul, abs_of_pos hm'] at hx
  have hy := mul_le_mul_of_nonneg_left
    (add_le_add hF' (mul_le_mul_of_nonneg_left hS hd.le)) hm'.le
  linarith only [hx, hb.trans hy]

lemma remaining_power {p m l T : ℕ} (hp : 2 ≤ p)
    (ht : (p-1)*(p*m*l+1) ≤ p*T) :
    2^((p-1)*m*l) ≤ 2^T-1 := by
  have hlt : (p-1)*m*l < T := by
    apply (Nat.mul_lt_mul_left (show 0 < p by omega)).mp
    apply lt_of_lt_of_le _ ht
    rw [mul_add,mul_one,show p * ((p-1)*m*l) = (p-1)*(p*m*l) by ring]
    omega
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) hlt
  change 2^((p-1)*m*l+1) ≤ 2^T at h
  rw [pow_succ] at h
  have : 0 < 2^((p-1)*m*l) := by positivity
  omega

lemma choose_scales (u : Word) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ p : ℕ, 2 ≤ p ∧ ∀ᶠ m : ℕ in atTop,
      ∀ E T : ℕ, E ≤ p*m*u.length+1 →
        (p-1)*(p*m*u.length+1) ≤ p*T →
        0 < (2^T-1 : ℕ) ∧
        (E:ℝ)*(bad u (p*m) δ).card ≤ δ * ((2^T-1:ℕ):ℝ) := by
  let γ := δ^2/8
  have hg : 1 < Real.exp γ := Real.one_lt_exp_iff.mpr (by dsimp [γ]; positivity)
  obtain ⟨p,hp,hp'⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually (eventually_gt_atTop (2^u.length)))).exists
  let r : ℝ := 2^u.length / Real.exp γ ^ p
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := (div_lt_one (by positivity)).mpr hp'
  refine ⟨p,hp,?_⟩
  have ht : Tendsto (fun m : ℕ => 2*((p*m*u.length+1:ℕ):ℝ) * r^m) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.le hr'
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
    have hh := (h1.const_mul (2*(p:ℝ)*u.length)).add (h2.const_mul 2)
    simp only [mul_zero,add_zero] at hh
    refine hh.congr' (Eventually.of_forall ?_)
    intro m
    push_cast
    ring
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with m hm
  intro E T he hpow
  let L := (p-1)*m*u.length
  have hL := remaining_power hp hpow
  have hL' : (2:ℝ)^L ≤ ((2^T-1:ℕ):ℝ) := by exact_mod_cast hL
  refine ⟨lt_of_lt_of_le (by positivity) hL, ?_⟩
  have hcnt := large_deviation u (p*m) hd hd'
  have heq : Real.exp (δ^2/8 * (↑(p*m : ℕ) : ℝ)) = (Real.exp γ^p)^m := by
    rw [← pow_mul, ← Real.exp_nat_mul, mul_comm]
  rw [heq,show p*m*u.length = u.length*m + L by
    calc
      p*m*u.length = ((p-1)+1)*m*u.length := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = _ := by unfold L; ring, pow_add, pow_mul] at hcnt
  apply le_trans _ (mul_le_mul_of_nonneg_left hL' hd.le)
  calc
    _ ≤ ((p*m*u.length+1:ℕ):ℝ) * (2*(2^u.length)^m*2^L/(Real.exp γ^p)^m) := by
      apply mul_le_mul (by exact_mod_cast he) _ (by positivity) (by positivity)
      apply (le_div_iff₀ (by positivity)).mpr
      simpa [mul_assoc] using hcnt
    _ = 2*((p*m*u.length+1:ℕ):ℝ)*r^m*2^L := by
      unfold r
      rw [div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm.le (by positivity)

end Sample

open Sample in
theorem normal_of_extensions (b : ℕ → Bit)
    (h : ∀ p : ℕ, 2 ≤ p → ∀ᶠ D : ℕ in atTop, ∃ E T : ℕ, E ≤ D ∧ (p-1)*D ≤ p*T ∧
      ∃ (S : ℕ → Finset ℕ) (core : ℕ → Word),
      Tendsto (fun N : ℕ => ((N - (S N).card : ℕ) : ℝ)/N) atTop (𝓝 0) ∧
      ∀ N : ℕ, S N ⊆ Finset.range N ∧
        Set.InjOn (fun t => core t ++ wnd b t (D-1)) (S N : Set ℕ) ∧
        ∀ t ∈ S N, D-1 ≤ t ∧ ∃ A : Finset Word, 2^T ≤ A.card ∧
          ∀ v ∈ A, v.length = E ∧ Seen b N (core t ++ v))
    (u : Word) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun i => seg b i u.length = u)).card : ℝ)/N)
      atTop (𝓝 (1/2^u.length)) := by
  by_cases hu : u.length = 0
  · have he := List.eq_nil_of_length_eq_zero hu
    subst u
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hx : (N:ℝ) ≠ 0 := by positivity
    simpa [seg,hx] using hε
  have hl : 0 < u.length := Nat.pos_of_ne_zero hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε/5) 1
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ : 4*δ < ε := by
    have : δ ≤ ε/5 := min_le_left _ _
    linarith
  obtain ⟨p,hp,hscale⟩ := choose_scales u hd (min_le_right _ _)
  obtain ⟨D₀,hD⟩ := eventually_atTop.mp (h p hp)
  obtain ⟨m,hm,hm',hc⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop D₀).and hscale)).exists
  have hp' : 0 < p := by omega
  have hlarge : D₀ ≤ p*m*u.length+1 :=
    hm'.trans ((Nat.le_mul_of_pos_left _ hp').trans
      ((Nat.le_mul_of_pos_right _ hl).trans (Nat.le_succ _)))
  obtain ⟨E,T,he,hpow,S,core,hlim,hS⟩ := hD _ hlarge
  obtain ⟨ht,hc'⟩ := hc E T he hpow
  filter_upwards [eventually_ge_atTop 1,hlim.eventually (gt_mem_nhds hd)] with N hN hSmall
  obtain ⟨hs,hi,ha⟩ := hS N
  rw [Nat.add_sub_cancel] at hi ha
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N:ℝ) := by linarith
  have herr := (div_lt_iff₀ hNpos).mp hSmall
  have hb := sample_bound (b := b) (core := core) u (Nat.mul_pos hp' hm) hd ht hc' hs hi ha
  have hcnt : bias b u N =
      (((range N).filter fun i => seg b i u.length = u).card : ℝ) - (N:ℝ) * center u := by
    rw [bias,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold hit
    rw [sum_boole]
  rw [Real.dist_eq]
  change |(_ : ℝ) / N - center u| < ε
  rw [div_sub' hNpos.ne', ← hcnt,
    abs_div, abs_of_pos hNpos]
  apply (div_lt_iff₀ hNpos).mpr
  exact lt_of_le_of_lt hb (by
    nlinarith only [herr, mul_le_mul_of_nonneg_left hN' hd.le,
      mul_lt_mul_of_pos_right hδ hNpos])

end
end BinaryNormal

namespace BinaryNormal

open Filter Finset
open scoped Topology
noncomputable section

namespace Defect

open Sample Runs

variable {b : ℕ → Bit} {t s k i j u v N D : ℕ} {w x y : Word}

/-- Record only crossings of repeat lengths. Besides each traversed length,
the one-shorter suffix on a descent detects equal incoming symbols on the
first two visits. -/
def marks (b : ℕ → Bit) (t k : ℕ) : Finset Word :=
  {wnd b t k, wnd b (t+1) k, wnd b t (k-1)}

def interval (b : ℕ → Bit) (t : ℕ) : Finset ℕ :=
  Ioc (min (L b t) (L b (t+1))) (max (L b t) (L b (t+1)))

def flawed (b : ℕ → Bit) (N D : ℕ) : Finset Word :=
  ((range (K b N + D + 1)).biUnion fun k => {wnd b k k, wnd b N k}) ∪
  (range N).biUnion fun t => (interval b t).biUnion (marks b t)

lemma crossed {k t : ℕ} (ht : t < N) (hlo : min (L b t) (L b (t+1)) < k)
    (hhi : k ≤ max (L b t) (L b (t+1))) (hm : w ∈ marks b t k) :
    w ∈ flawed b N D := by
  exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_range.mpr ht,
    mem_biUnion.mpr ⟨k,mem_Ioc.mpr ⟨hlo,hhi⟩,hm⟩⟩)

lemma boundary {k : ℕ} (hk : k ≤ K b N + D) :
    wnd b k k ∈ flawed b N D ∧ wnd b N k ∈ flawed b N D := by
  constructor <;> exact mem_union_left _ (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),by simp⟩)

lemma count_interval (b : ℕ → Bit) (N : ℕ) :
    (∑ t ∈ range N, (interval b t).card) + L b N = 2*asc b N := by
  induction N with
  | zero =>
    have : L b 0 = 0 := Nat.eq_zero_of_le_zero (L_le_self b 0)
    simp [this,asc]
  | succ n ih =>
    rw [sum_range_succ]
    have hin : (interval b n).card = max (L b n) (L b (n+1)) - min (L b n) (L b (n+1)) :=
      Nat.card_Ioc _ _
    rw [hin]
    unfold asc at ih ⊢
    rw [range_add_one,filter_insert]
    have hh := L_succ_le b n
    split
    · rw [card_insert_of_notMem (by simp)]
      omega
    · omega

lemma count_flawed (b : ℕ → Bit) (N D : ℕ) :
    (flawed b N D).card ≤ (K b N+D+1)*2 + 2*asc b N*3 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ range (K b N+D+1), 2 := by
        refine sum_le_sum (fun k _ => ?_)
        exact (card_insert_le _ _).trans (by simp)
      _ = _ := by simp
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ t ∈ range N, (interval b t).card * 3 := by
        apply sum_le_sum
        intro t _
        apply card_biUnion_le.trans
        calc
          _ ≤ ∑ _ ∈ interval b t, 3 := by
            refine sum_le_sum (fun k _ => ?_)
            unfold marks
            apply (card_insert_le _ _).trans
            have h := card_insert_le (wnd b (t+1) k) ({wnd b t (k-1)} : Finset Word)
            simp only [card_singleton] at h
            omega
          _ = _ := by simp
      _ ≤ _ := by
        rw [← sum_mul]
        exact Nat.mul_le_mul_right _ (by have := count_interval b N; omega)

def first (b : ℕ → Bit) (w : Word) : ℕ :=
  sInf {t | w.length ≤ t ∧ wnd b t w.length = w}

def pred (b : ℕ → Bit) (w : Word) : Bit := b (first b w)

lemma seen_iff : Seen b N w ↔ ∃ t, w.length ≤ t ∧ t ≤ N ∧ wnd b t w.length = w := by
  constructor
  · rintro ⟨i,h,e⟩
    exact ⟨i+w.length, by omega, h, by simpa [wnd] using e⟩
  · rintro ⟨t,h1,h2,e⟩
    exact ⟨t-w.length,by omega,e⟩

lemma first_le (ht : k ≤ t) : first b (wnd b t k) ≤ t := by
  apply Nat.sInf_le
  simp [ht]

lemma first_spec (h : Seen b N w) :
    w.length ≤ first b w ∧ first b w ≤ N ∧ wnd b (first b w) w.length = w := by
  obtain ⟨t,ht,hN,he⟩ := seen_iff.mp h
  have hs : t ∈ {t | w.length ≤ t ∧ wnd b t w.length = w} := ⟨ht,he⟩
  have hf : first b w ∈ {t | w.length ≤ t ∧ wnd b t w.length = w} :=
    Nat.sInf_mem ⟨t,hs⟩
  exact ⟨hf.1,(Nat.sInf_le hs).trans hN,hf.2⟩

lemma first_eq {k : ℕ} (ht : k ≤ t) (hL : L b t < k)
    (e : wnd b t k = w) : first b w = t := by
  subst w
  have h := first_le (b:=b) ht
  have hs : Seen b t (wnd b t k) := seen_iff.mpr ⟨t,by simpa using ht,le_rfl,by simp⟩
  obtain ⟨hf,_,he⟩ := first_spec hs
  rw [wnd_length] at hf he
  exact le_antisymm h (le_of_not_gt fun h' => hL.not_ge (repeated hf h' he))

lemma at_first (h : Seen b N w) (hp : 0 < w.length)
    (hk : w.length ≤ K b N+D) (hg : w ∉ flawed b N D) :
    ∃ t, first b w = t+1 ∧ w.length ≤ t ∧ t+1 < N ∧
      wnd b (t+1) w.length = w ∧ L b t < w.length ∧ L b (t+2) < w.length := by
  obtain ⟨h₁,h₂,e⟩ := first_spec h
  obtain ⟨hs,he⟩ := boundary hk
  have hlt : w.length < first b w := lt_of_le_of_ne h₁ (by intro e'; rw [← e'] at e; exact hg (e ▸ hs))
  have hlt' : first b w < N := lt_of_le_of_ne h₂ (by intro e'; rw [e'] at e; exact hg (e ▸ he))
  have hmid : L b (first b w) < w.length := by
    by_contra! hh
    obtain ⟨i,hi,hi'⟩ := (L_pos_iff b _ _ hp).mp hh
    obtain ⟨a,c⟩ := mem_Ico.mp hi
    have hm := first_le (b:=b) a
    rw [hi',e] at hm
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show first b w ≠ 0 by omega)
  rw [ht] at hlt hlt' e hmid
  refine ⟨t,ht,by omega,hlt',e,?_,?_⟩
  · by_contra! he'
    apply hg
    exact crossed (k:=w.length) (t:=t) (by omega) (lt_of_le_of_lt (min_le_right _ _) hmid) (le_max_of_le_left he')
      (by simp [marks,e])
  · by_contra! he'
    apply hg
    exact crossed (k:=w.length) (t:=t+1) (by omega) (lt_of_le_of_lt (min_le_left _ _) hmid) (le_max_of_le_right he')
      (by simp [marks,e])

lemma window_snoc (b : ℕ → Bit) (ht : k ≤ t) :
    wnd b (t+1) (k+1) = wnd b t k ++ [b t] := by
  rw [wnd,Nat.add_sub_add_right,seg_join,Nat.sub_add_cancel ht]
  simp [wnd,seg]

lemma window_cons (b : ℕ → Bit) (ht : k ≤ t) :
    wnd b (t+1) (k+1) = b (t-k) :: wnd b (t+1) k := by
  rw [wnd,Nat.add_sub_add_right,add_comm k 1,seg_join,wnd,show t+1-k=t-k+1 by omega]
  simp [seg]

lemma inherited {a : Bit} (h : Seen b N (w ++ [a])) (hk : w.length+1 ≤ K b N+D)
    (hg : w ++ [a] ∉ flawed b N D) :
    Seen b N ((w ++ [a]) ++ [pred b (w ++ [a])]) ∧
      ∃ d : Bit, Seen b N (d :: (w ++ [a])) ∧ pred b (d::w) = a := by
  obtain ⟨t,ht,hw,hN,he,hp,_⟩ := at_first h (by simp) (by simpa) hg
  simp only [List.length_append,List.length_singleton] at hw he hp
  have eq := he
  rw [window_snoc _ (by omega)] at eq
  have ec := (List.append_inj' eq rfl).2
  have ec' := List.cons.inj ec |>.1
  constructor
  · refine seen_iff.mpr ⟨t+2, by simp; omega, hN,?_⟩
    simp only [List.length_append,List.length_singleton]
    rw [window_snoc _ (by omega),he,pred,ht]
  · let d := b (t-(w.length+1))
    have ep : wnd b t (w.length+1) = d::w := by
      have hprev := (List.append_inj' eq rfl).1
      have hpre := window_cons (k:=w.length) b (t:=t-1) (by omega)
      rw [Nat.sub_add_cancel (by omega),hprev,show t-1-w.length=t-(w.length+1) by omega] at hpre
      exact hpre
    refine ⟨d,seen_iff.mpr ⟨t+1,by simp; omega,hN.le,?_⟩,?_⟩
    · simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add]
      rw [window_cons _ hw,he]
    · rw [pred, first_eq hw hp ep, ec']

lemma bit_cases {d x y : Bit} (h : x ≠ y) : d = x ∨ d = y := by
  exact (show ∀ d x y : Bit, x ≠ y → d = x ∨ d = y by decide) d x y h

lemma second (hf : FirstTwo b) (ht : k ≤ t) (h : first b (wnd b t k) < t) :
    ∃ j, first b (wnd b t k) < j ∧ j ≤ t ∧ wnd b j k = wnd b t k ∧
      b j ≠ pred b (wnd b t k) ∧ L b (j+1) ≤ k := by
  let i := first b (wnd b t k)
  have hs : Seen b t (wnd b t k) := seen_iff.mpr ⟨t,by simpa using ht,le_rfl,by simp⟩
  obtain ⟨hi,_,he⟩ := first_spec hs
  rw [wnd_length] at hi he
  change k ≤ i at hi
  change wnd b i k = wnd b t k at he
  have hex : ∃ j, i < j ∧ wnd b j k = wnd b t k := ⟨t,h,rfl⟩
  let j := Nat.find hex
  obtain ⟨hij,hej⟩ : i < j ∧ wnd b j k = wnd b t k := Nat.find_spec hex
  have huniq : ∀ s, k ≤ s → s < j → wnd b s k = wnd b j k → s = i := by
    intro s hsk hsj hs'
    have hfst := first_le (b:=b) hsk
    rw [hs',hej] at hfst
    change i ≤ s at hfst
    exact hfst.antisymm' (le_of_not_gt fun his => Nat.find_min hex hsj ⟨his,hs'.trans hej⟩)
  have hne := hf k i j hi hij (he.trans hej.symm) huniq
  refine ⟨j,hij,Nat.find_min' hex ⟨h,rfl⟩,hej,hne.symm,?_⟩
  by_contra! hold
  obtain ⟨s,hs',hes,hb⟩ := (old_iff b j k).mp hold
  rw [huniq s (mem_Ico.mp hs').1 (mem_Ico.mp hs').2 hes] at hb
  exact hne hb

lemma first_pos {k : ℕ} (ht : k ≤ t) (hl : k ≤ L b t) (ht' : 0 < t) :
    first b (wnd b t k) < t := by
  by_cases h0 : k=0
  · subst k
    have he : wnd b t 0 = wnd b 0 0 := by simp [wnd,seg]
    rw [he]
    exact (first_le (Nat.zero_le 0)).trans_lt ht'
  obtain ⟨i,hi,he⟩ := (L_pos_iff b t k (by omega)).mp hl
  have hh := first_le (b:=b) (mem_Ico.mp hi).1
  rw [he] at hh
  exact hh.trans_lt (mem_Ico.mp hi).2

lemma nonrise (hf : FirstTwo b) (ht : k ≤ t) (ht' : 0 < t)
    (hl : k ≤ L b t) (hh : L b (t+1) ≤ k) :
    ∀ s, k ≤ s → s < t → wnd b s k = wnd b t k →
      first b (wnd b t k) = s ∧ b s ≠ b t := by
  have hi := first_pos ht hl ht'
  have hn : ∀ s, k ≤ s → s < t → wnd b s k = wnd b t k → b s ≠ b t := by
    intro s hsk hst hes hbs
    exact hh.not_gt ((old_iff b t k).mpr ⟨s,mem_Ico.mpr ⟨hsk,hst⟩,hes,hbs⟩)
  have hu : Seen b t (wnd b t k) := seen_iff.mpr ⟨t,by simpa using ht,le_rfl,by simp⟩
  obtain ⟨hk,_,hi'⟩ := first_spec hu
  rw [wnd_length] at hk hi'
  intro s hsk hst hes
  refine ⟨?_,hn s hsk hst hes⟩
  have hsf := first_le (b:=b) hsk
  rw [hes] at hsf
  by_contra heq
  obtain ⟨u,hfu,hus,hew,hen,_⟩ := second hf hsk
    (show first b (wnd b s k) < s by rw [hes]; omega)
  rw [hes] at hew hen hfu
  have hs' : k ≤ u := hk.trans hfu.le
  rcases bit_cases (d:=b t) hen with h1 | h2
  · exact hn _ hs' (hus.trans_lt hst) hew h1.symm
  · exact hn _ hk hi hi' h2.symm

/-- If the first two visits have equal incoming bits, then the second
visit has to descend across k+1, and the shorter suffix is flawed. -/
lemma second_lead (hf : FirstTwo b) (ht : k+1 ≤ t) (hN : t ≤ N)
    (he : first b (wnd b t (k+1)) = t) (hg : wnd b t k ∉ flawed b N D)
    (hlo : k < first b (wnd b t k)) (hi : first b (wnd b t k) < t) :
    b t ≠ pred b (wnd b t k) := by
  obtain ⟨j,hij,hjt,hej,hne,hold⟩ := second hf (by omega) hi
  by_cases e : j = t
  · exact e ▸ hne
  have hs : Seen b t (wnd b t k) := seen_iff.mpr ⟨t,by simp; omega,le_rfl,by simp⟩
  have hei := (first_spec hs).2.2
  rw [wnd_length] at hei
  let i := first b (wnd b t k)
  change k < i at hlo
  change i < j at hij
  change wnd b i k = _ at hei
  have hbad : ∀ r, k+1 ≤ r → r < t → wnd b r k = wnd b t k →
      b (t-(k+1)) ≠ b (r-(k+1)) := by
    intro r hr hrt her hrb
    have her' := (lead_iff hr ht).mpr ⟨her,hrb.symm⟩
    have hel := first_le (b:=b) hr
    rw [her',he] at hel
    omega
  have ee : b (i-(k+1)) = b (j-(k+1)) := by
    by_contra heq
    exact (bit_cases (d:=b (t-(k+1))) heq).elim (hbad i hlo hi hei) (hbad j (by omega) (by omega) hej)
  have hl := repeated hlo hij ((lead_iff hlo (by omega)).mpr ⟨hei.trans hej.symm,ee⟩)
  exact False.elim (hg (crossed (t:=j) (k:=k+1) (by omega)
    (lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_of_le hold)) (le_max_of_le_left hl)
    (by simp [marks,hej])))

lemma pascal (hf : FirstTwo b) (z : Word) (a c : Bit)
    (h : Seen b N (a :: z ++ [c])) (hk : z.length+1 ≤ K b N+D)
    (hx : z ++ [c] ∉ flawed b N D) (hy : a :: z ∉ flawed b N D) :
    pred b (a :: z ++ [c]) = pred b (z ++ [c]) + c + pred b (a :: z) := by
  let k := z.length+1
  obtain ⟨ht,hN,he⟩ := first_spec h
  obtain ⟨t,ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show first b (a :: z ++ [c]) ≠ 0 by
    simp only [List.length_append,List.length_cons] at ht; omega)
  have hlen : (a :: z ++ [c]).length = k+1 := by simp [k]
  rw [ht',hlen] at ht he
  rw [ht'] at hN
  have ht0 : k ≤ t := by omega
  have hx' := he
  rw [window_cons _ ht0,List.cons_append] at hx'
  have ex := (List.cons.inj hx').2
  have hy' := he
  rw [window_snoc _ ht0] at hy'
  obtain ⟨ey,ec⟩ := List.append_inj' hy' rfl
  have hc := List.singleton_inj.mp ec
  have lx : (z++[c]).length = k := by simp [k]
  have ly : (a::z).length = k := by simp [k]
  have sx : Seen b N (z++[c]) := seen_iff.mpr ⟨t+1,by omega,hN,by rw [lx,ex]⟩
  have sy : Seen b N (a::z) := seen_iff.mpr ⟨t,by omega,by omega,by rw [ly,ey]⟩
  obtain ⟨i,ei,hi,_,_,hbefore,_⟩ := at_first sx (by omega) (by omega) hx
  obtain ⟨s,es,hs,_,esy,_,hafter⟩ := at_first sy (by omega) (by omega) hy
  rw [lx] at hi hbefore
  rw [ly] at hs esy hafter
  have hi' := first_le (b:=b) (show k ≤ t+1 by omega)
  rw [ex,ei] at hi'
  have hs' := first_le (b:=b) ht0
  rw [ey,es] at hs'
  by_cases hit : i = t
  · subst i
    have ep : pred b (a::z) = c := by rw [pred,first_eq ht0 hbefore ey,hc]
    rw [ep,pred,pred,ht',ei]
    exact (show ∀ p q : Bit, p = p + q + q by decide) _ _
  have hne : pred b (a::z) ≠ c := by
    intro hp
    rw [pred,es] at hp
    have hz := first_le (b:=b) (show k+1 ≤ s+1+1 by omega)
    rw [window_snoc _ (by omega),esy,hp,ht'] at hz
    have e : s+1 = t := by omega
    change L b (s+1+1) < k at hafter
    rw [e] at hafter
    have hh := first_eq (by omega) hafter ex
    omega
  have hne' : pred b (a :: z ++ [c]) ≠ pred b (z ++ [c]) := by
    have e : first b (wnd b (t+1) (k+1)) = t+1 := by rw [he,ht']
    have u := second_lead hf ht hN e (by rw [ex]; exact hx) (by rw [ex,ei]; omega)
      (by rw [ex,ei]; omega) (D:=D)
    rw [ex] at u
    rw [pred,ht']
    exact u
  exact (show ∀ p q a c : Bit, p ≠ q → a ≠ c → p = q + c + a by decide) _ _ _ _ hne' hne

/-- A bounded extension or restriction of a flaw costs only a fixed
multiplicative factor for each fixed depth D. -/
def tiny (D : ℕ) : Finset Word := (range (D+1)).biUnion words

def pad (D : ℕ) (U : Finset Word) : Finset Word :=
  (tiny D ×ˢ U ×ˢ tiny D).image fun p => p.1 ++ p.2.1 ++ p.2.2

def cut (D : ℕ) (U : Finset Word) : Finset Word :=
  (U ×ˢ range (D+1) ×ˢ range (D+1)).image fun p =>
    (p.1.drop p.2.1).take ((p.1.drop p.2.1).length - p.2.2)

def rejected (b : ℕ → Bit) (N D : ℕ) : Finset Word :=
  tiny D ∪ pad D (cut D (pad D (flawed b N D)))

lemma mem_tiny (h : w.length ≤ D) : w ∈ tiny D :=
  mem_biUnion.mpr ⟨w.length,mem_range.mpr (by omega),mem_words.mpr rfl⟩

lemma mem_pad {U : Finset Word} (hw : w ∈ U) (hx : w <:+: x)
    (h : x.length ≤ w.length+D) : x ∈ pad D U := by
  obtain ⟨s,t,rfl⟩ := hx
  simp only [List.length_append] at h
  exact mem_image.mpr ⟨(s,w,t),mem_product.mpr ⟨mem_tiny (w:=s) (by omega),
    mem_product.mpr ⟨hw,mem_tiny (w:=t) (by omega)⟩⟩,rfl⟩

lemma mem_cut {U : Finset Word} (hx : x ∈ U) (hw : w <:+: x)
    (h : x.length ≤ w.length+D) : w ∈ cut D U := by
  obtain ⟨s,t,rfl⟩ := hw
  simp only [List.length_append] at h
  refine mem_image.mpr ⟨(s++w++t,s.length,t.length),mem_product.mpr ⟨hx,
    mem_product.mpr ⟨mem_range.mpr (show s.length < D+1 by omega),mem_range.mpr (show t.length < D+1 by omega)⟩⟩,?_⟩
  simp [List.append_assoc]

lemma normal_core (hf : FirstTwo b) {v : Word} (hv : v.length ≤ D)
    (hp : 0 < x.length) (hk : x.length ≤ K b N)
    (hg : x ++ v ∉ rejected b N D) : Regular b N D x := by
  refine ⟨pred b,?_⟩
  intro W hW hsize hseen
  have good : ∀ w : Word, w <:+: W → x.length ≤ w.length → w ∉ flawed b N D := by
    intro w hw hh hf'
    have hu := mem_pad (D:=D) hf' hw (by omega)
    have hv' := mem_cut hu hW hsize
    exact hg (mem_union_right _ (mem_pad (D:=D) hv' (List.prefix_append x v).isInfix
      (by simp only [List.length_append];omega)))
  have hw := hW.length_le
  refine ⟨?_,?_,?_⟩
  · have g := good W (List.infix_refl W) hw
    obtain ⟨t,ht,hw',hN,he,_⟩ := at_first hseen (by omega) (by omega) g
    refine seen_iff.mpr ⟨t+2,by simp;omega,hN,?_⟩
    rw [List.length_append,List.length_singleton,window_snoc _ (by omega),he,pred,ht]
  · rintro z c rfl
    exact (inherited hseen (by simp only [List.length_append,List.length_singleton] at hsize;omega)
      (good _ (List.infix_refl _) hw)).2
  · intro z a c hw' hz
    obtain ⟨r,er⟩ := hw'
    have hs : Seen b N (a :: z ++ [c]) := seen_parent (v:=r) (by rw [er];exact hseen)
    have hl := List.IsPrefix.isInfix (show (a :: z ++ [c]) <+: W from ⟨r,er⟩)
    have hm := hl.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at hm
    refine pascal hf z a c hs (by omega) (good _ ?_ (by simpa using hz)) (good _ ?_ hz)
    · apply List.IsInfix.trans _ hl
      exact ⟨[a],[],by simp⟩
    · exact (List.prefix_append _ _).isInfix.trans hl

/-- Except at the first index and on an ascent, the maximal repeat is
a new branching word: it has precisely one earlier occurrence. -/
def eligible (b : ℕ → Bit) (N : ℕ) : Finset ℕ :=
  (range N).filter fun t => 0 < t ∧ L b (t+1) ≤ L b t

def label (b : ℕ → Bit) (t : ℕ) := wnd b t (L b t)

def selected (b : ℕ → Bit) (N D : ℕ) : Finset ℕ :=
  (eligible b N).filter fun t => label b t ∉ rejected b N D

def stem (b : ℕ → Bit) (D t : ℕ) := seg b (t-L b t) (L b t-(D-1))

lemma factor (h : t ∈ selected b N D) :
    D < L b t ∧ stem b D t ++ wnd b t (D-1) = label b t := by
  have hg := (mem_filter.mp h).2
  have hd : D < L b t := by
    by_contra! hlow
    exact hg (mem_union_left _ (mem_tiny (by simpa [label] using hlow)))
  have ht := L_le_self b t
  refine ⟨hd,?_⟩
  unfold stem wnd label
  rw [show t-(D-1) = t-L b t+(L b t-(D-1)) by omega,← seg_join,Nat.sub_add_cancel (by omega)]
  rfl

lemma earlier (hf : FirstTwo b) (ht : t ∈ eligible b N)
    (hs : s ∈ eligible b N) (hlt : t < s) (he : label b t = label b s) : False := by
  obtain ⟨_,ht',_⟩ := mem_filter.mp ht
  obtain ⟨_,hs',hh⟩ := mem_filter.mp hs
  have hl : L b t = L b s := by simpa [label] using congrArg List.length he
  have ht0 := L_le_self b t
  unfold label at he
  rw [hl] at he ht0
  have hu := (nonrise hf (L_le_self b s) hs' le_rfl hh t ht0 hlt he).1
  rw [← he] at hu
  exact (first_pos ht0 hl.ge ht').ne hu

lemma label_inj (hf : FirstTwo b) : Set.InjOn (label b) (eligible b N : Set ℕ) := by
  intro t ht s hs he
  exact le_antisymm (le_of_not_gt fun h => earlier hf hs ht h he.symm)
    (le_of_not_gt fun h => earlier hf ht hs h he)

lemma branch_label (hf : FirstTwo b) (h : t ∈ eligible b N) : Branch b N (label b t) := by
  obtain ⟨ht,ht',hh⟩ := mem_filter.mp h
  have hN := mem_range.mp ht
  have ht0 := L_le_self b t
  have hs : Seen b t (label b t) := seen_iff.mpr ⟨t,by simpa [label] using ht0,le_rfl,by simp [label]⟩
  obtain ⟨hk,_,he⟩ := first_spec hs
  unfold label at hk he
  rw [wnd_length] at hk he
  have hi := first_pos ht0 le_rfl ht'
  have hne := (nonrise hf ht0 ht' le_rfl hh _ hk hi he).2
  intro d
  have hseen : ∀ i, L b t ≤ i → i < N → wnd b i (L b t) = label b t →
      Seen b N (label b t ++ [b i]) := by
    intro i hk' hi' he'
    refine seen_iff.mpr ⟨i+1,by simp [label];omega,hi',?_⟩
    rw [List.length_append,List.length_singleton,show (label b t).length = L b t by simp [label],
      window_snoc _ hk',he']
  rcases bit_cases (d:=d) hne with rfl | rfl
  · exact hseen _ hk (hi.trans hN) he
  · exact hseen _ ht0 hN rfl

lemma count_selected (hf : FirstTwo b) (N D : ℕ) :
    N-(selected b N D).card ≤ 1+asc b N+(rejected b N D).card := by
  have h₁ := card_filter_add_card_filter_not (s:=range N)
    (fun t => 0 < t ∧ L b (t+1) ≤ L b t)
  rw [card_range] at h₁
  have h₂ := card_filter_add_card_filter_not (s:=eligible b N)
    (fun t => label b t ∉ rejected b N D)
  have h₃ : ((range N).filter fun t => ¬ (0 < t ∧ L b (t+1) ≤ L b t)).card ≤ 1+asc b N := by
    apply le_trans _ (show (insert 0 ((range N).filter fun t => L b t < L b (t+1))).card ≤
      1+asc b N by rw [add_comm]; exact card_insert_le _ _)
    apply card_le_card
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun h => mem_filter.mpr ⟨ht,by omega⟩)
  have h₄ : ((eligible b N).filter fun t => ¬ label b t ∉ rejected b N D).card ≤
      (rejected b N D).card := by
    apply card_le_card_of_injOn (label b)
    · intro t ht
      exact not_not.mp (mem_filter.mp ht).2
    · exact (label_inj hf).mono (show _ ⊆ (eligible b N : Set ℕ) from
        fun _ ht => (mem_filter.mp ht).1)
  unfold selected
  unfold eligible at *
  omega

def Sparse (A : ℕ → ℕ) := Tendsto (fun N : ℕ => (A N : ℝ)/N) atTop (𝓝 0)

namespace Sparse
variable {A B : ℕ → ℕ}

lemma of_le (h : Sparse B) (he : ∀ N, A N ≤ B N) : Sparse A := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (he n)) (Nat.cast_nonneg _)

lemma const (c : ℕ) : Sparse (fun _ => c) :=
  tendsto_natCast_atTop_atTop.const_div_atTop (c:ℝ)

lemma add (h : Sparse A) (h' : Sparse B) : Sparse (fun n => A n + B n) := by
  unfold Sparse at *
  simpa only [Nat.cast_add,add_div,zero_add] using h.add h'

lemma mul (h : Sparse A) (c : ℕ) : Sparse (fun n => A n * c) := by
  unfold Sparse at *
  simpa only [Nat.cast_mul,mul_div_right_comm,zero_mul] using h.mul_const (c:ℝ)

lemma pmul (h : Sparse A) (c : ℕ) : Sparse (fun n => c * A n) := by
  simpa only [mul_comm c] using h.mul c

lemma pads {U : ℕ → Finset Word} (h : Sparse (fun n => (U n).card)) (D : ℕ) :
    Sparse (fun n => (pad D (U n)).card) := by
  apply ((h.mul (tiny D).card).pmul (tiny D).card).of_le
  intro n
  exact card_image_le.trans (by simp only [card_product]; exact le_rfl)

lemma cuts {U : ℕ → Finset Word} (h : Sparse (fun n => (U n).card)) (D : ℕ) :
    Sparse (fun n => (cut D (U n)).card) := by
  apply (h.mul ((D+1)*(D+1))).of_le
  intro n
  exact card_image_le.trans (by simp only [card_product,card_range];exact le_rfl)
end Sparse

lemma sparse_selected (hf : FirstTwo b) (D : ℕ) : Sparse (fun n => n-(selected b n D).card) := by
  have hk : Sparse (K b) := K_small b hf
  have ha : Sparse (asc b) := asc_small b hf
  have hw : Sparse (fun n => (flawed b n D).card) :=
    ((((hk.add (Sparse.const D)).add (Sparse.const 1)).mul 2).add ((ha.pmul 2).mul 3)).of_le
      (fun n => count_flawed b n D)
  have hu : Sparse (fun n => (rejected b n D).card) :=
    ((Sparse.const (tiny D).card).add (((hw.pads D).cuts D).pads D)).of_le
      (fun n => card_union_le _ _)
  exact (((Sparse.const 1).add ha).add hu).of_le (fun n => count_selected hf n D)

end Defect

open Defect

/-- Sublinear repeat-height variation removes all but o(N) irregular
neighbourhoods. Each remaining position supplies one distinct branch
label, split at distance D−1 from its endpoint. -/
lemma aggregate (b : ℕ → Bit) (hf : FirstTwo b)
    (hg : ∀ p : ℕ, 2 ≤ p → ∀ᶠ D : ℕ in atTop, ∃ E T : ℕ, E ≤ D ∧
      (p-1)*D ≤ p*T ∧ Growth b D E T) :
    ∀ p : ℕ, 2 ≤ p → ∀ᶠ D : ℕ in atTop, ∃ E T : ℕ, E ≤ D ∧ (p-1)*D ≤ p*T ∧
      ∃ (S : ℕ → Finset ℕ) (core : ℕ → Word),
      Tendsto (fun N : ℕ => ((N - (S N).card : ℕ) : ℝ)/N) atTop (𝓝 0) ∧
      ∀ N : ℕ, S N ⊆ Finset.range N ∧
        Set.InjOn (fun t => core t ++ wnd b t (D-1)) (S N : Set ℕ) ∧
        ∀ t ∈ S N, D-1 ≤ t ∧ ∃ A : Finset Word, 2^T ≤ A.card ∧
          ∀ v ∈ A, v.length = E ∧ Seen b N (core t ++ v) := by
  intro p hp
  filter_upwards [hg p hp] with D h
  obtain ⟨E,T,hE,hT,hg'⟩ := h
  refine ⟨E,T,hE,hT,fun N => selected b N D,stem b D,sparse_selected hf D,?_⟩
  intro N
  refine ⟨fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1,?_,?_⟩
  · intro t ht s hs he
    apply label_inj (N:=N) hf (mem_filter.mp ht).1 (mem_filter.mp hs).1
    exact (factor ht).2.symm.trans (he.trans (factor hs).2)
  · intro t ht
    obtain ⟨hd,he⟩ := factor ht
    obtain ⟨ht',hg''⟩ := mem_filter.mp ht
    have hN := mem_range.mp (mem_filter.mp ht').1
    have hL := L_le_self b t
    have hK : L b t ≤ K b N := le_sup (f:=L b) (mem_range.mpr (by omega))
    have hl : 0 < (stem b D t).length := by simp only [stem,seg_length];omega
    refine ⟨by omega,hg' N _ (wnd b t (D-1)) hl (wnd_length _ _ _) ?_ ?_⟩
    · exact normal_core (D:=D) (N:=N) hf (v:=wnd b t (D-1)) (by simp) hl (by simp only [stem,seg_length];omega)
        (by rw [he];exact hg'')
    · rw [he]
      exact branch_label hf ht'

end
end BinaryNormal

namespace BinaryNormal
open Filter Finset
open scoped Topology
noncomputable section

open OMA.S_mo_479710

namespace EM

abbrev stream (i : ℕ) : Bit := f i

lemma pre_len (n : ℕ) : (pre n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

lemma f_succ (n : ℕ) : f (n+1) = next (pre n) := by simp [f, pre]

lemma lt_two (i : ℕ) : f i < 2 := by
  cases i with
  | zero => decide
  | succ n => rw [f_succ]; unfold next; dsimp only; omega

lemma pre_digit (n i : ℕ) (h : i ≤ n) :
    (pre n)[i]'(by rw [pre_len]; omega) = f i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi : i ≤ n
    · simpa only [pre, List.getElem_append_left
        (by rw [pre_len]; omega : i < (pre n).length)] using ih hi
    have he : i = n+1 := by omega
    subst i
    simp [pre, List.getElem_append_right, pre_len, f_succ]

lemma pre_get (n i : ℕ) (h : i ≤ n) : (pre n).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pre_len]; omega)]
  exact pre_digit n i h

lemma bit_eq_iff (i j : ℕ) : stream i = stream j ↔ f i = f j := by
  constructor
  · intro h
    have eq := congrArg ZMod.val h
    simpa only [stream, Bit, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_two _)] using eq
  · intro he
    exact congrArg (fun n : ℕ => (n : Bit)) he

lemma occ_iff (n i k : ℕ) :
    Occ (pre n) k i ↔ k ≤ i ∧ i < n+1 ∧ wnd stream i k = wnd stream (n+1) k := by
  unfold Occ
  rw [pre_len, Runs.wnd_ext]
  refine and_congr_right fun hi => and_congr_right fun hi' => ?_
  constructor
  · intro h j hj
    have hv := congrArg (fun z : List ℕ => z[j]?) h
    simp only [List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte] at hv
    apply (bit_eq_iff _ _).mpr
    simpa only [List.getElem?_eq_getElem (by rw [pre_len]; omega : i-k+j < (pre n).length),
      List.getElem?_eq_getElem (by rw [pre_len]; omega : n+1-k+j < (pre n).length),
      pre_digit n (i-k+j) (by omega), pre_digit n (n+1-k+j) (by omega), Option.some.injEq] using hv
  · intro e
    apply List.ext_getElem
    · simp [pre_len]; omega
    · intro j hj _
      have hj' : j < k := by simp [pre_len] at hj; omega
      simpa only [List.getElem_take, List.getElem_drop, pre_digit n (i-k+j) (by omega),
        pre_digit n (n+1-k+j) (by omega)] using (bit_eq_iff _ _).mp (e j hj')

/-- On the second visit to any word, even the longest repeated suffix
has only that same earlier endpoint. Thus the most recent match rule
necessarily complements the first follower. This includes the empty word. -/
theorem first_two : FirstTwo stream := by
  intro k i t hki hit he unique
  cases t with
  | zero => omega
  | succ n =>
    let w := pre n
    have wl : w.length = n+1 := pre_len n
    let P (r : ℕ) : Prop := ∃ e < w.length, Occ w r e
    have hk : P k := ⟨i, by omega, (occ_iff n i k).mpr ⟨hki,hit,he⟩⟩
    let r := Nat.findGreatest (fun r => ∃ e < w.length, Occ w r e) (w.length-1)
    have hw : k ≤ w.length-1 := by omega
    have kr : k ≤ r := Nat.le_findGreatest (P := fun r => ∃ e < w.length, Occ w r e) hw hk
    have hp : P r := Nat.findGreatest_spec (P := fun r => ∃ e < w.length, Occ w r e) hw hk
    obtain ⟨e,hle,ho⟩ := hp
    let s := Nat.findGreatest (fun j => Occ w r j) (w.length-1)
    have hs : Occ w r s :=
      Nat.findGreatest_spec (P := fun j => Occ w r j) (by omega : e ≤ w.length-1) ho
    obtain ⟨hrs,hsn,es⟩ := (occ_iff n s r).mp hs
    have esi : s = i := unique s (by omega) hsn (Runs.shrink es hrs (by omega) kr)
    rw [ne_eq, bit_eq_iff, f_succ]
    change ¬ f i = 1 - (pre n).getD s 0
    rw [esi, pre_get n i (by omega)]
    omega

lemma singleton (i : ℕ) : seg stream i 1 = [1] ↔ f i = 1 := by
  have e : seg stream i 1 = [stream i] := by simp [seg, List.ofFn_succ]
  rw [e, List.cons.injEq, and_iff_left rfl]
  constructor
  · intro h
    have eq := congrArg ZMod.val h
    simpa only [stream, Bit, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_two _),
      ZMod.val_one] using eq
  · intro h
    simp [stream, h]

lemma count (n : ℕ) :
    ((Finset.range n).filter (fun i => seg stream i 1 = [1])).card =
      ∑ i ∈ Finset.range n, f i := by
  have he := Finset.sum_boole (R := ℕ) (fun i => seg stream i 1 = [1]) (Finset.range n)
  rw [Nat.cast_id] at he
  rw [← he]
  refine sum_congr rfl fun i _ => ?_
  simp only [singleton]
  have := lt_two i
  split <;> omega

/-- Pass from the normality of the stream to the endpoint convention in the
question: it sums from 0 through n, but divides by n. -/
lemma finish (hn : ∀ u : Word,
    Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun i => seg stream i u.length = u)).card : ℝ) / N) atTop (𝓝 (1/2^u.length))) :
    Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range (n+1), f i : ℕ) : ℝ) / n) atTop
      (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range n, f i : ℕ) : ℝ) / n)
      atTop (𝓝 (1 / 2)) := by
    simpa only [List.length_cons, List.length_nil, zero_add, pow_one, count] using hn [1]
  have small : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply squeeze_zero _ _ hh
    · intro n; positivity
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show f n ≤ 1 from Nat.le_of_lt_succ (lt_two n))
  simpa only [add_zero, sum_range_succ, Nat.cast_add, add_div] using h.add small

end EM

end
end BinaryNormal

namespace BinaryNormal
open Filter
open scoped Topology

theorem normal_of_first_two (b : ℕ → Bit) (hf : FirstTwo b) (u : Word) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun i =>
      seg b i u.length = u)).card : ℝ)/N) atTop (𝓝 (1/2^u.length)) := by
  apply normal_of_extensions b _ u
  apply aggregate b hf
  intro p hp
  filter_upwards [Code.inflation p hp, eventually_ge_atTop 1] with D h hD
  obtain ⟨E,T,hE,hT,hi⟩ := h
  exact ⟨E,T,hE,hT,growth_of_inflate b D E T hD hE hi⟩

namespace EM

/-- The stronger all-block conclusion, before specializing to the digit 1. -/
theorem normal (u : Word) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun i =>
      seg stream i u.length = u)).card : ℝ)/N) atTop (𝓝 (1/2^u.length)) :=
  normal_of_first_two stream first_two u

end EM
end BinaryNormal

open Filter Topology

private theorem count_error (a b : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (hb : ∀ n, 1 ≤ n → 0 < b n)
    (h : Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 (1 / (d : ℝ)))) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |(d : ℤ) * (a n : ℤ) - 1 * (b n : ℤ)| < (d : ℤ) * b n := by
  intro k
  have ht := (Metric.tendsto_nhds.mp h) (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  refine ⟨N+1, fun n hn => ?_⟩
  have hb' : 0 < (b n : ℝ) := by exact_mod_cast hb n (by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he := hN n (by omega)
  rw [Real.dist_eq, div_sub_div _ _ hb'.ne' hd'.ne', abs_div,
    abs_of_pos (mul_pos hb' hd')] at he
  have he' := (div_lt_div_iff₀ (mul_pos hb' hd') (by positivity : (0:ℝ) < k + 1)).mp he
  have goal : ((k : ℝ) + 1) * |(d : ℝ) * a n - 1 * (b n : ℝ)| < (d : ℝ) * b n := by
    simpa only [mul_comm, one_mul, mul_one] using he'
  exact_mod_cast goal

theorem OMA.solution : OMA.R_mo_479710_R1.H2 := by
  exact count_error (fun n => ∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i)
    id 2 (by decide) (by intro n hn; exact hn) (BinaryNormal.EM.finish BinaryNormal.EM.normal)
