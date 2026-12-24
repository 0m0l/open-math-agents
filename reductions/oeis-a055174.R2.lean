import OMAStatements.S_oeis_a055174

/-!
A055174, a criterion in terms of the three largest frequencies.
Credit: @Cameron-Lyons

Number stages from 2, so that the maximum frequency is a new label.
Write A, B, D for the highest, second and third highest frequencies
(counting ties), with zero for absent ranks. If a positive integer d+1
is never printed then, at EVERY index n, either
  B(n+d) = A(n)   or   D(n+d) ≥ A(n).
Indeed, if only two sources can reach A(n), the second must print it
at exactly the time when its counter would otherwise become d+1.

The second alternative costs at least A(n) - D(n) in the increase of D
over d stages. Summing the costs counts each increment at most d times.
Thus H2 alone forces any omission to give a fixed delay at which the two
highest frequencies agree on a set of density one. At most one positive
integer can be missing under H2 alone. H1 excludes that last possibility.
-/

namespace OMA.R_oeis_a055174_R2

open Finset OMA.S_oeis_a055174

/-- For every fixed positive delay, the disagreements between the maximum and
the later runner-up have positive upper density. -/
def H1 : Prop :=
  let S (n : ℕ) := (stage (n+2)).toFinset
  let C (n x : ℕ) := (stage (n+2)).count x
  let A (n : ℕ) := (S n).sup (C n)
  let B (n : ℕ) := Nat.findGreatest
    (fun z => 2 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
  ∀ d : ℕ, 0 < d → ∃ q : ℕ, 0 < q ∧ ∀ L : ℕ, ∃ T : ℕ, L ≤ T ∧
    T ≤ q * ((range T).filter fun n => A n ≠ B (n+d)).card

/-- For each fixed q, the fraction of first-to-third gaps at most
q times (1 + D(2T))/T among the first T indices is eventually below 1/q. -/
def H2 : Prop :=
  let S (n : ℕ) := (stage (n+2)).toFinset
  let C (n x : ℕ) := (stage (n+2)).count x
  let A (n : ℕ) := (S n).sup (C n)
  let D (n : ℕ) := Nat.findGreatest
    (fun z => 3 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
  ∀ q : ℕ, 0 < q → ∃ L : ℕ, ∀ T : ℕ, L ≤ T →
    q * ((range T).filter fun n => T * (A n - D n) ≤ q * (D (2*T) + 1)).card < T

/-- The cost of all d-step increases in a monotone sequence. -/
lemma shift_cost (f : ℕ → ℕ) (hf : Monotone f) (T d : ℕ) :
    ∑ i ∈ range T, (f (i+d) - f i) ≤ d * f (T+d) := by
  have eq : (∑ i ∈ range T, f (i+d)) + (∑ i ∈ range d, f i) =
      (∑ i ∈ range T, f i) + ∑ i ∈ range d, f (T+i) := by
    rw [← sum_range_add, add_comm, add_comm T d, sum_range_add]
    simp only [add_comm d]
  have ub : (∑ i ∈ range d, f (T+i)) ≤ d * f (T+d) := by
    calc
      _ ≤ ∑ _ ∈ range d, f (T+d) := by
        exact sum_le_sum fun i hi => hf (Nat.add_le_add_left (mem_range.mp hi).le T)
      _ = _ := by simp
  have aux : (∑ i ∈ range T, (f (i+d) - f i)) + (∑ i ∈ range T, f i) =
      ∑ i ∈ range T, f (i+d) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hf (Nat.le_add_right i d))
  omega

/-- If nonmatches require the third count to reach the first, every
fixed positive proportion of nonmatches forces a positive proportion
of small first-to-third gaps. -/
lemma density_bound (A B D : ℕ → ℕ) (hdm : Monotone D)
    (d : ℕ) (fail : ∀ n, A n ≠ B (n+d) → A n ≤ D (n+d))
    (q T : ℕ) (hd : d ≤ T)
    (many : T ≤ q * ((range T).filter fun n => A n ≠ B (n+d)).card) :
    let K := 2*q*(d+1)
    T ≤ K * ((range T).filter fun n => T * (A n - D n) ≤ K * (D (2*T) + 1)).card := by
  let K := 2*q*(d+1)
  let E := (range T).filter fun n => A n ≠ B (n+d)
  let U := (range T).filter fun n => T * (A n - D n) ≤ K * (D (2*T) + 1)
  let V := E \ U
  have sub : V ⊆ range T := sdiff_subset.trans (filter_subset _ _)
  have paid : V.card * (K * (D (2*T)+1)) ≤ T * (d * (D (2*T)+1)) := by
    calc
      _ = ∑ _ ∈ V, K * (D (2*T)+1) := by simp
      _ ≤ ∑ n ∈ V, T * (D (n+d) - D n) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨he,hu⟩ := mem_sdiff.mp hn
        obtain ⟨ht,hnm⟩ := mem_filter.mp he
        have hlarge : K * (D (2*T)+1) < T * (A n - D n) :=
          lt_of_not_ge fun h => hu (mem_filter.mpr ⟨ht,h⟩)
        exact hlarge.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (fail n hnm) _))
      _ ≤ ∑ n ∈ range T, T * (D (n+d) - D n) := sum_le_sum_of_subset sub
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((shift_cost D hdm T d).trans
          (Nat.mul_le_mul_left d ((hdm (show T+d ≤ 2*T by omega)).trans (Nat.le_succ _))))
  have cancel : V.card * K ≤ T*d := by
    rw [← mul_assoc _ K _, ← mul_assoc T d _] at paid
    exact Nat.le_of_mul_le_mul_right paid (by omega)
  have big : 2*q*V.card ≤ T := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
    calc
      _ = V.card * K := by unfold K; simp only [Nat.succ_eq_add_one]; ring
      _ ≤ T*d := cancel
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have cover : E ⊆ U ∪ V := by
    intro n hn
    by_cases hu : n ∈ U
    · exact mem_union_left _ hu
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,hu⟩)
  have splitE : T ≤ q * U.card + q * V.card := by
    rw [← mul_add]
    exact many.trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _)))
  have prod : T ≤ 2*q*U.card := by
    rw [mul_assoc] at big ⊢
    omega
  exact prod.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))

/-- Threshold characterization including ties. -/
lemma rank_iff (s : Finset ℕ) (f : ℕ → ℕ) {k z : ℕ} (hk : 0 < k) (hz : 0 < z) :
    z ≤ Nat.findGreatest (fun b => k ≤ (s.filter fun x => b ≤ f x).card) (s.sup f) ↔
    k ≤ (s.filter fun x => z ≤ f x).card := by
  constructor
  · intro h
    have atRank := Nat.findGreatest_of_ne_zero rfl (ne_of_gt (hz.trans_le h))
    refine atRank.trans (card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,h.trans (mem_filter.mp hy).2⟩
  · intro h
    obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_le h)
    obtain ⟨hxs,hxz⟩ := mem_filter.mp hx
    exact Nat.le_findGreatest (hxz.trans (le_sup hxs)) h

lemma rank_grows (s t : Finset ℕ) (f g : ℕ → ℕ)
    (hst : s ⊆ t) (hfg : ∀ i, f i ≤ g i) (k : ℕ) :
    Nat.findGreatest (fun z => k ≤ (s.filter fun i => z ≤ f i).card) (s.sup f) ≤
      Nat.findGreatest (fun z => k ≤ (t.filter fun i => z ≤ g i).card) (t.sup g) := by
  apply Nat.findGreatest_mono
  · intro z h
    refine h.trans (card_le_card ?_)
    intro i hi
    obtain ⟨him,hle⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hst him,hle.trans (hfg i)⟩
  · exact Finset.sup_le fun i hi => (hfg i).trans (le_sup (hst hi))

/-- At most two sources with frequency at least x. If one is strictly above x
and another is at x, the second rank is exactly x. -/
lemma runner (s : Finset ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : 0 < x)
    (few : (s.filter fun y => x ≤ f y).card < 3)
    (above : 0 < (s.filter fun y => x < f y).card)
    (equal : 0 < (s.filter fun y => f y = x).card) :
    x = Nat.findGreatest (fun z => 2 ≤ (s.filter fun y => z ≤ f y).card) (s.sup f) := by
  have size : (s.filter fun y => x < f y).card + (s.filter fun y => f y = x).card =
      (s.filter fun y => x ≤ f y).card := by
    have hd : Disjoint (s.filter fun y => x < f y) (s.filter fun y => f y = x) := by
      refine disjoint_left.mpr fun y hy hz => ?_
      exact (ne_of_gt (mem_filter.mp hy).2) (mem_filter.mp hz).2
    rw [← card_union_of_disjoint hd]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
    omega
  apply le_antisymm
  · exact (rank_iff s f (by decide : 0 < 2) hx).mpr (by omega)
  · by_contra! hi
    have := (rank_iff s f (by decide : 0 < 2) (Nat.succ_pos x)).mp hi
    change 2 ≤ (s.filter fun y => x < f y).card at this
    omega

-- The block formula and the count budget adapted from the Rank notes.
-- uses note #2526886
lemma block_count (a l : List ℕ) (x : ℕ) (hl : l.Nodup) :
    (l.flatMap (fun y => [y, a.count y])).count x =
      (if x ∈ l then 1 else 0) + (l.toFinset.filter fun y => a.count y = x).card := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hl
    have hmem : y ∉ l.toFinset.filter (fun z => a.count z = x) := by simp [hy]
    rw [List.flatMap_cons, List.count_append, ih hl, List.toFinset_cons,
        Finset.filter_insert]
    simp only [List.mem_cons, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases h : y = x
    · subst y
      simp [hy]
      split <;> simp_all
      omega
    · by_cases he : a.count y = x
      · simp [h, Ne.symm h, he, hmem, Finset.card_insert_of_notMem]
        omega
      · simp [h, Ne.symm h, he]
lemma clean (l : List ℕ) : l.eraseDups.Nodup := by
  have loop (q r : List ℕ) (hr : r.Nodup) :
      (List.eraseDupsBy.loop (· == ·) q r).Nodup := by
    induction q generalizing r with
    | nil => simpa [List.eraseDupsBy.loop]
    | cons a q ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ hr
      · next h =>
        apply ih
        refine List.nodup_cons.mpr ⟨?_, hr⟩
        intro ha
        have hx : r.any (a == ·) = true := List.any_eq_true.mpr ⟨a,ha,by simp⟩
        simp_all
  exact loop l [] (by simp)

/-- If d+1 is omitted, then the record must become the runner-up d
stages later unless at least three counters have reached its height. -/
theorem obstruction (d : ℕ) (hd : 0 < d) (absent : ∀ i, d+1 ∉ stage i) :
  let S (n : ℕ) := (stage (n+2)).toFinset
  let C (n x : ℕ) := (stage (n+2)).count x
  let A (n : ℕ) := (S n).sup (C n)
  let B (n : ℕ) := Nat.findGreatest
    (fun z => 2 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
  let D (n : ℕ) := Nat.findGreatest
    (fun z => 3 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
  StrictMono A ∧ Monotone D ∧ ∀ n, A n ≠ B (n+d) → A n ≤ D (n+d) := by
  let C (t x : ℕ) := (stage t).count x
  let S (t : ℕ) := (stage t).toFinset
  let hits (t x : ℕ) := (S t).filter fun y => C t y = x
  let high (t x : ℕ) := (S t).filter fun y => x < C t y
  have memS {t x : ℕ} : x ∈ S t ↔ 0 < C t x := by
    simp [S, C, List.count_pos_iff]
  have recurrence (t x : ℕ) :
      C (t+1) x = C t x + (if x ∈ S t then 1 else 0) + (hits t x).card := by
    dsimp only [C]
    rw [stage, List.count_append, nextSegment, block_count _ _ _ (clean _)]
    have he : (stage t).eraseDups.toFinset = (stage t).toFinset := by ext; simp
    simp [hits, S, C, he, add_assoc]
  have monotone_C (x : ℕ) : Monotone (fun t => C t x) :=
    monotone_nat_of_le_succ fun t => by
      change C t x ≤ C (t+1) x
      rw [recurrence]
      omega
  have survive {x a b : ℕ} (h : x ∈ S a) (hle : a ≤ b) : x ∈ S b :=
    memS.mpr ((memS.mp h).trans_le (monotone_C x hle))
  have grows {x t : ℕ} (h : x ∈ S t) : C t x < C (t+1) x := by
    rw [recurrence, if_pos h]
    omega
  have counts_are_labels {x t : ℕ} (h : x ∈ S t) : C t x ∈ S (t+1) := by
    apply memS.mpr
    have hm : x ∈ hits t (C t x) := Finset.mem_filter.mpr ⟨h, rfl⟩
    have := Finset.card_pos.mpr ⟨x, hm⟩
    rw [recurrence]
    omega

  have capacity (t x : ℕ) :
      (high t x).card + (hits t x).card ≤ (high (t+1) x).card := by
    have hs : high t x ∪ hits t x ⊆ high (t+1) x := by
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨survive hm (by omega), hc.trans (grows hm)⟩
      · obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨survive hm (by omega), hc ▸ grows hm⟩
    have hd : Disjoint (high t x) (hits t x) := by
      refine Finset.disjoint_left.mpr fun y hy hz => ?_
      have h := (Finset.mem_filter.mp hy).2
      have e := (Finset.mem_filter.mp hz).2
      omega
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card hs
  have upper {t x : ℕ} (hx : x ∉ S t) (d : ℕ) :
      C (t+1+d) x + (high t x).card ≤ d + (high (t+1+d) x).card := by
    induction d with
    | zero =>
      have hx0 : C t x = 0 := by simpa [memS] using hx
      have := capacity t x
      rw [Nat.add_zero, recurrence, if_neg hx, hx0]
      omega
    | succ d ih =>
      have := capacity (t+1+d) x
      rw [← Nat.add_assoc, recurrence]
      split <;> omega
  -- uses note #2526905
  have strict_counts {x s : ℕ} (hb : x ∈ S s) :
      StrictMono (fun i => C (s+i) x) := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact grows (survive hb (Nat.le_add_right s i))
  have age {x s : ℕ} (hb : x ∈ S s) (i : ℕ) : i+1 ≤ C (s+i) x := by
    induction i with
    | zero => simpa only [Nat.add_zero, Nat.zero_add] using (show 1 ≤ C s x from memS.mp hb)
    | succ i ih =>
      have hi : C (s+i) x < C (s+(i+1)) x :=
        strict_counts hb (Nat.lt_succ_self i)
      omega


  -- uses note #2527658
  let M (t : ℕ) := (S t).sup (C t)
  have M_attained (t : ℕ) : ∃ x ∈ S t, M t = C t x := by
    exact exists_mem_eq_sup _ ⟨2, survive (a := 0) (by simp [S,stage]) (Nat.zero_le t)⟩ _
  have le_M {t x : ℕ} (h : x ∈ S t) : C t x ≤ M t := le_sup h
  have step_M (t : ℕ) : M t < M (t+1) := by
    obtain ⟨x,h,e⟩ := M_attained t
    rw [e]
    exact (grows h).trans_le (le_M (survive h (by omega)))
  have M_pos (t : ℕ) : t < M t := by
    induction t with
    | zero => exact (show M 0 = 1 by simp [M,S,C,stage]).symm ▸ Nat.zero_lt_one
    | succ t ih => have := step_M t; omega
  have fresh_exists {t x : ℕ} (hx : x ∉ S t) (hx' : x ∈ S (t+1)) :
      ∃ y ∈ S t, C t y = x := by
    have hz : C t x = 0 := by simpa [memS] using hx
    have h := memS.mp hx'
    rw [recurrence, hz, if_neg hx, Nat.zero_add] at h
    obtain ⟨y,hy⟩ := card_pos.mp h
    exact ⟨y, mem_filter.mp hy⟩
  have label_bound {t x : ℕ} (h : x ∈ S t) : 0 < x ∧ (x = 2 ∨ x < M t) := by
    induction t with
    | zero =>
      have : x = 2 := by simpa [S,stage] using h
      omega
    | succ t ih =>
      have := step_M t
      by_cases ho : x ∈ S t
      · have := ih ho
        omega
      obtain ⟨y,hy,rfl⟩ := fresh_exists ho h
      exact ⟨memS.mp hy, Or.inr ((le_M hy).trans_lt this)⟩
  have lt_M {t x : ℕ} (ht : 2 ≤ t) (hx : x ∈ S t) : x < M t := by
    have := M_pos t
    have := label_bound hx
    omega
  have M_new (t : ℕ) : M t ∈ S (t+1) := by
    obtain ⟨x,h,e⟩ := M_attained t
    rw [e]
    exact counts_are_labels h
  have M_not {t : ℕ} (ht : 2 ≤ t) : M t ∉ S t :=
    fun h => Nat.lt_irrefl _ (lt_M ht h)

  have miss (t x : ℕ) : C t x ≠ d+1 := by
    intro he
    have hy : x ∈ S t := memS.mpr (by omega)
    have := counts_are_labels hy
    rw [he] at this
    exact absent _ (List.mem_toFinset.mp this)
  refine ⟨?_, ?_, ?_⟩
  · exact fun _ _ hab => (strictMono_nat_of_lt_succ step_M) (Nat.add_lt_add_right hab 2)
  · intro a b hab
    have step : a+2 ≤ b+2 := by omega
    exact rank_grows (S (a+2)) (S (b+2)) (C (a+2)) (C (b+2))
      (fun _ h => survive h step) (fun i => monotone_C i step) 3
  intro n hne
  let t := n+2
  let x := M t
  have hx : 0 < x := (Nat.zero_le t).trans_lt (M_pos t)
  have hx0 : x ∉ S t := M_not (by omega)
  have hx1 : x ∈ S (t+1) := M_new t
  change x ≠ Nat.findGreatest
    (fun z => 2 ≤ ((S (n+d+2)).filter fun y => z ≤ C (n+d+2) y).card) (M (n+d+2)) at hne
  change x ≤ Nat.findGreatest
    (fun z => 3 ≤ ((S (n+d+2)).filter fun y => z ≤ C (n+d+2) y).card) (M (n+d+2))
  rw [show n+d+2 = t+d by omega] at hne ⊢
  apply (rank_iff (S (t+d)) (C (t+d)) (by decide : 0 < 3) hx).mpr
  by_contra! few
  have bound : (high (t+d) x).card < 3 :=
    lt_of_le_of_lt (card_le_card (by
      intro y hy
      obtain ⟨hy, hlt⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy, hlt.le⟩)) few
  have hi : C (t+d) x ≤ d+1 := by
    have hu := upper hx0 (d-1)
    rw [show t+1+(d-1) = t+d by omega] at hu
    omega
  have lo : d ≤ C (t+d) x := by
    have hl := age hx1 (d-1)
    rw [show t+1+(d-1) = t+d by omega] at hl
    omega
  have eq : C (t+d) x = d := by have := miss (t+d) x; omega
  have above : 0 < (high (t+d) x).card := by
    obtain ⟨y,hy,he⟩ := M_attained t
    have gt : x < C (t+d) y := by
      change M t < C (t+d) y
      rw [he]
      exact (grows hy).trans_le (monotone_C y (show t+1 ≤ t+d by omega))
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨survive hy (by omega), gt⟩⟩
  have equal : 0 < (hits (t+d) x).card := by
    have h := miss (t+d+1) x
    rw [recurrence, eq, if_pos (survive hx1 (by omega))] at h
    omega
  exact hne (runner _ _ hx few above equal)

/-- Two different delays cannot both place the same record in second
position while the third stays below it. Thus the gap estimate alone
already suffices to reduce the complement to at most one number. -/
theorem at_most_one (two : H2) {d e : ℕ}
    (hd : ∀ t, d+1 ∉ stage t) (he : ∀ t, e+1 ∉ stage t) : d = e := by
  wlog h : d ≤ e generalizing d e
  · exact (this he hd (by omega)).symm
  by_contra hne
  have dp : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    subst d
    exact hd 1 (by decide)
  have ep : 0 < e := by omega
  let S (n : ℕ) := (stage (n+2)).toFinset
  let C (n x : ℕ) := (stage (n+2)).count x
  let A (n : ℕ) := (S n).sup (C n)
  let B (n : ℕ) := Nat.findGreatest
    (fun z => 2 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
  let D (n : ℕ) := Nat.findGreatest
    (fun z => 3 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
  obtain ⟨asc,mono,first⟩ := obstruction d dp hd
  obtain ⟨_,_,second⟩ := obstruction e ep he
  change StrictMono A at asc
  change ∀ n, A n ≠ B (n+d) → A n ≤ D (n+d) at first
  change ∀ n, A n ≠ B (n+e) → A n ≤ D (n+e) at second
  have bound (n : ℕ) : A n ≤ D (n+e) := by
    by_cases hn : A n = B (n+e)
    · have lt := asc (show n < n+e-d by omega)
      have fe := first (n+e-d)
      rw [show n+e-d+d = n+e by omega] at fe
      exact lt.le.trans (fe (by omega))
    · exact second n hn
  obtain ⟨L,small⟩ := two (2*1*(e+1)) (by positivity)
  let T := max e L
  have many : T ≤ 1 * ((range T).filter fun n => A n ≠ A (n+e)).card := by
    have hlt (n : ℕ) : A n ≠ A (n+e) := (asc (show n < n+e by omega)).ne
    simp [hlt]
  exact (Nat.not_le_of_gt (small T (le_max_right _ _)))
    (density_bound A A D mono e (fun n _ => bound n) 1 T (le_max_left _ _) many)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055174.main := by
  intro one two m hm
  cases m with
  | zero => omega
  | succ d =>
    by_cases hd : d = 0
    · subst d
      exact ⟨1, by decide⟩
    have hd' : 0 < d := by omega
    by_contra! absent
    let S (n : ℕ) := (stage (n+2)).toFinset
    let C (n x : ℕ) := (stage (n+2)).count x
    let A (n : ℕ) := (S n).sup (C n)
    let B (n : ℕ) := Nat.findGreatest
      (fun z => 2 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
    let D (n : ℕ) := Nat.findGreatest
      (fun z => 3 ≤ ((S n).filter fun x => z ≤ C n x).card) (A n)
    obtain ⟨_,mono,fail⟩ := obstruction d hd' absent
    obtain ⟨q,hq,frequent⟩ := one d hd'
    obtain ⟨L,small⟩ := two (2*q*(d+1)) (by positivity)
    obtain ⟨T,hT,many⟩ := frequent (max d L)
    exact (Nat.not_le_of_gt (small T ((le_max_right d L).trans hT)))
      (density_bound A B D mono d fail q T ((le_max_left d L).trans hT) many)
end OMA.R_oeis_a055174_R2
