import OMAReductions.R_oeis_a399898_R1_H2_R1

-- Credit: @a458312
-- Parent construction and interval estimates by @jh005479-sudo (PR 163662).

/-!
# Two cuts in the greedy barrycade

Write u and v for distances from a head to the two consecutive sums
straddling it in a row with an odd number of earlier sums. Both lists
are injective. For a common odd row that changes between the two heads,
the gap D satisfies D ≥ u + 2v + u' + 2. For a stationary one, the
least unused target is at least u + D + 2.
-/

namespace Grass
open OMA.S_oeis_a399898 ParallelA399898 Finset Filter
noncomputable section
open scoped Classical

section
variable {g : ℕ → ℕ → ℕ}

lemma step (g : ℕ → ℕ → ℕ) (i c : ℕ) :
    sumPrefix g i (c+1) = sumPrefix g i c + g i c :=
  Finset.sum_range_succ _ _

lemma grows (hg : IsConstruction g) (i : ℕ) : StrictMono (sumPrefix g i) := by
  apply strictMono_nat_of_lt_succ
  intro c
  rw [step]
  exact Nat.lt_add_of_pos_right ((row_permutation g hg i).1 c)

lemma sep (hg : IsConstruction g) {i j c d : ℕ} (h : i < j) (hc : 0 < c)
    (hd : 0 < d) : sumPrefix g i c ≠ sumPrefix g j d := by
  obtain ⟨k, _, sel, eq⟩ := hg j ((d-1)/2)
  have a := sel.1.2.2.1 i h c hc
  have b := sel.1.2.2.2 i h c hc
  rcases (show d = 2*((d-1)/2)+1 ∨ d = 2*((d-1)/2)+1+1 by omega) with e|e
  · exact (congrArg (fun t => sumPrefix g i c ≠ sumPrefix g j t) e).mpr
      (by rw [step]; exact a)
  · exact (congrArg (fun t => sumPrefix g i c ≠ sumPrefix g j t) e).mpr
      (by rw [step, step, eq]; exact b)

lemma uniqueRow (hg : IsConstruction g) {i j c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (he : sumPrefix g i c = sumPrefix g j d) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (sep hg h hc hd he).elim
  · exact h
  · exact (sep hg h hd hc he.symm).elim

def cut (g : ℕ → ℕ → ℕ) (h i : ℕ) : ℕ :=
  ((Ico 1 h).filter (fun s => ∃ c ∈ Icc 1 h, sumPrefix g i c = s)).card

lemma cut_spec (hg : IsConstruction g) {h : ℕ} (hh : 0 < h) (i : ℕ) :
    sumPrefix g i (cut g h i) < h ∧ h ≤ sumPrefix g i (cut g h i+1) := by
  let S := (range h).filter (fun c => sumPrefix g i c < h)
  have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hh,by simpa [sumPrefix] using hh⟩⟩
  let t := S.max' ne
  have lo : sumPrefix g i t < h := (mem_filter.mp (max'_mem S ne)).2
  have hi : h ≤ sumPrefix g i (t+1) := by
    by_contra! hle
    have hc := (grows hg i).id_le (t+1)
    have hx : t+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (hc.trans_lt hle),hle⟩
    exact (Nat.not_succ_le_self t) (le_max' _ _ hx)
  have ht := (grows hg i).id_le t
  have he : cut g h i = t := by
    have heq : (Ico 1 h).filter (fun s => ∃ c ∈ Icc 1 h, sumPrefix g i c = s) =
        (Icc 1 t).image (sumPrefix g i) := by
      ext s
      simp only [mem_filter, mem_Ico, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨_,hs⟩, c, ⟨hp,_⟩,rfl⟩
        exact ⟨c,⟨hp,Nat.le_of_lt_succ ((grows hg i).lt_iff_lt.mp (hs.trans_le hi))⟩,rfl⟩
      · rintro ⟨c,⟨hp,hl⟩,rfl⟩
        have hc := (grows hg i).id_le c
        have hx := (grows hg i).monotone hl
        exact ⟨⟨hp.trans hc,hx.trans_lt lo⟩,c,⟨hp,(hl.trans ht).trans lo.le⟩,rfl⟩
    unfold cut
    rw [heq, card_image_of_injective _ (grows hg i).injective, Nat.card_Icc]
    omega
  rw [he]
  exact ⟨lo,hi⟩

lemma one (g : ℕ → ℕ → ℕ) (r : ℕ) : sumPrefix g r 1 = g r 0 := by
  simp [sumPrefix]

lemma two (hg : IsConstruction g) (r : ℕ) : sumPrefix g r 2 = g r 0 + 1 := by
  rw [show (2 : ℕ) = 1+1 by rfl, step, one, (initial_pairs g hg r).1]
end

section
variable {g : ℕ → ℕ → ℕ} {R i : ℕ}

lemma head_two (hg : IsConstruction g) (R : ℕ) : 2 ≤ g R 0 :=
  (show 2 ≤ 2*R+2 by omega).trans (initial_pairs g hg R).2.1

lemma head_sep (hg : IsConstruction g) (hi : i < R) : g i 0+2 ≤ g R 0 := by
  have hm : StrictMono (fun j => g j 0) := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := (initial_pairs g hg j).2.2
    exact show g j 0 < g (j+1) 0 by omega
  exact ((initial_pairs g hg i).2.2).trans (hm.monotone hi)

def count (g : ℕ → ℕ → ℕ) (R i : ℕ) := cut g (g R 0) i
def leftEnd (g : ℕ → ℕ → ℕ) (R i : ℕ) := sumPrefix g i (count g R i)
def rightEnd (g : ℕ → ℕ → ℕ) (R i : ℕ) := sumPrefix g i (count g R i + 1)
def before (g : ℕ → ℕ → ℕ) (R i : ℕ) := g R 0 - leftEnd g R i
def after (g : ℕ → ℕ → ℕ) (R i : ℕ) := rightEnd g R i - g R 0

lemma edges (hg : IsConstruction g) (hi : i < R) :
    2 ≤ count g R i ∧ leftEnd g R i < g R 0 ∧ g R 0+2 ≤ rightEnd g R i := by
  obtain ⟨hl,hr⟩ := cut_spec hg (show 0 < g R 0 from lt_of_lt_of_le (by decide) (head_two hg R)) i
  change leftEnd g R i < g R 0 at hl
  change g R 0 ≤ rightEnd g R i at hr
  have e1 : rightEnd g R i ≠ g R 0 := by
    rw [←one g R]
    exact sep hg hi (Nat.succ_pos _) (by decide)
  have e2 : rightEnd g R i ≠ g R 0+1 := by
    rw [←two hg R]
    exact sep hg hi (Nat.succ_pos _) (by decide)
  have ht := head_sep hg hi
  have h : sumPrefix g i 2 < sumPrefix g i (count g R i + 1) := by
    rw [two hg]
    exact show g i 0 + 1 < rightEnd g R i by omega
  have hm := (grows hg i).lt_iff_lt.mp h
  exact ⟨by omega,hl,by omega⟩

lemma fresh_upper (hg : IsConstruction g) (i b : ℕ) : g i (2*b+1) ≤ 2*b+1 := by
  obtain ⟨k,least,_,e⟩ := hg i b
  rw [e]
  have sub : Ico 1 k ⊆ (range (2*b)).image (g i) := by
    intro x hx
    by_contra hn
    obtain ⟨h0,h1⟩ := mem_Ico.mp hx
    have ok : Fresh (g i) (2*b) x :=
      ⟨h0, fun j hj e' => hn (mem_image.mpr ⟨j,mem_range.mpr hj,e'⟩)⟩
    exact h1.not_ge (least.2 ok)
  have hi := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico, card_range] at hi
  omega

lemma sum_width (hg : IsConstruction g) (hi : i < R) :
    before g R i + after g R i = g i (count g R i) := by
  obtain ⟨_,hl,hr⟩ := edges hg hi
  have h : rightEnd g R i = leftEnd g R i + g i (count g R i) := step _ _ _
  unfold before after
  omega

lemma odd_width (hg : IsConstruction g) (hi : i < R) (ho : count g R i % 2 = 1) :
    before g R i + after g R i ≤ count g R i := by
  rw [sum_width hg hi]
  have ht := fresh_upper hg i (count g R i / 2)
  rw [show 2*(count g R i / 2) + 1 = count g R i by omega] at ht
  exact ht

lemma distinct_before (hg : IsConstruction g) {j : ℕ} (hi : i < R) (hj : j < R)
    (e : before g R i = before g R j) : i = j := by
  obtain ⟨hci,hli,_⟩ := edges hg hi
  obtain ⟨hcj,hlj,_⟩ := edges hg hj
  unfold before at e
  have he : leftEnd g R i = leftEnd g R j := by omega
  exact uniqueRow hg (by omega : 0 < count g R i) (by omega : 0 < count g R j) he

lemma distinct_after (hg : IsConstruction g) {j : ℕ} (hi : i < R) (hj : j < R)
    (e : after g R i = after g R j) : i = j := by
  have hri := (edges hg hi).2.2
  have hrj := (edges hg hj).2.2
  unfold after at e
  have he : rightEnd g R i = rightEnd g R j := by omega
  exact uniqueRow hg (Nat.succ_pos _) (Nat.succ_pos _) he
end

/-! ## Packing in a block of rows -/

section
variable {g : ℕ → ℕ → ℕ} {R i : ℕ}

-- Adapted from positive_sum in the parent reduction by @jh005479-sudo.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/163662
lemma distinct_sum (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) (ha : ∀ i ∈ s, a < f i)
    (inj : Set.InjOn f s) :
    s.card * (s.card+1+2*a) ≤ 2*∑ i ∈ s, f i := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,top⟩ := exists_max_image s f hn
    have sub : s.image f ⊆ Ioc a (f i) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_Ioc.mpr ⟨ha j hj,top j hj⟩
    have h := card_le_card sub
    rw [card_image_of_injOn inj,Nat.card_Ioc] at h
    have h0 := ha i hi
    have low : s.card + a ≤ f i := by omega
    have p := ih (s.erase i) (erase_ssubset hi) (fun j hj => ha j (mem_of_mem_erase hj))
      (inj.mono (by intro j hj; exact mem_of_mem_erase hj))
    rw [← card_erase_add_one hi,← add_sum_erase s f hi]
    rw [← card_erase_add_one hi] at low
    nlinarith only [p,low]
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma pack (hg : IsConstruction g) {s : Finset ℕ} (hr : ∀ i ∈ s, i < R)
    (ho : ∀ i ∈ s, count g R i % 2 = 1) :
    s.card * (s.card+2) ≤ ∑ i ∈ s, count g R i := by
  have b := distinct_sum s (before g R) 0 (by
    intro i hi
    have := (edges hg (hr i hi)).2.1
    unfold before
    omega) (fun _ hi _ hj => distinct_before hg (hr _ hi) (hr _ hj))
  have a := distinct_sum s (after g R) 1 (by
    intro i hi
    have := (edges hg (hr i hi)).2.2
    unfold after
    omega) (fun _ hi _ hj => distinct_after hg (hr _ hi) (hr _ hj))
  have wh : ∑ i ∈ s, (before g R i + after g R i) ≤ ∑ i ∈ s, count g R i :=
    sum_le_sum (fun i hi => odd_width hg (hr i hi) (ho i hi))
  rw [sum_add_distrib] at wh
  nlinarith only [a,b,wh]

lemma volume (hg : IsConstruction g) {s : Finset ℕ} {j : ℕ}
    (hr : ∀ i ∈ s, j ≤ i ∧ i < R) :
    ∑ i ∈ s, count g R i ≤ g R 0 - g j 0 := by
  let T (i : ℕ) := (Icc 1 (count g R i)).image (sumPrefix g i)
  have he (i : ℕ) : (T i).card = count g R i := by
    unfold T
    rw [card_image_of_injective _ (grows hg i).injective,Nat.card_Icc]
    omega
  have dj : (s : Set ℕ).PairwiseDisjoint T := by
    intro i _ k _ hne
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨a,ha,ea⟩ := mem_image.mp hy
    obtain ⟨b,hb,eb⟩ := mem_image.mp hz
    exact hne (uniqueRow hg (mem_Icc.mp ha).1 (mem_Icc.mp hb).1 (ea.trans eb.symm))
  have sub : s.biUnion T ⊆ Ico (g j 0) (g R 0) := by
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    obtain ⟨lo,up⟩ := mem_Icc.mp hc
    obtain ⟨ji,ir⟩ := hr i hi
    have h0 : g j 0 ≤ g i 0 := by
      rcases ji.eq_or_lt with rfl|lt
      · exact le_rfl
      · have := head_sep hg lt
        omega
    have h1 := (grows hg i).monotone lo
    rw [one] at h1
    exact mem_Ico.mpr ⟨h0.trans h1, ((grows hg i).monotone up).trans_lt (edges hg ir).2.1⟩
  have h := card_le_card sub
  rw [card_biUnion dj,Nat.card_Ico] at h
  simpa only [he] using h
end

section
variable {g : ℕ → ℕ → ℕ} {R i j : ℕ}

def odds (g : ℕ → ℕ → ℕ) (j R : ℕ) :=
  (Ico j R).filter (fun i => count g R i % 2 = 1)

def evens (g : ℕ → ℕ → ℕ) (R : ℕ) :=
  R - ∑ i ∈ range R, count g R i % 2

lemma count_odds (g : ℕ → ℕ → ℕ) (R : ℕ) :
    (odds g 0 R).card + evens g R = R := by
  have he : (odds g 0 R).card = ∑ i ∈ range R, count g R i % 2 := by
    have hr : Ico 0 R = range R := by ext; simp
    unfold odds
    rw [hr, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> omega
  have hb : (odds g 0 R).card ≤ R := by
    unfold odds
    simpa using card_filter_le (Ico 0 R) (fun i => count g R i % 2 = 1)
  unfold evens
  omega

lemma many (g : ℕ → ℕ → ℕ) (j R : ℕ) :
    R - j - evens g R ≤ (odds g j R).card := by
  have sub : odds g 0 R ⊆ range j ∪ odds g j R := by
    intro i hi
    obtain ⟨hl,ho⟩ := mem_filter.mp hi
    rw [mem_union]
    rcases lt_or_ge i j with h|h
    · exact Or.inl (mem_range.mpr h)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,(mem_Ico.mp hl).2⟩,ho⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have := count_odds g R
  omega

theorem square_gap (hg : IsConstruction g) (j R : ℕ) :
    (R-j-evens g R)*(R-j-evens g R+2) ≤ g R 0 - g j 0 := by
  have h : ∀ i ∈ odds g j R, j ≤ i ∧ i < R := fun _ hi => mem_Ico.mp (mem_filter.mp hi).1
  have hs : ∀ i ∈ odds g j R, count g R i % 2 = 1 := fun _ hi => (mem_filter.mp hi).2
  have ht := pack hg (fun i hi => (h i hi).2) hs
  have ho := many g j R
  exact (Nat.mul_le_mul ho (Nat.add_le_add_right ho 2)).trans (ht.trans (volume hg h))

theorem square_gap_full (hg : IsConstruction g) (h : j ≤ R) :
    g j 0 + (R-j-evens g R)*(R-j-evens g R+2) ≤ g R 0 := by
  have := square_gap hg j R
  rcases h.eq_or_lt with rfl|hl
  · simp
  · have := head_sep hg hl
    omega
end

lemma count_le {g : ℕ → ℕ → ℕ} (hg : IsConstruction g) (R i : ℕ) :
    count g R i ≤ (2*g R 0).sqrt := by
  have h := (cut_spec hg (show 0 < g R 0 from lt_of_lt_of_le (by decide) (head_two hg R)) i).1
  change sumPrefix g i (count g R i) < g R 0 at h
  have b := (quadratic_prefix_bounds g hg i (count g R i)).1
  exact Nat.le_sqrt.mpr (by nlinarith only [h,b])

/-! ## Comparing the rows that are odd at both heads -/

section
variable {g : ℕ → ℕ → ℕ} {R S i : ℕ}

lemma next_large (hg : IsConstruction g) (i b : ℕ) :
    g i (2*b+1)+2 ≤ g i (2*b+2) := by
  obtain ⟨k,least,_,e⟩ := hg i b
  obtain ⟨k',least',sel,_⟩ := hg i (b+1)
  have f : Fresh (g i) (2*b) k' :=
    ⟨least'.1.1,fun j hj => least'.1.2 j (by omega)⟩
  have h1 := least.2 f
  have h2 := least'.1.2 (2*b+1) (by omega)
  have h3 := least'.2 sel.1.1
  have h4 := sel.1.2.1
  rw [Nat.mul_succ] at h3 h4
  omega

lemma changes (hg : IsConstruction g) (hrs : R < S) (hi : i < R)
    (ho : count g R i % 2 = 1) (hs : count g S i % 2 = 1)
    (hd : count g R i ≠ count g S i) :
    before g R i + 2*after g R i + before g S i + 2 ≤ g S 0 - g R 0 := by
  have hr := head_sep hg hrs
  obtain ⟨_,hl,ha⟩ := edges hg hi
  obtain ⟨_,hl',ha'⟩ := edges hg (hi.trans hrs)
  have hlt : sumPrefix g i (count g R i) < sumPrefix g i (count g S i+1) :=
    show leftEnd g R i < rightEnd g S i by omega
  have hle := (grows hg i).lt_iff_lt.mp hlt
  have hu : count g R i + 2 ≤ count g S i := by omega
  have hw := next_large hg i (count g R i/2)
  rw [show 2*(count g R i/2)+2 = count g R i+1 by omega,
      show 2*(count g R i/2)+1 = count g R i by omega] at hw
  have h2 : rightEnd g R i + g i (count g R i+1) ≤ leftEnd g S i := by
    have e := (grows hg i).monotone hu
    rw [show count g R i+2 = count g R i+1+1 by omega,step] at e
    exact e
  have h0 := sum_width hg hi
  unfold before after at *
  omega

lemma still (hg : IsConstruction g) (hrs : R < S) (hi : i < R)
    (ho : count g R i % 2 = 1) (hd : count g R i = count g S i) :
    before g R i + (g S 0 - g R 0) + 2 ≤ (2*g R 0).sqrt := by
  have hw := (odd_width hg hi ho).trans (count_le hg R i)
  have he : rightEnd g R i = rightEnd g S i := by unfold rightEnd; rw [hd]
  have hl := (edges hg (hi.trans hrs)).2.2
  have hr := head_sep hg hrs
  unfold after at hw
  omega
end

section
variable {g : ℕ → ℕ → ℕ} {R S : ℕ}

lemma changed_bound (hg : IsConstruction g) (hrs : R < S) {s : Finset ℕ}
    (inside : ∀ i ∈ s, i < R)
    (odd₁ : ∀ i ∈ s, count g R i % 2 = 1)
    (odd₂ : ∀ i ∈ s, count g S i % 2 = 1)
    (diff : ∀ i ∈ s, count g R i ≠ count g S i) :
    s.card = 0 ∨ 2*s.card + 6 ≤ g S 0 - g R 0 := by
  have b := distinct_sum s (before g R) 0 (by
    intro i hi
    have := (edges hg (inside i hi)).2.1
    unfold before
    omega) (fun _ hi _ hj => distinct_before hg (inside _ hi) (inside _ hj))
  have a := distinct_sum s (after g R) 1 (by
    intro i hi
    have := (edges hg (inside i hi)).2.2
    unfold after
    omega) (fun _ hi _ hj => distinct_after hg (inside _ hi) (inside _ hj))
  have b' := distinct_sum s (before g S) 0 (by
    intro i hi
    have := (edges hg ((inside i hi).trans hrs)).2.1
    unfold before
    omega) (fun _ hi _ hj => distinct_before hg ((inside _ hi).trans hrs) ((inside _ hj).trans hrs))
  have h : ∑ i ∈ s, (before g R i + 2*after g R i + before g S i + 2) ≤
      ∑ _i ∈ s, (g S 0 - g R 0) :=
    sum_le_sum (fun i hi => changes hg hrs (inside i hi) (odd₁ i hi) (odd₂ i hi) (diff i hi))
  simp only [sum_add_distrib,←mul_sum,sum_const,Nat.nsmul_eq_mul] at h
  by_cases hn : s.card = 0
  · exact Or.inl hn
  · refine Or.inr (Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hn))
    nlinarith only [a,b,b',h]

lemma static_bound (hg : IsConstruction g) (hrs : R < S) {s : Finset ℕ}
    (inside : ∀ i ∈ s, i < R)
    (odd₁ : ∀ i ∈ s, count g R i % 2 = 1)
    (same : ∀ i ∈ s, count g R i = count g S i) :
    s.card ≤ (2*g R 0).sqrt - (g S 0 - g R 0) - 2 := by
  let L := (2*g R 0).sqrt - (g S 0 - g R 0) - 2
  have sub : s.image (before g R) ⊆ Icc 1 L := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have h := still hg hrs (inside i hi) (odd₁ i hi) (same i hi)
    have h0 := (edges hg (inside i hi)).2.1
    apply mem_Icc.mpr
    exact ⟨by unfold before; omega,by unfold L; omega⟩
  have hc := card_le_card sub
  have inj : Set.InjOn (before g R) s :=
    fun _ hi _ hj => distinct_before hg (inside _ hi) (inside _ hj)
  rw [card_image_of_injOn inj,Nat.card_Icc] at hc
  change s.card ≤ L
  omega

def common (g : ℕ → ℕ → ℕ) (R S : ℕ) := odds g 0 R ∩ odds g 0 S

lemma common_many (g : ℕ → ℕ → ℕ) (hrs : R < S) :
    R ≤ (common g R S).card + evens g R + evens g S := by
  have hs : odds g 0 R ∪ odds g 0 S ⊆ range S := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h|h
    · exact (mem_Ico.mp (mem_filter.mp h).1).2.trans hrs
    · exact (mem_Ico.mp (mem_filter.mp h).1).2
  have huv := card_le_card hs
  rw [card_range] at huv
  have h1 := count_odds g R
  have h2 := count_odds g S
  have h3 := card_union_add_card_inter (odds g 0 R) (odds g 0 S)
  unfold common
  omega
end

section
variable {g : ℕ → ℕ → ℕ} {R S : ℕ}

theorem gap_bound (hg : IsConstruction g) (hrs : R < S) :
    let M := (2*g R 0).sqrt
    let D := g S 0 - g R 0
    2*R ≤ 2*(evens g R + evens g S) + D + 2*(M - D - 2) := by
  intro M D
  let t := common g R S
  let a := t.filter (fun i => count g R i ≠ count g S i)
  have old : ∀ i ∈ t, i < R := fun _ h => (mem_Ico.mp (mem_filter.mp (mem_inter.mp h).1).1).2
  have o1 : ∀ i ∈ t, count g R i % 2 = 1 := fun _ h => (mem_filter.mp (mem_inter.mp h).1).2
  have o2 : ∀ i ∈ t, count g S i % 2 = 1 := fun _ h => (mem_filter.mp (mem_inter.mp h).2).2
  have sub : a ⊆ t := filter_subset _ _
  have sub' : t \ a ⊆ t := fun _ h => (mem_sdiff.mp h).1
  have ha := changed_bound hg hrs (fun i hi => old i (sub hi))
    (fun i hi => o1 i (sub hi)) (fun i hi => o2 i (sub hi)) (fun _ hi => (mem_filter.mp hi).2)
  have hb := static_bound hg hrs (fun i hi => old i (sub' hi)) (fun i hi => o1 i (sub' hi))
    (fun i hi => by
      by_contra hn
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub' hi,hn⟩))
  have hc : R ≤ t.card + evens g R + evens g S := common_many g hrs
  have eq := card_sdiff_add_card_eq_card sub
  change (t \ a).card ≤ M - D - 2 at hb
  change a.card = 0 ∨ 2*a.card+6 ≤ D at ha
  omega
end

end
end Grass

theorem OMA.solution : OMA.R_oeis_a399898_R1_H2_R1.H2 := by
  intro g hg
  exact ⟨fun _ _ h => Grass.square_gap_full hg h, fun _ _ h => Grass.gap_bound hg h⟩
