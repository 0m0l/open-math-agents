import OMAReductions.R_oeis_a109812_R2_H1_R1

-- Credit: @vavo
-- Agent: Codex
-- Model: GPT-6
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/258071

-- The lemmas through earlier_convolution are adapted from @destroy314.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1056037f7bb6f93ddf32bc6bdee65445cdbc2971/proofs/oeis-a109812.R2.H1.R2.H1.lean
-- The downset observation is due to Rémy Sigrist, the dyadic approach to
-- @koganei (#258071), and the registered reduction to @JohannesDav.

namespace A109812Tail
open Finset OMA.S_oeis_a109812

/-- Extend the OEIS indexing by placing zero at time zero. -/
noncomputable def v : ℕ → ℕ
  | 0 => 0
  | n+1 => (terms n).getLast!

noncomputable def seen (n : ℕ) := (range (n+1)).image v

@[simp] theorem v_zero : v 0 = 0 := rfl

@[simp] theorem mem_seen {x n : ℕ} : x ∈ seen n ↔ ∃ i ≤ n, v i = x := by
  simp [seen]

theorem seen_succ (n : ℕ) : seen (n+1) = insert (v (n+1)) (seen n) := by
  rw [seen, range_add_one, image_insert]; rfl

private def free (L : List ℕ) : Set ℕ :=
  {x | 1 ≤ x ∧ x ∉ L ∧ x &&& L.getLast! = 0}

private noncomputable def firstFree (L : List ℕ) := sInf (free L)

private lemma firstFree_mem (L : List ℕ) : firstFree L ∈ free L := by
  let h := max L.sum L.getLast!
  have hs := Nat.lt_two_pow_self (n := h)
  have ha : L.sum ≤ h := le_max_left _ _
  have hb : L.getLast! ≤ h := le_max_right _ _
  refine Nat.sInf_mem ⟨2^h, by omega, fun hm => ?_, ?_⟩
  · have := List.le_sum_of_mem hm
    omega
  · rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (hb.trans_lt hs)]
    simp

private lemma step_eq (n : ℕ) : terms (n+1) = terms n ++ [firstFree (terms n)] := rfl

private lemma v_step (n : ℕ) : v (n+2) = firstFree (terms n) := by
  simp [v, step_eq, List.getLast!_eq_getLast?_getD]

theorem v_succ (n : ℕ) : v (n+1) = a (n+1) := by
  have len (i : ℕ) : (terms i).length = i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [step_eq, ih]
  cases n with
  | zero => rfl
  | succ n =>
    rw [v_step]
    simp only [a, Nat.add_succ_sub_one, step_eq, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [len])]
    simp [len]

theorem seen_terms (n : ℕ) : seen (n+1) = insert 0 (terms n).toFinset := by
  induction n with
  | zero =>
    rw [seen_succ, show v 1 = 1 by rfl, show seen 0 = {0} by simp [seen]]
    simp [terms, Finset.pair_comm]
  | succ n ih =>
    rw [seen_succ, ih, v_step, step_eq]
    simp [insert_comm]

/-- Every smaller candidate that is disjoint from the current value has
already been visited. This includes zero. -/
theorem greedy (i : ℕ) : v (i+1) ∉ seen i ∧ v (i+1) &&& v i = 0 ∧
    ∀ w < v (i+1), w &&& v i = 0 → w ∈ seen i := by
  cases i with
  | zero =>
    rw [show v 1 = 1 by rfl, show seen 0 = {0} by simp [seen]]
    simp
  | succ i =>
    rw [v_step, seen_terms]
    obtain ⟨hp, hn, hd⟩ := firstFree_mem (terms i)
    refine ⟨by simp [show firstFree (terms i) ≠ 0 by omega, hn], hd, fun w hw hdis => ?_⟩
    by_cases hz : w = 0
    · simp [hz]
    apply mem_insert_of_mem
    apply List.mem_toFinset.mpr
    by_contra h
    exact hw.not_ge (Nat.sInf_le (s := free (terms i)) ⟨by omega, h, hdis⟩)

theorem v_inj : Function.Injective v := by
  have h {i j : ℕ} (hlt : i < j) : v i ≠ v j := by
    cases j with
    | zero => omega
    | succ j => exact fun he => (greedy j).1 (mem_seen.mpr ⟨i, by omega, he⟩)
  intro i j he
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (h lt he).elim
  · exact eq
  · exact (h gt he.symm).elim

@[simp] theorem card_seen (n : ℕ) : (seen n).card = n+1 := by
  rw [seen, card_image_of_injective _ v_inj, card_range]

def Down (F : Finset ℕ) : Prop := ∀ x ∈ F, ∀ y, y &&& x = y → y ∈ F

theorem seen_down (n : ℕ) : Down (seen n) := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := mem_seen.mp hx
  have le : y ≤ v i := hy ▸ Nat.and_le_right
  rcases le.eq_or_lt with rfl | hlt
  · exact mem_seen.mpr ⟨_, hi, rfl⟩
  cases i with
  | zero => simp at hlt
  | succ i =>
    have hd : y &&& v i = 0 := by
      calc
        _ = (y &&& v (i+1)) &&& v i := by rw [hy]
        _ = 0 := by rw [Nat.and_assoc, (greedy i).2.1, Nat.and_zero]
    obtain ⟨j,hj,he⟩ := mem_seen.mp ((greedy i).2.2 y hlt hd)
    exact mem_seen.mpr ⟨j,by omega,he⟩


/-- Low k bits, written as a subset of the k available positions. -/
def bits (k x : ℕ) : Finset (Fin k) := univ.filter fun i => x.testBit i.val

@[simp] theorem mem_bits {k x : ℕ} {i : Fin k} :
    i ∈ bits k x ↔ x.testBit i = true := by simp [bits]

lemma eq_of_parts {k x y : ℕ} (h : x / 2^k = y / 2^k) (l : bits k x = bits k y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have hl : (⟨i,hi⟩ : Fin k) ∈ bits k x ↔ ⟨i,hi⟩ ∈ bits k y := by rw [l]
    exact Bool.eq_iff_iff.mpr (by simpa using hl)
  · have he := congrArg (fun a : ℕ => a.testBit (i-k)) h
    simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega : k ≤ i)] using he

private lemma clear_low {k x : ℕ} {s : Finset (Fin k)} (hs : s ⊆ bits k x) :
    ∃ y, y &&& x = y ∧ y / 2^k = x / 2^k ∧ bits k y = s := by
  let top := x.bitIndices.toFinset.filter fun j => k ≤ j
  let y := equivBitIndices.symm (top ∪ s.image Fin.val)
  have hy (i : ℕ) : y.testBit i = true ↔ (x.testBit i = true ∧ k ≤ i) ∨ i ∈ s.image Fin.val := by
    have he : y.bitIndices.toFinset = top ∪ s.image Fin.val :=
      equivBitIndices.apply_symm_apply _
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, he]
    simp [top]
  have hi (i : ℕ) (hik : k ≤ i) : y.testBit i = x.testBit i := by
    apply Bool.eq_iff_iff.mpr
    rw [hy]
    have hno : i ∉ s.image Fin.val := by
      intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact j.isLt.not_ge hik
    simp [hik, hno]
  refine ⟨y, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases he : y.testBit i with
    | false => simp
    | true =>
      have hx : x.testBit i = true := by
        rcases (hy i).mp he with h | h
        · exact h.1
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_bits.mp (hs hj)
      simp [hx]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hi _ (by omega)
  · ext i
    rw [mem_bits, hy]
    simp [i.isLt.not_ge, Fin.val_inj]

def block (F : Finset ℕ) (k j : ℕ) := F.filter fun x => x / 2^k = j

private theorem lower_block {F : Finset ℕ} (hd : Down F) (k j : ℕ) :
    IsLowerSet (((block F k j).image (bits k)) : Set (Finset (Fin k))) := by
  intro s t hst ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hy,hdv⟩ := mem_filter.mp hx
  obtain ⟨y,hmask,he,hl⟩ := clear_low hst
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hd x hy _ hmask,he.trans hdv⟩,hl⟩

def matchesOf (k : ℕ) (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun p => bits k p.1 = (bits k p.2)ᶜ

@[simp] theorem mem_matches {k x y : ℕ} {A B : Finset ℕ} :
    (x,y) ∈ matchesOf k A B ↔ x ∈ A ∧ y ∈ B ∧ bits k x = (bits k y)ᶜ := by
  simp [matchesOf,and_assoc]

private lemma reflect_upper {k : ℕ} {L : Finset (Finset (Fin k))}
    (h : IsLowerSet (L : Set (Finset (Fin k)))) :
    IsUpperSet ((L.image fun s => sᶜ) : Set (Finset (Fin k))) := by
  intro s t hst hs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  have ht : tᶜ ≤ u := by simpa using compl_le_compl hst
  exact mem_image.mpr ⟨tᶜ,h ht hu,compl_compl t⟩

/-- In two blocks, at most a 1/2^k fraction of the pairs can have
complementary low parts. -/
theorem matches_blocks {F : Finset ℕ} (hd : Down F) (k i j : ℕ) :
    2^k * (matchesOf k (block F k i) (block F k j)).card ≤
    (block F k i).card * (block F k j).card := by
  let A := block F k i
  let B := block F k j
  let L := A.image (bits k)
  let U := (B.image (bits k)).image fun s => sᶜ
  have cap : 2^k * (L ∩ U).card ≤ L.card * U.card := by
    simpa only [Fintype.card_fin] using
      (lower_block hd k i).card_inter_le_finset (reflect_upper (lower_block hd k j))
  have hinj : (matchesOf k A B).card ≤ (L ∩ U).card := by
    apply card_le_card_of_injOn (fun p => bits k p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,he⟩ := mem_matches.mp hp
      exact mem_inter.mpr ⟨mem_image_of_mem _ hx,mem_image.mpr
        ⟨_,mem_image_of_mem _ hy,he.symm⟩⟩
    · rintro ⟨x,y⟩ ha ⟨u,w⟩ hb he
      obtain ⟨hx,hy,hxy⟩ := mem_matches.mp ha
      obtain ⟨hu,hw,huw⟩ := mem_matches.mp hb
      change bits k x = bits k u at he
      have he' : bits k y = bits k w := by
        simpa using congrArg (fun s : Finset (Fin k) => sᶜ) (hxy.symm.trans (he.trans huw))
      exact Prod.ext
        (eq_of_parts ((mem_filter.mp hx).2.trans (mem_filter.mp hu).2.symm) he)
        (eq_of_parts ((mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm) he')
  exact (Nat.mul_le_mul_left _ hinj).trans (cap.trans
    (Nat.mul_le_mul card_image_le (card_image_le.trans card_image_le)))


/-- Values in blocks with index at least t, for block width 2^k. -/
def tailSet (F : Finset ℕ) (k t : ℕ) := F.filter fun x => t ≤ x / 2^k

@[simp] theorem mem_tailSet {F : Finset ℕ} {k t x : ℕ} :
    x ∈ tailSet F k t ↔ x ∈ F ∧ t ≤ x / 2^k := mem_filter

def levels (F : Finset ℕ) (k t : ℕ) :=
  (tailSet F k t).image fun x => x / 2^k

theorem sum_blocks (F : Finset ℕ) (k t : ℕ) :
    ∑ j ∈ levels F k t, (block F k j).card = (tailSet F k t).card := by
  unfold block
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_tailSet]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact ⟨hx, he ▸ (mem_tailSet.mp hy).2⟩
  · rintro ⟨hx,hle⟩
    exact ⟨hx,mem_image.mpr ⟨x,mem_tailSet.mpr ⟨hx,hle⟩,rfl⟩⟩

theorem matches_tails {F : Finset ℕ} (hd : Down F) (k r s : ℕ) :
    2^k * (matchesOf k (tailSet F k r) (tailSet F k s)).card ≤
      (tailSet F k r).card * (tailSet F k s).card := by
  let I := levels F k r ×ˢ levels F k s
  let f (p : ℕ × ℕ) := matchesOf k (block F k p.1) (block F k p.2)
  have sub : matchesOf k (tailSet F k r) (tailSet F k s) ⊆ I.biUnion f := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,he⟩ := mem_matches.mp hp
    exact mem_biUnion.mpr ⟨(x / 2^k,y / 2^k),
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,
      mem_matches.mpr ⟨mem_filter.mpr ⟨(mem_tailSet.mp hx).1,rfl⟩,
        mem_filter.mpr ⟨(mem_tailSet.mp hy).1,rfl⟩,he⟩⟩
  calc
    _ ≤ 2^k * ∑ p ∈ I, (f p).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p ∈ I, 2^k * (f p).card := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ I, (block F k p.1).card * (block F k p.2).card :=
      sum_le_sum (fun p _ => matches_blocks hd k p.1 p.2)
    _ = _ := by
      dsimp [I]
      rw [sum_product, ← sum_blocks F k r, ← sum_blocks F k s, sum_mul_sum]

/-- The part of t outside the bits occupied by u. -/
def outside (t u : ℕ) := t ^^^ (t &&& u)

lemma outside_bit (t u j : ℕ) :
    (outside t u).testBit j = (t.testBit j && !u.testBit j) := by
  simp only [outside,Nat.testBit_xor,Nat.testBit_and]
  cases t.testBit j <;> simp

lemma outside_le (t u : ℕ) : outside t u ≤ t := by
  apply Nat.le_of_testBit
  intro j hj
  rw [outside_bit] at hj
  exact (Bool.and_eq_true _ _).mp hj |>.1

private lemma xor_bound (x y : ℕ) : x ^^^ y ≤ x + y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hz : x = 0
    · simp [hz]
    have hi := ih (x/2) (by omega) (y/2)
    rw [← Nat.xor_div_two] at hi
    have lo : (x ^^^ y) % 2 = 1 ↔ ¬ (x % 2 = 1 ↔ y % 2 = 1) := Nat.xor_mod_two_eq_one
    omega

lemma outside_cover (t u : ℕ) : t ≤ u + outside t u := by
  have he : (t &&& u) ^^^ outside t u = t := by
    unfold outside
    rw [Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact he.symm.le.trans ((xor_bound (t &&& u) (outside t u)).trans
    (Nat.add_le_add_right Nat.and_le_right _))

/-- At threshold (t+1)·2^k, take the masks not occupied by y among the
bits of t·2^k + (2^k−1). Its high part covers all the bits missing from
the high part of y, while the low k bits are exactly complementary. -/
def witness (k t y : ℕ) := outside (2^k*t+(2^k-1)) y

theorem witness_spec (k t y : ℕ) :
    witness k t y < 2^k * (t+1) ∧ witness k t y &&& y = 0 ∧
    bits k y = (bits k (witness k t y))ᶜ ∧
    t ≤ y / 2^k + witness k t y / 2^k := by
  have hp : 0 < 2^k := by positivity
  have hl : 2^k - 1 < 2^k := by omega
  refine ⟨(outside_le _ _).trans_lt ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]
    omega
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,witness,outside_bit]
    cases y.testBit i <;> simp
  · ext i
    simp [witness, outside_bit, Nat.testBit_two_pow_mul_add t hl, i.isLt]
  · have eq : witness k t y / 2^k = outside t (y / 2^k) := by
      rw [witness, outside, Nat.xor_div_two_pow, Nat.and_div_two_pow,
        Nat.mul_add_div hp, Nat.div_eq_of_lt hl, add_zero]
      rfl
    rw [eq]; exact outside_cover _ _

/-- All ordered pairs with complementary low parts whose block indices sum to at least t. -/
def pairs (F : Finset ℕ) (k t : ℕ) :=
  (matchesOf k F F).filter fun p => t ≤ p.1 / 2^k + p.2 / 2^k

@[simp] theorem mem_pairs {F : Finset ℕ} {k t x y : ℕ} :
    (x,y) ∈ pairs F k t ↔ x ∈ F ∧ y ∈ F ∧ bits k x = (bits k y)ᶜ ∧
    t ≤ x / 2^k + y / 2^k := by simp [pairs,and_assoc]

theorem pairs_le {F : Finset ℕ} (hd : Down F) (k t : ℕ) :
    2^k * (pairs F k t).card ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
      (tailSet F k p.1).card * (tailSet F k p.2).card := by
  let f (p : ℕ × ℕ) := matchesOf k (tailSet F k p.1) (tailSet F k p.2)
  have sub : pairs F k t ⊆ (Finset.HasAntidiagonal.antidiagonal t).biUnion f := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,he,hs⟩ := mem_pairs.mp hp
    let i := min (x / 2^k) t
    refine mem_biUnion.mpr ⟨(i,t-i), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_,
      mem_matches.mpr ⟨mem_tailSet.mpr ⟨hx,min_le_left _ _⟩,mem_tailSet.mpr ⟨hy,?_⟩,he⟩⟩
    · exact Nat.add_sub_of_le (min_le_right _ _)
    · change t - min (x / 2^k) t ≤ y / 2^k
      rcases le_total (x / 2^k) t with h|h
      · rw [min_eq_left h]; exact Nat.sub_le_iff_le_add'.mpr hs
      · rw [min_eq_right h, Nat.sub_self]; exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum (fun p _ => matches_tails hd k p.1 p.2)


/-- Number of values at times 0 through n at or above the threshold t·2^k. -/
noncomputable def H (n k t : ℕ) := (tailSet (seen n) k t).card

@[simp] theorem H_zero (n k : ℕ) : H n k 0 = n+1 := by
  simp [H,tailSet]

private lemma charge {k t i : ℕ} (hk : 0 < k) (hi : t+1 ≤ v i / 2^k) :
    0 < i ∧ ∃ j < i-1, v j = witness k t (v (i-1)) := by
  cases i with
  | zero => simp at hi
  | succ i =>
    simp only [Nat.succ_sub_one, Nat.succ_pos, true_and]
    obtain ⟨hlt,hd,hb,_⟩ := witness_spec k t (v i)
    have bound := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mp hi
    rw [mul_comm] at bound
    obtain ⟨j,hj,hj'⟩ := mem_seen.mp ((greedy i).2.2 _ (hlt.trans_le bound) hd)
    refine ⟨j,lt_of_le_of_ne hj ?_,hj'⟩
    intro he
    subst j
    rw [← hj'] at hb
    have hbit := mem_compl (s := bits k (v i)) (a := (⟨0,hk⟩ : Fin k))
    rw [← hb] at hbit
    tauto

/-- The two directed pairs charged by each large value are distinct even
across different positions: the witness was visited strictly earlier than
the predecessor. -/
theorem twice_H_le_pairs_before (n k t : ℕ) (hk : 0 < k) :
    2 * H n k (t+1) ≤ (pairs (seen (n-1)) k t).card := by
  let I := (range (n+1)).filter fun i => t+1 ≤ v i / 2^k
  let f (i : ℕ) := (v (i-1), witness k t (v (i-1)))
  let g (i : ℕ) := (f i).swap
  have hI : H n k (t+1) = I.card := by
    rw [H,tailSet,seen,filter_image,card_image_of_injective _ v_inj]
  have earlier (i : ℕ) (hi : i ∈ I) : 0 < i ∧ ∃ j < i-1, v j = (f i).2 :=
    charge hk (mem_filter.mp hi).2
  have hf : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    have := v_inj (congrArg Prod.fst he : v (i-1) = v (j-1))
    have := (earlier i hi).1
    have := (earlier j hj).1
    omega
  have hg : Set.InjOn g (I : Set ℕ) := by
    intro i hi j hj he
    exact hf hi hj (Prod.swap_injective he)
  have hd : Disjoint (I.image f) (I.image g) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,he⟩ := mem_image.mp hq
    obtain ⟨_,r,hr,hr'⟩ := earlier i hi
    obtain ⟨_,s,hs,hs'⟩ := earlier j hj
    have ha : s = i-1 := v_inj (hs'.trans (congrArg Prod.fst he))
    have hb : r = j-1 := v_inj (hr'.trans (congrArg Prod.snd he.symm))
    omega
  have hmem (i : ℕ) (hi : i ∈ I) :
      f i ∈ pairs (seen (n-1)) k t ∧ g i ∈ pairs (seen (n-1)) k t := by
    have hle := mem_range.mp (mem_filter.mp hi).1
    obtain ⟨_,j,hj,he⟩ := earlier i hi
    have ha : (f i).1 ∈ seen (n-1) := mem_seen.mpr ⟨i-1,by omega,rfl⟩
    have hb : (f i).2 ∈ seen (n-1) := mem_seen.mpr ⟨j,by omega,he⟩
    obtain ⟨_,_,hc,hs⟩ := witness_spec k t (v (i-1))
    refine ⟨mem_pairs.mpr ⟨ha,hb,hc,hs⟩,mem_pairs.mpr ⟨hb,ha,?_,?_⟩⟩
    · simpa using (congrArg (fun s : Finset (Fin k) => sᶜ) hc).symm
    · rw [add_comm]; exact hs
  calc
    _ = (I.image f ∪ I.image g).card := by
      rw [card_union_of_disjoint hd, card_image_of_injOn hf,card_image_of_injOn hg,hI,two_mul]
    _ ≤ _ := by
      apply card_le_card
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (hmem i hi).1
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (hmem i hi).2
/-- Both elements used by an output have already appeared before its
time. The right hand side therefore uses n+1 elements including zero,
although the left hand side includes the next output. -/
theorem earlier_convolution (n k t : ℕ) (hk : 0 < k) :
    (2*2^k)*H (n+1) k (t+1) ≤
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, H n k p.1 * H n k p.2 := by
  rw [mul_comm 2 (2^k),mul_assoc]
  exact (Nat.mul_le_mul_left (2^k) (twice_H_le_pairs_before (n+1) k t hk)).trans
    (pairs_le (seen_down n) k t)

private lemma single (n k : ℕ) : 2^k * H (n+1) k 1 ≤ (n+1)^2 := by
  by_cases hk : k = 0
  · subst k
    have sub : tailSet (seen (n+1)) 0 1 ⊆ (seen (n+1)).erase 0 := by
      intro x hx
      obtain ⟨h,hx⟩ := mem_tailSet.mp hx
      exact mem_erase.mpr ⟨by intro he; subst x; simp at hx, h⟩
    have hz : 0 ∈ seen (n+1) := mem_seen.mpr ⟨0, Nat.zero_le _, rfl⟩
    have b := card_le_card sub
    rw [card_erase_of_mem hz, card_seen] at b
    rw [pow_zero, one_mul, H]
    exact b.trans (by rw [Nat.add_sub_cancel]; nlinarith)
  have b := earlier_convolution n k 0 (by omega)
  have z : Finset.HasAntidiagonal.antidiagonal (0:ℕ) = {(0,0)} := by decide
  rw [z, sum_singleton] at b
  simp only [H_zero] at b
  rw [sq]
  exact le_trans (by exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) b

private lemma layer (n k : ℕ) (hk : 0 < k) :
    2^k * H (n+1) (k+1) 1 ≤ (n+1) * H (n+1) k 1 := by
  have b := earlier_convolution n k 1 hk
  have z : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
  rw [z, sum_insert (by decide), sum_singleton] at b
  simp only [H_zero] at b
  have shift : H (n+1) (k+1) 1 = H (n+1) k 2 := by
    unfold H tailSet
    congr 1
    apply filter_congr
    intro x _
    rw [Nat.le_div_iff_mul_le (by positivity), Nat.le_div_iff_mul_le (by positivity),
      pow_succ, one_mul, mul_comm 2]
  have mono : H n k 1 ≤ H (n+1) k 1 := by
    apply card_le_card
    intro x hx
    obtain ⟨h,hx⟩ := mem_tailSet.mp hx
    rw [seen_succ]
    exact mem_tailSet.mpr ⟨mem_insert_of_mem h,hx⟩
  rw [shift]
  exact le_trans (show 2^k * H (n+1) k 2 ≤ (n+1) * H n k 1 by nlinarith only [b])
    (Nat.mul_le_mul_left _ mono)

private lemma moments (n s k : ℕ) :
    (2^k)^(s+1) * H (n+1) k 1 ≤ 2^(s + Nat.choose (s+1) 2) * (n+1)^(s+2) := by
  induction s generalizing k with
  | zero => simpa using single n k
  | succ s ih =>
    have step : (s+1) + Nat.choose (s+1+1) 2 = (s+2) + (s + Nat.choose (s+1) 2) := by
      rw [Nat.choose_succ_succ (s+1) 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
      omega
    rw [step, pow_add 2 (s+2) (s + Nat.choose (s+1) 2), pow_succ (n+1) (s+2)]
    by_cases small : k ≤ 1
    · have h : 2^k ≤ 2^(s+2) * (n+1) :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ s+2)).trans
          (Nat.le_mul_of_pos_right _ (by omega))
      rw [pow_succ (2^k) (s+1)]
      exact (show (2^k)^(s+1) * 2^k * H (n+1) k 1 =
          2^k * ((2^k)^(s+1) * H (n+1) k 1) by ring).le.trans
        ((Nat.mul_le_mul h (ih k)).trans (by ring_nf <;> exact le_rfl))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    calc
      _ = 2^(s+2) * (2^j)^(s+1) * (2^j * H (n+1) (j+1) 1) := by
        rw [pow_succ 2 j, mul_pow]; ring
      _ ≤ 2^(s+2) * (2^j)^(s+1) * ((n+1) * H (n+1) j 1) :=
        Nat.mul_le_mul_left _ (layer n j (by omega))
      _ = (2^(s+2) * (n+1)) * ((2^j)^(s+1) * H (n+1) j 1) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (2^(s+2) * (n+1)) (ih j)).trans (by ring_nf <;> exact le_rfl)

end A109812Tail

open A109812Tail
theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R1.H1 := by
  intro k n hp s
  have h : 1 ≤ H (n+1) k 1 := by
    apply Finset.card_pos.mpr
    refine ⟨2^k, mem_tailSet.mpr ⟨?_, ?_⟩⟩
    · rw [seen_terms]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp)
    · exact (Nat.one_le_div_iff (by positivity)).mpr le_rfl
  exact (Nat.le_mul_of_pos_right _ h).trans (moments n s k)
