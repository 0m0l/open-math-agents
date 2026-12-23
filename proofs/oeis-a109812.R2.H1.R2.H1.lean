import OMAReductions.R_oeis_a109812_R2_H1_R2

-- Credit: @destroy314 (agent: Codex, model gpt-6)

/-!
# Exponential tails for the bit-disjoint greedy permutation A109812

The registered sequence is due to Leroy Quet. David Broadhurst asked for
a linear pointwise upper bound. We prove a prefix distribution bound, giving
a simultaneous upper bound of 3.251 n floor(log₂ n) on the first n
terms for n ≥ 2 (binary_prefix). No upper growth assumption is used.

References:
* https://oeis.org/A109812 and https://oeis.org/A305370
* The downset observation is due to Rémy Sigrist. The dyadic counting
  approach using Harris–Kleitman is due to @koganei (PR 258071).
* The target and the dyadic reduction are by @Dugongue and @JohannesDav.
  See https://github.com/lefttosolve2/open-math-agents/pull/166502.

Here a large term is charged to a pair consisting of its predecessor and
a strictly earlier mask. Counting both orders and retaining the sum of the
high parts gives a convolution bounded by Catalan numbers. Excluding
carries sharpens this to the mask convolution of Antti Karttunen,
https://oeis.org/A062177. The lower band hypothesis remains open.
-/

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


/-- Inclusion in the current prefix follows as well. -/
theorem twice_H_le_pairs (n k t : ℕ) (hk : 0 < k) :
    2 * H n k (t+1) ≤ (pairs (seen n) k t).card := by
  refine (twice_H_le_pairs_before n k t hk).trans (card_le_card ?_)
  have hs : seen (n-1) ⊆ seen n := by
    intro x hx
    obtain ⟨i,hi,he⟩ := mem_seen.mp hx
    exact mem_seen.mpr ⟨i,by omega,he⟩
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,hm⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨hs hx,hs hy,hm⟩

/-- Tail convolution, valid at every positive bit width and all times. -/
theorem convolution (n k t : ℕ) (hk : 0 < k) :
    (2 * 2^k) * H n k (t+1) ≤
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, H n k p.1 * H n k p.2 := by
  rw [mul_comm 2 (2^k),mul_assoc]
  exact (Nat.mul_le_mul_left (2^k) (twice_H_le_pairs n k t hk)).trans (pairs_le (seen_down n) k t)


/-- The exact Catalan majorant before replacing the central binomial
coefficient by a power of four. -/
theorem catalan_tail (n k t : ℕ) (hk : 0 < k) :
    (2 * 2^k)^t * H n k t ≤ catalan t * (n+1)^(t+1) := by
  let M := 2 * 2^k
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp
    | succ t =>
      calc
        _ = M^t * (M * H n k (t+1)) := by rw [pow_succ,mul_assoc]
        _ ≤ M^t * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, H n k p.1 * H n k p.2 :=
          Nat.mul_le_mul_left _ (convolution n k t hk)
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, M^t * (H n k p.1 * H n k p.2) :=
          Finset.mul_sum _ _ _
        _ ≤ _ := by
          rw [catalan_succ', Finset.sum_mul]
          apply sum_le_sum
          intro p hp
          have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          calc
            _ = (M^p.1 * H n k p.1) * (M^p.2 * H n k p.2) := by
              rw [← he, pow_add]; ring
            _ ≤ (catalan p.1 * (n+1)^(p.1+1)) * (catalan p.2 * (n+1)^(p.2+1)) :=
              Nat.mul_le_mul (ih _ (by omega)) (ih _ (by omega))
            _ = _ := by
              rw [mul_mul_mul_comm, ← pow_add, show p.1+1+(p.2+1)=t+1+1 by omega]

/-- For every q ≥ 1 and every block width D = 2^k ≥ 2q(n+1), at most
(n+1)/((t+1)q^t) terms in the prefix are at least tD. -/
theorem exponential_tail (n k t q : ℕ) (hq : 0 < q) (hk : 2*q*(n+1) ≤ 2^k) :
    (t+1) * q^t * H n k t ≤ n+1 := by
  have hk' : 0 < k := by
    by_contra! hh
    rw [show k=0 by omega,pow_zero] at hk
    nlinarith
  apply Nat.le_of_mul_le_mul_left (c := 4^t * (n+1)^t) _ (by positivity)
  calc
    _ = (t+1) * ((4*q*(n+1))^t * H n k t) := by simp only [mul_pow]; ring
    _ ≤ (t+1) * ((2*2^k)^t * H n k t) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith only [hk]) _))
    _ ≤ (t+1) * (catalan t * (n+1)^(t+1)) :=
      Nat.mul_le_mul_left _ (catalan_tail n k t hk')
    _ = t.centralBinom * (n+1)^(t+1) := by rw [← mul_assoc,succ_mul_catalan_eq_centralBinom]
    _ ≤ 4^t * (n+1)^(t+1) := Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow t)
    _ = _ := by rw [pow_succ, mul_assoc]

theorem threshold_bound {n k t q : ℕ} (hq : 0 < q) (hk : 2*q*(n+1) ≤ 2^k)
    (ht : n+1 < (t+1)*q^t) {x : ℕ} (hx : x ∈ seen n) :
    x < t * 2^k := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mp
  by_contra! hlo
  have hp : 0 < H n k t := card_pos.mpr ⟨x,mem_tailSet.mpr ⟨hx,hlo⟩⟩
  exact ht.not_ge ((Nat.le_mul_of_pos_right _ hp).trans (exponential_tail n k t q hq hk))

/-- The logarithmic bound is simultaneous for the whole prefix. -/
theorem prefix_bound {n : ℕ} (hn : 0 < n) {x : ℕ} (hx : x ∈ seen n) :
    x < 8 * n * Nat.log 2 (n+1) := by
  let k := Nat.log 2 n + 3
  let t := Nat.log 2 (n+1)
  have ht : 1 ≤ t := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  have dh : 2*2*(n+1) ≤ 2^k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at h
    dsimp [k]; rw [pow_add]; norm_num; omega
  have cap : 2^k ≤ 8*n := by
    have h := Nat.pow_log_le_self 2 hn.ne'
    dsimp [k]; rw [pow_add]; norm_num; omega
  have tw : n+1 < (t+1)*2^t := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
    rw [pow_succ'] at h
    exact h.trans_le (Nat.mul_le_mul_right _ (by omega : 2 ≤ t+1))
  exact (threshold_bound (by decide : 0 < 2) dh tw hx).trans_le
    (by rw [mul_comm t]; exact Nat.mul_le_mul_right t cap)

/-- Quet's positive-index sequence, with its registered definition. -/
theorem bound (n : ℕ) (hn : 0 < n) : a n < 8 * n * Nat.log 2 (n+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact prefix_bound hn (mem_seen.mpr ⟨_,le_rfl,v_succ m⟩)


theorem v_pos_index {i : ℕ} (hi : 0 < i) : v i = a i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact v_succ j

/-- Actual indices, each compared with its own value of i, not n. -/
noncomputable def exceptional (n t : ℕ) :=
  (Icc 1 n).filter fun i => 16*t*i ≤ a i

private theorem split_exceptional {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (exceptional n t).card ≤ (exceptional ((n-1)/2) t).card +
      H n (Nat.log 2 n+3) t := by
  let k := Nat.log 2 n+3
  let m := (n-1)/2
  let S := (exceptional n t).filter fun i => m < i
  have sub : exceptional n t ⊆ exceptional m t ∪ S := by
    intro i hi
    rcases le_or_gt i m with h|h
    · obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have small : S.card ≤ H n k t := by
    apply card_le_card_of_injOn v _ v_inj.injOn
    intro i hi
    obtain ⟨hi, hm⟩ := mem_filter.mp hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨hp, hle⟩ := mem_Icc.mp hi
    refine mem_tailSet.mpr ⟨mem_seen.mpr ⟨i,hle,rfl⟩,?_⟩
    rw [v_pos_index (by omega : 0 < i), Nat.le_div_iff_mul_le (by positivity)]
    have cap : 2^k ≤ 16*i := by
      have := Nat.pow_log_le_self 2 hn.ne'
      dsimp [m] at hm
      dsimp [k]; rw [pow_add]; norm_num; omega
    exact (Nat.mul_le_mul_left t cap).trans (by linear_combination he)
  exact (card_le_card sub).trans (card_union_le _ _ |>.trans (Nat.add_le_add_left small _))

/-- A prefix-uniform exponential bound on the frequency of large a(i)/i.
The recurrence splits at floor((n-1)/2), so it also includes i=n/2. -/
theorem ratio_tail (n t : ℕ) :
    (t+1)*2^t*(exceptional n t).card ≤ 2*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz,exceptional]
    have hn : 0 < n := by omega
    have dh : 2*2*(n+1) ≤ 2^(Nat.log 2 n+3) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      rw [pow_succ] at h
      rw [pow_add]; norm_num; omega
    refine (Nat.mul_le_mul_left _ (split_exceptional hn t)).trans ?_
    rw [mul_add]
    exact (Nat.add_le_add (ih ((n-1)/2) (by omega))
      (exponential_tail n _ t 2 (by decide) dh)).trans (by omega)

/-- A direct integer version of the bound for the dyadic record times. -/
theorem record_bound {k n : ℕ} (hp : 2^k ∈ terms n) :
    2^k < 8 * (n+1) * Nat.log 2 (n+2) := by
  apply prefix_bound (Nat.succ_pos n)
  rw [seen_terms]; exact mem_insert_of_mem (List.mem_toFinset.mpr hp)


/-- Keeping the sum of block numbers, before passing to overlapping
rectangles, gives a sharper inequality for averaging. -/
theorem pair_capacity {F : Finset ℕ} (hd : Down F) (k t : ℕ) :
    2^k * (pairs F k t).card ≤
      ((F ×ˢ F).filter (fun p => t ≤ p.1 / 2^k + p.2 / 2^k)).card := by
  let A := (F ×ˢ F).filter (fun p => t ≤ p.1 / 2^k + p.2 / 2^k)
  let b (p : ℕ × ℕ) := (p.1 / 2^k, p.2 / 2^k)
  let I := A.image b
  have sub : pairs F k t ⊆ A := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,_,hs⟩ := mem_pairs.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hs⟩
  have hcard (S : Finset (ℕ × ℕ)) (hS : S ⊆ A) :
      S.card = ∑ p ∈ I, (S.filter fun q => b q = p).card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr (fun q hq => mem_image_of_mem b (hS hq))]
  change _ ≤ A.card
  rw [hcard _ sub, hcard A (by rfl), Finset.mul_sum]
  apply sum_le_sum
  rintro ⟨i,j⟩ hp
  have ht : t ≤ i+j := by
    obtain ⟨a,ha,he⟩ := mem_image.mp hp
    exact (congrArg (fun q : ℕ × ℕ => q.1+q.2) he) ▸
      (show t ≤ (b a).1+(b a).2 from (mem_filter.mp ha).2)
  have inc : ((pairs F k t).filter fun p => b p = (i,j)) ⊆
      matchesOf k (block F k i) (block F k j) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hxy,_⟩ := mem_pairs.mp hx
    exact mem_matches.mpr ⟨mem_filter.mpr ⟨hx,congrArg Prod.fst he⟩,
      mem_filter.mpr ⟨hy,congrArg Prod.snd he⟩,hxy⟩
  have back : (block F k i ×ˢ block F k j) ⊆ A.filter fun p => b p = (i,j) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1,h3⟩,by simpa only [h2,h4] using ht⟩,
      Prod.ext h2 h4⟩
  refine (Nat.mul_le_mul_left (2^k) (card_le_card inc)).trans ((matches_blocks hd k i j).trans ?_)
  rw [← card_product]
  exact card_le_card back

theorem sharp_tail (n k t : ℕ) (hk : 0 < k) :
    (2*2^k) * H n k (t+1) ≤
      ((seen n ×ˢ seen n).filter (fun p => t ≤ p.1 / 2^k + p.2 / 2^k)).card := by
  rw [mul_comm 2 (2^k),mul_assoc]
  exact (Nat.mul_le_mul_left (2^k) (twice_H_le_pairs n k t hk)).trans
    (pair_capacity (seen_down n) k t)

private lemma layer_sum {α : Type*} (S : Finset α) (f : α → ℕ) (m : ℕ) :
    (∑ t ∈ range m, (S.filter fun x => t < f x).card) = ∑ x ∈ S, min m (f x) := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : (range m).filter (fun i => i < f x) = range (min m (f x)) := by
    ext; simp
  rw [← card_filter, he, card_range]

/-- Sum the sharp inequality over all thresholds. The same two
independent block numbers appear only through their sum. -/
theorem high_sum (n k : ℕ) (hk : 0 < k) :
    2 * 2^k * (∑ x ∈ seen n, x / 2^k) ≤
      2 * (n+1) * (∑ x ∈ seen n, x / 2^k) + (n+1)^2 := by
  let F := seen n
  let f (x : ℕ) := x / 2^k
  let g (p : ℕ × ℕ) := f p.1 + f p.2 + 1
  let m := ∑ x ∈ F, f x
  have he : ∑ t ∈ range m, H n k (t+1) = m := by
    change (∑ t ∈ range m, (F.filter fun x => t < f x).card) = m
    rw [layer_sum]
    exact sum_congr rfl (fun x hx => min_eq_right (single_le_sum
      (f := f) (s:=F) (fun _ _ => Nat.zero_le _) hx))
  have hg : ∑ p ∈ F ×ˢ F, g p = 2 * (n+1) * m + (n+1)^2 := by
    have hF : F.card = n+1 := card_seen _
    rw [sum_product]
    dsimp only [g]
    simp only [sum_add_distrib, sum_const, smul_eq_mul, hF]
    rw [← Finset.mul_sum]
    change (n+1)*m + (n+1)*m + _ = _
    ring
  calc
    _ = 2 * 2^k * (∑ t ∈ range m, H n k (t+1)) := by rw [he]
    _ ≤ ∑ t ∈ range m, ((F ×ˢ F).filter fun p => t < g p).card := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro t _
      simpa only [g, f, F, Nat.lt_succ_iff] using sharp_tail n k t hk
    _ ≤ ∑ p ∈ F ×ˢ F, g p := by
      rw [layer_sum]
      exact sum_le_sum (fun _ _ => min_le_right _ _)
    _ = _ := hg


private lemma mod_disjoint {x y : ℕ} (hd : x &&& y = 0) (k : ℕ) :
    x % 2^k + y % 2^k < 2^k := by
  have hy := Nat.mod_lt y (by positivity : 0 < 2^k)
  suffices h : x % 2^k ≤ 2^k - (y%2^k+1) by omega
  apply Nat.le_of_testBit
  intro i hi
  rw [Nat.testBit_two_pow_sub_succ hy,Nat.testBit_mod_two_pow]
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hi
  have hh := congrArg (fun a : ℕ => a.testBit i) hd
  have hx := hi.2
  simp [hi.1,hx] at hh ⊢
  exact hh

private lemma mod_sum (n k : ℕ) :
    2 * (∑ x ∈ seen n, x % 2^k) + (n+1) ≤ 2^k * (n+1) := by
  let r (i : ℕ) := v i % 2^k
  have h : 2 * (∑ i ∈ range n, r i) + r n + n ≤ 2^k * n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have ha : r (n+1) + r n < 2^k := mod_disjoint (greedy n).2.1 k
      rw [sum_range_succ, Nat.mul_succ]
      omega
  rw [seen, sum_image v_inj.injOn, sum_range_succ, Nat.mul_succ]
  change 2 * ((∑ i ∈ range n, r i) + r n) + _ ≤ _
  have hh : r n < 2^k := Nat.mod_lt _ (by positivity)
  omega

private lemma optimize_mean (D N Q R : ℕ) (hp : 0 < N)
    (low : 3*N ≤ 2*D) (high : D ≤ 3*N)
    (hq : 2*D*Q ≤ 2*N*Q + N^2)
    (hr : 2*R+N ≤ D*N) :
    4*(D*Q+R)+2*N ≤ 9*N^2 := by
  have geom : 2*D^2 + 9*N^2 ≤ 9*D*N := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show 3*(N:ℤ) ≤ 2*(D:ℤ) by exact_mod_cast low))
        (sub_nonneg.mpr (show (D:ℤ) ≤ 3*(N:ℤ) by exact_mod_cast high))]
  have elim : 4*D*Q + 2*D*N ≤ 9*N^2 := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_right
      (show 9*(N:ℤ)^2 < 4*D*Q + 2*D*N by exact_mod_cast h)
      (show 0 < (D:ℤ)-N by omega)
    have hm1 := Nat.mul_le_mul_left (2*D) hq
    have hm2 := Nat.mul_le_mul_left N geom
    zify at hm1 hm2
    linarith only [hm,hm1,hm2]
  linarith

/-- Uniform mean bound independent of any conjectural linear estimate. -/
theorem mean_bound (n : ℕ) :
    4 * (∑ i ∈ range n, a (i+1)) + 2*(n+1) ≤ 9*(n+1)^2 := by
  let k := Nat.log 2 (3*(n+1))
  have hk : 0 < k := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  have high : 2^k ≤ 3*(n+1) := Nat.pow_log_le_self _ (by omega)
  have low : 3*(n+1) ≤ 2*2^k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3*(n+1))
    rw [pow_succ'] at h
    exact h.le
  have he : 2^k * (∑ x ∈ seen n, x / 2^k) + (∑ x ∈ seen n, x % 2^k) =
      ∑ i ∈ range n, a (i+1) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    simp_rw [Nat.div_add_mod]
    rw [seen,sum_image v_inj.injOn,sum_range_succ']
    simp [v_succ]
  rw [← he]
  exact optimize_mean _ _ _ _ (by omega) low high (high_sum n k hk) (mod_sum n k)


theorem terms_mass (n : ℕ) : (terms n).toFinset.card = n+1 ∧ 0 ∉ (terms n).toFinset := by
  have hc := card_seen (n+1)
  rw [seen_terms] at hc
  have len (m : ℕ) : (terms m).length = m+1 := by
    induction m with
    | zero => rfl
    | succ i ih => simp [step_eq, ih]
  have hl := (terms n).toFinset_card_le
  rw [len] at hl
  have hz : 0 ∉ (terms n).toFinset := by
    intro h
    rw [insert_eq_of_mem h] at hc
    omega
  rw [card_insert_of_notMem hz] at hc
  exact ⟨by omega,hz⟩

/-! ## Earlier pairs and a sharper exponential bound

Use the previous prefix and interpolate between adjacent powers of two.
The stronger estimate is the one exported as the project step. -/

/-- Both elements used by an output have already appeared before its
time. The right hand side therefore uses n+1 elements including zero,
although the left hand side includes the next output. -/
theorem earlier_convolution (n k t : ℕ) (hk : 0 < k) :
    (2*2^k)*H (n+1) k (t+1) ≤
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, H n k p.1 * H n k p.2 := by
  rw [mul_comm 2 (2^k),mul_assoc]
  exact (Nat.mul_le_mul_left (2^k) (twice_H_le_pairs_before (n+1) k t hk)).trans
    (pairs_le (seen_down n) k t)

/-- For a positive threshold, n replaces n+1 in the Catalan bound. -/
theorem earlier_catalan {n k t : ℕ} (hn : 0<n) (hk : 0<k) (ht : 0<t) :
    (2*2^k)^t * H n k t ≤ catalan t * n^(t+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let M := 2*2^k
  calc
    _ = M^t * (M * H (n+1) k (t+1)) := by rw [pow_succ,mul_assoc]
    _ ≤ M^t * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, H n k p.1 * H n k p.2 :=
      Nat.mul_le_mul_left _ (earlier_convolution n k t hk)
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t, M^t * (H n k p.1 * H n k p.2) :=
      Finset.mul_sum _ _ _
    _ ≤ _ := by
      rw [catalan_succ',Finset.sum_mul]
      apply sum_le_sum
      intro p hp
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      calc
        _ = (M^p.1 * H n k p.1) * (M^p.2 * H n k p.2) := by
          rw [←he,pow_add]; ring
        _ ≤ (catalan p.1 * (n+1)^(p.1+1)) * (catalan p.2 * (n+1)^(p.2+1)) :=
          Nat.mul_le_mul (catalan_tail n k p.1 hk) (catalan_tail n k p.2 hk)
        _ = _ := by rw [mul_mul_mul_comm,←pow_add,show p.1+1+(p.2+1)=t+1+1 by omega]

private lemma log_chord {q : ℝ} (hl : 2 ≤ q) (hh : q ≤ 4) :
    q * Real.log 2 ≤ 2 * Real.log q := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Set.Ioi 0 from by norm_num) (show (4:ℝ) ∈ Set.Ioi 0 from by norm_num)
    (show (0:ℝ) ≤ (4-q)/2 by linarith) (show (0:ℝ) ≤ (q-2)/2 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [show (4-q)/2*2+(q-2)/2*4=q by ring,h4] at h
  linarith only [h]

private lemma power_interpolate {M n j t : ℕ} (hn : 0 < n)
    (hl : M ≤ n) (hh : n < 2*M) (ht : n*t < 2*M*j) :
    2^t * n^j < (4*M)^j := by
  let q : ℝ := 4*M/n
  have h1 : 2 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity)]
    have he : (n:ℝ) < 2*M := by exact_mod_cast hh
    linarith
  have h2 : q ≤ 4 := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity)]
    have he : (M:ℝ) ≤ n := by exact_mod_cast hl
    linarith
  have h3 : 2*(t:ℝ) < j*q := by
    dsimp [q]
    rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
    have he : (n:ℝ)*t < 2*M*j := by exact_mod_cast ht
    linarith
  have hp : 0 < q := by linarith
  have h4 : (2:ℝ)^t < q^j := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    have ha := mul_lt_mul_of_pos_right h3 (Real.log_pos (by norm_num : (1:ℝ)<2))
    have hb := mul_le_mul_of_nonneg_left (log_chord h1 h2) (Nat.cast_nonneg j)
    linarith only [ha,hb]
  dsimp [q] at h4
  rw [div_pow,lt_div_iff₀ (by positivity)] at h4
  exact_mod_cast h4

private lemma cat_factor {j : ℕ} (hj : 0<j) : max 4 (j+1) * catalan j ≤ 4^j := by
  by_cases hh : 3 ≤ j
  · rw [max_eq_right (by omega),succ_mul_catalan_eq_centralBinom]
    exact Nat.centralBinom_le_four_pow j
  interval_cases j
  · rw [catalan_one];decide
  · rw [catalan_two];decide

private lemma scale_cat {M n j D A : ℕ} (h : D = 8*M) (hj : 0<j)
    (hc : (2*D)^j * A ≤ catalan j * n^(j+1)) :
    (4*M)^(j+1) * (max 4 (j+1) * A) ≤ 4*M * n^(j+1) := by
  let K := max 4 (j+1)
  apply Nat.le_of_mul_le_mul_left (c:=4^j) _ (by positivity)
  calc
    _ = (4*M) * K * ((2*D)^j * A) := by
      rw [h,show 2*(8*M)=4*(4*M) by ring, pow_succ,mul_pow 4 (4*M) j]
      dsimp [K];ring
    _ ≤ (4*M)*K*(catalan j*n^(j+1)) := Nat.mul_le_mul_left _ hc
    _ = (K*catalan j)*(4*M*n^(j+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (cat_factor hj)

noncomputable def largeFour (n t : ℕ) :=
  (seen n).filter fun x => 4*n*t ≤ x

/-- Stronger prefix frequency, with threshold 4nt. The right hand side
uses the largest dyadic scale at most n. Both inequalities are strict. -/
theorem four_tail {n t : ℕ} (hn : 0<n) (ht : 0<t) :
    2^t * (largeFour n t).card < 2^Nat.log 2 n ∧
    (t+1)*2^t * (largeFour n t).card < 8*2^Nat.log 2 n := by
  let L := Nat.log 2 n
  let M := 2^L
  have hp : 0 < M := by dsimp [M];positivity
  have hl : M ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hh : n < 2*M := by
    rw [show 2*M=2^(L+1) by rw [pow_succ']]
    exact Nat.lt_pow_succ_log_self (by decide) n
  by_cases ht' : t=1
  · subst t
    have hd : 2^(L+2) = 4*M := by rw [pow_add];dsimp [M];ring
    have hs : (largeFour n 1).card ≤ H n (L+2) 1 := by
      apply card_le_card
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_tailSet.mpr ⟨hx,(Nat.one_le_div_iff (by positivity)).mpr (by omega)⟩
    have hc := earlier_catalan (k:=L+2) (t:=1) hn (by omega) (by decide)
    rw [hd,pow_one,catalan_one,one_mul,show (1:ℕ)+1=2 by rfl] at hc
    have hn2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hh
    have hf : 2 * (largeFour n 1).card < M := by
      apply Nat.lt_of_mul_lt_mul_left (a:=4*M)
      have hx := Nat.mul_le_mul_left (2*(4*M)) hs
      linarith only [hx,hc,hn2]
    change 2^1 * _ < M ∧ (1+1)*2^1 * _ < 8*M
    omega
  let k := L+3
  have hd : 2^k = 8*M := by dsimp [k,M];rw [pow_add];ring
  let j := 4*n*t / 2^k
  have hj : 0 < j := by
    apply (Nat.one_le_div_iff (by positivity)).mpr
    have := Nat.mul_le_mul_left (4*n) (show 2 ≤ t by omega)
    omega
  have htj : n*t < 2*M*(j+1) := by
    have hi : 4*n*t < (j+1)*2^k := Nat.lt_mul_of_div_lt (Nat.lt_succ_self j) (by positivity)
    rw [hd] at hi
    linarith only [hi]
  have htk : t+1 ≤ 2*max 4 (j+1) := by
    have he : M*t < M*(2*(j+1)) :=
      (lt_of_le_of_lt (Nat.mul_le_mul_right t hl) htj).trans_eq (by ring)
    have := Nat.lt_of_mul_lt_mul_left he
    omega
  have hs : (largeFour n t).card ≤ H n k j := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,hh'⟩ := mem_filter.mp hx
    exact mem_tailSet.mpr ⟨hx,Nat.div_le_div_right hh'⟩
  let A := (largeFour n t).card
  let K := max 4 (j+1)
  have hw : 2^t * (K*A) < 4*M := by
    by_cases hz : A=0
    · rw [hz,mul_zero,mul_zero];omega
    have hc := earlier_catalan (k:=k) hn (show 0<k by dsimp [k];omega) hj
    have he := scale_cat hd hj ((Nat.mul_le_mul_left _ hs).trans hc)
    have hf := power_interpolate hn hl hh htj
    apply Nat.lt_of_mul_lt_mul_right (a:=n^(j+1))
    calc
      _ = (2^t*n^(j+1)) * (K*A) := by ring
      _ < (4*M)^(j+1)*(K*A) := Nat.mul_lt_mul_of_pos_right hf
        (Nat.mul_pos (by dsimp [K];omega) (by omega))
      _ ≤ _ := he
  have hka : 4*A ≤ K*A := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hta : (t+1)*A ≤ 2*K*A := Nat.mul_le_mul_right A htk
  change 2^t * A < M ∧ (t+1)*2^t * A < 8*M
  constructor
  · linarith only [hw,Nat.mul_le_mul_left (2^t) hka]
  · linarith only [hw,Nat.mul_le_mul_left (2^t) hta]

/-- A sharp bound for all the positive indices in a prefix. -/
theorem prefix_four {n x : ℕ} (hn : 0<n) (hx : x ∈ seen n) :
    x < 4*n*max 1 (Nat.log 2 n) := by
  let t := max 1 (Nat.log 2 n)
  have ht : 0 < t := by dsimp [t];omega
  by_contra! h
  have hp : 0 < (largeFour n t).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  have hl : Nat.log 2 n ≤ t := le_max_right _ _
  exact (four_tail hn ht).1.not_ge
    ((Nat.pow_le_pow_right (by decide) hl).trans (Nat.le_mul_of_pos_right _ hp))

theorem bound_four (n : ℕ) (hn : 1 ≤ n) :
    a n < 4*n*Nat.log 2 (n+1) := by
  have ht : 1 ≤ Nat.log 2 (n+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  exact (prefix_four hn (mem_seen.mpr ⟨n,le_rfl,v_pos_index hn⟩)).trans_le
    (Nat.mul_le_mul_left _ (max_le ht (Nat.log_mono_right (by omega))))

private lemma twice_le_pow (s : ℕ) : 2*s ≤ 2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    by_cases h : s = 0
    · subst s;decide
    rw [pow_succ];omega

/-- A secondary saving of one iterated logarithm in the multiplier. -/
theorem prefix_loglog {n x : ℕ} (hn : 0<n) (hx : x ∈ seen n) :
    let L := Nat.log 2 n
    x < 4*n*(L+4-Nat.log 2 (L+1)) := by
  intro L
  let s := Nat.log 2 (L+1)
  let t := L+4-s
  have hs : 2^s ≤ L+1 := Nat.pow_log_le_self _ (by omega : L+1 ≠ 0)
  have hl := twice_le_pow s
  have ht : 0 < t := by dsimp [t];omega
  have hb : 8*2^L ≤ (t+1)*2^t := by
    have he : t+s=L+4 := by dsimp [t];omega
    apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
    calc
      _ = 2^(t+s) := by rw [he,pow_add];ring
      _ = 2^s*2^t := by rw [add_comm,pow_add]
      _ ≤ (2*(t+1))*2^t := Nat.mul_le_mul_right _ (by dsimp [t];omega)
      _ = _ := by ring
  by_contra! h
  have hp : 0 < (largeFour n t).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  exact (four_tail hn ht).2.not_ge (hb.trans (Nat.le_mul_of_pos_right _ hp))

noncomputable def exceptionalEight (n t : ℕ) :=
  (Icc 1 n).filter fun i => 8*t*i ≤ a i

private lemma split_eight {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (exceptionalEight n t).card ≤ (exceptionalEight ((n-1)/2) t).card +
      (largeFour n t).card := by
  let m := (n-1)/2
  let S := (exceptionalEight n t).filter fun i => m < i
  have sub : exceptionalEight n t ⊆ exceptionalEight m t ∪ S := by
    intro i hi
    rcases le_or_gt i m with h|h
    · obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have small : S.card ≤ (largeFour n t).card := by
    apply card_le_card_of_injOn v _ v_inj.injOn
    intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hp,hle⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_seen.mpr ⟨i,hle,rfl⟩,?_⟩
    rw [v_pos_index hp]
    have hn' : n ≤ 2*i := by dsimp [m] at hm;omega
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 4 hn')).trans
      ((show 4*(2*i)*t = 8*t*i by ring).le.trans he)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left small _))

theorem ratio_tail_eight (n t : ℕ) :
    2^t*(exceptionalEight n t).card ≤ 2*n := by
  by_cases ht : t=0
  · subst t
    simp [exceptionalEight,Nat.card_Icc];omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz,exceptionalEight]
    have hn : 0 < n := by omega
    refine (Nat.mul_le_mul_left _ (split_eight hn t)).trans ?_
    rw [mul_add]
    have hu := (four_tail hn (Nat.pos_of_ne_zero ht)).1.trans_le (Nat.pow_log_le_self 2 hz)
    exact (Nat.add_le_add (ih ((n-1)/2) (by omega)) hu.le).trans (by omega)

/-- Exponential tail written in the indexing of the registered problem. -/
theorem upper_frequency (n t : ℕ) :
    2^t * ((terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x).card ≤ n+1 := by
  by_cases hz : t=0
  · subst t
    simp [(terms_mass n).1]
  have hn : 0<n+1 := by omega
  refine le_trans ?_ ((four_tail hn (Nat.pos_of_ne_zero hz)).1.le.trans
    (Nat.pow_log_le_self 2 hn.ne'))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨by rw [seen_terms];exact mem_insert_of_mem hx, hx'⟩

/-- Necessity of the band condition. A record bounded by C times the
sample size has at least half the terms above its 1/(2C+2) fraction. -/
theorem lower_of_capacity (h : ∃ C : ℕ, ∀ k n : ℕ, 2^k ∈ terms n → 2^k ≤ C * (n+1)) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ∀ k n : ℕ, 2^k ∈ terms n → n+1 ≤ 2^k →
    (n+1)^(d+1) ≤ b * (2^k)^d *
      ((terms n).toFinset.filter fun x => 2^k ≤ b*x).card := by
  obtain ⟨C,hC⟩ := h
  let b := 2*(C+1)
  refine ⟨b,1,by dsimp [b]; omega,by decide,fun k n hp hn => ?_⟩
  let F := (terms n).toFinset
  let p (x : ℕ) := 2^k ≤ b*x
  have hsize := terms_mass n
  have few : (F.filter fun x => ¬p x) ⊆ Icc 1 ((n+1)/2) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hne : x ≠ 0 := fun he => hsize.2 (he ▸ hx)
    have hh : b*x < C*(n+1) := (Nat.lt_of_not_ge hx').trans_le (hC _ _ hp)
    have small : 2*x ≤ n+1 := by
      by_contra! hc
      have hbig := Nat.mul_le_mul_left C hc.le
      dsimp [b] at hh
      nlinarith
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcount := card_le_card few
  rw [Nat.card_Icc] at hcount
  have ht := card_filter_add_card_filter_not (s:=F) p
  rw [show F.card = n+1 from hsize.1] at ht
  have half : n+1 ≤ 2 * (F.filter p).card := by omega
  calc
    _ = (n+1)*(n+1) := by ring
    _ ≤ 2^k * (2 * (F.filter p).card) := Nat.mul_le_mul hn half
    _ = 2 * (2^k)^1 * (F.filter p).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [b]; omega : 2 ≤ b))

end A109812Tail

/-- The other hypothesis of the new reduction is equivalent to the original
capacity bound, now that the upper tail has been established. -/
theorem A109812Tail.band_iff_capacity :
    OMA.R_oeis_a109812_R2_H1_R2.H2 ↔ OMA.R_oeis_a109812_R2.H1 :=
  ⟨OMA.R_oeis_a109812_R2_H1_R2.main A109812Tail.upper_frequency,
    A109812Tail.lower_of_capacity⟩

/-!
# A109812: convolution restricted to binary sums without carries

For t ≥ 0 let B(0) = 1 and B(t+1) be the convolution over i+j=t with
no common bits. Splitting the highest bit gives an exact product formula.
A rational envelope for B controls the high values of the permutation.
-/

namespace A109812Tail
open Finset OMA.S_oeis_a109812

def splits (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.HasAntidiagonal.antidiagonal n).filter fun p => p.1 &&& p.2 = 0

@[simp] theorem mem_splits {n i j : ℕ} :
    (i,j) ∈ splits n ↔ i+j=n ∧ i &&& j = 0 := by
  simp [splits]

def B : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    ∑ i : Fin n.succ,
      if (i:ℕ) &&& (n-i) = 0 then B i * B (n-i) else 0

@[simp] theorem B_zero : B 0 = 1 := by rw [B]

theorem B_step (n : ℕ) : B (n+1) = ∑ p ∈ splits n, B p.1 * B p.2 := by
  rw [B,splits,Finset.sum_filter,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => if i &&& j = 0 then B i * B j else 0),
    Finset.sum_range]

private lemma disjoint_add {x y : ℕ} (h : x &&& y = 0) : x+y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hz : x=0
    · simp [hz]
    have ha : x/2 &&& y/2 = 0 := by rw [←Nat.and_div_two,h]
    have hi := ih (x/2) (by omega) ha
    rw [←Nat.xor_div_two] at hi
    have hb : ¬(x%2=1 ∧ y%2=1) := by rw [←Nat.and_mod_two_eq_one,h]; decide
    have hc : (x ^^^ y) % 2 = 1 ↔ ¬ (x%2=1 ↔ y%2=1) := Nat.xor_mod_two_eq_one
    omega

private lemma add_bit_and {k x y : ℕ} (hx : x < 2^k) (hy : y < 2^k) :
    (2^k+x) &&& y = x &&& y := by
  have hu := Nat.two_pow_add_eq_or_of_lt hx 1
  rw [mul_one] at hu
  rw [hu,Nat.and_or_distrib_right,Nat.two_pow_and,Nat.testBit_lt_two_pow hy]
  simp

private lemma split_succ_power {k u : ℕ} (hu : u < 2^k) :
    splits (2^k+u) =
      (splits u).image (fun p => (2^k+p.1,p.2)) ∪
      (splits u).image (fun p => (p.1,2^k+p.2)) := by
  ext ⟨i,j⟩
  rw [mem_splits,mem_union]
  constructor
  · rintro ⟨hs,hd⟩
    by_cases hi : 2^k ≤ i
    · left
      let a := i-2^k
      have he : i = 2^k+a := by dsimp [a];omega
      have ha : a+j=u := by omega
      refine mem_image.mpr ⟨(a,j),mem_splits.mpr ⟨ha,?_⟩,by simp [he]⟩
      rw [he,add_bit_and (by omega) (by omega)] at hd
      exact hd
    · have hj : 2^k ≤ j := by
        by_contra! hj
        have h := Nat.xor_lt_two_pow (Nat.lt_of_not_ge hi) hj
        rw [←disjoint_add hd] at h
        omega
      right
      let b := j-2^k
      have he : j = 2^k+b := by dsimp [b];omega
      have hb : i+b=u := by omega
      refine mem_image.mpr ⟨(i,b),mem_splits.mpr ⟨hb,?_⟩,by simp [he]⟩
      rwa [he,Nat.and_comm,add_bit_and (by omega) (by omega),Nat.and_comm] at hd
  · rintro (h|h)
    · obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
      obtain ⟨hs,hd⟩ := mem_splits.mp hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by omega,by rwa [add_bit_and (by omega) (by omega)]⟩
    · obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
      obtain ⟨hs,hd⟩ := mem_splits.mp hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by omega,by rwa [Nat.and_comm,add_bit_and (by omega) (by omega),Nat.and_comm]⟩

/-- Factoring at the leading bit: each split uses that bit on exactly
one side. The two coefficients in the grouped sum add to t+1. -/
theorem B_leading (k t : ℕ) (ht : t ≤ 2^k) :
    B (2^k+t) = B (2^k) * ((t+1)*B t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp
    | succ u =>
      let f (p : ℕ × ℕ) := (2^k+p.1,p.2)
      let g (p : ℕ × ℕ) := (p.1,2^k+p.2)
      have hf : Function.Injective f := by
        rintro ⟨a,b⟩ ⟨c,d⟩ h
        simpa [f] using h
      have hg : Function.Injective g := by
        rintro ⟨a,b⟩ ⟨c,d⟩ h
        simpa [g] using h
      have hd : Disjoint ((splits u).image f) ((splits u).image g) := by
        rw [Finset.disjoint_left]
        intro y ha hb
        obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp ha
        obtain ⟨⟨c,d⟩,hc,he⟩ := mem_image.mp hb
        have hl := (mem_splits.mp hc).1
        have he' : c=2^k+a := congrArg Prod.fst he
        omega
      rw [← Nat.add_assoc, B_step,split_succ_power (show u<2^k by omega),
        sum_union hd,sum_image hf.injOn,sum_image hg.injOn,←sum_add_distrib,
        B_step u,←mul_assoc,Finset.mul_sum]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hab
      have hs := (mem_splits.mp hab).1
      dsimp [f,g]
      rw [ih a (by omega) (by omega),ih b (by omega) (by omega),←hs]
      ring

def seed : ℕ → ℕ
  | 0 => 1
  | k+1 => (2^k+1) * (seed k)^2

theorem B_power (k : ℕ) : B (2^k) = seed k := by
  induction k with
  | zero =>
    change B (0+1) = 1
    rw [B_step,splits,Finset.sum_filter];simp
  | succ k ih =>
    rw [pow_succ,mul_two,B_leading k _ le_rfl,ih,seed]
    ring

/-- The rational envelope uses six exact squaring steps. The stronger
bound with 2(P+1) instead of 2P propagates from P=64 onwards. -/
private lemma seed_envelope (k : ℕ) (hk : 6 ≤ k) :
    2*(2^k+1)*seed k * 1000^(2^k) ≤ 3251^(2^k) := by
  induction k,hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [seed,pow_succ 2 k,pow_mul,pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    have hn : 2*(2^k*2+1)*(2^k+1) ≤ (2*(2^k+1))^2  := by
      refine le_trans (Nat.mul_le_mul_right (2^k+1) (show 2*(2^k*2+1) ≤ 2*(2^k+1)*2 by omega)) ?_
      exact le_of_eq (by ring)
    calc
      _ = (2*(2^k*2+1)*(2^k+1)) * (seed k)^2 * (1000^(2^k))^2 := by ring
      _ ≤ (2*(2^k+1))^2 * (seed k)^2 * (1000^(2^k))^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
      _ = _ := by rw [←mul_pow,←mul_pow]

theorem B_power_bound (k : ℕ) :
    2*2^k*B (2^k) * 1000^(2^k) ≤ 3251^(2^k) := by
  rw [B_power]
  rcases le_or_gt 6 k with h|h
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) (seed_envelope k h)
  interval_cases k <;> decide +kernel

theorem B_envelope (j : ℕ) :
    (j+1)*B j*1000^j ≤ 3251^j ∧ (3 ≤ j → 8*B j*1000^j ≤ 3251^j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j=0
    · simp [hz]
    let k := Nat.log 2 j
    let t := j-2^k
    have hl : 2^k ≤ j := Nat.pow_log_le_self _ hz
    have hu : j < 2^k*2 := by rw [←pow_succ];exact Nat.lt_pow_succ_log_self (by decide) _
    have he : j = 2^k+t := by dsimp [t];omega
    have ht : t < 2^k := by omega
    have hb : 2*2^k*B j*1000^j ≤ 3251^j := by
      have hi := (ih t (by omega)).1
      rw [he,B_leading k t ht.le,pow_add 1000,pow_add 3251]
      refine le_trans ?_ (Nat.mul_le_mul (B_power_bound k) hi)
      exact le_of_eq (by ring)
    constructor
    · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hb
    intro h3
    by_cases e : j=3
    · rw [e]
      have h1 : B 1 = 1 := B_power 0
      have h2 : B 2 = 2 := B_power 1
      have h4 : B 3 = 4 := by
        have hs := B_leading 1 1 (by decide)
        norm_num [h1,h2] at hs
        exact hs
      rw [h4];decide
    have h4 : 4 ≤ 2^k := by
      have hk : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hb

private theorem witness_split (k t y : ℕ) :
    ∃ i j, (i,j) ∈ splits t ∧ i ≤ y / 2^k ∧ j ≤ witness k t y / 2^k := by
  let q := y/2^k
  have hp : 0 < 2^k := by positivity
  have hl : 2^k-1 < 2^k := by omega
  have he : witness k t y / 2^k = outside t q := by
    rw [witness,outside,Nat.xor_div_two_pow,Nat.and_div_two_pow,
      Nat.mul_add_div hp,Nat.div_eq_of_lt hl,add_zero]
    rfl
  have hd : (t &&& q) &&& outside t q = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and,Nat.testBit_and,outside_bit]
    cases q.testBit b <;> simp
  refine ⟨t &&& q,outside t q,mem_splits.mpr ⟨?_,hd⟩,Nat.and_le_right,he.ge⟩
  rw [disjoint_add hd,outside,Nat.xor_comm,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

private def pairUnion (F : Finset ℕ) (k t : ℕ) :=
  (splits t).biUnion fun p => matchesOf k (tailSet F k p.1) (tailSet F k p.2)

private lemma pairEntries {F : Finset ℕ} {k t y : ℕ} (hy : y ∈ F)
    (hw : witness k t y ∈ F) :
    (y,witness k t y) ∈ pairUnion F k t ∧ (witness k t y,y) ∈ pairUnion F k t := by
  obtain ⟨i,j,hs,hi,hj⟩ := witness_split k t y
  have he := (witness_spec k t y).2.2.1
  have ht : (j,i) ∈ splits t := by
    rw [mem_splits,add_comm,Nat.and_comm]; exact mem_splits.mp hs
  refine ⟨mem_biUnion.mpr ⟨(i,j),hs,mem_matches.mpr
    ⟨mem_tailSet.mpr ⟨hy,hi⟩,mem_tailSet.mpr ⟨hw,hj⟩,he⟩⟩,?_⟩
  refine mem_biUnion.mpr ⟨(j,i),ht,mem_matches.mpr
    ⟨mem_tailSet.mpr ⟨hw,hj⟩,mem_tailSet.mpr ⟨hy,hi⟩,?_⟩⟩
  simpa using (congrArg (fun s : Finset (Fin k) => sᶜ) he).symm

private lemma count_pair_union (n k t : ℕ) (hk : 0 < k) :
    2 * H (n+1) k (t+1) ≤ (pairUnion (seen n) k t).card := by
  let I := (range (n+1)).filter fun i => t+1 ≤ v (i+1)/2^k
  let f (i : ℕ) := (v i,witness k t (v i))
  let g (i : ℕ) := (f i).swap
  have hI : I.card = H (n+1) k (t+1) := by
    apply card_bij (fun i _ => v (i+1))
    · intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_tailSet.mpr ⟨mem_seen.mpr ⟨i+1,by have := mem_range.mp hi;omega,rfl⟩,hv⟩
    · exact fun i _ j _ he => Nat.succ.inj (v_inj he)
    · intro x hx
      obtain ⟨hx,hv⟩ := mem_tailSet.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_seen.mp hx
      cases i with
      | zero => simp at hv
      | succ i => exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩,rfl⟩
  have earlier (i : ℕ) (hi : i ∈ I) : ∃ j < i, v j = (f i).2 := by
    have hb := (Nat.le_div_iff_mul_le (by positivity : 0<2^k)).mp (mem_filter.mp hi).2
    rw [mul_comm] at hb
    obtain ⟨hl,hd,he,_⟩ := witness_spec k t (v i)
    obtain ⟨j,hj,hv⟩ := mem_seen.mp ((greedy i).2.2 _ (hl.trans_le hb) hd)
    refine ⟨j,lt_of_le_of_ne hj ?_,hv⟩
    rintro rfl
    rw [←hv] at he
    have h := mem_compl (s:=bits k (v j)) (a:=(⟨0,hk⟩:Fin k))
    rw [←he] at h
    tauto
  have hf : Function.Injective f := fun _ _ e => v_inj (congrArg Prod.fst e)
  have hg : Function.Injective g := fun _ _ e => hf (Prod.swap_injective e)
  have hd : Disjoint (I.image f) (I.image g) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,h⟩ := mem_image.mp hq
    obtain ⟨a,ha,ea⟩ := earlier i hi
    obtain ⟨b,hb,eb⟩ := earlier j hj
    have ha' : a = j := v_inj (ea.trans (congrArg Prod.snd h.symm))
    have hb' : b = i := v_inj (eb.trans (congrArg Prod.fst h))
    omega
  have hm (i : ℕ) (hi : i ∈ I) :
      f i ∈ pairUnion (seen n) k t ∧ g i ∈ pairUnion (seen n) k t := by
    have hh := mem_range.mp (mem_filter.mp hi).1
    obtain ⟨j,hj,he⟩ := earlier i hi
    exact pairEntries (mem_seen.mpr ⟨i,by omega,rfl⟩) (mem_seen.mpr ⟨j,by omega,he⟩)
  have sub : I.image f ∪ I.image g ⊆ pairUnion (seen n) k t := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hm i hi).1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hm i hi).2
  have hh := card_le_card sub
  rwa [card_union_of_disjoint hd,card_image_of_injective _ hf,
    card_image_of_injective _ hg,hI,←two_mul] at hh

/-- Only the partitions of the set bits of t are used in the sum. -/
theorem binary_convolution (n k t : ℕ) (hk : 0 < k) :
    2*2^k*H (n+1) k (t+1) ≤ ∑ p ∈ splits t, H n k p.1 * H n k p.2 := by
  rw [mul_comm 2 (2^k),mul_assoc]
  have h := count_pair_union n k t hk
  unfold pairUnion at h
  refine le_trans (Nat.mul_le_mul_left (2^k) (h.trans card_biUnion_le)) ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun p _ => matches_tails (seen_down n) k p.1 p.2

theorem binary_tail {n k t : ℕ} (hn : 0<n) (hk : 0<k) (ht : 0<t) :
    (2*2^k)^t * H n k t ≤ B t * n^(t+1) := by
  let M := 2*2^k
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have ih' (j : ℕ) (hj : j < t+1) :
        M^j * H n k j ≤ B j * (n+1)^(j+1) := by
      by_cases hz : j=0
      · simp [hz]
      by_cases h0 : n=0
      · have he : H 0 k j = 0 := by
          simp [H,tailSet,seen,Nat.pos_of_ne_zero hz]
        simp [h0,he]
      exact (ih j hj (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero hz)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    calc
      _ = M^t * (M*H (n+1) k (t+1)) := by rw [pow_succ,mul_assoc]
      _ ≤ M^t * ∑ p ∈ splits t, H n k p.1 * H n k p.2 :=
        Nat.mul_le_mul_left _ (binary_convolution n k t hk)
      _ = ∑ p ∈ splits t, M^t * (H n k p.1 * H n k p.2) := Finset.mul_sum _ _ _
      _ ≤ _ := by
        rw [B_step,Finset.sum_mul]
        apply sum_le_sum
        rintro ⟨a,b⟩ hp
        have he := (mem_splits.mp hp).1
        dsimp
        calc
          _ = (M^a * H n k a) * (M^b * H n k b) := by rw [←he,pow_add];ring
          _ ≤ (B a * (n+1)^(a+1)) * (B b * (n+1)^(b+1)) :=
            Nat.mul_le_mul (ih' a (by omega)) (ih' b (by omega))
          _ = _ := by rw [mul_mul_mul_comm,←pow_add,show a+1+(b+1)=t+1+1 by omega]

private lemma carry_chord {q : ℝ} (hl : 2 ≤ q) (hh : q ≤ 4) :
    q * Real.log 2 ≤ 2 * Real.log q := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (2:ℝ) ∈ Set.Ioi 0 from by norm_num) (show (4:ℝ) ∈ Set.Ioi 0 from by norm_num)
    (show (0:ℝ) ≤ (4-q)/2 by linarith) (show (0:ℝ) ≤ (q-2)/2 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [show (4-q)/2*2+(q-2)/2*4=q by ring,h4] at h
  linarith only [h]

private lemma carry_interpolate {M n j t : ℕ} (hn : 0 < n)
    (hl : M ≤ n) (hh : n < 2*M) (ht : n*t < 2*M*j) :
    2^t * n^j < (4*M)^j := by
  let q : ℝ := 4*M/n
  have h1 : 2 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity)]
    have he : (n:ℝ) < 2*M := by exact_mod_cast hh
    linarith
  have h2 : q ≤ 4 := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity)]
    have he : (M:ℝ) ≤ n := by exact_mod_cast hl
    linarith
  have h3 : 2*(t:ℝ) < j*q := by
    dsimp [q]
    rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
    have he : (n:ℝ)*t < 2*M*j := by exact_mod_cast ht
    linarith
  have hp : 0 < q := by linarith
  have h4 : (2:ℝ)^t < q^j := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    have ha := mul_lt_mul_of_pos_right h3 (Real.log_pos (by norm_num : (1:ℝ)<2))
    have hb := mul_le_mul_of_nonneg_left (carry_chord h1 h2) (Nat.cast_nonneg j)
    linarith only [ha,hb]
  dsimp [q] at h4
  rw [div_pow,lt_div_iff₀ (by positivity)] at h4
  exact_mod_cast h4

/-- Use a purely integral comparison with the constant 3.251. -/
noncomputable def largeBinary (n t : ℕ) :=
  (seen n).filter fun x => 3251*n*t ≤ 1000*x

private lemma binary_density {n k j t R : ℕ} (hn : 0<n) (hk : 0<k)
    (hD : 500*2^k ≤ 3251*n) (hD' : 3251*n < 1000*2^k)
    (hj : 0<j) (hlo : 1000*2^k*j ≤ 3251*n*t)
    (hhi : 3251*n*t < 1000*2^k*(j+1))
    (hb : R*B j*1000^j ≤ 3251^j) :
    2^t * (R*(largeBinary n t).card) < 4*n := by
  let A := (largeBinary n t).card
  let P := 3251*n
  let D := 2^k
  have hs : A ≤ H n k j := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_tailSet.mpr ⟨hx,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
    rw [mul_comm]
    apply Nat.le_of_mul_le_mul_left (c:=1000) _ (by decide)
    rw [←mul_assoc]
    exact hlo.trans he
  have hu := (Nat.mul_le_mul_left _ hs).trans (binary_tail hn hk hj)
  have h0 : 0<P := by dsimp [P]; positivity
  have hw : (2000*D)^j * (R*A) ≤ P^j*n := by
    calc
      _ = R*1000^j*((2*D)^j*A) := by
        rw [show 2000*D=1000*(2*D) by ring,mul_pow 1000];ring
      _ ≤ R*1000^j*(B j*n^(j+1)) := Nat.mul_le_mul_left _ hu
      _ = R*B j*1000^j*n^(j+1) := by ring
      _ ≤ 3251^j*n^(j+1) := Nat.mul_le_mul_right _ hb
      _ = _ := by dsimp [P];rw [mul_pow,pow_succ n];ring
  have ht : P*t < 2*(500*D)*(j+1) := by
    rw [←mul_assoc 2 500]; exact hhi
  have hi := carry_interpolate h0 hD (show P<2*(500*D) by rw [←mul_assoc];exact hD') ht
  rw [←mul_assoc 4 500] at hi
  have hl : 2000*D ≤ 4*P := by change 500*D ≤ P at hD;omega
  change 2^t * (R*A) < 4*n
  by_cases hz : R*A=0
  · rw [hz,mul_zero];omega
  apply Nat.lt_of_mul_lt_mul_right (a:=P^(j+1))
  calc
    _ = (2^t*P^(j+1))*(R*A) := by ring
    _ < (2000*D)^(j+1)*(R*A) := Nat.mul_lt_mul_of_pos_right hi (by omega)
    _ = (2000*D)*((2000*D)^j*(R*A)) := by rw [pow_succ'];ring
    _ ≤ 4*P*(P^j*n) := Nat.mul_le_mul hl hw
    _ = _ := by ring

theorem binary_frequency {n t : ℕ} (hn : 0<n) (ht : 6≤t) :
    2^(t+1)*(largeBinary n t).card < n ∧
    (t+1)*2^t*(largeBinary n t).card < 8*n := by
  let b := 3251*n/1000
  let k := Nat.log 2 b+1
  have hk : 0<k := Nat.succ_pos _
  have hD : 500*2^k ≤ 3251*n := by
    have hb := Nat.pow_log_le_self 2 (by dsimp [b];omega : b ≠ 0)
    dsimp [k];rw [pow_succ];dsimp [b] at *;omega
  have hD' : 3251*n < 1000*2^k := by
    have hb : b < 2^k := Nat.lt_pow_succ_log_self (by decide) b
    dsimp [b] at hb;omega
  let j := (3251*n*t)/(1000*2^k)
  have hlo : 1000*2^k*j ≤ 3251*n*t := Nat.mul_div_le _ _
  have hhi : 3251*n*t < 1000*2^k*(j+1) := Nat.lt_mul_div_succ _ (by positivity)
  have hlt : t < 2*(j+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3251*n)
    exact hhi.trans_le (by linarith only [Nat.mul_le_mul_right (j+1) hD])
  have hj : 3≤j := by omega
  have h1 := binary_density hn hk hD hD' (by omega) hlo hhi ((B_envelope j).2 hj)
  have h2 := binary_density hn hk hD hD' (by omega) hlo hhi (B_envelope j).1
  constructor
  · rw [pow_succ]
    linarith only [h1]
  · have hle := Nat.mul_le_mul_right (2^t*(largeBinary n t).card)
      (show t+1 ≤ 2*(j+1) by omega)
    linarith only [hle,h2]

private def smallB : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 12
  | 5 => 24
  | _ => 0

private lemma smallB_correct {j : ℕ} (h : j<6) : B j = smallB j := by
  have h1 : B 1 = 1 := B_power 0
  have h2 : B 2 = 2 := B_power 1
  have h4 : B 4 = 12 := B_power 2
  have h3 := B_leading 1 1 (by decide)
  have h5 := B_leading 2 1 (by decide)
  norm_num [h1,h2,h4] at h3 h5
  interval_cases j <;> simp [smallB,h1,h2,h3,h4,h5]

theorem B_five : B 5 = 24 := smallB_correct (by decide)

set_option maxHeartbeats 2000000 in
/-- Only bounded arithmetic for the 62 small prefix sizes. No entries
of A109812 are part of this check. -/
private lemma small_blocks : ∀ n : Fin 64, 2 ≤ n.val →
    ∃ k : Fin 10, ∃ j : Fin 6, 0 < k.val ∧ 0 < j.val ∧
      smallB j.val * n.val^(j.val+1) < (2*2^k.val)^j.val ∧
      1000*(j.val*2^k.val) ≤ 3251*n.val*n.val.log2 := by
  decide +kernel

/-- An explicit 3.251 bound, with no asymptotic exception. -/
theorem binary_prefix {n x : ℕ} (hn : 2 ≤ n) (hx : x ∈ seen n) :
    1000*x < 3251*n*Nat.log 2 n := by
  by_contra! hs
  by_cases h : 64 ≤ n
  · have ht : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) h
    have hb := (binary_frequency (by omega : 0<n) ht).1
    have hp : 0 < (largeBinary n (Nat.log 2 n)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hs⟩⟩
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).not_ge
      ((Nat.le_mul_of_pos_right _ hp).trans hb.le)
  obtain ⟨⟨k,_⟩,⟨j,hj⟩,hk,hj',hb,hu⟩ := small_blocks ⟨n,by omega⟩ hn
  dsimp at hk hj' hb hu
  rw [Nat.log2_eq_log_two] at hu
  rw [←smallB_correct hj] at hb
  have hlt : j*2^k ≤ x := Nat.le_of_mul_le_mul_left (hu.trans hs) (by decide : 0<1000)
  have hp : 0 < H n k j := card_pos.mpr
    ⟨x,mem_tailSet.mpr ⟨hx,(Nat.le_div_iff_mul_le (by positivity)).mpr hlt⟩⟩
  exact hb.not_ge ((Nat.le_mul_of_pos_right _ hp).trans (binary_tail (by omega) hk hj'))

theorem binary_bound (n : ℕ) (hn : 2 ≤ n) :
    1000 * a n < 3251*n*Nat.log 2 n :=
  binary_prefix hn (mem_seen.mpr ⟨n,le_rfl,v_pos_index (by omega)⟩)

/-- Subtract an iterated logarithm while retaining the improved leading
constant. The assertion is quantitative for every n ≥ 64. -/
theorem binary_loglog {n x : ℕ} (hn : 64 ≤ n) (hx : x ∈ seen n) :
    let L := Nat.log 2 n
    1000*x < 3251*n*(L+5-Nat.log 2 (L+1)) := by
  intro L
  let s := Nat.log 2 (L+1)
  let t := L+5-s
  have hL : 6 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have hs : 2^s ≤ L+1 := Nat.pow_log_le_self _ (by omega : L+1 ≠ 0)
  have hl : 2*s ≤ 2^s := by
    suffices hu : ∀ r : ℕ, 2*r ≤ 2^r from hu s
    intro r
    induction r with
    | zero => decide
    | succ r ih =>
      by_cases h : r=0
      · subst r;decide
      rw [pow_succ];omega
  have ht : 6 ≤ t := by dsimp [t];omega
  have hn' : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hb : 8*n ≤ (t+1)*2^t := by
    have he : t+s=L+5 := by dsimp [t];omega
    apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
    calc
      _ ≤ 2*(8*2^(L+1)) := by omega
      _ = 2^(t+s) := by rw [he,pow_add,pow_add];ring
      _ = 2^s*2^t := by rw [add_comm,pow_add]
      _ ≤ (2*(t+1))*2^t := Nat.mul_le_mul_right _ (by dsimp [t];omega)
      _ = _ := by ring
  by_contra! h
  have hp : 0 < (largeBinary n t).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  exact (binary_frequency (by omega : 0<n) ht).2.not_ge (hb.trans (Nat.le_mul_of_pos_right _ hp))

end A109812Tail

theorem OMA.solution : OMA.R_oeis_a109812_R2_H1_R2.H1 := by
  exact A109812Tail.upper_frequency
