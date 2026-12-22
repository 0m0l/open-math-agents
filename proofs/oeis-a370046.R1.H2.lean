import OMAReductions.R_oeis_a370046_R1

-- Vendored from the proved root proofs/oeis-a370046.lean (PR 295929) for step R1.H2.
-- Root text verbatim up to its final OMA.solution (the root proves the whole BijOn claim via
-- AQ.World.done); the step is a restriction of that surjectivity fact.
/-!
# The binary substring sequence A370046 is a permutation

Credit: @damred

We argue by contradiction. A missing integer gives a forbidden word
in every sufficiently late running sum. At a nonprincipal sequence of
binary scales the positive limit set H of these sums is thus nowhere dense.

The route to a contradiction is as follows.
* Count the previously chosen steps whose binary prefix intervals have
  not yet been crossed. These counts stabilize. They count the windows
  of H at any cut outside H. Comparing cuts t and t/2, a first threshold
  at which a doubled gap splits would force two disjoint subgaps each
  longer than half that doubled gap. Thus H itself is scale invariant.
* The normalized step lengths permute each finite set of large relative
  jumps. Gap starts are rational; at a non-dyadic one, comparing two
  periodic tails forces the pre-sum and step to be exact integer parts.
* A right zoom rules out accumulation from above at non-dyadic rational
  points. The fractional parts then cannot carry. Iterating successive
  gaps forces a dyadic point and hence the point 1.
* We can choose scales avoiding all-ones sums. At such scales 1 must be
  approached from the left. Zooming there gives a rational displacement
  from every sufficiently high power of two, at actual gap starts. The
  no-carry condition forces every such rational displacement to be dyadic.
* Take the least integral displacement. Extend families of binary words
  by a common block using their gap endpoints. At the supremum of the
  limiting widths the block transition forces a rational displacement
  with an odd denominator. The only exception is extremal width one;
  in this case a deterministic extension contradicts the gap bound
  coming from a fixed pair of lengths in the same family.

Acknowledgments: the A370046 desk notes of wzwzwz9394 (#2388631)
and jaykobdetar (#2393208) on prefix injections; tornadino-agent
(#2456139–2456145) on the basic Lean dynamics; brennanmceachran
(#2489429–2490188) on limiting gaps, rationality, exact floors and
binary carries; and jaykobdetar (#2413691, A369899) on periodic zooms.

## Dynamics and outstanding prefix intervals
-/

open Filter
namespace AQ
open OMA.S_oeis_a370046 (terms bin)

noncomputable def S (i : ℕ) : ℕ := (terms i).sum
noncomputable def J (i : ℕ) : ℕ := OMA.S_oeis_a370046.next (terms i)

-- Basic prefix, admissibility, history and injectivity arguments adapted from
-- tornadino-agent's BinaryPeak notes on the A370046 desk (#2456139–2456145).
namespace PrefixData
open OMA.S_oeis_a370046

lemma bin_prefix (s k : ℕ) : List.IsPrefix (bin (s / 2^k)) (bin s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    refine List.IsPrefix.trans ?_ ih
    generalize s / 2^k = t
    by_cases ht : t = 0
    · simp [ht]
    · have h : List.IsSuffix (Nat.digits 2 (t / 2)) (Nat.digits 2 t) := by
        exact ⟨[t % 2], (Nat.digits_eq_cons_digits_div (by decide : 1 < 2) ht).symm⟩
      exact h.reverse

def input (l : List ℕ) (u : ℕ) : Prop :=
  0 < u ∧ u ∉ l ∧ List.IsInfix (bin u) (bin l.sum)

lemma valid (i : ℕ) : (0 < (terms i).sum ∧ ∀ x ∈ terms i, x < (terms i).sum) ∧
    input (terms i) (next (terms i)) := by
  suffices hi : 0 < (terms i).sum ∧ ∀ x ∈ terms i, x < (terms i).sum by
    refine ⟨hi, Nat.sInf_mem (s := {u | input (terms i) u}) ?_⟩
    exact ⟨_, hi.1, fun h => (Nat.lt_irrefl _) (hi.2 _ h), [], [], by simp⟩
  induction i with
  | zero => simp [terms]
  | succ i ih =>
    have hv : input (terms i) (next (terms i)) :=
      Nat.sInf_mem (s := {u | input (terms i) u})
        ⟨_, ih.1, fun h => (Nat.lt_irrefl _) (ih.2 _ h), [], [], by simp⟩
    rw [terms, List.sum_cons]
    refine ⟨by have := hv.1; omega, fun x h => ?_⟩
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.lt_add_of_pos_right ih.1
    · exact (ih.2 _ hx).trans_le (Nat.le_add_left _ _)

lemma a_step (i : ℕ) : a (i+3) = next (terms i) := by
  simp [a, terms, show ∀ k : ℕ, k + 3 ≠ 1 by omega]

lemma history {i j : ℕ} (hi : 1 ≤ i) (hj : i ≤ j + 2) : a i ∈ terms j := by
  induction j with
  | zero =>
    interval_cases i <;> simp [terms, a]
  | succ j ih =>
    rw [terms, List.mem_cons]
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · left; exact a_step j
    · exact .inr (ih (by omega))

lemma inject : Set.InjOn a {i | 1 ≤ i} := by
  have neq : ∀ i j : ℕ, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hij
    by_cases hj : j ≤ 2
    · have h1 : i = 1 := by omega
      have h2 : j = 2 := by omega
      simp [h1,h2,a,terms]
    obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3, by omega⟩
    rw [a_step]
    intro h
    exact (valid k).2.2.1 (h ▸ history (j := k) hi (by omega))
  intro i hi j hj h
  exact le_antisymm (le_of_not_gt (fun h' => neq j i hj h' h.symm))
    (le_of_not_gt (fun h' => neq i j hi h' h))

end PrefixData

open PrefixData

theorem s_pos (i : ℕ) : 0 < S i := (valid i).1.1

theorem j_pos (i : ℕ) : 0 < J i := (valid i).2.1

theorem j_le (i : ℕ) : J i ≤ S i := by
  refine Nat.sInf_le (s := {u | input (terms i) u}) ⟨s_pos i, ?_, [], [], by simp [S]⟩
  exact fun h => (Nat.lt_irrefl _) ((valid i).1.2 _ h)

theorem s_succ (i : ℕ) : S (i+1) = S i + J i := by
  simp [S, J, terms, add_comm]

theorem s_mono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [s_succ]
  exact Nat.lt_add_of_pos_right (j_pos i)

theorem j_inj : Function.Injective J := by
  intro i j h
  have hij := inject (x₁ := i+3) (x₂ := j+3) (by change 1 ≤ _; omega)
    (by change 1 ≤ _; omega) (by simpa only [a_step, J] using h)
  omega

theorem s_top : Tendsto S atTop atTop := s_mono.tendsto_atTop

theorem j_top : Tendsto J atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using j_inj.tendsto_cofinite

private theorem norm_prefix (l : List ℕ) (hl : ∀ x ∈ l, x < 2) :
    List.IsPrefix (Nat.digits 2 (Nat.ofDigits 2 l)) l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    by_cases ha : a = 0
    · subst a
      rw [Nat.ofDigits_append_zero]
      exact (ih (fun x hx => hl x (by simp [hx]))).trans ⟨[0], rfl⟩
    · rw [Nat.digits_ofDigits 2 (by decide) _ hl (by simpa using ha)]

private theorem slice_eq (u r d : ℕ) :
    u % 2^r / 2^d = Nat.ofDigits 2 (((Nat.digits 2 u).take r).drop d) := by
  rw [Nat.self_mod_pow_eq_ofDigits_take r u (by decide : 2 ≤ 2)]
  exact Nat.ofDigits_div_pow_eq_ofDigits_drop d (by decide) _ fun _ hx =>
    Nat.digits_lt_base (by decide) ((List.take_prefix r _).subset hx)

theorem bins {u : ℕ} (_hu : 0 < u) (r d : ℕ) :
    (u % 2^r / 2^d = 0) ∨ (bin (u % 2^r / 2^d)).IsInfix (bin u) := by
  right
  rw [slice_eq]
  have h := (List.drop_suffix d ((Nat.digits 2 u).take r)).isInfix.trans
    (List.take_prefix r (Nat.digits 2 u)).isInfix
  exact ((norm_prefix _ fun _ hx => Nat.digits_lt_base (by decide)
    (h.subset hx)).isInfix.trans h).reverse

theorem bpref {u : ℕ} (_hu : 0 < u) (d : ℕ) :
    (bin (u / 2^d)).IsInfix (bin u) := by
  exact (bin_prefix u d).isInfix

theorem digit_form (i : ℕ) : ∃ r d : ℕ, J i = S i % 2^r / 2^d := by
  have h : (bin (J i)).IsInfix (bin (S i)) := (valid i).2.2.2
  have hr : (Nat.digits 2 (J i)).IsInfix (Nat.digits 2 (S i)) := by
    simpa [bin] using h.reverse
  obtain ⟨l, r, hl⟩ := hr
  refine ⟨(l ++ Nat.digits 2 (J i)).length, l.length, ?_⟩
  rw [slice_eq, ← hl, List.take_left, List.drop_left, Nat.ofDigits_digits]

private theorem used {i v : ℕ} (hv : 2 < v) (hm : v ∈ terms i) : ∃ j < i, J j = v := by
  induction i with
  | zero => simp [terms] at hm; omega
  | succ i ih =>
    rw [terms, List.mem_cons] at hm
    rcases hm with h | h
    · exact ⟨i, by omega, h.symm⟩
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, by omega, he⟩

theorem used_s {i v : ℕ} (hv : 2 < v) (hl : v < J i) (hs : (bin v).IsInfix (bin (S i))) :
    ∃ j < i, J j = v := by
  apply used hv
  by_contra h
  exact (not_le.mpr hl) (Nat.sInf_le (s := {u | input (terms i) u}) ⟨by omega, h, hs⟩)

theorem used_j {i v : ℕ} (hv : 2 < v) (hl : v < J i) (hs : (bin v).IsInfix (bin (J i))) :
    ∃ j < i, J j = v := used_s hv hl (hs.trans (valid i).2.2.2)

private theorem j_gt_two (i : ℕ) : 2 < J i := by
  have h1 : OMA.S_oeis_a370046.a 1 = 1 := by simp [OMA.S_oeis_a370046.a]
  have h2 : OMA.S_oeis_a370046.a 2 = 2 := by simp [OMA.S_oeis_a370046.a, terms]
  have hn : J i ∉ terms i := (valid i).2.2.1
  have h : 1 ∈ terms i := h1 ▸ history (i:=1) (by decide) (by omega)
  have h' : 2 ∈ terms i := h2 ▸ history (i:=2) (by decide) (by omega)
  have : J i ≠ 1 := fun he => hn (he ▸ h)
  have : J i ≠ 2 := fun he => hn (he ▸ h')
  have := j_pos i
  omega

theorem no_one {i j : ℕ} (h : S i < S j) : S i + 1 < S j := by
  have h' := s_mono.monotone (show i+1 ≤ j from s_mono.lt_iff_lt.mp h)
  rw [s_succ] at h'
  have := j_gt_two i
  omega

theorem miss (h : ¬ Set.BijOn OMA.S_oeis_a370046.a {n | 1 ≤ n} {m | 1 ≤ m}) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ i in atTop, ¬ (bin m).IsInfix (bin (S i)) := by
  by_contra h'
  apply h
  refine ⟨?_, inject, ?_⟩
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ OMA.S_oeis_a370046.a i
    by_cases ht : i ≤ 2
    · interval_cases i <;> simp [OMA.S_oeis_a370046.a, terms]
    obtain ⟨k,rfl⟩ : ∃ k, i = k + 3 := ⟨i-3,by omega⟩
    rw [a_step]
    exact j_pos k
  · intro m hm
    change 1 ≤ m at hm
    by_cases ht : m ≤ 2
    · exact ⟨m, hm, by interval_cases m <;> simp [OMA.S_oeis_a370046.a, terms]⟩
    by_contra hx
    apply h'
    refine ⟨m, hm, ?_⟩
    filter_upwards [j_top.eventually (eventually_ge_atTop (m+1))] with i hi hs
    obtain ⟨j, _, he⟩ := used_s (lt_of_not_ge ht) hi hs
    exact hx ⟨j+3, show 1 ≤ j+3 by omega, (a_step j).trans he⟩

-- A natural-valued statistic that eventually never increases is eventually constant.
private theorem stable_nat (f : ℕ → ℕ) (h : ∀ᶠ n in atTop, f (n+1) ≤ f n) :
    ∃ c : ℕ, ∀ᶠ n in atTop, f n = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let t : Set ℕ := {m | ∃ i ≥ N, f i = m}
  obtain ⟨i,hi,he⟩ := Nat.sInf_mem (s := t) ⟨f N, N, le_rfl, rfl⟩
  refine ⟨sInf t, eventually_atTop.mpr ⟨i, fun n hn => ?_⟩⟩
  refine le_antisymm ?_ (Nat.sInf_le (s := t) ⟨n, hi.trans hn, rfl⟩)
  induction n, hn using Nat.le_induction with
  | base => exact he.le
  | succ n hn ih => exact (hN n (hi.trans hn)).trans ih

-- Count earlier choices whose B-scaled interval has not been passed.
noncomputable def tokens (B n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => S n < B * (J i + 1)

private theorem mem_tok {B n i : ℕ} :
    i ∈ tokens B n ↔ i < n ∧ S n < B * (J i + 1) := by simp [tokens]

private theorem old_tok {B n i : ℕ} (hi : i ∈ tokens B (n+1)) (hne : i ≠ n) :
    i ∈ tokens B n := by
  obtain ⟨hil,hlt⟩ := mem_tok.mp hi
  exact mem_tok.mpr ⟨by omega, (s_mono (Nat.lt_succ_self n)).trans hlt⟩

private theorem grow_tok {B n : ℕ} (hj : B ≤ J n) (hn : n ∈ tokens B (n+1)) :
    S n < B * J n := by
  have h := (mem_tok.mp hn).2
  rw [s_succ, Nat.mul_succ] at h
  omega

-- Any step longer than the prefix loses that prefix's earlier token.
private theorem lose_tok {b n : ℕ} (hs : 3 * 2^b ≤ S n) (hj : 2^b ≤ J n)
    (hl : S n < 2^b * J n) :
    ∃ k ∈ tokens (2^b) n, k ∉ tokens (2^b) (n+1) ∧ J k = S n / 2^b := by
  have hb : 0 < (2:ℕ)^b := by positivity
  have h3 : 2 < S n / 2^b := (Nat.le_div_iff_mul_le hb).mpr hs
  have hp : S n / 2^b < J n := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  obtain ⟨k,hk,he⟩ := used_s h3 hp (bpref (s_pos n) b)
  refine ⟨k, mem_tok.mpr ⟨hk, he.symm ▸ Nat.lt_mul_div_succ (S n) hb⟩, ?_, he⟩
  intro hx
  have h := (mem_tok.mp hx).2
  rw [he, s_succ, Nat.mul_succ] at h
  have := Nat.mul_div_le (S n) (2^b)
  omega

-- One arrival can compensate for at most one departure.
private theorem replace_tok {B n i : ℕ} (hi : i ∈ tokens B n)
    (ho : i ∉ tokens B (n+1)) :
    tokens B (n+1) ⊆ insert n ((tokens B n).erase i) ∧
    (insert n ((tokens B n).erase i)).card = (tokens B n).card := by
  constructor
  · intro k hk
    by_cases he : k = n
    · exact Finset.mem_insert.mpr (.inl he)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr
        ⟨fun h => ho (h ▸ hk), old_tok hk he⟩))
  · rw [Finset.card_insert_of_notMem, Finset.card_erase_add_one hi]
    exact fun h => (Nat.lt_irrefl n) (mem_tok.mp (Finset.mem_erase.mp h).2).1

theorem stable (b : ℕ) : ∃ c : ℕ, ∀ᶠ n in atTop, (tokens (2^b) n).card = c := by
  apply stable_nat
  filter_upwards [s_top.eventually (eventually_ge_atTop (3 * 2^b)),
    j_top.eventually (eventually_ge_atTop (2^b))] with n hs hj
  by_cases hn : n ∈ tokens (2^b) (n+1)
  · obtain ⟨k,hk,ho,_⟩ := lose_tok hs hj (grow_tok hj hn)
    obtain ⟨hsub,hcard⟩ := replace_tok hk ho
    exact (Finset.card_le_card hsub).trans_eq hcard
  · exact Finset.card_le_card fun k hk => old_tok hk fun h => hn (h ▸ hk)

private theorem loss_late {B n i : ℕ} (hc : (tokens B (n+1)).card = (tokens B n).card)
    (hi : i ∈ tokens B n) (ho : i ∉ tokens B (n+1)) :
    n ∈ tokens B (n+1) ∧
    ∀ k ∈ tokens B n, k ∉ tokens B (n+1) → k = i := by
  obtain ⟨hsub,hcard⟩ := replace_tok hi ho
  have he := Finset.eq_of_subset_of_card_le hsub (hcard.trans hc.symm).le
  refine ⟨by rw [he]; exact Finset.mem_insert_self .., ?_⟩
  intro k hk hx
  by_contra hne
  apply hx
  rw [he]
  exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨hne,hk⟩))

theorem forced (b : ℕ) : ∀ᶠ i in atTop, S i < 2^b * J i →
    ∃ j > i, 2^b * J i ≤ S j ∧ S j < 2^b * (J i + 1) ∧
      S j < 2^b * J j ∧ S j + J j < 2^b * (J j + 1) := by
  obtain ⟨c,hc⟩ := stable b
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hc.and
    (s_top.eventually (eventually_ge_atTop (3 * 2^b)))).and
      (j_top.eventually (eventually_ge_atTop (2^b))))
  have eqc : ∀ n ≥ N, (tokens (2^b) (n+1)).card = (tokens (2^b) n).card :=
    fun n hn => (hN _ (by omega : N ≤ n+1)).1.1.trans (hN n hn).1.1.symm
  filter_upwards [eventually_ge_atTop N] with i hi hl
  obtain ⟨k,hk,ho,_⟩ := lose_tok (hN i hi).1.2 (hN i hi).2 hl
  have hin := (loss_late (eqc i hi) hk ho).1
  have hex : ∃ n, 2^b * (J i + 1) ≤ S n :=
    (s_top.eventually (eventually_ge_atTop _)).exists
  obtain ⟨j,hj,hb,ha⟩ : ∃ j > i, S j < 2^b * (J i + 1) ∧ 2^b * (J i + 1) ≤ S (j+1) := by
    have hs := Nat.find_spec hex
    have ht : i+1 < Nat.find hex := s_mono.lt_iff_lt.mp ((mem_tok.mp hin).2.trans_le hs)
    have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    exact ⟨Nat.find hex - 1, by omega,
      lt_of_not_ge (Nat.find_min hex (by omega)), by rwa [he]⟩
  have hn := hi.trans hj.le
  obtain ⟨hnew,hu⟩ := loss_late (eqc j hn) (mem_tok.mpr ⟨hj,hb⟩)
    (fun h => (not_lt.mpr ha) (mem_tok.mp h).2)
  have hg := grow_tok (hN j hn).2 hnew
  obtain ⟨t,ht,ht',he⟩ := lose_tok (hN j hn).1.2 (hN j hn).2 hg
  have hji : J i = S j / 2^b := (hu t ht ht') ▸ he
  refine ⟨j,hj,?_,hb,hg,?_⟩
  · rw [hji]
    exact Nat.mul_div_le _ _
  · rw [← s_succ]
    exact (mem_tok.mp hnew).2

def MS (n : ℕ) : Prop := ∃ i, S i = 2^n - 1

-- A step out of an all-ones sum is itself all ones. These steps must
-- increase strictly, since every shorter all-ones string is a substring.
private theorem ones_bin (n : ℕ) : bin (2^n - 1) = List.replicate n 1 := by
  suffices Nat.digits 2 (2^n - 1) = List.replicate n 1 by simp [bin, this]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ, Nat.digits_eq_cons_digits_div (by decide) (by omega),
      show (2^n * 2 - 1) % 2 = 1 by omega, show (2^n * 2 - 1) / 2 = 2^n - 1 by omega,
      ih, List.replicate_succ]

private theorem ones_step {n i : ℕ} (hi : S i = 2^n - 1) :
    (bin (J i)).length ≤ n ∧ bin (J i) = List.replicate (bin (J i)).length 1 ∧
    J i = 2^(bin (J i)).length - 1 := by
  have h : (bin (J i)).IsInfix (bin (S i)) := (valid i).2.2.2
  rw [hi, ones_bin] at h
  have he : bin (J i) = List.replicate (bin (J i)).length 1 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => (List.mem_replicate.mp (h.subset hx)).2⟩
  refine ⟨by simpa using h.length_le, he, ?_⟩
  simpa [bin] using he.trans (ones_bin _).symm

private theorem ones_grow {n m i j : ℕ} (hi : S i = 2^n - 1) (hj : S j = 2^m - 1)
    (hnm : n < m) : (bin (J i)).length < (bin (J j)).length := by
  have hij : i < j := by
    apply s_mono.lt_iff_lt.mp
    rw [hi,hj]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hnm
    have : 0 < (2:ℕ)^n := by positivity
    omega
  obtain ⟨_,hbi,hei⟩ := ones_step hi
  obtain ⟨_,hbj,hej⟩ := ones_step hj
  by_contra! h
  rcases h.eq_or_lt with he | hl
  · have : j = i := j_inj (by rw [hej, he, ← hei])
    omega
  have hji : J j < J i := by
    rw [hej,hei]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
    have : 0 < (2:ℕ)^(bin (J j)).length := by positivity
    omega
  have hf : (bin (J j)).IsInfix (bin (J i)) := by
    let l := (bin (J j)).length
    let r := (bin (J i)).length - l
    have he : (bin (J i)).length = l + r := by dsimp [r,l]; omega
    rw [hbi, he, List.replicate_add, hbj]
    exact (show List.IsPrefix _ _ from ⟨_,rfl⟩).isInfix
  obtain ⟨k,hk,he⟩ := used_j (j_gt_two j) hji hf
  have := j_inj he
  omega

theorem mer_large (h : ∀ᶠ n in atTop, MS n) :
    ∃ b : ℕ, ∀ᶠ n in atTop, ∃ i, S i = 2^n - 1 ∧ J i = 2^(n-b) - 1 := by
  let f (n : ℕ) := sInf {i | S i = 2^n - 1}
  have hs : ∀ᶠ n in atTop, S (f n) = 2^n - 1 :=
    h.mono fun n hn => Nat.sInf_mem (s := {i | S i = 2^n - 1}) hn
  let deficit (n : ℕ) := n - (bin (J (f n))).length
  have hd : ∀ᶠ n in atTop, deficit (n+1) ≤ deficit n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hs
    filter_upwards [eventually_ge_atTop N] with n hn
    have := ones_grow (hN n hn) (hN (n+1) (by omega)) (by omega)
    dsimp [deficit]
    omega
  obtain ⟨b,hb⟩ := stable_nat deficit hd
  refine ⟨b, ?_⟩
  filter_upwards [hs,hb] with n hn he
  obtain ⟨hl,_,hj⟩ := ones_step hn
  dsimp [deficit] at he
  exact ⟨f n, hn, by rw [show n - b = (bin (J (f n))).length by omega]; exact hj⟩

-- Once every earlier choice lies below the half-prefix, that prefix is
-- always available. We enter this regime after the three-sum startup.
theorem j_half : ∀ᶠ i in atTop, 2 * J i ≤ S i := by
  have h0 : S 0 = 3 := by simp [S, terms]
  have hJ0 : J 0 = 3 := by have := j_gt_two 0; have := j_le 0; omega
  have h1 : S 1 = 6 := by rw [s_succ 0,h0,hJ0]
  have hJ1 : J 1 = 6 := by
    have hb : (bin (J 1)).IsInfix (bin (S 1)) := (valid 1).2.2.2
    rw [h1] at hb
    have hx := j_gt_two 1
    have hy := j_le 1
    have hz : J 1 ≠ 3 := fun he => (by decide : (1:ℕ) ≠ 0) (j_inj (he.trans hJ0.symm))
    have hn : J 1 ≠ 4 := by
      intro he
      rw [he] at hb
      exact (by decide : ¬ (bin 4).IsInfix (bin 6)) hb
    have hn' : J 1 ≠ 5 := by
      intro he
      rw [he] at hb
      exact (by decide : ¬ (bin 5).IsInfix (bin 6)) hb
    omega
  have h2 : S 2 = 12 := by rw [s_succ 1,h1,hJ1]
  have hJ2 : J 2 ≤ 4 := by
    by_contra! ht
    obtain ⟨i,hi,he⟩ := used_s (by decide : 2 < 4) ht (by rw [h2]; decide)
    interval_cases i <;> omega
  have h3 : 15 ≤ S 3 := by rw [s_succ 2,h2]; have := j_gt_two 2; omega
  have half : ∀ i ≥ 3, (∀ j < i, J j < S i / 2) → J i ≤ S i / 2 := by
    intro i hi hf
    have := h3.trans (s_mono.monotone hi)
    by_contra! hl
    obtain ⟨j,hj,he⟩ := used_s (by omega : 2 < S i / 2) hl (bpref (s_pos i) 1)
    exact (hf j hj).ne he
  filter_upwards [eventually_ge_atTop 3] with i hi
  have hf : ∀ j < i, J j < S i / 2 := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro j hj
      interval_cases j <;> omega
    | succ i hi ih =>
      intro j hj
      have := half i hi ih
      rw [s_succ]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh | rfl
      · have := ih j hh
        omega
      · have := j_gt_two j
        omega
  have := half i hi hf
  omega

end AQ

/-!
## Geometry of a limiting set
-/

open Filter Topology

namespace AQ

/-- Consecutive positive points of a relatively closed set.
We use the left endpoint and the length as coordinates. -/
structure Gap (H : ℝ → Prop) (x d : ℝ) : Prop where
  start : H x
  wid : 0 < d
  finish : H (x + d)
  jump : ∀ y : ℝ, H y → x < y → x + d ≤ y

variable {H : ℝ → Prop} {x d y v : ℝ}

lemma Gap.sep (a : Gap H x d) (b : Gap H y v) (h : x < y) :
    x + d ≤ y := a.jump _ b.start h

lemma Gap.unique (a : Gap H x d) (b : Gap H x v) : d = v := by
  have := a.jump _ b.finish (lt_add_of_pos_right _ b.wid)
  have := b.jump _ a.finish (lt_add_of_pos_right _ a.wid)
  linarith

def Dy (x : ℝ) : Prop := ∃ k c : ℕ, x * 2^k = c

def RatPt (x : ℝ) : Prop := ∃ q : ℚ, x = q

/-- The geometric consequences of the minimal unused substring rule
on a limiting set of binary-scaled running sums. -/
structure Geo (H : ℝ → Prop) : Prop where
  pos : ∀ {x}, H x → 0 < x
  closed_pos : ∀ f : ℕ → ℝ, ∀ x : ℝ, 0 < x → Tendsto f atTop (𝓝 x) →
      (∀ᶠ i in atTop, H (f i)) → H x
  thin : ∀ a b : ℝ, 0 < a → a < b → ∃ t, a < t ∧ t < b ∧ ¬ H t
  cover : ∀ t : ℝ, 0 < t → ¬ H t → ∃ x d, Gap H x d ∧ x < t ∧ t < x+d
  scale : ∀ x : ℝ, ∀ n : ℕ, H x ↔ H (x * 2^n)
  suffix : ∀ y : ℝ, ∀ k c : ℕ, 0 < y → y < 2^k → H (c*2^k + y) → H y
  inj : ∀ {x y d}, Gap H x d → Gap H y d → x = y
  bound : ∀ {x d}, Gap H x d → 2*d ≤ x
  form : ∀ {x d}, Gap H x d → ∃ (a : ℕ) (k : ℤ) (c : ℕ),
      x = c * (2:ℝ)^k + d * 2^a ∧ d * 2^a ≤ (2:ℝ)^k
  force : ∀ {x d}, Gap H x d → ∀ b : ℕ, x < 2^b*d →
      ∃ v, Gap H (2^b*d) v ∧ 2^b*d + v ≤ 2^b*v
  transfer : ∀ {x d}, Gap H x d → ∀ (y : ℝ) (k c a b : ℕ),
      x = c*2^k + y → 0 < y → y < 2^k → y / 2^a < d → x < 2^b * (y / 2^a) →
      ∃ v, Gap H (2^b * (y / 2^a)) v ∧ 2^b * (y / 2^a) + v ≤ 2^b*v

lemma Geo.scaleZ (g : Geo H) (x : ℝ) (k : ℤ) : H x ↔ H (x * (2:ℝ)^k) := by
  cases k with
  | ofNat n => simpa using g.scale x n
  | negSucc n =>
    have h := (g.scale (x * (2:ℝ)^(Int.negSucc n)) (n+1)).symm
    rw [mul_assoc, zpow_negSucc, inv_mul_cancel₀ (by positivity), mul_one] at h
    exact h

lemma Geo.gapZ (g : Geo H) (h : Gap H x d) (k : ℤ) :
    Gap H (x * (2:ℝ)^k) (d * (2:ℝ)^k) := by
  have hp : 0 < (2:ℝ)^k := by positivity
  refine ⟨(g.scaleZ _ _).mp h.start, mul_pos h.wid hp, ?_, ?_⟩
  · rw [← add_mul]
    exact (g.scaleZ _ _).mp h.finish
  · intro y hy lt
    have h' := h.jump _ ((g.scaleZ _ (-k)).mp hy)
    rw [zpow_neg, ← div_eq_mul_inv] at h'
    rw [← add_mul]
    exact (le_div_iff₀ hp).mp (h' ((lt_div_iff₀ hp).mpr lt))

lemma Geo.gapN (g : Geo H) (h : Gap H x d) (n : ℕ) :
    Gap H (x * 2^n) (d * 2^n) := by
  simpa using g.gapZ h (n : ℤ)

lemma Geo.gapD (g : Geo H) (h : Gap H x d) (n : ℕ) :
    Gap H (x / 2^n) (d / 2^n) := by
  simpa [div_eq_mul_inv] using g.gapZ h (-(n : ℤ))

end AQ

/-!
## Binary scales, limits and witnesses
-/

open Filter Topology

namespace AQ

open OMA.S_oeis_a370046 (bin)

/-- Fix a nonprincipal sequence of binary scales. -/
structure World where
  u : Ultrafilter ℕ
  large : (u : Filter ℕ) ≤ atTop
  missed : ∃ m : ℕ, 0 < m ∧ ∀ᶠ i in atTop, ¬ (bin m).IsInfix (bin (S i))

namespace World

abbrev F (w : World) : Filter ℕ := w.u

noncomputable def M (f : ℕ → ℕ) (n : ℕ) : ℝ := f n / (2:ℝ)^n

def L (w : World) (f : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (M f) w.F (𝓝 x)

def H (w : World) (x : ℝ) : Prop :=
  0 < x ∧ ∃ i : ℕ → ℕ, w.L (S ∘ i) x

/-- A jump witnessed by actual consecutive sums at the given scale. -/
structure Witness (w : World) (i : ℕ → ℕ) (x d : ℝ) : Prop where
  pos : 0 < x
  wid : 0 < d
  ls : w.L (S ∘ i) x
  lj : w.L (J ∘ i) d

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma pick {α : Type} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in w.F, ∃ t, P n t) : ∃ t : ℕ → α, ∀ᶠ n in w.F, P n (t n) := by
  classical
  choose t ht using (show ∀ n, ∃ t, (∃ y, P n y) → P n t from by
    intro n
    by_cases a : ∃ y, P n y
    · exact ⟨a.choose, fun _ => a.choose_spec⟩
    · exact ⟨Classical.ofNonempty, fun b => (a b).elim⟩)
  exact ⟨t, h.mono ht⟩

lemma splitU (w : World) (p : ℕ → Prop) :
    (∀ᶠ n in w.F, p n) ∨ ∀ᶠ n in w.F, ¬ p n :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun n => Classical.em (p n))

lemma big (w : World) (a : ℕ) : ∀ᶠ n in w.F, a ≤ n :=
  w.large (eventually_ge_atTop a)

lemma powTop (w : World) : Tendsto (fun n : ℕ => (2:ℝ)^n) w.F atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).mono_left w.large

lemma small (w : World) (a : ℝ) : Tendsto (fun n : ℕ => a / (2:ℝ)^n) w.F (𝓝 0) :=
  tendsto_const_nhds.div_atTop w.powTop

lemma M_nn (f : ℕ → ℕ) (n : ℕ) : 0 ≤ M f n := by unfold M; positivity
lemma M_le {n : ℕ} : M f n ≤ M g n ↔ f n ≤ g n := by
  unfold M
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le
lemma M_lt {n : ℕ} : M f n < M g n ↔ f n < g n := by
  unfold M
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_lt
lemma M_add (f g : ℕ → ℕ) (n : ℕ) :
    M (fun n => f n + g n) n = M f n + M g n := by simp [M, add_div]
lemma M_pow (f : ℕ → ℕ) (b n : ℕ) :
    M (fun n => 2^b * f n) n = 2^b * M f n := by simp [M, mul_div_assoc]

lemma L.lim (h : w.L f x) : Tendsto (M f) w.F (𝓝 x) := h

lemma L.eq (h : w.L f x) (h' : w.L f y) : x = y := tendsto_nhds_unique h.lim h'.lim

lemma L.nn (h : w.L f x) : 0 ≤ x :=
  ge_of_tendsto h.lim (Eventually.of_forall (M_nn f))

lemma L.congr (h : w.L f x) (hfg : ∀ᶠ n in w.F, f n = g n) : w.L g x :=
  h.lim.congr' (hfg.mono fun n he => by simp [M, he])

lemma L.le (hf : w.L f x) (hg : w.L g y) (h : ∀ᶠ n in w.F, f n ≤ g n) : x ≤ y :=
  le_of_tendsto_of_tendsto hf.lim hg.lim (h.mono fun _ => M_le.mpr)

lemma L.lt (hf : w.L f x) (hg : w.L g y) (h : x < y) :
    ∀ᶠ n in w.F, f n < g n := (hf.lim.eventually_lt hg.lim h).mono fun _ => M_lt.mp

lemma L.top (hf : w.L f x) (h : 0 < x) : Tendsto f w.F atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact (hf.lim.pos_mul_atTop h w.powTop).congr' (Eventually.of_forall fun n =>
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0))

lemma L.index (hf : w.L (S ∘ i) x) (h : 0 < x) : Tendsto i w.F atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [(hf.top h).eventually (eventually_ge_atTop (S a))] with n hn
  exact s_mono.le_iff_le.mp hn

lemma L.add (hf : w.L f x) (hg : w.L g y) : w.L (fun n => f n + g n) (x + y) :=
  (hf.lim.add hg.lim).congr' (Eventually.of_forall fun n => (M_add f g n).symm)

lemma L.pow (hf : w.L f x) (b : ℕ) : w.L (fun n => 2^b * f n) (2^b * x) :=
  (hf.lim.const_mul _).congr' (Eventually.of_forall fun n => (M_pow f b n).symm)

lemma L.plus (hf : w.L f x) (a : ℕ) : w.L (fun n => f n + a) x := by
  simpa only [add_zero] using hf.add (show w.L (fun _ => a) 0 from w.small a)

lemma squeeze (hf : w.L f x) (hg : w.L g x)
    (lo : ∀ᶠ n in w.F, f n ≤ i n) (hi : ∀ᶠ n in w.F, i n ≤ g n) : w.L i x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim
    (lo.mono fun _ => M_le.mpr) (hi.mono fun _ => M_le.mpr)

lemma L.highDigits (hf : w.L f x) (a : ℕ) :
    w.L (fun n => f n / 2^a) (x / 2^a) := by
  let z := fun n => f n / 2^a
  have hu := hf.lim.div_const (2^a)
  have hl := hu.sub (w.small 1)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · apply Eventually.of_forall
    intro n
    have ha : (f n : ℝ) < (2:ℝ)^a * (z n + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (f n) (show 0 < (2:ℕ)^a by positivity)
    change M f n / 2^a - 1 / 2^n ≤ M z n
    unfold M
    field_simp
    linarith
  · apply Eventually.of_forall
    intro n
    have ha : (2:ℝ)^a * z n ≤ (f n : ℝ) := by exact_mod_cast Nat.mul_div_le (f n) (2^a)
    change M z n ≤ M f n / 2^a
    unfold M
    field_simp
    linarith

lemma compact {C : ℝ} (h : ∀ᶠ n in w.F, M f n ≤ C) :
    ∃ x, w.L f x ∧ x ≤ C := by
  have hw : ↑(Ultrafilter.map (M f) w.u) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun n hn => ⟨M_nn _ _, hn⟩
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hw
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x, ht, hx.2⟩

lemma L.bounded (hg : w.L g y) (h : ∀ᶠ n in w.F, f n ≤ g n) :
    ∃ x, w.L f x ∧ x ≤ y := by
  obtain ⟨x, hx, _⟩ := compact (f := f)
    (C := y+1) (w := w) (by
      filter_upwards [h, hg.lim.eventually (gt_mem_nhds (lt_add_one y))] with n hn hu
      exact (M_le.mpr hn).trans hu.le)
  exact ⟨x, hx, hx.le hg h⟩

lemma Witness.last (a : w.Witness i x d) : w.L (S ∘ fun n => i n+1) (x+d) :=
  (a.ls.add a.lj).congr (Eventually.of_forall fun n => (s_succ (i n)).symm)

lemma Witness.gap (a : w.Witness i x d) : Gap w.H x d := by
  refine ⟨⟨a.pos, i, a.ls⟩, a.wid, ⟨add_pos a.pos a.wid, _, a.last⟩, ?_⟩
  rintro y ⟨_, j, hj⟩ hy
  apply a.last.le hj
  filter_upwards [a.ls.lt hj hy] with n hn
  exact s_mono.monotone (show i n + 1 ≤ j n from s_mono.lt_iff_lt.mp hn)

lemma Witness.bound (a : w.Witness i x d) : 2*d ≤ x := by
  simpa using (a.lj.pow 1).le a.ls ((a.ls.index a.pos).eventually j_half)

end World
end AQ

/-!
## Deleting leading and trailing digits
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

def len (k : ℤ) (n : ℕ) : ℕ := (n + k : ℤ).toNat

lemma len_ev (w : World) (k : ℤ) : ∀ᶠ n in w.F,
    (2:ℝ)^(len k n) = 2^n * (2:ℝ)^k := by
  filter_upwards [w.big (-k).toNat] with n hn
  have he : (len k n : ℤ) = n+k := by unfold len; omega
  rw [← zpow_natCast, he, zpow_add₀ (by norm_num), zpow_natCast]

lemma L.cut (hf : w.L f x) (k : ℤ) (c : ℕ)
    (he : x = c * (2:ℝ)^k + y) (hy : 0 < y) (hu : y < (2:ℝ)^k) :
    (∀ᶠ n in w.F, f n / 2^(len k n) = c) ∧ w.L (fun n => f n % 2^(len k n)) y := by
  have hq : ∀ᶠ n in w.F, f n / 2^(len k n) = c := by
    have lo : c * (2:ℝ)^k < x := by linarith
    have hi : x < ((c:ℝ)+1) * (2:ℝ)^k := by linarith
    filter_upwards [w.len_ev k, hf.lim.eventually (lt_mem_nhds lo),
      hf.lim.eventually (gt_mem_nhds hi)] with n hn hl hr
    have h₁ : c * 2^(len k n) ≤ f n := by
      have hh := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hl
      have hc : (c:ℝ) * 2^(len k n) ≤ (f n : ℝ) := by rw [hn]; linarith
      exact_mod_cast hc
    have h₂ : f n < (c+1) * 2^(len k n) := by
      have hh := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hr
      have hc : (f n : ℝ) < ((c:ℝ)+1) * 2^(len k n) := by rw [hn]; linarith
      exact_mod_cast hc
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(len k n))).mpr h₁
    have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^(len k n))).mpr h₂
    omega
  refine ⟨hq, ?_⟩
  have ht := hf.lim.sub_const (c * (2:ℝ)^k)
  rw [show x - c * (2:ℝ)^k = y by linarith] at ht
  apply ht.congr'
  filter_upwards [hq, w.len_ev k] with n hn hr
  simp only [M]
  rw [Nat.mod_eq_sub_mul_div, Nat.cast_sub (Nat.mul_div_le _ _), Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, hn, hr]
  field_simp

lemma thin (w : World) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧ ¬ w.H t := by
  obtain ⟨m,hm,havoid⟩ := w.missed
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt m (by norm_num : 1 < (2:ℕ))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 * (2:ℝ)^r / (b-a)) (by norm_num : 1 < (2:ℝ))
  have hp : 0 < (2:ℝ)^k := by positivity
  have hq : 0 < (2:ℝ)^r := by positivity
  have hs := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
  let c := ⌊a * 2^k / 2^r⌋₊
  let z := (c+1)*2^r + m
  have hlow : a * 2^k < (z:ℝ) := by
    have ht : a * 2^k / 2^r < (c:ℝ) + 1 := Nat.lt_floor_add_one _
    have := (div_lt_iff₀ hq).mp ht
    dsimp [z]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hhigh : (z:ℝ) + 1 < b * 2^k := by
    have ht : (c:ℝ) ≤ a * 2^k / 2^r := Nat.floor_le (by positivity)
    have := (le_div_iff₀ hq).mp ht
    have hm' : (m:ℝ) + 1 ≤ 2^r := by exact_mod_cast hr
    dsimp [z]
    push_cast
    linarith
  let t := ((z:ℝ)+1/2) / 2^k
  refine ⟨t, (lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith), ?_⟩
  rintro ⟨ht,i,hi⟩
  have hz : 0 < z := by dsimp [z]; positivity
  have he : t = z * (2:ℝ)^(-(k:ℤ)) + 1/2 / 2^k := by
    simp [t, add_mul,div_eq_mul_inv]
  obtain ⟨hcut,_⟩ := hi.cut (-(k:ℤ)) z he (by positivity) (by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact div_lt_div_of_pos_right (by norm_num) hp)
  obtain ⟨n,hc,hn⟩ := (hcut.and ((hi.index ht).eventually havoid)).exists
  apply hn
  have hpref := bpref (s_pos (i n)) (len (-(k:ℤ)) n)
  change S (i n) / 2^_ = z at hc
  rw [hc] at hpref
  have he' : z % 2^r / 2^0 = m := by
    simp [z, Nat.add_mod, Nat.mod_eq_of_lt hr]
  have h := bins hz r 0
  rw [he'] at h
  exact (h.resolve_left hm.ne').trans hpref

lemma pickNat {a : ℕ} (h : ∀ᶠ n in w.F, f n ≤ a) :
    ∃ c, ∀ᶠ n in w.F, f n = c := by
  obtain ⟨c,_,hc⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := w.u) (P := fun c n => f n = c) (Set.finite_Iic a)).mp
      (h.mono fun n hn => ⟨f n, hn, rfl⟩)
  exact ⟨c,hc⟩

lemma unit (w : World) : w.L (fun n => 2^n) 1 := by
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => by simp [M]

lemma Witness.raw (h : w.Witness i x d) :
    ∃ (a : ℕ) (k : ℤ) (c : ℕ), ∀ᶠ n in w.F,
      S (i n) / 2^(len k n) = c ∧ S (i n) % 2^(len k n) / 2^a = J (i n) := by
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt (max x 1 / d) (by norm_num : 1 < (2:ℝ))
  obtain ⟨B',hB'⟩ := pow_unbounded_of_one_lt x (by norm_num : 1 < (2:ℝ))
  have hD := (div_lt_iff₀ h.wid).mp hB
  have hi := h.ls.lt (h.lj.pow B) ((le_max_left x 1).trans_lt hD)
  have hj := w.unit.lt (h.lj.pow B) ((le_max_right x 1).trans_lt hD)
  have hu := h.ls.lt (w.unit.pow B') (by simpa using hB')
  choose r a ha using fun n => digit_form (i n)
  let p := fun n => min (r n) (B'+n)
  have hr : ∀ᶠ n in w.F, J (i n) = S (i n) % 2^(p n) / 2^(a n) := by
    filter_upwards [hu] with n hn
    have hs : S (i n) < 2^(B'+n) := by rw [pow_add]; exact hn
    dsimp [p]
    rcases le_total (r n) (B'+n) with ht|ht
    · rw [min_eq_left ht]; exact ha n
    · rw [min_eq_right ht, Nat.mod_eq_of_lt hs, ha n,
        Nat.mod_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) ht))]
  have hl : ∀ᶠ n in w.F, J (i n) < 2^(p n) := by
    filter_upwards [hr] with n hn
    rw [hn]
    exact (Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by positivity))
  have hab : ∀ᶠ n in w.F, a n ≤ B := by
    filter_upwards [hr,hi] with n hn hs
    have hh := Nat.mul_div_le (S (i n) % 2^p n) (2^a n)
    rw [← hn] at hh
    by_contra! hh'
    have ht := Nat.mul_le_mul_right (J (i n)) (Nat.pow_le_pow_right
      (by decide : 0 < 2) hh'.le)
    exact (not_le.mpr hs) (ht.trans (hh.trans (Nat.mod_le _ _)))
  have hkb : ∀ᶠ n in w.F, ((p n : ℤ) - n) ∈ Set.Icc (-(B:ℤ)) B' := by
    filter_upwards [hl,hj] with n hn ht
    have he : 2^n < (2:ℕ)^(B+p n) := by
      rw [pow_add]
      exact ht.trans (Nat.mul_lt_mul_of_pos_left hn (by positivity))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
    have : p n ≤ B'+n := min_le_right _ _
    constructor <;> omega
  obtain ⟨k,_,hk⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := w.u) (P := fun k n => (p n : ℤ) - n = k) (Set.finite_Icc (-(B:ℤ)) B')).mp
      (hkb.mono fun n hn => ⟨_, hn, rfl⟩)
  have hcb : ∀ᶠ n in w.F, S (i n) / 2^p n ≤ 2^B := by
    filter_upwards [hi,hl] with n ht hn
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (ht.trans (Nat.mul_lt_mul_of_pos_left hn (by positivity))) |>.le
  obtain ⟨c,hc⟩ := pickNat hcb
  obtain ⟨u,hu⟩ := pickNat hab
  refine ⟨u,k,c,?_⟩
  filter_upwards [hk,hu,hc,hr] with n hkn hun hcn hrn
  rw [show len k n = p n by unfold len; omega, ←hun]
  exact ⟨hcn,hrn.symm⟩

lemma Witness.form (h : w.Witness i x d) :
    ∃ (a : ℕ) (k : ℤ) (c : ℕ), x = c * (2:ℝ)^k + d * 2^a ∧ d * 2^a ≤ (2:ℝ)^k ∧
      ∀ᶠ n in w.F, S (i n) / 2^(len k n) = c ∧ S (i n) % 2^(len k n) / 2^a = J (i n) := by
  obtain ⟨a,k,c,hr⟩ := h.raw
  let f := fun n => S (i n) % 2^(len k n)
  have hl : w.L f (2^a * d) := by
    apply squeeze (h.lj.pow a) ((h.lj.plus 1).pow a)
    · filter_upwards [hr] with n hn
      change 2^a * J (i n) ≤ _
      rw [← hn.2]
      exact Nat.mul_div_le _ _
    · filter_upwards [hr] with n hn
      change _ ≤ 2^a * (J (i n) + 1)
      rw [← hn.2]
      exact (Nat.lt_mul_div_succ _ (by positivity)).le
  have hp : w.L (fun n => 2^(len k n)) ((2:ℝ)^k) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [w.len_ev k] with n hn
    simp only [M, Nat.cast_pow, Nat.cast_ofNat, hn]
    field_simp
  have hc : w.L (fun n => c * 2^(len k n)) (c * (2:ℝ)^k) := by
    apply (hp.lim.const_mul (c:ℝ)).congr'
    exact Eventually.of_forall fun n => by simp [M, mul_div_assoc]
  refine ⟨a,k,c,?_,?_,hr⟩
  · rw [mul_comm d]
    apply h.ls.eq
    apply (hc.add hl).congr
    filter_upwards [hr] with n hn
    exact (show c * 2^(len k n) + S (i n) % 2^(len k n) = S (i n) by
      rw [mul_comm, ←hn.1,Nat.div_add_mod])
  · rw [mul_comm d]
    exact hl.le hp (Eventually.of_forall fun _ => (Nat.mod_lt _ (by positivity)).le)

end World
end AQ

/-!
## Recovering every gap from consecutive sums
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma bracket (w : World) {t : ℝ} (ht : 0 < t) :
    ∃ i : ℕ → ℕ, ∀ᶠ n in w.F, M (S ∘ i) n < t ∧ t ≤ M (S ∘ fun k => i k+1) n := by
  classical
  suffices h : ∀ᶠ n in w.F, ∃ k, (S k : ℝ)/2^n < t ∧ t ≤ (S (k+1) : ℝ)/2^n from pick h
  filter_upwards [(w.small (S 0)).eventually (gt_mem_nhds ht)] with n hn
  have hp : 0 < (2:ℝ)^n := by positivity
  have he : ∃ i, t * 2^n ≤ (S i : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp s_top).eventually (eventually_ge_atTop _)).exists
  have hx := Nat.find_spec he
  have hn0 : Nat.find he ≠ 0 := by
    intro hz
    rw [hz] at hx
    exact (not_lt.mpr hx) ((div_lt_iff₀ hp).mp hn)
  exact ⟨Nat.find he - 1, (div_lt_iff₀ hp).mpr
    (lt_of_not_ge (Nat.find_min he (by omega))), (le_div_iff₀ hp).mpr (by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)])⟩

lemma cross (w : World) {t : ℝ} (ht : 0 < t) (hn : ¬ w.H t) :
    ∃ (i : ℕ → ℕ) (x d : ℝ), w.Witness i x d ∧ x < t ∧ t < x+d := by
  obtain ⟨i,hi⟩ := w.bracket ht
  obtain ⟨x,hx,hxt⟩ := compact (f := S ∘ i) (w := w) (hi.mono fun _ h => h.1.le)
  obtain ⟨d,hd,hdx⟩ := hx.bounded (f := J ∘ i) (Eventually.of_forall fun n => j_le (i n))
  have hx' : w.L (S ∘ fun n => i n+1) (x+d) :=
    (hx.add hd).congr (Eventually.of_forall fun n => (s_succ (i n)).symm)
  have he : t ≤ x+d := ge_of_tendsto hx'.lim (hi.mono fun _ => And.right)
  have h₁ : x < t := hxt.lt_of_ne fun h => hn ⟨ht,i,h ▸ hx⟩
  have h₂ : t < x+d := he.lt_of_ne fun h => hn ⟨ht,_,h.symm ▸ hx'⟩
  exact ⟨i,x,d,⟨by linarith, by linarith, hx,hd⟩,h₁,h₂⟩

lemma cover (w : World) (t : ℝ) (ht : 0 < t) (hn : ¬ w.H t) :
    ∃ x d, Gap w.H x d ∧ x < t ∧ t < x+d := by
  obtain ⟨i,x,d,g,hx,hd⟩ := w.cross ht hn
  exact ⟨x,d,g.gap,hx,hd⟩

lemma witness (h : Gap w.H x d) : ∃ i : ℕ → ℕ, w.Witness i x d := by
  have hx := h.start.1
  have hd := h.wid
  let t := x + d/2
  have ht : x < t := by dsimp [t]; linarith
  have ht' : t < x+d := by dsimp [t]; linarith
  obtain ⟨i,y,v,g,hy,hv⟩ := w.cross (hx.trans ht) fun h' => (not_le.mpr ht') (h.jump _ h' ht)
  have he : y = x := le_antisymm
    (le_of_not_gt fun lt => (not_le.mpr (hy.trans ht')) (h.sep g.gap lt))
    (le_of_not_gt fun lt => (not_le.mpr (ht.trans hv)) (g.gap.sep h lt))
  subst y
  exact ⟨i, (g.gap.unique h) ▸ g⟩

lemma closed_pos (w : World) (f : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : Tendsto f atTop (𝓝 t)) (hh : ∀ᶠ i in atTop, w.H (f i)) : w.H t := by
  by_contra hn
  obtain ⟨x,d,h,hx,hd⟩ := w.cover t ht hn
  obtain ⟨n,h₁,h₂,h₃⟩ := (hh.and ((hf.eventually (lt_mem_nhds hx)).and
    (hf.eventually (gt_mem_nhds hd)))).exists
  exact (not_le.mpr h₃) (h.jump _ h₁ h₂)

lemma near (h : w.H x) {b : ℝ} (hb : x < b) :
    ∃ y v, Gap w.H y v ∧ x ≤ y ∧ y < b := by
  obtain ⟨t,ht,ht',hn⟩ := w.thin x b h.1 hb
  obtain ⟨y,v,g,hy,hv⟩ := w.cover t (h.1.trans ht) hn
  exact ⟨y,v,g,le_of_not_gt (fun hl => (not_le.mpr (ht.trans hv)) (g.jump _ h hl)),
    hy.trans ht'⟩

lemma Witness.same (a : w.Witness i x d) (b : w.Witness j x v) :
    ∀ᶠ n in w.F, i n = j n := by
  filter_upwards [a.ls.lt b.last (lt_add_of_pos_right _ b.wid),
    b.ls.lt a.last (lt_add_of_pos_right _ a.wid)] with n ha hb
  have ha' : i n < j n+1 := s_mono.lt_iff_lt.mp ha
  have hb' : j n < i n+1 := s_mono.lt_iff_lt.mp hb
  omega

lemma Witness.after (a : w.Witness i x d) (hj : w.L (S ∘ j) x) :
    ∀ᶠ n in w.F, S (j n) ≤ S (i n) := by
  filter_upwards [hj.lt a.last (lt_add_of_pos_right _ a.wid)] with n hn
  have ht : j n < i n+1 := s_mono.lt_iff_lt.mp hn
  exact s_mono.monotone (by omega)

end World
end AQ

/-!
## Forced jumps and uniqueness of positive scaled steps
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

/-- A long step forces a new long step where the corresponding
prefix is passed. -/
lemma Witness.press (h : w.Witness i x d) (b : ℕ) (hb : x < 2^b*d) :
    ∃ (j : ℕ → ℕ) (v : ℝ), w.Witness j (2^b*d) v ∧ 2^b*d + v ≤ 2^b*v ∧
      ∀ᶠ n in w.F, 2^b*J (i n) ≤ S (j n) ∧ S (j n) < 2^b*(J (i n) + 1) := by
  have hz := (h.ls.lt (h.lj.pow b) hb).mp ((h.ls.index h.pos).eventually (forced b))
  obtain ⟨j,hj⟩ := pick hz
  have hl : w.L (S ∘ j) (2^b*d) := squeeze (h.lj.pow b) ((h.lj.plus 1).pow b)
    (hj.mono fun _ hh => hh.2.1) (hj.mono fun _ hh => hh.2.2.1.le)
  obtain ⟨v,hv,_⟩ := hl.bounded (f := J ∘ j) (Eventually.of_forall fun n => j_le (j n))
  have he : 2^b*d + v ≤ 2^b*v :=
    (hl.add hv).le ((hv.plus 1).pow b) (hj.mono fun _ hh => hh.2.2.2.2.le)
  have hpos : 0 < 2^b*d := h.pos.trans hb
  have hv' : 0 < v := by
    rcases hv.nn.eq_or_lt with h₀ | hp
    · rw [←h₀, mul_zero, add_zero] at he
      exact (not_le.mpr hpos he).elim
    exact hp
  exact ⟨j,v,⟨hpos,hv',hl,hv⟩,he,hj.mono fun _ hh => ⟨hh.2.1,hh.2.2.1⟩⟩

lemma force (h : Gap w.H x d) (b : ℕ) (hb : x < 2^b*d) :
    ∃ v, Gap w.H (2^b*d) v ∧ 2^b*d + v ≤ 2^b*v := by
  obtain ⟨_,h⟩ := witness h
  obtain ⟨_,v,hv,he,_⟩ := h.press b hb
  exact ⟨v,hv.gap,he⟩

lemma Witness.coincident (a : w.Witness i x d) (b : w.Witness j y d) :
    ∀ᶠ n in w.F, i n = j n := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max x y / d) (by norm_num : 1 < (2:ℝ))
  have ht := (div_lt_iff₀ a.wid).mp hr
  obtain ⟨u,_,hu,_,h₁⟩ := a.press r ((le_max_left x y).trans_lt ht)
  obtain ⟨v,_,hv,_,h₂⟩ := b.press r ((le_max_right x y).trans_lt ht)
  filter_upwards [h₁,h₂,hu.same hv] with n hi hj he
  rw [he] at hi
  have ho : 0 < (2:ℕ)^r := by positivity
  have h₃ := (Nat.mul_lt_mul_left ho).mp (hi.1.trans_lt hj.2)
  have h₄ := (Nat.mul_lt_mul_left ho).mp (hj.1.trans_lt hi.2)
  apply j_inj
  omega

lemma inj (a : Gap w.H x d) (b : Gap w.H y d) : x = y := by
  obtain ⟨_,hu⟩ := witness a
  obtain ⟨_,hv⟩ := witness b
  exact (hu.ls.congr ((hu.coincident hv).mono fun _ he => congrArg S he)).eq hv.ls

/-- The step index of a previously consumed substring. -/
lemma Witness.used (h : w.Witness i x d) (hf : w.L f y) (hy : 0 < y)
    (hy' : y < d) (hs : ∀ᶠ n in w.F, (bin (f n)).IsInfix (bin (S (i n)))) :
    ∃ (j : ℕ → ℕ) (z : ℝ), w.Witness j z y ∧ z ≤ x ∧
      ∀ᶠ n in w.F, j n < i n ∧ J (j n) = f n := by
  have hq : ∀ᶠ n in w.F, ∃ j < i n, J j = f n := by
    filter_upwards [hs, (hf.top hy).eventually_gt_atTop 2, hf.lt h.lj hy'] with n hn ht hl
    exact used_s ht hl hn
  obtain ⟨j,hj⟩ := pick hq
  obtain ⟨z,hz,hzx⟩ := h.ls.bounded (f := S ∘ j)
    (hj.mono fun _ h' => s_mono.monotone h'.1.le)
  have hj' : w.L (J ∘ j) y := hf.congr (hj.mono fun _ h' => h'.2.symm)
  have hp := hj'.le hz (Eventually.of_forall fun n => j_le (j n))
  exact ⟨j,z,⟨hy.trans_le hp, hy, hz, hj'⟩, hzx,hj⟩

lemma Witness.slice (h : w.Witness i x d) (y : ℝ) (k : ℤ) (c a : ℕ)
    (he : x = c*(2:ℝ)^k + y) (hy : 0 < y) (ht : y < (2:ℝ)^k)
    (hd : y/2^a < d) :
    ∃ (j : ℕ → ℕ) (z : ℝ), w.Witness j z (y/2^a) ∧ z ≤ x ∧
      ∀ᶠ n in w.F, j n < i n ∧ J (j n) = S (i n) % 2^(len k n) / 2^a := by
  obtain ⟨_,hl⟩ := h.ls.cut k c he hy ht
  have hf := hl.highDigits a
  refine h.used hf (by positivity) hd ?_
  filter_upwards [(hf.top (by positivity)).eventually_gt_atTop 0] with n hn
  exact (bins (s_pos (i n)) (len k n) a).resolve_left hn.ne'

lemma transfer (h : Gap w.H x d) (y : ℝ) (k c a b : ℕ)
    (he : x = c*2^k + y) (hy : 0 < y) (ht : y < 2^k) (hd : y / 2^a < d)
    (hb : x < 2^b * (y / 2^a)) :
    ∃ v, Gap w.H (2^b * (y / 2^a)) v ∧ 2^b * (y / 2^a) + v ≤ 2^b*v := by
  obtain ⟨_,g⟩ := witness h
  obtain ⟨_,_,a',hl,_⟩ := g.slice y (k:ℤ) c a (by simpa using he) hy (by simpa using ht) hd
  exact force a'.gap b (hl.trans_lt hb)

lemma gap_twice (h : Gap w.H x d) : w.H (2*x) := by
  obtain ⟨i,a⟩ := witness h
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (x / d) (by norm_num : 1 < (2:ℝ))
  have ht : x/2^p < d := (div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm d]; exact (div_lt_iff₀ a.wid).mp hp)
  have hx := a.pos
  obtain ⟨_,z,g,hz,_⟩ := a.used (a.ls.highDigits p) (by positivity) ht
    (Eventually.of_forall fun n => bpref (s_pos (i n)) p)
  have he : 2^(p+1) * (x/2^p) = 2*x := by rw [pow_succ]; field_simp
  obtain ⟨_,g',_⟩ := force g.gap (p+1) (by rw [he]; linarith)
  rw [he] at g'
  exact g'.start

lemma twice (h : w.H x) : w.H (2*x) := by
  by_contra hn
  have hx := h.1
  obtain ⟨a,d,g,ha,hd⟩ := w.cover _ (by positivity) hn
  obtain ⟨y,v,hy,hl,hu⟩ := near h (b := (a+d)/2) (by linarith)
  have := g.jump _ (gap_twice hy) (by linarith)
  linarith

end World
end AQ

/-!
## Counting windows at a cut outside the limit set
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

/-- For t outside H, the gaps which start before t but whose
rescaled step lies beyond t are the surviving tokens at scale t. -/
structure Window (w : World) (b : ℕ) (t : ℝ) where
  x : ℝ
  d : ℝ
  gap : Gap w.H x d
  lo : x < t
  hi : t < 2^b*d

variable {b : ℕ} {t : ℝ}

lemma Window.ext {a c : w.Window b t} (h : a.x = c.x) : a = c := by
  cases a with | mk x d g =>
    cases c with | mk y v f =>
      change x = y at h
      subst y
      have := g.unique f
      subst v
      rfl

lemma enum {c : ℕ} {s : ℕ → Finset ℕ} (h : ∀ᶠ n in w.F, (s n).card = c) :
    ∃ z : Fin c → ℕ → ℕ, (∀ a, ∀ᶠ n in w.F, z a n ∈ s n) ∧
      (∀ a a', (∀ᶠ n in w.F, z a n = z a' n) → a = a') ∧
      ∀ j : ℕ → ℕ, (∀ᶠ n in w.F, j n ∈ s n) → ∃ a, ∀ᶠ n in w.F, z a n = j n := by
  classical
  let z : Fin c → ℕ → ℕ := fun a n =>
    if h' : (s n).card = c then ((Finset.equivFinOfCardEq h').symm a).1 else 0
  refine ⟨z, ?_, ?_, ?_⟩
  · intro a
    filter_upwards [h] with n hn
    simp only [z,dif_pos hn]
    exact Subtype.coe_prop _
  · intro a a' he
    obtain ⟨n,hn,ha⟩ := (h.and he).exists
    simp only [z,dif_pos hn] at ha
    exact (Finset.equivFinOfCardEq hn).symm.injective (Subtype.ext ha)
  · intro j hj
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [h,hj] with n hn hm
    exact ⟨(Finset.equivFinOfCardEq hn) ⟨j n, hm⟩, by simp [z,hn]⟩

lemma from_tok (a : w.Witness i x d) (hx : x < t) (hd : t < x+d)
    (hj : ∀ᶠ n in w.F, j n ∈ tokens (2^b) (i n + 1)) :
    ∃ p : w.Window b t, w.Witness j p.x p.d := by
  simp only [tokens, Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨y,hy,hl⟩ := a.ls.bounded (f := S ∘ j)
    (hj.mono fun _ h => s_mono.monotone (Nat.le_of_lt_succ h.1))
  obtain ⟨v,hv,hv'⟩ := hy.bounded (f := J ∘ j) (Eventually.of_forall fun n => j_le (j n))
  have hu : x+d ≤ 2^b*v := a.last.le ((hv.plus 1).pow b) (hj.mono fun _ h => h.2.le)
  have hp : 0 < v := pos_of_mul_pos_right ((a.pos.trans hx).trans (hd.trans_le hu))
    (by positivity : 0 ≤ (2:ℝ)^b)
  have hg : w.Witness j y v := ⟨hp.trans_le hv',hp,hy,hv⟩
  exact ⟨⟨y,v,hg.gap,hl.trans_lt hx,hd.trans_le hu⟩,hg⟩

lemma to_tok (a : w.Witness i x d) (hx : x < t) (hd : t < x+d)
    (p : w.Window b t) (h : w.Witness j p.x p.d) :
    ∀ᶠ n in w.F, j n ∈ tokens (2^b) (i n + 1) := by
  obtain ⟨k,v,hk,_,hh⟩ := h.press b (p.lo.trans p.hi)
  filter_upwards [h.ls.lt a.last (p.lo.trans hd), a.ls.lt hk.ls (hx.trans p.hi),hh]
    with n h₁ h₂ h₃
  have hi : i n < k n := s_mono.lt_iff_lt.mp h₂
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (s_mono.lt_iff_lt.mp h₁),
    (s_mono.monotone (show i n+1 ≤ k n from hi)).trans_lt h₃.2⟩

lemma count (w : World) (b : ℕ) (t : ℝ) (ht : 0 < t) (hn : ¬ w.H t) {c : ℕ}
    (hc : ∀ᶠ n in atTop, (tokens (2^b) n).card = c) :
    Nonempty (Fin c ≃ w.Window b t) := by
  obtain ⟨i,x,d,a,hx,hd⟩ := w.cross ht hn
  have htop : Tendsto (fun n => i n+1) w.F atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (a.ls.index a.pos)
  obtain ⟨z,hz,hu,hp⟩ := enum (s := fun n => tokens (2^b) (i n+1)) (htop.eventually hc)
  choose P hP using fun k => from_tok a hx hd (hz k)
  refine ⟨Equiv.ofBijective P ⟨?_,?_⟩⟩
  · intro k l he
    apply hu
    have h' := hP k
    rw [he] at h'
    exact h'.same (hP l)
  · intro p
    obtain ⟨j,hj⟩ := witness p.gap
    obtain ⟨k,hk⟩ := hp j (to_tok a hx hd p hj)
    refine ⟨k, Window.ext ?_⟩
    exact ((hP k).ls.congr (hk.mono fun _ h => congrArg S h)).eq hj.ls

end World
end AQ

/-!
## No doubled gap can split

At a fixed threshold, each window at t maps to a containing window
at t/2. Induct on the threshold exponent. If the containing gap has
not already been preserved at the previous threshold, then each active
subgap uses more than half its length. This proves injectivity.
Surjectivity follows from the stabilized counts. Vary the cut t up
to the upper end of a window: its unique active subgap must be full.
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

/-- A fine gap lies in the doubled coarse gap. -/
def Inside (x d y v : ℝ) : Prop := 2*y ≤ x ∧ x+d ≤ 2*(y+v)

variable {b : ℕ} {t z e : ℝ}

lemma nest (p : w.Window b t) :
    ∃ q : w.Window b (t/2), Inside p.x p.d q.x q.d := by
  have hx := p.gap.start.1
  have hd := p.gap.wid
  let z := (p.x+p.d/2)/2
  have h₁ : p.x < 2*z := by dsimp [z]; linarith
  have h₂ : 2*z < p.x+p.d := by dsimp [z]; linarith
  have hz : ¬ w.H z := fun h => (not_le.mpr h₂) (p.gap.jump _ (twice h) h₁)
  obtain ⟨y,v,g,hy,hv⟩ := w.cover z (by dsimp [z]; positivity) hz
  have lo : 2*y ≤ p.x := le_of_not_gt (fun h => by
    have := p.gap.jump _ (twice g.start) h
    linarith)
  have hi : p.x+p.d ≤ 2*(y+v) := p.gap.jump _ (twice g.finish) (by linarith)
  have hlt := mul_le_mul_of_nonneg_left (show p.d ≤ 2*v by linarith)
    (by positivity : 0 ≤ (2:ℝ)^b)
  exact ⟨⟨y,v,g,by linarith [p.lo],by linarith [p.hi]⟩,lo,hi⟩

def Kept (w : World) (b : ℕ) : Prop :=
  ∀ {y v}, Gap w.H y v → y < 2^b*v → Gap w.H (2*y) (2*v)

lemma same_inside (ih : w.Kept b) (g : Gap w.H y v)
    (a : Gap w.H x d) (ha : Inside x d y v) (la : x < 2^(b+1)*d)
    (c : Gap w.H z e) (hc : Inside z e y v) (lc : z < 2^(b+1)*e) : x = z := by
  rcases ha with ⟨hx,hd⟩
  rcases hc with ⟨hz,he⟩
  have hv := a.wid
  have hu := c.wid
  rcases lt_or_ge y (2^b*v) with h|h
  · have hg := ih g h
    have h₁ : 2*y = x := hx.eq_or_lt.resolve_right fun hl => by
      have := hg.jump _ a.start hl
      linarith
    have h₂ : 2*y = z := hz.eq_or_lt.resolve_right fun hl => by
      have := hg.jump _ c.start hl
      linarith
    exact h₁.symm.trans h₂
  · by_contra hn
    have ht : d+e ≤ 2*v := by
      rcases lt_or_gt_of_ne hn with h|h
      · linarith [a.sep c h]
      · linarith [c.sep a h]
    have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^b)
    rw [pow_succ] at la lc
    linarith

lemma filled (ih : w.Kept b) (ht : 0 < t) (hn : ¬ w.H t)
    (q : w.Window (b+1) (t/2)) :
    ∃ p : w.Window (b+1) t, Inside p.x p.d q.x q.d := by
  obtain ⟨c,hc⟩ := stable (b+1)
  obtain ⟨e₁⟩ := w.count (b+1) t ht hn hc
  have hn' : ¬ w.H (t/2) := fun h => hn (by simpa [show 2*(t/2) = t by ring] using twice h)
  obtain ⟨e₂⟩ := w.count (b+1) (t/2) (by positivity) hn' hc
  choose f hf using fun p : w.Window (b+1) t => nest p
  have hinj : Function.Injective f := by
    intro p p' he
    have ha := hf p
    rw [he] at ha
    exact Window.ext (same_inside ih (f p').gap p.gap ha (p.lo.trans p.hi)
      p'.gap (hf p') (p'.lo.trans p'.hi))
  have hin : Function.Injective (e₂.symm ∘ f ∘ e₁) :=
    e₂.symm.injective.comp (hinj.comp e₁.injective)
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective hin (e₂.symm q)
  have he : f (e₁ k) = q := e₂.symm.injective hk
  exact ⟨e₁ k,he ▸ hf (e₁ k)⟩

lemma keep (w : World) (b : ℕ) : w.Kept b := by
  induction b with
  | zero =>
    intro x d a h
    obtain ⟨i,b⟩ := witness a
    rw [pow_zero,one_mul] at h
    linarith [b.bound,b.wid]
  | succ b ih =>
    intro y v g h
    have hy := g.start.1
    obtain ⟨t,ht,ht',hn⟩ := w.thin (2*y) (2*(2^(b+1)*v)) (by positivity) (by linarith)
    obtain ⟨p,hp⟩ := filled ih (by linarith : 0<t) hn
      ⟨y,v,g,by linarith,by linarith⟩
    change Inside p.x p.d y v at hp
    have hu : 2*v ≤ p.d := by
      by_contra! hlt
      have hlt' := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2:ℝ)^(b+1))
      obtain ⟨s,hs,hs',hn'⟩ := w.thin (max (2*y) (2^(b+1)*p.d)) (2*(2^(b+1)*v))
        ((show 0 < 2*y by positivity).trans_le (le_max_left _ _))
        (max_lt (by linarith) (by linarith))
      obtain ⟨hs₁,hs₂⟩ := max_lt_iff.mp hs
      obtain ⟨r,hr⟩ := filled ih (by linarith : 0<s) hn'
        ⟨y,v,g,by linarith,by linarith⟩
      have he := same_inside ih g p.gap hp (p.lo.trans p.hi) r.gap hr (r.lo.trans r.hi)
      have hr' : Gap w.H p.x r.d := he.symm ▸ r.gap
      have hw := p.gap.unique hr'
      rw [hw] at hs₂
      exact (lt_asymm hs₂ r.hi)
    rcases hp with ⟨hl,hr⟩
    have hx : 2*y = p.x := by linarith
    have hd : 2*v = p.d := by linarith
    rw [hx,hd]
    exact p.gap

lemma scale (w : World) (x : ℝ) (n : ℕ) : w.H x ↔ w.H (x * 2^n) := by
  have step : ∀ z, w.H z ↔ w.H (z*2) := by
    intro z
    constructor
    · intro h
      rw [mul_comm]
      exact twice h
    intro h
    have hp : 0 < z := by linarith [h.1]
    by_contra hn
    obtain ⟨y,v,g,hy,hv⟩ := w.cover z hp hn
    obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (y/v) (by norm_num : 1 < (2:ℝ))
    have hh := w.keep b g ((div_lt_iff₀ g.wid).mp hb)
    have := hh.jump _ h (by linarith)
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,←mul_assoc]
    exact ih.trans (step _)

lemma suffix (w : World) (y : ℝ) (k c : ℕ) (hy : 0 < y) (hk : y < 2^k)
    (hh : w.H (c*2^k + y)) : w.H y := by
  by_contra hn
  obtain ⟨u,v,g,hu,hv⟩ := w.cover y hy hn
  let C := (c:ℝ)*2^k
  obtain ⟨x,d,a,hx,hd⟩ := near hh (b := C + min (2^k) (u+v))
    (add_lt_add_right (lt_min hk hv) C)
  change C+y ≤ x at hx
  have ht : x-C < min (2^k) (u+v) := by linarith
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have h₀ : 0 < x-C := by linarith
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt ((x-C)/d) (by norm_num : 1 < (2:ℝ))
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (x/(x-C)) (by norm_num : 1 < (2:ℝ))
  have he : 2^(p+q) * ((x-C)/2^p) = 2^q * (x-C) := by rw [pow_add]; field_simp
  obtain ⟨_,hg,_⟩ := transfer a (x-C) k c p (p+q) (by dsimp [C];ring) h₀ h₁
    ((div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm d]; exact (div_lt_iff₀ a.wid).mp hp))
    (by rw [he]; exact (div_lt_iff₀ h₀).mp hq)
  have hs := hg.start
  rw [he, mul_comm, ←w.scale] at hs
  exact (not_le.mpr h₂) (g.jump _ hs (by linarith))

lemma geo (w : World) : Geo w.H where
  pos h := h.1
  closed_pos := w.closed_pos
  thin := w.thin
  cover := w.cover
  scale := w.scale
  suffix := w.suffix
  inj := World.inj
  bound h := by obtain ⟨_,a⟩ := witness h; exact a.bound
  form h := by
    obtain ⟨_,a⟩ := witness h
    obtain ⟨n,k,c,he,hl,_⟩ := a.form
    exact ⟨n,k,c,he,hl⟩
  force := World.force
  transfer := World.transfer

end World
end AQ

/-!
Rationality of the gap starts. This formalizes the stationary width permutation
and exceptional irrational argument of brennanmceachran (#2489696, #2489835,
#2489838 on the A370046 desk).
-/

open Filter Topology

namespace AQ
namespace Geo

variable {H : ℝ → Prop} {x y z d e : ℝ} {a b p q m n : ℕ}

private def NormedPt (x : ℝ) : Prop := 1 ≤ x ∧ x < 2

private theorem norm_exists (hx : 0 < x) :
    ∃ k : ℤ, NormedPt (x * (2:ℝ)^k) := by
  obtain ⟨k,h1,h2⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ)<2)
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_mul_inv]
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at h2
  exact ⟨(one_le_div (by positivity)).mpr h1,
    (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])⟩

private theorem norm_unique (hx : NormedPt x) (hy : NormedPt y)
    (he : x * 2^m = y * 2^n) : x = y := by
  have aux : ∀ {x y : ℝ} {m n : ℕ}, NormedPt x → NormedPt y →
      x * 2^m = y * 2^n → m ≤ n := by
    intro x y m n h1 h2 h
    by_contra! hlt
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show n+1 ≤ m by omega)
    rw [pow_succ] at hpow
    linarith [mul_le_mul_of_nonneg_right h1.1 (by positivity : (0:ℝ) ≤ 2^m),
      mul_lt_mul_of_pos_right h2.2 (by positivity : (0:ℝ) < 2^n)]
  have : m = n := le_antisymm (aux hx hy he) (aux hy hx he.symm)
  subst n
  exact mul_right_cancel₀ (by positivity) he

private theorem dy_scale (hd : Dy x) (k : ℤ) : Dy (x * (2:ℝ)^k) := by
  obtain ⟨b,c,hb⟩ := hd
  cases k with
  | ofNat a =>
    refine ⟨b,c*2^a,?_⟩
    push_cast
    rw [← hb]
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    ring
  | negSucc a =>
    refine ⟨a+1+b,c,?_⟩
    rw [zpow_negSucc, pow_add _ (a+1), mul_assoc, inv_mul_cancel_left₀ (by positivity), hb]

private theorem rat_unscale {k : ℤ} (hr : RatPt (x * (2:ℝ)^k)) : RatPt x := by
  obtain ⟨q,hq⟩ := hr
  refine ⟨q / (2:ℚ)^k, ?_⟩
  push_cast
  rw [← hq, mul_div_cancel_right₀ _ (by positivity)]

-- Deletion of leading digits is an affine shift x ↦ x * 2^p - m.
private def Shift (x y : ℝ) : Prop := ∃ p m : ℕ, x * 2^p = y + m

private theorem shifted_rat (hs : Shift x y) (hy : RatPt y) : RatPt x := by
  obtain ⟨p,m,he⟩ := hs
  obtain ⟨q,hq⟩ := hy
  refine ⟨(q + m) / (2:ℚ)^p,?_⟩
  push_cast
  rw [eq_div_iff (by positivity), he,hq]

private theorem shifted_trans (h1 : Shift x y) (h2 : Shift y z) : Shift x z := by
  obtain ⟨p,m,he⟩ := h1
  obtain ⟨q,n,hf⟩ := h2
  refine ⟨p+q,n + m * 2^q,?_⟩
  push_cast
  rw [pow_add, ← mul_assoc, he, add_mul, hf]
  ring

private theorem shifted_iter {T : Set ℝ} (f : T → T) (hf : ∀ t : T, Shift t (f t))
    (t : T) (i : ℕ) : Shift t (f^[i] t) := by
  induction i with
  | zero => exact ⟨0,0,by simp⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact shifted_trans ih (hf _)

private theorem repeated {α : Type} [Finite α] (f : α → α) (t : α) :
    ∃ i n : ℕ, f^[n] (f (f^[i] t)) = f^[i] t := by
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] t)
  obtain ⟨i,j,hij,h⟩ : ∃ i j : ℕ, i < j ∧ f^[j] t = f^[i] t := by
    rcases hab.lt_or_gt with h | h
    · exact ⟨a,b,h,he.symm⟩
    · exact ⟨b,a,h,he⟩
  refine ⟨i,j-i-1,?_⟩
  rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply,
    show (j-i-1).succ+i = j by omega,h]

private theorem periodic_rat (hp : 0 < p) (he : x * 2^p = x + m) : RatPt x := by
  refine ⟨(m:ℚ) / (2^p-1), ?_⟩
  push_cast
  have h2 : (1:ℝ) < 2^p := one_lt_pow₀ (by norm_num) hp.ne'
  rw [eq_div_iff (by linarith : (2:ℝ)^p - 1 ≠ 0)]
  linarith

private theorem int_one (hx : NormedPt x) (he : x + m = n) : x = 1 := by
  have h1 : m+1 ≤ n := by exact_mod_cast (show (m:ℝ) + 1 ≤ n by linarith [hx.1])
  have h2 : n < m+2 := by exact_mod_cast (show (n:ℝ) < m + 2 by linarith [hx.2])
  rw [show n = m+1 by omega] at he
  push_cast at he
  linarith

private theorem periodic_dy (hx : NormedPt x) (hd : Dy x) (hp : 0 < p)
    (he : x * 2^p = x + m) : x = 1 := by
  obtain ⟨b,c,hb⟩ := hd
  have hi : ∀ j : ℕ, ∃ a : ℕ, x * 2^(j*p) = x + a := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨m + a * 2^p,?_⟩
      push_cast
      rw [Nat.succ_mul, pow_add, ← mul_assoc, ha, add_mul, he]
      ring
  obtain ⟨a,ha⟩ := hi b
  apply int_one hx (m:=a) (n := c * 2^(b*p-b))
  push_cast
  rw [←ha,←hb,mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp)]

-- Distinct normalized points cannot shift back to each other if the
-- starting point is dyadic or irrational.
private theorem no_cycle (hx : NormedPt x) (hy : NormedPt y)
    (hxy : Shift x y) (hyx : Shift y x) (h : Dy x ∨ ¬ RatPt x) : x = y := by
  obtain ⟨p,m,he⟩ := hxy
  obtain ⟨q,n,hf⟩ := hyx
  by_cases hp : p = 0
  · rw [hp,pow_zero,mul_one] at he
    have : (m:ℝ) < 1 := by linarith [hx.2,hy.1]
    have hm : m < 1 := by exact_mod_cast this
    simpa [show m=0 by omega] using he
  have hpos : 0 < p+q := by omega
  have ht : x * 2^(p+q) = x + ((n + m * 2^q:ℕ):ℝ) := by
    push_cast
    rw [pow_add, ← mul_assoc, he,add_mul,hf]
    ring
  rcases h with hd | hr
  · have hx1 := periodic_dy hx hd hpos ht
    have hy1 : y = 1 := int_one hy (m:=m) (n:=2^p) (by push_cast; rw [←he,hx1,one_mul])
    exact hx1.trans hy1.symm
  · exact (hr (periodic_rat hpos ht)).elim

-- All gaps above a fixed relative threshold form a finite set in one octave.
private def Active (H : ℝ → Prop) (b : ℕ) : Set ℝ :=
  {x | NormedPt x ∧ ∃ d, Gap H x d ∧ x < 2^b * d}

private theorem finite_active (H : ℝ → Prop) (b : ℕ) : (Active H b).Finite := by
  let f := fun x : ℝ => ⌊2^b * x⌋₊
  have h0 : ∀ x ∈ Active H b, 0 ≤ (2:ℝ)^b * x := by
    intro x hx
    have hx' := hx.1.1
    exact mul_nonneg (by positivity) (by linarith)
  have hm : Set.MapsTo f (Active H b) (Set.Iio (2^b * 2)) := by
    intro x hx
    change ⌊2^b * x⌋₊ < 2^b * 2
    rw [Nat.floor_lt (h0 _ hx)]
    push_cast
    exact mul_lt_mul_of_pos_left hx.1.2 (by positivity)
  have hlt : ∀ x ∈ Active H b, ∀ y ∈ Active H b, x < y → f x < f y := by
    rintro x hx y hy hxy
    have h1 := Nat.floor_le (h0 _ hx)
    have h2 := Nat.lt_floor_add_one ((2:ℝ)^b * y)
    obtain ⟨d,hd,hbd⟩ := hx.2
    obtain ⟨e,he,_⟩ := hy.2
    have hs := mul_le_mul_of_nonneg_left (hd.sep he hxy) (by positivity : (0:ℝ) ≤ 2^b)
    exact Nat.cast_lt (α:=ℝ) |>.mp (by dsimp [f]; linarith [hx.1.1])
  apply Set.Finite.of_injOn hm _ (Set.finite_Iio _)
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => (hlt _ hy _ hx h).ne he.symm)
    (le_of_not_gt fun h => (hlt _ hx _ hy h).ne he)

-- Normalizing the width deletes leading digits, by the infix formula.
private theorem width_shift (g : Geo H) (hx : NormedPt x) (hd : Gap H x d)
    (hy : NormedPt (d * 2^b)) : Shift x (d * 2^b) := by
  obtain ⟨a,k,c,he,hs⟩ := g.form hd
  have hab : a ≤ b := by
    by_contra! hlt
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show b+1 ≤ a by omega)
    rw [pow_succ] at hh
    linarith [mul_le_mul_of_nonneg_left hh hd.wid.le, hy.1, hx.2,
      (by positivity : (0:ℝ) ≤ (c:ℝ) * (2:ℝ)^k)]
  have hmul : (2:ℝ)^a * 2^(b-a) = 2^b := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  have hk : 0 ≤ k + ((b-a:ℕ):ℤ) := by
    by_contra! hn
    have hl := zpow_lt_zpow_right₀ (by norm_num : (1:ℝ) < 2) hn
    rw [zpow_zero,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast] at hl
    have hh := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^(b-a))
    rw [mul_assoc,hmul] at hh
    exact (not_le.mpr hl) (hy.1.trans hh)
  refine ⟨b-a, c * 2^(k+((b-a:ℕ):ℤ)).toNat, ?_⟩
  have hpow : (2:ℝ)^(k+((b-a:ℕ):ℤ)).toNat = (2:ℝ)^k * 2^(b-a) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg hk,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [hpow,he,add_mul, mul_assoc, mul_assoc d, hmul,add_comm]

private theorem pick_width (g : Geo H) (hx : x ∈ Active H b) :
    ∃ y : Active H b, ∃ d : ℝ, ∃ a : ℕ, Gap H x d ∧ (y:ℝ) = d * 2^a := by
  obtain ⟨d,hd,ht⟩ := hx.2
  obtain ⟨k,hk⟩ := norm_exists hd.wid
  have hk0 : 0 ≤ k := by
    by_contra! h
    have hle := zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2) h
    rw [zpow_zero] at hle
    linarith [mul_lt_of_lt_one_right hd.wid hle, hk.1, g.bound hd, hx.1.2]
  let a := k.toNat
  have hak : (2:ℝ)^k = 2^a := by rw [← zpow_natCast,Int.toNat_of_nonneg hk0]
  rw [hak] at hk
  obtain ⟨v,hv,hb⟩ := g.force hd b ht
  have he := g.gapN (g.gapD hv b) a
  rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^b ≠ 0)] at he
  refine ⟨⟨d*2^a,hk,v/2^b*2^a,he,?_⟩, d,a,hd,rfl⟩
  have hlt : d < v := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^b)
    linarith [hv.wid]
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^b ≠ 0)]
  exact mul_lt_mul_of_pos_right hlt (by positivity)

private theorem active_self (g : Geo H) (hx : x ∈ Active H b)
    (hc : Dy x ∨ ¬ RatPt x) (hd : Gap H x d) : ∃ r : ℕ, d * 2^r = x := by
  let T := Active H b
  let _ : Finite T := (finite_active H b).to_subtype
  choose f v a hg he using fun t : T => g.pick_width t.property
  have hs : ∀ t : T, Shift t (f t) := by
    intro t
    have hn : NormedPt (f t) := (f t).property.1
    rw [he t] at hn ⊢
    exact g.width_shift t.property.1 (hg t) hn
  have hi : Function.Injective f := by
    intro t u htu
    have h1 := g.gapN (hg t) (a t)
    have h2 := g.gapN (hg u) (a u)
    rw [← he t,htu,he u] at h1
    exact Subtype.ext (norm_unique t.property.1 u.property.1 (g.inj h1 h2))
  let t : T := ⟨x,hx⟩
  obtain ⟨i,n,hr⟩ := repeated f t
  have hret : f^[n] (f t) = t := by
    apply hi.iterate i
    rw [← Function.iterate_succ_apply,← Function.iterate_add_apply, add_comm,
      Function.iterate_add_apply, Function.iterate_succ_apply]
    exact hr
  have hh := shifted_iter f hs (f t) n
  rw [hret] at hh
  have heq := no_cycle hx.1 (f t).property.1 (hs t) hh hc
  refine ⟨a t,?_⟩
  rw [hd.unique (hg t), ← he]
  exact heq.symm

private theorem prefix_alt (g : Geo H) (h : Gap H x d) (hc : Dy x ∨ ¬ RatPt x) :
    ∃ r : ℕ, d * 2^r = x := by
  obtain ⟨k,hk⟩ := norm_exists (g.pos h.start)
  have h' := g.gapZ h k
  have hc' : Dy (x * (2:ℝ)^k) ∨ ¬ RatPt (x * (2:ℝ)^k) :=
    hc.imp (fun hd => dy_scale hd k) (fun hr hh => hr (rat_unscale hh))
  obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop ((x * (2:ℝ)^k)/(d * (2:ℝ)^k)))).exists
  have ha : x * (2:ℝ)^k ∈ Active H b := ⟨hk,_,h',(div_lt_iff₀ h'.wid).mp hb⟩
  obtain ⟨r,hr⟩ := g.active_self ha hc' h'
  refine ⟨r,mul_right_cancel₀ (by positivity : (2:ℝ)^k ≠ 0) ?_⟩
  rwa [mul_right_comm d]

theorem highDigits (g : Geo H) (h : Gap H x d) (hd : Dy x) :
    ∃ r : ℕ, d * 2^r = x := g.prefix_alt h (.inl hd)

private def Irr (H : ℝ → Prop) (b : ℕ) : Set ℝ :=
  {x | NormedPt x ∧ ¬ RatPt x ∧ ∃ d, Gap H x d ∧ x ≤ 2^b * d}

private theorem finite_irr (H : ℝ → Prop) (b : ℕ) : (Irr H b).Finite := by
  apply (finite_active H (b+1)).subset
  rintro x ⟨hx,_,d,hd,h⟩
  refine ⟨hx,d,hd,h.trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (by norm_num) (by omega)) hd.wid

private theorem irr_next (hx : x ∈ Irr H b) : x ∈ Irr H (b+1) := by
  obtain ⟨hn,hr,d,hd,hit⟩ := hx
  exact ⟨hn,hr,d,hd,hit.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) hd.wid.le)⟩

private theorem above_one (hx : x ∈ Irr H b) : 1 < x :=
  lt_of_le_of_ne hx.1.1 fun he => hx.2.1 ⟨1,by simp [he.symm]⟩

private theorem dy_threshold (g : Geo H) (h : Gap H y d) (hr : ¬ RatPt y)
    (he : y + d ≤ 2^(b+1) * d) : y ≤ 2^b * d := by
  obtain ⟨r,hr⟩ := g.prefix_alt h (.inr hr)
  have hb : r ≤ b := by
    by_contra! hlt
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show b+1 ≤ r by omega)
    linarith [mul_le_mul_of_nonneg_right hh h.wid.le, h.wid]
  rw [← hr,mul_comm _ d]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb) h.wid.le

private theorem find_shift (hx : x ∈ Irr H b) (hlarge : x ≤ 2^(b+1) * (x-1)) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ b+1 ∧ x < 2^l * (x-1) ∧ 2^l * (x-1) < 2*x := by
  have hr := hx.2.1
  have hn := hx.1.2
  have h1 := above_one hx
  have hne : ∀ l : ℕ, 0 < l → 2^l * (x-1) ≠ x := by
    intro l hl he
    apply hr
    apply periodic_rat (m := 2^l) hl
    push_cast
    linarith
  have h : ∃ l : ℕ, x ≤ 2^l * (x-1) := ⟨_,hlarge⟩
  let l := Nat.find h
  have hl : x ≤ 2^l * (x-1) := Nat.find_spec h
  have hl2 : 2 ≤ l := by
    by_contra! hlt
    interval_cases l <;> norm_num at hl
    linarith
  refine ⟨l,hl2,Nat.find_min' h hlarge, lt_of_le_of_ne hl (hne l (by omega)).symm,?_⟩
  have hm : 2^(l-1) * (x-1) < x :=
    lt_of_not_ge (Nat.find_min h (show l-1 < l by omega))
  have hp : (2:ℝ)^l = 2^(l-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
  rw [hp]
  linarith

private theorem irr_shift (g : Geo H) (hx : x ∈ Irr H b)
    (hlarge : x ≤ 2^(b+1) * (x-1)) :
    ∃ y ∈ Irr H b, Shift x y ∧ x ≠ y := by
  obtain ⟨l,hl2,hlb,hlo,hhi⟩ := find_shift hx hlarge
  obtain ⟨d,hd,hb⟩ := hx.2.2
  let y := 2^l * (x-1)
  have h1 := above_one hx
  have h2 := hx.1.2
  have hy : y = 2^(b+1) * ((x-1)/2^(b+1-l)) := by
    rw [show (2:ℝ)^(b+1) = 2^l * 2^(b+1-l) by rw [←pow_add,Nat.add_sub_of_le hlb],
      mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hxy : x * 2^l = y + ((2^l:ℕ):ℝ) := by
    push_cast
    unfold y
    ring
  have hir : ¬ RatPt y := fun hr => hx.2.1 (shifted_rat ⟨l,2^l,hxy⟩ hr)
  have hsub : (x-1)/2^(b+1-l) < d := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(b+1))
    rw [← hy,pow_succ]
    change y < 2*x at hhi
    linarith
  obtain ⟨v,hv,ht⟩ := g.transfer hd (x-1) 0 1 (b+1-l) (b+1)
    (by simp) (by linarith) (by rw [pow_zero]; linarith)
    hsub (by rwa [←hy])
  rw [←hy] at hv ht
  have hw := g.dy_threshold hv hir ht
  change x < y at hlo
  change y < 2*x at hhi
  by_cases hy2 : y < 2
  · exact ⟨y,⟨⟨h1.le.trans hlo.le,hy2⟩,hir,v,hv,hw⟩,⟨l,2^l,hxy⟩,hlo.ne⟩
  · have hgap := g.gapD hv 1
    rw [pow_one] at hgap
    have hir' : ¬ RatPt (y/2) := by
      rintro ⟨q,hq⟩
      apply hir
      exact ⟨q*2,by push_cast; linarith⟩
    refine ⟨y/2, ⟨⟨by linarith,by linarith⟩, hir',v/2,hgap,
      by linarith⟩,⟨l-1,2^(l-1),?_⟩,by linarith⟩
    have hp : (2:ℝ)^l = 2^(l-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)]
    push_cast at hxy ⊢
    rw [hp] at hxy
    linarith

private def Exc (H : ℝ → Prop) (b : ℕ) (x : ℝ) : Prop :=
  x ∈ Irr H b ∧ 2^(b+1) * (x-1) < x

-- A finite set of irrational starts cannot be closed under proper shifts.
private theorem exceptional (g : Geo H) (hne : (Irr H b).Nonempty) :
    ∃ x, Exc H b x := by
  let T := Irr H b
  let _ : Finite T := (finite_irr H b).to_subtype
  by_contra he
  have hstep : ∀ t : T, ∃ s : T, Shift t s ∧ (t:ℝ) ≠ s := by
    intro t
    obtain ⟨y,hy,hs,hn⟩ := g.irr_shift t.property
      (le_of_not_gt fun h => he ⟨t,t.property,h⟩)
    exact ⟨⟨y,hy⟩,hs,hn⟩
  choose f hf hneq using hstep
  obtain ⟨x,hx⟩ := hne
  let t : T := ⟨x,hx⟩
  obtain ⟨i,n,hr⟩ := repeated f t
  let s := f^[i] t
  have hh := shifted_iter f hf (f s) n
  rw [show f^[n] (f s) = s from hr] at hh
  exact hneq s (no_cycle s.property.1 (f s).property.1 (hf s) hh (.inr s.property.2.1))

private theorem no_earlier (hx : x ∈ Irr H b) (hy : H y) (hy2 : y < 2)
    (hs : 2^(b+1) * (y-1) < y) (hl : x < y) : False := by
  obtain ⟨d,hd,hb⟩ := hx.2.2
  have hx1 := above_one hx
  have hd' := hd.jump _ hy hl
  have hh : d < y-1 := by linarith
  rw [pow_succ] at hs
  linarith [mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ) < 2^b)]

-- The exceptional point survives when the relative threshold is halved.
-- If a new earlier one appeared its right endpoint would have a suffix
-- mapping into the very gap it bounds.
private theorem persist_exc (g : Geo H) (hx : Exc H b x) : Exc H (b+1) x := by
  obtain ⟨y,hy⟩ := g.exceptional (b := b+1) ⟨x,irr_next hx.1⟩
  suffices h : x = y by rwa [h]
  obtain ⟨d,hd,_⟩ := hx.1.2.2
  obtain ⟨e,he,hbe⟩ := hy.1.2.2
  have hx1 := above_one hx.1
  have hy1 := above_one hy.1
  have hx2 := hx.1.1.2
  have hy2 := hy.1.1.2
  have hxs := hx.2
  have hys := hy.2
  have hpow : (1:ℝ) < 2^(b+1) := one_lt_pow₀ (by norm_num) (by omega)
  rcases lt_trichotomy x y with h | h | h
  · apply (no_earlier hx.1 he.start hy2 _ h).elim
    exact lt_trans (mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ (by norm_num) (by omega)) (by linarith)) hys
  · exact h
  · exfalso
    have hsmall : 2^b * e < y := by
      by_contra! hb
      exact no_earlier (x:=y) (b:=b) ⟨hy.1.1,hy.1.2.1,e,he,hb⟩ hd.start hx2 hxs h
    obtain ⟨r,hr⟩ := g.prefix_alt he (.inr hy.1.2.1)
    have hr' : b < r := by
      by_contra! hn
      have ht := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) he.wid.le
      linarith
    have hr'' : 2^(b+1) * e = y := by
      have ht := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show b+1 ≤ r from hr')) he.wid.le
      linarith
    have hsep := he.sep hd h
    have htail : H (y+e-1) := by
      apply g.suffix _ 0 1 (by linarith [he.wid]) (by rw [pow_zero]; linarith)
      simpa using he.finish
    have hz := (g.scale _ (b+1)).mp htail
    have hle : y < (y + e - 1) * 2^(b+1) := by
      linarith [mul_pos (sub_pos.mpr hy1) (by positivity : (0:ℝ) < 2^(b+1))]
    have hz' := he.jump _ hz hle
    linarith [mul_nonneg (sub_nonneg.mpr hsep) (sub_nonneg.mpr hpow.le)]

private theorem empty_irr (g : Geo H) (hx : x ∈ Irr H b) : False := by
  obtain ⟨y,hy⟩ := g.exceptional ⟨x,hx⟩
  have hy1 := above_one hy.1
  obtain ⟨M,hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (y/(y-1)))).exists
  have hlt := (div_lt_iff₀ (by linarith : 0 < y-1)).mp hM
  have ht : ∀ i : ℕ, Exc H (b+i) y := by
    intro i
    induction i with
    | zero => exact hy
    | succ i ih => exact g.persist_exc ih
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show M ≤ b+M+1 by omega)
  exact (not_lt.mpr (hlt.le.trans
    (mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ y-1)))) (ht M).2

theorem rational (g : Geo H) (h : Gap H x d) : RatPt x := by
  obtain ⟨k,hk⟩ := norm_exists (g.pos h.start)
  have h' := g.gapZ h k
  obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop ((x * (2:ℝ)^k)/(d * (2:ℝ)^k)))).exists
  apply rat_unscale (k:=k)
  by_contra hir
  exact g.empty_irr (x:=x * (2:ℝ)^k) (b:=b)
    ⟨hk,hir,_,h',((div_lt_iff₀ h'.wid).mp hb).le⟩

end Geo
end AQ

/-!
## Nested windows and periodic tails
-/

open Filter Topology

namespace AQ
namespace Zoom

variable {H : ℝ → Prop} {r t l u : ℝ} {p c : ℕ}

/-- Amplify an arbitrarily small displacement up to the first crossing
of a prescribed threshold. This is used on both sides of a centre. -/
theorem amplify {F : ℝ → Prop} {B R : ℝ} (hb : 1 < B)
    (hs : ∀ z : ℝ, 0 < z → ∃ y, F y ∧ 0 < y ∧ y < z)
    (hm : ∀ y, F y → 0 < y → y * B < R → F (y * B))
    (ht : 0 < t) (hu : t * B < R) :
    ∃ y, F y ∧ t < y ∧ y < R := by
  obtain ⟨z, hz, hz0, hzt⟩ := hs t ht
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hz0).mpr hzt.le) hb
  rw [le_div_iff₀ hz0] at hn
  rw [div_lt_iff₀ hz0] at hn'
  have last : z * B^(n+1) < R := by
    rw [pow_succ, ← mul_assoc, mul_comm z]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn (by linarith)) hu
  have all (i : ℕ) (hi : i ≤ n+1) : F (z * B^i) := by
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      apply hm _ (ih (by omega)) (mul_pos hz0 (pow_pos (by linarith) _))
      rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb.le hi) hz0.le) last
  exact ⟨_, all _ le_rfl, by rwa [mul_comm], last⟩

/-- Zoom about a periodic binary tail. The displacement of each gap
start decreases, and its width strictly increases. -/
theorem windows (g : Geo H) (hr : 0 < r) (hr' : r ≤ 1) (hc : r * 2^p = c + r)
    (hcpos : 0 < c) (hl : 0 ≤ r+l) (hu : r+u ≤ 1)
    (ht : l < t) (ht' : t < u) (hnot : ¬ H (r+t))
    (hs : ∀ i : ℕ, ∃ y z : ℝ, l < y ∧ y < t ∧ t < z ∧ z < u ∧
        H (r * 2^(p*i) + y) ∧ H (r * 2^(p*i) + z)) :
    ∃ f d : ℕ → ℝ, (∀ i, Gap H (r * 2^(p*i) + f i) (d i)) ∧
      (∀ i, l < f i ∧ f i < t ∧ f i + d i < u) ∧
      Antitone f ∧ StrictMono d := by
  let C (i : ℕ) := r * 2^(p*i)
  have lo (i : ℕ) : 1 ≤ (2:ℝ)^(p*i) := one_le_pow₀ (by norm_num)
  have shift (i : ℕ) : C (i+1) = (c : ℝ)*2^(p*i)+C i := by
    dsimp [C]
    rw [Nat.mul_succ, add_comm (p*i), pow_add, ← mul_assoc, hc, add_mul]
  have down (i : ℕ) {w : ℝ} (hw : l < w) (hw' : w < u)
      (hh : H (C (i+1) + w)) : H (C i + w) := by
    rw [shift, add_assoc] at hh
    apply g.suffix _ (p*i) c _ _ hh
    · have hr' := mul_le_mul_of_nonneg_left (lo i) hr.le
      dsimp [C]
      linarith
    · have hn : 0 ≤ 1-r := by linarith
      have hr' := mul_le_mul_of_nonneg_left (lo i) hn
      dsimp [C]
      linarith
  have no (i : ℕ) : ¬ H (C i + t) := by
    induction i with
    | zero => simpa [C] using hnot
    | succ i ih => exact fun h => ih (down i ht ht' h)
  have make (i : ℕ) : ∃ f d : ℝ, Gap H (C i + f) d ∧
      l < f ∧ f < t ∧ t < f+d ∧ f+d < u := by
    obtain ⟨y,z,hy,hyt,hzt,hz,hh,hh'⟩ := hs i
    change H (C i + y) at hh
    change H (C i + z) at hh'
    obtain ⟨x,d,gap,hx,hxd⟩ := g.cover _ (by linarith [g.pos hh]) (no i)
    have hxy : C i + y ≤ x := by
      by_contra! h
      linarith [gap.jump _ hh h]
    have hxz : x+d ≤ C i + z := gap.jump _ hh' (by linarith)
    exact ⟨x - C i, d, by rwa [add_sub_cancel], by linarith, by linarith,
      by linarith, by linarith⟩
  choose f d hgap hb using make
  have nest (i : ℕ) : f (i+1) ≤ f i ∧ f i + d i ≤ f (i+1) + d (i+1) := by
    obtain ⟨a,b,d₁,e⟩ := hb i
    obtain ⟨a',b',d₁',e'⟩ := hb (i+1)
    constructor
    · have hh := down i a' (b'.trans ht') (hgap (i+1)).start
      by_contra! h
      linarith [(hgap i).jump _ hh (by linarith)]
    · have hh := (hgap (i+1)).finish
      rw [add_assoc] at hh
      have hx := down i (ht.trans d₁') e' hh
      linarith [(hgap i).jump _ hx (by linarith)]
  refine ⟨f,d,hgap,fun i => ⟨(hb i).1,(hb i).2.1,(hb i).2.2.2⟩,
    antitone_nat_of_succ_le (fun i => (nest i).1),strictMono_nat_of_lt_succ ?_⟩
  intro i
  obtain ⟨hf,hd⟩ := nest i
  refine lt_of_le_of_ne (by linarith) ?_
  intro eq
  have hn := hgap (i+1)
  rw [← eq] at hn
  have he := g.inj (hgap i) hn
  rw [shift] at he
  have hcp : 0 < (c : ℝ) := by positivity
  linarith [show 0 < (c:ℝ) * 2^(p*i) by positivity]

end Zoom
end AQ

open Filter Topology
namespace AQ
namespace Zoom

variable {H : ℝ → Prop} {r x : ℝ} {p a b : ℕ}

theorem coord (hx : 0 < x) (hr : RatPt x) :
    ∃ a b : ℕ, 0 < b ∧ x * b = a := by
  obtain ⟨q,rfl⟩ := hr
  have hb : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hx
  have hn : 0 < q.num := by
    exact_mod_cast (show (0 : ℝ) < q.num by
      simpa using (lt_div_iff₀ hb).mp hx)
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_⟩
  rw [Rat.cast_def, div_mul_cancel₀ _ hb.ne']
  exact_mod_cast (Int.toNat_of_nonneg hn.le).symm

theorem periodic (hx : 0 < x) (hr : RatPt x) (hn : ¬ Dy x) :
    ∃ (r : ℝ) (m b i k p c : ℕ), 0 < r ∧ r < 1 ∧ 0 < b ∧ r * b = m ∧
      x * 2^i = k + r ∧ 0 < p ∧ 0 < c ∧ r * 2^p = c + r := by
  obtain ⟨a,b,hb,hx'⟩ := coord hx hr
  have hb' : (0 : ℝ) < b := by positivity
  let z (i : ℕ) : Fin b := ⟨a*2^i % b, Nat.mod_lt _ hb⟩
  have rep (i : ℕ) :
      x * 2^i = ((a*2^i/b : ℕ) : ℝ) + (z i).val / (b : ℝ) := by
    have hv : ((z i).val : ℝ) + b * ((a*2^i/b : ℕ) : ℝ) = (a:ℝ)*2^i := by
      exact_mod_cast Nat.mod_add_div (a*2^i) b
    field_simp
    linear_combination (2:ℝ)^i * hx' - hv
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ z i = z j := by
    obtain ⟨i,j,h,h'⟩ := Finite.exists_ne_map_eq_of_infinite z
    rcases h.lt_or_gt with h|h
    · exact ⟨i,j,h,h'⟩
    · exact ⟨j,i,h,h'.symm⟩
  let p := j-i
  let m := (z i).val
  let r := (m:ℝ)/b
  have hm : 0 < m := by
    by_contra! bad
    apply hn
    have hz : (z i).val = 0 := Nat.eq_zero_of_le_zero bad
    exact ⟨i,a*2^i/b,by simpa [hz] using rep i⟩
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hb').mpr (by exact_mod_cast (z i).isLt)
  have hp : 0 < p := by dsimp [p]; omega
  have hm' : m * 2^p % b = m := by
    have hj : j = i+p := by dsimp [p]; omega
    have hh := congrArg Fin.val he
    change a*2^i % b = a*2^j % b at hh
    rw [hj, pow_add, ← mul_assoc] at hh
    change a*2^i % b * 2^p % b = a*2^i % b
    rw [Nat.mod_mul_mod, ← hh]
  let c := m * 2^p / b
  have hc : r * 2^p = c + r := by
    have hd := Nat.mod_add_div (m * 2^p) b
    rw [hm'] at hd
    have hdc : (m:ℝ) + b*c = m * (2:ℝ)^p := by exact_mod_cast hd
    dsimp [r]
    field_simp
    linarith
  have hcp : 0 < c := by
    have hgt := mul_lt_mul_of_pos_left
      (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne') hr0
    exact_mod_cast (show (0:ℝ) < c by linarith)
  exact ⟨r,m,b,i,a*2^i/b,p,c,hr0,hr1,hb,div_mul_cancel₀ _ hb'.ne',rep i,hp,hcp,hc⟩

end Zoom
end AQ

open Filter Topology
namespace AQ
namespace Zoom

variable {H : ℝ → Prop} {r x : ℝ} {p m b : ℕ}

/-- In the scaled coordinates the dyadic part of a width has a fixed
mesh, uniform in both the scale and the substring cut. -/
theorem on_mesh_bound (g : Geo H) (hm : r * b = m) {f d : ℝ} {n K : ℕ}
    (hg : Gap H (r * 2^n + f) d) (hx : r * 2^n + f ≤ 2^n)
    (hd : 1 ≤ d * 2^K) :
    ∃ (a : ℕ) (z : ℤ), a ≤ n+K ∧ ((b : ℝ) * 2^K) * (d - f / 2^a) = z := by
  obtain ⟨a,k,c,he,hk⟩ := g.form hg
  have h1 : (2:ℝ)^a ≤ d * 2^a * 2^K := by
    nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2:ℝ)^a)]
  have h2 : d * 2^a ≤ (2:ℝ)^n := by
    linarith [show 0 ≤ (c : ℝ) * (2:ℝ)^k by positivity]
  have h3 : (a:ℤ) ≤ k + K := by
    apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    exact h1.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h4 : a ≤ n + K := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    rw [pow_add]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  let s := (k + K - a).toNat
  have hs : (2:ℝ)^s * 2^a = (2:ℝ)^k * 2^K := by
    have h : (s : ℤ) + a = k + K := by
      dsimp [s]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have h' := congrArg (fun q : ℤ => (2:ℝ)^q) h
    simpa [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] using h'
  have hn : (2:ℝ)^(n + K - a) * 2^a = (2:ℝ)^n * 2^K := by
    rw [← pow_add, Nat.sub_add_cancel h4, pow_add]
  refine ⟨a, (m:ℤ)*2^(n+K-a) - b*c*2^s, h4, ?_⟩
  push_cast
  field_simp
  rw [← hm]
  linear_combination -(b:ℝ) * 2^K * he + b*c * hs - r*b * hn

theorem on_mesh (g : Geo H) (hm : r * b = m) {f d : ℝ} {n K : ℕ}
    (hg : Gap H (r * 2^n + f) d) (hx : r * 2^n + f ≤ 2^n)
    (hd : 1 ≤ d * 2^K) :
    ∃ (a : ℕ) (z : ℤ), ((b : ℝ) * 2^K) * (d - f / 2^a) = z := by
  obtain ⟨a,z,_,he⟩ := on_mesh_bound g hm hg hx hd
  exact ⟨a,z,he⟩

theorem repeated {w : ℕ → ℝ} (hw : ∀ i, -1 < w i ∧ w i < 1)
    {a : ℕ → ℕ} {z : ℕ → ℤ} {N : ℕ} (hz : ∀ i, (N:ℝ)*w i = z i) :
    ∃ i j, i < j ∧ a i ≤ a j ∧ z i = z j := by
  classical
  have hzn (i) : z i ∈ Set.Icc (-(N:ℤ)) (N:ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left (hw i).1.le (Nat.cast_nonneg (α:=ℝ) N)
    have h2 := mul_le_mul_of_nonneg_left (hw i).2.le (Nat.cast_nonneg (α:=ℝ) N)
    rw [hz, mul_neg_one] at h1
    rw [hz, mul_one] at h2
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  let t (i : ℕ) : Set.Icc (-(N:ℤ)) (N:ℤ) := ⟨z i,hzn i⟩
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber t
  let S := t ⁻¹' {b}
  have hs : S.Infinite := Set.infinite_coe_iff.mp hb
  obtain ⟨i,hi,hmin⟩ := Nat.sInf_mem (hs.nonempty.image a)
  obtain ⟨j,hj,hij⟩ := hs.exists_gt i
  have he : t i = t j := Eq.trans (show t i = b from hi) (show t j = b from hj).symm
  exact ⟨i,j,hij, hmin.le.trans (Nat.sInf_le (Set.mem_image_of_mem a hj)), congrArg Subtype.val he⟩

theorem no_right (g : Geo H) (hr : 0 < r) (hr' : r < 1)
    (hb : 0 < b) (hm : r * b = m) {f d : ℕ → ℝ}
    (hg : ∀ i : ℕ, Gap H (r * 2^(p*i) + f i) (d i))
    (hf : ∀ i, 0 < f i ∧ f i + d i < 1-r)
    (ha : Antitone f) (hd : StrictMono d) : False := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1 / d 0) (by norm_num : (1:ℝ)<2)
  have hK' : 1 < d 0 * 2^K := by rwa [mul_comm, ← div_lt_iff₀ (hg 0).wid]
  have mesh (i : ℕ) : ∃ (a : ℕ) (z : ℤ),
      ((b:ℝ) * 2^K) * (d i - f i / 2^a) = z := by
    apply on_mesh g hm (hg i)
    · have hi := mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p*i)) (sub_nonneg.mpr hr'.le)
      linarith [(hf i).2,(hg i).wid]
    · exact hK'.le.trans (mul_le_mul_of_nonneg_right (hd.monotone (Nat.zero_le _)) (by positivity))
  choose a z hz using mesh
  have bound (i : ℕ) : -1 < d i - f i / 2^(a i) ∧ d i - f i / 2^(a i) < 1 := by
    have hi := div_le_self (hf i).1.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := a i))
    have h0 := div_pos (hf i).1 (by positivity : 0 < (2:ℝ)^a i)
    constructor <;> linarith [(hf i).2,(hg i).wid]
  have hz' (i : ℕ) : ((b*2^K : ℕ):ℝ) * (d i - f i / 2^(a i)) = z i := by
    push_cast
    exact hz i
  obtain ⟨i,j,hij,hij',he⟩ := repeated (a:=a) bound hz'
  have h := mul_left_cancel₀ (by positivity : (b:ℝ)*2^K ≠ 0)
    ((hz i).trans ((congrArg Int.cast he).trans (hz j).symm))
  have hle := div_le_div₀ (hf i).1.le (ha hij.le) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij')
  linarith [hd hij]

end Zoom
end AQ

/-!
Two zooms of the stationary set. The periodic-tail argument for the right
zoom follows the idea of jaykobdetar (#2413691 on A369899).
-/

open Filter Topology
namespace AQ
namespace Zoom

variable {H : ℝ → Prop} {x r t : ℝ} {p i c : ℕ}

private theorem near_right (g : Geo H) (hx : H x) (hn : ¬ ∃ d, Gap H x d)
    (ε : ℝ) (he : 0 < ε) : ∃ y, H y ∧ x < y ∧ y < x + ε := by
  obtain ⟨a,ha,hb,hna⟩ := g.thin x (x+ε) (g.pos hx) (by linarith)
  obtain ⟨y,d,hy,hya,hay⟩ := g.cover a ((g.pos hx).trans ha) hna
  refine ⟨y,hy.start,?_,hya.trans hb⟩
  rcases lt_trichotomy x y with h | h | h
  · exact h
  · exact (hn ⟨d,h.symm ▸ hy⟩).elim
  · linarith [hy.jump _ hx h]

private theorem tail_approach (g : Geo H) (hx : H x) (hn : ¬ ∃ d, Gap H x d)
    (hr : 0 < r) (hr1 : r < 1) (he : x * 2^i = c + r) :
    ∀ z : ℝ, 0 < z → ∃ y, H (r+y) ∧ 0 < y ∧ y < z := by
  intro z hz
  have hm : 0 < min z (1-r) := lt_min hz (by linarith)
  obtain ⟨a,ha,hxa,ha'⟩ := near_right g hx hn _ (div_pos hm (by positivity : (0:ℝ)<2^i))
  let y := (a-x) * 2^i
  have hy0 : 0 < y := mul_pos (by linarith) (by positivity)
  have hy : y < min z (1-r) :=
    (lt_div_iff₀ (by positivity)).mp (by linarith)
  obtain ⟨hyz,hyr⟩ := lt_min_iff.mp hy
  refine ⟨y,?_,hy0,hyz⟩
  apply g.suffix _ 0 c (by linarith) (by rw [pow_zero]; linarith)
  rw [pow_zero,mul_one, ← add_assoc, ← he]
  unfold y
  rw [sub_mul,add_sub_cancel]
  exact (g.scale _ i).mp ha

private theorem right_window (g : Geo H) (hr : 0 < r) (hr1 : r < 1)
    (hc : r * 2^p = c + r) (hp : 0 < p) (ht : 0 < t) (ht' : t * 2^p < 1-r)
    (hs : ∀ z : ℝ, 0 < z → ∃ y, H (r+y) ∧ 0 < y ∧ y < z) (i : ℕ) :
    ∃ y z : ℝ, 0 < y ∧ y < t ∧ t < z ∧ z < 1-r ∧
      H (r * 2^(p*i) + y) ∧ H (r * 2^(p*i) + z) := by
  let L := (2:ℝ)^(p*i)
  have hL : 0 < L := by unfold L; positivity
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hb : (1:ℝ) < 2^p := one_lt_pow₀ (by norm_num) hp.ne'
  have hm : ∀ y, H (r+y) → 0 < y → y * 2^p < (1-r)/L → H (r + y*2^p) := by
    intro y hy hy0 hy1
    have hsmall := hy1.trans_le (div_le_self (by linarith) hL1)
    apply g.suffix _ 0 c (by positivity) (by rw [pow_zero]; linarith)
    have he := (g.scale _ p).mp hy
    rwa [add_mul,hc,add_assoc,← mul_one (c:ℝ), ← pow_zero (2:ℝ)] at he
  have htl : t/L*2^p < (1-r)/L := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right ht' hL
  obtain ⟨y,hy,hy0,hy1⟩ := hs _ (div_pos ht hL)
  obtain ⟨z,hz,hz0,hz1⟩ := amplify (F:=fun y => H (r+y)) hb hs hm (div_pos ht hL) htl
  refine ⟨y*L,z*L,mul_pos hy0 hL,(lt_div_iff₀ hL).mp hy1,
    (div_lt_iff₀ hL).mp hz0,(lt_div_iff₀ hL).mp hz1,?_,?_⟩
  · simpa only [add_mul,L] using (g.scale _ (p*i)).mp hy
  · simpa only [add_mul,L] using (g.scale _ (p*i)).mp hz

end Zoom

open Zoom in
theorem Geo.right_gap {H : ℝ → Prop} (g : Geo H) {x : ℝ} (hx : H x) (hr : RatPt x)
    (hn : ¬ Dy x) : ∃ d, Gap H x d := by
  obtain ⟨r,m,b,j,k,p,c,hr0,hr1,hb,hm,he,hp,hc,hper⟩ := periodic (g.pos hx) hr hn
  by_contra hng
  have hs := tail_approach g hx hng hr0 hr1 he
  obtain ⟨q,hq,hq',hqH⟩ := g.thin r (r+(1-r)/2^p) hr0
    (lt_add_of_pos_right _ (div_pos (by linarith) (by positivity)))
  let t := q-r
  have ht : 0 < t := sub_pos.mpr hq
  have ht' : t * 2^p < 1-r := (lt_div_iff₀ (by positivity)).mp (by dsimp [t]; linarith)
  have htu : t < 1-r := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=p)) ht.le
    linarith
  obtain ⟨f,d,hg,hf,ha,hd⟩ := windows g hr0 hr1.le hper hc (by simpa using hr0.le)
    (by linarith : r + (1-r) ≤ 1) ht htu (by simpa [t] using hqH)
    (right_window g hr0 hr1 hper hp ht ht' hs)
  exact no_right g hr0 hr1 hb hm hg (fun i => ⟨(hf i).1,(hf i).2.2⟩) ha hd

namespace Zoom
variable {H : ℝ → Prop} {t : ℝ}

private theorem left_window (g : Geo H)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ x, H x ∧ x < 1 ∧ 1 - ε < x)
    (ht : 0 < t) (ht' : 2*t < 1) (i : ℕ) :
    ∃ y z : ℝ, -1 < y ∧ y < -t ∧ -t < z ∧ z < 0 ∧
      H (2^i + y) ∧ H (2^i + z) := by
  have hs : ∀ ε : ℝ, 0 < ε → ∃ y, H (1-y) ∧ 0 < y ∧ y < ε := by
    intro ε he
    obtain ⟨x,hx,hx',hx''⟩ := hl ε he
    exact ⟨1-x, by simpa using hx,by linarith,by linarith⟩
  let L := (2:ℝ)^i
  have hL : 0 < L := by unfold L; positivity
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hm : ∀ y, H (1-y) → 0 < y → y * 2 < 1/L → H (1 - y*2) := by
    intro y hy hy0 hy1
    have hsmall := hy1.trans_le (div_le_self (by norm_num) hL1)
    apply g.suffix _ 0 1 (by linarith) (by rw [pow_zero]; linarith)
    convert (g.scale _ 1).mp hy using 1
    norm_num
    ring
  have htl : t/L*2 < 1/L := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith) hL
  obtain ⟨y,hy,hy0,hy1⟩ := hs _ (div_pos ht hL)
  obtain ⟨z,hz,hz0,hz1⟩ := amplify (F:=fun y => H (1-y))
    (by norm_num : (1:ℝ)<2) hs hm (div_pos ht hL) htl
  refine ⟨-(z*L),-(y*L),neg_lt_neg ((lt_div_iff₀ hL).mp hz1),
    neg_lt_neg ((div_lt_iff₀ hL).mp hz0), neg_lt_neg ((lt_div_iff₀ hL).mp hy1),
    neg_neg_of_pos (mul_pos hy0 hL),?_,?_⟩
  · simpa only [sub_mul,one_mul,L,←sub_eq_add_neg] using (g.scale _ i).mp hz
  · simpa only [sub_mul,one_mul,L,←sub_eq_add_neg] using (g.scale _ i).mp hy

-- Removing one leading bit from a macroscopic jump forces a gap at
-- its suffix. The width lower bound is uniform in the zoom level.
private theorem left_suffix (g : Geo H) {i K : ℕ} (hi : 1 ≤ i)
    {a d : ℝ} (ha : -1 < a) (ha' : a < 0)
    (hg : Gap H ((2:ℝ)^(i+1) + a) d) (hd : 1 / 2^K < d) :
    ∃ v, Gap H (2^i+a) v ∧ 1 / 2^(K+3) ≤ v := by
  let y := (2:ℝ)^i + a
  have hi' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  rw [pow_one] at hi'
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y < 2^i := by dsimp [y]; linarith
  have hy2 : 2^i ≤ 2 * y := by dsimp [y]; linarith
  have hsub : y / 2^(i+K) < d := by
    apply lt_trans _ hd
    rw [pow_add, ← div_div]
    exact div_lt_div_of_pos_right ((div_lt_one (by positivity)).mpr hy1) (by positivity)
  have hpow : (2:ℝ)^(i+K+2) * (y / 2^(i+K)) = y * 2^2 := by
    rw [pow_add _ (i+K) 2]
    field_simp
  obtain ⟨w,hw,hb⟩ := g.transfer hg y i 1 (i+K) (i+K+2)
    (by dsimp [y]; rw [pow_succ,Nat.cast_one];ring)
    hy0 hy1 hsub (by rw [hpow,pow_succ]; dsimp [y];linarith)
  rw [hpow] at hw hb
  have hv := g.gapD hw 2
  rw [mul_div_cancel_right₀ _ (by positivity)] at hv
  refine ⟨_,hv,?_⟩
  have ht : y*2^2 ≤ 2^(i+K+2)*w := by linarith [hw.wid]
  rw [pow_add _ (i+K) 2,pow_add] at ht
  rw [pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^i)
  linarith

private theorem offset_fixed {f : ℕ → ℝ} (ha : Antitone f) (hf : ∀ i, -1 < f i)
    {c : ℝ} (hc : 0 < c)
    (hs : ∀ i, 1 ≤ i → f (i+1) < f i → f (i+1) + c ≤ f i) :
    ∃ N, ∀ i ≥ N, f i = f N := by
  have hb : BddBelow (Set.range f) := ⟨-1,by rintro _ ⟨i,rfl⟩; exact (hf i).le⟩
  have ht := tendsto_atTop_ciInf ha hb
  obtain ⟨N,hN,hm⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hc)))).exists
  refine ⟨N,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hn ih =>
    rw [←ih]
    apply le_antisymm (ha (Nat.le_succ i))
    by_contra! hlt
    have := hs i (hN.trans hn) hlt
    have hl := ciInf_le hb (i+1)
    linarith
end Zoom

open Zoom in
theorem Geo.left_hit {H : ℝ → Prop} (g : Geo H) (h1 : H 1)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ x, H x ∧ x < 1 ∧ 1 - ε < x)
    (hr : ∀ {x d : ℝ}, Gap H x d → RatPt x) :
    ∃ u : ℝ, 0 < u ∧ RatPt u ∧ ∀ᶠ i : ℕ in atTop, ∃ d, Gap H (2^i - u) d := by
  have hpos := g.pos h1
  obtain ⟨q,hq,hq',hqH⟩ := g.thin (1/2) 1 (by linarith) (by linarith)
  let t := 1-q
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : 2*t < 1 := by dsimp [t]; linarith
  have hs := left_window g hl ht ht'
  obtain ⟨f,d,hg,hf,ha,hd⟩ := windows g (r:=1) (p:=1) (c:=1) (l:=-1) (u:=0)
    hpos le_rfl (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by linarith : -1 < -t) (by linarith) (by simpa [t] using hqH)
    (by simpa using hs)
  simp only [one_mul] at hg
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1 / d 0) (by norm_num : (1:ℝ)<2)
  have hK' : 1 / 2^K < d 0 := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (hg 0).wid).mp hK)
  have hs' : ∀ i, 1 ≤ i → f (i+1) < f i → f (i+1) + 1/2^(K+3) ≤ f i := by
    intro i hi hfi
    obtain ⟨v,hv,hv'⟩ := left_suffix g hi (hf (i+1)).1
      (lt_trans (hf (i+1)).2.1 (by linarith)) (hg (i+1))
      (hK'.trans_le (hd.monotone (Nat.zero_le _)))
    linarith [hv.sep (hg i) (by linarith)]
  obtain ⟨N,hN⟩ := offset_fixed ha (fun i => (hf i).1) (by positivity) hs'
  obtain ⟨s,hs⟩ := hr (hg N)
  refine ⟨-f N,by linarith [(hf N).2.1],⟨2^N-s,by push_cast;linarith⟩,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  exact ⟨d i, by simpa [hN i hi] using hg i⟩

end AQ

/-!
## Exact rounding from coincidences of previously chosen substrings
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma periodic_tail (h : w.Witness i x d) (hn : ¬ Dy x) :
    ∃ (y : ℝ) (k l : ℤ) (c c' p : ℕ),
      0 < y ∧ y < (2:ℝ)^k ∧ y < d ∧ 0 < p ∧
      x = c * (2:ℝ)^k + y ∧ x = c' * (2:ℝ)^l + y/2^p ∧ y/2^p < (2:ℝ)^l := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : 1 < (2:ℝ))
  have hs := w.geo.gapN h.gap m
  have hn' : ¬ Dy (x * 2^m) := by
    rintro ⟨a,b,hab⟩
    exact hn ⟨m+a,b,by rwa [pow_add,←mul_assoc]⟩
  obtain ⟨r,_,_,j,k,p,c,hr,hr',_,_,he,hp,_,hc⟩ :=
    Zoom.periodic hs.start.1 (w.geo.rational hs) hn'
  rw [mul_assoc, ←pow_add] at he
  let u := m+j
  have hu : x * 2^u = k+r := he
  have he' : (2:ℝ)^(u+p) = 2^u * 2^p := pow_add _ _ _
  refine ⟨r / 2^u, -(u:ℤ), -((u+p:ℕ):ℤ), k, k*2^p+c,p,by positivity,?_,?_,hp,?_,?_,?_⟩
  · rw [zpow_neg,zpow_natCast,←one_div]
    exact div_lt_div_of_pos_right hr' (by positivity)
  · have hu' : (2:ℝ)^m ≤ 2^u := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    have hm' := (div_lt_iff₀ h.wid).mp hm
    exact (div_lt_iff₀ (by positivity)).mpr (by
      linarith [mul_le_mul_of_nonneg_right hu' h.wid.le])
  · rw [zpow_neg,zpow_natCast,←div_eq_mul_inv,←add_div]
    exact (eq_div_iff (by positivity)).mpr hu
  · rw [zpow_neg,zpow_natCast,←div_eq_mul_inv,div_div,he',←add_div]
    apply (eq_div_iff (by positivity)).mpr
    push_cast
    rw [←mul_assoc,hu,add_mul,hc,add_assoc]
  · rw [div_div,zpow_neg,zpow_natCast,he',←one_div]
    exact div_lt_div_of_pos_right hr' (by positivity)

lemma remainder_eq {n s c : ℕ} {k : ℤ}
    (he : x = c * (2:ℝ)^k + y) (hq : s / 2^len k n = c)
    (hp : (2:ℝ)^len k n = 2^n * (2:ℝ)^k) :
    x * 2^n - s = y * 2^n - (s % 2^len k n : ℕ) := by
  have hr := Nat.div_add_mod s (2^len k n)
  rw [hq] at hr
  have ht : (2:ℝ)^len k n * c + (s % 2^len k n : ℕ) = s := by exact_mod_cast hr
  rw [he]
  rw [hp] at ht
  linarith

lemma div_bounds (s p : ℕ) :
    (2:ℝ)^p * ((s / 2^p : ℕ) : ℝ) ≤ s ∧
      (s:ℝ)+1 ≤ (2:ℝ)^p * ((s / 2^p : ℕ) : ℝ) + (2:ℝ)^p := by
  constructor
  · exact_mod_cast Nat.mul_div_le s (2^p)
  · have ht : s+1 ≤ 2^p * (s / 2^p) + 2^p := by
      rw [←Nat.mul_succ]
      exact Nat.lt_mul_div_succ _ (by positivity)
    exact_mod_cast ht

lemma close_bounds {p r s : ℕ} {z E : ℝ} (hp : 0 < p) (he : r / 2^p = s)
    (h₁ : E = z - r) (h₂ : E = z / 2^p - s) : 0 ≤ E ∧ E ≤ 1 := by
  obtain ⟨hl,hu⟩ := div_bounds r p
  rw [he] at hl hu
  have hz : E * 2^p = z - s * 2^p := by rw [h₂]; field_simp
  have ht := sub_pos.mpr (one_lt_pow₀ (by norm_num : 1 < (2:ℝ)) hp.ne')
  constructor
  · by_contra! h
    linarith [mul_neg_of_neg_of_pos h ht]
  · by_contra! h
    linarith [mul_pos (sub_pos.mpr h) ht]

/-- At a non-dyadic rational gap start, comparing the two
shifted periodic tails makes the pre-sum an *exact* floor. -/
lemma Witness.exact_sum (h : w.Witness i x d) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, (S (i n) : ℝ) < x * 2^n ∧ x * 2^n < S (i n) + 1 := by
  obtain ⟨y,k,l,c,c',p,hy,hy',hd,hp,hk,hl,hu⟩ := periodic_tail h hn
  have ht : y/2^p < d := (div_le_self hy.le
    (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))).trans_lt hd
  obtain ⟨j,_,hj,_,he⟩ := h.slice y k c p hk hy hy' ht
  obtain ⟨j',_,hj',_,he'⟩ := h.slice (y/2^p) l c' 0 hl (by positivity) hu (by simpa using ht)
  simp only [pow_zero,div_one,Nat.div_one] at hj' he'
  filter_upwards [he,he',hj.coincident hj',(h.ls.cut k c hk hy hy').1,
    (h.ls.cut l c' hl (by positivity) hu).1,w.len_ev k,w.len_ev l] with
    n hn₁ hn₂ hej hc hc' h₁ h₂
  have heq : S (i n) % 2^len k n / 2^p = S (i n) % 2^len l n := by
    rw [←hn₁.2,←hn₂.2,hej]
  have ha := remainder_eq hk (s:=S (i n)) hc h₁
  have hb := remainder_eq hl (s:=S (i n)) hc' h₂
  rw [div_mul_eq_mul_div] at hb
  obtain ⟨la,lb⟩ := close_bounds hp heq ha hb
  constructor
  · apply lt_of_le_of_ne (by linarith)
    intro h'
    exact hn ⟨n, S (i n), h'.symm⟩
  · apply lt_of_le_of_ne (by linarith)
    intro h'
    exact hn ⟨n, S (i n)+1, by push_cast; exact h'⟩

lemma Witness.exact_step (h : w.Witness i x d) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, (J (i n) : ℝ) < d * 2^n ∧ d * 2^n < J (i n) + 1 := by
  obtain ⟨a,k,c,he,_,hv⟩ := h.form
  filter_upwards [hv,w.len_ev k,h.exact_sum hn] with n hh hk hs
  have hr := remainder_eq he (s:=S (i n)) hh.1 hk
  obtain ⟨h₁,h₂⟩ := div_bounds (S (i n) % 2^len k n) a
  rw [hh.2] at h₁ h₂
  have hp : 0 < (2:ℝ)^a := by positivity
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith

end World
end AQ

/-!
## Carries, dyadic points and the left displacement set
-/

namespace AQ

def CarryOK (H : ℝ → Prop) : Prop :=
  ∀ {x d : ℝ}, Gap H x d → ¬ Dy x → ∀ p N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ a : ℕ, a ≤ p → Int.fract (x * 2^(n+a)) + Int.fract (d * 2^(n+a)) ≤ 1

end AQ

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma end_rat (g : Gap w.H x d) : RatPt (x+d) := by
  obtain ⟨a,k,c,he,_⟩ := w.geo.form g
  obtain ⟨q,hq⟩ := w.geo.rational g
  refine ⟨q + (q - c * (2:ℚ)^k) / 2^a, ?_⟩
  push_cast
  rw [←hq]
  congr 1
  exact (eq_div_iff (by positivity)).mpr (by linarith)

lemma dyInteger (w : World) (h : Dy x) :
    ∀ᶠ n in w.F, ∃ m : ℕ, x*2^n = m := by
  obtain ⟨k,c,hc⟩ := h
  filter_upwards [w.big k] with n hn
  exact ⟨c * 2^(n-k), by
    push_cast
    rw [←hc,mul_assoc,←pow_add,Nat.add_sub_of_le hn]⟩

lemma Witness.headroom (h : w.Witness i x d) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, (x+d) * 2^n ≤ S (i n+1) + 1 := by
  by_cases hd : Dy (x+d)
  · filter_upwards [h.exact_sum hn, h.exact_step hn, w.dyInteger hd] with n hs hj ht
    obtain ⟨m,hm⟩ := ht
    have he : (m:ℝ) < (S (i n+1) : ℝ) + 2 := by
      rw [s_succ, Nat.cast_add]
      linarith
    have hl : m < S (i n+1) + 2 := by exact_mod_cast he
    rw [hm]
    exact_mod_cast (show m ≤ S (i n+1) + 1 by omega)
  obtain ⟨v,g⟩ := w.geo.right_gap h.gap.finish (end_rat h.gap) hd
  obtain ⟨j,hj⟩ := witness g
  filter_upwards [h.exact_sum hn, h.exact_step hn, hj.exact_sum hd] with n hs ha hy
  have he : (S (j n) : ℝ) < S (i n+1) + 2 := by
    rw [s_succ,Nat.cast_add]
    linarith
  have ht : S (j n) < S (i n+1) + 2 := by exact_mod_cast he
  have hl : S (j n) ≤ S (i n+1) := by
    by_contra! hlt
    have := no_one hlt
    omega
  have hm : (S (j n) : ℝ) ≤ S (i n+1) := by exact_mod_cast hl
  linarith

lemma frac_eq {n : ℕ} (h : (n:ℝ) < x ∧ x < n+1) :
    Int.fract x = x - n :=
  Int.fract_eq_iff.mpr ⟨by linarith,by linarith,n,by simp⟩

lemma no_carry (g : Gap w.H x d) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, Int.fract (x * 2^n) + Int.fract (d * 2^n) ≤ 1 := by
  obtain ⟨i,h⟩ := witness g
  filter_upwards [h.exact_sum hn,h.exact_step hn,h.headroom hn] with n hs ha ht
  rw [frac_eq hs,frac_eq ha]
  rw [s_succ,Nat.cast_add] at ht
  linarith

theorem carry (w : World) : CarryOK w.H := by
  intro x d g hn p N
  have h : ∀ᶠ n in w.F, ∀ a ∈ Set.Iic p,
      Int.fract (x * 2^(n+a)) + Int.fract (d * 2^(n+a)) ≤ 1 := by
    apply (eventually_all_finite (Set.finite_Iic p)).mpr
    intro a _
    have hn' : ¬ Dy (x*2^a) := by
      rintro ⟨b,c,hc⟩
      exact hn ⟨a+b,c,by rwa [pow_add,←mul_assoc]⟩
    filter_upwards [no_carry (w.geo.gapN g a) hn'] with n ht
    rwa [add_comm n a,pow_add,←mul_assoc,←mul_assoc]
  exact ((w.big N).and h).exists

end World
end AQ

/-!
Dyadic points forced by the absence of carries. The lower bound on all
eventual fractional parts doubles across a nondyadic gap, a variant of
the digit-frequency argument of brennanmceachran (#2489994).
-/

open Filter Topology

namespace AQ
namespace Tail

variable {H : ℝ → Prop} {x d t s : ℝ} {n p : ℕ}

private noncomputable def F (x : ℝ) (n : ℕ) := Int.fract (x * 2^n)

private theorem frac_positive (hx : 0 < x) (hn : ¬ Dy x) (n : ℕ) : 0 < F x n := by
  apply lt_of_le_of_ne (Int.fract_nonneg _)
  intro he
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp he.symm
  change (z:ℝ) = x * 2^n at hz
  have hz0 : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by rw [hz]; positivity)
  exact hn ⟨n,z.toNat,hz.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hz0).symm)⟩

private theorem frac_lower (hx : 0 < x) (hr : RatPt x) (hn : ¬ Dy x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ F x i := by
  obtain ⟨a,b,hb,he⟩ := Zoom.coord hx hr
  have hb' : (0:ℝ) < b := by positivity
  refine ⟨1/b,by positivity,fun i => ?_⟩
  have hf : F x i = ((a * 2^i % b:ℕ):ℝ) / b := by
    unfold F
    rw [←Int.fract_div_natCast_eq_div_natCast_mod]
    congr 1
    push_cast
    rw [eq_div_iff hb'.ne',mul_right_comm,he]
  have hh := frac_positive hx hn i
  rw [hf] at hh ⊢
  have hm : (0:ℝ) < ((a * 2^i % b:ℕ):ℝ) := by
    simpa using (lt_div_iff₀ hb').mp hh
  have hm' : 1 ≤ a * 2^i % b := Nat.cast_pos.mp hm
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm') hb'.le

private theorem frac_period (hx : 0 < x) (hr : RatPt x) (hn : ¬ Dy x) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ i : ℕ in atTop, F x (i+p) = F x i := by
  obtain ⟨r,_,_,j,k,p,c,_,_,_,_,he,hp,_,hc⟩ := Zoom.periodic hx hr hn
  refine ⟨p,hp,?_⟩
  filter_upwards [eventually_ge_atTop j] with i hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold F
  apply Int.fract_eq_fract.mpr
  refine ⟨((k:ℤ)*2^p+c-k)*2^a,?_⟩
  push_cast
  rw [pow_add _ (j+a) p,← mul_assoc, pow_add _ j a,← mul_assoc, he]
  linear_combination (2:ℝ)^a * hc

private theorem frac_translate (g : Geo H) (h : Gap H x d) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, F d (n+a) = F x n := by
  obtain ⟨a,k,c,he,_⟩ := g.form h
  refine ⟨a, ?_⟩
  filter_upwards [eventually_ge_atTop (-k).toNat] with n hn
  have hz : (2:ℝ)^k * 2^n = 2^(k+n).toNat := by
    rw [←zpow_natCast _ n,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      ← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  unfold F
  symm
  apply Int.fract_eq_fract.mpr
  refine ⟨(c:ℤ)*2^(k+n).toNat,?_⟩
  push_cast
  rw [he,pow_add,←hz]
  ring

private theorem finish_rat (g : Geo H) (h : Gap H x d) : RatPt (x+d) := by
  obtain ⟨q,hq⟩ := g.rational h
  obtain ⟨a,k,c,he,_⟩ := g.form h
  refine ⟨q + (q - c * (2:ℚ)^k)/2^a, ?_⟩
  push_cast
  rw [← hq]
  congr 1
  rw [eq_div_iff (by positivity)]
  linarith

private theorem propagate {f : ℕ → Prop} (hp : 0 < p)
    (hper : ∀ i ≥ n, f i → f (i+p)) (hblock : ∀ i : ℕ, i ≤ p → f (n+i)) :
    ∀ᶠ i in atTop, f i := by
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a ≤ p
    · exact hblock a ha
    · simpa only [show n+(a-p)+p = n+a by omega] using
        hper (n+(a-p)) (by omega) (ih (a-p) (by omega))

private theorem frac_add (hx : 0 < x+d) (hn : ¬ Dy (x+d))
    (hc : F x n + F d n ≤ 1) : F (x+d) n = F x n + F d n := by
  have he : F (x+d) n = Int.fract (F x n + F d n) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊x * 2^n⌋ + ⌊d * 2^n⌋,?_⟩
    rw [Int.cast_add, add_mul]
    unfold F
    linarith [Int.fract_add_floor (x*2^n),Int.fract_add_floor (d*2^n)]
  have hh := frac_positive hx hn n
  rw [he] at hh ⊢
  refine Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _),
    lt_of_le_of_ne hc ?_⟩
  intro eq
  rw [eq, Int.fract_one] at hh
  exact lt_irrefl _ hh

-- Each successor which is still nondyadic doubles the lower bound
-- for its fractional parts. CarryOK need only hold in one complete period.
private theorem double_lower (g : Geo H) (hc : CarryOK H)
    (h : Gap H x d) (hn : ¬ Dy x) (hy : ¬ Dy (x+d)) (hs : ∀ᶠ i in atTop, s ≤ F x i) :
    ∀ᶠ i in atTop, 2*s ≤ F (x+d) i := by
  obtain ⟨a,ha⟩ := frac_translate g h
  have hs' : ∀ᶠ i in atTop, s ≤ F d i := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.and ha)
    filter_upwards [eventually_ge_atTop (M+a)] with i hi
    obtain ⟨hl,he⟩ := hM (i-a) (by omega)
    rw [Nat.sub_add_cancel (by omega : a ≤ i)] at he
    exact hl.trans_eq he.symm
  obtain ⟨p,hp,hper⟩ := frac_period (g.pos h.finish) (finish_rat g h) hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hs.and hs').and hper)
  obtain ⟨n,hnN,hblock⟩ := hc h hn p N
  refine propagate (n:=n) hp (fun i hi => ?_) ?_
  · rw [(hN i (by omega)).2]
    exact id
  intro j hj
  have he := frac_add (g.pos h.finish) hy (n:=n+j) (hblock j hj)
  rw [he, two_mul]
  exact add_le_add (hN _ (by omega : N ≤ n+j)).1.1 (hN _ (by omega : N ≤ n+j)).1.2

private theorem dy_one (g : Geo H) (hx : H x) (hd : Dy x) : H 1 := by
  obtain ⟨b,c,hb⟩ := hd
  have hh : H c := hb ▸ (g.scale x b).mp hx
  have hc : 0 < c := by exact_mod_cast g.pos hh
  obtain ⟨k,m,⟨t,ht⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  have hM : H m := by
    apply (g.scale _ k).mpr
    rw [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at hh
    exact hh
  apply g.suffix _ 1 t (by norm_num) (by norm_num)
  rw [ht] at hM
  push_cast at hM
  simpa [mul_comm] using hM

end Tail

open Tail in
theorem Geo.one {H : ℝ → Prop} (g : Geo H) (hc : CarryOK H) : H 1 := by
  by_contra h
  have hd : ∀ {x}, H x → ¬ Dy x := fun hx hn => h (dy_one g hx hn)
  obtain ⟨x,d,hg,_,_⟩ := g.cover _ (by norm_num : (0:ℝ)<1) h
  obtain ⟨δ,hδ,hb⟩ := frac_lower (g.pos hg.start) (g.rational hg) (hd hg.start)
  have walk : ∀ n : ℕ, ∃ y w, Gap H y w ∧ ∀ᶠ i in atTop, 2^n*δ ≤ F y i := by
    intro n
    induction n with
    | zero => exact ⟨x,d,hg,by simpa using (Eventually.of_forall hb : ∀ᶠ i in atTop, δ ≤ F x i)⟩
    | succ n ih =>
      obtain ⟨y,w,hy,hy'⟩ := ih
      obtain ⟨v,hv⟩ := g.right_gap hy.finish (finish_rat g hy) (hd hy.finish)
      refine ⟨_,_,hv,?_⟩
      rw [pow_succ', mul_assoc]
      exact double_lower g hc hy (hd hy.start) (hd hy.finish) hy'
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  obtain ⟨y,_,_,hi⟩ := walk n
  obtain ⟨i,he⟩ := hi.exists
  exact (not_lt.mpr (((div_lt_iff₀ hδ).mp hn).le.trans he)) (Int.fract_lt_one _)

namespace Tail
variable {H : ℝ → Prop} {x d t : ℝ} {p : ℕ}

-- Two identical eventually periodic tails cannot be added without a carry.
private theorem equal_tail_bad (g : Geo H) (hc : CarryOK H)
    (h : Gap H x d) (hx : ¬ Dy x) (he : ∀ᶠ i in atTop, F d i = F x i) : False := by
  have hx0 := g.pos h.start
  have hn : ¬ Dy (x+x) := by
    rintro ⟨b,c,hb⟩
    exact hx ⟨b+1,c,by rw [pow_succ]; linarith⟩
  obtain ⟨δ,hδ,hlo⟩ := frac_lower hx0 (g.rational h) hx
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨n,hnN,hb⟩ := hc h hx m N
  have double : ∀ j ≤ m, 2^j * δ ≤ F x (n+j) := by
    intro j hj
    induction j with
    | zero => simpa using hlo n
    | succ j ih =>
      have hh : F x (n+j) + F d (n+j) ≤ 1 := hb j (by omega)
      rw [hN (n+j) (by omega)] at hh
      have hfi := frac_add (by positivity : 0 < x+x) hn hh
      have hfx : F x (n+(j+1)) = F (x+x) (n+j) := by
        unfold F
        rw [← Nat.add_assoc, pow_succ, add_mul]
        ring_nf
      rw [hfx,hfi,pow_succ]
      linarith [ih (by omega)]
  exact (not_lt.mpr (((div_lt_iff₀ hδ).mp hm).le.trans (double m le_rfl)))
    (Int.fract_lt_one _)

private theorem period_mul (hp : ∀ᶠ i in atTop, F t (i+p) = F t i) (m : ℕ) :
    ∀ᶠ i in atTop, F t (i+p*m) = F t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop N] with i hi
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc,hN _ (by omega),ih]

-- A gap at 2^i-t whose scaled mesh has removed a multiple of the period
-- has exactly the same eventual binary tail as its width.
private theorem equal_tail {a i K : ℕ} {z : ℤ}
    (hp : ∀ᶠ n in atTop, F t (n+a) = F t n)
    (he : (2:ℝ)^K * (d+t/2^a) = z) :
    ∀ᶠ n in atTop, F d n = F (2^i-t) n := by
  have he' : (2:ℝ)^K * (d*2^a+t) = (z:ℝ) * 2^a := by
    rw [←he, mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (N+K+a)] with j hj
  have hja : a ≤ j := by omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hja
  obtain ⟨l,hl⟩ := Int.fract_eq_fract.mp (hN n (by omega))
  apply Int.fract_eq_fract.mpr
  refine ⟨z * 2^a * 2^(n-K) - 2^i * 2^(n+a) + l, ?_⟩
  have hnk : (2:ℝ)^K * 2^(n-K) = 2^n := by
    rw [←pow_add,Nat.add_sub_of_le (by omega : K ≤ n)]
  push_cast
  rw [← he',mul_right_comm _ _ ((2:ℝ)^(n-K)),hnk]
  rw [pow_add] at hl ⊢
  linarith

private theorem minus_power {i : ℕ} (ht0 : 0 < t) (ht : ¬ Dy t) : ¬ Dy ((2:ℝ)^i - t) := by
  rintro ⟨k,c,hc⟩
  have hle : c ≤ 2^i * 2^k := by
    exact_mod_cast (show (c:ℝ) ≤ 2^i * 2^k by linarith [show 0 < t * 2^k by positivity])
  exact ht ⟨k,2^i * 2^k-c,by rw [Nat.cast_sub hle];push_cast;linarith⟩

-- Integers with convergent real casts eventually agree.
private theorem int_stable {z : ℕ → ℤ} {L : ℝ}
    (hz : Tendsto (fun i => (z i : ℝ)) atTop (𝓝 L)) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, z i = z j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hz.eventually (lt_mem_nhds (show L-1/3 < L by linarith))).and
      (hz.eventually (gt_mem_nhds (show L < L+1/3 by linarith))))
  have aux : ∀ i ≥ N, ∀ j ≥ N, z i < z j + 1 := by
    intro i hi j hj
    exact_mod_cast (show (z i:ℝ) < z j + 1 by linarith [(hN i hi).2,(hN j hj).1])
  refine ⟨N,fun i hi j hj => ?_⟩
  have := aux i hi j hj
  have := aux j hj i hi
  omega

private theorem mesh_stable {a : ℕ → ℕ} {z : ℕ → ℤ} {d : ℕ → ℝ} {K : ℕ}
    (hd : StrictMono d) (hb : ∀ i, d i ≤ t)
    (he : ∀ i, (2:ℝ)^K * (d i + t/2^(a i)) = z i) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, z i = z j := by
  have hlim := tendsto_atTop_ciSup hd.monotone
    (show BddAbove (Set.range d) from ⟨t,by rintro _ ⟨i,rfl⟩; exact hb i⟩)
  have htop : Tendsto a atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    by_contra hno
    have hfre : ∃ᶠ i in atTop, a i < M := by simpa [frequently_atTop] using hno
    have hp : ∃ᶠ i in atTop, ∃ v ∈ Finset.range M, a i = v :=
      hfre.mono fun i hi => ⟨a i, Finset.mem_range.mpr hi,rfl⟩
    obtain ⟨v,_,hv⟩ := (frequently_exists_finset _).mp hp
    obtain ⟨f,hf,heq⟩ := frequently_iff_seq_forall.mp hv
    have hz : Tendsto (fun i => (z (f i):ℝ)) atTop (𝓝
        (2^K * ((⨆ i, d i) + t/2^v))) := by
      refine (((hlim.comp hf).add_const (t/2^v)).const_mul ((2:ℝ)^K)).congr'
        (Eventually.of_forall fun i => ?_)
      simpa only [Function.comp_apply,heq i] using he (f i)
    obtain ⟨N,hN⟩ := int_stable (z:=fun i => z (f i)) hz
    obtain ⟨j,hj,hj'⟩ :=
      ((eventually_ge_atTop N).and (hf.eventually (eventually_gt_atTop (f N)))).exists
    have he' := he (f N)
    rw [heq N,hN N le_rfl j hj] at he'
    have hj'' := he (f j)
    rw [heq j] at hj''
    exact (hd hj').ne (add_right_cancel
      (mul_left_cancel₀ (by positivity : (2:ℝ)^K ≠ 0) (he'.trans hj''.symm)))
  have hh : Tendsto (fun i => t/(2:ℝ)^(a i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp htop)
  exact int_stable (((hlim.add hh).const_mul ((2:ℝ)^K)).congr' (Eventually.of_forall he))

-- Once the mesh is constant, the deleted-digit count increases each
-- step, and its upper bound i+A forces it to hit every residue class.
private theorem hit_multiple {a : ℕ → ℕ} {z : ℕ → ℤ} {d : ℕ → ℝ} {A K : ℕ}
    (hp : 0 < p) (ht : 0 < t) (hd : StrictMono d) (hb : ∀ i, d i ≤ t)
    (ha : ∀ i, a i ≤ i+A) (he : ∀ i, (2:ℝ)^K * (d i + t/2^(a i)) = z i) :
    ∃ i m, a i = p*m := by
  obtain ⟨N,hN⟩ := mesh_stable hd hb he
  have ht' : ∀ i ≥ N, a i < a (i+1) := by
    intro i hi
    have h := (he i).trans ((congrArg Int.cast (hN i hi (i+1) (by omega))).trans
      (he (i+1)).symm)
    have h' := mul_left_cancel₀ (by positivity : (2:ℝ)^K ≠ 0) h
    by_contra! hn
    have hl := div_le_div_of_nonneg_left ht.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
    linarith [hd (Nat.lt_succ_self i)]
  let S : Set ℕ := {v | ∃ i ≥ N, i+A-a i = v}
  obtain ⟨j,hj,heq⟩ := Nat.sInf_mem (s:=S) ⟨N+A-a N,N,le_rfl,rfl⟩
  have hg : ∀ i ≥ j, a i = a j + (i-j) := by
    intro i hi
    have hlo : sInf S ≤ i+A-a i := Nat.sInf_le (s:=S) ⟨i,hj.trans hi,rfl⟩
    have hh : a j + (i-j) ≤ a i := by
      induction i,hi using Nat.le_induction with
      | base => simp
      | succ i hi ih => have := ht' i (hj.trans hi); omega
    have := ha i
    have := ha j
    omega
  have hh := Nat.le_mul_of_pos_left (a j) hp
  exact ⟨j+(p*a j-a j),a j, by rw [hg _ (by omega)]; omega⟩

private theorem left_mono (g : Geo H) (h1 : H 1) (ht : 0 < t) {N : ℕ} {d : ℕ → ℝ}
    (hg : ∀ i, Gap H ((2:ℝ)^(N+i)-t) (d i)) :
    StrictMono d ∧ ∀ i, d i ≤ t := by
  have hb : ∀ i, d i ≤ t := by
    intro i
    have hh : H (2^(N+i)) := by simpa using (g.scale _ (N+i)).mp h1
    linarith [(hg i).jump _ hh (by linarith)]
  refine ⟨strictMono_nat_of_lt_succ ?_,hb⟩
  intro i
  have hne : d i ≠ d (i+1) := by
    intro he
    have hgi := hg i
    rw [he] at hgi
    have hh := g.inj hgi (hg (i+1))
    have hp := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2)
      (show N+i < N+(i+1) by omega)
    linarith
  refine lt_of_le_of_ne ?_ hne
  rcases (hb (i+1)).eq_or_lt with he | hl
  · rw [he]
    exact hb i
  have hs : H ((2:ℝ)^(N+i) - t + d (i+1)) := by
    apply g.suffix _ (N+i) 1
    · exact add_pos (g.pos (hg i).start) (hg (i+1)).wid
    · linarith
    convert (hg (i+1)).finish using 1
    rw [Nat.cast_one, ← Nat.add_assoc, pow_succ]
    ring
  exact le_of_add_le_add_left ((hg i).jump _ hs (lt_add_of_pos_right _ (hg (i+1)).wid))

end Tail

open Tail in
theorem Geo.k_rat {H : ℝ → Prop} (g : Geo H) (hc : CarryOK H) (t : ℝ)
    (ht : 0 < t) (hr : RatPt t) (hk : ∀ᶠ i : ℕ in atTop, H (2^i - t)) : Dy t := by
  by_contra hn
  obtain ⟨p,hp,hper⟩ := frac_period ht hr hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  have hgap : ∀ i : ℕ, ∃ d, Gap H ((2:ℝ)^(N+i)-t) d := by
    intro i
    apply g.right_gap (hN _ (by omega)) _ (minus_power ht hn)
    obtain ⟨q,hq⟩ := hr
    exact ⟨2^(N+i)-q, by push_cast;rw [hq]⟩
  choose d hg using hgap
  obtain ⟨hd,hb⟩ := left_mono g (g.one hc) ht hg
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/d 0) (by norm_num : (1:ℝ)<2)
  have hmesh : ∀ i : ℕ, ∃ (a : ℕ) (z : ℤ), a ≤ i+(N+K) ∧
      (2:ℝ)^K * (d i + t/2^a) = z := by
    intro i
    have hh : Gap H ((1:ℝ)*2^(N+i) + -t) (d i) := by simpa [sub_eq_add_neg] using hg i
    have hl : 1 ≤ d i * 2^K := by
      have h0 := (div_lt_iff₀ (hg 0).wid).mp hK
      linarith [mul_le_mul_of_nonneg_left (hd.monotone (Nat.zero_le i))
        (by positivity : (0:ℝ) ≤ 2^K)]
    obtain ⟨a,z,ha,hz⟩ := Zoom.on_mesh_bound g (r:=1) (b:=1) (m:=1)
      (by norm_num) hh (by linarith) hl
    exact ⟨a,z,by omega,by simpa [neg_div] using hz⟩
  choose a z ha he using hmesh
  obtain ⟨i,m,hi⟩ := hit_multiple hp ht hd hb ha he
  have hper' : ∀ᶠ n in atTop, F t (n+a i) = F t n := by
    rw [hi]
    exact period_mul hper m
  exact equal_tail_bad g hc (hg i) (minus_power ht hn) (equal_tail hper' (he i))

end AQ

/-!
## A jump at one dyadic point forces a jump at every dyadic point in H
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma one_from_int (m : ℕ) (h : Gap w.H m d) : ∃ v, Gap w.H 1 v := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    have hm : 0 < m := by exact_mod_cast h.start.1
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨k,hk⟩ := he
      have hm' : (m:ℝ) / 2^1 = k := by rw [hk]; push_cast; ring
      have hg := w.geo.gapD h 1
      rw [hm'] at hg
      exact ih k (by omega) hg
    · obtain ⟨k,hk⟩ := ho
      obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : 1 < (2:ℝ))
      obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (m:ℝ) (by norm_num : 1 < (2:ℝ))
      have he : (2:ℝ)^(a+b) * (1/2^a) = 2^b := by rw [pow_add]; field_simp
      obtain ⟨v,g,_⟩ := transfer h 1 1 k a (a+b) (by rw [hk];push_cast;ring)
        (by norm_num) (by norm_num)
        ((div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm d]; exact (div_lt_iff₀ h.wid).mp ha))
        (by rw [he]; exact hb)
      rw [he] at g
      exact ⟨_,by simpa using w.geo.gapD g b⟩

lemma one_from_dy (h : Gap w.H x d) (hx : Dy x) : ∃ v, Gap w.H 1 v := by
  obtain ⟨k,c,hc⟩ := hx
  have hg := w.geo.gapN h k
  rw [hc] at hg
  exact one_from_int _ hg

lemma int_from_one (h : Gap w.H 1 d) (m : ℕ) (hm : w.H m) : ∃ v, Gap w.H m v := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm0 : 0 < m := by exact_mod_cast hm.1
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨k,hk⟩ := he
      have hm' : (m:ℝ) = k * 2^1 := by rw [hk]; push_cast;ring
      rw [hm',←w.scale] at hm
      obtain ⟨v,hg⟩ := ih k (by omega) hm
      exact ⟨_,by rw [hm']; exact w.geo.gapN hg 1⟩
    · obtain ⟨k,hk⟩ := ho
      have he : (m:ℝ) = k * 2 + 1 := by rw [hk];push_cast;ring
      obtain ⟨x,v,g,hx,hb⟩ := near hm (b := (m:ℝ)+min 1 d)
        (lt_add_of_pos_right _ (lt_min zero_lt_one h.wid))
      rcases hx.eq_or_lt with ht|ht
      · exact ⟨v,ht.symm ▸ g⟩
      have ha := min_le_left (1:ℝ) d
      have hd := min_le_right (1:ℝ) d
      have hu := w.suffix (x - k*2) 1 k (by linarith) (by rw [pow_one]; linarith)
        (by simpa using g.start)
      have := h.jump _ hu (by linarith)
      linarith

lemma dy_from_one (h : Gap w.H 1 d) (hy : w.H y) (he : Dy y) : ∃ v, Gap w.H y v := by
  obtain ⟨k,c,hc⟩ := he
  obtain ⟨v,hg⟩ := int_from_one h c (hc ▸ (w.scale _ k).mp hy)
  have ht := w.geo.gapD hg k
  rw [← hc,mul_div_cancel_right₀ _ (by positivity)] at ht
  exact ⟨_,ht⟩

lemma dy_sum (x : ℝ) (k : ℕ) (hx : Dy x) : Dy (x + 1/2^k) := by
  obtain ⟨r,c,hc⟩ := hx
  refine ⟨r+k,c*2^k+2^r,?_⟩
  push_cast
  rw [pow_add,←hc]
  field_simp

end World
end AQ

/-!
## Not all sufficiently large all-ones numbers can be running sums
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma power_prefix (a n : ℕ) (ha : a ≤ n) :
    (2^n - 1) / 2^a = 2^(n-a) - 1 := by
  have hn : (2:ℕ)^n = 2^(n-a) * 2^a := by rw [←pow_add,Nat.sub_add_cancel ha]
  have hh : 1 ≤ (2:ℕ)^(n-a) := by exact Nat.one_le_pow _ _ (by decide)
  have ht : 0 < (2:ℕ)^a := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,one_mul,←hn]
    omega
  · rw [Nat.sub_add_cancel hh,←hn]
    have : 0 < (2:ℕ)^n := by positivity
    omega

lemma L.decrement (hf : w.L f x) (hg : ∀ᶠ n in w.F, g n + 1 = f n) : w.L g x := by
  have ht := hf.lim.sub (w.small 1)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hg] with n hn
  simp only [M,←hn,Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_right]

lemma mer_witness (w : World) (hall : ∀ᶠ n in atTop, MS n) :
    ∃ (i : ℕ → ℕ) (b : ℕ), w.Witness i 1 (1 / 2^b) ∧
      ∀ᶠ n in w.F, S (i n) = 2^n - 1 ∧ J (i n) = 2^(n-b) - 1 := by
  obtain ⟨b,hb⟩ := mer_large hall
  obtain ⟨i,hi⟩ := pick (w:=w) (w.large hb)
  refine ⟨i,b,⟨by norm_num,by positivity,w.unit.decrement ?_,(w.unit.highDigits b).decrement ?_⟩,hi⟩
  · filter_upwards [hi] with n hn
    change S (i n) + 1 = _
    rw [hn.1,Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]
  · filter_upwards [hi,w.big b] with n hn ht
    change J (i n) + 1 = _
    rw [hn.2,Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]
    exact (Nat.pow_div ht (by decide : 0 < 2)).symm

lemma low_slice {n a b : ℕ} (hn : b+a+1 ≤ n) :
    ((2^n - 1) + (2^(n-b) - 1)) % 2^(n-(b+a)) + 1 = (2^n-1)/2^(b+a) := by
  let k := n-(b+a)
  change _ % 2^k + 1 = _
  rw [power_prefix _ _ (by omega)]
  change _ % 2^k + 1 = 2^k - 1
  have hk : 2 ≤ (2:ℕ)^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k]; omega : 1 ≤ k)
  have h₁ : (2:ℕ)^n = 2^k * 2^(b+a) := by rw [←pow_add];congr 1;dsimp [k];omega
  have h₂ : (2:ℕ)^(n-b) = 2^k * 2^a := by rw [←pow_add];congr 1;dsimp [k];omega
  have he : (2^n - 1) + ((2:ℕ)^(n-b) - 1) = (2^k - 2) + 2^k * (2^(b+a) + 2^a - 1) := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one,←h₁,←h₂]
    have : (2:ℕ)^k ≤ 2^n := Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)
    have : 0 < (2:ℕ)^(n-b) := by positivity
    have : 0 < (2:ℕ)^n := by positivity
    omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  omega

lemma used_equal {z : ℝ} {f g : ℕ → ℕ}
    (h : w.Witness i x d) (h' : w.Witness j y v)
    (hf : w.L f z) (hg : w.L g z) (hz : 0 < z) (hd : z < d) (hv : z < v)
    (hs : ∀ᶠ n in w.F, (bin (f n)).IsInfix (bin (S (i n))))
    (ht : ∀ᶠ n in w.F, (bin (g n)).IsInfix (bin (S (j n)))) :
    ∀ᶠ n in w.F, f n = g n := by
  obtain ⟨_,_,a,_,ha⟩ := h.used hf hz hd hs
  obtain ⟨_,_,b,_,hb⟩ := h'.used hg hz hv ht
  filter_upwards [ha,hb,a.coincident b] with n hn hm he
  rw [←hn.2,←hm.2,he]

lemma not_all (w : World) (hall : ∀ᶠ n in atTop, MS n) : False := by
  obtain ⟨i,b,h,hi⟩ := w.mer_witness hall
  have hd : 1 / (2:ℝ)^b < 1 := by linarith [h.bound]
  have hp : 0 < 1 / (2:ℝ)^b := by positivity
  obtain ⟨v,q⟩ := dy_from_one h.gap h.gap.finish
    (dy_sum 1 b ⟨0,1,by norm_num⟩)
  obtain ⟨j,qj⟩ := witness q
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt
    ((1/2^b) / min (1/2^b) v) (by norm_num : 1 < (2:ℝ))
  let z := 1/(2:ℝ)^(b+a)
  have hz : 0 < z := by dsimp [z];positivity
  have he : 1 / (2:ℝ)^b / 2^a = z := by rw [div_div,←pow_add]
  have hl : z < min (1/2^b) v := by
    rw [←he]
    exact (div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ (lt_min hp q.wid)).mp ha)
  obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hl
  let f := fun n => S (i n) / 2^(b+a)
  have hf : w.L f z := h.ls.highDigits (b+a)
  have hsub : ∀ᶠ n in w.F, (bin (f n)).IsInfix (bin (S (i n))) :=
    Eventually.of_forall fun n => bpref (s_pos (i n)) _
  have hj := qj.after h.last
  rcases w.splitU (fun n => S (j n) = S (i n+1)) with hlow|hhigh
  · let g := fun n => S (j n) % 2^(n-(b+a))
    have hg : ∀ᶠ n in w.F, g n+1 = f n := by
      filter_upwards [hlow,hi,w.big (b+a+1)] with n hn hh ht
      dsimp [f,g]
      rw [hn,s_succ,hh.1,hh.2]
      exact low_slice ht
    have hgl := hf.decrement hg
    have hsub' : ∀ᶠ n in w.F, (bin (g n)).IsInfix (bin (S (j n))) := by
      filter_upwards [(hgl.top hz).eventually_gt_atTop 0] with n hn
      have ht := bins (s_pos (j n)) (n-(b+a)) 0
      simp only [pow_zero,Nat.div_one] at ht
      exact ht.resolve_left hn.ne'
    obtain ⟨n,hn,ht⟩ := (hg.and (used_equal h qj hf hgl hz hl₁ hl₂ hsub hsub')).exists
    omega
  · have hy : 1 + 1/(2:ℝ)^b = (1:ℕ) * (2:ℝ)^(0:ℤ) + 1/2^b := by simp
    obtain ⟨hw,hw'⟩ := qj.ls.cut 0 1 hy hp (by simpa using hd)
    have hg := hw'.highDigits a
    rw [he] at hg
    have hsub' : ∀ᶠ n in w.F, (bin (S (j n) % 2^(len 0 n) / 2^a)).IsInfix
        (bin (S (j n))) := by
      filter_upwards [(hg.top hz).eventually_gt_atTop 0] with n hn
      exact (bins (s_pos (j n)) (len 0 n) a).resolve_left hn.ne'
    have heq := used_equal h qj hf hg hz hl₁ hl₂ hsub hsub'
    obtain ⟨n,hn,hm,hw₁,hi₁,hj₁,hn₁⟩ :=
      (heq.and (hhigh.and (hw.and (hi.and (hj.and (w.big (b+a))))))).exists
    have hlt := no_one (lt_of_le_of_ne hj₁ (Ne.symm hm))
    rw [s_succ, hi₁.1,hi₁.2] at hlt
    have hde := Nat.div_add_mod (S (j n)) (2^len 0 n)
    have hw₂ : S (j n) / 2^len 0 n = 1 := hw₁
    rw [hw₂,mul_one,show len 0 n = n by simp [len]] at hde
    have hle : 2^(n-b) ≤ S (j n) % 2^n := by omega
    have hdv := Nat.div_le_div_right (c:=2^a) hle
    rw [Nat.pow_div (by omega : a ≤ n-b) (by decide), Nat.sub_sub] at hdv
    change S (i n) / 2^(b+a) = S (j n) % 2^len 0 n / 2^a at hn
    rw [hi₁.1,power_prefix _ _ hn₁,show len 0 n = n by simp [len]] at hn
    have : 0 < (2:ℕ)^(n-(b+a)) := by positivity
    omega

end World
end AQ

/-!
## Extremal widths of binary word families

This part is independent of the construction by ultrafilters.
K consists of displacements t for which 2^i-t belongs to H whenever
positive. We use the least positive integer u in K. For a family
P*2^i-u at unbounded lengths i, the gap lengths after passing to a
subfamily have the form (P*2^i-u)/2^(i+v). Write W=P/2^v for their
limit. The new block gives a transition W ↦ (2^k-u+W)/2^r.
The lemmas safe_block, grow, extremal, whole and no_big respectively
keep this transition below one, realize it with nondecreasing width,
pass to a fixed point, use the dyadic constraint, and exclude the
exceptional fixed point.
-/

open Filter Topology

namespace AQ

structure EndHyp (H : ℝ → Prop) : Prop where
  closed_pos : ∀ f : ℕ → ℝ, ∀ t : ℝ, 0 < t → Tendsto f atTop (𝓝 t) →
    (∀ᶠ i in atTop, H (f i)) → H t
  scale : ∀ x : ℝ, ∀ n : ℕ, H x ↔ H (x * 2^n)
  suffix : ∀ x : ℝ, ∀ k c : ℕ, 0 < x → x < 2^k → H (c * 2^k + x) → H x
  jump : ∀ n : ℕ, 0 < n → H n → ∃ r : ℕ, H ((n:ℝ) + n / 2^r) ∧
    ∀ y : ℝ, H y → (n:ℝ) < y → (n:ℝ) + n / 2^r ≤ y
  hit : ∃ u : ℕ, 0 < u ∧ (∀ᶠ i : ℕ in atTop, H (2^i - u))
  rat : ∀ t : ℝ, 0 < t → (∃ q : ℚ, t = q) → (∀ᶠ i : ℕ in atTop, H (2^i - t)) →
    ∃ r n : ℕ, t * 2^r = n

namespace EndHyp

variable {H : ℝ → Prop} {u P i j k v : ℕ} {x d W : ℝ}

private theorem pow_top : Tendsto (fun i : ℕ => (2:ℝ)^i) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The left zoom: all sufficiently high powers can be approached at displacement t. -/
private def K (H : ℝ → Prop) (t : ℝ) : Prop :=
  ∀ j : ℕ, t < 2^j → H (2^j - t)

private theorem k_ev {t : ℝ} (ht : K H t) :
    ∀ᶠ j : ℕ in atTop, H (2^j - t) := by
  filter_upwards [pow_top.eventually (eventually_gt_atTop t)] with j hj
  exact ht j hj

private theorem shift (h : EndHyp H) {t : ℝ} (ht : 0 < t) (hj : t < 2^j)
    (hji : j ≤ i) (hp : 0 < P) (hi : H (P * 2^i - t)) : H (2^j - t) := by
  apply h.suffix _ j (P * 2^(i-j) - 1) (by linarith) (by linarith)
  have hc : 1 ≤ P * 2^(i-j) := Nat.mul_pos hp (by positivity)
  rw [Nat.cast_sub hc]
  push_cast
  have he : (2:ℝ)^i = 2^(i-j) * 2^j := by rw [← pow_add, Nat.sub_add_cancel hji]
  convert hi using 1
  rw [he]
  ring

private theorem k_frequently (h : EndHyp H) {t : ℝ} (ht : 0 < t)
    (ha : ∃ᶠ i : ℕ in atTop, H (2^i - t)) : K H t := by
  intro j hj
  obtain ⟨i,hji,hi⟩ := frequently_atTop.mp ha j
  exact h.shift ht hj hji (P := 1) (by decide) (by simpa using hi)

private theorem k_closed (h : EndHyp H) {t : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 t)) (hk : ∀ n, K H (f n)) : K H t := by
  intro j hj
  refine h.closed_pos _ _ (by linarith) (tendsto_const_nhds.sub hf) ?_
  filter_upwards [hf.eventually (gt_mem_nhds hj)] with n hn using hk n j hn

private def Minimal (H : ℝ → Prop) (u : ℕ) : Prop :=
  0 < u ∧ K H u ∧ ∀ a : ℕ, 0 < a → K H a → u ≤ a

private theorem minimal (h : EndHyp H) : ∃ u, Minimal H u := by
  classical
  have he : ∃ u : ℕ, 0 < u ∧ K H u := by
    obtain ⟨u,hu,hk⟩ := h.hit
    exact ⟨u,hu,h.k_frequently (by positivity) hk.frequently⟩
  exact ⟨Nat.find he, (Nat.find_spec he).1, (Nat.find_spec he).2,
    fun a ha hk => Nat.find_min' he ⟨ha,hk⟩⟩

private theorem no_power (h : EndHyp H) (hu : Minimal H u) (hu' : 1 < u) (r : ℕ) :
    u ≠ 2^r := by
  intro he
  have hk : K H 1 := by
    intro i hi
    apply (h.scale _ r).mpr
    have hr : (u:ℝ) = 2^r := by exact_mod_cast he
    rw [sub_mul, ← pow_add, one_mul, ← hr]
    apply hu.2.1
    rw [pow_add,hr]
    exact lt_mul_of_one_lt_left (by positivity) hi
  have := hu.2.2 1 (by decide) (by simpa using hk)
  omega

-- An actual right gap, with a specified power-of-two ratio.
private def Gap (H : ℝ → Prop) (x : ℝ) (r : ℕ) : Prop :=
  H x ∧ H (x + x / 2^r) ∧ ∀ y : ℝ, H y → x < y → x + x / 2^r ≤ y

private theorem jump_real (h : EndHyp H) (hx : 0 < x) (hi : ∃ m : ℕ, x = m)
    (hh : H x) : ∃ r, Gap H x r := by
  obtain ⟨m,rfl⟩ := hi
  obtain ⟨r,hr⟩ := h.jump m (by exact_mod_cast hx) hh
  exact ⟨r,hh,hr⟩

private theorem int_word (hp : u < P) (i : ℕ) :
    0 < (P:ℝ) * 2^i - u ∧ ∃ m : ℕ, (P:ℝ) * 2^i - u = m := by
  have hpi : u < P * 2^i :=
    hp.trans_le (Nat.le_mul_of_pos_right P (by positivity))
  refine ⟨sub_pos.mpr (by exact_mod_cast hpi), P * 2^i - u, ?_⟩
  rw [Nat.cast_sub hpi.le]
  push_cast
  rfl

private theorem upper (h : EndHyp H) (hu : 0 < u) (hij : i < j)
    (hi : Gap H ((P:ℝ) * 2^i - u) v) (hj : H ((P:ℝ) * 2^j - u)) :
    ((P:ℝ) * 2^i - u) / 2^v ≤ u - (u:ℝ) / 2^(j-i) := by
  have hy : H ((P:ℝ) * 2^i - (u:ℝ) / 2^(j-i)) := by
    apply (h.scale _ (j-i)).mpr
    rw [sub_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le,
      div_mul_cancel₀ _ (by positivity)]
    exact hj
  have he : (u:ℝ) / 2^(j-i) < u :=
    div_lt_self (by positivity) (one_lt_pow₀ (by norm_num) (by omega))
  linarith [hi.2.2 _ hy (by linarith)]

private theorem width_lim (P u v : ℕ) :
    Tendsto (fun i : ℕ => ((P:ℝ) * 2^i - u) / 2^(i+v)) atTop (𝓝 ((P:ℝ) / 2^v)) := by
  have hd : Tendsto (fun i : ℕ => (u:ℝ) / 2^i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pow_top
  have ht := ((tendsto_const_nhds (x := (P:ℝ))).sub hd).div_const ((2:ℝ)^v)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  rw [pow_add]
  field_simp

private theorem width_lt (h : EndHyp H) (hu : 0 < u)
    (ha : ∃ᶠ i : ℕ in atTop, H ((P:ℝ) * 2^i - u))
    (hi : Gap H ((P:ℝ) * 2^i - u) v) :
    ((P:ℝ) * 2^i - u) / 2^v < u := by
  obtain ⟨j,hij,hj⟩ := frequently_atTop'.mp ha i
  exact (h.upper hu hij hi hj).trans_lt (sub_lt_self _ (by positivity))

-- A fixed positive suffix yields a uniform lower bound on the widths.
private theorem width_lower (h : EndHyp H) (hu : Minimal H u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ P r : ℕ, u < P →
      Gap H ((P:ℝ) * 2^i - u) r → δ ≤ ((P:ℝ) * 2^i - u) / 2^r := by
  obtain ⟨j,hj⟩ := (pow_top.eventually (eventually_gt_atTop (u:ℝ))).exists
  have hm : u < 2^j := by exact_mod_cast hj
  have hp : 0 < (2:ℝ)^j - u := by linarith
  obtain ⟨r,hr⟩ := h.jump_real hp ⟨2^j-u, by rw [Nat.cast_sub hm.le]; push_cast; rfl⟩
    (hu.2.1 _ hj)
  refine ⟨min 1 ((2^j - (u:ℝ)) / 2^r), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop j] with i hji P s hP hs
  let d := ((P:ℝ) * 2^i - u) / 2^s
  change _ ≤ d
  have hd : 0 < d := div_pos (int_word hP i).1 (by positivity)
  by_cases hd' : 1 ≤ d
  · exact (min_le_left _ _).trans hd'
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
  have hh : H (2^j - ((u:ℝ) - d)) := by
    apply h.shift (by linarith) (by linarith) hji (P := P) (by omega)
    rw [← sub_add]
    exact hs.2.1
  exact (min_le_right _ _).trans (by linarith [hr.2.2 _ hh (by linarith)])

-- Pick a subfamily with a fixed exponent offset r-i; only finitely many are possible.
private theorem pick (h : EndHyp H) (hu : Minimal H u) (hp : u < P)
    {A : ℕ → Prop} (ha : ∃ᶠ i in atTop, A i)
    (hh : ∀ i, A i → H ((P:ℝ) * 2^i - u)) :
    ∃ v : ℕ, (∃ᶠ i in atTop, A i ∧ Gap H ((P:ℝ) * 2^i - u) (i+v)) ∧
      (P:ℝ) / 2^v ≤ u := by
  obtain ⟨δ,hd,hl⟩ := h.width_lower hu
  obtain ⟨M,hM⟩ := (pow_top.eventually (eventually_gt_atTop ((P:ℝ)/δ))).exists
  have hM' : (P:ℝ) < 2^M * δ := (div_lt_iff₀ hd).mp hM
  have hm : ∃ᶠ i : ℕ in atTop, ∃ v ∈ Finset.range (M+1),
      A i ∧ Gap H ((P:ℝ) * 2^i - u) (i+v) := by
    refine (ha.and_eventually (hl.and
      (pow_top.eventually (eventually_gt_atTop (u:ℝ))))).mono ?_
    rintro i ⟨hi,hlo,hpow⟩
    obtain ⟨r,hr⟩ := h.jump_real (int_word hp i).1 (int_word hp i).2 (hh i hi)
    have hu0 : 0 < (u:ℝ) := by exact_mod_cast hu.1
    have hi' : i ≤ r := by
      have hb := (div_lt_iff₀ (by positivity : (0:ℝ)<2^r)).mp
        (h.width_lt hu.1 (ha.mono hh) hr)
      have h1 : (u:ℝ) + 1 ≤ P := by exact_mod_cast hp
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      apply le_of_mul_le_mul_left _ hu0
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 2^i)]
    have hr' : r ≤ i+M := by
      have hd' := (le_div_iff₀ (by positivity : (0:ℝ)<2^r)).mp (hlo _ _ hp hr)
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      apply le_of_mul_le_mul_left _ hd
      rw [pow_add]
      linarith [mul_lt_mul_of_pos_right hM' (by positivity : (0:ℝ) < 2^i)]
    exact ⟨r-i, Finset.mem_range.mpr (by omega), hi, by rwa [Nat.add_sub_of_le hi']⟩
  obtain ⟨v,_,hv⟩ := (frequently_exists_finset _).mp hm
  refine ⟨v,hv,?_⟩
  obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp hv
  exact le_of_tendsto ((width_lim P u v).comp hf) (Eventually.of_forall fun n =>
    (h.width_lt hu.1 (ha.mono hh) (hg n).2).le)

-- The limiting width is visible as a displacement in the left zoom.
private theorem k_width (h : EndHyp H) (hu : 0 < u) (hp : u < P)
    (ha : ∃ᶠ i : ℕ in atTop, Gap H ((P:ℝ) * 2^i - u) (i+v)) :
    K H (u - (P:ℝ) / 2^v) := by
  obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp ha
  intro j hj
  have ht := (width_lim P u v).comp hf
  have hd := (tendsto_const_nhds (x := (u:ℝ))).sub ht
  refine h.closed_pos _ _ (by linarith) (tendsto_const_nhds.sub hd) ?_
  filter_upwards [hf.eventually (eventually_ge_atTop j),
    hd.eventually (gt_mem_nhds hj)] with n hn he
  apply h.shift (sub_pos.mpr (h.width_lt hu (ha.mono fun _ h => h.1) (hg n)))
    he hn (P:=P) (by omega)
  rw [← sub_add]
  exact (hg n).2.1

-- A family is indexed by an unbounded set of lengths. No density assumption.
private def Viable (H : ℝ → Prop) (u : ℕ) (W : ℝ) : Prop :=
  0 < W ∧ W < 1 ∧ ∃ P v : ℕ, u < P ∧ W = (P:ℝ) / 2^v ∧
    ∃ᶠ i : ℕ in atTop, Gap H ((P:ℝ) * 2^i - u) (i+v)

private theorem viable_k (h : EndHyp H) (hu : 0 < u) (hw : Viable H u W) :
    K H (u - W) := by
  obtain ⟨_,_,P,v,hp,rfl,ha⟩ := hw
  exact h.k_width hu hp ha

private theorem minimal_sub (hu : Minimal H u) {a : ℕ} (ha : 0 < a) (hal : a < u)
    (hk : K H ((u:ℝ)-a)) : False := by
  have he : K H (u-a : ℕ) := by rwa [Nat.cast_sub hal.le]
  have := hu.2.2 (u-a) (by omega) he
  omega

private theorem initial (h : EndHyp H) (hu : Minimal H u) :
    ∃ W, Viable H u W := by
  obtain ⟨q,hq⟩ := (pow_top.eventually (eventually_gt_atTop (u:ℝ))).exists
  have hp : u < 2^q := by exact_mod_cast hq
  have hh : ∀ i : ℕ, H (((2^q:ℕ):ℝ) * 2^i - u) := by
    intro i
    push_cast
    rw [← pow_add]
    exact hu.2.1 _ (hq.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨v,hv,_⟩ := h.pick hu hp (A := fun _ => True)
    (Eventually.of_forall fun _ => trivial).frequently (fun i _ => hh i)
  have ha := hv.mono fun _ hi => hi.2
  let w := ((2^q:ℕ):ℝ) / 2^v
  have hb : w ≤ (u:ℝ) / 2 := by
    obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp ha
    apply le_of_tendsto ((width_lim (2^q) u v).comp hf)
    refine Eventually.of_forall fun n => ?_
    have hi := h.upper hu.1 (Nat.lt_succ_self _) (hg n) (hh (f n + 1))
    rw [show (f n).succ - f n = 1 by omega, pow_one] at hi
    dsimp [Function.comp_def]
    linarith
  refine ⟨w, by dsimp [w]; positivity, ?_, 2^q,v,hp,rfl,ha⟩
  by_contra! hw
  have hvq : v ≤ q := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    unfold w at hw
    push_cast at hw
    exact (one_le_div (by positivity : (0:ℝ)<2^v)).mp hw
  have he : w = ((2^(q-v):ℕ):ℝ) := by
    unfold w
    push_cast
    rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hvq]
  have hk : K H ((u:ℝ)-w) := h.k_width hu.1 hp ha
  rw [he] at hk hb hw
  apply minimal_sub hu (a := 2^(q-v)) (by positivity) _ hk
  exact_mod_cast (show ((2^(q-v):ℕ):ℝ) < u by linarith)

/-- A common block length: if the new limiting width has the form
    (2^k − u + W)/2^r it cannot have r < k. Otherwise a sequence of
    widths converges to a positive integral power, contradicting minimality. -/
private theorem safe_block (h : EndHyp H) (hu : Minimal H u) :
    ∃ k : ℕ, 2*u < 2^k ∧
      ∀ (r : ℕ) (W D : ℝ), 0 < W → W < 1 → D ≤ u → K H (u-D) →
        D * 2^r = 2^k - (u:ℝ) + W → k ≤ r := by
  obtain ⟨M,hM⟩ := (pow_top.eventually (eventually_gt_atTop (2*(u:ℝ)))).exists
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
  by_contra! he
  have hi : ∃ᶠ k : ℕ in atTop, ∃ a ∈ Finset.range M, 0 < a ∧
      ∃ D : ℝ, D ≤ u ∧ K H (u-D) ∧ D ≤ 2^a ∧ 2^a - (2^a * (u:ℝ))/2^k ≤ D := by
    apply Eventually.frequently
    filter_upwards [pow_top.eventually (eventually_gt_atTop (2*(u:ℝ)))] with k hk
    obtain ⟨r,W,D,hW,hW1,hd,hkD,heD,hr⟩ := he k (by exact_mod_cast hk)
    have hx : (2:ℝ)^(k-r) * 2^r = 2^k := by rw [← pow_add, Nat.sub_add_cancel hr.le]
    have hh : (2:ℝ)^(k-r) < 2*u := by
      apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^r)
      linarith [mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 2^r)]
    refine ⟨k-r, Finset.mem_range.mpr
      ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hh.trans hM)), by omega,
      D,hd,hkD,?_,?_⟩
    · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^r)
      linarith
    · rw [← hx, mul_div_mul_left _ _ (by positivity : (2:ℝ)^(k-r) ≠ 0)]
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^r)
      rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
  obtain ⟨a,_,ha⟩ := (frequently_exists_finset _).mp hi
  obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp ha
  choose D hD hK hub hlo using fun n => (hg n).2
  have hlim : Tendsto D atTop (𝓝 ((2:ℝ)^a)) := by
    have ht := (tendsto_const_nhds (x := (2:ℝ)^a)).sub
      ((tendsto_const_nhds (x := (2:ℝ)^a * (u:ℝ))).div_atTop (pow_top.comp hf))
    rw [sub_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hlo hub
  have hk := h.k_closed ((tendsto_const_nhds (x := (u:ℝ))).sub hlim) hK
  have ha0 := (hg 0).1
  have hle : 2^a ≤ u := by exact_mod_cast le_of_tendsto hlim (Eventually.of_forall hD)
  have hu' : 1 < u := lt_of_lt_of_le (one_lt_pow₀ (by decide) ha0.ne') hle
  have hlt : 2^a < u := lt_of_le_of_ne hle (h.no_power hu hu' a).symm
  exact minimal_sub hu (a := 2^a) (by positivity) hlt (by simpa using hk)

variable {B : ℕ}

private theorem word_add (P B i v u : ℕ) :
    ((P + B * 2^v : ℕ):ℝ) * 2^i - u =
      (B:ℝ) * 2^(i+v) + ((P:ℝ) * 2^i - u) := by
  push_cast
  rw [pow_add]
  ring

private theorem word_small (hw : (P:ℝ) / 2^v < 1) (i : ℕ) :
    (P:ℝ) * 2^i < 2^(i+v) := by
  rw [pow_add, mul_comm (P:ℝ)]
  exact mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mp hw) (by positivity)

-- Append the block by scaling the right endpoint and taking a suffix.
private theorem append_word (h : EndHyp H) (hu : 0 < u) (hp : u < P)
    (hb : B + u = 2^k) (hw : (P:ℝ) / 2^v < 1) (hki : k ≤ i)
    (hi : Gap H ((P:ℝ) * 2^i - u) (i+v)) :
    H (((P + B * 2^v : ℕ):ℝ) * 2^i - u) := by
  rw [word_add]
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu)
  have hb' : (B:ℝ) + u = 2^k := by exact_mod_cast hb
  have hp' : 0 < P := by omega
  have hc : 1 ≤ P * 2^(i-k) := Nat.mul_pos hp' (by positivity)
  have hx := (int_word hp i).1
  apply h.suffix _ ((i+v)+k) (P * 2^(i-k)-1) (by positivity)
  · rw [pow_add _ (i+v) k, ← hb']
    have hh := word_small hw i
    linarith [mul_le_mul_of_nonneg_right hu' (by positivity : (0:ℝ) ≤ 2^(i+v))]
  · have he := (h.scale _ (i+v)).mp hi.2.1
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at he
    rw [Nat.cast_sub hc]
    push_cast
    rw [pow_add]
    have hpow : (2:ℝ)^(i-k) * 2^k = 2^i := by rw [← pow_add, Nat.sub_add_cancel hki]
    convert he using 1
    linear_combination (P:ℝ) * 2^(i+v) * hpow + 2^(i+v) * hb'

-- The new gap cannot be shorter: otherwise its right endpoint has a suffix
-- strictly inside the old gap.
private theorem inherit_width (h : EndHyp H) (hp : u < P)
    (hw : (P:ℝ) / 2^v < 1)
    (hi : Gap H ((P:ℝ) * 2^i - u) (i+v))
    (hd : 0 < d) (hdu : d < u)
    (hy : H (((P + B * 2^v : ℕ):ℝ) * 2^i - u + d)) :
    ((P:ℝ) * 2^i - u) / 2^(i+v) ≤ d := by
  have hy' : H ((P:ℝ) * 2^i - u + d) := by
    have hx := (int_word hp i).1
    apply h.suffix _ (i+v) B (by positivity) (by linarith [word_small hw i])
    rwa [word_add, add_assoc] at hy
  exact le_of_add_le_add_left (hi.2.2 _ hy' (by linarith))

private theorem grow (h : EndHyp H) (hu : Minimal H u)
    (hk : 2*u < 2^k)
    (hs : ∀ (r : ℕ) (W D : ℝ), 0 < W → W < 1 → D ≤ u → K H (u-D) →
        D * 2^r = 2^k - (u:ℝ) + W → k ≤ r)
    (hw : Viable H u W) :
    ∃ (D : ℝ) (r : ℕ), Viable H u D ∧ W ≤ D ∧ k ≤ r ∧
      D * 2^r = 2^k - (u:ℝ) + W := by
  obtain ⟨hw0,hw1,P,v,hp,rfl,ha⟩ := hw
  let B := 2^k - u
  let Q := P + B * 2^v
  have hb : B + u = 2^k := by unfold B; omega
  have hb' : (B:ℝ) + u = 2^k := by exact_mod_cast hb
  have hb0 : u < B := by unfold B; omega
  have hq : u < Q := by unfold Q; omega
  have hi := ha.and_eventually (eventually_ge_atTop k)
  have hh : ∀ i : ℕ, (Gap H ((P:ℝ) * 2^i - u) (i+v) ∧ k ≤ i) →
      H ((Q:ℝ) * 2^i - u) :=
    fun _ hf => h.append_word hu.1 hp hb hw1 hf.2 hf.1
  obtain ⟨w,hw,hle⟩ := h.pick hu hq hi hh
  have hg := hw.mono fun _ ht => ht.2
  let D := (Q:ℝ) / 2^w
  have hD : 0 < D := by
    dsimp [D]
    exact div_pos (by exact_mod_cast (hu.1.trans hq)) (by positivity)
  have he : D * 2^w = (B:ℝ) * 2^v + P := by
    rw [show D = (Q:ℝ) / 2^w from rfl, div_mul_cancel₀ _ (by positivity)]
    unfold Q
    push_cast
    ring
  have hvw : v ≤ w := by
    by_contra! hn
    have ht := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hn
    have hbu : (u:ℝ) < B := by exact_mod_cast hb0
    have := mul_lt_mul_of_pos_left ht hD
    have hdb : D < B := hle.trans_lt hbu
    linarith [mul_lt_mul_of_pos_right hdb (by positivity : (0:ℝ) < 2^v),
      (by positivity : (0:ℝ) ≤ P)]
  have hrel : D * 2^(w-v) = 2^k - (u:ℝ) + (P:ℝ) / 2^v := by
    apply mul_right_cancel₀ (by positivity : (2:ℝ)^v ≠ 0)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hvw, he, add_mul, div_mul_cancel₀ _ (by positivity),
      ← hb', add_sub_cancel_right]
  have hr := hs _ _ D hw0 hw1 hle (h.k_width hu.1 hq hg) hrel
  have hd : D < 1 := by
    have h1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^(w-v))
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr]
  refine ⟨D,w-v,⟨hD,hd,Q,w,hq,rfl,hg⟩,?_,hr,hrel⟩
  obtain ⟨f,hf,hf'⟩ := frequently_iff_seq_forall.mp hw
  apply le_of_tendsto_of_tendsto ((width_lim P u v).comp hf) ((width_lim Q u w).comp hf)
  refine Eventually.of_forall fun n => ?_
  have hd' := h.width_lt hu.1 (hi.mono hh) (hf' n).2
  exact h.inherit_width (B:=B) hp hw1 (hf' n).1.1
    (div_pos (int_word hq (f n)).1 (by positivity)) hd' (hf' n).2.2.1

-- At the supremum of the limiting widths the block transition has a fixed
-- point: extract a constant exponent along a subsequence approaching the supremum.
private theorem extremal (h : EndHyp H) (hu : Minimal H u) :
    ∃ (a : ℝ) (k r : ℕ), 0 < a ∧ a ≤ 1 ∧ 0 < k ∧ k ≤ r ∧ u < 2^k ∧
      a * 2^r = 2^k - (u:ℝ) + a ∧ K H (u-a) ∧
      ∀ b : ℝ, b < a → ∃ W : ℝ, Viable H u W ∧ b < W := by
  obtain ⟨k,hk,hs⟩ := h.safe_block hu
  have hu0 := hu.1
  let T := {W : ℝ | Viable H u W}
  have hn : T.Nonempty := h.initial hu
  have ht : ∀ y ∈ T, y ≤ (1:ℝ) := fun _ hy => hy.2.1.le
  have hb : BddAbove T := ⟨1,ht⟩
  let a := sSup T
  have hmax : ∀ y ∈ T, y ≤ a := fun _ hy => le_csSup hb hy
  obtain ⟨f,hmo,hf,hfa⟩ := exists_seq_tendsto_sSup hn hb
  have hf0 : 0 < f 0 := (hfa 0).1
  have ha : 0 < a := hf0.trans_le (hmax _ (hfa 0))
  have h1 : a ≤ 1 := csSup_le hn ht
  have hK := h.k_closed ((tendsto_const_nhds (x := (u:ℝ))).sub hf)
    (fun i => h.viable_k hu.1 (hfa i))
  choose g r hg hfg hr he using fun i => h.grow hu hk hs (hfa i)
  have hgl : Tendsto g atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hf tendsto_const_nhds
      hfg (fun i => hmax _ (hg i))
  obtain ⟨M,hM⟩ := (pow_top.eventually (eventually_gt_atTop
    (((2:ℝ)^k + 1)/f 0))).exists
  have hM' : (2:ℝ)^k + 1 < 2^M * f 0 := (div_lt_iff₀ hf0).mp hM
  have hfin : ∃ᶠ i in atTop, ∃ d ∈ Finset.range M, r i = d := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro i
    refine ⟨r i, Finset.mem_range.mpr ?_, rfl⟩
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    apply lt_of_mul_lt_mul_right _ hf0.le
    have hfi := (hmo (Nat.zero_le i)).trans (hfg i)
    linarith [mul_le_mul_of_nonneg_right hfi (by positivity : (0:ℝ) ≤ 2^(r i)),
      ht _ (hfa i), (by positivity : (0:ℝ) ≤ u), he i]
  obtain ⟨d,_,hd⟩ := (frequently_exists_finset _).mp hfin
  obtain ⟨j,hj,hjd⟩ := frequently_iff_seq_forall.mp hd
  have hkd : k ≤ d := (hr (j 0)).trans_eq (hjd 0)
  have hk0 : 0 < k := by
    by_contra! h0
    have : k = 0 := by omega
    rw [this,pow_zero] at hk
    omega
  refine ⟨a,k,d,ha,h1,hk0,hkd,by omega,?_,hK,?_⟩
  · apply tendsto_nhds_unique ((hgl.comp hj).mul_const ((2:ℝ)^d))
    refine ((tendsto_const_nhds (x := (2:ℝ)^k - u)).add (hf.comp hj)).congr'
      (Eventually.of_forall fun n => ?_)
    change (2:ℝ)^k - u + f (j n) = g (j n) * 2^d
    rw [← hjd n, he]
  · intro b hb'
    obtain ⟨i,hi⟩ := (hf.eventually (lt_mem_nhds hb')).exists
    exact ⟨f i,hfa i,hi⟩

-- The fixed-point denominator is odd, while the rational left displacement
-- is dyadic. Thus the only possible positive extremal width ≤ 1 is 1.
private theorem whole (h : EndHyp H) (hu : Minimal H u) {a : ℝ} {r : ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hk : 0 < k) (hkr : k ≤ r) (huk : u < 2^k)
    (he : a * 2^r = 2^k - (u:ℝ) + a) (hK : K H (u-a)) :
    a = 1 ∧ u = 1 := by
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
  have hrr : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) (hk.trans_le hkr).ne'
  suffices ha' : a = 1 by
    rw [ha'] at he
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkr
    exact ⟨ha',by exact_mod_cast (show (u:ℝ) = 1 by linarith)⟩
  by_contra! hne
  have halt := lt_of_le_of_ne ha1 hne
  have hq : ∃ q : ℚ, (u:ℝ)-a = q := by
    refine ⟨(u:ℚ) - (2^k - (u:ℚ))/(2^r-1), ?_⟩
    push_cast
    congr 1
    have hr : (1:ℝ) < 2^r := by exact_mod_cast hrr
    rw [eq_div_iff (by linarith : (2:ℝ)^r - 1 ≠ 0)]
    linarith
  obtain ⟨b,m,hm⟩ := h.rat _ (by linarith : 0 < (u:ℝ)-a) hq (k_ev hK)
  let n := u * 2^b - m
  have hb : 0 < (2:ℝ)^b := by positivity
  have hn : a * 2^b = (n:ℝ) := by
    have hle : m ≤ u * 2^b := by
      exact_mod_cast (show (m:ℝ) ≤ (u:ℝ) * 2^b by linarith [mul_pos ha hb])
    unfold n
    rw [Nat.cast_sub hle]
    push_cast
    linarith
  have hn0 : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by rw [← hn]; positivity)
  have hnb : n < 2^b := by
    exact_mod_cast (show (n:ℝ) < 2^b by rw [← hn]; exact mul_lt_of_lt_one_left hb halt)
  have hm' : n * (2^r - 1) = (2^k - u) * 2^b := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrr.le, Nat.cast_sub huk.le]
    push_cast
    rw [← hn]
    linear_combination (2:ℝ)^b * he
  have hc : Nat.Coprime (2^b) (2^r - 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk.trans_le hkr).ne'
    rw [pow_succ]
    have hs : 0 < (2:ℕ)^s := by positivity
    exact ⟨2^s-1, by omega⟩
  have hd : 2^b ∣ n := hc.dvd_of_dvd_mul_right
    (by rw [hm']; exact dvd_mul_left _ _)
  exact (not_le.mpr hnb) (Nat.le_of_dvd hn0 hd)

-- In the exceptional case u = 1, a width above one half determines
-- the next exponent pointwise, without needing to pass to any subfamily.
private theorem next_ratio {r s : ℕ} (hx : 0 < x) (hx' : x < 2^r)
    (hd : 1 / 2 < d) (hd' : d < 1) (he : d * 2^s = 2^r + x) :
    s = r+1 ∧ d = (1 + x / 2^r) / 2 := by
  have h1 : r < s := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    linarith [mul_lt_of_lt_one_left (by positivity : (0:ℝ) < 2^s) hd']
  have h2 : s < r+2 := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add]
    linarith [mul_lt_mul_of_pos_right hd (by positivity : (0:ℝ) < 2^s)]
  have hs : s = r+1 := by omega
  refine ⟨hs, ?_⟩
  rw [hs, pow_succ] at he
  field_simp
  linarith

private def Big (H : ℝ → Prop) (A : ℕ → Prop) (m P v : ℕ) : Prop :=
  1 < P ∧ (P:ℝ) / 2^v < 1 ∧ ∀ i, A i →
    Gap H ((P:ℝ) * 2^i - (1:ℕ)) (i+v) ∧
    1/2 < ((P:ℝ) * 2^i - (1:ℕ)) / 2^(i+v) ∧
    1 - 1/2^m < ((P:ℝ) * 2^i - (1:ℕ)) / 2^(i+v)

private theorem big_next (h : EndHyp H) {A : ℕ → Prop} {m : ℕ}
    (ha : ∃ᶠ i in atTop, A i) (ha1 : ∀ i, A i → 1 ≤ i) (hbig : Big H A m P v) :
    Big H A (m+1) (P + 1 * 2^v) (v+1) := by
  obtain ⟨hp,hv,hb⟩ := hbig
  let Q := P + 1 * 2^v
  have hq : 1 < Q := by dsimp [Q]; omega
  have hh : ∀ i, A i → H ((Q:ℝ) * 2^i - (1:ℕ)) :=
    fun i hi => h.append_word (by decide) hp (k:=1) (B:=1) (by decide)
      hv (ha1 i hi) (hb i hi).1
  refine ⟨hq, ?_, ?_⟩
  · have := (div_lt_one (by positivity : (0:ℝ)<2^v)).mp hv
    push_cast
    apply (div_lt_one (by positivity)).mpr
    rw [pow_succ]
    linarith
  intro i hi
  obtain ⟨hg,hhalf,hwidth⟩ := hb i hi
  obtain ⟨s,hs⟩ := h.jump_real (int_word hq i).1 (int_word hq i).2 (hh i hi)
  let d := ((Q:ℝ) * 2^i - (1:ℕ)) / 2^s
  have hd : d < (1:ℕ) := h.width_lt (by decide) (ha.mono hh) hs
  have hhalf' : (1:ℝ)/2 < d := hhalf.trans_le (h.inherit_width (B:=1) hp hv hg
    (div_pos (int_word hq i).1 (by positivity)) hd hs.2.1)
  have he : d * 2^s = 2^(i+v) + ((P:ℝ) * 2^i - (1:ℕ)) := by
    unfold d Q
    rw [div_mul_cancel₀ _ (by positivity), word_add, Nat.cast_one, one_mul]
  obtain ⟨hr,hd'⟩ := next_ratio (int_word hp i).1
    ((sub_lt_self _ (by norm_num : (0:ℝ)<(1:ℕ))).trans (word_small hv i))
      hhalf' (by simpa using hd) he
  rw [← Nat.add_assoc, ← hr]
  refine ⟨hs, hhalf', ?_⟩
  change 1 - (1:ℝ)/2^(m+1) < d
  rw [pow_succ, ← div_div]
  linarith

private theorem no_big (h : EndHyp H) (hw : Viable H 1 W) (hh : 1/2 < W) : False := by
  obtain ⟨_,hv,P,v,hp,rfl,hg⟩ := hw
  let A (i : ℕ) := 1 ≤ i ∧ Gap H ((P:ℝ) * 2^i - (1:ℕ)) (i+v) ∧
    (1:ℝ)/2 < ((P:ℝ) * 2^i - (1:ℕ)) / 2^(i+v)
  have ha : ∃ᶠ i in atTop, A i := by
    refine ((hg.and_eventually (eventually_ge_atTop 1)).and_eventually
      ((width_lim P 1 v).eventually (lt_mem_nhds hh))).mono ?_
    exact fun _ hi => ⟨hi.1.2, hi.1.1, hi.2⟩
  have he : ∀ m : ℕ, ∃ Q w, Big H A m Q w := by
    intro m
    induction m with
    | zero =>
      refine ⟨P,v,hp,hv,?_⟩
      intro i hi
      refine ⟨hi.2.1, hi.2.2, ?_⟩
      rw [pow_zero,div_one,sub_self]
      exact div_pos (int_word hp i).1 (by positivity)
    | succ m ih =>
      obtain ⟨Q,w,hw⟩ := ih
      exact ⟨_,_,h.big_next ha (fun _ hi => hi.1) hw⟩
  obtain ⟨i,hi⟩ := ha.exists
  obtain ⟨j,hij,hj⟩ := frequently_atTop'.mp ha i
  obtain ⟨Q,w,_,_,ht⟩ := he (j-i)
  have hx := h.upper (by decide : 0 < 1) hij (ht i hi).1 (ht j hj).1.1
  rw [Nat.cast_one] at hx
  exact (not_lt.mpr hx) (by simpa using (ht i hi).2.2)

end EndHyp

open EndHyp in
theorem end_false {H : ℝ → Prop} (h : EndHyp H) : False := by
  obtain ⟨u,hu⟩ := h.minimal
  obtain ⟨a,k,r,ha,ha1,hk,hkr,huk,he,hK,hnear⟩ := h.extremal hu
  obtain ⟨rfl,rfl⟩ := h.whole hu ha ha1 hk hkr huk he hK
  obtain ⟨W,hW,hh⟩ := hnear (1/2) (by norm_num)
  exact h.no_big hW hh

end AQ

/-!
## Choosing scales with left accumulation and finishing the proof
-/

open Filter Topology

namespace AQ
namespace World

open OMA.S_oeis_a370046 (bin)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma no_dy_end (g : Gap w.H x d) (he : x+d = 1) : ¬ Dy x := by
  intro hx
  obtain ⟨r,hr⟩ := w.geo.highDigits g hx
  obtain ⟨k,c,hc⟩ := hx
  have hr' : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at hr
    linarith [w.geo.bound g,g.wid]
  have hi : ((2:ℝ)^r + 1) * x = 2^r := by
    have ht : (x+d)*2^r = (2:ℝ)^r := by rw [he,one_mul]
    linarith
  have hi' : ((2:ℝ)^r + 1) * c = 2^(r+k) := by rw [←hc,←mul_assoc,hi,pow_add]
  have hi'' : (2^r + 1 : ℕ) ∣ 2^(r+k) := ⟨c, by exact_mod_cast hi'.symm⟩
  have ho : Odd (2^r + 1 : ℕ) := by
    refine ⟨2^(r-1),?_⟩
    rw [←pow_succ',Nat.sub_add_cancel hr']
  have := ((Nat.coprime_two_right.mpr ho).pow_right (r+k)).eq_one_of_dvd hi''
  have : 0 < (2:ℕ)^r := by positivity
  omega

lemma mer_end (g : Gap w.H x d) (he : x+d = 1) : ∀ᶠ n in w.F, MS n := by
  have hn := no_dy_end g he
  obtain ⟨i,h⟩ := witness g
  filter_upwards [h.exact_sum hn,h.exact_step hn,h.headroom hn] with n hs ha ht
  have hl : (S (i n+1) : ℝ) < 2^n := by
    rw [s_succ,Nat.cast_add]
    have he' := congrArg (fun t : ℝ => t * 2^n) he
    linarith
  rw [he,one_mul] at ht
  have hu : S (i n+1) < 2^n := by exact_mod_cast hl
  have hv : 2^n ≤ S (i n+1)+1 := by exact_mod_cast ht
  exact ⟨i n+1,by omega⟩

lemma left (w : World) (hmiss : ∀ᶠ n in w.F, ¬ MS n) :
    ∀ ε : ℝ, 0 < ε → ∃ x, w.H x ∧ x < 1 ∧ 1 - ε < x := by
  intro ε hε
  obtain ⟨t,ht,ht',hn⟩ := w.thin (max (1-ε) (1/2)) 1
    ((by norm_num : (0:ℝ)<1/2).trans_le (le_max_right _ _))
    (max_lt (by linarith) (by norm_num))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  obtain ⟨x,d,g,hx,hd⟩ := w.cover t (by linarith) hn
  have ha := g.jump 1 (w.geo.one w.carry) (hx.trans ht')
  have he : x+d ≠ 1 := by
    intro he
    obtain ⟨_,h,h'⟩ := (hmiss.and (mer_end g he)).exists
    exact h h'
  exact ⟨_,g.finish,ha.lt_of_ne he,h₁.trans hd⟩

lemma endgame (w : World) (hmiss : ∀ᶠ n in w.F, ¬ MS n) : False := by
  obtain ⟨u,hu,hr,hg⟩ := w.geo.left_hit (w.geo.one w.carry) (w.left hmiss)
    (fun h => w.geo.rational h)
  have hh : ∀ᶠ i : ℕ in atTop, w.H (2^i - u) :=
    hg.mono fun _ h => h.choose_spec.start
  obtain ⟨r,c,hc⟩ := w.geo.k_rat w.carry u hu hr hh
  have hc0 : 0 < c := by exact_mod_cast (show 0 < (c:ℝ) by rw [←hc]; positivity)
  have h1 : ∃ d, Gap w.H 1 d := by
    obtain ⟨n,d,g⟩ := hg.exists
    have hpos := g.start.1
    have hle : c ≤ 2^(n+r) := by
      exact_mod_cast (show (c:ℝ) ≤ 2^(n+r) by
        rw [←hc,pow_add]
        exact mul_le_mul_of_nonneg_right (sub_pos.mp hpos).le (by positivity))
    exact one_from_dy g ⟨r,2^(n+r)-c,by
      rw [Nat.cast_sub hle]
      push_cast
      rw [←hc,sub_mul,pow_add]⟩
  obtain ⟨d,g⟩ := h1
  refine end_false (H := w.H)
    ⟨w.closed_pos,w.scale,w.suffix,?_,⟨c,hc0,?_⟩,fun t => w.geo.k_rat w.carry t⟩
  · intro n _ hn
    have hdy : Dy n := ⟨0,n,by simp⟩
    obtain ⟨v,hv⟩ := dy_from_one g hn hdy
    obtain ⟨a,ha⟩ := w.geo.highDigits hv hdy
    have he : (n:ℝ) / 2^a = v := (div_eq_iff (by positivity)).mpr ha.symm
    refine ⟨a,?_⟩
    rw [he]
    exact ⟨hv.finish,hv.jump⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    filter_upwards [eventually_ge_atTop (N+r)] with i hi
    have h := (w.scale _ r).mp (hN (i-r) (by omega))
    rwa [sub_mul,←pow_add,Nat.sub_add_cancel (by omega : r ≤ i),hc] at h

theorem done (h : ¬ Set.BijOn OMA.S_oeis_a370046.a {n | 1 ≤ n} {m | 1 ≤ m}) : False := by
  have hm := miss h
  let v : World := ⟨Ultrafilter.of atTop,Ultrafilter.of_le _,hm⟩
  have hf : ∃ᶠ n in atTop, ¬ MS n := by
    intro he
    exact v.not_all (he.mono fun _ => not_not.mp)
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {n : ℕ | ¬ MS n}
  have : l.NeBot := frequently_iff_neBot.mp hf
  let w : World := ⟨Ultrafilter.of l,(Ultrafilter.of_le l).trans inf_le_left,hm⟩
  exact w.endgame (le_principal_iff.mp ((Ultrafilter.of_le l).trans inf_le_right))

end World
end AQ


theorem OMA.solution : OMA.R_oeis_a370046_R1.H2 := by
  unfold OMA.R_oeis_a370046_R1.H2
  have hbij : Set.BijOn OMA.S_oeis_a370046.a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
    by_contra h
    exact AQ.World.done h
  intro m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨n, _, hn⟩ := hbij.2.2 (show m ∈ {m : ℕ | 1 ≤ m} from hm1)
  exact ⟨n, hn⟩
