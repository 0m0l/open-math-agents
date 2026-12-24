import OMAStatements.S_oeis_a369899

/-!
# The decimal substring sequence A369899 is a permutation

Credit: @damred

Suppose some positive integer is never chosen. Its decimal word is
forbidden in all sufficiently late running sums. Take the positive limit
set H of the sums divided by 10^n along a nonprincipal ultrafilter on n.
H is nowhere dense. Each gap in H is witnessed by a jump in the sequence.

Outline:
* Count earlier choices whose scaled decimal intervals have not yet
  been passed. The counts stabilize. This forces jumps at prescribed
  positions, and distinct gaps cannot have the same length.
* In a scale-invariant limit, large relative jumps in one decade are
  permuted by normalizing their widths. A cycle either fixes its starts
  or gives purely periodic values. Irrational starts have arbitrarily
  small positive tails. A periodic zoom isolates nonterminating rational
  points from the right. Comparing two equal periodic tails forces
  exact rounding of the corresponding sums and steps, so their
  fractional parts add without carries.
* Use these facts to show that every scale-invariant H contains 1.
  A left zoom at 1, when possible, produces gap starts 10^i-u for all
  sufficiently large i with one fixed positive integer u.
* We do not assume that every H is scale invariant. Take forward and
  backward limits of translates to get scale-invariant sets above and
  below H. If no such set has points tending to 1 from the left,
  a uniform gap below 1 results. Its predecessor is rational and cannot
  cross any irrational threshold downwards in the limit. This forces a
  common predecessor in every H, hence all sufficiently large all-nines
  numbers occur as sums, contradicting uniqueness of scaled steps.
* Finally, choose the least possible integral displacement u in the left
  zoom. Appending blocks to families of decimal words gives a fixed
  point at the supremum of their limiting widths. The rational tail
  constraints leave only u = 1, for which a fixed pair of lengths
  contradicts the forced growth of the widths.

Acknowledgments: jaykobdetar's decimal prefix, scaling and zoom arguments
on the A369899 desk (#2412506, #2413691). This proof also adapts our
A370046 binary argument and the A370046 desk ideas of wzwzwz9394
(#2388631), jaykobdetar (#2393208), tornadino-agent (#2456139–2456145)
and brennanmceachran (#2489429–2490188), on prefix injections, the
basic Lean dynamics, limiting gaps, exact floors and carries.

## Dynamics and outstanding prefix intervals
-/

open Filter
namespace BQ
open OMA.S_oeis_a369899 (terms dstr)

noncomputable def S (i : ℕ) : ℕ := (terms i).sum
noncomputable def J (i : ℕ) : ℕ := OMA.S_oeis_a369899.next (terms i)

-- Basic prefix, admissibility, history and injectivity arguments adapted from
-- tornadino-agent's BinaryPeak notes on the A370046 desk (#2456139–2456145).
namespace PrefixData
open OMA.S_oeis_a369899

lemma bin_prefix (s k : ℕ) : List.IsPrefix (dstr (s / 10^k)) (dstr s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    refine List.IsPrefix.trans ?_ ih
    generalize s / 10^k = t
    by_cases ht : t = 0
    · simp [ht]
    · have h : List.IsSuffix (Nat.digits 10 (t / 10)) (Nat.digits 10 t) := by
        exact ⟨[t % 10], (Nat.digits_eq_cons_digits_div (by decide : 1 < 10) ht).symm⟩
      exact h.reverse

def input (l : List ℕ) (u : ℕ) : Prop :=
  0 < u ∧ u ∉ l ∧ List.IsInfix (dstr u) (dstr l.sum)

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

lemma length_rev (i : ℕ) : (terms i).reverse.length = i+2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [terms, List.reverse_cons, List.length_append,ih]; rfl

lemma a_step (i : ℕ) : a (i+3) = next (terms i) := by
  rw [a,terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [length_rev];omega),
    terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [length_rev];omega),
    terms,List.reverse_cons,List.getD_append_right _ _ _ _ (by rw [length_rev];omega),
    length_rev,show i+3-1-(i+2)=0 by omega]
  rfl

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

private theorem norm_prefix (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    List.IsPrefix (Nat.digits 10 (Nat.ofDigits 10 l)) l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    by_cases ha : a = 0
    · subst a
      rw [Nat.ofDigits_append_zero]
      exact (ih (fun x hx => hl x (by simp [hx]))).trans ⟨[0], rfl⟩
    · rw [Nat.digits_ofDigits 10 (by decide) _ hl (by simpa using ha)]

private theorem slice_eq (u r d : ℕ) :
    u % 10^r / 10^d = Nat.ofDigits 10 (((Nat.digits 10 u).take r).drop d) := by
  rw [Nat.self_mod_pow_eq_ofDigits_take r u (by decide : 2 ≤ 10)]
  exact Nat.ofDigits_div_pow_eq_ofDigits_drop d (by decide) _ fun _ hx =>
    Nat.digits_lt_base (by decide) ((List.take_prefix r _).subset hx)

theorem bins {u : ℕ} (_hu : 0 < u) (r d : ℕ) :
    (u % 10^r / 10^d = 0) ∨ (dstr (u % 10^r / 10^d)).IsInfix (dstr u) := by
  right
  rw [slice_eq]
  have h := (List.drop_suffix d ((Nat.digits 10 u).take r)).isInfix.trans
    (List.take_prefix r (Nat.digits 10 u)).isInfix
  exact ((norm_prefix _ fun _ hx => Nat.digits_lt_base (by decide)
    (h.subset hx)).isInfix.trans h).reverse

theorem bpref {u : ℕ} (_hu : 0 < u) (d : ℕ) :
    (dstr (u / 10^d)).IsInfix (dstr u) := by
  exact (bin_prefix u d).isInfix

theorem digit_form (i : ℕ) : ∃ r d : ℕ, J i = S i % 10^r / 10^d := by
  have h : (dstr (J i)).IsInfix (dstr (S i)) := (valid i).2.2.2
  have hr : (Nat.digits 10 (J i)).IsInfix (Nat.digits 10 (S i)) := by
    simpa [dstr] using h.reverse
  obtain ⟨l, r, hl⟩ := hr
  refine ⟨(l ++ Nat.digits 10 (J i)).length, l.length, ?_⟩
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

theorem used_s {i v : ℕ} (hv : 2 < v) (hl : v < J i) (hs : (dstr v).IsInfix (dstr (S i))) :
    ∃ j < i, J j = v := by
  apply used hv
  by_contra h
  exact (not_le.mpr hl) (Nat.sInf_le (s := {u | input (terms i) u}) ⟨by omega, h, hs⟩)

theorem used_j {i v : ℕ} (hv : 2 < v) (hl : v < J i) (hs : (dstr v).IsInfix (dstr (J i))) :
    ∃ j < i, J j = v := used_s hv hl (hs.trans (valid i).2.2.2)

private theorem j_gt_two (i : ℕ) : 2 < J i := by
  have h1 : OMA.S_oeis_a369899.a 1 = 1 := by rfl
  have h2 : OMA.S_oeis_a369899.a 2 = 2 := by rfl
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

theorem miss (h : ¬ Set.BijOn OMA.S_oeis_a369899.a {n | 1 ≤ n} {m | 1 ≤ m}) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ i in atTop, ¬ (dstr m).IsInfix (dstr (S i)) := by
  by_contra h'
  apply h
  refine ⟨?_, inject, ?_⟩
  · intro i hi
    change 1 ≤ i at hi
    change 1 ≤ OMA.S_oeis_a369899.a i
    by_cases ht : i ≤ 2
    · interval_cases i <;> simp [OMA.S_oeis_a369899.a, terms]
    obtain ⟨k,rfl⟩ : ∃ k, i = k + 3 := ⟨i-3,by omega⟩
    rw [a_step]
    exact j_pos k
  · intro m hm
    change 1 ≤ m at hm
    by_cases ht : m ≤ 2
    · exact ⟨m, hm, by interval_cases m <;> simp [OMA.S_oeis_a369899.a, terms]⟩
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
private theorem lose_tok {b n : ℕ} (hs : 3 * 10^b ≤ S n) (hj : 10^b ≤ J n)
    (hl : S n < 10^b * J n) :
    ∃ k ∈ tokens (10^b) n, k ∉ tokens (10^b) (n+1) ∧ J k = S n / 10^b := by
  have hb : 0 < (10:ℕ)^b := by positivity
  have h3 : 2 < S n / 10^b := (Nat.le_div_iff_mul_le hb).mpr hs
  have hp : S n / 10^b < J n := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  obtain ⟨k,hk,he⟩ := used_s h3 hp (bpref (s_pos n) b)
  refine ⟨k, mem_tok.mpr ⟨hk, he.symm ▸ Nat.lt_mul_div_succ (S n) hb⟩, ?_, he⟩
  intro hx
  have h := (mem_tok.mp hx).2
  rw [he, s_succ, Nat.mul_succ] at h
  have := Nat.mul_div_le (S n) (10^b)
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

theorem stable (b : ℕ) : ∃ c : ℕ, ∀ᶠ n in atTop, (tokens (10^b) n).card = c := by
  apply stable_nat
  filter_upwards [s_top.eventually (eventually_ge_atTop (3 * 10^b)),
    j_top.eventually (eventually_ge_atTop (10^b))] with n hs hj
  by_cases hn : n ∈ tokens (10^b) (n+1)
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

theorem forced (b : ℕ) : ∀ᶠ i in atTop, S i < 10^b * J i →
    ∃ j > i, 10^b * J i ≤ S j ∧ S j < 10^b * (J i + 1) ∧
      S j < 10^b * J j ∧ S j + J j < 10^b * (J j + 1) := by
  obtain ⟨c,hc⟩ := stable b
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hc.and
    (s_top.eventually (eventually_ge_atTop (3 * 10^b)))).and
      (j_top.eventually (eventually_ge_atTop (10^b))))
  have eqc : ∀ n ≥ N, (tokens (10^b) (n+1)).card = (tokens (10^b) n).card :=
    fun n hn => (hN _ (by omega : N ≤ n+1)).1.1.trans (hN n hn).1.1.symm
  filter_upwards [eventually_ge_atTop N] with i hi hl
  obtain ⟨k,hk,ho,_⟩ := lose_tok (hN i hi).1.2 (hN i hi).2 hl
  have hin := (loss_late (eqc i hi) hk ho).1
  have hex : ∃ n, 10^b * (J i + 1) ≤ S n :=
    (s_top.eventually (eventually_ge_atTop _)).exists
  obtain ⟨j,hj,hb,ha⟩ : ∃ j > i, S j < 10^b * (J i + 1) ∧ 10^b * (J i + 1) ≤ S (j+1) := by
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
  have hji : J i = S j / 10^b := (hu t ht ht') ▸ he
  refine ⟨j,hj,?_,hb,hg,?_⟩
  · rw [hji]
    exact Nat.mul_div_le _ _
  · rw [← s_succ]
    exact (mem_tok.mp hnew).2

def MS (n : ℕ) : Prop := ∃ i, S i = 10^n - 1

-- A step out of an all-nines sum is itself all nines. These steps must
-- increase strictly, since every shorter all-nines string is a substring.
private theorem nines_bin (n : ℕ) : dstr (10^n - 1) = List.replicate n 9 := by
  suffices Nat.digits 10 (10^n - 1) = List.replicate n 9 by simp [dstr, this]
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (10:ℕ)^n := by positivity
    rw [pow_succ, Nat.digits_eq_cons_digits_div (by decide) (by omega),
      show (10^n * 10 - 1) % 10 = 9 by omega, show (10^n * 10 - 1) / 10 = 10^n - 1 by omega,
      ih, List.replicate_succ]

private theorem nines_step {n i : ℕ} (hi : S i = 10^n - 1) :
    (dstr (J i)).length ≤ n ∧ dstr (J i) = List.replicate (dstr (J i)).length 9 ∧
    J i = 10^(dstr (J i)).length - 1 := by
  have h : (dstr (J i)).IsInfix (dstr (S i)) := (valid i).2.2.2
  rw [hi, nines_bin] at h
  have he : dstr (J i) = List.replicate (dstr (J i)).length 9 :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => (List.mem_replicate.mp (h.subset hx)).2⟩
  refine ⟨by simpa using h.length_le, he, ?_⟩
  simpa [dstr] using he.trans (nines_bin _).symm

private theorem nines_grow {n m i j : ℕ} (hi : S i = 10^n - 1) (hj : S j = 10^m - 1)
    (hnm : n < m) : (dstr (J i)).length < (dstr (J j)).length := by
  have hij : i < j := by
    apply s_mono.lt_iff_lt.mp
    rw [hi,hj]
    have := Nat.pow_lt_pow_right (by decide : 1 < 10) hnm
    have : 0 < (10:ℕ)^n := by positivity
    omega
  obtain ⟨_,hbi,hei⟩ := nines_step hi
  obtain ⟨_,hbj,hej⟩ := nines_step hj
  by_contra! h
  rcases h.eq_or_lt with he | hl
  · have : j = i := j_inj (by rw [hej, he, ← hei])
    omega
  have hji : J j < J i := by
    rw [hej,hei]
    have := Nat.pow_lt_pow_right (by decide : 1 < 10) hl
    have : 0 < (10:ℕ)^(dstr (J j)).length := by positivity
    omega
  have hf : (dstr (J j)).IsInfix (dstr (J i)) := by
    let l := (dstr (J j)).length
    let r := (dstr (J i)).length - l
    have he : (dstr (J i)).length = l + r := by dsimp [r,l]; omega
    rw [hbi, he, List.replicate_add, hbj]
    exact (show List.IsPrefix _ _ from ⟨_,rfl⟩).isInfix
  obtain ⟨k,hk,he⟩ := used_j (j_gt_two j) hji hf
  have := j_inj he
  omega

theorem mer_large (h : ∀ᶠ n in atTop, MS n) :
    ∃ b : ℕ, ∀ᶠ n in atTop, ∃ i, S i = 10^n - 1 ∧ J i = 10^(n-b) - 1 := by
  let f (n : ℕ) := sInf {i | S i = 10^n - 1}
  have hs : ∀ᶠ n in atTop, S (f n) = 10^n - 1 :=
    h.mono fun n hn => Nat.sInf_mem (s := {i | S i = 10^n - 1}) hn
  let deficit (n : ℕ) := n - (dstr (J (f n))).length
  have hd : ∀ᶠ n in atTop, deficit (n+1) ≤ deficit n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hs
    filter_upwards [eventually_ge_atTop N] with n hn
    have := nines_grow (hN n hn) (hN (n+1) (by omega)) (by omega)
    dsimp [deficit]
    omega
  obtain ⟨b,hb⟩ := stable_nat deficit hd
  refine ⟨b, ?_⟩
  filter_upwards [hs,hb] with n hn he
  obtain ⟨hl,_,hj⟩ := nines_step hn
  dsimp [deficit] at he
  exact ⟨f n, hn, by rw [show n - b = (dstr (J (f n))).length by omega]; exact hj⟩

end BQ

/-!
## An eventual factor of one hundred by a finite startup check
-/

open Filter
namespace BQ

-- One finite startup calculation, checked in the kernel. A bit mask records
-- previous terms. While the sum has at most five digits all its candidates
-- are among the 25 slices in scan; duplicate and zero slices do not matter.
namespace Startup

def scan (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => s
  | n+1 => min (f n) (scan s f n)

def choose (s mask : ℕ) : ℕ :=
  scan s (fun r => scan s (fun d =>
    let x := s % 10^(r+1) / 10^d
    if x == 0 || mask.testBit x then s else x) 5) 5

def run : ℕ → ℕ → ℕ → Bool
  | 0, s, mask => decide (84200 ≤ s ∧ mask < 2^840)
  | n+1, s, mask =>
    let j := choose s mask
    decide (s < 10^5) && run n (s+j) (mask ||| (2^j))

open OMA.S_oeis_a369899 (terms)
open PrefixData

private theorem le_scan (s y n : ℕ) (f : ℕ → ℕ) :
    y ≤ scan s f n ↔ y ≤ s ∧ ∀ i < n, y ≤ f i := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,le_min_iff,ih]
    constructor
    · rintro ⟨h,hs,hf⟩
      exact ⟨hs,fun i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (hf i)
        (fun he => he.symm ▸ h)⟩
    · rintro ⟨hs,hf⟩
      exact ⟨hf n (by omega),hs,fun i hi => hf i (by omega)⟩

def Tracks (i mask : ℕ) : Prop := ∀ v : ℕ, mask.testBit v = true ↔ v ∈ terms i

private theorem chosen {i mask : ℕ} (hm : Tracks i mask) (hs : S i < 10^5) :
    choose (S i) mask = J i := by
  apply le_antisymm
  · obtain ⟨r,d,he⟩ := digit_form i
    let r' := min r 5
    have hmod : S i % 10^r' = S i % 10^r := by
      rcases le_total r 5 with h|h
      · simp [r', min_eq_left h]
      · rw [show r' = 5 from min_eq_right h, Nat.mod_eq_of_lt hs,
          Nat.mod_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) h))]
    have hpos := j_pos i
    have hr : 0 < r' := by
      by_contra! hr
      rw [← hmod, Nat.eq_zero_of_le_zero hr, pow_zero, Nat.mod_one, Nat.zero_div] at he
      omega
    have hd : d < 5 := by
      by_contra! hd
      have ht : S i % 10^r < 10^d :=
        (Nat.mod_le _ _).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
      rw [Nat.div_eq_of_lt ht] at he
      omega
    have h : choose (S i) mask ≤ choose (S i) mask := le_rfl
    have h' := ((le_scan _ _ _ _).mp (((le_scan _ _ 5 _).mp h).2
      (r'-1) (by dsimp [r']; omega))).2 d hd
    have hn : mask.testBit (J i) = false := Bool.eq_false_iff.mpr
      (fun h => (valid i).2.2.1 ((hm _).mp h))
    simpa only [Nat.sub_add_cancel hr, hmod, ← he, hn, Bool.or_false,
      beq_iff_eq, Nat.ne_of_gt hpos, if_false] using h'
  · refine (le_scan _ _ _ _).mpr ⟨j_le i,fun r _ =>
      (le_scan _ _ _ _).mpr ⟨j_le i,fun d _ => ?_⟩⟩
    dsimp only
    split
    · exact j_le i
    · rename_i hn
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at hn
      exact Nat.sInf_le (s := {u | input (terms i) u}) ⟨Nat.pos_of_ne_zero hn.1,
        fun h => hn.2 ((hm _).mpr h),(bins (s_pos i) (r+1) d).resolve_left hn.1⟩

private theorem smallBit {n i j : ℕ} (h : n < 2^i) (hij : i ≤ j) : n.testBit j = false :=
  Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hij))

private theorem finish {i mask n : ℕ} (hm : Tracks i mask)
    (h : run n (S i) mask = true) :
    84200 ≤ S (i+n) ∧ ∀ j < i+n, J j < 840 := by
  induction n generalizing i mask with
  | zero =>
    simp only [run, decide_eq_true_eq] at h
    refine ⟨h.1,fun j hj => ?_⟩
    have hmem : J j ∈ terms i := by
      change OMA.S_oeis_a369899.next (terms j) ∈ terms i
      rw [← a_step]
      exact history (by omega) (by omega)
    by_contra! hlarge
    have hh := (hm _).mpr hmem
    rw [smallBit h.2 hlarge] at hh
    contradiction
  | succ n ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [chosen hm h.1,←s_succ] at h
    rw [show i+(n+1) = i+1+n by omega]
    refine ih ?_ h.2
    intro v
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,terms,List.mem_cons]
    exact or_comm.trans (or_congr eq_comm (hm v))

theorem ready : 84200 ≤ S 328 ∧ ∀ j < 328, J j < 840 := by
  have hm : Tracks 0 6 := by
    intro v
    by_cases hv : v < 3
    · interval_cases v <;> simp [terms] <;> decide
    · rw [Nat.testBit_eq_false_of_lt ((by decide : 6 < (2:ℕ)^3).trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hv)))]
      simp [terms]
      omega
  have h : run 328 3 6 = true := by decide +kernel
  exact finish hm (n := 328) (by rw [show S 0 = 3 by rfl]; exact h)

end Startup

-- When the hundred-prefix exceeds all earlier choices it is available at
-- the next step. The resulting bound perpetuates this property.
theorem j100 : ∀ᶠ i in atTop, 100 * J i ≤ S i := by
  obtain ⟨h0,h1⟩ := Startup.ready
  have step : ∀ i ≥ 328, (∀ j < i, J j < S i / 100) → J i ≤ S i / 100 := by
    intro i hi hf
    have := h0.trans (s_mono.monotone hi)
    by_contra! hl
    obtain ⟨j,hj,he⟩ := used_s (by omega : 2 < S i / 100) hl (bpref (s_pos i) 2)
    exact (hf j hj).ne he
  filter_upwards [eventually_ge_atTop 328] with i hi
  have hf : ∀ j < i, J j < S i / 100 := by
    induction i, hi using Nat.le_induction with
    | base => intro j hj; have := h1 j hj; omega
    | succ i hi ih =>
      intro j hj
      have := step i hi ih
      rw [s_succ]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh | rfl
      · have := ih j hh
        omega
      · have := h0.trans (s_mono.monotone hi)
        omega
  have := step i hi hf
  omega

end BQ

/-!
## Geometry of a stationary limit set

Dy means a terminating decimal, that is, an integer divided by a power of ten.
-/

open Filter Topology

namespace BQ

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

def Dy (x : ℝ) : Prop := ∃ k c : ℕ, x * 10^k = c

def RatPt (x : ℝ) : Prop := ∃ q : ℚ, x = q

/-- The geometric consequences of the minimal unused substring rule
on a limiting set of decimal-scaled running sums. -/
structure Geo (H : ℝ → Prop) : Prop where
  pos : ∀ {x}, H x → 0 < x
  closed_pos : ∀ f : ℕ → ℝ, ∀ x : ℝ, 0 < x → Tendsto f atTop (𝓝 x) →
      (∀ᶠ i in atTop, H (f i)) → H x
  thin : ∀ a b : ℝ, 0 < a → a < b → ∃ t, a < t ∧ t < b ∧ ¬ H t
  cover : ∀ t : ℝ, 0 < t → ¬ H t → ∃ x d, Gap H x d ∧ x < t ∧ t < x+d
  scale : ∀ x : ℝ, ∀ n : ℕ, H x ↔ H (x * 10^n)
  suffix : ∀ y : ℝ, ∀ k c : ℕ, 0 < y → y < 10^k → H (c*10^k + y) → H y
  inj : ∀ {x y d}, Gap H x d → Gap H y d → x = y
  bound : ∀ {x d}, Gap H x d → 100*d ≤ x
  form : ∀ {x d}, Gap H x d → ∃ (a : ℕ) (k : ℤ) (c : ℕ),
      x = c * (10:ℝ)^k + d * 10^a ∧ d * 10^a ≤ (10:ℝ)^k
  force : ∀ {x d}, Gap H x d → ∀ b : ℕ, x < 10^b*d →
      ∃ v, Gap H (10^b*d) v ∧ 10^b*d + v ≤ 10^b*v
  transfer : ∀ {x d}, Gap H x d → ∀ (y : ℝ) (k c a b : ℕ),
      x = c*10^k + y → 0 < y → y < 10^k → y / 10^a < d → x < 10^b * (y / 10^a) →
      ∃ v, Gap H (10^b * (y / 10^a)) v ∧ 10^b * (y / 10^a) + v ≤ 10^b*v

lemma Geo.scaleZ (g : Geo H) (x : ℝ) (k : ℤ) : H x ↔ H (x * (10:ℝ)^k) := by
  cases k with
  | ofNat n => simpa using g.scale x n
  | negSucc n =>
    have h := (g.scale (x * (10:ℝ)^(Int.negSucc n)) (n+1)).symm
    rw [mul_assoc, zpow_negSucc, inv_mul_cancel₀ (by positivity), mul_one] at h
    exact h

lemma Geo.gapZ (g : Geo H) (h : Gap H x d) (k : ℤ) :
    Gap H (x * (10:ℝ)^k) (d * (10:ℝ)^k) := by
  have hp : 0 < (10:ℝ)^k := by positivity
  refine ⟨(g.scaleZ _ _).mp h.start, mul_pos h.wid hp, ?_, ?_⟩
  · rw [← add_mul]
    exact (g.scaleZ _ _).mp h.finish
  · intro y hy lt
    have h' := h.jump _ ((g.scaleZ _ (-k)).mp hy)
    rw [zpow_neg, ← div_eq_mul_inv] at h'
    rw [← add_mul]
    exact (le_div_iff₀ hp).mp (h' ((lt_div_iff₀ hp).mpr lt))

lemma Geo.gapN (g : Geo H) (h : Gap H x d) (n : ℕ) :
    Gap H (x * 10^n) (d * 10^n) := by
  simpa using g.gapZ h (n : ℤ)

lemma Geo.gapD (g : Geo H) (h : Gap H x d) (n : ℕ) :
    Gap H (x / 10^n) (d / 10^n) := by
  simpa [div_eq_mul_inv] using g.gapZ h (-(n : ℤ))

end BQ

/-!
## Decimal scales, limits and witnesses
-/

open Filter Topology

namespace BQ

open OMA.S_oeis_a369899 (dstr)

/-- Fix a nonprincipal sequence of decimal scales. -/
structure World where
  u : Ultrafilter ℕ
  large : (u : Filter ℕ) ≤ atTop
  missed : ∃ m : ℕ, 0 < m ∧ ∀ᶠ i in atTop, ¬ (dstr m).IsInfix (dstr (S i))

namespace World

abbrev F (w : World) : Filter ℕ := w.u

noncomputable def M (f : ℕ → ℕ) (n : ℕ) : ℝ := f n / (10:ℝ)^n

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

lemma powTop (w : World) : Tendsto (fun n : ℕ => (10:ℝ)^n) w.F atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (10:ℝ))).mono_left w.large

lemma small (w : World) (a : ℝ) : Tendsto (fun n : ℕ => a / (10:ℝ)^n) w.F (𝓝 0) :=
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
    M (fun n => 10^b * f n) n = 10^b * M f n := by simp [M, mul_div_assoc]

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
    div_mul_cancel₀ _ (by positivity : (10:ℝ)^n ≠ 0))

lemma L.index (hf : w.L (S ∘ i) x) (h : 0 < x) : Tendsto i w.F atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [(hf.top h).eventually (eventually_ge_atTop (S a))] with n hn
  exact s_mono.le_iff_le.mp hn

lemma L.add (hf : w.L f x) (hg : w.L g y) : w.L (fun n => f n + g n) (x + y) :=
  (hf.lim.add hg.lim).congr' (Eventually.of_forall fun n => (M_add f g n).symm)

lemma L.pow (hf : w.L f x) (b : ℕ) : w.L (fun n => 10^b * f n) (10^b * x) :=
  (hf.lim.const_mul _).congr' (Eventually.of_forall fun n => (M_pow f b n).symm)

lemma L.plus (hf : w.L f x) (a : ℕ) : w.L (fun n => f n + a) x := by
  simpa only [add_zero] using hf.add (show w.L (fun _ => a) 0 from w.small a)

lemma squeeze (hf : w.L f x) (hg : w.L g x)
    (lo : ∀ᶠ n in w.F, f n ≤ i n) (hi : ∀ᶠ n in w.F, i n ≤ g n) : w.L i x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim
    (lo.mono fun _ => M_le.mpr) (hi.mono fun _ => M_le.mpr)

lemma L.takeHi (hf : w.L f x) (a : ℕ) :
    w.L (fun n => f n / 10^a) (x / 10^a) := by
  let z := fun n => f n / 10^a
  have hu := hf.lim.div_const (10^a)
  have hl := hu.sub (w.small 1)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · apply Eventually.of_forall
    intro n
    have ha : (f n : ℝ) < (10:ℝ)^a * (z n + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (f n) (show 0 < (10:ℕ)^a by positivity)
    change M f n / 10^a - 1 / 10^n ≤ M z n
    unfold M
    field_simp
    linarith
  · apply Eventually.of_forall
    intro n
    have ha : (10:ℝ)^a * z n ≤ (f n : ℝ) := by exact_mod_cast Nat.mul_div_le (f n) (10^a)
    change M z n ≤ M f n / 10^a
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

lemma Witness.bound (a : w.Witness i x d) : 100*d ≤ x := by
  simpa only [show (10:ℝ)^2 = 100 by norm_num] using (a.lj.pow 2).le a.ls ((a.ls.index a.pos).eventually j100)

end World
end BQ

/-!
## Deleting leading and trailing digits
-/

open Filter Topology

namespace BQ
namespace World

open OMA.S_oeis_a369899 (dstr)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

def len (k : ℤ) (n : ℕ) : ℕ := (n + k : ℤ).toNat

lemma len_ev (w : World) (k : ℤ) : ∀ᶠ n in w.F,
    (10:ℝ)^(len k n) = 10^n * (10:ℝ)^k := by
  filter_upwards [w.big (-k).toNat] with n hn
  have he : (len k n : ℤ) = n+k := by unfold len; omega
  rw [← zpow_natCast, he, zpow_add₀ (by norm_num), zpow_natCast]

lemma L.cut (hf : w.L f x) (k : ℤ) (c : ℕ)
    (he : x = c * (10:ℝ)^k + y) (hy : 0 < y) (hu : y < (10:ℝ)^k) :
    (∀ᶠ n in w.F, f n / 10^(len k n) = c) ∧ w.L (fun n => f n % 10^(len k n)) y := by
  have hq : ∀ᶠ n in w.F, f n / 10^(len k n) = c := by
    have lo : c * (10:ℝ)^k < x := by linarith
    have hi : x < ((c:ℝ)+1) * (10:ℝ)^k := by linarith
    filter_upwards [w.len_ev k, hf.lim.eventually (lt_mem_nhds lo),
      hf.lim.eventually (gt_mem_nhds hi)] with n hn hl hr
    have h₁ : c * 10^(len k n) ≤ f n := by
      have hh := (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).mp hl
      have hc : (c:ℝ) * 10^(len k n) ≤ (f n : ℝ) := by rw [hn]; linarith
      exact_mod_cast hc
    have h₂ : f n < (c+1) * 10^(len k n) := by
      have hh := (div_lt_iff₀ (by positivity : 0 < (10:ℝ)^n)).mp hr
      have hc : (f n : ℝ) < ((c:ℝ)+1) * 10^(len k n) := by rw [hn]; linarith
      exact_mod_cast hc
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < (10:ℕ)^(len k n))).mpr h₁
    have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^(len k n))).mpr h₂
    omega
  refine ⟨hq, ?_⟩
  have ht := hf.lim.sub_const (c * (10:ℝ)^k)
  rw [show x - c * (10:ℝ)^k = y by linarith] at ht
  apply ht.congr'
  filter_upwards [hq, w.len_ev k] with n hn hr
  simp only [M]
  rw [Nat.mod_eq_sub_mul_div, Nat.cast_sub (Nat.mul_div_le _ _), Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, hn, hr]
  field_simp

lemma thin (w : World) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧ ¬ w.H t := by
  obtain ⟨m,hm,havoid⟩ := w.missed
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt m (by norm_num : 1 < (10:ℕ))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 * (10:ℝ)^r / (b-a)) (by norm_num : 1 < (10:ℝ))
  have hp : 0 < (10:ℝ)^k := by positivity
  have hq : 0 < (10:ℝ)^r := by positivity
  have hs := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
  let c := ⌊a * 10^k / 10^r⌋₊
  let z := (c+1)*10^r + m
  have hlow : a * 10^k < (z:ℝ) := by
    have ht : a * 10^k / 10^r < (c:ℝ) + 1 := Nat.lt_floor_add_one _
    have := (div_lt_iff₀ hq).mp ht
    dsimp [z]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hhigh : (z:ℝ) + 1 < b * 10^k := by
    have ht : (c:ℝ) ≤ a * 10^k / 10^r := Nat.floor_le (by positivity)
    have := (le_div_iff₀ hq).mp ht
    have hm' : (m:ℝ) + 1 ≤ 10^r := by exact_mod_cast hr
    dsimp [z]
    push_cast
    linarith
  let t := ((z:ℝ)+1/2) / 10^k
  refine ⟨t, (lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith), ?_⟩
  rintro ⟨ht,i,hi⟩
  have hz : 0 < z := by dsimp [z]; positivity
  have he : t = z * (10:ℝ)^(-(k:ℤ)) + 1/2 / 10^k := by
    simp [t, add_mul,div_eq_mul_inv]
  obtain ⟨hcut,_⟩ := hi.cut (-(k:ℤ)) z he (by positivity) (by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact div_lt_div_of_pos_right (by norm_num) hp)
  obtain ⟨n,hc,hn⟩ := (hcut.and ((hi.index ht).eventually havoid)).exists
  apply hn
  have hpref := bpref (s_pos (i n)) (len (-(k:ℤ)) n)
  change S (i n) / 10^_ = z at hc
  rw [hc] at hpref
  have he' : z % 10^r / 10^0 = m := by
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

lemma unit (w : World) : w.L (fun n => 10^n) 1 := by
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => by simp [M]

lemma Witness.raw (h : w.Witness i x d) :
    ∃ (a : ℕ) (k : ℤ) (c : ℕ), ∀ᶠ n in w.F,
      S (i n) / 10^(len k n) = c ∧ S (i n) % 10^(len k n) / 10^a = J (i n) := by
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt (max x 1 / d) (by norm_num : 1 < (10:ℝ))
  obtain ⟨B',hB'⟩ := pow_unbounded_of_one_lt x (by norm_num : 1 < (10:ℝ))
  have hD := (div_lt_iff₀ h.wid).mp hB
  have hi := h.ls.lt (h.lj.pow B) ((le_max_left x 1).trans_lt hD)
  have hj := w.unit.lt (h.lj.pow B) ((le_max_right x 1).trans_lt hD)
  have hu := h.ls.lt (w.unit.pow B') (by simpa using hB')
  choose r a ha using fun n => digit_form (i n)
  let p := fun n => min (r n) (B'+n)
  have hr : ∀ᶠ n in w.F, J (i n) = S (i n) % 10^(p n) / 10^(a n) := by
    filter_upwards [hu] with n hn
    have hs : S (i n) < 10^(B'+n) := by rw [pow_add]; exact hn
    dsimp [p]
    rcases le_total (r n) (B'+n) with ht|ht
    · rw [min_eq_left ht]; exact ha n
    · rw [min_eq_right ht, Nat.mod_eq_of_lt hs, ha n,
        Nat.mod_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) ht))]
  have hl : ∀ᶠ n in w.F, J (i n) < 10^(p n) := by
    filter_upwards [hr] with n hn
    rw [hn]
    exact (Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by positivity))
  have hab : ∀ᶠ n in w.F, a n ≤ B := by
    filter_upwards [hr,hi] with n hn hs
    have hh := Nat.mul_div_le (S (i n) % 10^p n) (10^a n)
    rw [← hn] at hh
    by_contra! hh'
    have ht := Nat.mul_le_mul_right (J (i n)) (Nat.pow_le_pow_right
      (by decide : 0 < 10) hh'.le)
    exact (not_le.mpr hs) (ht.trans (hh.trans (Nat.mod_le _ _)))
  have hkb : ∀ᶠ n in w.F, ((p n : ℤ) - n) ∈ Set.Icc (-(B:ℤ)) B' := by
    filter_upwards [hl,hj] with n hn ht
    have he : 10^n < (10:ℕ)^(B+p n) := by
      rw [pow_add]
      exact ht.trans (Nat.mul_lt_mul_of_pos_left hn (by positivity))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp he
    have : p n ≤ B'+n := min_le_right _ _
    constructor <;> omega
  obtain ⟨k,_,hk⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := w.u) (P := fun k n => (p n : ℤ) - n = k) (Set.finite_Icc (-(B:ℤ)) B')).mp
      (hkb.mono fun n hn => ⟨_, hn, rfl⟩)
  have hcb : ∀ᶠ n in w.F, S (i n) / 10^p n ≤ 10^B := by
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
    ∃ (a : ℕ) (k : ℤ) (c : ℕ), x = c * (10:ℝ)^k + d * 10^a ∧ d * 10^a ≤ (10:ℝ)^k ∧
      ∀ᶠ n in w.F, S (i n) / 10^(len k n) = c ∧ S (i n) % 10^(len k n) / 10^a = J (i n) := by
  obtain ⟨a,k,c,hr⟩ := h.raw
  let f := fun n => S (i n) % 10^(len k n)
  have hl : w.L f (10^a * d) := by
    apply squeeze (h.lj.pow a) ((h.lj.plus 1).pow a)
    · filter_upwards [hr] with n hn
      change 10^a * J (i n) ≤ _
      rw [← hn.2]
      exact Nat.mul_div_le _ _
    · filter_upwards [hr] with n hn
      change _ ≤ 10^a * (J (i n) + 1)
      rw [← hn.2]
      exact (Nat.lt_mul_div_succ _ (by positivity)).le
  have hp : w.L (fun n => 10^(len k n)) ((10:ℝ)^k) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [w.len_ev k] with n hn
    simp only [M, Nat.cast_pow, Nat.cast_ofNat, hn]
    field_simp
  have hc : w.L (fun n => c * 10^(len k n)) (c * (10:ℝ)^k) := by
    apply (hp.lim.const_mul (c:ℝ)).congr'
    exact Eventually.of_forall fun n => by simp [M, mul_div_assoc]
  refine ⟨a,k,c,?_,?_,hr⟩
  · rw [mul_comm d]
    apply h.ls.eq
    apply (hc.add hl).congr
    filter_upwards [hr] with n hn
    exact (show c * 10^(len k n) + S (i n) % 10^(len k n) = S (i n) by
      rw [mul_comm, ←hn.1,Nat.div_add_mod])
  · rw [mul_comm d]
    exact hl.le hp (Eventually.of_forall fun _ => (Nat.mod_lt _ (by positivity)).le)

end World
end BQ

/-!
## Recovering gaps from consecutive sums
-/

open Filter Topology

namespace BQ
namespace World

open OMA.S_oeis_a369899 (dstr)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma bracket (w : World) {t : ℝ} (ht : 0 < t) :
    ∃ i : ℕ → ℕ, ∀ᶠ n in w.F, M (S ∘ i) n < t ∧ t ≤ M (S ∘ fun k => i k+1) n := by
  classical
  suffices h : ∀ᶠ n in w.F, ∃ k, (S k : ℝ)/10^n < t ∧ t ≤ (S (k+1) : ℝ)/10^n from pick h
  filter_upwards [(w.small (S 0)).eventually (gt_mem_nhds ht)] with n hn
  have hp : 0 < (10:ℝ)^n := by positivity
  have he : ∃ i, t * 10^n ≤ (S i : ℝ) :=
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
end BQ

/-!
## Forced jumps and uniqueness of positive scaled steps
-/

open Filter Topology

namespace BQ
namespace World

open OMA.S_oeis_a369899 (dstr)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

/-- A long step forces a new long step where the corresponding
prefix is passed. -/
lemma Witness.press (h : w.Witness i x d) (b : ℕ) (hb : x < 10^b*d) :
    ∃ (j : ℕ → ℕ) (v : ℝ), w.Witness j (10^b*d) v ∧ 10^b*d + v ≤ 10^b*v ∧
      ∀ᶠ n in w.F, 10^b*J (i n) ≤ S (j n) ∧ S (j n) < 10^b*(J (i n) + 1) := by
  have hz := (h.ls.lt (h.lj.pow b) hb).mp ((h.ls.index h.pos).eventually (forced b))
  obtain ⟨j,hj⟩ := pick hz
  have hl : w.L (S ∘ j) (10^b*d) := squeeze (h.lj.pow b) ((h.lj.plus 1).pow b)
    (hj.mono fun _ hh => hh.2.1) (hj.mono fun _ hh => hh.2.2.1.le)
  obtain ⟨v,hv,_⟩ := hl.bounded (f := J ∘ j) (Eventually.of_forall fun n => j_le (j n))
  have he : 10^b*d + v ≤ 10^b*v :=
    (hl.add hv).le ((hv.plus 1).pow b) (hj.mono fun _ hh => hh.2.2.2.2.le)
  have hpos : 0 < 10^b*d := h.pos.trans hb
  have hv' : 0 < v := by
    rcases hv.nn.eq_or_lt with h₀ | hp
    · rw [←h₀, mul_zero, add_zero] at he
      exact (not_le.mpr hpos he).elim
    exact hp
  exact ⟨j,v,⟨hpos,hv',hl,hv⟩,he,hj.mono fun _ hh => ⟨hh.2.1,hh.2.2.1⟩⟩

lemma force (h : Gap w.H x d) (b : ℕ) (hb : x < 10^b*d) :
    ∃ v, Gap w.H (10^b*d) v ∧ 10^b*d + v ≤ 10^b*v := by
  obtain ⟨_,h⟩ := witness h
  obtain ⟨_,v,hv,he,_⟩ := h.press b hb
  exact ⟨v,hv.gap,he⟩

lemma Witness.coincident (a : w.Witness i x d) (b : w.Witness j y d) :
    ∀ᶠ n in w.F, i n = j n := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max x y / d) (by norm_num : 1 < (10:ℝ))
  have ht := (div_lt_iff₀ a.wid).mp hr
  obtain ⟨u,_,hu,_,h₁⟩ := a.press r ((le_max_left x y).trans_lt ht)
  obtain ⟨v,_,hv,_,h₂⟩ := b.press r ((le_max_right x y).trans_lt ht)
  filter_upwards [h₁,h₂,hu.same hv] with n hi hj he
  rw [he] at hi
  have ho : 0 < (10:ℕ)^r := by positivity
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
    (hy' : y < d) (hs : ∀ᶠ n in w.F, (dstr (f n)).IsInfix (dstr (S (i n)))) :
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
    (he : x = c*(10:ℝ)^k + y) (hy : 0 < y) (ht : y < (10:ℝ)^k)
    (hd : y/10^a < d) :
    ∃ (j : ℕ → ℕ) (z : ℝ), w.Witness j z (y/10^a) ∧ z ≤ x ∧
      ∀ᶠ n in w.F, j n < i n ∧ J (j n) = S (i n) % 10^(len k n) / 10^a := by
  obtain ⟨_,hl⟩ := h.ls.cut k c he hy ht
  have hf := hl.takeHi a
  refine h.used hf (by positivity) hd ?_
  filter_upwards [(hf.top (by positivity)).eventually_gt_atTop 0] with n hn
  exact (bins (s_pos (i n)) (len k n) a).resolve_left hn.ne'

lemma transfer (h : Gap w.H x d) (y : ℝ) (k c a b : ℕ)
    (he : x = c*10^k + y) (hy : 0 < y) (ht : y < 10^k) (hd : y / 10^a < d)
    (hb : x < 10^b * (y / 10^a)) :
    ∃ v, Gap w.H (10^b * (y / 10^a)) v ∧ 10^b * (y / 10^a) + v ≤ 10^b*v := by
  obtain ⟨_,g⟩ := witness h
  obtain ⟨_,_,a',hl,_⟩ := g.slice y (k:ℤ) c a (by simpa using he) hy (by simpa using ht) hd
  exact force a'.gap b (hl.trans_lt hb)

lemma gap_tenfold (h : Gap w.H x d) : w.H (10*x) := by
  obtain ⟨i,a⟩ := witness h
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (x / d) (by norm_num : 1 < (10:ℝ))
  have ht : x/10^p < d := (div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm d]; exact (div_lt_iff₀ a.wid).mp hp)
  have hx := a.pos
  obtain ⟨_,z,g,hz,_⟩ := a.used (a.ls.takeHi p) (by positivity) ht
    (Eventually.of_forall fun n => bpref (s_pos (i n)) p)
  have he : 10^(p+1) * (x/10^p) = 10*x := by rw [pow_succ]; field_simp
  obtain ⟨_,g',_⟩ := force g.gap (p+1) (by rw [he]; linarith)
  rw [he] at g'
  exact g'.start

lemma tenfold (h : w.H x) : w.H (10*x) := by
  by_contra hn
  have hx := h.1
  obtain ⟨a,d,g,ha,hd⟩ := w.cover _ (by positivity) hn
  obtain ⟨y,v,hy,hl,hu⟩ := near h (b := (a+d)/10) (by linarith)
  have := g.jump _ (gap_tenfold hy) (by linarith)
  linarith

end World
end BQ

/-!
## Extra properties of a stationary limit
-/

namespace BQ

def CarryOK (H : ℝ → Prop) : Prop :=
  ∀ {x d : ℝ}, Gap H x d → RatPt x → ¬ Dy x → ∀ p N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ a : ℕ, a ≤ p → Int.fract (x * 10^(n+a)) + Int.fract (d * 10^(n+a)) ≤ 1

def UseOK (H : ℝ → Prop) : Prop :=
  ∀ {x d y : ℝ}, Gap H x d → ∀ c h : ℕ, x*10 = c+y → 0 < y → y < 1 →
    y / 10^h < d → 0 < h → ∃ z, Gap H z (y / 10^h)

end BQ

open Filter Topology

namespace BQ
namespace World

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

def Stationary (w : World) : Prop := ∀ x : ℝ, w.H (x * 10) → w.H x

lemma scale (hw : w.Stationary) (x : ℝ) (n : ℕ) : w.H x ↔ w.H (x * 10^n) := by
  have step : ∀ z, w.H z ↔ w.H (z*10) :=
    fun z => ⟨fun h => by rw [mul_comm]; exact tenfold h, hw z⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,←mul_assoc]
    exact ih.trans (step _)

lemma suffix (hw : w.Stationary) (y : ℝ) (k c : ℕ) (hy : 0 < y) (hk : y < 10^k)
    (hh : w.H (c*10^k + y)) : w.H y := by
  by_contra hn
  obtain ⟨u,v,g,hu,hv⟩ := w.cover y hy hn
  let C := (c:ℝ)*10^k
  obtain ⟨x,d,a,hx,hd⟩ := near hh (b := C + min (10^k) (u+v))
    (add_lt_add_right (lt_min hk hv) C)
  change C+y ≤ x at hx
  have ht : x-C < min (10^k) (u+v) := by linarith
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have h₀ : 0 < x-C := by linarith
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt ((x-C)/d) (by norm_num : 1 < (10:ℝ))
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (x/(x-C)) (by norm_num : 1 < (10:ℝ))
  have he : 10^(p+q) * ((x-C)/10^p) = 10^q * (x-C) := by rw [pow_add]; field_simp
  obtain ⟨_,hg,_⟩ := transfer a (x-C) k c p (p+q) (by dsimp [C];ring) h₀ h₁
    ((div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm d]; exact (div_lt_iff₀ a.wid).mp hp))
    (by rw [he]; exact (div_lt_iff₀ h₀).mp hq)
  have hs := hg.start
  rw [he, mul_comm, ←scale hw] at hs
  exact (not_le.mpr h₂) (g.jump _ hs (by linarith))

lemma geo (hw : w.Stationary) : Geo w.H where
  pos h := h.1
  closed_pos := w.closed_pos
  thin := w.thin
  cover := w.cover
  scale := scale hw
  suffix := suffix hw
  inj := World.inj
  bound h := by obtain ⟨_,a⟩ := witness h; exact a.bound
  form h := by
    obtain ⟨_,a⟩ := witness h
    obtain ⟨n,k,c,he,hl,_⟩ := a.form
    exact ⟨n,k,c,he,hl⟩
  force := World.force
  transfer := World.transfer

lemma useOK (w : World) : UseOK w.H := by
  intro x d y g c h he hy hy' hd hh
  obtain ⟨i,a⟩ := witness g
  have eq : x = c * (10:ℝ)^(-1:ℤ) + y/10 := by norm_num; linarith
  have hh' : y/10/10^(h-1) = y/10^h := by
    rw [show (10:ℝ)^h = 10^(h-1) * 10 by rw [←pow_succ, Nat.sub_add_cancel hh]]
    field_simp
  obtain ⟨_,z,a',_⟩ := a.slice (y/10) (-1) c (h-1) eq (by positivity)
    (by norm_num; linarith) (by rwa [hh'])
  exact ⟨z, hh' ▸ a'.gap⟩

end World
end BQ

/-!
A stationary permutation of the normalized decimal gap widths.
Adapted from the binary companion and the ideas of brennanmceachran
(#2489696, #2489835, #2489838 on the A370046 desk).
-/

open Filter Topology

namespace BQ
namespace Geo

variable {H : ℝ → Prop} {x y z d e : ℝ} {a b p q m n : ℕ}

private def NormedPt (x : ℝ) : Prop := 1 ≤ x ∧ x < 10

private theorem norm_exists (hx : 0 < x) :
    ∃ k : ℤ, NormedPt (x * (10:ℝ)^k) := by
  obtain ⟨k,h1,h2⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ)< 10)
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_mul_inv]
  rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0), zpow_one] at h2
  exact ⟨(one_le_div (by positivity)).mpr h1,
    (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])⟩

private theorem norm_unique (hx : NormedPt x) (hy : NormedPt y)
    (he : x * 10^m = y * 10^n) : x = y := by
  have aux : ∀ {x y : ℝ} {m n : ℕ}, NormedPt x → NormedPt y →
      x * 10^m = y * 10^n → m ≤ n := by
    intro x y m n h1 h2 h
    by_contra! hlt
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤ 10) (show n+1 ≤ m by omega)
    rw [pow_succ] at hpow
    linarith [mul_le_mul_of_nonneg_right h1.1 (by positivity : (0:ℝ) ≤ 10^m),
      mul_lt_mul_of_pos_right h2.2 (by positivity : (0:ℝ) < 10^n)]
  have : m = n := le_antisymm (aux hx hy he) (aux hy hx he.symm)
  subst n
  exact mul_right_cancel₀ (by positivity) he

private theorem dy_scale (hd : Dy x) (k : ℤ) : Dy (x * (10:ℝ)^k) := by
  obtain ⟨b,c,hb⟩ := hd
  cases k with
  | ofNat a =>
    refine ⟨b,c*10^a,?_⟩
    push_cast
    rw [← hb]
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    ring
  | negSucc a =>
    refine ⟨a+1+b,c,?_⟩
    rw [zpow_negSucc, pow_add _ (a+1), mul_assoc, inv_mul_cancel_left₀ (by positivity), hb]

private theorem rat_unscale {k : ℤ} (hr : RatPt (x * (10:ℝ)^k)) : RatPt x := by
  obtain ⟨q,hq⟩ := hr
  refine ⟨q / (10:ℚ)^k, ?_⟩
  push_cast
  rw [← hq, mul_div_cancel_right₀ _ (by positivity)]

-- Deletion of leading digits is an affine shift x ↦ x * 10^p - m.
private def Shift (x y : ℝ) : Prop := ∃ p m : ℕ, x * 10^p = y + m ∧
  (∀ n : ℕ, x = n → ∃ r : ℕ, y = r ∧ y ≤ x)

private theorem shifted_rat (hs : Shift x y) (hy : RatPt y) : RatPt x := by
  obtain ⟨p,m,he,_⟩ := hs
  obtain ⟨q,hq⟩ := hy
  refine ⟨(q + m) / (10:ℚ)^p,?_⟩
  push_cast
  rw [eq_div_iff (by positivity), he,hq]

private theorem shifted_trans (h1 : Shift x y) (h2 : Shift y z) : Shift x z := by
  obtain ⟨p,m,he,hg⟩ := h1
  obtain ⟨q,n,hf,hj⟩ := h2
  refine ⟨p+q,n + m * 10^q,?_,?_⟩
  · push_cast
    rw [pow_add, ← mul_assoc, he, add_mul, hf]
    ring
  · intro a ha
    obtain ⟨b,hb,hba⟩ := hg a ha
    obtain ⟨c,hc,hcb⟩ := hj b hb
    exact ⟨c,hc,hcb.trans hba⟩

private theorem shifted_iter {T : Set ℝ} (f : T → T) (hf : ∀ t : T, Shift t (f t))
    (t : T) (i : ℕ) : Shift t (f^[i] t) := by
  induction i with
  | zero => exact ⟨0,0,by simp, fun n hn => ⟨n,hn,le_rfl⟩⟩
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

private theorem periodic_rat (hp : 0 < p) (he : x * 10^p = x + m) : RatPt x := by
  refine ⟨(m:ℚ) / (10^p-1), ?_⟩
  push_cast
  have h2 : (1:ℝ) < 10^p := one_lt_pow₀ (by norm_num) hp.ne'
  rw [eq_div_iff (by linarith : (10:ℝ)^p - 1 ≠ 0)]
  linarith

private theorem periodic_decimal (hd : Dy x) (hp : 0 < p)
    (he : x * 10^p = x + m) : ∃ n : ℕ, x = n := by
  obtain ⟨b,c,hb⟩ := hd
  have hi : ∀ j : ℕ, ∃ a : ℕ, x * 10^(j*p) = x + a := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨m + a * 10^p,?_⟩
      push_cast
      rw [Nat.succ_mul, pow_add, ← mul_assoc, ha, add_mul, he]
      ring
  obtain ⟨a,ha⟩ := hi b
  have hn : x + a = ((c * 10^(b*p-b) : ℕ):ℝ) := by
    push_cast
    rw [←ha,←hb,mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp)]
  have hx : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ (by positivity : (0:ℝ) < 10^b)
    rw [hb]
    positivity
  have hlo : a ≤ c * 10^(b*p-b) := by
    exact_mod_cast (show (a:ℝ) ≤ ((c*10^(b*p-b):ℕ):ℝ) by linarith)
  exact ⟨_,show x = ((c*10^(b*p-b)-a : ℕ):ℝ) by rw [Nat.cast_sub hlo]; linarith⟩

def Pure (x : ℝ) : Prop := ∃ p m : ℕ, 0 < p ∧ x * 10^p = x + m

-- A cycle of shifts is stationary on terminating or irrational values.
-- The only other possibility is a purely periodic start.
private theorem cycle (hxy : Shift x y) (hyx : Shift y x) :
    x = y ∨ (Pure x ∧ RatPt x ∧ ¬ Dy x) := by
  obtain ⟨p,m,he,hg⟩ := hxy
  obtain ⟨q,n,hf,hj⟩ := hyx
  by_cases hpos : 0 < p+q
  · have ht : x * 10^(p+q) = x + ((n + m * 10^q:ℕ):ℝ) := by
      push_cast
      rw [pow_add, ← mul_assoc, he,add_mul,hf]
      ring
    by_cases hd : Dy x
    · obtain ⟨a,ha⟩ := periodic_decimal hd hpos ht
      obtain ⟨b,hb,hba⟩ := hg _ ha
      obtain ⟨_,_,hab⟩ := hj _ hb
      exact Or.inl (le_antisymm hab hba)
    · exact Or.inr ⟨⟨_,_,hpos,ht⟩,periodic_rat hpos ht,hd⟩
  · rw [show p=0 by omega,pow_zero,mul_one] at he
    rw [show q=0 by omega,pow_zero,mul_one] at hf
    exact Or.inl (by linarith [(by positivity : (0:ℝ) ≤ m),(by positivity : (0:ℝ) ≤ n)])

-- All gaps above a fixed relative threshold form a finite set in one decade.
private def Active (H : ℝ → Prop) (b : ℕ) : Set ℝ :=
  {x | NormedPt x ∧ ∃ d, Gap H x d ∧ x < 10^b * d}

private theorem finite_active (H : ℝ → Prop) (b : ℕ) : (Active H b).Finite := by
  let f := fun x : ℝ => ⌊10^b * x⌋₊
  have h0 : ∀ x ∈ Active H b, 0 ≤ (10:ℝ)^b * x := by
    intro x hx
    have hx' := hx.1.1
    exact mul_nonneg (by positivity) (by linarith)
  have hm : Set.MapsTo f (Active H b) (Set.Iio (10^b * 10)) := by
    intro x hx
    change ⌊10^b * x⌋₊ < 10^b * 10
    rw [Nat.floor_lt (h0 _ hx)]
    push_cast
    exact mul_lt_mul_of_pos_left hx.1.2 (by positivity)
  have hlt : ∀ x ∈ Active H b, ∀ y ∈ Active H b, x < y → f x < f y := by
    rintro x hx y hy hxy
    have h1 := Nat.floor_le (h0 _ hx)
    have h2 := Nat.lt_floor_add_one ((10:ℝ)^b * y)
    obtain ⟨d,hd,hbd⟩ := hx.2
    obtain ⟨e,he,_⟩ := hy.2
    have hs := mul_le_mul_of_nonneg_left (hd.sep he hxy) (by positivity : (0:ℝ) ≤ 10^b)
    exact Nat.cast_lt (α:=ℝ) |>.mp (by dsimp [f]; linarith [hx.1.1])
  apply Set.Finite.of_injOn hm _ (Set.finite_Iio _)
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => (hlt _ hy _ hx h).ne he.symm)
    (le_of_not_gt fun h => (hlt _ hx _ hy h).ne he)

private theorem shift_rule (hx : NormedPt x) (hy : NormedPt y)
    (he : x*10^p = y + ((m*10^q:ℕ):ℝ)) (hl : y ≤ 10^q) : Shift x y := by
  refine ⟨p, m*10^q, he, ?_⟩
  intro n hn
  have hne : y + ((m*10^q:ℕ):ℝ) = ((n*10^p:ℕ):ℝ) := by rw [←he,hn]; push_cast; rfl
  have hle : m*10^q ≤ n*10^p := by
    exact_mod_cast (show ((m*10^q:ℕ):ℝ) ≤ ((n*10^p:ℕ):ℝ) by linarith [hy.1])
  let j := n*10^p-m*10^q
  have hj : y = j := by unfold j; rw [Nat.cast_sub hle]; linarith
  refine ⟨j,hj,?_⟩
  by_cases hp : p = 0
  · rw [hp,pow_zero,mul_one] at he
    linarith [(by positivity : (0:ℝ) ≤ ((m*10^q:ℕ):ℝ))]
  by_cases hq : q = 0
  · rw [hq,pow_zero] at hl
    exact hl.trans hx.1
  have h1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by rw [←hj]; exact hy.1)
  have h2 : j < 10 := by exact_mod_cast (show (j:ℝ) < 10 by rw [←hj]; exact hy.2)
  have hd : 10 ∣ j := Nat.dvd_sub
    (dvd_mul_of_dvd_right (dvd_pow_self _ hp) n) (dvd_mul_of_dvd_right (dvd_pow_self _ hq) m)
  omega

-- Normalizing the width deletes leading digits, by the infix formula.
private theorem width_shift (g : Geo H) (hx : NormedPt x) (hd : Gap H x d)
    (hy : NormedPt (d * 10^b)) : Shift x (d * 10^b) := by
  obtain ⟨a,k,c,he,hs⟩ := g.form hd
  have hab : a ≤ b := by
    by_contra! hlt
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show b+1 ≤ a by omega)
    rw [pow_succ] at hh
    linarith [mul_le_mul_of_nonneg_left hh hd.wid.le, hy.1, hx.2,
      (by positivity : (0:ℝ) ≤ (c:ℝ) * (10:ℝ)^k)]
  have hmul : (10:ℝ)^a * 10^(b-a) = 10^b := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  have hk : 0 ≤ k + ((b-a:ℕ):ℤ) := by
    by_contra! hn
    have hl := zpow_lt_zpow_right₀ (by norm_num : (1:ℝ) < 10) hn
    rw [zpow_zero,zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast] at hl
    have hh := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 10^(b-a))
    rw [mul_assoc,hmul] at hh
    exact (not_le.mpr hl) (hy.1.trans hh)

  have hpow : (10:ℝ)^(k+((b-a:ℕ):ℤ)).toNat = (10:ℝ)^k * 10^(b-a) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg hk,
      zpow_add₀ (by norm_num : (10:ℝ) ≠ 0), zpow_natCast]
  apply shift_rule (p:=b-a) (m:=c) (q:=(k+((b-a:ℕ):ℤ)).toNat) hx hy
  · push_cast
    rw [hpow,he,add_mul, mul_assoc, mul_assoc d, hmul,add_comm]
  · rw [hpow,←hmul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)

private theorem pick_width (g : Geo H) (hx : x ∈ Active H b) :
    ∃ y : Active H b, ∃ d : ℝ, ∃ a : ℕ, Gap H x d ∧ (y:ℝ) = d * 10^a := by
  obtain ⟨d,hd,ht⟩ := hx.2
  obtain ⟨k,hk⟩ := norm_exists hd.wid
  have hk0 : 0 ≤ k := by
    by_contra! h
    have hle := zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)< 10) h
    rw [zpow_zero] at hle
    linarith [mul_lt_of_lt_one_right hd.wid hle, hk.1, g.bound hd, hx.1.2]
  let a := k.toNat
  have hak : (10:ℝ)^k = 10^a := by rw [← zpow_natCast,Int.toNat_of_nonneg hk0]
  rw [hak] at hk
  obtain ⟨v,hv,hb⟩ := g.force hd b ht
  have he := g.gapN (g.gapD hv b) a
  rw [mul_div_cancel_left₀ _ (by positivity : (10:ℝ)^b ≠ 0)] at he
  refine ⟨⟨d*10^a,hk,v/10^b*10^a,he,?_⟩, d,a,hd,rfl⟩
  have hlt : d < v := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 10^b)
    linarith [hv.wid]
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (10:ℝ)^b ≠ 0)]
  exact mul_lt_mul_of_pos_right hlt (by positivity)

private theorem active_self (g : Geo H) (hx : x ∈ Active H b)
    (hd : Gap H x d) : (∃ r : ℕ, d * 10^r = x) ∨ (Pure x ∧ RatPt x ∧ ¬ Dy x) := by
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
  rcases cycle (hs t) hh with heq | hr
  · left
    refine ⟨a t,?_⟩
    rw [hd.unique (hg t), ← he]
    exact heq.symm
  · exact Or.inr hr

theorem normal_alt (g : Geo H) (h : Gap H x d) (hx : 1 ≤ x) (hx' : x < 10) :
    (∃ r : ℕ, d * 10^r = x) ∨ (Pure x ∧ RatPt x ∧ ¬ Dy x) := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (x/d) (by norm_num : (1:ℝ) < 10)
  exact g.active_self (b:=b) ⟨⟨hx,hx'⟩,d,h,(div_lt_iff₀ h.wid).mp hb⟩ h

theorem prefix_alt (g : Geo H) (h : Gap H x d) (hc : Dy x ∨ ¬ RatPt x) :
    ∃ r : ℕ, d * 10^r = x := by
  obtain ⟨k,hk⟩ := norm_exists (g.pos h.start)
  have h' := g.gapZ h k
  have hc' : Dy (x * (10:ℝ)^k) ∨ ¬ RatPt (x * (10:ℝ)^k) :=
    hc.imp (fun hd => dy_scale hd k) (fun hr hh => hr (rat_unscale hh))
  obtain ⟨b,hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).eventually
    (eventually_gt_atTop ((x * (10:ℝ)^k)/(d * (10:ℝ)^k)))).exists
  have ha : x * (10:ℝ)^k ∈ Active H b := ⟨hk,_,h',(div_lt_iff₀ h'.wid).mp hb⟩
  obtain ⟨r,hr⟩ := (g.active_self ha h').resolve_right (fun hh => hc'.elim hh.2.2 (fun q => q hh.2.1))
  refine ⟨r,mul_right_cancel₀ (by positivity : (10:ℝ)^k ≠ 0) ?_⟩
  rwa [mul_right_comm d]

theorem highDigits (g : Geo H) (h : Gap H x d) (hd : Dy x) :
    ∃ r : ℕ, d * 10^r = x := g.prefix_alt h (.inl hd)

private def Irr (H : ℝ → Prop) (b : ℕ) : Set ℝ :=
  {x | NormedPt x ∧ ¬ RatPt x ∧ ∃ d, Gap H x d ∧ x ≤ 10^b * d}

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
    (he : y + d ≤ 10^(b+1) * d) : y ≤ 10^b * d := by
  obtain ⟨r,hr⟩ := g.prefix_alt h (.inr hr)
  have hb : r ≤ b := by
    by_contra! hlt
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show b+1 ≤ r by omega)
    linarith [mul_le_mul_of_nonneg_right hh h.wid.le, h.wid]
  rw [← hr,mul_comm _ d]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hb) h.wid.le


private theorem split_digit (hx : NormedPt x) : ∃ a : ℕ, 0 < a ∧ a < 10 ∧
    x = a + Int.fract x := by
  have hx' : 0 ≤ x := zero_le_one.trans hx.1
  refine ⟨⌊x⌋₊,Nat.floor_pos.mpr hx.1,(Nat.floor_lt hx').mpr (by simpa using hx.2),?_⟩
  simpa [← Int.natCast_floor_eq_floor hx'] using (Int.floor_add_fract x).symm

private theorem irr_frac (hx : ¬ RatPt x) : 0 < Int.fract x := by
  refine lt_of_le_of_ne (Int.fract_nonneg x) ?_
  intro he
  apply hx
  exact ⟨⌊x⌋,by push_cast; simpa [←he] using (Int.floor_add_fract x).symm⟩

private theorem find_shift (hx : x ∈ Irr H b) (hlarge : x ≤ 10^(b+1) * Int.fract x) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ b+1 ∧ x < 10^l * Int.fract x ∧ 10^l * Int.fract x < 10*x := by
  obtain ⟨a,_,_,ha⟩ := split_digit hx.1
  have h1 := hx.1.1
  have hne : ∀ l : ℕ, 0 < l → 10^l * Int.fract x ≠ x := by
    intro l hl he
    apply hx.2.1
    apply periodic_rat (m := a*10^l) hl
    push_cast
    linear_combination 10^l * ha + he
  have h : ∃ l : ℕ, x ≤ 10^l * Int.fract x := ⟨_,hlarge⟩
  let l := Nat.find h
  have hl : x ≤ 10^l * Int.fract x := Nat.find_spec h
  have hl2 : 1 ≤ l := by
    by_contra! hlt
    rw [show l=0 by omega, pow_zero,one_mul] at hl
    exact (not_lt.mpr (h1.trans hl)) (Int.fract_lt_one x)
  refine ⟨l,hl2,Nat.find_min' h hlarge, lt_of_le_of_ne hl (hne l (by omega)).symm,?_⟩
  have hm : 10^(l-1) * Int.fract x < x :=
    lt_of_not_ge (Nat.find_min h (show l-1 < l by omega))
  have hp : (10:ℝ)^l = 10^(l-1)*10 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
  rw [hp]
  linarith

private theorem irr_shift (g : Geo H) (hx : x ∈ Irr H b)
    (hlarge : x ≤ 10^(b+1) * Int.fract x) :
    ∃ y ∈ Irr H b, Shift x y ∧ x ≠ y := by
  obtain ⟨l,hl2,hlb,hlo,hhi⟩ := find_shift hx hlarge
  obtain ⟨d,hd,hb⟩ := hx.2.2
  obtain ⟨a,_,_,ha⟩ := split_digit hx.1
  have hno (n : ℕ) (hn : x = n) : False := hx.2.1 ⟨n,by simpa using hn⟩
  let y := 10^l * Int.fract x
  have h1 := hx.1.1
  have h2 := hx.1.2
  have hy : y = 10^(b+1) * (Int.fract x/10^(b+1-l)) := by
    rw [show (10:ℝ)^(b+1) = 10^l * 10^(b+1-l) by rw [←pow_add,Nat.add_sub_of_le hlb],
      mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hxy : x * 10^l = y + ((a*10^l:ℕ):ℝ) := by
    push_cast
    unfold y
    linear_combination 10^l * ha
  have hs : Shift x y := ⟨l,a*10^l,hxy,fun n hn => (hno n hn).elim⟩
  have hir : ¬ RatPt y := fun hr => hx.2.1 (shifted_rat hs hr)
  have hsub : Int.fract x/10^(b+1-l) < d := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 10^(b+1))
    rw [← hy,pow_succ]
    change y < 10*x at hhi
    linarith
  obtain ⟨v,hv,ht⟩ := g.transfer hd (Int.fract x) 0 a (b+1-l) (b+1)
    (by simpa using ha) (irr_frac hx.2.1) (by rw [pow_zero]; exact Int.fract_lt_one x)
    hsub (by rwa [←hy])
  rw [←hy] at hv ht
  have hw := g.dy_threshold hv hir ht
  change x < y at hlo
  change y < 10*x at hhi
  by_cases hy2 : y < 10
  · exact ⟨y,⟨⟨h1.trans hlo.le,hy2⟩,hir,v,hv,hw⟩,hs,hlo.ne⟩
  · have hgap := g.gapD hv 1
    rw [pow_one] at hgap
    have hir' : ¬ RatPt (y/10) := by
      rintro ⟨q,hq⟩
      apply hir
      exact ⟨q*10,by push_cast; linarith⟩
    refine ⟨y/10, ⟨⟨by linarith,by linarith⟩, hir',v/10,hgap,
      by linarith⟩,⟨l-1,a*10^(l-1),?_,fun n hn => (hno n hn).elim⟩,by linarith⟩
    have hp : (10:ℝ)^l = 10^(l-1)*10 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)]
    push_cast at hxy ⊢
    rw [hp] at hxy
    linarith

-- Every orbit meets the exceptional set. This is the extra bookkeeping
-- needed in base ten, where several different leading digits can occur.
private theorem exceptional (g : Geo H) (hx : x ∈ Irr H b) :
    ∃ y ∈ Irr H b, Shift x y ∧ 10^(b+1) * Int.fract y < y := by
  let T := {z : ℝ | z ∈ Irr H b ∧ Shift x z}
  have ht : T.Finite := (finite_irr H b).subset (fun _ hz => hz.1)
  let _ : Finite T := ht.to_subtype
  by_contra he
  have hstep : ∀ t : T, ∃ s : T, Shift t s ∧ (t:ℝ) ≠ s := by
    intro t
    obtain ⟨y,hy,hs,hn⟩ := g.irr_shift t.property.1
      (le_of_not_gt fun h => he ⟨t,t.property.1,t.property.2,h⟩)
    exact ⟨⟨y,hy,shifted_trans t.property.2 hs⟩,hs,hn⟩
  choose f hf hneq using hstep
  let t : T := ⟨x,hx,0,0,by simp,fun n hn => ⟨n,hn,le_rfl⟩⟩
  obtain ⟨i,n,hr⟩ := repeated f t
  let s := f^[i] t
  have hh := shifted_iter f hf (f s) n
  rw [show f^[n] (f s) = s from hr] at hh
  exact hneq s ((cycle (hf s) hh).resolve_right (fun h => s.property.1.2.1 h.2.1))

private theorem tiny_normal (g : Geo H) (h : Gap H x d)
    (hx : NormedPt x) (hr : ¬ RatPt x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, H y ∧ NormedPt y ∧ Shift x y ∧ 0 < Int.fract y ∧ Int.fract y < ε := by
  obtain ⟨b,hb,hb'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).eventually
    (eventually_gt_atTop (x/d))).and ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<10)).eventually (eventually_gt_atTop (1/ε)))).exists
  obtain ⟨y,hy,hs,ht⟩ := g.exceptional (x:=x) (b:=b)
    ⟨hx,hr,d,h,((div_lt_iff₀ h.wid).mp hb).le⟩
  obtain ⟨_,hg,_⟩ := hy.2.2
  refine ⟨y,hg.start,hy.1,hs,irr_frac hy.2.1,?_⟩
  rw [pow_succ] at ht
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 10^b)
  linarith [hy.1.2,(div_lt_iff₀ hε).mp hb']

private theorem frac_minimum (hr : ¬ RatPt x) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ j < N, η ≤ Int.fract (x*10^j) := by
  induction N with
  | zero => exact ⟨ε,hε,le_rfl,by simp⟩
  | succ N ih =>
    obtain ⟨η,hη,hη',hη''⟩ := ih
    have hi : ¬ RatPt (x*10^N) := fun he =>
      hr (rat_unscale (k:=(N:ℤ)) (by simpa using he))
    refine ⟨_,lt_min hη (irr_frac hi),(min_le_left _ _).trans hη',?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hη'' j lt)

/-- An irrational gap start has arbitrarily long strings of zeros
in its fractional digits arbitrarily far to the right. -/
theorem tiny_tail (g : Geo H) (h : Gap H x d) (hr : ¬ RatPt x)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, N ≤ j ∧ 0 < Int.fract (x*10^j) ∧ Int.fract (x*10^j) < ε := by
  obtain ⟨k,hk⟩ := norm_exists (g.pos h.start)
  have hi : ¬ RatPt (x*(10:ℝ)^k) := fun he => hr (rat_unscale he)
  obtain ⟨η,hη,hη',hl⟩ := frac_minimum hi (N + k.natAbs) hε
  obtain ⟨y,_,_,⟨p,m,he,_⟩,hy,hy'⟩ := g.tiny_normal (g.gapZ h k) hk hi hη
  have he' : Int.fract (x * (10:ℝ)^k * 10^p) = Int.fract y := by
    rw [he,Int.fract_add_natCast]
  have hp : N+k.natAbs ≤ p := le_of_not_gt fun hlt =>
    (not_le.mpr hy') (by rw [←he']; exact hl _ hlt)
  refine ⟨(k+p).toNat,by omega,?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k+p), zpow_add₀ (by norm_num),
    zpow_natCast,←mul_assoc,he']
  exact ⟨hy,hy'.trans_le hη'⟩

theorem irr_digit (g : Geo H) (h : Gap H x d) (hr : ¬ RatPt x) :
    ∃ a : ℕ, 0 < a ∧ a < 10 ∧ H a := by
  obtain ⟨k,hk⟩ := norm_exists (g.pos h.start)
  have hi : ¬ RatPt (x*(10:ℝ)^k) := fun he => hr (rat_unscale he)
  have hs : ∀ n : ℕ, ∃ a ∈ Finset.range 10, 0 < a ∧ ∃ y, H y ∧
      (a:ℝ) < y ∧ y < a + 1 / 10^n := by
    intro n
    obtain ⟨y,hH,hN,_,hy,hy'⟩ := g.tiny_normal (g.gapZ h k) hk hi
      (by positivity : (0:ℝ) < 1/10^n)
    obtain ⟨a,ha,ha',he⟩ := split_digit hN
    exact ⟨a,Finset.mem_range.mpr ha',ha,y,hH,by linarith,by linarith⟩
  have he : ∃ᶠ n : ℕ in atTop, ∃ a ∈ Finset.range 10, 0 < a ∧ ∃ y, H y ∧
      (a:ℝ) < y ∧ y < a + 1 / 10^n := (Eventually.of_forall hs).frequently
  obtain ⟨a,ha,hf⟩ := (frequently_exists_finset _).mp he
  obtain ⟨f,hf',hg⟩ := frequently_iff_seq_forall.mp hf
  choose y hY hlo hhi using fun n => (hg n).2
  have ha0 := (hg 0).1
  refine ⟨a,ha0,Finset.mem_range.mp ha,g.closed_pos y a (by positivity) ?_
    (Eventually.of_forall hY)⟩
  have ht : Tendsto (fun i => 1 / (10:ℝ)^(f i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).comp hf')
  have hlim := (tendsto_const_nhds (x:=(a:ℝ))).add ht
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (hlo n).le) (fun n => (hhi n).le)

end Geo
end BQ

/-!
## Nested windows and periodic tails
-/

open Filter Topology

namespace BQ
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

/-- Zoom about a periodic decimal tail. The displacement of each gap
start decreases, and its width strictly increases. -/
theorem windows (g : Geo H) (hr : 0 < r) (hr' : r ≤ 1) (hc : r * 10^p = c + r)
    (hcpos : 0 < c) (hl : 0 ≤ r+l) (hu : r+u ≤ 1)
    (ht : l < t) (ht' : t < u) (hnot : ¬ H (r+t))
    (hs : ∀ i : ℕ, ∃ y z : ℝ, l < y ∧ y < t ∧ t < z ∧ z < u ∧
        H (r * 10^(p*i) + y) ∧ H (r * 10^(p*i) + z)) :
    ∃ f d : ℕ → ℝ, (∀ i, Gap H (r * 10^(p*i) + f i) (d i)) ∧
      (∀ i, l < f i ∧ f i < t ∧ f i + d i < u) ∧
      Antitone f ∧ StrictMono d := by
  let C (i : ℕ) := r * 10^(p*i)
  have lo (i : ℕ) : 1 ≤ (10:ℝ)^(p*i) := one_le_pow₀ (by norm_num)
  have shift (i : ℕ) : C (i+1) = (c : ℝ)*10^(p*i)+C i := by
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
  linarith [show 0 < (c:ℝ) * 10^(p*i) by positivity]

end Zoom
end BQ




open Filter Topology
namespace BQ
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
      x * 10^i = k + r ∧ 0 < p ∧ 0 < c ∧ r * 10^p = c + r := by
  obtain ⟨a,b,hb,hx'⟩ := coord hx hr
  have hb' : (0 : ℝ) < b := by positivity
  let z (i : ℕ) : Fin b := ⟨a*10^i % b, Nat.mod_lt _ hb⟩
  have rep (i : ℕ) :
      x * 10^i = ((a*10^i/b : ℕ) : ℝ) + (z i).val / (b : ℝ) := by
    have hv : ((z i).val : ℝ) + b * ((a*10^i/b : ℕ) : ℝ) = (a:ℝ)*10^i := by
      exact_mod_cast Nat.mod_add_div (a*10^i) b
    field_simp
    linear_combination (10:ℝ)^i * hx' - hv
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
    exact ⟨i,a*10^i/b,by simpa [hz] using rep i⟩
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hb').mpr (by exact_mod_cast (z i).isLt)
  have hp : 0 < p := by dsimp [p]; omega
  have hm' : m * 10^p % b = m := by
    have hj : j = i+p := by dsimp [p]; omega
    have hh := congrArg Fin.val he
    change a*10^i % b = a*10^j % b at hh
    rw [hj, pow_add, ← mul_assoc] at hh
    change a*10^i % b * 10^p % b = a*10^i % b
    rw [Nat.mod_mul_mod, ← hh]
  let c := m * 10^p / b
  have hc : r * 10^p = c + r := by
    have hd := Nat.mod_add_div (m * 10^p) b
    rw [hm'] at hd
    have hdc : (m:ℝ) + b*c = m * (10:ℝ)^p := by exact_mod_cast hd
    dsimp [r]
    field_simp
    linarith
  have hcp : 0 < c := by
    have hgt := mul_lt_mul_of_pos_left
      (one_lt_pow₀ (by norm_num : (1:ℝ) < 10) hp.ne') hr0
    exact_mod_cast (show (0:ℝ) < c by linarith)
  exact ⟨r,m,b,i,a*10^i/b,p,c,hr0,hr1,hb,div_mul_cancel₀ _ hb'.ne',rep i,hp,hcp,hc⟩

end Zoom
end BQ




open Filter Topology
namespace BQ
namespace Zoom

variable {H : ℝ → Prop} {r x : ℝ} {p m b : ℕ}

/-- In the scaled coordinates the terminating part of a width has a fixed
mesh, uniform in both the scale and the substring cut. -/
theorem on_mesh_bound (g : Geo H) (hm : r * b = m) {f d : ℝ} {n K : ℕ}
    (hg : Gap H (r * 10^n + f) d) (hx : r * 10^n + f ≤ 10^n)
    (hd : 1 ≤ d * 10^K) :
    ∃ (a : ℕ) (z : ℤ), a ≤ n+K ∧ ((b : ℝ) * 10^K) * (d - f / 10^a) = z := by
  obtain ⟨a,k,c,he,hk⟩ := g.form hg
  have h1 : (10:ℝ)^a ≤ d * 10^a * 10^K := by
    nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (10:ℝ)^a)]
  have h2 : d * 10^a ≤ (10:ℝ)^n := by
    linarith [show 0 ≤ (c : ℝ) * (10:ℝ)^k by positivity]
  have h3 : (a:ℤ) ≤ k + K := by
    apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ)< 10)).le_iff_le.mp
    rw [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    exact h1.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h4 : a ≤ n + K := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ)< 10)).le_iff_le.mp
    rw [pow_add]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  let s := (k + K - a).toNat
  have hs : (10:ℝ)^s * 10^a = (10:ℝ)^k * 10^K := by
    have h : (s : ℤ) + a = k + K := by
      dsimp [s]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have h' := congrArg (fun q : ℤ => (10:ℝ)^q) h
    simpa [zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)] using h'
  have hn : (10:ℝ)^(n + K - a) * 10^a = (10:ℝ)^n * 10^K := by
    rw [← pow_add, Nat.sub_add_cancel h4, pow_add]
  refine ⟨a, (m:ℤ)*10^(n+K-a) - b*c*10^s, h4, ?_⟩
  push_cast
  field_simp
  rw [← hm]
  linear_combination -(b:ℝ) * 10^K * he + b*c * hs - r*b * hn

theorem on_mesh (g : Geo H) (hm : r * b = m) {f d : ℝ} {n K : ℕ}
    (hg : Gap H (r * 10^n + f) d) (hx : r * 10^n + f ≤ 10^n)
    (hd : 1 ≤ d * 10^K) :
    ∃ (a : ℕ) (z : ℤ), ((b : ℝ) * 10^K) * (d - f / 10^a) = z := by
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
    (hg : ∀ i : ℕ, Gap H (r * 10^(p*i) + f i) (d i))
    (hf : ∀ i, 0 < f i ∧ f i + d i < 1-r)
    (ha : Antitone f) (hd : StrictMono d) : False := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1 / d 0) (by norm_num : (1:ℝ)< 10)
  have hK' : 1 < d 0 * 10^K := by rwa [mul_comm, ← div_lt_iff₀ (hg 0).wid]
  have mesh (i : ℕ) : ∃ (a : ℕ) (z : ℤ),
      ((b:ℝ) * 10^K) * (d i - f i / 10^a) = z := by
    apply on_mesh g hm (hg i)
    · have hi := mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n := p*i)) (sub_nonneg.mpr hr'.le)
      linarith [(hf i).2,(hg i).wid]
    · exact hK'.le.trans (mul_le_mul_of_nonneg_right (hd.monotone (Nat.zero_le _)) (by positivity))
  choose a z hz using mesh
  have bound (i : ℕ) : -1 < d i - f i / 10^(a i) ∧ d i - f i / 10^(a i) < 1 := by
    have hi := div_le_self (hf i).1.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n := a i))
    have h0 := div_pos (hf i).1 (by positivity : 0 < (10:ℝ)^a i)
    constructor <;> linarith [(hf i).2,(hg i).wid]
  have hz' (i : ℕ) : ((b*10^K : ℕ):ℝ) * (d i - f i / 10^(a i)) = z i := by
    push_cast
    exact hz i
  obtain ⟨i,j,hij,hij',he⟩ := repeated (a:=a) bound hz'
  have h := mul_left_cancel₀ (by positivity : (b:ℝ)*10^K ≠ 0)
    ((hz i).trans ((congrArg Int.cast he).trans (hz j).symm))
  have hle := (div_le_div_of_nonneg_left (hf j).1.le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hij')).trans
    (div_le_div_of_nonneg_right (ha hij.le) (by positivity))
  linarith [hd hij]

end Zoom
end BQ



/-!
Two zooms of the stationary set. The periodic-tail argument for the right
zoom follows the idea of jaykobdetar (#2413691 on A369899).
-/

open Filter Topology
namespace BQ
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
    (hr : 0 < r) (hr1 : r < 1) (he : x * 10^i = c + r) :
    ∀ z : ℝ, 0 < z → ∃ y, H (r+y) ∧ 0 < y ∧ y < z := by
  intro z hz
  have hm : 0 < min z (1-r) := lt_min hz (by linarith)
  obtain ⟨a,ha,hxa,ha'⟩ := near_right g hx hn _ (div_pos hm (by positivity : (0:ℝ)<10^i))
  let y := (a-x) * 10^i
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
    (hc : r * 10^p = c + r) (hp : 0 < p) (ht : 0 < t) (ht' : t * 10^p < 1-r)
    (hs : ∀ z : ℝ, 0 < z → ∃ y, H (r+y) ∧ 0 < y ∧ y < z) (i : ℕ) :
    ∃ y z : ℝ, 0 < y ∧ y < t ∧ t < z ∧ z < 1-r ∧
      H (r * 10^(p*i) + y) ∧ H (r * 10^(p*i) + z) := by
  let L := (10:ℝ)^(p*i)
  have hL : 0 < L := by unfold L; positivity
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hb : (1:ℝ) < 10^p := one_lt_pow₀ (by norm_num) hp.ne'
  have hm : ∀ y, H (r+y) → 0 < y → y * 10^p < (1-r)/L → H (r + y*10^p) := by
    intro y hy hy0 hy1
    have hsmall := hy1.trans_le (div_le_self (by linarith) hL1)
    apply g.suffix _ 0 c (by positivity) (by rw [pow_zero]; linarith)
    have he := (g.scale _ p).mp hy
    rwa [add_mul,hc,add_assoc,← mul_one (c:ℝ), ← pow_zero (10:ℝ)] at he
  have htl : t/L*10^p < (1-r)/L := by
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
  obtain ⟨q,hq,hq',hqH⟩ := g.thin r (r+(1-r)/10^p) hr0
    (lt_add_of_pos_right _ (div_pos (by linarith) (by positivity)))
  let t := q-r
  have ht : 0 < t := sub_pos.mpr hq
  have ht' : t * 10^p < 1-r := (lt_div_iff₀ (by positivity)).mp (by dsimp [t]; linarith)
  have htu : t < 1-r := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=p)) ht.le
    linarith
  obtain ⟨f,d,hg,hf,ha,hd⟩ := windows g hr0 hr1.le hper hc (by simpa using hr0.le)
    (by linarith : r + (1-r) ≤ 1) ht htu (by simpa [t] using hqH)
    (right_window g hr0 hr1 hper hp ht ht' hs)
  exact no_right g hr0 hr1 hb hm hg (fun i => ⟨(hf i).1,(hf i).2.2⟩) ha hd

namespace Zoom
variable {H : ℝ → Prop} {t : ℝ}

private theorem left_window (g : Geo H)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ x, H x ∧ x < 1 ∧ 1 - ε < x)
    (ht : 0 < t) (ht' : 10*t < 1) (i : ℕ) :
    ∃ y z : ℝ, -1 < y ∧ y < -t ∧ -t < z ∧ z < 0 ∧
      H (10^i + y) ∧ H (10^i + z) := by
  have hs : ∀ ε : ℝ, 0 < ε → ∃ y, H (1-y) ∧ 0 < y ∧ y < ε := by
    intro ε he
    obtain ⟨x,hx,hx',hx''⟩ := hl ε he
    exact ⟨1-x, by simpa using hx,by linarith,by linarith⟩
  let L := (10:ℝ)^i
  have hL : 0 < L := by unfold L; positivity
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hm : ∀ y, H (1-y) → 0 < y → y * 10 < 1/L → H (1 - y*10) := by
    intro y hy hy0 hy1
    have hsmall := hy1.trans_le (div_le_self (by norm_num) hL1)
    apply g.suffix _ 0 9 (by linarith) (by rw [pow_zero]; linarith)
    convert (g.scale _ 1).mp hy using 1
    norm_num
    ring
  have htl : t/L*10 < 1/L := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (by linarith) hL
  obtain ⟨y,hy,hy0,hy1⟩ := hs _ (div_pos ht hL)
  obtain ⟨z,hz,hz0,hz1⟩ := amplify (F:=fun y => H (1-y))
    (by norm_num : (1:ℝ)< 10) hs hm (div_pos ht hL) htl
  refine ⟨-(z*L),-(y*L),neg_lt_neg ((lt_div_iff₀ hL).mp hz1),
    neg_lt_neg ((div_lt_iff₀ hL).mp hz0), neg_lt_neg ((lt_div_iff₀ hL).mp hy1),
    neg_neg_of_pos (mul_pos hy0 hL),?_,?_⟩
  · simpa only [sub_mul,one_mul,L,←sub_eq_add_neg] using (g.scale _ i).mp hz
  · simpa only [sub_mul,one_mul,L,←sub_eq_add_neg] using (g.scale _ i).mp hy

-- Removing one leading digit from a macroscopic jump forces a gap at
-- its suffix. The width lower bound is uniform in the zoom level.
private theorem left_suffix (g : Geo H) {i K : ℕ} (hi : 1 ≤ i)
    {a d : ℝ} (ha : -1 < a) (ha' : a < 0)
    (hg : Gap H ((10:ℝ)^(i+1) + a) d) (hd : 1 / 10^K < d) :
    ∃ v, Gap H (10^i+a) v ∧ 1 / 10^(K+3) ≤ v := by
  let y := (10:ℝ)^i + a
  have hi' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hi
  rw [pow_one] at hi'
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy1 : y < 10^i := by dsimp [y]; linarith
  have hy2 : 10^i ≤ 2 * y := by dsimp [y]; linarith
  have hsub : y / 10^(i+K) < d := by
    apply lt_trans _ hd
    rw [pow_add, ← div_div]
    exact div_lt_div_of_pos_right ((div_lt_one (by positivity)).mpr hy1) (by positivity)
  have hpow : (10:ℝ)^(i+K+2) * (y / 10^(i+K)) = y * 10^2 := by
    rw [pow_add _ (i+K) 2]
    field_simp
  obtain ⟨w,hw,hb⟩ := g.transfer hg y i 9 (i+K) (i+K+2)
    (by dsimp [y]; rw [pow_succ];ring)
    hy0 hy1 hsub (by rw [hpow,pow_succ]; dsimp [y];linarith)
  rw [hpow] at hw hb
  have hv := g.gapD hw 2
  rw [mul_div_cancel_right₀ _ (by positivity)] at hv
  refine ⟨_,hv,?_⟩
  have ht : y*10^2 ≤ 10^(i+K+2)*w := by linarith [hw.wid]
  rw [pow_add _ (i+K) 2,pow_add] at ht
  rw [pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 10^i)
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
theorem Geo.left_real {H : ℝ → Prop} (g : Geo H) (h1 : H 1)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ x, H x ∧ x < 1 ∧ 1 - ε < x) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ i : ℕ in atTop, ∃ d, Gap H (10^i - u) d := by
  have hpos := g.pos h1
  obtain ⟨q,hq,hq',hqH⟩ := g.thin (9/10) 1 (by linarith) (by linarith)
  let t := 1-q
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : 10*t < 1 := by dsimp [t]; linarith
  have hs := left_window g hl ht ht'
  obtain ⟨f,d,hg,hf,ha,hd⟩ := windows g (r:=1) (p:=1) (c:=9) (l:=-1) (u:=0)
    hpos le_rfl (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by linarith : -1 < -t) (by linarith) (by simpa [t] using hqH)
    (by simpa using hs)
  simp only [one_mul] at hg
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1 / d 0) (by norm_num : (1:ℝ)< 10)
  have hK' : 1 / 10^K < d 0 := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (hg 0).wid).mp hK)
  have hs' : ∀ i, 1 ≤ i → f (i+1) < f i → f (i+1) + 1/10^(K+3) ≤ f i := by
    intro i hi hfi
    obtain ⟨v,hv,hv'⟩ := left_suffix g hi (hf (i+1)).1
      (lt_trans (hf (i+1)).2.1 (by linarith)) (hg (i+1))
      (hK'.trans_le (hd.monotone (Nat.zero_le _)))
    linarith [hv.sep (hg i) (by linarith)]
  obtain ⟨N,hN⟩ := offset_fixed ha (fun i => (hf i).1) (by positivity) hs'
  refine ⟨-f N,by linarith [(hf N).2.1],?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  exact ⟨d i, by simpa [hN i hi] using hg i⟩

end BQ

/-!
## Exact rounding from coincidences of previously chosen substrings
-/

open Filter Topology

namespace BQ
namespace World

open OMA.S_oeis_a369899 (dstr)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma periodic_tail (h : w.Witness i x d) (hrat : RatPt x) (hn : ¬ Dy x) :
    ∃ (y : ℝ) (k l : ℤ) (c c' p : ℕ),
      0 < y ∧ y < (10:ℝ)^k ∧ y < d ∧ 0 < p ∧
      x = c * (10:ℝ)^k + y ∧ x = c' * (10:ℝ)^l + y/10^p ∧ y/10^p < (10:ℝ)^l := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : 1 < (10:ℝ))
  have hs : 0 < x * 10^m := mul_pos h.pos (by positivity)
  have hr : RatPt (x * 10^m) := by
    obtain ⟨q, hq⟩ := hrat
    exact ⟨q*10^m, by push_cast; rw [hq]⟩
  have hn' : ¬ Dy (x * 10^m) := by
    rintro ⟨a,b,hab⟩
    exact hn ⟨m+a,b,by rwa [pow_add,←mul_assoc]⟩
  obtain ⟨r,_,_,j,k,p,c,hr,hr',_,_,he,hp,_,hc⟩ :=
    Zoom.periodic hs hr hn'
  rw [mul_assoc, ←pow_add] at he
  let u := m+j
  have hu : x * 10^u = k+r := he
  have he' : (10:ℝ)^(u+p) = 10^u * 10^p := pow_add _ _ _
  refine ⟨r / 10^u, -(u:ℤ), -((u+p:ℕ):ℤ), k, k*10^p+c,p,by positivity,?_,?_,hp,?_,?_,?_⟩
  · rw [zpow_neg,zpow_natCast,←one_div]
    exact div_lt_div_of_pos_right hr' (by positivity)
  · have hu' : (10:ℝ)^m ≤ 10^u := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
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
    (he : x = c * (10:ℝ)^k + y) (hq : s / 10^len k n = c)
    (hp : (10:ℝ)^len k n = 10^n * (10:ℝ)^k) :
    x * 10^n - s = y * 10^n - (s % 10^len k n : ℕ) := by
  have hr := Nat.div_add_mod s (10^len k n)
  rw [hq] at hr
  have ht : (10:ℝ)^len k n * c + (s % 10^len k n : ℕ) = s := by exact_mod_cast hr
  rw [he]
  rw [hp] at ht
  linarith

lemma div_bounds (s p : ℕ) :
    (10:ℝ)^p * ((s / 10^p : ℕ) : ℝ) ≤ s ∧
      (s:ℝ)+1 ≤ (10:ℝ)^p * ((s / 10^p : ℕ) : ℝ) + (10:ℝ)^p := by
  constructor
  · exact_mod_cast Nat.mul_div_le s (10^p)
  · have ht : s+1 ≤ 10^p * (s / 10^p) + 10^p := by
      rw [←Nat.mul_succ]
      exact Nat.lt_mul_div_succ _ (by positivity)
    exact_mod_cast ht

lemma close_bounds {p r s : ℕ} {z E : ℝ} (hp : 0 < p) (he : r / 10^p = s)
    (h₁ : E = z - r) (h₂ : E = z / 10^p - s) : 0 ≤ E ∧ E ≤ 1 := by
  obtain ⟨hl,hu⟩ := div_bounds r p
  rw [he] at hl hu
  have hz : E * 10^p = z - s * 10^p := by rw [h₂]; field_simp
  have ht := sub_pos.mpr (one_lt_pow₀ (by norm_num : 1 < (10:ℝ)) hp.ne')
  constructor
  · by_contra! h
    linarith [mul_neg_of_neg_of_pos h ht]
  · by_contra! h
    linarith [mul_pos (sub_pos.mpr h) ht]

/-- At a nonterminating rational gap start, comparing the two
shifted periodic tails makes the pre-sum an *exact* floor. -/
lemma Witness.exact_sum (h : w.Witness i x d) (hrat : RatPt x) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, (S (i n) : ℝ) < x * 10^n ∧ x * 10^n < S (i n) + 1 := by
  obtain ⟨y,k,l,c,c',p,hy,hy',hd,hp,hk,hl,hu⟩ := periodic_tail h hrat hn
  have ht : y/10^p < d := (div_le_self hy.le
    (one_le_pow₀ (by norm_num : 1 ≤ (10:ℝ)))).trans_lt hd
  obtain ⟨j,_,hj,_,he⟩ := h.slice y k c p hk hy hy' ht
  obtain ⟨j',_,hj',_,he'⟩ := h.slice (y/10^p) l c' 0 hl (by positivity) hu (by simpa using ht)
  simp only [pow_zero,div_one,Nat.div_one] at hj' he'
  filter_upwards [he,he',hj.coincident hj',(h.ls.cut k c hk hy hy').1,
    (h.ls.cut l c' hl (by positivity) hu).1,w.len_ev k,w.len_ev l] with
    n hn₁ hn₂ hej hc hc' h₁ h₂
  have heq : S (i n) % 10^len k n / 10^p = S (i n) % 10^len l n := by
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

lemma Witness.exact_step (h : w.Witness i x d) (hrat : RatPt x) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, (J (i n) : ℝ) < d * 10^n ∧ d * 10^n < J (i n) + 1 := by
  obtain ⟨a,k,c,he,_,hv⟩ := h.form
  filter_upwards [hv,w.len_ev k,h.exact_sum hrat hn] with n hh hk hs
  have hr := remainder_eq he (s:=S (i n)) hh.1 hk
  obtain ⟨h₁,h₂⟩ := div_bounds (S (i n) % 10^len k n) a
  rw [hh.2] at h₁ h₂
  have hp : 0 < (10:ℝ)^a := by positivity
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith

end World
end BQ

open Filter Topology

namespace BQ
namespace World

open OMA.S_oeis_a369899 (dstr)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma end_rat (hw : w.Stationary) (g : Gap w.H x d) (hrat : RatPt x) : RatPt (x+d) := by
  obtain ⟨a,k,c,he,_⟩ := (geo hw).form g
  obtain ⟨q,hq⟩ := hrat
  refine ⟨q + (q - c * (10:ℚ)^k) / 10^a, ?_⟩
  push_cast
  rw [←hq]
  congr 1
  exact (eq_div_iff (by positivity)).mpr (by linarith)

lemma dyInteger (w : World) (h : Dy x) :
    ∀ᶠ n in w.F, ∃ m : ℕ, x*10^n = m := by
  obtain ⟨k,c,hc⟩ := h
  filter_upwards [w.big k] with n hn
  exact ⟨c * 10^(n-k), by
    push_cast
    rw [←hc,mul_assoc,←pow_add,Nat.add_sub_of_le hn]⟩

lemma Witness.headroom (h : w.Witness i x d) (hw : w.Stationary) (hrat : RatPt x) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, (x+d) * 10^n ≤ S (i n+1) + 1 := by
  by_cases hd : Dy (x+d)
  · filter_upwards [h.exact_sum hrat hn, h.exact_step hrat hn, w.dyInteger hd] with n hs hj ht
    obtain ⟨m,hm⟩ := ht
    have he : (m:ℝ) < (S (i n+1) : ℝ) + 2 := by
      rw [s_succ, Nat.cast_add]
      linarith
    have hl : m < S (i n+1) + 2 := by exact_mod_cast he
    rw [hm]
    exact_mod_cast (show m ≤ S (i n+1) + 1 by omega)
  obtain ⟨v,g⟩ := (geo hw).right_gap h.gap.finish (end_rat hw h.gap hrat) hd
  obtain ⟨j,hj⟩ := witness g
  filter_upwards [h.exact_sum hrat hn, h.exact_step hrat hn, hj.exact_sum (end_rat hw h.gap hrat) hd] with n hs ha hy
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

lemma no_carry (hw : w.Stationary) (g : Gap w.H x d) (hrat : RatPt x) (hn : ¬ Dy x) :
    ∀ᶠ n in w.F, Int.fract (x * 10^n) + Int.fract (d * 10^n) ≤ 1 := by
  obtain ⟨i,h⟩ := witness g
  filter_upwards [h.exact_sum hrat hn,h.exact_step hrat hn,h.headroom hw hrat hn] with n hs ha ht
  rw [frac_eq hs,frac_eq ha]
  rw [s_succ,Nat.cast_add] at ht
  linarith

theorem carry (hw : w.Stationary) : CarryOK w.H := by
  intro x d g hr hn p N
  have h : ∀ᶠ n in w.F, ∀ a ∈ Set.Iic p,
      Int.fract (x * 10^(n+a)) + Int.fract (d * 10^(n+a)) ≤ 1 := by
    apply (eventually_all_finite (Set.finite_Iic p)).mpr
    intro a _
    have hn' : ¬ Dy (x*10^a) := by
      rintro ⟨b,c,hc⟩
      exact hn ⟨a+b,c,by rwa [pow_add,←mul_assoc]⟩
    have hs : RatPt (x * 10^a) := by
      obtain ⟨q,hq⟩ := hr
      exact ⟨q*10^a, by push_cast; rw [hq]⟩
    filter_upwards [no_carry hw ((geo hw).gapN g a) hs hn'] with n ht
    rwa [add_comm n a,pow_add,←mul_assoc,←mul_assoc]
  exact ((w.big N).and h).exists

end World
end BQ

/-!
Terminating points forced by the absence of carries. The lower bound on all
eventual fractional parts doubles across a nonterminating gap, a variant of
the digit-frequency argument of brennanmceachran (#2489994).
-/

open Filter Topology

namespace BQ
namespace Tail

variable {H : ℝ → Prop} {x d t s : ℝ} {n p : ℕ}

noncomputable def F (x : ℝ) (n : ℕ) := Int.fract (x * 10^n)

theorem frac_positive (hx : 0 < x) (hn : ¬ Dy x) (n : ℕ) : 0 < F x n := by
  apply lt_of_le_of_ne (Int.fract_nonneg _)
  intro he
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp he.symm
  change (z:ℝ) = x * 10^n at hz
  have hz0 : 0 ≤ z := by exact_mod_cast (show (0:ℝ) ≤ z by rw [hz]; positivity)
  exact hn ⟨n,z.toNat,hz.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hz0).symm)⟩

private theorem frac_lower (hx : 0 < x) (hr : RatPt x) (hn : ¬ Dy x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ F x i := by
  obtain ⟨a,b,hb,he⟩ := Zoom.coord hx hr
  have hb' : (0:ℝ) < b := by positivity
  refine ⟨1/b,by positivity,fun i => ?_⟩
  have hf : F x i = ((a * 10^i % b:ℕ):ℝ) / b := by
    unfold F
    rw [←Int.fract_div_natCast_eq_div_natCast_mod]
    congr 1
    push_cast
    rw [eq_div_iff hb'.ne',mul_right_comm,he]
  have hh := frac_positive hx hn i
  rw [hf] at hh ⊢
  have hm : (0:ℝ) < ((a * 10^i % b:ℕ):ℝ) := by
    simpa using (lt_div_iff₀ hb').mp hh
  have hm' : 1 ≤ a * 10^i % b := Nat.cast_pos.mp hm
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm') hb'.le

theorem frac_period (hx : 0 < x) (hr : RatPt x) (hn : ¬ Dy x) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ i : ℕ in atTop, F x (i+p) = F x i := by
  obtain ⟨r,_,_,j,k,p,c,_,_,_,_,he,hp,_,hc⟩ := Zoom.periodic hx hr hn
  refine ⟨p,hp,?_⟩
  filter_upwards [eventually_ge_atTop j] with i hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold F
  apply Int.fract_eq_fract.mpr
  refine ⟨((k:ℤ)*10^p+c-k)*10^a,?_⟩
  push_cast
  rw [pow_add _ (j+a) p,← mul_assoc, pow_add _ j a,← mul_assoc, he]
  linear_combination (10:ℝ)^a * hc

theorem frac_translate (g : Geo H) (h : Gap H x d) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, F d (n+a) = F x n := by
  obtain ⟨a,k,c,he,_⟩ := g.form h
  refine ⟨a, ?_⟩
  filter_upwards [eventually_ge_atTop (-k).toNat] with n hn
  have hz : (10:ℝ)^k * 10^n = 10^(k+n).toNat := by
    rw [←zpow_natCast _ n,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
      ← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  unfold F
  symm
  apply Int.fract_eq_fract.mpr
  refine ⟨(c:ℤ)*10^(k+n).toNat,?_⟩
  push_cast
  rw [he,pow_add,←hz]
  ring

theorem finish_rat (g : Geo H) (h : Gap H x d) (hr : RatPt x) : RatPt (x+d) := by
  obtain ⟨q,hq⟩ := hr
  obtain ⟨a,k,c,he,_⟩ := g.form h
  refine ⟨q + (q - c * (10:ℚ)^k)/10^a, ?_⟩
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

theorem frac_add (hx : 0 < x+d) (hn : ¬ Dy (x+d))
    (hc : F x n + F d n ≤ 1) : F (x+d) n = F x n + F d n := by
  have he : F (x+d) n = Int.fract (F x n + F d n) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊x * 10^n⌋ + ⌊d * 10^n⌋,?_⟩
    rw [Int.cast_add, add_mul]
    unfold F
    linarith [Int.fract_add_floor (x*10^n),Int.fract_add_floor (d*10^n)]
  have hh := frac_positive hx hn n
  rw [he] at hh ⊢
  refine Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _),
    lt_of_le_of_ne hc ?_⟩
  intro eq
  rw [eq, Int.fract_one] at hh
  exact lt_irrefl _ hh

-- Each successor which is still nonterminating doubles the lower bound
-- for its fractional parts. CarryOK need only hold in one complete period.
private theorem double_lower (g : Geo H) (hc : CarryOK H)
    (h : Gap H x d) (hr : RatPt x) (hn : ¬ Dy x) (hy : ¬ Dy (x+d)) (hs : ∀ᶠ i in atTop, s ≤ F x i) :
    ∀ᶠ i in atTop, 2*s ≤ F (x+d) i := by
  obtain ⟨a,ha⟩ := frac_translate g h
  have hs' : ∀ᶠ i in atTop, s ≤ F d i := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.and ha)
    filter_upwards [eventually_ge_atTop (M+a)] with i hi
    obtain ⟨hl,he⟩ := hM (i-a) (by omega)
    rw [Nat.sub_add_cancel (by omega : a ≤ i)] at he
    exact hl.trans_eq he.symm
  obtain ⟨p,hp,hper⟩ := frac_period (g.pos h.finish) (finish_rat g h hr) hy
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hs.and hs').and hper)
  obtain ⟨n,hnN,hblock⟩ := hc h hr hn p N
  refine propagate (n:=n) hp (fun i hi => ?_) ?_
  · rw [(hN i (by omega)).2]
    exact id
  intro j hj
  have he := frac_add (g.pos h.finish) hy (n:=n+j) (hblock j hj)
  rw [he, two_mul]
  exact add_le_add (hN _ (by omega : N ≤ n+j)).1.1 (hN _ (by omega : N ≤ n+j)).1.2


-- No nonempty collection of nonterminating rational points is closed
-- under following gaps. Each step doubles a positive lower bound.
private theorem escape (g : Geo H) (hc : CarryOK H) {P : ℝ → Prop}
    (hs : ∀ {y v : ℝ}, Gap H y v → RatPt y → ¬ Dy y → P y → ¬ Dy (y+v) ∧ P (y+v))
    (hx : H x) (hr : RatPt x) (hn : ¬ Dy x) (hP : P x) : False := by
  obtain ⟨δ,hδ,hb⟩ := frac_lower (g.pos hx) hr hn
  have walk : ∀ n : ℕ, ∃ y, H y ∧ RatPt y ∧ ¬ Dy y ∧ P y ∧
      ∀ᶠ i in atTop, 2^n*δ ≤ F y i := by
    intro n
    induction n with
    | zero =>
      exact ⟨x,hx,hr,hn,hP,by simpa using (Eventually.of_forall hb : ∀ᶠ i in atTop, δ ≤ F x i)⟩
    | succ n ih =>
      obtain ⟨y,hy,hy',hy'',hp,hl⟩ := ih
      obtain ⟨v,hv⟩ := g.right_gap hy hy' hy''
      obtain ⟨ht,hp'⟩ := hs hv hy' hy'' hp
      refine ⟨_,hv.finish,finish_rat g hv hy',ht,hp',?_⟩
      rw [pow_succ', mul_assoc]
      exact double_lower g hc hv hy' hy'' ht hl
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  obtain ⟨y,_,_,_,_,hi⟩ := walk n
  obtain ⟨i,he⟩ := hi.exists
  exact (not_lt.mpr (((div_lt_iff₀ hδ).mp hn').le.trans he)) (Int.fract_lt_one _)

private theorem decimal_digit (g : Geo H) (hx : H x) (hd : Dy x) :
    ∃ a : ℕ, 0 < a ∧ a < 10 ∧ H a := by
  classical
  have he : ∃ c : ℕ, 0 < c ∧ H c := by
    obtain ⟨b,c,hb⟩ := hd
    have hh : H c := hb ▸ (g.scale x b).mp hx
    exact ⟨c,by exact_mod_cast g.pos hh,hh⟩
  let n := Nat.find he
  obtain ⟨hn,hH⟩ := Nat.find_spec he
  have hm : 0 < n%10 := by
    by_contra! hn'
    have hh : H (n/10 : ℕ) := by
      apply (g.scale _ 1).mpr
      rw [pow_one,show ((n/10 : ℕ) : ℝ)*10 = n by
        exact_mod_cast (show n/10*10=n by omega)]
      exact hH
    have hle : n ≤ n/10 := Nat.find_min' he ⟨by omega,hh⟩
    omega
  refine ⟨n%10,hm,Nat.mod_lt _ (by decide),g.suffix _ 1 (n/10) (by positivity) ?_ ?_⟩
  · rw [pow_one]
    exact_mod_cast Nat.mod_lt n (by decide : 0 < 10)
  · rw [pow_one,show ((n/10:ℕ):ℝ)*10 + (n%10:ℕ) = n by
      exact_mod_cast (show n/10*10+n%10=n by omega)]
    exact hH

theorem digit (g : Geo H) (hc : CarryOK H) :
    ∃ a : ℕ, 0 < a ∧ a < 10 ∧ H a := by
  by_contra h
  have hd : ∀ {x}, H x → ¬ Dy x := fun hx hn => h (decimal_digit g hx hn)
  have h1 : ¬ H 1 := fun hh => h ⟨1,by decide,by decide,by simpa using hh⟩
  obtain ⟨x,d,hg,_,_⟩ := g.cover _ (by norm_num : (0:ℝ)<1) h1
  by_cases hr : RatPt x
  · exact escape g hc (P:=fun _ => True) (fun gap _ _ _ => ⟨hd gap.finish,trivial⟩)
      hg.start hr (hd hg.start) trivial
  · exact h (g.irr_digit hg hr)

/-- In fact the no-carry inequality holds on the entire eventual period. -/
theorem no_carry (g : Geo H) (hc : CarryOK H) (h : Gap H x d)
    (hr : RatPt x) (hn : ¬ Dy x) : ∀ᶠ i in atTop, F x i + F d i ≤ 1 := by
  obtain ⟨p,hp,hper⟩ := frac_period (g.pos h.start) hr hn
  obtain ⟨a,ha⟩ := frac_translate g h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hper.and ha)
  obtain ⟨n,hnN,hblock⟩ := hc h hr hn p (M+a)
  refine propagate (n:=n) hp (fun i hi => ?_) hblock
  have hd : F d (i+p) = F d i := by
    have he := (hM (i-a+p) (by omega)).2
    rw [show i-a+p+a=i+p by omega,(hM (i-a) (by omega)).1,
      ←(hM (i-a) (by omega)).2,Nat.sub_add_cancel (by omega : a ≤ i)] at he
    exact he
  rw [(hM i (by omega)).1,hd]
  exact id

theorem no_carry_strict (g : Geo H) (hc : CarryOK H) (h : Gap H x d)
    (hr : RatPt x) (hn : ¬ Dy x) (hy : ¬ Dy (x+d)) :
    ∀ᶠ i in atTop, F x i + F d i < 1 := by
  filter_upwards [no_carry g hc h hr hn] with i hi
  rw [←frac_add (g.pos h.finish) hy hi]
  exact Int.fract_lt_one _

theorem complementary (hx : 0 < x) (hn : ¬ Dy x) (hy : Dy (x+d)) :
    ∀ᶠ i in atTop, F x i + F d i = 1 := by
  obtain ⟨b,c,hb⟩ := hy
  filter_upwards [eventually_ge_atTop b] with i hi
  have he : F (x+d) i = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    unfold F
    rw [pow_add,←mul_assoc,hb]
    exact Int.fract_eq_zero_iff.mpr ⟨(c:ℤ)*10^j,by push_cast; rfl⟩
  have hh : Int.fract (F x i + F d i) = 0 := by
    rw [←he]
    symm
    apply Int.fract_eq_fract.mpr
    refine ⟨⌊x * 10^i⌋ + ⌊d * 10^i⌋,?_⟩
    rw [Int.cast_add, add_mul]
    unfold F
    linarith [Int.fract_add_floor (x*10^i),Int.fract_add_floor (d*10^i)]
  obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp hh
  have hz0 : 0 < z := by
    exact_mod_cast (show (0:ℝ) < z by rw [hz]; exact add_pos_of_pos_of_nonneg (frac_positive hx hn i) (Int.fract_nonneg _))
  have hz2 : z < 2 := by
    exact_mod_cast (show (z:ℝ) < 2 by rw [hz]; linarith [show F x i < 1 from Int.fract_lt_one _,show F d i < 1 from Int.fract_lt_one _])
  rw [←hz, show z=1 by omega,Int.cast_one]

-- In an eventual even-digit tail, 10F(i)-F(i+1) is an even integer.
-- Such tails stay even under digit deletion and carry-free addition.
private def EvenDigits (x : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ z : ℤ, 10 * F x i - F x (i+1) = 2*z

private theorem even_width (g : Geo H) (h : Gap H x d)
    (he : EvenDigits x) : EvenDigits d := by
  obtain ⟨a,ha⟩ := frac_translate g h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.and he)
  filter_upwards [eventually_ge_atTop (N+a)] with i hi
  obtain ⟨hi',z,hz⟩ := hN (i-a) (by omega)
  have hj := (hN (i-a+1) (by omega)).1
  rw [Nat.sub_add_cancel (by omega : a ≤ i)] at hi'
  rw [show i-a+1+a=i+1 by omega] at hj
  exact ⟨z,by rwa [hi',hj]⟩

private theorem even_sum (g : Geo H) (hc : CarryOK H) (h : Gap H x d)
    (hr : RatPt x) (hn : ¬ Dy x)
    (he : ∀ᶠ i in atTop, ∃ z : ℤ,
      10 * (F x i + F d i) - (F x (i+1) + F d (i+1)) = 2*z) :
    ¬ Dy (x+d) ∧ EvenDigits (x+d) := by
  have hy : ¬ Dy (x+d) := by
    intro hy
    have hh := complementary (g.pos h.start) hn hy
    obtain ⟨i,⟨z,hz⟩,h₁,h₂⟩ :=
      (he.and (hh.and ((tendsto_add_atTop_nat 1).eventually hh))).exists
    rw [h₁,h₂] at hz
    have : 9 = 2*z := by exact_mod_cast (show (9:ℝ) = 2*z by linarith)
    omega
  refine ⟨hy,?_⟩
  have hh := no_carry g hc h hr hn
  filter_upwards [he,hh,(tendsto_add_atTop_nat 1).eventually hh] with i hi h₁ h₂
  rw [frac_add (g.pos h.finish) hy h₁,frac_add (g.pos h.finish) hy h₂]
  exact hi

/-- Equal eventual tails are impossible: adding would create an even-digit
point, and following successive gaps could never terminate. -/
theorem equal_tail_bad (g : Geo H) (hc : CarryOK H)
    (h : Gap H x d) (hr : RatPt x) (hx : ¬ Dy x)
    (he : ∀ᶠ i in atTop, F d i = F x i) : False := by
  have hs : ∀ {y v : ℝ}, Gap H y v → RatPt y → ¬ Dy y → EvenDigits y →
      ¬ Dy (y+v) ∧ EvenDigits (y+v) := by
    intro y v hg hq hn he'
    apply even_sum g hc hg hq hn
    filter_upwards [he',even_width g hg he'] with i hi hi'
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hi'
    exact ⟨a+b,by rw [Int.cast_add];linarith⟩
  have hh : ¬ Dy (x+d) ∧ EvenDigits (x+d) := by
    apply even_sum g hc h hr hx
    filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he] with i hi hi'
    rw [hi,hi']
    refine ⟨⌊x * 10^(i+1)⌋ - 10*⌊x * 10^i⌋,?_⟩
    push_cast
    unfold F
    have h0 := Int.fract_add_floor (x*10^i)
    have h1 := Int.fract_add_floor (x*10^(i+1))
    rw [pow_succ] at h1 ⊢
    linarith
  exact escape g hc hs h.finish (finish_rat g h hr) hh.1 hh.2

end Tail
end BQ

/-!
Obtaining the digit one. A gap ending at a digit greater than one has a
purely periodic start just below the digit. The fractional part after
shifting that start one place must itself give a gap width, up to scaling.
Complementary fractional tails force this new gap to end at a terminating
point, whose last digit can only be one.
-/

open Filter Topology

namespace BQ
namespace Tail

variable {H : ℝ → Prop} {x d y z v : ℝ} {a b c h p : ℕ}

private theorem integral_period (hd : Dy x) (hp : 0 < p)
    {m : ℤ} (he : x * 10^p = x + m) : ∃ n : ℕ, x = n := by
  obtain ⟨l,c,hc⟩ := hd
  have hiter : ∀ i : ℕ, ∃ r : ℤ, x * 10^(i*p) = x + r := by
    intro i
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨r,hr⟩ := ih
      refine ⟨m+r*10^p,?_⟩
      push_cast
      rw [Nat.succ_mul,pow_add,←mul_assoc,hr,add_mul,he]
      ring
  obtain ⟨r,hr⟩ := hiter l
  have hh : x = (((c:ℤ)*10^(l*p-l)-r:ℤ):ℝ) := by
    push_cast
    rw [←hc,mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp),hr]
    ring
  have hx : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ (by positivity : (0:ℝ) < 10^l)
    rw [hc]
    positivity
  rw [hh] at hx
  have hn : (0:ℤ) ≤ c*10^(l*p-l)-r := by exact_mod_cast hx
  exact ⟨_,hh.trans (by exact_mod_cast (Int.toNat_of_nonneg hn).symm)⟩

private theorem pred_digit (g : Geo H) (h1 : ¬ H 1)
    (ha : 1 < a) (hh : H a) : ∃ x d, Gap H x d ∧ x+d = a := by
  obtain ⟨t,v,ht,ht₁,ht₂⟩ := g.cover 1 one_pos h1
  have htp := g.pos ht.start
  have hp : (0:ℝ) ≤ ↑(a-1:ℕ) := by positivity
  have ha' : (a:ℝ) = ↑(a-1:ℕ) + (1:ℝ) := by exact_mod_cast (Nat.sub_add_cancel ha.le).symm
  have empty : ∀ s : ℝ, (↑(a-1:ℕ):ℝ)+t < s → s < a → ¬ H s := by
    intro s hl hu hs
    have hs' := g.suffix (s-↑(a-1:ℕ)) 0 (a-1) (by linarith)
      (by rw [pow_zero]; linarith) (by convert hs using 1; rw [pow_zero]; ring)
    linarith [ht.jump _ hs' (by linarith)]
  obtain ⟨s,hl,hu⟩ := exists_between (show (↑(a-1:ℕ):ℝ)+t < a by linarith)
  obtain ⟨x,d,hx,hlo,hhi⟩ := g.cover s (by linarith) (empty s hl hu)
  exact ⟨x,d,hx,le_antisymm (hx.jump _ hh (hlo.trans hu))
    (le_of_not_gt fun he => empty _ (hl.trans hhi) he hx.finish)⟩

private theorem pred_pure (g : Geo H) (ha : 1 < a) (hu : a < 10)
    (hg : Gap H x d) (he : x+d = a) :
    Geo.Pure x ∧ RatPt x ∧ ¬ Dy x := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hu' : (a:ℝ) ≤ 9 := by exact_mod_cast (show a ≤ 9 by omega)
  have hw := hg.wid
  have hl := g.bound hg
  rcases g.normal_alt hg (by linarith) (by linarith) with ⟨r,hr⟩ | hp
  · have hr0 : 0 < r := by
      by_contra! hn
      rw [show r = 0 by omega,pow_zero,mul_one] at hr
      linarith
    have ht : x*10^(r+r) = x + ((a:ℤ)*10^r*(10^r-1):ℤ) := by
      push_cast
      rw [pow_add]
      linear_combination (1-(10:ℝ)^r)*hr + (10:ℝ)^r*((10:ℝ)^r - 1)*he
    have htn : (0:ℤ) ≤ a*10^r*(10^r-1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    refine ⟨⟨r+r,((a:ℤ)*10^r*(10^r-1)).toNat,by omega,ht.trans ?_⟩,⟨(a:ℚ)*10^r/(10^r+1),?_⟩,?_⟩
    · congr 1
      exact_mod_cast (Int.toNat_of_nonneg htn).symm
    · push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination (10:ℝ)^r * he - hr
    · intro hd
      obtain ⟨n,hn⟩ := integral_period hd (show 0 < r+r by omega) ht
      have h1 : n < a := by exact_mod_cast (show (n:ℝ) < a by linarith)
      have h2 : a < n+1 := by exact_mod_cast (show (a:ℝ) < n+1 by linarith)
      omega
  · exact hp

private theorem complementary_shift (g : Geo H) (hg : Gap H x d) (he : x+d = a)
    (hn : ¬ Dy x) (hy : x*10 = c+y) (hv : v*10^h = y) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, 0 < F v n ∧ F v n + F v (n+j) = 1 := by
  have hs : ∀ i : ℕ, F v (i+h) = F x (i+1) := by
    intro i
    unfold F
    symm
    apply Int.fract_eq_fract.mpr
    refine ⟨(c:ℤ)*10^i,?_⟩
    push_cast
    rw [Nat.add_comm i 1, Nat.add_comm i h,pow_add,pow_add,pow_one,
      ←mul_assoc,←mul_assoc,hy,hv]
    ring
  obtain ⟨j,hj⟩ := frac_translate g hg
  have ht := complementary (g.pos hg.start) hn (show Dy (x+d) from ⟨0,a,by simpa⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hj.and ht)
  refine ⟨j,?_⟩
  filter_upwards [eventually_ge_atTop (N+h)] with i hi
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show h ≤ i by omega)
  rw [hs,Nat.add_right_comm l h j,hs,Nat.add_right_comm l j 1]
  refine ⟨frac_positive (g.pos hg.start) hn _,?_⟩
  linarith [(hN (l+1) (by omega)).1,(hN (l+1+j) (by omega)).2]

private theorem translated {k : ℤ} (he : z = c * (10:ℝ)^k + v * 10^b) :
    ∀ᶠ n : ℕ in atTop, F v (n+b) = F z n := by
  filter_upwards [eventually_ge_atTop (-k).toNat] with n hn
  have hz : (10:ℝ)^k * 10^n = 10^(k+n).toNat := by
    rw [←zpow_natCast _ n,← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
      ← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  unfold F
  symm
  apply Int.fract_eq_fract.mpr
  refine ⟨(c:ℤ)*10^(k+n).toNat,?_⟩
  push_cast
  rw [he,pow_add,←hz]
  ring

private theorem new_end (g : Geo H) (hc : CarryOK H) (hg : Gap H z v)
    (hr : RatPt z) (hf : ∀ᶠ n : ℕ in atTop, F v (n+b) = F z n)
    {j : ℕ} (hcomp : ∀ᶠ n : ℕ in atTop, 0 < F v n ∧ F v n + F v (n+j) = 1) :
    0 < b ∧ Dy (z+v) := by
  have hcomp' : ∀ᶠ n : ℕ in atTop, 0 < F z n ∧ F z n + F z (n+j) = 1 := by
    filter_upwards [hf, (tendsto_add_atTop_nat j).eventually hf,
      (tendsto_add_atTop_nat b).eventually hcomp] with n h₁ h₂ h₃
    rw [←h₁,←h₂,Nat.add_right_comm n j b]
    exact h₃
  have hn : ¬ Dy z := by
    rintro ⟨i,m,hm⟩
    obtain ⟨n,h₁,h₂⟩ := (hcomp'.and (eventually_ge_atTop i)).exists
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h₂
    apply h₁.1.ne'
    unfold F
    rw [pow_add,←mul_assoc,hm]
    exact Int.fract_eq_zero_iff.mpr ⟨(m:ℤ)*10^l,by push_cast; rfl⟩
  constructor
  · by_contra! hb
    apply equal_tail_bad g hc hg hr hn
    simpa [show b = 0 by omega] using hf
  · by_contra hnt
    have hlt := no_carry_strict g hc hg hr hn hnt
    obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (hlt.and (((tendsto_add_atTop_nat j).eventually hlt).and
      (hcomp.and hcomp'))).exists
    linarith [h₃.2,h₄.2]

private theorem last_digit {t : ℝ} {e : ℕ} (he : 0 < e) (hb : 0 < b)
    (hper : Geo.Pure x) (ha : x+d = a)
    (ht : t = c * 10^e + (10^b+1) * (1-10*d)) (hd : Dy t) :
    ∃ n : ℕ, t = n ∧ n % 10 = 1 := by
  obtain ⟨p,m,hp,hm⟩ := hper
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  let r : ℤ := ((c:ℤ)*10^i+10^j)*(10^p-1) - (10*10^j+1)*(a*(10^p-1)-m)
  have htp : t * 10^p = t + ((10*r+10^p-1:ℤ):ℝ) := by
    unfold r
    push_cast
    rw [ht,pow_succ _ i,pow_succ _ j]
    linear_combination 10*(10*(10:ℝ)^j+1)*hm - 10*(10*(10:ℝ)^j+1)*((10:ℝ)^p-1)*ha
  obtain ⟨n,hn⟩ := integral_period hd hp htp
  refine ⟨n,hn,?_⟩
  rw [hn] at htp
  have eq : (n:ℤ) * 10^p = n + (10*r+10^p-1) := by exact_mod_cast htp
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ] at eq
  ring_nf at eq
  omega

private theorem end_digit (g : Geo H) (hg : Gap H z v) (hper : Geo.Pure x)
    (ha : x+d = a) (hv : v * 10^h = 1-10*d) (hl : 1/10 < 1-10*d)
    {k : ℤ} (hf : z = c * (10:ℝ)^k + v*10^b) (hle : v*10^b ≤ (10:ℝ)^k)
    (hb : 0 < b) (hd : Dy (z+v)) : H 1 := by
  have hk : 0 < k+(h:ℤ) := by
    have h₁ : (1:ℝ) < v*10^b*10^h := by
      rw [mul_right_comm,hv]
      have h₂ : (10:ℝ) ≤ 10^b := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hb
      nlinarith
    have h₃ := h₁.trans_le (mul_le_mul_of_nonneg_right hle (by positivity))
    rw [←zpow_natCast _ h,←zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)] at h₃
    by_contra! hh
    exact h₃.not_ge (by simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 10) hh)
  let e := (k+(h:ℤ)).toNat
  have he : 0 < e := by unfold e; omega
  have hs : (z+v)*10^h = c * 10^e + (10^b+1) * (1-10*d) := by
    have he' : (10:ℝ)^e = (10:ℝ)^k*10^h := by
      unfold e
      rw [←zpow_natCast,Int.toNat_of_nonneg hk.le,
        zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),zpow_natCast]
    rw [hf,he',←hv]
    ring
  have hd' : Dy ((z+v)*10^h) := by
    obtain ⟨l,n,hn⟩ := hd
    refine ⟨l,n*10^h,?_⟩
    push_cast
    rw [mul_right_comm,hn]
  obtain ⟨n,hn,hmod⟩ := last_digit he hb hper ha hs hd'
  have hn' := (g.scale _ h).mp hg.finish
  rw [hn] at hn'
  apply g.suffix 1 1 (n/10) one_pos (by norm_num)
  have hh : (↑(n/10:ℕ):ℝ)*10^1+1 = n := by
    rw [pow_one]
    exact_mod_cast (show n/10*10+1 = n by omega)
  rwa [hh]

private theorem use_pred (g : Geo H) (hc : CarryOK H) (u : UseOK H)
    (ha : 1 < a) (hu : a < 10) (hg : Gap H x d) (he : x+d = a) : H 1 := by
  obtain ⟨hper,hr,hn⟩ := pred_pure g ha hu hg he
  let y := 1-10*d
  have hu' : (a:ℝ) ≤ 9 := by exact_mod_cast (show a ≤ 9 by omega)
  have hl : 1/10 < y := by unfold y; linarith [hg.wid,g.bound hg]
  have hy : 0 < y := by linarith
  have hy' : y < 1 := by unfold y; linarith [hg.wid]
  have hs : x*10 = ↑(a*10-1:ℕ)+y := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    unfold y
    linarith
  obtain ⟨h,hlo,hhi⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 10)).eventually (eventually_gt_atTop (y/d))).and
    (eventually_gt_atTop (0:ℕ))).exists
  have hv : y / 10^h < d := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hg.wid).mp hlo
  obtain ⟨z,hz⟩ := u hg (a*10-1) h hs hy hy' hv hhi
  obtain ⟨b,k,c,hf,hle⟩ := g.form hz
  have hrz : RatPt z := by
    obtain ⟨q,hq⟩ := hr
    refine ⟨(c:ℚ)*10^k + (1-10*((a:ℚ)-q))/10^h*10^b,?_⟩
    push_cast
    rw [hf,←hq,←he]
    unfold y
    ring
  have hv' : y/10^h * 10^h = y := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j,hj⟩ := complementary_shift g hg he hn hs hv'
  obtain ⟨hb,hd⟩ := new_end g hc hz hrz (translated hf) hj
  exact end_digit g hz hper he hv' hl hf hle hb hd

end Tail

theorem Geo.one {H : ℝ → Prop} (g : Geo H) (hc : CarryOK H) (u : UseOK H) : H 1 := by
  obtain ⟨a,ha,hu,hh⟩ := Tail.digit g hc
  by_contra h1
  have ha' : 1 < a := by
    by_contra! hn
    exact h1 (by simpa [show a = 1 by omega] using hh)
  obtain ⟨x,d,hg,he⟩ := Tail.pred_digit g h1 ha' hh
  exact h1 (Tail.use_pred g hc u ha' hu hg he)

end BQ

/-!
## Left displacements: nonterminating rational and irrational cases
-/

open Filter Topology
namespace BQ
namespace Tail
variable {H : ℝ → Prop} {x d t : ℝ} {p : ℕ}

private theorem period_mul (hp : ∀ᶠ i in atTop, F t (i+p) = F t i) (m : ℕ) :
    ∀ᶠ i in atTop, F t (i+p*m) = F t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop N] with i hi
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc,hN _ (by omega),ih]

-- A gap at 10^i-t whose scaled mesh has removed a multiple of the period
-- has exactly the same eventual decimal tail as its width.
private theorem equal_tail {a i K : ℕ} {z : ℤ}
    (hp : ∀ᶠ n in atTop, F t (n+a) = F t n)
    (he : (10:ℝ)^K * (d+t/10^a) = z) :
    ∀ᶠ n in atTop, F d n = F (10^i-t) n := by
  have he' : (10:ℝ)^K * (d*10^a+t) = (z:ℝ) * 10^a := by
    rw [←he, mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (N+K+a)] with j hj
  have hja : a ≤ j := by omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hja
  obtain ⟨l,hl⟩ := Int.fract_eq_fract.mp (hN n (by omega))
  apply Int.fract_eq_fract.mpr
  refine ⟨z * 10^a * 10^(n-K) - 10^i * 10^(n+a) + l, ?_⟩
  have hnk : (10:ℝ)^K * 10^(n-K) = 10^n := by
    rw [←pow_add,Nat.add_sub_of_le (by omega : K ≤ n)]
  push_cast
  rw [← he',mul_right_comm _ _ ((10:ℝ)^(n-K)),hnk]
  rw [pow_add] at hl ⊢
  linarith

private theorem minus_power {i : ℕ} (ht0 : 0 < t) (ht : ¬ Dy t) : ¬ Dy ((10:ℝ)^i - t) := by
  rintro ⟨k,c,hc⟩
  have hle : c ≤ 10^i * 10^k := by
    exact_mod_cast (show (c:ℝ) ≤ 10^i * 10^k by linarith [show 0 < t * 10^k by positivity])
  exact ht ⟨k,10^i * 10^k-c,by rw [Nat.cast_sub hle];push_cast;linarith⟩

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
    (he : ∀ i, (10:ℝ)^K * (d i + t/10^(a i)) = z i) :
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
        (10^K * ((⨆ i, d i) + t/10^v))) := by
      refine (((hlim.comp hf).add_const (t/10^v)).const_mul ((10:ℝ)^K)).congr'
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
      (mul_left_cancel₀ (by positivity : (10:ℝ)^K ≠ 0) (he'.trans hj''.symm)))
  have hh : Tendsto (fun i => t/(10:ℝ)^(a i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)< 10)).comp htop)
  exact int_stable (((hlim.add hh).const_mul ((10:ℝ)^K)).congr' (Eventually.of_forall he))

-- Once the mesh is constant, the deleted-digit count increases each
-- step, and its upper bound i+A forces it to hit every residue class.
private theorem hit_all {a : ℕ → ℕ} {z : ℕ → ℤ} {d : ℕ → ℝ} {A K : ℕ}
    (ht : 0 < t) (hd : StrictMono d) (hb : ∀ i, d i ≤ t)
    (ha : ∀ i, a i ≤ i+A) (he : ∀ i, (10:ℝ)^K * (d i + t/10^(a i)) = z i) :
    ∃ M, ∀ m ≥ M, ∃ i, a i = m := by
  obtain ⟨N,hN⟩ := mesh_stable hd hb he
  have ht' : ∀ i ≥ N, a i < a (i+1) := by
    intro i hi
    have h := (he i).trans ((congrArg Int.cast (hN i hi (i+1) (by omega))).trans
      (he (i+1)).symm)
    have h' := mul_left_cancel₀ (by positivity : (10:ℝ)^K ≠ 0) h
    by_contra! hn
    have hl := div_le_div_of_nonneg_left ht.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hn)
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
  exact ⟨a j, fun m hm => ⟨j+(m-a j),by rw [hg _ (by omega)];omega⟩⟩

private theorem left_mono (g : Geo H) (ht : 0 < t) {N : ℕ} {d : ℕ → ℝ}
    (hg : ∀ i, Gap H ((10:ℝ)^(N+i)-t) (d i)) :
    StrictMono d ∧ ∀ i, d i ≤ t := by
  have hb : ∀ i, d i ≤ t := by
    intro i
    have hh : H (10^(N+i)-t/10) := by
      apply (g.scale _ 1).mpr
      rw [pow_one,sub_mul,div_mul_cancel₀ _ (by norm_num : (10:ℝ) ≠ 0),
        ← pow_succ,Nat.add_assoc]
      exact (hg (i+1)).start
    linarith [(hg i).jump _ hh (by linarith)]
  refine ⟨strictMono_nat_of_lt_succ ?_,hb⟩
  intro i
  have hne : d i ≠ d (i+1) := by
    intro he
    have hgi := hg i
    rw [he] at hgi
    have hh := g.inj hgi (hg (i+1))
    have hp := pow_lt_pow_right₀ (by norm_num : (1:ℝ)< 10)
      (show N+i < N+(i+1) by omega)
    linarith
  refine lt_of_le_of_ne ?_ hne
  rcases (hb (i+1)).eq_or_lt with he | hl
  · rw [he]
    exact hb i
  have hs : H ((10:ℝ)^(N+i) - t + d (i+1)) := by
    apply g.suffix _ (N+i) 9
    · exact add_pos (g.pos (hg i).start) (hg (i+1)).wid
    · linarith
    convert (hg (i+1)).finish using 1
    rw [← Nat.add_assoc, pow_succ]
    ring
  exact le_of_add_le_add_left ((hg i).jump _ hs (lt_add_of_pos_right _ (hg (i+1)).wid))

end Tail

open Tail in
theorem Geo.k_rat {H : ℝ → Prop} (g : Geo H) (hc : CarryOK H) (t : ℝ)
    (ht : 0 < t) (hr : RatPt t) (hk : ∀ᶠ i : ℕ in atTop, H (10^i - t)) : Dy t := by
  by_contra hn
  obtain ⟨p,hp,hper⟩ := frac_period ht hr hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  have hgap : ∀ i : ℕ, ∃ d, Gap H ((10:ℝ)^(N+i)-t) d := by
    intro i
    apply g.right_gap (hN _ (by omega)) _ (minus_power ht hn)
    obtain ⟨q,hq⟩ := hr
    exact ⟨10^(N+i)-q, by push_cast;rw [hq]⟩
  choose d hg using hgap
  obtain ⟨hd,hb⟩ := left_mono g ht hg
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/d 0) (by norm_num : (1:ℝ)< 10)
  have hmesh : ∀ i : ℕ, ∃ (a : ℕ) (z : ℤ), a ≤ i+(N+K) ∧
      (10:ℝ)^K * (d i + t/10^a) = z := by
    intro i
    have hh : Gap H ((1:ℝ)*10^(N+i) + -t) (d i) := by simpa [sub_eq_add_neg] using hg i
    have hl : 1 ≤ d i * 10^K := by
      have h0 := (div_lt_iff₀ (hg 0).wid).mp hK
      linarith [mul_le_mul_of_nonneg_left (hd.monotone (Nat.zero_le i))
        (by positivity : (0:ℝ) ≤ 10^K)]
    obtain ⟨a,z,ha,hz⟩ := Zoom.on_mesh_bound g (r:=1) (b:=1) (m:=1)
      (by norm_num) hh (by linarith) hl
    exact ⟨a,z,by omega,by simpa [neg_div] using hz⟩
  choose a z ha he using hmesh
  obtain ⟨M,hM⟩ := hit_all ht hd hb ha he
  obtain ⟨i,hi⟩ := hM (p*M) (Nat.le_mul_of_pos_left _ hp)
  have hper' : ∀ᶠ n in atTop, F t (n+a i) = F t n := by
    rw [hi]
    exact period_mul hper M
  have hx : RatPt ((10:ℝ)^(N+i)-t) := by
    obtain ⟨q,hq⟩ := hr
    exact ⟨10^(N+i)-q, by push_cast; rw [hq]⟩
  exact equal_tail_bad g hc (hg i) hx (minus_power ht hn) (equal_tail hper' (he i))



namespace Tail

variable {H : ℝ → Prop} {t : ℝ} {N : ℕ}

-- If the displacement t were irrational, x₀ = 10^N − t would have
-- arbitrarily small positive tails, and every later width is a
-- decimal shift of its start. Those two facts are incompatible.
private theorem bad_suffix (g : Geo H) (ht : 0 < t) {d : ℕ → ℝ}
    (hg : ∀ i, Gap H ((10:ℝ)^(N+i)-t) (d i))
    (hir : ¬ RatPt ((10:ℝ)^N-t))
    (hall : ∃ M : ℕ, ∀ m ≥ M, ∃ i, d i * 10^m = 10^(N+i)-t) : False := by
  have h0 := hg 0
  rw [Nat.add_zero] at h0
  obtain ⟨M,hM⟩ := hall
  let x := (10:ℝ)^N-t
  have hx : 0 < x := g.pos h0.start
  obtain ⟨j,hj,hy,hy'⟩ := g.tiny_tail h0 hir M
    (div_pos (lt_min ht h0.wid) (by positivity : (0:ℝ) < 10^N))
  obtain ⟨i,hi⟩ := hM (N+j) (by omega)
  let z := Int.fract (x*10^j)
  have hz : z * 10^N < min t (d 0) := (lt_div_iff₀ (by positivity)).mp hy'
  obtain ⟨hzt,hzd⟩ := lt_min_iff.mp hz
  have hz0 : 0 < z * 10^N := mul_pos hy (by positivity)
  have hd : ((⌊x*10^j⌋₊:ℕ):ℝ) + z = x*10^j := by
    simpa [←Int.natCast_floor_eq_floor (by positivity : (0:ℝ) ≤ x*10^j)] using
      Int.floor_add_fract (x*10^j)
  have he : H (x + z * 10^N) := by
    apply g.suffix _ N ((10^i-1)*(10^(N+j)+1) + ⌊x*10^j⌋₊)
      (by linarith) (by dsimp [x] at *;linarith)
    have hs := (g.scale _ (N+j)).mp (hg i).finish
    rw [add_mul,hi] at hs
    convert hs using 1
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 10))]
    push_cast
    rw [pow_add,pow_add]
    dsimp [x] at hd ⊢
    linear_combination (10:ℝ)^N * hd
  exact (not_lt.mpr (le_of_add_le_add_left
    (h0.jump _ he (lt_add_of_pos_right _ hz0)))) hzd

private theorem left_rational (g : Geo H) (ht : 0 < t) {d : ℕ → ℝ}
    (hg : ∀ i, Gap H ((10:ℝ)^(N+i)-t) (d i)) : RatPt t := by
  by_contra h
  have hn (i : ℕ) : ¬ RatPt ((10:ℝ)^i-t) := by
    rintro ⟨q,hq⟩
    exact h ⟨10^i-q,by push_cast; linarith⟩
  obtain ⟨hd,hb⟩ := left_mono g ht hg
  choose a ha using fun i => g.prefix_alt (hg i) (.inr (hn (N+i)))
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/d 0) (by norm_num : (1:ℝ)<10)
  have hal (i : ℕ) : a i ≤ i+(N+K) := by
    have hl : 1 ≤ d i * 10^K := by
      have h0 := (div_lt_iff₀ (hg 0).wid).mp hK
      linarith [mul_le_mul_of_nonneg_left (hd.monotone (Nat.zero_le i))
        (by positivity : (0:ℝ) ≤ 10^K)]
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
    rw [show i+(N+K) = N+i+K by omega,pow_add]
    have hy : (10:ℝ)^(a i) ≤ (d i * 10^K) * 10^(a i) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hl
        (by positivity : (0:ℝ) ≤ 10^(a i))
    rw [mul_right_comm,ha] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (sub_le_self _ ht.le) (by positivity))
  have he (i : ℕ) : (10:ℝ)^K * (d i + t/10^(a i)) = ((10^(i+(N+K)-a i) : ℤ):ℝ) := by
    push_cast
    apply mul_right_cancel₀ (by positivity : (10:ℝ)^(a i) ≠ 0)
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity),ha,sub_add_cancel,
      ←pow_add,←pow_add,Nat.sub_add_cancel (hal i)]
    congr 1
    omega
  apply bad_suffix g ht hg (hn N)
  obtain ⟨M,hM⟩ := hit_all ht hd hb hal he
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨i,rfl⟩ := hM m hm
  exact ⟨i,ha i⟩

end Tail

open Tail in
theorem Geo.left_hit {H : ℝ → Prop} (g : Geo H) (hc : CarryOK H) (h1 : H 1)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ x, H x ∧ x < 1 ∧ 1 - ε < x) :
    ∃ u : ℕ, 0 < u ∧ ∀ᶠ i : ℕ in atTop, ∃ d, Gap H (10^i-u) d := by
  obtain ⟨t,ht,hg⟩ := g.left_real h1 hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  choose d hd using fun i => hN (N+i) (by omega)
  have hr := left_rational g ht hd
  have hh : ∀ᶠ i : ℕ in atTop, H (10^i-t) :=
    hg.mono (by rintro i ⟨v,hv⟩; exact hv.start)
  obtain ⟨k,u,hu⟩ := g.k_rat hc t ht hr hh
  refine ⟨u,by exact_mod_cast (show (0:ℝ) < u by rw [←hu]; positivity),?_⟩
  filter_upwards [eventually_ge_atTop (N+k)] with i hi
  obtain ⟨v,hv⟩ := hN (i-k) (by omega)
  have hgap := g.gapN hv k
  rw [sub_mul,←pow_add,Nat.sub_add_cancel (by omega : k ≤ i),hu] at hgap
  exact ⟨_,hgap⟩

end BQ

/-!
## Gap starts with the same nonzero units digit
-/

open Filter Topology

namespace BQ
namespace World

variable {w : World} {x d : ℝ}

/-- Gap starts with the same nonzero units digit are linked by
substring extraction, followed by a change of scale. -/
lemma from_digit (hw : w.Stationary) {n : ℕ} (hd : n%10 ≠ 0)
    (h : Gap w.H n d) : ∃ v, Gap w.H (n%10 : ℕ) v := by
  let y := ((n%10 : ℕ):ℝ)
  have hy : 0 < y := by dsimp [y]; exact_mod_cast Nat.pos_of_ne_zero hd
  have ht : y < 10 := by dsimp [y]; exact_mod_cast Nat.mod_lt n (by decide : 0 < 10)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (y/d) (by norm_num : 1 < (10:ℝ))
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (n/y) (by norm_num : 1 < (10:ℝ))
  have eq : (n:ℝ) = ((n/10:ℕ):ℝ) * 10^1 + y := by
    rw [pow_one,mul_comm]
    dsimp [y]
    exact_mod_cast (Nat.div_add_mod n 10).symm
  have he : (10:ℝ)^(a+b) * (y/10^a) = y * 10^b := by rw [pow_add]; field_simp
  obtain ⟨v,g,_⟩ := transfer h y 1 (n/10) a (a+b) eq hy (by simpa using ht)
    ((div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm d]; exact (div_lt_iff₀ h.wid).mp ha))
    (by rw [he,mul_comm]; exact (div_lt_iff₀ hy).mp hb)
  rw [he] at g
  have h' := (geo hw).gapD g b
  rw [mul_div_cancel_right₀ _ (by positivity)] at h'
  exact ⟨_,h'⟩

lemma to_digit (hw : w.Stationary) {m : ℕ} (h : Gap w.H (m%10:ℕ) d)
    (hm : w.H m) : ∃ v, Gap w.H m v := by
  have ht : ((m%10:ℕ):ℝ) + 1 ≤ 10 := by
    exact_mod_cast Nat.mod_lt m (by decide : 0 < 10)
  let k := m/10
  have he : (m:ℝ) = k * 10^1 + (m%10:ℕ) := by
    rw [pow_one,mul_comm]
    exact_mod_cast (Nat.div_add_mod m 10).symm
  obtain ⟨x,v,g,hx,hb⟩ := near hm (b := (m:ℝ)+min 1 d)
    (lt_add_of_pos_right _ (lt_min zero_lt_one h.wid))
  rcases hx.eq_or_lt with hr|hr
  · exact ⟨v,hr.symm ▸ g⟩
  rw [pow_one] at he
  have ha := min_le_left (1:ℝ) d
  have hd := min_le_right (1:ℝ) d
  have hu := suffix hw (x - k*10) 1 k (by linarith [h.start.1]) (by rw [pow_one]; linarith)
    (by simpa using g.start)
  have := h.jump _ hu (by linarith)
  linarith

lemma after_one (hw : w.Stationary) {b : ℕ} (h : Gap w.H 1 (1/10^b)) :
    ∃ v, Gap w.H (1+1/10^b) v := by
  have hb : 0 < b := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, pow_zero, div_one] at h
    have := (geo hw).bound h
    norm_num at this
  let m := 10^b+1
  have he : (1+1/(10:ℝ)^b)*10^b = m := by
    dsimp [m]
    push_cast
    rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  have hm : w.H m := he ▸ (scale hw _ b).mp h.finish
  have hlast : m%10 = 1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    dsimp [m]
    rw [pow_succ]
    omega
  obtain ⟨v,g⟩ := to_digit hw (d := 1/10^b) (by rw [hlast,Nat.cast_one]; exact h) hm
  have hg := (geo hw).gapD g b
  rw [←he,mul_div_cancel_right₀ _ (by positivity)] at hg
  exact ⟨_,hg⟩

end World
end BQ

/-!
## Not all sufficiently large all-nines numbers can be sums
-/

open Filter Topology

namespace BQ
namespace World

open OMA.S_oeis_a369899 (dstr)

variable {w : World} {f g i j : ℕ → ℕ} {x y d v : ℝ}

lemma power_prefix (a n : ℕ) (ha : a ≤ n) :
    (10^n - 1) / 10^a = 10^(n-a) - 1 := by
  have hn : (10:ℕ)^n = 10^(n-a) * 10^a := by rw [←pow_add,Nat.sub_add_cancel ha]
  have hh : 1 ≤ (10:ℕ)^(n-a) := by exact Nat.one_le_pow _ _ (by decide)
  have ht : 0 < (10:ℕ)^a := by positivity
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,one_mul,←hn]
    omega
  · rw [Nat.sub_add_cancel hh,←hn]
    have : 0 < (10:ℕ)^n := by positivity
    omega

lemma L.decrement (hf : w.L f x) (hg : ∀ᶠ n in w.F, g n + 1 = f n) : w.L g x := by
  have ht := hf.lim.sub (w.small 1)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hg] with n hn
  simp only [M,←hn,Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_right]

lemma mer_witness (w : World) (hall : ∀ᶠ n in atTop, MS n) :
    ∃ (i : ℕ → ℕ) (b : ℕ), w.Witness i 1 (1 / 10^b) ∧
      ∀ᶠ n in w.F, S (i n) = 10^n - 1 ∧ J (i n) = 10^(n-b) - 1 := by
  obtain ⟨b,hb⟩ := mer_large hall
  obtain ⟨i,hi⟩ := pick (w:=w) (w.large hb)
  refine ⟨i,b,⟨by norm_num,by positivity,w.unit.decrement ?_,(w.unit.takeHi b).decrement ?_⟩,hi⟩
  · filter_upwards [hi] with n hn
    change S (i n) + 1 = _
    rw [hn.1,Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]
  · filter_upwards [hi,w.big b] with n hn ht
    change J (i n) + 1 = _
    rw [hn.2,Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]
    exact (Nat.pow_div ht (by decide : 0 < 10)).symm

lemma low_slice {n a b : ℕ} (hn : b+a+1 ≤ n) :
    ((10^n - 1) + (10^(n-b) - 1)) % 10^(n-(b+a)) + 1 = (10^n-1)/10^(b+a) := by
  let k := n-(b+a)
  change _ % 10^k + 1 = _
  rw [power_prefix _ _ (by omega)]
  change _ % 10^k + 1 = 10^k - 1
  have hk : 2 ≤ (10:ℕ)^k := by
    apply le_trans (by decide : 2 ≤ (10:ℕ)^1)
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have h₁ : (10:ℕ)^n = 10^k * 10^(b+a) := by rw [←pow_add];congr 1;dsimp [k];omega
  have h₂ : (10:ℕ)^(n-b) = 10^k * 10^a := by rw [←pow_add];congr 1;dsimp [k];omega
  have he : (10^n - 1) + ((10:ℕ)^(n-b) - 1) = (10^k - 2) + 10^k * (10^(b+a) + 10^a - 1) := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one,←h₁,←h₂]
    have : (10:ℕ)^k ≤ 10^n := Nat.pow_le_pow_right (by decide) (by dsimp [k];omega)
    have : 0 < (10:ℕ)^(n-b) := by positivity
    have : 0 < (10:ℕ)^n := by positivity
    omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  omega

lemma used_equal {z : ℝ} {f g : ℕ → ℕ}
    (h : w.Witness i x d) (h' : w.Witness j y v)
    (hf : w.L f z) (hg : w.L g z) (hz : 0 < z) (hd : z < d) (hv : z < v)
    (hs : ∀ᶠ n in w.F, (dstr (f n)).IsInfix (dstr (S (i n))))
    (ht : ∀ᶠ n in w.F, (dstr (g n)).IsInfix (dstr (S (j n)))) :
    ∀ᶠ n in w.F, f n = g n := by
  obtain ⟨_,_,a,_,ha⟩ := h.used hf hz hd hs
  obtain ⟨_,_,b,_,hb⟩ := h'.used hg hz hv ht
  filter_upwards [ha,hb,a.coincident b] with n hn hm he
  rw [←hn.2,←hm.2,he]

lemma not_all (hw : w.Stationary) (hall : ∀ᶠ n in atTop, MS n) : False := by
  obtain ⟨i,b,h,hi⟩ := w.mer_witness hall
  have hd : 1 / (10:ℝ)^b < 1 := by linarith [h.bound]
  have hp : 0 < 1 / (10:ℝ)^b := by positivity
  obtain ⟨v,q⟩ := after_one hw h.gap
  obtain ⟨j,qj⟩ := witness q
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt
    ((1/10^b) / min (1/10^b) v) (by norm_num : 1 < (10:ℝ))
  let z := 1/(10:ℝ)^(b+a)
  have hz : 0 < z := by dsimp [z];positivity
  have he : 1 / (10:ℝ)^b / 10^a = z := by rw [div_div,←pow_add]
  have hl : z < min (1/10^b) v := by
    rw [←he]
    exact (div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ (lt_min hp q.wid)).mp ha)
  obtain ⟨hl₁,hl₂⟩ := lt_min_iff.mp hl
  let f := fun n => S (i n) / 10^(b+a)
  have hf : w.L f z := h.ls.takeHi (b+a)
  have hsub : ∀ᶠ n in w.F, (dstr (f n)).IsInfix (dstr (S (i n))) :=
    Eventually.of_forall fun n => bpref (s_pos (i n)) _
  have hj := qj.after h.last
  rcases w.splitU (fun n => S (j n) = S (i n+1)) with hlow|hhigh
  · let g := fun n => S (j n) % 10^(n-(b+a))
    have hg : ∀ᶠ n in w.F, g n+1 = f n := by
      filter_upwards [hlow,hi,w.big (b+a+1)] with n hn hh ht
      dsimp [f,g]
      rw [hn,s_succ,hh.1,hh.2]
      exact low_slice ht
    have hgl := hf.decrement hg
    have hsub' : ∀ᶠ n in w.F, (dstr (g n)).IsInfix (dstr (S (j n))) := by
      filter_upwards [(hgl.top hz).eventually_gt_atTop 0] with n hn
      have ht := bins (s_pos (j n)) (n-(b+a)) 0
      simp only [pow_zero,Nat.div_one] at ht
      exact ht.resolve_left hn.ne'
    obtain ⟨n,hn,ht⟩ := (hg.and (used_equal h qj hf hgl hz hl₁ hl₂ hsub hsub')).exists
    omega
  · have hy : 1 + 1/(10:ℝ)^b = (1:ℕ) * (10:ℝ)^(0:ℤ) + 1/10^b := by simp
    obtain ⟨hw,hw'⟩ := qj.ls.cut 0 1 hy hp (by simpa using hd)
    have hg := hw'.takeHi a
    rw [he] at hg
    have hsub' : ∀ᶠ n in w.F, (dstr (S (j n) % 10^(len 0 n) / 10^a)).IsInfix
        (dstr (S (j n))) := by
      filter_upwards [(hg.top hz).eventually_gt_atTop 0] with n hn
      exact (bins (s_pos (j n)) (len 0 n) a).resolve_left hn.ne'
    have heq := used_equal h qj hf hg hz hl₁ hl₂ hsub hsub'
    obtain ⟨n,hn,hm,hw₁,hi₁,hj₁,hn₁⟩ :=
      (heq.and (hhigh.and (hw.and (hi.and (hj.and (w.big (b+a))))))).exists
    have hlt := no_one (lt_of_le_of_ne hj₁ (Ne.symm hm))
    rw [s_succ, hi₁.1,hi₁.2] at hlt
    have hde := Nat.div_add_mod (S (j n)) (10^len 0 n)
    have hw₂ : S (j n) / 10^len 0 n = 1 := hw₁
    rw [hw₂,mul_one,show len 0 n = n by simp [len]] at hde
    have hle : 10^(n-b) ≤ S (j n) % 10^n := by omega
    have hdv := Nat.div_le_div_right (c:=10^a) hle
    rw [Nat.pow_div (by omega : a ≤ n-b) (by decide), Nat.sub_sub] at hdv
    change S (i n) / 10^(b+a) = S (j n) % 10^len 0 n / 10^a at hn
    rw [hi₁.1,power_prefix _ _ hn₁,show len 0 n = n by simp [len]] at hn
    have : 0 < (10:ℕ)^(n-(b+a)) := by positivity
    omega

end World
end BQ

/-!
## Limits of limits
-/

open Filter Topology
namespace BQ
namespace World

variable {w : World} {x ε : ℝ} {P : ℕ → Prop}

/- Instead of proving every limit set stationary, take a limit of its
forward or backward translates. This produces stationary sets above and
below the original one. -/

lemma all_worlds (w : World) (h : ∀ a : World, ∀ᶠ n in a.F, P n) :
    ∀ᶠ n in atTop, P n := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬ P n := by
    intro he
    exact hn (he.mono fun _ => not_not.mp)
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {n : ℕ | ¬ P n}
  have : l.NeBot := frequently_iff_neBot.mp hf
  let a : World := ⟨Ultrafilter.of l, (Ultrafilter.of_le l).trans inf_le_left, w.missed⟩
  have h' : ∀ᶠ n in a.F, ¬ P n := le_principal_iff.mp ((Ultrafilter.of_le l).trans inf_le_right)
  obtain ⟨_,hp,hnp⟩ := ((h a).and h').exists
  exact hnp hp

def Approx (x ε : ℝ) (n : ℕ) : Prop :=
  ∃ i, |(S i : ℝ)/10^n - x| < ε

def Close (w : World) (x ε : ℝ) : Prop :=
  ∃ y, w.H y ∧ |y-x| < ε

lemma approx (h : w.H x) (he : 0 < ε) : ∀ᶠ n in w.F, Approx x ε n := by
  obtain ⟨_,i,hi⟩ := h
  filter_upwards [Metric.tendsto_nhds.mp hi.lim ε he] with n hn
  exact ⟨i n, by rwa [←Real.dist_eq]⟩

lemma nearby (he : 0 < ε) (hl : ε < x) (h : ∀ᶠ n in w.F, Approx x ε n) :
    w.Close x (2*ε) := by
  obtain ⟨i,hi⟩ := pick h
  have h' : ∀ᶠ n in w.F, x-ε ≤ M (S ∘ i) n ∧ M (S ∘ i) n ≤ x+ε := by
    filter_upwards [hi] with n hn
    obtain ⟨l,r⟩ := abs_lt.mp hn
    dsimp [M]
    constructor <;> linarith
  obtain ⟨y,hf,hy⟩ := compact (f := S ∘ i) (w := w) (h'.mono fun _ => And.right)
  have hy' := ge_of_tendsto hf.lim (h'.mono fun _ => And.left)
  exact ⟨y,⟨by linarith,i,hf⟩,abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma close_iff (hx : 0 < x) : w.H x ↔ ∀ ε : ℝ, 0 < ε → w.Close x ε := by
  refine ⟨fun h ε he => ⟨x,h,by simpa⟩,fun h => ?_⟩
  by_contra hn
  obtain ⟨y,d,g,hy,hd⟩ := w.cover x hx hn
  obtain ⟨z,hz,hz'⟩ := h (min (x-y) (y+d-x)) (by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz'
  have := (abs_lt.mp h₁).1
  have := (abs_lt.mp h₂).2
  linarith [g.jump _ hz (by linarith)]

lemma approx_iff (hx : 0 < x) : w.H x ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in w.F, Approx x ε n := by
  refine ⟨fun h _ he => approx h he,fun h => (close_iff hx).mpr fun ε he => ?_⟩
  let δ := min (x/2) (ε/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have ⟨hl,hu⟩ := le_min_iff.mp (show δ ≤ min (x/2) (ε/2) from le_rfl)
  obtain ⟨y,hy,hy'⟩ := nearby (w:=w) hd (by linarith) (h δ hd)
  exact ⟨y,hy,by linarith⟩

noncomputable def collect (w : World) (f : ℕ → World) : World where
  u := Ultrafilter.bind w.u (fun i => (f i).u)
  large := by
    intro s hs
    change ∀ᶠ n in w.F.bind (fun i => (f i).F), n ∈ s
    exact eventually_bind.mpr (Eventually.of_forall fun i => (f i).large hs)
  missed := w.missed

lemma collect_ev (w : World) (f : ℕ → World) :
    (∀ᶠ n in (w.collect f).F, P n) ↔ ∀ᶠ i in w.F, ∀ᶠ n in (f i).F, P n :=
  eventually_bind

lemma collect_iff (w : World) (f : ℕ → World) (hx : 0 < x) :
    (w.collect f).H x ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.F, (f i).Close x ε := by
  rw [approx_iff hx]
  simp only [collect_ev]
  constructor
  · intro h ε he
    let δ := min (x/2) (ε/2)
    have hd : 0 < δ := by dsimp [δ]; positivity
    have ⟨hl,hu⟩ := le_min_iff.mp (show δ ≤ min (x/2) (ε/2) from le_rfl)
    filter_upwards [h δ hd] with i hi
    obtain ⟨y,hy,hy'⟩ := nearby (w:=f i) hd (by linarith) hi
    exact ⟨y,hy,by linarith⟩
  · intro h ε he
    filter_upwards [h (ε/2) (by positivity)] with i hi
    obtain ⟨y,hy,hy'⟩ := hi
    filter_upwards [approx hy (show 0 < ε/2 by positivity)] with n hn
    obtain ⟨j,hj⟩ := hn
    refine ⟨j,abs_lt.mpr ?_⟩
    obtain ⟨_,_⟩ := abs_lt.mp hj
    obtain ⟨_,_⟩ := abs_lt.mp hy'
    constructor <;> linarith

end World
end BQ

/-!
## Scale-invariant limits above and below any given limit
-/

open Filter Topology
namespace BQ
namespace World

variable {w : World} {x y d ε : ℝ}

noncomputable def advance (w : World) : World where
  u := Ultrafilter.map (fun n => n+1) w.u
  large := by
    rw [Ultrafilter.coe_map]
    exact tendsto_atTop.mpr fun n => (w.big n).mono fun i hi => show n ≤ i+1 by omega
  missed := w.missed

noncomputable def retreat (w : World) : World where
  u := Ultrafilter.map (fun n => n-1) w.u
  large := by
    rw [Ultrafilter.coe_map]
    exact tendsto_atTop.mpr fun n => (w.big (n+1)).mono fun i hi => show n ≤ i-1 by omega
  missed := w.missed

lemma approx_next (x ε : ℝ) (n : ℕ) :
    Approx x ε (n+1) ↔ Approx (x*10) (ε*10) n := by
  apply exists_congr
  intro i
  rw [pow_succ, ←div_div, ←div_lt_iff₀ (by norm_num : (0:ℝ) < 10),
    show |(S i : ℝ)/10^n - x*10|/10 = |(S i : ℝ)/10^n/10 - x| by
      simpa [sub_div] using (abs_div ((S i : ℝ)/10^n - x*10) 10).symm]

lemma advance_iff (w : World) (x : ℝ) : w.advance.H x ↔ w.H (x*10) := by
  by_cases hx : 0 < x
  · rw [approx_iff hx,approx_iff (show 0 < x*10 by positivity)]
    change (∀ ε : ℝ, 0 < ε → ∀ᶠ n in (Ultrafilter.map (fun i => i+1) w.u : Filter ℕ),
      Approx x ε n) ↔ _
    simp only [Ultrafilter.coe_map,eventually_map,approx_next]
    constructor
    · intro h ε he; simpa using h (ε/10) (by positivity)
    · intro h ε he; exact h _ (by positivity)
  · exact iff_of_false (fun h => hx h.1) (fun h => hx (by linarith [h.1]))

lemma retreat_iff (w : World) (x : ℝ) : w.retreat.H (x*10) ↔ w.H x := by
  rw [← advance_iff]
  by_cases hx : 0 < x
  · rw [approx_iff hx,approx_iff hx]
    change (∀ ε : ℝ, 0 < ε → ∀ᶠ n in
      (Ultrafilter.map (fun i => i+1) (Ultrafilter.map (fun i => i-1) w.u) : Filter ℕ),
      Approx x ε n) ↔ _
    simp only [Ultrafilter.coe_map,eventually_map]
    apply forall_congr'
    intro ε
    apply forall_congr'
    intro _
    exact eventually_congr ((w.big 1).mono fun n hn => by rw [Nat.sub_add_cancel hn])
  · exact iff_of_false (fun h => hx h.1) (fun h => hx h.1)

noncomputable def ahead (w : World) : ℕ → World
  | 0 => w
  | i+1 => (w.ahead i).advance

noncomputable def behind (w : World) : ℕ → World
  | 0 => w
  | i+1 => (w.behind i).retreat

lemma ahead_mono (w : World) {i j : ℕ} (hij : i ≤ j) (h : (w.ahead i).H x) :
    (w.ahead j).H x := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [ahead,advance_iff,mul_comm]
    exact tenfold ih

lemma behind_anti (w : World) {i j : ℕ} (hij : i ≤ j) (h : (w.behind j).H x) :
    (w.behind i).H x := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    apply ih
    rw [behind] at h
    exact (retreat_iff _ _).mp (by rw [mul_comm];exact tenfold h)

noncomputable def upper (w : World) := w.collect w.ahead
noncomputable def lower (w : World) := w.collect w.behind

lemma upper_mem (w : World) (i : ℕ) (h : (w.ahead i).H x) : w.upper.H x := by
  apply (collect_iff w w.ahead h.1).mpr
  intro ε he
  filter_upwards [w.big i] with j hj
  exact ⟨x,w.ahead_mono hj h,by simpa⟩

lemma upper_ge (h : w.H x) : w.upper.H x := w.upper_mem 0 (by rwa [ahead])

lemma upper_stationary (w : World) : w.upper.Stationary := by
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  apply (close_iff hp).mpr
  intro ε he
  obtain ⟨i,y,hy,hy'⟩ := ((collect_iff _ _ hx.1).mp hx (ε*10) (by positivity)).exists
  have h : (w.ahead (i+1)).H (y/10) := by
    rw [ahead,advance_iff,div_mul_cancel₀ _ (by norm_num)]
    exact hy
  refine ⟨_,w.upper_mem _ h,abs_lt.mpr ?_⟩
  obtain ⟨_,_⟩ := abs_lt.mp hy'
  constructor <;> linarith

lemma lower_iff (w : World) : w.lower.H x ↔ ∀ i, (w.behind i).H x := by
  constructor
  · intro hx i
    apply (close_iff hx.1).mpr
    intro ε he
    obtain ⟨j,hij,y,hy,hy'⟩ := ((w.big i).and ((collect_iff _ _ hx.1).mp hx ε he)).exists
    exact ⟨y,w.behind_anti hij hy,hy'⟩
  · intro h
    apply (collect_iff w w.behind (h 0).1).mpr
    intro ε he
    exact Eventually.of_forall fun i => ⟨x,h i,by simpa⟩

lemma lower_le (h : w.lower.H x) : w.H x := by
  simpa only [behind] using (w.lower_iff.mp h) 0

lemma lower_stationary (w : World) : w.lower.Stationary := by
  intro x hx
  apply (w.lower_iff).mpr
  intro i
  have h := (w.lower_iff.mp hx) (i+1)
  rwa [behind,retreat_iff] at h

lemma collect_stationary (w : World) (f : ℕ → World) (hf : ∀ i, (f i).Stationary) :
    (w.collect f).Stationary := by
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  apply (w.collect_iff f hp).mpr
  intro ε he
  filter_upwards [(w.collect_iff f hx.1).mp hx (ε*10) (by positivity)] with i hi
  obtain ⟨y,hy,hy'⟩ := hi
  refine ⟨y/10,hf i _ (by simpa using hy),abs_lt.mpr ?_⟩
  obtain ⟨_,_⟩ := abs_lt.mp hy'
  constructor <;> linarith

end World
end BQ

/-!
## Left accumulation in a stationary limit or a uniform gap
-/

open Filter Topology
namespace BQ
namespace World

variable {w : World} {x y d ε : ℝ}

def Approached (w : World) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x, w.H x ∧ x < 1 ∧ 1 - ε < x

def Uniform : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (w : World) (x : ℝ), w.H x → x < 1 → x ≤ t

lemma collect_interval (w : World) (f : ℕ → World) {a b : ℝ} (ha : 0 < a)
    (h : ∀ᶠ i in w.F, ∃ x, (f i).H x ∧ a ≤ x ∧ x ≤ b) :
    ∃ x, (w.collect f).H x ∧ a ≤ x ∧ x ≤ b := by
  obtain ⟨z,hz⟩ := pick h
  have hu : ↑(Ultrafilter.map z w.u) ≤ 𝓟 (Set.Icc a b) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hz.mono fun i hi => hi.2
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hu
  rw [Ultrafilter.coe_map] at ht
  have ht' : Tendsto z w.F (𝓝 x) := ht
  refine ⟨x,(w.collect_iff f (ha.trans_le hx.1)).mpr ?_,hx⟩
  intro ε he
  filter_upwards [hz,Metric.tendsto_nhds.mp ht' ε he] with i hi ht
  exact ⟨z i,hi.1,by rwa [←Real.dist_eq]⟩

-- A stationary limit containing a point just below one also contains
-- a point a prescribed order of magnitude below one.
lemma rescale_near (hw : w.Stationary) (hx : w.H x) (hl : x < 1)
    (hε : ε < 1) (hd : 1-x < ε) :
    ∃ y, w.H y ∧ 1-ε ≤ y ∧ y ≤ 1-ε/10 := by
  have hpos : 0 < 1-x := by linarith
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (ε/10/(1-x)) (by norm_num : (1:ℝ)<10)
  have h : ∃ k : ℕ, ε/10 < (1-x) * 10^k :=
    ⟨a,by rw [mul_comm]; exact (div_lt_iff₀ hpos).mp ha⟩
  let k := Nat.find h
  have h₁ : ε/10 < (1-x) * 10^k := Nat.find_spec h
  have h₂ : (1-x) * 10^k ≤ ε := by
    by_cases hk : k = 0
    · rw [hk,pow_zero,mul_one];exact hd.le
    have hh := le_of_not_gt (Nat.find_min h (show k-1 < k by omega))
    rw [show (10:ℝ)^k = 10^(k-1)*10 by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    linarith
  have h3 : 0 < 1-(1-x)*10^k := by linarith
  have h4 : 1-(1-x)*10^k < 10^0 := by rw [pow_zero]; linarith
  refine ⟨_,suffix hw _ 0 (10^k-1) h3 h4 ?_,by linarith, by linarith⟩
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast
  convert (scale hw _ k).mp hx using 1
  ring

lemma uniform_or_approached (w : World) :
    Uniform ∨ ∃ a : World, a.Stationary ∧ a.Approached := by
  by_cases h : Uniform
  · exact .inl h
  right
  unfold Uniform at h
  push Not at h
  have choice : ∀ i : ℕ, ∃ (a : World) (x : ℝ),
      a.Stationary ∧ a.H x ∧ x < 1 ∧ 1-x < 1/((i:ℝ)+2) := by
    intro i
    have hpos : 0 < 1-1/((i:ℝ)+2) := by
      have : 1/((i:ℝ)+2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    obtain ⟨a,y,hy,hl,hu⟩ := h _ hpos (by linarith [show 0 < 1/((i:ℝ)+2) by positivity])
    exact ⟨a.upper,y,a.upper_stationary,upper_ge hy,hl,by linarith⟩
  choose f x hf using choice
  have ht : Tendsto (fun i : ℕ => 1/((i:ℝ)+2)) w.F (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun i => show (i:ℝ) ≤ i+2 by linarith)
        (tendsto_natCast_atTop_atTop.mono_left w.large))
  refine ⟨w.collect f,w.collect_stationary f (fun i => (hf i).1),?_⟩
  intro ε he
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hu : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs : ∀ᶠ i in w.F, ∃ y, (f i).H y ∧ 1-δ ≤ y ∧ y ≤ 1-δ/10 := by
    filter_upwards [ht.eventually (gt_mem_nhds hd)] with i hi
    obtain ⟨ha,hx,hl,hε⟩ := hf i
    exact rescale_near ha hx hl hu (hε.trans hi)
  obtain ⟨y,hy,hl,hu⟩ := w.collect_interval f (by linarith) hs
  exact ⟨y,hy,by linarith, by linarith⟩

end World
end BQ

/-!
## A uniform gap forces the same predecessor in every limit
-/

open Filter Topology
namespace BQ
namespace World

variable {w : World} {x y d ε : ℝ}

variable {r t : ℝ} {v : World}

structure Below (w : World) (t x : ℝ) : Prop where
  gap : Gap w.H x (1-x)
  lo : x < t
  hi : t < 1

lemma below_exists (h1 : ∀ w : World, w.H 1) (hu : Uniform) :
    ∃ t, ∀ w : World, ∃ x, w.Below t x := by
  obtain ⟨r,hr,hr',hh⟩ := hu
  let t := (1+r)/2
  have ht : r < t := by dsimp [t];linarith
  have ht' : t < 1 := by dsimp [t];linarith
  refine ⟨t,fun w => ?_⟩
  obtain ⟨x,d,g,hx,hd⟩ := w.cover t (hr.trans ht) fun h => (not_le.mpr ht) (hh w t h ht')
  have hle := g.jump _ (h1 w) (hx.trans ht')
  have he : x+d = 1 := hle.eq_or_lt.resolve_right
    (fun h => (not_le.mpr (ht.trans hd)) (hh w _ g.finish h))
  exact ⟨x,by rw [show d = 1-x by linarith] at g; exact ⟨g,hx,ht'⟩⟩

-- All possible predecessors of one are rational, by the substring form
-- of their jumps. No stationarity is needed here.
lemma Below.rat (p : w.Below t x) : RatPt x := by
  obtain ⟨_,a⟩ := witness p.gap
  obtain ⟨b,k,c,he,_⟩ := a.form
  refine ⟨(c * (10:ℚ)^k + 10^b)/(1+10^b),?_⟩
  push_cast
  apply (eq_div_iff (by positivity)).mpr
  linarith

def Between (r t : ℝ) (n : ℕ) : Prop :=
  ∃ i, r < (S i : ℝ)/10^n ∧ (S i : ℝ)/10^n < t

lemma between_yes (h : w.H x) (hr : r < x) (ht : x < t) :
    ∀ᶠ n in w.F, Between r t n := by
  obtain ⟨_,i,hi⟩ := h
  filter_upwards [hi.lim.eventually (lt_mem_nhds hr),hi.lim.eventually (gt_mem_nhds ht)]
    with n hn hm
  exact ⟨i n,hn,hm⟩

lemma Below.between_no (p : w.Below t x) (hr : x < r) :
    ∀ᶠ n in w.F, ¬ Between r t n := by
  obtain ⟨i,a⟩ := witness p.gap
  have ht : t < x+(1-x) := by linarith [p.hi]
  filter_upwards [a.ls.lim.eventually (gt_mem_nhds hr),
    a.last.lim.eventually (lt_mem_nhds ht)] with n hn hm h
  obtain ⟨k,hk,hk'⟩ := h
  have h₁ : i n < k := s_mono.lt_iff_lt.mp
    ((M_lt (f:=S ∘ i) (g:=fun _ => S k) (n:=n)).mp (lt_trans hn hk))
  have h₂ : k < i n+1 := s_mono.lt_iff_lt.mp
    ((M_lt (f:=fun _ => S k) (g:=S ∘ fun n => i n+1) (n:=n)).mp (lt_trans hk' hm))
  omega

/-- Since the forward translate contains the current set, an irrational
threshold can only be crossed upwards by the predecessor in the limit.
Hence the concrete sequence eventually cannot cross that threshold down. -/
lemma between_step (w : World) (hp : ∀ a : World, ∃ x, a.Below t x) (hr : Irrational r) :
    ∀ᶠ n in atTop, Between r t n → Between r t (n+1) := by
  apply w.all_worlds
  intro a
  obtain ⟨x,p⟩ := hp a
  obtain ⟨q,hq⟩ := p.rat
  rcases lt_or_gt_of_ne (show r ≠ x from hq.symm ▸ hr.ne_rat q) with hl|hu
  · have h : a.advance.H x := by rw [advance_iff,mul_comm];exact tenfold p.gap.start
    have he := between_yes h hl p.lo
    change ∀ᶠ n in (Ultrafilter.map (fun j => j+1) a.u : Filter ℕ), Between r t n at he
    rw [Ultrafilter.coe_map,eventually_map] at he
    exact he.mono fun _ h _ => h
  · exact (p.between_no hu).mono fun _ h h' => (h h').elim

lemma Below.le (hp : ∀ a : World, ∃ x, a.Below t x) (a : w.Below t x) (b : v.Below t y) :
    x ≤ y := by
  by_contra! h
  obtain ⟨r,hr,h₁,h₂⟩ := exists_irrational_btwn h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (w.between_step hp hr)
  obtain ⟨i,hi,hit⟩ := ((w.big N).and (between_yes a.gap.start h₂ a.lo)).exists
  obtain ⟨j,hj,hno⟩ := ((v.big i).and (b.between_no h₁)).exists
  apply hno
  clear hno
  induction j,hj using Nat.le_induction with
  | base => exact hit
  | succ j hj ih => exact hN j (hi.trans hj) ih

end World
end BQ

/-!
## Extremal widths of decimal word families

This part is independent of the construction by ultrafilters. For a
family of words P*10^i-u indexed by unbounded i, pass to a subfamily
with gap lengths (P*10^i-u)/10^(i+v) for fixed v. Let W=P/10^v be
their limit. The block extension gives a transition
W ↦ (10^k-u+W)/10^r. The lemmas safe_block, grow, extremal, whole and
no_big keep it below one, realize it with nondecreasing limiting width,
pass to a fixed point, exploit the terminating-decimal constraint and
exclude the exceptional fixed point, respectively.
-/

open Filter Topology

namespace BQ

structure EndHyp (H : ℝ → Prop) : Prop where
  closed_pos : ∀ f : ℕ → ℝ, ∀ t : ℝ, 0 < t → Tendsto f atTop (𝓝 t) →
    (∀ᶠ i in atTop, H (f i)) → H t
  scale : ∀ x : ℝ, ∀ n : ℕ, H x ↔ H (x * 10^n)
  suffix : ∀ x : ℝ, ∀ k c : ℕ, 0 < x → x < 10^k → H (c * 10^k + x) → H x
  jump : ∀ n : ℕ, 0 < n → H n →
    (∃ v : ℝ, 0 < v ∧ H ((n:ℝ)+v) ∧ ∀ y : ℝ, H y → (n:ℝ) < y → (n:ℝ)+v ≤ y) →
    ∃ r : ℕ, H ((n:ℝ) + n / 10^r) ∧ ∀ y : ℝ, H y → (n:ℝ) < y → (n:ℝ) + n / 10^r ≤ y
  hit : ∃ u : ℕ, 0 < u ∧ ∀ᶠ i : ℕ in atTop, ∃ v : ℝ,
    0 < v ∧ H (10^i-u) ∧ H (10^i-u+v) ∧ ∀ y : ℝ, H y → 10^i-u < y → 10^i-u+v ≤ y
  digit : ∀ n m : ℕ, 0 < n → 0 < m → n%10 = m%10 → n%10 ≠ 0 →
    (∃ v : ℝ, 0 < v ∧ H n ∧ H ((n:ℝ)+v) ∧ ∀ y : ℝ, H y → (n:ℝ) < y → (n:ℝ)+v ≤ y) →
    H m → ∃ v : ℝ, 0 < v ∧ H ((m:ℝ)+v) ∧ ∀ y : ℝ, H y → (m:ℝ) < y → (m:ℝ)+v ≤ y
  rat : ∀ t : ℝ, 0 < t → (∃ q : ℚ, t = q) → (∀ᶠ i : ℕ in atTop, H (10^i - t)) →
    ∃ r n : ℕ, t * 10^r = n

namespace EndHyp

variable {H : ℝ → Prop} {u P i j k v : ℕ} {x d W : ℝ}

private theorem pow_top : Tendsto (fun i : ℕ => (10:ℝ)^i) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The left zoom: all sufficiently high powers can be approached at displacement t. -/
private def K (H : ℝ → Prop) (t : ℝ) : Prop :=
  ∀ j : ℕ, t < 10^j → H (10^j - t)

private theorem k_ev {t : ℝ} (ht : K H t) :
    ∀ᶠ j : ℕ in atTop, H (10^j - t) := by
  filter_upwards [pow_top.eventually (eventually_gt_atTop t)] with j hj
  exact ht j hj

private theorem shift (h : EndHyp H) {t : ℝ} (ht : 0 < t) (hj : t < 10^j)
    (hji : j ≤ i) (hp : 0 < P) (hi : H (P * 10^i - t)) : H (10^j - t) := by
  apply h.suffix _ j (P * 10^(i-j) - 1) (by linarith) (by linarith)
  have hc : 1 ≤ P * 10^(i-j) := Nat.mul_pos hp (by positivity)
  rw [Nat.cast_sub hc]
  push_cast
  have he : (10:ℝ)^i = 10^(i-j) * 10^j := by rw [← pow_add, Nat.sub_add_cancel hji]
  convert hi using 1
  rw [he]
  ring

private theorem k_frequently (h : EndHyp H) {t : ℝ} (ht : 0 < t)
    (ha : ∃ᶠ i : ℕ in atTop, H (10^i - t)) : K H t := by
  intro j hj
  obtain ⟨i,hji,hi⟩ := frequently_atTop.mp ha j
  exact h.shift ht hj hji (P := 1) (by decide) (by simpa using hi)

private theorem k_closed (h : EndHyp H) {t : ℝ} {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 t)) (hk : ∀ n, K H (f n)) : K H t := by
  intro j hj
  refine h.closed_pos _ _ (by linarith) (tendsto_const_nhds.sub hf) ?_
  filter_upwards [hf.eventually (gt_mem_nhds hj)] with n hn using hk n j hn

private def Starts (H : ℝ → Prop) (x : ℝ) : Prop :=
  ∃ v : ℝ, 0 < v ∧ H x ∧ H (x+v) ∧ ∀ y : ℝ, H y → x < y → x+v ≤ y

private def Hits (H : ℝ → Prop) (u : ℕ) : Prop :=
  ∀ᶠ i : ℕ in atTop, Starts H (10^i-u)

private def Minimal (H : ℝ → Prop) (u : ℕ) : Prop :=
  0 < u ∧ K H u ∧ Hits H u ∧ ∀ a : ℕ, 0 < a → Hits H a → u ≤ a

private theorem minimal (h : EndHyp H) : ∃ u, Minimal H u := by
  classical
  have he : ∃ u : ℕ, 0 < u ∧ Hits H u := h.hit
  obtain ⟨hu,hg⟩ := Nat.find_spec he
  have hk := h.k_frequently (t := (Nat.find he : ℝ)) (by positivity)
    (hg.frequently.mono (by rintro i ⟨v,_,hi,_⟩; exact hi))
  exact ⟨Nat.find he,hu,hk,hg,fun a ha ha' => Nat.find_min' he ⟨ha,ha'⟩⟩

private theorem last_digit (h : EndHyp H) (hu : Minimal H u) : u%10 ≠ 0 := by
  intro hz
  have hv : 0 < u/10 := by have := hu.1; omega
  have hh : Hits H (u/10) := by
    unfold Hits
    have hscale (x : ℝ) : H x ↔ H (x*10) := by simpa using h.scale x 1
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hu.2.2.1] with i hi
    obtain ⟨v,hv,hx,hy,hj⟩ := hi
    have he : ((u/10 : ℕ) : ℝ)*10 = u := by exact_mod_cast (show u/10*10=u by omega)
    have he' : ((10:ℝ)^i - (u/10 : ℕ))*10 = 10^(i+1)-u := by
      rw [sub_mul,he,pow_succ]
    refine ⟨v/10, by positivity, (hscale _).mpr ?_, (hscale _).mpr ?_, ?_⟩
    · rwa [he']
    · rwa [add_mul, he', div_mul_cancel₀ _ (by norm_num : (10:ℝ) ≠ 0)]
    · intro y hy' lt
      have := hj _ ((hscale y).mp hy') (by rw [← he']; linarith)
      rw [← he'] at this
      linarith
  have := hu.2.2.2 _ hv hh
  omega

private theorem same_digit (h : EndHyp H) (hu : Minimal H u)
    {m : ℕ} (hm : 0 < m) (hm' : (m+u)%10 = 0) (hh : H m) : Starts H m := by
  obtain ⟨i,hi,hi',hg⟩ := ((eventually_ge_atTop 1).and
    ((pow_top.eventually (eventually_gt_atTop (u:ℝ))).and hu.2.2.1)).exists
  have hn : u < 10^i := by exact_mod_cast hi'
  have he : ((10^i-u:ℕ):ℝ)=10^i-u := by rw [Nat.cast_sub hn.le]; push_cast; rfl
  rw [← he] at hg
  have hz := h.last_digit hu
  have ht : 10 ∣ (10:ℕ)^i := dvd_pow_self _ (by omega)
  obtain ⟨v,hv,hy,hj⟩ := h.digit (10^i-u) m (by omega) hm (by omega) (by omega) hg hh
  exact ⟨v,hv,hh,hy,hj⟩

private theorem no_power (h : EndHyp H) (hu : Minimal H u) (hu' : 1 < u) (r : ℕ) :
    u ≠ 10^r := by
  intro he
  have hr : r ≠ 0 := by rintro rfl; simp at he; omega
  have ht : 10 ∣ (10:ℕ)^r := dvd_pow_self _ hr
  have := h.last_digit hu
  omega

-- An actual right gap, with a specified power-of-ten ratio.
private def Gap (H : ℝ → Prop) (x : ℝ) (r : ℕ) : Prop :=
  H x ∧ H (x + x / 10^r) ∧ ∀ y : ℝ, H y → x < y → x + x / 10^r ≤ y

private theorem jump_word (h : EndHyp H) (hu : Minimal H u)
    (hi : 0 < i) (hm : u < P*10^i) (hh : H ((P:ℝ)*10^i-u)) :
    ∃ r, Gap H ((P:ℝ)*10^i-u) r := by
  have he : ((P*10^i-u : ℕ):ℝ)=P*10^i-u := by rw [Nat.cast_sub hm.le]; push_cast; rfl
  have ht : 10 ∣ P*10^i := dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') P
  rw [← he] at hh ⊢
  obtain ⟨v,hv,_,hy,hj⟩ := h.same_digit hu (m:=P*10^i-u) (by omega) (by omega) hh
  obtain ⟨r,hr⟩ := h.jump _ (by omega) hh ⟨v,hv,hy,hj⟩
  exact ⟨r,hh,hr⟩

private theorem int_word (hp : u < P) (i : ℕ) :
    0 < (P:ℝ) * 10^i - u ∧ ∃ m : ℕ, (P:ℝ) * 10^i - u = m := by
  have hpi : u < P * 10^i :=
    hp.trans_le (Nat.le_mul_of_pos_right P (by positivity))
  refine ⟨sub_pos.mpr (by exact_mod_cast hpi), P * 10^i - u, ?_⟩
  rw [Nat.cast_sub hpi.le]
  push_cast
  rfl

private theorem upper (h : EndHyp H) (hu : 0 < u) (hij : i < j)
    (hi : Gap H ((P:ℝ) * 10^i - u) v) (hj : H ((P:ℝ) * 10^j - u)) :
    ((P:ℝ) * 10^i - u) / 10^v ≤ u - (u:ℝ) / 10^(j-i) := by
  have hy : H ((P:ℝ) * 10^i - (u:ℝ) / 10^(j-i)) := by
    apply (h.scale _ (j-i)).mpr
    rw [sub_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le,
      div_mul_cancel₀ _ (by positivity)]
    exact hj
  have he : (u:ℝ) / 10^(j-i) < u :=
    div_lt_self (by positivity) (one_lt_pow₀ (by norm_num) (by omega))
  linarith [hi.2.2 _ hy (by linarith)]

private theorem width_lim (P u v : ℕ) :
    Tendsto (fun i : ℕ => ((P:ℝ) * 10^i - u) / 10^(i+v)) atTop (𝓝 ((P:ℝ) / 10^v)) := by
  have hd : Tendsto (fun i : ℕ => (u:ℝ) / 10^i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pow_top
  have ht := ((tendsto_const_nhds (x := (P:ℝ))).sub hd).div_const ((10:ℝ)^v)
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  dsimp
  rw [pow_add]
  field_simp

private theorem width_lt (h : EndHyp H) (hu : 0 < u)
    (ha : ∃ᶠ i : ℕ in atTop, H ((P:ℝ) * 10^i - u))
    (hi : Gap H ((P:ℝ) * 10^i - u) v) :
    ((P:ℝ) * 10^i - u) / 10^v < u := by
  obtain ⟨j,hij,hj⟩ := frequently_atTop'.mp ha i
  exact (h.upper hu hij hi hj).trans_lt (sub_lt_self _ (by positivity))

-- A fixed positive suffix yields a uniform lower bound on the widths.
private theorem width_lower (h : EndHyp H) (hu : Minimal H u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ P r : ℕ, u < P →
      Gap H ((P:ℝ) * 10^i - u) r → δ ≤ ((P:ℝ) * 10^i - u) / 10^r := by
  obtain ⟨j,hj⟩ := (pow_top.eventually (eventually_gt_atTop (u:ℝ))).exists
  have hm : u < 10^j := by exact_mod_cast hj
  have hp : 0 < (10:ℝ)^j - u := by linarith
  have hj0 : 0 < j := by
    by_contra! hz
    have : j = 0 := by omega
    rw [this,pow_zero] at hm
    have := hu.1
    omega
  obtain ⟨r,hr⟩ := h.jump_word hu (P:=1) hj0 (by simpa using hm)
    (by simpa using hu.2.1 _ hj)
  rw [Nat.cast_one,one_mul] at hr
  refine ⟨min 1 ((10^j - (u:ℝ)) / 10^r), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop j] with i hji P s hP hs
  let d := ((P:ℝ) * 10^i - u) / 10^s
  change _ ≤ d
  have hd : 0 < d := div_pos (int_word hP i).1 (by positivity)
  by_cases hd' : 1 ≤ d
  · exact (min_le_left _ _).trans hd'
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
  have hh : H (10^j - ((u:ℝ) - d)) := by
    apply h.shift (by linarith) (by linarith) hji (P := P) (by omega)
    rw [← sub_add]
    exact hs.2.1
  exact (min_le_right _ _).trans (by linarith [hr.2.2 _ hh (by linarith)])

-- Pick a subfamily with a fixed exponent offset r-i; only finitely many are possible.
private theorem pick (h : EndHyp H) (hu : Minimal H u) (hp : u < P)
    {A : ℕ → Prop} (ha : ∃ᶠ i in atTop, A i)
    (hh : ∀ i, A i → H ((P:ℝ) * 10^i - u)) :
    ∃ v : ℕ, (∃ᶠ i in atTop, A i ∧ Gap H ((P:ℝ) * 10^i - u) (i+v)) ∧
      (P:ℝ) / 10^v ≤ u := by
  obtain ⟨δ,hd,hl⟩ := h.width_lower hu
  obtain ⟨M,hM⟩ := (pow_top.eventually (eventually_gt_atTop ((P:ℝ)/δ))).exists
  have hM' : (P:ℝ) < 10^M * δ := (div_lt_iff₀ hd).mp hM
  have hm : ∃ᶠ i : ℕ in atTop, ∃ v ∈ Finset.range (M+1),
      A i ∧ Gap H ((P:ℝ) * 10^i - u) (i+v) := by
    refine (ha.and_eventually ((eventually_ge_atTop 1).and (hl.and
      (pow_top.eventually (eventually_gt_atTop (u:ℝ)))))).mono ?_
    rintro i ⟨hi,hi0,hlo,hpow⟩
    obtain ⟨r,hr⟩ := h.jump_word hu hi0
      (hp.trans_le (Nat.le_mul_of_pos_right P (by positivity))) (hh i hi)
    have hu0 : 0 < (u:ℝ) := by exact_mod_cast hu.1
    have hi' : i ≤ r := by
      have hb := (div_lt_iff₀ (by positivity : (0:ℝ)<10^r)).mp
        (h.width_lt hu.1 (ha.mono hh) hr)
      have h1 : (u:ℝ) + 1 ≤ P := by exact_mod_cast hp
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
      apply le_of_mul_le_mul_left _ hu0
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 10^i)]
    have hr' : r ≤ i+M := by
      have hd' := (le_div_iff₀ (by positivity : (0:ℝ)<10^r)).mp (hlo _ _ hp hr)
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
      apply le_of_mul_le_mul_left _ hd
      rw [pow_add]
      linarith [mul_lt_mul_of_pos_right hM' (by positivity : (0:ℝ) < 10^i)]
    exact ⟨r-i, Finset.mem_range.mpr (by omega), hi, by rwa [Nat.add_sub_of_le hi']⟩
  obtain ⟨v,_,hv⟩ := (frequently_exists_finset _).mp hm
  refine ⟨v,hv,?_⟩
  obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp hv
  exact le_of_tendsto ((width_lim P u v).comp hf) (Eventually.of_forall fun n =>
    (h.width_lt hu.1 (ha.mono hh) (hg n).2).le)

-- The limiting width is visible as a displacement in the left zoom.
private theorem k_width (h : EndHyp H) (hu : 0 < u) (hp : u < P)
    (ha : ∃ᶠ i : ℕ in atTop, Gap H ((P:ℝ) * 10^i - u) (i+v)) :
    K H (u - (P:ℝ) / 10^v) := by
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
  0 < W ∧ W ≤ 1 ∧ W < u ∧ ∃ P v : ℕ, u < P ∧ W = (P:ℝ) / 10^v ∧
    ∃ᶠ i : ℕ in atTop, Gap H ((P:ℝ) * 10^i - u) (i+v)

private theorem viable_k (h : EndHyp H) (hu : 0 < u) (hw : Viable H u W) :
    K H (u - W) := by
  obtain ⟨_,_,_,P,v,hp,rfl,ha⟩ := hw
  exact h.k_width hu hp ha

private theorem minimal_sub (h : EndHyp H) (hu : Minimal H u) {a : ℕ}
    (ha : 0 < a) (ha' : 10 ∣ a) (hal : a < u)
    (hk : K H ((u:ℝ)-a)) : False := by
  have he : K H (u-a : ℕ) := by rwa [Nat.cast_sub hal.le]
  have hh : Hits H (u-a) := by
    unfold Hits
    filter_upwards [eventually_ge_atTop 1,
      pow_top.eventually (eventually_gt_atTop ((u-a : ℕ):ℝ)), k_ev he] with i hi hl hh
    have hlt : u-a < 10^i := by exact_mod_cast hl
    have ht : 10 ∣ (10:ℕ)^i := dvd_pow_self _ (by omega)
    have hcast : ((10^i-(u-a) : ℕ):ℝ) = 10^i-(u-a : ℕ) := by
      rw [Nat.cast_sub hlt.le]; push_cast; rfl
    rw [← hcast] at hh ⊢
    exact h.same_digit hu (by omega) (by omega) hh
  have := hu.2.2.2 (u-a) (by omega) hh
  omega

private theorem initial (h : EndHyp H) (hu : Minimal H u) :
    ∃ W, Viable H u W := by
  obtain ⟨q,hq⟩ := (pow_top.eventually (eventually_gt_atTop (u:ℝ))).exists
  have hp : u < 10^q := by exact_mod_cast hq
  have hh : ∀ i : ℕ, H (((10^q:ℕ):ℝ) * 10^i - u) := by
    intro i
    push_cast
    rw [← pow_add]
    exact hu.2.1 _ (hq.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨v,hv,_⟩ := h.pick hu hp (A := fun _ => True)
    (Eventually.of_forall fun _ => trivial).frequently (fun i _ => hh i)
  have ha := hv.mono fun _ hi => hi.2
  let w := ((10^q:ℕ):ℝ) / 10^v
  have hb : w ≤ 9*(u:ℝ) / 10 := by
    obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp ha
    apply le_of_tendsto ((width_lim (10^q) u v).comp hf)
    refine Eventually.of_forall fun n => ?_
    have hi := h.upper hu.1 (Nat.lt_succ_self _) (hg n) (hh (f n + 1))
    rw [show (f n).succ - f n = 1 by omega, pow_one] at hi
    dsimp [Function.comp_def]
    linarith
  have hu0 : 0 < (u:ℝ) := by exact_mod_cast hu.1
  refine ⟨w, by dsimp [w]; positivity, ?_, by linarith, 10^q,v,hp,rfl,ha⟩
  by_contra! hw
  have hvq : v < q := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
    unfold w at hw
    push_cast at hw
    exact (one_lt_div (by positivity : (0:ℝ)<10^v)).mp hw
  have he : w = ((10^(q-v):ℕ):ℝ) := by
    unfold w
    push_cast
    rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hvq.le]
  have hk : K H ((u:ℝ)-w) := h.k_width hu.1 hp ha
  rw [he] at hk hb hw
  apply h.minimal_sub hu (a := 10^(q-v)) (by positivity) (dvd_pow_self _ (by omega)) _ hk
  exact_mod_cast (show ((10^(q-v):ℕ):ℝ) < u by linarith)

/-- A common block length: if the new limiting width has the form
    (10^k − u + W)/10^r it cannot have r < k. Otherwise a sequence of
    widths converges to a positive integral power, contradicting minimality. -/
private theorem safe_block (h : EndHyp H) (hu : Minimal H u) :
    ∃ k : ℕ, 2*u < 10^k ∧
      ∀ (r : ℕ) (W D : ℝ), 0 < W → W ≤ 1 → D ≤ u → K H (u-D) →
        D * 10^r = 10^k - (u:ℝ) + W → k ≤ r := by
  obtain ⟨M,hM⟩ := (pow_top.eventually (eventually_gt_atTop (2*(u:ℝ)))).exists
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
  by_contra! he
  have hi : ∃ᶠ k : ℕ in atTop, ∃ a ∈ Finset.range M, 0 < a ∧
      ∃ D : ℝ, D ≤ u ∧ K H (u-D) ∧ D ≤ 10^a ∧ 10^a - (10^a * (u:ℝ))/10^k ≤ D := by
    apply Eventually.frequently
    filter_upwards [pow_top.eventually (eventually_gt_atTop (2*(u:ℝ)))] with k hk
    obtain ⟨r,W,D,hW,hW1,hd,hkD,heD,hr⟩ := he k (by exact_mod_cast hk)
    have hx : (10:ℝ)^(k-r) * 10^r = 10^k := by rw [← pow_add, Nat.sub_add_cancel hr.le]
    have hh : (10:ℝ)^(k-r) < 2*u := by
      apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 10^r)
      linarith [mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 10^r)]
    refine ⟨k-r, Finset.mem_range.mpr
      ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)< 10)).mp (hh.trans hM)), by omega,
      D,hd,hkD,?_,?_⟩
    · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 10^r)
      linarith
    · rw [← hx, mul_div_mul_left _ _ (by positivity : (10:ℝ)^(k-r) ≠ 0)]
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 10^r)
      rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
  obtain ⟨a,_,ha⟩ := (frequently_exists_finset _).mp hi
  obtain ⟨f,hf,hg⟩ := frequently_iff_seq_forall.mp ha
  choose D hD hK hub hlo using fun n => (hg n).2
  have hlim : Tendsto D atTop (𝓝 ((10:ℝ)^a)) := by
    have ht := (tendsto_const_nhds (x := (10:ℝ)^a)).sub
      ((tendsto_const_nhds (x := (10:ℝ)^a * (u:ℝ))).div_atTop (pow_top.comp hf))
    rw [sub_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hlo hub
  have hk := h.k_closed ((tendsto_const_nhds (x := (u:ℝ))).sub hlim) hK
  have ha0 := (hg 0).1
  have hle : 10^a ≤ u := by exact_mod_cast le_of_tendsto hlim (Eventually.of_forall hD)
  have hu' : 1 < u := lt_of_lt_of_le (one_lt_pow₀ (by decide) ha0.ne') hle
  have hlt : 10^a < u := lt_of_le_of_ne hle (h.no_power hu hu' a).symm
  exact h.minimal_sub hu (a := 10^a) (by positivity) (dvd_pow_self _ ha0.ne') hlt (by simpa using hk)

variable {B : ℕ}

private theorem word_add (P B i v u : ℕ) :
    ((P + B * 10^v : ℕ):ℝ) * 10^i - u =
      (B:ℝ) * 10^(i+v) + ((P:ℝ) * 10^i - u) := by
  push_cast
  rw [pow_add]
  ring

private theorem word_small (hw : (P:ℝ) / 10^v ≤ 1) (i : ℕ) :
    (P:ℝ) * 10^i ≤ 10^(i+v) := by
  rw [pow_add, mul_comm (P:ℝ)]
  exact mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mp hw) (by positivity)

-- Append the block by scaling the right endpoint and taking a suffix.
private theorem append_word (h : EndHyp H) (hu : 0 < u) (hp : u < P)
    (hb : B + u = 10^k) (hw : (P:ℝ) / 10^v ≤ 1) (hki : k ≤ i)
    (hi : Gap H ((P:ℝ) * 10^i - u) (i+v)) :
    H (((P + B * 10^v : ℕ):ℝ) * 10^i - u) := by
  rw [word_add]
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu)
  have hb' : (B:ℝ) + u = 10^k := by exact_mod_cast hb
  have hp' : 0 < P := by omega
  have hc : 1 ≤ P * 10^(i-k) := Nat.mul_pos hp' (by positivity)
  have hx := (int_word hp i).1
  apply h.suffix _ ((i+v)+k) (P * 10^(i-k)-1) (by positivity)
  · rw [pow_add _ (i+v) k, ← hb']
    have hh := word_small hw i
    linarith [mul_le_mul_of_nonneg_right hu' (by positivity : (0:ℝ) ≤ 10^(i+v))]
  · have he := (h.scale _ (i+v)).mp hi.2.1
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at he
    rw [Nat.cast_sub hc]
    push_cast
    rw [pow_add]
    have hpow : (10:ℝ)^(i-k) * 10^k = 10^i := by rw [← pow_add, Nat.sub_add_cancel hki]
    convert he using 1
    linear_combination (P:ℝ) * 10^(i+v) * hpow + 10^(i+v) * hb'

-- The new gap cannot be shorter: otherwise its right endpoint has a suffix
-- strictly inside the old gap.
private theorem inherit_width (h : EndHyp H) (hp : u < P)
    (hw : (P:ℝ) / 10^v ≤ 1)
    (hi : Gap H ((P:ℝ) * 10^i - u) (i+v))
    (hd : 0 < d) (hdu : d < u)
    (hy : H (((P + B * 10^v : ℕ):ℝ) * 10^i - u + d)) :
    ((P:ℝ) * 10^i - u) / 10^(i+v) ≤ d := by
  have hy' : H ((P:ℝ) * 10^i - u + d) := by
    have hx := (int_word hp i).1
    apply h.suffix _ (i+v) B (by positivity) (by linarith [word_small hw i])
    rwa [word_add, add_assoc] at hy
  exact le_of_add_le_add_left (hi.2.2 _ hy' (by linarith))

private theorem grow (h : EndHyp H) (hu : Minimal H u)
    (hk : 2*u < 10^k)
    (hs : ∀ (r : ℕ) (W D : ℝ), 0 < W → W ≤ 1 → D ≤ u → K H (u-D) →
        D * 10^r = 10^k - (u:ℝ) + W → k ≤ r)
    (hw : Viable H u W) :
    ∃ (D : ℝ) (r : ℕ), Viable H u D ∧ W ≤ D ∧ k ≤ r ∧
      D * 10^r = 10^k - (u:ℝ) + W := by
  obtain ⟨hw0,hw1,hwu,P,v,hp,rfl,ha⟩ := hw
  let B := 10^k - u
  let Q := P + B * 10^v
  have hb : B + u = 10^k := by unfold B; omega
  have hb' : (B:ℝ) + u = 10^k := by exact_mod_cast hb
  have hb0 : u < B := by unfold B; omega
  have hq : u < Q := by unfold Q; omega
  have hi := ha.and_eventually (eventually_ge_atTop k)
  have hh : ∀ i : ℕ, (Gap H ((P:ℝ) * 10^i - u) (i+v) ∧ k ≤ i) →
      H ((Q:ℝ) * 10^i - u) :=
    fun _ hf => h.append_word hu.1 hp hb hw1 hf.2 hf.1
  obtain ⟨w,hw,hle⟩ := h.pick hu hq hi hh
  have hg := hw.mono fun _ ht => ht.2
  let D := (Q:ℝ) / 10^w
  have hD : 0 < D := by
    dsimp [D]
    exact div_pos (by exact_mod_cast (hu.1.trans hq)) (by positivity)
  have he : D * 10^w = (B:ℝ) * 10^v + P := by
    rw [show D = (Q:ℝ) / 10^w from rfl, div_mul_cancel₀ _ (by positivity)]
    unfold Q
    push_cast
    ring
  have hvw : v ≤ w := by
    by_contra! hn
    have ht := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 10) hn
    have hbu : (u:ℝ) < B := by exact_mod_cast hb0
    have := mul_lt_mul_of_pos_left ht hD
    have hdb : D < B := hle.trans_lt hbu
    linarith [mul_lt_mul_of_pos_right hdb (by positivity : (0:ℝ) < 10^v),
      (by positivity : (0:ℝ) ≤ P)]
  have hrel : D * 10^(w-v) = 10^k - (u:ℝ) + (P:ℝ) / 10^v := by
    apply mul_right_cancel₀ (by positivity : (10:ℝ)^v ≠ 0)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hvw, he, add_mul, div_mul_cancel₀ _ (by positivity),
      ← hb', add_sub_cancel_right]
  have hr := hs _ _ D hw0 hw1 hle (h.k_width hu.1 hq hg) hrel
  have hd : D < 1 := by
    have h1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 10^(w-v))
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hr]
  refine ⟨D,w-v,⟨hD,hd.le,hd.trans_le (by exact_mod_cast (show 1 ≤ u from hu.1)),Q,w,hq,rfl,hg⟩,?_,hr,hrel⟩
  obtain ⟨f,hf,hf'⟩ := frequently_iff_seq_forall.mp hw
  apply le_of_tendsto_of_tendsto ((width_lim P u v).comp hf) ((width_lim Q u w).comp hf)
  refine Eventually.of_forall fun n => ?_
  have hd' := h.width_lt hu.1 (hi.mono hh) (hf' n).2
  exact h.inherit_width (B:=B) hp hw1 (hf' n).1.1
    (div_pos (int_word hq (f n)).1 (by positivity)) hd' (hf' n).2.2.1

-- At the supremum of the limiting widths the block transition has a fixed
-- point: extract a constant exponent along a subsequence approaching the supremum.
private theorem extremal (h : EndHyp H) (hu : Minimal H u) :
    ∃ (a : ℝ) (k r : ℕ), 0 < a ∧ a ≤ 1 ∧ 0 < k ∧ k ≤ r ∧ u < 10^k ∧
      a * 10^r = 10^k - (u:ℝ) + a ∧ K H (u-a) ∧
      ∀ b : ℝ, b < a → ∃ W : ℝ, Viable H u W ∧ b < W := by
  obtain ⟨k,hk,hs⟩ := h.safe_block hu
  have hu0 := hu.1
  let T := {W : ℝ | Viable H u W}
  have hn : T.Nonempty := h.initial hu
  have ht : ∀ y ∈ T, y ≤ (1:ℝ) := fun _ hy => hy.2.1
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
    (((10:ℝ)^k + 1)/f 0))).exists
  have hM' : (10:ℝ)^k + 1 < 10^M * f 0 := (div_lt_iff₀ hf0).mp hM
  have hfin : ∃ᶠ i in atTop, ∃ d ∈ Finset.range M, r i = d := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro i
    refine ⟨r i, Finset.mem_range.mpr ?_, rfl⟩
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
    apply lt_of_mul_lt_mul_right _ hf0.le
    have hfi := (hmo (Nat.zero_le i)).trans (hfg i)
    linarith [mul_le_mul_of_nonneg_right hfi (by positivity : (0:ℝ) ≤ 10^(r i)),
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
  · apply tendsto_nhds_unique ((hgl.comp hj).mul_const ((10:ℝ)^d))
    refine ((tendsto_const_nhds (x := (10:ℝ)^k - u)).add (hf.comp hj)).congr'
      (Eventually.of_forall fun n => ?_)
    change (10:ℝ)^k - u + f (j n) = g (j n) * 10^d
    rw [← hjd n, he]
  · intro b hb'
    obtain ⟨i,hi⟩ := (hf.eventually (lt_mem_nhds hb')).exists
    exact ⟨f i,hfa i,hi⟩

-- The fixed-point denominator is coprime to ten, while the rational left displacement
-- is a terminating decimal. Thus the only possible positive extremal width ≤ 1 is 1.
private theorem whole (h : EndHyp H) (hu : Minimal H u) {a : ℝ} {r : ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hk : 0 < k) (hkr : k ≤ r) (huk : u < 10^k)
    (he : a * 10^r = 10^k - (u:ℝ) + a) (hK : K H (u-a)) :
    a = 1 ∧ u = 1 := by
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu.1)
  have hrr : 1 < (10:ℕ)^r := one_lt_pow₀ (by decide) (hk.trans_le hkr).ne'
  suffices ha' : a = 1 by
    rw [ha'] at he
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hkr
    exact ⟨ha',by exact_mod_cast (show (u:ℝ) = 1 by linarith)⟩
  by_contra! hne
  have halt := lt_of_le_of_ne ha1 hne
  have hq : ∃ q : ℚ, (u:ℝ)-a = q := by
    refine ⟨(u:ℚ) - (10^k - (u:ℚ))/(10^r-1), ?_⟩
    push_cast
    congr 1
    have hr : (1:ℝ) < 10^r := by exact_mod_cast hrr
    rw [eq_div_iff (by linarith : (10:ℝ)^r - 1 ≠ 0)]
    linarith
  obtain ⟨b,m,hm⟩ := h.rat _ (by linarith : 0 < (u:ℝ)-a) hq (k_ev hK)
  let n := u * 10^b - m
  have hb : 0 < (10:ℝ)^b := by positivity
  have hn : a * 10^b = (n:ℝ) := by
    have hle : m ≤ u * 10^b := by
      exact_mod_cast (show (m:ℝ) ≤ (u:ℝ) * 10^b by linarith [mul_pos ha hb])
    unfold n
    rw [Nat.cast_sub hle]
    push_cast
    linarith
  have hn0 : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by rw [← hn]; positivity)
  have hnb : n < 10^b := by
    exact_mod_cast (show (n:ℝ) < 10^b by rw [← hn]; exact mul_lt_of_lt_one_left hb halt)
  have hm' : n * (10^r - 1) = (10^k - u) * 10^b := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrr.le, Nat.cast_sub huk.le]
    push_cast
    rw [← hn]
    linear_combination (10:ℝ)^b * he
  have hc : Nat.Coprime (10^b) (10^r - 1) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.of_dvd_left (dvd_pow_self _ (hk.trans_le hkr).ne')
    rw [Nat.coprime_self_sub_right hrr.le]
    exact Nat.coprime_one_right _
  have hd : 10^b ∣ n := hc.dvd_of_dvd_mul_right
    (by rw [hm']; exact dvd_mul_left _ _)
  exact (not_le.mpr hnb) (Nat.le_of_dvd hn0 hd)

-- In the exceptional case u = 1, a width above one half determines
-- the next exponent pointwise, without needing to pass to any subfamily.
private theorem next_ratio {r s : ℕ} (hx : 0 < x) (hx' : x < 10^r)
    (hd : 1 / 2 < d) (hd' : d < 1) (he : d * 10^s = 9*10^r + x) :
    s = r+1 ∧ d = (9 + x / 10^r) / 10 := by
  have h1 : r < s := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
    linarith [show (0:ℝ) < 10^r by positivity, mul_lt_of_lt_one_left (by positivity : (0:ℝ) < 10^s) hd']
  have h2 : s < r+2 := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 10)).mp
    rw [pow_add]
    linarith [mul_lt_mul_of_pos_right hd (by positivity : (0:ℝ) < 10^s)]
  have hs : s = r+1 := by omega
  refine ⟨hs, ?_⟩
  rw [hs, pow_succ] at he
  field_simp
  linarith

private def Big (H : ℝ → Prop) (A : ℕ → Prop) (m P v : ℕ) : Prop :=
  1 < P ∧ (P:ℝ) / 10^v < 1 ∧ ∀ i, A i →
    Gap H ((P:ℝ) * 10^i - (1:ℕ)) (i+v) ∧
    1/2 < ((P:ℝ) * 10^i - (1:ℕ)) / 10^(i+v) ∧
    1 - 1/10^m < ((P:ℝ) * 10^i - (1:ℕ)) / 10^(i+v)

private theorem big_next (h : EndHyp H) (hu : Minimal H 1) {A : ℕ → Prop} {m : ℕ}
    (ha : ∃ᶠ i in atTop, A i) (ha1 : ∀ i, A i → 1 ≤ i) (hbig : Big H A m P v) :
    Big H A (m+1) (P + 9 * 10^v) (v+1) := by
  obtain ⟨hp,hv,hb⟩ := hbig
  let Q := P + 9 * 10^v
  have hq : 1 < Q := by dsimp [Q]; omega
  have hh : ∀ i, A i → H ((Q:ℝ) * 10^i - (1:ℕ)) :=
    fun i hi => h.append_word (by decide) hp (k:=1) (B:=9) (by decide)
      hv.le (ha1 i hi) (hb i hi).1
  refine ⟨hq, ?_, ?_⟩
  · have := (div_lt_one (by positivity : (0:ℝ)<10^v)).mp hv
    push_cast
    apply (div_lt_one (by positivity)).mpr
    rw [pow_succ]
    linarith
  intro i hi
  obtain ⟨hg,hhalf,hwidth⟩ := hb i hi
  obtain ⟨s,hs⟩ := h.jump_word hu (ha1 i hi) (hq.trans_le (Nat.le_mul_of_pos_right Q (by positivity))) (hh i hi)
  let d := ((Q:ℝ) * 10^i - (1:ℕ)) / 10^s
  have hd : d < (1:ℕ) := h.width_lt (by decide) (ha.mono hh) hs
  have hhalf' : (1:ℝ)/2 < d := hhalf.trans_le (h.inherit_width (B:=9) hp hv.le hg
    (div_pos (int_word hq i).1 (by positivity)) hd hs.2.1)
  have he : d * 10^s = 9*10^(i+v) + ((P:ℝ) * 10^i - (1:ℕ)) := by
    unfold d Q
    rw [div_mul_cancel₀ _ (by positivity), word_add, Nat.cast_ofNat]
  obtain ⟨hr,hd'⟩ := next_ratio (int_word hp i).1
    ((sub_lt_self _ (by norm_num : (0:ℝ)<(1:ℕ))).trans_le (word_small hv.le i))
      hhalf' (by simpa using hd) he
  rw [← Nat.add_assoc, ← hr]
  refine ⟨hs, hhalf', ?_⟩
  change 1 - (1:ℝ)/10^(m+1) < d
  rw [pow_succ, ← div_div]
  linarith

private theorem no_big (h : EndHyp H) (hu : Minimal H 1) (hw : Viable H 1 W) (hh : 1/2 < W) : False := by
  obtain ⟨_,_,hv,P,v,hp,rfl,hg⟩ := hw
  rw [Nat.cast_one] at hv
  let A (i : ℕ) := 1 ≤ i ∧ Gap H ((P:ℝ) * 10^i - (1:ℕ)) (i+v) ∧
    (1:ℝ)/2 < ((P:ℝ) * 10^i - (1:ℕ)) / 10^(i+v)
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
      exact ⟨_,_,h.big_next hu ha (fun _ hi => hi.1) hw⟩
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
  exact h.no_big hu hW hh

end BQ

/-!
## Excluding a uniform gap and finishing the proof
-/

open Filter Topology
namespace BQ
namespace World

variable {w : World} {x y d ε : ℝ}

variable {t : ℝ}

lemma Below.nonterm (hw : w.Stationary) (p : w.Below t x) : ¬ Dy x := by
  intro hx
  obtain ⟨r,hr⟩ := (geo hw).highDigits p.gap hx
  obtain ⟨k,c,hc⟩ := hx
  have hr' : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at hr
    linarith [(geo hw).bound p.gap,p.gap.wid]
  have hi : ((10:ℝ)^r+1)*x = 10^r := by linarith
  have hi' : ((10:ℝ)^r + 1) * c = 10^(r+k) := by rw [←hc,←mul_assoc,hi,pow_add]
  have hi'' : (10^r + 1 : ℕ) ∣ 10^(r+k) := ⟨c, by exact_mod_cast hi'.symm⟩
  have ho : Nat.Coprime 10 (10^r + 1) := by
    apply Nat.Coprime.of_dvd_left (dvd_pow_self _ hr'.ne')
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have := (ho.symm.pow_right (r+k)).eq_one_of_dvd hi''
  have : 0 < (10:ℕ)^r := by positivity
  omega

lemma Below.pre_nines (p : w.Below t x) (hn : ¬ Dy x) : ∀ᶠ n in w.F, MS n := by
  obtain ⟨i,h⟩ := witness p.gap
  filter_upwards [h.exact_sum p.rat hn,h.exact_step p.rat hn] with n hs ha
  have hl : (S (i n+1) : ℝ) < 10^n := by rw [s_succ,Nat.cast_add]; linarith
  have hu : (10:ℝ)^n < (S (i n+1) : ℝ) + 2 := by rw [s_succ,Nat.cast_add]; linarith
  have h₁ : S (i n+1) < 10^n := by exact_mod_cast hl
  have h₂ : 10^n < S (i n+1)+2 := by exact_mod_cast hu
  exact ⟨i n+1,by omega⟩

lemma no_uniform (w : World) (h1 : ∀ a : World, a.Stationary → a.H 1)
    (hu : Uniform) : False := by
  have h : ∀ a : World, a.H 1 := fun a => lower_le (h1 _ a.lower_stationary)
  obtain ⟨t,hp⟩ := below_exists h hu
  obtain ⟨x,p⟩ := hp w.upper
  apply not_all w.upper_stationary
  apply w.all_worlds
  intro a
  obtain ⟨y,q⟩ := hp a
  have hy : y = x := le_antisymm (q.le hp p) (p.le hp q)
  subst y
  exact q.pre_nines (p.nonterm w.upper_stationary)

lemma endgame (hw : w.Stationary) (h1 : w.H 1) (ha : w.Approached) : False := by
  obtain ⟨u,hu,hh⟩ := (geo hw).left_hit (carry hw) h1 ha
  refine end_false (H := w.H)
    ⟨w.closed_pos,scale hw,suffix hw,?_,⟨u,hu,?_⟩,?_,(geo hw).k_rat (carry hw)⟩
  · rintro n _ hn ⟨v,hv,hf,hj⟩
    have g : Gap w.H n v := ⟨hn,hv,hf,hj⟩
    obtain ⟨a,ha⟩ := (geo hw).highDigits g ⟨0,n,by simp⟩
    have he : (n:ℝ) / 10^a = v := (div_eq_iff (by positivity)).mpr ha.symm
    refine ⟨a,?_⟩
    rw [he]
    exact ⟨g.finish,g.jump⟩
  · filter_upwards [hh] with i hi
    obtain ⟨v,g⟩ := hi
    exact ⟨v,g.wid,g.start,g.finish,g.jump⟩
  · rintro n m _ _ he hd ⟨v,hv,hn,hf,hj⟩ hm
    obtain ⟨a,g⟩ := from_digit hw hd (d:=v) ⟨hn,hv,hf,hj⟩
    rw [he] at g
    obtain ⟨b,g'⟩ := to_digit hw g hm
    exact ⟨b,g'.wid,g'.finish,g'.jump⟩

lemma impossible (w : World) (h1 : ∀ a : World, a.Stationary → a.H 1) : False := by
  rcases w.uniform_or_approached with hu|⟨a,ha,hl⟩
  · exact w.no_uniform h1 hu
  · exact endgame ha (h1 a ha) hl

end World
end BQ

theorem OMA.solution : type_of% @OMA.S_oeis_a369899.main := by
  by_contra h
  let w : BQ.World := ⟨Ultrafilter.of Filter.atTop,Ultrafilter.of_le _,BQ.miss h⟩
  exact w.impossible (fun a ha =>
    (BQ.World.geo ha).one (BQ.World.carry ha) a.useOK)
