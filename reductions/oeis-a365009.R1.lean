import OMAStatements.S_oeis_a365009

-- OEIS A365009. Density of decimal concatenations of semiprimes.
-- Credit: @Cameron-Lyons
-- Original statement formalized by @max-otc.

/- The four open steps concern single semiprimes and their digit distribution.
   No hypothesis assumes the density of parsable words. The key combinatorial
   step is to charge a shortest successful extension to one of three finite
   sums. No independence of overlapping cuts is used.

   Guide: defect_bound proves finite mass of failed first cuts.
   neutral_iff and code_neutral give cancellation. eligible_neutral uses
   explicit small certificates. shortest_cross and charge_cost lead to
   word_limit. stratum_loss gives the two-piece transfer on each length.
   density_from_words handles the denominator and the limiting quantifiers.
-/

namespace OMA.R_oeis_a365009_R1

open Finset Filter
open OMA.S_oeis_a365009

/- Words are in reading order. Mass means 10 raised to minus the length.
   All bounds on infinite families are phrased in terms of finite subsums. -/

/-- Forward waiting. There is a complete, uniquely decodable first-block
    dictionary with finite mean length. For q = 0 restrict to unit endings.
    For a prescribed semiprime q require the dictionary to contain its word.
    Suggested construction: first eligible semiprime initial segment followed
    by a nonzero digit, waiting at least the length of the requested word. -/
def H1 : Prop :=
  ∀ q : ℕ, q = 0 ∨ IsSemiprime q → ∃ C : List ℕ → Prop,
    (∀ u, C u → ∃ r, IsSemiprime r ∧ u = (Nat.digits 10 r).reverse) ∧
    (q = 0 → ∀ u, C u → u.reverse.headD 0 ∈ [1,3,7,9]) ∧
    (IsSemiprime q → C (Nat.digits 10 q).reverse) ∧
    (∀ u, C u → ∀ v, C v → ∀ a b : List ℕ, (a = [] ∨ a.headD 0 ≠ 0) →
      (b = [] ∨ b.headD 0 ≠ 0) → u ++ a = v ++ b → u = v) ∧
    (∀ δ : ℝ, 0 < δ → ∃ F : Finset (List ℕ), (∀ u ∈ F, C u) ∧
      1 - δ ≤ ∑ u ∈ F, (1/10 : ℝ)^u.length) ∧
    (∃ M : ℝ, ∀ F : Finset (List ℕ), (∀ u ∈ F, C u) →
      ∑ u ∈ F, (u.length : ℝ) * (1/10 : ℝ)^u.length ≤ M)

/-- Backward availability. An absolute positive fraction of long random
    extensions have a semiprime terminal segment strictly longer than w.
    Only the threshold length is allowed to depend on w. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ w : List ℕ, (∀ d ∈ w, d < 10) → w.headD 0 ≠ 0 →
    w.reverse.headD 0 ∈ [1,3,7,9] → ∀ᶠ L : ℕ in atTop, ∃ X : Finset (List ℕ),
      (∀ x ∈ X, x.length = L ∧ (∀ d ∈ x, d < 10) ∧
        ∃ a y r, x = a ++ y ∧ y ≠ [] ∧ IsSemiprime r ∧
          y ++ w = (Nat.digits 10 r).reverse) ∧
      c ≤ ∑ x ∈ X, (1/10 : ℝ)^x.length

/-- Restricted extension. One can prepend odd three-digit blocks to make a
    given decimal word ending in a unit into a single semiprime. -/
def H3 : Prop :=
  ∀ w : List ℕ, (∀ d ∈ w, d < 10) → w.headD 0 ≠ 0 →
    w.reverse.headD 0 ∈ [1,3,7,9] →
    ∃ l : List (List ℕ), (∀ u ∈ l, ∃ a b d : ℕ,
      u = [a,b,d] ∧ a ≠ 0 ∧ a < 10 ∧ b < 10 ∧ d ∈ [1,3,5,7,9]) ∧
      ∃ r, IsSemiprime r ∧ l.flatten ++ w = (Nat.digits 10 r).reverse

/-- Upper sieve for the two ends of semiprimes. After losing at most an
    arbitrarily small proportion one may keep only long words with unit last
    digit. On every remaining length stratum the first or last m digits have
    bounded density relative to uniform digits whenever 3m ≤ 2h.
    The bound is uniform in the minimum length D. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ∀ᶠ n : ℕ in atTop,
    0 < semiprimeCount n ∧ ∃ G : Finset ℕ,
      (∀ r ∈ G, r ≤ n ∧ IsSemiprime r ∧ D ≤ (Nat.digits 10 r).length ∧
        (Nat.digits 10 r).headD 0 ∈ [1,3,7,9]) ∧
      (1-ε) * (semiprimeCount n : ℝ) ≤ G.card ∧
      ∀ h m : ℕ, 3*m ≤ 2*h → ∀ S : Finset (List ℕ), (∀ w ∈ S, w.length = m) →
        let T := G.filter (fun r => (Nat.digits 10 r).length = h)
        let B := C * (∑ w ∈ S, (1/10 : ℝ)^w.length) * (T.card : ℝ)
        ((T.filter (fun r => (Nat.digits 10 r).reverse.take m ∈ S)).card : ℝ) ≤ B ∧
        ((T.filter (fun r => (Nat.digits 10 r).reverse.drop (h-m) ∈ S)).card : ℝ) ≤ B

variable {f : List ℕ → ℝ} {W B : ℕ → Finset (List ℕ)}
    {N P C A D : List ℕ → Prop}

/- All masses below are unconditioned. Within a decimal level the whole space
   has mass one. We use finite sets throughout, even for summability. -/

lemma cover_mass {α β : Type} [DecidableEq α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (S : Finset α) (I : Finset β) (T : β → Finset α) (b : β → ℝ)
    (cov : ∀ a ∈ S, ∃ i ∈ I, a ∈ T i)
    (cost : ∀ i ∈ I, ∑ a ∈ T i, f a ≤ b i) :
    ∑ a ∈ S, f a ≤ ∑ i ∈ I, b i := by
  classical
  calc
    _ ≤ ∑ a ∈ S, ∑ i ∈ I, if a ∈ T i then f a else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨i, hi, hai⟩ := cov a ha
      exact le_trans (le_of_eq (if_pos hai).symm)
        (single_le_sum (f := fun j => if a ∈ T j then f a else 0)
          (fun _ _ => by split <;> simp [hf]) hi)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
        (fun a _ _ => hf a)).trans (cost i hi)

lemma mass_two {α : Type} [DecidableEq α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {S T U : Finset α} (h : ∀ a ∈ S, a ∈ T ∨ a ∈ U) :
    ∑ a ∈ S, f a ≤ (∑ a ∈ T, f a) + ∑ a ∈ U, f a := by
  have hs : S ⊆ T ∪ U := fun a ha => mem_union.mpr (h a ha)
  have h1 := sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hf a)
  have h2 : 0 ≤ ∑ a ∈ T ∩ U, f a := sum_nonneg fun a _ => hf a
  rw [← sum_union_inter]
  exact le_add_of_le_of_nonneg h1 h2

lemma max_len (S : Finset (List ℕ)) : ∃ n, ∀ w ∈ S, w.length ≤ n :=
  ⟨S.sup List.length, fun _ hw => Finset.le_sup hw⟩

/-- A uniform bound for all finite subsums gives a tail estimate in length. -/
lemma mass_tail {S : List ℕ → Prop} {g : List ℕ → ℝ}
    (h : ∃ M : ℝ, ∀ s : Finset (List ℕ), (∀ w ∈ s, S w) → ∑ w ∈ s, g w ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ s : Finset (List ℕ), (∀ w ∈ s, S w ∧ K < w.length) →
      ∑ w ∈ s, g w ≤ δ := by
  obtain ⟨M,hM⟩ := h
  let E := {r : ℝ | ∃ s : Finset (List ℕ), (∀ w ∈ s, S w) ∧ r = ∑ w ∈ s, g w}
  have hm : BddAbove E := ⟨M, by
    rintro _ ⟨s, hs, rfl⟩
    exact hM s hs⟩
  have he : E.Nonempty := ⟨0, ∅, by simp⟩
  obtain ⟨_,⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup he (sub_lt_self (sSup E) hδ)
  obtain ⟨K, hK⟩ := max_len s
  refine ⟨K, fun t ht => ?_⟩
  have hd : Disjoint s t :=
    disjoint_left.mpr fun w hw hv => (not_lt.mpr (hK w hw)) (ht w hv).2
  have hl : ∑ w ∈ s ∪ t, g w ≤ sSup E := by
    apply le_csSup hm
    refine ⟨s ∪ t, fun w hw => ?_, rfl⟩
    exact (mem_union.mp hw).elim (hs w) (fun hv => (ht w hv).1)
  rw [sum_union hd] at hl
  linarith

variable {f : List ℕ → ℝ} {W : ℕ → Finset (List ℕ)}

lemma decimal_levels :
    ∃ W : ℕ → Finset (List ℕ), (∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10) ∧
      ∀ n, ∑ w ∈ W n, (1/10 : ℝ)^w.length = 1 := by
  have h : ∀ n : ℕ, ∃ S : Finset (List ℕ),
      (∀ w, w ∈ S ↔ w.length = n ∧ ∀ d ∈ w, d < 10) ∧
      ∑ w ∈ S, (1/10 : ℝ)^w.length = 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨{[]}, fun w => ?_, by simp⟩
      cases w <;> simp
    | succ n ih =>
      obtain ⟨S, hS, hm⟩ := ih
      refine ⟨((range 10) ×ˢ S).image (fun x => x.1 :: x.2), ?_, ?_⟩
      · intro w
        cases w with
        | nil => simp
        | cons a l =>
          simp only [mem_image, Prod.exists, mem_product, mem_range, hS, List.cons.injEq,
            List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
          grind
      · rw [sum_image (by
          rintro ⟨a,l⟩ _ ⟨b,t⟩ _ he
          simpa using he), sum_product]
        simp only [List.length_cons, pow_succ, ← sum_mul, hm]
        norm_num
  choose W hW hM using h
  exact ⟨W,hW,hM⟩

lemma wt_pos (hf : ∀ w, f w = (1/10 : ℝ)^w.length) (w) : 0 < f w := by
  rw [hf]
  positivity

lemma wt_app (hf : ∀ w, f w = (1/10 : ℝ)^w.length) (u v) :
    f (u ++ v) = f u * f v := by
  simp only [hf, List.length_append, pow_add]

lemma cat_mass (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (s t : Finset (List ℕ))
    (hi : ∀ u ∈ s, ∀ v ∈ s, ∀ a ∈ t, ∀ b ∈ t, u ++ a = v ++ b → u = v) :
    ∑ w ∈ (s ×ˢ t).image (fun e => e.1 ++ e.2), f w =
      (∑ u ∈ s, f u) * ∑ v ∈ t, f v := by
  rw [sum_image, sum_product]
  · simp only [wt_app hf, ← mul_sum, ← sum_mul]
  · rintro ⟨u,a⟩ hx ⟨v,b⟩ hy he
    obtain ⟨hu, ha⟩ := mem_product.mp hx
    obtain ⟨hv, hb⟩ := mem_product.mp hy
    have h := hi u hu v hv a ha b hb he
    subst v
    exact Prod.ext rfl (List.append_cancel_left he)

lemma left_mass (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (u : List ℕ) (s : Finset (List ℕ)) :
    ∑ w ∈ s.image (fun z => u ++ z), f w = f u * ∑ z ∈ s, f z := by
  rw [sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
  simp only [wt_app hf, mul_sum]

/-- A strip of j levels costs at most j, even if one end is truncated. -/
lemma end_strip (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (T : Finset (List ℕ)) (H j : ℕ)
    (hT : ∀ z ∈ T, z.length ≤ H ∧ (∀ d ∈ z, d < 10) ∧ H < j + z.length) :
    ∑ z ∈ T, f z ≤ j := by
  have hc := cover_mass (fun z => (wt_pos hf z).le) T (range j)
    (fun i => W (H-i)) (fun _ => 1) (by
      intro z hz
      obtain ⟨h,hd,hu⟩ := hT z hz
      exact ⟨H-z.length, mem_range.mpr (by omega), (hW _ _).mpr ⟨by omega, hd⟩⟩)
    (fun _ _ => (hM _).le)
  simpa using hc

/-- Take only products fitting through level H. For each initial word, at most
    its length in levels can be lost from the second factor. -/
lemma code_products (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (F T : Finset (List ℕ)) (H : ℕ)
    (hT : ∀ z ∈ T, z.length ≤ H ∧ ∀ d ∈ z, d < 10)
    (hi : ∀ u ∈ F, ∀ v ∈ F, ∀ a ∈ T, ∀ b ∈ T, u ++ a = v ++ b → u = v) :
    ∃ Z : Finset (List ℕ),
      (∀ w ∈ Z, w.length ≤ H ∧ ∃ u ∈ F, ∃ z ∈ T, w = u ++ z) ∧
      (∑ u ∈ F, f u) * (∑ z ∈ T, f z) - ∑ u ∈ F, (u.length : ℝ) * f u ≤
        ∑ w ∈ Z, f w := by
  let R := fun u : List ℕ => T.filter (fun z => u.length + z.length ≤ H)
  let A := fun u => (R u).image (fun z => u ++ z)
  have hi' : (F : Set (List ℕ)).PairwiseDisjoint A := by
    intro u hu v hv hne
    refine disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,he⟩ := mem_image.mp hw'
    exact hne (hi u hu v hv a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he.symm)
  refine ⟨F.biUnion A, ?_, ?_⟩
  · intro w hw
    obtain ⟨u,hu,hw⟩ := mem_biUnion.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    exact ⟨by simpa using he,u,hu,a,ha',rfl⟩
  · rw [sum_biUnion hi', sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun u _ => ?_
    have hb := end_strip hf hW hM (T.filter fun z => H < u.length + z.length) H
      u.length (by
        intro z hz
        obtain ⟨hz,he⟩ := mem_filter.mp hz
        exact ⟨(hT z hz).1, (hT z hz).2, he⟩)
    have hsub : ∑ z ∈ T, f z ≤ (∑ z ∈ R u, f z) + u.length := by
      refine (mass_two (fun z => (wt_pos hf z).le) (T := R u)
        (U := T.filter fun z => H < u.length + z.length) ?_).trans
          (add_le_add le_rfl hb)
      intro z hz
      exact (le_or_gt (u.length + z.length) H).imp
        (fun h => mem_filter.mpr ⟨hz,h⟩) (fun h => mem_filter.mpr ⟨hz,h⟩)
    dsimp only [A]
    rw [left_mass hf]
    linarith [mul_le_mul_of_nonneg_left hsub (wt_pos hf u).le]

/-- The total mass of parsed words with no valid first codeword and parsed
    remainder is finite. The proof only uses finite truncations of the code. -/
lemma defect_bound (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hp : ∀ z, P z → ∀ d ∈ z, d < 10)
    (hcp : ∀ u, C u → ∀ z, P z → P (u ++ z))
    (hi : ∀ u, C u → ∀ v, C v → ∀ a, P a → ∀ b, P b → u ++ a = v ++ b → u = v)
    (hc : ∀ δ : ℝ, 0 < δ → ∃ F : Finset (List ℕ), (∀ u ∈ F, C u) ∧
      1 - δ ≤ ∑ u ∈ F, f u)
    (hmean : ∃ M : ℝ, ∀ F : Finset (List ℕ), (∀ u ∈ F, C u) →
      ∑ u ∈ F, (u.length : ℝ) * f u ≤ M) :
    ∃ M : ℝ, ∀ S : Finset (List ℕ),
      (∀ w ∈ S, P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z) → ∑ w ∈ S, f w ≤ M := by
  classical
  obtain ⟨M,hmean⟩ := hmean
  refine ⟨M+1, fun S hs => ?_⟩
  obtain ⟨H,hH⟩ := max_len S
  let T := ((range (H+1)).biUnion W).filter P
  have ht : ∀ z, z ∈ T ↔ z.length ≤ H ∧ P z := by
    intro z
    constructor
    · intro hz
      obtain ⟨hz,hp'⟩ := mem_filter.mp hz
      obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
      rw [← (hW _ _ |>.mp hz).1] at hj
      exact ⟨Nat.le_of_lt_succ (mem_range.mp hj),hp'⟩
    · rintro ⟨hl,hp'⟩
      exact mem_filter.mpr ⟨mem_biUnion.mpr
        ⟨z.length,mem_range.mpr (Nat.lt_succ_of_le hl), (hW _ _).mpr ⟨rfl,hp z hp'⟩⟩,hp'⟩
  have ht' : ∀ z ∈ T, z.length ≤ H ∧ ∀ d ∈ z, d < 10 := fun z hz =>
    ⟨((ht z).mp hz).1,hp z ((ht z).mp hz).2⟩
  have h0 : 0 < (H : ℝ)+1 := by positivity
  obtain ⟨F,hF,hF'⟩ := hc (1/(H+1)) (by positivity)
  obtain ⟨Z,hZ,hb⟩ := code_products hf hW hM F T H ht' (fun u hu v hv a ha b hb =>
    hi u (hF u hu) v (hF v hv) a ((ht a).mp ha).2 b ((ht b).mp hb).2)
  have hd : Disjoint S Z := by
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨_,u,hu,z,hz,he⟩ := hZ w hw'
    exact (hs w hw).2 ⟨u,z,hF u hu,((ht z).mp hz).2,he⟩
  have hst : S ∪ Z ⊆ T := by
    intro w hw
    apply (ht w).mpr
    rcases mem_union.mp hw with hw | hw
    · exact ⟨hH w hw,(hs w hw).1⟩
    · obtain ⟨hl,u,hu,z,hz,rfl⟩ := hZ w hw
      exact ⟨hl,hcp u (hF u hu) z ((ht z).mp hz).2⟩
  have he := sum_le_sum_of_subset_of_nonneg hst (fun w _ _ => (wt_pos hf w).le)
  rw [sum_union hd] at he
  have ht0 : 0 ≤ ∑ z ∈ T, f z := sum_nonneg fun z _ => (wt_pos hf z).le
  have ht1 : ∑ z ∈ T, f z ≤ (H : ℝ)+1 := by
    simpa using end_strip hf hW hM T H (H+1) (fun z hz =>
      ⟨(ht' z hz).1,(ht' z hz).2,by omega⟩)
  have hr : 1/((H : ℝ)+1) * (∑ z ∈ T, f z) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ h0, mul_one]
    exact ht1
  linarith [hmean F hF, mul_le_mul_of_nonneg_right hF' ht0]

lemma starts_append {v z : List ℕ} (hv : v = [] ∨ v.headD 0 ≠ 0)
    (hz : z = [] ∨ z.headD 0 ≠ 0) : v ++ z = [] ∨ (v ++ z).headD 0 ≠ 0 := by
  cases v with
  | nil => exact hz
  | cons a v => right; simpa using hv

/-- A fixed shift of a summable discrepancy is summable. -/
lemma shift_bound (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    {Q : List ℕ → Prop}
    (h : ∃ M : ℝ, ∀ T : Finset (List ℕ), (∀ z ∈ T, Q z) → ∑ z ∈ T, f z ≤ M)
    (v : List ℕ) :
    ∃ M : ℝ, ∀ T : Finset (List ℕ), (∀ z ∈ T, Q (v ++ z)) → ∑ z ∈ T, f z ≤ M := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M / f v, fun T ht => ?_⟩
  rw [le_div_iff₀ (wt_pos hf v), mul_comm, ← left_mass hf]
  apply hM
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ht z hz

lemma triangle_bound (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    {Q A B : List ℕ → Prop} (hq : ∀ z, Q z → A z ∨ B z)
    (ha : ∃ M : ℝ, ∀ T : Finset (List ℕ), (∀ z ∈ T, A z) → ∑ z ∈ T, f z ≤ M)
    (hb : ∃ M : ℝ, ∀ T : Finset (List ℕ), (∀ z ∈ T, B z) → ∑ z ∈ T, f z ≤ M) :
    ∃ M : ℝ, ∀ T : Finset (List ℕ), (∀ z ∈ T, Q z) → ∑ z ∈ T, f z ≤ M := by
  classical
  obtain ⟨L,hL⟩ := ha
  obtain ⟨M,hM⟩ := hb
  refine ⟨L+M, fun T ht => ?_⟩
  have hc : ∀ z ∈ T, z ∈ T.filter A ∨ z ∈ T.filter B := by
    intro z hz
    simpa [hz] using hq z (ht z hz)
  exact (mass_two (fun z => (wt_pos hf z).le) hc).trans (add_le_add
    (hL _ fun _ hz => (mem_filter.mp hz).2) (hM _ fun _ hz => (mem_filter.mp hz).2))

/-- Neutrality means that prepending the given word changes parseability on
    a family of finite total weight. It has a two-out-of-three property. -/
lemma neutral_iff (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hn : ∀ u, N u ↔ ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) → ∑ z ∈ T, f z ≤ M)
    {u v} (hu : N u) (hv : v = [] ∨ v.headD 0 ≠ 0) : N (u ++ v) ↔ N v := by
  have hs := shift_bound hf ((hn u).mp hu) v
  rw [hn, hn v]
  constructor
  · intro h
    refine triangle_bound hf ?_ hs h
    intro z hz
    have h1 := starts_append hv hz.1
    simp only [List.append_assoc]
    exact or_iff_not_imp_left.mpr fun h2 => ⟨hz.1, fun h3 =>
      hz.2 ((not_not.mp (fun hh => h2 ⟨h1,hh⟩)).symm.trans h3)⟩
  · intro h
    refine triangle_bound hf ?_ hs h
    intro z hz
    have h1 := starts_append hv hz.1
    rw [List.append_assoc] at hz
    exact or_iff_not_imp_left.mpr fun h2 => ⟨hz.1, fun h3 =>
      hz.2 ((not_not.mp (fun hh => h2 ⟨h1,hh⟩)).trans h3)⟩

/-- Membership in any such code implies neutrality. -/
lemma code_neutral (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hn : ∀ u, N u ↔ ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) → ∑ z ∈ T, f z ≤ M)
    (hd : ∃ M : ℝ, ∀ S : Finset (List ℕ),
      (∀ w ∈ S, P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z) → ∑ w ∈ S, f w ≤ M)
    {u : List ℕ} (hup : ∀ z, P z → P (u ++ z))
    (hi : ∀ v, C v → ∀ a, (a = [] ∨ a.headD 0 ≠ 0) → ∀ b, P b →
      u ++ a = v ++ b → u = v) : N u := by
  obtain ⟨M,hM⟩ := shift_bound hf hd u
  refine (hn u).mpr ⟨M, fun T ht => hM T ?_⟩
  intro z hz
  obtain ⟨hv,he⟩ := ht z hz
  refine ⟨by by_contra h; exact he ⟨fun h' => (h h').elim, hup z⟩, ?_⟩
  rintro ⟨v,b,cv,hb,heq⟩
  have he' := hi v cv z hv b hb heq
  subst v
  have : z = b := List.append_cancel_left heq
  exact he ⟨fun _ => this.symm ▸ hb, hup z⟩

lemma semiprime_lead {r : ℕ} (hr : IsSemiprime r) :
    (Nat.digits 10 r).reverse.headD 0 ≠ 0 := by
  have h0 : r ≠ 0 := by
    rintro rfl
    simp [IsSemiprime] at hr
  rw [List.headD_eq_head?_getD, List.head?_reverse,
    List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr h0)]
  exact Nat.getLast_digit_ne_zero 10 h0

lemma parse_digits (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse)) {w} (h : P w) : ∀ d ∈ w, d < 10 := by
  obtain ⟨l,_,rfl⟩ := (hP w).mp h
  intro d hd
  obtain ⟨x,_,hd⟩ := List.mem_flatMap.mp hd
  exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd)

lemma parse_start (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse)) {w} (h : P w) : w = [] ∨ w.headD 0 ≠ 0 := by
  obtain ⟨l,hl,rfl⟩ := (hP w).mp h
  cases l with
  | nil => exact .inl rfl
  | cons a l =>
    rw [List.flatMap_cons]
    have ha := semiprime_lead (hl a (by simp))
    generalize (Nat.digits 10 a).reverse = v at ha ⊢
    cases v <;> simp_all

lemma parse_one (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse)) {r} (h : IsSemiprime r) : P (Nat.digits 10 r).reverse := by
  exact (hP _).mpr ⟨[r],by simpa,by simp⟩

lemma parse_append (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse)) {u v} (hu : P u) (hv : P v) : P (u ++ v) := by
  obtain ⟨l,hl,rfl⟩ := (hP u).mp hu
  obtain ⟨k,hk,rfl⟩ := (hP v).mp hv
  exact (hP _).mpr ⟨l ++ k, fun x hx => (List.mem_append.mp hx).elim (hl x) (hk x),
    (List.flatMap_append).symm⟩

/-- Recover the precise written-order definition from two nonempty parses. -/
lemma parse_result (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse)) {r} (hr : IsSemiprime r) {u v : List ℕ}
    (hw : (Nat.digits 10 r).reverse = u ++ v) (hu : P u) (hv : P v)
    (hu' : u ≠ []) (hv' : v ≠ []) : InA365009 r := by
  obtain ⟨l,hl,rfl⟩ := (hP u).mp hu
  obtain ⟨k,hk,rfl⟩ := (hP v).mp hv
  have el : 0 < l.length := List.length_pos_iff.mpr (by rintro rfl; exact hu' rfl)
  have ek : 0 < k.length := List.length_pos_iff.mpr (by rintro rfl; exact hv' rfl)
  refine ⟨hr,l ++ k,by rw [List.length_append]; omega,
    fun x hx => (List.mem_append.mp hx).elim (hl x) (hk x),?_⟩
  rw [← List.flatMap_append] at hw
  have hh := congrArg List.reverse hw
  simp only [List.reverse_reverse, List.reverse_flatMap, Function.comp_def] at hh
  rw [← hh, Nat.ofDigits_digits]

/-- Extract both the dictionary of unit endings and the cancellation rule for
    *every* semiprime word by varying the requested initial word. -/
lemma forward_consequences (h1 : H1)
    (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse))
    (hN : ∀ u, N u ↔ ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) → ∑ z ∈ T, f z ≤ M) :
    (∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse) ∧
    ∃ C : List ℕ → Prop, (∀ u, C u → u.reverse.headD 0 ∈ [1,3,7,9]) ∧
      (∃ M : ℝ, ∀ F : Finset (List ℕ), (∀ u ∈ F, C u) →
        ∑ u ∈ F, (u.length : ℝ) * f u ≤ M) ∧
      ∃ M : ℝ, ∀ S : Finset (List ℕ),
        (∀ w ∈ S, P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z) → ∑ w ∈ S, f w ≤ M := by
  have hm : ∀ q, q = 0 ∨ IsSemiprime q →
      ∃ C : List ℕ → Prop, (q = 0 → ∀ u, C u → u.reverse.headD 0 ∈ [1,3,7,9]) ∧
        (IsSemiprime q → N (Nat.digits 10 q).reverse) ∧
        (∃ M : ℝ, ∀ F : Finset (List ℕ), (∀ u ∈ F, C u) →
          ∑ u ∈ F, (u.length : ℝ) * f u ≤ M) ∧
        ∃ M : ℝ, ∀ S : Finset (List ℕ),
          (∀ w ∈ S, P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z) → ∑ w ∈ S, f w ≤ M := by
    intro q hq
    obtain ⟨C,hc,hu,hq',hi,hap,hmean⟩ := h1 q hq
    have hp : ∀ u, C u → ∀ z, P z → P (u ++ z) := by
      intro u h z hz
      obtain ⟨r,hr,rfl⟩ := hc u h
      exact parse_append hP (parse_one hP hr) hz
    have hmf : ∃ M : ℝ, ∀ F : Finset (List ℕ), (∀ u ∈ F, C u) →
        ∑ u ∈ F, (u.length : ℝ) * f u ≤ M := by simpa only [hf] using hmean
    have hd := defect_bound (P := P) (C := C) hf hW hM (fun _ h => parse_digits hP h)
      hp (fun u h v h' a ha b hb => hi u h v h' a b (parse_start hP ha) (parse_start hP hb))
      (by simpa only [hf] using hap) hmf
    refine ⟨C,hu,fun h => ?_,hmf,hd⟩
    exact code_neutral hf hN hd (hp _ (hq' h))
      (fun v hv a ha b hb => hi _ (hq' h) v hv a b ha (parse_start hP hb))
  obtain ⟨C,hu,_,hmean,hd⟩ := hm 0 (.inl rfl)
  refine ⟨?_,C,hu rfl,hmean,hd⟩
  intro r hr
  obtain ⟨_,_,hn,_⟩ := hm r (.inr hr)
  exact hn hr

lemma dig_semiprime (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    {w : List ℕ} (he : (Nat.digits 10 (p*q)).reverse = w) : N w := by
  rw [← he]
  apply hSemi
  rw [IsSemiprime, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp,ArithmeticFunction.cardFactors_apply_prime hq]

/-- One left cancellation for each of the nine possible digits. -/
lemma singleton_neutral (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v)) :
    ∀ d : ℕ, d ≠ 0 → d < 10 → N [d] := by
  intro d hd hd'
  have hl : 1 ≤ d := by omega
  interval_cases d
  · apply (hIf [9] [1] (dig_semiprime hSemi 3 3 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 7 13 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [6] [2] (dig_semiprime hSemi 2 3 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 2 31 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [9] [3] (dig_semiprime hSemi 3 3 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 3 31 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [9] [4] (dig_semiprime hSemi 3 3 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 2 47 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [6] [5] (dig_semiprime hSemi 2 3 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 5 13 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [6] (dig_semiprime hSemi 2 2 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 2 23 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2,1] [7] (dig_semiprime hSemi 3 7 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 7 31 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1,5] [8] (dig_semiprime hSemi 3 5 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 2 79 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [9] (dig_semiprime hSemi 2 2 (by norm_num) (by norm_num) (by decide))
      (by decide)).mp
    exact dig_semiprime hSemi 7 7 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_1 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [1,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · apply (hIf [1] [1,0,1] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 3 367 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2] [1,0,3] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 3 701 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2] [1,0,5] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 5 421 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [3] [1,0,7] (hS 3 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 13 239 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [1,0,9] (hS 4 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 7 587 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_2 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [2,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact dig_semiprime hSemi 3 67 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 7 29 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 5 41 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [2,0,7] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 17 71 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 11 19 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_3 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [3,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact dig_semiprime hSemi 7 43 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 3 101 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 5 61 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2] [3,0,7] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 3 769 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 3 103 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_4 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [4,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · apply (hIf [1] [4,0,1] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 3 467 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 13 31 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [4,0,5] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 5 281 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 11 37 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [3] [4,0,9] (hS 3 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 7 487 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_5 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [5,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact dig_semiprime hSemi 3 167 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [3] [5,0,3] (hS 3 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 31 113 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 5 101 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [5,0,7] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 11 137 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [5,0,9] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 3 503 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_6 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [6,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · apply (hIf [3] [6,0,1] (hS 3 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 13 277 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [6,0,3] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 7 229 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2] [6,0,5] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 5 521 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [6,0,7] (hS 4 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 17 271 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [6,0,9] (hS 4 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 11 419 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_7 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [7,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · apply (hIf [2] [7,0,1] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 37 73 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 19 37 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2] [7,0,5] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 5 541 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 7 101 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [7,0,9] (hS 4 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 17 277 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_8 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [8,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · apply (hIf [6] [8,0,1] (hS 6 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 3 2267 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 11 73 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [3] [8,0,5] (hS 3 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 5 761 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 3 269 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [2] [8,0,9] (hS 2 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 53 53 (by norm_num) (by norm_num) (by decide)

lemma middle_zero_9 (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    (e : ℕ) (he : e ∈ [1,3,5,7,9]) : N [9,0,e] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact dig_semiprime hSemi 17 53 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [9,0,3] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 11 173 (by norm_num) (by norm_num) (by decide)
  · exact dig_semiprime hSemi 5 181 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [4] [9,0,7] (hS 4 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 7 701 (by norm_num) (by norm_num) (by decide)
  · apply (hIf [1] [9,0,9] (hS 1 (by decide) (by decide)) (by decide)).mp
    exact dig_semiprime hSemi 23 83 (by norm_num) (by norm_num) (by decide)

lemma triple_neutral (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (hS : ∀ d : ℕ, d ≠ 0 → d < 10 → N [d])
    {a b e : ℕ} (ha : a ≠ 0) (ha' : a < 10) (hb : b < 10) (he : e ∈ [1,3,5,7,9]) :
    N [a,b,e] := by
  by_cases h : b = 0
  · subst b
    have hl : 1 ≤ a := by omega
    interval_cases a
    · exact middle_zero_1 hSemi hIf hS e he
    · exact middle_zero_2 hSemi hIf hS e he
    · exact middle_zero_3 hSemi hIf hS e he
    · exact middle_zero_4 hSemi hIf hS e he
    · exact middle_zero_5 hSemi hIf hS e he
    · exact middle_zero_6 hSemi hIf hS e he
    · exact middle_zero_7 hSemi hIf hS e he
    · exact middle_zero_8 hSemi hIf hS e he
    · exact middle_zero_9 hSemi hIf hS e he
  · have he' : e ≠ 0 ∧ e < 10 := by
      simp at he
      omega
    apply (hIf [a] [b,e] (hS a ha ha') (.inr h)).mpr
    exact (hIf [b] [e] (hS b h hb) (.inr he'.1)).mpr (hS e he'.1 he'.2)

lemma eligible_neutral (h3 : H3) (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hSemi : ∀ r, IsSemiprime r → N (Nat.digits 10 r).reverse)
    (hIf : ∀ u v : List ℕ, N u → (v = [] ∨ v.headD 0 ≠ 0) → (N (u ++ v) ↔ N v))
    (h0 : N [])
    (w : List ℕ) (hw : A w) : N w := by
  have hS := singleton_neutral hSemi hIf
  obtain ⟨hd,hv,hl⟩ := (hA w).mp hw
  obtain ⟨l,hc,r,hr,he⟩ := h3 w hd hv hl
  have ht : ∀ t : List (List ℕ), (∀ u ∈ t, ∃ a b d : ℕ,
      u = [a,b,d] ∧ a ≠ 0 ∧ a < 10 ∧ b < 10 ∧ d ∈ [1,3,5,7,9]) →
      N t.flatten ∧ (t.flatten = [] ∨ t.flatten.headD 0 ≠ 0) := by
    intro t
    induction t with
    | nil => exact fun _ => ⟨h0,.inl rfl⟩
    | cons u t ih =>
      intro hu
      obtain ⟨a,b,d,rfl,ha,ha',hb,he'⟩ := hu u (by simp)
      obtain ⟨hi,hj⟩ := ih (fun x hx => hu x (by simp [hx]))
      exact ⟨(hIf _ _ (triple_neutral hSemi hIf hS ha ha' hb he') hj).mpr hi,.inr ha⟩
  apply (hIf _ _ (ht l hc).1 (.inr hv)).mp
  rw [he]
  exact hSemi r hr

/-- Simultaneously extend a whole level of bad words. Each acceptable choice
    of preliminary digits contributes its exact mass once. -/
lemma extend_level (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w) {c : ℝ}
    (hReach : ∀ w, A w → ∀ᶠ L : ℕ in atTop, ∃ X : Finset (List ℕ),
      (∀ x ∈ X, x ∈ W L ∧ ∃ a y, x = a ++ y ∧ P (y ++ w)) ∧
      c ≤ ∑ x ∈ X, f x) (n : ℕ) :
    ∃ (L : ℕ) (S : Finset (List ℕ)), c * (∑ w ∈ B n, f w) ≤ ∑ t ∈ S, f t ∧
      ∀ t ∈ S, ∃ x w, x ∈ W L ∧ w ∈ B n ∧ t = x ++ w ∧
        ∃ a y, x = a ++ y ∧ P (y ++ w) := by
  classical
  have h : ∀ᶠ L : ℕ in atTop, ∀ w ∈ B n, ∃ X : Finset (List ℕ),
      (∀ x ∈ X, x ∈ W L ∧ ∃ a y, x = a ++ y ∧ P (y ++ w)) ∧
      c ≤ ∑ x ∈ X, f x :=
    (B n).eventually_all.mpr fun w hw => hReach w ((hB _ _).mp hw).2.1
  obtain ⟨L,hL⟩ := h.exists
  choose! X hX hX' using hL
  let T := fun w => (X w).image (fun x => x ++ w)
  have hs : (B n : Set (List ℕ)).PairwiseDisjoint T := by
    intro u hu v hv hne
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,he⟩ := mem_image.mp ht'
    exact hne (List.append_inj_right he.symm
      (((hW _ _).mp (hX u hu x hx).1).1.trans ((hW _ _).mp (hX v hv y hy).1).1.symm))
  refine ⟨L,(B n).biUnion T,?_,?_⟩
  · rw [sum_biUnion hs, mul_sum]
    refine sum_le_sum fun w hw => ?_
    dsimp only [T]
    rw [sum_image (fun _ _ _ _ e => List.append_cancel_right e)]
    simp only [wt_app hf, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hX' w hw) (wt_pos hf w).le
  · intro t ht
    obtain ⟨w,hw,himg⟩ := mem_biUnion.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp himg
    exact ⟨x,w,(hX w hw x hx).1,hw,rfl,(hX w hw x hx).2⟩

lemma head_nonempty {v : List ℕ} (hv : v.headD 0 ≠ 0) : v ≠ [] := by
  rintro rfl
  exact hv rfl

lemma head_join {u : List ℕ} (hu : u ≠ []) (v : List ℕ) :
    (u ++ v).headD 0 = u.headD 0 := by
  cases u with
  | nil => contradiction
  | cons => rfl

/-- A shortest successful extension either lands in the defect, or its first
    codeword crosses the original boundary. In the latter case the part to
    the right of that boundary has the required first and last digits. -/
lemma shortest_cross (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hD : ∀ w, D w ↔ P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z)
    (hUnit : ∀ u, C u → u.reverse.headD 0 ∈ [1,3,7,9]) {x w : List ℕ}
    (hw : A w) (hn : ¬ P w) (he : ∃ a y, x = a ++ y ∧ P (y ++ w)) :
    ∃ a y, x = a ++ y ∧ 0 < y.length ∧
      (D (y ++ w) ∨ ∃ v z, w = v ++ z ∧ A v ∧ P z ∧ C (y ++ v)) := by
  classical
  let R := fun j : ℕ => ∃ a y, x = a ++ y ∧ P (y ++ w) ∧ y.length = j
  have h : ∃ j, R j := by
    obtain ⟨a,y,hx,hy⟩ := he
    exact ⟨_,a,y,hx,hy,rfl⟩
  obtain ⟨a,y,hx,hy,hl⟩ := Nat.find_spec h
  have hy' : 0 < y.length := List.length_pos_iff.mpr (by
    rintro rfl
    exact hn hy)
  refine ⟨a,y,hx,hy',?_⟩
  by_cases hd : D (y ++ w)
  · exact .inl hd
  right
  have hc : ∃ u z, C u ∧ P z ∧ y ++ w = u ++ z := by
    by_contra hh
    exact hd ((hD _).mpr ⟨hy,hh⟩)
  obtain ⟨u,z,hu,hz,heq⟩ := hc
  rcases List.append_eq_append_iff.mp heq with ⟨v,rfl,hw'⟩ | ⟨b,rfl,rfl⟩
  · have hv : v ≠ [] := by rintro rfl; simp at hw'; exact hn (hw'.symm ▸ hz)
    refine ⟨v,z,hw',(hA _).mpr ?_,hz,hu⟩
    obtain ⟨hdig,hfst,_⟩ := (hA w).mp hw
    rw [hw',head_join hv] at hfst
    have hu' := hUnit _ hu
    rw [List.reverse_append,head_join (by simpa using hv)] at hu'
    exact ⟨fun d hmem => hdig d (hw'.symm ▸ List.mem_append_left z hmem),hfst,hu'⟩
  · have hu' : u ≠ [] := by
      intro h0
      subst u
      have hu' := hUnit [] hu
      simp at hu'
    have hm : R b.length :=
      ⟨a ++ u,b,by rw [hx,List.append_assoc],hz,rfl⟩
    have hle := Nat.find_min' h hm
    have := List.length_pos_iff.mpr hu'
    rw [List.length_append] at hl
    omega

/-- The union of all short crossing errors has finite total weight, with
    no need for a uniform estimate in the length cutoff K. -/
lemma short_bound (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hN : ∀ u, N u ↔ ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) → ∑ z ∈ T, f z ≤ M)
    (heP : ∀ z, P z → z = [] ∨ z.headD 0 ≠ 0)
    (hEnd : ∀ w, A w → N w)
    {K : ℕ} {E : List ℕ → Prop} (hE : ∀ w, E w ↔ ∃ v z : List ℕ, A v ∧ v.length ≤ K ∧ P z ∧
      ¬ P w ∧ w = v ++ z) :
    ∃ M : ℝ, ∀ T : Finset (List ℕ), (∀ w ∈ T, E w) → ∑ w ∈ T, f w ≤ M := by
  classical
  let I := ((range (K+1)).biUnion W).filter A
  have hn : ∀ v ∈ I, ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (v ++ z) ↔ P z)) →
      ∑ z ∈ T, f z ≤ M := fun v hv => (hN v).mp (hEnd v (mem_filter.mp hv).2)
  choose! M hM using hn
  refine ⟨∑ v ∈ I, f v * M v, fun T ht => ?_⟩
  let Z := fun v : List ℕ => (T.image (fun w => w.drop v.length)).filter
    (fun z => P z ∧ ¬ P (v ++ z))
  apply cover_mass (fun w => (wt_pos hf w).le) T I (fun v => (Z v).image (fun z => v ++ z))
    (fun v => f v * M v)
  · intro w hw
    obtain ⟨v,z,hv,hl,hz,hp,rfl⟩ := (hE _).mp (ht w hw)
    have hi : v ∈ I := mem_filter.mpr ⟨mem_biUnion.mpr ⟨v.length,
      mem_range.mpr (Nat.lt_succ_of_le hl),(hW _ _).mpr ⟨rfl,((hA _).mp hv).1⟩⟩,hv⟩
    have hzi : z ∈ Z v := mem_filter.mpr ⟨mem_image.mpr
      ⟨v ++ z,hw,by simp⟩,hz,hp⟩
    exact ⟨v,hi,mem_image.mpr ⟨z,hzi,rfl⟩⟩
  · intro v hv
    rw [left_mass hf]
    apply mul_le_mul_of_nonneg_left _ (wt_pos hf v).le
    apply hM v hv
    intro z hz
    obtain ⟨hp,hp'⟩ := (mem_filter.mp hz).2
    exact ⟨heP _ hp,fun hi => hp' (hi.mpr hp)⟩

lemma arbitrary_left (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (m : ℕ) (Z : Finset (List ℕ)) :
    ∑ t ∈ (W m ×ˢ Z).image (fun e => e.1 ++ e.2), f t = ∑ z ∈ Z, f z := by
  rw [cat_mass hf, hM, one_mul]
  intro u hu v hv a _ b _ he
  exact List.append_inj_left he (((hW _ _).mp hu).1.trans ((hW _ _).mp hv).1.symm)

lemma arbitrary_both (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (m j : ℕ) (u : List ℕ) :
    ∑ t ∈ (W m ×ˢ ((W j).image (fun z => u ++ z))).image (fun e => e.1 ++ e.2), f t =
      f u := by
  rw [arbitrary_left hf hW hM, left_mass hf, hM, mul_one]

/-- Three charges: the defect, short cancellation errors, and long crossing
    codewords. Each long codeword u has at most length(u) possible splits. -/
lemma charge_cost (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    {S F G J : Finset (List ℕ)} {L n : ℕ}
    (hCharges : ∀ t ∈ S,
      (∃ u ∈ F, ∃ a ∈ W (L+n-u.length), t = a ++ u) ∨
      (∃ x ∈ W L, ∃ w ∈ G, t = x ++ w) ∨
      ∃ u ∈ J, ∃ j ∈ range u.length, ∃ a ∈ W (L+j-u.length), ∃ z ∈ W (n-j),
        t = a ++ (u ++ z)) :
    ∑ t ∈ S, f t ≤ (∑ u ∈ F, f u) + (∑ w ∈ G, f w) +
      ∑ u ∈ J, (u.length : ℝ) * f u := by
  classical
  have hp := fun t => (wt_pos hf t).le
  let X := fun (u : List ℕ) => (W (L+n-u.length) ×ˢ ({u} : Finset (List ℕ))).image
    (fun e => e.1 ++ e.2)
  let Y := (W L ×ˢ G).image (fun e => e.1 ++ e.2)
  let Z := fun (u : List ℕ) j =>
    (W (L+j-u.length) ×ˢ ((W (n-j)).image (fun z => u ++ z))).image
      (fun e => e.1 ++ e.2)
  have hx : ∑ t ∈ F.biUnion X, f t ≤ ∑ u ∈ F, f u := by
    apply cover_mass hp _ F X f (fun _ h => mem_biUnion.mp h)
    intro u _
    dsimp only [X]
    rw [arbitrary_left hf hW hM, sum_singleton]
  have hy : ∑ t ∈ Y, f t = ∑ w ∈ G, f w := arbitrary_left hf hW hM L G
  let R := fun (u : List ℕ) => (range u.length).biUnion (Z u)
  have hz : ∑ t ∈ J.biUnion R, f t ≤ ∑ u ∈ J, (u.length : ℝ) * f u := by
    apply cover_mass hp _ J R (fun u => (u.length : ℝ) * f u) (fun _ h => mem_biUnion.mp h)
    intro u _
    have h := cover_mass hp (R u) (range u.length) (Z u) (fun _ => f u)
      (fun _ h => mem_biUnion.mp h)
      (fun j _ => (arbitrary_both hf hW hM (L+j-u.length) (n-j) u).le)
    simpa using h
  have hxy := mass_two hp (S := F.biUnion X ∪ Y) (T := F.biUnion X) (U := Y)
    (fun _ h => mem_union.mp h)
  refine (mass_two hp (T := F.biUnion X ∪ Y) (U := J.biUnion R) ?_).trans
    (add_le_add (hxy.trans (add_le_add hx hy.le)) hz)
  intro t ht
  rcases hCharges t ht with ⟨u,hu,a,ha,rfl⟩ | ⟨x,hx,w,hw,rfl⟩ |
      ⟨u,hu,j,hj,a,ha,z,hz,rfl⟩
  · exact .inl (mem_union.mpr (.inl (mem_biUnion.mpr ⟨u,hu,mem_image.mpr
      ⟨(a,u),mem_product.mpr ⟨ha,mem_singleton_self _⟩,rfl⟩⟩)))
  · exact .inl (mem_union.mpr (.inr (mem_image.mpr ⟨(x,w),mem_product.mpr ⟨hx,hw⟩,rfl⟩)))
  · exact .inr (mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨j,hj,mem_image.mpr
      ⟨(a,u ++ z),mem_product.mpr ⟨ha,mem_image.mpr ⟨z,hz,rfl⟩⟩,rfl⟩⟩⟩)

lemma hit_bound (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w)
    (hD : ∀ w, D w ↔ P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z)
    (hUnit : ∀ u, C u → u.reverse.headD 0 ∈ [1,3,7,9])
    {K : ℕ} {E : List ℕ → Prop} (hE : ∀ w, E w ↔ ∃ v z : List ℕ, A v ∧ v.length ≤ K ∧ P z ∧
      ¬ P w ∧ w = v ++ z)
    {n L : ℕ} {S : Finset (List ℕ)} {δ : ℝ}
    (hHit : ∀ t ∈ S, ∃ x w, x ∈ W L ∧ w ∈ B n ∧ t = x ++ w ∧
      ∃ a y, x = a ++ y ∧ P (y ++ w))
    (hDtail : ∀ T : Finset (List ℕ), (∀ w ∈ T, D w ∧ n < w.length) →
      ∑ w ∈ T, f w ≤ δ)
    (hEtail : ∀ T : Finset (List ℕ), (∀ w ∈ T, E w ∧ w.length = n) →
      ∑ w ∈ T, f w ≤ δ)
    (hCtail : ∀ T : Finset (List ℕ), (∀ w ∈ T, C w ∧ K < w.length) →
      ∑ w ∈ T, (w.length : ℝ) * f w ≤ δ) :
    ∑ t ∈ S, f t ≤ δ + δ + δ := by
  classical
  let U := (range (L+n+1)).biUnion W
  let F := U.filter (fun u => D u ∧ n < u.length)
  let G := (W n).filter E
  let J := U.filter (fun u => C u ∧ K < u.length)
  have hU : ∀ u, u.length ≤ L+n → (∀ d ∈ u, d < 10) → u ∈ U :=
    fun u h hd => mem_biUnion.mpr ⟨u.length,mem_range.mpr (Nat.lt_succ_of_le h),
      (hW _ _).mpr ⟨rfl,hd⟩⟩
  refine (charge_cost hf hW hM (L := L) (n := n) (F := F) (G := G) (J := J) ?_).trans
    (add_le_add (add_le_add (hDtail _ (fun _ h => (mem_filter.mp h).2))
      (hEtail _ (fun _ h => ⟨(mem_filter.mp h).2,((hW _ _).mp (mem_filter.mp h).1).1⟩)))
      (hCtail _ (fun _ h => (mem_filter.mp h).2)))
  intro t ht
  obtain ⟨x,w,hx,hw,rfl,he⟩ := hHit t ht
  obtain ⟨hl,ha,hp⟩ := (hB _ _).mp hw
  have hd := ((hA _).mp ha).1
  obtain ⟨a,y,rfl,hy,hc⟩ := shortest_cross hA hD hUnit ha hp he
  obtain ⟨hxy,hdy⟩ := (hW _ _).mp hx
  rw [List.length_append] at hxy
  obtain ⟨da,dy⟩ := List.forall_mem_append.mp hdy
  rcases hc with hc | ⟨v,z,he',hv,hz,hu⟩
  · left
    have hf' : y ++ w ∈ F := by
      refine mem_filter.mpr ⟨hU _ ?_ (List.forall_mem_append.mpr ⟨dy,hd⟩),hc,?_⟩ <;>
        rw [List.length_append] <;> omega
    exact ⟨_,hf',a,(hW _ _).mpr ⟨by rw [List.length_append]; omega,da⟩,List.append_assoc _ _ _⟩
  right
  by_cases hv' : v.length ≤ K
  · have hg : w ∈ G := mem_filter.mpr ⟨(hW _ _).mpr ⟨hl,hd⟩,
      (hE _).mpr ⟨v,z,hv,hv',hz,hp,he'⟩⟩
    exact .inl ⟨_,hx,w,hg,rfl⟩
  · right
    rw [he',List.length_append] at hl
    rw [he'] at hd
    obtain ⟨dv,dz⟩ := List.forall_mem_append.mp hd
    have hj : y ++ v ∈ J := by
      refine mem_filter.mpr ⟨hU _ ?_ (List.forall_mem_append.mpr ⟨dy,dv⟩),hu,?_⟩ <;>
        rw [List.length_append] <;> omega
    exact ⟨_,hj,v.length,mem_range.mpr (by rw [List.length_append]; omega),
      a,(hW _ _).mpr ⟨by rw [List.length_append]; omega,da⟩,
      z,(hW _ _).mpr ⟨by omega,dz⟩,by simp only [he',List.append_assoc]⟩

/-- Send K to infinity in the mean-length tail, then n to infinity in the
    two summable errors with K held fixed. -/
lemma limit_from_tails (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w)
    (hD : ∀ w, D w ↔ P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z)
    (hN : ∀ u, N u ↔ ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) → ∑ z ∈ T, f z ≤ M)
    (hEnd : ∀ w, A w → N w)
    (heP : ∀ z, P z → z = [] ∨ z.headD 0 ≠ 0)
    (hUnit : ∀ u, C u → u.reverse.headD 0 ∈ [1,3,7,9])
    (hMean : ∃ M : ℝ, ∀ F : Finset (List ℕ), (∀ u ∈ F, C u) →
      ∑ u ∈ F, (u.length : ℝ) * f u ≤ M)
    (hDf : ∃ M : ℝ, ∀ S : Finset (List ℕ), (∀ w ∈ S, D w) → ∑ w ∈ S, f w ≤ M)
    {c : ℝ} (hc : 0 < c) (hReach : ∀ w, A w → ∀ᶠ L : ℕ in atTop, ∃ X : Finset (List ℕ),
      (∀ x ∈ X, x ∈ W L ∧ ∃ a y, x = a ++ y ∧ P (y ++ w)) ∧
      c ≤ ∑ x ∈ X, f x) :
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m, ∑ w ∈ B n, f w ≤ ε := by
  intro ε hε
  let δ := c * ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := mass_tail (g := fun u => (u.length : ℝ) * f u) hMean hδ
  let E := fun w => ∃ v z : List ℕ, A v ∧ v.length ≤ K ∧ P z ∧ ¬ P w ∧ w = v ++ z
  have hE := short_bound hf hW hA hN heP hEnd (K := K) (E := E) (fun _ => Iff.rfl)
  obtain ⟨m₁,hm₁⟩ := mass_tail hDf hδ
  obtain ⟨m₂,hm₂⟩ := mass_tail hE hδ
  refine ⟨max m₁ m₂ + 1, fun n hn => ?_⟩
  obtain ⟨L,S,hS,hHit⟩ := extend_level hf hW hB hReach n
  have htop := hit_bound hf hW hM hA hB hD hUnit (E := E) (K := K)
    (fun _ => Iff.rfl) hHit (δ := δ)
    (fun T ht => hm₁ T (fun w hw => ⟨(ht w hw).1,lt_of_le_of_lt (by omega) (ht w hw).2⟩))
    (fun T ht => hm₂ T (fun w hw => ⟨(ht w hw).1,by rw [(ht w hw).2];omega⟩)) hK
  apply le_of_mul_le_mul_left _ hc
  exact hS.trans (htop.trans (by unfold δ; linarith))

/-- Under the three extension estimates, almost every long word with
    eligible endpoints can be parsed. -/
lemma word_limit (h1 : H1) (h2 : H2) (h3 : H3)
    (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse))
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w) :
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m, ∑ w ∈ B n, f w ≤ ε := by
  let N := fun u : List ℕ => ∃ M : ℝ, ∀ T : Finset (List ℕ),
    (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) → ∑ z ∈ T, f z ≤ M
  have hN : ∀ u, N u ↔ ∃ M : ℝ, ∀ T : Finset (List ℕ),
      (∀ z ∈ T, (z = [] ∨ z.headD 0 ≠ 0) ∧ ¬ (P (u ++ z) ↔ P z)) →
      ∑ z ∈ T, f z ≤ M := fun _ => Iff.rfl
  obtain ⟨hSemi,C,hUnit,hMean,hDf⟩ := forward_consequences h1 hf hW hM hP hN
  have h0 : N [] := by
    refine ⟨0, fun T ht => ?_⟩
    have ht' : T = ∅ := eq_empty_iff_forall_notMem.mpr
      fun z hz => (ht z hz).2 (by simp)
    simp [ht']
  have hEnd := eligible_neutral h3 hA hSemi
    (fun _ _ hu hv => neutral_iff hf hN hu hv) h0
  let D := fun w => P w ∧ ¬ ∃ u z, C u ∧ P z ∧ w = u ++ z
  obtain ⟨c,hc,hReach⟩ := h2
  apply limit_from_tails hf hW hM hA hB (D := D) (fun _ => Iff.rfl)
    hN hEnd (fun _ h => parse_start hP h) hUnit hMean hDf hc
  intro w hw
  obtain ⟨hd,hv,hl⟩ := (hA _).mp hw
  filter_upwards [hReach w hd hv hl] with L hL
  obtain ⟨X,hX,hc'⟩ := hL
  refine ⟨X,?_,by simpa only [hf] using hc'⟩
  intro x hx
  obtain ⟨hxl,hxd,a,y,r,hxy,_,hr,he⟩ := hX x hx
  exact ⟨(hW _ _).mpr ⟨hxl,hxd⟩,a,y,hxy,by rw [he]; exact parse_one hP hr⟩

/-- J disjoint digit pairs starting at position q. It suffices to test for
    the single pair 11. Avoiding this pair costs exactly (99/100)^J. -/
lemma missing_pair (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1) (q J : ℕ) :
    ∃ F : Finset (List ℕ), (∀ u ∈ F, u.length = q + 2*J) ∧
      (∑ u ∈ F, f u) = (99/100 : ℝ)^J ∧
      ∀ w : List ℕ, (∀ d ∈ w, d < 10) → q + 2*J ≤ w.length →
        w.take (q + 2*J) ∈ F ∨ ∃ i < J, (w.drop (q + 2*i)).take 2 = [1,1] := by
  induction J with
  | zero =>
    simp only [mul_zero, add_zero, pow_zero]
    refine ⟨W q,fun u hu => ((hW _ _).mp hu).1,hM q,fun w hd hl => .inl ?_⟩
    exact (hW _ _).mpr ⟨by simp [hl],fun _ hh => hd _ (List.mem_of_mem_take hh)⟩
  | succ j ih =>
    obtain ⟨F,hF,hfm,hc⟩ := ih
    let R := (W 2).erase [1,1]
    have hm : ∑ u ∈ R, f u = 99/100 := by
      have h := sum_erase_add (W 2) f ((hW _ [1,1]).mpr ⟨rfl,by simp⟩)
      rw [hM,hf [1,1]] at h
      norm_num at h
      unfold R
      linarith
    have hl : q + 2*(j+1) = q + 2*j + 2 := by omega
    refine ⟨(F ×ˢ R).image (fun e => e.1 ++ e.2),?_,?_,?_⟩
    · intro u hu
      obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hu
      obtain ⟨ha,hb⟩ := mem_product.mp he
      have hb' := ((hW _ _).mp (mem_erase.mp hb).2).1
      change (a ++ b).length = _
      rw [List.length_append,hF a ha,show b.length = 2 from hb',hl]
    · rw [cat_mass hf,hfm,hm,pow_succ]
      intro u hu v hv a _ b _ he
      exact List.append_inj_left he ((hF _ hu).trans (hF _ hv).symm)
    · intro w hd hw
      rw [hl] at hw ⊢
      rcases hc w hd (by omega) with h | ⟨i,hi,he⟩
      · by_cases h' : (w.drop (q + 2*j)).take 2 = [1,1]
        · exact .inr ⟨j,by omega,h'⟩
        · have hb : (w.drop (q + 2*j)).take 2 ∈ R := by
            refine mem_erase.mpr ⟨h',(hW _ _).mpr ⟨?_,?_⟩⟩
            · rw [List.length_take,List.length_drop]
              omega
            · exact fun _ hh => hd _ (List.mem_of_mem_drop (List.mem_of_mem_take hh))
          exact .inl (mem_image.mpr ⟨(_, _),mem_product.mpr ⟨h,hb⟩,List.take_add.symm⟩)
      · exact .inr ⟨i,by omega,he⟩

lemma endpoints_of_pair (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9]) {w : List ℕ} (hw : A w) {j : ℕ}
    (he : (w.drop j).take 2 = [1,1]) :
    A (w.take (j+1)) ∧ A (w.drop (j+1)) := by
  obtain ⟨hd,hf,hl⟩ := (hA _).mp hw
  have hdd : ∃ t, w.drop j = 1 :: 1 :: t :=
    ⟨(w.drop j).drop 2, by
      have h := List.take_append_drop 2 (w.drop j)
      rw [he] at h
      exact h.symm⟩
  obtain ⟨t,ht⟩ := hdd
  have hu : w.take (j+1) = w.take j ++ [1] := by rw [List.take_add, ht]; rfl
  have hv : w.drop (j+1) = 1 :: t := by rw [← List.drop_drop,ht];rfl
  have hu' : w.take (j+1) ≠ [] := by simp [hu]
  have hv' : (w.drop (j+1)).reverse ≠ [] := by simp [hv]
  have he' := List.take_append_drop (j+1) w
  have hfst := head_join hu' (w.drop (j+1))
  rw [he'] at hfst
  have hlst := head_join hv' (w.take (j+1)).reverse
  rw [← List.reverse_append,he'] at hlst
  constructor
  · exact (hA _).mpr ⟨fun _ h => hd _ (List.mem_of_mem_take h),
      by rw [← hfst]; exact hf, by simp [hu]⟩
  · exact (hA _).mpr ⟨fun _ h => hd _ (List.mem_of_mem_drop h),by simp [hv],
      by rw [← hlst];exact hl⟩

lemma cut_failure (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse))
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w) {r h : ℕ} (hr : IsSemiprime r)
    (hl : (Nat.digits 10 r).length = h) (he : (Nat.digits 10 r).headD 0 ∈ [1,3,7,9])
    (hs : ¬ InA365009 r) (j : ℕ) (hj : j+1 ≤ h)
    (hp : ((Nat.digits 10 r).reverse.drop j).take 2 = [1,1]) :
    (Nat.digits 10 r).reverse.take (j+1) ∈ B (j+1) ∨
      (Nat.digits 10 r).reverse.drop (h-(h-(j+1))) ∈ B (h-(j+1)) := by
  let w := (Nat.digits 10 r).reverse
  have hw : A w := (hA _).mpr ⟨parse_digits hP (parse_one hP hr),semiprime_lead hr,
    by simpa [w] using he⟩
  obtain ⟨hu,hv⟩ := endpoints_of_pair hA hw hp
  rw [show h-(h-(j+1)) = j+1 by omega]
  by_cases h1 : P (w.take (j+1))
  · right
    refine (hB _ _).mpr ⟨by simp [hl],hv,fun h2 => ?_⟩
    exact hs (parse_result hP hr (List.take_append_drop (j+1) w).symm h1 h2
      (head_nonempty ((hA _).mp hu).2.1) (head_nonempty ((hA _).mp hv).2.1))
  · exact .inl ((hB _ _).mpr ⟨by simp [hl,hj],hu,h1⟩)

open Classical

lemma count_cover (A U : Finset ℕ) (V : ℕ → Finset ℕ) (J : ℕ) {x y : ℝ}
    (hu : (U.card : ℝ) ≤ x) (hv : ∀ i < J, ((V i).card : ℝ) ≤ y)
    (hc : ∀ r ∈ A, r ∈ U ∨ ∃ i < J, r ∈ V i) :
    (A.card : ℝ) ≤ x + J*y := by
  let Z := (range J).biUnion V
  have h : A ⊆ U ∪ Z := by
    intro r hr
    rcases hc r hr with hr | ⟨i,hi,hr⟩
    · exact mem_union.mpr (.inl hr)
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hr⟩))
  have hz : (Z.card : ℝ) ≤ J * y := by
    have he := cover_mass (fun _ : ℕ => (by norm_num : (0:ℝ) ≤ 1)) Z (range J) V
      (fun _ => y) (fun _ h => mem_biUnion.mp h)
      (fun i hi => by simpa using hv i (mem_range.mp hi))
    simpa using he
  have hb : (A.card : ℝ) ≤ (U.card : ℝ) + Z.card := by
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  exact hb.trans (add_le_add hu hz)

lemma two_ends (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w)
    {T : Finset ℕ} {h m₀ : ℕ} {R δ : ℝ} (hr : 0 < R)
    (hBad : ∀ n ≥ m₀, ∑ w ∈ B n, f w ≤ δ)
    (hEnds : ∀ m : ℕ, 3*m ≤ 2*h → ∀ U : Finset (List ℕ), (∀ w ∈ U, w.length = m) →
      ((T.filter (fun r => (Nat.digits 10 r).reverse.take m ∈ U)).card : ℝ) ≤
        R * (∑ w ∈ U, f w) * (T.card : ℝ) ∧
      ((T.filter (fun r => (Nat.digits 10 r).reverse.drop (h-m) ∈ U)).card : ℝ) ≤
        R * (∑ w ∈ U, f w) * (T.card : ℝ)) (k : ℕ) (h1 : m₀ ≤ k) (h2 : m₀ ≤ h-k)
    (hl : 3*k ≤ 2*h) (hr' : 3*(h-k) ≤ 2*h) :
    (((T.filter (fun r => (Nat.digits 10 r).reverse.take k ∈ B k)) ∪
      T.filter (fun r => (Nat.digits 10 r).reverse.drop (h-(h-k)) ∈ B (h-k))).card : ℝ)
        ≤ 2 * R * δ * (T.card : ℝ) := by
  have hn := fun m w (hw : w ∈ B m) => ((hB m w).mp hw).1
  have hc : ∀ m ≥ m₀, R * (∑ w ∈ B m, f w) * (T.card : ℝ) ≤ R * δ * (T.card : ℝ) :=
    fun m hm => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBad m hm) hr.le)
      (by positivity)
  have hleft := (hEnds k hl (B k) (hn k)).1.trans (hc k h1)
  have hright := (hEnds (h-k) hr' (B (h-k)) (hn _)).2.trans (hc _ h2)
  refine le_trans ?_ ((add_le_add hleft hright).trans (le_of_eq (by ring)))
  exact_mod_cast card_union_le _ _

/-- Quantitative transfer on each retained length h. The no-pair event
    uses a single initial segment. For every other failure one end of one
    of the J cuts lies in the corresponding bad level. -/
lemma stratum_loss (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse))
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w)
    {T : Finset ℕ} {h m₀ J : ℕ} {R δ : ℝ} (hr : 0 < R)
    (hBad : ∀ n ≥ m₀, ∑ w ∈ B n, f w ≤ δ)
    (hNorm : ∀ r ∈ T, IsSemiprime r ∧ (Nat.digits 10 r).length = h ∧
      (Nat.digits 10 r).headD 0 ∈ [1,3,7,9])
    (hEnds : ∀ m : ℕ, 3*m ≤ 2*h → ∀ U : Finset (List ℕ), (∀ w ∈ U, w.length = m) →
      ((T.filter (fun r => (Nat.digits 10 r).reverse.take m ∈ U)).card : ℝ) ≤
        R * (∑ w ∈ U, f w) * (T.card : ℝ) ∧
      ((T.filter (fun r => (Nat.digits 10 r).reverse.drop (h-m) ∈ U)).card : ℝ) ≤
        R * (∑ w ∈ U, f w) * (T.card : ℝ)) (hh : 6*(2*J + m₀ + 1) ≤ h) :
    ((T.filter (fun r => ¬ InA365009 r)).card : ℝ) ≤
      (R * (99/100 : ℝ)^J + J*(2*R*δ)) * (T.card : ℝ) := by
  let q := h / 2
  obtain ⟨F,hF,hfm,hc⟩ := missing_pair hf hW hM q J
  let U := T.filter (fun r => (Nat.digits 10 r).reverse.take (q+2*J) ∈ F)
  let V := fun i : ℕ =>
    let k := q+2*i+1
    (T.filter (fun r => (Nat.digits 10 r).reverse.take k ∈ B k)) ∪
      T.filter (fun r => (Nat.digits 10 r).reverse.drop (h-(h-k)) ∈ B (h-k))
  have hu : (U.card : ℝ) ≤ R * (99/100 : ℝ)^J * (T.card : ℝ) := by
    rw [← hfm]
    exact (hEnds _ (by unfold q; omega) F hF).1
  have hv : ∀ i < J, ((V i).card : ℝ) ≤ 2 * R * δ * (T.card : ℝ) := by
    intro i hi
    exact two_ends hB hr hBad hEnds (q+2*i+1) (by unfold q;omega)
      (by unfold q;omega) (by unfold q;omega) (by unfold q;omega)
  refine (count_cover _ U V J hu hv ?_).trans (le_of_eq (by ring))
  intro r hrt
  obtain ⟨ht,hs⟩ := mem_filter.mp hrt
  obtain ⟨hr',hl,he⟩ := hNorm r ht
  have hd := parse_digits hP (parse_one hP hr')
  have hq : q+2*J ≤ (Nat.digits 10 r).reverse.length := by
    rw [List.length_reverse,hl]
    unfold q
    omega
  rcases hc _ hd hq with hu' | ⟨i,hi,hp⟩
  · exact .inl (mem_filter.mpr ⟨ht,hu'⟩)
  right
  refine ⟨i,hi,mem_union.mpr ?_⟩
  exact (cut_failure hP hA hB hr' hl he hs (q+2*i) (by unfold q;omega) hp).imp
    (fun h => mem_filter.mpr ⟨ht,h⟩) (fun h => mem_filter.mpr ⟨ht,h⟩)

lemma strata_total (G : Finset ℕ) (I : Finset ℕ)
    (hi : ∀ r ∈ G, (Nat.digits 10 r).length ∈ I) :
    ∑ h ∈ I, ((G.filter (fun r => (Nat.digits 10 r).length = h)).card : ℝ) =
      (G.card : ℝ) := by
  simpa using sum_fiberwise_of_maps_to (g := fun r => (Nat.digits 10 r).length)
    hi (fun _ => (1:ℝ))

lemma total_loss (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse))
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w)
    {n m₀ J : ℕ} {R δ : ℝ} (hr : 0 < R) (hBad : ∀ n ≥ m₀, ∑ w ∈ B n, f w ≤ δ) {G : Finset ℕ}
    (hG : ∀ r ∈ G, r ≤ n ∧ IsSemiprime r ∧ 6*(2*J + m₀ + 1) ≤ (Nat.digits 10 r).length ∧
      (Nat.digits 10 r).headD 0 ∈ [1,3,7,9])
    (hEndGlobal : ∀ h m : ℕ, 3*m ≤ 2*h → ∀ U : Finset (List ℕ), (∀ w ∈ U, w.length = m) →
      let T := G.filter (fun r => (Nat.digits 10 r).length = h)
      let b := R * (∑ w ∈ U, (1/10 : ℝ)^w.length) * (T.card : ℝ)
      ((T.filter (fun r => (Nat.digits 10 r).reverse.take m ∈ U)).card : ℝ) ≤ b ∧
      ((T.filter (fun r => (Nat.digits 10 r).reverse.drop (h-m) ∈ U)).card : ℝ) ≤ b) :
    ((G.filter (fun r => ¬ InA365009 r)).card : ℝ) ≤
      (R * (99/100 : ℝ)^J + J*(2*R*δ)) * (G.card : ℝ) := by
  let I := G.image (fun r => (Nat.digits 10 r).length)
  have hi : ∀ r ∈ G, (Nat.digits 10 r).length ∈ I := fun r h => mem_image.mpr ⟨r,h,rfl⟩
  rw [← strata_total G I hi, ← strata_total _ I (fun r h => hi r (mem_filter.mp h).1),
    mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hh' : 6*(2*J + m₀ + 1) ≤ h := by
    obtain ⟨r,hg,rfl⟩ := mem_image.mp hh
    exact (hG r hg).2.2.1
  let T := G.filter (fun r => (Nat.digits 10 r).length = h)
  have eq : (G.filter (fun r => ¬ InA365009 r)).filter
      (fun r => (Nat.digits 10 r).length = h) = T.filter (fun r => ¬ InA365009 r) := by
    ext
    simp only [T,mem_filter]
    tauto
  rw [eq]
  apply stratum_loss hf hW hM hP hA hB hr hBad _ _ hh'
  · intro r hrt
    obtain ⟨hg,hl⟩ := mem_filter.mp hrt
    exact ⟨(hG r hg).2.1,hl,(hG r hg).2.2.2⟩
  · intro m hm U hu
    simpa only [hf] using hEndGlobal h m hm U hu

lemma count_ratio {G : Finset ℕ} {n : ℕ} {ε η : ℝ}
    (hε : 0 < ε) (hη : 2*ε < η) (hp : 0 < semiprimeCount n)
    (hG : ∀ r ∈ G, r ≤ n ∧ IsSemiprime r)
    (hsize : (1-ε) * (semiprimeCount n : ℝ) ≤ G.card)
    (hloss : ((G.filter (fun r => ¬ InA365009 r)).card : ℝ) ≤ ε * G.card) :
    dist ((seqCount n : ℝ) / (semiprimeCount n : ℝ)) 1 < η := by
  have hg : (G.card : ℝ) ≤ semiprimeCount n := by
    have h : G ⊆ (range (n+1)).filter IsSemiprime := by
      intro r hr
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hG r hr).1),(hG r hr).2⟩
    exact_mod_cast card_le_card h
  have hs : ((G.filter InA365009).card : ℝ) ≤ seqCount n := by
    have h : G.filter InA365009 ⊆ (range (n+1)).filter InA365009 := by
      intro r hr
      obtain ⟨hg,hi⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hG r hg).1),hi⟩
    exact_mod_cast card_le_card h
  have hu : (seqCount n : ℝ) ≤ semiprimeCount n := by
    have h : (range (n+1)).filter InA365009 ⊆ (range (n+1)).filter IsSemiprime := by
      intro r hr
      obtain ⟨hg,hi⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hg,hi.1⟩
    exact_mod_cast card_le_card h
  have htot : ((G.filter InA365009).card : ℝ) +
      ((G.filter (fun r => ¬ InA365009 r)).card : ℝ) = G.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := G) InA365009
  have hpos : 0 < (semiprimeCount n : ℝ) := by exact_mod_cast hp
  have hup := (div_le_one hpos).mpr hu
  have hlo : 1-2*ε ≤ (seqCount n : ℝ) / (semiprimeCount n : ℝ) := by
    rw [le_div_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hg hε.le]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hup)]
  linarith

lemma density_from_words (h4 : H4) (hf : ∀ w, f w = (1/10 : ℝ)^w.length)
    (hW : ∀ n w, w ∈ W n ↔ w.length = n ∧ ∀ d ∈ w, d < 10)
    (hM : ∀ n, ∑ w ∈ W n, f w = 1)
    (hP : ∀ w, P w ↔ ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
      w = l.flatMap (fun x => (Nat.digits 10 x).reverse))
    (hA : ∀ w, A w ↔ (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
      w.reverse.headD 0 ∈ [1,3,7,9])
    (hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w)
    (hLimit : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n ≥ m, ∑ w ∈ B n, f w ≤ ε) :
    Tendsto (fun n : ℕ => (seqCount n : ℝ) / (semiprimeCount n : ℝ)) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := η/3
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR,h4'⟩ := h4 ε hε
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2/R by positivity)
    (show (99/100 : ℝ) < 1 by norm_num)
  let δ := ε/2/(((J : ℝ)+1)*(2*R))
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : R * (99/100 : ℝ)^J + J*(2*R*δ) ≤ ε := by
    have h1 := (lt_div_iff₀ hR).mp hJ
    have h2 : ((J : ℝ)+1)*(2*R)*δ = ε/2 := by
      unfold δ
      exact mul_div_cancel₀ _ (by positivity)
    linarith [mul_pos hR hδ]
  obtain ⟨m₀,hm⟩ := hLimit δ hδ
  filter_upwards [h4' (6*(2*J + m₀ + 1))] with n hn
  obtain ⟨hp,G,hG,hsize,hEnds⟩ := hn
  have hl := total_loss hf hW hM hP hA hB hR hm (J := J) hG hEnds
  exact count_ratio hε (by unfold ε; linarith) hp
    (fun r hr => ⟨(hG r hr).1,(hG r hr).2.1⟩) hsize
    (hl.trans (mul_le_mul_of_nonneg_right hx (by positivity)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a365009.main := by
  intro h1 h2 h3 h4
  obtain ⟨W,hW,hM⟩ := decimal_levels
  let f := fun w : List ℕ => (1/10 : ℝ)^w.length
  let P := fun w : List ℕ => ∃ l : List ℕ, (∀ x ∈ l, IsSemiprime x) ∧
    w = l.flatMap (fun x => (Nat.digits 10 x).reverse)
  let A := fun w : List ℕ => (∀ d ∈ w, d < 10) ∧ w.headD 0 ≠ 0 ∧
    w.reverse.headD 0 ∈ [1,3,7,9]
  let B := fun n => (W n).filter (fun w => A w ∧ ¬ P w)
  have hB : ∀ n w, w ∈ B n ↔ w.length = n ∧ A w ∧ ¬ P w := by
    intro n w
    unfold B
    rw [mem_filter,hW]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1.1⟩,h.2⟩⟩
  have hf : ∀ w, f w = (1/10 : ℝ)^w.length := fun _ => rfl
  exact density_from_words h4 hf hW hM (fun _ => Iff.rfl) (fun _ => Iff.rfl) hB
    (word_limit h1 h2 h3 hf hW hM (fun _ => Iff.rfl) (fun _ => Iff.rfl) hB)

end OMA.R_oeis_a365009_R1
