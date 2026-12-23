import OMAReductions.R_oeis_a393030_R1

/-!
# A393030. A finite certificate and a middle-interval density criterion

Credit: @sturdy4days with Codex (gpt-6.3-astra). Apache-2.0.
Source: https://oeis.org/A393030, conjecture of Alberto Zanoni.
Definitions by @JeremyDevs, first reduction by @Ciphore.

The bit induction, square and cube translates, row intersections and
exceptional-set argument adapt @bjquinn's work on A393032 in PR #274826,
https://github.com/lefttosolve2/open-math-agents/blob/ab65d937a0173c29326eda255e8fbeb27226682c/reductions/oeis-a393032.R1.H2.R2.lean
Changes include the four-list criterion and its two exceptional witnesses,
a sixth-power bound on divisor counts, pairing complementary divisors,
and a sixth-root scale giving an exponent of 5/6 in a middle interval.
-/

namespace OMA.R_oeis_a393030_R1_H2_R1
open OMA.S_oeis_a393030

/-- Finite, with a kernel-checked computation in seven overlapping slices.
See the standalone proof at https://github.com/sturdy4days/open-math-agents/tree/f49e1979edced844b95d99707f0ed8f32c9f3e7c/research/a393032 -/
def H1 : Prop :=
  ∀ n : ℕ, 115000000 ≤ n → n ≤ 170000000 →
    ∃ L, Rep n L ∧ ∀ a ∈ L, 4 ≤ a.2

/-- Only missing fourth-power prefixes in the middle of a scale matter.
There is no hypothesis about exponents two or three. -/
def H2 : Prop :=
  ∀ t : ℕ, 2000 ≤ t →
    Set.ncard {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5 / 257

/-- Attaching a new term preserves the normalization when the first base
is one. The singleton case must be excluded before appending. -/
lemma extend {n b k : ℕ} {L : List (ℕ × ℕ)} (h : Rep n L) (hn : 1 < n)
    (hb : 0 < b) (hk : 1 < k) (ho : ∀ a ∈ L, a.1 < b ∧ k < a.2) :
    Rep (n + b^k) (L ++ [(b,k)]) := by
  obtain ⟨hne, hp, hpos, hs, _, hnorm⟩ := h
  refine ⟨by simp, List.pairwise_append.mpr ⟨hp, by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ho a ha
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hpos a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨hb, hk⟩
  · simp [hs]
  · intro x hx
    have he := congrArg List.length hx
    simp at he
    contradiction
  · intro x c M he
    cases L with
    | nil => contradiction
    | cons a L =>
      cases L with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        rw [he.1] at hs
        simp at hs
        omega
      | cons d L =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact hnorm x c L (by rw [he.1, he.2.1])

lemma four {n : ℕ} (f : Fin 4 → List (ℕ × ℕ)) (hf : Function.Injective f)
    (hr : ∀ i, Rep n (f i)) : ways n ≠ 3 := by
  intro h
  unfold ways at h
  have ht : {L | Rep n L}.Finite := Set.finite_of_ncard_pos (by omega)
  have hs : Set.range f ⊆ {L | Rep n L} := by
    rintro _ ⟨i, rfl⟩
    exact hr i
  have hi := Set.ncard_le_ncard hs ht
  rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin] at hi
  omega

/-- A largest feasible translate, with no real-root estimates. -/
lemma floor_pow (n k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ, b^k ≤ n ∧ n < (b+1)^k := by
  let P := fun b : ℕ => b^k ≤ n
  let b := Nat.findGreatest P n
  have hb : P b := Nat.findGreatest_spec (m := 0) (Nat.zero_le n)
    (by simp [P, Nat.zero_pow hk])
  refine ⟨b, hb, ?_⟩
  by_contra! h
  have hle := le_trans (Nat.le_pow hk) h
  exact Nat.findGreatest_is_greatest (P := P) (k := b+1) (by exact Nat.lt_succ_self b) hle h

lemma end_eq {α : Type} {L M : List α} {x y : α}
    (he : L ++ [x] = M ++ [y]) : x = y := by
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have ha := List.append_inj_right he (by omega)
  exact (List.cons.inj ha).1

/-- Bit zero represents an empty sum. Bit one represents a leading one,
whose exponent is chosen only when the first larger base is attached. -/
lemma start_bit {n : ℕ} (h : Nat.testBit 3 n = true) : n ≤ 1 := by
  have hh := Nat.testBit_two_pow_sub_one 2 n
  change Nat.testBit 3 n = decide (n < 2) at hh
  rw [h, eq_comm, decide_eq_true_eq] at hh
  omega

lemma bit_window {a l w n : ℕ} (h : a >>> l = (1 <<< w) - 1)
    (hl : l ≤ n) (hu : n < l+w) : a.testBit n = true := by
  have he := congrArg (fun x : ℕ => x.testBit (n-l)) h
  change (a >>> l).testBit (n-l) = Nat.testBit ((1 <<< w)-1) (n-l) at he
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hl, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, decide_eq_true (show n-l < w by omega)] at he
  exact he

/-- One transition, including both cases involving the empty prefix. -/
lemma place {r b e : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e)
    (h : r ≤ 1 ∨ ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 < b ∧ e < a.2) :
    ∃ L, Rep (r + b^e) (L ++ [(b,e)]) ∧
      ∀ a ∈ L ++ [(b,e)], a.1 ≤ b ∧ e ≤ a.2 := by
  by_cases hr : r ≤ 1
  · interval_cases r
    · refine ⟨[], ?_, ?_⟩
      · simp [OMA.S_oeis_a393030.Rep, show 0 < b by omega, show 1 < e by omega, show b ≠ 1 by omega]
      · simp
    · refine ⟨[(1,e+1)], ?_, ?_⟩
      · simp [OMA.S_oeis_a393030.Rep, show 0 < b by omega, show 1 < b by omega, show 1 < e by omega,
          show 1 < e+1 by omega]
        intro x a z M hx _ hz _
        omega
      · simp [show 1 ≤ b by omega]
  obtain ⟨L,hL,hB⟩ := h.resolve_left hr
  refine ⟨L, extend hL (by omega) (by omega) he hB, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact ⟨(hB a ha).1.le, (hB a ha).2.le⟩
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨le_rfl,le_rfl⟩

/- Rows use bases through i+1 and exponents at least 20-j.
Either skip the base, skip the exponent, or take their common corner.
Only soundness of set bits is needed. -/
set_option maxHeartbeats 1400000 in
lemma prefix_bits (F : ℕ → ℕ → ℕ)
    (h0 : ∀ j, F 0 j = 3) (h1 : ∀ i, F (i+1) 0 = 3)
    (step : ∀ i j, F (i+1) (j+1) =
      let v := (i+2)^(19-j)
      if v ≤ 12500000 then F i (j+1) ||| F (i+1) j |||
        (((F i j) <<< v) &&& ((1 <<< 12500001)-1)) else F i (j+1)) :
    ∀ i j : ℕ, j ≤ 17 → ∀ n : ℕ, (F i j).testBit n = true →
      n ≤ 1 ∨ ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ i+1 ∧ 20-j ≤ a.2 := by
  intro i
  induction i with
  | zero =>
    intro j _ n hn
    rw [h0] at hn
    exact Or.inl (start_bit hn)
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      intro _ n hn
      rw [h1] at hn
      exact Or.inl (start_bit hn)
    | succ j jh =>
      intro hj n hn
      have skip (hh : (F i (j+1)).testBit n = true) :
          n ≤ 1 ∨ ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ i+1+1 ∧ 20-(j+1) ≤ a.2 := by
        rcases ih _ hj n hh with h | ⟨L, hL, hB⟩
        · exact Or.inl h
        exact Or.inr ⟨L,hL,fun a ha => ⟨Nat.le_succ_of_le (hB a ha).1,(hB a ha).2⟩⟩
      rw [step] at hn
      dsimp only at hn
      split at hn
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
          Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
          decide_eq_true_eq] at hn
        rcases hn with (h|h) | ⟨⟨hle, h⟩,_⟩
        · exact skip h
        · rcases jh (by omega) n h with h' | ⟨L,hL,hB⟩
          · exact Or.inl h'
          exact Or.inr ⟨L,hL,fun a ha => ⟨(hB a ha).1, by have := (hB a ha).2; omega⟩⟩
        · have old := ih j (by omega) _ h
          have input : n - (i+2)^(19-j) ≤ 1 ∨
              ∃ L, Rep (n - (i+2)^(19-j)) L ∧ ∀ a ∈ L, a.1 < i+2 ∧ 19-j < a.2 := by
            rcases old with h' | ⟨L,hL,hB⟩
            · exact Or.inl h'
            exact Or.inr ⟨L,hL,fun a ha => by have := hB a ha; omega⟩
          obtain ⟨L,hL,hB⟩ := place (by omega) (by omega) input
          rw [Nat.sub_add_cancel hle] at hL
          exact Or.inr ⟨_,hL,fun a ha => by have := hB a ha; omega⟩
      · exact skip hn

/-- T i h is a lower certificate for h+1 different final squares of
bases through i+1. Inserting the new base cannot create a duplicate. -/
lemma square_bits (F T : ℕ → ℕ → ℕ)
    (sound : ∀ i n : ℕ, (F i 17).testBit n = true →
      n ≤ 1 ∨ ∃ L, Rep n L ∧ ∀ a ∈ L, a.1 ≤ i+1 ∧ 3 ≤ a.2)
    (start : ∀ h, T 0 h = 0)
    (step : ∀ i h, T (i+1) h =
      let S := ((F (min i 64) 17 &&& ((1 <<< 257156)-1)) <<< ((i+2)^2)) &&& ((1 <<< 257156)-1)
      T i h ||| (if h = 0 then S else S &&& T i (h-1))) :
    ∀ i h n : ℕ, (T i h).testBit n = true →
      ∃ s : Finset ℕ, s.card = h+1 ∧
        ∀ b ∈ s, b ≤ i+1 ∧ ∃ L, Rep n (L ++ [(b,2)]) := by
  intro i
  induction i with
  | zero =>
    intro h n hn
    simp [start] at hn
  | succ i ih =>
    intro h n hn
    rw [step] at hn
    dsimp only at hn
    rw [Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with ht|ht
    · obtain ⟨s,hs,hb⟩ := ih h n ht
      exact ⟨s, hs, fun b hmem => ⟨Nat.le_succ_of_le (hb b hmem).1, (hb b hmem).2⟩⟩
    have placed (hn' : (((F (min i 64) 17 &&& ((1 <<< 257156)-1)) <<< ((i+2)^2)) &&& ((1 <<< 257156)-1)).testBit n = true) :
        ∃ L, Rep n (L ++ [(i+2,2)]) := by
      rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at hn'
      have hbit := hn'.1.2
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      have hold := sound (min i 64) _ hbit.1
      have input : n - (i+2)^2 ≤ 1 ∨ ∃ L, Rep (n - (i+2)^2) L ∧
          ∀ a ∈ L, a.1 < i+2 ∧ 2 < a.2 := by
        rcases hold with h' | ⟨L,hL,hB⟩
        · exact Or.inl h'
        exact Or.inr ⟨L,hL,fun a ha => by have := hB a ha; omega⟩
      obtain ⟨L,hL,_⟩ := place (by omega) (by omega) input
      rw [Nat.sub_add_cancel hn'.1.1] at hL
      exact ⟨L,hL⟩
    cases h with
    | zero =>
      rw [if_pos rfl] at ht
      refine ⟨{i+2}, by simp, ?_⟩
      intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      exact ⟨le_rfl, placed ht⟩
    | succ h =>
      rw [if_neg (Nat.succ_ne_zero h), Nat.testBit_and, Bool.and_eq_true] at ht
      obtain ⟨s,hs,hb⟩ := ih h n ht.2
      have fresh : i+2 ∉ s := fun hmem => by have := (hb _ hmem).1; omega
      refine ⟨insert (i+2) s, by rw [Finset.card_insert_of_notMem fresh,hs], ?_⟩
      intro b hmem
      rcases Finset.mem_insert.mp hmem with rfl|h'
      · exact ⟨le_rfl, placed ht.1⟩
      exact ⟨Nat.le_succ_of_le (hb b h').1,(hb b h').2⟩

lemma four_of_finset {n : ℕ} (s : Finset ℕ) (hs : s.card = 4)
    (h : ∀ b ∈ s, ∃ L, Rep n (L ++ [(b,2)])) :
    ∃ f : Fin 4 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  let g : Fin 4 ≃ ↥s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have hex (i : Fin 4) := h (g i).val (g i).property
  choose F hF using hex
  refine ⟨fun i => F i ++ [((g i).val, 2)], ?_, hF⟩
  intro i j he
  exact g.injective (Subtype.ext (congrArg Prod.fst (end_eq he)))

/-- Finite form of the normalization test. -/
lemma list_cert (n : ℕ) (A : Fin 4 → List (ℕ × ℕ))
    (h : ∀ i j, A i = A j → i = j)
    (hv : ∀ i, let L := A i
      L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
      (∀ a ∈ L, 0 < a.1 ∧ 1 < a.2) ∧
      (L.map (fun a => a.1 ^ a.2)).sum = n ∧
      (match L with
      | [] => false
      | [a] => decide (a.1 ≠ 1)
      | a :: b :: _ => decide (a.1 ≠ 1 ∨ a.2 = b.2+1)) = true) :
    ∃ f : Fin 4 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  refine ⟨A, fun {i j} => h i j, ?_⟩
  intro i
  obtain ⟨hp,ho,hs,hn⟩ := hv i
  refine ⟨?_, hp, ho, hs, ?_, ?_⟩
  · intro he
    rw [he] at hn
    contradiction
  · intro x he
    rw [he] at hn
    contradiction
  · intro x b M he
    rw [he] at hn
    simp at hn
    exact hn

/-- Only three final squares occur in each case. Two different prefixes can
lead to the same final square. The lists themselves must be compared. -/
lemma special (n : ℕ) (h : n = 1862 ∨ n = 1990) :
    ∃ f : Fin 4 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  rcases h with rfl|rfl
  · exact list_cert _ (fun i => [
      [(2,8),(4,4),(5,3),(35,2)], [(2,9),(5,3),(35,2)],
      [(1,9),(2,8),(3,5),(5,4),(8,3),(15,2)],
      [(1,10),(2,9),(3,5),(4,4),(9,3),(11,2)]
      ].get i) (by decide +kernel) (by decide +kernel)
  · exact list_cert _ (fun i => [
      [(2,4),(5,3),(43,2)], [(2,10),(5,3),(29,2)],
      [(4,5),(5,3),(29,2)], [(1,7),(2,6),(3,5),(5,4),(6,3),(29,2)]
      ].get i) (by decide +kernel) (by decide +kernel)

/- The two small finite tests are kernel computations. Bits for 1862
and 1990 are handled by explicit lists because only three distinct final
squares occur there. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
lemma certified : (
    ∀ n : ℕ, 1800 ≤ n → n < 257156 →
    ∃ f : Fin 4 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i)) ∧
    (∀ r : ℕ, 234656 ≤ r → r ≤ 12500000 →
    ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 ≤ 65 ∧ 3 ≤ a.2) := by
  let F := Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun _ => 3)
    (fun i prev => Nat.rec (motive := fun _ => ℕ) 3
      (fun j top =>
        let v := (i+2)^(19-j)
        if v ≤ 12500000 then
          prev (j+1) ||| top ||| (((prev j) <<< v) &&& ((1 <<< 12500001)-1))
        else prev (j+1)))
  let T := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun i prev h =>
      let S := ((F (min i 64) 17 &&& ((1 <<< 257156)-1)) <<< ((i+2)^2)) &&& ((1 <<< 257156)-1)
      prev h ||| (if h = 0 then S else S &&& prev (h-1)))
  have verified : ((F 64 17) >>> 234656 = (1 <<< 12265345) - 1) ∧
      ((T 59 3 ||| (1 <<< 1862) ||| (1 <<< 1990)) >>> 1800 = (1 <<< 255356) - 1) := by
    unfold T F
    decide +kernel
  have hF := prefix_bits F (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  constructor
  · intro n hl hu
    have ht := bit_window verified.2 (n := n) hl (by omega)
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
      Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow (n := 1862), Nat.testBit_two_pow (n := 1990),
      decide_eq_true_eq, decide_eq_true_eq] at ht
    rcases ht with (ht|ht)|ht
    · obtain ⟨s,hs,hb⟩ := square_bits F T (fun i => hF i 17 le_rfl) (fun _ => rfl)
        (fun _ _ => rfl) 59 3 n ht
      exact four_of_finset s hs (fun a ha => (hb a ha).2)
    · exact special n (Or.inl ht.symm)
    · exact special n (Or.inr ht.symm)
  · intro n hl hu
    have ht := bit_window verified.1 (n := n) hl (by omega)
    exact (hF 64 17 le_rfl n ht).resolve_left (by omega)

/-- For a prefix window [lo,hi], use the four adjacent squares ending
at floor(sqrt(n-lo)). Their final bases distinguish the four lists. -/
lemma square_window (lo hi B M n : ℕ) (hlo : 1 < lo)
    (hgap : lo + 8 * M + 1 ≤ hi)
    (hw : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 ≤ B ∧ 3 ≤ a.2)
    (hl : lo + (B + 4)^2 ≤ n) (hu : n ≤ M^2) :
    ways n ≠ 3 := by
  obtain ⟨b, hb, hnext⟩ := floor_pow (n - lo) 2 (by decide)
  have hbl : B + 4 ≤ b := by
    by_contra! hh
    have : (b+1)^2 ≤ (B+4)^2 := Nat.pow_le_pow_left hh 2
    omega
  have hbu : b ≤ M := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith [Nat.sub_le n lo]
  have h : ∀ i : Fin 4, ∃ L, Rep n (L ++ [(b - i.val, 2)]) := by
    intro i
    let s := b - i.val
    have hs : B < s := by dsimp [s]; omega
    have hsq := Nat.pow_le_pow_left (show s ≤ b by dsimp [s]; omega) 2
    have hlow : lo ≤ n - s^2 := by omega
    have hhigh : n - s^2 ≤ hi := by
      have hdist : (b+1)^2 ≤ s^2 + 8*b + 1 := by
        have hj : b ≤ s + 3 := by dsimp [s]; omega
        have hsb : s ≤ b := by dsimp [s]; omega
        nlinarith [Nat.mul_le_mul_right (b+s) hj]
      omega
    obtain ⟨L, hL, hbound⟩ := hw _ hlow hhigh
    have he := extend (b := s) (k := 2) hL (by omega) (by omega) (by decide)
      (fun a ha => ⟨lt_of_le_of_lt (hbound a ha).1 hs, (hbound a ha).2⟩)
    rw [Nat.sub_add_cancel (by omega : s^2 ≤ n)] at he
    exact ⟨L, he⟩
  choose F hF using h
  refine four (fun i => F i ++ [(b - i.val, 2)]) ?_ hF
  intro i j h
  have := congrArg Prod.fst (end_eq h)
  simp only at this
  exact Fin.ext (by omega)

/-- A base bound follows from the fourth-power condition alone. -/
lemma power_bound {r B : ℕ} {L : List (ℕ × ℕ)}
    (h : Rep r L) (hp : ∀ a ∈ L, 4 ≤ a.2) (hr : r < B^4) :
    ∀ a ∈ L, a.1 < B := by
  intro a ha
  have hm : a.1 ^ a.2 ∈ L.map (fun x => x.1 ^ x.2) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hl := List.le_sum_of_mem hm
  rw [h.2.2.2.1] at hl
  exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    (lt_of_le_of_lt ((Nat.pow_le_pow_right (h.2.2.1 a ha).1 (hp a ha)).trans hl) hr)

lemma cube_window (h : H1) (m : ℕ) (hl : 116520875 ≤ m)
    (hu : m ≤ 78627713767) :
    ∃ L, Rep m L ∧ ∀ a ∈ L, a.1 ≤ 4281 ∧ 3 ≤ a.2 := by
  obtain ⟨c, hc, hn⟩ := floor_pow (m - 115000000) 3 (by decide)
  have hcl : 114 < c := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show c+1 ≤ 115 by omega) 3
    omega
  have hcu : c ≤ 4281 := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show 4282 ≤ c by omega) 3
    omega
  have hg : (c+1)^3 ≤ c^3 + 55000000 := by
    nlinarith [Nat.pow_le_pow_left hcu 2]
  obtain ⟨L, hr, hb⟩ := h (m - c^3) (by omega) (by omega)
  have hbase := power_bound hr hb (B := 115) (by omega)
  have hs := extend (b := c) (k := 3) hr (by omega) (by omega) (by decide)
    (fun a ha => ⟨by have := hbase a ha; omega, hb a ha⟩)
  rw [Nat.sub_add_cancel (by omega : c^3 ≤ m)] at hs
  refine ⟨_, hs, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have := hb a ha
    have := hbase a ha
    omega
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨hcu, le_rfl⟩

/-- Unconditional exclusion from 1800 through one trillion. -/
theorem initial (n : ℕ) (hl : 1800 ≤ n) (hu : n ≤ 1000000000000) : ways n ≠ 3 := by
  obtain ⟨h₁,h₂⟩ := certified
  by_cases ha : n < 257156
  · obtain ⟨f,hf,hr⟩ := h₁ n hl ha
    exact four f hf hr
  exact square_window 234656 12500000 65 1000000 n
    (by decide) (by decide) h₂ (by omega) hu

/-- Only the higher prefix test remains through 2000⁶. -/
theorem finite_bridge (h₃ : H1) (n : ℕ)
    (hl : 1800 ≤ n) (hu : n ≤ 2000^6) : ways n ≠ 3 := by
  by_cases hb : n ≤ 1000000000000
  · exact initial n hl hb
  exact square_window 116520875 78627713767 4281 8000000000 n
    (by decide) (by decide) (cube_window h₃) (by omega) hu

lemma attach_two {r c b : ℕ} {L : List (ℕ × ℕ)} (h : Rep r L)
    (hr : 1 < r) (hc : 0 < c) (hcb : c < b)
    (ho : ∀ a ∈ L, a.1 < c ∧ 4 ≤ a.2) :
    Rep (r + c^3 + b^2) ((L ++ [(c,3)]) ++ [(b,2)]) := by
  have h' := extend (k := 3) h hr hc (by decide) ho
  refine extend h' (by omega) (by omega) (by decide) ?_
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have := ho a ha
    omega
  · obtain rfl := List.mem_singleton.mp ha
    exact ⟨hcb, show 2 < 3 by decide⟩

/- On the sixth-root scale the cost of one row intersection must be linear.
The table gives upper bounds on 20 times the local maximum of (k+1)^6/p^k.
Keeping the denominator until after multiplication saves almost a factor two. -/
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
lemma divisors_six (m : ℕ) (hm : m ≠ 0) :
    m.divisors.card ^ 6 ≤ 144 ^ 6 * m := by
  let C := fun p : ℕ =>
    match p with
    | 2 => 41519 | 3 => 3859 | 5 => 656 | 7 => 298
    | 11 => 121 | 13 => 99 | 17 => 76 | 19 => 68 | 23 => 56
    | 29 => 45 | 31 => 42 | 37 => 35 | 41 => 32 | 43 => 30
    | 47 => 28 | 53 => 25 | 59 => 22 | 61 => 21 | _ => 20
  have outside (p : ℕ) (hp : 64 ≤ p) : C p = 20 := by
    unfold C
    split <;> omega
  have lower (p : ℕ) : 20 ≤ C p := by
    by_cases h : p < 64
    · exact (show ∀ q : Fin 64, 20 ≤ C q.val by unfold C; decide +kernel) ⟨p,h⟩
    · rw [outside p (by omega)]
  have small : ∀ p : Fin 64, p.val.Prime →
      ∀ k : Fin 9, 20 * (k.val+1)^6 ≤ C p.val * p.val^k.val := by
    unfold C
    decide +kernel
  have bound (p : ℕ) (hp : p.Prime) (k : ℕ) : 20 * (k+1)^6 ≤ C p * p^k := by
    induction k with
    | zero => simpa using lower p
    | succ k ih =>
      have step (h : (k+1+1)^6 ≤ p * (k+1)^6) :
          20 * (k+1+1)^6 ≤ C p * p^(k+1) := by
        calc
          _ ≤ 20 * (p * (k+1)^6) := Nat.mul_le_mul_left _ h
          _ = p * (20 * (k+1)^6) := by ring
          _ ≤ p * (C p * p^k) := Nat.mul_le_mul_left _ ih
          _ = _ := by ring
      by_cases hs : p < 64
      · by_cases h : k < 8
        · exact small ⟨p,hs⟩ hp ⟨k+1,by omega⟩
        apply step
        refine le_trans ?_ (Nat.mul_le_mul_right _ hp.two_le)
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
        rw [ha]
        linarith only [Nat.zero_le a, Nat.zero_le (a^2), Nat.zero_le (a^3),
          Nat.zero_le (a^4), Nat.zero_le (a^5), Nat.zero_le (a^6)]
      · apply step
        have hh := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 6
        rw [mul_pow] at hh
        exact hh.trans (Nat.mul_le_mul_right _ (show 2^6 ≤ p by omega))
  let P := m.primeFactors
  let R := Finset.range 64
  let I := P ∩ R
  have hi : I ⊆ R := Finset.inter_subset_right
  have hp : I ⊆ P := Finset.inter_subset_left
  have cc : (∏ p ∈ R, C p) ≤ 144^6 * (∏ _ ∈ R, (20 : ℕ)) := by
    unfold R C
    decide +kernel
  have total : (∏ p ∈ P, C p) ≤ 144^6 * (∏ _ ∈ P, (20 : ℕ)) := by
    have rest : (∏ p ∈ P \ I, C p) = ∏ _ ∈ P \ I, (20 : ℕ) := by
      refine Finset.prod_congr rfl fun p h => outside p ?_
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
      by_contra! h
      exact h₂ (Finset.mem_inter.mpr ⟨h₁, Finset.mem_range.mpr h⟩)
    have ie : (∏ p ∈ I, C p) ≤ 144^6 * (∏ _ ∈ I, (20 : ℕ)) := by
      have rpos : 0 < ∏ _ ∈ R \ I, (20 : ℕ) := Finset.prod_pos fun _ _ => by decide
      apply Nat.le_of_mul_le_mul_left _ rpos
      calc
        _ ≤ (∏ p ∈ R \ I, C p) * ∏ p ∈ I, C p :=
          Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun p _ => lower p)
        _ = ∏ p ∈ R, C p := Finset.prod_sdiff hi
        _ ≤ 144^6 * (∏ _ ∈ R, (20 : ℕ)) := cc
        _ = _ := by rw [← Finset.prod_sdiff hi, mul_left_comm]
    rw [← Finset.prod_sdiff hp, rest, ← Finset.prod_sdiff (f := fun _ => (20 : ℕ)) hp,
      mul_left_comm (144^6)]
    exact Nat.mul_le_mul_left _ ie
  have pos : 0 < ∏ _ ∈ P, (20 : ℕ) := Finset.prod_pos fun _ _ => by decide
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  unfold P at *
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, C p * p^m.factorization p :=
      Finset.prod_le_prod' fun p hp' => bound p (Nat.prime_of_mem_primeFactors hp') _
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm]
      exact (Nat.mul_le_mul_right _ total).trans_eq (by ring)

/-- Each collision gives TWO different divisors, the sum and difference
of the two positive square bases. Either divisor recovers the collision. -/
lemma row_overlap (B : Finset ℕ) (pos : ∀ a ∈ B, 0 < a) (u v : ℕ) (h : u < v) :
    2 * ((B.image fun b => b^2+u) ∩ (B.image fun a => a^2+v)).card ≤
      (v-u).divisors.card := by
  let D := (v-u).divisors
  let P := D.filter fun d => d < (v-u)/d
  let Q := D.filter fun d => (v-u)/d < d
  let S := (B.image fun b => b^2+u) ∩ (B.image fun a => a^2+v)
  let f := fun d : ℕ => (((v-u)/d + d)/2)^2 + u
  have both (x : ℕ) (hx : x ∈ S) : x ∈ P.image f ∧ x ∈ Q.image f := by
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hu
    obtain ⟨a,ha',ha⟩ := Finset.mem_image.mp hv
    have hap := pos a ha'
    have hab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have hd : v-u = (b+a) * (b-a) := by rw [← Nat.sq_sub_sq]; omega
    have hp : (v-u)/(b-a) = b+a := by rw [hd, Nat.mul_div_cancel _ (by omega)]
    have hq : (v-u)/(b+a) = b-a := by rw [hd, Nat.mul_div_cancel_left _ (by omega)]
    constructor
    · refine Finset.mem_image.mpr ⟨b-a, Finset.mem_filter.mpr ⟨?_,by omega⟩, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨hd ▸ dvd_mul_left _ _, by omega⟩
      · dsimp [f]
        rw [hp, show (b+a+(b-a))/2 = b by omega,hb]
    · refine Finset.mem_image.mpr ⟨b+a, Finset.mem_filter.mpr ⟨?_,by omega⟩, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨hd ▸ dvd_mul_right _ _, by omega⟩
      · dsimp [f]
        rw [hq, show (b-a+(b+a))/2 = b by omega,hb]
  have left : S.card ≤ P.card :=
    (Finset.card_le_card (show S ⊆ P.image f from fun x hx => (both x hx).1)).trans Finset.card_image_le
  have right : S.card ≤ Q.card :=
    (Finset.card_le_card (show S ⊆ Q.image f from fun x hx => (both x hx).2)).trans Finset.card_image_le
  have dis : Disjoint P Q := Finset.disjoint_left.mpr fun _ p q =>
    (Finset.mem_filter.mp p).2.not_gt (Finset.mem_filter.mp q).2
  have incl : P ∪ Q ⊆ D := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have card := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis] at card
  change 2 * S.card ≤ D.card
  omega

lemma many_rows (B : Finset ℕ) (c : ℕ → ℕ) (K W L : ℕ)
    (pos : ∀ a ∈ B, 0 < a)
    (inc : StrictMono c)
    (sep : ∀ i j, i < j → j < K → (c j - c i).divisors.card ≤ 2*L)
    (reserve : W + K * L ≤ B.card) :
    K * W ≤ ((Finset.range K).biUnion fun i => B.image (fun b => b^2+c i)).card := by
  let R := fun i => B.image fun b => b^2+c i
  let U := fun k => (Finset.range k).biUnion R
  suffices h : ∀ k, k ≤ K → k * W ≤ (U k).card by exact h _ le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have full : (R k).card = B.card := by
      refine Finset.card_image_iff.mpr ?_
      intro x hx y hy e
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel e)
    have small : (U k ∩ R k).card ≤ K * L := by
      have cover : U k ∩ R k ⊆ (Finset.range k).biUnion (fun i => R i ∩ R k) := by
        intro x hx
        obtain ⟨hu,hr⟩ := Finset.mem_inter.mp hx
        obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hx,hr⟩⟩
      refine (Finset.card_le_card cover).trans ?_
      apply le_trans (Finset.card_biUnion_le_card_mul _ _ L ?_)
      · rw [Finset.card_range]; exact Nat.mul_le_mul_right L (by omega)
      · intro i hi
        have lt := Finset.mem_range.mp hi
        have h := (row_overlap B pos _ _ (inc lt)).trans (sep i k lt hk)
        unfold R
        omega
    have next : U (k+1) = U k ∪ R k := by
      dsimp [U]
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have cr := Finset.card_union_add_card_inter (U k) (R k)
    rw [next, Nat.succ_mul]
    omega

/- Squares in a half-length block and cubes in a 1/64-length block.
Their sums leave fourth-power remainders well inside the scale. -/
set_option maxHeartbeats 2400000 in
lemma many_sums (t : ℕ) (ht : 2000 ≤ t) :
    ∃ S : Finset ℕ, t^5 ≤ 256*S.card ∧
      ∀ a ∈ S, ∃ b c : ℕ, a = b^2 + c^3 ∧
        c < b ∧ (t+1)^6 < c^4 ∧ 13*t^6 ≤ 100*a ∧ 8*a ≤ 7*t^6 := by
  let B := (Finset.range (t^3/2)).image fun j => 3*t^3/8 + j
  let f := fun j : ℕ => (t^2/40+j)^3
  let K := t^2/64 + 1
  let W := t^3/4 + 1
  let S := (Finset.range K).biUnion fun j => B.image fun b => b^2 + f j
  have t2 : 4000000 ≤ t^2 := Nat.pow_le_pow_left ht 2
  have t3 : 2000*t^2 ≤ t^3 := by linarith only [Nat.mul_le_mul_right (t^2) ht]
  have pos : ∀ b ∈ B, 0 < b := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    omega
  have inc : StrictMono f := fun i j h => Nat.pow_lt_pow_left (Nat.add_lt_add_left h _) (by decide)
  have sep : ∀ i j, i < j → j < K → (f j - f i).divisors.card ≤ 2*(15*t) := by
    intro i j hij hj
    have hj' : 24*(t^2/40+j) ≤ t^2 := by unfold K at hj; omega
    have hgap : 24^3 * (f j - f i) ≤ t^6 := by
      calc
        _ ≤ 24^3 * f j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (24*(t^2/40+j))^3 := (mul_pow _ _ _).symm
        _ ≤ (t^2)^3 := Nat.pow_le_pow_left hj' 3
        _ = _ := by ring
    have he := divisors_six _ (Nat.sub_ne_zero_of_lt (inc hij))
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    linarith only [he, hgap, Nat.zero_le (t^6)]
  have reserve : W + K*(15*t) ≤ B.card := by
    have hb : B.card = t^3/2 := by
      unfold B
      rw [Finset.card_image_iff.mpr, Finset.card_range]
      exact fun x _ y _ h => Nat.add_left_cancel h
    have hk : 64*K ≤ t^2 + 64 := by unfold K; omega
    have small : 4000000*t ≤ t^3 := by linarith only [Nat.mul_le_mul_right t t2]
    have kl : 64*(K*(15*t)) ≤ 15*t^3 + 960*t := by
      linarith only [Nat.mul_le_mul_right (15*t) hk]
    unfold W
    omega
  refine ⟨S, ?_, ?_⟩
  · have lower : K*W ≤ S.card := many_rows B f K W _ pos inc sep reserve
    have hk : t^2 ≤ 64*K := by unfold K; omega
    have hw : t^3 ≤ 4*W := by unfold W; omega
    linarith only [lower, Nat.mul_le_mul hk hw]
  intro a ha
  obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp ha
  have hi' : i ≤ t^2 / 64 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hbi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hj' := Finset.mem_range.mp hj
  let b := 3*t^3/8 + j
  let c := t^2/40 + i
  have b₁ : 37*t^3 ≤ 100*b := by unfold b; omega
  have b₂ : 8*b ≤ 7*t^3 := by unfold b; omega
  have c₁ : t^2 ≤ 41*c := by unfold c; omega
  have c₂ : 24*c ≤ t^2 := by unfold c; omega
  change ∃ x y, b^2+c^3 = x^2+y^3 ∧ x > y ∧ (t+1)^6 < y^4 ∧
    13*t^6 ≤ 100*(b^2+c^3) ∧ 8*(b^2+c^3) ≤ 7*t^6
  refine ⟨b,c,rfl,by omega, ?_, ?_, ?_⟩
  · have h0 : 100*(t+1) ≤ 101*t := by omega
    linarith only [Nat.pow_le_pow_left h0 6, Nat.pow_le_pow_left c₁ 4,
      Nat.mul_le_mul_right (t^6) t2, show 0 < t^6 by positivity]
  · linarith only [Nat.pow_le_pow_left b₁ 2, Nat.zero_le (t^6), Nat.zero_le (c^3)]
  · linarith only [Nat.pow_le_pow_left b₂ 2, Nat.pow_le_pow_left c₂ 3, Nat.zero_le (t^6)]

/-- Without the finite assumption, every counterexample at this scale
forces a large number of missing fourth-power prefixes in the middle. -/
lemma many_missing (n t : ℕ) (ht : 2000 ≤ t)
    (hl : t^6 ≤ n) (hu : n < (t+1)^6) (bad : ways n = 3) :
    t^5 ≤ 256 * (Set.ncard {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} + 3) := by
  obtain ⟨S, size, hs⟩ := many_sums t ht
  let E := {r : ℕ | t^6 ≤ 8*r ∧ 8*r ≤ 7*t^6 ∧ ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2}
  let A := {L | Rep n L}
  let f := fun L : List (ℕ × ℕ) => (L.dropLast.dropLast.map (fun a => a.1 ^ a.2)).sum
  have hE : E.Finite := (Set.finite_Iic (t^6)).subset (by
    intro r hr
    change r ≤ t^6
    have := hr.2.1
    omega)
  have hA : A.ncard = 3 := bad
  have hf : A.Finite := Set.finite_of_ncard_pos (by omega)
  have tn : 1000 * n ≤ 1004 * t^6 := by
    have h : 2000*(t+1) ≤ 2001*t := by omega
    linarith only [Nat.pow_le_pow_left h 6, hu, Nat.zero_le (t^6)]
  have big : 2000^6 ≤ t^6 := Nat.pow_le_pow_left ht 6
  let R := S.image (fun a => n-a)
  have card : R.card = S.card := by
    refine Finset.card_image_iff.mpr ?_
    intro x hx y hy hxy
    obtain ⟨_,_,_,_,_,_,hx'⟩ := hs x hx
    obtain ⟨_,_,_,_,_,_,hy'⟩ := hs y hy
    dsimp at hxy
    omega
  have sub : (↑R : Set ℕ) ⊆ E ∪ (f '' A) := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b,c,he,lt,large,away,room⟩ := hs a ha
    by_cases h : ∃ L, Rep (n-a) L ∧ ∀ x ∈ L, 4 ≤ x.2
    · obtain ⟨L,hL,hB⟩ := h
      have hc : n-a < c^4 := by omega
      have base := power_bound hL hB hc
      have cpos : 0 < c := by
        by_contra! hn
        rw [show c = 0 by omega] at hc
        simp at hc
      have hh := attach_two (c := c) (b := b) hL (by omega) cpos lt
        (fun x hx => ⟨base x hx, hB x hx⟩)
      rw [show n-a+c^3+b^2 = n by omega] at hh
      right
      refine ⟨_,hh,?_⟩
      dsimp only [f]
      rw [List.dropLast_concat, List.dropLast_concat]
      exact hL.2.2.2.1
    · exact Or.inl ⟨by omega, by omega, h⟩
  have hcnt := Set.ncard_le_ncard sub (hE.union (hf.image f))
  rw [Set.ncard_coe_finset, card] at hcnt
  exact size.trans (Nat.mul_le_mul_left 256
    (hcnt.trans ((Set.ncard_union_le _ _).trans
       (Nat.add_le_add_left ((Set.ncard_image_le hf).trans hA.le) _))))

theorem main : H1 → H2 → OMA.R_oeis_a393030_R1.H2 := by
  intro finitePart density n bad
  by_contra! late
  by_cases small : n ≤ 2000^6
  · exact finite_bridge finitePart n (by omega) small bad
  obtain ⟨t,hl,hu⟩ := floor_pow n 6 (by decide)
  have ht : 2000 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ 2000 by omega) 6
    omega
  have holes := many_missing n t ht hl hu bad
  have few := density t ht
  have large : 2000^5 ≤ t^5 := Nat.pow_le_pow_left ht 5
  omega

end OMA.R_oeis_a393030_R1_H2_R1
