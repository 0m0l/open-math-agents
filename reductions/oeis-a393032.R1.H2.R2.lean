import OMAReductions.R_oeis_a393032_R1

/-!
# Six representations from square and cube translates

Credit: @bjquinn
Source: https://oeis.org/A393032

We certify six representations for the small block and one prefix per
integer in the first window by kernel reduction. A larger fourth-power
window would propagate this through 10²⁴. Beyond that point a putative
counterexample forces a large set of missing prefixes. We bound
the collisions between square and cube sums using divisor counts.
The final estimate uses the natural 5/6 exponent for this set of sums.
-/

namespace OMA.R_oeis_a393032_R1_H2_R2
open OMA.S_oeis_a393032

/-- One prefix per integer in the fourth-power window. -/
def H1 : Prop :=
  ∀ r : ℕ, 115000000 ≤ r → r ≤ 2000000000 →
    ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2

/-- A quantitative exceptional-set estimate for the same prefix problem.
No restriction is placed on the locations of the missing integers. -/
def H2 : Prop :=
  ∀ t : ℕ, 10000 ≤ t →
    Set.ncard {r : ℕ | r ≤ (t+1)^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5 / 39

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

lemma six {n : ℕ} (f : Fin 6 → List (ℕ × ℕ)) (hf : Function.Injective f)
    (hr : ∀ i, Rep n (f i)) : ways n ≠ 5 := by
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
      · simp [OMA.S_oeis_a393032.Rep, show 0 < b by omega, show 1 < e by omega, show b ≠ 1 by omega]
      · simp
    · refine ⟨[(1,e+1)], ?_, ?_⟩
      · simp [OMA.S_oeis_a393032.Rep, show 0 < b by omega, show 1 < b by omega, show 1 < e by omega,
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

lemma six_of_finset {n : ℕ} (s : Finset ℕ) (hs : s.card = 6)
    (h : ∀ b ∈ s, ∃ L, Rep n (L ++ [(b,2)])) :
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  let g : Fin 6 ≃ ↥s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  have hex (i : Fin 6) := h (g i).val (g i).property
  choose F hF using hex
  refine ⟨fun i => F i ++ [((g i).val, 2)], ?_, hF⟩
  intro i j he
  exact g.injective (Subtype.ext (congrArg Prod.fst (end_eq he)))

/-- Finite form of the normalization test. -/
lemma list_cert (n : ℕ) (A : Fin 6 → List (ℕ × ℕ))
    (h : ∀ i j, A i = A j → i = j)
    (hv : ∀ i, let L := A i
      L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
      (∀ a ∈ L, 0 < a.1 ∧ 1 < a.2) ∧
      (L.map (fun a => a.1 ^ a.2)).sum = n ∧
      (match L with
      | [] => false
      | [a] => decide (a.1 ≠ 1)
      | a :: b :: _ => decide (a.1 ≠ 1 ∨ a.2 = b.2+1)) = true) :
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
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

lemma special (n : ℕ) (h : n = 3135 ∨ n = 3199) :
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i) := by
  rcases h with rfl|rfl
  · exact list_cert _ (fun i => [
      [(2,7),(3,4),(13,3),(27,2)], [(2,7),(3,5),(10,3),(42,2)],
      [(2,8),(3,6),(5,3),(45,2)], [(2,10),(3,5),(5,4),(7,3),(30,2)],
      [(1,11),(2,10),(4,5),(5,3),(31,2)], [(3,6),(4,4),(5,3),(45,2)]
      ].get i) (by decide +kernel) (by decide +kernel)
  · exact list_cert _ (fun i => [
      [(2,8),(3,3),(54,2)], [(2,8),(3,5),(4,4),(10,3),(38,2)],
      [(2,8),(3,5),(11,3),(37,2)], [(2,9),(3,5),(10,3),(38,2)],
      [(2,10),(3,5),(4,4),(10,3),(26,2)], [(3,5),(4,4),(11,3),(37,2)]
      ].get i) (by decide +kernel) (by decide +kernel)

/- The two small finite tests are kernel computations. Bits for 3135
and 3199 are handled by explicit lists because only five distinct final
squares occur there. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
lemma certified : (
    ∀ n : ℕ, 2880 ≤ n → n < 257156 →
    ∃ f : Fin 6 → List (ℕ × ℕ), Function.Injective f ∧ ∀ i, Rep n (f i)) ∧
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
      ((T 59 5 ||| (1 <<< 3135) ||| (1 <<< 3199)) >>> 2880 = (1 <<< 254276) - 1) := by
    unfold T F
    decide +kernel
  have hF := prefix_bits F (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  constructor
  · intro n hl hu
    have ht := bit_window verified.2 (n := n) hl (by omega)
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
      Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow (n := 3135), Nat.testBit_two_pow (n := 3199),
      decide_eq_true_eq, decide_eq_true_eq] at ht
    rcases ht with (ht|ht)|ht
    · obtain ⟨s,hs,hb⟩ := square_bits F T (fun i => hF i 17 le_rfl) (fun _ => rfl)
        (fun _ _ => rfl) 59 5 n ht
      exact six_of_finset s hs (fun a ha => (hb a ha).2)
    · exact special n (Or.inl ht.symm)
    · exact special n (Or.inr ht.symm)
  · intro n hl hu
    have ht := bit_window verified.1 (n := n) hl (by omega)
    exact (hF 64 17 le_rfl n ht).resolve_left (by omega)

/-- For a prefix window [lo,hi], use the six adjacent squares ending
at floor(sqrt(n-lo)). Their final bases distinguish the six lists. -/
lemma square_window (lo hi B M n : ℕ) (hlo : 1 < lo)
    (hgap : lo + 12 * M + 1 ≤ hi)
    (hw : ∀ r : ℕ, lo ≤ r → r ≤ hi →
      ∃ L, Rep r L ∧ ∀ a ∈ L, a.1 ≤ B ∧ 3 ≤ a.2)
    (hl : lo + (B + 6)^2 ≤ n) (hu : n ≤ M^2) :
    ways n ≠ 5 := by
  obtain ⟨b, hb, hnext⟩ := floor_pow (n - lo) 2 (by decide)
  have hbl : B + 6 ≤ b := by
    by_contra! hh
    have : (b+1)^2 ≤ (B+6)^2 := Nat.pow_le_pow_left hh 2
    omega
  have hbu : b ≤ M := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith [Nat.sub_le n lo]
  have h : ∀ i : Fin 6, ∃ L, Rep n (L ++ [(b - i.val, 2)]) := by
    intro i
    let s := b - i.val
    have hs : B < s := by dsimp [s]; omega
    have hsq := Nat.pow_le_pow_left (show s ≤ b by dsimp [s]; omega) 2
    have hlow : lo ≤ n - s^2 := by omega
    have hhigh : n - s^2 ≤ hi := by
      have hdist : (b+1)^2 ≤ s^2 + 12*b + 1 := by
        have hj : b ≤ s + 5 := by dsimp [s]; omega
        have hsb : s ≤ b := by dsimp [s]; omega
        nlinarith [Nat.mul_le_mul_right (b+s) hj]
      omega
    obtain ⟨L, hL, hbound⟩ := hw _ hlow hhigh
    have he := extend (b := s) (k := 2) hL (by omega) (by omega) (by decide)
      (fun a ha => ⟨lt_of_le_of_lt (hbound a ha).1 hs, (hbound a ha).2⟩)
    rw [Nat.sub_add_cancel (by omega : s^2 ≤ n)] at he
    exact ⟨L, he⟩
  choose F hF using h
  refine six (fun i => F i ++ [(b - i.val, 2)]) ?_ hF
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

/-- The cubes vanish modulo (4t)³. On the chosen progression the
square difference is 8 times the index difference times an odd factor.
Since t is a power of two, that last factor cancels. -/
lemma separate {t i j x y : ℕ} (ht : ∃ k : ℕ, t = 2^k)
    (hij : i < j) (hj : j < 7*t^3)
    (hs : (4*t*x)^3 + (4*(t^3+i)+1)^2 =
      (4*t*y)^3 + (4*(t^3+j)+1)^2) : False := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij.le
  let q := (2*t^3 + 2*i + d)*2 + 1
  have he : (4*t)^3 * x^3 = (4*t)^3 * y^3 + 8*(d*q) := by
    rw [hd] at hs
    dsimp [q]
    linarith only [hs]
  have hdvd : 8*t^3 ∣ d*q := by
    have hv : (4*t)^3 ∣ 8*(d*q) := (Nat.dvd_add_iff_right (dvd_mul_right _ (y^3))).mpr
      (he ▸ dvd_mul_right _ (x^3))
    rw [show (4*t)^3 = 8*(8*t^3) by ring] at hv
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) hv
  have co : Nat.Coprime (8*t^3) q := by
    have ht2 : Nat.Coprime 2 q := by
      dsimp only [q]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_right_add_right]
      decide
    obtain ⟨k,hk⟩ := ht
    rw [hk, show 8 * (2^k)^3 = 2^(3+k*3) by rw [pow_add, pow_mul]; rfl]
    exact ht2.pow_left _
  have := Nat.le_of_dvd (show 0 < d by omega) (co.dvd_of_dvd_mul_right hdvd)
  omega

lemma scale (n : ℕ) (hn : 10^24 < n) :
    ∃ t : ℕ, 1250 ≤ t ∧ (∃ k : ℕ, t = 2^k) ∧ (4*t)^6 ≤ n ∧ n ≤ (8*t)^6 := by
  obtain ⟨m, h, h'⟩ := floor_pow (n / 4096) 6 (by decide)
  have hm : 2500 ≤ m := by
    by_contra! hlt
    have := Nat.pow_le_pow_left (show m+1 ≤ 2500 by omega) 6
    omega
  let t := 2^m.log2
  have ht : t ≤ m := Nat.log2_self_le (by omega)
  have hi : m < t * 2 := by
    have a := Nat.lt_log2_self (n := m)
    rw [pow_succ] at a
    exact a
  refine ⟨t, by omega, ⟨_,rfl⟩, ?_, ?_⟩
  · have := Nat.pow_le_pow_left ht 6
    rw [mul_pow]
    omega
  · have h₁ : 4*(m+1) ≤ 8*t := by omega
    refine le_trans ?_ (Nat.pow_le_pow_left h₁ 6)
    rw [mul_pow]
    omega

/-- Cubes turn the fourth-power test into a long consecutive window.
The largest single-step cost is bounded by 3 c² + 3 c + 1. -/
lemma cube_window (h : H1) (m : ℕ) (hl : 125000000 ≤ m)
    (hu : m ≤ 13000000000000) :
    ∃ L, Rep m L ∧ ∀ a ∈ L, a.1 ≤ 24000 ∧ 3 ≤ a.2 := by
  obtain ⟨c, hc, hn⟩ := floor_pow (m - 115000000) 3 (by decide)
  have hcl : 211 < c := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show c+1 ≤ 212 by omega) 3
    omega
  have hcu : c ≤ 24000 := by
    by_contra! h'
    have := Nat.pow_le_pow_left (show 24001 ≤ c by omega) 3
    omega
  have hg : (c+1)^3 ≤ c^3 + 1885000000 := by
    nlinarith [Nat.pow_le_pow_left hcu 2]
  obtain ⟨L, hr, hb⟩ := h (m - c^3) (by omega) (by omega)
  have hbase := power_bound hr hb (B := 212) (by omega)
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

/-- Unconditional exclusion from 2880 through one trillion. -/
theorem initial (n : ℕ) (hl : 2880 ≤ n) (hu : n ≤ 1000000000000) : ways n ≠ 5 := by
  obtain ⟨h₁,h₂⟩ := certified
  by_cases ha : n < 257156
  · obtain ⟨f,hf,hr⟩ := h₁ n hl ha
    exact six f hf hr
  exact square_window 234656 12500000 65 1000000 n
    (by decide) (by decide) h₂ (by omega) hu

/-- Only the higher prefix test remains through 10²⁴. -/
theorem finite_bridge (h₃ : H1) (n : ℕ)
    (hl : 2880 ≤ n) (hu : n ≤ 10^24) : ways n ≠ 5 := by
  by_cases hb : n ≤ 1000000000000
  · exact initial n hl hb
  exact square_window 125000000 13000000000000 24000 1000000000000 n
    (by decide) (by decide) (cube_window h₃) (by omega) hu

/-- A fourth-power prefix at a good remainder supplies a representation
whose last two terms can be removed to recover that very remainder. -/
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

/- A counterexample in a dyadic block forces at least 14 t⁴ - 5
missing prefixes. No bound on the bases in the prefix is assumed. -/
set_option maxHeartbeats 1800000 in
theorem forced_holes (t n : ℕ) (ht : 1250 ≤ t) (htp : ∃ k : ℕ, t = 2^k)
    (hn : (4*t)^6 ≤ n) (hu : n ≤ (8*t)^6) (bad : ways n = 5) :
    14 * t^4 ≤ Set.ncard {r : ℕ | r ≤ (8*t)^6 ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} + 5 := by
  let E := {r : ℕ | r ≤ (8*t)^6 ∧ ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2}
  let A := {L | Rep n L}
  let f := fun L : List (ℕ × ℕ) => (L.dropLast.dropLast.map (fun a => a.1 ^ a.2)).sum
  have hE : E.Finite := by
    have hs : E ⊆ (↑(Finset.range ((8*t)^6 + 1)) : Set ℕ) :=
      fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)
    exact (Finset.finite_toSet _).subset hs
  have hA : A.ncard = 5 := bad
  have hf : A.Finite := Set.finite_of_ncard_pos (by omega)
  let I := Fin (7*t^3) × Fin (2*t)
  let b := fun i : I => 4*(t^3+i.1.val)+1
  let c := fun i : I => 4*t*(t+i.2.val)
  let r := fun i : I => n - (c i ^ 3 + b i ^ 2)
  have bounds (i : I) :
      4*t^3 < b i ∧ b i ≤ 32*t^3 ∧ 4*t^2 ≤ c i ∧ c i < 12*t^2 := by
    have hi := i.1.isLt
    have hj : i.2.val < 2*t := i.2.isLt
    dsimp only [b,c]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · nlinarith
    · nlinarith [Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < t)]
  have room (i : I) : c i ^ 3 + b i ^ 2 + 2 ≤ n := by
    obtain ⟨_,h1,_,h2⟩ := bounds i
    have ht6 : t ≤ t^6 := Nat.le_pow (by decide)
    nlinarith [Nat.pow_le_pow_left h1 2, Nat.pow_le_pow_left h2.le 3]
  have inj : Function.Injective r := by
    intro i j hij
    have hi := room i
    have hj := room j
    dsimp only [r] at hij
    have he : c i ^ 3 + b i ^ 2 = c j ^ 3 + b j ^ 2 := by omega
    have hij' : i.1.val = j.1.val := by
      rcases lt_trichotomy i.1.val j.1.val with h|h|h
      · exact False.elim (separate htp h j.1.isLt he)
      · exact h
      · exact False.elim (separate htp h i.1.isLt he.symm)
    have hb : b i = b j := by dsimp only [b]; rw [hij']
    rw [hb] at he
    have hc : c i = c j :=
      (Nat.pow_left_injective (by decide : 3 ≠ 0)) (Nat.add_right_cancel he)
    dsimp only [c] at hc
    have hj' := Nat.mul_left_cancel (by omega : 0 < 4*t) hc
    exact Prod.ext (Fin.ext hij') (Fin.ext (Nat.add_left_cancel hj'))
  have sub : Set.range r ⊆ E ∪ (f '' A) := by
    rintro _ ⟨i,rfl⟩
    have hi := room i
    have hri : r i + c i ^ 3 + b i ^ 2 = n := by dsimp [r]; omega
    by_cases h : ∃ L, Rep (r i) L ∧ ∀ a ∈ L, 4 ≤ a.2
    · obtain ⟨L,hL,ho⟩ := h
      obtain ⟨hb,_,hc,_⟩ := bounds i
      have hbig : n < c i ^ 4 := by
        have hpow : 1024 < t^2 := by nlinarith
        have hmul : 1024*t^6 < t^2*t^6 :=
          Nat.mul_lt_mul_of_pos_right hpow (by positivity)
        have hsmall : (8*t)^6 < (4*t^2)^4 := by
          linarith only [hmul]
        exact lt_of_le_of_lt hu (lt_of_lt_of_le hsmall (Nat.pow_le_pow_left hc 4))
      have hB := power_bound hL ho (show r i < c i ^ 4 by omega)
      have hcb : c i < b i := by
        have := (bounds i).2.2.2
        nlinarith [Nat.mul_le_mul_right (t^2) ht]
      have hh := attach_two (c := c i) (b := b i) hL (by omega) (by omega)
        hcb (fun a ha => ⟨hB a ha, ho a ha⟩)
      rw [hri] at hh
      right
      refine ⟨_, hh, ?_⟩
      dsimp only [f]
      rw [List.dropLast_concat, List.dropLast_concat]
      exact hL.2.2.2.1
    · exact Or.inl ⟨by omega, h⟩
  have hcnt := Set.ncard_le_ncard sub (hE.union (hf.image f))
  have hcard : (Set.range r).ncard = 14 * t^4 := by
    rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
    dsimp only [I]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [hcard] at hcnt
  exact hcnt.trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_image_le hf).trans hA.le) _))

/- A fully numerical form of the elementary divisor estimate. -/
set_option maxHeartbeats 1800000 in
lemma divisors_four (m : ℕ) (hm : m ≠ 0) :
    m.divisors.card ^ 4 ≤ 12 ^ 4 * m := by
  let C := fun p : ℕ => if p = 2 then 41 else if p = 3 then 10 else if p = 5 then 4
    else if p = 7 then 3 else if p = 11 ∨ p = 13 then 2 else 1
  have one (p : ℕ) : 1 ≤ C p := by unfold C; split_ifs <;> decide
  have many : ∀ p : Fin 16, p.val.Prime → ∀ k : Fin 6, (k.val+1)^4 ≤ C p.val * p.val^k.val := by
    unfold C
    decide +kernel
  have bound (p : ℕ) (hp : p.Prime) (k : ℕ) : (k+1)^4 ≤ C p * p^k := by
    induction k with
    | zero => simpa using one p
    | succ k ih =>
      by_cases h : k < 5
      · by_cases hs : p < 16
        · exact many ⟨p,hs⟩ hp ⟨k+1,by omega⟩
        · have hinc : (k+1+1)^4 ≤ 16 * (k+1)^4 := by
            have hh := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 4
            rwa [mul_pow] at hh
          rw [pow_succ p k, ← mul_assoc, mul_comm _ p]
          exact hinc.trans (Nat.mul_le_mul (by omega) ih)
      · have hinc : (k+1+1)^4 ≤ 2 * (k+1)^4 := by
          obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
          rw [ha]
          linarith only [Nat.zero_le a, Nat.zero_le (a^2), Nat.zero_le (a^3), Nat.zero_le (a^4)]
        rw [pow_succ p k, ← mul_assoc, mul_comm _ p]
        exact hinc.trans (Nat.mul_le_mul hp.two_le ih)
  have cc : (∏ p ∈ m.primeFactors, C p) ≤ 12^4 := by
    have aux : (∏ p ∈ Finset.range 16, C p) ≤ 12^4 := by unfold C; decide +kernel
    let s := m.primeFactors ∩ Finset.range 16
    have eq : (∏ p ∈ s, C p) = ∏ p ∈ m.primeFactors, C p := by
      refine Finset.prod_subset Finset.inter_subset_left ?_
      intro p hp hn
      have : 16 ≤ p := by
        by_contra! hl
        exact hn (Finset.mem_inter.mpr ⟨hp,Finset.mem_range.mpr hl⟩)
      unfold C
      split_ifs <;> omega
    rw [← eq]
    exact (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
       (fun p _ _ => one p)).trans aux
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, C p * p^m.factorization p :=
      Finset.prod_le_prod' fun p hp => bound p (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ 12^4 * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm]
      exact Nat.mul_le_mul_right _ cc

/-- Old row b²+u intersects new row a²+v only when b-a divides v-u.
The divisor and the two offsets determine the whole intersection point. -/
lemma row_overlap (B : Finset ℕ) (u v : ℕ) (h : u < v) :
    ((B.image fun b => b^2+u) ∩ (B.image fun a => a^2+v)).card ≤
      (v-u).divisors.card := by
  let f := fun d : ℕ => (((v-u)/d + d)/2)^2 + u
  refine le_trans (Finset.card_le_card (t := (v-u).divisors.image f) ?_) Finset.card_image_le
  intro x hx
  obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hu
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hv
  have hab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hd : v-u = (b+a) * (b-a) := by rw [← Nat.sq_sub_sq]; omega
  have hp : 0 < b-a := by omega
  refine Finset.mem_image.mpr ⟨b-a, Nat.mem_divisors.mpr ⟨hd ▸ dvd_mul_left _ _, by omega⟩, ?_⟩
  dsimp [f]
  rw [hd, Nat.mul_div_cancel _ hp, show (b+a+(b-a))/2 = b by omega, hb]

lemma many_rows (B : Finset ℕ) (c : ℕ → ℕ) (K W L : ℕ)
    (inc : StrictMono c)
    (sep : ∀ i j, i < j → j < K → (c j - c i).divisors.card ≤ L)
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
        exact (row_overlap B _ _ (inc lt)).trans (sep i k lt hk)
    have next : U (k+1) = U k ∪ R k := by
      dsimp [U]
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have cr := Finset.card_union_add_card_inter (U k) (R k)
    rw [next, Nat.succ_mul]
    omega

/- The 14th root scale. For t ≥ 7, we allow cubes with base
t⁴ ≤ c ≤ 1.05 t⁴ and squares with 0.1 t⁷ − 1 < b < 0.9 t⁷.
The gap between cubes in this block is at most t¹²/6. -/
set_option maxHeartbeats 2000000 in
lemma many_sums (t : ℕ) (ht : 7 ≤ t) :
    ∃ S : Finset ℕ, t^11 ≤ 60*S.card ∧
      ∀ a ∈ S, ∃ b c : ℕ, a = b^2 + c^3 ∧
        c < b ∧ (t+1)^14 < c^4 ∧ a + 2 ≤ t^14 := by
  let B := (Finset.range (4*t^7/5)).image fun j => t^7/10 + j
  let f := fun j : ℕ => (t^4+j)^3
  let K := t^4 / 20 + 1
  let W := t^7 / 3 + 1
  let S := (Finset.range K).biUnion fun j => B.image fun b => b^2 + f j
  have t2 : 49 ≤ t^2 := Nat.pow_le_pow_left ht 2
  have t3 : 343 ≤ t^3 := Nat.pow_le_pow_left ht 3
  have t4 : 2401 ≤ t^4 := Nat.pow_le_pow_left ht 4
  have t7 : 343*t^4 ≤ t^7 := by
    linarith only [Nat.mul_le_mul_right (t^4) t3]
  have t14 : 49*t^12 ≤ t^14 := by
    linarith only [Nat.mul_le_mul_right (t^12) t2]
  have inc : StrictMono f := fun i j h => Nat.pow_lt_pow_left (Nat.add_lt_add_left h _) (by decide)
  have sep : ∀ i j, i < j → j < K → (f j - f i).divisors.card ≤ 8*t^3 := by
    intro i j hij hj
    have hgap : 6*f j ≤ 6*f i + t^12 := by
      have hj' : 20*(t^4+j) ≤ 21*t^4 := by dsimp [K] at hj; omega
      dsimp only [f]
      linarith only [Nat.pow_le_pow_left hj' 3, Nat.pow_le_pow_left (Nat.le_add_right (t^4) i) 3,
        Nat.zero_le (t^12)]
    have he := divisors_four _ (Nat.sub_ne_zero_of_lt (inc hij))
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    have hu : 6 * (f j - f i) ≤ t^12 := by omega
    linarith only [he, hu, Nat.zero_le (t^12)]
  have reserve : W + K*(8*t^3) ≤ B.card := by
    have hb : B.card = 4*t^7/5 := by
      unfold B
      rw [Finset.card_image_iff.mpr, Finset.card_range]
      exact fun x _ y _ h => Nat.add_left_cancel h
    have hk : 20*K ≤ t^4 + 20 := by unfold K; omega
    have small : 2400*t^3 ≤ t^7 := by
      linarith only [Nat.mul_le_mul_right (t^3) t4, Nat.zero_le (t^3)]
    have kl : 20*(K*(8*t^3)) ≤ 8*t^7 + 160*t^3 := by
      linarith only [Nat.mul_le_mul_right (8*t^3) hk]
    unfold W
    omega
  refine ⟨S, ?_, ?_⟩
  · have lower : K*W ≤ S.card := many_rows B f K W _ inc sep reserve
    have k : t^4 ≤ 20*K := by unfold K; omega
    have m : t^7 ≤ 3*W := by unfold W; omega
    linarith only [lower, Nat.mul_le_mul k m]
  intro a ha
  obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp ha
  have hi' : i ≤ t^4 / 20 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hbi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hj' := Finset.mem_range.mp hj
  refine ⟨t^7/10 + j,t^4 + i,rfl,by omega, ?_, ?_⟩
  · have h0 : 7*(t+1) ≤ 8*t := by omega
    have h1 : (t+1)^14 < t^16 := by
      linarith only [Nat.pow_le_pow_left h0 14, Nat.mul_le_mul_right (t^14) t2,
        show 0 < t^14 by positivity]
    exact h1.trans_le (by
      rw [show t^16 = (t^4)^4 by ring]
      exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  · have h0 : 10*(t^7/10+j) ≤ 9*t^7 := by omega
    have h1 : t^4+i ≤ 2*t^4 := by omega
    have h2 : 1000 ≤ t^12 := by
      exact le_trans (by decide : 1000 ≤ 7^12) (Nat.pow_le_pow_left ht _)
    dsimp only [f]
    linarith only [Nat.pow_le_pow_left h0 2, Nat.pow_le_pow_left h1 3, t14, h2]

/-- Even without the externally checked fourth-power window, a counterexample
above one trillion forces many omissions among the sums with minimum exponent 4. -/
lemma many_missing (n t : ℕ) (ht : 7 ≤ t)
    (hl : t^14 ≤ n) (hu : n < (t+1)^14) (bad : ways n = 5) :
    t^11 ≤ 60 * (Set.ncard {r : ℕ | r ≤ n ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} + 5) := by
  obtain ⟨S, size, hs⟩ := many_sums t ht
  let E := {r : ℕ | r ≤ n ∧ ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2}
  let A := {L | Rep n L}
  let f := fun L : List (ℕ × ℕ) => (L.dropLast.dropLast.map (fun a => a.1 ^ a.2)).sum
  have hE : E.Finite :=
    (Set.finite_Iic n).subset (fun _ h => h.1)
  have hA : A.ncard = 5 := bad
  have hf : A.Finite := Set.finite_of_ncard_pos (by omega)
  let R := S.image (fun a => n-a)
  have card : R.card = S.card := by
    refine Finset.card_image_iff.mpr ?_
    intro x hx y hy hxy
    obtain ⟨_,_,_,_,_,hx'⟩ := hs x hx
    obtain ⟨_,_,_,_,_,hy'⟩ := hs y hy
    dsimp at hxy
    omega
  have sub : (↑R : Set ℕ) ⊆ E ∪ (f '' A) := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b,c,he,lt,large,room⟩ := hs a ha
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
    · exact Or.inl ⟨Nat.sub_le _ _, h⟩
  have hcnt := Set.ncard_le_ncard sub (hE.union (hf.image f))
  rw [Set.ncard_coe_finset, card] at hcnt
  exact size.trans (Nat.mul_le_mul_left 60
    (hcnt.trans ((Set.ncard_union_le _ _).trans
       (Nat.add_le_add_left ((Set.ncard_image_le hf).trans hA.le) _))))

/-- This alternative avoids the finite input entirely. A later term must
already force this many holes at its own scale. -/
theorem obstruction (n : ℕ) (hn : 2879 < n) (bad : ways n = 5) :
    10^12 < n ∧ ∃ t : ℕ, 7 ≤ t ∧ t^14 ≤ n ∧ n < (t+1)^14 ∧
      t^11 ≤ 60 * (Set.ncard {r : ℕ | r ≤ n ∧
         ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} + 5) := by
  have lg : 10^12 < n := by
    by_contra! h
    exact initial n hn h bad
  obtain ⟨t,hlo,hhi⟩ := floor_pow n 14 (by decide)
  have ht : 7 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ 7 by omega) 14
    omega
  exact ⟨lg,t,ht,hlo,hhi,many_missing n t ht hlo hhi bad⟩

/- For each small prime use the exact maximum of (k+1)^6 / p^k. -/
set_option maxHeartbeats 2200000 in
lemma tail_divisors_six (m : ℕ) (hm : m ≠ 0) :
    m.divisors.card ^ 6 ≤ 139 ^ 6 * m := by
  let C := fun p : ℕ => if p < 64 ∧ p.Prime then
    (if p = 2 then 531441 else if p = 3 then 15625 else if p = 5 then 4096
      else if p ≤ 11 then 729 else 64) else 1
  let D := fun p : ℕ => if p < 64 ∧ p.Prime then
    (if p = 2 then 256 else if p = 3 then 81 else if p = 5 then 125
      else if p ≤ 11 then p^2 else p) else 1
  have small : ∀ p : Fin 64, 0 < D p.val ∧ D p.val ≤ C p.val ∧
      (p.val.Prime → ∀ k : Fin 10, (k.val+1)^6 * D p.val ≤ C p.val * p.val^k.val) := by
    unfold C D
    decide +kernel
  have one (p : ℕ) : 0 < D p ∧ D p ≤ C p := by
    by_cases h : p < 64
    · exact ⟨(small ⟨p,h⟩).1,(small ⟨p,h⟩).2.1⟩
    · simp [C,D,h]
  have bound (p : ℕ) (hp : p.Prime) (k : ℕ) : (k+1)^6 * D p ≤ C p * p^k := by
    induction k with
    | zero => simpa using (one p).2
    | succ k ih =>
      have via (e : (k+1+1)^6 ≤ p * (k+1)^6) : (k+1+1)^6 * D p ≤ C p * p^(k+1) := by
        rw [pow_succ p k, ← mul_assoc, mul_comm _ p]
        exact (Nat.mul_le_mul_right (D p) e).trans (by
          rw [mul_assoc]; exact Nat.mul_le_mul_left p ih)
      by_cases h : k < 9
      · by_cases hs : p < 64
        · exact (small ⟨p,hs⟩).2.2 hp ⟨k+1,by omega⟩
        · apply via
          have hh := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 6
          rw [mul_pow] at hh
          exact hh.trans (Nat.mul_le_mul_right _ (by omega))
      · have hinc : (k+1+1)^6 ≤ 2 * (k+1)^6 := by
          obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
          rw [ha]
          linarith only [Nat.zero_le a, Nat.zero_le (a^2), Nat.zero_le (a^3),
            Nat.zero_le (a^4), Nat.zero_le (a^5), Nat.zero_le (a^6)]
        apply via
        exact hinc.trans (Nat.mul_le_mul_right _ hp.two_le)
  let S := m.primeFactors
  let U := Finset.range 64 \ S
  have cc : (∏ p ∈ S, C p) ≤ 139^6 * (∏ p ∈ S, D p) := by
    have aux : (∏ p ∈ Finset.range 64, C p) ≤ 139^6 * (∏ p ∈ Finset.range 64, D p) := by
      unfold C D
      decide +kernel
    have merge (f : ℕ → ℕ) (hf : ∀ p, 64 ≤ p → f p = 1) :
        (∏ p ∈ U, f p) * (∏ p ∈ S, f p) = ∏ p ∈ Finset.range 64, f p := by
      rw [← Finset.prod_union (show Disjoint U S from Finset.sdiff_disjoint)]
      symm
      refine Finset.prod_subset ?_ ?_
      · intro p hp
        by_cases hs : p ∈ S
        · exact Finset.mem_union_right _ hs
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hs⟩)
      · intro p _ hn
        exact hf p (by simpa using hn)
    rw [← merge C (by intro p h; simp [C, Nat.not_lt.mpr h]),
      ← merge D (by intro p h; simp [D, Nat.not_lt.mpr h]), mul_left_comm (139^6)] at aux
    have uu : (∏ p ∈ U, D p) ≤ ∏ p ∈ U, C p := Finset.prod_le_prod' fun p _ => (one p).2
    have pos : 0 < ∏ p ∈ U, D p := Finset.prod_pos fun p _ => (one p).1
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ uu).trans aux) pos
  have pos : 0 < ∏ p ∈ S, D p := Finset.prod_pos fun p _ => (one p).1
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  apply Nat.le_of_mul_le_mul_right _ pos
  unfold S
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, C p * p^m.factorization p :=
      Finset.prod_le_prod' fun p hp => bound p (Nat.prime_of_mem_primeFactors hp) _
    _ ≤ 139^6 * m * (∏ p ∈ m.primeFactors, D p) := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm, mul_right_comm (139^6)]
      exact Nat.mul_le_mul_right _ cc


/-- A positive square base makes the two complementary divisors different. -/
lemma tail_row_halved (B : Finset ℕ) (pos : ∀ b ∈ B, 0 < b) (u v : ℕ) (h : u < v) :
    2 * ((B.image fun b => b^2+u) ∩ (B.image fun a => a^2+v)).card ≤
      (v-u).divisors.card := by
  let f := fun d : ℕ => (((v-u)/d + d)/2)^2 + u
  let I := (B.image fun b => b^2+u) ∩ (B.image fun a => a^2+v)
  let D := (v-u).divisors
  let P := fun d : ℕ => d*d < v-u
  have both (x : ℕ) (hx : x ∈ I) :
      x ∈ (D.filter P).image f ∧ x ∈ (D.filter (fun d => ¬ P d)).image f := by
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hu
    obtain ⟨a,ha',ha⟩ := Finset.mem_image.mp hv
    have hab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
    have hd : v-u = (b+a) * (b-a) := by rw [← Nat.sq_sub_sq]; omega
    have hp : 0 < b-a := by omega
    have hb' : 0 < b+a := by omega
    have lt : b-a < b+a := by have := pos a ha'; omega
    constructor
    · refine Finset.mem_image.mpr ⟨b-a, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd ▸ dvd_mul_left _ _, by omega⟩, ?_⟩, ?_⟩
      · dsimp [P]; rw [hd]; exact Nat.mul_lt_mul_of_pos_right lt hp
      · dsimp [f]
        rw [hd, Nat.mul_div_cancel _ hp, show (b+a+(b-a))/2 = b by omega, hb]
    · refine Finset.mem_image.mpr ⟨b+a, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd ▸ dvd_mul_right _ _, by omega⟩, ?_⟩, ?_⟩
      · dsimp [P]; rw [hd]; exact not_lt.mpr (Nat.mul_le_mul_left _ lt.le)
      · dsimp [f]
        rw [hd, Nat.mul_div_cancel_left _ hb', show (b-a+(b+a))/2 = b by omega, hb]
  have a : I.card ≤ (D.filter P).card :=
    (Finset.card_le_card (t := (D.filter P).image f) (fun x hx => (both x hx).1)).trans
      Finset.card_image_le
  have b : I.card ≤ (D.filter (fun d => ¬ P d)).card :=
    (Finset.card_le_card (t := (D.filter (fun d => ¬ P d)).image f) (fun x hx => (both x hx).2)).trans
      Finset.card_image_le
  rw [two_mul]
  have total := Nat.add_le_add a b
  rw [Finset.card_filter_add_card_filter_not] at total
  exact total

lemma tail_row_count (B : Finset ℕ) (c : ℕ → ℕ) (K W L : ℕ)
    (pos : ∀ b ∈ B, 0 < b) (inc : StrictMono c)
    (sep : ∀ i j, i < j → j < K → (c j - c i).divisors.card ≤ L)
    (reserve : 4*W + K*L ≤ 4*B.card) :
    K * W ≤ ((Finset.range K).biUnion fun i => B.image (fun b => b^2+c i)).card := by
  let R := fun i => B.image fun b => b^2+c i
  let U := fun k => (Finset.range k).biUnion R
  suffices h : ∀ k, k ≤ K → 4*k*B.card ≤ 4*(U k).card + k^2*L by
    have h' := h K le_rfl
    dsimp only [U,R] at h'
    linarith only [h',Nat.mul_le_mul_left K reserve]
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
    have small : (U k ∩ R k).card ≤ k * (L / 2) := by
      have cover : U k ∩ R k ⊆ (Finset.range k).biUnion (fun i => R i ∩ R k) := by
        intro x hx
        obtain ⟨hu,hr⟩ := Finset.mem_inter.mp hx
        obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hx,hr⟩⟩
      refine (Finset.card_le_card cover).trans ?_
      apply le_trans (Finset.card_biUnion_le_card_mul _ _ (L / 2) ?_)
      · rw [Finset.card_range]
      · intro i hi
        have lt := Finset.mem_range.mp hi
        have := (tail_row_halved B pos _ _ (inc lt)).trans (sep i k lt hk)
        dsimp only [R]
        omega
    have next : U (k+1) = U k ∪ R k := by
      dsimp [U]
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    have cr := Finset.card_union_add_card_inter (U k) (R k)
    rw [next]
    have hh := Nat.mul_le_mul_left k (show 2*(L/2) ≤ L by omega)
    linarith only [cr,full,small,ih',hh,Nat.zero_le L]

/- At the sixth-root scale both bases have their full order of magnitude. -/
set_option maxHeartbeats 2500000 in
lemma tail_natural_sums (t : ℕ) (ht : 10000 ≤ t) :
    ∃ S : Finset ℕ, t^5 ≤ 38*S.card ∧
      ∀ a ∈ S, ∃ b c : ℕ, a = b^2 + c^3 ∧
        c < b ∧ (t+1)^6 < c^4 ∧ a + 2 ≤ t^6 := by
  let B := (Finset.range (98*t^3/100)).image fun j => t^3/100 + j
  let f := fun j : ℕ => (t^2/90+j)^3
  let K := t^2 / 19 + 1
  let W := t^3 / 2 + 1
  let S := (Finset.range K).biUnion fun j => B.image fun b => b^2 + f j
  have t2 : 100000000 ≤ t^2 := Nat.pow_le_pow_left ht 2
  have t3 : 10000*t^2 ≤ t^3 := by
    linarith only [Nat.mul_le_mul_right (t^2) ht]
  have t6 : 1000 ≤ t^6 :=
    le_trans (by decide : 1000 ≤ 10000^6) (Nat.pow_le_pow_left ht _)
  have pos : ∀ b ∈ B, 0 < b := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    omega
  have inc : StrictMono f := fun i j h => Nat.pow_lt_pow_left (Nat.add_lt_add_left h _) (by decide)
  have sep : ∀ i j, i < j → j < K → (f j - f i).divisors.card ≤ 36*t := by
    intro i j hij hj
    have hgap : 3375 * (f j - f i) ≤ t^6 := by
      have hj' : 15*(t^2/90+j) ≤ t^2 := by dsimp [K] at hj; omega
      have hf : 3375 * f j ≤ t^6 := by
        dsimp only [f]; linarith only [Nat.pow_le_pow_left hj' 3]
      omega
    have he := tail_divisors_six _ (Nat.sub_ne_zero_of_lt (inc hij))
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    linarith only [he, hgap, Nat.zero_le (t^6)]
  have reserve : 4*W + K*(36*t) ≤ 4*B.card := by
    have hb : B.card = 98*t^3/100 := by
      unfold B
      rw [Finset.card_image_iff.mpr, Finset.card_range]
      exact fun x _ y _ h => Nat.add_left_cancel h
    have hk : 19*K ≤ t^2 + 19 := by unfold K; omega
    have small : 100000000*t ≤ t^3 := by
      linarith only [Nat.mul_le_mul_right t t2]
    have kl : 19*(K*(36*t)) ≤ 36*t^3 + 684*t := by
      linarith only [Nat.mul_le_mul_right (36*t) hk]
    unfold W
    omega
  refine ⟨S, ?_, ?_⟩
  · have lower : K*W ≤ S.card := tail_row_count B f K W _ pos inc sep reserve
    have k : t^2 ≤ 19*K := by unfold K; omega
    have m : t^3 ≤ 2*W := by unfold W; omega
    linarith only [lower, Nat.mul_le_mul k m]
  intro a ha
  obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp ha
  have hi' : i ≤ t^2 / 19 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hbi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hj' := Finset.mem_range.mp hj
  refine ⟨t^3/100 + j,t^2/90 + i,rfl,by omega, ?_, ?_⟩
  · have h0 : 100*(t+1) ≤ 101*t := by omega
    have h1 : t^2 ≤ 91*(t^2/90+i) := by omega
    linarith only [Nat.pow_le_pow_left h0 6, Nat.pow_le_pow_left h1 4,
      Nat.mul_le_mul_right (t^6) t2,t6]
  · have h0 : 100*(t^3/100+j) ≤ 99*t^3 := by omega
    have h1 : 15*(t^2/90+i) ≤ t^2 := by omega
    dsimp only [f]
    linarith only [Nat.pow_le_pow_left h0 2, Nat.pow_le_pow_left h1 3, t6]

lemma tail_natural_missing (n t : ℕ) (ht : 10000 ≤ t)
    (hl : t^6 ≤ n) (hu : n < (t+1)^6) (bad : ways n = 5) :
    t^5 ≤ 38 * (Set.ncard {r : ℕ | r ≤ n ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} + 5) := by
  obtain ⟨S, size, hs⟩ := tail_natural_sums t ht
  let E := {r : ℕ | r ≤ n ∧ ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2}
  let A := {L | Rep n L}
  let f := fun L : List (ℕ × ℕ) => (L.dropLast.dropLast.map (fun a => a.1 ^ a.2)).sum
  have hE : E.Finite :=
    (Set.finite_Iic n).subset (fun _ h => h.1)
  have hA : A.ncard = 5 := bad
  have hf : A.Finite := Set.finite_of_ncard_pos (by omega)
  let R := S.image (fun a => n-a)
  have card : R.card = S.card := by
    refine Finset.card_image_iff.mpr ?_
    intro x hx y hy hxy
    obtain ⟨_,_,_,_,_,hx'⟩ := hs x hx
    obtain ⟨_,_,_,_,_,hy'⟩ := hs y hy
    dsimp at hxy
    omega
  have sub : (↑R : Set ℕ) ⊆ E ∪ (f '' A) := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b,c,he,lt,large,room⟩ := hs a ha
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
    · exact Or.inl ⟨Nat.sub_le _ _, h⟩
  have hcnt := Set.ncard_le_ncard sub (hE.union (hf.image f))
  rw [Set.ncard_coe_finset, card] at hcnt
  exact size.trans (Nat.mul_le_mul_left 38
    (hcnt.trans ((Set.ncard_union_le _ _).trans
       (Nat.add_le_add_left ((Set.ncard_image_le hf).trans hA.le) _))))

theorem main : H1 → H2 → OMA.R_oeis_a393032_R1.H2 := by
  intro h₁ h₂ n bad
  by_contra! hn
  by_cases hs : n ≤ 10^24
  · exact finite_bridge h₁ n hn hs bad
  obtain ⟨t,hl,hu⟩ := floor_pow n 6 (by decide)
  have ht : 10000 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ 10000 by omega) 6
    omega
  have hc := tail_natural_missing n t ht hl hu bad
  have hm : Set.ncard {r : ℕ | r ≤ n ∧
      ¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2} ≤ t^5/39 := by
    apply le_trans _ (h₂ t ht)
    apply Set.ncard_le_ncard
    · exact fun r hr => ⟨hr.1.trans hu.le, hr.2⟩
    · exact (Set.finite_Iic ((t+1)^6)).subset (fun _ h => h.1)
  have := Nat.pow_le_pow_left ht 5
  omega

end OMA.R_oeis_a393032_R1_H2_R2
