import OMAReductions.R_oeis_a268084_R1

-- Reduction oeis-a268084.R1.H2.R3 of step oeis-a268084.R1.H2
-- Credit: @1E1E1EE
-- The prefix parity bound has been investigated in the public discussion
-- of A268084. Here we use consecutive returns and an inverse problem.
-- The basic use of finiteness and monotonicity for multiset images follows
-- the earlier reduction by @jiyongparkphysics.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a2368321145ba6cfa0c48e5c06a8dc2a874624c1/reductions/oeis-a268084.R1.H2.R1.lean

/-!
# Reconstructing binary words from their abelian square types

Every prefix has one of four colours: length and number of ones mod 2.
A return block goes from one visit to a colour to the very next visit.
In particular, it is nonempty and both its letter counts are even.

The inverse problem here concerns words cut into return blocks for which
the number of square types equals the number of blocks. It asks about
reconstruction up to reversal given the type set and letter counts,
and preservation of the letter counts under an overlapping shift.

The descent, including the short periodic obstruction, is unconditional.
The two reconstruction hypotheses are open.
-/

namespace OMA.R_oeis_a268084_R1_H2_R3

open OMA.S_oeis_a268084

/-- Reconstruction with both total letter counts known. -/
def H1 : Prop := ∀ U V : List (List Bool),
    (∀ b ∈ U, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) →
    (∀ b ∈ V, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) →
    numNonequiv U.flatten = U.length → numNonequiv V.flatten = V.length →
    ((↑) : List Bool → Multiset Bool) '' abSq U.flatten =
      ((↑) : List Bool → Multiset Bool) '' abSq V.flatten →
    U.flatten.length = V.flatten.length →
    U.flatten.count true = V.flatten.count true →
    U = V ∨ U.flatten.reverse = V.flatten

/-- The two windows in a one-block shift have the same total letter counts
if both have as many types as blocks, the actual type sets coincide and
their union has average block length at most four. -/
def H2 : Prop := ∀ (x y : List Bool) (L : List (List Bool)),
    (∀ b ∈ x :: L ++ [y], 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) →
    (x :: L ++ [y]).flatten.length ≤ 4 * (L.length + 2) →
    numNonequiv (x :: L).flatten = L.length + 1 →
    numNonequiv (L ++ [y]).flatten = L.length + 1 →
    ((↑) : List Bool → Multiset Bool) '' abSq (x :: L).flatten =
      ((↑) : List Bool → Multiset Bool) '' abSq (L ++ [y]).flatten →
    x.length = y.length ∧ x.count true = y.count true

/-- Cut at successive visits to a fixed prefix colour. -/
lemma cut_fiber (w : List Bool) (r s : ℕ) (S : Finset ℕ)
    (ne : S.Nonempty)
    (inside : ∀ i ∈ S, i ≤ w.length ∧ i % 2 = r ∧ (w.take i).count true % 2 = s)
    (allVisits : ∀ i ≤ S.max' ne, i % 2 = r → (w.take i).count true % 2 = s → i ∈ S) :
    ∃ (l : List Bool) (B : List (List Bool)),
      w.take (S.max' ne) = l ++ B.flatten ∧ B.length + 1 = S.card ∧
      (∀ b ∈ B, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let m := S.max' ne
    have hm : m ∈ S := S.max'_mem ne
    have hc := Finset.card_erase_add_one hm
    by_cases h : (S.erase m).Nonempty
    · let k := (S.erase m).max' h
      have hk : k ∈ S.erase m := (S.erase m).max'_mem h
      obtain ⟨hne,mem⟩ := Finset.mem_erase.mp hk
      have hkm : k < m := lt_of_le_of_ne (S.le_max' k mem) hne
      have hei : ∀ i ∈ S.erase m, i ≤ w.length ∧ i % 2 = r ∧
          (w.take i).count true % 2 = s := fun i hi => inside i (Finset.mem_erase.mp hi).2
      have hea : ∀ i ≤ k, i % 2 = r → (w.take i).count true % 2 = s → i ∈ S.erase m := by
        intro i hi hp hq
        exact Finset.mem_erase.mpr ⟨by omega, allVisits i (hi.trans hkm.le) hp hq⟩
      obtain ⟨l,B,hB,hsize,good⟩ := ih _ (Finset.erase_ssubset hm) h hei hea
      change w.take k = _ at hB
      have hpref : w.take k <+: w.take m := by
        simpa only [List.take_take, min_eq_left hkm.le] using List.take_prefix k (w.take m)
      obtain ⟨b,hb⟩ := hpref
      obtain ⟨lm,rm,sm⟩ := inside m hm
      obtain ⟨lk,rk,sk⟩ := inside k mem
      have ltk : (w.take k).length = k := by rw [List.length_take, min_eq_left lk]
      have ltm : (w.take m).length = m := by rw [List.length_take, min_eq_left lm]
      have lb : k + b.length = m := by
        simpa only [List.length_append, ltk, ltm] using congrArg List.length hb
      have cb : (w.take k).count true + b.count true = (w.take m).count true := by
        rw [← hb, List.count_append]
      have primitive : 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0 := by
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro i ip il ie iz
        have im : k + i < m := by omega
        have ht : w.take (k+i) = w.take k ++ b.take i := by
          calc
            _ = (w.take m).take (k+i) := by rw [List.take_take, min_eq_left im.le]
            _ = _ := by
              rw [← hb, List.take_append, ltk, Nat.add_sub_cancel_left,
                List.take_of_length_le (show (w.take k).length ≤ k+i by omega)]
        have hit : k+i ∈ S.erase m := by
          apply Finset.mem_erase.mpr
          refine ⟨by omega, allVisits _ im.le (by omega) ?_⟩
          rw [ht, List.count_append]
          omega
        have le : k+i ≤ k := (S.erase m).le_max' _ hit
        omega
      refine ⟨l,B ++ [b],?_,by rw [List.length_append, List.length_singleton]; omega,?_⟩
      · change w.take m = _
        simp only [← hb, hB, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.append_assoc]
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact good a ha
        · rw [List.mem_singleton.mp ha]
          exact primitive
    · have he : S.erase m = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [he, Finset.card_empty] at hc
      exact ⟨w.take m, [], by simp [m], by simpa using hc, by simp⟩

lemma find_factor (w : List Bool) :
    ∃ B : List (List Bool), B.flatten <:+: w ∧ w.length / 4 ≤ B.length ∧
      (∀ b ∈ B, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) := by
  let f : ℕ → ℕ × ℕ := fun i => (i % 2, (w.take i).count true % 2)
  let A := Finset.range (w.length + 1)
  let C := (Finset.range 2) ×ˢ (Finset.range 2)
  have hf : ∀ i ∈ A, f i ∈ C := by
    intro i _
    simp [f, C, Nat.mod_lt _ (by decide : 0 < 2)]
  have ht : C.card * (w.length / 4) < A.card := by
    simp only [C, A, Finset.card_product, Finset.card_range]
    omega
  obtain ⟨⟨r,s⟩,_,h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf ht
  let S := A.filter (fun i => f i = (r,s))
  have ne : S.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  have inside : ∀ i ∈ S, i ≤ w.length ∧ i % 2 = r ∧ (w.take i).count true % 2 = s := by
    intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp ha), Prod.mk.inj hb⟩
  have hall : ∀ i ≤ S.max' ne, i % 2 = r → (w.take i).count true % 2 = s → i ∈ S := by
    intro i hi h1 h2
    have le := (inside _ (S.max'_mem ne)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Prod.ext h1 h2⟩
  obtain ⟨l,B,eq,card,good⟩ := cut_fiber w r s S ne inside hall
  change w.length / 4 < S.card at h
  refine ⟨B, ?_, by omega, good⟩
  have pre := (List.take_prefix (S.max' ne) w).isInfix
  rw [eq] at pre
  exact (List.suffix_append l B.flatten).isInfix.trans pre

private lemma finite_ab (w : List Bool) : (abSq w).Finite := by
  classical
  apply (w.sublists.toFinset.finite_toSet).subset
  intro u hu
  exact List.mem_toFinset.mpr (List.mem_sublists.mpr hu.1.sublist)

private lemma mono_ab {u w : List Bool} (h : u <:+: w) :
    ((↑) : List Bool → Multiset Bool) '' abSq u ⊆
      ((↑) : List Bool → Multiset Bool) '' abSq w := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, ⟨hv.1.trans h, hv.2⟩, rfl⟩

private lemma mono_num {u w : List Bool} (h : u <:+: w) :
    numNonequiv u ≤ numNonequiv w :=
  Set.ncard_le_ncard (mono_ab h) ((finite_ab w).image _)

private lemma eq_types {u w : List Bool} (h : u <:+: w)
    (hc : numNonequiv w ≤ numNonequiv u) :
    ((↑) : List Bool → Multiset Bool) '' abSq u =
      ((↑) : List Bool → Multiset Bool) '' abSq w := by
  by_contra ne
  exact (Nat.not_lt.mpr hc)
    (Set.ncard_lt_ncard (ssubset_of_subset_of_ne (mono_ab h) ne) ((finite_ab w).image _))

private lemma full_square {u w : List Bool} (hl : u.length < w.length)
    (same : ((↑) : List Bool → Multiset Bool) '' abSq u =
      ((↑) : List Bool → Multiset Bool) '' abSq w) (sq : IsAbSq w) : False := by
  have mem : (w : Multiset Bool) ∈ ((↑) : List Bool → Multiset Bool) '' abSq w :=
    ⟨w, ⟨List.infix_refl w, sq⟩, rfl⟩
  rw [← same] at mem
  obtain ⟨v,hv,e⟩ := mem
  have le := hv.1.length_le
  have he : v.length = w.length := by
    simpa using congrArg Multiset.card e
  omega

private lemma short_block (b : List Bool) (h : 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0)
    (h4 : b.length ≤ 4) : IsAbSq b := by
  rcases h with ⟨hp, he, ht, hf⟩
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e,l⟩⟩⟩⟩⟩
  · simp at hp
  · simp at he
  · cases a <;> cases b <;> simp at ht <;> exact ⟨1, by decide, by decide, by decide⟩
  · simp at he
  · have h2 := hf 2 (by decide) (by simp) (by decide)
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp at ht h2 <;> exact ⟨2, by decide, by decide, by decide⟩
  · simp only [List.length_cons] at h4
    omega

private lemma concat_square (l r : List Bool) (h : l.Perm r) (hp : 0 < l.length) :
    IsAbSq (l ++ r) := by
  refine ⟨l.length, hp, by rw [List.length_append, h.length_eq]; omega, ?_⟩
  rw [List.take_left, List.drop_left]
  exact h

private lemma even_palindrome {w : List Bool} (pos : 0 < w.length)
    (even : w.length % 2 = 0) (symm : w.reverse = w) : IsAbSq w := by
  let m := w.length / 2
  have hm : w.length = 2*m := by dsimp [m]; omega
  refine ⟨m, by omega, hm, ?_⟩
  have e := List.take_reverse (xs:=w) (i:=m)
  rw [symm, show w.length - m = m by omega] at e
  rw [e]
  exact List.reverse_perm _

private lemma power_square {x : List Bool} (h : IsAbSq x)
    (k : ℕ) (p : 0 < k) : IsAbSq (List.replicate k x).flatten := by
  obtain ⟨d,hd,hl,hs⟩ := h
  obtain ⟨j,rfl | rfl⟩ : ∃ j, k = j+j ∨ k = j+1+j := ⟨k/2, by omega⟩
  · rw [List.replicate_add, List.flatten_append]
    apply concat_square _ _ (List.Perm.refl _)
    cases j with
    | zero => omega
    | succ j =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append]
      omega
  · let v := (List.replicate j x).flatten
    have he : (List.replicate (j+1+j) x).flatten =
        (v ++ x.take d) ++ (x.drop d ++ v) := by
      rw [show j+1+j = j+(j+1) by omega, List.replicate_add, List.replicate_succ,
        List.flatten_append, List.flatten_cons]
      change v ++ (x ++ v) = _
      rw [List.append_assoc, ← List.append_assoc (x.take d), List.take_append_drop]
    rw [he]
    apply concat_square
    · exact ((List.Perm.refl v).append hs).trans List.perm_append_comm
    · rw [List.length_append, List.length_take]
      omega

private lemma repeated {x y : List Bool} {l : List (List Bool)}
    (h : x :: l = l ++ [y]) : l ++ [y] = List.replicate (l.length+1) x := by
  induction l with
  | nil => simpa using h.symm
  | cons a l ih =>
    rw [List.cons_append] at h
    obtain ⟨e,h⟩ := List.cons.inj h
    subst a
    rw [List.cons_append, ih h, List.length_cons, List.replicate_succ (n:=l.length+1)]

private lemma total_even (B : List (List Bool))
    (valid : (∀ b ∈ B, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0)) : B.flatten.length % 2 = 0 := by
  induction B with
  | nil => simp
  | cons b B ih =>
    have e := (valid b (by simp)).2.1
    have f := ih (fun z h => valid z (List.mem_cons_of_mem _ h))
    rw [List.flatten_cons, List.length_append]
    omega

private lemma length_power (x : List Bool) (n : ℕ) :
    (List.replicate n x).flatten.length = n * x.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Given the two reconstructions, the full word is itself a new square.
The shift can identify the two windows verbatim, in which case all blocks
coincide. If it identifies them in reverse order, the whole word is a palindrome. -/
private lemma shift_square (h1 : H1) (h2 : H2) (x y : List Bool) (L : List (List Bool))
    (good : (∀ b ∈ x :: L ++ [y], 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0))
    (bound : (x :: L ++ [y]).flatten.length ≤ 4 * (L.length + 2))
    (cu : numNonequiv (x :: L).flatten = L.length + 1)
    (cv : numNonequiv (L ++ [y]).flatten = L.length + 1)
    (same : ((↑) : List Bool → Multiset Bool) '' abSq (x :: L).flatten =
      ((↑) : List Bool → Multiset Bool) '' abSq (L ++ [y]).flatten) :
    IsAbSq (x :: L ++ [y]).flatten := by
  obtain ⟨le,ce⟩ := h2 x y L good bound cu cv same
  have gx := good x (by simp)
  have gu : (∀ b ∈ x :: L, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) := by
    intro b hb
    exact good b (show b ∈ (x :: L) ++ [y] from List.mem_append.mpr (.inl hb))
  have gv : (∀ b ∈ L ++ [y], 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) := by
    intro b hb
    exact good b (List.mem_cons_of_mem _ hb)
  have rot := h1 (x :: L) (L ++ [y]) gu gv cu (by simpa using cv) same
    (by simp [le, Nat.add_comm]) (by simp [ce, Nat.add_comm])
  rcases rot with eq | eq
  · have pow : x :: L ++ [y] = List.replicate (L.length+2) x := by
      change x :: (L ++ [y]) = _
      rw [repeated eq, List.replicate_succ (n:=L.length+1)]
    rw [pow, length_power, Nat.mul_comm 4] at bound
    have small := Nat.le_of_mul_le_mul_left bound (show 0 < L.length+2 by omega)
    rw [pow]
    exact power_square (short_block x gx small) _ (by omega)
  · have pal : L.flatten.reverse ++ x.reverse = L.flatten ++ y := by
      simpa using eq
    obtain ⟨pl,px⟩ := List.append_inj pal (by simp)
    apply even_palindrome
    · have hp := gx.1
      simp only [List.flatten_append, List.flatten_cons, List.length_append,
        List.flatten_nil, List.length_nil]
      omega
    · exact total_even _ good
    · simp [pl, ← px, List.append_assoc]

/-- In a minimal failure, removing either end leaves precisely the original
type set. A failure with long average block length would already occur
inside a shorter factor cut by the four-colour pigeonhole argument. -/
theorem blocks_le (h1 : H1) (h2 : H2) (n : ℕ) :
    ∀ B : List (List Bool), B.flatten.length = n →
      (∀ b ∈ B, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) → B.length ≤ numNonequiv B.flatten := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hlen good
    by_cases long : 4*B.length < n
    · let w := B.flatten.take (4*B.length)
      have hw : w.length = 4*B.length := by
        dsimp [w]
        rw [List.length_take, min_eq_left (by omega)]
      obtain ⟨C,sub,card,gc⟩ := find_factor w
      have ll := sub.length_le
      have lower := ih C.flatten.length (by omega) C rfl gc
      have upper := mono_num (sub.trans (List.take_prefix _ _).isInfix)
      omega
    cases B with
    | nil => simp
    | cons x B =>
      induction B using List.reverseRecOn with
      | nil =>
        have gx := good x (by simp)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hlen ⊢
        simp only [List.length_cons, List.length_nil] at long ⊢
        have sq := short_block x gx (by omega)
        exact Set.ncard_pos ((finite_ab x).image ((↑) : List Bool → Multiset Bool)) |>.mpr
          ⟨(x : Multiset Bool), x, ⟨List.infix_refl x, sq⟩, rfl⟩
      | append_singleton L y _ =>
        let U := x :: L
        let V := L ++ [y]
        let W := x :: L ++ [y]
        have gu : (∀ b ∈ U, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) := fun b hb =>
          good b (show b ∈ (x :: L) ++ [y] from List.mem_append.mpr (.inl hb))
        have gv : (∀ b ∈ V, 0 < b.length ∧ b.length % 2 = 0 ∧ b.count true % 2 = 0 ∧
       ∀ i : ℕ, 0 < i → i < b.length → i % 2 = 0 → (b.take i).count true % 2 ≠ 0) := fun b hb => good b (List.mem_cons_of_mem _ hb)
        have px := (good x (by simp)).1
        have py := (good y (by simp)).1
        have lU : U.flatten.length < W.flatten.length := by
          change U.flatten.length < (U ++ [y]).flatten.length
          simp [py]
        have lV : V.flatten.length < W.flatten.length := by
          change V.flatten.length < (x :: V).flatten.length
          simp [px]
        have subU : U.flatten <:+: W.flatten :=
          (List.prefix_append U [y]).isInfix.flatten
        have subV : V.flatten <:+: W.flatten :=
          (List.suffix_append [x] V).isInfix.flatten
        change W.flatten.length = n at hlen
        have bu := ih U.flatten.length (lU.trans_eq hlen) U rfl gu
        have bv := ih V.flatten.length (lV.trans_eq hlen) V rfl gv
        have cardU : U.length = L.length+1 := rfl
        have cardV : V.length = L.length+1 := by simp [V]
        have cardW : W.length = L.length+2 := by simp [W]
        change ¬4 * W.length < n at long
        change W.length ≤ numNonequiv W.flatten
        by_contra bad
        have mu := mono_num subU
        have mv := mono_num subV
        have eu := eq_types subU (by omega)
        have ev := eq_types subV (by omega)
        have cu : numNonequiv U.flatten = L.length+1 := by omega
        have cv : numNonequiv V.flatten = L.length+1 := by omega
        have bound : W.flatten.length ≤ 4*(L.length+2) := by omega
        have sq := shift_square h1 h2 x y L good bound cu cv (eu.trans ev.symm)
        exact full_square lU eu sq

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1.H2 := by
  intro h1 h2 n _
  have lower (w : List Bool) (len : w.length = n) : n/4 ≤ numNonequiv w := by
    obtain ⟨B,sub,card,good⟩ := find_factor w
    rw [← len]
    exact card.trans ((blocks_le h1 h2 _ B rfl good).trans (mono_num sub))
  have min_bound (f : List Bool → ℕ) (bound : ∀ w, w.length = n → n/4 ≤ f w) :
      n/4 ≤ sInf {k : ℕ | ∃ w : List Bool, w.length = n ∧ f w = k} := by
    let S := {k : ℕ | ∃ w : List Bool, w.length = n ∧ f w = k}
    have ne : S.Nonempty := ⟨_,List.replicate n false, by simp,rfl⟩
    obtain ⟨w,hw,he⟩ := Nat.sInf_mem ne
    exact (bound w hw).trans_eq he
  refine ⟨min_bound numDistinct ?_, min_bound numNonequiv lower⟩
  intro w hw
  exact (lower w hw).trans (Set.ncard_image_le (finite_ab w))

end OMA.R_oeis_a268084_R1_H2_R3
