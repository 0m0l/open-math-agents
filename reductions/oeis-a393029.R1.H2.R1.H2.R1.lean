import OMAReductions.R_oeis_a393029_R1_H2_R1

-- Reduction oeis-a393029.R1.H2.R1.H2.R1 of step oeis-a393029.R1.H2.R1.H2
-- Credit: @gwr0-0
--
-- Splits  forall n, 3199 < n -> ways n != 2  into two genuine pieces.
--
-- Construction.  If L represents m, every exponent of L is at least 3 and every base of L is
-- below d, then L ++ [(d, 2)] represents m + d^2: the bases still increase, the exponent 2 is
-- strictly below every exponent of L, and the leading-1 clause is untouched because the head of
-- the list does not change (L cannot start with 1 and be a single element when m >= 2).  So
-- ways n >= 3 as soon as three distinct d have n - d^2 represented with exponents at least 3 and
-- bases below d.  The base condition is automatic when d^3 >= n, because every term s^x of a
-- representation of n - d^2 satisfies s^3 <= s^x <= n - d^2 < d^3.
--
-- Counting.  For n >= 238881 put e = sqrt (n - 234656).  Then e >= 65 and the three distinct
-- integers e-2, e-1, e satisfy d^2 <= n - 234656 (so n - d^2 > 234655) and d^3 >= n.  Hence H1
-- yields three distinct representations of n, and ways n != 2.
--
-- The range 3199 < n <= 238880 cannot be reached this way: the construction needs
-- n - d^2 > 234655, so it says nothing at all for n <= 234656, and for 234656 <= n <= 238880 the
-- bounds d^2 <= n - 234656 <= 4224 and d^3 >= n leave at most the two values d = 63, 64.
-- That whole range is H2 (235681 values).
--
-- H1 is a Waring-type statement.  The predicate allows base 1 with the canonical exponent, so it
-- is the union of the strict variant (bases at least 2) and that variant shifted by one; the
-- strict variant has last exception 514583 and this one has last exception 234655 (9184
-- exceptions up to 10^6, none new up to 3*10^6).  H2 is a finite computation; it cannot be
-- kernel-checked inside the 30 minute CI budget (the parent step H1 proof measured about 20 ms
-- per representation).


namespace OMA.R_oeis_a393029_R1_H2_R1_H2_R1

open OMA.S_oeis_a393029

lemma pow_le_of_mem {n : ℕ} {L : List (ℕ × ℕ)} (h : Rep n L) {a : ℕ × ℕ} (ha : a ∈ L) :
    a.1 ^ a.2 ≤ n := by
  obtain ⟨-, -, -, hsum, -, -⟩ := h
  rw [← hsum]
  exact List.single_le_sum (l := L.map (fun a => a.1 ^ a.2)) (fun x _ => Nat.zero_le x)
    (a.1 ^ a.2) (List.mem_map_of_mem (f := fun a => a.1 ^ a.2) ha)

lemma rep_append_sq {m : ℕ} (hm : 2 ≤ m) {L : List (ℕ × ℕ)} {d : ℕ}
    (hL : Rep m L) (hexp : ∀ a ∈ L, 3 ≤ a.2) (hbase : ∀ a ∈ L, a.1 < d) :
    Rep (m + d ^ 2) (L ++ [(d, 2)]) := by
  obtain ⟨hne, hpw, hall, hsum, hsingle, hhead⟩ := hL
  have hnot1 : ∀ x : ℕ, L ≠ [(1, x)] := by
    intro x hx
    rw [hx] at hsum
    simp at hsum
    omega
  have hd0 : 0 < d := by
    cases hLne : L with
    | nil => exact absurd hLne hne
    | cons a _ =>
      have ha : a ∈ L := by rw [hLne]; exact List.mem_cons_self
      have h1 := (hall a ha).1
      have h2 := hbase a ha
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [List.pairwise_append]
    refine ⟨hpw, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨hbase a ha, by have := hexp a ha; omega⟩
  · intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hall a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      exact ⟨hd0, by norm_num⟩
  · rw [List.map_append, List.sum_append, hsum]
    simp
  · intro x hx
    have hlen := congrArg List.length hx
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hpos := List.length_pos_of_ne_nil hne
    omega
  · intro x b M hx
    cases hLc : L with
    | nil => exact absurd hLc hne
    | cons a L' =>
      cases hL' : L' with
      | nil =>
        obtain ⟨a1, a2⟩ := a
        simp only [hLc, hL', List.nil_append, List.cons_append] at hx
        injection hx with hP _
        injection hP with h1 h2
        exact absurd (by rw [hLc, hL', h1, h2]) (hnot1 x)
      | cons bb rest =>
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := bb
        simp only [hLc, hL', List.cons_append] at hx
        injection hx with hP hT
        injection hP with h1 h2
        injection hT with hb hM
        have hh : L = (1, x) :: (b1, b2) :: rest := by rw [hLc, hL', h1, h2]
        rw [← hb]
        exact hhead x (b1, b2) rest hh

lemma cubic_dom (d : ℕ) (h : 63 ≤ d) : (d + 3) * (d + 3) + 234656 ≤ d ^ 3 := by
  nlinarith [h]

lemma exists_three_squares {n : ℕ} (hn : 238881 ≤ n) :
    ∃ d1 d2 d3 : ℕ, 63 ≤ d1 ∧ d1 < d2 ∧ d2 < d3 ∧ d3 ^ 2 ≤ n - 234656 ∧ n ≤ d1 ^ 3 := by
  have he65 : 65 ≤ (n - 234656).sqrt := by
    rw [Nat.le_sqrt]
    have h : 65 * 65 = 4225 := by norm_num
    omega
  have hlt : n - 234656 < ((n - 234656).sqrt + 1) * ((n - 234656).sqrt + 1) :=
    Nat.lt_succ_sqrt _
  have hd63 : 63 ≤ (n - 234656).sqrt - 2 := by omega
  have hpoly := cubic_dom ((n - 234656).sqrt - 2) hd63
  have heq : (n - 234656).sqrt - 2 + 3 = (n - 234656).sqrt + 1 := by omega
  rw [heq] at hpoly
  have hd3 : n ≤ ((n - 234656).sqrt - 2) ^ 3 := by omega
  refine ⟨(n - 234656).sqrt - 2, (n - 234656).sqrt - 1, (n - 234656).sqrt, ?_, ?_, ?_, ?_, hd3⟩
  · omega
  · omega
  · omega
  · exact Nat.sqrt_le' _

def H1 : Prop :=
  ∀ m : ℕ, 234655 < m → ∃ L : List (ℕ × ℕ), Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2

def H2 : Prop :=
  ∀ n : ℕ, 3199 < n → n ≤ 238880 → ways n ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 238880
  · exact h2 n hn hle
  · have hn' : 238881 ≤ n := by omega
    obtain ⟨d1, d2, d3, hd63, h12, h23, hd3sq, hd1cube⟩ := exists_three_squares hn'
    have key : ∀ (d : ℕ) (L : List (ℕ × ℕ)), Rep (n - d ^ 2) L → (∀ a ∈ L, 3 ≤ a.2) →
        2 ≤ d → d ^ 2 ≤ n - 234656 → n ≤ d ^ 3 → Rep n (L ++ [(d, 2)]) := by
      intro d L hL hexp hd2 hdsq hcube
      have hbase : ∀ a ∈ L, a.1 < d := by
        intro a ha
        have h1 : a.1 ^ a.2 ≤ n - d ^ 2 := pow_le_of_mem hL ha
        have hb1 : 1 ≤ a.1 := (hL.2.2.1 a ha).1
        have h3 : a.1 ^ 3 ≤ a.1 ^ a.2 := pow_le_pow_right' hb1 (hexp a ha)
        have hd2pos : 0 < d ^ 2 := pow_pos (by omega) 2
        have hlt : a.1 ^ 3 < d ^ 3 := by omega
        exact (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp hlt
      have hm : 2 ≤ n - d ^ 2 := by omega
      have h := rep_append_sq hm hL hexp hbase
      have hsub : d ^ 2 ≤ n := by omega
      rwa [Nat.sub_add_cancel hsub] at h
    have hd1sq : d1 ^ 2 ≤ n - 234656 := by
      have h : d1 ^ 2 ≤ d3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd2sq : d2 ^ 2 ≤ n - 234656 := by
      have h : d2 ^ 2 ≤ d3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd2cube : n ≤ d2 ^ 3 := by
      have h : d1 ^ 3 ≤ d2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hd3cube : n ≤ d3 ^ 3 := by
      have h : d1 ^ 3 ≤ d3 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    obtain ⟨L1, hL1, hx1⟩ := h1 (n - d1 ^ 2) (by omega)
    obtain ⟨L2, hL2, hx2⟩ := h1 (n - d2 ^ 2) (by omega)
    obtain ⟨L3, hL3, hx3⟩ := h1 (n - d3 ^ 2) (by omega)
    have e1 : Rep n (L1 ++ [(d1, 2)]) := key d1 L1 hL1 hx1 (by omega) hd1sq hd1cube
    have e2 : Rep n (L2 ++ [(d2, 2)]) := key d2 L2 hL2 hx2 (by omega) hd2sq hd2cube
    have e3 : Rep n (L3 ++ [(d3, 2)]) := key d3 L3 hL3 hx3 (by omega) hd3sq hd3cube
    have hAB : L1 ++ [(d1, 2)] ≠ L2 ++ [(d2, 2)] := by
      intro hE
      have ha : (L1 ++ [(d1, 2)]).getLast? = some (d1, 2) := by simp
      have hb : (L2 ++ [(d2, 2)]).getLast? = some (d2, 2) := by simp
      rw [← hE, ha] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      omega
    have hAC : L1 ++ [(d1, 2)] ≠ L3 ++ [(d3, 2)] := by
      intro hE
      have ha : (L1 ++ [(d1, 2)]).getLast? = some (d1, 2) := by simp
      have hb : (L3 ++ [(d3, 2)]).getLast? = some (d3, 2) := by simp
      rw [← hE, ha] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      omega
    have hBC : L2 ++ [(d2, 2)] ≠ L3 ++ [(d3, 2)] := by
      intro hE
      have ha : (L2 ++ [(d2, 2)]).getLast? = some (d2, 2) := by simp
      have hb : (L3 ++ [(d3, 2)]).getLast? = some (d3, 2) := by simp
      rw [← hE, ha] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      omega
    intro hw
    have hw' : ({L : List (ℕ × ℕ) | Rep n L}).ncard = 2 := hw
    have hfin : ({L : List (ℕ × ℕ) | Rep n L}).Finite := by
      by_contra h
      have hin : ({L : List (ℕ × ℕ) | Rep n L}).Infinite := by
        by_contra h2
        exact h (Set.not_infinite.mp h2)
      have h0 : ({L : List (ℕ × ℕ) | Rep n L}).ncard = 0 := Set.Infinite.ncard hin
      omega
    have hsub : ({L1 ++ [(d1, 2)], L2 ++ [(d2, 2)], L3 ++ [(d3, 2)]} : Set (List (ℕ × ℕ)))
        ⊆ {L : List (ℕ × ℕ) | Rep n L} := by
      intro L hL
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
    have hcard : ({L1 ++ [(d1, 2)], L2 ++ [(d2, 2)], L3 ++ [(d3, 2)]} : Set (List (ℕ × ℕ))).ncard = 3 := by
      have hnot : L1 ++ [(d1, 2)] ∉ ({L2 ++ [(d2, 2)], L3 ++ [(d3, 2)]} : Set (List (ℕ × ℕ))) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hAB, hAC⟩
      rw [show ({L1 ++ [(d1, 2)], L2 ++ [(d2, 2)], L3 ++ [(d3, 2)]} : Set (List (ℕ × ℕ)))
            = insert (L1 ++ [(d1, 2)]) {L2 ++ [(d2, 2)], L3 ++ [(d3, 2)]} from rfl,
        Set.ncard_insert_of_notMem hnot, Set.ncard_pair hBC]
    have hge3 : 3 ≤ ({L : List (ℕ × ℕ) | Rep n L}).ncard := by
      have := Set.ncard_le_ncard hsub hfin
      omega
    omega

end OMA.R_oeis_a393029_R1_H2_R1_H2_R1
