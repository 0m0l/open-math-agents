import OMAStatements.S_oeis_a130012

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a130012_R1

/-- The finite range handled by exact minimum certificates. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n < 107 → OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1)

/-- Construct an n-term cube sum whose base does not exceed the first integer
whose cube reaches the next cardinality lower bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 107 ≤ n →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

section

private lemma least_distinct_cubes {n : ℕ} (S : Finset ℕ) (hcard : S.card = n)
    (hzero : 0 ∉ S) : (∑ i ∈ Finset.range n, (i + 1) ^ 3) ≤ ∑ x ∈ S, x ^ 3 := by
  let e := S.orderEmbOfFin hcard
  have hindex (j : ℕ) (hj : j < n) : j + 1 ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero =>
      have hm : e ⟨0, hj⟩ ∈ S := S.orderEmbOfFin_mem hcard _
      by_contra! h
      have hzero' : e ⟨0, hj⟩ = 0 := by omega
      exact hzero (hzero' ▸ hm)
    | succ j ih =>
      have hprev : j < n := by omega
      have hi : (⟨j, hprev⟩ : Fin n) < ⟨j + 1, hj⟩ := by simp
      have hlt := e.strictMono hi
      have hbound := ih hprev
      omega
  calc
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) =
        ∑ i : Fin n, (i.val + 1) ^ 3 := (Fin.sum_univ_eq_sum_range (fun i => (i + 1) ^ 3) _).symm
    _ ≤ ∑ i : Fin n, (e i) ^ 3 := by
      exact Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hindex i.val i.isLt) 3)
    _ = ∑ x ∈ S, x ^ 3 := by
      have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hcard
      rw [← hmap, Finset.sum_map]
      rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130012.main := by
  intro hfinite hconstruction n hn
  by_cases hnsmall : n < 107
  · exact hfinite n (by omega) hnsmall
  · obtain ⟨k, S, hk, hS, hSzero, hsum, hsmall⟩ := hconstruction n (by omega)
    obtain ⟨l, T, hl, hT, hTzero, hTsum, _⟩ := hconstruction (n + 1) (by omega)
    have hkmin : OMA.S_oeis_a130012.a n ≤ k :=
      Nat.sInf_le ⟨hk, S, hS, hSzero, hsum⟩
    have hnonempty :
        {m : ℕ | 0 < m ∧ ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
          (∑ x ∈ U, x ^ 3) = m ^ 3}.Nonempty :=
      ⟨l, hl, T, hT, hTzero, hTsum⟩
    have hnext := Nat.sInf_mem hnonempty
    change 0 < OMA.S_oeis_a130012.a (n + 1) ∧
      ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
        (∑ x ∈ U, x ^ 3) = (OMA.S_oeis_a130012.a (n + 1)) ^ 3 at hnext
    obtain ⟨_, U, hU, hUzero, hUsum⟩ := hnext
    have hlower := least_distinct_cubes U hU hUzero
    rw [hUsum] at hlower
    refine hkmin.trans ?_
    by_contra! h
    have hpow : (OMA.S_oeis_a130012.a (n + 1)) ^ 3 ≤ (k - 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    exact (not_lt_of_ge hpow) (hsmall.trans_le hlower)

end

end OMA.R_oeis_a130012_R1


-- Step oeis-a130012.R1.H1: hypothesis H1 of reduction oeis-a130012.R1
-- Credit: @mjkang-estrella
-- H1 := ∀ n : ℕ, 5 ≤ n → n < 107 → OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1)


namespace OEISA130012H1

-- Credit: @perturbedmuffin (least_distinct_cubes proof adapted from parent reduction)
private lemma least_distinct_cubes_aux {n : ℕ} (S : Finset ℕ) (hcard : S.card = n)
    (hzero : 0 ∉ S) : (∑ i ∈ Finset.range n, (i + 1) ^ 3) ≤ ∑ x ∈ S, x ^ 3 := by
  let e := S.orderEmbOfFin hcard
  have hindex (j : ℕ) (hj : j < n) : j + 1 ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero =>
      have hm : e ⟨0, hj⟩ ∈ S := S.orderEmbOfFin_mem hcard _
      by_contra! h
      have hzero' : e ⟨0, hj⟩ = 0 := by omega
      exact hzero (hzero' ▸ hm)
    | succ j ih =>
      have hprev : j < n := by omega
      have hi : (⟨j, hprev⟩ : Fin n) < ⟨j + 1, hj⟩ := by simp
      have hlt := e.strictMono hi
      have hbound := ih hprev
      omega
  calc
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) =
        ∑ i : Fin n, (i.val + 1) ^ 3 := (Fin.sum_univ_eq_sum_range (fun i => (i + 1) ^ 3) _).symm
    _ ≤ ∑ i : Fin n, (e i) ^ 3 := by
      exact Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hindex i.val i.isLt) 3)
    _ = ∑ x ∈ S, x ^ 3 := by
      have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hcard
      rw [← hmap, Finset.sum_map]
      rfl

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2
private def pc (n : ℕ) : ℕ := (tri n) ^ 2

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 : 2 * tri n = n * (n + 1) := two_mul_tri n
  have h2 : 2 * tri (n + 1) = (n + 1) * (n + 1 + 1) := two_mul_tri (n + 1)
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private lemma pc_succ (n : ℕ) : pc (n + 1) = pc n + (n + 1) ^ 3 := by
  unfold pc
  rw [tri_succ]
  have h1 : 2 * tri n = n * (n + 1) := two_mul_tri n
  have hexp : (tri n + (n + 1)) ^ 2
      = (tri n) ^ 2 + (2 * tri n) * (n + 1) + (n + 1) ^ 2 := by ring
  rw [hexp, h1]
  ring

private lemma pc_mono : Monotone pc := by
  intro a b hab
  unfold pc
  apply Nat.pow_le_pow_left _ 2
  unfold tri
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul hab (Nat.add_le_add_right hab 1)

private lemma sumCubesRange (n : ℕ) :
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) = pc n := by
  induction n with
  | zero => simp [pc, tri]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pc_succ]

private lemma sum_Icc_cubes (n : ℕ) :
    (∑ x ∈ Finset.Icc 1 n, x ^ 3) = pc n := by
  induction n with
  | zero => simp [pc, tri]
  | succ n ih =>
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (n + 1) ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnotmem, ih, pc_succ]
    ring

private lemma greatest_distinct_cubes_aux {hi r : ℕ} (S : Finset ℕ) (hr : r ≤ hi)
    (hS : S ⊆ Finset.Icc 1 hi) (hcard : S.card = r) :
    (∑ x ∈ S, x ^ 3) + pc (hi - r) ≤ pc hi := by
  have hTcard : (Finset.Icc 1 hi \ S).card = hi - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS, hcard, Nat.card_Icc]
    omega
  have hT0 : 0 ∉ Finset.Icc 1 hi \ S := by
    intro hmem
    have h1 := (Finset.mem_sdiff.mp hmem).1
    simp only [Finset.mem_Icc] at h1
    omega
  have hmin := least_distinct_cubes_aux (Finset.Icc 1 hi \ S) hTcard hT0
  rw [sumCubesRange] at hmin
  have hsum := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.Icc 1 hi) hS (f := fun x => x ^ 3)
  rw [sum_Icc_cubes] at hsum
  omega

private def existsRep : ℕ → ℕ → ℕ → Bool
  | 0, r, t => if r = 0 then t == 0 else false
  | hi + 1, r, t =>
    if r = 0 then t == 0
    else if t < pc r then false
    else if pc (hi + 1) - pc (hi + 1 - r) < t then false
    else (if (hi + 1) ^ 3 ≤ t then existsRep hi (r - 1) (t - (hi + 1) ^ 3) else false)
      || existsRep hi r t

private lemma existsRep_false {hi r t : ℕ} (h : existsRep hi r t = false) :
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 hi → S.card = r → (∑ x ∈ S, x ^ 3) ≠ t := by
  induction hi generalizing r t with
  | zero =>
    intro S hS hcard hsum
    have hSemp : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have h1 := hS hx
      simp only [Finset.mem_Icc] at h1
      omega
    rw [hSemp] at hcard hsum
    simp only [Finset.card_empty] at hcard
    subst hcard
    simp only [Finset.sum_empty] at hsum
    have ht : t ≠ 0 := by
      intro ht0
      subst ht0
      simp [existsRep] at h
    exact ht hsum.symm
  | succ hi ih =>
    intro S hS hcard hsum
    have h0 : 0 ∉ S := by
      intro hmem
      have h1 := hS hmem
      simp only [Finset.mem_Icc] at h1
      omega
    have hrle : r ≤ hi + 1 := by
      have hc := Finset.card_le_card hS
      rw [Nat.card_Icc, hcard] at hc
      omega
    by_cases hr0 : r = 0
    · subst hr0
      have hSemp : S = ∅ := Finset.card_eq_zero.mp hcard
      rw [hSemp] at hsum
      simp only [Finset.sum_empty] at hsum
      have ht : t ≠ 0 := by
        intro ht0
        subst ht0
        simp [existsRep] at h
      exact ht hsum.symm
    · by_cases hprune1 : t < pc r
      · have hmin := least_distinct_cubes_aux S hcard h0
        rw [sumCubesRange] at hmin
        omega
      · by_cases hprune2 : pc (hi + 1) - pc (hi + 1 - r) < t
        · have hmax := greatest_distinct_cubes_aux S hrle hS hcard
          have hmono : pc (hi + 1 - r) ≤ pc (hi + 1) := pc_mono (by omega)
          omega
        · have h' : ((if (hi + 1) ^ 3 ≤ t then existsRep hi (r - 1) (t - (hi + 1) ^ 3)
              else false) || existsRep hi r t) = false := by
            have hh := h
            simp only [existsRep, hr0, hprune1, hprune2, if_false] at hh
            exact hh
          obtain ⟨hinc, hexc⟩ := Bool.or_eq_false_iff.mp h'
          by_cases hmem : (hi + 1) ∈ S
          · have hle : (hi + 1) ^ 3 ≤ t := by
              have h1 := Finset.add_sum_erase S (fun x => x ^ 3) hmem
              rw [hsum] at h1
              omega
            rw [if_pos hle] at hinc
            exact ih hinc (S.erase (hi + 1))
              (by
                intro x hx
                rw [Finset.mem_erase] at hx
                have h1 := hS hx.2
                simp only [Finset.mem_Icc] at h1 ⊢
                omega)
              (by rw [Finset.card_erase_of_mem hmem, hcard])
              (by
                have h1 := Finset.add_sum_erase S (fun x => x ^ 3) hmem
                rw [hsum] at h1
                omega)
          · exact ih hexc S
              (by
                intro x hx
                have h1 := hS hx
                simp only [Finset.mem_Icc] at h1 ⊢
                have hxne : x ≠ hi + 1 := fun hxe => hmem (hxe ▸ hx)
                omega)
              hcard hsum

private lemma mem_lt_of_sum_cube {U : Finset ℕ} {m x : ℕ}
    (hcard : 2 ≤ U.card) (h0 : 0 ∉ U) (hsum : ∑ y ∈ U, y ^ 3 = m ^ 3) (hx : x ∈ U) :
    x < m := by
  by_contra hlt
  have hpos : 0 < (U.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_erase] at hy
  have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr (fun hy0 => h0 (hy0 ▸ hy.2))
  have hpair : y ^ 3 + x ^ 3 ≤ ∑ z ∈ U, z ^ 3 := by
    have hsub : ({y, x} : Finset ℕ) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hy.2
      · exact hx
    have hle : (∑ i ∈ ({y, x} : Finset ℕ), i ^ 3) ≤ ∑ i ∈ U, i ^ 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hy.1] at hle
  have hx3 : m ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hy3 : 1 ≤ y ^ 3 := by
    have := Nat.pow_le_pow_left hy1 3
    simpa using this
  omega

private lemma witness_of_exchange {n k : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hB : ∀ b ∈ B, n < b) (hcard : A.card = B.card)
    (hsum : pc n + (∑ b ∈ B, b ^ 3) = (∑ a ∈ A, a ^ 3) + k ^ 3) :
    ∃ S : Finset ℕ, S.card = n ∧ 0 ∉ S ∧ (∑ x ∈ S, x ^ 3) = k ^ 3 := by
  have hdisj : Disjoint (Finset.Icc 1 n \ A) B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    have hx1 := (Finset.mem_sdiff.mp hx).1
    simp only [Finset.mem_Icc] at hx1
    have h2 := hB x hxB
    omega
  have hAcard : A.card ≤ n := by
    have hc := Finset.card_le_card hA
    rw [Nat.card_Icc] at hc
    omega
  refine ⟨(Finset.Icc 1 n \ A) ∪ B, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hA, Nat.card_Icc]
    omega
  · intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h1
    · have h2 := (Finset.mem_sdiff.mp h1).1
      simp only [Finset.mem_Icc] at h2
      omega
    · have h2 := hB 0 h1
      omega
  · rw [Finset.sum_union hdisj]
    have hsdiff := Finset.sum_sdiff (s₁ := A) (s₂ := Finset.Icc 1 n) hA (f := fun x => x ^ 3)
    rw [sum_Icc_cubes] at hsdiff
    omega

-- The next two lemmas adapt the argument of the parent reduction's `main`.
-- Credit: @perturbedmuffin
private lemma step_of_window {n k K : ℕ} {S T : Finset ℕ}
    (hk : 0 < k) (hS : S.card = n) (hSzero : 0 ∉ S) (hSsum : (∑ x ∈ S, x ^ 3) = k ^ 3)
    (hwindow : (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3)
    (hK : 0 < K) (hT : T.card = n + 1) (hTzero : 0 ∉ T) (hTsum : (∑ x ∈ T, x ^ 3) = K ^ 3) :
    OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1) := by
  have hkmin : OMA.S_oeis_a130012.a n ≤ k := Nat.sInf_le ⟨hk, S, hS, hSzero, hSsum⟩
  have hnonempty :
      {m : ℕ | 0 < m ∧ ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
        (∑ x ∈ U, x ^ 3) = m ^ 3}.Nonempty :=
    ⟨K, hK, T, hT, hTzero, hTsum⟩
  have hnext := Nat.sInf_mem hnonempty
  change 0 < OMA.S_oeis_a130012.a (n + 1) ∧
    ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
      (∑ x ∈ U, x ^ 3) = (OMA.S_oeis_a130012.a (n + 1)) ^ 3 at hnext
  obtain ⟨_, U, hU, hUzero, hUsum⟩ := hnext
  have hlower := least_distinct_cubes_aux U hU hUzero
  rw [hUsum] at hlower
  refine hkmin.trans ?_
  by_contra hlt
  have hlt2 : OMA.S_oeis_a130012.a (n + 1) < k := not_le.mp hlt
  have hpow : (OMA.S_oeis_a130012.a (n + 1)) ^ 3 ≤ (k - 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  exact (not_lt_of_ge hpow) (hwindow.trans_le hlower)

private lemma step_of_exception {n k K : ℕ} {S T : Finset ℕ}
    (hk : 0 < k) (hS : S.card = n) (hSzero : 0 ∉ S) (hSsum : (∑ x ∈ S, x ^ 3) = k ^ 3)
    (hK : 0 < K) (hT : T.card = n + 1) (hTzero : 0 ∉ T) (hTsum : (∑ x ∈ T, x ^ 3) = K ^ 3)
    (hno : ∀ m, m < k → ∀ U : Finset ℕ, U.card = n + 1 → 0 ∉ U →
      (∑ x ∈ U, x ^ 3) ≠ m ^ 3) :
    OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1) := by
  have hkmin : OMA.S_oeis_a130012.a n ≤ k := Nat.sInf_le ⟨hk, S, hS, hSzero, hSsum⟩
  have hnonempty :
      {m : ℕ | 0 < m ∧ ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
        (∑ x ∈ U, x ^ 3) = m ^ 3}.Nonempty :=
    ⟨K, hK, T, hT, hTzero, hTsum⟩
  have hnext := Nat.sInf_mem hnonempty
  change 0 < OMA.S_oeis_a130012.a (n + 1) ∧
    ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
      (∑ x ∈ U, x ^ 3) = (OMA.S_oeis_a130012.a (n + 1)) ^ 3 at hnext
  obtain ⟨_, U, hU, hUzero, hUsum⟩ := hnext
  have hge : k ≤ OMA.S_oeis_a130012.a (n + 1) := by
    by_contra hlt
    exact hno _ (not_le.mp hlt) U hU hUzero hUsum
  exact hkmin.trans hge

private lemma no_rep_of_checker {n L k : ℕ} (hn : 1 ≤ n)
    (hL : (L - 1) ^ 3 < pc (n + 1))
    (hcheck : ∀ m, L ≤ m → m < k → existsRep (m - 1) (n + 1) (m ^ 3) = false) :
    ∀ m, m < k → ∀ U : Finset ℕ, U.card = n + 1 → 0 ∉ U →
      (∑ x ∈ U, x ^ 3) ≠ m ^ 3 := by
  intro m hm U hcard h0 hsum
  have hge : L ≤ m := by
    by_contra hlt
    have hle : m ≤ L - 1 := by omega
    have hmin := least_distinct_cubes_aux U hcard h0
    rw [sumCubesRange, hsum] at hmin
    have hpow : m ^ 3 ≤ (L - 1) ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hsub : U ⊆ Finset.Icc 1 (m - 1) := by
    intro x hx
    have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (fun hx0 => h0 (hx0 ▸ hx))
    have hxlt : x < m := mem_lt_of_sum_cube (by rw [hcard]; omega) h0 hsum hx
    simp only [Finset.mem_Icc]
    omega
  exact existsRep_false (hcheck m hge hm) U hsub hcard hsum

set_option maxRecDepth 10000 in
private lemma step_5 : OMA.S_oeis_a130012.a 5 ≤ OMA.S_oeis_a130012.a 6 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 5) (k := 9)
    (A := {2}) (B := {8}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 6) (k := 13)
    (A := {2, 3, 4}) (B := {7, 8, 10}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 5) (L := 8) (k := 9) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_6 : OMA.S_oeis_a130012.a 6 ≤ OMA.S_oeis_a130012.a 7 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 6) (k := 13)
    (A := {2, 3, 4}) (B := {7, 8, 10}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 7) (k := 14)
    (A := {4, 6}) (B := {8, 12}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 6) (L := 10) (k := 13) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_7 : OMA.S_oeis_a130012.a 7 ≤ OMA.S_oeis_a130012.a 8 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 7) (k := 14)
    (A := {4, 6}) (B := {8, 12}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 8) (k := 16)
    (A := {1, 5}) (B := {9, 13}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 7) (L := 11) (k := 14) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_8 : OMA.S_oeis_a130012.a 8 ≤ OMA.S_oeis_a130012.a 9 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 8) (k := 16)
    (A := {1, 5}) (B := {9, 13}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 9) (k := 18)
    (A := {3, 8, 9}) (B := {10, 11, 14}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 8) (L := 13) (k := 16) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_9 : OMA.S_oeis_a130012.a 9 ≤ OMA.S_oeis_a130012.a 10 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 9) (k := 18)
    (A := {3, 8, 9}) (B := {10, 11, 14}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 10) (k := 19)
    (A := {3, 4}) (B := {12, 13}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 9) (L := 15) (k := 18) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_10 : OMA.S_oeis_a130012.a 10 ≤ OMA.S_oeis_a130012.a 11 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 10) (k := 19)
    (A := {3, 4}) (B := {12, 13}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 11) (k := 21)
    (A := {2}) (B := {17}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 10) (L := 17) (k := 19) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_11 : OMA.S_oeis_a130012.a 11 ≤ OMA.S_oeis_a130012.a 12 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 11) (k := 21)
    (A := {2}) (B := {17}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 12) (k := 22)
    (A := {2, 10}) (B := {13, 15}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 11) (L := 19) (k := 21) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_12 : OMA.S_oeis_a130012.a 12 ≤ OMA.S_oeis_a130012.a 13 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 12) (k := 22)
    (A := {2, 10}) (B := {13, 15}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 13) (k := 24)
    (A := {4, 8}) (B := {14, 15}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 12) (L := 21) (k := 22) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_13 : OMA.S_oeis_a130012.a 13 ≤ OMA.S_oeis_a130012.a 14 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 13) (k := 24)
    (A := {4, 8}) (B := {14, 15}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 14) (k := 27)
    (A := {2, 7}) (B := {16, 17}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 13) (L := 23) (k := 24) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_14 : OMA.S_oeis_a130012.a 14 ≤ OMA.S_oeis_a130012.a 15 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 14) (k := 27)
    (A := {2, 7}) (B := {16, 17}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 15) (k := 28)
    (A := {13, 14, 15}) (B := {16, 17, 19}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 14) (L := 25) (k := 27) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_15 : OMA.S_oeis_a130012.a 15 ≤ OMA.S_oeis_a130012.a 16 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 15) (k := 28)
    (A := {13, 14, 15}) (B := {16, 17, 19}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 16) (k := 31)
    (A := {9, 16}) (B := {19, 21}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 15) (L := 27) (k := 28) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_16 : OMA.S_oeis_a130012.a 16 ≤ OMA.S_oeis_a130012.a 17 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 16) (k := 31)
    (A := {9, 16}) (B := {19, 21}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 17) (k := 33)
    (A := {10, 11}) (B := {19, 20}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 16) (L := 29) (k := 31) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_17 : OMA.S_oeis_a130012.a 17 ≤ OMA.S_oeis_a130012.a 18 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 17) (k := 33)
    (A := {10, 11}) (B := {19, 20}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 18) (k := 36)
    (A := {2, 14}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 17) (L := 31) (k := 33) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_18 : OMA.S_oeis_a130012.a 18 ≤ OMA.S_oeis_a130012.a 19 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 18) (k := 36)
    (A := {2, 14}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 19) (k := 38)
    (A := {4, 11}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 18) (L := 34) (k := 36) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_19 : OMA.S_oeis_a130012.a 19 ≤ OMA.S_oeis_a130012.a 20 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 19) (k := 38)
    (A := {4, 11}) (B := {20, 23}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 20) (k := 40)
    (A := {1, 2}) (B := {21, 22}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 19) (L := 36) (k := 38) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_20 : OMA.S_oeis_a130012.a 20 ≤ OMA.S_oeis_a130012.a 21 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 20) (k := 40)
    (A := {1, 2}) (B := {21, 22}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 21) (k := 42)
    (A := {7, 21}) (B := {22, 27}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 20) (L := 38) (k := 40) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_21 : OMA.S_oeis_a130012.a 21 ≤ OMA.S_oeis_a130012.a 22 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 21) (k := 42)
    (A := {7, 21}) (B := {22, 27}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 22) (k := 44)
    (A := {3, 22}) (B := {23, 27}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 21) (L := 41) (k := 42) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_22 : OMA.S_oeis_a130012.a 22 ≤ OMA.S_oeis_a130012.a 23 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 22) (k := 44)
    (A := {3, 22}) (B := {23, 27}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 23) (k := 45)
    (A := {21, 22, 23}) (B := {24, 25, 26}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 22) (L := 43) (k := 44) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_23 : OMA.S_oeis_a130012.a 23 ≤ OMA.S_oeis_a130012.a 24 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 23) (k := 45)
    (A := {21, 22, 23}) (B := {24, 25, 26}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 24) (k := 49)
    (A := {16, 18}) (B := {25, 28}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_24 : OMA.S_oeis_a130012.a 24 ≤ OMA.S_oeis_a130012.a 25 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 24) (k := 49)
    (A := {16, 18}) (B := {25, 28}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 25) (k := 52)
    (A := {22, 25}) (B := {28, 34}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 24) (L := 48) (k := 49) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_25 : OMA.S_oeis_a130012.a 25 ≤ OMA.S_oeis_a130012.a 26 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 25) (k := 52)
    (A := {22, 25}) (B := {28, 34}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 26) (k := 56)
    (A := {13, 15, 22}) (B := {27, 28, 30}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 25) (L := 50) (k := 52) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_26 : OMA.S_oeis_a130012.a 26 ≤ OMA.S_oeis_a130012.a 27 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 26) (k := 56)
    (A := {13, 15, 22}) (B := {27, 28, 30}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 27) (k := 58)
    (A := {17, 27}) (B := {28, 38}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 26) (L := 53) (k := 56) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_27 : OMA.S_oeis_a130012.a 27 ≤ OMA.S_oeis_a130012.a 28 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 27) (k := 58)
    (A := {17, 27}) (B := {28, 38}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 28) (k := 59)
    (A := {4, 28}) (B := {31, 32}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 27) (L := 55) (k := 58) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_28 : OMA.S_oeis_a130012.a 28 ≤ OMA.S_oeis_a130012.a 29 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 28) (k := 59)
    (A := {4, 28}) (B := {31, 32}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 29) (k := 62)
    (A := {10, 25}) (B := {31, 33}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 28) (L := 58) (k := 59) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_29 : OMA.S_oeis_a130012.a 29 ≤ OMA.S_oeis_a130012.a 30 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 29) (k := 62)
    (A := {10, 25}) (B := {31, 33}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 30) (k := 63)
    (A := {25, 30}) (B := {31, 36}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 29) (L := 61) (k := 62) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_30 : OMA.S_oeis_a130012.a 30 ≤ OMA.S_oeis_a130012.a 31 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 30) (k := 63)
    (A := {25, 30}) (B := {31, 36}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 31) (k := 67)
    (A := {5}) (B := {38}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_31 : OMA.S_oeis_a130012.a 31 ≤ OMA.S_oeis_a130012.a 32 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 31) (k := 67)
    (A := {5}) (B := {38}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 32) (k := 69)
    (A := {18, 31, 32}) (B := {33, 34, 35}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 31) (L := 66) (k := 67) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_32 : OMA.S_oeis_a130012.a 32 ≤ OMA.S_oeis_a130012.a 33 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 32) (k := 69)
    (A := {18, 31, 32}) (B := {33, 34, 35}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 33) (k := 71)
    (A := {28, 29}) (B := {35, 36}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_33 : OMA.S_oeis_a130012.a 33 ≤ OMA.S_oeis_a130012.a 34 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 33) (k := 71)
    (A := {28, 29}) (B := {35, 36}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 34) (k := 75)
    (A := {28, 29}) (B := {38, 39}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_34 : OMA.S_oeis_a130012.a 34 ≤ OMA.S_oeis_a130012.a 35 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 34) (k := 75)
    (A := {28, 29}) (B := {38, 39}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 35) (k := 79)
    (A := {6, 29}) (B := {36, 42}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 34) (L := 74) (k := 75) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_35 : OMA.S_oeis_a130012.a 35 ≤ OMA.S_oeis_a130012.a 36 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 35) (k := 79)
    (A := {6, 29}) (B := {36, 42}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 36) (k := 79)
    (A := {32, 33, 36}) (B := {37, 38, 39}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 35) (L := 77) (k := 79) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_36 : OMA.S_oeis_a130012.a 36 ≤ OMA.S_oeis_a130012.a 37 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 36) (k := 79)
    (A := {32, 33, 36}) (B := {37, 38, 39}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 37) (k := 83)
    (A := {9, 37}) (B := {38, 42}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_37 : OMA.S_oeis_a130012.a 37 ≤ OMA.S_oeis_a130012.a 38 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 37) (k := 83)
    (A := {9, 37}) (B := {38, 42}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 38) (k := 87)
    (A := {15, 35, 36}) (B := {39, 41, 42}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 37) (L := 82) (k := 83) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_38 : OMA.S_oeis_a130012.a 38 ≤ OMA.S_oeis_a130012.a 39 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 38) (k := 87)
    (A := {15, 35, 36}) (B := {39, 41, 42}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 39) (k := 89)
    (A := {28, 37, 38}) (B := {40, 41, 45}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 38) (L := 85) (k := 87) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_39 : OMA.S_oeis_a130012.a 39 ≤ OMA.S_oeis_a130012.a 40 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 39) (k := 89)
    (A := {28, 37, 38}) (B := {40, 41, 45}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 40) (k := 92)
    (A := {32, 38, 40}) (B := {41, 44, 47}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 39) (L := 88) (k := 89) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_40 : OMA.S_oeis_a130012.a 40 ≤ OMA.S_oeis_a130012.a 41 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 40) (k := 92)
    (A := {32, 38, 40}) (B := {41, 44, 47}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 41) (k := 95)
    (A := {7, 35}) (B := {42, 44}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 40) (L := 91) (k := 92) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_41 : OMA.S_oeis_a130012.a 41 ≤ OMA.S_oeis_a130012.a 42 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 41) (k := 95)
    (A := {7, 35}) (B := {42, 44}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 42) (k := 99)
    (A := {1, 28}) (B := {43, 46}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 41) (L := 94) (k := 95) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_42 : OMA.S_oeis_a130012.a 42 ≤ OMA.S_oeis_a130012.a 43 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 42) (k := 99)
    (A := {1, 28}) (B := {43, 46}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 43) (k := 102)
    (A := {23, 37, 40}) (B := {44, 46, 48}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 42) (L := 97) (k := 99) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_43 : OMA.S_oeis_a130012.a 43 ≤ OMA.S_oeis_a130012.a 44 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 43) (k := 102)
    (A := {23, 37, 40}) (B := {44, 46, 48}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 44) (k := 105)
    (A := {18, 32}) (B := {45, 50}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 43) (L := 100) (k := 102) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_44 : OMA.S_oeis_a130012.a 44 ≤ OMA.S_oeis_a130012.a 45 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 44) (k := 105)
    (A := {18, 32}) (B := {45, 50}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 45) (k := 107)
    (A := {34, 44, 45}) (B := {47, 50, 52}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 44) (L := 103) (k := 105) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_45 : OMA.S_oeis_a130012.a 45 ≤ OMA.S_oeis_a130012.a 46 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 45) (k := 107)
    (A := {34, 44, 45}) (B := {47, 50, 52}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 46) (k := 109)
    (A := {22, 45}) (B := {48, 49}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 45) (L := 106) (k := 107) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_46 : OMA.S_oeis_a130012.a 46 ≤ OMA.S_oeis_a130012.a 47 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 46) (k := 109)
    (A := {22, 45}) (B := {48, 49}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 47) (k := 114)
    (A := {33, 47}) (B := {48, 62}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_47 : OMA.S_oeis_a130012.a 47 ≤ OMA.S_oeis_a130012.a 48 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 47) (k := 114)
    (A := {33, 47}) (B := {48, 62}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 48) (k := 116)
    (A := {9, 40}) (B := {49, 50}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 47) (L := 112) (k := 114) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_48 : OMA.S_oeis_a130012.a 48 ≤ OMA.S_oeis_a130012.a 49 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 48) (k := 116)
    (A := {9, 40}) (B := {49, 50}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 49) (k := 117)
    (A := {45, 47, 48}) (B := {50, 51, 53}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 48) (L := 115) (k := 116) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_49 : OMA.S_oeis_a130012.a 49 ≤ OMA.S_oeis_a130012.a 50 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 49) (k := 117)
    (A := {45, 47, 48}) (B := {50, 51, 53}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 50) (k := 120)
    (A := {40}) (B := {55}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_50 : OMA.S_oeis_a130012.a 50 ≤ OMA.S_oeis_a130012.a 51 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 50) (k := 120)
    (A := {40}) (B := {55}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 51) (k := 126)
    (A := {9, 36}) (B := {52, 53}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_51 : OMA.S_oeis_a130012.a 51 ≤ OMA.S_oeis_a130012.a 52 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 51) (k := 126)
    (A := {9, 36}) (B := {52, 53}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 52) (k := 129)
    (A := {34, 46}) (B := {54, 61}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 51) (L := 124) (k := 126) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_52 : OMA.S_oeis_a130012.a 52 ≤ OMA.S_oeis_a130012.a 53 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 52) (k := 129)
    (A := {34, 46}) (B := {54, 61}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 53) (k := 131)
    (A := {42, 46}) (B := {55, 59}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 52) (L := 127) (k := 129) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_53 : OMA.S_oeis_a130012.a 53 ≤ OMA.S_oeis_a130012.a 54 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 53) (k := 131)
    (A := {42, 46}) (B := {55, 59}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 54) (k := 135)
    (A := {34, 49, 50}) (B := {55, 56, 58}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_54 : OMA.S_oeis_a130012.a 54 ≤ OMA.S_oeis_a130012.a 55 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 54) (k := 135)
    (A := {34, 49, 50}) (B := {55, 56, 58}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 55) (k := 138)
    (A := {2, 54}) (B := {56, 62}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 54) (L := 134) (k := 135) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_55 : OMA.S_oeis_a130012.a 55 ≤ OMA.S_oeis_a130012.a 56 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 55) (k := 138)
    (A := {2, 54}) (B := {56, 62}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 56) (k := 140)
    (A := {51, 55, 56}) (B := {59, 60, 63}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 55) (L := 137) (k := 138) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_56 : OMA.S_oeis_a130012.a 56 ≤ OMA.S_oeis_a130012.a 57 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 56) (k := 140)
    (A := {51, 55, 56}) (B := {59, 60, 63}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 57) (k := 145)
    (A := {6, 53}) (B := {61, 62}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_57 : OMA.S_oeis_a130012.a 57 ≤ OMA.S_oeis_a130012.a 58 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 57) (k := 145)
    (A := {6, 53}) (B := {61, 62}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 58) (k := 147)
    (A := {43}) (B := {69}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 57) (L := 144) (k := 145) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_58 : OMA.S_oeis_a130012.a 58 ≤ OMA.S_oeis_a130012.a 59 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 58) (k := 147)
    (A := {43}) (B := {69}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 59) (k := 150)
    (A := {49, 56, 58}) (B := {60, 61, 66}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_59 : OMA.S_oeis_a130012.a 59 ≤ OMA.S_oeis_a130012.a 60 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 59) (k := 150)
    (A := {49, 56, 58}) (B := {60, 61, 66}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 60) (k := 153)
    (A := {51, 60}) (B := {62, 70}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_60 : OMA.S_oeis_a130012.a 60 ≤ OMA.S_oeis_a130012.a 61 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 60) (k := 153)
    (A := {51, 60}) (B := {62, 70}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 61) (k := 158)
    (A := {47, 49, 61}) (B := {62, 63, 69}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_61 : OMA.S_oeis_a130012.a 61 ≤ OMA.S_oeis_a130012.a 62 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 61) (k := 158)
    (A := {47, 49, 61}) (B := {62, 63, 69}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 62) (k := 161)
    (A := {31, 56}) (B := {63, 68}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 61) (L := 157) (k := 158) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_62 : OMA.S_oeis_a130012.a 62 ≤ OMA.S_oeis_a130012.a 63 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 62) (k := 161)
    (A := {31, 56}) (B := {63, 68}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 63) (k := 165)
    (A := {55, 62, 63}) (B := {66, 72, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 62) (L := 160) (k := 161) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_63 : OMA.S_oeis_a130012.a 63 ≤ OMA.S_oeis_a130012.a 64 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 63) (k := 165)
    (A := {55, 62, 63}) (B := {66, 72, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 64) (k := 168)
    (A := {46, 59, 61}) (B := {66, 68, 70}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 63) (L := 163) (k := 165) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m <;> decide
set_option maxRecDepth 10000 in
private lemma step_64 : OMA.S_oeis_a130012.a 64 ≤ OMA.S_oeis_a130012.a 65 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 64) (k := 168)
    (A := {46, 59, 61}) (B := {66, 68, 70}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 65) (k := 170)
    (A := {61, 63, 64}) (B := {67, 69, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 64) (L := 167) (k := 168) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_65 : OMA.S_oeis_a130012.a 65 ≤ OMA.S_oeis_a130012.a 66 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 65) (k := 170)
    (A := {61, 63, 64}) (B := {67, 69, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 66) (k := 172)
    (A := {65}) (B := {78}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_66 : OMA.S_oeis_a130012.a 66 ≤ OMA.S_oeis_a130012.a 67 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 66) (k := 172)
    (A := {65}) (B := {78}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 67) (k := 178)
    (A := {63, 65, 66, 67}) (B := {68, 69, 73, 81}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_67 : OMA.S_oeis_a130012.a 67 ≤ OMA.S_oeis_a130012.a 68 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 67) (k := 178)
    (A := {63, 65, 66, 67}) (B := {68, 69, 73, 81}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 68) (k := 180)
    (A := {58, 66}) (B := {73, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 67) (L := 177) (k := 178) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_68 : OMA.S_oeis_a130012.a 68 ≤ OMA.S_oeis_a130012.a 69 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 68) (k := 180)
    (A := {58, 66}) (B := {73, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 69) (k := 184)
    (A := {52, 66, 69}) (B := {70, 73, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_69 : OMA.S_oeis_a130012.a 69 ≤ OMA.S_oeis_a130012.a 70 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 69) (k := 184)
    (A := {52, 66, 69}) (B := {70, 73, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 70) (k := 188)
    (A := {64, 67, 68, 69}) (B := {71, 75, 76, 77}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_70 : OMA.S_oeis_a130012.a 70 ≤ OMA.S_oeis_a130012.a 71 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 70) (k := 188)
    (A := {64, 67, 68, 69}) (B := {71, 75, 76, 77}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 71) (k := 191)
    (A := {61, 66, 71}) (B := {72, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 70) (L := 187) (k := 188) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_71 : OMA.S_oeis_a130012.a 71 ≤ OMA.S_oeis_a130012.a 72 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 71) (k := 191)
    (A := {61, 66, 71}) (B := {72, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 72) (k := 194)
    (A := {61, 70, 71}) (B := {73, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_72 : OMA.S_oeis_a130012.a 72 ≤ OMA.S_oeis_a130012.a 73 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 72) (k := 194)
    (A := {61, 70, 71}) (B := {73, 75, 80}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 73) (k := 198)
    (A := {13, 71}) (B := {74, 75}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_73 : OMA.S_oeis_a130012.a 73 ≤ OMA.S_oeis_a130012.a 74 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 73) (k := 198)
    (A := {13, 71}) (B := {74, 75}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 74) (k := 201)
    (A := {44, 72}) (B := {75, 77}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_74 : OMA.S_oeis_a130012.a 74 ≤ OMA.S_oeis_a130012.a 75 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 74) (k := 201)
    (A := {44, 72}) (B := {75, 77}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 75) (k := 204)
    (A := {60, 75}) (B := {79, 80}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_75 : OMA.S_oeis_a130012.a 75 ≤ OMA.S_oeis_a130012.a 76 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 75) (k := 204)
    (A := {60, 75}) (B := {79, 80}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 76) (k := 208)
    (A := {71, 73, 74}) (B := {77, 78, 87}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_76 : OMA.S_oeis_a130012.a 76 ≤ OMA.S_oeis_a130012.a 77 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 76) (k := 208)
    (A := {71, 73, 74}) (B := {77, 78, 87}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 77) (k := 213)
    (A := {22, 74, 77}) (B := {78, 80, 81}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_77 : OMA.S_oeis_a130012.a 77 ≤ OMA.S_oeis_a130012.a 78 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 77) (k := 213)
    (A := {22, 74, 77}) (B := {78, 80, 81}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 78) (k := 215)
    (A := {64, 77}) (B := {83, 84}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 77) (L := 212) (k := 213) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_78 : OMA.S_oeis_a130012.a 78 ≤ OMA.S_oeis_a130012.a 79 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 78) (k := 215)
    (A := {64, 77}) (B := {83, 84}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 79) (k := 219)
    (A := {68, 74, 76}) (B := {80, 83, 84}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_79 : OMA.S_oeis_a130012.a 79 ≤ OMA.S_oeis_a130012.a 80 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 79) (k := 219)
    (A := {68, 74, 76}) (B := {80, 83, 84}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 80) (k := 224)
    (A := {49, 72, 75}) (B := {81, 82, 83}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_80 : OMA.S_oeis_a130012.a 80 ≤ OMA.S_oeis_a130012.a 81 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 80) (k := 224)
    (A := {49, 72, 75}) (B := {81, 82, 83}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 81) (k := 227)
    (A := {63, 73, 78}) (B := {82, 83, 87}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 80) (L := 223) (k := 224) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_81 : OMA.S_oeis_a130012.a 81 ≤ OMA.S_oeis_a130012.a 82 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 81) (k := 227)
    (A := {63, 73, 78}) (B := {82, 83, 87}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 82) (k := 231)
    (A := {67, 78, 82}) (B := {85, 89, 91}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_82 : OMA.S_oeis_a130012.a 82 ≤ OMA.S_oeis_a130012.a 83 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 82) (k := 231)
    (A := {67, 78, 82}) (B := {85, 89, 91}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 83) (k := 232)
    (A := {78, 82, 83}) (B := {84, 87, 88}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 82) (L := 230) (k := 231) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_83 : OMA.S_oeis_a130012.a 83 ≤ OMA.S_oeis_a130012.a 84 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 83) (k := 232)
    (A := {78, 82, 83}) (B := {84, 87, 88}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 84) (k := 237)
    (A := {77, 78, 83}) (B := {86, 89, 90}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_84 : OMA.S_oeis_a130012.a 84 ≤ OMA.S_oeis_a130012.a 85 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 84) (k := 237)
    (A := {77, 78, 83}) (B := {86, 89, 90}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 85) (k := 242)
    (A := {75, 78, 85}) (B := {86, 94, 95}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_85 : OMA.S_oeis_a130012.a 85 ≤ OMA.S_oeis_a130012.a 86 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 85) (k := 242)
    (A := {75, 78, 85}) (B := {86, 94, 95}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 86) (k := 245)
    (A := {76, 80, 85}) (B := {87, 89, 97}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 85) (L := 241) (k := 242) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_86 : OMA.S_oeis_a130012.a 86 ≤ OMA.S_oeis_a130012.a 87 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 86) (k := 245)
    (A := {76, 80, 85}) (B := {87, 89, 97}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 87) (k := 249)
    (A := {82, 83, 85}) (B := {92, 94, 97}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_87 : OMA.S_oeis_a130012.a 87 ≤ OMA.S_oeis_a130012.a 88 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 87) (k := 249)
    (A := {82, 83, 85}) (B := {92, 94, 97}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 88) (k := 252)
    (A := {83, 85}) (B := {90, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_88 : OMA.S_oeis_a130012.a 88 ≤ OMA.S_oeis_a130012.a 89 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 88) (k := 252)
    (A := {83, 85}) (B := {90, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 89) (k := 257)
    (A := {76, 86}) (B := {96, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_89 : OMA.S_oeis_a130012.a 89 ≤ OMA.S_oeis_a130012.a 90 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 89) (k := 257)
    (A := {76, 86}) (B := {96, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 90) (k := 260)
    (A := {74, 86, 90}) (B := {92, 95, 98}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 89) (L := 256) (k := 257) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_90 : OMA.S_oeis_a130012.a 90 ≤ OMA.S_oeis_a130012.a 91 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 90) (k := 260)
    (A := {74, 86, 90}) (B := {92, 95, 98}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 91) (k := 265)
    (A := {44, 90, 91}) (B := {95, 96, 97}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_91 : OMA.S_oeis_a130012.a 91 ≤ OMA.S_oeis_a130012.a 92 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 91) (k := 265)
    (A := {44, 90, 91}) (B := {95, 96, 97}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 92) (k := 268)
    (A := {77, 82, 90}) (B := {94, 97, 98}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 91) (L := 264) (k := 265) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_92 : OMA.S_oeis_a130012.a 92 ≤ OMA.S_oeis_a130012.a 93 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 92) (k := 268)
    (A := {77, 82, 90}) (B := {94, 97, 98}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 93) (k := 273)
    (A := {82, 88}) (B := {94, 118}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_93 : OMA.S_oeis_a130012.a 93 ≤ OMA.S_oeis_a130012.a 94 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 93) (k := 273)
    (A := {82, 88}) (B := {94, 118}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 94) (k := 275)
    (A := {83, 87, 88}) (B := {95, 96, 101}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 93) (L := 272) (k := 273) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_94 : OMA.S_oeis_a130012.a 94 ≤ OMA.S_oeis_a130012.a 95 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 94) (k := 275)
    (A := {83, 87, 88}) (B := {95, 96, 101}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 95) (k := 278)
    (A := {86, 91, 93}) (B := {96, 99, 101}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_95 : OMA.S_oeis_a130012.a 95 ≤ OMA.S_oeis_a130012.a 96 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 95) (k := 278)
    (A := {86, 91, 93}) (B := {96, 99, 101}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 96) (k := 283)
    (A := {82, 89, 96}) (B := {99, 100, 105}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_96 : OMA.S_oeis_a130012.a 96 ≤ OMA.S_oeis_a130012.a 97 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 96) (k := 283)
    (A := {82, 89, 96}) (B := {99, 100, 105}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 97) (k := 288)
    (A := {66, 91}) (B := {99, 111}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_97 : OMA.S_oeis_a130012.a 97 ≤ OMA.S_oeis_a130012.a 98 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 97) (k := 288)
    (A := {66, 91}) (B := {99, 111}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 98) (k := 291)
    (A := {65, 94, 98}) (B := {99, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 97) (L := 287) (k := 288) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide
set_option maxRecDepth 10000 in
private lemma step_98 : OMA.S_oeis_a130012.a 98 ≤ OMA.S_oeis_a130012.a 99 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 98) (k := 291)
    (A := {65, 94, 98}) (B := {99, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 99) (k := 295)
    (A := {78, 95, 96}) (B := {101, 102, 109}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_99 : OMA.S_oeis_a130012.a 99 ≤ OMA.S_oeis_a130012.a 100 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 99) (k := 295)
    (A := {78, 95, 96}) (B := {101, 102, 109}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 100) (k := 299)
    (A := {77, 81, 100}) (B := {101, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_100 : OMA.S_oeis_a130012.a 100 ≤ OMA.S_oeis_a130012.a 101 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 100) (k := 299)
    (A := {77, 81, 100}) (B := {101, 102, 104}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 101) (k := 303)
    (A := {82, 98}) (B := {103, 119}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_101 : OMA.S_oeis_a130012.a 101 ≤ OMA.S_oeis_a130012.a 102 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 101) (k := 303)
    (A := {82, 98}) (B := {103, 119}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 102) (k := 306)
    (A := {95, 97, 100}) (B := {103, 110, 112}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_102 : OMA.S_oeis_a130012.a 102 ≤ OMA.S_oeis_a130012.a 103 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 102) (k := 306)
    (A := {95, 97, 100}) (B := {103, 110, 112}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 103) (k := 310)
    (A := {89, 97, 101}) (B := {104, 108, 111}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_103 : OMA.S_oeis_a130012.a 103 ≤ OMA.S_oeis_a130012.a 104 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 103) (k := 310)
    (A := {89, 97, 101}) (B := {104, 108, 111}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 104) (k := 314)
    (A := {91, 93, 99}) (B := {106, 107, 108}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_104 : OMA.S_oeis_a130012.a 104 ≤ OMA.S_oeis_a130012.a 105 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 104) (k := 314)
    (A := {91, 93, 99}) (B := {106, 107, 108}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 105) (k := 319)
    (A := {56, 103, 104}) (B := {108, 109, 110}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_105 : OMA.S_oeis_a130012.a 105 ≤ OMA.S_oeis_a130012.a 106 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 105) (k := 319)
    (A := {56, 103, 104}) (B := {108, 109, 110}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 106) (k := 323)
    (A := {86, 90, 97}) (B := {107, 108, 110}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_window (by decide) hS hS0 hSsum ?_ (by decide) hT hT0 hTsum
  rw [sumCubesRange]
  decide
set_option maxRecDepth 10000 in
private lemma step_106 : OMA.S_oeis_a130012.a 106 ≤ OMA.S_oeis_a130012.a 107 := by
  obtain ⟨S, hS, hS0, hSsum⟩ := witness_of_exchange (n := 106) (k := 323)
    (A := {86, 90, 97}) (B := {107, 108, 110}) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨T, hT, hT0, hTsum⟩ := witness_of_exchange (n := 107) (k := 326)
    (A := {94, 98, 106}) (B := {108, 113, 115}) (by decide) (by decide) (by decide) (by decide)
  refine step_of_exception (by decide) hS hS0 hSsum (by decide) hT hT0 hTsum ?_
  refine no_rep_of_checker (n := 106) (L := 322) (k := 323) (by omega) (by decide) ?_
  intro m h1 h2
  interval_cases m
  decide

end OEISA130012H1

set_option maxRecDepth 10000 in
theorem OMA.A130012_R1H1 : OMA.R_oeis_a130012_R1.H1 := by
  intro n hn5 hn107
  interval_cases n
  · exact OEISA130012H1.step_5
  · exact OEISA130012H1.step_6
  · exact OEISA130012H1.step_7
  · exact OEISA130012H1.step_8
  · exact OEISA130012H1.step_9
  · exact OEISA130012H1.step_10
  · exact OEISA130012H1.step_11
  · exact OEISA130012H1.step_12
  · exact OEISA130012H1.step_13
  · exact OEISA130012H1.step_14
  · exact OEISA130012H1.step_15
  · exact OEISA130012H1.step_16
  · exact OEISA130012H1.step_17
  · exact OEISA130012H1.step_18
  · exact OEISA130012H1.step_19
  · exact OEISA130012H1.step_20
  · exact OEISA130012H1.step_21
  · exact OEISA130012H1.step_22
  · exact OEISA130012H1.step_23
  · exact OEISA130012H1.step_24
  · exact OEISA130012H1.step_25
  · exact OEISA130012H1.step_26
  · exact OEISA130012H1.step_27
  · exact OEISA130012H1.step_28
  · exact OEISA130012H1.step_29
  · exact OEISA130012H1.step_30
  · exact OEISA130012H1.step_31
  · exact OEISA130012H1.step_32
  · exact OEISA130012H1.step_33
  · exact OEISA130012H1.step_34
  · exact OEISA130012H1.step_35
  · exact OEISA130012H1.step_36
  · exact OEISA130012H1.step_37
  · exact OEISA130012H1.step_38
  · exact OEISA130012H1.step_39
  · exact OEISA130012H1.step_40
  · exact OEISA130012H1.step_41
  · exact OEISA130012H1.step_42
  · exact OEISA130012H1.step_43
  · exact OEISA130012H1.step_44
  · exact OEISA130012H1.step_45
  · exact OEISA130012H1.step_46
  · exact OEISA130012H1.step_47
  · exact OEISA130012H1.step_48
  · exact OEISA130012H1.step_49
  · exact OEISA130012H1.step_50
  · exact OEISA130012H1.step_51
  · exact OEISA130012H1.step_52
  · exact OEISA130012H1.step_53
  · exact OEISA130012H1.step_54
  · exact OEISA130012H1.step_55
  · exact OEISA130012H1.step_56
  · exact OEISA130012H1.step_57
  · exact OEISA130012H1.step_58
  · exact OEISA130012H1.step_59
  · exact OEISA130012H1.step_60
  · exact OEISA130012H1.step_61
  · exact OEISA130012H1.step_62
  · exact OEISA130012H1.step_63
  · exact OEISA130012H1.step_64
  · exact OEISA130012H1.step_65
  · exact OEISA130012H1.step_66
  · exact OEISA130012H1.step_67
  · exact OEISA130012H1.step_68
  · exact OEISA130012H1.step_69
  · exact OEISA130012H1.step_70
  · exact OEISA130012H1.step_71
  · exact OEISA130012H1.step_72
  · exact OEISA130012H1.step_73
  · exact OEISA130012H1.step_74
  · exact OEISA130012H1.step_75
  · exact OEISA130012H1.step_76
  · exact OEISA130012H1.step_77
  · exact OEISA130012H1.step_78
  · exact OEISA130012H1.step_79
  · exact OEISA130012H1.step_80
  · exact OEISA130012H1.step_81
  · exact OEISA130012H1.step_82
  · exact OEISA130012H1.step_83
  · exact OEISA130012H1.step_84
  · exact OEISA130012H1.step_85
  · exact OEISA130012H1.step_86
  · exact OEISA130012H1.step_87
  · exact OEISA130012H1.step_88
  · exact OEISA130012H1.step_89
  · exact OEISA130012H1.step_90
  · exact OEISA130012H1.step_91
  · exact OEISA130012H1.step_92
  · exact OEISA130012H1.step_93
  · exact OEISA130012H1.step_94
  · exact OEISA130012H1.step_95
  · exact OEISA130012H1.step_96
  · exact OEISA130012H1.step_97
  · exact OEISA130012H1.step_98
  · exact OEISA130012H1.step_99
  · exact OEISA130012H1.step_100
  · exact OEISA130012H1.step_101
  · exact OEISA130012H1.step_102
  · exact OEISA130012H1.step_103
  · exact OEISA130012H1.step_104
  · exact OEISA130012H1.step_105
  · exact OEISA130012H1.step_106


-- Credit: @mjkang-estrella

/-!
Split of the window construction H2 of oeis-a130012.R1 by the size of n.
H3 is a uniform construction for all large n (one deep hole plus near-top exchanges
chosen digit by digit); H1 and H2 are the finite range below it, checked witness by witness.
-/

namespace OMA.R_oeis_a130012_R1_H2_R1

/-- Window witnesses for the lower finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 107 ≤ n → n < 23369 →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

/-- Window witnesses for the upper finite range. -/
def H2 : Prop :=
  ∀ n : ℕ, 23369 ≤ n → n < 31741 →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

/-- The uniform construction for large n. -/
def H3 : Prop :=
  ∀ n : ℕ, 31741 ≤ n →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a130012_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases ha : n < 23369
  · exact h1 n hn ha
  · by_cases hb : n < 31741
    · exact h2 n (by omega) hb
    · exact h3 n (by omega)

end OMA.R_oeis_a130012_R1_H2_R1

namespace A130012W

/-- `pcN m = (m (m+1) / 2)^2 = ∑_{i ≤ m} i^3`, written with `*` for fast kernel evaluation. -/
def pcN (m : ℕ) : ℕ := (m * (m + 1) / 2) * (m * (m + 1) / 2)

/-- strictly increasing -/
def incr : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true

def csum : List ℕ → ℕ
  | [] => 0
  | a :: l => a * a * a + csum l

def checkAB (n k c : ℕ) (A B : List ℕ) : Bool :=
  incr A && A.all (fun a => Nat.ble 1 a && Nat.ble a (n + c)) &&
  incr B && B.all (fun b => Nat.blt (n + c) b) &&
  Nat.beq A.length (B.length + c) &&
  Nat.beq (pcN (n + c) + csum B) (csum A + k * k * k) &&
  Nat.blt 0 k && Nat.blt ((k - 1) * (k - 1) * (k - 1)) (pcN (n + 1))

/-! ### soundness -/

theorem pcN_eq (m : ℕ) : pcN m = ∑ x ∈ Finset.Icc 1 m, x ^ 3 := by
  induction m with
  | zero => simp [pcN]
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (m + 1) ∉ Finset.Icc 1 m := by simp
    rw [hset, Finset.sum_insert hnotmem, ← ih]
    unfold pcN
    have h1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
    have h3 : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    rw [h3]
    set t := m * (m + 1) / 2
    have : (t + (m + 1)) * (t + (m + 1)) = t * t + (m + 1) * (2 * t) + (m + 1) ^ 2 := by ring
    rw [this, h1]; ring

theorem pcN_range (n : ℕ) : pcN (n + 1) = ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3 := by
  rw [pcN_eq, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun x => x ^ 3) 0 (n + 1) 1]
  rfl

theorem incr_tail {a : ℕ} {l : List ℕ} (h : incr (a :: l) = true) : incr l = true := by
  match l, h with
  | [], _ => rfl
  | b :: l, h =>
    simp only [incr, Bool.and_eq_true] at h
    exact h.2

theorem incr_head : ∀ (a : ℕ) (l : List ℕ), incr (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, x, hx => by simp at hx
  | a, b :: l, h, x, hx => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (incr_head b l h.2 x hx)

theorem incr_pairwise : ∀ l : List ℕ, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.Pairwise.cons (incr_head a l h) (incr_pairwise l (incr_tail h))

theorem incr_nodup {l : List ℕ} (h : incr l = true) : l.Nodup :=
  (incr_pairwise l h).imp (fun h => Nat.ne_of_lt h)

theorem csum_eq (l : List ℕ) : csum l = (l.map (fun x => x ^ 3)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [csum, ih]; ring

theorem csum_toFinset {l : List ℕ} (h : l.Nodup) : csum l = ∑ x ∈ l.toFinset, x ^ 3 := by
  rw [csum_eq, List.sum_toFinset _ h]

theorem sound_checkAB {n k c : ℕ} {A B : List ℕ} (h : checkAB n k c A B = true) :
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3 := by
  simp only [checkAB, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hAr⟩, hB⟩, hBr⟩, hlen⟩, hsum⟩, hk⟩, hwin⟩ := h
  have hAn := incr_nodup hA
  have hBn := incr_nodup hB
  set M := n + c
  have hAsub : A.toFinset ⊆ Finset.Icc 1 M := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have := hAr x hx
    simp only [Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M \ A.toFinset) B.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    have hx1 := (Finset.mem_sdiff.mp hx).1
    simp only [Finset.mem_Icc] at hx1
    have := hBr x (List.mem_toFinset.mp hxB)
    omega
  have hAcard : A.toFinset.card = A.length := List.toFinset_card_of_nodup hAn
  have hBcard : B.toFinset.card = B.length := List.toFinset_card_of_nodup hBn
  have hAle : A.length ≤ M := by
    have hc := Finset.card_le_card hAsub
    rw [Nat.card_Icc, hAcard] at hc
    omega
  refine ⟨k, (Finset.Icc 1 M \ A.toFinset) ∪ B.toFinset, hk, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAsub, Nat.card_Icc,
      hAcard, hBcard]
    omega
  · intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h1
    · have h2 := (Finset.mem_sdiff.mp h1).1
      simp only [Finset.mem_Icc] at h2
      omega
    · have := hBr 0 (List.mem_toFinset.mp h1)
      omega
  · rw [Finset.sum_union hdisj]
    have hsd := Finset.sum_sdiff (s₁ := A.toFinset) (s₂ := Finset.Icc 1 M) hAsub
      (f := fun x => x ^ 3)
    rw [← pcN_eq, ← csum_toFinset hAn] at hsd
    rw [← csum_toFinset hBn]
    have : k ^ 3 = k * k * k := by ring
    omega
  · rw [← pcN_range]
    have : (k - 1) ^ 3 = (k - 1) * (k - 1) * (k - 1) := by ring
    omega

/-! ### compact table decoding -/


def forceN {α : Type} (x : ℕ) (g : ℕ → α) : α :=
  match x with
  | 0 => g 0
  | m + 1 => g (m + 1)

theorem forceN_eq {α : Type} (x : ℕ) (g : ℕ → α) : forceN x g = g x := by
  cases x <;> rfl

def cbrtGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, D, x => forceN ((2 * x + D / (x * x)) / 3) fun y => if y < x then cbrtGo f D y else x

def cbrt (D : ℕ) : ℕ := cbrtGo 200 D (2 ^ (Nat.log2 D / 3 + 1))

def nmStr : Lean.Name → String
  | .str _ s => s
  | _ => String.ofList []

def cv (c : Char) : ℕ :=
  let v := c.toNat
  if v < 58 then v + 4 else if v = 63 then 63 else if v < 91 then v - 65 else if v = 95 then 62 else v - 71

def toNb : List UInt8 → ℕ
  | [] => 0
  | c :: l => cv (Char.ofNat c.toNat) + 64 * toNb l

def dec : Lean.Name → ℕ
  | .str p s => forceN s.toUTF8.data.toList.tail.length fun len => toNb s.toUTF8.data.toList.tail + 64 ^ len * dec p
  | _ => 0

def fl : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r + 1, X => X % 32 :: fl r (X / 32)

def runE (n k : ℕ) (H B : List ℕ) : Bool :=
  forceN (cbrt (pcN (n + 1) + csum B - csum H - k * k * k)) fun w => checkAB n k 1 (w :: H) B

/-- fields (5 bits each, low first): `r`, `k - cbrt (pcN (n+1)) + 26`, `r` hole offsets, `r` addition
offsets; the deep hole `w` is recomputed as an integer cube root. -/
def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, N =>
    forceN (N % 32) fun r =>
    forceN (cbrt (pcN (n + 1)) + N / 32 % 32 - 26) fun k =>
    forceN (N / 1024) fun M =>
    runE n k ((fl r M).map (fun d => n + 1 - d)) ((fl r (M / 32 ^ r)).map (fun e => n + 1 + e)) &&
    forceN (M / 32 ^ (2 * r)) fun N' => run f (n + 1) N'

/-- the H2 property of `m` -/
def Good (m : ℕ) : Prop := ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = m ∧ 0 ∉ S ∧
  (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (m + 1), (i + 1) ^ 3

theorem sound_run : ∀ (f n N : ℕ), run f n N = true →
    ∀ m : ℕ, n ≤ m → m < n + f → Good m
  | 0, n, _, _, m, h1, h2 => by omega
  | f + 1, n, N, h, m, h1, h2 => by
    simp only [run, runE, forceN_eq, Bool.and_eq_true] at h
    by_cases hm : m = n
    · subst hm; exact sound_checkAB h.1
    · exact sound_run f (n + 1) _ h.2 m (by omega) (by omega)

theorem glue {a b c : ℕ} (h1 : ∀ m : ℕ, a ≤ m → m < b → Good m)
    (h2 : ∀ m : ℕ, b ≤ m → m < c → Good m) : ∀ m : ℕ, a ≤ m → m < c → Good m := by
  intro m ha hc
  by_cases hb : m < b
  · exact h1 m ha hb
  · exact h2 m (by omega) hc



theorem p107:∀ m:ℕ,107 ≤ m→m<607→Good m:=
 sound_run 500 107 (dec `QiMkFEi8LIwiNyMIitjUYjtZAIPp46Iq1YDVGScK2PVoEuvL.QidZIGjNjEKLmIjOH1YTjAzJJ23k4KyzkrKu3xhKwToSK2ExiN2IRIYkidSUQ.QiMiUijNtIGki42IrrAXBrq4uGp7YjCggIJyzF5IyrzIO2OEJ8iCslRKisros.QIBIcYirKdiCLVEIiNLUSi9BIWi99JnidCkmicEiSiNLJoitJUOid8smCtrRW.QP5YvOhQxM2tAYgYj9UACihYHFhjQLfrqYPRCsYvEkjYnEFkYHAL5Y7GgRKO2.QLDIMSCdsROi90pcCtkVtjNyQCo4YvMiARJ2TlKK2KSRF2hrYPFFoADbrpYXL.QC91qoCtFNpjN6AMnlQfZkpY7IClYnKBrYXRhzYXGiDqK2BgAJ2tQBJwPVJN2.Qj9pACQrQTFBxYvIhyCK0R1iJ2X2qN2LBIIWC9JgiCMJIKi97ItCNDpYitjQg.QCcLscCNcpuCdVwmCNCgmB9lI2lR0G2yaQrahNdO2mAYcaidDMQittueitDIk.QJlYHTBjYjMkjA3OCiYrQplYPAKqYDFBhYXLjoY?Cr4YvMhgoI2RjhN2KDQMI.QCtbhYCtqMYiNcIIjdqQEokYTGpoAXCipAfKCmYzSjrYbZvoYTTqnQPXhjIPP.QicsIsiNbNOC9L5wiNdZSitqQYiMacwi76ErCNVZkCN9IQiNqsgCMJMii77Aj.QGC6J2kRqK2NAzJ2nRQKyKiYIyuTkO2X0YQSCdz0iCNT0sC9thaidtQSi9tuo.QplYbBtnY?MppQzAhp4aEnnYDfRqAXByqY3Ck4YHXhApI2sisK2Wh4K2mACL2.Qit8wgitc0wj9MAOo1YnIiiZN2v1JIIitpcqisC0iitFkeitrMIjdhEIKnQPf.QEmQXJo0YbCAhKK0xEyJ2RzIKwMQ6J2Tg4K2IjoJ2SUYM2kAIteidRski8Mas.Q2jRJ2WpwI0HQgK0TAyK2zQiK2LRoI0znYI2OQgIyyUIK2ST4FsrkYXChjI?S.QCqYXGnoYvUwrALLlnY3SpnYvCRpQzMOpQDXIoY3EijYLZGoQPDr5YrKARqK2.QKnQvKCrY?KipQ7CioI7QnpYHDqnYzWlWYTsidKMKiMVQgjddCEkkYHAppQrC.QisUJpiNKIwhtCKylhoJyGiBF2KZAzejtKZCDlQvAPpIbDrmYPTioY7UFlQLd.QCNDUYi9KpgitqcYid6QKi9QMKi8zYkidAYoidyMMiNsEEidKcYidJUoi9QQi.QidJcuitqUOCdsEEitZEkCskIgiNcZSCd9Uuid1IxitqMsid8FoidAYQitKIG.QznQTVokY3QhoYrMN5YrIigoE2EhYbfo3YnQni5I2jwgJ2kACO2IiIIOi9QEI.QidLJnicEMxhs4J2nR7J2kRqK2DwiK2ygLK0R2wK2iABJ2wwwK0HzYJ2qSDG2.QHCJKysiDL0EwoJ0LjoN2OjQYgi8DpiC9cIUidaMii9NCtit8QYiMD9oCtDpm.QWS5I0BA5I2X7CK2EAJK2NV5I2qzIKwFCUK20XAK0SD6J010YK2DRUK0zF6J2.Q21RK00lZK0Q2ZJ2RjgI0LR6J0uwBJ2vTYIyvSCK2Sz4J2NEaJ2RVxJ2SVzJ2.QqnQbGmkQ?IplY7IBlYjGGpYrCCmYXZDpYHBj4YHVEBpI2W2xJ2Q34I0UYSK2.Qi9ZQMiNKMKjtkECihYDLB2YTEAB5J2M1AJ2lBjK2mwQGuElQvUqlYfADsYHD.QjARK2oQwI2sx4K2PwoJ2lhIN2sSocSiN0osCNNScit7UgiNMEgitCVMiNRYO.Q21ZJ2RQpN2JEIIUiNV1kittcwisAIoiNaMOh9NI21YBJ2mg4I0PShK0JzwI2.QkiYzKijIbIE8YzQnggI2vwYJ2Ri4I2HTwK2WyyK0S1wJ02aQJ200gJ2ExJJ0.QC9zgmi9T1iiNMgoC9AkYiNrEoitrgwitBsiCtCROiNaQeiNjsuiNdSmjdiEE.Qi9lMSitLdsitMYui9cUsi9bYuidAAti9KQSi9MJMCtEpeidAEYiNJQwiNski.QUDRK2XQAJ2KhwI2HxqJ22BBO2tRIcohtRM2vBIIMidaYmitSMsCdAwsidAEa.QiNDNOit7Mgh9LI2rExI2QggO2GSIomi9Lxaidkgmi9UJahtKK2Mk4I0xmAJ2.QAShJ0NiaN2qCIQMiNsEqitKRYi9qEki9TQSidhEOi9aIMi9CYaitMJmidBEs.QlgAJ2xAxJ2LhRJ2LSQI2xTwI2MQoI2MghO2iAIISiNJUcjdqMEDlYTLG1YXI.Qi9LQMidSEGidAQMiNSEOi97IeiNKcgid1RUCNyESiNEIKjthMCCiYrGizYfM.QpTgJ2QhgE2ijYDNBkQHFkSQDOidAMIiNJEWi8AIUCdDcSiMJIoidyUMidjUQ.QGBYQiidUcUidawahdRI2mQAG0nlYvMkjYfAl4YHJABpI2HApE2l6YbKhQZJ2.QkhIIGGnYbCloYjAHoYrMClYLAhzYfMhw4EyjkYLCr5YvQgB5I2IQQI2GQQM2.QitSUOi9pEQi8QQYi9hUMh9hF2LjYbKGFZbEBwgYQi9ZIkjNZAKm0YvGigAR2) (by decide +kernel)
theorem p607:∀ m:ℕ,607 ≤ m→m<1107→Good m:=
 sound_run 500 607 (dec `QHE.QDQ6J2TAJJ2QA9O2nAQcUCbkRkjNsBCE5YHbhApN2sCJIMjNyIEtnoGTHnAzG.QMFJIUjtKNCCoYLBE0YLfigJJySRBK2VWgN2LT4oWiNVNWjdqECC3YjOlQBKu.QrBYgSi8bROi8NoaiNFNmjtKRMJnYzQEnYrAKpYPCkoQPJB1Y3OkQJKuyAhN2.QvpYfIB5YXIgAiN2DRY0iiN8JQi9BQMiNdZUj9pQKmjYOCJsYXNB3Y3YgA6N2.Q328K2WowK0R4DL2HTDK0vzhJ0pigM2M0Ygcj9iMEk0Y?YkFjK2lRIK2RIhG2.QS6YDLAyJJ2x07O2kBQoejNkAGklIHRk6YDLABpO2nSQxgjtLJCC1YvGBB5Kw.QicFSqC9ClWCKDApjN6MKnlwuQsoYHZDkYHADoYbAI8YHLkAxIsmgBFslpYXA.QCzaO2MDJQQiM0dmC8rZWh8lI0zFRO2yAQYkitsMUC8bRMi9KVaiNsEiCtqoY.Qi6Lgaj9KRIIrY7QI4YfGihRK0xXKKwtioI2WoYIsQRgM2kAIosjdZAKq5YbH.QWoSK2VjBJoJEkKsUESN2nCw0mir1luj9ENEE0YXGBCSJ2SGqO2yAo4iCdNGG.QKr4SDH0Y7MExoJw2VjO2NTQYSjdyMIGpwSRspIzOF6YPXBxRJ2wEZJutysK2.QQ7Y3IgQiN2QTIoYjtlCOokYbrCmY3Gjiw2KDyYfIjQaJuTQ5EylgIXdPqYLC.QCKDQwjN0NElzYfCgU7N2KDp5ejd1MCEkYTHIqYPFilAXVGk46YDiYbAtnYnQ.QHyCO2PCQscjdMZEKsY3UmkY3UB0YDVIzBJ0XVRKwlRwI2OWRO2NjQIxirEWM.QNCQgWjdslGFoYaCu4YnKhQxM2sCgUmj90ICJ1YjIChpJ2zygKuTJ6J2Iw5Jy.QiddxwidCQvjNFFEjmYLAJlYLZo6Y?QhAxI0RlbK2207KsznQJ0vW5K2BQjO2.QyywsmitCFUjdhIII1YPEgiZN2DBIcYiLsJkC9bkwidcNKiNKckjt8NEKWI3u.QAUqN2NCQMci6L5wibZISiaNgmiMbNUjtCNUrpoWBk7YHHABpI2OWqK2khBN2.QGSgJ2PAKJ2VCBLwQlgN2qDgUei9xUmisVkoC8UFQjtiACFoYXIilY?Ei5YjO.QCsDJkjNJAEF1Y3SmTaN2Ijwcii9CNtjthIEnrYnIL4YHNgABJyxHUK2pQzK2.QC8LxwjNbhEDigyKH2YjEBxIJwVBMO2oCIQeCtSMpid0QwidCZWidqcUirdKw.QSm5J2M1IJ0KxhJ0KjgJsyQYI2v0wI2UWqK2tjqO2lhIYciNjsYiMkBnCM6cm.QjBBN2mRIYkjtIACorQbIKqwaVL7YThkBpIwqkQK20pLKsoCJJwzgpJ2LAxK2.QDmYDFCkYjIimYnGn0Y7EhgYO2ERQkai8dJGCrMEiitswsCtyMajtRAEr2YrO.Qr2YzEhA5N2qSggaicCFUjdsBCJmYLDhh4OfqlQLTlnYffihYXCiVQ?ajtqAE.QIy5N2QkgcQjNUBCixYPTgxRJ2UQDH0F3YXGhw4O2yAIIQCNqQOjNZAGHnYbE.Qi8rFuid8YiitUJujdTACjloiOB4YzMBSxN2wAIYSjNqMGn2Y3OiBpIuy1hK2.QiiYbBikQfTPsIfZGoQfFN4YDHBBSK2HwJO2RBY0gCcrIxid11ui8VAtiNdqc.QCrYPJI1YzCgyJN213RMKjdjACmkYfZH8YfKjgwJ2DhoM2PWIQkjNjAKHl4WT.QDiAXph3YTTFBpM2QRgUejtqECjloGNC6YjCgBZKwUpCO2W0IIOjtrIMqlYHB.Qj9TECkkYbhljYfKHrYLAnpYfGBrYbGw7YrSISCO2RBIUYCt78kC9LQrj9zFC.QidEBnisRQWCdqoYitKFwCtCkejdyQGG1YnMlxxN2KCQQQCbjEQitlEiitNKO.QhgZJyX5aK2U07O2nCApoitLNaitpMMC9dEGjtyQEG1Y7KgBRJyKxyO2ozIQU.QC1YvIiwZJ0TU9KswCRJ0QQ9K2Lh4I2IRwJyWV5M2KCQQxiN7oYjNbEWs4YjE.QhgIJw1o4JwIQzJ23JyK2pxIJuzToIw2IJK2OCrN2nAwArit6EKjdiECiqo_O.QMXInUitRIiibbQKiNS0miLBsiCdlcwiNFqiiMUBrCtAoiC8EdWjNsBCH2Y7G.Qm5YfKjgYIwqEtK2xT7Ju2l6O2IDR4eCdhkoic8Rkj9DFIlkYHVklQ3SDkYPT.QCtFCpiNiQSjNjIKHoA?QhiYTBHpY?GEnYXGhkInOKmQTGCswaNFrYDXloQHh.QCNMYOhq0IykgoIyV2oF2C7YHJDxoO2FyYUOiaJEsitRQmiqJwmCMJgWidE9q.QFpQzSJpIXThyYfVAUSJw2loO2KDIYejtrECi1YLCADiJ2xXALusjKO2KRoYW.QKSSKwmBSKwR2zK2LQQM2oAYUOibawmCtcBpjdrEKHlQLjmpwWIPqYTlNpQTA.Qj9ZAIokIXNQqYPAM5YXCgSTO2pRYYiitiQYitMYkiNLMYj9qMIo3YvOCBSJ2.Qp4YDHiyRJ2MjYE0jqATTCmYvCBkAbEqlQHZijYDLn5YbIBBqK22FiN2kBIIo.QTooI2wRAJ2FRZJuwhiJyQh0O2uGIQUi9t0mCN9NOjd1FGHoYbTqlYbCloYHh.QiNKssCdDQQjtjEErnYPlJoYXED7Y7KgwqJ0UEBKykhaK2OWoJ0MxxJyvDJK2.QCdCReiNMFiiqCoaCtVUYjdcICk3YXPBx5N2uAocSid15githUWiNcsgCMLIW) (by decide +kernel)
theorem p1107:∀ m:ℕ,1107 ≤ m→m<1607→Good m:=
 sound_run 500 1107 (dec `QiZJEkjtSAIG2Y3OmBhO2SjIMoibklgjNaECs7YzUoo0O0VlBtiDtNGCOL.QHRhN22iwcQjNrQEl1YDTIUaJ2xm5JoRW0O2qigUOj9JAQL2Y3KgApN2RkgUU.QQSIYij9NAYu6YPLBSBK22RoJs0HKJ0OgkK2mwAN22EgYOjtJAKppYPPm5Y?Y.QicMMvj9zdEr2YfVoi5K2uhiO2vWQMMjdlAIKmQnMqmYfMHnITPI1YzQBCzN0.QAxYJ01xJJ2ylaO2PlIMYi5b9kit1ZkCMaAnid0ouj9blaQ7YTNiVDO2uAYQa.QywyN2w1gYSiNUFojdqASQ6YzKkyCO2RRQQWiMzwuiKDguipkVtjdjdEDyYXX.QOjYoqjtqMIMpYLbDpYzQPowajh3YvSByxN2zFwgUCdlYYj9jREG1Y7WHTDK2.QPBocmi9JwaidrYOC78Iaj9cBCIpYHBn1YnQlB5JkLQIKuIyzK0HxyKsDQ5M2.QqnYHVBigCXG8YrGhBaN2TTIcki87wej9sAEEn4SXGl4CZu3YfVmwBKozYqN2.QCxAKy2ayO2IygcUjdjJWTs4uOLoIDDt7YnEAzqN2pAQQkiNEQaitCxcjd9pC.QEqYPNkqYOPLnYTfypYrAy7YXXniRN2uAYQgidUJYjNbZIGkYPJpoQXdFzYzO.QittywitVFUjNTFCjiYjEDog2QhjQnKT8YbbIhBP21ZSoYit1EWjd1AGqlgCf.QkzY7MDxzO2pBQcSittVQj9FRKzrgqQS6YvSBiZJ2MRSJynRcO2shQwai6dUg.Qm3YPTIxrO2thQkqj9KBOJ2YDRjAaN2uCgYcjN8IEkzYbGiwpO2xHIIkjtTJC.QidqoWjNjEEo3YnEgABO2vAQwgjNLVCGmY7OG1YLbmwgK0sUAP2GyIUSjtJAC.QnnQbGm2YzEgDaKwwDKN2jAIFni97EnjdbAILoIzEk0YDNFSRN2QRQgei56cW.QkyRJ2QloJuoRyK2V1rO2nCIIYi9KliCcCFSidtJsjtiMCjmYPfFlY7ICiYfN.QDBo8wjt1ICm0Y?MCRhO2JUQQOCtt8ohskM2zVxgqiNdeej9TFEomYLBM4YHZ.QL3YDRBhZJonQcO2VnZgUjdaEEG2YfLkA6J2swgO2GC4wajtMFElzYXJhAhO2.QiclkqjNMACH0Y7GgzTO2qhIcoiNacwjtrBEkoIDZo3YLhrwoN2jAQosjthAG.QjNlAIL8Y7GBBRO2zBQcSi9UNeitiMOit9pijtqAGl2YDTlhyO2W0IUMCtjge.QCBhJ23hiN2mCIYmjNrQSq4YzIBBMO2ukRcSj9rACD5Y7IiR7JksQaO2N0okU.Qj9TREJr4aFrmIbG06YnKgxhK2XzTKyNyrO2jAYQiidVsaiJ1FIj9SBCF8YzU.QidJQoitbtajd8QEI1YrEgk7K2JB0KklRbO2URIIOj9ECEF2Y3UgCqN2JDIUe.QEoYfFij4OHw7YzEgkjO2SlIMKi9LJSjdSACCpQDDq2YrQBhBO2TEIMpidtIk.QtroGJTsYXbClITGFnwGfV7YTZqwQN2VBgYYj9bNGEzY7IASaN2PVKgYjtLJG.QjdNREspgSlh3YvOA16N2yTJ8oiLtAjj9iIIn7YfIiyCO2mC5wojdrMCFmYbD.QkwYJ23QBP2SlwBtjNKAEH7YPJCxIN2wCIUUjNJAcRpYDbQ6Y3OiT7N2NFQUO.Qi9EUei8yEojtKZIFjYPCB2Y?UjABJuRYrO2MBQgSjNTNIqmwaNLqYXDH0YLL.QitESKjNUAIl0YzIgwxN2zyIQijd7EGH1Y3WhCSN2DBYAjibbMqi9FGWitLhs.QCrNquj9rAEwoQHDKrY2EHkYjGn3YbIBSBP2wnJYOjt1EEj0YLjigwM2LEYcU.Qm2YfFBBRJutERO2HRQoqjtaIMopQ3KCi4SNnp4WhDyYDXkABO2USAlWC7xMc.QjtDRGljY7UplY7AJo46CjpYvOjkYLjNoY?CG6YzEhC1O2ujZomjNDdKHlAHD.QElYrIK7YTCAyyKosDJJ0Mz4N2oCJsmid6IWj9MAInoITlr6YvSiApM210gsY.Qm7YnEgwxO2HBY0eCKT9uitigwj9iMCp2YPXJxoI03pQJyjARO23yIIkjtpIC.QDd8YKnrQfdo6Y3SHRLO2tlJggiNcIIiK08ki91EejN9JCCiYzCsnYrQnmYXp.QjNbFMNa4_gCNykmitDEMjtEGCn0Y7EAUqN2jAg8ojtjhEI1Y?clhRN2oyI0c.QFS5M2RWIMWitrNMj9sECE2Y7ODxgKwN0QKyxWcK01ZqKsITCO2rUAlUibrck.QlnYXlBjQXTl4YzUhRpJsTB0O2oBAJvitUMKCLZwejtyIOLoY7CKrY?GL5YnQ.QSypN2LToogitl9sidzIYitrsojN6ICJlQPJC3YbGAhpK2yRqN2qAosqjNsMC.QjdSAGR7Y?MAhSKuoi8KuwjpK2GC1KywHpO2tTQ4mj9TAGl7YzOigZJqV6AKy.QN7Y3QGxhN2xCwcSjNlFKM4YLThQxI2OyRKwuUcKqxC6J20ApM2wGQgiitI8i.QvArKuMzQK2OSoM2NFokUi9d2eidzUmjN1ICEzY3OmBBP2pTpNrjddICFlIXC.Q0ZZK2SHBJmSQCP2oThUYjtsIGkyYLjDS6K0wkoM232Rkij9QEMn2YDbgQxIu.QASxN2RCIMUicZEujdSAUP8YDfgByJuwRkO2Q0pcUjdzMEHmQ3QO6Y3UjgZJo.QFsQ3ShyYvIiw5N2UyogSCtNqijtzQGnrY7AGlYDZiiQblipYPHvp4eBN8Y3Y.QojgcYiNbxsi9AEWjtNhCpp46KkkAHhJq4iAq7YTCAyRJ2326N2HCI0kjt0UG.QNpoiEqmwOfFsYbNEmY7SE6YDNAFbO2ISIUYC8AIkC8lUsjdaEEjyY?MgApM2.QjdsBCC0YDXG3rK0xjkK23U4K2Xw4M2tiYQSidykmiN1MsjtKNKnoQ3Ajo42S) (by decide +kernel)
theorem p1607:∀ m:ℕ,1607 ≤ m→m<2107→Good m:=
 sound_run 500 1607 (dec `QuJ.QhwwN0HjABnj96AEn5YnMCWLO23IgYQCtFkij9TEEm5YnEghsO2QGSBrjN9hU.QirltcjdLNIR8YfZCBDO2MCQUkj9rQEspQPCM3YfMBhTO2TRgUcj9rQOM4QbZ.QCdK8iC58EECsCFsj9TlQJ2YLfISxM2wDgoojdCJOqnIzQCyY3UCR5M2wCRMQ.Qk7YvQnQRN2sSYsujNRAiS8YHVgiBO2zzIMcCLSIkjtTFMr6YzEBzxO210hUU.QjA4FljNchKHkIDJW8Y7GgwIN2iA4MrjtsICtrgKLJ2YfCgR6O2S0IAxjNkAC.QjDDO2pThoiCN6EKjd9BEvqQXFHpgyAy7YXHBUSN2KBQIvjNEBQJ5YXXiwgO2.QlxhN230YcwjdblCij4OAL7Y7MAxKO2VFYQMiNFeqiKzMUib6YojddJCH7Qfr.QDxBKqPjgN21oIUejNsMGlrY7MM7YPbmQRO2vjgExC8rtkC9btajtDBGN4YPf.QjgZKuVqqN2MDJtsC8rdaCpAYkjtMNKH3YvMhCkO2thIMUiNVGIjt0IEn3YPJ.QEnQWDIrIrKixYDbgBLO2zCoggittoWj9MaEj0YDTGxgO2tlpYijtjAYt5YnK.QjdcNCm1YPhCEDK2tVkO2nhgwej9zUCm4YbRAUjO2KTZQqiMlNsiNcEKjddBC.QK5YnKhgsO2ynIIGC6icUiLT1wiKUJWjttMEllwCHh1YbKBDkO214wcWi9FFn.QjtyQCjlQLLz6YDRgggN2UTggai7NuYjd6IMOsA?KkyYTPgAxM2MEJIgjNJAC.QkhpN2rkJIejtbRCC7YHhjBBJ2KS6O2nSQYcjdDJIG2Y3CgA5O2phYoairdYo.QkoInOC7YffDBKJ2RExM2UZ5VtjdCFCG4YHfDUSN2FBgYYicTRWjtdBIH7YfN.QCNTVUCtsteidNRojtKAQN8YHFhgxN20IIwgjdjNCD1QDVg17O2L1ZBnjt1QG.QKnYvGq1YrKg17O2uCoYOCsKVcidsIejdFNEn5YzIigYK0SQCL2umgN2JTpwm.Qi9Cxoi9rQwC9z1oitLMajdcAIOooGBH0YLThTyJu0pZK0yoaO2yUYckjNLAM.Qp6Y7UhwCO2TEIQQjd7YKL3YXIAyRN21XRQOiNTNkjtrtIG1YTEgxDO21zQUu.QpBCP215qYUjdVJOo4YvGiSbO2VZRxmjdESEE4YnIiTaN22UIcijtdACmlYrA.QCy5O2SHYccj9jFMI4YHXAB5I0vCBJ0XlKO2vRIouiZVymj9VFaQqAbRv4Y?U.QMoQ_MppQvAj2YfdBR5N2TBYYej9KNGH3YfMBYUK0TBxN2zmaQkjt0MMJ1YbI.Qi9rwaidDQQCtiMsjddEGn4YflQi6N2sEqcWjtlqKo1YXIgBrO2Q0QYaj9lFW.QjtkEEmlYjIN3Y3WgB5O2xR4kUjt9MEq5YfMi2LKyrApJ0MR4N23oKkqCrCpk.QjNFBImmYTRByYjOgSjO23IKQMj9yQCo7YDVCV9K2swCL2VU4I2rh6N2MEYUk.QjdlEKypgSNwpQfZw5YvICBpN2zlgYUj96AKo5YHZhE1K0rgQJqNVAN2MUJse.QjiCL0TjIN2FiQMmjdlJKH2YXpkAJN2mhIkmj9yIOo5YLNlBUKmVxgO20ERca.QQGQUcjdkJGHnYONI5Y?cnxZN2ySYQmjtrECr6YXdkyxN20RgYajN0QS27YnI.QomInKKrInCQpYjMB1YDNERhN2ohIQkjtCBMSrYLZH5YbZDx7O2HBwsaBcwN2.QVhJN2JjIcwjtsACFjYLCt6YrGiBMO2KCocujtDJImzYTEB2TO2SDgBpjtVEE.Qu4YvOFxYN21JRUOjdDJCE4YfDg1DO2WEgksCr99uj9jpCGkwqQCzYLXIV7Jy.Q2UokaCJrYQid0dmjN0ICp1YXIjiZN2xVo0wjd9MEk3YHXlxJN2DRIwojdqEO.QlAjKyITRN21RAlajdyICLpY7Cn3YrIiwoM2sVQocC67MOjtiAOM3YrSnCLO2.Qj0YbrEBxJ0RYpN2r0YQSjd6ACG2Y3MhB5KyIwiN2myoAtida8ujtUAGt3Ybj.QOQCL0LDxO2MlIIojd0BKJ3Y7WhgAN2LRg0wDNNAKo5Y?MiwgM212ygajtDBC.QjdsACGk4yUB7Y?UExwN2yhY1gC9dRrjdtBCl1YDRgzDK2tkBJ02RCL21WiKs.QjdbIEjiYbAiyYzIjgxN2w0IUuCM0EMBdLO2sRYgcjt6IElzYfCgwpN2s0ogU.QitSUMjNtFCn7Y7MBl7O2IjgYWiccciCdawuj96ECooYLXM8YrGCRZN03FKYm.QlRIMgjthMED2YHJAyxJmyWTO20HJQUi8AUWjdSAIs4YDFBxSKwkgaN2rjRQu.QSkCL0RxkO2mSAloitblqitCNsi9ERYjdLACnm4_GSqw_Ix7Y3IjhyK2yAZN2.QKDqN2yzg4kjdyIClmIjAO8YjMkQ8K0zFBL2T4yN2NmJQYjtrFKI6Q7Ih28K0.QhgYJmuTkK2wEBN2OCYcQi98EijNqAGm1YPFB1KO0tA4kWidEFKj9aEED0YHZ.QPlRMSj9QESN3YjKCBpO2LUIgcjddEEm0YLVDxwM2NTJUWi7LMrj9IASx6YPL.QhiaK20h5M2LThcYj9kJCiiYPBNoIzSjmITCDrY7SK2YnQjScKu13QJ2TAZO2.Qj9VRCn5YHHAiJN2FRIscjN9JGk2YjKDhJJ0wAKJ2FiqN2UB4gSjdTAGl2YXI.QihBL23kJO2L1gsYj98VCk1YnEhSaO22IIkWit8JOjddqCCzYLbiR5O2uCA1s.QjtrdCCkYTlE2Y?CgRqN2uEYQQj9VeMI7YrOBR5IwPy4N2LTIgWjNyEGn7YXI.QmjY?Uj0Yfhpg7O23iIggjNLAKG2Y?OlAJN200IQSjtNVGlzYfZlgoN2LkQYa.Qi9AEmj9kAKo1YPEhDaO0MUZxgjdtACC2YzOkDaJ026gM2T1QgqiMbNpjtIAC.QCclMojttdEHrI7Oh2YLXpAiJ2WagN21AIYQjNlJGFoQ_ap3YTHiRqO2qRYck.QjdJAQL7YnGgBRK2XHpI2TxDLqohKO2qAQskjNbdCjlI?So0YvKjyJN21JYYg) (by decide +kernel)
theorem p2107:∀ m:ℕ,2107 ≤ m→m<2607→Good m:=
 sound_run 500 2107 (dec `QARqJonhZN2sEZUkD6DNOII.QB7YjOBR0O2OFhcaj9CFILnIfhOsYXBE5Y?Uo10O2NBI4ejdEGOLoYHbC6Yfb.QHD0O22CQkkj99AQL2YXIB1yN2vzAJtjtqEGE1YPXHyhO2SH4gsj9lEQKoQPB.QCjkOmsjRoij9TdGI3YDPi0qN2Oy4kijtFWEK7YTbggZN2VDIsmjtsMCC5Ybl.QE7YTEhBSN204RkUi9IsYiMV0mj9ENWs2YXbDR6N2zIZxcjtMaGIlYjAL2YjM.QgjiN2PSY1ijtqACI3YPhmQiN2RVZkWCdbBjjdrEEk0YTnLxYN2nRQcQj9tJC.QDxoM2MUJUijNFZEsqYXpDoQLF2r4elikYrGt7Y?WKSaN2xFBStjN0ZMo2YvC.QXX60ujdzQSr5YvQEHMO2zGTkYjtbEQL6YXfqhyJ2UDBN2qUINpjtjhCjyQrQ.QjNcJONnAPHi0YfMiiJN2zHoocjNLAKo6YHPhyhO2uBIYwjN8dOL3YfXjwwN2.QCxYN2uUY0wjt0NEp4YjOBBKN2TEIFpj9NNCL5Y?aJ1DK22xyN2s0wgaitVdu.Qj90VCG0YfZKRKO2mR4wqC8LYui8iYwj9DFCJ6Y?KimkO2tCoYajN7MGs5YfZ.Qt0JIoj9VAGF5YfPAD6JmqCcO2uUAJtiLV9qjtNBMH6YzSBjyKqDwoO2SnaQq.QjdLNMooYPJw4YfIBD6O2S2wwqj9NdGkyYfhExwN2WVoccj9LBIm0Y?agkjO2.Qm1rO2sURgcj9teCLqIbLM5YrMhQJN225xJvjt8QEolYbjlzYnOl20O20AIIe.QPDRMYCpLJaiszQiiLNGujtcpGIoIXCt4YbNgT7J2tlAO2TTIpejNVmMJ1YjO.QiMi4uj97IEDzYrEBGcO2JUpkcjtUACo0YTfCUzN2HCIEljtVaCj1YfTniyN2.QmCA9gjtTlKp5YPEgz7O215pUti9lSmj9LAMomQXCLqI3MB1Y3KExgM2yIKAv.Qs6YDfugJO2pTQcoj9NKGS7YDXiBRN2xRIUujNtJCF2YbZlGMK2Hj0KoOEDO2.QG0YvMlxZO2MUI0ujNTBEu7YXHhz6N2IRQsYjNUEGL6YffhACO21AIcqjN8UU.QjtpAOL4Y?YADiN2SYRMejNzQGp6YHZnwqJqnxBK2NTFLu2HxN2X0hUSjdVJI.QomYrEL2Y7aA1qN2SUgUMjd6AWP4YrMEBRN2TJJQQjN6QEmzQLjGWDO2Ljg1q.QDxoN2rjR4mD98RGk1YrSBV0O2zyYccitUYgj9cIKq6YPfFBpO2vyQYgjtlmG.QPmpgWit11ujdsRGJlAXRi4YjMhQxI0rhZK2TIKO2pi4kUCd7QxjtjRQN6YXX.Qg0yK2kgRN2oRYYgjd1ICr5YDRmBBN2WY5saj96UEK5Y?aDhTK2EAFLy3ZgO2.QD9VuMHlYfGCjYfts4YTXhxJO2zUIMWjNaEEG0YbnrBaN220Ipej9MACI8QvU.QBSZJmRlJN2yAQgoj9REWy7YPXJx4M2WqpcujNZICpngShw4YTZJBaN2zigUc.QjtspCQ5YLhChDK0sFJO2vEZQQj9tECm0Y7SIiRN2QEoYejtNRKnoIflq7Ybj.Qw5YTlmwgM2xDggqDdlhMn6YLfjRDO2LTRQaCsRInDNLAMS6YPVBxoM2xA4se.QidtIOjtlaeQ6YXjkB6N2XyooYj9zQEH2YHTjD7O2REwcQidAQrCrCUkjdqEU.Qh0YPHgQZJ0iASN2yBYBrjNMNGO7Ybbog4O2tlqcajdUBCH3Y?chRBO2pS4kU.QN5YfKAU7O2HTwsqjdcNGProKXmrYfKkrQPPi5Y7Wn4sO2zWIksjNFBMInYTj.Ql0YHTE1iN2u05gYj9TBIIm4WJIsQLHhhYnKimA3OL8YPRHiZN2xDR9mjN1MI.QRDAxgjNFCGEqQzGj3YPCgyqO2sUhYSj9cEQq4YblsCELuxTEP21GYUaDtLRC.QjN9NGEzYfKCSRO2JUhUSjtbAKIsYjKk5QbltksO2sCQUkj9iEQq2YDdiz6N2.Qi8AIrj9sRYtrwyKvrYbLj0YTfkBKO2WpTMIjtbFII7YHVkw5N23RYcaidrIw.QszYQkjddyCo2YXLjgYJkERaN2yBIQiithgcj9pACj2YbGhQ0K0v0iO2Xnwco.QFxSKytlwM2QT4Elj9DNQK6YfpgQ6N2qUR8sCdMVUCscMkj9yQGp6YzQHxxN2.QjR6JwzXjO2thIIYCdMZUi8hkajNVZEnngGZn3YfJjCSN2lBgYaj9UlED3QXf.QrQJO004rkgj9LdIq3YnMkghO2VywBjj9DROt7YXHA4FP2PWoggj9dEKt3Y7I.QpqIjGN8QbXiW8O2xAIFnCdbUMirL0ujdjVKn7Y7QDypN2kRg4ojNVCCH1YXh.QiaKEOjNzICIrYLNJ7YnIBEzO2IS4Erj9zFQq2YfEh4kK0xADP2QFiYsjN9FE.QByiK01kEL2lR4N2qUgFtjNqEGH0YLRhxpN2JDRkUjtTdKp1YnQghCO2PWYcQ.Qj1YzQBCLK21pgJ2S3hO21VYggi7lxaj9UhKJ7YnIAjLO2LBIcSjdyEIu5YrE.Qm2YPfuwZN2y4R1wjd8dSr2YHVGyhN2uV5Ipj97MEo1YzQhRZO2PkQQMjtTlC.Qir1VWj9zZWw4YPDgSaN2tEYsajNVACklYzWB5YrODCaJ2QGqN2O1JUojNVOC.Qkl7N20khsajtsASq1YTFg0jO2DRYQkjtkAGk0Y7OBDqJ220TO2TCowiCt8IU.QL0okoj9TFMO5YbbBiZO2WpzgUj9KNEK3YXHgETO2qEhUajNbEEGsYTbk6YzQ.QF7Y7QlxpN20DIMmi9TtwjtUECH1YXhhCiO2yUQMiithQsj9TJEDzYXbsmcO2.QhxYHHCSJNw0Dpkuh8VO2Oy4kujd0UEjmYbho4YfdAxyN2Hyg0oj99ICijITR.QDzZN23A4oijd6UGK5YXHBBxO23XQwajNRAKw5YXhCWcO2WDo4wj9qAIrmYOj.QIpQaRFzYbZhBBJ00IhO2xWYUWjdTlGF4YTGiwSK20SZO2QCgElj9ZIYR5YvO.QuBQ8wjd6UEpnoWRl7Y3SCybO2WDxsaiMkUcj9EFKo0YHNES6O2WHo9gjddBO.QjdLhCq5YThKhxO2tkR8kDdFOMLoIbNG2YHbMxqN21AApgjtMhGp2Y3UnCaN2) (by decide +kernel)
theorem p2607:∀ m:ℕ,2607 ≤ m→m<3107→Good m:=
 sound_run 500 2607 (dec `QiddWYjd9tYuH.QmUbO22BA1cjN0QGl2QTdthCP2yF5Mvj9NNIK5YfGCDTKs1ZSO2UoA5siaCMg.QRVwN2U4hYmjtVSEDyYnGigwO01VIYgjdMdWN6YHLjkqN2XJoIrj9FBEFzYTd.QjNTVGJ6YblBiBP2py44ki9DcgjNRECF0YThBlDP2UHBlUj90IIH0YfKjDiJu.QC8YPVJhpOyT5JUwC8NRMjtjMGu6YTZhwqN2uyQOvjt1UMH5Y3QGyBN2FBoYk.QixYbZDk6N2x2QUgjdCNGl0QPjLBsO2UyQ5ujdlSIL2YvMEDaO2NSIgij9ZAC.QgkbO2L1ZYYjdLJYu44CfCCiN23o48kDdMACi3YrQEDCO2WThUej9sEOKqouE.QwViBlD9UVGnlQfGC3Ybhjj7O2TFSMSjNlBMR7YXLBSrO2TCgUQjdVVER6Y3K.Q0rY2Oq2QXVAlkK2qQ5O2TBIcojttBOu4YLhA0sO2NV4ApjNsAGo6YfZgAzN2.QWFSQMjtZIGs3QLZB0KO2xz4Apjt7Ye2rYXVm0YHVFCqN21EKMsiL94ejNbEk.Qm1YDZAxYN2wVKoWj9ZESN3YHfiAiK0tlAN2VmBleis0pWjtLAMo5YXICCqN0.QgRiO2vmaBxjtKFEJnY7aEzQDThRzO2UCAOrj9cFED4YHVC1zO21DpQtjtEWC.Qq6YfVDkyN2OCQ5ijtSEKt4YHTgU7N2QmoFvi8jIIi4jgeis0tcjtNCFF3YfV.QACDO2vjhkijddCGJ1YnMkziN2mAgociscgwjt1BEw4YPjhS7N2V6A5wj9FOG.Qq5YPRjQ5N2ojIIsjNUVCrogmIE1IflCFzO2VJ0gsir9VMjNduIsnIaII7YLh.QOkBBnjdMAED4QjIAkcO2NEgUOj9jdIG1YflvhaJqy2RO2UGJtYiMKssjt7YG.QWXCBnjtNKOI2YbdiASO2zXJcWjt8IGm4YTLhQiN2MSwgajNtEIF2YXEgjSO2.Qj9qEEEqYTjn5YPlvBZN2tRQUujNDJMq7QPlFhiN23EQYYj9NdWP4YbJCT9O2.Q0Rw0cj9kEQL2YPXERRJ2LjyK2Fg0O2nyYAjDtLhGkpwaTP4YTbniKOyvWRMa.Qj9EWQt3YLJhl7O21misaidECnjNcIGz7YHPjD6O2THYkkjtlWCl5YDRDyCO2.QO4Q?SjghN2U25wsCNBYsjtViMH5YPViGUO201Q9ujtdKFK5YDVj1jO2U4Atg.QjNDRU2rADBR5YfrBRjK0wBBP2V6MIkj9NOOqqQrQB1YbjA1iO22nI5mjdF2C.Qm4YXbGRpO2PGg4wj9NyCn1YDLDWcO2WaIsmi9VGpjdlKIF8YbbF1CO21nrge.QskYkUiZTBtjdrEMKpA?Ai6YXIgzkO2vWRkgj9DVIu3YbfpwBN21ThUsjtNCI.QV7Y3EhQiK0rQZN2V5LoejNtECi2Y3EAxRN2OSQFti9NQkjddGVr3YzUBWkO2.QADCP2QUJcmjNFWCHmAaFG6YfNAkbO2WJLcej9llKt4Y7ME17O2WHb4gj8lVk.QrTRRrj9jpIG0YvUhggM2UXgUYjtyMGr5YTVDW9K2ywwN2MBYsgjNrQUt3YfM.Qj9REED1Y7YjgJO2QkIYQjNRAQq6YLZDiJN23yIIwi9MJvj9NdKq4YLhITiO2.QjdLBIF0YDVpw4N233JIOjt8UGn6Y7ahljO2QHj0iD8dKVv4YbIATCO2KDZYv.QszZK2x1gN2U4LIIjNFGKn1YHHBDtO21ZMQejrtEKN3Y3UiBBL20FcO2yAQFn.Qw6YnQgwAO2uUIIWjdKASNqo_KB4QPTIRJN2znaomjNKAStpYnGC6YTnyw0K2.Qm7YHXFC0O2vzoowjtVdIm0YLfBj7O2QUwwcjNsZMJ4YHREh9O2SWBlUDdFCK.QDj7N232wsYDNFdGH4YfTgl9O21Yb4gjNEZEJ6YbKkAbKuzS4O224ogejsspC.Qj9tGJmrYfHE7YLDAUzO2WKSQKjdCBWW8Q3KC2DL2uC5M2SnKMOjdUlGG0YzM.QC6YjMDR0O2P1oIrCd6ESj9jBMH0YbIhkaN2MDJUojt0IKL6YbjGiCO2WpZFt.QgRTO2yCwExj90RIP6YvMCypN2sCgYUiNTUtiMsQej9zMQTsYXZilYnQGlQ3G.QTXxM2KUQMujt0QKy7YHdpgwM2Q3ZccjNNhIL6YfDgiBO2LVQUQjNdEIlzY7O.QwGgwojtdSELqwCFrmYrMh4YDVngYKkIjoO2mRwgki6RUcjNyACq7YbTliBJ0.Qj9FJINoQPDj5YDRmQFL2SWYKuVTEP20CYApC8rRKitIIOjdiAGn0Y?aCh5M2.QjNTBGk4QPTFSiO2XmJIqjthEEE0YvSgizO2qzowaj9zFKH6Q7IgwqO2y2Qke.QADaF0syYrKCykO2vDRgejtUhGP4YLHBqFP2LRQkkj9bJCo0YLPkDbO2LCgge.QjtREMorYXDm7YLhAT6K0OVxN2xRgwujddBQJ1IHZiw4M2sDIUWjtKhCJ1Yfj.QQGQYQj9ShEs7Y3IhlLK2QAxN2xS4oejdE2QL2YvMES5J20QcKyQXZN2MVoAp.QMERBvDt0ISq5YfNBmTO2XoJQaDNd2Ci5YHTgj0O2NkQsmjtNNE06YHPlRSO2.QRDQ1ejNtEOL2Y7YLSSN2OmgwmjNdhEK2YfIAh0O2Wma0ijd0dEE4Y7SnhBN2.Qx5YDVkzkO202KMIj9clEtnYbXEjY?YG1YfVnAzN2JUocWj9sBCCyY7UEBMO2.QhRkKiMEMO2miYcqjtkVEL7YPfGUKO2viABtj9cBUs5I7WHzZO2QjookjtbEg.QumSYajMshOw5YzEhkaN2yIKYojNkEMN6Y?SES5N2WHKccj9IAGRsAvEx6YDZ.QjtbBCjkwehr5Y?amhZN23FJIKjdleCL3YzGBjCO2yB4sajtldOJ8YTPAn8O2.QFRLO2U4iFni9D8gj91EKv4YPFhwyN2xyQcgitFMvjtkMGE6YPJDBTO2W3p0o.QCaM1sj9TlCi1YTJBxyK2zXLO2yUookDbCVgT7YrShwSO2XSQUvj9TAEjyY3M.Qq1YzWqwQN2zozcSCcKIQjdUBOJ6YjGhAhO2uGQMgjtbECE2YbKgg5N2MEhAn.QPhRN2W4Qkajt0hIQ8YXVACSO2Q2IQUjtbEaV7YTPGzyO2yGQYUCNLlWjNZEK.Qj9RECs5YfdEUKO2GR4RrC70kUDtNBCl2YXNlBiN2X4Jkij9KNGl2QTZES6K2) (by decide +kernel)
theorem p3107:∀ m:ℕ,3107 ≤ m→m<3607→Good m:=
 sound_run 500 3107 (dec `QW8QDbgAKO20Aockj96UCs4YPjgTUOs3FqYoC7rluj99xKGH.Qj6YflnS7O2MCYgwjdTBKp3A3MESxM21RIcUj9SNOJ3YXbnRBO2y2I1qjNMVY.Qh4YXVgxyN2S3aYojd1Fk27QDZJ1rOy0Hx9sjNLNIG0QPlBYEP2LUJYvjdNeE.Qhh9O2uUR1ij9MOMK7YfEBC8O2XHgoijt9VWs4YHRghxO22mK0wjdFSCSrYXl.Qj91Cgy6YTnHiyN22Ks4eidFoojddiCmzY?SCSFL2XzSO2wnpoqjtVGLr3IHR.QjZlAKO5Q?aDJFP2O2RUqjtFZMt3Y?SC5kO2TFwZvj9UOMs6YzOCWLO2zGiUe.QjdDJEk3Y7UDBbK21lBO21GTYkj9tKRP4wSlOX8K0NWgK2vxaKuKkqN22G64i.QgQ5N2OWIUMjNyAkV8YbhLiqNw0p5UvjNEZOsmgOjJ1YzSn0qN2VWY5gCcdRq.Q3n5Uvjt6YEHrQaRD2Y?cDYEP2y1J1qj9bEGQ6YDZnBKN22GoAlD9EKWS7YvM.Qjt8FcS6YzUiBBP2IDAWvipqgmjNFVEo0YTGCSiO2s1A5ejMVKImzI?cH3zO0.QE1YXGBBhNyuVI8ojdrMQOsQaTl2YXhjDTO2NUZcwjNltCR7YblsB5O2K0RSx.QFjbO21EwEljNjEWs7YvOhhqO22hQFtjNZEEl0YDZFhCP2zhggejtFiIqmQnG.QKmTO21JxocjdMFsX8YfGCBZN2nCANvjtrVIQ8YvQghqO21nI5sjtdiCl1YHh.Qj98ICI8YrGgB6N2TDZxci5dpgitAkmjtZIIJ8YzMAmsOwuE5AtDt7AIm2Ybn.QjtdBMp4QfVCCkOwxy4kcjtqIGq6QDTICyN2N2h0sjNJAEm6YTfBC6O2xUp9s.QU8QXTjTLO2MV4kaCMVQxDN6YGO4YrMhQJN0OCgIrjNVaOt5YfhPipN2XaaYi.QCLaItCJCQujtcNOJ4YrSFREPsXnKxaj9rVKL7Q?cGTqN01lS0qC8cpsjNiIg.QJ3YfGgQhJw3HqN2U5bQwj9IAKs3Y3MgDCO2y0hAxjdF_Gn0Y?UgBaO2Wlxsk.QgBxN2WzIIMjN9pGl2YTGikyO2xBIYSj96Iav5YelMy6KqrCzO2y3wgUjbEmC.QiNTQajN0IGL3YLhpCzN2JyYQojdlICkzYblMBRN2W6ogSjdjJSKoAKPw4YLR.QDUbO00IJ4sC98pajdMVQq3QDRgGUO2vyw0gitdiej9tZEy7YzMkwQN2MVABv.QL5YDdhRRN2zDo8sitTJajNTJCo1YPXJB1O2GBwQrj9LFGIoo_SHpY3Cn4YfK.Qt7Y?MFF7O0sCYckj9M_Ej6Y_OAk0O2t1JcYjdjlgR5YjCgTKO2zlJQojtEFS.QqkYQojNVBCJ6Yblsi5K2REBO2MlQFtDtJAYQpY?OL6YblpD6O2qj5gUjdTBI.Qj9ENEs7YrMBBjO0Up5wki3LcwjN1ECG2YbIjFtO2MFwsqjdhMKn7YTnMCrN2.QjNcVEI5YvKBU6N2SiAWtj9hAQR8YfMF3sO2uCYQtjd11Cm0YPlv0qN2VKLki.QjNrQGK8YXfNh5N23JrcQjNjAIN8YrKhSqO2HDosajN9tIq5YnKAB5M2Qig0w.QO7YnOBhyO2VYStqidNZYjNsNWv4Y?IBBiO20UgsiDNtRM27Y3OFErN20n4Mv.QU8YXpRxBO2UXIYkjtjBEQ6Y3Ogp9O2QHiYQjNdGEN5YbXjyxN2UHaQajtiEK.Ql1YTnCCCP0vAgEtjd1UEEzYbrFiTO2QDQAlj9rtON4Y7WACrO2yXTsYjttdI.QR6YvOgyRN2VWwIvjtbAEm7Y?CgX9O21JgEpjtNCIH5YfnDBSO2y2RYejNREE.QG5YLLBVTO2U5KFljt9IKo4Q3OApFL0xySK0URbKyQjiKmzhSO2OEgkWj995C.QjNNSKPpYLhC1YTRlFrK2OmgM2XJaUmDtsNCD5YLdISaO2PRQQKjtdEUwo4eb.Qu6YLCgA8O20ZQAxjNZEKn5YfZJzLO21TQUOjNdeQu3ILhnhRK0qy0O2zkIIs.QmzYHfOSKO0rAQQij9bpGw7YzMAxBN21piwcjd0hEJ3YfhljDO2MBY4mjN8tK.QH1YPhLBjO2ulisaD6lJQs5Y?QDSkO00E5YxirSEGjN6MIy7YjMio0S2phIEE.Q00BxsjNEJED2YXhGm7N20lIUMjcyEGm2YPVnwIN2whQUOj99UCnlQLFzrI7W.QzUZNxjdkREH8YDLjikO2Fi4IpDMd2EG2YrSgysO2XLItgj99ZKq2YjMkgJN2.QlzYfbKScO22kYQYiNEIKjtzQEy5YXVlQSN22qKkojNVlYtnYuGM7Y7aACSN2.QARxM230Z4wj9MCEK5YbKgkDO22HbYgjNkhEE1YfhpBhN2y4KJpi5rlYj9blC.QzUwowjNSAW0qYnCq4YfngAzO2ISYocDdjJGP8YPRgTaN2tzoNpj9U2CC3YXX.QsEC5ojNyQEJ3YLLgRSO2RlhcSj9LJML2YPRh0LO2KCw0ij9FqEz7Y7WASiN2.Qn3YLCgAUO2LlZcQi8ERaj8tpIt3YXphDCP2QUIUMiaN6ojdbVIK3YbIBBKO2.QH0Y3Gi40O0NUpcUjdsAGT7YPTjiSO2XITMgj9UuMp6YzSnFzN2yIw4wjt1lE.QAxwO2yiIQujN1pGt4Y?OiSSJ2XAhO2TUx4gjtsMEN4YPbpmrO2RmIckjdleC.QvExMvjsMSEF4YzEBykKy0CrN2TJI8qjtF2IlzYfpkgRN2nBwcQj9Mmau7Y7a.QV7YTjgHsO2WniUQi3SIQCN1FMj91EGq2Y3UFBkO2zGYFxjtUAEz6YTFgQ7N2.QJxbKqylpN2NS4QvjdqECj4QLhEY8O20WIcsjtlWGo2QHZEiBN2NkJEljZMZo.Qhy6Nw2K1sejNrIKu7YzCggiN20TowqjNkNEI7Y7SBTyN2zESEtjd9VIJ5YHh.QCLjYoDtDFCy7YDNBzhNwXnyRxjNFiQK5IzWCSxN23VYouD98NEDmQ_En34CH.Qi9ECpjdjMc07YbnO28O2rAQQQiaF1iCsDIYjNLhWO4YLViCzO23FI0oCI1RK.QjNspOK2YLTjAJN20W4gejt8Ecz6YbZGzBP200gUWj9V_Gk7YXRnxKO2WXSQM.QsSIcujNcROvrYvSv4YLZIBCO2yjJIQCqVKMjd9ZCx5YXhlxBJ2NmgM2pSIYY.QiciIGjtkhKn6YbNEUSN2mCwZxjtFOEt6YvShhDO2kAwFnjdTNEJ7YPVJhLO2) (by decide +kernel)
theorem p3607:∀ m:ℕ,3607 ≤ m→m<4107→Good m:=
 sound_run 500 3607 (dec `QF1YfIDhzO23pYcWDclFMs3YTnERLO2VDxMr.QkzqN2T4rksjNFWIK3YffJjKO2TXZAnjNaEGsrAPCW8Y?aEBBN2XpaNxj9chC.QpCQQqjd9UiXsYbnP5Y3GiQBO2PHwAjj6ZAGF0YbhNC7N2XFJIODtbFEK7YvS.QjtUNQJoQqOL54ehmB1O0NRIQSjtZEQJ8IPHi0yN2VX4ocjHNFEO5QvSjWsO2.Qw3R4ij8KhKroQSXw5YbEgm7O2XIJgejdTBEM4YftIjCO2rRQogCMTJSiNllo.QjxTO2XLcoij9TdClm4SDIrwddw5Ybhpg7N0yDQYOjtjBCGp4FHQ8YfbLhiN0.Qs3YrEAhSO2V5bkij98hIvLZHPEQQMWDt9BOJ5YfTgBJN23YxkUjdbNYw4Y?M.QRmacWjrcZQx5YDZjBpKo04BK2yWEP2WVSQtj91Bkz7YTFBxyO20mJUkjdlmI.QuVKYojbE2QJ5YfnAFbO22kI8ujs9YEG2oOlBC8O2nBYckDNzQUO7YHhBkKO2.Qs6QDXGI1K2NwLO2tjgomCdBgkj9yACJ1ALVoBrN2yIbcSjtEBCkyYbjG1zO2.QS4jkej9tyIT8YzWmTqOyxWqkoCMEEYjN1NIH0YbPDDSOwzHaUmC9KNvD9ZEU.QDtdaEm2Yfhuy8O2Om6scjMjIQqnQLbs7Y?Og1TO2qERUcDNTVOp5YDTiSTO2.QjtF_EN3IrKghiO2QiAFlj9tCHH1YftPxzO2QkJswj9hAGJ1YbpJ00O2TJYsg.QDNyUEV7YXlixEP20nJsqjtMqQtJZfts0ggSindYejs1MGG4YftvwyO22jYok.QoAZNoGCA1cC96MtjtMAEk1YPREBqN20Xj5qjdliCH1YbTHkcO2SIKBjiMrce.QjddOWv7YLHCXkKySVqOo2EKgqjNcIQ2roCTl0QXfryZNo2HiFpjtjMKL5YzS.QrpYzOO5Y3MhV0O2SYr9mj9VBYO8YLJigBN2x1pYqjdtlEO7YblnwAN2USQ5m.QhxKO2OGQ0ejtlAcP6YTXmxZO2M0YQsDnDFa27YHLgTUKsU5ZNww2pNpjd0hU.QjtNuKK4YfKATyOy0EIgkjtKViX8YzUgEbO2JUwcUidDhkjNlhMtrIXFF7QLR.Q3pqBnjriICIoIWlMn4WIk5Y3YBUSN2XKpJxj901EH4YHJABZKs1BBP2yGxRx.QS6YDRjwoJwqhDO0ISYQkj9NmEE4Y?GAhpOyjAIpWjd1NeU8YvMFnsK2vV4Oy.QXXQtmjNZAWR6Y7SFnEP0T3QMUj9lCWP4YXlBzJJ2QS6K2UkgMo0YQwcjtNFi.Q0Zxwmj90JIlGZ7QFwQxejbDFi27I6IC40KiWlwM2tVJYUjd91Ej5QPXoypN2.QjtlqCL2YvOggqO2qyIISjtCFKmzYTlJEbO21Ewwij9zIIn14OLDBSJkRnjO2.Qjd6MKr5YPVBxgM2XZcEtjddmC07YfNgREP2sSAlkD91MSQ6YfPgSkO2WacZx.QsrIPDS6A7IDzyN2XKSwwj9lhIq2YLfiQLO2uWBBpD5UGLQ5YfVGV1O2XThsw.Qu3YHTl4EPs2mwAtj9kNKq2YfbhBCP003h4mj8MFEE2Yfbnl7N2RHhogjN6AM.Q3CRwqjdCVIJ2QTnjxRN2QlggSjNdCJQqArAjmweLi5QrGABrN2lBIgcDNsBM.Qid60ujdlmMO7YHNiG8O23JbciDdsQEH1A7asFkO2q0YsujcNAOT6YXpKyyN2.QxH6O0yExsaiN9lYjclAIs2QblRhaO23n64ejdkMWwpYKdJ1YHhtTqO0wTIIY.Qj9tCGt7Y3QG1yO2VpYQSD9FmEr5YvQiz6O2TIq8qC9hcijt0FYT7YXprB5J2.QsVqYOjtiIIGoQTECzYTlKDzO2xXJQojtbpOo0YnGBxYK2sgwJ2SB0O2zGqRv.QSmgUtjdNdSM7YXjKzsO21opowjtdNKN5YDdLRqN203IUUjdkREI1YLFhBSNo.Qj9hICr4IXjpwIO2XKxFpj9NOC17YvSnQ9O2W6gUQj9SJYuqYTPN3YHDAk6Oi.QkyYvUAiEP2WFBOpCYKgYjtdGEF8YXZIBJO0SnYQajtl2EK3Y?GAiTO2Waiok.QTiKO21EYNrj99AMx5Y3CgmzO2xFKpgiNlRejdrAIG1YnKjTCO2JEJWvj90FC.Qj2Y3YExqJ2HQEP2sjgkUj96AKp2YrQi28O2pBYsiicqYsDrVKizqIHVB7Ybr.QjtdGQNqIHJk4Y7YnBpN0TZZAlj9VCRK7YbXm1zK0UAhKmwBKN2RyYQrj9tGC.QR8YrOAF8O2xSIMvDtNKOR7YzWBSZO2VFRMOiIyYwjNzIIF0Q7KiE7O2HDJMK.QyysOyznrBtD9LdIn5QPXCyJN0PHZQQj9FOUwqoOlF4YLjsS7O2WXRkujN9MC.QBE8O2PFQUSjdSAEs2YXdohRN2sEABpiXFYQj9zdOIpYqIy7ATVpgIK2Hx4I2.QyCJskj9sNEI2YvMDhLO2wXJcSitcskjdkMMI1YPLhABO23AIUcjd9VKy7Ybp.QKpQLPo5Y?MlkSO2yIIMwj9MVEm6YDZJzyN2OEA9mCdyYxj9xAUu7YXTCBSO2.QCF8O2WFApYjdkROJ3YTNEi5O2TioBjjN0QEt7YHPiCMK0RDCO2WmZkYjN1UK.QP1hgSjtUhGo0Y?WBBCO2UlJYYiKVQwjtCBCO8Y3KhjbOyz47ZvjtdRGE6YbK.Qi9bIpjd9RCj0YXbggLO0tEKpgjdsQGF7QHJg5FP2vAwJpjt7MIK2YLPARiN2.Qyx8OyPGxcoD9bhO06QHbn1TO2wEBKpjtrQSLpIfpn5Y?WAEFPyS0JtsiNcMW.QjNbNCj6YDfDSxN23Co0ejdyEYy5YblsiBJuzhIN23XoInjNMVQ27YbpkVLKy.QBh9O2nyIWtD9tdCN5YPfAxoN22YiFnjt6YKm2YbNlRyJeujhJ2vhKO2LkQkg.QMkZciCtdacDtcBKo2YnKAlcO2WTJskjd6QGT8YffE0iN0xVo0gj98pQN6Yfp.QjNDFMK8YHbmDKO2sA4dxjNF2Qq4YbLCoFP22Z0BnipM0mjttBQu3Y3SICrN2.Qj9Mie27YXZlG0O2VZ4Zxj70AML8QDNkyqO2TGSgoj4kBIo5YvUjgQO2xjIkg.QjNVKQQ7AHPhB8O2RYStgjNUZSt4YDLBxQO2lRgsijNbASP4Y3OjkzO2T5ARt.QDsVAES7oWIgW9O2vFq0gjNJAEF3YDHgSqO2tEApkjdktIG0YLjhRzN2UIQAt) (by decide +kernel)
theorem p4107:∀ m:ℕ,4107 ≤ m→m<4607→Good m:=
 sound_run 500 4107 (dec `QjskIMqI.QowRN22lIoqjdTJII2YnKDnFP2xDgUYCcdGKjN8YEM4IXFB07K2TiAP2P0gYm.QJYkOoTIwoaj9M6i27wKTDFLOcxXqwejt8YU07YDHgRBP0rEgcSD8xEEt7YTn.QJxoM2xUxgUjtEJMq3YnOClsO2U5JUmDNV2I17YTlAR8O2T5pArD9UJUL5YfX.QDjaN01WAGnjsNOCH3YvMgk7O2rCQArjthIMJ54pMkHMO2MlJtYjN0FEK6YLX.QIC0O2NRQcojdVEQQ5YPRmVDO2uSoQtj9clMM5YTnjT7O2XbRAvjt8JkU7A?W.Qh1EP22XxAlDdbZMt4YffjmFP0PDJwmjNbVIW8Y7SCiqN2LSIsuj9cIGm2Y7S.QA6FP01RoIrkNREAhDzNwyGStaDNVAcw6YLbq6FPi33oBli9twgjN8AMO7YTT.QDtTFENq4NFjiYvKi2YfTjHEP2qDI0sjtFNGo5Y?QlFMO211xIpj9sxS07YPd.QT6YfnMiRN21Ag5uiNTwej90ECE8YblFShN22IbkYj9VmII8YTnxXkO0QRQMM.Qj9pAUM4AbZlFbO2SXLoeCNTxijNrEUs4YLJj2DK0zX7KyMzrOyQ2IMUjaEZg.QJ17O0OEJ4uCJZkwjNqQKT6YzGiTKO2xTwgUjt7UQN4YXnHUkOyz2BaviqMax.QxTxswDNcdIOpopMFzYLjgzDP23TJkqjdaEEK3YPLASaN2rSIFnj99ZIG7YTb.QgQqO2rSg4qj9NNIP5QfKBiDO0xj4wkktiIAokaNytyg5sjN7AEF4Y3OhAzO2.Q3EScYjtMecS8YXnlyxO2M1QoejtDRUVs4GT06QflKiqN0VFaJnD9pMWy5YbI.QjNbESQ7YfryRBKu15JN20WhwmjXbBGT7YPfLxxO2sC4IrDoEWcw7Q7UACcO0.Qgw8O0uDpYcjLMhEm3Y?MjSqN2U5RMajNNGaO4YfrMFkKcVw4J2IQjO0sFosu.Qi30gqjNEJEp2Q?Kgg5N2yIqBpjdFZYv6QXfKxIOwtk4owjt6MC0qo_Up2QHP.QhgJO2vjJteDcbJEo0YbhsX0O2phIgYjtpIEK7YTnnBSGev24mGiUrO2zEQMw.Q2ZpgmjdNaaP4YTLjCzO2rUo8kjttGCm7YPfEiqN22IL5oidrImj99YEDzYbl.Qj99BIO745EgD9K2KhBOyOyo0cjN8AGw5ADXKo9Oy2GCSvDd9xMM6AblwCKO2.QgFUO2TmyFljNVmgT8YnICxoM2zAQtij9tWIK7QfbkgQN23HKkei9KJWi79Uv.Q0V4O2UjQNxj8rRIKJZ?aniYQWjdNOKn0YTfDUyN2Wq64sjtEeEGqYrQn7Y3C.QK7YbKhXkO2Tpi9gkNREAEFbOwnyIpwj91MEl6YfXEj8O2VqJMvktjdIBSBJ2.Q3yQMKGoYPTJ2YrSjF7OuNjg1ijNyMmV7YfKgkCO23ywgsjtktWTrYnGJmYLD.Q25i0oj9SZKn0Y7MjTzN2QzYEpjtVhgR8YHZoCsO2Hjg0cj9bAYR7YbrEHUS2.QMRQ0ujtNeMn44anjErN23WZQKjtltGq1YLXngFP2w1h4ejdhAGk4YnOhljO2.QN8YfrNR9K2rgaN21VocWCMVVsjtcRGq1YbKCS1O2Xkw0gj8MKCFzIDLgggN2.Qq4Y7WExQN2x2BtkDd0AMt7QDXgQpN2LUo9sj9tCRr7Y?WDkSO23EQQMj9TBW.QgBZN21IZ1eDtUAYTqAyUJ5IbrrXUOuxWI5ejbTNEQ8YPPjDqN2XZb0kjtkIE.Q1oYN2RiodxD9VdEG4YDXHkKO2X77AljNzACDzYLhDE9O0WCIsojtMNWx6YPb.QG0YHVJI9OywlCSvCrFiiC9U6ijtDJEH1YXRBzBNo3aDGxjdVdQq1QzMhASK0.QiIr0gCLZQQjd6QON4YzKEGcKwVzCP2rCQ1ejtspQL2QDHCzBP2N0gIpjdlSG.Qr2YDPFUkO23ajYxjdzEKm1YDTmw8K2tjqN2SnA9ijNclKn7YflvwDP20Rwca.Ql2Q?IiHEP02aLgqj9tMGT7YPVFjDP21Js9gjdtBSR5YfbiwpO0VHQ9qj9yEU.QO5YXNkR9OuV5icqjsl_Qt3YvCABUO2UHLYvjtVKcR8YHVCmDO2XZSxsjtN_C.QDttGCI1IbJjm7O2QnocQjdlSGzrAKfpoQ?QkyQLLjjDL0SmQN0tEKMgj5LJY.QRrYTVE0YbpDH1O2RYh0ejdjFOo3IbfuD6N20RIgwj9bpKs3YDRCo0O2VEQQO.QXDwNrCtTUUDcVESK2QXnIUKO2W4QMKj8qAOomQ?IO44KVBSRN2zEiYwjtsda.QDzwerT1jKyz0aO0WZ5AvjM8MMInQbLizYjIDikO2vhoYgj9FVaR8YLNDD0O0.Qr2YzSExiN23II1sj9F_YR7Y7WgC8OuV5hkgid1pijNEZa07YbdFRRR21nCFE.QgD6JovGhN2TmJ1ujd7UCl7YPjLXcO2UFI1mj9zdET7YTbGCEP2MjAxsD9VmG.QhQ5O20pE1cDclWCn6Y3WJEDP2TpQoujttxCC2wOfuV7O21jRYWjtbZgV7Y7I.QAy6Ou1XrJpjNbJGm3AfPjBaO2LDQtsjN9tCr5YXltxiO2WHTQSjs95Gk1Yfb.Qzn5O2xUQUQjdhEKS6YTjsUDP2LCQcqjNdqGu4YHXgTzO2V3KcijthEGF1YTD.QSsIPXn1QXngQ1O2xzQQqjsVZEv4Y7UiD8OuWVYJpjcEecP5YPXBV0K2Iz6J2.QjNtRKn1YbnjUTO2RUA1gjtdNOt6YPloQSN2Pm6kgktbFAEz7O2wGwgkD8Nig.Qj8KdEn0YbVAzaS2qyIIUs44GfgQqJyqkwN2WZikmjtFWcz6ADbrTzO2XopQr.QCBcO2UHIxwiJyMujNENMV7YLZGE7NqPVJAjj9ZIGG3YLVCDrK2HAZN2zHhMx.QMWUO2KjQ1iD7FBMq2YvUgASOy3jg9wDN8AQw5oGdASCO2ySQUOjtMFeR7YvK.QCxQN2QXrErj90ECK2YXlkEcO2tiocYj7DVOX8Y7UmB5M21XZNpjaduUu3YDb.QDiILVC7YjGgxBLuRiBOoXVBlkjtFeKR6YXpM5EP22XiwqidThWjdl_EH7Y?I.QE0YHhiixN21YpYsjtVeg07YPfLhiNiPnJMKj9TNCV7YvODxoO21nIgwj9jME.QEBI8oD9dISwrQPBnrYrCw4IiMBxLKwFQwM2UYiFpjN8YGmFZTnQnwcgjttdE.Qj9jpew6QTXGzSO2yFBWxid9kWjd8EEk1YvICjCP0TWwFvjtMOIq2YnQjx6N0) (by decide +kernel)
theorem p4607:∀ m:ℕ,4607 ≤ m→m<5107→Good m:=
 sound_run 500 4607 (dec `QEjSK2VnSOqTWRgsjNcEQq7ArIB1DO2zEyoYD7jAEj0IXjPSjC.QpypO2xkIcqjtrBCI2AvSBxLS2GSAcYu6YffHhbO2RTQMsjtVJiTqY3UD6Qfn.QGhBN2LF60gD8TNEJ3YPfBR7O0S1YgWjt0taP4YPEAhqO0JUR9ojdEOED0Qfl.Qk3Y?QgCKOoNBIFrj90tIIGZ3MjQxogjt1FY07IfhIRqO2RHoavj9lMED2QHh.QWI4FlidkJQCsaESj9sAKM3QTlhQKO00JLtsj9pEMH0A?cA1KO2xAgYUj5cZG.QXEYwmjdNCCG4QHdhSyN2TYJggD9E_eT7QvEg0zO0LVpNtj9jlGI7YXTlBjO2.Qt5Y7WgxpN2W5gaxiN6YvD9FNIp5Y7UgCEPsz0IowjNNCeQ7YDRjDtKoRRaO2.Qk14WhNxDP2yWSMQD90FIm1YDVGEkO21ThItDtsAGk2YDZKR0O0tEgZvj9kdK.QAmjO2slKMUjttdcQ7YTjnixO0zXS0mDtrBMQ7YzQC17O23qS0mj9EGIvrYDV.QExxO2RmaWxj8jpKM8YXjFzCP23pMUojtjJCq4IflH0DP2W2xkWjsaICI8QnI.QLh5S2L0IMIG0AvKBFkO22VqwgjcKAEF0YbnSh7N22SQUWj99UCFoQ?cQ8Yfp.QG17O20pgwcD8lVIN4g6UBU8O22kYQiD9EyCE5YbfjGcO2tlocgjt0VKW8YTh.QtxpO0yIbxajdlFEP4YXJBBxN0jAQcQj9pQEQ7YHREItO2zIBFtjdjJCn3QOf.QkIZftzmwgsDJjAW06IPjKHEP0qiYMxjN8QWu4IHHgTiNwvDR4kjd9ESX8YXf.QC9qcqin0smDd8Ja0qYzQM3w6UpUFPwQjQUUjdNGCE24erFyRN2U5YFvj9iEE.QzHJBpj97USy7QbZGRiS2rkIIMI2YnOAiBN2V47gqjdjFOr2YPhuCrO2W4rJp.QAm9OuTl4MtjNNFED8YTlvQpO2FiosiCKyoWjdtBYwqYbNJ2YPFhD7KqW2DP2.QmBxN20nKIMD9VAIL7YbpPiaR2z3CEQK2gOlFxsO2VnKQoCNFggj91qc07Y7I.Ql0IeHByhN2uEgYxD99ICk3QXRjUsO2XZLxajdTNIpFZ3SDA7JpjN0pS07YPV.QjpTEUw5YjGgAzJy25AO2XLJEljNThMtLZLfNgwgWjN0xiV8YTNED7R2QViII.Ql3YfjHR5Ig3Q6O0MF50ujtSAKp5YvOhwyOyQDQ8gj9zdUr2YHfgG1O0TTIpW.QL24ZjLHFP2NW5oYDLFuOO7QjICyLO23H4smjtMFeQ5YalBkiO2367wgjdVSC.QARTK2RSyN0WFg4kjtNCCT8Y7CgBLO2PWKgkjM0EUy7gOfrCTO2MC44oD9REO.QM3TO2XTg4mjNrIQq24afikbO23nTtmjNNJOr241UAlLO0w3KYcDtMKeV7YDN.Qg2TO23KCOpj9yAYV7YrShypN2sEp8mDNcpGR8YfIjo0O23FasYjcVGJG8Ybr.QmAKN2nCQUsDdyQKH3YDdpwaO2RVakuDdNhCm24WfqW9O21ZLcWjtCNGp1YbD.QiX7UOjYdBWz6Q?YAzaKkNyAN2tlwsijrFeEFzI3MEkDO213q9kj99EYR5YLj.Qs5Y7MEUDPuW3ocSjLrQOJ4I?OhJtO204LQciMdavDttVIF8QbZgA1O205T5e.QjtdWIFs4uKN7YrQAkiNuRGYYqint_oC9LNajtEJGE1YHVhAZO204KWvDdjZW.QjtsJSP8YHbsggM2umh9oDLzAMO5YbpPDCO2RXycijd9ZIu6YrQBD1O0MkwEr.QK8YvMDxQOwVJa0qD9hMOqlQWjH8ADfDxEP2TGg4ejtSASw4QvSgFMOyxXBJx.QrnQXXC8o_IDjjS2W6KMOI1YLZDyyO2zHxcYjN0VCmzQbfhSCP23qUUkjtKRQ.QjNcNeS8YXjgS7N2P3SQMjtCBCC0IXdgy6Os2KcgujtSAk17Y?UJC9S2TmCQK.QADMO2wnSYcjabFIw5QXftyBP2T2pcxj9jJQNqYrSI8YrSniRNkyCpItCtjgm.QyI7JxjNVySOoIfAJ4YTHiTqO21kwNtjdyUUs3Q7IjGcOwMTZ0kjtM_Yw7YzW.QC8FWODXsNay7YPHgAaN21oy9wk91qQhhRJ2PH0O2QlYUaj9DBCm24WbmQsOq.QN7YvQHXUO2ICwMvjdLhGkyY?cEkaO01CR1iDt7MSK7YfpiD0O0VlZSvCq05g.QJYFP00obsaC8MJsktMqMDi5M2VEZQsjt9QEn4IblgXUOy1JYkWCYCowD9DVM.QPW8OkL0BGtjNdmeV8ILNFEbO2XHLQwj9LAET8YDJjgJO0xhgElDXMdEG6AXn.QIDZ5gj9VVEE5YXJjh5N0ODoYOj9dVSw7YXTk06O2PS48kjNlFIljYfMG34dt.QjNUBQwKZzWlhBpajtaICC5wSjmmzKuPFiJirQQO0M1xcUj91IGG2YbIChCOu.Qj96ECE5A?WnyqO0ICg1ojdFSOWMZTTEQYBtjdsZEN6QDHhALO21HZQUitFEo.Qw5Ybr0CEPwTVacWCMyIxj9tJSt5YvQBi9O0T0xZvj9bFED3APjEkbO21BYUk.QjjFP2xjpYvj9txMHkYbrG4YrSIRqN2oygBnjsFVYu3QLTjgJN2WVKUsjNcdQ.QGzxN2QigcUj9dFOr2YXdmwTOwNGJQQjd6YCCzQ7aC4kO22q8BrDdcBIn1YTl.QxwZR2SILZUr7YbdM08OwxXYJtjd9tUs4YLXgDtK0iQ0O0khogoj9sEQz7YjO.Qi17O2SBI8oD98UORswWXE2YbfIjCS23mJEIo1Q7GhR6N2uUggSjtdaEG7ITl.QJMZfpxTQQsj99FUUroGNI4Q?WGiFP226IpYkd1ICiDjO2W2KgYjt9MEp5QyO.QiR1K222CK2TzwS2K0xMKn2IffO0iO2qyIowjt8VIG8QHTgSzN235LNpD7hIK.QjAIZvjd0QCL2Y3UgwZKctT5N2LzAVvjNdNiV8YHVjFrN2SkJpcj9VCHF4IHR.QjdVeCJ6YHbKE1O0uB4gejtVKMJlwVBC2Y7aHDCO2PXwogjdDdIH8Y7Mkh5O2.QjttiUM4YXnwSaN2WI4EnDcUFQw5YXlMm7N20C4Yxjd8EOU8gKdJhRNs3RQsY.Qj99ZOP4IfNBhcO0XWYgiDdbZYN8YbrpkiN2XrzkWjtFyK06YXnj0iO2WJ6kk.QW4BEEl6QXhAyyN2TTY9wjN1Eay5YbfhCsO2tzAOrjNNROS7YfHBI9O22G64k.Qjt9FEo0Y3UgjSK2SVCPwJDJUuj9KBCV8YPlhDrN2rTp5mjNrEO27YbjgTKS2) (by decide +kernel)
theorem p5107:∀ m:ℕ,5107 ≤ m→m<5607→Good m:=
 sound_run 500 5107 (dec `QjdyQKt7oaZlkaO23qJMc.QM5YPHBa1Osujhcuj80QS27ITVGhaN0MFRQYjL7EWP6wOJgJFP2OUZkoCKlEG.QktlCdiCqNy3WwccDNFWWP4Y7CgwZNuSGy8kj98EEJ3Q3SG0DO2xAIxiDNdiK.QjmFOcx6QLTjhcO23KMUSj9laiT7YXEAokO23WKIIjdSESV7YLjrB5Ou2aR8q.QF7YfnPo9Kooy0O2JRYxkj9kdQL4YPZhQaN2PFSMujtllQJ3YflBT0Oy2HiYv.QD9zFQrGZfTExogkDNdAaP5IyUkDtO2RHRsqjd1ZGk7YXLhl7O23pL4wDrrVC.QU8YbnqJ9OyEBwcijNsQUs4AXbGyDP2xXxFrjd0ECq4YvSHxkK0DQoO20niNt.QjwyJsSALO0znJQYk9d_AmT8O01JKpYiNKEmDt0Mgz7Y?YmQhN2T2xcgj9Vha.Qs0ZEMr2Y7IjDKN0uiIYcCa9EpjdVWOX8QfnFyiOu2o4skj9zxEDoY?GP4YDd.Q3ZykYDNFaMw5Y3MkXUO2zXrgWDcF_aR5YPRHlrO0PWgVxDtCFQx5YHfojzS2.QqDxguj9FeIl7o_QCzFPyP0xwqjnFZav4APXpDcO2tl4AxjNkRew7YbnJWjOi.Q23SYOjtSACizYTTBE7N2tSA1ujsFyMK4QLZCTjO0OFYkejNZICq6oaZDXsO2.QuGKkUDbjBIn6ALhlgQOww2g1uD6IAEp7Y?YhxJO2GSARxjdVqKG74dTB0EPq.QjNdCbv44WRmljO22JwBlCr0pajtsFUr3QHLiSCOsSnK9mj9dOQv4I?SHGsO2.QHTaN2uWyBrCNkEujN8REEqg5Oj5QbrCyiO0HTJMtj96ICk0YTfmwYO2X67An.QjcJAWu3YzWjwYO2VmxJrj9N2Ew7QfVkkDL2yWqN2QUIomj9yIMQsIrKK3ILT.QBx4N2oiY4mCb1YxCdAQej9F2m06IbNjRhO2XmQEnDt81Wy5ALJhhxN0QmKQq.Q1VQgWjNLBYt3YbnwRxM0VVw0kjdMdCHmAOAnrwOlV7YDdqCcOmSH78gk9MFA.Q0miUUjNREOO4YHbIWzNysVgUYjN1tGk2IHZHR5M214D1mjN9hMw6ITJjW8O2.QVjgwmDa1FKN7YbfMnkO2yYCStjptMGR7IXjmETO20Eh5mjd9JSt7IDLBEDPy.QggQOw1ISNxD9sBIu7oKjl1ET2UJ8FSL4Q?QE0FPwXnhUOjN0NWs3IbrUS5M2.QN3oWXpBBOmLDwosD8MeIK2YXlBikO0VaRJvktKRCiiCO2uGLUSjt0FUR6Q7Q.QO04Npj8UEMS8Y?WKzRN2WZrcmDttugTKZXnwmBpmj5clMq3YzMlAcS20YCMM.Qi7SEEjt7UKv5IrSoA5O2U1p0ojdltCU7Abr0zEP0xmhNpjdTVOs4YrKkyxN2.Qo7QPVlA9OuLTh0ejtpISqmQ_cn2Q?cpZ9O2xVIgsjN0QCv7YfrIDEPyWmC1w.QpS44kjNFGQLIZDZCALexjtpQQp5YXlDmsO0VnJssk91WLom7N0ozQQkD6dqE.QjdEyMRrYTNNnoCBixYDfshcO0vVYYuj9MdKI7YzUhxSO226YxqjdkAKHKZPf.QjNqACn5YDZj38OoX4pcUD9yQax6QXhL1rO2TVQ1cDdKACH0Y?IARCO0WB4ko.Qj9rVIQ5YflLCqNs2CZEnjd8hay6YHTnQsOsmSoAjjdlqQq7QXlCYcO03EZUa.QLVYxijdVycP8Q?YLncO2UIggSktKFAOI9O2R2qInj9RAEN8YbrtSjOuPGJtc.QimQSVR6QfTnEtOwP26Qvj9ECEM8wJRkghKuWBqN2XTp4ejtVCRX8YHDgB5O2.QQSBO2z4ItsD9xAKmlY?Ip5YLZB1DP0zDxkcjt11KP7YHVA0FP01JcUoj8FFC.Qx6YbrJSiR2268JIu6Y?EAxAOyy0gkwD9ERIn7YTTApFP2w3K8uktlGbhTEL2.QpEkO2WW6QrjcTVMKJZjOlhgcQCtcFoDtkBCQpgWGh2YXdmm7N0Q244kjsjEU.Qw4YXbhQyNg1ZJJnD7VFEU7YzWhQpO23qssgj9UWOQ5YXPDyyS22aUQKN4Ybn.Qr4YnIBhpN2uUgkkjajFMn6YzOjUDP2UH4BpCNVVmjdVaQv6YbXBVkS21JcRe.QXYBEQx6YfrsipN2WpQQwD91tIoHZPLDgockj9UeIR8Q3MjEMO2WFo4gj91qI.Q04J0uitjRajtNCUwrYjMBkQDLK2gKTDBZNuGRgRtjdcJUMsYbIk0YbJjCKR2.QqQJN226jMxjs9RWs7YXnoAqO2FCIcYjt8MEnHZXpSQxsijNclCj2YrQjS9O0.Qw4QTVCRaN03YIImjttQCo3Yffmg4NwXVC1mj9TlWM4w2IjlDS2uiAIIm5YXf.Qt4YfZB2jOoznRNvDdlySR6QHTCDaN2QRQMaj9dCRs54SViWUO2PmKwojMdIM.Qn0wqQFVzN2zUQsujsdZYQ8QOXjG0O2UzgFrja8lSz6YPfgxZNy01ZQMjNUEC.QD1qN2ukYgej91qCJ2QXHhB0O0uCpwqiKiouj8zRUM3YfnwAqO2IDIcajdE6I.QHS5Mu1IawujriAMMnYfDhxYflEhDS2ykJIGF1YbPgRzN0IDZQWitLsektM2O.QI1QTjrxqOsTCAVtjt9YCq3Ibdlz7Os3WRQgjtLZSvJZvGiga9ujN0ZCp1QTf.QD9TBSM6YzMhkyJqWI7K2mwKO2XLrYsCcMkqj7VCDjywqQEkqN2vDI8wD5cJK.QCpykojtrQCjFZfrtVoYYj91KIw7YTlPTCO0TWSYvj91qCI1wepvEsO2WqIUW.QjdLdex64WbiR9O2yoxoij9rhUw4YbZiRTO22jwBljt0tew54_cBX1O2phY1m.Q24QQKkdl2AGmkOm14zJnDsyASu7YbrAxrOyRoRQgjt8BMs5YblpFTOyRoRwk.Qj9IASL8Q3OGybO23Zy9gDsrNCo5YzQjgBJyxwkO2VlggWjttMOI4wKbpjkO2.QrBS1cDNdiUw5QORBUqO0zGRQWjtV2KHJZ?KCQwEtjt8BWP7YzWmAbO2WZaku.Qwz48uDcsNGn2YjKhBMOwvlgUsiNZgiDtdGLp3Y3OmyhN23pYBljNbZCCCZ?a.Qrk4gUDtrlG06QXfNm7O2PHxcajttaOO5Y7SHB5N2wX6VtDNMAKG14RnkW0O2.Qw5YfTIV7NwpjRoWk9rxCmjiN22Hjoej9FiSq2oSfDTyO21Ji4gjd8xsXMZXj.QDdbNIQ6Y7UETCP0ITo0mjN0QEP4YXPFxDO2wF44gjdyUG2LZHHBQgBlDctEc.QDskVCp6QXhCC6O0VTpJrj9NGSQ7YPHggrO2V6xFpDc8QQK3YftpWkO0OzY9u) (by decide +kernel)
theorem p5607:∀ m:ℕ,5607 ≤ m→m<6107→Good m:=
 sound_run 500 5607 (dec `QjNNZYx6IvMDmDO0tTJwmj9FCKH8IjOgBSOy2Uw8oj9FKClK.Q1ZTExDt9lEj7Q2YKRxQ2yYDQMK8YfJABhOy26U5ujdNKYR5YHTgGtOwxECBp.QDNNVSw6YXfDSRNsTHrBtj9sdi07AHfjAtOyjAgJvC89Esj9SBGn749KD4EP2.QyHYYYjN1lCjDZ3YJ0ocQD8tSGS6YfTgB5N2zHjYUD7lpSO4YXfgQpNo2ak4m.QI7Y?WFT9O2WDoYSC31majNdaiS8YzOGxqN2SlRxmj90RcyrAqSX8YflJzEP0.Qs5YXZgosO2PCgEvD9aIKN8YbpMiRN2S4AxiD4deGN6QmOEEtOi02aYQDcZAG.QDN81Cr3QXThh5M23aSQqj9MWEm4wVnJhEP22JUksjdlEOK4YLbii9S20Z7QM.QMnQfFH0YXdhA9O0IDApqj2t6Is5QLfjyzO2qC50ojdEKCE1YXpjp9O2t14Fn.Qj9rJQJ8Y3SmVLS22qMhSO8ITZnxxNmSDJkWjtdaCi0YejHWcO2TJIRxjNZIU.QJ3QHhlS0O0XpI1gjN85CnX4ZVDNLNEn3YbntkaO2xhoYkkNZEAJWFPwpjJYW.QC2YDXCh9O23KSxajtdmES6YfrQR7O222QUqjMLNCp34OdsgwM2VZB1qjtFmC.Qj5AKZnH0O0OiwcujNdOEn3YTlE0COuTHw9sDsMAc07Y?GBC7N2STQQQDdcAC.QKBMO2TZRsmjttmCI6IOTH0zO22I6gaj9cZQR7YnQhwaO0WEI8kD4tpUvqYDD.QjiCP2U5jkejd9AKnlIfrNMZfrowbSvjdNRYP6Y?cDy7O0MUQ8kD9SREs3QfZ.QAFUOm3IgcgjNVOEt6YbTiy6OyHjQBpD9V_GF1YLfoFbO2uTpgYD3NBey5QbJ.Qhw8O0TGYsgj8bZOS6YTVABzO2tz44mDdEmQK7QPCgBrOy24D9sjtkIIF0AOF.QNB7N2QEYcijM7MEF7IXnICKN2wWggojNstax74GZAE0O21XQNtjdlCEk3YLX.QNGRogC7aoek9rxUJ3rO2SXxBni98dWjsTNYv5QfGgR7O2VpLpujNbEa17YXn.QGSJO0zXIUkjaFJCt6YbjMixNm3WRAtDrMOSqLZTZqUDKvDtkMYQ6YLHixDP2.QjDDPyRY6ocD60Qcz6YLbgQqO20loYxjtthKJ6IftqASNuTZYgSj9UlGF0YrO.QREEP2V26Ntj9tRGm7YbrUSrOqPGJ8kD9tCJm4Yfnyg5O20XpYUC2jVOk9LFA.QvgQO2WJw9wjtEeSuKZXfuhBxgCZTomjNdSQR6Q7aAFUO2WyQMmDtjNOP4YSl.Qsi0O2WoJckDcVCaO6YflDT0OsvAA9ujdZEIp6IeVlG0OuUWoBpj9TlkX8Ybj.QQFgYwj91hOL6YDZhQEP20TRQiiNdVODtURSr6IPluAaN2wAYWtjdEVIm2YXf.QlAI0sD3lFKmzY_WlAzO0WGIWtDLyQKv5YPZoRqN2K0ggUj9KFQQ7QDZmB6No.Qq3AbIjRxO2U3hYajdcEKy7Y7WK0CS20IJ8sX8AbTAlkS20HiQOs3wKbGh6N2.QR7IXlhRBO2WarFxjd95Iw6YLVATcO2VoYowiMEZxk9tMECjqO23KtVtDr91E.Qt3QffhT1O011JQvjNVFEL34OTE0yN0qCR0gjdFGEw7YDZGR6NoP3h0ojtlOg.Qk9cVAmD6N2R0IMrj9zdOL3YXjExoO2VYTsejZ6MWM7YTdn18O2vUxMtjtrBW.QC4EBjDcUVKm2YrSlBcO2s1RcSiZ6MMjdjEEKKZfjtiyNrk98lKsmTO22ECNt.QDdcpEo0QetzSCPc2BA5ejt6MEx6Y7MjwzO2QmaVvD4iEKz6ATZmD6OuwERkU.QXKqMQV7YPdoGFPu2pbavjddFOv5Y3IgXUO2lRYgmjdF_Cn0YXdsg7Ni0J4Qt.QIX1O2xFJWxDN7ICM5YDdISyNcyDJexj97YSK3Y7IgRLO2LCgNpkd1RCTq9S2.QgSiO2XYKpYjNFSIm4YzEADUKkMTZO2WGYYqD91VKK5YbIDx5OuR3oQvktNGA.Qu2o0sjdUAItqwWpj2YXRHBjO2HygFrj9dZEE6QfGhkbO0yXYUqj881QW8QXI.Qjd8EKp1YzCAEjKm2HFP2KDhccDNVRMp4IffnyBNg3IYQrjNFqWM7YbhFyzO2.QTILdkV7IanoQSO0X2JUwjXhIEP8YXXjWsO0uUQgsj9liEQ5QPNhRLO2Q0J0g.QD48O0yl5kojtdBQP6Y3YDRSN2OSQFpkdFOEBx4N22Hzsij9cdMr6I?cCS5Q2.QXToYmj7MiUv6APdHEMKwsQaNgykIQQDNVGDjzIblhQhN02Y7Jpj3NaCq1Y3W.QjNNiCH7Y3QFFrK2W5JO2yS4kgjsUEg2LZLjKTYcQid6EmjtyMKH5wGfIhKO2.QsmQXEGpQzAr2ILTBjEP0WapFrjslNKt7wlQglFT2yI0JMn2YXlBHMO2wHqJn.QighN23nBpojdbFIIFZzOEwoYmj99pCF0YTGhh9S20JTFOp5YXbsV7S2TTAUU.QjtNdEP7YftIyBN225g0ii9VhsDt8NUM84CZCk6J22qsO2umIYiD91NOp5YPH.QOVzO2X70suj7JAMLLZTjryBlajNzUmVMZXhOQ4kiDNVKQS6IzQFipO2wERav.Qj3QenxSCOy3UQQWDaVlCu6QDfFG0OwwjJpiD4tACN7IvUjQiS2z2ZcgR5YTn.QoSTOy3YZQgDd7Qau3QXIDxpN0WaoZvD3tZCP5QXZkgaNmTSAJpjM0FIHmArG.Qy5wOPC6FPwIT4AxDtUZQqGZfnSDK1oDs8IOw5YfrwH1O0QWIavjcNKUR6YGZ.QDtNAEm44anhy5O0VViBnj4U6cy54JVmD6O0wDQ0cDtVyEpKZbhjgKSxDXaEE.QQmCJSs3YftzgYO0SHYgqjdNSi27QDJBkiO0WWAJpD8bZCl24eXngqO003QMw.Qj9NNCi3YLXggSO2vFZwijtMiGE3YbZBxDO225psqjdlCMJpQLXC7YXdtUzR2.QEkSO21GJ1ija8QElEZHfjQYgSjt6QElzY?IiyTO2T5bxwktNaCBUDO2XYgAp.Qj9tWWT6A3MlxiO00GIZvj8bNG0KZfpxSZBxj51qGR5AXnOB0Og3Zq9skt0UG.QjbNRGR6Y?aHRyN2vkIkujt9NGK2Y7MlEkO2Xr0kmjtFCCV7YLhHVsO222qUt.QDtkAgV84_SBzCOyUIL8uj9tOHH3ADLAFrNuVWQYwDrtWKG7YfIgScO2qERgU.QM8YDdhwYNswEYQwidzksjtjFER6YHbhCyO2W1ItmDdiICG1YPlg30Oq35ZUs.QDN0FEx5YfbGjkO2UZoRvDqKAGLMZHhqQKSvjcldEzqYfKD7YnIAUqR21CJQK) (by decide +kernel)
theorem p6107:∀ m:ℕ,6107 ≤ m→m<6607→Good m:=
 sound_run 500 6107 (dec `Qj8jBCn3wOVDixB.Qgz8O20HCavkdN_Sn3FP22Zh5wjtLBUs4QblBCEPYSDhsej9NVIULZrKiAq9g.QPySOsPDwFljtE6IW84aboS0OyX5QtgD41FSu4QLZnnkO0VmaQMjdbAQp4YnQ.Qk98QCBl7N2rCwAlj9lNkT6YarFy5N2266FpktCZKixpOa0ECZxDsKROo2QLj.QBEMO2wHycukNTJAhxjS2JzIUYV7QeGgBiO22UQFxDtaIMn2QfbHBZNyWmQcw.Qlz6NwJCYBnDb9ZcP7YXjvAbOytjZ5kjLyQKo2Y9EhjSO22IKMujd9YMM5QvS.QT6YzOFR1O2NE5sYk91mEBBcO03Gpggj9xACR5YLhOzRNyS3pYUjsbJCt3YfM.QM3YHXJzsS2XblMWN6QLTiw4N2LFKkujtcNoW8Q3OjxDO2rURwiCbkcwjZVhS.QO4IfpowiN0TZc1wjtsQWv5ADfH5FPy3CYAlj98tUu6g6YKREPyWYqkWDL1MI.QE7YLjh0zOuQXKtcDN6MCw7wONBoFLmMgBOyoDZWtk91OCCDKOuzoY8wDGbFO.QwCYFnjtVBSr7AXhj1EP2iA4Utj9lRCI3IbLhVEP2sjJswi9MSQjd9dUuqouI.QO8QbfsxiOuVKg4gD8thaw4YbfFB1OyRIhkokd8VAhCqN2V4bQkk9M2WGFFPs.QqhqNyVoyscjXtAKsqA7AR6IPPAJ9K2Sw5OsP2qJrDdLdQQ5oKHA5FT2siIEK.QR8wWZKY1O01UI5eC5KpakNUdGup9S2X4BYOJ5I_SCByNwWDBNpjtsxWx6Yfd.QDdlKKp5gCHAi7O20HItcktbhKwIFP2uyIYajtklEoLZftuWY1mi8LZxjdqAe.QxiwwmDZlCVv4Y7QA1KO0LVwBjjtlCDF5Y3SmFrNsXyIQik9pQGCzZN232IMw.QHBFLoxTzR2ukAIImzYLVmXEPeTYCxajdVEIF4Y_QGkqOsUJ4ouj9rQIuKZbp.Qnw5N0V6c1kk91QAki7O2KCwFnjZNaOM8YbrRUzOuRX4dxjplKGkiY7GP4YTj.Qt4YHVATjS2VakhUu3Q7OFWcO2VDYZxjcZEE07YPluwJO0XYokkjtEWYt3YfT.Qj5VFMV8YXpJjbO02nh1mjdhIUMKZXhMTItYjd01QL8YfICTrOq3ajBnDtbAM.QDd9III1wqKgm7O22ZQQsjs1MCy6YzWHyZN2Vop9uDdlWMH7YDTEUSNyuho8i.QvVY4gj8lhOV7YDZihZN22oy4gCtpIskdkICCy5S2XXDMMI4YObBRxN2SXIcW.Q0pbseDdEyEm7YLPFj8O0wiIYijNThGk1YfpnF0O2vT5FtjtSAa17QfPEhiO2.QR7YbrwQhR20ZEWWU8YbrjxaS2WJbJOL7YfGBy5O2xTARxD9RAOJ4YvEAFzNk.QS7ALPhhiN22nI5gDtkICD4QfLggJO01ICOrD5lSOt3QXdjI9O01kZ4kDd1AS.Qp5YXLgxiO2Ror8gjN8NEGHZDFBQoowDtcJStpYDTk04pGhj7Oy3FSdxjacpQ.QD8tqaQ5YbrR3DPw3KbYYDrEOOw6Q3OmCUO2WHwgoDdVqWxJZHNiQQYaDcklI.QXZZEEF5QnQjRyO2Wy4scDNyECj4IHXpwRNcOzQFpjtlNKp2YTlnU0O0qkZgm.QUW4Bxj4CJg27YThCTDPmXIYcwjN9MCq1QvUgQ5N23HIUeDstGG06YLFhhpS2.Q13R9witElwj9MeKq3gaJAHsO235QUMDJ9UKW8YnQBiCP2WqaFtkNbRABxZN2.QUYIYvDMlVED1YLVokqN0WYTkgjtrdGO6Q?WDiRO2VWJExj9tVk07AffnwzO2.QiQEP0XVSUOj9rEEH8QHhhwxN2W3w9mDXjNGFzYXRjSaS2v1Jocw54WZHUSO2.QjNldOT646WBS5M2nhIIiCdNSQDd9ECO8YXVllDPuOjQ9iDmiAavrQTTt7YLH.QRmR8gjtcEcw54SZBxQN2NT4AvD9cNOR5YXTnF7NwSjQIrkNjMAjjaNkIRwoo.QXoLFIt5wGfn0aO2uWqVxiJlRWj9ldaR5QPXgykO2xXT9mjtqMEw6YbLgl0Om.QC7MGeDrsZeV7o_UH0DPu2ChgkjtLAOs2QjGimbO2MEYFnD9KACP7Y7GABcS2.QWqEdUu7YHJAz5OsODhUtjdFmQL6wdnAzBOuSjg5gD9ECcV8IPfNRBP0OCo9i.QjccBIp5YbfO7FL2qgEP02aZaxjNMhIo04Sfqi9O2sC5wgDc8AUR5YrSjTET2.QD881Cr2YjKE3rO0uigoajdlpKzKZbpIgyRtjtJAYu3IPZh2rO2UnwcWipTRS.QBBxMu0kZ1ejs6YYN3YXHCmFPi3hgseitqEiibVYmjdFFi07QHJCBEP2yFp5m.QuLZ7IDRg8sDtCNCp4YbrxS0S2QFiYON4IPjQHsK2TRzO2Sz4RvjstOOo6ITT.QV8YDfs1bO22Z04ukNMZAhhFT2UorYWs7YjIBRBT2XK8FExKZ?GCg5Atj6sMa.QBy8O2WaRQKDsyIMN5YHZozCO01hwccjdCVaQpQKbW8oCXgxiN0VpItYjdFia.QQ7YXbBhCOoLioJvDN1hGJ5YfpkQBS2U4rFGo0YTEBjaN22qh9qj712Gk0Q7Y.QjtjlCQ7QLjrJ1OyTWhowjNstCI2YfjhiFP2VIT4okd8NEOosO2yHbcQDG7AY.Q1FYkgE9M_KiBhJeVhZN2PUJInj8jVEE4YHPAyBR20ZDIaQ8YTGCTsO215rax.QjaNyGF4YTNkyZS22lAIQqKZ?MEwRJpDb6AQw4wSNBxEP2JjYgsktllCK3FP2.QDdkECp6YnMDhJOsSDJkUjt0RCF7YrODCKN2sEKNvjWUACt4QfDgkyN2sjoYk.QC1yO2V3aQOjsTZOw6YnQABBR2VqMVUM3Y?ODTqR2XL8New6YTdJixO23Bg0w.Qm3APjKyzO2yTIcck9lKjEjsO21GhcwjcMZOt6YbptVLO2QSgYgjLkpKn2YrS.QJxYN0L0QBpktlIAFzJOcxWxcshtKO0VqY4sjtTAMu5QbPgk6Oo3WSJtjtCZK.Qqh48iD8dOMH3YfTBkDPgTHaQkj3txEk0YbTDCSN0x15IxjNNdORqYDDp74Oj.QIBJN2wHbcUD9dIQKMZTGCwkavjNTBCJ2ASjCTSNYQFocejc9NMw4QyQhT6O2.QABZO0wDpkmj9MmMn3YfboRDPuUWAGnj9bJOw5QTlo08OypywBnj9zNOv4QPl.QyHjBrjt6AiW8YaEhm7JuwhpN2WppggjtFmcU8YbdtwoM2SiQomDm1ZQQ8oSb.Qj8jhIx6YbpCiyKwBwaOyMkx9sj9rBCu6oiGBhFP2WaiJvjtqQUr4YXVIDtO2.Qj9pASu3QTlBBiO20UApwDsFiGL8YblrmbO2LUQ4kj98VOo1YTfCHkO2qyYos) (by decide +kernel)
theorem p6607:∀ m:ℕ,6607 ≤ m→m<7107→Good m:=
 sound_run 500 6607 (dec `QQDgNxD9NFEJ8YfND0CS22KVeax6ILhFzxR2VZMIKHMZXlpTgYOj9MhauH.Q0pLtqjdTlI07ASntgaO2zmhwoD91WF06oallm7Oqs1YcwDNdRCG5YLbMxiO2.QjqNeEl2Yfhp38O2wnRJrj9lAIN7YXfiDLK2uWcOsxTJVvjlTNEl6AHNAU9O2.QCWCcqCb0IsktdSAF50O0WGycUj96YYQ74WpvkKO2MFJcxjodlGnFZbrPliWx.Q3nh8kjZsVIQ8QbPjpFT2XpDhSsm4ZKj5YfHBVsO2zz4ogj901MoFZ3OEQYYU.QRbYvKD9lFIv4Q_aom7S2XL9FKs2ITlH48KyxTYN2mhYexjsVJCl1Y3OgQRO0.Qo7YbTnUzN02DIIcDMMZEJ6guUoE9OcUpZoWDtjdKL6YjODREP2XILtgj9VCD.QsY1OkX7x8wktt6MDVrS2Wa8RKmzAXhDxhO2UWRwgjtt2YuKZ?MiQQMmjd0EK.QCRKOuUERFnjd8FU2rgpSCyYTNBCFPyOWBxgjNZICJqIXnkIZTfLRoccktNCZ.QlnkO20JcgkjM9NCC8YfdjwoO2UlQcUkdLhAiDiK2pi7NsTngowDNTBE06QTn.QjsdRav74GXpjyR2NTBEGV7QaLgDtS2WpLlgT7ASZkwFPsshYQMDdiAKu3YXR.QDddRKN3QLdlAROy0Rg4wj91dIV8YftJCEP0PHQ1wj9ddCH2YbnukzO2V4iog.QLlBxkjtlNGl1YXCgSDP2KkYYiDs8YMNHZXnpQJtejNsAGl4InMi5FPuUZLUO.QoAQ8ijstQKx5Q?MFTDO02Bw8mDLjEWU8ALTiQqNyTXq5ujdldUu6YXfmxxO2.Qln4uSn7YTNEyqN2HiQErj9klSs2YDbE4EP2oAg8ij9pQGp2Y3WpwgIuVncOw.QwHjUQk91OBB3kOy3FKIoDslGWM84GZJxjOyiAApsDNLRCCGZHZJwA1ij9txI.QtEZQMI8oOZIlrS2R4AMWs3I?SH2DS210hQMHFRrOFxxBjDNjICEzQLbD1zOe.QN3YPPgQzO2TGisij9MAEM6YHhiQ7N2MkIMkktjlEiSrS2uVAQUM34Bdp28S2.QUphJtk91qEmziNy2WS1ujL0Ngz7YfVDHMO2tTRVvj7KJIp4Y7EhG1S2MUAkW.QOko9oDd9JCI4IflEE1OyTUR5uC8F0uDdshCKKZLbFSKOrD8bVCJ5A7SCmzO2.Q27QfRmxCLwlA5O0RUIMpDWN_SP8Q7EhmTOc3Xj4sDt1VKN6QbZllkKcXARN0.QFyokWDtltGm04drBCaNaXax9iE9teADDzN0vCJIwDakAIX8QGZhBSR20ZCBr.QF3g1SlRzOsWqS1oj6pAMHrwGXM6IDfoQxE0S5IKdty0O2FiIFlDtjJCkHRzQ.QWpLwo27IXbqCtO0LFgcWjs1MIH1A2YnA6R0rzQEUU7QPdrDkO02EQIpjsNhI.QktMaCMI9S23acYQRLZbbngiavjs0QSr3AnEhVrOYRUJYODaUEcx5QbftixS2.QWnScxDbDZIw5Y3UIo9O0xCQ5skdlGFhi6Oi36U5qDsNZEP7oiKASxMsSYZAv.QKDYkqjN8YEv7YnICjzO2THg1cj9bJKw4QbljlcO2yTBBrjttSFj1QjCARDO2.QJLZrICAKFnDtbEaz7QmEAi5O23Z50ejtFiQQ7Y?ckBTO2OyYYmkthEAhRLO2.Qq2IDHBWbOu2mQkcDt9tcS7IrShCKN0iAoJvDa1Ae27QrQjn0O0qUQdxj9MOG.QU8AXTgiJK2UWYO2O2o5sjtSAUr7oyQlEMO2WJgQrjdkdCQ8YflPjiR2z4LJM.QQQB9wDdjRQO5QXbqkrS2X68ocQ7QfKhS9O2USYgaDddFEjIZHbHjwgYjdUFC.QCCFP2nBgkWjt9VIu3YXllgwM0sEh1ojskAKx5QrMjAKO20JoFrD9VVCzKZXl.QH3YfrEmDP0VD4FpktlyKJlLOyVobYcD8tmOK8A3WjhxO0oiY4oDtpEEmzYbf.QT7QSnLxFT2WJcJGH2QXbAxsO21JiUeidEgUjdjZQO5YfNFRiN2WFABpjtN6I.QB28O2mBgcukdzIAhCCOwUoLRtj9kZIr7YPfA28O025QcUk9N_GEWDT2VpDlW.QpCqN2THbkkj9bNcR6wKTknkO01n5ItD9MOOK3Q3ODSyN2W3RSxjdNACI3YrG.QDU7OwJ0Rtwk9VGHDiFT2Xr8JGV84aPEkCS2SEBEIIMZ7IiQQYSj81_MH6YDb.QjBqNy2GzArjIsxOu3YehinFPetFI8ujsSAOK7YXbCH1O2VqTkajtLdIx6A3Q.QjrMGEFFZfnSzpNxjd6YYW8YLRgyRN0VoxkqjNsdEI2Y7amGsS214DFIm0oqO.QDtbAGE3gyGBjKOaWajJniZMpeD5dKbu6YvEA1sO2JEhMpDaqMGtJZXjpRR5k.QzH6MtiIJkokNNCNr30S2UIJUaO5YCNj0jOySTIswjdVGEL2YTnkTyN2U5o9q.QISRR2TJRIQJ7QfGAxpNawTowgDNklMr5YzICyJNqMRw0gjNbJKs2YPTnCjO2.Q3HRMvi9VYsj99FYPoALfR5Q?IDX9S21HbxiV7AXbAyqO2Q2SccjtTZKG8Yff.QVMZHPDRgUtk9bpAhR6NyQXYQUjtNKEO5ADTmU7Nutyg8mDosQIq2AXLk2DPw.Qz6ADPjziN0uBQMYD9VCCI1Y3SIhxO21i4NpjdbAQV7YHTh2FPw11RAxj8jMk.Qzn40mk99UCDSSR22p6EMn2YbpgpFPqXW4gaDt8hW07YPFhgAN2uChcqjdtQO.QCncO0RVZ9mjb1ZUQ8YPXjA6O22XaZvj98VaQ6Afr0jKS21pb1iz6Y?GghKO2.QLU6N2VlJgwDpLFEE4QnMkRTOeRDIYsD9SZMQ7YvCgDcO2WnJoWj8IAYy5QbK.QDZN6MP7IOhjxZOcOFgBtj9SAEQ5YXlFjqS2UIDdWMHZflq0YexjcyIOL6YHd.Qv2Y9gjtkMCnnAaKyLZTJCgaWtkdl2UqW0Os24AlgjdrAYS8YHdiy0O22oyAp.QR5YbdLxgEuB4QbfNXEPq3pZ9gkN8VIBBBN2xFiUOjt9VQO4QPlwFkKwRhYN2.QjtcpI06ILZBVFT22nSEEo2gGLB7FT2rjhQOJ1YTlshyO20pEKtD5VaIpqA3S.QgE1O0zWakckdkpQnm7N23VQQUD5CZIr2w6GiZ1OyvDRsek9pMADCiO21Fgko.Qjd7EIwKZfICgY1ckdUdEDSyNyVXg9gDNDBMo0QffqhZO02WgwiDqbFi06I?W.Qjt9RI27YXbhggO0XzQwsD9dBEjzIzMhgoR2vVZEIH2YPDABCPywjZQQCca8m.QSl6NvDN9IEw7Y7aLCzR2XrJUOL6QDfqzCO2VWC9gjthIWM7YfNA5kOyuGTFp.Qjt8lUMIZvEBQokqDMsRCi24KVBR1OgXXTAxkt6YGCmjO2OW4AvD8lqUvKZbr) (by decide +kernel)
theorem p7107:∀ m:ℕ,7107 ≤ m→m<7607→Good m:=
 sound_run 500 7107 (dec `Qjc0MCM8QLRFkCO2VUoYm.QrocO2XY7kgkt7QGHUbO2wkJJtkttmAiCyN0U3igwCdSwsjW95IKMR?QEgYke.QV8Y3CggYIsMRAP23JEtqk96YCOokO02YyssD9DBOt6Y6ShDjOeVISNpk9KNA.QVo7MWM4YTLgwoOoUIbxej97YOK5IPXEBZN2jAQkWDdVqcvKZbjMRooqj9tSk.Qw6QTJggIR2PXJMKIFZ7aJCyFlDJdRGz7ITXhhhOy2GQouDtbJCp1QDVg1DS2.Qw7YbTgwYO2V5bsgjttmgS6w_EBRrO2LSQkYD6UWIK5YbXI0TOmSXg5mj98pO.QU7YfdrF8Oe3oJgsj9jJKQ8APlrCiN2VFCKnjsduIL8IHRGT9O0WIbxqjMlJa.Qk4QHdqiJJ0VSLOoM05oejNkAQJ6IGhsCbOgPnCOrk9F_INY8O2KkZcmjMlhU.QX6CMIG3I7UkwDP0QFyBvDsslGtLZbpRgoBrDtlGIH4QfnQ3jO2WqiFpj9dSC.QwjZ9gDtrVOI1QbGhS0Omt1IMODY0pMnKZLhNSCSvjdEeEHlQzOK6YXhkQhR0.Qr3odVgy5O0QHogiDslCQK5YTHAjqOsWK8gajd0FMrLZXjBQBpak9d_ABBSO0.QD59UURpYOjEIZbrRgcWvj9UWEG7Ybnsw5O233ykujd0FYU8wiMDEMS2QkhEU.QDsshWO4YbptiaNyITIQgj9NCGy5YmMlUzOmT3RApDbcdIR5ALVE1LO2vjQFt.QvxZNrjdECCl2QzWkB5S2JyAMcR7IfNDEzN2WJYJrj7llGF5QXfF1CPuwnhwk.QD6l_CiJZfrNRiRtjt6MQL5A3YAX9O2U3ABlj98BEF2YbrlF8S2LUJMUwLZbp.QxDIkekdLdIoGFP2shg8oi7EQrjd9UEE8QThi2DO0yI0BvD7tOaSMZLjrTi1c.QlBUOvjtpMSz7IHJgU0O21I00ijd1tGP8o6KES7N2ySIgmDIVlGl0Y3WD0DPs.QklkO00pLUOj7SEUN4QbTG1SO0XXoQtj9bFgx6gKfmUEPwzDg0sDtlSKpGZfr.QO4YfrPaFP2W3YkYDL1MUu6gBZrk9S2M1AgSL4QrMlAyO2UHKYYCt8UOk9UNA.QDMFWYO5A7EgjyN2XlJStjtNBCm1weZgS7N2MkYBjkdEaKGULOqQRoUvj9sAW.QQJZXfOAxgkDalaElDZThr05RrD8hAQx5A7KgW1O20ZsgsjdcFKOIZXjtDiZv.QTrQDfj3A?IiABPgQXI4uj7tNKQ7YXlHzzS2nhIIMO8IfbICDP23kRMUD9VAW.QV7YDXHjjO2QFxsmjMFBOK4warvDqO0wAgRvjtNiSO6IHHCCsOktA4EvjtMAO.QtTo8ukdUEAB1EP0JRoYWD9VSWO7Y?cigwOq3ZKUOD98NEm4YbhABzS2VJkVg.QJVjOwWDhavDttWCH5YvQiD7R2VJDZWuoYuC174JVjD7S2X57EEL3AbfmxiNy.QR8gaNhRqNaTpaNtjdUNIrIRHZKTQkUjtsdiS7A2Sji6OsXXS5ijd1dWM4Yfr.QkNUZIBoFPsLkgFnjdVuKK7Y?WphcO0UXQkojNtBGQ8I?aBSqNuUVYZxjdbRI.Qj9VFIH4Y3WgQSR2VJbgWw5Y?UASKOuwDYexD9lOSNqQ3Ah3wGJiH9O2XqC1m.QixRS2xVBkWs3I?YmzrO2Q34ooDdjFCo4YWPBVUO22Fhwmj9EJOLGZDfuEiBx.QFixO2OyIskjcaICm7IflsQ9O0145Yvj7jVWN4YPVhU1O0rEKQKCXtNqk9UaA.Qj79FCp1QLhjEkO2Qmg5mjNVBCiBZTdJybWtjdViErIZrKEw48ijsNWKp2YXl.QkQTS2XaccSt4YbnyQSNinSQgYD89YI27YXVFR5O2KjA9qk91SnhEDO025xAn.Qr5AfTBhEPm14Y1qDNbpKK8ILhIxRO2RIQYiDtdBGpJZPlOEh1eD9tKOo6gyO.QIxBN2s0IKrDsUNGL4otOGxAN2v2ikeitbpsj8NCLK7YPlnCLOyW1ZgaDMdVS.QjFzN2QBowkjKREC27g6UlBiO2MyQkUDs0AOJ6YbroT9O2TIIISD9d_MH4AXh.Qm7gtKBTCP233RckDWFSiWMZHhNFUSvjttuIN5ISNihqOgXJQoejccpIG4YfR.QT8YfhkxTO21jRYcjrhMMJ1wWXkhhN2IDwFpE97UAEG0O0TBItgi9tOOj9VZK.QDdVCHFLZzMFiSSvjNNCh07YXlGk0OwSmo8ojdVuCo6YfLi00Oq0Z6gijddmS.QBD8O21ZC5sktN_MP40O2Vqk8qD89QI07IWfBXFT226MVQr6YDfLUKOcvFJge.QASRR21ZMYOI1YzIDSxO2LkZ0ej8JAQJ4YfGC5FLu24xN0lBA5qDtdOIn4Y7I.Qz6I3MhkKOyTCo4kjNVKCH7QPTnwwS2XqMGcV8YbrPScO21ZLsojtNaKO5QLT.Q0IgsaD8lICr3Q7Yni5R23aAEKqIZnIBARZvjdNBOK6QXZHFTOmUo7wmjdcdM.QnQcO0XaY1kktrFAB1LKsmgZN2VZg4wkdkFAjS6N2wHYYajMLdMW8QTfGzFP2.QlCET2IzAMIFIZzGCgYgUkNdCVI1qS2TURYUs5YbDghRN2V1YQYD5UCDp7YPl.QuDwowkNFSCBxjO0rkokwktt2GEkbOm3JQQwkdLJADlFP0R4LxaD7d2MN6oOZ.Qy5YbXmV7O2sEJQSktstEOZ1OYumZ0mj9lmEp4gWdrTTS23qMceV8YfnQibO2.QC8YXfiCEPqzzQQUjqFREl3YfdMx8O2y1gkkDNdVqW8QbRlRDO0Nmi1ij9UVE.Qica4iDN0UGkyQ?WDSET21XKIYO5o6QhI1S2znbEEk0QPbESxO0sSIQuj9diC.QRVqBrk9tOHuZFLoGC1O2SVaMxj9tBCI2QXHgzFP0M0JIIDdMhaTKZLfOggcY.QlEZXpRFRNtkdN2AEETO2z4QwgCXFOijNlhCF7QTfHSqS215KQSK3QDfpjDP2.QlroKCq7QLVHDCP2lhQQskt9ICiCjOwUm5gik9rZKsmDKyS3oN2UXgccDbEyI.QTERUgj90IWz74elKRDO0OEgcqk91NAE0zO2JUY9gk9UmIhipN2qiYYsj7tdC.QgTaN034jgsjNVCVN7gSbI1qN2xEw0mkt1IAEGEP0TZ8gUD91OCo5YXfOxaO2.QjtLNcP5YjOjhqN2v2AlikddGdN4kOwToiIpjdslUO8QLZBRZR2UjAUWO4ISV.QmGMOuGSA5iDsNmKJ1YbfGiiO2RGgcYj9FmON64KbsHkS2Vq8MazKZXfnQ5Ax.QBQhFljN9BEqnIDNj5AXfLCyNqqDApwDbLNGK3YftiRqO20pJJtDqMBGy5YDd.QkdN_An2FP2SnQexDsVGKMKZ7UnQQUUj9NFew4YvOgBbO0T350oj8dWEkKZTV.QD8QEUL2QnIjTsOyIDJArjssFQQ8YTbAnFPwRXbYSjNltEq1wetUBhO0V5BZx) (by decide +kernel)
theorem p7607:∀ m:ℕ,7607 ≤ m→m<8107→Good m:=
 sound_run 500 7607 (dec `QwTBYQJI.QBR8O2vlZocDotuED1QSPAy0OmNmyAtEdEREiHsO0S3RgiD9deKp2YRXEmFT2.Qp1IXdoQ6N2OzI0gj89ZMH0YXPD4EPsVUh9mjMd2CkyQPjGUaNix2gJvk9MZE.QLlbexk9xMApl9OeuEiUvjt8MEHsA_IDGZnOjQTSxDKd_cSLZfpxDMOtDszMQ.Qk9tOPkjTOeUXgEnDsdGL27IWHC3DO2M0goWj8V2Mw5A7SgV7R23KEcUyLZfl.QXZJpajNtdGN7QerRCzOy12ZRrE912ChH8Oq2FQQSj9UBSr3YfTBzZO2W5B9m.QCyI7YAkzS2r0BIGG7YjOG0TOy1IEpmk9tSXETzNes0o5gjXUZEp44pGhy8O2.Qm07KetTaNuUVxsYDtVVOV8YXCAlDPY3BIUxktqMAjz7O0zXbWtjMzEGMqoFN.Qr5w2UEncO2wjJQcjalKNN8YXXIHcS224KlYu7ACZnFzOsWIbsmjNcNCCzYjO.QJ6YDfoBbO2TZEFrDppEEn4IblhxZOguiAZxD7NCaO4YPhnDMOuwnRteD8TZI.QktdCTK6FL0GiyO2QXzJpjdCRKKLZXpCQIBjjs11GyJR7YKw4NxjdtpQQqY7A.QT4Qkmj29BEmz4WPES5N0QF4kWDNFJIMJZHbGQSRtkNNdAiyyKWxXRN2SILRr.QjdVeIJMZfnKRpJxjK7IIlEZXjFQg5qjNNaEkJZPfnQ5wgDd0VUW8QfIiCiN2.QqDMOwuUBpqD9NiCk0YLhtyJJ2zYRN2zkgWvj8UeQSbQDFDNjAGOJZDNDgoYc.Qt6IbRDBRNi2SQkckN0xIBxJO2W4gksDclAEP4ITfGR9OixlJtsDaFiMp3ISb.QHHZHfDg5gYj9MREM4YPlskaS2X7sRKPKRPXFgw0gjN9pCq4YTRDD7R2SnagW.Qj9jVQO4wKNATaN0P150mDcVGEm6wabm1zOyx3IJtDXcpgSKZTnP1Jxgj5tSI.QiQEPczBw0ok9bVIEmcOYuTgkojLkMWtKZPNjggUkj9VyEE4gVFgicOUyWxAl.Qo3QzWGhRNyyoTexDtlMEo74ZfIWbO2OEYQijdNNMoJZLhLwAKnj78FQu3IvM.QyyIMkD87UIV7YftPljOwymgEvkdUVAjz7S21RAIGF4QfpHypN0ST4Rvj9cFM.Q1LZ7QjQBlejtrBORMZrSEgbWxDr7YgR8YXjtwJO2pDhQrDL8JGE1ganuD6O2.QgAxQ2w1IIYuKZPfKwgoWDcEdMI6QXHiCkOwtFKYgjN8hIp1QPPDjTS2366Ap.QWkg1wk9UGPBSiN2X7QUejdEia2LZbhOysaxkd0pOJXcOyUlBNrDdNCEE0QzM.QD8dAKL64SJAY9S22qLESN3gNhP7FPw31Jxck90dEjDSN22Rgkak9V6GhkyNs.QPkBpqCNrArjoESOLHZHTmgwocjN9tCj5QSVBB6NwX2ZQgkdLFACyjO2xEpQr.QtJZDftxq5kDJdmCp3YbrpJtO0yUIcsjdLFQR8YPdqCUO0RHQxgkN0EAky5O2.QGC6Ny2kIxaDdlhcP4YThtQqN2zF6sojcFJCH4Y3QgBqN0GBoYeiKVRcDMFFW.QiA4waj9FRMKHZbhNgRxoD8dSKH7QbjHxDT2rjBEKX8YeHiT6S2OFyIGE2YPb.Qy4AOyPTocSjJ0EMW8YbjlGcS20pEIMH7Q?OGi7N21ZaJvDr8tSv5o1YDBDO0.QiBpMiTXh1ojtdNIp4wKTnggNgzXBlejNbEax7YuUCZ9S2X77oWS8QuUDiELg.QEiBN2zoakikdV2AFELOgUpKsqi9VEOjNV2Oo7w_WnwRS2tV6MKIlQnGm5QbJ.Qj9ERSP7QDRmQBR2PXAEEj64SEgm7O0W3AGxD8t6Cw5YTPkV9S2UpLMO07QbL.QDdrQEL5IbppykO23pq4iDcTAG27ILjjmTO23WgsijdcdeQ84VJhypO2LVIIG.Qo7gCbmX1O2XyQokkdVyEJ17S236bNIlzQXPkw8OyWEw4gjK6UOOLZbLBQwga.QiyCT2TXCEEI2ILNEzbS2PlBMMJ6Y?KDi0O0UTQ5gkdE6GijaN0yXJxgD9lAC.QgAxO02qRoiktVdKBBDS2VWREMsGZfhlxRavDtLACo1QTPmlDPoVJ5wck98NA.QjrcICvLZ7MEggkYjtEFYRJZDZFh7VxjtbRgT7Y3YmxZS2XbKkYypgqKmzYXj.QWnIMwE9VhAiRxO2iAg8ijtE6Gz7Q?IB0iO2XUIUUjssAYU7QPfsgqO2uVJsY.QMVy8g1LZPlkg5gujtbhGH8oKXIlFT234IEIGm4VjsJZbrT4hBrkNkhABB5Mg.QPRBS2XLcYm07YflLBhNyVE5oaDtaEUW8Y3EhBSOuWa60cjNlIKG6wJRgA6S2.Qkt9ZEjS7Ow3agUwj9MhUzKZPjICr5iDYsJEE5YHhPRbOqRYr4ejd1ICD0Yfh.QDo0FcQ8gVLAY9O03EKOxjtdCEI2wSfhiSK2yQaN0QGxRtDNltOtHZDRGAx0g.QDYTBEm1oerQzqO215jwqDtsBWP8YHXhUTO0NGgYYDWLhIW8waREBTO0VH5oc.QjBrNWWXw9mD69YGQ7ITVCBtOWXkJ5mkdMZCoFUOwxmYRtj9dGjTLZbXEg5gU.QDCzS22DREGO8Q?Ojg8OYVHYcSjNMBGO7QfVERRN0xExckjN95WPogaBj4I?O.QXKUMWNIZ?IDQxIxjd9EYt5QOlISqS2PTAwez6QftjQCOo0mSowjYFSCr6wdI.QWIw4kDtdECi3I?WhCzO234JccDdVCGF4ILfmUFPa2ZxAjDtllEr3YnKiDiR2.QkttOhFU7J20liNiSY6NpkdFVChC9OsJEI8kkttSVhXsS2TZ7YUw5QHNhDSOo.Q1Xx9oj98VILJZLjLlbavDdViYu7QXJgBJNumy4waDcsMKt4QXpKj9O00UAli.QWoYNrktd_QmzCOkQGQSxDoVOg1rQONn4Q7OgGkKcVWiS2vGKIGkyQPLhyxN0.QVFQMij6FRCH1YXZkQFT2uGjQgSsYzSkzYTfIVbO00HhBpjdsBcw5Q3GgzjOa.QBUzR0P0BMMo6YTXIybOeRyQwgD88tWsaQjMk9bIAiD7S21lCYOK4gBTlF1Oo.QmJZnQkQxkqkt8pQNqFT2IjIIMJFZPloQJWtD9kREl2o9WBjrO2XLocmk9NRC.QoqFT2WqEaaO7QTnhGkS23IBkaVMZTRCgossj89dk27Y7aGCqNeWIrQrj7UCE.QvGS5ejdEKKnEZftrjg8mj9hIKNIZHZEBRFvk90IABh8O2uC4NvDoKFiz7YTV.QHE8O22JjElja1NCC1YXbDDSO2THS1cDtE_c27Y?WgAMOyXLC9kjdLJKpHZfn.Q26MKaXMZnQmBpsaDoCRIH2YLhhwSO0NmZIrjt8YIm1YfjQYsO2vWoExkNttA.QtzB1gDHtRMo1gVpSTzN2JBQtYj9UGFK7QXhGjiN2qUBOpDt0UUV7YfFhC0S2.QjL0BMO6YHbJk6R2VaT1gRLZLZGh4oajsjRaP7YXnDCKNo1VqcaD7NAawIZfl) (by decide +kernel)
theorem p8107:∀ m:ℕ,8107 ≤ m→m<8607→Good m:=
 sound_run 500 8107 (dec `QCQQkmEtdlIJWbS2V68UexLZbpEgYAxkdblAkiBN2pjBpkEtFNAoV7B.QjctMMrLZTVmwiZvDN9AEH5YbnoBcS2xiIkcy7IXlAjSOy1oIImjt9BCJMZzW.QBA7Ntj9EyCk7Y7UHBpMqT4okWjaN_Or6AWJji6OUz0Z9mDtblIIMZPTlhg1g.QSmSwgkdDVChRKO0q0p5wjoVWOx6YLjDpFT2N2JEEjzgWpuo8S23acpk2LZTn.QxzAWvk91yIhxhO2SYKYWk9EZCjSiR0FyQIUNHZbrU3qFxjtdlgz7YbbDR5O2.QjNLVgRJZXJDhR5gDYTEKmIZ?aKULavDtbRCE0YjMjxzS22JkMIF04CTAlEP0.QkN9hOsHMS2UpDEGn4YLJgCzNwUiYVvE9qEAEjiS2SoL1gy7ASVDxrO2WKUAr.QiwZO2TpSQxE9jdEhjFT22KVNSu5AeRFSZO2NBQ9ojNqIYy7YTjgwpN0RGqZv.QD80xOIHZHXGAJpWj9QEEsLZ?aphgUcDbTBMt7wyIBScO21YgNxjN9pCK5YTd.QDRAxoDNzQCm045MBErO222S1ujtd2GkDZ3WoQxskjVMRGEzQfdpTkOq1I8wo.QtC9Oqu148kEN1hIjDiR2Vp7Al0LZXdLkBGljtM_CtKZ?KEQg8gD7pEWQMZLJ.Qj9dmKt3Y?aii6NoXFh0mjN6ICC5QfpPlcOuQzIkok9t2GiRUS2X2IEMI6ATl.Qj7zdWR5QHTHUaN214QBvC9FExk9rlGDkbO2SYQBrjrdBCu3QHTEiEPyyBYke.QiRiO0yh48gkddGfoY9Omx0hoij8xISM3YHbgSjS2qjZEcP4YqMDRBP0324Nt.QXnikqD8zQkzKZfr01DSrktVySEIFPu3EoNvjLMNKp2YHPlDbOyW3ABrkNtIC.QjbkpOKKZvOFQYgSjF9tOrKZblwT7NtDtEKWs6YHVBJFP0thYWvkNyIAEjaN0.QQEo9ijt1dEkiYbTu3Q2YoBxNgyDgBvDt0EQvJZXnwnYQYk9VVADyCO2xVgcW.Qr4YTJjDkS2y4jEKp2omQmi9S0W6QEII7wNTEDCPwPRg0kj9MVk064efLS0O2.QMUQYYkdjlEjkaNyT5BZvD91KKq4Q7Yp0zS215TYUw7ITnri6N20nz0sjN8pI.Qo0YbjAFzN0P1ZomD49pQJ14ZKiVDPy0pqNvjpNdm2LZHbsUQYck9SVGBB7O2.QENtpAkyZNq15xgmkNVGhDVDOwzjo4gkd81OBSyNqSC4AjkNTVICCSR2Q3CFE.QJR6NyJS4AtkNVqCCW7N2XG4Ajj9lZCs5I3Qgm7N2P1JWtjtkAKGFR?aLhQxe.QT7IPZng9O2zIYkWCdVMUkNdEABxAK2khgS2SzQIKU8QbRBRDS2Xab1eS8oWZ.QjgoMy3FqgkDN8VMPsYjOBxIXnASqN0vEJApjrldGn2APVlRJOe2qb5ej9NiI.Q0Whogj6F_EH7QzIBkDS2OFKAl0LZHNCgZaxjLTECJ7YrKj3kS2PTAEML5YfX.QjNNGMw5IfnPxyS2nhIEQt5QKRgh5Q2P0ZIIH0QXjihbS23EJIMI2QLNFBJNs.QgAaO0kRgexk9dKVQq9O0JDRSrjc1IKu4gKVjGsOYXbhJtktlKNkTiNYRowso.QJ1DPwqBQkqj91dIH7YTJgFrO2zhgwojdjAOx5QTltjbO23yoFtj6NyGI8AWC.QzHKUUMIRHZlgIxcDd1AGP5wKVlBcO0pywckkdVCfBW8OwyyQkajpMuUQ6Yfl.QgXkO2VR4Elj9EWIG0YLThk7N2LFINpj9lFCL2YXnQRTOqzCIkaktUVAHE7R2.Q3VwcuDbNVKOLZbrQGSteDs8pGmJZ7YpzhNrDMDNgX8QfTggBS2WXjIGp2Abn.Qk9VVGBiaN21JIIojtlhEK4QbryUkS01p0FEG1AWPkyBNsqhQwuk9V_UP48Oy.QACDP2tDgArE9MiEqm7N233ABlDK8hOJpYXDi2YbjlAMS2WFBgSRLZ7Kigo4k.Qx6QvGAyFP2XpoBjjtVCETMZbpkQQcsjtlaMu54KfgEDP0rUQYujtjMWM6YHD.QtFi1sD9bFKJJZbnRzBFlDN8hCE24aJggAN0uCJgijK0ACSLZ?aogIStjdF_I.QjcERkU8wCTEBjOyyXTwcD7VNeVLRffEgZFxkt9hGwo9O031QkkD9jleULZXn.QwnCROIGRPbigYUMDcENEq2QbKjAhN0OGp8mDtCFIw4A?WgzDK0VH1O00oBBp.QD9MdMn1oxMkhiN0XqUcUDtbEEo6QWpNxBOyvVqFriGTkwD8dGKr5ADbAItS0.QEdiMAihbS0OlAEOp2QTjASDT2XLVmeTMRbPGyooWDtFaCw4YGfEhpNwpjROt.QD78IENroOFhzIfXG4ET2XqENmW8YNfEySS0NWBEOrngKAi5APhmlcOwwlQFp.QkttOJljqS2z4Qwi074KdETCP0uEJISj31NUQLZbrrRyZxDKFSKqIZfjMQTWv.QhTaN20Zpsqjt95EW8QrGBT1S2RWAEg27wGZD4sS2WJCEOV74RNgQqO2XZjFx.Qq1gWnOhBN2RFKISiGToojodBGE1YjMEmDO2WEZBtj98MEyLZPfqgogakNVmE.QCkDP0FCIJnjslOCFIZTnvigYQjtCdEx64ZrmokO2UJJIoktlKChHkS2ynqQK.Qu3YZRgQaN0JUAKnktVuQoGsO0SVxsejmhAGP64iMkXkOwPHjogj8tSIl7YpK.QjJtMCmFZbLDww0uj9NGIo3YzSByrO2VWR5qDNVGKNKZLfmwp9iCsEIpja0Ja.QhmDPyz3gIxEd8EABBxS0XrDQMw6QXTBCSO2KTI0ijr0lIS8Y3MAxyN2y2woY.QM7Y7QhTqJ2VJTOyNT4Fpjt91SK54SjvxSS2T0ZgYULZfnym5gcDN0MUv6Ifr.QpBSaxDdblYw4omQjTyNypBQYwkNVVIlJ9S2ojIIIF0YTEhwYN2zzQFpj9FWK.Qq4Y?KhgTO0tFgwcjNENKN6YPZD1iN0Xrowqjd9xKz6QbZqBpQ236bcSuJZff.QkQSNoXrqEnkttCNmzTOozVK5ok9tONJo8O0vFRUOjcqQOI2YHVlzrS2HDJQS.QRMZfpzIBSxj7pQaW8YPTlhxNiOWyJtD7F6Uu4YrMlxpO2zVooqjNEZWv5ArM.Qj90VG27YzUEDKR2KUhIGFnI?El2YXpT3jO0Rlg0sjoNBg06wWRgD7S0VnIke.QQsITEIIZXXnQQcUjdkdKU7YLfsxEP0sTQ5kDt0JYxJZXbrEsaviMBExidhIU.Qj9leGGIZDfKjApYD98NKJ44ORES9OqXoLUOjcUEII8w9UFC1O2LVoZvj9DBa.QCMVNMjd9VYt7QfhCnFP0vGKtgjczAWu4gWhmhRN2TExUvkd8xECjyN0siAlU.QGCcS2yFBUQV7ATLB0FT2WqCAjy7QbbsRZNe2CoNpjtlaKS6YHfogANsyiQke.QjtMOGxLZfjnQxQrDdqQIR7A?WDS5O03JLWvk9bIAjTzR2PGCEOuqQDHx5AeT.Qj9NmkXMZbpR2ooeD8VEOLKZbpvS1exkdjhADixR2xXAQMH2YHVkiRN2SIagg) (by decide +kernel)
theorem p8607:∀ m:ℕ,8607 ≤ m→m<9107→Good m:=
 sound_run 500 8607 (dec `QBRhN0Vqjgm.Qk9tGAF1rS22I0YQr3QDRmCiN0UHK5mjdDdK27ILdjDCO2RFikiD9VJYO4YZG.QKkBYSPJZLbERQQKjqEuYx7gWpnCUS2XLlQOT6YPHgggQ2XLDUOyKZjMBQIRv.QjNMFCS8QGfGlFPw1WiNvD8URIPIRzWKhBlajddBQtJRXICwYFnktEJChjqR0.QzC5MpjdyECKGZfrzE5EpjdclUy7gGTkC0OsTpIYojLENUN3YDRExgMa3Soks.QuJRXbBQa1ujdLhIp4w1YDyjO2RSIpoDJ6UCp4YTbnzSS23qUdiS6Y3ODBzNy.QnCUS003KEGmDZPNlg4IxD90QKq2YDPBWkS02aKIKL7YXTERCP0OFIZxjNcBK.QGiI8qjtlaCxqwuAt7YajMyRNyxkRwgjtsdUM8QHDgQ9O21W6gwDMzAeR6Ybf.QCVFPgsEogajd0lUv7QPfun0O0yWBxsD7TVIs446ajiRNaJEJtqkNVmAmEzNW.QjdDNeTKRnOlBx8gD8SJEkKRXNjQ5gSjtF2Is5oerPo0O2XriwcDcklCmzYXT.QOF4kmjN8dGkKRHfHR5gYD9KFGp1IbnFhBO2Q0QYxD8VaQT6Y?YFGkO0IRI8i.QUJoEvjd7ACmGZbrzCrFpktCZGkiBR0v0RQOK2Y3MlwKSw3q6QOI8Y7WkADO0.QjtNyUxJRThFSxcYDakNIo44eNjzDPwPzQciDMtVCwJZbrvFZ5kk9VaCqJFPy.QDdjhey5YXfsgBJy2YRJ0QGJR0z3KQWM8YXlJ06R0PVBEGE1YDZIVkO2SYQOx.QEDZfrpTgggjJd_Ko4Yfrr3FPwU1Rtuk9VuMBY0S2rEiAjU74eXHSZOWzGhgW.QVKsRrD4DFCiJZblQnhRtiNMlgE9SlIHk7NW2YCSrEdlaEBiBN2VqhEvD9lCC.Qhh7O20mKgcjo0ECi3YXlxB5MwPVoJxDL8REI4YDbpiCPo25Btgk9UaCkjqNY.Qkt8pQBxwMyXop0iDdNGKmGZjMDRa1eDtsEex5YzEBxEPuqTIIsj9sIEF8QPZ.QXZqoYDNZEiz7ATVkwYR0QmAQWs7YPjuj9O2iAQ4sDddNK17oOdAyKOe1lawg.QRLRXnLwItaDdEKIF0ATVJ1kO0JCIUaDGyEKNJZbpRVS1ijtiAKK3QTTgR5N0.QDt9JeT6IDZmAaN0XbSEpjNlJYT7IiOEWET21pJgYT6wdHhzSOaNGyNvjd8ME.QjNrAGtJZbhuRjWxjdsVEJ3Y2YF1LS2xDZocwIR?MiAxwsktN_OnFTO2tkwca.QkttSnBxBR20GBEEDLZftw1ZFpjd0BQt3I7aDDCO2WK7kWjdViGkLZfjulRte.QD9DdKHFZTnSRoceDN6ACt3QbVgxhS2uiIEKGFRbhGy4wckdstCkiaN2vFSBr.QmARRvjtiIMu6wSjgm7N2WJYckD90MKmzgWnyA6N2LFQYmkdVGJJXFPsyWRQt.QG0oabBBSOmRWRtoDstKQP7QDRHWcO2HD4kej8UuQP7YLjnCCT22aJUWNHZfp.Q3VJYUs4IahAY8OmWC4FvD7MCDv6AbnpC1O2XaJBpjMFdCjKZbnQ1Bxuj90NE.Ql2bOwIBYxajlKASv7omQBzqN225Dtaj8lIGL2Q3Ehx8O2TXLQmEN9VEjisS2.QW5pMrjctIcT8gKLhxELk0wIO0GigYgjsMSUQ7YzEBDCPmkhgZxj81uKx5QCd.QMFJ1ejdiEKpFZbrRXLKtj91NQuIZTZiQoUvDYsZMJGZbNig4gaEdDNECU6N2.QyDQJrjtTRCFFR?IBAxVvk9MuAEDqO2zmZFpk9E2OuI1O2VEQJvjstMcSMZbn.QlFZLfnhwZxj87EILJZfr05qexDqjRgx5QDfjRUOy3Gh1ijd1FCp6w2Ugw7Oa.Q2KNMKiJDlUk9jREDiJNe0zIgkk9UREEW7R2tCRUWR84iMFF8S2Q3iEEElQHd.Qgg9OwW6jowjdbJUTMZTPlgB1kj38tGE4YDfBxzOwWHSMmD90BEjzQfnJTzOs.QvlJIIFKZHhngaavkNDZIhR6N0PFSQiDaliGm4IfnhRROsJEQgsj9VCLP4Ier.QXLMskj8lmED8YbjIDcO224IYQCJZIODtFuILLZbrtT5wiDNdOYw4YXhgCUS2.QK6A3UJzqR2X6kMIF8oebpBJS0PniEOp1YXpJz8O0vzg4wjsl2Iq7YXpQRrO0.Qr4ET2PWysiTLZPLBggQvDtkEOL4wGfDi6NctVSMOD9kdEmJZfjwgR9kDo9QS.Qly5S2sSAcQL2wGNDItO0yHIgSktjlIhhBR0w2xIUt4AnQHiRS2VpAMIo0ATh.QjNsMIo2gZdjTjS2WaDhSK5wKHhFzS0VqMEGF7IGZhDyN0WZYUUjM7QKQ5IbZ.QBB5MySIYskk9lKAjD8O20FhsajathQq3Q2IBhJOiqTIQqE9M_CCDiOypjYFt.QM0pavDtdNUzKZ3OjgBlUjZECGR5YTfEhsS2WoLEgS7I?ckgAO0VGiNrkNsIA.Qkd1lQlTSJsODyS22JzUWM4YvODjyNgWZU4wD8yISM7YbjERpR2vTBEYvIZft.QENd_AE0yOuRB4YxD9VKYSqI3At4QaIji7O2yTAGtjM8Jau3QbnIxJO22K7wu.QgRJN2yYSoWkdEZAjSiNyoCZckj38VQOLZbXGxoskjcbZUL2QXlPTiNuXblFr.Qw6AXnkxRNmXZcYOjtFOWu3wSNkUDS2VaE_gU7QepQyjOcqEKkWDtrNGG3IfI.QSrIvSB6YPdEVLK2jgiNw0UB1ojtV2OJKZXLigocqD68xYxLZHdKxCGnjdCBG.QW55AlEtE2YhT7NgwkxsajdlVIG2I3QiAaN03FwZxjdNyCM7YLdJ0DS0OVAIG.QzIbBxDN1RCN8wGZJ16S2VERMi27YzWHkiR2xjJEEFKZXpTyKKnk90pICTKO2.QtzA5ojLdNGULZfluUgUSk9N_UGo9OqzTIQKk9TdAhj6N0wWZ1ukdlCfjFbOs.QSXT9ujbzUOq1gtCADDT0WYKMIG1IOZBW7S2PEZYSS6QXbL1LS02iIEKmFZPj.QDt7UcyLZfjsRY1ijadCEI5Y?coQCS2XqbcmWMZfrGS5gcjNNmS07IDZixBNw.QEzISdpQiS2XbNFGKIZ?aBQQsmjddRI1LRXfoTQYxDrrMYt5YXbDyyN2WIIBx.QwLRLJjAxookNd2WCFjS2OWhMOJGZfbGwggaDNqEOL7QrKgTzNyEBQgsDNVmG.QK44KFhUbOqXISIpD7VGMI1Qbhm2jO21Ji0kDdEWElzQTZECsO21RIRtjdzIM.QQkAgSq1InQCFtOcXbo0cjFdeCk0ITdqwBPcUIASxDt6AIpLZ?aHyiBnj90JG.Qk9zZEDCzR032JYQsLZfXGgLOpjNNCDFIZ?WBQItkDdkAGE3QbbgxqKsSjAS2.QjrTdcS8AHZkgqS2v1RQMOMZXnx1qBjk9MdKCzxO0HBwgWDp0NCNJZvQmh4oY.Qki5S214jdQUMZfnvRQQmj3FGez7QffKjyO0yYKwcjcCFES7YXnvwAN232RBt.Qkt9QCQqFP23JYAnjtJAIs6Q?cLizOq10hkkjdliaUMZrQnRwwmDoDFEq2oOd) (by decide +kernel)
theorem p9107:∀ m:ℕ,9107 ≤ m→m<9607→Good m:=
 sound_run 500 9107 (dec `Qv4YXfqixNysAISvDVqEKMHRbnSAZ1uDdNmEqH.QjdlCLN4YzOhDCP21VRYkDsVCEL5QLfrRxO00lYomE9ENADmDOuphIpkj9pQC.QXK0FGR8IfViAxS0rRAMQS6Y3MgTyJ2sV5O2V57wajGtFEO74eEhVzOyRiwcx.QkdMRCjkCS22qJUOL8QXbs0iOaQCoavjtThCq7w6UlR7O2tEY5gkd8tCl0LS2.QjjaNyMFaAljdbEGLGZfbmgoYcDtJAMO8QHhkRFT0WHBEEK2QPdlDCPymyIAx.QI1yS22p0VUR6ITZC0iOgLyIpij99MWMIZDNExRtaDqrICCCZXjLDUOrE9SEA.QADSNWLDBBpk9MuIC06NsWno5iENiMAjiiR2wXawmW84FTHisO2wCxosk98VI.QQGpUvk81iOhS8S2REBYWP8Y3IDjqNuS2Z8oDsKAEIHZfpTzKOtDt0FOu6YbI.QkN9dCljaOmRIQYij9lKgT7QPfBBhR0UlIkWQ6YblKxFP2Wp48uj6tuMtKZfl.QTLZXpR4Y1mDdjACLGZvSkgg0sjtlNCCEZXlNRQgcDN1QYx7QXVniJN2W4Ixc.QBgZWvjdE_IvIZvSoQQQojdVNWV8AftGiBR0qTREKs7YHJBzkO2KUJcojNVCe.QhUzR231IQWOMZbrxU5cxENtVGCSDO22pJ4kj9sMGy64GPGxKS2XaUVSTMRHJ.QD9TNMJ6QTlqiiR23pEMKG7YzKiAMO21JYQxjlLdCp5wGVA5sS23TRQMt6Y?E.QyELKpjIUEaSKZ3SlRQYYj9VAWt6Y5QkQ9OwVqL0iDtESQK6YXFgixO0LVi5s.QkNtMAp2bOkPUIUgkNtVCkDCPw13wsiDVlpOR5YDTGh0OuRzw8gjt1tURLZbn.Qjt6MMO5YLbq1jS21pEeYuIJbrJRApWktdFAix7S2yYSEIG0waEgihOqNjI0e.Qkd9VCBSyOw1YKcWDdF_Il3YfVlxiN2uRw4wk91_SBixS0OyQEOxLZftCQgwa.Qz6gSfm3sO0QDgZxD9LVMK4YXLERqR2SHDQSs7gJjGjyR0FiAYgVLZLHCA5kk.QjtkEcV7QrGhgwN0PFwArDYhAGS7YXVGTkO2WqkRtE90RACksOu0Wowmjd6UC.QVLZbZJz48ikdF_cMp9S2QjAYQz6gVVjhyO2TXpJnD7MZMU74ePGHUOk3q0gs.QC20OWVKbYgkNF_MR5FP2qES9ijdbIOw4geZrjFT2WqMigRKZvOGCSxcjtFuW.QBgwcmjt9RMX8Y2YJRxQ2xVJEEK8YbTCC6NsOG6Bpj3UBm0LZTnQ3w8ikdhMC.QKCQwwD1EqEP6IXjizqR0GiIIKr3YXnAjCS21SAYeSLRXVpBpYQjJZEEoFZnI.QPXrexj4KZkU8YHdLTaN0X1IErD91QEkoAaKN8YLPFlFT22q0NWP4IXpOSyO2.QlEUOqXJjgkEt7QEplLK0IBDOex1pJtEd0lEG1LKklASO2VaIUQD3VWSKGZPl.QBwq5kDY6EUM4IXXpSSRyPWJwcQ5YXbnA7OspRIYqENbZGhRJS2WX7EIF0YLR.QJkELwVnRS2WFKcYxJRnIjgIBlkNzIAC1TS2JRAQo2LZfnRShFpj8FCMKGZPV.QT2BFrE9deGE1KOe2XJYkkNVuAik0O0JkpgkD81iEw7YLPFFUS21JUtYu6YFV.QDt9ECEDZXjwwpZxjpZEGJ2YXVngwMyzFwcsDbzMEoJZLHBQyBljtrEewLZXp.QTIgwcjLktYN6A?WHjyN00GIMWD9MuUt5YTfgjaNe1TwFnjc0dEIFZrOFgR5u.QEjcO2LFYxoj21RSK8QbnlwzO2M1hcaj9VOUz7Q?GhxhS2wFBgYw7YbrGyyN0.Qj9tOkULRbICQgNpk9KdIn1LO22nyRxDqcIIL4AXfDxpO2yY4wsDNTEUV8YXh.Qjj9O03aasaj9KhUt7QPPjgCO21nooWktEFAnkaR2XaMEgR7QejDyCO2UCY1k.QtIZLjLQApYiscRrD99AKH2YPTo08S22XhQYt5wGZhwJOy2qBFnjtVZGT8ADL.QPmYxgDMVCh2LZPbHgIpokNaEABBFPqqBgkoDdhIERKZLZnSgUMjrlmIJqAPB.QjpEZQu4o2IBUbO2XITQik91WbH1yO2oAQggjqqMUrHZbpw04NvkdNWEBBrO2.QoW9O2Q0hUMkN9IAlVDS2WJrAlU7YLJii5O20Ihooj7VqWw5YHVDixOuRWYcW.QlQY0ijtVWEsGZXlJ0KSxktllCqGkOiyHKkajcVWaV7IfhLhhO2Rm5wqktVCX.Qw1QMWkttGfE0COyLUwoujbbJCPIZPdGxbavj70dKx6YbZkCyR2Vab0g0KZTT.Q3G70uD8VSiSMZTlsTgUYktdCFjDbS0skpwmV7YDXKDaS2TpK0eQ54djMETOk.QNLZXhpTDOrk9bZAjjaN2UopsaDsCJCt7QftITqO21hISxj4UAYN3YXXgmDP2.QQUiNsUFB1ek9KZCHmjO2XYbBjEtdhCDDqO21l4ogkdd2YG1SO0HTRYQjtDRO.QDNcpOp6oBbIy5N2VlJYWD9cdQJ1QfrP0qR23hAESu3ATfESxR0XjIEcU7Yfp.QjHdOeR8A_Wpx5O03I70mD9sAGk7oaVE1KS23ZZIQK5I?YA58OqynDFviNrEe.QDiBP2sRogakNVqIK3DOmQ2KQtj98UGO7AKJgRBLujQ5S22GDMOpJRvUFgp9s.QE9d_MCSBN22azoaj91Fk27guSA1FPcjA4ExD9sRQMKZXjDQQsYj9lCSw5ATn.QjSyNu1VJRxjN9ZMM74alCT7S0TRAIIq5YDVpRhS2RIboeS84GZEDCPyTmSci.QtXUO2SCIskDIkFcS6IDTAW7N2xSYBnD89lEO4YvSFBBNcQzI5ejcVAEk5YbN.QktNuQCHsOyGSIIpjYlNYP7ASnOxBNoXGIwwDdsNIP5QrKjTrO2QEBNxk9tSf.Qy35smjdFmOu64SPAnFP2wGi4mj6FuGs3Y7YhyJS2yzIYQP5oJhA1KO2RSgUi.QHSRN0TkZ8mDqlODk2AbKCySS0NGREKL7YvIDVEPoNmqZvjZN_EN5oapgSjO2.QkS6N0HBgexE97UICiyR2XICMKnGRzQGgY4iDtlKOIFZfTGAh1uD9zAEp1YTd.QSHTpcRMZTLjgpRxj9NSI27QbpMjiN2UIiUUjJdeQx5I?aizCP2XZDKnkNF6A.QR6YzWgxROwW2oYgj9kpGnJZXpxVwsYD9UKIJ4YzUm1rS0uCJIIJ3YbTDByS2.QVK6gmjrkhILMZffBQB5ok91SnD0iO2mAIIukN0pCnH0KqJR5NyyBYkcDMEda.QEdLVAlmcO23jocukNV6G06FP2O1YoWkttqCHnFT2NkAMax5oqSHDyJkzEEP2.QCC6N2XnhomDMdCFDkQ?SNMZfpvlCGnkdDVCCqFP2V6RWvDtFSWvIZfltABla.QDkFPyV6qcmjt7IEI7IyKhS8S2piAUOpGZXhPVa5kjcspOMIZflRSgYsENaEA.QWKkUQDMVSIL3QfGggsS2PFZEQv5ATbFC8S2tSAQWu4YXbLlzOyOWZUakN6MA.QjF1BCDGZfnSEp4kjN6AQJIZXnRwwokjMVFCP6YxUmwoQ0qiAEGw5oKNCjcOy) (by decide +kernel)
theorem p9607:∀ m:ℕ,9607 ≤ m→m<10107→Good m:=
 sound_run 500 9607 (dec `QAWjS2XL9FIO5ITjBxoM2vEg0i.QiUbS036jNImDZfrRIxFxktV_KnFLS22oKJIG0YbbpySO2225EnDtNWCE24en.Qv6YXdri5N2tlZUgD3tOKqHRfMEQxomj8cIcx6YLfFG9O2XL5gWjdsdGp6YzO.QJ2kO236TYajd7MCm7YjKkAxQ0rCJYOIGZfrvW0exkddKhIWcO0lAo4qjt8Ea.QP7FPqVEYSrkt8lEmjqN2wFaQqjtrpKvJZ7QCgYIvENbhKGF0S2Xqkhc27QXX.Qk91WfIJ1OiVacwuiLDlaktEZEFFrN2OFQMmj9QECiHRzSGBpYcjsjMCC2QLh.QVLRLTBgZ9gD6jICC7QfNiVLOqyDYUkjtCdW0KZbnDggsckt01AomEPuWBo8i.QNkhgYENdCdJ1CS20Zs1gzLZXlQHS5ejdNqOwqwOdH1Y?YD1DO2SUYomDddWE.QE9KZKDUSR0XYAIgy5Q7ODj6NyvFYAlDdSEMH7YHPgE7OYU4w8uktjdAihLOy.Q3pBEGJ6AbnBUcOyWK4kwktV2QkScS23qJcQp3YXdN3bS201AEGzLZLdrkYYk.QEBy9iktlpKwJFP00W6kWkN1xAkULO2TioQtjtaEKqKZ7aMzosgkN7MCEEkS0.QR4KpkD9kNE0KZLjnAB5ekNFdChRZOYWKo8sktMRCkiCOe0ZrccDdjpMOIRrS.QktMmKokqN2vj4NtjtkNKG1QbFhD6N2RYRYmE9SdEJW9OyV4oIxE9MqCCmzOm.QkDcO2REYkiDVSAIr7QPVjm8S0sEywiy6QSdHTTO03IwBnkN9tKPY9OkVawgW.QoiCKpDrUACG2wBTlxRR0WZEFQv7QbTigJOeLyAtgkt01CoVcS2u2yMSM4YHR.QEtlyEK3LOwrUosojMMNCE1AjCAxxO2WZhUtjdsBewLZnGBQBtgj91_GkFR3S.QXX4gskNUZCHEkO225p5ijtUZIl1gZEACiOuy35gYj7NCSQ7QDfKxDO0y4hWx.Qjd6EMu3Ibhsh9OuX2ZwqEtzQChmsS0oCZgSq1ICPkI9S22aCIn17gKjsE8O0.QoErNmtCooYktEqCOJFP0R1IgYjdNyWt6IDdFzJR2WmSEIG2YTfOhBNsTZBtw.QRITYSjt1AiyJZ3ODRYYmD97IOL5o9SDx5NwyWo9iENzEAkXUO0rkx0gEtyMA.QCn8Oq3jwgsD2UeKq3QfrvBBT22KFNWt6IvMjADT2sjAwiW8wBfEBCLy1DpO2.QjNtBEp5YXJBCCS2NVBEIl2Iabi2jO0NGCKtDmFOGl1QDPlWsOu2FA1sk81WG.QEdV6CiR5Q2SHz8kW8APlgAiS2VJMYQT7YeblwFT2U1QQS17QHfGxJN20FJMt.Q3z4gciNLBtDpjFIu6Y?aJj8Oq3kIRxE9rxABhBR0VkIEEkyQ7WIiCO0145Yx.QD9NOYu6AbbDhRR2XZAMOrHZnQmRQ9mjNzMMT6YPhGmbS2lhIISK6YvUmwINa.QrzAYaT6ILZhwgM0QkJKxkdl_YGY0O0UmJcxkN85SqVsS2TWhom1LZfrnxi9s.QU7wCVlmrOs0EiUvDdENCi2I?aslrOw0pogWD5zpCiKRXPjQQ9qEd9QEBxxS0.QkQQtqD9hIEj7YXln3kOiQVyNpjrlmCSMZHbJwqBxk9VEAhziO2DRYUMjcklO.Qq2g1YERJN23azcWkdVVGGkyN2wXJcxj9FeEF4YTZKhaN2VS4sijt9hGtIZDN.QIIFPu1kh5ojdlOLS7YfjmqFT2VpScSv6wdEASpR225AUOx6YflxBbS222CNO.QRmocmjcdJCC4AXhEWzR2XbdMYNMZfpTYg0uDcMVKK8IbrSJ1S2W2CckT8Ybp.QiAKOkPFw8gk90xQvq9Ou0HRMsDttSDH0AXXFD6NswmIQKDrtGZN4ALVDTqNk.Qi4IaHBEDS23qUVkzLZbnwWZWtENUlInlbS0zGDYWM3A3QGG8S22KldcS74Wl.Qqw7S2XmpIrW8YeKhR5Q2X6UmcP4gCRAS8OW3noomDc7IIOIZfnPnqRtD9jpC.QDdNGKv5IHhMFUS20ZDtYxLZLjtjDGvDGrESr5gSbrzFP0yBYcuDW1xEq4oWd.QwIZfdDAxYxjdNmeS6YOlqX0S22qEIGy6IHZhiDPiUHK0cjYLFCrGZft11owo.QBCrN21mRYqjdMdk06Y?UA0EP2XLqoYk9FyWDiJNw0JQEvktM_UhziR2XXaQO.QjdjMcPLZ3YDQRFnj8E6Ow4Y3UD0aO2vygwcjN7MES7YbVpAKNmWDABpkNsVC.QOJFP0JjY0kj2zBm07QDZJE7NwvCJ1ujNbICj5IWpto0S2GyQIOrHRHZmhgYc.Q36icaDdTJawpAGACDZPlrCUavj8sNIoKRfTniYooEtrQCik9O0WpDpuEt7EA.QH1YPbAksO2r0RQrj9EGW2LZ?arkwgaj91acv7YmMjCMO0Wnicmkd9UGK50O0.QiyqJa3oDP0TT4kckt7YChBSS20kRIGG6YTCg0yR2N0BYWw5IjIDRCS2uEaEI.QJlbOi24BBnjctEgyJZbrEQKWxjsM_g1LZXnSG7NpDdaEKmGRLNBQwEnEtdZI.Qt3YDRDCMS2uTAYYR6YLHBBhO2uDwcgkt1REBSBR2LiAsYPIZflMRYQikNcpA.QS4zQaTMZfnPSJOxj7rRWwKR?KjQYwuDNVCStHRPhHgggcEttGdikTS2IjAMW.QrBBT2W0AQSyJZXbER4oujdEGGIHZ7UEQo8oD9SBGIGZ7SHBJOpk9tSBkCbS2.Q1pzYOM5QHHgBUS2TI6ksX8oSLBRRR0L0IEIK6AfHhVbO03a5Ajj9bdW06YTb.QGJ1OqSIbFnkdNSEBzJR2SUAMKtKZXZFQwcQkNzQCBzTS2XGZEGo7YapRhCS2.Qj9MyEG2wNdFyCO2XLi8mkttGNFE7N03ERQxk9VCTJnFPwN0ZJpjG1IKH3QTf.QNW1Om0E5ksDtEeGqmQHdH1APdKCkS2OFCMYNHZTluRJpqkdVJABxxN2WKbQY.QENdJAH0aO0uDI4wDMUVCCzYHLjgbOyPmgwwj9duEN8Y7WHUzS2TYBYWw4YTl.QgyCPYKDJMpkd6UCCl8S2QSAUMIowKDm7oyGAl8OuTZKMQk9UiMR5sOyPUoku.QjNtdKw6Y3QnxSO03WKMWDt9BII4YftunkO0mhgwqENtQGokDS0O1JgSN8o2Q.QCBqO2WJk5qj7jJUs5QTRmBxIwwzLS0TmK1gVMRrKCABOrjbDVUNLZPjMwi1i.Qj7KREm5YbrtBbO01zgYkCVMwuE99NACGMS0w2yMWvIZLVoQYUSj6lECP7Y?I.QjntOIJKZbrxngYkkNNaIwoFPwU25wsD9tyayKZ?QHQwkUkdjVEEEjO2OTZ5q.QiybO2y3gNxk9zRAyZ9OwUzY9uDNdGQK5AXIBWUS23KMVMO4wBZgEzN23ERwc.QFzAfnSykO0P3oYgj5M2CK3IahoVjS0OVasYt54yOhAjOULCYQWjtsZMq7YLT.QTLZXpIRgYYjN9xKQ5IXpFY1S23qMVa06QrIA1rS03lSEGo14lGgEzS2SlAEE.QtHZXZBQYwqjt1NMH4A7SEBJR2WZ8Yav5gCVjARS0sliMMLGZDNDQxFpjVldM.QDNVKCj3YTDggwO23KScWktMCfmDSR2SoCEn0LRPHiwAKtE916WiBSS2y2KUM) (by decide +kernel)
theorem p10107:∀ m:ℕ,10107 ≤ m→m<10607→Good m:=
 sound_run 500 10107 (dec `QP6wejQV1O0wWIQek9kpEhiCOuV57FxjdqQawKRTjqiYUg.QDW1OcPXKJtjbUFEULRjIDxJ1ojt0lOsJRHdoSYsejd9pYSLZPNBgwskD7iAY.QwZFPyVoQWvj8FCYP8YPhNiLS02qyESK2APdME7R21JcsYuJRrKBwZxokdlWC.QktkIABS7J0vTKO0yyoVvjFtRKrJZXjvRJ1mjtyECE8IjOixyN23SQJnk9tON.QKIRXNCw4sejNLBMO8Iftn06O2T0QWxjtyQcRKZTnP0g5wjNdFInLRfpvUQMU.QJHZXNFRYBjD9FWOr3YzKhlEPm3aiYOkN01AkWcO2uGKQUkdd_GJmFT2RRAYO.QokCT2W6KsYU8Y?cAk6OYW6pAjj99QKJKRrQFS4sYjt9hQ1LZ3WmxJ1gjs9AQ.QC9xEkDMVJCC7ITJAD0OsjAIMIE91WjmDyKqw0oR0WDRUOJLZHRFSqBnkNMdA.Q0Vq5sDbjVQNLR?UGQqZxkdN6OnFrR2PSAIQsGZfjuwaSxDN6YSKHRbftULWv.QxUYWvk9ViMjmLO0vFokejtUhC274pIAiKO2WaocuDGjMMM8QTlGU0KkrQJOi.QhizOuVSQItjdzQgS6QbjiiBS2WoCYUN5Y7Ihw6OwvzY5sjt0ICR84ZrSSaO2.QjN9YKQLRXnERgMxD1d_WV7gWZrTCOi1SoFtj91mIFIRHdJQA5ujqVECL64aZ.QLUoavDb8EOoLZbpN2yRvjdhIeTKRvOGygUMkNdCfhyiR2LiIQOoIZXpzBTav.Qp2AXnCRTOizS4QxEd85IixhR2XLSESq2omOgVEPi0RggUD2sESv5QbjlD1Ok.QHjaNWRIa1oj9zFQK5QPHAzCT2XmZEmV8YffETiSy2XBYQp5wRlKUTS2U5DNK.QR8YPTgUTS0WKLFEEzYHhG0yOy0TwNtDtdeKQqYbLn4I7GBkzS2X5AYUu6ALX.QKRoAvkcjdKpm7R2WqMEGnGZDPCASxik91SJMY8O2zm4gUEdjhKii5Q2X7BUO.QK54GRk4ET0PVRYSq2YTZlR9O2RIA9kDNUVCF7YHPEELS0V1BkWu4YXnRVFP2.QOIZPNCQAxeE9FmEHl7S2OlAUay5YfhPSTO0X0Z1mDFJAcS8QTnngwS2X5TgS.QDMiICHJZfREApgwD9ZAKv5w2Sg1DPwtFyNvCmNVvjdyUGN8gdpOm9S2zHKoY.QoSLO2SIKUsD4NWYN7Iahtz6R20GBUQTMRbjwlBexDckAKz7YHbByxN0UG5so.QRoh0qD6FOCv5QjEBCjKsNSQM2zRAJxj9bJCE2QXPEi9O2OFBtaDqNNMM6gyU.QNWg9ik9F_Ahh0O0TBwcaj7VOOP8YPdmQhS0K0QccwIZTVEgxFnktCFAiDKO0.QF5kO2MUgwoDt1EMR5wKZnQ5N0zEoQtjqSAIq4AKbrAjO2PCIgkENFFAH0iOs.QjNMZKJLZvUHS5kUD9N_Ey5Y?KA1qOutkR5wk9N2SKH0OyPCQ1cDc1JIF2oeX.QVqBpgE9rdAJF7R21pcZYQ8YfZgBzN20XiIvDqFZaTswdHC2QfVk10O0UGIcY.QEdbRAjk6OiVXhNvj9ERQR5wWIjUDS23pURYQ6Iblti6N0PWQYiEd8lKGUCO2.QmwSO2Wpj5wk985GjyJNu1Yq0oj3dpCt7QHbmlTOy02KcakttSdhzKO2KRg9i.QR7QSVG3EPgK0QQgjlCBCnHZ7WJkI1kjM9AGt3ASlNBBN2ymaFxjtrACM74Kj.QE98MEjiRS2XKzkWN4ALdEzxR00mikYPKZfpSWYYvjdEBEv6Y2Ggi7S2XZMxg.QSLZ7YHSokgkt11YiTLOqL0xwgj9zlIS8YnQASJN0UV6wakddqAokDO2VUg0m.QPmY5ejJcRQQ5I7KhRBPk0ZgkcEt6EAoI1S2XITIgTqI7Yw74ebI3jS2XbFJS.QTJikcjtl6Ur2YfMgihN0WHjUWC7BQUDZbJeyrAGTRJZfr0kpJnkdNVGBhbO2.QtHRXfkRggYk9F2Alm0S2KjAsYQJRnKkQQgikt85WIo0S20EBIMI5YfGigQNk.QMJZfZJzosmEtE6SkHcO2zHDexk9jEAo0yN0RnocejMVhWs2YbLgm8S2S2qMU.QjrtxCF7YPTh08O2ISoYSEtMiMBx4OsVKS9qjtLZON3QfZnQEPwQTpUtDrcAU.QxkpYiDMUBQL5QbdgkTO21jQtij81iQR8gCHgSLS2JDBElT8IXppiEP0J0QcS.QX5BtYj97QU0LJfnSTYsoktteMBVDPwU5J9iEs9ICnGcOsSGw4wk9NqImDaNg.QV8QzGhEsS2ozAEOs5I?YJ4sO0ITogkDdhMIQ5w1MBjyR0WqBIOv54adggQO2.QuUTOuTDRQYktkdIFDSR2QnIEKXMRLjMjYsaD9TNIvrg_aF7YLNDz6R22qk5k.QjnthEl7QftL0jS2T4LUMJ2QHdE40OiX0QOtjKtZSu7YbngzqS2JiI0ey7Aft.Qk1FT0J0BUSr34OjJzBNw1howajd6MOtHRbTIQKKpDNNZWt7YfdmnkO21Dgko.Qw5ICTGJFP0qjwwik8KNAFmkO2XKzkoCGswwjI01Gn5IblLx4Q2XLDIMn5YDP.QkmcS204pEImERPjMA5NrE9CFAN58S2XpIMON4YXJjQCL0lxLOsXCwocjqhAS.QwTJVvk9CdAsGsOsQlZ1ik9F_aGlLO2S1g4oD8jVMP4QLZDSxQ23WC0mV8YLL.QDcMBeQ74OjBqFPwRlQ5gkdlySFTSN2t1QYgjrtVQMJRPfCg5kgktFOAkn9O2.QjHFJCFDRPjlhYQaD9bFOrIZHNjA54gDd8FML7Q7QEX0S22ny0cWMZbLCwINx.QDMFRIvLZPjJgDSxkdcpCix6NwqURQwDtcpKrGR7YHygcQkdrMAqosO2S0JUM.Qnz6S224BsaR5Y?OkT6O2VFoMvDdrMYw7oOXHR5Mot1w8gjtTAIsIZjKBgwAt.Q26BRrjqstKU8YXpnhpOoGSI9gk9N_GK2DT2X5AIKMI5aZpi6FrDMbdK17Ibh.Q17QvSkFtOWP24Bpk8ThCEUyNc2IrBlDdMFEJGZbfGRQ8gibzArEdtVACyaO2.QSF50gDtN2GzLZfpPmw4mjNVqQMLZLPCgq5sj8TROo4o_aghZNyKjA9qj8zEU.QDq1hCq7YXlPyDPYWWgcxDbtIaT8Iapmg6R2V4bhYNIZTnHxoYakN8FAoFrNm.QzziO2xnLQMEttNClTzOsKEw9uD9rhQx7YTjFC7OwTZs9ujUlWKHLRjGBghNv.Q3XDpeDtjhEIGZfnpSxoWjd8pgT6Y3SihiS0X6pEEGFRXhEh6NtkttqEJ1qJ0.Qy6AbnnyxN2xlhUtEN0pElT7Og3KM8uD81CbR7YbXDU6O21SIook98VGq28Ou.QD90BCC5QKhiF7JuU5ANyyEi0wj6ZEKx7ILJBlDT0PkRkewKZbbsSTWvjMkNc.Qi6YbjEBKR2pDJEex7AHZIxIR0ViIUMM8gOfnDDO2V6Tokjd1BIqKZPfog50k.QiQiR23qkpYu3YPjoUEP20Bo5sk9xEACEzN2T0ZVvj88ICRMZftSnYBjDcLRC.QDmduCFLRzIDRStaEN6YAGVUOiXyIkiDYbpMx7ISbmhpNyUZK5gjd6UOo2IbT) (by decide +kernel)
theorem p10607:∀ m:ℕ,10607 ≤ m→m<11107→Good m:=
 sound_run 500 10607 (dec `QKH0S0TGCwo274tUgUsOyUpxcYDtt2EoIRfdNFa5wDKMZCo1Y?WEHFD.QmQpBpE9NuGEDKN2L1w4gkddFAEDiJa1AtS03DBMKG04yKgAhNiT1xBjk995Q.QXaZsmkNdCDj3FT0TJcEKU8YvKiBpMSojoweDddEMKKRzWBAiJrjtyEGFKZbh.Qs1AMQtIZTnvTYcWj81mSq4wmMD1iS21EBIKGGZfrtRoArjstGJr3AWnSiRO2.QDddyMr2oOZniaOw3JKAjEdUVCFjqN0zGD5okdlVAETKOsTYrcWEdMdCCSJR2.QDNTJWMLRzUIiBxaktLhChFtS2XKZUUt6IrOFCyN2oBYockd0VEDiyNwW3aoe.QjtLNIyLZbpNxZStE91xEk0yR23ZyEEDMZflJEKtajkUJKw6AqQmgoM21ph0w.QhRZO2NBoEtkdlyMJ1kS0vSAUWNMZTHBAx4kkt01UjSqS02pjQOsJZTPjApYg.QjczIM17A3QigwN03WiaxjchIQQ6I6QAiEP2w2QAxjc6MUsIRDNFw6Jvkdd_E.QC9pMqktteECV0SuSnyEYtJZTlvRwgUjdlKPuKBfnrTxgcDqkFIGEZ3YFABxa.Qm4sOyWIpcik9LRCE1sS2UJKMKK2QelMXUO23CIMWjdNJKK3ALdCTbOm15Zco.QMzJKrjtKRMwJZTlP3ZJnEtdeCCyhR2UGJIKn0QDRDkiN0w3Q5ojd8RIq4YbT.Qqk5kWDddRGRLZfhJQ48kjddmQM3oSRlRTS0UY74g0LZXIBAKWtDrsQUuLRTf.QvLZbhNSxcmkNd_QoFLS02TREGO8waLgV7O0J0xAtEdyQEnUzR2O0JsYwJZXh.QyLZbpTJiFpEtd_CEUaN2znRJtjZcZMo7AnOC1qO2xVgcWkdd2IHHUSw0zIMQ.QkNVmIr6FPuVmxkgjt0AiU8YKTGB7NaVKxkWjdDBSv5gSTlmrOyQmJIrjNZAU.QVZr8sjq0FWN3IzMiyCPexCJ8iEt8RGIVLO23KkUoDdNhMt742WlQ7O2zj4ws.QhhqN2yGLIYjcVqQMLJfrpBR5kk9sREjjaRgNGRgYOKRXNiwgIvk9CZIFjqNw.Qyj4EnDZdOUs44KTAzqOo2T4cxjc0FIm1QTdqXsS2MiAQOoHZfpNWRBpEtE6E.QDdqQWPMBXltDBtgkN8NCmEbOysFhWvEctVCpVEPuz0RQwj71lGK5QvKkBcO2.QXa7gaQJRbniQ40qjmMRiyJZfpzXo9wD1rtOo7YfrnFzS0UmKQOIGZXbDgh5g.QSHQsqkNkpAhBqS2ykZcSR7IbnSiiN0PX4wikt1xUFmDS02DBocP6AadsAqR2.QLkpMSRJZLRCwgkYkdVCXIm7R0tRAUQJ5IfprD0Oc2AIwmDpaASN8YXZqQ6Oy.QjbVNURMZPjlRwgWkttOZm2zSy3YakUM8YfrsAyNwzWpgUD8UeKJ2IbPgwbS0.Qt48OmoBoQtktViEDz5Os0DIkgD9DBIG3YXhlVDT0RiAEGM5IzUAhpNqUJaAp.QCCcO0RIiUSDddBSNJRfpvggoYj9sxOULZvSnxq5uEtdKNhCaN2yFYYqkN0lI.QXLCIav7IDdlAqN2v1YYsjbDNWR7Y?YrC0S22VKcQK64ySEhJN0x358oktlGf.QN7QOlxRSR0X5pEEE0Y3OmipNswVi1mj9rFCj5Y9clU9O0PCwNtk9zUGDC9S2.QEdVmOiSzOmPDBSrjUEmCO7YDFAWrO02X5IvjcbNUrnQbLK5YanhyZR21ZMMW.Qy3S4mj5dGKI7YzUin9Ogx2QRvD9cdQP7I?WIRCP0ynpUvDdVaILMZPfmiAex.QMj4gckNNuGsG9S2WWJIIG4waNBqFPqOmJQMj9VAINHZbdjwbavkNyUGlE7O2.QN8A3MDDKN2zGC5iEdjNCBDrN015iBrDadaWx5QbZCxyR220RQMN4g_YJXsO2.QQVpsaEt1JAE3DP2MERMrDt9lCmFJvUIRg9qjdtFEK6wOfFRZO235B5mDttpQ.QJmrO015a5gktURAG1LOYX3ZQojtThgR8IfPACFP0RojYgktCZEMocKyWT4O2.QQ3IQwkt9lAQpFP014DWtk9UZGiW8S0RTBIQqoQjGm1ILNjUFPqz2gWtk9liG.QDMNyUPLZzIDhItqk91WNEVFPqWkg1mD90BMR6YObhTkO0TIgkWkslVAsmTO2.Qw4gWbLRqOa35D1iktdCBNXUOwMkIcxktsQCBxIR2UIRscw7QflO1CP23hgJr.QByFT0qSAQQR5YXToRyO0204kUj9E2EpHJHdNC5kUjLREo27YXXHaFT0NkIcc.Qj1YXLi4sS0XbdQOQ5Yetv07S0X47EOL3YDfkARR226csYvJZLJDhaxck91VI.QjFMS0SRAcey7YzQhq9OcRIDGpj9cFIuIRbTDR4ocjdhAIp5Y5Yr0rS02a0EE.QDQw0qj9lpKnHRXnnQxFxktFuABBBOuMkQxoDIFZMn5YftyGtOcz0xNvktVZI.Qhy7S0w1AEWMLZbpRSwsiDdlNIFzIzMByyN0V2RFxEdlJAEUyR223AMIvLRDf.QvmS8o27YbppFDS2RIzkWv4gdtTCEP2vWBdxDttJGo5IBXJHtS0zCRMQr7YbE.QD9NKCE1QfpnVLS0PiIYYQ7Y7SlypS0WqUVQv5YNbqByR2XbFKQV7YfGhhZR2.QiN9sakN8lO0q9OyVnQOvk9lCDGU1S21oDEGkyYbrgJ1S214jEEjEZLbrxJpm.Qk91yGiCiR0LUJMKs7YbbgF7O02ooFvk9FWABxAT0SGiMeX8Y7aEYkOcSnqNr.QX8QzGAoET2rECUUs3g1IDBrR2OVKQOK7QLhMDqN0R2Z5gkdrQAtJ1OyERowm.QLlJtiD79hOs4QbrHYUOo2KcFljNFBGE3QXpBCzO2KDJQgENN6IjTqS21JZok.QDrbFaQsQTGQKZfrEQwgwEt11ACTSN2VXAtsE9SZEjiaN2uFxEtksslKJV7N2.QIYsS2xnLIcz7Y3WAU6O0vm4Nrj6LJEl2QfhlACPsxkpkajtVdcSLRHVJRgom.QzWhEEE0YZjF3LO2WqwgmD8FmUs4QDNgxjOovE40wktFyAjyaOwTEQomk9jZA.QjdCNUSKZft1gRtujqd2Uw4IfHhgqN2T2qkkk9tqCsGkS2RVSsqX8IWlDCFT2.QR4hVvktdyIjyFP2LFQxcktdGFDW0O2X1Qsak91KHmmDS21XZQURLZfpzxZ1o.QjMNVKnFZfZCwqJrj86UWw5oOhJhFP2PEZ1mkNd_CllzO235o9gkdFmCtHcOm.QELzUItZ9OgVVR9wD9bRIpJZHdLwo8sEdshCj0iR215pQau3QFZIYUO2Xoxcx.QTqYTju5YWlIaFT2ToIIKp2QHZBiBJ2zYSK0Hw8O2R0g1oDaEGWsHZDfnwA1c.QkNNmQhBpQ2X7kQSuJZvSHjYgkk9MCfH3jO2OmoMtj4rQOK3YPljV7S0xVCwa.QD7UZQpIZHfL0gYSDMbFIK3YPlLkaOW3lhwkktdKHBz6RyyYywiULZftVkwoa.Qkd0lKFaFP2MFIkckNdCHno9O2TkQMKj1VVOUMZDfOTQUuE9dyWCDSNuWZcUO.QIz5N2TB4kuj88tCi1YHdo0yN0vRIJtjtEdeTLR3KiQAJvk9tONhCSO0QCoAr.QD6MKUtLR?KDBBOpjtEqa1LZHhMwwcSCXlhcjbFiYQLZfnPTzRvD9zFEL6Q7S) (by decide +kernel)
theorem p11107:∀ m:ℕ,11107 ≤ m→m<11607→Good m:=
 sound_run 500 11107 (dec `QjtdZUN5A1KgV7B.Q2EiJwW3rS2rjp4gVLZbTFhiFxj9VOq2LZbnIRItsDrtEUz7ILhPRpN22n5Br.QTpDAj0KZbrT0J5uDtcAeSLZfruR4JxDr8dCv5YRHh1LS2XLcMYv6YWZH3FL0.Q260JeTLZThujTWvjb9MElIZXfLEUSxjLV2KK4wuKDSDT20JMpWV7Q?cICrR2.Q27Q3YDC1OUJC4kqD2blGR7QHTiQ9O0OGa1wkttuUOoEP014DKxk91ShI1rS2.QyLZbpQX6FnDX8ECn1Q?WGiaSwVHjkax7QXIjD9Owz1JWvk9tSJK5sS2zIsJn.QtHZftQyQNxj5CVKwJZbpyWR1uj6pEaO4IfpqgoMmXoy0wEdd2OEDKR2XKkZa.QFghNrkttOjCixR2vGKogUMZblKES9mk9FmAn38S2V6ysav4Q?YmB7R2XL9RY.QD8ESKx6YfrOykO225zoWk9sEAiJ1OsSFaaxj9V6Sq6AbjihyS2X7MEEPIZXn.Qih7K2xQCO2x2YAxj99VexqYHbQ5YDbgQpO22IS8mj5sBEG1gGfJzBO2sT5Jp.QvAr5kE9SZIMH0Oc15bcWktaICDWkOyICQcijNZAWS8YfrjD1Oe2BoYckdbJC.QDwyBrDdlRIwKRbRnwTSvE9yMEiSDT03TJgSS6gNlKxYO0rDwBjDdEGEmFRfl.QvIZfpxQYosjsKNO17IdRgB7S2WKUMgyKZfrTmwBlEdVuCJlcS23JUpcXMRbj.QW4bsekNlRAm2bO2mCgokDd0IKw5QDdjwoMgDB4Ink9jNAEDzO2V67gWjbsRW.QE9lNAF3DO0xAgcoDdbpES7IbdMi5Q0WJshSrIZ?MlgYItjt0JCq4YjIgi5N2.QsURoYQ5wZhlDiS2SICUiTKZThtES1sjIVZMNMZfrUZQ5uk8iMEix5Nmzl6ko.Qoyq5mEtyIAP48O2qk4woD7dFkzLZbjwWocWktbVCFHUS2wnTEEFzYbrGCzR2.QzGpkak9tGVBWzO0XZYVxD1kZOrIRLVmC5kujsFFEw7I_cny6S00iAMMqFR7a.QjcDVKq1AbblG9S2uDZMKn5YLVBRDOyXrJApjpVNGN4YPhhT8S2UJTUSqJZfr.Q3ZQYOkNtZEup9Ou2kg0mEd11GmnET0V6TIMn1QHXhSCT0z2pIGIHRXNlg44w.QBQgFvEdd6SDzyS2sEKoYRMZPdGQQ1ejt7MEK4YXbmAFP0TVKNrkdd2KCyCOw.QT4xgWCdMMvktVqCo2TS20pMpaP4QzMkDaSyrTBsaw4QvKhj7R0xzAIIqIJbK.QgyrS0uURQUwIRTjPgBGtEdkREJ4FP02nSFvk9dVEhz7S2VIyEKp3YDTCxBPm.QBQh1qjtiICG3YvIjkiN2QmYowktVKCkTDO0yWq0cktt_SmUUS2TopMtX8w_U.Qq3YHdgEsOwX7IMcjcrAGE3IfjpmDS23KdSk27QDTnkaNyukhUMjcbZGTKZPJ.QuJtOgQUZQiDqEZGRLRbrpABOxEdTJCByyN2WpwcUDd7IEJ6IRhjq9S2VTBIQ.QuLRXflwqJpD9rISq2Y7OGRhR22JMQKSKZ7MER4gWkNFeEjyJOg0mZ0kkddZC.Qp5waKB0DT2TpBkUL3YnEBkCT21iIQOwJZftPxgwcDtt_ILJRDdLELOvDp91Y.QBjaNmRFg4ekNVqMBRRN20GwNtktNCZFzDS0XLkQOM8gSJAkFPSW5AGnjcUFC.QjtREKP8YDLjFkS214bFKp2YKdokqS2VZ05eQ7g2MBRJNyR4rssDMTNIP7IXd.QGFZTlOQQMMk98tCkTTOq3YKUODp1lQL2Afng07S01JDIKm2YzMEzCPk04yEp.QRDZBpjtlFMw4QDdlxRNm23isgDNVEGOMBDPFiYZxDqMCd17wWhDEzS2PFSMI.QzXwcak9tEAGEMS2OzAksX8gSTk0jS01nKAl07oaZAzCOwQjQZxkdEWChRhN2.Q2ECMQJ5AzKDxjO0P1gwok9F2AOqFP0RVKYUEdEVCmVkS00RAESU8QXGCiCOy.QlTLO2vWQtkkdNmOCCaS0LiAMOILZfrNibaxEtrRAiyZNyMFIMQkdktClErS2.QRJZftBAa1ck9llEBxqOcWoyRvj81uIo3YRfDiBS036JEEIFZDZqUosqkN8JA.QVX7ciULZ?Uoy5Blj9tmEE4gFbDD6S2WqK9gxKJvOCQ44wk88EAljLS2qECca.QV4jQKMLZDdNApkwk9NZIBBSOwWpSAjkNtZCpncOu0VS5eEt9UGBhiJ0WJDT0.Q3Isxg27QFHgzkS2MURkiTKZPjL0wwgj9ViCF0g1UjyFPqX4aAxEdtRADSiS0.Q2ZAUYQ7QdbphzSytCZIQJGJbZqwoBxD89ACD1ASRkRzS22oCIIM3g2WAi6S2.QjdiIEE74OfhE1S2XrKJKK8A?GgksO0P1I5mEdEyEFU8O2vjxcQktNVABxaS2.QE9UZKt4FT23JbJGoGZjOCQwoWj9MKSK7IjMizyS22aUInU8QTVDZFP2nC4Bv.QktlVGkqFT0yYTIIX84aTkFtOW3GI8sjt9RIo0YHfk0bS23qEZQqJRfnlAJKv.QDHlVGrJZPPDxI9iDnyAIo0QbjJRSR0wlCgcP4YXXJTLS2UVSEEHHZ7YCAh1q.QU5xcgxKRPfFg4Elk9qMCDU6OunBIWxjtVyUv4QTNCosS0VHJEMRJJfRjQB5s.Qj1Y3SIU7S2TprMWNIRXlmhoApDtEROS6YRZiRzO2nhw9ij9tSDk1QTTilcS0.QsEBQKo3QHZLR1O2W14kcidFROkNNdCFjaS2UJLpYw4IDfLBaNQ15S5wjNNCD.Q1kIkUsIZDXEgYxek91WGC16OyRTY8uEtrtGE0LO2UGCGtDKTlCp6QLNAxoR0.QXbcQQwIRffLTQQoD9NuCG4IvEABDO2wXowmk9MCRDljOgXHYAlEdclAkkaR2.Qk8VSGiR8O2v2hwijtMGKqLZPPlhqaxDddiMu5APXoDkS2pTJUQN5QPjgCDT2.Qs2DS2NjAUaO5IPjOhSO0y4TUuENV6UC0rOoMDpwkjXaIUU8AzWmE7NWRFJFl.QvCRkkkttyCG7FPyzGDFxjJzQCK74_KiTiS2K0Q8iz7InMlgpS03ZSMtX8Qbr.QX8Q6QgTiNqXbbZvD8MeWw4QnIiDyS23K9cWt3wmOFixR22VAMKH2YLTkgCPi.QS4aIrEN9JAlT7O2sFZUMjMbFKGMZXpyIpFlksE6EkVbKk25FP23mgksjd8he.QAUaOmS2Jtej9TJCD4YLfJEcO0SoSYmDrFagy74NLC5kO22oRtwkdVCBH1rOw.QCVFT2VEZMSu7YXTC2bS0MlZQWxKRDPGg4AnkNiEAhHkO2XJSNvDl0ZGE3QbF.QDZ1UmWMZ?WGygYWj9tKDT8ABfmhkO0ojItej9dREK7YbXB3FPqs0IBvENNNC.QkqlyQCaFL2WnwQ2v2SRMI3YZlIT0OmVmaMvjMN_MIl4iCD6IrOk0KOsUJoYO.Q2XAcUN3QTTjVLO2wU4kgj91KJo7QThqhJNUmiogsjdlAON5YPbqn8O0KEYBj.QD8NNQRLZDZpQStcj9qAMtJZbjLgQBxDNVBKw4oelkUUO231I0okN0pMGo8Sy.QMJRfGCQYgijpLhKG1YPPlhDOWMV54eEN8tKPYkS21XiEEG3Y7KjgiOsrjIca.Qj7bNIXMRTnKwiVvDsVGIrIZbdFhwFrD9MCJyKRXVFQokskdDFAoVFT23IcMO) (by decide +kernel)
theorem p11607:∀ m:ℕ,11607 ≤ m→m<12107→Good m:=
 sound_run 500 11607 (dec `QBRzS2N26MIF1IPZBzRB.Qk99lAQ5EP2vGAlojtkpGyLRfIDxg1mk912QiBiK22WhO0x0Y9iDdMVUv5YLZ.Qj8CFKK2QmMF1SS2tSAQez64aXHk8Oo2KVcektstSky6S2vCBQMwJRfVERoMp.QFUiR2VWZIIGIRTRCgYcsjXkJOO84CXFmEP0WH7oijbtZIO8A7MCG0OiW6JoW.Q0XBQQTLRLbngwgck9l_awosS2VaJUOIIZPJBwBBjDWaEQOLZXjQ1iBnkNFiC.QjNtMMQLZ?WpiYQSjMrAMq2gZVilFT2ojBcS1LZPdFwJtcDttOGS8g_cim9S2.Qjt1pS0LZrOGRo8qE9SRAjl9OoWFo8iDt7AOp3QblPybS0skAEMqFZbnwhKKt.QiixOmUGIpYjd8hCG0IDZiA9S0yyAQau3Q3UGFzN21Uh5kEdjpQkCaN0v0gFl.QvJZfrRWw9gkNVREiRyN2QGi8ijJiMCoJZLjNACOrj9EVUQJZTXJCUWtkc9UC.Ql0aOuzFgwikddNEE0yR2K0RkWs4QXljhKS21pcIMW8YbpsgoR2wFKYSqqAVV.QVLZbrRUQxgjdLREqJZfVlRQowD4UWCDKZbZJxDGnjtFBEvKZPfLiR1cks6MC.Q20p5sk9FmAmkDK0wmwQ0T3hEKJ1oabDCUOwX0p0wj9rZGpKRfJCgYQYD90AK.Qw4AaVjzaO2VD4JpE9sNCDkiN0JjQ9kDGDRONHZbhPUwcQjtMdEM8ouSHS5OW.QvlRUxktFyAhirO0VmSMWjq8tUu6gVlJiJS23abcQt6YzQlFcK0KiIR0SWRQW.QOF6say6QTGggJS21TZIOI84GVAS8S22J0NWt7oeXHzKS2nCZYYP6gaJhyxNw.QLnY7IR7YZRjRkS0pjJkWMHZXjJBUavjbbEOy5YPHAjDO0X24BvkM0REK37S2.Qjt0lGEEZHPjwJtgDd9VIH2INbBEDO213RBtj9ZIKq3gahBCiN0XpTYUDd9lS.QE9KFAhjiNaQig4wkdlONCUUS23jAEGL7Y3QAy5S0s1AMWypQbdKJZbnGRaxe.QJ6QbrLaFP21hYWvkttSED37S2U46YOJGJLjMEi1eDUdCEG7YfnC2zO2uRQcQ.QktVuImlsOSu1YStCKjoWENN6AhhKOyVJ6Bjjdstgz6YzQkC7N2RoRUSD98FK.QDUrS2wjhYYz6Q7UiBpN0UnaoYk9teGBWkO2Q0oYwj8FdMM4QDZkwgM0IBwUv.Qo2zS2WZ8pgU8I?ODlTS2phIccv4YzUEBzR024DEQOLRfpjQQRrD99xEp2YvM.QjNzMSQKZftyhaVvEdduCCiqR0zjAEexKZbnsBxoijNzACJMZPfERYkkENUlA.Q2psFp274SlmRDO2VpTcmj9UaQpJRzMEhYUmENFuEtnkS2XbFsYOJZbRHC50i.QuJRbKjgBlUE91KhiByR205zskTLZDRkx5Ftj9rdcwJZfnyzA5eE9zlCCW7R2.QBzSS22IEIIs4YfjiiRN2mBABlk8MiAHY8OiSVZ4ujZREgT8g_OlhaS2uWqoY.QOlRQuE99VEEj6R0VJrEIO4ITNlTjO03qKpWjZNGKmLRXnPjYxajL9hWs5A?E.Qk981SBxAO2OThgajt1dUQJRTluWxErkMcpIMnEPwVXIUkjtCFgU7YHhExSO0.QCxBOiTnQtaD9tFCl6YTjm0LS2HTJEKV7YnCgSKOyFyg0sj6VNGJJZbrr0h1o.QvBYccjtdIEK8oRhmzbS0rEiMULGZbpPjgExkt7EAEDFPunhwgijd01EQ7Y2Y.Q1pEJIG1YLjgh6N015SQik8lKZhiDPm35INpEtcdAByBR2S47cSt3YflB0yO2.QDtcBM1LZftNTJxak9cNAmokK2zUYS01TBMYX8guSj0yR0z0J4gx5AfpkUTS2.QEzIbjmG8OcVp4ElDkNyGN7YXpLy5OyHzQwukdklCHWzRw0ZcYcvJBrGCwq9q.QnS0S0XVAUMN44angSsS0niAUSKLZXnRjq9ij98hUP6YLJDxkO22abBrDd0AC.QNVKMMq1Y7GikjS0wnrgav4IPXpm0O0rCQYsjbjhk27AbdjSyR2GiIEIz6YbZ.Qy7YXjGTSN2DBAWxktLhAkiDO02JoQrjbFKKnEZbnP0DOvDdEVQu3YbjizrS2.QV8Y7aL1CP0pDJYok9tVEok7R0wTBoiULxapHigUsD9FyMKJZXlkQkWtjod6g.Qkd91CDyROs3YwoWkdVOAiC7R2xWAQKmLB3SlAiBxjcdyWsKJflQGS5ijq1BK.QwA5smjNNSIp7YblQSaNeSG4JvjNTVWR8Q3ICUzR0SSAgc07QbLCyRN2UZsJv.QDsqMYS6YbroFTS2qEREGl6Ybhrx8O0xjoosDddIQq3A6OGJ9S2X6UQgULZfr.QV8YTfuAqN2uVaQajNDNEpGZLXiwZxgDtMSGoGJXjvT4Utks8UCBT6N02n6ww.Qk9bIACFzN20z4gmEs8pCjiZNeqEAJtD9tVINKZXpTm0exEHkdAqljS2M0AQo.QkNkJCKWDO0xkpBjjMVCFo1A?coTqN0NmRYQk9tyUhxsS21ojUMnHZnKig4Ax.QkKtZCGkkS0VYjEKS7IHfgRKOsQkJ0ok99hAC1bS2zzIEEw7o2WK0CP0TDpNr.QJDAZxE9UmIEDrNa2X44kDsN_Gu4YfTjByO23kg5ujNyMGn1gZngDrNg1ZASx.Qj7tGRK7gShjghNwtUhoqk9KZAEUyOssFKFnj8ktEyKJTds1DStEtEmClEDO0.QiKZflxmwcYktUZEC00O0ymwoejHVeIN3oVTmFMS2V6k1gS8YFdiiqO0umQQw.QS4SIm2LRvQGygYqDrdCCp5AqEABLOYPVBFtj9tSWx6YfpLhBOyNEBpkjtUAC.QuEJ5gDr8EOLJZzSnxQxckdFdAJ3DS23XLEEH5AnMkX8S2X4AIGG1IOlEzkS0.QBYsS0Xqklcw6QXftB5S0TWSIOI1IfptE1OwoiQ5mkNFqMwY9S22KlFIvJZLf.QTXQ5uDmjhaz6Y9YLUyR2VKSEMs4YHflzET2rjZEII6YvOlASR231JMgy5I?M.QgZ9Su3KBQKpmAbIoHR?aGACGrE9ENCEjrS0XbbEGQ6QbpAiJR2V5K5q2LZft.QDNLNe0741WA0ET2SIzYYx5YbdK3sO0VKkEpjNFCGm5QannyCT22hIEKI8YDF.QSUAMIoKhSbDQp9oD2zVQU7YaTjD6R0qiIcWy64KfADjS0N0xUOoFZfhvCUav.QinFP0z24Flj9Thax7QXdhR0O21HRQoD8MyQU7YjKBkaR2LjAUMq3QdFBixS2.QEs7YIHWzR0L1AUSQ8QjIAipS00WCIWMIZfrvyDSrkdF_EsItOyKkYQgkdFdM.QHSQQUkNcJAmHUS2XHDoaS6YDDgQZNwyDYQeEddlIhyJS02CZEEVLRLVDwokg.Qx1R5qkN9pMo0qR2OUJIcQ8YfrkD8O21XpscjdLdKM4YXjLFDS2yyIQKGKZDT.QDFrN0RISSxk91WFqZFT236UtawKRfTiwAxektlOZI1yS2WHDoiS7YflPmkOo.QB48OaVlQ5qEdF6CizzS0vmRQOMIRvIBw6Vxj7tmEjLRHdNUItiDFqEIR5gSj.QU1JFliNbJgi9UUmjstSKnIZLfFhYUOk9lKPE0sS2zlCIQqHZfKBQh5mEtdqS.Qj9F6QK6YXPFEDO2VKggYkdTdMjipR2QlAISP7YvSBRcO0QTIwgktViOByBOw) (by decide +kernel)
theorem p12107:∀ m:ℕ,12107 ≤ m→m<12607→Good m:=
 sound_run 500 12107 (dec `QDUbhWtIZLZiwoNrDqFuaR7IBdsq9S2PnqUWSMRbpSHZNtjtclINM.QpyIUMnEZHdEgpJxEdEVACF9O2SDJJvE9FiChDtO23JLQeENNKABTDO2OWI1q.QjNlFUO74ehiAxO0X3ZEvE98hGsXkS2W4BIGp1w1GiwDS22XBcUr3AnMk07S0.QADTOoRWYMpjbVCQJ5I7OiS7O0tFQxajYjdezLR?coABloj9VCFnKRbpQAZxa.QnggUsD9U2CC4YPJiisO0qkQ0ijdbpQLGRfRkAi1ikcjMCEDsS0O2CMYv5YfT.QCSRN0uWJFlD6MyMNHZfnJEp5mktEdAOI1S0NWSMMIFZHXnChBpDbrAQxKZTn.QrKRXNBAiFtjNDNGt3Q?GhAzO2wiYYYE9VqCEYFL2NzJNqNkgExDI1QEk7ICX.QKJRftVK5swD90BQs5waJgCTS2UphEGkLRblEgIpsj9VRKtLRDXmAzNvjtrFK.QkdFyKvIFT2W6UUOw6IzUBBBR2QW6ggx6QTbHDSS22akEKI7Q2QhG9S235xMQ.QVYaoskNtRADCTOaPkBlkjNbFKW8QTbnX8O20jhBrjpNmCl7QfdB1EPgSW6Jr.QWMZnKiApoWEcEyEDmbS2w2CEMIGZbnR2KStkdNeGBTyNS1XCxqkd0EACDCO0.Q11oN2oDoavE9ltABiBP2NyokcCNVMtjHVlEnKxarTZiRrktcRAji5Q0LyQ4o.QrzQ8iyJZbViw4NpD7N_WzLZHfnxSStjpNmEkHZfnngYBrD9lGGT7Y7KjGUKy.QO8QFNjQ7NuRopcSENbdAhxJNs2oQMMjsjZQP7YnQkg4QwVaycaz7YXGCUzS0.Q1LZfptjQBpjNDJO0KZXdNhBWxDb1pUs5ITfOzJO2XLcQxk9lGZFV0Sw1obRW.QogAtYj68NIM6QPlGxJS2wVqoYt4QLjCC1S2XKsNKm2YiOmyqN2wnxexj4sAM.Qv2QBvj9bAGP4QLVIJ9S2V4AMKmzwJNEa1S2vTAYQwIRPlPki1mjN0FQyKRPf.QFB1exDNTAGE6AWhqiFT23TJQOoIRTlDQRJrjd9MCCGRPTCQosajYcIOwLhep.QHYUSyTnCQSt4IjCgBbS0sVq0eTLZThLSBliEtrRAGV9O02DYsoj2VeKoHZrO.Qp6AXfkWkO00V64sk991KSa9S23paMKmKRTfKw6NvDXF_CHLRTjPVQoYk9hEA.QDgR5eE9tlCDkzO2TmJ9qEtMGAEjCT2SIDcUPIRXjEQhBjkd8xSJHsS2UXJIK.QD9FNOJHZ7YrDCStjdjAIp1QZHA5FL2wHqOi3zg0kk9qEABUTS0UTJwgRJZjO.QDtlNWvKZnOjgwQrk91SVrpFT2TUAIIoGRDVFwgwajNTdWN6ILVoEkOSNDhEx.Qs0JUeEtMNCiTSS2SWKMKJHRzWKSIpYkdcdKCWDT0VaBcaV8QHTkRDO03ar9k.QDc8FGl74aKgB0Sy0UhUQN3YPjGHFP2S1Qsak91WhCFjO2slgoYEtVGNhRRN2.QuHZTbDwo0uDtF2MLKZTlFSIRvjNbZCE7wWFAZ9S2ryAEEDzARVH1iO22IZ9g.QOIRPfKx4osDZ7EcS6wZblziN036qogkdNeCBUDS0y0JQKo24NTkxbSyyoqgY.Qu6QbnCxYR00YLMKKHZfnPngcojd8MGOMZPbLFkWvDdLVKoHRLRGSAlUjcVAY.QgzsS0PmKhaW8Y?cNBMOczna1mjdlKJV8QWEA1sOu0XYUqktMFABB1S0vWCMQ.QDddGXMIZXflRQMQjbd_Sq2YfXCz0OozHRsmDW0FKHLZbVkhYUiDNNBUM6YzC.QuAK9gDttKYRKZHhvyDOvDdlqGK64OhqAaO2x3RcmC9cExDtjFONKZTjNmYUM.QH2Q7YnDiN2T5SwaDdlGkTKZXlLCBRxjddGDD74SnSYUO2KUosmD5UeUNMZbl.QktsVAkjqR02lBQSL6g5KklDSw2jBEMN6YfrtRaO0zEp5sk781CwItS211IIM.Q3Bg1kEdV_EBRaR2XXioeT6wdbohiRy2ZEccP4YDDg4kS01HLcavIZfjPk4sg.QyAi9sktEVEhyLSsLkIQgVMZ?csg5kYD5d6Yx5QvUiGkS2HyIQQJ34aRCW7O2.QvjoYaktbFAnmLOeVERFlD8EmO06Ybrkg7S0X5ZIc17YLVjjsS0pRAMeUMZbr.Q1S4EpD57Ak07QzUmBtS0ynAsgSqoSTlIRPlFQQIxktl_CKmkS2VpCEEjIRXn.QCA5kgksiIAHUqS2OlIEMM3QLdES8S223KkWwq49CxLRfIiwJpYk9llEED6Ns.Qp3QrOmBZOY3D4sYjNdlIV7AGDASyR2X70VSR7YThgg5MiPkYWxjtlqGyLZbf.QUJcle27YDdlgpNqxDJ1mDrliKv5YbjpSSOy20gweDpbhGn0IrKBhbS2XLdOM.QD8FCIm3YXlAhBT0NTJQQV7QTRkwRS2vmJIYwKZft1pTOxjN01Ip7QbdEoFT2.QrKRPjJUQUSDN0NSS7A?YDhpNqUEwNtj8hEKIJRftwS6FxjtVKIWMZHRCwBOx.QoKZXpxCDGnk9bdCixBNy3hYoijslFCHMZHdBwwseEtF_CBxYO2TYSIrD9ShS.QD9UBUxLZbKDwoggkM1tKLZ1OsJ0IExktNeGkSyS0XKCUMo6YTZIykS0yICEG.QiQRR21VCcau3YbIiihOqW5Kaxj7KBIL6QblMhBOwzF4AvktjhGiR5MmWZMkc.Qw4YrSERzS0WJZEQw7IaHCSSR2QTAEIFIRXpyUYQKktTNAyZ1S0xyQIYN3QLZ.QyYbNIJ2IVjOCDS2X7AUOpIZHfthRtwjHyAULMZbTnRg4eEtrxAj0qR0xXqYU.QjApQrkdF_SH3sO2R1Qokj57AOPIZftvCxAjjtTJIRJRfRBQwAtktV2AkTzS2.QlkaN22ExJvEtcICihyR03Jbtcw5YHfEiDSWHTA4eVMZft1VgUvDVstStIRzM.QBDKS2vkJQYX8ITNh1bO2LFoZvj9cIIFJRTnxn5ock98dIkixNiVBAJvE9M_a.QEAxMxEdFRCQJ9S2z4BUMsKZPluygYak8jpOtH1O20IkcqC0ztmjYCNkX8Ift.QF2w5QnI9Ow3KMgcj7txOr44SVkQBO2QGYWxj9blGOIRTlRh4waj916KPIZHP.Q27YThHUzRsHDJcSqIRXhvjQ9mjNVCHrGZTnSyB5iE9daGunsOmTRwwqjlVyC.QxSAIOqKZbnwkSSvkNsVCiziN0OTAKnE9zpKlZ9Oy0pZFtk9tSThRrS22p0dq.QkddGLF1DO2zSQcQEN1lCmjqR2z4CogU8Y7UAhRO0ymAOpj8FdEl3YrSk3FT0.QDrzMMv7YOZjkDT23YZUMK5oeTg3ETyv0JIiX8YXpBm9S2P3yIIKLRDbqxQ9m.QIIZbpzYocmjcdKOM44GNAkqS2UJspcRpYLdnKJfbGSpFlEttMCDyhO2t04Qr.QlhIoiyLRjGBQTexkttdMih6NsXIbWtE9MdACWjS2wmAUiTLRPXIAhRtDNDNO.QEEDO2oSIYOENVdMjSqNmQ0xQrk91WlM3kS0RkJMUUMZftVAaNpkN8lKCSBR0.QkNF_Ui0iO2zFQQUE78ZKG06OyXnI1mkdsQEKmFT0VFCISWMR7Wpxsaxk9NSA.QE1QrIiyaO0vzQwskt8IAixaS0JTZEEF1QPdjj7S214IQSs2YObMRKOY14bMt.Qj7lGCDIZfIiQYavjs0pOJHZTnOT7FrjNVJMKoYfIE3IfVogpOU2UhUtj9tZE) (by decide +kernel)
theorem p12607:∀ m:ℕ,12607 ≤ m→m<13107→Good m:=
 sound_run 500 12607 (dec `QjdlRUsHZftQkB9mk81qONY1Oo2ZL4gjMVaOu7YfMDnET2WYyEiVLR7QEwgwu.QBAStcj78xONJZfPlgAdxkN0NChB7S0sCBEGWMR7QEQo0wENbhOhiBN0xVSsa.QPIZfKDRR9ikNdGHlj0S0X7EmaxJRfjITQ8wktdqEiT9O22mQ5uj6TdGpIJPE.QkttGXKo0Sy3FCUgW8w2WqWEPsTHb9sDYbIgxKR3QFiggWEdklChyxR011JUQ.QK0hsew7IPfGiDS23XJEIGKZfrqgBaxEtF6CkE9SyX2AIOJ8YqID0sO2Wp6Rr.QJ0x4ekdMRGK2LOurEi4gEdVWIE1kS2uGbsav5YDVkCCS2347IWs5ADbrS7Su.QpRg4sEddlOqn0OsWaB1gkdEmOCyiN2RXhsgDoEJCrGBThMQ5gSk8bIAol9Os.QkTqR0UpJYe1LZfhrQooYj90ASO74SnlSkS01kREUt4I?Wqy8S2WiAQKqLZff.QDttMEo6oWdJl7N2S2h5gDLsBkTLRfnHio8wDXVJM27oNZBiDOi3qi5gEdE_K.QmFRbjvhosmjtFRgz6YXhp0aS2WJz4kVMRLdJAa9iD8sACu3QbLhUcOwXKo0s.QjlNyQwJZ3SkgZBpDcjBYt3Y1UJS7R01JjUQpGZXLiQY8okN8tArmLS01ojFG.QR8QbVGDaN2XUoAnD8rQQQLJTdM1JxuDLqEczKZfMlAp5ejszUEuHRHVoRgUq.Q1VAggx5wuUAUDS22ZktgTKRftjwo9ikNThCKoFT2x2KNMpFZfrkBzexDL8VO.QkRaS22KMIKoEJzWCgcWtEtcJAhTzNs2X5AxDq9VQPMRXpIQI9uEdUJAo1DS2.QtCKpmktNeAjTyNqQ3gokEtUhKlUbS2JjIQcz7YXpLCSO0SYSxejrlVOO8Y?M.QLMZPfiQCGxDlaACGEJfhigAavjtFqGFIZHbDgJxck91CLPY0S0WIzMKHJZLj.QtSAUUV8QfhjYFT0x2IQQN6IKdFYsS2xjhgSMHZblqxIOvEd0tClT6S20TJMM.Qq2oRJjg4S0z0AEGFMBftMQi5wk9SZADkjS22n7USqFRTZrQ5ogEtjlEiH8S2.Qlwokgi9ERik91IAsJFTyOWa4ew5QlQkX8O2xGgkqDtUZEjyoRfLBrS2x0pQK.QT6QbZKiCO21VycajtVdIoJZfjvWiFtEdyICiDiJyVWAP23K6wiDEEZGPKRfM.QiC0OsS24kuENDFAlz6R2LyAMWULZTjFQ48kibTsmDazEIFJZLVCQokqjdl_e.QlDyO2WoRUaDN9BGk24WTnCKS2X5IIKoEZbrIBpkqj481QpHRbnQFi5gkt6EA.QjgkS2ulZ8gUMZXdlRooaDdjhEFLRTjnSxErjttACEzA3QAyEP0jA4gYksdmA.QKCSNumSYQaks9NClFET2NzIQOMIZXnxXz9qDNsNIoGZTlRVQYUjttWSv74OL.QjH8Oi15iNtDd0BMNKJLfGgJpWktZEAnUrS2X6KgcvLRHPBwwElDGThEkyICX.QEGkS0W3KlcR5YXNkCSS22KNdQN8QfMCCrR2tFCUSKHZTnQQgExj6VyCj0wyQ.QPS7S2yXrkmULRTEBwogmD9Uicy646Sjk6N03BYEvkdDZIFl7N2PH5ExEtaIC.QPkgYYjtlGEmDZXhIzBxaE9hICmF1S2MFioWsJZXRBwwEljE0ION6Q?EgiyK2.QDjCPolBwwsjsEdGFzYzWBRjS2XqrwaQMJblRX4FvkNLdKq3kS2WmaUe0LRbp.Qk9yQGh18S2XoaEGzKRzWpwQJpkNaEACSpS2N2JYaPIRbnrR4gaj9VdSL2Q_U.QLLZXdGBsaxEddmOlD1S2wRAEEo4QbZlVcOyXyQMxj9CdaTqIOTjCRHbnRBpk.QkNDZAjU7S2NUJwcPIZbrxBUavD96UEr5QHThkSS02pB4kXMR?cmgYcej9bRC.Qw5YbppR6O01DZ9oktkEADiLS2xCJgSO8APflgBO2wz40wkt8tMEjqNwVqR9i.QUMJ?aFQ7JtktrIAJWsS2UoScWM3o9MDCDL2KioR2WpIEKzKBRfkg5gUjt7YQ.Q3HjUQr5AXHCmrO2VqAKrDGDBEH2Y?alxJOW1I8BvE9zUGDyxNoxmwBvj6cNY.QJSJBnktFiAFz5OwxygwokNZEADiKO2So7woE9ESAHF7R0WpDQQJ4YfrAkcSy.QIirSyT4zhgT84aPg38S2qTZgauHZfjwXbStj7dyInKZXplwooYjsKVKKHBXb.QkCjS0SmKkewIZTJDQxcaDNLhCoJRfnyRQwcj9lJCqFJvUpig4ojktMGx7Y7Y.QySyBljt9hOw44SfEiiOsRHoYSktNWABxIR2slAAlz74KjiCEPS0oqdxktVGd.QkdVZEiyKS2UFqEpWMJXpz4Rxckt1IABCiS2Xq8hY17w_UnlsS2SWCJGoIRXn.QjdEuKMJRnODgo5kjtMVClGZLhPEx0cDcTVg07YbruwjS22KkRMKKRfGCQ6Rt.QD4l_IsKRLdmiABjjqtMKqJZbpw3ZFpEtVGNCCDPa2oq4sktt_WrJ9O0T2QUY.QDpltEjJRXhsQ4gYj96UaPMR7UGQ7JrjYrQOO4gOhrlDS015RoaOKZPZER5wu.QTpSci0LRLhISQMqjVE_EIKRXfuDjaxktF6KJ2TO23qx0uDNshQQJZbpz4gIn.QXrEOIMKRvQEgyBpjd0Em174RhjW9S2qRAUMnHZblR1ogSD7Nqau3YJTjVTS0.QjEjOuxBI4kEt0QCkyBJ01FhOulAIQqDc9AOp2wKXlBxM0rBoYxktrEAhE7S2.Qk9klECiBJ02B6Oyylp9uk9EiABUSNWUn6oaEd9QAiCyO2RYy4iD9bFGq1wST.Qw5FT2SmqIOoGRTbJQw4gkthMAB0TS22pDYaRKRvSFBqFnjddJOKGRbpNRSJp.QJ0JEKH0ouOlkbS0V3SdQJFZ7arxB1gEslKABSzR23aBsgSMZbpvDqBrEtFZC.Qu2aYeQKZTlQz4kijVlMgV8QTdgpFT2XL9VUULZXbrwYZxj911ew4IzQiwoS2.QODI0ok99lGCSxMyKDgMtktEyMnk7R2VJRoWuKRPdFRQYWjNDBKn7QDbsAqS2.QN5oajNFMS2WITcSMHR7KDxwwkk9NiCiBpQ0lRAQKtIZfJigiNtktt_IBFLOw.Qog9OmUZhkqktNWAETjS2XLNgeT6YdlK0COuXJrwkjMktMJIZ7YoCzBnjrlCE.Qkd9tSD2DS0SYLQKmGZ3MDwI5gkMjMEFTaN2OCg8ik9jpQv4kS0X7DJIl4YzU.QODxcak91CTCD9OqWKZFtjKlIaRJJTREgiNpkNUEABSKS0XaSkaTMZflvkYQw.QXZZexj9CFCEKZfZLTsaxiMCArk9VyECS8Sy3aDQgyJZDLDhJBpE9FZAjy5O2.QM7QXEASJOu2CwZxjNNKQK7ALLgh9S2vCRIGkzYShpItSwIzQEIl7YvQEXEP0.QU84ULkwYK0Xr7S0TVAkau7ILVBG9S20Z89oWMZPXEwh9gk9lSEi5FT0XqkRQ.QkttKTDSjS0yWAEIMJZbjFwRtiDdNNKL8QPRAS1S2XbVqaU8QbbJV8S21pU4g.QgT9OqtEpgSENMdEGljS2ym6EEsGRXlBgYwektLFAC1rS0WoZYOqKZbnsxTSt.QVLRfbmw4kejMNdeQJJflwwZ5mjd6EQOLRfnPmBxgE9zdEIFUS2XbdgaR5QLd.QMUZIcRLRDbJAhJnj9EBMULRbdsUQ9skNdRCiCaN03Cxcqk9xUGG2kS2VKqcW.QDdUNCn0IDfiBbO0sCx0oj9dEGNMZfptwDOrjdMJaTKZbrxhp5gEsUNAL3kS2) (by decide +kernel)
theorem p13107:∀ m:ℕ,13107 ≤ m→m<13607→Good m:=
 sound_run 500 13107 (dec `QMky9ikttmQlTiR20pEEGIHZfJDxw4ek9klAkUjS2x3pQKL3YXZqhRC.Qgz6OkqTw4gEdFyAuXsO0UnYcmE6kZAiUcOuVop8uktNyQNZFT2VHJ4mUMZDb.Q1AokmjtIACr7AbblQBT2xHBgiy5AXjsm0S0vjpYOq1QvSDVrS0OWAEUv7AWf.Q0Wx4gkdl6CGH0S2XJEkawIZblMVosYj9dScxKZbjKSgcQjMNWSQ7YbdKBBN2.QL3QPdjSrO0z0ItYkM7EAB0iS005LYStLRbjGARJtk91KJunFT0wjAIIsJZfr.QoIRTJiggUekdsRGCHMOeNG6gUDrlSWvIRXdtgw8wD91UIq7IfhKX0SuzkAEO.QHUSO2RGgsikNd_cDiiN2zBAJtj9d2QpHZfrTmBOxktUlAsosOkN0IxcjtlSI.QSYY0iDd8ZQJ4wKZCxpO23oy8wkdkJCCH9S2NFCMcT6YPTiRFP2X5Ykikt1UA.QhncO0XW4NxE6rQCjiRO0vSQQtk9lOdHncS2yorwgT8QDLkwxS2WaBogTMZfp.QEtVuOoVbSwXGiMQNLJHbsCcavj6ENMLMRzWK040mkc0REjSzNixXh0kE9V_Y.QiyrO0P0gYejZLRKTLJXpRB5oYE785Up2kS0wGrcWQ5w_aqCiJYKBBNgWmhwm.QQmBpkj7sNCo5QLjgkcKUPmTO0UYZ9iEtsQAxJ1SyXWBcizLBrSEA5oWkZF6I.QuDJ1oEtlKCn0sSyPGZUOrHRThNDxgejEDZKP4QfrFiqS03yAIMJ5ALXjQyN0.QtosO0zzIYWE9aICEFLS2GSAgm0LJ3KjAS5mkrTZIF3bO0oDZcwjsKNQRMRPj.QyKRXnwVgsaDkLNCEJRTXjgo4sjrFBUW8AzWFGUS0PnRQQMKJzWkgR5oE9UaA.Qk7l2Mh0qRyV60EIGLRDfCABOrjbjFEjJJbGCQwUvDtkpGN7ITlAUDSyy3CcW.QnS5RtDtUECsJR?KEAMavD8tlGqFBfjrQ4AtE9zdGFVzR0wHBUQpFJdnKQoNt.QDolmQQ7AfTjhiS0uUBEIF5QNfgAzN0xnSWxEdklClmTO0rzwgYDttdMUM5WT.Q2KiYqXMZfrymBKpEN1UEmEbOiFiApaENV_cj48OUyFJkuEtKZAL3zO0P254q.QOh5scjd0hcRMZHXJQhZxk91OVBDCS232IkiU8oNNlBjO0U4joYk91Sfhi0S2.QT3IMQJ3YXHiBzOoGCodxktlaGlkDPeMVw4ijtllIGMZfhIiYUiDd8pgSMZXf.Qhx5S0z0AYUMJRDXDhR9uk9VdKDaFPiqTIkaktlaEhk7R2VasEEn24uSEBRR2.QWKk1oW8wBNjwANwT3IFrksrFAkiRN0RXzgWEtdJCG0qO036QIpD9NyCK2IXP.Q01IIKy6YbpDiEP0Kjwogjpl6OLMZblxQqFxktE2IP48O01ogJtk91OPIJFT2.QkNDdCJn8OUUEIgck9xUAkC0OanBgFnDYsQWT7YPTGx5N2XCgEtkNlNAkCbS2.QojJIgSLJfXpQJ5gDtV_EoGRnIjwwooD4qQEqGR?YGCRFpDd0ICtIRbjOG7Fp.QktsNAhR6N2VWKsajt8lSS6YftjkbO0slxsmkttKLDysOQoigFnEtKVGIW7R0.QI2AePBBDS0O1hIcz7QHbD1FT0R4rFEEmQPVHLZfpFQgYwj9USQLIZbpSAS9u.Qp1ET2u2pcSK3QfRkCSOm33iYsktE6KKo8S224jZaW8oKbgiBNwP0wsiD9TdI.QgghOQ0lYcxEtMOACiBR0y3SoWMLZ?UGRZWxkttuAL3DP2jAAlijN9UMq7get.QHFZLTjw4sojt8xMQ6IXpJzET21IMIe2LRfbFgQBpEddGVBixR0y4IIkT8QFV.QE91NCEm9OgHCQkcE9xQEixBNmXlRYQD9KBQQqYTfDyYzQhg6OyWHIgsjdttE.Qkt1ZCFFrN2y1JkcDMd_Oq1Y?YqiTS224SJMI2IvOlQhS2W5K4gRLZflRVaWv.Qk9dOEEUFT2Umq8iT8wRlwlFT0qhIoaw5YWfio0O0z4QgaDY6EErHZfnQhZ1m.QUnigiE8E_SyZ1OO2hoArkNVyABRjS2oDJEEKJZPPEggYWj9lNEtHZDbKSRxg.QVnKcuktFVEllkS20IsdUuHZDZqxpRrDpDZKK54UEByBR0TEBIkU7QbrtD9Ou.Q34zoek9MZArZ1OwSXjBnDt0dOoHRTnOVpVxEdsIABiaO00YiUqkNVCJj1bOw.QKyZNrkq0xEh0LOy0Ug0ojs1ZGI8QNjEUzS23VJMIOIZPEBApssk9tMCBFLO2.QmCBEMP8AbTEhDP20ZZgUj8TNCJ1YbphiqNWzHwwmkNViIk0bS2XbUNWwIRLX.Q3qRESL4YDPCzqO2sEicYk9rMChGkOWTFCBpktMqMOp9OsRy4wgEN1pEhBZR0.QUMZDRCQ4wik9duAihxS23jhck27ACTkRZR0JTJwcVLRHbEAB5ik78RGhxBR2.Qj916MrGZfhuz4QxkddGhnX9OiVaJYsj5NhCvJBbhkQItak91hCjk7S21GKQY.QN3ITTmgRSsWqD0gxLRbrFxo8iDdUNWs7QJbpFFPqJiI8uj9UaWNKZ3GCAxAx.QOzxexk8UaCFjqR0wF6YWsHR7MDAyBjjd9ICxJRXXmgogmk9SlAiTaR22KLII.Q0LJyWHQzJrE91SZBipNyvEqAlkttSDBShN0WDgskkt8EABW7R2WpTRMpFZLj.QRHTIIl2QWbpgyN0u0xYvkdNuKBxgQ2wnSIKnHZLfHwokckddKDGUSS2z4SAn.QlBZFrEtTZIFzjS01HTMQK3YDZD1ET21kBQKmoQDBCJZbhvQBxik9dqEHZFT0.Qvo8S0WICEErKRXVnQ4gqEt0pQjmsO20igcmktUZInVTO2SVKBxjsFqGwIRft.Q2LZfrRY5NtD57UYVL5arS2osqj1tGMt7YDRn48S2THDIIGGZfpx14gWk9F_U.QjVtpYRMRzIjgTOrEdkRAn1DS0XJigUPIZ3QnwBGnjptiEt6YLZgTFT2SGiMi.QjIVOSrGZffHQQOxk9tGfq4sS0NUAcQJ1ITfJiyS2u2JQWM3YXZnQxMwWn5dx.QjtzUMr2Y7WgTCT21WyIIUMZfrPkJKxEc9hAnE7Ne25zNpEN1dIBSJN2OVygY.Q2pMJGFGZHdHAxgUktEmInE0S2LVAEiV8gOfAyKO0THiUsjYtBcPKR?cMjwsm.Qj8xQEFHRfXpjR5iDFrQCOMZ3IDhiWxjdNKSN3IKfgU0SyVqqcWx5Iffgw6R0.Qk98VEGmbOw0na1mDXzMaO8oqKiTSR2N2iIMrKZDNFSo0ejd8dQwKZfrMCi1m.QW8QLZHTKOSVlJkqk9t6Ehi5R20GbliSLRfpS2Y1uDb81e27YbdlhiNyxEhwa.QkMcZABj8S0GiAgUL2YrCACKOa0S4AtkNMVEIWjOozFZRtkssxAD1rSyzIcwi.Qj1YfZrE8O0skJckD98AQL3IDXFhTS2UlAEOOLZDdjgYUOjtlagWMZblMTaFt.QoX0S0MTBEKGJZ?cq0gUOjdl_CK5QTdng5Om0Vi1sj2cIKP8ILZpwoR2L0xEE.QMiYkWkNNCNkFzR0WlAcSM3wuODDjOyPEhMxDmcVQs3YSVCVUO0zAI1mE9dKZ.QE9z1GmzyR23GiMIF2YXfqkaR2V60ROOJRXGCw48kEt1MCnELS2NWyMOqGZLd.QR8QbRAY9OwLC4kwjL9FIN4YffkiCP2MSA5kkN8UEoFFT0VZkJGHFJXpQRSxg.QEtkRCEFjO0QGg1ejN8NSLIZXjmBROvE98NCh2zS0vURcgSMZXhEx4kaDoFCQ) (by decide +kernel)
theorem p13607:∀ m:ℕ,13607 ≤ m→m<14107→Good m:=
 sound_run 500 13607 (dec `QgB7S01Iz4iSMZzODgwgkENdSCIaFT026pQWQ5YPfmUzS2vWAEWU7QblpJFD.QHJR6YnAJ1ok9MCDyJ9OQxUQgmEdFWAi0bOk2Fp8wk97UApY1S2tVCMIH4oeE.QPIZPdLyp9kDc9VgUMRPlKBKOxjNFiErGZvSiQQ5kk8F2ClW0OY2KQUmj9bNE.QpGZbnjAa9miNqgYDLkBIuHRfnrwZ5ujbNaGqKZPXFCrNpkM0UAjyjS214jcU.QjspIYv6Q7SiR5Q21EJIIVMRfMDh5kWjpThSTKZTTDgwccE9rZCB3DS0xWBcQ.QqmbSs2GTdQJ2YPRjHMS2yGT8kTKhOdmAq9gkNdyOKHMS2oyIQMoH5CJCAJtu.QEM6YIlTLS2XLDYYT6AflijKS0vjAkUPIRXbrQaxwDNkAELHZ7WpQQUME8duI.QvlhsexKRjMBgYUOjFFmaX8YKZgVDS03jAUOzLZffN0DWtjdNuIGLZbbJgISv.QDg4goEddKhqVDS2yWq0cT8IWbFo9OmyGYUQjE6USqLZfjBw5Ftk91VEDiJS0.QD4EFEu4gySECyNiNFI5ukdTlCkCcS2P2KxaR6Q7MDjKOe25jQvDmrJCTKZ?Q.QXMZvIBQwscEdlaAC06NePVKApD9UEEp6AvODEkOyqRwcWjrUVKpHZzUDgIKv.Qk0CPWxzw9gD8CBGEsQHTFLZXVJQ5FvkNstKBxANq1GL4iEtFqAEVUS2OjIcm.QGkbO2TFBFtjaNSKL2oVVJyiS226UGEFGZPhDwLKvEd1hGhikOuJSQQskdlyA.QKmwxGwLxKVkAr5ekGUJAkSrO2XoyIvkdlCJkyyS00nrNQMHRHfOiApakt81K.Q14icWkdleABGcS0N0QEEG6YGPET6OU0XygmjmsJEr6QVjuBUOsW5YMxj8VmE.QWnJMImzwKVBV0OoPlp5ok9khKKnFP2Q2iYWjdbBiWMRrSFw4gWk9tSVkE8O2.QKDBdxEdMZCFF1S22qMtaV8YXlrA7Oy1pENpjLbdKTKRLbqU4sck9dqAkC1S2.QrgRJxE8MJAk0iS2VX7UYO5Y?CgVDOYVnQQaEtrQAuXUS2yIBMp274FZkTCPs.QQmxAvjbaEGN7YfpFSZS2SkIQOv4o_SBUyS2WoyEpVMZDbHTQxijtLBYtKRfj.QVa8ZOK3YnQHjqS215poWQ6oyKC0DTsRUJEGp1YbhqDjS0PmaIGk0QbjtFTO0.QkQZ5ek91qKBCSNmMkoQxk91SVCG1S2PHTJQJGRPdMjqBlDryUCn3QDfEDyS2.QODJxiEtCNElEDOizCowojt9ROI3YbrpwpNimAggYk8DRAN3LS2W6AcYyJZDN.Q06FT2XLKQOLIZLfq0iJnEtqQACUCPw3HrMrjqN2EtHZXdKQooqjcthYuJRPh.Q2LZHPEwgAxE9pMChiCS0rECIUM4YNjnjjS2vWCcYN5oeMB0CPyuES4okNsxU.Qx7o2KjRxQ2XbDUSvKZHTnBBlWkNspGKH0OmUFB5gD9tBEGLZ?cqwqFxjDERY.QTUQtwjtlqCjLRDfIwg0cEdCNCv48S2TJRIm2LZrQDg4sqktNCBD1qSyuhIQK.QlGRLVDAJpek9iICN7FT2s0JESvKZPjthB1eEd0RCJFrR02JLxcx6oFTAi5OU.QJ3gyUhnET01SAMQN8weLhj8S0y3AMQULZTnMCJpajNFOCHLx_SnQSavD9LJE.QE9MSAmjzOUIyI5qjtcIGzKZTGCQIxck8zQCoFDS034CVQs44wEgS7S2wXzQK.QjddCRtHRLdIC5kWjoFGEEKZbrPlDGnk9l6AhU7R2WXaUSr2YeJCSROy3aUYm.QOQokaj8tGJGKZfICQ44gk9MWAkETSi1nrkUNHRvSBQYcgkdllKr28O01WCBl.QpKJLVkwokuE985KFpFT22JcUOO5IzSnADT0X5DdcQLRbrRzDavDbREEsLRXh.QFG8O0xTggSkdE6ShRRR03qJkWv6QjEgAhRyz3S1cx7Y?aESsOkDRIKvDKVZI.QpFZXpQi6BpjN1xGy7YXNghZN0RTJ0ik8tqIBk0S024bciWMZfryYwowkdsIC.QLVDS0N0BYSr4AalsF8S23qUYUQ8IWnA2LOy0GaEnjdE_Ew7otIjArRywmaIG.QUF6gujddNMsKRDVjQASxEN7UCEUyNs0YDGrDpVEQu5YfflBbS2uWhUYv5YNf.QR2A1gjNFOaS6Y7aAErR2VpjFSLGRHbGxqBpDUttUUMRXpK0oYqk9tOXBi6Ne.QMHZftV0DKpk9l2GBFsS2S3CEQvJZfXHB7FpkttONokSS0xXbMIL5QTJgQUO0.Qh1TOayG6sgCEd0ck91yAl4sOkQFSYqk9zQCjSDOYR2a1gEddCFmlkSk1YKEO.QpGRXNlAxgckbUlOKo0S01UAEGy7gZnsxxR22ZCcSL3YfXkBLOuzjgomEthMC.QjDKS23JDIMJ1IGJD48S0RzAUMH1wWpOa1OgMThNvj9FSWwLZzOEAxsgDKtJG.QvJZfKCgoItk9U6ar2zOuwRo4sDrt2MIJBXlohggukd1tEwo8O2QXyBnktdEA.QOIZHbpgggYjN0BEnKZTfpRJ1gE9d_KG40SwXVBscy64YjDxxOwyo5Bpj9sxQ.QxTpFtkNrMChSaNSSY7wcE9l_OkFLS0vFBMW2LRLbpBq9uE9txMG1yR2UYDYS.QjN9FKLMZXZigogiD9FaMI84ZpEz6R0ToKEOM6wGdCy5R2V5rFk17Q?SCzqOe.QDdFqCJKZzQHxgYxjtNFMH0QHHAxYS0V5TRSS74Qft3sS2WqkZWyLZftvwJpi.QD3MCEDCZDdmipavk5LdEHk0O0T2AlWiq88kEdVuQlTSR2Xoykm0KZXpTA5sc.QW8IOjER7OyznhUtDWqECLJRfhPmBxsEpkdElmcOqRUYgiktF6QH1iO22E68s.QoEZTdIgQtaEd7UCBBzR026QEIM34ePjwIOu2nI9gk9lCHEj8OivlIpgjd0QQ.QzobgcvJRfpJg5oWDsTlUxKZXpq0RaxkNdqSDFDP21JhInkdVREByJR2sCJEG.QCUSS0UHCMKwJZftVAhFnD5tFKKGZ3MjQi5gkdCZEBipOyXL60uE9LJCOY1S0.Qk9V2WBSBO2XqKIakM1VIJ2rO2Hzg0gkdN_YCiKSywnCVQJFRvSGxAxsEdlOl.QW8YHXk00O23HzciE9UCNjT6OuTZY0cENDRAB0iN0TXZcakdlKDwI1O21J8Rt.QwIRbnHC5cxjsbAMs4Q7aoiFT0TWh4izLZTny3g9mkN1VAq2sOwUCgoqDtMdU.QDcLNIK84VnGhkS2x0xoYQJZLZBwwAnkdFNAI2zS2lRAQMt7QftVSDS0rjAQQ.Qv5YvSnSKO2tTRYvD9UlIK7gRXJDSR0zma0cv4wGdBzyR0T4SMcSMx2SICUOx.QCihN0QVqEtEcd6AFZFPqWKwoWDNEZCEJZftSBrNtkt91KM3LO0GBwYvjdtFc.QW67kgz7IRhjR5M0oSwgUjtbNaV7QHdpgRN21CJYQk9ThEkzyNmrT4sgE9pIC.QJ3YDfoG8OgvFo9qj7jdWMLRfhMQQMqD9LBEK7w_SFG1S0Vaslaw4QfhAkKS2.Qj6zdCp6QXRnItS22IL1gWMZblEhaJvk9tWAE16S2t0IMaQ6YDdqRZS2WlBIK.Qp3YbllVTOupyIMMkdFRCiBKR0sEKgSP4IejggRS0UZ7QKo1YKCAS7NyXXZgg.Qk9tSBS7FPsxH4cxk9lKXEU8S236DMcPJJfrHghJxk96YGmHUO2VEgFljddIK.Qj9rhMNHZzWKiqJnk8ktEnVbOwXKJwcE8dKHmlDT0XrJMYt74eVE58O01Fiom) (by decide +kernel)
theorem p14107:∀ m:ℕ,14107 ≤ m→m<14607→Good m:=
 sound_run 500 14107 (dec `QrKZTnOEiJn.Q3jAEEDMRPPCg4Apk91qQpFtOw3CJpwjNUlQs5YRlvx0O2LVCxkD9tNCOrYTb.QgC8S0VoIsgzKZbpKzoArjTzICoLZXVGSIBrEdREAkkyN2UVaQvEdqQCqItS2.QIE0Ow0RAlsjaFiGIKZfTjgBxoktlGVpoFT2TnAoau5AHbGzJS0TJJMKx6InO.QFiq5gj9VmKn1QLZEiCT21nZMKmDRTXmhgYUjoFFSxJRbdiwhFlDdd_eR5QXd.QktN_CEEjS0OVBQYPJZXpBQoUvEdNuChCSS2thAweVLRHfMQi9gjJMRQ0KZiO.QS6ICdKRxMmKkhavjLlICJIRXlRARtkD9dNYOIRbblRggsjtdGZSKJPZngIKt.Qyn6gSLHZnOkhoNpE9NGADSTSyv2JkaPaZftUJLUML2QPjJ7FPUiAAWtDq9YU.Qj5bVYNHZTdLSQQQD9hAMT8YTLEBqR0K0pogy7YPPGxzS23YjlsX8YTnFlTSi.Qkk7O2TDw4sE9tWIGk6R2vWBgULHRTTGRq5mk9t6AjD0S2WK0EnWMZzUGSYcS.QkdVqKBipNsUZYggkNdKZBTyS2UZMJnWMZfNBw4kuE91OHEj6R2X3IEQr5AZX.QsAIJrkIsREkUzS2ukhsaTLBPjqgZZxDpcpIJHRTfuwIRrjNlBCiERHbnAxex.Qz2i0ukdMVCuqFTuUlAcQt6I7YByjS2sRAcQy54CTABaO2VBYxoEN6UAiBBPs.QULZDRkAr9uEtFNCBRZO2WKLtqENFiAlE8S22EBMo2LRrSmii5uk9NCHJlDOy.QVqDQQN3Ybls2zOkTEg8mCYCFnENlpABxJN23oIItj6clSMJZXjsTggWDstJe.QBB5S23pAMMq1giMBTCT2yXJgcQ6o1WBlzSy1IMIY0KR?QGSBtmk9cVGBxQS0.Qk07S0qUhYQK2YbnwD7OQLEgomktNuUnETS0XXKQKO7I_cjxSO21l6AjEMqMC.QmXFTywFBQMI4IDfHn0O0tyYQQjd8MSuIBXnwkwggjtzUUtLRbbKQIBjkNFJA.QAiiJeqUyRyRGaIpV7AbVEBBS0zTBQSw4QDLAysS2ohIYWOIJ3YFBK9kktkIC.QXMZ?OCwB5mD1lZGHKZHRFQokwksliCu4kS2HTZUMIKRTfHxxNrjdLdKx7QrE.QmFRDVIwZJnjdjVUPKRfrN1qJvj981E27gdhJjTS22ZEOKNJZ?cjgYxcD9pEK.QwKZffqkR1gDKLFMHMZbnNVBKnENlEAJVDSyrjIYUr2YLZISyNm0pkoiD7dKG.QJHkO2W5LMWDdFFQLLZ3UpQgskDNEFGl34YRgw6OswygYxjF9UYPZRDVHD5se.QDSBNyviIMtj7dOCR7ADbro9S2xHCISqFR3YKwwgaj8EKO0KRTdMlgYWk9luK.QP4YPXmwAR0vmCNMr3YXhCScOkwnyQtkd9tSGFDS03XCIkULZbpvVUOpkNTZK.QBBRNcX5h8ikddZKlDiNSWHAtsktdKdkiJJsUAMS234I8oVMZDdpx4gUD9NdK.QjtqESNLR7WFyoIpkdE2ECDqS0JUhII2LZXnpjoNxD1SVONJR7SCgwNvkt6QE.Qjd8xCE2QTXJmjO22qYBnD91lMqGZbpORo8giqJIOD99MEE5YPhmVEP0X4YNp.QjZjdCn0oRbnUzV22KVmQsH9O2ToIgqE981KkEzR231IMkT7AensHcOini4Et.QOlJIGkCZbrym7Bnj9ZAIOMRbrPSBpikNdKAByhRyVFB0gT7QXlBBDO0rUpav.QTlYavjZ9ECHFZft1DxJxkdEJCDmsOcxAQsekNMNCiB6N0wWKsektUdMkGkS0.QF8Q?anVsSyrUBEEyLZTfpCpYxk9NGADlTSy36BYOpIBzUozR5mEq9pEETSOy.QrkJsYjNqQKqJRPdNwwcxkNLNAMHsS0P1AkWMHZftuw6Bxk9sIChm9S0XLTEG.Qvk58gDd6ASKJZfpqkApWk88NAhBbO2LDYJtDsyUEEDZbnDRRFrkttNAI1jOU.QV2pQtDX1EWyJZzUngQ5sE91aECSBS2XGi0g27YPTEVLOu3HRQSjtMSOIKRbh.QOWYkWDZhMEtHRHbIQS1ik9KRGBxoM02KKYmkt1ZElTaS0VKDQMK2oWhsApO0.Qtky9uk9dqCiBDOuXI6sgjNsxQx6IWpESsS226cwizKZbLDQx4gDXVSIrIZXh.QDcEiGyJZTlMjYgWE9hEANXcO02aMEnjdaAMI2ouUgJ1O21AgaxDNDFOrGRXd.QkslNCSaFPgHSQsmDpNGIG3InMDCSS2nhIUew7QXlAHFT0tCJUg2LZjMDhYgS.QylhIGr3gapigoN2WjociENlNAjksS2u2SUazLZ3UJgBxkENN6atJtOwNDoco.QkXcS0W6IEKnEZ3QBwY1kE9dOChRRNqTmQFlkt0MCBihNsSSYQikNsIAHo0S0.QE3ET0uhAIMIGZ?cBQhBlEtMVAiBxIuwCyOWJTQtuEt11IO50S234zRKo3QZT.QSoz8oDMtFQt7YzSG5sS012ZoWN5IXfHzkO2LE4ooksFqSwItOSvFY8qkttKL.QpGRTPkRYQakNcdGmDjS0PSAUMqHRHfphwgWjdkVGFGJPRig5Btk9tKBmU7O0.QRLRfXJ0occjdbZm1L5_SERQQkjctVEE1YXEByrSw2acEUr6QThDBtS2S3iMK.QDgi1sENFdIhR5Om3IicUDVthEp44dpCiJN2RSIWtDskAKUMZHTnhhNxD9FCM.QplDT2XmK4g06QXboALOU2oLMYkNtJAqH0S2zIrQQM8QbdFlsS2XWAQKwKJDJ.QCBMO2PVJKrEtEuSDj6R0yGbwaP5YfTiCrO0WZscxkdNCNTq9OyXZY9mEdDNC.QKTgsijtcFKmGRHVJAaFnk91GbmDiOwpRossDrspIIGZflR0Qtejc9MEK6gNf.QuFRavkNcZADyKS0NWCMMJ1YLjJBaS0ToREEFEZfdtUkaxjpTZUQ84RNkTaNy.QgB5R0QHBUMH4ITlsSDS0Qny8g0LJTREgB1ektNCfCCKN2sFiggEslpMKm0Os.QkAaS2X7sZWR8QzKgCKR0RIyoWQJZPfrS7JrjNLBELGBbnOxx9gjWcpaw4Y?K.QlRSStkNcdKCiaN01iYcUkN81WOa1O2xHQkUDtNhgTKZflrjCWtjtblgx5I7K.QEyiSyz3SIGGHRflBQQUak9pMAmDMOaIDJgmktlObnV9KqWmZS0SnIMOrKJHb.QkC6R2yYDEtX8YDLDzxO0oBIQMk81aKCzxS2kRAYO0KRbhFRq5iD50BCixYTN.Q2IENMJJRHXmQxogj6t_MTMZTVDwJ1qkL9tUTaFT2z4DAp1LZvSkQQMuE91tU.QIxYNvk9FmEjmET2V5BUQLJRbpsgYUSj68VQJ6AflKVTSy26UOKS8QSNgh5R2.QDiJS22prRUR5IySkF7N2XJswkkN8RCjUzSy2IBEEmLZHbsTpFpjN8hCkDJfj.QDQyNvD9VqCs3YPdL3bK0xU4R23aEuc06YHXJ1qRwWHbFKrGB3UIAxwck9E_E.QWMZPLDwQ9okMqQEhiaO0xzQ9ikthMAMYsSutUZEGE7YBRGVzS2VGJYSsHRfZ.Q1zIIYxJZ7OBgY9iEddlAkmLSytTZkU06QLLBzZNYWZRwuEtpEAFDkS2P0pIS.Q26p0ekrlyUizKS2tRAYoV7YfIhC9SwXJsUUOMZbpTggQvj80xKN8ISnERkSy.QBiJN2mBAFxDbVlKQLZfpTVgFpktstCji5Q01YAEIMMZXpSoxVtkdMdCmGMOm.QkNkpCt48S2T3CEEE2oGTgBCS0XZ8QQM7YDViCETsTXLESNJR?UCwYSxkddGd) (by decide +kernel)
theorem p14607:∀ m:ℕ,14607 ≤ m→m<15107→Good m:=
 sound_run 500 14607 (dec `Q26TJIJ5YDZiiBO22H7oqE9deCjiJRsQDBcaP6Q?UEiiB.QhV0S0xFJYWOJZTfkAzBxjpzAGGKRLVoiIVxktNmCCDMS2P3AEm174WXAFDT0.QT4bJGFzYfbFBSR214LRW07YSdCE7OyyVo5uDNDdOrKZfnsgaFrjqFJIw5Q3G.QoT48ij9FSEG4wOjBYsSyP2CQcSMRDVJALKnjtKVCQMZPjPn5FtENblAkCTS2.Qq5Y3SoUjS2XLdWOX8QblsVkS20mCVOzLZHdjgh1ckdV_QrX8S03a0YUUMRzS.QkN0VAHUaR234LRcQLRffJj5osDdFSkX8YWjB48S226IAl2LRbVCgwgqjtMGM.QkdUNEDSRNqz4IStDTkMIm3gGfhyyO2uhA1ek91_WDkyW0N1xACCiBPuRVROt.QBErO0PEYYUD9lNUu6YdMhg7NyUor4ej9LJGE5QHRGkyR0y4DFGoERTnJQItq.QEzxSy3pckmV7IvMly0S2WYDQoXMJzUER5wwDsFNEK6YbppyhNqQXaIxE9bRA.QXMRffjQgJpE91GLiDSR21ZMFIF1o2OkjqS0RIDcSO5Y3KjDyNw2opYaEdhEA.QkAJNvDdNGEo3QPblR6NkTIhUvkttShD1qNytFwNtjdkFOu5YfXFh6R2Xb1dg.QNKZfnvwJtkENV_alDKS0SiAEGk5YbjnRhR2R4r1cULRLjpTocgjosxKmEZfT.QBhaR2SYJEKH1IHXF0jS0z4SdUu3InQCiiOsGCgoYD71ZGH8QXlIRZRyWKyYW.QIGRXfLx6Btj9kAKnIZflKiyVvE9xUGjCKR22CZYQK3oSbJShNyRBItcEd8VG.Q274wODz7SyWpyMp17Y3WiCDS2UoJwk274OZjF8S21myoau6gafCyiRySICEO.QkNEdEhTcS2XrMygU74Cdpk8S2TmIIIP7QJjqSTS0TjIQSs3YDFhlcS2sCJUe.QE9TZEnkrOy36RUODtFmk1LRHdshwcSktiEAlFTOuXLMMUEtDdKokkOsQWABp.QEdFyChC9OOPV4sikNclECjkOmulCpeENSEABn9OwTyIWtj6VBCnLRzIiABBj.QU5Joqj81WFjJRfrUQQOtkdtJACyJR2XiAMcvLJbblBxJpE7cpADkyN2xXZkw.QoE9S03aj4m07o9cKUKS0rCJgaTMRHfCQgIvkt9YAhi5Ma3yIowE91eMBh5Ng.QEQ4gWE9zhCDaFT2UpaUQNHZfhshYZxEcchAqZFT2UHTFGqGZftigA1sE90ZC.QDi6S2UERQMQMRPPFQYJxE91WZrGUO2RCwMvDMNJCrKJSdoQYUWjtFWKyJB7U.QkslZEo1sOm2KzkcDmVlENJhapslCGnktERABi5Q2xGDlUsHxOlIiY5ik9ldE.QOjAMSvIRTRiQQYmEtV_KLocO2LDZsmDmFiWMJ5eVGQAFpD4liWMIZTjNkqJr.Q3oTQOsGpWpSgSSrkNdRAC0TSymyIQcS8A7IjQzNq3KJQsj7pEU07o5GBYcS2.QkkaN2UZAKtkbl2WPq9S0SISEQr7QDfLEbS0QHBEEGGZzQjQxwsk9kZIk2LS0.QDxpNg0ZboqjsEaYOJZfnKg54oE91NChBBOYX44kukdldEIGcOu1AgFtkdEFA.QuIZThKgo5sD2slULJRbfuUzFnkXqIAlkyR2LkAInULR7KExocmjjdGMN3AvI.QISJtaksV_SCDsS2WqJsYvJZHhDhIKpE9MRGFTiRy3hIEQRMZrSIwDKtjstRE.QPWCZxjsZESK5YLjnV7NiJywook96IChDUS2wnLFOp3Q?IiI1S2SUBgUrLZbn.QWkAgavLZbIBAh1iDcdySvJJXlxj5kUjd9YGH7QXfrEUS03WaQaS8wNlCULOy.QiS7NwSYLIQEt1MEF0KO2sj4ksk91eArGFT0N2BgkVLZflvQYUqkNFmMPa9S0.QL7APLCUDS03XAUMI8YPVmFkS0nyIIIFFZHXKRggwkt1xAkljOuz47VtktrZE.Qk8lKVCjkS2PTAQKxKZbfnCDavjjNVOzLZTGCwI5ik8dKBDEcKYpAUS2ToAIU.QS1Awg17QbhHn9S0NlAUYP6odltq9OowHRRrEtM2SBDSR2VqEUMNIZXpPn5ga.QH1YOTgz0S0MlZsY0LZrQnRaNtk9lCJBH8Sy3ThoqXMZHRBgwsaErlWAsHMS0.Qj6rBIIHJftv16FnjdkFGMIZftJzDSrE9lOAkiSS2XzQQMp7IapCSFT2LViIM.QkttOfjTqOSWkIAvjdMFGyLxarwz5BlENbIAhBLOqJ0QNpjM8pGnFZflsihBj.QxSi5sEcFyAmFTO2VHg4oEdNWGEzCO00Zq9gktjFAqHsSqXIL0iyLZ?Sjw4sk.Q2a8RMMJR7aHg6BjjZdmMH1IenvzLSunCBgSK4o6YFSzOYxkJNtj3dKD2LZXp.QyLRnQEBpkUkdDVEiBBS02qEhm0KRfpMUYUWk90MAk1kOyzCIYgk91KDBV8S2.QBQRWtkdlCJmTjOW0EJcgEdaEAkiDS2x1QQMLIRHdoS4Vvk9M_OGYsS23qKEO.QmAqBlkdkdCnW0O0XZRBnjbF6Gn1Q9KigxS0X7bEIxKRXfpgYkYjNN_ONJRWd.QTpY8mDrdley6AZPjh6SwXKJUSLHZLdqwokej6FqUtHRzOCwo9mjZaAOIGRXb.QpJRfLjQgoukNiIAmkyR2XqEkeT7QffkwyN2tVaQtE9tVCsXUS22jhIGHLZfr.QQ5IXngxCT0wlSYSx6YPfJSsOeTJUogkNNhInoFT2Vq8xeQKR?YDgwRvj9M_K.QgDzN226RUqE9zpMo1sOqvCZYUEK8xSH1iNOVma8ujtjtKzKRblGhyZvjdNCS.QXSAYOpGZbnyRS5qE9teAGFtS2PXLMKnGJXlwFaxekdlCBFo0S2VITwiV7I7I.Qj5VhWM4wKHA58S0XlBMOL3QGTjxDS23JMIQM8QHTHEFP0wFIEtEt8lQijiR2.Qy5QHbqgoS0RXbIKIFZHbsABpYkpVREPYET2y2RcWtnQfEE644GiR1O2Xpi4u.Qo4YDVFyCT2XL9RUTL51Uoip5eDpKBIMKRHdkgZRtjNVGGF1IPblw5R2MUA4i.QjcdZiSMZfrpQg0cEtcZAG3jO2OlRwkkddmMGnkSyQEZMKM7wyWgUrSyvCJEE.QjI7UMJ4wtOg1sO2xXTUOEN9hCBhpNU23ZcxktM_UqWsS02hIUMJKZXXlgYBt.QsyAEKL5QTbCiiS0XL8YQu6YflMzJS03pDhUuHZzWGwBlmD8kAEJKRXGiwxJn.QyYaxcD9VWUt3QLfCBzS0WnJIIt7YPJDTFT0wXSkUsGBDds1ZBrk9tKTGlcSw.QmEZfrGSQRxk4rNCEzqNmOmYNtkcVyWi1zS2VFCIIy7Qbdgk6S2T5hYOrHZXn.QDVcVav6ILVCzaS01ViEMn2YPllVrS0u0JgUMHZHFBw5Btk9tSHSa9Sy3mBII.QTLZXlsh5ocDttKFD7IGPDTjSuWmhsYv7QbGCzSOUvGQJpDN9UClHZbpy3gsu.QKRAIGnJZDNERAtaj38ZCxLZbnIAp0qDqlyGEJZTNlAKxkktdKfG1CS0VqpQg.QjwRFrDpFBQR7YrSBl8S2X78VUT6QnEhDjS2x3CgiULRTRFADKxkd9ZCC1iS0.QmKZXpHwRtekdNCDJFtS0WpCEKLLZDfHwQJxDdsEkU7YbTmyBTyrCZAj0KZLP.QSEYWxk8E2YP6FT2rkB0cQ5QXXm30S2sUBEOMHRbrqgAtYk91mAKWLSuQFRIK.QEsdGLBTqN2LTooWjclGWUMZPfLzRSvk9t2SEX1O0HD4swDdNBEN6wSfuDaOs.QE9bpCNHET2VqLFSMHJTlvwgdxkdsZKI1yR0xUJMWP54MdiyzO0KkJUoi9Sts) (by decide +kernel)
theorem p15107:∀ m:ℕ,15107 ≤ m→m<15607→Good m:=
 sound_run 500 15107 (dec `QEdzQAFzrS2yILUYy6YLRmggMwuRIca.QzXRIMK5wIfuyBT02ThEEEHRHXmyg5sk9MVECy8OarEQwikNN2WjF8O2VjQca.QhkDT0niAEEtIRfjFAxskDsl_GGIRXnuDRFxksshCnljS0WKrcSM6QWlPjjS0.QwBBlUEdNCJk0iNyTp5UxkaFWGDY0KgS3JS0XFRYcUMBPlwx4kqjZslEn44aX.QjqlBCsIJ7YGyy9mEdNuOGUqR0XaLIOvKpCfqi50gkHyUCokbS00IRQMqKRTl.QTKZfdGRwwiktVKAEDkS2NVAYm2LZfbIgiBnkdkVGKnFT2WKjgWxLZXdIxLWt.QT2B1sj9F6Ep5YbEhC6OgQXBNtkNlZABBqNSwG6Enj9d6KH7YzSjDtS2KyQgc.Qk8tqEGnEP0xmRJtDb0hCrqI?EEGRXHBgYQeDc85MMHxdtODp9kk9tyIMnFPm.QihFTyVIiEMrJBDTIgq9kE8dqOnUDS0RGCIIJGRHbsSy9mE9dmGqFbOuxmI1c.Qk81_OBa9S233BYUsHZbZjQ4siktKVGI1kOOzIh0gk9NuCFlkOYQCg5ok9tOT.QRHB0i0LRfbFBpMpDNUAEW8wGTn1DOi0jwAvEttKfCVFT2SmywcvKZrOCQosY.QmCUavj4KdINHZXnSWTOxE9qMCFY9OyUVoYwE9VGVDiiS03orVUR5IfpqQqSy.QjN1FGlDZbZrUQUODs9FUN649an1LO2VIQtcjt1dCw7YerPTbS23p0QQOIZDd.QDw4gWEdUlGiETOozYQWvkcd2C0qFP0xEJxakrlqADUkS0XoAMONLZbnS4Zxi.QBApYkDtblIm7Y3UgU1Oyviw0gk9VyWljCS2Va0paOLZbpPX7Bjj8zFEEMRzO.QBa1O0WojcmEtdWEvJ9S0oDRUSP8gZhBjyR0P2SQSqGZPlMBxgSj9tyCMKZfH.QR6YLfhRxR2QDZEEz7QOhgCiS2Q3CVavLZbnRYStikrNZACmDP02FIUwE9zUA.QD9bACvJRbpIQ48qjsrBSrGRPJDAp8wE9dmOCkDS0WHbRYR8YbJDRKSwXbKYU.QrLpGfCg7Ntj9xMSz6YLjLS5MsvSQQak9KhGmnFPwPzAFxjMrQOSLRPlRQwkc.QPKRTbL0JtgjndGHEEJflEAa1eDc9FewKpenvkg8iDd9RKuJRfrjQ6Jnjc8YO.QOBpskEtstGoVDOoXH7oeDpNyCEIZLbMhYYOjNcdCjzYLVGzBP2XLsssDslha.QkdbdAEncOyUDhYwk9jpQkzrS23KNKIK3wQbDjaR0xTZIr2bZbr0I68m0LBXj.QOW6cSr4QzUAT6R0khIgSWsoJRGH5ahJwLSrEt9tML2jS2WqZUauHZTfBApAp.QN5kSyWlREGtHRfbEASBnjd1BCGaZjOmA4AjWMZXpEh50kj9tCHI1QfhuQZR0.QCn8O2O2JpgDGdFImKZLdpRoskktlORiihS2X7aIkW8oSlpI1O03Z5ggEtlGH.QSLZHbMhJxgD68MESLRPjwQLSvE9FWABDLS0pyIQQs7I_WKnkOwVnq8skdEOA.QRKZfrzmyZvDctVWt3IFTGB5O0Snq4gk8leEDyCS2rkJ0c27YLXARkS2x3qIa.QuWQxaEtEuMLXcS036jkWR7gdhIDSR2J0BQQpFR3UIQIxck9NmCCD7R2zoTJa.QPIRfZISQtsEtCdGoUDS2tyIEEL2Y7WGU0S2S4hscx6AzEA1LSywXiMIoERXl.QxTZEMHEZThJi5wkj98YYtIZTXJQqFtkd11MQJ1Sqv1AwiXMJ?aIR7BnDsFZM.QBzDT2NFZEMr7IfrwA5R23KFkUzLR?cKRJ5gENdCfp18S02UA4kU7AXpQCzS0.Qgy7S21oAESu64WNlwaOM11xccDbdOmU8AfVDkySwVJCEGpKZHZngaexk91uQ.QGx4FrjWTBWMHZTnHSDSrksrICF1rS0RorJav6gKbnQ5Nu2pElgD78xOP6YPl.QwLZPlnAK1ckttmMnn0OoORQWtEst2GpFbSwWDRMOP64MJDCiS2UUAEILHZLf.QICi5kkdEmKs40S0w3agm0KRfdiggVvks8tGsHsS02JDYYNIZftVqx9qDJbNa.QkNdGJiUDS0qkZwgzKRfjHCz9gEt8pIpJtS0WFBYO0LZ3SGwwcuj9lRCDEZvS.Qk98RACjEPaQCISvE9NmADCSRouWi4gSKJvGBghBjj91GIJ3YHTkz6O2T3Y8k.QBxLO2y4rgwk91yAMYcSq1nIIOKGRfTkxJOpk8dKAhC6R23UhQKmDZPJCQR1i.QNFh8uD4rFMH7QfJikzS2Wa7cczKBXTBA5wcjMcAaO6wOJgmFT0UVhgSX8YXf.QjMMAQL6gBNAkkOmwyA5mj91EgxKZbrPwKOrD916gxJRHdJQp9kk7tiAEUzO2.QDdlOFJJR7anh58mk91KZhhyN0XrrItjtV2Is4IvQFyySq1JZgiSKJTZDQoYk.QBQyFvDttNcv44yWA1zO0FiQZxDMLdUUMZbPmRgUaj5zFMO7gBbmhRNkUpY9k.QRQA9ukNaIAjEsS2zmpQYOJZfrsDJaxD9tdQ0qIbPP54eZjUzR2JTJkYvJZfM.QxKRfXlwiBpj8VOIl2QXlvwDP2y2g5wCcLRek9tuMwJFPmXKDVxD41FCjHZXp.QGAiJtE8UKCB0FTqVZBkYyJRHhP0AlUjr1AMJMZbTCABlek995GE17S0Vakcg.QCixNuwESYQD80hIm2wMbJ1TS0zHjwaxJRXjvCxkUktE6Mu3ET2UURQKmJZbr.QlEFT01kIEElDZLHCQIJnjJ9AMI8A3YCEFTqzyIUQq4Q7KASrS0VnhMSP5Y?G.QD7jFQLHRfdMiYkijsTBEGHRXLBAJ1gktEuIixBR23oKROIGpWhpABlcEdlOb.QSHJEKI5QfJCScS2vl64gRLRblwlgYQDdsBQzKRHdBg6Jnk9jJAkFDP2Sop8s.QEQaFxDZrEIRJRHXGwAGlktjdAl0rOyMTY8wkNNeGr5FTyXFBcYR7A?coQhS2.QGAhRtkNDdCE1DOy0YLNvD9aEEj1odbGp9O0NWAtektEqCG2DS2XXZIYzLRbj.QqmTS0WJS8g1LR3QEAq9oktlOCBCMOSxUhckDLFBc27QTnoAJRyHRAYcQKZft.QkNiEAlD9O0UJYUOEd1UIGUbS0Sm6MMI1Q3YlRaR2r0B8qWMZXlQE5kYkbEeA.QEtEZIkUrOmUXKMckMcpKM48OyzViUMktEOAwY9OeUWIStE9U2Ow5FP2nAwgu.QjGEPyW5owcjN8dOMHZfVlQDStjsyUEm0AxWkwyJ2vCpQ2rjIcSrHZbNkQbWx.QiTSR2rECsoV7QLLk0jKyCQwR2SoIwm0LZThOQxkWktEiAqG9O0uzoFnE9VCB.QNTZZxD6klYOJJXpzyIpmD9TAMq4YPZrGsS0W4CIGkGRbrwigoYDMFyUx6Y?Q.QAxwOu2k5skk9VaECSyN0XKg5mkL8VGBBBR0SVBsYNMZbEBgBxakN1EABX0Oy.QVMZPVpAp8mE9xQAjzkSy3kJkaz7gWPGxYS2yDREOQ8Q?Okk7RotEJ4qW8YOZ.QEdkdGkGkS0KzAca064mKBi9O2LFY5eD7dIOvKRft0J54mEF0pIjWkS2wmIIo.QEtCZCh3FT2XFBkaP7YfnG10S2zHq0iU7IDPCzZR0rTJQUu7YRTGCrO2XqUcm.QBgyexkdcICBhBP0sE6ogE91RAnZ1O0SRItckNzMABB5Q2WKTFMnERPbMF5oW.QD2LOO21Y9skttShsY1Okxywcok9jpAkyKO2Q2AJtk9tOjDWkSy1p8UMOLRnI.Qj9ECEs7IzKCh6S0vjhIIQ8gVjAFrS2khAcUx6ILjEFEPu2KbwgjclGDr4o2M) (by decide +kernel)
theorem p15607:∀ m:ℕ,15607 ≤ m→m<16107→Good m:=
 sound_run 500 15607 (dec `QQXItwktV6EI3bS0XakJMpI5RfOQ5JtkNdCNnV7O2zESxoDb0AOPJ.QDdNBSMKRTdCgJ9sEdV2YIqFPw3HbRvjWdGdvIR3UJgg5mDKUNOz6QDZiypO2.Q24rQgy6YXbIosO2IDYUwkMDFAhBZSkX7EycSKRXhtgJBrk9duOByZO2LERka.QpgBR0vkAEEVMRbflQItkEdFVAqp9Ogw0hUSjt6ACuKR?WHBpFpEt6YABB7Ry.QkMDZKqHsS21p0FEnHZTbnA5kmEdbZAhyjS0RH7keS7QPfGhET23nSYSL8YXX.Qgw4S0XzAMKpJRTnKgAxaEN0hMHEMS2X5DRMn1QHdLy6R01WyYczK5qSDAxwk.Qk9cVGQ7FT234JEGJGZXIDQqFpEt0pQkysOwVGBxwE9KZCCDKR2TUBIIW8YXI.QjwgZvENdiEmk7R0NWKEGqJZXhozq5iktEWADiyN2w1YBtEt0MADV0Ou3CIgs.QPhQdxD51ZGp1ouMkT6N0IDJYmEMFSAhBRR23aEZkVLZPlojBpajNiAQJLRzW.Qk81SDEjiR2yIslmWMZbrwSQMujttIIlHZDXoBa1uENN2QoUcSwyGL9g0LZXn.QoAyexEtN_CkmDOwXZokoE9t_WhTET2T4Bsk27QjOGErR2U1IEEmGRDXIQI5m.QmgyR23pSMOM5QfZmy5RyUprtaO4AajrA7R0yHT0eWMRHfJg50kj5LJOrLZ?c.QCwDKnD9lKDM7gOfpSUS20ZEEMyKZrQmS5gUEdd6WKH0OyTVZJrDcVKQR64RP.QGULO2tCYcWEtd6MjUUS0UUAEQwJRftSggoYktdyKHkTOgX57Qxjs1xOsGR3S.QkN11WnE7R2UjAEOJLZXnS0w0cDqjIGkIBbZLQDGrkstKAhyzOYSIIswktV2I.QCwgguk91OllFzOuNlJUQjdiMQRMZfXEQ5BpE9U_ABEbSyS4IkoVLRTGBQ40g.QjkcS0SEJElz7QOVmixS2XLdGKN4YVfoCsS2NmpQMI2QvIBH8S0x3KUOQKJLh.QIFZ3OFAZ5qDtVAEEHBLfOla1cEsE6GOo9O22YYSvk9tGABxCOuqAQexE9CZK.QkdyQCqFDS2KTBUOtIRXVHjDSrD78JQKGRPdqSzNvktdKfjEMO2XWS5qjdzUC.QV6zFMp3YLjnwYO02CIUeE9LhArHkSuy3ZoYSKR3YKBSNtkttCZlXFPi36Yoc.QuUIpWkNtxCLGMS2VKCEGk0oSfjmkO0XWIIeDbEWCSLRbpsQRStkttSPJ3FT2.QtXET2WaM4mULZXZnwq9kDM6YcWsY3OiEJfjmR54okbdGBhEsS0yHicUrHBbh.QX8IbriV0O00kwgwkdltSFFrR2vTJcSwJZHdMzwcSDNtpGoIRTlMlgUWE96QG.QwJJDbqQ5sakdV2KwqFT2XrCgUO6IalChBN2WSYUQDo1UOr4AXnGiBS0T2BkW.QU8w_UgVbS015rIWSLZXhOlyBljtkdWxKZflIAa5gjN7ISu3wKRD1CS0MjAke.QM7I6UhkzS0thAsgVMZflQUIOvj8SZCjzYfhjDsS2vGTEELIJfnlQLavjqdIO.Q2TQ4iEdqQCDn8S235bVWxJZLVnBStsjNlFIGMZfluGyFpEd6YGK5ET0SyAoW.QWTBMYN64FJgocS235rJMO5YfjPTqR2rkZ8gz6YPNAGtS0VzAsgy5w9WqDCOY.QKCkavkttCbCk0OO1HQ8gk9MFAHUaN2KBIQkkNEJAnokSyy2KUYt4QaRhJ1S0.QOXET2w3agav5YTZEVUO2TpLIQkaTlACX0SyOmKRStLRXnOBaavDrcZKwKBTl.QS7YbpRSaO20ILQYkNLZIGU7N22GqYWjMTBCu6gFZlCSO01UxoojpsxWO7QPh.QyKRftNQ4JvkN01CiTsO0zRQwcELdKHjz6R0XrDEMP4QHRHziNQ2phsqD5MiQ.QBRZNsVqiExDnkBCixodnjgRNw0ioBxkL9NCmmzSuu2JcaX84ZjCSaR2JTJUY.QtL5SlsTgUMEdMdGuJtS02K00e06QPjNBjOeN2KsYjN9hSKIZ7SEApkmkN8tK.QEdMdGBjjS23qDJSS6AWhFD7R2w3AMQMHZfrz3wIpjdbBMsLRXjEgbexDK0lC.QjNdFMP6werNjEP2yHqoektNGAHUyS0w0RIIF0QLhMErR0phI8iVLRPjFAiJt.QMKRDZLCJ5ekclORJ10S0zCJIIoKRDVBgYkaE0diAl30S235KoYxKZbrQmgYS.QE99EABl7Nu1XQtYktdWAFGEP2RGQJvjssNEOLZbRkw4oYE9xQGkzyS0TZBMU.QSzIEQyLZLhNBDOtDWcAIKJRbjPwwsqDd1NYTKR3YKQiWtENVEAjnEPu2qR8k.QSXTggx74anJR6Nk1YjweE9jlAFF7N0WFK8ikdVyCCI1S2KUAcmW8YfZKS7R0.QJiqBlkdVKAoFrR23XaIMH0wVTCjCO0QiYQikdd6EE1kS0x3aQeS8IfVlgCTs.QNhgggj89QOK7QpIAVkSyKDRcSM6ILVn0sSov1AMSOMRjMBQggUj3UaIKMZTb.QFwiFtjtdmoX8YLVGI9O23agYsk9ztCiBiS23a6AnU8QflJUET2SohYOoGRDf.QwJB?MjQqdxEdViAHEzRwXbVQUQ7QfZhAjS0TYKEqW8waHi3kSyWnyIS0LRjM.QEW0S22I8FMKpoGHG4YftkiRS2pTZYOOLZjGCg5gYkdCJAKmzO2yUwcxj9jAO.QjypR0zlCIUPKBfXmgZWxjITlcWMxuSHjBStE9lOLBDEPyP3AKvD8UGEn74Yp.QkNlFAiEDS2Q3BQOrHZDNEAJ1wktTJAik6NQVlRMiEtstKKG1S0TZTQKL2YJL.QQMBnQDBp0cj4UCUO5IOfr0aOMvj5BnkNF_OPa9O2XZjWvkdVyQij7NwV6o9k.Q2oTJe0LJDLBgoApEtV6SixBR01p0YQMIRrQBgYWxjKNNIqLp_ODwJpYD9tGI.QDJrEMNMZjOBgyRxjdFFC07o9Ijx7O2xnZUYjdkFEqLRfnQBSNpENDRCjzETs.QJSBtcD5DJK0KRbrMEpkuE9lRAjCqR0XbNEnV7weLhRpS226sEYtKZXbrAqFp.QlDcOwIiIsmEdjtEHljS0QXrUcR5QXLg38S03H6EKO4wCNgAJR0zHycYvIBbp.QFyIMKrGZffrQgUMkdDZAPYUS2X5AIWQJZTfpgaWtjtldKoKRbrUZwUvEcNqS.QuFDT2NUJoiSLZ?cFAKBtkddKAEDjS23khQQpGZPhHRQcaDtsJOK4Q3MDBtS2.QD54JhogCT23oj5k0KRfJDgBBvkNd2KqmFT2XKkJWv64ySCY9S2tkpcoX8Yfl.QjD1ZaxKRbjv0TStD9UqCiJRbhCQQwuE9yEAtHFT010REELHRbpyoq9qjMtdC.QJGJLXqUQUUk8dyAIVEPsyjR1eDN6ICmqQ?ON6IaroT6SyVpbEGkCRbryhYcY.QoEZDdkRQ0iD9MVMPKRvIDBqFlkMsVAhkDS0XnAMIm4QfrqFjO0LDIcQjlKNI.QjdUdIqGZXdiwCavk9d6WGZFT2xHJUQM8YfpyDtS2PmpIGE4Y7aoiDT2XYRQM.Qk9LdAC3bO0oTQMOk9MCVjyqN23GQMvk9UCPH06R2V4KIYO7oSjEG1OyRWoYm.QS8A7EAiqR2WKDEMn0YbKgQiS2NzAoYW8YLhB10O2tRQsYEd1tSBkTO2RGCle.QBhBS2uGKUewKZLZkxDGpkt6MCLmbS2VGZIGlDZPZEw4RtkNthII6FT210RIS.QAysOgu2IQqD8ERWs7YjGgR6NwWKI0wkNdmADShR21HDIURKZjOkBStgk9sVA.QkNzMCjkaS2R2hIKmDZfLigwwwkdTEAj4ET2X7SEKo2YHPDS0S2NyQMOo7QvU) (by decide +kernel)
theorem p16107:∀ m:ℕ,16107 ≤ m→m<16607→Good m:=
 sound_run 500 16107 (dec `QhBqR014jpWMJZZrpBi5ok9MiEiCED.QxRYQUD81yEFFZPdsCRtaEtNZEC7FPgpTQMmip7osjW0ZOpHRXlLjp5kEtaIC.QEtN2EkziR2WaMkYyJBLbKRo0uEt1RAhjLSuTlAkUR6YxQGzJS2R3hgSrHRfp.Qj9sAKQJRvKBASRtDtteGqFBbnyCrRtjaqQKR8YXbhDqR0S4DMSrKZTVHAJtg.QDaFeEo646ShJ1S0JjAccvJZbKEA6RvkzTZCq2bS22qUJQV7YHfrTiOs1Ygwa.QEN91Aq4FT23KMgWS6Y3Ih48OkyIK1ijsNCGOLRfpmgqRvkdd_MBVDOwUGZEx.QtjAEEOMR7WGC6Nvj9EyQP4ALZpy0S0XL1EELI5etu1oocDqEGiSMZ3YnRJxe.QNTp5uEt1dMhSbSmHzAEGRMZHRGQQcgEN9EABUSKWSXpN0PmZ5qEttSDq1kSy.QpWFT2SIBEGoE5CZHhBlUktdKDFF7O0ODJJtkrrxCBy5JkMzsS0X2CFKwJZDd.Qk9lKZhx6SeLkJUMuHRbZJxBGvkNLNAkC7RyWpTUSx5weZmTrOcGy4kgENlhA.QxH7cUP5YTVigwOmy3JMKk91SbDSJSwLFZgSs3IDXjBrR2KiAIQrKRnKjggYc.QIwgkiktM6YCShS0zRAEOR8QvEhBUOQ0DJsqEtdGfnq9OWWZYJpENyMCEjbS0.QrCoZvDt9IKvLBbpzXwsqDkl_Yy5YHdEWjOw1kgYsE9ZICH38S2JSAIGHFJ7Y.QzzAgWtKJ3SIgwsgitkhkEtluAIXUS2WZ0NQq3YvGgAxRyVFCUSR5Y?cj3sOk.QkJRHfO1BtgkNNVEiTqR0szI4exJZblNhiavD8ldGnEBXnPgKOpktMOClmLS0.QEtFZAB1FT2XXJMIMIJrQBQwgWDttIEkzYjGBihSyzWCscR5IXZmB0S2xHLFE.QiDrO2S0BGrEtUJAJX0S2UJ8RtXMZ?WIQQQQENrEAHE7R2PmyAjXMZLLkRQYm.QPXqQKG1YHdsDDOyy0YQwEpKdMEDKN2LDZQtj6cIU064enyw0OwxC4sqELVaC.QDNkhUxLRTLjAxsak9tuUpY9W20IEBGo2rSyzIJIMtIZfroQQNxkdEeEk0LS0.QrR4koE9LVCEVLS20oJElz6YXGiQRNwVmaUqkd1pClE7S00XCBj0KRfpu2oFv.QCCSNwV1JSrkcdeEBUkS2UXqMKKG5uQnAiNpktFuCkiRN0UJRItE86UCs2sO2.QENFGAlVDT2WJiwiyJRbbIzq9iDpdCGkCZLXJyRexjYNhKQJZfnygZNrk9l6K.QVqEiUPJZLfrBy9gj5V6IxLZbnKQhFpjNdpIIMpZnGQQMOkdcdAokkOs2ZZUm.QXJ4sqEdzUGCUCO0TYQ5mjNTZeU7g6Ogy6S2XqEGgXMZfhPTLKnE9jhKljiRk.Qgh6S00XAEGS6Yftw3kS2zXLZYuJRblwFJtmk9slEhB1S0X4hEEN5AjKgWFP2.Q0pM0o1LZbrzXiNrENFSAiRcS234rlUvKZPHiQJWtEdVqAqHUS22KFcQu7YLh.QhDLSytCJscPLRPfIBTOpjNVFM2LRfbMxgMvldd_QBDTSrjt9AEs2QZriBaR2.QyyIIIJHZPjnAxcgEtMFABzBSw3qMEKGEZ?WBwhBjEN8pKE1CO0VqqcekdFRA.QtKRXnHyZ5oEtNCXGHsO22WgBtkst_GDU7R03XzMSLJZbruwoYvkal6WFokS0.QSWaEGrGZLNlhZFnE9MmCHUbSu0XbFIMHZLdEw4EvjbUEI2LRThCgh9gj9NeI.QE8NKCHp9S0HTZYQpFZ3YrgQJpEt1QAuHFT0syQQgTKZ?GiwZVxENNVAklFT0.QE8tOLGFTOU2GRZxjsbEeQJJfjwRx4gkdDZAlkbOsTFo0sEdjpKj40O2yEINv.Qq1sO2qhANvj6FOCi3QHRhkiOwRBgcoEt8pONX0S0UEBsaQ8YLHizLOiziI8u.Qq5ALXiEjOy0IKQgE9txKhCSR030AQMMIZftzmY4ujd9YOtHxdnpgDWvktlGd.QktrJCpHUO0XZ6NpE9tSlDiCP21ZRtkk7E2GDjqSu2KckiyJZLjvApAxj9zJQ.QAhSS22a0FWv5QCdlTyR0OkBcWRKRPhtUxgYkttKTo0ySs2lJcgRJRfXpiYQS.QRMRDdNAq5kEd9VAhBsOU31YQskNklMH3LS0U5zVQr7QfHhg5S2QVZciX8AqO.Q2pJsujp9JCNIR?cqgh5gkaspAsHcS2FyIgULJRPlFQgUskcklEP4ET2X0I0e.QMKJ3YJC6JpDJFqmU8Q7YkzKOy3I7wmEtVhCy6FPsSoqsqj9UESu5IbKjQ0O0.QjN8ZOI2gGfj3FTuXqLgSOLZfrCQIxgjdNGawKRXXnQRtek9d_KKGMS2zoBQS.QqJxarNAyVvjdtBUQ8ILjgTDT0V4rtcXMZbpSWqBnjNFOUv4oSVHyJNu2CoYq.Qx5QfjhBLSuXbZgeTMZLjPyJxakddqAixxNwy4R1ekNNCdnVcK21HBS03KCMI.QL5oarqi7NkxnKNpkbddCpFcS2V60IInJZzICQ5kYD9TBQp6AbllA6S2P3RQK.QpKZftzGSJvj1d_OSKRPTowBpWE981ImV1Ok1pckgjL7UCIIJftVqQ9gD9DFS.QS1IUOJ1QXfmkKS232AcYtKRfZHQ48mENd6GFk6R204rJOKHZbZLRwIpDdcEE.QnJh5QHwRtwjMkdiUMZTPigYUxkslMAF1DTiXoLUURKZTlKABxkkdNGABRCT0.QKKxarxgraxkW9ZKhy6R20J0UQK5QTGiDCOwxGTMvEsEmKhZFP22SoUtDdN6C.Ql2o6UIDUSwW5aESqGBbpPzwckj9MyKpJZXflAStgENsVGEz5S2wXbxe2rQaZ.QFVDS23qbcazKZfpsipFljTd6Oo2QnKAVTO2vWI0ujm1lMrIRbjvzCOpDs8QI.Qk91CZCSDOcRFZxiE9hIAF3sS2XbF6i06gGhCBDS2khAcUPJRTflgZ5kE9LNA.QwTZNtj90AKJKRHfKRDStkMbpAoGsS21pMcQUMZTVHwgUMDK85KtIJbhLQoFl.QQKZ?YIR5Jrk9VEABzyR014QIOqJZbnPmrexjtdWCLKZXnqABlWj7UeORJZft.Qj8kBSqLZ?YIRQUQjqjVEvIRfrUSoYqj9tEU2LZfhpRQxakbtEAE3sS0PX6Ue.QUMZbTkxp5ik8V2ADTqRywXChWPKJvUGRq9ik9aIADiZRsQFBkoWMJbrqgo0c.Q0WSEEGIRfnMgB1mE9dpCwJtO234o5mktjtEkDSR0U4CESRJRHXEABpoj9kFc.QjdNRMP6wIZoRZO0yDZ9okthIAs48S22a0FQL2gOXhxiRs2X7UOp5IDbFSBR2.QxJRPboxDKxkdFyKRqFT2vVAUMvKZrOkA5AtEdMJAI1yR2XKbAnVMZ3MDBpMx.QzlaSxDdEKYNLZ3UIj4saE9bNAG1TSyXHJQQqJZbjvgyNpk9CNAplbS0X4Tkc.QLypS2NlAEWyLZPhlggwoEN0MEuZFT0skIQORKZPlRm4gSiNcFOEtEmMo38Oy.Q2LZXNFQg5uk6tOLDyJOmXFp8mkdlyCOYUO2QXKogEdtlKBBSRyrzAQUs2IXb.QjnDVWPLRbnMQxwujbd_Oy7QfVmB5S2vVAEQJGJrMkQxcQk81ONh1ET21HiIG.QjlCdGX8QXppZ9S2WHBIITLZelNQp9iD88Em1LRPNBwJFlk9E_cGk6O2VJKge.QwGIsck9tdAki6S2MlAESO4YCdjD6SyXUhkWXMZftVW4kokNUZEiiZN2XqbJn.QuIZ7apgQ1iE89RACiSOqSnIBlkNVGNm0TS2zkJMQqFRbViQQUUENLNAkiEPw.QCcNRME9MCZhiBNSQiosqkdkREBShS02orIIvJRPXDhgggkMkpQqG8S2uTJcW) (by decide +kernel)
theorem p16607:∀ m:ℕ,16607 ≤ m→m<17107→Good m:=
 sound_run 500 16607 (dec `QBz0C.QkdlMAoGkS01YCkeQ6gZrRWsS2X7ENMMHRelLQ6NpkdLRGCi6OYrCIVxkcMJC.Qjw8OwRmYUskNUhCFzrW2Xr0JOplDS0qjBEQt7YHZKzZR0TpbIQKGJzUCgp5q.QEdMFACl0O2WGR4iENDRElTiSs2oZcUUMZDfthJ1gE9l_CHF0S2vyAQUs64dP.QrKZXbBwoArENVhKBTCSySHr8g0KZbrOBJFvkc9lOBxqRyKTRQcQJRftvjIpW.Qk9VCNFUSRw3TBEYu4QPLiRhS2360EUuLJTfqRZNxDUFKOIJRHXEhi9wDt8pK.QIAx4iEdkdGK3bOypy4YxktVeGNXFTqLlBUOK7Q7CgiqRqzHLIUuIRjGBQYEx.QMkZYSuJRbVEwAStkdV6EM3zSyz3CMIlFZXNEQ5QrkMthAtH1S0HzQQKKGZfr.QBnFP23XS9kkdlONHEzR0Sm6IIoFZTPCQ5wekrTNEJ2sOyTVQogkNMZAh3ET0.QEdyMCL3TO224DFnk79lQjHFT23lIEStKZHhPzbSvkrlKjH0sS2LlJcWM3Ibl.QEdTdAPYUS2KEZMWuIJbrRlocWj7FWgT6I_aBB5QeWlREKmGZXnPyi5qCXV0c.QhyqR21WCIMqLBThFwZNrEdbhCjyBR2TW6MMKKJfZqwZFtkdsJAE1LO0RFA9g.QsjRAGpHcS2P3agYuK5iGBQoMrk9jZIDFLOq2oQcsEtl6CiR5Mw2kZFxEtqMC.QlgQdxjkMKGJ242UkG0S0SYTUMLHRLVIzJFpkXNuAF30O2157BlE80FAjCiV0.QnkbS2ToJEIP8A6IjwoSsXr8MKT6YzOESLS0W3QMKn2Y7OBz5S2WKTFGxKRTd.QIGRdrRyh1ckd0RAH0jSu26Coa0LRbXIToYSktFdIFm9O0P1xkmjd7EMI6o6Y.QKKZTnR4CWtDIdJSVMZblDxY1iDNFRIGMZLhvUYYUD6DVYNLRfVHRQMWDDbAM.Qjd1ICS8AbVoW8S2RILMKJHZbrTgaJxk8dWElTUO2wFRJpEtddIhzjS2T3pIM.QjsdAKJ8YfnvSTOkRoRkWkNNyAHWrS02K0IkV7QbZjhcS2WZLlUsIRPjLFr5i.QBR7ZvktdJArWcS2V3akcVMJxEBQBlakN7EAEjEPyQSQ5gj9hEKpIRXpLAS1q.QE91KboU9O2iAYUmEd9EAiBDOUXVJ1uktMCfCjyR0XZAsi0LRTVpggosl91Ol.QD4QEULGRPloAiRtkd1tUwoFP0vAQUqkM9lGDE9S2VqsUSM3QbXESLOgOTgoW.QNTYZxD9cNCH4YCRmRZS2ojBYOoFRThvyo0ck9zxABCKS22nzkauJRHZkwoca.QJQDSxDTZACp3wWbGUqRuW3qEKL2wkMCl7R0WnK0cvJZzWlQxRrk9MyQCZFPe.QhRLO22pMBpEmKRAFaFPO1YCpckslCfCC1S2zYycSK4w_SnzTS03q8JKoIZHd.QqRgcekNdqMFU6RwXqBcewIZjMFAxswEtM6UI1CS2UkBYOIFR3YrwqVvEtyUE.QG2QbVnDUS2N2BIYOIRXlEQRtwDttMSKJRfXiggksktCdEw4sS2QWiIn1LJbf.Q1ZSYqEs7MCrHUSyW6kEIFEJPXqhgwgj91NUNLRXpyRx0eEtCVIJX9S2WaEOK.Q3UQ1oDrpAEIHRftJyRSvkdqQGM4FT22XKIpX84WjQlDS226UQQp5wKfom0O2.QNKJ?aIwo5gk9jlGCEDS2WqqYmULhebCgKOrk9UqIHVDS00pAQKn4YbprBZNc.QSVYUukNdyOFlbS00pjYcTKZfjpwgwaEdlOHBRxM2KiQEvkrdGDiULSyVoDcY.QMHJTnyGRFtk9slAkikS0QnAUayLZfXIxgkuj8TEGJJRXnmgoExkd11MK7FPw.QU7Y7QEErSw36ENWT7YzWjB6NqyAIUvEtdyUHmFT22GTgcP4APjMVjS21XLEG.QjN1xmV7w8IDxgR2PHTFErJRPNFQqNtktDZCiSTOmRRwcWkNdGHix5S03aUMO.QyLZnOGR6BpENTZIETqR2T2K0oXMBPlERJ9kEddNCO4sSgWpAEGFFRflmSYgm.Qktt_QFDCOyyEIYektsEADmFTyJDJIQ17YjKkFtSy1ERYO2LZXZEwgIpjcyQC.QjbjtInEZTLBg6JrDNERKK2YfdlZ1S2XblkcULRLLEwQ1wjaEaEFMR?aphAxs.Qs1AlUjdtlMNKRXpTYYApktFSAFTaR02asRKGHZDPCQ5omDd1pEIGZDdHDxcS.QsLZXpMTQWxEdsMAkTET2VpTge27Q3UhVkS22YTFKrJRnQGA7FlktjhOIF7N0.Qpiq5mjbVZeRJRzWqQIexkdNZAijET2XLdeUTLZXjEgwwkkN01MxpFT0wCBEW.QVpj0ew4QfVJDjO0uChNpj9FOOK8QffNxxR23YLQKoERTVlQoBtjNREEoJR?c.Qiw4QvjIsBWNKBbpT4BpmktjpEBRCP0QkIYOk9jNEoFTSywFKIKm1YyQhBDT0.QTIjMMPLRDTiwB9ukdlyCqI9S02yQIInJZXhsVxkUkMLNEC2DT2zoKQKuKJTX.QIHFT0uW6IQS8QrGBFUSwQXAUS0KZLjtEK1eDrMACpHZfLjwaSrksqICiFMS2.QNKRXNBw4wiktclCw6FPuVpQQakdduUHFTOq1zgcSkddWCom8OWQF4gck9tNC.Q3nCYSL7ADdpBkS01IzUSqGZblwUApwkMEZEj6FT2WJT1eX8AbbojaS22nDhS.QUoD8kzLZTVoxiNvks0tAmkiOMLDQtij5EdWw5AOCgwwSy1pSMKn44yUCR1Ss.QFQzBrk9ddCHkaSw2kBoWO5Y7aIE1Ow2qJZxjttCEXMRXNBwp9kktkdEnFsSy.QV5JIOjttMGsKRbdNQoYajtNaQJMRPXGA5Rvjd8YUPJJfhMkqVtjtkJIyKR3M.Qo0aO20DIUwEt8dCBiCSsXTJEMILJHXJSJOpktURAhCSS0IjIMUR7ADJiz6OW.QE9sEACUiR2XbiocULRfpRgp5gE9dqQpV8OYvkxZvEtlZCil7N2OyYcQEtMyC.QDY0O2TGIKnEd0dAomcS2xXAMcTLJzUkxgexkNlpEn08SwXrAEKKJZTlkQ7Nx.Qk9F2AmkyR0RmIYQSMZbhrUYcsD6tGVLJZXTCQgUsEd9tAIWrOoQ3StoErlKb.QhRsS20IBsgTLJPjpRw4ok91WFB3sS0szIYUSMRffuSoweD71OavLRLhITBVv.QI8YvKBj7SySIrEEjGZbKjABxuj0chOvIZDfHzosajb9IOsJZblrxAtgENUZK.QX7aIMHGZXnGR5VtD9aECO8Q7OEpFTyyzIIK1LRfnsTg4wEtcFAsm7RwP0QEI.QNlA1kjt9hkX8QXJihRV2U2CBCmDqNqWmw4qjdjVQRLRfTITZFnktFSAkUkS0.QjjDOyWWQwik9dOACEzSy0jBEOvKZXlwCR1uENTlCEUiR01JDYOp4oCViHtOa.QP1ET2yXD4iSKR7YKRo0ej5Mqe0KZfXCQRtmDtbdED1Y?YGihOOOCIMgkd8QA.Qk991WM38SuJkAEImzIblDTSR02TA0cvIZzSBQJpqE98dAP50S2XaLJIn2gSn.QqRi5gj9ktGkzI?YqgIR2sCZIQWMpSnv2QtaktViElmsS02lSMWsJRflPjIZv.QzLRPdGBr5kktrMCEI1S0yYDdQLIZblKAKKrDKaACQKRLdmBTOpjtltCDF5aX.QlDTOy0UgoeEr6EAkn0S2146kcv442OGixR0QFCUSq6A1QgibOuFSo0iDj6QO.QyYzEmVLZXVHToVtEdLRCEH9OgqzI4ektFyGu3kSwUoIsYxJZ7OGQSBxE9tOj.QrByO0ToQUYk9teAs27S21lCVQPJxWJCgaBpk9tVGjDDS0XIBQKN4YHLgkzS0.QDbREewJZbjmBxgojcUACE6QLdoocK2V4qSsQVRQax5YrQlhxS0UZBkaR8Ybn) (by decide +kernel)
theorem p17107:∀ m:ℕ,17107 ≤ m→m<17607→Good m:=
 sound_run 500 17107 (dec `QvCRYwEaVGPnGsOwt1Y1ckNcdKGEzC.QkyzS0x2KMKIHRflvQQWvE9MRCH1iR03qpQKmHZTlFQggkj58UGkzQjMkgAOe.QExogSktlKBBx4NyXWQ9ui7sEuEtrQAnkaNMoBIwikNF_KBzSO2sRIBpk9t2I.QqHZfMERQYikNdGZl0yR2ujZcizLRPflxgsckslGFizSOWxSI8sj81ysXMZ7Q.QN5QbbszSSyXYDck0LZPbLjwsoj91FMIKRHbJRSRrEdF6KiyZN0MSIgajbEuS.QOLZfhKxKOtkz1_QiyiOc1Za0gE3duIDCqS2uGqYSy6Y?KD3rOkwRoYYDsdyK.QQ6YbEAx4N2VVIItktjdKwp9SyzoIoa2LRzWlgBBvDNNBQMJZ3UGyQRrj9VVO.QkqsZAJ3bO0Sl5sojXlOIrKZTRFRxoaDddOCDERXfLkaBlE9V6QGWET0RWq0e.QB0jS0WabIIlFpShoygUkEcdyABRpS2WoaQez7YTdrCCS2v0RYoWMBblv2woq.QkNF6Go1sOqtSAZvkttGbnmTSytDJMOM5IfFhhrSy15BIK1LZfRlBrJxk9daC.QBY1S0TmIUSrKB7aHCp9kDrltay5Y?WoxqNs0liUaD6CNq27gSbAScOqDRANx.Qk9SlMnUTOuu2IoqE9bdIkEzR0V6AIWXMJbdpRDSrjdjZCDEZLbLS5wakddKX.QqzgAnEdLhGFkzS0X57cgV8wCLhirOUznggokoFZIHI1SyUoTcWvKZfhEgi5k.QjJZXfrAx9mE36QCiixS0wVJMg2LRfMiQgVvkNiMEFWUOiUzwMvkttKjKWkOq.QODBQOrHxSjPQgAxkdNZKCjDS22acYcPIJbZGi7BjEcN6YjTLOQ25jBpj91KF.Qlj0S22KFGKtLRTfkQwosDENGSK8QPTkEcS2ynKYOwKZftySi1eE9ZIACj0S0.Qq2Q7IjGMOORIRIpkdFqEhxhR2XaLhUSLJThJxqJrj2TVSLHZbhJDqNtkddiA.QNVh4iSLZXnQXS1gELbdGk0yR0yHTEUxKZ7MigBOrj9bVMyKZfrTlB9ujJsVE.QuHBXbKg5oYkbsdAh3kS2PlAEGmJZfrFR5JvD98JaPLRfnswh1uk96UGFGkS2.QjYNSIILZ?WHghNtEbEKCIljS0XJDgYN8QLJgg5NsOlQFpk90xWDFFT0MVCRU.Qp5FT012I4eRKRPlux4gWEdiMAiR7NMyRIcskJNCfDW7R014aokTLRTdLFLWv.QOEwsaDrE_OoLZvSkQgYxk9zQCDq9S0XrZUSK3QDLAiiNMzUIOvDs0dWT8Ybj.QkdF2CCzBR2XbUJGI6oKRAosS01I0IWMHZTfLiYYcktrtCrWUW2TZLdIGHEPu.Qk9sRGOYkOUWKggsD7VdOP6QvEAGUS2TJBUSKGRflrEpwcE9stCSq9Ok3qiYu.QlgZBxk8FqQh30OyUFwVvk9rFAIVsS2VqMtexLpWfNgRJtk8F_At3kO0TJrJr.QvJRblRRCGvjL9FEkHZTjQ2qBjEtsZKBlFT0RXJQMqKZHbphgUkjtVWcTLxSh.QEdduSP5kO0WKSEnE5dqGnH9S0s1RoaO4YfdHSJS2ulyEMQ5YmOCTCTq0pSQK.QjdzUUO8QalKR7RoR0BwgRJRffMwg0wE91KPoHMOuTpqYwks0tSF3FP0X2Yku.Q0KBXpwgg1uE9SlACzZR2PlAEMIGZHbqgg9iEHFyOhx6R0WVAEKXMZDVIQ6Jp.QRVhwaEdclINYEP2WTRQKkc8FAoGsS0VpDsYQJRDXpTxcQkddOAHETS2PFB0i.QEdbVGDjSS2T2yEEEDRbdNQJpsk8l2KH4FT025AUSqIZbbFQA5ek8VEAr38Ou.Q1EpIvkNNGAo2TOyUp6siE9tSLCypNwVa4gUk99hGhDCS0TTAMKIHRHNDQYko.QBgxVtkdcRAG1CO0LEQtaE71pAD17OaVGJOxjd9JEFLZfry4QNvEdjdAEEkOi.Q3qZQOj2FSUNHZfhszJSvDIVJYS8APbgRhO2wHokgk91CVD1FTyyHBYoVLRHJ.QlQxgak9VGVCCzNk2FBlsjcFWENMRHPlxwIpktaIAmU0OoP0xMtEt7MAo0iNw.QKIZ?YLzwsakdNmQiDzR0VqDggyJ5adrwSavjKVOeTMZbhsEStajWVhEvKRzS.QwTAxgkNVNACz5RwXHJUkT8wWhKhhR20pMsYtIZLjODJpakddGTyJ9SkXrSQK.QVKBYOtKhShMgY0kEtF_QqGMS0OVhkYXMZjMCgpFnk9d_QDHUSqVYJceRMRbp.QRn40ckNUhChDSNyIS4BxEtcRAhS8OmujI4sjqMGCJKRfhtUooYENMhEJ1SS2.QFBDGnkNVdMsX9O2R14FtE91iClmkSyLlhgiVLZnGiwq9ojzIAEE2odRC48Ou.QzLRLbmCcaxkt0UCiBTS2W6kQKMHxSdJgi5gj8V_Io6YjOE3jS21ZEgo1LRLZ.QVa6oYSLRbRjASRvkNVmKCkyR226TRMN8QPdsgwNw2pIAxkNF6Eii5Qiz4KBl.QLUyOoKBo9sEtcpCoFDO2IjQtak9F_GIItS0QTREeUMZzUGCZFtktttGBkqRw.QBgYQaktlNACT1S03KcEUsrAbPN5YfloRSNyXZLtaEcVqADU8S2ISAMUt4YPj.Qj8CZMr3YPZkQBLuHxET0XLdZUvLBzWnRg4wjNsECK2wCfK08S0XKkMM1LZ3K.QKmcSi1IsFED24ZjEh9S2UiAIGVLRDbpAxgUEsEWEjDMS2HyQci0LZXfqDMWx.QX7LIiyJRfZoh44gENzIAiByS2SlhEWNJRzQBAZFtDIFeWVLZLjEgJ1ckdspE.QktZICkXcS0W3CkiUMBXpyCa1mkdjEAkD7R2X4zJOKLRffuBJBpktldCuZFT2.QxJRLjoQDaxktdlABhET23JcQOxrAHXj44STgDKJkPXYQ0tViIKHERHhLkRJr.QCwpBjE9F6ADS5S0W3REEj7YDToQsS036ERaRMRLXGSIVvk90UACFzR0PXBQW.QiiyN2NlpYWj8MqSu3ATRESxR2VXDIMSLZbpykZ1ekc0UGImDS20zIEOKIZXn.Qiz7S0S2KEtXMZTTngYRtk9M_GikaNytkI1wj8dOWv7YHLhlcOyXB4Mvk80xC.QEzySyW0ZIIm0QrQgm9Sw1kZgSt7YvSDBpR2V6MIOX8gWLEC6O2vmhJtk9duE.QDMlNYP4QXjoTyS2JDZUO1LhGfMxi9kk7ktEHFzR2zFBIIoHRfjuSBGnE9N2E.QCFDOuW5xgYjV1dOpFBfrN0LSxi0r5uj9VOSwLRXbIgYxkjsEGW0KZTlCw40q.QpKZbrTgKKnENsJCI7FT2KDREGoHZXhJATWvD81GKKIRXnqEzdxC208oEN0xC.QENMREFzbOyxAQMmD7hIiTLRPfMzhBjkNVWGDiJNY3pEpokYyEAnUTS2SlIEE.Qw2QErkNTJACiBP0UJUBxEt0pAFo8Oaylw0ejXZASLooefGIZLjGAxccisEUc.QtKZbrSRSOtE8NCJjSaN2HTh5gkpVuOtnkS0SmSQSqFZnKBg6BlE885SJFkO0.QEd9tKM4sS2tCJIGFEZfrqg7BtjsrlIm249ajgsO0WYAxok7rQEGnETw04pEM.QHiaRrkdF_KiFMSuGyAYO17Y7KkQqR2WqsFGLLJFTCwgUSkNVVIlW9Oy1jY1i.QG0iOOwXx4kE9LZGNJFP2P1BStj7tuUQMZPhui5IxjNVGNQKJblK0p5gl9tSn.QsEp9ikNcEACSUS2W6ktkXMJvUBgggcktLhAkyyR0RXCQeTKRzGBgwBjkt8UA.QkZzMEkJFPu0XQSrkltSTjy8O0uAo5uk9lOHhT1OaOWSOxiNUFqDLVhStLRXh.QjNNGSr5gGVgQsS0xXAIQt3Y3GiW1S000JYQyKRrQHigkgDl6YcPKJbrUh5Ip) (by decide +kernel)
theorem p17607:∀ m:ℕ,17607 ≤ m→m<18107→Good m:=
 sound_run 500 17607 (dec `QBg5QvkdCVGRZFTuV6rJOrGZHhpAJpYjslKHoHRfrMB5cxENMFAk0bO02Zq0s.QIFZfty2jWvk91_MM4FT23askcxKZbZJRzFxja1AUv6YTnDa9S2XoIMWxJZvG.Q3Kr4uEtNNCKZ9SysV6UYwIR7KEAS1cEN1tKjDaOyRWxMtEtF2UlW1S0slCJM.QNSxoWkdCdCokzS2TV6cSM4YvMkwBPgVGYQQkt9YGCjCP2XqQElk9dqGCTSOy.Q34IkUULhOXlgoUvk7QEAu5FTy0lBUazKZfrUVi5iktVCXmkTS21ZKESzLZXp.QQJRTbHAp8wk6jEAGV1S0zoDcUVLBCbrwogYjalhayJRnKkgIdxENjIACyZRu.QLLZbdDw4kmjtyIaw5YfZBk6R2W6sEYw4oahPVjS20G7QMO5QLVhBhR0FRAIU.QjsKNMpLBHZrRzBnkdVVCOa1S2XrrNIoIZfllQAFtjotNImEZPbig5goj9dFI.QUDQxwjyUuOLGJ?Upj5kcE9blOiypRy2JBIYNKRTdFQoceDM9RcRL5qMERQUe.QX4zIMI14dpRHUS0U5RYeT8QXhpBbO01pQMgjsN6UtKRzWnRwgUkZFqEBCCO0.Qjgo0cktpEAFFLS2sViIUuIRPhNGDGpk9dWEjicO22VQUUDc0JYQ6QrQFDjS0.QkNThMh1LOMz1QQmkd0lABTSR2WJRIGkyYSTDYFT2WX6EEDUZ7QGBApYwIZ3O.QwJZXjKxxJxE7KhChCqS2VKUcYtLZbTIBq9qkdlGHlTSR2XpBMIPJZ7OmSi5e.QTWZBnjnjtMuKBrMFhYQKk9dCVqH1Su3pTMOIFZftxDjaxk9tObDkbS2VaEkc.QE9MeKFjCOytFJOtEtlEABi9SyVYDIoXMJbRHQwcYkslaEMnET236Mqi0KRXp.QmljS0wkIsavIJXlxj4ssDLZEMHM5dtsiwooENN_AHl0S01pbEEDKJXjtwCGl.QVTZEQSLR3UHDSxgk6MNAD0bS03WhwsXMJflQwRxkD0t2iyJRzMiAR5sk8t_C.QyABRk3I8IcxJhWlPSx8gk8lMAEksSyWGBMWw6ITXiwwO0M0hYxEN9xQjUsS0.QExZOyTJSouEt0VAE5kS01ITpcPLJ?WDAxsqk881KEzyR0xFSkWu3QuEBShJq.QMHB3WkRwRxjitEOO7AJbDzJS0XobocwJJLToj6NrErlySmU7R0vmJQaS8QyQ.QiQBxwjsLdMMJRftxQocsEtd_KBiyR0T3A8iT7QbfMSkW0T5rNQJ2kS0WWJcW.Qka81ArWFTsHyQ0gTLR?arzwJtEclGTH0iOqRB44gEc9lAiC7Rk1IzYStHRPH.QznqVtEtd_Ai07OmzUYUYDtlWISKpiGBAzFtk8tQAE6FTumSAEMPLRbrJDKta.QyW6kWTKZfryFBlkkN9xQMHcS2WorRexJZfpkhTOvk9lOVomrS2TpLEnUMZXp.QVHTwgkN1MEHVkO2yUJMxjtNuWN446IhiaS0VYDUUOJZflxSoErEd91UBhJR2.QiE7R0RnBYcwJZXjvApoejNN_ILMZ?OFgIZvjNDRGoGZHbkRQUSEtMmOFzZN2.QMkQ1mEaNRAKZ9OyPUQQwE89VCkEDOw3HxccD9IAWQ6IrEgjiN2PEBpgkJjMC.QsJ5eTnRkWtEdrIAo2bS0sVAwmU8QPfJBTSuRohsgxJR?cBQoBnEtkMCi48O0.QjM0FClGZfrwSiFlj31GDmKB3IDQI5kE90QAJ1ySM2aZwcSLRXnIQYJrj6lpU.QjgJtaEdF_EDE8O2x25oYkNMJCEzxOcxlRQskdltAo0iR2TGRoawJZLfpyqBl.QIR4sYFtrxQiwwsqEdDRAn18S024CMKHKZfVEQgkmkdMFADosS0SHJUaVLZXb.QhzzOW3nhUMDdbFaOIBfZjwQ1sEN7IAN3sS0yESUUV7QHhlxJS0MVSUOJHxWh.QEj9S0W6LUMtpQTJNIZfpNVQYak9UaCBJ9O0zoyoWk9l_aHp9OuzSYUUEt9tA.Q07wOlHo9S0JiAQeRJRPJjQQkakN85OCSxMuu0BxakNDVAhlLO2XE5Exk9tmO.QPmJ4wkttOZon8Su1X7wgTKJTlRGxgmEt0xABB9OKz4qkcE99YAqX0SsQyQES.Qxjxoik9UJCsnsO2JBosmktqIABEbO0VoDJnj2zRKnFZ7MEAaSxkNdyKFlkOk.QSIBEKG0QrIiVsSkT5bQMM5I7UAxEP0kRwgcDdlFO1LRHfIRwcQE90dIFDKN2.QJQQQKEsNyAihJS2RFSIKGGZThORYUajL81II8IbZpGFP0XTA9gEtV_KiTTS0.QE9sQCBULO02VJMWE9pEAiiBR0tUBMOJJpanoQx0kE9tSBJocS2uyIEGEGx_a.Qk99RABxRO2tDgwcjttKGpFZbfIwRtairIYvk91Gfk2kSyLFyYkVMRnQFyaWv.QjMcEULGRftLQoJpjsrIUs24VfDBiRuXbkUOrJR7WHi6FnjMFSKQJZbNERows.QO4Q7WDBUO0W4QMpkdtZEhi5MwzIYxckt9hCml7R226EIGr3gBXpAaN0VpKOp.QtUh1gktdKNp1jS22ZM5g17oZpBTCS0OGRsgyJJbpFSQQiEtEKAm0SSgyXRoY.QEdE2AFELSyXL8JOt5Ifjqn0O0R4QcxjdzUCN4oKhM0LO2wGbUQjZCRQsGZHd.QWJsYOxJZDLiQJBlkt6YAmjiO2pTZexjHkRIMHB?WnRpFpkZ9YCBU7O0Oi4Bj.QEbchABhBSuDRAAnVLp2QniBxck6tOFJVbS0RYLNQLGRbpNRAGnE9lOBkkyS2.QKnkSw03JcQRLR3YpQRtYktM6IkSKO2oAwIrk91EAGGMS2U5QMIJKZHdIgqJv.QQLRfMlha5qjt8QCF8Y7Ymm0OquA4BnEd1hAiBqSuVHL1eULJXlFQxMrEdtxC.QpSQ4oDEUEESLZThqjDGrjSCVQw7IbjMI1SwWEBISSLJDbnC5oiCjUkYjdCBQ.QlA9SyQHyUOv6YebEX8Sy05DEayKRTbqz6BlE99dAmEcOy3aMAxjNbZUPMZXf.QQyIexEtsMChBiN00XR9sEtEyWmz6OeMRYQoE4MyIrosO2y15goj9U6Mz7Qbp.QklTS0QmKFOL5AffHzBP21GQaxkd0IACTCT20EBMa0LRXLkQxNpjXcVewIBfn.QjtUlULHZPZKTQMOjtjMeSKZbhOQ5Irktl_Srm8SyXbtUm1LJbpjAr5oEdtMC.QAzkS2vmCUOpGZPfuxi1eEtKZEimFPeVXZ4gENdGAnk7S01HrIKKKRTnFhg5q.Q2lSUSMMJPdMggYsEdLJAiBJRmWohUqXMRPdGQCSxEtCFAEkkS2SkBMex5IuG.Qg0qSe1ZcVMnGRDfMCpscD9VZElKRXntlwwcEN6QEhE7S2w3CcaP5YDdIUiR2.QS7IjOBH8SyP1hIMMIRbIiQJFtDtNAGOIZDTFg5kgkaFRAFzCT2X4LFGG0QXf.QkrTZArHkS0XmCUeSKRXRnABtkEMFOCGa1OyrCwoYD99ZCnJZ?OGAaFxD96Ii.QE9qICLW0Ou02YBxEdEaAkCKNeTG4RtkdkMADyyOqLEgkgkNdGNCihNkJThYc.QW3RIrDdVEQ2bRHfkAA1eTLRbrvzZ1ojtaAGk6wMhjwoQ222SJKGFZfrwhQNr.Qks0RGjSqSy32qEMNJRTlqkY5kEtt_GhEUS2WqTQMLJZ?SIwIpYktsVGEI1Oq.QIgQxaj71OMtIJzWpT5InkcsQCl0qS2uiAcQwLZftJAi9kj9VqcxJZbjrEyFp.QFm9SyV3RMIMHJDLigcexjaEFIQ64_WKmDT23ZMggULZbPGA5BljsjpKnEBbh.QhQiS2zVhkYxJRLLCQh1mEsdCHMHFPc1nbQcj88AKrIZ7aIzowuCrNWUkdMVG.QkNEVCGmET236LYOoEZbpKkBexEstmCHHUSyynIocRM5dNkApYqjdLdeR8IXG) (by decide +kernel)
theorem p18107:∀ m:ℕ,18107 ≤ m→m<18607→Good m:=
 sound_run 500 18107 (dec `QEwApu.QXbb8iS6IfnAxAOc1lZQWDMkRWwJZfnRA7BlDdjEWT7warUxoQ2X7bEIGKZ?c.QxHg4kEtrdGBzDS023BMOrGZfpzkQxeitNWODaTJCFJRXjJigYxk9V_EiFcS2.QLHEPaxFKtoE9M_GHl7R2WJ0kUsJZzWjwgYQDUiMG0K5apIxIJrk9VGHLW7N2.Q17IfRjC0OwSISBlkd01ArG8S2yXBoWXMRPblggcuEMclIuo0Oq1FgMvEbllO.QrEKQQLJZJNDxJNxjlqEM1LZ3MBQ6JpE9lOLp4kSwQW6Ajz7AySCU6SuVYLsa.QE91KZhjFPux0IYOjtUAeT7YLRnULOYX7RssEbEaAiV7R2uTJIcU8QTnCSLSq.Qu3QTZnTaNyTJClckN6EAlDzR0WjAQKn74KLhTLO0rERQOjtrRE0KRJfNUKav.QQ2BEKv7YDZCVEP23GzceEtrxKhVsS0V4ClexJZfhLQS5gk8d2GGFbS03DBII.QBhEP2oDxssEtNRECiRR0X6MSkTKZXpx3pJvjd9IIOJRPbJTApaEtVGNizKS0.QQHBEGFERLfkhZ1mENFFAmVLS2y3KYUPJZbhLQYUkjohAK2Lxet1mwApkddGH.QmjjS0VnIMYSMZ?SmCaxuj9SAKPJBbhuSIteEN91GiibS2XbtJGu5I2Ggg7R0.QKSgNpkdddGI1bS0WaBIUsIJar0Dx4mk9NCduHsS2w2CIGpFRfMERa1okrdOC.QkLJ?cJiYYwEsdaApmTS2VqMYU0KZXHBggkgEtdmOkkyNwR34smDm8IMLKZDZ.QsTZIKRLZ?WpCDGnj9xEGuLRXnHi4Ipk8VKAmGcSoriIoYSMZPPEwIBvD68JE.QO8IVhkSKS03KZYcRMRftRnRVvk9UlQvZFT22ohEKtKZXligAOrE9LFABRiR0.Q0GTFEmDBDdsRp5qj9NqMPMZzWKUa1mEtsxABTSR0PXCImULRffnwJStjdNdM.QBUSO2RE4BljtTNOJHRHbLEa1qj7kNMNHZPljgZavl91iMgQ5JrE9ZICrncSy.QqIRelPXABjE9t2MHUiNyzoyskk9tSZBz0OqXYociE91_ECFbOMSYZ4mk9tSh.QXqTQKtHZjMCQq5skdsdML3DOqmRw0eE9luGkE0S22JMdWy7olMCCbSyU0BYS.Q2qMpi17wcIBSTOy3CIkkk9tCfmlzOwr0RtkDs0lKHGR7KEgJ1kkcVmMRJtSy.QWZ0MIlEZLhuQ7FpDDVyCk346WAV8SuRXAYYuHRDXjgJxijYlGGl5YfdABrR0.QCEJfjjQqJpEstSTkkbS0WWBcSX8gKdqT9S2ujBscxL5_SmxDaxEcFZAqnkSw.QyGCwcQKZblKxSOvDXsxOI3YfKh48O02ywoiE8lqGEV7Os1ZSYoD69ACsqACb.QzLRbjHgwgak8hIAjD6R0VqEElzLZXZLxqBlkNqICjzbS02jREEr2wOTg0iR0.QXZLZvjNFRIlIZffNAxkgEtM6CDTCSww3x0eRJZbpRw6dxkd9xICTbS2xDJEa.QswTS004QMULGZXnOlISxj91eKHHZXjMxgkWDqlVWzLJ?cnBp5iEdFOCoX8O2.QOMZDZog5gejIdASxJRfnvTYMtEqpQCmE7R22XjdQJ1YbJABSR0X7DMMM4Abf.QTLRft1GpocDEdCIwKZjIiwi5qj61AGSLxWIBQoFrENsEAiRjOWPBQMvjttqE.QvWiQUPJRDbMU5Jvkd9pONoEP23aItYk9jhAFzpNsTSApkjsrBGPaZftVaUMk.QWE4gwE91_WNo8OUTX7oWE9lKChhRO0vWJwmjq1RInLZXGBwgkcEN9dEC3kS0.QCFFT2XIyEEj2YHbAF1SuV4BIQsGRfpyTQQwEtdiOsXUOcMDJsckNqQAuoEP2.QjT8S0wWBIGn1YbdM50S2MVAUSuHZDbrSi9kEdkhAh1jOy3600ujakAGH1QnQ.QzLBePkgxFtEttGfIFDS2VZr8o1LZLbMRJ5mjN7MKM7YHZkB9Sy1ZqQMw5gaR.Qj9KZaVMJHZnScexkaLVCBS7S0IThIIGJZbpPhhBxD7zIKtHZHPiQx9gD8VGM.QC16N2w1p0ukblGBokrS0SHTRKLIRTZHyqBrE91aKt48S236TIIJLZPhGCJBl.QkttlMBVTOM1ZMBvjr8dEkCZSTngDSxE4khMH38S2V6MGnULZXdLU4FrkdbVC.QkdVCVlX0S2rkJgcSKZ?algyFxk9dCLDCaF0U7gWGBDUSazTJIMLJZDdlAcav.QkM9tGJFkOm15RQgk9NWABV9O2zUJQejtkFK0KRTNEhgkkE9deCEzqNeQmxAl.QqFZVlPRQQWkNV_YrHMS2Q2CQOqGZ?apiaBnEN8tKBSzSy1jBEIyKxKhKjgUW.QTpDUOJ14GZoD8S22Z8JKHFZzUCgAxck9EZECD7R0XoLpav6osOAH8S024IMI.QXMR?YoxR9mkdkpQNYsS2TIBEIrLZvQBQRxqj99xe0LJfrugwwcEtjREBx6Rc.QjylMEI7QfTE1ET2zGKgSMKZ7MkQ4oWjNNRQuKRzOEwRSvkMDFACYFT0qkJ4s.QDlVlgTKZXnyG7Flk995UlDiN2LRgFljNFeYvKRDXHTUOvEtlKhJ3sOwToYYu.QjDDS22IU1cwKZfrQQgkik99UAomrOyyYrEvE9NVAP7FT0xjIQKIMJTlmRAli.Q07AXnJErS2xjBIYV7YLZikyR2NFBEQr2AjIjCiRwyXjAj0KRXnrBUStENiMA.QQGS9sjdVuCCGZfnukw0wEdNhAnItSkU5bpavJRHftggBjErbIAlTzS0LEBci.QkRAYc0LZnOGBBOtDt9JMoJJXnpCDOxj0pAOs6wORnzCOwsAA9kk9dGZpHMOy.QCShR2LEBEeSMBft1zQ1gEtVGVHHMOo2RQoYDd7YOPLZfnyIxFrkdN2IGUjS2.QW6UIIQ8QbZjgBT00hA4gzKRbdCAJZxEt9RGkDqS2pDZ4mUMZfbHQgcckt9ME.QPKRTlFAbStkb9VGFEDS20oJ0iVLZrQHSy9oktNyAiC9S2OVRgiz6QfPATqR0.QVZ8hSu5YXhvkTO2u14Rtk9lRADyJS2xmAgWuHBCXBQgsuE9tSDkk9S0sFCwc.QuFpkojNcBI0KZPZnApYxkrtmIk2EPuuTYkkkMNOCjT8Sw3TZMQT7QvOjzTS2.QCF8SuXrDIKT7odRBBjOeUVqJnENTREBxbS03qyYOIMZbrRSoFpktlmEmjqN2.QOKR7SHQa1uE99JCqokS2W4RAjT8Q3WjyJJuowqS2zyQYQrGZHhPywgcENENC.Qu7YfjKFtO2zmiockdFFABBDPsSHbcuE9lIABy7S0RXB8k07IbjmH1SSX4QUU.QmjiW02K1hEsm7Ry25zscQKRbhvWgsikcTZAq2LOYoChwqkdN_QRq9S22K1MS.Q0HJoYuHRPfCgy9ikttCXElkS00VJMSS7YXRjAFT2L0JIMOIZrSHwIJxkdN_Q.QlqFP2uAYoqjNUhEmKZXIBg5skkYsxWBFrR0WnSoW0KRHbnigYOEtCNCP7FT0.QuQYUSEcqEAH1TS03ESMSNHRLjNUS9ok99xUO5kS2XbFGEJIZfbFywwuktjRC.QwJ1S23qCIGL2YTJCRrO2rCIwaksluEC2EP2wEoYSEtrxAJFDS0pTJIK2LRHf.QiiBTsJiIcQKGRTdNUxcxkKVqEEkaR0xXDEGlVZft1JLUMpLZftVBh9ukt6UI.Q2qLFEpHZbbCwo0ik9bZAhipR22KKUOq3YLTGV1S2zSAQSqJJ9amiAJxEtFuC.QOQokgEdFGAnFrSyuFCYWw4IbpDBqOyvFQJvkttGXrpFT23aL0gU8wJLgDFT2.QkipN2xXhAxk90UAEjyR2Q0BUWuKZbViQoQrDst6EEHRbltj5kYD2NJmWMRHh.QD99hOKHJ?cqxBaxDdNdm0KRffuWTOvE91CHn2DS0TZEkUTLZXpwHxsokNd_c) (by decide +kernel)
theorem p18607:∀ m:ℕ,18607 ≤ m→m<19107→Good m:=
 sound_run 500 18607 (dec `QNw6Fvkt0lElEDOiMERJr.QksVuSFqFT2wn6UQJFRvSnAS1ok9tShDDSNSDRg4oE6dGBHp9S2PUAIQQJRPd.QxigQvkz1KRiCFTwqTAISK34CZn2ETuW6JIKIJZHftwosiE8VqKIWjO2tywAx.QjZEiOMJZPZJ0Jxeks0pKtH1O2QmIQuFttGhAyJ9gkN81EBSRR034TFMoLZXn.QUZ0cayK5abBA5Qvk9NeCmjaR0WKDMKN8Q?cHxwQsW6rQg17Iffli5M0RHItY.QSXQIrk9MCFBB7R03ZcIKHlY7UWMBfjkQQMrkdl_UjjqRwN2aMKN3IfthySS2.QWpT0cE9tSGiW8O2SywoWEt8YEij6S2yITcQs3IvUpiiR2Wpjkgz74gOhghOy.QtUzBpjNdBQJIJ?QBwoApjdcNCNMR?QBwSWtjL9UGsLJ7aq0J1gk9tKdKZ1OW.QjTjSyQGy4iy5YqEB08S0riAcewJZfrlApYWEb8xAiy6NQ2KqwojnNSQQJZCd.QXMRfrrkYQgENshEIWDOwQWY5qkqdKDmkaOonCwkuEV9VAw40S2VqpMmX8Qbh.QktlhKmY9Oqymh9kkjMmAFVETyTmIEEo4wVfJicS2V4JEEG8QTfOjLSo05KQY.QtRa1ck9tGRkyyR0x0IMKGMpWfGyBBpk9iMABhKOytAIkWDoltSqHJPjQQwNx.QkT6Ry2qBMSu6Y?crW0OwsFqcgkdN_asH8S2wXTcQJGhahPSoAljN1IIoJRPd.QM6FP2ERQ8uE8LdGPosO22FIIxDdjRKX8gafOiBR0W4DEaOIRbrrApsYk91eA.QvEq0eRLRHdmiAKvkZlhAByEX2XLNACDSpNuzUJtaktdyICyiR0S2CQYO6oWh.QkdFNCljKS0XqEiaQKZfnFRiWtk9sdECk6RqQ2KNUrIZvMlABJtEddKVCCCS2.QEQIFrENqMCBFDSwSnCVUt6QLhoyZR0myIEMJMZbfOTUOtkqtuGEW0O0sFa8i.QiTiR2W5bVgR5QzSo4sOqSob0kk9tySmEcSyQV6sYQ5YHfE0FT0v0AQWNI5Zr.QjWtJMzLZTGiwRFnE41yACSpR2yIacSxKRHbpA5wgD88pIpFZXnwQQgqE911A.QRyocUktMqIlW9O03GRUUEsdVCilkO22GRYcENViEH0aS2NmawaSKRVlCQwBv.QT5rMvja1QGnEZHTniQtgDLLRcU7YflO1SOwR26kuEdNuUG4ET2MDBEKmHRXp.QCixOKS4BZvjiEqSvL5etSTkWtEtEWCuJFT2mSAMIqFRXpQU4wmkd1dKEDyOg.QQkBocx5INRiyxS2RUJMKrJJ7OCAMOrkdhICEU0S0WjAIOpHZDfMjTWxEmNRC.QiRZR015BYQ1LZfrLRYxmEqFqEh38S2qEa0ewJxZppw4FvkaluSqG1KcxlET0.QU5Tpc17AeLByDSo2qLUY0LZLjOmCOrktNuGEjFTS3Kd_iTLZXJDQjWxEdV2A.QRhg4sjm1hGEHJbZJQ4BvDdlAcSMZ3SnABxuDKkhCOKZLdGxJ1sE9tNAHEUSm.QMl5kcj9KdauI5_aIBZ5sjjsQYN7YPEhQxSw1nqcQXMZfrswYxmD9jAIIIBap.QzIM1iy6YzWiW1Sq3aMcaOMJObJxiaxjMLZSt7g6anQROqqjI4oj5RACEGRTl.Q2KN0qjN9NIpGpuQiAhJxkNtlOS7FT2oSAMWNIRjKExIxmDtbECP7QfbrlbSs.QvLZ?YDwp5iFdTREgw4kmj5TlMpJZ7GiQ4keE9E_GiBDPmqiQcsE8FiAkiRO0.QBFbSst0QIYSKZbpRi5wcEaTdIOosS0SnS8gyLZrICQSRrkstGBi1TSy3J0Fa.QwLRTbMjDOpjNrAgyLJfpvCJKrE9ENEqVzNuM0o4qDt0hKGJZTVohsexktEdC.QSio0ikNcpAtItOoWGK1wEaF2ACisS2QlAQe2LBblMBBtqkdN2Om2DS01piUa.QFMRfVnSxwqEt9tCLHFP21Y6kmENFqQBTyRaohAcgVMZHNDwo9qEN0JAIlkOY.QqHRLbkgwVxENFVEnqFT2TH6seS7oeEhVzR21pEKIQqYLFF5QXGCSZS2WaEFE.QE0iR0nCBgUMHZfjHRYQqDmiIITKJfrwiYgwjsSAOJ2YRdAU7OyS0pskjNdyE.QuFR9gk9sxGCl7R0JzAgcRKZTnSwZ1ckKslCFTDSyXpKUgULZ7WKQgJxk6rxO.QJMBDRERBtmEttSEkiZS2XJZUUP4gapFxiNiU4i9wkdEeAnEzS0pzI4e0KZbr.QPK5OfMFCOpk9zhACSBR0UIyEnVrIKjjIZXnLig4oE99YAhBDOgRXYUsjSVeM.QN2ZMQKHRzQBg4BjENTNELm7R2z0IYUuHRXjswo8gEoE6GK38O2V0A1cjj7US.QlLRbbFhh5kktlCFI1bS0TZbhUN54KhjFDS2qkAQUuLRXTlgh1gEt7UAH28S2.Q04BEEE5oZlhCaR0vTAUMoGhetT2p9uE9MaECjiOoVmBKrktDZGIFDS0xiIEG.QDcVWkUMJbdIw4gaktUREhxJKkymYM0WXgkYktUVEBhxO0xl6AjENV2Kp2LS2.QFkCS23ZbcQqHRfMFgpZvDzVqIpLZfpyhYomE991ABRxQ0WIiMK0KZPNiQZxu.QTQaSvE96QEiRyS2T1Asq2LR?WExwFlk9lOViH0S2JTAYYSM5epv1ItYE7l2E.QE90lALGUS0OlB0o17QTRlm0S2NViQaPJRLfOCpkek91WTn1DS2pDJQMKIRbr.Qj3lODDEZrSCQ5kgEcVGAhzrSyXLDUOX8IvUCBxQ0LkBQKH1AapSUqN2TZRMr.Qyo4kWD9SREjGZblvT5MrDt7MOIJRaryFq5iE90NEGlrS2nSAYWQKBTfsFMOx.Qj9NKCFM5ahKQQYWldlGRg10exktVOCCSzRoRWZsgVMpWluiB5ok9leICUCPo.QpKJDfrBRtojXhMUO6ADfIi5Sy2qBEi27guMC3kO2zzIYUD6NeEEIBKXjQw0c.QnBJpiENtVEFUsS2XbLFlVMZLfsyISrE9luQqHFTy26b5ey6YLVJH9S03ZEUO.QjYsEIlDxdhoQSBtE91EABU6R21nDYOsGRfZGRwcxEdFSAmkbS2VZ8UaxJZPV.QBQZSrk9MOCH1LOyIjI9kEdlZEBR5Ra0JiUQRMZfhOzRtiDmNREvI5GToyh5s.QE9UOEDj6R2Nlh4m06YzQiwzS0WpTEO0KBTHigggYk91RGhRpS0XZMQULKBbP.Qy2IwgXMpOdtxgcQD6xUEDJZ7SIRogWD91IGk3QfKBhJS2OWCpWtKJHhsTYcg.QQ16R2UJjEWsK5alugZ1ejkllUM5YTXhBhRyskIEEGERTnxBBxakNVKCjC8Sa.QNXsOyWThokkt0xQj0bSk2IUYWNMJfTlghBnDcN_GO4Q7OCxQR0wHDESr6Yfp.QVLpKRBgYAtD7TZY17QabMYkO0ynIUtk2VmCBSxS2nhIMIPKJDZKTSFpks95C.QlmzS0PXAckV7gOjjzyR2UpzsawJRThMjY0ok98tStqFT034LoYtXRfZjAAto.Q2LRfhGRwcWEsdyUlFLO22Xhosj5NiS2LRfhmQYIvkd9hCLnFP2OBQMmEtMeA.QDbcdSKJROPjQq9okdd6YHXsO2SGpoWEc8dIM38S0MTZEIG1YXbLZ9S2WqA4g.QnocS03qscav5gSnIzBT23IJoauKZ7UlwBteEN9hODihR0V6BMOQMZLVoxg5e.QMIRfpyhQxmj8EmgzKRLfq0pJrjt7ION8AOXAxISwWaMUaULZXluSKKtEtVGV.QBkqR00F6IGEER?QjQ5gUk91OLCyxS20jJIQqIRDPDwZRvEttSXn1zS236ZEI.QS4RtuE6NZEiZ9S2Uoj9gyLZvUlxQxkE9MmAikbSyXb0JYOLRflmwgVvkttVG.Qk7VOCDlcS01psNKGGJPdEgRFpl96UCgDa5wjTzEKm44ZCghyR2xESISMIJfr) (by decide +kernel)
theorem p19107:∀ m:ℕ,19107 ≤ m→m<19607→Good m:=
 sound_run 500 19107 (dec `QnUTS2RSAQYRKRKfCgaNtDslpKnFZrSmABZx.QsXcS0VZMJMHGZfrJgaVxl91WbqxBtkkrVaCBTsS2TmKQOoGRftzBp4eEdVuC.QEtEiMhzzO2T0Q9wD8jAEkIJblkRSJnk99tOGVjS0vhIQKsI5OTmSRaxkddCB.Qmyw0wktVlMN58O0ykoNxkdhMECmcS2yYbBpWMRLdMVaBrD69RUOJJLjFgq5w.Qk9lOjr5FPmy0IkukNdKRDSpRu05IkYOIRftTUgQtk9FKAI16SszXjdWyJZrQ.QLlJtaEalCTDSZR2X2SgWv6AVGgF0Oo2og0gktspMN5ET0t0h4oVMZXLDQYQM.Qj2aIIyJZ7aLiDSrEtVGhk0iS2LVqgSsIJHXlAr9kE7slKnlLS2XYAQKvLBDZ.QBB5SwMERwgxLRbpSSYxkk9dOCuHcS0S4KVgzLRLVGRQ1sjNVNaULRKXKRwoa.QnWUS0u2BQQtIZXLDBS5kl9tObGCjWxk81GXBBBT2QWCMawKRbfNgQxkk9NdE.QT0IEKKMZjMBwwksjZDBIuHxKTBwokoktFNAJV8ScX6AgcwJhepTB50cEtspA.QD06O2VX7Bxk8dICDF1Ou1oKgckdEmEFzDSu1ITlaO64RZpzzW2XLFKGlD7R0.QwJZzUoT4seEstOVqlTSo0JRIIJ3ganQWrOuRUo5gEtsQAiRyOYLVKpeE91Cd.QrTAUUM7gWZrn0SyPDBIGFzYfjAi5SyPUAgaQKRfnq0BBxk9VhER5kS0U5DgU.QLkq5giZFGlk8TdMl5FP2pzocSk7kRCvo8S0v2BoWuHZfnDRoYcEnlmAn06Sq.QsJZDTBQYokk2dyQMI1OuVTp8gk9klCG6FPY1DI5sktVeIkUET0yYjNOqHRHh.QkyxS02a7EIoHBCdsx6Nxkt7MEBzCTux1ZQKOLRPbjQzNvk9dqQmXUS0IzQUU.Qp1YPZC2zS0XIRIOqKZ3QBw4ogDW0NKyKJDdthxBxDWVFEPI5CHCQIpkktlhA.QERYQck91_aNYsS0J0RUMHHZ3YJUBxaEN1xIhxxR2Q2qUOJGRTVGSSFpjT1AI.Qk9tCfihRSaPyAMKoKZ?Sogi5iEtbpQD3FTqv2KJtX8YzUEX1S0RXLIOqIZbR.QCiZR22Jr0cPKpettRQYmDacRY1LRPPGii9ok985GLmET2X6TJiWMBTlPnaFr.QkhAMISKBOVoyAlukJ8tSCSxQ23nSscQ5QaXCD0S2qiAIWPI5SjtgocxErlyU.QGRSR2zHiIIG7QfZAikO2lR4Etk8TZEBB7S0yzAkWPMZbbLRh5kEt9EADIFT2.QTDJEKSKZbbJA7JrEsl6SlI1S2XzIEEsGRftNgoowkt0dMhSyR03XjIIH7QPd.QsHRHfMgy9mkNN_QNYFTS360QKNLZvGCAMOrENNuOmV0O23IwZxks9lGB0qS0.QEkVVEqlDP2nC5JrE4daADyJNoWJClskdUZAoq9SoWIaEe1749cEizSy3VJQU.QoX9SyxnKhgVLZfjHwR5wEtaIAljrS2WYKcSW8Ibr0wTS0OUJIOoGZbhqRYUk.QOLZfpOxw0cEtKdGjCKR2QUBocQLBLhLCsavj7MSKo4Q7UnjDT00IBEEL2ICb.QERQQsE71qCEUaJ0qAiOSW2IseitlYuEdlOCiiySwV5QMIl0AqEhgIRsWFRIU.QQBQ8kkaEyIL4sS026EgeVLZHPFBr5sDd6YMU7QPXFxLOUzoIQcj3cdCFFRXh.QtTo9gj6dGDV7Q9Skn0SyPGqIYxJZffKTgMxjaUVEmGRzWJDBFpkM0xEH0bO2.QE90tIhCiRyzIzUMKGZHhNwZBpENVaIiS6N2T5icSENlVIhUET2N0IccQKxad.QKokS23JbYUOMRXloxRtuktTlGjVzR0XakIIGFZHfqC7Rxk6tdCuI1O2FRQwu.Q2powgk9NRGIlFT0xlJMOIFZ?QGww0uEt0xWoWUSywHLIOoG5arjQJFlE9lKH.QGURbpPXx9sXMZbnEhokeD5khIULZfrpigYkk9tSjsGsS0LVaIML24IjlSiNi.QXU4IpE9SlOG4sO03azRtErzIAp1ETwW6kEEkIZbrNgqFpENyEAkD6S21ZjEG.QJEa5gENVJAhRkS23ZERSLMxWhPBRtcjlKBIqJRfhtgQtkj9TdIJ4QXJCBjOw.QPKZ?ctyg5gjprxaULZLjMQI1ek8EeAuo8S20jAIONKRTltCUavj9zNQNMpWf.QEoEeIDSDT01pyEOTMRfjNQxBtjNVRCL8QLVGjCTs1nBIUQJZTbKQzNvjpNOY.QiAKS03WCYYu6gCTlQ5M0whIUsktjVIl4sSyU1pEMnHRLhuApdxCqU1gidFuY.Qk91JCDipRq3YbIaSKZrQFQx0eksluCmD7O03648kkbVCBGG1S2W6UISw4QeN.QIga1qEd0UADyFT2XJEseQ8QfNgSaR22mC4ex7QPVDkLS23pBEKNJBfVDAyex.QWpgFnD9sIORJJLjDBJBvjsNiCT6QSZhSFT234DEQ17QOVmw5S2tURMIqHRbp.Qkg9S2UZMhWTKR7UDQh1wjtNiUUMJbfrBBpkkN6MCFqFT0VqKIII2Y?KD2sO0.QlDKNyXaU4sk9KZAHGMSgW6BMW2LRHhJRxkgkMVCPqFtO003oYojLtQOK5weL.QHERzQGS6FnD81RUzLRXPBwo5kk9cdGGEUSwVJCIgS8YfMD4EPc0ZC9uk91QA.QjsIAo2LR7SBQ4ZvDpZAEmHZfjwwBtgEtVuSI2TOu0SQQwEdlqSoJ9S2XXLJI.QnwIS0V5aMsXMBXhHgRWtktdyOrJ1S0UICgmV7o2QDiFT0WkJMKwJJTdEwoBj.QEN8VAIlETsujBEGqJBPhKj7Jrkd11EtJ1S0SUAcaQMZTEBQZ5wj28BaQ5Y9W.QjbtNQS8wJdAzpR0QVCZONIZbTjgwoYEtlZEhVcO2NyIsgE60pSuXsO2lRQYQ.QrSbWvDdF6EjC5OjrjYexj8KASWMRflwFqBvE8F2ATaFT0T2pYizKZPZKQS9i.QO6YLjoAJNMvGakkjdMAU0bRDbKDIIIpGZ?MDRAlcEb1dMEq9S2WacFGFJRTh.QktV_WEWkOy0nJsqk9SEAiZ1ScTERoe1LZ3SBgRFtk8lGVHG1O2T3qokDIEBU.QKKBblu1osYkNDdMhRZRM2IbQgVMZTnvkBlaEN9ZGNnET2xnRQQuLRThOzi1q.QDNUEQMKZrMBgo4sDJ8ZCC4IbLjgrS0wGyEm0KZTTkQgYQE9LVEkE7R21ZyYQ.QOlR0mV7YDTg6FP0UXKcek7rlEL2LSyWaDQOvIZfXlgiFlEttlKupFPqzU5ke.QE91RACEbS225DskWMR7OkBRxsE9blIImET0tTAEaQJRLhuVxgUErN2WjiBS0.QBga9ikttuIBCMS0zny4oVMZXpSFi5oE59JAF2TS2W5iMW2LRblKQxciCmrZv.QGwiWxj91NOz6wpOBykS2SIBIOI2QXfrj6S2ojRoYOIBbKBwZVtDdMZGULZeJ.QJDoomk9rhEBCqSSXblgiy7Q7SjXcSoRW6ccx5IHhlwoMgvD4wcjdrMGEKJHV.QEzJRi1pyoiW8o2WCkSS0S1RwgxKZflIw5JvE9dKfC00Oo30RUOE99ZApHMOs.QGABxik9EqAjCKSo3qBYOSMZ7OExgUeFtlObnwocwk98xKIF7RyHTBQWs3oCf.QKLxGXExZJpjmEVCKIRXXHyJNtEtVOCIV1S2xX7IQULhyOlBh5ijN8JONKRbT.QOFCQKqnAjGwIJTRERgcWjNbFMuIRvSlggkUktEWCFj7Vy2qMiMN3TS2W6EOI.QHRhSa0HjIONIZfpyg6BnE8F_ch18S21HZUtX8IJXDh5QwxkBwez7Y3Uli6Ru.QmFxuUmhqFtDtLBQxJRftSTq9iEMyICKGUS0GSAQe17YXpDi5Sy26DUSr2AfT.QjslCExJR_Kjg5IxkNVqEpFrRyPXJoWxLZfrQX4geDottKLMxWpLkLStDNzAG) (by decide +kernel)
theorem p19607:∀ m:ℕ,19607 ≤ m→m<20107→Good m:=
 sound_run 500 19607 (dec `Qkx5RszIc0o3M.QkNGZEDS5MyWqIUsDMFqElH5ahrhYQMjMrEWs5IXjhGFPQ0XTUQDalAMH4QzW.QDN_UCVLZ7UIygcYjd2MQOKZnjKkgYxEd_SflTcS0ZZSIMH3Q7QFBBN2Xabsg.QY7MdWw7whpkVUT01lS0ey7Y3YCqVP2Kko9gkN2WTjUMTkSzAIOrJRXXKwq5i.QkNVqQpV7R2YJsJnVNRHfIyqFnEHlhAn2rS2SlAMQpKZDdBQQFtkN0xGs3kSy.QN9QijjgVT202KFEo1oCNFEEPWUDJAjDtMWCR7A?UJysS2W5Qoe3MRbNjgDKx.QKMR3SnRxItjaEFCEFRXXHg5RrkdLREq2bOY4HJFnjnN_YSMRPRjwDGnDcDRW.QxmRUcZ9YjRhRTPsRIx8qDNTVs38QLhA1LT0IzAEKV7AebIR7OWy3agejqUJK.QBYUT00jIYUMHRjMkhAFvkde2Ar4MT2zyAMQq3YejqG8O04K8oyENmKADiBSy.QnUbO2wERYkD5stQrKR3WmAh1oEcjpEj48S0ZpTNIz8YnNgD7Ny0HZAnkd2Of.QVLRTlGxh1gjp1JC1LZPVlhgocjEdVE08Q?Kh3UT0SkBYiXNBTdrA1e1E9NKA.QELZvQDRq9mDbOmIw4YlXliqR024rEUOMBblQ1hFpjtFdEp1AjhMSJS0SmBUM.QkcuKXhkMP0JkZgYEN_IAJlET2WaAEMnFZjhsQRNtjKFBGk2QHXpgJS03hIEE.QE07OWUIIQSkdedABhjKwUXWTo15JcizKJfZDQ5owDLJAS27APNkypO0Y3gky.Qk91yGiZFPaUEIgkkrspIlVcOs1pw0ikddOCiyBT2XJLYg2LBXlKwoErENuME.QsIJbpTExBtktbRGDl7R21Y7Yq2L5GVlxiJnEbN6II2bS2vmRIQLHZ7OGSgki.QDprEGGIJPhmi5kajFrAUPMRHfGRxcgD18dGEGZTbExyRvkrVGbLJFT0Tm6UU.QHGkS0KzI0cwJZfpRoqFnktLhAloFT0vmJIMH24CfrzzSqHiIMUtKZbpOUYUS.QU7gZrTzyS235TRWuIJzUigLaxkslKZmFrR0SnSQKv5YbToAqSk2qklcx5I7Y.QSHLpcjsLFKvJBPjrjQJtE8cpOCiZS0zzAMINMxCboii9qEdCRAKJFTsx3ykg.QU2h1eEdjICF27S2yICEIlqwOdt4oJjwACT0vUJQMoLZfjvgZdxkNdKHhxZNw.QXbNRKHMZfZpQaSvk8MSGEzZRywnJEGFJZrEBAxookNVEAJ3TSs14KRM2LBbr.QBF1S0TYLIQK6QbbGR7N22a0okkNblOGFLSq2Y7cULGJfjNlQ5kE97MEhhTS2.Qs1JEQsGZbRDgQVtjV0EMPJRXhqx48qEr7MCBEETuFyQMMJHZDPFQwcYkdlOD.QEDZTnKxZxcE91ySpGkSMV2B4kWM5Vpjg4suk8LhEBBFP03G4sqEtdGRJqFT0.QDDqR0z1AUMPIB3Skh4JpEcdGhKI9S2WnBEg2LRfTIQ4QtEdFKCk0bSyKThIG.QxB4saEM0QABBzS2X6aMQMH5OhFi5JvEtllOnkcSyXbNVMsJZffiQgUtkttyW.QmRSxej2lqIoGZ3QniwowEtV2GL2sSuslI4eQ7QzUGiJO2tyApsEddRAoW1OY.QWZ0dYvIZPlwWY0gEbbhKE3FT0THzoWPKZqOjAhBjk9kdMCz0SwSXCEKpFRDb.QPIZffuAxVtkLFaCGEUSoPlAEEjKZvQBwoYoktlObBz6RYzlZUUO6IPXgRsS2.QqIZfpSl4UtEtCNABBtOYR1IsYj7tGTP7QTJgn9OY1nKAnE6F_SHkzS2umSEK.QC7EImENd2YlDiR0XaCIKnGZ7aIQYxgktdKNJHsS02YTMMHEJbjkRYMvjt1lS.QEttKCEzxR03ILFGRKZRbMUStakddCdjUEXy3ojBSqVcS0RlRIYxLZDRmBK9m.QEc0hOJFMS2TjAwiVMZbVIAcWtkMdKdKXFX0WJLREl0yR2OFBcSLJZbrtzq5m.Qs4sS0R2iQWuJZftuDpkckbsREmWFTSJTJMmV8Y7SBCsS2XVRkkTL5ebBgLOv.Qo5QfdlgET2VWAIOO5gafpxhNYQmQxkEbFFAhD8S2yHrEKNJxehOWQNtE916O.Qw74ObF0sS22WSEOJLZTlRTz9mjlVaGrIJ?cpQQQMjNVRGoLZfltl7NxjcdZI.Q0bZbNkBIQWwKZTXmwI9oE981QrmDSu36cNcSLxZprQgNvEd8FAlWETq3JZYe.QnwIxckNZEACELS2Xb0JUtJRapQgZ9kE9V6CqVbS22opcYOIRjEBQQkWDtlam.QEt0xEE2sS2S36IIHEZfnMF0exEdd6CqFbS2v1AMOI7I?MA3sSu1WBoYyKR?U.QvDI9sDXVFUQJZTlwRIpgEddGJoUcSwXHDtaT6oSjKkSS2XrUNMzKBfftER9w.QtIJfKDgZ5skdspOpV7R2WK0MUOKR7YExp5oD91MIvJZHZGxpRvkdlKZwosOm.QJFJfboiiJpDTlKRR6Y3UCk9O00jYssk7U6UImDS0KEBYQt4QfRBFcSwUlRIK.QEVDSW0oDYOoERfroBpYvk9cNAhiET22KNKMULRbpnga5wkd81ClULS215zMI.QjsshIlFBbjsQxsuEpEyGBjySqUpIQSvKRbpHB7JxENttGmItO03pcBlk9FeC.QTC1S2XZRMMrHJbjOzwexFtMySAWz9kicr0ektt_ckX8SuTnpIIIGZHPBwCGt.QE9VJAK7FP2U2IMxE5tQAHY9SuV5zxcQLZnQnigswkttGTo0qS0XKCIKx7Abp.QzCg0qksrpIO6FLa1iBT0z4xkgWMJSlQFx0gkNNeIEzhR2OVicg0LJfXkgRFp.QmAJxcE6lVIHa1Sw1ZM0kzqAzIvJZXjvBxNrE9jJAiSjOy01Ysgk9rMCCX1O0.QE2YvMBkiR22qrUSTMRjIiwYSxD7lJKtJZHZpQ5AnE91ICDTsS0vEaUgSMZPl.QENVCFhT7S0phAIYN5QfrGU1SsV2K8m06IhKipFP2WzYwmldtlODFUOxjciME.QVHLUMrGJDfoCcexDclCXOLZ7SEQgWxld8tKAELOvj7jICQ5Q2UhipOy3aRRv.QX84qMhBzOw1ZqcSk90pQIWLS02pMicT6QDNBikO2WVJMvj5UWQv5IHfigCS2.QT6Y?anD6RcREBEGH1AftoAsOaWEIsgkLLVCF1qRyQ3JUUv5YHZrCUSs15CEg.QCNjskldUhGiTkavktlhAjz0SwXYAMW2LJXpvgIxujtdCIN6IXjizbSyLkBgU.QDpNaILHRjIjQDGnkbsICO40OqvWRQQDzMCEHHBblrTJ9wktViIhRZNc3pj1s.Q12ShYt44lIBEDT23nLEIOKZfrTVcavDLdKqW8YftngYR0UYhUOJFRXPFihJx.Qk9teEGF0SqWGBUa1LRrQHABJvkddiACSaRwyYREEKMB3Ymga5okdkEADWDSu.QTpKpYwLRTPDxJ9wj99Mm1LRHRmQhJxj8dKJIGZbnwRocqkbE6WOJ9OqxnJ0c.QkNThCLn0S0uFCoayKRbpwRQMwkN0ZGmHcSo2pchWtIRXlNjQRtk9VCfKJ9Sy.QBy5S0yCBEQTMZfJDhaStk6lVEihBS03qBgYNJZbfsgAWtE9lCBCF7NiTJSUq.QgwoQ2SSAka174yQjGFP0UF58uDtyEYVLRDdtRiWvE4jdCGkrO2z4p5wk7tlI.QjnVAKmKRXjGwwcWkNcRAnkbSuyoJMMHFR7YoBxBjj98tKuZZftV6sgk27wCf.QR3JcQs2YbXjw5S03KZEnVLpSnSiyBjjt1VCk4QLPCixRqymCkcvLZHPEg4Qr.Qk9lKJnWsS0HTBIIqbZ7UmCIMQ1LZft1Zo5qE9EeED3FPqV3IBpEIlhOtJ1S0.QDddZQPIRbnyQTWtD2dESsIxapSzgFrD7lOILKZTboCzNpkLNCBFG0O2SWg0w) (by decide +kernel)
theorem p20107:∀ m:ℕ,20107 ≤ m→m<20607→Good m:=
 sound_run 500 20107 (dec `QDa7IEEKZnfKAMKrj4TFIPKZLjPiQ50.QkCETy0jAEEk1AXbHj7S0WYAEGoK5_OEAxoyEd2SjihSS03KFIQtKBnfEwoBj.Q53BEIq3ghKAV7S0368JWWtQvOD6AfRBxgNyy1xFnDLDBImKRfJjA5guE99xC.QLZ1O01pQkaE9sxQBSDS0PHzQaOIRXbpgp5uk7lORhV7R00zIUO18QflnmDS0.Q5WhQQMKZPdFQq5gjtRAClFZ7QCADKtkdutOHWUS2W4KIIFFRXhNioYSEtlON.Ql10S24LLFGFEZ7EBwowskNdCFDy6R2PnAUUrIZTjtggomDc1Mcw5InjmB1S2.QEDkS2uGTkUrJZ3OBw6Ftjd_OKI4YffBBLT22WBMSr3YTVpAyOm5KQcYkNmlI.QktLdMuoNT226sRKGJZjtxVwoWkN_aBkiiNYZ7U5ekddKbBSSNqWph5mk9cdM.QXiwsyk9UlQMnFPuYGhI1kdduUEm0S25LNMKO8A?OgDNT2UYCUe1MZPjuhhJp.QHGZnpTmRxqkN_yQhYNT2ZsFGGNKZjt1Ta1kk9tuAHYFP0MFAtejdGXRVMZnx.Qp5ADNjRxS24rVkYw4giRER7R20JUNcz8IPfhSsS2XJMlkTKZnxxhw90jTkhC.QMF7Fnkd2OfFTSS25I0dUPIZnpzT5ErktVGVs4ET22akkcQKxiVDw4wqjbCFG.Q5noavja9QST7YeXgR7S24pUFKv4gcMhSyS2zXDlaSKZHhtl5BvjamGcxJZXb.Qz6Y?UHUVP2SRAexD9MmMp2w_GihpN2R3xRrkduKVCCaO24LT8skN2GJky6N2.Qn0YbbmQaR2OmZMOt6YfZBiiR2wVKIMMHZXZCQgcqjSepgT9YfZKkiR2URAYU.Q3sYXhK541YmBWT2QVZEWvLZ?YLjgcUkdFaKR7VT25oKQMI3YzUnQJR2ZLlEI.QEs7MEOoUT0WDRESu4gOVBBJSs45z0k1MRnhGSQoaDdeNYN3ATfhyST2NVhsm.QENUhAHmUPyUFIJnjzjVII4QblRGtS0zoC0iTKRblKwQizD09ZMKJRnKBggka.QRVAEOL8oijhBpOu57KcuEcGPEjCSS0WYbwaOMJ?WKjaBlDnIAgSLRvSnwCm1.QOhYFnkdd6akiTO0Wigkok9tiMGFWT2WJEEn1LRjrsBr5eD9zFOK84RPiAMS0.QhiqR2LzAUauJZPluQQcYjdrACO8YPHCBWT2VmSEKJ3YjhKiLS20pMMKrIZTf.QkyBPsSFgNvEtlSABiaNc4HQoqEtdGblDzNMRWSYYk9CZEqVTS2PViIGG3YnH.QQNJTVCAxAxEN2RAmE7Ry0HjcWzKR3SFBi1ijMTJKn2osOiARNw4IQkUEN1ZE.QDd2VIOLZXjEAq5ekddWEIXUOuXpb0iEdMdGIFTS24LdJW4MZnvTIKSzjFdNO.QN6A3KjUzO0qAwE1iy7swkN_ZCixiS2LlRIp2MZbGBQQ4ikN2aAJlcO2JCAhz.Qj5SJSRLRzWlQoYzEtKhCDy0S0W6rUS28oRbI0DPq12Y0uE9N6EkVLSwZszcU.Qs4YHdnjqR2r0ZMOI9wadBo9OyXmCVzCZTEKkN2SJh4ETyY6MVOqIRbjjAxJt.QA17S0ZLttkzMJ?WIwZ1kDdWJUYNJjflQjavEtbRAhB5K24JxN2RWYFtjNzES.QB16N2VX7d1k9jpQwIVP0w0Z0eDdslKVLR3YlhiRzEt9dAm0yR05bduiy54CP.QOT9Sk0GrYStJRnxKUAi1jZ0QIrIZTbrg5wcjtl_aS8wRlkn8S2x3IIIr8Q2G.QrU7R2ZsEEi17ILZKjqR00EZMKpFJzUCQJBljcGLe2MRXdJjLKtD6VWEw4QLh.QgYFT0RXqIIRJRjtwHStukdmCbKINP2WJQNzjdN_Or6YvUj2kS2xHLEaw4IWl.QyQY1gjKyMCoMRLNBwAtgC0cNpENbhIsn0OaykAxmE9bpAtnkS0v2KIIO5Ymh.QNVBIGy8QlxKiRP0XZgFnDDcIWPNZ3Slh5RtkNsEACTVP23IhYUjtrhQQLZbn.Qj9rQYQ5IPfkGVT2VXLgWSqwWHjDZnvRTiizENuyAmn0OkpSQYyENuCVhSSS0.QsLJPbrDaRxDs81Ur648aE4FT0JTAQY2MR?cMwocgD71uUw7Q?YkwQNsqEpgg.QE9bEAkkjS2KTZ4i2Lp_asQRStDIMRS07YbfJTMT2YUBogYNZXpzlCOpDY2II.Q4I8kcEb_aBhyCS2Zqc5g1M5SnwmDavENEZIiyqS0x1IcgxKRnxwwoBnCcOug.QjsjMCjLRThiQwgYEN6UGCS5M0sThowjMd_kWNZXjuT7ZvDrrAaS8IXRASBPy.QEN2OdiScOuZsbBvktFdACEzO2TRA10k9dSCEF7S2wXC5gV7wZIgY1O0GSApW.Q2aZoyD91NYPIZnnykBJ1kdGfHRaNT0UJ6YuY9QfGggQT0WojcYNKRTnwjApW.QtJRrODgZxwkbGvMhDbS04IcUq38QXXjApQqzEBoc0KZPXpjIpWkN9xAHlDO2.QQkR00EN2KFCCDT2L0x8gS8YjhgmrS23W6EEkDZPbkBq5okdGLDlVsScYaDIG.Qk9VRAlWWT2VqIYY17YfNhFMS22aMIIMLZnrvEyBxDMkBo1rQFLx8giZBmLPy.Q0mBcQq4AalhxZR257boWRMRjpRiI1ikLuuCs4EP00nCK1EsMhCBihOwxHbFp.Qk9tCNEEsS2ZctdgVLRbhPmYgWEMlpIjiKOyZKx9ojaEKIKpwAZL9oitSDLS2.Qkb_aRlzCO01UYYiDNmKmXNRDVGRQMMEtdFApX0OuvmQtsDt1QEGNZnnvTKKx.QP0yS0LTAkWwKRLVBwokuENdiCon8S2VaCkoVMZXViwRtaj9diWMJZbloTDKx.QKGMSy56AEIm0YijtXUPyYIb5ejtrIKuKZTfHQ5EnkNOmGMI1S0oiIUQK84mj.QO9oQVBcWP2oCg1mj9VdcxKZzQBgyFnkNVKAmpVT2XLEFl1LR?KkQYw0EYFJA.QO4ImrMmTP2W6QcwE9rhCBCiO04DQArEc0tOKGVTkKkAkc28QnZjhCT0ZbBYS.QJ0RQOktjRCDETS2sjZYOsJZjtVExcWkNmOVJ2NPqyUY50EN2KhKGUT0ZcNNW.QxUIkckdyICB0LS2YbdGIv6YnjLjNPmPnggmEb8NCqmcO05qMQ1Ed6MCBxAPy.QK3QrGgEWT2PUAQWMHZTjv04siEjM6Uj1kS0ZUAUQzMRPVHDci1E9khKBzhN0.QnRIR1jNcJCELZbZL0A5ekd9xMMn9S0R1AMOIGJLhHQgYYE90hEqXUS05rBUS.QV9YDLjgwQ2PWKIGKHZTZoAxdzDJOmMHJRvUJSoYYk8QEAhnsS0vjRQKqJZ3S.QRosa1j8MNYR74WhkxkO247gkmDstIgS8AjvoghS0u0JYSuIJjrpSAB1j6slE.QsMRjnRAi5mkd7UAI30O2SDhYQjcNyKsMZnv2VANvEdGHNR7NT0ZbBIOvLJjt.QEXcpSxpFT021JYWS7QjhvRqR2zX7IQJ4YTnvJtS236cReR7IXGihxSy1jBIW.QRW4giE9dmCB5VTyT4C0iz8YXpjDKR250pkgxKZzIDwYaxjGkdEoF56YGiyJt.QG40Om4054qEN9pCqF8S0tjBEGENRPPGibezjLmOPMHZXnJw4kWjqtMC3M5Wl.Qktd2IhDrR25b0MkzMJjluCbi1kcOWEhXMT05nRckZ9wmx3RUO22EA1ckN9pE.Qp7IXnLYWP2XpLJ1DtjAKKJxWlvVUizD9TdWNJRbnRwwkoktbIAiUNPyPDRAn.QEtTlAjJWTwPGyscz8YzUEyzS21oqUOKGZTnPiwizD5deKtJZ6QCgghzDN8RE) (by decide +kernel)
theorem p20607:∀ m:ℕ,20607 ≤ m→m<21107→Good m:=
 sound_run 500 20607 (dec `QyY50ijdUJcWMRfbLSQYkEc_qOBjbS05nIEKm0YTfoqFT235hQUtHZltuER5k.QJDZQUQJRXdtgwgoDN9lYv7wQlswSO0WBYUYk9tONii5M0UD5goDTleCGFZnt.QUNRzSkQqRvkd2GABW7S22nDQUNHRbXKQg8yj3rJIlERzOGw6JnktFqKBTTS2.QkNeNCCiEPoQ3qZvEd2FAhVNPeOkZBrkt9NEKmTT2x3yIMH1AnTiEcS0WphEW.QE97UACzzS0WGKoaw4IjhOS5McyhgWtE9SFAkCiOqS3JIUj01qYRMZnhLQwY1.QTFRIi3MZHTniQOpjmbFOKKZmnP15FrENeaCHHOT2ZZMJIOJZfljQxAnCdtEw.QiZkQUEtTVClU7KskhIR2V6JIMS6YDfmVTT00IDEKHGR7ODghFtEdu2SBk6S2.QDbKAGOJZjnFRQgckNDRABDqNIVmpItj81yGF4IlZCG1S2QzAccTKZXllgooW.QP4AnhhDSR052AQUx7QfnFI1S23HJgcWNZ7OFBpcYDMzMGP5QfMFHNPiP2JVz.QCxhR2U5S0gyMZfXDgIpkEdOaAoEjS0VTAMKWNJjjsUBRrkd2IAjVWTuRHJIM.QDWVPcyRAlgksNyKmoVT247TFOrmgpO0MRnfN1yRxEtstIokyRyz3IMI38ATR.Qj9UREIKRLTIh4czENsFAG2bOsNWRkwkNuSlhT0S214ZEGKHJnxWp4JvE9bdC.QiBRPyuChUoC5AcqjN0JEGNR?WpARStD5tKKQMRvSkh5gSE9bpSmkyN2WXCKp.QDkleOL9IiNBhJO0LCQJpEd6MEFDCPqWFIsckdWSECihO2PXKMMDdVRcx8QjZ.Q0ZMcm18YblG2EPk42Bl0EddeADzBS0HiAkmYN5CRlg7NrEtZICCljO2RmpVx.QmG8S0TmIgSSMRfpQSQMsjUdKcQ7QLCA1yR2W5DYWSLRnvSA6BjEtN6Im0SSy.QHUaR2YrKcWs4Ajtjj7Rw10ZUczLhWpwmQtojdsZkZ9YjFhh6O2RlRUaEcdmG.Qjd_BiVLZntLQYUYE9bIAiXcO0Y4AtqkMqQCDSBX2YLkBOM5sO2Wqq90kdGXD.QpwIpWjIehCi7QDTHSbS2SWSgUPIRntVxwA1EduqM1LOTsVor9gxMZjtzIpJz.QCUzN0x0B5wjVlOMrGZntMBa1oDd8lWWMpRjvgQavE9dICEjqRyZMdGEFDRPd.QwnwJ1Ed22EjykSyZ8lQMwJRfhISZ1mkNu6AiCSS20mAIOvIRjnpTxweEtl_I.Qm2DS0V6cVQpHRbpTwSStEtEZIHUiRuXbcMg0KZTdti6FnDsLRQp1YXdqj8O0.QUMZfpQTgYcjKOCkT6QzEhxKS01nCkWMHRvSnho4oDtzMKJIZbjDwBxek9rVC.QQz6l1k91_ADULO047x9yDXVEOJ5ANVDSiNuWp5keDUcpaTKZnxWCxVzjd8Ji.QENFFAk2VT2YmiMQzKZvQHgggmktCZCixJNy4LU0oEdDdACl7R0TXKQKGGZjr.QVGq9o17IHTA3UT22acMOr3oRbKSLO24l5NpE9xUCFokS04JLwcSNJHhpRi1c.QBQw9uDN1RsZ9IHhBGtOMYqDtijdcNIKIZbRDQR9uENuqEC6FTyWJkRKzaZjt.Q47ycwjaDReV94OND0SOyzIy4gkt7QElTLS2sVaQYuIRDZDwJ1qDN2KHrJRjI.QlX9S0MEJMxZNRfltApogkN_aniBrOs32odzk9tJABRJNyYGIYmEttORhy5Nk.QgwpOYS1IQaDNWJOJHZnnL0aWtkN2CHBkqN02IwkqkttGDkEzSwXHZIGo3QrM.Qi2ET0W6bMaXNRfhswRtgEd6QGnVTS215IcWN9YPFgBUP2vDRIrDNVNO27Anv.Qx8gVVBX0S0TJCQexJZXjPkaWvkN_iAnGET2yiIEIr5Y3IjCiO03HLI0EN1QA.QzKRvUFCSJtkN_2YT6NLmUZRR2X4jIMqFZfTGQQYokt11AFjMP0znSBnDJ9xe.QDINKCnERDfqQ4Z1k9tGhjyhNcT46U1kdyUACE7R0Z8UMQq2wZrOyBTk5b9kU.QkdlCLypNP0ZLi4okttMCHEjO0rDQEpkdVVCCSxM0UyIgsEdGfGHkrOWPWBKz.QsFR9gk9NOCBEkO20lJKtktlCToXcS0qEyIMJGJHdpgYS1jssZSRMRbjJUJRt.QEFTOyXFpJ1kd_WGhh6OWYiw0sEd6UGOa9S0SyQEGHFRbjwzIxcjKERuZNZjn.Q1LR?QFAx0sDslhMnJRbGCQp9gk5EZCmjaRwX2ZArXMZnt1RSVzDosIYU8YHV.QMIRHhMBja1jMVyGHERvIigiRvD6dCYN3YnnnINP21pR1ikN2iABj6S24Xb4i.QLzDS0wTBskT6QPHBBLT247sEEv8YKRniaN2uExc0jdNeGvLRvMkxJKxDNGuU.QIJ9OwYLUxcj9tFENMZ3WJAJKnktlGAFWVP05Wx4eEdVyUhELS0vGyEU18Qnl.QTYJUMIFRXnISoJtENVlIR7VT00ZLMKuHRnJDgSW1DYuGaVN5ibIga5gk9dyS.QkBWTyVJC8gVMRXjohcSxkcWaEln9OovmIQgkN_aFijDO0YW6JpkNDNCjyqR2.QkdF2Erq9S2ZbEMIHMZHRkARt0k9DRAkziS24rcMMoEBDdEBzFvjW2WHO9Qnl.Qz3q5ejW2OKGNRPhMSiJ1EsrlIEjDOsUIQe1ErDdIpJtSgZMldcXNZjtTpBe1.QENtlMkSKS0UZCFWx84yWh0CS25rkYYULZjnExAZ1k9VVGGoNT2ZZ8MKmDZbr.Q4UJQOTMZLhmxgk1k9cpIGUaR2J0BkUt6QTZDWDOwLUQ1sEMVWGrGtOyt0pR1.QBRVT0zoblcVLRDXCQ5woDYO_GELRntOR8m1ENO_aJXsS256j4gU8AjvPSaS2.QkN_6GF2VPysigBnk9sxEF0SO2JjoJxk9U6OkyhR24rVQWsGRnpDBxEpEN6QA.QLiAIIsJRbZKUocuDcEGGk8QTFhVzO0IDQ1mE9zdAImbS0SoTNQpFRDPlhgB1.QjUVPqwjBtsj1zhEjMZnvFwABtkNLJAIncS2KUAQKPJZnTlAJxwk88UEiCySy.QkMGGAK2LS047bQcWNRjnyFp5iEd2KHIHsS0SmBceR7AnfjyiSwNTB8gS6QbX.QvFasyktdCfBYNT211BoWY9Yjhr0DP2uGL0qk9cEAiRxS2yYzEGlDZnvpgqFz.QT9ADdpBCS0T26EnXNRXlxjYUiENmlOqXsSyZKDcUrHRnXpRxoYkb6UCp4VP0.QYL1k1j912Sx7YfJDXNPImRwQxj3xIiV8Y?UowpS2UZhIOO5QCRgVFT0YrTEi.QryJT0QWAIUR8oQJCFLTyYLTwg2LRftnR40qDd7MCJIR3UHDzB1EdtpOkHNP2.Qo2YTdigkS22kBIIpFZbhPzg9gkt91ASaNT01mAQKIFRnxqTgg1D7FNUX8Qnd.QksDdCFUSN0ZMjBxk9dGbLoUT2Zs7MOY9AntExxN2YrU8qkNFqADj0S21prIK.Qn4YdRDkKTw15IEKy64ahpVTPg2Zr9sjp9FWxMhCTFQpm1jsMGqWN5WXBgwi1.QX3Rkuk9lCBjY1S2M0ZQOqHZ3IDQQQokduqSBDiS2LjIEWxJZnXFw4gcDyzVM.QmZVT0XqEoiyJZjrvDcazkd_KNBa1S24K0VaQ5Q3WEDSP2ZGYi1kdmGAFlbO2.QkL21Qj4FTqyYTFSLGRjZLwoseEddWCqVjS05rcMIRMRTnGBJxajMsREN7gcb.Q04Kwq28oajBzNT2ZZbcmV9oiTmAUT0phAwcv7QfpmSSS0ZMTMMWNBvMBwZ5y.QjNeSiSLZTTIQaxwDqFaCX8YDHi4kO25VaUSktchGBxoNu25CZvk9kEAjCiS2) (by decide +kernel)
theorem p21107:∀ m:ℕ,21107 ≤ m→m<21607→Good m:=
 sound_run 500 21107 (dec `QsIBXptAKtcktt_GFaWP0QSIKvENrQAiy5R24b8FGEIRfrjQIpw.QujJSxEduOREKWP2rEYQzENUEAEk6S25abIcTMRnvyVCWvF9tOTmHkazjtMJS.Qr5Q3QjDrN25bY5eEtE2Kql0S0tyAcSqFZ?SCQwciENTZEOYkS246LMUsKJbn.QhwoNYUlJFtDsMeczMRDfFQgUaD512Y08olrF1sOMUZIQukNuORsYWT2XKZMK.Qhx6R0xmZ4kYNZnv0C6RtD5zFWyJRnvsApooktlyADUaOUsRYYuDbWmIF8YTl.QEtM6aji6RwTkAIIOIRnpNCqBrE9F_GElUPe4TYgcDD0JKuJR?aMBr9qkNGZA.QK5ohKkgpS0ZMsRWV9YjnACCP0t1x0iD8UJILNZbTnwkWvkotOFsoNP22qLpg.QkcUFAiVcS2Z8dim2LZ3WpBKpqD9TZUyJZnjMUiV1jN9FImKRnvow4AzjNd_C.QvQogej6tFuY9YfGhAySyXHZIGJKZXhOE6Bnk9UqCnFLS0XZAEGmJZPhIzZFp.QDKblKLGZDbMC5gWk8lORvZ1S2XLMQKwJRHPDhpi1E8iICm1LT2U2CMOIGRLh.QzFiUckN2RACTCP0LSIcQjNdiMKNRPXowgceE9E6On1bS2xFCMOrGhet10BSv.Q4a5MtEt7YGoWMPYuCY8wj99FMPJBnpSGa9qkdGLhnWMTuYKkZa27oerhDcO0.Q2hY10EN1lEKJtS0ZoTEGs7YPfK1SS0s0hQgz6giLBBxS2YYBUiX9ISZEyhNg.QHCMavks01ACzBR2TZBUWQ8QWnhDyNsMkhA1kd_OADihR0umKpaQ6QhHBjTO2.Ql0DPoWIgUaDLshCLIRnbBwAlkkduKjCpFT2VoBEIG2QLZBBSR2vl6wm2LZrS.QUyogiEdNJAEk6Ro1JkxeTKZnhvQBpakcWmCkCCT045KwaSNZLVCQ4owkcjhK.QBw4wcE9ztClVcOaPXjUUk9MWAr2jS0yVKIGSLZXdMSJWzjaLZWRr4OlENZft.QVUoQtkX_xCom0OcQzQcqjcTFMNHBPfEgwggjziIgy5I3YrHcS2ZbsogZNZHb.QWISkWu7APXKzVPoZLJW1DU1Fa06YfhEy7SstzQElWMBnZJSYQmkNjEALGkOu.QzLZjvzwyFxE9SVACzxS22pEUQMMZXfMQokYkM01QBhZNuMVigwE9lICkCUT0.QEduKCBxbOuzDYRxjN8pGqJRjvR0A1ikd2ShFk6R2YbAImVNJjrPC5kUDd6MS.QPHS5yjtFOKMIRfjsxAtekttGRB5sO2ohIYOkskdAQJtS21YLxgRKZjnxh7Nv.QCMBDdIATavDNVCdw7oyQE1UT0WKk1iSKBfbngYUokdE2AvpFT0MjIMItKZjl.Qo8Y9YmiDS22lhMKnFRnrTYA5mkd2_WFmLOqSlJtuE9jpIjmrS2PFaMtXsQjr.QP6QfbExxRw0oiscx5YjjuTVP2yCZ4ik8MyIGa1S2ZMdKIIFRXjohgg0DtiAC.QkcmMCCkzO21CRgzkM8QCxJ9S0R1IocU8YXjmg9OGKTwMtEd0ICGUMT2TXbMY.QH8YnlHj7S0Ya8tiZ94ahuS9S2MiAcUr3QjpGR7SsYbaMQp2YbXhEFPIU5DZ1.QMKJnZCwAGvjdO_iz8YHbmUDT0MzQUMUNZnlvwwezk9zpMiDqNcWBoFpjFGRE.QXnCJnkcWuCpI1S05aiIgWMZPPEQp9sENeiMKX0Sk5rcJImLZLbLSpNrjNLJO.Qr2jOy5hAJvjz8YCqGRPVHAxgukde_QJKOT24oIEEGHBfrHRSaxEtFyGjCLPy.Qp2VTq4ZchUM8ADTA0KO2PUpRxE9MuEoEVPkS2Kpgk9dmGDDMT2TYjdiz7gQh.QsEK9mk96QAmFcS0y3JIOtJZHhvWSavkdkIAupVT04I0sawJ5CXFwTSzkNuhI.QlUMPu2FxJvj9kIEnIBPhjw4sajodZCUNZ3SiggBxEtl_YoUbSy14yUMJFZHf.QjZ8ZQtIRnbIwg00k91SGjSKS0QDZcUuLRjlR4ooakN2SBjF7S24lZQMo1QTZ.QW8gZbApFTsxXbYYQ6IbXgzyS24bkgUuHZHVIxyJvDb_FGG5gSVnyJPm13hke.QM9APTHDyN2XHrJzD88MOOMRbTEQIxckN_SGvKWP2v25guENVNAhIWTy4rMBp.QDD0O0Y264gj2dmGw5A7SjiZOyzBQYvEduOPNHkS0W474oXMZDNCQSxuDsVWI.QoMZXRGSoUvktjRAKoNTwWDBEqYNZbnPlBOvj7cleZ9YZfM2LTyUpAIIH6YXb.QjKRjfHwsazkdV_CETzRs5qSMQJ74qSC1EPcVW4wkjMNBez8AXboiCSyryIEG.QqVDOwpyIa1kM7MCmD9S2SGZwcPIZvSngBZvjoVKGEzwmOhBJPa1G7ocjMGmC.Qjd_OaON5aligZFrkKclOPaFP2ZppssEN2yMiBxS0TERUS4MZnrxEaFvEN2WJ.QK0xoW3MZnRiQ4J1jzRECM4wYpkVrO24KR4mE9sQCPYWT0S4QMSqFZXpQ0INr.QD7dKET9Y7YmB9OwWqUtYD7KZIILZDfNDrizk9URGEYcOKrUJYvEcu_aH5ET2.Q1LRDftxKWtEd2WdtXcOyNGocoDtrJUr2AdbiBpMc4JcFvEtkhAl1LO0uloci.QVqSMtEtTZAKm8S2zkZIkU7YLfnqNT0YLKMOxLRDZqD0exktrtADWzR0XrLEm.QjipO0pzgUSkN_WhpmrS2WpIEEj3QPhuG8SuKkJEGsLZjvzxBFpktzICIX0Ou.QHHxmlRDrBjEd2_IO7VP2UHaZzkdjtShhpN0sChU1ENOiGrHOP250R5gkcuGB.QksVVAjyBPMXGREzkN_5ak38S2skIUURM5WZHTRWzEddyACmTOi46LMQjdsFC.QYL10cDMcVMRJZnruW4izkN8REC0yR0NmAgYyJJDdEx4FnkNu6EuI9O2WZwZz.QrwsOiZbI40EJuOjIW7R2MlAkU06wmRBUVT0YLFscSMRLHigq9wkduEAlzLOy.QCzTTyyTJQc1MpalFwqJvktKRAC4VPSY7IUMk8VZIn2VPiFSY8wj9sRgX9YnZ.QFRQUSEtNyEkETS25GDRQpFZ7QkB7FrENFaAmE0W25LdaSq2EP23axEnEtNSC.QjMDZCiMZfrTUkm1j47AGS7QihJkzO0zTh1cjMkdONIZnjiAJtujJ2ONHHR3Q.QZLTZavMZbnyVBn1jtdCKn7Q3SAFzOaWITI1kN_KVN4NT2SXjdiyMZrKiQxQr.QOUY0qDsaEE0KZDflAxFnD9NCONJJDRCgxezjjt2IlEZDVITom1EdCNABR5Q0.QgxiS25IJEQMNZThmADm1Dc9JWs8QLXKqVT2WTBoi48YLbFxRT043KIaVLJfl.QT8YjbiDiR0QnIsaXMJ?QHg0exEd2SfCyyS244AEIKJZjHiAZ50DtFJOO8oiC.QLHFT2uEJUS48AmfpY1OUIThRxD9tFCFGZivW0ZNpENmuIsHVPW0AQksjokEe.QhCbS0sFaUoW9wSnLDSOwyHKpykdlEAiTKS0ozAcs3MRPHigosyDtspWz7Y7a.QD9CZUMIRnvzSxsgkdlOChCKOo4A4gkEtdWImHFTy5WKcYNLZjlKSwIvktEVE.QkNuSnuoFT2WqiEMt5I7SBYUOM15z9oDt1ZEpGZLZKjCSrktDRABRZOyW5aex.Qx2oEtk9NKAD1KS0ZJZYeYNRPjEApBjjclSCr3YCRmwyR0SFJYQMIR7anhQxc.QoQ5oajpcASMLRXlwT7F1jo0QGwKZbXniAxsD9yUUWM5SfnSzFlE9CZAhBKN2.QDNtlQpFR3EBQ4d1kdWuKCTaN0zHjEvDttlUv5IfXoQRNyR4aZxDtVVEEIRPd) (by decide +kernel)
theorem p21607:∀ m:ℕ,21607 ≤ m→m<22107→Good m:=
 sound_run 500 21607 (dec `QXN.QSK5mtQ2xl1jM2xEx84aTHkiNwX6cxcj9VGFGIRfdBAKBvkdbNCFkMT0Z6hIY.QZqSMQE9hMEF0UT0Y70MK2MZbnrhSSxE96UEjUET2RYJIYtIRjhogYQyj9tdO.QFAbSzkN_1SoETS0XXLVUM4QzQGC6S2Y7bdYN4oEHihDOYuyQAzENu6QhCsOU.QjgCKnk81iANHMP221IMUkVuNCljVT0W6UYcw6AbVoAKOqY2J8qjdeBGlLRjX.QWMZLRBQBlUltl6Unyse1DdtMIN7IbLDxJTyu26cQK2YjprTyS0rEK0cTNZPT.QWVSYQE9lREixDGOF14OLDWzOmS258mkNm_Mn2DS02ZCEMH2YrMDlkS0XblJW.QjDZ?SICStakdGPjFYsS0wX6cg28A2MD3NT03YLQOVNZLhFQY8iE91_COYcOg.Qkd2Wpj2bSyQ2JEU38QnMCyiSyZ8cVM1MZPbjAxcuEMFyUI3sS2xXbIMHpIPR.QWNRjRiQ5smDtDBOtMRDLBwphzjd8REq54apMUNL2JAFT0S4LdSLIRjvymYYU.QV7YftCjcSaVIywauIZnXGQJ1mDN_6UU7YntzB8SyYbVcQp1QXZqDVT2Xmhsm.QkMGZIhhpOmPGpwaEX_WnD0qNyxAI0qkNNiGP6NT0qyAMQv5AjNkRxRovlC1e.QJ0REGlEZDXDAsm1Dd_1MTLZTdNkBliDL8dIXNZDPmAJx0DcThCoFZHTkQQYS.Q48wONjRhS2MjIEGMNRnrOTgm1E80NABRxQws1BMMqMRLbnwaW1EkFZKBCOT0.QRMRvQlwq5qDrbdCizg8SGaFT2Z8VGOKGRLRDQocwjd9Ra4MRTGiQpFrjNrAO.QktMeEFDrR0JiAYWs4Y7MimTOYy2woqjtlZIJMRTPDAxkUk9bZAixxS04Jkxc.QxLRbIigo9qk9tCbmnUTmYrJMi0LZflrA6F1ENOREn17S2UoboWNJRjpui7hz.QWUQUYjtsQQtMJjpGSBFviK_0mjpEZSqFZnjuwh5sDaMdQM3AjdMS7R02JMQg.QS34gmkd__EqmDP0ZXhcxjKdCGIJRbVHQQWtkdGiCl0iOgP35Jrk9UWEEj6Nu.QJVLOWZUpAtj50dQ27wVViFzS25pExaxJ5WlRgYcQEduGJBxIT0YHZEGqJxip.QTJTIGqJZrQCga5mEN2KAjiST2sjZQMIGR3QkBBxujrlhEpHRXJDALStkt0lE.Q1ZgNzDYVCRv4oGHA1KPiZjgUeE9rVGFjrS2WakoauIpdpyBMm1kdGyCBCKSy.QtHRfVISyBxj6VlSsMJDdNjkavEt0xMhR7S2XYjtgTLRXlHQzi1kttCLKmTPu.QkLsFAC2DO2rCRQQEdedCiCLT24qMmUu3QbZim8S01GKQUOKJ?UpQBpejI8lO.QDLJjpGAbWtid0RoE9lVGCmzK2R4ST0XThIGEMZnrLwhB1DLuuQNJZnrUApku.QQ2AsgR9QblhyqR0XDZYkWMZHhPBZxck8jhAmUTOuJTRJtEt9ZEBSST22YAEE.QQKZ7ajQApgE9NyOkkaN2rDBGzEtdyOIHcS24JzIIFDRvQFggYOkd8IAFlkSy.QkNyQGD3DO0QWqg1k9xMEnm7NwYC4Evk9TdAmDrR05FaQMJ1YHTDDMS0zmiYQ.QF3MT0WFBcSTKZDJCQ54oEdVZKiByR2ukIEIuJRfnDR4scDp9BMsGRjbiggki.QEdF6SJVcO2pTIkwka2yGH00S25oRMavLRjt1mwkykdzMAEEbSSZ5LpkV8YzW.QkpNRCqaWT21iIcUrI55akQQQQjttGJo1QfhmBrR20kZIGq7Q3UklDO0YF60c.QC5UP2FCQ0ikbNOEnFWT2XasIMHIRnQngJtYktE6UHULSy3aLlYOKZrKEhRx0.QE9UGPFUSR2Z8UeUtJRerHgg0cj8rhIO6QTTDDDS0XlBMMuKRjru1Ke1EtqEA.QBg48gk9TZEp1MTw2qRcSv4AZTjUzS023KgYPJZTlOWw9sj5VCD2MRLfpgoYx.QZsRMSMnYbHi7IhFhzFP2tkR0mkc2pAkFDO2wXQBpE9LhMEUaS2WTAIWRNR?Y.QtV0m1kMN2YhRKSyRiIMgxMZDVJyDSzDKeiKS7YHJgQrS0V6Spav5gYfgRLTu.QZKCckTMZHVni5Y1EdUhAkE8S25LVdSqFJnroQggwkNdyEM5FT05XSQKILZTf.Qk0DS2wGqEKnGR7UJApM1jb8pImGRXPjwJBpj5EyGFFBnhN2YVzkd81OI5UT0.QEthIADzROMyyQRxEd0tOEGtS2Zs1lWvLRHhCQ5BjkMeGAjmbS2YmhEMp1Inn.QjJlJUw4YzKjj6R0OVyEKnIZXNkgokuk7F2GjVLOmL15IpkMshAGkDO03IUoY.Qsh6BpE9jFAoGtOiWoRUWE9lFAihBS2Z8z8kV7YPTAxTTyVXrgUtIZ?alxB5w.QEN8hEkyST2Z6CcU1MRTnQwoQrkdFiKhCqRSWZioe38YDfNWUT05WAckVNZDb.QR5oaHi2sO050Qk1jd_6UuJRnpRAr9uk9d2GLGFP0yjRQoDNcpaRNJnxRHx9y.QH3wajj2LO0V5LxaE9VCBjUzR05ZUQMJ6YPhsqFTy4r1JGuHZPNFgocyjMVCh.Qj88JUPNZ3WphcStDMOFIn7YjTFxBT05rDRYRMZXXkBpgsENtJAhRBR2Yb1FG.QETyNcOUYWxk9EmADSSRwZrSISLKZPlPjBtgk8jdMoocS2VJ80e1LRLhmwY9i.QZ9YfflgrS0T4KlWv4AebEYFT0GyIEMnFZjvR4ROzjtFOWNMR?QmSRBvk9NNE.QEdO_GkE7R25YSgU2LJDfula1ck91Sdlq9S2P2AEWO8o9KAZ1Oy14RUvj8V2U.QwCxV1Et9YADCzNsXL54ukdVGDjSsS0OGBcWVNZLPDhIpYkTMVEEFDP0x0QcY.QD9pAIoLR7UJ0w9ikc9xEEUiR0ZGBcSv4Y7aARiO0K04Nvjd6YUy84wMCSNP0.Qk9LdGtIOPyXKZY0E9lFABXUPczYDtgEdV2AhS6N2XYpcyEdeEAJVzNwSUYAr.QD31ASvMZjfOjYaxjiZIG08AbTkCTT2X6AEIrLRXbLSw0gjddVQNLBLXjQQQz.QijiOizyIQtDM_yOP6AaVIiyR05rdIUw8AThBD1O2ZZ5o0kMdlEqZWPS0Hb9w.QCgwcmDKeGWPoo0Uh7oqSjJ9S2ZXq4uY9IfNg2TSyVnhEOsHBbjKSx9yEduKh.QAjsS2HzAEEEHBnrqgyFljNVeMINRTJBwwFrDc0QYz8YdjIH8S0Xr0RcvKZHT.Qk91uSQZWT02Z8VcQKRrQnwww0kdEeAEFLS0GiIQWVNZjpswhRtDtMJCC1gVP.QIMRjbDRgoyD8VFEm3YmXpS8S045KoWxKZ7UBgBlcDHZAYS8wJJgxJN0tjwBj.Q5bISvENWyK0bWT036JwoWNJfbL1okakNWGXyaWT02qTYW1MRjjBQAtyjNuGE.QrRYUmjlcESLJRHVjgJtcjdGyCDKRnltQggokNW_YrXUO2Q0IMak7KhEDk7N0.QBBpMwYHIYqkLOyECoFPk4LJJtj9SFEnGR3YIyq5okNumCEFrS03HKIMpKBjv.QU4wAvEN_qCrXkOkYSQNpENuiCCFkOwOW4E1CM_ZgE9tCJP6NP2P2CBrE9FaI.QmVrS00jAMOSNRjpig4ExkdudACFjS0ZciIGn5YPhFG8SwS4QUeT8ILjB18O2.QkdGTLhF7R0Z4jQYt3Yjvoj7R0P3qQMQLZbryngi1jdiACvKRDLERI9gkdlOA.QW5qwmDrlOUQJRXjoAxVtk99ZAiEMSk5bMMMr7octIUzSy4IBcoZNRbnGgYcs.QkdmKfEmVT2YKaIUu8wOVEyZN2YKwEzDG7YO3MZnxWnqNrj5bFSu4QrEhmTO2) (by decide +kernel)
theorem p22107:∀ m:ℕ,22107 ≤ m→m<22607→Good m:=
 sound_run 500 22107 (dec `QmCpl1.QnHUPmY5aYaDNeeORLZjhOxwcqjclhaxLRnOEgBpuEN8MEKaWT2N1JkgzMZnb.QwMR?UCw40mEtVdAll8OwRzYYvDrVEOR6oahrRhR0yn6UWPIZDVmQ8i1k99tE.QX1RYU0MRPTDRA1wj91CMLIZftIxo0qkcGfDE4FPoY2Aaxk9deAEjiS22qIYY.QszsizE8dWCKG9O0YjIcUkdbRGCC9S22K8RrX8QfRBW1S2wFBQg18AvQDYNTy.QMiQ5kCmL8kEd1RACixO2sVQoykdGLholDSyumCdWt3AnxwyCS2sVCEMtLZTl.QTpZEEQKRjfoRZxojmEBIqKZzWniDizjtdaYuMJCZmyi1kjx9de17YDfrgQPg.QWZiUiXNZbnwha5wDMcVSMMJjZkwJ1kj90IOJ3QbIB1STyPnCgk08QnvvQsS2.QwCBpgkdeCFGpVPizVo0mDtcFKyJRffu2LKtjd_WFvJRnIjwwcaEdURAokETU.QVMZHLDQYUijs8IInLRnvvBStwEK_KhkXNPyWUoc1kNmGfsGMS02KFwgRJRPl.QR7YCfDJNPOTBANvkNG6UhHMPwSkgAxEd_WTCyzO226JMwE7lODhlDS00mAEM.QvSQQWkb2WRkXcS2LkIEMIHZjtuRxizFtMqEgTqFrDd9VOJJZ?SCQCGnDdGPJ.QHQxi1EMeGDDH1OcZFKMKjZttCJHRPlqi0exkMeyEPIFP2XbLUUjM1dgZNRnx.QPMZfrti5IvDGmmOJKRjTBwA9kj9rEiyJBXnQgBKpENV6IQLWT2xHLJUsGZPR.QQAa1qjTeZi484CTgHUTs5KCMWtpQKHD7QeryDrR23asNr38o2WJo0S2SjAMS.Qk8thAmGUT254BIMwJZfpzWoogEddFAhjCS03ZspiU7YrSHkTS25pM5u4MBfl.Q1pIxyEdV6AKGWT256cZcT64SnoQJTy26UMoZNRbXKUa9ijUW6UxLZLjPj8m1.QEQJdzkdNyCJm8OsSRIxkD9TJCH1YTnE1qNgP048wEN1UIn1LS2OmKdSqIZft.QW8QPhJa9S2rUBQcTNRXlxhR5eEctZEBiTPmy3KQukduCdNYUTyzHTYQsGZLX.QnARxqkcdKhp2LS2pjhEElLZnxXX7BtDNVqItIZjVIzBtmkNG_WL2DS00VRAj.QoALT034DIGnJR3WnA5wgj611avIZnv1zosqDNWFc4MRbnjgyZzDo0BgWMRTn.QjTMT2WzIESKMZnxrSBJrjFmJCj1QnvgD6S24bDEGkDJbnRkDW1jMuSeU94hv.QBFDPk5A4EnkbeKBj4VP2sDYgzDd0JCM6ouKCyrS2OmAUMnJZnv1mgAtE9diE.Qu8YHfjAyNyXWyBrDbDBInHRrSGwgoWkdcpSql7RwynaccVLJvUBAai1kd_2A.QEdNmCBkUPOTTwggjdcBU2MRjty4hRvEdGDBpoMT2VTBEInLZfrSnDGnjldKY.Q2Ic5gkN9QCDZWTaZ8KgaONRTlQzZ1qktFJAjGUTy4rUEmV8IPHCiZN24FQav.QHHRjEBwR5mkNlMAmDqR0XLVMU4MJnxV0INxjHMFCCCZfrsghZ1ENaICIINPU.QN8wipHh5Q2Z8Nmq2MRnft0DOxjtbpGoFRXfBQp90ENTRCnqFP2Zmx8oD9klK.Q55pYQWNRDbDggArj911GqIRnRFQwgyEd8UAr2TP22lA5gkcmpGx6VT02SAMO.QnAxcejN_uSt6QXFhg5Q0SkIEGLLZnxORQ0ej8rhiVNJDfqzo9sktiMEkoNTy.Qtgx9ijs1FIpLR7IDQZxkkdGyMljbOsXZASrkM_aFByVPu0pzgsjpcFUOIRnx.QHEZnvQiQ10kNuyShzTS05aLYSLHJjvRwg0ijdmeczLpmlogYYqj9jAa0KZbl.QyVJoiSKRbryY1e1EtVhAqGUS2RI6saO5QvEgoFT0v2aQYw5QJJDCDTyTJbNI.QunET04LdQeQ9YLhsEkS0v0xEnX8QHPAIOT2XJUVMIFRnpOwQtsEdVeKM3ET2.QHw48mj7EOEFDRfJDQwsqEdVCFEV7N0LDpV1DNmAIV8gJfhyhN2VKBxuEdLdG.QCypR0xXSEEmDJTnpwaW1jtkMSq3oMJhFrOsuzIswkt6MAEziS0VKBwavLJPh.QhiKOmJEpI1DalCRwJZnvWDK1iE9qMCGEMS04LiMxZ9QXZHziO025iogktKFA.QtI5GbpjaxskNEdAH06OeYpggqEd0VCF0UT2q0hke0KRjtujCKxD9zlCJ1QVf.QM5YfdESMT25bMpaO9IfhjFLT2Y1QcULIZnv2nLOpDtFJUr2YPRFzCS02abkU.QU74gHixyNsYnpNrjE2lQq8Y7OjLWT0wl64gRLZzOGwDSrkt91Up2jS04WJIU.Q5GZMmZNx_amBK5mE8M6ABhRNw2YAGpEttSBmEUO2Wp4sgEdLRCBSRT0uEB8i.QKK5WbiABpqjtcBMNLRntVAaexEduRCB1iR2U3CFaxKJLfDgYaxEdTdAHUqS2.QKDgVtE9FJCmIVP2WoLWxD8rpMJ4IbrxQZS2X78YQS8I2GAzZN0ZZxFxjisBC.QqHUS2VGCEOJFZftNia1wEbG2ChVjO2JEhgUENWRAlzDS00TBwaV9YPfEU8OW.QDd8MCoJZndpB7i1kMuOZlVVPi2JTBlk8VmCp40S0RobJInEZXpTzgcQEddKf.QIhAJtkN2WjEYET0yhIIaO6ALhFFMS0v1hIII8AdGByCT2ZsLIGvI5djnhiNv.QHEZnlNj8izDdVBIGJZTnJgYQWEtlhCNaWP0Ypw0kk9tCFETST0z2pEMONZPj.QIHZjvzkKKrkMMVAB3TOo2DJYUkceIAE7NPuyXScWCrL4mEd9MCkDzR0NmaIK.Q4bFeewIRbriAxoYk9tOHkkaRwYrsVOL2giPDBUT2X0IYOYN5aZGhBpejdmIE.Qxgg1iDtl2QXMZbIBA6RvjEGFiyJxOTFggRxktTZAJ2LSuQyIMOJ6Y2OjEtS2.Qx6QThF20S2NVaIKmDZnnxkaJ1E9tKBJ1KS23p8ZQKLRftM0qNtDdVECKHZjv.QiwJ1gEtlKFB4kS25LNUMnHRbfqw4IzDLuWEvKZntSI6d1EdDJCtX0S2uDRUc.QgCqSqSGKYSy5YjdhgqS0NyIUYR5YlrSk7R2ZMdQQK8waKBCcSy5qUssXMR7I.QnSwgejrd_IFDZnlvwoBpjUTBUL3AHhDlrO0pioVtENyEAHkiR2vzIUUy6Qbh.Qvy6O0FCwcUkcsNACDbS2Z7AUMoqwRGiEZPPlgYxwkduOFsZWT05kZEGkMZfn.QQJVT25ZbUOIHRnrGSokejNepImJJbrSIMOpjm7MUMLZXlxyAlYDd_STw5Yfh.Q38w2CA4FT02iAMQTMRTZog5wej9MWaQLRnxwkRFnDr7MElJJnxOgi9oENdNC.QEdLhGklTS211RYOJIRftSUQcmj9VZEj3YmpGiRR02micsZ9YnhD5VTSYWaoi.QYZDESK3IxQAxYS2ZcFMeQLRDNERaV1DL8EG4MBPlqRgkUjdelYTNZnxXJJty.QM0Z0cSKBjbBQYsqk9jZAB2sS0WoIcQ0sQXZs3gpSHHtS0WJREWt7oEREzyR0.QhTqO25bcWxkcdqCoLWT2R2RgSrGRrQmBq5qjddCOJHZbpy2kWtENVhCu4kS2.QCiCT2oDJEUz7ItUC07OiZ7B1ojMOGCmDRnxzwZFljtMGOJMBfbqzR1eEdNCH.QUnpVzkZmZCFTVPwIiIIYENehGiDSS0pjRIM48AzMDSVP0ZaEOpjN_iMv5IfZ.QIDBFxkNshOo3FT0WqEYm2LZLVpQS1sENjMAKncO2z1oYWjqsQUz7gkjJySOM.QEdGPhkk6R23Yb0iyJRrQHQyFxkdFSCC1yRuWWCwcQJR7UpDSxeEsrpAI50Ok) (by decide +kernel)
theorem p22607:∀ m:ℕ,22607 ≤ m→m<23107→Good m:=
 sound_run 500 22607 (dec `QjDjOeMRgwoEN8pSKGMSyRyQskX9gZRiwiRkYnIYa2M.QMFBMaP84apBDyR0VmAcQzLRnVHRgkmEdbhElzbS24ERESRNZbluyg0gk9E_A.QjN1pQP6YLhF5kO0z2QVvk981GKmDOMZcJ1gD9zJWOIRDRGwRxgkbVOClzyR0.QyKRjtUkoowkcuCBDErR0SzA8gxKBjtxU5gcEtKJAG0SS0Z0IseSMR?ctgwF1.QzzAoWMIRThOA6ZvEdcNAE1SS2tlIIIU7geLEG0S2YrsZkT7oKhOFTT204T5e.QCQ6JvkNsEAhCMO22nrYikNlZCHIVT2XZTdmV946Uh38S0X4T4kT7oBPB0LSy.Qk9tOFqFWPsOGh1ckstKCGlVP04JIwkF9MiIi0qNrEsMuMqlrS0RoLJKVMZrM.QBCSR0ZpREEVN5_cBQwBzkK_ODCSJR2ozAwcUMZjpTzoocjNTEY4MZfnJiy9k.Q28IqQi4ET24qCIQv7YzQgkDOg505kokNVGAS6NTM05jJQrIRjnKTqdzENbZA.Q1Z0EEFGZjhEho9ikd_SBBY1OStVJUSkctpCIWUOIwXDtkkG_WnQ7FTupjZYq.Qv2wM1j6tKEj4Qjnp1UTy4LbcYOKRbnPVY1mEdNiAFVbO0Vnp5kkNWlAhTqS2.QrSaJ1DN_NIJKR7GBAiJpENuqGtHEPs3lg0eDYkNSuMZnxUWokgktVKABCUPy.QzkIwiU84ipvgRNMzXi1ijmF6EvMRnjs06h1jHG6GnLZ3WJDJStjcN2IJKRXf.QULOT0VnIIQKJZPlIQQUUk88RCqHET2shAMWS8IzWhRNPOZMLWxk8UeCIHNTw.QJiAUYvJZnrQWCSxk9kEACE0S2zIUUYt6gcbJBBS04XhMSLGJPfFACW1kMdaC.QwKZ3OmCxMpktrEAPqVT2Z7Qgs4MJ3ICwCOrj7IAGxKJjfOR4s0k8V6CDSxR0.QDMeueWNZjtxCBtoENVGVmTCOiVpQFnkalMCRZ9S05oyIIJ8QzIiwqS2wnKca.Qskg5gkNuOjkTyOwXIJJvkJ0QAkXNPW2nSo0kMulGCEUS01VZIQMIZnfNTQMm.QkAMS24Ja0cSNJDfFiwAtErdKBBo0S0ZUBEIyMRDfK0xNxjNNmCR7QbHh0jOy.Q4MZnpMji9yEttIADTLOoxBgocENzIAllzS0VkIMYO9oOlxVLS2T5agcU9Ynt.QkN2GhiTyRy4oqEcQ9InbBY0S0S4TZQJIJbbFRRizD61MEPKZnxWaAtyjN2ZU.QLTyR2X6LIIFMZjpz0q9yBtzOqY6axaDdGGIl1QjRHhqR0PnCwiTMZjGBgIKp.QDbDRCWNZbryjY9gEsrdCIlDT0WVAkawMBnQiAB9gE99MCGEFTg3XbgUt3Yjp.QC0KP2Z0o8ykd22KKYUS035bpiyJRbnIzgdzkbLdILJOTy5rDNeUNZLhJxogm.Q1UZYOo4QLTIjaNqwTR80D98AQu64SnHCSNqZ0gBvEd2SJFVzR0RoSMOZ9YPj.QEd9VCiX8OsXaEpkDYrEIP8YXXgXUT2X7L4gW9QZPCSEPa0ZI0ekb2SDwIFT0.QqgKStEtdJAPoFT0tkJIKs6Y7UgBST2vjIYOWNZfpx06BtDtMCJuKRnhvVwkc.QYabZ1kalIADpNP0T0gYgjcN2SULZLjNW5NvDcDJIK94WpHzzSwKjAgURMBnb.QYaU0kE9l2WrGWT0rRAcQpIRfnIgwNpjJOqEEDZbpDQgI1j9LVGu44hnLYMPW.QSMZfPCwg0ckttdGrZNT04ESEKJ7IPjuh5Q0NWZgYOJRXpCgi9gkt8YIN3LO2.QEduWAhCKN25nL4gkdeVAkicOqQ2IxcE9rhABTyS0rSAMm0MJndogqBrj0tNa.QpSQQSEdO_GhEkS0IThIGk4YDdgAiR2Z8UEGlLRTjvUQY0j3daGIHRjpvExwa.QZHKskVMRjhKwJxgEd2OEhFzNwzHI5wjtt2OUNZ?UEhY8sj9tClUswVTMHJnr.QnwwoajMlMG2MRVhlwi5kDsV6OKJRbhBgwEtEdmKTjDNPK43JkYk91EABEbS2.QVMRjrJwwZvk7lOCFkLS2RFRcSLHZjt1og80EdOmMPJ9Os14R4wjZlCMnGZTh.QHigAzEdumAikEPq1V4oWk9tOEETrS2SHRIOpGZjrBg7dzEt1EAnGFT0L0IMK.Qk9lmIqXUS00JJcU0KJHVigLKzEdmKDl2ET2ZJkYOMIZPXEQgccD8tJUQMxmv.QmAwcgkdzIClFEPu2aDd1kN_aRn1NT0ZUhMQO9QHPmi9Ss1ZRYQLIZ?UogwgS.QqTo8mkcuOCDk7O0Vqqsgj91qg0LZ3SHwBxcjJmKFQMRzWjQxoaE9MmACyTPm.QkNMJCEkjOu5KVMSEdd_cQ7VT0sUBUQQNRrSHhhBjkNtQCGkcS2y2KMaULRLZ.Qv8wNjHBZNy0IR0ejdCdIG1AbGgwLPMXIRMtkZtlMCDzR0Z89RoWMZzWBggcq.QhV9O25XJQrj8cZIFKRDboQxscENclQIFkOcXLYgUj9rQYy8IXZjHNT0YrUYa.QtHJblnQa1ejhkFUPM5ihLCzBpkduSbhRROcQkQFvENWEASqVTsNm6EtZ9Yjd.QkCKR24Ikpa0LBTdJggoiEdmKbR5UT0QHRYOMHZLPBQItukdNSAMJWTuYbsoW.Qz6QPPj1jOmZsxkYDXmCKJJZjvWJCKrE90NADo9S054bRULGRnrUggUSk90xE.QKkREm3M5mprzgF1Ed8lGIH1S0PXAYWs2YjODBZR2UWCEcv5IVhJGsS02HDIU.QI1ySU56BsYOKJPfMVh1kDIThW1LRnrPxJteDrlCUsIR7YKUiNpkNuEAClDT2.QI9YTnJTUO0PWygekM2tIBBKPkWpJkqk9ktKCCjS2Z8iEKNLJnvRQYgYkcGXA.Q2nAUOqHJvUjAB1wD5MFiVNZDXEQIJvkdGvOwaWTiX6DZiyJRfpwW6Rrj9lEC.QBS5N24zIJtkNdGPm4sS0Z5AIQK5QzMBmsSwXpDkgSMZPhpRwgUkdWCdnm9S0.QKtgmnCNRjdkgYceENWyUTa1S2ZDBIGM8YnnPjFT0KRAEKQMRbhOgooiEN9pA.QEtllAKmTOurDhd1jdaIc48QmKijaRcX78gcQJJXnyQYgWk9sRACDCS2ZICMO.Q4RgYUkdldErm7NUwXwJnksd_AM3sO0zhI4wkdbdADiRR24r1QKNLRjlIh48m.QVLxWToQgYQENFuQG0KOgnCZ9okNyEADWzS2YLdFgzLRjLDQ4dzEN6MAhyCO2.QvwiBxkdttCOZFP21BQaxkd_GXJaWT01pTQQqHRHhKyKazkt1EAkiNT2RkJ0g.QNo8S25ZaYOpnQXFUMRfnxHJp0Et0xOixJS2S4BQaZ9wRdgRRRs3Zk1kWNRTl.QDtE_eTMhmLEgYVvE9zlQkjLOi5XBp0k9MdGIm8Syx2IUcwMRftFgYwiEN_pM.QENmqShX9S0O1JkcU7YHLgwaO2t1RRtEcGfZlHVT0QVZEGE0wVlIiJO2yR4we.QFkiR0y1BooVLJLfoCcizkdGbnCDUO0wWR1sE9tCNBljS257xEQJIZndNQhJt.QEDTTyvVyMIG9YjZGEOT03ZZgYw4ALFBD6OW5qpYQjNltQJNZjtV1Sa1Edd2I.QFz5O2y1wkukNuqIO4MT0Xr0BlUMJjjMSwomDcsVYN94gpNB5QyR4jhex6QfL.QPNZjdnA6F1EtcdACCUPyozYJpDcVCHoMZTlCQYQuEcueAC6NT0OlBEMq2Qnh.QkdFyQFVLS0ZbddSL7ADFhicS2wWSEl0MZLbIyZ9iDMmNSMKRzQGQAtsj8U6U.QLWzR05bAMOILRXjq0ocQkcNFApY9OuLEYkWE9lGVNI9S0ZsZUSxMZ?alQgUs.QErV_IG3bS0RoZUWvJZvMigR1gDMuaOMNRHXHTi1sj59pWtMZnfpA5sck9V_O) (by decide +kernel)
theorem p23107:∀ m:ℕ,23107 ≤ m→m<23607→Good m:=
 sound_run 500 23107 (dec `Qjd2RCpHZ7YKwgcejdZIU2MRHftVSxkEd81MiR5Q00pBIOJ44abgB7C.QDNOmCR6QbpAyZN0TpQYmFtyMCgm7RrDauNEn6ADbgBBR2TIbti0LZTfrUJxk.QNHJPlDA8izECmOBCipS0z4jlc2LRnJjA6BnjNG_Yt7YDVEUbK2nAMOkVZwFt.QRoYwojNNRgVLZ7aFw4dzkdmGVFjSTqMRAceRKRPdjQ40eEN2SVCjTSy04LgW.QN8QbfCzaS0SHZMtYNRjvLQgRtEZ2mOuoNTy5iIEOrHJnfq0g1gjJWeGkCZnp.QSKJnvOyAlkEtM_OFFzNYRiA1okNdpAQ5ET247aQcP8YbIiwVPsWTp8ijdGBK.QkNENABT1O2wRosgDEmGWY9IjZHi5S0U4bMKpGRjdKQZxgEdelCKoUTyW5Bwe.QnShl1ENe6WsncOuvzQJtkspIAkSrSoWpRUeyMxipT3KKtjJNFEMIZXPGyYl1.QX8QPfIUjS2WJTMOqHZ?WJQosgjLVlWNMZfNiQYUtEdmOjiRFT0z0JYcwJRHb.QoHUP0u0RMOEtFmArGtSm5ZbQoW8AHTGWNPwv2psijo0xGo6oGhlHMS2Xpq0q.QWNZjlwi0ezkd2WXh2rS2ZlhQQX9YLfmzsO2ZsYgaE71WCD4NPiTmqoWENNGA.QFgIpikZGbpuHWT0ZMZMQpIJLTEgQWvjxlheTLRXLBQQYWEtlOHNnkS0S1Jsi.QHqNT246EZeV8IjtEhhOy1HIVvjdDZcQKZzWmw4gSk90xWmTaR23mIIIGEhal.QE8aIClF0SUZ8TlaT6w_cJypSaQDBkYw4QXjQGcS0ZLCMWOIRXVBQTSrksEeA.Q5orsaRJZnjFRQJxkNGNEB0ST254KEEjGJjtU5Zxaj9UmWR7QfLBBRP0zXSMc.QQKBnnOSTOzDN2SPoFJnlNwogYEtKVAD1TS0ZKDNrWNRjNBQ5EtkduSTK20S2.QBhBR0tlKsYRMZLZJ0y90kM2iCtXMT0XpCpYNIRjZDhZxeENGOEq6VTyV5roa.QnUbOuUmhNrE90ZGMHUOqZC4R1k9clAwIWT23YSUMU8YflrQLP24LxcSkdE_E.QTWioWtMRnvrwJNvE9sRAD3MT03XJIKGFRLZpTJ1eD9tiEuJRjdEQg1ikKm6Q.QQUA9ijKdNaO4YjtIzBR2uyQkazKZDJCQoFlkdGnEBV1Oqx0I1yENeqMh0DT0.Q1EBcYtHB?QFAK9gj4jBK1LR?UmgggWDMGBMVLZnjqySStDciAGS9gGZhxqOw.QJFRnNFBxocDLkEOMHJ?algBt0Ed_1KC0CTm31AUqXNBfpLg5Y1ENtxWTa1S0.QDCaN2N1Q4ikdbIChDCSw56DEEX8YPhPzxO0w1oMtEdmiEiGOPswUh4eDE0JI.QHx0S0ZjA8gxJJnvogh9wELmWADDcO25qT9yDN2iML4YRhjg5MypBQOrktEaA.QUy6RrEdLNCCiiOmZclUwE79IAjVNPqUCQYqjJNFSWNZnx0X1exD18IEV8o5Y.QP4QbhOnVT0GyAMMH4QnHgFrR0wnCFKpJRHZpgYUwEJdKJFjsS0zly0k1Lxar.QktTJAMHMO2szQaxktKdAGJNP0sUgaxk9bpAHkzS02hIQMy8Q7QngDS0V5jlU.QtyRtYkdmOCBi8S2x2CIMLNZPhIABlgkduRCBBzR2rjpQMo4YbTAiaN2HToJv.QYqTArYNJjrrExYvENNaAr2sS2Yba0eULZndnwKaxk9E6AsH8S20YRUUYNZjn.Q4MRjVBwocSEN2iEGkCSy35TgUrJJLhmhp9yE91WGBypRw3UAEKP4AmbjTST2.QjyaS0VTAMQMLRjrUZw80k8VlEjmbSyP2KNpZNRXXFgo5kjqdWEEUZbpTJCOv.QgEzR01WCMYSKRnt11iN1jbmqeR8wivgVLOOXYosYjc2IKGFhmrrEpYQEdOFA.QYNRjbDAp9wEtlWADDLTyT4KoeQLRnnrhxRrkLttSmFDOyYZDxuDjlGFX8I?Q.QUQY4kEceZABBrSwOTJQuY9QWbABqR0XZ7QULH5QXoQQI1Et8dGHEWT03X6IW.Qi2MPsZrkcQjlqAQzKRftSAJ9mEtKRATa9S036ERSN5AbpoQZRcyWR4kVNRnt.QEjNT0w1IkUuKRnVIQ5NvCrlJek81_KhhRS0VXZEEjCBXjvWBazjUW2EI2QbJ.QU7Q3MggBNi2qYw0E7zxUJ27S0UnBEMRL5OfrQ5kWkbWuEDUCP0V1QUWE9FFA.QDq1xOzMRThvUgUWEdlKRjzMT04VAkm4MRHZISStkjELhKy6IXjuw5R0x2hIY.Qp1LT02XLIKZNR3YmQQtaE91KAlDrSuX2SQgW9QfryBiRoyIioWwIRDNCwA10.QEsdhEiypOMQVh1oE90NAp48S0yyIUSN7Q?YIyqROs0QgWyLRrSERgookcsdE.QGCUSrEH_OTCSSS04GZQm2LR3YpBS5wEd_pGiCET0NGiQKn1IftMxUPM4Ltcc.QEdGXnKYsS0Vaq0qW8ATjmgoQ0Z8stg2MRjfEBDSxE9KhAhLOT0qCRYcQKR?c.QK3NT0yoDQOpIRnnIRRxcE9DFAkSaRy36EOUzMRPhFQAa1Edm_IGnEPWXWCh1.QiR5R23nr0oY9QeLhDUOI3EJOvjMuNSNJRnrzTxRtDNmtWOJJXnRHxkiE99xM.QUJCMOL2Q?ahk7O2YHb9qDdblCy7oSXHDzOwUURBvkdGbEiXVPazGid1EdGLB.Qh0qN02qTZxjrddCEEZbpPTJpYk9ThGhBxQ2ZTAIGlHZXftQRtgkN_MEDixS2.Q35T1uENUlAzKWTyZKjQKRMRPlvS4kUE9MqEhBJR0W0ZEeWNZzGBggkUktEiC.QksteApZ9S0thIcaOIRbhMkp5ikclOhhyjS0WJzkWXMRPfFQyBtkceuUDSbOu.QjwTexkN_CXs4sO0NViizkbuOblmLPq14CJtkauKHKX9SyY60oW4MR?KEwIOr.QBUsS21DBMoZ9YfdpxzO2Vq4B1Dd2yYOJZnnyTgogkdVuEnF8S02JDEGmIZnr.QD9SdEkDRflQ2wczEN8hAhDrSyZ6pscRKBzWFiyNpDs6QIoJZbpEhgl1ktsQA.QuHRrKBQogsEdGPVInkSsXLNEWPLRjrP3oggEdE2ANIWT046KIGkIJbhNhYcU.QJio5ekN2eAB06S2ZMqcUuIRzSDgQ5okN2iCxpVT2ZcdlgT9Ilvsx6S0YLUQQ.QEzyRkSICMOMJRLhGSQYkjNbhWzMZbpkB5wgD7t2II9YLNiTTT2LVaQQMJZDV.QP3K0cQMRbntzi5ikcEeMnW1OcZqJIOEd_mCkDiSyZ8iEWTKRnxXrYUsENd2K.QMUg0eEbGTVrGMLIRzoR2YZUQUsHZPZDR6i1DmTAcUMBfdnwQx0kbaICBzxRw.QjIsReTKJnv0Bx80ENuOHMZWT0PVZ4qZ9Q?Oj0yNwQiwcSjNbpEV9A?YhhyO2.Q3KhBpkNF_GE38S25akVO08wSlwRWT24LURxZNxCbMhyBpENmONkIOPuvWyww.QDNSAIM44qSH1yR0w1BcYQKZ?GCApkWkddZArXMPwZLTcyD79MES8YpIBR8O2.QNMZfjvGxZzEMuyQk4MT0qDRoezMJThOhIRtkM_FAlnVTy57AkiTMBfjvSIxg.QDN2KmUbR3UpSApYNMZPfJ0pJxDNNBGvMZnLCQg10j9tmKs3YHhmiFT2YbFYY.QTnZ4oVLZnpSIqFvENbdEhi5Q0NiAYQtLJfnRFxJtjL2xCk0oOlFp9OczoqQt.QBSJR0myAIMnGRblJhokaD8tGQtJJ?cmR7RvkduZCCTaN2VZAxkkdGfADjTS2.QJ4YWjMkrOW0AogzkdGXfmo8S0PTZgSOJRjnLgw0kEc85APaNPyXL4IvEt9ZE.QkFtRAqWsS0ozQIIJFJPdEgKKvk8taIBULT2rEBgUN94RfAyBNwWoCFnDtSAM) (by decide +kernel)
theorem p23607:∀ m:ℕ,23607 ≤ m→m<24107→Good m:=
 sound_run 500 23607 (dec `QrCRowEL_iCvKWTgR3qYSWMZnpKw5d1k9iEABDqRuXLT9g2LJbrORgse.QkM_aPFHUToZ8VJOrJZnvR0Ta1kd9NClziR0T4LFMQLpGhMgcS1EdGPHpIVP2.QXiYgeEN_JAoZVT0W5AIKJ7QndsgZR2FiAEQuJBnjQwY1eksFqIiG8Owviwog.QnCxi1D90MEl14mpsi0S2SISweT7AinlASR0y3i4gyKRfKEx4gekLsJAL5MP2.QiDqR0y1BgSN3InKBYWT2VoKBnU8YXThBMPkYBwJzEtbIAhBZR2vla8m2LZjd.Qz8IXZkq9W0z2xAMKGMS24q8hWU9YXhHRcO0NRQOtkccVAP5UT2YrDdav7YHT.QVqRYzEdlIABWUOyUoIgSk9UqEkiJR0WqclUrGRXnS3BtakNGuKP40S2WaL9g.QDbrAEK7I7YqhaNsTYgcWk97QCCiKO005rcQD77AGGEZLjpRCizkdjIAlocOy.QENVCJnk7S0Q1BoiV9AbKiw4N2S2gc0EtqMCnV7N0YICKpjLGZC3MZPLkwCa1.QjUUlGEFRDfug4RzjN_yIvJBnrzDJRzD4FeE28IXXBxyS200AYO2LZftMSSFn.QOBrVtk9N2WHUFT2UmAEGrMZOfqCxBzjKNSSMMZfrtUSazj4daGmGRffJgJ1w.QyKZ3YpgwEtk9kNCKG8OawFwMvkZbZAkS7S20nrZQL4gapTGFTuY3IMKRNRip.QsAzR1ENVCVnlrS041QQWRK5KfOVo8gj68dWONRbhHSQQkEceGfomkS0UoAQc.QZ7ZYYvIR?Slw4smDHEdi06Ynxl1kS2NmKVQu4Q?OjhqN0ZnqY0j5LROIMZjb.QDItSuyHKUcPJZftxTwkikNiMECy5S0VIBUOqFRjjuQoMzjLWEEk1QjPlTETy.QuLZjrogBB1jNkBKJHBfnQSJa1jYeNgR6InfKUET2PXqQMsGRnrIz6BxEduqC.QIzQEEOKRTnIhaFnD9EmKJKZnrUJ6Fvjt0xUsIJdnHg5kcEtbhArGMTyZbNEI.QJKxBZjQp9kkN_aTkJtO2X7ggSEMlhCG1LS02psdULGRbpNDbazkNVCRG1DS2.QXJDMQp2QmfDyDPuSYLIOCotMejqiMWY9YuIiTaR225yUUt3AjvRSrSyY5iEG.QRJZnrGwogYEd_KBDFsO01GBWvkd2WZHpFT2XoSMSRNZbZLQxocEN1QELZ1Su.QEtlSEj38O0VIgUukNe_GnHFP2mAwIrE9blCiyhSsT3AcSr3IhDA7FT2YbEIG.QmkzS2vF6giS6giXmxDTyUJCEW1LRjvPww8oktl2K0KOT2P3I4e3MRbXDgiBt.QU0AcWwcRDbpTBlWNIJPjPgB1ek9V6MEUqNOUWKWzjJNCOVLBnxtBqdzEtiEA.QTMZjZKja9skNmyCDmzS0RGqEEjDB?clghFrkrrEAGYMTi24DIWv4QeIATUTy.QM4QTZphcS046MMOuMBHhOzg1okd__ck0iNyNWhQvEduSjmVbO0UXKQsDXeAE.QDtUFIHJZXXqAii1DC2uILG5WhuSgUQjlDRI2LRnxPyq50kd_dAI3UT2KRAIW.QiwSOpENuyIClLOaSoZYuk8d2CIqVT25bbISrMZnjDgw4ojcdRU2MRblGQQsg.Q4LFQcx8wWXhkCO21WSJnjtlae48ITPGiJT0ZUAQcwMJjOkww4qjMeqUVMZTR.Q0LWPy3nxsqksqQAsocS0zmKwg2LZfrR3QexDNeiKmMZDNiga9mEd_MEj2NTy.QV5JUQULZnnywgwqj3txGkIRHPCwJ1kkZuOVyZWTywVyMIHFJnlMgyNvkNMNC.QmDUS04ZAcavMJnluAyizEt7MCJVzO23aicwEN_WnEJtOmzjxczEdNCFt4MT0.QDd0BCzLZPhng5gsFN2mGBEkaxDlsEGUMRnx3hgQxkd_OjD38O0VKgoYEcmaC.QKTAUayJRfjkQ4BjkNOuCPocS2rDZgUS64JbgXEP0yCw0oDZMAWPIZnpsFbez.Q2MRffkhB1mEdmOPHUqR046bcYQJBuMjgYYvj91ymWMZHVCQJpyEdsEAIIFT0.QYrDEeyLZXVjgY4sDamBKnLRnfpTh5ok80tKFT7RypTh4eY9YXhqkFT0TJDNr.QijqRwuEZYSSMZjvRTQd1jNsVOO5IjvBaNT0rkBIUOJhmdiQYUoEdaICBBiS2.QkslKhDSDS00IkUQPIpVhORJizksiIAIn9O2sVSOxkd_aECSqNy4rk8mE9NKA.QZnKROq3YbjijbS04bFYOo8glRGaFT0vGKgUvIR7WJham1jx8hiyLZjtQhQtk.QCEFT0O0AUOR7ITjCzRS2RmKhcwJR?QFRgcwks8QAqm8OwWaRocEtkhMF0SS2.Q0GZEMOaVT0VoLUSxKRTNBQAG1jN2QGVLZHbkhrizEdWZCl0EP054owekc2eE.QkNFeCJaFTy47LEGP9osCAlNT01WaUOQNZjvwlYBnjN2tSOpIvAW8YFfC1yW0.Q3TAcSV7YbJDxQR0uG6QeWNRbPBwRRrk8pMEBY1OiZ8AhzkdGTVjTqN2JBAxw.Q284QnxDDT22DJIIJIZbjvT7BnEizMChSWPmwVw9yldGTnRTcezk91KZEJ1S2.Q14DIMx5Q3WCEbS253aIGnKZfKDgQRxk8tOPBGNT0W5IEEmK5mrPxwAljbehE.QR5IjZgEtSyU46kcv5gQTmE7Ou0zg5gD8dCEDGZXlnia1kiT_czkLzQEBRpR0.QDw8izE90MCjkLPoTG4NtEtVGdjTqS25arkgxJZPTkggoskMUhGuHsS0Y4A0c.QrI5OlCQo9mEd_KNDDOT0P2qYQrJRHbFBKSxkNuyEJ4kO21YIAlD8QEQpJRbp.QkdZEACjSOwYS44okstmCBFjSy53JUML2AnJgWVT2Z8U6qW9YHVmCMT2vkIEE.QxUQckk91lQiRKT0ZyAEMPNJjVGQi1eDbGbOoEJbnQXUOpkdd2SjjFP2wGgMp.QZ54U1jtEKGmEJnvnhAlgEd_tCqaWPuV34JnkcG3AijcOuwEYgek98tOsHtO0.QKDFT2QXyMIt5oQRnSEP04XDpiEt8xGJmrW0uiIAKGUDPmYLQUzkN2Khkl8O2.QWMZHZJgRtwjNkVGkCZvKiQ4smE9MaEk1bSiWUAEOy7QTjQzRR247sArY9QKj.QN0NT2vSAMWQJ5CRFRQMokcjJACiVT05ZBcayJRXpQXSFnk87IAhBWT22my8i.QIDRIGPLZ7aFS6VvEtcIAhTSTQWjIEYwLRerKxqFzkXGZGIGUT25rLZWY9Yif.QiwJNvktzEABD7Ok4oyi1jcVAM0MBjnOW6BzD28xayKZTlNBkizkN8lMLGkS2.Qjd26El0QjvK38S03UAEQUNRblBgq5gldGXdNkSOpkNNeAR7VT2UmSccvLZ7O.QsJR?WpxxZvDd6YEQNRfruBDWzDNdRMP4QnfFBaS25pclUN3AbRgzqNwPBI1k.QrAzBpkMdVGmEtS057KNUP8oaLAx8S25JMxiTKZTfnBa1uktMCBBDrR2sjBYU.Qw4wmdBDyRyUYjVOqHRDfHAJt0kNmKPh0aS2QkAEUPKZXXni7FxDKldkULRbb.QkpV6OhC6R25qbpeW9w2Om08S2Y0AIKNJZbLCQQMOjrMGWMKRXpsTwgYD11iS.QkdumQLZNT23nCYg07YyKjAaRm5LFRav7QbfhCLOWLTIkmDtlpOyLJnttlxi1.QGYUS2tUJIQpJJfLDxQFlENeeGDCCT034IIULLRbIDxIR1EM0pQsH9Oy0Rgsg.QEdGfDkl9Om4VSYYk895YkCaO0xXbQWEtCFAIYETu35AoiUMZjrQDJ1ukNENC.QDiEiCq7gdZIVkSyY6ShSvIZnrT5LOpkd0xMqYNPuZ1ZQvkNsMChFVP2TBIcQ.QkcdlKHncSu53Joc07IflnhCP2vEhZxkd9QAhBrNe0SIpiENOWAE3DOo3arJr) (by decide +kernel)
theorem p24107:∀ m:ℕ,24107 ≤ m→m<24607→Good m:=
 sound_run 500 24107 (dec `QjFRDdNB6dzk9CRGhx8S0Zb1FEmI.QniAQMvJRLTGx4Evkq8VIGkaN01oKZzEEu6EBIWT03nr8kW8Affj0bS0SoyEE.QoFLSkVHZMOoHRPfLQi5wD7TBSKGR7YFyJtskd8pOCTKS00XKAp27QnLjxqS0.QI8QLLBkyN0Z7LcSDSEmY2LZTnPhSOpEtyUClTqS2z2BcWQJRTZEwgVxkdWCN.Q5VZIcwLZvSEhxBxDN1UOxJZnlwCTSzENWOCiB0SuXLVaOp6IHVJkcS0qyIIG.QEIJfVIwpRxjdGjOwIRnpEQQdzkdWaKDYVT04LyEQLGRDdEQqF1kdGvCiEVTM.QiwosaEcVSApnMT03yIYQQ5Y_apQZR2UpKFINJR3SDhRFrkrrdEByFT2v2pEE.QEdFZCoINT24KtFiWMZfdLQaW1DjFmQvMZnvsSgUMkMThKsZWT24qTIeTMBiM.Q06VPkwXpJtEtl2YLm7N235iBtjKFWWt74xWpz6R24zAEEF7oEZKS1OkQEg9o.QE9lGBM3kS0N0RscTKhirigB1ujtNFE2MRfdnygokk91KHI2LPwZMykoksE2S.QqAaBpkt81ECixS004KIUSMZnvK0bWxkN_SbhCaRgy4QMMM64lhITFPuRYRZz.Qld_WlGDr9oktTlQn0qOyYUhWzjNTFo1MRLTIRYcakddGRyZWT25KDEMnHR?a.QtCaR2ZLMQOI2IWhhArR010AUQy6ompgwBX0X7aEGGHkS21JEEQuHRzWngLOr.QELRLfLFqBtkN_WFGWMPkwmKkakdm6ACSBT0PmSIOsGhihN1DOxDNWJIn2Qih.QQLRDNBggh1jdVFU1MRXblQAOzE96UIpHMOK2XaF1Ed__AvIOP03EYBrjWMdE.QENOCNjTSR0S4yQKn0YfXBhLTy5YTci2MZbpqhYQWEdNRAIGNPaZ5Jc1j9LVM.Q4W4SsZ7qIv48AjfFljS0SoTJOpJZjnR4JtiE9rxUvZNTyZst0gyMZnxMgQxg.QPJRblrTQYoD0bdWUMRfKDQY80k8pMCv4UT2XoLEc1LRXhKjDKpkN_OPhi7J0.Qka2iMCCOT24KlNQKIRPlEgpJ1DrtMII6YHfsD7S02J7EMQMZTfOizizj9dyS.QRKZbrQFKe1k9MiACzRNm0kJQSkN_dApm7R0zTRMKOdZnjPnR5gWNZjMERYUQ.QEtTFACyLO0RGKAlE9E2Kk2sS25LbgUs2YUlB3DTyX5QUUU9Q?aBD1S03Jcpa.QjyLT2SmBEGlKRXnvQQYUkNeiIk1FPMXn5c1ksDRCyJ9S22WaYOoEJCNEBhRz.QZ9YnfoBpQ00Y7YQqFZnhLCDOpE9rIAET1S0xkZwgS8YbZnjkOaWpQwqkc_eK.Q4Vg5yk81ONhCUS2wlR0u4MRXPmSQocE9QEAEZWP25WBtmE9KVAvZNT04l6Er.QqmET0PFBckZNZfLjQUOxj17MKINRHTlwJtikNSEApmsOK5nIwwE9lhKJVVP2.QlQwBxkdtVAjVTT0NSAgUsbZXpyGDGpV7YDLjAUS0T0QEO3MJbjKgo0ekNMZI.QktFZIkSSRy3EBIIJGRLbJBr9ujtEBCFMxltGgaFxkttKLs2bS2ZshMIPLRHT.QKyLWvjYNuIK3IvQBjCS2ZMEYcSMRfpyhIRzktzQGq3FT0W6UMOINRnrUwgUu.QkLN6KhUsO2YbKOzj3LNo1MRTfMV5BnkdG6IlItW0368YIIFrR0zYSUYwJxKZ.QkttSbV7NPyO24ZzEt8pAp1DPyQBQItD9tZIM5QVpTzKS2Z7bgWQJJHdt1LWx.QRCZ1iENelCEUqNy2CY1sk99FAhEVP05VicxEdqEAkCzR2rUBIaxMBTdLwoo0.QTDRwcjH1UUvIBKfDwIVvk9EmGPaVT04rtOIL6AKhtBKP2YYAxijnklItL5Wn.QJNRfREAKO1k9NCdhBKR01HZIiTNRXHCwwm1kNdVGEjqS0RWB4m48gFhmQ8O2.QTpQi1kM0xMFTLTe136cWS6QbXkkzS2umAgcwJ5WXjgYEtkdFmIKG1S05pDMI.QpHRjpIgQVtkNuCZyJWT2XLiQKGMhalDhpdzENGeAiypOYXVqwmDKVGPWMZfp.QZbVGGqGZ7Sowh1eEN_KTMa9S0Y7cJOJKZjOGCStaDduKCv6oSdNjyR2LVRII.Q4V5MpDsNSMqGRjRlQoYYkNFqCFFLS0UJcpWOKRfrDBTSxDczMEU9QPNDkKSw.QAT9SkTlJAj0LZnrzTxkejJlBKwKRjt0VS50DiTFMrHRjluCpoaEdOmKD2VPo.QktlKhkz6R2X78okTLRzWCgRxgk9tOdBUKOuPkRtiEtslOBlsS2ZZKQY074hh.QDwJVxEN2_UhSzS247rFKo7YLZiqNT0vGBYOtJZjvzjwkujt7AKKIRnvWKpAn.QoTrS24VKYY07Qjdt28O0slSJtkddNCr3NT0rEBQQp5I7QkY9S2UoigayKRjV.QPWQUMjM1EKKGBbLCwIKvDtNWII6YerGk7SyukRMMt3QfIDj8S02ZMRWM4wKT.QkMldAtJtO2Jz4BpEtdKCElVTsWa0oqZNZPXqCBlYE9jhAm0KTq4G6Mr2MZjr.QktsJCCiiS0wXTNg18QbfpVNT21YAkew64YrAG9O0wRIEvjNkIGPN5CZqw5Zx.QiT7R2XoLgW17YzICRNT04KtMULKZnvWDhBtkd9UGCCjSmY6ick0LZnvWWJdz.QCgRhzjsrNKx5YZdrwJO25rdQWkcEeMvY1S05XSQQN8YjlkkNT003Ksaw5gqM.QhBqS2TZC9iZ9I?GBRCS00GC0cPLRrMBg4kwjCFyeS6ADFgwBR05rEeQKKZTH.QNhI5eE9FyEM3rS2T5QIQyLRPjjQzBtEd8NAjDTS25JUEIXMZ?IBAJKzE90UC.Ql1bOwUGJOxkrt6IMI1S00lCsYy5YXGgSDT0UZcNQPIRfhsACSzjN0ZQQKhit.QBgYQYDH2WHr3Q7OBa1So4r1FO06whEA16NyQnZgSj7ECCSKRDbKgAZxkdGLP.QEdmJAkyCS03YSgU2MZTXIxbStktdWEhBtOylhQcmkcVdAhlbS2VTBEMoERDf.QTArFnkdtdCBDUT0QHSMMyKZjvS15i1jyzUCG8QfpkQSRsZssZc2MZjpsQ5gS.Q0KJXTlwAKnkdOJAh2LOOYIw9wk8EFAFTFT24KtNIS8Aanpg9S0WaDksXMZbp.QjaWdIR8wRRg4sS2tTAsaR84kNDxSSuSDRMIKLZnpyIx4gk9tGNo1NTw0IrYi.QkddCHHErNW4JZsejMTlGEMZfbGgpBzkN0UEBTSO0LDJIskd81QULWPw0JJax.QE9VVCoJOPwTFaazjKGySK94QTBy6R2ZLJocy7gdjrFsS0XLBUcQLZjr04Ke1.QOMRDZLSR1mk9pMAKm9S0s1IoWOKJHdNiB5ekN_KhkD7S24aMwo4MJXZqwpVt.Q4nAEKLLRbbBwI10DHSECDERdlKyoYuDNTdIsIZbjtkKOzkdmqEGncSsPWZUQ.QQJRPjugoYQjVW2CiFZLbsQYkyEd_1CkCiRyNVJMSXNZjr0IRJxksTEAhzyR0.QiFcSyMkJwavKRPXphhBtk9jpOiTaRywWAUOxMRXpjApcwkdOdCRq9S2oDBIS.QPmKEIKHJjpLSJpakdlOVzKWT2XHyEGJKpSlIS5wikMuGJJoFT23V6oeS6AZn.QtJR?WBgABlEEmCBkTzS25ba4gXMZ?UCwym1DiKNEsHRjvTwwgUkd2GJFzpR2.Q5JZcYw4Q7IihLT05X7oWxMZbnJgp5skdmqKGpVT0QmpwgyLRPToDCOxjtlVY.QTKZnQGRQUtEN_CPpXkO00XqRtktyQEhiFTyX3KMSUNxSnSwyBnk9t2AtpFT2.QrLRbdMUa9yjbuOFjIRjpymAVvktdiArZVP0YZTosENslCB0DOg3KzsqDtVKS.Qkd_eElVTT2UZAEsXMRHbHQg9ok8tMCGlFP2T2CavEtqQECq9O0Tio8wjKFqC) (by decide +kernel)
theorem p24607:∀ m:ℕ,24607 ≤ m→m<25107→Good m:=
 sound_run 500 24607 (dec `QQJZvUGw4kUjCuISuHRLdNzJxe.QZ2SQK4MZXpTwIxkEb_6SvZWPkWHhUcEtN_SGnFPy2GoAvkduKFEjSTyuGKUS.QoCNPiVY4k0D9NNGJGRfXpzBBlk90ZChCOT00WaMIMKZjtRDJtkksMuQCXWTy.QE91OEhi5Q2sTAIMqIBeltUaWzEd0RAv5NT0xCRESTMRjbM0Rezj9NdMK3A?S.QUJxQ1j5zlKv5ASNhFMS0Z6IUWvKZjpPzYJ1kcuiCNq9S0ZYJMoXMZPhnwBOx.QPBsS047MhYSKJjpOAZJzkd_aTkCaOmWVS50jdWCEH3QOlGXET2ZsVIKuHZnx.QM6YfHAy6SwZZaUSsMRHPBQgcQkIdyOuJVTyU5QIWONZXhNgAxkD9VREj7oen.QkgBi1kNOmOBSxQ0lRAQexJZnVkQYQOksllIopNPs3JsEtkdNSApG9S0THqgU.QjcTRWXNZjTDww9oENeGAH2TT20J0VUPJ5mtPQYwqEd2CdhjST2ZaDZeUMpmb.QO4VT0V4KNIIFZfbGgDGpkZGTDl30O2ZZ4s0E7tyWOocS0RYjcgTMZnvzyyNr.QoGZnxWnwExjcGXTqMZXdHjYEzjG91MnFZbfHgYYsEdF2KEziNuzTB5ek9l6A.QE9EGAB0jS2YL6ogRMRjnIiZ5ejK_QYu8AOhpwaS24EJEGlFRLhuQ4wej5VGI.Q4qKoeEdsxAClVP0WHDa1kcGPTCypN2ulh1eEttQAHmNT2TpBQUvMRTPGQRtY.QE9ttAEl7NWuGQMsDCMZKt64WRmQpNwOEQcsj6pAWTNp2YLgwl1kdqMAGYUPi.Qmg6SyxW6QmUMZnxWAJFpEdGrCiSyS2ZICMIo4YqKkiBT2vVAQWxLRnljwoYO.QkdeiKPYsOGuk5Epk9rVAj1sSwU4iMSNJZrMkAiRvENqIAFFTT2uFJMKG7AdZ.QELuGTEHOPYSYrAtEdmJAGWMP215Z0cj81iQLKZnjDBtaxDNupEIKRPluVhFr.QkjLT0uCJUYRJZjPDxI1ukqdKROq9S243ZEl2LhyQHxxJtEN0tOJ1aOq3YQoy.QktjZIH0SSk0IcpY2LR3QGxiFzkcEOCCi0SgX7kFKn0Ynno4NTg47koeT6YnP.QEccpSBxgQ23qUtYPLRXdqR58kkdtNEGJ1S0V2AYQRZZblqRIQKHFRntsBx40.QLl50sjM9FOIKZblISFn1EdelGlE9S2WpAISLMRjbLwAGlj8taEDEBnvSxI1c.QsCBQOLGRnpNyqavkt0ZEDF7RwZMbFGSNRXbFgKS1EN2SVKXUS0XWJInWMZXb.QUpLcQrLRXpKAUezDtNJewLB?cKj5gUjNW2SL54ZbqFFP2VKgYwkL_KFBzsS2.QkduICkyLS0Zs9IMHKZnrSlwwoE8VGDGocO236q5yE9LNECDTS0Y7KJGFcZjt.QyUBMIHMJfntRJpaDNudEM44idtm7OYZcwJvEdGPCCXUS25ZCQMIMRjpsw4Zv.QrjAISUMZXfpwAlci7EIOjtrlGI1ggVmRWT2pRAQSuHRnxMwJ9wk91uSLqNT0.QmQ7R0Un60iZNRbpqzKizk9VmGwbWPG2JMYqDiddQwMRLfNgYkgktUVALHUT0.QRICUOMMZnPDRQYgENV6QDyBR23jpQMHHJnlxkgkkEDOGAwIWTyY7rgSM4YXj.Q1FpYak9t6MhYWPG4YIw0k9rlKKLWP0qSYBzk91KDCk6Ry4XAQt38YjdLSJT0.QqLOT0GRAYq27YnOl2LSw36DgeU9AjdrhMTw0nBQWT8g6MlWkSGZcVRMwLRjv.QuJRjXGABlajNkVGT8QaNBRDO2YL10uEtEWGPaWT2MlAIGJGRXlrRq5qkbVGR.Qvm6EgR8QJXgiqS0oDJUSLKZnpNQ4g1jMMhGlLZLhtBaBpEcGDNK5VT214BEY.QLBStYEN8tAhkyNkrRIUcEdmVACmcO0WKikikNO6C1bWT0UXjdQq4wabADqS0.Qq0hocUMZzWIRDGnkauSjD2TT2O0hoauJRrSjQQxokdGzWGVcS05q7MQ2LZPf.QjpjdsXMZ3WGQRtyDrpMMT7YXniQRN0ZLLpWDJ__ElD5OjoRCGlkd8VAByJR0.QlQgUOkN_CBiBBSyr0xMMn1QXRhQ5RyVJDYcP8YfZFUTS0S1x0cwIZLbGAJtY.QXNZfpjAxZvENmZCDyqOUXFJIUEHWCLBTqS2VITZOoIRXLkghBzjtNNgUMJTZ.QskApwkcNhCiGWT245KEO3MRXhEAiWtkdjVGKqFPyuyosekNN2WHFLSy0jBsg.QxMRDVkBq9ikN_aXBB0Su5KrIc4MZPjoAyZ1jy9Agz7gGfJhhRywHzEMKGZnv.QAyLS22KzcSvJR?OjQQQkkdVyMrmTS0xGaEEEEZPhv0JFtEduyQBCCS2VG6wc.Qu2IEEp7oWpzi0S0QSAUQwLZPlwkY1ijqspEt5welhAxMy0EJMIjsURIs8QzM.Q0KZndBQJxkEtiIASqVT2yYRYWOLJnpOyRezjtdiOtLRrQmSQMqktcJChJNT0.QZWBQMqGxijuBKRxkt1ZEijNPSzVKxgjYeGEwIRXnyRA9gk99QGGkCSywlBki.QrKRnfCwZN1kdVaIixZRu1X7YQSKZLfFBLOtE985MhBpM24pLciENspGMXUT2.QHmLS0YSAIQRJJdtPxItmkNmZAmXsS0ohIUYWMZThLjRWxENVGXhTUT0Z7rIM.QDtsNMJGZTnSGzJpEc_lOhaWT0XrjQMKGxmdqAKZzjM_mGvIRjGCg4gzE9UGT.QONZntvggsYE9U6ah0iS2wl6UYNIRXhuUYcUkNd6AJ1aS0Z7U9gxJZPhlBaav.QoQ4gikZFqErn0O21GJMoEc26Omz6R2wlAEQMNRbnDRQUckdjhEixCS0uWCUW.QMKWT22KNQa48YlpxTLSwYbJUY2MRTfEg4kYEdGJACyaOyY4AlyjEOFeVMZjl.QktKZCkiST0YZCNo1LZbflAxgik8rlCo4UPiV6scuDltQETKZTbEwaW1EdW2Y.QZNJXjkA5wuD60JIS6Y?WGkyOG2BIcqjsrMCPJRivQl4gcjtzAIIJR3YiwEn1.QXYwVvj97IeTMJflPwBx0kdmiAiUjSw3KZgSQMZjtzG5skEM_WIoWUS2Z8VFK.QY6MikTMRnVnBhVzD08tGI8waCghET0Z1hoWS7AKJgxzOu50ZEzkt9QAhkDO0.QlJRvUmhY9gjNbEiSNRfKDQQa1kduICLHUSeO2xceyJZTVJATazE9hMEiDVT2.QlwQezEcuySxqVT24r1lWS942SE0FT0ZoCcWwIJnx2pLKvEdkhGw5FTy5rkFE.Qk8UOADV7R2XoBoexMRDbDhApkktFqShSDOu2pQgkkNcIAqHUTy4pDEMSMZbn.Qs3YRTIzRSy4oJEp28YHdj3NP045xAvkd_SlkSbS02jIIIN74dRFzxOqSoAly.Qk8V6OF0CS0YqSMSOMJnnSgAxcDcuGTu8gVlqTKTaQnSYSq1Qflgz6R05aJIK.QxQRBnEN_mABHWTm26UwmULZjjIBJhzE9lIAqJFP2oBgUxj6NOEvKZ?WmxIez.QJ2gOjQUyS22ZaEYtMRrSCg8m1kt9NCK2TP0QHBFvkdGTCCn0S0WoJcSuIRPl.QniQl1E9lOjHFOT25KkFGGEpehrhwU1kNduMpmsSipCB4gyKJHXpwhBpDKVqC.Qgw6O25AQ90kMuCHl0sOQ0ERxwDppQEZNRPltEKBxkbktKn0qR04LB4m0LZHT.QYWRoij4kdE48YnvM4FT0ZclJKMMZjlwybizEd8xCBRMPyN0Bxsjd_CFu6wKN.QMgwwikdDJCDIVT0PEBgeZ9QDfm3kS0X6RYUQso_GkFJXjQ3okcE9CREH3MP2.QiyNT04nCIGu5YjbLHMT0SWR0mULRnxHQAxujtkRCi2Ajtp4VT23JEQQOLRnb.QjdsBWzKRfXDB1izkd2WhiyJSy5LCYSuIBGTmBS1uk9rpMGUqNyZXyFxkNLZI) (by decide +kernel)
theorem p25107:∀ m:ℕ,25107 ≤ m→m<25607→Good m:=
 sound_run 500 25107 (dec `QYNZnxvBLKpksVSAILWD.Qk8U_GsJFTsZ7AMKV9QjZji5O2UHBtujospQYNR3YoQTO1ks9tQS6FT2TWKQY.Q4LjUYNIRjtzQokUDtVOED1YnRHSqS0sEJkWsHR?UGiiFnDtltI0MZPZLlB1e.QHwB9iDsDNSx6IjvPkLP24qbJ1EsFKAi3UTuXrBUQTKRnnxw5BtkNDVEjzSTy.QXMRDTIBtizkMG6Yn0NPcyUI4ekLF6Ahm8S04jBcYRKRjnFQaZxjNsMUUMxOX.QWkBsavLRnnERo0okd9QCiBzN0VE4BjkMueACDOT0ujhUq38YjpHkkSw3akYg.QFiSi1EstCTBBBN2W6bA1k9lGXGoVT0MjAYeR5IPNiARPy0Hy8gEpl_KMYUT0.QEJRzSoQItmjpldwZNZjrOghFrE99lAiUjOqzHyJvkdNqGGmVT0v1pIgRKRnT.QEtktKpm7R0ZsEIQy8YXdjD8SwXJKsqZ9QnpB08S0ZbZMYNIZbpFSgM1D9rIE.Q43AcWvpY8CqFZftxGRtmE9jlKCyCTmXJcoav6AnxykqR2tjZYWOMRjpSjo4s.QJo0SyToDwi2LZ7akRJtkD7MhKsMRDbDxKWxEmcdCMXsOqNTwZvkdmOHDEtS0.QUFZEe3MBnToRJe1ktV6IHUCS25pkRizLJbpx2iazk8tpAl0qN2STARzkbVSC.QQmiRzDdVCHsGRftOAR90kNGiAG3LS0XZDEKo3A3WDxAOMxUgggk91hCIHUT0.QoTiOw5bRBrEd_aVHX0OuTlJskkddKFjyEPaxEQwwkMbRAvZNT2TYBIIIJZnx.Qk9NZGFXET05XqYUMKRHZEQiNrkt9RCBxJR0XpK0m0MRftCwxezjI8JEI2YfV.QhXcS23q8EORLJjvGy6NvEb_KLlFbS2SzAMOu3IjbMhiR0UVCcUWMJbfOBh9i.Qk91EAqY9SwYLdYUVMJfVDgZ9mE99RGmGFP2XIQtcE9UmMNpVTu4bAEKQ8Yjt.QZNZ?WowRteEsjlEhiLSs1FKIWsHRXPBgYAjkd2RAhRTT0ZqjwgTKhZLCA5Jz.QD9CZEkMZLJCQg9mkdGXlnkjS0mSAEc0KRvQlQ5Brjd_WMN3QbrrgwR02GKUo.QD50FEoL5anSh4gsEbjMABRKPqOGhUkDaNAQPKRntwgocWjdGDIOIRLfDQwIp.QRXBQKqMBjhKhoFpEd8hGBlNT244AIGN3Q5aqwDO0M0wQxENWZEBSWP2Qn6oi.QTLZvMlA5Q1ENWKCpHUSwwmCsa17YXVpBFT2Z7iYQrHRDRiAp9uEMF6EL7FT2.Q5blGEoGRzEBQqRrkd__WETUOcy4hgUkqUZGjyqNaRGo9sEtDZIhyqSwxnjYk.QXNhapEgwczD9U_GlHZjhmSJxaEN_iCEUST0TJisc1LZ?QHzgscEbrQAJGUTq.QSVBQYy6wiZjl7R0T0p4mU7QjbIHMT0NVBQcPLRbrwxRxsEdDNAIINT2XDRMt.Q4MZ7WFBaxskTlhAhEETsZcqMIQMZfpyDSBlkdG7ADokOQ3KhkgEt1QGhx5S2.Qz7AnGgXVT01VAMIm8QLjE0TOGYIp8kEJWGDp48O2WZiwaEd8pQE0iR0PX6Er.QBxpS0vlqYQJFJHXGQKOzkdWRAF5FTiQiAgiSLRXnmhggikNaIAhkKS23KFOK.QVYTcWMKZftngDGtksCRELYcS0VUR8m48YjPiqVT0LVJ4qZNRnVIQJ9mkNGSC.QIjqaxEsVaKHocS23GBIM38IiMB1LPgT0JtyjtrBUPLZfbJiFn1EtEeGG4NT2.Q1LZHfIQ7VxEdjpQBFbS056MFYv4Q3YLYWT05qawkz6QrKEUaS2QjAkWNMphn.Ql0NT2XIbNeR6gZpvQiV0Z7EeGqlbS2YyIQUtHZnx3Ry9gEN_WfiRZR20jIsc.QE9NVII1zS002ZIQMHZjtER4oaEdjdGGkkOWYKQk1D91uKJHRTlMwJpgkM2ST.QqxDKrk9UKAm1LT04rLcSLMRnKkQgYwjdkZSULR7YHQh1eDxVCMqJZXpoywcQ.QpJtOw1kJUikd21CB1NPmUUZ0yEdtVCnmTO0UY68gkNyQCTKOT0UkIMUwLR?Y.QDmkEGTLZntSxyBxEtrtCsqFP2P2KMUkduOTqlTSeZc9MWyLZ3QBQItwktMCF.QvSAxg06QLfqlsO22KbNvD6U2avIBblQ3yJzk81STk4NT25K1lUwKRTjwQw8o.Q3Mx_WDhAexD7V_Uy7Q7aBm7SyZJMVQpGZjnw2KOzE99tChRaR2NkhEImTZfr.QDduCvY9wNRkRFT2PmKVMo0QePmTDSyPlJEELGZjhMSxcYEdmWGs2FT0DRAEo.QVLZnnHQwkwkd_2UkmVT01HTQkUNZfTDgwgokdl_KunUT0WFRIGoHZbICg5ss.Qkd0lQp1LTsznIMOM3YKfLkVT25bFtYQKRjTIDSZzjtDNCw7o2WoIFTcUVKgo.QEK2lKsHMSqWXDNrZNZnRjwAdzCLb00ELF_aCTqNiuD4cxEtFREhFsOiQzINr.QpD9S2ojREOLGBljtxI9ykM_SniiJT2r0QQQp6QbJAmrS02IbdSqHZnnGQwge.QN3TP0OVCOxE9pMEkCKP20GLkyDtVAURLR7UJ0Zxuk9EiAljKTcYGRMQv5Alj.QjZF2GEEBfhPQQQsktF2KlkSS0rEJsk48YadAHsS2ZWCEmUNRjvMRB9gkTdKC.QkR4Yzjd_2GGERXhrUi1eE9l6AkSSO2wFBlUEtFZIizKT0RIL5ewJZ7IDQp5u.QE3UT2wnSoYu5QPJDWMTwpzAMaT6Q?KhTMT0vlKIm2LZfTnAz9ukN2KbL27Oa.QEtF6GiDKNuZ8zo0kNlMCBSSTu0ESIiTMRLfsVz9sj99lQNJxuQEB5JvENuyO.QGRwgwE9yMAoEzN2sCxi1ENblMFocS04K1si17YjtUWcS03VKkYPIJnpNwIpg.QEdzEABoNT24qkZSMIRHRGwp9qkdlCHFFMT0ZclZgY9wRZH1iS25yIQMILRnt.Q26pezk7dOEh2sOk25YBzktUVGih5QgXmC8iVLR3WmQokij9M_OyJJLjOmq5u.QzS44eEsEFAMaNT0RorhUL3A1OkQaS0Xlh0e27QbTHkyRyVaBIMI74kQlJ1Oy.QjVWTwX7TRKYNRjr0QIpqjokASOIRjnGSp5ejqFeuZNZjt0Yw9oE91KCqn9Oq.Q4baMo18wxWECLS2VaCMULNBHftRCSzkN_6QBT7R2Z81GMNNRblIArJrkduOV.QoiAdxEt9dKGkDS2UDJ0exMR?WkQxoWDM2pgS74aVnl8S0w3hIUt4YjrrT7Sy.QS6YdrrTWP2xnROpEtCVCmIOT2wHjUYwK5YTohTOzkrtEArXsS2UHBQMJLJHb.QjMWGlz8QnnOLWT0nhAUawKx1MlRYQykN2_KEINPo1YREnkd01WmVjSMw3Z8i.QVFCUSxKZTJDQgkoj3ENgRJRjXDQgsmDdlpGG7YaHCSZR2vkIcQMLRntTCa1s.QwQAtyDbmGDJH5GftRQQMEN0ZEtbWPwQW5QrEsEdEKocO2Slwc1kdGPhq1jS0.QBFDOyVSA1iDLGNERKRbVFgZ5ojtrFKNIxOZLhyNxEL2WRDIFT2XorlWsG5iv.QURAEWs2YnXoSMT054JUMQJZHTDxBn1E9VlCOYsS05lIIGkCZfKkQ4RtEt8ZC.QYqiIKv6YnlLUiR0ZczEi17IVPho9O21pMYvkbeKVEWUO2ZpoYOk80VCDiUT0.QB6NT0y4rsmZNZjfrU6RtEH81ErGkO2WaL4gE9sQADkyOex3ZAtkd22OFTDTY.QZNRzUCwocUkN_CRFkSS0SHZEII3QBdEYUS2ZZbNgSMBmtvjYQMjN7ECQ9gBX.QQHjweV7oadpz6S2ZpiEn2LRXlnCZBpE7rpGiCKRmXVAEKXNRPhISaxeD9dys.QD3EBMKHRfrPXh9ikdllCBRBNK0kpFpD8kMCNNZnxLQBezjbUZKo4QXdsAxSy) (by decide +kernel)
theorem p25607:∀ m:ℕ,25607 ≤ m→m<26107→Good m:=
 sound_run 500 25607 (dec `QjSyR0zXBcu4MJDPGSItm.QphAgWOMZLbMzBKtktrNAvIOP2VF4d1kdWGDqlTS2ZctlWVMBnhNyZSxk8ViA.Q0HJEcY9QXjBi8Oqy1ZQgE9M6UCShN0YbykwEdWVCHkVPmQWwcxENW_SjmrSs.QnK5NhPjItYEtN_WCFMSyUpKcSPJxlfLyKm1kduaEiicS2uFiMK18YfZhjiS2.QuqQTfSLJnVIQQcSkNshEhB5M2T5YowkNmpAqXsOoynClkEd0dCD0KSyZ89NM.QHSZR2zXjcUsLZHhukcSrkcmlAhSiS0xHThkXMJSjJhh1kE9EyUh4VT0YbdKW.QMKRLVEwItcE9txCDETSw4bbpWM4AfnIxoMw57wUxktsRCCDCS231BcsZ9QHh.Q4XZYauMpepzBaBjEN6UEClLS2xRAkiz7IDdmRBNkT5zJpk9dmOCGUTyMVSEK.QTKZjvTSxsYktZICHUzR21jAMYyJZfrTHxokDtFKKPNRrIiQQkmkbluClUVT0.Qj9KdSP5AjlDDMS0zDBoa0MRXjrwpRrEMUZAiWEToSn6MStIJjXJgokUjc8pW.Q2TJ5mEN_uEDVsOwXXSFnEc_yEEkiSy4ZjYOoMJjt0GzNrjW9hWuLZbjrASBn.QX7SMWR6QXhJW9S0ZYBESqFRTLDASxsDCZISq5IXhsh0O2XG4oejdeiQSMZjv.QDN26IPKJLfMhRxgEN_WPHkiV2yWqAEGk7R2RRAIImKZXdjAi1okttSfmjsSu.Qj3lJMQNhitVz4JxkNUdGhhaR0OVZYQt6Iapv1kS0YDRMrW8wNRFDSNwWJhWz.QiQISzEdGbNnFWT2v2JQUL6YjToD6OkU4bQmEdeGFBhNTy5bZEeQJxertwAOp.QELZzUHiTSrkNlRCCE7R23aAYSWNZfhuVUOvDFLZKy8Qjvzg0S03ZMRiXMRXG.Qvxwcakd2lGt3kS2vjA8wZNZnrSnam1kMd_cH1CS0ZrjROrMRnVERJFzjJ9ME.QEGZ7QGSBlyktN_crm7Ry3YjpiTMRbpGwgYukYepAJmUP0wA4QzDNjMGYNZXl.QPUBcQK8oYfgl8KuOgSX0TprASwokSy468lauHRXbKBZ1cE991IJXWTyVacEE.Q4XiOuU3JtuEtFNAt48SyHRAIiULRTnlRa1mjG0Ie0MBVlxAMSrkdEGADTMT2.QhjqNq1HYgakLLJAmzCS0MVKkWNIJjhLxoJvEd1xMJ16R04WqInY94OlsIOL2.Qz4ZUM06YXjrVjOqX7RQmDYdAaz6QlFAhDSy5mZQUr2Q7aniUPKuRQcQkNDJA.Qw0QEWv4YLNiSqS22qLFGrHZjru0kW1DM8JIMNJbrzHiW1DV2OaR5wZbEXVT2.QrUwoWjblqUWtYPNyJZXptwYF1EdlmCn2VT05EJ0sXMBHTkRQ5mEZNGACGUT0.QGgQdxEdWKCB16S230BIIOJZbpzzJBnl9lyQFosizEMsxAF2LS0YKLFMLMRXn.QO6oKXlGEP0LkxBvkdFSAkDSR2ZqLcSUMRnNigwgUkKWCPpmbS0WoDQSLMJnv.QiQQY1Ed9dGG1DOg1G4JxkNsRAkziR2Zb9FSrGRftVzBavEtMZKlFLSy55BMU.QEd2uAr6FPw3GIYOENttGjlDT2RXAMMVMZnvEwwczkcmZADT7S0LUJYq4MRnL.QHgoApEduyAJFtOsSII5oEtpQABzJRw3jAIM4MZLhPwJ1ij7zJENLhlZEwIO1.Q4pbFGHJRjEBg4smkc0xQmkDT0PWAIcTNZPhvGCKxk9bpAmTzR2XrbYm0KRPl.QjApskkd2_GmlNPuRGY1sEdMJAR5kS03ZbRQN6QfRkgBR2rECIIM3InjqwRTy.Ql1TT2y0IIGH3IZZCCrR04bSoYN8YSZhLOT01ZrgUR7AtQmDDS2xjIgUTMZnt.Qsx6BpEtcJABzJR2xiAEIoJZntv04wkEs9UCIVWTMuGKsgVMRbrJRcWxEdueC.Q3IMYOx8w8SnIFPYZGigqEMN2Cr4sO25CQxejcbECp3QlrCz6S0MEBUOpHJfh.QuWggWkd_OfIYUS0tkIIIoH5mOiAxR1ENFZGOINLK3UCT2X5IMaU9ITNiV0Sy.QhT7OgWEIsgjNkZKtMRjvIRYUaE9NGAlEcS00ZZEIXNRft0WpBjjddqWPKZnf.Q4GToeyKRnrkQQkUkNN_WEUaR2sTRIGxMZnnPGrJvEdONCJnFT046UsaT6YUj.QPF5Uxks0tIHFLS0ZqREGMKRftvjYR1jdUVGt7IaIjV0S24oLIiZ9QTTj3MTy.QVnRF1jdCNcv6YbdAnFL0X5ET0xzAcmWNRjtVKRSzENepMhTKS2zkI4eyJZjn.QE9iIAhBMSy34SoWwJZTjwRzJzDtsJGEKZnvzRyRxEd2Gho1NTu5pDMWNLRft.QIU8S0ZIBUQzLxanQVpJrE9jtCqmUT05VKQYPNZDfKRgEnkd01GqWNPgyEqYs.QDtTdEMLZ7IiwR5ekN2JCN5FTK5kAQKMNxetRQpNxEdFyAsG9S0526ogZ9Ynv.QUNRfpmg5w0Ed2WABxgMYXTAO1j9TZEM8YXNBJtOwNGJIaDstKEGLRbjFABxa.Qm7YXdskyN2YYLYQD9QEIGEJ?IBwRFvEdN_CBlUT01ISkaO6QKNFh5Q22YCYU.QEk9S01FBEGlJJzUoApoWkNuGfFDaR2SISESLMpShLF5sakb8pAGkDS0wVRII.Qkt0hCBzJR24bzMO074GZBFzN0UWSQSE9pMCE3bS0SVAEk2LZPlRSZ1kEd9UC.QVMBbnvFZS1ENWCLqlbS2JiAIIQNRbrSx4gqEJ2aKEnVT0Y7sQOYNR3OFxR5g.QQ3AUUQJZbpw1hizEtdlKypVTwWaTVMIHZjvSUShzjN_AMWNZnx3yYS1jqlAa.QB3NT0riIgYWNZvSEABpckdmGABkyRm5kIEKL9QhZrBqR0R3ZYOK4oijNmMT2.QX8Ynnji5S24bj9o4MRLdGxwcxENbIADoVTwzGJQYuIZDZBAS1mjD2pQw4AbT.QCgQRtDsMAELJRjhFQgBvkNGZGDSJSY4bdSeULRfrzQQc0EtFiAvbWTaZsMYm.Qjd9REjDZnvwxJ10k88hGiDTSu4rFMu4MRbpzBa5ukdjZAkkiRwYqr9gRJJ3K.QmJJzQHiyBzDNMAcZNZHfnQz9mk9jMCwqVX25rtmMNJFT0KER4s4MBfjrAx4g.Qq6FP00GQooD6MFGHEZjtTYqRvjcbAEWNRTHBQwQxjtEOau8QbdjBpQyYFSEK.QvIZ?aJz5JpD8NRUUNRzEBQoaxE9DJAFTDO2xk4UxkNGqIqY9SqV4yooY9QHd.QPdZnt0njFvZ9ITlnEMS0WqSUcZ9YHdripS03IRka48ILZoysOwXIKczjdmZQ.QjstScw4Qjvh40S2VoAcWsJRDZqgZ9kE9yQCqFMT00pAUQNMZjluz6NxjiV6K.QvEZIYR9Ybhj2NPgXHiNrkrkhIFz5R0Z7EFKPNZHRiQgkyjYclgxMBRfLjJtY.QP7oeJjH0Osqjo8qENmICCzNPSojJcgDcNCHlEBjJDR5QxjKktQz84xWjBaS2.QYoRFpj8dEG0MBTlRCr5gkdOuCnbWT24bNgUOKJ3MkRg4sEN0ZCiUTS25Zhka.QpGJXpEAiJnkN7EAl38S25LZUYtJhepuWggWk81QCjYNP0wnoMvkNsQAlW8Oy.QEg4Qzkd2REByJTq36UtgRKRjrOErZzjrLZm1MZXGCwo8yEt9YAlo8S034LcQ.Q4akQYxMRjtzyDS1ElVdAl1VT23GSMURJZTfBQaSrEt1xAlTUT0YpJkm1LJnd.QYzQQcR7QjfKzbS0zoLhgx5YXNjSzR0y2Bga17wcrig6R0NVRwav4A?YIixS2.Q3kRsiksVlCjJNT2sRAIGGFZPlGAa9mjnrMGE4geZB1KSgLlRIi08ouKBFUT0.QkLklKLYMT2wzQQMpFZbXKAMexEtVGblkLX0YJUACo0jOKKzoBzktF6EKWUOY) (by decide +kernel)
theorem p26107:∀ m:ℕ,26107 ≤ m→m<26607→Good m:=
 sound_run 500 26107 (dec `QDY2iCCMRPfLADOtEt1QAnmcOoZoRMUkcWVANZNT2Z8FKORMBLViQQUM.QVHDKxk9bJAD5NP2P2YWtkNWuMLaNT2WqTco3MRfry3hdzErlIAGXMPkZWhNv.Qy5QOhk4FX03nLVK2LWTYznaUUMLJHTCQYUwDZ_QOPIhmllxwUvkqrQCMoMPu.Q2I7In0LZjt0VxwgjNsEgXNZnQFApkujN8JCDCZXhogwkWENtdAFjaR0YJUog.QZ8NdS17gUdkmsSiZbDYOPIRLjriZFtDcVmMHHRbnKSYkaD8zpMq4QmnLWUS2.QsUJEEG0AWfowoO25nLQxjM2FOJ6YDHBJOT2WphIaULZvMCA5gSEtCRABTrS0.QKJJnvs1wgkDd_WGKLRTnvRKOvEdURCh4UT0YojBr3MBOjCgooqk8M_WJlcSy.QktVVEr3sS2WWKQSMHZPjGhYgSkN1pSBTLK2YT8S25aEKUOJRLPiQiazDqTNO.QPKBXpxQwRrE9F6CGJNT0U57oYPKRbdBgo8qkNOCbScWT23ajhgZNZjt1jBOz.QDWTJGL2YfVDijOyWHQAlEt0pEN3LT02YCIeXNpGTFhJFzEdmqAIJ1Sy2zAkU.QjbbIaXNRntUmAtYj1LhWTLZbhMxzezDb2ygx7YXNiqFT257MSMKLZPTmAhJp.QIiAWvDdW6MUM5ZZIxgm1EbLZGEjkOyVzgBvE9MNAiCWT0Wq8FazKRjnSHxl1.Q14IIeQ9YfnGCqOyrTgF1iXZwmkdG7MiyxR2PyQYOKIRzIDB6FxEdyIAIl8OS.Qrl9OoR4SkyENeCDlX0S2Zc1NrYNRfbHwZNrkdGfFIIFTyy4AIMo74UnET0S2.QsGJTLkArizE8kpClTKSwYHDdSxMRDVCwxFrD49NCD0QjnhDKS0ZlIscW8Qel.Qn2YXfuXWT2R0IESq2QbTEU0OWYLSo0kYOCXPo9S2TZhESt4wiNhErR05pDoW.Qj3rVED0AnnyzSPO3aAVzE91lAmErR2Yba4gTKZnrsVQ1qktMCfj0iR25LSQM.QYJ0oiSMRnvSgiFvjKkpCq4wWlkB9OuYlYFzEXGqMlmNTy57zNQMJheTkxqiz.QiV0SuMVSoaW8AbjnQVTy2KREew5QmvWG9S04iA0gxKRjrtT6B1E9deCiGVT0.QjNmaSSMZ?WDRYBljtNKII6YPbGGcKkYIaO2WJyciDtbhauLZHPFg6RtEMF6Y.QHHWPqRY7gqj5UCYV7QbZkz6Oi4YI4iDdGaS2LZjvrgi1qk9rpCrn8O0WBQsy.QDNOiENKR3WpASBvD9MCEnHRjlv1TStkGNeKwoMTwYaC8gzK5mtOhiBzkYOZK.QoGJTfrhCKrEd2eABj6RwRIykUNKR3WmAbS1EdNyOrWUS05lBog3MhhtSVaBp.QPN52SmgoYYEd1tMI5sS0uTA0cQKRLjqTLexEstSbjEDX0SYzIEFkaR0547EI.Q47DJa48AHNFS0Sw0YTsk3MZDfKBLSxEN8QChhVPsy4bwiEN9tQN5sSu1ZAga.Qlgi5mDSkVIq6YLdgB7S2V4LkcQJZHRlwq5qjtl_KUMZLdtwKO1k9DdKijaR2.QFg4EzktjFAqV9O2SExNrjNWmMKIZfjNgggUjdUhIwJZTbrSgcQjtCNSsKZDf.QUNZXnuFS1ikNG_UF1aO24ITVvkNulEK2bO0rDp4ukd1dGmFET2UJTFKtHZbh.QYrk0cQ7IHdnVLT2XqEQcX9oilLFDT24bR4gSLZnrqABSxkttZCq5VT2W4Isi.QYqhMUNqQmbK3weMlQLPW5LpciEWGPJEWsS2VIDhqZNZjvPUQW1kdGLRlI9S2.Q184cZhoETyYaLYStIBHbpDRJnEtpICr2DTkZ8VMSQJpmbMlDexkd2WdtoUT0.QD8SJS1MRLfowg0mkduGZrnNPyNWis0Dt6MInIJnpIApkqkNmCRQaFTuMRAEn.QTNZjv2noJvkNWCZw4VT24rkZaUNZnvVFJOzkdGftIXsS21ZrMrXNBflIx4Np.Q0KZfnKgTS1jNe6s3MZPjvySSxkNF6YpJtOyVRQEvjyhMcQ9oyQkXkS24708k.QuIZntGhgQtDNmAM17YXjiqVT2X4LcaP7wabjgINsU5hwkkd_SBkE8S2XoREn.QBxJN2YYgi1jN_YUL6YXjgS0S2LFCkau74ZpQBLO2YTZV1k99ZChRVT24rBMa.Q4JSMYvLZHZCgQ5sk9dyWGH0S2K0pIGGLZLZKRJ1ujdsMIOJZfNBQAxekdGLA.QDtjlQJ4AHRnyDOKXbJ9yktVJABiqO2vGgksE9TlKKJ1Ou2nJFtkN0MApWsSw.Q3aLQUE9t2CP6FTQOmawaxJxGfMwrexkZ__cGFrN0SIJFzEdNKAKJtOMM0ooy.QEclaKlT6S04SAgYuMRLhPRyBpksV_SMncS036UOINKRbjFQYgaEtddMq1LOq.QOGh8mEcmCTDDUT0W5SEczKRHZnRQBjDbjRKsHRLLCQQUakjzIAFVFPwZMoUz.QEKZbnJgZW1kd2SNqmMPy03IomEdGPRO48SkYLlFMpIBhhJRJVzkbGvCh2rOk.QQ8I6aFjTPMNBQsskNGeEBBJR2Z4Iws3MZjtEQosejNeKQUMZnvngQ5mjMtlC.QVmAQaR6QPZr38S0YbLIMrHJvSIDMOxj10ROtLZbRGyIpikNuEAjVcSo1VKwc.Q0FC0k2LRHbGSo90js01Ek3YySmB6OaRWKYqk895Gh0aOqMyQ1wEttEAGcWTy.QYNJXXpDaSvkYjtQkCyNUXUIAvEtrxIp1bSq4bDcWZNJnXJCyJpEtslAo1TS0.QkdeeAn2DPstViRvktdVChRCO2xHjgYjNdFQyLZ?aIQS10kd2WnixBR2xV6gk.QFgg9qD99xMHMxmpCAxc1kc_arkm0OsX1wkukq1xWE1KSyVJZgWPJZjVlhgMp.QE99tACnVTu23KpWvJZSZqgocgETeCTMqFT0UJTNrZNRbnyTZBpDbuqOsHRnT.Q5bUJ1j9USYuLZTnRQLKtkNm_IBzRR25Vhsay6AihtT9S24Z8Jr3MRnvygo9g.QI1ETqQTJcavIBjbmwgk0jzrQCm6w2OgE0SytiIgWNLZXfCwBtmktrhIlDSNs.Qk91WLEYFT0MDREWQKRDbEBRBlE99lCEVrS05YTMOI3olTBIOPuYnJRrEc_2W.QDQQ0kjt7QWNHZnLDRY8oj9dmOrIZXRlQS1gktFiChSDS2T5AoauLZnNlBji1.QtHRTlmQYUSEMONEDSzNgZoCSxDHeuYNNRblMFKtsE9SNCqm8S0Q0IYSQNRDX.Q5n7cQJFZTZDRgU0kduuMEDSR2YbTJStIZnxnSZazkdmKVwJtKcoRoQ00H7kY.QvIRfjPgg1eE9EmEI3ETyWEBMk08omVGT8S0s1IMWsGZjpPwgU0ktEyUkkKT2.QrCJxckdVGFqFDS2XLtNcRKZjt0yaizEytOTDHUT0xhIIIm14mnEUCTs5ZE2c.QE1LPm1HpazDNsICCCJXhP1JteEt6MCkiSTuZ8CEEMMZXfqRTSrjrTJIFMZDZ.QGKZLLEAqazktd_CKmcSm3zIYWO4YCXqQKOown6JnDddWGtIhhlDAxgqkc2KX.QEd_WTiRDT05jAMWzKRnxxQiizEdO_GimkOa5FQQYkNlNAFT1O2xSg8mjMNCG.QCQxcajdMhaV7YjrTUaS2w3K1kTMZnv1FDKxkMspMsZVT0ZoIwgXNJnjPWgUi.QlkKT0YYbci17InHiQSTS35CcWsHRfVJBB1ojkEuEs2Qnxln0S2YYAQWPMZPT.QYrTUMnGZzMDRx0iEtKFALG8O2WjAGxkdVqAFoUT0xEagcTNpVpSYohzkc_OR.QjDiN0RH5QtErNuIuJtSy5LtEaw7IjPlgbS04bddQwKRfhv14geEadaCqoET2.QEd8JCj06R0uUJ8qWNR7YrQ5gSktMqIl0bOUyTYU0D9cdI2MZPXHwZWzkLV_K) (by decide +kernel)
theorem p26607:∀ m:ℕ,26607 ≤ m→m<27107→Good m:=
 sound_run 500 26607 (dec `QDN2QqW8QDZAYcS0LFyYWt5YftSjaS2UjIMKvLJjrUWYUaEduICFaWPmxERMt.QDiqSwwWSEIoEZnlvwsizkduOLI58S04nJQKH3YaXhR7S25aM1iYNxqOFAK1k.QR9AfhPSZN2RDgwuENOWIj0TT0LVKAl1MRTRExiRtkNOqCGUqR2WaAEGL9oYl.Qq1DT0WZsogTNJLdJyQtekcGaEG1VT2uDZEkYNRjt0QiNzErleEjF7SsvRAMM.QyoAQMtIRfZFgBOtkdLdEmFWTy4njEGmFRnRDwwcuDWtlMsHZnvQQBn1k9qEA.QRlp8kjdVuWMIRajnwil1kcFmKokSS0UZCEQL4ASdGBJP23lJIYEtN_aFVMTw.QEdtlABUiSyZLlUOsIRnxTkaxskN_5AoX9S2SYSYaxMRfhBAiBjkM_WpJ48OY.QqoMTwZ8Mye1LZ7aKhBOpkttpSxZ1O0YJKBjEN8EAjFMS2T4rBrXNZ?OmQDG1.QkdGbLCDcO0PlJFrEtFiIFY8Oc4bC1sktFyEuokS2xWBYOpFxafNw4sYkXdVI.QyMJjlMgh9qE9UGPHUqN2RmJBxkdEFAkiqSevECQMoURzWoTo8iSNpSGiApks.QOKZXjPjQm1ktMZIhBRR05XyUYw5QflwiSPq0HLUeioCFgk9zlEBRpR0XqkZg.QIJJnx2oR50EdmIAhByNy2HxNpktF6GO4ET2y4IEIL2QbrxwgOmZ6UUija2EO.QyKRzMCQgkoEXG7AI1rO2xzQxmDCiMOw7QXTAVFT05ZhEEH6IyWnZWT2xnJII.Qs0xocSMR?cmQJdzksdKLjyRR0q0AYQp241MDWbO2zBYNrEd2WVMqVTuITZse.QyLxirqCStYk9FyWhqNT23RAEEQJRzWqU50sD2cZEpJBPlRyy9mEsl6ADHsS2.QRJRLhKDpcuE9tCFEDTW25blGD2LOT2W6EVaTMZnvHggsqE91IAk0DSsPUAcQ.QKBp0mk9rpCK4FT242SEEH7A9SgA8SyTFB8iyJR?YERCGrktlWCII1S2TJc4e.Qr3wVpoSCT0PmAwgR9o2KAz0S22EBUUPLZzWqhxJrj7UdQ1bRbnOFYBjyKRjp.QhUNPwWTIa1kMmiOq1kOU56RoaD90xeQ6QXTgALS25H7wo28YZdiwhSyxnKUU.QghKOrEdGbHBVkSU2mBESRNZXnnw4AlktyMCkiBTyY6UEQJNxWbCgINzENOKC.QlzTS25rVRKS6IWpqQLTmYL9oWS94EfoQMT247UOUO6YHdrCSN04Ewc0la_Wn.QpQgUWkdGffFDUS2WHBIGFLZ?UEwBlYk7N6QKn0S0UpKIKnERTZrDZ5gk9U2M.QG8ImZrSNX0oCZAULWbSS1XTVMIIZXjtRxksjqLJMH7QbTDFTTq3ZCQe0MJzW.QK3bSsqjIEUXNRLdmwZ9ikqt2Kp1MTqyjREa4MZnpTwi9kkdeKRKn0S0Xr0FK.QXCIMWkttJAoHcS2Y2iIGkSRjjv0pgUO7APHCjjS0MTBMgzMRjprhgUUkMZIA.QhzFT05p0de2MBnvTQoYqkNuKLmjKOOIjI00D9FSSMIJnv2CZBxENNyCMnFPq.Qv6Y3SAkLSy3ZEcWRLR?YKAzBzEdmRGCyVT2V4i4ex5YDZphRNUrjAJnE9E6A.Q4blaWz8YbrqR5Q2GSAAjTKRTJDRQQOE8kpAp2kO0ZcIE1kN2CBGG9S2IzAgS.QBziO0ulZJzjnUFEjMZvIBgw80ktbNCjzLSs56TceZNRnxQRQQsEIdWCihUT2.Q4rZIKnF5KbDAJpkEa8pEsmDS21JkgcPIZ7WJUQMOjWMNMQMR3IBwYNrE9CVG.Qz4rQQTMRbpx2iRtj8dKLyMppODgLW1DNmOMpGRTnvga5ejMOJEp8YNlrBzS0.QToz4eR7YTTjgrOs0nhUxjWVeMULRTnKzpJtjIuSJMI5CbjgA5wkdMhEklTT2.QE9d6EBDSP24IrFnk9UiOhFcS05LEMQJKRffBQBm1E9EiMkzqV247cNcQKOT2.Q1MRXjsFSFtktVGdL2LS236BEGmFZjnyAiV1E9daColMTy1Z8JQQNRjhPFzBl.QENVWEjaWTyQRAgULKRHRFx4JpktVCBix6SuuGK8k3swWpQ9YmdM3LSuNkIIo.Q1MR?QmC6FnEduGHHY1W24rdGHH2rS2y4JMgWNZ3QkRQkmkdmtGEjiNo2CYBv.QCA6N1EdkIApm7R0UJsJKnFBSVExY1uk9tKLq2TO22TwFrENlpMhSyR03KCYa.QC1VP01Uxsmk8jpEmEcS0TJJUa1Lx_alQxkgkN_6KlUVP2ZKaQkj9LAWvMR7Q.QnkCO2Z7IW1k491SNn0SyQWCFK18AGZnjySy4JCwkULZLdMRrezj6NJCC2gWh.Qz7YffCi5O2ZsssoEdGPLjCCO0Rn4wgkckRACo8SmwUhUa1MZnlrg5R1kN0VE.QGyZFvkd6UAihRS0TobIGGGRflHDMOrE916AEWEPUZ67EpkcG7EKHWT2TpSca.QV7YnnGDKR24YDIUMKJDXGg4sYEd_qEE3TPaRGCtaEdOOAKosS2XJU5k2MZTf.QNHZzGBQ4BvEcE6AD18S02SAEEnVR3QlAogi1LBXLkx4g1E9FqEt40S21JL0g.QGBpkUk8jVAMncSu1UAEe2M5VjsB5kikstCLsHUT0LFaEGH046KgW1S2TpTUQ.QENWuQsXsS0XHJISPLBjhOR4EtDdbEKwM54KEhwoekdu_QwJOT24KsJGKIZ3Y.QkNmGJHEzN00hYBnk8leKTKWPkxHpFxDENCDnJZnt0ZZm1DC7EQ1MZzKDgRxk.QkdG3SjDzR05ILUQPJBjjKwZBjkpVdEDTbOMsEqRxDYqEeS9AXXkgaN257Q10.QGQ4wwEdkIABEUT05oygoXMR7SEQxkUE8SZKmDrR0ZccMMI6YKXghaN25ZUoo.QN4QiFhg7N0R3SQ0E91CFjbWT0TnRcm4MZftO1COvktUNEJFrS2SoiQOvKRnP.QGGBTbMDStYDFOhUPJRnrTJSavkbFyCmZWT20YLkWN6wmZrTqN0UJUQrDIzUG.QBwgYvCVVhSkZmOCCGUTyYXrIMI5wknoykO2VCAR1jM_qexLR3YIDSFzDN2QI.QWZEQmVNZbr0TjWxkdGqKqlTS25DJIOJIZThKwAVvEt8pMrm7R0MUAYQMKhCb.QWMZTdBA7JrkttiAiE1O2sTo4wENeVETLWT03aDgULMRTdFg5l1kc2CXoHsS0.Q4oDIIvJZjKEx4FpD88RWYNRXhHgJNtEsE6StocOm2KrkgEddGBEjKS25bFsY.QHaFT0zEZscPKRfEBQQtwEd8MCk0FTyZITsYuKRzOEA5FrjbGTIP6QPbJhJS2.QDsVECNNRDPGQzFlkst6Eh0bS0447gkUNZfbqxQJpjNllCiGZnlFQYQYEN2IC.QjiZR2yYbtYWNZTjBQZBjk91UCEkUT2VJLZQPKRPVCQJpsD7zpQpKRnplhoYg.QRFQomkMUlKuIFT01Z7UgSNRPjHQw4gEtLRChCUSsZLNNvZNRfrMRa1mkrsxW.QyMxitwVje1ENUREoUbS0z3BQauHpmv1HLKnkNuOdq2DT2Z3pYUO9YfVjBUOy.QHioFzE97QAQJ1S2UlZse38YDXFF8SqW5BomVLZbPEhoIzkcmKVBXsS05ZDoi.QrjREG3MZbVjAJKxkcuZAG3zOi1YaRtE8xUGLmkW0XZMVQLoETa5Ly0cSLRPh.QEcWGHBSTOa2qRY1F991GC0DStkL91KmDyR2ZcBEnXMZntQQJtyktVNACWMT2.Q1mSSvk911AsGMT2s0BEYzMZHVBQ5kYkd_NCkocSwQEZIK27I?crj6Nux2Joo.QEAai1DH8BSv8QjjjTiRW26qEnWNRndIyogejJNBU3MhihLlI1mksVOAvIFPs.QsKZOfIQq5kEKehAFzqR0YqS4m0KRHboh6m1DLUdOo2Yfbl2NT243BIKqFZvQ.QkN_KAE0CO2TJrYYjzrAEEFZXLjggwsF9VuQigYk1EM0pMHUqOsR4zosD2KhQ) (by decide +kernel)
theorem p27107:∀ m:ℕ,27107 ≤ m→m<27607→Good m:=
 sound_run 500 27107 (dec `Q4M.QtVQMWltFVIgg4sqEc_1AnmFPUshQxwEttqAEl7R0MTAwaQ7YnjjFrRo3YaYg.QktTRAmzqS02IUEMqVZjtVnZ0exJhanPxiBrDd_REuMZbjQT4guDNbNEMIRTl.QB08SyUFZQQU9whdn08S222QIIHERjvNgBtmkNWZIJYWT0VFaocvI5WpyXa5o.QWMRnx3pwk0EdG?Ch1jS2pDBMiWMRjvQkI1kjsV6eS6wmrPBxRqwHTZSO4guM.Qjc8EuYNRvKkg4oyjNkhSRKJet0z44wjUVdKmIZvSlBxccFMiMEhzLWtj71ao.QIR5S0NGBQKmDZnlLTogmksrlAok7R0ZsdEMT9IlrlWVT0znKIYQMZbVDgiFz.QSKRbrNUyJpjd2VUNL5mtQwhRvkd2SbFj8S0MTRgU38QahECMS2vlIwew4IyS.QJyQMi2M5lVCQIpiENOyOG2TOgYXx4sEt1xAhxFTorjRYcQLZJhuxbS1Dtdhi.QPkCa1jMVNSZNJPdowpFrj7zpaVLRjlGx6NvEtlqMomDO2VagYOEdGHBBjUTy.QYKLIOPNJXPlwRW1kN2OAo0KS0NiIQO3MRfjPhqNtkd6UILGMS0ujAwaOLZnp.QBzJP0YpZgyDHeOCMMJLhP1Z1kktt_ArGNX03J8xOoEzR0TyAwaT7YlGgW0S0.QpKZbhsEr5eE385CmlzSmYlhIGs8QTlnBUT05rLwgR7AHZEhaO2mRwBlkcmZK.QPXzgiEtFWAljrS0pTZoeRNRftIgAtqENu_Gko8OU1YLpoEtVCfp3NToY7iMM.QLHJjhCA5NtDt8AYRNRbVIQp9kkR2aAmoNT2QmAMgzKRjbEQy9uE91SAE6VP2.QEdeuSoFLOeUmRoaksjpSK2DSsX6LVSM3AfbA1iRiXbF6gz8ImfOUKS23ZacQ.QZcVIKnH5mxToYSxEdWEAFGNPwuThgaDE9pm2MxSdoQpNxjdEFGxJJXlRSz9y.QEN7QGKmNT22qTZe1LZfrsAZB1ksE6CH4ET2WnIwo2LBjLEgYQwk6jhOL2rS2.QRVQUyktyIADSJOqT5gYyDdNSMqGJntyXTWvkMNCdN7VTuOlJsiWMRbfIT4l1.QCQZ9kDcdZEWMRLjQljizjddEMvLRnxPTwciksVGTkkiR2YJRIQJ6w4aMqFP0.QEsNKCmzCT2Z1JIIWM5OHBQgMvjbbJCXNZPZoAa5ekGkhECjaRUWURMOvIRLV.QDtVqCP9QfdhgIT0X7CNMoGZLfERLKvjCuxCmJRrKEB6FzDKsFMHIRfllwYB1.QDDUSsZbdZOPKBnt0Xa1eEtl6WBxgQuU0pMgy6YjrwJtS004IEMuHxivlRgcQ.QwRwoyE9SdMmFLS0ZbEOKoFZjtnQkizEN_iIj4FTw2ojFKrHRzMkQiazEM_CT.Q5XDxik6U2OyJ9S0Z4DlaV7wOlswoN0v2iMxkdGnKCHEPelRI1gkcelCIm9Oy.QDNiMcPLhOfHxhavlLF_aAHUWxkd8tGMH0S0qyAko3MhFJBgBNxkN2xKJ1kO0.QjbEBOxKRjhFyIxaj90dQzLhmrLww0ojXdCOPKZjnIhAtuE9E2GkGkO0zCJtq.QOKZntwXYYyk8tRALYUS030AYa1LZvQmQ54ok5LhIxq9SyNkAIGENZPTHQJpw.QCzhSyyIkcWvIZXIBwQ1qkVOiAoJOTy0kAIaWNZnPBAB5wEtVCXQp9SyYbUca.Qt0pQMoHRbrnwpavkd2WfDDkS2xHLJGoFR?MjQwwyE11WEBxhRwXrCMQT6Y1S.QkdrQAnKWTyYrzYiUMRfRHQyl1k9jlMLWTScRDRoo3MxKPBAqBzkN1pKKHsS0.Q5mAEGkKpCZpT5kujdsICQMRnTCgwFvE91SNMqNP2JEAGtEN2KNm0iNWXXzJn.QmKRvSjQwh1EcsdCBxwOyW4K5iEt8YCoLOT02pDhWuJZivSCpVvk9dEAhyySs.QEdlVIFcWT257sdULHJbpuSYUqD98hIv84OZhkrS0ZsVKSw6IDRki9S23aZMK.QOwSexEplyAqVzR2YLTEMK7I7UiSVToXbl5e28YmbGz8S2ORAEMxJBHhMU7hz.QNKZbbrgqBrjM9ASY9gFLkiJT2Z8iQk1MJjrTSz9yEcmmIOJtS247QIOsKRbn.Q3KcZcXMZXTCg5gYDMdyGQMRbjPg5wukdyUAGY1S0PFqgUL3QQlBTyS2YL0dS.QKHJLXlBSRzk9F6IFkiNcLTQYYEtdGXqmDS23KVaUNJZ7YKz4geEcGnCI3bSw.QxTgYQEttSPl0rS2THLMrZNZPhtwIxeENO2AmjyRyR4DUYP4YPLDxQT0R3CQO.QkNUlMokiS0VYDYvYdZnvWYJIiU8YXdmVsS05bFwgR54WTiD1S2QnJMORMRft.QskcWtkNd_YK2jOKYahMvE9NdABEcS2UkIEMKNRLfpSx9ijMGyUULZjhDAaSz.QQMZbr0Ebi1jEEJQNIRLZoxql1EdtQCDCaS2XaaMSM3IiKB3MT0HjAsY3MZjr.QyLZjrTJsexkdNCFBVDT0UJUhiTL5WjqBRtmkNldAI3UT2Yr8ZOrcR3SFBYgc.QEr11YlVcS2Z8dFlXNZnlEQxkuEdcNChC6KMZlRTuUFZYWsKZJfLVqNrj11tU.QkgwFpDtbFIMJRLZFhggYk9cFABUDS0VFCcSu4I2KhBCS2WJRUkXMZPbph5ge.QklTSy45LNKIN5KhqiqBrE9M2WiSyO24RYEvjmlCVrIJjtQkkezjtVmcYNZHh.QAxoQyvhAEEWdRbNERIoqZNJTltl6JvkNFKCDCKRy4rJMQZNRfTlgYUkkdOCB.Qk1QjTmkjS0XXAQq3MJblFSqizEdmWABFrR20Wy8g06Qlpm0yS033ZIMN645O.Q0ZY0cktqQAMXcS0WYAcQvKRjPmwoBxkdGTVjDqR2PzAMImFRnpSWYQwDUE_C.QThoYaDNsJKnMRnlFS50gEL2KViVrOGTEgccDVUZSUMRTRFg48yja8tCjCJnr.QkslORi1LS23ViIGEMRPZng5UtE51hCOa1S2X688iW8IPhp2bSwwmZMIuM5mv.QEd_RGOI9Ouz1g8sjZF_Mt3QnMlwQT0WJMVSyJZnrGSoVvjdVKEkDxGdtQwoa.QhhxRyzHDRWQLZLhkgZ5gENcpAQJ1Sy5KSkWyJZjvv0sa1jbFSiTLhmxTzg5o.QEM01YjosS2XbaEq38oivNFUTs5lR0kVLBjLiQQMxk9ktAqmMPyKC4FzENsQA.QoxJpiEN2mEBTUT2YlBEEzLRbLjgYAxDN2SDzMZnpz4qJtj9tGCHJRjTmQI1y.QE9z1UEUaR25qDYUQ8QvSi2TS01HzEKIFRKbIBpYOk9SJAFYETw56EuauIRDd.QkzbEADz6R244LQYS9YfVIDrNwS4bUMENGZIhhRPeKEIkYkt7MCDkTPQ3pQwg.Q34TkoWMZjvWw5B1kdVEAoHtOytiwg0EcE6GtHkOwQHTUOjH1EGkCRDZIzg9q.QpFMPwZL7oiENeWADzbSy5qCko2LZ_clAxcYk91_KBqVP052g80kL2RCIWWTy.Qkd11Syq9S2MjIUYvKJDNCwBpok5KRCG4VT2X7Elcz7YvSoaWPiYbjBtEtlNE.QWN5WjQ3yZvEd_GAkCSS0S4j8iXNherwxaWxENWqKGWbSu1H6ggSMBnnwGjav.QkNmCfKo0S0ZLNQMx6AnnICyR23JzseQ6QlQHm9S0tEawgT6QMTDmkS2Q3CMp.QoFDT0YGRoi1LBXhvB7JnkN8pKM3TOwqEqEvE91pCG06R0YJyEGrMZjvPyZNr.QCm7Rmv1pskz74UVFxbS21nioiy5QihsTyR0QlAksX9A?WG5VT2ZqUESO9APZ.QEKd2QIFrS2YblhYOJZDbMkoYWDdtEWv6oRVGRpRwXaJQWYNZTjBQYkYkaVCB.QGw4YxkduFAiiFPuV6pssEN9ZElHcS0Z5K0cPJZbpyzY1ijr6IEEKJflNyogS.Qkt1JCh1DS02JLYOIFRnjJQZWzE7lOBG2zO25mJkiENmZIK5NTwxGThULGR7S) (by decide +kernel)
theorem p27607:∀ m:ℕ,27607 ≤ m→m<28107→Good m:=
 sound_run 500 27607 (dec `QzIxFnkN2pMDaVP0vWhYzk9V_IEz6R0ZnComWMR7KEQxcSDNlBCiI.Qlg4g0Es6IACF9S2XbUhcQ6geHgSSPGTnZWtEce_WmjVP02WSAtEc2dAihLO0.QTMJOhvBzRtkN_KhhFLTOYiAkiy6Y?cp5VT0QHDMKr8YvUA5ETuZJbZv4MZXT.Q0n6FlEdDZAF5FT2rUAcWwIJnLCgR1ykcN6KjFUOe1UAlWENOuKCCSRwZbCMg.QZoRUOtLZflMBSBvENttAqFjS24LjIGtHRnx0RyhzkNZICGWUT0SoDUauJZnr.QSNRftIQQYyEqyUEhR7Nqwz4g1kM1hAhkVT02IbQKqFRzKEgosukd_WpiZFTy.QMi7RyV5QMIlGZTLkhg4kjoVGEOMZjnrwgooDRdiEomYfdk44ejwjKS2VaLtc.QU8QbZijyS204jJkYNRjvHhI1ckNVCLrWUOwvGhwck9FaGvZ9S0YJjkk38Yfl.QOGJ1iDZtZEEIRnpzUxcQENNiOlXVT0VRAUMRMRPfLwRJvEt6MAhBxR2Z7T5k.QG5AyUmw4R2RYRUavIRnjngwl1k88tOEHFT0tV6MaO4IbdKoUT0ZoAQWYNZnv.QIKZPjlggFzkYNeCCHNT2x1pISMbRbrSGJIIFEZbXpA5sYkMFRAs3kS2tEKMK.QYJgBxENVqAjkrS235rQiWNRPlQBzNvkdeyCKYUOw2ZbJrkt81GIWUT05ZsNK.Qw8QdtyEFT2Zb0MpWMR?IBwABvkplKNwZ9S0Z8lQKGIZjlx2SOrEdDZIrmTOO.Q5K1goEsVlGhz6NkXbYB1kbOKANJ9S0ZsNiSQKRXpTRq9kEdCJAhRySy4ZBMW.QkM2GLsmTSy2qcBpXMRbbpRBStkK_CNPYcSyZckUg4MZ3GBgI5gEKmiMNoVPw.Qk8MCNF1KOyW2yVzEtVWIR5MT2vFCMQKIJfZBgDKxjdmlMQ9waVk4sOU4X7U1.QkBSdzkN8UAD2NT0tURIIFFZLPCQKKnjbbdewIZbKEgAxckMtlMGpVPmwnbAv.QrJZbrzQB1kENkZGDyUPMRIDpkjMGeQMIRTlqUS1eEd_ZEB1iS25YDIOPIRbT.QohxR0UHjoavIZXPlAbavk61SRiBsSy2KFmavKRfnqQoJnkNREAkihSkY3IQK.QiBMOw4Lz9mkM91ICkqRqYXAEExKZPhEw4kWkL_yUBi5M0X2Q9oDtMFIJ54Rf.QFhRl1EcGfTEVkSy5ZrggyJxWjLkB9sksF6aii5R051IgkTKRbflQQsuE9LZA.QENeiACFbS2ZYL1sX9YadNkbSuWoLEewLRnxRnwkgEMeZCJGMS0T2QEMoFR?Q.QW2gNOzlCKvkJF_Cs28S225pQUzLBenx1LazkNW6SKGkS0ujhkULLZfpyoR1o.QDokS2MjAIOR54CdBCKS01IZEKPIxUpT3qZvkNFdEDkcO03CpezkddICBnVLs.Qk9tOJoo0SkZ8NgqWNZ?YHCJVtDyTFCDFRTXnBraxEcGfPHItOW2Rogykcu6K.QENmIClUUT247TZmV7YEbHkyN0LRgYUDZdBENMxmVIRYZzD9SAILGRnxWagwu.QlByexj9UZQv4IXLgzkS25rCFEoIRnv1FLOtktNaAmH1S0LVAIOPLZjvzSa5w.Qu4IXnow6S0STZcczKRXpQnbWtk816OH3DS2zyIUUwKJ3QDQ6l1jduqMNNJ?W.QBwAVvktlKRo2DSyPyQEpWMBnjHgYFvEbtEAlXVPaS4wAjEcu6MDSBR0ZoDNW.QkdG?AqFLS02Z8BlUNZPZFRoYOE9NNCki5Q2yHbNQqFJ7ICAZxwDbCRGqHxyM.QtzAwg1MZnpOGzVzEdqEAHkbOyPR4ZvEtjMENJFPKvkRwsjrE_IlLJXnKCBBn.QFhax0E7khCj1TOqtFyoaEdEdGlkaNcOTYgqkNcEAuIFPa1ZMMUkdmKZo0iRu.QBWMTuZmiMmXNZbrSWqFxEdchIDD8OKxBIFtDN8JOO8IjNgR7S2wDJQWwJRHX.QE5CVCKHFT0QTAIa0LJ_cjgLWtk9pMEm17SsVoBksZ9YntxjyRo4qIoY48o2Y.Q5laSrjb9AcUMZnrEgR5yjrVOIsKZntRRzNpkM_6YpnVT2Yr85iZNRPhLwABx.QyLZLjwiki1ksCZEpmDTywhAEGsGZfrIhBOpDNOAEPJZzUISY9gkKuJApnVP2.QURggUEtsdAjXNT2uhAEYwKRbpzgBlqjtUFYQLRnQHiQ5ekNGyAFXETuMUZEc.QE5NT244BoWMHRftGg58ukd_OVBDKOGRWZkajMyUIl0QflwGUSyYiAcQsHJjt.QrDNP01CIwmksKhIiRxQ04UZQQMMZfdmApFlFdblKCDiBxk9ztGIlNX0YryEG.QQLBPfkAqZvENLZAByJSu4aREIrLRLbjgA5kitCtyEtVGhJVLS2Z3KMKq7QHh.Q5bMJCE1FP2S4zwskMFeAJYkS2SGqccTKhafMBa9ijt1dOZ9wNdphBRU5bzMU.QGKRHXnCx4ujN8MY3MZmrzjYxykN2OPCUaR0uVBcavLBGLDga5oE9ttCrXUX0.QniABxkc_REB2MT23pBEGTLRPhnyrexDMkJQuIJzOkxq9mkbF2Spl7R2uVaEK.QUMZfbLQx0eDt1BCJHZnxrBSJtE9lGhnqVT0P1AIGN9YblI0bS0wGTIOKNZPd.QTkhMSt3YbhqFETkrjpUYuHBfbCQY8qk7tKHCCyRwvFSQk1LZjlGwoJpDJ7QU.QNHRnNCgbW1kdmCXFT7R0U2CgUsGJXnLgxZzEtESCo6FT04LFoc48YnvOlzSy.QRYLUqjtUhGP6AblrSDT25KtQYx6AiTowjOsYzQU1D5ZECn4olvPRFT2WJjYW.QhW8SuwHaIQU9InphHMSy3DBYUZNZHhJybi1Ed_eEoZWTm3pBEn38YffphCOy.QkNFRAklUT0XqCkcQLZPXHQgI1EImKJsm9O2XbbexEdF2GFUaR01DB8gY9YHh.QRJZjhOSY1oEdbVGFHsS2TpAIQpGRnfGRYQWkdGPAJ2MTmxyIEeRNJTnFQ58m.QBQIBjjcWWq3MJHTnBKKxkdFiAqmcS03IzwqWMZLhjghWtEtlmCGWUT0NmCta.QiRJN03Bg9ikLmyOj2sSe46UKQu8Y3KhApQ0piAUYy6YnpKh8S0NkI0i3MxiJ.QRooezkdeJAqnMT0SjAQKsKR3OBwqNpE9cREiT6RuRnAEEkDZjhCgw8qEcGbb.QjUWPsWzIskkNjMChmzSu4LjMI174lrLH0S0qEqko27ggvgQ7R0MFZck1LxZr.QmBrNtEX2MAFVMT2wW6kUQLRnvRnYcikd7MEJH1SwYZ0kauHZnryWbWtEN0ZA.Q4bkNKHMZjvW3JpuE9bZCEzCTs14ZYYUNZDZmyZxmEddGLDzBR2WaThWtHJvQ.QZZjIOqHRjtyIpYcktE2UiypN0VJCizDdWAMI7YHRDlVPuSUItak9dyUjSaRo.QKLWPaz2RQmEd8QEM3LS2SXiESNHRjv21xBjktNWAoE7S047EJIW9Adrr5NT2.QDT2CP1MZrMig4kYEdVFAnFtO256TVvj412EILBnMBQZJriJUJWjGLdCJ3Y3W.QFQhdxk91SfByKT02ZiMMoG5KZoAxoYkd9ZACjiN05bNIIkdl_MposOy4LLMg.QxXBkWyJZjnSCr9skMLhAizLS2Z5JQo2LxRjIyKexEdNmIkiiS0Zr0FIVLRTb.QZLTMQkd_tOCnsO0V3hsck8NCNCDyN2yB4smjbdKPSKZ3SIjcWvE9kVGnlDSw.QjCCSmXoj5g28IhdExDT0M1BkcP5oZZqBSR0M1RUOzKRfhBQYQrkd11GkySPg.QGR40gkNF_EDzRN0ZqKISlN95UC3LexkdbRCCENT0NVZEEqGZDZjAq9sEptSB.Qlj8S2UJUNaz6AbNiFWPsLUp0mkN8MCjDyRutkIIqW9A9WkTKS0wHrEEFNR7W.Qk1lKBJVrS0P2AMSLIRnlKRwkaktDNCIYVPs4EZsaEdu2UBoUP00p6guEduGN) (by decide +kernel)
theorem p28107:∀ m:ℕ,28107 ≤ m→m<28607→Good m:=
 sound_run 500 28107 (dec `QBRRTy3JDtcvL.QzMZTnyXocmDC2UGIbRDbphggUQ5YjNBVUSiXpLIW18YpQlTLP2IDwezEdV6a.QrQQ9gkdchABTLS23KtNmULZilQUQVxkbmKdmTDS23GTYoV8QXhKEMSwMFqUe.QvLR3YGx6RtCt6okksdEACaFT0T3B0g0LBftMhBpikt1hCkkaR0YkJceVMpih.QE6VT2WZzQexJJZrLgBpeEd_aIhU7S2Xn6UQsIBnrBwhR1EN_qGlF8S2WoAEQ.QYb0ZYvMZXZIBKpiEN2WZMY1SyXLCQQLI5KjpDTSvktsZKP5VPoOCwgcEN95C.QIjBtmjr9NEjIZmfmAae1kN2aCy5VPm4JwgkDxdRGRJZfnCQoMpkd_WfJ50Sw.QE7FNCNZWT255bMKIHBXdIgYgkk71SfDVsS20HDFMoERTjwHxAjDtNZeSKZzW.Q45w0ojhNyOsLRfGCQB1oEmEeEn0CS04rrMmUMRapzIKRxjrpECmGJnxxlBFt.QCYsS032pMQPJZLbqEKtckI8lOt3sS0Z8kIGLJZndKggwsjk1EKJ8gWfqlMP2.QUZLaxF98RCgggkgEbONChyVT2Z7JUOIKRXjiQwgUjLdGYNHZnruRBJtEsMWE.Qz8IJRC3DS2zHBMexZRXlR3Z5oV8I?alyaS2VkRcavLJNbJEy9sEddREJFTO2.QS9YCZoS1Ou5hQouD9EJaQ8YnTmgMTqrEKIGKNRnvz3BtekdluQEEkS02mCIK.Q1ByVtENtQCm0EPcyoI8ikLuCFvosS0P2IUMXNZzMiAx9oENWdELWVTm25Lwi.Qr4sS03WagUsIpSTGQpJrj87USuJZnXqRQwwjK2ZGG9ImvlnMT2skAUS0LRft.QZsVEcXMRbjER4J1kdelOBjiRyMVAkeXNRjTGRg0ik9cNACCET04oCgav4Qin.QLGRvQDwBlWj6rFc1LRbNDQQRvENutODiqR2XLksYOIJjlBwY9iktl_MjzbS2.QjNiAKvMRjvIQYksEprlAGmDS2XoTkiULR7aBgZ5gk51WZGG0O0XHi4yjFsVS.QLVhWzk69dAJWLS0z3SJKG1Q7WkDMSmSUJYgTKZPRCggY0Dp01EHGplxqExoY.QxLxmxOWUi1ktsIAkH0SsXZMJKGFJXdIQgkmjceWEENJjrTzrm1j08NkzLZPd.QKzIESXNZfnP3AazkC_OAnUFT246AgYvJRjpoRaFvEd2MCHFDO2xVR1cD9zRa.QtHRnMigpRtENuxWBSZR2VkBIgRJJDLCAxAxD5UVgRKZfppAq9sENdaEDS9S2.QBgocwEdeRGDkyS2Yar0cwMRjrTk5ZvjdbJm4MRbVIz4k1EbmNAjybS2MVAQS.QhIOT2ynj4gS9gpSjA9S0SnIMOpJZrEBwZxyEd11Cik0OsQlJItjZeaOIGRCL.QjtVCHJ3QDFgQ8S02ZRMQ0MZDfrja5kk8F2CByxS01ZEoaSNZnrNADe1EttxI.QJWTSyrSAISPMBnbiwYZ1EduyAlEzOyVTYQsk9tSBlDMTiyXjwcwKR7SEgYxw.QHcWX2UJUJCjUzRy3XJQWNIRrOGyJtuk9yQACyTT0YoAQWvLRbjmQBlYkMWNC.QjtbJCHIJ?arSq5eEN2WjuYNPoZHogUEdONECi5Qy2HaUMrGZnjIRYRvENDZE.QNQLK1jqTZWRLxajLDLe1k99YABDySu2qEkUs5gRNgR1S2Zs8EKuLBXfoBpcS.QsIJbrNUocyEN8REvqFT2UIBocRMBnhLVQQKDNLAGLHZnxTVgErDMqEQrKRPf.QSbRjv0IIQMuLZDdNQo8kENuyQKW7Ro5q0lWtIZjhlwLStEdjhIx5FT2OyAUW.QE88dAGq9OmUzYUSjxtGCJ9QLbBBSR2SGZocSNR7YEBRVxkNtMAhhRSyV3pMY.QkRa5ektdZEBBBR0VJBkULIpefEQcStkNTlGJ1DSyZasIOL2wenoSLPoy1wgW.QPIZbbnRIpikd2SVHn9SyuGaoYO4YPljwRRmTXDIGG4wivqAOT24LsVm3MpyQ.QETyR2XaCQS0LRfVCQQYQkdyMCjiRSw4rkEKNHRzUFxYNrkNlpEDTKT0zFKoa.Qjd9VStKRvUERZ9gEtt2UspFT2WqjNWV94mv0BCS20HBIGHNRfryji5qE9dOC.QGlsSmRWKsYSNRjtHRwgcj9jNQ2LBXXDBim1kNN6Yhm7R2zYjFtXMRnt0gY5s.QIhwg1kMNaABxgQ21WAMKKHpirT0QJpE99xOF16S2ZRAwgxLRjtOUStYkt6IA.QzWaEGEDRblrRStmjULBo1LRnx0GDKtkdWGfNoFTwZaTMM0bRntQGZce2MZfh.QzIBIaUNZ7OmA50kld2Wll3Fn1EtrVIIaNT2y4DtcvLRbhExZStkN_yGD1aSW.QHGWT0yWCEGn5gSdDFsS0Tni4izMRjnkQ4oaksdIAFEETu35j9gz7AiPmSqSy.QkXlaGql0O2mRggukM0UECzrO0UHJQxk9E2WNHkSyv0pgiyJZDTBgY1eEd7MA.QGB5gUEN_GNkyhR2vmygYU7ISZCUqR0R3JIMR64WbHBBRwZrLpkVLZDXHg8iz.QJLhmx1Vh1uDI8dCiKpSnDh5F1EtUhAIm7NyT5IpyFdGbZBSLKxjdGWIOMRfd.QImUP0ZXIazkcbRACUTO21XScQDCUNOQ8YJjqmNTa4bDEcPMJXbLxCOzDLNiC.QkyyN0pzIQwEMF6Myp9S0M1x0eT6QvMiyzOw31JJzDMdaGKMRPXiAS9iEt9QC.Q3MRnrKBi10jM_VELMRfdGRA9iD8N2q2MhlHiQItsEN21KqVbO2ZJbsiE9lyM.QHSDavk5dKVrm9OyVBoowFNTZEBzZm1jMe6MKLJXXDwBJnkLeICDz6S25LsUY.Qgg0Sw0EqMtYNJvMkB7m1k9lKALZNP0YZZStkdFNAEU7N0W6Z5eDsKhaOM56a.QwIZbfMxB9kkrjhCEjaR0RWqcQq54aVDSRR032AESx7YcZJRLT0Z8FZO38YDH.Qt4QLhugSP2qhI8uEN__AFa9S05E6ogV7AKdJiET0xkJ0cY9wgZlhqRqR1Jse.Q2IKMi1MRnvPRggiD7l_OxJRfEBwY9mjduiWtKpahvWYUWEN2KAlFLT243SlU.QyKZjrzXgksEcuNEFGkS2VqjFED3I3QjTaR257JIGlEpONBggwok7VyIDk6S2.QT8Q5QH2FT2uGDsa3MRiroggUqjdlGCL3Q7WgSzSyWoDtaRMBLfMAkWzDYLdU.QBQ5guksN2KiULOyVJJgYEcdpOKmzS23aBMOPKRbjPViaxktF_Qk3MT0PXTAj.Qy6wGPCCiS0MFK4eQLZXnNQgoiENdGLkTyN2X5JpkE91iCklNTyXGScavKRLh.QEkTS2X3KUcVLJjfkgYZvktddAhxpR0VYScYOIZLbFQaxeE9KdCBBRSyXJBUQ.QD5UGQLJZjTIQKKnEtt6SnVDS012CIQw6gmlNUSS0Y7CIOvMBvUJiBFpE97UI.Q5oSEtDcGfClDZfKDwoBrE5llMsI1S0WGBwcTNxmx03oVvD5d_QKLZXptlgdx.QkNqQABDzNszkI4sktqMABiBW2Yr0Zavq9Sy0GbMkZNZnlOzJexEMmmAjm7N2.QJWzR250hEU2LRTTBQYavkaGbPvq9Ow5LCxwENkhACFLS2wkBUayLBrKBAa5e.QIhBR25q8EpVNZWjFA5BjB9yQo1jB0qW9YTfFDcS02nIoWUNZTlDQQQKkEWyC.Qh6FT01IEIQL3QLbnwRN0wVRQMkdVJCBRSTuQHTRKv4Y3OCBySyYLRIew8Qjv.Q0Gw0kEtlSCpIWT2N2REm1LR3OmwgUQk98UCiEWT0PmRweVLRTjMh5kakNuKD.QVLRjhvg7Z1EdN_OEkFPOyEaAvkdGHAw6FT0X4DMSxJZTfpDpE1kaG6AjTKP2.QSqNT0ZUAcULJZXVDgi9ukauQChTjS2vmBIpWMRftnAr5mktsQCoZVT0VpCwo.QkdTVCiEUT056pQYuJZbdKR4AjD57IYQKRLNkggcQj70ZGTKJnxUR7BpkNGZC) (by decide +kernel)
theorem p28607:∀ m:ℕ,28607 ≤ m→m<29107→Good m:=
 sound_run 500 28607 (dec `QkNW6CPYkC.QW34gwjX__EnHZftoTocck9tVAHUTS0L1BQUL3gGPkgASyODREEmFhWpPjiVt.QKHhOfHzyRxE9rtSo0DS046EUSZNZHVJgLKtkNyQCyJ1OWSm6soENFKAoGEPs.QkdFqIBRzS24rNWmWMJWflQoYgkbOiEBRiS0ZczMUXtoWPV7wSlq1LT0VYSIM.QsYNT2Z7MNKTKZHRBgZJpDbFuEEHJnnym6JtEd8tADiBS0ZM11gSKZnfLwBla.QEd_xQkl7R0V5aEMHEZXlnSQ9gjVFKQM5QivzS7RwMzIMKwIRbrKwJpiE9ltM.QxAaJpE9E_OH2bSw3KSMIF54WjNlTOsynb0gkNdRAFDrRw0ZkkkVMRnlFwQ1w.QkN6UApm7S21o6MKmEJLPFwil1E8pMAhhNPCXrskUENVGNLXcS2pCRQr2MZnx.QS7QzQjRSNaNSYd1ld8UIjwgYkkdVyGsHsW2Z8tCPsmUT0V2AQSuJBdnPGsaz.Qk9rlOFbWPaQ3YkyD8TVUNJ5ySjww0gEN2WEKoFT2WkJMew4whRgRCTK0IJMc.QYaYQQkdF_IljTS236CJMJGRvSmADWxjaViKr24WNjQNTu4KNOWtJZbfBgoAj.QkM0REiHNT0XoLxgyLRbnN1gUcEc9QCEHUT22KtNKLJRLftQxBxELmKFEjLPo.QknlJALG0S2P0QsavsglIIJR?GBgJ50E9d2MDiNP0z0A1skdMJAmD7N05IIav.Q3J0MavLRXVkQocuj80xOMKRfhMSSJnktbVGtJFT0VHKco2MBrOFQqJvis1Yu.QuWhMQq5Y?aMhzOEZsZcakM2WJx5FT0YZTMWt4wltpD8Oy5nQMsE99tCB5FTo.QKKBLbmQ4B1DMe_QqJZDfukEn1ktzUGmFMSkYb95eVLRLjsDqBxEtFOAlE8S0.QZWJsiy6YDbsFTPyZZz0uE61xIrJ1S0UorFlTMJnxUIpsaktKdMHlkSyYoJIO.QIHBfrDQSBjD0N6OKLRXfsAZBlkd2OHEk8S0oiIMcPKBfntyIKnENG_UjSsS2.QpTBQMp1YnZmysSuwjhEETNRZjDAzBtEdmGVmkTSmvmqwgy840CAErSW5rjUO.QEcuCBDyCS0TXhAjULZbr0CzVtk9tNEKHNT0VKJwgUNJjrQxyBlEN_WnCmDS2.QPH6kYOJZnnyhDWvktsxKV7FTWzkJEUNoowEKLJHfBwBFxjd_JIKIhVpuAcSr.Q1JpSgZL6Mt4MpefthpBnEN6YCFGFT2S36QMKHZjvxSgFzjhlNEF24hfugoS0.QJmzSyR0pgSKKZDZKwoArkNVCHjzqNW46a8ykMWZIjSUPc44IImk9SlGkm0Km.Qx7wWIAVNT24bddSKIRDZGRokmkcVaGrn0KsuxJR2TpaIGqGRnnylowaEcCRA.QLYsS00mCYSxLRfhnhaJrEcGnQkDFT2qyIEl2LBrOigDSxEN01MPY0S04YT4e.QwJ9Sy3HzsaW9YXbLBUT2Y78JGp4AmXFxRNsP0Y0iEtclCCETO2TkYi1E9t_U.QO2QtcRKZfrHT7Fnkb__GnFMTyVaCMWvJpeXDRQkkji0lUQJRbhBgYAnE9FmC.QEoM_MNZ9S0ykAYYtJ5WZjQAazkNFGAFz7OoVaRcQE9l6Cw48S0Y6DcQybZPj.QMI5ZlsxDazkdFiAlj7Ry36UieQKRjvxgyi1EN2SJlDbSWOGCocPIZLhOW6Br.QZKqkYkdmKDypFP04KJMcENdSEi5FT24KagWsIZjvzG5saENsJAqHVT0W5pgS.QOKJbbMTg1gEdGLXDm7Sw0JbweTKZnvoyosekMFGAo0TTy5rdcYO4gNJgmLOI.QjSiS0ZnaEEDCZHhFRo8gkNuOjtJFTy5q8IYRNBnvxRaBtkN_6On4ETu3ZcUQ.QkNd2Co1UT2V6hQoVMZSGiwg8sjMGSCmJZjpNRBlmj9z1Y4MhdPlxwsgkK_Wn.QYNRflQioMvFNbhKkki1cEdUlOmFUO2MTYJnkdeCXn5VTyV5DxeyKxepQlSaz.Q3oJggkVmOdGkaNmx3B9ykNERECa9S0TIyIpZNJXfOygYQE9thAkCDT25IZQc.QxLBblPUQsekNiICO5UT25oR4eZ9g_OBlsS04J0YOpFZ7WHQQJtEJV6UKWjOW.QWRQ1mktNuADG0SyvDBYQS8oGhgg7R0ZIBUQ2LZXlRQQ4ikdlyWvp9SmWnKog.QrIZftVYQ0ejH1hgRJR3WDhgZxDZVdCH3YHZE2VTu3npMIQcxmx1pwEtXNRjv.Qk9tlQihMTwXYBYWW8QnlshxOo1piNpktlGApVzNyU5Zh1EJN2KiBWT05mIEE.QmhNT0VKEIILNRfnCQTavk9KNEiTzOyX5JgzlduKbjX9m1DdE_WuHZnrISQUu.QEtFmQRcWTS4mRMS0MZXGCQQQYkNVGhFzBRyPTZQUO7InnizySiZbldYt7YcT.QMwqezEdDFAj2sS05aZMMn7YbfklkS0v0xUaRJBnvyTgogjt0ICpJZXplBB5u.QxKRPfHwxRxENlRCiRCT20pZUSqWZntUZgguZ9AjhLVMP03XgF1j9dVKSMBjj.QmDBnvyR5gqj8QAEl6YnOFzaOioDZoYENeCfpoUT05IRMk07wUfmgBRyzGL4g.QCwBFxD4teQqGZnrKxI5wk9FmGNIFTcZszMo2MZWpRlQtkEdGTbro0Ss4IUQK.QNIBPHBQSa1Et9pCiDyNOXZc80ksNuAnGEPeTFwA1kdhMAoJOT23aLZQMIRzO.QrAgcxEmE6SnWsS2RGKQKrJZjrxGjWtEttWAsmUTo0IEdgy8IXpKTaS0VlRkW.QXbleYxKhFfkxae1jKtECC4QNfNibOmnyIKvEbG3IkUDT2Z8yka27wWLkADPy.QgyBtgD7bNIy6QXlqBWP2sywYvkdGvASqNTy4L1NWPJRHNCQ4sck9sVIhBMTK.QDRYm1E9V_Qvp9S0ZYCMSrGZnfKgYcsENshABx5R0To6cSqGRjdoDzm1ltNCf.QE4jVIELOT0ySAEMqGBSjwhpFlkdGPPCSDT0X60MKr7oefEGOT21WBIcWN5qI.QuT5ErjrVqqXMRntNga9ik9tMEEHOTwRVZQaPKRnQDRQUkEM1MCUcWP2tF4iz.QP7Qbrs0iSyyoCUM1MJjbjgxJnk9V2ADzZRy4aJMg38oWNBhLSc32CMUNLZTh.QV4LEMtJZntVKSFvkMuaKMq9OwyG4J1k9jtInEzNa32Ikeks0xMVLOTkvWBgc.QpJZjdMx4giEdlpQzqNPszYZExEdd2GDUjS25mKMMvK5kjnB7FzEtl_Al4VT2.QiASxojt6UCuXZnxSmosezLRPbsASa1E9UmAI3LT2TmIoYS9QDXCTsSm5KNMQ.QLVAUa1MRnOmwAWzldltMiGkm1DWeCKGMJLfNQYxkkd_GJBh6S0O2AMizLJfH.Qjgq9mEdOZADT7R2y3pIIL3IbKhTMPG2pRW1kMcFAP7VP0GSIgwkJdCPLmDT0.QEsFeCHncS005rEMo2YrIgVsS2YojtaVL5SJCQrexkMdmCFW7R2slawsYN5uO.QElUT0560JUMKxirJhphzjRVlGpGZjlGhYSxkL8dAKmcS0R0IIMJKJjlPUAVv.QLGZfrKBr5ijC2CNQKRTlMyoNrEN8YAhVUOutyoIvEt8tCDzhR05JM9o28wlO.QDt0dUN8QelKljS2ZMMEKpKBTlIz4VvDJmEKSKZnxywog0E9F6ABz6S0VorYO.Qkg7l1EdtdGBShNK36DBrj9FmIlDJjjLga9mEdqIADziR0ZKZgYNH5arnQ4Np.QNLZnfmgY0yE9NNAC48OKUDQtYE8MmECiRS255rAjU9ogno2zSoZURYaZNZzM.QRWJ8qE6rdGLX1S2z2AErWMJThsgRW1DNUFcwMZnntBpgSkTN2YFY8S0YbMES.QpVkSwvzQEr4MRrOiw4FpjKlNWXMxiptRwseEdWmArGVPm4G6gzEd_qAiTTPS.QjdWeGTKRelnxkWxENERAiCzR041IgUxLZjjvB7BjDpCNIQNRnQigocYkdklG) (by decide +kernel)
theorem p29107:∀ m:ℕ,29107 ≤ m→m<29607→Good m:=
 sound_run 500 29107 (dec `Qr34hXqQpS2XLVaUrJZjrIAUa1.QzYAIWPJZjVJwANxk90EAC0VP2Y6M8ujd_iMwKZbrIh4Uzkd2aCE3kS2ZL1gU.QZsFic38A2OgRrOo5qRkokdlOHClVT2VXCESM5YghlhNP22mggSkdVVCBzBS2.Q1MRntu1Qd1EtlKRhkaO0WpIUkEtddCqVzS04LVcavMRjToSUa1kdMJCkk6S0.QBXcS03aaEeUNRnv2SARtkLzICjiqRq5KKogRJRnfGygcckMiIAopNT0ZZjso.QE81tGj2TPQZ3ZkYEMtJCBCOPGXF4d1kLV2EqVbSs3XSIc3MRPhHgg0wkMVqE.QVNZnxtChVtkduOhCHkS2YayMpWNZfrTp7R1kduSfS6FTwOmKFEkFRjvuA5Uv.QlTCS2M0hUcRJZjfOBaxmkdkMCLG0S23oIgUTNZTZogZ5mkd2pAjVsS2zlAwm.QRwhBlENe2YkkyS0XkRMa1MRjpyCZ9kEd2hAEFsS24pSMQpFZLdpTxcWktbFA.QmQ1S045CcWu6IVnkwAS00TAEULIRnpTVxkcDtlyGP4gKhBSVT00ZhwcUMRnx.QV9wSfCSNT2ZLC0kXNJepRVYcYjM8MGkJ5GfNyqBpEtdWEw6FToR4jYQK3oml.Qk71GBKoFP22aSweDIEFUyJZnfNWQUMj9UEISNZbTnApRxktEaAmlrS2QVhci.QiAx9gD8UECLKBzUHhqFzEdG7GBRKSyuWqcSqHRnxuCpcWEtEZAhhBNs0HKce.Q1MZnrNEqaxEc2WGhIWTe5LkBjX9gRLESVT02qCUQT9APXCyJS0uG70iTKR7S.QkNuNAnHkK2TmKS0XarIILJZXbmQ54ikNuGTo0NPwZsZcskdleAMHMT2y4L0c.QE1qSyrSAoWtKRbbFgB5skrVyCDSxQcNzIElzMRjrTGB5kDRFWGlMJvSjggww.QXKMMSLNZjjsiod1Ds0VSxK5iRnQo0ikMeeGIZWTwYbDdxZNpWjmihBrEqlKB.QTSZS026SUYOIRnvzjwgcDXmyCDIZTLjQRVvkdOOCFnUPsOWqY1k90VEIWbS2.QNJJnrHQgscEduGDp4sS004LMp2MRjrFwgUojYCNUvKRTdEQwA1jZ_KVx5Ifr.QEQYErjHmJKU9wOjjByS2JDBUOsLZjhMV4dzjNuuGS6YjrwV9Oium4gaDbl6M.Q1Xi0ezMJfrzih5mkcuRArHWPg0nBKzEM_KfBB5U0RGJAILWbS02qEEUtJRnp.QQGYggjdyICm7AnVIHOT2SYCcUsIZXjIwKOpk9V2OKaFTwuEZ0oV7ACNBxiR0.QS6VTo3pTJUMIJnxyw4gukaOeAi3sS05YKEQw6YkdGHkS0UmCEIG5QnrpHcOM.QmRjWvEd6YEtIFP2YILYokdeeAolrS01ZAgeyMJjrtTBJpkcGZKjaWX2ZbVGd.QzFKQW0L5lvkQZdxkc_WfDV0S0nCJEEkFRbnExo4iE91OPjDyR2XXJEEJNRmO.QO4Y?GCCKR2HzAkWPJZjnw0ogWkdG?cCi7S00TBMQtKB?alQi90ELDJAwYVT0.Qr2AjnKRqNQJEZczjc_OLJ4oZhmm7SuT5DMYxKBPjFgocQE9NuKG0iR2t1BYQ.QEwpe1kd2CNFKOTy3qLIUM4YVdBhBT235hIIqJZntxCRtskN_WlKHUSw4bcdU.QT1gsgk81QEj08SivlZIGXN5mv2hg0sENjMAI28S0zVBwaOYJ?SFBQYUsKJXn.QxMRblGxwkUENuhIhBZR01E6ApWNZTHCQR9ijtVAQMIZjpPzgUYkdltKsJFPU.Qk91UCEmzOy1JLUvkdOCNP4kS002BMQqFR?cKBxcWESm_IuZVP0Y7BFrDLemK.QSNBPPiARxgENOyCpm9Ss1kIoYXNRDZHTcWxEdd_QHEUS233A8gSNZDflA5gU.QDybS2zoDYm2MZbpOWYc0kdFZIjypS2xnDJQuLZXpSYzJrkWW2Oo2MT0zVaQc.QQkR0qDc2WSrIRTRHQgUUFNmOfkosm1kSGdCz6VT0JTAMIMJJbfMTh9iENTdA.QzLRipxw4kaEt7QGMHUSq4ZZYUOLheVFQ1exkdE_OD3DS25JKIQK34iJjhRPk.QQ5oGbAmVP2xBYkyitMookN_hElkqR24KJIsZNZbjvk0i1F9lOfDzi5gD68AM.QgwDT2WqsRKsHRTjshhazEdeKTBhZRs1Wh4iyLJ_KkApYOEddqEIHWTs3ZEte.QmJWP0Wpp8ykbGDFKn8S0RoSgeQ7ABbj2rS0KEZ0ex8QjloFMT2ozAMm17YTV.Q0GqEGIFRPhvyxFpkq9EAhh6S2wlpcQtJZnhri7l1jNelKvIZjtU0oEnEs8tA.QwDjWvkNTlCKmLO22KhgcjN8UYPNZnxUmApkEYW2Qs3NPm1j4ZxE91CNuX1S0.Q5mAEGKKZfnvm5gkkd_WFuJOTMWKTMIrJRHfsAJpWENlRAhzVT057CtcvIBnl.QEdd6YiixNwPHyVxENjMCFYsW0r0IAEEDUS030ZMISK5drvxhJvEdV6MrIFT2.QNJ1S0YVhIGHERndLA54eEcVGBpKWT2THRoWsHZnjNgo9wD0VJOwIZjtMz6Jp.QEN2yAzKOT0ZpL1q2LZbjvFRtgkcGfhimDT2X7DEGqrghPV8QjvClDX0zTJAE.QMLJajNiwkektLZKEH9S2S2KceyMRPhvkZFlkZ81WiEMSuXDR8qXNJfnRwJpo.QGHkS2Y7bQKmEJXdJRgQtEL2yCLWcS0Z8laOVNJnrRio8yE8bdGGosSyyVBgU.QGosS0YHSQOpIJTnOkTavEXl6Cs3EXu3pUAWvZWTSZsViSuLZPLCwY9wkdGiA.Q3Z0wgTLhmXCw40ijp1IcP8QnTHWcOKV3g9mD91AMJ5YrOBCqN2PGpElkdd6A.QNKRfpxVBtYE8rMCmTTS0yIaYSM54adgjEPw3Wal1Ed2lINqVX2rUZEMq2TS2.QGh7JnkM_aBjSCSYYZcdUrJRflREpcakN0xGDSpN2xUwZxkNV_QnnkSsNkRgS.QvYR7aKkI1kTKRntPWLSrE8NCFi2TP20XLx0jx9BMz84eNBSDTy56MmiWMR?W.QLgA5gkL2uEIFzSo0IUleTMZXjlgg4ijtyQENJZDdmQ4dzkduSLwINT0VXDNW.QWMJTjsiLSvD7MyQ28AjrhR5S2Z8llcxJZftkgAtokd_SFtoUTsZMzISVNhen.QkxSSvkrbdApJNT0VVBIIl0AltNoFT2UDRcczLZffqjDGtENmCRE0KTu3ajdW.Qk8tVCmjUT0UVA0czLRXnOUi9ikd2KBDmDS25JcISKIRvUpBpwujpjBEmKxKX.QD7teGU7wmvMmUTyOGBEKr8Q?CARBR2slRMOv5QjvBiJRywkBIG1LR3WIi5gU.QglcS0nhAEKxMRjPkAh9sF9lOJglDGrkdeOEFkFP2ZEAKzk9tNEWcWPKTJsQx.QDyBRw3qCIMq14ilHyhNywH64wE81WXiyST25pAoYWNZnpzwoooDrVyUs6QXb.QtIxYpySBluEskEADXUSyV2QEGl4YdfiVTOK1WQUejaeOWMNZjvVwwcaEd9xQ.QjRVT24LFiUyMpmvUhJpoEcGbXtnkSWWpSUi3M5mlNgYVxkN0ZGhW9S2S3igU.QuLZjOCArFlkNWGfkVMT0YbKYk4MRjlxDp9mkTlOCooNL0116S2W6zEOs3IVb.QEdThAhy6N2STIEpkttyKpVsS05aBEKLJBnXjwRO1E9VCDiCsOOY4YkkjtFBQ.QJHsSy4KVxuYNZnQEQYkcjammEJLRLVkQpNpkb95IKWUSyTYKocyLRffJRyBl.QkLkhCLnMPyMTZkykdLRGinFT2WEBIGFNZXfrBzVxkaW6EDVLPWVTJpyEt0pS.QXNBflugIJnENUlED2LSsZ5KQSKMJDdGCMazk9diAjDCTsXZbYUMIRnOBgwgg.QMQZWtE7TFAGoUTyrER0cPLJ3IDAp4uj89MWtLZrQFQgg1ktdiEpVLTyUHDEK.Qkd2yAihZN0M0QwwEpzMEhCSX0ZbcAIKoVP0MywU1kbLFArIOT2TmCMIIFZjv) (by decide +kernel)
theorem p29607:∀ m:ℕ,29607 ≤ m→m<30107→Good m:=
 sound_run 500 29607 (dec `QDH9EIt6ITbkwRT0LlBocULRPTHQhhzENzUIJlDC.QhkTOsrjZcWE7TdMEDCSksFBYUZNRDdsjhNxkKVEALa1S2ZXA0oVLZjvUoYYY.QEc2CBF0KSGZ2IYoV8oedoABSsXoBscyKRfnqBxc1kNeKZpFLT2VJ0NO18Qer.QnGUS0T0pYizKRfrRgqdxEMNJAqHOT0UzAEQJNZLfJCLa1k9zdGG0iN2RRIMa.QEtNmAvJ9Ou3GpBtEtFWADjkOiqBIMqkNdCJLX0S2ryIUWsMxGJCwR1yENdKj.Qx0J5oENdCNO5FTy0TAIGxLRjv2howkDjLROq1YbnhAJR25KVFEEDBflQQq5i.QiiVT03XAUcx7IRTkQTTs5rVkWsMZjnRI5kiDWjZYONRHhKUIxwDayECGI5mp.QP9g9MlHcSY4LDUcVLZLTnAiJxjt8ISxMZffBAJa1D9UAi0KRnrBQxgYEd1dG.QFQocWktCZGOaVT24lJEImDRbjvFjizENZEAq3FTSz3IIGI7gmGC1rSu47shU.QkhYUQkdNZCCC7R0pRA0i1LRjRBQQYgEdFVEN5sSwXpIEIFYZnx0oL1oVNRnl.Qks9RCB1rSEY5SlUt5ILbI1qSy2nTlWNHx9cnSh5gEEm6SqF1S24ZyUSQKZfb.Qnhg9oE8CdAmk7Ry2KVaWtJRjvjwgwgkd_qElJVP24k4FtjdbFKLHZftPjAe1.QknlqABjKSqVa8wm2LZnxFgRRrkdjIAIHkS2RUAYcP9IFfNE1S0NzQQQpFRHR.QlWMT2T2AcQJKZnxCwRBrktbhMlnMPo4VqFtEtcpSrWsS0U2RUSrH5apzyq5w.Qi2YnLDVsO0UBI1qENuEADX0Sm36AIcR6YafmArR0yEBUMHKZjvyYxe1kdlCD.QiEcW0tzQEMIVLOy3UAdzEdEmIEVLX2WqMqKN3TS2V6EUWvLZjMFQQSrj6N2C.QkLyEAEkrS0VY6UOrGZnvzigkakdeSEoYWT0YZ8USr6QVnikyNyWBYezkM2WH.QwlZQUsGZfrSQYk1kVGDNCTiRyQkAYa1LJvUkgw4kEtSEAjFMLuxngNuPHIgY.QVLJbflxgowkc_yEBxAT0TTAIKQKBivUV4sYENVVABRJR2ZsZ8qZ9w_angwR2.QplsS01EyQs3MZbbsC1exkNdKCJH1S23kAQKOLRjhNU7Jtk9ShIrGcSsVjIYc.QjdEGGNIZfIigYcWknluKy6NT0FiIcUs8Q?UoTyS02HzsYQJhitV0CKpEN8xI.QvMBXTEQ7N1EdFNEFkCS0yjAMSxMRnhrSoYYkd_alJmNT24mS4kzLZjhIQx0k.Qo7QjJhhLT23GbteS6YDTnlVT2VZAIGl6YbTmHNPaVERkYEtsZCCC6R0Y0QEO.QW0owaEd_SLhRTT0X2SgWOLRflRhRW1EdllEG1yR0VXZYkWNJTGiQQBnjM8FM.Qk2hEABEMSyyIUIn38Q0Gh5VT20G7IpWMZTjwxq5qk9tGFBi5Q2O2SEEDCZjv.QYVKEIm5YjjKkCS225BUMrJR?aEwZxsjL_BUMNRffExggUjHsNsYNRfnvT5ga.QEdF2AokyRqZMksYPKRbpsCMazE8xIAm2LSiY57QUrHRnjpxiFtkdupAnHMS2.QW5DEG38YXTEkDT20nBQMr3YfTgRKT0SITYOwIJmpyVYl1DN6MOOLRPXpwg5k.QE96YCC1STyYrSMKqLJjvyx4kYEZGLAEl7S0YbDIi4MRjrtSxwkkN2KVwoFT2.QmkCS2PmBsYx6YDZDDiS2NiAEEDHBmpFAaNzE9sREGXWTuPFBcWPMZ_cDQgwc.QZM0wm17InrpYNT0t0pgUQMxVnHRpFpEtV_ADSqRKYmIogYNRnZqD1izkNuSV.QKXVPiwiwYxkt9EAmTSR2TiIEGIKZjtQAKBvEdNqCHaVPk1ILUtEN9pAKYUTm.QIgSS1kMeaCjSsS0ZaEMOKJR3WHzhaxEd_aliYWTqWTAQWOLZnvLA5l1k9CdC.Qn5wQPigYOqZkIcmDt9RcZNRnxSkBSrkamFAJoFX0QkpQOt48SsYqMJSqLRjt.QkcmODoVbS0Z5rgUM4g9UiQ6NcNEJIMkNNuAoqFT2XmZMO1MZXhjggsojd_YE.QZNpipBQ5gykcEaAEDET0ZX6ApWMRHXnRgg0EM_5Mo3VT0zVicUOK5aRGSwsu.QS7AjvSRkOglBIQMDNmGInHZ?OCQJ5mDoMWUuMZjjoRQUgkN85CI5NT0ZIBUc.Q0MRXjoQQSxEtdRAJGNP04CQU1Dd_1OS7QbfDCSNymRYaxEH2WPo3MT05TZIY.QBQ40cEotqOixBR2WIjUQKLRjbKAz9sD9VCTqFRblqTYdxEs81OInsS0nyA4k.QqFUSyXbVMOs7AVpjjDT2VZctcQLZnr0mgcmkNWCfBCKNgxToInD9VCc1MZzE.Q2qCMK1L5CHBg4Uvj8taUPJxkvTDpoeEbO_AGHVT0MDJUOwKBbrxHS1kEdGLh.QV3IIIjxVECrMZ3WjQCGpE9jICByqS0S1AEEvMpWfGgiavD2KZWw6QiZLjCT0.Qr2jS2YqE6mZNZnrMj4RtEddmAG1iN2Wmha1j9VFawIZ3GiQwVvk9KRCFkqN2.QFtCZKhh5gaENTJAHW1OyZLY9iE6dGHq5VP0WmooqDduOQrHJjrpyxJvkdGfp.Q5IagoEdeIAkFtS0RXDMi2LRTjHgqFnDF2xCJGhmxIjBRvENGSEk06OexnSSt.QBxyS25X7IIG8wYdAEbS2ODBEiTNZ7UGig5mk9NCBDSxQyX3hsgz6AjTIR5MG.QENN6MFjqOQZVh4qk9tOlC0iO2zozZzkN9UAGZ9S2nyAMoZNZvSEAJNrk99UA.QCCiRsylKQaXMpktSwgNzkL1lAkTLSsZpDEIo6oQnuIFT0SoDZUNJRnx2Diex.QOLJfjIDDS1jjyICK94qKBxBR0y3pkaPJJXfIjDGzDNVFm2L5itP04NrkceKF.QENe6ENH0S0XrREcwMRbpHhQWvDpdZKLM5WTlAJJtENVJCjiKOMqBIKvD6Mua.QBwINtjcm_EIMZ?QDAUWxEd9FAmljS2u1QIMJGZjvGRYoeEtNaIH4EP0PFZwi.QsW0OeYJgRzDr1FCPKZfPFRhJnjd8JUtJJjlHRB5okdORAhDrR2VqCcWyMZ7U.QsgggWkXjpCuYVT213aos3MZjpSRxBzk91Gdj0iS2VKLFWtMZnxXkggWkdMhC.QjXO_e2MRjtGQ5IrE9NhOkixS2Zcdmi3MRzUGR4BvkdGbbIZVT0OkAEOuMRnl.QEduxSEEzR03nIocSMRDZpzZ9ukslWABC8W01YqEOwJFT0Q2BISxJBDdjQi5s.QLJBXnLQSxiEcsxUkyRRy2KNJGKJRHfnCCStk51_KI1TToOjIogXNBnhiA5Y1.QomNTyXLEsc1M5RRkgSOtEt8JABxIRuoDRMYy5wapp0LT05nAseRZRHfNDYgU.QlVETo5qaIMLGR3YL1JxikZGfFjTzSy3GLxmYNRbbs1Ti1FNVCJgDK5gEtrpG.QDF7KKOVSR0SSAkUN5wWTokET0LlBEMIHJzQHiBlyDdcpQTLBftNiYInEM22M.Qkw16Ai5FT0oSA0ez7QMCgY1S0RoysaQJRjtSl4i1jbV_IIL5yQGysm1E9rIA.Q0MJXXnSxosDd_SQ2MBnnGgRl1EdG6KHUSV03XSAEEEjS03JbVSMHh6Wkwooy.QNZ1S0XGiEGFKB?QCQSZzENWGBO4sSwWJ7UUtHRbhLwZJrEd2MCCn0S0OGiAj.QFgZNvkc2yCmIWTk36SVMsHRnfKQUavELe_AxKWT0R3ycWMHRjrT04geEcbdG.QkcGTXo20Syw1RgSMJB?UHQgh1EN2OdhjbOosAwsckbGHNoo0S0ZMLdYTKRbn.QjF7SyQ2IceVNxmryz4izk4jlInVUSq2GLtoX9YhvgDMT0ZsFgSzLRnxxHaW1.QrECkUPL5irTHxcojKuEIIMJPjOGiFxkMdGDL5UTcZ7kpkTMJjhFAJ1cEtFRA.QkslKbFH9S24Lk8mXNxGfJgwwqEdlyIBhBRyT5CRWzKJftUkaS1EbGKABzzSU) (by decide +kernel)
theorem p30107:∀ m:ℕ,30107 ≤ m→m<30607→Good m:=
 sound_run 500 30107 (dec `Q1hAN1kZttAiyrS0V36wq48YnVBWMT055LxcTbRPbrCgoo4MR7YKjokU.QTKxVlLA5BzE9EOCGkNT0TnqIoWMZvOGhQ5mEtsZEtHETwsEiEa274_cJp9OS.QR4bIGEDRThOByJvjUuEOLKZjlCg4Q1EdUlEC4EP0OToexld_anQzBOrj9dEe.QEUqNurzI5wkVGeMmDrRq3KbtYPJZHhvgooeEN2SHjTcOi44JV1kdOiKpHOT2.Q5bjdUL2ImttCFTu4EKIaZNZbfHQi9oEL8MEvZWTytjAcS1LJLREwqazk98dM.QlhJWvEd_KXBR7S0lhAccyLZbrRAUa1jYOiQv5IVGCRLOUKTYBjkttSXI1DS2.Q3oBQK4MpmtVBxAnE9diCoJOT250IMOINJmxKhiazEdGHHkVTTg4nKgiULZ7a.QEdGfDjDCT0QFCIMnGZjtUiAlokN2_GCSJR01HrIMONJ?alAi5mkdddGBD1Sw.QWaTFOM44RjKxoQ2Y70UgRJZjhDQxcSjaDJMI8INRghxS25qikUwKZPNBwqJz.QHFJjrGiwJ1jqLAOpLZHdBQQYqEd_OdsJNT0WSA0eQMZfpkAki1kNmKjM3bS0.Q5jAIQqK5RnSIpBjkt0UGHUWTyZJZEMv7YhlhRcOgiAQ9wktzQAhBsS0WojFE.QjyaSy2mysYS6YDDAnVT05rJwi0MRjlMgocqD0VGEQNZDTjQocqEt1pAs4MTe.QU3wN1kN_ICCTjS0Z8KdYZNRPVkxgoik9tOZsJtS2LzIEElLpdfBQwVvkJeeC.QlVNPiOVIErEdhMAj1jO00oRYSkNuODpY9S247QcUL7AVjwoMTaXmhcQLHZjr.QuyY1gENeVEBhZVwZ5LBO1bWT2ZbdWOpFZnVoShFrENUVICDrSi0ZSQKn0Q7W.QEjFTgUorFMHEJDZnQRtsk91xAjkqO0XrpsYEN_eCFn8S0YlhQSr5odlxUzO2.QDdGNIXdZnvU56gWM5YJZrBZR0ZsioaSNRfjOSok1kcGXBG0rO2ZSYFzEdclG.QsIZjtOgZ9skNtxMjz6V0wEiACDSJN0W5x8il9tyWAhyRrjdUBIMKBWjsxgcU.QDQKKzEccdEBa9Ss4LDccPLpOfuEJBnkt0xUqVrS0QzAgewIRzKBQgBlj8N6C.QEtzMAoEMTu2JcpauMZjnqxwizjt01OzLRfNkQQQKEd0tOCmkS0GRAYOyMJjb.QBgYgyEdmGVoXUS2VZzUSrHJbdKTz9gDrEOIyKRjv2pyFxkddqCn00OyZ3wYx.QzKZLLjwZl1kNuWGEFtS0ZsyIIn8QfPlFzS2VZ80e1LRnlOQa9gjFe_a0MpWF.QBAZ9iEd2CFl3kS0UIjsiyMRjtVC7BjkN_iEByJRmWnS0c2LRfjJhABzj8VNk.QZL1kkYN5mdFRqZzk9bdAGUzS013KUQtH5aryC5m1EdGfLl1LT2VojQKyMZvI.QOgYRzjdMAUvMRntRWApijxNyUzKp2YrgqFzkNmKFoGUO22o6ApE9UaChWMTa.QkcG?WkDySy0oBoYNIBeZrggIxkdN6UoU7Rg4KtJONMRHhGhKSzjHTEOLLRjt.QBApguE9l6KoaWT24nCoYxJZXjDAxElEdTEAOqFPyM0IgUkdGXGx6VP25bkga.QUkI4ex8YrSDG9OYXZQUgDXeSQq4Yllo0qS24rFFGz8YTPjgxR0yCZII3M5Cf.QqIRHTBQoguEK0UIhCtS0UpBoYuHZXlJ0I1ikd_GRrn8S0RWKEEK2oGbkyNTy.QB7FX2yoCBavINT2ZRAEGuHZerRjcizEt11YuoETs1hAYQM6Qfbky6R23CBEG.Q0obWzko1hMBUaS0QnKgSPJJnnpSRNrkNe2AEzBR0PX7gaTKRftEAad1EN8pC.Q4TRccZNZThKDCWtkduNCol0W05rNuCnnUTYP2IcezK5VRDgh9sjtNhezLBmr.QHEbSwVohIGpHJHPigIKxDWOCFnFZjv2ni1yjrl6wZNRjtsVRtoEt85CkVFTw.Qy5YcHiBDT2ZLVJeQLZjnyWYYQjauOUM9IzQATaSuynCoYuHZnxzlQBpkdjdI.QhCLS0UDRQWsIRTXKih1eEd2lGtJWT2W3C9m3MZrSFyokaE9jdAs3ETYyYjda.QOxw0qkduKhG0zS2yUAEMMLxGTmgI1mEZuMEkDkS0w2QoYULZLhOEUWzEcGvG.QT3QAKP5VP01IiEtEqtObnl7R2X6EhSPLZzQBQqVzE8rQCoXNTyxXAcU2M5ih.QxMZXbryq5iD9F_ISMJbnIwTavEd2ZCvJ9SsrDZgSKMZHPkg7m1kN2RAB0sW0.Qy7QfjiiiS0U2J8iZNBCRHxJWzjtleEsMZDdEgBpYEd2IAGEDOwXna5sDINFK.QJ5oGPDJNT2THCQKs44aljU7N00GYg1Ed22YKZFT2Xr0wgV9I_WDT6Sw4bdGQ.Q5CYY1D0NBKGIBnnRExI1kN2KVBxiRyTIBMIlFJndFx4wqEL1hEh0TSu4r9NK.QEN1UIDiJR05GBMIJMRftNhYUyEc81KJYcSU2aLEYUNZ7YKhxFvktstOGa1Oy.QHBiBnjMTZGMNZXnGCS5sk9MCfr2LO0yVQSrENeyMImbSKZs8ciYNZjvUiSe1.QEsEVCoqNP0xUQUsEbu_SGm8S2ZsskUsHZLfGyDGrkJ8xOBFrR04rNGGlGRXn.QGE9S0DRAsaP7oQZogySOT4AMm48gghCBpU25LNGOJmrS2XkJYOrJZnfsgIpY.Q2GiMMSNZXlNySWzj9rxO2MRfpwwzm1EdV6EF38S0M0IMIFDRbjIxooakd9tI.QkLWPwuFhocE1LREMY0SgzXaYQM34qQAixS24Kdpk1MRntUli5gEbjpOG1aSk.QjtFRgSNB?WqAxAvjslKizKJnvrx4m1E81WphkaR2VJUZSqFZHfNTwoYkMuGT.QDFMRGk5AmrFUTS2PGiwcP54AfKz6OwYmQxekLMdKGIVT00JEEQLN5NfMSbSv.QGGRXjODr9wkRuiCnVsS2Zq7cexLZftHQQMpEdddChEDS0ZLSMiZNRjv0ZQtq.QKKZebsABlcFNN_ahkDavEceNABUNT21Hr8gSKZLjswgUME9U6AGWDSE5KFII.QL1ggSE98lMMXUSw33JEULJBbjs0i1ckW_KHnm8S2YrEhWs3YHhiiRR05blSQ.QXbtdWTKZfKEwiFxEdtVAEkyR0SFCkcVLRnprjx9gk7UdCBiST2Z7ERKNHZHb.Q0MZjvvERi1jd0RaTLpenSUpaxE9dNAJnMTcRHTEWsHRzSFwQtYEtbIAFEDS2.QsEDGljJuAGoKZntQgAOxkdFNAvKOT25nZIQKLRbrLgIpskMGyAHF7R0FyIIm.QqAxggjpFecvJhmpvWQ1mDN_ZSOJZPTngpNzE9sZGvY9OqqCI8iDMeOILGJPj.QkX0O02VSxgEt0lOkWkS03aCJIo1QXhqokO0xmSkakN2eCiS6R2oiAEOyLJTl.QBQYR1Ed_ZGFJOTyUzQEKsHxJfslyFnEMeGHEE7Ry57cJSULZnvlwgwwkd_WB.Qk9l6IhRBR2RlJIKn1guOiDkS0YpLkauKRThExTezEKOuIEHUT2YqSIMZNZzO.QTMZXjFgQ5mkcEVAGo9S0YIKQQtKRnnRCStgks1pSJ38Su0XK8q3MZbrU3RJp.QL0gJvjNGqE17oZTm0yV0NWyEIokaS03hAQMzLJbRExRJnEddJCl0SS25ZD5k.QHgQtekN_6aDXWPqRoTQzj6UKOoFR7WJS6m1DtVmMTMRnxURqV1kKWaILW7O0.Qt4YijlnFT2VZ7waY9YbrKx8S2vmykUvMR?UmhxBlkbGVAtHNTyZstqi1L5Ob.QBbWT0vSAgaX8wdjwItS21ECIIFbZDdHCooayMRjjulRm1k7tuKsW1S0QnCUU.QGQg1ykdWGHULWT24K0EMpKZDfBgwkWE9ENAV7FT0Z3aQMKGRnlRSwdzEMN_A.QV5rgYPIZnrv2RJtkdeRGEEzR2YUZEMUNRnx3VUWtE9cICjnVTyPnZUcPIJXj.QEde_ENJ9S2TJjQavIZbnKQxBjkdmKCB07S0ZLUdgTKJfJBwQt0kpF6Wx6FT0) (by decide +kernel)
theorem p30607:∀ m:ℕ,30607 ≤ m→m<31107→Good m:=
 sound_run 500 30607 (dec `QuEaAlWMRThKBDSzDrqAY3M5pOFxxBl.QJVRnvUmgUSO5IlrQzSTyT0hQYz8ILhNCCT2xTAIQsJR?YkB7FlkNmCHN5FTy.QuWQkekstuEEHVT2xnLYiW9AjbniZS0VRAQWSNZnpzASl1Ec_iMFDET2XLEUQ.Q0JzRzDRWCSs7IbPFH8S2u2IIaPIhlxQQYexk91CHQ58OwZc1wcEsjMEoEjOy.QkNVCdBxqOgWlhskkKcpSs4VT23K7cQLIRnr00xRrk9MKAjWUSuRVAQcvMZnx.QBkrS2TVBQvYNB5SIRYm1kdNaCK5MPWyWhgkEbV6aOYVT2THLEOsHRThHD58y.QE91CTJ3DS05TBQWy74ctQU7R25XDJMSKJWpM1jezjsjIKLGRnbLhihzkl0ME.QPUze1D99UMKHRLjPmgUUja9VQqGBjtsTYQik6F2GPaWT255QEGkHRXpwG7Rt.QTLZftRna5yEd_MCCzBT004LkWt3YTblkNTO2nKogy6QfJjiJTq5IbkgRNRfn.QEL8dGrHVT2LURQSLMBnTmRRJ1jctFIVLRnGBwQxoDH_aHq3YDVh2TT0XbC8k.Qk916KjyETuzmqwsZNRftS4BZ1EMbFAC2DT0ZcFaiTLZnpIwSazF9UREAzJxu.QFUMT257bQMPIZivWSxJnk9chED2FTGZsdliyLRjjsQISzkde6CBiZOyyVQAt.QlDqVsZMaIaXcWTs4bEdawKZnpvAK9gEdG3CETTS2XnAcavKxWntk4IvkqThI.Qw34ZzEtlKAqZVTuY6LhiSMRHdEQIexkZ2WGCEDSw57DIGKGR?KjwwoskdkdA.QumRavEtcJAMItOOXVyIzkYslQJqFP0ylhoWEN_IAFTbKylBRR224QsaUMJfl.QEdTNCqoNT24bscYNJpFTBwhJvk89xAjjEP2z3SJpkrlCHBSZR0Z5TtaSLJHh.QYZaIITNZffskci1ENkpMuXEPu5FIZxk9EeAoFzNwLS4Q1j69EEFMRXdMzwcW.QELFKADXFT2ZsL9gScRftVSIIQKIZfpKTIFrENeRCLWbSY3mKYaw6Y?IjB7Sy.Q5oA0cQMZXZmgYUUj89dEk0o8an0iSyTJBIkT9I3SoAFT2uRAEaONJivN1I1m.QUMhGfqgzexEduiCBBBR25aMlUOLRnpTzBizEstpKMX8O2PlQU1ErTRAl0bSu.Q48QfrjziN0NzwgikduObCVNT0YHKESvKR7YIgQezj9lJM3MRHfDgZJzDNuSS.Qvla5mkcbRAhZWT25JEwaRKBmQjQBBxEKdWGiEFT2QHDFKoERXGiQI1kDBbdU.QWIyIKnHZXjviQ5mksEiEh1MT0zoSESTMZnOlhAxck8dKdJokSm26ClUtHxmn.QC0kO2Vax8iEH2yMlkaRu56EhYNKZPlsQ4ogjZdyOoGBbruAkWtE7zZIs5NTM.QkCUT2ZMDNIIJJjtkxJWvj8jdOQ9IfbhyBT041JMUtHZjrszi1mj5MqMS6oIf.QY1Qsc0MRLhHSrezkNGZG0aWT044CIIGHBnnvhYNrktFFAG3rO0tDJIckLOeC.QOYWTurzIoau3YPlEGWT00JqIMoURfMiAgUQUNZ3UpRBNpD4tJCD0wmXJF7S2.QYYZomEN6UGoErSyZLREKMXZjtVIJMWPNBLjPFUexD0tKHtKZPboRZSzE9stI.QPLRnjvkBBpEtNaEB0yR0WZLAjX8gWlsQST0T3Ace2MZfPEwjazks95Qs2FPI.QZMtACDk6ScZbdIOp4Y7IjENPm3GQxikdWqSyqNP2PRwooEN__KqoFT25LCoa.QQJZjdGQYNrk8UGRjDyN0OTAavjQkpWtHRHZJQJtylN_KjE5kWzkdNyClETW0.QIYkSKSFCgWvKZnty1BVzkMOCDmjSS0R2qMMKNZbjQka1okLEJChDUS04LJIc.Qk41iCJGsO2OW4soE9t6UM3rOwLCocoktkVChRKT0RHKIGuJJPbBgQtikt1xO.QXNRPlN0h5kENyMAhHNT2TZ8IKmGR3WJRi5ikY_SfBxoQ2mhIgWxMxajPiKKp.QZ81Vaw6Q?Wky0S05raAp1MRjjQgaRvkc_mKkJ1S0wXJIKHFRfnqESZvjLlFg.QYNx5WqDpcQEd8tMnGVPSYoRMokd_iKLmDS02IsYeULZbrUTgizkkdmG0KOT0.QzLRHdjwiBpk9M6KCSUT0W4bZYYdZnx2akUSQMZXVDRIRxENLZKN4sS24p8xo.QUjAYQtHRDXCQwwqEb81OIIOPmujgUqkL9xSE1iR0wjRIn0LZTlBQzNrjssde.QOmREMn3YilFBiOy3K4Nxky1OCsmEPiXrCBzk9hMCDEkS057TtcV94GZDWDT2.Qy5Y7YlgsOuYpJwmlttSlvHtm1kd8ICCkNTyVmJUYRbR?cLygJnV7YPPjDST0.Qz1Z4mW8YmxNRLSY5pCkcxJZGbDRgYskJ_aVFWWP2ZMwwokM8UCmFWT0Z5BEe.QmwgcYDtlGHZNRnlLhJpwELV2MjDSR24WKYUQ9QmjPyLPO1mIWtk9lGZDzqRc.QVZLNKqFJnbpyRtYkL2WhhDDS0P3aQKmDRnvUwpFpEsMdCn0MT01X7EMMKRvO.QB7VT2GRAgkW9oSnHRzS0Z8zJQxMZDZKyBFnEdyEAkDSTy03CIQq2wgKAzzS0.QOw4ockdmCBkEETuumSUOpGRHVEwJ1okdWOCvqFT05TBokZNRnXpQQwckddCP.QE9slCCCLSy13ZIKHGZndsQQkmEtFVGM3TTwT3REKr3oBdtzLT0yYisauHRLf.QPIZbdpT4NrEdclMqmFTwP2KFQtIBPfsURxoENktCiULS0V1JEErIZjhIgAxg.QEdhEABDkS2xHbBjW8QPTBiiS0XaEFErGZjnqkTWxkc1lOEj7NGVXbBxj8hIW.Q3KMQMUNRmntgKKvkLWVAkqVT2P1JcQL54ipgENPaOVJ5ukNm6OE0SO0sESMQ.QGlFT0YaLQm38YjOGy7S0TTBEG38gVPkC6R20nLUeyMJnlFgAdzENWlEkTSS2.Q5rdBr4MRnnNRgwgkdbEAnF7O0OWwBvE9FmIiBpQ2zUBcgULRnXHRQoeEd6YA.QMyZ5oEdUhELHOTsZbt5eYNZXnIwsavE9dGdIWsO0z4RMIjasBg38Y?UnTaR0.Q4MZnxXHCm1kN9QGBSBTw12IQUu3I9UJRiR24mAMII4QTDATaR0XlA8g2LZnd.QY9QXjPk0S0ZcTouZ9YXhoHOPGNUhQzEslKjL3rS2Z80NcP5YDXAHWT0OkJQo.QTnIpgE9tOZG4ET0YJMVSPIJTjCARVzkdkhGrJ1S0zDJQMHK5xMExYZ1jEcdI.QhxZN0oh40ykdlaAM5sS01XDIYNHRXPDhRVxjckdItKBfrjgDKxENeuMxZWPw.Q3X6scPMZnxyHMexkd0UGhVzOSWa8k0kcE6EmW9S24bJMIKKRntSgxVxkMV_a.QL2ETsVUZQqXM5SdDgJ5gjtdBMtM5WnMRQUwELcIAvJ1S2ZbsQSP6gKjGzbSw.QW9YaXEY0OeYZMxyjLWGGnLZnhJA50yEstxQOcWT0Zoa0e1LJmv12iV1kNdmI.QEtKJAqF1O21HaUMDWtZKoHxafGAZe1jnENQNHRLZkw6FtkakZAiTTS23J0Np.QDg440kZiMCq3kOu5rxErkYG7MDoMPs5LMA1kNuqMlm0SuYXAguZNRDTmQI1y.QEUeuGEl7SyXIDkcRMZnXKQoBrEdEKCVLOT0Zc1JO0KZnt1lg5gD70hGVLRfX.QRnTOvjJ1lk3MZmnRSi9ok9dFABkaNyYnyskDd_hEJGZbrGiZWzlNd_SBS5oY.Q28oabEHFT0WYjNMo1AhprgrS2lhAQYOIRXpqgCKnEt81CEjyR2Zc9FKpIZjr.QLLRjtQVhezEtbZIt3UTy0JsIOqFZftVkg5qENUhEnnFX04rtBGOqVT2ZkIEo.QTVCIIIHJDXoiBxkENZICixJTY4rRUMQMZfpTwR5eE9SdAI5UPaznSMvjdGmM.QEYmVCEqNT0SHCwa3MR7SCwpexkdE6CNHMS0Z0BMKuHR?Wpx6FnEsEuCGkDS2) (by decide +kernel)
theorem p31107:∀ m:ℕ,31107 ≤ m→m<31607→Good m:=
 sound_run 500 31107 (dec `QEaW6QF3bS0qE6MOI14_IgRBS0XopwgyLpSHiwIazkU9xOImTT21IkEEHI.QYWyMKuMRvQDg4skjFyAQJ7APjHCKRw3GJIKn3YDfNS0SwZMlZWxJZjnJ06dz.QEd0dGkCzO2Y68c1E9sxAmm8S2x1BYQJKRblqRoE1k9MmIokiW0x2qAImDDS0.QGFzNqzFZQUjceNIGKBSVphgowkNuhCkyFT0xnzIrWNB7OFxggzldGDdgScSr.QD9M6YZNJfnQXKKtEstuGFkDT04XDcSVLRjnIRSWzkNW2WG5VPy35y4oktNCH.QtVJpYD7daOKHRbKkQxYzEd1ZAGU7R226zIWO5ghnxQUS2ZYBEEKNxNRDQAlq.QU7YfpPmkSm5KFMQ484mlsgETs2RAsa18YHNggKW032hECGmzS2WZ0JKPMRPf.QuGjccSKZDRGRJpiD9EVWMLRzWHR4dzjW1tClFRrQFyLStEbdqEjC7RyZ8VJn.QQMJDZKwJtoEtdCZDz6R257EkUMKRmxLQYQUjdVBOYNJjvy2IpwkNFFAkDDS0.Qlwo4oEd_uAkCTT01VJkcRKJXjLgBpgkbWeIMH1SU5Ldlaw8YmVHhET0wEJQO.QrLJTlKka1qkM8pMjmrSy5ri0uZNJXpTX7ZvDR_VCm1IMdDhiS22KLFGoERjb.QXbaEMZ9YnRBhKSy2KNZQp4YHTiwhR0rjBIQqHpOfnBLKpEdGLZMYsSw04TQQ.QEd_ahEXkSyHTZUSLGZfrwT0izEsVGFEWcS2PXroeSMRHVkQ4JzkdOZADyET0.Q1GLIWwoYrGtKZmx1C5h1Dd_hMLMRnvswwBnEsE_EPqFT0Zbdla1LRzUnQa1c.QO5sO04rY1ykcOiOIGET25bDIUMNBXhvFUSvktrdAGl8Sy3lJIOq1YbVGiCTw.QUpCdSONZjICgAOtEN_6ahhST05qbMt3MR7SDARizEMjMCMbWP0v2aUwEdG3G.Qz7YTfoxDS05L8tYuHpelKxJOvkcVhAhTaR2VIBIOMJRjvvCZxikN_GRjDqR0.QuXET00pCEOrHZThsAte1lcGfXBBJ1ck9l_OE1iS01IEQQNLZnxNRQkmDByQi.QYJUskEsFNAOoETsZMLIOKMhRlNAMWtEN8tUEnUT2ZsMmm0MRnvEgyJ1kNuCb.QEbNuMqHcS2VZ0FOJFRjvsACGnk91WXKo8Sm3H6QULKhghLQgUMEnlODl18Oo.QnyR5kk9UyAGUiNuNUAtcDUuSFHMJnrJhgU0kt6EAEEjS05mJcUNHJmPFBsax.QRNZnrxzANtENGuCjkSTqIyQMQpMJ3YHDpkijdlOLxKBnxvk4Ixjdddi0LRff.QKI5WjPCzBjld2SnMS5kylM_OTAo8izENW_UEk7NyyhQUckN2WCRJVTs0J7II.QGg580k8dmOn20S0yVJcQKJRnfBQxgiENuSjGZ9S0PWJQgV8AKjoTTS0ymqIQ.QMn8So5nKQSL9gCbhxST05rEKay5QHHAoEPsRnRA1E97ICBBcSyZ5qQMMHRfd.QvQY9ukqlMEh1LTsYq8UkzKZjjLgYUokHeGHClrSKWpAoi0MBetQHrBnE81xI.QLUzRs5rRMMq6QLXE0qN2ZIgB1DtdOELGJjt0GJO1FNW6CgRKKpjddGXNJRjv.Qka1xMG06R04rVSSzKZDVoTY5eEZ_lKKJFT0X6jEIXMxKjjQhBpDbeEGk8Qnj.QUMxePFQYItkd_WCFVzR0YKTEGFGZ3QjQiJ1kMsZCu6NTq5bEQMtKR3Wqh4gY.QpAaBvD90JOULBjpEgQRrkd2UIonFT0OWRMOpMRnrKxItqEnkhOCXMTuyGCQK.QODaOyyDI4ojMmhiyMRzOjwgR1EdeuIplrS0ZcAIKRMhmtVZwEpjrCFMIIRXX.QmRAgWQcZnxz4LQUOMR7YpwjWzkNeKfrLWPO205ggEMG_GF06Ry47REKU9Qbj.QktV2YLmTSy4rlJUtHZnnQwZl1kHMNCpHtS2ZM9JWSLRbjQwgcUEt0hOhT6Rw.QvL5ShOxowmkddEAI2UT0xXh4ewIZXbpxAKpE9rZCBBTT04oIEIFKRbTkhCn1.QkQQUQk9xEAGF7SiwjhAvZNZ?csBpoWkIm6MCXUPESYQ5uEdu6MnFrR2RoAEU.QDtNSKTKpctxES1ikdmKDEk7S0ZpSQauKZjnLwaSvEtEiGPJ9S0ZMzYUQLRzO.QQ3CYQKHZftsD0m1EsbFAj3FPmTXKKrjIUJMHYZXpTHQJp18AcPBh5Mkx0AGp.QktFmCBBJPW5bkYkkN7QAEaFTeQ3RIKpFZbVIgRWvEIOqAHW1W2ZMkAEkzsSu.QLTgYYEdV2IPaNT24rlZOIIJiPDQ5FzENuSFCkDOi1W6gsjdMAGpMJjnDgBpk.QkNG_AHZNPqJjoNpkdmyMu6VT0TVaQOpLx2YITZBnk8KJCDCzSktCJQKnGRbr.QIVRLdsURUOLGZrSHgJpykMTZGGEDS23YAEKx642KijUT25LcYULKRjXJBS5g.QJnsSy5JqQcPZZntV6Y5kWMRPfORJ1kDkjlazMZTfuQxoWEWlVEGk7R2xGZII.QzYBEgSMZHbCQx4wjkjlIOIZjtSUQtYkb_KDK50S2XXThgXNRbpMxwcmENlpS.QuKBDdt1SezkAbJAQqFT2V2CZYOI5ebkwxJvj8NOQ2MRjtHQLWxkNdpGDiBR0.Q0LZjPEhhRvksVuOBSBR21JBYaPNRXXBA5EtldGTfjRB1gEdulEjkCS00pjUS.QG3TS0VXTpg0LRrQGxrezE9KdAr3UT2N1IEY2LxmZKAZFrEF9YCmkUTwU1IgY.QCUNTwxFSYOqnQzMnKZnfNQwwkENVNCCqFT2ZqBEm06I?GiyBPuW544sEcEWA.QmAr5okd_KfmzySmRWh4gTKJHViQYi1Edd2YPItSu2pDta1LRVpSIpUzEdG?E.QCFNPmYISM0DtrQEqMxCLDAiJ1EtTRAonMP2PiwwqE9dVAF1ST2zlAggyJp2O.QEtUEArmbS2slBEMs4AdMFEET25pLUMpIRThGSSFzk9F6AtZWT0yYzcYv4QnL.Qk9bpQFUDS0FSAIKImIUbkyoOdMF9S0YJkMKuLJfdlwQOrk7t2CHncO2yoxws.QhRJTs14DFImMRbpHz48yjaMdi1LRrQBww4ek8tyCF0iR04rsZgWNRgtR4g9u.Q3YagmXMRbjOiwJ1DSzUQZN5WpSSIVzktrFAhCiSwvECQQqJZnlGQJ9ykb2VA.QkN_KPiDSRa3ILIILI5hnvUSxaEbOZCKqVT2XblQQKKRbrlwyVzkdGfhK38So.QNiFPyXHocqkKLREuX1Oy5Kh4iEdO_aCE7V2R4jdcPIFTwXqh4i0MhIftRgYS.QDXNJGOIZLhrUa1cE1UeAnkiS2Yb8JiZdRXpNFZcSzKRjfOVqBrk9UhErmcKI.QLGBbrmwgwukNmuIu3MTyXqLYe0KJTnv0aWxk9dKXDSBT052RYgTMZHZFxBle.QDR9xiTNRHZJTa1eE7xQEqVbO0ZpQ0eF9dKdtHsazjtUNOp1IvSkgVT2W2KQU.QLG1S24ajggyJBHVpjB5mDH1lOrGRTlQX5Rxkb_WptpFT25JBwk3MRfhNGBlc.QULhaTBAZF1jitZUMNRnrygqVvE41IAHYUOM5BgYeErdICiDaR2y4DRMp3Inr.QTYikYtMRHVIgy9wjicFayLRzSEwgkel9lOhvH9i1k9FRCN6NPeojQNvjN2_k.Q4oRkYxJZPjKhQxkENd2KwYWPCtRIQoD9zUCv4QhdtU7N2qjJIOE9lmCHFFT2.QrWJ?WmCAGl27IxUBiaN026IEpkLrIAHGkSyzYqom0MRPlIg4kUkcmaCqXVTy.Q1nC1izKRjtOAUW1DJLJKNJBLbFQ7FnDllJEEGRbpmBxoWEtTVEFzyR2SGZMS.QrHpirQBaxoEJd2GBCSS2X68ZWx5Q3WgB1S2V5TFayJReNiQAi1ENduMxpNT0.Q2ZcgeYNRTlkBaStksjlOl08O0xUgYcEdbNADUjS22KJQOp8ADboU7S0X6UOO.QktM6MoVzR01nKpeVbZjpvSgJtY9YNbp2LSm0zAseVMZnxFhgYSksLRElVWT2) (by decide +kernel)
theorem p31607:∀ m:ℕ,31607 ≤ m→m<31741→Good m:=
 sound_run 134 31607 (dec `QFttKjAzh5iD9sQUUNRPTDwi1oE7jpIhCDS2uiIkizLJnRkxLazkt9ZCBRED.Q3ZbFn18AzMkyyK22Q8SyYbtcYOJRflMApYOkN2WpRJ1Sy54S5oVNZXXJiAK1.QuHBdtvTaNvk5lOEGEzNu4JwM1ENV2IKYkS2tlIIMKNRLdN0Lavk0tGLhDaR2.Qk9lEABjyW056SNMKm7NoKkJ8gE9N6OiCTPIUFYRrDtiAOw4QPlHzSS2sCZoY.Q2qEIKLJZfZJEa5sDNqQIIHZjhqzqFrE9bdGCDKO0SoScgkttKdoHsOyyFA9k.QE96ICG37SwZXJUY1MRCbGgB5ykdkJAG0SSY4LVNv4MZLhqy4EnE8kJCsXkS0.QLLZnrvEZxeEdddCMqVTw36EiSqFRKjIwgoiEdeaABVWT2ojRMYwIRftDBpY1.QqUgZ1kb1xEn2MTyxEBQKoIRftHhg0okN_aNmEMT01ZDMUL9YjnGCSS05a0VS.QsKJftU5YazjNmMSNJRDRHibm1DcFqGzLZjv0ELSxFdeGhij7JrkdGTDljSOq.QHUUS0VnqYSLGZnTkgpBjlcudCAxB5sEtrpAkXUSuUZjxm3MRfrQhaxcjdm_Q.QyIzsY2LR7Yqh7BlkNOaAlzqRyX78ccSLRCfNQg0gj8Nim3MRnvICBpgka2_C.QBirS2X6bYONNhSlRAyNpjrd_EvLRThsTiJpDNWCSrI5UpxghBvk81lGijVT2.Q4TBkWuLZblNUY1ukchEAFGMS2YbTMOqIhmx22pF1Ed2CBn0ST0pDBIc48IDR.QCjTS0Y7MSQtLZblkRZxyk6d_cG3LO2R1YweDUdBEx7QjGhgIX20pLBaTqVTG.Q5IrQmUNpGfOlIWvkN9QEj0jSkY1J4kWNZXnHTgwojVGKKHIRjtukZBjE991A.QLGtKsVXqW0YZEOGo0qNwT2AKnEnM_EnWsS2R2yIawKhlnNQB1sEd8QAkiBS2.QJzY8uk9xIAETWTwYojcQpFB7asUB1cDdG3azLRbXCg0ezltl6WFW7JvE9lyC.QF9E_cFzRxkjtUEMoI5mbpCJWtk8NRGIVFT0QXyoa1MxSfKhQtek98tGso9O0) (by decide +kernel)

theorem rangeAll:∀ m:ℕ,107 ≤ m→m<31741→Good m:=
 glue p107 (glue p607 (glue p1107 (glue p1607 (glue p2107 (glue p2607 (glue p3107 (glue p3607 (glue p4107 (glue p4607 (glue p5107 (glue p5607 (glue p6107 (glue p6607 (glue p7107 (glue p7607 (glue p8107 (glue p8607 (glue p9107 (glue p9607 (glue p10107 (glue p10607 (glue p11107 (glue p11607 (glue p12107 (glue p12607 (glue p13107 (glue p13607 (glue p14107 (glue p14607 (glue p15107 (glue p15607 (glue p16107 (glue p16607 (glue p17107 (glue p17607 (glue p18107 (glue p18607 (glue p19107 (glue p19607 (glue p20107 (glue p20607 (glue p21107 (glue p21607 (glue p22107 (glue p22607 (glue p23107 (glue p23607 (glue p24107 (glue p24607 (glue p25107 (glue p25607 (glue p26107 (glue p26607 (glue p27107 (glue p27607 (glue p28107 (glue p28607 (glue p29107 (glue p29607 (glue p30107 (glue p30607 (glue p31107 (p31607)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem lowH1 : OMA.R_oeis_a130012_R1_H2_R1.H1 := fun n h1 h2 => rangeAll n h1 (by omega)

theorem lowH2 : OMA.R_oeis_a130012_R1_H2_R1.H2 := fun n h1 h2 => rangeAll n (by omega) h2

end A130012W


-- Step oeis-a130012.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a130012.R1.H2.R1
-- Credit: @mjkang-estrella

namespace OP2U


def tri (n : ℕ) : ℕ := n * (n + 1) / 2
def pc (n : ℕ) : ℕ := (tri n) ^ 2

lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 : 2 * tri n = n * (n + 1) := two_mul_tri n
  have h2 : 2 * tri (n + 1) = (n + 1) * (n + 1 + 1) := two_mul_tri (n + 1)
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

lemma pc_succ (n : ℕ) : pc (n + 1) = pc n + (n + 1) ^ 3 := by
  unfold pc
  rw [tri_succ]
  have h1 : 2 * tri n = n * (n + 1) := two_mul_tri n
  have hexp : (tri n + (n + 1)) ^ 2
      = (tri n) ^ 2 + (2 * tri n) * (n + 1) + (n + 1) ^ 2 := by ring
  rw [hexp, h1]
  ring

lemma sumCubesRange (n : ℕ) :
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) = pc n := by
  induction n with
  | zero => simp [pc, tri]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pc_succ]

lemma sum_Icc_cubes (n : ℕ) :
    (∑ x ∈ Finset.Icc 1 n, x ^ 3) = pc n := by
  induction n with
  | zero => simp [pc, tri]
  | succ n ih =>
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (n + 1) ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnotmem, ih, pc_succ]
    ring

/-- exchange: remove `insert w (LX.image (m - ·))` from `[1,m]` and add `HX.image (m + ·)`. -/
lemma exchange (m w k : ℕ) (HX LX : Finset ℕ)
    (hw1 : 1 ≤ w) (hwm : w < m) (hL : ∀ x ∈ LX, x + w < m) (hH : ∀ x ∈ HX, 1 ≤ x)
    (hcard : HX.card = LX.card)
    (hsum : (pc m : ℤ) - (w : ℤ) ^ 3
        + ((∑ x ∈ HX, ((m : ℤ) + x) ^ 3) - ∑ x ∈ LX, ((m : ℤ) - x) ^ 3) = (k : ℤ) ^ 3) :
    ∃ S : Finset ℕ, S.card + 1 = m ∧ 0 ∉ S ∧ (∑ x ∈ S, x ^ 3) = k ^ 3 := by
  classical
  set A : Finset ℕ := insert w (LX.image (fun x => m - x)) with hA
  set B : Finset ℕ := HX.image (fun x => m + x) with hB
  have hinjL : Set.InjOn (fun x => m - x) (LX : Set ℕ) := by
    intro a ha b hb hab
    have := hL a ha; have := hL b hb
    simp only at hab; omega
  have hinjH : Set.InjOn (fun x => m + x) (HX : Set ℕ) := by
    intro a _ b _ hab; simp only at hab; omega
  have hwnot : w ∉ LX.image (fun x => m - x) := by
    intro hmem
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
    have := hL x hx; omega
  have hAsub : A ⊆ Finset.Icc 1 m := by
    intro a ha
    rw [hA, Finset.mem_insert] at ha
    simp only [Finset.mem_Icc]
    rcases ha with rfl | ha
    · omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have := hL x hx; omega
  have hBgt : ∀ b ∈ B, m < b := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    have := hH x hx; omega
  have hAcard : A.card = LX.card + 1 := by
    rw [hA, Finset.card_insert_of_notMem hwnot, Finset.card_image_of_injOn hinjL]
  have hBcard : B.card = HX.card := by
    rw [hB, Finset.card_image_of_injOn hinjH]
  have hdisj : Disjoint (Finset.Icc 1 m \ A) B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    have hx1 := (Finset.mem_sdiff.mp hx).1
    simp only [Finset.mem_Icc] at hx1
    have h2 := hBgt x hxB
    omega
  refine ⟨(Finset.Icc 1 m \ A) ∪ B, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAsub, Nat.card_Icc]
    have hAle := Finset.card_le_card hAsub
    rw [Nat.card_Icc] at hAle
    omega
  · intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h1
    · have h2 := (Finset.mem_sdiff.mp h1).1
      simp only [Finset.mem_Icc] at h2
      omega
    · have h2 := hBgt 0 h1
      omega
  · have hsd := Finset.sum_sdiff (s₁ := A) (s₂ := Finset.Icc 1 m) hAsub (f := fun x => x ^ 3)
    rw [sum_Icc_cubes] at hsd
    rw [Finset.sum_union hdisj]
    have hAsum : (∑ x ∈ A, x ^ 3) = w ^ 3 + ∑ x ∈ LX, (m - x) ^ 3 := by
      rw [hA, Finset.sum_insert hwnot, Finset.sum_image hinjL]
    have hBsum : (∑ x ∈ B, x ^ 3) = ∑ x ∈ HX, (m + x) ^ 3 := by
      rw [hB, Finset.sum_image hinjH]
    have hLcast : ((∑ x ∈ LX, (m - x) ^ 3 : ℕ) : ℤ) = ∑ x ∈ LX, ((m : ℤ) - x) ^ 3 := by
      push_cast
      apply Finset.sum_congr rfl
      intro x hx
      have := hL x hx
      rw [Nat.cast_sub (by omega)]
    have hHcast : ((∑ x ∈ HX, (m + x) ^ 3 : ℕ) : ℤ) = ∑ x ∈ HX, ((m : ℤ) + x) ^ 3 := by
      push_cast; rfl
    have key : ((∑ x ∈ Finset.Icc 1 m \ A, x ^ 3 : ℕ) : ℤ) + ((∑ x ∈ B, x ^ 3 : ℕ) : ℤ)
        = (k : ℤ) ^ 3 := by
      have hsdZ : ((∑ x ∈ Finset.Icc 1 m \ A, x ^ 3 : ℕ) : ℤ) + ((∑ x ∈ A, x ^ 3 : ℕ) : ℤ)
          = (pc m : ℤ) := by exact_mod_cast hsd
      rw [hAsum] at hsdZ; rw [hBsum]
      push_cast at hsdZ ⊢
      rw [← hLcast] at hsum
      push_cast at hsum
      linarith
    exact_mod_cast key


lemma contrib (H L : Finset ℕ) (m l : ℤ) :
    (∑ x ∈ H, (m + l * x) ^ 3) - (∑ x ∈ L, (m - l * x) ^ 3) =
      ((H.card : ℤ) - L.card) * m ^ 3
      + 3 * m ^ 2 * l * ((∑ x ∈ H, (x : ℤ)) + ∑ x ∈ L, (x : ℤ))
      + 3 * m * l ^ 2 * ((∑ x ∈ H, (x : ℤ) ^ 2) - ∑ x ∈ L, (x : ℤ) ^ 2)
      + l ^ 3 * ((∑ x ∈ H, (x : ℤ) ^ 3) + ∑ x ∈ L, (x : ℤ) ^ 3) := by
  have h1 : (∑ x ∈ H, (m + l * x) ^ 3) = ∑ x ∈ H, (m ^ 3 + 3 * m ^ 2 * l * x
      + 3 * m * l ^ 2 * (x : ℤ) ^ 2 + l ^ 3 * (x : ℤ) ^ 3) := by
    apply Finset.sum_congr rfl; intro x _; ring
  have h2 : (∑ x ∈ L, (m - l * x) ^ 3) = ∑ x ∈ L, (m ^ 3 - 3 * m ^ 2 * l * x
      + 3 * m * l ^ 2 * (x : ℤ) ^ 2 - l ^ 3 * (x : ℤ) ^ 3) := by
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  ring

lemma digits_sum (b t : ℕ) : ∀ J : ℕ,
    ∑ j ∈ Finset.range J, b ^ j * (t / b ^ j % b) = t % b ^ J := by
  intro J
  induction J with
  | zero => simp [Nat.mod_one]
  | succ J ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]

lemma geom_two (J : ℕ) : (∑ j ∈ Finset.range J, (2 : ℤ) ^ j) = 2 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; ring

lemma geom_four (J : ℕ) : 3 * (∑ j ∈ Finset.range J, (4 : ℤ) ^ j) = 4 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma geom_eight (J : ℕ) : 7 * (∑ j ∈ Finset.range J, (8 : ℤ) ^ j) = 8 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma pow_two_mul_odd_inj {a b o o' : ℕ} (ho : o % 2 = 1) (ho' : o' % 2 = 1)
    (h : 2 ^ a * o = 2 ^ b * o') : a = b ∧ o = o' := by
  have key : ∀ a b o o' : ℕ, o % 2 = 1 → o' % 2 = 1 → a ≤ b → 2 ^ a * o = 2 ^ b * o' →
      a = b ∧ o = o' := by
    intro a b o o' ho ho' hab h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h2 : o = 2 ^ c * o' := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases c with _ | c
    · simp at h2; exact ⟨by simp, h2⟩
    · exfalso
      rw [pow_succ] at h2
      have : o % 2 = 0 := by rw [h2]; simp [Nat.mul_mod, Nat.mul_assoc]
      omega
  rcases le_total a b with hab | hab
  · exact key a b o o' ho ho' hab h
  · obtain ⟨h1, h2⟩ := key b a o' o ho' ho hab h.symm
    exact ⟨h1.symm, h2.symm⟩

/-- sum over a biUnion with a classifier. -/
lemma sum_biUnion_cls {ι : Type*} [DecidableEq ι] (I : Finset ι) (G : ι → Finset ℕ)
    (cls : ℕ → ι) (hcls : ∀ i ∈ I, ∀ x ∈ G i, cls x = i) (f : ℕ → ℤ) :
    (∑ x ∈ I.biUnion G, f x) = ∑ i ∈ I, ∑ x ∈ G i, f x := by
  apply Finset.sum_biUnion
  intro i hi j hj hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((hcls i hi x hxi).symm.trans (hcls j hj x hxj))

lemma card_biUnion_cls {ι : Type*} [DecidableEq ι] (I : Finset ι) (G : ι → Finset ℕ)
    (cls : ℕ → ι) (hcls : ∀ i ∈ I, ∀ x ∈ G i, cls x = i) :
    (I.biUnion G).card = ∑ i ∈ I, (G i).card := by
  apply Finset.card_biUnion
  intro i hi j hj hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((hcls i hi x hxi).symm.trans (hcls j hj x hxj))


lemma pv2 (j o : ℕ) (ho : o % 2 = 1) : padicValNat 2 (2 ^ j * o) = j := by
  have h2 : (2 : ℕ) ^ j ≠ 0 := by positivity
  have ho0 : o ≠ 0 := by omega
  rw [padicValNat.mul h2 ho0, padicValNat.prime_pow]
  have : padicValNat 2 o = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    omega
  omega

lemma opart (j o : ℕ) (ho : o % 2 = 1) : 2 ^ j * o / 2 ^ (padicValNat 2 (2 ^ j * o)) = o := by
  rw [pv2 j o ho]
  exact Nat.mul_div_cancel_left o (by positivity)

def FSl : ℕ → List ℕ
  | 0 => [7, 11, 25, 29]
  | 1 => [7, 9, 25, 31]
  | 2 => [5, 15, 17, 35]
  | 3 => [5, 7, 27, 33]
  | 4 => [1, 15, 19, 37]
  | 5 => [5, 11, 17, 39]
  | 6 => [3, 5, 27, 37]
  | 7 => [1, 7, 25, 39]
  | _ => []

def OFl : List ℕ := [1, 3, 5, 7, 9, 11, 15, 17, 19, 25, 27, 29, 31, 33, 35, 37, 39]

def SRl : List ℕ := [21, 42, 43, 45, 47, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 97, 99, 101, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114, 115, 117, 118, 119, 121, 122, 123, 125, 126, 127, 129, 130, 131, 133, 134, 135, 138, 139, 141, 142, 146, 150, 154, 158, 166, 168, 172, 180, 188]

def sT00 : List (List ℕ × List ℕ) := [
  ([21,42,45,47,51,53,61,63,65,84], [21,45,47,51,53,59,61,63,65,75]),
  ([57,75,89,94,105,118], [42,86,89,94,105,118]),
  ([21,42,45,53,55,65,77,84,90], [21,45,53,55,59,65,75,77,90]),
  ([57,67,71,75,83,91,94], [42,67,71,83,86,91,94]),
  ([21,42,51,67,71,84,90,106], [21,51,59,67,71,75,90,106]),
  ([47,55,57,63,67,75,79,95], [42,47,55,63,67,79,86,95]),
  ([21,42,43,51,53,71,73,84,94], [21,43,51,53,59,71,73,75,94]),
  ([21,43,47,51,55,57,67,75,122], [21,42,43,47,51,55,67,86,122]),
  ([42,55,63,65,67,73,83,84], [55,59,63,65,67,73,75,83]),
  ([43,45,53,57,61,75,90,114], [42,43,45,53,61,86,90,114]),
  ([21,42,43,45,51,61,63,84,122], [21,43,45,51,59,61,63,75,122]),
  ([21,43,51,53,57,61,67,75,110], [21,42,43,51,53,61,67,86,110]),
  ([21,42,43,45,84,85,102,110], [21,43,45,59,75,85,102,110]),
  ([21,57,65,69,73,75,77,101], [21,42,65,69,73,77,86,101]),
  ([42,65,67,69,84,87,118], [59,65,67,69,75,87,118]),
  ([55,57,67,69,75,77,138], [42,55,67,69,77,86,138]),
  ([42,47,51,67,71,83,84,87], [47,51,59,67,71,75,83,87]),
  ([21,43,53,57,61,75,110,118], [21,42,43,53,61,86,110,118]),
  ([42,63,79,83,84,90,91], [59,63,75,79,83,90,91]),
  ([21,45,47,55,57,67,69,75,102], [21,42,45,47,55,67,69,86,102]),
  ([21,42,43,45,61,84,110,126], [21,43,45,59,61,75,110,126]),
  ([45,57,63,69,73,75,77,79], [42,45,63,69,73,77,79,86]),
  ([21,42,45,47,55,63,65,84,110], [21,45,47,55,59,63,65,75,110]),
  ([21,47,53,57,61,65,69,75,90], [21,42,47,53,61,65,69,86,90]),
  ([42,84,87,94,111,114], [59,75,87,94,111,114]),
  ([43,47,51,57,69,75,94,102], [42,43,47,51,69,86,94,102]),
  ([21,42,43,51,53,63,69,84,106], [21,43,51,53,59,63,69,75,106]),
  ([21,47,51,57,61,65,67,75,94], [21,42,47,51,61,65,67,86,94]),
  ([21,42,45,67,77,84,94,102], [21,45,59,67,75,77,94,102]),
  ([43,57,67,69,71,73,75,83], [42,43,67,69,71,73,83,86]),
  ([21,42,43,51,61,63,65,84,102], [21,43,51,59,61,63,65,75,102]),
  ([21,47,53,57,61,63,71,75,90], [21,42,47,53,61,63,71,86,90]),
  ([42,55,61,67,69,73,81,84], [55,59,61,67,69,73,75,81]),
  ([21,51,53,57,69,75,102,110], [21,42,51,53,69,86,102,110]),
  ([42,65,69,77,84,90,105], [59,65,69,75,77,90,105]),
  ([53,57,63,75,83,89,118], [42,53,63,83,86,89,118]),
  ([21,42,43,51,63,84,110,118], [21,43,51,59,63,75,110,118]),
  ([21,43,53,57,75,81,90,118], [21,42,43,53,81,86,90,118]),
  ([21,42,51,53,55,63,69,84,94], [21,51,53,55,59,63,69,75,94]),
  ([57,63,67,75,83,90,103], [42,63,67,83,86,90,103]),
  ([21,42,43,47,51,53,61,63,67,84], [21,43,47,51,53,59,61,63,67,75]),
  ([21,45,51,53,57,75,106,130], [21,42,45,51,53,86,106,130]),
  ([42,43,45,47,51,53,77,84,90], [43,45,47,51,53,59,75,77,90]),
  ([21,45,53,55,57,61,69,75,102], [21,42,45,53,55,61,69,86,102]),
  ([42,65,84,102,110,129], [59,65,75,102,110,129]),
  ([57,75,85,89,110,122], [42,85,86,89,110,122]),
  ([21,42,43,47,53,61,63,84,118], [21,43,47,53,59,61,63,75,118]),
  ([21,45,47,51,57,67,69,75,106], [21,42,45,47,51,67,69,86,106]),
  ([42,43,51,55,73,84,90,94], [43,51,55,59,73,75,90,94]),
  ([43,51,53,55,57,75,90,114], [42,43,51,53,55,86,90,114]),
  ([42,55,69,83,84,85,114], [55,59,69,75,83,85,114]),
  ([57,69,73,75,79,83,102], [42,69,73,79,83,86,102]),
  ([21,42,51,61,69,84,90,114], [21,51,59,61,69,75,90,114]),
  ([57,61,63,65,67,73,75,77], [42,61,63,65,67,73,77,86]),
  ([42,67,73,77,79,84,110], [59,67,73,75,77,79,110]),
  ([45,57,69,75,77,93,122], [42,45,69,77,86,93,122]),
  ([21,42,45,77,81,84,85,97], [21,45,59,75,77,81,85,97]),
  ([21,47,55,57,75,87,90,106], [21,42,47,55,86,87,90,106]),
  ([42,55,73,83,84,89,106], [55,59,73,75,83,89,106]),
  ([21,47,53,55,57,63,73,75,94], [21,42,47,53,55,63,73,86,94]),
  ([21,42,51,65,73,84,90,106], [21,51,59,65,73,75,90,106]),
  ([21,43,45,47,51,53,55,57,75,91], [21,42,43,45,47,51,53,55,86,91]),
  ([21,42,45,47,53,61,84,85,94], [21,45,47,53,59,61,75,85,94]),
  ([43,45,47,51,57,61,69,75,90], [42,43,45,47,51,61,69,86,90]),
  ([42,53,55,67,69,77,84,85], [53,55,59,67,69,75,77,85]),
  ([57,75,89,102,105,110], [42,86,89,102,105,110]),
  ([42,51,55,84,87,106,107], [51,55,59,75,87,106,107]),
  ([47,51,55,57,75,126,127], [42,47,51,55,86,126,127]),
  ([21,42,43,63,83,84,94,102], [21,43,59,63,75,83,94,102]),
  ([47,55,57,67,71,75,79,87], [42,47,55,67,71,79,86,87]),
  ([21,42,43,51,55,61,81,84,94], [21,43,51,55,59,61,75,81,94]),
  ([21,45,51,53,57,61,69,75,106], [21,42,45,51,53,61,69,86,106]),
  ([42,51,65,67,71,73,79,84], [51,59,65,67,71,73,75,79]),
  ([21,55,57,61,65,75,94,110], [21,42,55,61,65,86,94,110]),
  ([42,67,79,81,84,89,90], [59,67,75,79,81,89,90]),
  ([57,65,69,75,77,93,102], [42,65,69,77,86,93,102]),
  ([21,42,45,51,77,84,90,122], [21,45,51,59,75,77,90,122]),
  ([21,53,57,65,73,75,93,101], [21,42,53,65,73,86,93,101]),
  ([42,65,71,73,79,84,118], [59,65,71,73,75,79,118]),
  ([57,63,65,75,83,89,106], [42,63,65,83,86,89,106]),
  ([42,43,55,63,67,79,84,99], [43,55,59,63,67,75,79,99]),
  ([21,43,57,65,75,81,90,106], [21,42,43,65,81,86,90,106]),
  ([42,67,71,83,84,90,95], [59,67,71,75,83,90,95]),
  ([21,45,53,55,57,63,67,75,102], [21,42,45,53,55,63,67,86,102]),
  ([42,84,90,97,105,114], [59,75,90,97,105,114]),
  ([55,57,61,65,69,75,77,79], [42,55,61,65,69,77,79,86]),
  ([21,42,43,53,55,61,63,84,110], [21,43,53,55,59,61,63,75,110]),
  ([43,57,63,75,91,103,106], [42,43,63,86,91,103,106]),
  ([42,45,53,65,73,81,84,89], [45,53,59,65,73,75,81,89]),
  ([43,51,53,57,63,75,94,102], [42,43,51,53,63,86,94,102]),
  ([21,42,43,47,61,63,65,84,106], [21,43,47,59,61,63,65,75,106]),
  ([21,43,45,51,57,71,75,81,94], [21,42,43,45,51,71,81,86,94]),
  ([42,45,47,53,65,84,90,106], [45,47,53,59,65,75,90,106]),
  ([55,57,61,63,71,75,77,79], [42,55,61,63,71,77,79,86]),
  ([21,42,43,47,51,61,81,84,102], [21,43,47,51,59,61,75,81,102]),
  ([57,67,73,75,79,90,97], [42,67,73,79,86,90,97]),
  ([42,51,61,67,69,77,81,84], [51,59,61,67,69,75,77,81]),
  ([21,47,57,61,65,75,102,110], [21,42,47,61,65,86,102,110]),
  ([42,53,65,84,90,93,105], [53,59,65,75,90,93,105]),
  ([21,43,45,53,57,65,69,75,110], [21,42,43,45,53,65,69,86,110])
]

def sT01 : List (List ℕ × List ℕ) := [
  ([42,65,84,89,94,158], [59,65,75,89,94,158]),
  ([43,51,57,63,67,71,75,111], [42,43,51,63,67,71,86,111]),
  ([21,42,47,55,61,63,65,84,94], [21,47,55,59,61,63,65,75,94]),
  ([43,45,47,51,57,63,67,75,90], [42,43,45,47,51,63,67,86,90]),
  ([42,47,61,67,69,79,83,84], [47,59,61,67,69,75,79,83]),
  ([57,69,75,101,102,134], [42,69,86,101,102,134]),
  ([21,42,45,47,65,67,71,84,90], [21,45,47,59,65,67,71,75,90]),
  ([21,45,47,55,57,61,67,75,110], [21,42,45,47,55,61,67,86,110]),
  ([21,42,43,45,53,84,114,130], [21,43,45,53,59,75,114,130]),
  ([43,45,47,57,63,75,90,118], [42,43,45,47,63,86,90,118]),
  ([21,42,45,47,51,61,63,84,118], [21,45,47,51,59,61,63,75,118]),
  ([21,45,51,53,57,63,67,75,106], [21,42,45,51,53,63,67,86,106]),
  ([42,51,55,63,71,79,84,87], [51,55,59,63,71,75,79,87]),
  ([43,47,51,57,61,75,94,110], [42,43,47,51,61,86,94,110]),
  ([21,42,43,45,47,67,69,84,114], [21,43,45,47,59,67,69,75,114]),
  ([57,67,73,75,79,85,102], [42,67,73,79,85,86,102]),
  ([21,42,84,117,126,142], [21,59,75,117,126,142]),
  ([53,57,61,63,65,75,81,83], [42,53,61,63,65,81,83,86]),
  ([42,63,73,79,81,84,110], [59,63,73,75,79,81,110]),
  ([21,43,45,53,57,65,75,89,90], [21,42,43,45,53,65,86,89,90]),
  ([42,45,53,61,65,81,84,101], [45,53,59,61,65,75,81,101]),
  ([21,51,53,57,61,75,90,130], [21,42,51,53,61,86,90,130]),
  ([21,42,45,47,55,63,69,84,106], [21,45,47,55,59,63,69,75,106]),
  ([21,45,47,57,63,65,71,75,94], [21,42,45,47,63,65,71,86,94]),
  ([42,84,94,97,102,113], [59,75,94,97,102,113]),
  ([55,57,63,65,67,75,77,79], [42,55,63,65,67,77,79,86]),
  ([21,42,45,47,53,67,71,84,102], [21,45,47,53,59,67,71,75,102]),
  ([43,45,51,53,57,61,63,75,90], [42,43,45,51,53,61,63,86,90]),
  ([21,42,43,45,47,53,63,65,69,84], [21,43,45,47,53,59,63,65,69,75]),
  ([57,73,75,94,118,121], [42,73,86,94,118,121]),
  ([21,42,45,53,61,65,71,84,90], [21,45,53,59,61,65,71,75,90]),
  ([21,47,51,53,55,57,61,75,118], [21,42,47,51,53,55,61,86,118]),
  ([42,43,45,51,71,84,94,102], [43,45,51,59,71,75,94,102]),
  ([43,47,51,57,75,81,90,94], [42,43,47,51,81,86,90,94]),
  ([21,42,45,47,51,55,61,84,126], [21,45,47,51,55,59,61,75,126]),
  ([57,63,67,75,77,85,114], [42,63,67,77,85,86,114]),
  ([42,47,61,63,71,77,84,87], [47,59,61,63,71,75,77,87]),
  ([57,61,75,77,102,166], [42,61,77,86,102,166]),
  ([21,42,43,45,53,61,69,84,114], [21,43,45,53,59,61,69,75,114]),
  ([57,69,71,73,75,83,110], [42,69,71,73,83,86,110]),
  ([42,43,79,84,130,154], [43,59,75,79,130,154]),
  ([45,53,57,69,73,75,77,89], [42,45,53,69,73,77,86,89]),
  ([42,63,71,84,87,91,94], [59,63,71,75,87,91,94]),
  ([57,63,67,75,81,89,106], [42,63,67,81,86,89,106]),
  ([42,43,47,67,79,83,84,87], [43,47,59,67,75,79,83,87]),
  ([21,47,55,57,75,79,90,114], [21,42,47,55,79,86,90,114]),
  ([21,42,43,51,55,63,83,84,90], [21,43,51,55,59,63,75,83,90]),
  ([21,45,47,51,57,63,75,77,102], [21,42,45,47,51,63,77,86,102]),
  ([42,79,83,84,118,126], [59,75,79,83,118,126]),
  ([55,57,61,63,69,73,75,85], [42,55,61,63,69,73,85,86]),
  ([21,42,47,51,53,61,63,84,110], [21,47,51,53,59,61,63,75,110]),
  ([21,45,53,55,57,61,75,81,90], [21,42,45,53,55,61,81,86,90]),
  ([21,42,65,73,77,81,84,89], [21,59,65,73,75,77,81,89]),
  ([21,51,55,57,75,83,94,102], [21,42,51,55,83,86,94,102]),
  ([42,67,69,79,84,85,106], [59,67,69,75,79,85,106]),
  ([21,43,47,57,65,67,69,75,94], [21,42,43,47,65,67,69,86,94]),
  ([21,42,47,65,77,84,90,106], [21,47,59,65,75,77,90,106]),
  ([43,57,63,65,71,73,75,91], [42,43,63,65,71,73,86,91]),
  ([21,42,45,53,55,65,73,84,94], [21,45,53,55,59,65,73,75,94]),
  ([57,73,75,79,81,83,90], [42,73,79,81,83,86,90]),
  ([42,51,61,63,73,77,81,84], [51,59,61,63,73,75,77,81]),
  ([21,43,51,57,71,75,106,114], [21,42,43,51,71,86,106,114]),
  ([42,65,73,77,84,90,101], [59,65,73,75,77,90,101]),
  ([21,43,47,57,63,67,71,75,94], [21,42,43,47,63,67,71,86,94]),
  ([42,69,84,106,114,117], [59,69,75,106,114,117]),
  ([21,45,57,65,67,75,94,114], [21,42,45,65,67,86,94,114]),
  ([21,42,45,47,51,71,77,84,94], [21,45,47,51,59,71,75,77,94]),
  ([21,43,47,51,57,67,75,87,90], [21,42,43,47,51,67,86,87,90]),
  ([42,53,63,67,69,71,83,84], [53,59,63,67,69,71,75,83]),
  ([57,75,79,83,106,138], [42,79,83,86,106,138]),
  ([21,42,51,53,55,65,71,84,90], [21,51,53,55,59,65,71,75,90]),
  ([57,63,69,75,79,85,110], [42,63,69,79,85,86,110]),
  ([21,42,47,55,63,84,90,130], [21,47,55,59,63,75,90,130]),
  ([45,53,57,61,69,75,77,101], [42,45,53,61,69,77,86,101]),
  ([42,51,67,79,84,94,115], [51,59,67,75,79,94,115]),
  ([21,47,51,55,57,61,65,75,106], [21,42,47,51,55,61,65,86,106]),
  ([21,42,47,53,77,84,102,106], [21,47,53,59,75,77,102,106]),
  ([57,67,71,75,126,142], [42,67,71,86,126,142]),
  ([21,42,43,51,53,55,69,84,114], [21,43,51,53,55,59,69,75,114]),
  ([21,43,53,57,61,65,69,75,94], [21,42,43,53,61,65,69,86,94]),
  ([42,84,90,93,109,114], [59,75,90,93,109,114]),
  ([55,57,61,65,71,73,75,81], [42,55,61,65,71,73,81,86]),
  ([21,42,45,47,53,65,73,84,102], [21,45,47,53,59,65,73,75,102]),
  ([57,65,75,77,81,90,93], [42,65,77,81,86,90,93]),
  ([42,45,61,65,69,77,84,89], [45,59,61,65,69,75,77,89]),
  ([45,47,55,57,63,75,94,102], [42,45,47,55,63,86,94,102]),
  ([42,65,67,81,84,87,106], [59,65,67,75,81,87,106]),
  ([21,43,53,57,61,63,71,75,94], [21,42,43,53,61,63,71,86,94]),
  ([42,84,85,90,93,138], [59,75,85,90,93,138]),
  ([51,57,63,69,71,73,75,79], [42,51,63,69,71,73,79,86]),
  ([42,63,69,79,84,93,102], [59,63,69,75,79,93,102]),
  ([21,51,53,57,61,63,67,75,90], [21,42,51,53,61,63,67,86,90]),
  ([42,53,61,65,71,77,79,84], [53,59,61,65,71,75,77,79]),
  ([57,75,81,90,113,122], [42,81,86,90,113,122]),
  ([42,51,67,71,84,106,111], [51,59,67,71,75,106,111]),
  ([55,57,67,75,91,94,99], [42,55,67,86,91,94,99]),
  ([42,45,47,51,67,84,90,106], [45,47,51,59,67,75,90,106]),
  ([21,47,57,61,69,75,102,106], [21,42,47,61,69,86,102,106]),
  ([42,43,45,47,51,53,73,84,94], [43,45,47,51,53,59,73,75,94]),
  ([21,43,47,53,55,57,73,75,114], [21,42,43,47,53,55,73,86,114])
]

def sT02 : List (List ℕ × List ℕ) := [
  ([42,51,55,65,71,81,83,84], [51,55,59,65,71,75,81,83]),
  ([55,57,75,94,118,139], [42,55,86,94,118,139]),
  ([21,42,47,55,61,63,69,84,90], [21,47,55,59,61,63,69,75,90]),
  ([21,43,45,57,61,65,69,75,102], [21,42,43,45,61,65,69,86,102]),
  ([42,84,85,90,109,122], [59,75,85,90,109,122]),
  ([21,57,65,69,75,77,85,89], [21,42,65,69,77,85,86,89]),
  ([42,53,71,73,84,91,118], [53,59,71,73,75,91,118]),
  ([51,57,73,75,83,93,106], [42,51,73,83,86,93,106]),
  ([42,47,51,55,67,84,87,99], [47,51,55,59,67,75,87,99]),
  ([21,43,45,57,69,75,110,118], [21,42,43,45,69,86,110,118]),
  ([42,61,65,81,84,93,106], [59,61,65,75,81,93,106]),
  ([21,43,45,57,61,63,71,75,102], [21,42,43,45,61,63,71,86,102]),
  ([21,42,45,51,53,84,102,134], [21,45,51,53,59,75,102,134]),
  ([21,45,47,51,53,55,57,65,69,75], [21,42,45,47,51,53,55,65,69,86]),
  ([42,65,69,73,84,97,102], [59,65,69,73,75,97,102]),
  ([57,61,69,75,77,90,109], [42,61,69,77,86,90,109]),
  ([21,42,45,61,77,84,85,117], [21,45,59,61,75,77,85,117]),
  ([21,55,57,75,77,81,172], [21,42,55,77,81,86,172]),
  ([42,63,73,79,84,85,106], [59,63,73,75,79,85,106]),
  ([21,43,53,57,63,65,67,75,94], [21,42,43,53,63,65,67,86,94]),
  ([42,45,51,53,61,84,90,106], [45,51,53,59,61,75,90,106]),
  ([21,45,47,51,53,55,57,63,71,75], [21,42,45,47,51,53,55,63,71,86]),
  ([21,42,45,51,53,65,77,84,94], [21,45,51,53,59,65,75,77,94]),
  ([21,45,47,57,63,69,71,75,90], [21,42,45,47,63,69,71,86,90]),
  ([42,53,63,65,69,73,83,84], [53,59,63,65,69,73,75,83]),
  ([57,75,79,90,107,130], [42,79,86,90,107,130]),
  ([21,42,43,53,61,65,73,84,90], [21,43,53,59,61,65,73,75,90]),
  ([57,61,63,75,81,83,118], [42,61,63,81,83,86,118]),
  ([42,55,84,110,118,123], [55,59,75,110,118,123]),
  ([43,55,57,61,63,75,90,94], [42,43,55,61,63,86,90,94]),
  ([42,55,79,84,85,93,94], [55,59,75,79,85,93,94]),
  ([55,57,75,79,83,90,99], [42,55,79,83,86,90,99]),
  ([21,42,43,45,47,51,63,67,69,84], [21,43,45,47,51,59,63,67,69,75]),
  ([21,45,51,53,57,75,114,122], [21,42,45,51,53,86,114,122]),
  ([21,42,45,51,61,67,71,84,90], [21,45,51,59,61,67,71,75,90]),
  ([55,57,69,75,85,87,110], [42,55,69,85,86,87,110]),
  ([42,45,51,67,71,84,172], [45,51,59,67,71,75,172]),
  ([21,53,57,65,73,75,81,113], [21,42,53,65,73,81,86,113]),
  ([21,42,43,45,47,63,69,84,118], [21,43,45,47,59,63,69,75,118]),
  ([57,67,69,75,77,87,106], [42,67,69,77,86,87,106]),
  ([21,42,45,61,71,84,90,118], [21,45,59,61,71,75,90,118]),
  ([21,57,61,63,65,75,90,106], [21,42,61,63,65,86,90,106]),
  ([21,42,43,47,55,71,79,84,90], [21,43,47,55,59,71,75,79,90]),
  ([21,45,51,57,61,65,69,75,94], [21,42,45,51,61,65,69,86,94]),
  ([21,42,45,47,84,89,90,114], [21,45,47,59,75,89,90,114]),
  ([51,57,61,65,71,75,77,81], [42,51,61,65,71,77,81,86]),
  ([42,51,77,81,84,87,110], [51,59,75,77,81,87,110]),
  ([47,55,57,75,87,106,111], [42,47,55,86,87,106,111]),
  ([42,53,61,65,69,73,84,85], [53,59,61,65,69,73,75,85]),
  ([21,47,55,57,75,87,94,102], [21,42,47,55,86,87,94,102]),
  ([21,42,43,45,51,67,73,84,106], [21,43,45,51,59,67,73,75,106]),
  ([21,45,51,57,61,63,71,75,94], [21,42,45,51,61,63,71,86,94]),
  ([21,42,51,65,73,84,94,102], [21,51,59,65,73,75,94,102]),
  ([21,43,47,51,53,55,57,67,69,75], [21,42,43,47,51,53,55,67,69,86]),
  ([42,65,77,81,84,89,94], [59,65,75,77,81,89,94]),
  ([57,65,75,77,79,90,95], [42,65,77,79,86,90,95]),
  ([21,42,43,45,51,53,61,63,69,84], [21,43,45,51,53,59,61,63,69,75]),
  ([21,43,45,53,57,75,118,126], [21,42,43,45,53,86,118,126]),
  ([21,42,45,53,55,69,73,84,90], [21,45,53,55,59,69,73,75,90]),
  ([21,43,47,53,55,57,69,75,118], [21,42,43,47,53,55,69,86,118]),
  ([42,69,84,85,118,134], [59,69,75,85,118,134]),
  ([43,51,57,67,71,75,83,91], [42,43,51,67,71,83,86,91]),
  ([21,42,47,51,53,67,73,84,94], [21,47,51,53,59,67,73,75,94]),
  ([21,47,51,55,57,63,75,79,90], [21,42,47,51,55,63,79,86,90]),
  ([42,47,55,69,71,79,84,85], [47,55,59,69,71,75,79,85]),
  ([21,47,57,65,69,75,94,110], [21,42,47,65,69,86,94,110]),
  ([42,67,71,81,84,90,97], [59,67,71,75,81,90,97]),
  ([21,43,45,51,57,63,73,75,110], [21,42,43,45,51,63,73,86,110]),
  ([21,42,47,53,73,84,94,118], [21,47,53,59,73,75,94,118]),
  ([45,57,61,65,69,73,75,93], [42,45,61,65,69,73,86,93]),
  ([42,53,61,81,84,101,110], [53,59,61,75,81,101,110]),
  ([55,57,73,75,81,91,106], [42,55,73,81,86,91,106]),
  ([42,43,47,61,71,84,90,94], [43,47,59,61,71,75,90,94]),
  ([21,43,57,65,75,81,94,102], [21,42,43,65,81,86,94,102]),
  ([42,67,71,79,84,90,99], [59,67,71,75,79,90,99]),
  ([57,65,73,75,77,94,97], [42,65,73,77,86,94,97]),
  ([21,42,47,55,71,84,90,122], [21,47,55,59,71,75,90,122]),
  ([21,43,45,47,53,57,61,63,73,75], [21,42,43,45,47,53,61,63,73,86]),
  ([21,42,43,47,53,63,69,84,110], [21,43,47,53,59,63,69,75,110]),
  ([21,45,53,57,63,65,69,75,90], [21,42,45,53,63,65,69,86,90]),
  ([21,42,53,61,71,84,94,106], [21,53,59,61,71,75,94,106]),
  ([57,69,75,85,114,138], [42,69,85,86,114,138]),
  ([42,55,77,83,84,85,106], [55,59,75,77,83,85,106]),
  ([21,45,51,57,63,65,67,75,94], [21,42,45,51,63,65,67,86,94]),
  ([42,45,47,53,65,84,94,102], [45,47,53,59,65,75,94,102]),
  ([47,57,63,69,71,75,77,79], [42,47,63,69,71,77,79,86]),
  ([21,42,45,47,51,67,73,84,102], [21,45,47,51,59,67,73,75,102]),
  ([21,45,47,55,57,61,75,87,90], [21,42,45,47,55,61,86,87,90]),
  ([42,53,63,67,69,73,81,84], [53,59,63,67,69,73,75,81]),
  ([21,45,57,63,65,75,94,118], [21,42,45,63,65,86,94,118]),
  ([21,42,45,51,61,65,73,84,90], [21,45,51,59,61,65,73,75,90]),
  ([21,43,47,51,57,61,65,75,118], [21,42,43,47,51,61,65,86,118]),
  ([21,42,45,53,67,84,102,118], [21,45,53,59,67,75,102,118]),
  ([47,51,57,61,63,75,90,94], [42,47,51,61,63,86,90,94]),
  ([21,42,45,47,53,67,79,84,94], [21,45,47,53,59,67,75,79,94]),
  ([57,67,75,79,83,87,90], [42,67,79,83,86,87,90]),
  ([21,42,43,45,47,51,53,63,83,84], [21,43,45,47,51,53,59,63,75,83]),
  ([21,43,57,73,75,81,188], [21,42,43,73,81,86,188]),
  ([21,42,43,53,55,65,79,84,90], [21,43,53,55,59,65,75,79,90]),
  ([55,57,63,75,85,93,110], [42,55,63,85,86,93,110])
]

def sT03 : List (List ℕ × List ℕ) := [
  ([42,61,84,101,118,126], [59,61,75,101,118,126]),
  ([21,53,57,61,75,77,93,101], [21,42,53,61,77,86,93,101]),
  ([42,51,83,84,87,91,94], [51,59,75,83,87,91,94]),
  ([21,43,47,55,57,65,69,75,106], [21,42,43,47,55,65,69,86,106]),
  ([42,43,47,65,67,84,90,94], [43,47,59,65,67,75,90,94]),
  ([21,47,57,61,75,81,90,106], [21,42,47,61,81,86,90,106]),
  ([42,47,77,79,84,89,114], [47,59,75,77,79,89,114]),
  ([21,43,45,47,57,67,75,81,102], [21,42,43,45,47,67,81,86,102]),
  ([21,42,53,55,73,84,94,110], [21,53,55,59,73,75,94,110]),
  ([53,57,61,67,69,73,75,83], [42,53,61,67,69,73,83,86]),
  ([21,42,45,51,53,61,73,84,102], [21,45,51,53,59,61,73,75,102]),
  ([21,43,45,57,61,65,75,81,90], [21,42,43,45,61,65,81,86,90]),
  ([42,45,53,65,77,81,84,85], [45,53,59,65,75,77,81,85]),
  ([21,47,53,57,65,75,106,114], [21,42,47,53,65,86,106,114]),
  ([42,47,65,84,89,99,106], [47,59,65,75,89,99,106]),
  ([57,61,69,75,87,94,95], [42,61,69,86,87,94,95]),
  ([21,42,61,67,77,84,180], [21,59,61,67,75,77,180]),
  ([21,43,47,51,53,55,57,63,73,75], [21,42,43,47,51,53,55,63,73,86]),
  ([42,55,77,84,85,87,102], [55,59,75,77,85,87,102]),
  ([21,43,53,57,63,67,69,75,90], [21,42,43,53,63,67,69,86,90]),
  ([21,42,43,45,47,51,53,61,84,85], [21,43,45,47,51,53,59,61,75,85]),
  ([57,69,75,93,110,134], [42,69,86,93,110,134]),
  ([21,42,45,51,53,69,77,84,90], [21,45,51,53,59,69,75,77,90]),
  ([21,43,47,51,57,67,75,83,94], [21,42,43,47,51,67,83,86,94]),
  ([42,43,47,53,67,84,94,102], [43,47,53,59,67,75,94,102]),
  ([43,45,47,55,57,75,102,114], [42,43,45,47,55,86,102,114]),
  ([21,42,43,51,53,63,81,84,94], [21,43,51,53,59,63,75,81,94]),
  ([57,67,69,75,77,79,114], [42,67,69,77,79,86,114]),
  ([42,51,63,67,69,73,83,84], [51,59,63,67,69,73,75,83]),
  ([21,53,57,63,65,75,94,110], [21,42,53,63,65,86,94,110]),
  ([21,42,43,51,61,67,73,84,90], [21,43,51,59,61,67,73,75,90]),
  ([21,43,45,53,57,61,75,81,102], [21,42,43,45,53,61,81,86,102]),
  ([21,42,47,53,73,84,102,110], [21,47,53,59,73,75,102,110]),
  ([45,57,61,69,73,75,77,81], [42,45,61,69,73,77,81,86]),
  ([42,65,69,77,84,85,110], [59,65,69,75,77,85,110]),
  ([57,65,67,75,79,89,106], [42,65,67,79,86,89,106]),
  ([42,43,55,63,71,83,84,91], [43,55,59,63,71,75,83,91]),
  ([21,45,47,57,65,75,102,126], [21,42,45,47,65,86,102,126]),
  ([42,51,79,83,84,90,103], [51,59,75,79,83,90,103]),
  ([57,65,73,75,81,93,94], [42,65,73,81,86,93,94]),
  ([21,42,43,45,61,84,90,146], [21,43,45,59,61,75,90,146]),
  ([53,57,63,65,69,75,77,79], [42,53,63,65,69,77,79,86]),
  ([21,42,45,47,51,63,69,84,110], [21,45,47,51,59,63,69,75,110]),
  ([21,45,47,53,57,73,75,77,90], [21,42,45,47,53,73,77,86,90]),
  ([21,42,51,55,71,84,102,106], [21,51,55,59,71,75,102,106]),
  ([57,75,94,95,102,115], [42,86,94,95,102,115]),
  ([21,42,43,45,47,67,77,84,106], [21,43,45,47,59,67,75,77,106]),
  ([21,43,51,57,61,63,73,75,94], [21,42,43,51,61,63,73,86,94]),
  ([42,43,45,53,69,84,90,106], [43,45,53,59,69,75,90,106]),
  ([21,43,45,47,53,55,57,63,75,79], [21,42,43,45,47,53,55,63,79,86]),
  ([21,42,43,51,53,65,71,84,102], [21,43,51,53,59,65,71,75,102]),
  ([21,43,51,55,57,65,75,81,90], [21,42,43,51,55,65,81,86,90]),
  ([42,51,65,69,71,73,77,84], [51,59,65,69,71,73,75,77]),
  ([21,45,57,63,65,75,102,110], [21,42,45,63,65,86,102,110]),
  ([42,69,77,81,84,89,90], [59,69,75,77,81,89,90]),
  ([57,67,71,75,79,94,95], [42,67,71,79,86,94,95]),
  ([42,84,87,91,102,126], [59,75,87,91,102,126]),
  ([43,51,57,63,71,75,83,95], [42,43,51,63,71,83,86,95]),
  ([21,42,43,55,61,63,69,84,94], [21,43,55,59,61,63,69,75,94]),
  ([57,65,71,73,75,83,114], [42,65,71,73,83,86,114]),
  ([21,42,43,47,51,55,61,63,65,84], [21,43,47,51,55,59,61,63,65,75]),
  ([21,45,51,53,57,75,110,126], [21,42,45,51,53,86,110,126]),
  ([42,45,47,51,53,55,65,84,90], [45,47,51,53,55,59,65,75,90]),
  ([21,47,51,53,55,57,69,75,110], [21,42,47,51,53,55,69,86,110]),
  ([42,67,84,87,114,138], [59,67,75,87,114,138]),
  ([45,47,51,55,57,75,94,114], [42,45,47,51,55,86,94,114]),
  ([21,42,43,45,53,55,71,84,118], [21,43,45,53,55,59,71,75,118]),
  ([21,43,53,55,57,63,65,75,106], [21,42,43,53,55,63,65,86,106]),
  ([21,42,53,61,63,84,94,114], [21,53,59,61,63,75,94,114]),
  ([43,45,51,57,63,75,94,110], [42,43,45,51,63,86,94,110]),
  ([21,42,45,47,53,61,73,84,106], [21,45,47,53,59,61,73,75,106]),
  ([21,45,51,53,57,61,75,81,94], [21,42,45,51,53,61,81,86,94]),
  ([21,42,45,65,71,84,94,110], [21,45,59,65,71,75,94,110]),
  ([53,57,65,67,71,73,75,77], [42,53,65,67,71,73,77,86]),
  ([42,53,77,84,85,89,102], [53,59,75,77,85,89,102]),
  ([57,69,73,75,77,90,97], [42,69,73,77,86,90,97]),
  ([21,42,53,61,73,84,93,105], [21,53,59,61,73,75,93,105]),
  ([21,43,47,57,67,75,102,126], [21,42,43,47,67,86,102,126]),
  ([42,43,69,73,84,106,115], [43,59,69,73,75,106,115]),
  ([43,45,47,53,57,61,63,75,94], [42,43,45,47,53,61,63,86,94]),
  ([21,42,43,51,55,84,90,146], [21,43,51,55,59,75,90,146]),
  ([21,43,45,47,51,57,63,65,71,75], [21,42,43,45,47,51,63,65,71,86]),
  ([21,42,45,53,55,61,77,84,94], [21,45,53,55,59,61,75,77,94]),
  ([21,45,51,57,63,67,69,75,90], [21,42,45,51,63,67,69,86,90]),
  ([42,45,65,69,71,77,79,84], [45,59,65,69,71,75,77,79]),
  ([57,75,77,85,110,134], [42,77,85,86,110,134]),
  ([21,42,45,47,61,65,77,84,90], [21,45,47,59,61,65,75,77,90]),
  ([21,45,51,53,55,57,63,75,118], [21,42,45,51,53,55,63,86,118]),
  ([42,45,47,51,67,84,94,102], [45,47,51,59,67,75,94,102]),
  ([21,45,57,63,69,75,90,118], [21,42,45,63,69,86,90,118]),
  ([21,42,45,47,51,53,63,84,126], [21,45,47,51,53,59,63,75,126]),
  ([21,43,45,51,57,61,71,75,114], [21,42,43,45,51,61,71,86,114]),
  ([42,51,63,65,67,79,81,84], [51,59,63,65,67,75,79,81]),
  ([21,51,57,61,69,75,94,110], [21,42,51,61,69,86,94,110]),
  ([42,55,65,84,90,97,99], [55,59,65,75,90,97,99]),
  ([57,69,73,75,77,85,102], [42,69,73,77,85,86,102]),
  ([21,42,45,51,77,84,102,110], [21,45,51,59,75,77,102,110]),
  ([45,53,57,61,73,75,81,93], [42,45,53,61,73,81,86,93]),
  ([21,42,43,47,55,63,83,84,94], [21,43,47,55,59,63,75,83,94]),
  ([57,63,65,73,75,99,106], [42,63,65,73,86,99,106])
]

def sT04 : List (List ℕ × List ℕ) := [
  ([42,47,51,63,71,83,84,91], [47,51,59,63,71,75,83,91]),
  ([21,43,53,57,61,75,102,126], [21,42,43,53,61,86,102,126]),
  ([42,43,47,51,53,55,67,84,90], [43,47,51,53,55,59,67,75,90]),
  ([21,47,53,55,57,63,65,75,102], [21,42,47,53,55,63,65,86,102]),
  ([42,69,84,101,114,122], [59,69,75,101,114,122]),
  ([53,55,57,65,69,75,77,87], [42,53,55,65,69,77,86,87]),
  ([21,42,45,47,53,61,77,84,102], [21,45,47,53,59,61,75,77,102]),
  ([55,57,67,75,87,91,106], [42,55,67,86,87,91,106]),
  ([21,42,53,61,69,84,93,109], [21,53,59,61,69,75,93,109]),
  ([57,63,75,83,110,150], [42,63,83,86,110,150]),
  ([21,42,47,51,53,55,73,84,106], [21,47,51,53,55,59,73,75,106]),
  ([57,65,73,75,79,94,95], [42,65,73,79,86,94,95]),
  ([42,45,51,53,61,84,94,102], [45,51,53,59,61,75,94,102]),
  ([51,57,65,67,69,71,75,83], [42,51,65,67,69,71,83,86]),
  ([42,65,69,83,84,87,102], [59,65,69,75,83,87,102]),
  ([57,67,75,77,83,89,90], [42,67,77,83,86,89,90]),
  ([21,42,43,45,51,53,55,65,73,84], [21,43,45,51,53,55,59,65,73,75]),
  ([21,45,47,57,75,81,102,110], [21,42,45,47,81,86,102,110]),
  ([21,42,43,45,65,69,73,84,90], [21,43,45,59,65,69,73,75,90]),
  ([43,47,51,53,55,57,63,75,94], [42,43,47,51,53,55,63,86,94]),
  ([21,42,43,51,63,84,102,126], [21,43,51,59,63,75,102,126]),
  ([43,47,57,63,69,75,90,94], [42,43,47,63,69,86,90,94]),
  ([21,42,47,51,61,63,69,84,94], [21,47,51,59,61,63,69,75,94]),
  ([21,43,45,51,57,65,67,75,114], [21,42,43,45,51,65,67,86,114]),
  ([42,47,67,69,71,73,79,84], [47,59,67,69,71,73,75,79]),
  ([57,75,94,97,105,110], [42,86,94,97,105,110]),
  ([21,42,47,51,55,65,77,84,90], [21,47,51,55,59,65,75,77,90]),
  ([21,57,71,75,87,110,117], [21,42,71,86,87,110,117]),
  ([21,42,43,45,53,84,110,134], [21,43,45,53,59,75,110,134]),
  ([21,53,57,63,69,75,94,106], [21,42,53,63,69,86,94,106]),
  ([21,42,45,47,51,53,71,84,118], [21,45,47,51,53,59,71,75,118]),
  ([21,47,51,53,57,63,65,75,106], [21,42,47,51,53,63,65,86,106]),
  ([42,43,51,61,67,84,90,94], [43,51,59,61,67,75,90,94]),
  ([21,57,61,63,65,75,94,102], [21,42,61,63,65,86,94,102]),
  ([42,55,79,84,87,90,95], [55,59,75,79,87,90,95]),
  ([57,63,67,75,85,89,102], [42,63,67,85,86,89,102]),
  ([21,42,51,55,67,84,90,122], [21,51,55,59,67,75,90,122]),
  ([53,57,63,65,71,73,75,81], [42,53,63,65,71,73,81,86]),
  ([21,42,43,45,53,69,73,84,102], [21,43,45,53,59,69,73,75,102]),
  ([57,69,73,75,81,90,93], [42,69,73,81,86,90,93]),
  ([21,42,61,69,73,81,84,101], [21,59,61,69,73,75,81,101]),
  ([21,51,53,57,61,75,106,114], [21,42,51,53,61,86,106,114]),
  ([21,42,45,47,53,55,79,84,106], [21,45,47,53,55,59,75,79,106]),
  ([21,47,53,57,61,63,67,75,94], [21,42,47,53,61,63,67,86,94]),
  ([21,42,45,47,65,84,94,134], [21,45,47,59,65,75,94,134]),
  ([51,57,63,67,69,75,77,79], [42,51,63,67,69,77,79,86]),
  ([21,42,45,47,55,65,71,84,102], [21,45,47,55,59,65,71,75,102]),
  ([21,43,53,55,57,71,73,75,90], [21,42,43,53,55,71,73,86,90]),
  ([42,53,61,69,71,73,79,84], [53,59,61,69,71,73,75,79]),
  ([57,75,81,94,113,118], [42,81,86,94,113,118]),
  ([42,51,71,83,84,95,106], [51,59,71,75,83,95,106]),
  ([51,57,75,79,83,94,99], [42,51,79,83,86,94,99]),
  ([42,43,47,55,65,84,90,106], [43,47,55,59,65,75,90,106]),
  ([47,55,57,63,71,75,79,91], [42,47,55,63,71,79,86,91]),
  ([42,67,79,81,84,85,94], [59,67,75,79,81,85,94]),
  ([55,57,73,75,77,87,114], [42,55,73,77,86,87,114]),
  ([42,51,55,65,67,81,84,87], [51,55,59,65,67,75,81,87]),
  ([57,61,75,77,126,142], [42,61,77,86,126,142]),
  ([42,65,67,84,87,90,97], [59,65,67,75,87,90,97]),
  ([57,63,73,75,77,83,110], [42,63,73,77,83,86,110]),
  ([21,42,43,51,71,84,102,118], [21,43,51,59,71,75,102,118]),
  ([21,57,61,73,75,77,81,93], [21,42,61,73,77,81,86,93]),
  ([42,43,45,47,51,55,71,84,94], [43,45,47,51,55,59,71,75,94]),
  ([57,65,67,73,75,95,106], [42,65,67,73,86,95,106]),
  ([42,43,47,55,67,79,84,115], [43,47,55,59,67,75,79,115]),
  ([21,45,51,57,61,75,102,126], [21,42,45,51,61,86,102,126]),
  ([42,45,77,81,84,97,106], [45,59,75,77,81,97,106]),
  ([21,47,51,55,57,61,69,75,102], [21,42,47,51,55,61,69,86,102]),
  ([21,42,43,65,73,84,94,110], [21,43,59,65,73,75,94,110]),
  ([53,55,57,69,71,73,75,85], [42,53,55,69,71,73,85,86]),
  ([21,42,45,51,53,55,71,84,110], [21,45,51,53,55,59,71,75,110]),
  ([21,45,51,53,57,61,75,85,90], [21,42,45,51,53,61,85,86,90]),
  ([21,42,53,69,77,84,85,101], [21,53,59,69,75,77,85,101]),
  ([57,75,81,105,106,114], [42,81,86,105,106,114]),
  ([21,42,45,47,51,65,71,84,106], [21,45,47,51,59,65,71,75,106]),
  ([21,43,45,47,57,67,75,89,94], [21,42,43,45,47,67,86,89,94]),
  ([21,42,51,61,77,84,94,102], [21,51,59,61,75,77,94,102]),
  ([51,57,63,65,71,73,75,83], [42,51,63,65,71,73,83,86]),
  ([21,42,45,51,53,69,73,84,94], [21,45,51,53,59,69,73,75,94]),
  ([57,63,75,81,83,89,90], [42,63,81,83,86,89,90]),
  ([42,53,65,67,69,73,79,84], [53,59,65,67,69,73,75,79]),
  ([57,69,75,94,118,125], [42,69,86,94,118,125]),
  ([42,61,65,84,90,93,97], [59,61,65,75,90,93,97]),
  ([57,61,73,75,77,85,110], [42,61,73,77,85,86,110]),
  ([21,42,43,47,67,84,94,134], [21,43,47,59,67,75,94,134]),
  ([57,75,83,94,107,122], [42,83,86,94,107,122]),
  ([21,42,45,47,61,67,71,84,94], [21,45,47,59,61,67,71,75,94]),
  ([47,51,57,75,87,90,131], [42,47,51,86,87,90,131]),
  ([42,53,63,67,71,73,79,84], [53,59,63,67,71,73,75,79]),
  ([43,57,75,118,119,126], [42,43,86,118,119,126]),
  ([21,42,43,55,61,65,71,84,90], [21,43,55,59,61,65,71,75,90]),
  ([55,57,69,75,79,93,110], [42,55,69,79,86,93,110]),
  ([21,42,47,55,63,84,106,114], [21,47,55,59,63,75,106,114]),
  ([21,45,57,73,75,81,89,97], [21,42,45,73,81,86,89,97]),
  ([42,51,67,84,94,95,99], [51,59,67,75,94,95,99]),
  ([21,45,47,51,55,57,75,81,106], [21,42,45,47,51,55,81,86,106]),
  ([21,42,47,51,71,84,94,122], [21,47,51,59,71,75,94,122]),
  ([21,47,57,61,75,81,94,102], [21,42,47,61,81,86,94,102]),
  ([21,42,43,47,53,63,65,84,114], [21,43,47,53,59,63,65,75,114]),
  ([21,43,45,53,57,73,75,77,94], [21,42,43,45,53,73,77,86,94])
]

def sT05 : List (List ℕ × List ℕ) := [
  ([42,84,94,95,99,118], [59,75,94,95,99,118]),
  ([21,43,45,47,51,53,57,65,75,81], [21,42,43,45,47,51,53,65,81,86]),
  ([21,42,43,45,47,67,73,84,110], [21,43,45,47,59,67,73,75,110]),
  ([57,73,75,77,81,85,90], [42,73,77,81,85,86,90]),
  ([21,42,45,65,69,84,89,117], [21,45,59,65,69,75,89,117]),
  ([57,75,77,106,109,114], [42,77,86,106,109,114]),
  ([42,63,73,81,83,84,106], [59,63,73,75,81,83,106]),
  ([21,47,51,55,57,63,67,75,102], [21,42,47,51,55,63,67,86,102]),
  ([21,42,43,53,61,84,94,134], [21,43,53,59,61,75,94,134]),
  ([47,57,65,67,69,71,75,87], [42,47,65,67,69,71,86,87]),
  ([21,42,43,53,55,61,71,84,102], [21,43,53,55,59,61,71,75,102]),
  ([21,51,55,57,61,63,65,75,90], [21,42,51,55,61,63,65,86,90]),
  ([21,42,43,45,47,53,55,65,77,84], [21,43,45,47,53,55,59,65,75,77]),
  ([21,47,55,57,63,75,102,118], [21,42,47,55,63,86,102,118]),
  ([21,42,43,47,51,67,71,84,106], [21,43,47,51,59,67,71,75,106]),
  ([55,57,67,75,83,94,107], [42,55,67,83,86,94,107]),
  ([42,45,51,61,77,84,172], [45,51,59,61,75,77,172]),
  ([43,47,51,57,67,75,91,107], [42,43,47,51,67,86,91,107]),
  ([42,43,45,51,53,55,65,84,94], [43,45,51,53,55,59,65,75,94]),
  ([43,57,75,83,90,91,99], [42,43,83,86,90,91,99]),
  ([42,53,55,63,69,79,84,87], [53,55,59,63,69,75,79,87]),
  ([57,75,93,94,109,110], [42,86,93,94,109,110]),
  ([21,42,47,53,55,69,71,84,90], [21,47,53,55,59,69,71,75,90]),
  ([21,43,47,51,57,65,69,75,110], [21,42,43,47,51,65,69,86,110]),
  ([42,84,85,102,109,110], [59,75,85,102,109,110]),
  ([21,45,57,61,75,81,97,101], [21,42,45,61,81,86,97,101]),
  ([21,42,47,51,55,67,71,84,94], [21,47,51,55,59,67,71,75,94]),
  ([57,65,67,71,75,97,106], [42,65,67,71,86,97,106]),
  ([42,43,47,63,79,83,84,91], [43,47,59,63,75,79,83,91]),
  ([45,57,75,110,118,133], [42,45,86,110,118,133]),
  ([42,61,73,81,84,85,106], [59,61,73,75,81,85,106]),
  ([21,51,53,55,57,61,63,75,102], [21,42,51,53,55,61,63,86,102]),
  ([21,42,47,55,71,84,94,118], [21,47,55,59,71,75,94,118]),
  ([21,43,45,47,55,57,61,65,69,75], [21,42,43,45,47,55,61,65,69,86]),
  ([42,69,71,77,79,84,110], [59,69,71,75,77,79,110]),
  ([45,57,75,77,85,90,109], [42,45,77,85,86,90,109]),
  ([42,45,47,51,55,84,102,106], [45,47,51,55,59,75,102,106]),
  ([21,43,57,63,75,83,90,106], [21,42,43,63,83,86,90,106]),
  ([21,42,43,51,53,61,71,84,106], [21,43,51,53,59,61,71,75,106]),
  ([21,43,45,51,57,69,75,83,94], [21,42,43,45,51,69,83,86,94]),
  ([42,43,45,53,69,84,94,102], [43,45,53,59,69,75,94,102]),
  ([21,43,45,47,55,57,61,63,71,75], [21,42,43,45,47,55,61,63,71,86]),
  ([21,42,45,53,61,65,67,84,94], [21,45,53,59,61,65,67,75,94]),
  ([21,45,47,53,57,71,75,79,90], [21,42,45,47,53,71,79,86,90]),
  ([42,55,65,67,69,73,77,84], [55,59,65,67,69,73,75,77]),
  ([57,75,87,99,102,118], [42,86,87,99,102,118]),
  ([21,42,43,45,53,73,81,84,90], [21,43,45,53,59,73,75,81,90]),
  ([21,43,45,51,57,63,65,75,118], [21,42,43,45,51,63,65,86,118]),
  ([42,83,84,90,95,138], [59,75,83,90,95,138]),
  ([43,57,63,67,71,75,79,83], [42,43,63,67,71,79,83,86]),
  ([21,42,51,53,55,61,71,84,94], [21,51,53,55,59,61,71,75,94]),
  ([21,43,47,51,57,63,75,90,91], [21,42,43,47,51,63,86,90,91]),
  ([21,42,43,45,47,51,53,67,79,84], [21,43,45,47,51,53,59,67,75,79]),
  ([21,43,45,57,61,75,114,122], [21,42,43,45,61,86,114,122]),
  ([21,42,47,51,61,65,71,84,90], [21,47,51,59,61,65,71,75,90]),
  ([55,57,75,77,79,85,110], [42,55,77,79,85,86,110]),
  ([21,42,43,45,53,84,106,138], [21,43,45,53,59,75,106,138]),
  ([21,57,61,63,75,93,168], [21,42,61,63,86,93,168]),
  ([21,42,43,45,47,53,79,84,118], [21,43,45,47,53,59,75,79,118]),
  ([57,63,69,75,83,85,106], [42,63,69,83,85,86,106]),
  ([21,42,45,63,69,84,94,114], [21,45,59,63,69,75,94,114]),
  ([21,53,57,65,71,75,90,106], [21,42,53,65,71,86,90,106]),
  ([21,42,45,47,51,63,65,84,114], [21,45,47,51,59,63,65,75,114]),
  ([21,43,47,51,53,57,75,89,102], [21,42,43,47,51,53,86,89,102]),
  ([42,84,95,99,102,110], [59,75,95,99,102,110]),
  ([45,57,65,67,73,75,77,79], [42,45,65,67,73,77,79,86]),
  ([21,42,43,51,53,55,73,84,110], [21,43,51,53,55,59,73,75,110]),
  ([47,57,71,75,77,81,130], [42,47,71,77,81,86,130]),
  ([42,45,53,69,73,81,84,85], [45,53,59,69,73,75,81,85]),
  ([21,43,53,57,69,75,106,114], [21,42,43,53,69,86,106,114]),
  ([21,42,43,51,53,65,67,84,106], [21,43,51,53,59,65,67,75,106]),
  ([21,43,47,51,53,57,65,75,126], [21,42,43,47,51,53,65,86,126]),
  ([21,42,45,51,61,84,94,134], [21,45,51,59,61,75,94,134]),
  ([21,43,45,47,55,57,63,65,67,75], [21,42,43,45,47,55,63,65,67,86]),
  ([21,42,45,47,53,69,77,84,94], [21,45,47,53,59,69,75,77,94]),
  ([21,47,51,55,57,61,75,81,90], [21,42,47,51,55,61,81,86,90]),
  ([42,53,55,61,71,73,84,93], [53,55,59,61,71,73,75,93]),
  ([47,51,55,57,75,81,172], [42,47,51,55,81,86,172]),
  ([42,53,63,84,90,94,106], [53,59,63,75,90,94,106]),
  ([51,57,67,75,87,94,107], [42,51,67,86,87,94,107]),
  ([42,43,51,55,61,84,90,106], [43,51,55,59,61,75,90,106]),
  ([43,47,55,57,63,75,79,119], [42,43,47,55,63,79,86,119]),
  ([21,42,51,53,55,65,67,84,94], [21,51,53,55,59,65,67,75,94]),
  ([21,47,51,53,55,57,65,75,114], [21,42,47,51,53,55,65,86,114]),
  ([42,47,55,63,77,79,84,85], [47,55,59,63,75,77,79,85]),
  ([21,47,57,65,69,75,90,114], [21,42,47,65,69,86,90,114]),
  ([21,42,43,45,51,73,83,84,90], [21,43,45,51,59,73,75,83,90]),
  ([21,43,51,53,57,63,65,75,110], [21,42,43,51,53,63,65,86,110]),
  ([21,42,53,55,65,84,94,118], [21,53,55,59,65,75,94,118]),
  ([21,45,57,65,69,75,93,113], [21,42,45,65,69,86,93,113]),
  ([42,63,79,83,84,87,94], [59,63,75,79,83,87,94]),
  ([21,47,53,55,57,61,63,75,106], [21,42,47,53,55,61,63,86,106]),
  ([42,47,55,63,67,83,84,91], [47,55,59,63,67,75,83,91]),
  ([21,47,57,63,71,75,90,114], [21,42,47,63,71,86,90,114]),
  ([42,55,67,73,84,97,114], [55,59,67,73,75,97,114]),
  ([57,69,71,75,79,85,102], [42,69,71,79,85,86,102]),
  ([21,42,47,55,71,84,102,110], [21,47,55,59,71,75,102,110]),
  ([21,43,45,53,55,57,61,63,65,75], [21,42,43,45,53,55,61,63,65,86]),
  ([21,42,43,45,53,55,79,84,110], [21,43,45,53,55,59,75,79,110]),
  ([21,43,45,53,57,69,75,85,90], [21,42,43,45,53,69,85,86,90])
]

def sT06 : List (List ℕ × List ℕ) := [
  ([21,42,45,53,61,84,85,141], [21,45,53,59,61,75,85,141]),
  ([43,45,51,57,71,75,90,106], [42,43,45,51,71,86,90,106]),
  ([21,42,43,45,47,65,79,84,106], [21,43,45,47,59,65,75,79,106]),
  ([21,43,47,55,57,65,75,81,94], [21,42,43,47,55,65,81,86,94]),
  ([21,42,53,67,69,84,94,102], [21,53,59,67,69,75,94,102]),
  ([43,57,63,65,73,75,79,83], [42,43,63,65,73,79,83,86]),
  ([21,42,47,51,53,65,67,84,102], [21,47,51,53,59,65,67,75,102]),
  ([21,45,47,55,57,71,75,77,90], [21,42,45,47,55,71,77,86,90]),
  ([42,55,63,65,69,73,81,84], [55,59,63,65,69,73,75,81]),
  ([21,43,45,57,75,85,94,118], [21,42,43,45,85,86,94,118]),
  ([42,69,73,84,85,89,90], [59,69,73,75,85,89,90]),
  ([21,43,45,47,51,57,75,81,118], [21,42,43,45,47,51,81,86,118]),
  ([21,42,47,53,65,84,102,118], [21,47,53,59,65,75,102,118]),
  ([51,55,57,63,67,75,79,91], [42,51,55,63,67,79,86,91]),
  ([21,42,45,47,55,65,79,84,94], [21,45,47,55,59,65,75,79,94]),
  ([57,65,69,75,77,89,106], [42,65,69,77,86,89,106]),
  ([21,42,43,45,47,51,55,67,77,84], [21,43,45,47,51,55,59,67,75,77]),
  ([47,51,57,75,142,166], [42,47,51,86,142,166]),
  ([42,43,45,51,53,55,69,84,90], [43,45,51,53,55,59,69,75,90]),
  ([57,61,63,69,75,103,110], [42,61,63,69,86,103,110]),
  ([42,53,84,109,114,130], [53,59,75,109,114,130]),
  ([21,45,53,57,61,75,101,125], [21,42,45,53,61,86,101,125]),
  ([21,42,45,47,53,55,67,84,118], [21,45,47,53,55,59,67,75,118]),
  ([21,43,45,47,55,57,75,89,106], [21,42,43,45,47,55,86,89,106]),
  ([42,43,45,47,55,84,94,122], [43,45,47,55,59,75,94,122]),
  ([57,67,75,90,114,135], [42,67,86,90,114,135]),
  ([21,42,43,51,53,61,63,84,114], [21,43,51,53,59,61,63,75,114]),
  ([57,65,71,75,81,87,102], [42,65,71,81,86,87,102]),
  ([42,43,45,53,61,84,94,110], [43,45,53,59,61,75,94,110]),
  ([55,57,61,65,69,73,75,83], [42,55,61,65,69,73,83,86]),
  ([21,42,43,45,51,65,71,84,110], [21,43,45,51,59,65,71,75,110]),
  ([21,43,47,51,53,57,61,75,130], [21,42,43,47,51,53,61,86,130]),
  ([21,42,69,73,77,81,84,85], [21,59,69,73,75,77,81,85]),
  ([21,45,51,57,69,75,106,114], [21,42,45,51,69,86,106,114]),
  ([21,42,45,47,55,61,71,84,106], [21,45,47,55,59,61,71,75,106]),
  ([21,45,47,57,63,67,69,75,94], [21,42,45,47,63,67,69,86,94]),
  ([21,42,45,47,65,84,106,122], [21,45,47,59,65,75,106,122]),
  ([55,57,61,63,71,73,75,83], [42,55,61,63,71,73,83,86]),
  ([42,47,77,79,84,101,102], [47,59,75,77,79,101,102]),
  ([43,45,47,53,55,57,73,75,90], [42,43,45,47,53,55,73,86,90]),
  ([21,42,45,47,51,53,55,61,73,84], [21,45,47,51,53,55,59,61,73,75]),
  ([57,65,75,94,118,129], [42,65,86,94,118,129]),
  ([21,42,45,53,61,67,69,84,90], [21,45,53,59,61,67,69,75,90]),
  ([57,61,69,71,75,87,118], [42,61,69,71,86,87,118]),
  ([42,43,47,55,65,84,94,102], [43,47,55,59,65,75,94,102]),
  ([51,57,75,107,114,134], [42,51,86,107,114,134]),
  ([42,67,69,84,87,89,94], [59,67,69,75,87,89,94]),
  ([21,45,47,51,57,61,67,75,114], [21,42,45,47,51,61,67,86,114]),
  ([42,51,53,67,73,79,83,84], [51,53,59,67,73,75,79,83]),
  ([21,53,57,63,65,75,90,114], [21,42,53,63,65,86,90,114]),
  ([21,42,43,45,51,65,84,90,91], [21,43,45,51,59,65,75,90,91]),
  ([21,43,47,51,53,57,75,81,110], [21,42,43,47,51,53,81,86,110]),
  ([21,42,53,55,65,84,102,110], [21,53,55,59,65,75,102,110]),
  ([53,57,61,65,69,75,77,81], [42,53,61,65,69,77,81,86]),
  ([21,42,43,47,55,67,79,84,94], [21,43,47,55,59,67,75,79,94]),
  ([57,61,67,75,81,91,106], [42,61,67,81,86,91,106]),
  ([42,47,51,67,71,79,84,91], [47,51,59,67,71,75,79,91]),
  ([57,61,75,102,117,126], [42,61,86,102,117,126]),
  ([42,55,73,81,83,84,114], [55,59,73,75,81,83,114]),
  ([21,45,53,57,61,63,69,75,94], [21,42,45,53,61,63,69,86,94]),
  ([42,79,83,84,114,130], [59,75,79,83,114,130]),
  ([21,45,47,51,53,57,61,63,65,75], [21,42,45,47,51,53,61,63,65,86]),
  ([21,42,43,47,53,55,77,84,110], [21,43,47,53,55,59,75,77,110]),
  ([21,45,53,55,57,65,75,77,90], [21,42,45,53,55,65,77,86,90]),
  ([21,42,45,69,77,84,85,109], [21,45,59,69,75,77,85,109]),
  ([21,51,57,67,71,75,90,106], [21,42,51,67,71,86,90,106]),
  ([21,42,45,47,55,65,67,84,106], [21,45,47,55,59,65,67,75,106]),
  ([21,43,51,53,57,71,73,75,94], [21,42,43,51,53,71,73,86,94]),
  ([21,42,53,63,73,84,94,102], [21,53,59,63,73,75,94,102]),
  ([55,57,63,65,67,73,75,83], [42,55,63,65,67,73,83,86]),
  ([21,42,43,51,55,61,73,84,102], [21,43,51,55,59,61,73,75,102]),
  ([21,43,45,51,57,61,63,75,122], [21,42,43,45,51,61,63,86,122]),
  ([42,61,65,67,69,71,73,84], [59,61,65,67,69,71,73,75]),
  ([21,43,45,57,75,85,102,110], [21,42,43,45,85,86,102,110]),
  ([42,53,67,77,79,84,130], [53,59,67,75,77,79,130]),
  ([57,65,67,69,75,87,118], [42,65,67,69,86,87,118]),
  ([21,42,43,47,67,84,106,122], [21,43,47,59,67,75,106,122]),
  ([47,51,57,67,71,75,83,87], [42,47,51,67,71,83,86,87]),
  ([21,42,43,53,55,69,71,84,94], [21,43,53,55,59,69,71,75,94]),
  ([57,63,75,79,83,90,91], [42,63,79,83,86,90,91]),
  ([21,42,43,47,51,53,55,65,71,84], [21,43,47,51,53,55,59,65,71,75]),
  ([21,43,45,57,61,75,110,126], [21,42,43,45,61,86,110,126]),
  ([42,43,45,47,55,61,65,84,90], [43,45,47,55,59,61,65,75,90]),
  ([21,45,47,55,57,63,65,75,110], [21,42,45,47,55,63,65,86,110]),
  ([42,84,89,90,105,122], [59,75,89,90,105,122]),
  ([57,75,87,94,111,114], [42,86,87,94,111,114]),
  ([42,47,67,71,84,95,126], [47,59,67,71,75,95,126]),
  ([21,43,51,53,57,63,69,75,106], [21,42,43,51,53,63,69,86,106]),
  ([42,43,55,63,71,79,84,95], [43,55,59,63,71,75,79,95]),
  ([21,45,57,67,75,77,94,102], [21,42,45,67,77,86,94,102]),
  ([21,42,45,53,55,61,65,84,106], [21,45,53,55,59,61,65,75,106]),
  ([21,43,51,57,61,63,65,75,102], [21,42,43,51,61,63,65,86,102]),
  ([21,42,53,61,67,84,94,110], [21,53,59,61,67,75,94,110]),
  ([55,57,61,67,69,73,75,81], [42,55,61,67,69,73,81,86]),
  ([42,65,67,69,84,95,110], [59,65,67,69,75,95,110]),
  ([57,65,69,75,77,90,105], [42,65,69,77,86,90,105]),
  ([21,42,53,73,81,84,85,93], [21,53,59,73,75,81,85,93]),
  ([21,43,51,57,63,75,110,118], [21,42,43,51,63,86,110,118]),
  ([42,65,73,79,83,84,106], [59,65,73,75,79,83,106]),
  ([21,51,53,55,57,63,69,75,94], [21,42,51,53,55,63,69,86,94])
]

def sT07 : List (List ℕ × List ℕ) := [
  ([21,42,43,53,61,84,106,122], [21,43,53,59,61,75,106,122]),
  ([21,43,47,51,53,57,61,63,67,75], [21,42,43,47,51,53,61,63,67,86]),
  ([42,43,45,47,53,55,61,84,102], [43,45,47,53,55,59,61,75,102]),
  ([43,45,47,51,53,57,75,77,90], [42,43,45,47,51,53,77,86,90]),
  ([42,53,61,67,69,77,79,84], [53,59,61,67,69,75,77,79]),
  ([57,65,75,102,110,129], [42,65,86,102,110,129]),
  ([21,42,45,53,61,63,73,84,90], [21,45,53,59,61,63,73,75,90]),
  ([21,43,47,53,57,61,63,75,118], [21,42,43,47,53,61,63,86,118]),
  ([42,73,84,90,113,130], [59,73,75,90,113,130]),
  ([43,51,55,57,73,75,90,94], [42,43,51,55,73,86,90,94]),
  ([21,42,43,51,61,65,71,84,94], [21,43,51,59,61,65,71,75,94]),
  ([55,57,69,75,83,85,114], [42,55,69,83,85,86,114]),
  ([42,55,61,63,69,71,84,87], [55,59,61,63,69,71,75,87]),
  ([21,51,57,61,69,75,90,114], [21,42,51,61,69,86,90,114]),
  ([21,42,45,47,55,69,79,84,90], [21,45,47,55,59,69,75,79,90]),
  ([57,67,73,75,77,79,110], [42,67,73,77,79,86,110]),
  ([21,42,45,61,67,84,102,110], [21,45,59,61,67,75,102,110]),
  ([21,45,57,75,77,81,85,97], [21,42,45,77,81,85,86,97]),
  ([42,55,73,77,83,84,118], [55,59,73,75,77,83,118]),
  ([55,57,73,75,83,89,106], [42,55,73,83,86,89,106]),
  ([21,42,51,61,65,84,90,118], [21,51,59,61,65,75,90,118]),
  ([21,51,57,65,73,75,90,106], [21,42,51,65,73,86,90,106]),
  ([21,42,45,47,55,61,63,84,114], [21,45,47,55,59,61,63,75,114]),
  ([21,45,47,53,57,61,75,85,94], [21,42,45,47,53,61,85,86,94]),
  ([42,77,84,93,94,142], [59,75,77,93,94,142]),
  ([53,55,57,67,69,75,77,85], [42,53,55,67,69,77,85,86]),
  ([21,42,45,47,51,55,77,84,110], [21,45,47,51,55,59,75,77,110]),
  ([51,55,57,75,87,106,107], [42,51,55,86,87,106,107]),
  ([42,45,53,61,69,84,85,93], [45,53,59,61,69,75,85,93]),
  ([21,43,57,63,75,83,94,102], [21,42,43,63,83,86,94,102]),
  ([42,43,45,47,51,53,61,84,106], [43,45,47,51,53,59,61,75,106]),
  ([21,43,51,55,57,61,75,81,94], [21,42,43,51,55,61,81,86,94]),
  ([21,42,55,65,69,84,90,106], [21,55,59,65,69,75,90,106]),
  ([51,57,65,67,71,73,75,79], [42,51,65,67,71,73,79,86]),
  ([42,69,77,81,84,85,94], [59,69,75,77,81,85,94]),
  ([57,67,75,79,81,89,90], [42,67,79,81,86,89,90]),
  ([42,53,61,65,71,73,83,84], [53,59,61,65,71,73,75,83]),
  ([21,45,51,57,75,77,90,122], [21,42,45,51,77,86,90,122]),
  ([42,61,69,73,84,90,113], [59,61,69,73,75,90,113]),
  ([57,65,71,73,75,79,118], [42,65,71,73,79,86,118]),
  ([21,42,55,63,71,84,90,106], [21,55,59,63,71,75,90,106]),
  ([43,55,57,63,67,75,79,99], [42,43,55,63,67,79,86,99]),
  ([42,45,47,51,53,55,61,84,94], [45,47,51,53,55,59,61,75,94]),
  ([57,67,71,75,83,90,95], [42,67,71,83,86,90,95]),
  ([21,42,43,45,47,51,61,67,71,84], [21,43,45,47,51,59,61,67,71,75]),
  ([57,75,90,97,105,114], [42,86,90,97,105,114]),
  ([21,42,47,55,61,65,67,84,90], [21,47,55,59,61,65,67,75,90]),
  ([21,43,53,55,57,61,63,75,110], [21,42,43,53,55,61,63,86,110]),
  ([21,42,43,45,53,84,90,154], [21,43,45,53,59,75,90,154]),
  ([45,53,57,65,73,75,81,89], [42,45,53,65,73,81,86,89]),
  ([21,42,43,45,47,61,71,84,118], [21,43,45,47,59,61,71,75,118]),
  ([21,43,47,57,61,63,65,75,106], [21,42,43,47,61,63,65,86,106]),
  ([42,47,55,63,71,83,84,87], [47,55,59,63,71,75,83,87]),
  ([45,47,53,57,65,75,90,106], [42,45,47,53,65,86,90,106]),
  ([42,65,71,77,79,84,114], [59,65,71,75,77,79,114]),
  ([21,43,47,51,57,61,75,81,102], [21,42,43,47,51,61,81,86,102]),
  ([21,42,51,55,67,84,102,110], [21,51,55,59,67,75,102,110]),
  ([51,57,61,67,69,75,77,81], [42,51,61,67,69,77,81,86]),
  ([42,63,65,73,84,95,110], [59,63,65,73,75,95,110]),
  ([53,57,65,75,90,93,105], [42,53,65,86,90,93,105]),
  ([21,42,45,73,81,84,85,101], [21,45,59,73,75,81,85,101]),
  ([57,65,75,89,94,158], [42,65,86,89,94,158]),
  ([42,67,73,79,81,84,106], [59,67,73,75,79,81,106]),
  ([21,47,55,57,61,63,65,75,94], [21,42,47,55,61,63,65,86,94]),
  ([21,42,47,55,79,84,94,110], [21,47,55,59,75,79,94,110]),
  ([47,57,61,67,69,75,79,83], [42,47,61,67,69,79,83,86]),
  ([21,42,47,53,55,61,67,84,102], [21,47,53,55,59,61,67,75,102]),
  ([21,45,47,57,65,67,71,75,90], [21,42,45,47,65,67,71,86,90]),
  ([21,42,43,45,47,53,55,69,73,84], [21,43,45,47,53,55,59,69,73,75]),
  ([21,43,45,53,57,75,114,130], [21,42,43,45,53,86,114,130]),
  ([42,51,63,71,84,106,115], [51,59,63,71,75,106,115]),
  ([21,45,47,51,57,61,63,75,118], [21,42,45,47,51,61,63,86,118]),
  ([42,43,51,55,61,84,94,102], [43,51,55,59,61,75,94,102]),
  ([51,55,57,63,71,75,79,87], [42,51,55,63,71,79,86,87]),
  ([42,65,67,79,84,94,101], [59,65,67,75,79,94,101]),
  ([21,43,45,47,57,67,69,75,114], [21,42,43,45,47,67,69,86,114]),
  ([42,51,55,63,73,81,83,84], [51,55,59,63,73,75,81,83]),
  ([21,57,75,117,126,142], [21,42,86,117,126,142]),
  ([21,42,45,53,55,63,79,84,90], [21,45,53,55,59,63,75,79,90]),
  ([57,63,73,75,79,81,110], [42,63,73,79,81,86,110]),
  ([21,42,43,51,71,84,90,130], [21,43,51,59,71,75,90,130]),
  ([45,53,57,61,65,75,81,101], [42,45,53,61,65,81,86,101]),
  ([21,42,43,45,47,65,67,84,118], [21,43,45,47,59,65,67,75,118]),
  ([21,45,47,55,57,63,69,75,106], [21,42,45,47,55,63,69,86,106]),
  ([42,47,51,55,69,84,90,94], [47,51,55,59,69,75,90,94]),
  ([57,75,94,97,102,113], [42,86,94,97,102,113]),
  ([42,67,71,84,87,90,91], [59,67,71,75,87,90,91]),
  ([21,45,47,53,57,67,71,75,102], [21,42,45,47,53,67,71,86,102]),
  ([21,42,43,65,73,84,90,114], [21,43,59,65,73,75,90,114]),
  ([21,43,45,47,53,57,63,65,69,75], [21,42,43,45,47,53,63,65,69,86]),
  ([21,42,43,47,53,61,71,84,110], [21,43,47,53,59,61,71,75,110]),
  ([21,45,53,57,61,65,71,75,90], [21,42,45,53,61,65,71,86,90]),
  ([21,42,61,69,77,84,85,93], [21,59,61,69,75,77,85,93]),
  ([43,45,51,57,71,75,94,102], [42,43,45,51,71,86,94,102]),
  ([21,42,47,51,53,61,67,84,106], [21,47,51,53,59,61,67,75,106]),
  ([21,45,47,51,55,57,61,75,126], [21,42,45,47,51,55,61,86,126]),
  ([42,81,84,97,106,122], [59,75,81,97,106,122]),
  ([47,57,61,63,71,75,77,87], [42,47,61,63,71,77,86,87]),
  ([21,42,43,45,61,69,73,84,94], [21,43,45,59,61,69,73,75,94]),
  ([21,43,45,53,57,61,69,75,114], [21,42,43,45,53,61,69,86,114])
]

def sT08 : List (List ℕ × List ℕ) := [
  ([21,42,43,45,51,53,61,65,67,84], [21,43,45,51,53,59,61,65,67,75]),
  ([43,57,75,79,130,154], [42,43,79,86,130,154]),
  ([42,61,73,84,85,90,97], [59,61,73,75,85,90,97]),
  ([57,63,71,75,87,91,94], [42,63,71,86,87,91,94]),
  ([42,77,84,102,109,118], [59,75,77,102,109,118]),
  ([43,47,57,67,75,79,83,87], [42,43,47,67,79,83,86,87]),
  ([21,42,47,51,55,61,77,84,94], [21,47,51,55,59,61,75,77,94]),
  ([21,43,51,55,57,63,75,83,90], [21,42,43,51,55,63,83,86,90]),
  ([42,55,63,65,71,73,79,84], [55,59,63,65,71,73,75,79]),
  ([57,75,79,83,118,126], [42,79,83,86,118,126]),
  ([21,42,45,51,63,65,71,84,90], [21,45,51,59,63,65,71,75,90]),
  ([21,47,51,53,57,61,63,75,110], [21,42,47,51,53,61,63,86,110]),
  ([42,73,84,90,121,122], [59,73,75,90,121,122]),
  ([21,57,65,73,75,77,81,89], [21,42,65,73,77,81,86,89]),
  ([42,47,67,83,84,94,115], [47,59,67,75,83,94,115]),
  ([57,67,69,75,79,85,106], [42,67,69,79,85,86,106]),
  ([42,47,51,55,71,84,87,95], [47,51,55,59,71,75,87,95]),
  ([21,47,57,65,75,77,90,106], [21,42,47,65,77,86,90,106]),
  ([21,42,43,45,51,63,69,84,114], [21,43,45,51,59,63,69,75,114]),
  ([21,45,53,55,57,65,73,75,94], [21,42,45,53,55,65,73,86,94]),
  ([21,42,61,65,71,84,188], [21,59,61,65,71,75,188]),
  ([51,57,61,63,73,75,77,81], [42,51,61,63,73,77,81,86]),
  ([21,42,45,51,53,65,69,84,102], [21,45,51,53,59,65,69,75,102]),
  ([57,65,73,75,77,90,101], [42,65,73,77,86,90,101]),
  ([21,42,45,69,84,85,89,97], [21,45,59,69,75,85,89,97]),
  ([57,69,75,106,114,117], [42,69,86,106,114,117]),
  ([42,53,73,83,84,91,106], [53,59,73,75,83,91,106]),
  ([21,45,47,51,57,71,75,77,94], [21,42,45,47,51,71,77,86,94]),
  ([21,42,43,45,69,84,90,138], [21,43,45,59,69,75,90,138]),
  ([53,57,63,67,69,71,75,83], [42,53,63,67,69,71,83,86]),
  ([21,42,45,51,53,63,71,84,102], [21,45,51,53,59,63,71,75,102]),
  ([21,51,53,55,57,65,71,75,90], [21,42,51,53,55,65,71,86,90]),
  ([21,42,43,45,47,51,53,69,77,84], [21,43,45,47,51,53,59,69,75,77]),
  ([21,47,55,57,63,75,90,130], [21,42,47,55,63,86,90,130]),
  ([42,55,67,79,84,99,106], [55,59,67,75,79,99,106]),
  ([51,57,67,75,79,94,115], [42,51,67,79,86,94,115]),
  ([42,43,51,53,63,84,90,106], [43,51,53,59,63,75,90,106]),
  ([21,47,53,57,75,77,102,106], [21,42,47,53,77,86,102,106]),
  ([21,42,43,51,55,69,73,84,94], [21,43,51,55,59,69,73,75,94]),
  ([21,43,51,53,55,57,69,75,114], [21,42,43,51,53,55,69,86,114]),
  ([42,51,61,67,71,73,83,84], [51,59,61,67,71,73,75,83]),
  ([57,75,90,93,109,114], [42,86,90,93,109,114]),
  ([21,42,43,51,65,67,69,84,90], [21,43,51,59,65,67,69,75,90]),
  ([21,45,47,53,57,65,73,75,102], [21,42,45,47,53,65,73,86,102]),
  ([42,79,84,102,107,118], [59,75,79,102,107,118]),
  ([45,57,61,65,69,75,77,89], [42,45,61,65,69,77,86,89]),
  ([21,42,43,51,53,55,65,84,118], [21,43,51,53,55,59,65,75,118]),
  ([57,65,67,75,81,87,106], [42,65,67,81,86,87,106]),
  ([42,43,51,63,79,83,84,87], [43,51,59,63,75,79,83,87]),
  ([57,75,85,90,93,138], [42,85,86,90,93,138]),
  ([21,42,43,51,63,67,71,84,90], [21,43,51,59,63,67,71,75,90]),
  ([57,63,69,75,79,93,102], [42,63,69,79,86,93,102]),
  ([21,42,43,47,51,84,110,134], [21,43,47,51,59,75,110,134]),
  ([53,57,61,65,71,75,77,79], [42,53,61,65,71,77,79,86]),
  ([21,42,45,47,51,61,71,84,110], [21,45,47,51,59,61,71,75,110]),
  ([51,57,67,71,75,106,111], [42,51,67,71,86,106,111]),
  ([21,42,43,63,71,84,90,118], [21,43,59,63,71,75,90,118]),
  ([45,47,51,57,67,75,90,106], [42,45,47,51,67,86,90,106]),
  ([42,63,69,73,84,95,106], [59,63,69,73,75,95,106]),
  ([43,45,47,51,53,57,73,75,94], [42,43,45,47,51,53,73,86,94]),
  ([21,42,53,55,81,84,90,106], [21,53,55,59,75,81,90,106]),
  ([51,55,57,65,71,75,81,83], [42,51,55,65,71,81,83,86]),
  ([21,42,43,51,53,67,69,84,102], [21,43,51,53,59,67,69,75,102]),
  ([21,47,55,57,61,63,69,75,90], [21,42,47,55,61,63,69,86,90]),
  ([42,47,53,67,73,77,84,89], [47,53,59,67,73,75,77,89]),
  ([57,75,85,90,109,122], [42,85,86,90,109,122]),
  ([42,61,67,71,77,84,130], [59,61,67,71,75,77,130]),
  ([53,57,71,73,75,91,118], [42,53,71,73,86,91,118]),
  ([21,42,43,53,69,84,102,118], [21,43,53,59,69,75,102,118]),
  ([47,51,55,57,67,75,87,99], [42,47,51,55,67,86,87,99]),
  ([42,43,45,47,53,55,69,84,94], [43,45,47,53,55,59,69,75,94]),
  ([57,61,65,75,81,93,106], [42,61,65,81,86,93,106]),
  ([21,42,43,45,47,51,55,65,79,84], [21,43,45,47,51,55,59,65,75,79]),
  ([21,45,51,53,57,75,102,134], [21,42,45,51,53,86,102,134]),
  ([21,42,45,47,51,71,81,84,90], [21,45,47,51,59,71,75,81,90]),
  ([57,65,69,73,75,97,102], [42,65,69,73,86,97,102]),
  ([42,67,84,87,106,146], [59,67,75,87,106,146]),
  ([21,45,57,61,75,77,85,117], [21,42,45,61,77,85,86,117]),
  ([42,43,83,84,91,94,95], [43,59,75,83,91,94,95]),
  ([57,63,73,75,79,85,106], [42,63,73,79,85,86,106]),
  ([21,42,45,53,79,84,94,114], [21,45,53,59,75,79,94,114]),
  ([45,51,53,57,61,75,90,106], [42,45,51,53,61,86,90,106]),
  ([21,42,45,47,53,65,69,84,106], [21,45,47,53,59,65,69,75,106]),
  ([21,45,51,53,57,65,75,77,94], [21,42,45,51,53,65,77,86,94]),
  ([21,42,45,67,69,84,94,110], [21,45,59,67,69,75,94,110]),
  ([53,57,63,65,69,73,75,83], [42,53,63,65,69,73,83,86]),
  ([21,42,45,47,51,65,67,84,110], [21,45,47,51,59,65,67,75,110]),
  ([21,43,53,57,61,65,73,75,90], [21,42,43,53,61,65,73,86,90]),
  ([42,45,53,65,69,73,84,101], [45,53,59,65,69,73,75,101]),
  ([55,57,75,110,118,123], [42,55,86,110,118,123]),
  ([21,42,45,47,53,63,71,84,106], [21,45,47,53,59,63,71,75,106]),
  ([55,57,75,79,85,93,94], [42,55,79,85,86,93,94]),
  ([21,42,45,47,65,84,110,118], [21,45,47,59,65,75,110,118]),
  ([21,43,45,47,51,57,63,67,69,75], [21,42,43,45,47,51,63,67,69,86]),
  ([21,42,43,45,47,69,79,84,102], [21,43,45,47,59,69,75,79,102]),
  ([21,45,51,57,61,67,71,75,90], [21,42,45,51,61,67,71,86,90]),
  ([42,45,61,65,71,77,84,87], [45,59,61,65,71,75,77,87]),
  ([45,51,57,67,71,75,172], [42,45,51,67,71,86,172]),
  ([42,47,67,79,84,106,107], [47,59,67,75,79,106,107]),
  ([21,43,45,47,57,63,69,75,118], [21,42,43,45,47,63,69,86,118])
]

def sT09 : List (List ℕ × List ℕ) := [
  ([21,42,51,55,83,84,90,106], [21,51,55,59,75,83,90,106]),
  ([21,45,57,61,71,75,90,118], [21,42,45,61,71,86,90,118]),
  ([42,43,45,47,51,61,65,84,94], [43,45,47,51,59,61,65,75,94]),
  ([21,43,47,55,57,71,75,79,90], [21,42,43,47,55,71,79,86,90]),
  ([42,51,61,65,67,71,84,91], [51,59,61,65,67,71,75,91]),
  ([21,45,47,57,75,89,90,114], [21,42,45,47,86,89,90,114]),
  ([21,42,43,51,63,65,73,84,90], [21,43,51,59,63,65,73,75,90]),
  ([51,57,75,77,81,87,110], [42,51,77,81,86,87,110]),
  ([21,42,51,53,69,84,94,118], [21,51,53,59,69,75,94,118]),
  ([53,57,61,65,69,73,75,85], [42,53,61,65,69,73,85,86]),
  ([21,42,45,51,53,61,65,84,110], [21,45,51,53,59,61,65,75,110]),
  ([21,43,45,51,57,67,73,75,106], [21,42,43,45,51,67,73,86,106]),
  ([42,51,55,67,71,79,83,84], [51,55,59,67,71,75,79,83]),
  ([21,51,57,65,73,75,94,102], [21,42,51,65,73,86,94,102]),
  ([42,47,79,84,90,91,99], [47,59,75,79,90,91,99]),
  ([57,65,75,77,81,89,94], [42,65,77,81,86,89,94]),
  ([21,42,43,47,51,84,102,142], [21,43,47,51,59,75,102,142]),
  ([21,43,45,51,53,57,61,63,69,75], [21,42,43,45,51,53,61,63,69,86]),
  ([42,55,71,79,83,84,118], [55,59,71,75,79,83,118]),
  ([21,45,53,55,57,69,73,75,90], [21,42,45,53,55,69,73,86,90]),
  ([21,42,61,65,73,81,84,105], [21,59,61,65,73,75,81,105]),
  ([57,69,75,85,118,134], [42,69,85,86,118,134]),
  ([21,42,43,47,53,67,69,84,106], [21,43,47,53,59,67,69,75,106]),
  ([21,47,51,53,57,67,73,75,94], [21,42,47,51,53,67,73,86,94]),
  ([21,42,55,65,69,84,94,102], [21,55,59,65,69,75,94,102]),
  ([47,55,57,69,71,75,79,85], [42,47,55,69,71,79,85,86]),
  ([21,42,43,47,61,65,67,84,102], [21,43,47,59,61,65,67,75,102]),
  ([57,67,71,75,81,90,97], [42,67,71,81,86,90,97]),
  ([42,51,63,65,69,73,84,85], [51,59,63,65,69,73,75,85]),
  ([21,47,53,57,73,75,94,118], [21,42,47,53,73,86,94,118]),
  ([21,42,45,51,53,65,81,84,90], [21,45,51,53,59,65,75,81,90]),
  ([53,57,61,75,81,101,110], [42,53,61,81,86,101,110]),
  ([42,45,47,55,63,84,90,106], [45,47,55,59,63,75,90,106]),
  ([43,47,57,61,71,75,90,94], [42,43,47,61,71,86,90,94]),
  ([21,42,47,53,55,67,69,84,94], [21,47,53,55,59,67,69,75,94]),
  ([57,67,71,75,79,90,99], [42,67,71,79,86,90,99]),
  ([42,47,61,67,71,77,83,84], [47,59,61,67,71,75,77,83]),
  ([21,47,55,57,71,75,90,122], [21,42,47,55,71,86,90,122]),
  ([42,43,45,47,53,63,65,84,90], [43,45,47,53,59,63,65,75,90]),
  ([21,43,47,53,57,63,69,75,110], [21,42,43,47,53,63,69,86,110]),
  ([42,84,89,94,105,118], [59,75,89,94,105,118]),
  ([21,53,57,61,71,75,94,106], [21,42,53,61,71,86,94,106]),
  ([42,67,71,83,84,91,94], [59,67,71,75,83,91,94]),
  ([55,57,75,77,83,85,106], [42,55,77,83,85,86,106]),
  ([42,47,55,63,67,79,84,95], [47,55,59,63,67,75,79,95]),
  ([45,47,53,57,65,75,94,102], [42,45,47,53,65,86,94,102]),
  ([21,42,43,47,51,55,67,84,122], [21,43,47,51,55,59,67,75,122]),
  ([21,45,47,51,57,67,73,75,102], [21,42,45,47,51,67,73,86,102]),
  ([42,43,45,53,61,84,90,114], [43,45,53,59,61,75,90,114]),
  ([53,57,63,67,69,73,75,81], [42,53,63,67,69,73,81,86]),
  ([21,42,43,51,53,61,67,84,110], [21,43,51,53,59,61,67,75,110]),
  ([21,45,51,57,61,65,73,75,90], [21,42,45,51,61,65,73,86,90]),
  ([21,42,65,69,73,77,84,101], [21,59,65,69,73,75,77,101]),
  ([21,45,53,57,67,75,102,118], [21,42,45,53,67,86,102,118]),
  ([42,55,67,69,77,84,138], [55,59,67,69,75,77,138]),
  ([21,45,47,53,57,67,75,79,94], [21,42,45,47,53,67,79,86,94]),
  ([21,42,43,53,61,84,110,118], [21,43,53,59,61,75,110,118]),
  ([21,43,45,47,51,53,57,63,75,83], [21,42,43,45,47,51,53,63,83,86]),
  ([21,42,45,47,55,67,69,84,102], [21,45,47,55,59,67,69,75,102]),
  ([21,43,53,55,57,65,75,79,90], [21,42,43,53,55,65,79,86,90]),
  ([42,45,63,69,73,77,79,84], [45,59,63,69,73,75,77,79]),
  ([57,61,75,101,118,126], [42,61,86,101,118,126]),
  ([21,42,47,53,61,65,69,84,90], [21,47,53,59,61,65,69,75,90]),
  ([51,57,75,83,87,91,94], [42,51,83,86,87,91,94]),
  ([42,43,47,51,69,84,94,102], [43,47,51,59,69,75,94,102]),
  ([43,47,57,65,67,75,90,94], [42,43,47,65,67,86,90,94]),
  ([21,42,47,51,61,65,67,84,94], [21,47,51,59,61,65,67,75,94]),
  ([47,57,75,77,79,89,114], [42,47,77,79,86,89,114]),
  ([42,43,67,69,71,73,83,84], [43,59,67,69,71,73,75,83]),
  ([21,53,55,57,73,75,94,110], [21,42,53,55,73,86,94,110]),
  ([21,42,47,53,61,63,71,84,90], [21,47,53,59,61,63,71,75,90]),
  ([21,45,51,53,57,61,73,75,102], [21,42,45,51,53,61,73,86,102]),
  ([21,42,51,53,69,84,102,110], [21,51,53,59,69,75,102,110]),
  ([45,53,57,65,75,77,81,85], [42,45,53,65,77,81,85,86]),
  ([42,53,63,83,84,89,118], [53,59,63,75,83,89,118]),
  ([47,57,65,75,89,99,106], [42,47,65,86,89,99,106]),
  ([21,42,43,53,81,84,90,118], [21,43,53,59,75,81,90,118]),
  ([21,57,61,67,75,77,180], [21,42,61,67,77,86,180]),
  ([42,63,67,83,84,90,103], [59,63,67,75,83,90,103]),
  ([55,57,75,77,85,87,102], [42,55,77,85,86,87,102]),
  ([21,42,45,51,53,84,106,130], [21,45,51,53,59,75,106,130]),
  ([21,43,45,47,51,53,57,61,75,85], [21,42,43,45,47,51,53,61,85,86]),
  ([21,42,45,53,55,61,69,84,102], [21,45,53,55,59,61,69,75,102]),
  ([21,45,51,53,57,69,75,77,90], [21,42,45,51,53,69,77,86,90]),
  ([42,84,85,89,110,122], [59,75,85,89,110,122]),
  ([43,47,53,57,67,75,94,102], [42,43,47,53,67,86,94,102]),
  ([21,42,45,47,51,67,69,84,106], [21,45,47,51,59,67,69,75,106]),
  ([21,43,51,53,57,63,75,81,94], [21,42,43,51,53,63,81,86,94]),
  ([42,43,51,53,55,84,90,114], [43,51,53,55,59,75,90,114]),
  ([51,57,63,67,69,73,75,83], [42,51,63,67,69,73,83,86]),
  ([42,69,73,79,83,84,102], [59,69,73,75,79,83,102]),
  ([21,43,51,57,61,67,73,75,90], [21,42,43,51,61,67,73,86,90]),
  ([42,61,63,65,67,73,77,84], [59,61,63,65,67,73,75,77]),
  ([21,47,53,57,73,75,102,110], [21,42,47,53,73,86,102,110]),
  ([42,45,69,77,84,93,122], [45,59,69,75,77,93,122]),
  ([57,65,69,75,77,85,110], [42,65,69,77,85,86,110]),
  ([21,42,47,55,84,87,90,106], [21,47,55,59,75,87,90,106]),
  ([43,55,57,63,71,75,83,91], [42,43,55,63,71,83,86,91]),
  ([21,42,47,53,55,63,73,84,94], [21,47,53,55,59,63,73,75,94]),
  ([51,57,75,79,83,90,103], [42,51,79,83,86,90,103])
]

def sT10 : List (List ℕ × List ℕ) := [
  ([21,42,43,45,47,51,53,55,84,91], [21,43,45,47,51,53,55,59,75,91]),
  ([21,43,45,57,61,75,90,146], [21,42,43,45,61,86,90,146]),
  ([42,43,45,47,51,61,69,84,90], [43,45,47,51,59,61,69,75,90]),
  ([21,45,47,51,57,63,69,75,110], [21,42,45,47,51,63,69,86,110]),
  ([42,84,89,102,105,110], [59,75,89,102,105,110]),
  ([21,51,55,57,71,75,102,106], [21,42,51,55,71,86,102,106]),
  ([42,47,51,55,84,126,127], [47,51,55,59,75,126,127]),
  ([21,43,45,47,57,67,75,77,106], [21,42,43,45,47,67,77,86,106]),
  ([42,47,55,67,71,79,84,87], [47,55,59,67,71,75,79,87]),
  ([43,45,53,57,69,75,90,106], [42,43,45,53,69,86,90,106]),
  ([21,42,45,51,53,61,69,84,106], [21,45,51,53,59,61,69,75,106]),
  ([21,43,51,53,57,65,71,75,102], [21,42,43,51,53,65,71,86,102]),
  ([21,42,55,61,65,84,94,110], [21,55,59,61,65,75,94,110]),
  ([51,57,65,69,71,73,75,77], [42,51,65,69,71,73,77,86]),
  ([42,65,69,77,84,93,102], [59,65,69,75,77,93,102]),
  ([57,69,75,77,81,89,90], [42,69,77,81,86,89,90]),
  ([21,42,53,65,73,84,93,101], [21,53,59,65,73,75,93,101]),
  ([57,75,87,91,102,126], [42,86,87,91,102,126]),
  ([42,63,65,83,84,89,106], [59,63,65,75,83,89,106]),
  ([21,43,55,57,61,63,69,75,94], [21,42,43,55,61,63,69,86,94]),
  ([21,42,43,65,81,84,90,106], [21,43,59,65,75,81,90,106]),
  ([21,43,47,51,55,57,61,63,65,75], [21,42,43,47,51,55,61,63,65,86]),
  ([21,42,45,53,55,63,67,84,102], [21,45,53,55,59,63,67,75,102]),
  ([45,47,51,53,55,57,65,75,90], [42,45,47,51,53,55,65,86,90]),
  ([42,55,61,65,69,77,79,84], [55,59,61,65,69,75,77,79]),
  ([57,67,75,87,114,138], [42,67,86,87,114,138]),
  ([42,43,63,84,91,103,106], [43,59,63,75,91,103,106]),
  ([21,43,45,53,55,57,71,75,118], [21,42,43,45,53,55,71,86,118]),
  ([42,43,51,53,63,84,94,102], [43,51,53,59,63,75,94,102]),
  ([21,53,57,61,63,75,94,114], [21,42,53,61,63,86,94,114]),
  ([21,42,43,45,51,71,81,84,94], [21,43,45,51,59,71,75,81,94]),
  ([21,45,47,53,57,61,73,75,106], [21,42,45,47,53,61,73,86,106]),
  ([42,55,61,63,71,77,79,84], [55,59,61,63,71,75,77,79]),
  ([21,45,57,65,71,75,94,110], [21,42,45,65,71,86,94,110]),
  ([42,67,73,79,84,90,97], [59,67,73,75,79,90,97]),
  ([53,57,75,77,85,89,102], [42,53,77,85,86,89,102]),
  ([21,42,47,61,65,84,102,110], [21,47,59,61,65,75,102,110]),
  ([21,53,57,61,73,75,93,105], [21,42,53,61,73,86,93,105]),
  ([21,42,43,45,53,65,69,84,110], [21,43,45,53,59,65,69,75,110]),
  ([43,57,69,73,75,106,115], [42,43,69,73,86,106,115]),
  ([42,43,51,63,67,71,84,111], [43,51,59,63,67,71,75,111]),
  ([21,43,51,55,57,75,90,146], [21,42,43,51,55,86,90,146]),
  ([42,43,45,47,51,63,67,84,90], [43,45,47,51,59,63,67,75,90]),
  ([21,45,53,55,57,61,75,77,94], [21,42,45,53,55,61,77,86,94]),
  ([42,69,84,101,102,134], [59,69,75,101,102,134]),
  ([45,57,65,69,71,75,77,79], [42,45,65,69,71,77,79,86]),
  ([21,42,45,47,55,61,67,84,110], [21,45,47,55,59,61,67,75,110]),
  ([21,45,47,57,61,65,75,77,90], [21,42,45,47,61,65,77,86,90]),
  ([42,43,45,47,63,84,90,118], [43,45,47,59,63,75,90,118]),
  ([45,47,51,57,67,75,94,102], [42,45,47,51,67,86,94,102]),
  ([21,42,45,51,53,63,67,84,106], [21,45,51,53,59,63,67,75,106]),
  ([21,45,47,51,53,57,63,75,126], [21,42,45,47,51,53,63,86,126]),
  ([42,43,47,51,61,84,94,110], [43,47,51,59,61,75,94,110]),
  ([51,57,63,65,67,75,79,81], [42,51,63,65,67,79,81,86]),
  ([42,67,73,79,84,85,102], [59,67,73,75,79,85,102]),
  ([55,57,65,75,90,97,99], [42,55,65,86,90,97,99]),
  ([42,53,61,63,65,81,83,84], [53,59,61,63,65,75,81,83]),
  ([21,45,51,57,75,77,102,110], [21,42,45,51,77,86,102,110]),
  ([21,42,43,45,53,65,84,89,90], [21,43,45,53,59,65,75,89,90]),
  ([21,43,47,55,57,63,75,83,94], [21,42,43,47,55,63,83,86,94]),
  ([21,42,51,53,61,84,90,130], [21,51,53,59,61,75,90,130]),
  ([47,51,57,63,71,75,83,91], [42,47,51,63,71,83,86,91]),
  ([21,42,45,47,63,65,71,84,94], [21,45,47,59,63,65,71,75,94]),
  ([43,47,51,53,55,57,67,75,90], [42,43,47,51,53,55,67,86,90]),
  ([42,55,63,65,67,77,79,84], [55,59,63,65,67,75,77,79]),
  ([57,69,75,101,114,122], [42,69,86,101,114,122]),
  ([42,43,45,51,53,61,63,84,90], [43,45,51,53,59,61,63,75,90]),
  ([21,45,47,53,57,61,75,77,102], [21,42,45,47,53,61,77,86,102]),
  ([42,73,84,94,118,121], [59,73,75,94,118,121]),
  ([21,53,57,61,69,75,93,109], [21,42,53,61,69,86,93,109]),
  ([21,42,47,51,53,55,61,84,118], [21,47,51,53,55,59,61,75,118]),
  ([21,47,51,53,55,57,73,75,106], [21,42,47,51,53,55,73,86,106]),
  ([42,43,47,51,81,84,90,94], [43,47,51,59,75,81,90,94]),
  ([45,51,53,57,61,75,94,102], [42,45,51,53,61,86,94,102]),
  ([42,63,67,77,84,85,114], [59,63,67,75,77,85,114]),
  ([57,65,69,75,83,87,102], [42,65,69,83,86,87,102]),
  ([42,61,77,84,102,166], [59,61,75,77,102,166]),
  ([21,43,45,51,53,55,57,65,73,75], [21,42,43,45,51,53,55,65,73,86]),
  ([42,69,71,73,83,84,110], [59,69,71,73,75,83,110]),
  ([21,43,45,57,65,69,73,75,90], [21,42,43,45,65,69,73,86,90]),
  ([42,45,53,69,73,77,84,89], [45,53,59,69,73,75,77,89]),
  ([21,43,51,57,63,75,102,126], [21,42,43,51,63,86,102,126]),
  ([42,63,67,81,84,89,106], [59,63,67,75,81,89,106]),
  ([21,47,51,57,61,63,69,75,94], [21,42,47,51,61,63,69,86,94]),
  ([21,42,47,55,79,84,90,114], [21,47,55,59,75,79,90,114]),
  ([47,57,67,69,71,73,75,79], [42,47,67,69,71,73,79,86]),
  ([21,42,45,47,51,63,77,84,102], [21,45,47,51,59,63,75,77,102]),
  ([21,47,51,55,57,65,75,77,90], [21,42,47,51,55,65,77,86,90]),
  ([42,55,61,63,69,73,84,85], [55,59,61,63,69,73,75,85]),
  ([21,43,45,53,57,75,110,134], [21,42,43,45,53,86,110,134]),
  ([21,42,45,53,55,61,81,84,90], [21,45,53,55,59,61,75,81,90]),
  ([21,45,47,51,53,57,71,75,118], [21,42,45,47,51,53,71,86,118]),
  ([21,42,51,55,83,84,94,102], [21,51,55,59,75,83,94,102]),
  ([43,51,57,61,67,75,90,94], [42,43,51,61,67,86,90,94]),
  ([21,42,43,47,65,67,69,84,94], [21,43,47,59,65,67,69,75,94]),
  ([55,57,75,79,87,90,95], [42,55,79,86,87,90,95]),
  ([42,43,63,65,71,73,84,91], [43,59,63,65,71,73,75,91]),
  ([21,51,55,57,67,75,90,122], [21,42,51,55,67,86,90,122]),
  ([42,73,79,81,83,84,90], [59,73,75,79,81,83,90]),
  ([21,43,45,53,57,69,73,75,102], [21,42,43,45,53,69,73,86,102])
]

def sT11 : List (List ℕ × List ℕ) := [
  ([21,42,43,51,71,84,106,114], [21,43,51,59,71,75,106,114]),
  ([21,57,61,69,73,75,81,101], [21,42,61,69,73,81,86,101]),
  ([21,42,43,47,63,67,71,84,94], [21,43,47,59,63,67,71,75,94]),
  ([21,45,47,53,55,57,75,79,106], [21,42,45,47,53,55,79,86,106]),
  ([21,42,45,65,67,84,94,114], [21,45,59,65,67,75,94,114]),
  ([21,45,47,57,65,75,94,134], [21,42,45,47,65,86,94,134]),
  ([21,42,43,47,51,67,84,87,90], [21,43,47,51,59,67,75,87,90]),
  ([21,45,47,55,57,65,71,75,102], [21,42,45,47,55,65,71,86,102]),
  ([42,79,83,84,106,138], [59,75,79,83,106,138]),
  ([53,57,61,69,71,73,75,79], [42,53,61,69,71,73,79,86]),
  ([42,63,69,79,84,85,110], [59,63,69,75,79,85,110]),
  ([51,57,71,75,83,95,106], [42,51,71,83,86,95,106]),
  ([42,45,53,61,69,77,84,101], [45,53,59,61,69,75,77,101]),
  ([43,47,55,57,65,75,90,106], [42,43,47,55,65,86,90,106]),
  ([21,42,47,51,55,61,65,84,106], [21,47,51,55,59,61,65,75,106]),
  ([57,67,75,79,81,85,94], [42,67,79,81,85,86,94]),
  ([42,67,71,84,126,142], [59,67,71,75,126,142]),
  ([51,55,57,65,67,75,81,87], [42,51,55,65,67,81,86,87]),
  ([21,42,43,53,61,65,69,84,94], [21,43,53,59,61,65,69,75,94]),
  ([57,65,67,75,87,90,97], [42,65,67,86,87,90,97]),
  ([42,55,61,65,71,73,81,84], [55,59,61,65,71,73,75,81]),
  ([21,43,51,57,71,75,102,118], [21,42,43,51,71,86,102,118]),
  ([42,65,77,81,84,90,93], [59,65,75,77,81,90,93]),
  ([43,45,47,51,55,57,71,75,94], [42,43,45,47,51,55,71,86,94]),
  ([42,45,47,55,63,84,94,102], [45,47,55,59,63,75,94,102]),
  ([43,47,55,57,67,75,79,115], [42,43,47,55,67,79,86,115]),
  ([21,42,43,53,61,63,71,84,94], [21,43,53,59,61,63,71,75,94]),
  ([45,57,75,77,81,97,106], [42,45,77,81,86,97,106]),
  ([42,51,63,69,71,73,79,84], [51,59,63,69,71,73,75,79]),
  ([21,43,57,65,73,75,94,110], [21,42,43,65,73,86,94,110]),
  ([21,42,51,53,61,63,67,84,90], [21,51,53,59,61,63,67,75,90]),
  ([21,45,51,53,55,57,71,75,110], [21,42,45,51,53,55,71,86,110]),
  ([42,81,84,90,113,122], [59,75,81,90,113,122]),
  ([21,53,57,69,75,77,85,101], [21,42,53,69,77,85,86,101]),
  ([42,55,67,84,91,94,99], [55,59,67,75,91,94,99]),
  ([21,45,47,51,57,65,71,75,106], [21,42,45,47,51,65,71,86,106]),
  ([21,42,47,61,69,84,102,106], [21,47,59,61,69,75,102,106]),
  ([21,51,57,61,75,77,94,102], [21,42,51,61,77,86,94,102]),
  ([21,42,43,47,53,55,73,84,114], [21,43,47,53,55,59,73,75,114]),
  ([21,45,51,53,57,69,73,75,94], [21,42,45,51,53,69,73,86,94]),
  ([42,55,84,94,118,139], [55,59,75,94,118,139]),
  ([53,57,65,67,69,73,75,79], [42,53,65,67,69,73,79,86]),
  ([21,42,43,45,61,65,69,84,102], [21,43,45,59,61,65,69,75,102]),
  ([57,61,65,75,90,93,97], [42,61,65,86,90,93,97]),
  ([21,42,65,69,77,84,85,89], [21,59,65,69,75,77,85,89]),
  ([21,43,47,57,67,75,94,134], [21,42,43,47,67,86,94,134]),
  ([42,51,73,83,84,93,106], [51,59,73,75,83,93,106]),
  ([21,45,47,57,61,67,71,75,94], [21,42,45,47,61,67,71,86,94]),
  ([21,42,43,45,69,84,110,118], [21,43,45,59,69,75,110,118]),
  ([53,57,63,67,71,73,75,79], [42,53,63,67,71,73,79,86]),
  ([21,42,43,45,61,63,71,84,102], [21,43,45,59,61,63,71,75,102]),
  ([21,43,55,57,61,65,71,75,90], [21,42,43,55,61,65,71,86,90]),
  ([21,42,45,47,51,53,55,65,69,84], [21,45,47,51,53,55,59,65,69,75]),
  ([21,47,55,57,63,75,106,114], [21,42,47,55,63,86,106,114]),
  ([42,61,69,77,84,90,109], [59,61,69,75,77,90,109]),
  ([51,57,67,75,94,95,99], [42,51,67,86,94,95,99]),
  ([21,42,55,77,81,84,172], [21,55,59,75,77,81,172]),
  ([21,47,51,57,71,75,94,122], [21,42,47,51,71,86,94,122]),
  ([21,42,43,53,63,65,67,84,94], [21,43,53,59,63,65,67,75,94]),
  ([21,43,47,53,57,63,65,75,114], [21,42,43,47,53,63,65,86,114]),
  ([21,42,45,47,51,53,55,63,71,84], [21,45,47,51,53,55,59,63,71,75]),
  ([57,75,94,95,99,118], [42,86,94,95,99,118]),
  ([21,42,45,47,63,69,71,84,90], [21,45,47,59,63,69,71,75,90]),
  ([21,43,45,47,57,67,73,75,110], [21,42,43,45,47,67,73,86,110]),
  ([42,79,84,90,107,130], [59,75,79,90,107,130]),
  ([21,45,57,65,69,75,89,117], [21,42,45,65,69,86,89,117]),
  ([42,61,63,81,83,84,118], [59,61,63,75,81,83,118]),
  ([57,63,73,75,81,83,106], [42,63,73,81,83,86,106]),
  ([42,43,55,61,63,84,90,94], [43,55,59,61,63,75,90,94]),
  ([21,43,53,57,61,75,94,134], [21,42,43,53,61,86,94,134]),
  ([42,55,79,83,84,90,99], [55,59,75,79,83,90,99]),
  ([21,43,53,55,57,61,71,75,102], [21,42,43,53,55,61,71,86,102]),
  ([21,42,45,51,53,84,114,122], [21,45,51,53,59,75,114,122]),
  ([21,43,45,47,53,55,57,65,75,77], [21,42,43,45,47,53,55,65,77,86]),
  ([42,55,69,84,85,87,110], [55,59,69,75,85,87,110]),
  ([21,43,47,51,57,67,71,75,106], [21,42,43,47,51,67,71,86,106]),
  ([21,42,53,65,73,81,84,113], [21,53,59,65,73,75,81,113]),
  ([45,51,57,61,75,77,172], [42,45,51,61,77,86,172]),
  ([42,67,69,77,84,87,106], [59,67,69,75,77,87,106]),
  ([43,45,51,53,55,57,65,75,94], [42,43,45,51,53,55,65,86,94]),
  ([21,42,61,63,65,84,90,106], [21,59,61,63,65,75,90,106]),
  ([53,55,57,63,69,75,79,87], [42,53,55,63,69,79,86,87]),
  ([21,42,45,51,61,65,69,84,94], [21,45,51,59,61,65,69,75,94]),
  ([21,47,53,55,57,69,71,75,90], [21,42,47,53,55,69,71,86,90]),
  ([42,51,61,65,71,77,81,84], [51,59,61,65,71,75,77,81]),
  ([57,75,85,102,109,110], [42,85,86,102,109,110]),
  ([42,47,55,84,87,106,111], [47,55,59,75,87,106,111]),
  ([21,47,51,55,57,67,71,75,94], [21,42,47,51,55,67,71,86,94]),
  ([21,42,47,55,84,87,94,102], [21,47,55,59,75,87,94,102]),
  ([43,47,57,63,75,79,83,91], [42,43,47,63,79,83,86,91]),
  ([21,42,45,51,61,63,71,84,94], [21,45,51,59,61,63,71,75,94]),
  ([57,61,73,75,81,85,106], [42,61,73,81,85,86,106]),
  ([21,42,43,47,51,53,55,67,69,84], [21,43,47,51,53,55,59,67,69,75]),
  ([21,47,55,57,71,75,94,118], [21,42,47,55,71,86,94,118]),
  ([42,65,77,79,84,90,95], [59,65,75,77,79,90,95]),
  ([57,69,71,75,77,79,110], [42,69,71,77,79,86,110]),
  ([21,42,43,45,53,84,118,126], [21,43,45,53,59,75,118,126]),
  ([45,47,51,55,57,75,102,106], [42,45,47,51,55,86,102,106]),
  ([21,42,43,47,53,55,69,84,118], [21,43,47,53,55,59,69,75,118]),
  ([21,43,51,53,57,61,71,75,106], [21,42,43,51,53,61,71,86,106])
]

def sT12 : List (List ℕ × List ℕ) := [
  ([42,43,51,67,71,83,84,91], [43,51,59,67,71,75,83,91]),
  ([43,45,53,57,69,75,94,102], [42,43,45,53,69,86,94,102]),
  ([21,42,47,51,55,63,79,84,90], [21,47,51,55,59,63,75,79,90]),
  ([21,45,53,57,61,65,67,75,94], [21,42,45,53,61,65,67,86,94]),
  ([21,42,47,65,69,84,94,110], [21,47,59,65,69,75,94,110]),
  ([55,57,65,67,69,73,75,77], [42,55,65,67,69,73,77,86]),
  ([21,42,43,45,51,63,73,84,110], [21,43,45,51,59,63,73,75,110]),
  ([21,43,45,53,57,73,75,81,90], [21,42,43,45,53,73,81,86,90]),
  ([42,45,61,65,69,73,84,93], [45,59,61,65,69,73,75,93]),
  ([57,75,83,90,95,138], [42,83,86,90,95,138]),
  ([42,55,73,81,84,91,106], [55,59,73,75,81,91,106]),
  ([21,51,53,55,57,61,71,75,94], [21,42,51,53,55,61,71,86,94]),
  ([21,42,43,65,81,84,94,102], [21,43,59,65,75,81,94,102]),
  ([21,43,45,47,51,53,57,67,75,79], [21,42,43,45,47,51,53,67,79,86]),
  ([42,65,73,77,84,94,97], [59,65,73,75,77,94,97]),
  ([21,47,51,57,61,65,71,75,90], [21,42,47,51,61,65,71,86,90]),
  ([21,42,43,45,47,53,61,63,73,84], [21,43,45,47,53,59,61,63,73,75]),
  ([21,43,45,53,57,75,106,138], [21,42,43,45,53,86,106,138]),
  ([21,42,45,53,63,65,69,84,90], [21,45,53,59,63,65,69,75,90]),
  ([21,43,45,47,53,57,75,79,118], [21,42,43,45,47,53,79,86,118]),
  ([42,69,84,85,114,138], [59,69,75,85,114,138]),
  ([21,45,57,63,69,75,94,114], [21,42,45,63,69,86,94,114]),
  ([21,42,45,51,63,65,67,84,94], [21,45,51,59,63,65,67,75,94]),
  ([21,45,47,51,57,63,65,75,114], [21,42,45,47,51,63,65,86,114]),
  ([42,47,63,69,71,77,79,84], [47,59,63,69,71,75,77,79]),
  ([57,75,95,99,102,110], [42,86,95,99,102,110]),
  ([21,42,45,47,55,61,84,87,90], [21,45,47,55,59,61,75,87,90]),
  ([21,43,51,53,55,57,73,75,110], [21,42,43,51,53,55,73,86,110]),
  ([21,42,45,63,65,84,94,118], [21,45,59,63,65,75,94,118]),
  ([45,53,57,69,73,75,81,85], [42,45,53,69,73,81,85,86]),
  ([21,42,43,47,51,61,65,84,118], [21,43,47,51,59,61,65,75,118]),
  ([21,43,51,53,57,65,67,75,106], [21,42,43,51,53,65,67,86,106]),
  ([42,47,51,61,63,84,90,94], [47,51,59,61,63,75,90,94]),
  ([21,45,51,57,61,75,94,134], [21,42,45,51,61,86,94,134]),
  ([42,67,79,83,84,87,90], [59,67,75,79,83,87,90]),
  ([21,45,47,53,57,69,75,77,94], [21,42,45,47,53,69,77,86,94]),
  ([21,42,43,73,81,84,188], [21,43,59,73,75,81,188]),
  ([53,55,57,61,71,73,75,93], [42,53,55,61,71,73,86,93]),
  ([42,55,63,84,85,93,110], [55,59,63,75,85,93,110]),
  ([53,57,63,75,90,94,106], [42,53,63,86,90,94,106]),
  ([21,42,53,61,77,84,93,101], [21,53,59,61,75,77,93,101]),
  ([43,51,55,57,61,75,90,106], [42,43,51,55,61,86,90,106]),
  ([21,42,43,47,55,65,69,84,106], [21,43,47,55,59,65,69,75,106]),
  ([21,51,53,55,57,65,67,75,94], [21,42,51,53,55,65,67,86,94]),
  ([21,42,47,61,81,84,90,106], [21,47,59,61,75,81,90,106]),
  ([47,55,57,63,75,77,79,85], [42,47,55,63,77,79,85,86]),
  ([21,42,43,45,47,67,81,84,102], [21,43,45,47,59,67,75,81,102]),
  ([21,43,45,51,57,73,75,83,90], [21,42,43,45,51,73,83,86,90]),
  ([42,53,61,67,69,73,83,84], [53,59,61,67,69,73,75,83]),
  ([21,53,55,57,65,75,94,118], [21,42,53,55,65,86,94,118]),
  ([21,42,43,45,61,65,81,84,90], [21,43,45,59,61,65,75,81,90]),
  ([57,63,75,79,83,87,94], [42,63,79,83,86,87,94]),
  ([21,42,47,53,65,84,106,114], [21,47,53,59,65,75,106,114]),
  ([47,55,57,63,67,75,83,91], [42,47,55,63,67,83,86,91]),
  ([42,61,69,84,87,94,95], [59,61,69,75,87,94,95]),
  ([55,57,67,73,75,97,114], [42,55,67,73,86,97,114]),
  ([21,42,43,47,51,53,55,63,73,84], [21,43,47,51,53,55,59,63,73,75]),
  ([21,47,55,57,71,75,102,110], [21,42,47,55,71,86,102,110]),
  ([21,42,43,53,63,67,69,84,90], [21,43,53,59,63,67,69,75,90]),
  ([21,43,45,53,55,57,75,79,110], [21,42,43,45,53,55,79,86,110]),
  ([42,69,84,93,110,134], [59,69,75,93,110,134]),
  ([21,45,53,57,61,75,85,141], [21,42,45,53,61,85,86,141]),
  ([21,42,43,47,51,67,83,84,94], [21,43,47,51,59,67,75,83,94]),
  ([21,43,45,47,57,65,75,79,106], [21,42,43,45,47,65,79,86,106]),
  ([42,43,45,47,55,84,102,114], [43,45,47,55,59,75,102,114]),
  ([21,53,57,67,69,75,94,102], [21,42,53,67,69,86,94,102]),
  ([42,67,69,77,79,84,114], [59,67,69,75,77,79,114]),
  ([21,47,51,53,57,65,67,75,102], [21,42,47,51,53,65,67,86,102]),
  ([21,42,53,63,65,84,94,110], [21,53,59,63,65,75,94,110]),
  ([55,57,63,65,69,73,75,81], [42,55,63,65,69,73,81,86]),
  ([21,42,43,45,53,61,81,84,102], [21,43,45,53,59,61,75,81,102]),
  ([57,69,73,75,85,89,90], [42,69,73,85,86,89,90]),
  ([42,45,61,69,73,77,81,84], [45,59,61,69,73,75,77,81]),
  ([21,47,53,57,65,75,102,118], [21,42,47,53,65,86,102,118]),
  ([42,65,67,79,84,89,106], [59,65,67,75,79,89,106]),
  ([21,45,47,55,57,65,75,79,94], [21,42,45,47,55,65,79,86,94]),
  ([21,42,45,47,65,84,102,126], [21,45,47,59,65,75,102,126]),
  ([21,43,45,47,51,55,57,67,75,77], [21,42,43,45,47,51,55,67,77,86]),
  ([42,65,73,81,84,93,94], [59,65,73,75,81,93,94]),
  ([43,45,51,53,55,57,69,75,90], [42,43,45,51,53,55,69,86,90]),
  ([42,53,63,65,69,77,79,84], [53,59,63,65,69,75,77,79]),
  ([53,57,75,109,114,130], [42,53,86,109,114,130]),
  ([21,42,45,47,53,73,77,84,90], [21,45,47,53,59,73,75,77,90]),
  ([21,45,47,53,55,57,67,75,118], [21,42,45,47,53,55,67,86,118]),
  ([42,84,94,95,102,115], [59,75,94,95,102,115]),
  ([43,45,47,55,57,75,94,122], [42,43,45,47,55,86,94,122]),
  ([21,42,43,51,61,63,73,84,94], [21,43,51,59,61,63,73,75,94]),
  ([21,43,51,53,57,61,63,75,114], [21,42,43,51,53,61,63,86,114]),
  ([21,42,43,45,47,53,55,63,79,84], [21,43,45,47,53,55,59,63,75,79]),
  ([43,45,53,57,61,75,94,110], [42,43,45,53,61,86,94,110]),
  ([21,42,43,51,55,65,81,84,90], [21,43,51,55,59,65,75,81,90]),
  ([21,43,45,51,57,65,71,75,110], [21,42,43,45,51,65,71,86,110]),
  ([21,42,45,63,65,84,102,110], [21,45,59,63,65,75,102,110]),
  ([21,57,69,73,75,77,81,85], [21,42,69,73,77,81,85,86]),
  ([42,67,71,79,84,94,95], [59,67,71,75,79,94,95]),
  ([21,45,47,55,57,61,71,75,106], [21,42,45,47,55,61,71,86,106]),
  ([42,43,51,63,71,83,84,95], [43,51,59,63,71,75,83,95]),
  ([21,45,47,57,65,75,106,122], [21,42,45,47,65,86,106,122]),
  ([42,65,71,73,83,84,114], [59,65,71,73,75,83,114]),
  ([47,57,75,77,79,101,102], [42,47,77,79,86,101,102])
]

def sT13 : List (List ℕ × List ℕ) := [
  ([21,42,45,51,53,84,110,126], [21,45,51,53,59,75,110,126]),
  ([21,45,47,51,53,55,57,61,73,75], [21,42,45,47,51,53,55,61,73,86]),
  ([21,42,47,51,53,55,69,84,110], [21,47,51,53,55,59,69,75,110]),
  ([21,45,53,57,61,67,69,75,90], [21,42,45,53,61,67,69,86,90]),
  ([42,45,47,51,55,84,94,114], [45,47,51,55,59,75,94,114]),
  ([43,47,55,57,65,75,94,102], [42,43,47,55,65,86,94,102]),
  ([21,42,43,53,55,63,65,84,106], [21,43,53,55,59,63,65,75,106]),
  ([57,67,69,75,87,89,94], [42,67,69,86,87,89,94]),
  ([42,43,45,51,63,84,94,110], [43,45,51,59,63,75,94,110]),
  ([51,53,57,67,73,75,79,83], [42,51,53,67,73,79,83,86]),
  ([21,42,45,51,53,61,81,84,94], [21,45,51,53,59,61,75,81,94]),
  ([21,43,45,51,57,65,75,90,91], [21,42,43,45,51,65,86,90,91]),
  ([42,53,65,67,71,73,77,84], [53,59,65,67,71,73,75,77]),
  ([21,53,55,57,65,75,102,110], [21,42,53,55,65,86,102,110]),
  ([42,69,73,77,84,90,97], [59,69,73,75,77,90,97]),
  ([21,43,47,55,57,67,75,79,94], [21,42,43,47,55,67,79,86,94]),
  ([21,42,43,47,67,84,102,126], [21,43,47,59,67,75,102,126]),
  ([47,51,57,67,71,75,79,91], [42,47,51,67,71,79,86,91]),
  ([42,43,45,47,53,61,63,84,94], [43,45,47,53,59,61,63,75,94]),
  ([55,57,73,75,81,83,114], [42,55,73,81,83,86,114]),
  ([21,42,43,45,47,51,63,65,71,84], [21,43,45,47,51,59,63,65,71,75]),
  ([57,75,79,83,114,130], [42,79,83,86,114,130]),
  ([21,42,45,51,63,67,69,84,90], [21,45,51,59,63,67,69,75,90]),
  ([21,43,47,53,55,57,75,77,110], [21,42,43,47,53,55,77,86,110]),
  ([42,77,84,85,110,134], [59,75,77,85,110,134]),
  ([21,45,57,69,75,77,85,109], [21,42,45,69,77,85,86,109]),
  ([21,42,45,51,53,55,63,84,118], [21,45,51,53,55,59,63,75,118]),
  ([21,45,47,55,57,65,67,75,106], [21,42,45,47,55,65,67,86,106]),
  ([21,42,45,63,69,84,90,118], [21,45,59,63,69,75,90,118]),
  ([21,53,57,63,73,75,94,102], [21,42,53,63,73,86,94,102]),
  ([21,42,43,45,51,61,71,84,114], [21,43,45,51,59,61,71,75,114]),
  ([21,43,51,55,57,61,73,75,102], [21,42,43,51,55,61,73,86,102]),
  ([21,42,51,61,69,84,94,110], [21,51,59,61,69,75,94,110]),
  ([57,61,65,67,69,71,73,75], [42,61,65,67,69,71,73,86]),
  ([42,69,73,77,84,85,102], [59,69,73,75,77,85,102]),
  ([53,57,67,75,77,79,130], [42,53,67,77,79,86,130]),
  ([42,45,53,61,73,81,84,93], [45,53,59,61,73,75,81,93]),
  ([21,43,47,57,67,75,106,122], [21,42,43,47,67,86,106,122]),
  ([42,63,65,73,84,99,106], [59,63,65,73,75,99,106]),
  ([21,43,53,55,57,69,71,75,94], [21,42,43,53,55,69,71,86,94]),
  ([21,42,43,53,61,84,102,126], [21,43,53,59,61,75,102,126]),
  ([21,43,47,51,53,55,57,65,71,75], [21,42,43,47,51,53,55,65,71,86]),
  ([21,42,47,53,55,63,65,84,102], [21,47,53,55,59,63,65,75,102]),
  ([43,45,47,55,57,61,65,75,90], [42,43,45,47,55,61,65,86,90]),
  ([42,53,55,65,69,77,84,87], [53,55,59,65,69,75,77,87]),
  ([57,75,89,90,105,122], [42,86,89,90,105,122]),
  ([42,55,67,84,87,91,106], [55,59,67,75,87,91,106]),
  ([47,57,67,71,75,95,126], [42,47,67,71,86,95,126]),
  ([42,63,83,84,110,150], [59,63,75,83,110,150]),
  ([43,55,57,63,71,75,79,95], [42,43,55,63,71,79,86,95]),
  ([42,65,73,79,84,94,95], [59,65,73,75,79,94,95]),
  ([21,45,53,55,57,61,65,75,106], [21,42,45,53,55,61,65,86,106]),
  ([42,51,65,67,69,71,83,84], [51,59,65,67,69,71,75,83]),
  ([21,53,57,61,67,75,94,110], [21,42,53,61,67,86,94,110]),
  ([42,67,77,83,84,89,90], [59,67,75,77,83,89,90]),
  ([57,65,67,69,75,95,110], [42,65,67,69,86,95,110]),
  ([21,42,45,47,81,84,102,110], [21,45,47,59,75,81,102,110]),
  ([21,53,57,73,75,81,85,93], [21,42,53,73,81,85,86,93]),
  ([42,43,47,51,53,55,63,84,94], [43,47,51,53,55,59,63,75,94]),
  ([57,65,73,75,79,83,106], [42,65,73,79,83,86,106]),
  ([42,43,47,63,69,84,90,94], [43,47,59,63,69,75,90,94]),
  ([21,43,53,57,61,75,106,122], [21,42,43,53,61,86,106,122]),
  ([21,42,43,45,51,65,67,84,114], [21,43,45,51,59,65,67,75,114]),
  ([43,45,47,53,55,57,61,75,102], [42,43,45,47,53,55,61,86,102]),
  ([42,84,94,97,105,110], [59,75,94,97,105,110]),
  ([53,57,61,67,69,75,77,79], [42,53,61,67,69,77,79,86]),
  ([21,42,71,84,87,110,117], [21,59,71,75,87,110,117]),
  ([21,45,53,57,61,63,73,75,90], [21,42,45,53,61,63,73,86,90]),
  ([21,42,53,63,69,84,94,106], [21,53,59,63,69,75,94,106]),
  ([57,73,75,90,113,130], [42,73,86,90,113,130]),
  ([21,42,47,51,53,63,65,84,106], [21,47,51,53,59,63,65,75,106]),
  ([21,43,51,57,61,65,71,75,94], [21,42,43,51,61,65,71,86,94]),
  ([21,42,61,63,65,84,94,102], [21,59,61,63,65,75,94,102]),
  ([55,57,61,63,69,71,75,87], [42,55,61,63,69,71,86,87]),
  ([42,63,67,84,85,89,102], [59,63,67,75,85,89,102]),
  ([21,45,47,55,57,69,75,79,90], [21,42,45,47,55,69,79,86,90]),
  ([42,53,63,65,71,73,81,84], [53,59,63,65,71,73,75,81]),
  ([21,45,57,61,67,75,102,110], [21,42,45,61,67,86,102,110]),
  ([42,69,73,81,84,90,93], [59,69,73,75,81,90,93]),
  ([55,57,73,75,77,83,118], [42,55,73,77,83,86,118]),
  ([21,42,51,53,61,84,106,114], [21,51,53,59,61,75,106,114]),
  ([21,51,57,61,65,75,90,118], [21,42,51,61,65,86,90,118]),
  ([21,42,47,53,61,63,67,84,94], [21,47,53,59,61,63,67,75,94]),
  ([21,45,47,55,57,61,63,75,114], [21,42,45,47,55,61,63,86,114]),
  ([42,51,63,67,69,77,79,84], [51,59,63,67,69,75,77,79]),
  ([57,75,77,93,94,142], [42,77,86,93,94,142]),
  ([21,42,43,53,55,71,73,84,90], [21,43,53,55,59,71,73,75,90]),
  ([21,45,47,51,55,57,75,77,110], [21,42,45,47,51,55,77,86,110]),
  ([42,81,84,94,113,118], [59,75,81,94,113,118]),
  ([45,53,57,61,69,75,85,93], [42,45,53,61,69,85,86,93]),
  ([42,51,79,83,84,94,99], [51,59,75,79,83,94,99]),
  ([43,45,47,51,53,57,61,75,106], [42,43,45,47,51,53,61,86,106]),
  ([42,47,55,63,71,79,84,91], [47,55,59,63,71,75,79,91]),
  ([21,55,57,65,69,75,90,106], [21,42,55,65,69,86,90,106]),
  ([42,55,73,77,84,87,114], [55,59,73,75,77,87,114]),
  ([57,69,75,77,81,85,94], [42,69,77,81,85,86,94]),
  ([42,61,77,84,126,142], [59,61,75,77,126,142]),
  ([53,57,61,65,71,73,75,83], [42,53,61,65,71,73,83,86]),
  ([42,63,73,77,83,84,110], [59,63,73,75,77,83,110]),
  ([57,61,69,73,75,90,113], [42,61,69,73,86,90,113])
]

def sT14 : List (List ℕ × List ℕ) := [
  ([21,42,61,73,77,81,84,93], [21,59,61,73,75,77,81,93]),
  ([21,55,57,63,71,75,90,106], [21,42,55,63,71,86,90,106]),
  ([42,65,67,73,84,95,106], [59,65,67,73,75,95,106]),
  ([45,47,51,53,55,57,61,75,94], [42,45,47,51,53,55,61,86,94]),
  ([21,42,45,51,61,84,102,126], [21,45,51,59,61,75,102,126]),
  ([21,43,45,47,51,57,61,67,71,75], [21,42,43,45,47,51,61,67,71,86]),
  ([21,42,47,51,55,61,69,84,102], [21,47,51,55,59,61,69,75,102]),
  ([21,47,55,57,61,65,67,75,90], [21,42,47,55,61,65,67,86,90]),
  ([42,53,55,69,71,73,84,85], [53,55,59,69,71,73,75,85]),
  ([21,43,45,53,57,75,90,154], [21,42,43,45,53,86,90,154]),
  ([21,42,45,51,53,61,84,85,90], [21,45,51,53,59,61,75,85,90]),
  ([21,43,45,47,57,61,71,75,118], [21,42,43,45,47,61,71,86,118]),
  ([42,81,84,105,106,114], [59,75,81,105,106,114]),
  ([47,55,57,63,71,75,83,87], [42,47,55,63,71,83,86,87]),
  ([21,42,43,45,47,67,84,89,94], [21,43,45,47,59,67,75,89,94]),
  ([57,65,71,75,77,79,114], [42,65,71,77,79,86,114]),
  ([42,51,63,65,71,73,83,84], [51,59,63,65,71,73,75,83]),
  ([21,51,55,57,67,75,102,110], [21,42,51,55,67,86,102,110]),
  ([42,63,81,83,84,89,90], [59,63,75,81,83,89,90]),
  ([57,63,65,73,75,95,110], [42,63,65,73,86,95,110]),
  ([42,69,84,94,118,125], [59,69,75,94,118,125]),
  ([21,45,57,73,75,81,85,101], [21,42,45,73,81,85,86,101]),
  ([42,61,73,77,84,85,110], [59,61,73,75,77,85,110]),
  ([57,67,73,75,79,81,106], [42,67,73,79,81,86,106]),
  ([42,83,84,94,107,122], [59,75,83,94,107,122]),
  ([21,47,55,57,75,79,94,110], [21,42,47,55,79,86,94,110]),
  ([42,47,51,84,87,90,131], [47,51,59,75,87,90,131]),
  ([21,47,53,55,57,61,67,75,102], [21,42,47,53,55,61,67,86,102]),
  ([42,43,84,118,119,126], [43,59,75,118,119,126]),
  ([21,43,45,47,53,55,57,69,73,75], [21,42,43,45,47,53,55,69,73,86]),
  ([42,55,69,79,84,93,110], [55,59,69,75,79,93,110]),
  ([51,57,63,71,75,106,115], [42,51,63,71,86,106,115]),
  ([21,42,45,73,81,84,89,97], [21,45,59,73,75,81,89,97]),
  ([43,51,55,57,61,75,94,102], [42,43,51,55,61,86,94,102]),
  ([21,42,45,47,51,55,81,84,106], [21,45,47,51,55,59,75,81,106]),
  ([57,65,67,75,79,94,101], [42,65,67,79,86,94,101]),
  ([21,42,47,61,81,84,94,102], [21,47,59,61,75,81,94,102]),
  ([51,55,57,63,73,75,81,83], [42,51,55,63,73,81,83,86]),
  ([21,42,43,45,53,73,77,84,94], [21,43,45,53,59,73,75,77,94]),
  ([21,45,53,55,57,63,75,79,90], [21,42,45,53,55,63,79,86,90]),
  ([21,42,43,45,47,51,53,65,81,84], [21,43,45,47,51,53,59,65,75,81]),
  ([21,43,51,57,71,75,90,130], [21,42,43,51,71,86,90,130]),
  ([42,73,77,81,84,85,90], [59,73,75,77,81,85,90]),
  ([21,43,45,47,57,65,67,75,118], [21,42,43,45,47,65,67,86,118]),
  ([42,77,84,106,109,114], [59,75,77,106,109,114]),
  ([47,51,55,57,69,75,90,94], [42,47,51,55,69,86,90,94]),
  ([21,42,47,51,55,63,67,84,102], [21,47,51,55,59,63,67,75,102]),
  ([57,67,71,75,87,90,91], [42,67,71,86,87,90,91]),
  ([42,47,65,67,69,71,84,87], [47,59,65,67,69,71,75,87]),
  ([21,43,57,65,73,75,90,114], [21,42,43,65,73,86,90,114]),
  ([21,42,51,55,61,63,65,84,90], [21,51,55,59,61,63,65,75,90]),
  ([21,43,47,53,57,61,71,75,110], [21,42,43,47,53,61,71,86,110]),
  ([21,42,47,55,63,84,102,118], [21,47,55,59,63,75,102,118]),
  ([21,57,61,69,75,77,85,93], [21,42,61,69,77,85,86,93]),
  ([42,55,67,83,84,94,107], [55,59,67,75,83,94,107]),
  ([21,47,51,53,57,61,67,75,106], [21,42,47,51,53,61,67,86,106]),
  ([42,43,47,51,67,84,91,107], [43,47,51,59,67,75,91,107]),
  ([57,75,81,97,106,122], [42,81,86,97,106,122]),
  ([42,43,83,84,90,91,99], [43,59,75,83,90,91,99]),
  ([21,43,45,57,61,69,73,75,94], [21,42,43,45,61,69,73,86,94]),
  ([42,84,93,94,109,110], [59,75,93,94,109,110]),
  ([21,43,45,51,53,57,61,65,67,75], [21,42,43,45,51,53,61,65,67,86]),
  ([21,42,43,47,51,65,69,84,110], [21,43,47,51,59,65,69,75,110]),
  ([57,61,73,75,85,90,97], [42,61,73,85,86,90,97]),
  ([21,42,45,61,81,84,97,101], [21,45,59,61,75,81,97,101]),
  ([57,75,77,102,109,118], [42,77,86,102,109,118]),
  ([42,65,67,71,84,97,106], [59,65,67,71,75,97,106]),
  ([21,47,51,55,57,61,75,77,94], [21,42,47,51,55,61,77,86,94]),
  ([42,45,84,110,118,133], [45,59,75,110,118,133]),
  ([55,57,63,65,71,73,75,79], [42,55,63,65,71,73,79,86]),
  ([21,42,51,53,55,61,63,84,102], [21,51,53,55,59,61,63,75,102]),
  ([21,45,51,57,63,65,71,75,90], [21,42,45,51,63,65,71,86,90]),
  ([21,42,43,45,47,55,61,65,69,84], [21,43,45,47,55,59,61,65,69,75]),
  ([57,73,75,90,121,122], [42,73,86,90,121,122]),
  ([42,45,77,84,85,90,109], [45,59,75,77,85,90,109]),
  ([47,57,67,75,83,94,115], [42,47,67,83,86,94,115]),
  ([21,42,43,63,83,84,90,106], [21,43,59,63,75,83,90,106]),
  ([47,51,55,57,71,75,87,95], [42,47,51,55,71,86,87,95]),
  ([21,42,43,45,51,69,83,84,94], [21,43,45,51,59,69,75,83,94]),
  ([21,43,45,51,57,63,69,75,114], [21,42,43,45,51,63,69,86,114]),
  ([21,42,43,45,47,55,61,63,71,84], [21,43,45,47,55,59,61,63,71,75]),
  ([21,57,61,65,71,75,188], [21,42,61,65,71,86,188]),
  ([21,42,45,47,53,71,79,84,90], [21,45,47,53,59,71,75,79,90]),
  ([21,45,51,53,57,65,69,75,102], [21,42,45,51,53,65,69,86,102]),
  ([42,84,87,99,102,118], [59,75,87,99,102,118]),
  ([21,45,57,69,75,85,89,97], [21,42,45,69,85,86,89,97]),
  ([21,42,43,45,51,63,65,84,118], [21,43,45,51,59,63,65,75,118]),
  ([53,57,73,75,83,91,106], [42,53,73,83,86,91,106]),
  ([42,43,63,67,71,79,83,84], [43,59,63,67,71,75,79,83]),
  ([21,43,45,57,69,75,90,138], [21,42,43,45,69,86,90,138]),
  ([21,42,43,47,51,63,84,90,91], [21,43,47,51,59,63,75,90,91]),
  ([21,45,51,53,57,63,71,75,102], [21,42,45,51,53,63,71,86,102]),
  ([21,42,43,45,61,84,114,122], [21,43,45,59,61,75,114,122]),
  ([21,43,45,47,51,53,57,69,75,77], [21,42,43,45,47,51,53,69,77,86]),
  ([42,55,77,79,84,85,110], [55,59,75,77,79,85,110]),
  ([55,57,67,75,79,99,106], [42,55,67,79,86,99,106]),
  ([21,42,61,63,84,93,168], [21,59,61,63,75,93,168]),
  ([43,51,53,57,63,75,90,106], [42,43,51,53,63,86,90,106]),
  ([42,63,69,83,84,85,106], [59,63,69,75,83,85,106]),
  ([21,43,51,55,57,69,73,75,94], [21,42,43,51,55,69,73,86,94])
]

def sT15 : List (List ℕ × List ℕ) := [
  ([21,42,53,65,71,84,90,106], [21,53,59,65,71,75,90,106]),
  ([51,57,61,67,71,73,75,83], [42,51,61,67,71,73,83,86]),
  ([21,42,43,47,51,53,84,89,102], [21,43,47,51,53,59,75,89,102]),
  ([21,43,51,57,65,67,69,75,90], [21,42,43,51,65,67,69,86,90]),
  ([42,45,65,67,73,77,79,84], [45,59,65,67,73,75,77,79]),
  ([57,75,79,102,107,118], [42,79,86,102,107,118]),
  ([42,47,71,77,81,84,130], [47,59,71,75,77,81,130]),
  ([21,43,51,53,55,57,65,75,118], [21,42,43,51,53,55,65,86,118]),
  ([21,42,43,53,69,84,106,114], [21,43,53,59,69,75,106,114]),
  ([43,51,57,63,75,79,83,87], [42,43,51,63,79,83,86,87]),
  ([21,42,43,47,51,53,65,84,126], [21,43,47,51,53,59,65,75,126]),
  ([21,43,51,57,63,67,71,75,90], [21,42,43,51,63,67,71,86,90]),
  ([21,42,43,45,47,55,63,65,67,84], [21,43,45,47,55,59,63,65,67,75]),
  ([21,43,47,51,57,75,110,134], [21,42,43,47,51,86,110,134]),
  ([21,42,47,51,55,61,81,84,90], [21,47,51,55,59,61,75,81,90]),
  ([21,45,47,51,57,61,71,75,110], [21,42,45,47,51,61,71,86,110]),
  ([42,47,51,55,81,84,172], [47,51,55,59,75,81,172]),
  ([21,43,57,63,71,75,90,118], [21,42,43,63,71,86,90,118]),
  ([42,51,67,84,87,94,107], [51,59,67,75,87,94,107]),
  ([57,63,69,73,75,95,106], [42,63,69,73,86,95,106]),
  ([42,43,47,55,63,79,84,119], [43,47,55,59,63,75,79,119]),
  ([21,53,55,57,75,81,90,106], [21,42,53,55,81,86,90,106]),
  ([21,42,47,51,53,55,65,84,114], [21,47,51,53,55,59,65,75,114]),
  ([21,43,51,53,57,67,69,75,102], [21,42,43,51,53,67,69,86,102]),
  ([21,42,47,65,69,84,90,114], [21,47,59,65,69,75,90,114]),
  ([47,53,57,67,73,75,77,89], [42,47,53,67,73,77,86,89]),
  ([21,42,43,51,53,63,65,84,110], [21,43,51,53,59,63,65,75,110]),
  ([57,61,67,71,75,77,130], [42,61,67,71,77,86,130]),
  ([21,42,45,65,69,84,93,113], [21,45,59,65,69,75,93,113]),
  ([21,43,53,57,69,75,102,118], [21,42,43,53,69,86,102,118]),
  ([21,42,47,53,55,61,63,84,106], [21,47,53,55,59,61,63,75,106]),
  ([43,45,47,53,55,57,69,75,94], [42,43,45,47,53,55,69,86,94]),
  ([21,42,47,63,71,84,90,114], [21,47,59,63,71,75,90,114]),
  ([21,43,45,47,51,55,57,65,75,79], [21,42,43,45,47,51,55,65,79,86]),
  ([42,69,71,79,84,85,102], [59,69,71,75,79,85,102]),
  ([21,45,47,51,57,71,75,81,90], [21,42,45,47,51,71,81,86,90]),
  ([21,42,43,45,53,55,61,63,65,84], [21,43,45,53,55,59,61,63,65,75]),
  ([57,67,75,87,106,146], [42,67,86,87,106,146]),
  ([21,42,43,45,53,69,84,85,90], [21,43,45,53,59,69,75,85,90]),
  ([43,57,75,83,91,94,95], [42,43,83,86,91,94,95]),
  ([42,43,45,51,71,84,90,106], [43,45,51,59,71,75,90,106]),
  ([21,45,53,57,75,79,94,114], [21,42,45,53,79,86,94,114]),
  ([21,42,43,47,55,65,81,84,94], [21,43,47,55,59,65,75,81,94]),
  ([21,45,47,53,57,65,69,75,106], [21,42,45,47,53,65,69,86,106]),
  ([42,43,63,65,73,79,83,84], [43,59,63,65,73,75,79,83]),
  ([21,45,57,67,69,75,94,110], [21,42,45,67,69,86,94,110]),
  ([21,42,45,47,55,71,77,84,90], [21,45,47,55,59,71,75,77,90]),
  ([21,45,47,51,57,65,67,75,110], [21,42,45,47,51,65,67,86,110]),
  ([21,42,43,45,84,85,94,118], [21,43,45,59,75,85,94,118]),
  ([45,53,57,65,69,73,75,101], [42,45,53,65,69,73,86,101]),
  ([21,42,43,45,47,51,81,84,118], [21,43,45,47,51,59,75,81,118]),
  ([21,45,47,53,57,63,71,75,106], [21,42,45,47,53,63,71,86,106]),
  ([42,51,55,63,67,79,84,91], [51,55,59,63,67,75,79,91]),
  ([21,45,47,57,65,75,110,118], [21,42,45,47,65,86,110,118]),
  ([42,65,69,77,84,89,106], [59,65,69,75,77,89,106]),
  ([21,43,45,47,57,69,75,79,102], [21,42,43,45,47,69,79,86,102]),
  ([42,47,51,84,142,166], [47,51,59,75,142,166]),
  ([45,57,61,65,71,75,77,87], [42,45,61,65,71,77,86,87]),
  ([42,61,63,69,84,103,110], [59,61,63,69,75,103,110]),
  ([47,57,67,75,79,106,107], [42,47,67,79,86,106,107]),
  ([21,42,45,53,61,84,101,125], [21,45,53,59,61,75,101,125]),
  ([21,51,55,57,75,83,90,106], [21,42,51,55,83,86,90,106]),
  ([21,42,43,45,47,55,84,89,106], [21,43,45,47,55,59,75,89,106]),
  ([43,45,47,51,57,61,65,75,94], [42,43,45,47,51,61,65,86,94]),
  ([42,67,84,90,114,135], [59,67,75,90,114,135]),
  ([51,57,61,65,67,71,75,91], [42,51,61,65,67,71,86,91]),
  ([42,65,71,81,84,87,102], [59,65,71,75,81,87,102]),
  ([21,43,51,57,63,65,73,75,90], [21,42,43,51,63,65,73,86,90]),
  ([42,55,61,65,69,73,83,84], [55,59,61,65,69,73,75,83]),
  ([21,51,53,57,69,75,94,118], [21,42,51,53,69,86,94,118]),
  ([21,42,43,47,51,53,61,84,130], [21,43,47,51,53,59,61,75,130]),
  ([21,45,51,53,57,61,65,75,110], [21,42,45,51,53,61,65,86,110]),
  ([21,42,45,51,69,84,106,114], [21,45,51,59,69,75,106,114]),
  ([51,55,57,67,71,75,79,83], [42,51,55,67,71,79,83,86]),
  ([21,42,45,47,63,67,69,84,94], [21,45,47,59,63,67,69,75,94]),
  ([47,57,75,79,90,91,99], [42,47,79,86,90,91,99]),
  ([42,55,61,63,71,73,83,84], [55,59,61,63,71,73,75,83]),
  ([21,43,47,51,57,75,102,142], [21,42,43,47,51,86,102,142]),
  ([42,43,45,47,53,55,73,84,90], [43,45,47,53,55,59,73,75,90]),
  ([55,57,71,75,79,83,118], [42,55,71,79,83,86,118]),
  ([42,65,84,94,118,129], [59,65,75,94,118,129]),
  ([21,57,61,65,73,75,81,105], [21,42,61,65,73,81,86,105]),
  ([42,61,69,71,84,87,118], [59,61,69,71,75,87,118]),
  ([21,43,47,53,57,67,69,75,106], [21,42,43,47,53,67,69,86,106]),
  ([42,51,84,107,114,134], [51,59,75,107,114,134]),
  ([21,55,57,65,69,75,94,102], [21,42,55,65,69,86,94,102]),
  ([21,42,45,47,51,61,67,84,114], [21,45,47,51,59,61,67,75,114]),
  ([21,43,47,57,61,65,67,75,102], [21,42,43,47,61,65,67,86,102]),
  ([21,42,53,63,65,84,90,114], [21,53,59,63,65,75,90,114]),
  ([51,57,63,65,69,73,75,85], [42,51,63,65,69,73,85,86]),
  ([21,42,43,47,51,53,81,84,110], [21,43,47,51,53,59,75,81,110]),
  ([21,45,51,53,57,65,75,81,90], [21,42,45,51,53,65,81,86,90]),
  ([42,53,61,65,69,77,81,84], [53,59,61,65,69,75,77,81]),
  ([45,47,55,57,63,75,90,106], [42,45,47,55,63,86,90,106]),
  ([42,61,67,81,84,91,106], [59,61,67,75,81,91,106]),
  ([21,47,53,55,57,67,69,75,94], [21,42,47,53,55,67,69,86,94]),
  ([42,61,84,102,117,126], [59,61,75,102,117,126]),
  ([47,57,61,67,71,75,77,83], [42,47,61,67,71,77,83,86]),
  ([21,42,45,53,61,63,69,84,94], [21,45,53,59,61,63,69,75,94]),
  ([43,45,47,53,57,63,65,75,90], [42,43,45,47,53,63,65,86,90])
]

def seedTab : List (List ℕ × List ℕ) :=
  sT00 ++ sT01 ++ sT02 ++ sT03 ++ sT04 ++ sT05 ++ sT06 ++ sT07 ++ sT08 ++ sT09 ++ sT10 ++ sT11 ++ sT12 ++ sT13 ++ sT14 ++ sT15

def TT : ℕ := 12896502
def S3B : ℕ := 3768826

def chk (k : ℕ) (p : List ℕ × List ℕ) : Bool :=
  decide p.1.Nodup && decide p.2.Nodup && (p.1.length == p.2.length)
  && (p.1.sum + p.2.sum == 1072)
  && ((p.1.map (· ^ 2)).sum + 286 == (p.2.map (· ^ 2)).sum)
  && decide (S3B ≤ (p.1.map (· ^ 3)).sum + (p.2.map (· ^ 3)).sum)
  && decide ((p.1.map (· ^ 3)).sum + (p.2.map (· ^ 3)).sum ≤ S3B + TT)
  && (((p.1.map (· ^ 3)).sum + (p.2.map (· ^ 3)).sum - S3B) % 9600 == 6 * k)
  && p.1.all (fun x => decide (x ∈ SRl)) && p.2.all (fun x => decide (x ∈ SRl))

def allChk : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | k, p :: ps => chk k p && allChk (k + 1) ps

theorem allChk_seed : allChk 0 seedTab = true := by decide +kernel

theorem seedTab_len : seedTab.length = 1600 := by decide +kernel

theorem SR_bound : ∀ x ∈ SRl, 1 ≤ x ∧ x ≤ 188 := by decide +kernel

def OFCl : List ℕ := OFl ++ [13, 23, 41, 49]

theorem SR_avoid : ∀ j < 8, ∀ o ∈ OFCl, 2 ^ j * o ∉ SRl := by decide +kernel

theorem fine_facts : ∀ d < 8, (FSl d).Nodup ∧ (FSl d).sum = 72 ∧
    2 * ((FSl d).map (· ^ 3)).sum = 83376 + 9600 * d ∧ (∀ o ∈ FSl d, o ∈ OFl ∧ 1 ≤ o ∧ o ≤ 39) := by
  decide +kernel

theorem OF_odd : ∀ o ∈ OFCl, o % 2 = 1 := by decide +kernel



/-! ## seed table extraction -/

lemma allChk_get : ∀ (l : List (List ℕ × List ℕ)) (k0 : ℕ), allChk k0 l = true →
    ∀ i < l.length, chk (k0 + i) (l.getD i ([], [])) = true := by
  intro l
  induction l with
  | nil => intro k0 _ i hi; simp at hi
  | cons p ps ih =>
    intro k0 h i hi
    simp only [allChk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (k0 + 1) h.2 i (by simpa using hi)
      rw [show k0 + (i + 1) = k0 + 1 + i by omega]
      simpa using this

def sp (k : ℕ) : List ℕ × List ℕ := seedTab.getD k ([], [])

def sdv (k : ℕ) : ℕ := ((sp k).1.map (· ^ 3)).sum + ((sp k).2.map (· ^ 3)).sum - S3B

lemma seed_props (k : ℕ) (hk : k < 1600) :
    (sp k).1.Nodup ∧ (sp k).2.Nodup ∧ (sp k).1.length = (sp k).2.length ∧
    (sp k).1.sum + (sp k).2.sum = 1072 ∧
    ((sp k).1.map (· ^ 2)).sum + 286 = ((sp k).2.map (· ^ 2)).sum ∧
    S3B ≤ ((sp k).1.map (· ^ 3)).sum + ((sp k).2.map (· ^ 3)).sum ∧
    sdv k ≤ TT ∧ sdv k % 9600 = 6 * k ∧
    (∀ x ∈ (sp k).1, x ∈ SRl) ∧ (∀ x ∈ (sp k).2, x ∈ SRl) := by
  have h := allChk_get seedTab 0 allChk_seed k (by rw [seedTab_len]; exact hk)
  rw [Nat.zero_add] at h
  change chk k (sp k) = true at h
  unfold sdv
  generalize sp k = p at h ⊢
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, by omega, h8, h9, h10⟩

/-! ## list / finset sums -/

lemma lsum1 (l : List ℕ) (hl : l.Nodup) : (∑ x ∈ l.toFinset, (x : ℤ)) = ((l.sum : ℕ) : ℤ) := by
  rw [List.sum_toFinset _ hl, Nat.cast_list_sum]

lemma lsumP (l : List ℕ) (hl : l.Nodup) (p : ℕ) :
    (∑ x ∈ l.toFinset, (x : ℤ) ^ p) = (((l.map (· ^ p)).sum : ℕ) : ℤ) := by
  rw [List.sum_toFinset _ hl, Nat.cast_list_sum, List.map_map]
  congr 1

/-! ## scaled pieces -/

def img (j : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun o => 2 ^ j * o)

lemma img_inj (j : ℕ) (S : Finset ℕ) : Set.InjOn (fun o => 2 ^ j * o) (S : Set ℕ) := by
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

lemma img_sum (j : ℕ) (S : Finset ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ img j S, f x) = ∑ o ∈ S, f (2 ^ j * o) := by
  unfold img; rw [Finset.sum_image (img_inj j S)]

lemma img_card (j : ℕ) (S : Finset ℕ) : (img j S).card = S.card := by
  unfold img; rw [Finset.card_image_of_injOn (img_inj j S)]

lemma mem_img {j : ℕ} {S : Finset ℕ} {x : ℕ} : x ∈ img j S ↔ ∃ o ∈ S, 2 ^ j * o = x := by
  unfold img; simp

def cv (m : ℤ) (j : ℕ) (H L : Finset ℕ) : ℤ :=
  3 * m ^ 2 * 2 ^ j * ((∑ x ∈ H, (x : ℤ)) + ∑ x ∈ L, (x : ℤ))
  + 3 * m * 4 ^ j * ((∑ x ∈ H, (x : ℤ) ^ 2) - ∑ x ∈ L, (x : ℤ) ^ 2)
  + 8 ^ j * ((∑ x ∈ H, (x : ℤ) ^ 3) + ∑ x ∈ L, (x : ℤ) ^ 3)

lemma pow2sq (j : ℕ) : ((2 : ℤ) ^ j) ^ 2 = 4 ^ j := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma pow2cb (j : ℕ) : ((2 : ℤ) ^ j) ^ 3 = 8 ^ j := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma piece_eq (m : ℤ) (j : ℕ) (H L : Finset ℕ) (hc : H.card = L.card) :
    (∑ x ∈ img j H, (m + (x : ℤ)) ^ 3) - (∑ x ∈ img j L, (m - (x : ℤ)) ^ 3) = cv m j H L := by
  rw [img_sum j H (fun x => (m + (x : ℤ)) ^ 3), img_sum j L (fun x => (m - (x : ℤ)) ^ 3)]
  have h := contrib H L m (2 ^ j)
  rw [hc, sub_self, zero_mul, zero_add, pow2sq, pow2cb] at h
  push_cast
  rw [h, cv]

/-! ## index set -/

def Idx (Jf Jc : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range Jf).image (Prod.mk 0) ∪ (Finset.range Jc).image (Prod.mk 1))
    ∪ ((Finset.range Jc).image (Prod.mk 2) ∪ {(3, 0)})

lemma sum_Idx {M : Type*} [AddCommMonoid M] (Jf Jc : ℕ) (F : ℕ × ℕ → M) :
    (∑ i ∈ Idx Jf Jc, F i) = (∑ j ∈ Finset.range Jf, F (0, j)) + (∑ j ∈ Finset.range Jc, F (1, j))
      + ((∑ j ∈ Finset.range Jc, F (2, j)) + F (3, 0)) := by
  unfold Idx
  have i0 : Set.InjOn (Prod.mk 0 : ℕ → ℕ × ℕ) ↑(Finset.range Jf) := by
    intro a _ b _ h; simpa using h
  have i1 : Set.InjOn (Prod.mk 1 : ℕ → ℕ × ℕ) ↑(Finset.range Jc) := by
    intro a _ b _ h; simpa using h
  have i2 : Set.InjOn (Prod.mk 2 : ℕ → ℕ × ℕ) ↑(Finset.range Jc) := by
    intro a _ b _ h; simpa using h
  have d1 : Disjoint ((Finset.range Jf).image (Prod.mk 0)) ((Finset.range Jc).image (Prod.mk 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, h⟩ := hx'; simp at h
  have d2 : Disjoint ((Finset.range Jc).image (Prod.mk 2)) ({(3, 0)} : Finset (ℕ × ℕ)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_singleton] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx; simp at hx'
  have d3 : Disjoint ((Finset.range Jf).image (Prod.mk 0) ∪ (Finset.range Jc).image (Prod.mk 1))
      ((Finset.range Jc).image (Prod.mk 2) ∪ {(3, 0)}) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx hx'
    rcases hx with ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;>
      rcases hx' with ⟨b, _, h⟩ | h <;> simp at h
  rw [Finset.sum_union d3, Finset.sum_union d1, Finset.sum_union d2, Finset.sum_image i0,
    Finset.sum_image i1, Finset.sum_image i2, Finset.sum_singleton]

/-! ## bases, classifier -/

def FS (d : ℕ) : Finset ℕ := (FSl d).toFinset
def SH (k : ℕ) : Finset ℕ := (sp k).1.toFinset
def SL (k : ℕ) : Finset ℕ := (sp k).2.toFinset

def bas (t c ks : ℕ) : ℕ × ℕ → Finset ℕ × Finset ℕ
  | (0, j) => (FS (t / 8 ^ j % 8), FS (t / 8 ^ j % 8))
  | (1, j) => if c / 4 ^ j % 4 % 2 = 1 then ({23}, {13}) else ({13}, {23})
  | (2, j) => if c / 4 ^ j % 4 / 2 = 1 then ({49}, {41}) else ({41}, {49})
  | (3, _) => (SH ks, SL ks)
  | _ => (∅, ∅)

def lv : ℕ × ℕ → ℕ
  | (3, _) => 0
  | (_, j) => j

def HP (t c ks : ℕ) (i : ℕ × ℕ) : Finset ℕ := img (lv i) (bas t c ks i).1
def LP (t c ks : ℕ) (i : ℕ × ℕ) : Finset ℕ := img (lv i) (bas t c ks i).2

def tagOf (o : ℕ) : ℕ := if o ∈ OFl then 0 else if o = 13 ∨ o = 23 then 1 else 2

noncomputable def cls (x : ℕ) : ℕ × ℕ :=
  if x ∈ SRl then (3, 0) else (tagOf (x / 2 ^ padicValNat 2 x), padicValNat 2 x)

lemma notSR (j o : ℕ) (ho : o ∈ OFCl) : 2 ^ j * o ∉ SRl := by
  by_cases hj : j < 8
  · exact SR_avoid j hj o ho
  · intro h
    have h1 := (SR_bound _ h).2
    have h2 : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ o := by have := OF_odd o ho; omega
    have : 2 ^ 8 * 1 ≤ 2 ^ j * o := Nat.mul_le_mul h2 h3
    norm_num at this; omega

lemma cls_sc (j o : ℕ) (ho : o ∈ OFCl) : cls (2 ^ j * o) = (tagOf o, j) := by
  have hodd := OF_odd o ho
  unfold cls
  rw [if_neg (notSR j o ho), opart j o hodd, pv2 j o hodd]

lemma pow_mono_le {J j : ℕ} (h : j < J) : 2 * 2 ^ j ≤ 2 ^ J := by
  rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h

/-- everything about a base point of a piece. -/
lemma bas_mem (t c ks Jf Jc : ℕ) (hks : ks < 1600) (i : ℕ × ℕ) (hi : i ∈ Idx Jf Jc) (o : ℕ)
    (ho : o ∈ (bas t c ks i).1 ∨ o ∈ (bas t c ks i).2) :
    cls (2 ^ lv i * o) = i ∧ 1 ≤ o ∧ (2 * (2 ^ lv i * o) ≤ 39 * 2 ^ Jf ∨
      2 * (2 ^ lv i * o) ≤ 49 * 2 ^ Jc ∨ 2 ^ lv i * o ≤ 188) := by
  simp only [Idx, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hi
  rcases hi with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | rfl)
  · have hd : t / 8 ^ j % 8 < 8 := Nat.mod_lt _ (by norm_num)
    obtain ⟨_, _, _, hall⟩ := fine_facts _ hd
    have ho' : o ∈ FSl (t / 8 ^ j % 8) := by
      simp only [bas, FS, or_self, List.mem_toFinset] at ho; exact ho
    obtain ⟨hOF, h1, h39⟩ := hall o ho'
    have hOFC : o ∈ OFCl := List.mem_append_left _ hOF
    refine ⟨?_, h1, ?_⟩
    · show cls (2 ^ j * o) = (0, j)
      rw [cls_sc j o hOFC]; simp [tagOf, hOF]
    · show 2 * (2 ^ j * o) ≤ _ ∨ _
      left
      have := Nat.mul_le_mul (pow_mono_le hj) h39
      rw [← Nat.mul_assoc]; omega
  · have ho' : o = 13 ∨ o = 23 := by
      simp only [bas] at ho; split_ifs at ho <;> simp at ho <;> omega
    have hOFC : o ∈ OFCl := by rcases ho' with rfl | rfl <;> decide
    refine ⟨?_, by omega, ?_⟩
    · show cls (2 ^ j * o) = (1, j)
      rw [cls_sc j o hOFC]; rcases ho' with rfl | rfl <;> simp [tagOf, OFl]
    · show 2 * (2 ^ j * o) ≤ _ ∨ 2 * (2 ^ j * o) ≤ _ ∨ 2 ^ j * o ≤ _
      right; left
      have := Nat.mul_le_mul (pow_mono_le hj) (show o ≤ 49 by omega)
      rw [← Nat.mul_assoc]; omega
  · have ho' : o = 41 ∨ o = 49 := by
      simp only [bas] at ho; split_ifs at ho <;> simp at ho <;> omega
    have hOFC : o ∈ OFCl := by rcases ho' with rfl | rfl <;> decide
    refine ⟨?_, by omega, ?_⟩
    · show cls (2 ^ j * o) = (2, j)
      rw [cls_sc j o hOFC]; rcases ho' with rfl | rfl <;> simp [tagOf, OFl]
    · show 2 * (2 ^ j * o) ≤ _ ∨ 2 * (2 ^ j * o) ≤ _ ∨ 2 ^ j * o ≤ _
      right; left
      have := Nat.mul_le_mul (pow_mono_le hj) (show o ≤ 49 by omega)
      rw [← Nat.mul_assoc]; omega
  · obtain ⟨_, _, _, _, _, _, _, _, hH, hL⟩ := seed_props ks hks
    have hSR : o ∈ SRl := by
      simp only [bas, SH, SL, List.mem_toFinset] at ho
      rcases ho with h | h
      · exact hH o h
      · exact hL o h
    have hb := SR_bound o hSR
    refine ⟨?_, hb.1, ?_⟩
    · show cls (2 ^ 0 * o) = (3, 0)
      rw [pow_zero, one_mul]; unfold cls; rw [if_pos hSR]
    · show _ ∨ _ ∨ 2 ^ 0 * o ≤ 188
      right; right
      rw [pow_zero, one_mul]; omega

lemma cls_HP (t c ks Jf Jc : ℕ) (hks : ks < 1600) :
    ∀ i ∈ Idx Jf Jc, ∀ x ∈ HP t c ks i, cls x = i := by
  intro i hi x hx
  obtain ⟨o, ho, rfl⟩ := mem_img.mp hx
  exact (bas_mem t c ks Jf Jc hks i hi o (Or.inl ho)).1

lemma cls_LP (t c ks Jf Jc : ℕ) (hks : ks < 1600) :
    ∀ i ∈ Idx Jf Jc, ∀ x ∈ LP t c ks i, cls x = i := by
  intro i hi x hx
  obtain ⟨o, ho, rfl⟩ := mem_img.mp hx
  exact (bas_mem t c ks Jf Jc hks i hi o (Or.inr ho)).1

lemma bas_card (t c ks : ℕ) (hks : ks < 1600) (i : ℕ × ℕ) (hi : i.1 ≤ 3) :
    (bas t c ks i).1.card = (bas t c ks i).2.card := by
  obtain ⟨a, j⟩ := i
  simp only at hi
  interval_cases a
  · rfl
  · simp only [bas]; split_ifs <;> rfl
  · simp only [bas]; split_ifs <;> rfl
  · obtain ⟨h1, h2, h3, _⟩ := seed_props ks hks
    simp only [bas, SH, SL]
    rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2, h3]

lemma Idx_fst (Jf Jc : ℕ) (i : ℕ × ℕ) (hi : i ∈ Idx Jf Jc) : i.1 ≤ 3 := by
  simp only [Idx, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hi
  rcases hi with (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | (⟨j, _, rfl⟩ | rfl) <;> simp

/-! ## piece values -/

def E0f (m : ℤ) (Jf Jc : ℕ) : ℤ :=
  (∑ j ∈ Finset.range Jf, (432 * m ^ 2 * 2 ^ j + 83376 * 8 ^ j))
  + (∑ j ∈ Finset.range Jc, (378 * m ^ 2 * 2 ^ j - 3240 * m * 4 ^ j + 200934 * 8 ^ j))
  + (3216 * m ^ 2 - 858 * m + 3768826)

lemma cv_fine (m : ℤ) (j d : ℕ) (hd : d < 8) :
    cv m j (FS d) (FS d) = 432 * m ^ 2 * 2 ^ j + 83376 * 8 ^ j + 9600 * 8 ^ j * (d : ℤ) := by
  obtain ⟨hnd, hs, hc, _⟩ := fine_facts d hd
  have hc' : (2 : ℤ) * ((((FSl d).map (· ^ 3)).sum : ℕ) : ℤ) = 83376 + 9600 * (d : ℤ) := by
    exact_mod_cast hc
  have hs' : (((FSl d).sum : ℕ) : ℤ) = 72 := by exact_mod_cast hs
  unfold cv FS
  rw [lsum1 _ hnd, lsumP _ hnd 3, hs']
  linear_combination (8 : ℤ) ^ j * hc'

lemma cv_bas1 (m : ℤ) (t c ks j : ℕ) :
    cv m j (bas t c ks (1, j)).1 (bas t c ks (1, j)).2
      = 108 * m ^ 2 * 2 ^ j - 1080 * m * 4 ^ j + 14364 * 8 ^ j
        + 2160 * m * 4 ^ j * ((c / 4 ^ j % 4 % 2 : ℕ) : ℤ) := by
  simp only [bas]
  split_ifs with h
  · rw [h]; simp [cv]; ring
  · have h0 : c / 4 ^ j % 4 % 2 = 0 := by omega
    rw [h0]; simp [cv]; ring

lemma cv_bas2 (m : ℤ) (t c ks j : ℕ) :
    cv m j (bas t c ks (2, j)).1 (bas t c ks (2, j)).2
      = 270 * m ^ 2 * 2 ^ j - 2160 * m * 4 ^ j + 186570 * 8 ^ j
        + 4320 * m * 4 ^ j * ((c / 4 ^ j % 4 / 2 : ℕ) : ℤ) := by
  simp only [bas]
  split_ifs with h
  · rw [h]; simp [cv]; ring
  · have h0 : c / 4 ^ j % 4 / 2 = 0 := by omega
    rw [h0]; simp [cv]; ring

lemma cv_seed (m : ℤ) (ks : ℕ) (hks : ks < 1600) :
    cv m 0 (SH ks) (SL ks) = 3216 * m ^ 2 - 858 * m + 3768826 + (sdv ks : ℤ) := by
  obtain ⟨h1, h2, _, h4, h5, h6, _, _, _, _⟩ := seed_props ks hks
  have e4 : (((sp ks).1.sum : ℕ) : ℤ) + (((sp ks).2.sum : ℕ) : ℤ) = 1072 := by exact_mod_cast h4
  have e5 : ((((sp ks).1.map (· ^ 2)).sum : ℕ) : ℤ) + 286 = ((((sp ks).2.map (· ^ 2)).sum : ℕ) : ℤ) := by
    exact_mod_cast h5
  have e6 : ((((sp ks).1.map (· ^ 3)).sum : ℕ) : ℤ) + ((((sp ks).2.map (· ^ 3)).sum : ℕ) : ℤ)
      = 3768826 + (sdv ks : ℤ) := by
    have : ((sp ks).1.map (· ^ 3)).sum + ((sp ks).2.map (· ^ 3)).sum = 3768826 + sdv ks := by
      unfold sdv S3B at *; omega
    exact_mod_cast this
  unfold cv SH SL
  rw [lsum1 _ h1, lsum1 _ h2, lsumP _ h1 2, lsumP _ h2 2, lsumP _ h1 3, lsumP _ h2 3]
  simp only [pow_zero, mul_one, one_mul]
  linear_combination 3 * m ^ 2 * e4 + 3 * m * e5 + e6

lemma lv0 (j : ℕ) : lv (0, j) = j := rfl
lemma lv1 (j : ℕ) : lv (1, j) = j := rfl
lemma lv2 (j : ℕ) : lv (2, j) = j := rfl
lemma lv3 : lv (3, 0) = 0 := rfl

lemma Esum (m Jf Jc t c ks : ℕ) (ht : t < 8 ^ Jf) (hc : c < 4 ^ Jc) (hks : ks < 1600) :
    (∑ x ∈ (Idx Jf Jc).biUnion (HP t c ks), ((m : ℤ) + x) ^ 3)
      - (∑ x ∈ (Idx Jf Jc).biUnion (LP t c ks), ((m : ℤ) - x) ^ 3)
      = E0f m Jf Jc + 9600 * t + 2160 * m * c + sdv ks := by
  rw [sum_biUnion_cls _ _ cls (cls_HP t c ks Jf Jc hks),
    sum_biUnion_cls _ _ cls (cls_LP t c ks Jf Jc hks), ← Finset.sum_sub_distrib]
  have hpc : ∀ i ∈ Idx Jf Jc, ((∑ x ∈ HP t c ks i, ((m : ℤ) + x) ^ 3)
      - ∑ x ∈ LP t c ks i, ((m : ℤ) - x) ^ 3) = cv m (lv i) (bas t c ks i).1 (bas t c ks i).2 := by
    intro i hi
    exact piece_eq m (lv i) _ _ (bas_card t c ks hks i (Idx_fst Jf Jc i hi))
  rw [Finset.sum_congr rfl hpc, sum_Idx]
  simp only [lv0, lv1, lv2, lv3]
  -- fine part
  have hdig : (∑ j ∈ Finset.range Jf, (8 : ℤ) ^ j * ((t / 8 ^ j % 8 : ℕ) : ℤ)) = t := by
    have := digits_sum 8 t Jf
    rw [Nat.mod_eq_of_lt ht] at this
    exact_mod_cast this
  have hF : (∑ j ∈ Finset.range Jf, cv m j (bas t c ks (0, j)).1 (bas t c ks (0, j)).2)
      = (∑ j ∈ Finset.range Jf, (432 * (m : ℤ) ^ 2 * 2 ^ j + 83376 * 8 ^ j)) + 9600 * t := by
    have : ∀ j ∈ Finset.range Jf, cv m j (bas t c ks (0, j)).1 (bas t c ks (0, j)).2
        = (432 * (m : ℤ) ^ 2 * 2 ^ j + 83376 * 8 ^ j) + 9600 * ((8 : ℤ) ^ j * ((t / 8 ^ j % 8 : ℕ) : ℤ)) := by
      intro j _
      show cv m j (FS (t / 8 ^ j % 8)) (FS (t / 8 ^ j % 8)) = _
      rw [cv_fine m j _ (Nat.mod_lt _ (by norm_num))]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, hdig]
  -- coarse part
  have hdigc : (∑ j ∈ Finset.range Jc, (4 : ℤ) ^ j * ((c / 4 ^ j % 4 : ℕ) : ℤ)) = c := by
    have := digits_sum 4 c Jc
    rw [Nat.mod_eq_of_lt hc] at this
    exact_mod_cast this
  have hC : (∑ j ∈ Finset.range Jc, cv m j (bas t c ks (1, j)).1 (bas t c ks (1, j)).2)
      + (∑ j ∈ Finset.range Jc, cv m j (bas t c ks (2, j)).1 (bas t c ks (2, j)).2)
      = (∑ j ∈ Finset.range Jc, (378 * (m : ℤ) ^ 2 * 2 ^ j - 3240 * m * 4 ^ j + 200934 * 8 ^ j))
        + 2160 * m * c := by
    rw [← Finset.sum_add_distrib]
    have : ∀ j ∈ Finset.range Jc, cv m j (bas t c ks (1, j)).1 (bas t c ks (1, j)).2
        + cv m j (bas t c ks (2, j)).1 (bas t c ks (2, j)).2
        = (378 * (m : ℤ) ^ 2 * 2 ^ j - 3240 * m * 4 ^ j + 200934 * 8 ^ j)
          + 2160 * m * ((4 : ℤ) ^ j * ((c / 4 ^ j % 4 : ℕ) : ℤ)) := by
      intro j _
      rw [cv_bas1, cv_bas2]
      have hb : c / 4 ^ j % 4 % 2 + 2 * (c / 4 ^ j % 4 / 2) = c / 4 ^ j % 4 := by omega
      have hb' : ((c / 4 ^ j % 4 % 2 : ℕ) : ℤ) + 2 * ((c / 4 ^ j % 4 / 2 : ℕ) : ℤ)
          = ((c / 4 ^ j % 4 : ℕ) : ℤ) := by exact_mod_cast hb
      linear_combination 2160 * (m : ℤ) * 4 ^ j * hb'
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, hdigc]
  have hS := cv_seed m ks hks
  have hS' : cv m 0 (bas t c ks (3, 0)).1 (bas t c ks (3, 0)).2 = cv m 0 (SH ks) (SL ks) := rfl
  unfold E0f
  linarith

/-! ## bounds on E0 -/

lemma E0_ub (m : ℕ) (Jf Jc : ℕ) :
    7 * E0f m Jf Jc ≤ 3024 * (m : ℤ) ^ 2 * (2 ^ Jf - 1) + 83376 * (8 ^ Jf - 1)
      + 2646 * (m : ℤ) ^ 2 * (2 ^ Jc - 1) + 200934 * (8 ^ Jc - 1) + 7 * (3216 * (m : ℤ) ^ 2 + 3768826) := by
  unfold E0f
  have h1 : (∑ j ∈ Finset.range Jf, (432 * (m : ℤ) ^ 2 * 2 ^ j + 83376 * 8 ^ j))
      = 432 * (m : ℤ) ^ 2 * (∑ j ∈ Finset.range Jf, (2 : ℤ) ^ j)
        + 83376 * (∑ j ∈ Finset.range Jf, (8 : ℤ) ^ j) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have h2 : (∑ j ∈ Finset.range Jc, (378 * (m : ℤ) ^ 2 * 2 ^ j - 3240 * m * 4 ^ j + 200934 * 8 ^ j))
      ≤ ∑ j ∈ Finset.range Jc, (378 * (m : ℤ) ^ 2 * 2 ^ j + 200934 * 8 ^ j) := by
    apply Finset.sum_le_sum
    intro j _
    have : (0 : ℤ) ≤ 3240 * m * 4 ^ j := by positivity
    linarith
  have h3 : (∑ j ∈ Finset.range Jc, (378 * (m : ℤ) ^ 2 * 2 ^ j + 200934 * 8 ^ j))
      = 378 * (m : ℤ) ^ 2 * (∑ j ∈ Finset.range Jc, (2 : ℤ) ^ j)
        + 200934 * (∑ j ∈ Finset.range Jc, (8 : ℤ) ^ j) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have g1 := geom_two Jf
  have g2 := geom_eight Jf
  have g3 := geom_two Jc
  have g4 := geom_eight Jc
  have hm0 : (0 : ℤ) ≤ m := by positivity
  rw [h1]
  nlinarith

lemma E0_lb (m : ℕ) (Jf Jc : ℕ) (hA : 30 * 4 ^ Jc ≤ m) : 0 ≤ E0f m Jf Jc := by
  unfold E0f
  have h1 : (0 : ℤ) ≤ ∑ j ∈ Finset.range Jf, (432 * (m : ℤ) ^ 2 * 2 ^ j + 83376 * 8 ^ j) := by
    apply Finset.sum_nonneg; intro j _; positivity
  have h2 : -(3240 * (m : ℤ) * ∑ j ∈ Finset.range Jc, (4 : ℤ) ^ j)
      ≤ ∑ j ∈ Finset.range Jc, (378 * (m : ℤ) ^ 2 * 2 ^ j - 3240 * m * 4 ^ j + 200934 * 8 ^ j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    have : (0 : ℤ) ≤ 378 * (m : ℤ) ^ 2 * 2 ^ j + 200934 * 8 ^ j := by positivity
    linarith
  have g := geom_four Jc
  have hAz : (30 : ℤ) * 4 ^ Jc ≤ m := by exact_mod_cast hA
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have h5 : (m : ℤ) * (30 * 4 ^ Jc) ≤ m * m := mul_le_mul_of_nonneg_left hAz hm0
  have h6 : (m : ℤ) * (3 * ∑ j ∈ Finset.range Jc, (4 : ℤ) ^ j) = m * (4 ^ Jc - 1) := by rw [g]
  nlinarith

/-! ## the key inequality -/

lemma k_big (m k : ℕ) (hm : 60000 ≤ m) (hk2 : (m * (m + 1)) ^ 2 < 4 * (k + 1) ^ 3) : 30000 ≤ k := by
  by_contra h
  push_neg at h
  have h1 : (k + 1) ^ 3 ≤ 30000 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 60000 * 60001 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
  have h3 : (60000 * 60001) ^ 2 ≤ (m * (m + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
  norm_num at h1 h3
  linarith

lemma D_small (m k : ℕ) (hm : 60000 ≤ m) (hk1 : 4 * k ^ 3 ≤ (m * (m + 1)) ^ 2) (hk30 : 30000 ≤ k) :
    1000 * (3 * k ^ 2 + 3 * k) ≤ 33 * m ^ 3 := by
  have h1 : 10000 * (3 * k ^ 2 + 3 * k) ≤ 30001 * k ^ 2 := by
    have : 30000 * k ≤ k * k := Nat.mul_le_mul_right k hk30
    nlinarith
  have h2 : 30001 * k ^ 2 ≤ 330 * m ^ 3 := by
    by_contra h
    push_neg at h
    have e1 : 60000 ^ 4 * (m + 1) ^ 4 ≤ 60001 ^ 4 * m ^ 4 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) 4
    have e2 : 30001 ^ 3 * 60001 ^ 4 ≤ 16 * 330 ^ 3 * 60000 ^ 4 * m := by
      calc 30001 ^ 3 * 60001 ^ 4 ≤ 16 * 330 ^ 3 * 60000 ^ 4 * 60000 := by norm_num
        _ ≤ 16 * 330 ^ 3 * 60000 ^ 4 * m := Nat.mul_le_mul_left _ hm
    have e3 : 30001 ^ 3 * (m + 1) ^ 4 ≤ 16 * 330 ^ 3 * m ^ 5 := by
      have : 60000 ^ 4 * (30001 ^ 3 * (m + 1) ^ 4) ≤ 60000 ^ 4 * (16 * 330 ^ 3 * m ^ 5) := by
        calc 60000 ^ 4 * (30001 ^ 3 * (m + 1) ^ 4) = 30001 ^ 3 * (60000 ^ 4 * (m + 1) ^ 4) := by ring
          _ ≤ 30001 ^ 3 * (60001 ^ 4 * m ^ 4) := Nat.mul_le_mul_left _ e1
          _ = (30001 ^ 3 * 60001 ^ 4) * m ^ 4 := by ring
          _ ≤ (16 * 330 ^ 3 * 60000 ^ 4 * m) * m ^ 4 := Nat.mul_le_mul_right _ e2
          _ = 60000 ^ 4 * (16 * 330 ^ 3 * m ^ 5) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    have h3 : (330 * m ^ 3) ^ 3 < (30001 * k ^ 2) ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
    have h4 : (4 * k ^ 3) ^ 2 ≤ ((m * (m + 1)) ^ 2) ^ 2 := Nat.pow_le_pow_left hk1 2
    have h7 : m ^ 4 * (30001 ^ 3 * (m + 1) ^ 4) ≤ m ^ 4 * (16 * 330 ^ 3 * m ^ 5) :=
      Nat.mul_le_mul_left _ e3
    have h9 : 30001 ^ 3 * (4 * k ^ 3) ^ 2 ≤ 30001 ^ 3 * ((m * (m + 1)) ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ h4
    have c1 : 16 * (30001 * k ^ 2) ^ 3 = 30001 ^ 3 * (4 * k ^ 3) ^ 2 := by ring
    have c2 : 30001 ^ 3 * ((m * (m + 1)) ^ 2) ^ 2 = m ^ 4 * (30001 ^ 3 * (m + 1) ^ 4) := by ring
    have c3 : m ^ 4 * (16 * 330 ^ 3 * m ^ 5) = 16 * (330 * m ^ 3) ^ 3 := by ring
    have : 16 * (330 * m ^ 3) ^ 3 < 16 * (330 * m ^ 3) ^ 3 := by
      calc 16 * (330 * m ^ 3) ^ 3 < 16 * (30001 * k ^ 2) ^ 3 := by
            exact Nat.mul_lt_mul_of_pos_left h3 (by norm_num)
        _ = 30001 ^ 3 * (4 * k ^ 3) ^ 2 := c1
        _ ≤ 30001 ^ 3 * ((m * (m + 1)) ^ 2) ^ 2 := h9
        _ = m ^ 4 * (30001 ^ 3 * (m + 1) ^ 4) := c2
        _ ≤ m ^ 4 * (16 * 330 ^ 3 * m ^ 5) := h7
        _ = 16 * (330 * m ^ 3) ^ 3 := c3
    exact lt_irrefl _ this
  omega

lemma B_small (m B : ℕ) (hm : 60000 ≤ m) (hB : 1200 * B ^ 3 ≤ 12896502 + 2160 * m) :
    1200 * B ≤ m := by
  by_contra h
  push_neg at h
  have h1 : m ^ 3 < (1200 * B) ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
  have h4 : 60000 * 60000 * m ≤ m ^ 3 := by
    have : 60000 * 60000 ≤ m * m := Nat.mul_le_mul hm hm
    calc 60000 * 60000 * m ≤ m * m * m := Nat.mul_le_mul_right _ this
      _ = m ^ 3 := by ring
  nlinarith

lemma A_small (m A : ℕ) (hm : 60000 ≤ m) (hA : 30 * A ^ 2 ≤ m) : 1300 * A ≤ m := by
  by_contra h
  push_neg at h
  have h1 : m ^ 2 < (1300 * A) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  have h2 : 60000 * m ≤ m * m := Nat.mul_le_mul_right m hm
  nlinarith

lemma key (m k A B : ℕ) (hm : 60000 ≤ m) (hk1 : 4 * k ^ 3 ≤ (m * (m + 1)) ^ 2)
    (hk2 : (m * (m + 1)) ^ 2 < 4 * (k + 1) ^ 3) (hA : 30 * A ^ 2 ≤ m)
    (hB : 1200 * B ^ 3 ≤ 12896502 + 2160 * m) (E Dz : ℤ)
    (hE : 7 * E ≤ 3024 * (m : ℤ) ^ 2 * ((B : ℤ) - 1) + 83376 * ((B : ℤ) ^ 3 - 1)
      + 2646 * (m : ℤ) ^ 2 * ((A : ℤ) - 1) + 200934 * ((A : ℤ) ^ 3 - 1)
      + 7 * (3216 * (m : ℤ) ^ 2 + 3768826))
    (hD : Dz ≤ 3 * (k : ℤ) ^ 2 + 3 * k) :
    Dz + E + 12896502 ≤ ((m : ℤ) - (39 * B + 49 * A + 188) - 6) ^ 3
      ∧ 1 ≤ (m : ℤ) - (39 * B + 49 * A + 188) - 6 := by
  have hk30 := k_big m k hm hk2
  have hDs := D_small m k hm hk1 hk30
  have hBs := B_small m B hm hB
  have hAs := A_small m A hm hA
  have hDs' : (1000 * (3 * k ^ 2 + 3 * k) : ℤ) ≤ 33 * (m : ℤ) ^ 3 := by exact_mod_cast hDs
  have hDz : 1000 * Dz ≤ 33 * (m : ℤ) ^ 3 := by linarith
  have hBz : 1200 * (B : ℤ) ≤ m := by exact_mod_cast hBs
  have hAz : 1300 * (A : ℤ) ≤ m := by exact_mod_cast hAs
  have hA2 : 30 * (A : ℤ) ^ 2 ≤ m := by exact_mod_cast hA
  have hB3 : 1200 * (B : ℤ) ^ 3 ≤ 12896502 + 2160 * m := by exact_mod_cast hB
  have hmz : (60000 : ℤ) ≤ m := by exact_mod_cast hm
  have hA0 : (0 : ℤ) ≤ A := by positivity
  have hB0 : (0 : ℤ) ≤ B := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (m : ℤ) - (39 * B + 49 * A + 188) - 6 := ⟨_, rfl⟩
  rw [← hy]
  have hy1 : 14454 * (m : ℤ) ≤ 15600 * y := by rw [hy]; linarith
  have hy0 : (0 : ℤ) ≤ 14454 * (m : ℤ) := by linarith
  have hy3 : (14454 * (m : ℤ)) ^ 3 ≤ (15600 * y) ^ 3 := pow_le_pow_left₀ hy0 hy1 3
  have p1 := mul_le_mul_of_nonneg_left hBz (sq_nonneg (m : ℤ))
  have p2 := mul_le_mul_of_nonneg_left hAz (sq_nonneg (m : ℤ))
  have p3 : (1300 * (A : ℤ)) * (30 * (A : ℤ) ^ 2) ≤ (m : ℤ) * m :=
    mul_le_mul hAz hA2 (by positivity) (by positivity)
  have p4 := mul_le_mul_of_nonneg_left hmz (sq_nonneg (m : ℤ))
  have p5 := mul_le_mul_of_nonneg_left hmz (show (0 : ℤ) ≤ m by positivity)
  constructor
  · nlinarith
  · linarith

/-! ## the middle range 31742 ≤ m < 60000 (there Jf = Jc = 5) -/

lemma four_pc (m : ℕ) : 4 * pc m = (m * (m + 1)) ^ 2 := by
  unfold pc
  rw [← two_mul_tri]
  ring

lemma ptL (a κ k : ℕ) (hκ1 : κ ^ 3 ≤ pc a) (hκ2 : pc a < (κ + 1) ^ 3) (hk1 : k ^ 3 ≤ pc a)
    (hk2 : pc a < (k + 1) ^ 3) : k = κ := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.pow_le_pow_left (show k + 1 ≤ κ by omega) 3
    omega
  · have := Nat.pow_le_pow_left (show κ + 1 ≤ k by omega) 3
    omega

lemma ptL2 (a κ k : ℕ) (hκ1 : κ ^ 3 ≤ pc a) (hκ2 : pc a < (κ + 1) ^ 3) (hk1 : k ^ 3 ≤ pc a)
    (hk2 : pc a < (k + 1) ^ 3)
    (hnum : (pc a - κ ^ 3) + 28326 * a ^ 2 + 1334623936 + 12896502 ≤ (a - 790) ^ 3 + 1105698 * a)
    (ha : 790 ≤ a) :
    ((pc a - k ^ 3 : ℕ) : ℤ) + (28326 * (a : ℤ) ^ 2 - 1105698 * a + 1334623936) + 12896502
      ≤ ((a : ℤ) - 790) ^ 3 := by
  obtain rfl := ptL a κ k hκ1 hκ2 hk1 hk2
  have hz : (((pc a - k ^ 3) + 28326 * a ^ 2 + 1334623936 + 12896502 : ℕ) : ℤ)
      ≤ (((a - 790) ^ 3 + 1105698 * a : ℕ) : ℤ) := by exact_mod_cast hnum
  have hc : ((a - 790 : ℕ) : ℤ) = (a : ℤ) - 790 := by omega
  push_cast [hc] at hz
  linarith

lemma pc_mono {m b : ℕ} (h : m ≤ b) : pc m ≤ pc b := by
  have h1 := four_pc m
  have h2 := four_pc b
  have : (m * (m + 1)) ^ 2 ≤ (b * (b + 1)) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul h (by omega)) 2
  omega

lemma segL (a b κ m k : ℕ) (hab : a ≤ m) (hmb : m ≤ b) (ha : 790 ≤ a) (hκ : pc b < (κ + 1) ^ 3)
    (hk1 : k ^ 3 ≤ pc m) (hk2 : pc m < (k + 1) ^ 3)
    (hnum : 3 * κ ^ 2 + 3 * κ + 28326 * b ^ 2 + 1334623936 + 12896502
      ≤ (a - 790) ^ 3 + 1105698 * a) :
    ((pc m - k ^ 3 : ℕ) : ℤ) + (28326 * (m : ℤ) ^ 2 - 1105698 * m + 1334623936) + 12896502
      ≤ ((m : ℤ) - 790) ^ 3 := by
  have hpb := pc_mono hmb
  have hkk : k ≤ κ := by
    by_contra h
    have := Nat.pow_le_pow_left (show κ + 1 ≤ k by omega) 3
    omega
  have hD : pc m - k ^ 3 ≤ 3 * κ ^ 2 + 3 * κ := by
    have e : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
    have : k ^ 2 ≤ κ ^ 2 := Nat.pow_le_pow_left hkk 2
    omega
  have hDz : ((pc m - k ^ 3 : ℕ) : ℤ) ≤ 3 * (κ : ℤ) ^ 2 + 3 * κ := by exact_mod_cast hD
  have hz : ((3 * κ ^ 2 + 3 * κ + 28326 * b ^ 2 + 1334623936 + 12896502 : ℕ) : ℤ)
      ≤ (((a - 790) ^ 3 + 1105698 * a : ℕ) : ℤ) := by exact_mod_cast hnum
  have hc : ((a - 790 : ℕ) : ℤ) = (a : ℤ) - 790 := by omega
  push_cast [hc] at hz
  have hmz : (a : ℤ) ≤ m := by exact_mod_cast hab
  have hbz : (m : ℤ) ≤ b := by exact_mod_cast hmb
  have h790 : (790 : ℤ) ≤ a := by exact_mod_cast ha
  have h0 : (0 : ℤ) ≤ (a : ℤ) - 790 := by linarith
  have e1 : ((a : ℤ) - 790) ^ 3 ≤ ((m : ℤ) - 790) ^ 3 := pow_le_pow_left₀ h0 (by linarith) 3
  have e2 : (m : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := pow_le_pow_left₀ (by linarith) hbz 2
  linarith
lemma smallKey (m k : ℕ) (h1 : 31742 ≤ m) (h2 : m < 60000) (hk1 : k ^ 3 ≤ pc m)
    (hk2 : pc m < (k + 1) ^ 3) : ((pc m - k ^ 3 : ℕ) : ℤ) + (28326 * (m : ℤ) ^ 2 - 1105698 * m + 1334623936)
      + 12896502 ≤ ((m : ℤ) - 790) ^ 3 := by
  by_cases c31742 : m ≤ 31742
  · obtain rfl : m = 31742 := by omega
    exact ptL2 31742 633142 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31743 : m ≤ 31743
  · obtain rfl : m = 31743 := by omega
    exact ptL2 31743 633169 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31744 : m ≤ 31744
  · obtain rfl : m = 31744 := by omega
    exact ptL2 31744 633195 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31745 : m ≤ 31745
  · obtain rfl : m = 31745 := by omega
    exact ptL2 31745 633222 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31746 : m ≤ 31746
  · obtain rfl : m = 31746 := by omega
    exact ptL2 31746 633248 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31747 : m ≤ 31747
  · obtain rfl : m = 31747 := by omega
    exact ptL2 31747 633275 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31748 : m ≤ 31748
  · obtain rfl : m = 31748 := by omega
    exact ptL2 31748 633302 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31749 : m ≤ 31749
  · obtain rfl : m = 31749 := by omega
    exact ptL2 31749 633328 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31750 : m ≤ 31750
  · obtain rfl : m = 31750 := by omega
    exact ptL2 31750 633355 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31751 : m ≤ 31751
  · obtain rfl : m = 31751 := by omega
    exact ptL2 31751 633381 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31752 : m ≤ 31752
  · obtain rfl : m = 31752 := by omega
    exact ptL2 31752 633408 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31753 : m ≤ 31753
  · obtain rfl : m = 31753 := by omega
    exact ptL2 31753 633435 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31754 : m ≤ 31754
  · obtain rfl : m = 31754 := by omega
    exact ptL2 31754 633461 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31755 : m ≤ 31755
  · obtain rfl : m = 31755 := by omega
    exact ptL2 31755 633488 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31756 : m ≤ 31756
  · obtain rfl : m = 31756 := by omega
    exact ptL2 31756 633514 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31757 : m ≤ 31757
  · obtain rfl : m = 31757 := by omega
    exact ptL2 31757 633541 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31758 : m ≤ 31758
  · obtain rfl : m = 31758 := by omega
    exact ptL2 31758 633568 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31759 : m ≤ 31759
  · obtain rfl : m = 31759 := by omega
    exact ptL2 31759 633594 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31760 : m ≤ 31760
  · obtain rfl : m = 31760 := by omega
    exact ptL2 31760 633621 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31761 : m ≤ 31761
  · obtain rfl : m = 31761 := by omega
    exact ptL2 31761 633647 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31762 : m ≤ 31762
  · obtain rfl : m = 31762 := by omega
    exact ptL2 31762 633674 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31763 : m ≤ 31763
  · obtain rfl : m = 31763 := by omega
    exact ptL2 31763 633701 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31764 : m ≤ 31764
  · obtain rfl : m = 31764 := by omega
    exact ptL2 31764 633727 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31765 : m ≤ 31765
  · obtain rfl : m = 31765 := by omega
    exact ptL2 31765 633754 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31766 : m ≤ 31766
  · obtain rfl : m = 31766 := by omega
    exact ptL2 31766 633780 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31767 : m ≤ 31767
  · obtain rfl : m = 31767 := by omega
    exact ptL2 31767 633807 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31768 : m ≤ 31768
  · obtain rfl : m = 31768 := by omega
    exact ptL2 31768 633834 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31769 : m ≤ 31769
  · obtain rfl : m = 31769 := by omega
    exact ptL2 31769 633860 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31770 : m ≤ 31770
  · obtain rfl : m = 31770 := by omega
    exact ptL2 31770 633887 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31771 : m ≤ 31771
  · obtain rfl : m = 31771 := by omega
    exact ptL2 31771 633913 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31772 : m ≤ 31772
  · obtain rfl : m = 31772 := by omega
    exact ptL2 31772 633940 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31773 : m ≤ 31773
  · obtain rfl : m = 31773 := by omega
    exact ptL2 31773 633967 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31774 : m ≤ 31774
  · obtain rfl : m = 31774 := by omega
    exact ptL2 31774 633993 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31775 : m ≤ 31775
  · obtain rfl : m = 31775 := by omega
    exact ptL2 31775 634020 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31776 : m ≤ 31776
  · obtain rfl : m = 31776 := by omega
    exact ptL2 31776 634046 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31777 : m ≤ 31777
  · obtain rfl : m = 31777 := by omega
    exact ptL2 31777 634073 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31778 : m ≤ 31778
  · obtain rfl : m = 31778 := by omega
    exact ptL2 31778 634100 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31779 : m ≤ 31779
  · obtain rfl : m = 31779 := by omega
    exact ptL2 31779 634126 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31780 : m ≤ 31780
  · obtain rfl : m = 31780 := by omega
    exact ptL2 31780 634153 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31781 : m ≤ 31781
  · obtain rfl : m = 31781 := by omega
    exact ptL2 31781 634179 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31782 : m ≤ 31782
  · obtain rfl : m = 31782 := by omega
    exact ptL2 31782 634206 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31783 : m ≤ 31783
  · obtain rfl : m = 31783 := by omega
    exact ptL2 31783 634233 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31784 : m ≤ 31784
  · obtain rfl : m = 31784 := by omega
    exact ptL2 31784 634259 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31785 : m ≤ 31785
  · obtain rfl : m = 31785 := by omega
    exact ptL2 31785 634286 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31786 : m ≤ 31786
  · obtain rfl : m = 31786 := by omega
    exact ptL2 31786 634313 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31787 : m ≤ 31787
  · obtain rfl : m = 31787 := by omega
    exact ptL2 31787 634339 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31788 : m ≤ 31788
  · obtain rfl : m = 31788 := by omega
    exact ptL2 31788 634366 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31789 : m ≤ 31789
  · obtain rfl : m = 31789 := by omega
    exact ptL2 31789 634392 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31790 : m ≤ 31790
  · obtain rfl : m = 31790 := by omega
    exact ptL2 31790 634419 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31791 : m ≤ 31791
  · obtain rfl : m = 31791 := by omega
    exact ptL2 31791 634446 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31792 : m ≤ 31792
  · obtain rfl : m = 31792 := by omega
    exact ptL2 31792 634472 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31793 : m ≤ 31793
  · obtain rfl : m = 31793 := by omega
    exact ptL2 31793 634499 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31794 : m ≤ 31794
  · obtain rfl : m = 31794 := by omega
    exact ptL2 31794 634525 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31795 : m ≤ 31795
  · obtain rfl : m = 31795 := by omega
    exact ptL2 31795 634552 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31796 : m ≤ 31796
  · obtain rfl : m = 31796 := by omega
    exact ptL2 31796 634579 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31797 : m ≤ 31797
  · obtain rfl : m = 31797 := by omega
    exact ptL2 31797 634605 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31798 : m ≤ 31798
  · obtain rfl : m = 31798 := by omega
    exact ptL2 31798 634632 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31799 : m ≤ 31799
  · obtain rfl : m = 31799 := by omega
    exact ptL2 31799 634658 k (by decide +kernel) (by decide +kernel) hk1 hk2 (by decide +kernel) (by norm_num)
  by_cases c31800 : m ≤ 31800
  · exact segL 31800 31800 634685 m k (by omega) c31800 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31801 : m ≤ 31801
  · exact segL 31801 31801 634712 m k (by omega) c31801 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31802 : m ≤ 31803
  · exact segL 31802 31803 634765 m k (by omega) c31802 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31804 : m ≤ 31806
  · exact segL 31804 31806 634845 m k (by omega) c31804 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31807 : m ≤ 31811
  · exact segL 31807 31811 634978 m k (by omega) c31807 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31812 : m ≤ 31818
  · exact segL 31812 31818 635164 m k (by omega) c31812 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31819 : m ≤ 31829
  · exact segL 31819 31829 635457 m k (by omega) c31819 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31830 : m ≤ 31845
  · exact segL 31830 31845 635883 m k (by omega) c31830 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31846 : m ≤ 31870
  · exact segL 31846 31870 636548 m k (by omega) c31846 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31871 : m ≤ 31908
  · exact segL 31871 31908 637561 m k (by omega) c31871 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31909 : m ≤ 31965
  · exact segL 31909 31965 639080 m k (by omega) c31909 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c31966 : m ≤ 32052
  · exact segL 31966 32052 641400 m k (by omega) c31966 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c32053 : m ≤ 32184
  · exact segL 32053 32184 644924 m k (by omega) c32053 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c32185 : m ≤ 32386
  · exact segL 32185 32386 650327 m k (by omega) c32185 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c32387 : m ≤ 32694
  · exact segL 32387 32694 658586 m k (by omega) c32387 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c32695 : m ≤ 33166
  · exact segL 32695 33166 671294 m k (by omega) c32695 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c33167 : m ≤ 33894
  · exact segL 33167 33894 691012 m k (by omega) c33167 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c33895 : m ≤ 35027
  · exact segL 33895 35027 721980 m k (by omega) c33895 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c35028 : m ≤ 36812
  · exact segL 35028 36812 771448 m k (by omega) c35028 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c36813 : m ≤ 39681
  · exact segL 36813 39681 852636 m k (by omega) c36813 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c39682 : m ≤ 44432
  · exact segL 39682 44432 991397 m k (by omega) c39682 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c44433 : m ≤ 52655
  · exact segL 44433 52655 1243287 m k (by omega) c44433 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  by_cases c52656 : m ≤ 59999
  · exact segL 52656 59999 1479710 m k (by omega) c52656 (by norm_num) (by decide +kernel) hk1 hk2 (by decide +kernel)
  omega

lemma E0f55 (m : ℤ) : E0f m 5 5 = 28326 * m ^ 2 - 1105698 * m + 1334623936 := by
  simp [E0f, Finset.sum_range_succ]
  ring


/-- the key inequality for all `m ≥ 31742`, with `Lt` the largest offset bound. -/
lemma keyAll (m k Jf Jc : ℕ) (hm : 31742 ≤ m) (hk1 : k ^ 3 ≤ pc m) (hk2 : pc m < (k + 1) ^ 3)
    (hJc : 3 * m ≤ 360 * 4 ^ Jc) (hJcmin : ∀ J < Jc, ¬ (3 * m ≤ 360 * 4 ^ J))
    (hJf : TT + 2160 * m ≤ 9600 * 8 ^ Jf) (hJfmin : ∀ J < Jf, ¬ (TT + 2160 * m ≤ 9600 * 8 ^ J)) :
    ((pc m - k ^ 3 : ℕ) : ℤ) + E0f m Jf Jc + 12896502
        ≤ ((m : ℤ) - (max (39 * 2 ^ Jf / 2) (max (49 * 2 ^ Jc / 2) 188) : ℕ) - 6) ^ 3
      ∧ 1 ≤ (m : ℤ) - (max (39 * 2 ^ Jf / 2) (max (49 * 2 ^ Jc / 2) 188) : ℕ) - 6 := by
  unfold TT at hJf hJfmin
  rcases Nat.lt_or_ge m 60000 with hsm | hbig
  · -- middle range: Jc = Jf = 5
    have hJc5 : Jc = 5 := by
      by_contra h
      rcases Nat.lt_or_gt_of_ne h with h | h
      · have : 4 ^ Jc ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have := hJcmin 5 h
        norm_num at this
        omega
    have hJf5 : Jf = 5 := by
      by_contra h
      rcases Nat.lt_or_gt_of_ne h with h | h
      · have : 8 ^ Jf ≤ 8 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have := hJfmin 5 h
        norm_num at this
        omega
    subst hJc5 hJf5
    have hL : (max (39 * 2 ^ 5 / 2) (max (49 * 2 ^ 5 / 2) 188) : ℕ) = 784 := by norm_num
    rw [hL, E0f55]
    have := smallKey m k hm hsm hk1 hk2
    have hmz : (31742 : ℤ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [show (m : ℤ) - 784 - 6 = (m : ℤ) - 790 by ring]
    constructor
    · linarith
    · linarith
  · -- large range: crude bounds
    have h4pc := four_pc m
    have hk1' : 4 * k ^ 3 ≤ (m * (m + 1)) ^ 2 := by rw [← h4pc]; omega
    have hk2' : (m * (m + 1)) ^ 2 < 4 * (k + 1) ^ 3 := by rw [← h4pc]; omega
    have sq4 : ∀ J : ℕ, (2 ^ J) ^ 2 = 4 ^ J := fun J => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have cb8 : ∀ J : ℕ, (2 ^ J) ^ 3 = 8 ^ J := fun J => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hA : 30 * (2 ^ Jc) ^ 2 ≤ m := by
      rw [sq4]
      rcases Nat.eq_zero_or_pos Jc with h0 | hpos
      · rw [h0]; omega
      · obtain ⟨J, rfl⟩ : ∃ J, Jc = J + 1 := ⟨Jc - 1, by omega⟩
        have := hJcmin J (by omega)
        rw [pow_succ]; omega
    have hB : 1200 * (2 ^ Jf) ^ 3 ≤ 12896502 + 2160 * m := by
      rw [cb8]
      rcases Nat.eq_zero_or_pos Jf with h0 | hpos
      · rw [h0]; omega
      · obtain ⟨J, rfl⟩ : ∃ J, Jf = J + 1 := ⟨Jf - 1, by omega⟩
        have := hJfmin J (by omega)
        rw [pow_succ]; omega
    have hD : pc m - k ^ 3 ≤ 3 * k ^ 2 + 3 * k := by
      have : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
      omega
    have hE0ub : 7 * E0f m Jf Jc ≤ 3024 * (m : ℤ) ^ 2 * (((2 ^ Jf : ℕ) : ℤ) - 1)
        + 83376 * (((2 ^ Jf : ℕ) : ℤ) ^ 3 - 1)
        + 2646 * (m : ℤ) ^ 2 * (((2 ^ Jc : ℕ) : ℤ) - 1) + 200934 * (((2 ^ Jc : ℕ) : ℤ) ^ 3 - 1)
        + 7 * (3216 * (m : ℤ) ^ 2 + 3768826) := by
      have := E0_ub m Jf Jc
      push_cast
      rw [pow2cb, pow2cb]
      exact this
    have hDz : ((pc m - k ^ 3 : ℕ) : ℤ) ≤ 3 * (k : ℤ) ^ 2 + 3 * k := by exact_mod_cast hD
    obtain ⟨hkey, hy1⟩ := key m k (2 ^ Jc) (2 ^ Jf) hbig hk1' hk2' hA hB (E0f m Jf Jc) _ hE0ub hDz
    -- Lt ≤ the crude bound
    have hLt : (max (39 * 2 ^ Jf / 2) (max (49 * 2 ^ Jc / 2) 188) : ℕ)
        ≤ 39 * 2 ^ Jf + 49 * 2 ^ Jc + 188 := by
      apply max_le (by omega) (max_le (by omega) (by omega))
    have hLtz : ((max (39 * 2 ^ Jf / 2) (max (49 * 2 ^ Jc / 2) 188) : ℕ) : ℤ)
        ≤ 39 * ((2 ^ Jf : ℕ) : ℤ) + 49 * ((2 ^ Jc : ℕ) : ℤ) + 188 := by exact_mod_cast hLt
    have hy0 : (0 : ℤ) ≤ (m : ℤ) - (39 * ((2 ^ Jf : ℕ) : ℤ) + 49 * ((2 ^ Jc : ℕ) : ℤ) + 188) - 6 := by
      linarith
    have hmono := pow_le_pow_left₀ hy0
      (show (m : ℤ) - (39 * ((2 ^ Jf : ℕ) : ℤ) + 49 * ((2 ^ Jc : ℕ) : ℤ) + 188) - 6
        ≤ (m : ℤ) - ((max (39 * 2 ^ Jf / 2) (max (49 * 2 ^ Jc / 2) 188) : ℕ) : ℤ) - 6 by linarith) 3
    constructor
    · linarith
    · linarith

/-! ## the construction -/

lemma cube_mod6 (w : ℕ) : w ^ 3 % 6 = w % 6 := by
  rw [Nat.pow_mod]
  have h : w % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize w % 6 = a at h ⊢
  interval_cases a <;> rfl


set_option maxHeartbeats 1000000 in
theorem construct (m k : ℕ) (hm : 31742 ≤ m) (hk1 : k ^ 3 ≤ pc m) (hk2 : pc m < (k + 1) ^ 3) :
    ∃ S : Finset ℕ, S.card + 1 = m ∧ 0 ∉ S ∧ (∑ x ∈ S, x ^ 3) = k ^ 3 := by
  classical
  -- coarse depth
  have exJc : ∃ J, 3 * m ≤ 360 * 4 ^ J := by
    refine ⟨m, ?_⟩
    have : m < 4 ^ m := Nat.lt_pow_self (by norm_num)
    omega
  obtain ⟨Jc, hJc, hJcmin⟩ : ∃ Jc, 3 * m ≤ 360 * 4 ^ Jc ∧ ∀ J < Jc, ¬ (3 * m ≤ 360 * 4 ^ J) :=
    ⟨Nat.find exJc, Nat.find_spec exJc, fun J hJ => Nat.find_min exJc hJ⟩
  -- fine depth
  have exJf : ∃ J, TT + 2160 * m ≤ 9600 * 8 ^ J := by
    refine ⟨TT + 2160 * m, ?_⟩
    have : TT + 2160 * m < 8 ^ (TT + 2160 * m) := Nat.lt_pow_self (by norm_num)
    omega
  obtain ⟨Jf, hJf, hJfmin⟩ : ∃ Jf, TT + 2160 * m ≤ 9600 * 8 ^ Jf ∧
      ∀ J < Jf, ¬ (TT + 2160 * m ≤ 9600 * 8 ^ J) :=
    ⟨Nat.find exJf, Nat.find_spec exJf, fun J hJ => Nat.find_min exJf hJ⟩
  have hA : 30 * 4 ^ Jc ≤ m := by
    rcases Nat.eq_zero_or_pos Jc with h0 | hpos
    · rw [h0]; omega
    · obtain ⟨J, rfl⟩ : ∃ J, Jc = J + 1 := ⟨Jc - 1, by omega⟩
      have := hJcmin J (by omega)
      rw [pow_succ]; omega
  have hE0lb : 0 ≤ E0f m Jf Jc := E0_lb m Jf Jc hA
  obtain ⟨hkey, hy1⟩ := keyAll m k Jf Jc hm hk1 hk2 hJc hJcmin hJf hJfmin
  -- natural-number versions (opaque)
  obtain ⟨D, hDdef⟩ : ∃ D, D = pc m - k ^ 3 := ⟨_, rfl⟩
  rw [← hDdef] at hkey
  obtain ⟨E0n, hE0n⟩ : ∃ E0n : ℕ, (E0n : ℤ) = E0f m Jf Jc := ⟨_, Int.toNat_of_nonneg hE0lb⟩
  rw [← hE0n] at hkey
  obtain ⟨Lb, hLbdef⟩ : ∃ Lb, Lb = max (39 * 2 ^ Jf / 2) (max (49 * 2 ^ Jc / 2) 188) := ⟨_, rfl⟩
  have hL1 : 39 * 2 ^ Jf / 2 ≤ Lb := by rw [hLbdef]; exact le_max_left _ _
  have hL2 : 49 * 2 ^ Jc / 2 ≤ Lb := by rw [hLbdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hL3 : 188 ≤ Lb := by rw [hLbdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  rw [← hLbdef] at hkey hy1
  have hLb : Lb + 7 ≤ m := by omega
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = m - Lb - 6 := ⟨_, rfl⟩
  have hy0z : (y0 : ℤ) = (m : ℤ) - Lb - 6 := by
    have : y0 + Lb + 6 = m := by omega
    have h' : (y0 : ℤ) + (Lb : ℤ) + 6 = m := by exact_mod_cast this
    linarith
  rw [← hy0z] at hkey
  have hy0 : D + E0n + TT ≤ y0 ^ 3 := by
    unfold TT; exact_mod_cast hkey
  -- the removed number w
  have exW : ∃ w, 1 ≤ w ∧ w % 6 = (D + E0n) % 6 ∧ D + E0n + TT ≤ w ^ 3 := by
    refine ⟨y0 + (D + E0n + 5 * y0) % 6, by omega, by omega, ?_⟩
    exact le_trans hy0 (Nat.pow_le_pow_left (by omega) 3)
  obtain ⟨w, ⟨hw1, hwmod, hwc⟩, hwle, hwmin⟩ : ∃ w, (1 ≤ w ∧ w % 6 = (D + E0n) % 6 ∧ D + E0n + TT ≤ w ^ 3)
      ∧ w ≤ y0 + (D + E0n + 5 * y0) % 6
      ∧ ∀ v < w, ¬ (1 ≤ v ∧ v % 6 = (D + E0n) % 6 ∧ D + E0n + TT ≤ v ^ 3) :=
    ⟨Nat.find exW, Nat.find_spec exW,
      Nat.find_min' exW ⟨by omega, by omega, le_trans hy0 (Nat.pow_le_pow_left (by omega) 3)⟩,
      fun v hv => Nat.find_min exW hv⟩
  have hwLb : w + Lb < m := by
    have : (D + E0n + 5 * y0) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    omega
  have hw7 : 7 ≤ w := by
    by_contra h
    push_neg at h
    have : w ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    unfold TT at hwc
    omega
  have hwprev : (w - 6) ^ 3 < D + E0n + TT := by
    by_contra h
    push_neg at h
    exact hwmin (w - 6) (by omega) ⟨by omega, by omega, h⟩
  -- X and window
  obtain ⟨X, hXdef⟩ : ∃ X, X = w ^ 3 - D - E0n := ⟨_, rfl⟩
  have hX : X + D + E0n = w ^ 3 := by omega
  have hXT : TT ≤ X := by omega
  have hX6 : X % 6 = 0 := by
    have := cube_mod6 w
    omega
  have hwin : w ^ 3 ≤ (w - 6) ^ 3 + 18 * w ^ 2 := by
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 6 := ⟨w - 6, by omega⟩
    rw [Nat.add_sub_cancel]
    have e1 : (v + 6) ^ 3 = v ^ 3 + 18 * v ^ 2 + 108 * v + 216 := by ring
    have e2 : 18 * (v + 6) ^ 2 = 18 * v ^ 2 + 216 * v + 648 := by ring
    omega
  have hXlt : X < TT + 18 * w ^ 2 := by omega
  have h18 : 18 * w ^ 2 ≤ 2160 * m * 4 ^ Jc := by
    have h1 : w ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : m * (3 * m) ≤ m * (360 * 4 ^ Jc) := Nat.mul_le_mul_left m hJc
    calc 18 * w ^ 2 ≤ 18 * m ^ 2 := Nat.mul_le_mul_left _ h1
      _ = 6 * (m * (3 * m)) := by ring
      _ ≤ 6 * (m * (360 * 4 ^ Jc)) := Nat.mul_le_mul_left _ h2
      _ = 2160 * m * 4 ^ Jc := by ring
  -- coarse digits
  obtain ⟨U, hUdef⟩ : ∃ U, U = 2160 * m := ⟨_, rfl⟩
  have hU : 0 < U := by omega
  obtain ⟨c, hcdef⟩ : ∃ c, c = (X - TT) / U := ⟨_, rfl⟩
  have hUc : U * c ≤ X - TT := by rw [hcdef]; exact Nat.mul_div_le (X - TT) U
  have hmod := Nat.mod_lt (X - TT) hU
  have hdm := Nat.div_add_mod (X - TT) U
  rw [← hcdef] at hdm
  have hc : c < 4 ^ Jc := by
    rw [hcdef, Nat.div_lt_iff_lt_mul hU]
    have : 4 ^ Jc * U = 2160 * m * 4 ^ Jc := by rw [hUdef]; ring
    rw [this]
    omega
  obtain ⟨r, hrdef⟩ : ∃ r, r = X - U * c := ⟨_, rfl⟩
  have hr1 : TT ≤ r := by omega
  have hr2 : r < TT + U := by omega
  have hUc6 : U * c = 6 * (360 * m * c) := by rw [hUdef]; ring
  have hr6 : r % 6 = 0 := by omega
  -- seed digit
  obtain ⟨ks, hksdef⟩ : ∃ ks, ks = r / 6 % 1600 := ⟨_, rfl⟩
  have hks : ks < 1600 := by rw [hksdef]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨_, _, _, _, _, _, hsd1, hsd2, _, _⟩ := seed_props ks hks
  obtain ⟨R, hRdef⟩ : ∃ R, R = r - sdv ks := ⟨_, rfl⟩
  have hR : R % 9600 = 0 := by omega
  obtain ⟨t, htdef⟩ : ∃ t, t = R / 9600 := ⟨_, rfl⟩
  have hRt : R = 9600 * t := by omega
  have ht : t < 8 ^ Jf := by
    have : R < 9600 * 8 ^ Jf := by omega
    omega
  -- the sets
  refine exchange m w k ((Idx Jf Jc).biUnion (HP t c ks)) ((Idx Jf Jc).biUnion (LP t c ks))
    hw1 (by omega) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨o, ho, rfl⟩ := mem_img.mp hx
    have := (bas_mem t c ks Jf Jc hks i hi o (Or.inr ho)).2.2
    rcases this with h | h | h <;> omega
  · intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨o, ho, rfl⟩ := mem_img.mp hx
    have h1 := (bas_mem t c ks Jf Jc hks i hi o (Or.inl ho)).2.1
    have h2 : 1 ≤ 2 ^ lv i := Nat.one_le_two_pow
    calc 1 = 1 * 1 := rfl
      _ ≤ 2 ^ lv i * o := Nat.mul_le_mul h2 h1
  · rw [card_biUnion_cls _ _ cls (cls_HP t c ks Jf Jc hks),
      card_biUnion_cls _ _ cls (cls_LP t c ks Jf Jc hks)]
    apply Finset.sum_congr rfl
    intro i hi
    unfold HP LP
    rw [img_card, img_card]
    exact bas_card t c ks hks i (Idx_fst Jf Jc i hi)
  · rw [Esum m Jf Jc t c ks ht hc hks]
    have e1 : (X : ℤ) + D + E0n = (w : ℤ) ^ 3 := by exact_mod_cast hX
    have e2 : (r : ℤ) + 2160 * m * c = X := by
      have : r + 2160 * m * c = X := by rw [← hUdef]; omega
      exact_mod_cast this
    have e3 : (R : ℤ) + sdv ks = r := by
      have : R + sdv ks = r := by omega
      exact_mod_cast this
    have e4 : (R : ℤ) = 9600 * t := by exact_mod_cast hRt
    have e5 : (D : ℤ) + (k : ℤ) ^ 3 = pc m := by
      have : D + k ^ 3 = pc m := by omega
      exact_mod_cast this
    linarith

end OP2U

theorem uniform : ∀ n : ℕ, 31741 ≤ n → ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
    (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3 := by
  intro n hn
  have exk : ∃ k, OP2U.pc (n + 1) < (k + 1) ^ 3 :=
    ⟨OP2U.pc (n + 1), lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by norm_num) _)⟩
  obtain ⟨k, hk2, hkmin⟩ : ∃ k, OP2U.pc (n + 1) < (k + 1) ^ 3 ∧
      ∀ j < k, ¬ OP2U.pc (n + 1) < (j + 1) ^ 3 :=
    ⟨Nat.find exk, Nat.find_spec exk, fun j hj => Nat.find_min exk hj⟩
  have hpc := OP2U.four_pc (n + 1)
  have hpos : 1 ≤ OP2U.pc (n + 1) := by
    have : 1 ≤ (n + 1) * (n + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 1 ≤ ((n + 1) * (n + 1 + 1)) ^ 2 := Nat.one_le_pow _ _ this
    omega
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk2; norm_num at hk2; omega
    · exact h
  have hk1 : k ^ 3 ≤ OP2U.pc (n + 1) := by
    have := hkmin (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk0] at this
    omega
  obtain ⟨S, hS1, hS0, hS3⟩ := OP2U.construct (n + 1) k (by omega) hk1 hk2
  refine ⟨k, S, hk0, by omega, hS0, hS3, ?_⟩
  rw [OP2U.sumCubesRange]
  calc (k - 1) ^ 3 < k ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    _ ≤ OP2U.pc (n + 1) := hk1

theorem OMA.A130012_H3 : OMA.R_oeis_a130012_R1_H2_R1.H3 := uniform


theorem OMA.solution : type_of% @OMA.S_oeis_a130012.main :=
  OMA.R_oeis_a130012_R1.main OMA.A130012_R1H1
    (OMA.R_oeis_a130012_R1_H2_R1.main A130012W.lowH1 A130012W.lowH2 OMA.A130012_H3)
