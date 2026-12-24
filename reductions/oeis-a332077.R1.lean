import OMAStatements.S_oeis_a332077

-- Reduction oeis-a332077.R1 of A332077 (sunflower numbers: Sun(m, n) <= (C n)^m for an absolute C).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps:
-- * the Erdos-Rado sunflower lemma in the form Sun(m, n) <= 2 * m! * n^m for every n >= 1
--   (theorem sunflower_erdos_rado; m! <= m^m then gives Sun(m, n) <= (2 m n)^m), so the claim
--   holds for every m up to any fixed bound;
-- * Sun(m, 1) <= 1 and Sun(m, 2) <= 2 (two distinct sets always form a sunflower).
-- Proof of the lemma (induction on m): drop the empty set and take a largest pairwise disjoint
-- subfamily D. If D has n members it is a sunflower with empty core. Otherwise every remaining set
-- meets the union U of D, which has at most (n - 1)(m + 1) points, so some point x lies in at least
-- 2 * m! * n^m of the sets; removing x from them gives sets of size at most m, and putting x back
-- into a sunflower among them gives a sunflower with core containing x.
-- What is left is large m with n >= 3:
-- H1: the three-petal case (the Erdos-Szemeredi sunflower conjecture), for m beyond some C.
-- H2: n >= 4, for m beyond some C.

namespace OMA.R_oeis_a332077_R1

open OMA.S_oeis_a332077

/-- The three-petal case for large m. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, C < m → Sun m 3 ≤ (C * 3) ^ m

/-- Four or more petals for large m. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ m n : ℕ, C < m → 4 ≤ n → Sun m n ≤ (C * n) ^ m

/-- The Erdos-Rado sunflower lemma: a family of at least 2 * m! * n^m sets of size at most m
contains a sunflower with n members. -/
theorem sunflower_erdos_rado (n : ℕ) (hn : 1 ≤ n) : ∀ m : ℕ, ∀ F : Finset (Finset ℕ),
    (∀ A ∈ F, A.card ≤ m) → 2 * m.factorial * n ^ m ≤ F.card →
    ∃ S ⊆ F, n ≤ S.card ∧ ∃ core : Finset ℕ, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = core := by
  intro m
  induction m with
  | zero =>
    intro F hF hcard
    exfalso
    have h1 : F.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := Finset.card_eq_zero.mp (Nat.le_zero.mp (hF a ha))
      have hb' := Finset.card_eq_zero.mp (Nat.le_zero.mp (hF b hb))
      rw [ha', hb']
    simp at hcard
    omega
  | succ m ih =>
    intro F hF hcard
    classical
    set B := 2 * m.factorial * n ^ m with hB
    have hBpos : 2 ≤ B := by
      have h1 : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h2 : 1 ≤ n ^ m := Nat.one_le_pow _ _ hn
      have : 1 ≤ m.factorial * n ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [hB, mul_assoc]
      omega
    have hcard' : (m + 1) * n * B ≤ F.card := by
      have e : 2 * (m + 1).factorial * n ^ (m + 1) = (m + 1) * n * B := by
        rw [hB, Nat.factorial_succ, pow_succ]
        ring
      rw [← e]
      exact hcard
    set F' := F.erase ∅ with hF'
    have hF'F : F' ⊆ F := Finset.erase_subset _ _
    -- a largest pairwise disjoint subfamily of F'
    set P := F'.powerset.filter
      (fun D : Finset (Finset ℕ) => (D : Set (Finset ℕ)).PairwiseDisjoint id) with hP
    have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
    obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image P Finset.card hPne
    have hDsub : D ⊆ F' := Finset.mem_powerset.mp (Finset.mem_filter.mp hDP).1
    have hDdisj : (D : Set (Finset ℕ)).PairwiseDisjoint id := (Finset.mem_filter.mp hDP).2
    by_cases hDn : n ≤ D.card
    · refine ⟨D, fun x hx => hF'F (hDsub hx), hDn, ∅, ?_⟩
      intro A hA C hC hAC
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj hA hC hAC)
    push Not at hDn
    set U := D.biUnion id with hU
    have hUcard : U.card ≤ (n - 1) * (m + 1) := by
      have h1 : U.card ≤ ∑ A ∈ D, (id A).card := Finset.card_biUnion_le
      have h2 : ∑ A ∈ D, (id A).card ≤ D.card * (m + 1) := by
        have := Finset.sum_le_card_nsmul D (fun A => (id A).card) (m + 1)
          (fun A hA => hF A (hF'F (hDsub hA)))
        simpa using this
      have h3 : D.card * (m + 1) ≤ (n - 1) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    -- every remaining set meets U
    have hmeet : ∀ A ∈ F', ∃ x ∈ U, x ∈ A := by
      intro A hA
      by_contra hcon
      push Not at hcon
      have hAne : A ≠ ∅ := Finset.ne_of_mem_erase hA
      by_cases hAD : A ∈ D
      · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
        have : y ∈ U := Finset.mem_biUnion.mpr ⟨A, hAD, hy⟩
        exact hcon y this hy
      · have hins : insert A D ∈ P := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hDsub), ?_⟩
          rw [Finset.coe_insert]
          refine hDdisj.insert ?_
          intro j hj _
          rw [Finset.disjoint_left]
          intro z hzA hzj
          exact hcon z (Finset.mem_biUnion.mpr ⟨j, hj, hzj⟩) hzA
        have := hDmax _ hins
        rw [Finset.card_insert_of_notMem hAD] at this
        omega
    -- some point lies in many sets
    have hcover : F' ⊆ U.biUnion (fun x => F'.filter (fun A => x ∈ A)) := by
      intro A hA
      obtain ⟨x, hxU, hxA⟩ := hmeet A hA
      exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
    have hexx : ∃ x ∈ U, B ≤ (F'.filter (fun A => x ∈ A)).card := by
      by_contra hcon
      push Not at hcon
      have h1 : F'.card ≤ ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card :=
        le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
      have h2 : ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card ≤ U.card * (B - 1) := by
        have := Finset.sum_le_card_nsmul U (fun x => (F'.filter (fun A => x ∈ A)).card) (B - 1)
          (fun x hx => by have := hcon x hx; omega)
        simpa using this
      have h3 : F.card ≤ F'.card + 1 := by
        by_cases h0 : (∅ : Finset ℕ) ∈ F
        · have := Finset.card_erase_add_one h0
          rw [hF']
          omega
        · rw [hF', Finset.erase_eq_of_notMem h0]
          omega
      have h4 : U.card * (B - 1) ≤ (n - 1) * (m + 1) * (B - 1) := Nat.mul_le_mul_right _ hUcard
      have h5 : (n - 1) * (m + 1) * (B - 1) + 1 < (m + 1) * n * B := by
        obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, B = b + 2 := ⟨B - 2, by omega⟩
        rw [hb, show b + 2 - 1 = b + 1 by omega, show a + 1 - 1 = a by omega]
        nlinarith
      omega
    obtain ⟨x, -, hx⟩ := hexx
    set Fx := F'.filter (fun A => x ∈ A) with hFx
    set G := Fx.image (fun A => A.erase x) with hG
    have hinjG : Set.InjOn (fun A : Finset ℕ => A.erase x) Fx := by
      intro A hA C hC hAC
      have hxA := (Finset.mem_filter.mp hA).2
      have hxC := (Finset.mem_filter.mp hC).2
      simp only at hAC
      rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxC, hAC]
    have hGcard : G.card = Fx.card := Finset.card_image_of_injOn hinjG
    have hGsize : ∀ A ∈ G, A.card ≤ m := by
      intro A hA
      obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.mp hA
      have hxA0 := (Finset.mem_filter.mp hA0).2
      have h1 := hF A0 (hF'F (Finset.mem_filter.mp hA0).1)
      rw [Finset.card_erase_of_mem hxA0]
      omega
    obtain ⟨S', hS'G, hS'card, c, hc⟩ := ih G hGsize (by omega)
    have hxnot : ∀ A ∈ S', x ∉ A := by
      intro A hA
      obtain ⟨A0, -, rfl⟩ := Finset.mem_image.mp (hS'G hA)
      exact Finset.notMem_erase x A0
    have hinjS : Set.InjOn (fun A : Finset ℕ => insert x A) S' := by
      intro A hA C hC hAC
      simp only at hAC
      rw [← Finset.erase_insert (hxnot A hA), ← Finset.erase_insert (hxnot C hC), hAC]
    refine ⟨S'.image (fun A => insert x A), ?_, ?_, insert x c, ?_⟩
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.mp (hS'G hA')
      have hxA0 := (Finset.mem_filter.mp hA0).2
      rw [Finset.insert_erase hxA0]
      exact hF'F (Finset.mem_filter.mp hA0).1
    · rw [Finset.card_image_of_injOn hinjS]
      exact hS'card
    · intro A hA C hC hAC
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
      have hne : A' ≠ C' := fun h => hAC (by rw [h])
      rw [← Finset.insert_inter_distrib, hc A' hA' C' hC' hne]

theorem sun_le_erdos_rado (m n : ℕ) (hn : 1 ≤ n) : Sun m n ≤ 2 * m.factorial * n ^ m :=
  Nat.sInf_le (fun F hF hcard => sunflower_erdos_rado n hn m F hF hcard)

theorem sun_one (m : ℕ) : Sun m 1 ≤ 1 := by
  apply Nat.sInf_le
  intro F _ hcard
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  refine ⟨{A}, by simpa using hA, by simp, ∅, ?_⟩
  intro X hX Y hY hXY
  rw [Finset.mem_singleton] at hX hY
  exact absurd (hX.trans hY.symm) hXY

theorem sun_two (m : ℕ) : Sun m 2 ≤ 2 := by
  apply Nat.sInf_le
  intro F _ hcard
  obtain ⟨A, hA, C, hC, hAC⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  refine ⟨{A, C}, ?_, ?_, A ∩ C, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact hA
    · rw [Finset.mem_singleton.mp hX]
      exact hC
  · rw [Finset.card_pair hAC]
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hXY
    · rfl
    · exact Finset.inter_comm _ _
    · exact absurd rfl hXY

theorem erdos_rado_pow (m n : ℕ) (hm : 1 ≤ m) : 2 * m.factorial * n ^ m ≤ (2 * m * n) ^ m := by
  have h1 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
  rw [mul_pow, mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332077.main := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩
  refine ⟨2 * (C1 + C2 + 1), ?_⟩
  intro m n hm hn
  have hC : 1 ≤ 2 * (C1 + C2 + 1) := by omega
  by_cases hsmall : m ≤ C1 + C2 + 1
  · calc Sun m n ≤ 2 * m.factorial * n ^ m := sun_le_erdos_rado m n hn
      _ ≤ (2 * m * n) ^ m := erdos_rado_pow m n hm
      _ ≤ (2 * (C1 + C2 + 1) * n) ^ m := by
        apply Nat.pow_le_pow_left
        apply Nat.mul_le_mul_right
        omega
  push Not at hsmall
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | h4
  · calc Sun m 1 ≤ 1 := sun_one m
      _ ≤ (2 * (C1 + C2 + 1) * 1) ^ m := Nat.one_le_pow _ _ (by omega)
  · calc Sun m 2 ≤ 2 := sun_two m
      _ ≤ 2 * (C1 + C2 + 1) * 2 := by omega
      _ ≤ (2 * (C1 + C2 + 1) * 2) ^ m := Nat.le_self_pow (by omega) _
  · calc Sun m 3 ≤ (C1 * 3) ^ m := hC1 m (by omega)
      _ ≤ (2 * (C1 + C2 + 1) * 3) ^ m := by
        apply Nat.pow_le_pow_left
        omega
  · calc Sun m n ≤ (C2 * n) ^ m := hC2 m n (by omega) h4
      _ ≤ (2 * (C1 + C2 + 1) * n) ^ m := by
        apply Nat.pow_le_pow_left
        apply Nat.mul_le_mul_right
        omega

end OMA.R_oeis_a332077_R1
