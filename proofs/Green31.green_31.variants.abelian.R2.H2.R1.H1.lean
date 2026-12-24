import OMAReductions.R_Green31_green_31_variants_abelian_R2_H2_R1

/-
# Probabilistic Alteration for Small-Order Abelian Sidon Sets (`Green31.green_31.variants.abelian.R2.H2.R1.H1`)

Proves `OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.H1`: every finite abelian group `G`
of order `N ≤ 80 ^ 6` contains a Babai–Sós group-Sidon subset `S ⊆ G` of size at least
`0.01 * √N`.

## Proof Outline
1. Sample a random subset `A ⊆ G` under the finite Bernoulli product weights
   `w(A) = p ^ |A| * (1 - p) ^ (N - |A|)` with `p = 1 / (80 * √N)`.
2. Count the 3-element Sidon obstructions `Bad3` (`2a = b + c`, `a, b, c` distinct) and
   4-element obstructions `Bad4` (`a + b = c + d`, `a, b, c, d` distinct):
   - Every `T ∈ Bad3` has at least `2` preimages `(a, b), (a, c)` under `(x, y) ↦ {x, y, 2x - y}`,
     giving `2 * |Bad3| ≤ N ^ 2`.
   - Every `T ∈ Bad4` has at least `8` preimages (permutations of `a, b, c, d`) under
     `(x, y, z) ↦ {x, y, z, x + y - z}`, giving `8 * |Bad4| ≤ N ^ 3`.
3. By linearity of finite weighted expectation and `Lead7ET.small_estimate` (imported from
   `R_Green31_green_31_variants_abelian_R2`), the expected altered size
   `E[|A| - |{T ∈ Bad3 | T ⊆ A}| - |{T ∈ Bad4 | T ⊆ A}|]` is at least `0.01 * √N`.
4. Deleting one element from every `T ∈ Bad3 ∪ Bad4` contained in the maximizing `A` yields
   a `Green31.IsGroupSidon` subset `S ⊆ A` with `0.01 * √N ≤ |S|`.
-/

namespace OMA.Proof_Green31_R2_H2_R1_H1

open Finset

section BernoulliWeights

variable {G : Type*} [DecidableEq G]

private lemma sum_powerset_bern (U : Finset G) (p : ℝ) :
    ∑ B ∈ U.powerset, p ^ B.card * (1 - p) ^ (U.card - B.card) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro B hB hB'
      rcases Finset.mem_image.mp hB' with ⟨C, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hB (Finset.mem_insert_self x C))
    have hpow : (insert x U).powerset = U.powerset ∪ U.powerset.image (insert x) := by
      ext B
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hB
        by_cases hxB : x ∈ B
        · right
          refine ⟨B.erase x, ?_, Finset.insert_erase hxB⟩
          intro y hy
          have hmem := hB (Finset.mem_of_mem_erase hy)
          exact (Finset.mem_insert.mp hmem).resolve_left (Finset.ne_of_mem_erase hy)
        · left
          intro y hy
          exact (Finset.mem_insert.mp (hB hy)).resolve_left (fun h => hxB (h ▸ hy))
      · rintro (hB | ⟨C, hC, rfl⟩)
        · exact hB.trans (Finset.subset_insert x U)
        · exact Finset.insert_subset_insert x hC
    rw [hpow, Finset.sum_union hdisj, Finset.card_insert_of_notMem hx]
    have hsum1 : ∑ B ∈ U.powerset, p ^ B.card * (1 - p) ^ (U.card + 1 - B.card) = (1 - p) := by
      have hcongr : ∑ B ∈ U.powerset, p ^ B.card * (1 - p) ^ (U.card + 1 - B.card) =
          (1 - p) * ∑ B ∈ U.powerset, p ^ B.card * (1 - p) ^ (U.card - B.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hle : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        have hsub : U.card + 1 - B.card = (U.card - B.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hcongr, ih, mul_one]
    have hsum2 : ∑ B ∈ U.powerset.image (insert x),
        p ^ B.card * (1 - p) ^ (U.card + 1 - B.card) = p := by
      have hinj : Set.InjOn (insert x) (U.powerset : Set (Finset G)) := by
        intro C₁ hC₁ C₂ hC₂ heq
        have hx₁ : x ∉ C₁ := fun h => hx (Finset.mem_powerset.mp hC₁ h)
        have hx₂ : x ∉ C₂ := fun h => hx (Finset.mem_powerset.mp hC₂ h)
        have := congrArg (fun S => S.erase x) heq
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [Finset.sum_image hinj]
      have hcongr : ∑ C ∈ U.powerset, p ^ (insert x C).card * (1 - p) ^ (U.card + 1 - (insert x C).card) =
          p * ∑ C ∈ U.powerset, p ^ C.card * (1 - p) ^ (U.card - C.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun C hC => ?_
        have hxC : x ∉ C := fun h => hx (Finset.mem_powerset.mp hC h)
        rw [Finset.card_insert_of_notMem hxC, Nat.add_sub_add_right, pow_succ]
        ring
      rw [hcongr, ih, mul_one]
    rw [hsum1, hsum2]
    ring

private lemma sum_subset_bern [Fintype G] (p : ℝ) (T : Finset G) :
    ∑ A ∈ (Finset.univ : Finset (Finset G)).filter (fun A => T ⊆ A),
      p ^ A.card * (1 - p) ^ (Fintype.card G - A.card) = p ^ T.card := by
  let U : Finset G := Finset.univ \ T
  have hcardU : U.card = Fintype.card G - T.card := by
    simp [U, Finset.card_sdiff]
  have hbij : ∑ A ∈ (Finset.univ : Finset (Finset G)).filter (fun A => T ⊆ A),
      p ^ A.card * (1 - p) ^ (Fintype.card G - A.card) =
      ∑ B ∈ U.powerset, p ^ (B ∪ T).card * (1 - p) ^ (Fintype.card G - (B ∪ T).card) := by
    refine Finset.sum_bij (fun A _ => A \ T) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have hT₁ : T ⊆ A₁ := (Finset.mem_filter.mp hA₁).2
      have hT₂ : T ⊆ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.sdiff_union_of_subset hT₁, ← Finset.sdiff_union_of_subset hT₂, heq]
    · intro B hB
      have hBU : B ⊆ U := Finset.mem_powerset.mp hB
      have hdisj : Disjoint B T := by
        rw [Finset.disjoint_left]
        intro x hxB hxT
        exact (Finset.mem_sdiff.mp (hBU hxB)).2 hxT
      refine ⟨B ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
    · intro A hA
      have hT : T ⊆ A := (Finset.mem_filter.mp hA).2
      rw [Finset.sdiff_union_of_subset hT]
  rw [hbij]
  have hcongr : ∑ B ∈ U.powerset,
      p ^ (B ∪ T).card * (1 - p) ^ (Fintype.card G - (B ∪ T).card) =
      p ^ T.card * ∑ B ∈ U.powerset, p ^ B.card * (1 - p) ^ (U.card - B.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBU : B ⊆ U := Finset.mem_powerset.mp hB
    have hdisj : Disjoint B T := by
      rw [Finset.disjoint_left]
      intro x hxB hxT
      exact (Finset.mem_sdiff.mp (hBU hxB)).2 hxT
    rw [Finset.card_union_of_disjoint hdisj, pow_add, hcardU, Nat.sub_sub, Nat.add_comm T.card B.card]
    ring
  rw [hcongr, sum_powerset_bern U p, mul_one]

private lemma sum_univ_bern [Fintype G] (p : ℝ) :
    ∑ A : Finset G, p ^ A.card * (1 - p) ^ (Fintype.card G - A.card) = 1 := by
  have h := sum_subset_bern (G := G) p ∅
  simpa using h

end BernoulliWeights

section ObstructionCounts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def Bad3 (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (Finset.univ : Finset (Finset G)).filter fun T =>
    T.card = 3 ∧ ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + a = b + c

private def Bad4 (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (Finset.univ : Finset (Finset G)).filter fun T =>
    T.card = 4 ∧ ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a + b = c + d

private lemma two_mul_bad3_card_le :
    2 * (Bad3 G).card ≤ (Fintype.card G) ^ 2 := by
  let f3 : G × G → Finset G := fun q => {q.1, q.2, q.1 + q.1 - q.2}
  have hfiber : ∀ T ∈ Bad3 G, 2 ≤ ((Finset.univ : Finset (G × G)).filter (fun q => f3 q = T)).card := by
    intro T hT
    obtain ⟨hcard, a, ha, b, hb, c, hc, hab, hac, hbc, heq⟩ := (Finset.mem_filter.mp hT).2
    have hT_eq : ({a, b, c} : Finset G) = T := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        omega
    have hc_eq : a + a - b = c := by rw [heq]; abel
    have hb_eq : a + a - c = b := by rw [heq]; abel
    have h1 : (a, b) ∈ (Finset.univ : Finset (G × G)).filter (fun q => f3 q = T) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f3, hc_eq]
      exact hT_eq
    have h2 : (a, c) ∈ (Finset.univ : Finset (G × G)).filter (fun q => f3 q = T) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f3, hb_eq]
      rw [← hT_eq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hsub : ({(a, b), (a, c)} : Finset (G × G)) ⊆
        (Finset.univ : Finset (G × G)).filter (fun q => f3 q = T) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hpair : ({(a, b), (a, c)} : Finset (G × G)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact hbc (Prod.mk.inj h).2
    exact hpair ▸ Finset.card_le_card hsub
  calc
    2 * (Bad3 G).card = ∑ _T ∈ Bad3 G, 2 := by simp [mul_comm]
    _ ≤ ∑ T ∈ Bad3 G, ((Finset.univ : Finset (G × G)).filter (fun q => f3 q = T)).card :=
        Finset.sum_le_sum hfiber
    _ = ((Bad3 G).biUnion fun T => (Finset.univ : Finset (G × G)).filter (fun q => f3 q = T)).card := by
        symm
        refine Finset.card_biUnion fun T₁ _ T₂ _ hne => ?_
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
    _ ≤ (Finset.univ : Finset (G × G)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = (Fintype.card G) ^ 2 := by simp [sq]

private lemma eight_mul_bad4_card_le :
    8 * (Bad4 G).card ≤ (Fintype.card G) ^ 3 := by
  let f4 : G × G × G → Finset G := fun q => {q.1, q.2.1, q.2.2, q.1 + q.2.1 - q.2.2}
  have hfiber : ∀ T ∈ Bad4 G,
      8 ≤ ((Finset.univ : Finset (G × G × G)).filter (fun q => f4 q = T)).card := by
    intro T hT
    obtain ⟨hcard, a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, heq⟩ :=
      (Finset.mem_filter.mp hT).2
    have hT_eq : ({a, b, c, d} : Finset G) = T := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]),
            Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
        omega
    have hd_ab : a + b - c = d := by rw [heq]; abel
    have hc_ab : a + b - d = c := by rw [heq]; abel
    have hd_ba : b + a - c = d := by rw [add_comm, heq]; abel
    have hc_ba : b + a - d = c := by rw [add_comm, heq]; abel
    have hb_cd : c + d - a = b := by rw [← heq]; abel
    have ha_cd : c + d - b = a := by rw [← heq]; abel
    have hb_dc : d + c - a = b := by rw [add_comm, ← heq]; abel
    have ha_dc : d + c - b = a := by rw [add_comm, ← heq]; abel
    let pts : Finset (G × G × G) :=
      {(a, b, c), (a, b, d), (b, a, c), (b, a, d),
       (c, d, a), (c, d, b), (d, c, a), (d, c, b)}
    have hsub : pts ⊆ (Finset.univ : Finset (G × G × G)).filter (fun q => f4 q = T) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [f4, hd_ab]; exact hT_eq
      · simp only [f4, hc_ab, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [f4, hd_ba, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [f4, hc_ba, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [f4, hb_cd, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [f4, ha_cd, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [f4, hb_dc, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · simp only [f4, ha_dc, ← hT_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hpts_card : pts.card = 8 := by
      dsimp only [pts]
      have h1 : (a, b, c) ∉ ({(a, b, d), (b, a, c), (b, a, d), (c, d, a), (c, d, b), (d, c, a), (d, c, b)} : Finset (G × G × G)) := by
        simp [hab, hac, had, hcd]
      have h2 : (a, b, d) ∉ ({(b, a, c), (b, a, d), (c, d, a), (c, d, b), (d, c, a), (d, c, b)} : Finset (G × G × G)) := by
        simp [hab, hac, had]
      have h3 : (b, a, c) ∉ ({(b, a, d), (c, d, a), (c, d, b), (d, c, a), (d, c, b)} : Finset (G × G × G)) := by
        simp [hbc, hbd, hcd]
      have h4 : (b, a, d) ∉ ({(c, d, a), (c, d, b), (d, c, a), (d, c, b)} : Finset (G × G × G)) := by
        simp [hbc, hbd]
      have h5 : (c, d, a) ∉ ({(c, d, b), (d, c, a), (d, c, b)} : Finset (G × G × G)) := by
        simp [hab, hcd]
      have h6 : (c, d, b) ∉ ({(d, c, a), (d, c, b)} : Finset (G × G × G)) := by
        simp [hcd]
      have h7 : (d, c, a) ∉ ({(d, c, b)} : Finset (G × G × G)) := by
        simp [hab]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
          Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6,
          Finset.card_insert_of_notMem h7, Finset.card_singleton]
    exact hpts_card ▸ Finset.card_le_card hsub
  calc
    8 * (Bad4 G).card = ∑ _T ∈ Bad4 G, 8 := by simp [mul_comm]
    _ ≤ ∑ T ∈ Bad4 G, ((Finset.univ : Finset (G × G × G)).filter (fun q => f4 q = T)).card :=
        Finset.sum_le_sum hfiber
    _ = ((Bad4 G).biUnion fun T => (Finset.univ : Finset (G × G × G)).filter (fun q => f4 q = T)).card := by
        symm
        refine Finset.card_biUnion fun T₁ _ T₂ _ hne => ?_
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
    _ ≤ (Finset.univ : Finset (G × G × G)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = (Fintype.card G) ^ 3 := by simp [pow_succ, mul_assoc]

private lemma alteration_exists (A : Finset G) :
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (A.card : ℝ) - (((Bad3 G).filter (fun T => T ⊆ A)).card : ℝ) -
        (((Bad4 G).filter (fun T => T ⊆ A)).card : ℝ) ≤ (S.card : ℝ) := by
  let badInA : Finset (Finset G) := (Bad3 G ∪ Bad4 G).filter (fun T => T ⊆ A)
  let rep : Finset G → G := fun T => if h : T.Nonempty then h.choose else 0
  let del : Finset G := badInA.image rep
  let S : Finset G := A \ del
  refine ⟨S, ?_, ?_⟩
  · intro a b c d ha hb hc hd heq
    rw [Finset.mem_coe] at ha hb hc hd
    by_contra hnot
    have hac : a ≠ c := fun h => hnot (Or.inl ⟨h, add_left_cancel (h ▸ heq)⟩)
    have had : a ≠ d := fun h => hnot (Or.inr (Or.inl ⟨h, add_right_cancel (by rw [← h, add_comm a b] at heq; exact heq)⟩))
    have hbc : b ≠ c := fun h => hnot (Or.inr (Or.inl ⟨add_left_cancel (by rw [h, add_comm a c] at heq; exact heq), h⟩))
    have hbd : b ≠ d := fun h => hnot (Or.inl ⟨add_right_cancel (h ▸ heq), h⟩)
    by_cases hab : a = b
    · by_cases hcd : c = d
      · exact hnot (Or.inr (Or.inr ⟨hab, hcd⟩))
      · let T : Finset G := {a, c, d}
        have hT3 : T ∈ Bad3 G := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_, a, by simp [T], c, by simp [T],
            d, by simp [T], hac, had, hcd, by simpa [hab] using heq⟩
          simp only [T]
          rw [Finset.card_insert_of_notMem (by simp [hac, had]),
              Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
        have hTA : T ⊆ A := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp ha).1
          · exact (Finset.mem_sdiff.mp hc).1
          · exact (Finset.mem_sdiff.mp hd).1
        have hTbad : T ∈ badInA := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hT3, hTA⟩
        have hTne : T.Nonempty := ⟨a, by simp [T]⟩
        have hrep_mem : rep T ∈ T := by simp [rep, hTne, hTne.choose_spec]
        have hrep_del : rep T ∈ del := Finset.mem_image_of_mem rep hTbad
        have hTS : T ⊆ S := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        exact (Finset.mem_sdiff.mp (hTS hrep_mem)).2 hrep_del
    · by_cases hcd : c = d
      · let T : Finset G := {c, a, b}
        have hT3 : T ∈ Bad3 G := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_, c, by simp [T], a, by simp [T],
            b, by simp [T], hac.symm, hbc.symm, hab, by simpa [hcd] using heq.symm⟩
          simp only [T]
          rw [Finset.card_insert_of_notMem (by simp [hac.symm, hbc.symm]),
              Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
        have hTA : T ⊆ A := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp hc).1
          · exact (Finset.mem_sdiff.mp ha).1
          · exact (Finset.mem_sdiff.mp hb).1
        have hTbad : T ∈ badInA := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hT3, hTA⟩
        have hTne : T.Nonempty := ⟨c, by simp [T]⟩
        have hrep_mem : rep T ∈ T := by simp [rep, hTne, hTne.choose_spec]
        have hrep_del : rep T ∈ del := Finset.mem_image_of_mem rep hTbad
        have hTS : T ⊆ S := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        exact (Finset.mem_sdiff.mp (hTS hrep_mem)).2 hrep_del
      · let T : Finset G := {a, b, c, d}
        have hT4 : T ∈ Bad4 G := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_, a, by simp [T], b, by simp [T],
            c, by simp [T], d, by simp [T], hab, hac, had, hbc, hbd, hcd, heq⟩
          simp only [T]
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]),
              Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
        have hTA : T ⊆ A := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp ha).1
          · exact (Finset.mem_sdiff.mp hb).1
          · exact (Finset.mem_sdiff.mp hc).1
          · exact (Finset.mem_sdiff.mp hd).1
        have hTbad : T ∈ badInA := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hT4, hTA⟩
        have hTne : T.Nonempty := ⟨a, by simp [T]⟩
        have hrep_mem : rep T ∈ T := by simp [rep, hTne, hTne.choose_spec]
        have hrep_del : rep T ∈ del := Finset.mem_image_of_mem rep hTbad
        have hTS : T ⊆ S := by
          intro x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        exact (Finset.mem_sdiff.mp (hTS hrep_mem)).2 hrep_del
  · have hdel : del.card ≤ badInA.card := Finset.card_image_le
    have hbad : badInA.card ≤
        ((Bad3 G).filter (fun T => T ⊆ A)).card + ((Bad4 G).filter (fun T => T ⊆ A)).card := by
      have hsub : badInA ⊆ (Bad3 G).filter (fun T => T ⊆ A) ∪ (Bad4 G).filter (fun T => T ⊆ A) := by
        intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hU, hTA⟩
        rcases Finset.mem_union.mp hU with h3 | h4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h3, hTA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h4, hTA⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hS : A.card ≤ S.card + del.card := by
      have hsub : A ⊆ S ∪ del := by
        intro x hx
        by_cases hxd : x ∈ del
        · exact Finset.mem_union_right _ hxd
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxd⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hnat : A.card ≤ S.card + ((Bad3 G).filter (fun T => T ⊆ A)).card +
        ((Bad4 G).filter (fun T => T ⊆ A)).card := by omega
    have hreal : (A.card : ℝ) ≤ (S.card : ℝ) + (((Bad3 G).filter (fun T => T ⊆ A)).card : ℝ) +
        (((Bad4 G).filter (fun T => T ⊆ A)).card : ℝ) := by exact_mod_cast hnat
    linarith

theorem small_order_sidon : OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.H1 := by
  classical
  intro G _ _ r d _ _ _ _ hcard_le
  set N : ℕ := Fintype.card G
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨0⟩
  set M : ℝ := Real.sqrt (N : ℝ)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by exact_mod_cast hN_pos)
  have hM_sq : M ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hM_cap : M ≤ 80 ^ 3 := by
    have hN_le : (N : ℝ) ≤ (80 ^ 3 : ℝ) ^ 2 := by
      have : (N : ℝ) ≤ (80 ^ 6 : ℝ) := by exact_mod_cast hcard_le
      nlinarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hN_le⟩
  set p : ℝ := 1 / (80 * M)
  have hp_pos : 0 < p := by positivity
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    exact Real.one_le_sqrt.mpr h1
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    linarith
  let w : Finset G → ℝ := fun A => p ^ A.card * (1 - p) ^ (N - A.card)
  have hw_nonneg : ∀ A : Finset G, 0 ≤ w A := fun A =>
    mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg (sub_nonneg.mpr hp_le1) _)
  have hw_sum : ∑ A : Finset G, w A = 1 := sum_univ_bern (G := G) p
  have hE_card : ∑ A : Finset G, w A * (A.card : ℝ) = (N : ℝ) * p := by
    have h1 : ∑ A : Finset G, w A * (A.card : ℝ) =
        ∑ A : Finset G, ∑ g : G, if g ∈ A then w A else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ : Finset G).filter (fun g => g ∈ A) = A := by ext g; simp
      rw [hf, mul_comm]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ g : G, (∑ A : Finset G, if g ∈ A then w A else 0) = p := by
      intro g
      rw [← Finset.sum_filter]
      have hf : (Finset.univ : Finset (Finset G)).filter (fun A => g ∈ A) =
          (Finset.univ : Finset (Finset G)).filter (fun A => ({g} : Finset G) ⊆ A) := by
        ext A; simp
      rw [hf]
      simpa using sum_subset_bern (G := G) p {g}
    simp [hinner, N]
  have hE_family : ∀ (F : Finset (Finset G)) (k : ℕ), (∀ T ∈ F, T.card = k) →
      ∑ A : Finset G, w A * ((F.filter (fun T => T ⊆ A)).card : ℝ) = (F.card : ℝ) * p ^ k := by
    intro F k hk
    have h1 : ∑ A : Finset G, w A * ((F.filter (fun T => T ⊆ A)).card : ℝ) =
        ∑ A : Finset G, ∑ T ∈ F, if T ⊆ A then w A else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ T ∈ F, (∑ A : Finset G, if T ⊆ A then w A else 0) = p ^ k := by
      intro T hT
      rw [← Finset.sum_filter, sum_subset_bern (G := G) p T, hk T hT]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hE3 : ∑ A : Finset G, w A * (((Bad3 G).filter (fun T => T ⊆ A)).card : ℝ) =
      ((Bad3 G).card : ℝ) * p ^ 3 :=
    hE_family (Bad3 G) 3 (fun T hT => (Finset.mem_filter.mp hT).2.1)
  have hE4 : ∑ A : Finset G, w A * (((Bad4 G).filter (fun T => T ⊆ A)).card : ℝ) =
      ((Bad4 G).card : ℝ) * p ^ 4 :=
    hE_family (Bad4 G) 4 (fun T hT => (Finset.mem_filter.mp hT).2.1)
  let score : Finset G → ℝ := fun A =>
    (A.card : ℝ) - (((Bad3 G).filter (fun T => T ⊆ A)).card : ℝ) -
      (((Bad4 G).filter (fun T => T ⊆ A)).card : ℝ)
  have hE_score : ∑ A : Finset G, w A * score A =
      (N : ℝ) * p - ((Bad3 G).card : ℝ) * p ^ 3 - ((Bad4 G).card : ℝ) * p ^ 4 := by
    have hsplit : ∀ A : Finset G, w A * score A =
        w A * (A.card : ℝ) - w A * (((Bad3 G).filter (fun T => T ⊆ A)).card : ℝ) -
          w A * (((Bad4 G).filter (fun T => T ⊆ A)).card : ℝ) := fun A => by
      dsimp only [score]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, hE_card, hE3, hE4]
  have hbad3_r : ((Bad3 G).card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have h : (2 : ℝ) * ((Bad3 G).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast two_mul_bad3_card_le (G := G)
    linarith
  have hbad4_r : ((Bad4 G).card : ℝ) ≤ (N : ℝ) ^ 3 / 8 := by
    have h : (8 : ℝ) * ((Bad4 G).card : ℝ) ≤ (N : ℝ) ^ 3 := by
      exact_mod_cast eight_mul_bad4_card_le (G := G)
    linarith
  have hE_ge : 0.01 * M ≤ ∑ A : Finset G, w A * score A := by
    rw [hE_score]
    have h1 : ((Bad3 G).card : ℝ) * p ^ 3 ≤ ((N : ℝ) ^ 2 / 2) * p ^ 3 :=
      mul_le_mul_of_nonneg_right hbad3_r (pow_nonneg hp_pos.le 3)
    have h2 : ((Bad4 G).card : ℝ) * p ^ 4 ≤ ((N : ℝ) ^ 3 / 8) * p ^ 4 :=
      mul_le_mul_of_nonneg_right hbad4_r (pow_nonneg hp_pos.le 4)
    have hsmall : M / 100 ≤ M ^ 2 / (80 * M) - (M ^ 2) ^ 2 / (2 * (80 * M) ^ 3) -
        (M ^ 2) ^ 3 / (8 * (80 * M) ^ 4) := by
      field_simp [ne_of_gt hM_pos]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hM_cap) (pow_nonneg hM_pos.le 6),
        pow_pos hM_pos 6, mul_nonneg (sub_nonneg.mpr hM_cap) (pow_nonneg hM_pos.le 5),
        pow_pos hM_pos 5, mul_nonneg (sub_nonneg.mpr hM_cap) (pow_nonneg hM_pos.le 4),
        pow_pos hM_pos 4]
    have hrew : (N : ℝ) * p - ((N : ℝ) ^ 2 / 2) * p ^ 3 - ((N : ℝ) ^ 3 / 8) * p ^ 4 =
        M ^ 2 / (80 * M) - (M ^ 2) ^ 2 / (2 * (80 * M) ^ 3) - (M ^ 2) ^ 3 / (8 * (80 * M) ^ 4) := by
      rw [← hM_sq]
      dsimp only [p]
      ring
    linarith
  have hex : ∃ A : Finset G, 0.01 * M ≤ score A := by
    by_contra hlt
    push Not at hlt
    have hstrict : ∑ A : Finset G, w A * score A < ∑ A : Finset G, w A * (0.01 * M) := by
      refine Finset.sum_lt_sum (fun A _ => mul_le_mul_of_nonneg_left (hlt A).le (hw_nonneg A)) ?_
      refine ⟨∅, Finset.mem_univ _, ?_⟩
      have hw0_pos : 0 < w ∅ := by
        dsimp only [w]
        have h1mp : 0 < 1 - p := by
          dsimp only [p]
          have : 1 / (80 * M) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        simpa using pow_pos h1mp N
      exact mul_lt_mul_of_pos_left (hlt ∅) hw0_pos
    rw [← Finset.sum_mul, hw_sum, one_mul] at hstrict
    linarith
  obtain ⟨A, hA⟩ := hex
  obtain ⟨S, hSidon, hScard⟩ := alteration_exists A
  exact ⟨S, hSidon, hA.trans hScard⟩

end ObstructionCounts

end OMA.Proof_Green31_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R2_H2_R1.H1 :=
  OMA.Proof_Green31_R2_H2_R1_H1.small_order_sidon
